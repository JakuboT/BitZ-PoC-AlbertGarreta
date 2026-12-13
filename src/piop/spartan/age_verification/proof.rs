//! Prove/verify of compiled age-verification circuits through the shared
//! protocol's virtual discharge ([`prove_virtual_with_opener`]), plus the
//! validUntil relation (3) wrappers.
//!
//! Preparation (once per index): circuit compilation, the prime-independent
//! matrix skeleton (digest streamed once; per proof only the runtime prime is
//! spliced in), the base map and its digest, the security profile and the
//! resolved opener. Per statement: the [`StatementMap`] (O(public columns)),
//! a prefix sharing the skeleton, and the shared opener.

use std::sync::Arc;

use flock_core::pcs::commit::Commitment;

use super::circuit::{ValidUntilLayout, valid_until_circuit, valid_until_inputs};
use super::reference::{ValidUntilIndex, ValidUntilStatement, ValidUntilWitness};
use super::relation::{AvCircuit, AvError, AvSpec, AvWitness, CompiledCircuit, StatementMap, err};
use crate::ligerito_flock::{FlockCommitHint, commit_rs_ligerito_rows};
use crate::piop::spartan::profile::{IopSecurityParams, IopSecurityProfile};
use crate::piop::spartan::protocol::{
    Domains, Opener, PreparedRelation, PreparedRelationPrefix, Proof, prove_virtual_with_opener,
    validate_bit_rows, validate_commitment, verify_virtual_with_opener,
};
use crate::transcript::traits::Transcript;
use circuit::constraints::{BoolLinearCombination, ConstraintGenerator};
use circuit::witgen::Witgen;

/// Transcript domains of one relation family.
#[derive(Clone, Copy)]
pub struct AvDomains {
    pub protocol: &'static Domains,
    pub binding: &'static [u8],
    pub claim: &'static [u8],
}

/// A compiled circuit with its security parameters and opener.
pub struct AvRelation {
    circuit: Arc<CompiledCircuit>,
    domains: AvDomains,
    security: IopSecurityParams,
    opener: Opener,
}

impl AvRelation {
    /// Compiles `c` and instantiates the profile `P` with its default opener.
    pub fn prepare<P: IopSecurityProfile>(c: &dyn AvCircuit, domains: AvDomains) -> Result<Self, AvError> {
        let circuit = Arc::new(CompiledCircuit::compile(c)?);
        let template = AvSpec {
            map: StatementMap::new(Arc::clone(&circuit), &vec![false; circuit.public_bits])?,
            circuit: Arc::clone(&circuit),
            domains: domains.protocol,
            binding_domain: domains.binding,
            claim_domain: domains.claim,
        };
        let prepared = PreparedRelation::new_with_profile::<P>(template)?;
        Ok(Self {
            security: prepared.security().clone(),
            opener: prepared.opener().clone(),
            circuit,
            domains,
        })
    }

    pub fn circuit(&self) -> &CompiledCircuit {
        &self.circuit
    }

    pub fn security(&self) -> &IopSecurityParams {
        &self.security
    }

    fn prefix(&self, public: &[bool]) -> Result<PreparedRelationPrefix<AvSpec>, AvError> {
        let spec = AvSpec {
            map: StatementMap::new(Arc::clone(&self.circuit), public)?,
            circuit: Arc::clone(&self.circuit),
            domains: self.domains.protocol,
            binding_domain: self.domains.binding,
            claim_domain: self.domains.claim,
        };
        Ok(PreparedRelationPrefix::with_security(spec, self.security.clone())?)
    }

    /// Commits the witness's source grid.
    pub fn commit(&self, w: &AvWitness) -> Result<FlockCommitHint, AvError> {
        let p = self.circuit.f_layout;
        validate_bit_rows(&p, w.source_rows())?;
        let pc = self.opener.prover()?;
        let hint = commit_rs_ligerito_rows(&p, w.source_rows().to_vec(), pc);
        validate_commitment(&p, &hint.commitment, pc)?;
        Ok(hint)
    }

    /// Proves the statement given by the public input bits.
    pub fn prove<T: Transcript + Send>(
        &self,
        t: &mut T,
        public: &[bool],
        w: &AvWitness,
        hint: &FlockCommitHint,
    ) -> Result<Proof, AvError> {
        let prefix = self.prefix(public)?;
        Ok(prove_virtual_with_opener(t, &prefix, &self.opener, w, hint)?)
    }

    /// Verifies a proof for the public input bits.
    pub fn verify<T: Transcript + Send>(
        &self,
        t: &mut T,
        public: &[bool],
        commitment: &Commitment,
        proof: &Proof,
    ) -> Result<(), AvError> {
        let prefix = self.prefix(public)?;
        Ok(verify_virtual_with_opener(t, &prefix, &self.opener, commitment, proof)?)
    }
}

// ------------------------------------------------------------ validUntil

/// The validUntil circuit of one index.
pub struct ValidUntilCircuit(pub ValidUntilIndex);

impl AvCircuit for ValidUntilCircuit {
    fn input_bits(&self) -> usize {
        ValidUntilLayout::new(&self.0).input_bits()
    }
    fn public_bits(&self) -> usize {
        ValidUntilLayout::PUBLIC_BITS
    }
    fn index_bytes(&self) -> Vec<u8> {
        let mut v = b"valid-until/v1".to_vec();
        v.extend((self.0.m as u64).to_le_bytes());
        v.extend((self.0.prefix.len() as u64).to_le_bytes());
        v.extend(&self.0.prefix);
        v
    }
    fn build_constraints(&self, g: &mut ConstraintGenerator, inputs: &[BoolLinearCombination]) {
        valid_until_circuit(g, &self.0, inputs);
    }
    fn build_witness(&self, w: &mut Witgen, inputs: &[bool]) {
        valid_until_circuit(w, &self.0, inputs);
    }
}

static VALID_UNTIL_DOMAINS: Domains = Domains {
    statement_tag: b"bitz/age-verification/valid-until/statement/v1",
    prime_sampling: b"bitz/age-verification/valid-until/runtime-prime/v1",
    initial_grinding: b"bitz/age-verification/valid-until/grinding/initial/v1",
    piop_grinding: b"bitz/age-verification/valid-until/grinding/piop/v1",
    terminal_grinding: b"bitz/age-verification/valid-until/grinding/terminal/v1",
    bitified_claim: b"bitz/age-verification/valid-until/bitified-claim/v1",
    claim_tag: b"bitz/age-verification/valid-until/opening/v1",
    reduction_grinding: b"",
    reduction_prime: b"",
    scopes: crate::protocol_scopes!("valid-until"),
};

const VALID_UNTIL: AvDomains = AvDomains {
    protocol: &VALID_UNTIL_DOMAINS,
    binding: b"bitz/age-verification/valid-until/assignment/v1",
    claim: b"bitz/age-verification/valid-until/opening-claim/v1",
};

/// The prepared validUntil relation of one index.
pub struct PreparedValidUntil {
    pub index: ValidUntilIndex,
    pub relation: AvRelation,
}

/// Public input bits: `now (64 LE) | period (64 LE)`.
pub fn valid_until_public_bits(x: &ValidUntilStatement) -> Vec<bool> {
    let mut v = super::circuit::le_bits(x.current_unix_time, 64);
    v.extend(super::circuit::le_bits(x.validity_period, 64));
    v
}

/// Prepares the validUntil relation under the profile `P`.
pub fn prepare_valid_until<P: IopSecurityProfile>(index: &ValidUntilIndex) -> Result<PreparedValidUntil, AvError> {
    if index.m < index.window_len() {
        return Err(err("m below the window length"));
    }
    Ok(PreparedValidUntil {
        index: index.clone(),
        relation: AvRelation::prepare::<P>(&ValidUntilCircuit(index.clone()), VALID_UNTIL)?,
    })
}

impl PreparedValidUntil {
    /// Prover data for a (statement, witness) pair; no satisfaction check.
    pub fn witness(&self, x: &ValidUntilStatement, w: &ValidUntilWitness) -> Result<AvWitness, AvError> {
        if w.mso.len() != self.index.m {
            return Err(err("mso length differs from the index"));
        }
        let inputs = valid_until_inputs(&self.index, x, w);
        AvWitness::generate(self.relation.circuit(), &ValidUntilCircuit(self.index.clone()), &inputs)
    }

    pub fn commit(&self, w: &AvWitness) -> Result<FlockCommitHint, AvError> {
        self.relation.commit(w)
    }

    pub fn prove<T: Transcript + Send>(
        &self,
        t: &mut T,
        x: &ValidUntilStatement,
        w: &AvWitness,
        hint: &FlockCommitHint,
    ) -> Result<Proof, AvError> {
        self.relation.prove(t, &valid_until_public_bits(x), w, hint)
    }

    pub fn verify<T: Transcript + Send>(
        &self,
        t: &mut T,
        x: &ValidUntilStatement,
        commitment: &Commitment,
        proof: &Proof,
    ) -> Result<(), AvError> {
        self.relation.verify(t, &valid_until_public_bits(x), commitment, proof)
    }
}
