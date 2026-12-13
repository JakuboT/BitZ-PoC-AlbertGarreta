//! Prove/verify of the mdoc age-over-18 relation (4)/(5) through the generic
//! adapter ([`AvRelation`]): the circuit [`mdoc_age_circuit`] with public
//! inputs `now (64 LE) | period (64 LE) | Q_issuer.x | Q_issuer.y |
//! SHA-256(verifierChallenge)` (P-256 LE words; the verifier hashes the
//! challenge natively). Everything else (MSO buffer, secret length `m`,
//! window offsets, both signatures with their inverse hints, salt) is
//! witness.

use flock_core::pcs::commit::Commitment;
use sha2::{Digest, Sha256};

use super::circuit::{MdocAgeLayout, be32_to_le_bits, le_bits, mdoc_age_circuit, mdoc_age_inputs};
use super::proof::{AvDomains, AvRelation};
use super::reference::{MdocAgeIndex, MdocAgeStatement, MdocAgeWitness};
use super::vectors::ItemKey;
use super::relation::{AvCircuit, AvError, AvWitness, err};
use crate::ligerito_flock::FlockCommitHint;
use crate::piop::spartan::profile::IopSecurityProfile;
use crate::piop::spartan::protocol::{Domains, Proof};
use crate::transcript::traits::Transcript;
use circuit::constraints::{BoolLinearCombination, ConstraintGenerator};
use circuit::witgen::Witgen;

/// The mdoc-age circuit of one index.
pub struct MdocAgeCircuit(pub MdocAgeIndex);

fn item_key_code(k: ItemKey) -> u8 {
    match k {
        ItemKey::DigestId => 0,
        ItemKey::Random => 1,
        ItemKey::ElementIdentifier => 2,
        ItemKey::ElementValue => 3,
    }
}

impl AvCircuit for MdocAgeCircuit {
    fn input_bits(&self) -> usize {
        MdocAgeLayout::new(&self.0).input_bits()
    }
    fn public_bits(&self) -> usize {
        MdocAgeLayout::PUBLIC_BITS
    }
    fn index_bytes(&self) -> Vec<u8> {
        let mut v = b"mdoc-age/v1".to_vec();
        for n in [self.0.mso_max_len, self.0.digest_id_len, self.0.salt_len] {
            v.extend((n as u64).to_le_bytes());
        }
        v.extend(self.0.item_key_order.map(item_key_code));
        v
    }
    fn build_constraints(&self, g: &mut ConstraintGenerator, inputs: &[BoolLinearCombination]) {
        mdoc_age_circuit(g, &self.0, inputs);
    }
    fn build_witness(&self, w: &mut Witgen, inputs: &[bool]) {
        mdoc_age_circuit(w, &self.0, inputs);
    }
}

static MDOC_AGE_DOMAINS: Domains = Domains {
    statement_tag: b"bitz/age-verification/mdoc-age/statement/v1",
    prime_sampling: b"bitz/age-verification/mdoc-age/runtime-prime/v1",
    initial_grinding: b"bitz/age-verification/mdoc-age/grinding/initial/v1",
    piop_grinding: b"bitz/age-verification/mdoc-age/grinding/piop/v1",
    terminal_grinding: b"bitz/age-verification/mdoc-age/grinding/terminal/v1",
    bitified_claim: b"bitz/age-verification/mdoc-age/bitified-claim/v1",
    claim_tag: b"bitz/age-verification/mdoc-age/opening/v1",
    reduction_grinding: b"",
    reduction_prime: b"",
    scopes: crate::protocol_scopes!("mdoc-age"),
};

const MDOC_AGE: AvDomains = AvDomains {
    protocol: &MDOC_AGE_DOMAINS,
    binding: b"bitz/age-verification/mdoc-age/assignment/v1",
    claim: b"bitz/age-verification/mdoc-age/opening-claim/v1",
};

/// Public input bits: `now | period | Q.x | Q.y | SHA-256(challenge)`.
pub fn mdoc_age_public_bits(x: &MdocAgeStatement) -> Vec<bool> {
    let mut v = le_bits(x.current_unix_time, 64);
    v.extend(le_bits(x.validity_period, 64));
    v.extend(be32_to_le_bits(&x.issuer_pk.0));
    v.extend(be32_to_le_bits(&x.issuer_pk.1));
    let h: [u8; 32] = Sha256::digest(&x.verifier_challenge).into();
    v.extend(be32_to_le_bits(&h));
    v
}

/// The prepared mdoc-age relation of one index.
pub struct PreparedMdocAge {
    pub index: MdocAgeIndex,
    pub relation: AvRelation,
}

/// Prepares the mdoc-age relation under the profile `P` (once per index).
pub fn prepare_mdoc_age<P: IopSecurityProfile>(index: &MdocAgeIndex) -> Result<PreparedMdocAge, AvError> {
    if !(1..=3).contains(&index.digest_id_len) {
        return Err(err("digest id length"));
    }
    Ok(PreparedMdocAge {
        index: index.clone(),
        relation: AvRelation::prepare::<P>(&MdocAgeCircuit(index.clone()), MDOC_AGE)?,
    })
}

impl PreparedMdocAge {
    /// Prover data for a (statement, witness) pair; no satisfaction check.
    pub fn witness(&self, x: &MdocAgeStatement, w: &MdocAgeWitness) -> Result<AvWitness, AvError> {
        if w.mso_buf.len() != self.index.buf_len() || w.salt.len() != self.index.salt_len {
            return Err(err("witness shape differs from the index"));
        }
        let inputs = mdoc_age_inputs(&self.index, x, w);
        AvWitness::generate(self.relation.circuit(), &MdocAgeCircuit(self.index.clone()), &inputs)
    }

    pub fn commit(&self, w: &AvWitness) -> Result<FlockCommitHint, AvError> {
        self.relation.commit(w)
    }

    pub fn prove<T: Transcript + Send>(
        &self,
        t: &mut T,
        x: &MdocAgeStatement,
        w: &AvWitness,
        hint: &FlockCommitHint,
    ) -> Result<Proof, AvError> {
        self.relation.prove(t, &mdoc_age_public_bits(x), w, hint)
    }

    pub fn verify<T: Transcript + Send>(
        &self,
        t: &mut T,
        x: &MdocAgeStatement,
        commitment: &Commitment,
        proof: &Proof,
    ) -> Result<(), AvError> {
        self.relation.verify(t, &mdoc_age_public_bits(x), commitment, proof)
    }
}
