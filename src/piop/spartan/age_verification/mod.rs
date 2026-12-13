//! Age verification (validUntil and mdoc age-over-18) relations.
//!
//! Native reference oracles ([`reference`]), the test vector loader
//! ([`vectors`]), circuit gadgets ([`gadgets`]) and the composite circuits
//! ([`circuit`]), and the proof adapter ([`relation`], [`proof`], [`mdoc`]).

pub mod circuit;
pub mod coefficient;
pub mod gadgets;
pub mod mdoc;
pub mod proof;
pub mod reference;
pub mod relation;
pub mod vectors;
