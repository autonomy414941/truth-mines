/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.RingTheory.SemiprimeQuotientRings.Statement

import TruthMines.RingTheory.SemiprimeQuotientRings.Proof.RegularElements
import TruthMines.RingTheory.SemiprimeQuotientRings.Proof.QuotientRing

set_option autoImplicit false

namespace TruthMines.RingTheory.SemiprimeQuotientRings

public theorem goldie_regular_iff_essential_ideal.{u} :
    Claim.goldie_regular_iff_essential_ideal.{u} :=
  Proof.goldie_regular_iff_essential_ideal

public theorem goldie_semiprime_quotient_ring_theorem.{u} :
    Claim.goldie_semiprime_quotient_ring_theorem.{u} :=
  Proof.goldie_semiprime_quotient_ring_theorem

public theorem goldie_prime_quotient_ring_theorem.{u} :
    Claim.goldie_prime_quotient_ring_theorem.{u} :=
  Proof.goldie_prime_quotient_ring_theorem

end TruthMines.RingTheory.SemiprimeQuotientRings
