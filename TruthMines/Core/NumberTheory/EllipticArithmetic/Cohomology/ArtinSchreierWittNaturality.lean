/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierWittH1
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Primary

/-!
# Naturality of Artin–Schreier–Witt under length reduction

The genuine coefficient reduction Z/(p^n) → Z/(p^m) corresponds to
truncation of Witt vectors, and the canonical H1 comparison respects
every reduction in the tower.
-/

@[expose] public noncomputable section

open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Marginal

set_option backward.isDefEq.respectTransparency false

variable (p : ℕ) [Fact p.Prime]
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
variable [CharP L p] [CharP K p]

local notation "AG" => (L ≃ₐ[K] L)
local notation "W" => TruncatedWittVector p
local notation "V" n => truncatedWittGaloisRep (K := K) (L := L) p n
local notation "F" n => Rep.trivial ℤ AG (ZMod (p^n))
local notation "S" n => artinSchreierWittSequence (K := K) (L := L) p n

/-- Actual equivariant truncation of Witt vectors. -/
def truncatedWittReductionHom {m n : ℕ} (h : m ≤ n) : (V n) ⟶ (V m) :=
  Rep.ofHom {
    toLinearMap := (TruncatedWittVector.truncate (p := p) (R := L) h).toAddMonoidHom.toIntLinearMap
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro a
      exact truncate_truncatedWittMap h g.toRingHom a }

/-- The usual reduction of the cyclic constant coefficients. -/
def truncatedWittCyclicReductionHom {m n : ℕ} (h : m ≤ n) : (F n) ⟶ (F m) :=
  Rep.ofHom {
    toLinearMap := (ZMod.castHom (pow_dvd_pow p h) (ZMod (p^m))).toAddMonoidHom.toIntLinearMap
    isIntertwining' := fun _ => by
      apply LinearMap.ext
      intro a
      rfl }

/-- Both Witt maps and the constant inclusion commute with reduction,
yielding a morphism of the actual Artin–Schreier–Witt short complexes. -/
def artinSchreierWittSequenceReduction {m n : ℕ} (h : m ≤ n) :
    (S n) ⟶ (S m) where
  τ₁ := truncatedWittCyclicReductionHom (K := K) (L := L) p h
  τ₂ := truncatedWittReductionHom (K := K) (L := L) p h
  τ₃ := truncatedWittReductionHom (K := K) (L := L) p h
  comm₁₂ := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro a
    change truncatedWittPrimeInclusion p m (ZMod.castHom (pow_dvd_pow p h) _ a) =
      TruncatedWittVector.truncate h (truncatedWittPrimeInclusion (R := L) p n a)
    exact (truncatedWittPrimeInclusion_truncation p h a).symm
  comm₂₃ := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro a
    change truncatedWittDifference p m (TruncatedWittVector.truncate h a) =
      TruncatedWittVector.truncate h (truncatedWittDifference p n a)
    exact (truncatedWittDifference_truncation p h a).symm

theorem artinSchreierWittConnecting_reduction [IsSepClosed L]
    {m n : ℕ} (h : m ≤ n) (a : W n K) :
    nativeCoeffMap (truncatedWittCyclicReductionHom (K := K) (L := L) p h)
      (artinSchreierWittConnecting p n
        (artinSchreierWittSequence_shortExact (K := K) (L := L) p n) a) =
      artinSchreierWittConnecting p m
        (artinSchreierWittSequence_shortExact (K := K) (L := L) p m)
        (TruncatedWittVector.truncate h a) := by
  let φ := artinSchreierWittSequenceReduction (K := K) (L := L) p h
  let hn := artinSchreierWittSequence_shortExact (K := K) (L := L) p n
  let hm := artinSchreierWittSequence_shortExact (K := K) (L := L) p m
  let hAn := truncatedWittPrimeRep_orbit (K := K) (L := L) p n
  let hAm := truncatedWittPrimeRep_orbit (K := K) (L := L) p m
  let hBn := truncatedWittGaloisRep_orbit (K := K) (L := L) p n
  let hBm := truncatedWittGaloisRep_orbit (K := K) (L := L) p m
  let en := truncatedWittBaseInvariantsEquiv (K := K) (L := L) p n
  let em := truncatedWittBaseInvariantsEquiv (K := K) (L := L) p m
  change nativeCoeffMap φ.τ₁ (nativeConnecting hn hAn hBn (en a)) =
    nativeConnecting hm hAm hBm (em (TruncatedWittVector.truncate h a))
  rw [nativeConnecting_natural_int hn hm φ hAn hBn hAm hBm]
  congr 1
  apply Subtype.ext
  change TruncatedWittVector.truncate h (WittPacking.map (q := p) (e := n) (algebraMap K L) a) =
    WittPacking.map (q := p) (e := m) (algebraMap K L) (TruncatedWittVector.truncate h a)
  exact truncate_truncatedWittMap h (algebraMap K L) a

/-- The canonical H1 comparison intertwines cyclic reduction and Witt
truncation on every quotient class. -/
theorem artinSchreierWittH1Equiv_reduction [IsSepClosed L]
    {m n : ℕ} (h : m ≤ n) (a : W n K) :
    nativeCoeffMap (truncatedWittCyclicReductionHom (K := K) (L := L) p h)
      (artinSchreierWittH1Equiv (K := K) (L := L) p n (Submodule.Quotient.mk a)) =
      artinSchreierWittH1Equiv (K := K) (L := L) p m
        (Submodule.Quotient.mk (TruncatedWittVector.truncate h a)) := by
  rw [artinSchreierWittH1Equiv_mk,artinSchreierWittH1Equiv_mk]
  exact artinSchreierWittConnecting_reduction p h a

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
