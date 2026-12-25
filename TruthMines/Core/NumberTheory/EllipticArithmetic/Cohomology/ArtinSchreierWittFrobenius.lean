/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.ArtinSchreierWittTruncation

/-!
# Artin–Schreier–Witt Frobenius

Frobenius on the actual truncations of Witt vectors agrees with
the native Witt Frobenius in characteristic p. Its additive difference
from the identity commutes with the Witt filtration and all
coefficient and truncation maps.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Marginal

variable (p : ℕ) [Fact p.Prime]
variable {R S : Type*} [CommRing R] [CommRing S] [CharP R p] [CharP S p]

local notation "W" => TruncatedWittVector p

local instance wittExpChar (E : Type*) [CommRing E] [CharP E p] : ExpChar E p :=
  ExpChar.prime (Fact.out : p.Prime)

/-- The native Frobenius on truncated Witt vectors in characteristic p. -/
def truncatedWittFrobenius (n : ℕ) : W n R →+* W n R :=
  WittPacking.map (q := p) (e := n) (_root_.frobenius R p)

@[simp]
theorem truncatedWittFrobenius_coeff (n : ℕ) (x : W n R) (i : Fin n) :
    (truncatedWittFrobenius p n x).coeff i = x.coeff i ^ p :=
  WittPacking.coeff_map (_root_.frobenius R p) x i

theorem truncatedWittFrobenius_truncate (n : ℕ) (x : WittVector p R) :
    truncatedWittFrobenius p n (WittVector.truncate n x) =
      WittVector.truncate n (WittVector.frobenius x) := by
  rw [WittVector.frobenius_eq_map_frobenius]
  exact truncatedWittMap_truncate n (_root_.frobenius R p) x

/-- The additive Artin–Schreier–Witt map F−1 on the genuine truncated
Witt-vector ring. -/
def truncatedWittDifference (n : ℕ) : W n R →ₗ[ℤ] W n R :=
  (truncatedWittFrobenius p n).toAddMonoidHom.toIntLinearMap - LinearMap.id

theorem truncatedWittDifference_apply (n : ℕ) (x : W n R) :
    truncatedWittDifference p n x = truncatedWittFrobenius p n x - x := rfl

theorem truncatedWittFrobenius_map (n : ℕ) (f : R →+* S) (x : W n R) :
    truncatedWittFrobenius p n (WittPacking.map (q := p) (e := n) f x) =
      WittPacking.map (q := p) (e := n) f (truncatedWittFrobenius p n x) := by
  ext i
  simp only [WittPacking.coeff_map,truncatedWittFrobenius_coeff,map_pow]

theorem truncatedWittDifference_map (n : ℕ) (f : R →+* S) (x : W n R) :
    truncatedWittDifference p n (WittPacking.map (q := p) (e := n) f x) =
      WittPacking.map (q := p) (e := n) f (truncatedWittDifference p n x) := by
  rw [truncatedWittDifference_apply,truncatedWittDifference_apply,map_sub,
    truncatedWittFrobenius_map]

theorem truncatedWittDifference_verschiebung (n : ℕ) (x : W n R) :
    truncatedWittDifference p (n+1) (truncatedVerschiebung n x) =
      truncatedVerschiebung n (truncatedWittDifference p n x) := by
  rw [truncatedWittDifference_apply,truncatedWittDifference_apply,map_sub]
  change WittPacking.map (q := p) (e := _) (_root_.frobenius R p) _ - _ =
    truncatedVerschiebung n (WittPacking.map (q := p) (e := _) (_root_.frobenius R p) _) - _
  rw [truncatedWittMap_verschiebung]

theorem truncatedWittDifference_firstCoeff (n : ℕ) (x : W (n+1) R) :
    truncatedFirstCoeff n (truncatedWittDifference p (n+1) x) =
      (truncatedFirstCoeff n x)^p-truncatedFirstCoeff n x := by
  rw [truncatedWittDifference_apply,map_sub]
  change (truncatedWittFrobenius p (n+1) x).coeff 0 - x.coeff 0 = (x.coeff 0)^p-x.coeff 0
  rw [truncatedWittFrobenius_coeff]

theorem truncatedWittDifference_truncation {m n : ℕ} (h : m ≤ n) (x : W n R) :
    TruncatedWittVector.truncate h (truncatedWittDifference p n x) =
      truncatedWittDifference p m (TruncatedWittVector.truncate h x) := by
  rw [truncatedWittDifference_apply,truncatedWittDifference_apply,map_sub]
  change TruncatedWittVector.truncate h (WittPacking.map (q := p) (e := _) (_root_.frobenius R p) _) - _ =
    WittPacking.map (q := p) (e := _) (_root_.frobenius R p) (TruncatedWittVector.truncate h x) - _
  rw [truncate_truncatedWittMap]

/-- The constants in the Artin–Schreier–Witt sequence are the genuine
cyclic ring Z/(p^n), via Mathlib's prime-field Witt comparison. -/
def truncatedWittPrimeInclusion (n : ℕ) : ZMod (p^n) →+* W n R :=
  (WittPacking.map (q := p) (e := n) (ZMod.castHom (m := p) (n := p) (by rfl) R)).comp
    (TruncatedWittVector.zmodEquivTrunc p n).toRingHom

theorem truncatedWittPrimeInclusion_truncation {m n : ℕ} (h : m ≤ n)
    (a : ZMod (p^n)) :
    TruncatedWittVector.truncate h (truncatedWittPrimeInclusion (R := R) p n a) =
      truncatedWittPrimeInclusion p m (ZMod.castHom (pow_dvd_pow p h) _ a) := by
  let f : ZMod p →+* R := ZMod.castHom (m := p) (n := p) (by rfl) R
  change TruncatedWittVector.truncate h (WittPacking.map (q := p) (e := n) f
    (TruncatedWittVector.zmodEquivTrunc p n a)) =
    WittPacking.map (q := p) (e := m) f (TruncatedWittVector.zmodEquivTrunc p m (ZMod.castHom (pow_dvd_pow p h) _ a))
  rw [truncate_truncatedWittMap,TruncatedWittVector.commutes']


/-- Surjectivity of Frobenius minus identity on the base ring lifts
through every length of the native Witt filtration. -/
theorem truncatedWittDifference_surjective_of_base
    (hAS : Function.Surjective (fun x : R => x^p-x)) (n : ℕ) :
    Function.Surjective (truncatedWittDifference (R := R) p n) := by
  induction n with
  | zero =>
    intro x
    exact ⟨0,TruncatedWittVector.ext fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro x
    obtain ⟨a,ha⟩ := hAS (truncatedFirstCoeff n x)
    change a^p-a = truncatedFirstCoeff n x at ha
    obtain ⟨b,hb⟩ := truncatedFirstCoeff_surjective (p := p) (R := R) n a
    have hk : truncatedFirstCoeff n (x-truncatedWittDifference p (n+1) b) = 0 := by
      rw [map_sub,truncatedWittDifference_firstCoeff,hb,ha,sub_self]
    obtain ⟨c,hc⟩ := (truncatedVerschiebung_exact (p := p) n _).1 hk
    obtain ⟨u,hu⟩ := ih c
    refine ⟨b + truncatedVerschiebung n u,?_⟩
    rw [map_add,truncatedWittDifference_verschiebung,hu,hc]
    abel

/-- The fixed-coefficient description of Frobenius lifts the prime-field
kernel to the genuine cyclic constants at every truncation length. -/
theorem truncatedWittDifference_exact_of_base
    (hf : ∀ x : R, x^p = x ↔ x ∈ Set.range (ZMod.castHom (m := p) (n := p) (by rfl) R))
    (n : ℕ) (x : W n R) :
    truncatedWittDifference p n x = 0 ↔
      x ∈ Set.range (truncatedWittPrimeInclusion p n) := by
  let f : ZMod p →+* R := ZMod.castHom (m := p) (n := p) (by rfl) R
  let e := TruncatedWittVector.zmodEquivTrunc p n
  constructor
  · intro hx
    have hx' : truncatedWittFrobenius p n x = x := sub_eq_zero.mp hx
    have h (i : Fin n) : x.coeff i ^ p = x.coeff i := by
      simpa only [truncatedWittFrobenius_coeff] using congrArg (fun z : W n R => z.coeff i) hx'
    choose a ha using fun i => (hf (x.coeff i)).1 (h i)
    let z : W n (ZMod p) := TruncatedWittVector.mk p a
    refine ⟨e.symm z,?_⟩
    change WittPacking.map (q := p) (e := n) f (e (e.symm z)) = x
    rw [RingEquiv.apply_symm_apply]
    ext i
    rw [WittPacking.coeff_map]
    change f (a i) = x.coeff i
    exact ha i
  · rintro ⟨a,rfl⟩
    change truncatedWittFrobenius p n (WittPacking.map (q := p) (e := n) f (e a)) -
      WittPacking.map (q := p) (e := n) f (e a) = 0
    apply sub_eq_zero.mpr
    ext i
    simp only [truncatedWittFrobenius_coeff,WittPacking.coeff_map]
    exact (hf _).2 ⟨(e a).coeff i,rfl⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
