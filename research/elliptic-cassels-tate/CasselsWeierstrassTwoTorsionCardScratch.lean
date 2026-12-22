import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.Option

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve.Affine

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassTwoTorsionCardScratch

variable {K : Type} [Field K] [CharZero K]
variable (W : WeierstrassCurve K) [W.IsElliptic]

abbrev coordinates := W.twoTorsionPolynomial.roots.toFinset

abbrev TwoTorsion := {P : W.toAffine.Point // (2 : ℕ) • P = 0}

omit [W.IsElliptic] in
private theorem leading_ne_zero : W.twoTorsionPolynomial.a ≠ 0 := by
  change (4 : K) ≠ 0
  norm_num

omit [W.IsElliptic] in
private theorem polynomial_ne_zero : W.twoTorsionPolynomial.toPoly ≠ 0 := by
  have hd : W.twoTorsionPolynomial.toPoly.natDegree = 3 := Cubic.natDegree_of_a_ne_zero (leading_ne_zero W)
  have hp : 0 < W.twoTorsionPolynomial.toPoly.natDegree := hd.symm ▸ Nat.zero_lt_succ 2
  exact Polynomial.ne_zero_of_natDegree_gt hp

omit [CharZero K] [W.IsElliptic] in
private theorem negY_eq_of_two {x y : K} (s : W.toAffine.Nonsingular x y)
    (ht : (2 : ℕ) • Point.some x y s = 0) : y = W.toAffine.negY x y := by
  by_contra h'
  rw [two_nsmul, Point.add_self_of_Y_ne h'] at ht
  exact Point.some_ne_zero _ ht

/-- An actual geometric point of order dividing two is the point at
infinity, or is canonically indexed by a root of the Weierstrass
two-torsion cubic. -/
def coordinate (P : TwoTorsion W) : Option (coordinates W) :=
  match P with
  | ⟨Point.zero, _⟩ => none
  | ⟨Point.some x y s, ht⟩ => some ⟨x, Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (polynomial_ne_zero W)).2
        (Point.isRoot_twoTorsionPolynomial_of_add_self s (by simpa only [two_nsmul] using ht)))⟩

private theorem coordinate_injective : Function.Injective (coordinate W) := by
  rintro ⟨P,hP⟩ ⟨Q,hQ⟩ h
  apply Subtype.ext
  cases P with
  | zero =>
    cases Q with
    | zero => rfl
    | some x y s => simp [coordinate] at h
  | some x y s =>
    cases Q with
    | zero => simp [coordinate] at h
    | some z w t =>
      have hx : x = z := by simpa [coordinate] using h
      subst z
      have hy := negY_eq_of_two W s hP
      have hw := negY_eq_of_two W t hQ
      rw [Affine.negY] at hy hw
      have hy' : (2 : K)*y = -W.a₁*x-W.a₃ := by linear_combination hy
      have hw' : (2 : K)*w = -W.a₁*x-W.a₃ := by linear_combination hw
      have hEq : y = w := mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0) (hy'.trans hw'.symm)
      subst w
      rfl

private theorem coordinate_surjective : Function.Surjective (coordinate W) := by
  intro x
  cases x with
  | none => exact ⟨⟨0,nsmul_zero 2⟩,rfl⟩
  | some x =>
    have hr := (Polynomial.mem_roots (polynomial_ne_zero W)).1
      (Multiset.mem_toFinset.1 x.prop)
    obtain ⟨y,s,h⟩ := (Point.isRoot_twoTorsionPolynomial_iff
      (show NeZero (2 : K) from ⟨by norm_num⟩) W.isUnit_Δ.ne_zero x.val).1 hr
    exact ⟨⟨Point.some x.val y s,by simpa only [two_nsmul] using h⟩,rfl⟩

def twoTorsionEquivCubicRoots : TwoTorsion W ≃ Option (coordinates W) :=
  Equiv.ofBijective (coordinate W) ⟨coordinate_injective W,coordinate_surjective W⟩

/-- Exactly four actual geometric points of order dividing two. This is
the finite-rank input for the elliptic origin sign. -/
theorem twoTorsion_natCard [IsAlgClosed K] : Nat.card (TwoTorsion W) = 4 := by
  have hsplit : (W.twoTorsionPolynomial.toPoly.map (RingHom.id K)).Splits := IsAlgClosed.splits _
  have hd := W.twoTorsionPolynomial_discr_ne_zero_of_isElliptic
    (isUnit_iff_ne_zero.2 (by norm_num : (2 : K) ≠ 0))
  have hcard : (coordinates W).card = 3 := by
    simpa [coordinates,Cubic.map] using Cubic.card_roots_of_discr_ne_zero (P := W.twoTorsionPolynomial)
      (φ := RingHom.id K) (leading_ne_zero W) hsplit hd
  rw [Nat.card_congr (twoTorsionEquivCubicRoots W), Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_coe, hcard]

#print axioms twoTorsionEquivCubicRoots
#print axioms twoTorsion_natCard

end CasselsWeierstrassTwoTorsionCardScratch
