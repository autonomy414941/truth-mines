module

public import TruthMines.Core.NumberTheory.TotallyPadic.Hensel

/-!
# Lifting the projective residue classes

The reciprocal chart has the same form with the two outside
coefficients exchanged. This also supplies the point at infinity.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProjectiveSplitting

open Polynomial Core.NumberTheory.TotallyPadic
open scoped Classical

def equation {R : Type*} [CommRing R] (p : ℕ) (d e c z : R) :=
  p * (d*z^(p+1) - e) + c*(z^p - z) = 0

def poly {R : Type*} [CommRing R] (p : ℕ) (d e c : R) : R[X] :=
  C (p:R) * (C d * X^(p+1) - C e) + C c * (X^p - X)

lemma equation.map {R S : Type*} [CommRing R] [CommRing S] {p : ℕ} {d e c z : R}
    (h : equation p d e c z) (σ : R →+* S) : equation p (σ d) (σ e) (σ c) (σ z) := by
  unfold equation at *
  simpa only [map_add, map_sub, map_mul, map_natCast, map_pow, map_zero] using congrArg σ h

lemma equation.inv {R : Type*} [Field R] {p : ℕ} {d e c z : R}
    (h : equation p d e c z) (hz : z ≠ 0) : equation p e d c z⁻¹ := by
  unfold equation at *
  rw [pow_succ] at *
  rw [inv_pow]
  field_simp [pow_ne_zero p hz]
  linear_combination -h

variable {p : ℕ} [hp : Fact p.Prime]

def rootsIn {R : Type*} [Field R] (p : ℕ) (e c : R) :=
  (poly p 1 e c).roots.toFinset

lemma poly_degree {R : Type*} [Field R] [CharZero R] (e c : R) :
    (poly p 1 e c).natDegree = p+1 := by
  have hn : (p:R) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h : (X^(p+1) - C e : R[X]).natDegree = p+1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simp
  rw [poly, map_one, one_mul, natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul hn, h]
  rw [natDegree_C_mul hn, h]
  refine lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_le_of_lt (natDegree_sub_le _ _) ?_)
  rw [natDegree_X_pow, natDegree_X, max_eq_left hp.out.one_lt.le]
  exact Nat.lt_succ_self _

lemma mem_rootsIn {R : Type*} [Field R] [CharZero R] {e c z : R} :
    z ∈ rootsIn p e c ↔ equation p 1 e c z := by
  have hn : poly p 1 e c ≠ 0 :=
    ne_zero_of_natDegree_gt ((Nat.succ_pos p).trans_eq (poly_degree e c).symm)
  rw [rootsIn, Multiset.mem_toFinset, mem_roots hn]
  simp [IsRoot, poly, equation]

lemma projective_lift (d e c : ℤ_[p]) (hc : PadicInt.toZMod c ≠ 0) (r : ZMod p) :
    ∃ z : ℤ_[p], equation p d e c z ∧ PadicInt.toZMod z = r := by
  let a := (r.val : ℤ_[p])
  have hd : ‖aeval a (derivative (poly p d e c))‖ = 1 := by
    apply norm_one_of_residue
    simp [poly, derivative_mul, derivative_X_pow, hc]
  have he : ‖aeval a (poly p d e c)‖ < ‖aeval a (derivative (poly p d e c))‖ ^ 2 := by
    rw [hd, one_pow, norm_lt_one_iff_residue_zero]
    simp [poly, ZMod.pow_card]
  obtain ⟨z,hz,hza,_⟩ := hensels_lemma he
  rw [hd, norm_lt_one_iff_residue_zero, map_sub, sub_eq_zero] at hza
  exact ⟨z,by simpa [equation,poly] using hz,by rw [hza]; simp [a]⟩

end TruthMines.Results.ProjectiveSplitting
