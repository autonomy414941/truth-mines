module

public import TruthMines.TotallyPadic.Frobenius
public import Mathlib.NumberTheory.Padics.Hensel

/-!
# Lifting a full fiber of the Petsche–Stacy map

For each integral p-adic input there is exactly one preimage in each
residue class. We will choose a unit branch repeatedly and take the
zero residue class only on the last step.
-/

@[expose] public noncomputable section

namespace TruthMines.TotallyPadic

open Polynomial Finset
open scoped Classical

variable {p : ℕ} [hp : Fact p.Prime]

def fiberPoly {R : Type*} [CommRing R] (p : ℕ) (b : R) : R[X] :=
  X ^ p - (X + C (p * b))

lemma fiber_degree {R : Type*} [CommRing R] [Nontrivial R] (b : R) :
    (fiberPoly p b).natDegree = p := by
  rw [fiberPoly, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_add_C, natDegree_X_pow]
  exact hp.out.one_lt

lemma fiber_ne {R : Type*} [CommRing R] [Nontrivial R] (b : R) : fiberPoly p b ≠ 0 := by
  intro h
  have H := fiber_degree (p := p) b
  rw [h, natDegree_zero] at H
  exact hp.out.ne_zero H.symm

lemma norm_lt_one_iff_residue_zero (z : ℤ_[p]) : ‖z‖ < 1 ↔ PadicInt.toZMod z = 0 := by
  rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton,
    ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]

lemma norm_one_of_residue {z : ℤ_[p]} (h : PadicInt.toZMod z ≠ 0) : ‖z‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one z) (le_of_not_gt (mt (norm_lt_one_iff_residue_zero _).mp h))

lemma lift_residue (b : ℤ_[p]) (r : ZMod p) :
    ∃ z : ℤ_[p], z ^ p = z + p * b ∧ PadicInt.toZMod z = r := by
  let a := (r.val : ℤ_[p])
  have hd : ‖aeval a (derivative (fiberPoly p b))‖ = 1 := by
    apply norm_one_of_residue
    simp [fiberPoly, derivative_X_pow]
  have he : ‖aeval a (fiberPoly p b)‖ < ‖aeval a (derivative (fiberPoly p b))‖ ^ 2 := by
    rw [hd, one_pow, norm_lt_one_iff_residue_zero]
    simp [fiberPoly, ZMod.pow_card]
  obtain ⟨z,hz,hza,_⟩ := hensels_lemma he
  rw [hd, norm_lt_one_iff_residue_zero, map_sub, sub_eq_zero] at hza
  refine ⟨z, ?_, ?_⟩
  · simpa [fiberPoly, sub_eq_zero] using hz
  · rw [hza]
    simp [a]

def includeInt (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* PadicAlgCl p :=
  (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

@[simp] lemma norm_includeInt (z : ℤ_[p]) : ‖includeInt p z‖ = ‖z‖ := by
  change ‖algebraMap ℚ_[p] (PadicAlgCl p) (z : ℚ_[p])‖ = _
  rw [norm_algebraMap', PadicInt.norm_coe]

theorem split_fiber (b : ℤ_[p]) {z : PadicAlgCl p} (hz : z^p = z + p * includeInt p b) :
    ∃ y : ℤ_[p], includeInt p y = z := by
  choose t ht ht' using lift_residue b
  let f := fun r ↦ includeInt p (t r)
  have hi : Function.Injective f := by
    intro i j he
    have hij := PadicInt.coe_inj.mp ((algebraMap ℚ_[p] (PadicAlgCl p)).injective
      (show algebraMap ℚ_[p] (PadicAlgCl p) (t i : ℚ_[p]) =
        algebraMap ℚ_[p] (PadicAlgCl p) (t j : ℚ_[p]) from he))
    exact (ht' i).symm.trans ((congrArg _ hij).trans (ht' j))
  let P := fiberPoly p (includeInt p b)
  have hroot (x : PadicAlgCl p) : x ∈ P.roots.toFinset ↔ x^p = x + p * includeInt p b := by
    rw [Multiset.mem_toFinset, mem_roots (fiber_ne _)]
    simp [IsRoot, fiberPoly, sub_eq_zero]
  have hs : univ.image f = P.roots.toFinset := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨r,_,rfl⟩ := mem_image.mp hx
      rw [hroot]
      simpa only [f, map_pow, map_add, map_mul, map_natCast] using congrArg (includeInt p) (ht r)
    · rw [card_image_of_injective _ hi, card_univ, ZMod.card]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans_eq (fiber_degree _))
  obtain ⟨r,_,hr⟩ := mem_image.mp (hs.symm ▸ (hroot z).mpr hz : z ∈ univ.image f)
  exact ⟨t r,hr⟩

theorem unit_lift (b : ℤ_[p]) :
    ∃ z : ℤ_[p], z^p = z + p*b ∧ ‖z‖ = 1 := by
  obtain ⟨z,hz,he⟩ := lift_residue b 1
  exact ⟨z,hz,norm_one_of_residue (he ▸ one_ne_zero)⟩

theorem uniformizer_lift {b : ℤ_[p]} (hb : ‖b‖ = 1) :
    ∃ z : ℤ_[p], z^p = z + p*b ∧ ‖z‖ = (p : ℝ)⁻¹ := by
  obtain ⟨z,hz,he⟩ := lift_residue b 0
  refine ⟨z,hz,?_⟩
  have h1 : ‖z^(p-1) - 1‖ = 1 := by
    apply norm_one_of_residue
    have hp1 := Nat.sub_pos_of_lt hp.out.one_lt
    rw [map_sub, map_pow, he, zero_pow hp1.ne', map_one, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have h2 : z * (z^(p-1) - 1) = p * b := by
    rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hp.out.pos, hz, mul_one, add_sub_cancel_left]
  simpa only [norm_mul, h1, hb, mul_one, PadicInt.norm_p] using congrArg norm h2

end TruthMines.TotallyPadic
