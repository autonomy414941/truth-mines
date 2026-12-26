module

public import TruthMines.Core.NumberTheory.TotallyPadic.Hensel

/-!
# An inverse map on totally p-adic units

The fiber over b is given by z^(p-1) = 1 + p b z^t where t = (p-1)/2.
Modulo p the p-1 nonzero residue classes are simple roots.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Fili

open Core.NumberTheory.TotallyPadic Polynomial Finset
open scoped Classical

def half (p : ℕ) := (p-1)/2

def unitPoly {R : Type*} [CommRing R] (p : ℕ) (b : R) : R[X] :=
  X^(p-1) - (1 + C (p*b) * X^half p)

variable {p : ℕ} [hp : Fact p.Prime]

lemma unit_degree {R : Type*} [CommRing R] [Nontrivial R] (b : R) :
    (unitPoly p b).natDegree = p-1 := by
  rw [unitPoly, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  rw [natDegree_one, natDegree_X_pow, max_lt_iff]
  have h := hp.out.one_lt
  exact ⟨by omega, lt_of_le_of_lt (natDegree_C_mul_le _ _) (by
    rw [natDegree_X_pow, half]
    omega)⟩

private lemma unit_residue (b : ℤ_[p]) (r : (ZMod p)ˣ) :
    ∃ z : ℤ_[p], z^(p-1) = 1 + p*b*z^half p ∧ PadicInt.toZMod z = r := by
  let a := ((r : ZMod p).val : ℤ_[p])
  have ha : PadicInt.toZMod a = r := by simp [a]
  have hm : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.out.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hd : ‖aeval a (derivative (unitPoly p b))‖ = 1 := by
    apply norm_one_of_residue
    simp [unitPoly, derivative_X_pow, derivative_mul, ha, hm, r.ne_zero]
  have he : ‖aeval a (unitPoly p b)‖ < ‖aeval a (derivative (unitPoly p b))‖ ^ 2 := by
    rw [hd, one_pow, norm_lt_one_iff_residue_zero]
    simp [unitPoly, ha, ZMod.pow_card_sub_one_eq_one r.ne_zero]
  obtain ⟨z,hz,hza,_⟩ := hensels_lemma he
  rw [hd, norm_lt_one_iff_residue_zero, map_sub, sub_eq_zero, ha] at hza
  exact ⟨z, by simpa [unitPoly, sub_eq_zero] using hz, hza⟩

lemma unit_split (b : ℤ_[p]) {z : PadicAlgCl p}
    (hz : z^(p-1) = 1 + p*includeInt p b*z^half p) :
    ∃ y : ℤ_[p], includeInt p y = z := by
  choose t ht ht' using unit_residue b
  let f := fun r ↦ includeInt p (t r)
  have hi : Function.Injective f := by
    intro i j he
    have hij := PadicInt.coe_inj.mp ((algebraMap ℚ_[p] (PadicAlgCl p)).injective
      (show algebraMap ℚ_[p] (PadicAlgCl p) (t i : ℚ_[p]) =
        algebraMap ℚ_[p] (PadicAlgCl p) (t j : ℚ_[p]) from he))
    exact Units.ext ((ht' i).symm.trans ((congrArg _ hij).trans (ht' j)))
  let P := unitPoly p (includeInt p b)
  have hd : P.natDegree = p-1 := unit_degree _
  have hn := ne_zero_of_natDegree_gt ((Nat.sub_pos_of_lt hp.out.one_lt).trans_eq hd.symm)
  have hr (x : PadicAlgCl p) :
      x ∈ P.roots.toFinset ↔ x^(p-1) = 1 + p*includeInt p b*x^half p := by
    rw [Multiset.mem_toFinset, mem_roots hn]
    simp [P, IsRoot, unitPoly, sub_eq_zero]
  have hs : univ.image f = P.roots.toFinset := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨r,_,rfl⟩ := mem_image.mp hx
      rw [hr]
      simpa only [f, map_pow, map_add, map_one, map_mul, map_natCast] using
        congrArg (includeInt p) (ht r)
    · rw [card_image_of_injective _ hi, card_univ, ZMod.card_units_eq_totient,
        Nat.totient_prime hp.out]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans_eq hd)
  obtain ⟨r,_,he⟩ := mem_image.mp (hs.symm ▸ (hr z).mpr hz : z ∈ univ.image f)
  exact ⟨t r,he⟩

end TruthMines.Results.Fili
