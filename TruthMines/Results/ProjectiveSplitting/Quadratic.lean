module

public import TruthMines.Core.NumberTheory.TotallyPadic.Hensel

/-!
# Lifting a quadratic with two distinct residue roots

Lift one simple residue root. Reflection in the midpoint then accounts
for both solutions in the algebraic closure, including their residues.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProjectiveSplitting

open Polynomial Core.NumberTheory.TotallyPadic

variable {p : ℕ} [hp : Fact p.Prime]

lemma split_quadratic (u v t : ℤ_[p]) (r : ZMod p)
    (hr : (r-PadicInt.toZMod u)*(r-PadicInt.toZMod v) = PadicInt.toZMod t)
    (hd : (r-PadicInt.toZMod u)+(r-PadicInt.toZMod v) ≠ 0)
    {z : PadicAlgCl p} (hz : (z-includeInt p u)*(z-includeInt p v) = includeInt p t) :
    ∃ a : ℤ_[p], includeInt p a = z ∧
      (PadicInt.toZMod a = r ∨ PadicInt.toZMod a = PadicInt.toZMod u + PadicInt.toZMod v - r) := by
  let P := (X - C u)*(X - C v) - C t
  let s := (r.val : ℤ_[p])
  have hs : PadicInt.toZMod s = r := by simp [s]
  have h1 : ‖aeval s (derivative P)‖ = 1 := by
    apply norm_one_of_residue
    simpa [P,derivative_mul,hs,add_comm] using hd
  have h2 : ‖aeval s P‖ < ‖aeval s (derivative P)‖ ^ 2 := by
    rw [h1,one_pow,norm_lt_one_iff_residue_zero]
    simp [P,hs,hr]
  obtain ⟨a,ha,ha',_⟩ := hensels_lemma h2
  rw [h1,norm_lt_one_iff_residue_zero,map_sub,sub_eq_zero,hs] at ha'
  have he : (a-u)*(a-v) = t := by simpa [P,sub_eq_zero] using ha
  have H := congrArg (includeInt p) he
  rw [map_mul,map_sub,map_sub] at H
  have hh : (z-includeInt p a)*(z-(includeInt p u+includeInt p v-includeInt p a)) = 0 := by
    linear_combination hz - H
  rcases mul_eq_zero.mp hh with h|h
  · exact ⟨a,(sub_eq_zero.mp h).symm,.inl ha'⟩
  · exact ⟨u+v-a,by rw [map_sub,map_add,sub_eq_zero.mp h],
      .inr (by rw [map_sub,map_add,ha'])⟩

lemma euler_ne {r : ZMod p} (hr : r^(p/2) = -1) : r ≠ 0 := by
  rintro rfl
  rw [zero_pow (show p/2 ≠ 0 by have := hp.out.two_le; omega)] at hr
  exact neg_ne_zero.mpr one_ne_zero hr.symm

lemma split_product (hp' : 5 ≤ p) {u v : ℤ_[p]}
    (hu : PadicInt.toZMod u ^ (p/2) = -1) (hv : PadicInt.toZMod v ^ (p/2) = -1)
    {z : PadicAlgCl p} (hz : z^2 = includeInt p u * includeInt p v) :
    ∃ a : ℤ_[p], includeInt p a = z ∧ PadicInt.toZMod a ≠ 0 := by
  have hn := mul_ne_zero (euler_ne hu) (euler_ne hv)
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨r,hr⟩ := (FiniteField.isSquare_iff hc hn).mpr (by rw [ZMod.card,mul_pow,hu,hv]; simp)
  have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at hn
  have h2 : (2:ZMod p) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using (mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  obtain ⟨a,ha,ha'⟩ := split_quadratic 0 0 (u*v) r
    (by simp [hr]) (by simpa [two_mul] using mul_ne_zero h2 hr0)
    (z := z) (by simpa [sq] using hz)
  exact ⟨a,ha,by rcases ha' with h|h <;> simp [h,hr0]⟩

end TruthMines.Results.ProjectiveSplitting
