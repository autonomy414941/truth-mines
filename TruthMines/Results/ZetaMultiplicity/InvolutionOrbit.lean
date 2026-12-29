module

public import TruthMines.Results.ZetaMultiplicity.Diagonal
import all TruthMines.Results.ZetaMultiplicity.StronglyReal
import all TruthMines.Results.ZetaMultiplicity.SplitTorus

/-!
# Counting involutions in the subgroup

Fix one involution. Any other involution either commutes with it or
is conjugate to it within the subgroup, since their product then has
odd order. In coordinates at the fixed point, the relative normalizer
of the translation subgroup is precisely the upper triangular part.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical
open Matrix Subgroup Finset

namespace TruthMines.ZetaMultiplicity.Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H : Subgroup SL(2,F)} {x y g : SL(2,F)}

theorem involution_alternative (hx : x*x = 1) (hy : y*y = 1) (ha : x ∈ H) (hb : y ∈ H) :
    Commute x y ∨ ∃ w : H, MulAut.conj w.val y = x := by
  by_cases h : (x*y)*(x*y) = 1
  · have e := inv_eq_of_mul_eq_one_right h
    rw [_root_.mul_inv_rev, inv_eq_of_mul_eq_one_right hy, inv_eq_of_mul_eq_one_right hx] at e
    exact Or.inl e.symm
  obtain ⟨k,hk⟩ := odd_order (mt (involution_iff _).mpr h)
  have he : MulAut.conj x (x*y) = (x*y)⁻¹ := by
    rw [MulAut.conj_apply, ← mul_assoc, hx,one_mul,_root_.mul_inv_rev,inv_eq_of_mul_eq_one_right hy]
  have hw : (x*y)^k * x * ((x*y)^k)⁻¹ = y := by
    have hm : (x*y)^k * (x*y)^k = (x*y)⁻¹ := by
      rw [← pow_add, ← two_mul, ← mul_eq_one_iff_eq_inv, ← pow_succ, ← hk, pow_orderOf_eq_one]
    have he' : x * ((x*y)^k)⁻¹ = (x*y)^k * x := by
      have hh := congrArg (fun z => (z ^ k)⁻¹) he
      rw [← map_pow, ← map_inv, MulAut.conj_apply, mul_inv_eq_iff_eq_mul, inv_pow, inv_inv] at hh
      exact hh
    rw [mul_assoc, he', ← mul_assoc, hm, _root_.mul_inv_rev, inv_mul_cancel_right,
      inv_eq_of_mul_eq_one_right hy]
  refine Or.inr ⟨⟨_, H.inv_mem (H.pow_mem (H.mul_mem ha hb) k)⟩,?_⟩
  exact (congrArg (MulAut.conj ((x*y)^k)⁻¹) hw.symm).trans (by rw [MulAut.conj_apply, inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left])

omit [Fintype F] [CharP F 2] in
theorem borel_of_transport (hx : x ∈ translations F) (hn : x ≠ 1)
    (hy : MulAut.conj g x ∈ translations F) : g ∈ borel F := by
  obtain ⟨b,rfl⟩ := hx
  obtain ⟨d,hd⟩ := hy
  rw [MulAut.conj_apply, eq_comm, mul_inv_eq_iff_eq_mul] at hd
  have he := congrArg (fun z : SL(2,F) => z.val 1 1) hd
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at he
  simp [upper] at he
  have hb : b ≠ 0 := fun h => hn (h ▸ upper_one)
  have hz : g 1 0 = 0 := he.resolve_right hb
  obtain ⟨a,ha⟩ := Odd.upper_of_zero hz
  exact ⟨a,_,ha.symm⟩

omit [Fintype F] [CharP F 2] in
theorem borel_transport (hg : g ∈ borel F) (hx : x ∈ translations F) :
    MulAut.conj g x ∈ translations F := by
  obtain ⟨a,b,rfl⟩ := hg
  obtain ⟨c,rfl⟩ := hx
  rw [MulAut.conj_apply,upper_inv,upper_mul,upper_mul,mul_one,mul_inv_cancel]
  exact ⟨_,rfl⟩

end TruthMines.ZetaMultiplicity.Split
