module

public import TruthMines.Results.ZetaMultiplicity.StronglyReal
import all TruthMines.Results.ZetaMultiplicity.StronglyReal
import all TruthMines.Results.ZetaMultiplicity.SplitTorus

/-! # Nonzero trace implies odd order -/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]

private theorem central_involution {x y : SL(2,F)} (hy : y*y = 1) (hn : y ≠ 1)
    (hc : Commute x y) : x*x = 1 := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (single hn hy)
  let e := (MulAut.conj g).symm
  have he : e y = upper 1 1 := by
    change (MulAut.conj g).symm y = _
    rw [MulEquiv.symm_apply_eq]
    exact hg.symm
  have hf := congrArg (fun z : SL(2,F) => z.val 0 1) (hc.map e).eq
  rw [he] at hf
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] at hf
  apply e.injective
  rw [map_mul, map_one, involution_iff]
  simp [upper] at hf
  rw [add_comm _ ((e x) 1 1)] at hf
  exact add_right_cancel hf

theorem odd_order {x : SL(2,F)} (hx : x 0 0 ≠ x 1 1) : Odd (orderOf x) := by
  apply Nat.not_even_iff_odd.mp
  rintro ⟨k, hk⟩
  have hn := orderOf_pos x
  have he : x^k * x^k = 1 := by rw [← pow_add, ← hk, pow_orderOf_eq_one]
  have hu : x^k ≠ 1 := fun h => by have := orderOf_le_of_pow_eq_one (by omega : 0 < k) h; omega
  exact hx ((involution_iff x).mp (central_involution he hu (Commute.self_pow ..)))

end TruthMines.ZetaMultiplicity.Split
