module

public import TruthMines.Results.FesenkoCentralZeros.AtOne
public import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial

/-!
# The unit contribution from the global Tate zeta integral
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

open NumberField Complex
open TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

variable (K : Type) [Field K] [NumberField K]

private theorem gamma_zero (w : InfinitePlace K) :
    1 ≤ meromorphicOrderAt (fun s ↦ ((1 : Hecke K).gammaFactor w s)⁻¹) 0 := by
  have ha := ((1 : Hecke K).differentiable_gammaFactor_inv w).analyticAt 0
  have he : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.mpr ⟨0, by simp⟩
  have hz : ((1 : Hecke K).gammaFactor w 0)⁻¹ = 0 := by
    unfold Hecke.gammaFactor
    split
    · simp [Hecke.parityBit_one, he]
    · simp [← Gammaℝ_mul_Gammaℝ_add_one, he]
  rw [ha.meromorphicOrderAt_eq]
  have hn := ha.analyticOrderAt_ne_zero.mpr hz
  generalize analyticOrderAt (fun s ↦ ((1 : Hecke K).gammaFactor w s)⁻¹) 0 = k at hn ⊢
  rcases eq_or_ne k ⊤ with h|h
  · simp [h]
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp h
  rw [ENat.map_natCast, ← WithTop.coe_one, WithTop.coe_le_coe]
  have hp : n ≠ 0 := fun h0 ↦ hn (by simp [h0])
  omega

private theorem inv_arch_order :
    ↑(Fintype.card (InfinitePlace K)) ≤ meromorphicOrderAt (1 : Hecke K).invArch 0 := by
  unfold Hecke.invArch
  rw [meromorphicOrderAt_fun_prod (fun w _ ↦
    (((1 : Hecke K).differentiable_gammaFactor_inv w).analyticAt 0).meromorphicAt)]
  simpa using sum_le_sum (s := univ) (fun w _ ↦ gamma_zero K w)

theorem shifted_order :
    ↑(NumberField.Units.rank K) ≤
      analyticOrderAt (fun s : ℂ ↦ meromorphicZeta (poleCleared K) (s-1)) 1 := by
  let := Thesis.assemblyStepLTheory.{0}
  have hh : ((NumberField.Units.rank K : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (meromorphicZeta (poleCleared K)) 0 := by
    rw [(pole_cleared_spec K).meromorphicZeta_eq_L, Hecke.L_empty_order]
    refine le_trans ?_ (add_le_add (inv_arch_order K) ((1 : Hecke K).test_standard.Z_order (.inl rfl)))
    rw [← WithTop.coe_natCast, ← WithTop.coe_add, WithTop.coe_le_coe, NumberField.Units.rank]
    have hp := Fintype.card_pos (α := InfinitePlace K)
    omega
  have ha : AnalyticAt ℂ (fun s : ℂ ↦ s-1) 1 := analyticAt_id.sub analyticAt_const
  change _ ≤ analyticOrderAt (meromorphicZeta (poleCleared K) ∘ (fun s : ℂ ↦ s-1)) 1
  have hd : deriv (fun s : ℂ ↦ s-1) 1 ≠ 0 := by simp
  rw [analyticOrderAt_comp_of_deriv_ne_zero ha hd, sub_self]
  rw [((pole_cleared_spec K).analyticAt (by norm_num : (0:ℂ) ≠ 1)).meromorphicOrderAt_eq] at hh
  generalize analyticOrderAt (meromorphicZeta (poleCleared K)) 0 = k at hh ⊢
  rcases eq_or_ne k ⊤ with h|h
  · simp [h]
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp h
  rw [ENat.map_natCast, WithTop.coe_le_coe] at hh
  exact_mod_cast hh

end TruthMines.Results.FesenkoCentralZeros
