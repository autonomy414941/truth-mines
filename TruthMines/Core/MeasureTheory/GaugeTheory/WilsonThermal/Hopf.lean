module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Domination
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Kernel
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Top

/-!
# Hopf's eigenvalue ratio bound on the physical Wilson transfer
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal

open scoped InnerProductSpace
open WilsonTransfer
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open _root_.MeasureTheory
open scoped ENNReal

variable {N : ℕ} {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {β : ℝ}

/-- The single linear constraint annihilating the rank-one comparison. -/
def boundaryIntegral (β : ℝ) : gaugeFixed (S := S) (N := N) →ₗ[ℂ] ℂ where
  toFun f := ∫ V, (boundary β V : ℂ) * f.1 V ∂(sunProductHaar N (SliceLink S))
  map_add' f g := by
    have hf := integrable_weight ((Lp.memLp f.1).integrable (by norm_num)) (boundary β)
    have hg := integrable_weight ((Lp.memLp g.1).integrable (by norm_num)) (boundary β)
    rw [← integral_add hf hg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f.1 g.1] with V hv
    change (boundary β V : ℂ) * (f.1 + g.1) V = _
    rw [hv, Pi.add_apply, mul_add]
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f.1] with V hv
    change (boundary β V : ℂ) * (c • f.1) V = _
    rw [hv, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem transfer_ae (hβ : 0 ≤ β) (f : gaugeFixed (S := S) (N := N)) :
    ((spatialPhysicalWilsonTransfer β f).1 : SliceSpace S N → ℂ)
      =ᵐ[sunProductHaar N (SliceLink S)]
      fun U => ∫ V, (kernel β U V : ℂ) * f.1 V ∂(sunProductHaar N (SliceLink S)) := by
  rw [coe_spatialPhysicalWilsonTransfer]
  refine (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞))
    (sunProductHaar N (SliceLink S)) (𝕜 := ℂ)
    (gaussContinuous (wilsonTransferContinuous β (sliceWeight β) f.1))).trans ?_
  exact Filter.Eventually.of_forall fun U => by
    simp only [gaussContinuous_wilsonTransfer_integral hβ, kernel_complex]

theorem contract_on_boundary (hβ : 0 ≤ β)
    (f : gaugeFixed (S := S) (N := N)) (hf : boundaryIntegral β f = 0) :
    ∃ g : gaugeFixed (S := S) (N := N), ‖g‖ = ‖f‖ ∧
      ‖spatialPhysicalWilsonTransfer β f‖ ≤ hopfRatio S β * ‖spatialPhysicalWilsonTransfer β g‖ := by
  obtain ⟨g, hnorm, hg⟩ := exists_gauge_modulus f
  refine ⟨g, hnorm, ?_⟩
  have hb := (hopfRatio_mem S hβ).1
  let T := spatialPhysicalWilsonTransfer (S := S) (N := N) β
  change ‖(T f).1‖ ≤ hopfRatio S β * ‖(T g).1‖
  rw [← Real.norm_of_nonneg hb, ← Complex.norm_real, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [transfer_ae hβ f, transfer_ae hβ g,
    Lp.coeFn_smul (hopfRatio S β : ℂ) (T g).1] with U h₁ h₂ h₃
  rw [h₃, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hb]
  change ‖(T f).1 U‖ ≤ hopfRatio S β * ‖(T g).1 U‖
  have hcomp := integral_comparison ((Lp.memLp f.1).integrable (by norm_num))
    hg ⟨kernel β U, kernel_continuous hβ U⟩ (boundary β) hb
    (c := (1 - hopfRatio S β) * boundary β U) (kernel_comparison hβ U) hf
  exact (congrArg norm h₁).le.trans (hcomp.trans_eq (congrArg
    (fun z : ℂ => hopfRatio S β * ‖z‖) h₂.symm))

/-- The physical Wilson transfer has a unique maximal mode on every
fixed spatial box. All the other eigenvalues satisfy the stated ratio
bound, including arbitrary multiplicities on the excited subspace. -/
theorem exists_wilson_vacuum (N : ℕ) (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (hβ : 0 ≤ β) :
    let T := transfer N S hβ
    ∃ i, 0 < T.value i ∧ (∀ j, T.value j ≤ T.value i) ∧
      ∀ j, j ≠ i → T.value j ≤ hopfRatio S β * T.value i := by
  let T := transfer N S hβ
  obtain ⟨i, hi, htop⟩ := T.exists_top
  refine ⟨i, hi, htop, ?_⟩
  have hb := hopfRatio_mem S hβ
  intro j hne
  refine T.ratio_of_hyperplane hi htop (boundaryIntegral β) hb.1 hb.2 ?_ hne
  intro f hf
  simp only [T, op_eq]
  exact contract_on_boundary hβ f hf

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal
