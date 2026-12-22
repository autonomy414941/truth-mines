module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.Transfer

/-!
# Rank-one comparison for the projected Wilson kernel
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

/-- Ratio of the lower to upper temporal Boltzmann factors. -/
def temporalRatio (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (β : ℝ) : ℝ :=
  Real.exp (-β * (2 * Fintype.card (SliceLink S) : ℝ))

/-- Hopf's bound on the subdominant eigenvalue ratio. It depends on
all spatial links and so deteriorates as the spatial box grows. -/
def hopfRatio (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (β : ℝ) : ℝ :=
  (1 - temporalRatio S β) / (1 + temporalRatio S β)

theorem hopfRatio_mem (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (hβ : 0 ≤ β) :
    hopfRatio S β ∈ Set.Ico 0 1 := by
  have hr : 0 < temporalRatio S β := Real.exp_pos _
  have hu : temporalRatio S β ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (by positivity))
  exact ⟨div_nonneg (sub_nonneg.mpr hu) (by positivity),
    (div_lt_one (by positivity : 0 < 1 + temporalRatio S β)).mpr (by linarith)⟩

def boundary (β : ℝ) : C(SliceSpace S N, ℝ) :=
  ⟨fun U => (sliceWeight β U).re, Complex.continuous_re.comp (sliceWeight β).continuous⟩

theorem boundary_apply (β : ℝ) (U : SliceSpace S N) :
    boundary β U = Real.exp (-(spatialActionOnSlice β (sliceLift U) / 2)) := rfl

/-- The real kernel on spatial slices after integrating the temporal links. -/
def kernel (β : ℝ) (U V : SliceSpace S N) : ℝ :=
  ∫ W : SliceGaugeGroup (S := S) (N := N), slabWilsonWeight β U V W ∂(vertexHaar S N)

theorem kernel_complex (β : ℝ) (U V : SliceSpace S N) :
    (kernel β U V : ℂ) = ∫ W : SliceGaugeGroup (S := S) (N := N),
      (slabWilsonWeight β U V W : ℂ) ∂(vertexHaar S N) :=
  integral_complex_ofReal.symm

theorem kernel_continuous (hβ : 0 ≤ β) (U : SliceSpace S N) :
    Continuous (kernel β U) := by
  obtain ⟨_, _, _, _, K, _, _, _, _, _, he⟩ :=
    spatialPhysicalWilsonTransfer_squareExpansion (S := S) (N := N) hβ
  have heq : kernel β U = fun V => (K (U,V)).re := by
    funext V
    rw [he, ← kernel_complex, Complex.ofReal_re]
  rw [heq]
  exact Complex.continuous_re.comp (K.continuous.comp (continuous_const.prodMk continuous_id))

private theorem temporal_bounds (U V : SliceSpace S N)
    (W : SliceGaugeGroup (S := S) (N := N)) :
    0 ≤ temporalEnergyWithLinks U V W ∧
      temporalEnergyWithLinks U V W ≤ 2 * Fintype.card (SliceLink S) := by
  have htr (a : SUN N) : (1 - a.1.trace.re / (N : ℝ)) ∈ Set.Icc (0 : ℝ) 2 := by
    by_cases hn : N = 0
    · simp [hn]
    have ha : |a.1.trace.re / (N : ℝ)| ≤ 1 := by
      rw [abs_div, Nat.abs_cast]
      exact (div_le_one (by positivity : 0 < (N : ℝ))).mpr
        (abs_re_trace_le_dim_of_mem_unitaryGroup (Matrix.specialUnitaryGroup_le_unitaryGroup a.2))
    constructor <;> linarith [(abs_le.mp ha).1, (abs_le.mp ha).2]
  unfold temporalEnergyWithLinks
  refine ⟨Finset.sum_nonneg (fun _ _ => (htr _).1), ?_⟩
  refine (Finset.sum_le_sum (fun _ _ => (htr _).2)).trans_eq ?_
  simp [mul_comm]

private theorem slab_bounds (hβ : 0 ≤ β) (U V : SliceSpace S N)
    (W : SliceGaugeGroup (S := S) (N := N)) :
    slabWilsonWeight β U V W ∈ Set.Icc
      (temporalRatio S β * (boundary β U * boundary β V)) (boundary β U * boundary β V) := by
  have h := temporal_bounds U V W
  simp only [slabWilsonWeight, boundary_apply, temporalRatio, Set.mem_Icc, ← Real.exp_add,
    Real.exp_le_exp]
  constructor <;> nlinarith [h.1, h.2]

theorem kernel_bounds (hβ : 0 ≤ β) (U V : SliceSpace S N) :
    kernel β U V ∈ Set.Icc
      (temporalRatio S β * (boundary β U * boundary β V)) (boundary β U * boundary β V) := by
  have hw : Continuous (fun W => slabWilsonWeight β U V W) := by
    have ht : Continuous (fun W => temporalEnergyWithLinks U V W) := by
      unfold temporalEnergyWithLinks
      refine continuous_finsetSum _ fun e _ => continuous_const.sub <|
        (continuous_sun_trace_re.comp ?_).div_const _
      exact ((((continuous_apply e.1.1).mul continuous_const).mul
        (continuous_apply (shiftSite e.1.1 e.1.2)).inv).mul continuous_const)
    exact Real.continuous_exp.comp (((continuous_const.mul ht).add continuous_const).add
      continuous_const).neg
  have h := hw.integrable_of_hasCompactSupport (μ := vertexHaar S N)
    (HasCompactSupport.of_compactSpace _)
  have hl := integral_mono (integrable_const _) h (fun W => (slab_bounds hβ U V W).1)
  have hu := integral_mono h (integrable_const _) (fun W => (slab_bounds hβ U V W).2)
  simp only [integral_const, probReal_univ, one_smul] at hl hu
  exact ⟨hl, hu⟩

/-- Optimally balance the two endpoints of the elementary kernel bounds
by subtracting a multiple of the boundary rank-one kernel. -/
theorem kernel_comparison (hβ : 0 ≤ β) (U V : SliceSpace S N) :
    |kernel β U V - (1 - hopfRatio S β) * boundary β U * boundary β V| ≤
      hopfRatio S β * kernel β U V := by
  obtain ⟨hl, hu⟩ := kernel_bounds hβ U V
  have hr : 0 < temporalRatio S β := Real.exp_pos _
  rw [abs_le]
  unfold hopfRatio
  constructor
  · field_simp
    linarith only [hl]
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hu hr.le]

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal
