module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.MomentumCoordinates
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Smooth momentum cutoffs with genuine exponential margins on
neighborhoods of the physical forward cone. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Complex Function
open scoped Topology BigOperators InnerProductSpace ContDiff SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

private theorem smoothTransition_temperate : Function.HasTemperateGrowth Real.smoothTransition := by
  refine ⟨Real.smoothTransition.contDiff,fun n=>?_⟩
  cases n with
  | zero =>
    refine ⟨0,1,fun x=>?_⟩
    simp [norm_iteratedFDeriv_zero,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg x),
      Real.smoothTransition.le_one]
  | succ n =>
    let d := iteratedFDeriv ℝ (n+1) Real.smoothTransition
    have hd : Continuous d := (Real.smoothTransition.contDiff (n:=⊤)).continuous_iteratedFDeriv (by simp)
    have hs : support d ⊆ Icc (0:ℝ) 1 := by
      intro x hx
      by_contra h
      apply hx
      have h' : x<0 ∨ 1<x := by simpa only [mem_Icc,not_and_or,not_le] using h
      rcases h' with hlt | hgt
      · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _=>0) := by
          filter_upwards [Iio_mem_nhds hlt] with y hy
          exact Real.smoothTransition.zero_of_nonpos hy.le
        have he' := (he.iteratedFDeriv (𝕜:=ℝ) (n+1)).eq_of_nhds
        simpa [d,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)] using he'
      · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _=>1) := by
          filter_upwards [Ioi_mem_nhds hgt] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        have he' := (he.iteratedFDeriv (𝕜:=ℝ) (n+1)).eq_of_nhds
        simpa [d,iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)] using he'
    have hc : HasCompactSupport d := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hs isClosed_Icc)
    obtain ⟨x₀,hx₀⟩ := hd.norm.exists_forall_ge_of_hasCompactSupport hc.norm
    exact ⟨0,‖d x₀‖,fun x=>by simpa [d] using hx₀ x⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Smooth angular cutoff: two polynomial inequalities suffice to
retain a linear positive margin at large momenta. -/
def coneCutoff (q : E) (c : ℝ) (p : E) : ℝ :=
  Real.smoothTransition (inner ℝ q p+2) *
    Real.smoothTransition ((inner ℝ q p)^2-c^2*‖p‖^2+2)

theorem coneCutoff_temperate (q : E) (c : ℝ) :
    Function.HasTemperateGrowth (coneCutoff q c) := by
  exact (smoothTransition_temperate.comp (by fun_prop)).mul
    (smoothTransition_temperate.comp (by fun_prop))

theorem coneCutoff_eq_one (q : E) (c : ℝ) (p : E)
    (h₁ : -1≤ inner ℝ q p) (h₂ : -1≤(inner ℝ q p)^2-c^2*‖p‖^2) :
    coneCutoff q c p=1 := by
  rw [coneCutoff,Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith),mul_one]

theorem coneCutoff_nonneg (q : E) (c : ℝ) (p : E) : 0≤coneCutoff q c p :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- Even throughout the *closed* support the linear pairing is
bounded below by a positive norm margin minus a constant. -/
theorem coneCutoff_support_margin (q : E) {c : ℝ} (hc : 0<c) {p : E}
    (hp : p∈tsupport (coneCutoff q c)) : c*‖p‖-5≤ inner ℝ q p := by
  have hS : tsupport (coneCutoff q c) ⊆ {p | -2≤ inner ℝ q p ∧ -2≤(inner ℝ q p)^2-c^2*‖p‖^2} := by
    apply closure_minimal ?_
    exact (isClosed_le (continuous_const : Continuous (fun _ : E => (-2 : ℝ))) (show Continuous (fun p : E => inner ℝ q p) by fun_prop)).inter
      (isClosed_le (continuous_const : Continuous (fun _ : E => (-2 : ℝ)))
        (show Continuous (fun p : E => (inner ℝ q p)^2-c^2*‖p‖^2) by fun_prop))
    intro p hp
    have hN : coneCutoff q c p≠0 := hp
    constructor
    · by_contra! h
      apply hN
      rw [coneCutoff,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]
    · by_contra! h
      apply hN
      rw [coneCutoff,Real.smoothTransition.zero_of_nonpos (by linarith : (inner ℝ q p)^2-c^2*‖p‖^2+2≤0),mul_zero]
  obtain ⟨h₁,h₂⟩ := hS hp
  let l := inner ℝ q p
  let t := c*‖p‖
  have ht : 0≤t := by dsimp [t]; positivity
  change -2≤l at h₁
  have h₂' : t^2≤l^2+2 := by dsimp [t,l]; nlinarith
  change t-5≤l
  by_cases hl : 0≤l
  · have h : t≤l+2 := by
      by_contra! h
      nlinarith [mul_pos (show 0<t-(l+2) from sub_pos.mpr h)
        (show 0<t+(l+2) by positivity)]
    linarith
  · have hL : l^2≤4 := by nlinarith [mul_nonneg (show 0≤l+2 by linarith) (show 0≤2-l by linarith)]
    have ht3 : t≤3 := by
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0<t+3 by positivity)]
    linarith

/-- The actual open forward cone, using the equivalent strict
time-over-spatial-norm inequality. -/
def openForwardCone : Set Euclidean4 := {q | ‖spatialPart q‖<q 0}

/-- The Euclidean pairing of an interior forward vector with the
closed physical forward cone has a strict uniform norm margin. -/
theorem forwardCone_inner_margin {q : Euclidean4} (hq : q∈openForwardCone) :
    ∃ c : ℝ,0<c ∧ ∀ p∈forwardCone, c*‖p‖≤ inner ℝ q p := by
  let c := (q 0-‖spatialPart q‖)/2
  have hq' : ‖spatialPart q‖<q 0 := hq
  have hc : 0<c := by dsimp [c]; linarith
  refine ⟨c,hc,?_⟩
  intro p hp
  have hp0 : 0≤p 0 := hp.1
  have hps : ‖spatialPart p‖≤p 0 := by
    have h := hp.2
    rw [minkowskiSq_time_space] at h
    nlinarith [norm_nonneg (spatialPart p)]
  have hn : ‖p‖^2=p 0^2+‖spatialPart p‖^2 := by
    have h := spatial_inner_split p p
    simpa [real_inner_self_eq_norm_sq,pow_two] using h
  have hnp : ‖p‖≤2*p 0 := by
    nlinarith [norm_nonneg p,norm_nonneg (spatialPart p)]
  have hcs : -‖spatialPart q‖*‖spatialPart p‖≤ inner ℝ (spatialPart q) (spatialPart p) := by
    nlinarith [(abs_le.mp (abs_real_inner_le_norm (spatialPart q) (spatialPart p))).1]
  rw [spatial_inner_split]
  have hP := mul_le_mul_of_nonneg_left hnp hc.le
  have hS := mul_le_mul_of_nonneg_left hps (norm_nonneg (spatialPart q))
  dsimp [c] at *
  nlinarith

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
