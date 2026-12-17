module

public import TruthMines.SpinResonance.Resample
public import TruthMines.SpinResonance.Occupation

@[expose] public noncomputable section

namespace TruthMines.SpinResonance
open scoped RealInnerProductSpace
variable {N : ℕ}

open Set MeasureTheory

private theorem action_continuous {Z : Type*} [TopologicalSpace Z]
    {w : Z → Sites N → ℝ} {u : Z → Spin N} (hw : Continuous w) (hu : Continuous u) :
    Continuous fun z => xxz (w z) (u z) := by
  simp only [xxz_action]
  apply Continuous.add
  · apply (PiLp.continuous_toLp 2 (fun _ : Config N => ℂ)).comp
      (f := fun z s => ((∑ i ∈ s, w z i) - 2) • u z s)
    apply continuous_pi
    intro s
    exact ((continuous_finsetSum _ (fun i _ => (continuous_apply i).comp hw)).sub
      continuous_const).smul ((PiLp.continuous_apply 2 _ s).comp hu)
  · exact continuous_finsetSum _ (fun j _ => hu.sub ((swapOp j).continuous_of_finiteDimensional.comp hu))

theorem collision_closed (i : Sites N) (k : ℕ) : IsClosed (collision i k) := by
  let A := Metric.closedBall (0 : Spin N) k
  have : CompactSpace A := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let s : Set ((Sites N → ℝ) × A) :=
    {p | ‖occupancy i p.2‖ = 1 ∧ xxz p.1 p.2 = (-2 : ℝ) • (p.2 : Spin N)}
  have hs : IsClosed s := by
    have hu : Continuous fun p : (Sites N → ℝ) × A => (p.2 : Spin N) :=
      continuous_subtype_val.comp continuous_snd
    exact (isClosed_eq ((occupancy i).continuous_of_finiteDimensional.comp hu).norm
      continuous_const).inter
      (isClosed_eq (action_continuous continuous_fst hu) ((continuous_const (y := (-2:ℝ))).smul hu))
  have he : collision i k = Prod.fst '' s := by
    ext w
    constructor
    · rintro ⟨u,hk,hu⟩
      exact ⟨(w,⟨u,by simpa [A, Metric.mem_closedBall] using hk⟩),hu,rfl⟩
    · rintro ⟨⟨w,u⟩,hu,rfl⟩
      exact ⟨u,by simpa only [A, Metric.mem_closedBall, dist_zero_right] using u.property,hu⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hs

def PolarizedSimple (w : Sites N → ℝ) : Prop :=
  ∀ u, xxz w u = (-2 : ℝ) • u → ∃ z : ℂ, u = z • vacuum N

theorem simple_of_no_collision {w : Sites N → ℝ} (h : ∀ i k, w ∉ collision i k) :
    PolarizedSimple w := by
  intro u hu
  have h₀ (i : Sites N) : occupancy i u = 0 := by
    by_contra hn
    let a := ‖occupancy i u‖⁻¹
    let v := a • u
    obtain ⟨k,hk⟩ := exists_nat_gt ‖v‖
    apply h i k
    refine ⟨v,hk.le,?_,?_⟩
    · unfold v a
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)
    · unfold v
      rw [map_smul, hu, smul_comm a]
  refine ⟨u ∅, PiLp.ext ?_⟩
  intro s
  by_cases hs : s = ∅
  · simp [vacuum,hs]
  · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    have hh := congrArg (fun x : Spin N => x s) (h₀ i)
    simpa [vacuum,hs,hi] using hh

/-- Simultaneous genericity in every finite open chain. No level
attraction or quantitative spectral spacing estimate is assumed. -/
theorem ae_polarized {W : ℝ} (hW : 0 < W) :
    ∀ᵐ ω ∂iid W, ∀ N, PolarizedSimple (fields N ω) := by
  apply ae_all_iff.mpr
  intro N
  apply (fields_law W N).quasiMeasurePreserving.ae
  have h : ∀ᵐ w ∂lineLaw W (N+2), ∀ (i : Sites N) (k : ℕ), w ∉ collision i k := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
    rw [ae_iff]
    simpa using resample_null hW i (collision_closed i k).measurableSet
      (fun w => (collision_finite i k w).countable)
  exact h.mono (fun _ hh => simple_of_no_collision hh)

end TruthMines.SpinResonance
