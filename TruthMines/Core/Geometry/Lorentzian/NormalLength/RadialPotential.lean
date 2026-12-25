module

public import TruthMines.Core.Geometry.Lorentzian.NormalLength.Paths
public import TruthMines.Core.Geometry.Lorentzian.NormalLength.ReverseSchwarz
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The proper-time potential on a genuine normal region

All calculations are carried out on a native smooth causal piece staying
in the real normal chart. Its logarithm satisfies the established closed
radial cone preservation theorem. The actual Gauss pairing differentiates
its base radial squared time, giving the native reverse Schwarz estimate.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CausalRelations

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {p : M}

/-- A native causal piece in the normal region, with its initial point
in the closed radial future cone. All curve and velocity fields are
those of the existing smooth piece. -/
structure NormalCausalPiece (N : NormalChartAt G p) (T : TimeOrientation G)
    (r q : M) where
  piece : SmoothCurvePiece I₀ r q
  causal : piece.IsFutureCausal T
  inside : MapsTo piece.curve (Icc piece.start piece.finish) N.exp.target
  startCone : G.FutureCausalAt (T.field p) (N.exp.symm r)

namespace NormalCausalPiece

variable {N : NormalChartAt (E := E) (M := M) G p} {T : TimeOrientation G} {r q : M}
variable (P : NormalCausalPiece N T r q)

abbrev a : ℝ := P.piece.start
abbrev b : ℝ := P.piece.finish

/-- The actual coordinate logarithm of the original curve. -/
def position : ℝ → E := (N.exp.symm : M → E) ∘ P.piece.curve

/-- The sign-reversed squared norm of the genuine radial vector at the base. -/
def timeSquare (t : ℝ) : ℝ := -G.form p (P.position t) (P.position t)

/-- The radial proper-time potential. -/
def potential (t : ℝ) : ℝ := Real.sqrt (P.timeSquare t)

/-- Half the derivative of the radial squared time, in the base pairing. -/
def rate (t : ℝ) : ℝ := -G.form p (P.position t) (deriv P.position t)

/-- The genuine proper-time speed of the original tangent curve. -/
def speed (t : ℝ) : ℝ :=
  Real.sqrt (-G.form (P.piece.curve t) (curveVelocity (I := I₀) P.piece.curve t)
    (curveVelocity (I := I₀) P.piece.curve t))

theorem position_start : P.position P.a = N.exp.symm r :=
  congrArg (fun y : M => N.exp.symm y) P.piece.start_eq

theorem position_finish : P.position P.b = N.exp.symm q :=
  congrArg (fun y : M => N.exp.symm y) P.piece.finish_eq

theorem position_data (t : ℝ) (ht : t ∈ Icc P.a P.b) :
    ContDiffAt ℝ ∞ P.position t ∧ P.position t ∈ N.exp.source ∧
      N.exp (P.position t) = P.piece.curve t ∧
      mfderiv I₀ I₀ (N.exp : E → M) (P.position t) (deriv P.position t) =
        curveVelocity (I := I₀) P.piece.curve t :=
  N.piece_chart_data P.piece P.inside t ht

theorem position_causal (t : ℝ) (ht : t ∈ Icc P.a P.b) :
    G.FutureCausalAt (T.field (N.exp (P.position t)))
      (mfderiv I₀ I₀ (N.exp : E → M) (P.position t) (deriv P.position t)) ∧
    mfderiv I₀ I₀ (N.exp : E → M) (P.position t) (deriv P.position t) ≠ 0 := by
  obtain ⟨_,_,eq,vel⟩ := P.position_data t ht
  rw [vel,eq]
  exact P.causal t ht

/-- Every prefix of the real piece remains in the closed radial cone. -/
theorem closed_cone (t : ℝ) (ht : t ∈ Icc P.a P.b) :
    G.FutureCausalAt (T.field p) (P.position t) := by
  have sub : Icc P.a t ⊆ Icc P.a P.b := Icc_subset_Icc_right ht.2
  apply N.causal_preserves_closed T ht.1 P.position
    (fun s hs => (P.position_data s (sub hs)).1)
    (fun s hs => (P.position_data s (sub hs)).2.1)
    (fun s hs => (P.position_causal s (sub hs)).1)
  rw [P.position_start]
  exact P.startCone

theorem timeSquare_nonneg (t : ℝ) (ht : t ∈ Icc P.a P.b) :
    0 ≤ P.timeSquare t := neg_nonneg.mpr (P.closed_cone t ht).1

theorem radial_future (t : ℝ) (ht : t ∈ Icc P.a P.b) :
    G.FutureCausalAt (T.field (N.exp (P.position t)))
      (mfderiv I₀ I₀ (N.exp : E → M) (P.position t) (P.position t)) := by
  have h := N.radial_future T (P.position_data t ht).2.1 (P.closed_cone t ht)
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  rw [show (1:ℝ) • P.position t = P.position t from one_smul ℝ _] at h
  exact h

theorem rate_actual (t : ℝ) (ht : t ∈ Icc P.a P.b) :
    P.rate t = -G.form (N.exp (P.position t))
      (mfderiv I₀ I₀ (N.exp : E → M) (P.position t) (P.position t))
      (mfderiv I₀ I₀ (N.exp : E → M) (P.position t) (deriv P.position t)) := by
  have h := N.gauss (P.position t) (P.position_data t ht).2.1 1 (deriv P.position t)
  rw [one_smul] at h
  exact congrArg Neg.neg h.symm

theorem radial_square (t : ℝ) (ht : t ∈ Icc P.a P.b) :
    G.form (N.exp (P.position t))
      (mfderiv I₀ I₀ (N.exp : E → M) (P.position t) (P.position t))
      (mfderiv I₀ I₀ (N.exp : E → M) (P.position t) (P.position t)) =
       -P.timeSquare t := by
  have h := N.radial_square (P.position_data t ht).2.1
    (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  rw [show (1:ℝ) • P.position t = P.position t from one_smul ℝ _] at h
  simpa only [timeSquare,neg_neg] using h

theorem speed_actual (t : ℝ) (ht : t ∈ Icc P.a P.b) :
    P.speed t = Real.sqrt (-G.form (N.exp (P.position t))
      (mfderiv I₀ I₀ (N.exp : E → M) (P.position t) (deriv P.position t))
      (mfderiv I₀ I₀ (N.exp : E → M) (P.position t) (deriv P.position t))) := by
  obtain ⟨_,_,eq,vel⟩ := P.position_data t ht
  rw [vel,eq]
  rfl

theorem rate_nonneg (t : ℝ) (ht : t ∈ Icc P.a P.b) : 0 ≤ P.rate t := by
  rw [P.rate_actual t ht]
  exact neg_nonneg.mpr (G.future_pair_nonpos (T.timelike _) (P.radial_future t ht)
    (P.position_causal t ht).1)

theorem rate_speed_bound (t : ℝ) (ht : t ∈ Icc P.a P.b) :
    P.potential t*P.speed t ≤ P.rate t := by
  have h := G.reverse_schwarz (T.timelike _) (P.radial_future t ht) (P.position_causal t ht).1
  rw [P.radial_square t ht,neg_neg,←P.speed_actual t ht,←P.rate_actual t ht] at h
  exact h

theorem hasDerivAt_timeSquare (t : ℝ) (ht : t ∈ Icc P.a P.b) :
    HasDerivAt P.timeSquare (2*P.rate t) t := by
  have h := N.square_derivative ((P.position_data t ht).1.differentiableAt (by simp)).hasDerivAt
    (P.position_data t ht).2.1
  convert h.neg using 1
  · rfl
  · rw [P.rate_actual t ht]
    ring

theorem timeSquare_continuousOn : ContinuousOn P.timeSquare (Icc P.a P.b) :=
  fun t ht => (P.hasDerivAt_timeSquare t ht).continuousAt.continuousWithinAt

theorem speed_continuousOn : ContinuousOn P.speed (Icc P.a P.b) := by
  let B := AtlasChart.metricInChart G.toPseudoRiemannianMetric N.exp.symm
  have pc : ContinuousOn P.position (Icc P.a P.b) :=
    fun t ht => (P.position_data t ht).1.continuousAt.continuousWithinAt
  have dc : ContinuousOn (fun t => deriv P.position t) (Icc P.a P.b) := by
    intro t ht
    change ContinuousWithinAt (fun t => fderiv ℝ P.position t (1:ℝ)) _ _
    exact (((P.position_data t ht).1.continuousAt_fderiv (by simp)).clm_apply
      continuousAt_const).continuousWithinAt
  have bc : ContinuousOn (fun t => B (P.position t)) (Icc P.a P.b) :=
    (AtlasChart.metricInChart_smooth G.toPseudoRiemannianMetric N.exp.symm N.atlas).continuousOn.comp pc
      (fun t ht => (P.position_data t ht).2.1)
  have eq (t : ℝ) (ht : t ∈ Icc P.a P.b) :
      P.speed t = Real.sqrt (-B (P.position t) (deriv P.position t) (deriv P.position t)) := by
    rw [P.speed_actual t ht]
    have h := metric_pair G N.exp.symm N.atlas (P.position_data t ht).2.1
      (deriv P.position t) (deriv P.position t)
    change B (P.position t) (deriv P.position t) (deriv P.position t) = _ at h
    rw [h]
    rfl
  exact (Real.continuous_sqrt.comp_continuousOn ((bc.clm_apply dc).clm_apply dc).neg).congr eq

/-- A nonzero future causal piece cannot revisit the base point at an
interior parameter while staying in the closed radial cone. -/
theorem position_ne_zero_inside (t : ℝ) (ht : t ∈ Ioo P.a P.b) : P.position t ≠ 0 := by
  intro zero
  let l : E →L[ℝ] ℝ := G.form p (T.field p)
  let f : ℝ → ℝ := fun s => l (P.position s)
  have f0 : f t = 0 := by change l (P.position t) = 0; rw [zero,map_zero]
  have max : IsLocalMax f t := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [f0]
    exact (P.closed_cone s (Ioo_subset_Icc_self hs)).2
  have hd := l.hasFDerivAt.comp_hasDerivAt t
    ((P.position_data t (Ioo_subset_Icc_self ht)).1.differentiableAt (by simp)).hasDerivAt
  have zero' := max.hasDerivAt_eq_zero hd
  have h := P.position_causal t (Ioo_subset_Icc_self ht)
  rw [zero,N.exp_zero,N.derivative_zero] at h
  change G.FutureCausalAt (T.field p) (deriv P.position t) ∧ deriv P.position t ≠ 0 at h
  have neg := G.pair_neg_of_future (T.timelike p) (T.timelike p) (T.timelike p) h.1 h.2
  change G.form p (T.field p) (deriv P.position t) = 0 at zero'
  exact neg.ne zero'

/-- At an interior parameter where radial squared time is zero, the
causal tangent has zero proper-time speed. -/
theorem speed_zero_of_timeSquare_zero (t : ℝ) (ht : t ∈ Ioo P.a P.b)
    (zero : P.timeSquare t = 0) : P.speed t = 0 := by
  have hi := Ioo_subset_Icc_self ht
  have min : IsLocalMin P.timeSquare t := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [zero]
    exact P.timeSquare_nonneg s (Ioo_subset_Icc_self hs)
  have dr := min.hasDerivAt_eq_zero (P.hasDerivAt_timeSquare t hi)
  have rate0 : P.rate t = 0 := by linarith
  have h := P.position_causal t hi
  let y := N.exp (P.position t)
  let v := mfderiv I₀ I₀ (N.exp : E → M) (P.position t) (deriv P.position t)
  let u := mfderiv I₀ I₀ (N.exp : E → M) (P.position t) (P.position t)
  have sq : G.form y v v = 0 := by
    refine le_antisymm h.1.1 ?_
    by_contra! neg
    have orient := G.pair_neg_of_future (T.timelike y) (T.timelike y) (T.timelike y) h.1 h.2
    have rad := P.radial_future t hi
    have nonzero := N.derivative_ne_zero (P.position_data t hi).2.1 (P.position_ne_zero_inside t ht)
    have mix := G.pair_neg_of_future (T.timelike y) neg orient rad nonzero
    rw [G.symmetric] at mix
    have actual := P.rate_actual t hi
    change P.rate t = -G.form y u v at actual
    rw [rate0] at actual
    linarith
  rw [P.speed_actual t hi]
  change Real.sqrt (-G.form y v v) = 0
  rw [sq,neg_zero,Real.sqrt_zero]

end NormalCausalPiece
end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
