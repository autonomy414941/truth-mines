module

public import TruthMines.Core.Geometry.Lorentzian.NormalCausality.Basic
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.ChartCurves
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-! # Causal orientation of the actual radial geodesics

Gauss's lemma preserves the square of a radially transported vector all
the way from the origin. The future pairing cannot change sign along its
radial line, since a nonzero causal vector is never perpendicular to a
timelike observer. This identifies the causal character of the real radial
curve, not merely of a vector in a fixed model form.
-/

@[expose] public noncomputable section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open CausalRelations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
namespace NormalChartAt
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {p : M} (N : NormalChartAt G p)

theorem radial_mem {v : E} (hv : v ∈ N.exp.source) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    s • v ∈ N.exp.source :=
  N.star_source.smul_mem hv hs.1 hs.2

theorem exp_target_mem : p ∈ N.exp.target :=
  (congrArg (fun q : M => q ∈ N.exp.target) N.exp_zero).mp (N.exp.map_source N.zero_source)

theorem symm_base : N.exp.symm p = 0 := by
  exact (congrArg (fun q : M => N.exp.symm q) N.exp_zero.symm).trans
    (N.exp.left_inv N.zero_source)

/-- The derivative of the genuine exponential chart has no nonzero
kernel vector at any point in its domain. -/
theorem derivative_ne_zero {y v : E} (hy : y ∈ N.exp.source) (hv : v ≠ 0) :
    mfderiv I₀ I₀ (N.exp : E → M) y v ≠ 0 := by
  intro hz
  have eq := AtlasChart.field_eq_inverse_derivative N.exp.symm N.atlas hy v
  have push := AtlasChart.push_field N.exp.symm N.atlas v (N.exp.map_source hy)
  change AtlasChart.field N.exp.symm v (N.exp y) = mfderiv I₀ I₀ (N.exp : E → M) y v at eq
  rw [eq,hz,map_zero] at push
  exact hv push.symm

/-- The same base vector has the same squared norm along the radial line. -/
theorem radial_square {v : E} (hv : v ∈ N.exp.source) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    G.form (N.exp (s • v))
      (mfderiv I₀ I₀ (N.exp : E → M) (s • v) v)
      (mfderiv I₀ I₀ (N.exp : E → M) (s • v) v) = G.form p v v := by
  by_cases zero : s = 0
  · subst s
    rw [zero_smul,N.derivative_zero]
    change G.form (N.exp 0) v v = G.form p v v
    rw [N.exp_zero]
  · have h := N.gauss (s • v) (N.radial_mem hv hs) s⁻¹ v
    rw [smul_smul,inv_mul_cancel₀ zero,one_smul] at h
    exact h

/-- In particular the radial derivative of a nonzero future causal vector
is strictly future-directed on the whole radial segment. -/
theorem radial_future_pair (T : TimeOrientation G) {v : E} (hv : v ∈ N.exp.source)
    (hc : G.FutureCausalAt (T.field p) v) (hn : v ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    G.form (N.exp (t • v)) (T.field (N.exp (t • v)))
      (mfderiv I₀ I₀ (N.exp : E → M) (t • v) v) < 0 := by
  let f : ℝ → ℝ := fun s => G.form (N.exp (s • v)) (T.field (N.exp (s • v)))
    (mfderiv I₀ I₀ (N.exp : E → M) (s • v) v)
  let b : Icc (0:ℝ) 1 → M := fun s => N.exp (s.1 • v)
  have cb : Continuous b := continuous_iff_continuousAt.2 fun s => by
    have he := (contMDiffAt_symm_of_mem_maximalAtlas N.atlas (N.radial_mem hv s.2)).continuousAt
    change ContinuousAt (N.exp : E → M) (s.1 • v) at he
    have arg : Continuous (fun z : Icc (0:ℝ) 1 => z.1 • v) :=
      continuous_subtype_val.smul continuous_const
    exact ContinuousAt.comp (f := fun z : Icc (0:ℝ) 1 => z.1 • v)
      (g := (N.exp : E → M)) he arg.continuousAt
  have cf : Continuous (fun s : Icc (0:ℝ) 1 => TotalSpace.mk' E (b s)
      (AtlasChart.field N.exp.symm v (b s))) := continuous_iff_continuousAt.2 fun s => by
    change ContinuousAt ((fun q : M => TotalSpace.mk' E q (AtlasChart.field N.exp.symm v q)) ∘ b) s
    have h := AtlasChart.field_smooth N.exp.symm N.atlas v (N.exp.map_source (N.radial_mem hv s.2))
    exact ContinuousAt.comp (f := b)
      (g := fun q : M => TotalSpace.mk' E q (AtlasChart.field N.exp.symm v q))
      h.continuousAt cb.continuousAt
  have cont' := G.toPseudoRiemannianMetric.continuous_pair cb (T.continuous.comp cb) cf
  have eq : (fun s : Icc (0:ℝ) 1 => G.form (b s) (T.field (b s))
      (AtlasChart.field N.exp.symm v (b s))) = fun s => f s.1 := by
    funext s
    change G.form (N.exp (s.1 • v)) (T.field (N.exp (s.1 • v)))
      (AtlasChart.field N.exp.symm v (N.exp (s.1 • v))) = f s.1
    have fld := AtlasChart.field_eq_inverse_derivative N.exp.symm N.atlas (N.radial_mem hv s.2) v
    change AtlasChart.field N.exp.symm v (N.exp (s.1 • v)) =
      mfderiv I₀ I₀ (N.exp : E → M) (s.1 • v) v at fld
    rw [fld]
  rw [eq] at cont'
  have cont : ContinuousOn f (Icc (0:ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.2 cont'
  have ne (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : f s ≠ 0 := by
    intro hz
    have pos := ObserverFrame.positive_perpendicular G (T.timelike (N.exp (s • v)))
      (N.derivative_ne_zero (N.radial_mem hv hs) hn) hz
    rw [N.radial_square hv hs] at pos
    exact pos.not_ge hc.1
  have f0 : f 0 = G.form p (T.field p) v := by
    dsimp only [f]
    rw [zero_smul,N.derivative_zero]
    change G.form (N.exp 0) (T.field (N.exp 0)) v = G.form p (T.field p) v
    rw [N.exp_zero]
  have f0neg : f 0 < 0 := by
    rw [f0]
    apply lt_of_le_of_ne hc.2
    intro eq0
    exact (ObserverFrame.positive_perpendicular G (T.timelike p) hn eq0).not_ge hc.1
  change f t < 0
  by_contra! bad
  have iv := intermediate_value_Icc ht.1 (cont.mono (Icc_subset_Icc_right ht.2))
  obtain ⟨s,hs,hfs⟩ := iv (show (0:ℝ) ∈ Icc (f 0) (f t) from ⟨f0neg.le,bad⟩)
  exact ne s (Icc_subset_Icc_right ht.2 hs) hfs

/-- The radial vector at the endpoint lies in the native closed future cone. -/
theorem radial_future (T : TimeOrientation G) {v : E} (hv : v ∈ N.exp.source)
    (hc : G.FutureCausalAt (T.field p) v) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    G.FutureCausalAt (T.field (N.exp (t • v)))
      (mfderiv I₀ I₀ (N.exp : E → M) (t • v) v) := by
  by_cases hz : v = 0
  · simp [hz,LorentzianMetric.FutureCausalAt]
  exact ⟨(N.radial_square hv ht).trans_le hc.1,(N.radial_future_pair T hv hc hz ht).le⟩

/-- The actual radial curve, with smooth extensions at both endpoints. -/
def radialPiece (v : E) (hv : v ∈ N.exp.source) :
    SmoothCurvePiece I₀ p (N.exp v) where
  start := 0
  finish := 1
  ordered := zero_lt_one
  curve := fun t => N.exp (t • v)
  start_eq := by simpa using N.exp_zero
  finish_eq := by simp
  smooth := fun t ht => (contMDiffAt_symm_of_mem_maximalAtlas N.atlas (N.radial_mem hv ht)).comp t
    (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.smul contDiffAt_const))

theorem radialPiece_velocity {v : E} (hv : v ∈ N.exp.source) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    curveVelocity (I := I₀) (N.radialPiece v hv).curve t =
      mfderiv I₀ I₀ (N.exp : E → M) (t • v) v := by
  have dx : HasDerivAt (fun s : ℝ => s • v) v t := by
    simpa using (hasDerivAt_id t).smul_const v
  have h := (contMDiffAt_symm_of_mem_maximalAtlas N.atlas (N.radial_mem hv ht)).mdifferentiableAt (by simp)
  change MDiffAt (N.exp : E → M) (t • v) at h
  unfold curveVelocity
  change mfderiv 𝓘(ℝ,ℝ) I₀ ((N.exp : E → M) ∘ fun s : ℝ => s • v) t (1:ℝ) = _
  have vel : mfderiv 𝓘(ℝ,ℝ) I₀ (fun s : ℝ => s • v) t (1:ℝ) = v := by
    rw [mfderiv_eq_fderiv]
    exact dx.deriv
  rw [mfderiv_comp_apply t h dx.differentiableAt.mdifferentiableAt,vel]

theorem radialPiece_inside {v : E} (hv : v ∈ N.exp.source) :
    MapsTo (N.radialPiece v hv).curve (Icc (N.radialPiece v hv).start (N.radialPiece v hv).finish)
      N.exp.target := fun _ ht => N.exp.map_source (N.radial_mem hv ht)

/-- The radial piece itself is future causal whenever the base vector is
nonzero future causal. -/
theorem radialPiece_causal (T : TimeOrientation G) {v : E} (hv : v ∈ N.exp.source)
    (hc : G.FutureCausalAt (T.field p) v) (hn : v ≠ 0) :
    (N.radialPiece v hv).IsFutureCausal T := by
  intro t ht
  change G.FutureCausalAt (T.field (N.exp (t • v)))
    (curveVelocity (I := I₀) (N.radialPiece v hv).curve t) ∧ _
  rw [N.radialPiece_velocity hv ht]
  exact ⟨N.radial_future T hv hc ht,N.derivative_ne_zero (N.radial_mem hv ht) hn⟩

/-- The radial piece itself is future timelike whenever the base vector
lies in the strict future timelike cone. -/
theorem radialPiece_timelike (T : TimeOrientation G) {v : E} (hv : v ∈ N.exp.source)
    (sq : G.form p v v < 0) (orient : G.form p (T.field p) v < 0) :
    (N.radialPiece v hv).IsFutureTimelike T := by
  refine ⟨fun t ht => ((N.radialPiece v hv).smooth t ht).contMDiffWithinAt,?_⟩
  intro t ht
  change G.form (N.exp (t • v)) (curveVelocity (I := I₀) (N.radialPiece v hv).curve t)
    (curveVelocity (I := I₀) (N.radialPiece v hv).curve t) < 0 ∧ _
  have hn : v ≠ 0 := fun eq => by simp [eq] at sq
  rw [N.radialPiece_velocity hv ht,N.radial_square hv ht]
  exact ⟨sq,N.radial_future_pair T hv ⟨sq.le,orient.le⟩ hn ht⟩

end NormalChartAt
end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
