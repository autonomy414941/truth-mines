module

public import TruthMines.Core.Geometry.Lorentzian.NullOptics.Expansion
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.IntrinsicShear
public import TruthMines.Core.Geometry.Lorentzian.NullOptics.FocusingBound
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Tactic.Linarith

/-! # The null Raychaudhuri equation and its affine focusing bound

The result applies to a smooth irrotational null geodesic congruence on an
open subset of an actual four-dimensional Lorentzian manifold. All first
derivatives, curvature contractions, and null vectors use the intrinsic
metric and connection, not a coordinate or scalar proxy.

For the open-set congruence form, see Poisson, A Relativist's Toolkit,
Chapter 2. Galloway, "Maximum principles for null hypersurfaces and null
splitting theorems", Section II, derives the corresponding equation along
null hypersurface generators.
-/
@[expose] public noncomputable section
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.NullOptics
open CurvatureOperator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "Field" => PseudoRiemannianMetric.TangentField I M

/-- The ordinary geometric zero-twist condition: the restriction of the
optical bilinear form to the null hyperplane perpendicular to the
generator is symmetric. In particular it does not assume the
Raychaudhuri equation or any inequality for its derivative. -/
def IsIrrotationalOn (g : LorentzianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (K : Field) (U : Set M) : Prop :=
  ∀ p ∈ U, ∀ u v : TangentSpace I p,
    g.form p (K p) u = 0 → g.form p (K p) v = 0 →
    g.form p u (D K p v) = g.form p v (D K p u)

/-- Squared norm of the trace-free optical deformation on the spacelike
two-dimensional screen. The equality with the usual two by two shear
norm in an adapted frame follows from the trace-square identity. -/
def shearSquared (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (K : Field) (p : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I p) ((D K p).toLinearMap * (D K p).toLinearMap) -
    (expansion D K p)^2 / 2

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- For a smooth null field the optical endomorphism maps into the
null hyperplane. This follows from differentiating the null equation
with the compatible connection, not from an assumed screen matrix. -/
theorem optical_image_perpendicular (g : LorentzianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hc : g.toPseudoRiemannianMetric.Compatible D)
    (K : Field) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hK : CMDiff[U] ∞ (T% K))
    (hnull : ∀ q ∈ U, g.form q (K q) (K q) = 0) :
    ∀ v : TangentSpace I p, g.form p (K p) (D K p v) = 0 := by
  intro v
  have hd := (hK.contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have he : g.toPseudoRiemannianMetric.pairField K K =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
    filter_upwards [hU.mem_nhds hp] with q hq
    exact hnull q hq
  have h := hc p K K hd hd v
  have jet := ScalarFirstJet.Same.of_eventually (I := I) he mdifferentiableAt_const
  have z : mvfderiv I (g.toPseudoRiemannianMetric.pairField K K) p v = 0 := by
    rw [jet.derivative v, mvfderiv_const]
    rfl
  change mvfderiv I (g.toPseudoRiemannianMetric.pairField K K) p v = _ at h
  rw [z] at h
  rw [g.symmetric p (D K p v) (K p)] at h
  linarith

/-- The null Raychaudhuri equation with nonnegative shear in dimension four.
Affine parametrization, nullness and vanishing twist are the geometric
hypotheses. The Ricci term uses the actual tensor of the given Levi-Civita
connection. No frame, coordinate derivative law, optical ODE or sign
assumption on curvature is an input. -/
theorem null_raychaudhuri_eq (g : LorentzianMetric I M)
    (hdim : Module.finrank ℝ E = 4)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
    (K : Field) {U : Set M} (hU : IsOpen U) {p : M} (hp : p ∈ U)
    (hK : CMDiff[U] ∞ (T% K))
    (hne : ∀ q ∈ U, K q ≠ 0)
    (hnull : ∀ q ∈ U, g.form q (K q) (K q) = 0)
    (hgeo : ∀ q ∈ U, D K q (K q) = 0)
    (hw : IsIrrotationalOn g D K U) :
    MDiffAt (expansion D K) p ∧
    mvfderiv I (expansion D K) p (K p) =
      -(expansion D K p)^2 / 2 - shearSquared D K p -
        ricciTensor D hs ht p (K p) (K p) ∧
    0 ≤ shearSquared D K p := by
  have hr := affine_expansion_rate D hs ht K hU hp hK hgeo
  have ha := expansion_sq_le_trace_square g hdim (hne p hp) (hnull p hp)
    (D K p).toLinearMap (hgeo p hp)
    (optical_image_perpendicular g D hc K hU hp hK hnull)
    (hw p hp)
  refine ⟨hr.1, ?_, ?_⟩
  · rw [hr.2, shearSquared]
    ring
  · unfold shearSquared expansion
    linarith

/-- The exact classical bound for the remaining regular affine time of an
initially converging irrotational null geodesic. The curve is a genuine
integral curve of the null vector field, including one-sided endpoint
derivatives. Under nonnegative Ricci curvature in its null direction
it cannot remain a regular congruence through affine time
`2 / |expansion(a)|`.

This theorem rules out continued regularity of the congruence; it does
not assert incompleteness of the ambient geodesic or of spacetime. -/
theorem null_focusing_time_lt (g : LorentzianMetric I M)
    (hdim : Module.finrank ℝ E = 4)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (ht : D.torsion = 0) (hc : g.toPseudoRiemannianMetric.Compatible D)
    (K : Field) {U : Set M} (hU : IsOpen U)
    (hK : CMDiff[U] ∞ (T% K))
    (hne : ∀ q ∈ U, K q ≠ 0)
    (hnull : ∀ q ∈ U, g.form q (K q) (K q) = 0)
    (hgeo : ∀ q ∈ U, D K q (K q) = 0)
    (hw : IsIrrotationalOn g D K U)
    {a b : ℝ} (hab : a ≤ b) (γ : ℝ → M) (hγ : MapsTo γ (Icc a b) U)
    (hvel : ∀ s ∈ Icc a b, HasMFDerivWithinAt 𝓘(ℝ,ℝ) I γ (Icc a b) s
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (K (γ s))))
    (hRic : ∀ s ∈ Icc a b, 0 ≤ ricciTensor D hs ht (γ s) (K (γ s)) (K (γ s)))
    (ha : expansion D K (γ a) < 0) : b - a < -(2 / expansion D K (γ a)) := by
  let θ := (expansion D K) ∘ γ
  let d := fun s => mvfderiv I (expansion D K) (γ s) (K (γ s))
  have hRay (s : ℝ) (h : s ∈ Icc a b) :=
    null_raychaudhuri_eq g hdim D hs ht hc K hU (hγ h) hK hne hnull hgeo hw
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt θ (d s) (Icc a b) s := by
    intro s h
    have hm : HasMFDerivWithinAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) θ (Icc a b) s
        ((mfderiv I 𝓘(ℝ,ℝ) (expansion D K) (γ s)).comp
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (K (γ s)))) :=
      (hRay s h).1.hasMFDerivAt.comp_hasMFDerivWithinAt s (hvel s h)
    let T : ℝ →L[ℝ] ℝ := (mfderiv I 𝓘(ℝ,ℝ) (expansion D K) (γ s)).comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (K (γ s)))
    have H : HasFDerivWithinAt θ T (Icc a b) s := hm.hasFDerivWithinAt
    have eq : T 1 = d s := by
      change ((mfderiv I 𝓘(ℝ,ℝ) (expansion D K) (γ s)).comp
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (K (γ s)))) 1 = _
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
      rfl
    rw [← eq]
    exact (hasFDerivWithinAt_iff_hasDerivWithinAt (f' := T)).mp H
  have hi : ∀ s ∈ interior (Icc a b), d s ≤ -(θ s)^2 / 2 := by
    intro s h
    have e := (hRay s (interior_subset h)).2
    have hr := hRic s (interior_subset h)
    change mvfderiv I (expansion D K) (γ s) (K (γ s)) ≤ -(expansion D K (γ s))^2 / 2
    linarith [e.1, e.2]
  exact affine_length_lt_of_optical_inequality hab hd hi ha

end TruthMines.Core.Geometry.Lorentzian.NullOptics
