/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.RegularizedFlux
public import TruthMines.Core.Geometry.Lorentzian.HorizontalSpin.SpinGauge
public import TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence.GlobalTheorem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The genuine normal spinor flux

On the growing end the fourth-root multiplier gives the boundary scale
Λ rather than Λ². The result gives a quantitative comparison of the
actual spinor current with the scalar flux, not an assumed vanishing
boundary term. In particular the Dirac error is controlled without
dividing by |ψ| at a zero. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators RealInnerProductSpace
namespace TruthMines.Core.Geometry.Lorentzian.HorizontalSpin

theorem symbol_norm_square (v : Triple) : ‖symbol v‖^2 = ∑ i, (v i)^2 := by
  have h := Quaternion.normSq_eq_norm_mul_self (symbol v)
  simpa [Quaternion.normSq_def',symbol,Fin.sum_univ_three,pow_two] using h.symm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "SmoothSpin" f => ContMDiff I₀ 𝓘(ℝ,Spinor) ∞ f
local notation "SmoothReal" f => ContMDiff I₀ 𝓘(ℝ,ℝ) ∞ f

namespace FramedGeometry
variable (A : FramedGeometry E M)

/-- Matrix components of a unit spatial tangent vector have a unit
Clifford symbol. -/
theorem symbol_component_norm (p : M) (n : TangentSpace I₀ p)
    (hn : A.g.form p n n = 1) : ‖symbol (A.component p n)‖ = 1 := by
  have h := A.metric_components p n n
  rw [hn] at h
  have hs := symbol_norm_square (A.component p n)
  simp only [pow_two] at hs
  rw [← h] at hs
  nlinarith [norm_nonneg (symbol (A.component p n))]

/-- The actual normal pairing of the weighted tangent current, in terms
of the directional derivatives and the Clifford symbol of its normal. -/
theorem weightedCurrent_pair (ψ : M → Spinor) (τ : M → ℝ) (p : M) (n : TangentSpace I₀ p) :
    A.g.form p (A.weightedCurrent ψ τ p) n =
      multiplier ψ τ p * (mvfderiv I₀ (spinNormSq ψ) p n +
        2 * ⟪symbol (A.component p n) * A.dirac ψ p,ψ p⟫) := by
  rw [A.weightedCurrent_eq,A.metric_components]
  simp only [component, map_smul, smul_apply,smul_eq_mul]
  change (∑ i, (multiplier ψ τ p * A.component p (A.diracCurrent ψ p) i) *
      A.component p n i) = _
  simp only [diracCurrent,A.component_fieldOf,currentComponent]
  have hd : (∑ i, dir (A.frame i) (spinNormSq ψ) p * A.component p n i) =
      mvfderiv I₀ (spinNormSq ψ) p n := by
    have h := congrArg (mvfderiv I₀ (spinNormSq ψ) p) (A.sum_component p n)
    simpa [dir,map_sum,map_smul,smul_eq_mul,mul_comm] using h
  have hb : (∑ i, ⟪cliff i * A.dirac ψ p,ψ p⟫ * A.component p n i) =
      ⟪symbol (A.component p n) * A.dirac ψ p,ψ p⟫ := by
    rw [symbol_component_sum,Finset.sum_mul,sum_inner]
    simp [smul_mul_assoc,real_inner_smul_left,mul_comm]
  rw [← hd,← hb]
  simp only [Fin.sum_univ_three]
  ring

/-- The geometric weighted current descends through genuine spin
transition functions. The choice of local spin trivialization therefore
does not affect flux on an overlap. -/
theorem weightedCurrent_gauge (B : FramedGeometry E M) (q ψ : M → Spinor)
    (hq : SmoothSpin q) (hψ : SmoothSpin ψ) (hunit : ∀ p, ‖q p‖ = 1)
    (hg : A.g = B.g)
    (hrot : ∀ p v, symbol (B.component p v) * q p = q p * symbol (A.component p v))
    (τ : M → ℝ) :
    B.weightedCurrent (fun x => q x * ψ x) τ = A.weightedCurrent ψ τ := by
  have hu : spinNormSq (fun x => q x*ψ x) = spinNormSq ψ :=
    funext fun p => unitQuaternion_inner (q p) (ψ p) (ψ p) (hunit p)
  have ha : multiplier (fun x => q x*ψ x) τ = multiplier ψ τ := by
    funext p
    simp only [multiplier,regularizer,hu]
  funext p
  apply A.g.eq_of_form_eq
  intro v
  have hB := B.weightedCurrent_pair (fun x => q x*ψ x) τ p v
  rw [ha,hu,A.dirac_gauge B q hq hunit hg hrot ψ hψ p,← mul_assoc,hrot p v,mul_assoc,
    unitQuaternion_inner _ _ _ (hunit p)] at hB
  rw [← hg] at hB
  exact hB.trans (A.weightedCurrent_pair ψ τ p v).symm

/-- Quantitative flux comparison on an end where the growing test has
squared norm Λ². The hypothesis is a germ equality, so that its
normal derivative is the genuine one, rather than prescribed data. -/
theorem growing_flux_error (ψ : M → Spinor) (τ Λ : M → ℝ)
    (p : M) (n : TangentSpace I₀ p) (hn : A.g.form p n n = 1)
    (hΛ : SmoothReal Λ) (hL : 0 < Λ p)
    (hU : spinNormSq ψ =ᶠ[𝓝 p] fun q => Λ q^2) :
    |A.g.form p (A.weightedCurrent ψ τ p) n - 2 * mvfderiv I₀ Λ p n| ≤
      (τ p)^2 / (Λ p)^2 * |mvfderiv I₀ Λ p n| + 2 * ‖A.dirac ψ p‖ := by
  let L := Λ p
  let f := regularizer ψ τ p
  let s := f^2
  let a := multiplier ψ τ p
  let d := mvfderiv I₀ Λ p n
  let χ := A.dirac ψ p
  let b := ⟪symbol (A.component p n) * χ,ψ p⟫
  have hU0 : spinNormSq ψ p = L^2 := hU.eq_of_nhds
  have hs2 : s^2 = L^2 + τ p^2 := by
    unfold s f
    rw [← pow_mul, show 2*2=4 by decide,regularizer_fourth,hU0]
  have hs0 : 0 ≤ s := sq_nonneg _
  have hLs : L ≤ s := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (add_pos_of_pos_of_nonneg hL hs0)
    nlinarith [sq_nonneg (τ p)]
  have hs : 0 < s := lt_of_lt_of_le hL hLs
  have ha : a = s⁻¹ := rfl
  have ham : a * s = 1 := by rw [ha,inv_mul_cancel₀ hs.ne']
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have haL : a * L ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hLs ha0]
  have hd : mvfderiv I₀ (spinNormSq ψ) p n = 2*L*d := by
    have hmf : mvfderiv I₀ (spinNormSq ψ) p = mvfderiv I₀ (fun q => Λ q^2) p := by
      unfold mvfderiv
      rw [hU.mfderiv_eq]
      ext x
      rfl
    rw [hmf]
    have eq : (fun q => Λ q^2) = fun q => Λ q * Λ q := funext fun _ => pow_two _
    rw [eq,mvfderiv_fun_mul ((hΛ p).mdifferentiableAt (by simp)) ((hΛ p).mdifferentiableAt (by simp))]
    simp [L,d,smul_eq_mul]
    ring
  have hb : |b| ≤ ‖χ‖ * L := by
    have hnorm : ‖ψ p‖ = L := by
      have h := real_inner_self_eq_norm_mul_norm (ψ p)
      change spinNormSq ψ p = _ at h
      rw [hU0] at h
      have hfac : (‖ψ p‖-L)*(‖ψ p‖+L) = 0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (add_pos_of_nonneg_of_pos (norm_nonneg _) hL).ne')
    simpa [b,norm_mul,A.symbol_component_norm p n hn,hnorm] using
      abs_real_inner_le_norm (symbol (A.component p n) * χ) (ψ p)
  have hscalar : 2*(1-a*L) ≤ (τ p)^2/L^2 := by
    rw [ha]
    have hL2 : 0 < L^2 := sq_pos_of_pos hL
    apply (le_div_iff₀ hL2).2
    have hprod : 0 ≤ (s-L)*(s*(s+L)-2*L^2) := by
      apply mul_nonneg (sub_nonneg.mpr hLs)
      nlinarith [mul_nonneg (sub_nonneg.mpr hLs) (show 0 ≤ s+2*L by positivity)]
    apply le_of_mul_le_mul_right _ hs
    have hfrac : 1-s⁻¹*L = (s-L)/s := by field_simp
    rw [hfrac]
    have hc : 2 * ((s-L)/s) * L^2 * s = 2*(s-L)*L^2 := by field_simp
    rw [hc]
    nlinarith only [hprod,hs2,congrArg (fun x : ℝ => s*x) hs2]
  have hb' : 2*a*|b| ≤ 2*‖χ‖ := by
    have h' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*a by positivity)
    nlinarith [mul_le_mul_of_nonneg_right haL (norm_nonneg χ)]
  rw [A.weightedCurrent_pair,hd]
  change |a*(2*L*d+2*b)-2*d| ≤ _
  have he : a*(2*L*d+2*b)-2*d = -(2*(1-a*L)*d)+2*a*b := by ring
  rw [he]
  calc
    _ ≤ |-(2*(1-a*L)*d)| + |2*a*b| := abs_add_le _ _
    _ = 2*(1-a*L)*|d| + 2*a*|b| := by
      have h₁ : |-(2*(1-a*L)*d)| = 2*(1-a*L)*|d| := by
        rw [abs_neg,abs_mul,abs_of_nonneg (show 0 ≤ 2*(1-a*L) by linarith)]
      have h₂ : |2*a*b| = 2*a*|b| := by
        rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*a by positivity)]
      rw [h₁,h₂]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hscalar (abs_nonneg d)) hb'

/-- Comparison with the scalar flux, when the latter has already been
estimated against 2∂νΛ. Uniform convergence of the displayed three
errors on bounded-area rims is enough for the integrated cancellation. -/
theorem compare_scalar_flux (ψ : M → Spinor) (τ Λ : M → ℝ)
    (p : M) (n : TangentSpace I₀ p) (hn : A.g.form p n n = 1)
    (hΛ : SmoothReal Λ) (hL : 0 < Λ p)
    (hU : spinNormSq ψ =ᶠ[𝓝 p] fun q => Λ q^2)
    (scalar err : ℝ) (hscalar : |scalar - 2*mvfderiv I₀ Λ p n| ≤ err) :
    |A.g.form p (A.weightedCurrent ψ τ p) n - scalar| ≤
      (τ p)^2 / (Λ p)^2 * |mvfderiv I₀ Λ p n| + 2 * ‖A.dirac ψ p‖ + err := by
  let d := 2*mvfderiv I₀ Λ p n
  have he : A.g.form p (A.weightedCurrent ψ τ p) n - scalar =
      (A.g.form p (A.weightedCurrent ψ τ p) n-d) + -(scalar-d) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (A.growing_flux_error ψ τ Λ p n hn hΛ hL hU)
    (by simpa only [abs_neg] using hscalar))

/-- At a zero of a smooth spinor the actual weighted Dirac current is
zero, regardless of the regularizer. In particular no growing-spinor
germ is required on truncation sections where the spinor vanishes. -/
theorem weightedCurrent_zero_of_spinor_zero (ψ : M → Spinor) (hψ : SmoothSpin ψ)
    (τ : M → ℝ) (p : M) (hzero : ψ p = 0) :
    A.weightedCurrent ψ τ p = 0 := by
  have h (i : Fin 3) : A.currentComponent ψ i p = 0 := by
    rw [A.currentComponent_eq ψ hψ,hzero,inner_zero_right,mul_zero]
  simp [weightedCurrent,fieldOf,h]

/-- Actual flux integrals over finite-area mixed rims, with a single
uniform error bound. At each point use either the growing-spinor germ or
a zero of the spinor with bounded scalar flux. This covers a compact
truncation with growing sections and sections on which the test vanishes. -/
theorem integrated_flux_comparison {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (r : α → M) (n : ∀ x, TangentSpace I₀ (r x))
    (ψ : M → Spinor) (hψ : SmoothSpin ψ) (τ Λ : M → ℝ) (hΛ : SmoothReal Λ)
    (scalar err : α → ℝ) (δ : ℝ)
    (hspin : Integrable (fun x => A.g.form (r x) (A.weightedCurrent ψ τ (r x)) (n x)) μ)
    (hscalar : Integrable scalar μ)
    (hdata : ∀ᵐ x ∂μ, (A.g.form (r x) (n x) (n x) = 1 ∧
      0 < Λ (r x) ∧ (spinNormSq ψ =ᶠ[𝓝 (r x)] fun q => Λ q^2) ∧
      |scalar x - 2*mvfderiv I₀ Λ (r x) (n x)| ≤ err x ∧
      (τ (r x))^2 / (Λ (r x))^2 * |mvfderiv I₀ Λ (r x) (n x)| +
        2 * ‖A.dirac ψ (r x)‖ + err x ≤ δ) ∨ (ψ (r x) = 0 ∧ |scalar x| ≤ δ)) :
    |(∫ x, A.g.form (r x) (A.weightedCurrent ψ τ (r x)) (n x) ∂μ) -
        ∫ x, scalar x ∂μ| ≤ δ * μ.real Set.univ := by
  rw [← integral_sub hspin hscalar,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hdata] with x hx
  rw [Real.norm_eq_abs]
  rcases hx with hg | hz
  · exact (A.compare_scalar_flux ψ τ Λ (r x) (n x) hg.1 hΛ hg.2.1 hg.2.2.1
      (scalar x) (err x) hg.2.2.2.1).trans hg.2.2.2.2
  · rw [A.weightedCurrent_zero_of_spinor_zero ψ hψ τ (r x) hz.1]
    simpa using hz.2

section CompactTruncation
open ManifoldDivergence
variable {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 3) P]
  [IsManifold (𝓡∂ 3) ∞ P] [MeasurableSpace P] [BorelSpace P] [CompactSpace P] [T2Space P]
local notation "I∂" => 𝓡∂ 3
local notation "E∂" => EuclideanSpace ℝ (Fin 3)

/-- Preservation of the genuine volume divergence when the actual
isometric tangent map intertwines the covariant derivatives of the
transported fields. The proof is the dimension-three linear equivalence
and invariance of the trace under its conjugation; no equality of scalar
divergences is assumed. -/
theorem truncation_divergence_eq_of_connection_map
    (g : PseudoRiemannianMetric I∂ P)
    (cov : CovariantDerivative I∂ E∂ (TangentSpace I∂ : P → Type _))
    (r : P → M)
    (hr : ∀ x v w, g.form x v w =
      A.g.form (r x) (mfderiv I∂ I₀ r x v) (mfderiv I∂ I₀ r x w))
    (X : PseudoRiemannianMetric.TangentField I∂ P)
    (W : PseudoRiemannianMetric.TangentField I₀ M)
    (x : P)
    (hconn : ∀ v, mfderiv I∂ I₀ r x (cov X x v) =
      A.cov W (r x) (mfderiv I∂ I₀ r x v)) :
    NullOptics.expansion cov X x = NullOptics.expansion A.cov W (r x) := by
  let T := (mfderiv I∂ I₀ r x).toLinearMap
  have hinj : Function.Injective T := by
    intro u v h
    apply g.eq_of_form_eq
    intro z
    rw [hr x u z,hr x v z]
    change A.g.form (r x) (T u) (T z) = A.g.form (r x) (T v) (T z)
    rw [h]
  have hdim : Module.finrank ℝ (TangentSpace I∂ x) =
      Module.finrank ℝ (TangentSpace I₀ (r x)) := by
    rw [Module.finrank_eq_card_basis (A.basis (r x))]
    change Module.finrank ℝ E∂ = Fintype.card (Fin 3)
    simp
  let e := LinearEquiv.ofBijective T ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
  have he : e.conj (cov X x).toLinearMap = (A.cov W (r x)).toLinearMap := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply]
    change e (cov X x (e.symm (e w))) = A.cov W (r x) (e w)
    rw [e.symm_apply_apply]
    exact hconn w
  rw [NullOptics.expansion,NullOptics.expansion,← he,LinearMap.trace_conj']

/-- Transfer the actual ambient weighted current to a compact isometric
truncation, and apply the existing geometric divergence theorem before
comparing its boundary integral with the scalar flux. The tangent map
carries the outward unit normal and the current to the ambient spatial
metric; neither the boundary pairing nor the divergence is introduced
as a new independent scalar datum. This compares the truncation's
boundary flux to its own volume divergence. A transport theorem for
volume energy to the ambient manifold is not implicit in this statement. -/
theorem compact_truncation_flux_comparison
    (g : PseudoRiemannianMetric I∂ P) (hR : IsRiemannian g)
    [IsFiniteMeasure (boundaryMeasure g)]
    (cov : CovariantDerivative I∂ E∂ (TangentSpace I∂ : P → Type _))
    (hc : g.Compatible cov) (ht : cov.torsion = 0)
    (r : P → M)
    (hr : ∀ x v w, g.form x v w =
      A.g.form (r x) (mfderiv I∂ I₀ r x v) (mfderiv I∂ I₀ r x w))
    (X : PseudoRiemannianMetric.TangentField I∂ P)
    (hX : ContMDiff I∂ I∂.tangent 1 (T% X))
    (ψ : M → Spinor) (hψ : SmoothSpin ψ) (τ Λ : M → ℝ) (hΛ : SmoothReal Λ)
    (hpush : ∀ x, mfderiv I∂ I₀ r x (X x) = A.weightedCurrent ψ τ (r x))
    (scalar err : P → ℝ) (δ : ℝ)
    (hspin : Integrable (fun x => A.g.form (r x) (A.weightedCurrent ψ τ (r x))
      (mfderiv I∂ I₀ r x (outwardUnitNormal g x))) (boundaryMeasure g))
    (hscalar : Integrable scalar (boundaryMeasure g))
    (hdata : ∀ᵐ x ∂(boundaryMeasure g),
      (0 < Λ (r x) ∧ (spinNormSq ψ =ᶠ[𝓝 (r x)] fun q => Λ q^2) ∧
      |scalar x - 2*mvfderiv I₀ Λ (r x) (mfderiv I∂ I₀ r x (outwardUnitNormal g x))| ≤ err x ∧
      (τ (r x))^2 / (Λ (r x))^2 *
        |mvfderiv I₀ Λ (r x) (mfderiv I∂ I₀ r x (outwardUnitNormal g x))| +
        2 * ‖A.dirac ψ (r x)‖ + err x ≤ δ) ∨ (ψ (r x) = 0 ∧ |scalar x| ≤ δ)) :
    |(∫ x, NullOptics.expansion cov X x ∂(metricVolumeMeasure g)) -
        ∫ x, scalar x ∂(boundaryMeasure g)| ≤ δ * (boundaryMeasure g).real Set.univ := by
  let n (x : P) := mfderiv I∂ I₀ r x (outwardUnitNormal g x)
  have hbd : ∀ᵐ x ∂(boundaryMeasure g), I∂.IsBoundaryPoint x := by
    rw [ae_iff]
    exact boundaryMeasure_compl_boundary g
  have hsign (x : P) (hx : I∂.IsBoundaryPoint x) :
      A.g.form (r x) (n x) (n x) = 1 := by
    change A.g.form (r x) (mfderiv I∂ I₀ r x (outwardUnitNormal g x))
      (mfderiv I∂ I₀ r x (outwardUnitNormal g x)) = 1
    rw [← hr]
    exact boundarySign_eq_one_of_isRiemannian g hR hx
  have h := A.integrated_flux_comparison (boundaryMeasure g) r n ψ hψ τ Λ hΛ scalar err δ hspin hscalar
    (by
      filter_upwards [hbd,hdata] with x hx hd
      exact hd.imp (fun hg => ⟨hsign x hx,hg⟩) id)
  rw [global_divergence_theorem_of_leviCivita g (hasNonNullBoundary_of_isRiemannian g hR) cov hc ht hX]
  have he : (∫ x, boundarySign g x * g.form x (X x) (outwardUnitNormal g x) ∂(boundaryMeasure g)) =
      ∫ x, A.g.form (r x) (A.weightedCurrent ψ τ (r x)) (n x) ∂(boundaryMeasure g) := by
    apply integral_congr_ae
    filter_upwards [hbd] with x hx
    rw [boundarySign_eq_one_of_isRiemannian g hR hx,one_mul,hr,hpush]
  rw [he]
  exact h
/-- Integrated regularized energy on a compact mixed-boundary truncation.
For a connection-preserving isometric tangent transport of the weighted
current, the genuine volume divergence agrees with the orbit expression.
Combining trace naturality, the pointwise spin identity and the
geometric divergence theorem gives the integral estimate. The
intertwining hypothesis is stated at the covariant-derivative level,
not as a prescribed equality of energy densities or divergences. -/
theorem compact_truncation_energy_flux_comparison
    (g : PseudoRiemannianMetric I∂ P) (hR : IsRiemannian g)
    [IsFiniteMeasure (boundaryMeasure g)]
    (cov : CovariantDerivative I∂ E∂ (TangentSpace I∂ : P → Type _))
    (hc : g.Compatible cov) (ht : cov.torsion = 0)
    (r : P → M)
    (hr : ∀ x v w, g.form x v w =
      A.g.form (r x) (mfderiv I∂ I₀ r x v) (mfderiv I∂ I₀ r x w))
    (X : PseudoRiemannianMetric.TangentField I∂ P)
    (hX : ContMDiff I∂ I∂.tangent 1 (T% X))
    (ψ : M → Spinor) (hψ : SmoothSpin ψ) (τ Λ : M → ℝ)
    (hτ : SmoothReal τ) (hpos : ∀ p, 0 < τ p) (hΛ : SmoothReal Λ)
    (hpush : ∀ x, mfderiv I∂ I₀ r x (X x) = A.weightedCurrent ψ τ (r x))
    (hconn : ∀ᵐ x ∂(metricVolumeMeasure g), ∀ v,
      mfderiv I∂ I₀ r x (cov X x v) =
        A.cov (A.weightedCurrent ψ τ) (r x) (mfderiv I∂ I₀ r x v))
    (scalar err : P → ℝ) (δ : ℝ)
    (hspin : Integrable (fun x => A.g.form (r x) (A.weightedCurrent ψ τ (r x))
      (mfderiv I∂ I₀ r x (outwardUnitNormal g x))) (boundaryMeasure g))
    (hscalar : Integrable scalar (boundaryMeasure g))
    (hdata : ∀ᵐ x ∂(boundaryMeasure g),
      (0 < Λ (r x) ∧ (spinNormSq ψ =ᶠ[𝓝 (r x)] fun q => Λ q^2) ∧
      |scalar x - 2*mvfderiv I₀ Λ (r x) (mfderiv I∂ I₀ r x (outwardUnitNormal g x))| ≤ err x ∧
      (τ (r x))^2 / (Λ (r x))^2 *
        |mvfderiv I₀ Λ (r x) (mfderiv I∂ I₀ r x (outwardUnitNormal g x))| +
        2 * ‖A.dirac ψ (r x)‖ + err x ≤ δ) ∨ (ψ (r x) = 0 ∧ |scalar x| ≤ δ)) :
    |(∫ x, A.regularizedEnergyDensity ψ τ (r x) -
      A.regularizedSourceDensity ψ τ (r x) ∂(metricVolumeMeasure g)) -
      ∫ x, scalar x ∂(boundaryMeasure g)| ≤ δ * (boundaryMeasure g).real Set.univ := by
  have h := A.compact_truncation_flux_comparison g hR cov hc ht r hr X hX
    ψ hψ τ Λ hΛ hpush scalar err δ hspin hscalar hdata
  have he : (∫ x, A.regularizedEnergyDensity ψ τ (r x) - A.regularizedSourceDensity ψ τ (r x)
      ∂(metricVolumeMeasure g)) =
        ∫ x, NullOptics.expansion cov X x ∂(metricVolumeMeasure g) := by
    apply integral_congr_ae
    filter_upwards [hconn] with x hx
    rw [A.regularized_energy_balance ψ hψ τ hτ hpos]
    exact (A.truncation_divergence_eq_of_connection_map g cov r hr X
      (A.weightedCurrent ψ τ) x hx).symm
  rwa [he]

end CompactTruncation

end FramedGeometry
end TruthMines.Core.Geometry.Lorentzian.HorizontalSpin
end
