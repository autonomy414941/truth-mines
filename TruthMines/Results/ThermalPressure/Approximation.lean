module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactHaarConvolution
public import TruthMines.Results.WilsonWeakCoupling.Slice
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# One-link inversion on continuous class functions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

/-!
## Central convolution on a Wilson link
-/

section

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic
open scoped ENNReal InnerProductSpace ComplexConjugate

abbrev Spin := SUN 2
abbrev linkHaar := sunHaar 2
abbrev LinkFn := C(Spin, ℂ)

/-- Conjugation invariance makes a single-link smoothing commute with
gauge transformations at both endpoints. -/
def Central (q : LinkFn) : Prop := ∀ g x, q (g * x * g⁻¹) = q x

theorem integral_conjugate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Spin) (f : Spin → E) :
    ∫ x, f (g * x * g⁻¹) ∂linkHaar = ∫ x, f x ∂linkHaar := by
  rw [integral_mul_left_eq_self (fun x => f (x*g⁻¹)), integral_mul_right_eq_self]

/-- One temporal factor in the original action. -/
def stepK (β : ℝ) : LinkFn :=
  ⟨fun h => (Real.exp (-β * (1 - halfTrace h)) : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_halfTrace)))⟩

theorem half_cycle (x y : Spin) : halfTrace (x*y) = halfTrace (y*x) := by
  unfold halfTrace
  change (x.1 * y.1).trace.re / _ = (y.1 * x.1).trace.re / _
  rw [Matrix.trace_mul_comm]

theorem stepK_central (β : ℝ) : Central (stepK β) := by
  intro g x
  simp only [stepK, ContinuousMap.coe_mk, half_cycle (g*x) g⁻¹, inv_mul_cancel_left]

theorem half_inverse (x : Spin) : halfTrace x⁻¹ = halfTrace x := by
  have h := chord_sq 1 x
  rw [one_mul, chord_comm, chord_sq, inv_one, mul_one] at h
  linarith

theorem kinetic_right (β : ℝ) (x y : Spin) :
    (Real.exp (-β * (1 - halfTrace (x*y⁻¹))) : ℂ) = stepK β (x⁻¹*y) := by
  have h : halfTrace (x*y⁻¹) = halfTrace (x⁻¹*y) := by
    rw [← half_inverse, mul_inv_rev, inv_inv, half_cycle]
  rw [h]
  rfl

/-- Convolution with the single-link Wilson kernel. -/
def smooth (β : ℝ) (q : LinkFn) : LinkFn where
  toFun x := ∫ y, stepK β (x * y⁻¹) * q y ∂linkHaar
  continuous_toFun := by
    have h : Continuous (Function.uncurry (fun x y : Spin => stepK β (x * y⁻¹) * q y)) :=
      ((stepK β).continuous.comp (continuous_fst.mul continuous_snd.inv)).mul
        (q.continuous.comp continuous_snd)
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := linkHaar) h isCompact_univ

theorem smooth_apply (β : ℝ) (q : LinkFn) (x : Spin) :
    smooth β q x = ∫ y, stepK β (x*y⁻¹) * q y ∂linkHaar := rfl

theorem Central.smooth {q : LinkFn} (hq : Central q) (β : ℝ) : Central (smooth β q) := by
  intro g x
  rw [smooth_apply, smooth_apply, ← integral_conjugate g (fun y =>
    stepK β (g*x*g⁻¹*y⁻¹) * q y)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h : g*x*g⁻¹*(g*y*g⁻¹)⁻¹ = g*(x*y⁻¹)*g⁻¹ := by group
  dsimp only
  rw [h, stepK_central β g (x*y⁻¹), hq g y]

end

/-!
## Density of the image on invariant spaces of test functions
-/

section

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On an invariant subspace of test functions, strict positivity makes
the image dense for the original Hilbert norm. No completeness of the
test space or inverse norm bound is required. -/
theorem approx_invariant (S : Submodule ℂ H) (K : H →L[ℂ] H)
    (hp : ∀ v : H, v ≠ 0 → 0 < (⟪v, K v⟫_ℂ).re) (hs : ∀ v ∈ S, K v ∈ S)
    {f : H} (hf : f ∈ S) {δ : ℝ} (hd : 0 < δ) :
    ∃ v ∈ S, ‖f - K v‖ < δ := by
  let A := S.map K.toLinearMap
  let M := A.topologicalClosure
  let : CompleteSpace M := A.isClosed_topologicalClosure.completeSpace_coe
  have hA : A ≤ S := by
    rintro _ ⟨v, hv, rfl⟩
    exact hs v hv
  have hM : M ≤ S.topologicalClosure := Submodule.topologicalClosure_mono hA
  have hk : Set.MapsTo K S A := fun v hv => ⟨v, hv, rfl⟩
  let g := M.starProjection f
  have hg : g ∈ M := M.starProjection_apply_mem f
  have hr : f - g ∈ Mᗮ := M.sub_starProjection_mem_orthogonal f
  have hK : K (f-g) ∈ M := hk.closure K.continuous
    (S.topologicalClosure.sub_mem (subset_closure (s := (S : Set H)) hf) (hM hg))
  have he : f = g := by
    by_contra h
    have hu := hp (f-g) (sub_ne_zero.mpr h)
    have hv : ⟪f-g, K (f-g)⟫_ℂ = 0 := (Submodule.mem_orthogonal' _ _).mp hr _ hK
    rw [hv, Complex.zero_re] at hu
    exact lt_irrefl _ hu
  have hm : f ∈ closure (A : Set H) := he ▸ hg
  obtain ⟨v, ⟨w, hw, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp hm δ hd
  exact ⟨w, hw, by rw [dist_eq_norm] at hv; exact hv⟩

end

/-!
## The one-link Wilson operator has dense central range
-/

section

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic
open scoped ENNReal InnerProductSpace ComplexConjugate

/-- Use a singleton spatial product to access strict positivity without a
Fourier convention or a character normalization. -/
private def liftLink (q : LinkFn) : C(Unit → Spin, ℂ) :=
  q.comp ⟨fun u => u (), continuous_apply ()⟩

private def embedLink (q : LinkFn) : WilsonLinkL2 2 Unit :=
  ContinuousMap.toLp 2 (sunProductHaar 2 Unit) ℂ (liftLink q)

private theorem unit_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Spin → E) :
    ∫ h : Unit → Spin, f (h ()) ∂(sunProductHaar 2 Unit) = ∫ h, f h ∂linkHaar := by
  have he : Function.Injective (Function.eval () : (Unit → Spin) → Spin) := by
    intro u v h
    funext i
    cases i
    exact h
  exact (measurePreserving_eval (α := fun _ : Unit => Spin) (fun _ => linkHaar) ()).integral_comp
    ((continuous_apply ()).isClosedEmbedding he).measurableEmbedding f

private theorem embed_eq (q : LinkFn) :
    ⇑(embedLink q) =ᵐ[sunProductHaar 2 Unit] (fun x => q (x ())) :=
  ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) _ (𝕜 := ℂ) (liftLink q)

private theorem kinetic_embed {β : ℝ} (hβ : 0 < β) (q : LinkFn) :
    wilsonTransferL2 β 1 (embedLink q) = embedLink (smooth β q) := by
  change ContinuousMap.toLp _ _ ℂ (wilsonTransferContinuous β 1 (embedLink q)) =
    ContinuousMap.toLp _ _ ℂ (liftLink (smooth β q))
  congr 1
  ext x : 1
  rw [wilsonTransferContinuous_eq_integral hβ.le]
  change _ = smooth β q (x ())
  rw [smooth_apply, ← unit_integral (fun y => stepK β (x () * y⁻¹) * q y)]
  refine integral_congr_ae ?_
  filter_upwards [embed_eq q] with y hy
  simp only [hy, wilsonKernelEnergy, Fintype.sum_unique, ContinuousMap.one_apply, star_one,
    one_mul, stepK, halfTrace, ContinuousMap.coe_mk, Nat.cast_ofNat]

private def centralImage : Submodule ℂ (WilsonLinkL2 2 Unit) where
  carrier := {v | ∃ q : LinkFn, Central q ∧ embedLink q = v}
  zero_mem' := ⟨0, fun _ _ => rfl, (ContinuousMap.toLp 2 (sunProductHaar 2 Unit) ℂ).map_zero⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f+g, fun a x => by simp only [ContinuousMap.add_apply, hf a x, hg a x],
      map_add (ContinuousMap.toLp 2 (sunProductHaar 2 Unit) ℂ) (liftLink f) (liftLink g)⟩
  smul_mem' := by
    rintro c _ ⟨f, hf, rfl⟩
    exact ⟨c • f, fun a x => by simp only [ContinuousMap.smul_apply, hf a x],
      map_smul (ContinuousMap.toLp 2 (sunProductHaar 2 Unit) ℂ) c (liftLink f)⟩

private theorem embed_norm (q : LinkFn) :
    ‖embedLink q‖ ^ 2 = ∫ x, ‖q x‖ ^ 2 ∂linkHaar := by
  apply Complex.ofReal_injective
  have he : ⟪embedLink q, embedLink q⟫_ℂ = (↑‖embedLink q‖ : ℂ) ^ 2 :=
    inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow, ← he,
    MeasureTheory.L2.inner_def, ← unit_integral, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [embed_eq q] with x hx
  simp only [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

private theorem l1_bound (q : LinkFn) :
    ∫ x, ‖q x‖ ∂linkHaar ≤ ‖embedLink q‖ := by
  set a := ∫ x, ‖q x‖ ∂linkHaar
  have h : 0 ≤ ∫ x, (‖q x‖ - a)^2 ∂linkHaar := integral_nonneg fun _ => sq_nonneg _
  have hi := q.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    (μ := linkHaar)
  have hi2 : Integrable (fun x => ‖q x‖ ^ 2) linkHaar :=
    (q.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [sub_sq] at h
  have hm : Integrable (fun x => 2 * ‖q x‖ * a) linkHaar := (hi.const_mul 2).mul_const a
  have hm' : Integrable (fun x => ‖q x‖^2 - 2 * ‖q x‖ * a) linkHaar := hi2.sub hm
  rw [integral_add hm' (integrable_const _), integral_sub hi2 hm, integral_mul_const,
    integral_const_mul, integral_const, probReal_univ, one_smul, ← embed_norm] at h
  change 0 ≤ ‖embedLink q‖^2 - 2*a*a + a^2 at h
  nlinarith [norm_nonneg (embedLink q)]

/-- Uniform operator approximation on every one-link lift will only
require an L¹ approximation of its convolution density. -/
theorem smooth_dense {β : ℝ} (hβ : 0 < β) (f : LinkFn) (hf : Central f)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ q : LinkFn, Central q ∧ ∫ x, ‖f x - smooth β q x‖ ∂linkHaar < δ := by
  let K := wilsonTransferL2 β (1 : C(Unit → Spin, ℂ))
  have hp (v : WilsonLinkL2 2 Unit) (hv : v ≠ 0) : 0 < (⟪v, K v⟫_ℂ).re :=
    wilsonTransferL2_quadratic_pos hβ 1 (by simp) hv
  have hi : ∀ v ∈ centralImage, K v ∈ centralImage := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨smooth β q, hq.smooth β, (kinetic_embed hβ q).symm⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, ha⟩ := approx_invariant centralImage K hp hi
    (f := embedLink f) ⟨f, hf, rfl⟩ hd
  refine ⟨q, hq, (l1_bound (f - smooth β q)).trans_lt ?_⟩
  change ‖embedLink f - wilsonTransferL2 β 1 (embedLink q)‖ < δ at ha
  rw [kinetic_embed hβ] at ha
  have e : embedLink (f - smooth β q) = embedLink f - embedLink (smooth β q) :=
    map_sub (ContinuousMap.toLp 2 (sunProductHaar 2 Unit) ℂ) (liftLink f) (liftLink (smooth β q))
  rwa [e]

end

end TruthMines.ThermalPressure
