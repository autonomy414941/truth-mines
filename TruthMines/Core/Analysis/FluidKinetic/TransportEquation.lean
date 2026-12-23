module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Weak solutions of the transport equation `a(v) · ∇ₓ f = g`

Let `X` be a finite-dimensional real inner product space (position, or time and position), `V` a
finite-dimensional real normed space of velocities with a locally finite measure `μ`, and
`a : V → X` a continuous velocity field. The equation `a(v) · ∇ₓ f = g` on `X × V` is understood in
the sense of distributions.

* `IsWeakTransportOn`: the weak formulation on `Ω × V` for locally integrable `f` and `g`, tested against
  smooth functions of `(x, v)` with compact support in `Ω × V`; `IsWeakTransport` is the case `Ω = X`;
* `isWeakTransport_of_contDiff`: continuously differentiable functions are weak solutions, with their
  classical derivative on the right-hand side;
* `IsWeakTransport.ae_slice`: for `f, g ∈ L²(X × V)` the equation holds on `X` at almost every
  velocity, tested against every Schwartz function. The exceptional null set does not depend on the
  test function, because the test functions are separable for the norm of `H¹(X)`.

## References

* F. Golse, P.-L. Lions, B. Perthame, R. Sentis, *Regularity of the moments of the solution of a
  transport equation*, J. Funct. Anal. 76 (1988), 110–125.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Module Set Filter Topology TopologicalSpace
open scoped RealInnerProductSpace SchwartzMap ContDiff FourierTransform LineDeriv ENNReal

namespace TruthMines.Core.Analysis.FluidKinetic

variable {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- `f` solves the transport equation `a(v) · ∇ₓ f = g` on `Ω × V` in the sense of distributions: `f`
and `g` are integrable on compact subsets of `Ω × V`, and `∫ f a(v) · ∇ₓ Φ = -∫ g Φ` for every smooth
`Φ` with compact support in `Ω × V`. Integrability is part of the definition because Lean assigns the
value `0` to integrals that do not converge. In applications `Ω` is open. -/
structure IsWeakTransportOn (μ : Measure V) (a : V → X) (Ω : Set X) (f g : X × V → ℂ) : Prop where
  integrableOn_density : ∀ S, IsCompact S → S ⊆ Ω ×ˢ univ → IntegrableOn f S (volume.prod μ)
  integrableOn_source : ∀ S, IsCompact S → S ⊆ Ω ×ˢ univ → IntegrableOn g S (volume.prod μ)
  integral_eq : ∀ Φ : X × V → ℂ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ Ω ×ˢ univ →
    ∫ p, f p * fderiv ℝ Φ p (a p.2, 0) ∂(volume.prod μ) = -∫ p, g p * Φ p ∂(volume.prod μ)

/-- `f` solves the transport equation `a(v) · ∇ₓ f = g` on `X × V` in the sense of distributions. -/
def IsWeakTransport (μ : Measure V) (a : V → X) (f g : X × V → ℂ) : Prop :=
  IsWeakTransportOn μ a univ f g

/-- A continuously differentiable `f` solves the transport equation with its classical derivative on
the right-hand side. -/
theorem isWeakTransport_of_contDiff {μ : Measure V} [IsLocallyFiniteMeasure μ] {a : V → X}
    (ha : Continuous a) {f : X × V → ℂ} (hf : ContDiff ℝ 1 f) :
    IsWeakTransport μ a f fun p => fderiv ℝ f p (a p.2, 0) := by
  refine ⟨fun S hS _ => hf.continuous.continuousOn.integrableOn_compact hS, fun S hS _ =>
    (((hf.continuous_fderiv one_ne_zero).clm_apply (by fun_prop)).continuousOn).integrableOn_compact
      hS, fun Φ hΦ hΦc _ => ?_⟩
  have hΦ1 : ContDiff ℝ 1 Φ := hΦ.of_le (by simp)
  have hda : ∀ {F : X × V → ℂ}, ContDiff ℝ 1 F → Continuous fun p => fderiv ℝ F p (a p.2, 0) :=
    fun hF => (hF.continuous_fderiv one_ne_zero).clm_apply (by fun_prop)
  have hΦd : HasCompactSupport fun p => fderiv ℝ Φ p (a p.2, 0) :=
    (hΦc.fderiv ℝ).mono fun p hp => by
      contrapose! hp
      simp only [Function.mem_support, not_not] at hp ⊢
      simp [hp]
  have i1 : Integrable (fun p => f p * fderiv ℝ Φ p (a p.2, 0)) (volume.prod μ) :=
    (hf.continuous.mul (hda hΦ1)).integrable_of_hasCompactSupport hΦd.mul_left
  have i2 : Integrable (fun p => fderiv ℝ f p (a p.2, 0) * Φ p) (volume.prod μ) :=
    ((hda hf).mul hΦ.continuous).integrable_of_hasCompactSupport hΦc.mul_left
  rw [integral_prod_symm _ i1, integral_prod_symm _ i2, ← integral_neg]
  refine integral_congr_ae (.of_forall fun v => ?_)
  -- integration by parts on the slice
  have hsl : ∀ {F : X × V → ℂ}, ContDiff ℝ 1 F → ∀ x, HasFDerivAt (fun x => F (x, v))
      ((fderiv ℝ F (x, v)).comp (ContinuousLinearMap.inl ℝ X V)) x := fun hF x =>
    ((hF.differentiable one_ne_zero) (x, v)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x v)
  have hslc : HasCompactSupport fun x => Φ (x, v) := by
    refine HasCompactSupport.intro (hΦc.isCompact.image continuous_fst) fun x hx => ?_
    exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, v), h, rfl⟩
  have hdc : HasCompactSupport fun x => fderiv ℝ Φ (x, v) (a v, 0) := by
    refine HasCompactSupport.intro (hΦd.isCompact.image continuous_fst) fun x hx => ?_
    exact image_eq_zero_of_notMem_tsupport
      (f := fun p : X × V => fderiv ℝ Φ p (a p.2, 0)) fun h => hx ⟨(x, v), h, rfl⟩
  have hcx : Continuous fun x : X => (x, v) := by fun_prop
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure X))
    (𝕜 := ℂ) (f := fun x => f (x, v)) (g := fun x => Φ (x, v)) (v := a v) ?_ ?_ ?_
    (fun x _ => (hsl hf x).differentiableAt) (fun x _ => (hsl hΦ1 x).differentiableAt)
  · simpa only [(hsl hf _).fderiv, (hsl hΦ1 _).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply] using key
  · simp only [(hsl hf _).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    exact (((hda hf).comp hcx).mul (hΦ.continuous.comp hcx)).integrable_of_hasCompactSupport
      hslc.mul_left
  · simp only [(hsl hΦ1 _).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    exact ((hf.continuous.comp hcx).mul ((hda hΦ1).comp hcx)).integrable_of_hasCompactSupport
      hdc.mul_left
  · exact ((hf.continuous.comp hcx).mul (hΦ.continuous.comp hcx)).integrable_of_hasCompactSupport
      hslc.mul_left

section Slices

variable {μ : Measure V} [IsLocallyFiniteMeasure μ] {a : V → X} {f g : X × V → ℂ}

/-- The integrand of the transport equation tested against `θ(x)`, at velocity `v`. -/
private def slicePairing (a : V → X) (f g : X × V → ℂ) (θ : 𝓢(X, ℂ)) (p : X × V) : ℂ :=
  f p * fderiv ℝ θ p.1 (a p.2) + g p * θ p.1

private lemma integrable_smul_slicePairing (ha : Continuous a) (hf : MemLp f 2 (volume.prod μ))
    (hg : MemLp g 2 (volume.prod μ)) (θ : 𝓢(X, ℂ)) (hθ : HasCompactSupport θ) {χ : V → ℝ}
    (hχ : Continuous χ) (hχ' : HasCompactSupport χ) :
    Integrable (fun p : X × V => χ p.2 • (f p * fderiv ℝ θ p.1 (a p.2))) (volume.prod μ) ∧
      Integrable (fun p : X × V => χ p.2 • (g p * θ p.1)) (volume.prod μ) := by
  have hK : IsCompact (tsupport θ ×ˢ tsupport χ) := hθ.isCompact.prod hχ'.isCompact
  constructor
  · have hc : Continuous fun p : X × V => χ p.2 • fderiv ℝ θ p.1 (a p.2) := by
      have h1 : Continuous (fderiv ℝ θ) := (θ.smooth 1).continuous_fderiv one_ne_zero
      fun_prop
    have hs : HasCompactSupport fun p : X × V => χ p.2 • fderiv ℝ θ p.1 (a p.2) := by
      refine HasCompactSupport.intro hK fun p hp => ?_
      rw [mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · have : fderiv ℝ θ p.1 = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hp (tsupport_fderiv_subset ℝ h)
        simp [this]
      · simp [image_eq_zero_of_notMem_tsupport hp]
    refine (hf.integrable_mul (hc.memLp_of_hasCompactSupport hs : MemLp _ 2 _)).congr
      (.of_forall fun p => ?_)
    simp only [Pi.mul_apply, Complex.real_smul]
    ring
  · have hc : Continuous fun p : X × V => χ p.2 • θ p.1 := by fun_prop
    have hs : HasCompactSupport fun p : X × V => χ p.2 • θ p.1 := by
      refine HasCompactSupport.intro hK fun p hp => ?_
      rw [mem_prod, not_and_or] at hp
      rcases hp with hp | hp
      · simp [image_eq_zero_of_notMem_tsupport hp]
      · simp [image_eq_zero_of_notMem_tsupport hp]
    refine (hg.integrable_mul (hc.memLp_of_hasCompactSupport hs : MemLp _ 2 _)).congr
      (.of_forall fun p => ?_)
    simp only [Pi.mul_apply, Complex.real_smul]
    ring

/-- For one compactly supported test function of the position, the transport equation holds at
almost every velocity. -/
private lemma ae_slice_of_hasCompactSupport (ha : Continuous a) (hf : MemLp f 2 (volume.prod μ))
    (hg : MemLp g 2 (volume.prod μ)) (h : IsWeakTransport μ a f g) (θ : 𝓢(X, ℂ))
    (hθ : HasCompactSupport θ) :
    ∀ᵐ v ∂μ, ∫ x, slicePairing a f g θ (x, v) = 0 := by
  have hint : ∀ χ : V → ℝ, Continuous χ → HasCompactSupport χ →
      Integrable (fun p : X × V => χ p.2 • slicePairing a f g θ p) (volume.prod μ) := by
    intro χ hχ hχ'
    obtain ⟨h1, h2⟩ := integrable_smul_slicePairing ha hf hg θ hθ hχ hχ'
    refine (h1.add h2).congr (.of_forall fun p => ?_)
    simp only [Pi.add_apply, slicePairing, smul_add]
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ ?_
  · rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : V)
    let b : ContDiffBump (0 : V) := ⟨max R 1, max R 1 + 1, by positivity, by linarith⟩
    have hb := (hint b b.continuous b.hasCompactSupport).integral_prod_right
    refine (hb.integrableOn (s := K)).congr_fun (fun v hv => ?_) hK.measurableSet
    have : b v = 1 := b.one_of_mem_closedBall
      (closedBall_subset_closedBall (le_max_left _ _) (hR hv))
    simp [this]
  · intro χ hχ hχ'
    have h1 := hint χ hχ.continuous hχ'
    have h2 := integrable_smul_slicePairing ha hf hg θ hθ hχ.continuous hχ'
    have hΦ : ContDiff ℝ ∞ fun p : X × V => χ p.2 • θ p.1 :=
      (hχ.comp contDiff_snd).smul ((θ.smooth ⊤).comp contDiff_fst)
    have hs : HasCompactSupport fun p : X × V => χ p.2 • θ p.1 := by
      refine HasCompactSupport.intro (hθ.isCompact.prod hχ'.isCompact) fun p hp => ?_
      rw [mem_prod, not_and_or] at hp
      rcases hp with hp | hp <;> simp [image_eq_zero_of_notMem_tsupport hp]
    have hd : ∀ p : X × V, fderiv ℝ (fun p : X × V => χ p.2 • θ p.1) p (a p.2, 0) =
        χ p.2 • fderiv ℝ θ p.1 (a p.2) := by
      intro p
      have e1 : HasFDerivAt (fun p : X × V => χ p.2)
          ((fderiv ℝ χ p.2).comp (ContinuousLinearMap.snd ℝ X V)) p :=
        ((hχ.differentiable (by simp)) p.2).hasFDerivAt.comp p hasFDerivAt_snd
      have e2 : HasFDerivAt (fun p : X × V => θ p.1)
          ((fderiv ℝ θ p.1).comp (ContinuousLinearMap.fst ℝ X V)) p :=
        (θ.differentiableAt).hasFDerivAt.comp p hasFDerivAt_fst
      have e3 : HasFDerivAt (fun p : X × V => χ p.2 • θ p.1) _ p := e1.smul e2
      rw [e3.fderiv]
      simp
    have key := h.integral_eq _ hΦ hs (by simp)
    simp only [hd] at key
    calc ∫ v, χ v • (∫ x, slicePairing a f g θ (x, v)) ∂μ
        = ∫ v, (∫ x, χ v • slicePairing a f g θ (x, v)) ∂μ := by simp only [integral_smul]
      _ = ∫ p, χ p.2 • slicePairing a f g θ p ∂(volume.prod μ) := (integral_prod_symm _ h1).symm
      _ = ∫ p, (χ p.2 • (f p * fderiv ℝ θ p.1 (a p.2)) + χ p.2 • (g p * θ p.1))
            ∂(volume.prod μ) := by simp only [slicePairing, smul_add]
      _ = 0 := by
        rw [integral_add h2.1 h2.2]
        have r1 : ∀ p : X × V, χ p.2 • (f p * fderiv ℝ θ p.1 (a p.2)) =
            f p * χ p.2 • fderiv ℝ θ p.1 (a p.2) := fun p => (mul_smul_comm _ _ _).symm
        have r2 : ∀ p : X × V, χ p.2 • (g p * θ p.1) = g p * χ p.2 • θ p.1 :=
          fun p => (mul_smul_comm _ _ _).symm
        simp only [r1, r2, key]
        ring

/-- The equation `a · ∇ u = w` on `X`, tested against Schwartz functions. -/
private def SliceEq (a : X) (u w : X → ℂ) (φ : 𝓢(X, ℂ)) : Prop :=
  ∫ x, (u x * fderiv ℝ φ x a + w x * φ x) = 0

private def toGraph (φ : 𝓢(X, ℂ)) :
    Lp ℂ 2 (volume : Measure X) × Lp (X →L[ℝ] ℂ) 2 (volume : Measure X) :=
  (φ.toLp 2, (SchwartzMap.fderivCLM ℝ X ℂ φ).toLp 2)

private lemma sliceEq_of_mem_closure {u w : X → ℂ} (hu : MemLp u 2) (hw : MemLp w 2) (a : X)
    {D : Set 𝓢(X, ℂ)} (hD : ∀ φ ∈ D, SliceEq a u w φ) {φ : 𝓢(X, ℂ)}
    (hφ : toGraph φ ∈ closure (toGraph '' D)) : SliceEq a u w φ := by
  let B : ℂ →L[ℝ] (X →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ((ContinuousLinearMap.mul ℝ ℂ).flip.comp (ContinuousLinearMap.apply ℝ ℂ a)).flip
  let Ψ : Lp ℂ 2 (volume : Measure X) × Lp (X →L[ℝ] ℂ) 2 (volume : Measure X) → ℂ := fun q =>
    B.lpPairing volume 2 2 (hu.toLp u) q.2 +
      (ContinuousLinearMap.mul ℝ ℂ).lpPairing volume 2 2 (hw.toLp w) q.1
  have hΨ : Continuous Ψ := by fun_prop
  have hval : ∀ θ : 𝓢(X, ℂ), Ψ (toGraph θ) = ∫ x, (u x * fderiv ℝ θ x a + w x * θ x) := by
    intro θ
    have e1 : B.lpPairing volume 2 2 (hu.toLp u) ((SchwartzMap.fderivCLM ℝ X ℂ θ).toLp 2) =
        ∫ x, u x * fderiv ℝ θ x a := by
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hu.coeFn_toLp, (SchwartzMap.fderivCLM ℝ X ℂ θ).coeFn_toLp 2 volume]
        with x h1 h2
      rw [h1, h2]
      rfl
    have e2 : (ContinuousLinearMap.mul ℝ ℂ).lpPairing volume 2 2 (hw.toLp w) (θ.toLp 2) =
        ∫ x, w x * θ x := by
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hw.coeFn_toLp, θ.coeFn_toLp 2 volume] with x h1 h2
      rw [h1, h2]
      rfl
    have i1 : Integrable fun x => u x * fderiv ℝ θ x a :=
      hu.integrable_mul ((∂_{a} θ).memLp 2 volume)
    have i2 : Integrable fun x => w x * θ x := hw.integrable_mul (θ.memLp 2 volume)
    rw [integral_add i1 i2, ← e1, ← e2]
    rfl
  have hcl : IsClosed {q | Ψ q = 0} := isClosed_eq hΨ continuous_const
  have hsub : toGraph '' D ⊆ {q | Ψ q = 0} := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact (hval θ).trans (hD θ hθ)
  exact (hval φ).symm.trans (hcl.closure_subset_iff.mpr hsub hφ)

/-- Compactly supported test functions suffice. -/
private lemma sliceEq_of_hasCompactSupport {u w : X → ℂ} (hu : MemLp u 2) (hw : MemLp w 2) (a : X)
    (h : ∀ φ : 𝓢(X, ℂ), HasCompactSupport φ → SliceEq a u w φ) (φ : 𝓢(X, ℂ)) :
    SliceEq a u w φ := by
  let b : ContDiffBump (0 : X) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbd : Differentiable ℝ b := b.contDiff.differentiable (n := 1) one_ne_zero
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖fderiv ℝ b x‖ ≤ M := by
    have hc : Continuous (fderiv ℝ b) := (b.contDiff (n := 1)).continuous_fderiv one_ne_zero
    exact (hc.bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ))
  let c : ℕ → ℝ := fun n => (n + 1 : ℝ)⁻¹
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  have hc1 : ∀ n, c n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by simp)
  have hclim : Tendsto c atTop (𝓝 0) := by
    simpa [c, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let χ : ℕ → X → ℝ := fun n x => b (c n • x)
  have hχs : ∀ n, ContDiff ℝ ∞ (χ n) := fun n => b.contDiff.comp (contDiff_const_smul (c n))
  have hχc : ∀ n, HasCompactSupport (χ n) := fun n =>
    b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (c n) (hc0 n).ne')
  have hχd : ∀ n x, HasFDerivAt (χ n) (c n • fderiv ℝ b (c n • x)) x := by
    intro n x
    have := (hbd (c n • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (c n))
    refine this.congr_fderiv ?_
    ext y
    simp
  let θ : ℕ → 𝓢(X, ℂ) := fun n =>
    HasCompactSupport.toSchwartzMap (f := fun x => χ n x • φ x) (hχc n).smul_right
      ((hχs n).smul (φ.smooth ⊤))
  have hθ : ∀ n x, θ n x = χ n x • φ x := fun n x => rfl
  have hθd : ∀ n x, fderiv ℝ (θ n) x a =
      χ n x • fderiv ℝ φ x a + (c n * fderiv ℝ b (c n • x) a) • φ x := by
    intro n x
    have e : HasFDerivAt (θ n) _ x := (hχd n x).smul (φ.hasFDerivAt x)
    rw [e.fderiv]
    simp
  have hzero : ∀ n, ∫ x, (u x * fderiv ℝ (θ n) x a + w x * θ n x) = 0 := fun n =>
    h (θ n) (hχc n).smul_right
  have i1 : Integrable fun x => u x * fderiv ℝ φ x a :=
    hu.integrable_mul ((∂_{a} φ).memLp 2 volume)
  have i2 : Integrable fun x => w x * φ x := hw.integrable_mul (φ.memLp 2 volume)
  have i3 : Integrable fun x => u x * φ x := hu.integrable_mul (φ.memLp 2 volume)
  have hlim : Tendsto (fun n => ∫ x, (u x * fderiv ℝ (θ n) x a + w x * θ n x)) atTop
      (𝓝 (∫ x, (u x * fderiv ℝ φ x a + w x * φ x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖u x * fderiv ℝ φ x a‖ + M * ‖a‖ * ‖u x * φ x‖ + ‖w x * φ x‖) (fun n => ?_)
      ((i1.norm.add (i3.norm.const_mul _)).add i2.norm) (fun n => .of_forall fun x => ?_)
      (.of_forall fun x => ?_)
    · exact (hu.aestronglyMeasurable.mul ((∂_{a} (θ n)).continuous.aestronglyMeasurable)).add
        (hw.aestronglyMeasurable.mul (θ n).continuous.aestronglyMeasurable)
    · have b0 : 0 ≤ χ n x := b.nonneg
      have b1 : χ n x ≤ 1 := b.le_one
      have b2 : |c n * fderiv ℝ b (c n • x) a| ≤ M * ‖a‖ := by
        rw [abs_mul, abs_of_pos (hc0 n)]
        calc c n * |fderiv ℝ b (c n • x) a| ≤ 1 * (M * ‖a‖) := by
              refine mul_le_mul (hc1 n) ?_ (abs_nonneg _) zero_le_one
              exact ((fderiv ℝ b (c n • x)).le_opNorm a).trans
                (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg a))
          _ = M * ‖a‖ := one_mul _
      rw [hθd, hθ]
      have e : u x * (χ n x • fderiv ℝ φ x a + (c n * fderiv ℝ b (c n • x) a) • φ x) +
          w x * χ n x • φ x = χ n x • (u x * fderiv ℝ φ x a) +
            (c n * fderiv ℝ b (c n • x) a) • (u x * φ x) + χ n x • (w x * φ x) := by
        simp only [Complex.real_smul]
        ring
      rw [e]
      refine (norm_add₃_le).trans (add_le_add_three ?_ ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg b0]
        exact mul_le_of_le_one_left (norm_nonneg _) b1
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right b2 (norm_nonneg _)
      · rw [norm_smul, Real.norm_of_nonneg b0]
        exact mul_le_of_le_one_left (norm_nonneg _) b1
    · have hcx : Tendsto (fun n => c n • x) atTop (𝓝 0) := by
        simpa using hclim.smul_const x
      have t1 : Tendsto (fun n => χ n x) atTop (𝓝 1) := by
        have := (b.continuous.tendsto 0).comp hcx
        rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)] at this
        exact this
      have t2 : Tendsto (fun n => c n * fderiv ℝ b (c n • x) a) atTop (𝓝 0) := by
        have hc : Continuous fun y => fderiv ℝ b y a :=
          ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero).clm_apply continuous_const
        simpa using hclim.mul ((hc.tendsto 0).comp hcx)
      simp only [hθd, hθ]
      have t3 := ((t1.smul_const (fderiv ℝ φ x a)).add (t2.smul_const (φ x))).const_mul (u x)
      have t4 := (t1.smul_const (φ x)).const_mul (w x)
      simpa using t3.add t4
  exact tendsto_nhds_unique hlim (by simpa only [hzero] using tendsto_const_nhds)

/-- **Slices of a weak solution.** At almost every velocity `v` the slices of `f` and `g` are square
integrable and solve `a(v) · ∇ₓ f(·, v) = g(·, v)`, tested against every Schwartz function. -/
theorem IsWeakTransport.ae_slice (ha : Continuous a) (hf : MemLp f 2 (volume.prod μ))
    (hg : MemLp g 2 (volume.prod μ)) (h : IsWeakTransport μ a f g) :
    ∀ᵐ v ∂μ, MemLp (fun x => f (x, v)) 2 ∧ MemLp (fun x => g (x, v)) 2 ∧
      ∀ φ : 𝓢(X, ℂ), ∫ x, f (x, v) * fderiv ℝ φ x (a v) = -∫ x, g (x, v) * φ x := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : ProperSpace (X →L[ℝ] ℂ) := FiniteDimensional.proper ℝ _
  have hsep : IsSeparable (toGraph '' {φ : 𝓢(X, ℂ) | HasCompactSupport φ}) :=
    IsSeparable.of_separableSpace _
  obtain ⟨t, ht, htc, hcl⟩ := hsep.exists_countable_dense_subset
  have ht' : ∀ q ∈ t, ∃ φ : 𝓢(X, ℂ), HasCompactSupport φ ∧ toGraph φ = q := fun q hq => ht hq
  choose! s hs hst using ht'
  have hslice : ∀ {F : X × V → ℂ}, MemLp F 2 (volume.prod μ) →
      ∀ᵐ v ∂μ, MemLp (fun x => F (x, v)) 2 := by
    intro F hF
    have hsq := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
    filter_upwards [hsq.prod_left_ae, hF.aestronglyMeasurable.prodMk_right] with v h1 h2
    exact (memLp_two_iff_integrable_sq_norm h2).mpr h1
  have hall : ∀ᵐ v ∂μ, ∀ q ∈ t, ∫ x, slicePairing a f g (s q) (x, v) = 0 :=
    (ae_ball_iff htc).mpr fun q hq => ae_slice_of_hasCompactSupport ha hf hg h (s q) (hs q hq)
  filter_upwards [hslice hf, hslice hg, hall] with v hfv hgv hv
  refine ⟨hfv, hgv, fun φ => ?_⟩
  have key : SliceEq (a v) (fun x => f (x, v)) (fun x => g (x, v)) φ := by
    refine sliceEq_of_hasCompactSupport hfv hgv (a v) (fun θ hθ => ?_) φ
    refine sliceEq_of_mem_closure hfv hgv (a v) (D := s '' t) ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact hv q hq
    · have : toGraph '' (s '' t) = t := by
        rw [image_image]
        exact (image_congr fun q hq => hst q hq).trans (image_id t)
      rw [this]
      exact hcl ⟨θ, hθ, rfl⟩
  have i1 : Integrable fun x => f (x, v) * fderiv ℝ φ x (a v) :=
    hfv.integrable_mul ((∂_{a v} φ).memLp 2 volume)
  have i2 : Integrable fun x => g (x, v) * φ x := hgv.integrable_mul (φ.memLp 2 volume)
  rw [SliceEq, integral_add i1 i2] at key
  exact eq_neg_of_add_eq_zero_left key

end Slices

end TruthMines.Core.Analysis.FluidKinetic
