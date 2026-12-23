module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyWellPosedness
public import TruthMines.Core.Analysis.HyperbolicPDE.SpacetimeWeak
import Mathlib.Tactic.Linarith

/-!
# From the variational Cauchy solution to geometric spacetime tests

The time-localized equation uses an actual separated test, not a velocity test. For
a spatial realization the coefficient pairings are specified on **all** vectors,
independently of any solution. The physical spatial derivative is identified with
`mfderiv` only for smooth spatial representatives and compact spatial tests.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff Manifold
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Separated spatial tests recover the interior distributional momentum equation in
the same sign convention as the geometric wave. Incoming terms vanish by support. -/
theorem energySolution_separated {J : V →L[ℝ] H} {s t : ℝ} {G : PrincipalForms J s t}
    {u₀ : V} {v₀ : H} {f w : TimeL2 H s t} {u : TimeL2 V s t}
    (h : IsEnergySolution G u₀ v₀ f u w) (q : V) {η : ℝ → ℝ}
    (hη : ContDiff ℝ 1 η) (hS : tsupport η ⊆ Ioo s t) :
    Integrable (fun r => deriv η r * G.mass r (w r) (J q)) ∧
    Integrable (fun r => η r * (G.stiffness r (u r) q - inner ℝ (f r) (J q))) ∧
    (∫ r, deriv η r * G.mass r (w r) (J q)) =
      ∫ r, η r * (G.stiffness r (u r) q - inner ℝ (f r) (J q)) := by
  have hz {r : ℝ} (hr : r ∉ Ioo s t) : η r = 0 := by
    by_contra hn
    exact hr (hS (subset_tsupport η (Function.mem_support.mpr hn)))
  have hdz {r : ℝ} (hr : r ∉ Ioo s t) : deriv η r = 0 := by
    by_contra hn
    exact hr (hS (support_deriv_subset (Function.mem_support.mpr hn)))
  let φ := fun r => η r • q
  have cφ : ContDiff ℝ 1 φ := hη.smul contDiff_const
  have dφ (r) : deriv φ r = deriv η r • q :=
    ((((contDiff_one_iff_deriv.mp hη).1 r).hasDerivAt).smul_const q).deriv
  obtain ⟨im,ia,iF,e⟩ := h.2 φ cφ (by simp [φ,hz (r := t) (by simp)])
  simp only [φ,dφ,map_smul,smul_eq_mul,real_inner_smul_right] at im ia iF e
  have es : η s = 0 := hz (by simp)
  have ir : Integrable (fun r => η r*(G.stiffness r (u r) q - inner ℝ (f r) (J q))) (slab s t) := by
    simpa only [mul_sub] using ia.sub' iF
  have eq : (∫ r,deriv η r * G.mass r (w r) (J q) ∂slab s t) =
      ∫ r,η r*(G.stiffness r (u r) q - inner ℝ (f r) (J q)) ∂slab s t := by
    simp only [es,zero_mul,add_zero] at e
    simp only [mul_sub]; rw [integral_sub ia iF]; linarith
  have z₁ (r) (hr : r ∉ Ioc s t) : deriv η r * G.mass r (w r) (J q) = 0 := by
    rw [hdz (fun hi => hr ⟨hi.1,hi.2.le⟩),zero_mul]
  have z₂ (r) (hr : r ∉ Ioc s t) :
      η r * (G.stiffness r (u r) q - inner ℝ (f r) (J q)) = 0 := by
    rw [hz (fun hi => hr ⟨hi.1,hi.2.le⟩),zero_mul]
  refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero im z₁,
    IntegrableOn.integrable_of_forall_notMem_eq_zero ir z₂,?_⟩
  simpa only [slab,setIntegral_eq_integral_of_forall_compl_eq_zero z₁,
    setIntegral_eq_integral_of_forall_compl_eq_zero z₂] using eq

section Geometry
variable {E N M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace N]
  {I : ModelWithCorners ℝ E N} [TopologicalSpace M] [ChartedSpace N M] [IsManifold I ∞ M]
  [MeasurableSpace M] {μ : Measure M}

/-- Smooth-core specialization into the existing manifold weak wave predicate.
Spatial realization hypotheses are statements about the coefficients and test core,
not an equation on the Cauchy solution. The conclusion uses the chosen field U only
through its spatial differential. We require almost-everywhere gradient agreement,
not smoothness of U or equality of its values with the pivot displacement. -/
theorem isSpacetimeWeakWaveOn_of_energySolution
    (C : WaveCoefficients I (M := M)) {s t : ℝ}
    {J : V →L[ℝ] Lp ℝ 2 μ} (G : PrincipalForms J s t)
    (D : V → (x : M) → SliceCovector I x)
    (mass : ∀ r (v z : Lp ℝ 2 μ), G.mass r v z = ∫ x, C.mass r x * v x * z x ∂μ)
    (form : ∀ r p q, Integrable (fun x => C.form r x (D p x) (D q x)) μ ∧
      G.stiffness r p q = ∫ x, C.form r x (D p x) (D q x) ∂μ)
    (core : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) 1 φ → HasCompactSupport φ →
      ∃ q : V, (J q : M → ℝ) =ᵐ[μ] φ ∧ ∀ᵐ x ∂μ, D q x = spatialD I φ x)
    {u₀ : V} {v₀ : Lp ℝ 2 μ} {f w : TimeL2 (Lp ℝ 2 μ) s t} {u : TimeL2 V s t}
    (h : IsEnergySolution G u₀ v₀ f u w)
    (U : ℝ → M → ℝ)
    (grad : ∀ᵐ r ∂slab s t, ∀ᵐ x ∂μ, D (u r) x = spatialD I (U r) x) :
    IsSpacetimeWeakWaveOn C μ (Ioo s t) U (fun r x => w r x) (fun r x => f r x) := by
  intro φ cφ hφ η hη _ hS
  obtain ⟨q,hq,hD⟩ := core φ cφ hφ
  obtain ⟨im,ia,eq⟩ := energySolution_separated h q (hη.of_le (by simp)) hS
  let P := fun r => ∫ x, C.mass r x * w r x * φ x ∂μ
  let A := fun r => ∫ x, C.form r x (spatialD I (U r) x) (spatialD I φ x) - f r x * φ x ∂μ
  have mEq (r : ℝ) : G.mass r (w r) (J q) = P r := by
    rw [mass]; apply integral_congr_ae
    filter_upwards [hq] with x hx; rw [hx]
  have aEq : (fun r => G.stiffness r (u r) q - inner ℝ (f r) (J q)) =ᵐ[slab s t] A := by
    filter_upwards [grad] with r hr
    obtain ⟨iA,a⟩ := form r (u r) q
    have iF := L2.integrable_inner (𝕜 := ℝ) (f r) (J q)
    rw [a,L2.inner_def,← integral_sub iA iF]
    apply integral_congr_ae
    filter_upwards [hr,hD,hq] with x hx hy hz
    simp only [hx,hy,hz,Real.inner_apply,mul_comm]
  have allEq : (fun r => η r * (G.stiffness r (u r) q - inner ℝ (f r) (J q))) =ᵐ[(volume : Measure ℝ)]
      fun r => η r * A r := by
    have loc := (ae_restrict_iff' measurableSet_Ioc).1 aEq
    filter_upwards [loc] with r hr
    by_cases hi : r ∈ Ioc s t
    · rw [show G.stiffness r (u r) q - inner ℝ (f r) (J q) = A r from hr hi]
    · have z : η r = 0 := by
        by_contra hn
        have hio := hS (subset_tsupport η (Function.mem_support.mpr hn))
        exact hi ⟨hio.1,hio.2.le⟩
      rw [z,zero_mul,zero_mul]
  change Integrable (fun r => deriv η r * P r) ∧ Integrable (fun r => η r * A r) ∧
    (∫ r, deriv η r * P r) = ∫ r, η r * A r
  simp only [mEq] at im eq
  exact ⟨im,ia.congr allEq,eq.trans (integral_congr_ae allEq)⟩
end Geometry
end TruthMines.Core.Analysis.HyperbolicPDE.Variational
