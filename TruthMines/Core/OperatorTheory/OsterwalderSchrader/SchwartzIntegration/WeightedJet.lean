module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.FeatureIntegral
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Finite collections of genuine weighted Schwartz derivatives -/

@[expose] public section

set_option autoImplicit false


noncomputable section
open Set Filter MeasureTheory
open scoped SchwartzMap Topology ContDiff BigOperators

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.WeightedJet

/-- Pin the standard norm-derived enorm for function bundles, whose
topology also has a direct, definitionally equal presentation. -/
@[instance_reducible] def normContinuousENorm (V : Type*) [SeminormedAddCommGroup V] : ContinuousENorm V :=
  inferInstance

scoped instance boundedFunctionsContinuousENorm {V W : Type*} [TopologicalSpace V]
    [NormedAddCommGroup W] : ContinuousENorm (BoundedContinuousFunction V W) :=
  normContinuousENorm _

scoped instance linearMapsContinuousENorm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : ContinuousENorm (V→L[ℝ]W) :=
  normContinuousENorm _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Jet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin n=>E) ℂ

/-- Real derivatives of each weighted order, with genuine supremum
norm, in the Banach space of bounded continuous functions. -/
def weightedJet (k n : ℕ) (f : 𝓢(E,ℂ)) : BoundedContinuousFunction E (Jet E n) :=
  let bd : ∃ C : ℝ, ∀ x, ‖‖x‖^k • iteratedFDeriv ℝ n (f:E→ℂ) x‖≤C := by
    obtain ⟨C,hC⟩ := f.decay' k n
    refine ⟨C,fun x=>?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg x) k)]
    exact hC x
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x=>‖x‖^k • iteratedFDeriv ℝ n (f:E→ℂ) x)
    ((continuous_norm.pow k).smul (f.smooth'.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)))
    (Classical.choose bd) (Classical.choose_spec bd)

@[simp] theorem weightedJet_apply (k n : ℕ) (f : 𝓢(E,ℂ)) (p : E) :
    weightedJet k n f p=‖p‖^k • iteratedFDeriv ℝ n (f:E→ℂ) p := rfl

theorem seminorm_le_weightedJet (k n : ℕ) (f : 𝓢(E,ℂ)) :
    SchwartzMap.seminorm ℂ k n f ≤ ‖weightedJet k n f‖ := by
  have hn : 0≤‖weightedJet k n f‖ :=
    (norm_nonneg ((weightedJet k n f) (0:E))).trans ((weightedJet k n f).norm_coe_le_norm 0)
  refine SchwartzMap.seminorm_le_bound ℂ k n f hn ?_
  intro p
  simpa [weightedJet_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg p) k)]
    using (weightedJet k n f).norm_coe_le_norm p

abbrev Features (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset (ℕ×ℕ)) := (i : s) → BoundedContinuousFunction E (Jet E i.val.2)

scoped instance finiteJetFeaturesContinuousENorm (s : Finset (ℕ×ℕ)) :
    ContinuousENorm (Features E s) := normContinuousENorm (Features E s)

/-- The weighted derivative as a linear map to its actual supremum-norm space. -/
def weightedJetLinearMap (k n : ℕ) : 𝓢(E,ℂ) →ₗ[ℂ] BoundedContinuousFunction E (Jet E n) where
  toFun := weightedJet k n
  map_add' f g := by
    apply BoundedContinuousFunction.ext
    intro p
    change ‖p‖^k • iteratedFDeriv ℝ n ((f:E→ℂ)+(g:E→ℂ)) p =
      ‖p‖^k • iteratedFDeriv ℝ n (f:E→ℂ) p + ‖p‖^k • iteratedFDeriv ℝ n (g:E→ℂ) p
    have hf : ContDiffAt ℝ (n:ℕ) (f:E→ℂ) p :=
      (f.smooth'.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hg : ContDiffAt ℝ (n:ℕ) (g:E→ℂ) p :=
      (g.smooth'.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [iteratedFDeriv_add_apply hf hg, smul_add]
  map_smul' c f := by
    apply BoundedContinuousFunction.ext
    intro p
    change ‖p‖^k • iteratedFDeriv ℝ n (c • (f:E→ℂ)) p =
      c • (‖p‖^k • iteratedFDeriv ℝ n (f:E→ℂ) p)
    have hf : ContDiffAt ℝ (n:ℕ) (f:E→ℂ) p :=
      (f.smooth'.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [iteratedFDeriv_const_smul_apply (a:=c) hf, smul_comm]

theorem weightedJet_norm_le_seminorm (k n : ℕ) (f : 𝓢(E,ℂ)) :
    ‖weightedJet k n f‖ ≤ SchwartzMap.seminorm ℂ k n f := by
  apply (BoundedContinuousFunction.norm_le (apply_nonneg _ _)).2
  intro x
  rw [weightedJet_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact SchwartzMap.le_seminorm ℂ k n f x

theorem continuous_weightedJet (k n : ℕ) :
    Continuous (weightedJet k n : 𝓢(E,ℂ) → BoundedContinuousFunction E (Jet E n)) := by
  rw [continuous_iff_continuousAt]
  intro f
  apply Metric.tendsto_nhds.2
  intro ε hε
  have ht : Tendsto (fun g : 𝓢(E,ℂ) => g-f) (𝓝 f) (𝓝 0) := by
    have hc : Continuous (fun g : 𝓢(E,ℂ) => g-f) := continuous_id.sub continuous_const
    simpa only [sub_self] using hc.tendsto f
  have hS := ((schwartz_withSeminorms ℂ E ℂ).continuous_seminorm (k,n)).tendsto
    (0 : 𝓢(E,ℂ))
  have hzero : Tendsto (fun g : 𝓢(E,ℂ) => SchwartzMap.seminorm ℂ k n (g-f))
      (𝓝 f) (𝓝 0) := by
    change Tendsto ((SchwartzMap.seminorm ℂ k n) ∘ fun g => g-f) (𝓝 f) (𝓝 0)
    simpa [schwartzSeminormFamily] using hS.comp ht
  filter_upwards [hzero.eventually (Iio_mem_nhds hε)] with g hg
  change dist (weightedJet k n g) (weightedJet k n f) < ε
  apply lt_of_le_of_lt _ hg
  apply (BoundedContinuousFunction.dist_le (apply_nonneg _ _)).2
  intro x
  rw [dist_eq_norm]
  have hjet : weightedJet k n (g-f) x = weightedJet k n g x - weightedJet k n f x := by
    exact congrArg (fun v : BoundedContinuousFunction E (Jet E n) => v x)
      (map_sub (weightedJetLinearMap k n) g f)
  rw [← hjet]
  exact ((weightedJet k n (g-f)).norm_coe_le_norm x).trans (weightedJet_norm_le_seminorm k n (g-f))

def features (s : Finset (ℕ×ℕ)) : 𝓢(E,ℂ)→ₗ[ℂ] Features E s :=
  LinearMap.pi fun i => weightedJetLinearMap i.val.1 i.val.2

@[simp] theorem features_apply (s : Finset (ℕ×ℕ)) (f : 𝓢(E,ℂ)) (i : s) :
    features s f i=weightedJet i.val.1 i.val.2 f := rfl

/-- Every continuous distribution is controlled by one fixed finite
Banach collection of Schwartz jets. This justifies Bochner
interchanges through a finite-feature factor, without declaring
the Fréchet Schwartz space to be normable. -/
theorem distribution_bound_features (T : 𝓢(E,ℂ)→L[ℂ]ℂ) :
    ∃ (s : Finset (ℕ×ℕ)) (C : ℝ), 0≤C ∧
      ∀ f, ‖T f‖≤ C*‖features s f‖ := by
  classical
  let P := (normSeminorm ℂ ℂ).comp T.toLinearMap
  obtain ⟨s,C,_,h⟩ := Seminorm.bound_sum_of_continuous (schwartz_withSeminorms ℂ E ℂ) P
    (continuous_norm.comp T.continuous)
  refine ⟨s,(C:ℝ)*(s.card:ℝ),by positivity,fun f=>?_⟩
  have e : (∑ j ∈ s, schwartzSeminormFamily ℂ E ℂ j) f =
      ∑ j ∈ s, SchwartzMap.seminorm ℂ j.1 j.2 f := by
    clear h
    induction s using Finset.induction_on with
    | empty => simp
    | insert j t hj ih => simp [Finset.sum_insert hj,schwartzSeminormFamily]
  have hsum : ∑ j ∈ s, SchwartzMap.seminorm ℂ j.1 j.2 f ≤
      (s.card:ℝ)*‖features s f‖ := by
    calc
      _ ≤ ∑ _ ∈ s, ‖features s f‖ := Finset.sum_le_sum fun j hj=>
        (seminorm_le_weightedJet j.1 j.2 f).trans (norm_le_pi_norm (features s f) ⟨j,hj⟩)
      _ = _ := by simp
  have hf := h f
  change ‖T f‖≤(C:ℝ)*(∑ j ∈ s,schwartzSeminormFamily ℂ E ℂ j) f at hf
  rw [e] at hf
  exact (hf.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq (by ring)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.WeightedJet
