import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeInterchangeProbe
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section
open Set Filter MeasureTheory
open scoped SchwartzMap Topology ContDiff BigOperators

namespace OSWForwardTubeSchwartzFeatures

/-- Pin the standard norm-derived enorm for function bundles, whose
topology also has a direct, definitionally equal presentation. -/
@[instance_reducible] private def normContinuousENorm (V : Type*) [SeminormedAddCommGroup V] : ContinuousENorm V :=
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

def features (s : Finset (ℕ×ℕ)) : 𝓢(E,ℂ)→ₗ[ℂ] Features E s where
  toFun f i := weightedJet i.val.1 i.val.2 f
  map_add' f g := by
    funext i
    apply BoundedContinuousFunction.ext
    intro p
    change ‖p‖^i.val.1 • iteratedFDeriv ℝ i.val.2 ((f:E→ℂ)+(g:E→ℂ)) p =
      ‖p‖^i.val.1 • iteratedFDeriv ℝ i.val.2 (f:E→ℂ) p +
        ‖p‖^i.val.1 • iteratedFDeriv ℝ i.val.2 (g:E→ℂ) p
    have hf : ContDiffAt ℝ (i.val.2:ℕ) (f:E→ℂ) p :=
      (f.smooth'.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hg : ContDiffAt ℝ (i.val.2:ℕ) (g:E→ℂ) p :=
      (g.smooth'.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [iteratedFDeriv_add_apply hf hg,smul_add]
  map_smul' c f := by
    funext i
    apply BoundedContinuousFunction.ext
    intro p
    change ‖p‖^i.val.1 • iteratedFDeriv ℝ i.val.2 (c • (f:E→ℂ)) p =
      c • (‖p‖^i.val.1 • iteratedFDeriv ℝ i.val.2 (f:E→ℂ) p)
    have hf : ContDiffAt ℝ (i.val.2:ℕ) (f:E→ℂ) p :=
      (f.smooth'.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    rw [iteratedFDeriv_const_smul_apply (a:=c) hf,smul_comm]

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
    | insert j t hj ih => simp [Finset.sum_insert hj,schwartzSeminormFamily,ih]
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

#print axioms features
#print axioms distribution_bound_features
end OSWForwardTubeSchwartzFeatures
