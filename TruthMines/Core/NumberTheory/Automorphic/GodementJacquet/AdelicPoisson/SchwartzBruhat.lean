-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.BlockIntegration
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Lattice
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.LocalFinite

/-! # Schwartz–Bruhat tests and their true adelic Fourier transform

The archimedean factor is a Schwartz function on the joint vector space.
At a finite place a test is an arbitrary compactly supported locally
constant function. The standard integral cube is used at almost every place.
-/

@[expose] public section

open Filter MeasureTheory MeasureTheory.Measure NumberField Set
open TruthMines.Core.NumberTheory.Arith
open scoped Classical ENNReal RestrictedProduct SchwartzMap Topology

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

noncomputable section

variable {I K : Type*} [Fintype I] [Field K] [NumberField K]

abbrev FiniteVector (I : Type*) (w : FinPlace K) := I → (Place.fin w).Completion

/-- The characteristic function of the product of the local integer rings. -/
def basicVec (I : Type*) [Fintype I] (w : FinPlace K) : FiniteVector I w → ℂ :=
  (integerVec I K (Place.fin w) : Set _).indicator (fun _ => 1)

lemma basicVec_eq (w : FinPlace K) (x : FiniteVector I w) :
    basicVec I w x = ∏ i, (Place.fin w).basic (x i) := by
  have hm (i) : x i ∈ (Place.fin w).subring ↔ ‖x i‖ ≤ 1 := Place.mem_subring_fin w _
  by_cases h : x ∈ integerVec I K (Place.fin w)
  · have hall (i : I) : ‖x i‖ ≤ 1 := (hm i).mp ((AddSubgroup.mem_pi _).mp h i (Set.mem_univ _))
    simp [basicVec, Place.basic, h, hall]
  · have hex : ∃ i : I, ¬ ‖x i‖ ≤ 1 := by
      contrapose! h
      exact (AddSubgroup.mem_pi _).mpr fun i _ => (hm i).mpr (h i)
    obtain ⟨i,hi⟩ := hex
    rw [basicVec, indicator_of_notMem h]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold Place.basic
    exact indicator_of_notMem (s := {a | ‖a‖ ≤ 1}) hi _

lemma basicVec_finiteTest (w : FinPlace K) :
    CompactLocallyConstant (Place.fin w) (basicVec I w) := by
  simp_rw [show basicVec I w = fun x : FiniteVector I w => ∏ i, (Place.fin w).basic (x i) from
    funext (basicVec_eq w)]
  exact CompactLocallyConstant.product _ (fun _ => Place.test_basic _)

private lemma eventually_basicVec_volume :
    ∀ᶠ w : FinPlace K in cofinite,
      (localVectorMeasure I K (Place.fin w)) (integerVec I K (Place.fin w) : Set _) = 1 := by
  filter_upwards [Place.eventually_iff_fin.mp Place.eventually_dx_subring] with w hw
  change Measure.pi (fun _ : I => (Place.fin w).dx)
    (Set.pi Set.univ fun _ : I => ((Place.fin w).subring : Set _)) = 1
  rw [Measure.pi_pi]
  simp [hw]

private lemma basicVec_integrals (w : FinPlace K)
    (hw : (localVectorMeasure I K (Place.fin w)) (integerVec I K (Place.fin w) : Set _) = 1) :
    (∫ x, basicVec I w x ∂localVectorMeasure I K (Place.fin w)) = 1 ∧
      (∫ x, ‖basicVec I w x‖ ∂localVectorMeasure I K (Place.fin w)) = 1 := by
  have hs := (integerVec_isOpen I K (Place.fin w)).measurableSet
  constructor
  · rw [basicVec, integral_indicator hs, setIntegral_const, measureReal_def, hw]
    simp
  · simp only [basicVec, norm_indicator_eq_indicator_norm, norm_one, integral_indicator hs,
      setIntegral_const, measureReal_def, hw, ENNReal.toReal_one, smul_eq_mul, mul_one]

private lemma eventually_fourier_basicVec :
    ∀ᶠ w : FinPlace K in cofinite, localVecFourier (Place.fin w) (basicVec I w) = basicVec I w := by
  filter_upwards [Place.eventually_iff_fin.mp (Place.fourier_basic (K := K))] with w hw
  funext y
  rw [show basicVec I w = fun x : FiniteVector I w => ∏ i, (Place.fin w).basic (x i) from
    funext (basicVec_eq w), localVecFourier_product]
  simp_rw [hw]

/-- A restricted tensor with arbitrary shape at the archimedean block and at
the finitely many nonstandard finite places. The full test space is its span. -/
structure RestrictedTest (I K : Type*) [Fintype I] [Field K] [NumberField K] where
  arch : 𝓢(ArchVector I K, ℂ)
  fin (w : FinPlace K) : FiniteVector I w → ℂ
  finite_test (w) : CompactLocallyConstant (Place.fin w) (fin w)
  standard : ∀ᶠ w : FinPlace K in cofinite, fin w = basicVec I w

def RestrictedTest.eval (T : RestrictedTest I K) (x : I → Adele K) : ℂ :=
  restrictedTensor T.arch T.fin (toLocal I K x)

private theorem standard_integral_data {f : (w : FinPlace K) → FiniteVector I w → ℂ}
    (hs : ∀ᶠ w : FinPlace K in cofinite, f w = basicVec I w) :
    ∀ᶠ w : FinPlace K in cofinite,
      (∀ x ∈ (integerVec I K (Place.fin w) : Set _), f w x = 1) ∧
      (∫ x, f w x ∂localVectorMeasure I K (Place.fin w)) = 1 ∧
      (∫ x, ‖f w x‖ ∂localVectorMeasure I K (Place.fin w)) = 1 := by
  filter_upwards [hs, eventually_basicVec_volume (I := I) (K := K)] with w hw hvol
  rw [hw]
  exact ⟨fun x hx => indicator_of_mem hx _, basicVec_integrals w hvol⟩

theorem RestrictedTest.continuous (T : RestrictedTest I K) : Continuous T.eval :=
  (restrictedTensor_continuous _ _ T.arch.continuous (fun w => (T.finite_test w).1.continuous)
    ((standard_integral_data T.standard).mono fun _ h => h.1)).comp (toLocal_continuous I K)

private theorem integral_tensor (A : ArchVector I K → ℂ)
    (f : (w : FinPlace K) → FiniteVector I w → ℂ)
    (hA : Integrable A (archVectorMeasure I K))
    (hf : ∀ w, Integrable (f w) (localVectorMeasure I K (Place.fin w)))
    (hs : ∀ᶠ w in cofinite, f w = basicVec I w) :
    Integrable (fun x => restrictedTensor A f (toLocal I K x)) (dxVec I K) ∧
      (∫ x, restrictedTensor A f (toLocal I K x) ∂dxVec I K) =
        (∫ x, A x ∂archVectorMeasure I K) *
        ∏ᶠ w, ∫ x, f w x ∂localVectorMeasure I K (Place.fin w) := by
  have h := restrictedTensor_integral (projective_map (ι := I) (K := K)) A f hA hf
    (standard_integral_data hs)
  have hm : MeasurePreserving (toLocal I K) (dxVec I K)
      ((dxVec I K).map (toLocal I K)) :=
    ⟨(toLocal_continuous I K).measurable,rfl⟩
  refine ⟨(hm.integrable_comp h.1.1).mpr h.1, ?_⟩
  exact (integral_map hm.measurable.aemeasurable h.1.1).symm.trans h.2

theorem RestrictedTest.integrable (T : RestrictedTest I K) :
    Integrable T.eval (dxVec I K) :=
  (integral_tensor _ _ (archSchwartz_integrable I K T.arch) (fun w => (T.finite_test w).integrable) T.standard).1

private def archPhase (y x : ArchVector I K) : ℂ :=
  Thesis.phase (-(∑ w : InfinitePlace K, ∑ i : I, Place.Infinity.localTrace w (x w i * y w i)))

private def finitePhase (w : FinPlace K) (y x : FiniteVector I w) : ℂ :=
  (Place.fin w).psi (-(∑ i, y i * x i))

private lemma archPhase_continuous (y : ArchVector I K) : Continuous (archPhase y) := by
  have hj (w : InfinitePlace K) (i : I) : Continuous (fun x : ArchVector I K => x w i) :=
    (continuous_apply i).comp (continuous_apply w)
  unfold archPhase
  exact Thesis.continuous_phase.comp ((continuous_finsetSum _ fun w _ =>
    continuous_finsetSum _ fun i _ =>
      (Place.Infinity.continuous_localTrace w).comp ((hj w i).mul continuous_const)).neg)

private lemma finitePhase_continuous (w : FinPlace K) (y : FiniteVector I w) :
    Continuous (finitePhase w y) :=
  (Place.fin w).continuous_psi.comp ((continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_apply i)).neg)

private lemma adele_eval_neg_dot (v : Place K) (y x : I → Adele K) :
    (-(∑ i, y i * x i)) v = -(∑ i, y i v * x i v) := by
  change (Adele.eval v) (-(∑ i, y i * x i)) = _
  simp only [map_neg, _root_.map_sum, map_mul, Adele.eval_apply]

private lemma eval_phase (y x : I → Adele K) :
    Adele.psi (-(∑ i, y i * x i)) =
      archPhase (fun w i => y i (Place.inf w)) (fun w i => x i (Place.inf w)) *
      ∏ᶠ w : FinPlace K, finitePhase w (fun i => y i (Place.fin w)) (fun i => x i (Place.fin w)) := by
  rw [Adele.psi_def, Place.finprod_split (Adele.finite_psi _)]
  simp only [adele_eval_neg_dot, finitePhase]
  congr 1
  unfold archPhase
  rw [← Finset.sum_neg_distrib (s := (Finset.univ : Finset (InfinitePlace K))), Thesis.phase_sum]
  apply Finset.prod_congr rfl
  intro w _
  simp only [Place.psi_inf, map_neg, _root_.map_sum]
  congr 2
  exact Finset.sum_congr rfl fun i _ => congrArg (Place.Infinity.localTrace w) (mul_comm _ _)

private lemma modulated_standard (T : RestrictedTest I K) (y : I → Adele K) :
    ∀ᶠ w : FinPlace K in cofinite,
      (fun x => T.fin w x * finitePhase w (fun i => y i (Place.fin w)) x) = basicVec I w := by
  have hY : ∀ᶠ w : FinPlace K in cofinite, ∀ i : I, y i (Place.fin w) ∈ (Place.fin w).subring :=
    eventually_all.mpr fun i => Place.eventually_iff_fin.mp (y i).eventually_mem
  filter_upwards [T.standard,hY] with w hw hy
  funext x
  rw [hw]
  by_cases hx : x ∈ integerVec I K (Place.fin w)
  · have hm : -(∑ i, y i (Place.fin w) * x i) ∈ (Place.fin w).subring :=
      (Place.fin w).subring.neg_mem (sum_mem fun i _ =>
        (Place.fin w).subring.mul_mem (hy i) ((AddSubgroup.mem_pi _).mp hx i (Set.mem_univ _)))
    rw [finitePhase, Place.psi_fin_eq_one w _ ((Place.mem_subring_fin w _).mp hm), mul_one]
  · rw [show basicVec I w x = 0 from indicator_of_notMem hx _, zero_mul]

/-- The exact Euler factorization for the actual adelic Fourier integral. -/
theorem RestrictedTest.fourier_eval (T : RestrictedTest I K) (y : I → Adele K) :
    vecFourier I K T.eval y =
      archVectorFourier I K T.arch (fun w i => y i (Place.inf w)) *
      ∏ᶠ w : FinPlace K, localVecFourier (Place.fin w) (T.fin w) (fun i => y i (Place.fin w)) := by
  let A (x : ArchVector I K) := T.arch x * archPhase (fun w i => y i (Place.inf w)) x
  let f (w : FinPlace K) (x : FiniteVector I w) :=
    T.fin w x * finitePhase w (fun i => y i (Place.fin w)) x
  have hA : Integrable A (archVectorMeasure I K) :=
    (archSchwartz_integrable I K T.arch).mono
      ((T.arch.continuous.mul (archPhase_continuous _)).aestronglyMeasurable)
      (by filter_upwards [] with x; simp [A, archPhase])
  have hf (w : FinPlace K) : Integrable (f w) (localVectorMeasure I K (Place.fin w)) :=
    ((T.finite_test w).integrable).mono
      (((T.finite_test w).1.continuous.mul (finitePhase_continuous _ _)).aestronglyMeasurable)
      (by filter_upwards [] with x; simp [f, finitePhase])
  have h := integral_tensor A f hA hf (modulated_standard T y)
  have heq : (fun x => T.eval x * Adele.psi (-(∑ i, y i * x i))) =
      fun x => restrictedTensor A f (toLocal I K x) := by
    funext x
    rw [eval_phase, RestrictedTest.eval, restrictedTensor, restrictedTensor]
    have hT : Function.HasFiniteMulSupport
        (fun w : FinPlace K => T.fin w (fun i => x i (Place.fin w))) := by
      have hx : ∀ᶠ w : FinPlace K in cofinite, (fun i => x i (Place.fin w)) ∈
          integerVec I K (Place.fin w) := Place.eventually_iff_fin.mp (toLocal I K x).2
      show ∀ᶠ w : FinPlace K in cofinite, T.fin w (fun i => x i (Place.fin w)) = 1
      filter_upwards [T.standard,hx] with w hw hx
      rw [hw]
      exact indicator_of_mem hx _
    have hP : Function.HasFiniteMulSupport
        (fun w : FinPlace K => finitePhase w (fun i => y i (Place.fin w)) (fun i => x i (Place.fin w))) := by
      have he (w : FinPlace K) : finitePhase w (fun i => y i (Place.fin w)) (fun i => x i (Place.fin w)) =
          (Place.fin w).psi ((-(∑ i, y i * x i)) (Place.fin w)) := by
        exact congrArg (Place.fin w).psi (adele_eval_neg_dot (Place.fin w) y x).symm
      simp_rw [he]
      exact Place.eventually_iff_fin.mp (Adele.finite_psi _)
    simp only [f, A, toLocal_apply]
    rw [finprod_mul_distrib hT hP]
    ring
  unfold vecFourier
  rw [heq]
  exact h.2

def RestrictedTest.hat (T : RestrictedTest I K) : RestrictedTest I K where
  arch := (archVectorFourier_inversion I K T.arch).1.choose
  fin w := localVecFourier (Place.fin w) (T.fin w)
  finite_test w := (finiteVec_inversion w (T.finite_test w)).1
  standard := by
    filter_upwards [T.standard, eventually_fourier_basicVec (I := I) (K := K)] with w hw h
    rw [hw, h]

theorem RestrictedTest.hat_arch (T : RestrictedTest I K) :
    (T.hat.arch : ArchVector I K → ℂ) = archVectorFourier I K T.arch :=
  (archVectorFourier_inversion I K T.arch).1.choose_spec

theorem RestrictedTest.hat_eval (T : RestrictedTest I K) :
    T.hat.eval = vecFourier I K T.eval := by
  funext y
  rw [T.fourier_eval, RestrictedTest.eval, restrictedTensor, T.hat_arch]
  rfl

theorem RestrictedTest.hat_hat_eval (T : RestrictedTest I K) (y : I → Adele K) :
    T.hat.hat.eval y = T.eval (-y) := by
  unfold RestrictedTest.eval restrictedTensor
  rw [T.hat.hat_arch, T.hat_arch, (archVectorFourier_inversion I K T.arch).2]
  congr 1
  apply finprod_congr
  intro w
  exact (finiteVec_inversion w (T.finite_test w)).2 _

/-- Finite linear span of the restricted tensors, with all the archimedean places
already grouped into one Schwartz factor. -/
def SchwartzBruhat (I K : Type*) [Fintype I] [Field K] [NumberField K] :
    Submodule ℂ ((I → Adele K) → ℂ) :=
  Submodule.span ℂ (Set.range (RestrictedTest.eval (I := I) (K := K)))


end

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson

end
