/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WignerCovarianceGraphs
public import TruthMines.Core.Probability.FreeProbability.WignerSpectralStability
public import TruthMines.Core.Probability.FreeProbability.CompactMomentConvergence
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.HaarConjugationConvergence

/-! # Almost sure empirical convergence for centered bounded Wigner entries

The connected two-trace estimate is summable in the matrix dimension.
Applying the existing Borel--Cantelli mean-square theorem gives almost
sure simultaneous convergence of all genuine spectral moments;
compactness of the semicircular limit then gives weak convergence.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Filter Topology Complex
open scoped BigOperators Topology
open TruthMines.Core.Probability.GaussianWick.Wishart
open TruthMines.Core.Probability.FreeProbability
open TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
namespace TruthMines.Core.Probability.Wigner

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem walkCovariance_norm_le (X : ℕ→Ω→ℂ) (C : ℝ) (hC : 0≤C)
    (hB : ∀ j ω,‖X j ω‖≤C) {α : Type*} [Fintype α] {N : ℕ}
    (γ : Perm α) (x y : α→Fin N) :
    ‖walkCovariance (μ:=μ) X γ x y‖≤2*C^(2*Fintype.card α) := by
  have hnorm (z : α→Fin N) : ‖∫ ω,walkProduct X γ z ω ∂μ‖≤C^(Fintype.card α) := by
    simpa only [measureReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ:=μ)
        (Eventually.of_forall (walkProduct_norm_le X C hC hB γ z)))
  have hprod : ‖∫ ω,walkProduct X γ x ω*walkProduct X γ y ω ∂μ‖≤
      C^(Fintype.card α)*C^(Fintype.card α) := by
    simpa only [measureReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ:=μ) (Eventually.of_forall (fun ω=>by
        rw [norm_mul]
        exact mul_le_mul (walkProduct_norm_le X C hC hB γ x ω)
          (walkProduct_norm_le X C hC hB γ y ω) (norm_nonneg _) (by positivity))))
  rw [walkCovariance]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,show 2*Fintype.card α=Fintype.card α+Fintype.card α by omega,pow_add,two_mul]
  exact add_le_add hprod (mul_le_mul (hnorm x) (hnorm y) (norm_nonneg _) (by positivity))

theorem sum_walkCovariance_norm_le (X : ℕ→Ω→ℂ) (hI : iIndepFun X μ)
    (hM : ∀ j,Measurable (X j)) (hZ : ∀ j,∫ ω,X j ω ∂μ=0)
    (C : ℝ) (hC : 0≤C) (hB : ∀ j ω,‖X j ω‖≤C)
    (N k : ℕ) [NeZero N] :
    ‖∑ x : Fin (k+1)→Fin N,∑ y : Fin (k+1)→Fin N,
        walkCovariance (μ:=μ) X (finRotate (k+1)) x y‖ ≤
      2*C^(2*(k+1)) * ((k+1:ℝ)^(2*(k+1))*(N:ℝ)^(k+1)) := by
  classical
  let γ := finRotate (k+1)
  let v := k+1
  let S := (univ : Finset (Fin v⊕Fin v→Fin N)).filter (fun z=>Nat.card (WalkVertex z)≤v)
  let F (z : Fin v⊕Fin v→Fin N) := walkCovariance (μ:=μ) X γ (z∘Sum.inl) (z∘Sum.inr)
  have he : (∑ x : Fin v→Fin N,∑ y : Fin v→Fin N,walkCovariance (μ:=μ) X γ x y) =
      ∑ z,F z := by
    rw [← Fintype.sum_prod_type]
    exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin v) (Fin v) (Fin N))
      F (fun p=>walkCovariance (μ:=μ) X γ p.1 p.2) (fun _=>rfl)).symm
  have hzero (z : Fin v⊕Fin v→Fin N) (_ : z∈univ) (hz : z∉S) : F z=0 := by
    have hv : v<Nat.card (WalkVertex z) := by
      simpa only [S,mem_filter,mem_univ,true_and,not_le] using hz
    exact walkCovariance_zero_of_many_vertices X hI hM hZ γ z
      (finRotate_sameCycle_all k) (by simpa [v] using hv)
  have hS : S.card≤v^(2*v)*N^v := by
    have hEq : Nat.card {z : Fin v⊕Fin v→Fin N // Nat.card (WalkVertex z)≤v}=S.card := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      rfl
    rw [← hEq]
    simpa [two_mul] using small_image_card_le (α:=Fin v⊕Fin v) N v
      (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [he,← sum_subset (filter_subset _ _) hzero]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _∈S,2*C^(2*(k+1)) := sum_le_sum (fun z _=>by
      simpa [F,v] using walkCovariance_norm_le (μ:=μ) X C hC hB γ (z∘Sum.inl) (z∘Sum.inr))
    _ = (S.card:ℝ)*(2*C^(2*(k+1))) := by simp [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm (2*C^(2*(k+1)))]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)

private theorem traceMoment_conj_eq (X : ℕ→Ω→ℂ) (N k : ℕ) [NeZero N] (ω : Ω) :
    conj (traceMoment X N k ω)=traceMoment X N k ω := by
  have h := empiricalEigenvalues_moment N k (wignerMatrix X (fun _ _=>0) N ω)
    (wignerMatrix_hermitian X (fun _ _=>0) N ω)
  rw [← show traceMoment X N k ω=_ from rfl] at h
  rw [← h,Complex.conj_ofReal]

private theorem traceMoment_measurable (X : ℕ→Ω→ℂ) (hM : ∀ j,Measurable (X j))
    (N k : ℕ) : Measurable (traceMoment X N k) := by
  cases k with
  | zero =>
    have h : traceMoment X N 0 = fun _ => (N:ℂ)⁻¹*N := by funext ω; simp [traceMoment,Matrix.trace_one]
    rw [h]
    exact measurable_const
  | succ k =>
    simp_rw [traceMoment_eq_sum]
    exact measurable_const.mul (Finset.measurable_fun_sum _ (fun x _=>measurable_walkProduct X hM _ _))

private theorem variance_traceMoment_identity (X : ℕ→Ω→ℂ) (hM : ∀ j,Measurable (X j))
    (C : ℝ) (hC : 0≤C) (hB : ∀ j ω,‖X j ω‖≤C) (N k : ℕ) [NeZero N] :
    let m := ∫ ω,traceMoment X N (k+1) ω ∂μ
    Integrable (fun ω=>‖traceMoment X N (k+1) ω-m‖^2) μ ∧
    Complex.ofReal (∫ ω,‖traceMoment X N (k+1) ω-m‖^2 ∂μ) =
      traceMomentScale N (k+1)^2 * ∑ x : Fin (k+1)→Fin N,∑ y : Fin (k+1)→Fin N,
        walkCovariance (μ:=μ) X (finRotate (k+1)) x y := by
  classical
  dsimp
  let γ := finRotate (k+1)
  let T (ω : Ω) := ∑ x : Fin (k+1)→Fin N,walkProduct X γ x ω
  let m₀ := ∑ x : Fin (k+1)→Fin N,∫ ω,walkProduct X γ x ω ∂μ
  let c := traceMomentScale N (k+1)
  let B := (N:ℝ)^(k+1)*C^(k+1)
  have hTω (ω : Ω) : ‖T ω‖≤B := by
    refine (norm_sum_le _ _).trans ?_
    have hh := sum_le_sum (fun x (_ : x∈univ)=>walkProduct_norm_le X C hC hB γ x ω)
    simpa [B,Fintype.card_fun,nsmul_eq_mul] using hh
  have hTmeas : Measurable T := Finset.measurable_fun_sum _ (fun x _=>measurable_walkProduct X hM γ x)
  have hiT : Integrable T μ := Integrable.of_bound hTmeas.aestronglyMeasurable B
    (Eventually.of_forall hTω)
  have hm₀ : (∫ ω,T ω ∂μ)=m₀ := integral_finset_sum _ (fun x _=>integrable_walkProduct X hM C hC hB γ x)
  have hTc : ∀ ω,traceMoment X N (k+1) ω=c*T ω := traceMoment_eq_sum X N k
  have hm : (∫ ω,traceMoment X N (k+1) ω ∂μ)=c*m₀ := by
    simp_rw [hTc,integral_const_mul,hm₀]
  have hreal (ω : Ω) : conj (traceMoment X N (k+1) ω - ∫ ω,traceMoment X N (k+1) ω ∂μ)=
      traceMoment X N (k+1) ω - ∫ ω,traceMoment X N (k+1) ω ∂μ := by
    rw [map_sub,← integral_conj]
    simp_rw [traceMoment_conj_eq X N (k+1)]
  have hsquare (ω : Ω) : Complex.ofReal (‖traceMoment X N (k+1) ω-
      ∫ ω,traceMoment X N (k+1) ω ∂μ‖^2) =
      (traceMoment X N (k+1) ω-∫ ω,traceMoment X N (k+1) ω ∂μ)^2 := by
    rw [pow_two,← hreal ω,Complex.mul_conj,Complex.sq_norm]
  constructor
  · apply Integrable.of_bound (((traceMoment_measurable X hM N (k+1)).sub
      measurable_const).norm.pow_const 2).aestronglyMeasurable (‖c‖*(B+‖m₀‖))^2
    refine Eventually.of_forall (fun ω=>?_ )
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),hTc,hm,← mul_sub,norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add_right (hTω ω) _)) (norm_nonneg _)) 2
  · rw [← integral_complex_ofReal]
    simp_rw [hsquare,hTc,hm,← mul_sub,mul_pow,integral_const_mul]
    congr 1
    have hI₂ : Integrable (fun ω=>T ω^2) μ :=
      Integrable.of_bound (hTmeas.pow_const 2).aestronglyMeasurable (B^2)
        (Eventually.of_forall (fun ω=>by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hTω ω) 2))
    have hE : (∫ ω,(T ω-m₀)^2 ∂μ)=(∫ ω,T ω^2 ∂μ)-m₀^2 := by
      simp_rw [sub_sq]
      rw [integral_add ((hI₂.sub (hiT.const_mul (2*m₀)))) (integrable_const _),
        integral_sub hI₂ (hiT.const_mul _), integral_const_mul, hm₀, integral_const,
        measureReal_univ,one_smul]
      ring
    rw [hE]
    have hTI (x y : Fin (k+1)→Fin N) :
        Integrable (fun ω=>walkProduct X γ x ω*walkProduct X γ y ω) μ :=
      Integrable.of_bound ((measurable_walkProduct X hM γ x).mul
        (measurable_walkProduct X hM γ y)).aestronglyMeasurable (C^(k+1)*C^(k+1))
        (Eventually.of_forall (fun ω=>by
          rw [norm_mul]
          exact mul_le_mul (by simpa using walkProduct_norm_le X C hC hB γ x ω)
            (by simpa using walkProduct_norm_le X C hC hB γ y ω) (norm_nonneg _) (by positivity)))
    have hT2 : (∫ ω,T ω^2 ∂μ)=∑ x : Fin (k+1)→Fin N,∑ y : Fin (k+1)→Fin N,
        ∫ ω,walkProduct X γ x ω*walkProduct X γ y ω ∂μ := by
      unfold T
      simp_rw [pow_two,sum_mul,mul_sum]
      rw [integral_finset_sum _ (fun x _=>integrable_finset_sum _ (fun y _=>hTI x y))]
      exact sum_congr rfl (fun x _=>integral_finset_sum _ (fun y _=>hTI x y))
    rw [hT2]
    unfold m₀
    simp_rw [pow_two,sum_mul,mul_sum,← sum_sub_distrib,walkCovariance]

theorem variance_traceMoment_bound (X : ℕ→Ω→ℂ) (hI : iIndepFun X μ)
    (hM : ∀ j,Measurable (X j)) (hZ : ∀ j,∫ ω,X j ω ∂μ=0)
    (C : ℝ) (hC : 0≤C) (hB : ∀ j ω,‖X j ω‖≤C) (N k : ℕ) [NeZero N] :
    let m := ∫ ω,traceMoment X N (k+1) ω ∂μ
    Integrable (fun ω=>‖traceMoment X N (k+1) ω-m‖^2) μ ∧
    (∫ ω,‖traceMoment X N (k+1) ω-m‖^2 ∂μ) ≤
      (2*C^(2*(k+1))*(k+1:ℝ)^(2*(k+1)))/(N:ℝ)^2 := by
  dsimp
  obtain ⟨hi,he⟩ := variance_traceMoment_identity (μ:=μ) X hM C hC hB N k
  refine ⟨hi,?_⟩
  have hnon : 0≤∫ ω,‖traceMoment X N (k+1) ω - ∫ ω,traceMoment X N (k+1) ω ∂μ‖^2 ∂μ :=
    integral_nonneg (fun _=>sq_nonneg _)
  have he' := congrArg norm he
  rw [Complex.norm_real,abs_of_nonneg hnon,norm_mul,norm_pow,traceMomentScale_norm] at he'
  rw [he']
  refine (mul_le_mul_of_nonneg_left
    (sum_walkCovariance_norm_le X hI hM hZ C hC hB N k) (by positivity)).trans_eq ?_
  have hn : (N:ℝ)≠0 := by exact_mod_cast NeZero.ne N
  have hs : (Real.sqrt (N:ℝ))^2=N := Real.sq_sqrt (by positivity)
  rw [mul_pow,← pow_mul,← inv_pow,show (k+1)*2=2*(k+1) by omega,pow_mul,hs]
  field_simp

/-- The canonical semicircle measure viewed as a probability measure. -/
def semicircleProbability (σ : ℝ) : ProbabilityMeasure ℝ := ⟨semicircleLaw σ,inferInstance⟩

/-- Almost sure weak convergence for bounded centered independent
variance-one entries, with no covariance restriction on their real
and imaginary parts. -/
theorem wigner_bounded_almostSure (X : ℕ→Ω→ℂ) (hI : iIndepFun X μ)
    (hM : ∀ j,Measurable (X j)) (hZ : ∀ j,∫ ω,X j ω ∂μ=0)
    (hV : ∀ j,∫ ω,‖X j ω‖^2 ∂μ=1)
    (C : ℝ) (hC : 0≤C) (hB : ∀ j ω,‖X j ω‖≤C) :
    ∀ᵐ ω ∂μ,Tendsto (fun N : ℕ=>empiricalEigenvalues (N+1) (wignerMatrix X (fun _ _=>0) (N+1) ω)
      (wignerMatrix_hermitian X (fun _ _=>0) (N+1) ω)) atTop (𝓝 (semicircleProbability 1)) := by
  have hMom : ∀ᵐ ω ∂μ,∀ k : ℕ,
      Tendsto (fun N : ℕ=>traceMoment X (N+1) k ω) atTop
        (𝓝 (Complex.ofReal (∫ t : ℝ,t^k ∂semicircleLaw 1))) := by
    apply ae_all_iff.2
    intro k
    cases k with
    | zero =>
      apply Eventually.of_forall
      intro ω
      have he (N : ℕ) : traceMoment X (N+1) 0 ω=1 := by
        have hn : ((N+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero N
        simp [traceMoment,Matrix.trace_one,hn]
      simp_rw [he,pow_zero,integral_const,measureReal_univ,one_smul,Complex.ofReal_one]
      exact tendsto_const_nhds
    | succ k =>
      let f (N : ℕ) (ω : Ω) := traceMoment X (N+1) (k+1) ω -
        ∫ ω,traceMoment X (N+1) (k+1) ω ∂μ
      let K := 2*C^(2*(k+1))*(k+1:ℝ)^(2*(k+1))
      have hi (N : ℕ) : Integrable (fun ω=>‖f N ω‖^2) μ :=
        (variance_traceMoment_bound X hI hM hZ C hC hB (N+1) k).1
      have hb : ∀ᶠ N : ℕ in atTop,(∫ ω,‖f N ω‖^2 ∂μ)≤K/((N:ℝ)+1)^2 :=
        Eventually.of_forall (fun N=>by
          simpa [K,f,Nat.cast_add] using (variance_traceMoment_bound X hI hM hZ C hC hB (N+1) k).2)
      filter_upwards [ae_tendsto_zero_of_sq_bound μ f hi K (by positivity) hb] with ω hω
      simpa [f] using hω.add (expected_traceMoment_tendsto X hI hM hZ hV C hC hB (k+1))
  filter_upwards [hMom] with ω hω
  let A (N : ℕ) := empiricalEigenvalues (N+1) (wignerMatrix X (fun _ _=>0) (N+1) ω)
      (wignerMatrix_hermitian X (fun _ _=>0) (N+1) ω)
  apply weak_of_compact_moments A (semicircleProbability 1) 2 (by norm_num)
  · filter_upwards [semicircleLaw_supported 1] with x hx
    exact abs_le.mp (by simpa using hx)
  · exact fun N k=>empiricalEigenvalues_integrable _ _ _ _
  · intro k
    apply Integrable.of_bound (by fun_prop) (2^k)
    filter_upwards [semicircleLaw_supported 1] with x hx
    rw [norm_pow,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hx) k
  · intro k
    have h := Complex.continuous_re.continuousAt.tendsto.comp (hω k)
    simp_rw [← empiricalEigenvalues_moment,Complex.ofReal_re] at h
    exact h

end TruthMines.Core.Probability.Wigner
end
