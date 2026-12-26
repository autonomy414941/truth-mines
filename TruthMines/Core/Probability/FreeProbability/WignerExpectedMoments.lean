/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.WignerLeadingPairings
public import TruthMines.Core.Probability.FreeProbability.ScalarCentralLimit

/-! # Expected trace moments of the bounded Wigner ensemble

The leading walks have precisely the same expectation under the
centered variance-one entry law and under the Gaussian Wick formula.
All other contributing walks have a smaller vertex count. The actual
empirical moments therefore have the classical semicircular limits.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Finset Equiv Matrix MeasureTheory ProbabilityTheory Complex Filter Topology
open scoped BigOperators Topology
open TruthMines.Core.Probability.GaussianWick
open TruthMines.Core.Probability.FreeProbability
open TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.TraceContraction
open TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
namespace TruthMines.Core.Probability.Wigner

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def wignerScale (N : ℕ) : ℂ := ((Real.sqrt N)⁻¹:ℝ)

theorem wignerScale_sq (N : ℕ) : wignerScale N^2=(N:ℂ)⁻¹ := by
  unfold wignerScale
  rw [← Complex.ofReal_pow,inv_pow,Real.sq_sqrt (by positivity),Complex.ofReal_inv]
  push_cast
  rfl

def traceMoment (X : ℕ→Ω→ℂ) (N k : ℕ) (ω : Ω) : ℂ :=
  (N:ℂ)⁻¹*( (wignerMatrix X (fun _ _=>0) N ω)^k).trace

def traceMomentScale (N k : ℕ) : ℂ := (N:ℂ)⁻¹*wignerScale N^k

theorem traceMoment_eq_sum (X : ℕ→Ω→ℂ) (N k : ℕ) (ω : Ω) :
    traceMoment X N (k+1) ω =
      traceMomentScale N (k+1) *
        ∑ x : Fin (k+1)→Fin N,walkProduct X (finRotate (k+1)) x ω := by
  simp only [traceMoment,wignerMatrix,Complex.ofReal_zero,Matrix.diagonal_zero,add_zero]
  rw [smul_pow,Matrix.trace_smul]
  change (N:ℂ)⁻¹*(wignerScale N^(k+1) * ((zeroDiagMatrix X N ω)^(k+1)).trace)=_
  rw [← mul_assoc,traceMomentScale]
  congr 1
  rw [← show (List.ofFn (fun _ : Fin (k+1)=>zeroDiagMatrix X N ω)).prod =
    (zeroDiagMatrix X N ω)^(k+1) by rw [List.ofFn_const,List.prod_replicate],
    ← permTrace_finRotate k]
  rfl

theorem finRotate_sameCycle_all (k : ℕ) (i j : Fin (k+1)) :
    (finRotate (k+1)).SameCycle i j := by
  cases k with
  | zero =>
    have h : i=j := Subsingleton.elim _ _
    rw [h]
  | succ k => exact isCycle_finRotate.sameCycle (by simp) (by simp)

theorem leading_error_zero_of_many_vertices (X : ℕ→Ω→ℂ)
    (hI : iIndepFun X μ) (hM : ∀ j,Measurable (X j))
    (hZ : ∀ j,∫ ω,X j ω ∂μ=0) (hV : ∀ j,∫ ω,‖X j ω‖^2 ∂μ=1)
    {N k : ℕ} (x : Fin (k+1)→Fin N)
    (hlarge : (k+2)/2 < Nat.card (WalkVertex x)) :
    (∫ ω,walkProduct X (finRotate (k+1)) x ω ∂μ)=
      wickMultiplicity (finRotate (k+1)) x := by
  classical
  let γ := finRotate (k+1)
  have hc := walkGraph_connected_of_cycle γ x (inferInstance : Nonempty (Fin (k+1)))
    (finRotate_sameCycle_all k)
  have hv := walkVertex_card_le γ x hc
  by_cases h2 : ∀ e∈walkEdges γ x,2≤edgeMultiplicity γ x e
  · have hm := twice_edges_le γ x h2
    simp only [Fintype.card_fin] at hm
    have hmax : Nat.card (WalkVertex x)=(walkEdges γ x).card+1 := by omega
    have hm' : 2*(walkEdges γ x).card=Fintype.card (Fin (k+1)) := by
      rw [Fintype.card_fin]
      omega
    have htree := walkGraph_tree_of_max γ x hc hmax
    have htwo := multiplicity_eq_two_of_max γ x h2 hm'
    rw [integral_walkProduct_eq_one_of_tree X hI hM hV γ x htree.1 htree.2 htwo,
      wickMultiplicity_eq_one γ x (existsUnique_reversePairing_of_tree γ x htree.1 htree.2 htwo)]
  · push Not at h2
    obtain ⟨e,he,hlt⟩ := h2
    have hs : edgeMultiplicity γ x e=1 := by
      have hp := edgeMultiplicity_pos γ x e he
      omega
    rw [integral_walkProduct_zero_of_single X hI hM hZ γ x e he hs,
      wickMultiplicity_eq_zero γ x]
    rintro ⟨P,hP⟩
    have h := reversePairing_two_le γ x P hP e he
    omega

theorem expected_gue_eq_wickMultiplicity (N k : ℕ) [NeZero N] :
    (∫ z,gueWordTrace N (fun _ : Fin (k+1)=>()) z ∂iidComplexGaussian (GUECoordinates Unit N)) =
      traceMomentScale N (k+1) * ∑ x : Fin (k+1)→Fin N,wickMultiplicity (finRotate (k+1)) x := by
  classical
  simp_rw [gueWordTrace_nonempty (Nat.zero_lt_succ k),← tracePolynomial_realize]
  rw [integral_const_mul]
  change (N:ℂ)⁻¹ * expectation (tracePolynomial N (finRotate (k+1)) (fun _=>()))=_
  unfold tracePolynomial traceMomentScale
  rw [map_sum,mul_assoc]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [gaussian_wick]
  unfold wickMultiplicity
  rw [mul_sum]
  apply sum_congr rfl
  intro P _
  rw [pairingWeight_trace]
  have hr : colorRespect P (fun _=>()) ∧ x∘(finRotate (k+1)*pairingPerm P)=x ↔
      reversePairing (finRotate (k+1)) x P := by
    constructor
    · intro h i
      exact congrFun h.2 i
    · intro h
      exact ⟨fun _=>rfl,funext h⟩
  rw [hr]
  have hpow : ((N:ℂ)⁻¹)^P.val.parts.card=wignerScale N^(k+1) := by
    rw [← wignerScale_sq,← pow_mul,pair_count,Fintype.card_fin]
  split_ifs <;> simp [hpow]

theorem integrable_walkProduct (X : ℕ→Ω→ℂ) (hM : ∀ j,Measurable (X j))
    (C : ℝ) (hC : 0≤C) (hB : ∀ j ω,‖X j ω‖≤C)
    {α : Type*} [Fintype α] {N : ℕ} (γ : Perm α) (x : α→Fin N) :
    Integrable (walkProduct X γ x) μ :=
  Integrable.of_bound (measurable_walkProduct X hM γ x).aestronglyMeasurable
    (C^(Fintype.card α)) (Eventually.of_forall (walkProduct_norm_le X C hC hB γ x))

theorem expected_traceMoment_eq (X : ℕ→Ω→ℂ) (hM : ∀ j,Measurable (X j))
    (C : ℝ) (hC : 0≤C) (hB : ∀ j ω,‖X j ω‖≤C) (N k : ℕ) :
    (∫ ω,traceMoment X N (k+1) ω ∂μ)=
      traceMomentScale N (k+1) * ∑ x : Fin (k+1)→Fin N,
        ∫ ω,walkProduct X (finRotate (k+1)) x ω ∂μ := by
  simp_rw [traceMoment_eq_sum]
  rw [integral_const_mul,integral_finset_sum]
  exact fun x _=>integrable_walkProduct X hM C hC hB _ _

theorem traceMomentScale_norm (N k : ℕ) :
    ‖traceMomentScale N k‖=(N:ℝ)⁻¹*(Real.sqrt N)⁻¹^k := by
  rw [traceMomentScale,wignerScale,norm_mul,norm_inv,norm_pow,Complex.norm_natCast,
    Complex.norm_real,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]

theorem expected_traceMoment_error (X : ℕ→Ω→ℂ)
    (hI : iIndepFun X μ) (hM : ∀ j,Measurable (X j))
    (hZ : ∀ j,∫ ω,X j ω ∂μ=0) (hV : ∀ j,∫ ω,‖X j ω‖^2 ∂μ=1)
    (C : ℝ) (hC : 0≤C) (hB : ∀ j ω,‖X j ω‖≤C) (N k : ℕ) [NeZero N] :
    ‖(∫ ω,traceMoment X N (k+1) ω ∂μ) -
      (∫ z,gueWordTrace N (fun _ : Fin (k+1)=>()) z ∂iidComplexGaussian (GUECoordinates Unit N))‖
      ≤ ((C^(k+1)+(Fintype.card (FullPairing (Fin (k+1))):ℝ)) *
        (((k+2)/2:ℕ):ℝ)^(k+1)) * (Real.sqrt N)⁻¹ := by
  classical
  let v := (k+2)/2
  let γ := finRotate (k+1)
  let E (x : Fin (k+1)→Fin N) :=
    (∫ ω,walkProduct X γ x ω ∂μ)-wickMultiplicity γ x
  let K := C^(k+1)+(Fintype.card (FullPairing (Fin (k+1))):ℝ)
  let S := (univ : Finset (Fin (k+1)→Fin N)).filter (fun x=>Nat.card (WalkVertex x)≤v)
  have he (x : Fin (k+1)→Fin N) : ‖E x‖≤K := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ (wickMultiplicity_norm_le γ x))
    simpa only [Fintype.card_fin,measureReal_univ,mul_one] using
      (norm_integral_le_of_norm_le_const (μ:=μ) (Eventually.of_forall (walkProduct_norm_le X C hC hB γ x)))
  have hzero (x : Fin (k+1)→Fin N) (_ : x∈univ) (hx : x∉S) : E x=0 := by
    have hx' : v<Nat.card (WalkVertex x) := by
      simpa only [S,mem_filter,mem_univ,true_and,not_le] using hx
    exact sub_eq_zero.mpr (leading_error_zero_of_many_vertices X hI hM hZ hV x hx')
  have hS : S.card≤v^(k+1)*N^v := by
    have hEq : Nat.card {x : Fin (k+1)→Fin N // Nat.card (WalkVertex x)≤v}=S.card := by
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      rfl
    rw [← hEq]
    simpa using small_image_card_le (α:=Fin (k+1)) N v (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [expected_traceMoment_eq X hM C hC hB,expected_gue_eq_wickMultiplicity,← mul_sub,← sum_sub_distrib]
  change ‖traceMomentScale N (k+1)*(∑ x,E x)‖≤_
  rw [norm_mul,traceMomentScale_norm]
  have hsum : ‖∑ x,E x‖≤K*((v:ℝ)^(k+1)*(N:ℝ)^v) := by
    rw [← sum_subset (filter_subset _ _) hzero]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ S,K := sum_le_sum (fun x _=>he x)
      _ = (S.card:ℝ)*K := by simp [sum_const,nsmul_eq_mul]
      _ ≤ K*((v:ℝ)^(k+1)*(N:ℝ)^v) := by
        rw [mul_comm K]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
  have hs : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hs₁ : 1≤Real.sqrt (N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
  have hp : (N:ℝ)^v≤(Real.sqrt (N:ℝ))^(k+2) := by
    rw [← Real.sq_sqrt (by positivity : 0≤(N:ℝ)),← pow_mul]
    exact pow_le_pow_right₀ hs₁ (by dsimp [v]; omega)
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  calc
    _ ≤ ((N:ℝ)⁻¹*(Real.sqrt N)⁻¹^(k+1))*(K*((v:ℝ)^(k+1)*(N:ℝ)^v)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ ((N:ℝ)⁻¹*(Real.sqrt N)⁻¹^(k+1))*(K*((v:ℝ)^(k+1)*(Real.sqrt (N:ℝ))^(k+2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)) (by positivity)
    _ = _ := by
      change _ = K*(v:ℝ)^(k+1)*(Real.sqrt N)⁻¹
      rw [← Real.sq_sqrt (by positivity : 0≤(N:ℝ))]
      have he : Real.sqrt (N:ℝ) ^ (k+2) = Real.sqrt N ^ (k+1) * Real.sqrt N := by
        rw [show k+2=k+1+1 by omega,pow_succ]
      rw [he,inv_pow,inv_pow]
      field_simp

theorem expected_traceMoment_tendsto (X : ℕ→Ω→ℂ)
    (hI : iIndepFun X μ) (hM : ∀ j,Measurable (X j))
    (hZ : ∀ j,∫ ω,X j ω ∂μ=0) (hV : ∀ j,∫ ω,‖X j ω‖^2 ∂μ=1)
    (C : ℝ) (hC : 0≤C) (hB : ∀ j ω,‖X j ω‖≤C) (k : ℕ) :
    Tendsto (fun N : ℕ => ∫ ω,traceMoment X (N+1) k ω ∂μ)
      atTop (𝓝 (Complex.ofReal (∫ t : ℝ,t^k ∂semicircleLaw 1))) := by
  have hG := gueWordTrace_expected_limit (fun _ : Fin k=>())
  have hG' : semicircularMoment deltaCovariance univ (fun _ : Fin k=>()) =
      Complex.ofReal (∫ t : ℝ,t^k ∂semicircleLaw 1) := by
    have hc : (deltaCovariance : Unit→Unit→ℂ)=fun _ _=>1 := by
      funext u v
      simp [deltaCovariance]
    rw [hc]
    rcases Nat.even_or_odd k with ⟨m,hm⟩|⟨m,hm⟩
    · have hk : k=2*m := by omega
      rw [semicircularMoment_const_even _ m (by simp [hk]),hk,semicircleLaw_even_moment]
      simp
    · have hk : k=2*m+1 := by omega
      rw [semicircularMoment_const_odd _ (by simpa using (show Odd k from ⟨m,hm⟩)),
        hk,semicircleLaw_odd_moment,Complex.ofReal_zero]
  rw [hG'] at hG
  cases k with
  | zero =>
    have h (N : ℕ) : traceMoment X (N+1) 0=fun _=>1 := by
      funext ω
      have hn : ((N+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero N
      simp [traceMoment,Matrix.trace_one,hn]
    simp_rw [h,integral_const,measureReal_univ,one_smul,pow_zero,Complex.ofReal_one]
    exact tendsto_const_nhds
  | succ k =>
    have hdiff : Tendsto (fun N : ℕ =>
        (∫ ω,traceMoment X (N+1) (k+1) ω ∂μ) -
        ∫ z,gueWordTrace (N+1) (fun _ : Fin (k+1)=>()) z ∂iidComplexGaussian (GUECoordinates Unit (N+1)))
        atTop (𝓝 0) := by
      apply squeeze_zero_norm' (g:=fun N : ℕ =>
        ((C^(k+1)+(Fintype.card (FullPairing (Fin (k+1))):ℝ))*(((k+2)/2:ℕ):ℝ)^(k+1))*
          (Real.sqrt ((N+1:ℕ):ℝ))⁻¹)
      · exact Eventually.of_forall (fun N=>expected_traceMoment_error X hI hM hZ hV C hC hB (N+1) k)
      · have hS : Tendsto (fun N : ℕ=>Real.sqrt ((N+1:ℕ):ℝ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hS)
    simpa only [sub_add_cancel] using hdiff.add hG

end TruthMines.Core.Probability.Wigner
end
