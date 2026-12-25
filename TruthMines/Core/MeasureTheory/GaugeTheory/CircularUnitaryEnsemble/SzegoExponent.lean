/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble.TraceNorm
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Strong Szegő exponential estimate for finite Fourier logarithms

The exact stable moments and all-rank trace-polynomial contraction control
the true Haar exponential integrals. Weighted homogeneous components are
orthogonal, so stable finite truncations give the matching lower bound.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix Topology
open Matrix Finset MeasureTheory Filter NormedSpace
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

variable {N k : ℕ}

def exponentBox (k m : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ : Fin k => Finset.range m

theorem mem_exponentBox (m : ℕ) (a : Fin k → ℕ) :
    a∈exponentBox k m ↔ ∀ j, a j<m := by
  simp [exponentBox,Fintype.mem_piFinset]

def exponentialCoefficient (c : Fin k → ℂ) (a : Fin k → ℕ) : ℂ :=
  ∏ j, c j^a j / ((a j).factorial:ℂ)

def analyticTraceExp (c : Fin k → ℂ) (U : UN N) : ℂ :=
  Complex.exp (∑ j, c j*tracePower U j)

def traceEnergy (c : Fin k → ℂ) : ℝ :=
  ∑ j, ((j.val+1:ℕ):ℝ)*‖c j‖^2

def boxEnergy (c : Fin k → ℂ) (m : ℕ) : ℝ :=
  ∑ a∈exponentBox k m, ‖exponentialCoefficient c a‖^2*holomorphicWeight a

private theorem traceBox_eq_prod (c : Fin k → ℂ) (m : ℕ) (U : UN N) :
    traceCombination (exponentBox k m) (exponentialCoefficient c) U =
      ∏ j, ∑ i ∈ Finset.range m, (c j*tracePower U j)^i/(i.factorial:ℂ) := by
  unfold traceCombination exponentialCoefficient holomorphicMonomial exponentBox
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum (fun _ : Fin k => Finset.range m)
    (fun j i => c j^i/(i.factorial:ℂ)*tracePower U j^i)]
  apply Finset.prod_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow]
  ring

private theorem coefficient_energy (c : Fin k → ℂ) (a : Fin k → ℕ) :
    ‖exponentialCoefficient c a‖^2*holomorphicWeight a =
      ∏ j, (((j.val+1:ℕ):ℝ)*‖c j‖^2)^a j / ((a j).factorial:ℝ) := by
  unfold exponentialCoefficient holomorphicWeight
  rw [norm_prod,← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  rw [norm_div,norm_pow,Complex.norm_natCast,mul_pow]
  field_simp
  ring

theorem boxEnergy_eq_prod (c : Fin k → ℂ) (m : ℕ) :
    boxEnergy c m =
      ∏ j, ∑ i ∈ Finset.range m, (((j.val+1:ℕ):ℝ)*‖c j‖^2)^i/(i.factorial:ℝ) := by
  unfold boxEnergy exponentBox
  simp_rw [coefficient_energy]
  exact Finset.sum_prod_piFinset (Finset.range m) (fun (j : Fin k) i => (((j.val+1:ℕ):ℝ)*‖c j‖^2)^i/(i.factorial:ℝ))

private theorem real_exp_sum_le (x : ℝ) (hx : 0≤x) (m : ℕ) :
    (∑ i ∈ Finset.range m, x^i/(i.factorial:ℝ)) ≤ Real.exp x := by
  rw [Real.exp_eq_exp_ℝ]
  have h := expSeries_div_hasSum_exp x
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum _ (fun i hi => by positivity)

theorem boxEnergy_le (c : Fin k → ℂ) (m : ℕ) :
    boxEnergy c m ≤ Real.exp (traceEnergy c) := by
  rw [boxEnergy_eq_prod,traceEnergy,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun j hj => Finset.sum_nonneg fun i hi => by positivity)
  intro j hj
  exact real_exp_sum_le _ (by positivity) _

theorem tendsto_boxEnergy (c : Fin k → ℂ) :
    Tendsto (boxEnergy c) atTop (𝓝 (Real.exp (traceEnergy c))) := by
  change Tendsto (fun m => boxEnergy c m) atTop (𝓝 (Real.exp (traceEnergy c)))
  simp_rw [boxEnergy_eq_prod]
  rw [traceEnergy,Real.exp_sum]
  apply tendsto_finsetProd
  intro j hj
  rw [Real.exp_eq_exp_ℝ]
  exact (expSeries_div_hasSum_exp _).tendsto_sum_nat

private theorem tendsto_traceBox (c : Fin k → ℂ) (U : UN N) :
    Tendsto (fun m => traceCombination (exponentBox k m) (exponentialCoefficient c) U)
      atTop (𝓝 (analyticTraceExp c U)) := by
  simp_rw [traceBox_eq_prod,analyticTraceExp,Complex.exp_sum]
  apply tendsto_finsetProd
  intro j hj
  rw [Complex.exp_eq_exp_ℂ]
  exact (expSeries_div_hasSum_exp _).tendsto_sum_nat

private theorem complex_partial_exp_bound (z : ℂ) (m : ℕ) :
    ‖∑ i ∈ Finset.range m,z^i/(i.factorial:ℂ)‖ ≤ Real.exp ‖z‖ := by
  calc
    _ ≤ ∑ i ∈ Finset.range m, ‖z^i/(i.factorial:ℂ)‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range m, ‖z‖^i/(i.factorial:ℝ) := by
      simp_rw [norm_div,norm_pow,Complex.norm_natCast]
    _ ≤ _ := real_exp_sum_le _ (norm_nonneg _) _

private def traceLinearMap (c : Fin k → ℂ) (j : Fin k) : C(UN N,ℂ) :=
  ⟨fun U => c j*tracePower U j,by
    unfold tracePower Matrix.trace
    fun_prop⟩

private def traceBoxBound [NeZero N] (c : Fin k → ℂ) : ℝ :=
  ∏ j, Real.exp ‖traceLinearMap (N:=N) c j‖

private theorem traceBox_bound [NeZero N] (c : Fin k → ℂ) (m : ℕ) (U : UN N) :
    ‖traceCombination (exponentBox k m) (exponentialCoefficient c) U‖ ≤ traceBoxBound (N:=N) c := by
  rw [traceBox_eq_prod,norm_prod,traceBoxBound]
  apply Finset.prod_le_prod₀ (fun j hj => norm_nonneg _)
  intro j hj
  exact (complex_partial_exp_bound _ _).trans (Real.exp_le_exp.mpr ((traceLinearMap c j).norm_coe_le_norm U))

def traceExpNorm (N : ℕ) [NeZero N] (c : Fin k → ℂ) : ℝ :=
  ∫ U : UN N, ‖analyticTraceExp c U‖^2 ∂unHaar N

private theorem tendsto_integral_traceBox [NeZero N] (c : Fin k → ℂ) :
    Tendsto (fun m => ∫ U : UN N, ‖traceCombination (exponentBox k m) (exponentialCoefficient c) U‖^2 ∂unHaar N)
      atTop (𝓝 (traceExpNorm N c)) := by
  unfold traceExpNorm
  apply tendsto_integral_of_dominated_convergence (fun _ => (traceBoxBound (N:=N) c)^2)
  · intro m
    exact ((continuous_traceCombination _ _).norm.pow _).aestronglyMeasurable
  · exact integrable_const _
  · intro m
    exact ae_of_all _ fun U => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (traceBox_bound c m U) _
  · exact ae_of_all _ fun U => (tendsto_traceBox c U).norm.pow _

/-- The normalized exponential integral for any finite Fourier logarithm
is bounded at every rank by the exponential of its positive Fourier energy. -/
theorem traceExpNorm_le (N : ℕ) [NeZero N] (c : Fin k → ℂ) :
    traceExpNorm N c ≤ Real.exp (traceEnergy c) := by
  apply le_of_tendsto (tendsto_integral_traceBox (N:=N) c)
  exact Filter.Eventually.of_forall fun m => (traceCombination_norm_bound (N:=N) (exponentBox k m)
    (exponentialCoefficient c)).trans (boxEnergy_le c m)


private theorem exponent_le_degree (a : Fin k → ℕ) (j : Fin k) :
    a j ≤ weightedDegree a := by
  unfold weightedDegree
  exact (Nat.le_mul_of_pos_left _ (by omega)).trans
    (Finset.single_le_sum (f:=fun i : Fin k => (i.val+1)*a i) (fun i hi => Nat.zero_le _) (Finset.mem_univ j))

def weightedCut (k l : ℕ) : Finset (Fin k → ℕ) :=
  (exponentBox k (l+1)).filter (fun a => weightedDegree a≤l)

theorem mem_weightedCut (l : ℕ) (a : Fin k → ℕ) :
    a∈weightedCut k l ↔ weightedDegree a≤l := by
  unfold weightedCut
  rw [Finset.mem_filter,mem_exponentBox]
  exact ⟨And.right,fun h => ⟨fun j => (exponent_le_degree a j).trans_lt (Nat.lt_succ_of_le h),h⟩⟩

private theorem cross_of_separated_degrees [NeZero N]
    (s t : Finset (Fin k → ℕ)) (c : (Fin k → ℕ) → ℂ)
    (h : ∀ a∈s,∀ b∈t,weightedDegree a≠weightedDegree b) :
    (∫ U : UN N, traceCombination s c U*star (traceCombination t c U) ∂unHaar N)=0 := by
  rw [traceCombination_cross]
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  rw [show (∫ U : UN N, holomorphicMonomial a U*star (holomorphicMonomial b U) ∂unHaar N)=0 from
    tracePower_mixed_moment_unequal a b (h a ha b hb),mul_zero]

private theorem norm_of_orthogonal_subset [NeZero N]
    (s t : Finset (Fin k → ℕ)) (c : (Fin k → ℕ) → ℂ) (hsub : t⊆s)
    (hsep : ∀ a∈t,∀ b∈s \ t,weightedDegree a≠weightedDegree b) :
    (∫ U : UN N, ‖traceCombination t c U‖^2 ∂unHaar N) ≤
      ∫ U : UN N, ‖traceCombination s c U‖^2 ∂unHaar N := by
  classical
  have hsplit (U : UN N) : traceCombination s c U = traceCombination t c U+traceCombination (s \ t) c U := by
    unfold traceCombination
    rw [← Finset.sum_sdiff hsub,add_comm]
  have hi (a b : Finset (Fin k → ℕ)) :
      Integrable (fun U : UN N => traceCombination a c U*star (traceCombination b c U)) (unHaar N) :=
    ((continuous_traceCombination _ _).mul (continuous_traceCombination _ _).star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [traceCombination_norm_sq,traceCombination_norm_sq]
  simp_rw [hsplit,star_add,mul_add,add_mul]
  have hfirst : Integrable (fun U : UN N => traceCombination t c U*star (traceCombination t c U) +
    traceCombination (s \ t) c U*star (traceCombination t c U)) (unHaar N) := (hi t t).add (hi (s \ t) t)
  have hsecond : Integrable (fun U : UN N => traceCombination t c U*star (traceCombination (s \ t) c U) +
    traceCombination (s \ t) c U*star (traceCombination (s \ t) c U)) (unHaar N) := (hi t (s \ t)).add (hi (s \ t) (s \ t))
  rw [integral_add hfirst hsecond,
    integral_add (hi t t) (hi (s \ t) t),integral_add (hi t (s \ t)) (hi (s \ t) (s \ t)),
    cross_of_separated_degrees _ _ _ hsep,
    cross_of_separated_degrees _ _ _ (fun b hb a ha => (hsep a ha b hb).symm),add_zero,zero_add,Complex.add_re,
    ← traceCombination_norm_sq]
  rw [← traceCombination_norm_sq]
  exact le_add_of_nonneg_right (integral_nonneg fun U => sq_nonneg _)

private theorem weightedCut_bound [NeZero N] (c : Fin k → ℂ) (l : ℕ) :
    (∫ U : UN N, ‖traceCombination (weightedCut k l) (exponentialCoefficient c) U‖^2 ∂unHaar N) ≤
      traceExpNorm N c := by
  apply ge_of_tendsto (tendsto_integral_traceBox (N:=N) c)
  filter_upwards [eventually_ge_atTop (l+1)] with m hm
  apply norm_of_orthogonal_subset
  · intro a ha
    exact (mem_exponentBox m a).2 fun j =>
      (exponent_le_degree a j).trans_lt ((Nat.lt_succ_of_le ((mem_weightedCut l a).1 ha)).trans_le hm)
  · intro a ha b hb he
    exact (Finset.mem_sdiff.mp hb).2 ((mem_weightedCut l b).2 (he ▸ (mem_weightedCut l a).1 ha))

private theorem boxEnergy_le_traceExpNorm [NeZero N] (c : Fin k → ℂ) (m : ℕ)
    (h : (exponentBox k m).sup weightedDegree≤N) :
    boxEnergy c m ≤ traceExpNorm N c := by
  classical
  let l := (exponentBox k m).sup weightedDegree
  have hcut := weightedCut_bound (N:=N) c l
  rw [traceCombination_norm_stable _ _ (fun a ha => ((mem_weightedCut l a).1 ha).trans h)] at hcut
  unfold boxEnergy
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a ha hn => mul_nonneg (sq_nonneg _) (holomorphicWeight_nonneg _))).trans hcut
  intro a ha
  exact (mem_weightedCut l a).2 (Finset.le_sup ha)

/-- Strong Szegő for finite Fourier logarithms: the true Haar normalized
exponential integral converges to the exponential of the Fourier energy. -/
theorem traceExpNorm_tendsto (c : Fin k → ℂ) :
    Tendsto (fun n : ℕ => traceExpNorm (n+1) c) atTop (𝓝 (Real.exp (traceEnergy c))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m,hm⟩ := ((Metric.tendsto_nhds.mp (tendsto_boxEnergy c)) ε hε).exists
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (boxEnergy_le c m))] at hm
  filter_upwards [eventually_ge_atTop ((exponentBox k m).sup weightedDegree)] with n hn
  have hupper := traceExpNorm_le (n+1) c
  have hlower := boxEnergy_le_traceExpNorm (N:=n+1) c m (hn.trans (by omega))
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hupper)]
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
