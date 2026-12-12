import Mathlib.Data.Fin.Tuple.Sort
import TruthMines.KrzyzEighthExact.OneDimTables
import TruthMines.KrzyzEighthExact.ExtremizerAndMassBounds

/-!
# Laurent Sum-of-Squares Majorants, Gap Second Derivatives, and Box/Slab Interpolation

This module formalizes Sections 4 and 6 of Xie (`arXiv:2611.00397`) adapted to the eighth Taylor
coefficient `n = 8` (`3 ≤ N ≤ 7`):

* `genAtomicHerglotz`, `genAtomicInner`, and `taylorCoeff_genAtomicInner`: exact factored
  expansion
  `taylorCoeff (genAtomicInner lam α) d = e^{-t} ∑_{ν ∈ multiIdx N d} (∏_j p_{ν_j}(λ_j)) ∏_j α_j^{ν_j}`
  for any masses `lam : Fin N → ℝ` and unit-circle atoms `α : Fin N → ℂ`, together with permutation
  invariance `genAtomicInner_perm`.
* `laurent_sos_majorant_le` and `genAtomicInner_eighth_le_of_laurent_sos`: uniform angle-free
  Laurent sum-of-squares upper bound on `𝕋^N` from factored real matrices `Lp` and `Lm`.
* `uToLam`, `gap_second_deriv_norm_le`, `B2Cell`, and `b2Cell_sound`: ordered gap coordinates
  `λ_j = 1 / 8 + ∑_{k ≤ j} u_k / (N - k)`, exact second-derivative bound
  `‖∂²_{u_j} a_8(u, α)‖ ≤ B_2((N - j) λ_j)` uniformly in `α ∈ 𝕋^N`, and fixed-point `2^{-30}`
  interval certification of `B_2`.
* `tOp`, `one_dim_c2_interp_error`, `multilin_interp_box_le`, `boundQOrder_sound`, and
  `subdiv_tree_sound`: multilinear + quadratic remainder box interpolation, `T(a, b, c)` and
  `ρ`-slab elimination, and recursive midpoint-bisection coverage soundness reducing the deficient
  support hypothesis of `krzyz_eighth_of_deficient_support_bound` to finite rational inequalities.
-/

set_option autoImplicit false

open scoped BigOperators
open ComplexConjugate
open TruthMines.KrzyzUniformBound

namespace TruthMines.KrzyzEighthExact

/-! ## Multi-indices and Cauchy product of Taylor coefficients on `𝔻` -/

/-- Finite set of `N`-tuples of natural numbers with coordinate sum equal to `d`. -/
def multiIdx (N d : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset fun _ : Fin N => Finset.range (d + 1)).filter (fun ν => ∑ j : Fin N, ν j = d)

lemma mem_multiIdx {N d : ℕ} {ν : Fin N → ℕ} :
    ν ∈ multiIdx N d ↔ ∑ j : Fin N, ν j = d := by
  unfold multiIdx
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun j => Finset.mem_range.mpr ?_, h⟩
    have hle : ν j ≤ ∑ k : Fin N, ν k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

/-- Cauchy product formula for Taylor coefficients of a product of holomorphic functions on `𝔻`. -/
lemma taylorCoeff_mul_of_ball
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (d : ℕ) :
    taylorCoeff (fun z => f z * g z) d =
      ∑ k ∈ Finset.range (d + 1), taylorCoeff f k * taylorCoeff g (d - k) := by
  obtain ⟨Cf, hCf, hrem_f⟩ := taylor_truncation_remainder_ball hf d
  obtain ⟨Cg, hCg, hrem_g⟩ := taylor_truncation_remainder_ball hg d
  let Pf : ℂ → ℂ := fun z => ∑ k ∈ Finset.range (d + 1), taylorCoeff f k * z ^ k
  let Pg : ℂ → ℂ := fun z => ∑ k ∈ Finset.range (d + 1), taylorCoeff g k * z ^ k
  have hPf_diff : DifferentiableOn ℂ Pf (Metric.ball 0 1) := by
    refine DifferentiableOn.fun_sum fun k _ => ?_
    have he : (fun z : ℂ => taylorCoeff f k * z ^ k) = (fun _ => taylorCoeff f k) * (id ^ k) := rfl
    rw [he]; exact (differentiableOn_const _).mul (differentiableOn_id.pow k)
  have hPg_diff : DifferentiableOn ℂ Pg (Metric.ball 0 1) := by
    refine DifferentiableOn.fun_sum fun k _ => ?_
    have he : (fun z : ℂ => taylorCoeff g k * z ^ k) = (fun _ => taylorCoeff g k) * (id ^ k) := rfl
    rw [he]; exact (differentiableOn_const _).mul (differentiableOn_id.pow k)
  let Mf : ℝ := ∑ k ∈ Finset.range (d + 1), ‖taylorCoeff f k‖
  let Ng : ℝ := Cg * (1 / 4 : ℝ) ^ (d + 1) + ∑ k ∈ Finset.range (d + 1), ‖taylorCoeff g k‖
  have hPf_le : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖Pf z‖ ≤ Mf := by
    intro z hz
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) (by linarith))
  have hg_le : ∀ z : ℂ, ‖z‖ ≤ 1 / 4 → ‖g z‖ ≤ Ng := by
    intro z hz
    have h1 := hrem_g z hz
    have h2 : ‖Pg z‖ ≤ ∑ k ∈ Finset.range (d + 1), ‖taylorCoeff g k‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) (by linarith))
    have h3 : ‖g z‖ ≤ ‖g z - Pg z‖ + ‖Pg z‖ := by
      simpa [sub_add_cancel] using norm_add_le (g z - Pg z) (Pg z)
    have hpow : ‖z‖ ^ (d + 1) ≤ (1 / 4 : ℝ) ^ (d + 1) :=
      pow_le_pow_left₀ (norm_nonneg z) hz (d + 1)
    have h5 : Cg * ‖z‖ ^ (d + 1) ≤ Cg * (1 / 4 : ℝ) ^ (d + 1) :=
      mul_le_mul_of_nonneg_left hpow hCg
    dsimp [Ng]; linarith
  have hdiff_rem :
      taylorCoeff (fun z => f z * g z - Pf z * Pg z) d = 0 := by
    refine taylorCoeff_eq_zero_of_norm_le_pow zero_lt_one
      ((hf.mul hg).sub (hPf_diff.mul hPg_diff))
      (C := Cf * Ng + Mf * Cg) (δ := 1 / 4) (m := d + 1)
      (by
        have hMf : 0 ≤ Mf := Finset.sum_nonneg fun _ _ => norm_nonneg _
        have hNg : 0 ≤ Ng := add_nonneg (mul_nonneg hCg (by positivity))
          (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        positivity)
      (by norm_num) (by norm_num) ?_ (Nat.lt_succ_self d)
    intro z hz
    change ‖f z * g z - Pf z * Pg z‖ ≤ _
    have hsplit : f z * g z - Pf z * Pg z = (f z - Pf z) * g z + Pf z * (g z - Pg z) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h1 : ‖f z - Pf z‖ * ‖g z‖ ≤ (Cf * ‖z‖ ^ (d + 1)) * Ng :=
      mul_le_mul (hrem_f z hz) (hg_le z hz) (norm_nonneg _)
        (mul_nonneg hCf (pow_nonneg (norm_nonneg z) _))
    have h2 : ‖Pf z‖ * ‖g z - Pg z‖ ≤ Mf * (Cg * ‖z‖ ^ (d + 1)) :=
      mul_le_mul (hPf_le z hz) (hrem_g z hz) (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    linarith
  have heq_tc : taylorCoeff (fun z => f z * g z) d = taylorCoeff (fun z => Pf z * Pg z) d := by
    have hsub := taylorCoeff_sub_of_ball zero_lt_one (hf.mul hg) (hPf_diff.mul hPg_diff) d
    change taylorCoeff (fun z => f z * g z - Pf z * Pg z) d = _ at hsub
    rw [hdiff_rem] at hsub
    exact sub_eq_zero.mp hsub.symm
  rw [heq_tc]
  let Qf : Polynomial ℂ := ∑ k ∈ Finset.range (d + 1), Polynomial.C (taylorCoeff f k) * Polynomial.X ^ k
  let Qg : Polynomial ℂ := ∑ k ∈ Finset.range (d + 1), Polynomial.C (taylorCoeff g k) * Polynomial.X ^ k
  have hQ_deg : (Qf * Qg).natDegree ≤ 2 * d := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 : Qf.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have h2 : Qg.natDegree ≤ d := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    omega
  have hprod_eq : (fun z : ℂ => Pf z * Pg z) =
      fun z : ℂ => ∑ m ∈ Finset.range (2 * d + 1), (Qf * Qg).coeff m * z ^ m := by
    funext z
    have hf_ev : Pf z = Qf.eval z := by
      dsimp [Pf, Qf]; simp [Polynomial.eval_finsetSum]
    have hg_ev : Pg z = Qg.eval z := by
      dsimp [Pg, Qg]; simp [Polynomial.eval_finsetSum]
    rw [hf_ev, hg_ev, ← Polynomial.eval_mul,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg)]
  have hd2 : d ≤ 2 * d := by omega
  rw [hprod_eq, taylorCoeff_poly_sum _ (2 * d) d, ite_eq_left_iff.mpr (fun h => (h hd2).elim)]
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsubd : d - k ≤ d := Nat.sub_le d k
  have hcf : Qf.coeff k = taylorCoeff f k := by
    dsimp [Qf]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [Nat.lt_succ_of_le hkd]
  have hcg : Qg.coeff (d - k) = taylorCoeff g (d - k) := by
    dsimp [Qg]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [Nat.lt_succ_of_le hsubd]
  rw [hcf, hcg]

private lemma differentiableOn_finset_prod {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, DifferentiableOn ℂ (F i) (Metric.ball 0 1)) :
    DifferentiableOn ℂ (fun z => ∏ i ∈ s, F i z) (Metric.ball 0 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableOn_const]
  | @insert a s ha ih =>
    have hfun : (fun z => ∏ i ∈ insert a s, F i z) =
        fun z => F a z * ∏ i ∈ s, F i z := by
      funext z; exact Finset.prod_insert ha
    rw [hfun]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- Multi-factor Cauchy product formula for Taylor coefficients on `𝔻`. -/
lemma taylorCoeff_prod_of_ball :
    ∀ (N : ℕ) (F : Fin N → ℂ → ℂ),
      (∀ j : Fin N, DifferentiableOn ℂ (F j) (Metric.ball 0 1)) →
      ∀ d : ℕ,
        taylorCoeff (fun z => ∏ j : Fin N, F j z) d =
          ∑ ν ∈ multiIdx N d, ∏ j : Fin N, taylorCoeff (F j) (ν j)
  | 0, F, _, d => by
      have h1 : (fun z : ℂ => ∏ j : Fin 0, F j z) =
          fun z : ℂ => ∑ m ∈ Finset.range (0 + 1), (1 : ℂ) * z ^ m := by
        funext z; simp
      rw [h1, taylorCoeff_poly_sum _ 0 d]
      rcases d with _ | d
      · simp only [le_refl, ↓reduceIte]
        have hset : multiIdx 0 0 = {Fin.elim0} := by
          ext ν
          rw [mem_multiIdx, Finset.mem_singleton]
          simp [Subsingleton.elim ν Fin.elim0]
        rw [hset]; simp
      · have hnot : ¬ d + 1 ≤ 0 := by omega
        simp only [hnot, ↓reduceIte]
        have hempty : multiIdx 0 (d + 1) = ∅ := by
          ext ν
          rw [mem_multiIdx]
          simp
        rw [hempty]; simp
  | N + 1, F, hF, d => by
      have hfun : (fun z : ℂ => ∏ j : Fin (N + 1), F j z) =
          fun z : ℂ => F 0 z * ∏ j : Fin N, F j.succ z := by
        funext z; exact Fin.prod_univ_succ _
      have htail_diff : DifferentiableOn ℂ (fun z => ∏ j : Fin N, F j.succ z) (Metric.ball 0 1) :=
        differentiableOn_finset_prod Finset.univ (fun j : Fin N => F j.succ) (fun j _ => hF j.succ)
      rw [hfun, taylorCoeff_mul_of_ball (hF 0) htail_diff d]
      have hih : ∀ k : ℕ,
          taylorCoeff (fun z => ∏ j : Fin N, F j.succ z) (d - k) =
            ∑ ν' ∈ multiIdx N (d - k), ∏ j : Fin N, taylorCoeff (F j.succ) (ν' j) :=
        fun k => taylorCoeff_prod_of_ball N (fun j : Fin N => F j.succ) (fun j => hF j.succ) (d - k)
      simp_rw [hih, Finset.mul_sum]
      rw [← Finset.sum_sigma (Finset.range (d + 1)) (fun k => multiIdx N (d - k))
        (fun p => taylorCoeff (F 0) p.1 * ∏ j : Fin N, taylorCoeff (F j.succ) (p.2 j))]
      refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
      · rintro ⟨k, ν'⟩ hp
        rw [Finset.mem_sigma, Finset.mem_range, mem_multiIdx] at hp
        rw [mem_multiIdx, Fin.sum_univ_succ]
        dsimp only at hp ⊢
        simp only [Fin.cons_zero, Fin.cons_succ, hp.2]
        omega
      · rintro ⟨k₁, ν₁⟩ _ ⟨k₂, ν₂⟩ _ heq
        have hk : k₁ = k₂ := by simpa using congrFun heq 0
        subst hk
        ext
        · rfl
        · exact heq_of_eq (funext fun j => by simpa using congrFun heq j.succ)
      · intro ν hν
        rw [mem_multiIdx] at hν
        have h0_le : ν 0 ≤ d := by
          have := Finset.single_le_sum (f := ν) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (N + 1)))
          omega
        refine ⟨⟨ν 0, fun j => ν j.succ⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, Finset.mem_range, mem_multiIdx]
          refine ⟨Nat.lt_succ_of_le h0_le, ?_⟩
          dsimp only
          rw [Fin.sum_univ_succ] at hν
          omega
        · ext j
          refine Fin.cases ?_ ?_ j
          · simp
          · intro i; simp
      · rintro ⟨k, ν'⟩ _
        rw [Fin.prod_univ_succ]
        simp

/-! ## General `N`-atom Herglotz inner exponential and its factored Taylor coefficients -/

/-- General `N`-atom Herglotz function `∑_{j=0}^{N-1} λ_j (1 + α_j z) / (1 - α_j z)` (allowing
coincident atoms and arbitrary ordering). -/
noncomputable def genAtomicHerglotz {N : ℕ} (lam : Fin N → ℝ) (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin N, (lam j : ℂ) * ((1 + α j * z) / (1 - α j * z))

/-- General `N`-atom exponential `exp(-genAtomicHerglotz lam α z)`. -/
noncomputable def genAtomicInner {N : ℕ} (lam : Fin N → ℝ) (α : Fin N → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-genAtomicHerglotz lam α z)

lemma atomicInner_eq_genAtomicInner (cfg : AtomicConfig) :
    atomicInner cfg = genAtomicInner cfg.mass (cfgAtom cfg) := by
  funext z
  unfold atomicInner genAtomicInner genAtomicHerglotz
  rw [atomicHerglotz_eq_sum_cfgAtom]

lemma genAtomicInner_perm {N : ℕ} (lam : Fin N → ℝ) (α : Fin N → ℂ) (σ : Equiv.Perm (Fin N)) :
    genAtomicInner (lam ∘ σ) (α ∘ σ) = genAtomicInner lam α := by
  funext z
  unfold genAtomicInner genAtomicHerglotz
  congr 2
  exact Equiv.sum_comp σ (fun j => (lam j : ℂ) * ((1 + α j * z) / (1 - α j * z)))

lemma differentiableOn_genAtomicHerglotz {N : ℕ} (lam : Fin N → ℝ) (α : Fin N → ℂ)
    (hα : ∀ j : Fin N, ‖α j‖ = 1) :
    DifferentiableOn ℂ (genAtomicHerglotz lam α) (Metric.ball 0 1) := by
  unfold genAtomicHerglotz
  refine DifferentiableOn.fun_sum fun j _ => ?_
  refine (differentiableOn_const _).mul
    (((differentiableOn_const (1 : ℂ)).add ((differentiableOn_const _).mul differentiableOn_id)).div
      ((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const _).mul differentiableOn_id)) ?_)
  intro z hz
  apply one_sub_ne_zero_of_mem_ball
  rw [Metric.mem_ball, dist_zero_right, norm_mul, hα j, one_mul]
  simpa [Metric.mem_ball, dist_zero_right] using hz

lemma genAtomicHerglotz_re_pos {N : ℕ} (hN : 0 < N) (lam : Fin N → ℝ)
    (hlam : ∀ j : Fin N, 0 < lam j) (α : Fin N → ℂ) (hα : ∀ j : Fin N, ‖α j‖ = 1) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (genAtomicHerglotz lam α z).re := by
  intro z hz
  have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  unfold genAtomicHerglotz
  rw [Complex.re_sum]
  refine Finset.sum_pos (fun j _ => ?_) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let w : ℂ := α j * z
  have hw_lt : ‖w‖ < 1 := by rw [norm_mul, hα j, one_mul]; exact hz_lt
  have hden_pos : 0 < Complex.normSq (1 - w) :=
    Complex.normSq_pos.mpr (one_sub_ne_zero_of_mem_ball (by simpa [Metric.mem_ball, dist_zero_right] using hw_lt))
  have hre_k : ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / Complex.normSq (1 - w) := by
    rw [Complex.div_re, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re,
      Complex.add_im, Complex.sub_im, Complex.one_im]
    field_simp [hden_pos.ne']
    ring
  have hre_mul : ((lam j : ℂ) * ((1 + w) / (1 - w))).re = lam j * ((1 + w) / (1 - w)).re := by
    simp
  change 0 < ((lam j : ℂ) * ((1 + w) / (1 - w))).re
  rw [hre_mul, hre_k]
  have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  exact mul_pos (hlam j) (div_pos h1w hden_pos)

/-- Exact factored Taylor coefficient formula for `genAtomicInner lam α`:
`[z^d] exp(-∑_j λ_j (1 + α_j z)/(1 - α_j z)) = e^{-∑_j λ_j} ∑_{ν ∈ multiIdx N d} (∏_j p_{ν_j}(λ_j)) ∏_j α_j^{ν_j}`. -/
theorem taylorCoeff_genAtomicInner {N : ℕ} (lam : Fin N → ℝ) (α : Fin N → ℂ)
    (hα : ∀ j : Fin N, ‖α j‖ = 1) (d : ℕ) :
    taylorCoeff (genAtomicInner lam α) d =
      ((Real.exp (-(∑ j : Fin N, lam j)) : ℝ) : ℂ) *
        ∑ ν ∈ multiIdx N d,
          ((∏ j : Fin N, pPoly (ν j) (lam j) : ℝ) : ℂ) *
            (∏ j : Fin N, (α j) ^ (ν j)) := by
  let F : Fin N → ℂ → ℂ := fun j z =>
    ((Real.exp (-lam j) : ℝ) : ℂ) * laguerreGen 0 (lam j) (α j * z)
  have hF_diff : ∀ j : Fin N, DifferentiableOn ℂ (F j) (Metric.ball 0 1) := by
    intro j
    refine (differentiableOn_const _).mul ?_
    refine (differentiableOn_laguerreGen 0 (lam j)).comp
      ((differentiableOn_const (α j)).mul differentiableOn_id) ?_
    intro z hz
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hα j, one_mul]
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have heq_ball : Set.EqOn (genAtomicInner lam α) (fun z => ∏ j : Fin N, F j z) (Metric.ball 0 1) := by
    intro z hz
    dsimp [genAtomicInner, genAtomicHerglotz, F]
    rw [← Finset.sum_neg_distrib, Complex.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hw_lt : ‖α j * z‖ < 1 := by
      rw [norm_mul, hα j, one_mul]; simpa [Metric.mem_ball, dist_zero_right] using hz
    have h1sub : 1 - α j * z ≠ 0 :=
      one_sub_ne_zero_of_mem_ball (by simpa [Metric.mem_ball, dist_zero_right] using hw_lt)
    unfold laguerreGen
    rw [pow_zero, one_mul, Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [h1sub]
    ring
  rw [taylorCoeff_eq_of_eqOn_ball heq_ball d, taylorCoeff_prod_of_ball N F hF_diff d]
  have hF_tc : ∀ (j : Fin N) (k : ℕ),
      taylorCoeff (F j) k = ((Real.exp (-lam j) * pPoly k (lam j) : ℝ) : ℂ) * (α j) ^ k := by
    intro j k
    dsimp [F]
    have hcomp_d : DifferentiableOn ℂ (fun z => laguerreGen 0 (lam j) (α j * z)) (Metric.ball 0 1) := by
      refine (differentiableOn_laguerreGen 0 (lam j)).comp
        ((differentiableOn_const (α j)).mul differentiableOn_id) fun z hz => ?_
      rw [Metric.mem_ball, dist_zero_right, norm_mul, hα j, one_mul]
      simpa [Metric.mem_ball, dist_zero_right] using hz
    rw [taylorCoeff_const_mul_of_ball _ zero_lt_one hcomp_d k,
      taylorCoeff_comp_mul (differentiableOn_laguerreGen 0 (lam j)) (hα j).le k,
      taylorCoeff_laguerreGen 0 k (lam j)]
    simp only [dPoly]
    push_cast
    ring
  simp_rw [hF_tc]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, Finset.prod_mul_distrib, ← Real.exp_sum,
    Finset.sum_neg_distrib]
  push_cast
  ring

/-! ## Lemma 4.1: Laurent Sum-of-Squares Majorant on `𝕋^N` -/

/-- Algebraic square root of any unit complex number `‖θ‖ = 1` without `Complex.arg`. -/
lemma exists_unit_sq_eq {θ : ℂ} (hθ : ‖θ‖ = 1) :
    ∃ ψ : ℂ, ‖ψ‖ = 1 ∧ ψ ^ 2 = θ := by
  by_cases hneg : θ = -1
  · refine ⟨Complex.I, Complex.norm_I, ?_⟩
    rw [Complex.I_sq, hneg]
  · have h1add : 1 + θ ≠ 0 := by
      intro h0
      apply hneg
      calc θ = (1 + θ) - 1 := by ring
        _ = -1 := by rw [h0, zero_sub]
    have hnorm_pos : 0 < ‖1 + θ‖ := norm_pos_iff.mpr h1add
    refine ⟨(1 + θ) / (‖1 + θ‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
    · have hθ_sq : θ.re * θ.re + θ.im * θ.im = 1 := by
        have h := congrArg (· ^ 2) hθ
        simpa [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] using h
      have hnorm_sq : ‖1 + θ‖ ^ 2 = 2 * (1 + θ.re) := by
        rw [← Complex.normSq_eq_norm_sq]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
        linarith
      have hne_c : ((‖1 + θ‖ : ℂ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')
      rw [div_pow, div_eq_iff hne_c]
      rw [← Complex.ofReal_pow, hnorm_sq]
      apply Complex.ext
      · simp only [sq, Complex.mul_re, Complex.add_re, Complex.one_re, Complex.add_im,
          Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
        linarith
      · simp only [sq, Complex.mul_im, Complex.add_re, Complex.one_re, Complex.add_im,
          Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
        ring

/-- Canonical sign normalization of an integer difference vector `d : Fin N → ℤ`: negates `d` if
its first nonzero entry is negative. -/
def canonDiff {N : ℕ} (d : Fin N → ℤ) : Fin N → ℤ :=
  match ((List.finRange N).map d).find? (fun x => decide (x ≠ 0)) with
  | some x => if x < 0 then fun r => -d r else d
  | none => d

/-- Strictly upper-triangular index pairs `(i, j) ∈ Fin m × Fin m` with `i < j`. -/
def upperPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- Distinct canonical difference vectors arising from strictly upper-triangular pairs of `κ`. -/
def diffVecSet {N m : ℕ} (κ : Fin m → Fin N → ℕ) : Finset (Fin N → ℤ) :=
  (upperPairs m).image fun p => canonDiff (fun r => (κ p.1 r : ℤ) - (κ p.2 r : ℤ))

/-- **Lemma 4.1 (Laurent Sum-of-Squares Majorant on `𝕋^N`)**:
for any degree-4 multi-index family `κ : Fin m → Fin N → ℕ` (`∑_r κ_{i,r} = 4`), any real factor
matrices `Lp : Fin m → Fin rp → ℝ` and `Lm : Fin m → Fin rm → ℝ`, any real degree-8 coefficient
table `f : (Fin N → ℕ) → ℝ`, and any `α : Fin N → ℂ` on `𝕋^N` (`‖α_r‖ = 1`), the modulus of
`∑_{ν ∈ multiIdx N 8} f_ν α^ν` is bounded above uniformly in `α` by the angle-free `ℓ¹` majorant
`R_0 + 2 ∑_d |R_diff(d)| + ∑_{|ν|=8} |f_ν + Δ_ν|`. -/
theorem laurent_sos_majorant_le
    {N m rp rm : ℕ} (κ : Fin m → Fin N → ℕ)
    (hκ : ∀ i : Fin m, ∑ r : Fin N, κ i r = 4)
    (Lp : Fin m → Fin rp → ℝ) (Lm : Fin m → Fin rm → ℝ)
    (f : (Fin N → ℕ) → ℝ)
    (α : Fin N → ℂ) (hα : ∀ r : Fin N, ‖α r‖ = 1) :
    let Pp : Fin m → Fin m → ℝ := fun i j => ∑ k : Fin rp, Lp i k * Lp j k
    let Pm : Fin m → Fin m → ℝ := fun i j => ∑ k : Fin rm, Lm i k * Lm j k
    let R0 : ℝ := ∑ i : Fin m, 2 * (Pp i i + Pm i i)
    let Rd : (Fin N → ℤ) → ℝ := fun d =>
      ∑ p ∈ (upperPairs m).filter (fun p => canonDiff (fun r => (κ p.1 r : ℤ) - (κ p.2 r : ℤ)) = d),
        2 * (Pp p.1 p.2 + Pm p.1 p.2)
    let Rs : (Fin N → ℕ) → ℝ := fun ν =>
      f ν + ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => (fun r => κ p.1 r + κ p.2 r) = ν),
        2 * (Pp p.1 p.2 - Pm p.1 p.2)
    ‖∑ ν ∈ multiIdx N 8, (f ν : ℂ) * ∏ r : Fin N, (α r) ^ (ν r)‖ ≤
      R0 + 2 * (∑ d ∈ diffVecSet κ, |Rd d|) + (∑ ν ∈ multiIdx N 8, |Rs ν|) := by
  intro Pp Pm R0 Rd Rs
  have hPp_diag : ∀ i : Fin m, 0 ≤ Pp i i :=
    fun i => Finset.sum_nonneg fun k _ => mul_self_nonneg (Lp i k)
  have hPm_diag : ∀ i : Fin m, 0 ≤ Pm i i :=
    fun i => Finset.sum_nonneg fun k _ => mul_self_nonneg (Lm i k)
  have hPp_symm : ∀ i j : Fin m, Pp i j = Pp j i :=
    fun i j => Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hPm_symm : ∀ i j : Fin m, Pm i j = Pm j i :=
    fun i j => Finset.sum_congr rfl fun k _ => mul_comm _ _
  let Φ : ℂ := ∑ ν ∈ multiIdx N 8, (f ν : ℂ) * ∏ r : Fin N, (α r) ^ (ν r)
  change ‖Φ‖ ≤ _
  by_cases hΦ0 : Φ = 0
  · rw [hΦ0, norm_zero]
    have h1 : 0 ≤ R0 := Finset.sum_nonneg fun i _ => by linarith [hPp_diag i, hPm_diag i]
    have h2 : 0 ≤ 2 * ∑ d ∈ diffVecSet κ, |Rd d| :=
      mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have h3 : 0 ≤ ∑ ν ∈ multiIdx N 8, |Rs ν| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have hΦ_pos : 0 < ‖Φ‖ := norm_pos_iff.mpr hΦ0
    let θ : ℂ := conj Φ / (‖Φ‖ : ℂ)
    have hθ_norm : ‖θ‖ = 1 := by
      dsimp [θ]
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hΦ_pos.le,
        div_self hΦ_pos.ne']
    have hθ_re : (θ * Φ).re = ‖Φ‖ := by
      have hmul : θ * Φ = ((‖Φ‖ : ℝ) : ℂ) := by
        dsimp [θ]
        rw [div_mul_eq_mul_div, mul_comm (conj Φ) Φ, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hΦ_pos.ne')]
      rw [hmul, Complex.ofReal_re]
    obtain ⟨ψ, hψ_norm, hψ_sq⟩ := exists_unit_sq_eq hθ_norm
    let u : Fin m → ℂ := fun i => ψ * ∏ r : Fin N, (α r) ^ (κ i r)
    have hu_norm : ∀ i : Fin m, ‖u i‖ = 1 := by
      intro i
      dsimp [u]
      rw [norm_mul, hψ_norm, one_mul, norm_prod]
      refine Finset.prod_eq_one fun r _ => ?_
      rw [norm_pow, hα r, one_pow]
    let x : Fin m → ℝ := fun i => (u i).re
    let y : Fin m → ℝ := fun i => (u i).im
    let Q : ℝ :=
      (∑ k : Fin rp, (2 * ∑ i : Fin m, Lp i k * x i) ^ 2) +
        (∑ k : Fin rm, (2 * ∑ i : Fin m, Lm i k * y i) ^ 2)
    have hQ_nonneg : 0 ≤ Q :=
      add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hQ_expand :
        Q = ∑ p : Fin m × Fin m,
              (2 * (Pp p.1 p.2 + Pm p.1 p.2) * (u p.1 * conj (u p.2)).re +
               2 * (Pp p.1 p.2 - Pm p.1 p.2) * (u p.1 * u p.2).re) := by
      have hquad : ∀ {r : ℕ} (L : Fin m → Fin r → ℝ) (v : Fin m → ℝ),
          (∑ k : Fin r, (2 * ∑ i : Fin m, L i k * v i) ^ 2) =
            ∑ p : Fin m × Fin m, 4 * (∑ k : Fin r, L p.1 k * L p.2 k) * v p.1 * v p.2 := by
        intro r L v
        have hsq : ∀ k : Fin r,
            (2 * ∑ i : Fin m, L i k * v i) ^ 2 =
              ∑ p : Fin m × Fin m, 4 * (L p.1 k * L p.2 k) * v p.1 * v p.2 := by
          intro k
          rw [Fintype.sum_prod_type]
          calc
            (2 * ∑ i : Fin m, L i k * v i) ^ 2
                = (∑ i : Fin m, L i k * v i) * (4 * ∑ j : Fin m, L j k * v j) := by ring
            _ = ∑ i : Fin m, (L i k * v i) * (4 * ∑ j : Fin m, L j k * v j) := Finset.sum_mul _ _ _
            _ = ∑ i : Fin m, ∑ j : Fin m, 4 * (L i k * L j k) * v i * v j := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hsq]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      dsimp [Q, Pp, Pm]
      rw [hquad Lp x, hquad Lm y, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [x, y, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    let zDiff : (Fin N → ℤ) → ℂ := fun d => ∏ r : Fin N, (α r) ^ (d r)
    have hzDiff_norm : ∀ d : Fin N → ℤ, ‖zDiff d‖ = 1 := by
      intro d; dsimp [zDiff]; rw [norm_prod]
      refine Finset.prod_eq_one fun r _ => by rw [norm_zpow, hα r, one_zpow]
    have hzDiff_canon_re : ∀ d : Fin N → ℤ, (zDiff (canonDiff d)).re = (zDiff d).re := by
      intro d
      unfold canonDiff
      cases ((List.finRange N).map d).find? (fun x => decide (x ≠ 0)) with
      | none => rfl
      | some v =>
        by_cases hv : v < 0
        · simp only [hv, ↓reduceIte]
          have hinv : zDiff (fun r => -d r) = conj (zDiff d) := by
            dsimp [zDiff]
            rw [map_prod]
            refine Finset.prod_congr rfl fun r _ => ?_
            have hα_ne : α r ≠ 0 := by intro h0; have := hα r; rw [h0, norm_zero] at this; norm_num at this
            have hconj_inv : conj (α r) = (α r)⁻¹ := by
              apply mul_left_cancel₀ hα_ne
              rw [mul_inv_cancel₀ hα_ne, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα r]
              norm_num
            rw [zpow_neg, ← inv_zpow, ← hconj_inv, map_zpow₀]
          rw [hinv, Complex.conj_re]
        · simp only [hv, ↓reduceIte]
    have hu_conj_eq : ∀ i j : Fin m,
        u i * conj (u j) = zDiff (fun r => (κ i r : ℤ) - (κ j r : ℤ)) := by
      intro i j
      dsimp [u, zDiff]
      have hψ_cc : ψ * conj ψ = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ_norm]; norm_num
      calc
        (ψ * ∏ r : Fin N, (α r) ^ (κ i r)) * conj (ψ * ∏ r : Fin N, (α r) ^ (κ j r))
            = (ψ * conj ψ) * ((∏ r : Fin N, (α r) ^ (κ i r)) * conj (∏ r : Fin N, (α r) ^ (κ j r))) := by
                rw [map_mul]; ring
        _ = (∏ r : Fin N, (α r) ^ (κ i r)) * (∏ r : Fin N, conj ((α r) ^ (κ j r))) := by
              rw [hψ_cc, one_mul, map_prod]
        _ = ∏ r : Fin N, ((α r) ^ (κ i r) * conj ((α r) ^ (κ j r))) := by
              rw [← Finset.prod_mul_distrib]
        _ = ∏ r : Fin N, (α r) ^ ((κ i r : ℤ) - (κ j r : ℤ)) := by
              refine Finset.prod_congr rfl fun r _ => ?_
              have hα_ne : α r ≠ 0 := by intro h0; have := hα r; rw [h0, norm_zero] at this; norm_num at this
              have hconj_inv : conj (α r) = (α r)⁻¹ := by
                apply mul_left_cancel₀ hα_ne
                rw [mul_inv_cancel₀ hα_ne, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα r]
                norm_num
              rw [map_pow, hconj_inv, inv_pow, ← div_eq_mul_inv, zpow_sub₀ hα_ne, zpow_natCast, zpow_natCast]
    have hdiff_part :
        (∑ p : Fin m × Fin m, 2 * (Pp p.1 p.2 + Pm p.1 p.2) * (u p.1 * conj (u p.2)).re) =
          R0 + 2 * ∑ d ∈ diffVecSet κ, Rd d * (zDiff d).re := by
      have hsplit1 :
          (∑ p : Fin m × Fin m, 2 * (Pp p.1 p.2 + Pm p.1 p.2) * (u p.1 * conj (u p.2)).re) =
            (∑ i : Fin m, 2 * (Pp i i + Pm i i) * (u i * conj (u i)).re) +
            (∑ p ∈ upperPairs m, 2 * (Pp p.1 p.2 + Pm p.1 p.2) * (u p.1 * conj (u p.2)).re) +
            (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1),
              2 * (Pp p.1 p.2 + Pm p.1 p.2) * (u p.1 * conj (u p.2)).re) := by
        rw [Fintype.sum_prod_type]
        have hdiag_split : ∀ i : Fin m,
            (∑ j : Fin m, 2 * (Pp i j + Pm i j) * (u i * conj (u j)).re) =
              2 * (Pp i i + Pm i i) * (u i * conj (u i)).re +
              (∑ j ∈ Finset.univ.filter (fun j => i < j), 2 * (Pp i j + Pm i j) * (u i * conj (u j)).re) +
              (∑ j ∈ Finset.univ.filter (fun j => j < i), 2 * (Pp i j + Pm i j) * (u i * conj (u j)).re) := by
          intro i
          let s1 : Finset (Fin m) := Finset.univ.filter (fun j => i < j)
          let s2 : Finset (Fin m) := Finset.univ.filter (fun j => j < i)
          have hdisj1 : Disjoint ({i} : Finset (Fin m)) s1 := by
            rw [Finset.disjoint_singleton_left]; simp [s1]
          have hdisj2 : Disjoint ({i} ∪ s1) s2 := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            rw [Finset.mem_union, Finset.mem_singleton] at hj1
            have hj2' : j < i := (Finset.mem_filter.mp hj2).2
            rcases hj1 with rfl | hj1'
            · exact lt_irrefl _ hj2'
            · exact lt_asymm (Finset.mem_filter.mp hj1').2 hj2'
          have hunion : ({i} ∪ s1) ∪ s2 = Finset.univ := by
            ext j
            simp only [s1, s2, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
              Finset.mem_univ, true_and, iff_true]
            rcases lt_trichotomy i j with h | rfl | h
            · exact Or.inl (Or.inr h)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr h
          change (∑ j ∈ Finset.univ, _) = _ + (∑ j ∈ s1, _) + (∑ j ∈ s2, _)
          conv_lhs => rw [← hunion]
          rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton]
        simp_rw [hdiag_split, Finset.sum_add_distrib]
        congr 1
        · congr 1
          unfold upperPairs
          rw [Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
        · rw [Finset.sum_filter, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
      have hdiag_eq :
          (∑ i : Fin m, 2 * (Pp i i + Pm i i) * (u i * conj (u i)).re) = R0 := by
        dsimp [R0]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (u i * conj (u i)).re = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm i]; norm_num
        rw [h1, mul_one]
      have hlower_eq :
          (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1),
            2 * (Pp p.1 p.2 + Pm p.1 p.2) * (u p.1 * conj (u p.2)).re) =
          (∑ p ∈ upperPairs m, 2 * (Pp p.1 p.2 + Pm p.1 p.2) * (u p.1 * conj (u p.2)).re) := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          rw [Finset.mem_filter] at hp
          unfold upperPairs
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hp.2⟩
        · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
          cases h; rfl
        · rintro ⟨a, b⟩ hp
          unfold upperPairs at hp
          rw [Finset.mem_filter] at hp
          exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩
        · rintro ⟨a, b⟩ _
          dsimp only
          have hre_swap : (u a * conj (u b)).re = (u b * conj (u a)).re := by
            have hconj : conj (u b * conj (u a)) = u a * conj (u b) := by
              rw [map_mul, Complex.conj_conj, mul_comm]
            rw [← hconj, Complex.conj_re]
          rw [hPp_symm a b, hPm_symm a b, hre_swap]
      rw [hsplit1, hdiag_eq, hlower_eq]
      have htwo :
          R0 + (∑ p ∈ upperPairs m, 2 * (Pp p.1 p.2 + Pm p.1 p.2) * (u p.1 * conj (u p.2)).re) +
              (∑ p ∈ upperPairs m, 2 * (Pp p.1 p.2 + Pm p.1 p.2) * (u p.1 * conj (u p.2)).re) =
            R0 + 2 * (∑ p ∈ upperPairs m, 2 * (Pp p.1 p.2 + Pm p.1 p.2) * (u p.1 * conj (u p.2)).re) := by
        ring
      rw [htwo]
      congr 2
      have hterm_canon :
          ∀ p ∈ upperPairs m,
            2 * (Pp p.1 p.2 + Pm p.1 p.2) * (u p.1 * conj (u p.2)).re =
              2 * (Pp p.1 p.2 + Pm p.1 p.2) *
                (zDiff (canonDiff (fun r => (κ p.1 r : ℤ) - (κ p.2 r : ℤ)))).re := by
        intro p _
        rw [hu_conj_eq, hzDiff_canon_re]
      rw [Finset.sum_congr rfl hterm_canon]
      have hmaps : ∀ p ∈ upperPairs m,
          canonDiff (fun r => (κ p.1 r : ℤ) - (κ p.2 r : ℤ)) ∈ diffVecSet κ :=
        fun p hp => Finset.mem_image_of_mem _ hp
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp [Rd]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      rw [hp.2]
    have hsum_part :
        (∑ p : Fin m × Fin m, 2 * (Pp p.1 p.2 - Pm p.1 p.2) * (u p.1 * u p.2).re) =
          ∑ ν ∈ multiIdx N 8,
            (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
                (fun p => (fun r => κ p.1 r + κ p.2 r) = ν),
              2 * (Pp p.1 p.2 - Pm p.1 p.2)) *
              (θ * ∏ r : Fin N, (α r) ^ (ν r)).re := by
      have hu_mul : ∀ p : Fin m × Fin m,
          u p.1 * u p.2 = θ * ∏ r : Fin N, (α r) ^ (κ p.1 r + κ p.2 r) := by
        intro p
        dsimp [u]
        calc
          (ψ * ∏ r : Fin N, (α r) ^ (κ p.1 r)) * (ψ * ∏ r : Fin N, (α r) ^ (κ p.2 r))
              = ψ ^ 2 * ((∏ r : Fin N, (α r) ^ (κ p.1 r)) * (∏ r : Fin N, (α r) ^ (κ p.2 r))) := by ring
          _ = θ * ∏ r : Fin N, (α r) ^ (κ p.1 r + κ p.2 r) := by
                rw [hψ_sq, ← Finset.prod_mul_distrib]
                congr 1
                refine Finset.prod_congr rfl fun r _ => (pow_add _ _ _).symm
      have hmaps : ∀ p ∈ (Finset.univ : Finset (Fin m × Fin m)),
          (fun r => κ p.1 r + κ p.2 r) ∈ multiIdx N 8 := by
        intro p _
        rw [mem_multiIdx, Finset.sum_add_distrib, hκ p.1, hκ p.2]
      simp_rw [hu_mul]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      have hpow_eq : (∏ r : Fin N, (α r) ^ (κ p.1 r + κ p.2 r)) = ∏ r : Fin N, (α r) ^ (ν r) := by
        refine Finset.prod_congr rfl fun r _ => by rw [congrFun hp.2 r]
      rw [hpow_eq]
    have hΦ_re :
        ‖Φ‖ = ∑ ν ∈ multiIdx N 8, f ν * (θ * ∏ r : Fin N, (α r) ^ (ν r)).re := by
      rw [← hθ_re]
      dsimp [Φ]
      rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      have hcomm : θ * ((f ν : ℂ) * ∏ r : Fin N, (α r) ^ (ν r)) =
          (f ν : ℂ) * (θ * ∏ r : Fin N, (α r) ^ (ν r)) := by ring
      rw [hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hcomb :
        ‖Φ‖ + Q =
          R0 + 2 * (∑ d ∈ diffVecSet κ, Rd d * (zDiff d).re) +
            (∑ ν ∈ multiIdx N 8, Rs ν * (θ * ∏ r : Fin N, (α r) ^ (ν r)).re) := by
      rw [hΦ_re, hQ_expand, Finset.sum_add_distrib, hdiff_part, hsum_part]
      have hmerge :
          (∑ ν ∈ multiIdx N 8, f ν * (θ * ∏ r : Fin N, (α r) ^ (ν r)).re) +
            (∑ ν ∈ multiIdx N 8,
              (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
                  (fun p => (fun r => κ p.1 r + κ p.2 r) = ν),
                2 * (Pp p.1 p.2 - Pm p.1 p.2)) *
                (θ * ∏ r : Fin N, (α r) ^ (ν r)).re) =
            ∑ ν ∈ multiIdx N 8, Rs ν * (θ * ∏ r : Fin N, (α r) ^ (ν r)).re := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ν _ => by dsimp [Rs]; ring
      linarith
    have hdiff_bound :
        (∑ d ∈ diffVecSet κ, Rd d * (zDiff d).re) ≤ ∑ d ∈ diffVecSet κ, |Rd d| := by
      refine Finset.sum_le_sum fun d _ => ?_
      have habs : |(zDiff d).re| ≤ 1 := by
        exact (Complex.abs_re_le_norm (zDiff d)).trans_eq (hzDiff_norm d)
      calc Rd d * (zDiff d).re
          ≤ |Rd d * (zDiff d).re| := le_abs_self _
        _ = |Rd d| * |(zDiff d).re| := abs_mul _ _
        _ ≤ |Rd d| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = |Rd d| := mul_one _
    have hsum_bound :
        (∑ ν ∈ multiIdx N 8, Rs ν * (θ * ∏ r : Fin N, (α r) ^ (ν r)).re) ≤
          ∑ ν ∈ multiIdx N 8, |Rs ν| := by
      refine Finset.sum_le_sum fun ν _ => ?_
      have hunit : ‖θ * ∏ r : Fin N, (α r) ^ (ν r)‖ = 1 := by
        rw [norm_mul, hθ_norm, one_mul, norm_prod]
        refine Finset.prod_eq_one fun r _ => by rw [norm_pow, hα r, one_pow]
      have habs : |(θ * ∏ r : Fin N, (α r) ^ (ν r)).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans_eq hunit
      calc Rs ν * (θ * ∏ r : Fin N, (α r) ^ (ν r)).re
          ≤ |Rs ν * (θ * ∏ r : Fin N, (α r) ^ (ν r)).re| := le_abs_self _
        _ = |Rs ν| * |(θ * ∏ r : Fin N, (α r) ^ (ν r)).re| := abs_mul _ _
        _ ≤ |Rs ν| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
        _ = |Rs ν| := mul_one _
    linarith

/-- Uniform angle-free Laurent SOS bound on `‖taylorCoeff (genAtomicInner lam α) 8‖` across all
`α ∈ 𝕋^N`. -/
theorem genAtomicInner_eighth_le_of_laurent_sos
    {N m rp rm : ℕ} (κ : Fin m → Fin N → ℕ)
    (hκ : ∀ i : Fin m, ∑ r : Fin N, κ i r = 4)
    (lam : Fin N → ℝ)
    (Lp : Fin m → Fin rp → ℝ) (Lm : Fin m → Fin rm → ℝ)
    (α : Fin N → ℂ) (hα : ∀ r : Fin N, ‖α r‖ = 1) :
    let Pp : Fin m → Fin m → ℝ := fun i j => ∑ k : Fin rp, Lp i k * Lp j k
    let Pm : Fin m → Fin m → ℝ := fun i j => ∑ k : Fin rm, Lm i k * Lm j k
    let R0 : ℝ := ∑ i : Fin m, 2 * (Pp i i + Pm i i)
    let Rd : (Fin N → ℤ) → ℝ := fun d =>
      ∑ p ∈ (upperPairs m).filter (fun p => canonDiff (fun r => (κ p.1 r : ℤ) - (κ p.2 r : ℤ)) = d),
        2 * (Pp p.1 p.2 + Pm p.1 p.2)
    let Rs : (Fin N → ℕ) → ℝ := fun ν =>
      (∏ j : Fin N, pPoly (ν j) (lam j)) +
        ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => (fun r => κ p.1 r + κ p.2 r) = ν),
          2 * (Pp p.1 p.2 - Pm p.1 p.2)
    ‖taylorCoeff (genAtomicInner lam α) 8‖ ≤
      Real.exp (-(∑ j : Fin N, lam j)) *
        (R0 + 2 * (∑ d ∈ diffVecSet κ, |Rd d|) + (∑ ν ∈ multiIdx N 8, |Rs ν|)) := by
  intro Pp Pm R0 Rd Rs
  rw [taylorCoeff_genAtomicInner lam α hα 8, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left
    (laurent_sos_majorant_le κ hκ Lp Lm (fun ν => ∏ j : Fin N, pPoly (ν j) (lam j)) α hα)
    (Real.exp_pos _).le


/-! ## Ordered gap coordinates `uToLam` and `lamToU` -/

/-- Ordered mass map `λ_j(u) = 1 / 8 + ∑_{k ≤ j} u_k / (N - k)` from nonnegative weighted gaps `u`. -/
noncomputable def uToLam {N : ℕ} (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  (1 / 8 : ℝ) +
    ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ j), u k / ((N - k.1 : ℕ) : ℝ)

lemma uToLam_ge_one_eighth {N : ℕ} {u : Fin N → ℝ} (hu : ∀ k : Fin N, 0 ≤ u k) (j : Fin N) :
    (1 / 8 : ℝ) ≤ uToLam u j := by
  unfold uToLam
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ j), u k / ((N - k.1 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun k _ => div_nonneg (hu k) (Nat.cast_nonneg _)
  linarith

lemma uToLam_monotone {N : ℕ} {u : Fin N → ℝ} (hu : ∀ k : Fin N, 0 ≤ u k) :
    Monotone (uToLam u) := by
  intro j₁ j₂ hj
  unfold uToLam
  have hsub : Finset.univ.filter (fun k : Fin N => k ≤ j₁) ⊆
      Finset.univ.filter (fun k : Fin N => k ≤ j₂) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.trans hj⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin N => u k / ((N - k.1 : ℕ) : ℝ)) hsub
    (fun k _ _ => div_nonneg (hu k) (Nat.cast_nonneg _))
  linarith

lemma uToLam_mono_box {N : ℕ} {a u : Fin N → ℝ} (hau : ∀ k : Fin N, a k ≤ u k) (j : Fin N) :
    uToLam a j ≤ uToLam u j := by
  unfold uToLam
  have hle : ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ j), a k / ((N - k.1 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ j), u k / ((N - k.1 : ℕ) : ℝ) :=
    Finset.sum_le_sum fun k _ => div_le_div_of_nonneg_right (hau k) (Nat.cast_nonneg _)
  linarith

lemma sum_uToLam {N : ℕ} (u : Fin N → ℝ) :
    ∑ j : Fin N, uToLam u j = (N : ℝ) / 8 + ∑ k : Fin N, u k := by
  unfold uToLam
  rw [Finset.sum_add_distrib]
  have hconst : ∑ _j : Fin N, (1 / 8 : ℝ) = (N : ℝ) / 8 := by
    simp [div_eq_mul_inv]
  rw [hconst]
  congr 1
  have hswap :
      (∑ j : Fin N, ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ j),
          u k / ((N - k.1 : ℕ) : ℝ)) =
        ∑ k : Fin N, ∑ _j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j),
          u k / ((N - k.1 : ℕ) : ℝ) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun j : Fin N => k ≤ j)).card = N - k.1 := by
    have hbij : (Finset.univ.filter (fun j : Fin N => k ≤ j)).card = (Finset.Ico k.1 N).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact Finset.mem_Ico.mpr ⟨hj.2, j.2⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm
        rw [Finset.mem_Ico] at hm
        exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  rw [hcard]
  have hne : ((N - k.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt k.2)
  exact mul_div_cancel₀ (u k) hne

/-- Inverse map from nondecreasing masses `1 / 8 ≤ λ_0 ≤ ... ≤ λ_{N-1}` to nonnegative gaps `u`. -/
noncomputable def lamToU {N : ℕ} (lam : Fin N → ℝ) (k : Fin N) : ℝ :=
  ((N - k.1 : ℕ) : ℝ) *
    (lam k - if h : 0 < k.1 then lam ⟨k.1 - 1, lt_trans (Nat.sub_lt h Nat.one_pos) k.2⟩ else (1 / 8 : ℝ))

lemma lamToU_nonneg {N : ℕ} {lam : Fin N → ℝ}
    (hge : ∀ j : Fin N, (1 / 8 : ℝ) ≤ lam j) (hmono : Monotone lam) (k : Fin N) :
    0 ≤ lamToU lam k := by
  unfold lamToU
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  by_cases hk : 0 < k.1
  · simp only [hk, ↓reduceDIte]
    have hle : (⟨k.1 - 1, lt_trans (Nat.sub_lt hk Nat.one_pos) k.2⟩ : Fin N) ≤ k := by
      change k.1 - 1 ≤ k.1; omega
    linarith [hmono hle]
  · simp only [hk, ↓reduceDIte]
    linarith [hge k]

lemma uToLam_lamToU {N : ℕ} (lam : Fin N → ℝ) :
    uToLam (lamToU lam) = lam := by
  funext j
  unfold uToLam lamToU
  have hterm : ∀ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ j),
      (((N - k.1 : ℕ) : ℝ) *
        (lam k - if h : 0 < k.1 then lam ⟨k.1 - 1, lt_trans (Nat.sub_lt h Nat.one_pos) k.2⟩ else (1 / 8 : ℝ))) /
        ((N - k.1 : ℕ) : ℝ) =
      (lam k - if h : 0 < k.1 then lam ⟨k.1 - 1, lt_trans (Nat.sub_lt h Nat.one_pos) k.2⟩ else (1 / 8 : ℝ)) := by
    intro k _
    have hne : ((N - k.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt k.2)
    exact mul_div_cancel_left₀ _ hne
  rw [Finset.sum_congr rfl hterm]
  have hbij :
      (∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ j),
        (lam k - if h : 0 < k.1 then lam ⟨k.1 - 1, lt_trans (Nat.sub_lt h Nat.one_pos) k.2⟩ else (1 / 8 : ℝ))) =
      ∑ m ∈ Finset.range (j.1 + 1),
        ((if hm : m < N then lam ⟨m, hm⟩ else 0) -
         (if h0 : 0 < m then (if hm1 : m - 1 < N then lam ⟨m - 1, hm1⟩ else 0) else (1 / 8 : ℝ))) := by
    refine Finset.sum_bij (fun k _ => k.1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2)
    · intro a _ b _ h; exact Fin.ext h
    · intro m hm
      have hm_le : m ≤ j.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hm_lt : m < N := lt_of_le_of_lt hm_le j.2
      exact ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_le⟩, rfl⟩
    · intro k _
      simp only [k.2, ↓reduceDIte]
      by_cases hk0 : 0 < k.1
      · have hk1 : k.1 - 1 < N := lt_trans (Nat.sub_lt hk0 Nat.one_pos) k.2
        simp [hk0, hk1]
      · simp [hk0]
  rw [hbij]
  have htel : ∀ (n : ℕ) (hn : n < N),
      (1 / 8 : ℝ) + ∑ m ∈ Finset.range (n + 1),
        ((if hm : m < N then lam ⟨m, hm⟩ else 0) -
         (if h0 : 0 < m then (if hm1 : m - 1 < N then lam ⟨m - 1, hm1⟩ else 0) else (1 / 8 : ℝ))) =
      lam ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero =>
      intro hn
      rw [Finset.sum_range_one]
      simp [hn]
    | succ n ih =>
      intro hn
      have hn' : n < N := lt_trans (Nat.lt_succ_self n) hn
      rw [Finset.sum_range_succ, ← add_assoc, ih hn']
      simp [hn, hn']
  exact htel j.1 j.2

/-! ## Section 6.1: Second Derivative in a Gap Coordinate and Fixed-Point `B_2` Checker -/

/-- Exact twice-differentiability and `B_2` polynomial-completion bound along a single gap coordinate
`s ↦ uToLam (Function.update u₀ j₀ s)`, uniform across all `α ∈ 𝕋^N`. -/
theorem gap_slice_hasDerivAt_and_second_deriv_le
    {N : ℕ} (u₀ : Fin N → ℝ) (hu₀ : ∀ k : Fin N, 0 ≤ u₀ k)
    (j₀ : Fin N) (α : Fin N → ℂ) (hα : ∀ r : Fin N, ‖α r‖ = 1) :
    ∃ (φ₁ φ₂ : ℝ → ℂ),
      let φ : ℝ → ℂ := fun s =>
        taylorCoeff (genAtomicInner (uToLam (Function.update u₀ j₀ s)) α) 8
      let uBase : Fin N → ℝ := Function.update u₀ j₀ 0
      let x₀ : ℝ := ((N - j₀.1 : ℕ) : ℝ) * uToLam uBase j₀
      (∀ s : ℝ, HasDerivAt φ (φ₁ s) s) ∧
      (∀ s : ℝ, HasDerivAt φ₁ (φ₂ s) s) ∧
      (∀ (s : ℝ) {rk : ℕ} (L M : Fin rk → Fin 9 → ℝ),
        ‖φ₂ s‖ ≤
          (∑ idx : Fin rk, ∑ i : Fin 9, ((L idx i) ^ 2 + (M idx i) ^ 2)) +
            Real.sqrt (∑ k ∈ Finset.range 9,
              (Real.exp (-(x₀ + s)) * dPoly 2 k (x₀ + s) - sqDiffCoeff L M k) ^ 2)) := by
  let uBase : Fin N → ℝ := Function.update u₀ j₀ 0
  have huBase_nn : ∀ k : Fin N, 0 ≤ uBase k := by
    intro k; dsimp [uBase]
    by_cases hk : k = j₀
    · subst hk; simp
    · rw [Function.update_of_ne hk]; exact hu₀ k
  let mj : ℝ := ((N - j₀.1 : ℕ) : ℝ)
  have hmj_pos : 0 < mj := Nat.cast_pos.mpr (Nat.sub_pos_of_lt j₀.2)
  let x₀ : ℝ := mj * uToLam uBase j₀
  let S_ge : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => j₀ ≤ r)
  let S_lt : Finset (Fin N) := Finset.univ.filter (fun r : Fin N => r < j₀)
  have hcard_ge : S_ge.card = N - j₀.1 := by
    have hbij : S_ge.card = (Finset.Ico j₀.1 N).card := by
      refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
      · intro a _ b _ h; exact Fin.ext h
      · intro m hm
        rw [Finset.mem_Ico] at hm
        exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.1⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  let H : ℂ → ℂ := fun z =>
    (1 / (mj : ℂ)) * ∑ r ∈ S_ge, ((1 + α r * z) / (1 - α r * z))
  let gExp : ℂ → ℂ := fun z =>
    (∑ r ∈ S_lt, (uToLam uBase r : ℂ) * ((1 + α r * z) / (1 - α r * z))) +
    (∑ r ∈ S_ge, ((uToLam uBase r - uToLam uBase j₀ : ℝ) : ℂ) * ((1 + α r * z) / (1 - α r * z)))
  let g : ℂ → ℂ := fun z => Complex.exp (-gExp z)
  have hker_diff : ∀ r : Fin N,
      DifferentiableOn ℂ (fun z => (1 + α r * z) / (1 - α r * z)) (Metric.ball 0 1) := by
    intro r
    refine ((differentiableOn_const (1 : ℂ)).add ((differentiableOn_const _).mul differentiableOn_id)).div
      ((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const _).mul differentiableOn_id)) ?_
    intro z hz
    apply one_sub_ne_zero_of_mem_ball
    rw [Metric.mem_ball, dist_zero_right, norm_mul, hα r, one_mul]
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have hker_re_pos : ∀ (r : Fin N) (z : ℂ), z ∈ Metric.ball 0 1 →
      0 < ((1 + α r * z) / (1 - α r * z)).re := by
    intro r z hz
    let w : ℂ := α r * z
    have hw_lt : ‖w‖ < 1 := by
      rw [norm_mul, hα r, one_mul]; simpa [Metric.mem_ball, dist_zero_right] using hz
    have hden_pos : 0 < Complex.normSq (1 - w) :=
      Complex.normSq_pos.mpr (one_sub_ne_zero_of_mem_ball (by simpa [Metric.mem_ball, dist_zero_right] using hw_lt))
    change 0 < ((1 + w) / (1 - w)).re
    rw [Complex.div_re, ← add_div]
    have hnum : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.one_re,
        Complex.add_im, Complex.sub_im, Complex.one_im]
      ring
    rw [hnum]
    exact div_pos (by nlinarith [norm_nonneg w]) hden_pos
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) :=
    (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun r _ => hker_diff r)
  have hH0 : H 0 = 1 := by
    dsimp [H]
    simp only [mul_zero, add_zero, sub_zero, div_one, Finset.sum_const, hcard_ge, nsmul_eq_mul,
      mul_one]
    have hmj_c : (mj : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmj_pos.ne'
    change (1 / (mj : ℂ)) * (mj : ℂ) = 1
    exact one_div_mul_cancel hmj_c
  have hH_re : ∀ z ∈ Metric.ball 0 1, 0 < (H z).re := by
    intro z hz
    have hrew : (H z).re = (1 / mj) * ∑ r ∈ S_ge, ((1 + α r * z) / (1 - α r * z)).re := by
      dsimp [H]
      have hc : (1 / (mj : ℂ)) = ((1 / mj : ℝ) : ℂ) := by push_cast; rfl
      rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
    rw [hrew]
    refine mul_pos (one_div_pos.mpr hmj_pos) ?_
    refine Finset.sum_pos (fun r _ => hker_re_pos r z hz)
      ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
    have hgExp_d : DifferentiableOn ℂ gExp (Metric.ball 0 1) :=
      (DifferentiableOn.fun_sum fun r _ => (differentiableOn_const _).mul (hker_diff r)).add
        (DifferentiableOn.fun_sum fun r _ => (differentiableOn_const _).mul (hker_diff r))
    exact hgExp_d.neg.cexp
  have hg_le : ∀ z ∈ Metric.ball 0 1, ‖g z‖ ≤ 1 := by
    intro z hz
    dsimp [g]
    rw [Complex.norm_exp, Complex.neg_re]
    refine Real.exp_le_one_iff.mpr ?_
    have hre_nn : 0 ≤ (gExp z).re := by
      dsimp [gExp]
      rw [Complex.re_sum, Complex.re_sum]
      refine add_nonneg (Finset.sum_nonneg fun r _ => ?_) (Finset.sum_nonneg fun r hr => ?_)
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        exact mul_nonneg (le_trans (by norm_num) (uToLam_ge_one_eighth huBase_nn r))
          (hker_re_pos r z hz).le
      · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hjr : j₀ ≤ r := (Finset.mem_filter.mp hr).2
        have hmono := uToLam_monotone huBase_nn hjr
        exact mul_nonneg (sub_nonneg.mpr hmono) (hker_re_pos r z hz).le
    linarith
  -- Factorization: `genAtomicInner (uToLam (update u₀ j₀ s)) α z = exp(-(x₀ + s) H z) * g z`
  have hfactor : ∀ (s : ℝ) (z : ℂ),
      genAtomicInner (uToLam (Function.update u₀ j₀ s)) α z =
        Complex.exp (-((x₀ + s : ℝ) : ℂ) * H z) * g z := by
    intro s z
    have hlam_s : ∀ r : Fin N,
        uToLam (Function.update u₀ j₀ s) r =
          if j₀ ≤ r then uToLam uBase r + s / mj else uToLam uBase r := by
      intro r
      unfold uToLam
      by_cases hjr : j₀ ≤ r
      · rw [ite_eq_left_iff.mpr (fun h => (h hjr).elim)]
        have hmem : j₀ ∈ Finset.univ.filter (fun k : Fin N => k ≤ r) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr⟩
        rw [← Finset.add_sum_erase _ _ hmem]
        have hbase_split :
            ∑ k ∈ Finset.univ.filter (fun k : Fin N => k ≤ r), uBase k / ((N - k.1 : ℕ) : ℝ) =
              0 + ∑ k ∈ (Finset.univ.filter (fun k : Fin N => k ≤ r)).erase j₀,
                uBase k / ((N - k.1 : ℕ) : ℝ) := by
          rw [← Finset.add_sum_erase _ _ hmem]
          simp [uBase]
        rw [hbase_split]
        have herase_eq :
            ∑ k ∈ (Finset.univ.filter (fun k : Fin N => k ≤ r)).erase j₀,
                Function.update u₀ j₀ s k / ((N - k.1 : ℕ) : ℝ) =
              ∑ k ∈ (Finset.univ.filter (fun k : Fin N => k ≤ r)).erase j₀,
                uBase k / ((N - k.1 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : k ≠ j₀ := Finset.ne_of_mem_erase hk
          simp [uBase, hne]
        rw [herase_eq]
        simp [mj]
        ring
      · rw [ite_eq_right_iff.mpr (fun h => (hjr h).elim)]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkr : k ≤ r := (Finset.mem_filter.mp hk).2
        have hne : k ≠ j₀ := fun heq => hjr (heq ▸ hkr)
        simp [uBase, hne]
    dsimp [genAtomicInner, genAtomicHerglotz, g]
    rw [← Complex.exp_add]
    congr 1
    simp_rw [hlam_s]
    have hdisj : Disjoint S_lt S_ge := by
      rw [Finset.disjoint_left]
      intro r h1 h2
      exact not_le_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : S_lt ∪ S_ge = Finset.univ := by
      ext r
      simp only [S_lt, S_ge, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact lt_or_ge r j₀
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
    have hlt_eq :
        (∑ r ∈ S_lt, ((if j₀ ≤ r then uToLam uBase r + s / mj else uToLam uBase r : ℝ) : ℂ) *
            ((1 + α r * z) / (1 - α r * z))) =
          ∑ r ∈ S_lt, (uToLam uBase r : ℂ) * ((1 + α r * z) / (1 - α r * z)) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hnot : ¬ j₀ ≤ r := not_le_of_gt (Finset.mem_filter.mp hr).2
      simp [hnot]
    have hge_eq :
        (∑ r ∈ S_ge, ((if j₀ ≤ r then uToLam uBase r + s / mj else uToLam uBase r : ℝ) : ℂ) *
            ((1 + α r * z) / (1 - α r * z))) =
          ((x₀ + s : ℝ) : ℂ) * H z +
            ∑ r ∈ S_ge, ((uToLam uBase r - uToLam uBase j₀ : ℝ) : ℂ) *
              ((1 + α r * z) / (1 - α r * z)) := by
      dsimp [H, x₀]
      have hmj_ne : (mj : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmj_pos.ne'
      rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hjr : j₀ ≤ r := (Finset.mem_filter.mp hr).2
      simp only [hjr, ↓reduceIte]
      push_cast
      field_simp [hmj_ne]
      ring
    rw [hlt_eq, hge_eq]
    dsimp [gExp]
    ring
  -- Express `taylorCoeff ((-H)^l * exp(-x H) * g) 8` as a 9-term finite sum in `x`!
  have hH0' : H 0 = ((1 : ℝ) : ℂ) := by simpa using hH0
  obtain ⟨hω_diff, hω0, hω_lt⟩ := cayleyOfHerglotz_props zero_lt_one hH_diff hH0' hH_re
  let ω := cayleyOfHerglotz 1 H
  let C : ℕ → ℂ := fun k => taylorCoeff (fun z => (ω z) ^ k * g z) 8
  have htc_l : ∀ (l : ℕ) (x : ℝ),
      taylorCoeff (fun z => (-H z) ^ l * Complex.exp (-(x : ℂ) * H z) * g z) 8 =
        ∑ k ∈ Finset.range 9, ((Real.exp (-x) * dPoly l k x : ℝ) : ℂ) * C k := by
    intro l x
    have heq_ball :
        Set.EqOn (fun z => (-H z) ^ l * Complex.exp (-(x : ℂ) * H z) * g z)
          (fun z => ((Real.exp (-x) : ℂ) * laguerreGen l x (ω z)) * g z) (Metric.ball 0 1) := by
      intro z hz
      have hden : H z + 1 ≠ 0 := by
        intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith [hH_re z hz]
      dsimp [ω, cayleyOfHerglotz, laguerreGen]
      have h1 : 1 - (H z - 1) / (H z + 1) = (2 : ℂ) / (H z + 1) := by field_simp [hden]; ring
      have h2 : -(1 + (H z - 1) / (H z + 1)) / (1 - (H z - 1) / (H z + 1)) = -H z := by
        rw [h1]; field_simp [hden]; ring
      have h3 : -((2 * x : ℝ) : ℂ) * ((H z - 1) / (H z + 1)) / (1 - (H z - 1) / (H z + 1)) =
          -(x : ℂ) * H z + (x : ℂ) := by
        rw [h1]; push_cast; field_simp [hden]; ring
      rw [h2, h3, Complex.ofReal_exp, Complex.ofReal_neg]
      exact (calc
        Complex.exp (-(x : ℂ)) * ((-H z) ^ l * Complex.exp (-(x : ℂ) * H z + (x : ℂ))) * g z
            = (-H z) ^ l * (Complex.exp (-(x : ℂ)) * Complex.exp (-(x : ℂ) * H z + (x : ℂ))) * g z := by ring
        _ = (-H z) ^ l * Complex.exp (-(x : ℂ) + (-(x : ℂ) * H z + (x : ℂ))) * g z := by
              rw [← Complex.exp_add]
        _ = (-H z) ^ l * Complex.exp (-(x : ℂ) * H z) * g z := by congr 3; ring).symm
    rw [taylorCoeff_eq_of_eqOn_ball heq_ball 8]
    let Fl : ℂ → ℂ := fun w => (Real.exp (-x) : ℂ) * laguerreGen l x w
    have hFl_d : DifferentiableOn ℂ Fl (Metric.ball 0 1) :=
      (differentiableOn_const _).mul (differentiableOn_laguerreGen l x)
    have hcomp := taylorCoeff_comp_eq_trunc hFl_d hω_diff hω0 hω_lt hg_diff hg_le 8
    change taylorCoeff (fun z => Fl (ω z) * g z) 8 = _
    rw [hcomp]
    have hdist : (fun z : ℂ => (∑ k ∈ Finset.range 9, taylorCoeff Fl k * (ω z) ^ k) * g z) =
        fun z : ℂ => ∑ k ∈ Finset.range 9, taylorCoeff Fl k * ((ω z) ^ k * g z) := by
      funext z; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    have hterm_d : ∀ k ∈ Finset.range 9,
        DifferentiableOn ℂ (fun z => taylorCoeff Fl k * ((ω z) ^ k * g z)) (Metric.ball 0 1) :=
      fun k _ => (differentiableOn_const _).mul ((hω_diff.pow k).mul hg_diff)
    change taylorCoeff (fun z => (∑ k ∈ Finset.range 9, taylorCoeff Fl k * (ω z) ^ k) * g z) 8 = _
    rw [hdist, taylorCoeff_finset_sum_of_ball _ zero_lt_one hterm_d 8]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [taylorCoeff_const_mul_of_ball _ zero_lt_one (show DifferentiableOn ℂ (fun z => ω z ^ k * g z) (Metric.ball 0 1) from (hω_diff.pow k).mul hg_diff) 8]
    dsimp [Fl, C]
    rw [taylorCoeff_const_mul_of_ball _ zero_lt_one (differentiableOn_laguerreGen l x) k,
      taylorCoeff_laguerreGen l k x]
    push_cast; rfl
  let ψ : ℕ → ℝ → ℂ := fun l s =>
    ∑ k ∈ Finset.range 9, ((Real.exp (-(x₀ + s)) * dPoly l k (x₀ + s) : ℝ) : ℂ) * C k
  have hψ_deriv : ∀ (l : ℕ) (s : ℝ), HasDerivAt (ψ l) (ψ (l + 1) s) s := by
    intro l s
    have hfun : ψ l = ∑ k ∈ Finset.range 9,
        fun t : ℝ => ((Real.exp (-(x₀ + t)) * dPoly l k (x₀ + t) : ℝ) : ℂ) * C k := by
      funext t; simp [ψ]
    rw [hfun]
    refine HasDerivAt.sum fun k _ => ?_
    have hreal : HasDerivAt (fun t : ℝ => Real.exp (-(x₀ + t)) * dPoly l k (x₀ + t))
        (Real.exp (-(x₀ + s)) * dPoly (l + 1) k (x₀ + s)) s := by
      have h1 : HasDerivAt ((fun u => Real.exp (-u) * dPoly l k u) ∘ (fun t => x₀ + t))
          ((Real.exp (-(x₀ + s)) * dPoly (l + 1) k (x₀ + s)) * (0 + 1)) s :=
        HasDerivAt.comp s (hasDerivAt_exp_neg_mul_dPoly l k (x₀ + s))
          ((hasDerivAt_const s x₀).add (hasDerivAt_id s))
      exact h1.congr_deriv (by ring)
    exact (hreal.ofReal_comp.mul_const (C k)).congr_deriv (by simp)
  refine ⟨ψ 1, ψ 2, ?_, hψ_deriv 1, ?_⟩
  · intro s
    have hφ_eq : (fun t : ℝ => taylorCoeff (genAtomicInner (uToLam (Function.update u₀ j₀ t)) α) 8) = ψ 0 := by
      funext t
      have hf_t : genAtomicInner (uToLam (Function.update u₀ j₀ t)) α =
          fun z => (-H z) ^ 0 * Complex.exp (-((x₀ + t : ℝ) : ℂ) * H z) * g z := by
        funext z; rw [hfactor t z]; simp
      rw [hf_t, htc_l 0 (x₀ + t)]
    rw [hφ_eq]
    exact hψ_deriv 0 s
  · intro s rk L M
    have hψ2_eq : ψ 2 s =
        taylorCoeff (fun z => (-H z) ^ 2 * Complex.exp (-((x₀ + s : ℝ) : ℂ) * H z) * g z) 8 :=
      (htc_l 2 (x₀ + s)).symm
    rw [hψ2_eq]
    exact herglotz_deriv_mul_eighth_poly_comp_le (x₀ + s) 2 hH_diff hH0 hH_re hg_diff hg_le L M


/-! ## Fixed-point `2^{-30}` `B_2` interval certificate checker and tail bound -/

/-- Value of the rank-`rk` polynomial-completion majorant for `B_2(x)`. -/
noncomputable def b2PolyCompVal (x : ℝ) {rk : ℕ} (L M : Fin rk → Fin 9 → ℝ) : ℝ :=
  (∑ idx : Fin rk, ∑ i : Fin 9, ((L idx i) ^ 2 + (M idx i) ^ 2)) +
    Real.sqrt (∑ k ∈ Finset.range 9, (Real.exp (-x) * dPoly 2 k x - sqDiffCoeff L M k) ^ 2)

/-- Predicate asserting that `M` is a certified polynomial-completion upper bound on `B_2(x)`. -/
def B2UpperAt (x M : ℝ) : Prop :=
  ∃ (rk : ℕ) (L K : Fin rk → Fin 9 → ℝ), b2PolyCompVal x L K ≤ M

lemma B2UpperAt.mono {x M₁ M₂ : ℝ} (h : B2UpperAt x M₁) (hle : M₁ ≤ M₂) : B2UpperAt x M₂ := by
  rcases h with ⟨rk, L, K, hLK⟩
  exact ⟨rk, L, K, hLK.trans hle⟩

private lemma sqrt_sum_add_sq_le_range9 (u v : ℕ → ℝ) :
    Real.sqrt (∑ i ∈ Finset.range 9, (u i + v i) ^ 2) ≤
      Real.sqrt (∑ i ∈ Finset.range 9, (u i) ^ 2) + Real.sqrt (∑ i ∈ Finset.range 9, (v i) ^ 2) := by
  let A : ℝ := ∑ i ∈ Finset.range 9, (u i) ^ 2
  let B : ℝ := ∑ i ∈ Finset.range 9, (v i) ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcross : ∑ i ∈ Finset.range 9, u i * v i ≤ Real.sqrt A * Real.sqrt B := by
    by_cases hAB : Real.sqrt A * Real.sqrt B = 0
    · rcases mul_eq_zero.mp hAB with hA0 | hB0
      · have hA_eq0 : A = 0 := by have := congrArg (· ^ 2) hA0; simpa [Real.sq_sqrt hA] using this
        have hu0 : ∀ i ∈ Finset.range 9, u i = 0 := fun i hi => by
          have hle := Finset.single_le_sum (fun k _ => sq_nonneg (u k)) hi
          nlinarith [sq_nonneg (u i)]
        rw [hAB, Finset.sum_eq_zero fun i hi => by rw [hu0 i hi, zero_mul]]
      · have hB_eq0 : B = 0 := by have := congrArg (· ^ 2) hB0; simpa [Real.sq_sqrt hB] using this
        have hv0 : ∀ i ∈ Finset.range 9, v i = 0 := fun i hi => by
          have hle := Finset.single_le_sum (fun k _ => sq_nonneg (v k)) hi
          nlinarith [sq_nonneg (v i)]
        rw [hAB, Finset.sum_eq_zero fun i hi => by rw [hv0 i hi, mul_zero]]
    · have hAB_pos : 0 < Real.sqrt A * Real.sqrt B :=
        lt_of_le_of_ne (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Ne.symm hAB)
      have hsum_sq : 0 ≤ ∑ i ∈ Finset.range 9, (u i * Real.sqrt B - v i * Real.sqrt A) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp :
          (∑ i ∈ Finset.range 9, (u i * Real.sqrt B - v i * Real.sqrt A) ^ 2) =
            (Real.sqrt B) ^ 2 * A + (Real.sqrt A) ^ 2 * B -
              2 * (Real.sqrt A * Real.sqrt B) * (∑ i ∈ Finset.range 9, u i * v i) := by
        dsimp [A, B]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, Real.sq_sqrt hA, Real.sq_sqrt hB] at hsum_sq
      have h2AB : A * B = (Real.sqrt A * Real.sqrt B) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
      have hlin : 2 * (Real.sqrt A * Real.sqrt B) * (∑ i ∈ Finset.range 9, u i * v i) ≤
          2 * (Real.sqrt A * Real.sqrt B) * (Real.sqrt A * Real.sqrt B) := by nlinarith
      exact le_of_mul_le_mul_left hlin (by positivity)
  have hsq_le : (∑ i ∈ Finset.range 9, (u i + v i) ^ 2) ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    have hlhs : (∑ i ∈ Finset.range 9, (u i + v i) ^ 2) = A + B + 2 * (∑ i ∈ Finset.range 9, u i * v i) := by
      dsimp [A, B]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hrhs : (Real.sqrt A + Real.sqrt B) ^ 2 = A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
      rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
    linarith
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B))]
  exact Real.sqrt_le_sqrt hsq_le

/-- Lipschitz interval transfer of `b2PolyCompVal` from midpoint `(a + b) / 2` to `[a, b]` using
`bL2Sq_antitone 3 8`. -/
lemma b2PolyCompVal_interval_le
    {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b) {rk : ℕ} (L M : Fin rk → Fin 9 → ℝ) :
    b2PolyCompVal x L M ≤
      b2PolyCompVal ((a + b) / 2) L M + ((b - a) / 2) * Real.sqrt (bL2Sq 3 8 a) := by
  let x₀ : ℝ := (a + b) / 2
  let u : ℕ → ℝ := fun k => Real.exp (-x₀) * dPoly 2 k x₀ - sqDiffCoeff L M k
  let v : ℕ → ℝ := fun k => Real.exp (-x) * dPoly 2 k x - Real.exp (-x₀) * dPoly 2 k x₀
  have huv : ∀ k : ℕ, Real.exp (-x) * dPoly 2 k x - sqDiffCoeff L M k = u k + v k :=
    fun k => by dsimp [u, v]; ring
  have htri :
      Real.sqrt (∑ k ∈ Finset.range 9, (Real.exp (-x) * dPoly 2 k x - sqDiffCoeff L M k) ^ 2) ≤
        Real.sqrt (∑ k ∈ Finset.range 9, (u k) ^ 2) +
          Real.sqrt (∑ k ∈ Finset.range 9, (v k) ^ 2) := by
    simp_rw [huv]
    exact sqrt_sum_add_sq_le_range9 u v
  have hlip : Real.sqrt (∑ k ∈ Finset.range 9, (v k) ^ 2) ≤ ((b - a) / 2) * Real.sqrt (bL2Sq 3 8 a) := by
    let V : ℝ := ∑ k ∈ Finset.range 9, (v k) ^ 2
    have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb3_nn : 0 ≤ bL2Sq 3 8 a := by unfold bL2Sq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hV0 : V = 0
    · change Real.sqrt V ≤ _
      rw [hV0, Real.sqrt_zero]
      exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    · have hV_pos : 0 < V := lt_of_le_of_ne hV_nn (Ne.symm hV0)
      have hxx0 : x ≠ x₀ := by
        intro heq; apply hV0; dsimp [V, v]; rw [heq]; simp
      let lo : ℝ := min x x₀
      let hi : ℝ := max x x₀
      have hlo_lt_hi : lo < hi := min_lt_max.mpr hxx0
      have ha_le_lo : a ≤ lo := le_min hax (by dsimp [x₀]; linarith)
      let ψ : ℝ → ℝ := fun y => ∑ k ∈ Finset.range 9, v k * (Real.exp (-y) * dPoly 2 k y)
      have hψ_d : ∀ y : ℝ, HasDerivAt ψ
          (∑ k ∈ Finset.range 9, v k * (Real.exp (-y) * dPoly 3 k y)) y := by
        intro y
        have hfun : ψ = ∑ k ∈ Finset.range 9, fun t : ℝ => v k * (Real.exp (-t) * dPoly 2 k t) := by
          funext t; simp [ψ]
        rw [hfun]
        exact HasDerivAt.sum fun k _ => (hasDerivAt_exp_neg_mul_dPoly 2 k y).const_mul (v k)
      obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope ψ _ hlo_lt_hi
        (Differentiable.continuous fun y => (hψ_d y).differentiableAt).continuousOn
        (fun y _ => hψ_d y)
      have hdiff_abs : |ψ hi - ψ lo| = V := by
        have hsub_xx0 : ψ x - ψ x₀ = V := by
          dsimp [ψ, V, v]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rcases lt_or_gt_of_ne hxx0 with hlt | hgt
        · rw [show lo = x from min_eq_left hlt.le, show hi = x₀ from max_eq_right hlt.le,
            show ψ x₀ - ψ x = -(ψ x - ψ x₀) by ring, hsub_xx0, abs_neg, abs_of_pos hV_pos]
        · rw [show lo = x₀ from min_eq_right hgt.le, show hi = x from max_eq_left hgt.le,
            hsub_xx0, abs_of_pos hV_pos]
      have hslope_eq : V = (hi - lo) * |∑ k ∈ Finset.range 9, v k * (Real.exp (-ξ) * dPoly 3 k ξ)| := by
        have hne : hi - lo ≠ 0 := sub_ne_zero.mpr hlo_lt_hi.ne'
        have hmvt : (∑ k ∈ Finset.range 9, v k * (Real.exp (-ξ) * dPoly 3 k ξ)) * (hi - lo) =
            ψ hi - ψ lo := (eq_div_iff hne).mp hξ_eq
        have habs := congrArg abs hmvt
        rw [abs_mul, abs_of_pos (sub_pos.mpr hlo_lt_hi), hdiff_abs, mul_comm] at habs
        exact habs.symm
      let W : ℝ := bL2Sq 3 8 ξ
      have hW_le : W ≤ bL2Sq 3 8 a := bL2Sq_antitone 3 8 (ha_le_lo.trans hξ_mem.1.le)
      have hcs : |∑ k ∈ Finset.range 9, v k * (Real.exp (-ξ) * dPoly 3 k ξ)| ≤
          Real.sqrt V * Real.sqrt (bL2Sq 3 8 a) := by
        by_cases hB0 : bL2Sq 3 8 a = 0
        · have hW0 : W = 0 := le_antisymm (hW_le.trans hB0.le) (by unfold W bL2Sq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hw0 : ∀ k ∈ Finset.range 9, Real.exp (-ξ) * dPoly 3 k ξ = 0 := fun k hk => by
            have hle := Finset.single_le_sum (fun j _ => sq_nonneg (Real.exp (-ξ) * dPoly 3 j ξ)) hk
            change _ ≤ W at hle
            nlinarith [sq_nonneg (Real.exp (-ξ) * dPoly 3 k ξ)]
          rw [hB0, Real.sqrt_zero, mul_zero,
            Finset.sum_eq_zero fun k hk => by rw [hw0 k hk, mul_zero], abs_zero]
        · have hB_pos : 0 < bL2Sq 3 8 a := lt_of_le_of_ne hb3_nn (Ne.symm hB0)
          let sV := Real.sqrt V
          let sB := Real.sqrt (bL2Sq 3 8 a)
          have hsV : 0 < sV := Real.sqrt_pos.mpr hV_pos
          have hsB : 0 < sB := Real.sqrt_pos.mpr hB_pos
          calc
            |∑ k ∈ Finset.range 9, v k * (Real.exp (-ξ) * dPoly 3 k ξ)|
                ≤ ∑ k ∈ Finset.range 9, |v k| * |Real.exp (-ξ) * dPoly 3 k ξ| := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
                  refine Finset.sum_congr rfl fun k _ => abs_mul _ _
            _ ≤ ∑ k ∈ Finset.range 9,
                  ((sB / (2 * sV)) * (v k) ^ 2 + (sV / (2 * sB)) * (Real.exp (-ξ) * dPoly 3 k ξ) ^ 2) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  let a1 := |v k|
                  let b1 := |Real.exp (-ξ) * dPoly 3 k ξ|
                  have hsq : 0 ≤ (sB * a1 - sV * b1) ^ 2 / (2 * sV * sB) :=
                    div_nonneg (sq_nonneg _) (by positivity)
                  have hdiff :
                      ((sB / (2 * sV)) * (v k) ^ 2 + (sV / (2 * sB)) * (Real.exp (-ξ) * dPoly 3 k ξ) ^ 2) -
                        a1 * b1 =
                      (sB * a1 - sV * b1) ^ 2 / (2 * sV * sB) := by
                    rw [← sq_abs (v k), ← sq_abs (Real.exp (-ξ) * dPoly 3 k ξ)]
                    dsimp [a1, b1]
                    have hne : 2 * sV * sB ≠ 0 := by positivity
                    rw [eq_div_iff hne]
                    calc
                      (((sB / (2 * sV)) * a1 ^ 2 + (sV / (2 * sB)) * b1 ^ 2) - a1 * b1) * (2 * sV * sB)
                          = ((sB / (2 * sV)) * (2 * sV)) * sB * a1 ^ 2 +
                              ((sV / (2 * sB)) * (2 * sB)) * sV * b1 ^ 2 -
                              2 * sV * sB * a1 * b1 := by ring
                      _ = (sB * a1 - sV * b1) ^ 2 := by
                            rw [div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsV.ne'),
                              div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hsB.ne')]
                            ring
                  linarith
            _ = (sB / (2 * sV)) * V + (sV / (2 * sB)) * W := by
                  dsimp [V, W, bL2Sq]
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ ≤ (sB / (2 * sV)) * V + (sV / (2 * sB)) * bL2Sq 3 8 a :=
                  add_le_add le_rfl (mul_le_mul_of_nonneg_left hW_le (by positivity))
            _ = sV * sB := by
                  have hV_sq : V = sV ^ 2 := (Real.sq_sqrt hV_nn).symm
                  have hB_sq : bL2Sq 3 8 a = sB ^ 2 := (Real.sq_sqrt hb3_nn).symm
                  rw [hV_sq, hB_sq]
                  field_simp [hsV.ne', hsB.ne']
                  ring
      have hlen_le : hi - lo ≤ (b - a) / 2 := by
        dsimp [hi, lo, x₀]
        rcases le_total x ((a + b) / 2) with h1 | h1
        · rw [max_eq_right h1, min_eq_left h1]; linarith
        · rw [max_eq_left h1, min_eq_right h1]; linarith
      have hV_bound : V ≤ ((b - a) / 2) * (Real.sqrt V * Real.sqrt (bL2Sq 3 8 a)) :=
        hslope_eq.trans_le (mul_le_mul hlen_le hcs (abs_nonneg _) (by linarith))
      have hsV_pos : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV_pos
      have hmul : Real.sqrt V * Real.sqrt V ≤ Real.sqrt V * (((b - a) / 2) * Real.sqrt (bL2Sq 3 8 a)) := by
        rw [Real.mul_self_sqrt hV_nn]; linarith
      exact le_of_mul_le_mul_left hmul hsV_pos
  unfold b2PolyCompVal
  linarith

/-- Pure-kernel `2^{-30}` verification of the `B_2` tail bound `≤ 951100 / 1000000` for all `x ≥ 4`. -/
lemma b2_tail_four_check :
    (1000000000000 : ℤ) * (powHi30 2048 : ℤ) *
      sumRange9 (fun k => (dInt8 2 k 1024) ^ 2) ≤
    (951100 : ℤ) ^ 2 * (fpScale30 : ℤ) * pDenom8 ^ 2 := by
  decide

theorem b2UpperAt_of_ge_four {x : ℝ} (hx : 4 ≤ x) :
    B2UpperAt x (951100 / 1000000) := by
  refine ⟨0, Fin.elim0, Fin.elim0, ?_⟩
  unfold b2PolyCompVal
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, sqDiffCoeff, sub_zero]
  have hle_b : (∑ k ∈ Finset.range 9, (Real.exp (-x) * dPoly 2 k x) ^ 2) ≤ bL2Sq 2 8 4 :=
    bL2Sq_antitone 2 8 hx
  refine (Real.sqrt_le_sqrt hle_b).trans ?_
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 951100 / 1000000)]
  refine Real.sqrt_le_sqrt ?_
  have hS_pos : (0 : ℝ) < (fpScale30 : ℝ) := by unfold fpScale30; norm_num
  have hb2_eq : (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 * bL2Sq 2 8 4 =
      ((fpScale30 : ℝ) * Real.exp (-(2048 : ℝ) / 256)) *
        (∑ k ∈ Finset.range 9, (dInt8 2 k 1024 : ℝ) ^ 2) := by
    unfold bL2Sq
    have he : Real.exp (-(2048 : ℝ) / 256) = (Real.exp (-4)) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    have hpull : (∑ k ∈ Finset.range 9, (Real.exp (-4) * dPoly 2 k 4) ^ 2) =
        Real.exp (-(2048 : ℝ) / 256) * ∑ k ∈ Finset.range 9, (dPoly 2 k 4) ^ 2 := by
      rw [he, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull]
    have hsum_d : (pDenom8 : ℝ) ^ 2 * (∑ k ∈ Finset.range 9, (dPoly 2 k 4) ^ 2) =
        ∑ k ∈ Finset.range 9, (dInt8 2 k 1024 : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk8 : k ≤ 8 := by have := Finset.mem_range.mp hk; omega
      have h4 : (4 : ℝ) = ((1024 : ℤ) : ℝ) / 256 := by norm_num
      have hd_eq : (pDenom8 : ℝ) * dPoly 2 k 4 = (dInt8 2 k 1024 : ℝ) := by
        rw [h4, ← dInt8_cast 2 hk8]
      calc (pDenom8 : ℝ) ^ 2 * (dPoly 2 k 4) ^ 2 = ((pDenom8 : ℝ) * dPoly 2 k 4) ^ 2 := by ring
        _ = (dInt8 2 k 1024 : ℝ) ^ 2 := by rw [hd_eq]
    calc
      (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 *
          (Real.exp (-(2048 : ℝ) / 256) * ∑ k ∈ Finset.range 9, (dPoly 2 k 4) ^ 2)
          = ((fpScale30 : ℝ) * Real.exp (-(2048 : ℝ) / 256)) *
              ((pDenom8 : ℝ) ^ 2 * ∑ k ∈ Finset.range 9, (dPoly 2 k 4) ^ 2) := by ring
      _ = _ := by rw [hsum_d]
  have hehi : (fpScale30 : ℝ) * Real.exp (-(2048 : ℝ) / 256) ≤ (powHi30 2048 : ℝ) := by
    have h := exp_le_powHi30 (m := 2048) (by norm_num)
    rw [le_div_iff₀ hS_pos] at h
    linarith
  have hcast : (1000000000000 : ℝ) * (powHi30 2048 : ℝ) *
      (∑ k ∈ Finset.range 9, (dInt8 2 k 1024 : ℝ) ^ 2) ≤
      (951100 : ℝ) ^ 2 * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 := by
    have h := (Int.cast_le (R := ℝ)).mpr b2_tail_four_check
    rw [sumRange9_eq] at h
    convert h using 1 <;> (push_cast; ring)
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range 9, (dInt8 2 k 1024 : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hscaled :
      ((fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) * (bL2Sq 2 8 4 * 1000000000000) ≤
      ((fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) * (951100 : ℝ) ^ 2 := by
    calc
      ((fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) * (bL2Sq 2 8 4 * 1000000000000)
          = (1000000000000 : ℝ) * ((fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 * bL2Sq 2 8 4) := by ring
      _ = (1000000000000 : ℝ) *
            (((fpScale30 : ℝ) * Real.exp (-(2048 : ℝ) / 256)) *
              (∑ k ∈ Finset.range 9, (dInt8 2 k 1024 : ℝ) ^ 2)) := by rw [hb2_eq]
      _ ≤ (1000000000000 : ℝ) *
            ((powHi30 2048 : ℝ) * (∑ k ∈ Finset.range 9, (dInt8 2 k 1024 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hehi hsum_nn) (by norm_num)
      _ = (1000000000000 : ℝ) * (powHi30 2048 : ℝ) *
            (∑ k ∈ Finset.range 9, (dInt8 2 k 1024 : ℝ) ^ 2) := by ring
      _ ≤ (951100 : ℝ) ^ 2 * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 := hcast
      _ = ((fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) * (951100 : ℝ) ^ 2 := by ring
  have hfac_pos : (0 : ℝ) < (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 := by
    have : (0 : ℝ) < (pDenom8 : ℝ) := by unfold pDenom8; norm_num
    positivity
  have h1 := le_of_mul_le_mul_left hscaled hfac_pos
  linarith

/-- Dyadic rank-`rk` interval cell `[ka / 128, kb / 128]` for fixed-point `2^{-30}` `B_2` certification. -/
structure B2Cell (rk : ℕ) where
  ka : ℕ
  kb : ℕ
  L : Fin rk → Fin 9 → ℤ
  M : Fin rk → Fin 9 → ℤ
  r1 : ℕ
  r2 : ℕ
  ub6 : ℕ

def checkB2Cell {rk : ℕ} (c : B2Cell rk) : Bool :=
  let mMid : ℕ := c.ka + c.kb
  let elo : ℤ := (powLo30 mMid : ℤ)
  let ehi : ℤ := (powHi30 mMid : ℤ)
  let eInt : ℤ := ∑ s : Fin rk, sumFin9 (fun i => c.L s i * c.L s i + c.M s i * c.M s i)
  let remNumSq : ℤ :=
    sumRange9 fun k =>
      let d2k := dInt8 2 k (mMid : ℤ)
      let dk := dkScaleInt * (∑ s : Fin rk, rank1SqDiffInt (c.L s) (c.M s) k)
      let u1 := elo * d2k - dk
      let u2 := ehi * d2k - dk
      max (u1 * u1) (u2 * u2)
  let ehi2a : ℤ := (powHi30 (4 * c.ka) : ℤ)
  let b3NumSq : ℤ := sumRange9 fun k => (dInt8 3 k (2 * (c.ka : ℤ))) ^ 2
  let lipLhs : ℤ := 1000000000000 * ((c.kb : ℤ) - (c.ka : ℤ)) ^ 2 * ehi2a * b3NumSq
  let lipRhs : ℤ := (c.r2 : ℤ) ^ 2 * 65536 * (fpScale30 : ℤ) * pDenom8 ^ 2
  decide
    (0 < c.ka ∧
      c.ka < c.kb ∧
      c.kb < 4096 ∧
      1000000000000 * remNumSq ≤ ((c.r1 : ℤ) * remDenomInt) ^ 2 ∧
      lipLhs ≤ lipRhs ∧
      1000000 * eInt + 268435456 * ((c.r1 : ℤ) + (c.r2 : ℤ)) ≤ (c.ub6 : ℤ) * 268435456)

/-- Soundness of `checkB2Cell`: every passing cell certifies `B2UpperAt x (c.ub6 / 1000000)` on
`[(c.ka : ℝ) / 128, (c.kb : ℝ) / 128]`. -/
theorem b2Cell_sound {rk : ℕ} {c : B2Cell rk} (hc : checkB2Cell c = true)
    {x : ℝ} (hax : (c.ka : ℝ) / 128 ≤ x) (hxb : x ≤ (c.kb : ℝ) / 128) :
    B2UpperAt x ((c.ub6 : ℝ) / 1000000) := by
  unfold checkB2Cell at hc
  simp only [decide_eq_true_eq] at hc
  rcases hc with ⟨hka_pos, hkakb, hkb_lt, hrem_le, hlip_le, htot_le⟩
  let a : ℝ := (c.ka : ℝ) / 128
  let b : ℝ := (c.kb : ℝ) / 128
  let x₀ : ℝ := (a + b) / 2
  let Lr : Fin rk → Fin 9 → ℝ := fun s i => (c.L s i : ℝ) / 16384
  let Mr : Fin rk → Fin 9 → ℝ := fun s i => (c.M s i : ℝ) / 16384
  refine ⟨rk, Lr, Mr, ?_⟩
  have hinterv := b2PolyCompVal_interval_le hax hxb Lr Mr
  change b2PolyCompVal x Lr Mr ≤ b2PolyCompVal x₀ Lr Mr + ((b - a) / 2) * Real.sqrt (bL2Sq 3 8 a) at hinterv
  have hS_pos : (0 : ℝ) < (fpScale30 : ℝ) := by unfold fpScale30; norm_num
  have hpD_pos : (0 : ℝ) < (pDenom8 : ℝ) := by unfold pDenom8; norm_num
  have hrD_pos : (0 : ℝ) < (remDenomInt : ℝ) := by unfold remDenomInt fpScale30 pDenom8; norm_num
  have hmMid_lt : c.ka + c.kb < 2 ^ 20 := by omega
  have h4ka_lt : 4 * c.ka < 2 ^ 20 := by omega
  have he_eq :
      (∑ s : Fin rk, ∑ i : Fin 9, ((Lr s i) ^ 2 + (Mr s i) ^ 2)) =
        ((∑ s : Fin rk, sumFin9 (fun i => c.L s i * c.L s i + c.M s i * c.M s i) : ℤ) : ℝ) / 268435456 := by
    push_cast
    simp_rw [sumFin9_eq]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by dsimp [Lr, Mr]; ring
  have hsqDiff_eq : ∀ k : ℕ,
      (remDenomInt : ℝ) * sqDiffCoeff Lr Mr k =
        (dkScaleInt : ℝ) * ((∑ s : Fin rk, rank1SqDiffInt (c.L s) (c.M s) k : ℤ) : ℝ) := by
    intro k
    unfold sqDiffCoeff rank1SqDiffInt remDenomInt dkScaleInt fpScale30 pDenom8
    simp_rw [sumFin9_eq]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [Lr, Mr]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hrem_real :
      Real.sqrt (∑ k ∈ Finset.range 9, (Real.exp (-x₀) * dPoly 2 k x₀ - sqDiffCoeff Lr Mr k) ^ 2) ≤
        (c.r1 : ℝ) / 1000000 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (c.r1 : ℝ) / 1000000)]
    refine Real.sqrt_le_sqrt ?_
    have hterm_le : ∀ k ∈ Finset.range 9,
        ((remDenomInt : ℝ) * (Real.exp (-x₀) * dPoly 2 k x₀ - sqDiffCoeff Lr Mr k)) ^ 2 ≤
          (((let d2k := dInt8 2 k ((c.ka + c.kb : ℕ) : ℤ)
             let dk := dkScaleInt * (∑ s : Fin rk, rank1SqDiffInt (c.L s) (c.M s) k)
             let u1 := (powLo30 (c.ka + c.kb) : ℤ) * d2k - dk
             let u2 := (powHi30 (c.ka + c.kb) : ℤ) * d2k - dk
             max (u1 * u1) (u2 * u2) : ℤ)) : ℝ) := by
      intro k hk
      have hk8 : k ≤ 8 := by have := Finset.mem_range.mp hk; omega
      have hx₀_eq : x₀ = ((c.ka + c.kb : ℕ) : ℝ) / 256 := by dsimp [x₀, a, b]; push_cast; ring
      have hd_eq : (pDenom8 : ℝ) * dPoly 2 k x₀ = (dInt8 2 k ((c.ka + c.kb : ℕ) : ℤ) : ℝ) := by
        have hx₀_z : x₀ = (((c.ka + c.kb : ℕ) : ℤ) : ℝ) / 256 := by rw [hx₀_eq]; push_cast; rfl
        rw [hx₀_z, ← dInt8_cast 2 hk8]
      have hneg_x0 : -((c.ka + c.kb : ℕ) : ℝ) / 256 = -x₀ := by rw [hx₀_eq]; ring
      have helo : (powLo30 (c.ka + c.kb) : ℝ) ≤ (fpScale30 : ℝ) * Real.exp (-x₀) := by
        have h := powLo30_le_exp hmMid_lt
        rw [hneg_x0, div_le_iff₀ hS_pos] at h; linarith
      have hehi : (fpScale30 : ℝ) * Real.exp (-x₀) ≤ (powHi30 (c.ka + c.kb) : ℝ) := by
        have h := exp_le_powHi30 hmMid_lt
        rw [hneg_x0, le_div_iff₀ hS_pos] at h; linarith
      let d2_r : ℝ := (dInt8 2 k ((c.ka + c.kb : ℕ) : ℤ) : ℝ)
      let dk_r : ℝ := (dkScaleInt : ℝ) * ((∑ s : Fin rk, rank1SqDiffInt (c.L s) (c.M s) k : ℤ) : ℝ)
      let x_r : ℝ := (remDenomInt : ℝ) * (Real.exp (-x₀) * dPoly 2 k x₀ - sqDiffCoeff Lr Mr k)
      have hxr_eq : x_r = ((fpScale30 : ℝ) * Real.exp (-x₀)) * d2_r - dk_r := by
        dsimp [x_r, d2_r, dk_r]
        rw [mul_sub, hsqDiff_eq k]
        have hrem_cast : (remDenomInt : ℝ) = (fpScale30 : ℝ) * (pDenom8 : ℝ) := by
          unfold remDenomInt; push_cast; rfl
        rw [hrem_cast]
        calc ((fpScale30 : ℝ) * (pDenom8 : ℝ)) * (Real.exp (-x₀) * dPoly 2 k x₀) - dk_r
            = ((fpScale30 : ℝ) * Real.exp (-x₀)) * ((pDenom8 : ℝ) * dPoly 2 k x₀) - dk_r := by ring
          _ = ((fpScale30 : ℝ) * Real.exp (-x₀)) * d2_r - dk_r := by rw [hd_eq]
      let u1_r : ℝ := (powLo30 (c.ka + c.kb) : ℝ) * d2_r - dk_r
      let u2_r : ℝ := (powHi30 (c.ka + c.kb) : ℝ) * d2_r - dk_r
      have hbetw : (u1_r ≤ x_r ∧ x_r ≤ u2_r) ∨ (u2_r ≤ x_r ∧ x_r ≤ u1_r) := by
        rw [hxr_eq]
        rcases le_total 0 d2_r with hd0 | hd0
        · exact Or.inl ⟨sub_le_sub_right (mul_le_mul_of_nonneg_right helo hd0) _,
            sub_le_sub_right (mul_le_mul_of_nonneg_right hehi hd0) _⟩
        · exact Or.inr ⟨sub_le_sub_right (mul_le_mul_of_nonpos_right hehi hd0) _,
            sub_le_sub_right (mul_le_mul_of_nonpos_right helo hd0) _⟩
      have hsq_conv : ∀ (y z w : ℝ), y ≤ z → z ≤ w → z ^ 2 ≤ max (y ^ 2) (w ^ 2) := by
        intro y z w hyz hzw
        rcases le_total 0 z with hz0 | hz0
        · exact le_trans (pow_le_pow_left₀ hz0 hzw 2) (le_max_right _ _)
        · have : z ^ 2 ≤ y ^ 2 := by nlinarith
          exact le_trans this (le_max_left _ _)
      have hmax_cast :
          (((let d2k := dInt8 2 k ((c.ka + c.kb : ℕ) : ℤ)
             let dk := dkScaleInt * (∑ s : Fin rk, rank1SqDiffInt (c.L s) (c.M s) k)
             let u1 := (powLo30 (c.ka + c.kb) : ℤ) * d2k - dk
             let u2 := (powHi30 (c.ka + c.kb) : ℤ) * d2k - dk
             max (u1 * u1) (u2 * u2) : ℤ)) : ℝ) = max (u1_r ^ 2) (u2_r ^ 2) := by
        dsimp [u1_r, u2_r, d2_r, dk_r]
        push_cast
        congr 1 <;> ring
      rw [hmax_cast]
      rcases hbetw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsq_conv u1_r x_r u2_r h1 h2
      · rw [max_comm]; exact hsq_conv u2_r x_r u1_r h1 h2
    have hsum_le := Finset.sum_le_sum hterm_le
    have hlhs_pull :
        (∑ k ∈ Finset.range 9,
          ((remDenomInt : ℝ) * (Real.exp (-x₀) * dPoly 2 k x₀ - sqDiffCoeff Lr Mr k)) ^ 2) =
        (remDenomInt : ℝ) ^ 2 *
          ∑ k ∈ Finset.range 9, (Real.exp (-x₀) * dPoly 2 k x₀ - sqDiffCoeff Lr Mr k) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hlhs_pull] at hsum_le
    have hcast_le :
        (1000000000000 : ℝ) *
          (∑ k ∈ Finset.range 9,
            (((let d2k := dInt8 2 k ((c.ka + c.kb : ℕ) : ℤ)
               let dk := dkScaleInt * (∑ s : Fin rk, rank1SqDiffInt (c.L s) (c.M s) k)
               let u1 := (powLo30 (c.ka + c.kb) : ℤ) * d2k - dk
               let u2 := (powHi30 (c.ka + c.kb) : ℤ) * d2k - dk
               max (u1 * u1) (u2 * u2) : ℤ)) : ℝ)) ≤
          (c.r1 : ℝ) ^ 2 * (remDenomInt : ℝ) ^ 2 := by
      have h := (Int.cast_le (R := ℝ)).mpr hrem_le
      rw [sumRange9_eq] at h
      convert h using 1 <;> (push_cast; ring)
    have hrD2_pos : (0 : ℝ) < (remDenomInt : ℝ) ^ 2 := by positivity
    rw [div_pow, le_div_iff₀ (by norm_num : (0 : ℝ) < (1000000 : ℝ) ^ 2)]
    nlinarith
  have hlip_real : ((b - a) / 2) * Real.sqrt (bL2Sq 3 8 a) ≤ (c.r2 : ℝ) / 1000000 := by
    have hba_nn : 0 ≤ (b - a) / 2 := by
      dsimp [a, b]; have : (c.ka : ℝ) ≤ (c.kb : ℝ) := by exact_mod_cast hkakb.le
      linarith
    rw [← Real.sqrt_sq hba_nn, ← Real.sqrt_mul (sq_nonneg _),
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (c.r2 : ℝ) / 1000000)]
    refine Real.sqrt_le_sqrt ?_
    have hb3_eq : (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 * bL2Sq 3 8 a =
        ((fpScale30 : ℝ) * Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256)) *
          (∑ k ∈ Finset.range 9, (dInt8 3 k (2 * (c.ka : ℤ)) : ℝ) ^ 2) := by
      unfold bL2Sq
      have he : Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256) = (Real.exp (-a)) ^ 2 := by
        rw [sq, ← Real.exp_add]; dsimp [a]; push_cast; ring_nf
      have hpull : (∑ k ∈ Finset.range 9, (Real.exp (-a) * dPoly 3 k a) ^ 2) =
          Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256) * ∑ k ∈ Finset.range 9, (dPoly 3 k a) ^ 2 := by
        rw [he, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hpull]
      have hsum_d : (pDenom8 : ℝ) ^ 2 * (∑ k ∈ Finset.range 9, (dPoly 3 k a) ^ 2) =
          ∑ k ∈ Finset.range 9, (dInt8 3 k (2 * (c.ka : ℤ)) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk8 : k ≤ 8 := by have := Finset.mem_range.mp hk; omega
        have ha_m : a = ((2 * (c.ka : ℤ) : ℤ) : ℝ) / 256 := by dsimp [a]; push_cast; ring
        have hd_eq : (pDenom8 : ℝ) * dPoly 3 k a = (dInt8 3 k (2 * (c.ka : ℤ)) : ℝ) := by
          rw [ha_m, ← dInt8_cast 3 hk8]
        calc (pDenom8 : ℝ) ^ 2 * (dPoly 3 k a) ^ 2 = ((pDenom8 : ℝ) * dPoly 3 k a) ^ 2 := by ring
          _ = (dInt8 3 k (2 * (c.ka : ℤ)) : ℝ) ^ 2 := by rw [hd_eq]
      calc
        (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 *
            (Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256) * ∑ k ∈ Finset.range 9, (dPoly 3 k a) ^ 2)
            = ((fpScale30 : ℝ) * Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256)) *
                ((pDenom8 : ℝ) ^ 2 * ∑ k ∈ Finset.range 9, (dPoly 3 k a) ^ 2) := by ring
        _ = _ := by rw [hsum_d]
    have hehi_2a : (fpScale30 : ℝ) * Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256) ≤
        (powHi30 (4 * c.ka) : ℝ) := by
      have h := exp_le_powHi30 h4ka_lt
      rw [le_div_iff₀ hS_pos] at h; linarith
    have hba_sq : (65536 : ℝ) * ((b - a) / 2) ^ 2 = ((c.kb : ℝ) - (c.ka : ℝ)) ^ 2 := by
      dsimp [a, b]; ring
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range 9, (dInt8 3 k (2 * (c.ka : ℤ)) : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcast_lip :
        (1000000000000 : ℝ) * ((c.kb : ℝ) - (c.ka : ℝ)) ^ 2 *
          (powHi30 (4 * c.ka) : ℝ) *
          (∑ k ∈ Finset.range 9, (dInt8 3 k (2 * (c.ka : ℤ)) : ℝ) ^ 2) ≤
        (c.r2 : ℝ) ^ 2 * 65536 * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 := by
      have h := (Int.cast_le (R := ℝ)).mpr hlip_le
      rw [sumRange9_eq] at h
      convert h using 1 <;> (push_cast; ring)
    have hscaled :
        ((65536 : ℝ) * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) *
          ((((b - a) / 2) ^ 2 * bL2Sq 3 8 a) * 1000000000000) ≤
        ((65536 : ℝ) * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) * (c.r2 : ℝ) ^ 2 := by
      calc
        ((65536 : ℝ) * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) *
            ((((b - a) / 2) ^ 2 * bL2Sq 3 8 a) * 1000000000000)
            = (1000000000000 : ℝ) * ((65536 : ℝ) * ((b - a) / 2) ^ 2) *
                ((fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 * bL2Sq 3 8 a) := by ring
        _ = (1000000000000 : ℝ) * ((c.kb : ℝ) - (c.ka : ℝ)) ^ 2 *
              (((fpScale30 : ℝ) * Real.exp (-((4 * c.ka : ℕ) : ℝ) / 256)) *
                (∑ k ∈ Finset.range 9, (dInt8 3 k (2 * (c.ka : ℤ)) : ℝ) ^ 2)) := by
              rw [hba_sq, hb3_eq]
        _ ≤ (1000000000000 : ℝ) * ((c.kb : ℝ) - (c.ka : ℝ)) ^ 2 *
              ((powHi30 (4 * c.ka) : ℝ) *
                (∑ k ∈ Finset.range 9, (dInt8 3 k (2 * (c.ka : ℤ)) : ℝ) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hehi_2a hsum_nn) ?_
              positivity
        _ = (1000000000000 : ℝ) * ((c.kb : ℝ) - (c.ka : ℝ)) ^ 2 *
              (powHi30 (4 * c.ka) : ℝ) *
              (∑ k ∈ Finset.range 9, (dInt8 3 k (2 * (c.ka : ℤ)) : ℝ) ^ 2) := by ring
        _ ≤ (c.r2 : ℝ) ^ 2 * 65536 * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 := hcast_lip
        _ = ((65536 : ℝ) * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2) * (c.r2 : ℝ) ^ 2 := by ring
    have hfac_pos : (0 : ℝ) < (65536 : ℝ) * (fpScale30 : ℝ) * (pDenom8 : ℝ) ^ 2 := by positivity
    have h1 := le_of_mul_le_mul_left hscaled hfac_pos
    have h2 : ((c.r2 : ℝ) / 1000000) ^ 2 = (c.r2 : ℝ) ^ 2 / 1000000000000 := by ring
    rw [h2, le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000000)]
    exact h1
  have htot_real :
      ((∑ s : Fin rk, sumFin9 (fun i => c.L s i * c.L s i + c.M s i * c.M s i) : ℤ) : ℝ) / 268435456 +
        (c.r1 : ℝ) / 1000000 + (c.r2 : ℝ) / 1000000 ≤ (c.ub6 : ℝ) / 1000000 := by
    have h := (Int.cast_le (R := ℝ)).mpr htot_le
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at h
    linarith
  unfold b2PolyCompVal at hinterv ⊢
  rw [he_eq] at hinterv ⊢
  linarith


/-! ## Section 6.2: 1D `C^2` Linear Interpolation, Multilinear Box Bound, `T(a, b, c)`, and Slab Elimination -/

/-- One-dimensional `C^2` linear-interpolation remainder bound for a complex-valued function `φ`. -/
theorem one_dim_c2_interp_error
    {φ φ₁ φ₂ : ℝ → ℂ} {a w M : ℝ} (hw : 0 ≤ w) (hM : 0 ≤ M)
    (hd1 : ∀ t : ℝ, HasDerivAt φ (φ₁ t) t)
    (hd2 : ∀ t : ℝ, HasDerivAt φ₁ (φ₂ t) t)
    (hb2 : ∀ t ∈ Set.Icc a (a + w), ‖φ₂ t‖ ≤ M)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ‖φ (a + s * w) - (((1 - s : ℝ) : ℂ) * φ a + (s : ℂ) * φ (a + w))‖ ≤
      (M * w ^ 2 / 2) * s * (1 - s) := by
  let Δ : ℂ := φ (a + s * w) - (((1 - s : ℝ) : ℂ) * φ a + (s : ℂ) * φ (a + w))
  change ‖Δ‖ ≤ _
  have hrhs_nn : 0 ≤ (M * w ^ 2 / 2) * s * (1 - s) := by
    have hs0 : 0 ≤ s := hs.1
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    positivity
  by_cases hΔ0 : Δ = 0
  · rw [hΔ0, norm_zero]; exact hrhs_nn
  · have hΔ_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ0
    by_cases hs_end : s = 0 ∨ s = 1
    · rcases hs_end with rfl | rfl
      · exfalso; apply hΔ0; dsimp [Δ]; simp
      · exfalso; apply hΔ0; dsimp [Δ]; simp
    · push Not at hs_end
      have hs_gt0 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs_end.1)
      have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 hs_end.2
      let ζ : ℂ := conj Δ / (‖Δ‖ : ℂ)
      have hζ_norm : ‖ζ‖ = 1 := by
        dsimp [ζ]
        rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hΔ_pos.le,
          div_self hΔ_pos.ne']
      have hζ_re : (ζ * Δ).re = ‖Δ‖ := by
        have hmul : ζ * Δ = ((‖Δ‖ : ℝ) : ℂ) := by
          dsimp [ζ]
          rw [div_mul_eq_mul_div, mul_comm (conj Δ) Δ, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hΔ_pos.ne')]
        rw [hmul, Complex.ofReal_re]
      let ψ : ℝ → ℝ := fun t => (ζ * φ (a + t * w)).re
      let ψ₁ : ℝ → ℝ := fun t => w * (ζ * φ₁ (a + t * w)).re
      let ψ₂ : ℝ → ℝ := fun t => w ^ 2 * (ζ * φ₂ (a + t * w)).re
      have hψ_d1 : ∀ t : ℝ, HasDerivAt ψ (ψ₁ t) t := by
        intro t
        have hc : HasDerivAt (fun u : ℝ => ζ * φ (a + u * w))
            (ζ * ((w : ℂ) * φ₁ (a + t * w))) t := by
          have hlin : HasDerivAt (fun u : ℝ => a + u * w) w t :=
            ((hasDerivAt_const t a).add ((hasDerivAt_id t).mul_const w)).congr_deriv (by ring)
          have hcomp : HasDerivAt (φ ∘ fun u : ℝ => a + u * w) (w • φ₁ (a + t * w)) t :=
            HasDerivAt.scomp t (hd1 (a + t * w)) hlin
          exact (hcomp.const_mul ζ).congr_deriv (by rw [Complex.real_smul])
        have hre : HasDerivAt (fun u : ℝ => (ζ * φ (a + u * w)).re)
            (ζ * ((w : ℂ) * φ₁ (a + t * w))).re t :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
        refine hre.congr_deriv ?_
        dsimp [ψ₁]
        have hcomm : ζ * ((w : ℂ) * φ₁ (a + t * w)) = (w : ℂ) * (ζ * φ₁ (a + t * w)) := by ring
        rw [hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hψ_d2 : ∀ t : ℝ, HasDerivAt ψ₁ (ψ₂ t) t := by
        intro t
        have hc : HasDerivAt (fun u : ℝ => ζ * φ₁ (a + u * w))
            (ζ * ((w : ℂ) * φ₂ (a + t * w))) t := by
          have hlin : HasDerivAt (fun u : ℝ => a + u * w) w t :=
            ((hasDerivAt_const t a).add ((hasDerivAt_id t).mul_const w)).congr_deriv (by ring)
          have hcomp : HasDerivAt (φ₁ ∘ fun u : ℝ => a + u * w) (w • φ₂ (a + t * w)) t :=
            HasDerivAt.scomp t (hd2 (a + t * w)) hlin
          exact (hcomp.const_mul ζ).congr_deriv (by rw [Complex.real_smul])
        have hre : HasDerivAt (fun u : ℝ => (ζ * φ₁ (a + u * w)).re)
            (ζ * ((w : ℂ) * φ₂ (a + t * w))).re t :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
        refine (hre.const_mul w).congr_deriv ?_
        dsimp [ψ₂]
        have hcomm : ζ * ((w : ℂ) * φ₂ (a + t * w)) = (w : ℂ) * (ζ * φ₂ (a + t * w)) := by ring
        rw [hcomm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      let C2 : ℝ := M * w ^ 2 / 2
      let h : ℝ → ℝ := fun t => ψ t - ((1 - t) * ψ 0 + t * ψ 1) - C2 * (t - t ^ 2)
      let h₁ : ℝ → ℝ := fun t => ψ₁ t - (ψ 1 - ψ 0) - C2 * (1 - 2 * t)
      let h₂ : ℝ → ℝ := fun t => ψ₂ t + M * w ^ 2
      have hh_d1 : ∀ t : ℝ, HasDerivAt h (h₁ t) t := by
        intro t
        have hp1 : HasDerivAt (fun u : ℝ => (1 - u) * ψ 0 + u * ψ 1) (ψ 1 - ψ 0) t := by
          have h1 := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const (ψ 0)).add
            ((hasDerivAt_id t).mul_const (ψ 1))
          exact h1.congr_deriv (by ring)
        have hp2 : HasDerivAt (fun u : ℝ => C2 * (u - u ^ 2)) (C2 * (1 - 2 * t)) t := by
          have h2 := ((hasDerivAt_id t).sub (hasDerivAt_pow 2 t)).const_mul C2
          exact h2.congr_deriv (by ring)
        exact ((hψ_d1 t).sub hp1).sub hp2
      have hh_d2 : ∀ t : ℝ, HasDerivAt h₁ (h₂ t) t := by
        intro t
        have hp2 : HasDerivAt (fun u : ℝ => C2 * (1 - 2 * u)) (-2 * C2) t := by
          have h2 := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).const_mul C2
          exact h2.congr_deriv (by ring)
        exact ((hψ_d2 t).sub_const (ψ 1 - ψ 0)).sub hp2 |>.congr_deriv (by dsimp [h₂, C2]; ring)
      have hh1_mono : MonotoneOn h₁ (Set.Icc 0 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        · exact (Differentiable.continuous fun t => (hh_d2 t).differentiableAt).continuousOn
        · intro t _; exact (hh_d2 t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hh_d2 t).deriv]
          dsimp [h₂, ψ₂]
          have hmem : a + t * w ∈ Set.Icc a (a + w) :=
            ⟨by nlinarith [ht.1.le, hw], by nlinarith [ht.2.le, hw]⟩
          have habs_re : |(ζ * φ₂ (a + t * w)).re| ≤ M := by
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, hζ_norm, one_mul]
            exact hb2 (a + t * w) hmem
          have hge_neg : -M ≤ (ζ * φ₂ (a + t * w)).re := (abs_le.mp habs_re).1
          nlinarith [sq_nonneg w]
      have hh0 : h 0 = 0 := by dsimp [h, ψ]; ring
      have hh1 : h 1 = 0 := by dsimp [h, ψ]; ring
      obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope h h₁ hs_gt0
        (Differentiable.continuous fun t => (hh_d1 t).differentiableAt).continuousOn
        (fun t _ => hh_d1 t)
      obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope h h₁ hs_lt1
        (Differentiable.continuous fun t => (hh_d1 t).differentiableAt).continuousOn
        (fun t _ => hh_d1 t)
      have hξ₁_in : ξ₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hξ₁_mem.1.le, hξ₁_mem.2.le.trans hs_lt1.le⟩
      have hξ₂_in : ξ₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_gt0.le.trans hξ₂_mem.1.le, hξ₂_mem.2.le⟩
      have hslope_le : h₁ ξ₁ ≤ h₁ ξ₂ :=
        hh1_mono hξ₁_in hξ₂_in (hξ₁_mem.2.trans hξ₂_mem.1).le
      rw [hξ₁_eq, hξ₂_eq, hh0, hh1, sub_zero, sub_zero, zero_sub] at hslope_le
      have h1sub_pos : 0 < 1 - s := sub_pos.mpr hs_lt1
      have hhs_nonpos : h s ≤ 0 := by
        have hmul := mul_le_mul_of_nonneg_left hslope_le (mul_pos hs_gt0 h1sub_pos).le
        have hl1 : s * (1 - s) * (h s / s) = (1 - s) * h s := by field_simp [hs_gt0.ne']
        have hl2 : s * (1 - s) * (-h s / (1 - s)) = -s * h s := by field_simp [h1sub_pos.ne']
        rw [hl1, hl2] at hmul
        linarith
      have hhs_eq : h s = ‖Δ‖ - (M * w ^ 2 / 2) * s * (1 - s) := by
        rw [← hζ_re]
        dsimp [h, ψ, Δ, C2]
        have h0w : a + 0 * w = a := by ring
        have h1w : a + 1 * w = a + w := by ring
        rw [h0w, h1w]
        simp only [mul_sub, mul_add, Complex.sub_re, Complex.add_re]
        have hc1 : (ζ * (((1 - s : ℝ) : ℂ) * φ a)).re = (1 - s) * (ζ * φ a).re := by
          have : ζ * (((1 - s : ℝ) : ℂ) * φ a) = ((1 - s : ℝ) : ℂ) * (ζ * φ a) := by ring
          rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hc2 : (ζ * ((s : ℂ) * φ (a + w))).re = s * (ζ * φ (a + w)).re := by
          have : ζ * ((s : ℂ) * φ (a + w)) = (s : ℂ) * (ζ * φ (a + w)) := by ring
          rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [hc1, hc2]
        ring
      linarith

/-- Partial boolean assignments on `Fin N` forced to `false` on coordinates `j.1 ≥ k`. -/
def boolsBelow (N k : ℕ) : Finset (Fin N → Bool) :=
  Finset.univ.filter fun ε => ∀ j : Fin N, k ≤ j.1 → ε j = false

private lemma sum_boolsBelow_weights :
    ∀ {N : ℕ} (s : Fin N → ℝ) (k : ℕ), k ≤ N →
      (∑ ε ∈ boolsBelow N k,
        ∏ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k),
          (if ε j then s j else 1 - s j)) = 1
  | N, s, 0, _ => by
      have hset : boolsBelow N 0 = {fun _ => false} := by
        ext ε
        simp only [boolsBelow, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Nat.zero_le, forall_true_left]
        exact ⟨fun h => funext h, fun h j => congrFun h j⟩
      have hemp : Finset.univ.filter (fun j : Fin N => j.1 < 0) = ∅ := by ext j; simp
      rw [hset, hemp]; simp
  | N, s, k + 1, hk1 => by
      let jk : Fin N := ⟨k, hk1⟩
      let S_k : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => j.1 < k)
      let S_k1 : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => j.1 < k + 1)
      have hSk1_eq : S_k1 = insert jk S_k := by
        ext j
        simp only [S_k1, S_k, jk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hjk_not_mem : jk ∉ S_k := by simp [S_k, jk]
      have hpart :
          boolsBelow N (k + 1) =
            (boolsBelow N k).image (fun ε => Function.update ε jk false) ∪
            (boolsBelow N k).image (fun ε => Function.update ε jk true) := by
        ext ε
        simp only [boolsBelow, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hε
          let η : Fin N → Bool := Function.update ε jk false
          have hη : ∀ j : Fin N, k ≤ j.1 → η j = false := by
            intro j hj
            by_cases hjk : j = jk
            · subst hjk; simp [η]
            · have hj1 : k + 1 ≤ j.1 := by
                have : j.1 ≠ k := fun he => hjk (Fin.ext he)
                omega
              simp [η, hjk, hε j hj1]
          cases hval : ε jk
          · refine Or.inl ⟨η, hη, ?_⟩
            ext j; by_cases h : j = jk <;> simp [η, h, hval]
          · refine Or.inr ⟨η, hη, ?_⟩
            ext j; by_cases h : j = jk <;> simp [η, h, hval]
        · rintro (⟨η, hη, rfl⟩ | ⟨η, hη, rfl⟩) <;>
          · intro j hj
            have hne : j ≠ jk := fun he => by subst he; change k + 1 ≤ k at hj; omega
            rw [Function.update_of_ne hne]
            exact hη j (by omega)
      have hdisj :
          Disjoint ((boolsBelow N k).image (fun ε => Function.update ε jk false))
            ((boolsBelow N k).image (fun ε => Function.update ε jk true)) := by
        rw [Finset.disjoint_left]
        intro ε h1 h2
        rcases Finset.mem_image.mp h1 with ⟨η1, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨η2, _, heq⟩
        have := congrFun heq jk
        simp at this
      have hinj_b : ∀ b : Bool, Set.InjOn (fun ε : Fin N → Bool => Function.update ε jk b) (boolsBelow N k) := by
        intro b ε1 h1 ε2 h2 heq
        ext j
        by_cases h : j = jk
        · subst h
          have h1k := (Finset.mem_filter.mp h1).2 jk le_rfl
          have h2k := (Finset.mem_filter.mp h2).2 jk le_rfl
          rw [h1k, h2k]
        · have hj := congrFun heq j
          simpa [h] using hj
      change ∑ ε ∈ boolsBelow N (k + 1), ∏ j ∈ S_k1, (if ε j then s j else 1 - s j) = 1
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image (hinj_b false), Finset.sum_image (hinj_b true)]
      have hsimp_b : ∀ (b : Bool),
          (∑ ε ∈ boolsBelow N k,
            ∏ j ∈ S_k1, (if Function.update ε jk b j then s j else 1 - s j)) =
          (if b then s jk else 1 - s jk) *
            ∑ ε ∈ boolsBelow N k, ∏ j ∈ S_k, (if ε j then s j else 1 - s j) := by
        intro b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [hSk1_eq, Finset.prod_insert hjk_not_mem, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ jk := fun he => hjk_not_mem (he ▸ hj)
        rw [Function.update_of_ne hne]
      rw [hsimp_b false, hsimp_b true, sum_boolsBelow_weights s k (by omega)]
      simp

/-- **Lemma 6.1 (Multilinear + Quadratic Remainder Box Interpolation)**:
if `‖Φ(a + w ⊙ ε)‖ ≤ b ε` at all `2^N` box corners and every 1D coordinate slice across `[a, a + w]`
has linear-interpolation error bounded by `(M_j w_j^2 / 2) s_j (1 - s_j)`, then for all `s ∈ [0, 1]^N`,
`‖Φ(a + s ⊙ w)‖ ≤ ∑_ε b_ε ∏_j (if ε_j then s_j else 1 - s_j) + ∑_j (M_j w_j^2 / 2) s_j (1 - s_j)`. -/
theorem multilin_interp_box_le
    {N : ℕ} (Φ : (Fin N → ℝ) → ℂ)
    (a w : Fin N → ℝ) (b : (Fin N → Bool) → ℝ) (M : Fin N → ℝ)
    (hcorner : ∀ ε : Fin N → Bool, ‖Φ (fun j => a j + if ε j then w j else 0)‖ ≤ b ε)
    (hslice : ∀ (j : Fin N) (u : Fin N → ℝ),
      (∀ r : Fin N, u r ∈ Set.Icc (a r) (a r + w r)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖Φ (Function.update u j (a j + t * w j)) -
          (((1 - t : ℝ) : ℂ) * Φ (Function.update u j (a j)) +
            (t : ℂ) * Φ (Function.update u j (a j + w j)))‖ ≤
          (M j * (w j) ^ 2 / 2) * t * (1 - t))
    {s : Fin N → ℝ} (hs : ∀ j : Fin N, s j ∈ Set.Icc (0 : ℝ) 1)
    (hw : ∀ j : Fin N, 0 ≤ w j) :
    ‖Φ (fun j => a j + s j * w j)‖ ≤
      (∑ ε : Fin N → Bool, b ε * ∏ j : Fin N, (if ε j then s j else 1 - s j)) +
        ∑ j : Fin N, (M j * (w j) ^ 2 / 2) * s j * (1 - s j) := by
  let P : ℕ → ℂ := fun k =>
    ∑ ε ∈ boolsBelow N k,
      ((∏ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k),
          (if ε j then s j else 1 - s j) : ℝ) : ℂ) *
        Φ (fun j => if j.1 < k then (a j + if ε j then w j else 0) else (a j + s j * w j))
  have hP0 : P 0 = Φ (fun j => a j + s j * w j) := by
    dsimp [P]
    have hset : boolsBelow N 0 = {fun _ => false} := by
      ext ε
      simp only [boolsBelow, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Nat.zero_le, forall_true_left]
      exact ⟨fun h => funext h, fun h j => congrFun h j⟩
    have hemp : Finset.univ.filter (fun j : Fin N => j.1 < 0) = ∅ := by ext j; simp
    rw [hset, hemp]
    simp
  have hPN_le : ‖P N‖ ≤ ∑ ε : Fin N → Bool, b ε * ∏ j : Fin N, (if ε j then s j else 1 - s j) := by
    dsimp [P]
    have hset : boolsBelow N N = Finset.univ := by
      ext ε; simp only [boolsBelow, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro j hj; exact absurd j.2 (not_lt_of_ge hj)
    have hall : Finset.univ.filter (fun j : Fin N => j.1 < N) = Finset.univ := by
      ext j; simp
    rw [hset, hall]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ε _ => ?_)
    have hw_nn : 0 ≤ ∏ j : Fin N, (if ε j then s j else 1 - s j) := by
      refine Finset.prod_nonneg fun j _ => ?_
      cases ε j <;> simp <;> linarith [(hs j).1, (hs j).2]
    have hpt : (fun j : Fin N => if j.1 < N then (a j + if ε j then w j else 0) else (a j + s j * w j)) =
        (fun j : Fin N => a j + if ε j then w j else 0) := by
      funext j; simp
    rw [hpt, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn, mul_comm]
    exact mul_le_mul_of_nonneg_right (hcorner ε) hw_nn
  have hstep : ∀ (k : ℕ) (hk : k < N),
      ‖P k - P (k + 1)‖ ≤ (M ⟨k, hk⟩ * (w ⟨k, hk⟩) ^ 2 / 2) * s ⟨k, hk⟩ * (1 - s ⟨k, hk⟩) := by
    intro k hk
    let jk : Fin N := ⟨k, hk⟩
    let S_k : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => j.1 < k)
    let S_k1 : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => j.1 < k + 1)
    have hSk1_eq : S_k1 = insert jk S_k := by
      ext j
      simp only [S_k1, S_k, jk, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    have hjk_not_mem : jk ∉ S_k := by simp [S_k, jk]
    have hpart :
        boolsBelow N (k + 1) =
          (boolsBelow N k).image (fun ε => Function.update ε jk false) ∪
          (boolsBelow N k).image (fun ε => Function.update ε jk true) := by
      ext ε
      simp only [boolsBelow, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hε
        let η : Fin N → Bool := Function.update ε jk false
        have hη : ∀ j : Fin N, k ≤ j.1 → η j = false := by
          intro j hj
          by_cases hjk : j = jk
          · subst hjk; simp [η]
          · have hj1 : k + 1 ≤ j.1 := by
              have : j.1 ≠ k := fun he => hjk (Fin.ext he)
              omega
            simp [η, hjk, hε j hj1]
        cases hval : ε jk
        · refine Or.inl ⟨η, hη, ?_⟩
          ext j; by_cases h : j = jk <;> simp [η, h, hval]
        · refine Or.inr ⟨η, hη, ?_⟩
          ext j; by_cases h : j = jk <;> simp [η, h, hval]
      · rintro (⟨η, hη, rfl⟩ | ⟨η, hη, rfl⟩) <;>
        · intro j hj
          have hne : j ≠ jk := fun he => by subst he; change k + 1 ≤ k at hj; omega
          rw [Function.update_of_ne hne]
          exact hη j (by omega)
    have hdisj :
        Disjoint ((boolsBelow N k).image (fun ε => Function.update ε jk false))
          ((boolsBelow N k).image (fun ε => Function.update ε jk true)) := by
      rw [Finset.disjoint_left]
      intro ε h1 h2
      rcases Finset.mem_image.mp h1 with ⟨η1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨η2, _, heq⟩
      have := congrFun heq jk; simp at this
    have hinj_b : ∀ b0 : Bool, Set.InjOn (fun ε : Fin N → Bool => Function.update ε jk b0) (boolsBelow N k) := by
      intro b0 ε1 h1 ε2 h2 heq
      ext j
      by_cases h : j = jk
      · subst h
        rw [(Finset.mem_filter.mp h1).2 jk le_rfl, (Finset.mem_filter.mp h2).2 jk le_rfl]
      · simpa [h] using congrFun heq j
    let uPt : (Fin N → Bool) → (Fin N → ℝ) := fun ε j =>
      if j.1 < k then (a j + if ε j then w j else 0) else (a j + s j * w j)
    let wCoeff : (Fin N → Bool) → ℝ := fun ε =>
      ∏ j ∈ S_k, (if ε j then s j else 1 - s j)
    have hPk1 :
        P (k + 1) =
          ∑ ε ∈ boolsBelow N k,
            (wCoeff ε : ℂ) *
              (((1 - s jk : ℝ) : ℂ) * Φ (Function.update (uPt ε) jk (a jk)) +
                (s jk : ℂ) * Φ (Function.update (uPt ε) jk (a jk + w jk))) := by
      change (∑ ε ∈ boolsBelow N (k + 1),
          ((∏ j ∈ S_k1, (if ε j then s j else 1 - s j) : ℝ) : ℂ) *
            Φ (fun j => if j.1 < k + 1 then (a j + if ε j then w j else 0) else (a j + s j * w j))) = _
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image (hinj_b false), Finset.sum_image (hinj_b true),
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ε _ => ?_
      have hprod_b : ∀ b0 : Bool,
          ∏ j ∈ S_k1, (if Function.update ε jk b0 j then s j else 1 - s j) =
            (if b0 then s jk else 1 - s jk) * wCoeff ε := by
        intro b0
        dsimp [wCoeff]
        rw [hSk1_eq, Finset.prod_insert hjk_not_mem, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hne : j ≠ jk := fun he => hjk_not_mem (he ▸ hj)
        rw [Function.update_of_ne hne]
      have hpt0 :
          (fun j : Fin N => if j.1 < k + 1 then (a j + if Function.update ε jk false j then w j else 0) else (a j + s j * w j)) =
            Function.update (uPt ε) jk (a jk) := by
        funext j
        by_cases h : j = jk
        · subst h; simp [jk]
        · rw [Function.update_of_ne h]
          dsimp [uPt]
          have hne_val : j.1 ≠ k := fun he => h (Fin.ext he)
          by_cases hlt : j.1 < k
          · have hlt1 : j.1 < k + 1 := by omega
            rw [Function.update_of_ne h]; simp [hlt, hlt1]
          · have hlt1 : ¬ j.1 < k + 1 := by omega
            rw [Function.update_of_ne h]; simp [hlt, hlt1]
      have hpt1 :
          (fun j : Fin N => if j.1 < k + 1 then (a j + if Function.update ε jk true j then w j else 0) else (a j + s j * w j)) =
            Function.update (uPt ε) jk (a jk + w jk) := by
        funext j
        by_cases h : j = jk
        · subst h; simp [jk]
        · rw [Function.update_of_ne h]
          dsimp [uPt]
          have hne_val : j.1 ≠ k := fun he => h (Fin.ext he)
          by_cases hlt : j.1 < k
          · have hlt1 : j.1 < k + 1 := by omega
            rw [Function.update_of_ne h]; simp [hlt, hlt1]
          · have hlt1 : ¬ j.1 < k + 1 := by omega
            rw [Function.update_of_ne h]; simp [hlt, hlt1]
      rw [hprod_b false, hprod_b true, hpt0, hpt1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      ring
    have hPk_sub :
        P k - P (k + 1) =
          ∑ ε ∈ boolsBelow N k,
            (wCoeff ε : ℂ) *
              (Φ (Function.update (uPt ε) jk (a jk + s jk * w jk)) -
                (((1 - s jk : ℝ) : ℂ) * Φ (Function.update (uPt ε) jk (a jk)) +
                  (s jk : ℂ) * Φ (Function.update (uPt ε) jk (a jk + w jk)))) := by
      have hPk_eq : P k = ∑ ε ∈ boolsBelow N k,
          (wCoeff ε : ℂ) * Φ (Function.update (uPt ε) jk (a jk + s jk * w jk)) := by
        dsimp [P, wCoeff, S_k, uPt]
        refine Finset.sum_congr rfl fun ε _ => ?_
        congr 2
        funext j
        by_cases h : j = jk
        · subst h; simp [jk]
        · rw [Function.update_of_ne h]
      rw [hPk_eq, hPk1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ε _ => by ring
    rw [hPk_sub]
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ ε ∈ boolsBelow N k,
        ‖(wCoeff ε : ℂ) *
            (Φ (Function.update (uPt ε) jk (a jk + s jk * w jk)) -
              (((1 - s jk : ℝ) : ℂ) * Φ (Function.update (uPt ε) jk (a jk)) +
                (s jk : ℂ) * Φ (Function.update (uPt ε) jk (a jk + w jk))))‖ ≤
          wCoeff ε * ((M jk * (w jk) ^ 2 / 2) * s jk * (1 - s jk)) := by
      intro ε _
      have hw_nn : 0 ≤ wCoeff ε := by
        dsimp [wCoeff]
        refine Finset.prod_nonneg fun j _ => ?_
        cases ε j <;> simp <;> linarith [(hs j).1, (hs j).2]
      have hu_in : ∀ r : Fin N, uPt ε r ∈ Set.Icc (a r) (a r + w r) := by
        intro r; dsimp [uPt]
        split_ifs with h1 h2
        · exact ⟨by linarith [hw r], le_rfl⟩
        · exact ⟨by linarith, by linarith [hw r]⟩
        · exact ⟨by nlinarith [(hs r).1, hw r], by nlinarith [(hs r).2, hw r]⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
      exact mul_le_mul_of_nonneg_left (hslice jk (uPt ε) hu_in (s jk) (hs jk)) hw_nn
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [← Finset.sum_mul, sum_boolsBelow_weights s k hk.le, one_mul]
  -- Telescope `‖P 0‖ ≤ ‖P N‖ + ∑_{k < N} ‖P k - P (k + 1)‖`
  have htel : ∀ m : ℕ, m ≤ N →
      ‖P 0‖ ≤ ‖P m‖ + ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < m),
        (M j * (w j) ^ 2 / 2) * s j * (1 - s j) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hemp : Finset.univ.filter (fun j : Fin N => j.1 < 0) = ∅ := by ext j; simp
      rw [hemp, Finset.sum_empty, add_zero]
    | succ m ih =>
      intro hm1
      have h1 := ih (by omega)
      have htri : ‖P m‖ ≤ ‖P m - P (m + 1)‖ + ‖P (m + 1)‖ := by
        simpa [sub_add_cancel] using norm_add_le (P m - P (m + 1)) (P (m + 1))
      have h2 := hstep m hm1
      let jm : Fin N := ⟨m, hm1⟩
      have hfilt : Finset.univ.filter (fun j : Fin N => j.1 < m + 1) =
          insert jm (Finset.univ.filter (fun j : Fin N => j.1 < m)) := by
        ext j
        simp only [jm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnot : jm ∉ Finset.univ.filter (fun j : Fin N => j.1 < m) := by simp [jm]
      rw [hfilt, Finset.sum_insert hnot]
      linarith
  have hN := htel N le_rfl
  have hall : Finset.univ.filter (fun j : Fin N => j.1 < N) = Finset.univ := by ext j; simp
  rw [hP0, hall] at hN
  linarith

/-- One-dimensional concave quadratic maximization operator
`T(a, b, c) = max_{0 ≤ s ≤ 1} ((1 - s) a + s b + c s (1 - s))`. -/
noncomputable def tOp (a b c : ℝ) : ℝ :=
  if c ≤ 0 ∨ c ≤ |a - b| then max a b
  else (a + b) / 2 + c / 4 + (a - b) ^ 2 / (4 * c)

lemma tOp_bound (a b c s : ℝ) (hc : 0 ≤ c) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) * a + s * b + c * s * (1 - s) ≤ tOp a b c := by
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  unfold tOp
  by_cases hcond : c ≤ 0 ∨ c ≤ |a - b|
  · rw [ite_eq_left_iff.mpr (fun h => (h hcond).elim)]
    rcases hcond with hc0 | hab
    · have hc_eq : c = 0 := le_antisymm hc0 hc
      rw [hc_eq]
      nlinarith [le_max_left a b, le_max_right a b]
    · rcases le_total b a with hba | hab'
      · rw [max_eq_left hba]
        rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hab
        have hcs : c * (1 - s) ≤ a - b := by nlinarith
        nlinarith
      · rw [max_eq_right hab']
        rw [abs_of_nonpos (sub_nonpos.mpr hab')] at hab
        have hcs : c * s ≤ b - a := by nlinarith
        nlinarith
  · rw [ite_eq_right_iff.mpr (fun h => (hcond h).elim)]
    push Not at hcond
    have hc_pos : 0 < c := hcond.1
    have hsq : 0 ≤ c * (s - (1 / 2 + (b - a) / (2 * c))) ^ 2 :=
      mul_nonneg hc_pos.le (sq_nonneg _)
    have hident :
        ((a + b) / 2 + c / 4 + (a - b) ^ 2 / (4 * c)) -
          ((1 - s) * a + s * b + c * s * (1 - s)) =
        c * (s - (1 / 2 + (b - a) / (2 * c))) ^ 2 := by
      field_simp [hc_pos.ne']
      ring
    linarith

/-- Recursive coordinate-by-coordinate `T`-elimination over `{false, true}^k`. -/
noncomputable def elimCoords : ∀ (k : ℕ), ((Fin k → Bool) → ℝ) → (Fin k → ℝ) → ℝ
  | 0, val, _ => val Fin.elim0
  | k + 1, val, cs =>
      elimCoords k
        (fun η : Fin k → Bool =>
          tOp (val (Fin.cons false η)) (val (Fin.cons true η)) (cs 0))
        (fun i : Fin k => cs i.succ)

private lemma sum_all_bool_weights :
    ∀ (k : ℕ) (s : Fin k → ℝ),
      (∑ η : Fin k → Bool, ∏ i : Fin k, (if η i then s i else 1 - s i)) = 1 := by
  intro k s
  have h := sum_boolsBelow_weights s k le_rfl
  have h1 : boolsBelow k k = Finset.univ := by
    ext η; simp only [boolsBelow, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro j hj; exact absurd j.2 (not_lt_of_ge hj)
  have h2 : Finset.univ.filter (fun j : Fin k => j.1 < k) = Finset.univ := by
    ext j; simp
  rwa [h1, h2] at h

/-- Soundness of recursive `T`-elimination `elimCoords`. -/
theorem elimCoords_ge :
    ∀ (k : ℕ) (val : (Fin k → Bool) → ℝ) (cs s : Fin k → ℝ),
      (∀ i : Fin k, 0 ≤ cs i) →
      (∀ i : Fin k, s i ∈ Set.Icc (0 : ℝ) 1) →
      (∑ ε : Fin k → Bool, val ε * ∏ i : Fin k, (if ε i then s i else 1 - s i)) +
        (∑ i : Fin k, cs i * s i * (1 - s i)) ≤
      elimCoords k val cs
  | 0, val, cs, s, _, _ => by
      have huniv : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
        ext ε; rw [Finset.mem_singleton]; exact ⟨fun _ => Subsingleton.elim ε Fin.elim0, fun _ => Finset.mem_univ _⟩
      rw [huniv]
      simp [elimCoords]
  | k + 1, val, cs, s, hcs, hs => by
      unfold elimCoords
      let ev : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun ε => (ε 0, fun i => ε i.succ)
          left_inv := fun ⟨b0, η⟩ => by simp
          right_inv := fun ε => by
            ext j; refine Fin.cases ?_ ?_ j <;> simp }
      have hsum_split :
          (∑ ε : Fin (k + 1) → Bool, val ε * ∏ i : Fin (k + 1), (if ε i then s i else 1 - s i)) =
            ∑ η : Fin k → Bool,
              ((1 - s 0) * val (Fin.cons false η) + s 0 * val (Fin.cons true η)) *
                ∏ i : Fin k, (if η i then s i.succ else 1 - s i.succ) := by
        rw [← Fintype.sum_equiv ev _ (fun ε => val ε * ∏ i : Fin (k + 1), (if ε i then s i else 1 - s i))
          (fun _ => rfl)]
        rw [Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun η _ => ?_
        dsimp [ev]
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Bool.false_eq_true, ↓reduceIte]
        ring
      have hcs_split :
          (∑ i : Fin (k + 1), cs i * s i * (1 - s i)) =
            cs 0 * s 0 * (1 - s 0) + ∑ i : Fin k, cs i.succ * s i.succ * (1 - s i.succ) :=
        Fin.sum_univ_succ _
      have hc0_distribute :
          cs 0 * s 0 * (1 - s 0) =
            ∑ η : Fin k → Bool,
              (cs 0 * s 0 * (1 - s 0)) *
                ∏ i : Fin k, (if η i then s i.succ else 1 - s i.succ) := by
        rw [← Finset.mul_sum, sum_all_bool_weights k (fun i => s i.succ), mul_one]
      have hstep_le :
          (∑ ε : Fin (k + 1) → Bool, val ε * ∏ i : Fin (k + 1), (if ε i then s i else 1 - s i)) +
            cs 0 * s 0 * (1 - s 0) ≤
          ∑ η : Fin k → Bool,
            tOp (val (Fin.cons false η)) (val (Fin.cons true η)) (cs 0) *
              ∏ i : Fin k, (if η i then s i.succ else 1 - s i.succ) := by
        rw [hsum_split, hc0_distribute, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun η _ => ?_
        have hw_nn : 0 ≤ ∏ i : Fin k, (if η i then s i.succ else 1 - s i.succ) := by
          refine Finset.prod_nonneg fun i _ => ?_
          cases η i <;> simp <;> linarith [(hs i.succ).1, (hs i.succ).2]
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right
          (tOp_bound (val (Fin.cons false η)) (val (Fin.cons true η)) (cs 0) (s 0) (hcs 0) (hs 0))
          hw_nn
      have hih := elimCoords_ge k
        (fun η : Fin k → Bool => tOp (val (Fin.cons false η)) (val (Fin.cons true η)) (cs 0))
        (fun i : Fin k => cs i.succ) (fun i : Fin k => s i.succ)
        (fun i => hcs i.succ) (fun i => hs i.succ)
      rw [hcs_split]
      linarith

private lemma multilin_linear_dot {N : ℕ} (w s : Fin N → ℝ) :
    (∑ ε : Fin N → Bool,
      (∑ j : Fin N, if ε j then w j else 0) *
        ∏ i : Fin N, (if ε i then s i else 1 - s i)) =
      ∑ j : Fin N, w j * s j := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsplit : ∀ ε : Fin N → Bool,
      (if ε j then w j else 0) * (∏ i : Fin N, (if ε i then s i else 1 - s i)) =
        ((if ε j then w j * s j else 0)) *
          ∏ i ∈ (Finset.univ : Finset (Fin N)).erase j, (if ε i then s i else 1 - s i) := by
    intro ε
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    cases ε j
    · simp
    · simp; ring
  simp_rw [hsplit]
  have hpart : (Finset.univ : Finset (Fin N → Bool)) =
      (boolsBelow N N).filter (fun ε => ε j = true) ∪
      (boolsBelow N N).filter (fun ε => ε j = false) := by
    ext ε
    simp only [boolsBelow, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    cases ε j
    · exact Or.inr ⟨fun i hi => absurd i.2 (not_lt_of_ge hi), rfl⟩
    · exact Or.inl ⟨fun i hi => absurd i.2 (not_lt_of_ge hi), rfl⟩
  have hdisj : Disjoint ((boolsBelow N N).filter (fun ε => ε j = true))
      ((boolsBelow N N).filter (fun ε => ε j = false)) := by
    rw [Finset.disjoint_left]
    intro ε h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    rw [e1] at e2; cases e2
  rw [hpart, Finset.sum_union hdisj]
  have hzero : (∑ x ∈ (boolsBelow N N).filter (fun ε => ε j = false),
      (if x j then w j * s j else 0) *
        ∏ i ∈ Finset.univ.erase j, (if x i then s i else 1 - s i)) = 0 := by
    refine Finset.sum_eq_zero fun ε hε => ?_
    rw [(Finset.mem_filter.mp hε).2]; simp
  rw [hzero, add_zero]
  have htrue : (∑ x ∈ (boolsBelow N N).filter (fun ε => ε j = true),
      (if x j then w j * s j else 0) *
        ∏ i ∈ Finset.univ.erase j, (if x i then s i else 1 - s i)) =
      (w j * s j) * ∑ x ∈ (boolsBelow N N).filter (fun ε => ε j = true),
        ∏ i ∈ Finset.univ.erase j, (if x i then s i else 1 - s i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε hε => ?_
    rw [(Finset.mem_filter.mp hε).2]; simp
  rw [htrue]
  -- And `∑_{ε : ε j = true} ∏_{i ≠ j} w_i + ∑_{ε : ε j = false} ∏_{i ≠ j} w_i = 1`, with both sums equal!
  have hsame :
      (∑ x ∈ (boolsBelow N N).filter (fun ε => ε j = true),
        ∏ i ∈ Finset.univ.erase j, (if x i then s i else 1 - s i)) = 1 := by
    have htot := sum_all_bool_weights N (Function.update s j 1)
    rw [hpart, Finset.sum_union hdisj] at htot
    have hf0 : (∑ η ∈ (boolsBelow N N).filter (fun ε => ε j = false),
        ∏ i : Fin N, (if η i then Function.update s j 1 i else 1 - Function.update s j 1 i)) = 0 := by
      refine Finset.sum_eq_zero fun η hη => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), (Finset.mem_filter.mp hη).2]
      simp
    have ht1 : (∑ η ∈ (boolsBelow N N).filter (fun ε => ε j = true),
        ∏ i : Fin N, (if η i then Function.update s j 1 i else 1 - Function.update s j 1 i)) =
        ∑ η ∈ (boolsBelow N N).filter (fun ε => ε j = true),
          ∏ i ∈ Finset.univ.erase j, (if η i then s i else 1 - s i) := by
      refine Finset.sum_congr rfl fun η hη => ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), (Finset.mem_filter.mp hη).2]
      simp only [↓reduceIte, Function.update_self, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hf0, ht1, add_zero] at htot
    exact htot
  rw [hsame, mul_one]

/-- Soundness of permutation-ordered `T`-elimination combined with the `ρ`-slab inequality (eq. (25)). -/
theorem boundQSlab_sound
    {N : ℕ} (b : (Fin N → Bool) → ℝ) (c w s : Fin N → ℝ)
    (R_minus R_plus ρ : ℝ) (σ : Equiv.Perm (Fin N))
    (hc : ∀ j : Fin N, 0 ≤ c j)
    (hs : ∀ j : Fin N, s j ∈ Set.Icc (0 : ℝ) 1)
    (hslab_lo : R_minus ≤ ∑ j : Fin N, w j * s j)
    (hslab_hi : ∑ j : Fin N, w j * s j ≤ R_plus) :
    (∑ ε : Fin N → Bool, b ε * ∏ j : Fin N, (if ε j then s j else 1 - s j)) +
      (∑ j : Fin N, c j * s j * (1 - s j)) ≤
    ρ * (if 0 ≤ ρ then R_plus else R_minus) +
      elimCoords N
        (fun mask => b (mask ∘ σ.symm) - ρ * ∑ i : Fin N, if mask i then w (σ i) else 0)
        (c ∘ σ) := by
  have hrho_slab : ρ * (∑ j : Fin N, w j * s j) ≤ ρ * (if 0 ≤ ρ then R_plus else R_minus) := by
    by_cases hρ : 0 ≤ ρ
    · simp only [hρ, ↓reduceIte]; exact mul_le_mul_of_nonneg_left hslab_hi hρ
    · simp only [hρ, ↓reduceIte]; push Not at hρ
      exact mul_le_mul_of_nonpos_left hslab_lo hρ.le
  have hshift :
      (∑ ε : Fin N → Bool, b ε * ∏ j : Fin N, (if ε j then s j else 1 - s j)) -
        ρ * (∑ j : Fin N, w j * s j) =
      ∑ ε : Fin N → Bool,
        (b ε - ρ * ∑ j : Fin N, if ε j then w j else 0) *
          ∏ j : Fin N, (if ε j then s j else 1 - s j) := by
    rw [← multilin_linear_dot w s, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ε _ => by ring
  let permBool : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun ε => fun i => ε (σ i)
      invFun := fun mask => mask ∘ σ.symm
      left_inv := fun ε => by ext j; simp
      right_inv := fun mask => by ext i; simp }
  have hperm_sum :
      (∑ ε : Fin N → Bool,
        (b ε - ρ * ∑ j : Fin N, if ε j then w j else 0) *
          ∏ j : Fin N, (if ε j then s j else 1 - s j)) =
      ∑ mask : Fin N → Bool,
        (b (mask ∘ σ.symm) - ρ * ∑ i : Fin N, if mask i then w (σ i) else 0) *
          ∏ i : Fin N, (if mask i then s (σ i) else 1 - s (σ i)) := by
    refine Fintype.sum_equiv permBool _ _ fun ε => ?_
    have hcomp : (fun i => ε (σ i)) ∘ σ.symm = ε := by ext j; simp
    have hs1 : (∑ j : Fin N, if ε j then w j else 0) =
        ∑ i : Fin N, if permBool ε i then w (σ i) else 0 :=
      (Equiv.sum_comp σ (fun j => if ε j then w j else 0)).symm
    have hp1 : (∏ j : Fin N, (if ε j then s j else 1 - s j)) =
        ∏ i : Fin N, (if permBool ε i then s (σ i) else 1 - s (σ i)) :=
      (Equiv.prod_comp σ (fun j => if ε j then s j else 1 - s j)).symm
    have hb_eq : b (permBool ε ∘ σ.symm) = b ε := congrArg b hcomp
    rw [hb_eq, hs1, hp1]
  have hperm_c :
      (∑ j : Fin N, c j * s j * (1 - s j)) =
        ∑ i : Fin N, c (σ i) * s (σ i) * (1 - s (σ i)) :=
    (Equiv.sum_comp σ (fun j => c j * s j * (1 - s j))).symm
  have helim := elimCoords_ge N
    (fun mask => b (mask ∘ σ.symm) - ρ * ∑ i : Fin N, if mask i then w (σ i) else 0)
    (c ∘ σ) (s ∘ σ) (fun i => hc (σ i)) (fun i => hs (σ i))
  dsimp only [Function.comp] at helim
  linarith

/-! ## Section 6.3: Recursive Midpoint-Bisection Tree Coverage and Master Reduction -/

/-- Recursive midpoint-bisection tree over `[0, 7 / 2 - N / 8]^N`. -/
inductive SubdivTree (N : ℕ) where
  | split (j : Fin N) (left right : SubdivTree N)
  | empty
  | tail
  | interp (b : (Fin N → Bool) → ℝ) (M : Fin N → ℝ) (ρ : ℝ) (σ : Equiv.Perm (Fin N))

/-- Validity predicate for a `SubdivTree N` rooted at closed box `[a, a + w]` with target `< β`. -/
def SubdivTreeValid {N : ℕ} (a w : Fin N → ℝ) (β : ℝ) : SubdivTree N → Prop
  | .split j left right =>
      let hw := w j / 2
      SubdivTreeValid a (Function.update w j hw) β left ∧
        SubdivTreeValid (Function.update a j (a j + hw)) (Function.update w j hw) β right
  | .empty =>
      (N : ℝ) / 8 + (∑ j : Fin N, (a j + w j)) < (8 : ℝ) / N
  | .tail =>
      (7 / 2 : ℝ) ≤ (N : ℝ) / 8 + (∑ j : Fin N, a j)
  | .interp b M ρ σ =>
      (∀ j : Fin N, 0 ≤ M j) ∧
      (∀ (ε : Fin N → Bool) (α : Fin N → ℂ),
        (∀ r : Fin N, ‖α r‖ = 1) →
          ‖taylorCoeff (genAtomicInner (uToLam (fun j => a j + if ε j then w j else 0)) α) 8‖ ≤ b ε) ∧
      (∀ (j : Fin N) (x : ℝ),
        ((N - j.1 : ℕ) : ℝ) * uToLam a j ≤ x →
        x ≤ ((N - j.1 : ℕ) : ℝ) * uToLam (fun r => a r + w r) j →
          B2UpperAt x (M j)) ∧
      (let t0 : ℝ := (N : ℝ) / 8 + ∑ j : Fin N, a j
       let c : Fin N → ℝ := fun j => M j * (w j) ^ 2 / 2
       ρ * (if 0 ≤ ρ then (7 / 2 - t0) else ((8 : ℝ) / N - t0)) +
         elimCoords N
           (fun mask => b (mask ∘ σ.symm) - ρ * ∑ i : Fin N, if mask i then w (σ i) else 0)
           (c ∘ σ) < β)

/-- **Recursive Bisection Tree Soundness**:
every valid `SubdivTree N` on `[a, a + w]` certifies `‖taylorCoeff (genAtomicInner (uToLam u) α) 8‖ < β`
for all `u ∈ [a, a + w]` in the mass slab `8 / N ≤ N / 8 + ∑_j u_j < 7 / 2` and all `α ∈ 𝕋^N`. -/
theorem subdivTree_sound
    {N : ℕ} (hN : 0 < N) {β : ℝ} (hβ : (735 / 1000 : ℝ) ≤ β)
    (tree : SubdivTree N) :
    ∀ (a w : Fin N → ℝ),
      (∀ j : Fin N, 0 ≤ a j) →
      (∀ j : Fin N, 0 ≤ w j) →
      SubdivTreeValid a w β tree →
      ∀ (u : Fin N → ℝ),
        (∀ j : Fin N, u j ∈ Set.Icc (a j) (a j + w j)) →
        (8 : ℝ) / N ≤ (N : ℝ) / 8 + (∑ j : Fin N, u j) →
        (N : ℝ) / 8 + (∑ j : Fin N, u j) < 7 / 2 →
        ∀ (α : Fin N → ℂ), (∀ r : Fin N, ‖α r‖ = 1) →
          ‖taylorCoeff (genAtomicInner (uToLam u) α) 8‖ < β := by
  induction tree with
  | split j left right ihL ihR =>
    intro a w ha hw ⟨hL, hR⟩ u hu hslab_lo hslab_hi α hα
    let hwj : ℝ := w j / 2
    have h_upd_w : ∀ r : Fin N, 0 ≤ Function.update w j hwj r := by
      intro r; by_cases hr : r = j
      · subst hr; simp [hwj]; linarith [hw r]
      · rw [Function.update_of_ne hr]; exact hw r
    rcases le_total (u j) (a j + hwj) with hleft | hright
    · refine ihL a (Function.update w j hwj) ha h_upd_w hL u ?_ hslab_lo hslab_hi α hα
      intro r; by_cases hr : r = j
      · subst hr; simp [(hu r).1, hleft]
      · rw [Function.update_of_ne hr]; exact hu r
    · have haR : ∀ r : Fin N, 0 ≤ Function.update a j (a j + hwj) r := by
        intro r; by_cases hr : r = j
        · subst hr; simp [hwj]; linarith [ha r, hw r]
        · rw [Function.update_of_ne hr]; exact ha r
      refine ihR (Function.update a j (a j + hwj)) (Function.update w j hwj) haR h_upd_w hR
        u ?_ hslab_lo hslab_hi α hα
      intro r; by_cases hr : r = j
      · subst hr; simp only [Function.update_self]
        exact ⟨hright, by dsimp [hwj]; linarith [(hu r).2]⟩
      · simp only [Function.update_of_ne hr]; exact hu r
  | empty =>
    intro a w _ _ hemp u hu hslab_lo _ _ _
    exfalso
    unfold SubdivTreeValid at hemp
    have hsum_le : ∑ j : Fin N, u j ≤ ∑ j : Fin N, (a j + w j) :=
      Finset.sum_le_sum fun j _ => (hu j).2
    linarith
  | tail =>
    intro a w ha _ htail u hu _ _ α hα
    have hsum_ge : ∑ j : Fin N, a j ≤ ∑ j : Fin N, u j :=
      Finset.sum_le_sum fun j _ => (hu j).1
    have hu_nn : ∀ j : Fin N, 0 ≤ u j := fun j => le_trans (ha j) (hu j).1
    unfold SubdivTreeValid at htail
    have ht_ge : (7 / 2 : ℝ) ≤ ∑ j : Fin N, uToLam u j := by
      rw [sum_uToLam]; linarith
    have hp0 : genAtomicHerglotz (uToLam u) α 0 = ((∑ j : Fin N, uToLam u j : ℝ) : ℂ) := by
      unfold genAtomicHerglotz; simp [Complex.ofReal_sum]
    have hlam_pos : ∀ j : Fin N, 0 < uToLam u j :=
      fun j => lt_of_lt_of_le (by norm_num) (uToLam_ge_one_eighth hu_nn j)
    have hlt := herglotz_exp_eighth_lt_of_ge_seven_halves ht_ge
      (differentiableOn_genAtomicHerglotz (uToLam u) α hα) hp0
      (genAtomicHerglotz_re_pos hN (uToLam u) hlam_pos α hα)
    exact lt_of_lt_of_le hlt hβ
  | interp b M ρ σ =>
    intro a w ha hw ⟨hM_nn, hcorner, hb2, hub_lt⟩ u hu hslab_lo hslab_hi α hα
    let s : Fin N → ℝ := fun j => if w j = 0 then 0 else (u j - a j) / w j
    have hs_in : ∀ j : Fin N, s j ∈ Set.Icc (0 : ℝ) 1 := by
      intro j; dsimp [s]
      by_cases hw0 : w j = 0
      · simp [hw0]
      · simp only [hw0, ↓reduceIte]
        have hw_pos : 0 < w j := lt_of_le_of_ne (hw j) (Ne.symm hw0)
        refine ⟨div_nonneg (sub_nonneg.mpr (hu j).1) hw_pos.le,
          (div_le_one hw_pos).mpr (by linarith [(hu j).2])⟩
    have hu_eq : u = fun j => a j + s j * w j := by
      funext j; dsimp [s]
      by_cases hw0 : w j = 0
      · simp only [hw0, ↓reduceIte, mul_zero, add_zero]
        have h1 := (hu j).1; have h2 := (hu j).2; linarith
      · simp only [hw0, ↓reduceIte]
        rw [div_mul_cancel₀ _ hw0]; ring
    let Φ : (Fin N → ℝ) → ℂ := fun v => taylorCoeff (genAtomicInner (uToLam v) α) 8
    have hslice : ∀ (j : Fin N) (v : Fin N → ℝ),
        (∀ r : Fin N, v r ∈ Set.Icc (a r) (a r + w r)) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖Φ (Function.update v j (a j + t * w j)) -
            (((1 - t : ℝ) : ℂ) * Φ (Function.update v j (a j)) +
              (t : ℂ) * Φ (Function.update v j (a j + w j)))‖ ≤
            (M j * (w j) ^ 2 / 2) * t * (1 - t) := by
      intro j v hv t ht
      have hv_nn : ∀ r : Fin N, 0 ≤ v r := fun r => le_trans (ha r) (hv r).1
      obtain ⟨φ₁, φ₂, hd1, hd2, hφ2_le⟩ := gap_slice_hasDerivAt_and_second_deriv_le v hv_nn j α hα
      have hb2_slice : ∀ y ∈ Set.Icc (a j) (a j + w j), ‖φ₂ y‖ ≤ M j := by
        intro y hy
        let x : ℝ := ((N - j.1 : ℕ) : ℝ) * uToLam (Function.update v j 0) j + y
        have hx_eq : x = ((N - j.1 : ℕ) : ℝ) * uToLam (Function.update v j y) j := by
          dsimp [x]; unfold uToLam
          have hmem : j ∈ Finset.univ.filter (fun k : Fin N => k ≤ j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
          rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
          have herase :
              ∑ k ∈ (Finset.univ.filter (fun k : Fin N => k ≤ j)).erase j,
                  Function.update v j 0 k / ((N - k.1 : ℕ) : ℝ) =
                ∑ k ∈ (Finset.univ.filter (fun k : Fin N => k ≤ j)).erase j,
                  Function.update v j y k / ((N - k.1 : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            have hne : k ≠ j := Finset.ne_of_mem_erase hk
            simp [hne]
          rw [herase]
          simp only [Function.update_self, zero_div, zero_add]
          have hne : ((N - j.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt j.2)
          field_simp [hne]; ring
        have hlo_v : ∀ r : Fin N, a r ≤ Function.update v j y r := by
          intro r; by_cases hr : r = j
          · subst hr; simp [hy.1]
          · rw [Function.update_of_ne hr]; exact (hv r).1
        have hhi_v : ∀ r : Fin N, Function.update v j y r ≤ a r + w r := by
          intro r; by_cases hr : r = j
          · subst hr; simp [hy.2]
          · rw [Function.update_of_ne hr]; exact (hv r).2
        have hx_lo : ((N - j.1 : ℕ) : ℝ) * uToLam a j ≤ x := by
          rw [hx_eq]
          exact mul_le_mul_of_nonneg_left (uToLam_mono_box hlo_v j) (Nat.cast_nonneg _)
        have hx_hi : x ≤ ((N - j.1 : ℕ) : ℝ) * uToLam (fun r => a r + w r) j := by
          rw [hx_eq]
          exact mul_le_mul_of_nonneg_left (uToLam_mono_box hhi_v j) (Nat.cast_nonneg _)
        obtain ⟨rk, L, K, hLK⟩ := hb2 j x hx_lo hx_hi
        exact (hφ2_le y L K).trans hLK
      exact one_dim_c2_interp_error (hw j) (hM_nn j) hd1 hd2 hb2_slice ht
    have hml := multilin_interp_box_le Φ a w b M
      (fun ε => hcorner ε α hα) hslice hs_in hw
    let t0 : ℝ := (N : ℝ) / 8 + ∑ j : Fin N, a j
    have hw_dot : ∑ j : Fin N, w j * s j = (∑ j : Fin N, u j) - (∑ j : Fin N, a j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := congrFun hu_eq j
      linarith
    have hslab_lo' : (8 : ℝ) / N - t0 ≤ ∑ j : Fin N, w j * s j := by
      rw [hw_dot]; dsimp [t0]; linarith
    have hslab_hi' : ∑ j : Fin N, w j * s j ≤ 7 / 2 - t0 := by
      rw [hw_dot]; dsimp [t0]; linarith
    let c : Fin N → ℝ := fun j => M j * (w j) ^ 2 / 2
    have hc_nn : ∀ j : Fin N, 0 ≤ c j := fun j => by dsimp [c]; have := hM_nn j; positivity
    have hslab := boundQSlab_sound b c w s ((8 : ℝ) / N - t0) (7 / 2 - t0) ρ σ
      hc_nn hs_in hslab_lo' hslab_hi'
    change ‖Φ u‖ < β
    rw [hu_eq]
    exact lt_of_le_of_lt (hml.trans hslab) hub_lt

/-- Deficient-support bound for a single atom count `N` from a valid root `SubdivTree N` on
`[0, 7 / 2 - N / 8]^N` (removing the mass ordering convention via `Tuple.sort` and
`genAtomicInner_perm`). -/
theorem deficient_support_bound_of_tree
    {N : ℕ} (hN_pos : 0 < N) (hN_le7 : N ≤ 7)
    (tree : SubdivTree N)
    (hvalid : SubdivTreeValid (fun _ : Fin N => 0)
      (fun _ : Fin N => (7 / 2 : ℝ) - (N : ℝ) / 8) (7357 / 10000) tree) :
    ∀ cfg : AtomicConfig,
      cfg.N = N →
      (∀ j : Fin cfg.N, (1 / 8 : ℝ) ≤ cfg.mass j) →
      (8 : ℝ) / cfg.N ≤ (∑ j : Fin cfg.N, cfg.mass j) →
      (∑ j : Fin cfg.N, cfg.mass j) < 7 / 2 →
        ‖taylorCoeff (atomicInner cfg) 8‖ < 7357 / 10000 := by
  intro cfg hcfgN hmass_ge htot_ge htot_lt
  subst hcfgN
  let σ : Equiv.Perm (Fin cfg.N) := Tuple.sort cfg.mass
  let lam : Fin cfg.N → ℝ := cfg.mass ∘ σ
  let α : Fin cfg.N → ℂ := cfgAtom cfg ∘ σ
  have hα_norm : ∀ r : Fin cfg.N, ‖α r‖ = 1 := fun r => norm_cfgAtom cfg (σ r)
  have hlam_ge : ∀ j : Fin cfg.N, (1 / 8 : ℝ) ≤ lam j := fun j => hmass_ge (σ j)
  have hlam_mono : Monotone lam := Tuple.monotone_sort cfg.mass
  have hsum_lam : ∑ j : Fin cfg.N, lam j = ∑ j : Fin cfg.N, cfg.mass j :=
    Equiv.sum_comp σ cfg.mass
  let u : Fin cfg.N → ℝ := lamToU lam
  have hu_nn : ∀ k : Fin cfg.N, 0 ≤ u k := lamToU_nonneg hlam_ge hlam_mono
  have hu_lam : uToLam u = lam := uToLam_lamToU lam
  have hsum_u : (cfg.N : ℝ) / 8 + ∑ k : Fin cfg.N, u k = ∑ j : Fin cfg.N, cfg.mass j := by
    rw [← sum_uToLam u, hu_lam, hsum_lam]
  have hw_nn : ∀ _j : Fin cfg.N, 0 ≤ (7 / 2 : ℝ) - (cfg.N : ℝ) / 8 := by
    intro _
    have hN7 : (cfg.N : ℝ) ≤ 7 := by exact_mod_cast hN_le7
    linarith
  have hu_box : ∀ k : Fin cfg.N,
      u k ∈ Set.Icc (0 : ℝ) (0 + ((7 / 2 : ℝ) - (cfg.N : ℝ) / 8)) := by
    intro k
    refine ⟨hu_nn k, ?_⟩
    have hle_sum : u k ≤ ∑ r : Fin cfg.N, u r :=
      Finset.single_le_sum (fun r _ => hu_nn r) (Finset.mem_univ k)
    linarith
  have hlt := subdivTree_sound hN_pos (by norm_num : (735 / 1000 : ℝ) ≤ 7357 / 10000) tree
    (fun _ => 0) (fun _ => (7 / 2 : ℝ) - (cfg.N : ℝ) / 8)
    (fun _ => le_rfl) hw_nn hvalid u hu_box
    (by rw [hsum_u]; exact htot_ge) (by rw [hsum_u]; exact htot_lt) α hα_norm
  rw [hu_lam, genAtomicInner_perm cfg.mass (cfgAtom cfg) σ, ← atomicInner_eq_genAtomicInner cfg] at hlt
  exact hlt

/-- **Master Finite-Certificate Reduction for Krzyż's Conjecture at `n = 8`**:
given valid root bisection trees on `[0, 7 / 2 - N / 8]^N` with bound `< 7357 / 10000` for each
deficient atom count `N ∈ {3, 4, 5, 6, 7}`, Krzyż's Conjecture for `n = 8` (`KrzyzEighthBoundProp`)
holds unconditionally. -/
theorem krzyz_eighth_of_subdiv_trees
    (htrees : ∀ (N : ℕ), 3 ≤ N → N ≤ 7 →
      ∃ tree : SubdivTree N,
        SubdivTreeValid (fun _ : Fin N => 0)
          (fun _ : Fin N => (7 / 2 : ℝ) - (N : ℝ) / 8) (7357 / 10000) tree) :
    KrzyzEighthBoundProp := by
  refine krzyz_eighth_of_deficient_support_bound ?_
  intro cfg hN_ge3 hN_le7 hmass_ge htot_ge htot_lt
  obtain ⟨tree, hvalid⟩ := htrees cfg.N hN_ge3 hN_le7
  have hlt := deficient_support_bound_of_tree (by omega : 0 < cfg.N) hN_le7 tree hvalid
    cfg rfl hmass_ge htot_ge htot_lt
  exact (hlt.trans beta_lt_two_div_e).le

end TruthMines.KrzyzEighthExact
