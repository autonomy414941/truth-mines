module

public import TruthMines.Core.NumberTheory.Campana.LabelVariation
public import TruthMines.RankOneWonderfulCampana.DeterminantCount

/-!
# Exact Log-Manin asymptotic formula for Campana points on the rank-one wonderful compactification

Establishes the exact Log-Manin asymptotic formula with strictly positive leading constant
`leadingConstant m > 0` and explicit power-saving error term across all integer weights `m ≥ 2`
for Campana points of naive projective Weil height `≤ B` on the rank-one wonderful
compactification `(ℙ³_ℚ, (1 - 1/m) Q)` of `PGL₂`:
`#(campanaPoints m B) = C_m * B^{2 + 2/m} + O_m(B^{2 + 2/m - δ_m})`.
-/

open Filter Finset Real Topology TruthMines.Core.NumberTheory.Campana
open scoped BigOperators Classical

@[expose] public noncomputable section

namespace RankOneWonderfulCampana

/-! ## Section 1: Local squarefree Euler weights, Archimedean moment, and leading constant -/

/-- Local squarefree Euler factor at residual determinant coefficient `r`. -/
def residualWeight (r : ℕ) : ℝ :=
  (∑ d₁ ∈ r.divisors.filter Squarefree, 1 / (d₁ : ℝ)) *
    (∑' d₂ : ℕ, if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0)

/-- One-dimensional radial Archimedean integral `∫₀^{2^{1/m}} archWeight(u^m) du`. -/
def archMoment (m : ℕ) : ℝ :=
  ∫ u in (0)..((2 : ℝ) ^ (1 / (m : ℝ))), archWeight (u ^ m)

/-- Exact Log-Manin leading constant `C_m` for `(ℙ³_ℚ, (1 - 1/m) Q)` at weight `m ≥ 2`. -/
def leadingConstant (m : ℕ) : ℝ :=
  (6 / Real.pi ^ 2) * archMoment m *
    (∑' r : ℕ, if 1 ≤ r ∧ Residual m r then residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ)) else 0)

/-- Explicit power-saving exponent `δ_m > 0` for weight `m ≥ 2`. -/
def savingExponent (m : ℕ) : ℝ :=
  min (1 / 32 : ℝ) (1 / (4 * (m : ℝ) * ((m : ℝ) + 1)))

/-- Strict positivity of the power-saving exponent `savingExponent m` for all `m ≥ 2`. -/
theorem savingExponent_pos {m : ℕ} (hm : 2 ≤ m) : 0 < savingExponent m := by
  unfold savingExponent
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact lt_min (by norm_num) (by positivity)

private lemma summable_coprime_sqfree_inv_sq (r : ℕ) :
    Summable (fun d₂ : ℕ =>
      if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0) := by
  refine Summable.of_nonneg_of_le (fun d₂ => by split_ifs <;> positivity)
    (fun d₂ => ?_) hasSum_zeta_two.summable
  split_ifs
  · exact le_rfl
  · positivity

private lemma residualWeight_bounds {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ residualWeight r ∧ residualWeight r ≤ 3 * (r.divisors.card : ℝ) := by
  unfold residualWeight
  have h1_mem : 1 ∈ r.divisors.filter Squarefree :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd r, by omega⟩, squarefree_one⟩
  have hf1_ge : 1 ≤ ∑ d₁ ∈ r.divisors.filter Squarefree, 1 / (d₁ : ℝ) := by
    have hsub : ({1} : Finset ℕ) ⊆ r.divisors.filter Squarefree :=
      singleton_subset_iff.mpr h1_mem
    have hs := sum_le_sum_of_subset_of_nonneg hsub
      (f := fun d₁ : ℕ => 1 / (d₁ : ℝ)) (fun _ _ _ => by positivity)
    simpa using hs
  have hf1_le : ∑ d₁ ∈ r.divisors.filter Squarefree, 1 / (d₁ : ℝ) ≤ (r.divisors.card : ℝ) := by
    calc
      ∑ d₁ ∈ r.divisors.filter Squarefree, 1 / (d₁ : ℝ)
          ≤ ∑ _d₁ ∈ r.divisors.filter Squarefree, (1 : ℝ) := by
            refine sum_le_sum fun d₁ hd₁ => ?_
            have hd1_pos : (1 : ℝ) ≤ (d₁ : ℝ) := by
              exact_mod_cast Nat.pos_of_mem_divisors (mem_filter.mp hd₁).1
            exact div_le_one_of_le₀ hd1_pos (by positivity)
      _ ≤ (r.divisors.card : ℝ) := by
            rw [sum_const, nsmul_eq_mul, mul_one]
            exact_mod_cast card_filter_le r.divisors Squarefree
  have hsum2 := summable_coprime_sqfree_inv_sq r
  have hf2_ge : 1 ≤ ∑' d₂ : ℕ,
      if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0 := by
    have hs := hsum2.sum_le_tsum ({1} : Finset ℕ) (fun _ _ => by split_ifs <;> positivity)
    have h1_cond : 1 ≤ (1 : ℕ) ∧ Squarefree 1 ∧ Nat.Coprime 1 r :=
      ⟨le_rfl, squarefree_one, Nat.coprime_one_left r⟩
    simpa [h1_cond] using hs
  have hf2_le : (∑' d₂ : ℕ,
      if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0) ≤ 3 := by
    have hle_zeta : (∑' d₂ : ℕ,
        if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0) ≤
        ∑' d₂ : ℕ, 1 / (d₂ : ℝ) ^ 2 :=
      hsum2.tsum_le_tsum (fun d₂ => by split_ifs <;> [exact le_rfl; positivity])
        hasSum_zeta_two.summable
    rw [hasSum_zeta_two.tsum_eq] at hle_zeta
    have hpi4 := Real.pi_le_four
    have hpi_nn := Real.pi_pos.le
    nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Tail bound `≤ 1 / M` on the coprime squarefree reciprocal-square series for `M ≥ 1`. -/
private lemma abs_sum_coprime_sqfree_inv_sq_sub_tsum_le (r : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    |(∑ d₂ ∈ (Finset.Icc 1 M).filter (fun d₂ => Squarefree d₂ ∧ Nat.Coprime d₂ r),
        1 / (d₂ : ℝ) ^ 2) -
      (∑' d₂ : ℕ,
        if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0)| ≤
      1 / (M : ℝ) := by
  let g (d₂ : ℕ) : ℝ :=
    if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0
  have hg_nn : ∀ n, 0 ≤ g n := fun _ => by dsimp [g]; split_ifs <;> positivity
  have hsum_g := summable_coprime_sqfree_inv_sq r
  have hfin_eq :
      (∑ d₂ ∈ (Finset.Icc 1 M).filter (fun d₂ => Squarefree d₂ ∧ Nat.Coprime d₂ r),
        1 / (d₂ : ℝ) ^ 2) =
      ∑ d₂ ∈ Finset.range (M + 1), g d₂ := by
    rw [sum_filter]
    have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, sum_insert (by simp)]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, zero_add]
    refine sum_congr rfl fun d₂ hd₂ => ?_
    have hd1 : 1 ≤ d₂ := (mem_Icc.mp hd₂).1
    dsimp [g]
    by_cases hc : Squarefree d₂ ∧ Nat.Coprime d₂ r
    · rw [ite_eq_left hc, ite_eq_left ⟨hd1, hc⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2)]
  change |(∑ d₂ ∈ (Finset.Icc 1 M).filter (fun d₂ => Squarefree d₂ ∧ Nat.Coprime d₂ r),
      1 / (d₂ : ℝ) ^ 2) - ∑' d₂ : ℕ, g d₂| ≤ 1 / (M : ℝ)
  rw [hfin_eq, abs_sub_comm]
  have hle_tsum : ∑ d₂ ∈ Finset.range (M + 1), g d₂ ≤ ∑' d₂ : ℕ, g d₂ :=
    hsum_g.sum_le_tsum _ (fun x _ => hg_nn x)
  rw [abs_of_nonneg (sub_nonneg.mpr hle_tsum), sub_le_iff_le_add']
  -- Show every finite subset `F : Finset ℕ` has `∑ x ∈ F, g x ≤ (∑ range (M + 1), g) + 1 / M`!
  refine Real.tsum_le_of_sum_le hg_nn fun F => ?_
  let R : ℕ := max M (F.sup id)
  have hMR : M ≤ R := le_max_left M _
  have hF_sub : F ⊆ Finset.range (R + 1) := by
    intro x hx
    rw [mem_range]
    have hx_le : x ≤ F.sup id := Finset.le_sup (f := id) hx
    have : F.sup id ≤ R := le_max_right M _
    omega
  have hsplit_R : Finset.range (R + 1) = Finset.range (M + 1) ∪ Finset.Icc (M + 1) R := by
    ext x; simp only [mem_range, mem_union, mem_Icc]; omega
  have hdisj_R : Disjoint (Finset.range (M + 1)) (Finset.Icc (M + 1) R) := by
    rw [disjoint_left]; intro x h1 h2; rw [mem_range] at h1; rw [mem_Icc] at h2; omega
  have htel_tail : ∀ K : ℕ, M ≤ K →
      ∑ n ∈ Finset.Icc (M + 1) K, 1 / (n : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / (K : ℝ) := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base =>
      have hem : Finset.Icc (M + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hem, sum_empty, sub_self]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : M + 1 ≤ k + 1)]
      have hstep : 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        rw [div_sub_div _ _ hk_pos.ne' hk1_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith
      linarith
  have hR_pos : 0 ≤ 1 / (R : ℝ) := by positivity
  calc
    ∑ x ∈ F, g x ≤ ∑ x ∈ Finset.range (R + 1), g x :=
      sum_le_sum_of_subset_of_nonneg hF_sub (fun x _ _ => hg_nn x)
    _ = (∑ x ∈ Finset.range (M + 1), g x) + (∑ x ∈ Finset.Icc (M + 1) R, g x) := by
      rw [hsplit_R, sum_union hdisj_R]
    _ ≤ (∑ x ∈ Finset.range (M + 1), g x) + (∑ x ∈ Finset.Icc (M + 1) R, 1 / (x : ℝ) ^ 2) := by
      refine add_le_add_right (sum_le_sum fun x _ => ?_) _
      dsimp [g]; split_ifs <;> [exact le_rfl; positivity]
    _ ≤ (∑ x ∈ Finset.range (M + 1), g x) + 1 / (M : ℝ) := by
      linarith [htel_tail R hMR]

/-! ## Section 2: Convergence of `Residual m` Dirichlet series and `leadingConstant_pos` -/

/-- Convergence of `∑_{r : Residual m r} r^{-σ}` for all `σ > 1 / (m + 1)` (`m ≥ 2`). -/
private lemma summable_residual_rpow {m : ℕ} (hm : 2 ≤ m) {σ : ℝ}
    (hσ : 1 / ((m : ℝ) + 1) < σ) :
    Summable (fun r : ℕ => if 1 ≤ r ∧ Residual m r then (r : ℝ) ^ (-σ) else 0) := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hσ_pos : 0 < σ := lt_trans (by positivity) hσ
  have hexp_gt1 : 1 < ((m : ℝ) + 1) * σ := (div_lt_iff₀' hm1_pos).mp hσ
  have hzeta_sum : Summable (fun n : ℕ => (n : ℝ) ^ (-(((m : ℝ) + 1) * σ))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  let S₀ : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(((m : ℝ) + 1) * σ))
  let f (r : ℕ) : ℝ := if 1 ≤ r ∧ Residual m r then (r : ℝ) ^ (-σ) else 0
  have hf_nn : 0 ≤ f := fun r => by dsimp [f]; split_ifs <;> positivity
  -- Finite Euler-product upper bound over any finite set `S` of primes:
  have heuler : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → ∀ (R : ℕ),
      (∑ r ∈ (Finset.Icc 1 R).filter (fun r => Residual m r ∧ r.primeFactors ⊆ S),
        (r : ℝ) ^ (-σ)) ≤
      ∏ p ∈ S, (1 + (m : ℝ) * (p : ℝ) ^ (-(((m : ℝ) + 1) * σ))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ R
      rw [prod_empty]
      have hsub1 : (Finset.Icc 1 R).filter (fun r => Residual m r ∧ r.primeFactors ⊆ ∅) ⊆ {1} := by
        intro r hr
        obtain ⟨hrI, _, hpf⟩ := mem_filter.mp hr
        have hr1 : 1 ≤ r := (mem_Icc.mp hrI).1
        rw [mem_singleton]
        by_contra hne1
        obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne1
        have hmem : p ∈ (∅ : Finset ℕ) := hpf (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩)
        simp at hmem
      calc
        ∑ r ∈ (Finset.Icc 1 R).filter (fun r => Residual m r ∧ r.primeFactors ⊆ ∅), (r : ℝ) ^ (-σ)
            ≤ ∑ r ∈ ({1} : Finset ℕ), (r : ℝ) ^ (-σ) :=
              sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ => by positivity)
        _ = 1 := by simp
    | @insert p S hp_not ih =>
      intro hprimes R
      have hp : p.Prime := hprimes p (mem_insert_self p S)
      have hS_primes : ∀ q ∈ S, q.Prime := fun q hq => hprimes q (mem_insert_of_mem hq)
      rw [prod_insert hp_not]
      let Res_in := (Finset.Icc 1 R).filter (fun r => Residual m r ∧ r.primeFactors ⊆ insert p S)
      let Res_S := (Finset.Icc 1 R).filter (fun r => Residual m r ∧ r.primeFactors ⊆ S)
      let Exps : Finset ℕ := insert 0 (Finset.Icc (m + 1) (2 * m - 1))
      -- Inject `r ∈ Res_in` into `Res_S ×ˢ Exps` via `r ↦ (r / p^(v_p(r)), v_p(r))`!
      have hinj_sum :
          ∑ r ∈ Res_in, (r : ℝ) ^ (-σ) ≤
            ∑ pair ∈ Res_S ×ˢ Exps, (pair.1 : ℝ) ^ (-σ) * ((p ^ pair.2 : ℕ) : ℝ) ^ (-σ) := by
        have hrew : ∑ r ∈ Res_in, (r : ℝ) ^ (-σ) =
            ∑ pair ∈ Res_in.image (fun r => (r / p ^ (r.factorization p), r.factorization p)),
              (pair.1 : ℝ) ^ (-σ) * ((p ^ pair.2 : ℕ) : ℝ) ^ (-σ) := by
          rw [sum_image]
          · refine sum_congr rfl fun r hr => ?_
            have hr_eq : (r / p ^ (r.factorization p)) * p ^ (r.factorization p) = r :=
              Nat.div_mul_cancel (Nat.ordProj_dvd r p)
            dsimp
            rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, hr_eq]
          · intro r₁ hr₁ r₂ hr₂ he
            dsimp at he
            obtain ⟨hq_eq, he_eq⟩ := Prod.mk.inj he
            have h1 : (r₁ / p ^ (r₁.factorization p)) * p ^ (r₁.factorization p) = r₁ :=
              Nat.div_mul_cancel (Nat.ordProj_dvd r₁ p)
            have h2 : (r₂ / p ^ (r₂.factorization p)) * p ^ (r₂.factorization p) = r₂ :=
              Nat.div_mul_cancel (Nat.ordProj_dvd r₂ p)
            rw [← h1, ← h2, hq_eq, he_eq]
        rw [hrew]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro pair hpair
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hpair
        obtain ⟨hrI, hres_r, hpf_r⟩ := mem_filter.mp hr
        rw [mem_Icc] at hrI
        let e := r.factorization p
        let r₀ := r / p ^ e
        have hdvd_pe : p ^ e ∣ r := Nat.ordProj_dvd r p
        have hr_eq : r₀ * p ^ e = r := Nat.div_mul_cancel hdvd_pe
        have hr₀_pos : 1 ≤ r₀ := Nat.div_pos (Nat.le_of_dvd hrI.1 hdvd_pe) (pow_pos hp.pos e)
        have hr₀_le : r₀ ≤ R := (Nat.div_le_self r (p ^ e)).trans hrI.2
        have hp_not_r₀ : ¬ (p ∣ r₀) := Nat.not_dvd_ordCompl hp (by omega)
        have hval_r₀ (q : ℕ) : r₀.factorization q = if q = p then 0 else r.factorization q := by
          by_cases hqp : q = p
          · subst hqp
            rw [ite_eq_left rfl]
            by_contra hne0
            exact hp_not_r₀ ((hp.dvd_iff_one_le_factorization (by omega)).mpr (by omega))
          · rw [ite_eq_right hqp]
            have hf_mul := congrArg (fun f => f q)
              (Nat.factorization_mul (by omega : r₀ ≠ 0) (pow_ne_zero e hp.ne_zero))
            rw [hr_eq] at hf_mul
            simp only [Finsupp.add_apply, Nat.Prime.factorization_pow hp,
              Finsupp.single_apply, ite_eq_right (Ne.symm hqp), add_zero] at hf_mul
            exact hf_mul.symm
        have hres_r₀ : Residual m r₀ := by
          intro q
          rw [hval_r₀ q]
          by_cases hqp : q = p
          · rw [ite_eq_left hqp]; exact Or.inl rfl
          · rw [ite_eq_right hqp]; exact hres_r q
        have hpf_r₀ : r₀.primeFactors ⊆ S := by
          intro q hq
          obtain ⟨hq_pr, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq
          have hqp : q ≠ p := fun heq => hp_not_r₀ (heq ▸ hq_dvd)
          have hq_r : q ∣ r := hq_dvd.trans ⟨p ^ e, hr_eq.symm⟩
          have hmem_in : q ∈ insert p S := hpf_r (Nat.mem_primeFactors.mpr ⟨hq_pr, hq_r, by omega⟩)
          exact (mem_insert.mp hmem_in).resolve_left hqp
        have he_mem : e ∈ Exps := by
          dsimp [Exps, e]
          rcases hres_r p with h0 | ⟨h1, h2⟩
          · exact mem_insert.mpr (Or.inl h0)
          · exact mem_insert.mpr (Or.inr (mem_Icc.mpr ⟨by omega, by omega⟩))
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hr₀_pos, hr₀_le⟩, hres_r₀, hpf_r₀⟩, he_mem⟩
      -- Factor `∑_{Res_S ×ˢ Exps}` and bound `∑_{e ∈ Exps} (p^e)^{-σ} ≤ 1 + m * p^{-(m + 1) σ}`!
      have hexp_sum :
          ∑ e ∈ Exps, ((p ^ e : ℕ) : ℝ) ^ (-σ) ≤
            1 + (m : ℝ) * (p : ℝ) ^ (-(((m : ℝ) + 1) * σ)) := by
        dsimp [Exps]
        rw [sum_insert (by simp only [mem_Icc]; omega), pow_zero, Nat.cast_one, Real.one_rpow]
        have he_le (e : ℕ) (he : e ∈ Finset.Icc (m + 1) (2 * m - 1)) :
            ((p ^ e : ℕ) : ℝ) ^ (-σ) ≤ (p : ℝ) ^ (-(((m : ℝ) + 1) * σ)) := by
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
          have he_ge : (m : ℝ) + 1 ≤ (e : ℝ) := by
            have : m + 1 ≤ e := (mem_Icc.mp he).1
            exact_mod_cast this
          rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) e,
            ← Real.rpow_mul (Nat.cast_nonneg p)]
          exact Real.rpow_le_rpow_of_exponent_le hp1 (by nlinarith)
        calc
          1 + ∑ e ∈ Finset.Icc (m + 1) (2 * m - 1), ((p ^ e : ℕ) : ℝ) ^ (-σ)
              ≤ 1 + ∑ _e ∈ Finset.Icc (m + 1) (2 * m - 1), (p : ℝ) ^ (-(((m : ℝ) + 1) * σ)) :=
                add_le_add_right (sum_le_sum he_le) 1
          _ = 1 + (#(Finset.Icc (m + 1) (2 * m - 1)) : ℝ) * (p : ℝ) ^ (-(((m : ℝ) + 1) * σ)) := by
                rw [sum_const, nsmul_eq_mul]
          _ ≤ 1 + (m : ℝ) * (p : ℝ) ^ (-(((m : ℝ) + 1) * σ)) := by
                have hcard_le : #(Finset.Icc (m + 1) (2 * m - 1)) ≤ m := by
                  rw [Nat.card_Icc]; omega
                have hcard_r : (#(Finset.Icc (m + 1) (2 * m - 1)) : ℝ) ≤ (m : ℝ) := by
                  exact_mod_cast hcard_le
                exact add_le_add_right
                  (mul_le_mul_of_nonneg_right hcard_r (by positivity)) 1
      have hprod_factor :
          ∑ pair ∈ Res_S ×ˢ Exps, (pair.1 : ℝ) ^ (-σ) * ((p ^ pair.2 : ℕ) : ℝ) ^ (-σ) =
            (∑ r₀ ∈ Res_S, (r₀ : ℝ) ^ (-σ)) * (∑ e ∈ Exps, ((p ^ e : ℕ) : ℝ) ^ (-σ)) := by
        rw [sum_product]; dsimp only; rw [← sum_mul_sum]
      rw [hprod_factor] at hinj_sum
      calc
        ∑ r ∈ Res_in, (r : ℝ) ^ (-σ)
            ≤ (∑ r₀ ∈ Res_S, (r₀ : ℝ) ^ (-σ)) * (∑ e ∈ Exps, ((p ^ e : ℕ) : ℝ) ^ (-σ)) := hinj_sum
        _ ≤ (∏ q ∈ S, (1 + (m : ℝ) * (q : ℝ) ^ (-(((m : ℝ) + 1) * σ)))) *
              (1 + (m : ℝ) * (p : ℝ) ^ (-(((m : ℝ) + 1) * σ))) :=
              mul_le_mul (ih hS_primes R) hexp_sum
                (sum_nonneg fun _ _ => by positivity)
                (prod_nonneg fun _ _ => by positivity)
        _ = (1 + (m : ℝ) * (p : ℝ) ^ (-(((m : ℝ) + 1) * σ))) *
              ∏ q ∈ S, (1 + (m : ℝ) * (q : ℝ) ^ (-(((m : ℝ) + 1) * σ))) := mul_comm _ _
  -- Bound any finite subset `F : Finset ℕ` by `Real.exp ((m : ℝ) * S₀)`:
  refine summable_of_sum_le (c := Real.exp ((m : ℝ) * S₀)) hf_nn fun F => ?_
  let R : ℕ := max 1 (F.sup id)
  let P_R := (Finset.Icc 2 R).filter Nat.Prime
  have hF_le : ∑ r ∈ F, f r ≤
      ∑ r ∈ (Finset.Icc 1 R).filter (fun r => Residual m r ∧ r.primeFactors ⊆ P_R),
        (r : ℝ) ^ (-σ) := by
    have h1 : ∑ r ∈ F, f r = ∑ r ∈ F.filter (fun r => 1 ≤ r ∧ Residual m r), (r : ℝ) ^ (-σ) := by
      dsimp [f]; rw [sum_filter]
    rw [h1]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro r hr
    obtain ⟨hrF, hr1, hres⟩ := by simpa [and_assoc] using mem_filter.mp hr
    have hrR : r ≤ R := (Finset.le_sup (f := id) hrF).trans (le_max_right 1 _)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hr1, hrR⟩, hres, fun p hp => ?_⟩
    obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.two_le, (Nat.le_of_dvd hr1 hp_dvd).trans hrR⟩, hp_pr⟩
  calc
    ∑ r ∈ F, f r
        ≤ ∏ p ∈ P_R, (1 + (m : ℝ) * (p : ℝ) ^ (-(((m : ℝ) + 1) * σ))) :=
          hF_le.trans (heuler P_R (fun _ hp => (mem_filter.mp hp).2) R)
    _ ≤ ∏ p ∈ P_R, Real.exp ((m : ℝ) * (p : ℝ) ^ (-(((m : ℝ) + 1) * σ))) := by
          gcongr with p _
          linarith [Real.add_one_le_exp ((m : ℝ) * (p : ℝ) ^ (-(((m : ℝ) + 1) * σ)))]
    _ = Real.exp ((m : ℝ) * ∑ p ∈ P_R, (p : ℝ) ^ (-(((m : ℝ) + 1) * σ))) := by
          rw [← Real.exp_sum, mul_sum]
    _ ≤ Real.exp ((m : ℝ) * S₀) := by
          rw [Real.exp_le_exp]
          exact mul_le_mul_of_nonneg_left
            (hzeta_sum.sum_le_tsum P_R (fun _ _ => by positivity)) (Nat.cast_nonneg m)

/-- Summability of the leading-constant residual series `∑_r residualWeight(r) * r^{-1/m}`. -/
private lemma summable_residualWeight_div_m {m : ℕ} (hm : 2 ≤ m) :
    Summable (fun r : ℕ =>
      if 1 ≤ r ∧ Residual m r then residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ)) else 0) := by
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let ε : ℝ := 1 / (4 * (m : ℝ) * ((m : ℝ) + 1))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C_d, hCd_pos, hCd⟩ := divisor_card_le_rpow hε_pos
  let σ : ℝ := 1 / (m : ℝ) - ε
  have hσ_gt : 1 / ((m : ℝ) + 1) < σ := by
    dsimp [σ, ε]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    field_simp [hm_pos.ne', hm1_pos.ne']
    nlinarith
  have hbase := (summable_residual_rpow hm hσ_gt).mul_left (3 * C_d)
  refine Summable.of_nonneg_of_le
    (fun r => by
      split_ifs with h
      · exact mul_nonneg (zero_le_one.trans (residualWeight_bounds h.1).1) (by positivity)
      · exact le_rfl)
    (fun r => ?_) hbase
  split_ifs with h
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast h.1
    calc
      residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))
          ≤ (3 * (r.divisors.card : ℝ)) * (r : ℝ) ^ (-1 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (residualWeight_bounds h.1).2 (by positivity)
      _ ≤ (3 * (C_d * (r : ℝ) ^ ε)) * (r : ℝ) ^ (-1 / (m : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hCd r h.1) (by norm_num)) (by positivity)
      _ = 3 * C_d * ((r : ℝ) ^ ε * (r : ℝ) ^ (-1 / (m : ℝ))) := by ring
      _ = 3 * C_d * (r : ℝ) ^ (-σ) := by
            rw [← Real.rpow_add hr_pos]; dsimp [σ]; ring_nf
  · simp

/-- Antitonicity of `u ↦ archWeight (u ^ m)` on `[0, ∞)`. -/
private lemma archWeight_pow_antitoneOn (m : ℕ) :
    AntitoneOn (fun u : ℝ => archWeight (u ^ m)) (Set.Ici 0) := by
  intro u hu v hv huv
  exact archWeight_antitoneOn (pow_nonneg hu m) (pow_nonneg hv m) (pow_le_pow_left₀ hu huv m)

/-- Strict positivity of the Log-Manin leading constant `leadingConstant m` for all `m ≥ 2`. -/
theorem leadingConstant_pos {m : ℕ} (hm : 2 ≤ m) : 0 < leadingConstant m := by
  unfold leadingConstant
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  -- 1. `0 < archMoment m`:
  have hmom_pos : 0 < archMoment m := by
    unfold archMoment
    let U : ℝ := (2 : ℝ) ^ (1 / (m : ℝ))
    have h1_le_U : 1 ≤ U := Real.one_le_rpow (by norm_num) (by positivity)
    have hanti := archWeight_pow_antitoneOn m
    have hint_01 : IntervalIntegrable (fun u : ℝ => archWeight (u ^ m)) MeasureTheory.volume 0 1 := by
      refine (hanti.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact fun x hx => hx.1
    have hint_1U : IntervalIntegrable (fun u : ℝ => archWeight (u ^ m)) MeasureTheory.volume 1 U := by
      refine (hanti.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le h1_le_U]
      exact fun x hx => zero_le_one.trans hx.1
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_1U]
    have hnonneg_1U : 0 ≤ ∫ u in (1)..U, archWeight (u ^ m) :=
      intervalIntegral.integral_nonneg h1_le_U fun u hu =>
        archWeight_nonneg (pow_nonneg (zero_le_one.trans hu.1) m)
    have hw1_pos : 0 < archWeight 1 := archWeight_pos_of_lt_two zero_le_one one_lt_two
    have hge_01 : archWeight 1 ≤ ∫ u in (0)..1, archWeight (u ^ m) := by
      have hconst : ∫ _u in (0 : ℝ)..1, archWeight 1 = archWeight 1 := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hint_01
        fun u hu => ?_
      have hum_le1 : u ^ m ≤ 1 := pow_le_one₀ hu.1 hu.2
      exact archWeight_antitoneOn (pow_nonneg hu.1 m) zero_le_one hum_le1
    linarith
  -- 2. `0 < ∑'_r ...`:
  have hser_pos : 0 < ∑' r : ℕ,
      if 1 ≤ r ∧ Residual m r then residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ)) else 0 := by
    have hsum := summable_residualWeight_div_m hm
    have hs := hsum.sum_le_tsum ({1} : Finset ℕ) (fun r _ => by
      split_ifs with h
      · exact mul_nonneg (zero_le_one.trans (residualWeight_bounds h.1).1) (by positivity)
      · exact le_rfl)
    have h1_cond : 1 ≤ (1 : ℕ) ∧ Residual m 1 := ⟨le_rfl, residual_one m⟩
    have hrw1 : 1 ≤ residualWeight 1 := (residualWeight_bounds le_rfl).1
    simp only [sum_singleton, ite_eq_left h1_cond, Nat.cast_one, Real.one_rpow, mul_one] at hs
    linarith
  have h6pi_pos : (0 : ℝ) < 6 / Real.pi ^ 2 := by positivity
  exact mul_pos (mul_pos h6pi_pos hmom_pos) hser_pos


/-! ## Section 3: Residual stratification, radial Riemann summation, and power-saving asymptotic -/

private lemma sqfree_dvd_of_prime_dvd {d t : ℕ} (hd : Squarefree d)
    (hp_dvd : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ t) : d ∣ t := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases eq_or_ne d 0 with rfl | hd0
    · exact (hd.ne_zero rfl).elim
    rcases eq_or_ne d 1 with rfl | hd1
    · exact one_dvd t
    let p : ℕ := d.minFac
    have hp : p.Prime := Nat.minFac_prime hd1
    have hpd : p ∣ d := Nat.minFac_dvd d
    let d' : ℕ := d / p
    have hmul : p * d' = d := Nat.mul_div_cancel' hpd
    have hd'_lt : d' < d := Nat.div_lt_self (Nat.pos_of_ne_zero hd0) hp.one_lt
    have hd'_sq : Squarefree d' := hd.squarefree_of_dvd ⟨p, by rw [mul_comm, hmul]⟩
    have hp_not_d' : ¬ p ∣ d' := by
      intro hdiv
      have hpp : p * p ∣ d := by rw [← hmul]; exact mul_dvd_mul_left p hdiv
      exact Nat.squarefree_iff_prime_squarefree.mp hd p hp hpp
    have hcop : Nat.Coprime p d' := hp.coprime_iff_not_dvd.mpr hp_not_d'
    have hd'_dvd_t : d' ∣ t := ih d' hd'_lt hd'_sq fun q hq hqd' =>
      hp_dvd q hq (hqd'.trans ⟨p, by rw [mul_comm, hmul]⟩)
    rw [← hmul]
    exact hcop.mul_dvd_of_dvd_of_dvd (hp_dvd p hp hpd) hd'_dvd_t

private lemma sqfree_mul_of_coprime {d₁ d₂ : ℕ} (hc : Nat.Coprime d₁ d₂)
    (h₁ : Squarefree d₁) (h₂ : Squarefree d₂) : Squarefree (d₁ * d₂) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp ⟨k, hk⟩
  have hp_dvd : p ∣ d₁ * d₂ := ⟨p * k, by linarith⟩
  rcases hp.dvd_mul.mp hp_dvd with hd₁ | hd₂
  · have hnot₂ : ¬ p ∣ d₂ := fun hd₂ =>
      hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd₁ hd₂)
    have hcp : Nat.Coprime (p * p) d₂ :=
      (hp.coprime_iff_not_dvd.mpr hnot₂).mul_left (hp.coprime_iff_not_dvd.mpr hnot₂)
    exact Nat.squarefree_iff_prime_squarefree.mp h₁ p hp
      (hcp.dvd_of_dvd_mul_right ⟨k, hk⟩)
  · have hnot₁ : ¬ p ∣ d₁ := fun hd₁ =>
      hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd₁ hd₂)
    have hcp : Nat.Coprime (p * p) d₁ :=
      (hp.coprime_iff_not_dvd.mpr hnot₁).mul_left (hp.coprime_iff_not_dvd.mpr hnot₁)
    exact Nat.squarefree_iff_prime_squarefree.mp h₂ p hp
      (hcp.dvd_of_dvd_mul_left ⟨k, hk⟩)

/-- Multiplicative splitting of the squarefree reciprocal-divisor sum on `r * t ^ m` (`m ≥ 1`). -/
private lemma sqfree_div_mul_pow_eq {m r t : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    (∑ d ∈ (r * t ^ m).divisors.filter Squarefree, 1 / (d : ℝ)) =
      (∑ d₁ ∈ r.divisors.filter Squarefree, 1 / (d₁ : ℝ)) *
        (∑ d₂ ∈ t.divisors.filter (fun d₂ => Squarefree d₂ ∧ Nat.Coprime d₂ r), 1 / (d₂ : ℝ)) := by
  let A := r.divisors.filter Squarefree
  let B := t.divisors.filter (fun d₂ => Squarefree d₂ ∧ Nat.Coprime d₂ r)
  let C := (r * t ^ m).divisors.filter Squarefree
  change (∑ d ∈ C, 1 / (d : ℝ)) =
    (∑ d₁ ∈ A, 1 / (d₁ : ℝ)) * (∑ d₂ ∈ B, 1 / (d₂ : ℝ))
  rw [sum_mul_sum, ← sum_product']
  symm
  refine sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ ?_
  · rintro ⟨d₁, d₂⟩ hp
    obtain ⟨hA, hB⟩ := mem_product.mp hp
    obtain ⟨hd₁_div, hd₁_sq⟩ := mem_filter.mp hA
    obtain ⟨hd₂_div, hd₂_sq, hd₂_cop⟩ := mem_filter.mp hB
    have hd₁_r : d₁ ∣ r := Nat.dvd_of_mem_divisors hd₁_div
    have hd₂_t : d₂ ∣ t := Nat.dvd_of_mem_divisors hd₂_div
    have hc12 : Nat.Coprime d₁ d₂ := (hd₂_cop.coprime_dvd_right hd₁_r).symm
    have hrt_pos : 0 < r * t ^ m := Nat.mul_pos hr (pow_pos ht m)
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hrt_pos.ne'⟩,
      sqfree_mul_of_coprime hc12 hd₁_sq hd₂_sq⟩
    exact mul_dvd_mul hd₁_r (dvd_pow hd₂_t (by omega))
  · rintro ⟨d₁, d₂⟩ hp ⟨e₁, e₂⟩ hq (heq : d₁ * d₂ = e₁ * e₂)
    obtain ⟨hA₁, hB₁⟩ := mem_product.mp hp
    obtain ⟨hA₂, hB₂⟩ := mem_product.mp hq
    have hd₁_r : d₁ ∣ r := Nat.dvd_of_mem_divisors (mem_filter.mp hA₁).1
    have he₁_r : e₁ ∣ r := Nat.dvd_of_mem_divisors (mem_filter.mp hA₂).1
    have hd₂_cop : Nat.Coprime d₂ r := (mem_filter.mp hB₁).2.2
    have he₂_cop : Nat.Coprime e₂ r := (mem_filter.mp hB₂).2.2
    have hgcd_eq : ∀ {u v : ℕ}, u ∣ r → Nat.Coprime v r → u = Nat.gcd (u * v) r := by
      intro u v hur hvr
      apply Nat.dvd_antisymm
      · exact Nat.dvd_gcd (dvd_mul_right u v) hur
      · have hcg : Nat.Coprime (Nat.gcd (u * v) r) v :=
          hvr.symm.coprime_dvd_left (Nat.gcd_dvd_right _ _)
        exact hcg.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
    have h1 : d₁ = e₁ := by
      rw [hgcd_eq hd₁_r hd₂_cop, heq, ← hgcd_eq he₁_r he₂_cop]
    subst h1
    have hd₁_pos : 0 < d₁ := Nat.pos_of_mem_divisors (mem_filter.mp hA₁).1
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hd₁_pos heq)
  · intro d hdC
    obtain ⟨hd_div, hd_sq⟩ := mem_filter.mp hdC
    have hd_rt : d ∣ r * t ^ m := Nat.dvd_of_mem_divisors hd_div
    let d₁ : ℕ := Nat.gcd d r
    let d₂ : ℕ := d / d₁
    have hd₁_d : d₁ ∣ d := Nat.gcd_dvd_left d r
    have hd₁_r : d₁ ∣ r := Nat.gcd_dvd_right d r
    have hmul : d₁ * d₂ = d := Nat.mul_div_cancel' hd₁_d
    have hd₁_sq : Squarefree d₁ := hd_sq.squarefree_of_dvd hd₁_d
    have hd₂_sq : Squarefree d₂ := hd_sq.squarefree_of_dvd ⟨d₁, by rw [mul_comm, hmul]⟩
    have hd₂_cop : Nat.Coprime d₂ r := by
      refine Nat.coprime_of_dvd' fun p hp hp_d₂ hp_r => ?_
      have hp_d : p ∣ d := by rw [← hmul]; exact dvd_mul_of_dvd_right hp_d₂ d₁
      have hp_d₁ : p ∣ d₁ := Nat.dvd_gcd hp_d hp_r
      have hpp : p * p ∣ d := by rw [← hmul]; exact mul_dvd_mul hp_d₁ hp_d₂
      exact (Nat.squarefree_iff_prime_squarefree.mp hd_sq p hp hpp).elim
    have hd₂_rtm : d₂ ∣ r * t ^ m := dvd_trans ⟨d₁, by rw [mul_comm, hmul]⟩ hd_rt
    have hd₂_tm : d₂ ∣ t ^ m := hd₂_cop.dvd_of_dvd_mul_left hd₂_rtm
    have hd₂_t : d₂ ∣ t := sqfree_dvd_of_prime_dvd hd₂_sq fun p hp hp_d₂ =>
      hp.dvd_of_dvd_pow (hp_d₂.trans hd₂_tm)
    refine ⟨(d₁, d₂), mem_product.mpr ⟨?_, ?_⟩, hmul⟩
    · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁_r, by omega⟩, hd₁_sq⟩
    · exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd₂_t, by omega⟩, hd₂_sq, hd₂_cop⟩
  · rintro ⟨d₁, d₂⟩ _
    push_cast
    exact one_div_mul_one_div (d₁ : ℝ) (d₂ : ℝ)

private def stepOf (m N r : ℕ) : ℝ :=
  (r : ℝ) ^ (1 / (m : ℝ)) / (N : ℝ) ^ (2 / (m : ℝ))

private def cutoffOf (m N r : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ (1 / (m : ℝ)) / stepOf m N r⌉₊ + 1

private lemma stepOf_pos {m N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) :
    0 < stepOf m N r := by
  unfold stepOf
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  positivity

private lemma stepOf_pow_eq {m N r : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    (u * stepOf m N r) ^ m = u ^ m * ((r : ℝ) / (N : ℝ) ^ 2) := by
  unfold stepOf
  rw [mul_pow, div_pow]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have h1 : ((r : ℝ) ^ (1 / (m : ℝ))) ^ m = (r : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg r),
      one_div_mul_cancel hm_ne, Real.rpow_one]
  have h2 : ((N : ℝ) ^ (2 / (m : ℝ))) ^ m = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
      div_mul_cancel₀ 2 hm_ne, Real.rpow_ofNat]
  rw [h1, h2]

private lemma two_rpow_inv_pow {m : ℕ} (hm : 1 ≤ m) :
    ((2 : ℝ) ^ (1 / (m : ℝ))) ^ m = 2 := by
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    one_div_mul_cancel hm_ne, Real.rpow_one]

private lemma cutoffOf_bounds {m N r : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N)
    (hr1 : 1 ≤ r) (hr_le : r ≤ 2 * N ^ 2) :
    1 ≤ cutoffOf m N r ∧
      (2 : ℝ) ^ (1 / (m : ℝ)) ≤ (cutoffOf m N r : ℝ) * stepOf m N r ∧
      cutoffOf m N r ≤ 3 * N ∧
      (cutoffOf m N r : ℝ) ≤ 6 * (N : ℝ) ^ (2 / (m : ℝ)) * (r : ℝ) ^ (-1 / (m : ℝ)) := by
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hr1_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hstep_pos : 0 < stepOf m N r := stepOf_pos hN hr1
  let X : ℝ := (2 : ℝ) ^ (1 / (m : ℝ)) / stepOf m N r
  have h1 : 1 ≤ cutoffOf m N r := by unfold cutoffOf; omega
  have h2 : (2 : ℝ) ^ (1 / (m : ℝ)) ≤ (cutoffOf m N r : ℝ) * stepOf m N r := by
    refine (div_le_iff₀ hstep_pos).mp ?_
    change X ≤ (cutoffOf m N r : ℝ)
    unfold cutoffOf
    push_cast
    linarith [Nat.le_ceil X]
  have h2_le2 : (2 : ℝ) ^ (1 / (m : ℝ)) ≤ 2 :=
    Real.rpow_le_self_of_one_le (by norm_num) ((div_le_one hm_pos).mpr (by linarith))
  have h3 : cutoffOf m N r ≤ 3 * N := by
    have hr_pow_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ (1 / (m : ℝ)) :=
      Real.one_le_rpow hr1_r (by positivity)
    have hN_pow_le : (N : ℝ) ^ (2 / (m : ℝ)) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (2 / (m : ℝ)) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 ((div_le_one hm_pos).mpr hm_r)
        _ = (N : ℝ) := Real.rpow_one _
    have hstep_ge : 1 / (N : ℝ) ≤ stepOf m N r := by
      unfold stepOf
      exact div_le_div₀ (by positivity) hr_pow_ge1 (by positivity) hN_pow_le
    have hX_le : X ≤ ((2 * N : ℕ) : ℝ) := by
      dsimp [X]
      push_cast
      calc (2 : ℝ) ^ (1 / (m : ℝ)) / stepOf m N r
          ≤ 2 / (1 / (N : ℝ)) := div_le_div₀ (by norm_num) h2_le2 (by positivity) hstep_ge
        _ = 2 * (N : ℝ) := by field_simp
    have hceil_le : ⌈X⌉₊ ≤ 2 * N := Nat.ceil_le.mpr hX_le
    unfold cutoffOf
    change ⌈X⌉₊ + 1 ≤ 3 * N
    omega
  have h4 : (cutoffOf m N r : ℝ) ≤ 6 * (N : ℝ) ^ (2 / (m : ℝ)) * (r : ℝ) ^ (-1 / (m : ℝ)) := by
    have hstep_le : stepOf m N r ≤ (2 : ℝ) ^ (1 / (m : ℝ)) := by
      unfold stepOf
      rw [div_le_iff₀ (by positivity)]
      have hr_le_r : (r : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hr_le
      calc (r : ℝ) ^ (1 / (m : ℝ))
          ≤ (2 * (N : ℝ) ^ 2) ^ (1 / (m : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg r) hr_le_r (by positivity)
        _ = (2 : ℝ) ^ (1 / (m : ℝ)) * ((N : ℝ) ^ 2) ^ (1 / (m : ℝ)) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (1 / (m : ℝ)) * (N : ℝ) ^ (2 / (m : ℝ)) := by
            rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul (by positivity)]
            congr 2; ring
    have hX_ge1 : 1 ≤ X := by dsimp [X]; exact (one_le_div hstep_pos).mpr hstep_le
    have hceil_lt : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    have hKr_le3X : (cutoffOf m N r : ℝ) ≤ 3 * X := by
      unfold cutoffOf; change ((⌈X⌉₊ + 1 : ℕ) : ℝ) ≤ 3 * X; push_cast; linarith
    calc (cutoffOf m N r : ℝ)
        ≤ 3 * ((2 : ℝ) ^ (1 / (m : ℝ)) / stepOf m N r) := hKr_le3X
      _ ≤ 3 * (2 / stepOf m N r) := by gcongr
      _ = 6 * ((N : ℝ) ^ (2 / (m : ℝ)) / (r : ℝ) ^ (1 / (m : ℝ))) := by
          unfold stepOf
          have hr_ne : (r : ℝ) ^ (1 / (m : ℝ)) ≠ 0 := by positivity
          have hN_ne : (N : ℝ) ^ (2 / (m : ℝ)) ≠ 0 := by positivity
          field_simp [hr_ne, hN_ne]; norm_num
      _ = 6 * (N : ℝ) ^ (2 / (m : ℝ)) * (r : ℝ) ^ (-1 / (m : ℝ)) := by
          rw [div_eq_mul_inv, ← mul_assoc, ← Real.rpow_neg (Nat.cast_nonneg r)]
          congr 2; ring
  exact ⟨h1, h2, h3, h4⟩

/-- Residual-coefficient stratification of `#(campanaPoints m B)` across `(r, t)` (`n = r * t ^ m`). -/
private lemma card_campanaPoints_eq_residual_sum {m : ℕ} (hm : 2 ≤ m) {B : ℝ} (hB : 1 ≤ B) :
    (#(campanaPoints m B) : ℝ) =
      ∑ r ∈ (Finset.Icc 1 (2 * ⌊B⌋₊ ^ 2)).filter (Residual m),
        ∑ t ∈ Finset.Icc 1 (cutoffOf m ⌊B⌋₊ r), (primCount (r * t ^ m) ⌊B⌋₊ : ℝ) := by
  let N : ℕ := ⌊B⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hB)
  have hm_pos : 0 < m := by omega
  rw [card_campanaPoints_eq_sum_primCount m (zero_le_one.trans hB)]
  change ((∑ n ∈ (Finset.Icc 1 (2 * N ^ 2)).filter (Full m), primCount n N : ℕ) : ℝ) =
    ∑ r ∈ (Finset.Icc 1 (2 * N ^ 2)).filter (Residual m),
      ∑ t ∈ Finset.Icc 1 (cutoffOf m N r), (primCount (r * t ^ m) N : ℝ)
  norm_cast
  let D := (Finset.Icc 1 (2 * N ^ 2)).filter (Full m)
  let R_set := (Finset.Icc 1 (2 * N ^ 2)).filter (Residual m)
  let S_all := R_set.sigma fun r => Finset.Icc 1 (cutoffOf m N r)
  let S_sub := S_all.filter fun rt => rt.1 * rt.2 ^ m ≤ 2 * N ^ 2
  conv_rhs => rw [sum_sigma']
  have hzero : ∑ rt ∈ S_sub, primCount (rt.1 * rt.2 ^ m) N =
      ∑ rt ∈ S_all, primCount (rt.1 * rt.2 ^ m) N := by
    refine sum_subset (filter_subset _ _) fun rt hrt hnot => ?_
    have hgt : 2 * N ^ 2 < rt.1 * rt.2 ^ m := by
      rw [mem_filter] at hnot; push Not at hnot; exact hnot hrt
    unfold primCount primDetSet
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro M hbox ⟨_, hdet⟩
    have hle := Mat2.detNat_le_two_mul_sq (mem_boxMatrices.mp hbox)
    have hdn : M.detNat = rt.1 * rt.2 ^ m := by
      unfold Mat2.detNat; rw [hdet, Int.natAbs_natCast]
    omega
  rw [← hzero]
  symm
  refine sum_bij (fun rt _ => rt.1 * rt.2 ^ m) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨r, t⟩ hrt
    obtain ⟨hS, hle⟩ := mem_filter.mp hrt
    obtain ⟨hrR, htI⟩ := mem_sigma.mp hS
    obtain ⟨hrI, hr_res⟩ := mem_filter.mp hrR
    have hr1 : 1 ≤ r := (mem_Icc.mp hrI).1
    have ht1 : 1 ≤ t := (mem_Icc.mp htI).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hr1 (pow_pos ht1 m), hle⟩,
      hr_res.full hr1 t⟩
  · rintro ⟨r₁, t₁⟩ h₁ ⟨r₂, t₂⟩ h₂ (heq : r₁ * t₁ ^ m = r₂ * t₂ ^ m)
    obtain ⟨hS₁, _⟩ := mem_filter.mp h₁
    obtain ⟨hS₂, _⟩ := mem_filter.mp h₂
    obtain ⟨hrR₁, htI₁⟩ := mem_sigma.mp hS₁
    obtain ⟨hrR₂, htI₂⟩ := mem_sigma.mp hS₂
    obtain ⟨hr_eq, ht_eq⟩ := residual_inj hm_pos
      (mem_Icc.mp (mem_filter.mp hrR₁).1).1 (mem_Icc.mp htI₁).1
      (mem_Icc.mp (mem_filter.mp hrR₂).1).1 (mem_Icc.mp htI₂).1
      (mem_filter.mp hrR₁).2 (mem_filter.mp hrR₂).2 heq
    subst hr_eq; subst ht_eq; rfl
  · intro n hnD
    obtain ⟨hnI, hn_full⟩ := mem_filter.mp hnD
    obtain ⟨hn1, hn_le⟩ := mem_Icc.mp hnI
    let r : ℕ := coeff m n
    let t : ℕ := root m n
    have hr_pos : 0 < r := coeff_pos m n
    have ht_pos : 0 < t := root_pos m n
    have hr_res : Residual m r := coeff_residual m n
    have hdec : r * t ^ m = n := decompose hm_pos hn1 hn_full
    have hr_le : r ≤ 2 * N ^ 2 := by
      calc r = r * 1 := (mul_one r).symm
        _ ≤ r * t ^ m := Nat.mul_le_mul_left r (Nat.one_le_pow m t ht_pos)
        _ = n := hdec
        _ ≤ 2 * N ^ 2 := hn_le
    have ht_le_K : t ≤ cutoffOf m N r := by
      by_contra hgt
      push Not at hgt
      have hb := cutoffOf_bounds hm hN1 hr_pos hr_le
      have hstep_pos : 0 < stepOf m N r := stepOf_pos hN1 hr_pos
      have ht_gt_K : (cutoffOf m N r : ℝ) < (t : ℝ) := by exact_mod_cast hgt
      have hmul_gt : (2 : ℝ) ^ (1 / (m : ℝ)) < (t : ℝ) * stepOf m N r :=
        lt_of_le_of_lt hb.2.1 (mul_lt_mul_of_pos_right ht_gt_K hstep_pos)
      have hpow_gt : ((2 : ℝ) ^ (1 / (m : ℝ))) ^ m < ((t : ℝ) * stepOf m N r) ^ m :=
        pow_lt_pow_left₀ hmul_gt (by positivity) hm_pos.ne'
      rw [two_rpow_inv_pow (by omega), stepOf_pow_eq (by omega)] at hpow_gt
      have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
      have hrt_gt : 2 * (N : ℝ) ^ 2 < (r : ℝ) * (t : ℝ) ^ m := by
        have hdiv_gt : (2 : ℝ) < ((r : ℝ) * (t : ℝ) ^ m) / (N : ℝ) ^ 2 := by
          refine hpow_gt.trans_eq (by ring)
        exact (lt_div_iff₀ hN2_pos).mp hdiv_gt
      have hrt_le : (r : ℝ) * (t : ℝ) ^ m ≤ 2 * (N : ℝ) ^ 2 := by
        have : r * t ^ m ≤ 2 * N ^ 2 := hdec.le.trans hn_le
        exact_mod_cast this
      linarith
    refine ⟨⟨r, t⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨?_, ?_⟩, hdec.le.trans hn_le⟩, hdec⟩
    · exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hr_pos, hr_le⟩, hr_res⟩
    · exact mem_Icc.mpr ⟨ht_pos, ht_le_K⟩

/-- Radial Riemann-sum and local Euler-factor approximation over `1 ≤ t ≤ cutoffOf m N r`. -/
private lemma t_sum_archWeight_approx {m r N : ℕ} (hm : 2 ≤ m)
    (hr1 : 1 ≤ r) (hr_le : r ≤ 2 * N ^ 2) (hN : 1 ≤ N) :
    |((6 / Real.pi ^ 2) * (N : ℝ) ^ 2 *
        ∑ t ∈ Finset.Icc 1 (cutoffOf m N r),
          archWeight (((r * t ^ m : ℕ) : ℝ) / (N : ℝ) ^ 2) *
            (∑ d ∈ (r * t ^ m).divisors.filter Squarefree, 1 / (d : ℝ))) -
      (6 / Real.pi ^ 2) * archMoment m *
        (residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))) *
          (N : ℝ) ^ (2 + 2 / (m : ℝ))| ≤
      64 * (r.divisors.card : ℝ) * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 := by
  let K : ℕ := cutoffOf m N r
  let δ : ℝ := stepOf m N r
  have hδ_pos : 0 < δ := stepOf_pos hN hr1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  obtain ⟨hK1, hK_ge, hK_le3N, _⟩ := cutoffOf_bounds hm hN hr1 hr_le
  let P (d₂ : ℕ) : Prop := Squarefree d₂ ∧ Nat.Coprime d₂ r
  let S₁ : ℝ := ∑ d₁ ∈ r.divisors.filter Squarefree, 1 / (d₁ : ℝ)
  -- Step 1: Factor `S₁` and swap `(t, d₂)` into `(d₂, s)` (`t = d₂ * s`).
  have hswap :
      (∑ t ∈ Finset.Icc 1 K,
        archWeight (((r * t ^ m : ℕ) : ℝ) / (N : ℝ) ^ 2) *
          (∑ d ∈ (r * t ^ m).divisors.filter Squarefree, 1 / (d : ℝ))) =
      S₁ * ∑ d₂ ∈ (Finset.Icc 1 K).filter P,
        (1 / (d₂ : ℝ)) *
          ∑ s ∈ Finset.Icc 1 (K / d₂), archWeight (((s : ℝ) * ((d₂ : ℝ) * δ)) ^ m) := by
    have ht_rw (t : ℕ) (ht : t ∈ Finset.Icc 1 K) :
        archWeight (((r * t ^ m : ℕ) : ℝ) / (N : ℝ) ^ 2) *
          (∑ d ∈ (r * t ^ m).divisors.filter Squarefree, 1 / (d : ℝ)) =
        S₁ * (archWeight (((t : ℝ) * δ) ^ m) *
          ∑ d₂ ∈ t.divisors.filter P, 1 / (d₂ : ℝ)) := by
      rw [sqfree_div_mul_pow_eq (by omega) hr1 (mem_Icc.mp ht).1]
      have harg : (((r * t ^ m : ℕ) : ℝ) / (N : ℝ) ^ 2) = ((t : ℝ) * δ) ^ m := by
        dsimp [δ]; rw [stepOf_pow_eq (by omega)]; push_cast; ring
      rw [harg]; dsimp [S₁, P]; ring
    rw [sum_congr rfl ht_rw, ← mul_sum]
    congr 1
    simp_rw [mul_sum]
    rw [sum_sigma', sum_sigma']
    refine sum_bij (fun td _ => ⟨td.2, td.1 / td.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨t, d₂⟩ htd
      obtain ⟨htI, hd₂_f⟩ := mem_sigma.mp htd
      obtain ⟨ht1, htK⟩ := mem_Icc.mp htI
      obtain ⟨hd₂_div, hd₂_P⟩ := mem_filter.mp hd₂_f
      have hd₂_pos : 0 < d₂ := Nat.pos_of_mem_divisors hd₂_div
      have hd₂_t : d₂ ∣ t := Nat.dvd_of_mem_divisors hd₂_div
      have hd₂_le_t : d₂ ≤ t := Nat.le_of_dvd ht1 hd₂_t
      refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd₂_pos, hd₂_le_t.trans htK⟩, hd₂_P⟩,
        mem_Icc.mpr ⟨Nat.div_pos hd₂_le_t hd₂_pos, Nat.div_le_div_right htK⟩⟩
    · rintro ⟨t₁, d₁⟩ h₁ ⟨t₂, d₂⟩ h₂ heq
      simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨rfl, hdiv_eq⟩ := heq
      have hdiv₁ : d₁ ∣ t₁ := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp h₁).2).1
      have hdiv₂ : d₁ ∣ t₂ := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp h₂).2).1
      have ht_eq : t₁ = t₂ := by
        rw [← Nat.mul_div_cancel' hdiv₁, eq_of_heq hdiv_eq, Nat.mul_div_cancel' hdiv₂]
      subst ht_eq; rfl
    · rintro ⟨d₂, s⟩ hds
      obtain ⟨hd₂_f, hsI⟩ := mem_sigma.mp hds
      obtain ⟨hd₂I, hd₂_P⟩ := mem_filter.mp hd₂_f
      obtain ⟨hd₂1, _⟩ := mem_Icc.mp hd₂I
      obtain ⟨hs1, hs_le⟩ := mem_Icc.mp hsI
      have hmul_pos : 1 ≤ d₂ * s := Nat.mul_pos hd₂1 hs1
      have hmul_le : d₂ * s ≤ K :=
        (Nat.mul_le_mul_left d₂ hs_le).trans (Nat.mul_div_le K d₂)
      refine ⟨⟨d₂ * s, d₂⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right d₂ s,
          Nat.pos_iff_ne_zero.mp hmul_pos⟩, hd₂_P⟩⟩, ?_⟩
      ext
      · rfl
      · exact heq_of_eq (Nat.mul_div_right s hd₂1)
    · rintro ⟨t, d₂⟩ htd
      have hd₂_t : d₂ ∣ t := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_sigma.mp htd).2).1
      have hts : (t : ℝ) = ((t / d₂ : ℕ) : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast (Nat.div_mul_cancel hd₂_t).symm
      rw [hts]; ring_nf
  -- Step 2: Single-`d₂` Riemann sum bound `≤ 16 / d₂`.
  let U : ℝ := (2 : ℝ) ^ (1 / (m : ℝ))
  have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  have hinner_d₂ (d₂ : ℕ) (hd₂ : d₂ ∈ (Finset.Icc 1 K).filter P) :
      |(1 / (d₂ : ℝ)) *
          (∑ s ∈ Finset.Icc 1 (K / d₂), archWeight (((s : ℝ) * ((d₂ : ℝ) * δ)) ^ m)) -
        (archMoment m / δ) * (1 / (d₂ : ℝ) ^ 2)| ≤ 16 / (d₂ : ℝ) := by
    have hd₂1 : 1 ≤ d₂ := (mem_Icc.mp (mem_filter.mp hd₂).1).1
    have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast hd₂1
    let M' : ℕ := K / d₂ + 1
    let h : ℝ := (d₂ : ℝ) * δ
    have hh_pos : 0 < h := mul_pos hd₂_pos hδ_pos
    have hK_lt : K < M' * d₂ := by
      have hdm := (Nat.div_add_mod K d₂).symm
      have hmod := Nat.mod_lt K (by omega : 0 < d₂)
      dsimp [M']; nlinarith
    have hU_le_Mh : U ≤ (M' : ℝ) * h := by
      have hKr_le : (K : ℝ) ≤ (M' : ℝ) * (d₂ : ℝ) := by exact_mod_cast hK_lt.le
      calc U ≤ (K : ℝ) * δ := hK_ge
        _ ≤ ((M' : ℝ) * (d₂ : ℝ)) * δ := mul_le_mul_of_nonneg_right hKr_le hδ_pos.le
        _ = (M' : ℝ) * h := by dsimp [h]; ring
    have hMh_pow_ge2 : 2 ≤ ((M' : ℝ) * h) ^ m := by
      calc (2 : ℝ) = U ^ m := (two_rpow_inv_pow (by omega)).symm
        _ ≤ ((M' : ℝ) * h) ^ m := pow_le_pow_left₀ hU_nn hU_le_Mh m
    have hsum_ext :
        (∑ s ∈ Finset.Icc 1 (K / d₂), archWeight (((s : ℝ) * h) ^ m)) =
        ∑ s ∈ Finset.Icc 1 M', archWeight (((s : ℝ) * h) ^ m) := by
      dsimp [M']
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos (K / d₂))]
      have hz : archWeight ((((K / d₂ + 1 : ℕ) : ℝ) * h) ^ m) = 0 :=
        archWeight_eq_zero_of_two_le hMh_pow_ge2
      rw [hz, add_zero]
    have hint_ext : (∫ u in (0)..((M' : ℝ) * h), archWeight (u ^ m)) = archMoment m := by
      unfold archMoment
      change (∫ u in (0)..((M' : ℝ) * h), archWeight (u ^ m)) = ∫ u in (0)..U, archWeight (u ^ m)
      have hanti := archWeight_pow_antitoneOn m
      have hi1 : IntervalIntegrable (fun u : ℝ => archWeight (u ^ m)) MeasureTheory.volume 0 U := by
        refine (hanti.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le hU_nn]
        exact fun x hx => hx.1
      have hi2 : IntervalIntegrable (fun u : ℝ => archWeight (u ^ m))
          MeasureTheory.volume U ((M' : ℝ) * h) := by
        refine (hanti.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le hU_le_Mh]
        exact fun x hx => hU_nn.trans hx.1
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hz : (∫ u in U..((M' : ℝ) * h), archWeight (u ^ m)) = 0 := by
        have hcongr : Set.EqOn (fun u : ℝ => archWeight (u ^ m)) (fun _ => 0)
            (Set.uIcc U ((M' : ℝ) * h)) := by
          rw [Set.uIcc_of_le hU_le_Mh]
          intro u hu
          refine archWeight_eq_zero_of_two_le ?_
          calc (2 : ℝ) = U ^ m := (two_rpow_inv_pow (by omega)).symm
            _ ≤ u ^ m := pow_le_pow_left₀ hU_nn hu.1 m
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [hz, add_zero]
    have hriem := abs_riemann_sub_integral_of_antitoneOn (f := fun u : ℝ => archWeight (u ^ m))
      hh_pos (by norm_num : (0 : ℝ) ≤ 16) M'
      ((archWeight_pow_antitoneOn m).mono fun x hx => hx.1)
      (archWeight_le_sixteen (pow_nonneg le_rfl m))
      (archWeight_nonneg (pow_nonneg (by positivity) m))
    rw [hint_ext, ← hsum_ext] at hriem
    let S_s : ℝ := ∑ s ∈ Finset.Icc 1 (K / d₂), archWeight (((s : ℝ) * h) ^ m)
    have hscale :
        (1 / (d₂ : ℝ)) * S_s - (archMoment m / δ) * (1 / (d₂ : ℝ) ^ 2) =
        (1 / ((d₂ : ℝ) ^ 2 * δ)) * (h * S_s - archMoment m) := by
      dsimp [h]; field_simp [hd₂_pos.ne', hδ_pos.ne']
    change |(1 / (d₂ : ℝ)) * S_s - (archMoment m / δ) * (1 / (d₂ : ℝ) ^ 2)| ≤ 16 / (d₂ : ℝ)
    rw [hscale, abs_mul, abs_of_pos (by positivity : 0 < 1 / ((d₂ : ℝ) ^ 2 * δ))]
    calc
      (1 / ((d₂ : ℝ) ^ 2 * δ)) * |h * S_s - archMoment m|
          ≤ (1 / ((d₂ : ℝ) ^ 2 * δ)) * (h * 16) :=
            mul_le_mul_of_nonneg_left hriem (by positivity)
      _ = 16 / (d₂ : ℝ) := by dsimp [h]; field_simp [hd₂_pos.ne', hδ_pos.ne']
  -- Step 3: Sum over `d₂ ≤ K` and add the `d₂ > K` tail (`≤ 16`).
  have hlog_N_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_r
  have hlogK_le : 1 + Real.log (K : ℝ) ≤ 3 * (1 + Real.log (N : ℝ)) := by
    have h1 : Real.log (K : ℝ) ≤ Real.log (3 * (N : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hK1) (by exact_mod_cast hK_le3N)
    have h2 : Real.log (3 * (N : ℝ)) = Real.log 3 + Real.log (N : ℝ) :=
      Real.log_mul (by norm_num) hN_pos.ne'
    have h3 : Real.log 3 ≤ 2 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    linarith
  have hd₂_riem_sum :
      |(∑ d₂ ∈ (Finset.Icc 1 K).filter P,
          (1 / (d₂ : ℝ)) *
            ∑ s ∈ Finset.Icc 1 (K / d₂), archWeight (((s : ℝ) * ((d₂ : ℝ) * δ)) ^ m)) -
        (archMoment m / δ) * (∑ d₂ ∈ (Finset.Icc 1 K).filter P, 1 / (d₂ : ℝ) ^ 2)| ≤
      48 * (1 + Real.log (N : ℝ)) := by
    rw [mul_sum, ← sum_sub_distrib]
    calc
      |∑ d₂ ∈ (Finset.Icc 1 K).filter P, _|
          ≤ ∑ d₂ ∈ (Finset.Icc 1 K).filter P, (16 / (d₂ : ℝ)) :=
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum hinner_d₂)
      _ ≤ ∑ d₂ ∈ Finset.Icc 1 K, (16 / (d₂ : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = 16 * ∑ d₂ ∈ Finset.Icc 1 K, (d₂ : ℝ)⁻¹ := by
            simp_rw [div_eq_mul_inv, ← mul_sum]
      _ ≤ 16 * (1 + Real.log (K : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (TruthMines.Core.NumberTheory.Sieve.sum_inv_le_log K hK1) (by norm_num)
      _ ≤ 48 * (1 + Real.log (N : ℝ)) := by linarith
  have hmom_nn : 0 ≤ archMoment m :=
    intervalIntegral.integral_nonneg hU_nn fun u hu => archWeight_nonneg (pow_nonneg hu.1 m)
  have hmom_le : archMoment m ≤ 16 * U := by
    unfold archMoment
    have hi : IntervalIntegrable (fun u : ℝ => archWeight (u ^ m)) MeasureTheory.volume 0 U := by
      refine ((archWeight_pow_antitoneOn m).mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hU_nn]
      exact fun x hx => hx.1
    have hc : (∫ _u in (0 : ℝ)..U, (16 : ℝ)) = 16 * U := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    rw [← hc]
    exact intervalIntegral.integral_mono_on hU_nn hi intervalIntegrable_const fun u hu =>
      archWeight_le_sixteen (pow_nonneg hu.1 m)
  have hd₂_tail :
      |(archMoment m / δ) * (∑ d₂ ∈ (Finset.Icc 1 K).filter P, 1 / (d₂ : ℝ) ^ 2) -
        (archMoment m / δ) *
          (∑' d₂ : ℕ, if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0)| ≤
      16 * (1 + Real.log (N : ℝ)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hmom_nn hδ_pos.le)]
    have htail := abs_sum_coprime_sqfree_inv_sq_sub_tsum_le r hK1
    calc
      (archMoment m / δ) *
          |(∑ d₂ ∈ (Finset.Icc 1 K).filter P, 1 / (d₂ : ℝ) ^ 2) -
            (∑' d₂ : ℕ, if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0)|
          ≤ (archMoment m / δ) * (1 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left htail (div_nonneg hmom_nn hδ_pos.le)
      _ = archMoment m / ((K : ℝ) * δ) := by
            have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
            field_simp [hδ_pos.ne', hK_pos.ne']
      _ ≤ (16 * U) / U := by
            have hU_pos : 0 < U := by dsimp [U]; positivity
            exact div_le_div₀ (by positivity) hmom_le hU_pos hK_ge
      _ = 16 := by
            have hU_ne : U ≠ 0 := by dsimp [U]; positivity
            field_simp [hU_ne]
      _ ≤ 16 * (1 + Real.log (N : ℝ)) := by linarith
  -- Step 4: Combine with `S₁ ≤ τ(r)` and `(6 / π²) ≤ 1`!
  have hpi_ge6 : (6 : ℝ) ≤ Real.pi ^ 2 := by
    have hs := hasSum_zeta_two.summable.sum_le_tsum ({1} : Finset ℕ) (fun _ _ => by positivity)
    rw [hasSum_zeta_two.tsum_eq] at hs
    have h1 : (1 : ℝ) ≤ Real.pi ^ 2 / 6 := by simpa using hs
    linarith
  have h6pi_le1 : 6 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hpi_ge6
  have hS₁_nn : 0 ≤ S₁ := sum_nonneg fun _ _ => by positivity
  have hS₁_le : S₁ ≤ (r.divisors.card : ℝ) := by
    calc S₁ ≤ ∑ _d₁ ∈ r.divisors.filter Squarefree, (1 : ℝ) := by
          refine sum_le_sum fun d₁ hd₁ => ?_
          have : (1 : ℝ) ≤ (d₁ : ℝ) := by
            exact_mod_cast Nat.pos_of_mem_divisors (mem_filter.mp hd₁).1
          exact div_le_one_of_le₀ this (by positivity)
      _ ≤ (r.divisors.card : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_filter_le r.divisors Squarefree
  have hN_scale : (N : ℝ) ^ 2 / δ = (r : ℝ) ^ (-1 / (m : ℝ)) * (N : ℝ) ^ (2 + 2 / (m : ℝ)) := by
    dsimp [δ, stepOf]
    rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg r)]
    have hN2 : (N : ℝ) ^ 2 * (N : ℝ) ^ (2 / (m : ℝ)) = (N : ℝ) ^ (2 + 2 / (m : ℝ)) := by
      rw [← Real.rpow_ofNat (N : ℝ) 2, ← Real.rpow_add hN_pos]
    rw [hN2]
    have hex : -(1 / (m : ℝ)) = -1 / (m : ℝ) := by ring
    rw [hex, mul_comm]
  have hmain_id :
      (6 / Real.pi ^ 2) * (N : ℝ) ^ 2 *
        (S₁ * ((archMoment m / δ) *
          (∑' d₂ : ℕ, if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0))) =
      (6 / Real.pi ^ 2) * archMoment m *
        (residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))) *
          (N : ℝ) ^ (2 + 2 / (m : ℝ)) := by
    unfold residualWeight
    dsimp [S₁]
    calc
      (6 / Real.pi ^ 2) * (N : ℝ) ^ 2 *
          ((∑ d₁ ∈ r.divisors.filter Squarefree, 1 / (d₁ : ℝ)) * ((archMoment m / δ) *
            (∑' d₂ : ℕ, if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0)))
          = (6 / Real.pi ^ 2) * archMoment m *
              ((∑ d₁ ∈ r.divisors.filter Squarefree, 1 / (d₁ : ℝ)) *
                (∑' d₂ : ℕ, if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0)) *
              ((N : ℝ) ^ 2 / δ) := by ring
      _ = (6 / Real.pi ^ 2) * archMoment m *
            (((∑ d₁ ∈ r.divisors.filter Squarefree, 1 / (d₁ : ℝ)) *
              (∑' d₂ : ℕ, if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0)) *
              (r : ℝ) ^ (-1 / (m : ℝ))) * (N : ℝ) ^ (2 + 2 / (m : ℝ)) := by
            rw [hN_scale]; ring
  rw [hswap, ← hmain_id, ← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 / Real.pi ^ 2),
    abs_of_nonneg (sq_nonneg (N : ℝ)),
    abs_of_nonneg hS₁_nn]
  have hd₂_tot :
      |(∑ d₂ ∈ (Finset.Icc 1 K).filter P,
          (1 / (d₂ : ℝ)) *
            ∑ s ∈ Finset.Icc 1 (K / d₂), archWeight (((s : ℝ) * ((d₂ : ℝ) * δ)) ^ m)) -
        (archMoment m / δ) *
          (∑' d₂ : ℕ, if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0)| ≤
      64 * (1 + Real.log (N : ℝ)) := by
    have hsplit_d :
        (∑ d₂ ∈ (Finset.Icc 1 K).filter P,
            (1 / (d₂ : ℝ)) *
              ∑ s ∈ Finset.Icc 1 (K / d₂), archWeight (((s : ℝ) * ((d₂ : ℝ) * δ)) ^ m)) -
          (archMoment m / δ) *
            (∑' d₂ : ℕ, if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0) =
        ((∑ d₂ ∈ (Finset.Icc 1 K).filter P,
            (1 / (d₂ : ℝ)) *
              ∑ s ∈ Finset.Icc 1 (K / d₂), archWeight (((s : ℝ) * ((d₂ : ℝ) * δ)) ^ m)) -
          (archMoment m / δ) * (∑ d₂ ∈ (Finset.Icc 1 K).filter P, 1 / (d₂ : ℝ) ^ 2)) +
        ((archMoment m / δ) * (∑ d₂ ∈ (Finset.Icc 1 K).filter P, 1 / (d₂ : ℝ) ^ 2) -
          (archMoment m / δ) *
            (∑' d₂ : ℕ, if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0)) := by
      ring
    rw [hsplit_d]
    exact (abs_add_le _ _).trans (by linarith)
  have hc1 : (6 / Real.pi ^ 2) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg (N : ℝ)) h6pi_le1
  calc
    ((6 / Real.pi ^ 2) * (N : ℝ) ^ 2) *
        (S₁ *
          |(∑ d₂ ∈ (Finset.Icc 1 K).filter P,
              (1 / (d₂ : ℝ)) *
                ∑ s ∈ Finset.Icc 1 (K / d₂), archWeight (((s : ℝ) * ((d₂ : ℝ) * δ)) ^ m)) -
            (archMoment m / δ) *
              (∑' d₂ : ℕ, if 1 ≤ d₂ ∧ Squarefree d₂ ∧ Nat.Coprime d₂ r then 1 / (d₂ : ℝ) ^ 2 else 0)|)
        ≤ (N : ℝ) ^ 2 * ((r.divisors.card : ℝ) * (64 * (1 + Real.log (N : ℝ)))) :=
          mul_le_mul hc1 (mul_le_mul hS₁_le hd₂_tot (abs_nonneg _) (Nat.cast_nonneg _))
            (mul_nonneg hS₁_nn (abs_nonneg _)) (sq_nonneg _)
    _ = 64 * (r.divisors.card : ℝ) * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 := by ring

/-- Tail bound `O_m(N^{-1 / (m (m + 1))})` on the leading-constant residual series beyond `2 * N²`. -/
private lemma residual_tail_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ N : ℕ, 1 ≤ N →
      |(∑ r ∈ (Finset.Icc 1 (2 * N ^ 2)).filter (Residual m),
          residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))) -
        (∑' r : ℕ,
          if 1 ≤ r ∧ Residual m r then residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ)) else 0)| ≤
      C_tail * (N : ℝ) ^ (-1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let ε : ℝ := 1 / (8 * (m : ℝ) * ((m : ℝ) + 1))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C_d, hCd_pos, hCd⟩ := divisor_card_le_rpow hε_pos
  let σ : ℝ := (2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1))
  have hσ_gt : 1 / ((m : ℝ) + 1) < σ - ε := by
    dsimp [σ, ε]
    field_simp [hm_pos.ne', hm1_pos.ne']
    nlinarith
  have hsum_σ := summable_residual_rpow hm hσ_gt
  let h_σ (r : ℕ) : ℝ := if 1 ≤ r ∧ Residual m r then (r : ℝ) ^ (-(σ - ε)) else 0
  let S_σ : ℝ := ∑' r : ℕ, h_σ r
  have hS_σ_nn : 0 ≤ S_σ := tsum_nonneg fun r => by dsimp [h_σ]; split_ifs <;> positivity
  let C_tail : ℝ := 3 * C_d * (S_σ + 1)
  refine ⟨C_tail, by dsimp [C_tail]; positivity, fun N hN => ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let M : ℕ := 2 * N ^ 2
  let g (r : ℕ) : ℝ :=
    if 1 ≤ r ∧ Residual m r then residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ)) else 0
  have hg_nn : ∀ r, 0 ≤ g r := fun r => by
    dsimp [g]; split_ifs with h
    · exact mul_nonneg (zero_le_one.trans (residualWeight_bounds h.1).1) (by positivity)
    · exact le_rfl
  have hsum_g := summable_residualWeight_div_m hm
  have hfin_eq :
      (∑ r ∈ (Finset.Icc 1 M).filter (Residual m),
        residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))) =
      ∑ r ∈ Finset.range (M + 1), g r := by
    rw [sum_filter]
    have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hsplit, sum_insert (by simp)]
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, zero_add]
    refine sum_congr rfl fun r hr => ?_
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    dsimp [g]
    by_cases hc : Residual m r
    · rw [ite_eq_left hc, ite_eq_left ⟨hr1, hc⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2)]
  change |(∑ r ∈ (Finset.Icc 1 M).filter (Residual m),
      residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))) - ∑' r : ℕ, g r| ≤ _
  rw [hfin_eq, abs_sub_comm]
  have hle_tsum : ∑ r ∈ Finset.range (M + 1), g r ≤ ∑' r : ℕ, g r :=
    hsum_g.sum_le_tsum _ fun x _ => hg_nn x
  rw [abs_of_nonneg (sub_nonneg.mpr hle_tsum), sub_le_iff_le_add']
  refine Real.tsum_le_of_sum_le hg_nn fun F => ?_
  let R : ℕ := max M (F.sup id)
  have hF_sub : F ⊆ Finset.range (R + 1) := by
    intro x hx; rw [mem_range]
    have : x ≤ F.sup id := Finset.le_sup (f := id) hx
    have : F.sup id ≤ R := le_max_right M _
    omega
  have hsplit_R : Finset.range (R + 1) = Finset.range (M + 1) ∪ Finset.Icc (M + 1) R := by
    ext x; simp only [mem_range, mem_union, mem_Icc]; omega
  have hdisj_R : Disjoint (Finset.range (M + 1)) (Finset.Icc (M + 1) R) := by
    rw [disjoint_left]; intro x h1 h2; rw [mem_range] at h1; rw [mem_Icc] at h2; omega
  let α : ℝ := 1 / (2 * (m : ℝ) * ((m : ℝ) + 1))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hpt_tail (r : ℕ) (hrI : r ∈ Finset.Icc (M + 1) R) :
      g r ≤ (3 * C_d * (N : ℝ) ^ (-1 / ((m : ℝ) * ((m : ℝ) + 1)))) * h_σ r := by
    dsimp [g, h_σ]
    split_ifs with hc
    · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hc.1
      have hN2_le_r : (N : ℝ) ^ 2 ≤ (r : ℝ) := by
        have : N ^ 2 ≤ r := by have := (mem_Icc.mp hrI).1; dsimp [M] at this; nlinarith
        exact_mod_cast this
      have hr_α_le : (r : ℝ) ^ (-α) ≤ (N : ℝ) ^ (-1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
        rw [Real.rpow_neg hr_pos.le]
        have h1 : ((r : ℝ) ^ α)⁻¹ ≤ (((N : ℝ) ^ 2) ^ α)⁻¹ :=
          inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hN2_le_r hα_pos.le)
        refine h1.trans_eq ?_
        rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
        congr 1; dsimp [α]
        field_simp [hm_pos.ne', hm1_pos.ne']
      calc
        residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))
            ≤ (3 * (C_d * (r : ℝ) ^ ε)) * (r : ℝ) ^ (-1 / (m : ℝ)) := by
              have h1 := (residualWeight_bounds hc.1).2.trans
                (mul_le_mul_of_nonneg_left (hCd r hc.1) (by norm_num))
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 3 * C_d * ((r : ℝ) ^ (-α) * (r : ℝ) ^ (-(σ - ε))) := by
              have hex : ε + (-1 / (m : ℝ)) = (-α) + (-(σ - ε)) := by
                dsimp [α, σ, ε]; field_simp [hm_pos.ne', hm1_pos.ne']; ring
              calc (3 * (C_d * (r : ℝ) ^ ε)) * (r : ℝ) ^ (-1 / (m : ℝ))
                  = 3 * C_d * ((r : ℝ) ^ ε * (r : ℝ) ^ (-1 / (m : ℝ))) := by ring
                _ = 3 * C_d * (r : ℝ) ^ (ε + (-1 / (m : ℝ))) := by rw [← Real.rpow_add hr_pos]
                _ = 3 * C_d * (r : ℝ) ^ ((-α) + (-(σ - ε))) := by rw [hex]
                _ = 3 * C_d * ((r : ℝ) ^ (-α) * (r : ℝ) ^ (-(σ - ε))) := by
                    rw [Real.rpow_add hr_pos]
        _ ≤ 3 * C_d * ((N : ℝ) ^ (-1 / ((m : ℝ) * ((m : ℝ) + 1))) * (r : ℝ) ^ (-(σ - ε))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hr_α_le (by positivity)) (by positivity)
        _ = (3 * C_d * (N : ℝ) ^ (-1 / ((m : ℝ) * ((m : ℝ) + 1)))) * (r : ℝ) ^ (-(σ - ε)) := by
              ring
    · simp
  have htail_sum : ∑ r ∈ Finset.Icc (M + 1) R, g r ≤
      C_tail * (N : ℝ) ^ (-1 / ((m : ℝ) * ((m : ℝ) + 1))) := by
    calc
      ∑ r ∈ Finset.Icc (M + 1) R, g r
          ≤ (3 * C_d * (N : ℝ) ^ (-1 / ((m : ℝ) * ((m : ℝ) + 1)))) *
              ∑ r ∈ Finset.Icc (M + 1) R, h_σ r := by
            rw [mul_sum]; exact sum_le_sum hpt_tail
      _ ≤ (3 * C_d * (N : ℝ) ^ (-1 / ((m : ℝ) * ((m : ℝ) + 1)))) * (S_σ + 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hs : ∑ r ∈ Finset.Icc (M + 1) R, h_σ r ≤ S_σ :=
              hsum_σ.sum_le_tsum _ fun x _ => by dsimp [h_σ]; split_ifs <;> positivity
            linarith
      _ = C_tail * (N : ℝ) ^ (-1 / ((m : ℝ) * ((m : ℝ) + 1))) := by dsimp [C_tail]; ring
  calc
    ∑ x ∈ F, g x ≤ ∑ x ∈ Finset.range (R + 1), g x :=
      sum_le_sum_of_subset_of_nonneg hF_sub fun x _ _ => hg_nn x
    _ = (∑ x ∈ Finset.range (M + 1), g x) + (∑ x ∈ Finset.Icc (M + 1) R, g x) := by
      rw [hsplit_R, sum_union hdisj_R]
    _ ≤ (∑ x ∈ Finset.range (M + 1), g x) +
          C_tail * (N : ℝ) ^ (-1 / ((m : ℝ) * ((m : ℝ) + 1))) :=
      add_le_add_right htail_sum _

/-- Elementary floor-to-real comparison `|B^e - ⌊B⌋₊^e| ≤ 7 * B^{e - δ}` for `1 ≤ e ≤ 3, δ ≤ 1 ≤ B`. -/
private lemma floor_rpow_diff_le {e δ B : ℝ} (he1 : 1 ≤ e) (he3 : e ≤ 3)
    (hδ1 : δ ≤ 1) (hB : 1 ≤ B) :
    |B ^ e - (⌊B⌋₊ : ℝ) ^ e| ≤ 7 * B ^ (e - δ) := by
  let N : ℕ := ⌊B⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hB)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNB : (N : ℝ) ≤ B := Nat.floor_le (zero_le_one.trans hB)
  have hB_lt : B < (N : ℝ) + 1 := Nat.lt_floor_add_one B
  have hdiff_nn : 0 ≤ B ^ e - (N : ℝ) ^ e :=
    sub_nonneg.mpr (Real.rpow_le_rpow hN_pos.le hNB (zero_le_one.trans he1))
  change |B ^ e - (N : ℝ) ^ e| ≤ 7 * B ^ (e - δ)
  rw [abs_of_nonneg hdiff_nn]
  let x : ℝ := (B - (N : ℝ)) / (N : ℝ)
  have hx_nn : 0 ≤ x := div_nonneg (sub_nonneg.mpr hNB) hN_pos.le
  have hx_inv : x ≤ 1 / (N : ℝ) := by
    dsimp [x]; exact div_le_div_of_nonneg_right (by linarith) hN_pos.le
  have hx_le1 : x ≤ 1 := hx_inv.trans (div_le_one_of_le₀ (by exact_mod_cast hN1) hN_pos.le)
  have hB_eq : B = (N : ℝ) * (1 + x) := by dsimp [x]; field_simp [hN_pos.ne']; ring
  have h1x_pow : (1 + x) ^ e ≤ 1 + 7 * x := by
    calc
      (1 + x) ^ e ≤ (1 + x) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) he3
      _ = (1 + x) ^ 3 := Real.rpow_ofNat (1 + x) 3
      _ = 1 + x * (3 + 3 * x + x ^ 2) := by ring
      _ ≤ 1 + x * 7 := by
        have h37 : 3 + 3 * x + x ^ 2 ≤ 7 := by nlinarith
        nlinarith
      _ = 1 + 7 * x := by ring
  have hBe_le : B ^ e ≤ (N : ℝ) ^ e + 7 * (N : ℝ) ^ (e - 1) := by
    calc
      B ^ e = ((N : ℝ) * (1 + x)) ^ e := by rw [hB_eq]
      _ = (N : ℝ) ^ e * (1 + x) ^ e := Real.mul_rpow hN_pos.le (by linarith)
      _ ≤ (N : ℝ) ^ e * (1 + 7 * x) :=
        mul_le_mul_of_nonneg_left h1x_pow (by positivity)
      _ = (N : ℝ) ^ e + 7 * ((N : ℝ) ^ e * x) := by ring
      _ ≤ (N : ℝ) ^ e + 7 * ((N : ℝ) ^ e * (N : ℝ) ^ (-1 : ℝ)) := by
        have hinv : 1 / (N : ℝ) = (N : ℝ) ^ (-1 : ℝ) := by
          rw [one_div, ← Real.rpow_neg_one]
        rw [← hinv]
        gcongr
      _ = (N : ℝ) ^ e + 7 * (N : ℝ) ^ (e - 1) := by
        rw [← Real.rpow_add hN_pos]; ring_nf
  have hNe_le_Be : (N : ℝ) ^ (e - 1) ≤ B ^ (e - δ) := by
    calc
      (N : ℝ) ^ (e - 1) ≤ (N : ℝ) ^ (e - δ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
      _ ≤ B ^ (e - δ) := Real.rpow_le_rpow hN_pos.le hNB (by linarith)
  linarith

private lemma prim_error_sum_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ N : ℕ, 1 ≤ N →
      |(∑ r ∈ (Finset.Icc 1 (2 * N ^ 2)).filter (Residual m),
          ∑ t ∈ Finset.Icc 1 (cutoffOf m N r), (primCount (r * t ^ m) N : ℝ)) -
        (∑ r ∈ (Finset.Icc 1 (2 * N ^ 2)).filter (Residual m),
          (6 / Real.pi ^ 2) * (N : ℝ) ^ 2 *
            ∑ t ∈ Finset.Icc 1 (cutoffOf m N r),
              archWeight (((r * t ^ m : ℕ) : ℝ) / (N : ℝ) ^ 2) *
                (∑ d ∈ (r * t ^ m).divisors.filter Squarefree, 1 / (d : ℝ)))| ≤
      K₁ * (N : ℝ) ^ (2 + 2 / (m : ℝ) - savingExponent m) := by
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨C_prim, hCprim_pos, hprim⟩ := primCount_approx
  have h1m_gt : 1 / ((m : ℝ) + 1) < 1 / (m : ℝ) :=
    one_div_lt_one_div_of_lt hm_pos (by linarith)
  have hsum_1m := summable_residual_rpow hm h1m_gt
  let f_1m (r : ℕ) : ℝ := if 1 ≤ r ∧ Residual m r then (r : ℝ) ^ (-(1 / (m : ℝ))) else 0
  let S_1m : ℝ := ∑' r : ℕ, f_1m r
  have hS1m_nn : 0 ≤ S_1m := tsum_nonneg fun r => by dsimp [f_1m]; split_ifs <;> positivity
  refine ⟨6 * C_prim * (S_1m + 1), by positivity, fun N hN1 => ?_⟩
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let R_set := (Finset.Icc 1 (2 * N ^ 2)).filter (Residual m)
  rw [← sum_sub_distrib]
  have hr_pt (r : ℕ) (hr : r ∈ R_set) :
      |(∑ t ∈ Finset.Icc 1 (cutoffOf m N r), (primCount (r * t ^ m) N : ℝ)) -
        (6 / Real.pi ^ 2) * (N : ℝ) ^ 2 *
          ∑ t ∈ Finset.Icc 1 (cutoffOf m N r),
            archWeight (((r * t ^ m : ℕ) : ℝ) / (N : ℝ) ^ 2) *
              (∑ d ∈ (r * t ^ m).divisors.filter Squarefree, 1 / (d : ℝ))| ≤
      (6 * C_prim * (N : ℝ) ^ (63 / 32 + 2 / (m : ℝ))) * f_1m r := by
    obtain ⟨hrI, hr_res⟩ := mem_filter.mp hr
    obtain ⟨hr1, hr_le⟩ := mem_Icc.mp hrI
    have hKr := (cutoffOf_bounds hm hN1 hr1 hr_le).2.2.2
    rw [mul_sum, ← sum_sub_distrib]
    have ht_pt (t : ℕ) (ht : t ∈ Finset.Icc 1 (cutoffOf m N r)) :
        |(primCount (r * t ^ m) N : ℝ) -
          (6 / Real.pi ^ 2) * (N : ℝ) ^ 2 *
            (archWeight (((r * t ^ m : ℕ) : ℝ) / (N : ℝ) ^ 2) *
              (∑ d ∈ (r * t ^ m).divisors.filter Squarefree, 1 / (d : ℝ)))| ≤
        C_prim * (N : ℝ) ^ (63 / 32 : ℝ) := by
      have ht1 : 1 ≤ t := (mem_Icc.mp ht).1
      have hrt1 : 1 ≤ r * t ^ m := Nat.mul_pos hr1 (pow_pos ht1 m)
      simpa [mul_assoc, mul_left_comm, mul_comm] using hprim hrt1 hN1
    have hf_eq : f_1m r = (r : ℝ) ^ (-1 / (m : ℝ)) := by
      dsimp [f_1m]; rw [ite_eq_left ⟨hr1, hr_res⟩]; congr 1; ring
    rw [hf_eq]
    calc
      |∑ t ∈ Finset.Icc 1 (cutoffOf m N r), _|
          ≤ ∑ _t ∈ Finset.Icc 1 (cutoffOf m N r), (C_prim * (N : ℝ) ^ (63 / 32 : ℝ)) :=
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum ht_pt)
      _ = (cutoffOf m N r : ℝ) * (C_prim * (N : ℝ) ^ (63 / 32 : ℝ)) := by
            rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (6 * (N : ℝ) ^ (2 / (m : ℝ)) * (r : ℝ) ^ (-1 / (m : ℝ))) *
            (C_prim * (N : ℝ) ^ (63 / 32 : ℝ)) :=
            mul_le_mul_of_nonneg_right hKr (by positivity)
      _ = 6 * C_prim * ((N : ℝ) ^ (63 / 32 : ℝ) * (N : ℝ) ^ (2 / (m : ℝ))) *
            (r : ℝ) ^ (-1 / (m : ℝ)) := by ring
      _ = (6 * C_prim * (N : ℝ) ^ (63 / 32 + 2 / (m : ℝ))) * (r : ℝ) ^ (-1 / (m : ℝ)) := by
            rw [← Real.rpow_add hN_pos]
  calc
    |∑ r ∈ R_set, _|
        ≤ (6 * C_prim * (N : ℝ) ^ (63 / 32 + 2 / (m : ℝ))) * ∑ r ∈ R_set, f_1m r := by
          rw [mul_sum]; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hr_pt)
    _ ≤ (6 * C_prim * (N : ℝ) ^ (63 / 32 + 2 / (m : ℝ))) * (S_1m + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hs : ∑ r ∈ R_set, f_1m r ≤ S_1m :=
            hsum_1m.sum_le_tsum _ fun x _ => by dsimp [f_1m]; split_ifs <;> positivity
          linarith
    _ = 6 * C_prim * (S_1m + 1) * (N : ℝ) ^ (63 / 32 + 2 / (m : ℝ)) := by ring
    _ ≤ 6 * C_prim * (S_1m + 1) * (N : ℝ) ^ (2 + 2 / (m : ℝ) - savingExponent m) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1_r ?_) (by positivity)
          have hδ_le : savingExponent m ≤ 1 / 32 := min_le_left _ _
          linarith

private lemma riem_error_sum_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ K₂ : ℝ, 0 < K₂ ∧ ∀ N : ℕ, 1 ≤ N →
      |(∑ r ∈ (Finset.Icc 1 (2 * N ^ 2)).filter (Residual m),
          (6 / Real.pi ^ 2) * (N : ℝ) ^ 2 *
            ∑ t ∈ Finset.Icc 1 (cutoffOf m N r),
              archWeight (((r * t ^ m : ℕ) : ℝ) / (N : ℝ) ^ 2) *
                (∑ d ∈ (r * t ^ m).divisors.filter Squarefree, 1 / (d : ℝ))) -
        (∑ r ∈ (Finset.Icc 1 (2 * N ^ 2)).filter (Residual m),
          (6 / Real.pi ^ 2) * archMoment m *
            (residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))) *
              (N : ℝ) ^ (2 + 2 / (m : ℝ)))| ≤
      K₂ * (N : ℝ) ^ (2 + 2 / (m : ℝ) - savingExponent m) := by
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let ε : ℝ := 1 / (8 * (m : ℝ) * ((m : ℝ) + 1))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨C_d, hCd_pos, hCd⟩ := divisor_card_le_rpow hε_pos
  let L_ε : ℝ := 1 + 1 / ε
  have hLε_pos : 0 < L_ε := by dsimp [L_ε]; positivity
  let σ : ℝ := (2 * (m : ℝ) + 1) / (2 * (m : ℝ) * ((m : ℝ) + 1))
  have hσ_gt : 1 / ((m : ℝ) + 1) < σ - ε := by
    dsimp [σ, ε]; field_simp [hm_pos.ne', hm1_pos.ne']; nlinarith
  have h2σ_le : (2 : ℝ) ^ σ ≤ 2 := by
    have hσ_le1 : σ ≤ 1 := by
      dsimp [σ]; rw [div_le_one (by positivity)]; nlinarith
    exact Real.rpow_le_self_of_one_le (by norm_num) hσ_le1
  have hσ_nn : 0 ≤ σ := by dsimp [σ]; positivity
  have hex_le : 2 + 2 * σ + ε ≤ 2 + 2 / (m : ℝ) - 1 / (4 * (m : ℝ) * ((m : ℝ) + 1)) := by
    dsimp [σ, ε]; field_simp [hm_pos.ne', hm1_pos.ne']; nlinarith
  have hsum_σ := summable_residual_rpow hm hσ_gt
  let f_σ (r : ℕ) : ℝ := if 1 ≤ r ∧ Residual m r then (r : ℝ) ^ (-(σ - ε)) else 0
  let S_σ : ℝ := ∑' r : ℕ, f_σ r
  have hSσ_nn : 0 ≤ S_σ := tsum_nonneg fun r => by dsimp [f_σ]; split_ifs <;> positivity
  refine ⟨128 * C_d * L_ε * (S_σ + 1), by positivity, fun N hN1 => ?_⟩
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let R_set := (Finset.Icc 1 (2 * N ^ 2)).filter (Residual m)
  rw [← sum_sub_distrib]
  have hlogN : 1 + Real.log (N : ℝ) ≤ L_ε * (N : ℝ) ^ ε := one_add_log_le_rpow hε_pos hN1_r
  have hlogN_nn : 0 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_nonneg hN1_r]
  have hr_pt (r : ℕ) (hr : r ∈ R_set) :
      |((6 / Real.pi ^ 2) * (N : ℝ) ^ 2 *
          ∑ t ∈ Finset.Icc 1 (cutoffOf m N r),
            archWeight (((r * t ^ m : ℕ) : ℝ) / (N : ℝ) ^ 2) *
              (∑ d ∈ (r * t ^ m).divisors.filter Squarefree, 1 / (d : ℝ))) -
        (6 / Real.pi ^ 2) * archMoment m *
          (residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))) * (N : ℝ) ^ (2 + 2 / (m : ℝ))| ≤
      (128 * C_d * L_ε * (N : ℝ) ^ (2 + 2 * σ + ε)) * f_σ r := by
    obtain ⟨hrI, hr_res⟩ := mem_filter.mp hr
    obtain ⟨hr1, hr_le⟩ := mem_Icc.mp hrI
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hr_le_r : (r : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast hr_le
    have ht_app := t_sum_archWeight_approx hm hr1 hr_le hN1
    have hf_eq : f_σ r = (r : ℝ) ^ (-(σ - ε)) := by
      dsimp [f_σ]; rw [ite_eq_left ⟨hr1, hr_res⟩]
    rw [hf_eq]
    have hr_σ_le : (r : ℝ) ^ σ ≤ 2 * (N : ℝ) ^ (2 * σ) := by
      calc (r : ℝ) ^ σ ≤ (2 * (N : ℝ) ^ 2) ^ σ :=
            Real.rpow_le_rpow hr_pos.le hr_le_r hσ_nn
        _ = (2 : ℝ) ^ σ * ((N : ℝ) ^ 2) ^ σ := Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * ((N : ℝ) ^ 2) ^ σ := mul_le_mul_of_nonneg_right h2σ_le (by positivity)
        _ = 2 * (N : ℝ) ^ (2 * σ) := by
            rw [← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_mul hN_pos.le]; congr 2
    have hdiv_r : (r.divisors.card : ℝ) ≤ 2 * C_d * (N : ℝ) ^ (2 * σ) * (r : ℝ) ^ (-(σ - ε)) := by
      calc (r.divisors.card : ℝ) ≤ C_d * (r : ℝ) ^ ε := hCd r hr1
        _ = C_d * ((r : ℝ) ^ σ * (r : ℝ) ^ (-(σ - ε))) := by
            rw [← Real.rpow_add hr_pos]; congr 2; ring
        _ ≤ C_d * ((2 * (N : ℝ) ^ (2 * σ)) * (r : ℝ) ^ (-(σ - ε))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hr_σ_le (by positivity)) hCd_pos.le
        _ = 2 * C_d * (N : ℝ) ^ (2 * σ) * (r : ℝ) ^ (-(σ - ε)) := by ring
    refine ht_app.trans ?_
    have hm1 := mul_le_mul hdiv_r hlogN hlogN_nn (by positivity)
    have hm2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 64)) (sq_nonneg (N : ℝ))
    have hexN : (N : ℝ) ^ 2 * (N : ℝ) ^ (2 * σ) * (N : ℝ) ^ ε = (N : ℝ) ^ (2 + 2 * σ + ε) := by
      rw [← Real.rpow_ofNat (N : ℝ) 2, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    calc
      64 * (r.divisors.card : ℝ) * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2
          = (64 * ((r.divisors.card : ℝ) * (1 + Real.log (N : ℝ)))) * (N : ℝ) ^ 2 := by ring
      _ ≤ (64 * ((2 * C_d * (N : ℝ) ^ (2 * σ) * (r : ℝ) ^ (-(σ - ε))) *
            (L_ε * (N : ℝ) ^ ε))) * (N : ℝ) ^ 2 := hm2
      _ = 128 * C_d * L_ε * ((N : ℝ) ^ 2 * (N : ℝ) ^ (2 * σ) * (N : ℝ) ^ ε) *
            (r : ℝ) ^ (-(σ - ε)) := by ring
      _ = (128 * C_d * L_ε * (N : ℝ) ^ (2 + 2 * σ + ε)) * (r : ℝ) ^ (-(σ - ε)) := by rw [hexN]
  calc
    |∑ r ∈ R_set, _|
        ≤ (128 * C_d * L_ε * (N : ℝ) ^ (2 + 2 * σ + ε)) * ∑ r ∈ R_set, f_σ r := by
          rw [mul_sum]; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hr_pt)
    _ ≤ (128 * C_d * L_ε * (N : ℝ) ^ (2 + 2 * σ + ε)) * (S_σ + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hs : ∑ r ∈ R_set, f_σ r ≤ S_σ :=
            hsum_σ.sum_le_tsum _ fun x _ => by dsimp [f_σ]; split_ifs <;> positivity
          linarith
    _ = 128 * C_d * L_ε * (S_σ + 1) * (N : ℝ) ^ (2 + 2 * σ + ε) := by ring
    _ ≤ 128 * C_d * L_ε * (S_σ + 1) * (N : ℝ) ^ (2 + 2 / (m : ℝ) - savingExponent m) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1_r ?_) (by positivity)
          have hδ_le : savingExponent m ≤ 1 / (4 * (m : ℝ) * ((m : ℝ) + 1)) := min_le_right _ _
          linarith

private lemma tail_error_sum_le {m : ℕ} (hm : 2 ≤ m) :
    ∃ K₃ : ℝ, 0 < K₃ ∧ ∀ N : ℕ, 1 ≤ N →
      |(∑ r ∈ (Finset.Icc 1 (2 * N ^ 2)).filter (Residual m),
          (6 / Real.pi ^ 2) * archMoment m *
            (residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))) *
              (N : ℝ) ^ (2 + 2 / (m : ℝ))) -
        leadingConstant m * (N : ℝ) ^ (2 + 2 / (m : ℝ))| ≤
      K₃ * (N : ℝ) ^ (2 + 2 / (m : ℝ) - savingExponent m) := by
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨C_tail, hCtail_pos, htail⟩ := residual_tail_le hm
  have h14_le : 1 / (4 * (m : ℝ) * ((m : ℝ) + 1)) ≤ 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
    have hprod_pos : 0 < (m : ℝ) * ((m : ℝ) + 1) := mul_pos hm_pos hm1_pos
    exact one_div_le_one_div_of_le hprod_pos (by linarith)
  let U : ℝ := (2 : ℝ) ^ (1 / (m : ℝ))
  have hU_nn : 0 ≤ U := by dsimp [U]; positivity
  have hU_le2 : U ≤ 2 :=
    Real.rpow_le_self_of_one_le (by norm_num) ((div_le_one hm_pos).mpr (by linarith))
  have hmom_nn : 0 ≤ archMoment m :=
    intervalIntegral.integral_nonneg hU_nn fun u hu => archWeight_nonneg (pow_nonneg hu.1 m)
  have hmom_le32 : (6 / Real.pi ^ 2) * archMoment m ≤ 32 := by
    have hpi_ge6 : (6 : ℝ) ≤ Real.pi ^ 2 := by
      have hs := hasSum_zeta_two.summable.sum_le_tsum ({1} : Finset ℕ) (fun _ _ => by positivity)
      rw [hasSum_zeta_two.tsum_eq] at hs
      have h1 : (1 : ℝ) ≤ Real.pi ^ 2 / 6 := by simpa using hs
      linarith
    have h6pi_le1 : 6 / Real.pi ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hpi_ge6
    have hi : IntervalIntegrable (fun u : ℝ => archWeight (u ^ m)) MeasureTheory.volume 0 U := by
      refine ((archWeight_pow_antitoneOn m).mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hU_nn]
      exact fun x hx => hx.1
    have hc : (∫ _u in (0 : ℝ)..U, (16 : ℝ)) = 16 * U := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    have hm_le : archMoment m ≤ 16 * U := by
      unfold archMoment; rw [← hc]
      exact intervalIntegral.integral_mono_on hU_nn hi intervalIntegrable_const fun u hu =>
        archWeight_le_sixteen (pow_nonneg hu.1 m)
    calc (6 / Real.pi ^ 2) * archMoment m ≤ 1 * (16 * 2) :=
          mul_le_mul h6pi_le1 (hm_le.trans (by linarith)) hmom_nn zero_le_one
      _ = 32 := by norm_num
  refine ⟨32 * C_tail, by positivity, fun N hN1 => ?_⟩
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let R_set := (Finset.Icc 1 (2 * N ^ 2)).filter (Residual m)
  let e : ℝ := 2 + 2 / (m : ℝ)
  have hfact :
      (∑ r ∈ R_set, (6 / Real.pi ^ 2) * archMoment m *
          (residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))) * (N : ℝ) ^ e) -
        leadingConstant m * (N : ℝ) ^ e =
      ((6 / Real.pi ^ 2) * archMoment m * (N : ℝ) ^ e) *
        ((∑ r ∈ R_set, residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))) -
          (∑' r : ℕ, if 1 ≤ r ∧ Residual m r then
            residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ)) else 0)) := by
    unfold leadingConstant
    have hrw : ∑ r ∈ R_set, (6 / Real.pi ^ 2) * archMoment m *
          (residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))) * (N : ℝ) ^ e =
        ((6 / Real.pi ^ 2) * archMoment m * (N : ℝ) ^ e) *
          ∑ r ∈ R_set, residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ)) := by
      rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    rw [hrw]; ring
  rw [hfact, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (6 / Real.pi ^ 2) * archMoment m * (N : ℝ) ^ e)]
  calc
    ((6 / Real.pi ^ 2) * archMoment m * (N : ℝ) ^ e) *
        |(∑ r ∈ R_set, residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))) - _|
        ≤ (32 * (N : ℝ) ^ e) * (C_tail * (N : ℝ) ^ (-1 / ((m : ℝ) * ((m : ℝ) + 1)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hmom_le32 (by positivity))
            (htail N hN1) (abs_nonneg _) (by positivity)
    _ = 32 * C_tail * ((N : ℝ) ^ e * (N : ℝ) ^ (-1 / ((m : ℝ) * ((m : ℝ) + 1)))) := by ring
    _ = 32 * C_tail * (N : ℝ) ^ (e + (-1 / ((m : ℝ) * ((m : ℝ) + 1)))) := by
          rw [← Real.rpow_add hN_pos]
    _ ≤ 32 * C_tail * (N : ℝ) ^ (e - savingExponent m) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1_r ?_) (by positivity)
          have hδ_le : savingExponent m ≤ 1 / (4 * (m : ℝ) * ((m : ℝ) + 1)) := min_le_right _ _
          have hneg : -1 / ((m : ℝ) * ((m : ℝ) + 1)) = -(1 / ((m : ℝ) * ((m : ℝ) + 1))) :=
            neg_div _ _
          linarith

/-- Power-saving Log-Manin asymptotic formula across all integer weights `m ≥ 2` for Campana
points of naive projective Weil height `≤ B` on the rank-one wonderful compactification
`(ℙ³_ℚ, (1 - 1/m) Q)` of `PGL₂`. -/
theorem power_saving {m : ℕ} (hm : 2 ≤ m) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B →
      |(#(campanaPoints m B) : ℝ) - leadingConstant m * B ^ (2 + 2 / (m : ℝ))| ≤
        K * B ^ (2 + 2 / (m : ℝ) - savingExponent m) := by
  have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨K₁, hK₁_pos, herr1⟩ := prim_error_sum_le hm
  obtain ⟨K₂, hK₂_pos, herr2⟩ := riem_error_sum_le hm
  obtain ⟨K₃, hK₃_pos, herr3⟩ := tail_error_sum_le hm
  have hC_pos : 0 < leadingConstant m := leadingConstant_pos hm
  let e : ℝ := 2 + 2 / (m : ℝ)
  let δ : ℝ := savingExponent m
  refine ⟨K₁ + K₂ + K₃ + 7 * leadingConstant m, by positivity, fun B hB => ?_⟩
  let N : ℕ := ⌊B⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using hB)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNB : (N : ℝ) ≤ B := Nat.floor_le (zero_le_one.trans hB)
  have he1 : 1 ≤ e := by
    dsimp [e]; have : (0 : ℝ) ≤ 2 / (m : ℝ) := (by positivity); linarith
  have he3 : e ≤ 3 := by
    dsimp [e]; have : 2 / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr hm_r; linarith
  have hδ_le_32 : δ ≤ 1 / 32 := min_le_left _ _
  have herr4 :
      |leadingConstant m * (N : ℝ) ^ e - leadingConstant m * B ^ e| ≤
      7 * leadingConstant m * B ^ (e - δ) := by
    rw [← mul_sub, abs_mul, abs_of_pos hC_pos, abs_sub_comm]
    calc leadingConstant m * |B ^ e - (N : ℝ) ^ e|
        ≤ leadingConstant m * (7 * B ^ (e - δ)) :=
          mul_le_mul_of_nonneg_left
            (floor_rpow_diff_le he1 he3 (hδ_le_32.trans (by norm_num)) hB) hC_pos.le
      _ = 7 * leadingConstant m * B ^ (e - δ) := by ring
  have hNe_Be : (N : ℝ) ^ (e - δ) ≤ B ^ (e - δ) :=
    Real.rpow_le_rpow hN_pos.le hNB (by linarith [hδ_le_32])
  rw [card_campanaPoints_eq_residual_sum hm hB]
  let R_set := (Finset.Icc 1 (2 * N ^ 2)).filter (Residual m)
  let A₀ := ∑ r ∈ R_set, ∑ t ∈ Finset.Icc 1 (cutoffOf m N r), (primCount (r * t ^ m) N : ℝ)
  let A₁ := ∑ r ∈ R_set, (6 / Real.pi ^ 2) * (N : ℝ) ^ 2 *
    ∑ t ∈ Finset.Icc 1 (cutoffOf m N r),
      archWeight (((r * t ^ m : ℕ) : ℝ) / (N : ℝ) ^ 2) *
        (∑ d ∈ (r * t ^ m).divisors.filter Squarefree, 1 / (d : ℝ))
  let A₂ := ∑ r ∈ R_set, (6 / Real.pi ^ 2) * archMoment m *
    (residualWeight r * (r : ℝ) ^ (-1 / (m : ℝ))) * (N : ℝ) ^ e
  let A₃ := leadingConstant m * (N : ℝ) ^ e
  let A₄ := leadingConstant m * B ^ e
  change |A₀ - A₄| ≤ (K₁ + K₂ + K₃ + 7 * leadingConstant m) * B ^ (e - δ)
  have hsplit_all : A₀ - A₄ = (A₀ - A₁) + (A₁ - A₂) + (A₂ - A₃) + (A₃ - A₄) := by ring
  have htri : |A₀ - A₄| ≤ |A₀ - A₁| + |A₁ - A₂| + |A₂ - A₃| + |A₃ - A₄| := by
    rw [hsplit_all]
    linarith [abs_add_le ((A₀ - A₁) + (A₁ - A₂) + (A₂ - A₃)) (A₃ - A₄),
      abs_add_le ((A₀ - A₁) + (A₁ - A₂)) (A₂ - A₃),
      abs_add_le (A₀ - A₁) (A₁ - A₂)]
  have hsum_N : |A₀ - A₁| + |A₁ - A₂| + |A₂ - A₃| ≤ (K₁ + K₂ + K₃) * B ^ (e - δ) := by
    have h1 := herr1 N hN1
    have h2 := herr2 N hN1
    have h3 := herr3 N hN1
    calc |A₀ - A₁| + |A₁ - A₂| + |A₂ - A₃|
        ≤ (K₁ + K₂ + K₃) * (N : ℝ) ^ (e - δ) := by linarith
      _ ≤ (K₁ + K₂ + K₃) * B ^ (e - δ) :=
          mul_le_mul_of_nonneg_left hNe_Be (by positivity)
  calc |A₀ - A₄|
      ≤ (|A₀ - A₁| + |A₁ - A₂| + |A₂ - A₃|) + |A₃ - A₄| := htri
    _ ≤ (K₁ + K₂ + K₃) * B ^ (e - δ) + 7 * leadingConstant m * B ^ (e - δ) :=
          add_le_add hsum_N herr4
    _ = (K₁ + K₂ + K₃ + 7 * leadingConstant m) * B ^ (e - δ) := by ring

/-- Normalized Log-Manin asymptotic limit `#(campanaPoints m B) / B^{2 + 2/m} → leadingConstant m`
as `B → ∞` across all integer weights `m ≥ 2`, with strictly positive limit `leadingConstant m > 0`. -/
theorem asymptotic {m : ℕ} (hm : 2 ≤ m) :
    0 < leadingConstant m ∧
      Tendsto (fun B : ℝ => (#(campanaPoints m B) : ℝ) / B ^ (2 + 2 / (m : ℝ)))
        atTop (𝓝 (leadingConstant m)) := by
  obtain ⟨K, _, hK⟩ := power_saving hm
  exact ⟨leadingConstant_pos hm, limit_of_saving (savingExponent_pos hm) hK⟩

end RankOneWonderfulCampana
