module

public import TruthMines.Results.QuinticDelPezzoManin.LatticeSieve

/-!
# Local Sieve Completion, Cone Replacement, and Sign Pairing

Completes the truncated 4-tuple local sieve sum from `LatticeSieve.lean` into the Euler product
`baseSieveConst d` times the normalized multiplicative local weight `normSieveWeight d w₁ w₂ M₀`,
replaces `Cone3DGood` by the full 3D torsor chamber cone `Cone3D`, and pairs `±M₀` signs onto
`outerNatPolytope B (shaveT3 B)` (`chamberPoints_sieve_main`).
-/

open Finset Real ArithmeticFunction MeasureTheory
open scoped Classical ArithmeticFunction.Moebius ENNReal

@[expose] public section

noncomputable section

namespace QuinticDelPezzoManin

/-! ### Milestone 4: Local Sieve Completion, Cone Replacement, and Sign Pairing -/

/-- Local prime Euler factor of the coprime `(k₀, a₁, a₂)` sieve away from `w₁ w₂ M₀`. -/
def deltaBase (d : ℤ) (p : ℕ) : ℝ :=
  (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹ - (1 + (nuMod d p : ℝ)) / (p : ℝ) ^ 2)

/-- Convergent Euler product `∏_p deltaBase d p > 0` across all primes `p`. -/
def baseSieveConst (d : ℤ) : ℝ :=
  Real.exp (∑' p : ℕ, if p.Prime then Real.log (deltaBase d p) else 0)

/-- Normalized multiplicative local sieve weight supported on `(w₁ * w₂ * M₀).primeFactors` for
pairwise coprime positive `(w₁, w₂, M₀)`. -/
def normSieveWeight (d : ℤ) (w1 w2 M0 : ℕ) : ℝ :=
  if 1 ≤ w1 ∧ 1 ≤ w2 ∧ 1 ≤ M0 ∧ Nat.Coprime w1 w2 ∧ Nat.Coprime M0 (w1 * w2) then
    ∏ p ∈ (w1 * w2 * M0).primeFactors,
      ((if p ∣ M0 then
          (1 - (p : ℝ)⁻¹) *
            ((nuMod d (p ^ (M0.factorization p)) : ℝ) -
              (nuMod d (p ^ (M0.factorization p + 1)) : ℝ) / (p : ℝ) ^ 2)
        else
          (1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹)) /
        deltaBase d p)
  else 0

lemma deltaBase_bounds (d : ℤ) {p : ℕ} (hp : p.Prime) :
    (3 / 8 : ℝ) ≤ deltaBase d p ∧ deltaBase d p ≤ 1 ∧
      1 - deltaBase d p ≤ 4 / (p : ℝ) ^ 2 := by
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hnu_le : (nuMod d p : ℝ) ≤ 2 := by exact_mod_cast nuMod_prime_le_two d hp
  have hnu_nn : (0 : ℝ) ≤ (nuMod d p : ℝ) := Nat.cast_nonneg _
  have h1mp : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
    have : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two hp_ge2
    linarith
  have h1mp_le1 : 1 - (p : ℝ)⁻¹ ≤ 1 := by
    have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
    linarith
  have hquad : (3 / 4 : ℝ) ≤ 1 + (p : ℝ)⁻¹ - (1 + (nuMod d p : ℝ)) / (p : ℝ) ^ 2 := by
    have hstep1 : 1 + (p : ℝ)⁻¹ - 3 / (p : ℝ) ^ 2 ≤
        1 + (p : ℝ)⁻¹ - (1 + (nuMod d p : ℝ)) / (p : ℝ) ^ 2 := by
      have : (1 + (nuMod d p : ℝ)) / (p : ℝ) ^ 2 ≤ 3 / (p : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    have hstep2 : (3 / 4 : ℝ) ≤ 1 + (p : ℝ)⁻¹ - 3 / (p : ℝ) ^ 2 := by
      rw [show 1 + (p : ℝ)⁻¹ - 3 / (p : ℝ) ^ 2 =
          ((p : ℝ) ^ 2 + (p : ℝ) - 3) / (p : ℝ) ^ 2 by field_simp [hp_pos.ne']]
      rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hp_pos)]
      nlinarith
    exact le_trans hstep2 hstep1
  have hlo : (3 / 8 : ℝ) ≤ deltaBase d p := by
    unfold deltaBase
    calc (3 / 8 : ℝ) = (1 / 2 : ℝ) * (3 / 4 : ℝ) := by norm_num
      _ ≤ (1 - (p : ℝ)⁻¹) * (1 + (p : ℝ)⁻¹ - (1 + (nuMod d p : ℝ)) / (p : ℝ) ^ 2) :=
          mul_le_mul h1mp hquad (by norm_num) (by linarith)
  have hdiff_eq : 1 - deltaBase d p =
      1 / (p : ℝ) ^ 2 + (1 - (p : ℝ)⁻¹) * ((1 + (nuMod d p : ℝ)) / (p : ℝ) ^ 2) := by
    unfold deltaBase
    field_simp [hp_pos.ne']
    ring
  have hdiff_nn : 0 ≤ 1 - deltaBase d p := by
    rw [hdiff_eq]
    have : 0 ≤ 1 - (p : ℝ)⁻¹ := by linarith
    positivity
  have hdiff_hi : 1 - deltaBase d p ≤ 4 / (p : ℝ) ^ 2 := by
    rw [hdiff_eq]
    have hpart : (1 - (p : ℝ)⁻¹) * ((1 + (nuMod d p : ℝ)) / (p : ℝ) ^ 2) ≤
        1 * (3 / (p : ℝ) ^ 2) :=
      mul_le_mul h1mp_le1
        (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
        (by positivity) zero_le_one
    have hsum4 : 1 / (p : ℝ) ^ 2 + 1 * (3 / (p : ℝ) ^ 2) = 4 / (p : ℝ) ^ 2 := by ring
    linarith
  exact ⟨hlo, by linarith, hdiff_hi⟩

lemma summable_log_deltaBase (d : ℤ) :
    Summable (fun p : ℕ => if p.Prime then Real.log (deltaBase d p) else 0) := by
  have hdom : Summable (fun p : ℕ => (32 / 3 : ℝ) * ((p : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left (32 / 3 : ℝ)
  refine Summable.of_norm <| hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  rw [Real.norm_eq_abs]
  split_ifs with hp
  · obtain ⟨hlo, hhi, hdiff⟩ := deltaBase_bounds d hp
    have hpos : 0 < deltaBase d p := lt_of_lt_of_le (by norm_num) hlo
    have hlog_nonpos : Real.log (deltaBase d p) ≤ 0 := Real.log_nonpos hpos.le hhi
    rw [abs_of_nonpos hlog_nonpos]
    have hlog_inv : -Real.log (deltaBase d p) ≤ (1 - deltaBase d p) / deltaBase d p := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at h1
      have h2 : (deltaBase d p)⁻¹ - 1 = (1 - deltaBase d p) / deltaBase d p := by
        field_simp [hpos.ne']
      linarith
    calc -Real.log (deltaBase d p)
        ≤ (1 - deltaBase d p) / deltaBase d p := hlog_inv
      _ ≤ (4 / (p : ℝ) ^ 2) / (3 / 8 : ℝ) :=
          div_le_div₀ (by positivity) hdiff (by norm_num) hlo
      _ = (32 / 3 : ℝ) * ((p : ℝ) ^ 2)⁻¹ := by ring
  · rw [abs_zero]; positivity

lemma baseSieveConst_pos (d : ℤ) : 0 < baseSieveConst d :=
  Real.exp_pos _

private lemma baseSieveConst_div_prod_eq (d : ℤ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    let val := baseSieveConst d / (∏ p ∈ S, deltaBase d p)
    val = Real.exp (∑' p : ℕ, if p.Prime ∧ p ∉ S then Real.log (deltaBase d p) else 0) ∧
      0 < val ∧ val ≤ 1 := by
  dsimp only
  let f : ℕ → ℝ := fun p => if p.Prime then Real.log (deltaBase d p) else 0
  let g : ℕ → ℝ := fun p => if p.Prime ∧ p ∉ S then Real.log (deltaBase d p) else 0
  have hf_sum : Summable f := summable_log_deltaBase d
  have hg_sum : Summable g := by
    refine Summable.of_norm <| hf_sum.norm.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
    dsimp [f, g]
    by_cases hp : p.Prime
    · by_cases hm : p ∈ S
      · simp [hp, hm]
      · simp [hp, hm]
    · simp [hp]
  have hS_sum : Summable (fun p : ℕ => if p ∈ S then f p else 0) :=
    summable_of_ne_finset_zero (s := S) (fun p hp => if_neg hp)
  have htsum_S : (∑' p : ℕ, if p ∈ S then f p else 0) = ∑ p ∈ S, f p := by
    rw [tsum_eq_sum (s := S) (fun p hp => if_neg hp)]
    exact Finset.sum_congr rfl fun p hp => if_pos hp
  have hfg : ∀ p : ℕ, f p = (if p ∈ S then f p else 0) + g p := fun p => by
    dsimp [f, g]
    by_cases hp : p.Prime
    · by_cases hm : p ∈ S
      · simp [hp, hm]
      · simp [hp, hm]
    · simp [hp]
  have hsplit : (∑' p : ℕ, f p) = (∑ p ∈ S, f p) + ∑' p : ℕ, g p := by
    rw [tsum_congr hfg, Summable.tsum_add hS_sum hg_sum, htsum_S]
  have hexp_S : Real.exp (∑ p ∈ S, f p) = ∏ p ∈ S, deltaBase d p := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp => ?_
    dsimp [f]
    rw [if_pos (hS p hp)]
    exact Real.exp_log (lt_of_lt_of_le (by norm_num) (deltaBase_bounds d (hS p hp)).1)
  have hprod_pos : 0 < ∏ p ∈ S, deltaBase d p := by
    rw [← hexp_S]; exact Real.exp_pos _
  have heq : baseSieveConst d / (∏ p ∈ S, deltaBase d p) = Real.exp (∑' p : ℕ, g p) := by
    unfold baseSieveConst
    change Real.exp (∑' p : ℕ, f p) / (∏ p ∈ S, deltaBase d p) = Real.exp (∑' p : ℕ, g p)
    rw [hsplit, Real.exp_add, hexp_S, mul_div_cancel_left₀ _ hprod_pos.ne']
  have hg_nonpos : ∀ p : ℕ, g p ≤ 0 := fun p => by
    dsimp [g]
    split_ifs with h
    · obtain ⟨hlo, hhi, _⟩ := deltaBase_bounds d h.1
      exact Real.log_nonpos (lt_of_lt_of_le (by norm_num) hlo).le hhi
    · exact le_rfl
  have htsum_nonpos : (∑' p : ℕ, g p) ≤ 0 :=
    tsum_nonpos hg_nonpos
  exact ⟨heq, heq ▸ Real.exp_pos _, heq ▸ Real.exp_le_one_iff.mpr htsum_nonpos⟩

/-! ### Prime-Set Divisor Combinatorics and Multiplicative `nuMod` Expansion -/

private lemma not_dvd_prod_primes_of_notMem {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) (hp_not : p ∉ S) :
    ¬ (p ∣ ∏ q ∈ S, q) := by
  induction S using Finset.cons_induction with
  | empty =>
    simp [hp.ne_one]
  | cons q S' hq ih =>
    rw [Finset.prod_cons, hp.dvd_mul]
    rintro (hpq | hpS')
    · have hq_pr : q.Prime := hS q (Finset.mem_cons_self q S')
      have heq : p = q := (Nat.dvd_prime hq_pr).mp hpq |>.resolve_left hp.ne_one
      exact hp_not (heq ▸ Finset.mem_cons_self q S')
    · exact ih (fun r hr => hS r (Finset.mem_cons_of_mem hr))
        (fun hm => hp_not (Finset.mem_cons_of_mem hm)) hpS'

private lemma squarefree_and_primeFactors_prod_primes {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) :
    Squarefree (∏ q ∈ S, q) ∧ (∏ q ∈ S, q).primeFactors = S := by
  induction S using Finset.cons_induction with
  | empty =>
    simp [Squarefree]
  | cons p S' hp_not ih =>
    have hp : p.Prime := hS p (Finset.mem_cons_self p S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    obtain ⟨hsf', hpf'⟩ := ih hS'
    have hnot : ¬ (p ∣ ∏ q ∈ S', q) := not_dvd_prod_primes_of_notMem hS' hp hp_not
    have hcop : Nat.Coprime p (∏ q ∈ S', q) := hp.coprime_iff_not_dvd.mpr hnot
    rw [Finset.prod_cons]
    refine ⟨hcop.lcm_eq_mul ▸ squarefree_lcm hp.squarefree hsf', ?_⟩
    rw [hcop.primeFactors_mul, hp.primeFactors, hpf', Finset.cons_eq_insert,
      Finset.singleton_union]

private lemma prod_primeFactors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn0 : n ≠ 0 := hn.ne_zero
    by_cases hn1 : n = 1
    · subst hn1; simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpd : p ∣ n := Nat.minFac_dvd n
      set m := n / p
      have hn_eq : n = p * m := (Nat.mul_div_cancel' hpd).symm
      have hm_sf : Squarefree m := hn.squarefree_of_dvd ⟨p, by rw [hn_eq, mul_comm]⟩
      have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp.one_lt
      have hnot_pm : ¬ (p ∣ m) := by
        intro hpm
        obtain ⟨k, hk⟩ := hpm
        exact hp.not_isUnit (hn p ⟨k, by rw [hn_eq, hk]; ring⟩)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnot_pm
      have hp_not_pf : p ∉ m.primeFactors := fun h => hnot_pm (Nat.dvd_of_mem_primeFactors h)
      rw [hn_eq, hcop.primeFactors_mul, hp.primeFactors, Finset.singleton_union,
        Finset.prod_insert hp_not_pf, ih m hm_lt hm_sf]

private lemma sum_divisors_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → Bool → ℝ) :
    ∑ x ∈ (∏ p ∈ S, p).divisors, ∏ p ∈ S, f p (decide (p ∣ x)) =
      ∏ p ∈ S, (f p false + f p true) := by
  induction S using Finset.cons_induction with
  | empty =>
    simp
  | cons p0 S' hp0_not ih =>
    have hp0 : p0.Prime := hS p0 (Finset.mem_cons_self p0 S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    set R' := ∏ q ∈ S', q
    have hR'_pos : 0 < R' := Finset.prod_pos fun q hq => (hS' q hq).pos
    have hp0_not_R' : ¬ (p0 ∣ R') := not_dvd_prod_primes_of_notMem hS' hp0 hp0_not
    have hcop0 : Nat.Coprime p0 R' := hp0.coprime_iff_not_dvd.mpr hp0_not_R'
    have hdiv_eq : (p0 * R').divisors = R'.divisors ∪ R'.divisors.image (p0 * ·) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
      have hne1 : p0 * R' ≠ 0 := Nat.mul_ne_zero hp0.ne_zero hR'_pos.ne'
      have hne2 : R' ≠ 0 := hR'_pos.ne'
      constructor
      · rintro ⟨hdvd, _⟩
        by_cases hpx : p0 ∣ x
        · obtain ⟨y, rfl⟩ := hpx
          exact Or.inr ⟨y, ⟨(Nat.mul_dvd_mul_iff_left hp0.pos).mp hdvd, hne2⟩, rfl⟩
        · have hcx : Nat.Coprime x p0 := (hp0.coprime_iff_not_dvd.mpr hpx).symm
          exact Or.inl ⟨hcx.dvd_of_dvd_mul_left hdvd, hne2⟩
      · rintro (⟨hdvd, _⟩ | ⟨y, ⟨hdvd, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hdvd p0, hne1⟩
        · exact ⟨Nat.mul_dvd_mul_left p0 hdvd, hne1⟩
    have hdisj : Disjoint R'.divisors (R'.divisors.image (p0 * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx2
      exact hp0_not_R' (dvd_trans (dvd_mul_right p0 y) (Nat.dvd_of_mem_divisors hx1))
    have hinj_mul : Function.Injective (p0 * ·) := fun a b h => Nat.mul_left_cancel hp0.pos h
    rw [Finset.prod_cons, hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => hinj_mul h), ← Finset.sum_add_distrib]
    have hterm : ∀ y ∈ R'.divisors,
        (∏ p ∈ Finset.cons p0 S' hp0_not, f p (decide (p ∣ y))) +
          (∏ p ∈ Finset.cons p0 S' hp0_not, f p (decide (p ∣ p0 * y))) =
        (f p0 false + f p0 true) * ∏ q ∈ S', f q (decide (q ∣ y)) := by
      intro y hy
      have hy_dvd : y ∣ R' := Nat.dvd_of_mem_divisors hy
      have hp0_ny : ¬ (p0 ∣ y) := fun h => hp0_not_R' (dvd_trans h hy_dvd)
      have hp0_py : p0 ∣ p0 * y := dvd_mul_right p0 y
      rw [Finset.prod_cons, Finset.prod_cons, decide_eq_false hp0_ny, decide_eq_true hp0_py]
      have hcongr_S' : ∏ q ∈ S', f q (decide (q ∣ p0 * y)) =
          ∏ q ∈ S', f q (decide (q ∣ y)) := by
        refine Finset.prod_congr rfl fun q hq => ?_
        have hq_pr : q.Prime := hS' q hq
        have hqp0 : q ≠ p0 := fun heq => hp0_not (heq ▸ hq)
        have hcop_qp0 : Nat.Coprime q p0 :=
          hq_pr.coprime_iff_not_dvd.mpr fun hd => hqp0 ((Nat.dvd_prime hp0).mp hd |>.resolve_left hq_pr.ne_one)
        have hdvd_iff : (q ∣ p0 * y) ↔ (q ∣ y) := hcop_qp0.dvd_mul_left
        by_cases hqy : q ∣ y
        · rw [decide_eq_true (hdvd_iff.mpr hqy), decide_eq_true hqy]
        · rw [decide_eq_false (fun h => hqy (hdvd_iff.mp h)), decide_eq_false hqy]
      rw [hcongr_S', ← add_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih hS', Finset.prod_cons]

private lemma sum_divisors4_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (F : ℕ → Bool → Bool → Bool → Bool → ℝ) :
    let R := ∏ p ∈ S, p
    ∑ x1 ∈ R.divisors, ∑ x2 ∈ R.divisors, ∑ x3 ∈ R.divisors, ∑ x4 ∈ R.divisors,
      ∏ p ∈ S, F p (decide (p ∣ x1)) (decide (p ∣ x2)) (decide (p ∣ x3)) (decide (p ∣ x4)) =
    ∏ p ∈ S,
      ((F p false false false false + F p false false false true) +
       (F p false false true false + F p false false true true) +
       ((F p false true false false + F p false true false true) +
        (F p false true true false + F p false true true true)) +
       (((F p true false false false + F p true false false true) +
         (F p true false true false + F p true false true true)) +
        ((F p true true false false + F p true true false true) +
         (F p true true true false + F p true true true true)))) := by
  dsimp only
  have h4 := fun x1 x2 x3 => sum_divisors_prod_primes hS
    (fun p b4 => F p (decide (p ∣ x1)) (decide (p ∣ x2)) (decide (p ∣ x3)) b4)
  simp_rw [h4]
  have h3 := fun x1 x2 => sum_divisors_prod_primes hS
    (fun p b3 => F p (decide (p ∣ x1)) (decide (p ∣ x2)) b3 false +
      F p (decide (p ∣ x1)) (decide (p ∣ x2)) b3 true)
  simp_rw [h3]
  have h2 := fun x1 => sum_divisors_prod_primes hS
    (fun p b2 =>
      (F p (decide (p ∣ x1)) b2 false false + F p (decide (p ∣ x1)) b2 false true) +
      (F p (decide (p ∣ x1)) b2 true false + F p (decide (p ∣ x1)) b2 true true))
  simp_rw [h2]
  exact sum_divisors_prod_primes hS (fun p b1 =>
    ((F p b1 false false false + F p b1 false false true) +
     (F p b1 false true false + F p b1 false true true)) +
    ((F p b1 true false false + F p b1 true false true) +
     (F p b1 true true false + F p b1 true true true)))

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_cons_self a s')
    have ha_le : f a ≤ g a := hfg a (Finset.mem_cons_self a s')
    have hga_nn : 0 ≤ g a := le_trans ha_nn ha_le
    have hs'_nn : 0 ≤ ∏ i ∈ s', f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)
    exact mul_le_mul ha_le
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
        (fun i hi => hfg i (Finset.mem_cons_of_mem hi)))
      hs'_nn hga_nn

private lemma nuMod_eq_prod_primes (d : ℤ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∀ {n : ℕ}, 1 ≤ n → n.primeFactors ⊆ S →
      (nuMod d n : ℝ) = ∏ p ∈ S, (nuMod d (p ^ (n.factorization p)) : ℝ) := by
  induction S using Finset.cons_induction with
  | empty =>
    intro n hn hsub
    have hemp : n.primeFactors = ∅ := Finset.subset_empty.mp hsub
    have hn1 : n = 1 := by
      by_contra hne1
      have hp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmem : n.minFac ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd n, by omega⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    subst hn1; simp [nuMod_one]
  | cons p0 S' hp0_not ih =>
    have hp0 : p0.Prime := hS p0 (Finset.mem_cons_self p0 S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    intro n hn hsub
    obtain ⟨k, m, hp0_nm, hn_eq⟩ :=
      Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) p0 hp0.ne_one
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hmz : m = 0 := by omega
      rw [hmz, mul_zero] at hn_eq; omega
    have hcop : Nat.Coprime (p0 ^ k) m := (hp0.coprime_iff_not_dvd.mpr hp0_nm).pow_left k
    have hm_sub : m.primeFactors ⊆ S' := by
      intro q hq
      have hq_n : q ∈ n.primeFactors := by
        rw [Nat.mem_primeFactors] at hq ⊢
        exact ⟨hq.1, dvd_trans hq.2.1 ⟨p0 ^ k, by rw [hn_eq, mul_comm]⟩, by omega⟩
      rcases Finset.mem_cons.mp (hsub hq_n) with rfl | hqS'
      · exact (hp0_nm (Nat.dvd_of_mem_primeFactors hq)).elim
      · exact hqS'
    have hfac_p0 : n.factorization p0 = k := by
      rw [hn_eq, Nat.factorization_mul (pow_ne_zero k hp0.ne_zero) (by omega),
        Finsupp.add_apply, hp0.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hp0_nm, add_zero]
    have hfac_S' : ∀ q ∈ S', n.factorization q = m.factorization q := by
      intro q hq
      have hne : p0 ≠ q := fun heq => hp0_not (heq ▸ hq)
      rw [hn_eq, Nat.factorization_mul (pow_ne_zero k hp0.ne_zero) (by omega),
        Finsupp.add_apply, hp0.factorization_pow, Finsupp.single_eq_of_ne hne.symm, zero_add]
    have hcongr_S' : ∏ q ∈ S', (nuMod d (q ^ (n.factorization q)) : ℝ) =
        ∏ q ∈ S', (nuMod d (q ^ (m.factorization q)) : ℝ) :=
      Finset.prod_congr rfl fun q hq => by rw [hfac_S' q hq]
    rw [Finset.prod_cons, hfac_p0, hcongr_S', hn_eq, nuMod_mul_of_coprime d hcop,
      Nat.cast_mul, ih hS' hm_pos hm_sub]

lemma abs_normSieveWeight_le {d : ℤ} (hd : d ≠ 0) (w1 w2 M0 : ℕ) :
    |normSieveWeight d w1 w2 M0| ≤
      ((12 * d.natAbs) ^ (4 * d.natAbs) : ℝ) * (nuMod d M0 : ℝ) := by
  have hd_pos : 1 ≤ 4 * d.natAbs := by have := Int.natAbs_pos.mpr hd; omega
  unfold normSieveWeight
  split_ifs with hcond
  · rcases hcond with ⟨hw1, hw2, hM0, hw12, hM12⟩
    set S_D := (w1 * w2 * M0).primeFactors
    have hS_D : ∀ p ∈ S_D, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
    have hM0_sub : M0.primeFactors ⊆ S_D := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, dvd_mul_of_dvd_right hp.2.1 (w1 * w2),
        Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)⟩
    have hnu_prod := nuMod_eq_prod_primes d hS_D hM0 hM0_sub
    have hfac_zero : ∀ p ∈ S_D, ¬ (p ∣ M0) → nuMod d (p ^ (M0.factorization p)) = 1 := by
      intro p _ hpn
      rw [Nat.factorization_eq_zero_of_not_dvd hpn, pow_zero, nuMod_one]
    rw [Finset.abs_prod]
    set Sbad := S_D.filter (· ∣ 4 * d.natAbs)
    have hSbad_le : #Sbad ≤ 4 * d.natAbs := by
      have hsub : Sbad ⊆ Finset.Icc 1 (4 * d.natAbs) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hpd⟩
        exact Finset.mem_Icc.mpr ⟨(hS_D p hpS).pos, Nat.le_of_dvd hd_pos hpd⟩
      calc #Sbad ≤ #(Finset.Icc 1 (4 * d.natAbs)) := Finset.card_le_card hsub
        _ = 4 * d.natAbs := by simp
    have hloc : ∀ p ∈ S_D,
        |((if p ∣ M0 then
            (1 - (p : ℝ)⁻¹) *
              ((nuMod d (p ^ (M0.factorization p)) : ℝ) -
                (nuMod d (p ^ (M0.factorization p + 1)) : ℝ) / (p : ℝ) ^ 2)
          else
            (1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹)) / deltaBase d p)| ≤
        (if p ∣ 4 * d.natAbs then (12 * d.natAbs : ℝ) else 1) *
          (nuMod d (p ^ (M0.factorization p)) : ℝ) := by
      intro p hpS
      have hp : p.Prime := hS_D p hpS
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hnu_p : (nuMod d p : ℝ) ≤ 2 := by exact_mod_cast nuMod_prime_le_two d hp
      obtain ⟨hdb_lo, _, _⟩ := deltaBase_bounds d hp
      have hdb_pos : 0 < deltaBase d p := lt_of_lt_of_le (by norm_num) hdb_lo
      -- Key prime ratio inequality: (1 - p⁻¹)*(1 - (p^2)⁻¹) ≤ deltaBase d p
      have hratio_le1 : (1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹) ≤ deltaBase d p := by
        unfold deltaBase
        refine mul_le_mul_of_nonneg_left ?_ (by have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith)
        have h1 : (1 + (nuMod d p : ℝ)) / (p : ℝ) ^ 2 ≤ 3 / (p : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
        have h2 : 2 / (p : ℝ) ^ 2 ≤ (p : ℝ)⁻¹ := by
          rw [div_le_iff₀ (sq_pos_of_pos hp_pos)]
          have : (p : ℝ)⁻¹ * (p : ℝ) ^ 2 = (p : ℝ) := by field_simp [hp_pos.ne']
          linarith
        have halg : 1 - ((p : ℝ) ^ 2)⁻¹ = 1 + 2 / (p : ℝ) ^ 2 - 3 / (p : ℝ) ^ 2 := by
          field_simp [hp_pos.ne']; ring
        linarith
      by_cases hpM : p ∣ M0
      · rw [if_pos hpM]
        set c := M0.factorization p
        have hc_pos : 1 ≤ c := hp.factorization_pos_of_dvd (by omega) hpM
        by_cases hpd : p ∣ 4 * d.natAbs
        · rw [if_pos hpd]
          rcases Nat.eq_zero_or_pos (nuMod d (p ^ c)) with h0 | hpos
          · have h0_next : nuMod d (p ^ (c + 1)) = 0 := by
              by_contra hne
              have h1 := nuMod_pos_of_dvd (Nat.one_le_pow c p hp.pos)
                (Nat.one_le_pow (c + 1) p hp.pos) (pow_dvd_pow p (Nat.le_succ c))
                (Nat.pos_of_ne_zero hne)
              omega
            rw [h0, h0_next]; simp
          · have h1 : (nuMod d (p ^ c) : ℝ) ≤ (4 * d.natAbs : ℝ) :=
              by exact_mod_cast nuMod_prime_pow_le hd hp c
            have h2 : (nuMod d (p ^ (c + 1)) : ℝ) ≤ (4 * d.natAbs : ℝ) :=
              by exact_mod_cast nuMod_prime_pow_le hd hp (c + 1)
            have hnum_le : |(1 - (p : ℝ)⁻¹) *
                ((nuMod d (p ^ c) : ℝ) - (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2)| ≤
                (4 * d.natAbs : ℝ) := by
              rw [abs_mul, abs_of_nonneg (by have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith); linarith)]
              have h1mp_le1 : 1 - (p : ℝ)⁻¹ ≤ 1 := by have := inv_nonneg.mpr hp_pos.le; linarith
              have hsub_abs : |(nuMod d (p ^ c) : ℝ) - (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2| ≤
                  (4 * d.natAbs : ℝ) := by
                rw [abs_le]
                have hdiv_le : (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2 ≤ (4 * d.natAbs : ℝ) :=
                  div_le_of_le_mul₀ (sq_nonneg _) (by positivity)
                    (le_trans h2 (le_mul_of_one_le_right (by positivity) (by nlinarith)))
                have hdiv_nn : 0 ≤ (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2 := by positivity
                have hnu_nn : 0 ≤ (nuMod d (p ^ c) : ℝ) := Nat.cast_nonneg _
                exact ⟨by linarith, by linarith⟩
              calc (1 - (p : ℝ)⁻¹) *
                      |(nuMod d (p ^ c) : ℝ) - (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2|
                  ≤ 1 * (4 * d.natAbs : ℝ) :=
                    mul_le_mul h1mp_le1 hsub_abs (abs_nonneg _) zero_le_one
                _ = (4 * d.natAbs : ℝ) := one_mul _
            rw [abs_div, abs_of_pos hdb_pos]
            have hnu_ge1 : (1 : ℝ) ≤ (nuMod d (p ^ c) : ℝ) := by exact_mod_cast hpos
            calc |(1 - (p : ℝ)⁻¹) *
                    ((nuMod d (p ^ c) : ℝ) - (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2)| /
                    deltaBase d p
                ≤ (4 * d.natAbs : ℝ) / (3 / 8 : ℝ) :=
                  div_le_div₀ (by positivity) hnum_le (by norm_num) hdb_lo
              _ ≤ (12 * d.natAbs : ℝ) * 1 := by
                  have : (0 : ℝ) ≤ (d.natAbs : ℝ) := Nat.cast_nonneg _
                  linarith
              _ ≤ (12 * d.natAbs : ℝ) * (nuMod d (p ^ c) : ℝ) :=
                  mul_le_mul_of_nonneg_left hnu_ge1 (by positivity)
        · rw [if_neg hpd, one_mul]
          have hp2 : p ≠ 2 := fun h2 => hpd (h2 ▸ ⟨2 * d.natAbs, by ring⟩)
          have hnpd : ¬ (p : ℤ) ∣ d := fun hdvd =>
            hpd (dvd_mul_of_dvd_right (Int.natCast_dvd.mp hdvd) 4)
          have hnu_eq : nuMod d (p ^ (c + 1)) = nuMod d (p ^ c) := by
            rw [nuMod_prime_pow_of_not_dvd hp hp2 hnpd (by omega),
              nuMod_prime_pow_of_not_dvd hp hp2 hnpd hc_pos]
          rw [hnu_eq]
          have hrew : (1 - (p : ℝ)⁻¹) *
              ((nuMod d (p ^ c) : ℝ) - (nuMod d (p ^ c) : ℝ) / (p : ℝ) ^ 2) =
              (nuMod d (p ^ c) : ℝ) * ((1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹)) := by
            rw [div_eq_mul_inv]; ring
          have hnn_num : 0 ≤ (1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹) := by
            have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
            have : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
            nlinarith
          rw [hrew, mul_div_assoc, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (div_nonneg hnn_num hdb_pos.le)]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _)
            ((div_le_one hdb_pos).mpr hratio_le1)
      · rw [if_neg hpM, hfac_zero p hpS hpM, Nat.cast_one, mul_one]
        have hnn_num : 0 ≤ (1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹) := by
          have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          have : ((p : ℝ) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
          nlinarith
        rw [abs_div, abs_of_nonneg hnn_num, abs_of_pos hdb_pos]
        have hle1 : (1 - (p : ℝ)⁻¹) * (1 - ((p : ℝ) ^ 2)⁻¹) / deltaBase d p ≤ 1 :=
          (div_le_one hdb_pos).mpr hratio_le1
        split_ifs with hpd
        · have : (1 : ℝ) ≤ (12 * d.natAbs : ℝ) := by
            have : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd
            exact_mod_cast (by omega : 1 ≤ 12 * d.natAbs)
          linarith
        · exact hle1
    have hbad_prod : ∏ p ∈ S_D, (if p ∣ 4 * d.natAbs then (12 * d.natAbs : ℝ) else 1) ≤
        ((12 * d.natAbs) ^ (4 * d.natAbs) : ℝ) := by
      rw [← Finset.prod_filter, Finset.prod_const]
      have h12 : (1 : ℝ) ≤ (12 * d.natAbs : ℝ) := by
        have : 1 ≤ d.natAbs := Int.natAbs_pos.mpr hd
        exact_mod_cast (by omega : 1 ≤ 12 * d.natAbs)
      exact_mod_cast pow_le_pow_right₀ (by omega : 1 ≤ 12 * d.natAbs) hSbad_le
    calc ∏ p ∈ S_D, |_ / deltaBase d p|
        ≤ ∏ p ∈ S_D, ((if p ∣ 4 * d.natAbs then (12 * d.natAbs : ℝ) else 1) *
            (nuMod d (p ^ (M0.factorization p)) : ℝ)) :=
          finset_prod_le_prod_real S_D _ _ (fun _ _ => abs_nonneg _) hloc
      _ = (∏ p ∈ S_D, (if p ∣ 4 * d.natAbs then (12 * d.natAbs : ℝ) else 1)) *
            (∏ p ∈ S_D, (nuMod d (p ^ (M0.factorization p)) : ℝ)) :=
          Finset.prod_mul_distrib
      _ ≤ ((12 * d.natAbs) ^ (4 * d.natAbs) : ℝ) * (nuMod d M0 : ℝ) := by
          rw [← hnu_prod]
          exact mul_le_mul_of_nonneg_right hbad_prod (Nat.cast_nonneg _)
  · rw [abs_zero]
    positivity

/-! ### Multiplicative Factorization of `sieveTerm` Across Radical `R_D` and Coprime `Q_c` -/

private lemma moebius_one_real : (μ (1 : ℕ) : ℝ) = 1 := by
  simpa using moebius_sum_divisors_eq (le_refl 1)

private lemma moebius_mul_prime_of_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ {y : ℕ}, 1 ≤ y → ¬ (p ∣ y) → (μ (p * y) : ℝ) = -(μ y : ℝ) := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro hy hnot
    have hdiv_eq : (p * y).divisors = y.divisors ∪ y.divisors.image (p * ·) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Nat.mem_divisors]
      have hne1 : p * y ≠ 0 := Nat.mul_ne_zero hp.ne_zero (by omega)
      have hne2 : y ≠ 0 := by omega
      constructor
      · rintro ⟨hdvd, _⟩
        by_cases hpx : p ∣ x
        · obtain ⟨z, rfl⟩ := hpx
          exact Or.inr ⟨z, ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd, hne2⟩, rfl⟩
        · have hcx : Nat.Coprime x p := (hp.coprime_iff_not_dvd.mpr hpx).symm
          exact Or.inl ⟨hcx.dvd_of_dvd_mul_left hdvd, hne2⟩
      · rintro (⟨hdvd, _⟩ | ⟨z, ⟨hdvd, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hdvd p, hne1⟩
        · exact ⟨Nat.mul_dvd_mul_left p hdvd, hne1⟩
    have hdisj : Disjoint y.divisors (y.divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx2
      exact hnot (dvd_trans (dvd_mul_right p z) (Nat.dvd_of_mem_divisors hx1))
    have hinj : Function.Injective (p * ·) := fun a b h => Nat.mul_left_cancel hp.pos h
    have hpy_ne1 : p * y ≠ 1 := by have := hp.two_le; nlinarith
    have hsum0 := moebius_sum_divisors_eq (Nat.mul_pos hp.pos hy)
    rw [if_neg hpy_ne1, hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => hinj h)] at hsum0
    have hy_mem : y ∈ y.divisors := Nat.mem_divisors.mpr ⟨dvd_refl y, by omega⟩
    have herase : ∑ z ∈ y.divisors, (μ (p * z) : ℝ) =
        (μ (p * y) : ℝ) + ∑ z ∈ y.divisors.erase y, (-(μ z : ℝ)) := by
      conv_lhs => rw [← Finset.insert_erase hy_mem]
      rw [Finset.sum_insert (Finset.notMem_erase y _)]
      congr 1
      refine Finset.sum_congr rfl fun z hz => ?_
      rcases Finset.mem_erase.mp hz with ⟨hz_ne, hz_div⟩
      have hzd : z ∣ y := Nat.dvd_of_mem_divisors hz_div
      have hz_pos : 1 ≤ z := Nat.pos_of_dvd_of_pos hzd hy
      have hz_lt : z < y := lt_of_le_of_ne (Nat.le_of_dvd hy hzd) hz_ne
      exact ih z hz_lt hz_pos (fun hpz => hnot (dvd_trans hpz hzd))
    have hsum_y : ∑ z ∈ y.divisors, (μ z : ℝ) =
        (μ y : ℝ) + ∑ z ∈ y.divisors.erase y, (μ z : ℝ) := by
      conv_lhs => rw [← Finset.insert_erase hy_mem]
      rw [Finset.sum_insert (Finset.notMem_erase y _)]
    rw [herase, Finset.sum_neg_distrib, hsum_y] at hsum0
    linarith

private lemma moebius_mul_of_coprime :
    ∀ {a b : ℕ}, Squarefree a → Squarefree b → Nat.Coprime a b →
      (μ (a * b) : ℝ) = (μ a : ℝ) * (μ b : ℝ) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b ha hb hcop
    by_cases ha1 : a = 1
    · subst ha1; rw [one_mul, moebius_one_real, one_mul]
    · set p := a.minFac
      have hp : p.Prime := Nat.minFac_prime ha1
      have hpd : p ∣ a := Nat.minFac_dvd a
      set a' := a / p
      have ha_eq : a = p * a' := (Nat.mul_div_cancel' hpd).symm
      have ha'_sf : Squarefree a' := ha.squarefree_of_dvd ⟨p, by rw [ha_eq, mul_comm]⟩
      have ha'_pos : 1 ≤ a' := Nat.pos_of_ne_zero ha'_sf.ne_zero
      have ha'_lt : a' < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha.ne_zero) hp.one_lt
      have hnot_pa' : ¬ (p ∣ a') := by
        intro hpa'
        obtain ⟨k, hk⟩ := hpa'
        exact hp.not_isUnit (ha p ⟨k, by rw [ha_eq, hk]; ring⟩)
      have hnot_pb : ¬ (p ∣ b) := fun hpb =>
        hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd hpb))
      have hnot_pa'b : ¬ (p ∣ a' * b) := by
        rw [hp.dvd_mul]; tauto
      have hcop' : Nat.Coprime a' b := hcop.coprime_dvd_left ⟨p, by rw [ha_eq, mul_comm]⟩
      have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb.ne_zero
      rw [ha_eq, mul_assoc, moebius_mul_prime_of_not_dvd hp (Nat.mul_pos ha'_pos hb_pos) hnot_pa'b,
        moebius_mul_prime_of_not_dvd hp ha'_pos hnot_pa', ih a' ha'_lt ha'_sf hb hcop']
      ring

private lemma moebius_eq_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∀ {x : ℕ}, x ∣ ∏ p ∈ S, p →
      (μ x : ℝ) = ∏ p ∈ S, (if p ∣ x then (-1 : ℝ) else 1) := by
  induction S using Finset.cons_induction with
  | empty =>
    intro x hx
    have hx1 : x = 1 := Nat.dvd_one.mp (by simpa using hx)
    subst hx1; simpa using moebius_one_real
  | cons p0 S' hp0_not ih =>
    have hp0 : p0.Prime := hS p0 (Finset.mem_cons_self p0 S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    set R' := ∏ q ∈ S', q
    have hR'_pos : 1 ≤ R' := Finset.prod_pos fun q hq => (hS' q hq).pos
    have hp0_not_R' : ¬ (p0 ∣ R') := not_dvd_prod_primes_of_notMem hS' hp0 hp0_not
    intro x hx
    rw [Finset.prod_cons] at hx ⊢
    by_cases hpx : p0 ∣ x
    · obtain ⟨y, rfl⟩ := hpx
      have hy_dvd : y ∣ R' := (Nat.mul_dvd_mul_iff_left hp0.pos).mp hx
      have hy_pos : 1 ≤ y := Nat.pos_of_dvd_of_pos hy_dvd hR'_pos
      have hp0_ny : ¬ (p0 ∣ y) := fun h => hp0_not_R' (dvd_trans h hy_dvd)
      rw [if_pos (dvd_mul_right p0 y), moebius_mul_prime_of_not_dvd hp0 hy_pos hp0_ny,
        ih hS' hy_dvd, neg_one_mul]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq_pr : q.Prime := hS' q hq
      have hqp0 : q ≠ p0 := fun heq => hp0_not (heq ▸ hq)
      have hcop : Nat.Coprime q p0 :=
        hq_pr.coprime_iff_not_dvd.mpr fun hd =>
          hqp0 ((Nat.dvd_prime hp0).mp hd |>.resolve_left hq_pr.ne_one)
      have hdvd_iff : (q ∣ p0 * y) ↔ (q ∣ y) := hcop.dvd_mul_left
      by_cases hqy : q ∣ y
      · rw [if_pos (hdvd_iff.mpr hqy), if_pos hqy]
      · rw [if_neg (fun h => hqy (hdvd_iff.mp h)), if_neg hqy]
    · rw [if_neg hpx, one_mul]
      have hcx : Nat.Coprime x p0 := (hp0.coprime_iff_not_dvd.mpr hpx).symm
      exact ih hS' (hcx.dvd_of_dvd_mul_left hx)

private lemma cast_eq_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∀ {x : ℕ}, x ∣ ∏ p ∈ S, p →
      (x : ℝ) = ∏ p ∈ S, (if p ∣ x then (p : ℝ) else 1) := by
  induction S using Finset.cons_induction with
  | empty =>
    intro x hx
    have hx1 : x = 1 := Nat.dvd_one.mp (by simpa using hx)
    subst hx1; simp
  | cons p0 S' hp0_not ih =>
    have hp0 : p0.Prime := hS p0 (Finset.mem_cons_self p0 S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq => hS q (Finset.mem_cons_of_mem hq)
    set R' := ∏ q ∈ S', q
    have hp0_not_R' : ¬ (p0 ∣ R') := not_dvd_prod_primes_of_notMem hS' hp0 hp0_not
    intro x hx
    rw [Finset.prod_cons] at hx ⊢
    by_cases hpx : p0 ∣ x
    · obtain ⟨y, rfl⟩ := hpx
      have hy_dvd : y ∣ R' := (Nat.mul_dvd_mul_iff_left hp0.pos).mp hx
      rw [if_pos (dvd_mul_right p0 y), Nat.cast_mul, ih hS' hy_dvd]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq_pr : q.Prime := hS' q hq
      have hqp0 : q ≠ p0 := fun heq => hp0_not (heq ▸ hq)
      have hcop : Nat.Coprime q p0 :=
        hq_pr.coprime_iff_not_dvd.mpr fun hd =>
          hqp0 ((Nat.dvd_prime hp0).mp hd |>.resolve_left hq_pr.ne_one)
      have hdvd_iff : (q ∣ p0 * y) ↔ (q ∣ y) := hcop.dvd_mul_left
      by_cases hqy : q ∣ y
      · rw [if_pos (hdvd_iff.mpr hqy), if_pos hqy]
      · rw [if_neg (fun h => hqy (hdvd_iff.mp h)), if_neg hqy]
    · rw [if_neg hpx, one_mul]
      have hcx : Nat.Coprime x p0 := (hp0.coprime_iff_not_dvd.mpr hpx).symm
      exact ih hS' (hcx.dvd_of_dvd_mul_left hx)

private lemma gcd_mul_right_of_coprime {x y m : ℕ} (hc : Nat.Coprime y m) :
    Nat.gcd (x * y) m = Nat.gcd x m := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left x m) (dvd_mul_right x y))
    (Nat.gcd_dvd_right x m))
  have hg_m : Nat.gcd (x * y) m ∣ m := Nat.gcd_dvd_right _ _
  have hg_xy : Nat.gcd (x * y) m ∣ x * y := Nat.gcd_dvd_left _ _
  have hcop_gy : Nat.Coprime (Nat.gcd (x * y) m) y := hc.symm.coprime_dvd_left hg_m
  exact Nat.dvd_gcd (hcop_gy.dvd_of_dvd_mul_right hg_xy) hg_m

private lemma coprime_of_coprime_prod_primeFactors {y n : ℕ} (hn : 1 ≤ n)
    (hc : Nat.Coprime y (∏ p ∈ n.primeFactors, p)) : Nat.Coprime y n := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  set p := (Nat.gcd y n).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpy : p ∣ y := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left y n)
  have hpn : p ∣ n := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right y n)
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  have hp_prod : p ∣ ∏ q ∈ n.primeFactors, q := Finset.dvd_prod_of_mem _ hp_mem
  exact hp.ne_one (Nat.dvd_one.mp (hc.gcd_eq_one ▸ Nat.dvd_gcd hpy hp_prod))

private lemma eq_of_squarefree_same_prime_dvd {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hiff : ∀ p : ℕ, p.Prime → (p ∣ a ↔ p ∣ b)) : a = b := by
  rw [← prod_primeFactors_of_squarefree ha, ← prod_primeFactors_of_squarefree hb]
  congr 1
  ext p
  simp only [Nat.mem_primeFactors]
  exact ⟨fun ⟨hp, hpa, _⟩ => ⟨hp, (hiff p hp).mp hpa, hb.ne_zero⟩,
    fun ⟨hp, hpb, _⟩ => ⟨hp, (hiff p hp).mpr hpb, ha.ne_zero⟩⟩

private lemma mul_sieve_algebra (mk1 mk2 m11 m12 m21 m22 me ng c1 c2 e q1 q2 : ℝ) :
    (mk1 * mk2) * (m11 * m12) * (m21 * m22) * me * ng *
      ((c1 * c2) / (e * (q1 * q2) ^ 3)) =
    (mk1 * m11 * m21 * me * ng * (c1 / (e * q1 ^ 3))) *
      (mk2 * m12 * m22 * (c2 / q2 ^ 3)) := by
  have hpow : e * (q1 * q2) ^ 3 = (e * q1 ^ 3) * q2 ^ 3 := by ring
  rw [hpow, ← div_mul_div_comm]
  ring

/-- Coprime-prime 3-tuple sieve weight (independent of `(w₁, w₂, M₀)`). -/
private def copSieveTerm (d : ℤ) (kc a1c a2c : ℕ) : ℝ :=
  if Squarefree kc ∧ Squarefree a1c ∧ Squarefree a2c then
    let Luc := Nat.lcm a1c a2c
    let Qc := Nat.lcm kc Luc
    (μ kc : ℝ) * (μ a1c : ℝ) * (μ a2c : ℝ) *
      ((∏ p ∈ Qc.primeFactors, (localPrimeCount d Luc a1c a2c kc p : ℝ)) / (Qc : ℝ) ^ 3)
  else 0

private lemma sieveTerm_mul_coprime (d : ℤ) {w1 w2 M0 : ℕ}
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hM0 : 1 ≤ M0)
    (hw12 : Nat.Coprime w1 w2) (hM12 : Nat.Coprime M0 (w1 * w2))
    {k0d a1d a2d e kc a1c a2c : ℕ}
    (hk0d : k0d ∣ ∏ p ∈ (w1 * w2 * M0).primeFactors, p)
    (ha1d : a1d ∣ ∏ p ∈ (w1 * w2 * M0).primeFactors, p)
    (ha2d : a2d ∣ ∏ p ∈ (w1 * w2 * M0).primeFactors, p)
    (he : e ∣ ∏ p ∈ (w1 * w2 * M0).primeFactors, p)
    (hkc : Nat.Coprime kc (∏ p ∈ (w1 * w2 * M0).primeFactors, p))
    (ha1c : Nat.Coprime a1c (∏ p ∈ (w1 * w2 * M0).primeFactors, p))
    (ha2c : Nat.Coprime a2c (∏ p ∈ (w1 * w2 * M0).primeFactors, p)) :
    sieveTerm d w1 w2 M0 (k0d * kc) (a1d * a1c) (a2d * a2c) e =
      sieveTerm d w1 w2 M0 k0d a1d a2d e * copSieveTerm d kc a1c a2c := by
  set S_D := (w1 * w2 * M0).primeFactors
  have hS_D : ∀ p ∈ S_D, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  set R_D := ∏ p ∈ S_D, p
  have hRD_sf : Squarefree R_D := (squarefree_and_primeFactors_prod_primes hS_D).1
  have hk0d_sf : Squarefree k0d := hRD_sf.squarefree_of_dvd hk0d
  have ha1d_sf : Squarefree a1d := hRD_sf.squarefree_of_dvd ha1d
  have ha2d_sf : Squarefree a2d := hRD_sf.squarefree_of_dvd ha2d
  have he_sf : Squarefree e := hRD_sf.squarefree_of_dvd he
  have hprod_pos : 1 ≤ w1 * w2 * M0 := Nat.mul_pos (Nat.mul_pos hw1 hw2) hM0
  have hkc_all : Nat.Coprime kc (w1 * w2 * M0) := coprime_of_coprime_prod_primeFactors hprod_pos hkc
  have ha1c_all : Nat.Coprime a1c (w1 * w2 * M0) := coprime_of_coprime_prod_primeFactors hprod_pos ha1c
  have ha2c_all : Nat.Coprime a2c (w1 * w2 * M0) := coprime_of_coprime_prod_primeFactors hprod_pos ha2c
  have hkc_w1 : Nat.Coprime kc w1 :=
    hkc_all.coprime_dvd_right (dvd_trans (dvd_mul_right w1 w2) (dvd_mul_right (w1 * w2) M0))
  have hkc_w2 : Nat.Coprime kc w2 :=
    hkc_all.coprime_dvd_right (dvd_trans (dvd_mul_left w2 w1) (dvd_mul_right (w1 * w2) M0))
  have hkc_M0 : Nat.Coprime kc M0 := hkc_all.coprime_dvd_right (dvd_mul_left M0 (w1 * w2))
  have ha1c_M0 : Nat.Coprime a1c M0 := ha1c_all.coprime_dvd_right (dvd_mul_left M0 (w1 * w2))
  have ha2c_M0 : Nat.Coprime a2c M0 := ha2c_all.coprime_dvd_right (dvd_mul_left M0 (w1 * w2))
  by_cases hcsf : Squarefree kc ∧ Squarefree a1c ∧ Squarefree a2c
  · rcases hcsf with ⟨hkc_sf, ha1c_sf, ha2c_sf⟩
    by_cases hdiv_cond : Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0
    · rcases hdiv_cond with ⟨ha1d_M0, ha2d_M0, he_M0⟩
      have hcop_k : Nat.Coprime k0d kc := (hkc.coprime_dvd_right hk0d).symm
      have hcop_a1 : Nat.Coprime a1d a1c := (ha1c.coprime_dvd_right ha1d).symm
      have hcop_a2 : Nat.Coprime a2d a2c := (ha2c.coprime_dvd_right ha2d).symm
      have hk_sf : Squarefree (k0d * kc) := hcop_k.lcm_eq_mul ▸ squarefree_lcm hk0d_sf hkc_sf
      have ha1_sf : Squarefree (a1d * a1c) := hcop_a1.lcm_eq_mul ▸ squarefree_lcm ha1d_sf ha1c_sf
      have ha2_sf : Squarefree (a2d * a2c) := hcop_a2.lcm_eq_mul ▸ squarefree_lcm ha2d_sf ha2c_sf
      have ha1_M0 : Nat.Coprime (a1d * a1c) M0 := ha1d_M0.mul_left ha1c_M0
      have ha2_M0 : Nat.Coprime (a2d * a2c) M0 := ha2d_M0.mul_left ha2c_M0
      -- Evaluate gcd components of k0d * kc
      set k01 := Nat.gcd k0d w1
      set k02 := Nat.gcd k0d w2
      set gk := Nat.gcd k0d M0
      have hgk1 : Nat.gcd (k0d * kc) w1 = k01 := gcd_mul_right_of_coprime hkc_w1
      have hgk2 : Nat.gcd (k0d * kc) w2 = k02 := gcd_mul_right_of_coprime hkc_w2
      have hgkm : Nat.gcd (k0d * kc) M0 = gk := gcd_mul_right_of_coprime hkc_M0
      -- Show k0d = k01 * k02 * gk so K0_d = 1 and K0_full = kc
      have hk0d_eq : k01 * k02 * gk = k0d := by
        have hc12 : Nat.Coprime k01 k02 :=
          (hw12.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
        have hc12_m : Nat.Coprime (k01 * k02) gk := by
          have hw12_M0 : Nat.Coprime (w1 * w2) M0 := hM12.symm
          exact (hw12_M0.coprime_dvd_left
            (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))).coprime_dvd_right
            (Nat.gcd_dvd_right _ _)
        have hsf1 : Squarefree k01 := hk0d_sf.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
        have hsf2 : Squarefree k02 := hk0d_sf.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
        have hsfg : Squarefree gk := hk0d_sf.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
        have hsf12 : Squarefree (k01 * k02) := hc12.lcm_eq_mul ▸ squarefree_lcm hsf1 hsf2
        have hsf12g : Squarefree (k01 * k02 * gk) :=
          hc12_m.lcm_eq_mul ▸ squarefree_lcm hsf12 hsfg
        refine eq_of_squarefree_same_prime_dvd hsf12g hk0d_sf fun p hp => ?_
        rw [hp.dvd_mul, hp.dvd_mul]
        constructor
        · rintro ((h1 | h2) | h3)
          · exact dvd_trans h1 (Nat.gcd_dvd_left _ _)
          · exact dvd_trans h2 (Nat.gcd_dvd_left _ _)
          · exact dvd_trans h3 (Nat.gcd_dvd_left _ _)
        · intro hpk
          have hpR : p ∣ R_D := dvd_trans hpk hk0d
          have hp_mem : p ∈ S_D := by
            rw [← (squarefree_and_primeFactors_prod_primes hS_D).2]
            exact Nat.mem_primeFactors.mpr ⟨hp, hpR, hRD_sf.ne_zero⟩
          have hp_prod : p ∣ w1 * w2 * M0 := (Nat.mem_primeFactors.mp hp_mem).2.1
          rw [hp.dvd_mul, hp.dvd_mul] at hp_prod
          rcases hp_prod with (hpw1 | hpw2) | hpM
          · exact Or.inl (Or.inl (Nat.dvd_gcd hpk hpw1))
          · exact Or.inl (Or.inr (Nat.dvd_gcd hpk hpw2))
          · exact Or.inr (Nat.dvd_gcd hpk hpM)
      have hk0d_pos : 0 < k0d := Nat.pos_of_ne_zero hk0d_sf.ne_zero
      have hK0_d : k0d / (k01 * k02 * gk) = 1 := by
        rw [hk0d_eq]; exact Nat.div_self hk0d_pos
      have hK0_full : (k0d * kc) / (k01 * k02 * gk) = kc := by
        rw [hk0d_eq, mul_comm k0d kc]; exact Nat.mul_div_left kc hk0d_pos
      -- Show Q = Qd * Qc with Coprime Qd Qc
      set Lud := Nat.lcm a1d a2d
      set L1d := Nat.lcm a1d k01
      set L2d := Nat.lcm a2d k02
      set Qd := qRadOf w1 w2 M0 k0d a1d a2d
      have hQd_def : Qd = Nat.lcm 1 (Nat.lcm Lud (Nat.lcm L1d L2d)) := by
        unfold Qd qRadOf; dsimp only; rw [hK0_d]
      set Luc := Nat.lcm a1c a2c
      set Qc := Nat.lcm kc Luc
      set Lu := Nat.lcm (a1d * a1c) (a2d * a2c)
      set L1 := Nat.lcm (a1d * a1c) k01
      set L2 := Nat.lcm (a2d * a2c) k02
      set Q := qRadOf w1 w2 M0 (k0d * kc) (a1d * a1c) (a2d * a2c)
      have hQ_def : Q = Nat.lcm kc (Nat.lcm Lu (Nat.lcm L1 L2)) := by
        unfold Q qRadOf; dsimp only; rw [hgk1, hgk2, hgkm, hK0_full]
      have hQd_dvd_RD : Qd ∣ R_D := by
        rw [hQd_def]
        exact Nat.lcm_dvd (one_dvd _)
          (Nat.lcm_dvd (Nat.lcm_dvd ha1d ha2d)
            (Nat.lcm_dvd (Nat.lcm_dvd ha1d (dvd_trans (Nat.gcd_dvd_left _ _) hk0d))
              (Nat.lcm_dvd ha2d (dvd_trans (Nat.gcd_dvd_left _ _) hk0d))))
      have hQd_sf : Squarefree Qd := hRD_sf.squarefree_of_dvd hQd_dvd_RD
      have hQc_sf : Squarefree Qc :=
        squarefree_lcm hkc_sf (squarefree_lcm ha1c_sf ha2c_sf)
      have hQc_RD : Nat.Coprime Qc R_D :=
        (hkc.mul_left (ha1c.mul_left ha2c)).coprime_dvd_left
          (dvd_trans (Nat.lcm_dvd_mul kc Luc) (Nat.mul_dvd_mul_left kc (Nat.lcm_dvd_mul a1c a2c)))
      have hcop_QdQc : Nat.Coprime Qd Qc := (hQc_RD.coprime_dvd_right hQd_dvd_RD).symm
      have hQ_sf : Squarefree Q := by
        rw [hQ_def]
        exact squarefree_lcm hkc_sf
          (squarefree_lcm (squarefree_lcm ha1_sf ha2_sf)
            (squarefree_lcm
              (squarefree_lcm ha1_sf (hk0d_sf.squarefree_of_dvd (Nat.gcd_dvd_left _ _)))
              (squarefree_lcm ha2_sf (hk0d_sf.squarefree_of_dvd (Nat.gcd_dvd_left _ _)))))
      have hQ_eq : Q = Qd * Qc := by
        refine eq_of_squarefree_same_prime_dvd hQ_sf
          (hcop_QdQc.lcm_eq_mul ▸ squarefree_lcm hQd_sf hQc_sf) fun p hp => ?_
        rw [hQ_def, hQd_def, hp.dvd_mul]
        simp only [dvd_lcm_iff_prime hp, Nat.dvd_one, hp.ne_one, false_or]
        dsimp only [Qc, Luc, Lu, L1, L2, Lud, L1d, L2d]
        simp only [dvd_lcm_iff_prime hp, hp.dvd_mul]
        tauto
      -- Split qRadTripleCount across Qd.primeFactors and Qc.primeFactors
      have hpf_disj : Disjoint Qd.primeFactors Qc.primeFactors :=
        hcop_QdQc.disjoint_primeFactors
      have hcount_mul :
          (qRadTripleCount d w1 w2 M0 (k0d * kc) (a1d * a1c) (a2d * a2c) : ℝ) =
            (qRadTripleCount d w1 w2 M0 k0d a1d a2d : ℝ) *
              (∏ p ∈ Qc.primeFactors, (localPrimeCount d Luc a1c a2c kc p : ℝ)) := by
        have h1 : qRadTripleCount d w1 w2 M0 (k0d * kc) (a1d * a1c) (a2d * a2c) =
            ∏ p ∈ Q.primeFactors, localPrimeCount d Lu L1 L2 kc p := by
          unfold qRadTripleCount; dsimp only
          rw [hgk1, hgk2, hgkm, hK0_full, ← hQ_def]
        have h2 : qRadTripleCount d w1 w2 M0 k0d a1d a2d =
            ∏ p ∈ Qd.primeFactors, localPrimeCount d Lud L1d L2d 1 p := by
          unfold qRadTripleCount; dsimp only
          rw [hK0_d, ← hQd_def]
        rw [h1, h2, hQ_eq, hcop_QdQc.primeFactors_mul, Finset.prod_union hpf_disj,
          Nat.cast_mul]
        simp only [Nat.cast_prod]
        congr 1
        · refine Finset.prod_congr rfl fun p hpQ => ?_
          have hp : p.Prime := (Nat.mem_primeFactors.mp hpQ).1
          have hpR : p ∣ R_D := dvd_trans (Nat.dvd_of_mem_primeFactors hpQ) hQd_dvd_RD
          have hpn_kc : ¬ (p ∣ kc) := fun h =>
            hp.ne_one (Nat.dvd_one.mp (hkc.gcd_eq_one ▸ Nat.dvd_gcd h hpR))
          have hpn_a1c : ¬ (p ∣ a1c) := fun h =>
            hp.ne_one (Nat.dvd_one.mp (ha1c.gcd_eq_one ▸ Nat.dvd_gcd h hpR))
          have hpn_a2c : ¬ (p ∣ a2c) := fun h =>
            hp.ne_one (Nat.dvd_one.mp (ha2c.gcd_eq_one ▸ Nat.dvd_gcd h hpR))
          have hp_Lu : p ∣ Lu ↔ p ∣ Lud := by
            dsimp [Lu, Lud]
            simp only [dvd_lcm_iff_prime hp, hp.dvd_mul]
            tauto
          have hp_L1 : p ∣ L1 ↔ p ∣ L1d := by
            dsimp [L1, L1d]
            simp only [dvd_lcm_iff_prime hp, hp.dvd_mul]
            tauto
          have hp_L2 : p ∣ L2 ↔ p ∣ L2d := by
            dsimp [L2, L2d]
            simp only [dvd_lcm_iff_prime hp, hp.dvd_mul]
            tauto
          unfold localPrimeCount
          rw [if_neg hpn_kc, if_neg (fun h1 => hp.ne_one (Nat.dvd_one.mp h1))]
          congr 1
          simp only [hp_Lu, hp_L1, hp_L2]
        · refine Finset.prod_congr rfl fun p hpQ => ?_
          have hp : p.Prime := (Nat.mem_primeFactors.mp hpQ).1
          have hpQc : p ∣ Qc := Nat.dvd_of_mem_primeFactors hpQ
          have hpn_RD : ¬ (p ∣ R_D) := fun h =>
            hp.ne_one (Nat.dvd_one.mp (hQc_RD.gcd_eq_one ▸ Nat.dvd_gcd hpQc h))
          have hpn_a1d : ¬ (p ∣ a1d) := fun h => hpn_RD (dvd_trans h ha1d)
          have hpn_a2d : ¬ (p ∣ a2d) := fun h => hpn_RD (dvd_trans h ha2d)
          have hpn_k01 : ¬ (p ∣ k01) := fun h =>
            hpn_RD (dvd_trans (dvd_trans h (Nat.gcd_dvd_left _ _)) hk0d)
          have hpn_k02 : ¬ (p ∣ k02) := fun h =>
            hpn_RD (dvd_trans (dvd_trans h (Nat.gcd_dvd_left _ _)) hk0d)
          have hp_Lu : p ∣ Lu ↔ p ∣ Luc := by
            dsimp [Lu, Luc]
            simp only [dvd_lcm_iff_prime hp, hp.dvd_mul, hpn_a1d, hpn_a2d, false_or]
          have hp_L1 : p ∣ L1 ↔ p ∣ a1c := by
            dsimp [L1]
            simp only [dvd_lcm_iff_prime hp, hp.dvd_mul, hpn_a1d, hpn_k01, false_or, or_false]
          have hp_L2 : p ∣ L2 ↔ p ∣ a2c := by
            dsimp [L2]
            simp only [dvd_lcm_iff_prime hp, hp.dvd_mul, hpn_a2d, hpn_k02, false_or, or_false]
          unfold localPrimeCount
          congr 1
          simp only [hp_Lu, hp_L1, hp_L2]
      -- Assemble sieveTerm multiplication!
      unfold sieveTerm copSieveTerm
      rw [if_pos ⟨hk_sf, ha1_sf, ha2_sf, he_sf, ha1_M0, ha2_M0, he_M0⟩,
        if_pos ⟨hk0d_sf, ha1d_sf, ha2d_sf, he_sf, ha1d_M0, ha2d_M0, he_M0⟩,
        if_pos ⟨hkc_sf, ha1c_sf, ha2c_sf⟩]
      dsimp only
      change (μ (k0d * kc) : ℝ) * (μ (a1d * a1c) : ℝ) * (μ (a2d * a2c) : ℝ) * (μ e : ℝ) *
          ((nuMod d (M0 * Nat.gcd (k0d * kc) M0) : ℝ) / (Nat.gcd (k0d * kc) M0 : ℝ) ^ 2) *
          ((qRadTripleCount d w1 w2 M0 (k0d * kc) (a1d * a1c) (a2d * a2c) : ℝ) /
            ((e : ℝ) * (Q : ℝ) ^ 3)) =
        ((μ k0d : ℝ) * (μ a1d : ℝ) * (μ a2d : ℝ) * (μ e : ℝ) *
          ((nuMod d (M0 * gk) : ℝ) / (gk : ℝ) ^ 2) *
          ((qRadTripleCount d w1 w2 M0 k0d a1d a2d : ℝ) / ((e : ℝ) * (Qd : ℝ) ^ 3))) *
        ((μ kc : ℝ) * (μ a1c : ℝ) * (μ a2c : ℝ) *
          ((∏ p ∈ Qc.primeFactors, (localPrimeCount d Luc a1c a2c kc p : ℝ)) / (Qc : ℝ) ^ 3))
      rw [hgkm, hcount_mul, hQ_eq, Nat.cast_mul,
        moebius_mul_of_coprime hk0d_sf hkc_sf hcop_k,
        moebius_mul_of_coprime ha1d_sf ha1c_sf hcop_a1,
        moebius_mul_of_coprime ha2d_sf ha2c_sf hcop_a2]
      exact mul_sieve_algebra _ _ _ _ _ _ _ _ _ _ _ _ _
    · have hnot_full : ¬ (Nat.Coprime (a1d * a1c) M0 ∧ Nat.Coprime (a2d * a2c) M0 ∧ e ∣ M0) := by
        rintro ⟨hc1, hc2, heM⟩
        exact hdiv_cond ⟨hc1.coprime_dvd_left (dvd_mul_right a1d a1c),
          hc2.coprime_dvd_left (dvd_mul_right a2d a2c), heM⟩
      unfold sieveTerm
      rw [if_neg (fun h => hnot_full ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩),
        if_neg (fun h => hdiv_cond ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩), zero_mul]
  · have hnot_sf : ¬ (Squarefree (k0d * kc) ∧ Squarefree (a1d * a1c) ∧ Squarefree (a2d * a2c)) := by
      rintro ⟨h1, h2, h3⟩
      exact hcsf ⟨h1.squarefree_of_dvd ⟨k0d, mul_comm k0d kc⟩,
        h2.squarefree_of_dvd ⟨a1d, mul_comm a1d a1c⟩,
        h3.squarefree_of_dvd ⟨a2d, mul_comm a2d a2c⟩⟩
    unfold sieveTerm copSieveTerm
    rw [if_neg (fun h => hnot_sf ⟨h.1, h.2.1, h.2.2.1⟩), if_neg hcsf, mul_zero]

/-! ### Local 4-Boolean Product Identity and Bounds on `R_D.divisors` and `Q_c` -/

private def locDivTerm (d : ℤ) (w1 M0 p : ℕ) (bk b1 b2 be : Bool) : ℝ :=
  if p ∣ M0 then
    if b1 || b2 then 0
    else
      (if bk then (-1 : ℝ) else 1) * (if be then -(p : ℝ)⁻¹ else 1) *
        (if bk then (nuMod d (p ^ (M0.factorization p + 1)) : ℝ) / (p : ℝ) ^ 2
         else (nuMod d (p ^ (M0.factorization p)) : ℝ))
  else
    if be then 0
    else
      let bw1 : Bool := decide (p ∣ w1)
      let lu : Bool := b1 || b2
      let l1 : Bool := b1 || (bk && bw1)
      let l2 : Bool := b2 || (bk && !bw1)
      (if bk then (-1 : ℝ) else 1) * (if b1 then (-1 : ℝ) else 1) *
        (if b2 then (-1 : ℝ) else 1) *
        ((if lu then (p : ℝ)⁻¹ else 1) *
         (if l1 then (p : ℝ)⁻¹ else 1) *
         (if l2 then (p : ℝ)⁻¹ else 1))

private lemma sieveTerm_eq_prod_locDivTerm (d : ℤ) {w1 w2 M0 : ℕ}
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hM0 : 1 ≤ M0)
    (hw12 : Nat.Coprime w1 w2) (hM12 : Nat.Coprime M0 (w1 * w2))
    {k0d a1d a2d e : ℕ}
    (hk0d : k0d ∣ ∏ p ∈ (w1 * w2 * M0).primeFactors, p)
    (ha1d : a1d ∣ ∏ p ∈ (w1 * w2 * M0).primeFactors, p)
    (ha2d : a2d ∣ ∏ p ∈ (w1 * w2 * M0).primeFactors, p)
    (he : e ∣ ∏ p ∈ (w1 * w2 * M0).primeFactors, p) :
    sieveTerm d w1 w2 M0 k0d a1d a2d e =
      ∏ p ∈ (w1 * w2 * M0).primeFactors,
        locDivTerm d w1 M0 p (decide (p ∣ k0d)) (decide (p ∣ a1d))
          (decide (p ∣ a2d)) (decide (p ∣ e)) := by
  set S_D := (w1 * w2 * M0).primeFactors
  have hS_D : ∀ p ∈ S_D, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  set R_D := ∏ p ∈ S_D, p
  obtain ⟨hRD_sf, hRD_pf⟩ := squarefree_and_primeFactors_prod_primes hS_D
  have hk0d_sf : Squarefree k0d := hRD_sf.squarefree_of_dvd hk0d
  have ha1d_sf : Squarefree a1d := hRD_sf.squarefree_of_dvd ha1d
  have ha2d_sf : Squarefree a2d := hRD_sf.squarefree_of_dvd ha2d
  have he_sf : Squarefree e := hRD_sf.squarefree_of_dvd he
  by_cases hvalid : Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0
  · rcases hvalid with ⟨ha1d_M0, ha2d_M0, he_M0⟩
    set k01 := Nat.gcd k0d w1
    set k02 := Nat.gcd k0d w2
    set gk := Nat.gcd k0d M0
    have hk0d_eq : k01 * k02 * gk = k0d := by
      have hc12 : Nat.Coprime k01 k02 :=
        (hw12.coprime_dvd_left (Nat.gcd_dvd_right _ _)).coprime_dvd_right (Nat.gcd_dvd_right _ _)
      have hc12_m : Nat.Coprime (k01 * k02) gk :=
        (hM12.symm.coprime_dvd_left
          (Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))).coprime_dvd_right
          (Nat.gcd_dvd_right _ _)
      have hsf12 : Squarefree (k01 * k02) :=
        hc12.lcm_eq_mul ▸ squarefree_lcm
          (hk0d_sf.squarefree_of_dvd (Nat.gcd_dvd_left _ _))
          (hk0d_sf.squarefree_of_dvd (Nat.gcd_dvd_left _ _))
      have hsf12g : Squarefree (k01 * k02 * gk) :=
        hc12_m.lcm_eq_mul ▸ squarefree_lcm hsf12
          (hk0d_sf.squarefree_of_dvd (Nat.gcd_dvd_left _ _))
      refine eq_of_squarefree_same_prime_dvd hsf12g hk0d_sf fun p hp => ?_
      rw [hp.dvd_mul, hp.dvd_mul]
      constructor
      · rintro ((h1 | h2) | h3)
        · exact dvd_trans h1 (Nat.gcd_dvd_left _ _)
        · exact dvd_trans h2 (Nat.gcd_dvd_left _ _)
        · exact dvd_trans h3 (Nat.gcd_dvd_left _ _)
      · intro hpk
        have hp_mem : p ∈ S_D := by
          rw [← hRD_pf]
          exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpk hk0d, hRD_sf.ne_zero⟩
        have hp_prod : p ∣ w1 * w2 * M0 := (Nat.mem_primeFactors.mp hp_mem).2.1
        rw [hp.dvd_mul, hp.dvd_mul] at hp_prod
        rcases hp_prod with (hpw1 | hpw2) | hpM
        · exact Or.inl (Or.inl (Nat.dvd_gcd hpk hpw1))
        · exact Or.inl (Or.inr (Nat.dvd_gcd hpk hpw2))
        · exact Or.inr (Nat.dvd_gcd hpk hpM)
    have hK0_d : k0d / (k01 * k02 * gk) = 1 := by
      rw [hk0d_eq]; exact Nat.div_self (Nat.pos_of_ne_zero hk0d_sf.ne_zero)
    set Lud := Nat.lcm a1d a2d
    set L1d := Nat.lcm a1d k01
    set L2d := Nat.lcm a2d k02
    set Qd := qRadOf w1 w2 M0 k0d a1d a2d
    have hQd_def : Qd = Nat.lcm 1 (Nat.lcm Lud (Nat.lcm L1d L2d)) := by
      unfold Qd qRadOf; dsimp only; rw [hK0_d]
    have hQd_dvd_RD : Qd ∣ R_D := by
      rw [hQd_def]
      exact Nat.lcm_dvd (one_dvd _)
        (Nat.lcm_dvd (Nat.lcm_dvd ha1d ha2d)
          (Nat.lcm_dvd (Nat.lcm_dvd ha1d (dvd_trans (Nat.gcd_dvd_left _ _) hk0d))
            (Nat.lcm_dvd ha2d (dvd_trans (Nat.gcd_dvd_left _ _) hk0d))))
    have hgk_dvd_RD : gk ∣ R_D := dvd_trans (Nat.gcd_dvd_left _ _) hk0d
    have hgk_pos : 1 ≤ gk := Nat.pos_of_ne_zero (hRD_sf.squarefree_of_dvd hgk_dvd_RD).ne_zero
    have hM0gk_pos : 1 ≤ M0 * gk := Nat.mul_pos hM0 hgk_pos
    have hM0gk_sub : (M0 * gk).primeFactors ⊆ S_D := by
      intro p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hp_dvd, _⟩
      have hpM0 : p ∣ M0 := by
        rcases hp_pr.dvd_mul.mp hp_dvd with h1 | h2
        · exact h1
        · exact dvd_trans h2 (Nat.gcd_dvd_right k0d M0)
      exact Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_mul_of_dvd_right hpM0 (w1 * w2),
        Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)⟩
    -- Product formulas across S_D for every factor of sieveTerm:
    have hmu_k : (μ k0d : ℝ) = ∏ p ∈ S_D, (if p ∣ k0d then (-1 : ℝ) else 1) :=
      moebius_eq_prod_primes hS_D hk0d
    have hmu_1 : (μ a1d : ℝ) = ∏ p ∈ S_D, (if p ∣ a1d then (-1 : ℝ) else 1) :=
      moebius_eq_prod_primes hS_D ha1d
    have hmu_2 : (μ a2d : ℝ) = ∏ p ∈ S_D, (if p ∣ a2d then (-1 : ℝ) else 1) :=
      moebius_eq_prod_primes hS_D ha2d
    have hmu_e : (μ e : ℝ) = ∏ p ∈ S_D, (if p ∣ e then (-1 : ℝ) else 1) :=
      moebius_eq_prod_primes hS_D he
    have hcast_gk : (gk : ℝ) = ∏ p ∈ S_D, (if p ∣ gk then (p : ℝ) else 1) :=
      cast_eq_prod_primes hS_D hgk_dvd_RD
    have hcast_e : (e : ℝ) = ∏ p ∈ S_D, (if p ∣ e then (p : ℝ) else 1) :=
      cast_eq_prod_primes hS_D he
    have hcast_Qd : (Qd : ℝ) = ∏ p ∈ S_D, (if p ∣ Qd then (p : ℝ) else 1) :=
      cast_eq_prod_primes hS_D hQd_dvd_RD
    have hnu_M0gk : (nuMod d (M0 * gk) : ℝ) =
        ∏ p ∈ S_D, (nuMod d (p ^ ((M0 * gk).factorization p)) : ℝ) :=
      nuMod_eq_prod_primes d hS_D hM0gk_pos hM0gk_sub
    have hcount_prod : (qRadTripleCount d w1 w2 M0 k0d a1d a2d : ℝ) =
        ∏ p ∈ S_D, (if p ∣ Qd then (localPrimeCount d Lud L1d L2d 1 p : ℝ) else 1) := by
      have h1 : qRadTripleCount d w1 w2 M0 k0d a1d a2d =
          ∏ p ∈ Qd.primeFactors, localPrimeCount d Lud L1d L2d 1 p := by
        unfold qRadTripleCount; dsimp only; rw [hK0_d, ← hQd_def]
      have hpf_filter : Qd.primeFactors = S_D.filter (· ∣ Qd) := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_filter]
        have hQd_ne : Qd ≠ 0 := (hRD_sf.squarefree_of_dvd hQd_dvd_RD).ne_zero
        constructor
        · rintro ⟨hp, hpQ, _⟩
          have hpS : p ∈ S_D := by
            rw [← hRD_pf]
            exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpQ hQd_dvd_RD, hRD_sf.ne_zero⟩
          exact ⟨hpS, hpQ⟩
        · rintro ⟨hpS, hpQ⟩
          exact ⟨hS_D p hpS, hpQ, hQd_ne⟩
      rw [h1, hpf_filter, Nat.cast_prod, Finset.prod_filter]
    unfold sieveTerm
    rw [if_pos ⟨hk0d_sf, ha1d_sf, ha2d_sf, he_sf, ha1d_M0, ha2d_M0, he_M0⟩]
    dsimp only
    change (μ k0d : ℝ) * (μ a1d : ℝ) * (μ a2d : ℝ) * (μ e : ℝ) *
        ((nuMod d (M0 * gk) : ℝ) / (gk : ℝ) ^ 2) *
        ((qRadTripleCount d w1 w2 M0 k0d a1d a2d : ℝ) / ((e : ℝ) * (Qd : ℝ) ^ 3)) = _
    rw [hmu_k, hmu_1, hmu_2, hmu_e, hnu_M0gk, hcast_gk, hcast_e, hcast_Qd, hcount_prod]
    simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hpS => ?_
    have hp : p.Prime := hS_D p hpS
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    unfold locDivTerm
    by_cases hpM : p ∣ M0
    · rw [if_pos hpM]
      have hpn_a1 : ¬ (p ∣ a1d) := fun h =>
        hp.ne_one (Nat.dvd_one.mp (ha1d_M0.gcd_eq_one ▸ Nat.dvd_gcd h hpM))
      have hpn_a2 : ¬ (p ∣ a2d) := fun h =>
        hp.ne_one (Nat.dvd_one.mp (ha2d_M0.gcd_eq_one ▸ Nat.dvd_gcd h hpM))
      have hpn_w12 : ¬ (p ∣ w1 * w2) := fun h =>
        hp.ne_one (Nat.dvd_one.mp (hM12.gcd_eq_one ▸ Nat.dvd_gcd hpM h))
      have hpn_k01 : ¬ (p ∣ k01) := fun h =>
        hpn_w12 (dvd_mul_of_dvd_left (dvd_trans h (Nat.gcd_dvd_right _ _)) w2)
      have hpn_k02 : ¬ (p ∣ k02) := fun h =>
        hpn_w12 (dvd_mul_of_dvd_right (dvd_trans h (Nat.gcd_dvd_right _ _)) w1)
      have hpn_Qd : ¬ (p ∣ Qd) := by
        rw [hQd_def]
        simp only [dvd_lcm_iff_prime hp, Nat.dvd_one, hp.ne_one, false_or]
        dsimp [Lud, L1d, L2d]
        simp only [dvd_lcm_iff_prime hp]
        tauto
      have hp_gk_iff : p ∣ gk ↔ p ∣ k0d :=
        ⟨fun h => dvd_trans h (Nat.gcd_dvd_left _ _), fun h => Nat.dvd_gcd h hpM⟩
      rw [if_neg hpn_a1, if_neg hpn_a2, if_neg hpn_Qd, decide_eq_false hpn_a1,
        decide_eq_false hpn_a2]
      by_cases hpk : p ∣ k0d
      · have hpgk : p ∣ gk := hp_gk_iff.mpr hpk
        have hgk_sf_ne : gk ≠ 0 := by omega
        have hfac_gk : gk.factorization p = 1 := by
          have hle1 : gk.factorization p ≤ 1 := by
            have hsf_gk : Squarefree gk := hRD_sf.squarefree_of_dvd hgk_dvd_RD
            by_contra hgt
            have h2 : p ^ 2 ∣ gk :=
              dvd_trans (pow_dvd_pow p (by omega : 2 ≤ gk.factorization p))
                (Nat.ordProj_dvd gk p)
            rw [sq] at h2
            exact hp.not_isUnit (hsf_gk p h2)
          have hge1 : 1 ≤ gk.factorization p := hp.factorization_pos_of_dvd hgk_sf_ne hpgk
          omega
        have hfac_mul : (M0 * gk).factorization p = M0.factorization p + 1 := by
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, hfac_gk]
        by_cases hpe : p ∣ e
        · simp [hpn_Qd, hpk, hpgk, hpe, hfac_mul]; field_simp [hp_pos.ne']
        · simp [hpn_Qd, hpk, hpgk, hpe, hfac_mul]
      · have hpngk : ¬ (p ∣ gk) := fun h => hpk (hp_gk_iff.mp h)
        have hfac_mul : (M0 * gk).factorization p = M0.factorization p := by
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd hpngk, add_zero]
        by_cases hpe : p ∣ e
        · simp [hpn_Qd, hpk, hpngk, hpe, hfac_mul]; field_simp [hp_pos.ne']
        · simp [hpn_Qd, hpk, hpngk, hpe, hfac_mul]
    · rw [if_neg hpM]
      have hpn_e : ¬ (p ∣ e) := fun h => hpM (dvd_trans h he_M0)
      have hpn_gk : ¬ (p ∣ gk) := fun h => hpM (dvd_trans h (Nat.gcd_dvd_right _ _))
      have hpn_M0gk : ¬ (p ∣ M0 * gk) := by rw [hp.dvd_mul]; tauto
      have hfac0 : (M0 * gk).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hpn_M0gk
      have hp_w12 : p ∣ w1 ∨ p ∣ w2 := by
        have hp_prod : p ∣ w1 * w2 * M0 := (Nat.mem_primeFactors.mp hpS).2.1
        rw [hp.dvd_mul, hp.dvd_mul] at hp_prod
        tauto
      have hp_k01_iff : p ∣ k01 ↔ p ∣ k0d ∧ p ∣ w1 := Nat.dvd_gcd_iff
      have hp_k02_iff : p ∣ k02 ↔ p ∣ k0d ∧ p ∣ w2 := Nat.dvd_gcd_iff
      have hp_w2_iff : p ∣ w2 ↔ ¬ (p ∣ w1) :=
        ⟨fun h2 h1 => hp.ne_one (Nat.dvd_one.mp (hw12.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)),
         fun hn1 => hp_w12.resolve_left hn1⟩
      rw [if_neg hpn_e, if_neg hpn_e, if_neg hpn_gk, decide_eq_false hpn_e, hfac0,
        pow_zero, nuMod_one, Nat.cast_one]
      have hp_Lu_iff : p ∣ Lud ↔ p ∣ a1d ∨ p ∣ a2d := dvd_lcm_iff_prime hp
      have hp_L1_iff : p ∣ L1d ↔ p ∣ a1d ∨ (p ∣ k0d ∧ p ∣ w1) := by
        rw [dvd_lcm_iff_prime hp, hp_k01_iff]
      have hp_L2_iff : p ∣ L2d ↔ p ∣ a2d ∨ (p ∣ k0d ∧ ¬ (p ∣ w1)) := by
        rw [dvd_lcm_iff_prime hp, hp_k02_iff, hp_w2_iff]
      have hp_Qd_iff : p ∣ Qd ↔ p ∣ Lud ∨ p ∣ L1d ∨ p ∣ L2d := by
        rw [hQd_def]
        simp only [dvd_lcm_iff_prime hp, Nat.dvd_one, hp.ne_one, false_or]
      unfold localPrimeCount
      rw [if_neg (fun h1 => hp.ne_one (Nat.dvd_one.mp h1))]
      dsimp only
      by_cases hpk : p ∣ k0d <;> by_cases hp1 : p ∣ a1d <;>
        by_cases hp2 : p ∣ a2d <;> by_cases hpw1 : p ∣ w1 <;>
        simp [hp_Qd_iff, hp_Lu_iff, hp_L1_iff, hp_L2_iff, hpk, hp1, hp2, hpw1] <;>
        field_simp [hp_pos.ne']
  · -- Invalid case: some prime in S_D violates Coprime a1d M0, Coprime a2d M0, or e ∣ M0
    unfold sieveTerm
    rw [if_neg (fun h => hvalid ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)]
    symm
    obtain ⟨p0, hp0_S, hp0_zero⟩ : ∃ p0 ∈ S_D,
        locDivTerm d w1 M0 p0 (decide (p0 ∣ k0d)) (decide (p0 ∣ a1d))
          (decide (p0 ∣ a2d)) (decide (p0 ∣ e)) = 0 := by
      by_cases hc1 : Nat.Coprime a1d M0
      · by_cases hc2 : Nat.Coprime a2d M0
        · have hne_dvd : ¬ (e ∣ M0) := fun h => hvalid ⟨hc1, hc2, h⟩
          -- Since Squarefree e and e ∣ R_D, ¬ (e ∣ M0) implies ∃ prime p0 ∣ e with ¬ (p0 ∣ M0)
          have hex_p : ∃ p0 ∈ S_D, p0 ∣ e ∧ ¬ (p0 ∣ M0) := by
            by_contra hall
            push_neg at hall
            refine hne_dvd ?_
            have hprod_dvd : ∀ {A : Finset ℕ}, (∀ q ∈ A, q.Prime ∧ q ∣ M0) → (∏ q ∈ A, q) ∣ M0 := by
              intro A
              induction A using Finset.cons_induction with
              | empty => intro _; exact one_dvd M0
              | cons q S' hq_not ih =>
                intro hA
                have hq_pr : q.Prime := (hA q (Finset.mem_cons_self q S')).1
                have hq_M : q ∣ M0 := (hA q (Finset.mem_cons_self q S')).2
                have hS' : ∀ r ∈ S', r.Prime :=
                  fun r hr => (hA r (Finset.mem_cons_of_mem hr)).1
                have hcop_q : Nat.Coprime q (∏ r ∈ S', r) :=
                  hq_pr.coprime_iff_not_dvd.mpr (not_dvd_prod_primes_of_notMem hS' hq_pr hq_not)
                rw [Finset.prod_cons]
                exact hcop_q.mul_dvd_of_dvd_of_dvd hq_M
                  (ih fun r hr => hA r (Finset.mem_cons_of_mem hr))
            rw [← prod_primeFactors_of_squarefree he_sf]
            refine hprod_dvd fun q hq => ?_
            have hq_pr : q.Prime := (Nat.mem_primeFactors.mp hq).1
            have hq_e : q ∣ e := (Nat.mem_primeFactors.mp hq).2.1
            have hq_S : q ∈ S_D := by
              rw [← hRD_pf]
              exact Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hq_e he, hRD_sf.ne_zero⟩
            exact ⟨hq_pr, hall q hq_S hq_e⟩
          obtain ⟨p0, hp0_S, hp0_e, hp0_nM⟩ := hex_p
          refine ⟨p0, hp0_S, ?_⟩
          unfold locDivTerm
          rw [if_neg hp0_nM, decide_eq_true hp0_e]; simp
        · set p0 := (Nat.gcd a2d M0).minFac
          have hne1 : Nat.gcd a2d M0 ≠ 1 := fun h => hc2 (Nat.coprime_iff_gcd_eq_one.mpr h)
          have hp0 : p0.Prime := Nat.minFac_prime hne1
          have hp0_a2 : p0 ∣ a2d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
          have hp0_M : p0 ∣ M0 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
          have hp0_S : p0 ∈ S_D := by
            rw [← hRD_pf]
            exact Nat.mem_primeFactors.mpr ⟨hp0, dvd_trans hp0_a2 ha2d, hRD_sf.ne_zero⟩
          refine ⟨p0, hp0_S, ?_⟩
          unfold locDivTerm
          rw [if_pos hp0_M, decide_eq_true hp0_a2]; simp
      · set p0 := (Nat.gcd a1d M0).minFac
        have hne1 : Nat.gcd a1d M0 ≠ 1 := fun h => hc1 (Nat.coprime_iff_gcd_eq_one.mpr h)
        have hp0 : p0.Prime := Nat.minFac_prime hne1
        have hp0_a1 : p0 ∣ a1d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
        have hp0_M : p0 ∣ M0 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
        have hp0_S : p0 ∈ S_D := by
          rw [← hRD_pf]
          exact Nat.mem_primeFactors.mpr ⟨hp0, dvd_trans hp0_a1 ha1d, hRD_sf.ne_zero⟩
        refine ⟨p0, hp0_S, ?_⟩
        unfold locDivTerm
        rw [if_pos hp0_M, decide_eq_true hp0_a1]; simp
    exact Finset.prod_eq_zero hp0_S hp0_zero

private lemma sum_divisors_sieveTerm_eq (d : ℤ) {w1 w2 M0 : ℕ}
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hM0 : 1 ≤ M0)
    (hw12 : Nat.Coprime w1 w2) (hM12 : Nat.Coprime M0 (w1 * w2)) :
    let S_D := (w1 * w2 * M0).primeFactors
    let R_D := ∏ p ∈ S_D, p
    (∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors, ∑ e ∈ R_D.divisors,
      sieveTerm d w1 w2 M0 k0d a1d a2d e) =
      (∏ p ∈ S_D, deltaBase d p) * normSieveWeight d w1 w2 M0 := by
  dsimp only
  set S_D := (w1 * w2 * M0).primeFactors
  have hS_D : ∀ p ∈ S_D, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  set R_D := ∏ p ∈ S_D, p
  have hrew :
      (∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors, ∑ e ∈ R_D.divisors,
        sieveTerm d w1 w2 M0 k0d a1d a2d e) =
      ∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors, ∑ e ∈ R_D.divisors,
        ∏ p ∈ S_D,
          locDivTerm d w1 M0 p (decide (p ∣ k0d)) (decide (p ∣ a1d))
            (decide (p ∣ a2d)) (decide (p ∣ e)) :=
    Finset.sum_congr rfl fun k0d hk0d =>
      Finset.sum_congr rfl fun a1d ha1d =>
        Finset.sum_congr rfl fun a2d ha2d =>
          Finset.sum_congr rfl fun e he =>
            sieveTerm_eq_prod_locDivTerm d hw1 hw2 hM0 hw12 hM12
              (Nat.dvd_of_mem_divisors hk0d) (Nat.dvd_of_mem_divisors ha1d)
              (Nat.dvd_of_mem_divisors ha2d) (Nat.dvd_of_mem_divisors he)
  rw [hrew, sum_divisors4_prod_primes hS_D]
  unfold normSieveWeight
  rw [if_pos ⟨hw1, hw2, hM0, hw12, hM12⟩, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hpS => ?_
  have hp : p.Prime := hS_D p hpS
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hdb_pos : 0 < deltaBase d p := lt_of_lt_of_le (by norm_num) (deltaBase_bounds d hp).1
  rw [mul_div_cancel₀ _ hdb_pos.ne']
  unfold locDivTerm
  by_cases hpM : p ∣ M0
  · simp only [hpM, ↓reduceIte, Bool.or_self, Bool.or_true, Bool.true_or, Bool.false_eq_true]
    field_simp [hp_pos.ne']
    ring
  · simp only [hpM, ↓reduceIte, Bool.false_eq_true]
    by_cases hpw1 : p ∣ w1 <;> simp [hpw1] <;> field_simp [hp_pos.ne'] <;> ring

private lemma bool_sieve_inv_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (bk b1 b2 bw1 : Bool) :
    (if b1 || b2 then q else 1) *
      (if b1 || (bk && bw1) then q else 1) *
      (if b2 || (bk && !bw1) then q else 1) ≤
    (if bk then q else 1) * (if b1 then q else 1) * (if b2 then q else 1) := by
  have hq2 : q * q ≤ q := by nlinarith
  have hq3 : q * q * q ≤ q * q := mul_le_of_le_one_right (mul_nonneg hq0 hq0) hq1
  cases bk <;> cases b1 <;> cases b2 <;> cases bw1 <;> simp <;> linarith

private lemma abs_sieveTerm_divisors_le {d : ℤ} (hd : d ≠ 0) {w1 w2 M0 : ℕ}
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hM0 : 1 ≤ M0)
    (hw12 : Nat.Coprime w1 w2) (hM12 : Nat.Coprime M0 (w1 * w2))
    {k0d a1d a2d e : ℕ}
    (hk0d : k0d ∣ ∏ p ∈ (w1 * w2 * M0).primeFactors, p)
    (ha1d : a1d ∣ ∏ p ∈ (w1 * w2 * M0).primeFactors, p)
    (ha2d : a2d ∣ ∏ p ∈ (w1 * w2 * M0).primeFactors, p)
    (he : e ∣ ∏ p ∈ (w1 * w2 * M0).primeFactors, p) :
    |sieveTerm d w1 w2 M0 k0d a1d a2d e| ≤
      if Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0 then
        (((4 * d.natAbs) ^ (4 * d.natAbs) : ℕ) : ℝ) * (nuMod d M0 : ℝ) /
          ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ))
      else 0 := by
  have hd_pos : 1 ≤ 4 * d.natAbs := by have := Int.natAbs_pos.mpr hd; omega
  by_cases hvalid : Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0
  · rw [if_pos hvalid]
    rcases hvalid with ⟨ha1d_M0, ha2d_M0, he_M0⟩
    set S_D := (w1 * w2 * M0).primeFactors
    have hS_D : ∀ p ∈ S_D, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
    rw [sieveTerm_eq_prod_locDivTerm d hw1 hw2 hM0 hw12 hM12 hk0d ha1d ha2d he, Finset.abs_prod]
    have hM0_sub : M0.primeFactors ⊆ S_D := by
      intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1, dvd_mul_of_dvd_right hp.2.1 (w1 * w2),
        Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)⟩
    have hnu_M0 := nuMod_eq_prod_primes d hS_D hM0 hM0_sub
    have hck := cast_eq_prod_primes hS_D hk0d
    have hc1 := cast_eq_prod_primes hS_D ha1d
    have hc2 := cast_eq_prod_primes hS_D ha2d
    have hce := cast_eq_prod_primes hS_D he
    set Sbad := S_D.filter (· ∣ 4 * d.natAbs)
    have hSbad_le : #Sbad ≤ 4 * d.natAbs := by
      have hsub : Sbad ⊆ Finset.Icc 1 (4 * d.natAbs) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hpd⟩
        exact Finset.mem_Icc.mpr ⟨(hS_D p hpS).pos, Nat.le_of_dvd hd_pos hpd⟩
      calc #Sbad ≤ #(Finset.Icc 1 (4 * d.natAbs)) := Finset.card_le_card hsub
        _ = 4 * d.natAbs := by simp
    have hbad_prod : ∏ p ∈ S_D, (if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) ≤
        (((4 * d.natAbs) ^ (4 * d.natAbs) : ℕ) : ℝ) := by
      rw [← Finset.prod_filter, Finset.prod_const]
      exact_mod_cast pow_le_pow_right₀ hd_pos hSbad_le
    have hloc : ∀ p ∈ S_D,
        |locDivTerm d w1 M0 p (decide (p ∣ k0d)) (decide (p ∣ a1d))
          (decide (p ∣ a2d)) (decide (p ∣ e))| ≤
        ((if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) *
          (nuMod d (p ^ (M0.factorization p)) : ℝ)) /
        ((if p ∣ k0d then (p : ℝ) else 1) *
          (if p ∣ a1d then (p : ℝ) else 1) *
          (if p ∣ a2d then (p : ℝ) else 1) *
          (if p ∣ e then (p : ℝ) else 1)) := by
      intro p hpS
      have hp : p.Prime := hS_D p hpS
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hbad_ge1 : (1 : ℝ) ≤ (if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) := by
        split_ifs
        · exact_mod_cast hd_pos
        · exact le_rfl
      unfold locDivTerm
      by_cases hpM : p ∣ M0
      · rw [if_pos hpM]
        have hpn_a1 : ¬ (p ∣ a1d) := fun h =>
          hp.ne_one (Nat.dvd_one.mp (ha1d_M0.gcd_eq_one ▸ Nat.dvd_gcd h hpM))
        have hpn_a2 : ¬ (p ∣ a2d) := fun h =>
          hp.ne_one (Nat.dvd_one.mp (ha2d_M0.gcd_eq_one ▸ Nat.dvd_gcd h hpM))
        rw [if_neg hpn_a1, if_neg hpn_a2, decide_eq_false hpn_a1, decide_eq_false hpn_a2]
        simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, mul_one]
        set c := M0.factorization p
        have hc_pos : 1 ≤ c := hp.factorization_pos_of_dvd (by omega) hpM
        have hnu_step : (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2 ≤
            ((if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) *
              (nuMod d (p ^ c) : ℝ)) / (p : ℝ) := by
          have hp_le_sq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
          have hnu_le : (nuMod d (p ^ (c + 1)) : ℝ) ≤
              (if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) *
                (nuMod d (p ^ c) : ℝ) := by
            by_cases hpd : p ∣ 4 * d.natAbs
            · rw [if_pos hpd]
              rcases Nat.eq_zero_or_pos (nuMod d (p ^ c)) with h0 | hpos
              · have h0_next : nuMod d (p ^ (c + 1)) = 0 := by
                  by_contra hne
                  have h1 := nuMod_pos_of_dvd (Nat.one_le_pow c p hp.pos)
                    (Nat.one_le_pow (c + 1) p hp.pos) (pow_dvd_pow p (Nat.le_succ c))
                    (Nat.pos_of_ne_zero hne)
                  omega
                rw [h0, h0_next]; simp
              · calc (nuMod d (p ^ (c + 1)) : ℝ)
                    ≤ (4 * d.natAbs : ℝ) := by exact_mod_cast nuMod_prime_pow_le hd hp (c + 1)
                  _ = (4 * d.natAbs : ℝ) * 1 := (mul_one _).symm
                  _ ≤ (4 * d.natAbs : ℝ) * (nuMod d (p ^ c) : ℝ) :=
                      mul_le_mul_of_nonneg_left (by exact_mod_cast hpos) (by positivity)
            · rw [if_neg hpd, one_mul]
              have hp2 : p ≠ 2 := fun h2 => hpd (h2 ▸ ⟨2 * d.natAbs, by ring⟩)
              have hnpd : ¬ (p : ℤ) ∣ d := fun hdvd =>
                hpd (dvd_mul_of_dvd_right (Int.natCast_dvd.mp hdvd) 4)
              rw [nuMod_prime_pow_of_not_dvd hp hp2 hnpd (by omega),
                nuMod_prime_pow_of_not_dvd hp hp2 hnpd hc_pos]
          calc (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2
              ≤ (nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp_pos hp_le_sq
            _ ≤ ((if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) *
                  (nuMod d (p ^ c) : ℝ)) / (p : ℝ) :=
                div_le_div_of_nonneg_right hnu_le hp_pos.le
        by_cases hpk : p ∣ k0d <;> by_cases hpe : p ∣ e
        · simp only [hpk, hpe, decide_true, ↓reduceIte, one_mul]
          rw [abs_mul, abs_mul, abs_neg, abs_one, abs_neg, abs_of_pos (inv_pos.mpr hp_pos),
            one_mul, abs_of_nonneg (by positivity)]
          calc (p : ℝ)⁻¹ * ((nuMod d (p ^ (c + 1)) : ℝ) / (p : ℝ) ^ 2)
              ≤ (p : ℝ)⁻¹ * (((if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) *
                  (nuMod d (p ^ c) : ℝ)) / (p : ℝ)) :=
                mul_le_mul_of_nonneg_left hnu_step (inv_nonneg.mpr hp_pos.le)
            _ = ((if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) *
                  (nuMod d (p ^ c) : ℝ)) / ((p : ℝ) * (p : ℝ)) := by ring
        · simp only [hpk, hpe, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte,
            mul_one]
          rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg (by positivity)]
          exact hnu_step
        · simp only [hpk, hpe, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
            one_mul]
          rw [abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hp_pos),
            abs_of_nonneg (Nat.cast_nonneg _), div_eq_mul_inv, mul_comm (p : ℝ)⁻¹]
          exact mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_left (Nat.cast_nonneg _) hbad_ge1) (inv_nonneg.mpr hp_pos.le)
        · simp only [hpk, hpe, decide_false, Bool.false_eq_true, ↓reduceIte, mul_one, div_one,
            one_mul]
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact le_mul_of_one_le_left (Nat.cast_nonneg _) hbad_ge1
      · rw [if_neg hpM]
        have hpn_e : ¬ (p ∣ e) := fun h => hpM (dvd_trans h he_M0)
        have hfac0 : M0.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpM
        rw [if_neg hpn_e, decide_eq_false hpn_e, hfac0, pow_zero, nuMod_one, Nat.cast_one,
          mul_one, mul_one]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hsign_abs : ∀ b : Bool, |(if b then (-1 : ℝ) else 1)| = 1 := by
          intro b; cases b <;> simp
        rw [abs_mul, abs_mul, abs_mul, hsign_abs, hsign_abs, hsign_abs, one_mul, one_mul, one_mul]
        have hq0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
        have hq1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        have hnn_prod : 0 ≤
            (if decide (p ∣ a1d) || decide (p ∣ a2d) then (p : ℝ)⁻¹ else 1) *
            (if decide (p ∣ a1d) || (decide (p ∣ k0d) && decide (p ∣ w1)) then (p : ℝ)⁻¹ else 1) *
            (if decide (p ∣ a2d) || (decide (p ∣ k0d) && !decide (p ∣ w1)) then (p : ℝ)⁻¹ else 1) := by
          refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> { split_ifs <;> linarith }
        rw [abs_of_nonneg hnn_prod]
        have hinv_eq : ∀ x : ℕ, (if decide (p ∣ x) then (p : ℝ)⁻¹ else 1) =
            ((if p ∣ x then (p : ℝ) else 1))⁻¹ := fun x => by
          by_cases hx : p ∣ x <;> simp [hx]
        calc _ ≤ (if decide (p ∣ k0d) then (p : ℝ)⁻¹ else 1) *
                (if decide (p ∣ a1d) then (p : ℝ)⁻¹ else 1) *
                (if decide (p ∣ a2d) then (p : ℝ)⁻¹ else 1) :=
              bool_sieve_inv_le hq0 hq1 _ _ _ _
          _ = 1 / ((if p ∣ k0d then (p : ℝ) else 1) *
                (if p ∣ a1d then (p : ℝ) else 1) *
                (if p ∣ a2d then (p : ℝ) else 1)) := by
              rw [hinv_eq k0d, hinv_eq a1d, hinv_eq a2d, one_div, mul_inv, mul_inv]
          _ ≤ (if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) /
                ((if p ∣ k0d then (p : ℝ) else 1) *
                  (if p ∣ a1d then (p : ℝ) else 1) *
                  (if p ∣ a2d then (p : ℝ) else 1)) :=
              div_le_div_of_nonneg_right hbad_ge1
                (mul_nonneg (mul_nonneg (by split_ifs <;> positivity)
                  (by split_ifs <;> positivity)) (by split_ifs <;> positivity))
    calc ∏ p ∈ S_D, |locDivTerm d w1 M0 p (decide (p ∣ k0d)) (decide (p ∣ a1d))
            (decide (p ∣ a2d)) (decide (p ∣ e))|
        ≤ ∏ p ∈ S_D,
            (((if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1) *
              (nuMod d (p ^ (M0.factorization p)) : ℝ)) /
            ((if p ∣ k0d then (p : ℝ) else 1) *
              (if p ∣ a1d then (p : ℝ) else 1) *
              (if p ∣ a2d then (p : ℝ) else 1) *
              (if p ∣ e then (p : ℝ) else 1))) :=
          finset_prod_le_prod_real S_D _ _ (fun _ _ => abs_nonneg _) hloc
      _ = ((∏ p ∈ S_D, (if p ∣ 4 * d.natAbs then (4 * d.natAbs : ℝ) else 1)) *
            (∏ p ∈ S_D, (nuMod d (p ^ (M0.factorization p)) : ℝ))) /
          ((∏ p ∈ S_D, (if p ∣ k0d then (p : ℝ) else 1)) *
            (∏ p ∈ S_D, (if p ∣ a1d then (p : ℝ) else 1)) *
            (∏ p ∈ S_D, (if p ∣ a2d then (p : ℝ) else 1)) *
            (∏ p ∈ S_D, (if p ∣ e then (p : ℝ) else 1))) := by
          simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
      _ ≤ (((4 * d.natAbs) ^ (4 * d.natAbs) : ℕ) : ℝ) * (nuMod d M0 : ℝ) /
            ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ)) := by
          rw [← hnu_M0, ← hck, ← hc1, ← hc2, ← hce]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbad_prod (Nat.cast_nonneg _))
            (by positivity)
  · rw [if_neg hvalid]
    unfold sieveTerm
    rw [if_neg (fun h => hvalid ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩), abs_zero]

/-! ### Coprime `Q_c`-Fiber Product Identities and Rankin Tail Series -/

private lemma sum_divisors3_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (F : ℕ → Bool → Bool → Bool → ℝ) :
    let R := ∏ p ∈ S, p
    ∑ x1 ∈ R.divisors, ∑ x2 ∈ R.divisors, ∑ x3 ∈ R.divisors,
      ∏ p ∈ S, F p (decide (p ∣ x1)) (decide (p ∣ x2)) (decide (p ∣ x3)) =
    ∏ p ∈ S,
      ((F p false false false + F p false false true) +
       (F p false true false + F p false true true) +
       ((F p true false false + F p true false true) +
        (F p true true false + F p true true true))) := by
  dsimp only
  have h3 := fun x1 x2 => sum_divisors_prod_primes hS
    (fun p b3 => F p (decide (p ∣ x1)) (decide (p ∣ x2)) b3)
  simp_rw [h3]
  have h2 := fun x1 => sum_divisors_prod_primes hS
    (fun p b2 => F p (decide (p ∣ x1)) b2 false + F p (decide (p ∣ x1)) b2 true)
  simp_rw [h2]
  exact sum_divisors_prod_primes hS (fun p b1 =>
    (F p b1 false false + F p b1 false true) +
    (F p b1 true false + F p b1 true true))

private def locCopTerm (d : ℤ) (p : ℕ) (bk b1 b2 : Bool) : ℝ :=
  if !(bk || b1 || b2) then 0
  else
    (if bk then (-1 : ℝ) else 1) * (if b1 then (-1 : ℝ) else 1) *
      (if b2 then (-1 : ℝ) else 1) *
      ((if bk then
          if b1 || b2 then (1 : ℝ) else 1 + ((p : ℝ) - 1) * (nuMod d p : ℝ)
        else
          (if b1 || b2 then (1 : ℝ) else (p : ℝ)) *
          (if b1 then (1 : ℝ) else (p : ℝ)) *
          (if b2 then (1 : ℝ) else (p : ℝ))) / (p : ℝ) ^ 3)

private def copQcFiber (Qc : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Qc.divisors ×ˢ (Qc.divisors ×ˢ Qc.divisors)).filter fun t =>
    Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2) = Qc

private def copQcSum (d : ℤ) (Qc : ℕ) : ℝ :=
  ∑ t ∈ copQcFiber Qc, copSieveTerm d t.1 t.2.1 t.2.2

private def copQcAbsSum (d : ℤ) (Qc : ℕ) : ℝ :=
  ∑ t ∈ copQcFiber Qc, |copSieveTerm d t.1 t.2.1 t.2.2|

private lemma copSieveTerm_eq_prod_locCopTerm (d : ℤ) {Qc : ℕ} (hQc : Squarefree Qc)
    {kc a1c a2c : ℕ} (hkc : kc ∣ Qc) (ha1c : a1c ∣ Qc) (ha2c : a2c ∣ Qc) :
    (if Nat.lcm kc (Nat.lcm a1c a2c) = Qc then copSieveTerm d kc a1c a2c else 0) =
      ∏ p ∈ Qc.primeFactors,
        locCopTerm d p (decide (p ∣ kc)) (decide (p ∣ a1c)) (decide (p ∣ a2c)) := by
  set S_Q := Qc.primeFactors
  have hS_Q : ∀ p ∈ S_Q, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hR_eq : ∏ p ∈ S_Q, p = Qc := prod_primeFactors_of_squarefree hQc
  have hkc_sf : Squarefree kc := hQc.squarefree_of_dvd hkc
  have ha1c_sf : Squarefree a1c := hQc.squarefree_of_dvd ha1c
  have ha2c_sf : Squarefree a2c := hQc.squarefree_of_dvd ha2c
  by_cases hlcm : Nat.lcm kc (Nat.lcm a1c a2c) = Qc
  · rw [if_pos hlcm]
    unfold copSieveTerm
    rw [if_pos ⟨hkc_sf, ha1c_sf, ha2c_sf⟩]
    dsimp only
    rw [hlcm, show Qc.primeFactors = S_Q from rfl]
    have hmu_k := moebius_eq_prod_primes hS_Q (hR_eq.symm ▸ hkc)
    have hmu_1 := moebius_eq_prod_primes hS_Q (hR_eq.symm ▸ ha1c)
    have hmu_2 := moebius_eq_prod_primes hS_Q (hR_eq.symm ▸ ha2c)
    have hcast_Q : (Qc : ℝ) = ∏ p ∈ S_Q, (p : ℝ) := by
      rw [← hR_eq, Nat.cast_prod]
    rw [hmu_k, hmu_1, hmu_2, hcast_Q]
    simp only [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hpS => ?_
    have hp : p.Prime := hS_Q p hpS
    have hpQc : p ∣ Qc := Nat.dvd_of_mem_primeFactors hpS
    have hp_or : p ∣ kc ∨ p ∣ a1c ∨ p ∣ a2c := by
      rw [← hlcm] at hpQc
      simpa only [dvd_lcm_iff_prime hp] using hpQc
    have hp_Lu : p ∣ Nat.lcm a1c a2c ↔ p ∣ a1c ∨ p ∣ a2c := dvd_lcm_iff_prime hp
    unfold locCopTerm localPrimeCount
    by_cases hk : p ∣ kc <;> by_cases h1 : p ∣ a1c <;> by_cases h2 : p ∣ a2c
    · simp [hp_Lu, hk, h1, h2]
    · simp [hp_Lu, hk, h1, h2]
    · simp [hp_Lu, hk, h1, h2]
    · simp [hp_Lu, hk, h1, h2]
      have hp1 : (1 : ℕ) ≤ p := hp.pos
      rw [Nat.cast_sub hp1]; push_cast; rfl
    · simp [hp_Lu, hk, h1, h2]
    · simp [hp_Lu, hk, h1, h2]
    · simp [hp_Lu, hk, h1, h2]
    · exfalso; tauto
  · rw [if_neg hlcm]
    symm
    have hlcm_dvd : Nat.lcm kc (Nat.lcm a1c a2c) ∣ Qc :=
      Nat.lcm_dvd hkc (Nat.lcm_dvd ha1c ha2c)
    have hlcm_sf : Squarefree (Nat.lcm kc (Nat.lcm a1c a2c)) :=
      hQc.squarefree_of_dvd hlcm_dvd
    have hex_p : ∃ p0 ∈ S_Q, ¬ (p0 ∣ kc ∨ p0 ∣ a1c ∨ p0 ∣ a2c) := by
      by_contra hall
      push_neg at hall
      refine hlcm (eq_of_squarefree_same_prime_dvd hlcm_sf hQc fun p hp => ?_)
      constructor
      · intro h; exact dvd_trans h hlcm_dvd
      · intro hpQ
        have hpS : p ∈ S_Q := Nat.mem_primeFactors.mpr ⟨hp, hpQ, hQc.ne_zero⟩
        rw [dvd_lcm_iff_prime hp, dvd_lcm_iff_prime hp]
        exact hall p hpS
    obtain ⟨p0, hp0_S, hp0_nor⟩ := hex_p
    have hnk : ¬ (p0 ∣ kc) := fun h => hp0_nor (Or.inl h)
    have hn1 : ¬ (p0 ∣ a1c) := fun h => hp0_nor (Or.inr (Or.inl h))
    have hn2 : ¬ (p0 ∣ a2c) := fun h => hp0_nor (Or.inr (Or.inr h))
    refine Finset.prod_eq_zero hp0_S ?_
    unfold locCopTerm
    simp [hnk, hn1, hn2]

private lemma copQcSum_eq_prod (d : ℤ) {Qc : ℕ} (hQc : Squarefree Qc) :
    copQcSum d Qc = ∏ p ∈ Qc.primeFactors, (deltaBase d p - 1) := by
  set S_Q := Qc.primeFactors
  have hS_Q : ∀ p ∈ S_Q, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hR_eq : ∏ p ∈ S_Q, p = Qc := prod_primeFactors_of_squarefree hQc
  unfold copQcSum copQcFiber
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_product]
  have hrew :
      (∑ kc ∈ Qc.divisors, ∑ a1c ∈ Qc.divisors, ∑ a2c ∈ Qc.divisors,
        if Nat.lcm kc (Nat.lcm a1c a2c) = Qc then copSieveTerm d kc a1c a2c else 0) =
      ∑ kc ∈ (∏ p ∈ S_Q, p).divisors, ∑ a1c ∈ (∏ p ∈ S_Q, p).divisors,
        ∑ a2c ∈ (∏ p ∈ S_Q, p).divisors,
          ∏ p ∈ S_Q, locCopTerm d p (decide (p ∣ kc)) (decide (p ∣ a1c)) (decide (p ∣ a2c)) := by
    rw [hR_eq]
    exact Finset.sum_congr rfl fun kc hkc =>
      Finset.sum_congr rfl fun a1c ha1c =>
        Finset.sum_congr rfl fun a2c ha2c =>
          copSieveTerm_eq_prod_locCopTerm d hQc (Nat.dvd_of_mem_divisors hkc)
            (Nat.dvd_of_mem_divisors ha1c) (Nat.dvd_of_mem_divisors ha2c)
  rw [hrew, sum_divisors3_prod_primes hS_Q]
  refine Finset.prod_congr rfl fun p hpS => ?_
  have hp : p.Prime := hS_Q p hpS
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  unfold locCopTerm deltaBase
  simp only [Bool.or_self, Bool.or_true, Bool.true_or, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  field_simp [hp_pos.ne']
  ring

private lemma copQcAbsSum_le (d : ℤ) {Qc : ℕ} (hQc : Squarefree Qc) :
    copQcAbsSum d Qc ≤ (6 : ℝ) ^ 36 * (Qc : ℝ) ^ (-(3 / 2 : ℝ)) := by
  set S_Q := Qc.primeFactors
  have hS_Q : ∀ p ∈ S_Q, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  have hR_eq : ∏ p ∈ S_Q, p = Qc := prod_primeFactors_of_squarefree hQc
  unfold copQcAbsSum copQcFiber
  rw [Finset.sum_filter]
  simp_rw [Finset.sum_product]
  have hrew :
      (∑ kc ∈ Qc.divisors, ∑ a1c ∈ Qc.divisors, ∑ a2c ∈ Qc.divisors,
        if Nat.lcm kc (Nat.lcm a1c a2c) = Qc then |copSieveTerm d kc a1c a2c| else 0) =
      ∑ kc ∈ (∏ p ∈ S_Q, p).divisors, ∑ a1c ∈ (∏ p ∈ S_Q, p).divisors,
        ∑ a2c ∈ (∏ p ∈ S_Q, p).divisors,
          ∏ p ∈ S_Q, |locCopTerm d p (decide (p ∣ kc)) (decide (p ∣ a1c)) (decide (p ∣ a2c))| := by
    rw [hR_eq]
    refine Finset.sum_congr rfl fun kc hkc =>
      Finset.sum_congr rfl fun a1c ha1c =>
        Finset.sum_congr rfl fun a2c ha2c => ?_
    have h1 := congr_arg abs (copSieveTerm_eq_prod_locCopTerm d hQc
      (Nat.dvd_of_mem_divisors hkc) (Nat.dvd_of_mem_divisors ha1c)
      (Nat.dvd_of_mem_divisors ha2c))
    rw [Finset.abs_prod] at h1
    by_cases hl : Nat.lcm kc (Nat.lcm a1c a2c) = Qc
    · simpa [hl] using h1
    · simpa [hl] using h1
  rw [hrew, sum_divisors3_prod_primes hS_Q
    (fun p bk b1 b2 => |locCopTerm d p bk b1 b2|)]
  have hloc6 : ∀ p ∈ S_Q,
      ((|locCopTerm d p false false false| + |locCopTerm d p false false true|) +
       (|locCopTerm d p false true false| + |locCopTerm d p false true true|) +
       ((|locCopTerm d p true false false| + |locCopTerm d p true false true|) +
        (|locCopTerm d p true true false| + |locCopTerm d p true true true|))) ≤
      (if p < 36 then (6 : ℝ) else 1) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro p hpS
    have hp : p.Prime := hS_Q p hpS
    have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hnu_le : (nuMod d p : ℝ) ≤ 2 := by exact_mod_cast nuMod_prime_le_two d hp
    have hnu_nn : (0 : ℝ) ≤ (nuMod d p : ℝ) := Nat.cast_nonneg _
    have hsum_le_6 :
        ((|locCopTerm d p false false false| + |locCopTerm d p false false true|) +
         (|locCopTerm d p false true false| + |locCopTerm d p false true true|) +
         ((|locCopTerm d p true false false| + |locCopTerm d p true false true|) +
          (|locCopTerm d p true true false| + |locCopTerm d p true true true|))) ≤
        6 / (p : ℝ) ^ 2 := by
      unfold locCopTerm
      simp only [Bool.or_self, Bool.or_true, Bool.true_or, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, abs_zero, zero_add, one_mul, mul_one, neg_mul,
        mul_neg, abs_neg]
      have hnn1 : 0 ≤ (1 + ((p : ℝ) - 1) * (nuMod d p : ℝ)) / (p : ℝ) ^ 3 :=
        div_nonneg (by nlinarith) (by positivity)
      have hp3_nn : 0 ≤ (p : ℝ) ^ 3 := pow_nonneg hp_pos.le 3
      repeat rw [abs_of_nonneg (div_nonneg hp_pos.le hp3_nn)]
      repeat rw [abs_of_nonneg (div_nonneg zero_le_one hp3_nn)]
      rw [abs_of_nonneg hnn1]
      have hcomb :
          (p : ℝ) / (p : ℝ) ^ 3 +
            ((p : ℝ) / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 3) +
            (((1 + ((p : ℝ) - 1) * (nuMod d p : ℝ)) / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 3) +
              (1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 3)) =
          (2 * (p : ℝ) + 5 + ((p : ℝ) - 1) * (nuMod d p : ℝ)) / (p : ℝ) ^ 3 := by ring
      rw [hcomb, div_le_div_iff₀ (pow_pos hp_pos 3) (sq_pos_of_pos hp_pos)]
      have hlin : 2 * (p : ℝ) + 5 + ((p : ℝ) - 1) * (nuMod d p : ℝ) ≤ 6 * (p : ℝ) := by
        nlinarith
      calc (2 * (p : ℝ) + 5 + ((p : ℝ) - 1) * (nuMod d p : ℝ)) * (p : ℝ) ^ 2
          ≤ (6 * (p : ℝ)) * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hlin (sq_nonneg _)
        _ = 6 * (p : ℝ) ^ 3 := by ring
    have h6_rpow : 6 / (p : ℝ) ^ 2 ≤
        (if p < 36 then (6 : ℝ) else 1) * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
      have hp2_rpow : ((p : ℝ) ^ 2)⁻¹ = (p : ℝ) ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_natCast (p : ℝ) 2, ← Real.rpow_neg hp_pos.le]; norm_num
      rw [div_eq_mul_inv, hp2_rpow]
      by_cases hlt : p < 36
      · rw [if_pos hlt]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)
      · rw [if_neg hlt, one_mul]
        have hp36 : (36 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hlt)
        have h6_le_sqrt : (6 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
          have h36 : (6 : ℝ) = (36 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (36 : ℝ) = (6 : ℝ) ^ (2 : ℕ) by norm_num,
              ← Real.rpow_natCast (6 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [h36]
          exact Real.rpow_le_rpow (by norm_num) hp36 (by norm_num)
        calc 6 * (p : ℝ) ^ (-(2 : ℝ))
            ≤ (p : ℝ) ^ (1 / 2 : ℝ) * (p : ℝ) ^ (-(2 : ℝ)) :=
              mul_le_mul_of_nonneg_right h6_le_sqrt (Real.rpow_nonneg hp_pos.le _)
          _ = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [← Real.rpow_add hp_pos]; norm_num
    exact le_trans hsum_le_6 h6_rpow
  have hsmall_prod : ∏ p ∈ S_Q, (if p < 36 then (6 : ℝ) else 1) ≤ (6 : ℝ) ^ 36 := by
    rw [← Finset.prod_filter, Finset.prod_const]
    have hcard : #(S_Q.filter (· < 36)) ≤ 36 := by
      have hsub : S_Q.filter (· < 36) ⊆ Finset.Icc 1 36 := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hlt⟩
        exact Finset.mem_Icc.mpr ⟨(hS_Q p hpS).pos, by omega⟩
      calc #(S_Q.filter (· < 36)) ≤ #(Finset.Icc 1 36) := Finset.card_le_card hsub
        _ = 36 := by simp
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 6) hcard
  have hQ_rpow : ∏ p ∈ S_Q, (p : ℝ) ^ (-(3 / 2 : ℝ)) = (Qc : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.finset_prod_rpow S_Q (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg _),
      ← Nat.cast_prod, hR_eq]
  calc ∏ p ∈ S_Q, _
      ≤ ∏ p ∈ S_Q, ((if p < 36 then (6 : ℝ) else 1) * (p : ℝ) ^ (-(3 / 2 : ℝ))) :=
        finset_prod_le_prod_real S_Q _ _
          (fun _ _ => by positivity) hloc6
    _ = (∏ p ∈ S_Q, (if p < 36 then (6 : ℝ) else 1)) *
          (∏ p ∈ S_Q, (p : ℝ) ^ (-(3 / 2 : ℝ))) := Finset.prod_mul_distrib
    _ ≤ (6 : ℝ) ^ 36 * (Qc : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [hQ_rpow]
        exact mul_le_mul_of_nonneg_right hsmall_prod
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma summable_copQcAbsSum (d : ℤ) :
    Summable (fun Qc : ℕ => if Squarefree Qc then copQcAbsSum d Qc else 0) := by
  have hdom : Summable (fun Qc : ℕ => (6 : ℝ) ^ 36 * ((Qc : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left ((6 : ℝ) ^ 36)
  refine hdom.of_nonneg_of_le (fun Qc => by
    split_ifs
    · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · exact le_rfl) fun Qc => ?_
  split_ifs with hsf
  · rw [← Real.rpow_neg (Nat.cast_nonneg Qc)]
    exact copQcAbsSum_le d hsf
  · positivity

private lemma summable_copQcAbsSum_rpow_eighth (d : ℤ) :
    Summable (fun Qc : ℕ =>
      if Squarefree Qc then copQcAbsSum d Qc * (Qc : ℝ) ^ (1 / 8 : ℝ) else 0) := by
  have hdom : Summable (fun Qc : ℕ => (6 : ℝ) ^ 36 * ((Qc : ℝ) ^ (11 / 8 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 11 / 8)).mul_left ((6 : ℝ) ^ 36)
  refine hdom.of_nonneg_of_le (fun Qc => by
    split_ifs
    · exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl) fun Qc => ?_
  split_ifs with hsf
  · have hQ_pos : (0 : ℝ) < (Qc : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hsf.ne_zero)
    calc copQcAbsSum d Qc * (Qc : ℝ) ^ (1 / 8 : ℝ)
        ≤ ((6 : ℝ) ^ 36 * (Qc : ℝ) ^ (-(3 / 2 : ℝ))) * (Qc : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul_of_nonneg_right (copQcAbsSum_le d hsf) (Real.rpow_nonneg hQ_pos.le _)
      _ = (6 : ℝ) ^ 36 * ((Qc : ℝ) ^ (-(3 / 2 : ℝ)) * (Qc : ℝ) ^ (1 / 8 : ℝ)) := mul_assoc _ _ _
      _ = (6 : ℝ) ^ 36 * ((Qc : ℝ) ^ (11 / 8 : ℝ))⁻¹ := by
          rw [← Real.rpow_add hQ_pos, ← Real.rpow_neg hQ_pos.le]; norm_num
  · positivity

private lemma tsum_copQcSum_eq (d : ℤ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    let R := ∏ p ∈ S, p
    (∑' Qc : ℕ, if Squarefree Qc ∧ Nat.Coprime Qc R then copQcSum d Qc else 0) =
      baseSieveConst d / (∏ p ∈ S, deltaBase d p) := by
  dsimp only
  set R := ∏ p ∈ S, p
  let f : ℕ → ℝ := fun Qc => if Squarefree Qc ∧ Nat.Coprime Qc R then copQcSum d Qc else 0
  let fabs : ℕ → ℝ := fun Qc => if Squarefree Qc then copQcAbsSum d Qc else 0
  have hfabs_sum : Summable fabs := summable_copQcAbsSum d
  have hf_le : ∀ Qc : ℕ, |f Qc| ≤ fabs Qc := fun Qc => by
    dsimp [f, fabs]
    by_cases h1 : Squarefree Qc
    · by_cases h2 : Nat.Coprime Qc R
      · rw [if_pos ⟨h1, h2⟩, if_pos h1]
        exact Finset.abs_sum_le_sum_abs
          (fun t => copSieveTerm d t.1 t.2.1 t.2.2) (copQcFiber Qc)
      · rw [if_neg (fun h => h2 h.2), if_pos h1, abs_zero]
        exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · rw [if_neg (fun h => h1 h.1), if_neg h1, abs_zero]
  have hf_norm_sum : Summable (fun Qc => |f Qc|) :=
    hfabs_sum.of_nonneg_of_le (fun _ => abs_nonneg _) hf_le
  have hf_sum : Summable f := Summable.of_norm hf_norm_sum
  let P : ℕ → Finset ℕ := fun N => ((Finset.range (N + 1)).filter Nat.Prime).filter (· ∉ S)
  let RN : ℕ → ℕ := fun N => ∏ p ∈ P N, p
  have hP_prime : ∀ N p, p ∈ P N → p.Prime := fun N p hp =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  -- 1. Evaluate finite sum over (RN N).divisors
  have hdiv_eval : ∀ N : ℕ,
      ∑ Qc ∈ (RN N).divisors, f Qc =
        Real.exp (∑ p ∈ Finset.range (N + 1),
          if p.Prime ∧ p ∉ S then Real.log (deltaBase d p) else 0) := by
    intro N
    obtain ⟨hRN_sf, hRN_pf⟩ := squarefree_and_primeFactors_prod_primes (hP_prime N)
    have hcongr : ∑ Qc ∈ (RN N).divisors, f Qc =
        ∑ Qc ∈ (∏ p ∈ P N, p).divisors,
          ∏ p ∈ P N, (if decide (p ∣ Qc) then deltaBase d p - 1 else 1) := by
      refine Finset.sum_congr rfl fun Qc hQc_div => ?_
      have hQdvd : Qc ∣ RN N := Nat.dvd_of_mem_divisors hQc_div
      have hQ_sf : Squarefree Qc := hRN_sf.squarefree_of_dvd hQdvd
      have hQ_cop : Nat.Coprime Qc R := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        set q := (Nat.gcd Qc R).minFac
        have hq : q.Prime := Nat.minFac_prime hne
        have hqQ : q ∣ Qc := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
        have hqR : q ∣ R := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
        have hq_in_P : q ∈ P N := by
          rw [← hRN_pf]
          exact Nat.mem_primeFactors.mpr ⟨hq, dvd_trans hqQ hQdvd, hRN_sf.ne_zero⟩
        have hq_in_S : q ∈ S := by
          rw [← (squarefree_and_primeFactors_prod_primes hS).2]
          exact Nat.mem_primeFactors.mpr ⟨hq, hqR,
            (squarefree_and_primeFactors_prod_primes hS).1.ne_zero⟩
        exact (Finset.mem_filter.mp hq_in_P).2 hq_in_S
      dsimp [f]
      rw [if_pos ⟨hQ_sf, hQ_cop⟩, copQcSum_eq_prod d hQ_sf]
      have hpf_eq : Qc.primeFactors = (P N).filter (· ∣ Qc) := by
        ext q
        simp only [Nat.mem_primeFactors, Finset.mem_filter]
        constructor
        · rintro ⟨hq, hqQ, _⟩
          have hqP : q ∈ P N := by
            rw [← hRN_pf]
            exact Nat.mem_primeFactors.mpr ⟨hq, dvd_trans hqQ hQdvd, hRN_sf.ne_zero⟩
          exact ⟨hqP, hqQ⟩
        · rintro ⟨hqP, hqQ⟩
          exact ⟨hP_prime N q hqP, hqQ, hQ_sf.ne_zero⟩
      rw [hpf_eq, Finset.prod_filter]
      exact Finset.prod_congr rfl fun q _ => by by_cases hq : q ∣ Qc <;> simp [hq]
    rw [hcongr, sum_divisors_prod_primes (hP_prime N)
      (fun p b => if b then deltaBase d p - 1 else 1)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : ∏ p ∈ P N, (1 + (deltaBase d p - 1)) =
        ∏ p ∈ P N, Real.exp (Real.log (deltaBase d p)) := by
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpos : 0 < deltaBase d p :=
        lt_of_lt_of_le (by norm_num) (deltaBase_bounds d (hP_prime N p hp)).1
      rw [Real.exp_log hpos]; ring
    rw [h1, ← Real.exp_sum]
    congr 1
    dsimp [P]
    rw [Finset.filter_filter, Finset.sum_filter]
  -- 2. Right-hand side tends to baseSieveConst d / ∏ p ∈ S, deltaBase d p
  obtain ⟨hval_eq, _, _⟩ := baseSieveConst_div_prod_eq d hS
  let glog : ℕ → ℝ := fun p => if p.Prime ∧ p ∉ S then Real.log (deltaBase d p) else 0
  have hglog_sum : Summable glog := by
    refine Summable.of_norm <| (summable_log_deltaBase d).norm.of_nonneg_of_le
      (fun _ => norm_nonneg _) fun p => ?_
    dsimp [glog]
    by_cases hp : p.Prime <;> by_cases hm : p ∈ S <;> simp [hp, hm]
  have htend_rhs : Filter.Tendsto (fun N => ∑ Qc ∈ (RN N).divisors, f Qc)
      Filter.atTop (nhds (baseSieveConst d / (∏ p ∈ S, deltaBase d p))) := by
    simp_rw [hdiv_eval]
    rw [hval_eq]
    have hrange_tend : Filter.Tendsto (fun N => ∑ p ∈ Finset.range (N + 1), glog p)
        Filter.atTop (nhds (∑' p : ℕ, glog p)) :=
      (hglog_sum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    exact (Real.continuous_exp.tendsto _).comp hrange_tend
  -- 3. Left-hand side tends to ∑' Qc, f Qc because every nonzero f Qc with Qc ≤ N divides RN N
  have hmem_div : ∀ (N Qc : ℕ), Qc ∈ Finset.range (N + 1) → f Qc ≠ 0 →
      Qc ∈ (RN N).divisors := by
    intro N Qc hrange hne
    dsimp [f] at hne
    have hcond : Squarefree Qc ∧ Nat.Coprime Qc R := by
      by_contra hnot; exact hne (if_neg hnot)
    rcases hcond with ⟨hQ_sf, hQ_cop⟩
    rw [Nat.mem_divisors]
    refine ⟨?_, (squarefree_and_primeFactors_prod_primes (hP_prime N)).1.ne_zero⟩
    rw [← prod_primeFactors_of_squarefree hQ_sf]
    refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpQ, _⟩
    have hp_le_N : p ≤ N :=
      le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hQ_sf.ne_zero) hpQ)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hrange))
    have hp_not_S : p ∉ S := fun hpS =>
      hp_pr.ne_one (Nat.dvd_one.mp
        (hQ_cop.gcd_eq_one ▸ Nat.dvd_gcd hpQ (Finset.dvd_prod_of_mem _ hpS)))
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le_N), hp_pr⟩, hp_not_S⟩
  have hdiff_bound : ∀ N : ℕ,
      |(∑ Qc ∈ (RN N).divisors, f Qc) - (∑ Qc ∈ Finset.range (N + 1), f Qc)| ≤
      (∑' Qc : ℕ, |f Qc|) - (∑ Qc ∈ Finset.range (N + 1), |f Qc|) := by
    intro N
    set A := (RN N).divisors ∪ Finset.range (N + 1)
    have hsumA_div : ∑ Qc ∈ A, f Qc = ∑ Qc ∈ (RN N).divisors, f Qc := by
      symm
      refine Finset.sum_subset Finset.subset_union_left fun Qc hQA hnot => ?_
      rcases Finset.mem_union.mp hQA with h | h
      · exact (hnot h).elim
      · by_contra hne; exact hnot (hmem_div N Qc h hne)
    rw [← hsumA_div, ← Finset.sum_sdiff Finset.subset_union_right]
    have hring_sub : (∑ x ∈ A \ Finset.range (N + 1), f x +
        ∑ x ∈ Finset.range (N + 1), f x) - ∑ x ∈ Finset.range (N + 1), f x =
        ∑ x ∈ A \ Finset.range (N + 1), f x := by ring
    rw [hring_sub]
    calc |∑ x ∈ A \ Finset.range (N + 1), f x|
        ≤ ∑ x ∈ A \ Finset.range (N + 1), |f x| := Finset.abs_sum_le_sum_abs _ _
      _ = (∑ x ∈ A, |f x|) - (∑ x ∈ Finset.range (N + 1), |f x|) :=
          eq_sub_of_add_eq (Finset.sum_sdiff Finset.subset_union_right)
      _ ≤ (∑' x : ℕ, |f x|) - (∑ x ∈ Finset.range (N + 1), |f x|) :=
          sub_le_sub_right
            (hf_norm_sum.sum_le_tsum A (fun _ _ => abs_nonneg _)) _
  have htend_lhs : Filter.Tendsto (fun N => ∑ Qc ∈ (RN N).divisors, f Qc)
      Filter.atTop (nhds (∑' Qc : ℕ, f Qc)) := by
    have ht1 : Filter.Tendsto (fun N => ∑ Qc ∈ Finset.range (N + 1), f Qc)
        Filter.atTop (nhds (∑' Qc : ℕ, f Qc)) :=
      (hf_sum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have ht1_norm : Filter.Tendsto (fun N => ∑ Qc ∈ Finset.range (N + 1), |f Qc|)
        Filter.atTop (nhds (∑' Qc : ℕ, |f Qc|)) :=
      (hf_norm_sum.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have ht2 : Filter.Tendsto
        (fun N => (∑' Qc : ℕ, |f Qc|) - (∑ Qc ∈ Finset.range (N + 1), |f Qc|))
        Filter.atTop (nhds 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∑' Qc : ℕ, |f Qc|)).sub ht1_norm
    have ht_diff : Filter.Tendsto
        (fun N => (∑ Qc ∈ (RN N).divisors, f Qc) - (∑ Qc ∈ Finset.range (N + 1), f Qc))
        Filter.atTop (nhds 0) :=
      squeeze_zero_norm' (Filter.Eventually.of_forall fun N => by
        rw [Real.norm_eq_abs]; exact hdiff_bound N) ht2
    have ht_add := ht1.add ht_diff
    rw [add_zero] at ht_add
    exact ht_add.congr fun N => add_sub_cancel _ _
  exact tendsto_nhds_unique htend_lhs htend_rhs

/-! ### Sieve Tail Completion Across `outerPolytopeFinset`, Cone Replacement, and Sign Pairing -/

private def copBox (R M : ℕ) : Finset ℕ :=
  (Finset.Icc 1 M).filter fun x => Squarefree x ∧ Nat.Coprime x R

private lemma sum_Icc_squarefree_split_radical {R : ℕ} (hR : Squarefree R) (T : ℕ)
    (g : ℕ → ℝ) (hg : ∀ n : ℕ, ¬ Squarefree n → g n = 0) :
    ∑ n ∈ Finset.Icc 1 T, g n =
      ∑ nd ∈ R.divisors, ∑ nc ∈ copBox R (T / nd), g (nd * nc) := by
  have hfilter : ∑ n ∈ Finset.Icc 1 T, g n =
      ∑ n ∈ (Finset.Icc 1 T).filter Squarefree, g n := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ => by
      by_cases hsf : Squarefree n
      · rw [if_pos hsf]
      · rw [if_neg hsf, hg n hsf]
  rw [hfilter,
    ← Finset.sum_sigma R.divisors (fun nd => copBox R (T / nd)) (fun p => g (p.1 * p.2))]
  symm
  refine Finset.sum_bij (fun p _ => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨nd, nc⟩ hp
    rw [Finset.mem_sigma] at hp
    rcases hp with ⟨hnd_div, hnc_box⟩
    have hnd_dvd : nd ∣ R := Nat.dvd_of_mem_divisors hnd_div
    have hnd_sf : Squarefree nd := hR.squarefree_of_dvd hnd_dvd
    have hnd_pos : 1 ≤ nd := Nat.pos_of_ne_zero hnd_sf.ne_zero
    unfold copBox at hnc_box
    rcases Finset.mem_filter.mp hnc_box with ⟨hnc_Icc, hnc_sf, hnc_cop⟩
    rcases Finset.mem_Icc.mp hnc_Icc with ⟨hnc_lo, hnc_hi⟩
    have hcop : Nat.Coprime nd nc := (hnc_cop.coprime_dvd_right hnd_dvd).symm
    have hmul_sf : Squarefree (nd * nc) := hcop.lcm_eq_mul ▸ squarefree_lcm hnd_sf hnc_sf
    have hmul_hi : nd * nc ≤ T :=
      le_trans (Nat.mul_le_mul_left nd hnc_hi) (Nat.mul_div_le T nd)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hnd_pos hnc_lo, hmul_hi⟩, hmul_sf⟩
  · rintro ⟨nd1, nc1⟩ h1 ⟨nd2, nc2⟩ h2 heq
    dsimp only at heq
    rw [Finset.mem_sigma] at h1 h2
    have hd1 : nd1 ∣ R := Nat.dvd_of_mem_divisors h1.1
    have hd2 : nd2 ∣ R := Nat.dvd_of_mem_divisors h2.1
    have hc1 : Nat.Coprime nc1 R := (Finset.mem_filter.mp h1.2).2.2
    have hc2 : Nat.Coprime nc2 R := (Finset.mem_filter.mp h2.2).2.2
    have hnd_eq : nd1 = nd2 := by
      have hg1 : Nat.gcd (nd1 * nc1) R = nd1 := by
        rw [gcd_mul_right_of_coprime hc1, Nat.gcd_eq_left hd1]
      have hg2 : Nat.gcd (nd2 * nc2) R = nd2 := by
        rw [gcd_mul_right_of_coprime hc2, Nat.gcd_eq_left hd2]
      rw [← hg1, heq, hg2]
    subst hnd_eq
    have hnd_pos : 0 < nd1 := Nat.pos_of_ne_zero (hR.squarefree_of_dvd hd1).ne_zero
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_left_cancel hnd_pos heq))
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn_Icc, hn_sf⟩
    rcases Finset.mem_Icc.mp hn_Icc with ⟨hn_lo, hn_hi⟩
    set nd := Nat.gcd n R
    set nc := n / nd
    have hnd_dvd_n : nd ∣ n := Nat.gcd_dvd_left n R
    have hnd_dvd_R : nd ∣ R := Nat.gcd_dvd_right n R
    have hmul : nd * nc = n := Nat.mul_div_cancel' hnd_dvd_n
    have hnd_pos : 1 ≤ nd := Nat.pos_of_dvd_of_pos hnd_dvd_n hn_lo
    have hnc_pos : 1 ≤ nc := pos_of_mul_eq_pos hmul hn_lo
    have hnc_hi : nc ≤ T / nd :=
      (Nat.le_div_iff_mul_le hnd_pos).mpr (by rw [mul_comm, hmul]; exact hn_hi)
    have hnc_sf : Squarefree nc := hn_sf.squarefree_of_dvd ⟨nd, by rw [← hmul, mul_comm]⟩
    have hnc_cop : Nat.Coprime nc R := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      set p := (Nat.gcd nc R).minFac
      have hp : p.Prime := Nat.minFac_prime hne
      have hp_nc : p ∣ nc := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
      have hp_R : p ∣ R := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
      have hp_n : p ∣ n := dvd_trans hp_nc ⟨nd, by rw [← hmul, mul_comm]⟩
      have hp_nd : p ∣ nd := Nat.dvd_gcd hp_n hp_R
      obtain ⟨a, ha⟩ := hp_nd
      obtain ⟨b, hb⟩ := hp_nc
      exact hp.not_isUnit (hn_sf p ⟨a * b, by rw [← hmul, ha, hb]; ring⟩)
    refine ⟨⟨nd, nc⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hnd_dvd_R, hR.ne_zero⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hnc_pos, hnc_hi⟩, hnc_sf, hnc_cop⟩⟩, hmul⟩

private lemma abs_copBox3_sub_val_le (d : ℤ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (M0_k M1 M2 : ℕ) :
    let R := ∏ p ∈ S, p
    let M_box := min M0_k (min M1 M2)
    |(∑ kc ∈ copBox R M0_k, ∑ a1c ∈ copBox R M1, ∑ a2c ∈ copBox R M2,
        copSieveTerm d kc a1c a2c) -
      (baseSieveConst d / (∏ p ∈ S, deltaBase d p))| ≤
    2 * (∑' Qc : ℕ, if M_box < Qc ∧ Squarefree Qc then copQcAbsSum d Qc else 0) := by
  dsimp only
  set R := ∏ p ∈ S, p
  set M_box := min M0_k (min M1 M2)
  set Bc := copBox R M0_k ×ˢ (copBox R M1 ×ˢ copBox R M2)
  let lcm3 : ℕ × ℕ × ℕ → ℕ := fun t => Nat.lcm t.1 (Nat.lcm t.2.1 t.2.2)
  set Blo := Bc.filter (fun t => lcm3 t ≤ M_box)
  set Bhi := Bc.filter (fun t => ¬ (lcm3 t ≤ M_box))
  have hBc_split :
      (∑ kc ∈ copBox R M0_k, ∑ a1c ∈ copBox R M1, ∑ a2c ∈ copBox R M2,
        copSieveTerm d kc a1c a2c) =
      (∑ t ∈ Blo, copSieveTerm d t.1 t.2.1 t.2.2) +
        (∑ t ∈ Bhi, copSieveTerm d t.1 t.2.1 t.2.2) := by
    have hprod :
        (∑ kc ∈ copBox R M0_k, ∑ a1c ∈ copBox R M1, ∑ a2c ∈ copBox R M2,
          copSieveTerm d kc a1c a2c) =
        ∑ t ∈ Bc, copSieveTerm d t.1 t.2.1 t.2.2 := by
      dsimp [Bc]; simp_rw [Finset.sum_product]
    rw [hprod, ← Finset.sum_filter_add_sum_filter_not Bc (fun t => lcm3 t ≤ M_box)]
  let f : ℕ → ℝ := fun Qc => if Squarefree Qc ∧ Nat.Coprime Qc R then copQcSum d Qc else 0
  let gtail : ℕ → ℝ := fun Qc => if M_box < Qc ∧ Squarefree Qc then copQcAbsSum d Qc else 0
  have hgtail_sum : Summable gtail := by
    refine (summable_copQcAbsSum d).of_nonneg_of_le
      (fun Qc => by dsimp [gtail]; split_ifs; exact Finset.sum_nonneg fun _ _ => abs_nonneg _; exact le_rfl)
      fun Qc => by
        dsimp [gtail]
        by_cases hsf : Squarefree Qc <;> by_cases hlt : M_box < Qc <;> simp [hsf, hlt]
        exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- 1. Blo matches Finset.Icc 1 M_box identically
  have hBlo_eq : ∑ t ∈ Blo, copSieveTerm d t.1 t.2.1 t.2.2 =
      ∑ Qc ∈ Finset.Icc 1 M_box, f Qc := by
    set Qlo := (Finset.Icc 1 M_box).filter (fun Qc => Squarefree Qc ∧ Nat.Coprime Qc R)
    have hrhs : ∑ Qc ∈ Finset.Icc 1 M_box, f Qc =
        ∑ Qc ∈ Qlo, ∑ t ∈ copQcFiber Qc, copSieveTerm d t.1 t.2.1 t.2.2 := by
      dsimp [Qlo, f, copQcSum]
      rw [Finset.sum_filter]
    rw [hrhs,
      ← Finset.sum_sigma Qlo copQcFiber (fun p => copSieveTerm d p.2.1 p.2.2.1 p.2.2.2)]
    symm
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨Qc, ⟨kc, a1c, a2c⟩⟩ hp
      rw [Finset.mem_sigma] at hp
      rcases hp with ⟨hQ_mem, ht_fib⟩
      rcases Finset.mem_filter.mp hQ_mem with ⟨hQ_Icc, hQ_sf, hQ_cop⟩
      rcases Finset.mem_Icc.mp hQ_Icc with ⟨hQ_lo, hQ_hi⟩
      unfold copQcFiber at ht_fib
      rcases Finset.mem_filter.mp ht_fib with ⟨ht_divs, hlcm_eq⟩
      rw [Finset.mem_product, Finset.mem_product] at ht_divs
      have hk_dvd : kc ∣ Qc := Nat.dvd_of_mem_divisors ht_divs.1
      have h1_dvd : a1c ∣ Qc := Nat.dvd_of_mem_divisors ht_divs.2.1
      have h2_dvd : a2c ∣ Qc := Nat.dvd_of_mem_divisors ht_divs.2.2
      have hk_box : kc ∈ copBox R M0_k := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hk_dvd hQ_lo,
          le_trans (Nat.le_of_dvd hQ_lo hk_dvd) (le_trans hQ_hi (min_le_left _ _))⟩,
         hQ_sf.squarefree_of_dvd hk_dvd, hQ_cop.coprime_dvd_left hk_dvd⟩
      have h1_box : a1c ∈ copBox R M1 := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h1_dvd hQ_lo,
          le_trans (Nat.le_of_dvd hQ_lo h1_dvd)
            (le_trans hQ_hi (le_trans (min_le_right _ _) (min_le_left _ _)))⟩,
         hQ_sf.squarefree_of_dvd h1_dvd, hQ_cop.coprime_dvd_left h1_dvd⟩
      have h2_box : a2c ∈ copBox R M2 := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h2_dvd hQ_lo,
          le_trans (Nat.le_of_dvd hQ_lo h2_dvd)
            (le_trans hQ_hi (le_trans (min_le_right _ _) (min_le_right _ _)))⟩,
         hQ_sf.squarefree_of_dvd h2_dvd, hQ_cop.coprime_dvd_left h2_dvd⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hk_box, Finset.mem_product.mpr ⟨h1_box, h2_box⟩⟩,
         by dsimp [lcm3]; rw [hlcm_eq]; exact hQ_hi⟩
    · rintro ⟨Qa, ta⟩ ha ⟨Qb, tb⟩ hb heq
      dsimp only at heq
      subst heq
      rw [Finset.mem_sigma] at ha hb
      have hla := (Finset.mem_filter.mp ha.2).2
      have hlb := (Finset.mem_filter.mp hb.2).2
      have hQeq : Qa = Qb := hla.symm.trans hlb
      subst hQeq; rfl
    · rintro ⟨kc, a1c, a2c⟩ ht
      rcases Finset.mem_filter.mp ht with ⟨ht_Bc, hle_M⟩
      rw [Finset.mem_product, Finset.mem_product] at ht_Bc
      rcases Finset.mem_filter.mp ht_Bc.1 with ⟨hk_Icc, hk_sf, hk_cop⟩
      rcases Finset.mem_filter.mp ht_Bc.2.1 with ⟨h1_Icc, h1_sf, h1_cop⟩
      rcases Finset.mem_filter.mp ht_Bc.2.2 with ⟨h2_Icc, h2_sf, h2_cop⟩
      set Qc := Nat.lcm kc (Nat.lcm a1c a2c)
      have hQ_sf : Squarefree Qc := squarefree_lcm hk_sf (squarefree_lcm h1_sf h2_sf)
      have hQ_pos : 1 ≤ Qc := Nat.pos_of_ne_zero hQ_sf.ne_zero
      have hQ_cop : Nat.Coprime Qc R :=
        (hk_cop.mul_left (h1_cop.mul_left h2_cop)).coprime_dvd_left
          (dvd_trans (Nat.lcm_dvd_mul kc (Nat.lcm a1c a2c))
            (Nat.mul_dvd_mul_left kc (Nat.lcm_dvd_mul a1c a2c)))
      have hk_div : kc ∈ Qc.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left _ _, hQ_sf.ne_zero⟩
      have h1_div : a1c ∈ Qc.divisors :=
        Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _),
          hQ_sf.ne_zero⟩
      have h2_div : a2c ∈ Qc.divisors :=
        Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _),
          hQ_sf.ne_zero⟩
      refine ⟨⟨Qc, (kc, a1c, a2c)⟩, Finset.mem_sigma.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hQ_pos, hle_M⟩, hQ_sf, hQ_cop⟩,
         Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hk_div, Finset.mem_product.mpr ⟨h1_div, h2_div⟩⟩, rfl⟩⟩, rfl⟩
  -- 2. Bound Bhi by ∑' Qc, gtail Qc
  have hBhi_le : |∑ t ∈ Bhi, copSieveTerm d t.1 t.2.1 t.2.2| ≤ ∑' Qc : ℕ, gtail Qc := by
    set Qhi := Bhi.image lcm3
    let emb : (ℕ × ℕ × ℕ) → Sigma (fun _ : ℕ => ℕ × ℕ × ℕ) := fun t => ⟨lcm3 t, t⟩
    have hinj : Set.InjOn emb (Bhi : Set (ℕ × ℕ × ℕ)) := fun a _ b _ h =>
      eq_of_heq (Sigma.mk.inj h).2
    have hsub : Bhi.image emb ⊆ Qhi.sigma copQcFiber := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      rcases Finset.mem_filter.mp ht with ⟨ht_Bc, _⟩
      rw [Finset.mem_product, Finset.mem_product] at ht_Bc
      have hk_sf : Squarefree t.1 := (Finset.mem_filter.mp ht_Bc.1).2.1
      have h1_sf : Squarefree t.2.1 := (Finset.mem_filter.mp ht_Bc.2.1).2.1
      have h2_sf : Squarefree t.2.2 := (Finset.mem_filter.mp ht_Bc.2.2).2.1
      have hQ_sf : Squarefree (lcm3 t) := squarefree_lcm hk_sf (squarefree_lcm h1_sf h2_sf)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem lcm3 ht, Finset.mem_filter.mpr ⟨?_, rfl⟩⟩
      refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left _ _, hQ_sf.ne_zero⟩,
        Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _), hQ_sf.ne_zero⟩,
           Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _), hQ_sf.ne_zero⟩⟩⟩
    have hQhi_le : ∀ Qc ∈ Qhi, copQcAbsSum d Qc ≤ gtail Qc := by
      intro Qc hQc
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hQc
      rcases Finset.mem_filter.mp ht with ⟨ht_Bc, hnot_le⟩
      rw [Finset.mem_product, Finset.mem_product] at ht_Bc
      have hQ_sf : Squarefree (lcm3 t) :=
        squarefree_lcm (Finset.mem_filter.mp ht_Bc.1).2.1
          (squarefree_lcm (Finset.mem_filter.mp ht_Bc.2.1).2.1
            (Finset.mem_filter.mp ht_Bc.2.2).2.1)
      dsimp [gtail]
      rw [if_pos ⟨Nat.lt_of_not_le hnot_le, hQ_sf⟩]
    calc |∑ t ∈ Bhi, copSieveTerm d t.1 t.2.1 t.2.2|
        ≤ ∑ t ∈ Bhi, |copSieveTerm d t.1 t.2.1 t.2.2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ Bhi.image emb, |copSieveTerm d p.2.1 p.2.2.1 p.2.2.2| :=
          (Finset.sum_image
            (f := fun p : Sigma (fun _ : ℕ => ℕ × ℕ × ℕ) => |copSieveTerm d p.2.1 p.2.2.1 p.2.2.2|)
            hinj).symm
      _ ≤ ∑ p ∈ Qhi.sigma copQcFiber, |copSieveTerm d p.2.1 p.2.2.1 p.2.2.2| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ = ∑ Qc ∈ Qhi, copQcAbsSum d Qc := Finset.sum_sigma _ _ _
      _ ≤ ∑ Qc ∈ Qhi, gtail Qc := Finset.sum_le_sum hQhi_le
      _ ≤ ∑' Qc : ℕ, gtail Qc :=
          hgtail_sum.sum_le_tsum Qhi (fun Qc _ => by
            dsimp [gtail]; split_ifs
            · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
            · exact le_rfl)
  -- 3. Bound |(∑ Qc ∈ Icc 1 M_box, f Qc) - val| by ∑' Qc, gtail Qc
  have htail_tsum_le :
      |(∑ Qc ∈ Finset.Icc 1 M_box, f Qc) - (baseSieveConst d / (∏ p ∈ S, deltaBase d p))| ≤
      ∑' Qc : ℕ, gtail Qc := by
    rw [← tsum_copQcSum_eq d hS]
    let fin : ℕ → ℝ := fun Qc => if Qc ∈ Finset.Icc 1 M_box then f Qc else 0
    let fout : ℕ → ℝ := fun Qc => if Qc ∉ Finset.Icc 1 M_box then f Qc else 0
    have hfin_sum : Summable fin :=
      summable_of_ne_finset_zero (s := Finset.Icc 1 M_box) (fun Qc h => if_neg h)
    have hfin_tsum : ∑' Qc : ℕ, fin Qc = ∑ Qc ∈ Finset.Icc 1 M_box, f Qc := by
      rw [tsum_eq_sum (s := Finset.Icc 1 M_box) (fun Qc h => if_neg h)]
      exact Finset.sum_congr rfl fun Qc h => if_pos h
    have hfout_le : ∀ Qc : ℕ, |fout Qc| ≤ gtail Qc := fun Qc => by
      dsimp [fout, f, gtail]
      by_cases hmem : Qc ∈ Finset.Icc 1 M_box
      · rw [if_neg (not_not.mpr hmem), abs_zero]
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        · exact le_rfl
      · rw [if_pos hmem]
        by_cases hsf : Squarefree Qc
        · have hpos : 1 ≤ Qc := Nat.pos_of_ne_zero hsf.ne_zero
          have hgt : M_box < Qc := by
            rw [Finset.mem_Icc] at hmem; omega
          by_cases hcop : Nat.Coprime Qc R
          · rw [if_pos ⟨hsf, hcop⟩, if_pos ⟨hgt, hsf⟩]
            exact Finset.abs_sum_le_sum_abs
              (fun t => copSieveTerm d t.1 t.2.1 t.2.2) (copQcFiber Qc)
          · rw [if_neg (fun h => hcop h.2), if_pos ⟨hgt, hsf⟩, abs_zero]
            exact Finset.sum_nonneg fun _ _ => abs_nonneg _
        · rw [if_neg (fun h => hsf h.1), if_neg (fun h => hsf h.2), abs_zero]
    have hfout_norm : Summable (fun Qc => ‖fout Qc‖) :=
      hgtail_sum.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun Qc => by rw [Real.norm_eq_abs]; exact hfout_le Qc)
    have hfout_sum : Summable fout := Summable.of_norm hfout_norm
    have hsplit_f : f = fun Qc => fin Qc + fout Qc := by
      ext Qc; dsimp [fin, fout]
      by_cases h : Qc ∈ Finset.Icc 1 M_box <;> simp [h]
    have htsum_f : ∑' Qc : ℕ, f Qc = (∑ Qc ∈ Finset.Icc 1 M_box, f Qc) + ∑' Qc : ℕ, fout Qc := by
      conv_lhs => rw [hsplit_f]
      rw [hfin_sum.tsum_add hfout_sum, hfin_tsum]
    rw [htsum_f]
    have hsub_eq : (∑ Qc ∈ Finset.Icc 1 M_box, f Qc) -
        ((∑ Qc ∈ Finset.Icc 1 M_box, f Qc) + ∑' Qc : ℕ, fout Qc) =
        -(∑' Qc : ℕ, fout Qc) := by ring
    rw [hsub_eq, abs_neg, ← Real.norm_eq_abs]
    calc ‖∑' Qc : ℕ, fout Qc‖
        ≤ ∑' Qc : ℕ, ‖fout Qc‖ := norm_tsum_le_tsum_norm hfout_norm
      _ ≤ ∑' Qc : ℕ, gtail Qc :=
          hfout_norm.tsum_le_tsum (fun Qc => by rw [Real.norm_eq_abs]; exact hfout_le Qc) hgtail_sum
  rw [hBc_split, hBlo_eq]
  have htri : |((∑ Qc ∈ Finset.Icc 1 M_box, f Qc) + ∑ t ∈ Bhi, copSieveTerm d t.1 t.2.1 t.2.2) -
      (baseSieveConst d / (∏ p ∈ S, deltaBase d p))| ≤
      |(∑ Qc ∈ Finset.Icc 1 M_box, f Qc) - (baseSieveConst d / (∏ p ∈ S, deltaBase d p))| +
        |∑ t ∈ Bhi, copSieveTerm d t.1 t.2.1 t.2.2| := by
    have h1 : ((∑ Qc ∈ Finset.Icc 1 M_box, f Qc) + ∑ t ∈ Bhi, copSieveTerm d t.1 t.2.1 t.2.2) -
        (baseSieveConst d / (∏ p ∈ S, deltaBase d p)) =
        ((∑ Qc ∈ Finset.Icc 1 M_box, f Qc) - (baseSieveConst d / (∏ p ∈ S, deltaBase d p))) +
          (∑ t ∈ Bhi, copSieveTerm d t.1 t.2.1 t.2.2) := by ring
    rw [h1]; exact abs_add_le _ _
  linarith

private lemma abs_trunc_sieve_sub_completed_per_outer_le {d : ℤ} (hd : d ≠ 0)
    {w1 w2 M0 T0 T1a T1b T1c : ℕ}
    (hw1 : 1 ≤ w1) (hw2 : 1 ≤ w2) (hM0 : 1 ≤ M0)
    (hw12 : Nat.Coprime w1 w2) (hM12 : Nat.Coprime M0 (w1 * w2))
    (hT0 : 1 ≤ T0) (hT0_1a : T0 ≤ T1a) (hT0_1b : T0 ≤ T1b) (hT0_1c : T0 ≤ T1c) :
    let C_sub : ℝ := (((4 * d.natAbs) ^ (4 * d.natAbs) : ℕ) : ℝ)
    let C_Q8 : ℝ := ∑' Qc : ℕ,
      if Squarefree Qc then copQcAbsSum d Qc * (Qc : ℝ) ^ (1 / 8 : ℝ) else 0
    |(∑ k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
        ∑ e ∈ M0.divisors.filter (· ≤ T1c),
          sieveTerm d w1 w2 M0 k0 a1 a2 e) -
      baseSieveConst d * normSieveWeight d w1 w2 M0| ≤
    (2 * C_Q8 + 1) * C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ) *
      (∏ p ∈ w1.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) *
      (∏ p ∈ w2.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) *
      (∏ p ∈ M0.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) := by
  dsimp only
  set C_sub : ℝ := (((4 * d.natAbs) ^ (4 * d.natAbs) : ℕ) : ℝ)
  set C_Q8 : ℝ := ∑' Qc : ℕ,
    if Squarefree Qc then copQcAbsSum d Qc * (Qc : ℝ) ^ (1 / 8 : ℝ) else 0
  have hCQ8_nn : 0 ≤ C_Q8 := tsum_nonneg fun Qc => by
    split_ifs
    · exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  set S_D := (w1 * w2 * M0).primeFactors
  have hS_D : ∀ p ∈ S_D, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  set R_D := ∏ p ∈ S_D, p
  obtain ⟨hRD_sf, hRD_pf⟩ := squarefree_and_primeFactors_prod_primes hS_D
  set val_D := baseSieveConst d / (∏ p ∈ S_D, deltaBase d p)
  obtain ⟨_, hval_pos, hval_le1⟩ := baseSieveConst_div_prod_eq d hS_D
  have hprod_delta_pos : 0 < ∏ p ∈ S_D, deltaBase d p :=
    Finset.prod_pos fun p hp => lt_of_lt_of_le (by norm_num) (deltaBase_bounds d (hS_D p hp)).1
  -- Rewrite e ∈ M0.divisors.filter (· ≤ T1c) to R_D.divisors.filter (· ≤ T1c)
  have he_swap : ∀ (k0 a1 a2 : ℕ),
      ∑ e ∈ M0.divisors.filter (· ≤ T1c), sieveTerm d w1 w2 M0 k0 a1 a2 e =
      ∑ e ∈ R_D.divisors.filter (· ≤ T1c), sieveTerm d w1 w2 M0 k0 a1 a2 e := by
    intro k0 a1 a2
    set E_both := (M0.divisors ∩ R_D.divisors).filter (· ≤ T1c)
    have h1 : ∑ e ∈ E_both, sieveTerm d w1 w2 M0 k0 a1 a2 e =
        ∑ e ∈ M0.divisors.filter (· ≤ T1c), sieveTerm d w1 w2 M0 k0 a1 a2 e := by
      refine Finset.sum_subset (Finset.filter_subset_filter _ Finset.inter_subset_left) fun e he hnot => ?_
      rcases Finset.mem_filter.mp he with ⟨heM_div, he_le⟩
      by_cases hsf : Squarefree e
      · exfalso; refine hnot (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨heM_div, ?_⟩, he_le⟩)
        rw [Nat.mem_divisors]
        refine ⟨?_, hRD_sf.ne_zero⟩
        rw [← prod_primeFactors_of_squarefree hsf]
        refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
        rcases Nat.mem_primeFactors.mp hp with ⟨hp_pr, hpe, _⟩
        exact Nat.mem_primeFactors.mpr
          ⟨hp_pr, dvd_mul_of_dvd_right (dvd_trans hpe (Nat.dvd_of_mem_divisors heM_div)) (w1 * w2),
           Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)⟩
      · unfold sieveTerm; exact if_neg (fun h => hsf h.2.2.2.1)
    have h2 : ∑ e ∈ E_both, sieveTerm d w1 w2 M0 k0 a1 a2 e =
        ∑ e ∈ R_D.divisors.filter (· ≤ T1c), sieveTerm d w1 w2 M0 k0 a1 a2 e := by
      refine Finset.sum_subset (Finset.filter_subset_filter _ Finset.inter_subset_right) fun e he hnot => ?_
      rcases Finset.mem_filter.mp he with ⟨heR_div, he_le⟩
      by_cases heM : e ∣ M0
      · exfalso
        exact hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_inter.mpr ⟨Nat.mem_divisors.mpr ⟨heM, by omega⟩, heR_div⟩, he_le⟩)
      · unfold sieveTerm; exact if_neg (fun h => heM h.2.2.2.2.2.2)
    rw [← h1, h2]
  -- Split k0, a1, a2 via sum_Icc_squarefree_split_radical and sieveTerm_mul_coprime
  have htrunc_eq :
      (∑ k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
        ∑ e ∈ M0.divisors.filter (· ≤ T1c), sieveTerm d w1 w2 M0 k0 a1 a2 e) =
      ∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
        ∑ e ∈ R_D.divisors.filter (· ≤ T1c),
          sieveTerm d w1 w2 M0 k0d a1d a2d e *
            (∑ kc ∈ copBox R_D (T0 / k0d), ∑ a1c ∈ copBox R_D (T1a / a1d),
              ∑ a2c ∈ copBox R_D (T1b / a2d), copSieveTerm d kc a1c a2c) := by
    simp_rw [he_swap]
    rw [sum_Icc_squarefree_split_radical hRD_sf T0 _ (fun k0 hk0 =>
      Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
        unfold sieveTerm; exact if_neg (fun h => hk0 h.1))]
    refine Finset.sum_congr rfl fun k0d hk0d => ?_
    have hk0d_dvd : k0d ∣ R_D := Nat.dvd_of_mem_divisors hk0d
    have hstep1 : ∀ kc ∈ copBox R_D (T0 / k0d),
        (∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
          ∑ e ∈ R_D.divisors.filter (· ≤ T1c), sieveTerm d w1 w2 M0 (k0d * kc) a1 a2 e) =
        ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors, ∑ e ∈ R_D.divisors.filter (· ≤ T1c),
          sieveTerm d w1 w2 M0 k0d a1d a2d e *
            (∑ a1c ∈ copBox R_D (T1a / a1d), ∑ a2c ∈ copBox R_D (T1b / a2d),
              copSieveTerm d kc a1c a2c) := by
      intro kc hkc
      have hkc_cop : Nat.Coprime kc R_D := (Finset.mem_filter.mp hkc).2.2
      rw [sum_Icc_squarefree_split_radical hRD_sf T1a _ (fun a1 ha1 =>
        Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
          unfold sieveTerm; exact if_neg (fun h => ha1 h.2.1))]
      refine Finset.sum_congr rfl fun a1d ha1d => ?_
      have ha1d_dvd : a1d ∣ R_D := Nat.dvd_of_mem_divisors ha1d
      have hstep2 : ∀ a1c ∈ copBox R_D (T1a / a1d),
          (∑ a2 ∈ Finset.Icc 1 T1b, ∑ e ∈ R_D.divisors.filter (· ≤ T1c),
            sieveTerm d w1 w2 M0 (k0d * kc) (a1d * a1c) a2 e) =
          ∑ a2d ∈ R_D.divisors, ∑ e ∈ R_D.divisors.filter (· ≤ T1c),
            sieveTerm d w1 w2 M0 k0d a1d a2d e *
              (∑ a2c ∈ copBox R_D (T1b / a2d), copSieveTerm d kc a1c a2c) := by
        intro a1c ha1c
        have ha1c_cop : Nat.Coprime a1c R_D := (Finset.mem_filter.mp ha1c).2.2
        rw [sum_Icc_squarefree_split_radical hRD_sf T1b _ (fun a2 ha2 =>
          Finset.sum_eq_zero fun _ _ => by
            unfold sieveTerm; exact if_neg (fun h => ha2 h.2.2.1))]
        refine Finset.sum_congr rfl fun a2d ha2d => ?_
        have ha2d_dvd : a2d ∣ R_D := Nat.dvd_of_mem_divisors ha2d
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e he => ?_
        have he_dvd : e ∣ R_D := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a2c ha2c => ?_
        exact sieveTerm_mul_coprime d hw1 hw2 hM0 hw12 hM12 hk0d_dvd ha1d_dvd ha2d_dvd he_dvd
          hkc_cop ha1c_cop (Finset.mem_filter.mp ha2c).2.2
      rw [Finset.sum_congr rfl hstep2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a2d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a1d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a2d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum]
  have hcomp_eq : baseSieveConst d * normSieveWeight d w1 w2 M0 =
      (∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
        ∑ e ∈ R_D.divisors, sieveTerm d w1 w2 M0 k0d a1d a2d e * val_D) := by
    simp only [← Finset.sum_mul]
    rw [sum_divisors_sieveTerm_eq d hw1 hw2 hM0 hw12 hM12]
    dsimp [val_D]
    have hne := hprod_delta_pos.ne'
    field_simp [hne]; rfl
  -- Evaluate the 4-fold divisor majorant via sum_divisors4_prod_primes!
  have hdiv4_maj :
      (∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors, ∑ e ∈ R_D.divisors,
        if Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0 then
          ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ)) ^ (-(7 / 8 : ℝ))
        else 0) ≤
      (∏ p ∈ w1.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) *
      (∏ p ∈ w2.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) *
      (∏ p ∈ M0.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) := by
    let Fmaj : ℕ → Bool → Bool → Bool → Bool → ℝ := fun p bk b1 b2 be =>
      if p ∣ M0 then
        if b1 || b2 then 0
        else
          (if bk then (p : ℝ) ^ (-(7 / 8 : ℝ)) else 1) *
          (if be then (p : ℝ) ^ (-(7 / 8 : ℝ)) else 1)
      else
        if be then 0
        else
          (if bk then (p : ℝ) ^ (-(7 / 8 : ℝ)) else 1) *
          (if b1 then (p : ℝ) ^ (-(7 / 8 : ℝ)) else 1) *
          (if b2 then (p : ℝ) ^ (-(7 / 8 : ℝ)) else 1)
    have hterm_eq : ∀ k0d ∈ R_D.divisors, ∀ a1d ∈ R_D.divisors,
        ∀ a2d ∈ R_D.divisors, ∀ e ∈ R_D.divisors,
          (if Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0 then
            ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ)) ^ (-(7 / 8 : ℝ))
          else 0) =
          ∏ p ∈ S_D, Fmaj p (decide (p ∣ k0d)) (decide (p ∣ a1d))
            (decide (p ∣ a2d)) (decide (p ∣ e)) := by
      intro k0d hk0d a1d ha1d a2d ha2d e he
      have hkd := Nat.dvd_of_mem_divisors hk0d
      have h1d := Nat.dvd_of_mem_divisors ha1d
      have h2d := Nat.dvd_of_mem_divisors ha2d
      have hed := Nat.dvd_of_mem_divisors he
      by_cases hvalid : Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0
      · rw [if_pos hvalid]
        rcases hvalid with ⟨hc1, hc2, heM⟩
        rw [cast_eq_prod_primes hS_D hkd, cast_eq_prod_primes hS_D h1d,
          cast_eq_prod_primes hS_D h2d, cast_eq_prod_primes hS_D hed]
        simp only [← Finset.prod_mul_distrib]
        rw [← Real.finset_prod_rpow S_D _ (fun p _ => by
          refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_ <;> { split_ifs <;> positivity })]
        refine Finset.prod_congr rfl fun p hpS => ?_
        have hp : p.Prime := hS_D p hpS
        dsimp [Fmaj]
        by_cases hpM : p ∣ M0
        · rw [if_pos hpM]
          have hn1 : ¬ (p ∣ a1d) := fun h =>
            hp.ne_one (Nat.dvd_one.mp (hc1.gcd_eq_one ▸ Nat.dvd_gcd h hpM))
          have hn2 : ¬ (p ∣ a2d) := fun h =>
            hp.ne_one (Nat.dvd_one.mp (hc2.gcd_eq_one ▸ Nat.dvd_gcd h hpM))
          rw [if_neg hn1, if_neg hn2, decide_eq_false hn1, decide_eq_false hn2]
          by_cases hpk : p ∣ k0d <;> by_cases hpe : p ∣ e <;>
            simp [hpk, hpe, Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg p)]
        · rw [if_neg hpM]
          have hne : ¬ (p ∣ e) := fun h => hpM (dvd_trans h heM)
          rw [if_neg hne, decide_eq_false hne]
          by_cases hpk : p ∣ k0d <;> by_cases hp1 : p ∣ a1d <;> by_cases hp2 : p ∣ a2d <;>
            simp [hpk, hp1, hp2, Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg p),
              Real.mul_rpow (mul_nonneg (Nat.cast_nonneg p) (Nat.cast_nonneg p)) (Nat.cast_nonneg p)]
      · rw [if_neg hvalid]
        symm
        obtain ⟨p0, hp0_S, hp0_z⟩ : ∃ p0 ∈ S_D,
            Fmaj p0 (decide (p0 ∣ k0d)) (decide (p0 ∣ a1d)) (decide (p0 ∣ a2d)) (decide (p0 ∣ e)) = 0 := by
          by_cases hc1 : Nat.Coprime a1d M0
          · by_cases hc2 : Nat.Coprime a2d M0
            · have hneM : ¬ (e ∣ M0) := fun h => hvalid ⟨hc1, hc2, h⟩
              have he_sf : Squarefree e := hRD_sf.squarefree_of_dvd hed
              have hex : ∃ p0 ∈ S_D, p0 ∣ e ∧ ¬ (p0 ∣ M0) := by
                by_contra hall; push_neg at hall; refine hneM ?_
                rw [← prod_primeFactors_of_squarefree he_sf]
                have hprod_dvd : ∀ {A : Finset ℕ}, (∀ q ∈ A, q.Prime ∧ q ∣ M0) → (∏ q ∈ A, q) ∣ M0 := by
                  intro A; induction A using Finset.cons_induction with
                  | empty => intro _; exact one_dvd M0
                  | cons q S' hq_not ih =>
                    intro hA
                    have hq_pr := (hA q (Finset.mem_cons_self q S')).1
                    have hS' : ∀ r ∈ S', r.Prime := fun r hr => (hA r (Finset.mem_cons_of_mem hr)).1
                    rw [Finset.prod_cons]
                    exact (hq_pr.coprime_iff_not_dvd.mpr
                      (not_dvd_prod_primes_of_notMem hS' hq_pr hq_not)).mul_dvd_of_dvd_of_dvd
                      (hA q (Finset.mem_cons_self q S')).2
                      (ih fun r hr => hA r (Finset.mem_cons_of_mem hr))
                refine hprod_dvd fun q hq => ?_
                rcases Nat.mem_primeFactors.mp hq with ⟨hq_pr, hqe, _⟩
                have hqS : q ∈ S_D := by
                  rw [← hRD_pf]
                  exact Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hqe hed, hRD_sf.ne_zero⟩
                exact ⟨hq_pr, hall q hqS hqe⟩
              obtain ⟨p0, hp0S, hp0e, hp0nM⟩ := hex
              exact ⟨p0, hp0S, by dsimp [Fmaj]; rw [if_neg hp0nM, decide_eq_true hp0e]; simp⟩
            · set p0 := (Nat.gcd a2d M0).minFac
              have hp0 : p0.Prime := Nat.minFac_prime (fun h => hc2 (Nat.coprime_iff_gcd_eq_one.mpr h))
              have hp02 : p0 ∣ a2d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
              have hp0M : p0 ∣ M0 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
              have hp0S : p0 ∈ S_D := by
                rw [← hRD_pf]; exact Nat.mem_primeFactors.mpr ⟨hp0, dvd_trans hp02 h2d, hRD_sf.ne_zero⟩
              exact ⟨p0, hp0S, by dsimp [Fmaj]; rw [if_pos hp0M, decide_eq_true hp02]; simp⟩
          · set p0 := (Nat.gcd a1d M0).minFac
            have hp0 : p0.Prime := Nat.minFac_prime (fun h => hc1 (Nat.coprime_iff_gcd_eq_one.mpr h))
            have hp01 : p0 ∣ a1d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
            have hp0M : p0 ∣ M0 := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
            have hp0S : p0 ∈ S_D := by
              rw [← hRD_pf]; exact Nat.mem_primeFactors.mpr ⟨hp0, dvd_trans hp01 h1d, hRD_sf.ne_zero⟩
            exact ⟨p0, hp0S, by dsimp [Fmaj]; rw [if_pos hp0M, decide_eq_true hp01]; simp⟩
        exact Finset.prod_eq_zero hp0_S hp0_z
    have hcongr4 :
        (∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors, ∑ e ∈ R_D.divisors,
          if Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0 then
            ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ)) ^ (-(7 / 8 : ℝ))
          else 0) =
        ∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors, ∑ e ∈ R_D.divisors,
          ∏ p ∈ S_D, Fmaj p (decide (p ∣ k0d)) (decide (p ∣ a1d))
            (decide (p ∣ a2d)) (decide (p ∣ e)) :=
      Finset.sum_congr rfl fun k0d hk0d =>
        Finset.sum_congr rfl fun a1d ha1d =>
          Finset.sum_congr rfl fun a2d ha2d =>
            Finset.sum_congr rfl fun e he => hterm_eq k0d hk0d a1d ha1d a2d ha2d e he
    rw [hcongr4, sum_divisors4_prod_primes hS_D]
    have hS_union : S_D = (w1.primeFactors ∪ w2.primeFactors) ∪ M0.primeFactors := by
      dsimp [S_D]
      rw [hM12.symm.primeFactors_mul, hw12.primeFactors_mul]
    have hdisj12 : Disjoint w1.primeFactors w2.primeFactors := hw12.disjoint_primeFactors
    have hdisj12_M : Disjoint (w1.primeFactors ∪ w2.primeFactors) M0.primeFactors := by
      rw [← hw12.primeFactors_mul]; exact hM12.symm.disjoint_primeFactors
    have hprod_split :
        ∏ p ∈ S_D, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ))) =
          (∏ p ∈ w1.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) *
          (∏ p ∈ w2.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) *
          (∏ p ∈ M0.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) := by
      rw [hS_union, Finset.prod_union hdisj12_M, Finset.prod_union hdisj12]
    rw [← hprod_split]
    refine finset_prod_le_prod_real S_D _ _ ?_ fun p hpS => ?_
    · intro p _
      dsimp [Fmaj]
      by_cases hpM : p ∣ M0 <;> simp only [hpM, ↓reduceIte, Bool.or_self, Bool.or_true,
        Bool.true_or, Bool.false_eq_true] <;> positivity
    · have hp : p.Prime := hS_D p hpS
      have hq_nn : 0 ≤ (p : ℝ) ^ (-(7 / 8 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
      have hq_le1 : (p : ℝ) ^ (-(7 / 8 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.pos) (by norm_num)
      set q := (p : ℝ) ^ (-(7 / 8 : ℝ))
      have hq2 : q * q ≤ q := mul_le_of_le_one_right hq_nn hq_le1
      have hq3 : q * (q * q) ≤ q := le_trans (mul_le_mul_of_nonneg_left hq2 hq_nn) hq2
      dsimp [Fmaj]
      by_cases hpM : p ∣ M0 <;> simp only [hpM, ↓reduceIte, Bool.or_self, Bool.or_true,
        Bool.true_or, Bool.false_eq_true] <;> linarith
  -- Bound each (k0d, a1d, a2d) term over e ≤ T1c and e > T1c!
  have hT0_r : (0 : ℝ) < (T0 : ℝ) := by exact_mod_cast hT0
  have hdiff_split :
      (∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
        ∑ e ∈ R_D.divisors.filter (· ≤ T1c),
          sieveTerm d w1 w2 M0 k0d a1d a2d e *
            (∑ kc ∈ copBox R_D (T0 / k0d), ∑ a1c ∈ copBox R_D (T1a / a1d),
              ∑ a2c ∈ copBox R_D (T1b / a2d), copSieveTerm d kc a1c a2c)) -
      (∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
        ∑ e ∈ R_D.divisors, sieveTerm d w1 w2 M0 k0d a1d a2d e * val_D) =
      (∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
        ∑ e ∈ R_D.divisors.filter (· ≤ T1c),
          sieveTerm d w1 w2 M0 k0d a1d a2d e *
            ((∑ kc ∈ copBox R_D (T0 / k0d), ∑ a1c ∈ copBox R_D (T1a / a1d),
              ∑ a2c ∈ copBox R_D (T1b / a2d), copSieveTerm d kc a1c a2c) - val_D)) -
      (∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
        ∑ e ∈ R_D.divisors.filter (fun x => ¬ (x ≤ T1c)),
          sieveTerm d w1 w2 M0 k0d a1d a2d e * val_D) := by
    have he_part : ∀ (k0d a1d a2d : ℕ),
        ∑ e ∈ R_D.divisors, sieveTerm d w1 w2 M0 k0d a1d a2d e * val_D =
        (∑ e ∈ R_D.divisors.filter (· ≤ T1c), sieveTerm d w1 w2 M0 k0d a1d a2d e * val_D) +
        (∑ e ∈ R_D.divisors.filter (fun x => ¬ (x ≤ T1c)),
          sieveTerm d w1 w2 M0 k0d a1d a2d e * val_D) := fun _ _ _ =>
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    simp_rw [he_part, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    ring
  -- Bound Part 1 (Qc tail on e ≤ T1c):
  have hpart1 :
      |∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
        ∑ e ∈ R_D.divisors.filter (· ≤ T1c),
          sieveTerm d w1 w2 M0 k0d a1d a2d e *
            ((∑ kc ∈ copBox R_D (T0 / k0d), ∑ a1c ∈ copBox R_D (T1a / a1d),
              ∑ a2c ∈ copBox R_D (T1b / a2d), copSieveTerm d kc a1c a2c) - val_D)| ≤
      2 * C_Q8 * C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ) *
        (∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors, ∑ e ∈ R_D.divisors,
          if Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0 then
            ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ)) ^ (-(7 / 8 : ℝ))
          else 0) := by
    have hper : ∀ k0d ∈ R_D.divisors, ∀ a1d ∈ R_D.divisors, ∀ a2d ∈ R_D.divisors,
        ∀ e ∈ R_D.divisors,
          |sieveTerm d w1 w2 M0 k0d a1d a2d e *
            ((∑ kc ∈ copBox R_D (T0 / k0d), ∑ a1c ∈ copBox R_D (T1a / a1d),
              ∑ a2c ∈ copBox R_D (T1b / a2d), copSieveTerm d kc a1c a2c) - val_D)| ≤
          (2 * C_Q8 * C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ)) *
            (if Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0 then
              ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ)) ^ (-(7 / 8 : ℝ))
            else 0) := by
      intro k0d hk0d a1d ha1d a2d ha2d e he
      have hkd := Nat.dvd_of_mem_divisors hk0d
      have h1d := Nat.dvd_of_mem_divisors ha1d
      have h2d := Nat.dvd_of_mem_divisors ha2d
      have hed := Nat.dvd_of_mem_divisors he
      have hk_pos : 1 ≤ k0d := Nat.pos_of_ne_zero (hRD_sf.squarefree_of_dvd hkd).ne_zero
      have h1_pos : 1 ≤ a1d := Nat.pos_of_ne_zero (hRD_sf.squarefree_of_dvd h1d).ne_zero
      have h2_pos : 1 ≤ a2d := Nat.pos_of_ne_zero (hRD_sf.squarefree_of_dvd h2d).ne_zero
      have he_pos : 1 ≤ e := Nat.pos_of_ne_zero (hRD_sf.squarefree_of_dvd hed).ne_zero
      rw [abs_mul]
      have hsieve := abs_sieveTerm_divisors_le hd hw1 hw2 hM0 hw12 hM12 hkd h1d h2d hed
      by_cases hvalid : Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0
      · rw [if_pos hvalid] at hsieve ⊢
        set M_box := min (T0 / k0d) (min (T1a / a1d) (T1b / a2d))
        have hM_lo : (T0 : ℝ) / ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ≤ (M_box : ℝ) + 1 := by
          have hk_r : (1 : ℝ) ≤ (k0d : ℝ) := by exact_mod_cast hk_pos
          have h1_r : (1 : ℝ) ≤ (a1d : ℝ) := by exact_mod_cast h1_pos
          have h2_r : (1 : ℝ) ≤ (a2d : ℝ) := by exact_mod_cast h2_pos
          have hdiv_lt : ∀ (A B : ℕ), 1 ≤ B → (A : ℝ) / (B : ℝ) ≤ ((A / B : ℕ) : ℝ) + 1 := by
            intro A B hBp
            have hB_r : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hBp
            rw [div_le_iff₀ hB_r]
            have hmod : A < (A / B + 1) * B := by
              have h1 := Nat.div_add_mod A B
              have h2 := Nat.mod_lt A hBp
              nlinarith
            exact_mod_cast le_of_lt hmod
          have hc0 : (T0 : ℝ) / ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ≤ ((T0 / k0d : ℕ) : ℝ) + 1 := by
            calc (T0 : ℝ) / ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ))
                ≤ (T0 : ℝ) / ((k0d : ℝ) * 1 * 1) :=
                  div_le_div_of_nonneg_left hT0_r.le (by positivity)
                    (mul_le_mul (mul_le_mul_of_nonneg_left h1_r (by positivity)) h2_r zero_le_one (by positivity))
              _ = (T0 : ℝ) / (k0d : ℝ) := by ring
              _ ≤ ((T0 / k0d : ℕ) : ℝ) + 1 := hdiv_lt T0 k0d hk_pos
          have hc1 : (T0 : ℝ) / ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ≤ ((T1a / a1d : ℕ) : ℝ) + 1 := by
            calc (T0 : ℝ) / ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ))
                ≤ (T1a : ℝ) / (1 * (a1d : ℝ) * 1) :=
                  div_le_div₀ (by positivity) (by exact_mod_cast hT0_1a) (by positivity)
                    (mul_le_mul (mul_le_mul_of_nonneg_right hk_r (by positivity)) h2_r zero_le_one (by positivity))
              _ = (T1a : ℝ) / (a1d : ℝ) := by ring
              _ ≤ ((T1a / a1d : ℕ) : ℝ) + 1 := hdiv_lt T1a a1d h1_pos
          have hc2 : (T0 : ℝ) / ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ≤ ((T1b / a2d : ℕ) : ℝ) + 1 := by
            calc (T0 : ℝ) / ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ))
                ≤ (T1b : ℝ) / (1 * 1 * (a2d : ℝ)) :=
                  div_le_div₀ (by positivity) (by exact_mod_cast hT0_1b) (by positivity)
                    (mul_le_mul_of_nonneg_right (mul_le_mul hk_r h1_r zero_le_one (by positivity)) (by positivity))
              _ = (T1b : ℝ) / (a2d : ℝ) := by ring
              _ ≤ ((T1b / a2d : ℕ) : ℝ) + 1 := hdiv_lt T1b a2d h2_pos
          have hmin : (M_box : ℝ) = min ((T0 / k0d : ℕ) : ℝ)
              (min ((T1a / a1d : ℕ) : ℝ) ((T1b / a2d : ℕ) : ℝ)) := by
            dsimp [M_box]; push_cast; rfl
          rw [hmin]
          rcases min_cases ((T1a / a1d : ℕ) : ℝ) ((T1b / a2d : ℕ) : ℝ) with ⟨h12, _⟩ | ⟨h12, _⟩ <;>
            rw [h12] <;>
            (rcases min_cases ((T0 / k0d : ℕ) : ℝ) _ with ⟨h0, _⟩ | ⟨h0, _⟩ <;> rw [h0] <;> linarith)
        have hbox_tail :
            |(∑ kc ∈ copBox R_D (T0 / k0d), ∑ a1c ∈ copBox R_D (T1a / a1d),
              ∑ a2c ∈ copBox R_D (T1b / a2d), copSieveTerm d kc a1c a2c) - val_D| ≤
            2 * C_Q8 * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) *
              ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (1 / 8 : ℝ) := by
          have h1 := abs_copBox3_sub_val_le d hS_D (T0 / k0d) (T1a / a1d) (T1b / a2d)
          have hgtail_sum : Summable (fun Qc : ℕ =>
              if M_box < Qc ∧ Squarefree Qc then copQcAbsSum d Qc else 0) := by
            refine (summable_copQcAbsSum d).of_nonneg_of_le
              (fun Qc => by split_ifs; exact Finset.sum_nonneg fun _ _ => abs_nonneg _; exact le_rfl)
              fun Qc => by
                by_cases hsf : Squarefree Qc <;> by_cases hlt : M_box < Qc <;> simp [hsf, hlt]
                exact Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hC8_sum := (summable_copQcAbsSum_rpow_eighth d).mul_left
            ((T0 : ℝ) ^ (-(1 / 8 : ℝ)) * ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (1 / 8 : ℝ))
          have hpt : ∀ Qc : ℕ,
              (if M_box < Qc ∧ Squarefree Qc then copQcAbsSum d Qc else 0) ≤
              ((T0 : ℝ) ^ (-(1 / 8 : ℝ)) * ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (1 / 8 : ℝ)) *
                (if Squarefree Qc then copQcAbsSum d Qc * (Qc : ℝ) ^ (1 / 8 : ℝ) else 0) := by
            intro Qc
            by_cases hsf : Squarefree Qc
            · by_cases hlt : M_box < Qc
              · rw [if_pos ⟨hlt, hsf⟩, if_pos hsf]
                have hQ_ge : (M_box : ℝ) + 1 ≤ (Qc : ℝ) := by exact_mod_cast (by omega : M_box + 1 ≤ Qc)
                have hQ_lo : (T0 : ℝ) / ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ≤ (Qc : ℝ) :=
                  le_trans hM_lo hQ_ge
                have hprod_pos : (0 : ℝ) < (k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) := by positivity
                have hratio_ge1 : (1 : ℝ) ≤ (Qc : ℝ) * ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) / (T0 : ℝ) := by
                  rw [one_le_div hT0_r]
                  exact (div_le_iff₀ hprod_pos).mp hQ_lo
                have hrpow_ge1 : (1 : ℝ) ≤
                    (T0 : ℝ) ^ (-(1 / 8 : ℝ)) *
                      ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (1 / 8 : ℝ) *
                      (Qc : ℝ) ^ (1 / 8 : ℝ) := by
                  have hr1 := Real.one_le_rpow hratio_ge1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
                  rw [div_eq_mul_inv,
                    Real.mul_rpow (mul_nonneg (Nat.cast_nonneg Qc) hprod_pos.le) (inv_nonneg.mpr hT0_r.le),
                    Real.mul_rpow (Nat.cast_nonneg Qc) hprod_pos.le,
                    Real.inv_rpow hT0_r.le, ← Real.rpow_neg hT0_r.le] at hr1
                  linarith
                have hnn_abs : 0 ≤ copQcAbsSum d Qc := Finset.sum_nonneg fun _ _ => abs_nonneg _
                calc copQcAbsSum d Qc = 1 * copQcAbsSum d Qc := (one_mul _).symm
                  _ ≤ ((T0 : ℝ) ^ (-(1 / 8 : ℝ)) *
                        ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (1 / 8 : ℝ) *
                        (Qc : ℝ) ^ (1 / 8 : ℝ)) * copQcAbsSum d Qc :=
                      mul_le_mul_of_nonneg_right hrpow_ge1 hnn_abs
                  _ = _ := by ring
              · rw [if_neg (fun h => hlt h.1), if_pos hsf]
                exact mul_nonneg (by positivity)
                  (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                    (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            · rw [if_neg (fun h => hsf h.2), if_neg hsf, mul_zero]
          have htsum_le := hgtail_sum.tsum_le_tsum hpt hC8_sum
          rw [tsum_mul_left] at htsum_le
          calc |(∑ kc ∈ copBox R_D (T0 / k0d), ∑ a1c ∈ copBox R_D (T1a / a1d),
                  ∑ a2c ∈ copBox R_D (T1b / a2d), copSieveTerm d kc a1c a2c) - val_D|
              ≤ 2 * (∑' Qc : ℕ, if M_box < Qc ∧ Squarefree Qc then copQcAbsSum d Qc else 0) := h1
            _ ≤ 2 * (((T0 : ℝ) ^ (-(1 / 8 : ℝ)) *
                  ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (1 / 8 : ℝ)) * C_Q8) :=
                mul_le_mul_of_nonneg_left htsum_le zero_le_two
            _ = _ := by ring
        have hka_pos : (0 : ℝ) < (k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) := by positivity
        have he_r : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
        have he_inv : ((e : ℝ))⁻¹ ≤ (e : ℝ) ^ (-(7 / 8 : ℝ)) := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le he_r (by norm_num)
        have hka_rpow : ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (1 / 8 : ℝ) /
            ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) =
            ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (-(7 / 8 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)),
            ← Real.rpow_add hka_pos]
          norm_num
        calc |sieveTerm d w1 w2 M0 k0d a1d a2d e| *
                |(∑ kc ∈ copBox R_D (T0 / k0d), ∑ a1c ∈ copBox R_D (T1a / a1d),
                  ∑ a2c ∈ copBox R_D (T1b / a2d), copSieveTerm d kc a1c a2c) - val_D|
            ≤ (C_sub * (nuMod d M0 : ℝ) / ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ))) *
                (2 * C_Q8 * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) *
                  ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (1 / 8 : ℝ)) :=
              mul_le_mul hsieve hbox_tail (abs_nonneg _) (by positivity)
          _ = (2 * C_Q8 * C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ)) *
                (((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (1 / 8 : ℝ) /
                  ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ))) * ((e : ℝ))⁻¹ := by ring
          _ ≤ (2 * C_Q8 * C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ)) *
                ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (-(7 / 8 : ℝ)) *
                (e : ℝ) ^ (-(7 / 8 : ℝ)) := by
              rw [hka_rpow]
              exact mul_le_mul_of_nonneg_left he_inv (by positivity)
          _ = _ := by
              have hrw : ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (-(7 / 8 : ℝ)) *
                  (e : ℝ) ^ (-(7 / 8 : ℝ)) =
                  ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ)) ^ (-(7 / 8 : ℝ)) :=
                (Real.mul_rpow hka_pos.le (by positivity)).symm
              rw [mul_assoc _ (((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (-(7 / 8 : ℝ))) _, hrw]
      · rw [if_neg hvalid] at hsieve ⊢
        rw [le_antisymm hsieve (abs_nonneg _), zero_mul, mul_zero]
    calc |∑ k0d ∈ R_D.divisors, _|
        ≤ ∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
            ∑ e ∈ R_D.divisors.filter (· ≤ T1c),
              |sieveTerm d w1 w2 M0 k0d a1d a2d e * _| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun _ _ =>
                  le_trans (Finset.abs_sum_le_sum_abs _ _)
                    (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)))
      _ ≤ ∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
            ∑ e ∈ R_D.divisors,
              |sieveTerm d w1 w2 M0 k0d a1d a2d e * _| :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
            ∑ e ∈ R_D.divisors, _ :=
          Finset.sum_le_sum fun k0d hk0d => Finset.sum_le_sum fun a1d ha1d =>
            Finset.sum_le_sum fun a2d ha2d => Finset.sum_le_sum (hper k0d hk0d a1d ha1d a2d ha2d)
      _ = _ := by simp only [← Finset.mul_sum]
  -- Bound Part 2 (e > T1c tail):
  have hpart2 :
      |∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
        ∑ e ∈ R_D.divisors.filter (fun x => ¬ (x ≤ T1c)),
          sieveTerm d w1 w2 M0 k0d a1d a2d e * val_D| ≤
      C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ) *
        (∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors, ∑ e ∈ R_D.divisors,
          if Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0 then
            ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ)) ^ (-(7 / 8 : ℝ))
          else 0) := by
    have hper2 : ∀ k0d ∈ R_D.divisors, ∀ a1d ∈ R_D.divisors, ∀ a2d ∈ R_D.divisors,
        ∀ e ∈ R_D.divisors.filter (fun x => ¬ (x ≤ T1c)),
          |sieveTerm d w1 w2 M0 k0d a1d a2d e * val_D| ≤
          (C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ)) *
            (if Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0 then
              ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ)) ^ (-(7 / 8 : ℝ))
            else 0) := by
      intro k0d hk0d a1d ha1d a2d ha2d e he_filt
      rcases Finset.mem_filter.mp he_filt with ⟨he, hnot_le⟩
      have he_gt : T0 < e := lt_of_le_of_lt hT0_1c (Nat.lt_of_not_le hnot_le)
      have hkd := Nat.dvd_of_mem_divisors hk0d
      have h1d := Nat.dvd_of_mem_divisors ha1d
      have h2d := Nat.dvd_of_mem_divisors ha2d
      have hed := Nat.dvd_of_mem_divisors he
      have hk_pos : 1 ≤ k0d := Nat.pos_of_ne_zero (hRD_sf.squarefree_of_dvd hkd).ne_zero
      have h1_pos : 1 ≤ a1d := Nat.pos_of_ne_zero (hRD_sf.squarefree_of_dvd h1d).ne_zero
      have h2_pos : 1 ≤ a2d := Nat.pos_of_ne_zero (hRD_sf.squarefree_of_dvd h2d).ne_zero
      rw [abs_mul, abs_of_pos hval_pos]
      have hsieve := abs_sieveTerm_divisors_le hd hw1 hw2 hM0 hw12 hM12 hkd h1d h2d hed
      by_cases hvalid : Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0
      · rw [if_pos hvalid] at hsieve ⊢
        have he_r_ge : (T0 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_gt.le
        have he_pos_r : (0 : ℝ) < (e : ℝ) := lt_of_lt_of_le hT0_r he_r_ge
        have h1_le_ratio : (1 : ℝ) ≤ (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (e : ℝ) ^ (1 / 8 : ℝ) := by
          have hr1 : (1 : ℝ) ≤ ((e : ℝ) / (T0 : ℝ)) ^ (1 / 8 : ℝ) :=
            Real.one_le_rpow ((one_le_div hT0_r).mpr he_r_ge) (by norm_num)
          rw [div_eq_mul_inv, Real.mul_rpow he_pos_r.le (inv_nonneg.mpr hT0_r.le),
            Real.inv_rpow hT0_r.le, ← Real.rpow_neg hT0_r.le] at hr1
          linarith
        have hka_ge1 : (1 : ℝ) ≤ (k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) := by
          have : 1 ≤ k0d * a1d * a2d := Nat.mul_pos (Nat.mul_pos hk_pos h1_pos) h2_pos
          exact_mod_cast this
        have hka_inv : ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ))⁻¹ ≤
            ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (-(7 / 8 : ℝ)) := by
          rw [← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le hka_ge1 (by norm_num)
        have he_rpow : (e : ℝ) ^ (1 / 8 : ℝ) / (e : ℝ) = (e : ℝ) ^ (-(7 / 8 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one (e : ℝ), ← Real.rpow_add he_pos_r]; norm_num
        calc |sieveTerm d w1 w2 M0 k0d a1d a2d e| * val_D
            ≤ (C_sub * (nuMod d M0 : ℝ) / ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ))) * 1 :=
              mul_le_mul hsieve hval_le1 hval_pos.le (by positivity)
          _ ≤ (C_sub * (nuMod d M0 : ℝ) / ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ))) *
                ((T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (e : ℝ) ^ (1 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left h1_le_ratio (by positivity)
          _ = (C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ)) *
                ((e : ℝ) ^ (1 / 8 : ℝ) / (e : ℝ)) *
                ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ))⁻¹ := by ring
          _ ≤ (C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ)) *
                (e : ℝ) ^ (-(7 / 8 : ℝ)) *
                ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (-(7 / 8 : ℝ)) := by
              rw [he_rpow]
              exact mul_le_mul_of_nonneg_left hka_inv (by positivity)
          _ = _ := by
              have hrw : (e : ℝ) ^ (-(7 / 8 : ℝ)) *
                  ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ)) ^ (-(7 / 8 : ℝ)) =
                  ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ)) ^ (-(7 / 8 : ℝ)) := by
                rw [mul_comm, ← Real.mul_rpow (by linarith) he_pos_r.le]
              rw [mul_assoc _ ((e : ℝ) ^ (-(7 / 8 : ℝ))) _, hrw]
      · rw [if_neg hvalid] at hsieve ⊢
        rw [le_antisymm hsieve (abs_nonneg _), zero_mul, mul_zero]
    calc |∑ k0d ∈ R_D.divisors, _|
        ≤ ∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
            ∑ e ∈ R_D.divisors.filter (fun x => ¬ (x ≤ T1c)),
              |sieveTerm d w1 w2 M0 k0d a1d a2d e * val_D| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun _ _ =>
                  le_trans (Finset.abs_sum_le_sum_abs _ _)
                    (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)))
      _ ≤ ∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
            ∑ e ∈ R_D.divisors.filter (fun x => ¬ (x ≤ T1c)), _ :=
          Finset.sum_le_sum fun k0d hk0d => Finset.sum_le_sum fun a1d ha1d =>
            Finset.sum_le_sum fun a2d ha2d => Finset.sum_le_sum (hper2 k0d hk0d a1d ha1d a2d ha2d)
      _ ≤ ∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors,
            ∑ e ∈ R_D.divisors, _ :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => by split_ifs <;> positivity)
      _ = _ := by simp only [← Finset.mul_sum]
  rw [htrunc_eq, hcomp_eq, hdiff_split]
  have htri_sub : ∀ (X Y : ℝ), |X - Y| ≤ |X| + |Y| := fun X Y => by
    simpa [sub_eq_add_neg] using abs_add_le X (-Y)
  calc |_ - _| ≤ _ + _ := htri_sub _ _
    _ ≤ (2 * C_Q8 * C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ) +
          C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ)) *
          (∑ k0d ∈ R_D.divisors, ∑ a1d ∈ R_D.divisors, ∑ a2d ∈ R_D.divisors, ∑ e ∈ R_D.divisors,
            if Nat.Coprime a1d M0 ∧ Nat.Coprime a2d M0 ∧ e ∣ M0 then
              ((k0d : ℝ) * (a1d : ℝ) * (a2d : ℝ) * (e : ℝ)) ^ (-(7 / 8 : ℝ))
            else 0) := by
        have := add_le_add hpart1 hpart2
        linarith
    _ ≤ ((2 * C_Q8 + 1) * C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ)) *
          ((∏ p ∈ w1.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) *
           (∏ p ∈ w2.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) *
           (∏ p ∈ M0.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ))))) := by
        have hcoeff_eq :
            2 * C_Q8 * C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ) +
              C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ) =
            (2 * C_Q8 + 1) * C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) * (nuMod d M0 : ℝ) := by ring
        rw [hcoeff_eq]
        exact mul_le_mul_of_nonneg_left hdiv4_maj (by positivity)
    _ = _ := by ring

private lemma prod_primes_one_add_seven_rpow_le {n : ℕ} (hn : 1 ≤ n) :
    ∏ p ∈ n.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ))) ≤
      (7 : ℝ) ^ 24 * ∑ q ∈ n.divisors, (q : ℝ) ^ (-(1 / 4 : ℝ)) := by
  set S := n.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  set R := ∏ p ∈ S, p
  have hR_dvd_n : R ∣ n := by
    have haux : ∀ {A : Finset ℕ}, (∀ p ∈ A, p.Prime ∧ p ∣ n) → (∏ p ∈ A, p) ∣ n := by
      intro A
      induction A using Finset.cons_induction with
      | empty => intro _; exact one_dvd n
      | cons p0 A' hp0_not ih =>
        intro hA
        have hp0 : p0.Prime := (hA p0 (Finset.mem_cons_self p0 A')).1
        have hA' : ∀ r ∈ A', r.Prime := fun r hr => (hA r (Finset.mem_cons_of_mem hr)).1
        rw [Finset.prod_cons]
        exact (hp0.coprime_iff_not_dvd.mpr
          (not_dvd_prod_primes_of_notMem hA' hp0 hp0_not)).mul_dvd_of_dvd_of_dvd
          (hA p0 (Finset.mem_cons_self p0 A')).2
          (ih fun r hr => hA r (Finset.mem_cons_of_mem hr))
    exact haux fun p hp => ⟨(Nat.mem_primeFactors.mp hp).1, (Nat.mem_primeFactors.mp hp).2.1⟩
  have hdiv_sub : R.divisors ⊆ n.divisors := by
    intro q hq
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hq) hR_dvd_n, by omega⟩
  have hsum_eq := sum_divisors_prod_primes hS
    (fun p b => if b then 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)) else 1)
  simp only [Bool.false_eq_true, ↓reduceIte] at hsum_eq
  rw [← hsum_eq]
  have hsmall_prod : ∏ p ∈ S, (if p ≤ 24 then (7 : ℝ) else 1) ≤ (7 : ℝ) ^ 24 := by
    rw [← Finset.prod_filter, Finset.prod_const]
    have hcard : #(S.filter (· ≤ 24)) ≤ 24 := by
      have hsub : S.filter (· ≤ 24) ⊆ Finset.Icc 1 24 := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpS, hle⟩
        exact Finset.mem_Icc.mpr ⟨(hS p hpS).pos, hle⟩
      calc #(S.filter (· ≤ 24)) ≤ #(Finset.Icc 1 24) := Finset.card_le_card hsub
        _ = 24 := by simp
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 7) hcard
  have hper_q : ∀ q ∈ R.divisors,
      ∏ p ∈ S, (if decide (p ∣ q) then 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)) else 1) ≤
      (7 : ℝ) ^ 24 * (q : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro q hq
    have hqd : q ∣ R := Nat.dvd_of_mem_divisors hq
    have hq_rpow : (q : ℝ) ^ (-(1 / 4 : ℝ)) =
        ∏ p ∈ S, (if p ∣ q then (p : ℝ) ^ (-(1 / 4 : ℝ)) else 1) := by
      rw [cast_eq_prod_primes hS hqd,
        ← Real.finset_prod_rpow S _ (fun p _ => by split_ifs <;> positivity)]
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases hpq : p ∣ q <;> simp [hpq]
    have hloc : ∀ p ∈ S,
        (if decide (p ∣ q) then 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)) else 1) ≤
        (if p ≤ 24 then (7 : ℝ) else 1) *
          (if p ∣ q then (p : ℝ) ^ (-(1 / 4 : ℝ)) else 1) := by
      intro p hpS
      have hp : p.Prime := hS p hpS
      have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
      have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp_ge1
      by_cases hpq : p ∣ q
      · rw [decide_eq_true hpq, if_pos rfl, if_pos hpq]
        by_cases hle24 : p ≤ 24
        · rw [if_pos hle24]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hp_ge1 (by norm_num)) (by norm_num)
        · rw [if_neg hle24, one_mul]
          have hp24 : (24 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.le_of_not_le hle24)
          have h7_le : (7 : ℝ) ≤ (p : ℝ) ^ (5 / 8 : ℝ) := by
            have hpow8 : (7 : ℝ) ^ (8 : ℕ) ≤ (p : ℝ) ^ (5 : ℕ) :=
              le_trans (by norm_num : (7 : ℝ) ^ (8 : ℕ) ≤ (24 : ℝ) ^ (5 : ℕ))
                (pow_le_pow_left₀ (by norm_num) hp24 5)
            have hr := Real.rpow_le_rpow (by positivity) hpow8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
            rw [← Real.rpow_natCast (7 : ℝ) 8, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast (p : ℝ) 5, ← Real.rpow_mul hp_pos.le] at hr
            norm_num at hr
            exact hr
          calc 7 * (p : ℝ) ^ (-(7 / 8 : ℝ))
              ≤ (p : ℝ) ^ (5 / 8 : ℝ) * (p : ℝ) ^ (-(7 / 8 : ℝ)) :=
                mul_le_mul_of_nonneg_right h7_le (Real.rpow_nonneg hp_pos.le _)
            _ = (p : ℝ) ^ (-(1 / 4 : ℝ)) := by
                rw [← Real.rpow_add hp_pos]; norm_num
      · rw [decide_eq_false hpq, if_neg Bool.false_ne_true, if_neg hpq, mul_one]
        split_ifs <;> norm_num
    calc ∏ p ∈ S, (if decide (p ∣ q) then 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)) else 1)
        ≤ ∏ p ∈ S, ((if p ≤ 24 then (7 : ℝ) else 1) *
            (if p ∣ q then (p : ℝ) ^ (-(1 / 4 : ℝ)) else 1)) :=
          finset_prod_le_prod_real S _ _
            (fun p _ => by split_ifs <;> positivity) hloc
      _ = (∏ p ∈ S, (if p ≤ 24 then (7 : ℝ) else 1)) *
            (∏ p ∈ S, (if p ∣ q then (p : ℝ) ^ (-(1 / 4 : ℝ)) else 1)) :=
          Finset.prod_mul_distrib
      _ ≤ (7 : ℝ) ^ 24 * (q : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [← hq_rpow]
          exact mul_le_mul_of_nonneg_right hsmall_prod
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  calc ∑ q ∈ R.divisors, ∏ p ∈ S, (if decide (p ∣ q) then 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)) else 1)
      ≤ ∑ q ∈ R.divisors, (7 : ℝ) ^ 24 * (q : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Finset.sum_le_sum hper_q
    _ = (7 : ℝ) ^ 24 * ∑ q ∈ R.divisors, (q : ℝ) ^ (-(1 / 4 : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (7 : ℝ) ^ 24 * ∑ q ∈ n.divisors, (q : ℝ) ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hdiv_sub
            (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (by positivity)

private lemma sum_Icc_prod_primes_div_le :
    ∃ C_w : ℝ, 0 < C_w ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N,
        (∏ p ∈ n.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) / (n : ℝ) ≤
      C_w * (Real.log (N : ℝ) + 1) := by
  have hsum_q : Summable (fun q : ℕ => ((q : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)
  set C_z : ℝ := ∑' q : ℕ, ((q : ℝ) ^ (5 / 4 : ℝ))⁻¹
  have hCz_pos : 0 < C_z := by
    have h1 := hsum_q.le_tsum 1 (fun k _ => by positivity)
    push_cast at h1
    rw [Real.one_rpow, inv_one] at h1
    linarith
  refine ⟨(7 : ℝ) ^ 24 * C_z, by positivity, fun N hN => ?_⟩
  have hstep1 : ∑ n ∈ Finset.Icc 1 N,
      (∏ p ∈ n.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) / (n : ℝ) ≤
      (7 : ℝ) ^ 24 * ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ n.divisors,
        (q : ℝ) ^ (-(1 / 4 : ℝ)) / (n : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_lo : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    calc (∏ p ∈ n.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) / (n : ℝ)
        ≤ ((7 : ℝ) ^ 24 * ∑ q ∈ n.divisors, (q : ℝ) ^ (-(1 / 4 : ℝ))) / (n : ℝ) :=
          div_le_div_of_nonneg_right (prod_primes_one_add_seven_rpow_le hn_lo) (Nat.cast_nonneg n)
      _ = (7 : ℝ) ^ 24 * ∑ q ∈ n.divisors, (q : ℝ) ^ (-(1 / 4 : ℝ)) / (n : ℝ) := by
          rw [mul_div_assoc, Finset.sum_div]
  set Sig := (Finset.Icc 1 N).sigma (fun n => n.divisors)
  let φ : Sigma (fun _ : ℕ => ℕ) → ℕ × ℕ := fun s => (s.2, s.1 / s.2)
  have hinj : Set.InjOn φ (Sig : Set (Sigma fun _ : ℕ => ℕ)) := by
    rintro ⟨n1, q1⟩ h1 ⟨n2, q2⟩ h2 heq
    dsimp [φ] at heq
    injection heq with hq hdiv
    subst hq
    rw [Finset.mem_coe, Finset.mem_sigma] at h1 h2
    have hn1 : q1 * (n1 / q1) = n1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h1.2)
    have hn2 : q1 * (n2 / q1) = n2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h2.2)
    have hneq : n1 = n2 := by rw [← hn1, hdiv, hn2]
    subst hneq; rfl
  have hmaps : Sig.image φ ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    intro p hp
    obtain ⟨⟨n, q⟩, hs, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_sigma] at hs
    rcases Finset.mem_Icc.mp hs.1 with ⟨hn_lo, hn_hi⟩
    have hqd : q ∣ n := Nat.dvd_of_mem_divisors hs.2
    have hq_lo : 1 ≤ q := Nat.pos_of_dvd_of_pos hqd hn_lo
    have hq_hi : q ≤ N := le_trans (Nat.le_of_dvd hn_lo hqd) hn_hi
    have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqd
    have hm_lo : 1 ≤ n / q := pos_of_mul_eq_pos hmul hn_lo
    have hm_hi : n / q ≤ N := le_trans (Nat.div_le_self n q) hn_hi
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq_lo, hq_hi⟩,
      Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩⟩
  have hrew : ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ n.divisors, (q : ℝ) ^ (-(1 / 4 : ℝ)) / (n : ℝ) =
      ∑ s ∈ Sig, (((φ s).1 : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ((1 : ℝ) / ((φ s).2 : ℝ)) := by
    rw [← Finset.sum_sigma (Finset.Icc 1 N) (fun n => n.divisors)
      (fun s => (s.2 : ℝ) ^ (-(1 / 4 : ℝ)) / (s.1 : ℝ))]
    refine Finset.sum_congr rfl fun ⟨n, q⟩ hs => ?_
    rw [Finset.mem_sigma] at hs
    have hn_lo : 1 ≤ n := (Finset.mem_Icc.mp hs.1).1
    have hqd : q ∣ n := Nat.dvd_of_mem_divisors hs.2
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.pos_of_dvd_of_pos hqd hn_lo)
    have hmul : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hqd).symm
    dsimp [φ]
    rw [hmul, ← div_div, div_eq_mul_inv ((q : ℝ) ^ (-(1 / 4 : ℝ))),
      ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hq_pos, ← Real.rpow_neg hq_pos.le]
    norm_num; ring
  have hbox_le : ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      ((p.1 : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ((1 : ℝ) / (p.2 : ℝ)) ≤
      C_z * (Real.log (N : ℝ) + 1) := by
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : ∑ q ∈ Finset.Icc 1 N, ((q : ℝ) ^ (5 / 4 : ℝ))⁻¹ ≤ C_z :=
      hsum_q.sum_le_tsum _ (fun _ _ => by positivity)
    have h2 : ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ≤ Real.log (N : ℝ) + 1 := by
      have hm := sum_inv_Icc_le_log N
      rwa [max_eq_left (by exact_mod_cast hN)] at hm
    exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => by positivity) hCz_pos.le
  calc ∑ n ∈ Finset.Icc 1 N,
          (∏ p ∈ n.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) / (n : ℝ)
      ≤ (7 : ℝ) ^ 24 * ∑ n ∈ Finset.Icc 1 N, ∑ q ∈ n.divisors,
          (q : ℝ) ^ (-(1 / 4 : ℝ)) / (n : ℝ) := hstep1
    _ = (7 : ℝ) ^ 24 * ∑ p ∈ Sig.image φ,
          ((p.1 : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ((1 : ℝ) / (p.2 : ℝ)) := by
        rw [hrew, Finset.sum_image hinj]
    _ ≤ (7 : ℝ) ^ 24 * ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          ((p.1 : ℝ) ^ (5 / 4 : ℝ))⁻¹ * ((1 : ℝ) / (p.2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity))
          (by positivity)
    _ ≤ (7 : ℝ) ^ 24 * (C_z * (Real.log (N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hbox_le (by positivity)
    _ = ((7 : ℝ) ^ 24 * C_z) * (Real.log (N : ℝ) + 1) := by ring

private lemma sum_Icc_nuMod_prod_primes_div_le {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ M0 ∈ Finset.Icc 1 N,
        (nuMod d M0 : ℝ) *
          (∏ p ∈ M0.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) / (M0 : ℝ) ≤
      C_M * (Real.log (N : ℝ) + 1) := by
  have hd_ne : d ≠ 0 := fun h0 => hd (h0 ▸ IsSquare.zero)
  set C_sub : ℝ := (((4 * d.natAbs) ^ (4 * d.natAbs) : ℕ) : ℝ)
  have hCsub_pos : 0 < C_sub := by
    have : 1 ≤ 4 * d.natAbs := by have := Int.natAbs_pos.mpr hd_ne; omega
    dsimp [C_sub]; exact_mod_cast Nat.pow_pos this
  obtain ⟨C_r, hCr_pos, hsum_r⟩ := sum_nuMod_rpow_neg_le hd (α := 5 / 4) (by norm_num)
  obtain ⟨C_nl, hCnl_pos, hsum_nl⟩ := sum_nuMod_div_le_log hd
  refine ⟨(7 : ℝ) ^ 24 * C_sub * C_r * C_nl, by positivity, fun N hN => ?_⟩
  have hstep1 : ∑ M0 ∈ Finset.Icc 1 N,
      (nuMod d M0 : ℝ) *
        (∏ p ∈ M0.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) / (M0 : ℝ) ≤
      (7 : ℝ) ^ 24 * ∑ M0 ∈ Finset.Icc 1 N, ∑ q ∈ M0.divisors,
        (nuMod d M0 : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ)) / (M0 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun M0 hM0 => ?_
    have hM_lo : 1 ≤ M0 := (Finset.mem_Icc.mp hM0).1
    calc (nuMod d M0 : ℝ) *
            (∏ p ∈ M0.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) / (M0 : ℝ)
        ≤ (nuMod d M0 : ℝ) *
            ((7 : ℝ) ^ 24 * ∑ q ∈ M0.divisors, (q : ℝ) ^ (-(1 / 4 : ℝ))) / (M0 : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (prod_primes_one_add_seven_rpow_le hM_lo)
              (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)
      _ = (7 : ℝ) ^ 24 * ∑ q ∈ M0.divisors,
            (nuMod d M0 : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ)) / (M0 : ℝ) := by
          have hpull : (nuMod d M0 : ℝ) *
              ((7 : ℝ) ^ 24 * ∑ q ∈ M0.divisors, (q : ℝ) ^ (-(1 / 4 : ℝ))) / (M0 : ℝ) =
              ((nuMod d M0 : ℝ) * (7 : ℝ) ^ 24 / (M0 : ℝ)) *
                ∑ q ∈ M0.divisors, (q : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
          rw [hpull, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by ring
  set Sig := (Finset.Icc 1 N).sigma (fun n => n.divisors)
  let φ : Sigma (fun _ : ℕ => ℕ) → ℕ × ℕ := fun s => (s.2, s.1 / s.2)
  have hinj : Set.InjOn φ (Sig : Set (Sigma fun _ : ℕ => ℕ)) := by
    rintro ⟨n1, q1⟩ h1 ⟨n2, q2⟩ h2 heq
    dsimp [φ] at heq
    injection heq with hq hdiv
    subst hq
    rw [Finset.mem_coe, Finset.mem_sigma] at h1 h2
    have hn1 : q1 * (n1 / q1) = n1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h1.2)
    have hn2 : q1 * (n2 / q1) = n2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h2.2)
    have hneq : n1 = n2 := by rw [← hn1, hdiv, hn2]
    subst hneq; rfl
  have hmaps : Sig.image φ ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    intro p hp
    obtain ⟨⟨n, q⟩, hs, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_sigma] at hs
    rcases Finset.mem_Icc.mp hs.1 with ⟨hn_lo, hn_hi⟩
    have hqd : q ∣ n := Nat.dvd_of_mem_divisors hs.2
    have hq_lo : 1 ≤ q := Nat.pos_of_dvd_of_pos hqd hn_lo
    have hq_hi : q ≤ N := le_trans (Nat.le_of_dvd hn_lo hqd) hn_hi
    have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqd
    have hm_lo : 1 ≤ n / q := pos_of_mul_eq_pos hmul hn_lo
    have hm_hi : n / q ≤ N := le_trans (Nat.div_le_self n q) hn_hi
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq_lo, hq_hi⟩,
      Finset.mem_Icc.mpr ⟨hm_lo, hm_hi⟩⟩
  have hpt : ∀ s ∈ Sig,
      (nuMod d s.1 : ℝ) * (s.2 : ℝ) ^ (-(1 / 4 : ℝ)) / (s.1 : ℝ) ≤
      C_sub * ((nuMod d (φ s).1 : ℝ) * ((φ s).1 : ℝ) ^ (-(5 / 4 : ℝ))) *
        ((nuMod d (φ s).2 : ℝ) / ((φ s).2 : ℝ)) := by
    rintro ⟨M0, q⟩ hs
    rw [Finset.mem_sigma] at hs
    have hM_lo : 1 ≤ M0 := (Finset.mem_Icc.mp hs.1).1
    have hqd : q ∣ M0 := Nat.dvd_of_mem_divisors hs.2
    set m := M0 / q
    have hmul : q * m = M0 := Nat.mul_div_cancel' hqd
    have hq_pos : 1 ≤ q := Nat.pos_of_dvd_of_pos hqd hM_lo
    have hm_pos : 1 ≤ m := pos_of_mul_eq_pos hmul hM_lo
    have hnu_le : (nuMod d M0 : ℝ) ≤ C_sub * (nuMod d q : ℝ) * (nuMod d m : ℝ) := by
      dsimp [C_sub]; rw [← hmul]
      exact_mod_cast nuMod_mul_le hd_ne hq_pos hm_pos
    have hq_r : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hM_cast : (M0 : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hmul.symm
    have hqrpow : (q : ℝ) ^ (-(1 / 4 : ℝ)) / (q : ℝ) = (q : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (q : ℝ), ← Real.rpow_add hq_r]; norm_num
    dsimp [φ]
    change (nuMod d M0 : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ)) / (M0 : ℝ) ≤
      C_sub * ((nuMod d q : ℝ) * (q : ℝ) ^ (-(5 / 4 : ℝ))) * ((nuMod d m : ℝ) / (m : ℝ))
    rw [hM_cast]
    calc (nuMod d M0 : ℝ) * (q : ℝ) ^ (-(1 / 4 : ℝ)) / ((q : ℝ) * (m : ℝ))
        ≤ (C_sub * (nuMod d q : ℝ) * (nuMod d m : ℝ)) *
            (q : ℝ) ^ (-(1 / 4 : ℝ)) / ((q : ℝ) * (m : ℝ)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnu_le (Real.rpow_nonneg hq_r.le _))
            (by positivity)
      _ = C_sub * ((nuMod d q : ℝ) * ((q : ℝ) ^ (-(1 / 4 : ℝ)) / (q : ℝ))) *
            ((nuMod d m : ℝ) / (m : ℝ)) := by ring
      _ = C_sub * ((nuMod d q : ℝ) * (q : ℝ) ^ (-(5 / 4 : ℝ))) *
            ((nuMod d m : ℝ) / (m : ℝ)) := by rw [hqrpow]
  have hbox_le : ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
      C_sub * ((nuMod d p.1 : ℝ) * (p.1 : ℝ) ^ (-(5 / 4 : ℝ))) *
        ((nuMod d p.2 : ℝ) / (p.2 : ℝ)) ≤
      C_sub * C_r * (C_nl * (Real.log (N : ℝ) + 1)) := by
    rw [Finset.sum_product]
    have hrew_p : ∀ (a b : ℕ),
        C_sub * ((nuMod d a : ℝ) * (a : ℝ) ^ (-(5 / 4 : ℝ))) * ((nuMod d b : ℝ) / (b : ℝ)) =
        (C_sub * ((nuMod d a : ℝ) * (a : ℝ) ^ (-(5 / 4 : ℝ)))) * ((nuMod d b : ℝ) / (b : ℝ)) :=
      fun _ _ => rfl
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    have h1 : ∑ q ∈ Finset.Icc 1 N, (nuMod d q : ℝ) * (q : ℝ) ^ (-(5 / 4 : ℝ)) ≤ C_r :=
      hsum_r N
    have h2 : ∑ m ∈ Finset.Icc 1 N, (nuMod d m : ℝ) / (m : ℝ) ≤
        C_nl * (Real.log (N : ℝ) + 1) := by
      have hm := hsum_nl N
      rwa [max_eq_left (by exact_mod_cast hN)] at hm
    have h1' : C_sub * ∑ q ∈ Finset.Icc 1 N, (nuMod d q : ℝ) * (q : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        C_sub * C_r := mul_le_mul_of_nonneg_left h1 hCsub_pos.le
    exact mul_le_mul h1' h2 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
  calc ∑ M0 ∈ Finset.Icc 1 N,
          (nuMod d M0 : ℝ) *
            (∏ p ∈ M0.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) / (M0 : ℝ)
      ≤ (7 : ℝ) ^ 24 * ∑ s ∈ Sig,
          (nuMod d s.1 : ℝ) * (s.2 : ℝ) ^ (-(1 / 4 : ℝ)) / (s.1 : ℝ) := by
        rw [Finset.sum_sigma]; exact hstep1
    _ ≤ (7 : ℝ) ^ 24 * ∑ s ∈ Sig,
          C_sub * ((nuMod d (φ s).1 : ℝ) * ((φ s).1 : ℝ) ^ (-(5 / 4 : ℝ))) *
            ((nuMod d (φ s).2 : ℝ) / ((φ s).2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = (7 : ℝ) ^ 24 * ∑ p ∈ Sig.image φ,
          C_sub * ((nuMod d p.1 : ℝ) * (p.1 : ℝ) ^ (-(5 / 4 : ℝ))) *
            ((nuMod d p.2 : ℝ) / (p.2 : ℝ)) := by
        rw [Finset.sum_image hinj]
    _ ≤ (7 : ℝ) ^ 24 * ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
          C_sub * ((nuMod d p.1 : ℝ) * (p.1 : ℝ) ^ (-(5 / 4 : ℝ))) *
            ((nuMod d p.2 : ℝ) / (p.2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity))
          (by positivity)
    _ ≤ (7 : ℝ) ^ 24 * (C_sub * C_r * (C_nl * (Real.log (N : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hbox_le (by positivity)
    _ = ((7 : ℝ) ^ 24 * C_sub * C_r * C_nl) * (Real.log (N : ℝ) + 1) := by ring

private lemma abs_trunc_cone_sub_completed_cone_le {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ (k : Fin 3) (B : ℝ), 16 ≤ B →
      |∑ o ∈ outerPolytopeFinset B (shaveT3 B),
        ((B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
          volume.real (Cone3DGood k d (decide (0 < o.2.2)) (cuspW B) (sliverT2 B)) *
          ((∑ k0 ∈ Finset.Icc 1 (sieveT0 B),
              ∑ a1 ∈ Finset.Icc 1 (sieveT1a B),
                ∑ a2 ∈ Finset.Icc 1 (sieveT1b B),
                  ∑ e ∈ o.2.2.natAbs.divisors.filter (· ≤ sieveT1c B),
                    sieveTerm d o.1.natAbs o.2.1.natAbs o.2.2.natAbs k0 a1 a2 e) -
            baseSieveConst d * normSieveWeight d o.1.natAbs o.2.1.natAbs o.2.2.natAbs))| ≤
      C_tail * B := by
  have hd_ne : d ≠ 0 := fun h0 => hd (h0 ▸ IsSquare.zero)
  set C_sub : ℝ := (((4 * d.natAbs) ^ (4 * d.natAbs) : ℕ) : ℝ)
  have hCsub_pos : 0 < C_sub := by
    have : 1 ≤ 4 * d.natAbs := by have := Int.natAbs_pos.mpr hd_ne; omega
    dsimp [C_sub]; exact_mod_cast Nat.pow_pos this
  set C_Q8 : ℝ := ∑' Qc : ℕ,
    if Squarefree Qc then copQcAbsSum d Qc * (Qc : ℝ) ^ (1 / 8 : ℝ) else 0
  have hCQ8_nn : 0 ≤ C_Q8 := tsum_nonneg fun Qc => by
    split_ifs
    · exact mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · exact le_rfl
  obtain ⟨C_w, hCw_pos, hsum_w⟩ := sum_Icc_prod_primes_div_le
  obtain ⟨C_M, hCM_pos, hsum_M⟩ := sum_Icc_nuMod_prod_primes_div_le hd
  have htau_pos : 0 < tauInfty d := tauInfty_pos hd_ne
  refine ⟨32 * tauInfty d * (2 * C_Q8 + 1) * C_sub * C_w ^ 2 * C_M, by positivity,
    fun k B hB => ?_⟩
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hL2 : 2 < Real.log B := hcut.1
  have hT3_ge1 : 1 ≤ shaveT3 B := hcut.2.2.2.2.1
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  set T0 : ℕ := sieveT0 B
  set T1a : ℕ := sieveT1a B
  set T1b : ℕ := sieveT1b B
  set T1c : ℕ := sieveT1c B
  have hT0_pos : 1 ≤ T0 := hcut.2.2.2.2.2.2.1
  have hT0_lo : L ^ (400 : ℕ) / 2 ≤ (T0 : ℝ) := hcut.2.2.2.2.2.2.2.1
  have hT1_pos : 1 ≤ sieveT1 B := hcut.2.2.2.2.2.2.2.2.2.1
  have hT0_1a : T0 ≤ T1a := by
    dsimp [T1a]; unfold sieveT1a
    calc T0 = 1 * (T0 * 1) := by ring
      _ ≤ sieveT1 B * (T0 * T0) :=
          Nat.mul_le_mul hT1_pos (Nat.mul_le_mul_left T0 hT0_pos)
      _ = sieveT1 B * T0 ^ 2 := by ring
  have hT0_1b : T0 ≤ T1b := by
    dsimp [T1b]; unfold sieveT1b
    calc T0 = 1 * (T0 * 1) := by ring
      _ ≤ (sieveT1 B) ^ 2 * (T0 * T0 ^ 3) :=
          Nat.mul_le_mul (Nat.pow_pos hT1_pos) (Nat.mul_le_mul_left T0 (Nat.pow_pos hT0_pos))
      _ = (sieveT1 B) ^ 2 * T0 ^ 4 := by ring
  have hT0_1c : T0 ≤ T1c := by
    dsimp [T1c]; unfold sieveT1c
    exact Nat.le_mul_of_pos_left T0 (Nat.pow_pos hT1_pos)
  have hT0_rpow_le : (T0 : ℝ) ^ (-(1 / 8 : ℝ)) ≤ 2 * (L ^ (50 : ℕ))⁻¹ := by
    have hT0_r : (0 : ℝ) < (T0 : ℝ) := by exact_mod_cast hT0_pos
    have hlo_pos : (0 : ℝ) < L ^ (400 : ℕ) / 2 := by positivity
    have hr := Real.rpow_le_rpow hlo_pos.le hT0_lo (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have h1 : (L ^ (400 : ℕ) / 2) ^ (1 / 8 : ℝ) = (2 : ℝ) ^ (-(1 / 8 : ℝ)) * L ^ (50 : ℕ) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
        ← Real.rpow_natCast L 400, ← Real.rpow_mul hL_pos.le,
        Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
      have hexp : ((400 : ℕ) : ℝ) * (1 / 8 : ℝ) = ((50 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    have h2_ge : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ)) := by
      have : (2 : ℝ) ^ (-(1 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rwa [Real.rpow_neg_one, ← one_div] at this
    have hge : (1 / 2 : ℝ) * L ^ (50 : ℕ) ≤ (T0 : ℝ) ^ (1 / 8 : ℝ) := by
      rw [h1] at hr
      exact le_trans (mul_le_mul_of_nonneg_right h2_ge (by positivity)) hr
    rw [Real.rpow_neg hT0_r.le]
    calc ((T0 : ℝ) ^ (1 / 8 : ℝ))⁻¹
        ≤ ((1 / 2 : ℝ) * L ^ (50 : ℕ))⁻¹ :=
          inv_anti₀ (by positivity) hge
      _ = 2 * (L ^ (50 : ℕ))⁻¹ := by rw [mul_inv]; norm_num
  -- Cone3DGood volume ≤ tauInfty d
  have hvol_good_le : ∀ posSign : Bool,
      volume.real (Cone3DGood k d posSign (cuspW B) (sliverT2 B)) ≤ tauInfty d := by
    intro posSign
    obtain ⟨ht, hf, hsum_v⟩ := volume_cone3D_sum_signs k hd_ne
    have hsub : Cone3DGood k d posSign (cuspW B) (sliverT2 B) ⊆ Cone3D k d posSign :=
      fun _ hz => hz.1
    cases posSign
    · have h1 : volume.real (Cone3DGood k d false (cuspW B) (sliverT2 B)) ≤
          volume.real (Cone3D k d false) :=
        MeasureTheory.measureReal_mono hsub hf.ne
      have h2 : 0 ≤ volume.real (Cone3D k d true) := MeasureTheory.measureReal_nonneg
      linarith
    · have h1 : volume.real (Cone3DGood k d true (cuspW B) (sliverT2 B)) ≤
          volume.real (Cone3D k d true) :=
        MeasureTheory.measureReal_mono hsub ht.ne
      have h2 : 0 ≤ volume.real (Cone3D k d false) := MeasureTheory.measureReal_nonneg
      linarith
  set NB : ℕ := ⌊B⌋₊
  have hNB_pos : 1 ≤ NB := Nat.le_floor (by exact_mod_cast hB1)
  have hlog_NB : Real.log (NB : ℝ) + 1 ≤ 2 * L := by
    have hle : Real.log (NB : ℝ) ≤ L :=
      Real.log_le_log (by exact_mod_cast hNB_pos) (Nat.floor_le hB_pos.le)
    linarith
  let fw : ℕ → ℝ := fun n =>
    (∏ p ∈ n.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) / (n : ℝ)
  let fM : ℕ → ℝ := fun M0 =>
    (nuMod d M0 : ℝ) *
      (∏ p ∈ M0.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) / (M0 : ℝ)
  let signedBox : Finset (ℕ × ℕ × ℕ × Fin 2) :=
    Finset.Icc 1 NB ×ˢ (Finset.Icc 1 NB ×ˢ (Finset.Icc 1 NB ×ˢ Finset.univ))
  let toSigned : ℤ × ℤ × ℤ → ℕ × ℕ × ℕ × Fin 2 := fun o =>
    (o.1.natAbs, o.2.1.natAbs, o.2.2.natAbs, if 0 < o.2.2 then 0 else 1)
  have hinj : Set.InjOn toSigned (outerPolytopeFinset B (shaveT3 B) : Set (ℤ × ℤ × ℤ)) := by
    rintro ⟨w1a, w2a, m0a⟩ ha ⟨w1b, w2b, m0b⟩ hb heq
    rw [Finset.mem_coe, mem_outerPolytopeFinset hB1 hT3_ge1] at ha hb
    dsimp [toSigned] at heq
    injection heq with h1 h23; injection h23 with h2 h34; injection h34 with h3 h4
    have hw1_eq : w1a = w1b := by
      have : (w1a.natAbs : ℤ) = (w1b.natAbs : ℤ) := congr_arg Nat.cast h1
      rwa [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos ha.1.1, abs_of_pos hb.1.1] at this
    have hw2_eq : w2a = w2b := by
      have : (w2a.natAbs : ℤ) = (w2b.natAbs : ℤ) := congr_arg Nat.cast h2
      rwa [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos ha.1.2.1, abs_of_pos hb.1.2.1] at this
    have hm0_eq : m0a = m0b := by
      have habs : |m0a| = |m0b| := by
        have : (m0a.natAbs : ℤ) = (m0b.natAbs : ℤ) := congr_arg Nat.cast h3
        rwa [Int.natCast_natAbs, Int.natCast_natAbs] at this
      by_cases hpa : 0 < m0a
      · rw [if_pos hpa] at h4
        have hpb : 0 < m0b := by by_contra hnb; rw [if_neg hnb] at h4; exact Fin.zero_ne_one h4
        rw [abs_of_pos hpa, abs_of_pos hpb] at habs; exact habs
      · rw [if_neg hpa] at h4
        have hnb : ¬ 0 < m0b := fun hpb => by rw [if_pos hpb] at h4; exact Fin.zero_ne_one h4.symm
        rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpa) ha.1.2.2.1),
          abs_of_neg (lt_of_le_of_ne (not_lt.mp hnb) hb.1.2.2.1)] at habs; linarith
    subst hw1_eq; subst hw2_eq; subst hm0_eq; rfl
  have hmaps : (outerPolytopeFinset B (shaveT3 B)).image toSigned ⊆ signedBox := by
    intro q hq
    obtain ⟨o, ho_mem, rfl⟩ := Finset.mem_image.mp hq
    have ho := (mem_outerPolytopeFinset hB1 hT3_ge1).mp ho_mem
    obtain ⟨hw1, hw1_hi, hw2, hw2_hi, hm0_lo, hm0_hi⟩ := outerPolytope_coord_bounds hB1 hT3_ge1 ho
    have hfl_eq : (⌊B⌋ : ℤ) = (NB : ℤ) := (Int.natCast_floor_eq_floor hB_pos.le).symm
    rw [hfl_eq] at hw1_hi hw2_hi hm0_lo hm0_hi
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (by omega), ?_⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (by omega), ?_⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr ho.1.2.2.1, ?_⟩,
          Finset.mem_univ _⟩⟩⟩
    · have : (o.1.natAbs : ℤ) ≤ (NB : ℤ) := by rw [Int.natCast_natAbs, abs_of_pos hw1]; exact hw1_hi
      exact_mod_cast this
    · have : (o.2.1.natAbs : ℤ) ≤ (NB : ℤ) := by rw [Int.natCast_natAbs, abs_of_pos hw2]; exact hw2_hi
      exact_mod_cast this
    · have : (o.2.2.natAbs : ℤ) ≤ (NB : ℤ) := by rw [Int.natCast_natAbs, abs_le]; exact ⟨by omega, hm0_hi⟩
      exact_mod_cast this
  set coeff := 2 * B * tauInfty d * (2 * C_Q8 + 1) * C_sub * (L ^ (50 : ℕ))⁻¹
  have hper_o : ∀ o ∈ outerPolytopeFinset B (shaveT3 B),
      |(B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
        volume.real (Cone3DGood k d (decide (0 < o.2.2)) (cuspW B) (sliverT2 B)) *
        ((∑ k0 ∈ Finset.Icc 1 T0, ∑ a1 ∈ Finset.Icc 1 T1a, ∑ a2 ∈ Finset.Icc 1 T1b,
            ∑ e ∈ o.2.2.natAbs.divisors.filter (· ≤ T1c),
              sieveTerm d o.1.natAbs o.2.1.natAbs o.2.2.natAbs k0 a1 a2 e) -
          baseSieveConst d * normSieveWeight d o.1.natAbs o.2.1.natAbs o.2.2.natAbs)| ≤
      coeff * (fw (toSigned o).1 * fw (toSigned o).2.1 * fM (toSigned o).2.2.1) := by
    intro o ho_mem
    have ho := (mem_outerPolytopeFinset hB1 hT3_ge1).mp ho_mem
    rcases ho.1 with ⟨hw1_pos, hw2_pos, hm0_ne, hcop12, hcopM⟩
    rw [Int.natAbs_mul] at hcopM
    have hw1_n : 1 ≤ o.1.natAbs := Int.natAbs_pos.mpr (by omega)
    have hw2_n : 1 ≤ o.2.1.natAbs := Int.natAbs_pos.mpr (by omega)
    have hM0_n : 1 ≤ o.2.2.natAbs := Int.natAbs_pos.mpr hm0_ne
    have hw1_c : ((o.1.natAbs : ℕ) : ℝ) = (o.1 : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hw1_pos]
    have hw2_c : ((o.2.1.natAbs : ℕ) : ℝ) = (o.2.1 : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hw2_pos]
    have hsieve_o := abs_trunc_sieve_sub_completed_per_outer_le hd_ne hw1_n hw2_n hM0_n
      hcop12 hcopM hT0_pos hT0_1a hT0_1b hT0_1c
    rw [abs_mul, abs_mul,
      abs_of_nonneg (by rw [← hw1_c, ← hw2_c]; positivity),
      abs_of_nonneg MeasureTheory.measureReal_nonneg]
    calc (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
            volume.real (Cone3DGood k d (decide (0 < o.2.2)) (cuspW B) (sliverT2 B)) *
            |_ - _|
        ≤ (B / ((o.1.natAbs : ℝ) * (o.2.1.natAbs : ℝ) * (o.2.2.natAbs : ℝ))) *
            tauInfty d *
            ((2 * C_Q8 + 1) * C_sub * (2 * (L ^ (50 : ℕ))⁻¹) * (nuMod d o.2.2.natAbs : ℝ) *
              (∏ p ∈ o.1.natAbs.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) *
              (∏ p ∈ o.2.1.natAbs.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ)))) *
              (∏ p ∈ o.2.2.natAbs.primeFactors, (1 + 7 * (p : ℝ) ^ (-(7 / 8 : ℝ))))) := by
          rw [← hw1_c, ← hw2_c]
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left (hvol_good_le _) (by positivity))
            (le_trans hsieve_o ?_) (abs_nonneg _) (by positivity)
          have hT_step : (2 * C_Q8 + 1) * C_sub * (T0 : ℝ) ^ (-(1 / 8 : ℝ)) ≤
              (2 * C_Q8 + 1) * C_sub * (2 * (L ^ (50 : ℕ))⁻¹) :=
            mul_le_mul_of_nonneg_left hT0_rpow_le (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hT_step (Nat.cast_nonneg _))
                (Finset.prod_nonneg fun _ _ => by positivity))
              (Finset.prod_nonneg fun _ _ => by positivity))
            (Finset.prod_nonneg fun _ _ => by positivity)
      _ = coeff * (fw (toSigned o).1 * fw (toSigned o).2.1 * fM (toSigned o).2.2.1) := by
          dsimp [coeff, fw, fM, toSigned]; ring
  have hbox_sum : ∑ q ∈ signedBox, (fw q.1 * fw q.2.1 * fM q.2.2.1) ≤
      2 * (C_w * (2 * L)) * (C_w * (2 * L)) * (C_M * (2 * L)) := by
    dsimp [signedBox]
    simp only [Finset.sum_product, Fin.sum_univ_two, ← two_mul]
    have h2 : ∀ (a b c : ℕ), 2 * (fw a * fw b * fM c) = ((2 * fw a) * fw b) * fM c :=
      fun _ _ _ => by ring
    simp_rw [h2]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    have hsw : ∑ n ∈ Finset.Icc 1 NB, fw n ≤ C_w * (2 * L) :=
      le_trans (hsum_w NB hNB_pos) (mul_le_mul_of_nonneg_left hlog_NB hCw_pos.le)
    have hsM : ∑ n ∈ Finset.Icc 1 NB, fM n ≤ C_M * (2 * L) :=
      le_trans (hsum_M NB hNB_pos) (mul_le_mul_of_nonneg_left hlog_NB hCM_pos.le)
    have hnn_w : 0 ≤ ∑ n ∈ Finset.Icc 1 NB, fw n :=
      Finset.sum_nonneg fun _ _ => by dsimp [fw]; positivity
    have hnn_M : 0 ≤ ∑ n ∈ Finset.Icc 1 NB, fM n :=
      Finset.sum_nonneg fun _ _ => by dsimp [fM]; positivity
    have p1 : 2 * ∑ n ∈ Finset.Icc 1 NB, fw n ≤ 2 * (C_w * (2 * L)) :=
      mul_le_mul_of_nonneg_left hsw zero_le_two
    have p2 := mul_le_mul p1 hsw hnn_w (by positivity)
    exact mul_le_mul p2 hsM hnn_M (by positivity)
  have hL_pow_le : L ^ (3 : ℕ) * (L ^ (50 : ℕ))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by linarith : 1 ≤ L) (by omega)
  calc |∑ o ∈ outerPolytopeFinset B (shaveT3 B), _|
      ≤ ∑ o ∈ outerPolytopeFinset B (shaveT3 B), |_ * _ * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ o ∈ outerPolytopeFinset B (shaveT3 B),
          coeff * (fw (toSigned o).1 * fw (toSigned o).2.1 * fM (toSigned o).2.2.1) :=
        Finset.sum_le_sum hper_o
    _ = coeff * ∑ q ∈ (outerPolytopeFinset B (shaveT3 B)).image toSigned,
          (fw q.1 * fw q.2.1 * fM q.2.2.1) := by
        rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ coeff * ∑ q ∈ signedBox, (fw q.1 * fw q.2.1 * fM q.2.2.1) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hmaps
            (fun _ _ _ => by dsimp [fw, fM]; positivity))
          (by dsimp [coeff]; positivity)
    _ ≤ coeff * (2 * (C_w * (2 * L)) * (C_w * (2 * L)) * (C_M * (2 * L))) :=
        mul_le_mul_of_nonneg_left hbox_sum (by dsimp [coeff]; positivity)
    _ = (32 * tauInfty d * (2 * C_Q8 + 1) * C_sub * C_w ^ 2 * C_M * B) *
          (L ^ (3 : ℕ) * (L ^ (50 : ℕ))⁻¹) := by
        dsimp [coeff]; ring
    _ ≤ (32 * tauInfty d * (2 * C_Q8 + 1) * C_sub * C_w ^ 2 * C_M * B) * 1 :=
        mul_le_mul_of_nonneg_left hL_pow_le (by positivity)
    _ = 32 * tauInfty d * (2 * C_Q8 + 1) * C_sub * C_w ^ 2 * C_M * B := mul_one _

private lemma volume_cone3D_sub_cone3DGood (k : Fin 3) {d : ℤ} (hd : d ≠ 0)
    (posSign : Bool) (W T2 : ℝ) :
    volume.real (Cone3D k d posSign) - volume.real (Cone3DGood k d posSign W T2) =
      volume.real (Cone3DBad k d posSign W T2) := by
  obtain ⟨ht, hf, _⟩ := volume_cone3D_sum_signs k hd
  have hfin : volume (Cone3D k d posSign) < ⊤ := by cases posSign; exact hf; exact ht
  have hsub : Cone3DBad k d posSign W T2 ⊆ Cone3D k d posSign := fun _ hz => hz.1
  have hunion : Cone3DGood k d posSign W T2 ∪ Cone3DBad k d posSign W T2 =
      Cone3D k d posSign := Set.diff_union_of_subset hsub
  have hdisj : Disjoint (Cone3DGood k d posSign W T2) (Cone3DBad k d posSign W T2) :=
    Set.disjoint_sdiff_left
  have hgood_fin : volume (Cone3DGood k d posSign W T2) < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono Set.diff_subset) hfin
  have hbad_fin : volume (Cone3DBad k d posSign W T2) < ⊤ :=
    lt_of_le_of_lt (MeasureTheory.measure_mono hsub) hfin
  have hadd := MeasureTheory.measureReal_union hdisj (measurableSet_Cone3DBad k d posSign W T2)
    hgood_fin.ne hbad_fin.ne
  rw [hunion] at hadd
  linarith

private lemma abs_cone3DGood_sub_cone3D_le {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C_cone : ℝ, 0 < C_cone ∧ ∀ (k : Fin 3) (B : ℝ), 16 ≤ B →
      |∑ o ∈ outerPolytopeFinset B (shaveT3 B),
        ((B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
          (volume.real (Cone3DGood k d (decide (0 < o.2.2)) (cuspW B) (sliverT2 B)) -
            volume.real (Cone3D k d (decide (0 < o.2.2)))) *
          (baseSieveConst d * normSieveWeight d o.1.natAbs o.2.1.natAbs o.2.2.natAbs))| ≤
      C_cone * B := by
  have hd_ne : d ≠ 0 := fun h0 => hd (h0 ▸ IsSquare.zero)
  obtain ⟨C_bad, hCbad_pos, hbad_le⟩ := volume_cone3DBad_le hd_ne
  obtain ⟨C_opoly, hCopoly_pos, hopoly_le⟩ := sum_outerPolytope_nuMod_div_le hd
  set C_norm : ℝ := ((12 * d.natAbs) ^ (4 * d.natAbs) : ℝ)
  have hCnorm_pos : 0 < C_norm := by
    have : 1 ≤ 12 * d.natAbs := by have := Int.natAbs_pos.mpr hd_ne; omega
    dsimp [C_norm]; positivity
  have hbase_pos : 0 < baseSieveConst d := baseSieveConst_pos d
  refine ⟨2 * C_bad * baseSieveConst d * C_norm * C_opoly, by positivity, fun k B hB => ?_⟩
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hL2 : 2 < Real.log B := hcut.1
  have hW_ge1 : 1 ≤ cuspW B := hcut.2.1
  have hT2_ge1 : 1 ≤ sliverT2 B := hcut.2.2.1
  have hT3_ge1 : 1 ≤ shaveT3 B := hcut.2.2.2.2.1
  set L : ℝ := Real.log B
  have hL_pos : 0 < L := by linarith
  have hWT_rpow : (cuspW B) ^ (-(1 / 8 : ℝ)) + (sliverT2 B) ^ (-(1 / 8 : ℝ)) =
      2 * (L ^ (50 : ℕ))⁻¹ := by
    have hr : (L ^ (400 : ℕ)) ^ (-(1 / 8 : ℝ)) = (L ^ (50 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast L 400, ← Real.rpow_mul hL_pos.le]
      have hexp : ((400 : ℕ) : ℝ) * -(1 / 8 : ℝ) = -((50 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg hL_pos.le, Real.rpow_natCast]
    unfold cuspW sliverT2
    rw [hr]; ring
  have hper_o : ∀ o ∈ outerPolytopeFinset B (shaveT3 B),
      |(B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
        (volume.real (Cone3DGood k d (decide (0 < o.2.2)) (cuspW B) (sliverT2 B)) -
          volume.real (Cone3D k d (decide (0 < o.2.2)))) *
        (baseSieveConst d * normSieveWeight d o.1.natAbs o.2.1.natAbs o.2.2.natAbs)| ≤
      (2 * C_bad * baseSieveConst d * C_norm * B * (L ^ (50 : ℕ))⁻¹) *
        ((nuMod d o.2.2.natAbs : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) := by
    intro o ho_mem
    have ho := (mem_outerPolytopeFinset hB1 hT3_ge1).mp ho_mem
    have hw1_r : (0 : ℝ) < (o.1 : ℝ) := Int.cast_pos.mpr ho.1.1
    have hw2_r : (0 : ℝ) < (o.2.1 : ℝ) := Int.cast_pos.mpr ho.1.2.1
    have hM0_r : (0 : ℝ) < (o.2.2.natAbs : ℝ) :=
      by exact_mod_cast (Int.natAbs_pos.mpr ho.1.2.2.1)
    have hvol_diff :
        |volume.real (Cone3DGood k d (decide (0 < o.2.2)) (cuspW B) (sliverT2 B)) -
          volume.real (Cone3D k d (decide (0 < o.2.2)))| ≤
        2 * C_bad * (L ^ (50 : ℕ))⁻¹ := by
      rw [abs_sub_comm, volume_cone3D_sub_cone3DGood k hd_ne,
        abs_of_nonneg MeasureTheory.measureReal_nonneg]
      calc volume.real (Cone3DBad k d (decide (0 < o.2.2)) (cuspW B) (sliverT2 B))
          ≤ C_bad * ((cuspW B) ^ (-(1 / 8 : ℝ)) + (sliverT2 B) ^ (-(1 / 8 : ℝ))) :=
            hbad_le k _ _ _ hW_ge1 hT2_ge1
        _ = 2 * C_bad * (L ^ (50 : ℕ))⁻¹ := by rw [hWT_rpow]; ring
    have hnorm := abs_normSieveWeight_le hd_ne o.1.natAbs o.2.1.natAbs o.2.2.natAbs
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos hbase_pos]
    calc (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
            |volume.real (Cone3DGood k d (decide (0 < o.2.2)) (cuspW B) (sliverT2 B)) -
              volume.real (Cone3D k d (decide (0 < o.2.2)))| *
            (baseSieveConst d * |normSieveWeight d o.1.natAbs o.2.1.natAbs o.2.2.natAbs|)
        ≤ (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
            (2 * C_bad * (L ^ (50 : ℕ))⁻¹) *
            (baseSieveConst d * (C_norm * (nuMod d o.2.2.natAbs : ℝ))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left hvol_diff (by positivity))
            (mul_le_mul_of_nonneg_left hnorm hbase_pos.le)
            (by positivity) (by positivity)
      _ = _ := by ring
  have hL_pow_le : L ^ (3 : ℕ) * (L ^ (50 : ℕ))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    exact pow_le_pow_right₀ (by linarith : 1 ≤ L) (by omega)
  calc |∑ o ∈ outerPolytopeFinset B (shaveT3 B), _|
      ≤ ∑ o ∈ outerPolytopeFinset B (shaveT3 B), |_ * _ * _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ o ∈ outerPolytopeFinset B (shaveT3 B),
          (2 * C_bad * baseSieveConst d * C_norm * B * (L ^ (50 : ℕ))⁻¹) *
            ((nuMod d o.2.2.natAbs : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) :=
        Finset.sum_le_sum hper_o
    _ = (2 * C_bad * baseSieveConst d * C_norm * B * (L ^ (50 : ℕ))⁻¹) *
          ∑ o ∈ outerPolytopeFinset B (shaveT3 B),
            (nuMod d o.2.2.natAbs : ℝ) / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * C_bad * baseSieveConst d * C_norm * B * (L ^ (50 : ℕ))⁻¹) *
          (C_opoly * L ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_left (hopoly_le B hB) (by positivity)
    _ = (2 * C_bad * baseSieveConst d * C_norm * C_opoly * B) *
          (L ^ (3 : ℕ) * (L ^ (50 : ℕ))⁻¹) := by ring
    _ ≤ (2 * C_bad * baseSieveConst d * C_norm * C_opoly * B) * 1 :=
        mul_le_mul_of_nonneg_left hL_pow_le (by positivity)
    _ = 2 * C_bad * baseSieveConst d * C_norm * C_opoly * B := mul_one _

private lemma sum_outerPolytope_sign_pair_eq (k : Fin 3) {d : ℤ} (hd : d ≠ 0)
    {B T3 : ℝ} (hB : 1 ≤ B) (hT3 : 1 ≤ T3) :
    ∑ o ∈ outerPolytopeFinset B T3,
      (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
        volume.real (Cone3D k d (decide (0 < o.2.2))) *
        (baseSieveConst d * normSieveWeight d o.1.natAbs o.2.1.natAbs o.2.2.natAbs) =
    (1 / 3 : ℝ) * tauInfty d * baseSieveConst d * B *
      ∑ t ∈ outerNatPolytope B T3,
        normSieveWeight d t.1 t.2.1 t.2.2 / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) := by
  set Ncop := (outerNatPolytope B T3).filter fun t =>
    Nat.Coprime t.1 t.2.1 ∧ Nat.Coprime t.2.2 (t.1 * t.2.1)
  have hrhs_cop :
      ∑ t ∈ outerNatPolytope B T3,
        normSieveWeight d t.1 t.2.1 t.2.2 / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) =
      ∑ t ∈ Ncop,
        normSieveWeight d t.1 t.2.1 t.2.2 / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => ?_
    have hncop : ¬ (Nat.Coprime t.1 t.2.1 ∧ Nat.Coprime t.2.2 (t.1 * t.2.1)) :=
      fun hc => hnot (Finset.mem_filter.mpr ⟨ht, hc⟩)
    unfold normSieveWeight
    rw [if_neg (fun h => hncop ⟨h.2.2.2.1, h.2.2.2.2⟩), zero_div]
  rw [hrhs_cop]
  let mkOuter : (ℕ × ℕ × ℕ) × Bool → ℤ × ℤ × ℤ := fun p =>
    ((p.1.1 : ℤ), (p.1.2.1 : ℤ), if p.2 then (p.1.2.2 : ℤ) else -(p.1.2.2 : ℤ))
  have hbij :
      ∑ o ∈ outerPolytopeFinset B T3,
        (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
          volume.real (Cone3D k d (decide (0 < o.2.2))) *
          (baseSieveConst d * normSieveWeight d o.1.natAbs o.2.1.natAbs o.2.2.natAbs) =
      ∑ p ∈ Ncop ×ˢ (Finset.univ : Finset Bool),
        (B / ((p.1.1 : ℝ) * (p.1.2.1 : ℝ) * (p.1.2.2 : ℝ))) *
          volume.real (Cone3D k d p.2) *
          (baseSieveConst d * normSieveWeight d p.1.1 p.1.2.1 p.1.2.2) := by
    symm
    refine Finset.sum_bij (fun p _ => mkOuter p) ?_ ?_ ?_ ?_
    · rintro ⟨⟨w1, w2, M0⟩, sgn⟩ hp
      rcases (Finset.mem_product.mp hp).1 |> Finset.mem_filter.mp with ⟨hpoly, hcop12, hcopM⟩
      unfold outerNatPolytope at hpoly
      rcases Finset.mem_filter.mp hpoly with ⟨hIcc, hp1, hp2, hp3⟩
      rw [Finset.mem_product, Finset.mem_product] at hIcc
      have hw1_pos : 1 ≤ w1 := (Finset.mem_Icc.mp hIcc.1).1
      have hw2_pos : 1 ≤ w2 := (Finset.mem_Icc.mp hIcc.2.1).1
      have hM0_pos : 1 ≤ M0 := (Finset.mem_Icc.mp hIcc.2.2).1
      rw [mem_outerPolytopeFinset hB hT3]
      unfold IsOuterPolytope
      dsimp only [mkOuter]
      dsimp only at hp1 hp2 hp3
      have hM0_ne : -((M0 : ℕ) : ℤ) ≠ 0 := by
        intro h0; have : (M0 : ℤ) = 0 := neg_eq_zero.mp h0; exact (by omega : M0 ≠ 0) (Int.ofNat.inj this)
      have hM0_ne_pos : ((M0 : ℕ) : ℤ) ≠ 0 := by
        intro h0; exact (by omega : M0 ≠ 0) (Int.ofNat.inj h0)
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast,
          abs_neg, abs_of_pos (by exact_mod_cast hM0_pos : (0 : ℝ) < (M0 : ℝ)), neg_sq]
        refine ⟨⟨by exact_mod_cast hw1_pos, by exact_mod_cast hw2_pos, hM0_ne, ?_, ?_⟩,
          hp1, hp2, hp3⟩
        · simpa using hcop12
        · rw [Int.natAbs_neg, Int.natAbs_mul]; simpa using hcopM
      · simp only [↓reduceIte, Int.cast_natCast,
          abs_of_pos (by exact_mod_cast hM0_pos : (0 : ℝ) < (M0 : ℝ))]
        refine ⟨⟨by exact_mod_cast hw1_pos, by exact_mod_cast hw2_pos, hM0_ne_pos, ?_, ?_⟩,
          hp1, hp2, hp3⟩
        · simpa using hcop12
        · rw [Int.natAbs_mul]; simpa using hcopM
    · rintro ⟨⟨w1a, w2a, M0a⟩, sgna⟩ ha ⟨⟨w1b, w2b, M0b⟩, sgnb⟩ hb heq
      dsimp [mkOuter] at heq
      injection heq with h1 h23; injection h23 with h2 h3
      have hw1 : w1a = w1b := Int.ofNat.inj h1
      have hw2 : w2a = w2b := Int.ofNat.inj h2
      subst hw1; subst hw2
      have hMa_pos : (0 : ℤ) < (M0a : ℤ) := by
        have hpoly := (Finset.mem_filter.mp (Finset.mem_product.mp ha).1).1
        unfold outerNatPolytope at hpoly
        rcases Finset.mem_filter.mp hpoly with ⟨hIcc, _⟩
        rw [Finset.mem_product, Finset.mem_product] at hIcc
        exact_mod_cast (Finset.mem_Icc.mp hIcc.2.2).1
      have hMb_pos : (0 : ℤ) < (M0b : ℤ) := by
        have hpoly := (Finset.mem_filter.mp (Finset.mem_product.mp hb).1).1
        unfold outerNatPolytope at hpoly
        rcases Finset.mem_filter.mp hpoly with ⟨hIcc, _⟩
        rw [Finset.mem_product, Finset.mem_product] at hIcc
        exact_mod_cast (Finset.mem_Icc.mp hIcc.2.2).1
      cases sgna <;> cases sgnb <;> simp only [Bool.false_eq_true, ↓reduceIte] at h3
      · exact Prod.ext (Prod.ext rfl (Prod.ext rfl (Int.ofNat.inj (neg_inj.mp h3)))) rfl
      · exfalso; linarith
      · exfalso; linarith
      · exact Prod.ext (Prod.ext rfl (Prod.ext rfl (Int.ofNat.inj h3))) rfl
    · rintro ⟨w1, w2, m0⟩ ho_mem
      have ho := (mem_outerPolytopeFinset hB hT3).mp ho_mem
      obtain ⟨hw1_lo, hw1_hi, hw2_lo, hw2_hi, hm0_lo, hm0_hi⟩ :=
        outerPolytope_coord_bounds hB hT3 ho
      dsimp only at hw1_lo hw1_hi hw2_lo hw2_hi hm0_lo hm0_hi
      rcases ho with ⟨⟨_, _, hm0_ne, hc12, hcM⟩, hp1, hp2, hp3⟩
      dsimp only at hm0_ne hc12 hcM hp1 hp2 hp3
      rw [Int.natAbs_mul] at hcM
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
      have hfl_eq : (⌊B⌋ : ℤ) = (⌊B⌋₊ : ℤ) := (Int.natCast_floor_eq_floor hB_pos.le).symm
      rw [hfl_eq] at hw1_hi hw2_hi hm0_lo hm0_hi
      set t : ℕ × ℕ × ℕ := (w1.natAbs, w2.natAbs, m0.natAbs)
      have hw1_c : (t.1 : ℝ) = (w1 : ℝ) := by
        dsimp [t]; rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hw1_lo]
      have hw2_c : (t.2.1 : ℝ) = (w2 : ℝ) := by
        dsimp [t]; rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hw2_lo]
      have hm0_c : (t.2.2 : ℝ) = |(m0 : ℝ)| := by
        dsimp [t]; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have ht_Ncop : t ∈ Ncop := by
        refine Finset.mem_filter.mpr ⟨?_, hc12, hcM⟩
        unfold outerNatPolytope
        refine Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (by linarith), ?_⟩,
            Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr (by linarith), ?_⟩,
              Finset.mem_Icc.mpr ⟨Int.natAbs_pos.mpr hm0_ne, ?_⟩⟩⟩
          · have : (w1.natAbs : ℤ) ≤ (⌊B⌋₊ : ℤ) := by rw [Int.natCast_natAbs, abs_of_pos hw1_lo]; exact hw1_hi
            exact_mod_cast this
          · have : (w2.natAbs : ℤ) ≤ (⌊B⌋₊ : ℤ) := by rw [Int.natCast_natAbs, abs_of_pos hw2_lo]; exact hw2_hi
            exact_mod_cast this
          · have : (m0.natAbs : ℤ) ≤ (⌊B⌋₊ : ℤ) := by
              rw [Int.natCast_natAbs, abs_le]; exact ⟨by linarith, hm0_hi⟩
            exact_mod_cast this
        · rwa [hw1_c, hw2_c, hm0_c]
        · rwa [hw1_c, hw2_c, hm0_c, sq_abs]
        · rwa [hw1_c, hw2_c, hm0_c, sq_abs]
      refine ⟨(t, decide (0 < m0)), Finset.mem_product.mpr ⟨ht_Ncop, Finset.mem_univ _⟩, ?_⟩
      dsimp [mkOuter, t]
      have hw1_z : (w1.natAbs : ℤ) = w1 := by rw [Int.natCast_natAbs, abs_of_pos hw1_lo]
      have hw2_z : (w2.natAbs : ℤ) = w2 := by rw [Int.natCast_natAbs, abs_of_pos hw2_lo]
      rw [hw1_z, hw2_z]
      by_cases hm0_pos : 0 < m0
      · simp only [hm0_pos, decide_true, ↓reduceIte]
        rw [Int.natCast_natAbs, abs_of_pos hm0_pos]
      · simp only [hm0_pos, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hm0_neg : m0 < 0 := lt_of_le_of_ne (not_lt.mp hm0_pos) hm0_ne
        rw [Int.natCast_natAbs, abs_of_neg hm0_neg, neg_neg]
    · rintro ⟨⟨w1, w2, M0⟩, sgn⟩ hp
      have hM0_pos : 1 ≤ M0 := by
        have hpoly := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
        unfold outerNatPolytope at hpoly
        rcases Finset.mem_filter.mp hpoly with ⟨hIcc, _⟩
        rw [Finset.mem_product, Finset.mem_product] at hIcc
        exact (Finset.mem_Icc.mp hIcc.2.2).1
      dsimp only [mkOuter]
      cases sgn
      · have hneg : ¬ ((0 : ℤ) < -(M0 : ℤ)) := not_lt.mpr (neg_nonpos.mpr (Int.natCast_nonneg M0))
        simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_natCast, Int.natAbs_natCast,
          Int.natAbs_neg, decide_eq_false hneg]
      · have hpos : (0 : ℤ) < (M0 : ℤ) := by exact_mod_cast hM0_pos
        simp only [↓reduceIte, Int.cast_natCast, Int.natAbs_natCast, decide_eq_true hpos]
  rw [hbij, Finset.sum_product]
  have hvol_sum := (volume_cone3D_sum_signs k hd).2.2
  have hinner : ∀ t ∈ Ncop,
      ∑ sgn ∈ (Finset.univ : Finset Bool),
        (B / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))) *
          volume.real (Cone3D k d sgn) *
          (baseSieveConst d * normSieveWeight d t.1 t.2.1 t.2.2) =
      ((1 / 3 : ℝ) * tauInfty d * baseSieveConst d * B) *
        (normSieveWeight d t.1 t.2.1 t.2.2 / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))) := by
    intro t _
    have huniv : (Finset.univ : Finset Bool) = {true, false} := rfl
    rw [huniv, Finset.sum_pair (by decide : true ≠ false)]
    have hcomb :
        (B / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))) * volume.real (Cone3D k d true) *
            (baseSieveConst d * normSieveWeight d t.1 t.2.1 t.2.2) +
          (B / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))) * volume.real (Cone3D k d false) *
            (baseSieveConst d * normSieveWeight d t.1 t.2.1 t.2.2) =
        (volume.real (Cone3D k d true) + volume.real (Cone3D k d false)) *
          baseSieveConst d * B *
          (normSieveWeight d t.1 t.2.1 t.2.2 / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))) := by
      ring
    rw [hcomb, hvol_sum]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]

/-- **Main Lattice-Sieve Theorem for a Single Torsor Chamber `k ∈ Fin 3`**:
Reduces `#(chamberPoints d B k)` to `(1 / 3) · τ_∞(S_d) · baseSieveConst d · B` times the
3D harmonic sum of `normSieveWeight d` over the shaved outer polytope `outerNatPolytope B (shaveT3 B)`,
up to an explicit `O_d(B (log B)² log log B)` error term. -/
theorem chamberPoints_sieve_main {d : ℤ} (hd : ¬ IsSquare d) :
    ∃ C_ch : ℝ, 0 < C_ch ∧ ∀ (k : Fin 3) (B : ℝ), 16 ≤ B →
      |(#(chamberPoints d B k) : ℝ) -
        (1 / 3 : ℝ) * tauInfty d * baseSieveConst d * B *
          ∑ t ∈ outerNatPolytope B (shaveT3 B),
            normSieveWeight d t.1 t.2.1 t.2.2 /
              ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))| ≤
        C_ch * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
  have hd_ne : d ≠ 0 := fun h0 => hd (h0 ▸ IsSquare.zero)
  obtain ⟨C_trunc, hCtrunc, htrunc⟩ := card_chamberPoints_sub_goodChamberPoints_le hd
  obtain ⟨C_k0, hCk0, hk0⟩ := abs_goodFiber_sub_k0_sieve_le hd
  obtain ⟨C_a12, hCa12, ha12⟩ := abs_k0_sieve_sub_k0_a1_a2_sieve_le hd
  obtain ⟨C_s3, hCs3, hs3⟩ := abs_k0_a1_a2_sieve_sub_trunc_cone_le hd
  obtain ⟨C_tail, hCtail, htail⟩ := abs_trunc_cone_sub_completed_cone_le hd
  obtain ⟨C_cone, hCcone, hcone⟩ := abs_cone3DGood_sub_cone3D_le hd
  refine ⟨C_trunc + C_k0 + C_a12 + C_s3 + C_tail + C_cone, by positivity, fun k B hB => ?_⟩
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hcut := cutoff_bounds_of_ge_sixteen hB
  have hT3_ge1 : 1 ≤ shaveT3 B := hcut.2.2.2.2.1
  obtain ⟨_, hL2, h1_llB⟩ := log_bounds_of_ge_sixteen hB
  have hscale_ge1 : 1 ≤ (Real.log B) ^ 2 * Real.log (Real.log B) := by
    have : 1 ≤ (Real.log B) ^ 2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le this h1_llB.le
  -- 0. Truncation from chamberPoints to goodChamberPoints
  have h0_eq : (#(chamberPoints d B k) : ℝ) - (#(goodChamberPoints d B k) : ℝ) =
      (#(chamberPoints d B k \ goodChamberPoints d B k) : ℝ) := by
    have hsub : goodChamberPoints d B k ⊆ chamberPoints d B k := Finset.filter_subset _ _
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hcast : (#(chamberPoints d B k \ goodChamberPoints d B k) : ℝ) +
        (#(goodChamberPoints d B k) : ℝ) = (#(chamberPoints d B k) : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hE0 : |(#(chamberPoints d B k) : ℝ) - (#(goodChamberPoints d B k) : ℝ)| ≤
      C_trunc * B * (Real.log B) ^ 2 * Real.log (Real.log B) := by
    rw [h0_eq, abs_of_nonneg (Nat.cast_nonneg _)]
    exact htrunc k B hB
  -- Define intermediate sums S1..S6 across OSet
  set OSet := outerPolytopeFinset B (shaveT3 B)
  set S1 : ℝ := ∑ o ∈ OSet, (#(goodFiber d B k o.1 o.2.1 o.2.2) : ℝ)
  set S2 : ℝ := ∑ o ∈ OSet, ∑ k0 ∈ Finset.Icc 1 (sieveT0 B),
    (μ k0 : ℝ) * (#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ)
  set S3 : ℝ := ∑ o ∈ OSet, ∑ k0 ∈ Finset.Icc 1 (sieveT0 B),
    ∑ a1 ∈ Finset.Icc 1 (sieveT1a B), ∑ a2 ∈ Finset.Icc 1 (sieveT1b B),
      (μ k0 : ℝ) * (μ a1 : ℝ) * (μ a2 : ℝ) *
        (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ)
  set S4 : ℝ := ∑ o ∈ OSet,
    (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
      volume.real (Cone3DGood k d (decide (0 < o.2.2)) (cuspW B) (sliverT2 B)) *
      ∑ k0 ∈ Finset.Icc 1 (sieveT0 B), ∑ a1 ∈ Finset.Icc 1 (sieveT1a B),
        ∑ a2 ∈ Finset.Icc 1 (sieveT1b B),
          ∑ e ∈ o.2.2.natAbs.divisors.filter (· ≤ sieveT1c B),
            sieveTerm d o.1.natAbs o.2.1.natAbs o.2.2.natAbs k0 a1 a2 e
  set S5 : ℝ := ∑ o ∈ OSet,
    (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
      volume.real (Cone3DGood k d (decide (0 < o.2.2)) (cuspW B) (sliverT2 B)) *
      (baseSieveConst d * normSieveWeight d o.1.natAbs o.2.1.natAbs o.2.2.natAbs)
  set S6 : ℝ := ∑ o ∈ OSet,
    (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
      volume.real (Cone3D k d (decide (0 < o.2.2))) *
      (baseSieveConst d * normSieveWeight d o.1.natAbs o.2.1.natAbs o.2.2.natAbs)
  have hgood_S1 : (#(goodChamberPoints d B k) : ℝ) = S1 := by
    rw [card_goodChamberPoints_eq_sum_goodFiber hd k hB, Nat.cast_sum]
  have hE1 : |S1 - S2| ≤ C_k0 * B := by
    dsimp [S1, S2]; rw [← Finset.sum_sub_distrib]; exact hk0 k B hB
  have hE2 : |S2 - S3| ≤ C_a12 * B := by
    have hrew : S2 - S3 = ∑ o ∈ OSet, ∑ k0 ∈ Finset.Icc 1 (sieveT0 B), (μ k0 : ℝ) *
        ((#(semiGoodFiberDivK0 d B k o.1 o.2.1 o.2.2 k0) : ℝ) -
          ∑ a1 ∈ Finset.Icc 1 (sieveT1a B), ∑ a2 ∈ Finset.Icc 1 (sieveT1b B),
            (μ a1 : ℝ) * (μ a2 : ℝ) *
              (#(baseFiberDiv d B k o.1 o.2.1 o.2.2 k0 a1 a2) : ℝ)) := by
      dsimp [S2, S3]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k0 _ => ?_
      simp only [mul_sub, Finset.mul_sum, mul_assoc]
    rw [hrew]; exact ha12 k B hB
  have hE3 : |S3 - S4| ≤ C_s3 * B := by
    dsimp [S3, S4]; rw [← Finset.sum_sub_distrib]; exact hs3 k B hB
  have hE4 : |S4 - S5| ≤ C_tail * B := by
    have hrew : S4 - S5 = ∑ o ∈ OSet,
        (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
          volume.real (Cone3DGood k d (decide (0 < o.2.2)) (cuspW B) (sliverT2 B)) *
          ((∑ k0 ∈ Finset.Icc 1 (sieveT0 B), ∑ a1 ∈ Finset.Icc 1 (sieveT1a B),
              ∑ a2 ∈ Finset.Icc 1 (sieveT1b B),
                ∑ e ∈ o.2.2.natAbs.divisors.filter (· ≤ sieveT1c B),
                  sieveTerm d o.1.natAbs o.2.1.natAbs o.2.2.natAbs k0 a1 a2 e) -
            baseSieveConst d * normSieveWeight d o.1.natAbs o.2.1.natAbs o.2.2.natAbs) := by
      dsimp [S4, S5]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm
    rw [hrew]; exact htail k B hB
  have hE5 : |S5 - S6| ≤ C_cone * B := by
    have hrew : S5 - S6 = ∑ o ∈ OSet,
        (B / ((o.1 : ℝ) * (o.2.1 : ℝ) * (o.2.2.natAbs : ℝ))) *
          (volume.real (Cone3DGood k d (decide (0 < o.2.2)) (cuspW B) (sliverT2 B)) -
            volume.real (Cone3D k d (decide (0 < o.2.2)))) *
          (baseSieveConst d * normSieveWeight d o.1.natAbs o.2.1.natAbs o.2.2.natAbs) := by
      dsimp [S5, S6]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]; exact hcone k B hB
  have hS6_eq : S6 = (1 / 3 : ℝ) * tauInfty d * baseSieveConst d * B *
      ∑ t ∈ outerNatPolytope B (shaveT3 B),
        normSieveWeight d t.1 t.2.1 t.2.2 / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) :=
    sum_outerPolytope_sign_pair_eq k hd_ne hB1 hT3_ge1
  rw [← hS6_eq]
  have htri : |(#(chamberPoints d B k) : ℝ) - S6| ≤
      |(#(chamberPoints d B k) : ℝ) - S1| + |S1 - S2| + |S2 - S3| +
        |S3 - S4| + |S4 - S5| + |S5 - S6| := by
    have t1 := abs_sub_le (#(chamberPoints d B k) : ℝ) S1 S6
    have t2 := abs_sub_le S1 S2 S6
    have t3 := abs_sub_le S2 S3 S6
    have t4 := abs_sub_le S3 S4 S6
    have t5 := abs_sub_le S4 S5 S6
    linarith
  rw [hgood_S1] at hE0
  have hsum_B : (C_k0 + C_a12 + C_s3 + C_tail + C_cone) * B ≤
      (C_k0 + C_a12 + C_s3 + C_tail + C_cone) * B *
        ((Real.log B) ^ 2 * Real.log (Real.log B)) :=
    le_mul_of_one_le_right (by positivity) hscale_ge1
  have hrhs_expand :
      (C_trunc + C_k0 + C_a12 + C_s3 + C_tail + C_cone) * B *
        (Real.log B) ^ 2 * Real.log (Real.log B) =
      C_trunc * B * (Real.log B) ^ 2 * Real.log (Real.log B) +
        (C_k0 + C_a12 + C_s3 + C_tail + C_cone) * B *
          ((Real.log B) ^ 2 * Real.log (Real.log B)) := by ring
  have hsum_E : |S1 - S2| + |S2 - S3| + |S3 - S4| + |S4 - S5| + |S5 - S6| ≤
      (C_k0 + C_a12 + C_s3 + C_tail + C_cone) * B := by
    have : C_k0 * B + C_a12 * B + C_s3 * B + C_tail * B + C_cone * B =
        (C_k0 + C_a12 + C_s3 + C_tail + C_cone) * B := by ring
    linarith
  linarith

end QuinticDelPezzoManin
