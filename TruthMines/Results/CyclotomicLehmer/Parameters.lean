module

public import TruthMines.Results.RelativeLehmer.Parameters

/-!
# Balancing the two layer counts

Use m = 10 + ceil(sqrt(3 log n / log p)) and let M be the least
power of p at least m². Even after paying a factor p M in degree
for dropping low-conductor roots, there is a margin of at least m.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open Real Finset

lemma least_power (p : Nat.Primes) {m : ℕ} (hm : 1 < m) :
    ∃ r : ℕ, 0 < r ∧ (m:ℝ)^2 ≤ (p.val:ℝ)^r ∧ (p.val:ℝ)^r ≤ p.val * (m:ℝ)^2 := by
  have H : ∃ r : ℕ, m^2 ≤ p.val^r := ⟨m^2,(Nat.lt_pow_self p.property.one_lt).le⟩
  let r := Nat.find H
  have hr : m^2 ≤ p.val^r := Nat.find_spec H
  have h0 : 0 < r := by
    by_contra! h
    rw [show r=0 by omega,pow_zero] at hr
    exact (one_lt_pow₀ hm (by decide : 2 ≠ (0:ℕ))).not_ge hr
  have h1 := lt_of_not_ge (Nat.find_min H (show r-1 < r by omega))
  refine ⟨r,h0,by exact_mod_cast hr,?_⟩
  have h2 := Nat.mul_le_mul_left p.val h1.le
  rw [← pow_succ',Nat.sub_add_cancel h0] at h2
  exact_mod_cast h2

private lemma log_cost {p m n M : ℝ} (hp : 2 ≤ p) (hm : 10 ≤ m) (hn : 1 ≤ n)
    (hu : M ≤ p*m^2) (hl : m^2 ≤ M) :
    log (M*p*n*m+1) ≤ log n + 2*log p + 3*m/4 + 19/10 := by
  have hp0 : 0 < p := by linarith
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hl
  have h0 : M*p*n*m ≤ p^2*n*m^3 :=
    calc
      _ ≤ p*m^2*p*n*m := by gcongr
      _ = _ := by ring
  have h1 : (1:ℝ) ≤ p^2*n*m^3 := by
    have H := one_le_pow₀ (n := 2) (show 1 ≤ p by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le H hn)
      (one_le_pow₀ (by linarith))
  have h2 := log_le_log (show 0 < M*p*n*m+1 by positivity)
    (show M*p*n*m+1 ≤ 2*(p^2*n*m^3) by linarith)
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow] at h2
  push_cast at h2
  linarith [RelativeLehmer.log_small hm0,log_two_lt_d9]

lemma margins {p m n M t : ℝ} (hp : 2 ≤ p) (hn : 1 ≤ n) (ht : 0 ≤ t)
    (he : t^2 * log p = 3*log n) (hm : t + 10 ≤ m) (hl : m^2 ≤ M) (hu : M ≤ p*m^2) :
    m ≤ (m^2-1)/3 * log p - 1 - log (M*p*n*m+1) ∧
    M/3 ≤ (M-1)*log p - 1 - log (n*M+1) := by
  have hm' : 10 ≤ m := by linarith
  have hM : 100 ≤ M := by nlinarith
  have hlog : 69/100 ≤ log p := by
    linarith [log_two_gt_d9,log_le_log (by norm_num : (0:ℝ)<2) hp]
  have h1 : 20*m - 107 ≤ m^2 - 7 - t^2 := by nlinarith [sq_nonneg (m-t-10)]
  have h2 := mul_le_mul h1 hlog (by norm_num) (by nlinarith)
  have hc := log_cost hp hm' hn hu hl
  have H : m ≤ (m^2-1)/3 * log p - 1 - log (M*p*n*m+1) := by linarith
  refine ⟨H,?_⟩
  have h3 := mul_le_mul (show 2*M-2 ≤ 3*(M-1)-(m^2-1) by linarith) hlog
    (by norm_num) (by linarith)
  have ht' : 1 ≤ p*m := by nlinarith
  have hn' : 0 ≤ n*M := by nlinarith
  have h4 := log_le_log (show 0 < n*M+1 by linarith)
    (show n*M+1 ≤ M*p*n*m+1 by nlinarith [mul_le_mul_of_nonneg_left ht' hn'])
  linarith


lemma eliminate {p m M B G R : ℝ} (hm : 0 < m) (hp : 0 < p) (hM : 0 < M)
    (hu : M ≤ p*m^2) (hB : 0 ≤ B) (hG : G ≤ 2*R) (hR : m ≤ R*p)
    (h : m ≤ 2*G*(M*p*B) ∨ M/3 ≤ 2*M^2*B) :
    1 ≤ 6 * (R*p^2) * m * B := by
  have hr : 0 ≤ R := nonneg_of_mul_nonneg_left (hm.le.trans hR) hp
  rcases h with h|h
  · have H := h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ) ≤ 2))
      (show M*p*B ≤ p*m^2*p*B by gcongr) (by positivity) (by positivity))
    apply le_of_mul_le_mul_left _ hm
    linarith [show 0 ≤ R*p^2*m^2*B by positivity]
  · have h1 : 1 ≤ 6*M*B := by
      apply le_of_mul_le_mul_left _ hM
      linarith
    have H := mul_le_mul_of_nonneg_left hR (show 0 ≤ p*m by positivity)
    have h2 : M ≤ R*p^2*m := hu.trans (by linarith)
    exact h1.trans (by rw [mul_assoc 6 (R*p^2)]; gcongr)

lemma choose_parameters (p : Nat.Primes) {n : ℝ} (hn : 1 ≤ n) :
    ∃ m r : ℕ, 0 < m ∧ 0 < r ∧
      (m:ℝ) ≤ √(3*log n/log p.val) + 11 ∧
      (p.val:ℝ)^(m-1) ≤ (p.val:ℝ)^10 * exp (√(3*log p.val*log n)) ∧
      (p.val:ℝ)^r ≤ p.val * (m:ℝ)^2 ∧
      (m:ℝ) ≤ ((m:ℝ)^2-1)/3 * log p.val - 1 - log ((p.val:ℝ)^(r+1)*n*m+1) ∧
      (p.val:ℝ)^r/3 ≤ ((p.val:ℝ)^r-1)*log p.val - 1 - log (n*(p.val:ℝ)^r+1) := by
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hp0 : 0 < (p.val:ℝ) := by linarith
  have hl := log_pos (show (1:ℝ) < p.val by linarith)
  let t := √(3*log n/log p.val)
  have ht : 0 ≤ t := sqrt_nonneg _
  have ht' : t^2 * log p.val = 3 * log n := by
    unfold t
    rw [sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (log_nonneg hn)) hl.le),
      div_mul_cancel₀ _ hl.ne']
  have hs : √(3*log p.val*log n) = t*log p.val := by
    rw [← sqrt_sq (show 0 ≤ t*log p.val from mul_nonneg ht hl.le)]
    congr 1
    linear_combination -(log p.val)*ht'
  let a := ⌈t⌉₊
  let m := a+10
  have ha : t ≤ (a:ℝ) := Nat.le_ceil t
  have ha' : (a:ℝ) < t+1 := Nat.ceil_lt_add_one ht
  have hm : t+10 ≤ (m:ℝ) := by unfold m; push_cast; linarith
  obtain ⟨r,hr,h1,h2⟩ := least_power p (show 1 < m by unfold m; omega)
  refine ⟨m,r,by omega,hr,?_,?_,h2,?_⟩
  · unfold m; push_cast; linarith
  · rw [hs,show m-1=a+9 by omega,← exp_log hp0,← exp_nat_mul,
      ← exp_nat_mul,log_exp,← exp_add]
    apply exp_le_exp.mpr
    push_cast
    nlinarith
  · rw [pow_succ (p.val:ℝ) r]
    exact margins hp hn ht ht' hm h1 h2

end TruthMines.Results.CyclotomicLehmer
