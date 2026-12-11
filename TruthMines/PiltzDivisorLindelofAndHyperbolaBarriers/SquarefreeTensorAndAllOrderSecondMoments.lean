import TruthMines.PiltzDivisorLindelofAndHyperbolaBarriers.MultilinearHyperbolaAndPhaseBlindBarriers
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.GCDMonoid.Basic

/-!
# Squarefree Tensor Collapse, Fréchet–Northwest-Corner Matrix Coupling, and Two-Sided Ramanujan–Wilson Second Moments

This module establishes the multiplicative and higher-moment structure of the `k`-fold Piltz
divisor function `d_k(n)` across all orders `k ≥ 1`:

1. **Multiplicativity and exact prime-power binomial formula (`piltzDivisor_mul_of_coprime`,
   `piltzDivisor_prime_pow`, `piltzDivisor_prime`, `piltzDivisor_prime_sq`)**:
   `d_k(m n) = d_k(m) d_k(n)` for `Coprime m n`, `d_k(p^e) = C(e + k - 1, k - 1)` for `k ≥ 1` and
   prime `p`, `d_k(p) = k`, and `d_k(p^2) = k (k + 1) / 2`.
2. **Exact Squarefree Tensor Collapse vs. Prime-Square Deficit
   (`piltzDivisor_mul_eq_of_squarefree`, `piltzDivisor_sq_eq_of_squarefree`,
   `piltzDivisor_prime_sq_deficit`)**:
   for every non-zero squarefree `n` and all `k, l : ℕ`, `d_k(n) d_l(n) = d_{k l}(n)` (in
   particular `d_k(n)^2 = d_{k^2}(n)`), whereas at every prime square `p^2` (`k ≥ 2`),
   `d_{k^2}(p^2) - d_k(p^2)^2 = (k (k - 1) / 2)^2 > 0`.
3. **Fréchet–Northwest-Corner Matrix Coupling and Anti-Diagonal Elimination
   (`piltzDivisor_sq_le_sq_order`, `piltzDivisor_sq_order_le_square_conv`)**:
   purely combinatorial existence and uniqueness of anti-diagonal-free `k × k` exponent matrices
   with prescribed row and column sums proves for all `k ≥ 1` and `n ≥ 1`:
   `d_k(n)^2 ≤ d_{k^2}(n) ≤ ∑_{m^2 a = n} d_{k^4}(m) · d_k(a)^2`.
4. **Two-Sided All-Order Ramanujan–Wilson Second-Moment Theorem
   (`piltz_second_moment_two_sided_ramanujan_wilson`)**:
   for every `k ≥ 1`, there exists `c_k > 0` such that for all `N ≥ 1`,
   `c_k N (log N)^{k^2 - 1} ≤ ∑_{n=1}^N d_k(n)^2 ≤ N (1 + log N)^{k^2 - 1}`,
   exceeding the Cauchy–Schwarz first-moment floor `D_k(N)^2 / N ≤ N (1 + log N)^{2k - 2}`
   by an unbounded factor `(log N)^{(k - 1)^2}` for every `k ≥ 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PiltzDivisorLindelofAndHyperbolaBarriers

/-! ## Section 1: Multiplicativity and Exact Prime-Power Binomial Formula -/

/-- `toArithmeticFunction (piltzDivisor 0)` is the multiplicative identity `1`. -/
theorem toArithmeticFunction_piltzDivisor_zero :
    toArithmeticFunction (piltzDivisor 0) = (1 : ArithmeticFunction ℕ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [toArithmeticFunction, hn, piltzDivisor, ArithmeticFunction.one_apply]

/-- `toArithmeticFunction (piltzDivisor (k + 1))` is `toArithmeticFunction (piltzDivisor k) * ζ`. -/
theorem toArithmeticFunction_piltzDivisor_succ (k : ℕ) :
    toArithmeticFunction (piltzDivisor (k + 1)) =
      toArithmeticFunction (piltzDivisor k) * (ArithmeticFunction.zeta : ArithmeticFunction ℕ) := by
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · change (if n = 0 then 0 else piltzDivisor (k + 1) n) =
      ∑ p ∈ n.divisorsAntidiagonal,
        (if p.1 = 0 then 0 else piltzDivisor k p.1) * (if p.2 = 0 then 0 else 1)
    simp only [hn, ↓reduceIte, piltzDivisor_succ_of_ne_zero k hn]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_ne := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
    simp [hp_ne.1, hp_ne.2]

/-- `toArithmeticFunction (piltzDivisor k)` is multiplicative for every `k : ℕ`. -/
theorem isMultiplicative_piltzDivisor (k : ℕ) :
    ArithmeticFunction.IsMultiplicative (toArithmeticFunction (piltzDivisor k)) := by
  induction k with
  | zero =>
      rw [toArithmeticFunction_piltzDivisor_zero]
      exact ArithmeticFunction.isMultiplicative_one
  | succ k ih =>
      rw [toArithmeticFunction_piltzDivisor_succ]
      exact ih.mul ArithmeticFunction.isMultiplicative_zeta.natCast

/-- **Coprime multiplicativity of `d_k`**: `d_k(m * n) = d_k(m) * d_k(n)` whenever `Coprime m n`. -/
theorem piltzDivisor_mul_of_coprime (k : ℕ) {m n : ℕ} (hcop : Nat.Coprime m n) :
    piltzDivisor k (m * n) = piltzDivisor k m * piltzDivisor k n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
      have h := (isMultiplicative_piltzDivisor k).2 hcop
      simpa [toArithmeticFunction, hm, hn, hmn] using h

/-- Hockey-stick binomial identity `∑_{i=0}^e C(i + m, m) = C(e + m + 1, m + 1)`. -/
theorem sum_range_choose_add (m e : ℕ) :
    ∑ i ∈ Finset.range (e + 1), Nat.choose (i + m) m = Nat.choose (e + m + 1) (m + 1) := by
  induction e with
  | zero =>
      simp
  | succ e ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : e + 1 + m + 1 = (e + m + 1) + 1 := by omega
      have h2 : e + 1 + m = e + m + 1 := by omega
      rw [h1, h2, Nat.choose_succ_succ' (e + m + 1) m, add_comm]

/-- Reindexing `∑_{(a, b) ∈ n.divisorsAntidiagonal} f a = ∑_{d ∈ n.divisors} f d` for `n ≠ 0`. -/
theorem sum_divisorsAntidiagonal_fst {α : Type*} [AddCommMonoid α] {n : ℕ} (hn : n ≠ 0)
    (f : ℕ → α) :
    ∑ q ∈ n.divisorsAntidiagonal, f q.1 = ∑ d ∈ n.divisors, f d := by
  refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Nat.mem_divisors]
    exact ⟨⟨q.2, (Nat.mem_divisorsAntidiagonal.mp hq).1.symm⟩, hn⟩
  · intro q₁ hq₁ q₂ hq₂ hfst
    have hpos : 0 < q₁.1 :=
      Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisorsAntidiagonal hq₁).1
    have hmul : q₁.1 * q₁.2 = q₁.1 * q₂.2 := by
      calc
        q₁.1 * q₁.2 = n := (Nat.mem_divisorsAntidiagonal.mp hq₁).1
        _ = q₂.1 * q₂.2 := (Nat.mem_divisorsAntidiagonal.mp hq₂).1.symm
        _ = q₁.1 * q₂.2 := by rw [hfst]
    exact Prod.ext hfst (Nat.eq_of_mul_eq_mul_left hpos hmul)
  · intro d hd
    rw [Nat.mem_divisors] at hd
    exact ⟨(d, n / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd.1, hn⟩, rfl⟩
  · intro _ _
    rfl

/-- **Exact prime-power binomial formula**: for `k ≥ 1`, prime `p`, and `e : ℕ`,
`d_k(p^e) = C(e + k - 1, k - 1)`. -/
theorem piltzDivisor_prime_pow {k : ℕ} (hk : 1 ≤ k) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    piltzDivisor k (p ^ e) = Nat.choose (e + k - 1) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m generalizing e with
  | zero =>
      rw [piltzDivisor_one_left (pow_ne_zero e hp.ne_zero), Nat.choose_zero_right]
  | succ m ih =>
      have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
      rw [piltzDivisor_succ_of_ne_zero (m + 1) hpe_ne,
        sum_divisorsAntidiagonal_fst hpe_ne, Nat.sum_divisors_prime_pow hp]
      have hcongr :
          ∑ i ∈ Finset.range (e + 1), piltzDivisor (m + 1) (p ^ i) =
            ∑ i ∈ Finset.range (e + 1), Nat.choose (i + m) m :=
        Finset.sum_congr rfl fun i _ => ih i
      rw [hcongr, sum_range_choose_add m e]
      have he_eq : e + (m + 1 + 1) - 1 = e + m + 1 := by omega
      rw [he_eq]

/-- At every prime `p` and every `k : ℕ`, `d_k(p) = k`. -/
theorem piltzDivisor_prime {p : ℕ} (hp : p.Prime) (k : ℕ) :
    piltzDivisor k p = k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [piltzDivisor, hp.ne_one]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hp1 := piltzDivisor_prime_pow hk1 hp 1
    rw [pow_one] at hp1
    rw [hp1]
    have h1 : 1 + k - 1 = (k - 1) + 1 := by omega
    rw [h1, Nat.choose_succ_self_right]
    omega

/-- At every prime square `p^2` and every `k : ℕ`, `d_k(p^2) = k * (k + 1) / 2`. -/
theorem piltzDivisor_prime_sq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    piltzDivisor k (p ^ 2) = k * (k + 1) / 2 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [piltzDivisor_zero_left, hp.ne_one]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    rw [piltzDivisor_prime_pow hk1 hp 2]
    have h2 : 2 + k - 1 = k + 1 := by omega
    rw [h2]
    have hle : k - 1 ≤ k + 1 := by omega
    have hsub : (k + 1) - (k - 1) = 2 := by omega
    rw [← Nat.choose_symm hle, hsub, Nat.choose_two_right]
    have hk_eq : k + 1 - 1 = k := by omega
    rw [hk_eq, mul_comm (k + 1) k]

/-! ## Section 2: Exact Squarefree Tensor Collapse vs. Prime-Square Deficit -/

/-- **Exact Squarefree Tensor Collapse**:
For every non-zero squarefree integer `n` and all `k, l : ℕ`,
`d_k(n) * d_l(n) = d_{k * l}(n)`. -/
theorem piltzDivisor_mul_eq_of_squarefree {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n)
    (k l : ℕ) :
    piltzDivisor k n * piltzDivisor l n = piltzDivisor (k * l) n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hn0
  | one => simp
  | prime_pow p e hp he =>
      have he1 : e = 1 := by
        by_contra hne
        have he2 : 2 ≤ e := by omega
        have hdvd : p * p ∣ p ^ e := by
          obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' he2
          rw [pow_add, sq]
          exact dvd_mul_left (p * p) (p ^ r)
        exact hp.ne_one (Nat.isUnit_iff.mp (hsq p hdvd))
      subst he1
      rw [pow_one, piltzDivisor_prime hp k, piltzDivisor_prime hp l, piltzDivisor_prime hp (k * l)]
  | coprime a b _ha _hb hcop iha ihb =>
      have ha0 : a ≠ 0 := by omega
      have hb0 : b ≠ 0 := by omega
      have hsq_a : Squarefree a := hsq.of_mul_left
      have hsq_b : Squarefree b := hsq.of_mul_right
      rw [piltzDivisor_mul_of_coprime k hcop, piltzDivisor_mul_of_coprime l hcop,
        piltzDivisor_mul_of_coprime (k * l) hcop]
      calc
        (piltzDivisor k a * piltzDivisor k b) * (piltzDivisor l a * piltzDivisor l b)
            = (piltzDivisor k a * piltzDivisor l a) * (piltzDivisor k b * piltzDivisor l b) := by
            ring
        _ = piltzDivisor (k * l) a * piltzDivisor (k * l) b := by
            rw [iha ha0 hsq_a, ihb hb0 hsq_b]

/-- Squarefree diagonal specialization: `d_k(n)^2 = d_{k^2}(n)` for every non-zero squarefree `n`. -/
theorem piltzDivisor_sq_eq_of_squarefree {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) (k : ℕ) :
    (piltzDivisor k n) ^ 2 = piltzDivisor (k * k) n := by
  rw [sq, piltzDivisor_mul_eq_of_squarefree hn0 hsq k k]

/-- **Exact Prime-Square Deficit**:
At every prime square `p^2` and every `k : ℕ`,
`d_{k^2}(p^2) = d_k(p^2)^2 + (k * (k - 1) / 2)^2`,
so for `k ≥ 2` squarefree tensor collapse breaks strictly at `p^2` with positive deficit
`C(k, 2)^2 = (k * (k - 1) / 2)^2 > 0`. -/
theorem piltzDivisor_prime_sq_deficit {p : ℕ} (hp : p.Prime) (k : ℕ) :
    piltzDivisor (k * k) (p ^ 2) =
      (piltzDivisor k (p ^ 2)) ^ 2 + (k * (k - 1) / 2) ^ 2 ∧
      (2 ≤ k → (piltzDivisor k (p ^ 2)) ^ 2 < piltzDivisor (k * k) (p ^ 2)) := by
  have heq :
      piltzDivisor (k * k) (p ^ 2) =
        (piltzDivisor k (p ^ 2)) ^ 2 + (k * (k - 1) / 2) ^ 2 := by
    rw [piltzDivisor_prime_sq hp (k * k), piltzDivisor_prime_sq hp k]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero hk0)
      simp only [Nat.add_sub_cancel]
      have hev1 : 2 ∣ (m + 1) * (m + 2) := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · refine ⟨(2 * t + 1) * (t + 1), ?_⟩; ring
        · refine ⟨(t + 1) * (2 * t + 3), ?_⟩; ring
      have hev2 : 2 ∣ (m + 1) * m := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · refine ⟨(2 * t + 1) * t, ?_⟩; ring
        · refine ⟨(t + 1) * (2 * t + 1), ?_⟩; ring
      have hev3 : 2 ∣ (m + 1) * (m + 1) * ((m + 1) * (m + 1) + 1) := by
        rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · refine ⟨(2 * t + 1) ^ 2 * (2 * t ^ 2 + 2 * t + 1), ?_⟩; ring
        · refine ⟨2 * (t + 1) ^ 2 * (4 * (t + 1) ^ 2 + 1), ?_⟩; ring
      set a := (m + 1) * (m + 2) / 2
      set b := (m + 1) * m / 2
      set c := (m + 1) * (m + 1) * ((m + 1) * (m + 1) + 1) / 2
      have ha : 2 * a = (m + 1) * (m + 2) := Nat.mul_div_cancel' hev1
      have hb : 2 * b = (m + 1) * m := Nat.mul_div_cancel' hev2
      have hc : 2 * c = (m + 1) * (m + 1) * ((m + 1) * (m + 1) + 1) := Nat.mul_div_cancel' hev3
      have h4 : 4 * c = 4 * (a ^ 2 + b ^ 2) := by
        calc
          4 * c = 2 * (2 * c) := by ring
          _ = 2 * ((m + 1) * (m + 1) * ((m + 1) * (m + 1) + 1)) := by rw [hc]
          _ = ((m + 1) * (m + 2)) ^ 2 + ((m + 1) * m) ^ 2 := by ring
          _ = (2 * a) ^ 2 + (2 * b) ^ 2 := by rw [← ha, ← hb]
          _ = 4 * (a ^ 2 + b ^ 2) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h4
  refine ⟨heq, ?_⟩
  intro hk2
  have hdef_pos : 0 < k * (k - 1) / 2 := by
    have hprod_ge2 : 2 ≤ k * (k - 1) := by
      have hk1 : 1 ≤ k - 1 := by omega
      nlinarith
    exact Nat.div_pos hprod_ge2 (by decide)
  have hsq_pos : 0 < (k * (k - 1) / 2) ^ 2 := pow_pos hdef_pos 2
  omega

/-! ## Section 3: Fréchet–Northwest-Corner Coupling and Anti-Diagonal Elimination -/

/-- The finite set of weak compositions of `e` into `m` parts (`v : Fin m → ℕ` with `∑ i, v i = e`). -/
def compFinset (m e : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (e + 1)).filter fun v => ∑ i : Fin m, v i = e

theorem mem_compFinset {m e : ℕ} {v : Fin m → ℕ} :
    v ∈ compFinset m e ↔ ∑ i : Fin m, v i = e := by
  unfold compFinset
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun hsum => ⟨fun i => ?_, hsum⟩⟩
  rw [Finset.mem_range]
  have hle : v i ≤ ∑ j : Fin m, v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- The number of weak compositions of `e` into `m + 1` parts is `C(e + m, m)`. -/
theorem card_compFinset (m e : ℕ) :
    (compFinset (m + 1) e).card = Nat.choose (e + m) m := by
  induction m generalizing e with
  | zero =>
      rw [Nat.choose_zero_right]
      have hsingleton : compFinset 1 e = {fun _ : Fin 1 => e} := by
        ext v
        rw [mem_compFinset, Finset.mem_singleton, Fin.sum_univ_one]
        exact ⟨fun h => funext fun i => by rw [Fin.eq_zero i]; exact h,
          fun h => by rw [h]⟩
      rw [hsingleton, Finset.card_singleton]
  | succ m ih =>
      have hbij :
          (compFinset (m + 2) e).card =
            ((Finset.range (e + 1)).sigma fun a => compFinset (m + 1) (e - a)).card := by
        refine Finset.card_bij'
          (fun v _ => (⟨v 0, fun i : Fin (m + 1) => v i.succ⟩ : (_ : ℕ) × (Fin (m + 1) → ℕ)))
          (fun s _ => Fin.cons s.1 s.2)
          ?_ ?_ ?_ ?_
        · intro v hv
          rw [mem_compFinset, Fin.sum_univ_succ] at hv
          rw [Finset.mem_sigma, Finset.mem_range, mem_compFinset]
          dsimp only
          exact ⟨by omega, by omega⟩
        · intro s hs
          rw [Finset.mem_sigma, Finset.mem_range, mem_compFinset] at hs
          rw [mem_compFinset, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · intro v _
          ext i
          cases i using Fin.cases <;> rfl
        · intro s _
          rcases s with ⟨a, w⟩
          simp
      rw [hbij, Finset.card_sigma]
      have hcongr :
          ∑ a ∈ Finset.range (e + 1), (compFinset (m + 1) (e - a)).card =
            ∑ a ∈ Finset.range (e + 1), Nat.choose ((e - a) + m) m :=
        Finset.sum_congr rfl fun a _ => ih (e - a)
      rw [hcongr]
      have hrefl := Finset.sum_range_reflect (fun i => Nat.choose (i + m) m) (e + 1)
      simp only [Nat.add_sub_cancel] at hrefl
      rw [hrefl, sum_range_choose_add m e, add_assoc]

/-- The finite set of `m × n` nonnegative integer matrices with total entry sum `e`. -/
def matCompFinset (m n e : ℕ) : Finset (Fin m → Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin m =>
    Fintype.piFinset fun _ : Fin n => Finset.range (e + 1)).filter
    fun E => ∑ r : Fin m, ∑ c : Fin n, E r c = e

theorem mem_matCompFinset {m n e : ℕ} {E : Fin m → Fin n → ℕ} :
    E ∈ matCompFinset m n e ↔ ∑ r : Fin m, ∑ c : Fin n, E r c = e := by
  unfold matCompFinset
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun hsum => ⟨fun r => ?_, hsum⟩⟩
  rw [Fintype.mem_piFinset]
  intro c
  rw [Finset.mem_range]
  have h1 : E r c ≤ ∑ c' : Fin n, E r c' :=
    Finset.single_le_sum (f := fun c' : Fin n => E r c') (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)
  have h2 : ∑ c' : Fin n, E r c' ≤ ∑ r' : Fin m, ∑ c' : Fin n, E r' c' :=
    Finset.single_le_sum (f := fun r' : Fin m => ∑ c' : Fin n, E r' c')
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  omega

/-- Flattening `Fin m × Fin n ≃ Fin (m * n)` identifies `|matCompFinset m n e| = |compFinset (m * n) e|`. -/
theorem card_matCompFinset (m n e : ℕ) :
    (matCompFinset m n e).card = (compFinset (m * n) e).card := by
  let eqv : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  refine Finset.card_bij'
    (fun E _ => fun idx : Fin (m * n) => E (eqv.symm idx).1 (eqv.symm idx).2)
    (fun v _ => fun r c => v (eqv (r, c)))
    ?_ ?_ ?_ ?_
  · intro E hE
    rw [mem_matCompFinset] at hE
    rw [mem_compFinset]
    rw [← eqv.sum_comp]
    simpa [Fintype.sum_prod_type] using hE
  · intro v hv
    rw [mem_compFinset] at hv
    rw [mem_matCompFinset]
    have hsum : (∑ r : Fin m, ∑ c : Fin n, v (eqv (r, c))) = ∑ p : Fin m × Fin n, v (eqv p) :=
      (Fintype.sum_prod_type fun p : Fin m × Fin n => v (eqv p)).symm
    rw [hsum, eqv.sum_comp]
    exact hv
  · intro E _
    ext r c
    simp
  · intro v _
    ext idx
    simp

/-- The Fréchet–Northwest-Corner transport matrix `nwc m n A B` with row sums `A` and column sums `B`. -/
def nwc : ∀ (m n : ℕ), (Fin m → ℕ) → (Fin n → ℕ) → Fin m → Fin n → ℕ
  | 0, _, _, _ => fun r => Fin.elim0 r
  | _ + 1, 0, _, _ => fun _ c => Fin.elim0 c
  | m + 1, n + 1, A, B =>
      if A 0 ≤ B 0 then
        let A' : Fin m → ℕ := fun r => A r.succ
        let B' : Fin (n + 1) → ℕ := Fin.cons (B 0 - A 0) (fun c => B c.succ)
        Fin.cons (Fin.cons (A 0) (fun _ : Fin n => 0)) (nwc m (n + 1) A' B')
      else
        let A' : Fin (m + 1) → ℕ := Fin.cons (A 0 - B 0) (fun r => A r.succ)
        let B' : Fin n → ℕ := fun c => B c.succ
        fun r =>
          Fin.cons ((Fin.cons (B 0) (fun _ : Fin m => (0 : ℕ)) : Fin (m + 1) → ℕ) r)
            (fun c => nwc (m + 1) n A' B' r c)
  termination_by m n => m + n

/-- Anti-diagonal-freeness (monotone support): no `2 × 2` minor `(r₁ < r₂, c₁ < c₂)` has positive
entries at both anti-diagonal corners `(r₁, c₂)` and `(r₂, c₁)`. -/
def IsAntiDiagFree {m n : ℕ} (E : Fin m → Fin n → ℕ) : Prop :=
  ∀ (r₁ r₂ : Fin m) (c₁ c₂ : Fin n), r₁ < r₂ → c₁ < c₂ → E r₁ c₂ = 0 ∨ E r₂ c₁ = 0

/-- **Existence and uniqueness of Fréchet–Northwest-Corner matrices**:
Whenever `∑ A = ∑ B`, `nwc m n A B` has row sums `A` and column sums `B`, and every
anti-diagonal-free matrix `E` with row sums `A` and column sums `B` equals `nwc m n A B`. -/
theorem nwc_marginals_and_unique :
    ∀ (d m n : ℕ), m + n = d →
      ∀ (A : Fin m → ℕ) (B : Fin n → ℕ),
        ∑ r : Fin m, A r = ∑ c : Fin n, B c →
          ((∀ r : Fin m, ∑ c : Fin n, nwc m n A B r c = A r) ∧
            (∀ c : Fin n, ∑ r : Fin m, nwc m n A B r c = B c)) ∧
          (∀ E : Fin m → Fin n → ℕ,
            IsAntiDiagFree E →
            (∀ r : Fin m, ∑ c : Fin n, E r c = A r) →
            (∀ c : Fin n, ∑ r : Fin m, E r c = B c) →
            E = nwc m n A B) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro m n hmn A B hsum
      cases m with
      | zero =>
          refine ⟨⟨fun r => Fin.elim0 r, ?_⟩, ?_⟩
          · intro c
            have hB0 : ∑ c' : Fin n, B c' = 0 := by simpa using hsum.symm
            have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hB0
            have hBc := hall c (Finset.mem_univ c)
            simp [hBc]
          · intro E _ _ _
            ext r
            exact Fin.elim0 r
      | succ m =>
          cases n with
          | zero =>
              refine ⟨⟨?_, fun c => Fin.elim0 c⟩, ?_⟩
              · intro r
                have hA0 : ∑ r' : Fin (m + 1), A r' = 0 := by simpa using hsum
                have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hA0
                have hAr := hall r (Finset.mem_univ r)
                simp [hAr]
              · intro E _ _ _
                ext r c
                exact Fin.elim0 c
          | succ n =>
              rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
              by_cases hAB : A 0 ≤ B 0
              · let A' : Fin m → ℕ := fun r => A r.succ
                let B' : Fin (n + 1) → ℕ := Fin.cons (B 0 - A 0) (fun c => B c.succ)
                have hsum' : ∑ r : Fin m, A' r = ∑ c : Fin (n + 1), B' c := by
                  rw [Fin.sum_univ_succ]
                  simp only [A', B', Fin.cons_zero, Fin.cons_succ]
                  omega
                have hlt : m + (n + 1) < d := by omega
                obtain ⟨⟨hrow', hcol'⟩, huniq'⟩ := ih (m + (n + 1)) hlt m (n + 1) rfl A' B' hsum'
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · intro r
                  rw [nwc]
                  simp only [hAB, ↓reduceIte]
                  cases r using Fin.cases with
                  | zero =>
                      rw [Fin.sum_univ_succ]
                      simp
                  | succ r =>
                      simpa [A', B'] using hrow' r
                · intro c
                  rw [nwc]
                  simp only [hAB, ↓reduceIte]
                  rw [Fin.sum_univ_succ]
                  cases c using Fin.cases with
                  | zero =>
                      have hc0 := hcol' 0
                      dsimp only [A', B'] at hc0
                      simp only [Fin.cons_zero, Fin.cons_succ] at hc0 ⊢
                      omega
                  | succ c =>
                      have hcs := hcol' c.succ
                      dsimp only [A', B'] at hcs
                      simp only [Fin.cons_zero, Fin.cons_succ] at hcs ⊢
                      omega
                · intro E hadf hEr hEc
                  have htop_zero : ∀ c : Fin n, E 0 c.succ = 0 := by
                    intro c
                    by_contra hne
                    have hleft_zero : ∀ r : Fin m, E r.succ 0 = 0 := by
                      intro r
                      rcases hadf 0 r.succ 0 c.succ (Fin.succ_pos r) (Fin.succ_pos c) with h1 | h2
                      · exact absurd h1 hne
                      · exact h2
                    have hB0_eq : B 0 = E 0 0 := by
                      have hc0 := hEc 0
                      rw [Fin.sum_univ_succ] at hc0
                      have hsz : ∑ r : Fin m, E r.succ 0 = 0 :=
                        Finset.sum_eq_zero fun r _ => hleft_zero r
                      omega
                    have hA0_gt : E 0 0 < A 0 := by
                      have hr0 := hEr 0
                      rw [Fin.sum_univ_succ] at hr0
                      have hle : E 0 c.succ ≤ ∑ c' : Fin n, E 0 c'.succ :=
                        Finset.single_le_sum (f := fun c' : Fin n => E 0 c'.succ)
                          (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
                      omega
                    omega
                  have hE00 : E 0 0 = A 0 := by
                    have hr0 := hEr 0
                    rw [Fin.sum_univ_succ] at hr0
                    have hsz : ∑ c : Fin n, E 0 c.succ = 0 :=
                      Finset.sum_eq_zero fun c _ => htop_zero c
                    omega
                  let E' : Fin m → Fin (n + 1) → ℕ := fun r c => E r.succ c
                  have hadf' : IsAntiDiagFree E' := fun r₁ r₂ c₁ c₂ hr hc =>
                    hadf r₁.succ r₂.succ c₁ c₂ (Fin.succ_lt_succ_iff.mpr hr) hc
                  have hEr' : ∀ r : Fin m, ∑ c : Fin (n + 1), E' r c = A' r := fun r => hEr r.succ
                  have hEc' : ∀ c : Fin (n + 1), ∑ r : Fin m, E' r c = B' c := by
                    intro c
                    have hEc_c := hEc c
                    rw [Fin.sum_univ_succ] at hEc_c
                    cases c using Fin.cases with
                    | zero =>
                        simp only [B', E', Fin.cons_zero]
                        omega
                    | succ c =>
                        simp only [B', E', Fin.cons_succ]
                        have hz := htop_zero c
                        omega
                  have hE'_eq := huniq' E' hadf' hEr' hEc'
                  rw [nwc]
                  simp only [hAB, ↓reduceIte]
                  ext r c
                  cases r using Fin.cases with
                  | zero =>
                      cases c using Fin.cases with
                      | zero => simp [hE00]
                      | succ c => simp [htop_zero c]
                  | succ r =>
                      simpa [E', A', B'] using congr_fun (congr_fun hE'_eq r) c
              · have hBA : B 0 < A 0 := Nat.lt_of_not_le hAB
                let A' : Fin (m + 1) → ℕ := Fin.cons (A 0 - B 0) (fun r => A r.succ)
                let B' : Fin n → ℕ := fun c => B c.succ
                have hsum' : ∑ r : Fin (m + 1), A' r = ∑ c : Fin n, B' c := by
                  rw [Fin.sum_univ_succ]
                  simp only [A', B', Fin.cons_zero, Fin.cons_succ]
                  omega
                have hlt : (m + 1) + n < d := by omega
                obtain ⟨⟨hrow', hcol'⟩, huniq'⟩ := ih ((m + 1) + n) hlt (m + 1) n rfl A' B' hsum'
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · intro r
                  rw [nwc]
                  simp only [hAB, ↓reduceIte]
                  rw [Fin.sum_univ_succ]
                  cases r using Fin.cases with
                  | zero =>
                      have hr0 := hrow' 0
                      dsimp only [A', B'] at hr0
                      simp only [Fin.cons_zero, Fin.cons_succ] at hr0 ⊢
                      omega
                  | succ r =>
                      have hrs := hrow' r.succ
                      dsimp only [A', B'] at hrs
                      simp only [Fin.cons_zero, Fin.cons_succ] at hrs ⊢
                      omega
                · intro c
                  rw [nwc]
                  simp only [hAB, ↓reduceIte]
                  cases c using Fin.cases with
                  | zero =>
                      rw [Fin.sum_univ_succ]
                      simp
                  | succ c =>
                      simpa [A', B'] using hcol' c
                · intro E hadf hEr hEc
                  have hex_top : ∃ c₀ : Fin n, E 0 c₀.succ ≠ 0 := by
                    by_contra hall_zero
                    have htop0 : ∀ c : Fin n, E 0 c.succ = 0 := fun c =>
                      Classical.not_not.mp fun hne => hall_zero ⟨c, hne⟩
                    have hA0_eq : A 0 = E 0 0 := by
                      have hr0 := hEr 0
                      rw [Fin.sum_univ_succ] at hr0
                      have hsz : ∑ c : Fin n, E 0 c.succ = 0 :=
                        Finset.sum_eq_zero fun c _ => htop0 c
                      omega
                    have hE00_le : E 0 0 ≤ B 0 := by
                      have hc0 := hEc 0
                      rw [Fin.sum_univ_succ] at hc0
                      omega
                    omega
                  obtain ⟨c₀, hc₀⟩ := hex_top
                  have hleft_zero : ∀ r : Fin m, E r.succ 0 = 0 := by
                    intro r
                    rcases hadf 0 r.succ 0 c₀.succ (Fin.succ_pos r) (Fin.succ_pos c₀) with h1 | h2
                    · exact absurd h1 hc₀
                    · exact h2
                  have hE00 : E 0 0 = B 0 := by
                    have hc0 := hEc 0
                    rw [Fin.sum_univ_succ] at hc0
                    have hsz : ∑ r : Fin m, E r.succ 0 = 0 :=
                      Finset.sum_eq_zero fun r _ => hleft_zero r
                    omega
                  let E' : Fin (m + 1) → Fin n → ℕ := fun r c => E r c.succ
                  have hadf' : IsAntiDiagFree E' := fun r₁ r₂ c₁ c₂ hr hc =>
                    hadf r₁ r₂ c₁.succ c₂.succ hr (Fin.succ_lt_succ_iff.mpr hc)
                  have hEr' : ∀ r : Fin (m + 1), ∑ c : Fin n, E' r c = A' r := by
                    intro r
                    have hEr_r := hEr r
                    rw [Fin.sum_univ_succ] at hEr_r
                    cases r using Fin.cases with
                    | zero =>
                        simp only [A', E', Fin.cons_zero]
                        omega
                    | succ r =>
                        simp only [A', E', Fin.cons_succ]
                        have hz := hleft_zero r
                        omega
                  have hEc' : ∀ c : Fin n, ∑ r : Fin (m + 1), E' r c = B' c := fun c => hEc c.succ
                  have hE'_eq := huniq' E' hadf' hEr' hEc'
                  rw [nwc]
                  simp only [hAB, ↓reduceIte]
                  ext r c
                  cases c using Fin.cases with
                  | zero =>
                      cases r using Fin.cases with
                      | zero => simp [hE00]
                      | succ r => simp [hleft_zero r]
                  | succ c =>
                      simpa [E', A', B'] using congr_fun (congr_fun hE'_eq r) c

/-- **Universal Pointwise Upper Envelope `d_k(n)^2 ≤ d_{k^2}(n)`**:
Every pair of `k`-fold factorizations lifts injectively via the Fréchet–Northwest-Corner transport
matrix to a `k^2`-fold factorization, proving `d_k(n)^2 ≤ d_{k^2}(n)` for all `k, n : ℕ`. -/
theorem piltzDivisor_sq_le_sq_order (k n : ℕ) :
    (piltzDivisor k n) ^ 2 ≤ piltzDivisor (k * k) n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp only [zero_mul, piltzDivisor_zero_left]
      split_ifs <;> simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hkk1 : 1 ≤ k * k := Nat.mul_pos hk1 hk1
      induction n using Nat.recOnPosPrimePosCoprime with
      | zero => exact absurd rfl hn0
      | one => simp
      | prime_pow p e hp _he =>
          rw [piltzDivisor_prime_pow hk1 hp e, piltzDivisor_prime_pow hkk1 hp e]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
          clear hk1
          have hcard_k : Nat.choose (e + (m + 1) - 1) ((m + 1) - 1) =
              (compFinset (m + 1) e).card := by
            simp only [Nat.add_sub_cancel]
            exact (card_compFinset m e).symm
          have hkk_eq : (m + 1) * (m + 1) = (m * m + 2 * m) + 1 := by ring
          have hcard_kk :
              Nat.choose (e + (m + 1) * (m + 1) - 1) ((m + 1) * (m + 1) - 1) =
                (matCompFinset (m + 1) (m + 1) e).card := by
            rw [card_matCompFinset, hkk_eq]
            simp only [Nat.add_sub_cancel]
            exact (card_compFinset (m * m + 2 * m) e).symm
          rw [hcard_k, hcard_kk, sq, ← Finset.card_product]
          refine Finset.card_le_card_of_injOn
            (fun pq : (Fin (m + 1) → ℕ) × (Fin (m + 1) → ℕ) => nwc (m + 1) (m + 1) pq.1 pq.2)
            ?_ ?_
          · intro pq hpq
            rw [Finset.mem_coe, Finset.mem_product, mem_compFinset, mem_compFinset] at hpq
            rw [Finset.mem_coe, mem_matCompFinset]
            have hmarg := (nwc_marginals_and_unique ((m + 1) + (m + 1)) (m + 1) (m + 1) rfl
              pq.1 pq.2 (hpq.1.trans hpq.2.symm)).1
            have hcongr :
                ∑ r : Fin (m + 1), ∑ c : Fin (m + 1), nwc (m + 1) (m + 1) pq.1 pq.2 r c =
                  ∑ r : Fin (m + 1), pq.1 r :=
              Finset.sum_congr rfl fun r _ => hmarg.1 r
            rw [hcongr, hpq.1]
          · intro pq₁ hpq₁ pq₂ hpq₂ heq
            dsimp only at heq
            rw [Finset.mem_coe, Finset.mem_product, mem_compFinset, mem_compFinset] at hpq₁ hpq₂
            have hm₁ := (nwc_marginals_and_unique ((m + 1) + (m + 1)) (m + 1) (m + 1) rfl
              pq₁.1 pq₁.2 (hpq₁.1.trans hpq₁.2.symm)).1
            have hm₂ := (nwc_marginals_and_unique ((m + 1) + (m + 1)) (m + 1) (m + 1) rfl
              pq₂.1 pq₂.2 (hpq₂.1.trans hpq₂.2.symm)).1
            ext r
            · rw [← hm₁.1 r, ← hm₂.1 r, heq]
            · rw [← hm₁.2 r, ← hm₂.2 r, heq]
      | coprime a b ha hb hcop iha ihb =>
          rw [piltzDivisor_mul_of_coprime k hcop, piltzDivisor_mul_of_coprime (k * k) hcop,
            mul_pow]
          exact Nat.mul_le_mul (iha (by omega)) (ihb (by omega))

/-! ### Part 3B: Greedy Anti-Diagonal Minor Elimination -/

/-- Equivalence between `2 × 2` minor index quadruples `((r₁, r₂), (c₁, c₂))` and `Fin ((k * k) * (k * k))`. -/
def quadEquiv (k : ℕ) : ((Fin k × Fin k) × (Fin k × Fin k)) ≃ Fin ((k * k) * (k * k)) :=
  (Equiv.prodCongr finProdFinEquiv finProdFinEquiv).trans finProdFinEquiv

/-- Decode a linear minor index `idx : Fin ((k * k) * (k * k))` into `((r₁, r₂), (c₁, c₂))`. -/
def decodeQuad {k : ℕ} (idx : Fin ((k * k) * (k * k))) : (Fin k × Fin k) × (Fin k × Fin k) :=
  (quadEquiv k).symm idx

/-- Reconstruct a `k × k` matrix from a reduced matrix `Estar` and an extracted anti-diagonal
multiplicity vector `Z : Fin ((k * k) * (k * k)) → ℕ`. -/
def reconstructMat {k : ℕ} (Z : Fin ((k * k) * (k * k)) → ℕ) (Estar : Fin k → Fin k → ℕ) :
    Fin k → Fin k → ℕ :=
  fun r c =>
    Estar r c +
      (∑ idx : Fin ((k * k) * (k * k)),
        if (decodeQuad idx).1.1 = r ∧ (decodeQuad idx).2.2 = c then Z idx else 0) +
      (∑ idx : Fin ((k * k) * (k * k)),
        if (decodeQuad idx).1.2 = r ∧ (decodeQuad idx).2.1 = c then Z idx else 0)

theorem reconstructMat_zero {k : ℕ} (Estar : Fin k → Fin k → ℕ) :
    reconstructMat (fun _ => 0) Estar = Estar := by
  ext r c
  simp [reconstructMat]

theorem reconstructMat_add {k : ℕ} (Z₁ Z₂ : Fin ((k * k) * (k * k)) → ℕ)
    (Estar : Fin k → Fin k → ℕ) :
    reconstructMat (fun idx => Z₁ idx + Z₂ idx) Estar =
      reconstructMat Z₂ (reconstructMat Z₁ Estar) := by
  ext r c
  unfold reconstructMat
  have h1 :
      (∑ idx : Fin ((k * k) * (k * k)),
        if (decodeQuad idx).1.1 = r ∧ (decodeQuad idx).2.2 = c then Z₁ idx + Z₂ idx else 0) =
      (∑ idx : Fin ((k * k) * (k * k)),
        if (decodeQuad idx).1.1 = r ∧ (decodeQuad idx).2.2 = c then Z₁ idx else 0) +
      (∑ idx : Fin ((k * k) * (k * k)),
        if (decodeQuad idx).1.1 = r ∧ (decodeQuad idx).2.2 = c then Z₂ idx else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    split_ifs <;> omega
  have h2 :
      (∑ idx : Fin ((k * k) * (k * k)),
        if (decodeQuad idx).1.2 = r ∧ (decodeQuad idx).2.1 = c then Z₁ idx + Z₂ idx else 0) =
      (∑ idx : Fin ((k * k) * (k * k)),
        if (decodeQuad idx).1.2 = r ∧ (decodeQuad idx).2.1 = c then Z₁ idx else 0) +
      (∑ idx : Fin ((k * k) * (k * k)),
        if (decodeQuad idx).1.2 = r ∧ (decodeQuad idx).2.1 = c then Z₂ idx else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ => ?_
    split_ifs <;> omega
  rw [h1, h2]
  omega

/-- Total entry sum of `reconstructMat Z Estar` equals `(∑_{r, c} Estar r c) + 2 * ∑_{idx} Z idx`. -/
theorem sum_reconstructMat {k : ℕ} (Z : Fin ((k * k) * (k * k)) → ℕ)
    (Estar : Fin k → Fin k → ℕ) :
    (∑ r : Fin k, ∑ c : Fin k, reconstructMat Z Estar r c) =
      (∑ r : Fin k, ∑ c : Fin k, Estar r c) + 2 * (∑ idx : Fin ((k * k) * (k * k)), Z idx) := by
  unfold reconstructMat
  simp_rw [Finset.sum_add_distrib]
  have hfirst :
      (∑ r : Fin k, ∑ c : Fin k, ∑ idx : Fin ((k * k) * (k * k)),
        if (decodeQuad idx).1.1 = r ∧ (decodeQuad idx).2.2 = c then Z idx else 0) =
      ∑ idx : Fin ((k * k) * (k * k)), Z idx := by
    have hswap1 :
        (∑ r : Fin k, ∑ c : Fin k, ∑ idx : Fin ((k * k) * (k * k)),
          if (decodeQuad idx).1.1 = r ∧ (decodeQuad idx).2.2 = c then Z idx else 0) =
        ∑ idx : Fin ((k * k) * (k * k)), ∑ r : Fin k, ∑ c : Fin k,
          if (decodeQuad idx).1.1 = r ∧ (decodeQuad idx).2.2 = c then Z idx else 0 := by
      conv_lhs =>
        arg 2
        ext r
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap1]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.sum_eq_single (decodeQuad idx).1.1]
    · rw [Finset.sum_eq_single (decodeQuad idx).2.2]
      · simp
      · intro c _ hc; simp [hc.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hr.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hsecond :
      (∑ r : Fin k, ∑ c : Fin k, ∑ idx : Fin ((k * k) * (k * k)),
        if (decodeQuad idx).1.2 = r ∧ (decodeQuad idx).2.1 = c then Z idx else 0) =
      ∑ idx : Fin ((k * k) * (k * k)), Z idx := by
    have hswap2 :
        (∑ r : Fin k, ∑ c : Fin k, ∑ idx : Fin ((k * k) * (k * k)),
          if (decodeQuad idx).1.2 = r ∧ (decodeQuad idx).2.1 = c then Z idx else 0) =
        ∑ idx : Fin ((k * k) * (k * k)), ∑ r : Fin k, ∑ c : Fin k,
          if (decodeQuad idx).1.2 = r ∧ (decodeQuad idx).2.1 = c then Z idx else 0 := by
      conv_lhs =>
        arg 2
        ext r
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hswap2]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Finset.sum_eq_single (decodeQuad idx).1.2]
    · rw [Finset.sum_eq_single (decodeQuad idx).2.1]
      · simp
      · intro c _ hc; simp [hc.symm]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · intro r _ hr
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [hr.symm]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hfirst, hsecond]
  omega

/-- The set of active anti-diagonal `2 × 2` minor indices of `E`. -/
def activeMinorIndices {k : ℕ} (E : Fin k → Fin k → ℕ) : Finset (Fin ((k * k) * (k * k))) :=
  Finset.univ.filter fun idx =>
    let q := decodeQuad idx
    q.1.1 < q.1.2 ∧ q.2.1 < q.2.2 ∧ 0 < E q.1.1 q.2.2 ∧ 0 < E q.1.2 q.2.1

theorem isAntiDiagFree_of_activeMinorIndices_empty {k : ℕ} {E : Fin k → Fin k → ℕ}
    (hempty : ¬ (activeMinorIndices E).Nonempty) :
    IsAntiDiagFree E := by
  intro r₁ r₂ c₁ c₂ hr hc
  by_contra hboth
  rcases not_or.mp hboth with ⟨h1, h2⟩
  let idx : Fin ((k * k) * (k * k)) := quadEquiv k ((r₁, r₂), (c₁, c₂))
  have hmem : idx ∈ activeMinorIndices E := by
    unfold activeMinorIndices
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ idx, ?_⟩
    have hdec : decodeQuad idx = ((r₁, r₂), (c₁, c₂)) := by
      unfold decodeQuad
      simp [idx]
    rw [hdec]
    exact ⟨hr, hc, Nat.pos_of_ne_zero h1, Nat.pos_of_ne_zero h2⟩
  exact hempty ⟨idx, hmem⟩

/-- Fuel-bounded greedy anti-diagonal minor elimination on `k × k` exponent matrices. -/
def antiDiagReduce {k : ℕ} :
    ℕ → (Fin k → Fin k → ℕ) → (Fin ((k * k) * (k * k)) → ℕ) × (Fin k → Fin k → ℕ)
  | 0, E => (fun _ => 0, E)
  | f + 1, E =>
      if h : (activeMinorIndices E).Nonempty then
        let idx₀ := (activeMinorIndices E).min' h
        let q := decodeQuad idx₀
        let E' : Fin k → Fin k → ℕ := fun r c =>
          E r c - (if q.1.1 = r ∧ q.2.2 = c then 1 else 0) -
            (if q.1.2 = r ∧ q.2.1 = c then 1 else 0)
        let res := antiDiagReduce f E'
        (fun idx => res.1 idx + (if idx = idx₀ then 1 else 0), res.2)
      else
        (fun _ => 0, E)

/-- Whenever `∑_{r, c} E r c ≤ f`, `antiDiagReduce f E = (Z, Estar)` terminates at an
anti-diagonal-free matrix `Estar` satisfying `reconstructMat Z Estar = E`. -/
theorem antiDiagReduce_spec {k : ℕ} :
    ∀ (f : ℕ) (E : Fin k → Fin k → ℕ),
      (∑ r : Fin k, ∑ c : Fin k, E r c) ≤ f →
        reconstructMat (antiDiagReduce f E).1 (antiDiagReduce f E).2 = E ∧
          IsAntiDiagFree (antiDiagReduce f E).2 := by
  intro f
  induction f with
  | zero =>
      intro E hsum
      simp only [antiDiagReduce, reconstructMat_zero, true_and]
      apply isAntiDiagFree_of_activeMinorIndices_empty
      intro ⟨idx₀, hmem⟩
      unfold activeMinorIndices at hmem
      rw [Finset.mem_filter] at hmem
      set q := decodeQuad idx₀
      have hne_row : q.1.1 ≠ q.1.2 := ne_of_lt hmem.2.1
      have hr1 : E q.1.1 q.2.2 ≤ ∑ c : Fin k, E q.1.1 c :=
        Finset.single_le_sum (f := fun c : Fin k => E q.1.1 c)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.2.2)
      have hr2 : E q.1.2 q.2.1 ≤ ∑ c : Fin k, E q.1.2 c :=
        Finset.single_le_sum (f := fun c : Fin k => E q.1.2 c)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.2.1)
      have hpair :
          (∑ c : Fin k, E q.1.1 c) + (∑ c : Fin k, E q.1.2 c) ≤
            ∑ r : Fin k, ∑ c : Fin k, E r c := by
        have hsub : ({q.1.1, q.1.2} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun r : Fin k => ∑ c : Fin k, E r c) (fun _ _ _ => Nat.zero_le _)
        rwa [Finset.sum_pair hne_row] at hle
      have h1 : 0 < E q.1.1 q.2.2 := hmem.2.2.2.1
      have h2 : 0 < E q.1.2 q.2.1 := hmem.2.2.2.2
      omega
  | succ f ih =>
      intro E hsum
      unfold antiDiagReduce
      by_cases h : (activeMinorIndices E).Nonempty
      · simp only [h, ↓reduceDIte]
        set idx₀ := (activeMinorIndices E).min' h
        have hmem : idx₀ ∈ activeMinorIndices E := Finset.min'_mem _ h
        unfold activeMinorIndices at hmem
        rw [Finset.mem_filter] at hmem
        set q := decodeQuad idx₀
        let E' : Fin k → Fin k → ℕ := fun r c =>
          E r c - (if q.1.1 = r ∧ q.2.2 = c then 1 else 0) -
            (if q.1.2 = r ∧ q.2.1 = c then 1 else 0)
        let Zstep : Fin ((k * k) * (k * k)) → ℕ := fun idx => if idx = idx₀ then 1 else 0
        have hrec_step : reconstructMat Zstep E' = E := by
          ext r c
          unfold reconstructMat Zstep E'
          have hsum1 :
              (∑ idx : Fin ((k * k) * (k * k)),
                if (decodeQuad idx).1.1 = r ∧ (decodeQuad idx).2.2 = c
                then (if idx = idx₀ then 1 else 0) else 0) =
              if q.1.1 = r ∧ q.2.2 = c then 1 else 0 := by
            rw [Finset.sum_eq_single idx₀]
            · simp [q]
            · intro idx _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot
          have hsum2 :
              (∑ idx : Fin ((k * k) * (k * k)),
                if (decodeQuad idx).1.2 = r ∧ (decodeQuad idx).2.1 = c
                then (if idx = idx₀ then 1 else 0) else 0) =
              if q.1.2 = r ∧ q.2.1 = c then 1 else 0 := by
            rw [Finset.sum_eq_single idx₀]
            · simp [q]
            · intro idx _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ idx₀) hnot
          rw [hsum1, hsum2]
          have hlt_row : q.1.1 < q.1.2 := hmem.2.1
          have hpos1 : 0 < E q.1.1 q.2.2 := hmem.2.2.2.1
          have hpos2 : 0 < E q.1.2 q.2.1 := hmem.2.2.2.2
          by_cases hc1 : q.1.1 = r ∧ q.2.2 = c
          · have hnot2 : ¬ (q.1.2 = r ∧ q.2.1 = c) := by
              intro hc2
              have : q.1.1 = q.1.2 := hc1.1.trans hc2.1.symm
              exact (ne_of_lt hlt_row) this
            rcases hc1 with ⟨rfl, rfl⟩
            simp only [and_self, ↓reduceIte, hnot2]
            omega
          · simp only [hc1, ↓reduceIte]
            by_cases hc2 : q.1.2 = r ∧ q.2.1 = c
            · rcases hc2 with ⟨rfl, rfl⟩
              simp only [and_self, ↓reduceIte]
              omega
            · simp [hc2]
        have hsum_E' : (∑ r : Fin k, ∑ c : Fin k, E' r c) ≤ f := by
          have htot := sum_reconstructMat Zstep E'
          rw [hrec_step] at htot
          have hZstep_sum : ∑ idx : Fin ((k * k) * (k * k)), Zstep idx = 1 := by
            unfold Zstep
            simp
          rw [hZstep_sum] at htot
          omega
        obtain ⟨hrec_ih, hadf_ih⟩ := ih E' hsum_E'
        refine ⟨?_, hadf_ih⟩
        change reconstructMat (fun idx => (antiDiagReduce f E').1 idx + Zstep idx)
          (antiDiagReduce f E').2 = E
        rw [reconstructMat_add, hrec_ih, hrec_step]
      · simp only [h, ↓reduceDIte, reconstructMat_zero, true_and]
        exact isAntiDiagFree_of_activeMinorIndices_empty h

/-- Prime-power anti-diagonal elimination inequality: for `k ≥ 1`, prime `p`, and `e : ℕ`,
`d_{k^2}(p^e) ≤ ∑_{j=0}^{⌊e / 2⌋} d_{k^4}(p^j) · d_k(p^{e - 2 j})^2`. -/
theorem piltzDivisor_prime_pow_sq_order_le {k : ℕ} (hk : 1 ≤ k) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    piltzDivisor (k * k) (p ^ e) ≤
      ∑ j ∈ Finset.range (e / 2 + 1),
        piltzDivisor ((k * k) * (k * k)) (p ^ j) * (piltzDivisor k (p ^ (e - 2 * j))) ^ 2 := by
  have hkk1 : 1 ≤ k * k := Nat.mul_pos hk hk
  have hM1 : 1 ≤ (k * k) * (k * k) := Nat.mul_pos hkk1 hkk1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  let K := m + 1
  let M := (K * K) * (K * K)
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have hKK1 : 1 ≤ K * K := Nat.mul_pos hK1 hK1
  have hMM1 : 1 ≤ M := Nat.mul_pos hKK1 hKK1
  have hKK_eq : K * K = (K * K - 1) + 1 := (Nat.sub_add_cancel hKK1).symm
  have hM_eq : M = (M - 1) + 1 := (Nat.sub_add_cancel hMM1).symm
  have heKK : e + K * K - 1 = e + (K * K - 1) := by omega
  have hcard_lhs : piltzDivisor (K * K) (p ^ e) = (matCompFinset K K e).card := by
    rw [piltzDivisor_prime_pow hKK1 hp e, heKK, card_matCompFinset,
      ← card_compFinset (K * K - 1) e, ← hKK_eq]
  let Target : Finset ((j : ℕ) × ((Fin M → ℕ) × ((Fin K → ℕ) × (Fin K → ℕ)))) :=
    (Finset.range (e / 2 + 1)).sigma fun j =>
      compFinset M j ×ˢ (compFinset K (e - 2 * j) ×ˢ compFinset K (e - 2 * j))
  have hcard_rhs :
      Target.card =
        ∑ j ∈ Finset.range (e / 2 + 1),
          piltzDivisor M (p ^ j) * (piltzDivisor K (p ^ (e - 2 * j))) ^ 2 := by
    dsimp [Target]
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.card_product, Finset.card_product, ← sq]
    have hcM : (compFinset M j).card = piltzDivisor M (p ^ j) := by
      have hjM : j + M - 1 = j + (M - 1) := by omega
      rw [piltzDivisor_prime_pow hMM1 hp j, hjM, ← card_compFinset (M - 1) j, ← hM_eq]
    have hcK : (compFinset K (e - 2 * j)).card = piltzDivisor K (p ^ (e - 2 * j)) := by
      rw [piltzDivisor_prime_pow hK1 hp (e - 2 * j)]
      dsimp [K]
      exact card_compFinset m (e - 2 * j)
    rw [hcM, hcK]
  rw [hcard_lhs, ← hcard_rhs]
  let Φ : (Fin K → Fin K → ℕ) →
      (j : ℕ) × ((Fin M → ℕ) × ((Fin K → ℕ) × (Fin K → ℕ))) := fun E =>
    let res := antiDiagReduce e E
    ⟨∑ idx : Fin M, res.1 idx,
      (res.1, (fun r => ∑ c : Fin K, res.2 r c, fun c => ∑ r : Fin K, res.2 r c))⟩
  refine Finset.card_le_card_of_injOn Φ ?_ ?_
  · intro E hE
    rw [Finset.mem_coe, mem_matCompFinset] at hE
    rw [Finset.mem_coe]
    dsimp only [Target, Φ]
    obtain ⟨hrec, _⟩ := antiDiagReduce_spec e E hE.le
    have htot := sum_reconstructMat (antiDiagReduce e E).1 (antiDiagReduce e E).2
    rw [hrec, hE] at htot
    set j := ∑ idx : Fin M, (antiDiagReduce e E).1 idx
    have hj_le : 2 * j ≤ e := by omega
    have hEstar_sum : ∑ r : Fin K, ∑ c : Fin K, (antiDiagReduce e E).2 r c = e - 2 * j := by
      omega
    have hEstar_col : ∑ c : Fin K, ∑ r : Fin K, (antiDiagReduce e E).2 r c = e - 2 * j := by
      rw [Finset.sum_comm]
      exact hEstar_sum
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_product,
      mem_compFinset, mem_compFinset, mem_compFinset]
    dsimp only
    exact ⟨by omega, rfl, hEstar_sum, hEstar_col⟩
  · intro E₁ hE₁ E₂ hE₂ hΦ
    rw [Finset.mem_coe, mem_matCompFinset] at hE₁ hE₂
    dsimp only [Φ] at hΦ
    have h1 := antiDiagReduce_spec e E₁ hE₁.le
    have h2 := antiDiagReduce_spec e E₂ hE₂.le
    set res₁ := antiDiagReduce e E₁
    set res₂ := antiDiagReduce e E₂
    have hpair_eq :
        (res₁.1, (fun r => ∑ c : Fin K, res₁.2 r c, fun c => ∑ r : Fin K, res₁.2 r c)) =
          (res₂.1, (fun r => ∑ c : Fin K, res₂.2 r c, fun c => ∑ r : Fin K, res₂.2 r c)) :=
      (Sigma.mk.inj_iff.mp hΦ).2 |> eq_of_heq
    have hZ_eq : res₁.1 = res₂.1 := (Prod.mk.inj hpair_eq).1
    have hA_eq : (fun r => ∑ c : Fin K, res₁.2 r c) = (fun r => ∑ c : Fin K, res₂.2 r c) :=
      (Prod.mk.inj (Prod.mk.inj hpair_eq).2).1
    have hB_eq : (fun c => ∑ r : Fin K, res₁.2 r c) = (fun c => ∑ r : Fin K, res₂.2 r c) :=
      (Prod.mk.inj (Prod.mk.inj hpair_eq).2).2
    have hsum₁ :
        (∑ r : Fin K, ∑ c : Fin K, res₁.2 r c) = (∑ c : Fin K, ∑ r : Fin K, res₁.2 r c) :=
      Finset.sum_comm
    have hnwc₁ := (nwc_marginals_and_unique (K + K) K K rfl
      (fun r => ∑ c : Fin K, res₁.2 r c) (fun c => ∑ r : Fin K, res₁.2 r c) hsum₁).2
      res₁.2 h1.2 (fun _ => rfl) (fun _ => rfl)
    have hsum₂ :
        (∑ r : Fin K, ∑ c : Fin K, res₂.2 r c) = (∑ c : Fin K, ∑ r : Fin K, res₂.2 r c) :=
      Finset.sum_comm
    have hnwc₂ := (nwc_marginals_and_unique (K + K) K K rfl
      (fun r => ∑ c : Fin K, res₂.2 r c) (fun c => ∑ r : Fin K, res₂.2 r c) hsum₂).2
      res₂.2 h2.2 (fun _ => rfl) (fun _ => rfl)
    have hEstar_eq : res₁.2 = res₂.2 := by
      rw [hnwc₁, hnwc₂, hA_eq, hB_eq]
    rw [← h1.1, ← h2.1, hZ_eq, hEstar_eq]

/-- The square-supported sequence `n ↦ d_M(√n)` if `n` is a positive square, else `0`. -/
def squareSupportedDivisor (M n : ℕ) : ℕ :=
  if n = 0 then 0
  else if (Nat.sqrt n) * (Nat.sqrt n) = n then piltzDivisor M (Nat.sqrt n)
  else 0

/-- `toArithmeticFunction (squareSupportedDivisor M)` is multiplicative. -/
theorem isMultiplicative_squareSupportedDivisor (M : ℕ) :
    ArithmeticFunction.IsMultiplicative (toArithmeticFunction (squareSupportedDivisor M)) := by
  refine ⟨?_, ?_⟩
  · simp [toArithmeticFunction, squareSupportedDivisor]
  · intro u v hcop
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · rcases eq_or_ne v 0 with rfl | hv0
      · simp
      · have huv0 : u * v ≠ 0 := mul_ne_zero hu0 hv0
        simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, squareSupportedDivisor,
          hu0, hv0, huv0, ↓reduceIte]
        by_cases hsu : Nat.sqrt u * Nat.sqrt u = u
        · by_cases hsv : Nat.sqrt v * Nat.sqrt v = v
          · have hsuv : (Nat.sqrt u * Nat.sqrt v) * (Nat.sqrt u * Nat.sqrt v) = u * v := by
              calc
                (Nat.sqrt u * Nat.sqrt v) * (Nat.sqrt u * Nat.sqrt v)
                    = (Nat.sqrt u * Nat.sqrt u) * (Nat.sqrt v * Nat.sqrt v) := by ring
                _ = u * v := by rw [hsu, hsv]
            have hsqrt_uv : Nat.sqrt (u * v) = Nat.sqrt u * Nat.sqrt v := by
              rw [← hsuv, Nat.sqrt_eq]
            have hcop_sqrt : Nat.Coprime (Nat.sqrt u) (Nat.sqrt v) := by
              have hc : Nat.Coprime (Nat.sqrt u * Nat.sqrt u) (Nat.sqrt v * Nat.sqrt v) := by
                rwa [hsu, hsv]
              exact hc.coprime_mul_left.coprime_mul_left_right
            rw [hsqrt_uv]
            simp only [hsuv, hsu, hsv, ↓reduceIte]
            exact piltzDivisor_mul_of_coprime M hcop_sqrt
          · have hnot_uv : Nat.sqrt (u * v) * Nat.sqrt (u * v) ≠ u * v := by
              intro huv_sq
              have hvu : v * u = (Nat.sqrt (u * v)) ^ 2 := by rw [mul_comm, sq, huv_sq]
              have hunit : IsUnit (GCDMonoid.gcd v u) := Nat.isUnit_iff.mpr hcop.symm
              obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow hunit hvu
              rw [sq] at hd
              have : Nat.sqrt v = d := by rw [hd, Nat.sqrt_eq]
              apply hsv
              rw [this, ← hd]
            simp [hnot_uv, hsv]
        · have hnot_uv : Nat.sqrt (u * v) * Nat.sqrt (u * v) ≠ u * v := by
            intro huv_sq
            have huv_pow : u * v = (Nat.sqrt (u * v)) ^ 2 := by rw [sq, huv_sq]
            have hunit : IsUnit (GCDMonoid.gcd u v) := Nat.isUnit_iff.mpr hcop
            obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow hunit huv_pow
            rw [sq] at hd
            have : Nat.sqrt u = d := by rw [hd, Nat.sqrt_eq]
            apply hsu
            rw [this, ← hd]
          simp [hnot_uv, hsu]

/-- `toArithmeticFunction (fun a => (piltzDivisor k a)^2)` is multiplicative. -/
theorem isMultiplicative_piltzDivisor_sq (k : ℕ) :
    ArithmeticFunction.IsMultiplicative
      (toArithmeticFunction (fun a : ℕ => (piltzDivisor k a) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · simp [toArithmeticFunction]
  · intro u v hcop
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    · rcases eq_or_ne v 0 with rfl | hv0
      · simp
      · have huv0 : u * v ≠ 0 := mul_ne_zero hu0 hv0
        simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, hu0, hv0, huv0, ↓reduceIte,
          piltzDivisor_mul_of_coprime k hcop, mul_pow]

/-- **Universal Pointwise Square-Weighted Convolution Dominance**:
For every `k ≥ 1` and `n ≥ 1`,
`d_{k^2}(n) ≤ ∑_{(d, a) ∈ n.divisorsAntidiagonal} squareSupportedDivisor (k^4) d * d_k(a)^2`. -/
theorem piltzDivisor_sq_order_le_square_conv {k : ℕ} (hk : 1 ≤ k) {n : ℕ} (hn0 : n ≠ 0) :
    piltzDivisor (k * k) n ≤
      (toArithmeticFunction (squareSupportedDivisor ((k * k) * (k * k))) *
        toArithmeticFunction (fun a : ℕ => (piltzDivisor k a) ^ 2)) n := by
  let M := (k * k) * (k * k)
  let G : ArithmeticFunction ℕ :=
    toArithmeticFunction (squareSupportedDivisor M) *
      toArithmeticFunction (fun a : ℕ => (piltzDivisor k a) ^ 2)
  have hG_mult : ArithmeticFunction.IsMultiplicative G :=
    (isMultiplicative_squareSupportedDivisor M).mul (isMultiplicative_piltzDivisor_sq k)
  change piltzDivisor (k * k) n ≤ G n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd rfl hn0
  | one =>
      rw [piltzDivisor_one_right, hG_mult.1]
  | prime_pow p e hp _he =>
      calc
        piltzDivisor (k * k) (p ^ e)
            ≤ ∑ j ∈ Finset.range (e / 2 + 1),
                piltzDivisor M (p ^ j) * (piltzDivisor k (p ^ (e - 2 * j))) ^ 2 :=
            piltzDivisor_prime_pow_sq_order_le hk hp e
        _ ≤ G (p ^ e) := by
            change _ ≤ ∑ q ∈ (p ^ e).divisorsAntidiagonal,
              toArithmeticFunction (squareSupportedDivisor M) q.1 *
                toArithmeticFunction (fun a : ℕ => (piltzDivisor k a) ^ 2) q.2
            let φ : ℕ → ℕ × ℕ := fun j => (p ^ (2 * j), p ^ (e - 2 * j))
            have hinj : Set.InjOn φ (Finset.range (e / 2 + 1)) := by
              intro j₁ hj₁ j₂ hj₂ heq
              have hpow_eq : p ^ (2 * j₁) = p ^ (2 * j₂) := congr_arg Prod.fst heq
              have h2eq := Nat.pow_right_injective hp.two_le hpow_eq
              omega
            have hmaps : ∀ j ∈ Finset.range (e / 2 + 1), φ j ∈ (p ^ e).divisorsAntidiagonal := by
              intro j hj
              rw [Finset.mem_range] at hj
              rw [Nat.mem_divisorsAntidiagonal]
              refine ⟨?_, pow_ne_zero e hp.ne_zero⟩
              dsimp [φ]
              rw [← pow_add]
              congr 1
              omega
            have hval :
                ∀ j ∈ Finset.range (e / 2 + 1),
                  piltzDivisor M (p ^ j) * (piltzDivisor k (p ^ (e - 2 * j))) ^ 2 =
                    toArithmeticFunction (squareSupportedDivisor M) (φ j).1 *
                      toArithmeticFunction (fun a : ℕ => (piltzDivisor k a) ^ 2) (φ j).2 := by
              intro j _
              have hp1_ne : p ^ (2 * j) ≠ 0 := pow_ne_zero _ hp.ne_zero
              have hp2_ne : p ^ (e - 2 * j) ≠ 0 := pow_ne_zero _ hp.ne_zero
              have hsq_eq : (p ^ j) * (p ^ j) = p ^ (2 * j) := by
                rw [← pow_add]; congr 1; omega
              have hsqrt : Nat.sqrt (p ^ (2 * j)) = p ^ j := by
                rw [← hsq_eq, Nat.sqrt_eq]
              simp only [φ, toArithmeticFunction, ArithmeticFunction.coe_mk,
                squareSupportedDivisor, hp1_ne, hp2_ne, ↓reduceIte, hsqrt, hsq_eq]
            rw [Finset.sum_congr rfl hval,
              ← Finset.sum_image
                (f := fun q : ℕ × ℕ =>
                  toArithmeticFunction (squareSupportedDivisor M) q.1 *
                    toArithmeticFunction (fun a : ℕ => (piltzDivisor k a) ^ 2) q.2) hinj]
            refine Finset.sum_le_sum_of_subset (fun q hq => ?_)
            rcases Finset.mem_image.mp hq with ⟨j, hj, rfl⟩
            exact hmaps j hj
  | coprime a b ha hb hcop iha ihb =>
      rw [piltzDivisor_mul_of_coprime (k * k) hcop, hG_mult.2 hcop]
      exact Nat.mul_le_mul (iha (by omega)) (ihb (by omega))

/-- Summatory form of the square-weighted convolution dominance: for all `k ≥ 1` and `N : ℕ`,
`∑_{n=1}^N d_{k^2}(n) ≤ ∑_{m=1}^N d_{k^4}(m) · ∑_{a=1}^{⌊N / m^2⌋} d_k(a)^2`. -/
theorem piltzDivisor_sq_order_sum_le_square_weighted_sum {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, piltzDivisor (k * k) n ≤
      ∑ m ∈ Finset.Icc 1 N,
        piltzDivisor ((k * k) * (k * k)) m *
          ∑ a ∈ Finset.Icc 1 (N / (m * m)), (piltzDivisor k a) ^ 2 := by
  let M := (k * k) * (k * k)
  have h1 :
      ∑ n ∈ Finset.Icc 1 N, piltzDivisor (k * k) n ≤
        ∑ n ∈ Finset.Icc 1 N,
          ∑ q ∈ n.divisorsAntidiagonal,
            toArithmeticFunction (squareSupportedDivisor M) q.1 *
              toArithmeticFunction (fun a : ℕ => (piltzDivisor k a) ^ 2) q.2 := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
    exact piltzDivisor_sq_order_le_square_conv hk hn0
  refine h1.trans ?_
  let S_lhs := ((Finset.Icc 1 N).sigma fun n => n.divisorsAntidiagonal).filter
    fun s => (Nat.sqrt s.2.1) * (Nat.sqrt s.2.1) = s.2.1
  have hlhs_eq :
      (∑ n ∈ Finset.Icc 1 N,
        ∑ q ∈ n.divisorsAntidiagonal,
          toArithmeticFunction (squareSupportedDivisor M) q.1 *
            toArithmeticFunction (fun a : ℕ => (piltzDivisor k a) ^ 2) q.2) =
      ∑ s ∈ S_lhs, piltzDivisor M (Nat.sqrt s.2.1) * (piltzDivisor k s.2.2) ^ 2 := by
    symm
    dsimp [S_lhs]
    rw [Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Finset.sum_congr rfl fun q hq => ?_
    have hne := Nat.ne_zero_of_mem_divisorsAntidiagonal hq
    simp only [toArithmeticFunction, ArithmeticFunction.coe_mk, squareSupportedDivisor,
      hne.1, hne.2, ↓reduceIte]
    split_ifs <;> simp
  let S_rhs := (Finset.Icc 1 N).sigma fun m => Finset.Icc 1 (N / (m * m))
  have hrhs_eq :
      (∑ m ∈ Finset.Icc 1 N,
        piltzDivisor M m * ∑ a ∈ Finset.Icc 1 (N / (m * m)), (piltzDivisor k a) ^ 2) =
      ∑ t ∈ S_rhs, piltzDivisor M t.1 * (piltzDivisor k t.2) ^ 2 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
  rw [hlhs_eq, hrhs_eq]
  let ψ : ((n : ℕ) × (ℕ × ℕ)) → ((m : ℕ) × ℕ) := fun s => ⟨Nat.sqrt s.2.1, s.2.2⟩
  have hinj : Set.InjOn ψ S_lhs := by
    intro s₁ hs₁ s₂ hs₂ hψ
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma] at hs₁ hs₂
    have hm_eq : Nat.sqrt s₁.2.1 = Nat.sqrt s₂.2.1 := congr_arg Sigma.fst hψ
    have ha_eq : s₁.2.2 = s₂.2.2 := (Sigma.mk.inj_iff.mp hψ).2 |> eq_of_heq
    have hd_eq : s₁.2.1 = s₂.2.1 := by rw [← hs₁.2, ← hs₂.2, hm_eq]
    have hn_eq : s₁.1 = s₂.1 := by
      have hmul₁ := (Nat.mem_divisorsAntidiagonal.mp hs₁.1.2).1
      have hmul₂ := (Nat.mem_divisorsAntidiagonal.mp hs₂.1.2).1
      rw [← hmul₁, ← hmul₂, hd_eq, ha_eq]
    rcases s₁ with ⟨n₁, ⟨d₁, a₁⟩⟩
    rcases s₂ with ⟨n₂, ⟨d₂, a₂⟩⟩
    dsimp at hn_eq hd_eq ha_eq
    subst hn_eq hd_eq ha_eq
    rfl
  have hmaps : ∀ s ∈ S_lhs, ψ s ∈ S_rhs := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_sigma] at hs
    rcases hs with ⟨⟨hn, hq⟩, hsq⟩
    rw [Finset.mem_Icc] at hn
    have hne := Nat.ne_zero_of_mem_divisorsAntidiagonal hq
    have hmul := (Nat.mem_divisorsAntidiagonal.mp hq).1
    set m := Nat.sqrt s.2.1
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, zero_mul] at hsq
      exact hne.1 hsq.symm
    have ha_pos : 1 ≤ s.2.2 := Nat.pos_of_ne_zero hne.2
    have hm_le_N : m ≤ N := by
      have hm_le_sq : m ≤ m * m := Nat.le_mul_of_pos_left m hm_pos
      have hsq_le_n : s.2.1 ≤ s.2.1 * s.2.2 := Nat.le_mul_of_pos_right s.2.1 ha_pos
      omega
    have ha_le_div : s.2.2 ≤ N / (m * m) := by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hm_pos hm_pos)]
      have hcomm : s.2.2 * (m * m) = s.2.1 * s.2.2 := by rw [hsq, mul_comm]
      omega
    dsimp [S_rhs, ψ]
    rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨hm_pos, hm_le_N⟩, ⟨ha_pos, ha_le_div⟩⟩
  have hval :
      ∀ s ∈ S_lhs,
        piltzDivisor M (Nat.sqrt s.2.1) * (piltzDivisor k s.2.2) ^ 2 =
          piltzDivisor M (ψ s).1 * (piltzDivisor k (ψ s).2) ^ 2 := fun _ _ => rfl
  rw [Finset.sum_congr rfl hval,
    ← Finset.sum_image (f := fun t : (_ : ℕ) × ℕ => piltzDivisor M t.1 * (piltzDivisor k t.2) ^ 2) hinj]
  refine Finset.sum_le_sum_of_subset fun t ht => ?_
  rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩
  exact hmaps s hs

/-! ## Section 4: Two-Sided All-Order Ramanujan–Wilson Second-Moment Theorem -/

/-- The second moment `S_k(N) = ∑_{n=1}^N d_k(n)^2` of the `k`-fold Piltz divisor function. -/
def piltzSecondMoment (k N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ((piltzDivisor k n : ℝ)) ^ 2

theorem piltzSecondMoment_nonneg (k N : ℕ) : 0 ≤ piltzSecondMoment k N :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem piltzSecondMoment_mono {k N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    piltzSecondMoment k N₁ ≤ piltzSecondMoment k N₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right h)
    fun _ _ _ => sq_nonneg _

/-- Universal pointwise dominance lifts to `S_k(N) ≤ D_{k^2}(N)` for all `k, N : ℕ`. -/
theorem piltzSecondMoment_le_piltzSummatory_sq_order (k N : ℕ) :
    piltzSecondMoment k N ≤ piltzSummatory (k * k) N := by
  unfold piltzSecondMoment piltzSummatory
  refine Finset.sum_le_sum fun n _ => ?_
  exact_mod_cast piltzDivisor_sq_le_sq_order k n

/-- Sub-quadratic envelope `D_M(m) ≤ (2 M + 2)^{M - 1} · m · √m` valid for all `M ≥ 1` and `m : ℕ`. -/
theorem piltzSummatory_le_mul_sqrt {M : ℕ} (hM : 1 ≤ M) (m : ℕ) :
    piltzSummatory M m ≤ ((2 * (M : ℝ) + 2) ^ (M - 1)) * (m : ℝ) * Real.sqrt (m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [piltzSummatory]
  · have hm_ge1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans_le hm1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    set ε : ℝ := 1 / (2 * (M : ℝ))
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hlog := log_pow_le_rpow_of_pos 1 hε hm1
    push_cast at hlog
    have hcoef : ((1 : ℝ) / ε + 1) ^ (1 : ℕ) = 2 * (M : ℝ) + 1 := by
      dsimp [ε]
      field_simp [hM_pos.ne']
    rw [hcoef, pow_one] at hlog
    have h1_rpow : (1 : ℝ) ≤ (m : ℝ) ^ ε := Real.one_le_rpow hm1 hε.le
    have hone_add_log : 1 + Real.log (m : ℝ) ≤ (2 * (M : ℝ) + 2) * (m : ℝ) ^ ε := by
      nlinarith [Real.rpow_nonneg hm_pos.le ε]
    have hlog_nonneg : 0 ≤ 1 + Real.log (m : ℝ) := by linarith [Real.log_nonneg hm1]
    have hpow :
        (1 + Real.log (m : ℝ)) ^ (M - 1) ≤
          ((2 * (M : ℝ) + 2) ^ (M - 1)) * Real.sqrt (m : ℝ) := by
      calc
        (1 + Real.log (m : ℝ)) ^ (M - 1)
            ≤ ((2 * (M : ℝ) + 2) * (m : ℝ) ^ ε) ^ (M - 1) :=
            pow_le_pow_left₀ hlog_nonneg hone_add_log (M - 1)
        _ = ((2 * (M : ℝ) + 2) ^ (M - 1)) * ((m : ℝ) ^ ε) ^ (M - 1) := mul_pow _ _ _
        _ ≤ ((2 * (M : ℝ) + 2) ^ (M - 1)) * Real.sqrt (m : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_natCast ((m : ℝ) ^ ε) (M - 1), ← Real.rpow_mul hm_pos.le,
              Real.sqrt_eq_rpow]
            refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
            dsimp [ε]
            rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
            have hle_nat : M - 1 ≤ M := Nat.sub_le M 1
            have hle_r : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle_nat
            linarith
    calc
      piltzSummatory M m ≤ (m : ℝ) * (1 + Real.log (m : ℝ)) ^ (M - 1) :=
          piltzSummatory_le_mul_one_add_log_pow hM hm_ge1
      _ ≤ (m : ℝ) * (((2 * (M : ℝ) + 2) ^ (M - 1)) * Real.sqrt (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow hm_pos.le
      _ = ((2 * (M : ℝ) + 2) ^ (M - 1)) * (m : ℝ) * Real.sqrt (m : ℝ) := by ring

/-- Algebraic square-root telescoping inequality for `m ≥ 2`:
`1 / (m √m) ≤ 2 · (1 / √(m - 1) - 1 / √m)`. -/
theorem inv_mul_sqrt_le_two_mul_sub {m : ℕ} (hm : 2 ≤ m) :
    1 / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
      2 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
  have hm1_pos_nat : 1 ≤ m - 1 := by omega
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  set x := Real.sqrt ((m - 1 : ℕ) : ℝ)
  set y := Real.sqrt (m : ℝ)
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hm1_pos
  have hy_pos : 0 < y := Real.sqrt_pos.mpr hm_pos
  have hxy : x ≤ y := Real.sqrt_le_sqrt (by exact_mod_cast (Nat.sub_le m 1))
  have hx_sq : x * x = ((m - 1 : ℕ) : ℝ) := Real.mul_self_sqrt hm1_pos.le
  have hy_sq : y * y = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
  have hdiff_sq : (y - x) * (y + x) = 1 := by
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      simpa using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ m))
    calc
      (y - x) * (y + x) = y * y - x * x := by ring
      _ = (m : ℝ) - ((m - 1 : ℕ) : ℝ) := by rw [hy_sq, hx_sq]
      _ = 1 := by rw [hcast]; ring
  have hden_le : x * y * (y + x) ≤ 2 * (m : ℝ) * y := by
    have h1 : x * y ≤ y * y := mul_le_mul_of_nonneg_right hxy hy_pos.le
    have h2 : y + x ≤ 2 * y := by linarith
    calc
      x * y * (y + x) ≤ (y * y) * (2 * y) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * (m : ℝ) * y := by rw [hy_sq]; ring
  have hfrac : 1 / x - 1 / y = 1 / (x * y * (y + x)) := by
    have hsum_pos : 0 < y + x := by linarith
    rw [div_sub_div 1 1 hx_pos.ne' hy_pos.ne']
    field_simp [hx_pos.ne', hy_pos.ne', hsum_pos.ne']
    linarith [hdiff_sq]
  rw [hfrac]
  have hpos_lhs : 0 < x * y * (y + x) := by positivity
  have hdiv : 1 / (2 * (m : ℝ) * y) ≤ 1 / (x * y * (y + x)) :=
    one_div_le_one_div_of_le hpos_lhs hden_le
  have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)
  have hcancel : 2 * (1 / (2 * (m : ℝ) * y)) = 1 / ((m : ℝ) * y) := by
    field_simp [hm_pos.ne', hy_pos.ne']
  rwa [hcancel] at hmul

/-- Summation-by-parts tail bound: for `M ≥ 1`, `K ≥ 1`, and any `L : ℕ`,
`∑_{m=K+1}^{K+L} d_M(m) / m^2 ≤ 6 · (2 M + 2)^{M - 1} / √K`. -/
theorem sum_piltzDivisor_div_sq_tail_le {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (L : ℕ) :
    ∑ m ∈ Finset.Icc (K + 1) (K + L), ((piltzDivisor M m : ℝ)) / ((m : ℝ) ^ 2) ≤
      (6 * ((2 * (M : ℝ) + 2) ^ (M - 1))) / Real.sqrt (K : ℝ) := by
  let A : ℝ := (2 * (M : ℝ) + 2) ^ (M - 1)
  have hA_nonneg : 0 ≤ A := by dsimp [A]; positivity
  have hphi :
      ∀ n : ℕ,
        (∑ m ∈ Finset.Icc (K + 1) (K + n), ((piltzDivisor M m : ℝ)) / ((m : ℝ) ^ 2)) -
            piltzSummatory M (K + n) / ((((K + n + 1 : ℕ) : ℝ)) ^ 2) ≤
          6 * A * (1 / Real.sqrt (K : ℝ) - 1 / Real.sqrt ((K + n : ℕ) : ℝ)) := by
    intro n
    induction n with
    | zero =>
        simp only [Nat.add_zero, Finset.Icc_eq_empty (by omega : ¬ K + 1 ≤ K), Finset.sum_empty,
          zero_sub, sub_self, mul_zero]
        have hD_nonneg : 0 ≤ piltzSummatory M K :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hdiv_nonneg : 0 ≤ piltzSummatory M K / ((((K + 1 : ℕ) : ℝ)) ^ 2) :=
          div_nonneg hD_nonneg (sq_nonneg _)
        linarith
    | succ n ih =>
        set m : ℕ := K + n + 1
        have hm_ge2 : 2 ≤ m := by dsimp [m]; omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hmp1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
        have hsplit_sum :
            ∑ x ∈ Finset.Icc (K + 1) (K + (n + 1)), ((piltzDivisor M x : ℝ)) / ((x : ℝ) ^ 2) =
              (∑ x ∈ Finset.Icc (K + 1) (K + n), ((piltzDivisor M x : ℝ)) / ((x : ℝ) ^ 2)) +
                ((piltzDivisor M m : ℝ)) / ((m : ℝ) ^ 2) := by
          have heq_set : Finset.Icc (K + 1) (K + (n + 1)) =
              Insert.insert m (Finset.Icc (K + 1) (K + n)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert, m]
            omega
          have hnot : m ∉ Finset.Icc (K + 1) (K + n) := by
            rw [Finset.mem_Icc]; dsimp [m]; omega
          rw [heq_set, Finset.sum_insert hnot, add_comm]
        have hD_step :
            piltzSummatory M m = piltzSummatory M (K + n) + (piltzDivisor M m : ℝ) := by
          unfold piltzSummatory
          have heq_set : Finset.Icc 1 m = Insert.insert m (Finset.Icc 1 (K + n)) := by
            ext x
            simp only [Finset.mem_Icc, Finset.mem_insert, m]
            omega
          have hnot : m ∉ Finset.Icc 1 (K + n) := by
            rw [Finset.mem_Icc]; dsimp [m]; omega
          rw [heq_set, Finset.sum_insert hnot, add_comm]
        have hdiff_id :
            ((∑ x ∈ Finset.Icc (K + 1) (K + (n + 1)), ((piltzDivisor M x : ℝ)) / ((x : ℝ) ^ 2)) -
              piltzSummatory M m / ((((m + 1 : ℕ) : ℝ)) ^ 2)) -
            ((∑ x ∈ Finset.Icc (K + 1) (K + n), ((piltzDivisor M x : ℝ)) / ((x : ℝ) ^ 2)) -
              piltzSummatory M (K + n) / (((m : ℝ)) ^ 2)) =
            piltzSummatory M m * (1 / ((m : ℝ) ^ 2) - 1 / ((((m + 1 : ℕ) : ℝ)) ^ 2)) := by
          rw [hsplit_sum]
          have hd_eq : (piltzDivisor M m : ℝ) = piltzSummatory M m - piltzSummatory M (K + n) := by
            linarith [hD_step]
          rw [hd_eq]
          ring
        have hsq_diff :
            1 / ((m : ℝ) ^ 2) - 1 / ((((m + 1 : ℕ) : ℝ)) ^ 2) ≤ 3 / ((m : ℝ) ^ 3) := by
          have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; rfl
          rw [hcast]
          have h1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
          rw [div_sub_div 1 1 (pow_ne_zero 2 hm_pos.ne') (pow_ne_zero 2 h1pos.ne'),
            div_le_div_iff₀ (mul_pos (pow_pos hm_pos 2) (pow_pos h1pos 2)) (pow_pos hm_pos 3)]
          nlinarith [hm_pos]
        have hD_nonneg : 0 ≤ piltzSummatory M m :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have hsq_diff_nonneg : 0 ≤ 1 / ((m : ℝ) ^ 2) - 1 / ((((m + 1 : ℕ) : ℝ)) ^ 2) := by
          have hle_m : (m : ℝ) ^ 2 ≤ (((m + 1 : ℕ) : ℝ)) ^ 2 := by
            have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ m)
            exact pow_le_pow_left₀ hm_pos.le hle 2
          exact sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hm_pos 2) hle_m)
        have hDm_le : piltzSummatory M m ≤ A * (m : ℝ) * Real.sqrt (m : ℝ) :=
          piltzSummatory_le_mul_sqrt hM m
        have hstep_bound :
            piltzSummatory M m * (1 / ((m : ℝ) ^ 2) - 1 / ((((m + 1 : ℕ) : ℝ)) ^ 2)) ≤
              6 * A * (1 / Real.sqrt ((K + n : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
          have hmul1 :
              piltzSummatory M m * (1 / ((m : ℝ) ^ 2) - 1 / ((((m + 1 : ℕ) : ℝ)) ^ 2)) ≤
                (A * (m : ℝ) * Real.sqrt (m : ℝ)) * (3 / ((m : ℝ) ^ 3)) :=
            mul_le_mul hDm_le hsq_diff hsq_diff_nonneg (by positivity)
          have hsimp_alg :
              (A * (m : ℝ) * Real.sqrt (m : ℝ)) * (3 / ((m : ℝ) ^ 3)) =
                3 * A * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := by
            have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
            have hsq_sqrt : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
            field_simp [hm_pos.ne', hsqrt_pos.ne']
            rw [hsq_sqrt]
          have hm_sub1 : m - 1 = K + n := rfl
          have htele := inv_mul_sqrt_le_two_mul_sub hm_ge2
          rw [hm_sub1] at htele
          calc
            piltzSummatory M m * (1 / ((m : ℝ) ^ 2) - 1 / ((((m + 1 : ℕ) : ℝ)) ^ 2))
                ≤ (A * (m : ℝ) * Real.sqrt (m : ℝ)) * (3 / ((m : ℝ) ^ 3)) := hmul1
            _ = 3 * A * (1 / ((m : ℝ) * Real.sqrt (m : ℝ))) := hsimp_alg
            _ ≤ 3 * A * (2 * (1 / Real.sqrt ((K + n : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ))) :=
                mul_le_mul_of_nonneg_left htele (by positivity)
            _ = 6 * A * (1 / Real.sqrt ((K + n : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by ring
        have hadd_eq : K + (n + 1) = m := by dsimp [m]; omega
        rw [hadd_eq] at hdiff_id ⊢
        have htele_lin :
            6 * A * (1 / Real.sqrt (K : ℝ) - 1 / Real.sqrt ((K + n : ℕ) : ℝ)) +
              6 * A * (1 / Real.sqrt ((K + n : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) =
            6 * A * (1 / Real.sqrt (K : ℝ) - 1 / Real.sqrt (m : ℝ)) := by ring
        linarith
  have hphi_L := hphi L
  have hKL_pos : (0 : ℝ) < ((K + L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K + L)
  have hD_end :
      piltzSummatory M (K + L) / ((((K + L + 1 : ℕ) : ℝ)) ^ 2) ≤
        A / Real.sqrt ((K + L : ℕ) : ℝ) := by
    have hD_le : piltzSummatory M (K + L) ≤ A * ((K + L : ℕ) : ℝ) * Real.sqrt ((K + L : ℕ) : ℝ) :=
      piltzSummatory_le_mul_sqrt hM (K + L)
    have hden_ge : (((K + L : ℕ) : ℝ)) ^ 2 ≤ ((((K + L + 1 : ℕ) : ℝ)) ^ 2) := by
      have hle : ((K + L : ℕ) : ℝ) ≤ ((K + L + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (K + L)
      exact pow_le_pow_left₀ hKL_pos.le hle 2
    calc
      piltzSummatory M (K + L) / ((((K + L + 1 : ℕ) : ℝ)) ^ 2)
          ≤ piltzSummatory M (K + L) / ((((K + L : ℕ) : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
            (pow_pos hKL_pos 2) hden_ge
      _ ≤ (A * ((K + L : ℕ) : ℝ) * Real.sqrt ((K + L : ℕ) : ℝ)) / ((((K + L : ℕ) : ℝ)) ^ 2) :=
          div_le_div_of_nonneg_right hD_le (sq_nonneg _)
      _ = A / Real.sqrt ((K + L : ℕ) : ℝ) := by
          have hsqrt_pos : 0 < Real.sqrt ((K + L : ℕ) : ℝ) := Real.sqrt_pos.mpr hKL_pos
          have hsq_sqrt : Real.sqrt ((K + L : ℕ) : ℝ) ^ 2 = ((K + L : ℕ) : ℝ) :=
            Real.sq_sqrt hKL_pos.le
          field_simp [hKL_pos.ne', hsqrt_pos.ne']
          rw [hsq_sqrt]
  have hsqrt_KL_pos : 0 ≤ A / Real.sqrt ((K + L : ℕ) : ℝ) :=
    div_nonneg hA_nonneg (Real.sqrt_nonneg _)
  have hrew :
      6 * A * (1 / Real.sqrt (K : ℝ) - 1 / Real.sqrt ((K + L : ℕ) : ℝ)) =
        (6 * A) / Real.sqrt (K : ℝ) - 6 * (A / Real.sqrt ((K + L : ℕ) : ℝ)) := by ring
  rw [hrew] at hphi_L
  dsimp [A] at hphi_L hD_end hsqrt_KL_pos ⊢
  linarith

/-- Elementary inequality `1 ≤ log N` for all `N ≥ 4` (proved via `log(1/2) ≤ -1/2`). -/
theorem one_le_log_of_four_le {N : ℕ} (hN : 4 ≤ N) :
    (1 : ℝ) ≤ Real.log (N : ℝ) := by
  have hhalf : Real.log (1 / 2 : ℝ) ≤ -1 / 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    linarith
  have h4_le_N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact hlog4.trans (Real.log_le_log (by norm_num) h4_le_N)

/-- **Two-Sided All-Order Ramanujan–Wilson Second-Moment Theorem**:
For every `k ≥ 1`, there exists `c_k > 0` such that for all `N ≥ 1`,
`c_k N (log N)^{k^2 - 1} ≤ ∑_{n=1}^N d_k(n)^2 ≤ N (1 + log N)^{k^2 - 1}`. -/
theorem piltz_second_moment_two_sided_ramanujan_wilson {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      ∀ N : ℕ, 1 ≤ N →
        c * (N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1) ≤ piltzSecondMoment k N ∧
          piltzSecondMoment k N ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k * k - 1) := by
  have hkk1 : 1 ≤ k * k := Nat.mul_pos hk hk
  have hupper_all :
      ∀ N : ℕ, 1 ≤ N →
        piltzSecondMoment k N ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k * k - 1) := fun N hN =>
    (piltzSecondMoment_le_piltzSummatory_sq_order k N).trans
      (piltzSummatory_le_mul_one_add_log_pow hkk1 hN)
  rcases eq_or_lt_of_le hk with rfl | hk_gt1
  · -- Base k = 1: k * k - 1 = 0 and S_1(N) = N
    refine ⟨1, zero_lt_one, ?_⟩
    intro N hN
    refine ⟨?_, hupper_all N hN⟩
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one]
    unfold piltzSecondMoment
    have hcongr :
        ∑ n ∈ Finset.Icc 1 N, ((piltzDivisor 1 n : ℝ)) ^ 2 =
          ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [piltzDivisor_one_left (by omega)]
      norm_num
    rw [hcongr]
    simp
  · -- Main case k ≥ 2: combine anti-diagonal elimination, tail summation by parts, and D_{k^2} lower bound
    have hk2 : 2 ≤ k := hk_gt1
    let M : ℕ := (k * k) * (k * k)
    have hM1 : 1 ≤ M := Nat.mul_pos hkk1 hkk1
    let A : ℝ := (2 * (M : ℝ) + 2) ^ (M - 1)
    have hA_pos : 0 < A := by dsimp [A]; positivity
    let c0 : ℝ := piltzLowerConst (k * k - 1)
    have hc0_pos : 0 < c0 := piltzLowerConst_pos (k * k - 1)
    let R : ℝ := (12 * A * (2 : ℝ) ^ (k * k - 1)) / c0
    have hR_pos : 0 < R := by dsimp [R]; positivity
    let K : ℕ := ⌈R ^ 2⌉₊ + 1
    have hK1 : 1 ≤ K := by dsimp [K]; omega
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hR_le_sqrtK : R ≤ Real.sqrt (K : ℝ) := by
      have hsq_le : R ^ 2 ≤ (K : ℝ) := by
        calc
          R ^ 2 ≤ (⌈R ^ 2⌉₊ : ℝ) := Nat.le_ceil (R ^ 2)
          _ ≤ (K : ℝ) := by dsimp [K]; push_cast; linarith
      calc
        R = Real.sqrt (R ^ 2) := (Real.sqrt_sq hR_pos.le).symm
        _ ≤ Real.sqrt (K : ℝ) := Real.sqrt_le_sqrt hsq_le
    have htail_small :
        ((6 * A) / Real.sqrt (K : ℝ)) * (2 : ℝ) ^ (k * k - 1) ≤ c0 / 2 := by
      have hdiv_le : (6 * A) / Real.sqrt (K : ℝ) ≤ (6 * A) / R :=
        div_le_div_of_nonneg_left (by positivity) hR_pos hR_le_sqrtK
      calc
        ((6 * A) / Real.sqrt (K : ℝ)) * (2 : ℝ) ^ (k * k - 1)
            ≤ ((6 * A) / R) * (2 : ℝ) ^ (k * k - 1) :=
            mul_le_mul_of_nonneg_right hdiv_le (by positivity)
        _ = c0 / 2 := by
            dsimp [R]
            field_simp [hA_pos.ne', hc0_pos.ne']
            ring
    let Chead : ℝ := ∑ m ∈ Finset.Icc 1 K, (piltzDivisor M m : ℝ)
    have hChead_ge1 : 1 ≤ Chead := by
      dsimp [Chead]
      have h1mem : (1 : ℕ) ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨le_rfl, hK1⟩
      calc
        (1 : ℝ) = (piltzDivisor M 1 : ℝ) := by simp
        _ ≤ ∑ m ∈ Finset.Icc 1 K, (piltzDivisor M m : ℝ) :=
            Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) h1mem
    have hChead_pos : 0 < Chead := zero_lt_one.trans_le hChead_ge1
    let N0 : ℕ := max 4 (K + 1)
    have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast (by dsimp [N0]; omega : 0 < N0)
    let c : ℝ := min (c0 / (2 * Chead)) (1 / ((N0 : ℝ) ^ (k * k)))
    have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
    refine ⟨c, hc_pos, ?_⟩
    intro N hN
    refine ⟨?_, hupper_all N hN⟩
    by_cases hN_large : N0 ≤ N
    · -- Asymptotic regime N ≥ max 4 (K + 1)
      have hN4 : 4 ≤ N := (le_max_left 4 (K + 1)).trans hN_large
      have hNK1 : K + 1 ≤ N := (le_max_right 4 (K + 1)).trans hN_large
      have hK_le_N : K ≤ N := by omega
      have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_of_four_le hN4
      have hlogN_pos : 0 < Real.log (N : ℝ) := zero_lt_one.trans_le hlogN_ge1
      have hone_add_le : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
      have hconv_nat := piltzDivisor_sq_order_sum_le_square_weighted_sum (by omega : 1 ≤ k) N
      have hconv_r :
          piltzSummatory (k * k) N ≤
            ∑ m ∈ Finset.Icc 1 N,
              (piltzDivisor M m : ℝ) * piltzSecondMoment k (N / (m * m)) := by
        unfold piltzSummatory piltzSecondMoment
        have hc := (Nat.cast_le (α := ℝ)).mpr hconv_nat
        push_cast at hc
        exact hc
      have hsplit_Icc :
          Finset.Icc 1 N = Finset.Icc 1 K ∪ Finset.Icc (K + 1) N := by
        ext m
        simp only [Finset.mem_union, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) N) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        rw [Finset.mem_Icc] at hm1 hm2
        omega
      rw [hsplit_Icc, Finset.sum_union hdisj] at hconv_r
      have hhead_le :
          ∑ m ∈ Finset.Icc 1 K,
              (piltzDivisor M m : ℝ) * piltzSecondMoment k (N / (m * m)) ≤
            Chead * piltzSecondMoment k N := by
        calc
          ∑ m ∈ Finset.Icc 1 K,
              (piltzDivisor M m : ℝ) * piltzSecondMoment k (N / (m * m))
              ≤ ∑ m ∈ Finset.Icc 1 K,
                  (piltzDivisor M m : ℝ) * piltzSecondMoment k N := by
              refine Finset.sum_le_sum fun m _ =>
                mul_le_mul_of_nonneg_left (piltzSecondMoment_mono (Nat.div_le_self N (m * m)))
                  (Nat.cast_nonneg _)
          _ = Chead * piltzSecondMoment k N := by
              dsimp [Chead]
              rw [← Finset.sum_mul]
      have htail_le :
          ∑ m ∈ Finset.Icc (K + 1) N,
              (piltzDivisor M m : ℝ) * piltzSecondMoment k (N / (m * m)) ≤
            (c0 / 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1) := by
        have hterm_tail :
            ∀ m ∈ Finset.Icc (K + 1) N,
              piltzSecondMoment k (N / (m * m)) ≤
                ((N : ℝ) / ((m : ℝ) ^ 2)) * (2 * Real.log (N : ℝ)) ^ (k * k - 1) := by
          intro m hm
          rcases eq_or_ne (N / (m * m)) 0 with hdiv0 | hdiv_ne
          · rw [hdiv0]
            unfold piltzSecondMoment
            simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
            positivity
          · have hdiv_ge1 : 1 ≤ N / (m * m) := Nat.pos_of_ne_zero hdiv_ne
            have h1 := hupper_all (N / (m * m)) hdiv_ge1
            have hdiv_cast : (((N / (m * m) : ℕ) : ℝ)) ≤ (N : ℝ) / ((m : ℝ) ^ 2) := by
              have hc : (((N / (m * m) : ℕ) : ℝ)) ≤ (N : ℝ) / (((m * m : ℕ) : ℝ)) :=
                Nat.cast_div_le
              simpa [sq] using hc
            have hlog_div_le :
                1 + Real.log (((N / (m * m) : ℕ) : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
              have hle_N : (((N / (m * m) : ℕ) : ℝ)) ≤ (N : ℝ) := by
                exact_mod_cast Nat.div_le_self N (m * m)
              have hpos_div : (0 : ℝ) < (((N / (m * m) : ℕ) : ℝ)) := by
                exact_mod_cast hdiv_ge1
              have hlog_le := Real.log_le_log hpos_div hle_N
              linarith
            have hdiv_ge1_r : (1 : ℝ) ≤ (((N / (m * m) : ℕ) : ℝ)) := by exact_mod_cast hdiv_ge1
            have hbase_nonneg : 0 ≤ 1 + Real.log (((N / (m * m) : ℕ) : ℝ)) := by
              linarith [Real.log_nonneg hdiv_ge1_r]
            have hpow_le :
                (1 + Real.log (((N / (m * m) : ℕ) : ℝ))) ^ (k * k - 1) ≤
                  (2 * Real.log (N : ℝ)) ^ (k * k - 1) :=
              pow_le_pow_left₀ hbase_nonneg hlog_div_le (k * k - 1)
            exact h1.trans (mul_le_mul hdiv_cast hpow_le
              (pow_nonneg hbase_nonneg _) (by positivity))
        have hsum1 :
            ∑ m ∈ Finset.Icc (K + 1) N,
                (piltzDivisor M m : ℝ) * piltzSecondMoment k (N / (m * m)) ≤
              ((N : ℝ) * (2 : ℝ) ^ (k * k - 1) * (Real.log (N : ℝ)) ^ (k * k - 1)) *
                ∑ m ∈ Finset.Icc (K + 1) N, ((piltzDivisor M m : ℝ)) / ((m : ℝ) ^ 2) := by
          calc
            ∑ m ∈ Finset.Icc (K + 1) N,
                (piltzDivisor M m : ℝ) * piltzSecondMoment k (N / (m * m))
                ≤ ∑ m ∈ Finset.Icc (K + 1) N,
                    (piltzDivisor M m : ℝ) *
                      (((N : ℝ) / ((m : ℝ) ^ 2)) * (2 * Real.log (N : ℝ)) ^ (k * k - 1)) :=
                Finset.sum_le_sum fun m hm =>
                  mul_le_mul_of_nonneg_left (hterm_tail m hm) (Nat.cast_nonneg _)
            _ = ((N : ℝ) * (2 : ℝ) ^ (k * k - 1) * (Real.log (N : ℝ)) ^ (k * k - 1)) *
                  ∑ m ∈ Finset.Icc (K + 1) N, ((piltzDivisor M m : ℝ)) / ((m : ℝ) ^ 2) := by
                rw [mul_pow, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => by ring
        obtain ⟨L, hL⟩ := Nat.exists_eq_add_of_le hK_le_N
        have htail_sum :
            ∑ m ∈ Finset.Icc (K + 1) N, ((piltzDivisor M m : ℝ)) / ((m : ℝ) ^ 2) ≤
              (6 * A) / Real.sqrt (K : ℝ) := by
          rw [hL]
          exact sum_piltzDivisor_div_sq_tail_le hM1 hK1 L
        calc
          ∑ m ∈ Finset.Icc (K + 1) N,
              (piltzDivisor M m : ℝ) * piltzSecondMoment k (N / (m * m))
              ≤ ((N : ℝ) * (2 : ℝ) ^ (k * k - 1) * (Real.log (N : ℝ)) ^ (k * k - 1)) *
                  ((6 * A) / Real.sqrt (K : ℝ)) :=
              hsum1.trans (mul_le_mul_of_nonneg_left htail_sum (by positivity))
          _ = (((6 * A) / Real.sqrt (K : ℝ)) * (2 : ℝ) ^ (k * k - 1)) *
                ((N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1)) := by ring
          _ ≤ (c0 / 2) * ((N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1)) :=
              mul_le_mul_of_nonneg_right htail_small (by positivity)
          _ = (c0 / 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1) := by ring
      have hD_lower := piltzSummatory_ge_mul_log_pow hkk1 hN
      change c0 * (N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1) ≤ piltzSummatory (k * k) N at hD_lower
      have hhalf_ge :
          (c0 / 2) * (N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1) ≤
            Chead * piltzSecondMoment k N := by
        linarith
      have hdiv_head :
          (c0 / (2 * Chead)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1) ≤
            piltzSecondMoment k N := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      have hc_le_head : c ≤ c0 / (2 * Chead) := min_le_left _ _
      calc
        c * (N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1)
            ≤ (c0 / (2 * Chead)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1) := by
            have h1 : c * ((N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1)) ≤
                (c0 / (2 * Chead)) * ((N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1)) :=
              mul_le_mul_of_nonneg_right hc_le_head (by positivity)
            linarith
        _ ≤ piltzSecondMoment k N := hdiv_head
    · -- Bounded initial regime 1 ≤ N < N0
      have hN_lt : N < N0 := Nat.not_le.mp hN_large
      have hS_ge1 : (1 : ℝ) ≤ piltzSecondMoment k N := by
        unfold piltzSecondMoment
        have h1mem : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
        calc
          (1 : ℝ) = ((piltzDivisor k 1 : ℝ)) ^ 2 := by simp
          _ ≤ ∑ n ∈ Finset.Icc 1 N, ((piltzDivisor k n : ℝ)) ^ 2 :=
              Finset.single_le_sum (f := fun n : ℕ => ((piltzDivisor k n : ℝ)) ^ 2)
                (fun _ _ => sq_nonneg _) h1mem
      have hN_le_N0 : (N : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hN_lt.le
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      have hlog_le_N0 : Real.log (N : ℝ) ≤ (N0 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos hN_pos
        linarith
      have hpow_le : (Real.log (N : ℝ)) ^ (k * k - 1) ≤ (N0 : ℝ) ^ (k * k - 1) :=
        pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast hN)) hlog_le_N0 (k * k - 1)
      have hprod_le : (N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1) ≤ (N0 : ℝ) ^ (k * k) := by
        have hexp_eq : k * k = (k * k - 1) + 1 := by omega
        calc
          (N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1)
              ≤ (N0 : ℝ) * (N0 : ℝ) ^ (k * k - 1) :=
              mul_le_mul hN_le_N0 hpow_le
                (pow_nonneg (Real.log_nonneg (by exact_mod_cast hN)) _) hN0_pos.le
          _ = (N0 : ℝ) ^ ((k * k - 1) + 1) := by rw [pow_succ']
          _ = (N0 : ℝ) ^ (k * k) := by rw [← hexp_eq]
      have hc_le_init : c ≤ 1 / ((N0 : ℝ) ^ (k * k)) := min_le_right _ _
      calc
        c * (N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1)
            = c * ((N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1)) := by ring
        _ ≤ (1 / ((N0 : ℝ) ^ (k * k))) * ((N0 : ℝ) ^ (k * k)) :=
            mul_le_mul hc_le_init hprod_le (by positivity) (by positivity)
        _ = 1 := one_div_mul_cancel (pow_ne_zero _ hN0_pos.ne')
        _ ≤ piltzSecondMoment k N := hS_ge1

/-- **Discrete Cauchy–Schwarz Floor and Strict `(log N)^{(k - 1)^2}` Second-Moment Amplification**:
For every `k ≥ 2`:
1. Cauchy–Schwarz yields `D_k(N)^2 / N ≤ S_k(N)` for all `N ≥ 1`;
2. Yet the Cauchy–Schwarz floor satisfies `D_k(N)^2 / N ≤ 4^{k - 1} N (log N)^{2 (k - 1)}` for all
   `N ≥ 4`, whereas `S_k(N) ≥ c_k N (log N)^{k^2 - 1}` exceeds this floor by an unbounded factor
   `(c_k / 4^{k - 1}) (log N)^{(k - 1)^2}` (`(k - 1)^2 ≥ 1`). -/
theorem piltz_second_moment_exceeds_cauchy_schwarz {k : ℕ} (hk : 2 ≤ k) :
    ∃ c : ℝ, 0 < c ∧
      (∀ N : ℕ, 1 ≤ N → (piltzSummatory k N) ^ 2 / (N : ℝ) ≤ piltzSecondMoment k N) ∧
      (∀ N : ℕ, 4 ≤ N →
        (piltzSummatory k N) ^ 2 / (N : ℝ) ≤
          ((4 : ℝ) ^ (k - 1)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * (k - 1)) ∧
        c * ((Real.log (N : ℝ)) ^ ((k - 1) ^ 2)) *
            ((piltzSummatory k N) ^ 2 / (N : ℝ)) ≤
          ((4 : ℝ) ^ (k - 1)) * piltzSecondMoment k N) := by
  have hk1 : 1 ≤ k := by omega
  obtain ⟨c, hc_pos, hmain⟩ := piltz_second_moment_two_sided_ramanujan_wilson hk1
  refine ⟨c, hc_pos, ?_, ?_⟩
  · intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    rw [div_le_iff₀ hN_pos]
    unfold piltzSummatory piltzSecondMoment
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
      (fun _ : ℕ => (1 : ℝ)) (fun n : ℕ => (piltzDivisor k n : ℝ))
    simpa [mul_comm] using hcs
  · intro N hN4
    have hN1 : 1 ≤ N := by omega
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := one_le_log_of_four_le hN4
    have hone_add : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
    have hD_le : piltzSummatory k N ≤ (N : ℝ) * (2 * Real.log (N : ℝ)) ^ (k - 1) := by
      calc
        piltzSummatory k N ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k - 1) :=
            piltzSummatory_le_mul_one_add_log_pow hk1 hN1
        _ ≤ (N : ℝ) * (2 * Real.log (N : ℝ)) ^ (k - 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith) hone_add (k - 1)) hN_pos.le
    have hD_nonneg : 0 ≤ piltzSummatory k N :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hcs_upper :
        (piltzSummatory k N) ^ 2 / (N : ℝ) ≤
          ((4 : ℝ) ^ (k - 1)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * (k - 1)) := by
      rw [div_le_iff₀ hN_pos]
      have hsq_le :
          (piltzSummatory k N) ^ 2 ≤ ((N : ℝ) * (2 * Real.log (N : ℝ)) ^ (k - 1)) ^ 2 :=
        pow_le_pow_left₀ hD_nonneg hD_le 2
      refine hsq_le.trans_eq ?_
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      have h4 : (2 : ℝ) ^ ((k - 1) * 2) = (4 : ℝ) ^ (k - 1) := by
        rw [mul_comm (k - 1) 2, pow_mul]
        norm_num
      rw [h4, mul_comm (k - 1) 2]
      ring
    refine ⟨hcs_upper, ?_⟩
    have hexp_split : k * k - 1 = (k - 1) ^ 2 + 2 * (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
      simp only [Nat.add_sub_cancel]
      have h1 : (m + 1) * (m + 1) = (m ^ 2 + 2 * m) + 1 := by ring
      rw [h1, Nat.add_sub_cancel]
    have hS_lower := (hmain N hN1).1
    calc
      c * ((Real.log (N : ℝ)) ^ ((k - 1) ^ 2)) * ((piltzSummatory k N) ^ 2 / (N : ℝ))
          ≤ c * ((Real.log (N : ℝ)) ^ ((k - 1) ^ 2)) *
              (((4 : ℝ) ^ (k - 1)) * (N : ℝ) * (Real.log (N : ℝ)) ^ (2 * (k - 1))) :=
          mul_le_mul_of_nonneg_left hcs_upper (by positivity)
      _ = ((4 : ℝ) ^ (k - 1)) *
            (c * (N : ℝ) * ((Real.log (N : ℝ)) ^ ((k - 1) ^ 2) *
              (Real.log (N : ℝ)) ^ (2 * (k - 1)))) := by ring
      _ = ((4 : ℝ) ^ (k - 1)) * (c * (N : ℝ) * (Real.log (N : ℝ)) ^ (k * k - 1)) := by
          rw [← pow_add, ← hexp_split]
      _ ≤ ((4 : ℝ) ^ (k - 1)) * piltzSecondMoment k N :=
          mul_le_mul_of_nonneg_left hS_lower (by positivity)

end TruthMines.PiltzDivisorLindelofAndHyperbolaBarriers
