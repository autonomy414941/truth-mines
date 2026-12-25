module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Choose.Sum
public import TruthMines.Results.SierpinskiSelfridgeCoverings.MersenneOrderAndCardinalityBarriers

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.SierpinskiSelfridgeCoverings

/-!
# Prime-Slice Valuation Engine for Sierpiński Prime Coverings

Unconditional pure-`ℕ` valuation and counting engine bounding the number of high-order primes
(`P^2 ∣ multOrderTwo r` and `P^3 ∣ multOrderTwo r`) in any finite prime covering set `S` of an
odd multiplier `k` whenever a Polignac sum `Q = k + 2^e` is prime and an odd prime `P` divides
`multOrderTwo Q`.
-/

/-- Pure-`ℕ` inequality `2^(i - 1) ≤ i!` for all `i ≥ 1`. -/
theorem two_pow_pred_le_factorial : ∀ {i : ℕ}, 1 ≤ i → 2 ^ (i - 1) ≤ Nat.factorial i
  | 0, h => by omega
  | 1, _ => by decide
  | i + 2, _ => by
      have ih := two_pow_pred_le_factorial (i := i + 1) (by omega)
      calc
        2 ^ (i + 2 - 1) = 2 * 2 ^ (i + 1 - 1) := by simp [Nat.pow_succ, mul_comm]
        _ ≤ (i + 2) * Nat.factorial (i + 1) :=
            Nat.mul_le_mul (by omega) ih
        _ = Nat.factorial (i + 2) := rfl

/-- Elementary falling-product bound `i! * s.choose i ≤ s^i` via `Nat.descFactorial`. -/
theorem factorial_mul_choose_le_pow (s i : ℕ) :
    Nat.factorial i * Nat.choose s i ≤ s ^ i := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow s i

/-- Geometric sum identity `(∑ j ∈ range s, 2^j) + 1 = 2^s` in `ℕ`. -/
theorem sum_two_pow_add_one : ∀ s : ℕ, (∑ j ∈ Finset.range s, 2 ^ j) + 1 = 2 ^ s
  | 0 => rfl
  | s + 1 => by
      rw [Finset.sum_range_succ, add_right_comm, sum_two_pow_add_one s, Nat.pow_succ]
      omega

/-- Pure-`ℕ` binomial bound `(s + 1)^s ≤ 3 * s^s` for all `s ≥ 1` (without real analysis). -/
theorem add_one_pow_le_three_mul_pow {s : ℕ} (hs : 1 ≤ s) :
    (s + 1) ^ s ≤ 3 * s ^ s := by
  have hpos : 0 < 2 ^ (s - 1) := Nat.pos_of_ne_zero (by positivity)
  suffices hmul : 2 ^ (s - 1) * (s + 1) ^ s ≤ 2 ^ (s - 1) * (3 * s ^ s) from
    Nat.le_of_mul_le_mul_left hmul hpos
  rw [add_comm s 1, add_pow]
  simp only [one_pow, one_mul, Nat.cast_id]
  rw [Finset.mul_sum]
  have hsplit : Finset.range (s + 1) = insert 0 ((Finset.Icc 1 s)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.sub_zero, Nat.choose_zero_right, mul_one]
  have hterm :
      ∑ i ∈ Finset.Icc 1 s, 2 ^ (s - 1) * (s ^ (s - i) * s.choose i) ≤
      ∑ i ∈ Finset.Icc 1 s, 2 ^ (s - i) * s ^ s := by
    refine Finset.sum_le_sum ?_
    intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi1, his⟩
    have hexp : s - 1 = (s - i) + (i - 1) := by omega
    calc
      2 ^ (s - 1) * (s ^ (s - i) * s.choose i)
          = 2 ^ (s - i) * s ^ (s - i) * (2 ^ (i - 1) * s.choose i) := by
            rw [hexp, pow_add]; ring
      _ ≤ 2 ^ (s - i) * s ^ (s - i) * (Nat.factorial i * s.choose i) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (two_pow_pred_le_factorial hi1))
      _ ≤ 2 ^ (s - i) * s ^ (s - i) * s ^ i :=
          Nat.mul_le_mul_left _ (factorial_mul_choose_le_pow s i)
      _ = 2 ^ (s - i) * s ^ s := by
          rw [mul_assoc, ← pow_add, show s - i + i = s by omega]
  have hsum_flip :
      ∑ i ∈ Finset.Icc 1 s, 2 ^ (s - i) * s ^ s ≤ 2 * 2 ^ (s - 1) * s ^ s := by
    rw [← Finset.sum_mul]
    refine Nat.mul_le_mul_right (s ^ s) ?_
    have hbij : ∑ i ∈ Finset.Icc 1 s, 2 ^ (s - i) = ∑ j ∈ Finset.range s, 2 ^ j := by
      refine Finset.sum_bij (fun i _ => s - i) ?_ ?_ ?_ ?_
      · intro i hi
        rcases Finset.mem_Icc.mp hi with ⟨hi1, his⟩
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ heq
        rcases Finset.mem_Icc.mp hi₁ with ⟨_, h₁⟩
        rcases Finset.mem_Icc.mp hi₂ with ⟨_, h₂⟩
        omega
      · intro j hj
        have hjlt : j < s := Finset.mem_range.mp hj
        exact ⟨s - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro _ _; rfl
    rw [hbij]
    have hgeom := sum_two_pow_add_one s
    have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, Nat.pow_succ, mul_comm]
    omega
  calc
    2 ^ (s - 1) * s ^ s + ∑ i ∈ Finset.Icc 1 s, 2 ^ (s - 1) * (s ^ (s - i) * s.choose i)
        ≤ 2 ^ (s - 1) * s ^ s + ∑ i ∈ Finset.Icc 1 s, 2 ^ (s - i) * s ^ s :=
        Nat.add_le_add_left hterm _
    _ ≤ 2 ^ (s - 1) * s ^ s + 2 * 2 ^ (s - 1) * s ^ s :=
        Nat.add_le_add_left hsum_flip _
    _ = 2 ^ (s - 1) * (3 * s ^ s) := by ring

/-- Pure-`ℕ` Stirling-free factorial bound `s^s ≤ 3^s * s!` for all `s : ℕ`. -/
theorem pow_self_le_three_pow_mul_factorial : ∀ s : ℕ, s ^ s ≤ 3 ^ s * Nat.factorial s
  | 0 => by decide
  | s + 1 => by
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · decide
      · calc
          (s + 1) ^ (s + 1) = (s + 1) * (s + 1) ^ s := by rw [Nat.pow_succ, mul_comm]
          _ ≤ (s + 1) * (3 * s ^ s) := Nat.mul_le_mul_left _ (add_one_pow_le_three_mul_pow hs)
          _ = 3 * (s + 1) * s ^ s := by ring
          _ ≤ 3 * (s + 1) * (3 ^ s * Nat.factorial s) :=
              Nat.mul_le_mul_left _ (pow_self_le_three_pow_mul_factorial s)
          _ = 3 ^ (s + 1) * Nat.factorial (s + 1) := by
              rw [Nat.pow_succ, Nat.factorial_succ]; ring

/-- The product of any finite set of distinct primes dividing `A` also divides `A`. -/
theorem prod_primes_dvd {T : Finset ℕ} {A : ℕ}
    (hprime : ∀ r ∈ T, Nat.Prime r) (hdvd : ∀ r ∈ T, r ∣ A) :
    (∏ r ∈ T, r) ∣ A := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T' hp_not ih =>
      rw [Finset.prod_insert hp_not]
      have hp : Nat.Prime p := hprime p (Finset.mem_insert_self p T')
      have hpA : p ∣ A := hdvd p (Finset.mem_insert_self p T')
      have ih_dvd : (∏ r ∈ T', r) ∣ A :=
        ih (fun r hr => hprime r (Finset.mem_insert_of_mem hr))
           (fun r hr => hdvd r (Finset.mem_insert_of_mem hr))
      have hcop : Nat.Coprime p (∏ r ∈ T', r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hr_p : Nat.Prime r := hprime r (Finset.mem_insert_of_mem hr)
        have hne : p ≠ r := fun heq => hp_not (heq ▸ hr)
        exact (hp.coprime_iff_not_dvd).mpr fun hpr =>
          hne ((hr_p.dvd_iff_eq hp.ne_one).mp hpr).symm
      exact hcop.mul_dvd_of_dvd_of_dvd hpA ih_dvd

/-- Any finite set `Q` of positive integers has product at least `|Q|!`. -/
theorem factorial_le_prod_pos_finset :
    ∀ (n : ℕ) {Q : Finset ℕ}, Q.card = n → (∀ q ∈ Q, 1 ≤ q) →
      Nat.factorial n ≤ ∏ q ∈ Q, q
  | 0, Q, hcard, _ => by
      rw [Finset.card_eq_zero.mp hcard]
      decide
  | n + 1, Q, hcard, hpos => by
      have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
      set m := Q.max' hne
      have hm_mem : m ∈ Q := Q.max'_mem hne
      have hsub : Q ⊆ Finset.Icc 1 m := fun q hq =>
        Finset.mem_Icc.mpr ⟨hpos q hq, Q.le_max' q hq⟩
      have hm_ge : n + 1 ≤ m := by
        have hle := Finset.card_le_card hsub
        rw [hcard, Nat.card_Icc] at hle
        omega
      set Q' := Q.erase m
      have hcard' : Q'.card = n := by
        rw [Finset.card_erase_of_mem hm_mem, hcard]; omega
      have ih := factorial_le_prod_pos_finset n hcard'
        (fun q hq => hpos q (Finset.mem_of_mem_erase hq))
      have hnot : m ∉ Q' := by simp [Q']
      rw [← Finset.insert_erase hm_mem, Finset.prod_insert hnot, Nat.factorial_succ]
      exact Nat.mul_le_mul hm_ge ih

/-- If `T` is a set of at least `s ≥ 1` distinct primes dividing `A > 0`, each congruent to
`1 (mod 2*h)` with `h ≥ 1`, then `(2*h)^s * s! < A`. -/
theorem mul_pow_factorial_lt_of_congruent_primes {T : Finset ℕ} {A h s : ℕ}
    (hA : 0 < A) (hh : 1 ≤ h) (hs : 1 ≤ s) (hcard : s ≤ T.card)
    (hprime : ∀ r ∈ T, Nat.Prime r)
    (hdvd : ∀ r ∈ T, r ∣ A)
    (hcong : ∀ r ∈ T, 2 * h ∣ r - 1) :
    (2 * h) ^ s * Nat.factorial s < A := by
  classical
  rcases Finset.exists_subset_card_eq hcard with ⟨T₀, hT₀_sub, hT₀_card⟩
  have hprod_le_A : (∏ r ∈ T₀, r) ≤ A :=
    Nat.le_of_dvd hA (prod_primes_dvd (fun r hr => hprime r (hT₀_sub hr))
      (fun r hr => hdvd r (hT₀_sub hr)))
  let g : ℕ → ℕ := fun r => (r - 1) / (2 * h)
  have hg_eq : ∀ r ∈ T₀, 2 * h * g r + 1 = r := by
    intro r hr
    have hr_gt1 : 1 < r := (hprime r (hT₀_sub hr)).one_lt
    have hmul : 2 * h * g r = r - 1 := Nat.mul_div_cancel' (hcong r (hT₀_sub hr))
    omega
  have hg_pos : ∀ r ∈ T₀, 1 ≤ g r := by
    intro r hr
    have hr_gt1 : 1 < r := (hprime r (hT₀_sub hr)).one_lt
    have hmul : 2 * h * g r = r - 1 := Nat.mul_div_cancel' (hcong r (hT₀_sub hr))
    by_contra h0
    have : g r = 0 := by omega
    rw [this, mul_zero] at hmul
    omega
  have hg_inj : Set.InjOn g ↑T₀ := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [← hg_eq r₁ hr₁, ← hg_eq r₂ hr₂, heq]
  set Q := T₀.image g
  have hQ_card : Q.card = s := by
    rw [Finset.card_image_of_injOn hg_inj, hT₀_card]
  have hQ_pos : ∀ q ∈ Q, 1 ≤ q := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨r, hr, rfl⟩
    exact hg_pos r hr
  have hfac_le : Nat.factorial s ≤ ∏ q ∈ Q, q :=
    factorial_le_prod_pos_finset s hQ_card hQ_pos
  rw [Finset.prod_image hg_inj] at hfac_le
  have hstep1 : (2 * h) ^ s * Nat.factorial s ≤ ∏ r ∈ T₀, (2 * h * g r) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hT₀_card]
    exact Nat.mul_le_mul_left _ hfac_le
  have hne : T₀.Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨r₀, hr₀⟩
  have hstrict : ∏ r ∈ T₀, (2 * h * g r) < ∏ r ∈ T₀, r := by
    have hnot₀ : r₀ ∉ T₀.erase r₀ := by simp
    rw [← Finset.insert_erase hr₀, Finset.prod_insert hnot₀, Finset.prod_insert hnot₀]
    have hlt₀ : 2 * h * g r₀ < r₀ := by have := hg_eq r₀ hr₀; omega
    have hpos_rest : 0 < ∏ r ∈ T₀.erase r₀, (2 * h * g r) := by
      refine Finset.prod_pos fun r hr => ?_
      have := hg_pos r (Finset.mem_of_mem_erase hr)
      positivity
    have hle_rest : ∏ r ∈ T₀.erase r₀, (2 * h * g r) ≤ ∏ r ∈ T₀.erase r₀, r := by
      refine Finset.prod_le_prod fun r hr => ?_
      have := hg_eq r (Finset.mem_of_mem_erase hr)
      omega
    calc
      (2 * h * g r₀) * ∏ r ∈ T₀.erase r₀, (2 * h * g r)
          < r₀ * ∏ r ∈ T₀.erase r₀, (2 * h * g r) :=
          Nat.mul_lt_mul_of_pos_right hlt₀ hpos_rest
      _ ≤ r₀ * ∏ r ∈ T₀.erase r₀, r :=
          Nat.mul_le_mul_left r₀ hle_rest
  exact lt_of_le_of_lt hstep1 (lt_of_lt_of_le hstrict hprod_le_A)

/-- Pure-analytic rational-window cardinality cap (zero scan loops): if `B₀ = (2 * h * s) / 3 ≥ 1`,
`u * (h / w + 1) ≤ s`, `k ≤ M`, `2^e ≤ M`, and `2 * M^w < B₀^u` (`w ≥ 1`), then any set `T` of
distinct primes dividing `k^h + 2^(e*h)` with `2*h ∣ r - 1` has `T.card < s`. -/
theorem card_lt_of_zero_loop_window {T : Finset ℕ} {k e h s u w M : ℕ}
    (hh : 1 ≤ h) (hs : 1 ≤ s) (hw : 1 ≤ w)
    (hkM : k ≤ M) (heM : 2 ^ e ≤ M)
    (huq : u * (h / w + 1) ≤ s)
    (hBpos : 1 ≤ (2 * h * s) / 3)
    (hwin : 2 * M ^ w < ((2 * h * s) / 3) ^ u)
    (hprime : ∀ r ∈ T, Nat.Prime r)
    (hdvd : ∀ r ∈ T, r ∣ k ^ h + 2 ^ (e * h))
    (hcong : ∀ r ∈ T, 2 * h ∣ r - 1) :
    T.card < s := by
  by_contra hge
  have hcard : s ≤ T.card := Nat.le_of_not_lt hge
  have hA_pos : 0 < k ^ h + 2 ^ (e * h) := by
    have : 0 < 2 ^ (e * h) := by positivity
    omega
  have hlt_A := mul_pow_factorial_lt_of_congruent_primes hA_pos hh hs hcard hprime hdvd hcong
  set B₀ := (2 * h * s) / 3
  have h3B : 3 * B₀ ≤ 2 * h * s := Nat.mul_div_le (2 * h * s) 3
  have hB_le_fac : B₀ ^ s ≤ (2 * h) ^ s * Nat.factorial s := by
    have h3pos : 0 < 3 ^ s := by positivity
    suffices hmul : 3 ^ s * B₀ ^ s ≤ 3 ^ s * ((2 * h) ^ s * Nat.factorial s) from
      Nat.le_of_mul_le_mul_left hmul h3pos
    calc
      3 ^ s * B₀ ^ s = (3 * B₀) ^ s := by rw [mul_pow]
      _ ≤ (2 * h * s) ^ s := Nat.pow_le_pow_left h3B s
      _ = (2 * h) ^ s * s ^ s := by rw [mul_pow]
      _ ≤ (2 * h) ^ s * (3 ^ s * Nat.factorial s) :=
          Nat.mul_le_mul_left _ (pow_self_le_three_pow_mul_factorial s)
      _ = 3 ^ s * ((2 * h) ^ s * Nat.factorial s) := by ring
  let q := h / w + 1
  have hq_pos : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le (h / w))
  have h_le_wq : h ≤ w * q := by
    have hdiv := Nat.div_add_mod h w
    have hmod : h % w < w := Nat.mod_lt h hw
    have hwq : w * q = w * (h / w) + w := by dsimp [q]; ring
    omega
  have hM_pos : 1 ≤ M := le_trans Nat.one_le_two_pow heM
  have hA_le : k ^ h + 2 ^ (e * h) ≤ 2 * M ^ (w * q) := by
    have hk_le : k ^ h ≤ M ^ h := Nat.pow_le_pow_left hkM h
    have he_le : 2 ^ (e * h) ≤ M ^ h := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left heM h
    have hMh_le : M ^ h ≤ M ^ (w * q) := Nat.pow_le_pow_right hM_pos h_le_wq
    omega
  have h2_le_2q : 2 ≤ 2 ^ q := by
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq_pos
  have h2Mwq : 2 * M ^ (w * q) < B₀ ^ s := by
    calc
      2 * M ^ (w * q) = 2 * (M ^ w) ^ q := by rw [pow_mul]
      _ ≤ 2 ^ q * (M ^ w) ^ q := Nat.mul_le_mul_right _ h2_le_2q
      _ = (2 * M ^ w) ^ q := by rw [mul_pow]
      _ < (B₀ ^ u) ^ q := Nat.pow_lt_pow_left hwin (Nat.succ_ne_zero (h / w))
      _ = B₀ ^ (u * q) := by rw [← pow_mul]
      _ ≤ B₀ ^ s := Nat.pow_le_pow_right hBpos huq
  exact Nat.lt_irrefl _ (lt_trans h2Mwq (lt_of_le_of_lt hB_le_fac (lt_of_lt_of_le hlt_A hA_le)))

/-- Fast chunked Polignac divisor scan over `q = 2*h*j + 1` for `1 ≤ j ≤ b₁`. -/
def isPolignacCandidateDivisor (k twoPowE h j : ℕ) : Bool :=
  let q := 2 * h * j + 1
  if (q % 3 == 0 && Nat.ble 4 q) || (q % 5 == 0 && Nat.ble 6 q) ||
     (q % 7 == 0 && Nat.ble 8 q) || (q % 11 == 0 && Nat.ble 12 q) ||
     (q % 13 == 0 && Nat.ble 14 q) || (q % 17 == 0 && Nat.ble 18 q) ||
     (q % 19 == 0 && Nat.ble 20 q) || (q % 23 == 0 && Nat.ble 24 q) then
    false
  else
    (powModBin k h q 32 + powModBin twoPowE h q 32) % q == 0

def listContainsNat : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: xs, y => (x == y) || listContainsNat xs y

theorem mem_of_listContainsNat : ∀ {xs : List ℕ} {y : ℕ},
    listContainsNat xs y = true → y ∈ xs
  | [], _, h => by simp [listContainsNat] at h
  | x :: xs, y, h => by
      unfold listContainsNat at h
      rcases Bool.or_eq_true_iff.mp h with hxy | hrest
      · exact List.mem_cons.mpr (Or.inl (beq_iff_eq.mp hxy).symm)
      · exact List.mem_cons.mpr (Or.inr (mem_of_listContainsNat hrest))

def checkPolignacLeaf (k twoPowE h b₁ : ℕ) (allowed : List ℕ) (j : ℕ) : Bool :=
  if Nat.ble 1 j && Nat.ble j b₁ then
    if isPolignacCandidateDivisor k twoPowE h j then listContainsNat allowed j else true
  else true

def checkPolignacTree (k twoPowE h b₁ : ℕ) (allowed : List ℕ) : ℕ → ℕ → Bool
  | 0, base => checkPolignacLeaf k twoPowE h b₁ allowed base
  | d + 1, base =>
      if Nat.ble (b₁ + 1) base then true
      else
        checkPolignacTree k twoPowE h b₁ allowed d base &&
          checkPolignacTree k twoPowE h b₁ allowed d (base + pow2Rec d)

theorem prime_cand_true_of_dvd {k e h j : ℕ}
    (hp : Nat.Prime (2 * h * j + 1))
    (hdvd : (2 * h * j + 1) ∣ k ^ h + 2 ^ (e * h)) :
    isPolignacCandidateDivisor k (2 ^ e) h j = true := by
  set q := 2 * h * j + 1
  unfold isPolignacCandidateDivisor
  have hwheel_false :
      ((q % 3 == 0 && Nat.ble 4 q) || (q % 5 == 0 && Nat.ble 6 q) ||
       (q % 7 == 0 && Nat.ble 8 q) || (q % 11 == 0 && Nat.ble 12 q) ||
       (q % 13 == 0 && Nat.ble 14 q) || (q % 17 == 0 && Nat.ble 18 q) ||
       (q % 19 == 0 && Nat.ble 20 q) || (q % 23 == 0 && Nat.ble 24 q)) = false := by
    by_contra htr
    have htr' : ((q % 3 == 0 && Nat.ble 4 q) || (q % 5 == 0 && Nat.ble 6 q) ||
       (q % 7 == 0 && Nat.ble 8 q) || (q % 11 == 0 && Nat.ble 12 q) ||
       (q % 13 == 0 && Nat.ble 14 q) || (q % 17 == 0 && Nat.ble 18 q) ||
       (q % 19 == 0 && Nat.ble 20 q) || (q % 23 == 0 && Nat.ble 24 q)) = true :=
      Bool.eq_true_of_not_eq_false htr
    have hbad : ∀ d : ℕ, 1 < d → (q % d == 0 && Nat.ble (d + 1) q) = true → False := by
      intro d hd1 hb
      rcases Bool.and_eq_true_iff.mp hb with ⟨hm, hle⟩
      have hdvd_d : d ∣ q := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hm)
      have hlt_d : d < q := Nat.le_of_ble_eq_true hle
      rcases (Nat.dvd_prime hp).mp hdvd_d with rfl | rfl <;> omega
    rcases Bool.or_eq_true_iff.mp htr' with h7 | h23
    · rcases Bool.or_eq_true_iff.mp h7 with h6 | h19
      · rcases Bool.or_eq_true_iff.mp h6 with h5 | h17
        · rcases Bool.or_eq_true_iff.mp h5 with h4 | h13
          · rcases Bool.or_eq_true_iff.mp h4 with h3 | h11
            · rcases Bool.or_eq_true_iff.mp h3 with h2 | h_7
              · rcases Bool.or_eq_true_iff.mp h2 with h_3 | h_5
                · exact hbad 3 (by decide) h_3
                · exact hbad 5 (by decide) h_5
              · exact hbad 7 (by decide) h_7
            · exact hbad 11 (by decide) h11
          · exact hbad 13 (by decide) h13
        · exact hbad 17 (by decide) h17
      · exact hbad 19 (by decide) h19
    · exact hbad 23 (by decide) h23
  change (if ((q % 3 == 0 && Nat.ble 4 q) || (q % 5 == 0 && Nat.ble 6 q) ||
       (q % 7 == 0 && Nat.ble 8 q) || (q % 11 == 0 && Nat.ble 12 q) ||
       (q % 13 == 0 && Nat.ble 14 q) || (q % 17 == 0 && Nat.ble 18 q) ||
       (q % 19 == 0 && Nat.ble 20 q) || (q % 23 == 0 && Nat.ble 24 q)) then false
     else (powModBin k h q 32 + powModBin (2 ^ e) h q 32) % q == 0) = true
  rw [hwheel_false]
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  rw [powModBin_eq k 32 h q, powModBin_eq (2 ^ e) 32 h q, ← pow_mul, ← Nat.add_mod]
  exact Nat.mod_eq_zero_of_dvd hdvd

theorem mem_allowed_of_checkPolignacTree {k twoPowE h b₁ : ℕ} {allowed : List ℕ} :
    ∀ {depth base j : ℕ}, base ≤ j → j < base + 2 ^ depth → 1 ≤ j → j ≤ b₁ →
      isPolignacCandidateDivisor k twoPowE h j = true →
      checkPolignacTree k twoPowE h b₁ allowed depth base = true →
      j ∈ allowed
  | 0, base, j, hle, hlt, hj1, hjb, hcand, hchk => by
      have hjeq : j = base := by simp at hlt; omega
      subst hjeq
      unfold checkPolignacTree checkPolignacLeaf at hchk
      rw [Nat.ble_eq_true_of_le hj1, Nat.ble_eq_true_of_le hjb, hcand] at hchk
      exact mem_of_listContainsNat (by simpa using hchk)
  | depth + 1, base, j, hle, hlt, hj1, hjb, hcand, hchk => by
      unfold checkPolignacTree at hchk
      by_cases hble : Nat.ble (b₁ + 1) base = true
      · have := Nat.le_of_ble_eq_true hble; omega
      · have hnot : Nat.ble (b₁ + 1) base = false := Bool.eq_false_iff.mpr hble
        rw [hnot] at hchk
        simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        rcases Bool.and_eq_true_iff.mp hchk with ⟨hL, hR⟩
        by_cases hmid : j < base + 2 ^ depth
        · exact mem_allowed_of_checkPolignacTree hle hmid hj1 hjb hcand hL
        · rw [pow2Rec_eq depth] at hR
          have hltR : j < (base + 2 ^ depth) + 2 ^ depth := by
            rw [Nat.pow_succ] at hlt; omega
          exact mem_allowed_of_checkPolignacTree (Nat.le_of_not_lt hmid) hltR hj1 hjb hcand hR

/-- Bounded-scan rational-window cardinality cap using a balanced binary verification tree of
depth `depth` (`b₁ < 1 + 2^depth`, stack depth `≤ depth + 5`). -/
theorem card_lt_of_scanned_window {T : Finset ℕ} {k e h b₁ depth s u w M : ℕ}
    {allowed : List ℕ}
    (hh : 1 ≤ h) (hw : 1 ≤ w) (hCs : allowed.length < s)
    (hcov_scan : b₁ < 1 + 2 ^ depth)
    (hcheck : checkPolignacTree k (2 ^ e) h b₁ allowed depth 1 = true)
    (hkM : k ≤ M) (heM : 2 ^ e ≤ M)
    (huq : u * (h / w + 1) ≤ s - allowed.length)
    (hwin : 2 * M ^ w < (2 * h * (b₁ + 1)) ^ u)
    (hprime : ∀ r ∈ T, Nat.Prime r)
    (hdvd : ∀ r ∈ T, r ∣ k ^ h + 2 ^ (e * h))
    (hcong : ∀ r ∈ T, 2 * h ∣ r - 1) :
    T.card < s := by
  classical
  by_contra hge
  have hcard : s ≤ T.card := Nat.le_of_not_lt hge
  rcases Finset.exists_subset_card_eq hcard with ⟨T₀, hT₀_sub, hT₀_card⟩
  have hA_pos : 0 < k ^ h + 2 ^ (e * h) := by
    have : 0 < 2 ^ (e * h) := by positivity
    omega
  have hprod_le_A : (∏ r ∈ T₀, r) ≤ k ^ h + 2 ^ (e * h) :=
    Nat.le_of_dvd hA_pos (prod_primes_dvd (fun r hr => hprime r (hT₀_sub hr))
      (fun r hr => hdvd r (hT₀_sub hr)))
  set C := allowed.length
  set T_low := T₀.filter (fun r => r ≤ 2 * h * b₁ + 1)
  set T_high := T₀.filter (fun r => ¬ r ≤ 2 * h * b₁ + 1)
  have hlow_le_C : T_low.card ≤ C := by
    let g : ℕ → ℕ := fun r => (r - 1) / (2 * h)
    have hg_maps : Set.MapsTo g ↑T_low ↑allowed.toFinset := by
      intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hrT₀, hr_le⟩
      have hr_p : Nat.Prime r := hprime r (hT₀_sub hrT₀)
      have hr_gt1 : 1 < r := hr_p.one_lt
      have hmul : 2 * h * g r = r - 1 := Nat.mul_div_cancel' (hcong r (hT₀_sub hrT₀))
      have hgr_ge1 : 1 ≤ g r := by
        by_contra h0; have : g r = 0 := by omega
        rw [this, mul_zero] at hmul; omega
      have hgr_le : g r ≤ b₁ := by
        have hle_mul : 2 * h * g r ≤ 2 * h * b₁ := by omega
        exact Nat.le_of_mul_le_mul_left hle_mul (by omega)
      have hreq : 2 * h * g r + 1 = r := by omega
      have hcand : isPolignacCandidateDivisor k (2 ^ e) h (g r) = true :=
        prime_cand_true_of_dvd (hreq.symm ▸ hr_p) (hreq.symm ▸ hdvd r (hT₀_sub hrT₀))
      exact List.mem_toFinset.mpr
        (mem_allowed_of_checkPolignacTree hgr_ge1 (lt_of_le_of_lt hgr_le hcov_scan)
          hgr_ge1 hgr_le hcand hcheck)
    have hg_inj : Set.InjOn g ↑T_low := by
      intro r₁ hr₁ r₂ hr₂ heq
      rcases Finset.mem_filter.mp hr₁ with ⟨h1, _⟩
      rcases Finset.mem_filter.mp hr₂ with ⟨h2, _⟩
      have m1 : 2 * h * g r₁ = r₁ - 1 := Nat.mul_div_cancel' (hcong r₁ (hT₀_sub h1))
      have m2 : 2 * h * g r₂ = r₂ - 1 := Nat.mul_div_cancel' (hcong r₂ (hT₀_sub h2))
      have p1 : 1 < r₁ := (hprime r₁ (hT₀_sub h1)).one_lt
      have p2 : 1 < r₂ := (hprime r₂ (hT₀_sub h2)).one_lt
      have e1 : 2 * h * g r₁ + 1 = r₁ := by omega
      have e2 : 2 * h * g r₂ + 1 = r₂ := by omega
      rw [← e1, ← e2, heq]
    exact le_trans (Finset.card_le_card_of_injOn g hg_maps hg_inj) (List.toFinset_card_le allowed)
  have hsum_cards : T_low.card + T_high.card = s := by
    rw [Finset.card_filter_add_card_filter_not, hT₀_card]
  have hhigh_ge : s - C ≤ T_high.card := by omega
  have hhigh_nonempty : T_high.Nonempty := Finset.card_pos.mp (by omega)
  have hhigh_gt : ∀ r ∈ T_high, 2 * h * (b₁ + 1) < r := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrT₀, hr_gt⟩
    rcases hcong r (hT₀_sub hrT₀) with ⟨j, hj⟩
    have hr_gt1 : 1 < r := (hprime r (hT₀_sub hrT₀)).one_lt
    have hmul_lt : 2 * h * b₁ < 2 * h * j := by omega
    have hbj : b₁ < j := Nat.lt_of_mul_lt_mul_left hmul_lt
    have hle_j : 2 * h * (b₁ + 1) ≤ 2 * h * j := Nat.mul_le_mul_left (2 * h) (by omega)
    omega
  have hB1_pos : 1 ≤ 2 * h * (b₁ + 1) := by
    have : 1 ≤ 2 * h := by omega
    exact Nat.mul_le_mul this (Nat.succ_le_succ (Nat.zero_le b₁))
  have hprod_gt : (2 * h * (b₁ + 1)) ^ (s - C) < ∏ r ∈ T₀, r := by
    have hpos_low : 1 ≤ ∏ r ∈ T_low, r :=
      Finset.one_le_prod fun r hr => (hprime r (hT₀_sub (Finset.mem_filter.mp hr).1)).pos
    rcases hhigh_nonempty with ⟨r₀, hr₀⟩
    have hhigh_strict : (2 * h * (b₁ + 1)) ^ T_high.card < ∏ r ∈ T_high, r := by
      have hcard_er : T_high.card = (T_high.erase r₀).card + 1 := by
        have := Finset.card_erase_add_one hr₀; omega
      have hnot₀ : r₀ ∉ T_high.erase r₀ := by simp
      conv_lhs => rw [hcard_er, Nat.pow_succ, mul_comm]
      conv_rhs => rw [← Finset.insert_erase hr₀, Finset.prod_insert hnot₀]
      have hpos_pow : 0 < (2 * h * (b₁ + 1)) ^ (T_high.erase r₀).card := by positivity
      have hle_er : (2 * h * (b₁ + 1)) ^ (T_high.erase r₀).card ≤ ∏ r ∈ T_high.erase r₀, r := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod fun r hr =>
          Nat.le_of_lt (hhigh_gt r (Finset.mem_of_mem_erase hr))
      calc
        (2 * h * (b₁ + 1)) * (2 * h * (b₁ + 1)) ^ (T_high.erase r₀).card
            < r₀ * (2 * h * (b₁ + 1)) ^ (T_high.erase r₀).card :=
            Nat.mul_lt_mul_of_pos_right (hhigh_gt r₀ hr₀) hpos_pow
        _ ≤ r₀ * ∏ r ∈ T_high.erase r₀, r := Nat.mul_le_mul_left r₀ hle_er
    have hpow_mono : (2 * h * (b₁ + 1)) ^ (s - C) ≤ (2 * h * (b₁ + 1)) ^ T_high.card :=
      Nat.pow_le_pow_right hB1_pos hhigh_ge
    have hsplit_prod : (∏ r ∈ T_low, r) * (∏ r ∈ T_high, r) = ∏ r ∈ T₀, r :=
      Finset.prod_filter_mul_prod_filter_not T₀ (fun r => r ≤ 2 * h * b₁ + 1) id
    calc
      (2 * h * (b₁ + 1)) ^ (s - C)
          ≤ 1 * (2 * h * (b₁ + 1)) ^ T_high.card := by simpa using hpow_mono
      _ < (∏ r ∈ T_low, r) * (∏ r ∈ T_high, r) :=
          Nat.mul_lt_mul_of_le_of_lt hpos_low hhigh_strict
            (lt_of_lt_of_le Nat.zero_lt_one hpos_low)
      _ = ∏ r ∈ T₀, r := hsplit_prod
  let q := h / w + 1
  have hq_pos : 1 ≤ q := Nat.succ_le_succ (Nat.zero_le (h / w))
  have h_le_wq : h ≤ w * q := by
    have hdiv := Nat.div_add_mod h w
    have hmod : h % w < w := Nat.mod_lt h hw
    have hwq : w * q = w * (h / w) + w := by dsimp [q]; ring
    omega
  have hM_pos : 1 ≤ M := le_trans Nat.one_le_two_pow heM
  have hA_le : k ^ h + 2 ^ (e * h) ≤ 2 * M ^ (w * q) := by
    have hk_le : k ^ h ≤ M ^ h := Nat.pow_le_pow_left hkM h
    have he_le : 2 ^ (e * h) ≤ M ^ h := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left heM h
    have hMh_le : M ^ h ≤ M ^ (w * q) := Nat.pow_le_pow_right hM_pos h_le_wq
    omega
  have h2_le_2q : 2 ≤ 2 ^ q := by
    calc
      2 = 2 ^ 1 := by ring
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq_pos
  have h2Mwq : 2 * M ^ (w * q) < (2 * h * (b₁ + 1)) ^ (s - C) := by
    calc
      2 * M ^ (w * q) = 2 * (M ^ w) ^ q := by rw [pow_mul]
      _ ≤ 2 ^ q * (M ^ w) ^ q := Nat.mul_le_mul_right _ h2_le_2q
      _ = (2 * M ^ w) ^ q := by rw [mul_pow]
      _ < ((2 * h * (b₁ + 1)) ^ u) ^ q :=
          Nat.pow_lt_pow_left hwin (Nat.succ_ne_zero (h / w))
      _ = (2 * h * (b₁ + 1)) ^ (u * q) := by rw [← pow_mul]
      _ ≤ (2 * h * (b₁ + 1)) ^ (s - C) := Nat.pow_le_pow_right hB1_pos huq
  exact Nat.lt_irrefl _ (lt_trans h2Mwq (lt_of_lt_of_le hprod_gt (le_trans hprod_le_A hA_le)))

/-- Certificate that an odd prime `P ∣ Q - 1` divides `multOrderTwo Q` via `2^((Q-1)/P) ≢ 1`. -/
theorem prime_dvd_multOrderTwo_of_pow_div_ne_one {Q P : ℕ}
    (hQ : Nat.Prime Q) (hQ2 : Q ≠ 2) (hP : Nat.Prime P)
    (hdvd_pred : (Q - 1) % P = 0)
    (hpow : powModBin 2 ((Q - 1) / P) Q 32 ≠ 1) :
    P ∣ multOrderTwo Q := by
  by_contra hnot
  have hcop : Nat.Coprime (multOrderTwo Q) P := (hP.coprime_iff_not_dvd.mpr hnot).symm
  have hdvd_Q1 : multOrderTwo Q ∣ Q - 1 := multOrderTwo_dvd_pred hQ hQ2
  have hP_mul : P * ((Q - 1) / P) = Q - 1 :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd_pred)
  have hdvd_div : multOrderTwo Q ∣ (Q - 1) / P :=
    hcop.dvd_of_dvd_mul_left (hP_mul.symm ▸ hdvd_Q1)
  have hoddQ : Odd Q := odd_of_prime_ne_two hQ hQ2
  have hmod : 2 ^ ((Q - 1) / P) ≡ 1 [MOD Q] :=
    (two_pow_modEq_one_iff_multOrderTwo_dvd hoddQ).mpr hdvd_div
  have heq1 : powModBin 2 ((Q - 1) / P) Q 32 = 1 := by
    rw [powModBin_eq 2 32 ((Q - 1) / P) Q, hmod, Nat.mod_eq_of_lt hQ.one_lt]
  exact hpow heq1

/-- Prime-power extraction `(v, u)` with `P^v * u = d` and `¬ (P ∣ u)`. -/
def stripPrimeAux (P : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, d => (0, d)
  | fuel + 1, d =>
      if d % P == 0 then
        let res := stripPrimeAux P fuel (d / P)
        (res.1 + 1, res.2)
      else (0, d)

def stripPrime (P d : ℕ) : ℕ × ℕ := stripPrimeAux P d d

theorem stripPrimeAux_spec {P : ℕ} (hP : 1 < P) :
    ∀ {fuel d : ℕ}, 0 < d → d ≤ fuel →
      P ^ (stripPrimeAux P fuel d).1 * (stripPrimeAux P fuel d).2 = d ∧
      ¬ (P ∣ (stripPrimeAux P fuel d).2) ∧
      0 < (stripPrimeAux P fuel d).2
  | 0, d, hd0, hle => by omega
  | fuel + 1, d, hd0, hle => by
      unfold stripPrimeAux
      by_cases hmod : (d % P == 0) = true
      · rw [hmod]
        simp only [↓reduceIte]
        have hdvd : P ∣ d := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
        have hmul : P * (d / P) = d := Nat.mul_div_cancel' hdvd
        have hdP_pos : 0 < d / P := Nat.div_pos (Nat.le_of_dvd hd0 hdvd) (by omega)
        have hdP_lt : d / P < d := Nat.div_lt_self hd0 hP
        have hdP_le : d / P ≤ fuel := Nat.le_of_lt_succ (lt_of_lt_of_le hdP_lt hle)
        obtain ⟨h1, h2, h3⟩ := stripPrimeAux_spec hP hdP_pos hdP_le
        refine ⟨?_, h2, h3⟩
        rw [Nat.pow_succ, mul_comm (P ^ _), mul_assoc, h1, hmul]
      · have hmf : (d % P == 0) = false := Bool.eq_false_iff.mpr hmod
        rw [hmf]
        change P ^ 0 * d = d ∧ ¬ (P ∣ d) ∧ 0 < d
        refine ⟨one_mul d, fun hpd => hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hpd)), hd0⟩

theorem stripPrime_spec {P d : ℕ} (hP : 1 < P) (hd : 0 < d) :
    P ^ (stripPrime P d).1 * (stripPrime P d).2 = d ∧
    ¬ (P ∣ (stripPrime P d).2) ∧
    0 < (stripPrime P d).2 :=
  stripPrimeAux_spec hP hd (le_refl d)

/-- Subtraction-free `ℕ` odd-power divisibility: `r ∣ X + 1` and `Odd h` imply `r ∣ X^h + 1`. -/
theorem dvd_pow_add_one_of_odd {r X : ℕ} (hdvd : r ∣ X + 1) :
    ∀ {h : ℕ}, Odd h → r ∣ X ^ h + 1 := by
  intro h ⟨m, hm⟩
  subst hm
  induction m with
  | zero => simpa using hdvd
  | succ m ih =>
      have hid : (X ^ (2 * (m + 1) + 1) + 1) + X * (X + 1) =
          X ^ 2 * (X ^ (2 * m + 1) + 1) + (X + 1) := by ring
      have hrhs : r ∣ X ^ 2 * (X ^ (2 * m + 1) + 1) + (X + 1) :=
        dvd_add (dvd_mul_of_dvd_right ih (X ^ 2)) hdvd
      rw [← hid] at hrhs
      exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hdvd X)).mpr hrhs

/-- Negative-slice congruence lifting: if `r` is an odd prime dividing `k * 2^n + 1` and
`multOrderTwo r ∣ (n + e) * h` with `Odd h`, then `r ∣ k^h + 2^(e*h)`. -/
theorem dvd_polignac_pow_of_multOrderTwo_dvd {r k n e h : ℕ}
    (hodd_r : Odd r) (hodd_h : Odd h)
    (hdvd_term : r ∣ k * 2 ^ n + 1)
    (hord_dvd : multOrderTwo r ∣ (n + e) * h) :
    r ∣ k ^ h + 2 ^ (e * h) := by
  have h1 : r ∣ (k * 2 ^ n) ^ h + 1 := dvd_pow_add_one_of_odd hdvd_term hodd_h
  have h2 : r ∣ ((k * 2 ^ n) ^ h + 1) * 2 ^ (e * h) := dvd_mul_of_dvd_left h1 _
  have hexpand : ((k * 2 ^ n) ^ h + 1) * 2 ^ (e * h) =
      (k ^ h + 2 ^ (e * h)) + k ^ h * (2 ^ ((n + e) * h) - 1) := by
    have hge1 : 1 ≤ 2 ^ ((n + e) * h) := Nat.one_le_two_pow
    have hpow : (2 ^ n) ^ h * 2 ^ (e * h) = 2 ^ ((n + e) * h) := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [mul_pow, add_mul, one_mul, mul_assoc, hpow]
    zify [hge1]
    ring
  rw [hexpand] at h2
  have hmod1 : 2 ^ ((n + e) * h) ≡ 1 [MOD r] :=
    (two_pow_modEq_one_iff_multOrderTwo_dvd hodd_r).mpr hord_dvd
  have hdvd_mers : r ∣ k ^ h * (2 ^ ((n + e) * h) - 1) :=
    dvd_mul_of_dvd_right (dvd_two_pow_sub_one_iff_modEq.mpr hmod1) (k ^ h)
  exact (Nat.dvd_add_iff_left hdvd_mers).mpr h2

/-- Existence of positive CRT negative-slice exponents `n ≥ 1` with `n % M = c` and `U ∣ n + e`. -/
theorem exists_pos_exponent_mod_and_dvd {M U c e : ℕ}
    (hM : 1 ≤ M) (hU : 1 ≤ U) (hc : c < M) (hcop : Nat.Coprime M U) :
    ∃ n : ℕ, 1 ≤ n ∧ n % M = c ∧ U ∣ n + e := by
  let f : Fin U → Fin U := fun t => ⟨(c + t.1 * M + e) % U, Nat.mod_lt _ hU⟩
  have hinj : Function.Injective f := by
    intro t₁ t₂ hfeq
    have hmod_eq : (c + t₁.1 * M + e) % U = (c + t₂.1 * M + e) % U :=
      congrArg Fin.val hfeq
    wlog hle : t₁.1 ≤ t₂.1 generalizing t₁ t₂
    · exact (this hfeq.symm hmod_eq.symm (Nat.le_of_not_le hle)).symm
    have hadd : (c + t₁.1 * M + e) + (t₂.1 - t₁.1) * M = c + t₂.1 * M + e := by
      have : t₁.1 * M + (t₂.1 - t₁.1) * M = t₂.1 * M := by
        rw [← add_mul, Nat.add_sub_of_le hle]
      omega
    have hmeq : (c + t₁.1 * M + e) + (t₂.1 - t₁.1) * M ≡ (c + t₁.1 * M + e) + 0 [MOD U] := by
      rw [hadd, add_zero]
      exact hmod_eq.symm
    have hrem0 : (t₂.1 - t₁.1) * M ≡ 0 [MOD U] := Nat.ModEq.add_left_cancel' _ hmeq
    have hdvdU : U ∣ (t₂.1 - t₁.1) * M :=
      Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hrem0)
    have hdvd_diff : U ∣ t₂.1 - t₁.1 := hcop.symm.dvd_of_dvd_mul_right hdvdU
    have hdiff_lt : t₂.1 - t₁.1 < U := by omega
    have hdiff0 : t₂.1 - t₁.1 = 0 := by
      by_contra hpos
      have hge := Nat.le_of_dvd (Nat.pos_of_ne_zero hpos) hdvd_diff
      omega
    exact Fin.ext (by omega)
  have hsurj : Function.Surjective f := Finite.surjective_of_injective hinj
  rcases hsurj ⟨0, hU⟩ with ⟨t, ht⟩
  have hmod0 : (c + t.1 * M + e) % U = 0 := congrArg Fin.val ht
  refine ⟨c + (t.1 + U) * M, ?_, ?_, ?_⟩
  · have : 1 ≤ U * M := Nat.mul_le_mul hU hM
    have : U * M ≤ (t.1 + U) * M := Nat.mul_le_mul_right M (by omega)
    omega
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  · have hsum : c + (t.1 + U) * M + e = (c + t.1 * M + e) + U * M := by ring
    rw [hsum]
    exact dvd_add (Nat.dvd_of_mod_eq_zero hmod0) ⟨M, rfl⟩

/-- Residue fiber bound: in `range (d * q)`, each residue class modulo `d > 0` has size `≤ q`. -/
theorem card_filter_mod_eq_le {d q r₀ : ℕ} (hd : 0 < d) :
    ((Finset.range (d * q)).filter (fun c => c % d = r₀)).card ≤ q := by
  have hmaps : Set.MapsTo (fun c => c / d)
      ↑((Finset.range (d * q)).filter (fun c => c % d = r₀)) ↑(Finset.range q) := by
    intro c hc
    have hlt : c < d * q := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
    exact Finset.mem_range.mpr (Nat.div_lt_iff_lt_mul hd |>.mpr (by simpa [mul_comm] using hlt))
  have hinj : Set.InjOn (fun c => c / d)
      ↑((Finset.range (d * q)).filter (fun c => c % d = r₀)) := by
    intro c₁ hc₁ c₂ hc₂ hdiv
    have hm1 : c₁ % d = r₀ := (Finset.mem_filter.mp hc₁).2
    have hm2 : c₂ % d = r₀ := (Finset.mem_filter.mp hc₂).2
    dsimp at hdiv
    rw [← Nat.div_add_mod c₁ d, ← Nat.div_add_mod c₂ d, hdiv, hm1, hm2]
  simpa using Finset.card_le_card_of_injOn (fun c => c / d) hmaps hinj

/-- Shared fiber cardinality lemma: if `d ∣ P^L` (`P^L = d * q`, `0 < d`), then for any odd
prime `r` with `d ∣ multOrderTwo r`, at most `q` indices `c ∈ range (P^L)` with
`n_of c % (P^L) = c` can satisfy `r ∣ k * 2^(n_of c) + 1`. -/
theorem card_fiber_le_of_dvd_multOrderTwo {k P L d q r : ℕ} {n_of r_of : ℕ → ℕ}
    (hd : 0 < d) (hPL : P ^ L = d * q) (hr_p : Nat.Prime r) (hr2 : r ≠ 2)
    (hd_ord : d ∣ multOrderTwo r)
    (hn_mod : ∀ c ∈ Finset.range (P ^ L), n_of c % (P ^ L) = c)
    (hr_dvd : ∀ c ∈ Finset.range (P ^ L), r_of c = r → r ∣ k * 2 ^ (n_of c) + 1) :
    ((Finset.range (P ^ L)).filter (fun c => r_of c = r)).card ≤ q := by
  classical
  set F := (Finset.range (P ^ L)).filter (fun c => r_of c = r)
  by_cases hne : F.Nonempty
  · rcases hne with ⟨c₀, hc₀⟩
    rcases Finset.mem_filter.mp hc₀ with ⟨hc₀_rng, hc₀_eq⟩
    have hsub : F ⊆ (Finset.range (d * q)).filter (fun c => c % d = c₀ % d) := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, hc_eq⟩
      refine Finset.mem_filter.mpr ⟨hPL ▸ hc_rng, ?_⟩
      have hmeq_ord : n_of c ≡ n_of c₀ [MOD multOrderTwo r] :=
        mod_multOrderTwo_eq_of_dvd_sierpinskiTerm hr_p hr2
          (hr_dvd c hc_rng hc_eq) (hr_dvd c₀ hc₀_rng hc₀_eq)
      have hmeq_d : n_of c ≡ n_of c₀ [MOD d] := Nat.ModEq.of_dvd hd_ord hmeq_ord
      have hd_PL : d ∣ P ^ L := ⟨q, hPL⟩
      have hm1 : n_of c % d = c % d := by
        calc
          n_of c % d = (n_of c % P ^ L) % d := (Nat.mod_mod_of_dvd _ hd_PL).symm
          _ = c % d := by rw [hn_mod c hc_rng]
      have hm2 : n_of c₀ % d = c₀ % d := by
        calc
          n_of c₀ % d = (n_of c₀ % P ^ L) % d := (Nat.mod_mod_of_dvd _ hd_PL).symm
          _ = c₀ % d := by rw [hn_mod c₀ hc₀_rng]
      rw [← hm1, ← hm2]
      exact hmeq_d
    exact le_trans (Finset.card_le_card hsub) (card_filter_mod_eq_le hd)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- CRT Negative-Slice Covering Map: constructs `P^L` positive exponents `n_of c` covering all
residues modulo `P^L` and congruent to `-e` modulo the prime-to-`P` order product `U`, forcing
every covering prime `r_of c ∈ S` to satisfy `P ∣ multOrderTwo (r_of c)` and prime-power Polignac
divisibility. -/
theorem exists_crt_covering_map {k e P L : ℕ} {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet k S)
    (hQ : Nat.Prime (k + 2 ^ e))
    (hP : Nat.Prime P) (hP3 : 3 ≤ P)
    (hPQ : P ∣ multOrderTwo (k + 2 ^ e)) :
    ∃ (n_of r_of : ℕ → ℕ),
      (∀ c ∈ Finset.range (P ^ L), 1 ≤ n_of c ∧ n_of c % (P ^ L) = c) ∧
      (∀ c ∈ Finset.range (P ^ L),
        r_of c ∈ S.filter (· ≠ 2) ∧
        Nat.Prime (r_of c) ∧
        Odd (r_of c) ∧
        r_of c ∣ k * 2 ^ (n_of c) + 1 ∧
        P ∣ multOrderTwo (r_of c)) ∧
      (∀ c ∈ Finset.range (P ^ L), ∀ a : ℕ, 1 ≤ a →
        P ^ a ∣ multOrderTwo (r_of c) →
        ¬ (P ^ (a + 1) ∣ multOrderTwo (r_of c)) →
        r_of c ∣ k ^ (P ^ a) + 2 ^ (e * P ^ a) ∧ 2 * P ^ a ∣ r_of c - 1) := by
  classical
  set S_odd := S.filter (· ≠ 2)
  have hS_odd_spec : ∀ p ∈ S_odd, Nat.Prime p ∧ p ≠ 2 ∧ Odd p ∧ 0 < multOrderTwo p := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hp2⟩
    have hpr : Nat.Prime p := hcov.1 p hpS
    have hodd : Odd p := odd_of_prime_ne_two hpr hp2
    exact ⟨hpr, hp2, hodd, (multOrderTwo_spec hodd).1⟩
  let u_part : ℕ → ℕ := fun p => (stripPrime P (multOrderTwo p)).2
  set U := ∏ p ∈ S_odd, u_part p
  have hU_pos : 1 ≤ U := by
    refine Finset.one_le_prod fun p hp => ?_
    have hord_pos := (hS_odd_spec p hp).2.2.2
    exact (stripPrime_spec hP.one_lt hord_pos).2.2
  have hcop_PU : Nat.Coprime P U := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hord_pos := (hS_odd_spec p hp).2.2.2
    have hndvd := (stripPrime_spec hP.one_lt hord_pos).2.1
    exact hP.coprime_iff_not_dvd.mpr hndvd
  have hcop_PL_U : Nat.Coprime (P ^ L) U := hcop_PU.pow_left L
  have hPL_pos : 1 ≤ P ^ L := Nat.one_le_pow L P hP.pos
  have hex_n : ∀ c : ℕ, ∃ n : ℕ, 1 ≤ n ∧ (c < P ^ L → n % (P ^ L) = c ∧ U ∣ n + e) := by
    intro c
    by_cases hc : c < P ^ L
    · rcases exists_pos_exponent_mod_and_dvd hPL_pos hU_pos hc hcop_PL_U with ⟨n, hn1, hmod, hdvd⟩
      exact ⟨n, hn1, fun _ => ⟨hmod, hdvd⟩⟩
    · exact ⟨1, le_refl 1, fun h => absurd h hc⟩
  choose n_of hn_of using hex_n
  have hex_r : ∀ c : ℕ, ∃ r ∈ S_odd, r ∣ k * 2 ^ (n_of c) + 1 := by
    intro c
    have hn1 : 1 ≤ n_of c := (hn_of c).1
    rcases hcov.2 (n_of c) hn1 with ⟨r, hrS, hrdvd⟩
    have hr2 : r ≠ 2 := by
      intro h2; subst h2
      exact not_two_dvd_sierpinskiTerm k hn1 hrdvd
    exact ⟨r, Finset.mem_filter.mpr ⟨hrS, hr2⟩, hrdvd⟩
  choose r_of hr_mem hr_dvd using hex_r
  refine ⟨n_of, r_of, ?_, ?_, ?_⟩
  · intro c hc
    have hlt : c < P ^ L := Finset.mem_range.mp hc
    exact ⟨(hn_of c).1, ((hn_of c).2 hlt).1⟩
  · intro c hc
    have hlt : c < P ^ L := Finset.mem_range.mp hc
    have hU_dvd : U ∣ n_of c + e := ((hn_of c).2 hlt).2
    obtain ⟨hr_p, hr2, hr_odd, hr_ord_pos⟩ := hS_odd_spec (r_of c) (hr_mem c)
    refine ⟨hr_mem c, hr_p, hr_odd, hr_dvd c, ?_⟩
    by_contra hP_ndvd
    obtain ⟨hstrip_eq, _, _⟩ := stripPrime_spec hP.one_lt hr_ord_pos
    have hv0 : (stripPrime P (multOrderTwo (r_of c))).1 = 0 := by
      by_contra hv_ne
      have hPdvd : P ∣ P ^ (stripPrime P (multOrderTwo (r_of c))).1 :=
        dvd_pow_self P hv_ne
      exact hP_ndvd (hstrip_eq ▸ dvd_mul_of_dvd_left hPdvd _)
    have hu_eq : u_part (r_of c) = multOrderTwo (r_of c) := by
      change (stripPrime P (multOrderTwo (r_of c))).2 = multOrderTwo (r_of c)
      rw [hv0, pow_zero, one_mul] at hstrip_eq
      exact hstrip_eq
    have hord_dvd_U : multOrderTwo (r_of c) ∣ U :=
      hu_eq ▸ Finset.dvd_prod_of_mem u_part (hr_mem c)
    have hord_dvd_ne : multOrderTwo (r_of c) ∣ n_of c + e := dvd_trans hord_dvd_U hU_dvd
    rcases hord_dvd_ne with ⟨u_mult, hu_mult⟩
    have hn_eq : n_of c = u_mult * multOrderTwo (r_of c) - e := by
      rw [mul_comm] at hu_mult; omega
    have hle_ne : e ≤ u_mult * multOrderTwo (r_of c) := by
      rw [mul_comm] at hu_mult; omega
    have hdvd_Q : r_of c ∣ k + 2 ^ e :=
      (dvd_negSlice_iff_dvd_polignac hr_odd (dvd_refl _) hle_ne).mp (hn_eq ▸ hr_dvd c)
    have hreq_Q : r_of c = k + 2 ^ e := (hQ.dvd_iff_eq hr_p.ne_one).mp hdvd_Q |>.symm
    exact hP_ndvd (hreq_Q.symm ▸ hPQ)
  · intro c hc a _ hPa_dvd hPa1_ndvd
    have hlt : c < P ^ L := Finset.mem_range.mp hc
    have hU_dvd : U ∣ n_of c + e := ((hn_of c).2 hlt).2
    obtain ⟨hr_p, hr2, hr_odd, hr_ord_pos⟩ := hS_odd_spec (r_of c) (hr_mem c)
    obtain ⟨hstrip_eq, _, _⟩ := stripPrime_spec hP.one_lt hr_ord_pos
    have hv_le_a : (stripPrime P (multOrderTwo (r_of c))).1 ≤ a := by
      by_contra hgt
      have hge : a + 1 ≤ (stripPrime P (multOrderTwo (r_of c))).1 := by omega
      have hpow_dvd : P ^ (a + 1) ∣ P ^ (stripPrime P (multOrderTwo (r_of c))).1 :=
        Nat.pow_dvd_pow P hge
      exact hPa1_ndvd (hstrip_eq ▸ dvd_mul_of_dvd_left hpow_dvd _)
    have hord_dvd_PaU : multOrderTwo (r_of c) ∣ P ^ a * U := by
      rw [← hstrip_eq]
      exact mul_dvd_mul (Nat.pow_dvd_pow P hv_le_a) (Finset.dvd_prod_of_mem u_part (hr_mem c))
    have hPaU_dvd : P ^ a * U ∣ (n_of c + e) * P ^ a := by
      rw [mul_comm (P ^ a) U]
      exact mul_dvd_mul_right hU_dvd (P ^ a)
    have hodd_P : Odd P := odd_of_prime_ne_two hP (by omega)
    have hodd_Pa : Odd (P ^ a) := Odd.pow hodd_P
    have hdvd_pol : r_of c ∣ k ^ (P ^ a) + 2 ^ (e * P ^ a) :=
      dvd_polignac_pow_of_multOrderTwo_dvd hr_odd hodd_Pa (hr_dvd c) (dvd_trans hord_dvd_PaU hPaU_dvd)
    have h2_dvd : 2 ∣ r_of c - 1 := by
      rcases hr_odd with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    have hPa_pred : P ^ a ∣ r_of c - 1 :=
      dvd_trans hPa_dvd (multOrderTwo_dvd_pred hr_p hr2)
    have hcop_2Pa : Nat.Coprime 2 (P ^ a) :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
        rcases hodd_Pa with ⟨m, hm⟩; omega))
    exact ⟨hdvd_pol, hcop_2Pa.mul_dvd_of_dvd_of_dvd h2_dvd hPa_pred⟩

/-- Second-Order Prime-Slice Lower Bound (`P^2 ∣ multOrderTwo r`):
If `Q = k + 2^e` is prime with `P ∣ multOrderTwo Q` (`P ≥ 3` prime) and every finite set of primes
congruent to `1 (mod 2*P)` dividing `k^P + 2^(e*P)` has size `< s₁`, then any prime covering set
`S` of `k` contains at least `(P - (s₁ - 1)) * P` primes `r ∈ S` with `P^2 ∣ multOrderTwo r`. -/
theorem card_primes_sq_dvd_multOrderTwo_ge {k e P s₁ : ℕ} {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet k S)
    (hQ : Nat.Prime (k + 2 ^ e))
    (hP : Nat.Prime P) (hP3 : 3 ≤ P)
    (hPQ : P ∣ multOrderTwo (k + 2 ^ e))
    (hs₁_pos : 1 ≤ s₁)
    (hcap₁ : ∀ T : Finset ℕ,
      (∀ r ∈ T, Nat.Prime r) →
      (∀ r ∈ T, r ∣ k ^ P + 2 ^ (e * P)) →
      (∀ r ∈ T, 2 * P ∣ r - 1) →
      T.card < s₁) :
    (P - (s₁ - 1)) * P ≤ (S.filter (fun r => r ≠ 2 ∧ P ^ 2 ∣ multOrderTwo r)).card := by
  classical
  obtain ⟨n_of, r_of, hn_spec, hr_spec, hlift_spec⟩ :=
    exists_crt_covering_map (L := 2) hcov hQ hP hP3 hPQ
  set C_all := Finset.range (P ^ 2)
  set S_odd := S.filter (· ≠ 2)
  set B₁ := (S_odd.filter (fun r => P ∣ multOrderTwo r ∧ ¬ (P ^ 2 ∣ multOrderTwo r))).filter
      (fun r => (C_all.filter (fun c => r_of c = r)).Nonempty)
  set S₂ := S_odd.filter (fun r => P ^ 2 ∣ multOrderTwo r)
  have hB₁_lt : B₁.card < s₁ := by
    refine hcap₁ B₁ ?_ ?_ ?_
    · intro r hr
      exact hcov.1 r (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, c, hc⟩
      rcases Finset.mem_filter.mp hr1 with ⟨_, hP_r, hP2_r⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, rfl⟩
      simpa using (hlift_spec c hc_rng 1 (le_refl 1) (by simpa using hP_r) hP2_r).1
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, c, hc⟩
      rcases Finset.mem_filter.mp hr1 with ⟨_, hP_r, hP2_r⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, rfl⟩
      simpa using (hlift_spec c hc_rng 1 (le_refl 1) (by simpa using hP_r) hP2_r).2
  have hcover : C_all ⊆ (B₁ ∪ S₂).biUnion (fun r => C_all.filter (fun c => r_of c = r)) := by
    intro c hc
    obtain ⟨hr_mem, _, _, _, hP_ord⟩ := hr_spec c hc
    refine Finset.mem_biUnion.mpr ⟨r_of c, ?_, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
    by_cases hP2 : P ^ 2 ∣ multOrderTwo (r_of c)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr_mem, hP2⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩⟩)
      exact Finset.mem_filter.mpr ⟨hr_mem, hP_ord, hP2⟩
  have hdisj_B₁_S₂ : Disjoint B₁ S₂ := by
    rw [Finset.disjoint_left]
    intro r hrB hrS
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hrB).1).2.2 (Finset.mem_filter.mp hrS).2
  have hsum_B₁ : ∑ r ∈ B₁, (C_all.filter (fun c => r_of c = r)).card ≤ (s₁ - 1) * P := by
    calc
      ∑ r ∈ B₁, (C_all.filter (fun c => r_of c = r)).card
          ≤ ∑ _r ∈ B₁, P := by
            refine Finset.sum_le_sum fun r hr => ?_
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp hr).1 with ⟨hr_odd_mem, hP_r, _⟩
            rcases Finset.mem_filter.mp hr_odd_mem with ⟨hrS, hr2⟩
            exact card_fiber_le_of_dvd_multOrderTwo hP.pos (by ring : P ^ 2 = P * P)
              (hcov.1 r hrS) hr2 hP_r
              (fun c hc => (hn_spec c hc).2)
              (fun c hc heq => heq ▸ (hr_spec c hc).2.2.2.1)
      _ = B₁.card * P := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (s₁ - 1) * P := Nat.mul_le_mul_right P (by omega)
  have hsum_S₂ : ∑ r ∈ S₂, (C_all.filter (fun c => r_of c = r)).card ≤ S₂.card := by
    calc
      ∑ r ∈ S₂, (C_all.filter (fun c => r_of c = r)).card
          ≤ ∑ _r ∈ S₂, 1 := by
            refine Finset.sum_le_sum fun r hr => ?_
            rcases Finset.mem_filter.mp hr with ⟨hr_odd_mem, hP2_r⟩
            rcases Finset.mem_filter.mp hr_odd_mem with ⟨hrS, hr2⟩
            exact card_fiber_le_of_dvd_multOrderTwo (Nat.pos_of_ne_zero (pow_ne_zero 2 hP.ne_zero))
              (by ring : P ^ 2 = P ^ 2 * 1) (hcov.1 r hrS) hr2 hP2_r
              (fun c hc => (hn_spec c hc).2)
              (fun c hc heq => heq ▸ (hr_spec c hc).2.2.2.1)
      _ = S₂.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hP2_le : P ^ 2 ≤ (s₁ - 1) * P + S₂.card := by
    calc
      P ^ 2 = C_all.card := (Finset.card_range (P ^ 2)).symm
      _ ≤ ((B₁ ∪ S₂).biUnion (fun r => C_all.filter (fun c => r_of c = r))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ r ∈ B₁ ∪ S₂, (C_all.filter (fun c => r_of c = r)).card :=
          Finset.card_biUnion_le
      _ = ∑ r ∈ B₁, (C_all.filter (fun c => r_of c = r)).card +
            ∑ r ∈ S₂, (C_all.filter (fun c => r_of c = r)).card :=
          Finset.sum_union hdisj_B₁_S₂
      _ ≤ (s₁ - 1) * P + S₂.card := Nat.add_le_add hsum_B₁ hsum_S₂
  have hS₂_sub : S₂ ⊆ S.filter (fun r => r ≠ 2 ∧ P ^ 2 ∣ multOrderTwo r) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_odd, hP2⟩
    rcases Finset.mem_filter.mp hr_odd with ⟨hrS, hr2⟩
    exact Finset.mem_filter.mpr ⟨hrS, hr2, hP2⟩
  have hS₂_le : S₂.card ≤ (S.filter (fun r => r ≠ 2 ∧ P ^ 2 ∣ multOrderTwo r)).card :=
    Finset.card_le_card hS₂_sub
  have hsub_mul : (P - (s₁ - 1)) * P = P ^ 2 - (s₁ - 1) * P := by
    rw [Nat.sub_mul, sq]
  let _ := hs₁_pos
  omega

/-- Third-Order Prime-Slice Lower Bound (`P^3 ∣ multOrderTwo r`):
If `Q = k + 2^e` is prime with `P ∣ multOrderTwo Q` (`P ≥ 3` prime), at most `s₁ - 1` primes
congruent to `1 (mod 2*P)` divide `k^P + 2^(e*P)`, and at most `s₂ - 1` primes congruent to
`1 (mod 2*P^2)` divide `k^(P^2) + 2^(e*P^2)`, then any prime covering set `S` of `k` contains at
least `(P^2 - (s₁ - 1) * P - (s₂ - 1)) * P` primes `r ∈ S` with `P^3 ∣ multOrderTwo r`. -/
theorem card_primes_cube_dvd_multOrderTwo_ge {k e P s₁ s₂ : ℕ} {S : Finset ℕ}
    (hcov : IsPrimeCoveringSet k S)
    (hQ : Nat.Prime (k + 2 ^ e))
    (hP : Nat.Prime P) (hP3 : 3 ≤ P)
    (hPQ : P ∣ multOrderTwo (k + 2 ^ e))
    (hs₁_pos : 1 ≤ s₁) (hs₂_pos : 1 ≤ s₂)
    (hcap₁ : ∀ T : Finset ℕ,
      (∀ r ∈ T, Nat.Prime r) →
      (∀ r ∈ T, r ∣ k ^ P + 2 ^ (e * P)) →
      (∀ r ∈ T, 2 * P ∣ r - 1) →
      T.card < s₁)
    (hcap₂ : ∀ T : Finset ℕ,
      (∀ r ∈ T, Nat.Prime r) →
      (∀ r ∈ T, r ∣ k ^ (P ^ 2) + 2 ^ (e * P ^ 2)) →
      (∀ r ∈ T, 2 * P ^ 2 ∣ r - 1) →
      T.card < s₂) :
    (P ^ 2 - (s₁ - 1) * P - (s₂ - 1)) * P ≤
      (S.filter (fun r => r ≠ 2 ∧ P ^ 3 ∣ multOrderTwo r)).card := by
  classical
  obtain ⟨n_of, r_of, hn_spec, hr_spec, hlift_spec⟩ :=
    exists_crt_covering_map (L := 3) hcov hQ hP hP3 hPQ
  set C_all := Finset.range (P ^ 3)
  set S_odd := S.filter (· ≠ 2)
  set B₁ := (S_odd.filter (fun r => P ∣ multOrderTwo r ∧ ¬ (P ^ 2 ∣ multOrderTwo r))).filter
      (fun r => (C_all.filter (fun c => r_of c = r)).Nonempty)
  set B₂ := (S_odd.filter (fun r => P ^ 2 ∣ multOrderTwo r ∧ ¬ (P ^ 3 ∣ multOrderTwo r))).filter
      (fun r => (C_all.filter (fun c => r_of c = r)).Nonempty)
  set S₃ := S_odd.filter (fun r => P ^ 3 ∣ multOrderTwo r)
  have hB₁_lt : B₁.card < s₁ := by
    refine hcap₁ B₁ ?_ ?_ ?_
    · intro r hr
      exact hcov.1 r (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, c, hc⟩
      rcases Finset.mem_filter.mp hr1 with ⟨_, hP_r, hP2_r⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, rfl⟩
      simpa using (hlift_spec c hc_rng 1 (le_refl 1) (by simpa using hP_r) hP2_r).1
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, c, hc⟩
      rcases Finset.mem_filter.mp hr1 with ⟨_, hP_r, hP2_r⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, rfl⟩
      simpa using (hlift_spec c hc_rng 1 (le_refl 1) (by simpa using hP_r) hP2_r).2
  have hB₂_lt : B₂.card < s₂ := by
    refine hcap₂ B₂ ?_ ?_ ?_
    · intro r hr
      exact hcov.1 r (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).1
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, c, hc⟩
      rcases Finset.mem_filter.mp hr1 with ⟨_, hP2_r, hP3_r⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, rfl⟩
      exact (hlift_spec c hc_rng 2 (by decide) hP2_r hP3_r).1
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr1, c, hc⟩
      rcases Finset.mem_filter.mp hr1 with ⟨_, hP2_r, hP3_r⟩
      rcases Finset.mem_filter.mp hc with ⟨hc_rng, rfl⟩
      exact (hlift_spec c hc_rng 2 (by decide) hP2_r hP3_r).2
  have hcover : C_all ⊆ ((B₁ ∪ B₂) ∪ S₃).biUnion (fun r => C_all.filter (fun c => r_of c = r)) := by
    intro c hc
    obtain ⟨hr_mem, _, _, _, hP_ord⟩ := hr_spec c hc
    refine Finset.mem_biUnion.mpr ⟨r_of c, ?_, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩
    by_cases hP3 : P ^ 3 ∣ multOrderTwo (r_of c)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr_mem, hP3⟩)
    · by_cases hP2 : P ^ 2 ∣ multOrderTwo (r_of c)
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr_mem, hP2, hP3⟩,
          ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hr_mem, hP_ord, hP2⟩,
          ⟨c, Finset.mem_filter.mpr ⟨hc, rfl⟩⟩⟩
  have hdisj_B₁_B₂ : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).2.2
      (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).2.1
  have hdisj_B₁₂_S₃ : Disjoint (B₁ ∪ B₂) S₃ := by
    rw [Finset.disjoint_left]
    intro r hr12 hr3
    have hP3 := (Finset.mem_filter.mp hr3).2
    rcases Finset.mem_union.mp hr12 with hr1 | hr2
    · have hP2_dvd_P3 : P ^ 2 ∣ P ^ 3 := ⟨P, by ring⟩
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr1).1).2.2 (dvd_trans hP2_dvd_P3 hP3)
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hr2).1).2.2 hP3
  have hsum_B₁ : ∑ r ∈ B₁, (C_all.filter (fun c => r_of c = r)).card ≤ (s₁ - 1) * P ^ 2 := by
    calc
      ∑ r ∈ B₁, (C_all.filter (fun c => r_of c = r)).card
          ≤ ∑ _r ∈ B₁, P ^ 2 := by
            refine Finset.sum_le_sum fun r hr => ?_
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp hr).1 with ⟨hr_odd_mem, hP_r, _⟩
            rcases Finset.mem_filter.mp hr_odd_mem with ⟨hrS, hr2⟩
            exact card_fiber_le_of_dvd_multOrderTwo hP.pos (by ring : P ^ 3 = P * P ^ 2)
              (hcov.1 r hrS) hr2 hP_r
              (fun c hc => (hn_spec c hc).2)
              (fun c hc heq => heq ▸ (hr_spec c hc).2.2.2.1)
      _ = B₁.card * P ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (s₁ - 1) * P ^ 2 := Nat.mul_le_mul_right (P ^ 2) (by omega)
  have hsum_B₂ : ∑ r ∈ B₂, (C_all.filter (fun c => r_of c = r)).card ≤ (s₂ - 1) * P := by
    calc
      ∑ r ∈ B₂, (C_all.filter (fun c => r_of c = r)).card
          ≤ ∑ _r ∈ B₂, P := by
            refine Finset.sum_le_sum fun r hr => ?_
            rcases Finset.mem_filter.mp (Finset.mem_filter.mp hr).1 with ⟨hr_odd_mem, hP2_r, _⟩
            rcases Finset.mem_filter.mp hr_odd_mem with ⟨hrS, hr2⟩
            exact card_fiber_le_of_dvd_multOrderTwo (Nat.pos_of_ne_zero (pow_ne_zero 2 hP.ne_zero))
              (by ring : P ^ 3 = P ^ 2 * P) (hcov.1 r hrS) hr2 hP2_r
              (fun c hc => (hn_spec c hc).2)
              (fun c hc heq => heq ▸ (hr_spec c hc).2.2.2.1)
      _ = B₂.card * P := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (s₂ - 1) * P := Nat.mul_le_mul_right P (by omega)
  have hsum_S₃ : ∑ r ∈ S₃, (C_all.filter (fun c => r_of c = r)).card ≤ S₃.card := by
    calc
      ∑ r ∈ S₃, (C_all.filter (fun c => r_of c = r)).card
          ≤ ∑ _r ∈ S₃, 1 := by
            refine Finset.sum_le_sum fun r hr => ?_
            rcases Finset.mem_filter.mp hr with ⟨hr_odd_mem, hP3_r⟩
            rcases Finset.mem_filter.mp hr_odd_mem with ⟨hrS, hr2⟩
            exact card_fiber_le_of_dvd_multOrderTwo (Nat.pos_of_ne_zero (pow_ne_zero 3 hP.ne_zero))
              (by ring : P ^ 3 = P ^ 3 * 1) (hcov.1 r hrS) hr2 hP3_r
              (fun c hc => (hn_spec c hc).2)
              (fun c hc heq => heq ▸ (hr_spec c hc).2.2.2.1)
      _ = S₃.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hP3_le : P ^ 3 ≤ ((s₁ - 1) * P + (s₂ - 1)) * P + S₃.card := by
    calc
      P ^ 3 = C_all.card := (Finset.card_range (P ^ 3)).symm
      _ ≤ (((B₁ ∪ B₂) ∪ S₃).biUnion (fun r => C_all.filter (fun c => r_of c = r))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ r ∈ (B₁ ∪ B₂) ∪ S₃, (C_all.filter (fun c => r_of c = r)).card :=
          Finset.card_biUnion_le
      _ = ∑ r ∈ B₁ ∪ B₂, (C_all.filter (fun c => r_of c = r)).card +
            ∑ r ∈ S₃, (C_all.filter (fun c => r_of c = r)).card :=
          Finset.sum_union hdisj_B₁₂_S₃
      _ = (∑ r ∈ B₁, (C_all.filter (fun c => r_of c = r)).card +
            ∑ r ∈ B₂, (C_all.filter (fun c => r_of c = r)).card) +
            ∑ r ∈ S₃, (C_all.filter (fun c => r_of c = r)).card := by
          rw [Finset.sum_union hdisj_B₁_B₂]
      _ ≤ ((s₁ - 1) * P ^ 2 + (s₂ - 1) * P) + S₃.card :=
          Nat.add_le_add (Nat.add_le_add hsum_B₁ hsum_B₂) hsum_S₃
      _ = ((s₁ - 1) * P + (s₂ - 1)) * P + S₃.card := by ring
  have hS₃_sub : S₃ ⊆ S.filter (fun r => r ≠ 2 ∧ P ^ 3 ∣ multOrderTwo r) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_odd, hP3⟩
    rcases Finset.mem_filter.mp hr_odd with ⟨hrS, hr2⟩
    exact Finset.mem_filter.mpr ⟨hrS, hr2, hP3⟩
  have hS₃_le : S₃.card ≤ (S.filter (fun r => r ≠ 2 ∧ P ^ 3 ∣ multOrderTwo r)).card :=
    Finset.card_le_card hS₃_sub
  have hsub_mul : (P ^ 2 - (s₁ - 1) * P - (s₂ - 1)) * P =
      P ^ 3 - ((s₁ - 1) * P + (s₂ - 1)) * P := by
    rw [Nat.sub_sub, Nat.sub_mul]
    ring_nf
  let _ := hs₁_pos
  let _ := hs₂_pos
  omega

end TruthMines.Results.SierpinskiSelfridgeCoverings
