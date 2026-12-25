module

public import TruthMines.Results.SmallRankReset.Upper
public import Mathlib.Tactic.Ring

/-!
# Exact Reset Thresholds and $\Omega(n^{4/3})$ Lower Bounds for Small-Rank Automata

Combining the potential lower bound (`Potential.lean`) and explicit phase construction
(`Upper.lean`), we establish:

1. `modular_resetThreshold`: For all coprime `2 ≤ r < n`, `modular n r` is a strongly connected
   binary synchronizing automaton whose letter `false` has image rank `r` and whose exact reset
   threshold is `(r - 1) * n + (n % r)`.
2. `padded_resetThreshold`: For all `2 ≤ r < m ≤ n` with `Nat.Coprime m r`, `padded n r m` is a
   binary synchronizing automaton on `Fin n` with letter-`false` image rank `r` and exact reset
   threshold `(r - 1) * m + (m % r)`.
3. `small_rank_strongly_connected_family`: For every `r ≥ 2`, `n = ((r^2 + 5) / 6) * r + 1` gives
   an `n`-state strongly connected binary synchronizing automaton in Volkov's small-rank class A7
   (`|Q · a|^3 + 6 ≤ 6 |Q|`) with exact reset threshold `(r - 1) * n + 1` (asymptotically
   `∛6 · n^{4/3}`) and `3 * n^4 ≤ 4 * rt^3`.
4. `small_rank_all_orders_lower_bound`: For every state count `n ≥ 3`, there exists an `n`-state
   binary synchronizing automaton in Volkov's class A7 (`|Q · a|^3 + 6 ≤ 6 |Q|`) satisfying
   `n^4 ≤ 4 * rt^3`, resolving the unknown lower bound in Entry A7 of Volkov's survey at order
   `Ω(n^{4/3})`.
-/

@[expose] public section

namespace TruthMines.Results.SmallRankReset

open Finset TruthMines.Core.Automata

/-- Exact reset threshold `(r - 1) * n + n % r` for `modular n r` whenever `2 ≤ r < n`
and `Nat.Coprime n r`. -/
theorem modular_resetThreshold_proof {n r : ℕ} (hr : 2 ≤ r) (hrn : r < n)
    (hcop : Nat.Coprime n r) :
    let A := modular n r (by omega) hrn
    A.IsStronglyConnected ∧
    A.IsSynchronizing ∧
    (A.image Finset.univ [false]).card = r ∧
    A.resetThreshold = (r - 1) * n + n % r := by
  intro A
  have hr0 : 0 < r := by omega
  let : Nonempty (Fin n) := ⟨⟨0, Nat.lt_trans hr0 hrn⟩⟩
  rcases modular_exists_resetWord hr hrn hcop with ⟨w, hw_len, hw_reset⟩
  have hsync : A.IsSynchronizing := ⟨false :: w, hw_reset⟩
  refine ⟨modular_stronglyConnected hr0 hrn, hsync, modular_rank_false hr0 hrn, ?_⟩
  have hle : A.resetThreshold ≤ (r - 1) * n + n % r := by
    have h1 := A.resetThreshold_le_of_isResetWord hw_reset
    rwa [hw_len] at h1
  rcases A.exists_resetWord_of_isSynchronizing hsync with ⟨w_min, hw_min_len, hw_min_reset⟩
  have hge : (r - 1) * n + n % r ≤ A.resetThreshold := by
    have h2 := modular_resetWord_length_ge hr hrn (mod_pos_of_coprime hr hcop) hw_min_reset
    rwa [hw_min_len] at h2
  exact Nat.le_antisymm hle hge

/-- Exact reset threshold `(r - 1) * m + m % r` for `padded n r m` whenever `2 ≤ r < m ≤ n`
and `Nat.Coprime m r`. -/
theorem padded_resetThreshold_proof {n r m : ℕ} (hr : 2 ≤ r) (hrm : r < m) (hmn : m ≤ n)
    (hcop : Nat.Coprime m r) :
    let A := padded n r m (by omega) hrm hmn
    A.IsSynchronizing ∧
    (A.image Finset.univ [false]).card = r ∧
    A.resetThreshold = (r - 1) * m + m % r := by
  intro A
  have hr0 : 0 < r := by omega
  let : Nonempty (Fin n) := ⟨⟨0, lt_of_lt_of_le (Nat.lt_trans hr0 hrm) hmn⟩⟩
  rcases modular_exists_resetWord hr hrm hcop with ⟨w, hw_len, hw_reset⟩
  have hp_reset : A.IsResetWord (false :: w) :=
    padded_resetWord_of_modular_cons_false hr0 hrm hmn hw_reset
  have hsync : A.IsSynchronizing := ⟨false :: w, hp_reset⟩
  refine ⟨hsync, padded_rank_false hr0 hrm hmn, ?_⟩
  have hle : A.resetThreshold ≤ (r - 1) * m + m % r := by
    have h1 := A.resetThreshold_le_of_isResetWord hp_reset
    rwa [hw_len] at h1
  rcases A.exists_resetWord_of_isSynchronizing hsync with ⟨w_min, hw_min_len, hw_min_reset⟩
  have hm_reset : (modular m r hr0 hrm).IsResetWord w_min :=
    modular_resetWord_of_padded hr0 hrm hmn hw_min_reset
  have hge : (r - 1) * m + m % r ≤ A.resetThreshold := by
    have h2 := modular_resetWord_length_ge hr hrm (mod_pos_of_coprime hr hcop) hm_reset
    rwa [hw_min_len] at h2
  exact Nat.le_antisymm hle hge

lemma coprime_mul_add_one (q r : ℕ) : Nat.Coprime (q * r + 1) r := by
  unfold Nat.Coprime
  have hg1 : (q * r + 1).gcd r ∣ q * r + 1 := Nat.gcd_dvd_left _ _
  have hgr : (q * r + 1).gcd r ∣ r := Nat.gcd_dvd_right _ _
  have hgqr : (q * r + 1).gcd r ∣ q * r := dvd_mul_of_dvd_right hgr q
  have hgone : (q * r + 1).gcd r ∣ 1 := (Nat.dvd_add_right hgqr).mp hg1
  exact Nat.eq_one_of_dvd_one hgone

lemma mul_add_one_mod (q : ℕ) {r : ℕ} (hr : 2 ≤ r) : (q * r + 1) % r = 1 := by
  rw [show q * r + 1 = 1 + r * q by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : 1 < r)]

/-- Infinite strongly connected binary family in Volkov's small-rank class A7
(`|Q · a|^3 + 6 ≤ 6 |Q|`) achieving exact reset threshold `(r - 1) * n + 1` (asymptotically
`∛6 · n^{4/3}`) and `3 * n^4 ≤ 4 * rt^3` for all `r ≥ 2`. -/
theorem small_rank_strongly_connected_family_proof (r : ℕ) (hr : 2 ≤ r) :
    let n := ((r ^ 2 + 5) / 6) * r + 1
    ∃ A : Automaton (Fin n) Bool,
      A.IsStronglyConnected ∧
      A.IsSynchronizing ∧
      (A.image Finset.univ [false]).card = r ∧
      (A.image Finset.univ [false]).card ^ 3 + 6 ≤ 6 * Fintype.card (Fin n) ∧
      6 * Fintype.card (Fin n) ≤ r ^ 3 + 5 * r + 6 ∧
      A.resetThreshold = (r - 1) * n + 1 ∧
      3 * n ^ 4 ≤ 4 * A.resetThreshold ^ 3 := by
  intro n
  let q := (r ^ 2 + 5) / 6
  have hr2_ge : 4 ≤ r ^ 2 := by
    have := Nat.mul_le_mul hr hr
    simpa [sq] using this
  have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have hrn : r < n := by
    have hmul : 1 * r ≤ q * r := Nat.mul_le_mul_right r hq_pos
    change r < q * r + 1
    omega
  have hdiv6 := Nat.div_add_mod (r ^ 2 + 5) 6
  have hmod6 : (r ^ 2 + 5) % 6 < 6 := Nat.mod_lt _ (by omega)
  have hq_low : r ^ 2 ≤ 6 * q := by
    dsimp [q] at *
    omega
  have hq_high : 6 * q ≤ r ^ 2 + 5 := by
    dsimp [q] at *
    omega
  have hn_low : r ^ 3 + 6 ≤ 6 * n := by
    have hm := Nat.mul_le_mul_right r hq_low
    have hl : r ^ 2 * r + 6 = r ^ 3 + 6 := by ring
    have hr_eq : 6 * q * r + 6 = 6 * (q * r + 1) := by ring
    change r ^ 3 + 6 ≤ 6 * (q * r + 1)
    omega
  have hn_high : 6 * n ≤ r ^ 3 + 5 * r + 6 := by
    have hm := Nat.mul_le_mul_right r hq_high
    have hr_eq1 : (r ^ 2 + 5) * r + 6 = r ^ 3 + 5 * r + 6 := by ring
    have hr_eq2 : 6 * q * r + 6 = 6 * (q * r + 1) := by ring
    change 6 * (q * r + 1) ≤ r ^ 3 + 5 * r + 6
    omega
  have hcop : Nat.Coprime n r := coprime_mul_add_one q r
  have hmod : n % r = 1 := mul_add_one_mod q hr
  let A := modular n r (by omega) hrn
  rcases modular_resetThreshold_proof hr hrn hcop with ⟨hsc, hsync, hrank, hrt⟩
  rw [hmod] at hrt
  refine ⟨A, hsc, hsync, hrank, ?_, ?_, hrt, ?_⟩
  · dsimp [A]
    rw [hrank, Fintype.card_fin]
    exact hn_low
  · rw [Fintype.card_fin]
    exact hn_high
  · change 3 * n ^ 4 ≤ 4 * (modular n r _ hrn).resetThreshold ^ 3
    rw [hrt]
    by_cases hr2 : r = 2
    · subst hr2
      have hn3 : n = 3 := rfl
      rw [hn3]
      omega
    · have hr3 : 3 ≤ r := by omega
      have hlin : r + 1 ≤ 2 * (r - 1) := by omega
      have hrt_ge : (r + 1) * n ≤ 2 * ((r - 1) * n + 1) := by
        have hm := Nat.mul_le_mul_right n hlin
        rw [Nat.mul_assoc] at hm
        omega
      have hcube : ((r + 1) * n) ^ 3 ≤ (2 * ((r - 1) * n + 1)) ^ 3 :=
        Nat.pow_le_pow_left hrt_ge 3
      have h6n_le : 6 * n ≤ (r + 1) ^ 3 := by
        have hr_sq : 3 * r ≤ r ^ 2 := by
          have := Nat.mul_le_mul_right r hr3
          simpa [sq] using this
        have hexp : (r + 1) ^ 3 = r ^ 3 + 3 * r ^ 2 + 3 * r + 1 := by ring
        omega
      have h6n4 : 6 * n ^ 4 ≤ 8 * ((r - 1) * n + 1) ^ 3 := by
        calc
          6 * n ^ 4 = (6 * n) * n ^ 3 := by ring
          _ ≤ (r + 1) ^ 3 * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) h6n_le
          _ = ((r + 1) * n) ^ 3 := by ring
          _ ≤ (2 * ((r - 1) * n + 1)) ^ 3 := hcube
          _ = 8 * ((r - 1) * n + 1) ^ 3 := by ring
      omega

lemma exists_cube_bracket :
    ∀ n : ℕ, 3 ≤ n → ∃ r : ℕ, 2 ≤ r ∧ r ^ 3 + 6 ≤ 6 * n ∧ 6 * n < (r + 1) ^ 3 + 6
  | 0, hn => by omega
  | 1, hn => by omega
  | 2, hn => by omega
  | 3, _ => ⟨2, le_rfl, by omega, by omega⟩
  | k + 4, _ => by
    rcases exists_cube_bracket (k + 3) (by omega) with ⟨r, hr2, hlow, hhigh⟩
    by_cases hnext : 6 * (k + 4) < (r + 1) ^ 3 + 6
    · exact ⟨r, hr2, by omega, hnext⟩
    · refine ⟨r + 1, by omega, by omega, ?_⟩
      have hexp : (r + 1 + 1) ^ 3 = (r + 1) ^ 3 + 3 * (r + 1) ^ 2 + 3 * (r + 1) + 1 := by ring
      omega

/-- For every state count `n ≥ 3`, there exists a complete binary synchronizing automaton on
`Fin n` with a letter satisfying Volkov's small-rank condition `|Q · a|^3 + 6 ≤ 6 |Q|` (Entry A7)
whose reset threshold satisfies `n^4 ≤ 4 * rt^3` (hence `rt = Ω(n^{4/3})`). -/
theorem small_rank_all_orders_lower_bound_proof (n : ℕ) (hn : 3 ≤ n) :
    ∃ A : Automaton (Fin n) Bool,
      A.IsSynchronizing ∧
      (∃ a : Bool, (A.image Finset.univ [a]).card ^ 3 + 6 ≤ 6 * Fintype.card (Fin n)) ∧
      n ^ 4 ≤ 4 * A.resetThreshold ^ 3 := by
  rcases exists_cube_bracket n hn with ⟨r, hr2, hr_low, hr_high⟩
  let q := (n - 1) / r
  let m := q * r + 1
  have hr0 : 0 < r := by omega
  have hmn : m ≤ n := by
    have hle := Nat.mul_div_le (n - 1) r
    rw [Nat.mul_comm] at hle
    change (n - 1) / r * r + 1 ≤ n
    omega
  have hr_le_n1 : r ≤ n - 1 := by
    by_cases hr_eq2 : r = 2
    · omega
    · have hr3 : 3 ≤ r := by omega
      have hr_sq : 9 ≤ r * r := Nat.mul_le_mul hr3 hr3
      have hr_cu : 9 * r ≤ r ^ 3 := by
        have hm := Nat.mul_le_mul_right r hr_sq
        have hpow : r * r * r = r ^ 3 := by ring
        omega
      omega
  have hq_pos : 1 ≤ q := Nat.div_pos hr_le_n1 hr0
  have hrm : r < m := by
    have hm := Nat.mul_le_mul_right r hq_pos
    change r < q * r + 1
    omega
  have hcop : Nat.Coprime m r := coprime_mul_add_one q r
  have hmod : m % r = 1 := mul_add_one_mod q hr2
  let A := padded n r m hr0 hrm hmn
  rcases padded_resetThreshold_proof hr2 hrm hmn hcop with ⟨hsync, hrank, hrt⟩
  rw [hmod] at hrt
  refine ⟨A, hsync, ⟨false, by dsimp [A]; rw [hrank, Fintype.card_fin]; exact hr_low⟩, ?_⟩
  change n ^ 4 ≤ 4 * (padded n r m hr0 hrm hmn).resetThreshold ^ 3
  rw [hrt]
  by_cases hr_eq2 : r = 2
  · subst hr_eq2
    have hn_le5 : n ≤ 5 := by omega
    by_cases hn3 : n = 3
    · subst hn3
      have hm3 : m = 3 := rfl
      rw [hm3]
      omega
    · by_cases hn4 : n = 4
      · subst hn4
        have hm3 : m = 3 := rfl
        rw [hm3]
        omega
      · have hn5 : n = 5 := by omega
        subst hn5
        have hm5 : m = 5 := rfl
        rw [hm5]
        omega
  · by_cases hr_eq3 : r = 3
    · subst hr_eq3
      have hn_bounds : 6 ≤ n ∧ n ≤ 11 := by omega
      by_cases hn6 : n = 6
      · subst hn6
        have hm4 : m = 4 := rfl
        rw [hm4]
        omega
      · by_cases hn9 : n ≤ 9
        · have hq2 : 2 ≤ q := by
            dsimp [q]
            omega
          have hm7 : 7 ≤ m := by
            change 7 ≤ q * 3 + 1
            omega
          have hrt15 : 15 ≤ (3 - 1) * m + 1 := by omega
          have hpow1 : n ^ 4 ≤ 9 ^ 4 := Nat.pow_le_pow_left hn9 4
          have hpow2 : 15 ^ 3 ≤ ((3 - 1) * m + 1) ^ 3 := Nat.pow_le_pow_left hrt15 3
          omega
        · have hq3 : 3 ≤ q := by
            dsimp [q]
            omega
          have hm10 : 10 ≤ m := by
            change 10 ≤ q * 3 + 1
            omega
          have hrt21 : 21 ≤ (3 - 1) * m + 1 := by omega
          have hpow1 : n ^ 4 ≤ 11 ^ 4 := Nat.pow_le_pow_left (by omega : n ≤ 11) 4
          have hpow2 : 21 ^ 3 ≤ ((3 - 1) * m + 1) ^ 3 := Nat.pow_le_pow_left hrt21 3
          omega
    · have hr4 : 4 ≤ r := by omega
      have h4_cu : 4 ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hr4 3
      have hn12 : 12 ≤ n := by omega
      have h5n_le : 5 * n ≤ (r + 1) ^ 3 := by omega
      have hlin_r : 3 * (r + 1) ≤ 5 * (r - 1) := by omega
      have h4r_le : 4 * r ≤ n + 4 := by
        by_cases hr_4 : r = 4
        · subst hr_4; omega
        · by_cases hr_5 : r = 5
          · subst hr_5
            have h5_cu : 5 ^ 3 + 6 ≤ 6 * n := hr_low
            omega
          · have hr6 : 6 ≤ r := by omega
            have hr_sq : 36 ≤ r * r := Nat.mul_le_mul hr6 hr6
            have hr_cu : 36 * r ≤ r ^ 3 := by
              have hm := Nat.mul_le_mul_right r hr_sq
              have hpow : r * r * r = r ^ 3 := by ring
              omega
            omega
      have hm_low : n + 1 ≤ m + r := by
        have hdiv := Nat.div_add_mod (n - 1) r
        have hrem : (n - 1) % r < r := Nat.mod_lt _ hr0
        have hcomm : r * ((n - 1) / r) = q * r := Nat.mul_comm r _
        change n + 1 ≤ (q * r + 1) + r
        omega
      have h3n_le_4m : 3 * n ≤ 4 * m := by omega
      have h20rt : 9 * (r + 1) * n ≤ 20 * ((r - 1) * m + 1) := by
        have hm := Nat.mul_le_mul hlin_r h3n_le_4m
        have hl : 3 * (r + 1) * (3 * n) = 9 * (r + 1) * n := by ring
        have hr_eq : 5 * (r - 1) * (4 * m) = 20 * ((r - 1) * m) := by ring
        omega
      have hcube : (9 * (r + 1) * n) ^ 3 ≤ (20 * ((r - 1) * m + 1)) ^ 3 :=
        Nat.pow_le_pow_left h20rt 3
      have hbig : 3645 * n ^ 4 ≤ 8000 * ((r - 1) * m + 1) ^ 3 := by
        calc
          3645 * n ^ 4 = 729 * (5 * n) * n ^ 3 := by ring
          _ ≤ 729 * (r + 1) ^ 3 * n ^ 3 := by
            exact Nat.mul_le_mul_right (n ^ 3) (Nat.mul_le_mul_left 729 h5n_le)
          _ = (9 * (r + 1) * n) ^ 3 := by ring
          _ ≤ (20 * ((r - 1) * m + 1)) ^ 3 := hcube
          _ = 8000 * ((r - 1) * m + 1) ^ 3 := by ring
      omega

end TruthMines.Results.SmallRankReset
