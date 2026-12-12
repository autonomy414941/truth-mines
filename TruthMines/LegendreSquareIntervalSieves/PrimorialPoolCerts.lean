import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Interval.Finset.Nat
import TruthMines.LegendreSquareIntervalSieves.Defs

/-!
# Master `{3, 5, 7}`-Wheel Reserve-Prime Criterion and Pocklington Pool Bridge (`5807 ≤ n ≤ 262144`)

1. **Master `{3, 5, 7}`-Wheel Reserve-Prime Theorem
   (`primorialCoversLength_of_sevenSmooth_le_reserve`)**:
   For every `n ≥ 14`, if `16 * (sevenSmoothSet n).card ≤ 19 * (reservePrimeSet n).card`,
   averaging `(M mod 3, M mod 5, M mod 7)` over `Finset.range 105` while setting `M ≡ 1 (mod 2)` and
   `M ≡ 0 (mod p)` for `11 ≤ p ≤ n / 2` leaves at most `(reservePrimeSet n).card` uncovered even
   positions in `[1, 2n]`, which are covered one-to-one by distinct primes in `(n / 2, n]`, proving
   `PrimorialCoversLength n`.
2. **`2^e * q` Pocklington Primality & Fixed-Pool Verification (`5807 ≤ n ≤ 262144`)**:
   Certifies `18` overlapping prime pools `Q_i ⊆ (b_i / 2, a_i]` via `2^e * q > √p` Pocklington
   witnesses, proving `PrimorialCoversLength n` across `5807 ≤ n ≤ 262144`.
-/

set_option autoImplicit false

namespace TruthMines.LegendreSquareIntervalSieves

open scoped BigOperators

/-- Computable Boolean check that every prime divisor of `k` is `≤ 7`. -/
def isSevenSmoothBool (k : ℕ) : Bool :=
  ((List.range (k + 1)).all (fun p =>
    Nat.ble p 1 || !decide p.Prime || !decide (k % p = 0) || Nat.ble p 7))

/-- `7`-smooth positive integers in `[1, n]`. -/
def sevenSmoothSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun k => isSevenSmoothBool k)

/-- Reserve primes strictly between `n / 2` and `n`. -/
def reservePrimeSet (n : ℕ) : Finset ℕ :=
  (Finset.Icc (n / 2 + 1) n).filter Nat.Prime

theorem mem_sevenSmoothSet_iff {n k : ℕ} :
    k ∈ sevenSmoothSet n ↔ 1 ≤ k ∧ k ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ k → p ≤ 7 := by
  simp only [sevenSmoothSet, isSevenSmoothBool, Finset.mem_filter, Finset.mem_Icc,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.ble_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨hk1, hkn⟩, hall⟩
    refine ⟨hk1, hkn, fun p hp hpk => ?_⟩
    have hple : p < k + 1 := Nat.lt_succ_of_le (Nat.le_of_dvd hk1 hpk)
    have hp2 := hp.two_le
    have hmod : k % p = 0 := Nat.mod_eq_zero_of_dvd hpk
    rcases hall p hple with ((h1 | hnp) | hne) | hle7
    · omega
    · exact False.elim (hnp hp)
    · exact False.elim (hne hmod)
    · exact hle7
  · rintro ⟨hk1, hkn, h⟩
    refine ⟨⟨hk1, hkn⟩, fun p _ => ?_⟩
    by_cases hp1 : p ≤ 1
    · exact Or.inl (Or.inl (Or.inl hp1))
    · by_cases hpp : p.Prime
      · by_cases hmod : k % p = 0
        · exact Or.inr (h p hpp (Nat.dvd_of_mod_eq_zero hmod))
        · exact Or.inl (Or.inr hmod)
      · exact Or.inl (Or.inl (Or.inr hpp))

theorem sevenSmoothSet_mono {m n : ℕ} (h : m ≤ n) : sevenSmoothSet m ⊆ sevenSmoothSet n := by
  intro k hk
  rw [mem_sevenSmoothSet_iff] at hk ⊢
  exact ⟨hk.1, le_trans hk.2.1 h, hk.2.2⟩

/-- Every `7`-smooth positive integer factors as `2^a * 3^b * 5^c * 7^d`. -/
theorem exists_pow_rep_of_sevenSmooth (k : ℕ) :
    1 ≤ k → (∀ p : ℕ, p.Prime → p ∣ k → p ≤ 7) →
      ∃ a b c d : ℕ, k = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk1 hsmooth
      by_cases hk_eq1 : k = 1
      · subst hk_eq1
        exact ⟨0, 0, 0, 0, by norm_num⟩
      · have hk2 : 2 ≤ k := by omega
        have hp_prime : k.minFac.Prime := Nat.minFac_prime (by omega)
        have hp_dvd : k.minFac ∣ k := Nat.minFac_dvd k
        have hp_le7 : k.minFac ≤ 7 := hsmooth k.minFac hp_prime hp_dvd
        have hp_ge2 : 2 ≤ k.minFac := hp_prime.two_le
        rcases hp_dvd with ⟨m, hm_eq⟩
        have hm_pos : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hpos
          · simp at hm_eq; omega
          · exact hpos
        have hm_lt : m < k := by nlinarith
        have hm_smooth : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ 7 := fun q hq hqm =>
          hsmooth q hq (hm_eq ▸ dvd_mul_of_dvd_right hqm k.minFac)
        rcases ih m hm_lt hm_pos hm_smooth with ⟨a, b, c, d, hm_rep⟩
        have hp_cases : k.minFac = 2 ∨ k.minFac = 3 ∨ k.minFac = 5 ∨ k.minFac = 7 := by
          have h6 : k.minFac = 2 ∨ k.minFac = 3 ∨ k.minFac = 4 ∨
              k.minFac = 5 ∨ k.minFac = 6 ∨ k.minFac = 7 := by omega
          rcases h6 with h2 | h3 | h4 | h5 | h6' | h7
          · exact Or.inl h2
          · exact Or.inr (Or.inl h3)
          · exfalso; rw [h4] at hp_prime; exact absurd hp_prime (by decide)
          · exact Or.inr (Or.inr (Or.inl h5))
          · exfalso; rw [h6'] at hp_prime; exact absurd hp_prime (by decide)
          · exact Or.inr (Or.inr (Or.inr h7))
        rcases hp_cases with hp2 | hp3 | hp5 | hp7
        · refine ⟨a + 1, b, c, d, ?_⟩; rw [hm_eq, hp2, hm_rep, Nat.pow_succ]; ring
        · refine ⟨a, b + 1, c, d, ?_⟩; rw [hm_eq, hp3, hm_rep, Nat.pow_succ]; ring
        · refine ⟨a, b, c + 1, d, ?_⟩; rw [hm_eq, hp5, hm_rep, Nat.pow_succ]; ring
        · refine ⟨a, b, c, d + 1, ?_⟩; rw [hm_eq, hp7, hm_rep, Nat.pow_succ]; ring

private lemma disjoint_sevenSmooth_reserve {n : ℕ} (hn : 14 ≤ n) :
    Disjoint (sevenSmoothSet n) (reservePrimeSet n) := by
  rw [Finset.disjoint_left]
  intro k hk7 hkr
  rw [mem_sevenSmoothSet_iff] at hk7
  simp only [reservePrimeSet, Finset.mem_filter, Finset.mem_Icc] at hkr
  have hle7 : k ≤ 7 := hk7.2.2 k hkr.2 (dvd_refl k)
  omega

private lemma mem_sevenSmooth_or_reserve_of_no_mid_prime {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hno : ∀ p : ℕ, p.Prime → 11 ≤ p → p ≤ n / 2 → ¬ p ∣ k) :
    k ∈ sevenSmoothSet n ∪ reservePrimeSet n := by
  by_cases h7 : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ 7
  · exact Finset.mem_union_left _ (mem_sevenSmoothSet_iff.mpr ⟨hk1, hkn, h7⟩)
  · push Not at h7
    rcases h7 with ⟨q, hq_prime, hq_dvd, hq_gt7⟩
    have hq_ge11 : 11 ≤ q := by
      by_contra hlt11
      have h8910 : q = 8 ∨ q = 9 ∨ q = 10 := by omega
      rcases h8910 with rfl | rfl | rfl
      · exact absurd hq_prime (by decide)
      · exact absurd hq_prime (by decide)
      · exact absurd hq_prime (by decide)
    have hq_gt_half : n / 2 + 1 ≤ q := by
      by_contra hle_half
      exact hno q hq_prime hq_ge11 (by omega) hq_dvd
    rcases hq_dvd with ⟨d, rfl⟩
    have hd1 : d = 1 := by
      by_contra hd_ne
      have hd_pos : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with rfl | hp
        · simp at hk1
        · exact hp
      have hd_ge2 : 2 ≤ d := by omega
      have hbig : (n / 2 + 1) * 2 ≤ q * d := Nat.mul_le_mul hq_gt_half hd_ge2
      omega
    rw [hd1, mul_one] at hkn ⊢
    exact Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_gt_half, hkn⟩, hq_prime⟩)

private def wheel105Uncovered (w k : ℕ) : Bool :=
  !(Nat.beq ((w + 2 * k) % 3) 0) &&
  !(Nat.beq ((w + 2 * k) % 5) 0) &&
  !(Nat.beq ((w + 2 * k) % 7) 0)

private lemma wheel105Uncovered_mod (w k : ℕ) :
    wheel105Uncovered w k = wheel105Uncovered w (k % 105) := by
  unfold wheel105Uncovered
  have h3 : (w + 2 * k) % 3 = (w + 2 * (k % 105)) % 3 := by omega
  have h5 : (w + 2 * k) % 5 = (w + 2 * (k % 105)) % 5 := by omega
  have h7 : (w + 2 * k) % 7 = (w + 2 * (k % 105)) % 7 := by omega
  rw [h3, h5, h7]

private lemma list_wheel105Uncovered_mod105 :
    ((List.range 105).all (fun r =>
      Nat.beq (((List.range 105).filter (fun w => wheel105Uncovered w r)).length) 48)) = true := by
  decide +kernel

private lemma card_wheel105Uncovered (k : ℕ) :
    ((Finset.range 105).filter (fun w => wheel105Uncovered w k)).card = 48 := by
  have heq : ((Finset.range 105).filter (fun w => wheel105Uncovered w k)) =
      ((List.range 105).filter (fun w => wheel105Uncovered w (k % 105))).toFinset := by
    ext w
    simp [wheel105Uncovered_mod]
  rw [heq, List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  have hall := List.all_eq_true.mp list_wheel105Uncovered_mod105
  have hr := hall (k % 105) (List.mem_range.mpr (Nat.mod_lt k (by decide)))
  exact Nat.beq_eq.mp hr

private lemma exists_wheel105_choice (B : Finset ℕ) :
    ∃ w ∈ Finset.range 105, 35 * (B.filter (fun k => wheel105Uncovered w k)).card ≤ 16 * B.card := by
  have hsum : ∑ w ∈ Finset.range 105, (B.filter (fun k => wheel105Uncovered w k)).card =
      48 * B.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ B,
        (∑ w ∈ Finset.range 105, if wheel105Uncovered w x = true then 1 else 0) = 48 := by
      intro x _
      rw [← Finset.card_filter]
      exact card_wheel105Uncovered x
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  by_contra hnone
  push Not at hnone
  have hpoint : ∀ w ∈ Finset.range 105,
      16 * B.card + 1 ≤ 35 * (B.filter (fun k => wheel105Uncovered w k)).card := hnone
  have hsum_lb := Finset.sum_le_sum hpoint
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, hsum] at hsum_lb
  omega

private lemma coprime_list_prod_fst' {p : ℕ} (hp : p.Prime) :
    ∀ rest : List (ℕ × ℕ),
      (∀ pr ∈ rest, pr.1.Prime ∧ p < pr.1) →
      Nat.Coprime p (rest.map Prod.fst).prod
  | [], _ => by simp
  | pr :: tl, hall => by
      simp only [List.map_cons, List.prod_cons]
      rcases hall pr List.mem_cons_self with ⟨hq, hlt⟩
      have h1 : Nat.Coprime p pr.1 := (Nat.coprime_primes hp hq).mpr (ne_of_lt hlt)
      have h2 : Nat.Coprime p (tl.map Prod.fst).prod :=
        coprime_list_prod_fst' hp tl (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      exact h1.mul_right h2

private lemma exists_crt_of_sorted :
    ∀ prs : List (ℕ × ℕ),
      (∀ pr ∈ prs, pr.1.Prime) →
      prs.Pairwise (fun x y => x.1 < y.1) →
      ∃ M : ℕ, ∀ pr ∈ prs, M % pr.1 = pr.2 % pr.1
  | [], _, _ => ⟨0, by intro _ h; simp at h⟩
  | (p, r) :: rest, hprime, hpw => by
      rw [List.pairwise_cons] at hpw
      rcases hpw with ⟨hhead_lt, hrest_pw⟩
      have hrest_prime : ∀ pr ∈ rest, pr.1.Prime := fun pr h =>
        hprime pr (List.mem_cons_of_mem _ h)
      rcases exists_crt_of_sorted rest hrest_prime hrest_pw with ⟨M₀, hM₀⟩
      let P : ℕ := (rest.map Prod.fst).prod
      have hp_prime : p.Prime := hprime (p, r) List.mem_cons_self
      have hcop : Nat.Coprime p P :=
        coprime_list_prod_fst' hp_prime rest (fun pr h => ⟨hrest_prime pr h, hhead_lt pr h⟩)
      let sol := Nat.chineseRemainder hcop r M₀
      refine ⟨sol.val, ?_⟩
      intro pr hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact sol.property.1
      · have hdvdP : pr.1 ∣ P := List.dvd_prod (List.mem_map_of_mem htl)
        have hmod_pr : sol.val ≡ M₀ [MOD pr.1] := sol.property.2.of_dvd hdvdP
        exact Eq.trans hmod_pr (hM₀ pr htl)

private def zipAssignReserve : List ℕ → List ℕ → List (ℕ × ℕ)
  | q :: qs, k :: ks => (q, (q - (2 * k) % q) % q) :: zipAssignReserve qs ks
  | _, _ => []

private lemma zipAssignReserve_fst_sub {qs ks : List ℕ} {pr : ℕ × ℕ}
    (h : pr ∈ zipAssignReserve qs ks) : pr.1 ∈ qs := by
  induction qs generalizing ks with
  | nil => simp [zipAssignReserve] at h
  | cons q tl ih =>
      cases ks with
      | nil => simp [zipAssignReserve] at h
      | cons k ktl =>
          simp only [zipAssignReserve, List.mem_cons] at h
          rcases h with rfl | hrest
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hrest)

private lemma zipAssignReserve_pairwise {qs ks : List ℕ} (hpw : qs.Pairwise (· < ·)) :
    (zipAssignReserve qs ks).Pairwise (fun x y => x.1 < y.1) := by
  induction qs generalizing ks with
  | nil => simp [zipAssignReserve]
  | cons q tl ih =>
      cases ks with
      | nil => simp [zipAssignReserve]
      | cons k ktl =>
          rw [List.pairwise_cons] at hpw
          simp only [zipAssignReserve, List.pairwise_cons]
          refine ⟨?_, ih hpw.2⟩
          intro pr hpr
          exact hpw.1 pr.1 (zipAssignReserve_fst_sub hpr)

private lemma zipAssignReserve_covers {qs ks : List ℕ} (hlen : ks.length ≤ qs.length)
    {k : ℕ} (hk : k ∈ ks) :
    ∃ q : ℕ, (q, (q - (2 * k) % q) % q) ∈ zipAssignReserve qs ks := by
  induction ks generalizing qs with
  | nil => simp at hk
  | cons k0 ktl ih =>
      cases qs with
      | nil => simp at hlen
      | cons q0 qtl =>
          simp only [List.length_cons, Nat.succ_le_succ_iff] at hlen
          rcases List.mem_cons.mp hk with rfl | hrest
          · exact ⟨q0, List.mem_cons_self⟩
          · rcases ih hlen hrest with ⟨q, hq⟩
            exact ⟨q, List.mem_cons_of_mem _ hq⟩

/-- **Master `{3, 5, 7}`-Wheel Reserve-Prime Theorem**:
For every `n ≥ 14`, if `16 * (sevenSmoothSet n).card ≤ 19 * (reservePrimeSet n).card`, then
`PrimorialCoversLength n`. -/
theorem primorialCoversLength_of_sevenSmooth_le_reserve {n : ℕ} (hn : 14 ≤ n)
    (hineq : 16 * (sevenSmoothSet n).card ≤ 19 * (reservePrimeSet n).card) :
    PrimorialCoversLength n := by
  let B := sevenSmoothSet n ∪ reservePrimeSet n
  have hB_card : B.card = (sevenSmoothSet n).card + (reservePrimeSet n).card :=
    Finset.card_union_of_disjoint (disjoint_sevenSmooth_reserve hn)
  rcases exists_wheel105_choice B with ⟨w, _, hw⟩
  let U := B.filter (fun k => wheel105Uncovered w k)
  have hU_le_R : U.card ≤ (reservePrimeSet n).card := by
    change 35 * U.card ≤ 16 * B.card at hw
    omega
  let midList : List ℕ :=
    (List.range (n / 2 + 1)).filter (fun p => decide (11 ≤ p ∧ p.Prime))
  let resList : List ℕ :=
    (List.range (n + 1)).filter (fun q => decide (n / 2 + 1 ≤ q ∧ q.Prime))
  let survList : List ℕ :=
    (List.range (n + 1)).filter (fun k => decide (k ∈ U))
  have hres_eq_finset : resList.toFinset = reservePrimeSet n := by
    ext q
    simp only [resList, reservePrimeSet, List.mem_toFinset, List.mem_filter, List.mem_range,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hlt, hlo, hqp⟩
      exact ⟨⟨hlo, by omega⟩, hqp⟩
    · rintro ⟨⟨hlo, hhi⟩, hqp⟩
      exact ⟨by omega, hlo, hqp⟩
  have hsurv_eq_finset : survList.toFinset = U := by
    ext k
    simp only [survList, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hk
      have hkB : k ∈ B := (Finset.mem_filter.mp hk).1
      rcases Finset.mem_union.mp hkB with h7 | hr
      · have := (mem_sevenSmoothSet_iff.mp h7).2.1
        exact ⟨by omega, hk⟩
      · have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
        exact ⟨by omega, hk⟩
  have hres_nodup : resList.Nodup := (List.nodup_range).filter _
  have hsurv_nodup : survList.Nodup := (List.nodup_range).filter _
  have hlen_le : survList.length ≤ resList.length := by
    rw [← List.toFinset_card_of_nodup hsurv_nodup, ← List.toFinset_card_of_nodup hres_nodup,
      hsurv_eq_finset, hres_eq_finset]
    exact hU_le_R
  let wheelPrs : List (ℕ × ℕ) := [(2, 1), (3, w), (5, w), (7, w)]
  let midPrs : List (ℕ × ℕ) := midList.map (fun p => (p, 0))
  let resPrs : List (ℕ × ℕ) := zipAssignReserve resList survList
  let allPrs : List (ℕ × ℕ) := wheelPrs ++ (midPrs ++ resPrs)
  have hmid_mem : ∀ pr ∈ midPrs, 11 ≤ pr.1 ∧ pr.1 ≤ n / 2 ∧ pr.1.Prime := by
    intro pr hpr
    rcases List.mem_map.mp hpr with ⟨p, hp, rfl⟩
    simp only [midList, List.mem_filter, List.mem_range, decide_eq_true_eq] at hp
    exact ⟨hp.2.1, by omega, hp.2.2⟩
  have hres_mem : ∀ pr ∈ resPrs, n / 2 + 1 ≤ pr.1 ∧ pr.1 ≤ n ∧ pr.1.Prime := by
    intro pr hpr
    have hq := zipAssignReserve_fst_sub hpr
    simp only [resList, List.mem_filter, List.mem_range, decide_eq_true_eq] at hq
    exact ⟨hq.2.1, by omega, hq.2.2⟩
  have hmid_pw : midPrs.Pairwise (fun x y => x.1 < y.1) := by
    have h1 : midList.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    rw [List.pairwise_map]
    exact h1
  have hres_pw : resPrs.Pairwise (fun x y => x.1 < y.1) :=
    zipAssignReserve_pairwise ((List.pairwise_lt_range).filter _)
  have hmid_res_pw : (midPrs ++ resPrs).Pairwise (fun x y => x.1 < y.1) := by
    rw [List.pairwise_append]
    refine ⟨hmid_pw, hres_pw, ?_⟩
    intro x hx y hy
    have hx1 := (hmid_mem x hx).2.1
    have hy1 := (hres_mem y hy).1
    omega
  have hw_pw : wheelPrs.Pairwise (fun x y => x.1 < y.1) := by
    simp [wheelPrs]
  have hall_pw : allPrs.Pairwise (fun x y => x.1 < y.1) := by
    rw [List.pairwise_append]
    refine ⟨hw_pw, hmid_res_pw, ?_⟩
    intro x hx y hy
    have hx7 : x.1 ≤ 7 := by
      simp only [wheelPrs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    rcases List.mem_append.mp hy with hym | hyr
    · have := (hmid_mem y hym).1; omega
    · have := (hres_mem y hyr).1; omega
  have hall_prime : ∀ pr ∈ allPrs, pr.1.Prime := by
    intro pr hpr
    rcases List.mem_append.mp hpr with hw_m | hmr
    · simp only [wheelPrs, List.mem_cons, List.not_mem_nil, or_false] at hw_m
      rcases hw_m with rfl | rfl | rfl | rfl <;> dsimp only <;> decide
    · rcases List.mem_append.mp hmr with hm | hr
      · exact (hmid_mem pr hm).2.2
      · exact (hres_mem pr hr).2.2
  rcases exists_crt_of_sorted allPrs hall_prime hall_pw with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hj2n⟩
  by_cases hodd : j % 2 = 1
  · have h2 : (2, 1) ∈ allPrs := by simp [allPrs, wheelPrs]
    have hM2 : M % 2 = 1 := by simpa using hM (2, 1) h2
    refine ⟨2, Nat.prime_two, by omega, ?_⟩
    exact Nat.dvd_of_mod_eq_zero (by omega)
  · have heven : j % 2 = 0 := by omega
    set k := j / 2
    have hjk : j = 2 * k := by omega
    have hk1 : 1 ≤ k := by omega
    have hkn : k ≤ n := by omega
    by_cases hmid : ∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p ≤ n / 2 ∧ p ∣ k
    · rcases hmid with ⟨p, hp, hp11, hphalf, hpk⟩
      have hp_in_mid : (p, 0) ∈ allPrs := by
        apply List.mem_append_right
        apply List.mem_append_left
        refine List.mem_map_of_mem ?_
        simp only [midList, List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨by omega, hp11, hp⟩
      have hMp : M % p = 0 := by simpa using hM (p, 0) hp_in_mid
      have hpM : p ∣ M := Nat.dvd_of_mod_eq_zero hMp
      have hpj : p ∣ j := by rw [hjk]; exact dvd_mul_of_dvd_right hpk 2
      exact ⟨p, hp, by omega, Nat.dvd_add hpM hpj⟩
    · push Not at hmid
      have hkB : k ∈ B := mem_sevenSmooth_or_reserve_of_no_mid_prime hk1 hkn hmid
      by_cases hunc : wheel105Uncovered w k = true
      · have hkU : k ∈ U := Finset.mem_filter.mpr ⟨hkB, hunc⟩
        have hk_surv : k ∈ survList := by
          rw [← List.mem_toFinset, hsurv_eq_finset]; exact hkU
        rcases zipAssignReserve_covers hlen_le hk_surv with ⟨q, hq_res⟩
        have hq_all : (q, (q - (2 * k) % q) % q) ∈ allPrs :=
          List.mem_append_right _ (List.mem_append_right _ hq_res)
        rcases hres_mem _ hq_res with ⟨_, hq_hi, hq_p⟩
        have hMq := hM _ hq_all
        refine ⟨q, hq_p, hq_hi, ?_⟩
        rw [hjk]
        refine Nat.dvd_of_mod_eq_zero ?_
        have hrem_lt : (2 * k) % q < q := Nat.mod_lt _ hq_p.pos
        rw [Nat.add_mod, hMq, Nat.mod_mod]
        by_cases hz : (2 * k) % q = 0
        · simp [hz]
        · have hsub : (q - (2 * k) % q) % q = q - (2 * k) % q :=
            Nat.mod_eq_of_lt (by omega)
          rw [hsub]
          have hsum : q - (2 * k) % q + (2 * k) % q = q := by omega
          rw [hsum, Nat.mod_self]
      · have huncf : wheel105Uncovered w k = false := Bool.eq_false_iff.mpr hunc
        unfold wheel105Uncovered at huncf
        by_cases h3 : (w + 2 * k) % 3 = 0
        · have hM3 : M % 3 = w % 3 := hM (3, w) (by simp [allPrs, wheelPrs])
          exact ⟨3, Nat.prime_three, by omega,
            Nat.dvd_of_mod_eq_zero (by rw [hjk, Nat.add_mod, hM3, ← Nat.add_mod, h3])⟩
        · by_cases h5 : (w + 2 * k) % 5 = 0
          · have hM5 : M % 5 = w % 5 := hM (5, w) (by simp [allPrs, wheelPrs])
            exact ⟨5, by decide, by omega,
              Nat.dvd_of_mod_eq_zero (by rw [hjk, Nat.add_mod, hM5, ← Nat.add_mod, h5])⟩
          · have h7 : (w + 2 * k) % 7 = 0 := by
              have b3 : Nat.beq ((w + 2 * k) % 3) 0 = false :=
                Bool.eq_false_iff.mpr (fun h => h3 (Nat.beq_eq.mp h))
              have b5 : Nat.beq ((w + 2 * k) % 5) 0 = false :=
                Bool.eq_false_iff.mpr (fun h => h5 (Nat.beq_eq.mp h))
              rw [b3, b5] at huncf
              cases b7 : Nat.beq ((w + 2 * k) % 7) 0
              · rw [b7] at huncf; simp at huncf
              · exact Nat.beq_eq.mp b7
            have hM7 : M % 7 = w % 7 := hM (7, w) (by simp [allPrs, wheelPrs])
            exact ⟨7, by decide, by omega,
              Nat.dvd_of_mod_eq_zero (by rw [hjk, Nat.add_mod, hM7, ← Nat.add_mod, h7])⟩

/-! ### `2^e * q` Pocklington Pool Bridge (`5807 ≤ n ≤ 262144`) -/

/-- Packed `2^e * q > √p` Pocklington prime-pool certificate for `[a, b]`. -/
structure PocklingtonPoolCert where
  a : ℕ
  b : ℕ
  numWitnesses : ℕ
  packedPairs : List ℕ

private def unpackPockPairs32 : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | 1, w :: _ => [w % 4294967296]
  | k + 2, w :: ws => (w % 4294967296) :: (w / 4294967296) :: unpackPockPairs32 k ws
  | _, [] => []

private def powModPock : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | _, _, 0, _, acc => acc
  | fuel + 1, base, exp, modv, acc =>
      let acc' := if Nat.beq (exp % 2) 1 then (acc * base) % modv else acc
      powModPock fuel ((base * base) % modv) (exp / 2) modv acc'

private lemma powModPock_zmod (fuel base exp modv acc : ℕ) (hfuel : exp < 2 ^ fuel) :
    ((powModPock fuel base exp modv acc : ℕ) : ZMod modv) =
      (acc : ZMod modv) * (base : ZMod modv) ^ exp := by
  induction fuel generalizing base exp acc with
  | zero =>
      have : exp = 0 := by simpa using hfuel
      subst this; simp [powModPock]
  | succ fuel ih =>
      by_cases hexp : exp = 0
      · subst hexp; simp [powModPock]
      · cases exp with
        | zero => contradiction
        | succ e =>
            set n := e + 1
            have hlt : n / 2 < 2 ^ fuel := by
              rw [Nat.pow_succ] at hfuel; omega
            change ((powModPock fuel ((base * base) % modv) (n / 2) modv
              (if Nat.beq (n % 2) 1 then (acc * base) % modv else acc) : ℕ) : ZMod modv) =
              (acc : ZMod modv) * (base : ZMod modv) ^ n
            rw [ih _ _ _ hlt]
            have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
            have hbase_sq : (((base * base) % modv : ℕ) : ZMod modv) = (base : ZMod modv) ^ 2 := by
              rw [ZMod.natCast_mod, Nat.cast_mul, sq]
            rw [hbase_sq, ← pow_mul]
            have hrem : n % 2 = 0 ∨ n % 2 = 1 := by omega
            rcases hrem with h0 | h1
            · have hb : Nat.beq (n % 2) 1 = false := by rw [h0]; rfl
              rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
              conv_rhs => rw [hdiv, h0, add_zero]
            · have hb : Nat.beq (n % 2) 1 = true := by rw [h1]; rfl
              rw [hb]; simp only [↓reduceIte, ZMod.natCast_mod, Nat.cast_mul]
              conv_rhs => rw [hdiv, h1, pow_add, pow_one]
              ring

private def twoExpAux : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, e => (e, 2 ^ e)
  | fuel + 1, n, e =>
      if Nat.beq (n % 2) 0 then twoExpAux fuel (n / 2) (e + 1) else (e, 2 ^ e)

private lemma twoExpAux_eq (fuel n e : ℕ) :
    (twoExpAux fuel n e).2 = 2 ^ (twoExpAux fuel n e).1 := by
  induction fuel generalizing n e with
  | zero => rfl
  | succ fuel ih =>
      unfold twoExpAux
      by_cases h : Nat.beq (n % 2) 0 = true
      · rw [h]; simp only [↓reduceIte]; exact ih (n / 2) (e + 1)
      · have hf : Nat.beq (n % 2) 0 = false := Bool.eq_false_iff.mpr h
        rw [hf]; rfl

private def primesThrough31 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def checkOddPrimeBelow1024 (q : ℕ) : Bool :=
  Nat.ble 3 q && Nat.ble (q + 1) 1024 &&
    primesThrough31.all (fun r => Nat.beq q r || !(Nat.beq (q % r) 0))

private lemma prime_mem_primesThrough31 :
    ∀ r ∈ List.range 32, 2 ≤ r → r.Prime → r ∈ primesThrough31 := by
  decide +kernel

private lemma oddPrime_of_checkOddPrimeBelow1024 {q : ℕ}
    (hok : checkOddPrimeBelow1024 q = true) : q.Prime ∧ 3 ≤ q := by
  unfold checkOddPrimeBelow1024 at hok
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Nat.beq_eq] at hok
  rcases hok with ⟨⟨hq3, hqlt⟩, hall⟩
  refine ⟨?_, hq3⟩
  by_contra hnp
  have hmf_p : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_dvd : q.minFac ∣ q := Nat.minFac_dvd q
  have hmf_sq : q.minFac * q.minFac ≤ q := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt : q.minFac < 32 := by
    by_contra hge
    have h32 : 32 ≤ q.minFac := by omega
    have := Nat.mul_le_mul h32 h32
    omega
  have hmem := prime_mem_primesThrough31 q.minFac (List.mem_range.mpr hmf_lt) hmf_p.two_le hmf_p
  rcases hall q.minFac hmem with heq | hmod
  · rw [heq] at hnp; exact hnp hmf_p
  · have hz : q % q.minFac = 0 := Nat.mod_eq_zero_of_dvd hmf_dvd
    rw [hz] at hmod; simp at hmod

private lemma dvd_two_pow_pred_of_not_dvd {d e : ℕ} (he : 1 ≤ e)
    (hd : d ∣ 2 ^ e) (hnot : ¬ 2 ^ e ∣ d) : d ∣ 2 ^ (e - 1) := by
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hd with ⟨k, hk_le, rfl⟩
  have hk_lt : k ≤ e - 1 := by
    by_contra hge
    have hke : k = e := by omega
    subst hke
    exact hnot (dvd_refl _)
  exact Nat.pow_dvd_pow 2 hk_lt

private def checkOneTwoQPock (lo hi prev w : ℕ) : Bool :=
  let p := w % 262144
  let q := (w / 262144) % 1024
  let base := w / 268435456
  let pm1 := p - 1
  let twoPow := (twoExpAux 20 pm1 0).2
  let bigF := twoPow * q
  Nat.ble 3 p && Nat.ble (p + 1) (2 ^ 20) &&
    Nat.ble lo p && Nat.ble p hi && Nat.ble (prev + 1) p &&
    checkOddPrimeBelow1024 q &&
    Nat.ble (p + 1) (bigF * bigF) &&
    Nat.beq (pm1 % bigF) 0 &&
    Nat.beq (powModPock 20 (base % p) pm1 p 1) 1 &&
    let b2 := powModPock 20 (base % p) (pm1 / 2) p 1
    let bq := powModPock 20 (base % p) (pm1 / q) p 1
    Nat.ble 1 b2 && Nat.beq (Nat.gcd (p + b2 - 1) p) 1 &&
    Nat.ble 1 bq && Nat.beq (Nat.gcd (p + bq - 1) p) 1

private lemma checkOneTwoQPock_sound {lo hi prev w : ℕ}
    (hok : checkOneTwoQPock lo hi prev w = true) :
    prev < w % 262144 ∧ lo ≤ w % 262144 ∧ w % 262144 ≤ hi ∧ (w % 262144).Prime := by
  unfold checkOneTwoQPock at hok
  set p := w % 262144
  set q := (w / 262144) % 1024
  set base := w / 268435456
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hok
  have hL := hok.1
  have hR := hok.2
  have hp3 : 3 ≤ p := hL.1.1.1.1.1.1.1.1
  have hp_lt_20 : p + 1 ≤ 2 ^ 20 := hL.1.1.1.1.1.1.1.2
  have hlo : lo ≤ p := hL.1.1.1.1.1.1.2
  have hhi : p ≤ hi := hL.1.1.1.1.1.2
  have hgt : prev + 1 ≤ p := hL.1.1.1.1.2
  have hq_chk : checkOddPrimeBelow1024 q = true := hL.1.1.1.2
  have hF_sq : p + 1 ≤ ((twoExpAux 20 (p - 1) 0).2 * q) * ((twoExpAux 20 (p - 1) 0).2 * q) :=
    hL.1.1.2
  have hF_dvd : (p - 1) % ((twoExpAux 20 (p - 1) 0).2 * q) = 0 := hL.1.2
  have hfermat : powModPock 20 (base % p) (p - 1) p 1 = 1 := hL.2
  have hb2_pos : 1 ≤ powModPock 20 (base % p) ((p - 1) / 2) p 1 := hR.1.1.1
  have hb2_gcd : Nat.gcd (p + powModPock 20 (base % p) ((p - 1) / 2) p 1 - 1) p = 1 := hR.1.1.2
  have hbq_pos : 1 ≤ powModPock 20 (base % p) ((p - 1) / q) p 1 := hR.1.2
  have hbq_gcd : Nat.gcd (p + powModPock 20 (base % p) ((p - 1) / q) p 1 - 1) p = 1 := hR.2
  refine ⟨by omega, hlo, hhi, ?_⟩
  rcases oddPrime_of_checkOddPrimeBelow1024 hq_chk with ⟨hq_prime, hq3⟩
  set e := (twoExpAux 20 (p - 1) 0).1
  set twoPow := (twoExpAux 20 (p - 1) 0).2
  have htwo_eq : twoPow = 2 ^ e := twoExpAux_eq 20 (p - 1) 0
  have hbig_dvd : twoPow * q ∣ (p - 1) := Nat.dvd_of_mod_eq_zero hF_dvd
  by_contra hnp
  set r := p.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ p := Nat.minFac_dvd p
  have hr_sq : r * r ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have : Fact r.Prime := ⟨hr_prime⟩
  let φ : ZMod p →+* ZMod r := ZMod.castHom hr_dvd (ZMod r)
  set a : ZMod r := (base : ZMod r)
  have ha_cast : φ ((base % p : ℕ) : ZMod p) = a := by
    rw [ZMod.natCast_mod, map_natCast]
  have hpm1_lt : p - 1 < 2 ^ 20 := by omega
  have hf_zmodp := powModPock_zmod 20 (base % p) (p - 1) p 1 hpm1_lt
  rw [hfermat] at hf_zmodp
  have hf_r : a ^ (p - 1) = 1 := by
    have hmap := congrArg φ hf_zmodp
    simpa [ha_cast] using hmap.symm
  -- Explicit unit in (ZMod r)ˣ without needing Field (ZMod r)
  have hp2_add : p - 2 + 1 = p - 1 := by omega
  let u : (ZMod r)ˣ :=
    ⟨a, a ^ (p - 2),
     by rw [← pow_succ', hp2_add, hf_r],
     by rw [← pow_succ, hp2_add, hf_r]⟩
  have hu_pm1 : u ^ (p - 1) = 1 := by
    ext; push_cast; exact hf_r
  have hord_pm1 : orderOf u ∣ (p - 1) := orderOf_dvd_of_pow_eq_one hu_pm1
  have hord_rm1 : orderOf u ∣ (r - 1) := by
    have hdvd_card : orderOf u ∣ Fintype.card (ZMod r)ˣ := orderOf_dvd_card
    rwa [ZMod.card_units_eq_totient, Nat.totient_prime hr_prime] at hdvd_card
  have hnot_dvd_of_gcd : ∀ m : ℕ, m < 2 ^ 20 →
      1 ≤ powModPock 20 (base % p) m p 1 →
      Nat.gcd (p + powModPock 20 (base % p) m p 1 - 1) p = 1 →
      ¬ (orderOf u ∣ m) := by
    intro m hm_lt hbm_pos hbm_gcd hdvd_m
    set bm := powModPock 20 (base % p) m p 1
    have hu_m : u ^ m = 1 := by
      rcases hdvd_m with ⟨c, rfl⟩
      rw [pow_mul, pow_orderOf_eq_one, one_pow]
    have ha_m : (base : ZMod r) ^ m = 1 := by
      have := congrArg Units.val hu_m
      simpa [u, a] using this
    have hbm_zmodp := powModPock_zmod 20 (base % p) m p 1 hm_lt
    have hbm_r : ((bm : ℕ) : ZMod r) = 1 := by
      have hmap := congrArg φ hbm_zmodp
      simpa [bm, ha_cast, a, ha_m] using hmap
    have hcast_zero : (((p + bm - 1 : ℕ) : ZMod r)) = 0 := by
      have hadd : p + bm - 1 + 1 = p + bm := by omega
      have h1 : (((p + bm - 1 + 1 : ℕ) : ZMod r)) = ((p : ℕ) : ZMod r) + ((bm : ℕ) : ZMod r) := by
        rw [hadd, Nat.cast_add]
      have hp_zero : ((p : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff p r).mpr hr_dvd
      rw [Nat.cast_add, Nat.cast_one, hp_zero, hbm_r, zero_add] at h1
      exact add_right_cancel (h1.trans (zero_add 1).symm)
    have hr_dvd_num : r ∣ (p + bm - 1) := (ZMod.natCast_eq_zero_iff _ r).mp hcast_zero
    have hr_dvd_gcd : r ∣ Nat.gcd (p + bm - 1) p := Nat.dvd_gcd hr_dvd_num hr_dvd
    rw [hbm_gcd] at hr_dvd_gcd
    have := Nat.le_of_dvd one_pos hr_dvd_gcd
    have := hr_prime.two_le
    omega
  have hq_dvd_pm1 : q ∣ (p - 1) := dvd_trans (dvd_mul_left q twoPow) hbig_dvd
  have hnot_q : ¬ (orderOf u ∣ (p - 1) / q) :=
    hnot_dvd_of_gcd ((p - 1) / q) (lt_of_le_of_lt (Nat.div_le_self _ _) hpm1_lt) hbq_pos hbq_gcd
  have hq_dvd_ord : q ∣ orderOf u := by
    by_contra hq_ndvd
    have hcop_q : Nat.Coprime (orderOf u) q :=
      (hq_prime.coprime_iff_not_dvd.mpr hq_ndvd).symm
    have hmul_q : q * ((p - 1) / q) = p - 1 := Nat.mul_div_cancel' hq_dvd_pm1
    rw [← hmul_q, mul_comm] at hord_pm1
    exact hnot_q (hcop_q.dvd_of_dvd_mul_right hord_pm1)
  have h2_dvd_ord : twoPow ∣ orderOf u := by
    rw [htwo_eq]
    rcases Nat.eq_zero_or_pos e with he0 | he_pos
    · rw [he0, pow_zero]; exact one_dvd _
    · have h2e_dvd : 2 ^ e ∣ (p - 1) := by
        rw [← htwo_eq]; exact dvd_trans (dvd_mul_right twoPow q) hbig_dvd
      have hnot_2 : ¬ (orderOf u ∣ (p - 1) / 2) :=
        hnot_dvd_of_gcd ((p - 1) / 2) (by omega) hb2_pos hb2_gcd
      by_contra h2e_ndvd
      set g := Nat.gcd (orderOf u) (2 ^ e)
      have hg_dvd_2e : g ∣ 2 ^ e := Nat.gcd_dvd_right _ _
      have hg_not_2e : ¬ 2 ^ e ∣ g := fun h => h2e_ndvd (dvd_trans h (Nat.gcd_dvd_left _ _))
      have hg_dvd_pred : g ∣ 2 ^ (e - 1) := dvd_two_pow_pred_of_not_dvd he_pos hg_dvd_2e hg_not_2e
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (by positivity)
      set oddPart := orderOf u / g
      have hord_split : g * oddPart = orderOf u := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
      have hcop_odd : Nat.Coprime oddPart (2 ^ e) := by
        have h1 : Nat.Coprime (orderOf u / g) (2 ^ e / g) :=
          Nat.coprime_div_gcd_div_gcd hg_pos
        have h2_dvd_quot : 2 ∣ (2 ^ e / g) := by
          rcases hg_dvd_pred with ⟨c, hc⟩
          have h2e_eq : 2 ^ e = g * (2 * c) := by
            have he1 : e = (e - 1) + 1 := by omega
            conv_lhs => rw [he1, Nat.pow_succ, hc]
            ring
          rw [h2e_eq, Nat.mul_div_cancel_left _ hg_pos]
          exact dvd_mul_right 2 c
        have hcop2 : Nat.Coprime oddPart 2 := h1.coprime_dvd_right h2_dvd_quot
        exact hcop2.pow_right e
      rcases h2e_dvd with ⟨m', hm'_eq⟩
      have hodd_dvd_m : oddPart ∣ m' := by
        have h1 : oddPart ∣ 2 ^ e * m' :=
          dvd_trans ⟨g, by rw [mul_comm, hord_split]⟩ (hm'_eq ▸ hord_pm1)
        exact hcop_odd.dvd_of_dvd_mul_left h1
      have hpm1_half : (p - 1) / 2 = 2 ^ (e - 1) * m' := by
        have he1 : e = (e - 1) + 1 := by omega
        have h2 : p - 1 = 2 * (2 ^ (e - 1) * m') := by
          calc p - 1 = 2 ^ e * m' := hm'_eq
            _ = 2 ^ ((e - 1) + 1) * m' := by rw [← he1]
            _ = 2 * (2 ^ (e - 1) * m') := by rw [Nat.pow_succ]; ring
        rw [h2, Nat.mul_div_cancel_left _ two_pos]
      rw [hpm1_half, ← hord_split] at hnot_2
      exact hnot_2 (Nat.mul_dvd_mul hg_dvd_pred hodd_dvd_m)
  have hcop_2q : Nat.Coprime twoPow q := by
    rw [htwo_eq]
    have hq_odd : q % 2 = 1 := by
      rcases hq_prime.eq_two_or_odd with hq2 | ho
      · omega
      · exact ho
    have hcop2 : Nat.Coprime 2 q :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by omega)
    exact hcop2.pow_left e
  have hF_dvd_rm1 : twoPow * q ∣ (r - 1) :=
    hcop_2q.mul_dvd_of_dvd_of_dvd (dvd_trans h2_dvd_ord hord_rm1) (dvd_trans hq_dvd_ord hord_rm1)
  have hrm1_pos : 0 < r - 1 := by have := hr_prime.two_le; omega
  have hF_le : twoPow * q ≤ r - 1 := Nat.le_of_dvd hrm1_pos hF_dvd_rm1
  have hF_lt_r : twoPow * q < r := by omega
  have hF_sq_lt : (twoPow * q) * (twoPow * q) < r * r :=
    Nat.mul_lt_mul_of_lt_of_lt hF_lt_r hF_lt_r
  omega

private def checkTwoQPockList (lo hi : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | prev, w :: ws =>
      checkOneTwoQPock lo hi prev w && checkTwoQPockList lo hi (w % 262144) ws

private lemma checkTwoQPockList_sound {lo hi : ℕ} :
    ∀ (prev : ℕ) (ws : List ℕ),
      checkTwoQPockList lo hi prev ws = true →
      (ws.map (· % 262144)).Pairwise (· < ·) ∧
        ∀ p ∈ ws.map (· % 262144), prev < p ∧ lo ≤ p ∧ p ≤ hi ∧ p.Prime
  | _, [], _ => ⟨List.Pairwise.nil, by intro _ h; simp at h⟩
  | prev, w :: ws, hok => by
      unfold checkTwoQPockList at hok
      simp only [Bool.and_eq_true] at hok
      rcases checkOneTwoQPock_sound hok.1 with ⟨hgt, hlo, hhi, hp_prime⟩
      rcases checkTwoQPockList_sound (w % 262144) ws hok.2 with ⟨hpw_tl, hmem_tl⟩
      simp only [List.map_cons]
      refine ⟨List.Pairwise.cons ?_ hpw_tl, ?_⟩
      · intro x hx
        exact (hmem_tl x hx).1
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact ⟨hgt, hlo, hhi, hp_prime⟩
        · rcases hmem_tl x htl with ⟨h1, h2, h3, h4⟩
          exact ⟨lt_trans hgt h1, h2, h3, h4⟩

-- Zero-allocation `countS7All` for fast kernel execution, paired with `collectS7All` for 4-line soundness!
private def countS7d (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, v => if Nat.ble v B then 1 + countS7d B fuel (v * 7) else 0

private def countS7cd (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, v => if Nat.ble v B then countS7d B 8 v + countS7cd B fuel (v * 5) else 0

private def countS7bcd (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, v => if Nat.ble v B then countS7cd B 10 v + countS7bcd B fuel (v * 3) else 0

private def countS7All (B : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, v => if Nat.ble v B then countS7bcd B 13 v + countS7All B fuel (v * 2) else 0

private def collectS7d (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, v => if Nat.ble v B then v :: collectS7d B fuel (v * 7) else []

private def collectS7cd (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, v => if Nat.ble v B then collectS7d B 8 v ++ collectS7cd B fuel (v * 5) else []

private def collectS7bcd (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, v => if Nat.ble v B then collectS7cd B 10 v ++ collectS7bcd B fuel (v * 3) else []

private def collectS7All (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, v => if Nat.ble v B then collectS7bcd B 13 v ++ collectS7All B fuel (v * 2) else []

private lemma length_collectS7d (B fuel v : ℕ) :
    (collectS7d B fuel v).length = countS7d B fuel v := by
  induction fuel generalizing v with
  | zero => rfl
  | succ fuel ih =>
      unfold collectS7d countS7d
      cases Nat.ble v B <;> simp [ih, Nat.add_comm]

private lemma length_collectS7cd (B fuel v : ℕ) :
    (collectS7cd B fuel v).length = countS7cd B fuel v := by
  induction fuel generalizing v with
  | zero => rfl
  | succ fuel ih =>
      unfold collectS7cd countS7cd
      cases Nat.ble v B <;> simp [length_collectS7d, ih]

private lemma length_collectS7bcd (B fuel v : ℕ) :
    (collectS7bcd B fuel v).length = countS7bcd B fuel v := by
  induction fuel generalizing v with
  | zero => rfl
  | succ fuel ih =>
      unfold collectS7bcd countS7bcd
      cases Nat.ble v B <;> simp [length_collectS7cd, ih]

private lemma length_collectS7All (B fuel v : ℕ) :
    (collectS7All B fuel v).length = countS7All B fuel v := by
  induction fuel generalizing v with
  | zero => rfl
  | succ fuel ih =>
      unfold collectS7All countS7All
      cases Nat.ble v B <;> simp [length_collectS7bcd, ih]

private lemma mem_collectS7d {B fuel v d : ℕ} (hd : d < fuel) (hle : v * 7 ^ d ≤ B) :
    v * 7 ^ d ∈ collectS7d B fuel v := by
  induction fuel generalizing v d with
  | zero => omega
  | succ fuel ih =>
      unfold collectS7d
      have h7pos : 1 ≤ 7 ^ d := Nat.one_le_pow d 7 (by decide)
      have hv_le : v ≤ B := le_trans (Nat.le_mul_of_pos_right v h7pos) hle
      rw [Nat.ble_eq.mpr hv_le]
      simp only [↓reduceIte, List.mem_cons]
      cases d with
      | zero => left; simp
      | succ d' =>
          right
          have heq : (v * 7) * 7 ^ d' = v * 7 ^ (d' + 1) := by rw [Nat.pow_succ]; ring
          rw [← heq] at hle ⊢
          exact ih (by omega) hle

private lemma mem_collectS7cd {B fuel v c d : ℕ}
    (hc : c < fuel) (hd : d < 8) (hle : v * 5 ^ c * 7 ^ d ≤ B) :
    v * 5 ^ c * 7 ^ d ∈ collectS7cd B fuel v := by
  induction fuel generalizing v c with
  | zero => omega
  | succ fuel ih =>
      unfold collectS7cd
      have hpos : 1 ≤ 5 ^ c * 7 ^ d :=
        Nat.mul_pos (Nat.one_le_pow c 5 (by decide)) (Nat.one_le_pow d 7 (by decide))
      have hv_le : v ≤ B :=
        le_trans (Nat.le_mul_of_pos_right v hpos) (by simpa [mul_assoc] using hle)
      rw [Nat.ble_eq.mpr hv_le]
      simp only [↓reduceIte, List.mem_append]
      cases c with
      | zero =>
          left; simpa using mem_collectS7d hd (by simpa using hle)
      | succ c' =>
          right
          have heq : (v * 5) * 5 ^ c' * 7 ^ d = v * 5 ^ (c' + 1) * 7 ^ d := by
            rw [Nat.pow_succ]; ring
          rw [← heq] at hle ⊢
          exact ih (by omega) hle

private lemma mem_collectS7bcd {B fuel v b c d : ℕ}
    (hb : b < fuel) (hc : c < 10) (hd : d < 8) (hle : v * 3 ^ b * 5 ^ c * 7 ^ d ≤ B) :
    v * 3 ^ b * 5 ^ c * 7 ^ d ∈ collectS7bcd B fuel v := by
  induction fuel generalizing v b with
  | zero => omega
  | succ fuel ih =>
      unfold collectS7bcd
      have hpos : 1 ≤ 3 ^ b * (5 ^ c * 7 ^ d) :=
        Nat.mul_pos (Nat.one_le_pow b 3 (by decide))
          (Nat.mul_pos (Nat.one_le_pow c 5 (by decide)) (Nat.one_le_pow d 7 (by decide)))
      have hv_le : v ≤ B :=
        le_trans (Nat.le_mul_of_pos_right v hpos) (by simpa [mul_assoc] using hle)
      rw [Nat.ble_eq.mpr hv_le]
      simp only [↓reduceIte, List.mem_append]
      cases b with
      | zero =>
          left; simpa using mem_collectS7cd hc hd (by simpa using hle)
      | succ b' =>
          right
          have heq : (v * 3) * 3 ^ b' * 5 ^ c * 7 ^ d = v * 3 ^ (b' + 1) * 5 ^ c * 7 ^ d := by
            rw [Nat.pow_succ]; ring
          rw [← heq] at hle ⊢
          exact ih (by omega) hle

private lemma mem_collectS7All {B fuel v a b c d : ℕ}
    (ha : a < fuel) (hb : b < 13) (hc : c < 10) (hd : d < 8)
    (hle : v * 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ≤ B) :
    v * 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ∈ collectS7All B fuel v := by
  induction fuel generalizing v a with
  | zero => omega
  | succ fuel ih =>
      unfold collectS7All
      have hpos : 1 ≤ 2 ^ a * (3 ^ b * (5 ^ c * 7 ^ d)) :=
        Nat.mul_pos (Nat.one_le_pow a 2 (by decide))
          (Nat.mul_pos (Nat.one_le_pow b 3 (by decide))
            (Nat.mul_pos (Nat.one_le_pow c 5 (by decide)) (Nat.one_le_pow d 7 (by decide))))
      have hv_le : v ≤ B :=
        le_trans (Nat.le_mul_of_pos_right v hpos) (by simpa [mul_assoc] using hle)
      rw [Nat.ble_eq.mpr hv_le]
      simp only [↓reduceIte, List.mem_append]
      cases a with
      | zero =>
          left; simpa using mem_collectS7bcd hb hc hd (by simpa using hle)
      | succ a' =>
          right
          have heq : (v * 2) * 2 ^ a' * 3 ^ b * 5 ^ c * 7 ^ d =
              v * 2 ^ (a' + 1) * 3 ^ b * 5 ^ c * 7 ^ d := by
            rw [Nat.pow_succ]; ring
          rw [← heq] at hle ⊢
          exact ih (by omega) hle

private lemma sevenSmoothSet_card_le_countS7All {B : ℕ} (hB : B ≤ 262144) :
    (sevenSmoothSet B).card ≤ countS7All B 19 1 := by
  rw [← length_collectS7All]
  have hsub : sevenSmoothSet B ⊆ (collectS7All B 19 1).toFinset := by
    intro k hk
    rw [List.mem_toFinset]
    rw [mem_sevenSmoothSet_iff] at hk
    rcases exists_pow_rep_of_sevenSmooth k hk.1 hk.2.2 with ⟨a, b, c, d, rfl⟩
    have hprod_le : 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ≤ 262144 := le_trans hk.2.1 hB
    have h2_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    have h3_pos : 1 ≤ 3 ^ b := Nat.one_le_pow b 3 (by decide)
    have h5_pos : 1 ≤ 5 ^ c := Nat.one_le_pow c 5 (by decide)
    have h7_pos : 1 ≤ 7 ^ d := Nat.one_le_pow d 7 (by decide)
    have ha : a < 19 := by
      by_contra hge
      have h19 : 2 ^ 19 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
      have hrest : 1 ≤ 3 ^ b * 5 ^ c * 7 ^ d := Nat.mul_pos (Nat.mul_pos h3_pos h5_pos) h7_pos
      have := le_trans h19 (le_trans (Nat.le_mul_of_pos_right (2 ^ a) hrest)
        (by simpa [mul_assoc] using hprod_le))
      omega
    have hb : b < 13 := by
      by_contra hge
      have h13 : 3 ^ 13 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      have hrest : 1 ≤ 2 ^ a * 5 ^ c * 7 ^ d := Nat.mul_pos (Nat.mul_pos h2_pos h5_pos) h7_pos
      have hmul : 3 ^ b * (2 ^ a * 5 ^ c * 7 ^ d) = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by ring
      have := le_trans h13 (le_trans (Nat.le_mul_of_pos_right (3 ^ b) hrest) (hmul ▸ hprod_le))
      omega
    have hc : c < 10 := by
      by_contra hge
      have h10 : 5 ^ 10 ≤ 5 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
      have hrest : 1 ≤ 2 ^ a * 3 ^ b * 7 ^ d := Nat.mul_pos (Nat.mul_pos h2_pos h3_pos) h7_pos
      have hmul : 5 ^ c * (2 ^ a * 3 ^ b * 7 ^ d) = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by ring
      have := le_trans h10 (le_trans (Nat.le_mul_of_pos_right (5 ^ c) hrest) (hmul ▸ hprod_le))
      omega
    have hd : d < 8 := by
      by_contra hge
      have h8 : 7 ^ 8 ≤ 7 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      have hrest : 1 ≤ 2 ^ a * 3 ^ b * 5 ^ c := Nat.mul_pos (Nat.mul_pos h2_pos h3_pos) h5_pos
      have hmul : 7 ^ d * (2 ^ a * 3 ^ b * 5 ^ c) = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by ring
      have := le_trans h8 (le_trans (Nat.le_mul_of_pos_right (7 ^ d) hrest) (hmul ▸ hprod_le))
      omega
    have h1mul : 1 * 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ≤ B := by simpa only [one_mul] using hk.2.1
    have hmem1 := mem_collectS7All (B := B) (fuel := 19) (v := 1) ha hb hc hd h1mul
    simpa only [one_mul] using hmem1
  exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le _)

/-- Pure-kernel Boolean verifier for a `PocklingtonPoolCert` (zero list allocation for `S7`). -/
def verifyPocklingtonPoolCert (c : PocklingtonPoolCert) : Bool :=
  let lo := c.b / 2 + 1
  let s7Count := countS7All c.b 19 1
  let wits := unpackPockPairs32 c.numWitnesses c.packedPairs
  Nat.ble 14 c.a && Nat.ble c.b 262144 &&
    Nat.beq wits.length c.numWitnesses &&
    Nat.ble (16 * s7Count) (19 * wits.length) &&
    checkTwoQPockList lo c.a 0 wits

theorem primorialCoversLength_of_verifyPockPool {c : PocklingtonPoolCert}
    (hok : verifyPocklingtonPoolCert c = true) {n : ℕ} (ha : c.a ≤ n) (hb : n ≤ c.b) :
    PrimorialCoversLength n := by
  unfold verifyPocklingtonPoolCert at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  have ha14 := hok.1.1.1.1
  have hb_max := hok.1.1.1.2
  have hineq := hok.1.2
  have hpock := hok.2
  set wits := unpackPockPairs32 c.numWitnesses c.packedPairs
  rcases checkTwoQPockList_sound 0 wits hpock with ⟨hpw, hmem_p⟩
  let plist := wits.map (· % 262144)
  have hplist_nodup : plist.Nodup := hpw.imp ne_of_lt
  have hplist_sub : plist.toFinset ⊆ reservePrimeSet n := by
    intro p hp
    rw [List.mem_toFinset] at hp
    rcases hmem_p p hp with ⟨_, hplo, hphi, hpp⟩
    simp only [reservePrimeSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, le_trans hphi ha⟩, hpp⟩
  have hR_lb : wits.length ≤ (reservePrimeSet n).card := by
    have hlen : plist.length = wits.length := List.length_map _
    rw [← hlen, ← List.toFinset_card_of_nodup hplist_nodup]
    exact Finset.card_le_card hplist_sub
  have hS_ub : (sevenSmoothSet n).card ≤ countS7All c.b 19 1 :=
    le_trans (Finset.card_le_card (sevenSmoothSet_mono hb))
      (sevenSmoothSet_card_le_countS7All hb_max)
  refine primorialCoversLength_of_sevenSmooth_le_reserve (by omega) ?_
  omega

private def lowRangePockPools : List PocklingtonPoolCert := [
  ⟨5807, 6039, 238,
    [3480169673589001181, 2324996457510996969, 2381291544912333819, 2347514659676097553, 3466659288363306033, 8082849042519559259, 2372284792328948845, 3910264161974881399, 2331752542520478865, 2610975856104049821, 2509644890465635513, 2415069470108421319, 5790517450662743275, 2475868168149273847, 2347515613111651585, 2574947463155944719, 12687780488566541599, 2622235370586377515, 5912115044619128127, 5779258967206399317, 8073843080588692857, 4108423634122706309, 2698797070973930893, 2635746787869330859, 3300027802428640711, 2372286312749469139, 2448847575169895899, 2507394473777171943, 3964309004667850239, 2354272223887625751, 2419574521435786785, 2372286819698740795, 3340560817543450201, 5777008301051219563, 2421826630198759029, 2406064160423808661, 6067490777934335665, 5853569908405964473, 2520906303046684373, 4180482877776727801, 2327251759596834573, 2406064925140324137, 2365532554409545551, 2453352781460541273, 4203001391203225447, 3464411198317137813, 2352022167420145581, 2374540199918833589, 5779261647316848593, 2766353642762276841, 3074850251203153917, 8118881963003351055, 5797276561798598713, 3493685523456987251, 2475872059110199419, 3518455424657133703, 2385800204018520211, 5864830969033527471, 5966162062656409793, 3763902016680366311, 3124390981030646003, 2482628181553320231, 2325002296493347129, 8112127903573741895, 4085909905161326947, 3466665060284502383, 3151413197228740995, 3741384800749752737, 12703548238887391685, 5853573300514722263, 2372290874089148917, 4329105066716041757, 3552234173983625763, 3500442839173829169, 2381298451488182849, 3191946521850155633, 3527464850891739769, 2327255677056324271, 8076100652882465465, 3507198899314234061] ++ [2365536653912314631, 3507199268857058073, 2460112484168897325, 6162071421140079433, 5979675738896077661, 2433091059444355945, 5779265667204387707, 3811192698706334603, 2588465451442639763, 2419580596697437103, 2358782110994797507, 2347523241003455449, 4419179121655682041, 3484682344203031579, 2358782514927244335, 2793379990584693819, 2381300755727127641, 5887353090460095599, 4200755200398201997, 3831460135309153441, 3304539090099377335, 12802630823625626837, 3838215945792525573, 2352028154871420191, 3507201485225334057, 2475877247736878391, 3327057603036714305, 8686341280995480905, 3552237738760869221, 8096369943459403135, 2394812858204165527, 2421834593179801013, 2340769877127337413, 4513756880097252823, 4518260581731145225, 2482633574604609043, 2352029211445958169, 3372094629858252325, 2327259594952021561]⟩,
  ⟨6040, 6281, 244,
    [8082849042519559259, 2372284792328948845, 3910264161974881399, 2331752542520478865, 2610975856104049821, 2509644890465635513, 2415069470108421319, 5790517450662743275, 2475868168149273847, 2347515613111651585, 2574947463155944719, 12687780488566541599, 2622235370586377515, 5912115044619128127, 5779258967206399317, 8073843080588692857, 4108423634122706309, 2698797070973930893, 2635746787869330859, 3300027802428640711, 2372286312749469139, 2448847575169895899, 2507394473777171943, 3964309004667850239, 2354272223887625751, 2419574521435786785, 2372286819698740795, 3340560817543450201, 5777008301051219563, 2421826630198759029, 2406064160423808661, 6067490777934335665, 5853569908405964473, 2520906303046684373, 4180482877776727801, 2327251759596834573, 2406064925140324137, 2365532554409545551, 2453352781460541273, 4203001391203225447, 3464411198317137813, 2352022167420145581, 2374540199918833589, 5779261647316848593, 2766353642762276841, 3074850251203153917, 8118881963003351055, 5797276561798598713, 3493685523456987251, 2475872059110199419, 3518455424657133703, 2385800204018520211, 5864830969033527471, 5966162062656409793, 3763902016680366311, 3124390981030646003, 2482628181553320231, 2325002296493347129, 8112127903573741895, 4085909905161326947, 3466665060284502383, 3151413197228740995, 3741384800749752737, 12703548238887391685, 5853573300514722263, 2372290874089148917, 4329105066716041757, 3552234173983625763, 3500442839173829169, 2381298451488182849, 3191946521850155633, 3527464850891739769, 2327255677056324271, 8076100652882465465, 3507198899314234061, 2365536653912314631, 3507199268857058073, 2460112484168897325, 6162071421140079433, 5979675738896077661] ++ [2433091059444355945, 5779265667204387707, 3811192698706334603, 2588465451442639763, 2419580596697437103, 2358782110994797507, 2347523241003455449, 4419179121655682041, 3484682344203031579, 2358782514927244335, 2793379990584693819, 2381300755727127641, 5887353090460095599, 4200755200398201997, 3831460135309153441, 3304539090099377335, 12802630823625626837, 3838215945792525573, 2352028154871420191, 3507201485225334057, 2475877247736878391, 3327057603036714305, 8686341280995480905, 3552237738760869221, 8096369943459403135, 2394812858204165527, 2421834593179801013, 2340769877127337413, 4513756880097252823, 4518260581731145225, 2482633574604609043, 2352029211445958169, 3372094629858252325, 2327259594952021561, 2352029564206323305, 2426339120524301941, 3676088069354428055, 2415080301994972841, 3615289679977125571, 3507203331648657107, 2635756856080078561, 2489389901838817003]⟩,
  ⟨6282, 6721, 249,
    [2685285759108517153, 3586005768138394925, 3266250289850355023, 3944042188357504361, 2500638559859117441, 2324998207828135303, 2365530732995284387, 5813036367991803325, 2374538104188702157, 2527660525663030741, 4126438444936990181, 3682833984733842941, 4135445850703007241, 3586006738738613789, 2989279899796377141, 5783763597417778763, 2352020758896315997, 2347517202785898097, 2656013913918541437, 3511697963374349979, 8247233006766657207, 2388050011766918865, 3998087032394747629, 2426330848728190727, 3567993474094206757, 4193993985525813069, 4011598243557543763, 3540972142647316315, 3428382349938921343, 2372288340227788705, 2381295573583269811, 3484677602553368507, 4031865061150822361, 2340763486271049723, 3613030458384453635, 5959406045807513633, 2779864957451505745, 2347519427047329913, 3511699982025232517, 2419577124170240145, 8139148770926137509, 3534218230059241649, 3574750789937926345, 2577203523502215409, 8564739451280691467, 3491434548207817005, 3534218804760678725, 2406067219710873945, 5873838983388336489, 2399311956627165569, 5817544202576990619, 2732578612584386983, 4315593961001193937, 2737082418861969895, 2374542819846787579, 2543427832098591263, 5873839816487735849, 3540975278217237047, 3525212885419299411, 12903959143966839411, 4356127283223990935, 4133199144339378869, 2757349545415545537, 13230470726909956817, 3511702808088023821, 2766357155923366695, 4153465961168769861, 2372292395305014095, 8096367573190054759, 2617738702977504109, 2374544392598066049, 2493889816624894865, 12939989272285156253, 2622242611839374267, 3601775625267581909, 5844568377134420979, 2399314808707224575, 3504948602908447777, 3277516873003701299, 12717061820922467405] ++ [8659318651054986347, 2601977281907004529, 8082858113923552409, 6035972177686959281, 2354279611037914315, 2608733198354224359, 3518460432665023761, 4221022017138464037, 3662575723743024427, 3477928181730383165, 8326053215152641347, 2347524831325197663, 3606281037649024359, 3804439525390554513, 2827158533772678555, 2529921027091994043, 12730574260376704461, 8123392056830989815, 2433093970599089679, 3572504701619672597, 2428590447776765467, 8159421059742570035, 6033722241538856517, 2845173756905920109, 5831060455898748563, 3491440527080167071, 3399116846094620349, 2448857393718367951, 5833312573791672025, 2777620269367564005, 3534225135580747501, 2358785745328281359, 2331764396620781377, 2982534670830540643, 2872196591645890445, 2406074098910500763, 5790529304853223347, 4315600496054507455, 3673837651715430357, 2996045986436225001, 5858083599842285557, 2394815572553766919, 5806292522052098107, 2500650447067158605, 896276583]⟩,
  ⟨6722, 7192, 255,
    [2354272223887625751, 2419574521435786785, 2372286819698740795, 3340560817543450201, 5777008301051219563, 2421826630198759029, 2406064160423808661, 6067490777934335665, 5853569908405964473, 2520906303046684373, 4180482877776727801, 2327251759596834573, 2406064925140324137, 2365532554409545551, 2453352781460541273, 4203001391203225447, 3464411198317137813, 2352022167420145581, 2374540199918833589, 5779261647316848593, 2766353642762276841, 3074850251203153917, 8118881963003351055, 5797276561798598713, 3493685523456987251, 2475872059110199419, 3518455424657133703, 2385800204018520211, 5864830969033527471, 5966162062656409793, 3763902016680366311, 3124390981030646003, 2482628181553320231, 2325002296493347129, 8112127903573741895, 4085909905161326947, 3466665060284502383, 3151413197228740995, 3741384800749752737, 12703548238887391685, 5853573300514722263, 2372290874089148917, 4329105066716041757, 3552234173983625763, 3500442839173829169, 2381298451488182849, 3191946521850155633, 3527464850891739769, 2327255677056324271, 8076100652882465465, 3507198899314234061, 2365536653912314631, 3507199268857058073, 2460112484168897325, 6162071421140079433, 5979675738896077661, 2433091059444355945, 5779265667204387707, 3811192698706334603, 2588465451442639763, 2419580596697437103, 2358782110994797507, 2347523241003455449, 4419179121655682041, 3484682344203031579, 2358782514927244335, 2793379990584693819, 2381300755727127641, 5887353090460095599, 4200755200398201997, 3831460135309153441, 3304539090099377335, 12802630823625626837, 3838215945792525573, 2352028154871420191, 3507201485225334057, 2475877247736878391, 3327057603036714305, 8686341280995480905, 3552237738760869221] ++ [8096369943459403135, 2394812858204165527, 2421834593179801013, 2340769877127337413, 4513756880097252823, 4518260581731145225, 2482633574604609043, 2352029211445958169, 3372094629858252325, 2327259594952021561, 2352029564206323305, 2426339120524301941, 3676088069354428055, 2415080301994972841, 3615289679977125571, 3507203331648657107, 2635756856080078561, 2489389901838817003, 6020212155902334729, 5799535988635866915, 2388059416925312861, 2460117191503386491, 2365541659432458133, 2685297335946450853, 4599327229906524089, 2374549108131370953, 8089617121014454241, 2388060044145203187, 3504952829708867583, 2804643310184699923, 2656024600585181257, 3849478612737857621, 5878350313816856689, 6270163584339941509, 8780920479558670491, 3586018386707224755, 3628802644076402881, 8130150548506941649, 2352032380852377829, 3493695109741680917, 4369645340327680307, 3642314206669969755, 12696801396268472705, 4383156551565973923, 5918884058827594155, 3871998157029906869, 2347529915101616621, 1378621969]⟩,
  ⟨7193, 7696, 261,
    [2327251759596834573, 2406064925140324137, 2365532554409545551, 2453352781460541273, 4203001391203225447, 3464411198317137813, 2352022167420145581, 2374540199918833589, 5779261647316848593, 2766353642762276841, 3074850251203153917, 8118881963003351055, 5797276561798598713, 3493685523456987251, 2475872059110199419, 3518455424657133703, 2385800204018520211, 5864830969033527471, 5966162062656409793, 3763902016680366311, 3124390981030646003, 2482628181553320231, 2325002296493347129, 8112127903573741895, 4085909905161326947, 3466665060284502383, 3151413197228740995, 3741384800749752737, 12703548238887391685, 5853573300514722263, 2372290874089148917, 4329105066716041757, 3552234173983625763, 3500442839173829169, 2381298451488182849, 3191946521850155633, 3527464850891739769, 2327255677056324271, 8076100652882465465, 3507198899314234061, 2365536653912314631, 3507199268857058073, 2460112484168897325, 6162071421140079433, 5979675738896077661, 2433091059444355945, 5779265667204387707, 3811192698706334603, 2588465451442639763, 2419580596697437103, 2358782110994797507, 2347523241003455449, 4419179121655682041, 3484682344203031579, 2358782514927244335, 2793379990584693819, 2381300755727127641, 5887353090460095599, 4200755200398201997, 3831460135309153441, 3304539090099377335, 12802630823625626837, 3838215945792525573, 2352028154871420191, 3507201485225334057, 2475877247736878391, 3327057603036714305, 8686341280995480905, 3552237738760869221, 8096369943459403135, 2394812858204165527, 2421834593179801013, 2340769877127337413, 4513756880097252823, 4518260581731145225, 2482633574604609043, 2352029211445958169, 3372094629858252325, 2327259594952021561, 2352029564206323305] ++ [2426339120524301941, 3676088069354428055, 2415080301994972841, 3615289679977125571, 3507203331648657107, 2635756856080078561, 2489389901838817003, 6020212155902334729, 5799535988635866915, 2388059416925312861, 2460117191503386491, 2365541659432458133, 2685297335946450853, 4599327229906524089, 2374549108131370953, 8089617121014454241, 2388060044145203187, 3504952829708867583, 2804643310184699923, 2656024600585181257, 3849478612737857621, 5878350313816856689, 6270163584339941509, 8780920479558670491, 3586018386707224755, 3628802644076402881, 8130150548506941649, 2352032380852377829, 3493695109741680917, 4369645340327680307, 3642314206669969755, 12696801396268472705, 4383156551565973923, 5918884058827594155, 3871998157029906869, 2347529915101616621, 3518465896348391953, 2556947426876070433, 2354285520697956909, 3473430251799059025, 8179691990901070461, 2507408312617409161, 2946509387443477159, 12703558031597902513, 5846827693624269513, 3716625103771146965, 2475883734344932095, 8150419314898639653, 3507208134738582321, 3721129219065125697, 550771541]⟩,
  ⟨7697, 8697, 272,
    [8564739451280691467, 3491434548207817005, 3534218804760678725, 2406067219710873945, 5873838983388336489, 2399311956627165569, 5817544202576990619, 2732578612584386983, 4315593961001193937, 2737082418861969895, 2374542819846787579, 2543427832098591263, 5873839816487735849, 3540975278217237047, 3525212885419299411, 12903959143966839411, 4356127283223990935, 4133199144339378869, 2757349545415545537, 13230470726909956817, 3511702808088023821, 2766357155923366695, 4153465961168769861, 2372292395305014095, 8096367573190054759, 2617738702977504109, 2374544392598066049, 2493889816624894865, 12939989272285156253, 2622242611839374267, 3601775625267581909, 5844568377134420979, 2399314808707224575, 3504948602908447777, 3277516873003701299, 12717061820922467405, 8659318651054986347, 2601977281907004529, 8082858113923552409, 6035972177686959281, 2354279611037914315, 2608733198354224359, 3518460432665023761, 4221022017138464037, 3662575723743024427, 3477928181730383165, 8326053215152641347, 2347524831325197663, 3606281037649024359, 3804439525390554513, 2827158533772678555, 2529921027091994043, 12730574260376704461, 8123392056830989815, 2433093970599089679, 3572504701619672597, 2428590447776765467, 8159421059742570035, 6033722241538856517, 2845173756905920109, 5831060455898748563, 3491440527080167071, 3399116846094620349, 2448857393718367951, 5833312573791672025, 2777620269367564005, 3534225135580747501, 2358785745328281359, 2331764396620781377, 2982534670830540643, 2872196591645890445, 2406074098910500763, 5790529304853223347, 4315600496054507455, 3673837651715430357, 2996045986436225001, 5858083599842285557, 2394815572553766919, 5806292522052098107, 2500650447067158605] ++ [3484687086184568935, 2894715621370763383, 2381305358431033487, 2428593258182219943, 5777019640052193465, 3905774063609190599, 2372298477436934361, 2426341877778487549, 2354284412855392561, 2372298983367514441, 8089618873353771385, 2523169882060888473, 2388061925663840681, 2358788571393169841, 2394817608453724623, 5921136270948702725, 3480185341906000407, 2381307084143335971, 3932797310344108597, 2433098823668865641, 6083266374288022151, 3885509883659557523, 3527473756335512237, 4423690187533195961, 2419588403296475855, 8848477051260508887, 2523171537538521891, 8103131528711379759, 3581517570469796663, 2365545757028916047, 5772519132635077507, 5840073324490398621, 6337721186677693393, 5790534047753837529, 2421841671441095705, 2757359877920922669, 2381309386223787069, 2347532457720159307, 5786030962264251507, 2338525499038637195, 3131159129229630617, 2493899857920269477, 5777024176662256841, 4504757453138435321, 3721131220261936411, 2406080214959660323, 5986441962985889081, 2489396903871257921, 4518268663541538131, 2338526496243850609, 3016318376765300093, 6015715772050709913, 2509663547596479909, 3534232617404341701, 2385814841571679713, 3527477424392773113]⟩
]

private lemma lowRangePockPools_ok :
    (lowRangePockPools.all verifyPocklingtonPoolCert) = true := by
  decide +kernel

private def lowMidRangePockPools : List PocklingtonPoolCert := [
  ⟨8698, 10089, 286,
    [2622242611839374267, 3601775625267581909, 5844568377134420979, 2399314808707224575, 3504948602908447777, 3277516873003701299, 12717061820922467405, 8659318651054986347, 2601977281907004529, 8082858113923552409, 6035972177686959281, 2354279611037914315, 2608733198354224359, 3518460432665023761, 4221022017138464037, 3662575723743024427, 3477928181730383165, 8326053215152641347, 2347524831325197663, 3606281037649024359, 3804439525390554513, 2827158533772678555, 2529921027091994043, 12730574260376704461, 8123392056830989815, 2433093970599089679, 3572504701619672597, 2428590447776765467, 8159421059742570035, 6033722241538856517, 2845173756905920109, 5831060455898748563, 3491440527080167071, 3399116846094620349, 2448857393718367951, 5833312573791672025, 2777620269367564005, 3534225135580747501, 2358785745328281359, 2331764396620781377, 2982534670830540643, 2872196591645890445, 2406074098910500763, 5790529304853223347, 4315600496054507455, 3673837651715430357, 2996045986436225001, 5858083599842285557, 2394815572553766919, 5806292522052098107, 2500650447067158605, 3484687086184568935, 2894715621370763383, 2381305358431033487, 2428593258182219943, 5777019640052193465, 3905774063609190599, 2372298477436934361, 2426341877778487549, 2354284412855392561, 2372298983367514441, 8089618873353771385, 2523169882060888473, 2388061925663840681, 2358788571393169841, 2394817608453724623, 5921136270948702725, 3480185341906000407, 2381307084143335971, 3932797310344108597, 2433098823668865641, 6083266374288022151, 3885509883659557523, 3527473756335512237, 4423690187533195961, 2419588403296475855, 8848477051260508887, 2523171537538521891, 8103131528711379759, 3581517570469796663] ++ [2365545757028916047, 5772519132635077507, 5840073324490398621, 6337721186677693393, 5790534047753837529, 2421841671441095705, 2757359877920922669, 2381309386223787069, 2347532457720159307, 5786030962264251507, 2338525499038637195, 3131159129229630617, 2493899857920269477, 5777024176662256841, 4504757453138435321, 3721131220261936411, 2406080214959660323, 5986441962985889081, 2489396903871257921, 4518268663541538131, 2338526496243850609, 3016318376765300093, 6015715772050709913, 2509663547596479909, 3534232617404341701, 2385814841571679713, 3527477424392773113, 3029829794314591755, 5786032920693841469, 3944060698930454093, 4007111239685381741, 2421844325978873481, 2475887624331730593, 2507412925348847297, 2939758514825076423, 2381312263836147421, 3050096921519333103, 3518471358981611265, 3473435612354453305, 5952667240789974859, 2394823715548569461, 6114797128294604689, 2453370788194820015, 2358795435256324065, 2966781556750557201, 13608787526455402525, 2662788683653718061, 3511717342257356877, 3083875463759929443, 3770674484310450281, 5797294498164514953, 4047646110247035051, 2980293076736811193, 2374559063458717893, 3775178599060742381, 5880611493582217467, 2399329067518927117, 12762112042824638785, 2651531205278966105, 3998107605576982945, 3115402104102724019, 3606294542079500737, 2527682525293978071]⟩,
  ⟨10090, 11704, 300,
    [2635756856080078561, 2489389901838817003, 6020212155902334729, 5799535988635866915, 2388059416925312861, 2460117191503386491, 2365541659432458133, 2685297335946450853, 4599327229906524089, 2374549108131370953, 8089617121014454241, 2388060044145203187, 3504952829708867583, 2804643310184699923, 2656024600585181257, 3849478612737857621, 5878350313816856689, 6270163584339941509, 8780920479558670491, 3586018386707224755, 3628802644076402881, 8130150548506941649, 2352032380852377829, 3493695109741680917, 4369645340327680307, 3642314206669969755, 12696801396268472705, 4383156551565973923, 5918884058827594155, 3871998157029906869, 2347529915101616621, 3518465896348391953, 2556947426876070433, 2354285520697956909, 3473430251799059025, 8179691990901070461, 2507408312617409161, 2946509387443477159, 12703558031597902513, 5846827693624269513, 3716625103771146965, 2475883734344932095, 8150419314898639653, 3507208134738582321, 3721129219065125697, 2872200912360971093, 2340776268793650065, 3559000191351397311, 8082866051520666583, 3493698305980636169, 2982539833389095979, 2462374145225399347, 2385813011602086981, 2678547159171996757, 2622252267709668481, 8139161870565383309, 2358791800559508643, 8416133453843274933, 5880607070556527841, 2473634098183413001, 2433101735714364705, 8089622961874804021, 8085119397440789823, 2462375339163917643, 5941406180629028201, 2347533729019469173, 4525024269269998997, 2610994479875497375, 2448865029912796595, 3727887444583652823, 3613045756897533429, 3171693070990450183, 2354289953255202341, 2617750600817581641, 2372304558135975503, 4558802297498115697, 3464427690757201557, 5810803234068766381, 3572514245042773701, 2394823037075332811] ++ [8190955834680549091, 3493701500798246653, 5806300150080216847, 2406082508714417993, 2374557492288692049, 3572515112599953275, 13595276213028134807, 8089625882463575995, 8091877888413671411, 2460126606068031515, 2385817283413680167, 2365551219980902451, 3239249642377715793, 3527480044199616613, 8461173573582856311, 2433105618848194721, 6157582570405765297, 2568213718682575043, 2354292908040134883, 2381314566260007151, 2358796645922775295, 5786036184879472915, 3568013473891492169, 3761668564752015765, 2561459341680714159, 8076117145319907765, 5844583624561402311, 2577222154782515677, 12885961753598108137, 2415092800087663093, 4074669358057792033, 9064658079425765987, 4011619331845399173, 2804654726476210833, 12717077798411051679, 2473640497180320485, 8530982245378040585, 2365554407052682031, 2374561683524559669, 2460130136675328849, 3034339158936265561, 3162692064820601731, 3527483712338666417, 3716634939248354245, 2426353826654331887, 3047850678143951877, 3176203482443293737, 2419598813748798529, 6202622689463247979, 3653585326243062909, 3360851470611391621, 3811211519582282913, 2509671321423848629, 2482649758084375755, 2685311810802558169, 3552254849912153333, 8832725481990399233, 3815715634279621907, 2588484856334001457, 2406089391446173007, 6083278527737898387, 3579277169241367965, 2372312668012553649, 5878365062773876185, 2914996688251528709, 2489406704513721895, 12782383695007065659, 6225142749192267347, 5777034758090663547, 2374565351243654787]⟩,
  ⟨11705, 13928, 319,
    [3581517570469796663, 2365545757028916047, 5772519132635077507, 5840073324490398621, 6337721186677693393, 5790534047753837529, 2421841671441095705, 2757359877920922669, 2381309386223787069, 2347532457720159307, 5786030962264251507, 2338525499038637195, 3131159129229630617, 2493899857920269477, 5777024176662256841, 4504757453138435321, 3721131220261936411, 2406080214959660323, 5986441962985889081, 2489396903871257921, 4518268663541538131, 2338526496243850609, 3016318376765300093, 6015715772050709913, 2509663547596479909, 3534232617404341701, 2385814841571679713, 3527477424392773113, 3029829794314591755, 5786032920693841469, 3944060698930454093, 4007111239685381741, 2421844325978873481, 2475887624331730593, 2507412925348847297, 2939758514825076423, 2381312263836147421, 3050096921519333103, 3518471358981611265, 3473435612354453305, 5952667240789974859, 2394823715548569461, 6114797128294604689, 2453370788194820015, 2358795435256324065, 2966781556750557201, 13608787526455402525, 2662788683653718061, 3511717342257356877, 3083875463759929443, 3770674484310450281, 5797294498164514953, 4047646110247035051, 2980293076736811193, 2374559063458717893, 3775178599060742381, 5880611493582217467, 2399329067518927117, 12762112042824638785, 2651531205278966105, 3998107605576982945, 3115402104102724019, 3606294542079500737, 2527682525293978071, 3493704696143815141, 2365553043427303921, 5779281747514761755, 2489402503574856241, 2358798261571822207, 3547748613560738439, 3696367461112488605, 2338532476415910625, 3525231130461872877, 3547749293217817383, 3151432550343516979, 3586030034645951301, 8103140495278220115, 2419597946058974051, 4101692604480234413, 2428605428896375743] ++ [3540994717289554889, 2824922470726509555, 3559009364751426571, 3491455473449968701, 2394829144397718605, 2831678386442871929, 2352045059894158463, 3788693461216273563, 2338534467207177391, 2617757738290390213, 5912140925835158733, 2354297340518737117, 3500463497425986807, 2388074468004340999, 3477945705508906279, 12897224454717580611, 2563715401731286413, 2399334059138098583, 8145927268979189151, 3653586812194792909, 3218989637948417505, 6054005748717069835, 2568219722932561461, 2428608239959811647, 2527687602033927769, 2365558049703995009, 2448874848176580251, 2678558532523271881, 3239256763171350229, 2617760117962843887, 2523184801736566553, 2872213874889467703, 3250516277805721427, 2338537456418432875, 2473645617130514303, 3504970086096316315, 2878969790214711233, 3455430670819796945, 2946524050969864175, 2568221725178472455, 2372315200741976083, 5885122937165195295, 2421854943050475569, 8118908557431416895, 3480201009675118685, 2757373656244693109, 3642331008587278525, 2399337623099025621, 5885123854950738157, 5846843369809258755, 4119713144874215713, 3518482740599859557, 3680612490261834101, 5806311591609379227, 8238255699912829375, 5772535006717815283, 2340792245358963219, 2406094740520708693, 3547757435073866349, 2399339762001652381, 2867714217766300381, 2473649457339837169, 4236808839776447271, 6035997019448027955, 6285946910426278741, 3581535360048704365, 3351851907811650427, 8105401367578028951, 2656045971829173161, 5840091165795560427, 2608758613674306557, 3777442811329391669, 8326078565169507393, 3491464441955626073, 3559018538968296567, 2489413706890095751, 5873868979275312301, 2737112027903044833, 3538752813682928873, 1995189503]⟩,
  ⟨13929, 17411, 343,
    [5779281747514761755, 2489402503574856241, 2358798261571822207, 3547748613560738439, 3696367461112488605, 2338532476415910625, 3525231130461872877, 3547749293217817383, 3151432550343516979, 3586030034645951301, 8103140495278220115, 2419597946058974051, 4101692604480234413, 2428605428896375743, 3540994717289554889, 2824922470726509555, 3559009364751426571, 3491455473449968701, 2394829144397718605, 2831678386442871929, 2352045059894158463, 3788693461216273563, 2338534467207177391, 2617757738290390213, 5912140925835158733, 2354297340518737117, 3500463497425986807, 2388074468004340999, 3477945705508906279, 12897224454717580611, 2563715401731286413, 2399334059138098583, 8145927268979189151, 3653586812194792909, 3218989637948417505, 6054005748717069835, 2568219722932561461, 2428608239959811647, 2527687602033927769, 2365558049703995009, 2448874848176580251, 2678558532523271881, 3239256763171350229, 2617760117962843887, 2523184801736566553, 2872213874889467703, 3250516277805721427, 2338537456418432875, 2473645617130514303, 3504970086096316315, 2878969790214711233, 3455430670819796945, 2946524050969864175, 2568221725178472455, 2372315200741976083, 5885122937165195295, 2421854943050475569, 8118908557431416895, 3480201009675118685, 2757373656244693109, 3642331008587278525, 2399337623099025621, 5885123854950738157, 5846843369809258755, 4119713144874215713, 3518482740599859557, 3680612490261834101, 5806311591609379227, 8238255699912829375, 5772535006717815283, 2340792245358963219, 2406094740520708693, 3547757435073866349, 2399339762001652381, 2867714217766300381, 2473649457339837169, 4236808839776447271, 6035997019448027955, 6285946910426278741, 3581535360048704365] ++ [3351851907811650427, 8105401367578028951, 2656045971829173161, 5840091165795560427, 2608758613674306557, 3777442811329391669, 8326078565169507393, 3491464441955626073, 3559018538968296567, 2489413706890095751, 5873868979275312301, 2737112027903044833, 3538752813682928873, 3586040713376967935, 5790553013201153339, 5777042317239921997, 4277343710008323429, 2462393249415572873, 8618813991577464225, 3574782640589647301, 2475904486378057217, 2779897504741993991, 2527696062490881561, 5797309443236703795, 2698833046056742487, 6373770496511323759, 5864863841415081605, 2448883575575293597, 5858108553635311269, 2980308512225373889, 2372322802896482003, 2556970413547335433, 6330987032287653671, 3441928024320913217, 8163952276228288337, 3446431830227300207, 8089643406169223041, 2340798636443840477, 12685567032134742009, 2419611827234418701, 3477957971869970473, 3493720673642885223, 2426367614566281337, 2399346179463458961, 13095395414770987177, 3615318336031437009, 6353507089613336805, 3721153237064888609, 3095153042664993091, 8274292837743079777, 5790557754912682385, 3714398395417506207, 6076536528585372099, 2385836797299274203, 3027599916101546495, 12883727993740735017, 2574988522705662557, 3034355830668145275, 2421866444548223661, 6810624401719177931, 5968451384431620817, 3808975490872783609, 2433126001965544235, 2658306146806543169, 5833344012787659635, 3525249375534855043, 8096403135019103161, 2381335285088400331, 6076538908062790635, 5948186619486155777, 2527702831133897797, 5813078845180621923, 12690075579231515757, 3491473409101280395, 2347559156056863895, 2752883251496629423, 5817582961117902025, 3628833773462500593, 2399351169435317533, 3158207766912054579] ++ [4419215757726725441, 9170513493987439973, 2489423506900268401, 2473660975873275265, 2509689979142419855, 2365574894015231427, 3525251909574997469, 3653604645272827399, 3748180401076844081, 2462402801307498043, 2766395802114602575, 817641049]⟩,
  ⟨17412, 22287, 373,
    [8967840686321970061, 3601801808726207385, 2388081991348923325, 2939773023752563705, 2352053512146529315, 8136927285315644473, 5813069981730745431, 3763932279000542313, 12838685596887297153, 3378874742555290771, 3863011926623923383, 6303962958288137443, 8569273665531423983, 3237011964433804551, 2556968498523549001, 2399342614641651041, 3511731876871810417, 3541005377106357661, 2419609225943330217, 3484710794340085215, 5918906418447789571, 3525243293880561165, 2388084499579940397, 4200783504976653881, 3777445242361622107, 2563725238130191999, 2482660547798249111, 2529948377450032803, 3477956220064378545, 2824934350735027917, 3507229926068334341, 12762127289206714123, 5772540780075560745, 4311122769040650061, 6290454935218433879, 3480208843950272381, 3455439442217807825, 3804468532259598325, 2352057740740538369, 3534252760794148899, 3525245828073795673, 8123421124932153457, 5772542222275457149, 5959441709884256419, 3538757084461674687, 2473655856280645855, 5912154430113591561, 2415109464876396839, 3547764899863343435, 3527498908904468863, 3541009767337832857, 2523196405687529897, 3104160861247517127, 3547765578303025645, 8190976974660055573, 2635787059931656793, 2385837407061422699, 2358816024152519309, 2527701138885325491, 8375625281817555663, 3721155238532756201, 2372327364380865287, 3504982764833485621, 2800169637950796635, 2696586915979998073, 3831494253468201889, 3372127169850127297, 2804673752909755347, 3473458392923911153, 2556976160781906999, 2473659695728178261, 2374580547640636521, 2608767858714096769, 5907654635160876177, 6454842092699268253, 6398547209120658619, 3471207623842084065, 2421869099133711639, 3002833545267524909, 5844604970444535099] ++ [8145944534943282513, 8091901392060691823, 3579294632599369085, 3973359660120159629, 3412661729859220925, 2737121897389241813, 3977863775388448239, 5783807406382528017, 3016345478335051319, 3831497096489088589, 3511741565966235219, 2529956925751440993, 2507439063715034733, 2831698443328304825, 4446239003978249933, 3741425765403866851, 3471209891053188855, 3527505195381307205, 2394850181505628001, 2752886661039011753, 2574994681927317489, 3964355287123769355, 12687827902599018549, 2406110030627354699, 6027004251363096677, 2577246999248910449, 8139192786034112655, 3547773042982926533, 3568039302368868559, 3216758584414320865, 2354319503271934209, 2365578535916812579, 8704395054647359785, 3716658544369744189, 6454847358370068813, 2793420904291121533, 6110322090033559947, 2419622238241962389, 3579299228560931233, 3230270308645353907, 2460154850526378431, 2509694643181205995, 8265295121502452245, 3480220595200473639, 8420669523596950091, 3714408144731126363, 3646854356490009253, 2588508572889135821, 2872235479090346721, 2399357586129042173, 3507243223294950171, 3885545695191776045, 3626588880545528665, 2678581279270910833, 12825191299250666369, 2696595858239798175, 2381343918126283687, 3998136408101632977, 8076146007330798563, 3493733455197649933, 3552280516850105411, 3176230042256292955, 3626590160107093105, 8420672194858990773, 2352071826121440465, 2460158381427801329, 2394856288839023897, 2725870966714154273, 3775209978366541119, 3680634489018269061, 2710108924135357867, 6506643495951547841, 3297828941910523343, 8443191645057596937, 2577253207358324253, 3885548951444930089, 5858125664842694195, 3464462740105739863, 5952701670069386887, 2388102685283598009] ++ [2421879716057464515, 3890053272096227017, 5873888976793517793, 6589961420539707119, 2385851434432478989, 4067946076384804673, 2575002896182820729, 2489434707662749585, 2743888250377355199, 3919327846233554909, 8105423734243082219, 3230277361069735963, 3547781186245640235, 3574802990238023749, 3741436547046326449, 4045429976708432145, 8116684279501308213, 6493137017561694611, 2757401212686188989, 3568049301479506407, 3811243783127581171, 5986482575137587753, 3041128573235905091, 2473675054553776725, 2347574411762877025, 8150462616719606405, 1053573783]⟩,
  ⟨22288, 29865, 406,
    [3714408144731126363, 3646854356490009253, 2588508572889135821, 2872235479090346721, 2399357586129042173, 3507243223294950171, 3885545695191776045, 3626588880545528665, 2678581279270910833, 12825191299250666369, 2696595858239798175, 2381343918126283687, 3998136408101632977, 8076146007330798563, 3493733455197649933, 3552280516850105411, 3176230042256292955, 3626590160107093105, 8420672194858990773, 2352071826121440465, 2460158381427801329, 2394856288839023897, 2725870966714154273, 3775209978366541119, 3680634489018269061, 2710108924135357867, 6506643495951547841, 3297828941910523343, 8443191645057596937, 2577253207358324253, 3885548951444930089, 5858125664842694195, 3464462740105739863, 5952701670069386887, 2388102685283598009, 2421879716057464515, 3890053272096227017, 5873888976793517793, 6589961420539707119, 2385851434432478989, 4067946076384804673, 2575002896182820729, 2489434707662749585, 2743888250377355199, 3919327846233554909, 8105423734243082219, 3230277361069735963, 3547781186245640235, 3574802990238023749, 3741436547046326449, 4045429976708432145, 8116684279501308213, 6493137017561694611, 2757401212686188989, 3568049301479506407, 3811243783127581171, 5986482575137587753, 3041128573235905091, 2473675054553776725, 2347574411762877025, 8150462616719606405, 2421884140317852311, 5783821424943973085, 5844620218819953415, 8339614522930905895, 2453410171410203497, 3946353567158518693, 13072898341026415541, 5968470040693720015, 3808994192180659193, 8889054708233946135, 2595274348971181115, 8139205885671785603, 2635807192325571749, 3930592162475689149, 3559045296562128073, 3016361738774004987, 2779922818710914321, 5810845496566891819, 6596723734903801153] ++ [12723871130801947987, 4126499571820676471, 4574607940845847951, 8238286417543054791, 3682895522988049909, 2421887679124489729, 2381355430674449929, 2980334239094162983, 2394866468470408761, 2415132795088422521, 2354334278503646849, 5797336347166131881, 5981984130565162697, 13534520816044361445, 3838270947099690757, 5790581463006856995, 2388112090680543033, 6015761745175136081, 2374601507639936881, 5887409267182684035, 2453414671831287705, 2493947197315631025, 2388112717731088331, 2399371845655349217, 3953113769169405953, 2385861193534556185, 3980135718332418109, 6635007836115716205, 3552294063263467671, 2656078029478709433, 2406128379035928823, 2428646627330509087, 2419639590028855621, 2448913031232768361, 2811453066731866483, 3273072200338655669, 3480238222117980641, 12876998972644018757, 2561504189368519275, 8130205180425947777, 2460173679086815921, 3568059299062893295, 4180548951189244683, 8522019069314222885, 2523224589759433545, 2507462130288839543, 2710124342881831853, 2428649436261665727, 3399175232872008665, 3300096066112474079, 3980139695813970921, 6060802792292633601, 2915038512471624717, 12714871353178344475, 3511765789730688085, 2421894758335794279, 12730634467238759565, 12728382976901795021, 2732643724273405159, 2462427875175058693, 6691307986754489639, 2577269769030094127, 2448917394938940737, 3493752628011879787, 2678601181446819213, 3606342928135638449, 3559055236285091279, 3538789406272671225, 2757414991119535695, 8105439711821844071, 6236445969232973445, 3500509264335359637, 2388120242612358831, 3568063464887045837, 3340631864377626345, 3446466636593516297, 3525279783959940909, 5824367634132782965, 3534287292495318917, 2482696960017715127] ++ [3541043001311383503, 2372359295238688809, 3613101067590193221, 5779332668660666451, 13365646438555734147, 3511770635551133857, 3083928884539576533, 2955576476724646167, 5853643197176893767, 4194066907892306319, 8193263512406741433, 2557008724775162335, 2520980133854335479, 3538793675097920021, 6279234074125292059, 4200823129984225831, 2500714347564388973, 2656088715113026195, 2426405297266119333, 6758868165939974855, 2766427421335114459, 5806357358813926173, 2415146959630521157, 3646881612531258211, 3579327721118126979, 5817616874068530079, 2651586585682531305, 6695819101263909877, 3761724021332005901, 12708124715475817491, 3838285421196104757, 2588536602640536649, 8076172807974966357, 5918948784284652657, 5813114305744491665, 3525285865562854579, 2347594752180638953, 3421703460917368103, 12883766433159599417, 6488655066960254289, 2779940900662171001, 6279238001120007575, 4284143596984882649]⟩
]

private lemma lowMidRangePockPools_ok :
    (lowMidRangePockPools.all verifyPocklingtonPoolCert) = true := by
  decide +kernel

private def highMidRangePockPools : List PocklingtonPoolCert := [
  ⟨29866, 41812, 452,
    [8193263512406741433, 2557008724775162335, 2520980133854335479, 3538793675097920021, 6279234074125292059, 4200823129984225831, 2500714347564388973, 2656088715113026195, 2426405297266119333, 6758868165939974855, 2766427421335114459, 5806357358813926173, 2415146959630521157, 3646881612531258211, 3579327721118126979, 5817616874068530079, 2651586585682531305, 6695819101263909877, 3761724021332005901, 12708124715475817491, 3838285421196104757, 2588536602640536649, 8076172807974966357, 5918948784284652657, 5813114305744491665, 3525285865562854579, 2347594752180638953, 3421703460917368103, 12883766433159599417, 6488655066960254289, 2779940900662171001, 6279238001120007575, 4284143596984882649, 2523236193948947949, 3559064409085859349, 2602049575326602815, 2872265725940356721, 2520985056371824265, 2354352006967875227, 6020282352849409713, 8218039073891964659, 3547806295387297537, 3142482379875309323, 2475949884061800227, 12944567304490604383, 2879022256813791085, 2460187801060399009, 3151490610039642065, 2475951181056989275, 3219045368637708459, 3538800993860606141, 5846896043340093653, 3493765410054232343, 2448930485218597189, 2563772447474866525, 8285595860168104315, 3505025027566492057, 6304012333155113395, 2752924173820254697, 12687865011114367477, 3606356431244384781, 4324680632947726871, 5873918972864518697, 3491515259259476571, 2394888864265951913, 8197777204874336997, 3034400292186905339, 3518537372624247553, 2651594496457071391, 6459388470492945225, 5948230024236915619, 3041156620133620681, 2475955072275864555, 2453437177447341065, 3714445194156596265, 2507480579159383111, 2415156958618999889, 6790404073932479607, 2737164669087931529, 3721201272484551889] ++ [2658351853643521245, 5844648882883812633, 2509733512908922177, 2462445785323953499, 9193075514656709991, 5806368800584785301, 12687869134285069741, 12775689627743051261, 6047311896136932877, 3104209582774050343, 3613116366152031789, 3944131043191971385, 2482713144495201897, 3872073817230433925, 3964397712778223269, 4142290043937251003, 13403943013415411473, 2575037794671157045, 2710145929683164999, 2419663882337673059, 12701381994997374873, 2561527588463075261, 3518542837021695975, 6830940490358874147, 2530003078603890743, 2385888027699077235, 2608816380896895133, 3957644726947832013, 8096452921943941365, 3083946691575177487, 2973608631690617145, 2561529538424365403, 2509738177204085137, 2946587590684598729, 3586098952488116705, 6596755474680668705, 5912208442713203259, 3473509313321656907, 2831746581246272083, 3095207236550812301, 6857964768312189595, 2779955365728248485, 2421919532802925289, 3709949384909415233, 3507287547360600941, 3777503586026283895, 12762185229067379649, 3464503969654268905, 8179772813631841283, 5864922708192814101, 13072934109433848899, 3340655547385144423, 3273101715491284115, 8118975043506824385, 3480267598924113115, 2845260164483540217, 4369728732209636625, 2453447304992810297, 3653656657771390295, 2793469258442761585, 4155808221573178765, 2577296681879758241, 2563786217172526533, 5783859977908413951, 3919370006005835305, 12696885816903099995, 3676175935220246141, 2948844672490170005, 3653658143078246069, 3511794858629818061, 2980370256667895523, 2493981625572157187, 3642399617767991071, 4450795852868118321, 3507291981090154321, 2365629526552897409, 2388147833406252993, 8112223251590309861, 3491530205707921453, 5824394950118500429] ++ [3748235590709831779, 3534314918485715057, 5813136466461878469, 2394904469996071137, 2399408208991774977, 2867782800193644841, 2453451805848004965, 3804531823221172593, 2696646529347512755, 3394704515314510273, 3613129311238515173, 2448949031727819271, 3327151095749044797, 3572597533200116341, 3527561786112633489, 8091960146437892809, 5982023917959932677, 3041173449552456465, 8085205158778399545, 4031965624108608345, 2622339164029610889, 2588562474761743293, 3804534460494146529, 2557037458669988863, 2617836259791629361, 3421728999309864031, 2453455181846965363, 5982025577064066191, 3547830046041599127, 2933088877817392297, 3428485119570898165, 2482729326609198373, 6691343334375714105, 2500744068953042273, 3628896033886203289, 2557039373646065089, 2428686887475768783, 8123488952268910071, 3478026313150525051, 2685392865425387145, 3534321823939587773, 2421932802028891899, 3944149555620376343, 2433192007840853807, 5777114885058752333, 2374645521905381241, 2793480417734061967, 2561545138071695279, 2365638631163719627, 8531066563988320211, 3775265495685296113, 3696452647825207311, 6439145061803126815, 3527568073704108131, 2651618229635805349, 2388157866233852099, 3662676786522910969, 5799635048027418961, 3016410521433567583, 2493993101966471529, 3831562491650142637, 6448153909741253067, 3615389976306151905, 6731880986946335249, 2611087594030395941, 2617843397595263615]⟩,
  ⟨41813, 62301, 510,
    [5831169420556532143, 6252256087849073079, 4086024735413270997, 3849585919021840887, 6799443742838520325, 2523275982671215125, 3714478343000980057, 2381412980896332389, 5887465445467126419, 2374658096797350565, 8116747673665305337, 5878458762844732183, 4304450820571429685, 3547846332489431893, 3507314141837425547, 2966882401293990835, 2656134130310609897, 8814806647173839855, 2703422134721215495, 3360948056119082057, 3250609968860920961, 8585124190710168795, 2482746858695064859, 2460228989512613171, 3572618357469117785, 2737200856450235791, 5853692056054824381, 3872108495533538817, 6351340115566296619, 3572619222638165557, 3478043837463821921, 2827273871627681401, 2381417585022631581, 3176303082924179129, 3552353952959069937, 8137018510356545329, 2507519018940530493, 2568317794708651873, 6076622187600314253, 5817665320652668853, 2989405037966688259, 3331678687848071183, 5786140638741561377, 2399433873677385799, 2543549267646382221, 2374664384686096555, 3815816385631387837, 3727996253040312523, 2710182934816260341, 2462485188023976241, 4392277964032344415, 2394931613783064987, 3586133895929430447, 2752968505657950771, 3626666953968222793, 8103245120722469499, 5810913116634776211, 3930660546985886389, 2419702924855509753, 2388177932292227867, 12859047143274218293, 3673955782897730369, 3491560098763670355, 3507323007425348519, 2372416057595167673, 12757716881746723805, 2385927061516878847, 3484805627100038203, 5878469172527400037, 6563016728205624547, 2453482189244630281, 12771229227636524367, 2611108544902366557, 2656144816228566407, 3642433220479059369, 5783895023551284693, 3500570287276328427, 4426060114034984495, 2521037558617245249, 2476001767156647523] ++ [3541103201728366215, 3230354936994498215, 2719196448549013175, 4047758424606017233, 2879074724331423471, 3680715715693545305, 3493816537044518789, 2358909688679794635, 3534349449288779779, 8082985107915048991, 2489514517335410743, 3034450312336017489, 2365665947338705041, 2543558330300008655, 2448982849592002795, 4446329404615067901, 2428716850007017745, 2419709864212990277, 3471300600748345681, 2421961999122205077, 2563825559864117689, 2428717785252923887, 2374674865239919129, 3775294460376418881, 6304065823511972447, 2527797597705112185, 2608862594798488243, 3673963985219390145, 3216848924758018801, 3421763049799060257, 2752978736519613329, 3581641162245835683, 2482763044731784111, 3662706325144243161, 3615418631883361291, 4180620531100584989, 3083994176489294907, 3775296876463295599, 3856361830735973529, 2982663734651292843, 5817679855476313321, 3730261659284704525, 2489520116845546817, 6331090727831113073, 2543563769797971345, 2394945186626309593, 3538859543134244343, 3237118522387893781, 5799667003117309521, 3568133455928921717, 4221155772540948145, 2385939257900699347, 2500781220201533219, 3856364863448977241, 2482767089275015025, 6432424081900736409, 5846956241663070125, 2602112830537502665, 2800271454702964729, 6630583092315459619, 4108567369798160439, 2394947900519780431, 2854315234238435467, 3000682256315224219, 5982065364573655225, 4453093419580166341, 2980416564810256643, 8105513207391359271, 2462503098155569511, 3518597467747422651, 2448992668066025945, 3984720235200287213, 8265391715427062259, 12696934058183922209, 2433230833538863733, 2473763368408486561, 2419720276572148409, 5772650455738651351, 6353614910749184785, 2421972616218972989] ++ [2568339810293158741, 2460253702638572467, 3016448463569458135, 3579398494939812847, 6286062247740740609, 8218106590811427939, 2509794148906472557, 2476017332440568991, 2955650821318808757, 3741529257771570401, 2527809441072190777, 3484824593518859613, 4257191991071511945, 2421975270545986971, 5810934248105612721, 8170820762603918895, 3730272010308458045, 3601919627741664961, 2635897799108237051, 3453301328991000357, 6067640972955391817, 2557085346973915015, 6675627334841440165, 3586158162111928269, 3615431766732216311, 6373886675164895243, 2793525048891971631, 3351971609349232705, 3527612089345284207, 3646957641890306179, 5968563327405955249, 2588612064557963491, 2426482503878744313, 3615432960002791693, 5813189655573862697, 4149109661826324797, 8193342163008133447, 2453504694097844563, 2622389852690487697, 2523310797551868363, 8994983616686365157, 2602124126355495439, 2399462391940946507, 3480326354373483095, 8197847092682332789, 2588614220515678859, 3896909998284118771, 2894859382086212375, 12877088136426724177, 12775757359319653261, 3518608394260093863, 5779415750745562105, 2948903531023473681, 4142357827287292981, 2595371484235734167, 3673983672040332451, 8092014983952243899, 2831810765885578457, 2527817902652693745, 3626696391615880449, 4025265001403817261, 6752195013828713789, 2372444436588436895, 2449005759296740777, 2996193423537249777, 6499994053125643811, 2482783271415225901, 2523315771398200913, 3815849062044048991, 2530071454856552071, 4045532911426641569, 2563849165554360111, 8089766070201392963, 2500799052901031789, 12723970293420564361, 4311246317841850275, 3910426054872571841, 2732734880702832607, 3464569940139614197, 3230383146792165409] ++ [3547887048592236661, 2915131456477765785, 2449009031648682155, 3574909162606600415, 2563851131293049075, 5979831604274307345, 2365693263103697205, 2543585518615830919, 3710018344595005933, 12877095566553948691, 5783926566104638089, 4169386229511266985, 3372249188557169339, 3919436758401721041, 5817704078553948929]⟩,
  ⟨62302, 96568, 578,
    [5824487825289297081, 2428773963309825267, 3680774943472401729, 8184374647975624025, 3946487467147050347, 5934827243911298461, 5779453271515905557, 2804825966607384101, 2575142497240792669, 6506785015132896889, 2500833232274898573, 3680776636057566897, 3030006540732776155, 3696539646551178983, 6020397397642624861, 5847008915010928531, 3804626761369829305, 3953245752789876723, 6533808373590442003, 8116823745931034665, 3230418407957250103, 3674023048291074173, 2617929056724500625, 13187877742227800275, 5844758661674877185, 3628988126038114585, 5813233979393622395, 2482822383844770199, 5817737991545471451, 2825096709149082189, 2635945620435419785, 3628989423836512927, 2685485498467402429, 2509845456879928071, 2374737743063597903, 3525407499332404071, 2415270277095932799, 6121732916095271837, 3730321694365893557, 8981518988831146963, 3162868562450498561, 3500638938054050901, 3250689245943481497, 3809135778761852091, 3568193448070923505, 3957755082696344897, 3910467389093102929, 3838409898839557487, 5799727716037346709, 3872187307891410343, 4092863792463267291, 2372489035271947795, 4108626846444471873, 3716813945764628113, 5948347637866219169, 3124590817435764403, 3770857698764310237, 2509850121063941933, 3511901441858258803, 5853773489825433569, 12836604909109692433, 2872391025087006777, 2476074403973351553, 2744038616108681359, 2921931104160893089, 8227171514523633885, 3581708576019499245, 3484881493246658821, 2449053759410850131, 2678737659027573113, 8555935532932450817, 5968617744481176101, 2939947123759958603, 5907819364175628891, 2473824802971110005, 2543630829050186427, 2386005126304025289, 8292476191678712585, 6036172984323722067, 6202806471961136007] ++ [3710064318680976313, 13032515832410065897, 3507402789970299947, 4025316850260560973, 3586216403221662817, 3084065404466547945, 2386007565299141937, 8152866974065282367, 2449058123201957211, 12836610793302445415, 3777620270824344979, 2845375371734207937, 3741591783511215577, 6488787624852770289, 2428792689225158155, 3980282872778247713, 2489591525119675975, 2523368822757707389, 4032074930050092697, 6184795680717197015, 5817752525705367285, 5907824819047812919, 2372499171580366693, 3716823780412936061, 8569452516299558813, 2543636266497658803, 3984788430890258385, 12724023687968509973, 5921336863973757007, 8170884980083576965, 2388263213198004395, 2399522281217642689, 3277724440502522111, 8105583507481088279, 3831667693366595929, 3930746927334084989, 3856437636602057109, 2793588279376925105, 3642517229810799075, 8936498763630694971, 5783979136342872665, 3084071339904258691, 2509862560055218855, 2858891839861478121, 2395021189707518717, 2507611277276009249, 2915187221535707979, 6047441260521509749, 4385613436090110997, 3361044641095144499, 4552246872720069721, 2557152391304893569, 2800346874226988181, 3552448063343482027, 2575167133162198213, 2635965754180949217, 2372505253851747559, 2419793152433771769, 6191557995076572447, 6756759945983350071, 6110493502477227367, 4248255194393793937, 4559003713913804213, 5986645030113957313, 2753060581258089979, 2608945779919083057, 2577420891475203741, 6601387304675497661, 2453572212334843617, 2719284718332598025, 2980493746117072657, 2996256611259176791, 2426551439160301473, 2872408308003952561, 2449070123248834603, 2624710920946636885, 2482848005546105065, 5833526359831140677, 12715026796926785879, 4155935833899981201] ++ [2946719557326002601, 3606497091745274353, 3230446617113713163, 8272226485797706275, 4020828610680904255, 8333025390786566745, 2395029333128043127, 8596486483594238605, 4248261215160425205, 2732799993103309591, 2460332550445128497, 5966385014181256069, 3559211193898687405, 3266477432787753933, 3518679415850327089, 2766578492768050273, 3804658405018492057, 2617959988282580149, 3063816455880236231, 3581731048231066967, 5986653489620376969, 3372314265889070533, 5880819413008309771, 3601998173393706557, 3764127820086566477, 8738353685782650459, 2858904492481764973, 2415300273068367521, 2989509320019599057, 3151638984453840625, 5833532647963156225, 2482854748262555435, 12742055094700531571, 2462589065343852451, 2915201162892074965, 2827381253755166749, 5786246397884686419, 6425757845599084667, 3662799612873072825, 8076327427080773881, 2386029521188741417, 2563921947648123233, 2419807033553117571, 5813269438638383541, 12951475045581775333, 2523390375022617079, 9004070796937978539, 5831284971497382593, 2780096404120724185, 3626773185373725437, 4203234186964034339, 2726053594927522619, 4187471854694097769, 2948982008393294717, 3680817248463020997, 6191574272656598011, 6677963145393005569, 8619014789659419707, 2804867825328251987, 6069977813105828977, 3714595337061328047, 3788904876637742291, 2777847018611860769, 2406300392152687941, 3041308068545881477, 3946532100368033189, 3755129220177913361, 2663006524681283129, 8461391165083936355, 2622474334277789313, 2921963992635991693, 2395042904953644747, 3647043713992287977, 6027196391228761887, 6459542170158557011, 8092097241302230921, 2386036839552968645, 3662807385877309407, 4295563443105490945, 13034798648097826877] ++ [5840298355819604049, 3104361839383079033, 8096602283794294973, 2489620928090925285, 2462599811585861993, 12782598520659831189, 4480212840368892345, 8328539305491098129, 2699039900107074161, 3041313677958245001, 2982766985870633657, 4484717573181860555, 3511940199573940971, 12805118065868335879, 5982164835924503345, 3761890391205669723, 3304775288045759361, 3505185625614379953, 3115624446775061471, 3030056250656484363, 2386041719458425897, 3559229542102789201, 12796112722071448687, 2685531815410461917, 3851964402632551711, 3541216071048817981, 3493928377999224149, 8137140144396627321, 2482870932465315313, 3910512168239164923, 3527706407350365729, 5824542458962046567, 2980519472195235491, 8389342753795665601, 5779506872762298069, 3455649928938057519, 2608973507979964267, 3572744154722922419, 12688029938861010921, 2449096306171637783, 6252386268335632415, 6610422850918346855, 3219212563154530477, 6178077604216893651, 3626788544548499689, 2449097396222488853, 2419824386665935137, 2381544200885039507, 3331803893917348333]⟩
]

private lemma highMidRangePockPools_ok :
    (highMidRangePockPools.all verifyPocklingtonPoolCert) = true := by
  decide +kernel

private def highRangePockPools : List PocklingtonPoolCert := [
  ⟨96569, 155476, 662,
    [8076414013701173167, 2753159477427777513, 4228088570106949657, 3957873048786120809, 13426691393140895903, 8375904625724043457, 2494203975970926869, 3027880730216968561, 2973837851965075865, 8285833758286098915, 3856543765413835275, 3710177336101253735, 2719385598188925621, 3804753340407296745, 2595537055294763791, 8116950535531475769, 2678854232422298513, 3629113942524375997, 8265570042425717789, 2602293562507605037, 3761971265806873729, 2611301758497273095, 3647129784947127601, 4045698497195619661, 3075172933433111905, 6178153264667506057, 3217036552594339247, 3696670144679196133, 2744158909294786037, 3277835637896328737, 2602295821991228967, 2494209714088130139, 3372411881947215531, 3683160479562544869, 2955829252729943801, 3721441446536754961, 2564016367407019851, 2710383381250914129, 3525535214148597645, 2696873063937816481, 4480298541462140869, 4020931483258927055, 3676406377958684673, 3635874702378743935, 3944371689179396377, 6144380278653401389, 2521234440017230161, 3653889968500980079, 2422155762148391357, 6304259209304029761, 2460437286946683521, 2462689361415453403, 3539049827036642035, 2609056692868823845, 5797605384464972617, 13440214054596328299, 6034044562033163145, 3642633443899423681, 2507726594873572353, 12998862012604038165, 2482957243414559837, 3030144624084991097, 6696074841278463121, 2949080106813701273, 3219296161176566985, 2557267324400647435, 3849800529181752621, 3602102903175986519, 8130472877118275065, 2428916281506086431, 3680917090646441615, 2699132834391342803, 4135781416447590207, 3541306368428162901, 2710392633198198681, 6405596487355285453, 4268638593281769505, 6117366411841323091, 13392931712918700125, 8137231368801042563] ++ [3163005838773010665, 3728207711809913105, 6709590690558722347, 3748474012844769597, 4194330539259674965, 2500977380112023933, 2530250940969992633, 4514086877270458869, 2568531949934428709, 2494222624832176701, 2710395717405196929, 2766690917836210857, 5811124429750878921, 3512037094015714059, 6115117704571339555, 3606612996823794473, 4356462745682264957, 3838548848717677515, 2777951394247033851, 3300369122784003109, 8720451644467528823, 6252479254002746525, 2624830037893137641, 5784105305019598101, 2827492613555569989, 8227308824463492509, 2766694431847171551, 2879284595863143951, 3714702582717695529, 3131486541873759845, 5840401951120770695, 8116971664354657957, 8463749352019805903, 3478264632295900989, 6326791637317797733, 6284007741329852317, 3271099951612250113, 3559330456404838443, 3973661931411949661, 4369978904703486115, 8686679585682966771, 2726165736913193239, 2568539955703138653, 2388396151265905049, 2419921554819074481, 2609072867969944033, 5952995746980383233, 4392498715419298333, 3365678569582578369, 3831801326226197243, 2595563546591709977, 5833652116560104325, 3586356179698011105, 2737427862284225565, 3642651646583196761, 3467011405882149989, 3980422072536222875, 2473968151706815709, 4221365125122968843, 2922076761517542721, 2696896909012192625, 2433436614077533619, 6338057851936001501, 2530264616042581523, 3453502651554942537, 2543775827354275425, 3890352657766633159, 2868035696447016761, 2588812579327266637, 3527813299154276189, 5772858263294267307, 3203554933432209421, 5874189770944237665, 8475018658363822207, 3041425862285938851, 13188035874601652409, 2395159625887207665, 3534570451228774671, 6054334685397733711, 2658620718683869549] ++ [2453707244813767053, 2406419654830805477, 4068248140756898307, 2973873508728525357, 2568549963267920455, 3789025685588497087, 2419931965546648387, 2800486400330126165, 3478278652060062607, 9211361311790027843, 2845523496118080605, 2699156817453601973, 4403769302333084885, 5885453820124026109, 3539079101486552341, 2494244142662899139, 2500999670908409315, 3219324026900796929, 6020563140382905917, 2915331283521721945, 5797635279241434743, 8880349316270872213, 5831412688565917353, 2651871392287250165, 3406224879691061101, 8896112955513198487, 3464771975687002039, 2507757347501594567, 3579614488707815489, 3559348805283174513, 12708411585107679469, 2780226593337202951, 4565904102882367851, 8150769999854000577, 8902871445988006475, 2476235241605651139, 8112490227261856473, 2564055709431192305, 3964675408934034241, 8450260920760097655, 12742191675290246049, 5853936353906875361, 3683201506006096945, 2501007103501360249, 2859043675389648101, 2428949988155153691, 3629159340364881195, 2482993656382709079, 3647174254254710173, 8490795690302463407, 3239598574189501879, 2577569944168128003, 3176548763239276091, 8184551634981707345, 2868052842017283737, 4608694218617347817, 2449218488935735081, 5948515656720015187, 2845535840112041889, 5921494471443046355, 3124759430571057161, 12884060113701003355, 3527832162677383283, 5844934309685584049, 3586379473285374213, 2710429637961146693, 8103490243356615017, 8117001248441196943, 13208320927845933527, 3575121505224581625, 2543797577772261911, 5874209767622009469, 2575323160854225587, 6047598654283145937, 2521280377525723925, 3237352950292898611, 3676454457450521473, 3534591169894114267, 6002563903948415991, 2507771185247118383] ++ [8123760256161768609, 5784140352046589165, 2618109891283608837, 5811162465161274725, 2530290257258440073, 2879319571686057397, 4606450415221171755, 2703679873289119341, 2588838452407920321, 2530291967023474401, 2415450253451159343, 2543803015668524865, 3518832385142908771, 8137273940830414721, 4385776034958370707, 3365710899827795987, 5833683555819284547, 3615661014066227309, 2483005793936697495, 5806662473386649773, 2473998869578213585, 2476250806810405087, 2832035409042434307, 4153842260815735127, 6488958847802501517, 8643931467205667279, 3831835446779144673, 2507777335399115275, 3494065783382567489, 4392534320824543873, 3192325097988123321, 3572879497708792547, 2915354519875185407, 3755276065115564969, 2530297094699576249, 2494268530822573041, 2820779683035311119, 2766736590332324931, 3518837849125121103, 3068478512941591697, 8754273265865026839, 13170052916224290089, 2489766544991415671, 2602356821162552737, 3340947630324018693, 3505329317470367297, 8254375468631158463, 5813424572911152845, 5880978670400401123, 2726207389103386395, 3748524788901310289, 8373721983507328937, 12859307427108319193, 6317829277383225355, 3176568683338494035, 8218348526262644837, 2564079314607632503, 13568625399231770849, 2510036695259115775, 3696735394517053745, 8292658950878097741, 2399699096147685781, 3872376457902518715, 6169212654402236901, 3505333543550415421, 6351608636850926171, 8092250005437772415, 3919665122230760089, 3696737206217831125, 2663161736231482135, 3811579864531956647, 3647198641149801429, 2793766813106533377, 6461948992615183439, 3606667009061123179, 3764293099394004119, 2568587991921816745, 5858467889116706129, 2996430376251782533, 2766747130389165457] ++ [2564085216638760417, 2696941619584005635, 2656409292357596711, 3579647576183240249, 2474014228105492115, 2780259140266981091, 2449244671958152961, 3728267248616699665, 3680979702085154657, 2624885949495343029, 2602368114912753641]⟩,
  ⟨155477, 259646, 762,
    [6489119025572215601, 3872527778138422125, 8475206769299028897, 2825441225521626035, 2595757816292965349, 2530456068649516057, 3500982191864020131, 12791908772811242709, 4257587857181244767, 2453896292045553061, 2854716830802378163, 2656558893761953251, 4525553022734827091, 3804977494929309393, 3115927078183501569, 2575495613607968665, 3559532285537419179, 3741928130579136451, 3748683736286625779, 3958101368819810345, 2528208804257333347, 2893000760790745265, 2703849679452766433, 3266799830362358009, 3838757274871267669, 6023003163086684529, 2602519478167011745, 6279709072707944919, 2800678720393052715, 5773054526017634939, 3539269386064757407, 2697096616244806357, 3064140191996183349, 6486876501596046181, 2429133504846889959, 3683386120275362833, 2521457571169436727, 6732323714311259281, 3615832950980347097, 13372881886536664299, 2793926748362114389, 8353620617557050783, 5874389743843542509, 2791676024650073713, 6068045344254854881, 8382895870412982081, 3897310977141901225, 3266807157523089339, 3606829049826379743, 3473972963569436661, 3505498367862376481, 3041627795749210193, 3717168022031829149, 8463962201187551395, 4385952774162352329, 13231022922819569961, 3539276704794937671, 5797832570393463205, 3446953925645044283, 4277868280243161701, 2652069176809491113, 4552588845294947147, 3931092449280527263, 3573056487072598985, 8119440446262217737, 2494444975582743585, 3973877840182381777, 3764460706004339937, 4329662828505861413, 8423435267731754347, 3660878739924192705, 2868245728571297293, 3714922922834267769, 2530476581545447129, 2663333285639622507, 3293837303468658569, 3115945606435442621, 5912681061078142989, 3519018133933133853, 3789234584192159857] ++ [12717621025598476509, 2893018663245189383, 3958120394884256039, 8576561984757436841, 3642868670082191799, 8247799426211254741, 12906773542213128721, 6905727141021094451, 8389663639183692365, 2949315538486432469, 5831619464061653737, 3341129195988063017, 5887914870763295579, 3852288174210290539, 3480741557093929981, 3158734476722181175, 2483194601232274513, 2915540405209404533, 2679101596886766761, 2710627000853599457, 4419743317167052037, 3453721480088917319, 4228340847715685757, 3332124737372820895, 2575520248994600401, 5806853170723165719, 3293844836254094921, 3172247946471020169, 5800098389152896697, 2625060978807936751, 12701865642557839173, 3910839401872496555, 3762220821120948191, 3748710227459839981, 5874409741206558845, 2753415242782218383, 3365904895088400537, 2697120462107187377, 2699372665537698013, 2543998761979222337, 3251064006468049267, 2947071469720312225, 5935209882437687787, 3582079352069560875, 2618309761850284619, 3872562455690222309, 5858650406748298107, 2753418653431896991, 8076673773323295713, 5912694566691937329, 3654139626242579589, 5881169779244801187, 4068471204446870737, 2893032087873789205, 4356702362786471319, 2974097637419916775, 3016882083075595823, 8171251942180134477, 2636328180459642485, 3573077307640651449, 2778192539410112269, 9062966206146682737, 3525790645752307649, 2530495385474310153, 6068073072318881861, 5777591111208804449, 3219546953066881247, 12994610441712181555, 3048411095313555873, 12762675576482701769, 6493664998030975451, 2521490386697200153, 8292853555874636349, 2622821918357987985, 2415656892773049113, 3879327544903607175, 3539305979101717479, 8522539198882128929, 2609313179897832571, 2501227037824263323] ++ [2575536672448849135, 4514336389242168581, 2528249418035373361, 9171058996585833861, 3863567007439267245, 2426919087072224709, 2595804176243893787, 2523746814096975427, 3501027958970000989, 5865418108323112577, 3507783976933533373, 12690623960760854283, 3721705637786560381, 2652100821239867289, 2523748472159872945, 8565327724212004853, 3030404220274485307, 4325189270157273257, 6236967852049312033, 3980664680372644177, 5811378004053338489, 3958147032010860941, 8272595510388206023, 2557527840753854945, 2476463527729441363, 3676673292615166679, 3579846106431761139, 3944638252129332105, 2433681221077576605, 3606869561018559543, 3654157458785316051, 3239826447643585773, 6601763862475582735, 2757942009372486993, 6023052340222635461, 6137894543385570871, 6110873245912542925, 5865427281047858933, 2780461657269088033, 5908212095970586507, 8295120001823551391, 2996635737043906601, 3525808889632534629, 2589060529311330513, 4156313353507451113, 3131744695932563713, 4237378661420773693, 2893054464830615971, 8923374511765991877, 3775760318936265177, 8193791588225135111, 6730122120432333387, 3519056376282624621, 8747735887246144301, 3717215232737031031, 3361430983334048673, 3001143355492938717, 8686938014749176855, 2568798143435387933, 4383748950191912033, 2501244871330641089, 2744439594060494099, 3676684897281783131, 6250492367798678923, 8657666463057196477, 8241084021903078863, 6914774026140661319, 2710664007908734577, 4480579019853936301, 3602377814904289049, 2508003362649552791, 5858681777387616209, 12796477106424264729, 3879349973676865591, 6203207449357727813, 3674436499015088221, 4120293008209754253, 5811394908995860673, 13366183491251616015, 2868292879532833063] ++ [4127049707136366983, 3251100041010362909, 3361439030755867237, 2453963809265433359, 4194605391592962889, 2827763059161709435, 3138511493442976653, 4345476451387980749, 12809992235263605751, 5932996325002329237, 3422239758528429263, 3676693186664611061, 2489994770637012219, 3910880736908295479, 3856837893490097521, 2753456165668928937, 5942004967362936309, 6196458861680279107, 6020818579580403345, 3152026046364008129, 2793989978977615627, 2462975921996316535, 3629408379997142937, 3534832890635763653, 3413235916763709393, 4048243619894542337, 3428998969531711549, 3838826750708433023, 2494502356361560225, 6095130447009693901, 2726438080658424055, 8218578083946316047, 3771274095919776099, 3852339139044065761, 3710476162452308573, 2544044073601090171, 3933404859344503499, 8151026150986367763, 5784385680797221865, 8119502499665036325, 6399127545091867795, 2501262703413576893, 2530536410282083665, 3237601585910400379, 3104745525829059971, 8153280837137089969, 2528284953836668355, 3676703133893805537, 3613652996607854115, 2420199181299107405, 2967386631322879583, 4424301196583782009, 8198317864164148897, 3519078229099300533, 6543245413185373955, 2564315365969381169, 3442517396265256779, 2737704217665750877, 2415696888131372929, 4566165863970785187, 3985201616081274799, 3131769881017337883, 2895331098472368175, 3372712864751962211, 8704975390432970877, 3298404089554422023, 2449475946222602573, 3755520053512391025, 5845190460702083489, 2568822161068149201, 3748765417866676787, 5933011684534667857, 4012226675523078857, 2494513832999144207, 3512327777447988075, 8416747901341813639, 2575579785036450805, 12859550178694548569, 9069771394001554673, 4372517222231723313] ++ [2663401360999206241, 8112757202027957621, 8085735810747223503, 2893085792450530825, 5840692014581436005, 3683468171044867733, 5980304118438579915, 2568828165621174153, 2710691759812136885, 5811420266327068627, 3501073726134702077, 2757979899437142037, 2562073565969403983, 8160048090448285795, 2609361705246806167, 3809571230721659057, 3541607360116445415, 2422463659834757507, 3217349271310717417, 6786453193466204755, 3958192696145105725, 3116019720722469729, 3365969560084566905, 2915610112506614741, 8585642370223461399, 3512337468157744193, 3850107542392689759, 3586647376186463373, 3095755197444412631, 5989318017843877109, 5982562721674974483, 2636388584851920205, 3143044024381625761, 3485317724532266475, 4608966098196256305, 3998728906680456893, 2658908404463326985, 2622879848422332223, 5921766703531710301, 2636391101964375985, 8180322741490964521, 2933629538618726519, 13404499133699348643, 12940628578428410127, 3764544509952022841, 3778055411141073237, 2530558632222153101, 3933430174603696585, 2974163857251916287, 6137942878604122725, 3305179109588359889, 3379488709447408385, 2422474277263924023, 3203849319478090671, 2827798853471591421, 3730770922262387779, 2737727248193182823, 4100066289957887105, 6203247547159829667, 6034362776065826009, 3663217847770176785]⟩,
  ⟨259647, 262144, 763,
    [3958101368819810345, 2528208804257333347, 2893000760790745265, 2703849679452766433, 3266799830362358009, 3838757274871267669, 6023003163086684529, 2602519478167011745, 6279709072707944919, 2800678720393052715, 5773054526017634939, 3539269386064757407, 2697096616244806357, 3064140191996183349, 6486876501596046181, 2429133504846889959, 3683386120275362833, 2521457571169436727, 6732323714311259281, 3615832950980347097, 13372881886536664299, 2793926748362114389, 8353620617557050783, 5874389743843542509, 2791676024650073713, 6068045344254854881, 8382895870412982081, 3897310977141901225, 3266807157523089339, 3606829049826379743, 3473972963569436661, 3505498367862376481, 3041627795749210193, 3717168022031829149, 8463962201187551395, 4385952774162352329, 13231022922819569961, 3539276704794937671, 5797832570393463205, 3446953925645044283, 4277868280243161701, 2652069176809491113, 4552588845294947147, 3931092449280527263, 3573056487072598985, 8119440446262217737, 2494444975582743585, 3973877840182381777, 3764460706004339937, 4329662828505861413, 8423435267731754347, 3660878739924192705, 2868245728571297293, 3714922922834267769, 2530476581545447129, 2663333285639622507, 3293837303468658569, 3115945606435442621, 5912681061078142989, 3519018133933133853, 3789234584192159857, 12717621025598476509, 2893018663245189383, 3958120394884256039, 8576561984757436841, 3642868670082191799, 8247799426211254741, 12906773542213128721, 6905727141021094451, 8389663639183692365, 2949315538486432469, 5831619464061653737, 3341129195988063017, 5887914870763295579, 3852288174210290539, 3480741557093929981, 3158734476722181175, 2483194601232274513, 2915540405209404533, 2679101596886766761] ++ [2710627000853599457, 4419743317167052037, 3453721480088917319, 4228340847715685757, 3332124737372820895, 2575520248994600401, 5806853170723165719, 3293844836254094921, 3172247946471020169, 5800098389152896697, 2625060978807936751, 12701865642557839173, 3910839401872496555, 3762220821120948191, 3748710227459839981, 5874409741206558845, 2753415242782218383, 3365904895088400537, 2697120462107187377, 2699372665537698013, 2543998761979222337, 3251064006468049267, 2947071469720312225, 5935209882437687787, 3582079352069560875, 2618309761850284619, 3872562455690222309, 5858650406748298107, 2753418653431896991, 8076673773323295713, 5912694566691937329, 3654139626242579589, 5881169779244801187, 4068471204446870737, 2893032087873789205, 4356702362786471319, 2974097637419916775, 3016882083075595823, 8171251942180134477, 2636328180459642485, 3573077307640651449, 2778192539410112269, 9062966206146682737, 3525790645752307649, 2530495385474310153, 6068073072318881861, 5777591111208804449, 3219546953066881247, 12994610441712181555, 3048411095313555873, 12762675576482701769, 6493664998030975451, 2521490386697200153, 8292853555874636349, 2622821918357987985, 2415656892773049113, 3879327544903607175, 3539305979101717479, 8522539198882128929, 2609313179897832571, 2501227037824263323, 2575536672448849135, 4514336389242168581, 2528249418035373361, 9171058996585833861, 3863567007439267245, 2426919087072224709, 2595804176243893787, 2523746814096975427, 3501027958970000989, 5865418108323112577, 3507783976933533373, 12690623960760854283, 3721705637786560381, 2652100821239867289, 2523748472159872945, 8565327724212004853, 3030404220274485307, 4325189270157273257, 6236967852049312033] ++ [3980664680372644177, 5811378004053338489, 3958147032010860941, 8272595510388206023, 2557527840753854945, 2476463527729441363, 3676673292615166679, 3579846106431761139, 3944638252129332105, 2433681221077576605, 3606869561018559543, 3654157458785316051, 3239826447643585773, 6601763862475582735, 2757942009372486993, 6023052340222635461, 6137894543385570871, 6110873245912542925, 5865427281047858933, 2780461657269088033, 5908212095970586507, 8295120001823551391, 2996635737043906601, 3525808889632534629, 2589060529311330513, 4156313353507451113, 3131744695932563713, 4237378661420773693, 2893054464830615971, 8923374511765991877, 3775760318936265177, 8193791588225135111, 6730122120432333387, 3519056376282624621, 8747735887246144301, 3717215232737031031, 3361430983334048673, 3001143355492938717, 8686938014749176855, 2568798143435387933, 4383748950191912033, 2501244871330641089, 2744439594060494099, 3676684897281783131, 6250492367798678923, 8657666463057196477, 8241084021903078863, 6914774026140661319, 2710664007908734577, 4480579019853936301, 3602377814904289049, 2508003362649552791, 5858681777387616209, 12796477106424264729, 3879349973676865591, 6203207449357727813, 3674436499015088221, 4120293008209754253, 5811394908995860673, 13366183491251616015, 2868292879532833063, 4127049707136366983, 3251100041010362909, 3361439030755867237, 2453963809265433359, 4194605391592962889, 2827763059161709435, 3138511493442976653, 4345476451387980749, 12809992235263605751, 5932996325002329237, 3422239758528429263, 3676693186664611061, 2489994770637012219, 3910880736908295479, 3856837893490097521, 2753456165668928937, 5942004967362936309, 6196458861680279107, 6020818579580403345] ++ [3152026046364008129, 2793989978977615627, 2462975921996316535, 3629408379997142937, 3534832890635763653, 3413235916763709393, 4048243619894542337, 3428998969531711549, 3838826750708433023, 2494502356361560225, 6095130447009693901, 2726438080658424055, 8218578083946316047, 3771274095919776099, 3852339139044065761, 3710476162452308573, 2544044073601090171, 3933404859344503499, 8151026150986367763, 5784385680797221865, 8119502499665036325, 6399127545091867795, 2501262703413576893, 2530536410282083665, 3237601585910400379, 3104745525829059971, 8153280837137089969, 2528284953836668355, 3676703133893805537, 3613652996607854115, 2420199181299107405, 2967386631322879583, 4424301196583782009, 8198317864164148897, 3519078229099300533, 6543245413185373955, 2564315365969381169, 3442517396265256779, 2737704217665750877, 2415696888131372929, 4566165863970785187, 3985201616081274799, 3131769881017337883, 2895331098472368175, 3372712864751962211, 8704975390432970877, 3298404089554422023, 2449475946222602573, 3755520053512391025, 5845190460702083489, 2568822161068149201, 3748765417866676787, 5933011684534667857, 4012226675523078857, 2494513832999144207, 3512327777447988075, 8416747901341813639, 2575579785036450805, 12859550178694548569, 9069771394001554673, 4372517222231723313, 2663401360999206241, 8112757202027957621, 8085735810747223503, 2893085792450530825, 5840692014581436005, 3683468171044867733, 5980304118438579915, 2568828165621174153, 2710691759812136885, 5811420266327068627, 3501073726134702077, 2757979899437142037, 2562073565969403983, 8160048090448285795, 2609361705246806167, 3809571230721659057, 3541607360116445415, 2422463659834757507, 3217349271310717417] ++ [6786453193466204755, 3958192696145105725, 3116019720722469729, 3365969560084566905, 2915610112506614741, 8585642370223461399, 3512337468157744193, 3850107542392689759, 3586647376186463373, 3095755197444412631, 5989318017843877109, 5982562721674974483, 2636388584851920205, 3143044024381625761, 3485317724532266475, 4608966098196256305, 3998728906680456893, 2658908404463326985, 2622879848422332223, 5921766703531710301, 2636391101964375985, 8180322741490964521, 2933629538618726519, 13404499133699348643, 12940628578428410127, 3764544509952022841, 3778055411141073237, 2530558632222153101, 3933430174603696585, 2974163857251916287, 6137942878604122725, 3305179109588359889, 3379488709447408385, 2422474277263924023, 3203849319478090671, 2827798853471591421, 3730770922262387779, 2737727248193182823, 4100066289957887105, 6203247547159829667, 6034362776065826009, 3663217847770176785, 3742031622320840065, 8556379804886523393, 4291471085852843555, 8322192829883768385, 2636398652281478789, 2821046624318283505, 5854221367926742779, 2474270208179461997, 3125040451279544241, 2589112273838432217, 13244629283918733317, 2562091114119979079, 8680231577103261789, 3552884398462230713, 2859330476224438713, 6083908144473203191, 12717710498382373445, 3748791909238596189, 3852375112929927827, 752771795]⟩
]

private lemma highRangePockPools_ok :
    (highRangePockPools.all verifyPocklingtonPoolCert) = true := by
  decide +kernel

private def poolListCovers (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (a, b) :: rest => (Nat.ble a n && Nat.ble n b) || poolListCovers n rest

private lemma exists_pockPool_of_bounds {certs : List PocklingtonPoolCert} {n : ℕ}
    (hall : (certs.all verifyPocklingtonPoolCert) = true)
    (hcov : poolListCovers n (certs.map (fun c => (c.a, c.b))) = true) :
    PrimorialCoversLength n := by
  induction certs with
  | nil => simp [poolListCovers] at hcov
  | cons c cs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      simp only [List.map_cons, poolListCovers, Bool.or_eq_true, Bool.and_eq_true,
        Nat.ble_eq] at hcov
      rcases hcov with ⟨ha, hb⟩ | hrest
      · exact primorialCoversLength_of_verifyPockPool hall.1 ha hb
      · exact ih hall.2 hrest

/-- Translation-invariant primorial covering holds across `5807 ≤ n ≤ 262144`. -/
theorem primorialCoversLength_of_ge_5807_le_262144 {n : ℕ} (hlo : 5807 ≤ n) (hhi : n ≤ 262144) :
    PrimorialCoversLength n := by
  by_cases h1 : n ≤ 8697
  · refine exists_pockPool_of_bounds lowRangePockPools_ok ?_
    have hbounds : lowRangePockPools.map (fun c => (c.a, c.b)) = [(5807, 6039), (6040, 6281), (6282, 6721), (6722, 7192), (7193, 7696), (7697, 8697)] := rfl
    rw [hbounds]; simp only [poolListCovers, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega
  · by_cases h2 : n ≤ 29865
    · refine exists_pockPool_of_bounds lowMidRangePockPools_ok ?_
      have hbounds : lowMidRangePockPools.map (fun c => (c.a, c.b)) = [(8698, 10089), (10090, 11704), (11705, 13928), (13929, 17411), (17412, 22287), (22288, 29865)] := rfl
      rw [hbounds]; simp only [poolListCovers, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega
    · by_cases h3 : n ≤ 96568
      · refine exists_pockPool_of_bounds highMidRangePockPools_ok ?_
        have hbounds : highMidRangePockPools.map (fun c => (c.a, c.b)) = [(29866, 41812), (41813, 62301), (62302, 96568)] := rfl
        rw [hbounds]; simp only [poolListCovers, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega
      · refine exists_pockPool_of_bounds highRangePockPools_ok ?_
        have hbounds : highRangePockPools.map (fun c => (c.a, c.b)) = [(96569, 155476), (155477, 259646), (259647, 262144)] := rfl
        rw [hbounds]; simp only [poolListCovers, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]; omega

end TruthMines.LegendreSquareIntervalSieves
