module

public import TruthMines.Results.OddPerfectPowerSaving.SylvesterDeterminant
public import TruthMines.Results.OddPerfectCubicGap.Reduction

/-!
# Polynomial Power-Saving Bound for Short Geometric-Sum Lengths (`D ∈ {3, 5}`)

When an odd perfect number `N` has a multiplicity-one Euler prime `q` supplied by `r^m ∥ N` with
`D = m + 1 ≤ 5` (`m ∈ {2, 4}`), either `v = ord_r(q + 1) ≥ 1` (in which case `r ≤ r^v ≤ 2 S` bounds
`q` directly by `32 S^3`), or `v = 0` so that the remaining suppliers `p ∈ X.suppliers` satisfy
`∑ a_p = m` and `∏ k_p ≤ W`. A weighted pigeonhole selection picks one supplier with `k_p^m ≤ W^{a_p}`.
Combining `periodic_box` (at `k_p = 1`) and `modulus_le_of_recurrence` (at `k_p ≥ 2` modulo `p` and
for all `k_p ≥ 1` modulo `p^n`) cancels the unknown multiplicity `a_p` identically and yields
`q ≤ 2^174 (S W)^54`.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectPowerSaving

open Finset TruthMines.Results.OddPerfectCubicGap

private lemma prod_lt_prod_of_nonempty {s : Finset ℕ} (hs : s.Nonempty) {f g : ℕ → ℕ}
    (hpos : ∀ x ∈ s, 0 < f x) (hlt : ∀ x ∈ s, f x < g x) :
    ∏ x ∈ s, f x < ∏ x ∈ s, g x := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simp only [prod_singleton]
    exact hlt a (mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [prod_cons, prod_cons]
    have ha_lt : f a < g a := hlt a (mem_cons_self a t)
    have ha_pos : 0 < f a := hpos a (mem_cons_self a t)
    have ht_lt : ∏ x ∈ t, f x < ∏ x ∈ t, g x :=
      ih (fun x hx => hpos x (mem_cons_of_mem hx)) (fun x hx => hlt x (mem_cons_of_mem hx))
    calc
      f a * ∏ x ∈ t, f x < f a * ∏ x ∈ t, g x := Nat.mul_lt_mul_of_pos_left ht_lt ha_pos
      _ ≤ g a * ∏ x ∈ t, g x := Nat.mul_le_mul_right _ ha_lt.le

/-- Weighted cofactor pigeonhole: when `v = 0`, some supplier `p ∈ X.suppliers` satisfies
`(X.k p)^X.m ≤ X.W^(X.a p)`. -/
private lemma exists_small_cofactor_supplier {N q : ℕ} (X : Split N q) (hv0 : X.v = 0) :
    ∃ p ∈ X.suppliers, (X.k p) ^ X.m ≤ X.W ^ (X.a p) := by
  have hsum : X.m = ∑ p ∈ X.suppliers, X.a p := by
    have h := X.supply
    rw [hv0, zero_add] at h
    unfold Split.suppliers
    rw [sum_filter_of_ne (fun _ _ hne => Nat.pos_of_ne_zero hne)]
    exact h
  have hne : X.suppliers.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hm2 := X.m2
    rw [hsum, hempty, sum_empty] at hm2
    omega
  have hprod_le : ∏ p ∈ X.suppliers, X.k p ≤ X.W :=
    Nat.le_of_dvd X.hW (prod_dvd_prod_of_subset _ _ X.k (filter_subset _ _))
  by_contra! hbad
  have hlt : ∏ p ∈ X.suppliers, X.W ^ (X.a p) < ∏ p ∈ X.suppliers, (X.k p) ^ X.m :=
    prod_lt_prod_of_nonempty hne (fun p _ => pow_pos X.hW _) hbad
  rw [prod_pow_eq_pow_sum, ← hsum, Finset.prod_pow] at hlt
  exact hlt.not_ge (Nat.pow_le_pow_left hprod_le X.m)

private lemma row_step_dvd_int {F : Frame} (P : Row F) :
    (P.p ^ P.n : ℤ) ∣
      (F.W : ℤ) * ((F.r : ℤ) ^ F.D + (F.S : ℤ) * (F.r : ℤ) - ((F.S : ℤ) + 1)) := by
  have hmod := Int.natCast_modEq_iff.mpr P.step
  push_cast at hmod
  have hdvd := Int.modEq_iff_dvd.mp hmod
  convert hdvd using 1
  ring

private lemma row_short_dvd_int {F : Frame} (P : Row F) :
    (P.p : ℤ) ∣ (P.k : ℤ) * (F.r : ℤ) ^ P.a - 1 := by
  have hmod := Int.natCast_modEq_iff.mpr P.short
  push_cast at hmod
  exact Int.modEq_iff_dvd.mp hmod.symm

private lemma row_short_lifted_dvd_int {F : Frame} (P : Row F) :
    (P.p ^ P.n : ℤ) ∣ ((P.k : ℤ) * (1 - (P.p : ℤ))) * (F.r : ℤ) ^ P.a - 1 :=
  Int.modEq_iff_dvd.mp P.short_lifted.symm

/-- Core factor-bound lemma for a row satisfying `P.k ^ m ≤ F.W ^ P.a` with `F.D = m + 1 ≤ 5`. -/
private lemma row_power_bound {F : Frame} (P : Row F) {m : ℕ}
    (hmD : F.D = m + 1) (hm2 : 2 ≤ m) (hm4 : m ≤ 4)
    (hk_wt : P.k ^ m ≤ F.W ^ P.a) :
    F.r ^ m ≤ 2 ^ 173 * F.S ^ (m * (F.D + 1)) * F.W ^ ((2 * m + 1) * (F.D + 1)) := by
  let B : ℕ := 2 ^ 28 * F.S ^ m * F.W ^ (2 * m + 1)
  have hF_S : 1 ≤ F.S := F.hS
  have hF_W : 1 ≤ F.W := F.hW
  have hB_pos : 1 ≤ B := by
    dsimp [B]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hD2 : 2 ≤ F.D := by omega
  have hD5 : F.D ≤ 5 := by omega
  have ha1 : 1 ≤ P.a := P.ha
  have ha_ne : P.a ≠ 0 := by omega
  -- Aux factor estimate: `(4 * W * S)^(a * m) * (k^D)^m ≤ (2^8 * S^m * W^(2*m + 1))^a`
  have haux_wt :
      ((4 * F.W * F.S) ^ P.a) ^ m * (P.k ^ F.D) ^ m ≤
        (2 ^ 8 * F.S ^ m * F.W ^ (2 * m + 1)) ^ P.a := by
    have h4 : 4 ^ m ≤ 2 ^ 8 := by
      calc
        4 ^ m ≤ 4 ^ 4 := Nat.pow_le_pow_right (by decide) hm4
        _ = 2 ^ 8 := by decide
    have hkD : (P.k ^ F.D) ^ m ≤ (F.W ^ F.D) ^ P.a := by
      rw [← pow_mul P.k F.D m, mul_comm F.D m, pow_mul P.k m F.D,
        ← pow_mul F.W F.D P.a, mul_comm F.D P.a, pow_mul F.W P.a F.D]
      exact Nat.pow_le_pow_left hk_wt F.D
    calc
      ((4 * F.W * F.S) ^ P.a) ^ m * (P.k ^ F.D) ^ m
        ≤ ((4 * F.W * F.S) ^ m) ^ P.a * (F.W ^ F.D) ^ P.a := by
          rw [← pow_mul (4 * F.W * F.S) P.a m, mul_comm P.a m, pow_mul (4 * F.W * F.S) m P.a]
          exact Nat.mul_le_mul_left _ hkD
      _ = ((4 ^ m * F.W ^ m * F.S ^ m) * F.W ^ F.D) ^ P.a := by
          rw [← mul_pow]
          congr 1
          simp only [mul_pow]
      _ = (4 ^ m * F.S ^ m * F.W ^ (2 * m + 1)) ^ P.a := by
          have hexp : F.W ^ m * F.W ^ F.D = F.W ^ (2 * m + 1) := by
            rw [← pow_add, show m + F.D = 2 * m + 1 by omega]
          congr 1
          calc
            4 ^ m * F.W ^ m * F.S ^ m * F.W ^ F.D
              = 4 ^ m * F.S ^ m * (F.W ^ m * F.W ^ F.D) := by ring
            _ = 4 ^ m * F.S ^ m * F.W ^ (2 * m + 1) := by rw [hexp]
      _ ≤ (2 ^ 8 * F.S ^ m * F.W ^ (2 * m + 1)) ^ P.a := by
          gcongr
  -- Step 1: Prime modulus `P.p ^ m ≤ B ^ P.a`.
  have hp_m : P.p ^ m ≤ B ^ P.a := by
    by_cases hk1 : P.k = 1
    · have hp_base : P.p ≤ (6 * F.S * F.W) ^ P.a := by
        by_cases hdvd : P.p ∣ F.W * (F.D + F.S)
        · have hpos : 0 < F.W * (F.D + F.S) := Nat.mul_pos F.hW (by omega)
          have h1 : P.p ≤ F.W * (F.D + F.S) := Nat.le_of_dvd hpos hdvd
          have h2 : F.W * (F.D + F.S) ≤ 6 * F.S * F.W := by nlinarith
          exact (h1.trans h2).trans (Nat.le_self_pow ha_ne _)
        · have hsize : 2 * F.W * (F.S + 1) ≤ 4 * F.W * F.S := by nlinarith
          have hshort1 : F.r ^ P.a ≡ 1 [MOD P.p] := by simpa [hk1] using P.short
          have hnot1 : ¬ F.r ≡ 1 [MOD P.p] := by
            intro hr1
            have hdiv : P.p ∣ F.W * (series F.r F.D + F.S) := P.pdvd.trans P.receives
            exact hdvd (Nat.modEq_zero_iff_dvd.mp
              ((((series_mod_one hr1 F.D).add_right F.S).mul_left F.W).symm.trans
                (Nat.modEq_zero_iff_dvd.mpr hdiv)))
          have hp_per : P.p ≤ (4 * F.W * F.S) ^ P.a :=
            periodic_box P.prime P.ha F.hS F.hW hsize (P.step.of_dvd P.pdvd) hshort1 hnot1
          exact hp_per.trans (Nat.pow_le_pow_left (by nlinarith) P.a)
      have h6 : 6 ^ m ≤ 2 ^ 28 := by
        calc
          6 ^ m ≤ 6 ^ 4 := Nat.pow_le_pow_right (by decide) hm4
          _ ≤ 2 ^ 28 := by decide
      have hWm : F.W ^ m ≤ F.W ^ (2 * m + 1) :=
        Nat.pow_le_pow_right hF_W (by omega)
      calc
        P.p ^ m ≤ ((6 * F.S * F.W) ^ P.a) ^ m := Nat.pow_le_pow_left hp_base m
        _ = (6 ^ m * F.S ^ m * F.W ^ m) ^ P.a := by
            rw [← pow_mul (6 * F.S * F.W) P.a m, mul_comm P.a m, pow_mul (6 * F.S * F.W) m P.a]
            congr 1
            simp only [mul_pow]
        _ ≤ (2 ^ 28 * F.S ^ m * F.W ^ (2 * m + 1)) ^ P.a := by
            gcongr
    · have hk2 : 2 ≤ P.k := by have := P.hk; omega
      have hC2 : 2 ≤ |(P.k : ℤ)| := by
        rw [abs_of_nonneg (Int.natCast_nonneg P.k)]
        exact_mod_cast hk2
      have hp_dvd1 : (P.p : ℤ) ∣
          (F.W : ℤ) * ((F.r : ℤ) ^ F.D + (F.S : ℤ) * (F.r : ℤ) - ((F.S : ℤ) + 1)) :=
        (Int.natCast_dvd_natCast.mpr P.pdvd).trans (row_step_dvd_int P)
      have hp_mod : P.p ≤ (4 * F.W * F.S) ^ P.a * (P.k + 1) ^ F.D := by
        simpa using modulus_le_of_recurrence hD2 ha1 hF_W hF_S hC2 hp_dvd1 (row_short_dvd_int P)
      have hp_mod' : P.p ≤ 2 ^ F.D * ((4 * F.W * F.S) ^ P.a * P.k ^ F.D) := by
        have hk1_le : P.k + 1 ≤ 2 * P.k := by omega
        calc
          P.p ≤ (4 * F.W * F.S) ^ P.a * (2 * P.k) ^ F.D :=
            hp_mod.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk1_le F.D))
          _ = 2 ^ F.D * ((4 * F.W * F.S) ^ P.a * P.k ^ F.D) := by
            rw [mul_pow]
            ring
      have h2Dm : (2 ^ F.D) ^ m ≤ (2 ^ 20) ^ P.a := by
        rw [← pow_mul]
        calc
          2 ^ (F.D * m) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by nlinarith)
          _ ≤ (2 ^ 20) ^ P.a := Nat.le_self_pow ha_ne _
      calc
        P.p ^ m ≤ (2 ^ F.D) ^ m * (((4 * F.W * F.S) ^ P.a) ^ m * (P.k ^ F.D) ^ m) := by
          calc
            P.p ^ m ≤ (2 ^ F.D * ((4 * F.W * F.S) ^ P.a * P.k ^ F.D)) ^ m :=
              Nat.pow_le_pow_left hp_mod' m
            _ = (2 ^ F.D) ^ m * (((4 * F.W * F.S) ^ P.a) ^ m * (P.k ^ F.D) ^ m) := by
              simp only [mul_pow]
        _ ≤ (2 ^ 20) ^ P.a * (2 ^ 8 * F.S ^ m * F.W ^ (2 * m + 1)) ^ P.a :=
          Nat.mul_le_mul h2Dm haux_wt
        _ = B ^ P.a := by
          dsimp [B]
          rw [← mul_pow]
          congr 1
          ring
  -- Step 2: Full prime-power modulus `(P.p ^ P.n) ^ m ≤ B ^ (P.a * (F.D + 1))`.
  have hpn_m : (P.p ^ P.n) ^ m ≤ B ^ (P.a * (F.D + 1)) := by
    let C : ℤ := (P.k : ℤ) * (1 - (P.p : ℤ))
    have hC_abs : |C| = (P.k : ℤ) * ((P.p : ℤ) - 1) := by
      dsimp [C]
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg P.k),
        abs_of_nonpos (by have := P.p3; omega), neg_sub]
    have hC2 : 2 ≤ |C| := by
      rw [hC_abs]
      have hk_pos : (1 : ℤ) ≤ P.k := by exact_mod_cast P.hk
      have hp3 : (3 : ℤ) ≤ P.p := by exact_mod_cast P.p3
      nlinarith
    have hC_nat : C.natAbs + 1 ≤ P.k * P.p := by
      have h1 : ((C.natAbs + 1 : ℕ) : ℤ) ≤ (P.k : ℤ) * (P.p : ℤ) := by
        push_cast
        rw [hC_abs]
        have hk_pos : (1 : ℤ) ≤ P.k := by exact_mod_cast P.hk
        nlinarith
      exact_mod_cast h1
    have hpn_mod : P.p ^ P.n ≤ (4 * F.W * F.S) ^ P.a * (P.k * P.p) ^ F.D := by
      have h0 := modulus_le_of_recurrence hD2 ha1 hF_W hF_S hC2
        (row_step_dvd_int P) (row_short_lifted_dvd_int P)
      exact h0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hC_nat F.D))
    have haux_B : ((4 * F.W * F.S) ^ P.a) ^ m * (P.k ^ F.D) ^ m ≤ B ^ P.a := by
      refine haux_wt.trans ?_
      dsimp [B]
      gcongr
      norm_num
    calc
      (P.p ^ P.n) ^ m ≤ ((4 * F.W * F.S) ^ P.a * (P.k * P.p) ^ F.D) ^ m :=
        Nat.pow_le_pow_left hpn_mod m
      _ = (((4 * F.W * F.S) ^ P.a) ^ m * (P.k ^ F.D) ^ m) * (P.p ^ m) ^ F.D := by
        have hkp : ((P.k * P.p) ^ F.D) ^ m = (P.k ^ F.D) ^ m * (P.p ^ m) ^ F.D := by
          rw [mul_pow, mul_pow, ← pow_mul P.p F.D m, mul_comm F.D m, pow_mul]
        rw [mul_pow ((4 * F.W * F.S) ^ P.a) ((P.k * P.p) ^ F.D) m, hkp]
        ring
      _ ≤ B ^ P.a * (B ^ P.a) ^ F.D :=
        Nat.mul_le_mul haux_B (Nat.pow_le_pow_left hp_m F.D)
      _ = B ^ (P.a * (F.D + 1)) := by
        rw [← pow_mul, ← pow_add, show P.a + P.a * F.D = P.a * (F.D + 1) by ring]
  -- Step 3: Cancel `P.a ≥ 1` from `(F.r ^ P.a) ^ m < (2 * P.p ^ P.n) ^ m`.
  have hra_m : (F.r ^ m) ^ P.a ≤ (2 ^ m * B ^ (F.D + 1)) ^ P.a := by
    calc
      (F.r ^ m) ^ P.a = (F.r ^ P.a) ^ m := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 * P.p ^ P.n) ^ m := Nat.pow_le_pow_left P.upper'.le m
      _ = 2 ^ m * (P.p ^ P.n) ^ m := mul_pow _ _ _
      _ ≤ 2 ^ m * B ^ (P.a * (F.D + 1)) := Nat.mul_le_mul_left _ hpn_m
      _ ≤ (2 ^ m) ^ P.a * (B ^ (F.D + 1)) ^ P.a := by
        rw [← pow_mul B (F.D + 1) P.a, mul_comm (F.D + 1) P.a]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow ha_ne _)
      _ = (2 ^ m * B ^ (F.D + 1)) ^ P.a := (mul_pow _ _ _).symm
  have hrm : F.r ^ m ≤ 2 ^ m * B ^ (F.D + 1) :=
    (Nat.pow_le_pow_iff_left ha_ne).mp hra_m
  have h2_exp : 2 ^ m * (2 ^ 28) ^ (F.D + 1) ≤ 2 ^ 173 := by
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  calc
    F.r ^ m ≤ 2 ^ m * (2 ^ 28 * F.S ^ m * F.W ^ (2 * m + 1)) ^ (F.D + 1) := hrm
    _ = (2 ^ m * (2 ^ 28) ^ (F.D + 1)) * F.S ^ (m * (F.D + 1)) * F.W ^ ((2 * m + 1) * (F.D + 1)) := by
      simp only [mul_pow, ← pow_mul]
      ring
    _ ≤ 2 ^ 173 * F.S ^ (m * (F.D + 1)) * F.W ^ ((2 * m + 1) * (F.D + 1)) := by
      gcongr

/-- Polynomial cofactor bound for every short-length split (`X.m ≤ 4`, i.e., `D ∈ {3, 5}`). -/
theorem small_length_bound {N q : ℕ} (X : Split N q) (hm4 : X.m ≤ 4) :
    q ≤ 2 ^ 174 * (X.S * X.W) ^ 54 := by
  have hm2 : 2 ≤ X.m := X.m2
  have hSq : X.S * q ≤ 2 * X.r ^ X.m := by
    rw [← X.eqn]
    exact (series_le X.primeR.two_le X.m).le
  have hSW_pos : 1 ≤ X.S * X.W := Nat.mul_pos X.hS X.hW
  by_cases hv : 0 < X.v
  · have hr_le : X.r ≤ 2 * X.S :=
      (Nat.le_self_pow hv.ne' X.r).trans X.v_cost
    have hrm_le : X.r ^ X.m ≤ (2 * X.S) ^ 4 :=
      (Nat.pow_le_pow_right X.primeR.pos hm4).trans (Nat.pow_le_pow_left hr_le 4)
    have hSq' : X.S * q ≤ X.S * (32 * X.S ^ 3) := by
      calc
        X.S * q ≤ 2 * (2 * X.S) ^ 4 := hSq.trans (Nat.mul_le_mul_left 2 hrm_le)
        _ = X.S * (32 * X.S ^ 3) := by ring
    have hq_le : q ≤ 32 * X.S ^ 3 := Nat.le_of_mul_le_mul_left hSq' X.hS
    have hS_SW : X.S ≤ X.S * X.W := Nat.le_mul_of_pos_right X.S X.hW
    calc
      q ≤ 32 * (X.S * X.W) ^ 3 := hq_le.trans (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hS_SW 3))
      _ ≤ 2 ^ 174 * (X.S * X.W) ^ 54 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hSW_pos (by decide))
  · have hv0 : X.v = 0 := by omega
    obtain ⟨p₀, hp₀, hk_wt⟩ := exists_small_cofactor_supplier X hv0
    let b : ℕ := Nat.log 2 (X.S * X.W) + 10
    have hb : 10 ≤ b := by dsimp [b]; omega
    have hw : X.S * X.W ≤ 2 ^ b :=
      (Nat.lt_pow_succ_log_self (by decide) (X.S * X.W)).le.trans
        (Nat.pow_le_pow_right (by decide) (by dsimp [b]; omega))
    let F : Frame := X.frame hb hw
    let P : Row F := X.row hb hw ⟨p₀, hp₀⟩
    have hrm := row_power_bound P rfl hm2 hm4 hk_wt
    change X.r ^ X.m ≤
      2 ^ 173 * X.S ^ (X.m * (X.m + 1 + 1)) * X.W ^ ((2 * X.m + 1) * (X.m + 1 + 1)) at hrm
    have hS_exp : X.m * (X.m + 2) ≤ 24 := by nlinarith
    have hW_exp : (2 * X.m + 1) * (X.m + 2) ≤ 54 := by nlinarith
    have hrm54 : X.r ^ X.m ≤ 2 ^ 173 * X.S ^ 24 * X.W ^ 54 := by
      refine hrm.trans ?_
      gcongr
      · exact X.hS
      · exact X.hW
    have hSq54 : X.S * q ≤ X.S * (2 ^ 174 * X.S ^ 23 * X.W ^ 54) := by
      calc
        X.S * q ≤ 2 * (2 ^ 173 * X.S ^ 24 * X.W ^ 54) := hSq.trans (Nat.mul_le_mul_left 2 hrm54)
        _ = X.S * (2 ^ 174 * X.S ^ 23 * X.W ^ 54) := by ring
    have hq54 : q ≤ 2 ^ 174 * X.S ^ 23 * X.W ^ 54 :=
      Nat.le_of_mul_le_mul_left hSq54 X.hS
    calc
      q ≤ 2 ^ 174 * X.S ^ 54 * X.W ^ 54 := by
        refine hq54.trans ?_
        gcongr
        · exact X.hS
        · decide
      _ = 2 ^ 174 * (X.S * X.W) ^ 54 := by rw [mul_pow, ← mul_assoc]

end TruthMines.Results.OddPerfectPowerSaving
