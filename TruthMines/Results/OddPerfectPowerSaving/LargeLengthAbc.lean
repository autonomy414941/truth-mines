module

public import TruthMines.Core.NumberTheory.ABC.Main
public import TruthMines.Core.NumberTheory.ABC.Effective.Statement
public import TruthMines.Results.OddPerfectCubicGap.Budget

/-!
# Polynomial Power-Saving Bound for Long Geometric-Sum Lengths (`D ≥ 7`) via `abc`

For any multiplicity-one split `N = q r^m U` of an odd perfect number with `D = m + 1 ≥ 7`
(`m ≥ 6`), the accounting identity `W (r^D + A) = 2 (r - 1) r^v U` (where `A = (r - 1) S - 1`
and `U` is a square) divides by `W g₀` with `g₀ = gcd(r^D, A) = r^(v + w) ≤ 2 S` to produce the
primitive positive triple

`a + b_abc = c`,  `a = r^(D - v - w)`,  `b_abc = A / g₀`,  `W r^w c = 2 (r - 1) U`.

Because every prime dividing `U` has even exponent at least `2`, `(radical U)^2 ≤ U`, and the
`r^w` factor in `U` cancels against `r^w b_abc ≤ g₀ b_abc = A ≤ (r - 1) S`, giving the exact
natural-number radical square bound `2 (radical (a * b_abc * c))^2 ≤ r^5 S^2 W c`. Applying the
unconditional `abc` inequality (`TruthMines.Core.NumberTheory.ABC.abc.variants.lt_constant_mul`)
at `ε = 1 / 13` bounds `q ≤ C_abc (S W)^54` uniformly for all `m ≥ 6`.
-/

@[expose] public section

namespace TruthMines.Results.OddPerfectPowerSaving

open Finset TruthMines.Core.NumberTheory.ABC TruthMines.Results.OddPerfectCubicGap

private lemma radical_pos' {n : ℕ} : 0 < radical n :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma prod_primes_dvd {n : ℕ} {s : Finset ℕ} (hprime : ∀ p ∈ s, p.Prime)
    (hdvd : ∀ p ∈ s, p ∣ n) : (∏ p ∈ s, p) ∣ n := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [prod_cons]
    have ha_p := hprime a (mem_cons_self a t)
    have ht_dvd := ih (fun p hp => hprime p (mem_cons_of_mem hp))
      (fun p hp => hdvd p (mem_cons_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ t, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_p (hprime p (mem_cons_of_mem hp))).mpr
          (fun e => hat (e ▸ hp))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (mem_cons_self a t)) ht_dvd

private lemma radical_dvd_self (n : ℕ) : radical n ∣ n :=
  prod_primes_dvd (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ hp => Nat.dvd_of_mem_primeFactors hp)

private lemma radical_le_self {n : ℕ} (hn : 0 < n) : radical n ≤ n :=
  Nat.le_of_dvd hn (radical_dvd_self n)

private lemma radical_dvd_le {d n : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    radical d ≤ radical n := by
  unfold radical
  refine prod_le_prod_of_subset_of_one_le ?_
    (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  intro p hp
  exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hd, hn.ne'⟩

private lemma radical_mul_le {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    radical (x * y) ≤ radical x * radical y := by
  have hsub : (x * y).primeFactors ⊆ x.primeFactors ∪ y.primeFactors := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    rcases hp_prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with hdx | hdy
    · exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp_prime, hdx, hx.ne'⟩)
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_prime, hdy, hy.ne'⟩)
  unfold radical
  have h1 : ∏ p ∈ (x * y).primeFactors, id p ≤ ∏ p ∈ x.primeFactors ∪ y.primeFactors, id p :=
    prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => by
      rcases mem_union.mp hp with h | h <;> exact (Nat.prime_of_mem_primeFactors h).one_lt.le)
  have hinter : 1 ≤ ∏ p ∈ x.primeFactors ∩ y.primeFactors, id p :=
    one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).one_lt.le
  calc
    ∏ p ∈ (x * y).primeFactors, id p
      ≤ (∏ p ∈ x.primeFactors ∪ y.primeFactors, id p) *
          (∏ p ∈ x.primeFactors ∩ y.primeFactors, id p) :=
        h1.trans (Nat.le_mul_of_pos_right _ hinter)
    _ = (∏ p ∈ x.primeFactors, id p) * (∏ p ∈ y.primeFactors, id p) :=
        prod_union_inter

private lemma radical_prime_pow_le {r k : ℕ} (hr : r.Prime) : radical (r ^ k) ≤ r := by
  have hsub : (r ^ k).primeFactors ⊆ {r} := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ r := hp_prime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hp_prime hr).mp hd)
  unfold radical
  calc
    ∏ p ∈ (r ^ k).primeFactors, id p ≤ ∏ p ∈ ({r} : Finset ℕ), id p :=
      prod_le_prod_of_subset_of_one_le hsub (fun _ hp _ => by
        rw [mem_singleton.mp hp]
        exact hr.one_lt.le)
    _ = r := by simp

private lemma radical_two_mul_pred_le {r : ℕ} (hr_odd : Odd r) (hr3 : 3 ≤ r) :
    radical (2 * (r - 1)) ≤ r - 1 := by
  have hm_pos : 0 < r - 1 := by omega
  have h2_dvd : 2 ∣ r - 1 := by
    rcases hr_odd with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hsub : (2 * (r - 1)).primeFactors ⊆ (r - 1).primeFactors := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ r - 1 := by
      rcases hp_prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with hd2 | hdm
      · exact hd2.trans h2_dvd
      · exact hdm
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hd, hm_pos.ne'⟩
  calc
    radical (2 * (r - 1)) ≤ radical (r - 1) :=
      prod_le_prod_of_subset_of_one_le hsub
        (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
    _ ≤ r - 1 := radical_le_self hm_pos

private lemma radical_U_sq_le {N q : ℕ} (X : Split N q) :
    (radical X.U) ^ 2 ≤ X.U := by
  let u₀ : ℕ := ∏ p ∈ X.others, p
  have hp_mem : ∀ p ∈ X.others, p ∈ N.primeFactors ∧ p ≠ q := by
    intro p hp
    have h1 := (mem_erase.mp hp).2
    exact ⟨(mem_erase.mp h1).2, (mem_erase.mp h1).1⟩
  have hu₀_pos : 0 < u₀ :=
    prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (hp_mem p hp).1).pos
  have hsub : X.U.primeFactors ⊆ u₀.primeFactors := by
    intro ℓ hℓ
    have hℓ_prime := Nat.prime_of_mem_primeFactors hℓ
    have hdU : ℓ ∣ ∏ p ∈ X.others, p ^ N.factorization p := Nat.dvd_of_mem_primeFactors hℓ
    obtain ⟨p, hp, hdp⟩ := (hℓ_prime.prime.dvd_finsetProd_iff _).mp hdU
    have hd_p : ℓ ∣ p := hℓ_prime.dvd_of_dvd_pow hdp
    exact Nat.mem_primeFactors.mpr ⟨hℓ_prime, hd_p.trans (dvd_prod_of_mem _ hp), hu₀_pos.ne'⟩
  have hrad_le : radical X.U ≤ u₀ := by
    calc
      radical X.U ≤ radical u₀ :=
        prod_le_prod_of_subset_of_one_le hsub
          (fun ℓ hℓ _ => (Nat.prime_of_mem_primeFactors hℓ).one_lt.le)
      _ ≤ u₀ := radical_le_self hu₀_pos
  calc
    (radical X.U) ^ 2 ≤ u₀ ^ 2 := Nat.pow_le_pow_left hrad_le 2
    _ = ∏ p ∈ X.others, p ^ 2 := by simp [u₀, prod_pow]
    _ ≤ ∏ p ∈ X.others, p ^ N.factorization p := by
        refine prod_le_prod fun p hp => ?_
        obtain ⟨hp_pf, hp_nq⟩ := hp_mem p hp
        exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp_pf).pos
          (X.other_even hp_pf hp_nq).2
    _ = X.U := rfl

/-- Accounting and reduced-triple radical bound for any multiplicity-one split `X : Split N q`. -/
private lemma exists_reduced_abc_triple {N q : ℕ} (X : Split N q) :
    ∃ a b c : ℕ,
      0 < a ∧ 0 < b ∧ 0 < c ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧
      a + b = c ∧
      X.r ^ (X.m + 1) ≤ 2 * X.S * c ∧
      (radical (a * b * c)) ^ 2 ≤ X.r ^ 5 * X.S ^ 2 * X.W * c := by
  let D : ℕ := X.m + 1
  let A : ℕ := (X.r - 1) * X.S - 1
  have hr3 : 3 ≤ X.r := X.r3
  have hS : 0 < X.S := X.hS
  have hW : 0 < X.W := X.hW
  have hU : 0 < X.U :=
    prod_pos fun p hp => pow_pos
      (Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_erase.mp hp).2).2).pos _
  have hA_pos : 0 < A := by
    have := Nat.le_mul_of_pos_right (X.r - 1) hS
    dsimp [A]; omega
  have hA_eq : A + 1 = (X.r - 1) * X.S := by
    have := Nat.le_mul_of_pos_right (X.r - 1) hS
    dsimp [A]; omega
  have hA_le : A ≤ (X.r - 1) * X.S := by omega
  have hid : (X.r - 1) * (block N X.r + X.S) = X.r ^ D + A := by
    have hg : (X.r - 1) * block N X.r + 1 = X.r ^ D := series_eq X.primeR.one_lt.le D
    rw [mul_add]
    omega
  have hW_bal : X.W * (block N X.r + X.S) = 2 * X.r ^ X.v * X.U := by
    rw [X.eqn, X.balance]
    ring
  have hmaster : X.W * (X.r ^ D + A) = 2 * (X.r - 1) * X.r ^ X.v * X.U := by
    calc
      X.W * (X.r ^ D + A) = X.W * ((X.r - 1) * (block N X.r + X.S)) := by rw [hid]
      _ = (X.r - 1) * (X.W * (block N X.r + X.S)) := by ring
      _ = (X.r - 1) * (2 * X.r ^ X.v * X.U) := by rw [hW_bal]
      _ = 2 * (X.r - 1) * X.r ^ X.v * X.U := by ring
  -- `X.r ^ X.v` divides both `X.r ^ D` and `A`, hence divides `g₀ = gcd(X.r ^ D, A)`.
  let g₀ : ℕ := Nat.gcd (X.r ^ D) A
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_right _ hA_pos
  have hrv_dvd_rD : X.r ^ X.v ∣ X.r ^ D :=
    pow_dvd_pow X.r (X.v_le.trans (Nat.le_succ _))
  have hrv_dvd_sum : X.r ^ X.v ∣ X.r ^ D + A := by
    rw [← hid, X.eqn, ← Nat.mul_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Nat.ordProj_dvd (q + 1) X.r) _) _
  have hrv_dvd_A : X.r ^ X.v ∣ A := (Nat.dvd_add_iff_right hrv_dvd_rD).mpr hrv_dvd_sum
  have hrv_dvd_g₀ : X.r ^ X.v ∣ g₀ := Nat.dvd_gcd hrv_dvd_rD hrv_dvd_A
  obtain ⟨t, htD, hg₀_raw⟩ := (Nat.dvd_prime_pow X.primeR).mp (Nat.gcd_dvd_left (X.r ^ D) A)
  have hg₀_eq : g₀ = X.r ^ t := hg₀_raw
  have hvt : X.v ≤ t :=
    (Nat.pow_dvd_pow_iff_le_right X.primeR.one_lt).mp (hg₀_eq ▸ hrv_dvd_g₀)
  let w : ℕ := t - X.v
  have htw : t = X.v + w := by omega
  -- Congruence `mod (X.r - 1)` bounds `g₀ ≤ 2 * X.S`.
  let b : ℕ := A / g₀
  have hb_mul : g₀ * b = A := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hb_pos : 0 < b := Nat.pos_of_mul_pos_left (hb_mul.symm ▸ hA_pos)
  have hg₀_le_2S : g₀ ≤ 2 * X.S := by
    have hm : X.r ≡ 1 [MOD X.r - 1] := ((Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl).symm
    have hg1 : g₀ ≡ 1 [MOD X.r - 1] := by
      rw [hg₀_eq]
      simpa using hm.pow t
    have hh : A + 1 ≡ b + 1 [MOD X.r - 1] := by
      rw [← hb_mul]
      simpa only [one_mul] using (hg1.mul_right b).add_right 1
    have hdb : X.r - 1 ∣ b + 1 :=
      (hh.dvd_iff dvd_rfl).mp (by rw [hA_eq]; exact dvd_mul_right _ _)
    have hb1 : X.r - 1 ≤ b + 1 := Nat.le_of_dvd (Nat.succ_pos b) hdb
    have hb2 : X.r - 1 ≤ 2 * b := by omega
    apply Nat.le_of_mul_le_mul_right _ (show 0 < X.r - 1 by omega)
    nlinarith only [Nat.mul_le_mul_left g₀ hb2, hb_mul, hA_eq]
  -- Define `a = X.r ^ D / g₀` and `c = a + b`.
  let a : ℕ := X.r ^ D / g₀
  have ha_mul : g₀ * a = X.r ^ D := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have ha_pos : 0 < a := Nat.pos_of_mul_pos_left (ha_mul.symm ▸ pow_pos X.primeR.pos D)
  have ha_pow : a = X.r ^ (D - t) := by
    apply Nat.eq_of_mul_eq_mul_left hg₀_pos
    rw [ha_mul, hg₀_eq, ← pow_add, Nat.add_sub_of_le htD]
  let c : ℕ := a + b
  have hc_pos : 0 < c := by omega
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg₀_pos
  have hpair : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime :=
    Effective.Admissible.pairwise ⟨ha_pos, hb_pos, rfl, hcop⟩
  have hrD_le : X.r ^ D ≤ 2 * X.S * c := by
    calc
      X.r ^ D = g₀ * a := ha_mul.symm
      _ ≤ (2 * X.S) * c := Nat.mul_le_mul hg₀_le_2S (Nat.le_add_right a b)
  -- Cancel `X.r ^ X.v` from `X.W * g₀ * c = 2 * (X.r - 1) * X.r ^ X.v * X.U`.
  have hWc : X.W * X.r ^ w * c = 2 * (X.r - 1) * X.U := by
    have h1 : X.r ^ X.v * (X.W * X.r ^ w * c) = X.r ^ X.v * (2 * (X.r - 1) * X.U) := by
      calc
        X.r ^ X.v * (X.W * X.r ^ w * c)
          = X.W * ((X.r ^ X.v * X.r ^ w) * (a + b)) := by ring
        _ = X.W * (g₀ * a + g₀ * b) := by rw [← pow_add, ← htw, ← hg₀_eq, mul_add]
        _ = X.W * (X.r ^ D + A) := by rw [ha_mul, hb_mul]
        _ = 2 * (X.r - 1) * X.r ^ X.v * X.U := hmaster
        _ = X.r ^ X.v * (2 * (X.r - 1) * X.U) := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos X.primeR.pos X.v) h1
  have hc_dvd : c ∣ 2 * (X.r - 1) * X.U := ⟨X.W * X.r ^ w, by linarith [hWc]⟩
  -- Bound `radical (a * b * c)`.
  have hrad_a : radical a ≤ X.r := by
    rw [ha_pow]
    exact radical_prime_pow_le X.primeR
  have hrad_b : radical b ≤ b := radical_le_self hb_pos
  have hr_odd : Odd X.r := X.primeR.odd_of_ne_two (by omega)
  have hrad_c : radical c ≤ (X.r - 1) * radical X.U := by
    have h2r_pos : 0 < 2 * (X.r - 1) := by omega
    calc
      radical c ≤ radical (2 * (X.r - 1) * X.U) :=
        radical_dvd_le (Nat.mul_pos h2r_pos hU) hc_dvd
      _ ≤ radical (2 * (X.r - 1)) * radical X.U := radical_mul_le h2r_pos hU
      _ ≤ (X.r - 1) * radical X.U :=
        Nat.mul_le_mul_right _ (radical_two_mul_pred_le hr_odd hr3)
  have hrad_abc : radical (a * b * c) ≤ X.r * b * ((X.r - 1) * radical X.U) := by
    calc
      radical (a * b * c) ≤ radical (a * b) * radical c :=
        radical_mul_le (Nat.mul_pos ha_pos hb_pos) hc_pos
      _ ≤ (radical a * radical b) * radical c :=
        Nat.mul_le_mul_right _ (radical_mul_le ha_pos hb_pos)
      _ ≤ (X.r * b) * ((X.r - 1) * radical X.U) :=
        Nat.mul_le_mul (Nat.mul_le_mul hrad_a hrad_b) hrad_c
  have hrw_b : X.r ^ w * b ≤ (X.r - 1) * X.S := by
    calc
      X.r ^ w * b ≤ (X.r ^ X.v * X.r ^ w) * b :=
        Nat.mul_le_mul_right b (Nat.le_mul_of_pos_left _ (pow_pos X.primeR.pos X.v))
      _ = g₀ * b := by rw [← pow_add, ← htw, ← hg₀_eq]
      _ = A := hb_mul
      _ ≤ (X.r - 1) * X.S := hA_le
  have hb_le : b ≤ (X.r - 1) * X.S :=
    (Nat.le_mul_of_pos_left b hg₀_pos).trans (hb_mul.le.trans hA_le)
  have hrad_sq : (radical (a * b * c)) ^ 2 ≤ X.r ^ 5 * X.S ^ 2 * X.W * c := by
    have h2sq : 2 * (radical (a * b * c)) ^ 2 ≤ 2 * (X.r ^ 5 * X.S ^ 2 * X.W * c) := by
      have hU2 : 2 * (X.r - 1) * (radical X.U) ^ 2 ≤ X.W * X.r ^ w * c := by
        calc
          2 * (X.r - 1) * (radical X.U) ^ 2 ≤ 2 * (X.r - 1) * X.U :=
            Nat.mul_le_mul_left _ (radical_U_sq_le X)
          _ = X.W * X.r ^ w * c := hWc.symm
      have hr_pow : X.r ^ 2 * (X.r - 1) ^ 3 ≤ X.r ^ 5 := by
        calc
          X.r ^ 2 * (X.r - 1) ^ 3 ≤ X.r ^ 2 * X.r ^ 3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) 3)
          _ = X.r ^ 5 := by ring
      calc
        2 * (radical (a * b * c)) ^ 2
          ≤ 2 * (X.r * b * ((X.r - 1) * radical X.U)) ^ 2 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hrad_abc 2)
        _ = X.r ^ 2 * (X.r - 1) * b ^ 2 * (2 * (X.r - 1) * (radical X.U) ^ 2) := by ring
        _ ≤ X.r ^ 2 * (X.r - 1) * b ^ 2 * (X.W * X.r ^ w * c) :=
            Nat.mul_le_mul_left _ hU2
        _ = X.r ^ 2 * (X.r - 1) * (b * (X.r ^ w * b)) * X.W * c := by ring
        _ ≤ X.r ^ 2 * (X.r - 1) * (((X.r - 1) * X.S) * ((X.r - 1) * X.S)) * X.W * c := by
            have hbb := Nat.mul_le_mul hb_le hrw_b
            exact Nat.mul_le_mul_right c (Nat.mul_le_mul_right X.W (Nat.mul_le_mul_left _ hbb))
        _ = (X.r ^ 2 * (X.r - 1) ^ 3) * X.S ^ 2 * X.W * c := by ring
        _ ≤ X.r ^ 5 * X.S ^ 2 * X.W * c :=
            Nat.mul_le_mul_right c (Nat.mul_le_mul_right X.W (Nat.mul_le_mul_right _ hr_pow))
        _ ≤ 2 * (X.r ^ 5 * X.S ^ 2 * X.W * c) :=
            Nat.le_mul_of_pos_left _ (by decide)
    exact Nat.le_of_mul_le_mul_left h2sq (by decide)
  exact ⟨a, b, c, ha_pos, hb_pos, hc_pos, hpair, rfl, hrD_le, hrad_sq⟩

/-- Unconditional `abc`-derived polynomial cofactor bound for all splits of length `m ≥ 6`
(`D = m + 1 ≥ 7`), with one absolute positive constant independent of `N` and `q`. -/
theorem exists_large_length_bound :
    ∃ C_abc : ℕ, 0 < C_abc ∧ ∀ (N q : ℕ) (X : Split N q), 6 ≤ X.m →
      q ≤ C_abc * (X.S * X.W) ^ 54 := by
  obtain ⟨K₀, hK₀⟩ := abc.variants.lt_constant_mul (1 / 13 : ℝ) (by norm_num)
  let K : ℝ := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
  obtain ⟨C₀, hC₀⟩ := exists_nat_gt (2 ^ 43 * K ^ 78)
  let C_abc : ℕ := C₀ + 1
  have hC_pos : 0 < C_abc := Nat.succ_pos C₀
  have hC_real : (2 : ℝ) ^ 43 * K ^ 78 ≤ (C_abc : ℝ) ^ 7 := by
    have h1 : (1 : ℝ) ≤ (C_abc : ℝ) := by exact_mod_cast hC_pos
    have h2 : (C_abc : ℝ) ≤ (C_abc : ℝ) ^ 7 := by
      have : (C_abc : ℕ) ≤ C_abc ^ 7 := Nat.le_self_pow (by decide) C_abc
      exact_mod_cast this
    calc
      (2 : ℝ) ^ 43 * K ^ 78 ≤ (C₀ : ℝ) := hC₀.le
      _ ≤ (C_abc : ℝ) := by dsimp [C_abc]; push_cast; linarith
      _ ≤ (C_abc : ℝ) ^ 7 := h2
  refine ⟨C_abc, hC_pos, ?_⟩
  intro N q X hm6
  obtain ⟨a, b, c, ha, hb, hc, hpair, habc, hrD_le, hrad_sq⟩ := exists_reduced_abc_triple X
  let R : ℕ := radical (a * b * c)
  have hR_pos : 0 < (R : ℝ) := by exact_mod_cast (radical_pos' (n := a * b * c))
  have habc_ineq : (c : ℝ) ≤ K * (R : ℝ) ^ (14 / 13 : ℝ) := by
    have hraw := hK₀ a b c ha hb hc hpair habc
    rw [show (1 : ℝ) + 1 / 13 = 14 / 13 by norm_num] at hraw
    exact hraw.le.trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 1)
      (Real.rpow_nonneg hR_pos.le _))
  have hc26 : (c : ℝ) ^ 26 ≤ K ^ 26 * ((R ^ 2 : ℕ) : ℝ) ^ 14 := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg c) habc_ineq 26
    rw [mul_pow] at hpow
    have hrpow : ((R : ℝ) ^ (14 / 13 : ℝ)) ^ 26 = ((R ^ 2 : ℕ) : ℝ) ^ 14 := by
      rw [← Real.rpow_natCast ((R : ℝ) ^ (14 / 13 : ℝ)) 26,
        ← Real.rpow_mul hR_pos.le,
        show (14 / 13 : ℝ) * (26 : ℕ) = ((28 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      push_cast
      ring
    rwa [hrpow] at hpow
  have hrad_sq_real : ((R ^ 2 : ℕ) : ℝ) ≤
      (X.r : ℝ) ^ 5 * (X.S : ℝ) ^ 2 * (X.W : ℝ) * (c : ℝ) := by
    exact_mod_cast hrad_sq
  have hc12 : (c : ℝ) ^ 12 ≤
      K ^ 26 * ((X.r : ℝ) ^ 70 * (X.S : ℝ) ^ 28 * (X.W : ℝ) ^ 14) := by
    have hc14_pos : 0 < (c : ℝ) ^ 14 := pow_pos (by exact_mod_cast hc) 14
    apply le_of_mul_le_mul_right _ hc14_pos
    calc
      (c : ℝ) ^ 12 * (c : ℝ) ^ 14 = (c : ℝ) ^ 26 := by ring
      _ ≤ K ^ 26 * ((R ^ 2 : ℕ) : ℝ) ^ 14 := hc26
      _ ≤ K ^ 26 * ((X.r : ℝ) ^ 5 * (X.S : ℝ) ^ 2 * (X.W : ℝ) * (c : ℝ)) ^ 14 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_sq_real 14) (by positivity)
      _ = (K ^ 26 * ((X.r : ℝ) ^ 70 * (X.S : ℝ) ^ 28 * (X.W : ℝ) ^ 14)) * (c : ℝ) ^ 14 := by
          ring
  let D : ℕ := X.m + 1
  have hrD_real : (X.r : ℝ) ^ D ≤ 2 * (X.S : ℝ) * (c : ℝ) := by exact_mod_cast hrD_le
  have hSW_real : (1 : ℝ) ≤ (X.S : ℝ) * (X.W : ℝ) := by
    exact_mod_cast (Nat.mul_pos X.hS X.hW)
  have hSW_split : (X.S : ℝ) ^ 40 * (X.W : ℝ) ^ 14 ≤ ((X.S : ℝ) * (X.W : ℝ)) ^ 40 := by
    rw [mul_pow]
    have hW1 : (1 : ℝ) ≤ (X.W : ℝ) := by exact_mod_cast X.hW
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW1 (by decide)) (by positivity)
  have hr_diff : (X.r : ℝ) ^ (12 * D - 70) ≤
      2 ^ 12 * K ^ 26 * ((X.S : ℝ) * (X.W : ℝ)) ^ 40 := by
    have hr70_pos : 0 < (X.r : ℝ) ^ 70 := pow_pos (by exact_mod_cast X.primeR.pos) 70
    apply le_of_mul_le_mul_right _ hr70_pos
    have hexp : 12 * D - 70 + 70 = D * 12 := by dsimp [D]; omega
    calc
      (X.r : ℝ) ^ (12 * D - 70) * (X.r : ℝ) ^ 70
        = ((X.r : ℝ) ^ D) ^ 12 := by rw [← pow_add, hexp, pow_mul]
      _ ≤ (2 * (X.S : ℝ) * (c : ℝ)) ^ 12 :=
          pow_le_pow_left₀ (by positivity) hrD_real 12
      _ = 2 ^ 12 * (X.S : ℝ) ^ 12 * (c : ℝ) ^ 12 := by ring
      _ ≤ 2 ^ 12 * (X.S : ℝ) ^ 12 *
            (K ^ 26 * ((X.r : ℝ) ^ 70 * (X.S : ℝ) ^ 28 * (X.W : ℝ) ^ 14)) :=
          mul_le_mul_of_nonneg_left hc12 (by positivity)
      _ = 2 ^ 12 * K ^ 26 * ((X.S : ℝ) ^ 40 * (X.W : ℝ) ^ 14) * (X.r : ℝ) ^ 70 := by ring
      _ ≤ (2 ^ 12 * K ^ 26 * ((X.S : ℝ) * (X.W : ℝ)) ^ 40) * (X.r : ℝ) ^ 70 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hSW_split (by positivity)) (by positivity)
  have hrm7 : ((X.r : ℝ) ^ X.m) ^ 7 ≤
      2 ^ 36 * K ^ 78 * ((X.S : ℝ) * (X.W : ℝ)) ^ 120 := by
    have hr1 : (1 : ℝ) ≤ (X.r : ℝ) := by exact_mod_cast X.primeR.one_lt.le
    have hexp_le : X.m * 7 ≤ (12 * D - 70) * 3 := by dsimp [D]; omega
    calc
      ((X.r : ℝ) ^ X.m) ^ 7 = (X.r : ℝ) ^ (X.m * 7) := (pow_mul _ _ _).symm
      _ ≤ (X.r : ℝ) ^ ((12 * D - 70) * 3) := pow_le_pow_right₀ hr1 hexp_le
      _ = ((X.r : ℝ) ^ (12 * D - 70)) ^ 3 := pow_mul _ _ _
      _ ≤ (2 ^ 12 * K ^ 26 * ((X.S : ℝ) * (X.W : ℝ)) ^ 40) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hr_diff 3
      _ = 2 ^ 36 * K ^ 78 * ((X.S : ℝ) * (X.W : ℝ)) ^ 120 := by ring
  have hq_le_2rm : q ≤ 2 * X.r ^ X.m := by
    refine (Nat.le_mul_of_pos_left q X.hS).trans ?_
    rw [← X.eqn]
    exact (series_le X.primeR.two_le X.m).le
  have hq7_real : (q : ℝ) ^ 7 ≤
      ((C_abc * (X.S * X.W) ^ 54 : ℕ) : ℝ) ^ 7 := by
    have hq_r : (q : ℝ) ≤ 2 * (X.r : ℝ) ^ X.m := by exact_mod_cast hq_le_2rm
    have hSW_pow : ((X.S : ℝ) * (X.W : ℝ)) ^ 120 ≤ ((X.S : ℝ) * (X.W : ℝ)) ^ 378 :=
      pow_le_pow_right₀ hSW_real (by decide)
    calc
      (q : ℝ) ^ 7 ≤ (2 * (X.r : ℝ) ^ X.m) ^ 7 :=
        pow_le_pow_left₀ (Nat.cast_nonneg q) hq_r 7
      _ = 2 ^ 7 * ((X.r : ℝ) ^ X.m) ^ 7 := by ring
      _ ≤ 2 ^ 7 * (2 ^ 36 * K ^ 78 * ((X.S : ℝ) * (X.W : ℝ)) ^ 120) :=
        mul_le_mul_of_nonneg_left hrm7 (by positivity)
      _ = (2 ^ 43 * K ^ 78) * ((X.S : ℝ) * (X.W : ℝ)) ^ 120 := by ring
      _ ≤ (C_abc : ℝ) ^ 7 * ((X.S : ℝ) * (X.W : ℝ)) ^ 378 :=
        mul_le_mul hC_real hSW_pow (by positivity) (by positivity)
      _ = ((C_abc * (X.S * X.W) ^ 54 : ℕ) : ℝ) ^ 7 := by push_cast; ring
  have hq7_nat : q ^ 7 ≤ (C_abc * (X.S * X.W) ^ 54) ^ 7 := by exact_mod_cast hq7_real
  exact (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp hq7_nat

end TruthMines.Results.OddPerfectPowerSaving
