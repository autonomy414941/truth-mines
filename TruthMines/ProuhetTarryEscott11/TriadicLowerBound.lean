import TruthMines.ProuhetTarryEscott11.Defs
import TruthMines.ProuhetTarryEscottDivisibility.Concentration
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Universal `3^6` Lower Bound for Size-11 Ideal Prouhet–Tarry–Escott Pairs over `ℤ_[3]`

Extends the `3^6` triadic divisibility bound of `TruthMines.ProuhetTarryEscottDivisibility` from
rational integers `ℤ` to arbitrary `3`-adic integer tuples `x, y : Fin 11 → ℤ_[3]` (with no
symmetry assumption):

* **`padic3_pow_6_dvd_of_isIdealPtePolyPair11`**: for **every** `x, y : Fin 11 → ℤ_[3]` and
  `c : ℤ_[3]` satisfying `IsIdealPtePolyPair x y c` (`∏ (X - x_i) - ∏ (X - y_i) = C c`),
  `(3 : ℤ_[3]) ^ 6 ∣ c`.

The proof approximates `x, y` modulo `3^{80}` by integer representatives `A, B : Fin 11 → ℤ` via
`PadicInt.appr`, tracks the `3`-adic exponent margin (`80 - 6 k ≥ 20` for `k ≤ 10`) across the
mixed forward-difference operators `Δ_1^k ∘ Δ_q` (`q ∈ {1, 3, 9}`), forces exact residue-count
balance modulo `3` (`Balanced A B 3`, since `|count A 3 r - count B 3 r| ≤ 11 < 27`), and handles
both exact period-`9` balance (via Newton's 11th power-sum identity `-11 c = ∑ x_i^{11} - ∑ y_i^{11}`)
and period-`9` residue concentration (`≥ 6` entries in one mod-`3` fiber).
-/

set_option autoImplicit false

namespace TruthMines.ProuhetTarryEscott11

open scoped BigOperators
open Finset Function fwdDiff
open TruthMines.ProuhetTarryEscottDivisibility

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ## Modular Forward-Difference Divisibility on `Fin 11 → ℤ` -/

/-- Matching positive moments `1 ≤ j ≤ 10` modulo `3^{80}` for two integer 11-tuples. -/
private def ModMoments80 (A B : Fin 11 → ℤ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 10 → (3 : ℤ) ^ 80 ∣ gap A B (fun t => t ^ j)

private lemma period_one_const {f : ℤ → ℤ} (h : Periodic f 1) (x : ℤ) : f x = f 0 := by
  simpa using h.int_mul x 0

private lemma mixed_monomial_int (q k : ℕ) (x : ℤ) :
    mixed q k (fun t => t ^ (k + 1)) x = (q : ℤ) * (k + 1).factorial := by
  let g := Δ_[(1 : ℤ)]^[k] (fun t : ℤ => t ^ (k + 1))
  have hg (y : ℤ) : g (y + 1) - g y = ((k + 1).factorial : ℤ) := by
    have ht := congrFun (fwdDiff_iter_eq_factorial (R := ℤ) (n := k + 1)) y
    rw [iterate_succ_apply'] at ht
    exact ht
  rw [mixed_eq]
  change g (x + ↑q) - g x = _
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.cast_succ, ← add_assoc, sub_eq_iff_eq_add.mp (hg (x + q)), add_mul, one_mul,
      sub_eq_iff_eq_add.mp ih]
    ring

private lemma int_smul_eq_mul (d x : ℤ) : d • x = d * x := by simp

private lemma gap_linear_comb (A B : Fin 11 → ℤ) (d e : ℤ) (f g : ℤ → ℤ) :
    gap A B (d • f + e • g) = d * gap A B f + e * gap A B g := by
  simp only [gap, Pi.add_apply, Pi.smul_apply, int_smul_eq_mul, sum_add_distrib, ← mul_sum]
  ring

private def primitiveStep (q : ℕ) (hq : 0 < q) (f : ℤ → ℤ) (x : ℤ) : ℤ :=
  if x < 0 then primitiveStep q hq f (x + q) - f x
  else if x < q then 0 else primitiveStep q hq f (x - q) + f (x - q)
termination_by (if x < 0 then (q : ℤ) - x else x).toNat
decreasing_by all_goals split_ifs <;> omega

private lemma fwdDiff_surjective {q : ℕ} (hq : 0 < q) :
    Surjective (Δ_[(q : ℤ)] : (ℤ → ℤ) → (ℤ → ℤ)) := by
  intro f
  refine ⟨primitiveStep q hq f, ?_⟩
  ext x
  change primitiveStep q hq f (x + q) - primitiveStep q hq f x = f x
  by_cases hx : x < 0
  · rw [primitiveStep.eq_1 q hq f x, ite_eq_left hx]
    ring
  · rw [primitiveStep.eq_1 q hq f (x + q), ite_eq_right (by omega),
      ite_eq_right (by omega), add_sub_cancel_right]
    ring

/-- Cancelling `d ∣ 9 * 11!` from `(3 : ℤ)^M ∣ d * z` loses at most `v_3(9 * 11!) = 6` powers of `3`. -/
private lemma pow3_cancel_nine_eleven_fact {M : ℕ} {d z : ℤ} (hM : 6 ≤ M)
    (hd : d ∣ 9 * (Nat.factorial 11 : ℤ)) (hdvd : (3 : ℤ) ^ M ∣ d * z) :
    (3 : ℤ) ^ (M - 6) ∣ z := by
  have hfac : (9 : ℤ) * (Nat.factorial 11 : ℤ) = (3 : ℤ) ^ 6 * 492800 := by decide
  have hdvd' : (3 : ℤ) ^ M ∣ (3 : ℤ) ^ 6 * (492800 * z) := by
    have h1 : d * z ∣ (9 * (Nat.factorial 11 : ℤ)) * z := mul_dvd_mul_right hd z
    rw [hfac, mul_assoc] at h1
    exact dvd_trans hdvd h1
  have hpow : (3 : ℤ) ^ M = (3 : ℤ) ^ 6 * (3 : ℤ) ^ (M - 6) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hdvd'
  have hcancel : (3 : ℤ) ^ (M - 6) ∣ 492800 * z :=
    (mul_dvd_mul_iff_left (by decide : (3 : ℤ) ^ 6 ≠ 0)).mp hdvd'
  have hcop : IsCoprime ((3 : ℤ) ^ (M - 6)) (492800 : ℤ) :=
    (show IsCoprime (492800 : ℤ) (3 : ℤ) from ⟨2, -328533, by norm_num⟩).pow_right.symm
  exact hcop.dvd_of_dvd_mul_left hcancel

private lemma zero_of_mixed_zero_mod {A B : Fin 11 → ℤ} (hm : ModMoments80 A B)
    {q k : ℕ} (hb : Balanced A B q) (hq9 : q ∣ 9) (hk : k ≤ 10)
    (f : ℤ → ℤ) (hf : mixed q k f = 0) :
    (3 : ℤ) ^ (80 - 6 * k) ∣ gap A B f := by
  induction k generalizing f with
  | zero =>
    have hz : gap A B f = 0 := hb _ (fun x => sub_eq_zero.mp (congrFun hf x))
    simp [hz]
  | succ k ih =>
    have hp : Periodic (mixed q k f) 1 := by
      unfold mixed at hf
      rw [iterate_succ_apply'] at hf
      exact fun x => sub_eq_zero.mp (congrFun hf x)
    let c := mixed q k f 0
    let d := (q : ℤ) * (k + 1).factorial
    let g : ℤ → ℤ := fun x => x ^ (k + 1)
    have hz : mixed q k (d • f + (-c) • g) = 0 := by
      ext x
      simp only [mixed, fwdDiff_add, fwdDiff_const_smul, fwdDiff_iter_add,
        fwdDiff_iter_const_smul, Pi.add_apply, Pi.smul_apply, int_smul_eq_mul,
        Pi.zero_apply]
      change d * mixed q k f x + -c * mixed q k (fun t => t ^ (k + 1)) x = 0
      rw [period_one_const hp x, mixed_monomial_int]
      change d * c + -c * d = 0
      ring
    have he := ih (by omega) _ hz
    rw [gap_linear_comb] at he
    have hg_dvd : (3 : ℤ) ^ (80 - 6 * k) ∣ -c * gap A B g := by
      have hm1 : (3 : ℤ) ^ 80 ∣ gap A B g := hm (k + 1) (by omega) (by omega)
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow 3 (by omega)) hm1) (-c)
    have hd_gap : (3 : ℤ) ^ (80 - 6 * k) ∣ d * gap A B f := by
      have hsub := dvd_sub he hg_dvd
      have hring : d * gap A B f + -c * gap A B g - (-c * gap A B g) = d * gap A B f := by ring
      rwa [hring] at hsub
    have hd_nine : d ∣ 9 * (Nat.factorial 11 : ℤ) := by
      refine mul_dvd_mul (Int.natCast_dvd_natCast.mpr hq9) ?_
      exact Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_factorial (by omega))
    have hcancel := pow3_cancel_nine_eleven_fact (by omega) hd_nine hd_gap
    have hexp : 80 - 6 * k - 6 = 80 - 6 * (k + 1) := by omega
    rwa [hexp] at hcancel

private lemma dvd_gap_of_mod_moments {A B : Fin 11 → ℤ} (hm : ModMoments80 A B)
    {q k : ℕ} (hb : Balanced A B q) (hq9 : q ∣ 9) (hq_pos : 0 < q) (hk : k ≤ 10)
    (f : ℤ → ℤ) (m : ℤ) (hm_pow : m ∣ (3 : ℤ) ^ 20)
    (hf : ∀ x, m ∣ mixed q k f x) :
    m ∣ gap A B f := by
  choose u hu using hf
  obtain ⟨g, hg⟩ := (((fwdDiff_surjective (q := 1) (by decide)).iterate k).comp
    (fwdDiff_surjective hq_pos)) u
  change mixed q k g = u at hg
  have hz : mixed q k ((1 : ℤ) • f + (-m) • g) = 0 := by
    ext x
    simp only [mixed, fwdDiff_add, fwdDiff_const_smul, fwdDiff_iter_add,
      fwdDiff_iter_const_smul, Pi.add_apply, Pi.smul_apply, int_smul_eq_mul,
      Pi.zero_apply]
    change 1 * mixed q k f x + -m * mixed q k g x = 0
    rw [hg, hu]
    ring
  have he := zero_of_mixed_zero_mod hm hb hq9 hk _ hz
  rw [gap_linear_comb, one_mul, neg_mul] at he
  have hm_he : m ∣ gap A B f + -(m * gap A B g) :=
    dvd_trans hm_pow (dvd_trans (pow_dvd_pow 3 (by omega : 20 ≤ 80 - 6 * k)) he)
  have hadd := dvd_add hm_he (dvd_mul_right m (gap A B g))
  have hring : gap A B f + -(m * gap A B g) + m * gap A B g = gap A B f := by ring
  rwa [hring] at hadd

private lemma balanced3_of_modMoments80 {A B : Fin 11 → ℤ} (hm : ModMoments80 A B) :
    Balanced A B 3 := by
  apply balanced_of_gap_hit (by decide)
  intro r
  have hdiff : ∀ x, (27 : ℤ) ∣ mixed 1 6 (hit 3 r) x := by
    intro x
    simpa using prime_power_difference Nat.prime_three 0 3 (hit 3 r) (hit_periodic 3 r) x
  have hdvd : (27 : ℤ) ∣ gap A B (hit 3 r) :=
    dvd_gap_of_mod_moments hm (balanced_one A B) (by decide) (by decide) (by decide)
      (hit 3 r) 27 (by decide) hdiff
  rw [gap_hit] at hdvd ⊢
  have hA := count_le A 3 r
  have hB := count_le B 3 r
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := Int.le_of_dvd (neg_pos.mpr hlt) (dvd_neg.mpr hdvd)
    omega
  · have := Int.le_of_dvd hgt hdvd
    omega

private lemma triple_step_nine {f : ℤ → ℤ} (hf : Periodic f 9) (x : ℤ) :
    (3 : ℤ) ∣ mixed 3 3 (Δ_[3] f) x := by
  have h : (3 : ℤ) ∣ Δ_[3] (Δ_[3] (Δ_[3] f)) x - mixed 3 3 (Δ_[3] f) x :=
    step_congruence Nat.prime_three 1 (Δ_[3] (Δ_[3] f)) x
  have ht : (3 : ℤ) ∣ Δ_[3] (Δ_[3] (Δ_[3] f)) x := by
    refine ⟨f (x + 3) - f (x + 6), ?_⟩
    have he := hf x
    simp only [fwdDiff]
    ring_nf at he ⊢
    rw [he]
    ring
  exact (dvd_sub_right ht).mp h

private lemma triplet_gap_modMoments80 {A B : Fin 11 → ℤ} (hm : ModMoments80 A B)
    (hb : Balanced A B 3) (r : ℤ) :
    (9 : ℤ) ∣ gap A B (hit 9 (r - 3)) - gap A B (hit 9 r) := by
  have hf : Periodic (hit 9 r) 9 := hit_periodic 9 r
  have hg : Periodic (Δ_[3] (hit 9 r)) 9 := by
    intro x
    simp only [fwdDiff, add_right_comm x (9 : ℤ) 3, hf x, hf (x + 3)]
  have he : gap A B (hit 9 (r - 3)) - gap A B (hit 9 r) = gap A B (Δ_[3] (hit 9 r)) := by
    have hs (x : ℤ) : hit 9 (r - 3) x = hit 9 r (x + 3) := by
      simp only [hit, show x - (r - 3) = x + 3 - r by ring]
    simp only [gap, hs, fwdDiff, sum_sub_distrib]
    ring
  rw [he]
  refine dvd_gap_of_mod_moments hm hb (by decide) (by decide) (by decide : 9 ≤ 10)
    (Δ_[3] (hit 9 r)) 9 (by decide) fun x => ?_
  obtain ⟨g, hg', he'⟩ := peel_period (p := 3) hg (triple_step_nine hf) 6
  rw [show 9 = 6 + 3 by decide, he', Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
  exact mul_dvd_mul_left (3 : ℤ) (prime_power_difference Nat.prime_three 1 1 g hg' x)

private lemma triple_sum_balanced3 {A B : Fin 11 → ℤ} (hb : Balanced A B 3) (r : ℤ) :
    gap A B (hit 9 r) + gap A B (hit 9 (r - 3)) + gap A B (hit 9 (r - 3 - 3)) = 0 := by
  have h : Periodic (fun x => hit 9 r x + hit 9 (r - 3) x + hit 9 (r - 3 - 3) x)
      (↑(3 : ℕ) : ℤ) := by
    intro x
    have hs (t : ℤ) : hit 9 t (x + 3) = hit 9 (t - 3) x := by
      simp only [hit, show x - (t - 3) = x + 3 - t by ring]
    have ht : hit 9 (r - 3 - 3) (x + 3) = hit 9 r x := by
      rw [← show hit 9 r (x + 9) = hit 9 r x from hit_periodic 9 r x]
      simp only [hit, show x + 3 - (r - 3 - 3) = x + 9 - r by ring]
    simp only [show (↑(3 : ℕ) : ℤ) = 3 by decide, ht, hs r, hs (r - 3)]
    ring
  have he := hb _ h
  simp only [gap, sum_add_distrib] at he ⊢
  omega

/-- Dichotomy for `ModMoments80 A B`: either `A, B` are balanced modulo `9` (so
`3^6 ∣ gap A B (t ↦ t^11)`), or some residue class `z` modulo `3` contains at least `6` entries
of `A` and at least `6` entries of `B`. -/
private lemma modMoments80_dichotomy {A B : Fin 11 → ℤ} (hm : ModMoments80 A B) :
    ((3 : ℤ) ^ 6 ∣ gap A B (fun t => t ^ 11)) ∨
      (∃ z : ℤ, 6 ≤ count A 3 z ∧ 6 ≤ count B 3 z) := by
  have hb3 := balanced3_of_modMoments80 hm
  by_cases hall9 : ∀ r : ℤ, gap A B (hit 9 r) = 0
  · left
    have hb9 : Balanced A B 9 := balanced_of_gap_hit (by decide) hall9
    refine dvd_gap_of_mod_moments hm hb9 (by decide) (by decide) le_rfl
      (fun t => t ^ 11) ((3 : ℤ) ^ 6) (pow_dvd_pow 3 (by decide)) fun x => ?_
    rw [mixed_monomial_int 9 10 x]
    decide
  · right
    obtain ⟨r, hr⟩ := not_forall.mp hall9
    by_contra hno
    have hlt6 : ∀ x : ℤ, count A 3 x < 6 := by
      intro x
      by_contra hge
      have h6 : 6 ≤ count A 3 x := le_of_not_gt hge
      exact hno ⟨x, h6, hb3.count_eq x ▸ h6⟩
    have hsmall : ∀ x : ℤ, -6 < gap A B (hit 9 x) ∧ gap A B (hit 9 x) < 6 := by
      intro x
      have hl := hlt6 x
      have ha := count_mono A x (by decide : 3 ∣ 9)
      have hc := count_mono B x (by decide : 3 ∣ 9)
      rw [← hb3.count_eq] at hc
      rw [gap_hit]
      omega
    have h1 := triplet_gap_modMoments80 hm hb3 r
    have h2 := triplet_gap_modMoments80 hm hb3 (r - 3)
    have h3 := triple_sum_balanced3 hb3 r
    have h4 := hsmall r
    have h5 := hsmall (r - 3)
    have h6 := hsmall (r - 3 - 3)
    omega

/-! ## Lifting Congruence Relations between `ℤ_[3]` and `ℤ` -/

private lemma prod_sub_dvd_of_pointwise {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (u v : ι → R) (d : R) (h : ∀ i ∈ s, d ∣ u i - v i) :
    d ∣ (∏ i ∈ s, u i) - ∏ i ∈ s, v i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_dvd : d ∣ u a - v a := h a (Finset.mem_insert_self a s)
    have hs_dvd : d ∣ (∏ i ∈ s, u i) - ∏ i ∈ s, v i :=
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hsplit : u a * (∏ i ∈ s, u i) - v a * (∏ i ∈ s, v i) =
        (u a - v a) * (∏ i ∈ s, u i) + v a * ((∏ i ∈ s, u i) - ∏ i ∈ s, v i) := by ring
    rw [hsplit]
    exact dvd_add (dvd_mul_of_dvd_left ha_dvd _) (dvd_mul_of_dvd_right hs_dvd _)

/-- **Universal Triadic Lower Bound over `ℤ_[3]`**:
For **every** size-11 ideal Prouhet–Tarry–Escott pair `(x, y)` over `ℤ_[3]` with constant `c`
(with **no** symmetry assumption), `(3 : ℤ_[3]) ^ 6 ∣ c`. -/
theorem padic3_pow_6_dvd_of_isIdealPtePolyPair11
    {x y : Fin 11 → ℤ_[3]} {c : ℤ_[3]} (h : IsIdealPtePolyPair x y c) :
    (3 : ℤ_[3]) ^ 6 ∣ c := by
  let A : Fin 11 → ℤ := fun i => ((x i).appr 80 : ℤ)
  let B : Fin 11 → ℤ := fun i => ((y i).appr 80 : ℤ)
  have hxA : ∀ i : Fin 11, (3 : ℤ_[3]) ^ 80 ∣ x i - (A i : ℤ_[3]) := by
    intro i
    simpa [A] using Ideal.mem_span_singleton.mp (PadicInt.appr_spec 80 (x i))
  have hyB : ∀ i : Fin 11, (3 : ℤ_[3]) ^ 80 ∣ y i - (B i : ℤ_[3]) := by
    intro i
    simpa [B] using Ideal.mem_span_singleton.mp (PadicInt.appr_spec 80 (y i))
  have hpow_congr : ∀ k : ℕ,
      (3 : ℤ_[3]) ^ 80 ∣
        (tuplePowerSum k x - tuplePowerSum k y) - ((gap A B (fun t => t ^ k) : ℤ) : ℤ_[3]) := by
    intro k
    have hrew : (tuplePowerSum k x - tuplePowerSum k y) -
        ((gap A B (fun t => t ^ k) : ℤ) : ℤ_[3]) =
        (∑ i : Fin 11, ((x i) ^ k - (A i : ℤ_[3]) ^ k)) -
          (∑ i : Fin 11, ((y i) ^ k - (B i : ℤ_[3]) ^ k)) := by
      simp only [tuplePowerSum, gap, Int.cast_sub, Int.cast_sum, Int.cast_pow, sum_sub_distrib]
      ring
    rw [hrew]
    refine dvd_sub (Finset.dvd_sum fun i _ => ?_) (Finset.dvd_sum fun i _ => ?_)
    · exact dvd_trans (hxA i) (sub_dvd_pow_sub_pow (x i) (A i : ℤ_[3]) k)
    · exact dvd_trans (hyB i) (sub_dvd_pow_sub_pow (y i) (B i : ℤ_[3]) k)
  have hmom := isIdealPtePolyPair_hasEqualPowerSumsUpTo h
  have hmod80 : ModMoments80 A B := by
    intro j hj1 hj10
    have hc_j := hpow_congr j
    rw [hmom j hj1 hj10, sub_self, zero_sub, dvd_neg] at hc_j
    exact (PadicInt.pow_p_dvd_int_iff 80 (gap A B (fun t => t ^ j))).mp hc_j
  rcases modMoments80_dichotomy hmod80 with hpow11 | ⟨z, hzA, hzB⟩
  · have h11 := isIdealPtePolyPair11_next_powerSum h
    have hc11 := hpow_congr 11
    rw [h11] at hc11
    have h6_diff : (3 : ℤ_[3]) ^ 6 ∣
        -(11 : ℤ_[3]) * c - ((gap A B (fun t => t ^ 11) : ℤ) : ℤ_[3]) :=
      dvd_trans (pow_dvd_pow (3 : ℤ_[3]) (by decide : 6 ≤ 80)) hc11
    have h6_gap : (3 : ℤ_[3]) ^ 6 ∣ ((gap A B (fun t => t ^ 11) : ℤ) : ℤ_[3]) :=
      (PadicInt.pow_p_dvd_int_iff 6 (gap A B (fun t => t ^ 11))).mpr hpow11
    have h6_11c : (3 : ℤ_[3]) ^ 6 ∣ (11 : ℤ_[3]) * c := by
      have hadd := dvd_add h6_diff h6_gap
      have hring : -(11 : ℤ_[3]) * c - ((gap A B (fun t => t ^ 11) : ℤ) : ℤ_[3]) +
          ((gap A B (fun t => t ^ 11) : ℤ) : ℤ_[3]) = -((11 : ℤ_[3]) * c) := by ring
      rw [hring, dvd_neg] at hadd
      exact hadd
    have hbez : (-265 : ℤ_[3]) * (11 : ℤ_[3]) + 4 * (3 : ℤ_[3]) ^ 6 = 1 := by norm_num
    have hc_eq : c = (-265 : ℤ_[3]) * ((11 : ℤ_[3]) * c) + (3 : ℤ_[3]) ^ 6 * (4 * c) := by
      calc
        c = 1 * c := (one_mul c).symm
        _ = ((-265 : ℤ_[3]) * (11 : ℤ_[3]) + 4 * (3 : ℤ_[3]) ^ 6) * c := by rw [← hbez]
        _ = (-265 : ℤ_[3]) * ((11 : ℤ_[3]) * c) + (3 : ℤ_[3]) ^ 6 * (4 * c) := by ring
    rw [hc_eq]
    exact dvd_add (dvd_mul_of_dvd_right h6_11c _) (dvd_mul_right _ _)
  · have hA_dvd : (3 : ℤ) ^ 6 ∣ ∏ i : Fin 11, (z - A i) := by
      have h1 : (3 : ℤ) ^ 6 ∣ ∏ i : Fin 11, (A i - z) :=
        dvd_trans (pow_dvd_pow (3 : ℤ) hzA) (count_dvd_product A 3 z)
      have hneg : (∏ i : Fin 11, (z - A i)) = -∏ i : Fin 11, (A i - z) := by
        have heq : (∏ i : Fin 11, (z - A i)) = ∏ i : Fin 11, ((-1 : ℤ) * (A i - z)) :=
          Finset.prod_congr rfl fun i _ => by ring
        rw [heq, Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
      rw [hneg, dvd_neg]
      exact h1
    have hB_dvd : (3 : ℤ) ^ 6 ∣ ∏ i : Fin 11, (z - B i) := by
      have h1 : (3 : ℤ) ^ 6 ∣ ∏ i : Fin 11, (B i - z) :=
        dvd_trans (pow_dvd_pow (3 : ℤ) hzB) (count_dvd_product B 3 z)
      have hneg : (∏ i : Fin 11, (z - B i)) = -∏ i : Fin 11, (B i - z) := by
        have heq : (∏ i : Fin 11, (z - B i)) = ∏ i : Fin 11, ((-1 : ℤ) * (B i - z)) :=
          Finset.prod_congr rfl fun i _ => by ring
        rw [heq, Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring
      rw [hneg, dvd_neg]
      exact h1
    let D : ℤ := (∏ i : Fin 11, (z - A i)) - ∏ i : Fin 11, (z - B i)
    have hD_dvd : (3 : ℤ_[3]) ^ 6 ∣ (D : ℤ_[3]) :=
      (PadicInt.pow_p_dvd_int_iff 6 D).mpr (dvd_sub hA_dvd hB_dvd)
    have hpt := isIdealPtePolyPair_to_pointwise h (z : ℤ_[3])
    have hcongr_D : (3 : ℤ_[3]) ^ 80 ∣ c - (D : ℤ_[3]) := by
      rw [← hpt]
      have hrew : ((∏ i : Fin 11, ((z : ℤ_[3]) - x i)) - ∏ i : Fin 11, ((z : ℤ_[3]) - y i)) -
          (D : ℤ_[3]) =
          ((∏ i : Fin 11, ((z : ℤ_[3]) - x i)) - ∏ i : Fin 11, ((z : ℤ_[3]) - (A i : ℤ_[3]))) -
          ((∏ i : Fin 11, ((z : ℤ_[3]) - y i)) - ∏ i : Fin 11, ((z : ℤ_[3]) - (B i : ℤ_[3]))) := by
        dsimp only [D]
        push_cast
        ring
      rw [hrew]
      refine dvd_sub
        (prod_sub_dvd_of_pointwise Finset.univ _ _ _ fun i _ => ?_)
        (prod_sub_dvd_of_pointwise Finset.univ _ _ _ fun i _ => ?_)
      · have : ((z : ℤ_[3]) - x i) - ((z : ℤ_[3]) - (A i : ℤ_[3])) = -(x i - (A i : ℤ_[3])) := by
          ring
        rw [this, dvd_neg]
        exact hxA i
      · have : ((z : ℤ_[3]) - y i) - ((z : ℤ_[3]) - (B i : ℤ_[3])) = -(y i - (B i : ℤ_[3])) := by
          ring
        rw [this, dvd_neg]
        exact hyB i
    have h6_cD : (3 : ℤ_[3]) ^ 6 ∣ c - (D : ℤ_[3]) :=
      dvd_trans (pow_dvd_pow (3 : ℤ_[3]) (by decide : 6 ≤ 80)) hcongr_D
    have hadd := dvd_add h6_cD hD_dvd
    rwa [sub_add_cancel] at hadd

end TruthMines.ProuhetTarryEscott11
