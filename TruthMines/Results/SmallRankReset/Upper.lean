module

public import TruthMines.Results.SmallRankReset.Potential
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Explicit Minimal Reset Words for Coprime `modular n r`

For `2 ≤ r < n` with `Nat.Coprime n r` (and `s = n % r`), we construct an explicit reset word of
the form `false :: w` resetting every state of `modular n r` to `0` in exact length
`(r - 1) * n + (n % r)`, matching the potential lower bound `modular_resetWord_length_ge`.

The construction runs in `r - 1` phases `d = 1, …, r - 1` starting from `[false]` at `(c, d) = (0, 1)`,
maintaining the exact equality `((false :: u).length : ℤ) = phi n r s c d` at every step.
-/

@[expose] public section

namespace TruthMines.Results.SmallRankReset

open Finset TruthMines.Core.Automata

lemma mod_pos_of_coprime {n r : ℕ} (hr : 2 ≤ r) (hcop : Nat.Coprime n r) :
    0 < n % r := by
  by_contra h0
  have hmod0 : n % r = 0 := by omega
  have hdvd_n : r ∣ n := Nat.dvd_of_mod_eq_zero hmod0
  have hdvd_one : r ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hdvd_n (Nat.dvd_refl r)
  have hr_le : r ≤ 1 := Nat.le_of_dvd (by omega) hdvd_one
  omega

lemma dvd_of_dvd_mul_mod {n r k : ℕ} (hcop : Nat.Coprime n r) (hdvd : r ∣ k * (n % r)) :
    r ∣ k := by
  have hkn : k * n = r * (k * (n / r)) + k * (n % r) := by
    have hdiv := (Nat.div_add_mod n r).symm
    calc
      k * n = k * (r * (n / r) + n % r) := by rw [← hdiv]
      _ = k * (r * (n / r)) + k * (n % r) := Nat.left_distrib k _ _
      _ = r * (k * (n / r)) + k * (n % r) := by rw [Nat.mul_left_comm]
  have hdvd_kn : r ∣ k * n := by
    rw [hkn]
    exact Nat.dvd_add (Nat.dvd_mul_right r _) hdvd
  exact hcop.symm.dvd_of_dvd_mul_right hdvd_kn

lemma progSet_full_eq_range {n r c : ℕ} (hr : 2 ≤ r) (hcop : Nat.Coprime n r) :
    progSet r (n % r) c r = Finset.range r := by
  have hr0 : 0 < r := by omega
  have hsub : progSet r (n % r) c r ⊆ Finset.range r := by
    intro y hy
    rcases mem_progSet_iff.mp hy with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hr0)
  have hinj : Set.InjOn (fun i => (c + i * (n % r)) % r) (Finset.range r : Set ℕ) := by
    intro i1 hi1 i2 hi2 heq
    have h1 : i1 < r := Finset.mem_range.mp hi1
    have h2 : i2 < r := Finset.mem_range.mp hi2
    have hcancel := mod_cancel_add_right (a := i1 * (n % r)) (b := i2 * (n % r)) (k := c) (by
      simpa [Nat.add_comm] using heq)
    by_cases hle : i1 ≤ i2
    · have hdiff : (i2 - i1) * (n % r) % r = 0 := by
        have hsum : (i1 * (n % r) + (i2 - i1) * (n % r)) % r = (i1 * (n % r) + 0) % r := by
          have hmul : i1 * (n % r) + (i2 - i1) * (n % r) = i2 * (n % r) := by
            rw [← Nat.right_distrib, show i1 + (i2 - i1) = i2 by omega]
          rw [hmul, add_zero, hcancel]
        have hc2 := mod_cancel_add_right (a := (i2 - i1) * (n % r)) (b := 0)
          (k := i1 * (n % r)) (by
            rw [Nat.add_comm ((i2 - i1) * (n % r)), Nat.add_comm 0]
            exact hsum)
        simpa [Nat.zero_mod] using hc2
      have hdvd : r ∣ i2 - i1 :=
        dvd_of_dvd_mul_mod hcop (Nat.dvd_of_mod_eq_zero hdiff)
      by_cases hzero : i2 - i1 = 0
      · omega
      · have hge : r ≤ i2 - i1 := Nat.le_of_dvd (by omega) hdvd
        omega
    · have hdiff : (i1 - i2) * (n % r) % r = 0 := by
        have hsum : (i2 * (n % r) + (i1 - i2) * (n % r)) % r = (i2 * (n % r) + 0) % r := by
          have hmul : i2 * (n % r) + (i1 - i2) * (n % r) = i1 * (n % r) := by
            rw [← Nat.right_distrib, show i2 + (i1 - i2) = i1 by omega]
          rw [hmul, add_zero, hcancel]
        have hc2 := mod_cancel_add_right (a := (i1 - i2) * (n % r)) (b := 0)
          (k := i2 * (n % r)) (by
            rw [Nat.add_comm ((i1 - i2) * (n % r)), Nat.add_comm 0]
            exact hsum)
        simpa [Nat.zero_mod] using hc2
      have hdvd : r ∣ i1 - i2 :=
        dvd_of_dvd_mul_mod hcop (Nat.dvd_of_mod_eq_zero hdiff)
      have hge : r ≤ i1 - i2 := Nat.le_of_dvd (by omega) hdvd
      omega
  have hcard : (progSet r (n % r) c r).card = (Finset.range r).card := by
    unfold progSet
    exact Finset.card_image_of_injOn hinj
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Prepending `false :: replicate t0 true` onto `false :: u` pulls back target-0 states along
`y ↦ ((y + t0) % n) % r`. -/
lemma prepend_macro_step {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    {u : List Bool} {S S' : Finset ℕ} (t0 : ℕ)
    (hu : ∀ q : Fin n, q.val % r ∈ S →
      (modular n r hr hrn).eval q (false :: u) = ⟨0, Nat.lt_trans hr hrn⟩)
    (hstep : ∀ y < r, y ∈ S' → ((y + t0) % n) % r ∈ S) :
    let u' := List.replicate t0 true ++ (false :: u)
    (false :: u').length = (false :: u).length + (t0 + 1) ∧
    (∀ q : Fin n, q.val % r ∈ S' →
      (modular n r hr hrn).eval q (false :: u') = ⟨0, Nat.lt_trans hr hrn⟩) := by
  intro u'
  constructor
  · simp [u']
    omega
  · intro q hq
    dsimp [u']
    rw [Automaton.eval_append]
    set y := q.val % r
    have hy : y < r := Nat.mod_lt q.val hr
    have hstep_q : (modular n r hr hrn).step q false = ⟨y, Nat.lt_trans hy hrn⟩ := rfl
    rw [hstep_q]
    apply hu
    rw [modular_eval_replicate_true]
    exact hstep y hy hq

lemma csVal_zero {r s : ℕ} (hs0 : 0 < s) (hs : s < r) :
    csVal r s 0 = r - s := by
  unfold csVal
  rw [zero_add, Nat.mod_eq_of_lt (by omega : r - s < r)]

lemma base_phase_one {n r : ℕ} (hr : 2 ≤ r) (hrn : r < n) (hs0 : 0 < n % r) :
    let hr0 : 0 < r := by omega
    let s := n % r
    ((false :: ([] : List Bool)).length : ℤ) = phi n r s 0 1 ∧
    (∀ q : Fin n, q.val % r ∈ progSet r s 0 1 →
      (modular n r hr0 hrn).eval q (false :: []) = ⟨0, Nat.lt_trans hr0 hrn⟩) := by
  intro hr0 s
  have hs : s < r := Nat.mod_lt n hr0
  have hcs0 : csVal r s 0 = r - s := csVal_zero hs0 hs
  constructor
  · unfold phi
    change (1 : ℤ) = ((1 : ℤ) - 1) * (n : ℤ) + ((1 : ℤ) - 1) -
      (((csVal r s 0 + 1 * s) % r : ℕ) : ℤ) + (((csVal r s 0 + 1 * s) / r : ℕ) : ℤ)
    rw [hcs0, show r - s + 1 * s = r by omega, Nat.mod_self, Nat.div_self hr0]
    omega
  · intro q hq
    rcases mem_progSet_iff.mp hq with ⟨i, hi, heq⟩
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Nat.zero_mul, add_zero, Nat.zero_mod] at heq
    apply Fin.ext
    simpa using heq.symm

lemma e0_ne_cs0 {n r d : ℕ} (hr : 2 ≤ r) (hcop : Nat.Coprime n r)
    (hd1 : 1 ≤ d) (hdr : d ≤ r - 1) :
    ((r - n % r) + d * (n % r)) % r ≠ r - n % r := by
  intro heq
  let s := n % r
  let W0 := ((r - s) + d * s) / r
  have hdiv : r * W0 + ((r - s) + d * s) % r = (r - s) + d * s :=
    Nat.div_add_mod ((r - s) + d * s) r
  have heq' : ((r - s) + d * s) % r = r - s := heq
  rw [heq'] at hdiv
  have hmul : d * s = r * W0 := by omega
  have hdvd : r ∣ d := dvd_of_dvd_mul_mod hcop ⟨W0, hmul⟩
  have hge : r ≤ d := Nat.le_of_dvd (by omega) hdvd
  omega

lemma prerotate_zero {n r d : ℕ} (hr : 2 ≤ r) (hrn : r < n) (hs0 : 0 < n % r)
    (_hd1 : 1 ≤ d) (_hdr : d ≤ r - 1)
    (he_gt : r - n % r < ((r - n % r) + d * (n % r)) % r) :
    let s := n % r
    let t_rot := r - s + 1
    let c1 := s - 1
    c1 < r ∧
    (csVal r s c1 + d * s) % r < csVal r s c1 ∧
    (∀ y < r, y ∈ progSet r s c1 d → ((y + t_rot) % n) % r ∈ progSet r s 0 d) ∧
    phi n r s c1 d = phi n r s 0 d + ((t_rot : ℤ) + 1) := by
  intro s t_rot c1
  have hr0 : 0 < r := by omega
  have hs : s < r := Nat.mod_lt n hr0
  have hc1_lt : c1 < r := by omega
  have hcs0 : csVal r s 0 = r - s := csVal_zero hs0 hs
  have hcs1 : csVal r s c1 = r - 1 := by
    dsimp [csVal, c1]
    rw [show s - 1 + r - s = r - 1 by omega, Nat.mod_eq_of_lt (by omega : r - 1 < r)]
  let W0 := ((r - s) + d * s) / r
  let e0 := ((r - s) + d * s) % r
  have he_gt' : r - s < e0 := he_gt
  have he0_lt : e0 < r := Nat.mod_lt _ hr0
  have hdiv0 : r * W0 + e0 = (r - s) + d * s := Nat.div_add_mod ((r - s) + d * s) r
  have hsum1 : (r - 1) + d * s = (e0 + s - 1 - r) + r * (W0 + 1) := by
    have hmul : r * (W0 + 1) = r * W0 + r := Nat.mul_succ r W0
    omega
  have he1_eq : ((r - 1) + d * s) % r = e0 + s - 1 - r := by
    rw [hsum1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : e0 + s - 1 - r < r)]
  have hW1_eq : ((r - 1) + d * s) / r = W0 + 1 := by
    rw [hsum1, Nat.add_mul_div_left _ _ hr0,
      Nat.div_eq_of_lt (by omega : e0 + s - 1 - r < r), zero_add]
  refine ⟨hc1_lt, ?_, ?_, ?_⟩
  · rw [hcs1, he1_eq]
    omega
  · intro y hy hmem
    rcases mem_progSet_iff.mp hmem with ⟨i, hi, heq⟩
    rw [mem_progSet_iff]
    have hyt_mod : (y + t_rot) % r = (i * s) % r := by
      rw [← heq]
      dsimp [c1, t_rot]
      rw [Nat.mod_add_mod, show s - 1 + i * s + (r - s + 1) = i * s + r by omega,
        Nat.add_mod_right]
    by_cases hyt : y + t_rot < n
    · refine ⟨i, hi, ?_⟩
      rw [Nat.mod_eq_of_lt hyt, zero_add, hyt_mod]
    · have hi_pos : 1 ≤ i := by
        by_contra hi0
        have hiz : i = 0 := by omega
        subst hiz
        simp only [Nat.zero_mul, add_zero] at heq
        have hy_val : y = s - 1 := by
          rw [← heq]
          dsimp [c1]
          exact Nat.mod_eq_of_lt (by omega : s - 1 < r)
        have : y + t_rot < n := by
          dsimp [t_rot]
          omega
        exact hyt this
      refine ⟨i - 1, by omega, ?_⟩
      have hmod_n : (y + t_rot) % n = y + t_rot - n := by
        have hdecomp : y + t_rot = (y + t_rot - n) + n := by
          dsimp [t_rot] at *
          omega
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by dsimp [t_rot] at *; omega)]
      rw [hmod_n, zero_add]
      have hcomb : ((y + t_rot - n) + s) % r = ((i - 1) * s + s) % r := by
        have hdiv_n := Nat.div_add_mod n r
        have hlhs : (y + t_rot - n) + s + r * (n / r) = y + t_rot := by
          dsimp [s, t_rot] at *
          omega
        have h1 : ((y + t_rot - n) + s) % r = (y + t_rot) % r := by
          conv_rhs => rw [← hlhs]
          rw [Nat.add_mul_mod_self_left]
        have hmul_i : i * s = (i - 1) * s + s := by
          cases hi_c : i with
          | zero => omega
          | succ m => simp [Nat.succ_mul]
        rw [h1, hyt_mod, hmul_i]
      exact (mod_cancel_add_right hcomb).symm
  · unfold phi
    change (((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) -
        (((csVal r s c1 + d * s) % r : ℕ) : ℤ) + (((csVal r s c1 + d * s) / r : ℕ) : ℤ)) =
      (((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) -
        (((csVal r s 0 + d * s) % r : ℕ) : ℤ) + (((csVal r s 0 + d * s) / r : ℕ) : ℤ)) +
        ((t_rot : ℤ) + 1)
    rw [hcs1, hcs0, he1_eq, hW1_eq]
    change ((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) - ((e0 + s - 1 - r : ℕ) : ℤ) +
        ((W0 + 1 : ℕ) : ℤ) =
      (((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) - (e0 : ℤ) + (W0 : ℤ)) +
        (((r - s + 1 : ℕ) : ℤ) + 1)
    omega

lemma expand_to_zero_mid {n r c d : ℕ} (hr : 2 ≤ r) (hrn : r < n) (hs0 : 0 < n % r)
    (hc : c < r) (_hd1 : 1 ≤ d) (_hdr : d < r - 1)
    (he_lt : (csVal r (n % r) c + d * (n % r)) % r < csVal r (n % r) c) :
    let s := n % r
    let cs := csVal r s c
    let t0 := n - (r - cs)
    (∀ y < r, y ∈ progSet r s 0 (d + 1) → ((y + t0) % n) % r ∈ progSet r s c d) ∧
    phi n r s 0 (d + 1) = phi n r s c d + ((t0 : ℤ) + 1) := by
  intro s cs t0
  have hr0 : 0 < r := by omega
  have hs : s < r := Nat.mod_lt n hr0
  have hcs : cs < r := csVal_lt hr0
  let W := (cs + d * s) / r
  let e := (cs + d * s) % r
  have he_lt' : e < cs := he_lt
  let j := r - cs
  have hj_bounds : 1 ≤ j ∧ j < r := by omega
  constructor
  · intro y hy hmem
    rcases mem_progSet_iff.mp hmem with ⟨k, hk, heq⟩
    simp only [zero_add] at heq
    rw [mem_progSet_iff]
    by_cases hyj : y < j
    · have hyt : y + t0 < n := by
        change y + (n - j) < n
        omega
      have hq : 1 ≤ n / r := Nat.div_pos (Nat.le_of_lt hrn) hr0
      have hdecomp : y + t0 = (y + (cs + s)) + r * (n / r - 1) := by
        have hdiv := Nat.div_add_mod n r
        have hmul : r * (n / r) = r * (n / r - 1) + r := by
          cases hqr : n / r with
          | zero => omega
          | succ m => simp [Nat.mul_succ]
        change y + (n - j) = (y + (cs + s)) + r * (n / r - 1)
        omega
      have hmod_val : ((y + t0) % n) % r = (c + k * s) % r := by
        rw [Nat.mod_eq_of_lt hyt, hdecomp, Nat.add_mul_mod_self_left, ← heq, Nat.mod_add_mod]
        rw [show k * s + (cs + s) = (cs + s) + k * s by omega]
        rw [Nat.add_mod (cs + s), csVal_add_s_mod hs hc, Nat.add_mod_mod]
      have hk_ne : k ≠ d := by
        intro hkd
        subst hkd
        have he_eq : e = cs + y := by
          dsimp [e]
          rw [Nat.add_mod, heq, Nat.mod_eq_of_lt hcs, Nat.mod_eq_of_lt (by omega : cs + y < r)]
        omega
      exact ⟨k, by omega, hmod_val.symm⟩
    · have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hkz : k = 0 := by omega
        subst hkz
        simp only [Nat.zero_mul, Nat.zero_mod] at heq
        omega
      refine ⟨k - 1, by omega, ?_⟩
      have hmod_n : (y + t0) % n = y - j := by
        have hdecomp : y + t0 = (y - j) + n := by
          change y + (n - j) = (y - j) + n
          omega
        conv_lhs => rw [hdecomp]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : y - j < n)]
      rw [hmod_n]
      have hyj_mod : (y - j) % r = (y + cs) % r := by
        have hadd : y + cs = (y - j) + r := by omega
        rw [hadd, Nat.add_mod_right]
      rw [hyj_mod, ← heq, Nat.mod_add_mod]
      have hmul_k : k * s = (k - 1) * s + s := by
        cases hk_c : k with
        | zero => omega
        | succ m => simp [Nat.succ_mul]
      rw [hmul_k, show (k - 1) * s + s + cs = (cs + s) + (k - 1) * s by omega]
      rw [Nat.add_mod (cs + s), csVal_add_s_mod hs hc, Nat.add_mod_mod]
  · have hcs0 : csVal r s 0 = r - s := csVal_zero hs0 hs
    have hdiv_A : r * W + e = cs + d * s := Nat.div_add_mod (cs + d * s) r
    have hmul_d1 : (d + 1) * s = d * s + s := Nat.succ_mul d s
    have hsum : csVal r s 0 + (d + 1) * s = (e + j) + r * W := by
      rw [hcs0]
      omega
    have he1 : (csVal r s 0 + (d + 1) * s) % r = e + j := by
      rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : e + j < r)]
    have hW1 : (csVal r s 0 + (d + 1) * s) / r = W := by
      rw [hsum, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt (by omega : e + j < r), zero_add]
    unfold phi
    change (((d + 1 : ℕ) : ℤ) - 1) * (n : ℤ) + (((d + 1 : ℕ) : ℤ) - 1) -
        (((csVal r s 0 + (d + 1) * s) % r : ℕ) : ℤ) +
        (((csVal r s 0 + (d + 1) * s) / r : ℕ) : ℤ) =
      (((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) - (e : ℤ) + (W : ℤ)) + ((t0 : ℤ) + 1)
    have hd_mul : (((d + 1 : ℕ) : ℤ) - 1) * (n : ℤ) = ((d : ℤ) - 1) * (n : ℤ) + (n : ℤ) := by
      push_cast
      linarith
    rw [he1, hW1, hd_mul]
    change ((d : ℤ) - 1) * (n : ℤ) + (n : ℤ) + (((d + 1 : ℕ) : ℤ) - 1) -
        ((e + j : ℕ) : ℤ) + (W : ℤ) =
      (((d : ℤ) - 1) * (n : ℤ) + ((d : ℤ) - 1) - (e : ℤ) + (W : ℤ)) +
        (((n - j : ℕ) : ℤ) + 1)
    omega

lemma expand_terminal {n r c : ℕ} (hr : 2 ≤ r) (hrn : r < n) (hcop : Nat.Coprime n r)
    (hc : c < r)
    (he_lt : (csVal r (n % r) c + (r - 1) * (n % r)) % r < csVal r (n % r) c) :
    let s := n % r
    let cs := csVal r s c
    let e := (cs + (r - 1) * s) % r
    let t0 := n - (r - 1 - e)
    (∀ y < r, ((y + t0) % n) % r ∈ progSet r s c (r - 1)) ∧
    phi n r s c (r - 1) + ((t0 : ℤ) + 1) = ((r - 1 : ℕ) : ℤ) * (n : ℤ) + (s : ℤ) := by
  intro s cs e t0
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := mod_pos_of_coprime hr hcop
  have hs : s < r := Nat.mod_lt n hr0
  have hcs : cs < r := csVal_lt hr0
  have he_lt' : e < cs := he_lt
  have hmul_r1 : (r - 1) * s + s = r * s := by
    cases hr_c : r with
    | zero => omega
    | succ m => simp [Nat.succ_mul]
  have hs_le_cs : s ≤ cs := by
    by_contra hlt
    have hdecomp : cs + (r - 1) * s = (r + cs - s) + r * (s - 1) := by
      have hmul_s : r * s = r * (s - 1) + r := by
        cases hs_c : s with
        | zero => omega
        | succ m => simp [Nat.mul_succ]
      omega
    have he_bad : e = r + cs - s := by
      dsimp [e]
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : r + cs - s < r)]
    omega
  have hdecomp_A : cs + (r - 1) * s = (cs - s) + r * s := by omega
  have he_val : e = cs - s := by
    dsimp [e]
    rw [hdecomp_A, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : cs - s < r)]
  have hW_val : (cs + (r - 1) * s) / r = s := by
    rw [hdecomp_A, Nat.add_mul_div_left _ _ hr0, Nat.div_eq_of_lt (by omega : cs - s < r), zero_add]
  let j := r - 1 - e
  have hj_bounds : 1 ≤ j ∧ j < r := by omega
  constructor
  · intro y hy
    let z := ((y + t0) % n) % r
    have hz_lt : z < r := Nat.mod_lt _ hr0
    have hz_mem : z ∈ progSet r s c r := by
      rw [progSet_full_eq_range hr hcop]
      exact Finset.mem_range.mpr hz_lt
    rcases mem_progSet_iff.mp hz_mem with ⟨k, hk, hkz⟩
    rw [mem_progSet_iff]
    have hk_ne : k ≠ r - 1 := by
      intro hkr
      subst hkr
      have hcr_eq : (c + (r - 1) * s) % r = cs := by
        have h1 : (c + (r - 1) * s) % r = ((cs + s) + (r - 1) * s) % r := by
          rw [Nat.add_mod (cs + s), csVal_add_s_mod hs hc, Nat.add_mod_mod]
        rw [h1, show (cs + s) + (r - 1) * s = cs + s * r by rw [Nat.mul_comm s r]; omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcs]
      have hz_eq_cs : z = cs := by rw [← hkz, hcr_eq]
      by_cases hyj : y < j
      · have hyt : y + t0 < n := by
          change y + (n - j) < n
          omega
        have hq : 1 ≤ n / r := Nat.div_pos (Nat.le_of_lt hrn) hr0
        have hyt_decomp : y + t0 = ((y + 1) + cs) + r * (n / r - 1) := by
          have hdiv := Nat.div_add_mod n r
          have hmul : r * (n / r) = r * (n / r - 1) + r := by
            cases hqr : n / r with
            | zero => omega
            | succ m => simp [Nat.mul_succ]
          change y + (n - j) = ((y + 1) + cs) + r * (n / r - 1)
          omega
        have hz_mod : ((y + 1) + cs) % r = (0 + cs) % r := by
          have hl : z = ((y + 1) + cs) % r := by
            dsimp [z]
            rw [Nat.mod_eq_of_lt hyt, hyt_decomp, Nat.add_mul_mod_self_left]
          rw [← hl, hz_eq_cs, zero_add, Nat.mod_eq_of_lt hcs]
        have hcancel := mod_cancel_add_right hz_mod
        rw [Nat.mod_eq_of_lt (by omega : y + 1 < r), Nat.zero_mod] at hcancel
        omega
      · have hmod_n : (y + t0) % n = y - j := by
          have hdecomp : y + t0 = (y - j) + n := by
            change y + (n - j) = (y - j) + n
            omega
          conv_lhs => rw [hdecomp]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : y - j < n)]
        have hz_val : z = y - j := by
          dsimp [z]
          rw [hmod_n, Nat.mod_eq_of_lt (by omega : y - j < r)]
        omega
    exact ⟨k, by omega, hkz⟩
  · unfold phi
    change ((((r - 1 : ℕ) : ℤ) - 1) * (n : ℤ) + (((r - 1 : ℕ) : ℤ) - 1) -
        (e : ℤ) + (((cs + (r - 1) * s) / r : ℕ) : ℤ)) + (((n - j : ℕ) : ℤ) + 1) =
      ((r - 1 : ℕ) : ℤ) * (n : ℤ) + (s : ℤ)
    have hr_mul : ((((r - 1 : ℕ) : ℤ) - 1) * (n : ℤ)) = ((r - 1 : ℕ) : ℤ) * (n : ℤ) - (n : ℤ) := by
      linarith
    rw [hW_val, hr_mul]
    dsimp [j]
    omega

/-- Induction across phases `d = 1, …, k` (`1 ≤ k ≤ r - 1`) reaching `(c, d) = (0, k)`
with exact word length `phi n r (n % r) 0 k`. -/
lemma reach_phase_zero {n r : ℕ} (hr : 2 ≤ r) (hrn : r < n) (hcop : Nat.Coprime n r) :
    ∀ k : ℕ, 1 ≤ k → k ≤ r - 1 →
      ∃ u : List Bool,
        ((false :: u).length : ℤ) = phi n r (n % r) 0 k ∧
        (∀ q : Fin n, q.val % r ∈ progSet r (n % r) 0 k →
          (modular n r (by omega) hrn).eval q (false :: u) = ⟨0, by omega⟩)
  | 0, hk1, _ => by omega
  | 1, _, _ => ⟨[], base_phase_one hr hrn (mod_pos_of_coprime hr hcop)⟩
  | d + 1 + 1, _, hkr => by
    set k := d + 1
    have hk1 : 1 ≤ k := by omega
    have hkr_lt : k < r - 1 := by omega
    have hr0 : 0 < r := by omega
    have hs0 : 0 < n % r := mod_pos_of_coprime hr hcop
    have hs : n % r < r := Nat.mod_lt n hr0
    rcases reach_phase_zero hr hrn hcop k hk1 (by omega) with ⟨u, hu_len, hu_eval⟩
    have hcs0 : csVal r (n % r) 0 = r - n % r := csVal_zero hs0 hs
    have hne : ((r - n % r) + k * (n % r)) % r ≠ r - n % r :=
      e0_ne_cs0 hr hcop hk1 (by omega)
    by_cases he_lt : ((r - n % r) + k * (n % r)) % r < r - n % r
    · have he_lt0 : (csVal r (n % r) 0 + k * (n % r)) % r < csVal r (n % r) 0 := by
        rwa [hcs0]
      have hexp := expand_to_zero_mid (c := 0) (d := k) hr hrn hs0 hr0 hk1 hkr_lt he_lt0
      let t0 := n - (r - csVal r (n % r) 0)
      have hprep := prepend_macro_step hr0 hrn t0 hu_eval hexp.1
      refine ⟨List.replicate t0 true ++ (false :: u), ?_, hprep.2⟩
      rw [hprep.1]
      push_cast
      rw [hu_len, hexp.2]
    · have he_gt : r - n % r < ((r - n % r) + k * (n % r)) % r := by omega
      have hrot := prerotate_zero (d := k) hr hrn hs0 hk1 (by omega) he_gt
      let t_rot := r - n % r + 1
      let c1 := n % r - 1
      have hprep1 := prepend_macro_step hr0 hrn t_rot hu_eval hrot.2.2.1
      let u1 := List.replicate t_rot true ++ (false :: u)
      have hu1_len : ((false :: u1).length : ℤ) = phi n r (n % r) c1 k := by
        change ((false :: (List.replicate t_rot true ++ (false :: u))).length : ℤ) = _
        rw [hprep1.1]
        push_cast
        rw [hu_len, hrot.2.2.2]
      have hexp := expand_to_zero_mid (c := c1) (d := k) hr hrn hs0 hrot.1 hk1 hkr_lt hrot.2.1
      let t0 := n - (r - csVal r (n % r) c1)
      have hprep2 := prepend_macro_step hr0 hrn t0 hprep1.2 hexp.1
      refine ⟨List.replicate t0 true ++ (false :: u1), ?_, hprep2.2⟩
      rw [hprep2.1]
      push_cast
      rw [hu1_len, hexp.2]

/-- Whenever `2 ≤ r < n` and `Nat.Coprime n r`, `modular n r` admits a reset word starting with
`false` of exact length `(r - 1) * n + n % r`. -/
theorem modular_exists_resetWord {n r : ℕ} (hr : 2 ≤ r) (hrn : r < n)
    (hcop : Nat.Coprime n r) :
    ∃ w : List Bool,
      (false :: w).length = (r - 1) * n + n % r ∧
      (modular n r (by omega) hrn).IsResetWord (false :: w) := by
  have hr0 : 0 < r := by omega
  have hs0 : 0 < n % r := mod_pos_of_coprime hr hcop
  have hs : n % r < r := Nat.mod_lt n hr0
  rcases reach_phase_zero hr hrn hcop (r - 1) (by omega) le_rfl with ⟨u, hu_len, hu_eval⟩
  have hcs0 : csVal r (n % r) 0 = r - n % r := csVal_zero hs0 hs
  have hne : ((r - n % r) + (r - 1) * (n % r)) % r ≠ r - n % r :=
    e0_ne_cs0 hr hcop (by omega) le_rfl
  have hfinish : ∀ (c : ℕ) (hc : c < r)
      (he_lt : (csVal r (n % r) c + (r - 1) * (n % r)) % r < csVal r (n % r) c)
      (u_fin : List Bool)
      (hlen : ((false :: u_fin).length : ℤ) = phi n r (n % r) c (r - 1))
      (heval : ∀ q : Fin n, q.val % r ∈ progSet r (n % r) c (r - 1) →
        (modular n r hr0 hrn).eval q (false :: u_fin) = ⟨0, by omega⟩),
      ∃ w : List Bool,
        (false :: w).length = (r - 1) * n + n % r ∧
        (modular n r hr0 hrn).IsResetWord (false :: w) := by
    intro c hc he_lt u_fin hlen heval
    have hterm := expand_terminal hr hrn hcop hc he_lt
    let e := (csVal r (n % r) c + (r - 1) * (n % r)) % r
    let t0 := n - (r - 1 - e)
    have hprep := prepend_macro_step (S' := Finset.range r) hr0 hrn t0 heval
      (fun y hy _ => hterm.1 y hy)
    refine ⟨List.replicate t0 true ++ (false :: u_fin), ?_, ⟨⟨0, by omega⟩, fun q => ?_⟩⟩
    · have hlen_z : ((false :: (List.replicate t0 true ++ (false :: u_fin))).length : ℤ) =
          (((r - 1) * n + n % r : ℕ) : ℤ) := by
        rw [hprep.1]
        push_cast
        rw [hlen, hterm.2]
        omega
      exact_mod_cast hlen_z
    · exact hprep.2 q (Finset.mem_range.mpr (Nat.mod_lt q.val hr0))
  by_cases he_lt : ((r - n % r) + (r - 1) * (n % r)) % r < r - n % r
  · have he_lt0 : (csVal r (n % r) 0 + (r - 1) * (n % r)) % r < csVal r (n % r) 0 := by
      rwa [hcs0]
    exact hfinish 0 hr0 he_lt0 u hu_len hu_eval
  · have he_gt : r - n % r < ((r - n % r) + (r - 1) * (n % r)) % r := by omega
    have hrot := prerotate_zero (d := r - 1) hr hrn hs0 (by omega) le_rfl he_gt
    let t_rot := r - n % r + 1
    let c1 := n % r - 1
    have hprep1 := prepend_macro_step hr0 hrn t_rot hu_eval hrot.2.2.1
    let u1 := List.replicate t_rot true ++ (false :: u)
    have hu1_len : ((false :: u1).length : ℤ) = phi n r (n % r) c1 (r - 1) := by
      change ((false :: (List.replicate t_rot true ++ (false :: u))).length : ℤ) = _
      rw [hprep1.1]
      push_cast
      rw [hu_len, hrot.2.2.2]
    exact hfinish c1 hrot.1 hrot.2.1 u1 hu1_len hprep1.2

end TruthMines.Results.SmallRankReset
