module

public import TruthMines.Results.SymmetricCompositeDegree.PeriodDegree
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Base-`q` Period–Degree Bound (`2 · deg_q(f) ≥ n ∨ q · deg_q(f) ≥ (q - 1) · π_q(f)`)

Formalizes Sun, Sun, Wang, Wu, Xia, and Zheng's Lemma 7 (`arXiv:1910.12458v3`, Section 4.2 = ICALP
2020, Lemma 4.5) via binomial-expansion Boolean rigidity and Frobenius stride differences over
`ℤ/qℤ`:

* when `2 * D < n` (`D ≥ deg_q(f)`), let `d` (`1 ≤ d ≤ D`) be the top nonzero Mahler index of
  `G₀ = boolVal q ∘ F` on `{0, …, n}` and extend `G := mahlerEval G₀ d : ℕ → ZMod q` to all of `ℕ`;
* by the discrete Leibniz rule, `Δ^{2d + 1}(G² - G) = 0`, and vanishing of `G² - G` on
  `{0, …, 2d} ⊆ {0, …, n}` forces `G(x) ∈ {0, 1}` for *every* `x ∈ ℕ`;
* setting `t := ⌊log_q d⌋ + 1` (`B := q^{t - 1} ≤ d < q^t`), Lucas's theorem gives `q^t`-periodicity
  of `G` (hence `IsPeriodOn n F (q^t)`), while `d < (q - 1) B` would force
  `0 = (Δ^{(q - 1) B} G)(x) = ∑_{j = 0}^{q - 1} G(x + j B)` in `ℤ/qℤ`, making every `{0, 1}` block
  constant (`G(x + B) = G(x)`), contradicting `(Δ^d G)(0) ≠ 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.SymmetricCompositeDegree

open Finset

/-! ### Finite-difference calculus on `ℕ → R` -/

private lemma fwdDiff_zero_fn {R : Type*} [CommRing R] (k x : ℕ) :
    fwdDiff k (fun _ : ℕ => (0 : R)) x = 0 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, ih (x + 1), ih x, sub_zero]

private lemma fwdDiff_add_fn {R : Type*} [CommRing R] (k : ℕ) (U V : ℕ → R) (x : ℕ) :
    fwdDiff k (fun y => U y + V y) x = fwdDiff k U x + fwdDiff k V x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, ih (x + 1), ih x]
    ring

private lemma fwdDiff_sub_fn {R : Type*} [CommRing R] (k : ℕ) (U V : ℕ → R) (x : ℕ) :
    fwdDiff k (fun y => U y - V y) x = fwdDiff k U x - fwdDiff k V x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, ih (x + 1), ih x]
    ring

private lemma fwdDiff_const_mul {R : Type*} [CommRing R] (k : ℕ) (c : R) (U : ℕ → R) (x : ℕ) :
    fwdDiff k (fun y => c * U y) x = c * fwdDiff k U x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, ih (x + 1), ih x]
    ring

private lemma fwdDiff_sum_fn {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (k : ℕ)
    (U : ι → ℕ → R) (x : ℕ) :
    fwdDiff k (fun y => ∑ i ∈ s, U i y) x = ∑ i ∈ s, fwdDiff k (U i) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, ih (x + 1), ih x, ← sum_sub_distrib]

private lemma fwdDiff_shift {R : Type*} [CommRing R] (k : ℕ) (U : ℕ → R) (x : ℕ) :
    fwdDiff k (fun y => U (y + 1)) x = fwdDiff k U (x + 1) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [fwdDiff, ih (x + 1), ih x]

private lemma fwdDiff_add_order_right {R : Type*} [CommRing R] (v u : ℕ) (U : ℕ → R) (x : ℕ) :
    fwdDiff (v + u) U x = fwdDiff u (fwdDiff v U) x := by
  induction u generalizing x with
  | zero => rfl
  | succ u ih =>
    rw [Nat.add_succ]
    simp only [fwdDiff]
    rw [ih (x + 1), ih x]

private lemma fwdDiff_add_order {R : Type*} [CommRing R] (u v : ℕ) (U : ℕ → R) (x : ℕ) :
    fwdDiff (u + v) U x = fwdDiff u (fwdDiff v U) x := by
  rw [Nat.add_comm u v]
  exact fwdDiff_add_order_right v u U x

private lemma fwdDiff_choose_le {R : Type*} [CommRing R] (k : ℕ) :
    ∀ {i : ℕ} (x : ℕ), k ≤ i →
      fwdDiff k (fun y => (y.choose i : R)) x = (x.choose (i - k) : R) := by
  induction k with
  | zero =>
    intro i x _
    simp [fwdDiff]
  | succ k ih =>
    intro i x hki
    rcases i with _ | j
    · omega
    · rw [← fwdDiff_shift_step]
      have hstep :
          (fun y : ℕ => (((y + 1).choose (j + 1) : R) - (y.choose (j + 1) : R))) =
            fun y : ℕ => (y.choose j : R) := by
        funext y
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring
      rw [hstep, ih x (by omega), Nat.succ_sub_succ]

private lemma fwdDiff_choose_gt {R : Type*} [CommRing R] {k i : ℕ} (hik : i < k) (x : ℕ) :
    fwdDiff k (fun y => (y.choose i : R)) x = 0 := by
  have h1 : ∀ z : ℕ, fwdDiff (i + 1) (fun y => (y.choose i : R)) z = 0 := by
    intro z
    simp only [fwdDiff]
    rw [fwdDiff_choose_le i (z + 1) (le_refl i), fwdDiff_choose_le i z (le_refl i)]
    simp
  have hsplit : k = (k - (i + 1)) + (i + 1) := by omega
  rw [hsplit, fwdDiff_add_order]
  have hEq : fwdDiff (i + 1) (fun y => (y.choose i : R)) = fun _ => (0 : R) := funext h1
  rw [hEq, fwdDiff_zero_fn]

private lemma fwdDiff_mahlerEval_top {R : Type*} [CommRing R] (G₀ : ℕ → R) (d : ℕ) :
    fwdDiff d (mahlerEval G₀ d) 0 = fwdDiff d G₀ 0 := by
  unfold mahlerEval
  rw [fwdDiff_sum_fn, sum_range_succ]
  have hlow :
      (∑ i ∈ range d, fwdDiff d (fun y => fwdDiff i G₀ 0 * (y.choose i : R)) 0) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [fwdDiff_const_mul, fwdDiff_choose_gt (mem_range.mp hi), mul_zero]
  rw [hlow, zero_add, fwdDiff_const_mul, fwdDiff_choose_le d 0 (le_refl d)]
  simp

private lemma fwdDiff_mahlerEval_gt {R : Type*} [CommRing R] (G₀ : ℕ → R) (d x : ℕ) :
    fwdDiff (d + 1) (mahlerEval G₀ d) x = 0 := by
  unfold mahlerEval
  rw [fwdDiff_sum_fn]
  refine sum_eq_zero fun i hi => ?_
  rw [fwdDiff_const_mul, fwdDiff_choose_gt (mem_range.mp hi), mul_zero]

private lemma fwdDiff_mul_eq_zero_aux {R : Type*} [CommRing R] (s : ℕ) :
    ∀ (a b : ℕ) (U V : ℕ → R), a + b = s →
      (∀ x : ℕ, fwdDiff (a + 1) U x = 0) →
      (∀ x : ℕ, fwdDiff (b + 1) V x = 0) →
      ∀ x : ℕ, fwdDiff (s + 1) (fun y => U y * V y) x = 0 := by
  refine Nat.strong_induction_on s fun s ih => ?_
  intro a b U V hab hU hV x
  rw [← fwdDiff_shift_step]
  have hleib :
      (fun y : ℕ => U (y + 1) * V (y + 1) - U y * V y) =
        fun y : ℕ => U (y + 1) * (V (y + 1) - V y) + (U (y + 1) - U y) * V y := by
    funext y
    ring
  rw [hleib, fwdDiff_add_fn]
  have hterm1 : fwdDiff s (fun y => U (y + 1) * (V (y + 1) - V y)) x = 0 := by
    rcases b with _ | b'
    · have hV0 : (fun y : ℕ => U (y + 1) * (V (y + 1) - V y)) = fun _ => (0 : R) := by
        funext y
        have hz : V (y + 1) - V y = 0 := hV y
        rw [hz, mul_zero]
      rw [hV0, fwdDiff_zero_fn]
    · have hs : s = (a + b') + 1 := by omega
      rw [hs]
      refine ih (a + b') (by omega) a b' _ _ rfl ?_ ?_ x
      · intro z
        rw [fwdDiff_shift]
        exact hU (z + 1)
      · intro z
        rw [fwdDiff_shift_step]
        exact hV z
  have hterm2 : fwdDiff s (fun y => (U (y + 1) - U y) * V y) x = 0 := by
    rcases a with _ | a'
    · have hU0 : (fun y : ℕ => (U (y + 1) - U y) * V y) = fun _ => (0 : R) := by
        funext y
        have hz : U (y + 1) - U y = 0 := hU y
        rw [hz, zero_mul]
      rw [hU0, fwdDiff_zero_fn]
    · have hs : s = (a' + b) + 1 := by omega
      rw [hs]
      refine ih (a' + b) (by omega) a' b _ _ rfl ?_ hV x
      intro z
      rw [fwdDiff_shift_step]
      exact hU z
  rw [hterm1, hterm2, add_zero]

private lemma eq_zero_of_fwdDiff_zero_of_prefix_zero {R : Type*} [CommRing R] {H : ℕ → R} {M : ℕ}
    (hpref : ∀ x : ℕ, x ≤ M → H x = 0)
    (htop : ∀ x : ℕ, fwdDiff (M + 1) H x = 0) :
    ∀ x : ℕ, H x = 0 := by
  have hlow : ∀ k : ℕ, ∀ r : ℕ, r + k ≤ M → fwdDiff k H r = 0 := by
    intro k
    induction k with
    | zero =>
      intro r hr
      exact hpref r (by omega)
    | succ k ih =>
      intro r hr
      simp only [fwdDiff]
      rw [ih (r + 1) (by omega), ih r (by omega), sub_self]
  have hall0 : ∀ k : ℕ, fwdDiff k H 0 = 0 := by
    intro k
    rcases le_or_gt k M with hkM | hMk
    · exact hlow k 0 (by omega)
    · have hsplit : k = (k - (M + 1)) + (M + 1) := by omega
      rw [hsplit, fwdDiff_add_order]
      have hEq : fwdDiff (M + 1) H = fun _ => (0 : R) := funext htop
      rw [hEq, fwdDiff_zero_fn]
  intro x
  rw [newton_mahler_exact x H]
  refine sum_eq_zero fun i _ => ?_
  rw [hall0 i, zero_mul]

/-! ### Lucas periodicity and Frobenius stride differences over `ℤ/qℤ` -/

private lemma choose_add_prime_pow_eq {q : ℕ} (hq : Nat.Prime q) (s : ℕ) :
    ∀ {i : ℕ} (x : ℕ), i < q ^ s → ((x + q ^ s).choose i : ZMod q) = (x.choose i : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  induction s with
  | zero =>
    intro i x hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp
  | succ s ih =>
    intro i x hi
    have hmod : (x + q ^ (s + 1)) % q = x % q := by
      rw [pow_succ, Nat.add_mul_mod_self_right]
    have hdiv : (x + q ^ (s + 1)) / q = x / q + q ^ s := by
      rw [pow_succ, Nat.add_mul_div_right _ _ hq.pos]
    have hidiv : i / q < q ^ s := by
      rw [pow_succ'] at hi
      exact Nat.div_lt_of_lt_mul hi
    have hL1 :=
      (ZMod.natCast_eq_natCast_iff ((x + q ^ (s + 1)).choose i)
        (((x + q ^ (s + 1)) % q).choose (i % q) * ((x + q ^ (s + 1)) / q).choose (i / q)) q).mpr
        (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := x + q ^ (s + 1)) (k := i) (p := q))
    have hL2 :=
      (ZMod.natCast_eq_natCast_iff (x.choose i)
        ((x % q).choose (i % q) * (x / q).choose (i / q)) q).mpr
        (Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := x) (k := i) (p := q))
    rw [hL1, hL2, hmod, hdiv, Nat.cast_mul, Nat.cast_mul, ih (x / q) hidiv]

private lemma fwdDiff_prime_eq_sub {q : ℕ} (hq : Nat.Prime q) (W : ℕ → ZMod q) (x : ℕ) :
    fwdDiff q W x = W (x + q) - W x := by
  rw [fwdDiff_eq_alternating_sum, sum_range_succ]
  have hqsplit : q = (q - 1) + 1 := (Nat.sub_add_cancel hq.pos).symm
  have hrange : range q = range ((q - 1) + 1) := congrArg range hqsplit
  rw [hrange, sum_range_succ']
  have hmid :
      (∑ j ∈ range (q - 1),
        (-1 : ZMod q) ^ (q - (j + 1)) * ((q.choose (j + 1)) : ZMod q) * W (x + (j + 1))) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    have hdvd : q ∣ q.choose (j + 1) := hq.dvd_choose_self (by omega) (by omega)
    have hcz : ((q.choose (j + 1)) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    rw [hcz, mul_zero, zero_mul]
  have hneg1 : (-1 : ZMod q) ^ q = -1 := by
    rcases hq.eq_two_or_odd' with rfl | hodd
    · decide
    · exact hodd.neg_one_pow
  rw [hmid, zero_add]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero, Nat.sub_self,
    pow_zero, Nat.choose_self, one_mul, hneg1]
  ring

private lemma fwdDiff_mul_of_step {R : Type*} [CommRing R] {B : ℕ}
    (hB : ∀ (V : ℕ → R) (z : ℕ), fwdDiff B V z = V (z + B) - V z) (k : ℕ) :
    ∀ (U : ℕ → R) (x : ℕ), fwdDiff (B * k) U x = fwdDiff k (fun y => U (x + y * B)) 0 := by
  induction k with
  | zero =>
    intro U x
    simp [fwdDiff]
  | succ k ih =>
    intro U x
    rw [Nat.mul_succ, fwdDiff_add_order (B * k) B U x]
    have hBU : fwdDiff B U = fun z => U (z + B) - U z := funext (hB U)
    rw [hBU, ih (fun z => U (z + B) - U z) x]
    have hfn :
        (fun y : ℕ => U (x + y * B + B) - U (x + y * B)) =
          fun y : ℕ => U (x + (y + 1) * B) - U (x + y * B) := by
      funext y
      have hEq : x + y * B + B = x + (y + 1) * B := by ring
      rw [hEq]
    rw [hfn]
    exact fwdDiff_shift_step k (fun y => U (x + y * B)) 0

private lemma fwdDiff_prime_pow_eq_sub {q : ℕ} (hq : Nat.Prime q) (s : ℕ) :
    ∀ (U : ℕ → ZMod q) (x : ℕ), fwdDiff (q ^ s) U x = U (x + q ^ s) - U x := by
  induction s with
  | zero =>
    intro U x
    simp [fwdDiff]
  | succ s ih =>
    intro U x
    rw [pow_succ, fwdDiff_mul_of_step ih q U x, fwdDiff_prime_eq_sub hq]
    simp [Nat.mul_comm]

private lemma alt_choose_pred_prime_eq_one {q : ℕ} (hq : Nat.Prime q) :
    ∀ j : ℕ, j < q → (-1 : ZMod q) ^ (q - 1 - j) * (((q - 1).choose j) : ZMod q) = 1 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    rcases hq.eq_two_or_odd' with rfl | hodd
    · decide
    · have heven : Even (q - 1) := by
        rcases hodd with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      exact heven.neg_one_pow
  | succ j ih =>
    intro hjq
    have hprev := ih (by omega)
    have hdvd : q ∣ q.choose (j + 1) := hq.dvd_choose_self (by omega) hjq
    have hsum0 : ((q.choose (j + 1)) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    have hpas : q.choose (j + 1) = (q - 1).choose j + (q - 1).choose (j + 1) := by
      have hq1 : (q - 1) + 1 = q := Nat.sub_add_cancel hq.pos
      simpa [hq1] using Nat.choose_succ_succ (q - 1) j
    rw [hpas, Nat.cast_add] at hsum0
    have hnext : (((q - 1).choose (j + 1)) : ZMod q) = -(((q - 1).choose j) : ZMod q) :=
      eq_neg_of_add_eq_zero_right hsum0
    have hpow : (-1 : ZMod q) ^ (q - 1 - j) = -((-1 : ZMod q) ^ (q - 1 - (j + 1))) := by
      have hsub : q - 1 - j = (q - 1 - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hpow] at hprev
    calc
      (-1 : ZMod q) ^ (q - 1 - (j + 1)) * (((q - 1).choose (j + 1)) : ZMod q)
        = (-1 : ZMod q) ^ (q - 1 - (j + 1)) * (-(((q - 1).choose j) : ZMod q)) := by rw [hnext]
      _ = -((-1 : ZMod q) ^ (q - 1 - (j + 1))) * (((q - 1).choose j) : ZMod q) := by ring
      _ = 1 := hprev

/-- Base-`q` period–degree theorem (Sun et al., ICALP 2020, Lemma 4.5 / `arXiv:1910.12458v3`,
Lemma 7): if `F : ℕ → Bool` is non-constant on `{0, …, n}` and `(Δ^k (boolVal q ∘ F))(0) = 0` for
all `D < k ≤ n`, then either `n ≤ 2 * D`, or there exists `t : ℕ` such that `F` is `q^t`-periodic
on `{0, …, n}` and `(q - 1) * q ^ t ≤ q * D`. -/
theorem base_prime_degree_or_period {q n D : ℕ} {F : ℕ → Bool}
    (hq : Nat.Prime q)
    (hnc : ∃ a ≤ n, ∃ b ≤ n, F a ≠ F b)
    (hfwd0 : ∀ k : ℕ, D < k → k ≤ n → fwdDiff k (fun u => boolVal q (F u)) 0 = 0) :
    n ≤ 2 * D ∨ ∃ t : ℕ, IsPeriodOn n F (q ^ t) ∧ (q - 1) * q ^ t ≤ q * D := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  rcases le_or_gt n (2 * D) with hhalf | hlt_half
  · exact Or.inl hhalf
  · right
    let G₀ : ℕ → ZMod q := fun u => boolVal q (F u)
    let supp : Finset ℕ := (Finset.Icc 1 (min D n)).filter fun k => fwdDiff k G₀ 0 ≠ 0
    have hsupp_ne : supp.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ k : ℕ, 0 < k → k ≤ n → fwdDiff k G₀ 0 = 0 := by
        intro k hk0 hkn
        rcases le_or_gt k D with hkD | hDk
        · by_contra hne
          have hmem : k ∈ supp :=
            mem_filter.mpr ⟨mem_Icc.mpr ⟨hk0, le_min hkD hkn⟩, hne⟩
          rw [hempty] at hmem
          exact notMem_empty k hmem
        · exact hfwd0 k hDk hkn
      rcases hnc with ⟨a, ha, b, hb, hab⟩
      have hGa : G₀ a = G₀ 0 := by
        simpa [mahlerEval, fwdDiff] using eq_mahlerEval_of_fwdDiff_zero ha hall0
      have hGb : G₀ b = G₀ 0 := by
        simpa [mahlerEval, fwdDiff] using eq_mahlerEval_of_fwdDiff_zero hb hall0
      exact hab (boolVal_injective_of_prime hq (hGa.trans hGb.symm))
    let d : ℕ := supp.max' hsupp_ne
    have hd_mem : d ∈ supp := max'_mem supp hsupp_ne
    have hd_pos : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd_mem).1).1
    have hd_le_min : d ≤ min D n := (mem_Icc.mp (mem_filter.mp hd_mem).1).2
    have hd_le_D : d ≤ D := le_trans hd_le_min (min_le_left D n)
    have hd_nonzero : fwdDiff d G₀ 0 ≠ 0 := (mem_filter.mp hd_mem).2
    have hzero_above_d : ∀ k : ℕ, d < k → k ≤ n → fwdDiff k G₀ 0 = 0 := by
      intro k hdk hkn
      rcases le_or_gt k D with hkD | hDk
      · by_contra hne
        have hk_mem : k ∈ supp :=
          mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, le_min hkD hkn⟩, hne⟩
        exact Nat.not_le_of_gt hdk (le_max' supp k hk_mem)
      · exact hfwd0 k hDk hkn
    let G : ℕ → ZMod q := mahlerEval G₀ d
    have hG_agree : ∀ x : ℕ, x ≤ n → G x = G₀ x := fun x hx =>
      (eq_mahlerEval_of_fwdDiff_zero hx hzero_above_d).symm
    have hG_top_ne : fwdDiff d G 0 ≠ 0 := by
      rw [fwdDiff_mahlerEval_top]
      exact hd_nonzero
    have hG_deg : ∀ x : ℕ, fwdDiff (d + 1) G x = 0 := fwdDiff_mahlerEval_gt G₀ d
    have hG_bool_all : ∀ x : ℕ, G x = 0 ∨ G x = 1 := by
      let H : ℕ → ZMod q := fun y => G y * G y - G y
      have hH_pref : ∀ x : ℕ, x ≤ 2 * d → H x = 0 := by
        intro x hx
        have hxn : x ≤ n := by omega
        dsimp [H]
        rw [hG_agree x hxn]
        dsimp [G₀, boolVal]
        cases F x <;> simp
      have hH_top : ∀ x : ℕ, fwdDiff (2 * d + 1) H x = 0 := by
        intro x
        dsimp [H]
        rw [fwdDiff_sub_fn]
        have hsq : fwdDiff (2 * d + 1) (fun y => G y * G y) x = 0 :=
          fwdDiff_mul_eq_zero_aux (2 * d) d d G G (by omega : d + d = 2 * d) hG_deg hG_deg x
        have hlin : fwdDiff (2 * d + 1) G x = 0 := by
          have hsplit : 2 * d + 1 = d + (d + 1) := by omega
          rw [hsplit, fwdDiff_add_order]
          have hEq : fwdDiff (d + 1) G = fun _ => (0 : ZMod q) := funext hG_deg
          rw [hEq, fwdDiff_zero_fn]
        rw [hsq, hlin, sub_self]
      intro x
      have hHz := eq_zero_of_fwdDiff_zero_of_prefix_zero hH_pref hH_top x
      dsimp [H] at hHz
      have hfac : G x * (G x - 1) = 0 := by
        calc
          G x * (G x - 1) = G x * G x - G x := by ring
          _ = 0 := hHz
      rcases mul_eq_zero.mp hfac with hz | h1
      · exact Or.inl hz
      · exact Or.inr (sub_eq_zero.mp h1)
    let s : ℕ := Nat.log q d
    let t : ℕ := s + 1
    let B : ℕ := q ^ s
    have hB_le_d : B ≤ d := Nat.pow_log_le_self q (by omega)
    have hd_lt_qt : d < q ^ t := Nat.lt_pow_succ_log_self hq.one_lt d
    have hper_F : IsPeriodOn n F (q ^ t) := by
      intro x hx
      have hG_per : G (x + q ^ t) = G x := by
        dsimp [G, mahlerEval]
        refine sum_congr rfl fun i hi => ?_
        have hilt : i < q ^ t := Nat.lt_of_lt_of_le (mem_range.mp hi) (by omega)
        rw [choose_add_prime_pow_eq hq t x hilt]
      have h1 : G₀ (x + q ^ t) = G₀ x := by
        rw [← hG_agree (x + q ^ t) hx, ← hG_agree x (by omega), hG_per]
      exact boolVal_injective_of_prime hq h1
    refine ⟨t, hper_F, ?_⟩
    have hq1B_le_d : (q - 1) * B ≤ d := by
      by_contra! hd_lt
      have hq_ge3 : 3 ≤ q := by
        have hB_pos : 0 < B := pow_pos hq.pos s
        by_contra! hq2
        have hqe2 : q = 2 := by
          have := hq.two_le
          omega
        subst hqe2
        omega
      have hstride_zero : ∀ x : ℕ, (∑ j ∈ range q, G (x + j * B)) = 0 := by
        intro x
        have hstepB : ∀ (V : ℕ → ZMod q) (z : ℕ), fwdDiff B V z = V (z + B) - V z :=
          fwdDiff_prime_pow_eq_sub hq s
        have hmul := fwdDiff_mul_of_step hstepB (q - 1) G x
        have hvan : fwdDiff (B * (q - 1)) G x = 0 := by
          have hle : d + 1 ≤ B * (q - 1) := by
            rw [Nat.mul_comm B (q - 1)]
            omega
          have hsplit : B * (q - 1) = (B * (q - 1) - (d + 1)) + (d + 1) := by omega
          rw [hsplit, fwdDiff_add_order]
          have hEq : fwdDiff (d + 1) G = fun _ => (0 : ZMod q) := funext hG_deg
          rw [hEq, fwdDiff_zero_fn]
        rw [hvan] at hmul
        symm
        rw [hmul, fwdDiff_eq_alternating_sum]
        have hq1 : (q - 1) + 1 = q := Nat.sub_add_cancel hq.pos
        rw [hq1]
        refine sum_congr rfl fun j hj => ?_
        rw [alt_choose_pred_prime_eq_one hq j (mem_range.mp hj), one_mul, zero_add]
      have hG_B_per : ∀ x : ℕ, G (x + B) = G x := by
        intro x
        let ones : Finset ℕ := (range q).filter fun j => G (x + j * B) = 1
        have hsum_card : (∑ j ∈ range q, G (x + j * B)) = (ones.card : ZMod q) := by
          rw [← sum_filter_add_sum_filter_not (range q) (fun j => G (x + j * B) = 1)]
          have h1 :
              (∑ j ∈ (range q).filter (fun j => G (x + j * B) = 1), G (x + j * B)) =
                (ones.card : ZMod q) := by
            calc
              (∑ j ∈ ones, G (x + j * B)) = ∑ _j ∈ ones, (1 : ZMod q) :=
                sum_congr rfl fun j hj => (mem_filter.mp hj).2
              _ = (ones.card : ZMod q) := by simp
          have h0 :
              (∑ j ∈ (range q).filter (fun j => ¬(G (x + j * B) = 1)), G (x + j * B)) = 0 := by
            refine sum_eq_zero fun j hj => ?_
            rcases hG_bool_all (x + j * B) with hz | hone
            · exact hz
            · exact False.elim ((mem_filter.mp hj).2 hone)
          rw [h1, h0, add_zero]
        have hcard_zero : (ones.card : ZMod q) = 0 := hsum_card.symm.trans (hstride_zero x)
        have hdvd : q ∣ ones.card := (ZMod.natCast_eq_zero_iff ones.card q).mp hcard_zero
        have hle_q : ones.card ≤ q := by
          simpa using card_filter_le (range q) (fun j => G (x + j * B) = 1)
        have h0_mem : 0 ∈ range q := mem_range.mpr (by omega)
        have h1_mem : 1 ∈ range q := mem_range.mpr (by omega)
        rcases Nat.eq_zero_or_pos ones.card with hc0 | hcpos
        · have hempty : ones = ∅ := card_eq_zero.mp hc0
          have hg0 : G x = 0 := by
            rcases hG_bool_all x with hz | hone
            · exact hz
            · have hm : 0 ∈ ones := mem_filter.mpr ⟨h0_mem, by simpa using hone⟩
              rw [hempty] at hm
              exact False.elim (notMem_empty 0 hm)
          have hg1 : G (x + B) = 0 := by
            rcases hG_bool_all (x + B) with hz | hone
            · exact hz
            · have hm : 1 ∈ ones := mem_filter.mpr ⟨h1_mem, by simpa using hone⟩
              rw [hempty] at hm
              exact False.elim (notMem_empty 1 hm)
          rw [hg1, hg0]
        · have hge_q : q ≤ ones.card := Nat.le_of_dvd hcpos hdvd
          have hcard_eq : ones.card = (range q).card := by
            rw [card_range]
            omega
          have hfull : ones = range q := eq_of_subset_of_card_le (filter_subset _ _) (by rw [hcard_eq])
          have hg0 : G x = 1 := by
            have hm : 0 ∈ ones := by rw [hfull]; exact h0_mem
            simpa using (mem_filter.mp hm).2
          have hg1 : G (x + B) = 1 := by
            have hm : 1 ∈ ones := by rw [hfull]; exact h1_mem
            simpa using (mem_filter.mp hm).2
          rw [hg1, hg0]
      have hdiffB_zero : ∀ z : ℕ, fwdDiff B G z = 0 := by
        intro z
        rw [fwdDiff_prime_pow_eq_sub hq s G z, hG_B_per z, sub_self]
      have htop_zero : fwdDiff d G 0 = 0 := by
        have hsplit : d = (d - B) + B := (Nat.sub_add_cancel hB_le_d).symm
        rw [hsplit, fwdDiff_add_order]
        have hEq : fwdDiff B G = fun _ => (0 : ZMod q) := funext hdiffB_zero
        rw [hEq, fwdDiff_zero_fn]
      exact hG_top_ne htop_zero
    calc
      (q - 1) * q ^ t = q * ((q - 1) * B) := by
        dsimp [t, B]
        rw [pow_succ]
        ring
      _ ≤ q * d := Nat.mul_le_mul_left q hq1B_le_d
      _ ≤ q * D := Nat.mul_le_mul_left q hd_le_D

end TruthMines.Results.SymmetricCompositeDegree
