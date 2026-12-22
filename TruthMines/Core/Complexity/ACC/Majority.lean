module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import TruthMines.Core.Complexity.ACC.Approximation
public import TruthMines.Core.Complexity.ACC.NormalForm

/-!
# The Razborov–Smolensky lower bound: majority is not in `AC⁰[p]`

For a prime `p`, constant-depth circuits over `NOT`, unbounded fan-in `AND`/`OR` and `MOD_p^A`
gates computing majority on `n` inputs have size `2 ^ Ω(n ^ (1 / (2 d)))` at depth `d`.

The proof combines Razborov's approximation (`Circuit.approx`) with Smolensky's counting argument:
every function `{0, 1}ⁿ → ZMod p` agrees with a polynomial of degree at most `n / 2` on the inputs
of weight at most `n / 2`, and with another one on the inputs of weight more than `n / 2`
(Hamming-ball interpolation `ballPoly`).  A polynomial `P` of degree `D` agreeing with majority on
a set `S` therefore turns every function on `S` into a multilinear polynomial of degree at most
`n / 2 + D`, so `|S|` is at most the number of such monomials.

* `card_le_of_eval_eq_majority`: Smolensky's lemma;
* `probPoly_majority_bound`: probabilistic polynomials for majority over `ZMod p` have degree
  `Ω(√n)`;
* `Circuit.majority_size_lower_bound`, `Circuit.majority_exponential_size`: the circuit lower
  bound;
* `exists_majority_depth_two_circuit`: the bound applies to the disjunctive normal form of
  majority, so its hypotheses are satisfiable for every `n`.

## References

* A. Razborov, "Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition", *Math. Notes* **41** (1987), 333–338.
* R. Smolensky, "Algebraic methods in the theory of lower bounds for Boolean circuit complexity",
  *Proc. 19th ACM STOC* (1987), 77–82.
* R. Smolensky, "On representations by low-degree polynomials", *Proc. 34th IEEE FOCS* (1993),
  130–138.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.ACC

open Finset MvPolynomial
open scoped Classical
open TruthMines.Core.ProbabilisticPolynomials

variable {p n : ℕ}

/-- Hamming weight of a Boolean input. -/
def weight (x : Fin n → Bool) : ℕ := (univ.filter fun i => x i = true).card

/-- Strict majority: more than half of the inputs are true. -/
def majority (x : Fin n → Bool) : Bool := decide (n < 2 * weight x)

lemma card_diff_false (x : Fin n → Bool) :
    (diff (A := fun _ : Fin n => Bool) (fun _ => false) x).card = weight x := by
  simp [diff, weight]

lemma card_diff_true (x : Fin n → Bool) :
    (diff (A := fun _ : Fin n => Bool) (fun _ => true) x).card = n - weight x := by
  have h : (diff (A := fun _ : Fin n => Bool) (fun _ => true) x) =
      (univ.filter fun i => x i = true)ᶜ := by
    ext i
    simp [diff]
  rw [h, card_compl, Fintype.card_fin, weight]

/-- Every function agrees with a polynomial of degree at most `r` on the Hamming ball of radius
`r` around any center. -/
lemma exists_poly_eq_on_ball [Fact p.Prime] (c : Fin n → Bool) (r : ℕ)
    (f : (Fin n → Bool) → ZMod p) :
    ∃ g : MvPolynomial (Fin n) (ZMod p), g.totalDegree ≤ r ∧
      ∀ x, (diff (A := fun _ : Fin n => Bool) c x).card ≤ r →
        MvPolynomial.eval (fun i => bit (ZMod p) (x i)) g = f x := by
  let Y : Fin n → Bool → MvPolynomial (Fin n) (ZMod p) := fun j a => if a then X j else 1 - X j
  let Φ : (Fin n → Bool) → ℤ := fun y => ((f y).val : ℤ)
  refine ⟨ballPoly (A := fun _ : Fin n => Bool) (fun _ => 1) r c Φ Y, ?_, fun x hx => ?_⟩
  · have h := ballPoly_totalDegree (A := fun _ : Fin n => Bool) (w := fun _ => 1)
      (D := (r : ℝ)) (Nat.cast_nonneg r) c Φ Y (fun j a => by
        have h1 : (X j : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 := by simp
        have h2 : (1 - X j : MvPolynomial (Fin n) (ZMod p)).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (by simp)
        cases a
        · simpa [Y] using h2
        · simp [Y])
    exact_mod_cast h
  · rw [map_ballPoly]
    rw [ballPoly_eval (A := fun _ : Fin n => Bool) (w := fun _ => 1) (fun _ => zero_le_one) c Φ x
      (by simpa [inBall] using hx)]
    · simp [Φ]
    · intro j a
      cases a <;> cases h : x j <;> simp [Y, bit, h]

/-- Subsets of the inputs of size at most `m`, indexing the multilinear monomials of degree at
most `m`. -/
def lowSets (n m : ℕ) : Finset (Finset (Fin n)) := univ.filter fun T => T.card ≤ m

/-- On Boolean inputs a polynomial of degree at most `m` is a combination of the multilinear
monomials of degree at most `m`. -/
lemma exists_multilinear_coeff (Q : MvPolynomial (Fin n) (ZMod p)) (m : ℕ)
    (hQ : Q.totalDegree ≤ m) :
    ∃ c : lowSets n m → ZMod p, ∀ x : Fin n → Bool,
      MvPolynomial.eval (fun i => bit (ZMod p) (x i)) Q =
        ∑ T : lowSets n m, c T * ∏ i ∈ T.1, bit (ZMod p) (x i) := by
  refine ⟨fun T => ∑ s ∈ Q.support with s.support = T.1, Q.coeff s, fun x => ?_⟩
  have hmaps : ∀ s ∈ Q.support, s.support ∈ lowSets n m := by
    intro s hs
    refine mem_filter.mpr ⟨mem_univ _, le_trans ?_ ((le_totalDegree hs).trans hQ)⟩
    rw [Finsupp.sum, card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  rw [Finset.sum_coe_sort (lowSets n m)
    (fun T => (∑ s ∈ Q.support with s.support = T, Q.coeff s) * ∏ i ∈ T, bit (ZMod p) (x i)),
    eval_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← (mem_filter.mp hs).2]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' : s i ≠ 0 := Finsupp.mem_support_iff.mp hi
  cases x i <;> simp [bit, hi']

/-- **Smolensky's lemma for majority.**  A polynomial over `ZMod p` agrees with majority on at
most as many inputs as there are multilinear monomials of degree at most
`n / 2 + totalDegree`. -/
theorem card_le_of_eval_eq_majority [Fact p.Prime] (P : MvPolynomial (Fin n) (ZMod p))
    (S : Finset (Fin n → Bool))
    (hS : ∀ x ∈ S, MvPolynomial.eval (fun i => bit (ZMod p) (x i)) P =
      bit (ZMod p) (majority x)) :
    S.card ≤ (lowSets n (n / 2 + P.totalDegree)).card := by
  set m := n / 2 + P.totalDegree with hm
  let Ψ : (lowSets n m → ZMod p) → (S → ZMod p) := fun c x =>
    ∑ T : lowSets n m, c T * ∏ i ∈ T.1, bit (ZMod p) (x.1 i)
  have hsurj : Function.Surjective Ψ := by
    intro f'
    let f : (Fin n → Bool) → ZMod p := fun x => if h : x ∈ S then f' ⟨x, h⟩ else 0
    obtain ⟨g, hg, hg'⟩ := exists_poly_eq_on_ball (p := p) (fun _ => false) (n / 2) f
    obtain ⟨h, hh, hh'⟩ := exists_poly_eq_on_ball (p := p) (fun _ => true) (n / 2) f
    have hdeg : (g + (h - g) * P).totalDegree ≤ m := by
      refine (totalDegree_add _ _).trans (max_le (hg.trans (Nat.le_add_right _ _)) ?_)
      refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
      exact (totalDegree_sub _ _).trans (max_le hh hg)
    obtain ⟨c, hc⟩ := exists_multilinear_coeff (g + (h - g) * P) m hdeg
    refine ⟨c, funext fun x => ?_⟩
    have hx := hS x.1 x.2
    have hfx : f x.1 = f' x := by simp [f, x.2]
    rw [show Ψ c x = _ from (hc x.1).symm, ← hfx]
    simp only [map_add, map_mul, map_sub, hx]
    by_cases hmaj : n < 2 * weight x.1
    · have hb : majority x.1 = true := by simp [majority, hmaj]
      rw [hb, ← hh' x.1 (by rw [card_diff_true]; omega)]
      simp [bit]
    · have hb : majority x.1 = false := by simp [majority, hmaj]
      rw [hb, ← hg' x.1 (by rw [card_diff_false]; omega)]
      simp [bit]
  have hcard := Fintype.card_le_of_surjective Ψ hsurj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_coe] at hcard
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hcard

/-! ### Counting low-degree monomials -/

lemma lowSets_mono (n : ℕ) {m m' : ℕ} (h : m ≤ m') : lowSets n m ⊆ lowSets n m' :=
  fun _ hT => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hT).2.trans h⟩

/-- Fewer than half of the subsets have size below `n / 2`, and each further size contributes at
most a central binomial coefficient. -/
lemma two_mul_card_lowSets_le (n D : ℕ) :
    2 * (lowSets n (n / 2 + D)).card ≤ 2 ^ n + 2 * ((D + 1) * n.choose (n / 2)) := by
  set A := univ.filter fun T : Finset (Fin n) => 2 * T.card < n with hA
  set B := univ.filter fun T : Finset (Fin n) => n ≤ 2 * T.card ∧ T.card ≤ n / 2 + D with hB
  have hsub : lowSets n (n / 2 + D) ⊆ A ∪ B := by
    intro T hT
    have hT' := (mem_filter.mp hT).2
    by_cases h : 2 * T.card < n
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, not_lt.mp h, hT'⟩)
  have hAcard : 2 * A.card ≤ 2 ^ n := by
    have hdisj : Disjoint A (A.image compl) := by
      rw [Finset.disjoint_left]
      intro T hT hT'
      obtain ⟨U, hU, rfl⟩ := mem_image.mp hT'
      have h1 := (mem_filter.mp hT).2
      have h2 := (mem_filter.mp hU).2
      rw [card_compl, Fintype.card_fin] at h1
      omega
    have hcard : (A ∪ A.image compl).card ≤ Fintype.card (Finset (Fin n)) := card_le_univ _
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ compl_injective,
      Fintype.card_finset, Fintype.card_fin] at hcard
    omega
  have hBcard : B.card ≤ (D + 1) * n.choose (n / 2) := by
    have hmaps : Set.MapsTo Finset.card (B : Set (Finset (Fin n)))
        (Finset.Icc (n / 2) (n / 2 + D) : Set ℕ) := by
      intro T hT
      have h := (mem_filter.mp (Finset.mem_coe.mp hT)).2
      exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, h.2⟩)
    rw [card_eq_sum_card_fiberwise hmaps]
    calc ∑ i ∈ Finset.Icc (n / 2) (n / 2 + D), (B.filter fun T => T.card = i).card
        ≤ ∑ _i ∈ Finset.Icc (n / 2) (n / 2 + D), n.choose (n / 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine le_trans (card_le_card (t := powersetCard i univ) fun T hT => ?_) ?_
          · exact mem_powersetCard_univ.mpr (mem_filter.mp hT).2
          · rw [card_powersetCard, card_univ, Fintype.card_fin]
            exact Nat.choose_le_middle i n
      _ = (D + 1) * n.choose (n / 2) := by
          rw [sum_const, Nat.card_Icc, smul_eq_mul]
          congr 1
          omega
  have := (card_le_card hsub).trans (card_union_le A B)
  omega

/-- Squared central binomial coefficients: `C(2m, m) ^ 2 * (2m + 1) ≤ 16 ^ m`. -/
lemma centralBinom_sq_mul_le (m : ℕ) : m.centralBinom ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (2 * (m + 1) + 1))
        = ((m + 1) * (m + 1).centralBinom) ^ 2 * (2 * m + 3) := by ring
      _ = 4 * (2 * m + 1) * (2 * m + 3) * (m.centralBinom ^ 2 * (2 * m + 1)) := by
          rw [hrec]; ring
      _ ≤ 4 * (2 * m + 1) * (2 * m + 3) * 16 ^ m := Nat.mul_le_mul_left _ ih
      _ ≤ (m + 1) ^ 2 * 16 ^ (m + 1) := by
          have : 4 * (2 * m + 1) * (2 * m + 3) ≤ (m + 1) ^ 2 * 16 := by nlinarith
          calc 4 * (2 * m + 1) * (2 * m + 3) * 16 ^ m ≤ (m + 1) ^ 2 * 16 * 16 ^ m :=
                Nat.mul_le_mul_right _ this
            _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring

/-- The middle binomial coefficient is at most `2 ^ n / √(n + 1)`. -/
lemma choose_half_sq_mul_le (n : ℕ) : n.choose (n / 2) ^ 2 * (n + 1) ≤ 4 ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := centralBinom_sq_mul_le m
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 2), pow_mul]
    simpa using h
  · have h := centralBinom_sq_mul_le (m + 1)
    have hcb : (m + 1).centralBinom = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (m + 1) = 2 * m + 1 + 1 by ring,
        Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hcb] at h
    rw [hdiv]
    have h16 : (16 : ℕ) ^ (m + 1) = 4 * 4 ^ (2 * m + 1) := by
      rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_mul]; ring
    rw [h16] at h
    nlinarith

/-! ### Probabilistic degree of majority and the circuit lower bound -/

/-- Averaging over seeds: a probabilistic polynomial with worst-case error `ε` has a sample that
is correct on at least a `1 - ε` fraction of the inputs. -/
lemma exists_agreeing_set {R : Type} [CommRing R] (P : ProbPoly R n)
    (f : (Fin n → Bool) → Bool) (ε : ℝ) (hP : P.Computes f ε) :
    ∃ ω : P.Ω, ∃ S : Finset (Fin n → Bool),
      (∀ x ∈ S, MvPolynomial.eval (fun i => bit R (x i)) (P.poly ω) = bit R (f x)) ∧
      (1 - ε) * 2 ^ n ≤ S.card := by
  let W : P.Ω → Finset (Fin n → Bool) := fun ω => univ.filter fun x =>
    MvPolynomial.eval (fun i => bit R (x i)) (P.poly ω) ≠ bit R (f x)
  have hswap : ∑ ω : P.Ω, (W ω).card = ∑ x : Fin n → Bool, P.errCount f x :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (ω : P.Ω) (x : Fin n → Bool) =>
        MvPolynomial.eval (fun i => bit R (x i)) (P.poly ω) ≠ bit R (f x))
  have hsum : ∑ ω : P.Ω, ((W ω).card : ℝ) ≤ ∑ _ω : P.Ω, ε * 2 ^ n := by
    calc ∑ ω : P.Ω, ((W ω).card : ℝ) = ∑ x : Fin n → Bool, (P.errCount f x : ℝ) := by
          exact_mod_cast hswap
      _ ≤ ∑ _x : Fin n → Bool, ε * Fintype.card P.Ω := Finset.sum_le_sum fun x _ => hP x
      _ = ∑ _ω : P.Ω, ε * 2 ^ n := by
          simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
  obtain ⟨ω, -, hω⟩ := Finset.exists_le_of_sum_le univ_nonempty hsum
  refine ⟨ω, (W ω)ᶜ, fun x hx => ?_, ?_⟩
  · have hx' : x ∉ W ω := mem_compl.mp hx
    simpa [W] using hx'
  · have hle : (W ω).card ≤ Fintype.card (Fin n → Bool) := card_le_univ _
    rw [card_compl, Nat.cast_sub hle]
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = 2 ^ n := by simp
    rw [hcard]
    linarith

/-- **Smolensky's degree bound for majority.**  A probabilistic polynomial over `ZMod p` that
computes majority on `n` inputs with worst-case error `ε` satisfies
`(1 / 2 - ε) * 2 ^ n ≤ (degree + 1) * C(n, n / 2)`; in particular its degree is `Ω(√n)` for
every fixed `ε < 1 / 2`. -/
theorem probPoly_majority_bound [Fact p.Prime] (P : ProbPoly (ZMod p) n) (ε : ℝ)
    (hP : P.Computes majority ε) :
    (1 / 2 - ε) * 2 ^ n ≤ (P.degree + 1) * n.choose (n / 2) := by
  obtain ⟨ω, S, hS, hcard⟩ := exists_agreeing_set P majority ε hP
  have h1 := card_le_of_eval_eq_majority (P.poly ω) S hS
  have h2 := card_le_card (lowSets_mono n (Nat.add_le_add_left (P.totalDegree_le_degree ω) (n / 2)))
  have h3 := two_mul_card_lowSets_le n P.degree
  have h4 : (2 * S.card : ℝ) ≤ 2 ^ n + 2 * ((P.degree + 1) * n.choose (n / 2)) := by
    exact_mod_cast (Nat.mul_le_mul_left 2 (h1.trans h2)).trans h3
  linarith

/-- **Razborov–Smolensky lower bound for majority.**  For a prime `p`, a circuit over `NOT`,
unbounded fan-in `AND`/`OR` and `MOD_p^A` gates that computes majority on `n` inputs has at
least `2 ^ ℓ / 4` gates, for every `ℓ ≥ 1` with
`16 * (((p - 1) * ℓ) ^ depth + 1) ^ 2 ≤ n + 1`. -/
theorem Circuit.majority_size_lower_bound [Fact p.Prime] (C : Circuit p n)
    (hC : ∀ x, C.eval x = majority x) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hn : 16 * (((p - 1) * ℓ) ^ C.depth + 1) ^ 2 ≤ n + 1) : 2 ^ ℓ ≤ 4 * C.size := by
  by_contra hlt
  rw [not_le] at hlt
  have hP : (C.approx ℓ).Computes majority (C.size / 2 ^ ℓ) := by
    have h := C.approx_computes ℓ
    rwa [show C.eval = majority from funext hC] at h
  have hbound := probPoly_majority_bound (C.approx ℓ) _ hP
  set a : ℕ := ((p - 1) * ℓ) ^ C.depth + 1 with ha
  set c : ℕ := n.choose (n / 2) with hc
  have hε : (C.size : ℝ) / 2 ^ ℓ < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity)]
    have : (4 * C.size : ℝ) < 2 ^ ℓ := by exact_mod_cast hlt
    linarith
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hreal : (2 : ℝ) ^ n < 4 * a * c := by
    have hac : ((C.approx ℓ).degree + 1 : ℝ) * c ≤ (a : ℝ) * c := by
      have : ((C.approx ℓ).degree + 1 : ℝ) ≤ a := by
        exact_mod_cast Nat.succ_le_succ (C.approx_degree_le hℓ)
      exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg c)
    nlinarith
  have hnat : 2 ^ n < 4 * a * c := by exact_mod_cast hreal
  have hsq : (2 ^ n) ^ 2 < (4 * a * c) ^ 2 := Nat.pow_lt_pow_left hnat (by norm_num)
  have hchoose := choose_half_sq_mul_le n
  have h4 : (4 : ℕ) ^ n = (2 ^ n) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm]
  have : (4 * a * c) ^ 2 ≤ (2 ^ n) ^ 2 := by
    calc (4 * a * c) ^ 2 = 16 * a ^ 2 * c ^ 2 := by ring
      _ ≤ (n + 1) * c ^ 2 := Nat.mul_le_mul_right _ hn
      _ = c ^ 2 * (n + 1) := by ring
      _ ≤ 4 ^ n := hchoose
      _ = (2 ^ n) ^ 2 := h4
  omega

/-- **`MAJORITY ∉ AC⁰[p]` (Razborov–Smolensky).**  For a prime `p`, every depth-`d` circuit over
`NOT`, unbounded fan-in `AND`/`OR` and `MOD_p^A` gates computing majority on
`n ≥ 64 * ((p - 1) * ℓ) ^ (2 * d)` inputs has at least `2 ^ ℓ / 4` gates; that is, its size is
`2 ^ Ω(n ^ (1 / (2 * d)))`. -/
theorem Circuit.majority_exponential_size [Fact p.Prime] (C : Circuit p n)
    (hC : ∀ x, C.eval x = majority x) (d ℓ : ℕ) (hd : C.depth ≤ d) (hℓ : 1 ≤ ℓ)
    (hn : 64 * ((p - 1) * ℓ) ^ (2 * d) ≤ n) : 2 ^ ℓ ≤ 4 * C.size := by
  refine C.majority_size_lower_bound hC ℓ hℓ ?_
  have hp : 1 ≤ p - 1 := Nat.le_sub_one_of_lt (Fact.out : p.Prime).one_lt
  have hL : 1 ≤ (p - 1) * ℓ := Nat.mul_pos hp hℓ
  have hpow : ((p - 1) * ℓ) ^ C.depth ≤ ((p - 1) * ℓ) ^ d := Nat.pow_le_pow_right hL hd
  have hone : 1 ≤ ((p - 1) * ℓ) ^ d := Nat.one_le_pow _ _ hL
  have hsq : (((p - 1) * ℓ) ^ C.depth + 1) ^ 2 ≤ (2 * ((p - 1) * ℓ) ^ d) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  calc 16 * (((p - 1) * ℓ) ^ C.depth + 1) ^ 2 ≤ 16 * (2 * ((p - 1) * ℓ) ^ d) ^ 2 :=
        Nat.mul_le_mul_left _ hsq
    _ = 64 * ((p - 1) * ℓ) ^ (2 * d) := by ring
    _ ≤ n + 1 := hn.trans (Nat.le_succ n)

/-- Majority has circuits of depth two (its disjunctive normal form), and every one of them has
at least `2 ^ ℓ / 4` gates once `n ≥ 64 * ((p - 1) * ℓ) ^ 4`. -/
theorem exists_majority_depth_two_circuit [Fact p.Prime] (n ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hn : 64 * ((p - 1) * ℓ) ^ 4 ≤ n) :
    ∃ C : Circuit p n, C.depth ≤ 2 ∧ (∀ x, C.eval x = majority x) ∧ 2 ^ ℓ ≤ 4 * C.size := by
  obtain ⟨C, hdepth, hC⟩ := Circuit.exists_eval_eq p (majority (n := n))
  exact ⟨C, hdepth, hC, C.majority_exponential_size hC 2 ℓ hdepth hℓ hn⟩

end TruthMines.Core.Complexity.ACC
