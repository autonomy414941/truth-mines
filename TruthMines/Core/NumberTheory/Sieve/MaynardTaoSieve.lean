module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TruthMines.Core.NumberTheory.Sieve.DivisorHarmonicBounds
public import TruthMines.Core.NumberTheory.Sieve.SelbergLinearForms
public import TruthMines.Core.NumberTheory.Sieve.SelbergSieve
public import TruthMines.Core.NumberTheory.Sieve.MaynardVariational
public import TruthMines.Core.NumberTheory.ExplicitPrimeBounds.ChebyshevEffective
public import TruthMines.Core.NumberTheory.Arith.Prime.PrimeCounting

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Maynard–Tao Multidimensional Sieve Framework for Admissible $k$-Tuples

Formalizes the arithmetic side of the Maynard–Tao multidimensional Selberg sieve
(Maynard 2015, *Small gaps between primes*, Ann. of Math. 181, §§2–6), connecting directly to
`DivisorHarmonicBounds`, `SelbergLinearForms`, `SelbergSieve`, `MaynardVariational`, and
`ExplicitPrimeBounds.ChebyshevEffective`, with zero ERH assumption:

1. **Admissible $k$-tuples, multidimensional Selberg weights, and the pigeonhole criterion**:
   `IsAdmissibleTuple`, exact link `linearFormSolutionCount_tuple_eq_card_image`, existence of
   arbitrarily long injective admissible tuples (`exists_isAdmissibleTuple`), support
   `maynardSupportFinset`, multidimensional Möbius inversion `maynardY_eq_sum_maynardLambda`,
   sieve sums `maynardS1`, `maynardS2m`, `maynardS2`, `maynardSum`, and pigeonhole criterion
   `exists_prime_tuple_count_ge_of_maynardSum_pos`.
2. **Diagonal approximations and explicit error/remainder bounds**:
   `g2`, `sum_divisors_g2_eq_totient`, elementary totient/`g2` tail bounds, diagonal approximations
   of `maynardS1Main` and `maynardS2mMain` by `maynardS1Diag` and `maynardS2mDiag` (via `y` and
   `maynardYm`) with explicit cross-coordinate off-diagonal error bounds (distinguished from the
   exact Möbius inversion `maynardY_eq_sum_maynardLambda`), and remainder bounds in terms of
   `primeAPMaxErr` via `DivisorHarmonicBounds` and Cauchy–Schwarz.
3. **Elementary Mertens asymptotic, level of distribution, and bounded prime gaps**:
   unconditional Dirichlet-convolution asymptotic `abs_sum_sqfree_inv_totient_sub_le` for
   $\sum_{n \le x,\,(n,q)=1} \mu(n)^2 / \varphi(n)$, explicit `HasLevelOfDistribution` hypothesis
   (never an axiom or structure field), unconditional `ChebyshevEffective` bounds on
   $\pi(2N) - \pi(N)$, the Maynard–Tao criterion `maynard_tao_criterion_of_levelOfDistribution`,
   and the bounded prime gaps theorem `exists_bounded_prime_gaps_of_levelOfDistribution`.
-/

set_option autoImplicit false

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.omega
open Filter Topology

namespace TruthMines.Core.NumberTheory.Sieve

public noncomputable section

/-! ### 1. Admissible $k$-tuples, multidimensional Selberg weights, and pigeonhole criterion -/

/-- A `k`-tuple `h : Fin k → ℕ` is admissible if for every prime `p`, it misses at least one
residue class modulo `p`. -/
@[expose] def IsAdmissibleTuple {k : ℕ} (h : Fin k → ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (Finset.univ.image fun i ↦ h i % p).card < p

/-- Exact bridge from `SelbergLinearForms.linearFormSolutionCount` to the residue-class count
of an integer shift tuple `n ↦ n + h_i`. -/
theorem linearFormSolutionCount_tuple_eq_card_image {k : ℕ} (h : Fin k → ℕ) {p : ℕ}
    (hp : p.Prime) :
    linearFormSolutionCount k (fun _ ↦ 1) (fun i ↦ (h i : ℤ)) p =
      (Finset.univ.image fun i ↦ h i % p).card := by
  have : Fact p.Prime := ⟨hp⟩
  rw [linearFormSolutionCount_eq_card_zmod]
  refine Finset.card_bij (fun x _ ↦ ((-x : ZMod p).val)) (fun x hx ↦ ?_)
    (fun x₁ _ x₂ _ heq ↦ ?_) (fun r hr ↦ ?_)
  · rcases Finset.prod_eq_zero_iff.mp (Finset.mem_filter.mp hx).2 with ⟨i, _, hi⟩
    simp only [Int.cast_one, one_mul, Int.cast_natCast] at hi
    have hx_eq : -x = (h i : ZMod p) := by linear_combination -hi
    refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
    rw [hx_eq, ZMod.val_natCast]
  · have := congrArg (fun n : ℕ ↦ (n : ZMod p)) heq
    simp only [ZMod.natCast_zmod_val] at this
    exact neg_injective this
  · rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
    refine ⟨-(h i : ZMod p), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · simp [ZMod.val_natCast]

theorem linearFormSolutionCount_tuple_lt_of_isAdmissibleTuple {k : ℕ} {h : Fin k → ℕ}
    (hadm : IsAdmissibleTuple h) {p : ℕ} (hp : p.Prime) :
    linearFormSolutionCount k (fun _ ↦ 1) (fun i ↦ (h i : ℤ)) p < p := by
  rw [linearFormSolutionCount_tuple_eq_card_image h hp]
  exact hadm p hp

/-- Any `k`-tuple of primes all strictly greater than `k` is admissible. -/
theorem isAdmissibleTuple_of_primes_gt {k : ℕ} {h : Fin k → ℕ}
    (hprime : ∀ i, (h i).Prime) (hgt : ∀ i, k < h i) :
    IsAdmissibleTuple h := fun p hp ↦ by
  by_cases hpk : p ≤ k
  · have hsub : (Finset.univ.image fun i ↦ h i % p) ⊆ (Finset.range p).erase 0 := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)⟩
      intro h0
      have hdvd : p ∣ h i := Nat.dvd_of_mod_eq_zero h0
      have heq : h i = p := ((hprime i).dvd_iff_eq hp.ne_one).mp hdvd
      have := hgt i; omega
    calc (Finset.univ.image fun i ↦ h i % p).card
        ≤ ((Finset.range p).erase 0).card := Finset.card_le_card hsub
      _ = p - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_range.mpr hp.pos)]
      _ < p := Nat.sub_lt hp.pos Nat.one_pos
  · calc (Finset.univ.image fun i ↦ h i % p).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Fintype.card_fin k
      _ < p := by omega

/-- There exist injective admissible `k`-tuples for every `k : ℕ`. -/
theorem exists_isAdmissibleTuple (k : ℕ) :
    ∃ h : Fin k → ℕ, Function.Injective h ∧ IsAdmissibleTuple h := by
  have hbuild : ∀ (n M : ℕ), ∃ h : Fin n → ℕ,
      Function.Injective h ∧ (∀ i, (h i).Prime) ∧ (∀ i, M < h i) := by
    intro n
    induction n with
    | zero => intro M; exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ m ih =>
      intro M
      obtain ⟨h, hinj, hprime, hgt⟩ := ih M
      let B := max M (Finset.univ.sup h) + 1
      obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes B
      refine ⟨Fin.snoc h p, ?_, ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
        · rfl
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
          have hle : h j' ≤ Finset.univ.sup h := Finset.le_sup (Finset.mem_univ j')
          omega
        · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hij
          have hle : h i' ≤ Finset.univ.sup h := Finset.le_sup (Finset.mem_univ i')
          omega
        · simp only [Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hinj hij)
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa using hp
        · simpa using hprime i'
      · intro i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp only [Fin.snoc_last]; omega
        · simp only [Fin.snoc_castSucc]; exact hgt i'
  obtain ⟨h, hinj, hprime, hgt⟩ := hbuild k k
  exact ⟨h, hinj, isAdmissibleTuple_of_primes_gt hprime hgt⟩

/-- Support of the Maynard–Tao multidimensional sieve weights: tuples `d : Fin k → ℕ` of
positive integers with `∏ i, d i ≤ ⌊R⌋₊`, squarefree product (hence each `d i` is squarefree and
the `d i` are pairwise coprime), and `(∏ i, d i).Coprime W`. -/
@[expose] def maynardSupportFinset (k : ℕ) (R : ℝ) (W : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 ⌊R⌋₊).filter fun d ↦
    (∏ i, d i) ≤ ⌊R⌋₊ ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime W

lemma mem_maynardSupportFinset_iff {k : ℕ} {R : ℝ} {W : ℕ} {d : Fin k → ℕ} :
    d ∈ maynardSupportFinset k R W ↔
      (∀ i, 1 ≤ d i) ∧ (∏ i, d i) ≤ ⌊R⌋₊ ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime W := by
  simp only [maynardSupportFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨fun i ↦ (h1 i).1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i ↦ ⟨h1 i, ?_⟩, h2, h3, h4⟩
    have hpos : 0 < ∏ j, d j := Finset.prod_pos fun j _ ↦ h1 j
    exact (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem d (Finset.mem_univ i))).trans h2

lemma squarefree_coord_of_mem_maynardSupport {k : ℕ} {R : ℝ} {W : ℕ} {d : Fin k → ℕ}
    (hd : d ∈ maynardSupportFinset k R W) (i : Fin k) : Squarefree (d i) :=
  (mem_maynardSupportFinset_iff.mp hd).2.2.1.squarefree_of_dvd
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i))

lemma coprime_coords_of_mem_maynardSupport {k : ℕ} {R : ℝ} {W : ℕ} {d : Fin k → ℕ}
    (hd : d ∈ maynardSupportFinset k R W) {i j : Fin k} (hij : i ≠ j) :
    (d i).Coprime (d j) := by
  have hsq := (mem_maynardSupportFinset_iff.mp hd).2.2.1
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpi : p ∣ d i := hpg.trans (Nat.gcd_dvd_left _ _)
  have hpj : p ∣ d j := hpg.trans (Nat.gcd_dvd_right _ _)
  have hmul : d i * d j ∣ ∏ l : Fin k, d l := by
    rw [← Finset.prod_erase_mul Finset.univ d (Finset.mem_univ i),
      ← Finset.prod_erase_mul (Finset.univ.erase i) d (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    exact ⟨∏ l ∈ (Finset.univ.erase i).erase j, d l, by ring⟩
  exact hp.not_isUnit (hsq p ((mul_dvd_mul hpi hpj).trans hmul))

lemma coprime_W_coord_of_mem_maynardSupport {k : ℕ} {R : ℝ} {W : ℕ} {d : Fin k → ℕ}
    (hd : d ∈ maynardSupportFinset k R W) (i : Fin k) : (d i).Coprime W :=
  (mem_maynardSupportFinset_iff.mp hd).2.2.2.coprime_dvd_left
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i))

lemma dvd_mem_maynardSupport {k : ℕ} {R : ℝ} {W : ℕ} {d s : Fin k → ℕ}
    (hs : s ∈ maynardSupportFinset k R W) (hd1 : ∀ i, 1 ≤ d i) (hdvd : ∀ i, d i ∣ s i) :
    d ∈ maynardSupportFinset k R W := by
  rcases mem_maynardSupportFinset_iff.mp hs with ⟨hs1, hsR, hsq, hcop⟩
  have hpdvd : (∏ i, d i) ∣ ∏ i, s i := Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hdvd i
  exact mem_maynardSupportFinset_iff.mpr
    ⟨hd1, (Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ hs1 i) hpdvd).trans hsR,
      hsq.squarefree_of_dvd hpdvd, hcop.coprime_dvd_left hpdvd⟩

/-- The inverse Möbius transform `λ_d` associated to dual weights `y_r`
(cf. Maynard 2015, Eq. (5.7)–(5.8), specifically (5.8) for recovering `λ_d` from `y_r`, using the
normalization adopted in this file). -/
@[expose] def maynardLambda (k : ℕ) (R : ℝ) (W : ℕ) (y : (Fin k → ℕ) → ℝ)
    (d : Fin k → ℕ) : ℝ :=
  if d ∈ maynardSupportFinset k R W then
    (∏ i : Fin k, (μ (d i) : ℝ) * (d i : ℝ)) *
      ∑ r ∈ maynardSupportFinset k R W,
        if (∀ i, d i ∣ r i) then y r / ∏ i : Fin k, (Nat.totient (r i) : ℝ) else 0
  else 0

private lemma moebius_apply_of_squarefree_pf {n : ℕ} (hn : Squarefree n) :
    μ n = (-1 : ℤ) ^ n.primeFactors.card := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hn,
    ArithmeticFunction.cardFactors_apply, Nat.primeFactors,
    List.toFinset_card_of_nodup (Nat.squarefree_iff_nodup_primeFactorsList hn.ne_zero |>.mp hn)]

private lemma moebius_sq_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (μ n : ℝ) * (μ n : ℝ) = 1 := by
  have h := ArithmeticFunction.moebius_apply_of_squarefree hn
  rw [h]; push_cast; rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Exact `k`-dimensional Möbius inversion relating `maynardLambda` back to `y`
(cf. Maynard 2015, Eq. (5.7)–(5.8)). -/
theorem maynardY_eq_sum_maynardLambda {k : ℕ} {R : ℝ} {W : ℕ} (y : (Fin k → ℕ) → ℝ)
    {r : Fin k → ℕ} (hr : r ∈ maynardSupportFinset k R W) :
    (∏ i : Fin k, (μ (r i) : ℝ) * (Nat.totient (r i) : ℝ)) *
      ∑ d ∈ maynardSupportFinset k R W,
        (if (∀ i, r i ∣ d i) then maynardLambda k R W y d / ∏ i : Fin k, (d i : ℝ) else 0) =
      y r := by
  have hinner : ∀ s ∈ maynardSupportFinset k R W,
      ∑ d ∈ maynardSupportFinset k R W,
        (if (∀ i, r i ∣ d i) ∧ (∀ i, d i ∣ s i) then ∏ i : Fin k, (μ (d i) : ℝ) else 0) =
      if r = s then ∏ i : Fin k, (μ (r i) : ℝ) else 0 := fun s hs ↦ by
    by_cases hrs : ∀ i, r i ∣ s i
    · let box := Fintype.piFinset fun i : Fin k ↦ (s i).divisors
      have hbox_eq :
          ∑ d ∈ maynardSupportFinset k R W,
            (if (∀ i, r i ∣ d i) ∧ (∀ i, d i ∣ s i) then ∏ i : Fin k, (μ (d i) : ℝ) else 0) =
          ∑ d ∈ box, ∏ i : Fin k, (if r i ∣ d i then (μ (d i) : ℝ) else 0) := by
        rw [← Finset.sum_filter,
          show (∑ d ∈ box, ∏ i : Fin k, if r i ∣ d i then (μ (d i) : ℝ) else 0) =
            ∑ d ∈ box.filter (fun d ↦ ∀ i, r i ∣ d i), ∏ i : Fin k, (μ (d i) : ℝ) by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            by_cases hd : ∀ i, r i ∣ d i
            · rw [ite_eq_left hd]; exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hd i)
            · rw [ite_eq_right hd]; push Not at hd; rcases hd with ⟨i₀, hi₀⟩
              exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)]
        refine Finset.sum_bij (fun d _ ↦ d) (fun d hd ↦ ?_) (fun _ _ _ _ h ↦ h)
          (fun d hd ↦ ?_) (fun d hd ↦ ?_)
        · rcases Finset.mem_filter.mp hd with ⟨_, h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦
            Nat.mem_divisors.mpr ⟨h2 i, (Nat.pos_of_ne_zero (squarefree_coord_of_mem_maynardSupport hs i).ne_zero).ne'⟩,
            h1⟩
        · rcases Finset.mem_filter.mp hd with ⟨hd_box, h1⟩
          have hd_dvd : ∀ i, d i ∣ s i := fun i ↦
            Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hd_box i)
          have hd1 : ∀ i, 1 ≤ d i := fun i ↦
            Nat.pos_of_dvd_of_pos (hd_dvd i)
              (Nat.pos_of_ne_zero (squarefree_coord_of_mem_maynardSupport hs i).ne_zero)
          exact ⟨d, Finset.mem_filter.mpr ⟨dvd_mem_maynardSupport hs hd1 hd_dvd, h1, hd_dvd⟩, rfl⟩
        · rcases Finset.mem_filter.mp hd with ⟨_, h1, _⟩
          exact Finset.prod_congr rfl fun i _ ↦ by simp
      rw [hbox_eq, ← Finset.prod_univ_sum (t := fun i : Fin k ↦ (s i).divisors)
        (f := fun i d ↦ if r i ∣ d then (μ d : ℝ) else 0)]
      have hfac : ∏ i : Fin k, ∑ d ∈ (s i).divisors, (if r i ∣ d then (μ d : ℝ) else 0) =
          ∏ i : Fin k, (if r i = s i then (μ (r i) : ℝ) else 0) :=
        Finset.prod_congr rfl fun i _ ↦ by
          have hsq := squarefree_coord_of_mem_maynardSupport hs i
          have hmem : s i ∈ (s i).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, hsq.ne_zero⟩
          have hrew : ∑ d ∈ (s i).divisors, (if r i ∣ d then (μ d : ℝ) else 0) =
              ∑ d ∈ (s i).divisors, (if r i ∣ d ∧ d ∣ s i then (μ d : ℝ) else 0) :=
            Finset.sum_congr rfl fun d hd ↦ by simp [Nat.dvd_of_mem_divisors hd]
          rw [hrew, sum_moebius_divisors_dvd_dvd hsq hmem]
          by_cases h : r i = s i <;> simp [h, eq_comm]
      rw [hfac]
      by_cases heq : r = s
      · subst heq; simp
      · have hex : ∃ i, r i ≠ s i := by by_contra h; push Not at h; exact heq (funext h)
        rcases hex with ⟨i₀, hi₀⟩
        rw [ite_eq_right heq]; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
    · have hne : r ≠ s := fun h ↦ hrs (h ▸ fun _ ↦ dvd_rfl)
      rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      rw [ite_eq_right]; rintro ⟨h1, h2⟩; exact hrs fun i ↦ (h1 i).trans (h2 i)
  have hswap :
      ∑ d ∈ maynardSupportFinset k R W,
        (if (∀ i, r i ∣ d i) then maynardLambda k R W y d / ∏ i : Fin k, (d i : ℝ) else 0) =
      ∑ s ∈ maynardSupportFinset k R W,
        (y s / ∏ i : Fin k, (Nat.totient (s i) : ℝ)) *
          ∑ d ∈ maynardSupportFinset k R W,
            (if (∀ i, r i ∣ d i) ∧ (∀ i, d i ∣ s i) then ∏ i : Fin k, (μ (d i) : ℝ) else 0) := by
    calc ∑ d ∈ maynardSupportFinset k R W,
          (if (∀ i, r i ∣ d i) then maynardLambda k R W y d / ∏ i : Fin k, (d i : ℝ) else 0)
        = ∑ d ∈ maynardSupportFinset k R W,
            ∑ s ∈ maynardSupportFinset k R W,
              (y s / ∏ i : Fin k, (Nat.totient (s i) : ℝ)) *
                (if (∀ i, r i ∣ d i) ∧ (∀ i, d i ∣ s i) then ∏ i : Fin k, (μ (d i) : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd_ne : (∏ i : Fin k, (d i : ℝ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
              have := (mem_maynardSupportFinset_iff.mp hd).1 i; exact_mod_cast (by omega : d i ≠ 0)
          by_cases h1 : ∀ i, r i ∣ d i
          · rw [ite_eq_left h1, maynardLambda, ite_eq_left hd, Finset.prod_mul_distrib,
              show ((∏ i : Fin k, (μ (d i) : ℝ)) * ∏ i : Fin k, (d i : ℝ)) *
                  (∑ s ∈ maynardSupportFinset k R W,
                    if ∀ i, d i ∣ s i then y s / ∏ i, (Nat.totient (s i) : ℝ) else 0) /
                  ∏ i : Fin k, (d i : ℝ) =
                (∏ i : Fin k, (μ (d i) : ℝ)) *
                  ∑ s ∈ maynardSupportFinset k R W,
                    if ∀ i, d i ∣ s i then y s / ∏ i, (Nat.totient (s i) : ℝ) else 0 by
                field_simp [hd_ne],
              Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            by_cases h2 : ∀ i, d i ∣ s i <;> simp [h1, h2, mul_comm]
          · rw [ite_eq_right h1]; exact (Finset.sum_eq_zero fun s _ ↦ by simp [h1]).symm
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap]
  have hsingle :
      ∑ s ∈ maynardSupportFinset k R W,
        (y s / ∏ i : Fin k, (Nat.totient (s i) : ℝ)) *
          ∑ d ∈ maynardSupportFinset k R W,
            (if (∀ i, r i ∣ d i) ∧ (∀ i, d i ∣ s i) then ∏ i : Fin k, (μ (d i) : ℝ) else 0) =
      (y r / ∏ i : Fin k, (Nat.totient (r i) : ℝ)) * ∏ i : Fin k, (μ (r i) : ℝ) := by
    rw [Finset.sum_eq_single r]
    · rw [hinner r hr, ite_eq_left rfl]
    · intro s hs hsr; rw [hinner s hs, ite_eq_right hsr.symm, mul_zero]
    · intro h; exact (h hr).elim
  rw [hsingle, Finset.prod_mul_distrib]
  have hphi_ne : (∏ i : Fin k, (Nat.totient (r i) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      exact_mod_cast (Nat.totient_pos.mpr ((mem_maynardSupportFinset_iff.mp hr).1 i)).ne'
  have hmu_sq : (∏ i : Fin k, (μ (r i) : ℝ)) * (∏ i : Fin k, (μ (r i) : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦
      moebius_sq_of_squarefree (squarefree_coord_of_mem_maynardSupport hr i)
  calc (∏ i, (μ (r i) : ℝ)) * (∏ i, (Nat.totient (r i) : ℝ)) *
          (y r / (∏ i, (Nat.totient (r i) : ℝ)) * ∏ i, (μ (r i) : ℝ))
      = y r * ((∏ i, (μ (r i) : ℝ)) * (∏ i, (μ (r i) : ℝ))) *
          ((∏ i, (Nat.totient (r i) : ℝ)) / ∏ i, (Nat.totient (r i) : ℝ)) := by ring
    _ = y r := by rw [hmu_sq, div_self hphi_ne, mul_one, mul_one]

/-- Squared multidimensional Selberg weight
`w_n = (∑_{d_i ∣ n + h_i} λ_d)²`. -/
@[expose] def maynardWeight {k : ℕ} (h : Fin k → ℕ) (R : ℝ) (W : ℕ)
    (lam : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ maynardSupportFinset k R W, if (∀ i, d i ∣ n + h i) then lam d else 0) ^ 2

/-- First Maynard–Tao sieve sum `S₁ = ∑_{N < n ≤ 2N, n ≡ v₀ (mod W)} w_n`. -/
@[expose] def maynardS1 {k : ℕ} (h : Fin k → ℕ) (R : ℝ) (W v₀ : ℕ)
    (lam : (Fin k → ℕ) → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n ↦ n % W = v₀ % W),
    maynardWeight h R W lam n

/-- Coordinate `m` of the second Maynard–Tao sieve sum
`S₂^{(m)} = ∑_{N < n ≤ 2N, n ≡ v₀ (mod W), n + h_m prime} w_n`. -/
@[expose] def maynardS2m {k : ℕ} (h : Fin k → ℕ) (R : ℝ) (W v₀ : ℕ)
    (lam : (Fin k → ℕ) → ℝ) (N : ℕ) (m : Fin k) : ℝ :=
  ∑ n ∈ (Finset.Ioc N (2 * N)).filter (fun n ↦ n % W = v₀ % W),
    if (n + h m).Prime then maynardWeight h R W lam n else 0

/-- Total second Maynard–Tao sieve sum `S₂ = ∑_m S₂^{(m)}`. -/
@[expose] def maynardS2 {k : ℕ} (h : Fin k → ℕ) (R : ℝ) (W v₀ : ℕ)
    (lam : (Fin k → ℕ) → ℝ) (N : ℕ) : ℝ :=
  ∑ m : Fin k, maynardS2m h R W v₀ lam N m

/-- Combined Maynard–Tao sieve sum `S(N, ρ) = S₂ - ρ S₁`. -/
@[expose] def maynardSum {k : ℕ} (h : Fin k → ℕ) (R : ℝ) (W v₀ : ℕ)
    (lam : (Fin k → ℕ) → ℝ) (N : ℕ) (ρ : ℝ) : ℝ :=
  maynardS2 h R W v₀ lam N - ρ * maynardS1 h R W v₀ lam N

/-- **Maynard–Tao Pigeonhole Criterion**: if `S(N, ρ) > 0` with `0 ≤ ρ`, then there exists
`n ∈ (N, 2N]` with `n ≡ v₀ (mod W)` such that at least `⌊ρ⌋₊ + 1` of `n + h_1, …, n + h_k` are
simultaneously prime. -/
theorem exists_prime_tuple_count_ge_of_maynardSum_pos {k : ℕ} {h : Fin k → ℕ} {R : ℝ}
    {W v₀ : ℕ} {lam : (Fin k → ℕ) → ℝ} {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hpos : 0 < maynardSum h R W v₀ lam N ρ) :
    ∃ n ∈ Finset.Ioc N (2 * N), n % W = v₀ % W ∧
      ⌊ρ⌋₊ + 1 ≤ (Finset.univ.filter fun m : Fin k ↦ (n + h m).Prime).card := by
  let A := (Finset.Ioc N (2 * N)).filter (fun n ↦ n % W = v₀ % W)
  have hrew : maynardSum h R W v₀ lam N ρ =
      ∑ n ∈ A, (((Finset.univ.filter fun m : Fin k ↦ (n + h m).Prime).card : ℝ) - ρ) *
        maynardWeight h R W lam n := by
    rw [maynardSum, maynardS2, maynardS1, Finset.mul_sum]
    simp_rw [maynardS2m]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, sub_mul]
  rw [hrew] at hpos
  by_contra hall
  push Not at hall
  have hle : ∑ n ∈ A, (((Finset.univ.filter fun m : Fin k ↦ (n + h m).Prime).card : ℝ) - ρ) *
      maynardWeight h R W lam n ≤ 0 :=
    Finset.sum_nonpos fun n hn ↦ by
      have hcard_lt : (Finset.univ.filter fun m : Fin k ↦ (n + h m).Prime).card ≤ ⌊ρ⌋₊ :=
        Nat.lt_succ_iff.mp (hall n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2)
      have hcard_le : ((Finset.univ.filter fun m : Fin k ↦ (n + h m).Prime).card : ℝ) ≤ ρ :=
        (Nat.cast_le.mpr hcard_lt).trans (Nat.floor_le hρ)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcard_le) (sq_nonneg _)
  linarith

/-! ### 2. The multiplicative weight `g₂`, tail bounds, and diagonal approximations -/

/-- The multiplicative weight `g₂(r) = ∏_{p ∣ r} (p - 2)` appearing in the prime-weighted
Maynard–Tao diagonal approximation. -/
@[expose] def g2 (r : ℕ) : ℝ :=
  ∏ p ∈ r.primeFactors, ((p : ℝ) - 2)

lemma g2_one : g2 1 = 1 := by simp [g2]

lemma g2_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : a.Coprime b) :
    g2 (a * b) = g2 a * g2 b := by
  rw [g2, g2, g2, Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

lemma g2_pos_of_odd {r : ℕ} (hodd : Odd r) : 0 < g2 r :=
  Finset.prod_pos fun p hp ↦ by
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := fun h2 ↦ by
      subst h2
      rcases hodd with ⟨m, hm⟩
      omega
    have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
    linarith

/-- For every odd squarefree `n`, `∑_{r ∣ n} g₂(r) = φ(n)`. -/
theorem sum_divisors_g2_eq_totient {n : ℕ} (hn : Squarefree n) (_hodd : Odd n) :
    ∑ r ∈ n.divisors, g2 r = (Nat.totient n : ℝ) := by
  have h1 : ∏ p ∈ n.primeFactors, (1 + ((p : ℝ) - 2)) = (Nat.totient n : ℝ) := by
    have hphi : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hn]
      have hmul : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
          Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := fun S ↦ by
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert p T hpT ih =>
          intro hS
          have hp := hS p (Finset.mem_insert_self p T)
          have hT := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
          have hcop : p.Coprime (∏ q ∈ T, q) :=
            Nat.coprime_prod_right_iff.mpr fun q hq ↦
              (Nat.coprime_primes hp (hT q hq)).mpr fun h ↦ hpT (h ▸ hq)
          rw [Finset.prod_insert hpT, Finset.prod_insert hpT,
            Nat.totient_mul hcop, Nat.totient_prime hp, ih hT]
      exact hmul n.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp
    rw [hphi, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]; ring
  rw [← h1, Finset.prod_one_add]
  have hsub_eq : ∑ t ∈ n.primeFactors.powerset, ∏ p ∈ t, ((p : ℝ) - 2) =
      ∑ r ∈ n.divisors, g2 r := by
    refine Finset.sum_bij (fun t _ ↦ ∏ p ∈ t, p) (fun t ht ↦ ?_)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun r hr ↦ ?_) (fun t ht ↦ ?_)
    · rw [Finset.mem_powerset] at ht
      exact Nat.mem_divisors.mpr
        ⟨(Finset.prod_dvd_prod_of_subset _ _ id ht).trans
          (Nat.prod_primeFactors_of_squarefree hn).dvd, hn.ne_zero⟩
    · rw [Finset.mem_powerset] at ht₁ ht₂
      have hpf1 := Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (ht₁ hp)
      have hpf2 := Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (ht₂ hp)
      rw [← hpf1, ← hpf2, heq]
    · have hrd := Nat.dvd_of_mem_divisors hr
      have hrsq := hn.squarefree_of_dvd hrd
      refine ⟨r.primeFactors, Finset.mem_powerset.mpr fun p hp ↦ ?_,
        Nat.prod_primeFactors_of_squarefree hrsq⟩
      exact Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hp, (Nat.dvd_of_mem_primeFactors hp).trans hrd, hn.ne_zero⟩
    · rw [Finset.mem_powerset] at ht
      rw [g2, Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (ht hp)]
  exact hsub_eq.symm

lemma gt_of_prime_dvd_coprime_primorial {D n p : ℕ} (hcop : n.Coprime (primorial D))
    (hp : p.Prime) (hpn : p ∣ n) : D < p := by
  by_contra hle; push Not at hle
  have hpW : p ∣ primorial D := Finset.dvd_prod_of_mem id
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hp⟩)
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpn hpW)

lemma odd_of_coprime_primorial {D n : ℕ} (hD : 2 ≤ D) (hcop : n.Coprime (primorial D)) :
    Odd n := by
  refine Nat.odd_iff.mpr ?_
  by_contra hne
  have h2n : 2 ∣ n := by omega
  have := gt_of_prime_dvd_coprime_primorial hcop Nat.prime_two h2n
  omega

lemma totient_eq_prod_primeFactors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (Nat.totient n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
  have hnat : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
    have h := Nat.totient_eq_div_primeFactors_mul n
    rw [Nat.prod_primeFactors_of_squarefree hn, Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero),
      one_mul] at h
    exact h
  rw [hnat, Nat.cast_prod]
  exact Finset.prod_congr rfl fun p hp ↦ by
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]

/-- For every squarefree `d`, `d / φ(d) ≤ 2^{ω(d)}` (including `2 ∣ d`, since `2 / 1 = 2`). -/
theorem self_div_totient_le_two_pow_omega {d : ℕ} (hd : Squarefree d) :
    (d : ℝ) / (Nat.totient d : ℝ) ≤ (2 : ℝ) ^ ω d := by
  have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hd).symm
  rw [hd_eq, totient_eq_prod_primeFactors_of_squarefree hd, ← Finset.prod_div_distrib,
    ← card_primeFactors_eq_omega, ← Finset.prod_const]
  refine (show ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
      ∏ p ∈ T, (p : ℝ) / ((p : ℝ) - 1) ≤ ∏ _p ∈ T, (2 : ℝ) from fun T ↦ by
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert p S hpS ih =>
      intro hS
      have hp := hS p (Finset.mem_insert_self p S)
      have hS' := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have h1 : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
      exact mul_le_mul h1 (ih hS')
        (Finset.prod_nonneg fun q hq ↦ by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hS' q hq).two_le
          exact div_nonneg (by linarith) (by linarith))
        (by norm_num)) d.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp

private lemma cube_le_g2_pow_four {D n : ℕ} (hD : 6 ≤ D) (hn : Squarefree n)
    (hcop : n.Coprime (primorial D)) :
    (n : ℝ) ^ 3 ≤ (g2 n) ^ 4 := by
  have hn_eq : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hn).symm
  rw [hn_eq, g2, ← Finset.prod_pow, ← Finset.prod_pow]
  refine (show ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ D < p) →
      ∏ p ∈ T, (p : ℝ) ^ 3 ≤ ∏ p ∈ T, ((p : ℝ) - 2) ^ 4 from fun T ↦ by
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert p S hpS ih =>
      intro hS
      have ⟨_, hpgt⟩ := hS p (Finset.mem_insert_self p S)
      have hS' := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
      have hp7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 7 ≤ p)
      have h1 : (p : ℝ) ^ 3 ≤ ((p : ℝ) - 2) ^ 4 := by
        nlinarith [sq_nonneg ((p : ℝ) - 7)]
      exact mul_le_mul h1 (ih hS') (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity))
    n.primeFactors fun p hp ↦
      ⟨Nat.prime_of_mem_primeFactors hp,
        gt_of_prime_dvd_coprime_primorial hcop (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp)⟩

lemma sum_tail_inv_mul_sqrt_le {D M : ℕ} (hD : 1 ≤ D) :
    ∑ n ∈ Finset.Icc (D + 1) M, ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ ≤ 2 / Real.sqrt (D : ℝ) := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ ≤
        2 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 2 / Real.sqrt (n : ℝ) := fun n hn ↦ by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
    rw [hn1]
    have hs1 : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
    have hs2 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hdiff : (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) = 1 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) by linarith),
        Real.sq_sqrt (show 0 ≤ (n : ℝ) - 1 by linarith)]
    have hle_sum : Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1) ≤ 2 * Real.sqrt (n : ℝ) := by
      have : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hle_prod : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : Real.sqrt ((n : ℝ) - 1) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by linarith)
      nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) by linarith)]
    rw [div_sub_div _ _ hs1.ne' hs2.ne', inv_eq_one_div,
      div_le_div_iff₀ (mul_pos (by linarith) hs2) (mul_pos hs1 hs2)]
    have hmul : (n : ℝ) * Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ) - 2 * Real.sqrt ((n : ℝ) - 1)) =
        2 * (n : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) := by ring
    have hge1 : Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ) ≤
        2 * (n : ℝ) * Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1)) := by
      have hpos_d : 0 < Real.sqrt (n : ℝ) - Real.sqrt ((n : ℝ) - 1) := by
        nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ) by linarith),
          Real.sq_sqrt (show 0 ≤ (n : ℝ) - 1 by linarith)]
      have hmul2 : (Real.sqrt (n : ℝ) + Real.sqrt ((n : ℝ) - 1)) *
          (Real.sqrt ((n : ℝ) - 1) * Real.sqrt (n : ℝ)) ≤ 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by
        nlinarith [mul_le_mul hle_sum hle_prod (by positivity) (by positivity)]
      nlinarith
    linarith
  have htel : ∀ M : ℕ, D ≤ M →
      ∑ n ∈ Finset.Icc (D + 1) M, ((n : ℝ) * Real.sqrt (n : ℝ))⁻¹ ≤
        2 / Real.sqrt (D : ℝ) - 2 / Real.sqrt (M : ℝ) := by
    intro M hDM
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hDm : D ≤ m
      · have heq : Finset.Icc (D + 1) (m + 1) = insert (m + 1) (Finset.Icc (D + 1) m) := by
          ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [heq, Finset.sum_insert (by simp)]
        have hs := hstep (m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hs
        linarith [ih hDm]
      · have : m + 1 = D := by omega
        subst this; simp
  by_cases hDM : D ≤ M
  · exact (htel M hDM).trans (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg (M : ℝ))])
  · have : Finset.Icc (D + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity

lemma sum_sqfree_gt_one_inv_g2_sq_le {D M : ℕ} (hD : 6 ≤ D) :
    ∑ s ∈ (Finset.Icc 1 M).filter (fun s ↦ 1 < s ∧ Squarefree s ∧ s.Coprime (primorial D)),
      (g2 s)⁻¹ ^ 2 ≤ 2 / Real.sqrt (D : ℝ) := by
  have hsub :
      (Finset.Icc 1 M).filter (fun s ↦ 1 < s ∧ Squarefree s ∧ s.Coprime (primorial D)) ⊆
        Finset.Icc (D + 1) M := fun s hs ↦ by
    rcases Finset.mem_filter.mp hs with ⟨hsM, hs1, _, hcop⟩
    obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd hs1.ne'
    have hgt := gt_of_prime_dvd_coprime_primorial hcop hp hps
    exact Finset.mem_Icc.mpr ⟨by have := Nat.le_of_dvd (by omega) hps; omega,
      (Finset.mem_Icc.mp hsM).2⟩
  calc ∑ s ∈ (Finset.Icc 1 M).filter (fun s ↦ 1 < s ∧ Squarefree s ∧ s.Coprime (primorial D)),
          (g2 s)⁻¹ ^ 2
      ≤ ∑ s ∈ (Finset.Icc 1 M).filter (fun s ↦ 1 < s ∧ Squarefree s ∧ s.Coprime (primorial D)),
          ((s : ℝ) * Real.sqrt (s : ℝ))⁻¹ :=
        Finset.sum_le_sum fun s hs ↦ by
          rcases Finset.mem_filter.mp hs with ⟨_, hs1, hsq, hcop⟩
          have hg_pos : 0 < g2 s := g2_pos_of_odd (odd_of_coprime_primorial (by omega) hcop)
          have h34 := cube_le_g2_pow_four hD hsq hcop
          have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
          have hsq_le : (s : ℝ) * Real.sqrt (s : ℝ) ≤ (g2 s) ^ 2 := by
            have h1 : ((s : ℝ) * Real.sqrt (s : ℝ)) ^ 2 = (s : ℝ) ^ 3 := by
              rw [mul_pow, Real.sq_sqrt hs_pos.le]; ring
            nlinarith [sq_nonneg (g2 s)]
          rw [inv_pow]
          exact inv_anti₀ (mul_pos hs_pos (Real.sqrt_pos.mpr hs_pos)) hsq_le
    _ ≤ ∑ s ∈ Finset.Icc (D + 1) M, ((s : ℝ) * Real.sqrt (s : ℝ))⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ 2 / Real.sqrt (D : ℝ) := sum_tail_inv_mul_sqrt_le (by omega)

lemma g2_le_totient {r : ℕ} (hr : Squarefree r) (hodd : Odd r) :
    g2 r ≤ (Nat.totient r : ℝ) := by
  rw [g2, totient_eq_prod_primeFactors_of_squarefree hr]
  refine (show ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 3 ≤ p) →
      ∏ p ∈ T, ((p : ℝ) - 2) ≤ ∏ p ∈ T, ((p : ℝ) - 1) from fun T ↦ by
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert p S hpS ih =>
      intro hS
      have ⟨_, hp3⟩ := hS p (Finset.mem_insert_self p S)
      have hS' := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
      have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
      exact mul_le_mul (by linarith) (ih hS')
        (Finset.prod_nonneg fun q hq ↦ by
          have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hS' q hq).2
          linarith)
        (by linarith)) r.primeFactors fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors hp, by
      have hp_p := Nat.prime_of_mem_primeFactors hp
      have hp_ne2 : p ≠ 2 := fun h2 ↦ by
        subst h2; rcases hodd with ⟨m, hm⟩
        have := Nat.dvd_of_mem_primeFactors hp; omega
      have := hp_p.two_le; omega⟩

lemma sum_sqfree_gt_one_inv_totient_sq_le {D M : ℕ} (hD : 6 ≤ D) :
    ∑ s ∈ (Finset.Icc 1 M).filter (fun s ↦ 1 < s ∧ Squarefree s ∧ s.Coprime (primorial D)),
      (Nat.totient s : ℝ)⁻¹ ^ 2 ≤ 2 / Real.sqrt (D : ℝ) :=
  (Finset.sum_le_sum fun s hs ↦ by
    rcases Finset.mem_filter.mp hs with ⟨_, _, hsq, hcop⟩
    have hodd := odd_of_coprime_primorial (by omega) hcop
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (g2_pos_of_odd hodd) (g2_le_totient hsq hodd)) 2).trans
    (sum_sqfree_gt_one_inv_g2_sq_le hD)

lemma sum_sqfree_inv_g2_sq_le_two {D M : ℕ} (hD : 6 ≤ D) :
    ∑ s ∈ (Finset.Icc 1 M).filter (fun s ↦ Squarefree s ∧ s.Coprime (primorial D)),
      (g2 s)⁻¹ ^ 2 ≤ 2 := by
  let S := (Finset.Icc 1 M).filter (fun s ↦ Squarefree s ∧ s.Coprime (primorial D))
  let S1 := (Finset.Icc 1 M).filter (fun s ↦ 1 < s ∧ Squarefree s ∧ s.Coprime (primorial D))
  have hsub : S ⊆ insert 1 S1 := fun s hs ↦ by
    rcases Finset.mem_filter.mp hs with ⟨hsM, hsq, hcop⟩
    by_cases h1 : s = 1
    · subst h1; exact Finset.mem_insert_self 1 S1
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨hsM, by have := (Finset.mem_Icc.mp hsM).1; omega, hsq, hcop⟩)
  calc ∑ s ∈ S, (g2 s)⁻¹ ^ 2
      ≤ ∑ s ∈ insert 1 S1, (g2 s)⁻¹ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = 1 + ∑ s ∈ S1, (g2 s)⁻¹ ^ 2 := by
        rw [Finset.sum_insert (by simp [S1]), g2_one]; norm_num
    _ ≤ 1 + 2 / Real.sqrt (D : ℝ) := by linarith [sum_sqfree_gt_one_inv_g2_sq_le (M := M) hD]
    _ ≤ 2 := by
        have hsqrt : (2 : ℝ) ≤ Real.sqrt (D : ℝ) := by
          rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 4 ≤ D))
        have : 2 / Real.sqrt (D : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hsqrt
        linarith

lemma sum_sqfree_inv_totient_sq_le_two {D M : ℕ} (hD : 6 ≤ D) :
    ∑ s ∈ (Finset.Icc 1 M).filter (fun s ↦ Squarefree s ∧ s.Coprime (primorial D)),
      (Nat.totient s : ℝ)⁻¹ ^ 2 ≤ 2 :=
  (Finset.sum_le_sum fun s hs ↦ by
    rcases Finset.mem_filter.mp hs with ⟨_, hsq, hcop⟩
    have hodd := odd_of_coprime_primorial (by omega) hcop
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (g2_pos_of_odd hodd) (g2_le_totient hsq hodd)) 2).trans
    (sum_sqfree_inv_g2_sq_le_two hD)

lemma g2_mul_self_div_totient_sq_ge {D r : ℕ} (hD : 6 ≤ D) (hr : Squarefree r)
    (hcop : r.Coprime (primorial D)) :
    1 - 2 / (D : ℝ) ≤ g2 r * (r : ℝ) / (Nat.totient r : ℝ) ^ 2 := by
  have hr_eq : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hr).symm
  rw [g2, hr_eq, totient_eq_prod_primeFactors_of_squarefree hr,
    ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  have hfac : ∏ p ∈ r.primeFactors, ((p : ℝ) - 2) * (p : ℝ) / ((p : ℝ) - 1) ^ 2 =
      ∏ p ∈ r.primeFactors, (1 - ((p : ℝ) - 1)⁻¹ ^ 2) :=
    Finset.prod_congr rfl fun p hp ↦ by
      have hp1 : (p : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        linarith
      rw [inv_pow]; field_simp [hp1]; ring
  rw [hfac]
  have hprod_ge : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ D < p) →
      1 - ∑ p ∈ T, ((p : ℝ) - 1)⁻¹ ^ 2 ≤ ∏ p ∈ T, (1 - ((p : ℝ) - 1)⁻¹ ^ 2) := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert p S hpS ih =>
      intro hS
      have ⟨_, hpgt⟩ := hS p (Finset.mem_insert_self p S)
      have hS' := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
      rw [Finset.sum_insert hpS, Finset.prod_insert hpS]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 2 ≤ p)
      have ha_nn : 0 ≤ ((p : ℝ) - 1)⁻¹ ^ 2 := by positivity
      have ha_le1 : ((p : ℝ) - 1)⁻¹ ^ 2 ≤ 1 := by
        rw [inv_pow]; exact inv_le_one_of_one_le₀ (by nlinarith)
      have hS_nn : 0 ≤ ∑ q ∈ S, ((q : ℝ) - 1)⁻¹ ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
      nlinarith [ih hS']
  have hsum_le : ∑ p ∈ r.primeFactors, ((p : ℝ) - 1)⁻¹ ^ 2 ≤ 2 / (D : ℝ) := by
    let M := r + D
    have hsub : r.primeFactors.image (fun p ↦ p - 1) ⊆ Finset.Icc D M := fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      have hgt := gt_of_prime_dvd_coprime_primorial hcop
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      have hple : p ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr.ne_zero)
        (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have htel : ∀ K : ℕ, D ≤ K →
        ∑ m ∈ Finset.Icc D K, (m : ℝ)⁻¹ ^ 2 ≤ 2 / (D : ℝ) - 1 / (K : ℝ) := fun K hDK ↦ by
      induction K with
      | zero => omega
      | succ m ih =>
        by_cases hDm : D ≤ m
        · have heq : Finset.Icc D (m + 1) = insert (m + 1) (Finset.Icc D m) := by
            ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [heq, Finset.sum_insert (by simp)]
          have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
          have hstep : (((m + 1 : ℕ) : ℝ))⁻¹ ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
            push_cast
            rw [inv_pow, div_sub_div _ _ (by linarith) (by linarith),
              ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          linarith [ih hDm]
        · have hm1 : m + 1 = D := by omega
          rw [hm1]
          have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
          simp only [Finset.Icc_self, Finset.sum_singleton]
          rw [inv_pow, show 2 / (D : ℝ) - 1 / (D : ℝ) = (D : ℝ)⁻¹ by ring]
          exact inv_anti₀ (by linarith) (by nlinarith)
    calc ∑ p ∈ r.primeFactors, ((p : ℝ) - 1)⁻¹ ^ 2
        = ∑ m ∈ r.primeFactors.image (fun p ↦ p - 1), ((m : ℕ) : ℝ)⁻¹ ^ 2 := by
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
            rw [Nat.cast_sub hp1, Nat.cast_one]
          · intro p₁ hp₁ p₂ hp₂ heq
            dsimp only at heq
            have h1 := (Nat.prime_of_mem_primeFactors hp₁).one_le
            have h2 := (Nat.prime_of_mem_primeFactors hp₂).one_le
            omega
      _ ≤ ∑ m ∈ Finset.Icc D M, ((m : ℕ) : ℝ)⁻¹ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ ≤ 2 / (D : ℝ) - 1 / (M : ℝ) := htel M (by omega)
      _ ≤ 2 / (D : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  have hp_all : ∀ p ∈ r.primeFactors, p.Prime ∧ D < p := fun p hp ↦
    ⟨Nat.prime_of_mem_primeFactors hp,
      gt_of_prime_dvd_coprime_primorial hcop (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)⟩
  linarith [hprod_ge r.primeFactors hp_all]

lemma g2_mul_self_div_totient_sq_le_one {r : ℕ} (hr : Squarefree r) (hodd : Odd r) :
    g2 r * (r : ℝ) / (Nat.totient r : ℝ) ^ 2 ≤ 1 := by
  have hr_eq : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hr).symm
  rw [g2, hr_eq, totient_eq_prod_primeFactors_of_squarefree hr,
    ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine (show ∀ T : Finset ℕ, (∀ p ∈ T, 3 ≤ p) →
      ∏ p ∈ T, ((p : ℝ) - 2) * (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 from fun T ↦ by
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert p S hpS ih =>
      intro hS
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p (Finset.mem_insert_self p S)
      have hS' := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hpS]
      have h1 : ((p : ℝ) - 2) * (p : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 1 :=
        (div_le_one (by nlinarith)).mpr (by nlinarith)
      have hpr_nn : 0 ≤ ∏ q ∈ S, ((q : ℝ) - 2) * (q : ℝ) / ((q : ℝ) - 1) ^ 2 :=
        Finset.prod_nonneg fun q hq ↦ by
          have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hS' q hq
          exact div_nonneg (by nlinarith) (by nlinarith)
      exact (mul_le_mul_of_nonneg_right h1 hpr_nn).trans (by linarith [ih hS'])) r.primeFactors fun p hp ↦ by
    have hp_p := Nat.prime_of_mem_primeFactors hp
    have hp_ne2 : p ≠ 2 := fun h2 ↦ by
      subst h2; rcases hodd with ⟨m, hm⟩
      have := Nat.dvd_of_mem_primeFactors hp; omega
    have := hp_p.two_le; omega

lemma sum_sqfree_inv_g2_le_two_mul {D M : ℕ} (hD : 6 ≤ D) :
    ∑ r ∈ (Finset.Icc 1 M).filter (fun r ↦ Squarefree r ∧ r.Coprime (primorial D)), (g2 r)⁻¹ ≤
      2 * ∑ r ∈ (Finset.Icc 1 M).filter (fun r ↦ Squarefree r ∧ r.Coprime (primorial D)),
        (Nat.totient r : ℝ)⁻¹ := by
  let S := (Finset.Icc 1 M).filter (fun r ↦ Squarefree r ∧ r.Coprime (primorial D))
  have hdecomp : ∀ r ∈ S, (g2 r)⁻¹ =
      (Nat.totient r : ℝ)⁻¹ * ∑ u ∈ r.divisors, (g2 u)⁻¹ := fun r hr ↦ by
    rcases Finset.mem_filter.mp hr with ⟨_, hsq, hcop⟩
    have hodd := odd_of_coprime_primorial (by omega) hcop
    have hg_pos := g2_pos_of_odd hodd
    have hphi_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsq.ne_zero)
    have hprod : (Nat.totient r : ℝ) / g2 r = ∑ u ∈ r.divisors, (g2 u)⁻¹ := by
      have h1 : (Nat.totient r : ℝ) / g2 r = ∏ p ∈ r.primeFactors, (1 + ((p : ℝ) - 2)⁻¹) := by
        rw [totient_eq_prod_primeFactors_of_squarefree hsq, g2, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_ne2 : p ≠ 2 := fun h2 ↦ by
          subst h2; rcases hodd with ⟨m, hm⟩
          have := Nat.dvd_of_mem_primeFactors hp; omega
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
          have := (Nat.prime_of_mem_primeFactors hp).two_le; exact_mod_cast (by omega : 3 ≤ p)
        field_simp [(show (p : ℝ) - 2 ≠ 0 by linarith)]; ring
      rw [h1, Finset.prod_one_add]
      refine Finset.sum_bij (fun t _ ↦ ∏ p ∈ t, p) (fun t ht ↦ ?_)
        (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun u hu ↦ ?_) (fun t ht ↦ ?_)
      · rw [Finset.mem_powerset] at ht
        exact Nat.mem_divisors.mpr
          ⟨(Finset.prod_dvd_prod_of_subset _ _ id ht).trans
            (Nat.prod_primeFactors_of_squarefree hsq).dvd, hsq.ne_zero⟩
      · rw [Finset.mem_powerset] at ht₁ ht₂
        rw [← Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (ht₁ hp),
          ← Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (ht₂ hp), heq]
      · have hud := Nat.dvd_of_mem_divisors hu
        refine ⟨u.primeFactors, Finset.mem_powerset.mpr fun p hp ↦
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
            (Nat.dvd_of_mem_primeFactors hp).trans hud, hsq.ne_zero⟩,
          Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hud)⟩
      · rw [Finset.mem_powerset] at ht
        rw [g2, Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (ht hp),
          Finset.prod_inv_distrib]
    rw [← hprod]; field_simp [hg_pos.ne', hphi_pos.ne']
  calc ∑ r ∈ S, (g2 r)⁻¹
      = ∑ r ∈ S, ∑ u ∈ S, if u ∣ r then (Nat.totient r : ℝ)⁻¹ * (g2 u)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hdecomp r hr, Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_bij (fun u _ ↦ u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ h)
          (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
        · rcases Finset.mem_filter.mp hr with ⟨hrM, hsq, hcop⟩
          have hur := Nat.dvd_of_mem_divisors hu
          have hpos := Nat.pos_of_dvd_of_pos hur (Finset.mem_Icc.mp hrM).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hpos, (Nat.le_of_dvd (Finset.mem_Icc.mp hrM).1 hur).trans
              (Finset.mem_Icc.mp hrM).2⟩, hsq.squarefree_of_dvd hur, hcop.coprime_dvd_left hur⟩, hur⟩
        · exact ⟨u, Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hu).2,
            (Finset.mem_filter.mp hr).2.1.ne_zero⟩, rfl⟩
    _ = ∑ u ∈ S, ((Nat.totient u : ℝ)⁻¹ * (g2 u)⁻¹) *
          ∑ v ∈ S, if u * v ∈ S then (Nat.totient v : ℝ)⁻¹ else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rcases Finset.mem_filter.mp hu with ⟨huM, _, _⟩
        rw [Finset.mul_sum]
        simp_rw [mul_ite, mul_zero]
        rw [← Finset.sum_filter (p := fun x ↦ u ∣ x), ← Finset.sum_filter (p := fun v ↦ u * v ∈ S)]
        refine Finset.sum_bij (fun r _ ↦ r / u) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
          (fun v hv ↦ ?_) (fun r hr ↦ ?_)
        · rcases Finset.mem_filter.mp hr with ⟨hrS, hur⟩
          rcases Finset.mem_filter.mp hrS with ⟨hrM, hrsq, hrcop⟩
          have hvd : r / u ∣ r := Nat.div_dvd_of_dvd hur
          have hv_pos := Nat.pos_of_dvd_of_pos hvd (Finset.mem_Icc.mp hrM).1
          have hvS : r / u ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hv_pos, (Nat.le_of_dvd (Finset.mem_Icc.mp hrM).1 hvd).trans
              (Finset.mem_Icc.mp hrM).2⟩, hrsq.squarefree_of_dvd hvd, hrcop.coprime_dvd_left hvd⟩
          exact Finset.mem_filter.mpr ⟨hvS, by rwa [Nat.mul_div_cancel' hur]⟩
        · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2, heq]
        · rcases Finset.mem_filter.mp hv with ⟨_, huvS⟩
          exact ⟨u * v, Finset.mem_filter.mpr ⟨huvS, dvd_mul_right u v⟩,
            Nat.mul_div_cancel_left v (Finset.mem_Icc.mp huM).1⟩
        · rcases Finset.mem_filter.mp hr with ⟨hrS, hur⟩
          have hmul_sq : Squarefree (u * (r / u)) := by
            rw [Nat.mul_div_cancel' hur]; exact (Finset.mem_filter.mp hrS).2.1
          have hcop_uv := (Nat.squarefree_mul_iff.mp hmul_sq).1
          have hphi : (Nat.totient r : ℝ) = (Nat.totient u : ℝ) * (Nat.totient (r / u) : ℝ) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hur]
            exact_mod_cast Nat.totient_mul hcop_uv
          rw [hphi, mul_inv]; ring
    _ ≤ ∑ u ∈ S, (g2 u)⁻¹ ^ 2 *
          ∑ v ∈ S, if u * v ∈ S then (Nat.totient v : ℝ)⁻¹ else 0 := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rcases Finset.mem_filter.mp hu with ⟨_, husq, hucop⟩
        have hu_odd := odd_of_coprime_primorial (by omega) hucop
        have hg_pos := g2_pos_of_odd hu_odd
        have hle : (Nat.totient u : ℝ)⁻¹ ≤ (g2 u)⁻¹ :=
          inv_anti₀ hg_pos (g2_le_totient husq hu_odd)
        have hcoef : (Nat.totient u : ℝ)⁻¹ * (g2 u)⁻¹ ≤ (g2 u)⁻¹ ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hg_pos.le)
        exact mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
    _ ≤ (∑ u ∈ S, (g2 u)⁻¹ ^ 2) * ∑ v ∈ S, (Nat.totient v : ℝ)⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun v _ ↦ by split_ifs with h <;> [exact le_rfl; exact by positivity]) (by positivity)
    _ ≤ 2 * ∑ v ∈ S, (Nat.totient v : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (sum_sqfree_inv_g2_sq_le_two hD)
          (Finset.sum_nonneg fun _ _ ↦ by positivity)

lemma sum_sqfree_self_div_totient_sq_le_two_mul {D M : ℕ} (hD : 6 ≤ D) :
    ∑ r ∈ (Finset.Icc 1 M).filter (fun r ↦ Squarefree r ∧ r.Coprime (primorial D)),
      (r : ℝ) / (Nat.totient r : ℝ) ^ 2 ≤
      2 * ∑ r ∈ (Finset.Icc 1 M).filter (fun r ↦ Squarefree r ∧ r.Coprime (primorial D)),
        (Nat.totient r : ℝ)⁻¹ := by
  let S := (Finset.Icc 1 M).filter (fun r ↦ Squarefree r ∧ r.Coprime (primorial D))
  have hdecomp : ∀ r ∈ S, (r : ℝ) / (Nat.totient r : ℝ) ^ 2 =
      (Nat.totient r : ℝ)⁻¹ * ∑ u ∈ r.divisors, (Nat.totient u : ℝ)⁻¹ := fun r hr ↦ by
    rcases Finset.mem_filter.mp hr with ⟨hrM, hsq, _⟩
    have hr_pos : 0 < r := (Finset.mem_Icc.mp hrM).1
    have hphi_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr_pos
    have hprod : (r : ℝ) / (Nat.totient r : ℝ) = ∑ u ∈ r.divisors, (Nat.totient u : ℝ)⁻¹ := by
      have h1 : (r : ℝ) / (Nat.totient r : ℝ) = ∏ p ∈ r.primeFactors, (1 + ((p : ℝ) - 1)⁻¹) := by
        have hr_eq : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod]
          exact congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hsq).symm
        rw [hr_eq, totient_eq_prod_primeFactors_of_squarefree hsq, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
      rw [h1, Finset.prod_one_add]
      refine Finset.sum_bij (fun t _ ↦ ∏ p ∈ t, p) (fun t ht ↦ ?_)
        (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun u hu ↦ ?_) (fun t ht ↦ ?_)
      · rw [Finset.mem_powerset] at ht
        exact Nat.mem_divisors.mpr
          ⟨(Finset.prod_dvd_prod_of_subset _ _ id ht).trans
            (Nat.prod_primeFactors_of_squarefree hsq).dvd, hsq.ne_zero⟩
      · rw [Finset.mem_powerset] at ht₁ ht₂
        rw [← Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (ht₁ hp),
          ← Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (ht₂ hp), heq]
      · have hud := Nat.dvd_of_mem_divisors hu
        refine ⟨u.primeFactors, Finset.mem_powerset.mpr fun p hp ↦
          Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
            (Nat.dvd_of_mem_primeFactors hp).trans hud, hsq.ne_zero⟩,
          Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hud)⟩
      · rw [Finset.mem_powerset] at ht
        have htsq : Squarefree (∏ p ∈ t, p) :=
          hsq.squarefree_of_dvd ((Finset.prod_dvd_prod_of_subset _ _ id ht).trans
            (Nat.prod_primeFactors_of_squarefree hsq).dvd)
        rw [totient_eq_prod_primeFactors_of_squarefree htsq,
          Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (ht hp),
          Finset.prod_inv_distrib]

    rw [← hprod]; field_simp [hphi_pos.ne']
  calc ∑ r ∈ S, (r : ℝ) / (Nat.totient r : ℝ) ^ 2
      = ∑ r ∈ S, ∑ u ∈ S, if u ∣ r then (Nat.totient r : ℝ)⁻¹ * (Nat.totient u : ℝ)⁻¹ else 0 := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hdecomp r hr, Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_bij (fun u _ ↦ u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ h)
          (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
        · rcases Finset.mem_filter.mp hr with ⟨hrM, hsq, hcop⟩
          have hur := Nat.dvd_of_mem_divisors hu
          have hpos := Nat.pos_of_dvd_of_pos hur (Finset.mem_Icc.mp hrM).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hpos, (Nat.le_of_dvd (Finset.mem_Icc.mp hrM).1 hur).trans
              (Finset.mem_Icc.mp hrM).2⟩, hsq.squarefree_of_dvd hur, hcop.coprime_dvd_left hur⟩, hur⟩
        · exact ⟨u, Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hu).2,
            (Finset.mem_filter.mp hr).2.1.ne_zero⟩, rfl⟩
    _ = ∑ u ∈ S, (Nat.totient u : ℝ)⁻¹ ^ 2 *
          ∑ v ∈ S, if u * v ∈ S then (Nat.totient v : ℝ)⁻¹ else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        rcases Finset.mem_filter.mp hu with ⟨huM, _, _⟩
        rw [Finset.mul_sum]
        simp_rw [mul_ite, mul_zero]
        rw [← Finset.sum_filter (p := fun x ↦ u ∣ x), ← Finset.sum_filter (p := fun v ↦ u * v ∈ S)]
        refine Finset.sum_bij (fun r _ ↦ r / u) (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)
          (fun v hv ↦ ?_) (fun r hr ↦ ?_)
        · rcases Finset.mem_filter.mp hr with ⟨hrS, hur⟩
          rcases Finset.mem_filter.mp hrS with ⟨hrM, hrsq, hrcop⟩
          have hvd : r / u ∣ r := Nat.div_dvd_of_dvd hur
          have hv_pos := Nat.pos_of_dvd_of_pos hvd (Finset.mem_Icc.mp hrM).1
          have hvS : r / u ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hv_pos, (Nat.le_of_dvd (Finset.mem_Icc.mp hrM).1 hvd).trans
              (Finset.mem_Icc.mp hrM).2⟩, hrsq.squarefree_of_dvd hvd, hrcop.coprime_dvd_left hvd⟩
          exact Finset.mem_filter.mpr ⟨hvS, by rwa [Nat.mul_div_cancel' hur]⟩
        · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2, heq]
        · rcases Finset.mem_filter.mp hv with ⟨_, huvS⟩
          exact ⟨u * v, Finset.mem_filter.mpr ⟨huvS, dvd_mul_right u v⟩,
            Nat.mul_div_cancel_left v (Finset.mem_Icc.mp huM).1⟩
        · rcases Finset.mem_filter.mp hr with ⟨hrS, hur⟩
          have hmul_sq : Squarefree (u * (r / u)) := by
            rw [Nat.mul_div_cancel' hur]; exact (Finset.mem_filter.mp hrS).2.1
          have hcop_uv := (Nat.squarefree_mul_iff.mp hmul_sq).1
          have hphi : (Nat.totient r : ℝ) = (Nat.totient u : ℝ) * (Nat.totient (r / u) : ℝ) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hur]
            exact_mod_cast Nat.totient_mul hcop_uv
          rw [hphi, mul_inv]; ring
    _ ≤ (∑ u ∈ S, (Nat.totient u : ℝ)⁻¹ ^ 2) * ∑ v ∈ S, (Nat.totient v : ℝ)⁻¹ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun v _ ↦ by split_ifs with h <;> [exact le_rfl; exact by positivity]) (by positivity)
    _ ≤ 2 * ∑ v ∈ S, (Nat.totient v : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (sum_sqfree_inv_totient_sq_le_two hD)
          (Finset.sum_nonneg fun _ _ ↦ by positivity)

private lemma card_ap_Ioc_sub_le (N q a : ℕ) (hq : 0 < q) :
    |(((Finset.Ioc N (2 * N)).filter (fun n ↦ n % q = a % q)).card : ℝ) - (N : ℝ) / (q : ℝ)| ≤ 1 := by
  let r := a % q
  have hr : r < q := Nat.mod_lt a hq
  have hcount : ∀ M : ℕ, ((Finset.Ioc 0 M).filter (fun n ↦ n % q = r)).card =
      if r = 0 then M / q else (M + q - r) / q := fun M ↦ by
    by_cases hr0 : r = 0
    · have hcard_Icc : (Finset.Icc 1 (M / q)).card = M / q := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [ite_eq_left hr0, ← hcard_Icc]
      refine Finset.card_bij (fun n _ ↦ n / q) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_)
        (fun t ht ↦ ?_)
      · rcases Finset.mem_filter.mp hn with ⟨hI, hm⟩
        rcases Finset.mem_Ioc.mp hI with ⟨h0, hM⟩
        have hd : q * (n / q) = n := by
          have := Nat.div_add_mod n q; rw [hm, hr0, add_zero] at this; exact this
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h0 ⟨n / q, hd.symm⟩) hq, Nat.div_le_div_right hM⟩
      · rcases Finset.mem_filter.mp hn₁ with ⟨_, hm₁⟩
        rcases Finset.mem_filter.mp hn₂ with ⟨_, hm₂⟩
        rw [← Nat.div_add_mod n₁ q, ← Nat.div_add_mod n₂ q, heq, hm₁, hm₂]
      · rcases Finset.mem_Icc.mp ht with ⟨ht1, htM⟩
        refine ⟨q * t, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨Nat.mul_pos hq ht1, (Nat.mul_le_mul_left q htM).trans (Nat.mul_div_le M q)⟩,
          by simp [hr0]⟩, Nat.mul_div_cancel_left t hq⟩
    · have hcard_Icc : (Finset.Icc 1 ((M + q - r) / q)).card = (M + q - r) / q := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [ite_eq_right hr0, ← hcard_Icc]
      refine Finset.card_bij (fun n _ ↦ n / q + 1) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_)
        (fun t ht ↦ ?_)
      · rcases Finset.mem_filter.mp hn with ⟨hI, hm⟩
        rcases Finset.mem_Ioc.mp hI with ⟨_, hM⟩
        have hd : q * (n / q) + r = n := by
          have := Nat.div_add_mod n q; rwa [hm] at this
        refine Finset.mem_Icc.mpr ⟨Nat.succ_pos _, ?_⟩
        rw [Nat.le_div_iff_mul_le hq]
        have : (n / q + 1) * q = q * (n / q) + q := by ring
        omega
      · rcases Finset.mem_filter.mp hn₁ with ⟨_, hm₁⟩
        rcases Finset.mem_filter.mp hn₂ with ⟨_, hm₂⟩
        have hqeq : n₁ / q = n₂ / q := by omega
        rw [← Nat.div_add_mod n₁ q, ← Nat.div_add_mod n₂ q, hqeq, hm₁, hm₂]
      · rcases Finset.mem_Icc.mp ht with ⟨ht1, htM⟩
        have hle : t * q ≤ M + q - r := (Nat.le_div_iff_mul_le hq).mp htM
        have hlt : q * (t - 1) + r ≤ M := by
          have hmul : q * t = q * (t - 1) + q := by
            conv_lhs => rw [show t = t - 1 + 1 by omega, mul_add, mul_one]
          rw [mul_comm] at hle
          omega
        refine ⟨q * (t - 1) + r, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hlt⟩,
          by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩, ?_⟩
        rw [Nat.mul_add_div hq, Nat.div_eq_of_lt hr]; omega
  have hdiff : ((Finset.Ioc N (2 * N)).filter (fun n ↦ n % q = r)).card +
      ((Finset.Ioc 0 N).filter (fun n ↦ n % q = r)).card =
      ((Finset.Ioc 0 (2 * N)).filter (fun n ↦ n % q = r)).card := by
    have hun : (Finset.Ioc N (2 * N)).filter (fun n ↦ n % q = r) ∪
        (Finset.Ioc 0 N).filter (fun n ↦ n % q = r) =
        (Finset.Ioc 0 (2 * N)).filter (fun n ↦ n % q = r) := by
      ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]; omega
    have hdisj : Disjoint ((Finset.Ioc N (2 * N)).filter (fun n ↦ n % q = r))
        ((Finset.Ioc 0 N).filter (fun n ↦ n % q = r)) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hcast : (((Finset.Ioc N (2 * N)).filter (fun n ↦ n % q = r)).card : ℝ) =
      (((Finset.Ioc 0 (2 * N)).filter (fun n ↦ n % q = r)).card : ℝ) -
      (((Finset.Ioc 0 N).filter (fun n ↦ n % q = r)).card : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) hdiff; push_cast at this; linarith
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [hcast, hcount (2 * N), hcount N]
  have hdiv_bound : ∀ X : ℕ, ((X : ℝ) / (q : ℝ)) - 1 ≤ ((X / q : ℕ) : ℝ) ∧
      ((X / q : ℕ) : ℝ) ≤ (X : ℝ) / (q : ℝ) := fun X ↦ by
    have h1 : q * (X / q) ≤ X := Nat.mul_div_le X q
    have h2 : X < q * (X / q + 1) := by
      have := Nat.lt_div_mul_add hq (a := X); rw [mul_add, mul_one, mul_comm]; omega
    have h1R : (q : ℝ) * ((X / q : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
    have h2R : (X : ℝ) < (q : ℝ) * (((X / q : ℕ) : ℝ) + 1) := by exact_mod_cast h2
    exact ⟨(sub_le_iff_le_add).mpr ((div_le_iff₀ hqR).mpr (by linarith)),
      (le_div_iff₀ hqR).mpr (by linarith)⟩
  by_cases hr0 : r = 0
  · rw [ite_eq_left hr0, ite_eq_left hr0]
    have h1 := hdiv_bound (2 * N); have h2 := hdiv_bound N
    push_cast at h1
    have hsub : 2 * (N : ℝ) / (q : ℝ) - (N : ℝ) / (q : ℝ) = (N : ℝ) / (q : ℝ) := by ring
    rw [abs_le]; constructor <;> linarith
  · rw [ite_eq_right hr0, ite_eq_right hr0]
    have h1 := hdiv_bound (2 * N + q - r); have h2 := hdiv_bound (N + q - r)
    have hs1 : ((2 * N + q - r : ℕ) : ℝ) = 2 * (N : ℝ) + (q : ℝ) - (r : ℝ) := by
      have : r ≤ 2 * N + q := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    have hs2 : ((N + q - r : ℕ) : ℝ) = (N : ℝ) + (q : ℝ) - (r : ℝ) := by
      have : r ≤ N + q := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hs1] at h1; rw [hs2] at h2
    have hsub : (2 * (N : ℝ) + (q : ℝ) - (r : ℝ)) / (q : ℝ) -
        ((N : ℝ) + (q : ℝ) - (r : ℝ)) / (q : ℝ) = (N : ℝ) / (q : ℝ) := by ring
    rw [abs_le]; constructor <;> linarith

private lemma exists_crt_system {k : ℕ} {m : Fin k → ℕ} {W : ℕ}
    (hm_pos : ∀ i, 0 < m i) (_hW_pos : 0 < W)
    (hm_cop : ∀ i j, i ≠ j → (m i).Coprime (m j))
    (hW_cop : ∀ i, W.Coprime (m i))
    (v₀ : ℕ) (h : Fin k → ℕ) :
    ∃ a : ℕ, a % W = v₀ % W ∧ (∀ i, (a + h i) % m i = 0) ∧
      ∀ n : ℕ, (n % W = v₀ % W ∧ ∀ i, m i ∣ n + h i) ↔
        n % (W * ∏ i : Fin k, m i) = a % (W * ∏ i : Fin k, m i) := by
  let M : Fin (k + 1) → ℕ := Fin.cons W m
  let r : Fin (k + 1) → ℕ := Fin.cons (v₀ % W) fun i ↦ (m i - h i % m i) % m i
  have hM_cop : ∀ i j : Fin (k + 1), i ≠ j → (M i).Coprime (M j) := fun i j hij ↦ by
    revert hij
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hij
    · exact (hij rfl).elim
    · exact hW_cop j'
    · exact (hW_cop i').symm
    · exact hm_cop i' j' fun heq ↦ hij (congrArg Fin.succ heq)
  have hbuild : ∀ s : Finset (Fin (k + 1)),
      ∃ a : ℕ, ∀ i ∈ s, a ≡ r i [MOD M i] := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | @insert i t hit ih =>
      obtain ⟨a₀, ha₀⟩ := ih
      have hcop : (M i).Coprime (∏ j ∈ t, M j) :=
        Nat.coprime_prod_right_iff.mpr fun j hj ↦ hM_cop i j fun h ↦ hit (h ▸ hj)
      let c := Nat.chineseRemainder hcop (r i) a₀
      refine ⟨c.val, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjt
      · exact c.property.1
      · exact (c.property.2.of_dvd (Finset.dvd_prod_of_mem M hjt)).trans (ha₀ j hjt)
  obtain ⟨a, ha⟩ := hbuild Finset.univ
  have haW : a % W = v₀ % W := by
    have := ha 0 (Finset.mem_univ 0)
    simp only [Nat.ModEq, M, r, Fin.cons_zero, Nat.mod_mod] at this
    exact this
  have ham : ∀ i, (a + h i) % m i = 0 := fun i ↦ by
    have h1 := ha i.succ (Finset.mem_univ i.succ)
    simp only [Nat.ModEq, M, r, Fin.cons_succ] at h1
    have hlt : h i % m i < m i := Nat.mod_lt _ (hm_pos i)
    rw [Nat.add_mod, h1, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hlt.le, Nat.mod_self]
  refine ⟨a, haW, ham, fun n ↦ ?_⟩
  have hprod_eq : W * ∏ i : Fin k, m i = ∏ i : Fin (k + 1), M i := by
    rw [Fin.prod_univ_succ]; rfl
  have hdvd_iff : ∀ (s : Finset (Fin (k + 1))) (x : ℕ),
      (∀ i ∈ s, M i ∣ x) ↔ (∏ i ∈ s, M i) ∣ x := fun s x ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hit ih =>
      rw [Finset.prod_insert hit]
      constructor
      · intro h
        have hcop : (M i).Coprime (∏ j ∈ t, M j) :=
          Nat.coprime_prod_right_iff.mpr fun j hj ↦ hM_cop i j fun heq ↦ hit (heq ▸ hj)
        exact hcop.mul_dvd_of_dvd_of_dvd (h i (Finset.mem_insert_self i t))
          (ih.mp fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
      · intro h j hj
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact (dvd_mul_right _ _).trans h
        · exact (ih.mpr ((dvd_mul_left _ _).trans h)) j hjt
  rw [hprod_eq]
  constructor
  · rintro ⟨hnW, hnm⟩
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), n ≡ a [MOD M i] := fun i _ ↦ by
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · change n % W = a % W; rw [hnW, haW]
      · change n % m i' = a % m i'
        have h1 : (n + h i') % m i' = 0 := Nat.mod_eq_zero_of_dvd (hnm i')
        have h2 : (a + h i') % m i' = 0 := ham i'
        have := Nat.ModEq.add_right_cancel' (h i') (show n + h i' ≡ a + h i' [MOD m i'] by
          change (n + h i') % m i' = (a + h i') % m i'; rw [h1, h2])
        exact this
    have hz : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))), (M i : ℤ) ∣ (n : ℤ) - (a : ℤ) :=
      fun i hi ↦ (Nat.modEq_iff_dvd.mp (hall i hi).symm)
    have hM_dvd : (∏ i : Fin (k + 1), M i : ℤ) ∣ (n : ℤ) - (a : ℤ) := by
      have hcast : ∀ s : Finset (Fin (k + 1)),
          (∀ i ∈ s, (M i : ℤ) ∣ (n : ℤ) - (a : ℤ)) →
          (∏ i ∈ s, (M i : ℤ)) ∣ (n : ℤ) - (a : ℤ) := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert i t hit ih =>
          intro hs; rw [Finset.prod_insert hit]
          have hcop : IsCoprime (M i : ℤ) (∏ j ∈ t, (M j : ℤ)) := by
            have hcN : (M i).Coprime (∏ j ∈ t, M j) :=
              Nat.coprime_prod_right_iff.mpr fun j hj ↦ hM_cop i j fun heq ↦ hit (heq ▸ hj)
            simpa [Nat.cast_prod] using (Nat.isCoprime_iff_coprime.mpr hcN)
          exact hcop.mul_dvd (hs i (Finset.mem_insert_self i t))
            (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      simpa [Nat.cast_prod] using hcast Finset.univ hz
    exact (Nat.modEq_iff_dvd.mpr (by simpa [Nat.cast_prod] using hM_dvd)).symm
  · intro hmod
    have hcoord : ∀ i : Fin (k + 1), n ≡ a [MOD M i] := fun i ↦
      Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem M (Finset.mem_univ i)) hmod
    refine ⟨?_, fun i ↦ ?_⟩
    · have := hcoord 0; change n % W = a % W at this; rw [this, haW]
    · have := (hcoord i.succ).add_right (h i)
      change (n + h i) % m i = (a + h i) % m i at this
      exact Nat.dvd_of_mod_eq_zero (by rw [this, ham i])

/-- Maximum prime-distribution error in arithmetic progressions modulo `q` on `(N, 2N]`
relative to `(π(2N) - π(N)) / φ(q)`, defined directly via
`TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass`. -/
@[expose] def primeAPMaxErr (N q : ℕ) : ℝ :=
  if hq : 0 < q then
    ((Finset.range q).filter fun a ↦ a.Coprime q).sup'
      ⟨1 % q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt 1 hq), by
        by_cases hq1 : q = 1; · subst hq1; simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < q)]; simp⟩⟩
      fun a ↦
        |((TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass (a : ZMod q) (2 * N) : ℝ) -
            (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass (a : ZMod q) N : ℝ)) -
          (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)|
  else 0

private lemma primeCountingResidueClass_sub_eq_card_Ioc (N q a : ℕ) :
    (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass (a : ZMod q) (2 * N) : ℝ) -
        (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass (a : ZMod q) N : ℝ) =
      (((Finset.Ioc N (2 * N)).filter fun p ↦ p.Prime ∧ p % q = a % q).card : ℝ) := by
  let A := (2 * N).primesLE.filter fun p : ℕ ↦ (p : ZMod q) = (a : ZMod q)
  let B := N.primesLE.filter fun p : ℕ ↦ (p : ZMod q) = (a : ZMod q)
  have hsub : B ⊆ A := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpl, hm⟩
    have hmem := Nat.mem_primesLE.mp hpl
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hmem.1.trans (by omega), hmem.2⟩, hm⟩
  have hsdiff : A \ B = (Finset.Ioc N (2 * N)).filter fun p ↦ p.Prime ∧ p % q = a % q := by
    ext p
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc,
      ZMod.natCast_eq_natCast_iff']
    constructor
    · rintro ⟨⟨⟨hle2, hp⟩, hm⟩, hnot⟩
      exact ⟨⟨by by_contra hle; exact hnot ⟨⟨by omega, hp⟩, hm⟩, hle2⟩, hp, hm⟩
    · rintro ⟨⟨hgt, hle2⟩, hp, hm⟩
      exact ⟨⟨⟨hle2, hp⟩, hm⟩, fun h ↦ by omega⟩
  have hcard : A.card = B.card + (A \ B).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  have hcardR : (A.card : ℝ) - (B.card : ℝ) = ((A \ B).card : ℝ) := by
    have : (A.card : ℝ) = (B.card : ℝ) + ((A \ B).card : ℝ) := by exact_mod_cast hcard
    linarith
  simpa only [TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass, A, B, hsdiff]
    using hcardR

/-- Explicit **level-of-distribution hypothesis** `θ` for primes in arithmetic progressions on
`(N, 2N]` (Bombieri–Vinogradov corresponds to every `θ < 1/2`; Elliott–Halberstam to every
`θ < 1`). Stated purely as a theorem hypothesis — never assumed as an axiom or structure field. -/
@[expose] def HasLevelOfDistribution (θ : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
    ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, primeAPMaxErr N q ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ A

/-- Off-diagonal index pairs `{(i, j) : Fin k × Fin k | i ≠ j}`. -/
private def offDiagPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun e : Fin k × Fin k ↦ e.1 ≠ e.2

/-- First Maynard–Tao main term (with pairwise coprimality enforced across coordinates). -/
@[expose] def maynardS1Main (k : ℕ) (R : ℝ) (W N : ℕ) (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  (N : ℝ) / (W : ℝ) *
    ∑ d₁ ∈ maynardSupportFinset k R W, ∑ d₂ ∈ maynardSupportFinset k R W,
      if (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
        lam d₁ * lam d₂ / ∏ i : Fin k, (Nat.lcm (d₁ i) (d₂ i) : ℝ)
      else 0

/-- First Maynard–Tao diagonal quadratic form approximating `maynardS1Main`:
`(N / W) * ∑_{r ∈ S} y_r² / ∏_i φ(r_i)`. -/
@[expose] def maynardS1Diag (k : ℕ) (R : ℝ) (W N : ℕ) (y : (Fin k → ℕ) → ℝ) : ℝ :=
  (N : ℝ) / (W : ℝ) *
    ∑ r ∈ maynardSupportFinset k R W, (y r) ^ 2 / ∏ i : Fin k, (Nat.totient (r i) : ℝ)

lemma coprime_of_dvd_shift_coprime_primorial {k D₀ W : ℕ} {h : Fin k → ℕ}
    (hW : W = primorial D₀) (hh_inj : Function.Injective h) (hh_le : ∀ i, h i ≤ D₀)
    {d₁ d₂ : Fin k → ℕ} (hc1 : ∀ i, (d₁ i).Coprime W) (_hc2 : ∀ i, (d₂ i).Coprime W)
    {n : ℕ} (hd1 : ∀ i, d₁ i ∣ n + h i) (hd2 : ∀ i, d₂ i ∣ n + h i)
    {i j : Fin k} (hij : i ≠ j) : (d₁ i).Coprime (d₂ j) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ n + h i := (hpg.trans (Nat.gcd_dvd_left _ _)).trans (hd1 i)
  have hp2 : p ∣ n + h j := (hpg.trans (Nat.gcd_dvd_right _ _)).trans (hd2 j)
  have hgt : D₀ < p := gt_of_prime_dvd_coprime_primorial (hW ▸ hc1 i) hp
    (hpg.trans (Nat.gcd_dvd_left _ _))
  have hne_h : h i ≠ h j := fun heq ↦ hij (hh_inj heq)
  rcases lt_or_gt_of_ne hne_h with hlt | hgt'
  · have heq : n + h j = (n + h i) + (h j - h i) := by omega
    have hdiv : p ∣ h j - h i := (Nat.dvd_add_right hp1).mp (heq ▸ hp2)
    have := Nat.le_of_dvd (by omega) hdiv; have := hh_le j; omega
  · have heq : n + h i = (n + h j) + (h i - h j) := by omega
    have hdiv : p ∣ h i - h j := (Nat.dvd_add_right hp2).mp (heq ▸ hp1)
    have := Nat.le_of_dvd (by omega) hdiv; have := hh_le i; omega

/-- Remainder bound between `maynardS1` and `maynardS1Main`. -/
theorem abs_maynardS1_sub_main_le {k D₀ : ℕ} {h : Fin k → ℕ} {R : ℝ} {v₀ : ℕ}
    (lam : (Fin k → ℕ) → ℝ) (N : ℕ)
    (hh_inj : Function.Injective h) (hh_le : ∀ i, h i ≤ D₀) :
    |maynardS1 h R (primorial D₀) v₀ lam N -
      maynardS1Main k R (primorial D₀) N lam| ≤
      (∑ d ∈ maynardSupportFinset k R (primorial D₀), |lam d|) ^ 2 := by
  let W := primorial D₀
  let S := maynardSupportFinset k R W
  let A := (Finset.Ioc N (2 * N)).filter fun n ↦ n % W = v₀ % W
  have hW_pos : 0 < W := primorial_pos D₀
  have hS1_eq : maynardS1 h R W v₀ lam N =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
          lam d₁ * lam d₂ * ((A.filter fun n ↦ ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i).card : ℝ)
        else 0 := by
    rw [maynardS1]
    calc ∑ n ∈ A, (∑ d ∈ S, if (∀ i, d i ∣ n + h i) then lam d else 0) ^ 2
        = ∑ n ∈ A, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            (if (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i) then lam d₁ * lam d₂ else 0) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
          have hiff : ((∀ i, d₁ i ∣ n + h i) ∧ (∀ i, d₂ i ∣ n + h i)) ↔
              (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i) :=
            ⟨fun ⟨h1, h2⟩ i ↦ Nat.lcm_dvd (h1 i) (h2 i),
             fun hl ↦ ⟨fun i ↦ (Nat.dvd_lcm_left _ _).trans (hl i),
                       fun i ↦ (Nat.dvd_lcm_right _ _).trans (hl i)⟩⟩
          by_cases h1 : ∀ i, d₁ i ∣ n + h i <;> by_cases h2 : ∀ i, d₂ i ∣ n + h i
          · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
          · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_eq_right (mt hiff.mpr (by tauto))]
          · rw [ite_eq_right h1, zero_mul, ite_eq_right (mt hiff.mpr (by tauto))]
          · rw [ite_eq_right h1, zero_mul, ite_eq_right (mt hiff.mpr (by tauto))]
      _ = ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            ∑ n ∈ A, (if (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i) then lam d₁ * lam d₂ else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
          by_cases hcop : ∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)
          · rw [ite_eq_left hcop, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          · rw [ite_eq_right hcop]
            refine Finset.sum_eq_zero fun n _ ↦ ?_
            rw [ite_eq_right]; intro hl
            exact hcop fun i j hij ↦ coprime_of_dvd_shift_coprime_primorial rfl hh_inj hh_le
              (coprime_W_coord_of_mem_maynardSupport hd₁)
              (coprime_W_coord_of_mem_maynardSupport hd₂)
              (fun l ↦ (Nat.dvd_lcm_left _ _).trans (hl l))
              (fun l ↦ (Nat.dvd_lcm_right _ _).trans (hl l)) hij
  rw [hS1_eq, maynardS1Main, Finset.mul_sum]
  have hsub_eq :
      (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
          lam d₁ * lam d₂ * ((A.filter fun n ↦ ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i).card : ℝ)
        else 0) -
      (∑ d₁ ∈ S, (N : ℝ) / (W : ℝ) * ∑ d₂ ∈ S,
        if (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
          lam d₁ * lam d₂ / ∏ i : Fin k, (Nat.lcm (d₁ i) (d₂ i) : ℝ)
        else 0) =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
          lam d₁ * lam d₂ *
            (((A.filter fun n ↦ ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i).card : ℝ) -
              (N : ℝ) / ((W * ∏ i : Fin k, Nat.lcm (d₁ i) (d₂ i) : ℕ) : ℝ))
        else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    split_ifs
    · push_cast; rw [div_mul_eq_div_div]; ring
    · ring
  rw [hsub_eq]
  calc |∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
            lam d₁ * lam d₂ *
              (((A.filter fun n ↦ ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i).card : ℝ) -
                (N : ℝ) / ((W * ∏ i : Fin k, Nat.lcm (d₁ i) (d₂ i) : ℕ) : ℝ))
          else 0|
      ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          |if (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
            lam d₁ * lam d₂ *
              (((A.filter fun n ↦ ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i).card : ℝ) -
                (N : ℝ) / ((W * ∏ i : Fin k, Nat.lcm (d₁ i) (d₂ i) : ℕ) : ℝ))
          else 0| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S, |lam d₁| * |lam d₂| := by
        refine Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ ?_
        by_cases hcop : ∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)
        · rw [ite_eq_left hcop, abs_mul, abs_mul]
          have hm_pos : ∀ i, 0 < Nat.lcm (d₁ i) (d₂ i) := fun i ↦
            Nat.pos_of_ne_zero (Nat.lcm_ne_zero
              ((mem_maynardSupportFinset_iff.mp hd₁).1 i |> Nat.pos_iff_ne_zero.mp)
              ((mem_maynardSupportFinset_iff.mp hd₂).1 i |> Nat.pos_iff_ne_zero.mp))
          have hm_cop : ∀ i j, i ≠ j → (Nat.lcm (d₁ i) (d₂ i)).Coprime (Nat.lcm (d₁ j) (d₂ j)) :=
            fun i j hij ↦
              (((coprime_coords_of_mem_maynardSupport hd₁ hij).mul_right
                  (hcop i j hij)).mul_left
                ((hcop j i hij.symm).symm.mul_right
                  (coprime_coords_of_mem_maynardSupport hd₂ hij)))
                |>.coprime_dvd_left (Nat.lcm_dvd_mul _ _) |>.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
          have hW_cop : ∀ i, W.Coprime (Nat.lcm (d₁ i) (d₂ i)) := fun i ↦
            ((coprime_W_coord_of_mem_maynardSupport hd₁ i).symm.mul_right
              (coprime_W_coord_of_mem_maynardSupport hd₂ i).symm).coprime_dvd_right
              (Nat.lcm_dvd_mul _ _)
          obtain ⟨a, _, _, hcrt⟩ := exists_crt_system hm_pos hW_pos hm_cop hW_cop v₀ h
          have hfil : A.filter (fun n ↦ ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i) =
              (Finset.Ioc N (2 * N)).filter fun n ↦
                n % (W * ∏ i, Nat.lcm (d₁ i) (d₂ i)) = a % (W * ∏ i, Nat.lcm (d₁ i) (d₂ i)) := by
            ext n; simp only [A, Finset.mem_filter, and_assoc]; exact and_congr_right fun _ ↦ hcrt n
          rw [hfil]
          have hq_pos : 0 < W * ∏ i, Nat.lcm (d₁ i) (d₂ i) :=
            Nat.mul_pos hW_pos (Finset.prod_pos fun i _ ↦ hm_pos i)
          exact mul_le_of_le_one_right (by positivity) (card_ap_Ioc_sub_le N _ a hq_pos)
        · rw [ite_eq_right hcop, abs_zero]; positivity
    _ = (∑ d ∈ S, |lam d|) ^ 2 := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun d₁ _ ↦ (Finset.mul_sum _ _ _).symm

/-- Elementary bound `(1 + x)^m - 1 ≤ 2 * m * x` when `0 ≤ x` and `m * x ≤ 1`. -/
lemma add_one_pow_sub_one_le {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hmx : (m : ℝ) * x ≤ 1) :
    (1 + x) ^ m - 1 ≤ 2 * (m : ℝ) * x := by
  have hexp : (1 + x) ^ m ≤ Real.exp ((m : ℝ) * x) := by
    calc (1 + x) ^ m ≤ (Real.exp x) ^ m :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) m
      _ = Real.exp ((m : ℝ) * x) := (Real.exp_nat_mul x m).symm
  have hlin : Real.exp ((m : ℝ) * x) ≤ 1 + 2 * ((m : ℝ) * x) := by
    have h1 : 1 - (m : ℝ) * x ≤ Real.exp (-((m : ℝ) * x)) := by
      linarith [Real.add_one_le_exp (-((m : ℝ) * x))]
    have hprod : Real.exp ((m : ℝ) * x) * Real.exp (-((m : ℝ) * x)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    -- Use Taylor bound for t ∈ [0, 1] directly via Real.exp_bound or 1 + t + t^2
    have ht_nn : 0 ≤ (m : ℝ) * x := mul_nonneg (Nat.cast_nonneg m) hx
    have hb := Real.exp_bound (show |(m : ℝ) * x| ≤ 1 by rw [abs_of_nonneg ht_nn]; exact hmx)
      (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one,
      abs_of_nonneg ht_nn] at hb
    have h2 : ((m : ℝ) * x) ^ 2 ≤ (m : ℝ) * x := by nlinarith
    have h3 : ((m : ℝ) * x) ^ 3 ≤ (m : ℝ) * x := by nlinarith
    have habs := (abs_le.mp hb).2
    norm_num at habs
    linarith
  linarith

private lemma sum_dvd_moebius_prod_eq_coprime {k : ℕ} {R : ℝ} {W : ℕ}
    {d₁ d₂ : Fin k → ℕ} (hd₁ : d₁ ∈ maynardSupportFinset k R W)
    (hd₂ : d₂ ∈ maynardSupportFinset k R W) :
    let P := offDiagPairs k
    let Aset := (Fintype.piFinset fun _ : P ↦ Finset.Icc 1 ⌊R⌋₊).filter fun a ↦
      Squarefree (∏ e : P, a e) ∧ (∏ e : P, a e).Coprime W
    (if (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then (1 : ℝ) else 0) =
      ∑ a ∈ Aset, if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) then
        ∏ e : P, (μ (a e) : ℝ) else 0 := by
  intro P Aset
  have hprod : (if (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then (1 : ℝ) else 0) =
      ∏ e : P, ∑ c ∈ (Nat.gcd (d₁ e.val.1) (d₂ e.val.2)).divisors, (μ c : ℝ) := by
    have hfac : ∀ e : P, ∑ c ∈ (Nat.gcd (d₁ e.val.1) (d₂ e.val.2)).divisors, (μ c : ℝ) =
        if (d₁ e.val.1).Coprime (d₂ e.val.2) then 1 else 0 := fun e ↦ by
      rw [mobius_indicator]
    simp_rw [hfac]
    by_cases h : ∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)
    · rw [ite_eq_left h]
      exact (Finset.prod_eq_one fun e _ ↦ ite_eq_left (h e.val.1 e.val.2 (Finset.mem_filter.mp (show e.1 ∈ offDiagPairs k from e.2)).2)).symm
    · rw [ite_eq_right h]
      push Not at h; rcases h with ⟨i, j, hij, hnc⟩
      have he : (i, j) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ ⟨(i, j), he⟩) (ite_eq_right hnc)).symm
  rw [hprod, Finset.prod_univ_sum]
  let box := Fintype.piFinset fun e : P ↦ (Nat.gcd (d₁ e.val.1) (d₂ e.val.2)).divisors
  have hbox_to_A : ∑ a ∈ box, ∏ e : P, (μ (a e) : ℝ) =
      ∑ a ∈ Aset, if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) then
        ∏ e : P, (μ (a e) : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun a _ ↦ a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ h)
      (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
    · have hdvd : ∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2 := fun e ↦ by
        have h := Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp ha e)
        exact ⟨h.trans (Nat.gcd_dvd_left _ _), h.trans (Nat.gcd_dvd_right _ _)⟩
      have ha1 : ∀ e : P, 1 ≤ a e := fun e ↦
        Nat.pos_of_dvd_of_pos (hdvd e).1 ((mem_maynardSupportFinset_iff.mp hd₁).1 e.val.1)
      have haR : ∀ e : P, a e ≤ ⌊R⌋₊ := fun e ↦ by
        have hd1p : 0 < ∏ i, d₁ i := Finset.prod_pos fun i _ ↦ (mem_maynardSupportFinset_iff.mp hd₁).1 i
        exact (Nat.le_of_dvd hd1p ((hdvd e).1.trans (Finset.dvd_prod_of_mem d₁ (Finset.mem_univ _)))).trans
          (mem_maynardSupportFinset_iff.mp hd₁).2.1
      have hcop_pairs : ∀ e₁ e₂ : P, e₁ ≠ e₂ → (a e₁).Coprime (a e₂) := fun e₁ e₂ hne ↦ by
        by_cases h1 : e₁.val.1 = e₂.val.1
        · have h2 : e₁.val.2 ≠ e₂.val.2 := fun h2 ↦ hne (Subtype.ext (Prod.ext h1 h2))
          exact (coprime_coords_of_mem_maynardSupport hd₂ h2).coprime_dvd_left (hdvd e₁).2
            |>.coprime_dvd_right (hdvd e₂).2
        · exact (coprime_coords_of_mem_maynardSupport hd₁ h1).coprime_dvd_left (hdvd e₁).1
            |>.coprime_dvd_right (hdvd e₂).1
      have hsq_prod : ∀ T : Finset P, Squarefree (∏ e ∈ T, a e) := fun T ↦ by
        induction T using Finset.induction_on with
        | empty => simp
        | @insert e T heT ih =>
          rw [Finset.prod_insert heT]
          exact Nat.squarefree_mul_iff.mpr
            ⟨Nat.coprime_prod_right_iff.mpr fun e' he' ↦ hcop_pairs e e' (fun h ↦ heT (h ▸ he')),
              (squarefree_coord_of_mem_maynardSupport hd₁ e.val.1).squarefree_of_dvd (hdvd e).1, ih⟩
      have hcopW : (∏ e : P, a e).Coprime W :=
        Nat.coprime_prod_left_iff.mpr fun e _ ↦
          (coprime_W_coord_of_mem_maynardSupport hd₁ e.val.1).coprime_dvd_left (hdvd e).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun e ↦ Finset.mem_Icc.mpr ⟨ha1 e, haR e⟩,
          hsq_prod Finset.univ, hcopW⟩, hdvd⟩
    · rcases Finset.mem_filter.mp ha with ⟨_, hdvd⟩
      refine ⟨a, Fintype.mem_piFinset.mpr fun e ↦ Nat.mem_divisors.mpr
        ⟨Nat.dvd_gcd (hdvd e).1 (hdvd e).2,
          Nat.gcd_pos_of_pos_left _ ((mem_maynardSupportFinset_iff.mp hd₁).1 e.val.1) |>.ne'⟩, rfl⟩
  exact hbox_to_A

private lemma inv_prod_lcm_eq_sum_totient {k : ℕ} {R : ℝ} {W : ℕ}
    {d₁ d₂ : Fin k → ℕ} (hd₁ : d₁ ∈ maynardSupportFinset k R W)
    (hd₂ : d₂ ∈ maynardSupportFinset k R W) :
    (∏ i : Fin k, (Nat.lcm (d₁ i) (d₂ i) : ℝ))⁻¹ =
      (∏ i : Fin k, (d₁ i : ℝ) * (d₂ i : ℝ))⁻¹ *
        ∑ u ∈ maynardSupportFinset k R W,
          if (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i) then
            ∏ i : Fin k, (Nat.totient (u i) : ℝ) else 0 := by
  have h1 : (∏ i : Fin k, (Nat.lcm (d₁ i) (d₂ i) : ℝ))⁻¹ =
      (∏ i : Fin k, (d₁ i : ℝ) * (d₂ i : ℝ))⁻¹ *
        ∏ i : Fin k, (Nat.gcd (d₁ i) (d₂ i) : ℝ) := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hmul : (Nat.gcd (d₁ i) (d₂ i) : ℝ) * (Nat.lcm (d₁ i) (d₂ i) : ℝ) =
        (d₁ i : ℝ) * (d₂ i : ℝ) := by exact_mod_cast Nat.gcd_mul_lcm (d₁ i) (d₂ i)
    have hl : (Nat.lcm (d₁ i) (d₂ i) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.lcm_ne_zero
        ((mem_maynardSupportFinset_iff.mp hd₁).1 i |> Nat.pos_iff_ne_zero.mp)
        ((mem_maynardSupportFinset_iff.mp hd₂).1 i |> Nat.pos_iff_ne_zero.mp)
    have hg : (Nat.gcd (d₁ i) (d₂ i) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_left _ ((mem_maynardSupportFinset_iff.mp hd₁).1 i)).ne'
    have hdd : (d₁ i : ℝ) * (d₂ i : ℝ) ≠ 0 := by
      rw [← hmul]; exact mul_ne_zero hg hl
    rw [← one_div, ← div_eq_inv_mul, div_eq_div_iff hl hdd, one_mul, hmul]
  rw [h1]; congr 1
  have htot : ∀ i : Fin k, (Nat.gcd (d₁ i) (d₂ i) : ℝ) =
      ∑ u ∈ (Nat.gcd (d₁ i) (d₂ i)).divisors, (Nat.totient u : ℝ) := fun i ↦ by
    exact_mod_cast (Nat.sum_totient (Nat.gcd (d₁ i) (d₂ i))).symm
  simp_rw [htot]
  rw [Finset.prod_univ_sum, ← Finset.sum_filter]
  refine Finset.sum_bij (fun u _ ↦ u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ h)
    (fun u hu ↦ ?_) (fun _ _ ↦ rfl)
  · have hdvd : ∀ i, u i ∣ d₁ i ∧ u i ∣ d₂ i := fun i ↦ by
      have h := Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp hu i)
      exact ⟨h.trans (Nat.gcd_dvd_left _ _), h.trans (Nat.gcd_dvd_right _ _)⟩
    have hu1 : ∀ i, 1 ≤ u i := fun i ↦
      Nat.pos_of_dvd_of_pos (hdvd i).1 ((mem_maynardSupportFinset_iff.mp hd₁).1 i)
    exact Finset.mem_filter.mpr ⟨dvd_mem_maynardSupport hd₁ hu1 (fun i ↦ (hdvd i).1),
      fun i ↦ (hdvd i).1, fun i ↦ (hdvd i).2⟩
  · rcases Finset.mem_filter.mp hu with ⟨_, h1, h2⟩
    refine ⟨u, Fintype.mem_piFinset.mpr fun i ↦ Nat.mem_divisors.mpr
      ⟨Nat.dvd_gcd (h1 i) (h2 i),
        (Nat.gcd_pos_of_pos_left _ ((mem_maynardSupportFinset_iff.mp hd₁).1 i)).ne'⟩, rfl⟩

/-- Explicit off-diagonal error bound for the diagonal approximation of `maynardS1Main` by
`maynardS1Diag` (cf. Maynard 2015, Lemma 5.1, which states the full asymptotic for `S₁`): the
cross-coordinate non-coprime terms are bounded explicitly at rate `O(k² / √D₀)`. -/
theorem abs_maynardS1Main_sub_diag_le {k D₀ : ℕ} {R : ℝ} (hD : 6 ≤ D₀)
    (y : (Fin k → ℕ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hy : ∀ r ∈ maynardSupportFinset k R (primorial D₀), |y r| ≤ M)
    (hsmall : (k * k : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) ≤ 1) (N : ℕ) :
    let W := primorial D₀
    let Sφ := ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r ↦ Squarefree r ∧ r.Coprime W),
      (Nat.totient r : ℝ)⁻¹
    |maynardS1Main k R W N (maynardLambda k R W y) - maynardS1Diag k R W N y| ≤
      (N : ℝ) / (W : ℝ) * M ^ 2 * Sφ ^ k * (2 * ((k * k : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ))) := by
  intro W Sφ
  let S := maynardSupportFinset k R W
  let P := offDiagPairs k
  let Aset := (Fintype.piFinset fun _ : P ↦ Finset.Icc 1 ⌊R⌋₊).filter fun a ↦
    Squarefree (∏ e : P, a e) ∧ (∏ e : P, a e).Coprime W
  let A1 : (P → ℕ) → Fin k → ℕ := fun a l ↦ ∏ e ∈ Finset.univ.filter (fun e : P ↦ e.val.1 = l), a e
  let A2 : (P → ℕ) → Fin k → ℕ := fun a l ↦ ∏ e ∈ Finset.univ.filter (fun e : P ↦ e.val.2 = l), a e
  let lam := maynardLambda k R W y
  have hinner : ∀ (a : P → ℕ) (u : Fin k → ℕ), a ∈ Aset → u ∈ S →
      (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
           (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i) then
          lam d₁ * lam d₂ / ∏ i : Fin k, (d₁ i : ℝ) * (d₂ i : ℝ) else 0) =
      (∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A1 a i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0) *
      (∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A2 a i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0) :=
    fun a u ha _ ↦ by
      have hsq_a := (Finset.mem_filter.mp ha).2.1
      have hcop_a : ∀ e₁ e₂ : P, e₁ ≠ e₂ → (a e₁).Coprime (a e₂) := fun e₁ e₂ hne ↦ by
        have hmul : a e₁ * a e₂ ∣ ∏ e : P, a e := by
          rw [← Finset.prod_erase_mul Finset.univ a (Finset.mem_univ e₁),
            ← Finset.prod_erase_mul (Finset.univ.erase e₁) a (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e₂⟩)]
          exact ⟨∏ e ∈ (Finset.univ.erase e₁).erase e₂, a e, by ring⟩
        have hsq12 := hsq_a.squarefree_of_dvd hmul
        exact (Nat.squarefree_mul_iff.mp hsq12).1
      have hdvd_A1 : ∀ d : Fin k → ℕ, (∀ e : P, a e ∣ d e.val.1) ↔ (∀ l, A1 a l ∣ d l) := fun d ↦ by
        constructor
        · intro h l
          have hsub : ∀ T : Finset P, (∀ e ∈ T, a e ∣ d l) → (∏ e ∈ T, a e) ∣ d l := fun T ↦ by
            induction T using Finset.induction_on with
            | empty => intro _; simp
            | @insert e T heT ih =>
              intro hT; rw [Finset.prod_insert heT]
              exact (Nat.coprime_prod_right_iff.mpr fun e' he' ↦ hcop_a e e' (fun hh ↦ heT (hh ▸ he')))
                |>.mul_dvd_of_dvd_of_dvd (hT e (Finset.mem_insert_self e T))
                (ih fun e' he' ↦ hT e' (Finset.mem_insert_of_mem he'))
          exact hsub _ fun e he ↦ by rw [← (Finset.mem_filter.mp he).2]; exact h e
        · intro h e
          exact (Finset.dvd_prod_of_mem (s := Finset.univ.filter fun e' : P ↦ e'.1.1 = e.1.1) a (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)).trans (h e.1.1)
      have hdvd_A2 : ∀ d : Fin k → ℕ, (∀ e : P, a e ∣ d e.val.2) ↔ (∀ l, A2 a l ∣ d l) := fun d ↦ by
        constructor
        · intro h l
          have hsub : ∀ T : Finset P, (∀ e ∈ T, a e ∣ d l) → (∏ e ∈ T, a e) ∣ d l := fun T ↦ by
            induction T using Finset.induction_on with
            | empty => intro _; simp
            | @insert e T heT ih =>
              intro hT; rw [Finset.prod_insert heT]
              exact (Nat.coprime_prod_right_iff.mpr fun e' he' ↦ hcop_a e e' (fun hh ↦ heT (hh ▸ he')))
                |>.mul_dvd_of_dvd_of_dvd (hT e (Finset.mem_insert_self e T))
                (ih fun e' he' ↦ hT e' (Finset.mem_insert_of_mem he'))
          exact hsub _ fun e he ↦ by rw [← (Finset.mem_filter.mp he).2]; exact h e
        · intro h e
          exact (Finset.dvd_prod_of_mem (s := Finset.univ.filter fun e' : P ↦ e'.1.2 = e.1.2) a (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)).trans (h e.1.2)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
      have hiff : ((∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
          (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i)) ↔
          ((∀ i, Nat.lcm (u i) (A1 a i) ∣ d₁ i) ∧ (∀ i, Nat.lcm (u i) (A2 a i) ∣ d₂ i)) := by
        constructor
        · rintro ⟨ha12, hu1, hu2⟩
          exact ⟨fun i ↦ Nat.lcm_dvd (hu1 i) ((hdvd_A1 d₁).mp (fun e ↦ (ha12 e).1) i),
                 fun i ↦ Nat.lcm_dvd (hu2 i) ((hdvd_A2 d₂).mp (fun e ↦ (ha12 e).2) i)⟩
        · rintro ⟨hl1, hl2⟩
          exact ⟨fun e ↦ ⟨(hdvd_A1 d₁).mpr (fun i ↦ (Nat.dvd_lcm_right _ _).trans (hl1 i)) e,
                          (hdvd_A2 d₂).mpr (fun i ↦ (Nat.dvd_lcm_right _ _).trans (hl2 i)) e⟩,
                 fun i ↦ (Nat.dvd_lcm_left _ _).trans (hl1 i),
                 fun i ↦ (Nat.dvd_lcm_left _ _).trans (hl2 i)⟩
      by_cases h1 : ∀ i, Nat.lcm (u i) (A1 a i) ∣ d₁ i <;>
        by_cases h2 : ∀ i, Nat.lcm (u i) (A2 a i) ∣ d₂ i
      · rw [ite_eq_left (hiff.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2, Finset.prod_mul_distrib]; ring
      · rw [ite_eq_right (fun hh ↦ h2 (hiff.mp hh).2), ite_eq_left h1, ite_eq_right h2, mul_zero]
      · rw [ite_eq_right (fun hh ↦ h1 (hiff.mp hh).1), ite_eq_right h1, zero_mul]
      · rw [ite_eq_right (fun hh ↦ h1 (hiff.mp hh).1), ite_eq_right h1, zero_mul]
  have hmain_eq : maynardS1Main k R W N lam =
      (N : ℝ) / (W : ℝ) * ∑ a ∈ Aset, (∏ e : P, (μ (a e) : ℝ)) *
        ∑ u ∈ S, (∏ i : Fin k, (Nat.totient (u i) : ℝ)) *
          ((∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A1 a i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0) *
           (∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A2 a i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0)) := by
    rw [maynardS1Main]; congr 1
    calc (∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
              lam d₁ * lam d₂ / ∏ i, (Nat.lcm (d₁ i) (d₂ i) : ℝ) else 0)
        = (∑ d₁ ∈ S, ∑ d₂ ∈ S,
            (∑ a ∈ Aset, if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) then
              ∏ e : P, (μ (a e) : ℝ) else 0) *
            (lam d₁ * lam d₂ * ((∏ i, (d₁ i : ℝ) * (d₂ i : ℝ))⁻¹ *
              ∑ u ∈ S, if (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i) then
                ∏ i, (Nat.totient (u i) : ℝ) else 0))) := by
          refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
          rw [← sum_dvd_moebius_prod_eq_coprime hd₁ hd₂, ← inv_prod_lcm_eq_sum_totient hd₁ hd₂]
          split_ifs <;> simp [div_eq_mul_inv]
      _ = (∑ a ∈ Aset, (∏ e : P, (μ (a e) : ℝ)) *
            ∑ u ∈ S, (∏ i : Fin k, (Nat.totient (u i) : ℝ)) *
              ∑ d₁ ∈ S, ∑ d₂ ∈ S,
                if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
                   (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i) then
                  lam d₁ * lam d₂ / ∏ i, (d₁ i : ℝ) * (d₂ i : ℝ) else 0) := by
          have hexp : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
              (∑ a ∈ Aset, if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) then
                ∏ e : P, (μ (a e) : ℝ) else 0) *
              (lam d₁ * lam d₂ * ((∏ i, (d₁ i : ℝ) * (d₂ i : ℝ))⁻¹ *
                ∑ u ∈ S, if (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i) then
                  ∏ i, (Nat.totient (u i) : ℝ) else 0)) =
              ∑ a ∈ Aset, ∑ u ∈ S, (∏ e : P, (μ (a e) : ℝ)) * (∏ i, (Nat.totient (u i) : ℝ)) *
                (if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
                    (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i) then
                  lam d₁ * lam d₂ / ∏ i, (d₁ i : ℝ) * (d₂ i : ℝ) else 0) :=
            fun d₁ _ d₂ _ ↦ by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              by_cases h1 : ∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2 <;>
                by_cases h2 : (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i) <;>
                (simp [h1, h2, div_eq_mul_inv]; try ring)
          calc _ = ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ a ∈ Aset, ∑ u ∈ S,
                    (∏ e : P, (μ (a e) : ℝ)) * (∏ i, (Nat.totient (u i) : ℝ)) *
                      (if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
                          (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i) then
                        lam d₁ * lam d₂ / ∏ i, (d₁ i : ℝ) * (d₂ i : ℝ) else 0) :=
                Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ hexp d₁ hd₁ d₂ hd₂
            _ = ∑ a ∈ Aset, ∑ u ∈ S, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
                    (∏ e : P, (μ (a e) : ℝ)) * (∏ i, (Nat.totient (u i) : ℝ)) *
                      (if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
                          (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i) then
                        lam d₁ * lam d₂ / ∏ i, (d₁ i : ℝ) * (d₂ i : ℝ) else 0) := by
                calc (∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ a ∈ Aset, ∑ u ∈ S,
                        (∏ e : P, (μ (a e) : ℝ)) * (∏ i, (Nat.totient (u i) : ℝ)) *
                          (if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
                              (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i) then
                            lam d₁ * lam d₂ / ∏ i, (d₁ i : ℝ) * (d₂ i : ℝ) else 0))
                    = ∑ d₁ ∈ S, ∑ a ∈ Aset, ∑ d₂ ∈ S, ∑ u ∈ S,
                        (∏ e : P, (μ (a e) : ℝ)) * (∏ i, (Nat.totient (u i) : ℝ)) *
                          (if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
                              (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i) then
                            lam d₁ * lam d₂ / ∏ i, (d₁ i : ℝ) * (d₂ i : ℝ) else 0) :=
                      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                  _ = ∑ a ∈ Aset, ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ u ∈ S,
                        (∏ e : P, (μ (a e) : ℝ)) * (∏ i, (Nat.totient (u i) : ℝ)) *
                          (if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
                              (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i) then
                            lam d₁ * lam d₂ / ∏ i, (d₁ i : ℝ) * (d₂ i : ℝ) else 0) :=
                      Finset.sum_comm
                  _ = ∑ a ∈ Aset, ∑ d₁ ∈ S, ∑ u ∈ S, ∑ d₂ ∈ S,
                        (∏ e : P, (μ (a e) : ℝ)) * (∏ i, (Nat.totient (u i) : ℝ)) *
                          (if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
                              (∀ i, u i ∣ d₁ i) ∧ (∀ i, u i ∣ d₂ i) then
                            lam d₁ * lam d₂ / ∏ i, (d₁ i : ℝ) * (d₂ i : ℝ) else 0) :=
                      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                  _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                rw [← mul_assoc, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = _ := Finset.sum_congr rfl fun a ha ↦ by
            congr 1; exact Finset.sum_congr rfl fun u hu ↦ by rw [hinner a u ha hu]
  let a1 : P → ℕ := fun _ ↦ 1
  have hterm_a1 :
      ∑ u ∈ S, (∏ i : Fin k, (Nat.totient (u i) : ℝ)) *
        ((∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A1 a1 i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0) *
         (∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A2 a1 i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0)) =
      ∑ u ∈ S, (y u) ^ 2 / ∏ i : Fin k, (Nat.totient (u i) : ℝ) := by
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hA1 : ∀ i, Nat.lcm (u i) (A1 a1 i) = u i := fun i ↦ by simp [A1, a1]
    have hA2 : ∀ i, Nat.lcm (u i) (A2 a1 i) = u i := fun i ↦ by simp [A2, a1]
    simp_rw [hA1, hA2]
    have hinv := maynardY_eq_sum_maynardLambda y hu
    have hmu_sq : (∏ i : Fin k, (μ (u i) : ℝ)) ^ 2 = 1 := by
      rw [sq, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun i _ ↦
        moebius_sq_of_squarefree (squarefree_coord_of_mem_maynardSupport hu i)
    have hphi_ne : (∏ i : Fin k, (Nat.totient (u i) : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
        exact_mod_cast (Nat.totient_pos.mpr ((mem_maynardSupportFinset_iff.mp hu).1 i)).ne'
    have hSval : ∑ d ∈ S, (if (∀ i, u i ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0) =
        y u / ((∏ i, (μ (u i) : ℝ)) * (∏ i, (Nat.totient (u i) : ℝ))) := by
      rw [Finset.prod_mul_distrib] at hinv
      have hmu_ne : (∏ i : Fin k, (μ (u i) : ℝ)) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by norm_num)] at hmu_sq; norm_num at hmu_sq
      exact eq_div_of_mul_eq (mul_ne_zero hmu_ne hphi_ne) (by linarith)
    rw [hSval, ← sq, div_pow, mul_pow, hmu_sq, one_mul]
    field_simp [hphi_ne]
  have hterm_bound : ∀ a ∈ Aset,
      |(∏ e : P, (μ (a e) : ℝ)) *
        ∑ u ∈ S, (∏ i : Fin k, (Nat.totient (u i) : ℝ)) *
          ((∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A1 a i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0) *
           (∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A2 a i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0))| ≤
      M ^ 2 * Sφ ^ k * (∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2) := fun a ha ↦ by
    have hsq_a := (Finset.mem_filter.mp ha).2.1
    have hmu_le : |∏ e : P, (μ (a e) : ℝ)| ≤ 1 := by
      rw [Finset.abs_prod]
      have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun e : P ↦ |(μ (a e) : ℝ)|)
        (g := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ abs_nonneg _) fun e _ ↦ by
        have hm := ArithmeticFunction.abs_moebius_le_one (n := a e)
        exact_mod_cast hm
      rwa [Finset.prod_const_one] at h
    have hsum_eval : ∀ (u' : Fin k → ℕ),
        |∑ d ∈ S, if (∀ i, u' i ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0| ≤
        if u' ∈ S then M / ∏ i, (Nat.totient (u' i) : ℝ) else 0 := fun u' ↦ by
      by_cases hu' : u' ∈ S
      · rw [ite_eq_left hu']
        have hinv := maynardY_eq_sum_maynardLambda y hu'
        have hmu_abs : |∏ i : Fin k, (μ (u' i) : ℝ)| = 1 := by
          have hsq1 : (∏ i : Fin k, (μ (u' i) : ℝ)) * (∏ i : Fin k, (μ (u' i) : ℝ)) = 1 := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_eq_one fun i _ ↦
              moebius_sq_of_squarefree (squarefree_coord_of_mem_maynardSupport hu' i)
          nlinarith [sq_abs (∏ i : Fin k, (μ (u' i) : ℝ)), abs_nonneg (∏ i : Fin k, (μ (u' i) : ℝ))]
        have hphi_pos : 0 < ∏ i : Fin k, (Nat.totient (u' i) : ℝ) :=
          Finset.prod_pos fun i _ ↦ by
            exact_mod_cast Nat.totient_pos.mpr ((mem_maynardSupportFinset_iff.mp hu').1 i)
        have hmul_abs : (∏ i : Fin k, (Nat.totient (u' i) : ℝ)) *
            |∑ d ∈ S, if (∀ i, u' i ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0| = |y u'| := by
          have := congrArg abs hinv
          rw [Finset.prod_mul_distrib, abs_mul, abs_mul, hmu_abs, one_mul,
            abs_of_pos hphi_pos] at this
          exact this
        exact (le_div_iff₀' hphi_pos).mpr (hmul_abs ▸ hy u' hu')
      · rw [ite_eq_right hu']
        have h0 : ∑ d ∈ S, (if (∀ i, u' i ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun d hd ↦ by
            rw [ite_eq_right]; intro hdvd
            apply hu'
            have hu'1 : ∀ i, 1 ≤ u' i := fun i ↦
              Nat.pos_of_dvd_of_pos (hdvd i) ((mem_maynardSupportFinset_iff.mp hd).1 i)
            exact dvd_mem_maynardSupport hd hu'1 hdvd
        simp [h0]
    have hphi_A1 : ∏ i : Fin k, (Nat.totient (A1 a i) : ℝ) = ∏ e : P, (Nat.totient (a e) : ℝ) := by
      have hcop_a : ∀ e₁ e₂ : P, e₁ ≠ e₂ → (a e₁).Coprime (a e₂) := fun e₁ e₂ hne ↦ by
        have hmul : a e₁ * a e₂ ∣ ∏ e : P, a e := by
          rw [← Finset.prod_erase_mul Finset.univ a (Finset.mem_univ e₁),
            ← Finset.prod_erase_mul (Finset.univ.erase e₁) a (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e₂⟩)]
          exact ⟨∏ e ∈ (Finset.univ.erase e₁).erase e₂, a e, by ring⟩
        exact (Nat.squarefree_mul_iff.mp (hsq_a.squarefree_of_dvd hmul)).1
      have hfac : ∀ i : Fin k, (Nat.totient (A1 a i) : ℝ) =
          ∏ e ∈ Finset.univ.filter (fun e : P ↦ e.val.1 = i), (Nat.totient (a e) : ℝ) := fun i ↦ by
        have hmul : ∀ T : Finset P,
            Nat.totient (∏ e ∈ T, a e) = ∏ e ∈ T, Nat.totient (a e) := fun T ↦ by
          induction T using Finset.induction_on with
          | empty => simp
          | @insert e T heT ih =>
            rw [Finset.prod_insert heT, Finset.prod_insert heT,
              Nat.totient_mul (Nat.coprime_prod_right_iff.mpr fun e' he' ↦
                hcop_a e e' fun h ↦ heT (h ▸ he')), ih]
        exact_mod_cast hmul _
      simp_rw [hfac]
      exact Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    have hphi_A2 : ∏ i : Fin k, (Nat.totient (A2 a i) : ℝ) = ∏ e : P, (Nat.totient (a e) : ℝ) := by
      have hcop_a : ∀ e₁ e₂ : P, e₁ ≠ e₂ → (a e₁).Coprime (a e₂) := fun e₁ e₂ hne ↦ by
        have hmul : a e₁ * a e₂ ∣ ∏ e : P, a e := by
          rw [← Finset.prod_erase_mul Finset.univ a (Finset.mem_univ e₁),
            ← Finset.prod_erase_mul (Finset.univ.erase e₁) a (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e₂⟩)]
          exact ⟨∏ e ∈ (Finset.univ.erase e₁).erase e₂, a e, by ring⟩
        exact (Nat.squarefree_mul_iff.mp (hsq_a.squarefree_of_dvd hmul)).1
      have hfac : ∀ i : Fin k, (Nat.totient (A2 a i) : ℝ) =
          ∏ e ∈ Finset.univ.filter (fun e : P ↦ e.val.2 = i), (Nat.totient (a e) : ℝ) := fun i ↦ by
        have hmul : ∀ T : Finset P,
            Nat.totient (∏ e ∈ T, a e) = ∏ e ∈ T, Nat.totient (a e) := fun T ↦ by
          induction T using Finset.induction_on with
          | empty => simp
          | @insert e T heT ih =>
            rw [Finset.prod_insert heT, Finset.prod_insert heT,
              Nat.totient_mul (Nat.coprime_prod_right_iff.mpr fun e' he' ↦
                hcop_a e e' fun h ↦ heT (h ▸ he')), ih]
        exact_mod_cast hmul _
      simp_rw [hfac]
      exact Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    have hcop_uA : ∀ u ∈ S,
        (fun i ↦ Nat.lcm (u i) (A1 a i)) ∈ S →
        (fun i ↦ Nat.lcm (u i) (A2 a i)) ∈ S →
        (∀ i, (u i).Coprime (A1 a i)) ∧ (∀ i, (u i).Coprime (A2 a i)) := fun u _ hu1 hu2 ↦ by
      refine ⟨fun i ↦ Nat.coprime_prod_right_iff.mpr fun e he ↦ ?_,
              fun i ↦ Nat.coprime_prod_right_iff.mpr fun e he ↦ ?_⟩
      · have h1 : e.val.1 = i := (Finset.mem_filter.mp he).2
        have hne : i ≠ e.val.2 := h1 ▸ (Finset.mem_filter.mp e.property).2
        have hc : (Nat.lcm (u i) (A2 a i)).Coprime (Nat.lcm (u e.val.2) (A2 a e.val.2)) :=
          coprime_coords_of_mem_maynardSupport hu2 hne
        have hdvd : a e ∣ A2 a e.val.2 :=
          Finset.dvd_prod_of_mem (s := Finset.univ.filter fun e' : P ↦ e'.val.2 = e.val.2) a
            (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
        exact hc.coprime_dvd_left (Nat.dvd_lcm_left _ _)
          |>.coprime_dvd_right (hdvd.trans (Nat.dvd_lcm_right _ _))
      · have h2 : e.val.2 = i := (Finset.mem_filter.mp he).2
        have hne : i ≠ e.val.1 := h2 ▸ (Finset.mem_filter.mp e.property).2.symm
        have hc : (Nat.lcm (u i) (A1 a i)).Coprime (Nat.lcm (u e.val.1) (A1 a e.val.1)) :=
          coprime_coords_of_mem_maynardSupport hu1 hne
        have hdvd : a e ∣ A1 a e.val.1 :=
          Finset.dvd_prod_of_mem (s := Finset.univ.filter fun e' : P ↦ e'.val.1 = e.val.1) a
            (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
        exact hc.coprime_dvd_left (Nat.dvd_lcm_left _ _)
          |>.coprime_dvd_right (hdvd.trans (Nat.dvd_lcm_right _ _))
    have hSφ_sum : ∑ u ∈ S, (∏ i : Fin k, (Nat.totient (u i) : ℝ))⁻¹ ≤ Sφ ^ k := by
      let T := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W
      have hsub : S ⊆ Fintype.piFinset fun _ : Fin k ↦ T := fun u hu ↦
        Fintype.mem_piFinset.mpr fun i ↦ by
          rcases mem_maynardSupportFinset_iff.mp hu with ⟨h1, hR, _, _⟩
          have hpos : 0 < ∏ j, u j := Finset.prod_pos fun j _ ↦ h1 j
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1 i,
            (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem u (Finset.mem_univ i))).trans hR⟩,
            squarefree_coord_of_mem_maynardSupport hu i, coprime_W_coord_of_mem_maynardSupport hu i⟩
      calc ∑ u ∈ S, (∏ i : Fin k, (Nat.totient (u i) : ℝ))⁻¹
          ≤ ∑ u ∈ Fintype.piFinset (fun _ : Fin k ↦ T), ∏ i : Fin k, (Nat.totient (u i) : ℝ)⁻¹ := by
            simp_rw [← Finset.prod_inv_distrib]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = ∏ _i : Fin k, ∑ r ∈ T, (Nat.totient r : ℝ)⁻¹ := (Finset.prod_univ_sum (t := fun _ : Fin k ↦ T) (f := fun _ r ↦ (Nat.totient r : ℝ)⁻¹)).symm
        _ = Sφ ^ k := by simp [Sφ, T]
    rw [abs_mul]
    calc |∏ e : P, (μ (a e) : ℝ)| * |∑ u ∈ S, _|
        ≤ 1 * ∑ u ∈ S, (∏ i : Fin k, (Nat.totient (u i) : ℝ)) *
            (|∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A1 a i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0| *
             |∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A2 a i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0|) := by
          refine mul_le_mul hmu_le ?_ (abs_nonneg _) zero_le_one
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)]
      _ ≤ ∑ u ∈ S, (M ^ 2 * ∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2) *
            (∏ i : Fin k, (Nat.totient (u i) : ℝ))⁻¹ := by
          rw [one_mul]
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hb1 := hsum_eval (fun i ↦ Nat.lcm (u i) (A1 a i))
          have hb2 := hsum_eval (fun i ↦ Nat.lcm (u i) (A2 a i))
          by_cases hu1 : (fun i ↦ Nat.lcm (u i) (A1 a i)) ∈ S <;>
            by_cases hu2 : (fun i ↦ Nat.lcm (u i) (A2 a i)) ∈ S
          · rw [ite_eq_left hu1] at hb1; rw [ite_eq_left hu2] at hb2
            obtain ⟨hc1, hc2⟩ := hcop_uA u hu hu1 hu2
            have hp1 : ∏ i, (Nat.totient (Nat.lcm (u i) (A1 a i)) : ℝ) =
                (∏ i, (Nat.totient (u i) : ℝ)) * ∏ e : P, (Nat.totient (a e) : ℝ) := by
              rw [← hphi_A1, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [(hc1 i).lcm_eq_mul]; exact_mod_cast Nat.totient_mul (hc1 i)
            have hp2 : ∏ i, (Nat.totient (Nat.lcm (u i) (A2 a i)) : ℝ) =
                (∏ i, (Nat.totient (u i) : ℝ)) * ∏ e : P, (Nat.totient (a e) : ℝ) := by
              rw [← hphi_A2, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [(hc2 i).lcm_eq_mul]; exact_mod_cast Nat.totient_mul (hc2 i)
            have hpu_pos : 0 < ∏ i, (Nat.totient (u i) : ℝ) :=
              Finset.prod_pos fun i _ ↦ by
                exact_mod_cast Nat.totient_pos.mpr ((mem_maynardSupportFinset_iff.mp hu).1 i)
            have hpa_pos : 0 < ∏ e : P, (Nat.totient (a e) : ℝ) :=
              Finset.prod_pos fun e _ ↦ by
                exact_mod_cast Nat.totient_pos.mpr
                  (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 e)).1
            calc (∏ i, (Nat.totient (u i) : ℝ)) * (_ * _)
                ≤ (∏ i, (Nat.totient (u i) : ℝ)) *
                    ((M / ∏ i, (Nat.totient (Nat.lcm (u i) (A1 a i)) : ℝ)) *
                     (M / ∏ i, (Nat.totient (Nat.lcm (u i) (A2 a i)) : ℝ))) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)) hpu_pos.le
              _ = (M ^ 2 * ∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2) *
                    (∏ i, (Nat.totient (u i) : ℝ))⁻¹ := by
                  rw [hp1, hp2, Finset.prod_pow, Finset.prod_inv_distrib]
                  field_simp [hpu_pos.ne', hpa_pos.ne']
          · rw [ite_eq_right hu2] at hb2
            have : |∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A2 a i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0| = 0 :=
              le_antisymm hb2 (abs_nonneg _)
            rw [this, mul_zero, mul_zero]; positivity
          · rw [ite_eq_right hu1] at hb1
            have : |∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A1 a i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0| = 0 :=
              le_antisymm hb1 (abs_nonneg _)
            rw [this, zero_mul, mul_zero]; positivity
          · rw [ite_eq_right hu1] at hb1
            have : |∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A1 a i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0| = 0 :=
              le_antisymm hb1 (abs_nonneg _)
            rw [this, zero_mul, mul_zero]; positivity
      _ = M ^ 2 * (∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2) *
            ∑ u ∈ S, (∏ i, (Nat.totient (u i) : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ M ^ 2 * Sφ ^ k * (∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hSφ_sum (show 0 ≤ M ^ 2 * ∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2 by positivity)
          linarith
  by_cases hR1 : 1 ≤ ⌊R⌋₊
  · have hsum_diff :
        maynardS1Main k R W N lam - maynardS1Diag k R W N y =
        (N : ℝ) / (W : ℝ) * ∑ a ∈ Aset.erase a1, (∏ e : P, (μ (a e) : ℝ)) *
          ∑ u ∈ S, (∏ i : Fin k, (Nat.totient (u i) : ℝ)) *
            ((∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A1 a i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0) *
             (∑ d ∈ S, if (∀ i, Nat.lcm (u i) (A2 a i) ∣ d i) then lam d / ∏ i, (d i : ℝ) else 0)) := by
      have ha1_m : a1 ∈ Aset := Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩, by simp [a1], by simp [a1]⟩
      rw [hmain_eq, maynardS1Diag, ← mul_sub, ← Finset.add_sum_erase Aset _ ha1_m]
      have h1 : (∏ e : P, (μ (a1 e) : ℝ)) = 1 := by simp [a1]
      rw [h1, one_mul, hterm_a1, add_sub_cancel_left]
    rw [hsum_diff, abs_mul, abs_of_nonneg (by positivity)]
    have htail_a : ∑ a ∈ Aset.erase a1, ∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2 ≤
        2 * ((k * k : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) := by
      let T := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W
      let T1 := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ 1 < r ∧ Squarefree r ∧ r.Coprime W
      have hsub_A : Aset ⊆ Fintype.piFinset fun _ : P ↦ T := fun a ha ↦
        Fintype.mem_piFinset.mpr fun e ↦ by
          rcases Finset.mem_filter.mp ha with ⟨hmem, hsq, hcop⟩
          exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hmem e,
            hsq.squarefree_of_dvd (Finset.dvd_prod_of_mem a (Finset.mem_univ e)),
            hcop.coprime_dvd_left (Finset.dvd_prod_of_mem a (Finset.mem_univ e))⟩
      have ha1_box : a1 ∈ Fintype.piFinset fun _ : P ↦ T :=
        Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩, squarefree_one, Nat.coprime_one_left W⟩
      have hsumT : ∑ r ∈ T, (Nat.totient r : ℝ)⁻¹ ^ 2 ≤ 1 + 2 / Real.sqrt (D₀ : ℝ) := by
        have hsubT : T ⊆ insert 1 T1 := fun r hr ↦ by
          rcases Finset.mem_filter.mp hr with ⟨hI, hsq, hcop⟩
          by_cases h1 : r = 1
          · subst h1; exact Finset.mem_insert_self 1 T1
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨hI, by have := (Finset.mem_Icc.mp hI).1; omega, hsq, hcop⟩)
        calc ∑ r ∈ T, (Nat.totient r : ℝ)⁻¹ ^ 2
            ≤ ∑ r ∈ insert 1 T1, (Nat.totient r : ℝ)⁻¹ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubT fun _ _ _ ↦ by positivity
          _ = 1 + ∑ r ∈ T1, (Nat.totient r : ℝ)⁻¹ ^ 2 := by
              rw [Finset.sum_insert (by simp [T1])]; norm_num
          _ ≤ 1 + 2 / Real.sqrt (D₀ : ℝ) := by
              linarith [sum_sqfree_gt_one_inv_totient_sq_le (M := ⌊R⌋₊) hD]
      have hcardP : Fintype.card P ≤ k * k := by
        rw [Fintype.card_coe]
        change (offDiagPairs k).card ≤ k * k
        unfold offDiagPairs
        calc (Finset.univ.filter fun e : Fin k × Fin k ↦ e.1 ≠ e.2).card
            ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_filter_le _ _
          _ = k * k := by simp [Fintype.card_prod]
      have hsqrt_nn : (0 : ℝ) ≤ 2 / Real.sqrt (D₀ : ℝ) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
      have hprod_nn : ∀ a : P → ℕ, 0 ≤ ∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2 :=
        fun a ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
      have hsumT_nn : 0 ≤ ∑ r ∈ T, (Nat.totient r : ℝ)⁻¹ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc ∑ a ∈ Aset.erase a1, ∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2
          ≤ ∑ a ∈ (Fintype.piFinset fun _ : P ↦ T).erase a1, ∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase a1 hsub_A)
              fun a _ _ ↦ hprod_nn a
        _ = (∑ a ∈ Fintype.piFinset fun _ : P ↦ T, ∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2) - 1 := by
            have := Finset.add_sum_erase (Fintype.piFinset fun _ : P ↦ T)
              (fun a ↦ ∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2) ha1_box
            have ha1v : (∏ e : P, (Nat.totient (a1 e) : ℝ)⁻¹ ^ 2) = 1 := by simp [a1]
            linarith
        _ = (∑ r ∈ T, (Nat.totient r : ℝ)⁻¹ ^ 2) ^ Fintype.card P - 1 := by
            rw [← Finset.prod_univ_sum (t := fun _ : P ↦ T) (f := fun _ r ↦ (Nat.totient r : ℝ)⁻¹ ^ 2)]; simp
        _ ≤ (1 + 2 / Real.sqrt (D₀ : ℝ)) ^ Fintype.card P - 1 := by
            linarith [pow_le_pow_left₀ hsumT_nn hsumT (Fintype.card P)]
        _ ≤ 2 * (Fintype.card P : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) :=
            add_one_pow_sub_one_le hsqrt_nn
              ((mul_le_mul_of_nonneg_right (by exact_mod_cast hcardP : (Fintype.card P : ℝ) ≤ ((k * k : ℕ) : ℝ)) hsqrt_nn).trans
                (by simpa using hsmall))
        _ ≤ 2 * ((k * k : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hcardP) (by norm_num)) hsqrt_nn
    calc (N : ℝ) / (W : ℝ) * |∑ a ∈ Aset.erase a1, _|
        ≤ (N : ℝ) / (W : ℝ) * ∑ a ∈ Aset.erase a1,
            M ^ 2 * Sφ ^ k * ∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a ha ↦ hterm_bound a (Finset.mem_of_mem_erase ha)))
            (by positivity)
      _ = (N : ℝ) / (W : ℝ) * M ^ 2 * Sφ ^ k *
            ∑ a ∈ Aset.erase a1, ∏ e : P, (Nat.totient (a e) : ℝ)⁻¹ ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htail_a (by positivity)
  · have hS_empty : S = ∅ := by
      ext d; simp only [Finset.notMem_empty, iff_false]
      intro hd
      rcases mem_maynardSupportFinset_iff.mp hd with ⟨h1, hR, _, _⟩
      have hpos : 1 ≤ ∏ i : Fin k, d i := Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ h1 i)
      omega
    have h0 : maynardS1Main k R W N lam = 0 := by simp [maynardS1Main, S] at *; simp [hS_empty]
    have h0' : maynardS1Diag k R W N y = 0 := by unfold maynardS1Diag; simp [show maynardSupportFinset k R W = ∅ from hS_empty]
    rw [h0, h0', sub_self, abs_zero]; positivity

/-- The transformed dual variable `y_r^{(m)}` appearing in the prime-weighted diagonal
approximation (cf. Maynard 2015, Eq. (5.23), using `g₂(r) = ∏_{p ∣ r} (p - 2)` and the explicit
finite support adopted here). -/
@[expose] def maynardYm (k : ℕ) (R : ℝ) (W : ℕ) (y : (Fin k → ℕ) → ℝ) (m : Fin k)
    (r : Fin k → ℕ) : ℝ :=
  if r ∈ maynardSupportFinset k R W ∧ r m = 1 then
    (∏ i ∈ Finset.univ.erase m, (μ (r i) : ℝ) * g2 (r i)) *
      ∑ d ∈ maynardSupportFinset k R W,
        if d m = 1 ∧ (∀ i ∈ Finset.univ.erase m, r i ∣ d i) then
          maynardLambda k R W y d / ∏ i ∈ Finset.univ.erase m, (Nat.totient (d i) : ℝ)
        else 0
  else 0

private lemma sum_divisors_moebius_mul_self_div_totient {r t : ℕ} (ht : Squarefree t)
    (hrt : r ∣ t) :
    ∑ d ∈ t.divisors, (if r ∣ d then (μ d : ℝ) * (d : ℝ) / (Nat.totient d : ℝ) else 0) =
      (μ r : ℝ) * (r : ℝ) / (Nat.totient r : ℝ) *
        ((μ (t / r) : ℝ) / (Nat.totient (t / r) : ℝ)) := by
  have ht0 : t ≠ 0 := ht.ne_zero
  have hr0 : r ≠ 0 := ne_zero_of_dvd_ne_zero ht0 hrt
  obtain ⟨q, rfl⟩ := hrt
  have hq0 : q ≠ 0 := right_ne_zero_of_mul ht0
  have hcop : r.Coprime q := (Nat.squarefree_mul_iff.mp ht).1
  have hqsq : Squarefree q := (Nat.squarefree_mul_iff.mp ht).2.2
  rw [Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hr0)]
  have hfactor :
      ∑ d ∈ (r * q).divisors, (if r ∣ d then (μ d : ℝ) * (d : ℝ) / (Nat.totient d : ℝ) else 0) =
      ((μ r : ℝ) * (r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ c ∈ q.divisors, (μ c : ℝ) * (c : ℝ) / (Nat.totient c : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun d _ ↦ d / r) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_)
      (fun c hc ↦ ?_) (fun d hd ↦ ?_)
    · rcases Finset.mem_filter.mp hd with ⟨hd_m, hrd⟩
      exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_iff_dvd_mul hrd (Nat.pos_of_ne_zero hr0)).mpr
        (by simpa [mul_comm] using Nat.dvd_of_mem_divisors hd_m), hq0⟩
    · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2, heq]
    · exact ⟨r * c, Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul_left r (Nat.dvd_of_mem_divisors hc), ht0⟩,
          dvd_mul_right r c⟩, Nat.mul_div_cancel_left c (Nat.pos_of_ne_zero hr0)⟩
    · rcases Finset.mem_filter.mp hd with ⟨hd_m, hrd⟩
      have hcq : d / r ∣ q := (Nat.div_dvd_iff_dvd_mul hrd (Nat.pos_of_ne_zero hr0)).mpr
        (by simpa [mul_comm] using Nat.dvd_of_mem_divisors hd_m)
      have hcr : r.Coprime (d / r) := hcop.coprime_dvd_right hcq
      conv_lhs => rw [← Nat.mul_div_cancel' hrd]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcr,
        Nat.totient_mul hcr]
      push_cast; ring
  rw [hfactor]; congr 1
  have hprod : ∑ c ∈ q.divisors, (μ c : ℝ) * (c : ℝ) / (Nat.totient c : ℝ) =
      ∏ p ∈ q.primeFactors, (1 - (p : ℝ) / ((p : ℝ) - 1)) := by
    have hrhs : ∏ p ∈ q.primeFactors, (1 - (p : ℝ) / ((p : ℝ) - 1)) =
        ∏ p ∈ q.primeFactors, (1 + (-(p : ℝ) / ((p : ℝ) - 1))) :=
      Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [hrhs, Finset.prod_one_add]
    refine (Finset.sum_bij (fun t _ ↦ ∏ p ∈ t, p) (fun t ht ↦ ?_)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_) (fun c hc ↦ ?_) (fun t ht ↦ ?_)).symm
    · rw [Finset.mem_powerset] at ht
      exact Nat.mem_divisors.mpr
        ⟨(Finset.prod_dvd_prod_of_subset _ _ id ht).trans
          (Nat.prod_primeFactors_of_squarefree hqsq).dvd, hq0⟩
    · rw [Finset.mem_powerset] at ht₁ ht₂
      rw [← Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (ht₁ hp),
        ← Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (ht₂ hp), heq]
    · have hcd := Nat.dvd_of_mem_divisors hc
      refine ⟨c.primeFactors, Finset.mem_powerset.mpr fun p hp ↦
        Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          (Nat.dvd_of_mem_primeFactors hp).trans hcd, hq0⟩,
        Nat.prod_primeFactors_of_squarefree (hqsq.squarefree_of_dvd hcd)⟩
    · rw [Finset.mem_powerset] at ht
      have htsq : Squarefree (∏ p ∈ t, p) :=
        hqsq.squarefree_of_dvd ((Finset.prod_dvd_prod_of_subset _ _ id ht).trans
          (Nat.prod_primeFactors_of_squarefree hqsq).dvd)
      have hpf := Nat.primeFactors_prod fun p hp ↦ Nat.prime_of_mem_primeFactors (ht hp)
      rw [moebius_apply_of_squarefree_pf htsq, hpf,
        totient_eq_prod_primeFactors_of_squarefree htsq, hpf]
      push_cast
      rw [show (∏ p ∈ t, (p : ℝ)) = ∏ p ∈ t, (p : ℝ) from rfl,
        ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ by ring
  rw [hprod, moebius_apply_of_squarefree_pf hqsq, totient_eq_prod_primeFactors_of_squarefree hqsq]
  push_cast
  rw [← Finset.prod_const, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]; ring

/-- Exact finite identity relating `maynardYm` back to the dual variables `y`
(cf. Maynard 2015, Eq. (5.23)–(5.30) and Lemma 5.3; this theorem gives the exact algebraic identity
prior to dropping non-leading terms, rather than Maynard's asymptotic Lemma 5.3). -/
theorem maynardYm_eq_sum_y {k : ℕ} {R : ℝ} {W : ℕ} (y : (Fin k → ℕ) → ℝ)
    (m : Fin k) {r : Fin k → ℕ} (hr : r ∈ maynardSupportFinset k R W) (hrm : r m = 1) :
    let S := maynardSupportFinset k R W
    maynardYm k R W y m r =
      (∏ i ∈ Finset.univ.erase m, g2 (r i) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2) *
        ∑ t ∈ S, if (∀ i ∈ Finset.univ.erase m, r i ∣ t i) then
          (∏ i ∈ Finset.univ.erase m,
            (μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ) ^ 2) *
            (y t / (Nat.totient (t m) : ℝ))
        else 0 := by
  intro S
  rw [maynardYm, ite_eq_left ⟨hr, hrm⟩]
  have hswap :
      ∑ d ∈ S, (if d m = 1 ∧ (∀ i ∈ Finset.univ.erase m, r i ∣ d i) then
          maynardLambda k R W y d / ∏ i ∈ Finset.univ.erase m, (Nat.totient (d i) : ℝ) else 0) =
      ∑ t ∈ S, (y t / ∏ i : Fin k, (Nat.totient (t i) : ℝ)) *
        ∑ d ∈ S, (if d m = 1 ∧ (∀ i ∈ Finset.univ.erase m, r i ∣ d i) ∧ (∀ i, d i ∣ t i) then
          ∏ i ∈ Finset.univ.erase m, (μ (d i) : ℝ) * (d i : ℝ) / (Nat.totient (d i) : ℝ) else 0) := by
    calc _ = ∑ d ∈ S, ∑ t ∈ S, (y t / ∏ i, (Nat.totient (t i) : ℝ)) *
              (if d m = 1 ∧ (∀ i ∈ Finset.univ.erase m, r i ∣ d i) ∧ (∀ i, d i ∣ t i) then
                ∏ i ∈ Finset.univ.erase m, (μ (d i) : ℝ) * (d i : ℝ) / (Nat.totient (d i) : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun d hd ↦ ?_
          by_cases hdm : d m = 1 ∧ ∀ i ∈ Finset.univ.erase m, r i ∣ d i
          · rw [ite_eq_left hdm, maynardLambda, ite_eq_left hd, Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            by_cases hdt : ∀ i, d i ∣ t i
            · rw [ite_eq_left hdt, ite_eq_left ⟨hdm.1, hdm.2, hdt⟩]
              rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ m), hdm.1]
              simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.cast_one, mul_one,
                Finset.prod_div_distrib]
              ring
            · rw [ite_eq_right hdt, ite_eq_right (by tauto)]; ring
          · rw [ite_eq_right hdm]
            exact (Finset.sum_eq_zero fun t _ ↦ by rw [ite_eq_right (by tauto), mul_zero]).symm
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap]
  have hinner : ∀ t ∈ S,
      ∑ d ∈ S, (if d m = 1 ∧ (∀ i ∈ Finset.univ.erase m, r i ∣ d i) ∧ (∀ i, d i ∣ t i) then
        ∏ i ∈ Finset.univ.erase m, (μ (d i) : ℝ) * (d i : ℝ) / (Nat.totient (d i) : ℝ) else 0) =
      if (∀ i ∈ Finset.univ.erase m, r i ∣ t i) then
        ∏ i ∈ Finset.univ.erase m,
          (μ (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) *
            ((μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ))
      else 0 := fun t ht ↦ by
    by_cases hrt : ∀ i ∈ Finset.univ.erase m, r i ∣ t i
    · rw [ite_eq_left hrt]
      let box := Fintype.piFinset fun i : Fin k ↦ if i = m then ({1} : Finset ℕ) else (t i).divisors
      have hbox : ∑ d ∈ S, (if d m = 1 ∧ (∀ i ∈ Finset.univ.erase m, r i ∣ d i) ∧ (∀ i, d i ∣ t i) then
            ∏ i ∈ Finset.univ.erase m, (μ (d i) : ℝ) * (d i : ℝ) / (Nat.totient (d i) : ℝ) else 0) =
          ∑ d ∈ box, ∏ i : Fin k,
            if i = m then (1 : ℝ)
            else if r i ∣ d i then (μ (d i) : ℝ) * (d i : ℝ) / (Nat.totient (d i) : ℝ) else 0 := by
        rw [← Finset.sum_filter,
          show (∑ d ∈ box, ∏ i : Fin k,
              if i = m then (1 : ℝ)
              else if r i ∣ d i then (μ (d i) : ℝ) * (d i : ℝ) / (Nat.totient (d i) : ℝ) else 0) =
            ∑ d ∈ box.filter (fun d ↦ ∀ i ∈ Finset.univ.erase m, r i ∣ d i),
              ∏ i ∈ Finset.univ.erase m, (μ (d i) : ℝ) * (d i : ℝ) / (Nat.totient (d i) : ℝ) by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ m), ite_eq_left rfl, mul_one]
            by_cases hd : ∀ i ∈ Finset.univ.erase m, r i ∣ d i
            · rw [ite_eq_left hd]
              exact Finset.prod_congr rfl fun i hi ↦ by
                rw [ite_eq_right (Finset.mem_erase.mp hi).1, ite_eq_left (hd i hi)]
            · rw [ite_eq_right hd]; push Not at hd; rcases hd with ⟨i₀, hi₀, hnd⟩
              exact Finset.prod_eq_zero hi₀ (by rw [ite_eq_right (Finset.mem_erase.mp hi₀).1, ite_eq_right hnd])]
        refine Finset.sum_bij (fun d _ ↦ d) (fun d hd ↦ ?_) (fun _ _ _ _ h ↦ h)
          (fun d hd ↦ ?_) (fun d hd ↦ ?_)
        · rcases Finset.mem_filter.mp hd with ⟨_, hdm, hrd, hdt⟩
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, hrd⟩
          by_cases him : i = m
          · subst him; simp [hdm]
          · rw [ite_eq_right him]
            exact Nat.mem_divisors.mpr ⟨hdt i, (squarefree_coord_of_mem_maynardSupport ht i).ne_zero⟩
        · rcases Finset.mem_filter.mp hd with ⟨hdb, hrd⟩
          have hdm : d m = 1 := by
            have := Fintype.mem_piFinset.mp hdb m; simp at this; exact this
          have hdt : ∀ i, d i ∣ t i := fun i ↦ by
            by_cases him : i = m
            · subst him; rw [hdm]; exact one_dvd _
            · have := Fintype.mem_piFinset.mp hdb i; rw [ite_eq_right him] at this
              exact Nat.dvd_of_mem_divisors this
          have hd1 : ∀ i, 1 ≤ d i := fun i ↦
            Nat.pos_of_dvd_of_pos (hdt i) ((mem_maynardSupportFinset_iff.mp ht).1 i)
          exact ⟨d, Finset.mem_filter.mpr ⟨dvd_mem_maynardSupport ht hd1 hdt, hdm, hrd, hdt⟩, rfl⟩
        · rfl
      have hfact : ∑ d ∈ Fintype.piFinset (fun i : Fin k ↦ if i = m then {1} else (t i).divisors),
          ∏ i : Fin k, (if i = m then (1 : ℝ) else if r i ∣ d i then (μ (d i) : ℝ) * (d i : ℝ) / (Nat.totient (d i) : ℝ) else 0) =
          ∏ i : Fin k, ∑ c ∈ (if i = m then {1} else (t i).divisors),
            (if i = m then (1 : ℝ) else if r i ∣ c then (μ c : ℝ) * (c : ℝ) / (Nat.totient c : ℝ) else 0) :=
        (Finset.prod_univ_sum (t := fun i : Fin k ↦ if i = m then {1} else (t i).divisors)
          (f := fun i c ↦ if i = m then (1 : ℝ) else if r i ∣ c then (μ c : ℝ) * (c : ℝ) / (Nat.totient c : ℝ) else 0)).symm
      rw [hbox, hfact, ← Finset.prod_erase_mul Finset.univ
        (fun i : Fin k ↦ ∑ c ∈ (if i = m then {1} else (t i).divisors),
          (if i = m then (1 : ℝ) else if r i ∣ c then (μ c : ℝ) * (c : ℝ) / (Nat.totient c : ℝ) else 0))
        (Finset.mem_univ m)]
      simp only [↓reduceIte, Finset.sum_singleton, mul_one]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have him : i ≠ m := (Finset.mem_erase.mp hi).1
      simp only [ite_eq_right him]
      exact sum_divisors_moebius_mul_self_div_totient
        (squarefree_coord_of_mem_maynardSupport ht i) (hrt i hi)
    · rw [ite_eq_right hrt]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      rw [ite_eq_right]; rintro ⟨_, hrd, hdt⟩
      exact hrt fun i hi ↦ (hrd i hi).trans (hdt i)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [hinner t ht]
  by_cases hrt : ∀ i ∈ Finset.univ.erase m, r i ∣ t i
  · rw [ite_eq_left hrt, ite_eq_left hrt]
    have hphi_split : ∏ i : Fin k, (Nat.totient (t i) : ℝ) =
        (Nat.totient (t m) : ℝ) * ∏ i ∈ Finset.univ.erase m,
          (Nat.totient (r i) : ℝ) * (Nat.totient (t i / r i) : ℝ) := by
      rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ m), mul_comm]
      congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
      have htsq := squarefree_coord_of_mem_maynardSupport ht i
      have hdiv := hrt i hi
      have hcop : (r i).Coprime (t i / r i) := by
        have : Squarefree (r i * (t i / r i)) := by rwa [Nat.mul_div_cancel' hdiv]
        exact (Nat.squarefree_mul_iff.mp this).1
      conv_lhs => rw [← Nat.mul_div_cancel' hdiv]
      exact_mod_cast Nat.totient_mul hcop
    rw [hphi_split]
    have hmu_sq : ∀ i ∈ Finset.univ.erase m, (μ (r i) : ℝ) * (μ (r i) : ℝ) = 1 := fun i _ ↦
      moebius_sq_of_squarefree (squarefree_coord_of_mem_maynardSupport hr i)
    have hprod_eq :
        (∏ i ∈ Finset.univ.erase m, (μ (r i) : ℝ) * g2 (r i)) *
          (∏ i ∈ Finset.univ.erase m, (μ (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) *
            ((μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ))) /
          ((Nat.totient (t m) : ℝ) * ∏ i ∈ Finset.univ.erase m,
            (Nat.totient (r i) : ℝ) * (Nat.totient (t i / r i) : ℝ)) =
        (∏ i ∈ Finset.univ.erase m, g2 (r i) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2) *
          ((∏ i ∈ Finset.univ.erase m, (μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ) ^ 2) *
            (1 / (Nat.totient (t m) : ℝ))) := by
      have h1 : (∏ i ∈ Finset.univ.erase m, (μ (r i) : ℝ) * g2 (r i)) *
          (∏ i ∈ Finset.univ.erase m, (μ (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) *
            ((μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ))) =
          ∏ i ∈ Finset.univ.erase m, (g2 (r i) * (r i : ℝ) / (Nat.totient (r i) : ℝ)) *
            ((μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        calc _ = ((μ (r i) : ℝ) * (μ (r i) : ℝ)) *
                  ((g2 (r i) * (r i : ℝ) / (Nat.totient (r i) : ℝ)) *
                    ((μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ))) := by ring
          _ = _ := by rw [hmu_sq i hi, one_mul]
      rw [h1, ← mul_assoc, ← Finset.prod_mul_distrib,
        show (∏ i ∈ Finset.univ.erase m,
            g2 (r i) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2 *
              ((μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ) ^ 2)) *
            (1 / (Nat.totient (t m) : ℝ)) =
          (∏ i ∈ Finset.univ.erase m,
            g2 (r i) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2 *
              ((μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ) ^ 2)) /
            (Nat.totient (t m) : ℝ) by ring,
        div_mul_eq_div_div, div_right_comm, ← Finset.prod_div_distrib]
      congr 1; refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hpr : (Nat.totient (r i) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr ((mem_maynardSupportFinset_iff.mp hr).1 i)).ne'
      have hpb : (Nat.totient (t i / r i) : ℝ) ≠ 0 := by
        have hpos : 0 < t i / r i := Nat.div_pos
          (Nat.le_of_dvd ((mem_maynardSupportFinset_iff.mp ht).1 i) (hrt i hi))
          ((mem_maynardSupportFinset_iff.mp hr).1 i)
        exact_mod_cast (Nat.totient_pos.mpr hpos).ne'
      field_simp [hpr, hpb]
    calc _ = y t * ((∏ i ∈ Finset.univ.erase m, (μ (r i) : ℝ) * g2 (r i)) *
              (∏ i ∈ Finset.univ.erase m, (μ (r i) : ℝ) * (r i : ℝ) / (Nat.totient (r i) : ℝ) *
                ((μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ))) /
              ((Nat.totient (t m) : ℝ) * ∏ i ∈ Finset.univ.erase m,
                (Nat.totient (r i) : ℝ) * (Nat.totient (t i / r i) : ℝ))) := by ring
      _ = _ := by rw [hprod_eq]; ring
  · rw [ite_eq_right hrt, ite_eq_right hrt]; ring

/-! ### 3. Elementary Dirichlet-convolution Mertens asymptotic -/

private lemma four_pow_omega_le_const_mul_rpow (m : ℕ) (hm : 1 ≤ m) :
    (4 : ℝ) ^ ω m ≤ (4 : ℝ) ^ (255 : ℕ) * Real.sqrt (Real.sqrt (m : ℝ)) := by
  have hsplit : m.primeFactors =
      (m.primeFactors.filter fun p ↦ p < 256) ∪ (m.primeFactors.filter fun p ↦ 256 ≤ p) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : p < 256 <;> simp [h, Nat.le_of_not_lt]
  have hdisj : Disjoint (m.primeFactors.filter fun p ↦ p < 256)
      (m.primeFactors.filter fun p ↦ 256 ≤ p) :=
    Finset.disjoint_left.mpr fun p h1 h2 ↦ by
      simp only [Finset.mem_filter] at h1 h2; omega
  have hsmall : (m.primeFactors.filter fun p ↦ p < 256).card ≤ 255 := by
    have hsub : m.primeFactors.filter (fun p ↦ p < 256) ⊆ Finset.Icc 1 255 := fun p hp ↦ by
      have hp' := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp'.1).one_le, by omega⟩
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc])
  have hbig : (4 : ℝ) ^ (m.primeFactors.filter fun p ↦ 256 ≤ p).card ≤
      Real.sqrt (Real.sqrt (m : ℝ)) := by
    have h4 : (4 : ℝ) ^ (4 * (m.primeFactors.filter fun p ↦ 256 ≤ p).card) ≤ (m : ℝ) := by
      have hpow : (256 : ℕ) ^ (m.primeFactors.filter fun p ↦ 256 ≤ p).card ≤
          ∏ p ∈ m.primeFactors.filter (fun p ↦ 256 ≤ p), p := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod fun p hp ↦ (Finset.mem_filter.mp hp).2
      have hdvd : (∏ p ∈ m.primeFactors.filter (fun p ↦ 256 ≤ p), p) ∣ m :=
        (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
          (Nat.prod_primeFactors_dvd m)
      have hle : (256 : ℕ) ^ (m.primeFactors.filter fun p ↦ 256 ≤ p).card ≤ m :=
        hpow.trans (Nat.le_of_dvd (by omega) hdvd)
      have hR : ((256 : ℝ)) ^ (m.primeFactors.filter fun p ↦ 256 ≤ p).card ≤ (m : ℝ) := by
        exact_mod_cast hle
      rwa [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← pow_mul] at hR
    have hs1 : (4 : ℝ) ^ (2 * (m.primeFactors.filter fun p ↦ 256 ≤ p).card) ≤ Real.sqrt (m : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      rwa [← pow_mul, show 2 * (m.primeFactors.filter fun p ↦ 256 ≤ p).card * 2 =
        4 * (m.primeFactors.filter fun p ↦ 256 ≤ p).card by ring]
    rw [Real.le_sqrt (by positivity) (Real.sqrt_nonneg _)]
    calc ((4 : ℝ) ^ (m.primeFactors.filter fun p ↦ 256 ≤ p).card) ^ 2
        = (4 : ℝ) ^ (2 * (m.primeFactors.filter fun p ↦ 256 ≤ p).card) := by
          rw [← pow_mul]; ring_nf
      _ ≤ Real.sqrt (m : ℝ) := hs1
  rw [← card_primeFactors_eq_omega, hsplit, Finset.card_union_of_disjoint hdisj, pow_add]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hsmall) hbig (by positivity) (by positivity)

private lemma log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  have h1 : Real.log (Real.sqrt (Real.sqrt x)) ≤ Real.sqrt (Real.sqrt x) - 1 :=
    Real.log_le_sub_one_of_pos hs2
  rw [Real.log_sqrt hs1.le, Real.log_sqrt (by linarith)] at h1
  linarith

private lemma sum_sqfree_inv_totient_conv {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    (if Squarefree n ∧ n.Coprime q then (n : ℝ) / (Nat.totient n : ℝ) else 0) =
      ∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ Squarefree m ∧ m.Coprime q),
        ∑ v ∈ m.divisors,
          if w * m * v ∣ n then
            (μ w : ℝ) * (μ v : ℝ) * (v : ℝ) / (Nat.totient m : ℝ)
          else 0 := by
  have hcop_part : ∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, (if w ∣ n then (μ w : ℝ) else 0) =
      if n.Coprime q then 1 else 0 := by
    rw [← Finset.sum_filter]
    have heq : (UniqueFactorizationMonoid.radical q).divisors.filter (fun w ↦ w ∣ n) = (Nat.gcd (UniqueFactorizationMonoid.radical q) n).divisors := by
      ext w; simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩
        exact ⟨Nat.dvd_gcd h1 h2, (Nat.gcd_pos_of_pos_right _ (by omega)).ne'⟩
      · rintro ⟨h1, _⟩
        exact ⟨⟨h1.trans (Nat.gcd_dvd_left _ _), (UniqueFactorizationMonoid.squarefree_radical (a := q)).ne_zero⟩,
          h1.trans (Nat.gcd_dvd_right _ _)⟩
    rw [heq, mobius_indicator]
    have hiff : Nat.gcd (UniqueFactorizationMonoid.radical q) n = 1 ↔ n.Coprime q := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
      constructor
      · intro h; by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have hpq : p ∣ UniqueFactorizationMonoid.radical q := by
          rw [Nat.radical_eq_prod_primeFactors]
          exact Finset.dvd_prod_of_mem id
            (Nat.mem_primeFactors.mpr ⟨hp, hpg.trans (Nat.gcd_dvd_right _ _), by omega⟩)
        have hpn : p ∣ n := hpg.trans (Nat.gcd_dvd_left _ _)
        exact hp.not_dvd_one (h ▸ Nat.dvd_gcd hpn hpq)
      · intro h; by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have hpq : p ∣ q := by
          have hp_rad : p ∣ UniqueFactorizationMonoid.radical q :=
            hpg.trans (Nat.gcd_dvd_right n (UniqueFactorizationMonoid.radical q))
          rw [Nat.radical_eq_prod_primeFactors] at hp_rad
          rcases (Prime.dvd_finsetProd_iff hp.prime id).mp hp_rad with ⟨p', hp', hpp'⟩
          have heq := ((Nat.prime_of_mem_primeFactors hp').dvd_iff_eq hp.ne_one).mp hpp'
          exact heq ▸ Nat.dvd_of_mem_primeFactors hp'
        exact hp.not_dvd_one (h ▸ Nat.dvd_gcd (hpg.trans (Nat.gcd_dvd_left n (UniqueFactorizationMonoid.radical q))) hpq)
    by_cases hc : n.Coprime q
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  have hfactor : ∀ (w m v : ℕ), w ∣ UniqueFactorizationMonoid.radical q → m.Coprime q → v ∣ m →
      (w * m * v ∣ n ↔ w ∣ n ∧ m * v ∣ n) := fun w m v hw hmq hvm ↦ by
    have hwc : w.Coprime (m * v) := by
      have hwq : w.Coprime m := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have hp_rad : p ∣ UniqueFactorizationMonoid.radical q := (hpg.trans (Nat.gcd_dvd_left _ _)).trans hw
        rw [Nat.radical_eq_prod_primeFactors] at hp_rad
        rcases (Prime.dvd_finsetProd_iff hp.prime id).mp hp_rad with ⟨p', hp', hpp'⟩
        have heq := ((Nat.prime_of_mem_primeFactors hp').dvd_iff_eq hp.ne_one).mp hpp'
        have hpq : p ∣ q := heq ▸ Nat.dvd_of_mem_primeFactors hp'
        exact hp.not_dvd_one (hmq.gcd_eq_one ▸ Nat.dvd_gcd (hpg.trans (Nat.gcd_dvd_right _ _)) hpq)
      exact hwq.mul_right (hwq.coprime_dvd_right hvm)
    constructor
    · intro h
      have h2 : m * v ∣ w * (m * v) := dvd_mul_left (m * v) w
      rw [← mul_assoc] at h2
      exact ⟨(dvd_mul_of_dvd_left (dvd_mul_right w m) v).trans h, h2.trans h⟩
    · rintro ⟨h1, h2⟩; rw [mul_assoc]; exact hwc.mul_dvd_of_dvd_of_dvd h1 h2
  have hsplit :
      ∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ Squarefree m ∧ m.Coprime q),
        ∑ v ∈ m.divisors,
          (if w * m * v ∣ n then (μ w : ℝ) * (μ v : ℝ) * (v : ℝ) / (Nat.totient m : ℝ) else 0) =
      (∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, if w ∣ n then (μ w : ℝ) else 0) *
      (∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ Squarefree m ∧ m.Coprime q),
        ∑ v ∈ m.divisors,
          if m * v ∣ n then (μ v : ℝ) * (v : ℝ) / (Nat.totient m : ℝ) else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hiff := hfactor w m v (Nat.dvd_of_mem_divisors hw) (Finset.mem_filter.mp hm).2.2
      (Nat.dvd_of_mem_divisors hv)
    by_cases h1 : w ∣ n <;> by_cases h2 : m * v ∣ n
    · rw [ite_eq_left (hiff.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]; ring
    · rw [ite_eq_right (mt hiff.mp (by tauto)), ite_eq_left h1, ite_eq_right h2, mul_zero]
    · rw [ite_eq_right (mt hiff.mp (by tauto)), ite_eq_right h1, zero_mul]
    · rw [ite_eq_right (mt hiff.mp (by tauto)), ite_eq_right h1, zero_mul]
  rw [hsplit, hcop_part]
  by_cases hcn : n.Coprime q
  · rw [ite_eq_left hcn, one_mul]
    have hmv_eq :
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ Squarefree m ∧ m.Coprime q),
          ∑ v ∈ m.divisors,
            (if m * v ∣ n then (μ v : ℝ) * (v : ℝ) / (Nat.totient m : ℝ) else 0) =
        ∑ m ∈ (UniqueFactorizationMonoid.radical n).divisors,
          (Nat.totient m : ℝ)⁻¹ *
            ∑ v ∈ m.divisors, (if m * v ∣ n then (μ v : ℝ) * (v : ℝ) else 0) := by
      have hsub : (UniqueFactorizationMonoid.radical n).divisors =
          ((Finset.Icc 1 n).filter (fun m ↦ Squarefree m ∧ m.Coprime q)).filter (fun m ↦ m ∣ n) := by
        ext m; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hm_rad, _⟩
          have hmn : m ∣ n := hm_rad.trans UniqueFactorizationMonoid.radical_dvd_self
          exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hmn (by omega), Nat.le_of_dvd (by omega) hmn⟩,
              (UniqueFactorizationMonoid.squarefree_radical (a := n)).squarefree_of_dvd hm_rad, hcn.coprime_dvd_left hmn⟩, hmn⟩
        · rintro ⟨⟨⟨hm1, _⟩, hsq, _⟩, hmn⟩
          refine ⟨?_, (UniqueFactorizationMonoid.squarefree_radical (a := n)).ne_zero⟩
          rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.radical_eq_prod_primeFactors]
          exact Finset.prod_dvd_prod_of_subset _ _ id
            (Nat.primeFactors_mono hmn (by omega))
      rw [hsub]
      symm
      calc ∑ m ∈ ((Finset.Icc 1 n).filter (fun m ↦ Squarefree m ∧ m.Coprime q)).filter (fun m ↦ m ∣ n),
              (Nat.totient m : ℝ)⁻¹ *
                ∑ v ∈ m.divisors, (if m * v ∣ n then (μ v : ℝ) * (v : ℝ) else 0)
          = ∑ m ∈ ((Finset.Icc 1 n).filter (fun m ↦ Squarefree m ∧ m.Coprime q)).filter (fun m ↦ m ∣ n),
              ∑ v ∈ m.divisors, (if m * v ∣ n then (μ v : ℝ) * (v : ℝ) / (Nat.totient m : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
        _ = _ := Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ by
            have hnd : ¬m ∣ n := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hm, h⟩)
            exact Finset.sum_eq_zero fun v _ ↦ by
              rw [ite_eq_right]; exact fun h ↦ hnd ((dvd_mul_right m v).trans h)
    rw [hmv_eq]
    have hinner : ∀ m ∈ (UniqueFactorizationMonoid.radical n).divisors,
        ∑ v ∈ m.divisors, (if m * v ∣ n then (μ v : ℝ) * (v : ℝ) else 0) =
          ∏ p ∈ m.primeFactors, (if p ^ 2 ∣ n then (1 - (p : ℝ)) else 1) := fun m hm ↦ by
      have hm_sq : Squarefree m := (UniqueFactorizationMonoid.squarefree_radical (a := n)).squarefree_of_dvd (Nat.dvd_of_mem_divisors hm)
      have hm_dvd : m ∣ n := (Nat.dvd_of_mem_divisors hm).trans UniqueFactorizationMonoid.radical_dvd_self
      have hdiv_iff : ∀ v ∈ m.divisors, m * v ∣ n ↔ ∀ p ∈ v.primeFactors, p ^ 2 ∣ n := fun v hv ↦ by
        have hv_sq : Squarefree v := hm_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hv)
        have hv_dvd_m : v ∣ m := Nat.dvd_of_mem_divisors hv
        constructor
        · intro hmv p hp
          have hpv : p ∣ v := Nat.dvd_of_mem_primeFactors hp
          have hpm : p ∣ m := hpv.trans hv_dvd_m
          rw [sq]; exact (mul_dvd_mul hpm hpv).trans hmv
        · intro hall
          obtain ⟨t, ht⟩ := hm_dvd
          rw [ht]
          have hvt : v ∣ t := by
            rw [← Nat.prod_primeFactors_of_squarefree hv_sq]
            have hsub : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∣ t) → (∏ p ∈ T, p) ∣ t := fun T ↦ by
              induction T using Finset.induction_on with
              | empty => intro _; simp
              | @insert p S hpS ih =>
                intro hS; rw [Finset.prod_insert hpS]
                exact (Nat.coprime_prod_right_iff.mpr fun r hr ↦
                  (Nat.coprime_primes (hS p (Finset.mem_insert_self p S)).1
                    (hS r (Finset.mem_insert_of_mem hr)).1).mpr fun heq ↦ hpS (heq ▸ hr))
                  |>.mul_dvd_of_dvd_of_dvd (hS p (Finset.mem_insert_self p S)).2
                  (ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr))
            refine hsub _ fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
            have hp2 : p * p ∣ m * t := by rw [← sq, ← ht]; exact hall p hp
            have hp_m : p ∣ m := (Nat.dvd_of_mem_primeFactors hp).trans hv_dvd_m
            obtain ⟨m', hm'⟩ := hp_m
            have hpm'_cop : ¬p ∣ m' := fun h ↦
              (Nat.prime_of_mem_primeFactors hp).not_isUnit (hm_sq p (by rw [hm']; exact mul_dvd_mul_left p h))
            have hp_mt : p ∣ m' * t := by
              rw [hm', mul_assoc] at hp2
              exact (mul_dvd_mul_iff_left (Nat.prime_of_mem_primeFactors hp).ne_zero).mp hp2
            exact ((Nat.prime_of_mem_primeFactors hp).dvd_mul.mp hp_mt).resolve_left hpm'_cop
          exact mul_dvd_mul_left m hvt
      let g : ℕ → ℝ := fun p ↦ if p ^ 2 ∣ n then -(p : ℝ) else 0
      have hprod_eq : ∏ p ∈ m.primeFactors, (1 + g p) =
          ∏ p ∈ m.primeFactors, (if p ^ 2 ∣ n then (1 - (p : ℝ)) else 1) :=
        Finset.prod_congr rfl fun p _ ↦ by dsimp only [g]; split_ifs <;> ring
      rw [← hprod_eq, Finset.prod_one_add]
      refine Finset.sum_bij_ne_zero (fun v hv _ ↦ v.primeFactors) ?_ ?_ ?_ ?_
      · intro v hv _; exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hv) hm_sq.ne_zero)
      · intro v₁ hv₁ _ v₂ hv₂ _ heq
        have hs1 := hm_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hv₁)
        have hs2 := hm_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hv₂)
        rw [← Nat.prod_primeFactors_of_squarefree hs1, ← Nat.prod_primeFactors_of_squarefree hs2, heq]
      · intro T hT hne
        let v := ∏ p ∈ T, p
        have hT_sub := Finset.mem_powerset.mp hT
        have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hT_sub hp)
        have hv_sq : Squarefree v := by
          have : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := fun S ↦ by
            induction S using Finset.induction_on with
            | empty => intro _; simp
            | @insert p S hpS ih =>
              intro hS; rw [Finset.prod_insert hpS]
              exact Nat.squarefree_mul_iff.mpr
                ⟨Nat.coprime_prod_right_iff.mpr fun r hr ↦
                  (Nat.coprime_primes (hS p (Finset.mem_insert_self p S))
                    (hS r (Finset.mem_insert_of_mem hr))).mpr fun heq ↦ hpS (heq ▸ hr),
                  (hS p (Finset.mem_insert_self p S)).squarefree,
                  ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)⟩
          exact this T hT_prime
        have hv_pf : v.primeFactors = T := by
          ext p; simp only [Nat.mem_primeFactors, ne_eq, hv_sq.ne_zero, not_false_eq_true, and_true]
          constructor
          · rintro ⟨hp, hpd⟩
            rcases (Prime.dvd_finsetProd_iff hp.prime id).mp hpd with ⟨p', hp', hpp'⟩
            exact ((hT_prime p' hp').dvd_iff_eq hp.ne_one).mp hpp' ▸ hp'
          · intro hp; exact ⟨hT_prime p hp, Finset.dvd_prod_of_mem id hp⟩
        have hv_dvd : v ∣ m := by
          rw [← Nat.prod_primeFactors_of_squarefree hm_sq]
          exact Finset.prod_dvd_prod_of_subset _ _ id hT_sub
        have hv_mem : v ∈ m.divisors := Nat.mem_divisors.mpr ⟨hv_dvd, hm_sq.ne_zero⟩
        have hall : ∀ p ∈ T, p ^ 2 ∣ n := fun p hp ↦ by
          by_contra hnd
          exact hne (Finset.prod_eq_zero hp (by simp [g, hnd]))
        refine ⟨v, hv_mem, ?_, hv_pf⟩
        rw [ite_eq_left ((hdiv_iff v hv_mem).mpr (hv_pf ▸ hall))]
        have hmu_v : (μ v : ℝ) = (-1 : ℝ) ^ T.card := by
          have : μ v = (-1 : ℤ) ^ v.primeFactors.card := by
            rw [moebius_apply_of_squarefree_pf hv_sq]
          rw [hv_pf] at this; exact_mod_cast this
        have hv_cast : (v : ℝ) = ∏ p ∈ T, (p : ℝ) := by dsimp only [v]; exact Nat.cast_prod _ _
        rw [hmu_v, hv_cast]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num))
          (Finset.prod_ne_zero_iff.mpr fun p hp ↦ by exact_mod_cast (hT_prime p hp).ne_zero)
      · intro v hv hne
        have hmv : m * v ∣ n := by by_contra h; exact hne (ite_eq_right h)
        have hall := (hdiv_iff v hv).mp hmv
        have hv_sq := hm_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hv)
        rw [ite_eq_left hmv]
        have hmu_v : (μ v : ℝ) = (-1 : ℝ) ^ v.primeFactors.card := by
          have : μ v = (-1 : ℤ) ^ v.primeFactors.card := by
            rw [moebius_apply_of_squarefree_pf hv_sq]
          exact_mod_cast this
        have hv_cast : (v : ℝ) = ∏ p ∈ v.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hv_sq]
        have hg_eq : ∏ p ∈ v.primeFactors, g p = ∏ p ∈ v.primeFactors, (-(p : ℝ)) :=
          Finset.prod_congr rfl fun p hp ↦ by simp [g, hall p hp]
        rw [hmu_v, hv_cast, hg_eq, Finset.prod_neg]
    have hsum_eq :
        ∑ m ∈ (UniqueFactorizationMonoid.radical n).divisors, (Nat.totient m : ℝ)⁻¹ *
            ∑ v ∈ m.divisors, (if m * v ∣ n then (μ v : ℝ) * (v : ℝ) else 0) =
        ∏ p ∈ n.primeFactors, (if p ^ 2 ∣ n then (0 : ℝ) else (p : ℝ) / ((p : ℝ) - 1)) := by
      let h : ℕ → ℝ := fun p ↦ (if p ^ 2 ∣ n then (1 - (p : ℝ)) else 1) / ((p : ℝ) - 1)
      have hprod_eq : ∏ p ∈ n.primeFactors, (1 + h p) =
          ∏ p ∈ n.primeFactors, (if p ^ 2 ∣ n then (0 : ℝ) else (p : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_congr rfl fun p hp ↦ by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          dsimp only [h]; split_ifs <;> (field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]; try ring)
      rw [← hprod_eq, Finset.prod_one_add]
      refine Finset.sum_bij (fun m _ ↦ m.primeFactors) ?_ ?_ ?_ ?_
      · intro m hm
        have hrad_pf : (UniqueFactorizationMonoid.radical n).primeFactors = n.primeFactors := Nat.primeFactors_radical n
        rw [← hrad_pf]
        exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hm) (UniqueFactorizationMonoid.squarefree_radical (a := n)).ne_zero)
      · intro m₁ hm₁ m₂ hm₂ heq
        have hs1 := (UniqueFactorizationMonoid.squarefree_radical (a := n)).squarefree_of_dvd (Nat.dvd_of_mem_divisors hm₁)
        have hs2 := (UniqueFactorizationMonoid.squarefree_radical (a := n)).squarefree_of_dvd (Nat.dvd_of_mem_divisors hm₂)
        rw [← Nat.prod_primeFactors_of_squarefree hs1, ← Nat.prod_primeFactors_of_squarefree hs2, heq]
      · intro T hT
        have hT_sub := Finset.mem_powerset.mp hT
        have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hT_sub hp)
        let m := ∏ p ∈ T, p
        have hm_sq : Squarefree m := by
          have : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := fun S ↦ by
            induction S using Finset.induction_on with
            | empty => intro _; simp
            | @insert p S hpS ih =>
              intro hS; rw [Finset.prod_insert hpS]
              exact Nat.squarefree_mul_iff.mpr
                ⟨Nat.coprime_prod_right_iff.mpr fun r hr ↦
                  (Nat.coprime_primes (hS p (Finset.mem_insert_self p S))
                    (hS r (Finset.mem_insert_of_mem hr))).mpr fun heq ↦ hpS (heq ▸ hr),
                  (hS p (Finset.mem_insert_self p S)).squarefree,
                  ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)⟩
          exact this T hT_prime
        refine ⟨m, Nat.mem_divisors.mpr ⟨by rw [Nat.radical_eq_prod_primeFactors]; exact Finset.prod_dvd_prod_of_subset _ _ id hT_sub,
          (UniqueFactorizationMonoid.squarefree_radical (a := n)).ne_zero⟩, ?_⟩
        ext p; simp only [Nat.mem_primeFactors, ne_eq, hm_sq.ne_zero, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hp, hpd⟩
          rcases (Prime.dvd_finsetProd_iff hp.prime id).mp hpd with ⟨p', hp', hpp'⟩
          exact ((hT_prime p' hp').dvd_iff_eq hp.ne_one).mp hpp' ▸ hp'
        · intro hp; exact ⟨hT_prime p hp, Finset.dvd_prod_of_mem id hp⟩
      · intro m hm
        have hm_sq := (UniqueFactorizationMonoid.squarefree_radical (a := n)).squarefree_of_dvd (Nat.dvd_of_mem_divisors hm)
        rw [hinner m hm, totient_eq_prod_primeFactors_of_squarefree hm_sq,
          ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ ↦ by dsimp only [h]; ring
    rw [hsum_eq]
    by_cases hnsq : Squarefree n
    · rw [ite_eq_left ⟨hnsq, hcn⟩]
      have hno_sq : ∀ p ∈ n.primeFactors, ¬p ^ 2 ∣ n := fun p hp hsqp ↦
        (Nat.prime_of_mem_primeFactors hp).not_isUnit (hnsq p (by rwa [← sq]))
      have hn_eq : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod]
        exact congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hnsq).symm
      rw [hn_eq, totient_eq_prod_primeFactors_of_squarefree hnsq, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun p hp ↦ (ite_eq_right (hno_sq p hp)).symm
    · rw [ite_eq_right (fun h ↦ hnsq h.1)]
      have hex_sq : ∃ p ∈ n.primeFactors, p ^ 2 ∣ n := by
        by_contra hall; push Not at hall
        apply hnsq
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hpp
        exact hall p (Nat.mem_primeFactors.mpr ⟨hp, (dvd_mul_right p p).trans hpp, by omega⟩)
          (by rwa [sq])
      rcases hex_sq with ⟨p₀, hp₀, hp₀2⟩
      have hzero : ∏ p ∈ n.primeFactors, (if p ^ 2 ∣ n then (0 : ℝ) else (p : ℝ) / ((p : ℝ) - 1)) = 0 := Finset.prod_eq_zero hp₀ (by simp [hp₀2]); exact hzero.symm
  · rw [ite_eq_right hcn, zero_mul, ite_eq_right (fun h ↦ hcn h.2)]

/-- Explicit **Mertens asymptotic** for squarefree reciprocals of Euler's totient coprime to `q`:
for every `q ≥ 1` there is an explicit constant `C_q` (independent of `x`) such that for all
`x ≥ 1`,
`|∑_{1 ≤ n ≤ x, Squarefree n, (n, q) = 1} (φ n)⁻¹ - (φ q / q) * log x| ≤ C_q`. -/
theorem abs_sum_sqfree_inv_totient_sub_le (q : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Squarefree n ∧ n.Coprime q),
          (Nat.totient n : ℝ)⁻¹ -
        (Nat.totient q : ℝ) / (q : ℝ) * Real.log x| ≤ C := by
  let K : ℝ := 1 + 15 * (4 : ℝ) ^ (255 : ℕ)
  let C : ℝ := (q : ℝ) * (Real.log (q : ℝ) + 1 + K)
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  let N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  let Mset := (Finset.Icc 1 N).filter (fun m ↦ Squarefree m ∧ m.Coprime q)
  -- Step 1: rewrite the sum using `sum_sqfree_inv_totient_conv`
  have hrew :
      ∑ n ∈ Mset, (Nat.totient n : ℝ)⁻¹ =
      ∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, (μ w : ℝ) / (w : ℝ) *
        ∑ m ∈ Mset, ((m : ℝ) * (Nat.totient m : ℝ))⁻¹ *
          ∑ v ∈ m.divisors, (μ v : ℝ) *
            ∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹ := by
    calc ∑ n ∈ Mset, (Nat.totient n : ℝ)⁻¹
        = ∑ n ∈ Finset.Icc 1 N,
            (if Squarefree n ∧ n.Coprime q then (n : ℝ) / (Nat.totient n : ℝ) else 0) / (n : ℝ) := by
          simp_rw [ite_div, zero_div]
          rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          field_simp [hn0]
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, ∑ m ∈ Mset, ∑ v ∈ m.divisors,
            if w * m * v ∣ n then
              (μ w : ℝ) * (μ v : ℝ) * (v : ℝ) / ((Nat.totient m : ℝ) * (n : ℝ))
            else 0 := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
          rw [sum_sqfree_inv_totient_conv hq hn1]
          have heq_m : (Finset.Icc 1 n).filter (fun m ↦ Squarefree m ∧ m.Coprime q) =
              Mset.filter (fun m ↦ m ≤ n) := by
            ext m; simp only [Mset, Finset.mem_filter, Finset.mem_Icc]; exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨⟨h1, h2.trans hnN⟩, h3⟩, h2⟩, fun ⟨⟨⟨h1, _⟩, h3⟩, h2⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩
          rw [heq_m, Finset.sum_div]
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [Finset.sum_div]
          trans ∑ m ∈ Mset.filter (fun m ↦ m ≤ n), ∑ v ∈ m.divisors,
              (if w * m * v ∣ n then
                (μ w : ℝ) * (μ v : ℝ) * (v : ℝ) / ((Nat.totient m : ℝ) * (n : ℝ)) else 0)
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
          · refine Finset.sum_subset (Finset.filter_subset _ _) fun m hm hnot ↦ ?_
            have hgt : n < m := by
              have := (Finset.mem_filter.mp hm).2
              by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hm, by omega⟩)
            exact Finset.sum_eq_zero fun v hv ↦ by
              rw [ite_eq_right]; intro hd
              have hw1 : 1 ≤ w := Nat.pos_of_mem_divisors hw
              have hv1 : 1 ≤ v := Nat.pos_of_mem_divisors hv
              have hle : w * m * v ≤ n := Nat.le_of_dvd (by omega) hd
              have : m ≤ w * m * v := by
                calc m = 1 * m * 1 := by ring
                  _ ≤ w * m * v := Nat.mul_le_mul (Nat.mul_le_mul_right m hw1) hv1
              omega
      _ = ∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, ∑ m ∈ Mset, ∑ v ∈ m.divisors,
            ∑ n ∈ Finset.Icc 1 N,
              if w * m * v ∣ n then
                (μ w : ℝ) * (μ v : ℝ) * (v : ℝ) / ((Nat.totient m : ℝ) * (n : ℝ))
              else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hw_pos : 0 < w := Nat.pos_of_mem_divisors hw
          have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
          have hv_pos : 0 < v := Nat.pos_of_mem_divisors hv
          have hd_pos : 0 < w * m * v := by positivity
          rw [← Finset.sum_filter]
          have hpull : ∀ f : ℕ → ℝ,
              (μ w : ℝ) / (w : ℝ) * (((m : ℝ) * (Nat.totient m : ℝ))⁻¹ * ((μ v : ℝ) * ∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, f t)) =
              ∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (μ w : ℝ) / (w : ℝ) * (((m : ℝ) * (Nat.totient m : ℝ))⁻¹ * ((μ v : ℝ) * f t)) := by
            intro f; simp_rw [Finset.mul_sum]
          rw [hpull]
          refine Finset.sum_bij (fun n _ ↦ n / (w * m * v)) ?_ ?_ ?_ ?_
          · intro n hn
            rcases Finset.mem_filter.mp hn with ⟨hnI, hnd⟩
            have hn1 := (Finset.mem_Icc.mp hnI).1
            have hnN := (Finset.mem_Icc.mp hnI).2
            refine Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hnd) hd_pos, ?_⟩
            refine Nat.le_floor ?_
            have hn_eq : w * m * v * (n / (w * m * v)) = n := Nat.mul_div_cancel' hnd
            have hle_x : ((w * m * v * (n / (w * m * v)) : ℕ) : ℝ) ≤ x := by
              rw [hn_eq]; exact (Nat.cast_le.mpr hnN).trans (Nat.floor_le (by linarith))
            rw [Nat.cast_mul] at hle_x
            exact (le_div_iff₀' (by exact_mod_cast hd_pos : (0 : ℝ) < ((w * m * v : ℕ) : ℝ))).mpr hle_x
          · intro n₁ hn₁ n₂ hn₂ heq
            have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2
            have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2
            rw [← h1, ← h2, heq]
          · intro t ht
            have ht1 := (Finset.mem_Icc.mp ht).1
            have htx : (t : ℝ) ≤ x / ((w * m * v : ℕ) : ℝ) :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp ht).2).trans
                (Nat.floor_le (by positivity))
            have hprod_le_x : ((w * m * v * t : ℕ) : ℝ) ≤ x := by
              rw [Nat.cast_mul]
              exact (le_div_iff₀' (by exact_mod_cast hd_pos : (0 : ℝ) < ((w * m * v : ℕ) : ℝ))).mp htx
            refine ⟨w * m * v * t, Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd_pos ht1, Nat.le_floor hprod_le_x⟩, dvd_mul_right _ t⟩,
              Nat.mul_div_right t hd_pos⟩
          · intro n hn
            have hn_eq : (w * m * v : ℝ) * ((n / (w * m * v) : ℕ) : ℝ) = (n : ℝ) := by
              exact_mod_cast Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
            have ht0 : ((n / (w * m * v) : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast (Nat.div_pos (Nat.le_of_dvd
                (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
                (Finset.mem_filter.mp hn).2) hd_pos).ne'
            have hw0 : (w : ℝ) ≠ 0 := by exact_mod_cast hw_pos.ne'
            have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
            have hv0 : (v : ℝ) ≠ 0 := by exact_mod_cast hv_pos.ne'
            have hphi0 : (Nat.totient m : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hm_pos).ne'
            rw [← hn_eq]; field_simp [hw0, hm0, hv0, ht0, hphi0]
  -- Step 2: Euler product identity `∑_{w ∣ UniqueFactorizationMonoid.radical q} μ(w)/w = φ(q)/q`
  have hphi_q : ∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, (μ w : ℝ) / (w : ℝ) = (Nat.totient q : ℝ) / (q : ℝ) := by
    have hprod : ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) = (Nat.totient q : ℝ) / (q : ℝ) := by
      have hnat : (Nat.totient q : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
        have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)
        simpa [Rat.cast_mul, Rat.cast_natCast, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv] using h
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      rw [hnat, mul_div_cancel_left₀ _ hq0]
    rw [← hprod, show (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) =
        ∏ p ∈ q.primeFactors, (1 + (-(p : ℝ)⁻¹)) from Finset.prod_congr rfl fun _ _ ↦ by ring,
      Finset.prod_one_add]
    refine Finset.sum_bij (fun (w : ℕ) _ ↦ w.primeFactors) ?_ ?_ ?_ ?_
    · intro w hw
      have hrad_pf : (UniqueFactorizationMonoid.radical q).primeFactors = q.primeFactors := Nat.primeFactors_radical q
      rw [← hrad_pf]
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hw) (UniqueFactorizationMonoid.squarefree_radical (a := q)).ne_zero)
    · intro w₁ hw₁ w₂ hw₂ heq
      have hs1 := (UniqueFactorizationMonoid.squarefree_radical (a := q)).squarefree_of_dvd (Nat.dvd_of_mem_divisors hw₁)
      have hs2 := (UniqueFactorizationMonoid.squarefree_radical (a := q)).squarefree_of_dvd (Nat.dvd_of_mem_divisors hw₂)
      rw [← Nat.prod_primeFactors_of_squarefree hs1, ← Nat.prod_primeFactors_of_squarefree hs2, heq]
    · intro T hT
      have hT_sub := Finset.mem_powerset.mp hT
      have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hT_sub hp)
      let w := ∏ p ∈ T, p
      have hw_sq : Squarefree w := by
        have : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := fun S ↦ by
          induction S using Finset.induction_on with
          | empty => intro _; simp
          | @insert p S hpS ih =>
            intro hS; rw [Finset.prod_insert hpS]
            exact Nat.squarefree_mul_iff.mpr
              ⟨Nat.coprime_prod_right_iff.mpr fun r hr ↦
                (Nat.coprime_primes (hS p (Finset.mem_insert_self p S))
                  (hS r (Finset.mem_insert_of_mem hr))).mpr fun heq ↦ hpS (heq ▸ hr),
                (hS p (Finset.mem_insert_self p S)).squarefree,
                ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)⟩
        exact this T hT_prime
      refine ⟨w, Nat.mem_divisors.mpr ⟨by rw [Nat.radical_eq_prod_primeFactors]; exact Finset.prod_dvd_prod_of_subset _ _ id hT_sub,
        (UniqueFactorizationMonoid.squarefree_radical (a := q)).ne_zero⟩, ?_⟩
      ext p; simp only [Nat.mem_primeFactors, ne_eq, hw_sq.ne_zero, not_false_eq_true, and_true]
      constructor
      · rintro ⟨hp, hpd⟩
        rcases (Prime.dvd_finsetProd_iff hp.prime id).mp hpd with ⟨p', hp', hpp'⟩
        exact ((hT_prime p' hp').dvd_iff_eq hp.ne_one).mp hpp' ▸ hp'
      · intro hp; exact ⟨hT_prime p hp, Finset.dvd_prod_of_mem id hp⟩
    · intro w hw
      have hw_sq := (UniqueFactorizationMonoid.squarefree_radical (a := q)).squarefree_of_dvd (Nat.dvd_of_mem_divisors hw)
      have hmu_w : (μ w : ℝ) = (-1 : ℝ) ^ w.primeFactors.card := by
        have : μ w = (-1 : ℤ) ^ w.primeFactors.card := by
          rw [moebius_apply_of_squarefree_pf hw_sq]
        exact_mod_cast this
      have hw_cast : (w : ℝ) = ∏ p ∈ w.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hw_sq]
      rw [hmu_w, hw_cast, Finset.prod_neg, Finset.prod_inv_distrib]; ring
  -- Step 3: harmonic sum bounds `0 ≤ H_{⌊y⌋} - log y ≤ 1` for `y ≥ 1`
  have hharm : ∀ y : ℝ, 1 ≤ y →
      Real.log y ≤ ∑ t ∈ Finset.Icc 1 ⌊y⌋₊, (t : ℝ)⁻¹ ∧
      ∑ t ∈ Finset.Icc 1 ⌊y⌋₊, (t : ℝ)⁻¹ ≤ 1 + Real.log y := fun y hy ↦ by
    refine ⟨?_, sum_inv_le_log_real y hy⟩
    have hlt : y < ((⌊y⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one y
    exact (Real.log_le_log (by linarith) hlt.le).trans (log_add_one_le_sum_inv ⌊y⌋₊)
  -- Step 4: bound the difference for each `w ∣ UniqueFactorizationMonoid.radical q`
  have hsum_w_bound : ∀ w ∈ (UniqueFactorizationMonoid.radical q).divisors,
      |(∑ m ∈ Mset, ((m : ℝ) * (Nat.totient m : ℝ))⁻¹ *
          ∑ v ∈ m.divisors, (μ v : ℝ) *
            ∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹) -
        Real.log x| ≤ Real.log (q : ℝ) + 1 + K := fun w hw ↦ by
    have hw_pos : 0 < w := Nat.pos_of_mem_divisors hw
    have hw_le_q : w ≤ q := Nat.le_of_dvd (by omega)
      ((Nat.dvd_of_mem_divisors hw).trans UniqueFactorizationMonoid.radical_dvd_self)
    have h1M : 1 ∈ Mset := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩, squarefree_one, Nat.coprime_one_left q⟩
    rw [← Finset.add_sum_erase Mset _ h1M]
    have hm1_bound :
        |((1 : ℝ) * (Nat.totient 1 : ℝ))⁻¹ *
          ∑ v ∈ (1 : ℕ).divisors, (μ v : ℝ) *
            ∑ t ∈ Finset.Icc 1 ⌊x / ((w * 1 * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹ - Real.log x| ≤
        Real.log (q : ℝ) + 1 := by
      simp only [Nat.totient_one, mul_one, Nat.divisors_one,
        Finset.sum_singleton, ArithmeticFunction.moebius_apply_one, Int.cast_one]
      by_cases hwx : (w : ℝ) ≤ x
      · have hy : 1 ≤ x / (w : ℝ) := (one_le_div (by exact_mod_cast hw_pos)).mpr hwx
        obtain ⟨hlo, hhi⟩ := hharm (x / (w : ℝ)) hy
        rw [Real.log_div (by linarith) (by exact_mod_cast hw_pos.ne')] at hlo hhi
        have hlw : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg (by exact_mod_cast hw_pos)
        have hlw_q : Real.log (w : ℝ) ≤ Real.log (q : ℝ) :=
          Real.log_le_log (by exact_mod_cast hw_pos) (by exact_mod_cast hw_le_q)
        rw [abs_le]; constructor <;> linarith
      · push Not at hwx
        have hfl0 : ⌊x / (w : ℝ)⌋₊ = 0 :=
          Nat.floor_eq_zero.mpr ((div_lt_one (by exact_mod_cast hw_pos)).mpr hwx)
        rw [hfl0, show Finset.Icc 1 0 = ∅ from Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        simp only [Nat.cast_one, mul_one, inv_one, mul_zero, zero_sub, abs_neg,
          abs_of_nonneg (Real.log_nonneg hx)]
        have h1 := Real.log_le_log (by linarith) hwx.le
        have h2 := Real.log_le_log (by exact_mod_cast hw_pos : (0 : ℝ) < (w : ℝ)) (by exact_mod_cast hw_le_q : (w : ℝ) ≤ (q : ℝ))
        linarith
    have hterm_m : ∀ m ∈ Mset.erase 1,
        |((m : ℝ) * (Nat.totient m : ℝ))⁻¹ *
          ∑ v ∈ m.divisors, (μ v : ℝ) *
            ∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹| ≤
        (5 * (4 : ℝ) ^ (255 : ℕ)) / ((m : ℝ) * Real.sqrt (m : ℝ)) := fun m hm ↦ by
      have hmM := Finset.mem_of_mem_erase hm
      have hm1 : m ≠ 1 := Finset.ne_of_mem_erase hm
      have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1).1
      have hm_sq : Squarefree m := (Finset.mem_filter.mp hmM).2.1
      have hinner_m :
          |∑ v ∈ m.divisors, (μ v : ℝ) *
            ∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹| ≤
          (2 : ℝ) ^ ω m * (Real.log (m : ℝ) + 1) := by
        have hcard : (m.divisors.card : ℝ) = (2 : ℝ) ^ ω m := by
          have : m.divisors.card = 2 ^ ω m := by
            rw [Nat.card_divisors hm_pos.ne', ← card_primeFactors_eq_omega]
            calc ∏ p ∈ m.primeFactors, (m.factorization p + 1)
                = ∏ _p ∈ m.primeFactors, 2 := Finset.prod_congr rfl fun p hp ↦ by
                  have h1 : m.factorization p = 1 := by
                    have hle : m.factorization p ≤ 1 := by
                      by_contra hgt
                      have h2 : 2 ≤ m.factorization p := by omega
                      have hp2 : p * p ∣ m := by
                        rw [← sq]
                        exact (Nat.pow_dvd_pow p h2).trans
                          (Nat.ordProj_dvd m p)
                      exact (Nat.prime_of_mem_primeFactors hp).not_isUnit (hm_sq p hp2)
                    have hpos : 0 < m.factorization p :=
                      Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
                        hm_pos.ne' (Nat.dvd_of_mem_primeFactors hp)
                    omega
                  omega
              _ = 2 ^ m.primeFactors.card := by simp
          exact_mod_cast this
        by_cases hwm2 : ((w * m * m : ℕ) : ℝ) ≤ x
        · have hmu0 : ∑ v ∈ m.divisors, (μ v : ℝ) = 0 := by
            rw [mobius_indicator, ite_eq_right hm1]
          have hsub_eq :
              ∑ v ∈ m.divisors, (μ v : ℝ) *
                ∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹ =
              ∑ v ∈ m.divisors, (μ v : ℝ) *
                ((∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹) -
                  Real.log (x / ((w * m : ℕ) : ℝ))) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmu0, zero_mul, sub_zero]
          rw [hsub_eq]
          calc |∑ v ∈ m.divisors, _|
              ≤ ∑ v ∈ m.divisors, |(μ v : ℝ)| *
                  |(∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹) -
                    Real.log (x / ((w * m : ℕ) : ℝ))| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])
            _ ≤ ∑ _v ∈ m.divisors, (Real.log (m : ℝ) + 1) := Finset.sum_le_sum fun v hv ↦ by
                have hv_pos : 0 < v := Nat.pos_of_mem_divisors hv
                have hv_le : v ≤ m := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_divisors hv)
                have hy : 1 ≤ x / ((w * m * v : ℕ) : ℝ) := (one_le_div (by positivity)).mpr
                  ((by exact_mod_cast Nat.mul_le_mul_left (w * m) hv_le :
                    ((w * m * v : ℕ) : ℝ) ≤ ((w * m * m : ℕ) : ℝ)).trans hwm2)
                obtain ⟨hlo, hhi⟩ := hharm _ hy
                have hld : Real.log (x / ((w * m * v : ℕ) : ℝ)) =
                    Real.log (x / ((w * m : ℕ) : ℝ)) - Real.log (v : ℝ) := by
                  rw [show ((w * m * v : ℕ) : ℝ) = ((w * m : ℕ) : ℝ) * (v : ℝ) by push_cast; ring,
                    ← div_div, Real.log_div (by positivity) (by exact_mod_cast hv_pos.ne')]
                rw [hld] at hlo hhi
                have hlv0 : 0 ≤ Real.log (v : ℝ) := Real.log_nonneg (by exact_mod_cast hv_pos)
                have hlvm : Real.log (v : ℝ) ≤ Real.log (m : ℝ) :=
                  Real.log_le_log (by exact_mod_cast hv_pos) (by exact_mod_cast hv_le)
                have hmu_le : |(μ v : ℝ)| ≤ 1 := by
                  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := v)
                have habs : |(∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹) -
                    Real.log (x / ((w * m : ℕ) : ℝ))| ≤ Real.log (m : ℝ) + 1 := by
                  rw [abs_le]; constructor <;> linarith
                exact (mul_le_mul hmu_le habs (abs_nonneg _) (by positivity)).trans_eq (one_mul _)
            _ = (2 : ℝ) ^ ω m * (Real.log (m : ℝ) + 1) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard]
        · push Not at hwm2
          calc |∑ v ∈ m.divisors, _|
              ≤ ∑ v ∈ m.divisors, |(μ v : ℝ)| *
                  |∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun _ _ ↦ by rw [abs_mul])
            _ ≤ ∑ _v ∈ m.divisors, (Real.log (m : ℝ) + 1) := Finset.sum_le_sum fun v hv ↦ by
                have hv_pos : 0 < v := Nat.pos_of_mem_divisors hv
                have hmu_le : |(μ v : ℝ)| ≤ 1 := by
                  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := v)
                have hsum_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹ :=
                  Finset.sum_nonneg fun _ _ ↦ by positivity
                have hsum_le : ∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹ ≤
                    Real.log (m : ℝ) + 1 := by
                  by_cases hy : 1 ≤ x / ((w * m * v : ℕ) : ℝ)
                  · have hlt_m : x / ((w * m * v : ℕ) : ℝ) ≤ (m : ℝ) := by
                      rw [div_le_iff₀ (by positivity)]
                      calc x ≤ ((w * m * m : ℕ) : ℝ) := hwm2.le
                        _ = (m : ℝ) * ((w * m : ℕ) : ℝ) := by push_cast; ring
                        _ ≤ (m : ℝ) * ((w * m * v : ℕ) : ℝ) := by
                          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m); exact_mod_cast Nat.le_mul_of_pos_right (w * m) hv_pos
                    have := (hharm _ hy).2
                    have := Real.log_le_log (by linarith) hlt_m
                    linarith
                  · push Not at hy
                    rw [Nat.floor_eq_zero.mpr hy, show Finset.Icc 1 0 = ∅ from by simp,
                      Finset.sum_empty]
                    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos)]
                rw [abs_of_nonneg hsum_nn]
                exact (mul_le_mul hmu_le hsum_le hsum_nn (by positivity)).trans_eq (one_mul _)
            _ = (2 : ℝ) ^ ω m * (Real.log (m : ℝ) + 1) := by
                rw [Finset.sum_const, nsmul_eq_mul, hcard]
      have hphi_lb : (m : ℝ) / (2 : ℝ) ^ ω m ≤ (Nat.totient m : ℝ) := by
        have h := self_div_totient_le_two_pow_omega hm_sq
        have hpos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm_pos
        exact (div_le_iff₀ (by positivity)).mpr
          (by have := (div_le_iff₀ hpos).mp h; linarith)
      have h4 := four_pow_omega_le_const_mul_rpow m hm_pos
      have hlog := log_le_four_mul_sqrt_sqrt (show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm_pos)
      have h1_le_sq : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (m : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (Real.sqrt_nonneg _), one_pow,
          Real.le_sqrt (by norm_num) (by positivity), one_pow]
        exact_mod_cast hm_pos
      have hss_sq : Real.sqrt (Real.sqrt (m : ℝ)) * Real.sqrt (Real.sqrt (m : ℝ)) =
          Real.sqrt (m : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc ((m : ℝ) * (Nat.totient m : ℝ))⁻¹ * |∑ v ∈ m.divisors, _|
          ≤ ((m : ℝ) * ((m : ℝ) / (2 : ℝ) ^ ω m))⁻¹ * ((2 : ℝ) ^ ω m * (Real.log (m : ℝ) + 1)) := by
            gcongr
        _ = (4 : ℝ) ^ ω m * (Real.log (m : ℝ) + 1) / (m : ℝ) ^ 2 := by
            have h24 : (2 : ℝ) ^ ω m * (2 : ℝ) ^ ω m = (4 : ℝ) ^ ω m := by
              rw [← mul_pow]; norm_num
            have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
            have h20 : (2 : ℝ) ^ ω m ≠ 0 := by positivity
            rw [← h24]; field_simp [hm0, h20]
        _ ≤ ((4 : ℝ) ^ (255 : ℕ) * Real.sqrt (Real.sqrt (m : ℝ))) *
              (5 * Real.sqrt (Real.sqrt (m : ℝ))) / (m : ℝ) ^ 2 := by
            gcongr; linarith
        _ = (5 * (4 : ℝ) ^ (255 : ℕ)) * Real.sqrt (m : ℝ) / (m : ℝ) ^ 2 := by
            have hmul : Real.sqrt (Real.sqrt (m : ℝ)) * Real.sqrt (Real.sqrt (m : ℝ)) = Real.sqrt (m : ℝ) :=
              Real.mul_self_sqrt (Real.sqrt_nonneg _)
            calc ((4 : ℝ) ^ (255 : ℕ) * Real.sqrt (Real.sqrt (m : ℝ))) *
                    (5 * Real.sqrt (Real.sqrt (m : ℝ))) / (m : ℝ) ^ 2
                = (5 * (4 : ℝ) ^ (255 : ℕ)) *
                    (Real.sqrt (Real.sqrt (m : ℝ)) * Real.sqrt (Real.sqrt (m : ℝ))) / (m : ℝ) ^ 2 := by ring
              _ = _ := by rw [hmul]
        _ = (5 * (4 : ℝ) ^ (255 : ℕ)) / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
            have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
            have hsr0 : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hm_pos)).ne'
            have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
              Real.mul_self_sqrt (by positivity)
            field_simp [hm0, hsr0]; nlinarith
    have htail_m :
        |∑ m ∈ Mset.erase 1, ((m : ℝ) * (Nat.totient m : ℝ))⁻¹ *
          ∑ v ∈ m.divisors, (μ v : ℝ) *
            ∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹| ≤ K := by
      have hsub : Mset.erase 1 ⊆ Finset.Ioc 1 N := fun m hm ↦ by
        have hm1 := Finset.ne_of_mem_erase hm
        have hI := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
        exact Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Icc.mp hI).1; omega, (Finset.mem_Icc.mp hI).2⟩
      calc |∑ m ∈ Mset.erase 1, _|
          ≤ ∑ m ∈ Mset.erase 1, (5 * (4 : ℝ) ^ (255 : ℕ)) / ((m : ℝ) * Real.sqrt (m : ℝ)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_m)
        _ ≤ ∑ m ∈ Finset.Ioc 1 N, (5 * (4 : ℝ) ^ (255 : ℕ)) / ((m : ℝ) * Real.sqrt (m : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
        _ = (5 * (4 : ℝ) ^ (255 : ℕ)) *
              ∑ m ∈ Finset.Ioc 1 N, ((m : ℝ) * Real.sqrt (m : ℝ))⁻¹ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]
        _ ≤ (5 * (4 : ℝ) ^ (255 : ℕ)) * (2 / Real.sqrt (1 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have heq : Finset.Ioc 1 N = Finset.Icc 2 N := by
              ext m; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
            rw [heq]
            have h := sum_tail_inv_mul_sqrt_le (D := 1) (M := N) le_rfl
            have h' : ∑ m ∈ Finset.Icc 2 N, (Real.sqrt (m : ℝ))⁻¹ * (m : ℝ)⁻¹ ≤ 2 / Real.sqrt (1 : ℝ) := by
              simpa [show (1 + 1 : ℕ) = 2 from rfl] using h
            refine (Finset.sum_congr rfl fun m _ ↦ ?_).le.trans h'
            rw [mul_inv, mul_comm]
        _ ≤ K := by simp only [Real.sqrt_one, div_one, K]; linarith
    rw [show ∀ a b c : ℝ, (a + b) - c = (a - c) + b from fun _ _ _ ↦ by ring]
    exact (abs_add_le _ _).trans (by linarith)
  -- Step 5: combine over `w ∣ UniqueFactorizationMonoid.radical q`
  have hsum_inv_w : ∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, (w : ℝ)⁻¹ ≤ (q : ℝ) := by
    have hcard : ((UniqueFactorizationMonoid.radical q).divisors.card : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Finset.card_le_card (show (UniqueFactorizationMonoid.radical q).divisors ⊆ Finset.Icc 1 q from fun w hw ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hw,
          Nat.le_of_dvd (by omega) ((Nat.dvd_of_mem_divisors hw).trans UniqueFactorizationMonoid.radical_dvd_self)⟩)).trans
        (by simp)
    calc ∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, (w : ℝ)⁻¹
        ≤ ∑ _w ∈ (UniqueFactorizationMonoid.radical q).divisors, (1 : ℝ) := Finset.sum_le_sum fun w hw ↦
          inv_le_one_of_one_le₀ (by exact_mod_cast Nat.pos_of_mem_divisors hw)
      _ = ((UniqueFactorizationMonoid.radical q).divisors.card : ℝ) := by simp
      _ ≤ (q : ℝ) := hcard
  rw [hrew, ← hphi_q, Finset.sum_mul, ← Finset.sum_sub_distrib]
  calc |∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, _|
      ≤ ∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, |(μ w : ℝ) / (w : ℝ)| *
          |(∑ m ∈ Mset, ((m : ℝ) * (Nat.totient m : ℝ))⁻¹ *
              ∑ v ∈ m.divisors, (μ v : ℝ) *
                ∑ t ∈ Finset.Icc 1 ⌊x / ((w * m * v : ℕ) : ℝ)⌋₊, (t : ℝ)⁻¹) - Real.log x| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun w _ ↦ by rw [← mul_sub, abs_mul])
    _ ≤ ∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, (w : ℝ)⁻¹ * (Real.log (q : ℝ) + 1 + K) :=
        Finset.sum_le_sum fun w hw ↦ by
          have hmu_le : |(μ w : ℝ) / (w : ℝ)| ≤ (w : ℝ)⁻¹ := by
            rw [abs_div, abs_of_nonneg (a := (w : ℝ)) (Nat.cast_nonneg w), div_eq_mul_inv]
            exact (mul_le_mul_of_nonneg_right
              (by have := ArithmeticFunction.abs_moebius_le_one (n := w); exact_mod_cast this)
              (by positivity)).trans_eq (one_mul _)
          exact mul_le_mul hmu_le (hsum_w_bound w hw) (abs_nonneg _) (by positivity)
    _ = (∑ w ∈ (UniqueFactorizationMonoid.radical q).divisors, (w : ℝ)⁻¹) * (Real.log (q : ℝ) + 1 + K) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ C := mul_le_mul_of_nonneg_right hsum_inv_w (by positivity)

/-! ### 4. Prime-weighted second sum `S₂^{(m)}` main terms, diagonal approximation, and error bounds -/

/-- Second Maynard–Tao main term in coordinate `m` (with pairwise coprimality enforced and
`d₁ m = d₂ m = 1`). -/
@[expose] def maynardS2mMain (k : ℕ) (R : ℝ) (W N : ℕ) (lam : (Fin k → ℕ) → ℝ)
    (m : Fin k) : ℝ :=
  (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient W : ℝ) *
    ∑ d₁ ∈ maynardSupportFinset k R W, ∑ d₂ ∈ maynardSupportFinset k R W,
      if d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
        lam d₁ * lam d₂ / ∏ i ∈ Finset.univ.erase m, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ)
      else 0

/-- Second Maynard–Tao diagonal quadratic form in coordinate `m`, approximating `maynardS2mMain`:
`(π(Ioc N (2N)) / φ(W)) * ∑_{r ∈ S, r_m = 1} (y_r^{(m)})² / ∏_{i ≠ m} g₂(r_i)`. -/
@[expose] def maynardS2mDiag (k : ℕ) (R : ℝ) (W N : ℕ) (y : (Fin k → ℕ) → ℝ)
    (m : Fin k) : ℝ :=
  (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient W : ℝ) *
    ∑ r ∈ maynardSupportFinset k R W,
      if r m = 1 then
        (maynardYm k R W y m r) ^ 2 / ∏ i ∈ Finset.univ.erase m, g2 (r i)
      else 0

/-- Remainder bound between `maynardS2m` and `maynardS2mMain` in terms of `primeAPMaxErr`. -/
theorem abs_maynardS2m_sub_main_le {k D₀ : ℕ} {h : Fin k → ℕ} {R : ℝ} {v₀ : ℕ}
    (lam : (Fin k → ℕ) → ℝ) (N : ℕ) (m : Fin k)
    (hR0 : 0 ≤ R) (hRN : R < (N : ℝ))
    (hh_inj : Function.Injective h) (hh_le : ∀ i, h i ≤ D₀)
    (hv₀ : ∀ i, (v₀ + h i).Coprime (primorial D₀)) :
    let W := primorial D₀
    let S := maynardSupportFinset k R W
    |maynardS2m h R W v₀ lam N m - maynardS2mMain k R W N lam m| ≤
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
          |lam d₁ * lam d₂| *
            (primeAPMaxErr N (W * ∏ i ∈ Finset.univ.erase m, Nat.lcm (d₁ i) (d₂ i)) +
              2 * (h m : ℝ))
        else 0 := by
  intro W S
  let A := (Finset.Ioc N (2 * N)).filter fun n ↦ n % W = v₀ % W ∧ (n + h m).Prime
  have hW_pos : 0 < W := primorial_pos D₀
  have hS2_eq : maynardS2m h R W v₀ lam N m =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
          lam d₁ * lam d₂ * ((A.filter fun n ↦ ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i).card : ℝ)
        else 0 := by
    rw [maynardS2m, ← Finset.sum_filter, Finset.filter_filter]
    simp_rw [maynardWeight]
    calc ∑ n ∈ A, (∑ d ∈ S, if (∀ i, d i ∣ n + h i) then lam d else 0) ^ 2
        = ∑ n ∈ A, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            (if d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i) then
              lam d₁ * lam d₂ else 0) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hprime : (n + h m).Prime := (Finset.mem_filter.mp hn).2.2
          have hn_gt : N < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
          have hd1_m : ∀ d ∈ S, d m ∣ n + h m → d m = 1 := fun d hd hdm ↦ by
            have hle : d m ≤ ⌊R⌋₊ :=
              (Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ (mem_maynardSupportFinset_iff.mp hd).1 i)
                (Finset.dvd_prod_of_mem d (Finset.mem_univ m))).trans
                (mem_maynardSupportFinset_iff.mp hd).2.1
            have hlt : d m < n + h m := by
              have : (d m : ℝ) ≤ R := (Nat.cast_le.mpr hle).trans (Nat.floor_le hR0)
              have : (d m : ℝ) < (n + h m : ℝ) := by
                have : (N : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
                linarith [show (0 : ℝ) ≤ (h m : ℝ) by positivity]
              exact_mod_cast this
            exact (hprime.eq_one_or_self_of_dvd (d m) hdm).resolve_right (by omega)
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
          by_cases h1 : ∀ i, d₁ i ∣ n + h i <;> by_cases h2 : ∀ i, d₂ i ∣ n + h i
          · have h1m := hd1_m d₁ hd₁ (h1 m)
            have h2m := hd1_m d₂ hd₂ (h2 m)
            have hlcm : ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i := fun i ↦ Nat.lcm_dvd (h1 i) (h2 i)
            rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1m, h2m, hlcm⟩]
          · have hnlcm : ¬∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i := fun hl ↦
              h2 fun i ↦ (Nat.dvd_lcm_right _ _).trans (hl i)
            rw [ite_eq_right h2, mul_zero, ite_eq_right (by tauto)]
          · have hnlcm : ¬∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i := fun hl ↦
              h1 fun i ↦ (Nat.dvd_lcm_left _ _).trans (hl i)
            rw [ite_eq_right h1, zero_mul, ite_eq_right (by tauto)]
          · have hnlcm : ¬∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i := fun hl ↦
              h1 fun i ↦ (Nat.dvd_lcm_left _ _).trans (hl i)
            rw [ite_eq_right h1, zero_mul, ite_eq_right (by tauto)]
      _ = ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ n ∈ A,
            (if d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i) then
              lam d₁ * lam d₂ else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ by
          by_cases hcond : d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j))
          · rw [ite_eq_left hcond]
            have hcongr :
                ∑ n ∈ A, (if d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i) then
                  lam d₁ * lam d₂ else 0) =
                ∑ n ∈ A.filter (fun n ↦ ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i), lam d₁ * lam d₂ := by
              rw [Finset.sum_filter (s := A)]
              refine Finset.sum_congr rfl fun n _ ↦ ?_; by_cases hl : ∀ i, Nat.lcm (d₁ i) (d₂ i) ∣ n + h i <;> simp [hcond.1, hcond.2.1, hl]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_comm]
          · rw [ite_eq_right hcond]
            refine Finset.sum_eq_zero fun n _ ↦ ?_
            rw [ite_eq_right]; rintro ⟨h1m, h2m, hlcm⟩
            exact hcond ⟨h1m, h2m, fun i j hij ↦ coprime_of_dvd_shift_coprime_primorial rfl hh_inj hh_le
              (coprime_W_coord_of_mem_maynardSupport hd₁) (coprime_W_coord_of_mem_maynardSupport hd₂)
              (fun l ↦ (Nat.dvd_lcm_left _ _).trans (hlcm l))
              (fun l ↦ (Nat.dvd_lcm_right _ _).trans (hlcm l)) hij⟩
  rw [hS2_eq, maynardS2mMain, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ hd₁ ↦ by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ hd₂ ↦ ?_)
        by_cases h12 : d₁ m = 1 ∧ d₂ m = 1
        · by_cases hcop : ∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)
          · rw [ite_eq_left ⟨h12.1, h12.2, hcop⟩, ite_eq_left ⟨h12.1, h12.2, hcop⟩, ite_eq_left ⟨h12.1, h12.2, hcop⟩]
            let l : Fin k → ℕ := fun i ↦ Nat.lcm (d₁ i) (d₂ i)
            let q' := ∏ i ∈ Finset.univ.erase m, l i
            let q := W * q'
            have hl_pos : ∀ i, 0 < l i := fun i ↦
              Nat.lcm_pos ((mem_maynardSupportFinset_iff.mp hd₁).1 i)
                ((mem_maynardSupportFinset_iff.mp hd₂).1 i)
            have hl_m : l m = 1 := by simp [l, h12.1, h12.2]
            have hq'_eq : ∏ i : Fin k, l i = q' := by
              rw [← Finset.prod_erase_mul Finset.univ l (Finset.mem_univ m), hl_m, mul_one]
            have hl_cop : ∀ i j : Fin k, i ≠ j → (l i).Coprime (l j) := fun i j hij ↦ by
              have h11 := coprime_coords_of_mem_maynardSupport hd₁ hij
              have h22 := coprime_coords_of_mem_maynardSupport hd₂ hij
              have h12' := hcop i j hij
              have h21' := (hcop j i hij.symm).symm
              exact ((h11.mul_right h12').mul_left (h21'.mul_right h22)).coprime_dvd_left
                (Nat.lcm_dvd_mul _ _) |>.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
            have hW_cop_l : ∀ i, W.Coprime (l i) := fun i ↦
              (((coprime_W_coord_of_mem_maynardSupport hd₁ i).symm).mul_right
                ((coprime_W_coord_of_mem_maynardSupport hd₂ i).symm)).coprime_dvd_right
                (Nat.lcm_dvd_mul _ _)
            obtain ⟨a, haW, ha_l, ha_iff⟩ := exists_crt_system hl_pos hW_pos hl_cop hW_cop_l v₀ h
            have hq_pos : 0 < q := mul_pos hW_pos (Finset.prod_pos fun i _ ↦ hl_pos i)
            have hphi_q : Nat.totient q = Nat.totient W * ∏ i ∈ Finset.univ.erase m, Nat.totient (l i) := by
              have hcop_Wq' : W.Coprime q' := Nat.coprime_prod_right_iff.mpr fun i _ ↦ hW_cop_l i
              rw [Nat.totient_mul hcop_Wq']
              congr 1
              have hmul : ∀ T : Finset (Fin k),
                  Nat.totient (∏ i ∈ T, l i) = ∏ i ∈ T, Nat.totient (l i) := fun T ↦ by
                induction T using Finset.induction_on with
                | empty => simp
                | @insert i T hiT ih =>
                  rw [Finset.prod_insert hiT, Finset.prod_insert hiT,
                    Nat.totient_mul (Nat.coprime_prod_right_iff.mpr fun j hj ↦
                      hl_cop i j fun heq ↦ hiT (heq ▸ hj)), ih]
              exact hmul _
            have hcop_ahm : (a + h m).Coprime q := by
              rw [Nat.coprime_iff_gcd_eq_one]
              by_contra hne
              obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
              have hp_a : p ∣ a + h m := hpg.trans (Nat.gcd_dvd_left _ _)
              have hp_q : p ∣ q := hpg.trans (Nat.gcd_dvd_right _ _)
              rcases hp.dvd_mul.mp hp_q with hpW | hpq'
              · have hmod : (a + h m) % W = (v₀ + h m) % W := by
                  rw [Nat.add_mod, haW, ← Nat.add_mod]
                have hp_v : p ∣ v₀ + h m :=
                  Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_mod_of_dvd (v₀ + h m) hpW, ← hmod, Nat.mod_mod_of_dvd (a + h m) hpW]; exact Nat.mod_eq_zero_of_dvd hp_a)
                exact hp.not_dvd_one ((hv₀ m).gcd_eq_one ▸ Nat.dvd_gcd hp_v hpW)
              · rcases (Prime.dvd_finsetProd_iff hp.prime l).mp hpq' with ⟨i, hi, hp_li⟩
                have him : i ≠ m := (Finset.mem_erase.mp hi).1
                have hp_ai : p ∣ a + h i := hp_li.trans (Nat.dvd_of_mod_eq_zero (ha_l i))
                have hgt : D₀ < p := gt_of_prime_dvd_coprime_primorial (hW_cop_l i).symm hp hp_li
                have hne_h : h i ≠ h m := fun heq ↦ him (hh_inj heq)
                by_cases hle : h i ≤ h m
                · have hd : p ∣ h m - h i := (Nat.dvd_add_right hp_ai).mp
                    (by rwa [show a + h i + (h m - h i) = a + h m by omega])
                  have := Nat.le_of_dvd (by omega) hd; have := hh_le m; omega
                · have hd : p ∣ h i - h m := (Nat.dvd_add_right hp_a).mp
                    (by rwa [show a + h m + (h i - h m) = a + h i by omega])
                  have := Nat.le_of_dvd (by omega) hd; have := hh_le i; omega
            have hcard_eq : (A.filter fun n ↦ ∀ i, l i ∣ n + h i).card =
                ((Finset.Ioc N (2 * N)).filter fun n ↦ n % q = a % q ∧ (n + h m).Prime).card := by
              have ha_iff' : ∀ n : ℕ, (n % W = v₀ % W ∧ ∀ i, l i ∣ n + h i) ↔ n % q = a % q :=
                fun n ↦ by simpa only [hq'_eq] using ha_iff n
              congr 1; ext n; simp only [A, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hI, hWmod, hpr⟩, hl⟩
                exact ⟨hI, (ha_iff' n).mp ⟨hWmod, hl⟩, hpr⟩
              · rintro ⟨hI, hqmod, hpr⟩
                obtain ⟨hWmod, hl⟩ := (ha_iff' n).mpr hqmod
                exact ⟨⟨hI, hWmod, hpr⟩, hl⟩
            have hshift_diff :
                |(((Finset.Ioc N (2 * N)).filter fun n ↦ n % q = a % q ∧ (n + h m).Prime).card : ℝ) -
                  ((TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass ((a + h m : ℕ) : ZMod q) (2 * N) : ℝ) -
                    (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass ((a + h m : ℕ) : ZMod q) N : ℝ))| ≤
                  2 * (h m : ℝ) := by
              let P1 := (Finset.Ioc (N + h m) (2 * N + h m)).filter fun p ↦ p % q = (a + h m) % q ∧ p.Prime
              let P2 := (Finset.Ioc N (2 * N)).filter fun p ↦ p % q = (a + h m) % q ∧ p.Prime
              have hP1 : P1.card = ((Finset.Ioc N (2 * N)).filter fun n ↦ n % q = a % q ∧ (n + h m).Prime).card := by
                refine Finset.card_bij (fun p _ ↦ p - h m) ?_ ?_ ?_
                · intro p hp
                  rcases Finset.mem_filter.mp hp with ⟨hI, hmod, hpr⟩
                  rcases Finset.mem_Ioc.mp hI with ⟨hl, hr⟩
                  have hsub : p - h m + h m = p := by omega
                  have hmod' : (p - h m) % q = a % q := by
                    have h1 : (p - h m + h m) % q = (a + h m) % q := by rw [hsub, hmod]
                    have := congrArg (fun x ↦ (x + (q - h m % q)) % q) h1
                    have hcancel : ∀ u : ℕ, ((u + h m) % q + (q - h m % q)) % q = u % q := fun u ↦ by
                      rw [Nat.mod_add_mod, add_assoc, show h m + (q - h m % q) = (h m / q + 1) * q by
                        have hd := Nat.div_add_mod (h m) q
                        have hlt := Nat.mod_lt (h m) hq_pos
                        zify [hlt.le]; linarith,
                        Nat.add_mul_mod_self_right]
                    simpa [hcancel] using this
                  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hmod', by rwa [hsub]⟩
                · intro p₁ hp₁ p₂ hp₂ heq
                  have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₁).1).1
                  have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp₂).1).1
                  omega
                · intro n hn
                  rcases Finset.mem_filter.mp hn with ⟨hI, hmod, hpr⟩
                  rcases Finset.mem_Ioc.mp hI with ⟨hl, hr⟩
                  refine ⟨n + h m, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
                    by rw [Nat.add_mod, hmod, ← Nat.add_mod], hpr⟩, Nat.add_sub_cancel n (h m)⟩
              have hP2 : (P2.card : ℝ) =
                  (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass ((a + h m : ℕ) : ZMod q) (2 * N) : ℝ) -
                    (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass ((a + h m : ℕ) : ZMod q) N : ℝ) := by
                rw [primeCountingResidueClass_sub_eq_card_Ioc]
                congr 2; ext p; simp [P2, and_comm]
              rw [← hP1, ← hP2]
              have h1 : P1.card ≤ P2.card + h m := by
                calc P1.card ≤ (P1 ∩ P2).card + (P1 \ P2).card := by
                      rw [Finset.card_inter_add_card_sdiff]
                  _ ≤ P2.card + (Finset.Ioc (2 * N) (2 * N + h m)).card := Nat.add_le_add
                      (Finset.card_le_card Finset.inter_subset_right)
                      (Finset.card_le_card fun p hp ↦ by
                        rcases Finset.mem_sdiff.mp hp with ⟨hp1, hnp2⟩
                        rcases Finset.mem_filter.mp hp1 with ⟨hI1, hmod, hpr⟩
                        rcases Finset.mem_Ioc.mp hI1 with ⟨hl, hr⟩
                        have hgt : 2 * N < p := by
                          by_contra hle; exact hnp2 (Finset.mem_filter.mpr
                            ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hmod, hpr⟩)
                        exact Finset.mem_Ioc.mpr ⟨hgt, hr⟩)
                  _ = P2.card + h m := by simp
              have h2 : P2.card ≤ P1.card + h m := by
                calc P2.card ≤ (P2 ∩ P1).card + (P2 \ P1).card := by
                      rw [Finset.card_inter_add_card_sdiff]
                  _ ≤ P1.card + (Finset.Ioc N (N + h m)).card := Nat.add_le_add
                      (Finset.card_le_card Finset.inter_subset_right)
                      (Finset.card_le_card fun p hp ↦ by
                        rcases Finset.mem_sdiff.mp hp with ⟨hp2, hnp1⟩
                        rcases Finset.mem_filter.mp hp2 with ⟨hI2, hmod, hpr⟩
                        rcases Finset.mem_Ioc.mp hI2 with ⟨hl, hr⟩
                        have hle : p ≤ N + h m := by
                          by_contra hgt; exact hnp1 (Finset.mem_filter.mpr
                            ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hmod, hpr⟩)
                        exact Finset.mem_Ioc.mpr ⟨hl, hle⟩)
                  _ = P1.card + h m := by simp
              have h1R : (P1.card : ℝ) ≤ (P2.card : ℝ) + (h m : ℝ) := by exact_mod_cast h1
              have h2R : (P2.card : ℝ) ≤ (P1.card : ℝ) + (h m : ℝ) := by exact_mod_cast h2
              rw [abs_le]; constructor <;> linarith
            have herr_ap :
                |((TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass ((a + h m : ℕ) : ZMod q) (2 * N) : ℝ) -
                    (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass ((a + h m : ℕ) : ZMod q) N : ℝ)) -
                  (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)| ≤
                primeAPMaxErr N q := by
              rw [primeAPMaxErr, dite_eq_left hq_pos]
              have hsup := Finset.le_sup'
                (s := (Finset.range q).filter fun r : ℕ ↦ r.Coprime q)
                (f := fun r : ℕ ↦
                  |((TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass (r : ZMod q) (2 * N) : ℝ) -
                      (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass (r : ZMod q) N : ℝ)) -
                    (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)|)
                (b := (a + h m) % q)
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt (a + h m) hq_pos),
                  by rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]; exact hcop_ahm.gcd_eq_one⟩)
              simpa only [ZMod.natCast_mod] using hsup
            have hmain_rew :
                (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient W : ℝ) *
                  (lam d₁ * lam d₂ / ∏ i ∈ Finset.univ.erase m, (Nat.totient (l i) : ℝ)) =
                lam d₁ * lam d₂ *
                  ((((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)) := by
              rw [hphi_q, Nat.cast_mul, Nat.cast_prod]; ring
            rw [hcard_eq, show (∏ i ∈ Finset.univ.erase m, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ)) =
              ∏ i ∈ Finset.univ.erase m, (Nat.totient (l i) : ℝ) from rfl, hmain_rew, ← mul_sub, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (by
                calc |((Finset.Ioc N (2 * N)).filter fun n ↦ n % q = a % q ∧ (n + h m).Prime).card -
                        (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)|
                    ≤ |(((Finset.Ioc N (2 * N)).filter fun n ↦ n % q = a % q ∧ (n + h m).Prime).card : ℝ) -
                        ((TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass ((a + h m : ℕ) : ZMod q) (2 * N) : ℝ) -
                          (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass ((a + h m : ℕ) : ZMod q) N : ℝ))| +
                      |((TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass ((a + h m : ℕ) : ZMod q) (2 * N) : ℝ) -
                          (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass ((a + h m : ℕ) : ZMod q) N : ℝ)) -
                        (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)| := by
                      set pc := (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass ((a + h m : ℕ) : ZMod q) (2 * N) : ℝ) -
                        (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass ((a + h m : ℕ) : ZMod q) N : ℝ)
                      simpa [sub_add_sub_cancel] using abs_add_le (_ - pc) (pc - _)
                  _ ≤ primeAPMaxErr N q + 2 * (h m : ℝ) := by linarith)
              (abs_nonneg _)
          · rw [ite_eq_right (by tauto), ite_eq_right (by tauto), ite_eq_right (by tauto), mul_zero, sub_self, abs_zero]
        · simp only [show ¬(d₁ m = 1 ∧ d₂ m = 1 ∧ ∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) from fun hh ↦ h12 ⟨hh.1, hh.2.1⟩, ↓reduceIte, mul_zero, sub_self, abs_zero, le_rfl])


private lemma omega_prod_eq_sum_of_pairwise_coprime {ι : Type*} (T : Finset ι) (f : ι → ℕ)
    (hpos : ∀ i ∈ T, 0 < f i) (hcop : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (f i).Coprime (f j)) :
    ω (∏ i ∈ T, f i) = ∑ i ∈ T, ω (f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a S haS ih =>
    have hpa : 0 < f a := hpos a (Finset.mem_insert_self a S)
    have hps : 0 < ∏ i ∈ S, f i := Finset.prod_pos fun i hi ↦ hpos i (Finset.mem_insert_of_mem hi)
    have hc : (f a).Coprime (∏ i ∈ S, f i) :=
      Nat.coprime_prod_right_iff.mpr fun i hi ↦
        hcop a (Finset.mem_insert_self a S) i (Finset.mem_insert_of_mem hi) fun heq ↦ haS (heq ▸ hi)
    rw [Finset.prod_insert haS, Finset.sum_insert haS,
      ← card_primeFactors_eq_omega, ← card_primeFactors_eq_omega,
      Nat.primeFactors_mul hpa.ne' hps.ne',
      Finset.card_union_of_disjoint (by
        refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
        have hpr := Nat.prime_of_mem_primeFactors hp1
        exact hpr.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd
          (Nat.dvd_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp2))),
      card_primeFactors_eq_omega, card_primeFactors_eq_omega,
      ih (fun i hi ↦ hpos i (Finset.mem_insert_of_mem hi))
         (fun i hi j hj hij ↦ hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

private lemma primeAPMaxErr_nonneg (N q : ℕ) (hq : 0 < q) : 0 ≤ primeAPMaxErr N q := by
  rw [primeAPMaxErr, dite_eq_left hq]
  exact (abs_nonneg _).trans (Finset.le_sup' (s := (Finset.range q).filter fun a ↦ a.Coprime q)
    (f := fun a : ℕ ↦
      |((TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass (a : ZMod q) (2 * N) : ℝ) -
          (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass (a : ZMod q) N : ℝ)) -
        (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)|)
    (b := 1 % q)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt 1 hq),
      by by_cases hq1 : q = 1
         · subst hq1; simp
         · rw [Nat.mod_eq_of_lt (by omega : 1 < q)]; simp⟩))

private lemma abs_maynardLambda_le {k : ℕ} {R : ℝ} {W : ℕ} (y : (Fin k → ℕ) → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hy : ∀ r ∈ maynardSupportFinset k R W, |y r| ≤ M)
    (d : Fin k → ℕ) :
    let Sφ := ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r ↦ Squarefree r ∧ r.Coprime W),
      (Nat.totient r : ℝ)⁻¹
    |maynardLambda k R W y d| ≤ M * Sφ ^ k * (2 : ℝ) ^ ω (∏ i : Fin k, d i) := by
  intro Sφ
  let S := maynardSupportFinset k R W
  let T := (Finset.Icc 1 ⌊R⌋₊).filter (fun r ↦ Squarefree r ∧ r.Coprime W)
  rw [maynardLambda]
  by_cases hd : d ∈ S
  · rw [ite_eq_left hd, abs_mul]
    have hpref : |∏ i : Fin k, (μ (d i) : ℝ) * (d i : ℝ)| ≤ ∏ i : Fin k, (d i : ℝ) := by
      rw [Finset.abs_prod]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (a := (d i : ℝ)) (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_right
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d i))
        (by positivity)).trans_eq (one_mul _)
    have hsum :
        |∑ r ∈ S, if (∀ i, d i ∣ r i) then y r / ∏ i : Fin k, (Nat.totient (r i) : ℝ) else 0| ≤
        M * Sφ ^ k / ∏ i : Fin k, (Nat.totient (d i) : ℝ) := by
      have hinj :
          ∑ r ∈ S.filter (fun r ↦ ∀ i, d i ∣ r i),
            ∏ i : Fin k, (Nat.totient (r i / d i) : ℝ)⁻¹ ≤
          ∑ s ∈ Fintype.piFinset (fun _ : Fin k ↦ T),
            ∏ i : Fin k, (Nat.totient (s i) : ℝ)⁻¹ := by
        let φ : (Fin k → ℕ) → (Fin k → ℕ) := fun r i ↦ r i / d i
        have hmaps : ∀ r ∈ S.filter (fun r ↦ ∀ i, d i ∣ r i),
            φ r ∈ Fintype.piFinset (fun _ : Fin k ↦ T) := fun r hr ↦ by
          rcases Finset.mem_filter.mp hr with ⟨hrS, hdvd⟩
          refine Fintype.mem_piFinset.mpr fun i ↦ ?_
          have hr_pos : 0 < r i := (mem_maynardSupportFinset_iff.mp hrS).1 i
          have hd_pos : 0 < d i := (mem_maynardSupportFinset_iff.mp hd).1 i
          have hs_dvd : r i / d i ∣ r i := Nat.div_dvd_of_dvd (hdvd i)
          have hr_le : r i ≤ ⌊R⌋₊ :=
            (Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ (mem_maynardSupportFinset_iff.mp hrS).1 j)
              (Finset.dvd_prod_of_mem r (Finset.mem_univ i))).trans
              (mem_maynardSupportFinset_iff.mp hrS).2.1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr_pos (hdvd i)) hd_pos,
              (Nat.div_le_self _ _).trans hr_le⟩,
              (squarefree_coord_of_mem_maynardSupport hrS i).squarefree_of_dvd hs_dvd,
              (coprime_W_coord_of_mem_maynardSupport hrS i).coprime_dvd_left hs_dvd⟩
        have hinjOn : Set.InjOn φ (S.filter (fun r ↦ ∀ i, d i ∣ r i)) := fun r₁ hr₁ r₂ hr₂ heq ↦ by
          funext i
          have h1 := Nat.mul_div_cancel' ((Finset.mem_filter.mp hr₁).2 i)
          have h2 := Nat.mul_div_cancel' ((Finset.mem_filter.mp hr₂).2 i)
          have hq := congrFun heq i
          dsimp only [φ] at hq; rw [← h1, ← h2, hq]
        rw [← Finset.sum_image (f := fun s : Fin k → ℕ ↦ ∏ i : Fin k, (Nat.totient (s i) : ℝ)⁻¹) hinjOn]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun s hs ↦ by rcases Finset.mem_image.mp hs with ⟨r, hr, rfl⟩; exact hmaps r hr)
          (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      calc |∑ r ∈ S, _|
          ≤ ∑ r ∈ S, if (∀ i, d i ∣ r i) then
              M / ∏ i : Fin k, (Nat.totient (r i) : ℝ) else 0 :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr ↦ by
              split_ifs
              · rw [abs_div, abs_of_nonneg (a := ∏ i : Fin k, (Nat.totient (r i) : ℝ)) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
                exact div_le_div_of_nonneg_right (hy r hr) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
              · simp)
        _ = ∑ r ∈ S.filter (fun r ↦ ∀ i, d i ∣ r i), M / ∏ i : Fin k, (Nat.totient (r i) : ℝ) := by
            rw [Finset.sum_filter]
        _ = (M / ∏ i : Fin k, (Nat.totient (d i) : ℝ)) *
              ∑ r ∈ S.filter (fun r ↦ ∀ i, d i ∣ r i),
                ∏ i : Fin k, (Nat.totient (r i / d i) : ℝ)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            rcases Finset.mem_filter.mp hr with ⟨hrS, hdvd⟩
            have hphi_eq : ∏ i : Fin k, (Nat.totient (r i) : ℝ) =
                (∏ i : Fin k, (Nat.totient (d i) : ℝ)) *
                  ∏ i : Fin k, (Nat.totient (r i / d i) : ℝ) := by
              rw [← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              have hmul_eq : r i = d i * (r i / d i) := (Nat.mul_div_cancel' (hdvd i)).symm
              have hsq := squarefree_coord_of_mem_maynardSupport hrS i
              rw [hmul_eq] at hsq
              have hcop := (Nat.squarefree_mul_iff.mp hsq).1
              have hnat : Nat.totient (r i) = Nat.totient (d i) * Nat.totient (r i / d i) := by
                conv_lhs => rw [hmul_eq]
                rw [Nat.totient_mul hcop]
              exact_mod_cast hnat
            rw [hphi_eq, Finset.prod_inv_distrib]; ring
        _ ≤ (M / ∏ i : Fin k, (Nat.totient (d i) : ℝ)) *
              ∑ s ∈ Fintype.piFinset (fun _ : Fin k ↦ T),
                ∏ i : Fin k, (Nat.totient (s i) : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hinj
              (div_nonneg hM (Finset.prod_nonneg fun _ _ ↦ by positivity))
        _ = M * Sφ ^ k / ∏ i : Fin k, (Nat.totient (d i) : ℝ) := by
            have hprod : ∑ s ∈ Fintype.piFinset (fun _ : Fin k ↦ T),
                ∏ i : Fin k, (Nat.totient (s i) : ℝ)⁻¹ = Sφ ^ k := by
              rw [← Finset.prod_univ_sum (t := fun _ : Fin k ↦ T) (f := fun _ s ↦ (Nat.totient s : ℝ)⁻¹)]
              simp [Sφ, T]
            rw [hprod]; ring
    have hratio : (∏ i : Fin k, (d i : ℝ)) / (∏ i : Fin k, (Nat.totient (d i) : ℝ)) ≤
        (2 : ℝ) ^ ω (∏ i : Fin k, d i) := by
      rw [omega_prod_eq_sum_of_pairwise_coprime Finset.univ d
          (fun i _ ↦ (mem_maynardSupportFinset_iff.mp hd).1 i)
          (fun i _ j _ hij ↦ coprime_coords_of_mem_maynardSupport hd hij),
        ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_div_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) fun i _ ↦
        self_div_totient_le_two_pow_omega (squarefree_coord_of_mem_maynardSupport hd i)
    calc |∏ i : Fin k, (μ (d i) : ℝ) * (d i : ℝ)| * |∑ r ∈ S, _|
        ≤ (∏ i : Fin k, (d i : ℝ)) * (M * Sφ ^ k / ∏ i : Fin k, (Nat.totient (d i) : ℝ)) :=
          mul_le_mul hpref hsum (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ = M * Sφ ^ k * ((∏ i : Fin k, (d i : ℝ)) / ∏ i : Fin k, (Nat.totient (d i) : ℝ)) := by ring
      _ ≤ M * Sφ ^ k * (2 : ℝ) ^ ω (∏ i : Fin k, d i) :=
          mul_le_mul_of_nonneg_left hratio
            (mul_nonneg hM (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) k))
  · rw [ite_eq_right hd, abs_zero]; positivity

private lemma primeAPMaxErr_le_four_mul_div_totient {N q : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N) :
    primeAPMaxErr N q ≤ 4 * (N : ℝ) / (Nat.totient q : ℝ) := by
  rw [primeAPMaxErr, dite_eq_left (by omega : 0 < q)]
  refine Finset.sup'_le _ _ fun a _ ↦ ?_
  have h1 :
      (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass (a : ZMod q) (2 * N) : ℝ) -
          (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass (a : ZMod q) N : ℝ) ≤
        (N : ℝ) / (q : ℝ) + 1 := by
    rw [primeCountingResidueClass_sub_eq_card_Ioc]
    have hle : (((Finset.Ioc N (2 * N)).filter fun p ↦ p.Prime ∧ p % q = a % q).card : ℝ) ≤
        (((Finset.Ioc N (2 * N)).filter fun n ↦ n % q = a % q).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (s := (Finset.Ioc N (2 * N)).filter fun p ↦ p.Prime ∧ p % q = a % q)
        (fun p hp ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.2⟩)
    linarith [(abs_le.mp (card_ap_Ioc_sub_le N q a (by omega))).2]
  have h2 : (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) ≤ (N : ℝ) := by
    have : ((Finset.Ioc N (2 * N)).filter Nat.Prime).card ≤ N :=
      (Finset.card_filter_le _ _).trans (by simp [two_mul])
    exact_mod_cast this
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hphi_le : (Nat.totient q : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have h1q : (1 : ℝ) ≤ (N : ℝ) / (q : ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hqN)
  have hnn1 :
      0 ≤ (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass (a : ZMod q) (2 * N) : ℝ) -
        (TruthMines.Core.NumberTheory.Arith.Prime.primeCountingResidueClass (a : ZMod q) N : ℝ) := by
    rw [primeCountingResidueClass_sub_eq_card_Ioc]; positivity
  have hnn2 : 0 ≤ (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ) := by
    positivity
  have hq_to_phi : (N : ℝ) / (q : ℝ) ≤ (N : ℝ) / (Nat.totient q : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hphi_pos hphi_le
  have hpi_le : (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ) ≤
      (N : ℝ) / (Nat.totient q : ℝ) := div_le_div_of_nonneg_right h2 hphi_pos.le
  have h1phi : (1 : ℝ) ≤ (N : ℝ) / (Nat.totient q : ℝ) := h1q.trans hq_to_phi
  rw [show 4 * (N : ℝ) / (Nat.totient q : ℝ) = 4 * ((N : ℝ) / (Nat.totient q : ℝ)) by ring, abs_le]
  constructor <;> linarith

private lemma card_maynard_lcm_fiber_le {k : ℕ} {R : ℝ} {W : ℕ} (m : Fin k) {q' : ℕ}
    (hq' : Squarefree q') :
    (((maynardSupportFinset k R W ×ˢ maynardSupportFinset k R W).filter fun p ↦
        p.1 m = 1 ∧ p.2 m = 1 ∧
        (∀ i j : Fin k, i ≠ j → (p.1 i).Coprime (p.2 j)) ∧
        (∏ i ∈ Finset.univ.erase m, Nat.lcm (p.1 i) (p.2 i)) = q').card) ≤
      (3 * k) ^ ω q' := by
  let S := maynardSupportFinset k R W
  let Lset := (Fintype.piFinset fun _ : Fin k ↦ q'.divisors).filter fun l ↦
    l m = 1 ∧ (∏ i : Fin k, l i) = q' ∧ (∀ i j : Fin k, i ≠ j → (l i).Coprime (l j))
  have hLcard : Lset.card ≤ k ^ ω q' := by
    let φ : (Fin k → ℕ) → (q'.primeFactors → Fin k) := fun l p ↦
      if h : ∃ i : Fin k, p.val ∣ l i then h.choose else m
    have hinj : Set.InjOn φ Lset := fun l₁ hl₁ l₂ hl₂ heq ↦ by
      rcases Finset.mem_filter.mp hl₁ with ⟨_, _, hp1, hc1⟩
      rcases Finset.mem_filter.mp hl₂ with ⟨_, _, hp2, hc2⟩
      funext i
      have hs1 : Squarefree (l₁ i) := hq'.squarefree_of_dvd (hp1 ▸ Finset.dvd_prod_of_mem l₁ (Finset.mem_univ i))
      have hs2 : Squarefree (l₂ i) := hq'.squarefree_of_dvd (hp2 ▸ Finset.dvd_prod_of_mem l₂ (Finset.mem_univ i))
      have hpf : (l₁ i).primeFactors = (l₂ i).primeFactors := by
        ext p
        constructor
        · intro hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpd1 : p ∣ l₁ i := Nat.dvd_of_mem_primeFactors hp
          have hpq : p ∈ q'.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpp, (hp1 ▸ hpd1.trans (Finset.dvd_prod_of_mem l₁ (Finset.mem_univ i))), hq'.ne_zero⟩
          have hex1 : ∃ j : Fin k, p ∣ l₁ j := ⟨i, hpd1⟩
          have hch1 : φ l₁ ⟨p, hpq⟩ = i := by
            simp only [φ, dite_eq_left hex1]
            by_contra hne
            exact hpp.not_dvd_one ((hc1 _ _ hne).gcd_eq_one ▸ Nat.dvd_gcd hex1.choose_spec hpd1)
          have hpdq : p ∣ ∏ j : Fin k, l₂ j := hp2.symm ▸ Nat.dvd_of_mem_primeFactors hpq
          obtain ⟨j, _, hpdj⟩ := (Prime.dvd_finsetProd_iff hpp.prime l₂).mp hpdq
          have hex2 : ∃ j' : Fin k, p ∣ l₂ j' := ⟨j, hpdj⟩
          have hch2 : φ l₂ ⟨p, hpq⟩ = j := by
            simp only [φ, dite_eq_left hex2]
            by_contra hne
            exact hpp.not_dvd_one ((hc2 _ _ hne).gcd_eq_one ▸ Nat.dvd_gcd hex2.choose_spec hpdj)
          have hij : i = j := by rw [← hch1, heq, hch2]
          exact Nat.mem_primeFactors.mpr ⟨hpp, hij ▸ hpdj, hs2.ne_zero⟩
        · intro hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpd2 : p ∣ l₂ i := Nat.dvd_of_mem_primeFactors hp
          have hpq : p ∈ q'.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpp, (hp2 ▸ hpd2.trans (Finset.dvd_prod_of_mem l₂ (Finset.mem_univ i))), hq'.ne_zero⟩
          have hex2 : ∃ j : Fin k, p ∣ l₂ j := ⟨i, hpd2⟩
          have hch2 : φ l₂ ⟨p, hpq⟩ = i := by
            simp only [φ, dite_eq_left hex2]
            by_contra hne
            exact hpp.not_dvd_one ((hc2 _ _ hne).gcd_eq_one ▸ Nat.dvd_gcd hex2.choose_spec hpd2)
          have hpdq : p ∣ ∏ j : Fin k, l₁ j := hp1.symm ▸ Nat.dvd_of_mem_primeFactors hpq
          obtain ⟨j, _, hpdj⟩ := (Prime.dvd_finsetProd_iff hpp.prime l₁).mp hpdq
          have hex1 : ∃ j' : Fin k, p ∣ l₁ j' := ⟨j, hpdj⟩
          have hch1 : φ l₁ ⟨p, hpq⟩ = j := by
            simp only [φ, dite_eq_left hex1]
            by_contra hne
            exact hpp.not_dvd_one ((hc1 _ _ hne).gcd_eq_one ▸ Nat.dvd_gcd hex1.choose_spec hpdj)
          have hij : i = j := by rw [← hch2, ← heq, hch1]
          exact Nat.mem_primeFactors.mpr ⟨hpp, hij ▸ hpdj, hs1.ne_zero⟩
      rw [← Nat.prod_primeFactors_of_squarefree hs1, ← Nat.prod_primeFactors_of_squarefree hs2, hpf]
    calc Lset.card
        = (Lset.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (q'.primeFactors → Fin k)).card := Finset.card_le_univ _
      _ = k ^ ω q' := by simp [card_primeFactors_eq_omega]
  have hfib : ∀ l ∈ Lset,
      (((S ×ˢ S).filter fun p ↦ ∀ i : Fin k, Nat.lcm (p.1 i) (p.2 i) = l i).card) ≤ 3 ^ ω q' :=
    fun l hl ↦ by
      rcases Finset.mem_filter.mp hl with ⟨_, _, hp, hc⟩
      let Fl : Fin k → Finset (ℕ × ℕ) := fun i ↦
        ((l i).divisors ×ˢ (l i).divisors).filter fun p ↦ p.1.lcm p.2 = l i
      let ψ : (Fin k → ℕ) × (Fin k → ℕ) → (Fin k → ℕ × ℕ) := fun p i ↦ (p.1 i, p.2 i)
      have hinj : Function.Injective ψ := fun p₁ p₂ heq ↦
        Prod.ext (funext fun i ↦ congrArg Prod.fst (congrFun heq i))
          (funext fun i ↦ congrArg Prod.snd (congrFun heq i))
      have hsub : ((S ×ˢ S).filter fun p ↦ ∀ i, Nat.lcm (p.1 i) (p.2 i) = l i).image ψ ⊆
          Fintype.piFinset Fl := fun f hf ↦ by
        rcases Finset.mem_image.mp hf with ⟨p, hp', rfl⟩
        have hlcm := (Finset.mem_filter.mp hp').2
        refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, hlcm i⟩
        have hli0 : l i ≠ 0 := (hq'.squarefree_of_dvd (hp ▸ Finset.dvd_prod_of_mem l (Finset.mem_univ i))).ne_zero
        exact ⟨Nat.mem_divisors.mpr ⟨(hlcm i ▸ Nat.dvd_lcm_left (p.1 i) (p.2 i)), hli0⟩,
               Nat.mem_divisors.mpr ⟨(hlcm i ▸ Nat.dvd_lcm_right (p.1 i) (p.2 i)), hli0⟩⟩
      calc (((S ×ˢ S).filter fun p ↦ ∀ i, Nat.lcm (p.1 i) (p.2 i) = l i).card)
          = (((S ×ˢ S).filter fun p ↦ ∀ i, Nat.lcm (p.1 i) (p.2 i) = l i).image ψ).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Fintype.piFinset Fl).card := Finset.card_le_card hsub
        _ = ∏ i : Fin k, (Fl i).card := Fintype.card_piFinset Fl
        _ = ∏ i : Fin k, 3 ^ ω (l i) := Finset.prod_congr rfl fun i _ ↦
            card_lcm_eq_eq_three_pow_omega (hq'.squarefree_of_dvd
              (hp ▸ Finset.dvd_prod_of_mem l (Finset.mem_univ i)))
        _ = 3 ^ ∑ i : Fin k, ω (l i) := Finset.prod_pow_eq_pow_sum _ _ _
        _ = 3 ^ ω q' := by
            rw [← omega_prod_eq_sum_of_pairwise_coprime Finset.univ l
              (fun i _ ↦ (hq'.squarefree_of_dvd (hp ▸ Finset.dvd_prod_of_mem l (Finset.mem_univ i))).ne_zero |> Nat.pos_of_ne_zero)
              (fun i _ j _ hij ↦ hc i j hij), hp]
  have hunion :
      ((S ×ˢ S).filter fun p ↦
          p.1 m = 1 ∧ p.2 m = 1 ∧
          (∀ i j : Fin k, i ≠ j → (p.1 i).Coprime (p.2 j)) ∧
          (∏ i ∈ Finset.univ.erase m, Nat.lcm (p.1 i) (p.2 i)) = q') ⊆
      Lset.biUnion (fun l ↦ (S ×ˢ S).filter fun p ↦ ∀ i, Nat.lcm (p.1 i) (p.2 i) = l i) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, h1m, h2m, hcop, hprod⟩
    rcases Finset.mem_product.mp hpS with ⟨h1S, h2S⟩
    let l : Fin k → ℕ := fun i ↦ Nat.lcm (p.1 i) (p.2 i)
    have hlm : l m = 1 := by simp [l, h1m, h2m]
    have hlp : ∏ i : Fin k, l i = q' := by
      rw [← Finset.prod_erase_mul Finset.univ l (Finset.mem_univ m), hlm, mul_one]; exact hprod
    have hl_mem : l ∈ Lset := Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ Nat.mem_divisors.mpr
          ⟨hlp ▸ Finset.dvd_prod_of_mem l (Finset.mem_univ i), hq'.ne_zero⟩,
        hlm, hlp, fun i j hij ↦
          (((coprime_coords_of_mem_maynardSupport h1S hij).mul_right (hcop i j hij)).mul_left
            ((hcop j i hij.symm).symm.mul_right (coprime_coords_of_mem_maynardSupport h2S hij)))
            |>.coprime_dvd_left (Nat.lcm_dvd_mul _ _) |>.coprime_dvd_right (Nat.lcm_dvd_mul _ _)⟩
    exact Finset.mem_biUnion.mpr ⟨l, hl_mem, Finset.mem_filter.mpr ⟨hpS, fun _ ↦ rfl⟩⟩
  calc _ ≤ (Lset.biUnion _).card := Finset.card_le_card hunion
    _ ≤ ∑ l ∈ Lset, ((S ×ˢ S).filter fun p ↦ ∀ i, Nat.lcm (p.1 i) (p.2 i) = l i).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _l ∈ Lset, 3 ^ ω q' := Finset.sum_le_sum hfib
    _ = Lset.card * 3 ^ ω q' := by simp
    _ ≤ k ^ ω q' * 3 ^ ω q' := Nat.mul_le_mul_right _ hLcard
    _ = (3 * k) ^ ω q' := by rw [← mul_pow, mul_comm]

/-- Under an explicit level-of-distribution hypothesis `HasLevelOfDistribution θ` with
`0 < θ < 1`, taking `R = √(N^θ / W)` makes the `S₂^{(m)}` remainder error `O_{k,D₀,θ,M}(N / (log N)²)`
uniformly in all dual weights `|y_r| ≤ M`. -/
theorem abs_maynardS2m_sub_main_of_levelOfDistribution {k D₀ : ℕ} {h : Fin k → ℕ} {v₀ : ℕ}
    (hh_inj : Function.Injective h) (hh_le : ∀ i, h i ≤ D₀)
    (hv₀ : ∀ i, (v₀ + h i).Coprime (primorial D₀))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hdist : HasLevelOfDistribution θ)
    {M : ℝ} (hM : 0 ≤ M) (m : Fin k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (y : (Fin k → ℕ) → ℝ),
      let W := primorial D₀
      let R := Real.sqrt ((N : ℝ) ^ θ / (W : ℝ))
      (∀ r ∈ maynardSupportFinset k R W, |y r| ≤ M) →
      |maynardS2m h R W v₀ (maynardLambda k R W y) N m -
        maynardS2mMain k R W N (maynardLambda k R W y) m| ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  let W := primorial D₀
  have hW_pos : 0 < W := primorial_pos D₀
  have hW_ge1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
  let H := 288 * k * k
  let A : ℝ := (H + 8 * k + 4 : ℕ)
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  obtain ⟨Cθ, hCθ_pos, hCθ⟩ := hdist A hA_pos
  let K1 : ℝ := (3 : ℝ) ^ H * Real.sqrt (4 * Cθ)
  let Bexp : ℕ := 16 * k + 2
  have hK2_ex : ∃ K2 : ℝ, 0 < K2 ∧ ∀ N : ℕ, 2 ≤ N →
      (N : ℝ) ^ θ * (3 * Real.log (N : ℝ)) ^ Bexp ≤ K2 * (N : ℝ) := by
    let δ : ℝ := (1 - θ) / (Bexp : ℝ)
    have hδ_pos : 0 < δ := div_pos (by linarith) (by dsimp only [Bexp]; positivity)
    refine ⟨(3 / δ) ^ Bexp, by positivity, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ δ / δ := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos δ)
      rw [Real.log_rpow hN_pos] at h1
      have h2 : δ * Real.log (N : ℝ) ≤ (N : ℝ) ^ δ := by linarith
      exact (le_div_iff₀' hδ_pos).mpr h2
    calc (N : ℝ) ^ θ * (3 * Real.log (N : ℝ)) ^ Bexp
        ≤ (N : ℝ) ^ θ * (3 * ((N : ℝ) ^ δ / δ)) ^ Bexp := by gcongr
      _ = (3 / δ) ^ Bexp * ((N : ℝ) ^ θ * ((N : ℝ) ^ δ) ^ Bexp) := by
          rw [show 3 * ((N : ℝ) ^ δ / δ) = (3 / δ) * (N : ℝ) ^ δ by ring, mul_pow]; ring
      _ = (3 / δ) ^ Bexp * (N : ℝ) := by
          have hexp : θ + δ * (Bexp : ℝ) = 1 := by
            have hB : (Bexp : ℝ) ≠ 0 := by dsimp only [Bexp]; positivity
            dsimp only [δ]
            rw [div_mul_cancel₀ _ hB]; ring
          rw [← Real.rpow_natCast ((N : ℝ) ^ δ) Bexp, ← Real.rpow_mul hN_pos.le,
            ← Real.rpow_add hN_pos, hexp, Real.rpow_one]
  obtain ⟨K2, hK2_pos, hK2⟩ := hK2_ex
  let C : ℝ := M ^ 2 * (3 : ℝ) ^ (4 * k) * (K1 + 2 * (h m : ℝ) * K2) + 1
  refine ⟨C, by positivity, fun N hN y hy ↦ ?_⟩
  let R := Real.sqrt ((N : ℝ) ^ θ / (W : ℝ))
  let S := maynardSupportFinset k R W
  let lam := maynardLambda k R W y
  let Sφ := ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r ↦ Squarefree r ∧ r.Coprime W),
    (Nat.totient r : ℝ)⁻¹
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr this
    exact h1.trans (Real.log_le_log (by norm_num) hN_ge2)
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have h1log : 1 + Real.log (N : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR2_le : R ^ 2 ≤ (N : ℝ) ^ θ := by
    rw [Real.sq_sqrt (by positivity)]; exact div_le_self (by positivity) hW_ge1
  have hNθ_lt_N : (N : ℝ) ^ θ < (N : ℝ) := by
    calc (N : ℝ) ^ θ < (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) hθ1
      _ = (N : ℝ) := Real.rpow_one _
  have hR_lt_N : R < (N : ℝ) := by
    have : R ^ 2 < (N : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsqfree_prod_primes : ∀ U : Finset ℕ, (∀ p ∈ U, p.Prime) → Squarefree (∏ p ∈ U, p) := fun U ↦ by
    induction U using Finset.induction_on with
    | empty => intro _; simp
    | @insert p U hpU ih =>
      intro hU; rw [Finset.prod_insert hpU]
      exact Nat.squarefree_mul_iff.mpr
        ⟨Nat.coprime_prod_right_iff.mpr fun r hr ↦
          (Nat.coprime_primes (hU p (Finset.mem_insert_self p U))
            (hU r (Finset.mem_insert_of_mem hr))).mpr fun heq ↦ hpU (heq ▸ hr),
          (hU p (Finset.mem_insert_self p U)).squarefree,
          ih fun r hr ↦ hU r (Finset.mem_insert_of_mem hr)⟩
  have hSφ_le : Sφ ≤ (3 * Real.log (N : ℝ)) ^ 2 := by
    let P := ∏ p ∈ (Finset.Icc 1 ⌊R⌋₊).filter Nat.Prime, p
    have hP_sq : Squarefree P := hsqfree_prod_primes _ fun p hp ↦ (Finset.mem_filter.mp hp).2
    have hsub : (Finset.Icc 1 ⌊R⌋₊).filter (fun r ↦ Squarefree r ∧ r.Coprime W) ⊆
        P.divisors.filter (fun r ↦ (r : ℝ) ≤ (N : ℝ)) := fun r hr ↦ by
      rcases Finset.mem_filter.mp hr with ⟨hrI, hrsq, _⟩
      have hrR : r ≤ ⌊R⌋₊ := (Finset.mem_Icc.mp hrI).2
      have hr_dvd : r ∣ P := by
        rw [← Nat.prod_primeFactors_of_squarefree hrsq]
        refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
            (Nat.le_of_dvd (Finset.mem_Icc.mp hrI).1 (Nat.dvd_of_mem_primeFactors hp)).trans hrR⟩,
            Nat.prime_of_mem_primeFactors hp⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hr_dvd, hP_sq.ne_zero⟩,
        ((Nat.cast_le.mpr hrR).trans (Nat.floor_le hR_nn)).trans hR_lt_N.le⟩
    calc Sφ
        ≤ ∑ r ∈ P.divisors.filter (fun (r : ℕ) ↦ (r : ℝ) ≤ (N : ℝ)), (2 : ℝ) ^ ω r / (r : ℝ) :=
          (Finset.sum_le_sum fun r hr ↦ by
            rcases Finset.mem_filter.mp hr with ⟨hrI, hrsq, _⟩
            have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hrI).1
            have h := self_div_totient_le_two_pow_omega hrsq
            calc (Nat.totient r : ℝ)⁻¹ = ((r : ℝ) / (Nat.totient r : ℝ)) / (r : ℝ) := by
                  field_simp [hr0.ne']
              _ ≤ (2 : ℝ) ^ ω r / (r : ℝ) := div_le_div_of_nonneg_right h hr0.le).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ ↦ div_nonneg (by positivity) (Nat.cast_nonneg r))
      _ = ∑ r ∈ P.divisors, if (r : ℝ) ≤ (N : ℝ) then (2 : ℝ) ^ ω r / (r : ℝ) else 0 := by
          rw [Finset.sum_filter]
      _ ≤ (1 + Real.log (N : ℝ)) ^ 2 :=
          sum_pow_cardDistinctFactors_div_self_le_log_pow (N : ℝ) (by linarith) hP_sq
      _ ≤ (3 * Real.log (N : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) h1log 2
  have hbase := abs_maynardS2m_sub_main_le lam N m hR_nn hR_lt_N hh_inj hh_le hv₀
  let Qset := (Finset.Icc 1 (⌊R⌋₊ ^ 2)).filter fun q' ↦ Squarefree q' ∧ q'.Coprime W
  let Pq := ∏ p ∈ (Finset.Icc 1 (⌊R⌋₊ ^ 2)).filter Nat.Prime, p
  have hPq_sq : Squarefree Pq := hsqfree_prod_primes _ fun p hp ↦ (Finset.mem_filter.mp hp).2
  have hQ_sub : Qset ⊆ Pq.divisors.filter (fun q' ↦ (q' : ℝ) ≤ (N : ℝ) ^ θ) := fun q' hq' ↦ by
    rcases Finset.mem_filter.mp hq' with ⟨hqI, hqsq, _⟩
    have hqle : q' ≤ ⌊R⌋₊ ^ 2 := (Finset.mem_Icc.mp hqI).2
    have hqdvd : q' ∣ Pq := by
      rw [← Nat.prod_primeFactors_of_squarefree hqsq]
      refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,
          (Nat.le_of_dvd (Finset.mem_Icc.mp hqI).1 (Nat.dvd_of_mem_primeFactors hp)).trans hqle⟩,
          Nat.prime_of_mem_primeFactors hp⟩
    have hqR : (q' : ℝ) ≤ (N : ℝ) ^ θ := by
      calc (q' : ℝ) ≤ ((⌊R⌋₊ : ℝ)) ^ 2 := by exact_mod_cast hqle
        _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) (Nat.floor_le hR_nn) 2
        _ ≤ (N : ℝ) ^ θ := hR2_le
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hqdvd, hPq_sq.ne_zero⟩, hqR⟩
  let qmap : (Fin k → ℕ) × (Fin k → ℕ) → ℕ :=
    fun p ↦ ∏ i ∈ Finset.univ.erase m, Nat.lcm (p.1 i) (p.2 i)
  have hgroup :
      (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
          |lam d₁ * lam d₂| * (primeAPMaxErr N (W * qmap (d₁, d₂)) + 2 * (h m : ℝ))
        else 0) ≤
      M ^ 2 * Sφ ^ (2 * k) *
        ∑ q' ∈ Qset, ((12 * k : ℕ) : ℝ) ^ ω q' * (primeAPMaxErr N (W * q') + 2 * (h m : ℝ)) := by
    let Fset := (S ×ˢ S).filter fun p ↦
      p.1 m = 1 ∧ p.2 m = 1 ∧ (∀ i j : Fin k, i ≠ j → (p.1 i).Coprime (p.2 j))
    have hmaps : ∀ p ∈ Fset, qmap p ∈ Qset := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpS, _, _, hcop⟩
      rcases Finset.mem_product.mp hpS with ⟨h1S, h2S⟩
      let l : Fin k → ℕ := fun i ↦ Nat.lcm (p.1 i) (p.2 i)
      have hl_cop : ∀ i j : Fin k, i ≠ j → (l i).Coprime (l j) := fun i j hij ↦
        (((coprime_coords_of_mem_maynardSupport h1S hij).mul_right (hcop i j hij)).mul_left
          ((hcop j i hij.symm).symm.mul_right (coprime_coords_of_mem_maynardSupport h2S hij)))
          |>.coprime_dvd_left (Nat.lcm_dvd_mul _ _) |>.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
      have hl_sq : ∀ i, Squarefree (l i) := fun i ↦ by
        have h1sq := squarefree_coord_of_mem_maynardSupport h1S i
        have h2sq := squarefree_coord_of_mem_maynardSupport h2S i
        rw [Nat.squarefree_iff_prime_squarefree]
        intro pr hpr hpp
        have hpr_dvd : pr ∣ p.1 i ∨ pr ∣ p.2 i :=
          hpr.dvd_mul.mp (((dvd_mul_right pr pr).trans hpp).trans (Nat.lcm_dvd_mul _ _))
        have hdiv_gcd : pr ∣ Nat.gcd (p.1 i) (p.2 i) := by
          have hmul : l i * Nat.gcd (p.1 i) (p.2 i) = p.1 i * p.2 i := Nat.lcm_mul_gcd _ _
          by_cases hc1 : pr ∣ p.1 i
          · by_cases hc2 : pr ∣ p.2 i
            · exact Nat.dvd_gcd hc1 hc2
            · exfalso
              have hsq1 : ¬pr * pr ∣ p.1 i := fun hd ↦ hpr.not_isUnit (h1sq pr hd)
              have hd_mul : pr * pr ∣ p.1 i * p.2 i := hpp.trans (by rw [← hmul]; exact dvd_mul_right _ _)
              obtain ⟨a, ha⟩ := hc1
              have hpa : ¬pr ∣ a := fun ha' ↦ hsq1 (ha ▸ mul_dvd_mul_left pr ha')
              have hpr_ap : pr ∣ a * p.2 i := by
                rw [ha, mul_assoc] at hd_mul
                exact (mul_dvd_mul_iff_left hpr.ne_zero).mp hd_mul
              exact (hpr.dvd_mul.mp hpr_ap).elim hpa hc2
          · have hc2 : pr ∣ p.2 i := hpr_dvd.resolve_left hc1
            exfalso
            have hsq2 : ¬pr * pr ∣ p.2 i := fun hd ↦ hpr.not_isUnit (h2sq pr hd)
            have hd_mul : pr * pr ∣ p.1 i * p.2 i := hpp.trans (by rw [← hmul]; exact dvd_mul_right _ _)
            obtain ⟨a, ha⟩ := hc2
            have hpa : ¬pr ∣ a := fun ha' ↦ hsq2 (ha ▸ mul_dvd_mul_left pr ha')
            have hpr_ap : pr ∣ p.1 i * a := by
              rw [ha, show p.1 i * (pr * a) = pr * (p.1 i * a) by ring] at hd_mul
              exact (mul_dvd_mul_iff_left hpr.ne_zero).mp hd_mul
            exact (hpr.dvd_mul.mp hpr_ap).elim hc1 hpa
        have h1eq : p.1 i = pr * (p.1 i / pr) := (Nat.mul_div_cancel' (hdiv_gcd.trans (Nat.gcd_dvd_left _ _))).symm
        have h2eq : p.2 i = pr * (p.2 i / pr) := (Nat.mul_div_cancel' (hdiv_gcd.trans (Nat.gcd_dvd_right _ _))).symm
        have hd1' : ¬pr ∣ p.1 i / pr := fun h ↦ hpr.not_isUnit (h1sq pr (h1eq ▸ mul_dvd_mul_left pr h))
        have hd2' : ¬pr ∣ p.2 i / pr := fun h ↦ hpr.not_isUnit (h2sq pr (h2eq ▸ mul_dvd_mul_left pr h))
        have hl_dvd : l i ∣ pr * ((p.1 i / pr) * (p.2 i / pr)) :=
          Nat.lcm_dvd
            (by
              conv_lhs => rw [h1eq]
              exact mul_dvd_mul_left pr (dvd_mul_right _ _))
            (by
              conv_lhs => rw [h2eq]
              exact mul_dvd_mul_left pr (dvd_mul_left _ _))
        have hpr2 : pr ∣ (p.1 i / pr) * (p.2 i / pr) :=
          (mul_dvd_mul_iff_left hpr.ne_zero).mp (hpp.trans hl_dvd)
        exact (hpr.dvd_mul.mp hpr2).elim hd1' hd2'
      have hqsq : Squarefree (qmap p) := by
        have hgen : ∀ U : Finset (Fin k), Squarefree (∏ i ∈ U, l i) := fun U ↦ by
          induction U using Finset.induction_on with
          | empty => simp
          | @insert i U hiU ih =>
            rw [Finset.prod_insert hiU]
            exact Nat.squarefree_mul_iff.mpr
              ⟨Nat.coprime_prod_right_iff.mpr fun j hj ↦ hl_cop i j (fun heq ↦ hiU (heq ▸ hj)),
                hl_sq i, ih⟩
        exact hgen _
      have hqpos : 1 ≤ qmap p := Finset.prod_pos fun i _ ↦
        Nat.lcm_pos ((mem_maynardSupportFinset_iff.mp h1S).1 i) ((mem_maynardSupportFinset_iff.mp h2S).1 i)
      have hqle : qmap p ≤ ⌊R⌋₊ ^ 2 := by
        have hdvd1 : qmap p ∣ (∏ i : Fin k, p.1 i) * (∏ i : Fin k, p.2 i) := by
          rw [← Finset.prod_mul_distrib]
          exact (Finset.prod_dvd_prod_of_subset _ _ l (Finset.erase_subset m Finset.univ)).trans
            (Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ Nat.lcm_dvd_mul _ _)
        have hpos12 : 0 < (∏ i : Fin k, p.1 i) * (∏ i : Fin k, p.2 i) :=
          mul_pos (Finset.prod_pos fun i _ ↦ (mem_maynardSupportFinset_iff.mp h1S).1 i)
            (Finset.prod_pos fun i _ ↦ (mem_maynardSupportFinset_iff.mp h2S).1 i)
        exact (Nat.le_of_dvd hpos12 hdvd1).trans
          (by rw [sq]; exact Nat.mul_le_mul (mem_maynardSupportFinset_iff.mp h1S).2.1 (mem_maynardSupportFinset_iff.mp h2S).2.1)
      have hqcop : (qmap p).Coprime W :=
        Nat.coprime_prod_left_iff.mpr fun i _ ↦
          ((coprime_W_coord_of_mem_maynardSupport h1S i).mul_left
            (coprime_W_coord_of_mem_maynardSupport h2S i)).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqpos, hqle⟩, hqsq, hqcop⟩
    calc (∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
              |lam d₁ * lam d₂| * (primeAPMaxErr N (W * qmap (d₁, d₂)) + 2 * (h m : ℝ))
            else 0)
        = ∑ p ∈ Fset, |lam p.1 * lam p.2| * (primeAPMaxErr N (W * qmap p) + 2 * (h m : ℝ)) := by
          rw [Finset.sum_filter, Finset.sum_product]
      _ ≤ ∑ p ∈ Fset, (M ^ 2 * Sφ ^ (2 * k) * (4 : ℝ) ^ ω (qmap p)) *
            (primeAPMaxErr N (W * qmap p) + 2 * (h m : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ by
            rcases Finset.mem_filter.mp hp with ⟨_, h1m, h2m, _⟩
            have hlam1 := abs_maynardLambda_le y hM hy p.1
            have hlam2 := abs_maynardLambda_le y hM hy p.2
            have hdvd1 : (∏ i : Fin k, p.1 i) ∣ qmap p := by
              rw [← Finset.prod_erase_mul Finset.univ p.1 (Finset.mem_univ m), h1m, mul_one]
              exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ Nat.dvd_lcm_left _ _
            have hdvd2 : (∏ i : Fin k, p.2 i) ∣ qmap p := by
              rw [← Finset.prod_erase_mul Finset.univ p.2 (Finset.mem_univ m), h2m, mul_one]
              exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ Nat.dvd_lcm_right _ _
            have hq0 : qmap p ≠ 0 := (Finset.mem_filter.mp (hmaps p hp)).2.1.ne_zero
            have hw1 : ω (∏ i, p.1 i) ≤ ω (qmap p) := by
              rw [← card_primeFactors_eq_omega, ← card_primeFactors_eq_omega]
              exact Finset.card_le_card (Nat.primeFactors_mono hdvd1 hq0)
            have hw2 : ω (∏ i, p.2 i) ≤ ω (qmap p) := by
              rw [← card_primeFactors_eq_omega, ← card_primeFactors_eq_omega]
              exact Finset.card_le_card (Nat.primeFactors_mono hdvd2 hq0)
            have hcoeff : |lam p.1 * lam p.2| ≤ M ^ 2 * Sφ ^ (2 * k) * (4 : ℝ) ^ ω (qmap p) := by
              rw [abs_mul]
              calc |lam p.1| * |lam p.2|
                  ≤ (M * Sφ ^ k * (2 : ℝ) ^ ω (∏ i, p.1 i)) *
                      (M * Sφ ^ k * (2 : ℝ) ^ ω (∏ i, p.2 i)) :=
                    mul_le_mul hlam1 hlam2 (abs_nonneg _) (by positivity)
                _ ≤ (M * Sφ ^ k * (2 : ℝ) ^ ω (qmap p)) *
                      (M * Sφ ^ k * (2 : ℝ) ^ ω (qmap p)) := by gcongr <;> norm_num
                _ = M ^ 2 * Sφ ^ (2 * k) * (4 : ℝ) ^ ω (qmap p) := by
                    have h24 : (2 : ℝ) ^ ω (qmap p) * (2 : ℝ) ^ ω (qmap p) = (4 : ℝ) ^ ω (qmap p) := by
                      rw [← mul_pow]; norm_num
                    rw [two_mul, pow_add]
                    calc _ = M ^ 2 * (Sφ ^ k * Sφ ^ k) *
                          ((2 : ℝ) ^ ω (qmap p) * (2 : ℝ) ^ ω (qmap p)) := by ring
                      _ = _ := by rw [h24]
            have herr_nn : 0 ≤ primeAPMaxErr N (W * qmap p) + 2 * (h m : ℝ) :=
              add_nonneg (primeAPMaxErr_nonneg N (W * qmap p)
                (mul_pos hW_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp (hmaps p hp)).1).1))
                (by positivity)
            exact mul_le_mul_of_nonneg_right hcoeff herr_nn
      _ = M ^ 2 * Sφ ^ (2 * k) *
            ∑ q' ∈ Qset, ((Fset.filter fun p ↦ qmap p = q').card : ℝ) *
              ((4 : ℝ) ^ ω q' * (primeAPMaxErr N (W * q') + 2 * (h m : ℝ))) := by
          rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q' _ ↦ ?_
          calc ∑ p ∈ Fset.filter (fun p ↦ qmap p = q'),
                  (M ^ 2 * Sφ ^ (2 * k) * (4 : ℝ) ^ ω (qmap p)) *
                    (primeAPMaxErr N (W * qmap p) + 2 * (h m : ℝ))
              = ∑ _p ∈ Fset.filter (fun p ↦ qmap p = q'),
                  M ^ 2 * Sφ ^ (2 * k) * ((4 : ℝ) ^ ω q' * (primeAPMaxErr N (W * q') + 2 * (h m : ℝ))) :=
                Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]; ring
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ M ^ 2 * Sφ ^ (2 * k) *
            ∑ q' ∈ Qset, ((12 * k : ℕ) : ℝ) ^ ω q' * (primeAPMaxErr N (W * q') + 2 * (h m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q' hq' ↦ ?_) (by positivity)
          have hcard : ((Fset.filter fun p ↦ qmap p = q').card : ℝ) ≤ ((3 * k : ℕ) : ℝ) ^ ω q' := by
            have := card_maynard_lcm_fiber_le (k := k) (R := R) (W := W) m
              (Finset.mem_filter.mp hq').2.1
            have heq : Fset.filter (fun p ↦ qmap p = q') =
                (S ×ˢ S).filter fun p ↦ p.1 m = 1 ∧ p.2 m = 1 ∧
                  (∀ i j : Fin k, i ≠ j → (p.1 i).Coprime (p.2 j)) ∧ qmap p = q' := by
              ext p; simp [Fset, and_assoc]
            rw [heq]; exact_mod_cast this
          have hpow : ((3 * k : ℕ) : ℝ) ^ ω q' * (4 : ℝ) ^ ω q' = ((12 * k : ℕ) : ℝ) ^ ω q' := by
            rw [← mul_pow]; push_cast; ring
          have herr_nn : 0 ≤ primeAPMaxErr N (W * q') + 2 * (h m : ℝ) :=
            add_nonneg (primeAPMaxErr_nonneg N (W * q')
              (mul_pos hW_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1))
              (by positivity)
          calc _ = ((Fset.filter fun p ↦ qmap p = q').card : ℝ) * (4 : ℝ) ^ ω q' *
                    (primeAPMaxErr N (W * q') + 2 * (h m : ℝ)) := by ring
            _ ≤ (((3 * k : ℕ) : ℝ) ^ ω q' * (4 : ℝ) ^ ω q') *
                  (primeAPMaxErr N (W * q') + 2 * (h m : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard (by positivity)) herr_nn
            _ = _ := by rw [hpow]
  have hsum_err :
      ∑ q' ∈ Qset, ((12 * k : ℕ) : ℝ) ^ ω q' * primeAPMaxErr N (W * q') ≤
        K1 * (N : ℝ) / (Real.log (N : ℝ)) ^ (4 * k + 2) := by
    let u : ℕ → ℝ := fun q' ↦
      ((12 * k : ℕ) : ℝ) ^ ω q' * Real.sqrt ((2 : ℝ) ^ ω q' / (q' : ℝ))
    let v : ℕ → ℝ := fun q' ↦ Real.sqrt (4 * (N : ℝ) * primeAPMaxErr N (W * q'))
    have hpt : ∀ q' ∈ Qset,
        ((12 * k : ℕ) : ℝ) ^ ω q' * primeAPMaxErr N (W * q') ≤ u q' * v q' := fun q' hq' ↦ by
      rcases Finset.mem_filter.mp hq' with ⟨hqI, hqsq, hqcop⟩
      have hq1 : 1 ≤ q' := (Finset.mem_Icc.mp hqI).1
      have hq_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq1
      have hWq_le_N : W * q' ≤ N := by
        have hqR : (q' : ℝ) ≤ (N : ℝ) ^ θ / (W : ℝ) := by
          calc (q' : ℝ) ≤ ((⌊R⌋₊ : ℝ)) ^ 2 := by exact_mod_cast (Finset.mem_Icc.mp hqI).2
            _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) (Nat.floor_le hR_nn) 2
            _ = (N : ℝ) ^ θ / (W : ℝ) := Real.sq_sqrt (by positivity)
        have hR' : ((W * q' : ℕ) : ℝ) ≤ (N : ℝ) := by
          rw [Nat.cast_mul]
          exact ((le_div_iff₀' (by positivity : (0 : ℝ) < (W : ℝ))).mp hqR).trans hNθ_lt_N.le
        exact_mod_cast hR'
      have hE_nn : 0 ≤ primeAPMaxErr N (W * q') := primeAPMaxErr_nonneg N (W * q') (mul_pos hW_pos hq1)
      have hE_triv : primeAPMaxErr N (W * q') ≤ 4 * (N : ℝ) * (2 : ℝ) ^ ω q' / (q' : ℝ) := by
        have h1 := primeAPMaxErr_le_four_mul_div_totient (mul_pos hW_pos hq1) hWq_le_N
        have hphi_eq : Nat.totient (W * q') = Nat.totient W * Nat.totient q' :=
          Nat.totient_mul hqcop.symm
        have hphiW : (1 : ℝ) ≤ (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW_pos
        have hphiq_pos : (0 : ℝ) < (Nat.totient q' : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        have hqphi := self_div_totient_le_two_pow_omega hqsq
        calc primeAPMaxErr N (W * q')
            ≤ 4 * (N : ℝ) / (Nat.totient (W * q') : ℝ) := h1
          _ ≤ 4 * (N : ℝ) / (Nat.totient q' : ℝ) := by
              rw [hphi_eq, Nat.cast_mul]
              exact div_le_div_of_nonneg_left (by positivity) hphiq_pos
                (le_mul_of_one_le_left hphiq_pos.le hphiW)
          _ = 4 * (N : ℝ) * ((q' : ℝ) / (Nat.totient q' : ℝ)) / (q' : ℝ) := by
              field_simp [hq_pos.ne', hphiq_pos.ne']
          _ ≤ 4 * (N : ℝ) * (2 : ℝ) ^ ω q' / (q' : ℝ) := by gcongr
      have hsq : (((12 * k : ℕ) : ℝ) ^ ω q' * primeAPMaxErr N (W * q')) ^ 2 ≤ (u q' * v q') ^ 2 := by
        dsimp only [u, v]
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        calc (((12 * k : ℕ) : ℝ) ^ ω q') ^ 2 * primeAPMaxErr N (W * q') ^ 2
            = (((12 * k : ℕ) : ℝ) ^ ω q') ^ 2 * (primeAPMaxErr N (W * q') * primeAPMaxErr N (W * q')) := by ring
          _ ≤ (((12 * k : ℕ) : ℝ) ^ ω q') ^ 2 *
                ((4 * (N : ℝ) * (2 : ℝ) ^ ω q' / (q' : ℝ)) * primeAPMaxErr N (W * q')) := by gcongr
          _ = _ := by ring
      have hrhs_nn : 0 ≤ u q' * v q' := by dsimp only [u, v]; positivity
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ((12 * k : ℕ) : ℝ) ^ ω q') hE_nn]
    have hu_sq : ∑ q' ∈ Qset, (u q') ^ 2 ≤ (3 * Real.log (N : ℝ)) ^ H := by
      have hrew : ∀ q' ∈ Qset, (u q') ^ 2 = (H : ℝ) ^ ω q' / (q' : ℝ) := fun q' _ ↦ by
        dsimp only [u]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        have : (((12 * k : ℕ) : ℝ) ^ ω q') ^ 2 * (2 : ℝ) ^ ω q' = (H : ℝ) ^ ω q' := by
          rw [← pow_mul, mul_comm (ω q') 2, pow_mul, ← mul_pow]; push_cast [H]; congr 1; ring
        rw [← mul_div_assoc, this]
      calc ∑ q' ∈ Qset, (u q') ^ 2
          = ∑ q' ∈ Qset, (H : ℝ) ^ ω q' / (q' : ℝ) := Finset.sum_congr rfl hrew
        _ ≤ ∑ q' ∈ Pq.divisors.filter (fun (q' : ℕ) ↦ (q' : ℝ) ≤ (N : ℝ) ^ θ), (H : ℝ) ^ ω q' / (q' : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦ by positivity
        _ ≤ ∑ q' ∈ Pq.divisors.filter (fun (q' : ℕ) ↦ (q' : ℝ) ≤ (N : ℝ)), (H : ℝ) ^ ω q' / (q' : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun q' hq' ↦ Finset.mem_filter.mpr
                ⟨(Finset.mem_filter.mp hq').1, (Finset.mem_filter.mp hq').2.trans hNθ_lt_N.le⟩)
              (fun _ _ _ ↦ by positivity)
        _ = ∑ q' ∈ Pq.divisors, if (q' : ℝ) ≤ (N : ℝ) then (H : ℝ) ^ ω q' / (q' : ℝ) else 0 := by
            rw [Finset.sum_filter]
        _ ≤ (1 + Real.log (N : ℝ)) ^ H :=
            sum_pow_cardDistinctFactors_div_self_le_log_pow (N : ℝ) (by linarith) hPq_sq
        _ ≤ (3 * Real.log (N : ℝ)) ^ H := pow_le_pow_left₀ (by linarith) h1log H
    have hv_sq : ∑ q' ∈ Qset, (v q') ^ 2 ≤ 4 * Cθ * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A := by
      have hrew : ∑ q' ∈ Qset, (v q') ^ 2 = 4 * (N : ℝ) * ∑ q' ∈ Qset, primeAPMaxErr N (W * q') := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q' hq' ↦ ?_
        have hE_nn : 0 ≤ primeAPMaxErr N (W * q') :=
          primeAPMaxErr_nonneg N (W * q') (mul_pos hW_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1)
        dsimp only [v]; rw [Real.sq_sqrt (by positivity)]
      have hsub_q : ∑ q' ∈ Qset, primeAPMaxErr N (W * q') ≤
          ∑ q ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ⌋₊, primeAPMaxErr N q := by
        have hinj : Set.InjOn (fun q' ↦ W * q') Qset := fun _ _ _ _ heq ↦
          Nat.eq_of_mul_eq_mul_left hW_pos heq
        rw [← Finset.sum_image (f := fun q ↦ primeAPMaxErr N q) hinj]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun q hq ↦ by
            rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
            have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1
            have hqR : (q' : ℝ) ≤ (N : ℝ) ^ θ / (W : ℝ) := by
              calc (q' : ℝ) ≤ ((⌊R⌋₊ : ℝ)) ^ 2 := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).2
                _ ≤ R ^ 2 := pow_le_pow_left₀ (by positivity) (Nat.floor_le hR_nn) 2
                _ = (N : ℝ) ^ θ / (W : ℝ) := Real.sq_sqrt (by positivity)
            have hWq : ((W * q' : ℕ) : ℝ) ≤ (N : ℝ) ^ θ := by
              rw [Nat.cast_mul]; exact (le_div_iff₀' (by positivity : (0 : ℝ) < (W : ℝ))).mp hqR
            exact Finset.mem_Icc.mpr ⟨mul_pos hW_pos hq1, Nat.le_floor hWq⟩)
          (fun q hq _ ↦ primeAPMaxErr_nonneg N q (Finset.mem_Icc.mp hq).1)
      rw [hrew]
      calc 4 * (N : ℝ) * ∑ q' ∈ Qset, primeAPMaxErr N (W * q')
          ≤ 4 * (N : ℝ) * (Cθ * (N : ℝ) / (Real.log (N : ℝ)) ^ A) :=
            mul_le_mul_of_nonneg_left (hsub_q.trans (hCθ N hN)) (by positivity)
        _ = 4 * Cθ * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A := by ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Qset u v
    have hlhs_nn : 0 ≤ ∑ q' ∈ Qset, ((12 * k : ℕ) : ℝ) ^ ω q' * primeAPMaxErr N (W * q') :=
      Finset.sum_nonneg fun q' hq' ↦ mul_nonneg (by positivity)
        (primeAPMaxErr_nonneg N (W * q') (mul_pos hW_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1))
    have hsum_sq : (∑ q' ∈ Qset, ((12 * k : ℕ) : ℝ) ^ ω q' * primeAPMaxErr N (W * q')) ^ 2 ≤
        (K1 * (N : ℝ) / (Real.log (N : ℝ)) ^ (4 * k + 2)) ^ 2 := by
      have h1 : (∑ q' ∈ Qset, ((12 * k : ℕ) : ℝ) ^ ω q' * primeAPMaxErr N (W * q')) ^ 2 ≤
          (∑ q' ∈ Qset, (u q') ^ 2) * (∑ q' ∈ Qset, (v q') ^ 2) :=
        (pow_le_pow_left₀ hlhs_nn (Finset.sum_le_sum hpt) 2).trans hcs
      calc _ ≤ (3 * Real.log (N : ℝ)) ^ H * (4 * Cθ * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ A) :=
            h1.trans (mul_le_mul hu_sq hv_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
        _ = (3 : ℝ) ^ H * (4 * Cθ) * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (8 * k + 4) := by
            rw [mul_pow, show A = ((H + 8 * k + 4 : ℕ) : ℝ) from rfl, Real.rpow_natCast,
              show H + 8 * k + 4 = H + (8 * k + 4) by ring, pow_add]
            field_simp [hlog_pos.ne']
        _ ≤ (K1 * (N : ℝ) / (Real.log (N : ℝ)) ^ (4 * k + 2)) ^ 2 := by
            dsimp only [K1]
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_mul,
              show (4 * k + 2) * 2 = 8 * k + 4 by ring]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have h3 : (3 : ℝ) ^ H ≤ (3 : ℝ) ^ (H * 2) := pow_le_pow_right₀ (by norm_num) (by omega)
            gcongr
    nlinarith [hlhs_nn, show 0 ≤ K1 * (N : ℝ) / (Real.log (N : ℝ)) ^ (4 * k + 2) by positivity, hsum_sq]
  have hsum_shift :
      ∑ q' ∈ Qset, ((12 * k : ℕ) : ℝ) ^ ω q' * (2 * (h m : ℝ)) ≤
        2 * (h m : ℝ) * K2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (4 * k + 2) := by
    have hq_sum : ∑ q' ∈ Qset, ((12 * k : ℕ) : ℝ) ^ ω q' ≤
        (N : ℝ) ^ θ * (3 * Real.log (N : ℝ)) ^ (12 * k) := by
      calc ∑ q' ∈ Qset, ((12 * k : ℕ) : ℝ) ^ ω q'
          ≤ ∑ q' ∈ Pq.divisors.filter (fun (q' : ℕ) ↦ (q' : ℝ) ≤ (N : ℝ) ^ θ), ((12 * k : ℕ) : ℝ) ^ ω q' :=
            Finset.sum_le_sum_of_subset_of_nonneg hQ_sub fun _ _ _ ↦ by positivity
        _ = ∑ q' ∈ Pq.divisors, if (q' : ℝ) ≤ (N : ℝ) ^ θ then ((12 * k : ℕ) : ℝ) ^ ω q' else 0 := by
            rw [Finset.sum_filter]
        _ ≤ (N : ℝ) ^ θ * (1 + Real.log ((N : ℝ) ^ θ)) ^ (12 * k) :=
            sum_pow_cardDistinctFactors_le_self_mul_log_pow ((N : ℝ) ^ θ)
              (Real.one_le_rpow (by linarith) hθ0.le) hPq_sq
        _ ≤ (N : ℝ) ^ θ * (3 * Real.log (N : ℝ)) ^ (12 * k) := by
            have hlogθ_nn : 0 ≤ Real.log ((N : ℝ) ^ θ) :=
              Real.log_nonneg (Real.one_le_rpow (by linarith) hθ0.le)
            have hlogθ_le : Real.log ((N : ℝ) ^ θ) ≤ Real.log (N : ℝ) :=
              Real.log_le_log (by positivity) hNθ_lt_N.le
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)
    rw [← Finset.sum_mul, mul_comm _ (2 * (h m : ℝ))]
    calc 2 * (h m : ℝ) * ∑ q' ∈ Qset, ((12 * k : ℕ) : ℝ) ^ ω q'
        ≤ 2 * (h m : ℝ) * ((N : ℝ) ^ θ * (3 * Real.log (N : ℝ)) ^ (12 * k)) :=
          mul_le_mul_of_nonneg_left hq_sum (by positivity)
      _ ≤ 2 * (h m : ℝ) * (K2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (4 * k + 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [le_div_iff₀ (by positivity)]
          calc (N : ℝ) ^ θ * (3 * Real.log (N : ℝ)) ^ (12 * k) * (Real.log (N : ℝ)) ^ (4 * k + 2)
              ≤ (N : ℝ) ^ θ * (3 * Real.log (N : ℝ)) ^ (12 * k) * (3 * Real.log (N : ℝ)) ^ (4 * k + 2) := by
                gcongr; linarith
            _ = (N : ℝ) ^ θ * (3 * Real.log (N : ℝ)) ^ Bexp := by
                rw [mul_assoc, ← pow_add]; congr 2; dsimp only [Bexp]; ring
            _ ≤ K2 * (N : ℝ) := hK2 N hN
      _ = _ := by ring
  calc _ ≤ M ^ 2 * Sφ ^ (2 * k) *
            ((∑ q' ∈ Qset, ((12 * k : ℕ) : ℝ) ^ ω q' * primeAPMaxErr N (W * q')) +
              ∑ q' ∈ Qset, ((12 * k : ℕ) : ℝ) ^ ω q' * (2 * (h m : ℝ))) := by
          refine hbase.trans (hgroup.trans_eq ?_)
          rw [← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ M ^ 2 * ((3 * Real.log (N : ℝ)) ^ 2) ^ (2 * k) *
          (K1 * (N : ℝ) / (Real.log (N : ℝ)) ^ (4 * k + 2) +
            2 * (h m : ℝ) * K2 * (N : ℝ) / (Real.log (N : ℝ)) ^ (4 * k + 2)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hSφ_le (2 * k))
            (sq_nonneg M))
            (add_le_add hsum_err hsum_shift)
            (add_nonneg
              (Finset.sum_nonneg fun q' hq' ↦ mul_nonneg (by positivity)
                (primeAPMaxErr_nonneg N (W * q') (mul_pos hW_pos (Finset.mem_Icc.mp (Finset.mem_filter.mp hq').1).1)))
              (Finset.sum_nonneg fun _ _ ↦ by positivity))
            (by positivity)
    _ ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
        rw [← pow_mul, show 2 * (2 * k) = 4 * k by ring, mul_pow, ← add_div,
          mul_div_assoc', pow_add]
        have heq : M ^ 2 * ((3 : ℝ) ^ (4 * k) * (Real.log (N : ℝ)) ^ (4 * k)) *
            (K1 * (N : ℝ) + 2 * (h m : ℝ) * K2 * (N : ℝ)) /
            ((Real.log (N : ℝ)) ^ (4 * k) * (Real.log (N : ℝ)) ^ 2) =
            (M ^ 2 * (3 : ℝ) ^ (4 * k) * (K1 + 2 * (h m : ℝ) * K2)) * (N : ℝ) /
              (Real.log (N : ℝ)) ^ 2 := by
          field_simp [hlog_pos.ne']
        rw [heq]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (by positivity))
          (by positivity)


private lemma self_div_totient_sq_le_inv_g2 {r : ℕ} (hr : Squarefree r) (hodd : Odd r) :
    (r : ℝ) / (Nat.totient r : ℝ) ^ 2 ≤ (g2 r)⁻¹ := by
  have hr_eq : (r : ℝ) = ∏ p ∈ r.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hr).symm
  rw [hr_eq, totient_eq_prod_primeFactors_of_squarefree hr, g2,
    ← Finset.prod_pow, ← Finset.prod_div_distrib, ← Finset.prod_inv_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦ ?_
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast (by
      have := hp_prime.two_le
      have : p ≠ 2 := by intro h2; subst h2; exact (by decide : ¬Odd 2) hp_odd
      omega : 3 ≤ p)
  rw [div_le_iff₀ (pow_pos (by linarith : (0 : ℝ) < (p : ℝ) - 1) 2), inv_mul_eq_div, le_div_iff₀ (by linarith)]
  nlinarith

/-- Explicit off-diagonal error bound for the diagonal approximation of `maynardS2mMain` by
`maynardS2mDiag` (cf. Maynard 2015, Lemma 5.2, which states the full asymptotic for `S₂^{(m)}`): the
cross-coordinate non-coprime terms are bounded explicitly at rate `O_k(1 / √D₀)`. -/
theorem abs_maynardS2mMain_sub_diag_le {k D₀ : ℕ} {R : ℝ} (hD : 6 ≤ D₀)
    (y : (Fin k → ℕ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hy : ∀ r ∈ maynardSupportFinset k R (primorial D₀), |y r| ≤ M)
    (hsmall : (k * k : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) ≤ 1) (N : ℕ) (m : Fin k) :
    let W := primorial D₀
    let Sφ := ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r ↦ Squarefree r ∧ r.Coprime W),
      (Nat.totient r : ℝ)⁻¹
    |maynardS2mMain k R W N (maynardLambda k R W y) m - maynardS2mDiag k R W N y m| ≤
      (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient W : ℝ) *
        ((2 : ℝ) ^ (k - 1) * M * Sφ) ^ 2 * (2 * Sφ) ^ (k - 1) *
        (2 * ((k * k : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ))) := by
  intro W Sφ
  let S := maynardSupportFinset k R W
  let P := (offDiagPairs k).filter fun e ↦ e.1 ≠ m ∧ e.2 ≠ m
  let Em : Finset (Fin k) := Finset.univ.erase m
  let Aset := (Fintype.piFinset fun _ : P ↦ Finset.Icc 1 ⌊R⌋₊).filter fun a ↦
    Squarefree (∏ e : P, a e) ∧ (∏ e : P, a e).Coprime W
  let A1 : (P → ℕ) → Fin k → ℕ := fun a l ↦ ∏ e ∈ Finset.univ.filter (fun e : P ↦ e.val.1 = l), a e
  let A2 : (P → ℕ) → Fin k → ℕ := fun a l ↦ ∏ e ∈ Finset.univ.filter (fun e : P ↦ e.val.2 = l), a e
  let lam := maynardLambda k R W y
  let Fm : (Fin k → ℕ) → ℝ := fun s ↦
    ∑ d ∈ S, if d m = 1 ∧ (∀ i ∈ Em, s i ∣ d i) then
      lam d / ∏ i ∈ Em, (Nat.totient (d i) : ℝ) else 0
  have hA1m : ∀ a : P → ℕ, A1 a m = 1 := fun a ↦ Finset.prod_eq_one fun e he ↦ by
    exfalso; exact (Finset.mem_filter.mp e.property).2.1 (Finset.mem_filter.mp he).2
  have hA2m : ∀ a : P → ℕ, A2 a m = 1 := fun a ↦ Finset.prod_eq_one fun e he ↦ by
    exfalso; exact (Finset.mem_filter.mp e.property).2.2 (Finset.mem_filter.mp he).2
  have hcop_iff : ∀ d₁ d₂ : Fin k → ℕ, d₁ ∈ S → d₂ ∈ S → d₁ m = 1 → d₂ m = 1 →
      ∑ a ∈ Aset, (if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) then
        ∏ e : P, (μ (a e) : ℝ) else 0) =
      if (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then 1 else 0 := by
    intro d₁ d₂ h1 h2 h1m h2m
    have hprod_id :
        ∑ a ∈ Fintype.piFinset (fun e : P ↦ (Nat.gcd (d₁ e.val.1) (d₂ e.val.2)).divisors),
          ∏ e : P, (μ (a e) : ℝ) =
        ∏ e : P, ∑ b ∈ (Nat.gcd (d₁ e.val.1) (d₂ e.val.2)).divisors, (μ b : ℝ) :=
      (Finset.prod_univ_sum (t := fun e : P ↦ (Nat.gcd (d₁ e.val.1) (d₂ e.val.2)).divisors)
        (f := fun _ b ↦ (μ b : ℝ))).symm
    have hlhs :
        ∑ a ∈ Aset, (if (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) then
          ∏ e : P, (μ (a e) : ℝ) else 0) =
        ∑ a ∈ Fintype.piFinset (fun e : P ↦ (Nat.gcd (d₁ e.val.1) (d₂ e.val.2)).divisors),
          ∏ e : P, (μ (a e) : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij_ne_zero (fun a _ _ ↦ a) ?_ ?_ ?_ ?_
      · intro a ha _
        rcases Finset.mem_filter.mp ha with ⟨_, hd⟩
        refine Fintype.mem_piFinset.mpr fun e ↦ Nat.mem_divisors.mpr
          ⟨Nat.dvd_gcd (hd e).1 (hd e).2,
            (Nat.gcd_pos_of_pos_left _ ((mem_maynardSupportFinset_iff.mp h1).1 e.val.1)).ne'⟩
      · intro _ _ _ _ _ _ h; exact h
      · intro a ha hne
        have hd : ∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2 := fun e ↦ by
          have hg := Nat.dvd_of_mem_divisors (Fintype.mem_piFinset.mp ha e)
          exact ⟨hg.trans (Nat.gcd_dvd_left _ _), hg.trans (Nat.gcd_dvd_right _ _)⟩
        have hsq_e : ∀ e : P, Squarefree (a e) := fun e ↦
          (squarefree_coord_of_mem_maynardSupport h1 e.val.1).squarefree_of_dvd (hd e).1
        have hcop_e : ∀ e₁ e₂ : P, e₁ ≠ e₂ → (a e₁).Coprime (a e₂) := fun e₁ e₂ hne_e ↦ by
          by_cases h1eq : e₁.val.1 = e₂.val.1
          · have h2ne : e₁.val.2 ≠ e₂.val.2 := fun h2eq ↦ hne_e (Subtype.ext (Prod.ext h1eq h2eq))
            exact (coprime_coords_of_mem_maynardSupport h2 h2ne)
              |>.coprime_dvd_left (hd e₁).2 |>.coprime_dvd_right (hd e₂).2
          · exact (coprime_coords_of_mem_maynardSupport h1 h1eq)
              |>.coprime_dvd_left (hd e₁).1 |>.coprime_dvd_right (hd e₂).1
        have hsq_p : Squarefree (∏ e : P, a e) := by
          have hgen : ∀ U : Finset P, Squarefree (∏ e ∈ U, a e) := fun U ↦ by
            induction U using Finset.induction_on with
            | empty => simp
            | @insert e U heU ih =>
              rw [Finset.prod_insert heU]
              exact Nat.squarefree_mul_iff.mpr
                ⟨Nat.coprime_prod_right_iff.mpr fun e' he' ↦ hcop_e e e' (fun h ↦ heU (h ▸ he')),
                  hsq_e e, ih⟩
          exact hgen _
        have ha_mem : a ∈ Aset.filter (fun a ↦ ∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr fun e ↦ Finset.mem_Icc.mpr
              ⟨Nat.pos_of_dvd_of_pos (hd e).1 ((mem_maynardSupportFinset_iff.mp h1).1 e.val.1),
                (Nat.le_of_dvd ((mem_maynardSupportFinset_iff.mp h1).1 e.val.1) (hd e).1).trans
                  ((Nat.le_of_dvd (Finset.prod_pos fun i _ ↦ (mem_maynardSupportFinset_iff.mp h1).1 i)
                    (Finset.dvd_prod_of_mem d₁ (Finset.mem_univ e.val.1))).trans
                    (mem_maynardSupportFinset_iff.mp h1).2.1)⟩,
              hsq_p, Nat.coprime_prod_left_iff.mpr fun e _ ↦
                (coprime_W_coord_of_mem_maynardSupport h1 e.val.1).coprime_dvd_left (hd e).1⟩, hd⟩
        exact ⟨a, ha_mem, hne, rfl⟩
      · intro _ _ _; rfl
    rw [hlhs, hprod_id]
    have hsum_eq : ∏ e : P, ∑ b ∈ (Nat.gcd (d₁ e.val.1) (d₂ e.val.2)).divisors, (μ b : ℝ) =
        ∏ e : P, (if Nat.gcd (d₁ e.val.1) (d₂ e.val.2) = 1 then (1 : ℝ) else 0) :=
      Finset.prod_congr rfl fun e _ ↦ mobius_indicator
    rw [hsum_eq]
    by_cases hcop : ∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)
    · rw [ite_eq_left hcop]
      exact Finset.prod_eq_one fun e _ ↦
        ite_eq_left (hcop e.val.1 e.val.2 (Finset.mem_filter.mp (Finset.mem_filter.mp e.property).1).2).gcd_eq_one
    · rw [ite_eq_right hcop]
      push Not at hcop
      rcases hcop with ⟨i, j, hij, hnc⟩
      have him : i ≠ m := fun hi ↦ hnc (by rw [hi, h1m]; exact Nat.coprime_one_left _)
      have hjm : j ≠ m := fun hj ↦ hnc (by rw [hj, h2m]; exact Nat.coprime_one_right _)
      have he_mem : (i, j) ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, him, hjm⟩
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨(i, j), he_mem⟩) (ite_eq_right hnc)
  have hgcd_inv : ∀ d₁ d₂ : Fin k → ℕ, d₁ ∈ S → d₂ ∈ S → d₁ m = 1 → d₂ m = 1 →
      (∏ i ∈ Em, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ))⁻¹ =
      ∑ u ∈ S.filter (fun u ↦ u m = 1),
        if (∀ i ∈ Em, u i ∣ d₁ i ∧ u i ∣ d₂ i) then
          (∏ i ∈ Em, g2 (u i)) / ∏ i ∈ Em, (Nat.totient (d₁ i) : ℝ) * (Nat.totient (d₂ i) : ℝ)
        else 0 := by
    intro d₁ d₂ h1 h2 _ _
    have hfac : ∀ i ∈ Em, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ)⁻¹ =
        (∑ b ∈ (Nat.gcd (d₁ i) (d₂ i)).divisors, g2 b) /
          ((Nat.totient (d₁ i) : ℝ) * (Nat.totient (d₂ i) : ℝ)) := fun i _ ↦ by
      have hs1 := squarefree_coord_of_mem_maynardSupport h1 i
      have hs2 := squarefree_coord_of_mem_maynardSupport h2 i
      have hg_sq : Squarefree (Nat.gcd (d₁ i) (d₂ i)) := hs1.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
      have hg_odd : Odd (Nat.gcd (d₁ i) (d₂ i)) :=
        odd_of_coprime_primorial (by omega)
          ((coprime_W_coord_of_mem_maynardSupport h1 i).coprime_dvd_left (Nat.gcd_dvd_left _ _))
      have hphi_id : Nat.totient (Nat.lcm (d₁ i) (d₂ i)) * Nat.totient (Nat.gcd (d₁ i) (d₂ i)) =
          Nat.totient (d₁ i) * Nat.totient (d₂ i) := by
        have hpos1 := (mem_maynardSupportFinset_iff.mp h1).1 i
        have h1eq := (Nat.mul_div_cancel' (Nat.gcd_dvd_left (d₁ i) (d₂ i))).symm
        have h2eq := (Nat.mul_div_cancel' (Nat.gcd_dvd_right (d₁ i) (d₂ i))).symm
        have hcop_g1 : (Nat.gcd (d₁ i) (d₂ i)).Coprime (d₁ i / Nat.gcd (d₁ i) (d₂ i)) :=
          (Nat.squarefree_mul_iff.mp (h1eq ▸ hs1)).1
        have hcop_g2 : (Nat.gcd (d₁ i) (d₂ i)).Coprime (d₂ i / Nat.gcd (d₁ i) (d₂ i)) :=
          (Nat.squarefree_mul_iff.mp (h2eq ▸ hs2)).1
        have hcop_12 : (d₁ i / Nat.gcd (d₁ i) (d₂ i)).Coprime (d₂ i / Nat.gcd (d₁ i) (d₂ i)) :=
          Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hpos1)
        have hlcm_eq : Nat.lcm (d₁ i) (d₂ i) =
            Nat.gcd (d₁ i) (d₂ i) * (d₁ i / Nat.gcd (d₁ i) (d₂ i)) * (d₂ i / Nat.gcd (d₁ i) (d₂ i)) := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left _ hpos1)
          rw [Nat.lcm_mul_gcd]
          calc d₁ i * d₂ i
              = (Nat.gcd (d₁ i) (d₂ i) * (d₁ i / Nat.gcd (d₁ i) (d₂ i))) *
                (Nat.gcd (d₁ i) (d₂ i) * (d₂ i / Nat.gcd (d₁ i) (d₂ i))) := by rw [← h1eq, ← h2eq]
            _ = _ := by ring
        rw [hlcm_eq, mul_assoc, Nat.totient_mul (hcop_g1.mul_right hcop_g2),
          Nat.totient_mul hcop_12,
          show Nat.totient (d₁ i) = Nat.totient (Nat.gcd (d₁ i) (d₂ i)) *
            Nat.totient (d₁ i / Nat.gcd (d₁ i) (d₂ i)) by
              conv_lhs => rw [h1eq]
              exact Nat.totient_mul hcop_g1,
          show Nat.totient (d₂ i) = Nat.totient (Nat.gcd (d₁ i) (d₂ i)) *
            Nat.totient (d₂ i / Nat.gcd (d₁ i) (d₂ i)) by
              conv_lhs => rw [h2eq]
              exact Nat.totient_mul hcop_g2]
        ring
      rw [sum_divisors_g2_eq_totient hg_sq hg_odd]
      have hphi_r : (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ) * (Nat.totient (Nat.gcd (d₁ i) (d₂ i)) : ℝ) =
          (Nat.totient (d₁ i) : ℝ) * (Nat.totient (d₂ i) : ℝ) := by exact_mod_cast hphi_id
      have hpl : (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr
          (Nat.lcm_pos ((mem_maynardSupportFinset_iff.mp h1).1 i) ((mem_maynardSupportFinset_iff.mp h2).1 i))).ne'
      have hpg : (Nat.totient (Nat.gcd (d₁ i) (d₂ i)) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr
          (Nat.gcd_pos_of_pos_left _ ((mem_maynardSupportFinset_iff.mp h1).1 i))).ne'
      rw [← hphi_r]; field_simp [hpl, hpg]
    rw [← Finset.prod_inv_distrib, Finset.prod_congr rfl hfac, Finset.prod_div_distrib,
      div_eq_mul_inv, Finset.prod_sum, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_bij (fun f _ ↦ fun i : Fin k ↦ if hi : i ∈ Em then f i hi else 1) ?_ ?_ ?_ ?_
    · intro f hf
      have hf_dvd : ∀ i (hi : i ∈ Em), f i hi ∣ Nat.gcd (d₁ i) (d₂ i) := fun i hi ↦
        Nat.dvd_of_mem_divisors (Finset.mem_pi.mp hf i hi)
      let u : Fin k → ℕ := fun i ↦ if hi : i ∈ Em then f i hi else 1
      have hu1 : ∀ i, 1 ≤ u i := fun i ↦ by
        dsimp only [u]; split_ifs with hi
        · exact Nat.pos_of_mem_divisors (Finset.mem_pi.mp hf i hi)
        · exact le_rfl
      have hu_dvd1 : ∀ i, u i ∣ d₁ i := fun i ↦ by
        dsimp only [u]; split_ifs with hi
        · exact (hf_dvd i hi).trans (Nat.gcd_dvd_left _ _)
        · exact one_dvd _
      have hu_dvd2 : ∀ i ∈ Em, u i ∣ d₁ i ∧ u i ∣ d₂ i := fun i hi ↦ by
        simp only [u, dite_eq_left hi]
        exact ⟨(hf_dvd i hi).trans (Nat.gcd_dvd_left _ _), (hf_dvd i hi).trans (Nat.gcd_dvd_right _ _)⟩
      have hum : u m = 1 := by simp [u, Em]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨dvd_mem_maynardSupport h1 hu1 hu_dvd1, hum⟩, hu_dvd2⟩
    · intro f₁ _ f₂ _ heq
      funext i hi
      have := congrFun heq i
      simpa only [dite_eq_left hi] using this
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huS', hdvd⟩
      rcases Finset.mem_filter.mp huS' with ⟨_, hum⟩
      refine ⟨fun i _ ↦ u i, Finset.mem_pi.mpr fun i hi ↦
        Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (hdvd i hi).1 (hdvd i hi).2,
          (Nat.gcd_pos_of_pos_left _ ((mem_maynardSupportFinset_iff.mp h1).1 i)).ne'⟩, ?_⟩
      funext i; dsimp only; split_ifs with hi
      · rfl
      · have : i = m := by
          simp only [Em, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hi; exact hi
        rw [this, hum]
    · intro f _; simp only [div_eq_mul_inv]
      congr 1; rw [← Finset.prod_attach Em]; exact Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [dite_eq_left hi]
  have hinner : ∀ (a : P → ℕ) (u : Fin k → ℕ), a ∈ Aset → u ∈ S.filter (fun u ↦ u m = 1) →
      (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if d₁ m = 1 ∧ d₂ m = 1 ∧
           (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
           (∀ i ∈ Em, u i ∣ d₁ i ∧ u i ∣ d₂ i) then
          lam d₁ * lam d₂ / ∏ i ∈ Em, (Nat.totient (d₁ i) : ℝ) * (Nat.totient (d₂ i) : ℝ)
        else 0) =
      Fm (fun i ↦ Nat.lcm (u i) (A1 a i)) * Fm (fun i ↦ Nat.lcm (u i) (A2 a i)) := by
    intro a u ha _
    have hsq_a := (Finset.mem_filter.mp ha).2.1
    have hcop_a : ∀ e₁ e₂ : P, e₁ ≠ e₂ → (a e₁).Coprime (a e₂) := fun e₁ e₂ hne ↦ by
      have hmul : a e₁ * a e₂ ∣ ∏ e : P, a e := by
        rw [← Finset.prod_erase_mul Finset.univ a (Finset.mem_univ e₁),
          ← Finset.prod_erase_mul (Finset.univ.erase e₁) a (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e₂⟩)]
        exact ⟨∏ e ∈ (Finset.univ.erase e₁).erase e₂, a e, by ring⟩
      exact (Nat.squarefree_mul_iff.mp (hsq_a.squarefree_of_dvd hmul)).1
    have hdvd_A1 : ∀ d : Fin k → ℕ, (∀ e : P, a e ∣ d e.val.1) ↔ (∀ l ∈ Em, A1 a l ∣ d l) := fun d ↦ by
      constructor
      · intro h l _
        have hsub : ∀ T : Finset P, (∀ e ∈ T, a e ∣ d l) → (∏ e ∈ T, a e) ∣ d l := fun T ↦ by
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | @insert e T heT ih =>
            intro hT; rw [Finset.prod_insert heT]
            exact (Nat.coprime_prod_right_iff.mpr fun e' he' ↦ hcop_a e e' (fun hh ↦ heT (hh ▸ he')))
              |>.mul_dvd_of_dvd_of_dvd (hT e (Finset.mem_insert_self e T))
              (ih fun e' he' ↦ hT e' (Finset.mem_insert_of_mem he'))
        exact hsub _ fun e he ↦ by rw [← (Finset.mem_filter.mp he).2]; exact h e
      · intro h e
        have hem : e.val.1 ∈ Em := Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp e.property).2.1, Finset.mem_univ _⟩
        exact (Finset.dvd_prod_of_mem (s := Finset.univ.filter fun e' : P ↦ e'.1.1 = e.1.1) a (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)).trans (h e.val.1 hem)
    have hdvd_A2 : ∀ d : Fin k → ℕ, (∀ e : P, a e ∣ d e.val.2) ↔ (∀ l ∈ Em, A2 a l ∣ d l) := fun d ↦ by
      constructor
      · intro h l _
        have hsub : ∀ T : Finset P, (∀ e ∈ T, a e ∣ d l) → (∏ e ∈ T, a e) ∣ d l := fun T ↦ by
          induction T using Finset.induction_on with
          | empty => intro _; simp
          | @insert e T heT ih =>
            intro hT; rw [Finset.prod_insert heT]
            exact (Nat.coprime_prod_right_iff.mpr fun e' he' ↦ hcop_a e e' (fun hh ↦ heT (hh ▸ he')))
              |>.mul_dvd_of_dvd_of_dvd (hT e (Finset.mem_insert_self e T))
              (ih fun e' he' ↦ hT e' (Finset.mem_insert_of_mem he'))
        exact hsub _ fun e he ↦ by rw [← (Finset.mem_filter.mp he).2]; exact h e
      · intro h e
        have hem : e.val.2 ∈ Em := Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp e.property).2.2, Finset.mem_univ _⟩
        exact (Finset.dvd_prod_of_mem (s := Finset.univ.filter fun e' : P ↦ e'.1.2 = e.1.2) a (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)).trans (h e.val.2 hem)
    dsimp only [Fm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    have hiff : (d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
          (∀ i ∈ Em, u i ∣ d₁ i ∧ u i ∣ d₂ i)) ↔
        (d₁ m = 1 ∧ (∀ i ∈ Em, Nat.lcm (u i) (A1 a i) ∣ d₁ i)) ∧
        (d₂ m = 1 ∧ (∀ i ∈ Em, Nat.lcm (u i) (A2 a i) ∣ d₂ i)) := by
      constructor
      · rintro ⟨h1m, h2m, ha', hu'⟩
        exact ⟨⟨h1m, fun i hi ↦ Nat.lcm_dvd (hu' i hi).1 ((hdvd_A1 d₁).mp (fun e ↦ (ha' e).1) i hi)⟩,
               ⟨h2m, fun i hi ↦ Nat.lcm_dvd (hu' i hi).2 ((hdvd_A2 d₂).mp (fun e ↦ (ha' e).2) i hi)⟩⟩
      · rintro ⟨⟨h1m, hl1⟩, ⟨h2m, hl2⟩⟩
        have ha1 := (hdvd_A1 d₁).mpr fun i hi ↦ (Nat.dvd_lcm_right _ _).trans (hl1 i hi)
        have ha2 := (hdvd_A2 d₂).mpr fun i hi ↦ (Nat.dvd_lcm_right _ _).trans (hl2 i hi)
        exact ⟨h1m, h2m, fun e ↦ ⟨ha1 e, ha2 e⟩, fun i hi ↦
          ⟨(Nat.dvd_lcm_left _ _).trans (hl1 i hi), (Nat.dvd_lcm_left _ _).trans (hl2 i hi)⟩⟩
    by_cases hc : d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
        (∀ i ∈ Em, u i ∣ d₁ i ∧ u i ∣ d₂ i)
    · rcases hiff.mp hc with ⟨hc1, hc2⟩
      rw [ite_eq_left hc, ite_eq_left hc1, ite_eq_left hc2, Finset.prod_mul_distrib]; ring
    · rw [ite_eq_right hc]; split_ifs with hc1 hc2
      · exfalso; exact hc (hiff.mpr ⟨hc1, hc2⟩)
      · simp
      · simp
      · simp
  have hmain_eq : maynardS2mMain k R W N lam m =
      (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient W : ℝ) *
        ∑ a ∈ Aset, (∏ e : P, (μ (a e) : ℝ)) *
          ∑ u ∈ S.filter (fun u ↦ u m = 1), (∏ i ∈ Em, g2 (u i)) *
            (Fm (fun i ↦ Nat.lcm (u i) (A1 a i)) * Fm (fun i ↦ Nat.lcm (u i) (A2 a i))) := by
    rw [maynardS2mMain]; congr 1
    calc ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            (if d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
              lam d₁ * lam d₂ / ∏ i ∈ Em, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ) else 0)
        = ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ a ∈ Aset, ∑ u ∈ S.filter (fun u ↦ u m = 1),
            (if d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
                (∀ i ∈ Em, u i ∣ d₁ i ∧ u i ∣ d₂ i) then
              (∏ e : P, (μ (a e) : ℝ)) * (∏ i ∈ Em, g2 (u i)) *
                (lam d₁ * lam d₂ / ∏ i ∈ Em, (Nat.totient (d₁ i) : ℝ) * (Nat.totient (d₂ i) : ℝ))
              else 0) := Finset.sum_congr rfl fun d₁ h1 ↦ Finset.sum_congr rfl fun d₂ h2 ↦ by
            by_cases h12 : d₁ m = 1 ∧ d₂ m = 1
            · rw [show (if d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then
                  lam d₁ * lam d₂ / ∏ i ∈ Em, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ) else 0) =
                  (if (∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j)) then 1 else 0) *
                    (∏ i ∈ Em, (Nat.totient (Nat.lcm (d₁ i) (d₂ i)) : ℝ))⁻¹ * (lam d₁ * lam d₂) by
                  by_cases hc : ∀ i j : Fin k, i ≠ j → (d₁ i).Coprime (d₂ j) <;>
                    simp [h12, hc, div_eq_mul_inv, mul_comm],
                ← hcop_iff d₁ d₂ h1 h2 h12.1 h12.2, hgcd_inv d₁ d₂ h1 h2 h12.1 h12.2,
                Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u _ ↦ by
                by_cases ha : ∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2
                · by_cases hu : ∀ i ∈ Em, u i ∣ d₁ i ∧ u i ∣ d₂ i
                  · rw [ite_eq_left ha, ite_eq_left hu, ite_eq_left ⟨h12.1, h12.2, ha, hu⟩]; ring
                  · rw [ite_eq_left ha, ite_eq_right hu, ite_eq_right (fun h ↦ hu h.2.2.2)]; ring
                · rw [ite_eq_right ha, zero_mul, zero_mul, ite_eq_right (fun h ↦ ha h.2.2.1)]
            · rw [ite_eq_right (by tauto)]
              exact (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun u _ ↦
                ite_eq_right (by tauto)).symm
      _ = ∑ a ∈ Aset, (∏ e : P, (μ (a e) : ℝ)) *
            ∑ u ∈ S.filter (fun u ↦ u m = 1), (∏ i ∈ Em, g2 (u i)) *
              (∑ d₁ ∈ S, ∑ d₂ ∈ S,
                if d₁ m = 1 ∧ d₂ m = 1 ∧ (∀ e : P, a e ∣ d₁ e.val.1 ∧ a e ∣ d₂ e.val.2) ∧
                   (∀ i ∈ Em, u i ∣ d₁ i ∧ u i ∣ d₂ i) then
                  lam d₁ * lam d₂ / ∏ i ∈ Em, (Nat.totient (d₁ i) : ℝ) * (Nat.totient (d₂ i) : ℝ)
                else 0) := by
            have hswap : ∀ f : (Fin k → ℕ) → (Fin k → ℕ) → (P → ℕ) → (Fin k → ℕ) → ℝ,
                ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ a ∈ Aset, ∑ u ∈ S.filter (fun u ↦ u m = 1), f d₁ d₂ a u =
                ∑ a ∈ Aset, ∑ u ∈ S.filter (fun u ↦ u m = 1), ∑ d₁ ∈ S, ∑ d₂ ∈ S, f d₁ d₂ a u := by
              intro f
              calc _ = ∑ d₁ ∈ S, ∑ a ∈ Aset, ∑ d₂ ∈ S, ∑ u ∈ S.filter (fun u ↦ u m = 1), f d₁ d₂ a u :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = ∑ a ∈ Aset, ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ u ∈ S.filter (fun u ↦ u m = 1), f d₁ d₂ a u :=
                    Finset.sum_comm
                _ = ∑ a ∈ Aset, ∑ d₁ ∈ S, ∑ u ∈ S.filter (fun u ↦ u m = 1), ∑ d₂ ∈ S, f d₁ d₂ a u :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            rw [hswap]
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun u _ ↦
              Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ by
                split_ifs <;> ring
      _ = _ := Finset.sum_congr rfl fun a ha ↦ by
            congr 1; exact Finset.sum_congr rfl fun u hu ↦ by rw [hinner a u ha hu]
  have hFm_bound : ∀ s : Fin k → ℕ, s m = 1 →
      |Fm s| ≤ if s ∈ S then
        (2 : ℝ) ^ (k - 1) * M * Sφ * ∏ i ∈ Em, (s i : ℝ) / (Nat.totient (s i) : ℝ) ^ 2
      else 0 := fun s hsm ↦ by
    by_cases hsS : s ∈ S
    · rw [ite_eq_left hsS]
      have hFm_eq : Fm s =
          (∏ i ∈ Em, (μ (s i) : ℝ) * (s i : ℝ) / (Nat.totient (s i) : ℝ) ^ 2) *
            ∑ t ∈ S, if (∀ i ∈ Em, s i ∣ t i) then
              (∏ i ∈ Em, (μ (t i / s i) : ℝ) / (Nat.totient (t i / s i) : ℝ) ^ 2) *
                (y t / (Nat.totient (t m) : ℝ))
            else 0 := by
        have h1 : maynardYm k R W y m s = (∏ i ∈ Em, (μ (s i) : ℝ) * g2 (s i)) * Fm s := by
          rw [maynardYm, ite_eq_left ⟨hsS, hsm⟩]
        have h2 := maynardYm_eq_sum_y y m hsS hsm
        rw [h1] at h2
        have hmu_sq : ∀ i ∈ Em, (μ (s i) : ℝ) * (μ (s i) : ℝ) = 1 := fun i _ ↦
          moebius_sq_of_squarefree (squarefree_coord_of_mem_maynardSupport hsS i)
        have hg_pos : ∀ i ∈ Em, 0 < g2 (s i) := fun i _ ↦
          g2_pos_of_odd (odd_of_coprime_primorial (by omega) (coprime_W_coord_of_mem_maynardSupport hsS i))
        have hpref_ne : (∏ i ∈ Em, (μ (s i) : ℝ) * g2 (s i)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun i hi ↦ mul_ne_zero
            (fun h0 ↦ by have := hmu_sq i hi; rw [h0, zero_mul] at this; norm_num at this)
            (hg_pos i hi).ne'
        have hpref_eq :
            (∏ i ∈ Em, g2 (s i) * (s i : ℝ) / (Nat.totient (s i) : ℝ) ^ 2) =
            (∏ i ∈ Em, (μ (s i) : ℝ) * g2 (s i)) *
              (∏ i ∈ Em, (μ (s i) : ℝ) * (s i : ℝ) / (Nat.totient (s i) : ℝ) ^ 2) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          calc g2 (s i) * (s i : ℝ) / (Nat.totient (s i) : ℝ) ^ 2
              = ((μ (s i) : ℝ) * (μ (s i) : ℝ)) * (g2 (s i) * (s i : ℝ) / (Nat.totient (s i) : ℝ) ^ 2) := by
                rw [hmu_sq i hi, one_mul]
            _ = _ := by ring
        dsimp only at h2; rw [hpref_eq, mul_assoc] at h2
        exact mul_left_cancel₀ hpref_ne h2
      rw [hFm_eq, abs_mul]
      have hpref_le : |∏ i ∈ Em, (μ (s i) : ℝ) * (s i : ℝ) / (Nat.totient (s i) : ℝ) ^ 2| ≤
          ∏ i ∈ Em, (s i : ℝ) / (Nat.totient (s i) : ℝ) ^ 2 := by
        rw [Finset.abs_prod]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        rw [abs_div, abs_mul, abs_of_nonneg (a := (s i : ℝ)) (by positivity), abs_of_nonneg (a := (Nat.totient (s i) : ℝ) ^ 2) (by positivity)]
        have hmu : |(μ (s i) : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := s i)
        exact div_le_div_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hmu (by positivity)).trans_eq (one_mul _)) (by positivity)
      let T := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W
      have hsum_t_le :
          |∑ t ∈ S, if (∀ i ∈ Em, s i ∣ t i) then
              (∏ i ∈ Em, (μ (t i / s i) : ℝ) / (Nat.totient (t i / s i) : ℝ) ^ 2) *
                (y t / (Nat.totient (t m) : ℝ))
            else 0| ≤ (2 : ℝ) ^ (k - 1) * M * Sφ := by
        let ψ : (Fin k → ℕ) → (Fin k → ℕ) := fun t i ↦ if i = m then t m else t i / s i
        have hinj : Set.InjOn ψ (S.filter fun t ↦ ∀ i ∈ Em, s i ∣ t i) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
          funext i
          by_cases him : i = m
          · have := congrFun heq i; simpa [ψ, him] using this
          · have hi : i ∈ Em := Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩
            have h1 := Nat.mul_div_cancel' ((Finset.mem_filter.mp ht₁).2 i hi)
            have h2 := Nat.mul_div_cancel' ((Finset.mem_filter.mp ht₂).2 i hi)
            have hq := congrFun heq i; simp only [ψ, ite_eq_right him] at hq; rw [← h1, ← h2, hq]
        have hsub_box : (S.filter fun t ↦ ∀ i ∈ Em, s i ∣ t i).image ψ ⊆
            Fintype.piFinset (fun _ : Fin k ↦ T) := fun b hb ↦ by
          rcases Finset.mem_image.mp hb with ⟨t, ht, rfl⟩
          rcases Finset.mem_filter.mp ht with ⟨htS, hdvd⟩
          refine Fintype.mem_piFinset.mpr fun i ↦ ?_
          have ht_le : t i ≤ ⌊R⌋₊ :=
            (Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ (mem_maynardSupportFinset_iff.mp htS).1 j)
              (Finset.dvd_prod_of_mem t (Finset.mem_univ i))).trans
              (mem_maynardSupportFinset_iff.mp htS).2.1
          dsimp only [ψ]; split_ifs with him
          · subst him
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨(mem_maynardSupportFinset_iff.mp htS).1 i, ht_le⟩,
                squarefree_coord_of_mem_maynardSupport htS i,
                coprime_W_coord_of_mem_maynardSupport htS i⟩
          · have hi : i ∈ Em := Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩
            have hdiv : t i / s i ∣ t i := Nat.div_dvd_of_dvd (hdvd i hi)
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos
                  (Nat.le_of_dvd ((mem_maynardSupportFinset_iff.mp htS).1 i) (hdvd i hi))
                  ((mem_maynardSupportFinset_iff.mp hsS).1 i),
                (Nat.div_le_self _ _).trans ht_le⟩,
                (squarefree_coord_of_mem_maynardSupport htS i).squarefree_of_dvd hdiv,
                (coprime_W_coord_of_mem_maynardSupport htS i).coprime_dvd_left hdiv⟩
        have hbox_sum :
            ∑ b ∈ Fintype.piFinset (fun _ : Fin k ↦ T),
              (Nat.totient (b m) : ℝ)⁻¹ * ∏ i ∈ Em, (Nat.totient (b i) : ℝ)⁻¹ ^ 2 =
            Sφ * (∑ r ∈ T, (Nat.totient r : ℝ)⁻¹ ^ 2) ^ (k - 1) := by
          let f : Fin k → ℕ → ℝ := fun i r ↦
            if i = m then (Nat.totient r : ℝ)⁻¹ else (Nat.totient r : ℝ)⁻¹ ^ 2
          calc _ = ∑ b ∈ Fintype.piFinset (fun _ : Fin k ↦ T), ∏ i : Fin k, f i (b i) :=
                Finset.sum_congr rfl fun b _ ↦ by
                  rw [← Finset.prod_erase_mul Finset.univ (fun i ↦ f i (b i)) (Finset.mem_univ m)]
                  simp only [f, ↓reduceIte, mul_comm]
                  congr 1; exact Finset.prod_congr rfl fun i hi ↦ by
                    simp [ite_eq_right (Finset.mem_erase.mp hi).1]
            _ = ∏ i : Fin k, ∑ r ∈ T, f i r := (Finset.prod_univ_sum _ _).symm
            _ = (∑ r ∈ T, f m r) * ∏ i ∈ Em, ∑ r ∈ T, f i r := by
                rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ m), mul_comm]
            _ = Sφ * (∑ r ∈ T, (Nat.totient r : ℝ)⁻¹ ^ 2) ^ (k - 1) := by
                simp only [f, ↓reduceIte, Sφ, T]
                congr 1
                have heq : ∏ i ∈ Em, ∑ r ∈ T, (if i = m then (Nat.totient r : ℝ)⁻¹ else (Nat.totient r : ℝ)⁻¹ ^ 2) =
                    ∏ _i ∈ Em, ∑ r ∈ T, (Nat.totient r : ℝ)⁻¹ ^ 2 :=
                  Finset.prod_congr rfl fun i hi ↦ by simp [ite_eq_right (Finset.mem_erase.mp hi).1]
                rw [heq, Finset.prod_const, show Em.card = k - 1 by simp [Em]]
        calc |∑ t ∈ S, _|
            ≤ ∑ t ∈ S.filter (fun t ↦ ∀ i ∈ Em, s i ∣ t i),
                M * ((Nat.totient (t m) : ℝ)⁻¹ * ∏ i ∈ Em, (Nat.totient (t i / s i) : ℝ)⁻¹ ^ 2) := by
              rw [Finset.sum_filter]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
              split_ifs
              · rw [abs_mul, Finset.abs_prod, abs_div,
                  abs_of_nonneg (a := (Nat.totient (t m) : ℝ)) (by positivity)]
                have hprod_le : ∏ i ∈ Em, |(μ (t i / s i) : ℝ) / (Nat.totient (t i / s i) : ℝ) ^ 2| ≤
                    ∏ i ∈ Em, (Nat.totient (t i / s i) : ℝ)⁻¹ ^ 2 :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
                    rw [abs_div, abs_of_nonneg (a := (Nat.totient (t i / s i) : ℝ) ^ 2) (by positivity),
                      div_eq_mul_inv, inv_pow]
                    exact (mul_le_mul_of_nonneg_right
                      (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := t i / s i))
                      (by positivity)).trans_eq (one_mul _)
                calc (∏ i ∈ Em, |(μ (t i / s i) : ℝ) / (Nat.totient (t i / s i) : ℝ) ^ 2|) *
                        (|y t| / (Nat.totient (t m) : ℝ))
                      ≤ (∏ i ∈ Em, (Nat.totient (t i / s i) : ℝ)⁻¹ ^ 2) *
                          (M / (Nat.totient (t m) : ℝ)) :=
                        mul_le_mul hprod_le (div_le_div_of_nonneg_right (hy t ht) (by positivity))
                          (by positivity) (by positivity)
                  _ = M * ((Nat.totient (t m) : ℝ)⁻¹ * ∏ i ∈ Em, (Nat.totient (t i / s i) : ℝ)⁻¹ ^ 2) := by
                        rw [div_eq_mul_inv]; ring
              · simp
          _ = M * ∑ b ∈ (S.filter fun t ↦ ∀ i ∈ Em, s i ∣ t i).image ψ,
                (Nat.totient (b m) : ℝ)⁻¹ * ∏ i ∈ Em, (Nat.totient (b i) : ℝ)⁻¹ ^ 2 := by
              rw [Finset.sum_image hinj, ← Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
              simp only [ψ, ↓reduceIte]; congr 1
              exact Finset.prod_congr rfl fun i hi ↦ by simp [ite_eq_right (Finset.mem_erase.mp hi).1]
          _ ≤ M * (Sφ * (∑ r ∈ T, (Nat.totient r : ℝ)⁻¹ ^ 2) ^ (k - 1)) := by
              rw [← hbox_sum]
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ ↦ by positivity) hM
          _ ≤ M * (Sφ * (2 : ℝ) ^ (k - 1)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
                  (sum_sqfree_inv_totient_sq_le_two (M := ⌊R⌋₊) hD) (k - 1))
                (Finset.sum_nonneg fun _ _ ↦ by positivity)) hM
          _ = (2 : ℝ) ^ (k - 1) * M * Sφ := by ring
      calc _ ≤ (∏ i ∈ Em, (s i : ℝ) / (Nat.totient (s i) : ℝ) ^ 2) * ((2 : ℝ) ^ (k - 1) * M * Sφ) :=
            mul_le_mul hpref_le hsum_t_le (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
        _ = _ := by ring
    · rw [ite_eq_right hsS]
      have h0 : Fm s = 0 := Finset.sum_eq_zero fun d hd ↦ by
        rw [ite_eq_right]; rintro ⟨hdm, hdvd⟩
        apply hsS
        refine dvd_mem_maynardSupport hd (fun i ↦ ?_) (fun i ↦ ?_)
        · by_cases him : i = m
          · rw [him, hsm]
          · exact Nat.pos_of_dvd_of_pos (hdvd i (Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩))
              ((mem_maynardSupportFinset_iff.mp hd).1 i)
        · by_cases him : i = m
          · rw [him, hsm, hdm]
          · exact hdvd i (Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩)
      rw [h0, abs_zero]
  let a1 : P → ℕ := fun _ ↦ 1
  have hterm_a1 :
      ∑ u ∈ S.filter (fun u ↦ u m = 1), (∏ i ∈ Em, g2 (u i)) *
        (Fm (fun i ↦ Nat.lcm (u i) (A1 a1 i)) * Fm (fun i ↦ Nat.lcm (u i) (A2 a1 i))) =
      ∑ r ∈ S, if r m = 1 then (maynardYm k R W y m r) ^ 2 / ∏ i ∈ Em, g2 (r i) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    by_cases hum : u m = 1
    · rw [ite_eq_left hum, ite_eq_left hum]
      have hA1 : ∀ i, Nat.lcm (u i) (A1 a1 i) = u i := fun i ↦ by simp [A1, a1]
      have hA2 : ∀ i, Nat.lcm (u i) (A2 a1 i) = u i := fun i ↦ by simp [A2, a1]
      simp_rw [hA1, hA2]
      rw [maynardYm, ite_eq_left ⟨hu, hum⟩, mul_pow]; dsimp only [Em, Fm]
      have hmu_sq : (∏ i ∈ Em, (μ (u i) : ℝ) * g2 (u i)) ^ 2 = (∏ i ∈ Em, g2 (u i)) ^ 2 := by
        rw [Finset.prod_mul_distrib, mul_pow]
        have h1 : (∏ i ∈ Em, (μ (u i) : ℝ)) ^ 2 = 1 := by
          rw [sq, ← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun i _ ↦
            moebius_sq_of_squarefree (squarefree_coord_of_mem_maynardSupport hu i)
        rw [h1, one_mul]
      have hg_ne : (∏ i ∈ Em, g2 (u i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
        (g2_pos_of_odd (odd_of_coprime_primorial (by omega) (coprime_W_coord_of_mem_maynardSupport hu i))).ne'
      rw [hmu_sq, show Fm u * Fm u = (Fm u) ^ 2 by ring]
      have hFm_def : (∑ x ∈ maynardSupportFinset k R W,
          if x m = 1 ∧ ∀ i ∈ Finset.univ.erase m, u i ∣ x i then
            maynardLambda k R W y x / ∏ i ∈ Finset.univ.erase m, (Nat.totient (x i) : ℝ)
          else 0) = Fm u := rfl
      rw [hFm_def]
      change (∏ i ∈ Em, g2 (u i)) * (Fm u) ^ 2 = (∏ i ∈ Em, g2 (u i)) ^ 2 * (Fm u) ^ 2 / ∏ i ∈ Em, g2 (u i)
      field_simp [hg_ne]
    · rw [ite_eq_right hum, ite_eq_right hum]
  have hterm_bound : ∀ a ∈ Aset,
      |(∏ e : P, (μ (a e) : ℝ)) *
        ∑ u ∈ S.filter (fun u ↦ u m = 1), (∏ i ∈ Em, g2 (u i)) *
          (Fm (fun i ↦ Nat.lcm (u i) (A1 a i)) * Fm (fun i ↦ Nat.lcm (u i) (A2 a i)))| ≤
      ((2 : ℝ) ^ (k - 1) * M * Sφ) ^ 2 * (2 * Sφ) ^ (k - 1) * ∏ e : P, (g2 (a e))⁻¹ ^ 2 := fun a ha ↦ by
    have hsq_a := (Finset.mem_filter.mp ha).2.1
    have hcop_aW := (Finset.mem_filter.mp ha).2.2
    have hcop_a : ∀ e₁ e₂ : P, e₁ ≠ e₂ → (a e₁).Coprime (a e₂) := fun e₁ e₂ hne ↦ by
      have hmul : a e₁ * a e₂ ∣ ∏ e : P, a e := by
        rw [← Finset.prod_erase_mul Finset.univ a (Finset.mem_univ e₁),
          ← Finset.prod_erase_mul (Finset.univ.erase e₁) a (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e₂⟩)]
        exact ⟨∏ e ∈ (Finset.univ.erase e₁).erase e₂, a e, by ring⟩
      exact (Nat.squarefree_mul_iff.mp (hsq_a.squarefree_of_dvd hmul)).1
    have hmu_le : |∏ e : P, (μ (a e) : ℝ)| ≤ 1 := by
      rw [Finset.abs_prod]
      have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun e : P ↦ |(μ (a e) : ℝ)|)
        (g := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ abs_nonneg _) fun e _ ↦ by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a e)
      rwa [Finset.prod_const_one] at h
    have hprod_g2_A1 : ∏ i ∈ Em, (g2 (A1 a i))⁻¹ = ∏ e : P, (g2 (a e))⁻¹ := by
      have hfac : ∀ i ∈ Em, (g2 (A1 a i))⁻¹ =
          ∏ e ∈ Finset.univ.filter (fun e : P ↦ e.val.1 = i), (g2 (a e))⁻¹ := fun i _ ↦ by
        have hmul : ∀ U : Finset P, g2 (∏ e ∈ U, a e) = ∏ e ∈ U, g2 (a e) := fun U ↦ by
          induction U using Finset.induction_on with
          | empty => simp [g2_one]
          | @insert e U heU ih =>
            have hpa : a e ≠ 0 :=
              Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 e)).1
            have hpU : ∏ e' ∈ U, a e' ≠ 0 := (Finset.prod_pos fun e' _ ↦
              (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 e')).1).ne'
            rw [Finset.prod_insert heU, Finset.prod_insert heU,
              g2_mul_of_coprime hpa hpU (Nat.coprime_prod_right_iff.mpr fun e' he' ↦
                hcop_a e e' fun h ↦ heU (h ▸ he')), ih]
        dsimp only [A1]; rw [hmul, Finset.prod_inv_distrib]
      rw [Finset.prod_congr rfl hfac]
      exact Finset.prod_fiberwise_of_maps_to
        (fun e _ ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp e.property).2.1, Finset.mem_univ _⟩) _
    have hprod_g2_A2 : ∏ i ∈ Em, (g2 (A2 a i))⁻¹ = ∏ e : P, (g2 (a e))⁻¹ := by
      have hfac : ∀ i ∈ Em, (g2 (A2 a i))⁻¹ =
          ∏ e ∈ Finset.univ.filter (fun e : P ↦ e.val.2 = i), (g2 (a e))⁻¹ := fun i _ ↦ by
        have hmul : ∀ U : Finset P, g2 (∏ e ∈ U, a e) = ∏ e ∈ U, g2 (a e) := fun U ↦ by
          induction U using Finset.induction_on with
          | empty => simp [g2_one]
          | @insert e U heU ih =>
            have hpa : a e ≠ 0 :=
              Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 e)).1
            have hpU : ∏ e' ∈ U, a e' ≠ 0 := (Finset.prod_pos fun e' _ ↦
              (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ha).1 e')).1).ne'
            rw [Finset.prod_insert heU, Finset.prod_insert heU,
              g2_mul_of_coprime hpa hpU (Nat.coprime_prod_right_iff.mpr fun e' he' ↦
                hcop_a e e' fun h ↦ heU (h ▸ he')), ih]
        dsimp only [A2]; rw [hmul, Finset.prod_inv_distrib]
      rw [Finset.prod_congr rfl hfac]
      exact Finset.prod_fiberwise_of_maps_to
        (fun e _ ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp e.property).2.2, Finset.mem_univ _⟩) _
    let T := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W
    have hsum_u_le : ∑ u ∈ S.filter (fun u ↦ u m = 1), ∏ i ∈ Em, (u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2 ≤
        (2 * Sφ) ^ (k - 1) := by
      have hinj : Set.InjOn (fun u : Fin k → ℕ ↦ fun i : Em ↦ u i.val) (S.filter fun u ↦ u m = 1) :=
        fun u₁ h1 u₂ h2 heq ↦ by
          funext i
          by_cases him : i = m
          · rw [him, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
          · exact congrFun heq ⟨i, Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩⟩
      have hsub : (S.filter fun u ↦ u m = 1).image (fun u (i : Em) ↦ u i.val) ⊆
          Fintype.piFinset (fun _ : Em ↦ T) := fun f hf ↦ by
        rcases Finset.mem_image.mp hf with ⟨u, hu, rfl⟩
        have huS := (Finset.mem_filter.mp hu).1
        refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(mem_maynardSupportFinset_iff.mp huS).1 i.val,
            (Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ (mem_maynardSupportFinset_iff.mp huS).1 j)
              (Finset.dvd_prod_of_mem u (Finset.mem_univ i.val))).trans
              (mem_maynardSupportFinset_iff.mp huS).2.1⟩,
            squarefree_coord_of_mem_maynardSupport huS i.val,
            coprime_W_coord_of_mem_maynardSupport huS i.val⟩
      calc _ = ∑ f ∈ (S.filter fun u ↦ u m = 1).image (fun u (i : Em) ↦ u i.val),
                ∏ i : Em, (f i : ℝ) / (Nat.totient (f i) : ℝ) ^ 2 := by
              rw [Finset.sum_image hinj]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              exact (Finset.prod_coe_sort Em fun i ↦ (u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2).symm
        _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Em ↦ T), ∏ i : Em, (f i : ℝ) / (Nat.totient (f i) : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
        _ = (∑ r ∈ T, (r : ℝ) / (Nat.totient r : ℝ) ^ 2) ^ (k - 1) := by
            rw [← Finset.prod_univ_sum (t := fun _ : Em ↦ T) (f := fun _ r ↦ (r : ℝ) / (Nat.totient r : ℝ) ^ 2)]; simp [Em]
        _ ≤ (2 * Sφ) ^ (k - 1) := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (sum_sqfree_self_div_totient_sq_le_two_mul (M := ⌊R⌋₊) hD) (k - 1)
    rw [abs_mul]
    calc |∏ e : P, (μ (a e) : ℝ)| * |∑ u ∈ S.filter (fun u ↦ u m = 1), _|
        ≤ 1 * ∑ u ∈ S.filter (fun u ↦ u m = 1), (∏ i ∈ Em, g2 (u i)) *
            (|Fm (fun i ↦ Nat.lcm (u i) (A1 a i))| * |Fm (fun i ↦ Nat.lcm (u i) (A2 a i))|) :=
          mul_le_mul hmu_le ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u hu ↦ by
            have huS := (Finset.mem_filter.mp hu).1
            rw [abs_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
              (g2_pos_of_odd (odd_of_coprime_primorial (by omega)
                (coprime_W_coord_of_mem_maynardSupport huS i))).le)]))
            (abs_nonneg _) zero_le_one
      _ ≤ ∑ u ∈ S.filter (fun u ↦ u m = 1),
            ((2 : ℝ) ^ (k - 1) * M * Sφ) ^ 2 * (∏ e : P, (g2 (a e))⁻¹ ^ 2) *
              ∏ i ∈ Em, (u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2 := by
          rw [one_mul]
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have huS := (Finset.mem_filter.mp hu).1
          have hum := (Finset.mem_filter.mp hu).2
          have hb1 := hFm_bound (fun i ↦ Nat.lcm (u i) (A1 a i)) (by simp [hum, hA1m])
          have hb2 := hFm_bound (fun i ↦ Nat.lcm (u i) (A2 a i)) (by simp [hum, hA2m])
          by_cases hu1 : (fun i ↦ Nat.lcm (u i) (A1 a i)) ∈ S <;>
            by_cases hu2 : (fun i ↦ Nat.lcm (u i) (A2 a i)) ∈ S
          · rw [ite_eq_left hu1] at hb1; rw [ite_eq_left hu2] at hb2
            have hc1 : ∀ i ∈ Em, (u i).Coprime (A1 a i) := fun i _ ↦
              Nat.coprime_prod_right_iff.mpr fun e he ↦ by
                have h1 : e.val.1 = i := (Finset.mem_filter.mp he).2
                have hne : i ≠ e.val.2 := h1 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp e.property).1).2
                have hc : (Nat.lcm (u i) (A2 a i)).Coprime (Nat.lcm (u e.val.2) (A2 a e.val.2)) :=
                  coprime_coords_of_mem_maynardSupport hu2 hne
                have hdvd : a e ∣ A2 a e.val.2 :=
                  Finset.dvd_prod_of_mem (s := Finset.univ.filter fun e' : P ↦ e'.val.2 = e.val.2) a
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
                exact hc.coprime_dvd_left (Nat.dvd_lcm_left _ _)
                  |>.coprime_dvd_right (hdvd.trans (Nat.dvd_lcm_right _ _))
            have hc2 : ∀ i ∈ Em, (u i).Coprime (A2 a i) := fun i _ ↦
              Nat.coprime_prod_right_iff.mpr fun e he ↦ by
                have h2 : e.val.2 = i := (Finset.mem_filter.mp he).2
                have hne : i ≠ e.val.1 := h2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp e.property).1).2.symm
                have hc : (Nat.lcm (u i) (A1 a i)).Coprime (Nat.lcm (u e.val.1) (A1 a e.val.1)) :=
                  coprime_coords_of_mem_maynardSupport hu1 hne
                have hdvd : a e ∣ A1 a e.val.1 :=
                  Finset.dvd_prod_of_mem (s := Finset.univ.filter fun e' : P ↦ e'.val.1 = e.val.1) a
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
                exact hc.coprime_dvd_left (Nat.dvd_lcm_left _ _)
                  |>.coprime_dvd_right (hdvd.trans (Nat.dvd_lcm_right _ _))
            have hfac_uA : ∀ (A : Fin k → ℕ), (∀ i ∈ Em, (u i).Coprime (A i)) →
                (∀ i ∈ Em, Squarefree (A i) ∧ (A i).Coprime W) →
                (∏ i ∈ Em, (Nat.lcm (u i) (A i) : ℝ) / (Nat.totient (Nat.lcm (u i) (A i)) : ℝ) ^ 2) ≤
                (∏ i ∈ Em, (u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2) * ∏ i ∈ Em, (g2 (A i))⁻¹ :=
              fun A hc hsqc ↦ by
                rw [← Finset.prod_mul_distrib]
                refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
                rw [(hc i hi).lcm_eq_mul, Nat.totient_mul (hc i hi), Nat.cast_mul, Nat.cast_mul,
                  mul_pow, show ((u i : ℝ) * (A i : ℝ)) / ((Nat.totient (u i) : ℝ) ^ 2 * (Nat.totient (A i) : ℝ) ^ 2) =
                    ((u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2) * ((A i : ℝ) / (Nat.totient (A i) : ℝ) ^ 2) by ring]
                exact mul_le_mul_of_nonneg_left
                  (self_div_totient_sq_le_inv_g2 (hsqc i hi).1
                    (odd_of_coprime_primorial (by omega) (hsqc i hi).2))
                  (by positivity)
            have hA1_sq : ∀ i ∈ Em, Squarefree (A1 a i) ∧ (A1 a i).Coprime W := fun i _ ↦
              have hd : A1 a i ∣ ∏ e : P, a e :=
                Finset.prod_dvd_prod_of_subset _ _ a (Finset.filter_subset _ _)
              ⟨hsq_a.squarefree_of_dvd hd, hcop_aW.coprime_dvd_left hd⟩
            have hA2_sq : ∀ i ∈ Em, Squarefree (A2 a i) ∧ (A2 a i).Coprime W := fun i _ ↦
              have hd : A2 a i ∣ ∏ e : P, a e :=
                Finset.prod_dvd_prod_of_subset _ _ a (Finset.filter_subset _ _)
              ⟨hsq_a.squarefree_of_dvd hd, hcop_aW.coprime_dvd_left hd⟩
            have hgu_le1 : ∏ i ∈ Em, g2 (u i) * (u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2 ≤ 1 := by
              have h := Finset.prod_le_prod₀ (s := Em)
                (f := fun i ↦ g2 (u i) * (u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2)
                (g := fun _ ↦ (1 : ℝ))
                (fun i _ ↦ div_nonneg (mul_nonneg (g2_pos_of_odd
                  (odd_of_coprime_primorial (by omega) (coprime_W_coord_of_mem_maynardSupport huS i))).le
                  (by positivity)) (by positivity))
                fun i _ ↦ g2_mul_self_div_totient_sq_le_one
                  (squarefree_coord_of_mem_maynardSupport huS i)
                  (odd_of_coprime_primorial (by omega) (coprime_W_coord_of_mem_maynardSupport huS i))
              rwa [Finset.prod_const_one] at h
            have hgu_le1' : (∏ i ∈ Em, g2 (u i)) * (∏ i ∈ Em, (u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2) ≤ 1 := by
              rw [← Finset.prod_mul_distrib]
              simpa [mul_div_assoc] using hgu_le1
            have hgA_sq : (∏ e : P, (g2 (a e))⁻¹) * (∏ e : P, (g2 (a e))⁻¹) =
                ∏ e : P, (g2 (a e))⁻¹ ^ 2 := by
              rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
            calc (∏ i ∈ Em, g2 (u i)) * (|Fm (fun i ↦ Nat.lcm (u i) (A1 a i))| * |Fm (fun i ↦ Nat.lcm (u i) (A2 a i))|)
                ≤ (∏ i ∈ Em, g2 (u i)) *
                    (((2 : ℝ) ^ (k - 1) * M * Sφ *
                        ((∏ i ∈ Em, (u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2) * ∏ i ∈ Em, (g2 (A1 a i))⁻¹)) *
                     ((2 : ℝ) ^ (k - 1) * M * Sφ *
                        ((∏ i ∈ Em, (u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2) * ∏ i ∈ Em, (g2 (A2 a i))⁻¹))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul (hb1.trans (mul_le_mul_of_nonneg_left (hfac_uA (A1 a) hc1 hA1_sq) (by positivity)))
                      (hb2.trans (mul_le_mul_of_nonneg_left (hfac_uA (A2 a) hc2 hA2_sq) (by positivity)))
                      (abs_nonneg _)
                      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) hM)
                          (Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)))
                        (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
                          (Finset.prod_nonneg fun i hi ↦ inv_nonneg.mpr
                            (g2_pos_of_odd (odd_of_coprime_primorial (by omega) (hA1_sq i hi).2)).le))))
                    (Finset.prod_nonneg fun i _ ↦ (g2_pos_of_odd (odd_of_coprime_primorial (by omega)
                      (coprime_W_coord_of_mem_maynardSupport huS i))).le)
              _ = ((2 : ℝ) ^ (k - 1) * M * Sφ) ^ 2 *
                    ((∏ e : P, (g2 (a e))⁻¹) * (∏ e : P, (g2 (a e))⁻¹)) *
                    ((∏ i ∈ Em, g2 (u i)) * (∏ i ∈ Em, (u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2)) *
                    (∏ i ∈ Em, (u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2) := by
                  rw [hprod_g2_A1, hprod_g2_A2]; ring
              _ ≤ ((2 : ℝ) ^ (k - 1) * M * Sφ) ^ 2 * (∏ e : P, (g2 (a e))⁻¹ ^ 2) * 1 *
                    (∏ i ∈ Em, (u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2) := by
                  rw [hgA_sq]; gcongr
              _ = _ := by ring
          · rw [ite_eq_right hu2] at hb2
            have : |Fm (fun i ↦ Nat.lcm (u i) (A2 a i))| = 0 := le_antisymm hb2 (abs_nonneg _)
            rw [this, mul_zero, mul_zero]; positivity
          · rw [ite_eq_right hu1] at hb1
            have : |Fm (fun i ↦ Nat.lcm (u i) (A1 a i))| = 0 := le_antisymm hb1 (abs_nonneg _)
            rw [this, zero_mul, mul_zero]; positivity
          · rw [ite_eq_right hu1] at hb1
            have : |Fm (fun i ↦ Nat.lcm (u i) (A1 a i))| = 0 := le_antisymm hb1 (abs_nonneg _)
            rw [this, zero_mul, mul_zero]; positivity
      _ = ((2 : ℝ) ^ (k - 1) * M * Sφ) ^ 2 * (∏ e : P, (g2 (a e))⁻¹ ^ 2) *
            ∑ u ∈ S.filter (fun u ↦ u m = 1), ∏ i ∈ Em, (u i : ℝ) / (Nat.totient (u i) : ℝ) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ _ := by
          calc _ ≤ ((2 : ℝ) ^ (k - 1) * M * Sφ) ^ 2 * (∏ e : P, (g2 (a e))⁻¹ ^ 2) * (2 * Sφ) ^ (k - 1) :=
                mul_le_mul_of_nonneg_left hsum_u_le
                  (mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
            _ = _ := by ring
  by_cases hR1 : 1 ≤ ⌊R⌋₊
  · have hsum_diff :
        maynardS2mMain k R W N lam m - maynardS2mDiag k R W N y m =
        (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient W : ℝ) *
          ∑ a ∈ Aset.erase a1, (∏ e : P, (μ (a e) : ℝ)) *
            ∑ u ∈ S.filter (fun u ↦ u m = 1), (∏ i ∈ Em, g2 (u i)) *
              (Fm (fun i ↦ Nat.lcm (u i) (A1 a i)) * Fm (fun i ↦ Nat.lcm (u i) (A2 a i))) := by
      have ha1_m : a1 ∈ Aset := Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩, by simp [a1], by simp [a1]⟩
      rw [hmain_eq, maynardS2mDiag, ← mul_sub, ← Finset.add_sum_erase Aset _ ha1_m]
      have h1 : (∏ e : P, (μ (a1 e) : ℝ)) = 1 := by simp [a1]
      rw [h1, one_mul, hterm_a1, add_sub_cancel_left]
    rw [hsum_diff, abs_mul, abs_of_nonneg (by positivity)]
    have htail_a : ∑ a ∈ Aset.erase a1, ∏ e : P, (g2 (a e))⁻¹ ^ 2 ≤
        2 * ((k * k : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) := by
      let T := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W
      let T1 := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ 1 < r ∧ Squarefree r ∧ r.Coprime W
      have hsub_A : Aset ⊆ Fintype.piFinset fun _ : P ↦ T := fun a ha ↦
        Fintype.mem_piFinset.mpr fun e ↦ by
          rcases Finset.mem_filter.mp ha with ⟨hmem, hsq, hcop⟩
          exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hmem e,
            hsq.squarefree_of_dvd (Finset.dvd_prod_of_mem a (Finset.mem_univ e)),
            hcop.coprime_dvd_left (Finset.dvd_prod_of_mem a (Finset.mem_univ e))⟩
      have ha1_box : a1 ∈ Fintype.piFinset fun _ : P ↦ T :=
        Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩, squarefree_one, Nat.coprime_one_left W⟩
      have hsumT : ∑ r ∈ T, (g2 r)⁻¹ ^ 2 ≤ 1 + 2 / Real.sqrt (D₀ : ℝ) := by
        have hsubT : T ⊆ insert 1 T1 := fun r hr ↦ by
          rcases Finset.mem_filter.mp hr with ⟨hI, hsq, hcop⟩
          by_cases h1 : r = 1
          · subst h1; exact Finset.mem_insert_self 1 T1
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
              ⟨hI, by have := (Finset.mem_Icc.mp hI).1; omega, hsq, hcop⟩)
        calc ∑ r ∈ T, (g2 r)⁻¹ ^ 2
            ≤ ∑ r ∈ insert 1 T1, (g2 r)⁻¹ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubT fun _ _ _ ↦ by positivity
          _ = 1 + ∑ r ∈ T1, (g2 r)⁻¹ ^ 2 := by
              rw [Finset.sum_insert (by simp [T1]), g2_one]; norm_num
          _ ≤ 1 + 2 / Real.sqrt (D₀ : ℝ) := by
              linarith [sum_sqfree_gt_one_inv_g2_sq_le (M := ⌊R⌋₊) hD]
      have hcardP : Fintype.card P ≤ k * k := by
        rw [Fintype.card_coe]
        calc P.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card :=
              Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          _ = k * k := by simp [Fintype.card_prod]
      calc ∑ a ∈ Aset.erase a1, ∏ e : P, (g2 (a e))⁻¹ ^ 2
          ≤ ∑ a ∈ (Fintype.piFinset fun _ : P ↦ T).erase a1, ∏ e : P, (g2 (a e))⁻¹ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase a1 hsub_A)
              fun _ _ _ ↦ by positivity
        _ = (∑ a ∈ Fintype.piFinset fun _ : P ↦ T, ∏ e : P, (g2 (a e))⁻¹ ^ 2) - 1 := by
            have := Finset.add_sum_erase (Fintype.piFinset fun _ : P ↦ T)
              (fun a ↦ ∏ e : P, (g2 (a e))⁻¹ ^ 2) ha1_box
            have ha1v : (∏ e : P, (g2 (a1 e))⁻¹ ^ 2) = 1 := by simp [a1, g2_one]
            linarith
        _ = (∑ r ∈ T, (g2 r)⁻¹ ^ 2) ^ Fintype.card P - 1 := by
            rw [← Finset.prod_univ_sum (t := fun _ : P ↦ T) (f := fun _ r ↦ (g2 r)⁻¹ ^ 2)]; simp
        _ ≤ (1 + 2 / Real.sqrt (D₀ : ℝ)) ^ Fintype.card P - 1 := by
            linarith [pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsumT (Fintype.card P)]
        _ ≤ 2 * (Fintype.card P : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) :=
            add_one_pow_sub_one_le (by positivity)
              ((mul_le_mul_of_nonneg_right (by exact_mod_cast hcardP : (Fintype.card P : ℝ) ≤ ((k * k : ℕ) : ℝ)) (div_nonneg (by norm_num) (Real.sqrt_nonneg _))).trans
                (by simpa using hsmall))
        _ ≤ 2 * ((k * k : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hcardP) (by norm_num)) (by positivity)
    calc _ ≤ (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient W : ℝ) *
              ∑ a ∈ Aset.erase a1,
                ((2 : ℝ) ^ (k - 1) * M * Sφ) ^ 2 * (2 * Sφ) ^ (k - 1) * ∏ e : P, (g2 (a e))⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun a ha ↦ hterm_bound a (Finset.mem_of_mem_erase ha)))
            (by positivity)
      _ = (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient W : ℝ) *
            ((2 : ℝ) ^ (k - 1) * M * Sφ) ^ 2 * (2 * Sφ) ^ (k - 1) *
            ∑ a ∈ Aset.erase a1, ∏ e : P, (g2 (a e))⁻¹ ^ 2 := by
          rw [← Finset.mul_sum]; ring
      _ ≤ _ :=
        have hSφ_nn : 0 ≤ Sφ := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
        mul_le_mul_of_nonneg_left htail_a
          (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
            (pow_nonneg (mul_nonneg (by norm_num) hSφ_nn) _))
  · have hS_empty : S = ∅ := by
      ext d; simp only [Finset.notMem_empty, iff_false]
      intro hd
      rcases mem_maynardSupportFinset_iff.mp hd with ⟨h1, hR, _, _⟩
      have hpos : 1 ≤ ∏ i : Fin k, d i := Nat.succ_le_of_lt (Finset.prod_pos fun i _ ↦ h1 i)
      omega
    have h0 : maynardS2mMain k R W N lam m = 0 := by
      unfold maynardS2mMain; simp [show maynardSupportFinset k R W = ∅ from hS_empty]
    have h0' : maynardS2mDiag k R W N y m = 0 := by
      unfold maynardS2mDiag; simp [show maynardSupportFinset k R W = ∅ from hS_empty]
    rw [h0, h0', sub_self, abs_zero]
    have hSφ_nn : 0 ≤ Sφ := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
      (pow_nonneg (mul_nonneg (by norm_num) hSφ_nn) _))
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (div_nonneg (by norm_num) (Real.sqrt_nonneg _)))

/-- Explicit finite quantitative lower bound relating `maynardS2mDiag` directly to the squared
fiber sums of `y` (cf. Maynard 2015, Lemma 5.3 and Eq. (5.30); unlike Maynard's asymptotic
estimate, this theorem proves an explicit non-asymptotic lower bound). -/
theorem maynardS2mDiag_lower_bound {k D₀ : ℕ} {R : ℝ} (hD : 6 ≤ D₀)
    (y : (Fin k → ℕ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hy : ∀ r ∈ maynardSupportFinset k R (primorial D₀), |y r| ≤ M)
    (hsmall : (k : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) ≤ 1) (N : ℕ) (m : Fin k) :
    let W := primorial D₀
    let S := maynardSupportFinset k R W
    let Sφ := ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r ↦ Squarefree r ∧ r.Coprime W),
      (Nat.totient r : ℝ)⁻¹
    let ε := 2 * (k : ℝ) / (D₀ : ℝ) + 4 * (k : ℝ) / Real.sqrt (D₀ : ℝ)
    (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) / (Nat.totient W : ℝ) *
      ((∑ r ∈ S.filter (fun r ↦ r m = 1),
          (∑ t ∈ S, if (∀ i ∈ Finset.univ.erase m, t i = r i) then
            y t / (Nat.totient (t m) : ℝ) else 0) ^ 2 /
          ∏ i ∈ Finset.univ.erase m, (Nat.totient (r i) : ℝ)) -
        2 * ε * M ^ 2 * Sφ ^ 2 * (2 * Sφ) ^ (k - 1)) ≤
      maynardS2mDiag k R W N y m := by
  intro W S Sφ ε
  let Em : Finset (Fin k) := Finset.univ.erase m
  let T := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W
  let T1 := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ 1 < r ∧ Squarefree r ∧ r.Coprime W
  rw [maynardS2mDiag, ← Finset.sum_filter]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hSφ_nn : 0 ≤ Sφ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsum_inv_g2 : ∑ r ∈ S.filter (fun r ↦ r m = 1), (∏ i ∈ Em, g2 (r i))⁻¹ ≤ (2 * Sφ) ^ (k - 1) := by
    have hinj : Set.InjOn (fun r : Fin k → ℕ ↦ fun i : Em ↦ r i.val) (S.filter fun r ↦ r m = 1) :=
      fun r₁ h1 r₂ h2 heq ↦ by
        funext i
        by_cases him : i = m
        · rw [him, (Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
        · exact congrFun heq ⟨i, Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩⟩
    have hsub : (S.filter fun r ↦ r m = 1).image (fun r (i : Em) ↦ r i.val) ⊆
        Fintype.piFinset (fun _ : Em ↦ T) := fun f hf ↦ by
      rcases Finset.mem_image.mp hf with ⟨r, hr, rfl⟩
      have hrS := (Finset.mem_filter.mp hr).1
      refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(mem_maynardSupportFinset_iff.mp hrS).1 i.val,
          (Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ (mem_maynardSupportFinset_iff.mp hrS).1 j)
            (Finset.dvd_prod_of_mem r (Finset.mem_univ i.val))).trans
            (mem_maynardSupportFinset_iff.mp hrS).2.1⟩,
          squarefree_coord_of_mem_maynardSupport hrS i.val,
          coprime_W_coord_of_mem_maynardSupport hrS i.val⟩
    calc _ = ∑ f ∈ (S.filter fun r ↦ r m = 1).image (fun r (i : Em) ↦ r i.val),
              ∏ i : Em, (g2 (f i))⁻¹ := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← Finset.prod_inv_distrib]
            exact (Finset.prod_coe_sort Em fun i ↦ (g2 (r i))⁻¹).symm
      _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Em ↦ T), ∏ i : Em, (g2 (f i))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun f hf _ ↦
            Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr
              (g2_pos_of_odd (odd_of_coprime_primorial (by omega)
                (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hf i)).2.2)).le
      _ = (∑ r ∈ T, (g2 r)⁻¹) ^ (k - 1) := by
          rw [← Finset.prod_univ_sum (t := fun _ : Em ↦ T) (f := fun _ r ↦ (g2 r)⁻¹)]; simp [Em]
      _ ≤ (2 * Sφ) ^ (k - 1) := pow_le_pow_left₀
          (Finset.sum_nonneg fun r hr ↦ inv_nonneg.mpr
            (g2_pos_of_odd (odd_of_coprime_primorial (by omega) (Finset.mem_filter.mp hr).2.2)).le)
          (sum_sqfree_inv_g2_le_two_mul (M := ⌊R⌋₊) hD) (k - 1)
  have hpt : ∀ r ∈ S.filter (fun r ↦ r m = 1),
      (∑ t ∈ S, if (∀ i ∈ Em, t i = r i) then y t / (Nat.totient (t m) : ℝ) else 0) ^ 2 /
          ∏ i ∈ Em, (Nat.totient (r i) : ℝ) -
        2 * ε * M ^ 2 * Sφ ^ 2 * (∏ i ∈ Em, g2 (r i))⁻¹ ≤
      (maynardYm k R W y m r) ^ 2 / ∏ i ∈ Em, g2 (r i) := fun r hr ↦ by
    rcases Finset.mem_filter.mp hr with ⟨hrS, hrm⟩
    let Br := ∑ t ∈ S, if (∀ i ∈ Em, t i = r i) then y t / (Nat.totient (t m) : ℝ) else 0
    let Cr := ∑ t ∈ S, if (∀ i ∈ Em, r i ∣ t i) then
      (∏ i ∈ Em, (μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ) ^ 2) *
        (y t / (Nat.totient (t m) : ℝ)) else 0
    let Pr := ∏ i ∈ Em, g2 (r i) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2
    have hYm : maynardYm k R W y m r = Pr * Cr := maynardYm_eq_sum_y y m hrS hrm
    have hBr_le : |Br| ≤ M * Sφ := by
      have hinj : Set.InjOn (fun t : Fin k → ℕ ↦ t m) (S.filter fun t ↦ ∀ i ∈ Em, t i = r i) :=
        fun t₁ h1 t₂ h2 heq ↦ by
          funext i
          by_cases him : i = m
          · rwa [him]
          · have hi : i ∈ Em := Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩
            rw [(Finset.mem_filter.mp h1).2 i hi, (Finset.mem_filter.mp h2).2 i hi]
      have hsub : (S.filter fun t ↦ ∀ i ∈ Em, t i = r i).image (fun t ↦ t m) ⊆ T := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
        have htS := (Finset.mem_filter.mp ht).1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(mem_maynardSupportFinset_iff.mp htS).1 m,
            (Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ (mem_maynardSupportFinset_iff.mp htS).1 j)
              (Finset.dvd_prod_of_mem t (Finset.mem_univ m))).trans
              (mem_maynardSupportFinset_iff.mp htS).2.1⟩,
            squarefree_coord_of_mem_maynardSupport htS m,
            coprime_W_coord_of_mem_maynardSupport htS m⟩
      calc |Br|
          ≤ ∑ t ∈ S.filter (fun t ↦ ∀ i ∈ Em, t i = r i), M * (Nat.totient (t m) : ℝ)⁻¹ := by
            rw [Finset.sum_filter]
            exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ by
              split_ifs
              · rw [abs_div, abs_of_nonneg (a := (Nat.totient (t m) : ℝ)) (by positivity), div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_right (hy t ht) (by positivity)
              · simp)
        _ = M * ∑ x ∈ (S.filter fun t ↦ ∀ i ∈ Em, t i = r i).image (fun t ↦ t m),
              (Nat.totient x : ℝ)⁻¹ := by rw [Finset.sum_image hinj, Finset.mul_sum]
        _ ≤ M * Sφ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) hM
    have hPr_hi : Pr ≤ 1 := by
      have h := Finset.prod_le_prod₀ (s := Em)
        (f := fun i ↦ g2 (r i) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2)
        (g := fun _ ↦ (1 : ℝ))
        (fun i _ ↦ div_nonneg (mul_nonneg (g2_pos_of_odd (odd_of_coprime_primorial (by omega)
          (coprime_W_coord_of_mem_maynardSupport hrS i))).le (by positivity)) (by positivity))
        fun i _ ↦ g2_mul_self_div_totient_sq_le_one
          (squarefree_coord_of_mem_maynardSupport hrS i)
          (odd_of_coprime_primorial (by omega) (coprime_W_coord_of_mem_maynardSupport hrS i))
      rwa [Finset.prod_const_one] at h
    have hPr_lo : 1 - 2 * (k : ℝ) / (D₀ : ℝ) ≤ Pr := by
      have hfac : ∀ i ∈ Em, 1 - 2 / (D₀ : ℝ) ≤ g2 (r i) * (r i : ℝ) / (Nat.totient (r i) : ℝ) ^ 2 :=
        fun i _ ↦ g2_mul_self_div_totient_sq_ge hD (squarefree_coord_of_mem_maynardSupport hrS i)
          (coprime_W_coord_of_mem_maynardSupport hrS i)
      have h1d_nn : 0 ≤ 1 - 2 / (D₀ : ℝ) := by
        have : (6 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      have hbernoulli : ∀ m' : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 1 - (m' : ℝ) * x ≤ (1 - x) ^ m' :=
        fun m' x hx0 hx1 ↦ by
          induction m' with
          | zero => simp
          | succ n ih =>
            push_cast; rw [pow_succ]
            have : (1 - (n : ℝ) * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) :=
              mul_le_mul_of_nonneg_right ih (by linarith)
            nlinarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)]
      calc 1 - 2 * (k : ℝ) / (D₀ : ℝ)
          ≤ 1 - (Em.card : ℝ) * (2 / (D₀ : ℝ)) := by
            have hle : (Em.card : ℝ) ≤ (k : ℝ) := by
              exact_mod_cast (Finset.card_le_univ Em).trans_eq (by simp)
            have : (Em.card : ℝ) * (2 / (D₀ : ℝ)) ≤ (k : ℝ) * (2 / (D₀ : ℝ)) :=
              mul_le_mul_of_nonneg_right hle (by positivity)
            linarith [show 2 * (k : ℝ) / (D₀ : ℝ) = (k : ℝ) * (2 / (D₀ : ℝ)) by ring]
        _ ≤ (1 - 2 / (D₀ : ℝ)) ^ Em.card :=
            hbernoulli Em.card (2 / (D₀ : ℝ)) (by positivity)
              (by have : (6 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD
                  rw [div_le_one (by linarith)]; linarith)
        _ = ∏ _i ∈ Em, (1 - 2 / (D₀ : ℝ)) := (Finset.prod_const _).symm
        _ ≤ Pr := Finset.prod_le_prod₀ (fun _ _ ↦ h1d_nn) hfac
    have hPr_nn : 0 ≤ Pr := Finset.prod_nonneg fun i _ ↦
      div_nonneg (mul_nonneg (g2_pos_of_odd (odd_of_coprime_primorial (by omega)
        (coprime_W_coord_of_mem_maynardSupport hrS i))).le (by positivity)) (by positivity)
    have hCB_le : |Cr - Br| ≤ 4 * (k : ℝ) / Real.sqrt (D₀ : ℝ) * M * Sφ := by
      have hdiff_eq : Cr - Br =
          ∑ t ∈ (S.filter fun t ↦ ∀ i ∈ Em, r i ∣ t i).filter (fun t ↦ ∃ i ∈ Em, t i ≠ r i),
            (∏ i ∈ Em, (μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ) ^ 2) *
              (y t / (Nat.totient (t m) : ℝ)) := by
        have hCr_rew : Cr = ∑ t ∈ S.filter (fun t ↦ ∀ i ∈ Em, r i ∣ t i),
            (∏ i ∈ Em, (μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ) ^ 2) *
              (y t / (Nat.totient (t m) : ℝ)) := (Finset.sum_filter _ _).symm
        have hBr_rew : Br = ∑ t ∈ (S.filter fun t ↦ ∀ i ∈ Em, r i ∣ t i).filter (fun t ↦ ¬∃ i ∈ Em, t i ≠ r i),
            (∏ i ∈ Em, (μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ) ^ 2) *
              (y t / (Nat.totient (t m) : ℝ)) := by
          have hsub_eq : (S.filter fun t ↦ ∀ i ∈ Em, t i = r i) =
              (S.filter fun t ↦ ∀ i ∈ Em, r i ∣ t i).filter (fun t ↦ ¬∃ i ∈ Em, t i ≠ r i) := by
            ext t; simp only [Finset.mem_filter, not_exists]
            exact ⟨fun ⟨ht, he⟩ ↦ ⟨⟨ht, fun i hi ↦ (he i hi).symm ▸ dvd_rfl⟩,
                fun i ⟨hi, hne⟩ ↦ hne (he i hi)⟩,
              fun ⟨⟨ht, _⟩, he⟩ ↦ ⟨ht, fun i hi ↦ not_not.mp fun hne ↦ he i ⟨hi, hne⟩⟩⟩
          dsimp only [Br]; rw [← Finset.sum_filter, hsub_eq]
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have heq := (Finset.mem_filter.mp ht).2
          push Not at heq
          have h1 : ∏ i ∈ Em, (μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ) ^ 2 = 1 :=
            Finset.prod_eq_one fun i hi ↦ by
              rw [heq i hi, Nat.div_self ((mem_maynardSupportFinset_iff.mp hrS).1 i)]; simp
          rw [h1, one_mul]
        rw [hCr_rew, hBr_rew]
        have := Finset.sum_filter_add_sum_filter_not (S.filter fun t ↦ ∀ i ∈ Em, r i ∣ t i)
          (fun t ↦ ∃ i ∈ Em, t i ≠ r i)
          (fun t ↦ (∏ i ∈ Em, (μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ) ^ 2) *
            (y t / (Nat.totient (t m) : ℝ)))
        linarith
      rw [hdiff_eq]
      let b1 : Em → ℕ := fun _ ↦ 1
      let Aem := (Fintype.piFinset fun _ : Em ↦ T).erase b1
      have hinj : Set.InjOn (fun t : Fin k → ℕ ↦ (fun i : Em ↦ t i.val / r i.val, t m))
          ((S.filter fun t ↦ ∀ i ∈ Em, r i ∣ t i).filter (fun t ↦ ∃ i ∈ Em, t i ≠ r i)) :=
        fun t₁ ht₁ t₂ ht₂ heq ↦ by
          funext i
          by_cases him : i = m
          · rw [him]; exact congrArg Prod.snd heq
          · have hi : i ∈ Em := Finset.mem_erase.mpr ⟨him, Finset.mem_univ i⟩
            have hq := congrFun (congrArg Prod.fst heq) ⟨i, hi⟩
            have h1 := Nat.mul_div_cancel' ((Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2 i hi)
            have h2 := Nat.mul_div_cancel' ((Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2 i hi)
            dsimp only at hq; rw [← h1, ← h2, hq]
      have hmaps : ((S.filter fun t ↦ ∀ i ∈ Em, r i ∣ t i).filter (fun t ↦ ∃ i ∈ Em, t i ≠ r i)).image
          (fun t ↦ (fun i : Em ↦ t i.val / r i.val, t m)) ⊆ Aem ×ˢ T := fun p hp ↦ by
        rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
        rcases Finset.mem_filter.mp ht with ⟨ht1, hex⟩
        rcases Finset.mem_filter.mp ht1 with ⟨htS, hdvd⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨?_, Fintype.mem_piFinset.mpr fun i ↦ ?_⟩, ?_⟩
        · intro heq
          rcases hex with ⟨i, hi, hne⟩
          have hq : t i / r i = 1 := congrFun heq ⟨i, hi⟩
          have := Nat.mul_div_cancel' (hdvd i hi)
          rw [hq, mul_one] at this; exact hne this.symm
        · have hdiv : t i.val / r i.val ∣ t i.val := Nat.div_dvd_of_dvd (hdvd i.val i.property)
          have hle := (Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ (mem_maynardSupportFinset_iff.mp htS).1 j)
            (Finset.dvd_prod_of_mem t (Finset.mem_univ i.val))).trans
            (mem_maynardSupportFinset_iff.mp htS).2.1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos
                (Nat.le_of_dvd ((mem_maynardSupportFinset_iff.mp htS).1 i.val) (hdvd i.val i.property))
                ((mem_maynardSupportFinset_iff.mp hrS).1 i.val),
              (Nat.div_le_self _ _).trans hle⟩,
              (squarefree_coord_of_mem_maynardSupport htS i.val).squarefree_of_dvd hdiv,
              (coprime_W_coord_of_mem_maynardSupport htS i.val).coprime_dvd_left hdiv⟩
        · have hle := (Nat.le_of_dvd (Finset.prod_pos fun j _ ↦ (mem_maynardSupportFinset_iff.mp htS).1 j)
            (Finset.dvd_prod_of_mem t (Finset.mem_univ m))).trans
            (mem_maynardSupportFinset_iff.mp htS).2.1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨(mem_maynardSupportFinset_iff.mp htS).1 m, hle⟩,
              squarefree_coord_of_mem_maynardSupport htS m,
              coprime_W_coord_of_mem_maynardSupport htS m⟩
      have htail_A : ∑ b ∈ Aem, ∏ i : Em, (Nat.totient (b i) : ℝ)⁻¹ ^ 2 ≤
          4 * (k : ℝ) / Real.sqrt (D₀ : ℝ) := by
        by_cases hR1 : 1 ≤ ⌊R⌋₊
        · have hb1_mem : b1 ∈ Fintype.piFinset fun _ : Em ↦ T :=
            Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨le_rfl, hR1⟩, squarefree_one, Nat.coprime_one_left W⟩
          have hsumT : ∑ x ∈ T, (Nat.totient x : ℝ)⁻¹ ^ 2 ≤ 1 + 2 / Real.sqrt (D₀ : ℝ) := by
            have hsubT : T ⊆ insert 1 T1 := fun x hx ↦ by
              rcases Finset.mem_filter.mp hx with ⟨hI, hsq, hcop⟩
              by_cases h1 : x = 1
              · subst h1; exact Finset.mem_insert_self 1 T1
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
                  ⟨hI, by have := (Finset.mem_Icc.mp hI).1; omega, hsq, hcop⟩)
            calc ∑ x ∈ T, (Nat.totient x : ℝ)⁻¹ ^ 2
                ≤ ∑ x ∈ insert 1 T1, (Nat.totient x : ℝ)⁻¹ ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsubT fun _ _ _ ↦ by positivity
              _ = 1 + ∑ x ∈ T1, (Nat.totient x : ℝ)⁻¹ ^ 2 := by
                  rw [Finset.sum_insert (by simp [T1])]; norm_num
              _ ≤ 1 + 2 / Real.sqrt (D₀ : ℝ) := by
                  linarith [sum_sqfree_gt_one_inv_totient_sq_le (M := ⌊R⌋₊) hD]
          have hcardEm : Fintype.card Em ≤ k := by
            rw [Fintype.card_coe]; exact (Finset.card_le_univ Em).trans_eq (by simp)
          calc ∑ b ∈ Aem, ∏ i : Em, (Nat.totient (b i) : ℝ)⁻¹ ^ 2
              = (∑ b ∈ Fintype.piFinset fun _ : Em ↦ T, ∏ i : Em, (Nat.totient (b i) : ℝ)⁻¹ ^ 2) - 1 := by
                have := Finset.add_sum_erase (Fintype.piFinset fun _ : Em ↦ T)
                  (fun b ↦ ∏ i : Em, (Nat.totient (b i) : ℝ)⁻¹ ^ 2) hb1_mem
                have hv : (∏ i : Em, (Nat.totient (b1 i) : ℝ)⁻¹ ^ 2) = 1 := by simp [b1]
                linarith
            _ = (∑ x ∈ T, (Nat.totient x : ℝ)⁻¹ ^ 2) ^ Fintype.card Em - 1 := by
                rw [← Finset.prod_univ_sum (t := fun _ : Em ↦ T) (f := fun _ x ↦ (Nat.totient x : ℝ)⁻¹ ^ 2)]; simp
            _ ≤ (1 + 2 / Real.sqrt (D₀ : ℝ)) ^ Fintype.card Em - 1 := by
                linarith [pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hsumT (Fintype.card Em)]
            _ ≤ 2 * (Fintype.card Em : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) :=
                add_one_pow_sub_one_le (by positivity)
                  ((mul_le_mul_of_nonneg_right (by exact_mod_cast hcardEm) (by positivity)).trans hsmall)
            _ ≤ 4 * (k : ℝ) / Real.sqrt (D₀ : ℝ) := by
                have : (Fintype.card Em : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcardEm
                calc _ ≤ 2 * (k : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) :=
                      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
                  _ = _ := by ring
        · have hTe : T = ∅ := by
            ext x; simp only [T, Finset.notMem_empty, iff_false, Finset.mem_filter, Finset.mem_Icc]
            omega
          have hAe : Aem = ∅ := by
            by_cases hEm0 : Nonempty Em
            · rcases hEm0 with ⟨i₀⟩
              ext b; simp only [Aem, Finset.notMem_empty, iff_false, Finset.mem_erase, Fintype.mem_piFinset, hTe]
              exact fun ⟨_, hb⟩ ↦ hb i₀
            · ext b; simp only [Aem, Finset.notMem_empty, iff_false, Finset.mem_erase]
              exact fun ⟨hne, _⟩ ↦ hne (funext fun i ↦ (hEm0 ⟨i⟩).elim)
          rw [hAe, Finset.sum_empty]; positivity
      calc |∑ t ∈ _, _|
          ≤ ∑ t ∈ (S.filter fun t ↦ ∀ i ∈ Em, r i ∣ t i).filter (fun t ↦ ∃ i ∈ Em, t i ≠ r i),
              M * ((∏ i : Em, (Nat.totient (t i.val / r i.val) : ℝ)⁻¹ ^ 2) * (Nat.totient (t m) : ℝ)⁻¹) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht ↦ by
              have htS := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
              rw [abs_mul, Finset.abs_prod, abs_div,
                abs_of_nonneg (a := (Nat.totient (t m) : ℝ)) (by positivity), div_eq_mul_inv]
              have hprod_le : ∏ i ∈ Em, |(μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ) ^ 2| ≤
                  ∏ i : Em, (Nat.totient (t i.val / r i.val) : ℝ)⁻¹ ^ 2 := by
                rw [← Finset.prod_coe_sort Em (fun i ↦ |(μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ) ^ 2|)]
                refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
                rw [abs_div, abs_of_nonneg (a := (Nat.totient (t i.val / r i.val) : ℝ) ^ 2) (by positivity),
                  div_eq_mul_inv, inv_pow]
                exact (mul_le_mul_of_nonneg_right
                  (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := t i.val / r i.val))
                  (by positivity)).trans_eq (one_mul _)
              calc (∏ i ∈ Em, |(μ (t i / r i) : ℝ) / (Nat.totient (t i / r i) : ℝ) ^ 2|) *
                      (|y t| * (Nat.totient (t m) : ℝ)⁻¹)
                    ≤ (∏ i : Em, (Nat.totient (t i.val / r i.val) : ℝ)⁻¹ ^ 2) * (M * (Nat.totient (t m) : ℝ)⁻¹) :=
                    mul_le_mul hprod_le (mul_le_mul_of_nonneg_right (hy t htS) (by positivity))
                      (by positivity) (by positivity)
                _ = M * ((∏ i : Em, (Nat.totient (t i.val / r i.val) : ℝ)⁻¹ ^ 2) * (Nat.totient (t m) : ℝ)⁻¹) := by ring)
        _ = M * ∑ p ∈ ((S.filter fun t ↦ ∀ i ∈ Em, r i ∣ t i).filter (fun t ↦ ∃ i ∈ Em, t i ≠ r i)).image
              (fun t ↦ (fun i : Em ↦ t i.val / r i.val, t m)),
              (∏ i : Em, (Nat.totient (p.1 i) : ℝ)⁻¹ ^ 2) * (Nat.totient p.2 : ℝ)⁻¹ := by
            rw [Finset.sum_image hinj, Finset.mul_sum]
        _ ≤ M * ∑ p ∈ Aem ×ˢ T, (∏ i : Em, (Nat.totient (p.1 i) : ℝ)⁻¹ ^ 2) * (Nat.totient p.2 : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ ↦ by positivity) hM
        _ = M * (∑ b ∈ Aem, ∏ i : Em, (Nat.totient (b i) : ℝ)⁻¹ ^ 2) * Sφ := by
            rw [Finset.sum_product, mul_assoc]; congr 1
            simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
        _ ≤ M * (4 * (k : ℝ) / Real.sqrt (D₀ : ℝ)) * Sφ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail_A hM) hSφ_nn
        _ = _ := by ring
    have hdiff_Ym : |maynardYm k R W y m r - Br| ≤ ε * M * Sφ := by
      rw [hYm]
      have hdecomp : Pr * Cr - Br = Pr * (Cr - Br) + (Pr - 1) * Br := by ring
      rw [hdecomp]
      have hP1 : |Pr - 1| ≤ 2 * (k : ℝ) / (D₀ : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      calc |Pr * (Cr - Br) + (Pr - 1) * Br|
          ≤ |Pr * (Cr - Br)| + |(Pr - 1) * Br| := abs_add_le _ _
        _ = Pr * |Cr - Br| + |Pr - 1| * |Br| := by rw [abs_mul, abs_mul, abs_of_nonneg hPr_nn]
        _ ≤ 1 * (4 * (k : ℝ) / Real.sqrt (D₀ : ℝ) * M * Sφ) + (2 * (k : ℝ) / (D₀ : ℝ)) * (M * Sφ) :=
            add_le_add (mul_le_mul hPr_hi hCB_le (abs_nonneg _) zero_le_one)
              (mul_le_mul hP1 hBr_le (abs_nonneg _) (by positivity))
        _ = ε * M * Sφ := by dsimp only [ε]; ring
    have hsq_lb : Br ^ 2 - 2 * ε * M ^ 2 * Sφ ^ 2 ≤ (maynardYm k R W y m r) ^ 2 := by
      have h1 : -|maynardYm k R W y m r - Br| * |Br| ≤ (maynardYm k R W y m r - Br) * Br := by
        have := neg_abs_le ((maynardYm k R W y m r - Br) * Br); rwa [abs_mul, ← neg_mul] at this
      have h2 : |maynardYm k R W y m r - Br| * |Br| ≤ (ε * M * Sφ) * (M * Sφ) :=
        mul_le_mul hdiff_Ym hBr_le (abs_nonneg _) (by dsimp only [ε]; positivity)
      nlinarith [sq_nonneg (maynardYm k R W y m r - Br)]
    have hg_pos : 0 < ∏ i ∈ Em, g2 (r i) := Finset.prod_pos fun i _ ↦
      g2_pos_of_odd (odd_of_coprime_primorial (by omega) (coprime_W_coord_of_mem_maynardSupport hrS i))
    have hg_le_phi : ∏ i ∈ Em, g2 (r i) ≤ ∏ i ∈ Em, (Nat.totient (r i) : ℝ) :=
      Finset.prod_le_prod₀ (fun i _ ↦ (g2_pos_of_odd (odd_of_coprime_primorial (by omega)
        (coprime_W_coord_of_mem_maynardSupport hrS i))).le)
        fun i _ ↦ g2_le_totient (squarefree_coord_of_mem_maynardSupport hrS i)
          (odd_of_coprime_primorial (by omega) (coprime_W_coord_of_mem_maynardSupport hrS i))
    calc Br ^ 2 / ∏ i ∈ Em, (Nat.totient (r i) : ℝ) - 2 * ε * M ^ 2 * Sφ ^ 2 * (∏ i ∈ Em, g2 (r i))⁻¹
        ≤ Br ^ 2 / ∏ i ∈ Em, g2 (r i) - 2 * ε * M ^ 2 * Sφ ^ 2 / ∏ i ∈ Em, g2 (r i) := by
          rw [← div_eq_mul_inv]
          linarith [div_le_div_of_nonneg_left (sq_nonneg Br) hg_pos hg_le_phi]
      _ = (Br ^ 2 - 2 * ε * M ^ 2 * Sφ ^ 2) / ∏ i ∈ Em, g2 (r i) := (sub_div _ _ _).symm
      _ ≤ (maynardYm k R W y m r) ^ 2 / ∏ i ∈ Em, g2 (r i) :=
          div_le_div_of_nonneg_right hsq_lb hg_pos.le
  calc (∑ r ∈ S.filter (fun r ↦ r m = 1),
          (∑ t ∈ S, if (∀ i ∈ Em, t i = r i) then y t / (Nat.totient (t m) : ℝ) else 0) ^ 2 /
          ∏ i ∈ Em, (Nat.totient (r i) : ℝ)) -
        2 * ε * M ^ 2 * Sφ ^ 2 * (2 * Sφ) ^ (k - 1)
      ≤ (∑ r ∈ S.filter (fun r ↦ r m = 1),
          (∑ t ∈ S, if (∀ i ∈ Em, t i = r i) then y t / (Nat.totient (t m) : ℝ) else 0) ^ 2 /
          ∏ i ∈ Em, (Nat.totient (r i) : ℝ)) -
        2 * ε * M ^ 2 * Sφ ^ 2 * ∑ r ∈ S.filter (fun r ↦ r m = 1), (∏ i ∈ Em, g2 (r i))⁻¹ := by
        linarith [mul_le_mul_of_nonneg_left hsum_inv_g2 (by dsimp only [ε]; positivity : 0 ≤ 2 * ε * M ^ 2 * Sφ ^ 2)]
    _ = ∑ r ∈ S.filter (fun r ↦ r m = 1),
          ((∑ t ∈ S, if (∀ i ∈ Em, t i = r i) then y t / (Nat.totient (t m) : ℝ) else 0) ^ 2 /
            ∏ i ∈ Em, (Nat.totient (r i) : ℝ) -
          2 * ε * M ^ 2 * Sφ ^ 2 * (∏ i ∈ Em, g2 (r i))⁻¹) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ ∑ r ∈ S.filter (fun r ↦ r m = 1), (maynardYm k R W y m r) ^ 2 / ∏ i ∈ Em, g2 (r i) :=
        Finset.sum_le_sum hpt


/-! ## Section 5: Chebyshev Bounds, Riemann-Sum Comparison, and Bounded Prime Gaps -/

/-- Unconditional effective bounds on the number of primes in `(N, 2N]` for `N ≥ 15500`,
derived from `ExplicitPrimeBounds.ChebyshevEffective`. -/
theorem chebyshev_primes_Ioc_bounds {N : ℕ} (hN : 15500 ≤ N) :
    (N : ℝ) / (2 * Real.log (N : ℝ)) ≤ (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) ∧
    (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ) ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
  have hNR : (15500 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_ge7 : (7 : ℝ) ≤ Real.log (N : ℝ) := by
    have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hexp7 : Real.exp 7 < (N : ℝ) := by
      have : Real.exp 7 = (Real.exp 1) ^ 7 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (Real.exp 1) ^ 7 < (3 : ℝ) ^ 7 := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
        _ ≤ (N : ℝ) := by norm_num; linarith
    exact (Real.le_log_iff_exp_le hNpos).mpr hexp7.le
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlog2N_le : Real.log (2 * (N : ℝ)) ≤ (11 / 10 : ℝ) * Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) hNpos.ne']
    have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    linarith
  obtain ⟨hlo, hhi⟩ := ExplicitPrimeBounds.chebyshev_theta_error_bounds (Q := 2 * (N : ℝ)) (by linarith)
  have hθ2N_lo := hlo (2 * (N : ℝ)) (by linarith) le_rfl
  have hθ2N_hi := hhi (2 * (N : ℝ)) (by linarith) le_rfl
  have hθN_lo := hlo (N : ℝ) (by linarith) (by linarith)
  have hθN_hi := hhi (N : ℝ) (by linarith) (by linarith)
  have hc : (921 / 1000 : ℝ) ≤ ExplicitPrimeBounds.chebyshevConst := ExplicitPrimeBounds.chebyshevConst_ge
  have hdiff_lo : (6 / 10 : ℝ) * (N : ℝ) ≤ Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ) := by
    nlinarith
  have hdiff_hi : Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ) ≤ 2 * (N : ℝ) := by
    nlinarith
  have hset : (Finset.Icc (1 : ℕ) ⌊2 * (N : ℝ)⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (N : ℝ) < (p : ℝ)) =
      (Finset.Ioc N (2 * N)).filter Nat.Prime := by
    have hfl : ⌊2 * (N : ℝ)⌋₊ = 2 * N := by
      have : (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [hfl]
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨_, h2⟩, hp, hlt⟩
      exact ⟨⟨by exact_mod_cast hlt, h2⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨hp.one_le, h2⟩, hp, by exact_mod_cast h1⟩
  have hsum_eq : ∑ p ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime, Real.log (p : ℝ) =
      Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ) := by
    rw [← hset]
    exact ExplicitPrimeBounds.sum_primes_Ioc_eq_theta_sub hNpos.le (by linarith)
  let P := (Finset.Ioc N (2 * N)).filter Nat.Prime
  have hsum_lo : (P.card : ℝ) * Real.log (N : ℝ) ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
    calc (P.card : ℝ) * Real.log (N : ℝ) = ∑ _p ∈ P, Real.log (N : ℝ) := by simp
      _ ≤ ∑ p ∈ P, Real.log (p : ℝ) := Finset.sum_le_sum fun p hp ↦ by
          have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          exact Real.log_le_log hNpos (by exact_mod_cast h1.le)
  have hsum_hi : ∑ p ∈ P, Real.log (p : ℝ) ≤ (P.card : ℝ) * ((11 / 10 : ℝ) * Real.log (N : ℝ)) := by
    calc ∑ p ∈ P, Real.log (p : ℝ) ≤ ∑ _p ∈ P, ((11 / 10 : ℝ) * Real.log (N : ℝ)) :=
          Finset.sum_le_sum fun p hp ↦ by
            have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
            exact (Real.log_le_log hp_pos (by exact_mod_cast h2 : (p : ℝ) ≤ ((2 * N : ℕ) : ℝ))).trans
              (by simpa [Nat.cast_mul] using hlog2N_le)
      _ = (P.card : ℝ) * ((11 / 10 : ℝ) * Real.log (N : ℝ)) := by simp
  constructor
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log (N : ℝ))]
    have h1 : (6 / 10 : ℝ) * (N : ℝ) ≤ (P.card : ℝ) * ((11 / 10 : ℝ) * Real.log (N : ℝ)) :=
      hdiff_lo.trans (hsum_eq ▸ hsum_hi)
    nlinarith
  · rw [le_div_iff₀ hlogN_pos]
    exact hsum_lo.trans (hsum_eq.le.trans hdiff_hi)

private lemma exists_residue_coprime_primorial {k D₀ : ℕ} {h : Fin k → ℕ}
    (hadm : IsAdmissibleTuple h) :
    ∃ v₀ : ℕ, ∀ i : Fin k, (v₀ + h i).Coprime (primorial D₀) := by
  let Pset : Finset ℕ := (Finset.Icc 1 D₀).filter Nat.Prime
  have hchoice : ∀ p : ℕ, ∃ r : ℕ, p.Prime → ∀ i : Fin k, (r + h i) % p ≠ 0 := fun p ↦ by
    by_cases hp : p.Prime
    · have hlt_card : (Finset.univ.image fun i : Fin k ↦ h i % p).card < (Finset.range p).card := by
        simpa [Finset.card_range] using hadm p hp
      obtain ⟨a, ha_rng, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      have ha_lt : a < p := Finset.mem_range.mp ha_rng
      have ha : ∀ i : Fin k, h i % p ≠ a := fun i hi ↦
        ha_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
      refine ⟨p - a, fun _ i hzero ↦ ?_⟩
      have hhi := ha i
      have hsum : ((p - a) % p + h i % p) % p = 0 := by rwa [← Nat.add_mod]
      have hlt_h : h i % p < p := Nat.mod_lt _ hp.pos
      by_cases ha0 : a = 0
      · subst ha0
        simp only [Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_mod] at hsum
        exact hhi hsum
      · have hpa_lt : p - a < p := by omega
        rw [Nat.mod_eq_of_lt hpa_lt] at hsum
        have : p - a + h i % p = p := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
          · have : (p - a + h i % p) % p = p - a + h i % p - p :=
              calc (p - a + h i % p) % p = ((p - a + h i % p - p) + p) % p := by congr 1; omega
                _ = (p - a + h i % p - p) % p := Nat.add_mod_right _ _
                _ = p - a + h i % p - p := Nat.mod_eq_of_lt (by omega)
            omega
        omega
    · exact ⟨0, fun hp' ↦ absurd hp' hp⟩
  choose r hr using hchoice
  have hcop : Set.Pairwise (Pset : Set ℕ) Nat.Coprime := fun p hp q hq hpq ↦
    (Nat.coprime_primes (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).mpr hpq
  have hne : ∀ p ∈ Pset, p ≠ 0 := fun p hp ↦ (Finset.mem_filter.mp hp).2.ne_zero
  obtain ⟨v₀, hv₀⟩ := Nat.chineseRemainderOfFinset r id Pset hne hcop
  refine ⟨v₀, fun i ↦ ?_⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne1
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
  have hp_v : p ∣ v₀ + h i := hpg.trans (Nat.gcd_dvd_left _ _)
  have hp_W : p ∣ primorial D₀ := hpg.trans (Nat.gcd_dvd_right _ _)
  have hp_mem : p ∈ Pset := by
    rw [primorial] at hp_W
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime id).mp hp_W
    have hqp : p = q := (Nat.prime_dvd_prime_iff_eq hp (Finset.mem_filter.mp hq).2).mp hpq
    have hq_range := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hqp ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hq_range.1)⟩, hp⟩
  have hmod_eq : v₀ % p = r p % p := hv₀ p hp_mem
  have hadd_mod : (v₀ + h i) % p = (r p + h i) % p := by
    rw [Nat.add_mod, hmod_eq, ← Nat.add_mod]
  exact hr p hp i (hadd_mod.symm.trans (Nat.mod_eq_zero_of_dvd hp_v))

private lemma squarefree_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hne ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hT p hp) (hT q hq)).mpr hne))
    fun p hp ↦ (hT p hp).squarefree

private lemma sum_sqfree_inv_totient_le {R : ℝ} {W : ℕ} (hR : 1 ≤ R) :
    ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r ↦ Squarefree r ∧ r.Coprime W),
      (Nat.totient r : ℝ)⁻¹ ≤ (1 + Real.log R) ^ 2 := by
  let P_R := ∏ p ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun p ↦ p.Prime ∧ ¬ p ∣ W), p
  have hPR_sq : Squarefree P_R := squarefree_prod_primes _ fun _ hp ↦ (Finset.mem_filter.mp hp).2.1
  let T := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W
  have hsub : T ⊆ P_R.divisors := fun r hr ↦ by
    rcases Finset.mem_filter.mp hr with ⟨hI, hsq, hcop⟩
    refine Nat.mem_divisors.mpr ⟨?_, hPR_sq.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpr : p ∣ r := Nat.dvd_of_mem_primeFactors hp
    have hple : p ≤ ⌊R⌋₊ := (Nat.le_of_dvd (Finset.mem_Icc.mp hI).1 hpr).trans (Finset.mem_Icc.mp hI).2
    have hpnW : ¬ p ∣ W := fun hpW ↦ hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpr hpW)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hple⟩, hpp, hpnW⟩
  calc ∑ r ∈ T, (Nat.totient r : ℝ)⁻¹
      ≤ ∑ r ∈ T, if (r : ℝ) ≤ R then (2 : ℝ) ^ ω r / (r : ℝ) else 0 := Finset.sum_le_sum fun r hr ↦ by
          rcases Finset.mem_filter.mp hr with ⟨hI, hsq, _⟩
          have hrR : (r : ℝ) ≤ R := (Nat.cast_le.mpr (Finset.mem_Icc.mp hI).2).trans
            (Nat.floor_le (by linarith))
          rw [ite_eq_left hrR]
          have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hI).1
          have h1 := self_div_totient_le_two_pow_omega hsq
          have h2 : (Nat.totient r : ℝ)⁻¹ = ((r : ℝ) / (Nat.totient r : ℝ)) / (r : ℝ) := by
            field_simp [hr_pos.ne']
          rw [h2]
          exact div_le_div_of_nonneg_right h1 hr_pos.le
    _ ≤ ∑ r ∈ P_R.divisors, if (r : ℝ) ≤ R then (2 : ℝ) ^ ω r / (r : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by
            split_ifs <;> positivity
    _ ≤ (1 + Real.log R) ^ 2 := by
          simpa using sum_pow_cardDistinctFactors_div_self_le_log_pow (P := P_R) (k := 2) R hR hPR_sq

private lemma sum_abs_maynardLambda_le {k : ℕ} {R : ℝ} {W : ℕ} (hR : 1 ≤ R)
    (y : (Fin k → ℕ) → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hy : ∀ r ∈ maynardSupportFinset k R W, |y r| ≤ M) :
    ∑ d ∈ maynardSupportFinset k R W, |maynardLambda k R W y d| ≤
      M * (1 + Real.log R) ^ (4 * k) * R := by
  let S := maynardSupportFinset k R W
  let Sφ := ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r ↦ Squarefree r ∧ r.Coprime W),
    (Nat.totient r : ℝ)⁻¹
  let P_R := ∏ p ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun p ↦ p.Prime ∧ ¬ p ∣ W), p
  have hPR_sq : Squarefree P_R := squarefree_prod_primes _ fun _ hp ↦ (Finset.mem_filter.mp hp).2.1
  have hmaps : ∀ d ∈ S, (∏ i : Fin k, d i) ∈ P_R.divisors := fun d hd ↦ by
    rcases mem_maynardSupportFinset_iff.mp hd with ⟨h1, hle, hsq, hcop⟩
    refine Nat.mem_divisors.mpr ⟨?_, hPR_sq.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp ↦ ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpr : p ∣ ∏ i : Fin k, d i := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < ∏ i : Fin k, d i := Finset.prod_pos fun i _ ↦ h1 i
    have hple : p ≤ ⌊R⌋₊ := (Nat.le_of_dvd hpos hpr).trans hle
    have hpnW : ¬ p ∣ W := fun hpW ↦ hpp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpr hpW)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hple⟩, hpp, hpnW⟩
  have hfiber_card : ∀ q ∈ P_R.divisors,
      ((S.filter fun d ↦ ∏ i : Fin k, d i = q).card : ℝ) ≤ (k : ℝ) ^ ω q := fun q hq ↦ by
    by_cases hk : k = 0
    · subst hk
      rcases eq_or_ne q 1 with rfl | hne
      · simp only [ArithmeticFunction.cardDistinctFactors_one, pow_zero]
        have hle : (S.filter fun d : Fin 0 → ℕ ↦ ∏ i : Fin 0, d i = 1).card ≤
            Fintype.card (Fin 0 → ℕ) :=
          (Finset.card_le_univ _).trans_eq rfl
        have h1 : Fintype.card (Fin 0 → ℕ) = 1 := by simp
        exact_mod_cast hle.trans_eq h1
      · simp [hne.symm]
    · let fib := S.filter fun d ↦ ∏ i : Fin k, d i = q
      let assign : (Fin k → ℕ) → (q.primeFactors → Fin k) := fun d p ↦
        if hd : d ∈ fib then
          Classical.choose ((Prime.dvd_finsetProd_iff
            (Nat.prime_of_mem_primeFactors p.2).prime d).mp
            (by rw [(Finset.mem_filter.mp hd).2]; exact Nat.dvd_of_mem_primeFactors p.2))
        else ⟨0, Nat.pos_of_ne_zero hk⟩
      have hassign_dvd : ∀ d (hd : d ∈ fib) (p : q.primeFactors), p.1 ∣ d (assign d p) := by
        intro d hd p
        simp only [assign, dite_eq_left hd]
        exact (Classical.choose_spec ((Prime.dvd_finsetProd_iff
          (Nat.prime_of_mem_primeFactors p.2).prime d).mp
          (by rw [(Finset.mem_filter.mp hd).2]; exact Nat.dvd_of_mem_primeFactors p.2))).2
      have hinj : Set.InjOn assign fib := fun d₁ hd₁ d₂ hd₂ heq ↦ by
        have h1S := (Finset.mem_filter.mp hd₁).1
        have h2S := (Finset.mem_filter.mp hd₂).1
        have h1q := (Finset.mem_filter.mp hd₁).2
        have h2q := (Finset.mem_filter.mp hd₂).2
        funext i
        have hsq1 := squarefree_coord_of_mem_maynardSupport h1S i
        have hsq2 := squarefree_coord_of_mem_maynardSupport h2S i
        have hpf : (d₁ i).primeFactors = (d₂ i).primeFactors := by
          ext p
          simp only [Nat.mem_primeFactors, ne_eq]
          constructor
          · rintro ⟨hp, hp1, _⟩
            have hpq : p ∈ q.primeFactors := by
              rw [Nat.mem_primeFactors]
              exact ⟨hp, hp1.trans ((Finset.dvd_prod_of_mem d₁ (Finset.mem_univ i)).trans (by rw [h1q])),
                (Nat.pos_of_mem_divisors hq).ne'⟩
            have ha1 : assign d₁ ⟨p, hpq⟩ = i := by
              by_contra hne
              have hcop := coprime_coords_of_mem_maynardSupport h1S hne
              exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hassign_dvd d₁ hd₁ ⟨p, hpq⟩) hp1)
            have ha2 : assign d₂ ⟨p, hpq⟩ = i := (congrFun heq ⟨p, hpq⟩).symm.trans ha1
            exact ⟨hp, ha2 ▸ hassign_dvd d₂ hd₂ ⟨p, hpq⟩, hsq2.ne_zero⟩
          · rintro ⟨hp, hp2, _⟩
            have hpq : p ∈ q.primeFactors := by
              rw [Nat.mem_primeFactors]
              exact ⟨hp, hp2.trans ((Finset.dvd_prod_of_mem d₂ (Finset.mem_univ i)).trans (by rw [h2q])),
                (Nat.pos_of_mem_divisors hq).ne'⟩
            have ha2 : assign d₂ ⟨p, hpq⟩ = i := by
              by_contra hne
              have hcop := coprime_coords_of_mem_maynardSupport h2S hne
              exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hassign_dvd d₂ hd₂ ⟨p, hpq⟩) hp2)
            have ha1 : assign d₁ ⟨p, hpq⟩ = i := (congrFun heq ⟨p, hpq⟩).trans ha2
            exact ⟨hp, ha1 ▸ hassign_dvd d₁ hd₁ ⟨p, hpq⟩, hsq1.ne_zero⟩
        rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, hpf]
      have hcard_le : fib.card ≤ Fintype.card (q.primeFactors → Fin k) :=
        Finset.card_le_card_of_injOn assign (fun _ _ ↦ Finset.mem_univ _) hinj
      have hcard_eq : Fintype.card (q.primeFactors → Fin k) = k ^ ω q := by
        simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Fintype.card_fin, ArithmeticFunction.cardDistinctFactors_apply]
        rfl
      exact_mod_cast hcard_le.trans_eq hcard_eq
  have hSφ_le : Sφ ≤ (1 + Real.log R) ^ 2 := sum_sqfree_inv_totient_le hR
  have hSφ_nn : 0 ≤ Sφ := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hlogR_nn : 0 ≤ 1 + Real.log R := by linarith [Real.log_nonneg hR]
  have hsum_2w : ∑ d ∈ S, (2 : ℝ) ^ ω (∏ i : Fin k, d i) ≤ R * (1 + Real.log R) ^ (2 * k) := by
    calc ∑ d ∈ S, (2 : ℝ) ^ ω (∏ i : Fin k, d i)
        = ∑ q ∈ P_R.divisors, ∑ d ∈ S.filter (fun d ↦ ∏ i : Fin k, d i = q), (2 : ℝ) ^ ω (∏ i : Fin k, d i) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ q ∈ P_R.divisors, if (q : ℝ) ≤ R then ((2 * k : ℕ) : ℝ) ^ ω q else 0 :=
          Finset.sum_le_sum fun q hq ↦ by
            by_cases hqR : (q : ℝ) ≤ R
            · rw [ite_eq_left hqR]
              have hcongr : ∑ d ∈ S.filter (fun d ↦ ∏ i : Fin k, d i = q), (2 : ℝ) ^ ω (∏ i : Fin k, d i) =
                  ((S.filter fun d ↦ ∏ i : Fin k, d i = q).card : ℝ) * (2 : ℝ) ^ ω q := by
                trans ∑ _d ∈ S.filter (fun d ↦ ∏ i : Fin k, d i = q), (2 : ℝ) ^ ω q
                · exact Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
                · simp
              rw [hcongr]
              calc ((S.filter fun d ↦ ∏ i : Fin k, d i = q).card : ℝ) * (2 : ℝ) ^ ω q
                  ≤ (k : ℝ) ^ ω q * (2 : ℝ) ^ ω q :=
                    mul_le_mul_of_nonneg_right (hfiber_card q hq) (by positivity)
                _ = ((2 * k : ℕ) : ℝ) ^ ω q := by rw [← mul_pow]; push_cast; ring_nf
            · rw [ite_eq_right hqR]
              have hempty : S.filter (fun d ↦ ∏ i : Fin k, d i = q) = ∅ := by
                ext d; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
                rintro ⟨hdS, hdq⟩
                have hle := (mem_maynardSupportFinset_iff.mp hdS).2.1
                exact hqR ((by exact_mod_cast hdq ▸ hle : (q : ℝ) ≤ (⌊R⌋₊ : ℝ)).trans (Nat.floor_le (by linarith)))
              rw [hempty]; simp
      _ ≤ R * (1 + Real.log R) ^ (2 * k) :=
          sum_pow_cardDistinctFactors_le_self_mul_log_pow (P := P_R) (h := 2 * k) R hR hPR_sq
  calc ∑ d ∈ S, |maynardLambda k R W y d|
      ≤ ∑ d ∈ S, M * Sφ ^ k * (2 : ℝ) ^ ω (∏ i : Fin k, d i) :=
        Finset.sum_le_sum fun d _ ↦ abs_maynardLambda_le y hM hy d
    _ = M * Sφ ^ k * ∑ d ∈ S, (2 : ℝ) ^ ω (∏ i : Fin k, d i) := (Finset.mul_sum _ _ _).symm
    _ ≤ M * ((1 + Real.log R) ^ 2) ^ k * (R * (1 + Real.log R) ^ (2 * k)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSφ_nn hSφ_le k) hM)
          hsum_2w (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = M * (1 + Real.log R) ^ (4 * k) * R := by
        rw [← pow_mul, show 4 * k = 2 * k + 2 * k by omega, pow_add]; ring

private lemma sum_inv_pred_sq_tail_le {D₀ M : ℕ} (hD : 2 ≤ D₀) :
    ∑ n ∈ Finset.Icc (D₀ + 1) M, ((n - 1 : ℕ) : ℝ)⁻¹ ^ 2 ≤ 2 / (D₀ : ℝ) := by
  have htel : ∀ a b : ℕ, 1 ≤ a →
      ∑ m ∈ Finset.Icc a b, ((m : ℝ) - 1)⁻¹ - ∑ m ∈ Finset.Icc a b, (m : ℝ)⁻¹ =
        if a ≤ b then ((a : ℝ) - 1)⁻¹ - (b : ℝ)⁻¹ else 0 := by
    intro a b ha
    induction b with
    | zero =>
      have : ¬ a ≤ 0 := by omega
      simp [this, Finset.Icc_eq_empty (by omega : ¬ a ≤ 0)]
    | succ b ih =>
      by_cases hab : a ≤ b + 1
      · rw [ite_eq_left hab]
        by_cases hab' : a ≤ b
        · rw [Finset.sum_Icc_succ_top hab, Finset.sum_Icc_succ_top hab]
          have ih' := ih
          rw [ite_eq_left hab'] at ih'
          push_cast
          have hcancel : (b : ℝ) + 1 - 1 = (b : ℝ) := by ring
          rw [hcancel]; linarith
        · have heq : b + 1 = a := by omega
          subst heq
          simp
      · rw [ite_eq_right hab, Finset.Icc_eq_empty hab]; simp
  have hshift : ∑ n ∈ Finset.Icc (D₀ + 1) M, ((n - 1 : ℕ) : ℝ)⁻¹ ^ 2 =
      ∑ m ∈ Finset.Icc D₀ (M - 1), (m : ℝ)⁻¹ ^ 2 := by
    refine Finset.sum_bij (fun n _ ↦ n - 1)
      (fun n hn ↦ by rcases Finset.mem_Icc.mp hn with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        have := (Finset.mem_Icc.mp hn₁).1; have := (Finset.mem_Icc.mp hn₂).1; omega)
      (fun m hm ↦ by
        rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
        exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hshift]
  have hbound : ∑ m ∈ Finset.Icc D₀ (M - 1), (m : ℝ)⁻¹ ^ 2 ≤
      ∑ m ∈ Finset.Icc D₀ (M - 1), (((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹) :=
    Finset.sum_le_sum fun m hm ↦ by
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hD.trans (Finset.mem_Icc.mp hm).1)
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hm0 : (0 : ℝ) < (m : ℝ) := by linarith
      rw [show ((m : ℝ) - 1)⁻¹ - (m : ℝ)⁻¹ = (((m : ℝ) - 1) * (m : ℝ))⁻¹ by
        field_simp [hm1.ne', hm0.ne']; ring, sq, ← mul_inv]
      exact inv_anti₀ (mul_pos hm1 hm0) (by nlinarith)
  rw [Finset.sum_sub_distrib, htel D₀ (M - 1) (by omega)] at hbound
  refine hbound.trans ?_
  have hD_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
  have hD1_pos : (0 : ℝ) < (D₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD
    linarith
  by_cases hle : D₀ ≤ M - 1
  · rw [ite_eq_left hle]
    have hM1_nn : (0 : ℝ) ≤ ((M - 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hinv : ((D₀ : ℝ) - 1)⁻¹ ≤ 2 / (D₀ : ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hD1_pos hD_pos]
      have : (2 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD
      linarith
    linarith
  · rw [ite_eq_right hle]; positivity

private lemma sum_sqfree_dvd_prime_inv_totient_le {R : ℝ} {W p : ℕ} (hp : p.Prime) :
    ∑ u ∈ ((Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W).filter (fun u ↦ p ∣ u),
      (Nat.totient u : ℝ)⁻¹ ≤
      ((p - 1 : ℕ) : ℝ)⁻¹ *
        ∑ v ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r ↦ Squarefree r ∧ r.Coprime W),
          (Nat.totient v : ℝ)⁻¹ := by
  let T := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W
  rw [Finset.mul_sum]
  have hmaps : ∀ u ∈ T.filter (fun u ↦ p ∣ u), u / p ∈ T := fun u hu ↦ by
    rcases Finset.mem_filter.mp hu with ⟨huT, hpu⟩
    rcases Finset.mem_filter.mp huT with ⟨hI, hsq, hcop⟩
    have hdvd : u / p ∣ u := ⟨p, (Nat.div_mul_cancel hpu).symm⟩
    have hpos : 0 < u / p := Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hI).1 hpu) hp.pos
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, (Nat.div_le_self u p).trans (Finset.mem_Icc.mp hI).2⟩,
      hsq.squarefree_of_dvd hdvd, hcop.coprime_dvd_left hdvd⟩
  have hinj : Set.InjOn (fun u ↦ u / p) (T.filter fun u ↦ p ∣ u) := fun u₁ h1 u₂ h2 heq ↦ by
    dsimp only at heq
    rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2, heq]
  have hterm : ∀ u ∈ T.filter (fun u ↦ p ∣ u),
      (Nat.totient u : ℝ)⁻¹ = ((p - 1 : ℕ) : ℝ)⁻¹ * (Nat.totient (u / p) : ℝ)⁻¹ := fun u hu ↦ by
    rcases Finset.mem_filter.mp hu with ⟨huT, hpu⟩
    have hsq := (Finset.mem_filter.mp huT).2.1
    have heq : u = p * (u / p) := (Nat.mul_div_cancel' hpu).symm
    have hcop_pv : p.Coprime (u / p) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hqg.trans (Nat.gcd_dvd_left _ _))
      subst q
      have hp2 : p * p ∣ u := heq ▸ mul_dvd_mul_left p (hqg.trans (Nat.gcd_dvd_right _ _))
      exact hp.not_isUnit (hsq p hp2)
    have hphi : Nat.totient u = (p - 1) * Nat.totient (u / p) := by
      conv_lhs => rw [heq]
      rw [Nat.totient_mul hcop_pv, Nat.totient_prime hp]
    rw [hphi, Nat.cast_mul, mul_inv]
  calc ∑ u ∈ T.filter (fun u ↦ p ∣ u), (Nat.totient u : ℝ)⁻¹
      = ∑ u ∈ T.filter (fun u ↦ p ∣ u), ((p - 1 : ℕ) : ℝ)⁻¹ * (Nat.totient (u / p) : ℝ)⁻¹ :=
        Finset.sum_congr rfl hterm
    _ = ∑ v ∈ (T.filter (fun u ↦ p ∣ u)).image (fun u ↦ u / p),
          ((p - 1 : ℕ) : ℝ)⁻¹ * (Nat.totient v : ℝ)⁻¹ :=
        (Finset.sum_image (f := fun v ↦ ((p - 1 : ℕ) : ℝ)⁻¹ * (Nat.totient v : ℝ)⁻¹) fun _ h1 _ h2 heq ↦ hinj h1 h2 heq).symm
    _ ≤ ∑ v ∈ T, ((p - 1 : ℕ) : ℝ)⁻¹ * (Nat.totient v : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          fun _ _ _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))

private def sliceSet (W : ℕ) (R : ℝ) (L : ℕ) (j : Fin L) : Finset ℕ :=
  (Finset.Icc 1 ⌊R ^ (((j : ℕ) + 1 : ℝ) / (L : ℝ))⌋₊ \
    Finset.Icc 1 ⌊R ^ (((j : ℕ) : ℝ) / (L : ℝ))⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W

private lemma mem_sliceSet_iff {W L : ℕ} {R : ℝ} (hR : 1 < R) (hL : 1 ≤ L) (j : Fin L) {r : ℕ} :
    r ∈ sliceSet W R L j ↔
      Squarefree r ∧ r.Coprime W ∧ 2 ≤ r ∧
      ((j : ℕ) : ℝ) / (L : ℝ) < Real.log (r : ℝ) / Real.log R ∧
      Real.log (r : ℝ) / Real.log R ≤ ((j : ℕ) + 1 : ℝ) / (L : ℝ) := by
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hR_pos : 0 < R := by linarith
  have hlo_ge1 : (1 : ℝ) ≤ R ^ (((j : ℕ) : ℝ) / (L : ℝ)) :=
    Real.one_le_rpow hR.le (div_nonneg (Nat.cast_nonneg _) hL_pos.le)
  simp only [sliceSet, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨_, hhi⟩, hnotlo⟩, hsq, hcop⟩
    have hgt_fl : ⌊R ^ (((j : ℕ) : ℝ) / (L : ℝ))⌋₊ < r := by omega
    have hlo_lt : R ^ (((j : ℕ) : ℝ) / (L : ℝ)) < (r : ℝ) :=
      (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt_fl)
    have hr_le : (r : ℝ) ≤ R ^ (((j : ℕ) + 1 : ℝ) / (L : ℝ)) :=
      (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
    have hr2 : 2 ≤ r := by
      have : (1 : ℝ) < (r : ℝ) := hlo_ge1.trans_lt hlo_lt
      have : 1 < r := by exact_mod_cast this
      omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hlog_lo : ((j : ℕ) : ℝ) / (L : ℝ) * Real.log R < Real.log (r : ℝ) := by
      rw [← Real.log_rpow hR_pos]
      exact Real.log_lt_log (by positivity) hlo_lt
    have hlog_hi : Real.log (r : ℝ) ≤ ((j : ℕ) + 1 : ℝ) / (L : ℝ) * Real.log R := by
      rw [← Real.log_rpow hR_pos]
      exact Real.log_le_log hr_pos hr_le
    exact ⟨hsq, hcop, hr2, (lt_div_iff₀ hlogR_pos).mpr hlog_lo, (div_le_iff₀ hlogR_pos).mpr hlog_hi⟩
  · rintro ⟨hsq, hcop, hr2, hlog_lo, hlog_hi⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hlo_lt : R ^ (((j : ℕ) : ℝ) / (L : ℝ)) < (r : ℝ) := by
      have h1 : Real.log (R ^ (((j : ℕ) : ℝ) / (L : ℝ))) < Real.log (r : ℝ) := by
        rw [Real.log_rpow hR_pos]; exact (lt_div_iff₀ hlogR_pos).mp hlog_lo
      exact (Real.log_lt_log_iff (by positivity) hr_pos).mp h1
    have hhi_le : (r : ℝ) ≤ R ^ (((j : ℕ) + 1 : ℝ) / (L : ℝ)) := by
      have h1 : Real.log (r : ℝ) ≤ Real.log (R ^ (((j : ℕ) + 1 : ℝ) / (L : ℝ))) := by
        rw [Real.log_rpow hR_pos]; exact (div_le_iff₀ hlogR_pos).mp hlog_hi
      exact (Real.log_le_log_iff hr_pos (by positivity)).mp h1
    refine ⟨⟨⟨by omega, Nat.le_floor hhi_le⟩, fun ⟨_, hle⟩ ↦ ?_⟩, hsq, hcop⟩
    have : (r : ℝ) ≤ R ^ (((j : ℕ) : ℝ) / (L : ℝ)) :=
      (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))
    linarith

private lemma sliceSet_subset_T {W L : ℕ} {R : ℝ} (hR : 1 < R) (hL : 1 ≤ L) (j : Fin L) :
    sliceSet W R L j ⊆ (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W := by
  intro r hr
  have h := (mem_sliceSet_iff hR hL j).mp hr
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR
  have hle1 : ((j : ℕ) + 1 : ℝ) / (L : ℝ) ≤ 1 :=
    (div_le_one hL_pos).mpr (by exact_mod_cast j.isLt)
  have hlog_le : Real.log (r : ℝ) ≤ Real.log R :=
    ((div_le_iff₀ hlogR_pos).mp (h.2.2.2.2.trans hle1)).trans_eq (one_mul _)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hrR : (r : ℝ) ≤ R := (Real.log_le_log_iff hr_pos (by linarith)).mp hlog_le
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hrR⟩, h.1, h.2.1⟩

private lemma pairwise_disjoint_sliceSet {W L : ℕ} {R : ℝ} (hR : 1 < R) (hL : 1 ≤ L) :
    Set.Pairwise ((Finset.univ : Finset (Fin L)) : Set (Fin L)) fun j₁ j₂ ↦
      Disjoint (sliceSet W R L j₁) (sliceSet W R L j₂) := by
  intro j₁ _ j₂ _ hne
  refine Finset.disjoint_left.mpr fun r h1 h2 ↦ ?_
  have h1' := (mem_sliceSet_iff hR hL j₁).mp h1
  have h2' := (mem_sliceSet_iff hR hL j₂).mp h2
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have : ((j₁ : ℕ) + 1 : ℝ) / (L : ℝ) ≤ ((j₂ : ℕ) : ℝ) / (L : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hL_pos.le
    linarith [h1'.2.2.2.2, h2'.2.2.2.1]
  · have : ((j₂ : ℕ) + 1 : ℝ) / (L : ℝ) ≤ ((j₁ : ℕ) : ℝ) / (L : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgt) hL_pos.le
    linarith [h2'.2.2.2.2, h1'.2.2.2.1]

private lemma abs_sum_inv_totient_sliceSet_sub_le {W L : ℕ} {R C_W : ℝ}
    (hR : 1 < R) (hL : 1 ≤ L)
    (hCW : ∀ x : ℝ, 1 ≤ x →
      |∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ Squarefree n ∧ n.Coprime W),
          (Nat.totient n : ℝ)⁻¹ -
        (Nat.totient W : ℝ) / (W : ℝ) * Real.log x| ≤ C_W)
    (j : Fin L) :
    |∑ r ∈ sliceSet W R L j, (Nat.totient r : ℝ)⁻¹ -
      ((Nat.totient W : ℝ) / (W : ℝ) * Real.log R) / (L : ℝ)| ≤ 2 * C_W := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hR_pos : 0 < R := by linarith
  let x1 : ℝ := R ^ (((j : ℕ) : ℝ) / (L : ℝ))
  let x2 : ℝ := R ^ (((j : ℕ) + 1 : ℝ) / (L : ℝ))
  have hx1_ge1 : 1 ≤ x1 := Real.one_le_rpow hR.le (div_nonneg (Nat.cast_nonneg _) hL_pos.le)
  have hx1_le_x2 : x1 ≤ x2 := Real.rpow_le_rpow_of_exponent_le hR.le
    (div_le_div_of_nonneg_right (by linarith) hL_pos.le)
  have hx2_ge1 : 1 ≤ x2 := hx1_ge1.trans hx1_le_x2
  have hsub : (Finset.Icc 1 ⌊x1⌋₊).filter (fun n ↦ Squarefree n ∧ n.Coprime W) ⊆
      (Finset.Icc 1 ⌊x2⌋₊).filter (fun n ↦ Squarefree n ∧ n.Coprime W) :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono hx1_le_x2))
  have hsdiff : sliceSet W R L j =
      (Finset.Icc 1 ⌊x2⌋₊).filter (fun n ↦ Squarefree n ∧ n.Coprime W) \
      (Finset.Icc 1 ⌊x1⌋₊).filter (fun n ↦ Squarefree n ∧ n.Coprime W) := by
    ext r; simp only [sliceSet, x1, x2, Finset.mem_filter, Finset.mem_sdiff]; tauto
  have hsum_eq : ∑ r ∈ sliceSet W R L j, (Nat.totient r : ℝ)⁻¹ =
      (∑ n ∈ (Finset.Icc 1 ⌊x2⌋₊).filter (fun n ↦ Squarefree n ∧ n.Coprime W), (Nat.totient n : ℝ)⁻¹) -
      (∑ n ∈ (Finset.Icc 1 ⌊x1⌋₊).filter (fun n ↦ Squarefree n ∧ n.Coprime W), (Nat.totient n : ℝ)⁻¹) := by
    rw [hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have hlog_diff : (Nat.totient W : ℝ) / (W : ℝ) * Real.log x2 -
      (Nat.totient W : ℝ) / (W : ℝ) * Real.log x1 =
      ((Nat.totient W : ℝ) / (W : ℝ) * Real.log R) / (L : ℝ) := by
    dsimp only [x1, x2]
    rw [Real.log_rpow hR_pos, Real.log_rpow hR_pos]
    ring
  rw [hsum_eq, ← hlog_diff]
  have h1 := hCW x1 hx1_ge1
  have h2 := hCW x2 hx2_ge1
  calc |(∑ n ∈ (Finset.Icc 1 ⌊x2⌋₊).filter (fun n ↦ Squarefree n ∧ n.Coprime W), (Nat.totient n : ℝ)⁻¹ -
          ∑ n ∈ (Finset.Icc 1 ⌊x1⌋₊).filter (fun n ↦ Squarefree n ∧ n.Coprime W), (Nat.totient n : ℝ)⁻¹) -
          ((Nat.totient W : ℝ) / (W : ℝ) * Real.log x2 -
          (Nat.totient W : ℝ) / (W : ℝ) * Real.log x1)|
      = |(∑ n ∈ (Finset.Icc 1 ⌊x2⌋₊).filter (fun n ↦ Squarefree n ∧ n.Coprime W), (Nat.totient n : ℝ)⁻¹ -
          (Nat.totient W : ℝ) / (W : ℝ) * Real.log x2) -
          (∑ n ∈ (Finset.Icc 1 ⌊x1⌋₊).filter (fun n ↦ Squarefree n ∧ n.Coprime W), (Nat.totient n : ℝ)⁻¹ -
          (Nat.totient W : ℝ) / (W : ℝ) * Real.log x1)| := by ring_nf
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

private def gridCube (m L : ℕ) (a : Fin m → Fin L) : Set (Fin m → ℝ) :=
  Set.univ.pi fun i : Fin m ↦ Set.Icc (((a i : ℕ) : ℝ) / (L : ℝ)) (((a i : ℕ) + 1 : ℝ) / (L : ℝ))

private def intGrid (m L : ℕ) : Finset (Fin m → Fin L) :=
  Finset.univ.filter fun a ↦ ∑ i : Fin m, ((a i : ℕ) + 1) ≤ L

private def outGrid (m L : ℕ) : Finset (Fin m → Fin L) :=
  Finset.univ.filter fun a ↦ ∑ i : Fin m, (a i : ℕ) ≤ L

private lemma volume_gridCube (m L : ℕ) (a : Fin m → Fin L) :
    MeasureTheory.volume (gridCube m L a) = ENNReal.ofReal ((1 / (L : ℝ)) ^ m) := by
  simp only [gridCube, MeasureTheory.volume_pi_pi, Real.volume_Icc]
  have hdiff : ∀ i : Fin m, ((a i : ℕ) + 1 : ℝ) / (L : ℝ) - ((a i : ℕ) : ℝ) / (L : ℝ) = 1 / (L : ℝ) :=
    fun _ ↦ by ring
  simp_rw [hdiff, Finset.prod_const, Finset.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

private lemma volume_gridCube_inter_eq_zero {m L : ℕ} {a b : Fin m → Fin L} (hne : a ≠ b) :
    MeasureTheory.volume (gridCube m L a ∩ gridCube m L b) = 0 := by
  have hex : ∃ i : Fin m, a i ≠ b i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) (a i).isLt)
  have hlen_le : min (((a i : ℕ) + 1 : ℝ) / (L : ℝ)) (((b i : ℕ) + 1 : ℝ) / (L : ℝ)) ≤
      max (((a i : ℕ) : ℝ) / (L : ℝ)) (((b i : ℕ) : ℝ) / (L : ℝ)) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have h1 : ((a i : ℕ) + 1 : ℝ) / (L : ℝ) ≤ ((b i : ℕ) : ℝ) / (L : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hL_pos.le
      exact (min_le_left _ _).trans (h1.trans (le_max_right _ _))
    · have h1 : ((b i : ℕ) + 1 : ℝ) / (L : ℝ) ≤ ((a i : ℕ) : ℝ) / (L : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgt) hL_pos.le
      exact (min_le_right _ _).trans (h1.trans (le_max_left _ _))
  have hsub : gridCube m L a ∩ gridCube m L b ⊆
      Set.univ.pi fun j : Fin m ↦
        if j = i then
          Set.Icc (max (((a i : ℕ) : ℝ) / (L : ℝ)) (((b i : ℕ) : ℝ) / (L : ℝ)))
                  (min (((a i : ℕ) + 1 : ℝ) / (L : ℝ)) (((b i : ℕ) + 1 : ℝ) / (L : ℝ)))
        else Set.Icc (0 : ℝ) 1 := fun x ⟨hx1, hx2⟩ j _ ↦ by
    by_cases hji : j = i
    · subst hji; dsimp only; rw [ite_eq_left rfl]
      exact ⟨max_le (hx1 j (Set.mem_univ _)).1 (hx2 j (Set.mem_univ _)).1,
        le_min (hx1 j (Set.mem_univ _)).2 (hx2 j (Set.mem_univ _)).2⟩
    · dsimp only; rw [ite_eq_right hji]
      have hj := hx1 j (Set.mem_univ _)
      exact ⟨(div_nonneg (Nat.cast_nonneg _) hL_pos.le).trans hj.1,
        hj.2.trans ((div_le_one hL_pos).mpr (by exact_mod_cast (a j).isLt))⟩
  refine MeasureTheory.measure_mono_null hsub ?_
  rw [MeasureTheory.volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [ite_eq_left rfl, Real.volume_Icc, ENNReal.ofReal_eq_zero]
  linarith

private lemma gridCube_subset_standardSimplex {m L : ℕ} (hL : 1 ≤ L) {a : Fin m → Fin L}
    (ha : a ∈ intGrid m L) : gridCube m L a ⊆ standardSimplex m := fun t ht ↦ by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  refine ⟨fun i ↦ (div_nonneg (Nat.cast_nonneg _) hL_pos.le).trans (ht i (Set.mem_univ _)).1, ?_⟩
  calc ∑ i : Fin m, t i ≤ ∑ i : Fin m, (((a i : ℕ) + 1 : ℝ) / (L : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ (ht i (Set.mem_univ _)).2
    _ = ((∑ i : Fin m, ((a i : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
        rw [← Finset.sum_div]; push_cast; rfl
    _ ≤ (L : ℝ) / (L : ℝ) := div_le_div_of_nonneg_right
        (by exact_mod_cast (Finset.mem_filter.mp ha).2) hL_pos.le
    _ = 1 := div_self hL_pos.ne'

private lemma standardSimplex_subset_biUnion_outGrid {m L : ℕ} (hL : 1 ≤ L) :
    standardSimplex m ⊆ ⋃ a ∈ outGrid m L, gridCube m L a := fun t ⟨h0, hsum⟩ ↦ by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  let a : Fin m → Fin L := fun i ↦ ⟨min (L - 1) ⌊t i * (L : ℝ)⌋₊, by omega⟩
  have hlo : ∀ i : Fin m, ((a i : ℕ) : ℝ) / (L : ℝ) ≤ t i := fun i ↦ by
    rw [div_le_iff₀ hL_pos]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg (h0 i) hL_pos.le))
  have hhi : ∀ i : Fin m, t i ≤ ((a i : ℕ) + 1 : ℝ) / (L : ℝ) := fun i ↦ by
    rw [le_div_iff₀ hL_pos]
    have hti1 : t i ≤ 1 := (Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)).trans hsum
    by_cases hfl : ⌊t i * (L : ℝ)⌋₊ ≤ L - 1
    · have : (a i : ℕ) = ⌊t i * (L : ℝ)⌋₊ := min_eq_right hfl
      rw [this]; exact (Nat.lt_floor_add_one _).le
    · have : (a i : ℕ) = L - 1 := min_eq_left (by omega)
      rw [this, show ((L - 1 : ℕ) : ℝ) + 1 = (L : ℝ) by exact_mod_cast (show L - 1 + 1 = L by omega)]
      nlinarith
  have ha_out : a ∈ outGrid m L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle : ((∑ i : Fin m, (a i : ℕ) : ℕ) : ℝ) / (L : ℝ) ≤ 1 := by
      calc ((∑ i : Fin m, (a i : ℕ) : ℕ) : ℝ) / (L : ℝ)
          = ∑ i : Fin m, ((a i : ℕ) : ℝ) / (L : ℝ) := by rw [← Finset.sum_div]; push_cast; rfl
        _ ≤ ∑ i : Fin m, t i := Finset.sum_le_sum fun i _ ↦ hlo i
        _ ≤ 1 := hsum
    exact_mod_cast (div_le_one hL_pos).mp hle
  exact Set.mem_biUnion ha_out fun i _ ↦ ⟨hlo i, hhi i⟩

private lemma card_outGrid_sdiff_intGrid_le (m L : ℕ) :
    ((outGrid m L \ intGrid m L).card : ℝ) ≤ (m : ℝ) * (L : ℝ) ^ (m - 1) := by
  by_cases hm : m = 0
  · subst hm
    have : outGrid 0 L \ intGrid 0 L = ∅ := by
      ext a; simp [outGrid, intGrid]
    simp [this]
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    by_cases hL0 : L = 0
    · subst hL0
      have : outGrid m 0 \ intGrid m 0 = ∅ := by
        ext a; simp only [Finset.notMem_empty, iff_false]; exact absurd (a ⟨0, hm1⟩).isLt (by omega)
      rw [this]; simp; positivity
    · let last : Fin m := ⟨m - 1, by omega⟩
      let prev : Fin (m - 1) → Fin m := fun j ↦ ⟨j.1, by omega⟩
      let target : Finset (ℕ × (Fin (m - 1) → Fin L)) := Finset.Icc (L + 1 - m) L ×ˢ Finset.univ
      let φ : (Fin m → Fin L) → ℕ × (Fin (m - 1) → Fin L) :=
        fun a ↦ (∑ i : Fin m, (a i : ℕ), fun j ↦ a (prev j))
      have hmaps : ∀ a ∈ outGrid m L \ intGrid m L, φ a ∈ target := fun a ha ↦ by
        have hout := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2
        have hnot := (Finset.mem_sdiff.mp ha).2
        have hgt : L < ∑ i : Fin m, ((a i : ℕ) + 1) := by
          by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hle⟩)
        have hsum_add : ∑ i : Fin m, ((a i : ℕ) + 1) = (∑ i : Fin m, (a i : ℕ)) + m := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin]; ring
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [φ]; omega, hout⟩, Finset.mem_univ _⟩
      have hinj : Set.InjOn φ (outGrid m L \ intGrid m L) := fun a _ b _ heq ↦ by
        have hsum : ∑ i : Fin m, (a i : ℕ) = ∑ i : Fin m, (b i : ℕ) := congrArg Prod.fst heq
        have hprev : ∀ j : Fin (m - 1), a (prev j) = b (prev j) := fun j ↦ congrFun (congrArg Prod.snd heq) j
        have hsplit : ∀ c : Fin m → Fin L,
            ∑ i : Fin m, (c i : ℕ) = (∑ j : Fin (m - 1), (c (prev j) : ℕ)) + (c last : ℕ) := fun c ↦ by
          have h1 := (Finset.sum_erase_add Finset.univ (fun i : Fin m ↦ (c i : ℕ)) (Finset.mem_univ last)).symm
          rw [h1]; congr 1
          refine Finset.sum_bij (fun i hi ↦ (⟨i.1, by
            have : i ≠ last := (Finset.mem_erase.mp hi).1
            have : i.1 ≠ m - 1 := fun h ↦ this (Fin.ext h)
            omega⟩ : Fin (m - 1)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ ↦ ⟨prev j, Finset.mem_erase.mpr ⟨fun h ↦ by
              have := congrArg Fin.val h; dsimp [prev, last] at this; omega, Finset.mem_univ _⟩, rfl⟩)
            (fun _ _ ↦ rfl)
        have hlast_val : (a last : ℕ) = (b last : ℕ) := by
          have hprev_sum : ∑ j : Fin (m - 1), (a (prev j) : ℕ) = ∑ j : Fin (m - 1), (b (prev j) : ℕ) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hprev j]
          linarith [hsplit a, hsplit b]
        funext i
        by_cases hi : i.1 < m - 1
        · exact hprev ⟨i.1, hi⟩
        · have hil : i = last := Fin.ext (by dsimp [last]; omega)
          subst hil; exact Fin.ext hlast_val
      have hcard : (outGrid m L \ intGrid m L).card ≤ target.card :=
        Finset.card_le_card_of_injOn φ hmaps (by rwa [Finset.coe_sdiff])
      have htarg : target.card ≤ m * L ^ (m - 1) := by
        simp only [target, Finset.card_product, Nat.card_Icc, Finset.card_univ, Fintype.card_pi,
          Fintype.card_fin, Finset.prod_const]
        exact Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast hcard.trans htarg

private lemma setIntegral_biUnion_gridCube {m L : ℕ} (T : Finset (Fin m → Fin L))
    {f : (Fin m → ℝ) → ℝ} (hcont : ∀ a ∈ T, ContinuousOn f (gridCube m L a)) :
    ∫ t in ⋃ a ∈ T, gridCube m L a, f t = ∑ a ∈ T, ∫ t in gridCube m L a, f t := by
  classical
  have hcomp : ∀ a, IsCompact (gridCube m L a) := fun a ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmeas : ∀ a, MeasurableSet (gridCube m L a) := fun a ↦ (hcomp a).isClosed.measurableSet
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a S haS ih =>
    have hcont_a := hcont a (Finset.mem_insert_self a S)
    have hcont_S := fun b hb ↦ hcont b (Finset.mem_insert_of_mem hb)
    have hint_a : MeasureTheory.IntegrableOn f (gridCube m L a) MeasureTheory.volume :=
      hcont_a.integrableOn_compact (hcomp a)
    have hint_S : MeasureTheory.IntegrableOn f (⋃ b ∈ S, gridCube m L b) MeasureTheory.volume := by
      have hgen : ∀ U : Finset (Fin m → Fin L), (∀ b ∈ U, ContinuousOn f (gridCube m L b)) →
          MeasureTheory.IntegrableOn f (⋃ b ∈ U, gridCube m L b) MeasureTheory.volume := fun U ↦ by
        induction U using Finset.induction_on with
        | empty => intro _; simp
        | @insert b U' hbU ihU =>
          intro hU
          rw [Finset.set_biUnion_insert]
          exact ((hU b (Finset.mem_insert_self b U')).integrableOn_compact (hcomp b)).union
            (ihU fun c hc ↦ hU c (Finset.mem_insert_of_mem hc))
      exact hgen S hcont_S
    have haed : MeasureTheory.AEDisjoint MeasureTheory.volume (gridCube m L a)
        (⋃ b ∈ S, gridCube m L b) := by
      rw [MeasureTheory.AEDisjoint, Set.inter_iUnion₂]
      exact (MeasureTheory.measure_biUnion_null_iff S.countable_toSet).mpr fun b hb ↦
        volume_gridCube_inter_eq_zero fun hab ↦ haS (hab ▸ hb)
    rw [Finset.set_biUnion_insert, Finset.sum_insert haS,
      MeasureTheory.setIntegral_union₀ haed
        (MeasurableSet.biUnion S.countable_toSet fun b _ ↦ hmeas b).nullMeasurableSet hint_a hint_S,
      ih hcont_S]

private lemma setIntegral_union_le_of_nonneg {α : Type*} [MeasurableSpace α]
    {ν : MeasureTheory.Measure α} {s t : Set α} {f : α → ℝ}
    (hs : MeasureTheory.IntegrableOn f s ν) (ht : MeasureTheory.IntegrableOn f t ν)
    (hms : MeasurableSet s) (hmt : MeasurableSet t) (hf : ∀ x, 0 ≤ f x) :
    MeasureTheory.integral (ν.restrict (s ∪ t)) f ≤
      MeasureTheory.integral (ν.restrict s) f + MeasureTheory.integral (ν.restrict t) f := by
  have hts : t \ s ⊆ t := Set.sdiff_subset
  rw [← Set.union_sdiff_self, MeasureTheory.setIntegral_union
    disjoint_sdiff_self_right (hmt.diff hms) hs (ht.mono_set hts)]
  exact add_le_add le_rfl (MeasureTheory.setIntegral_mono_set ht
    (Filter.Eventually.of_forall hf) (Filter.Eventually.of_forall hts))

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + (∑ x ∈ t, f x) := by
  rw [← Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)]
  linarith [Finset.sum_nonneg (s := s ∩ t) fun x hx ↦ hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)]

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α}
    {t : α → Finset β} {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg fun x _ ↦ hf x).trans (add_le_add le_rfl ih)

private lemma maynardS1Diag_riemann_upper {k L W : ℕ} {R γ η M δ η_uc : ℝ}
    {G : (Fin (k + 1) → ℝ) → ℝ}
    (hL1 : 1 ≤ L) (hR1 : 1 < R) (hγ_pos : 0 < γ) (hη_pos : 0 < η) (hM_nn : 0 ≤ M)
    (hδ_pos : 0 < δ) (hη_uc_pos : 0 < η_uc) (hL_uc : 1 / (L : ℝ) < η_uc)
    (hG_cont : ContinuousOn G (standardSimplex (k + 1)))
    (hG_nn : ∀ t, 0 ≤ G t) (hG_le : ∀ t ∈ standardSimplex (k + 1), G t ≤ M)
    (huc : ∀ x ∈ standardSimplex (k + 1), ∀ y ∈ standardSimplex (k + 1),
      dist x y < η_uc → dist (G x) (G y) < δ)
    (hSφ_le_2γ : ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r ↦ Squarefree r ∧ r.Coprime W),
      (Nat.totient r : ℝ)⁻¹ ≤ 2 * γ)
    (hslice_hi : ∀ j : Fin L, ∑ r ∈ sliceSet W R L j, (Nat.totient r : ℝ)⁻¹ ≤ (1 + η) * (γ / (L : ℝ))) :
    let pt : (Fin (k + 1) → ℕ) → (Fin (k + 1) → ℝ) := fun r i ↦ Real.log (r i : ℝ) / Real.log R
    let y : (Fin (k + 1) → ℕ) → ℝ := fun r ↦ G (pt r)
    let I : ℝ := standardSimplexEnergy (k + 1) G
    ∑ r ∈ maynardSupportFinset (k + 1) R W, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ) ≤
      γ ^ (k + 1) * ((1 + η) ^ (k + 1) * (I + 2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ)) +
        ((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k / γ) := by
  intro pt y I
  let S := maynardSupportFinset (k + 1) R W
  let T := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W
  let Sφ : ℝ := ∑ r ∈ T, (Nat.totient r : ℝ)⁻¹
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR1
  have hSφ_nn : 0 ≤ Sφ := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hpt_mem : ∀ r ∈ S, pt r ∈ standardSimplex (k + 1) := fun r hr ↦ by
    rcases mem_maynardSupportFinset_iff.mp hr with ⟨h1, hle, _, _⟩
    refine ⟨fun i ↦ div_nonneg (Real.log_nonneg (by exact_mod_cast h1 i)) hlogR_pos.le, ?_⟩
    rw [← Finset.sum_div, div_le_one hlogR_pos]
    rw [← Real.log_prod fun i _ ↦ by exact_mod_cast (Nat.pos_iff_ne_zero.mp (h1 i))]
    have hprod_le : (∏ i : Fin (k + 1), (r i : ℝ)) ≤ R := by
      rw [← Nat.cast_prod]
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))
    exact Real.log_le_log (Finset.prod_pos fun i _ ↦ by exact_mod_cast h1 i) hprod_le
  have hy_bound : ∀ r ∈ S, |y r| ≤ M := fun r hr ↦ by
    dsimp [y]; rw [abs_of_nonneg (hG_nn _)]; exact hG_le _ (hpt_mem r hr)
  let S_ge2 := S.filter fun r ↦ ∀ i : Fin (k + 1), 2 ≤ r i
  let S_one := S.filter fun r ↦ ∃ i : Fin (k + 1), r i = 1
  have hsplit : ∑ r ∈ S, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ) ≤
      (∑ r ∈ S_ge2, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ)) +
      (∑ r ∈ S_one, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ)) := by
    have hunion : S ⊆ S_ge2 ∪ S_one := fun r hr ↦ by
      by_cases hall : ∀ i : Fin (k + 1), 2 ≤ r i
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, hall⟩)
      · push Not at hall; obtain ⟨i, hi⟩ := hall
        have h1 := (mem_maynardSupportFinset_iff.mp hr).1 i
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr, i, by omega⟩)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ ↦ div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)).trans
      (sum_union_le_of_nonneg fun _ _ ↦ by positivity)
  have hS_one_le : ∑ r ∈ S_one, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ) ≤
      γ ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k / γ) := by
    have hsub_u : S_one ⊆ Finset.univ.biUnion fun i : Fin (k + 1) ↦
        (Fintype.piFinset fun j : Fin (k + 1) ↦ if j = i then {1} else T) := fun r hr ↦ by
      rcases Finset.mem_filter.mp hr with ⟨hrS, i, hi⟩
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Fintype.mem_piFinset.mpr fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simp [hi]
      · rw [ite_eq_right hji]
        rcases mem_maynardSupportFinset_iff.mp hrS with ⟨h1, hle, hsq, hcop⟩
        have hdvd : r j ∣ ∏ l : Fin (k + 1), r l := Finset.dvd_prod_of_mem r (Finset.mem_univ j)
        have hpos : 0 < ∏ l : Fin (k + 1), r l := Finset.prod_pos fun l _ ↦ h1 l
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1 j, (Nat.le_of_dvd hpos hdvd).trans hle⟩,
          hsq.squarefree_of_dvd hdvd, hcop.coprime_dvd_left hdvd⟩
    calc ∑ r ∈ S_one, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ)
        ≤ ∑ r ∈ S_one, M ^ 2 * ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ)⁻¹ :=
          Finset.sum_le_sum fun r hr ↦ by
            rw [div_eq_mul_inv, Finset.prod_inv_distrib]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (hy_bound r (Finset.mem_filter.mp hr).1) 2 |>
                fun h ↦ by rwa [sq_abs] at h) (by positivity)
      _ ≤ ∑ i : Fin (k + 1), ∑ r ∈ (Fintype.piFinset fun j : Fin (k + 1) ↦ if j = i then {1} else T),
            M ^ 2 * ∏ j : Fin (k + 1), (Nat.totient (r j) : ℝ)⁻¹ :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))).trans
            (sum_biUnion_le_of_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)))
      _ = ∑ _i : Fin (k + 1), M ^ 2 * Sφ ^ k := Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.mul_sum]; congr 1
          rw [← Finset.prod_univ_sum (t := fun j : Fin (k + 1) ↦ if j = i then ({1} : Finset ℕ) else T)
            (f := fun _ x ↦ (Nat.totient x : ℝ)⁻¹),
            ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
          simp
          rw [Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.mem_erase.mp hj).1]]
          simp [Sφ]
      _ = ((k + 1 : ℕ) : ℝ) * M ^ 2 * Sφ ^ k := by simp; ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 * γ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSφ_nn hSφ_le_2γ k) (by positivity)
      _ = γ ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k / γ) := by
          rw [mul_pow, pow_succ]; field_simp [hγ_pos.ne']; ring
  have hS_ge2_le : ∑ r ∈ S_ge2, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ) ≤
      γ ^ (k + 1) * ((1 + η) ^ (k + 1) * (I + 2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ))) := by
    let box : (Fin (k + 1) → Fin L) → Finset (Fin (k + 1) → ℕ) :=
      fun a ↦ Fintype.piFinset fun i ↦ sliceSet W R L (a i)
    have hsub_out : S_ge2 ⊆ (outGrid (k + 1) L).biUnion box := fun r hr ↦ by
      rcases Finset.mem_filter.mp hr with ⟨hrS, hr2⟩
      have hpt := hpt_mem r hrS
      have ha_ex : ∀ i : Fin (k + 1), ∃ j : Fin L, r i ∈ sliceSet W R L j := fun i ↦ by
        have hi2 := hr2 i
        have hti_pos : 0 < pt r i := div_pos (Real.log_pos (by exact_mod_cast (show 1 < r i by omega))) hlogR_pos
        have hti_le1 : pt r i ≤ 1 := (Finset.single_le_sum (fun l _ ↦ hpt.1 l) (Finset.mem_univ i)).trans hpt.2
        let jval := ⌈pt r i * (L : ℝ)⌉₊ - 1
        have hceil_pos : 1 ≤ ⌈pt r i * (L : ℝ)⌉₊ :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (mul_pos hti_pos hL_pos)).ne'
        have hceil_le : ⌈pt r i * (L : ℝ)⌉₊ ≤ L := Nat.ceil_le.mpr (by nlinarith only [hti_le1, hL_pos])
        refine ⟨⟨jval, by omega⟩, (mem_sliceSet_iff hR1 hL1 _).mpr ?_⟩
        rcases mem_maynardSupportFinset_iff.mp hrS with ⟨_, _, hsq, hcop⟩
        have hdvd : r i ∣ ∏ l : Fin (k + 1), r l := Finset.dvd_prod_of_mem r (Finset.mem_univ i)
        refine ⟨hsq.squarefree_of_dvd hdvd, hcop.coprime_dvd_left hdvd, hi2, ?_, ?_⟩
        · have hlt : (jval : ℝ) < pt r i * (L : ℝ) :=
            Nat.lt_ceil.mp (show jval < ⌈pt r i * (L : ℝ)⌉₊ by omega)
          exact (div_lt_iff₀ hL_pos).mpr (by simpa [pt] using hlt)
        · rw [show ((jval : ℕ) + 1 : ℝ) = (⌈pt r i * (L : ℝ)⌉₊ : ℝ) by
            exact_mod_cast (show jval + 1 = ⌈pt r i * (L : ℝ)⌉₊ by omega)]
          exact (div_le_div_iff₀ hlogR_pos hL_pos).mpr (by
            have hce : pt r i * (L : ℝ) ≤ (⌈pt r i * (L : ℝ)⌉₊ : ℝ) := Nat.le_ceil (pt r i * (L : ℝ)); exact (div_le_iff₀ hlogR_pos).mp (by rwa [← div_mul_eq_mul_div]))
      choose a ha using ha_ex
      have ha_out : a ∈ outGrid (k + 1) L := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hlt : ∑ i : Fin (k + 1), ((a i : ℕ) : ℝ) / (L : ℝ) < 1 := by
          calc ∑ i : Fin (k + 1), ((a i : ℕ) : ℝ) / (L : ℝ)
              < ∑ i : Fin (k + 1), pt r i :=
                Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
                  ((mem_sliceSet_iff hR1 hL1 (a i)).mp (ha i)).2.2.2.1
            _ ≤ 1 := hpt.2
        have : ((∑ i : Fin (k + 1), (a i : ℕ) : ℕ) : ℝ) / (L : ℝ) ≤ 1 := by
          push_cast; rw [Finset.sum_div]; exact hlt.le
        exact_mod_cast (div_le_one hL_pos).mp this
      exact Finset.mem_biUnion.mpr ⟨a, ha_out, Fintype.mem_piFinset.mpr ha⟩
    have hbox_wt : ∀ a : Fin (k + 1) → Fin L,
        ∑ r ∈ box a, (∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ))⁻¹ ≤ ((1 + η) * (γ / (L : ℝ))) ^ (k + 1) :=
      fun a ↦ by
        calc ∑ r ∈ box a, (∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ))⁻¹
            = ∑ r ∈ box a, ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ)⁻¹ :=
              Finset.sum_congr rfl fun r _ ↦ (Finset.prod_inv_distrib (f := fun i ↦ (Nat.totient (r i) : ℝ))).symm
          _ = ∏ i : Fin (k + 1), ∑ x ∈ sliceSet W R L (a i), (Nat.totient x : ℝ)⁻¹ :=
              (Finset.prod_univ_sum (t := fun i ↦ sliceSet W R L (a i))
                (f := fun _ x ↦ (Nat.totient x : ℝ)⁻¹)).symm
          _ ≤ ∏ _i : Fin (k + 1), ((1 + η) * (γ / (L : ℝ))) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
                fun i _ ↦ hslice_hi (a i)
          _ = ((1 + η) * (γ / (L : ℝ))) ^ (k + 1) := by simp
    have hterm_nn : ∀ r : Fin (k + 1) → ℕ, 0 ≤ (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ) :=
      fun r ↦ div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hpart : ∑ r ∈ S_ge2, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ) ≤
        ∑ a ∈ outGrid (k + 1) L,
          ∑ r ∈ S_ge2 ∩ box a, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ) := by
      calc ∑ r ∈ S_ge2, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ)
          ≤ ∑ r ∈ (outGrid (k + 1) L).biUnion (fun a ↦ S_ge2 ∩ box a),
              (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun r hr ↦ by
              obtain ⟨a, ha, hrb⟩ := Finset.mem_biUnion.mp (hsub_out hr)
              exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_inter.mpr ⟨hr, hrb⟩⟩)
              fun r _ _ ↦ hterm_nn r
        _ ≤ _ := sum_biUnion_le_of_nonneg hterm_nn
    have hcube_int : ∀ a ∈ intGrid (k + 1) L,
        ∑ r ∈ S_ge2 ∩ box a, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ) ≤
        ((1 + η) * γ) ^ (k + 1) *
          ((∫ t in gridCube (k + 1) L a, (G t) ^ 2) + (2 * M * δ + δ ^ 2) * (1 / (L : ℝ)) ^ (k + 1)) :=
      fun a ha ↦ by
        have hsub_simplex := gridCube_subset_standardSimplex hL1 ha
        have hpt_sq_le : ∀ r ∈ S_ge2 ∩ box a,
            (y r) ^ 2 * (1 / (L : ℝ)) ^ (k + 1) ≤
            (∫ t in gridCube (k + 1) L a, (G t) ^ 2) + (2 * M * δ + δ ^ 2) * (1 / (L : ℝ)) ^ (k + 1) :=
          fun r hr ↦ by
            have hrS := (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).1
            have hrb := Fintype.mem_piFinset.mp (Finset.mem_inter.mp hr).2
            have hpt_in : ∀ t ∈ gridCube (k + 1) L a, (y r) ^ 2 ≤ (G t) ^ 2 + (2 * M * δ + δ ^ 2) :=
              fun t ht ↦ by
                have hdist_lt : dist (pt r) t < η_uc := by
                  refine (dist_pi_lt_iff hη_uc_pos).mpr fun i ↦ ?_
                  have hr_i := (mem_sliceSet_iff hR1 hL1 (a i)).mp (hrb i)
                  have ht_i := ht i (Set.mem_univ i)
                  have hdiff : |pt r i - t i| ≤ 1 / (L : ℝ) := by
                    have ht_i' : ((a i : ℕ) : ℝ) / (L : ℝ) ≤ t i ∧ t i ≤ ((a i : ℕ) + 1 : ℝ) / (L : ℝ) := ht_i
                    have hlo_r : ((a i : ℕ) : ℝ) / (L : ℝ) < pt r i := hr_i.2.2.2.1
                    have hhi_r : pt r i ≤ ((a i : ℕ) + 1 : ℝ) / (L : ℝ) := hr_i.2.2.2.2
                    have hstep : ((a i : ℕ) + 1 : ℝ) / (L : ℝ) - ((a i : ℕ) : ℝ) / (L : ℝ) = 1 / (L : ℝ) := by ring
                    rw [abs_le]; constructor <;> linarith only [hlo_r, hhi_r, ht_i'.1, ht_i'.2, hstep]
                  exact (by simpa [Real.dist_eq] using hdiff : dist (pt r i) (t i) ≤ 1 / (L : ℝ)).trans_lt hL_uc
                have hG_diff : |G (pt r) - G t| < δ := by
                  simpa [Real.dist_eq] using huc (pt r) (hpt_mem r hrS) t (hsub_simplex ht) hdist_lt
                have hG_le_t : G t ≤ M := hG_le t (hsub_simplex ht)
                have hG_nn_t : 0 ≤ G t := hG_nn t
                have hpr_le : G (pt r) ≤ G t + δ := by linarith [(abs_lt.mp hG_diff).2]
                dsimp [y]
                nlinarith only [hG_nn (pt r), hpr_le, hG_le_t, hG_nn_t, hδ_pos]
            have hint_G2 : MeasureTheory.IntegrableOn (fun t ↦ (G t) ^ 2) (gridCube (k + 1) L a)
                MeasureTheory.volume :=
              ((hG_cont.mono hsub_simplex).pow 2).integrableOn_compact
                (isCompact_univ_pi fun _ ↦ isCompact_Icc)
            have hconst : ∫ _t in gridCube (k + 1) L a, (y r) ^ 2 = (y r) ^ 2 * (1 / (L : ℝ)) ^ (k + 1) := by
              rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, volume_gridCube,
                ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
            have hconst2 : ∫ _t in gridCube (k + 1) L a, (2 * M * δ + δ ^ 2) =
                (2 * M * δ + δ ^ 2) * (1 / (L : ℝ)) ^ (k + 1) := by
              rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, volume_gridCube,
                ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
            rw [← hconst, ← hconst2,
              ← MeasureTheory.integral_add hint_G2 (MeasureTheory.integrableOn_const (hs := ((volume_gridCube (k + 1) L a).symm ▸ ENNReal.ofReal_lt_top).ne))]
            exact MeasureTheory.setIntegral_mono_on
              (MeasureTheory.integrableOn_const (hs := ((volume_gridCube (k + 1) L a).symm ▸ ENNReal.ofReal_lt_top).ne))
              (hint_G2.add (MeasureTheory.integrableOn_const (hs := ((volume_gridCube (k + 1) L a).symm ▸ ENNReal.ofReal_lt_top).ne)))
              ((isCompact_univ_pi fun _ ↦ isCompact_Icc).isClosed.measurableSet) hpt_in
        have hLpow_pos : (0 : ℝ) < (1 / (L : ℝ)) ^ (k + 1) := by positivity
        calc ∑ r ∈ S_ge2 ∩ box a, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ)
            ≤ ∑ r ∈ S_ge2 ∩ box a,
                ((∫ t in gridCube (k + 1) L a, (G t) ^ 2) + (2 * M * δ + δ ^ 2) * (1 / (L : ℝ)) ^ (k + 1)) /
                  (1 / (L : ℝ)) ^ (k + 1) * (∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ))⁻¹ :=
              Finset.sum_le_sum fun r hr ↦ by
                rw [div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hLpow_pos).mpr (hpt_sq_le r hr)) (by positivity)
          _ = (((∫ t in gridCube (k + 1) L a, (G t) ^ 2) + (2 * M * δ + δ ^ 2) * (1 / (L : ℝ)) ^ (k + 1)) /
                  (1 / (L : ℝ)) ^ (k + 1)) *
                ∑ r ∈ S_ge2 ∩ box a, (∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ))⁻¹ :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (((∫ t in gridCube (k + 1) L a, (G t) ^ 2) + (2 * M * δ + δ ^ 2) * (1 / (L : ℝ)) ^ (k + 1)) /
                  (1 / (L : ℝ)) ^ (k + 1)) * ((1 + η) * (γ / (L : ℝ))) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left
                ((Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)).trans
                  (hbox_wt a))
                (div_nonneg (add_nonneg
                  (MeasureTheory.setIntegral_nonneg
                    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).isClosed.measurableSet) fun _ _ ↦ sq_nonneg _)
                  (by positivity)) hLpow_pos.le)
          _ = ((1 + η) * γ) ^ (k + 1) *
                ((∫ t in gridCube (k + 1) L a, (G t) ^ 2) + (2 * M * δ + δ ^ 2) * (1 / (L : ℝ)) ^ (k + 1)) := by
              have heq : ((1 + η) * (γ / (L : ℝ))) ^ (k + 1) =
                  ((1 + η) * γ) ^ (k + 1) * (1 / (L : ℝ)) ^ (k + 1) := by
                rw [← mul_pow]; congr 1; ring
              rw [heq]; field_simp [hLpow_pos.ne']
    have hvol_int : ((intGrid (k + 1) L).card : ℝ) * (1 / (L : ℝ)) ^ (k + 1) ≤ 1 := by
      have h1 : ∑ a ∈ intGrid (k + 1) L, (1 / (L : ℝ)) ^ (k + 1) =
          ∫ _t in ⋃ a ∈ intGrid (k + 1) L, gridCube (k + 1) L a, (1 : ℝ) := by
        rw [setIntegral_biUnion_gridCube _ fun _ _ ↦ continuousOn_const]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, volume_gridCube,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
      have h2 : ∫ _t in ⋃ a ∈ intGrid (k + 1) L, gridCube (k + 1) L a, (1 : ℝ) ≤
          ∫ _t in Set.univ.pi (fun _ : Fin (k + 1) ↦ Set.Icc (0 : ℝ) 1), (1 : ℝ) :=
        MeasureTheory.setIntegral_mono_set
          (MeasureTheory.integrableOn_const (hs := by rw [MeasureTheory.volume_pi_pi]; simp))
          (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
          (Filter.Eventually.of_forall fun t ht ↦
            standardSimplex_subset_unitCube (k + 1)
              (by obtain ⟨a, ha, hta⟩ := Set.mem_iUnion₂.mp ht
                  exact gridCube_subset_standardSimplex hL1 ha hta))
      have h3 : ∫ _t in Set.univ.pi (fun _ : Fin (k + 1) ↦ Set.Icc (0 : ℝ) 1), (1 : ℝ) = 1 := by
        rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, MeasureTheory.volume_pi_pi]; simp
      simpa using h1.le.trans (h2.trans_eq h3)
    have hsum_int : ∑ a ∈ intGrid (k + 1) L,
        ∑ r ∈ S_ge2 ∩ box a, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ) ≤
        ((1 + η) * γ) ^ (k + 1) * (I + 2 * M * δ + δ ^ 2) := by
      calc _ ≤ ∑ a ∈ intGrid (k + 1) L, ((1 + η) * γ) ^ (k + 1) *
                ((∫ t in gridCube (k + 1) L a, (G t) ^ 2) + (2 * M * δ + δ ^ 2) * (1 / (L : ℝ)) ^ (k + 1)) :=
              Finset.sum_le_sum hcube_int
        _ = ((1 + η) * γ) ^ (k + 1) *
              ((∑ a ∈ intGrid (k + 1) L, ∫ t in gridCube (k + 1) L a, (G t) ^ 2) +
               (2 * M * δ + δ ^ 2) * (((intGrid (k + 1) L).card : ℝ) * (1 / (L : ℝ)) ^ (k + 1))) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((1 + η) * γ) ^ (k + 1) * (I + 2 * M * δ + δ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hbiU_le : ∑ a ∈ intGrid (k + 1) L, ∫ t in gridCube (k + 1) L a, (G t) ^ 2 ≤ I := by
                rw [← setIntegral_biUnion_gridCube (f := fun t ↦ (G t) ^ 2) _ fun a ha ↦
                  (hG_cont.mono (gridCube_subset_standardSimplex hL1 ha)).pow 2]
                exact MeasureTheory.setIntegral_mono_set
                  ((hG_cont.pow 2).integrableOn_compact (isCompact_standardSimplex (k + 1)))
                  (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
                  (Filter.Eventually.of_forall fun t ht ↦ by
                    obtain ⟨a, ha, hta⟩ := Set.mem_iUnion₂.mp ht
                    exact gridCube_subset_standardSimplex hL1 ha hta)
              nlinarith only [hbiU_le, hvol_int, show 0 ≤ 2 * M * δ + δ ^ 2 by positivity]
    have hsum_bdy : ∑ a ∈ outGrid (k + 1) L \ intGrid (k + 1) L,
        ∑ r ∈ S_ge2 ∩ box a, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ) ≤
        ((1 + η) * γ) ^ (k + 1) * (M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ)) := by
      calc _ ≤ ∑ a ∈ outGrid (k + 1) L \ intGrid (k + 1) L,
                M ^ 2 * ((1 + η) * (γ / (L : ℝ))) ^ (k + 1) :=
              Finset.sum_le_sum fun a _ ↦
                calc ∑ r ∈ S_ge2 ∩ box a, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ)
                    ≤ ∑ r ∈ S_ge2 ∩ box a, M ^ 2 * (∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ))⁻¹ :=
                      Finset.sum_le_sum fun r hr ↦ by
                        rw [div_eq_mul_inv]
                        exact mul_le_mul_of_nonneg_right
                          (pow_le_pow_left₀ (abs_nonneg _)
                            (hy_bound r (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).1) 2 |>
                            fun h ↦ by rwa [sq_abs] at h) (by positivity)
                  _ ≤ M ^ 2 * ∑ r ∈ box a, (∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ))⁻¹ := by
                      rw [← Finset.mul_sum]
                      exact mul_le_mul_of_nonneg_left
                        (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                          fun _ _ _ ↦ inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)) (sq_nonneg M)
                  _ ≤ M ^ 2 * ((1 + η) * (γ / (L : ℝ))) ^ (k + 1) :=
                      mul_le_mul_of_nonneg_left (hbox_wt a) (sq_nonneg M)
        _ = ((outGrid (k + 1) L \ intGrid (k + 1) L).card : ℝ) *
              (M ^ 2 * ((1 + η) * (γ / (L : ℝ))) ^ (k + 1)) := by simp
        _ ≤ (((k + 1 : ℕ) : ℝ) * (L : ℝ) ^ k) * (M ^ 2 * ((1 + η) * (γ / (L : ℝ))) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_right (card_outGrid_sdiff_intGrid_le (k + 1) L) (by positivity)
        _ = ((1 + η) * γ) ^ (k + 1) * (M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ)) := by
            rw [show (1 + η) * (γ / (L : ℝ)) = ((1 + η) * γ) / (L : ℝ) by ring, div_pow, pow_succ (L : ℝ) k]
            field_simp [hL_pos.ne']
    have hout_split : outGrid (k + 1) L = intGrid (k + 1) L ∪ (outGrid (k + 1) L \ intGrid (k + 1) L) := by
      refine (Finset.union_sdiff_of_subset fun a ha ↦ ?_).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.sum_le_sum fun i _ ↦ Nat.le_succ (a i : ℕ)).trans (Finset.mem_filter.mp ha).2⟩
    calc _ ≤ ∑ a ∈ outGrid (k + 1) L, _ := hpart
      _ = (∑ a ∈ intGrid (k + 1) L, _) + (∑ a ∈ outGrid (k + 1) L \ intGrid (k + 1) L, _) := by
          conv_lhs => rw [hout_split]
          exact Finset.sum_union Finset.disjoint_sdiff
      _ ≤ _ := by rw [mul_pow] at hsum_int hsum_bdy; linarith
  calc ∑ r ∈ S, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ)
      ≤ (γ ^ (k + 1) * ((1 + η) ^ (k + 1) * (I + 2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ)))) +
        (γ ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k / γ)) :=
        hsplit.trans (add_le_add hS_ge2_le hS_one_le)
    _ = _ := by ring


private lemma standardMarginalEnergy_riemann_upper {k L : ℕ} {M δ η_uc : ℝ}
    {G : (Fin (k + 1) → ℝ) → ℝ} (m : Fin (k + 1))
    (hL1 : 1 ≤ L) (hM_nn : 0 ≤ M) (hδ_pos : 0 < δ) (hη_uc_pos : 0 < η_uc)
    (hL_uc : 1 / (L : ℝ) < η_uc)
    (hG_cont : ContinuousOn G (standardSimplex (k + 1)))
    (hG_nn : ∀ t, 0 ≤ G t) (hG_le : ∀ t ∈ standardSimplex (k + 1), G t ≤ M)
    (hfib_le : ∀ t ∈ standardSimplex k, 0 ≤ marginalFiberIntegral 1 m G t ∧ marginalFiberIntegral 1 m G t ≤ M)
    (huc : ∀ x ∈ standardSimplex (k + 1), ∀ y ∈ standardSimplex (k + 1),
      dist x y < η_uc → dist (G x) (G y) < δ) :
    let bmax : (Fin k → Fin L) → ℕ := fun a ↦ L - ∑ j : Fin k, ((a j : ℕ) + 1)
    let α : (Fin k → Fin L) → ℝ := fun a ↦
      ∫ s in Set.Icc (0 : ℝ) ((bmax a : ℝ) / (L : ℝ)),
        G (m.insertNth s fun j ↦ ((a j : ℕ) : ℝ) / (L : ℝ))
    (∀ a ∈ intGrid k L, 0 ≤ α a ∧ α a ≤ M) →
    standardMarginalEnergy m G - (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ)) ≤
      ∑ a ∈ intGrid k L, (max 0 (α a - δ)) ^ 2 / (L : ℝ) ^ k := by
  intro bmax α hα_le_M
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hvol_int : ((intGrid k L).card : ℝ) * (1 / (L : ℝ)) ^ k ≤ 1 := by
    have h1 : ∑ a ∈ intGrid k L, (1 / (L : ℝ)) ^ k =
        ∫ _t in ⋃ a ∈ intGrid k L, gridCube k L a, (1 : ℝ) := by
      rw [setIntegral_biUnion_gridCube _ fun _ _ ↦ continuousOn_const]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, volume_gridCube,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_one]
    have h2 : ∫ _t in ⋃ a ∈ intGrid k L, gridCube k L a, (1 : ℝ) ≤
        ∫ _t in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1), (1 : ℝ) :=
      MeasureTheory.setIntegral_mono_set
        (MeasureTheory.integrableOn_const (hs := by rw [MeasureTheory.volume_pi_pi]; simp))
        (Filter.Eventually.of_forall fun _ ↦ zero_le_one)
        (Filter.Eventually.of_forall fun t ht ↦
          standardSimplex_subset_unitCube k
            (by obtain ⟨a, ha, hta⟩ := Set.mem_iUnion₂.mp ht
                exact gridCube_subset_standardSimplex hL1 ha hta))
    have h3 : ∫ _t in Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1), (1 : ℝ) = 1 := by
      rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, MeasureTheory.volume_pi_pi]; simp
    simpa using h1.le.trans (h2.trans_eq h3)
  have hcube_mf : ∀ a ∈ intGrid k L,
      ∫ t in gridCube k L a, (marginalFiberIntegral 1 m G t) ^ 2 ≤
      ((max 0 (α a - δ)) ^ 2 + 2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ))) / (L : ℝ) ^ k :=
    fun a ha ↦ by
      have hsub_s := gridCube_subset_standardSimplex hL1 ha
      let ta : Fin k → ℝ := fun j ↦ ((a j : ℕ) : ℝ) / (L : ℝ)
      have hta_mem : ta ∈ standardSimplex k :=
        ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) hL_pos.le, by
          calc ∑ j : Fin k, ta j ≤ ∑ j : Fin k, (((a j : ℕ) + 1 : ℝ) / (L : ℝ)) :=
                Finset.sum_le_sum fun _ _ ↦ div_le_div_of_nonneg_right (by linarith) hL_pos.le
            _ = ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
                rw [← Finset.sum_div]; push_cast; rfl
            _ ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast (Finset.mem_filter.mp ha).2)⟩
      have hα_bounds := hα_le_M a ha
      have hpt_mf : ∀ t ∈ gridCube k L a,
          (marginalFiberIntegral 1 m G t) ^ 2 ≤ (max 0 (α a - δ)) ^ 2 + 2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) :=
        fun t ht ↦ by
          have ht_s := hsub_s ht
          have hb_eq : (bmax a : ℝ) / (L : ℝ) + ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) = 1 := by
            rw [← add_div, div_eq_one_iff_eq hL_pos.ne']
            exact_mod_cast (by have := (Finset.mem_filter.mp ha).2; dsimp [bmax]; omega :
              bmax a + ∑ j : Fin k, ((a j : ℕ) + 1) = L)
          have hsum_lo : ∑ j : Fin k, ((a j : ℕ) : ℝ) / (L : ℝ) ≤ ∑ j : Fin k, t j :=
            Finset.sum_le_sum fun j _ ↦ (ht j (Set.mem_univ _)).1
          have hsum_hi : ∑ j : Fin k, t j ≤ ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
            push_cast; rw [Finset.sum_div]
            exact Finset.sum_le_sum fun j _ ↦ (ht j (Set.mem_univ _)).2
          have hb_le_len : (bmax a : ℝ) / (L : ℝ) ≤ 1 - ∑ j : Fin k, t j := by linarith
          have htail_len : (1 - ∑ j : Fin k, t j) - (bmax a : ℝ) / (L : ℝ) ≤ (k : ℝ) / (L : ℝ) := by
            have hdiff : ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) -
                ∑ j : Fin k, ((a j : ℕ) : ℝ) / (L : ℝ) = (k : ℝ) / (L : ℝ) := by
              rw [← Finset.sum_div, ← sub_div]; congr 1
              push_cast; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin]; ring
            linarith
          have hcu_t : ContinuousOn (fun s : ℝ ↦ G (m.insertNth s t))
              (Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, t j)) :=
            hG_cont.comp (continuous_insertNth_left m _).continuousOn
              fun s hs ↦ (insertNth_mem_standardSimplex_iff m s t).mpr ⟨ht_s, hs⟩
          have hsplit_mf : marginalFiberIntegral 1 m G t =
              (∫ s in Set.Icc (0 : ℝ) ((bmax a : ℝ) / (L : ℝ)), G (m.insertNth s t)) +
              (∫ s in Set.Icc ((bmax a : ℝ) / (L : ℝ)) (1 - ∑ j : Fin k, t j), G (m.insertNth s t)) := by
            rw [marginalFiberIntegral_one_eq_setIntegral_Icc m G ht_s]
            rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
              MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le (by linarith [ht_s.2]),
              ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (bmax a : ℝ) / (L : ℝ)),
              ← intervalIntegral.integral_of_le hb_le_len]
            exact (intervalIntegral.integral_add_adjacent_intervals
              ((hcu_t.mono (Set.Icc_subset_Icc_right hb_le_len)).intervalIntegrable_of_Icc (by positivity))
              ((hcu_t.mono (Set.Icc_subset_Icc_left (by positivity))).intervalIntegrable_of_Icc hb_le_len)).symm
          have hpart1 : ∫ s in Set.Icc (0 : ℝ) ((bmax a : ℝ) / (L : ℝ)), G (m.insertNth s t) ≤ α a + δ := by
            have hcu_ta : ContinuousOn (fun s : ℝ ↦ G (m.insertNth s ta))
                (Set.Icc (0 : ℝ) ((bmax a : ℝ) / (L : ℝ))) :=
              hG_cont.comp (continuous_insertNth_left m _).continuousOn
                fun s hs ↦ (insertNth_mem_standardSimplex_iff m s ta).mpr ⟨hta_mem, hs.1, by
                  have hsum_ta : ∑ j : Fin k, ta j ≤ ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
                    push_cast; rw [Finset.sum_div]
                    exact Finset.sum_le_sum fun _ _ ↦ div_le_div_of_nonneg_right (by linarith) hL_pos.le
                  linarith [hs.2]⟩
            have hle1 : ∫ s in Set.Icc (0 : ℝ) ((bmax a : ℝ) / (L : ℝ)), G (m.insertNth s t) ≤
                ∫ s in Set.Icc (0 : ℝ) ((bmax a : ℝ) / (L : ℝ)), (G (m.insertNth s ta) + δ) :=
              MeasureTheory.setIntegral_mono_on
                ((hcu_t.mono (Set.Icc_subset_Icc_right hb_le_len)).integrableOn_compact isCompact_Icc)
                ((hcu_ta.integrableOn_compact isCompact_Icc).add
                  (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)))
                measurableSet_Icc fun s hs ↦ by
                  have hdist : dist (m.insertNth (α := fun _ ↦ ℝ) s t) (m.insertNth (α := fun _ ↦ ℝ) s ta) < η_uc := by
                    refine (dist_pi_lt_iff hη_uc_pos).mpr fun i ↦ ?_
                    by_cases hi : i = m
                    · subst hi; simpa [Fin.insertNth_apply_same] using hη_uc_pos
                    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
                      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
                      have hj := ht j (Set.mem_univ j)
                      have hd : |t j - ta j| ≤ 1 / (L : ℝ) := by
                        dsimp [ta]; rw [abs_le]; constructor
                        · linarith [hj.1, div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hL_pos.le]
                        · have : (((a j : ℕ) : ℝ) + 1) / (L : ℝ) = ((a j : ℕ) : ℝ) / (L : ℝ) + 1 / (L : ℝ) := add_div _ _ _
                          linarith [hj.2, this]
                      rw [Real.dist_eq]; exact hd.trans_lt hL_uc
                  have h1 := (insertNth_mem_standardSimplex_iff m s t).mpr ⟨ht_s, hs.1, hs.2.trans hb_le_len⟩
                  have h2 := (insertNth_mem_standardSimplex_iff m s ta).mpr ⟨hta_mem, hs.1, by
                    have hsum_ta : ∑ j : Fin k, ta j ≤ ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
                      push_cast; rw [Finset.sum_div]
                      exact Finset.sum_le_sum fun _ _ ↦ div_le_div_of_nonneg_right (by linarith) hL_pos.le
                    linarith [hs.2]⟩
                  have hdiff : |G (m.insertNth s t) - G (m.insertNth s ta)| < δ := by
                    simpa [Real.dist_eq] using huc _ h1 _ h2 hdist
                  linarith [(abs_lt.mp hdiff).2]
            rw [MeasureTheory.integral_add (hcu_ta.integrableOn_compact isCompact_Icc)
              (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)),
              MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Icc, sub_zero,
              ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hle1
            have hbmax_le1 : (bmax a : ℝ) / (L : ℝ) ≤ 1 := by
              rw [div_le_one hL_pos]; exact_mod_cast (Nat.sub_le L _)
            dsimp [α]; nlinarith only [hle1, hbmax_le1, hδ_pos]
          have hpart2 : ∫ s in Set.Icc ((bmax a : ℝ) / (L : ℝ)) (1 - ∑ j : Fin k, t j),
              G (m.insertNth s t) ≤ M * (k : ℝ) / (L : ℝ) := by
            calc _ ≤ ∫ _s in Set.Icc ((bmax a : ℝ) / (L : ℝ)) (1 - ∑ j : Fin k, t j), M :=
                  MeasureTheory.setIntegral_mono_on
                    ((hcu_t.mono (Set.Icc_subset_Icc_left (by positivity))).integrableOn_compact isCompact_Icc)
                    (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
                    fun s hs ↦ hG_le _ ((insertNth_mem_standardSimplex_iff m s t).mpr
                      ⟨ht_s, (by positivity : (0 : ℝ) ≤ (bmax a : ℝ) / (L : ℝ)).trans hs.1, hs.2⟩)
              _ = M * ((1 - ∑ j : Fin k, t j) - (bmax a : ℝ) / (L : ℝ)) := by
                  rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Icc,
                    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]
              _ ≤ M * ((k : ℝ) / (L : ℝ)) := mul_le_mul_of_nonneg_left htail_len hM_nn
              _ = M * (k : ℝ) / (L : ℝ) := by ring
          have hmf_ub : marginalFiberIntegral 1 m G t ≤ max 0 (α a - δ) + (2 * δ + M * (k : ℝ) / (L : ℝ)) := by
            have := le_max_right 0 (α a - δ)
            linarith [hsplit_mf, hpart1, hpart2]
          have hmf_b := hfib_le t ht_s
          have hmax_b : 0 ≤ max 0 (α a - δ) ∧ max 0 (α a - δ) ≤ M :=
            ⟨le_max_left _ _, max_le hM_nn (by linarith [hα_bounds.2])⟩
          nlinarith only [hmf_ub, hmf_b.1, hmf_b.2, hmax_b.1, hmax_b.2, show 0 ≤ 2 * δ + M * (k : ℝ) / (L : ℝ) by positivity]
      calc ∫ t in gridCube k L a, (marginalFiberIntegral 1 m G t) ^ 2
          ≤ ∫ _t in gridCube k L a,
              ((max 0 (α a - δ)) ^ 2 + 2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ))) :=
            MeasureTheory.setIntegral_mono_on
              (((continuousOn_marginalFiberIntegral hG_cont m).mono hsub_s).pow 2 |>.integrableOn_compact
                (isCompact_univ_pi fun _ ↦ isCompact_Icc))
              (MeasureTheory.integrableOn_const (hs := ((volume_gridCube k L a).symm ▸ ENNReal.ofReal_lt_top).ne))
              ((isCompact_univ_pi fun _ ↦ isCompact_Icc).isClosed.measurableSet) hpt_mf
        _ = ((max 0 (α a - δ)) ^ 2 + 2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ))) / (L : ℝ) ^ k := by
            rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, volume_gridCube,
              ENNReal.toReal_ofReal (by positivity), smul_eq_mul, one_div, inv_pow, mul_comm, div_eq_inv_mul]; ring
  have hJ_split : standardMarginalEnergy m G ≤
      (∑ a ∈ intGrid k L, ∫ t in gridCube k L a, (marginalFiberIntegral 1 m G t) ^ 2) +
      M ^ 2 * (k : ℝ) / (L : ℝ) := by
    have hint_mf : MeasureTheory.IntegrableOn (fun t ↦ (marginalFiberIntegral 1 m G t) ^ 2)
        (standardSimplex k) MeasureTheory.volume :=
      ((continuousOn_marginalFiberIntegral hG_cont m).pow 2).integrableOn_compact (isCompact_standardSimplex k)
    have hsub_u : standardSimplex k ⊆
        (⋃ a ∈ intGrid k L, gridCube k L a) ∪
        (⋃ a ∈ outGrid k L \ intGrid k L, gridCube k L a ∩ standardSimplex k) := fun t ht ↦ by
      obtain ⟨a, ha, hta⟩ := Set.mem_iUnion₂.mp (standardSimplex_subset_biUnion_outGrid hL1 ht)
      by_cases hi : a ∈ intGrid k L
      · exact Or.inl (Set.mem_biUnion hi hta)
      · exact Or.inr (Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨ha, hi⟩) ⟨hta, ht⟩)
    have hint_int : MeasureTheory.IntegrableOn (fun t ↦ (marginalFiberIntegral 1 m G t) ^ 2)
        (⋃ a ∈ intGrid k L, gridCube k L a) MeasureTheory.volume :=
      hint_mf.mono_set fun t ht ↦ by
        obtain ⟨a, ha, hta⟩ := Set.mem_iUnion₂.mp ht
        exact gridCube_subset_standardSimplex hL1 ha hta
    have hint_bdy : MeasureTheory.IntegrableOn (fun t ↦ (marginalFiberIntegral 1 m G t) ^ 2)
        (⋃ a ∈ outGrid k L \ intGrid k L, gridCube k L a ∩ standardSimplex k) MeasureTheory.volume :=
      hint_mf.mono_set fun t ht ↦ by
        obtain ⟨_, _, _, ht'⟩ := Set.mem_iUnion₂.mp ht; exact ht'
    have hbdy_int : ∫ t in ⋃ a ∈ outGrid k L \ intGrid k L, gridCube k L a ∩ standardSimplex k,
        (marginalFiberIntegral 1 m G t) ^ 2 ≤ M ^ 2 * (k : ℝ) / (L : ℝ) := by
      have hvol_bdy : MeasureTheory.volume
          (⋃ a ∈ outGrid k L \ intGrid k L, gridCube k L a ∩ standardSimplex k) ≤
          ENNReal.ofReal ((k : ℝ) / (L : ℝ)) := by
        calc _ ≤ ∑ a ∈ outGrid k L \ intGrid k L, MeasureTheory.volume (gridCube k L a ∩ standardSimplex k) :=
              MeasureTheory.measure_biUnion_finset_le _ _
          _ ≤ ∑ a ∈ outGrid k L \ intGrid k L, MeasureTheory.volume (gridCube k L a) :=
              Finset.sum_le_sum fun _ _ ↦ MeasureTheory.measure_mono Set.inter_subset_left
          _ = ∑ _a ∈ outGrid k L \ intGrid k L, ENNReal.ofReal ((1 / (L : ℝ)) ^ k) :=
              Finset.sum_congr rfl fun a _ ↦ volume_gridCube k L a
          _ = ENNReal.ofReal (((outGrid k L \ intGrid k L).card : ℝ) * (1 / (L : ℝ)) ^ k) := by
              rw [Finset.sum_const, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          _ ≤ ENNReal.ofReal ((k : ℝ) / (L : ℝ)) := ENNReal.ofReal_le_ofReal <| by
              by_cases hk0 : k = 0
              · subst hk0
                have : outGrid 0 L \ intGrid 0 L = ∅ := by ext a; simp [outGrid, intGrid]
                rw [this]; simp
              · calc ((outGrid k L \ intGrid k L).card : ℝ) * (1 / (L : ℝ)) ^ k
                    ≤ ((k : ℝ) * (L : ℝ) ^ (k - 1)) * (1 / (L : ℝ)) ^ k :=
                      mul_le_mul_of_nonneg_right (card_outGrid_sdiff_intGrid_le k L) (by positivity)
                  _ = (k : ℝ) / (L : ℝ) := by
                      have hk1 : (L : ℝ) ^ k = (L : ℝ) ^ (k - 1) * (L : ℝ) := by
                        rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
                      rw [one_div, inv_pow, hk1]; field_simp [hL_pos.ne']
      calc _ ≤ ∫ _t in ⋃ a ∈ outGrid k L \ intGrid k L, gridCube k L a ∩ standardSimplex k, M ^ 2 :=
            MeasureTheory.setIntegral_mono_on hint_bdy
              (MeasureTheory.integrableOn_const (hs := (hvol_bdy.trans_lt ENNReal.ofReal_lt_top).ne))
              (MeasurableSet.biUnion (outGrid k L \ intGrid k L).countable_toSet fun _ _ ↦
                ((isCompact_univ_pi fun _ ↦ isCompact_Icc).isClosed.measurableSet).inter
                  (measurableSet_standardSimplex k))
              fun t ht ↦ by
                obtain ⟨_, _, _, hts⟩ := Set.mem_iUnion₂.mp ht
                have hb := hfib_le t hts; nlinarith only [hb.1, hb.2]
        _ = M ^ 2 * (MeasureTheory.volume
              (⋃ a ∈ outGrid k L \ intGrid k L, gridCube k L a ∩ standardSimplex k)).toReal := by
            rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, smul_eq_mul, mul_comm]
        _ ≤ M ^ 2 * (k : ℝ) / (L : ℝ) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (ENNReal.toReal_le_of_le_ofReal (by positivity) hvol_bdy) (sq_nonneg M)
    calc standardMarginalEnergy m G
        = ∫ t in standardSimplex k, (marginalFiberIntegral 1 m G t) ^ 2 := standardMarginalEnergy_eq m G
      _ ≤ ∫ t in (⋃ a ∈ intGrid k L, gridCube k L a) ∪
            (⋃ a ∈ outGrid k L \ intGrid k L, gridCube k L a ∩ standardSimplex k),
            (marginalFiberIntegral 1 m G t) ^ 2 :=
          MeasureTheory.setIntegral_mono_set (hint_int.union hint_bdy)
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall hsub_u)
      _ ≤ (∫ t in ⋃ a ∈ intGrid k L, gridCube k L a, (marginalFiberIntegral 1 m G t) ^ 2) +
          (∫ t in ⋃ a ∈ outGrid k L \ intGrid k L, gridCube k L a ∩ standardSimplex k,
            (marginalFiberIntegral 1 m G t) ^ 2) :=
          setIntegral_union_le_of_nonneg hint_int hint_bdy
            (MeasurableSet.biUnion (intGrid k L).countable_toSet fun _ _ ↦
              (isCompact_univ_pi fun _ ↦ isCompact_Icc).isClosed.measurableSet)
            (MeasurableSet.biUnion (outGrid k L \ intGrid k L).countable_toSet fun _ _ ↦
              ((isCompact_univ_pi fun _ ↦ isCompact_Icc).isClosed.measurableSet).inter
                (measurableSet_standardSimplex k))
            fun _ ↦ sq_nonneg _
      _ ≤ (∑ a ∈ intGrid k L, ∫ t in gridCube k L a, (marginalFiberIntegral 1 m G t) ^ 2) +
          M ^ 2 * (k : ℝ) / (L : ℝ) := by
          rw [setIntegral_biUnion_gridCube (f := fun t ↦ (marginalFiberIntegral 1 m G t) ^ 2) _ fun a ha ↦
            ((continuousOn_marginalFiberIntegral hG_cont m).mono (gridCube_subset_standardSimplex hL1 ha)).pow 2]
          linarith
  have hsum_mf := Finset.sum_le_sum hcube_mf
  simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_mf
  have hvol_eq : ((intGrid k L).card : ℝ) *
      (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) / (L : ℝ) ^ k) ≤
      2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) := by
    have hv : ((intGrid k L).card : ℝ) * (1 / (L : ℝ)) ^ k ≤ 1 := hvol_int
    rw [one_div, inv_pow] at hv
    calc ((intGrid k L).card : ℝ) * (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) / (L : ℝ) ^ k)
        = (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ))) * (((intGrid k L).card : ℝ) * ((L : ℝ) ^ k)⁻¹) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := mul_one _
  linarith

private lemma maynardS2mDiag_riemann_lower {k L D₀ : ℕ} {R γ η M δ η_uc : ℝ}
    {G : (Fin (k + 1) → ℝ) → ℝ} (m : Fin (k + 1))
    (hL1 : 1 ≤ L) (hD6 : 6 ≤ D₀) (hR1 : 1 < R) (hγ_pos : 0 < γ) (hη_pos : 0 < η)
    (hη_le_half : η ≤ 1 / 2) (hM_nn : 0 ≤ M) (hδ_pos : 0 < δ) (hη_uc_pos : 0 < η_uc)
    (hL_uc : 1 / (L : ℝ) < η_uc)
    (hG_cont : ContinuousOn G (standardSimplex (k + 1)))
    (hG_nn : ∀ t, 0 ≤ G t) (hG_le : ∀ t ∈ standardSimplex (k + 1), G t ≤ M)
    (hfib_le : ∀ t ∈ standardSimplex k, 0 ≤ marginalFiberIntegral 1 m G t ∧ marginalFiberIntegral 1 m G t ≤ M)
    (huc : ∀ x ∈ standardSimplex (k + 1), ∀ y ∈ standardSimplex (k + 1),
      dist x y < η_uc → dist (G x) (G y) < δ)
    (hSφ_le_2γ : ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r ↦ Squarefree r ∧ r.Coprime (primorial D₀)),
      (Nat.totient r : ℝ)⁻¹ ≤ 2 * γ)
    (hslice_lo : ∀ j : Fin L, (1 - η) * (γ / (L : ℝ)) ≤
      ∑ r ∈ sliceSet (primorial D₀) R L j, (Nat.totient r : ℝ)⁻¹) :
    let W := primorial D₀
    let S := maynardSupportFinset (k + 1) R W
    let Em : Finset (Fin (k + 1)) := Finset.univ.erase m
    let pt : (Fin (k + 1) → ℕ) → (Fin (k + 1) → ℝ) := fun r i ↦ Real.log (r i : ℝ) / Real.log R
    let y : (Fin (k + 1) → ℕ) → ℝ := fun r ↦ G (pt r)
    γ ^ (k + 2) * ((1 - η) ^ (k + 2) *
      (standardMarginalEnergy m G - (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ))) -
      M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ))) -
      2 * M ^ 2 * (k : ℝ) * (2 : ℝ) ^ (k + 2) * (2 / (D₀ : ℝ))) ≤
    ∑ r ∈ S.filter (fun r ↦ r m = 1),
      (∑ t ∈ S, if (∀ i ∈ Em, t i = r i) then y t / (Nat.totient (t m) : ℝ) else 0) ^ 2 /
      ∏ i ∈ Em, (Nat.totient (r i) : ℝ) := by
  intro W S Em pt y
  let T := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W
  let Sφ : ℝ := ∑ r ∈ T, (Nat.totient r : ℝ)⁻¹
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR1
  have hSφ_nn : 0 ≤ Sφ := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  let bmax : (Fin k → Fin L) → ℕ := fun a ↦ L - ∑ j : Fin k, ((a j : ℕ) + 1)
  let boxk : (Fin k → Fin L) → Finset (Fin k → ℕ) :=
    fun a ↦ Fintype.piFinset fun j ↦ sliceSet W R L (a j)
  let goodBox : (Fin k → Fin L) → Finset (Fin k → ℕ) :=
    fun a ↦ (boxk a).filter fun r0 ↦ Squarefree (∏ j : Fin k, r0 j)
  let innerSlice : (Fin k → Fin L) → Finset ℕ :=
    fun a ↦ (Finset.univ.filter fun b : Fin L ↦ b.1 < bmax a).biUnion (sliceSet W R L)
  let α : (Fin k → Fin L) → ℝ := fun a ↦
    ∫ s in Set.Icc (0 : ℝ) ((bmax a : ℝ) / (L : ℝ)),
      G (m.insertNth s fun j ↦ ((a j : ℕ) : ℝ) / (L : ℝ))
  let f_term : (Fin k → ℕ) → ℝ := fun r0 ↦
    (∑ t ∈ S, if (∀ i ∈ Em, t i = m.insertNth (α := fun _ ↦ ℕ) 1 r0 i) then
      y t / (Nat.totient (t m) : ℝ) else 0) ^ 2 /
    ∏ j : Fin k, (Nat.totient (r0 j) : ℝ)
  have hgood_mem : ∀ a ∈ intGrid k L, ∀ r0 ∈ goodBox a, m.insertNth 1 r0 ∈ S.filter (fun r ↦ r m = 1) :=
    fun a ha r0 hr0 ↦ by
      rcases Finset.mem_filter.mp hr0 with ⟨hr0_box, hsq⟩
      have hr0_sl := Fintype.mem_piFinset.mp hr0_box
      refine Finset.mem_filter.mpr ⟨mem_maynardSupportFinset_iff.mpr ⟨?_, ?_, ?_, ?_⟩,
        Fin.insertNth_apply_same (α := fun _ ↦ ℕ) m 1 r0⟩
      · intro i
        by_cases hi : i = m
        · subst hi; simp [Fin.insertNth_apply_same]
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          rw [Fin.insertNth_apply_succAbove]
          have := ((mem_sliceSet_iff hR1 hL1 (a j)).mp (hr0_sl j)).2.2.1; omega
      · rw [Fin.prod_univ_succAbove _ m]; simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, one_mul]
        refine Nat.le_floor ?_
        have hpos : (0 : ℝ) < ∏ j : Fin k, (r0 j : ℝ) := Finset.prod_pos fun j _ ↦ by
          have := ((mem_sliceSet_iff hR1 hL1 (a j)).mp (hr0_sl j)).2.2.1; positivity
        have hlog_le : Real.log (∏ j : Fin k, (r0 j : ℝ)) ≤ Real.log R := by
          rw [Real.log_prod fun j _ ↦ by
            have := ((mem_sliceSet_iff hR1 hL1 (a j)).mp (hr0_sl j)).2.2.1; positivity]
          have hsum_le : ∑ j : Fin k, Real.log (r0 j : ℝ) / Real.log R ≤ 1 := by
            calc ∑ j : Fin k, Real.log (r0 j : ℝ) / Real.log R
                ≤ ∑ j : Fin k, ((a j : ℕ) + 1 : ℝ) / (L : ℝ) :=
                  Finset.sum_le_sum fun j _ ↦ ((mem_sliceSet_iff hR1 hL1 (a j)).mp (hr0_sl j)).2.2.2.2
              _ = ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
                  rw [← Finset.sum_div]; push_cast; rfl
              _ ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast (Finset.mem_filter.mp ha).2)
          rw [← Finset.sum_div] at hsum_le
          exact ((div_le_iff₀ hlogR_pos).mp hsum_le).trans_eq (one_mul _)
        rw [Nat.cast_prod]
        exact (Real.log_le_log_iff hpos (by linarith)).mp hlog_le
      · rw [Fin.prod_univ_succAbove _ m]; simpa using hsq
      · rw [Fin.prod_univ_succAbove _ m]; simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, one_mul]
        exact Nat.coprime_prod_left_iff.mpr fun j _ ↦
          ((mem_sliceSet_iff hR1 hL1 (a j)).mp (hr0_sl j)).2.1
  have hdisj_box : Set.Pairwise ((intGrid k L) : Set (Fin k → Fin L))
      fun a₁ a₂ ↦ Disjoint (goodBox a₁) (goodBox a₂) := fun a₁ _ a₂ _ hne ↦ by
    refine Finset.disjoint_left.mpr fun r0 h1 h2 ↦ ?_
    have hex : ∃ j : Fin k, a₁ j ≠ a₂ j := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.disjoint_left.mp
      (pairwise_disjoint_sliceSet hR1 hL1 (Finset.mem_univ _) (Finset.mem_univ _) hj)
      (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h1).1 j)
      (Fintype.mem_piFinset.mp (Finset.mem_filter.mp h2).1 j)
  have hstep1 : ∑ a ∈ intGrid k L, ∑ r0 ∈ goodBox a, f_term r0 ≤
      ∑ r ∈ S.filter (fun r ↦ r m = 1),
        (∑ t ∈ S, if (∀ i ∈ Em, t i = r i) then y t / (Nat.totient (t m) : ℝ) else 0) ^ 2 /
        ∏ i ∈ Em, (Nat.totient (r i) : ℝ) := by
    have hprod_eq : ∀ r0 : Fin k → ℕ,
        ∏ i ∈ Em, (Nat.totient (m.insertNth (α := fun _ ↦ ℕ) 1 r0 i) : ℝ) = ∏ j : Fin k, (Nat.totient (r0 j) : ℝ) :=
      fun r0 ↦ (Finset.prod_bij (fun j _ ↦ m.succAbove j)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne m j, Finset.mem_univ _⟩)
        (fun _ _ _ _ heq ↦ Fin.succAbove_right_injective heq)
        (fun i hi ↦ by
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1
          exact ⟨j, Finset.mem_univ j, rfl⟩)
        (fun j _ ↦ by rw [Fin.insertNth_apply_succAbove])).symm
    have hinj_emb : Set.InjOn (fun r0 : Fin k → ℕ ↦ m.insertNth (α := fun _ ↦ ℕ) 1 r0)
        ((intGrid k L).biUnion goodBox) := fun r₁ _ r₂ _ heq ↦ by
      funext j; have := congrFun heq (m.succAbove j)
      simpa [Fin.insertNth_apply_succAbove] using this
    rw [← Finset.sum_biUnion hdisj_box]
    calc ∑ r0 ∈ (intGrid k L).biUnion goodBox, f_term r0
        = ∑ r ∈ ((intGrid k L).biUnion goodBox).image (fun r0 ↦ m.insertNth (α := fun _ ↦ ℕ) 1 r0),
            (∑ t ∈ S, if (∀ i ∈ Em, t i = r i) then y t / (Nat.totient (t m) : ℝ) else 0) ^ 2 /
            ∏ i ∈ Em, (Nat.totient (r i) : ℝ) := by
          rw [Finset.sum_image fun _ h1 _ h2 heq ↦ hinj_emb h1 h2 heq]
          exact Finset.sum_congr rfl fun r0 _ ↦ by dsimp [f_term]; rw [hprod_eq r0]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.image_subset_iff.mpr fun r0 hr0 ↦ by
            obtain ⟨a, ha, hr0a⟩ := Finset.mem_biUnion.mp hr0
            exact hgood_mem a ha r0 hr0a)
          fun _ _ _ ↦ div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  let E : (Fin k → ℕ) → ℝ := fun r0 ↦
    ∑ j : Fin k, ∑ p ∈ (r0 j).primeFactors, Sφ / ((p - 1 : ℕ) : ℝ)
  have hinner_lb : ∀ a ∈ intGrid k L, ∀ r0 ∈ goodBox a,
      ((1 - η) * γ * max 0 (α a - δ)) ^ 2 - 2 * M ^ 2 * Sφ * E r0 ≤
      (∑ t ∈ S, if (∀ i ∈ Em, t i = m.insertNth (α := fun _ ↦ ℕ) 1 r0 i) then
        y t / (Nat.totient (t m) : ℝ) else 0) ^ 2 := fun a ha r0 hr0 ↦ by
    rcases Finset.mem_filter.mp hr0 with ⟨hr0_box, hsq_r0⟩
    have hr0_sl := Fintype.mem_piFinset.mp hr0_box
    let I_all : ℝ := ∑ tm ∈ innerSlice a, y (m.insertNth tm r0) / (Nat.totient tm : ℝ)
    let I_cop : ℝ := ∑ tm ∈ (innerSlice a).filter (fun tm ↦ tm.Coprime (∏ j : Fin k, r0 j)),
      y (m.insertNth tm r0) / (Nat.totient tm : ℝ)
    have hpt_in_simplex : ∀ tm ∈ innerSlice a, pt (m.insertNth tm r0) ∈ standardSimplex (k + 1) :=
      fun tm htm ↦ by
        obtain ⟨b, hb_lt, hb⟩ := Finset.mem_biUnion.mp htm
        have hti := (mem_sliceSet_iff hR1 hL1 b).mp hb
        have hb_val : b.1 < bmax a := (Finset.mem_filter.mp hb_lt).2
        refine ⟨fun i ↦ ?_, ?_⟩
        · dsimp only [pt]
          by_cases hi : i = m
          · subst hi; rw [Fin.insertNth_apply_same]
            have h1 : (1 : ℝ) ≤ (tm : ℝ) := by exact_mod_cast (show 1 ≤ tm by have := hti.2.2.1; omega)
            exact div_nonneg (Real.log_nonneg h1) hlogR_pos.le
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            rw [Fin.insertNth_apply_succAbove]
            have hj := ((mem_sliceSet_iff hR1 hL1 (a j)).mp (hr0_sl j)).2.2.1
            have h1 : (1 : ℝ) ≤ (r0 j : ℝ) := by exact_mod_cast (show 1 ≤ r0 j by omega)
            exact div_nonneg (Real.log_nonneg h1) hlogR_pos.le
        rw [Fin.sum_univ_succAbove _ m]; dsimp [pt]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        have h1 := hti.2.2.2.2
        have h2 : ∑ j : Fin k, Real.log (r0 j : ℝ) / Real.log R ≤
            ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
          push_cast; rw [Finset.sum_div]
          exact Finset.sum_le_sum fun j _ ↦ ((mem_sliceSet_iff hR1 hL1 (a j)).mp (hr0_sl j)).2.2.2.2
        have h3 : (b : ℕ) + 1 + ∑ j : Fin k, ((a j : ℕ) + 1) ≤ L := by
          have := (Finset.mem_filter.mp ha).2; dsimp [bmax] at hb_val; omega
        calc _ ≤ (((b : ℕ) + 1 : ℕ) : ℝ) / (L : ℝ) + ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
              exact add_le_add (by simpa only [Nat.cast_add, Nat.cast_one] using h1) h2
          _ = (((b : ℕ) + 1 + ∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
              rw [← add_div]; push_cast; rfl
          _ ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast h3)
    have hI_cop_le_S : I_cop ≤ ∑ t ∈ S, if (∀ i ∈ Em, t i = m.insertNth (α := fun _ ↦ ℕ) 1 r0 i) then
        y t / (Nat.totient (t m) : ℝ) else 0 := by
      have hinj_tm : Set.InjOn (fun tm : ℕ ↦ m.insertNth (α := fun _ ↦ ℕ) tm r0)
          ((innerSlice a).filter fun tm ↦ tm.Coprime (∏ j : Fin k, r0 j)) :=
        fun _ _ _ _ heq ↦ by simpa [Fin.insertNth_apply_same] using congrFun heq m
      have hmaps_tm : ∀ tm ∈ (innerSlice a).filter (fun tm ↦ tm.Coprime (∏ j : Fin k, r0 j)),
          m.insertNth (α := fun _ ↦ ℕ) tm r0 ∈ S.filter (fun t ↦ ∀ i ∈ Em, t i = m.insertNth (α := fun _ ↦ ℕ) 1 r0 i) := fun tm htm ↦ by
        rcases Finset.mem_filter.mp htm with ⟨htm_in, htm_cop⟩
        obtain ⟨b, _, htm_b⟩ := Finset.mem_biUnion.mp htm_in
        have htm_info := (mem_sliceSet_iff hR1 hL1 b).mp htm_b
        refine Finset.mem_filter.mpr ⟨mem_maynardSupportFinset_iff.mpr ⟨?_, ?_, ?_, ?_⟩, fun i hi ↦ ?_⟩
        · intro i
          by_cases hi : i = m
          · subst hi; rw [Fin.insertNth_apply_same]; have := htm_info.2.2.1; omega
          · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
            rw [Fin.insertNth_apply_succAbove]
            have := ((mem_sliceSet_iff hR1 hL1 (a j)).mp (hr0_sl j)).2.2.1; omega
        · have hpm := hpt_in_simplex tm htm_in
          refine Nat.le_floor ?_
          have hsum_le : ∑ i : Fin (k + 1), Real.log ((m.insertNth (α := fun _ ↦ ℕ) tm r0 i : ℕ) : ℝ) ≤ Real.log R := by
            have := hpm.2; dsimp [pt] at this; rw [← Finset.sum_div, div_le_one hlogR_pos] at this; exact this
          have hpos : ∀ i : Fin (k + 1), ((m.insertNth (α := fun _ ↦ ℕ) tm r0 i : ℕ) : ℝ) ≠ 0 := fun i ↦ by
            by_cases hi : i = m
            · subst hi; rw [Fin.insertNth_apply_same]; have := htm_info.2.2.1; positivity
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
              rw [Fin.insertNth_apply_succAbove]
              have := ((mem_sliceSet_iff hR1 hL1 (a j)).mp (hr0_sl j)).2.2.1; positivity
          rw [← Real.log_prod fun i _ ↦ hpos i, ← Nat.cast_prod] at hsum_le
          have hprod_pos : (0 : ℝ) < ((∏ i : Fin (k + 1), m.insertNth (α := fun _ ↦ ℕ) tm r0 i : ℕ) : ℝ) := by
            rw [Nat.cast_prod]
            exact Finset.prod_pos fun i _ ↦ lt_of_le_of_ne (Nat.cast_nonneg _) (hpos i).symm
          exact (Real.log_le_log_iff hprod_pos (by linarith)).mp hsum_le
        · rw [Fin.prod_univ_succAbove _ m]; simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          exact (Nat.squarefree_mul htm_cop).mpr ⟨htm_info.1, hsq_r0⟩
        · rw [Fin.prod_univ_succAbove _ m]; simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          exact htm_info.2.1.mul_left (Nat.coprime_prod_left_iff.mpr fun j _ ↦
            ((mem_sliceSet_iff hR1 hL1 (a j)).mp (hr0_sl j)).2.1)
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      rw [← Finset.sum_filter]
      calc I_cop = ∑ t ∈ ((innerSlice a).filter fun tm ↦ tm.Coprime (∏ j : Fin k, r0 j)).image
              (fun tm ↦ m.insertNth (α := fun _ ↦ ℕ) tm r0), y t / (Nat.totient (t m) : ℝ) := by
            rw [Finset.sum_image fun _ h1 _ h2 heq ↦ hinj_tm h1 h2 heq]
            exact Finset.sum_congr rfl fun _ _ ↦ by simp [Fin.insertNth_apply_same]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmaps_tm) fun _ _ _ ↦ by
              dsimp [y]; exact div_nonneg (hG_nn _) (Nat.cast_nonneg _)
    have hI_all_le : I_all ≤ M * Sφ := by
      have hsub_in : innerSlice a ⊆ T := fun tm htm ↦ by
        obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp htm; exact sliceSet_subset_T hR1 hL1 b hb
      calc I_all ≤ ∑ tm ∈ innerSlice a, M * (Nat.totient tm : ℝ)⁻¹ :=
            Finset.sum_le_sum fun tm htm ↦ by
              rw [div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right (hG_le _ (hpt_in_simplex tm htm)) (by positivity)
        _ ≤ M * Sφ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)) hM_nn
    have hI_diff_le : I_all - I_cop ≤ M * E r0 := by
      have hsdiff : I_all - I_cop =
          ∑ tm ∈ (innerSlice a).filter (fun tm ↦ ¬ tm.Coprime (∏ j : Fin k, r0 j)),
            y (m.insertNth tm r0) / (Nat.totient tm : ℝ) := by
        have h := Finset.sum_filter_add_sum_filter_not (innerSlice a)
          (fun tm ↦ tm.Coprime (∏ j : Fin k, r0 j))
          (fun tm ↦ y (m.insertNth tm r0) / (Nat.totient tm : ℝ))
        dsimp [I_all, I_cop]; linarith
      rw [hsdiff]
      have hsub_bad : (innerSlice a).filter (fun tm ↦ ¬ tm.Coprime (∏ j : Fin k, r0 j)) ⊆
          Finset.univ.biUnion fun j : Fin k ↦
            (r0 j).primeFactors.biUnion fun p ↦ T.filter fun tm ↦ p ∣ tm := fun tm htm ↦ by
        rcases Finset.mem_filter.mp htm with ⟨htm_in, hnc⟩
        obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp htm_in
        have htm_T := sliceSet_subset_T hR1 hL1 b hb
        rw [Nat.coprime_iff_gcd_eq_one] at hnc
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
        have hptm : p ∣ tm := hpg.trans (Nat.gcd_dvd_left _ _)
        have hpprod : p ∣ ∏ j : Fin k, r0 j := hpg.trans (Nat.gcd_dvd_right _ _)
        obtain ⟨j, _, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime r0).mp hpprod
        have hr0j_ne : r0 j ≠ 0 := by
          have := ((mem_sliceSet_iff hR1 hL1 (a j)).mp (hr0_sl j)).2.2.1; omega
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_biUnion.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpj, hr0j_ne⟩,
            Finset.mem_filter.mpr ⟨htm_T, hptm⟩⟩⟩
      calc _ ≤ ∑ tm ∈ (innerSlice a).filter (fun tm ↦ ¬ tm.Coprime (∏ j : Fin k, r0 j)),
                M * (Nat.totient tm : ℝ)⁻¹ :=
              Finset.sum_le_sum fun tm htm ↦ by
                rw [div_eq_mul_inv]
                exact mul_le_mul_of_nonneg_right
                  (hG_le _ (hpt_in_simplex tm (Finset.mem_filter.mp htm).1)) (by positivity)
        _ ≤ M * ∑ j : Fin k, ∑ p ∈ (r0 j).primeFactors, ∑ tm ∈ T.filter (fun tm ↦ p ∣ tm),
              (Nat.totient tm : ℝ)⁻¹ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg hsub_bad fun _ _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)).trans
                ((sum_biUnion_le_of_nonneg fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)).trans (Finset.sum_le_sum fun _ _ ↦ sum_biUnion_le_of_nonneg fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)))) hM_nn
        _ ≤ M * ∑ j : Fin k, ∑ p ∈ (r0 j).primeFactors, Sφ / ((p - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun p hp ↦ by
              have h := sum_sqfree_dvd_prime_inv_totient_le (R := R) (W := W)
                (Nat.prime_of_mem_primeFactors hp)
              simpa [div_eq_inv_mul, T, Sφ] using h) hM_nn
    have hI_all_lb : (1 - η) * γ * max 0 (α a - δ) ≤ I_all := by
      have hI_all_nn : 0 ≤ I_all := Finset.sum_nonneg fun _ _ ↦ div_nonneg (hG_nn _) (Nat.cast_nonneg _)
      by_cases hαd : α a ≤ δ
      · rw [max_eq_left (by linarith), mul_zero]; exact hI_all_nn
      · rw [max_eq_right (by linarith)]
        let ta : Fin k → ℝ := fun j ↦ ((a j : ℕ) : ℝ) / (L : ℝ)
        have hta_mem : ta ∈ standardSimplex k :=
          ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) hL_pos.le, by
            calc ∑ j : Fin k, ((a j : ℕ) : ℝ) / (L : ℝ)
                ≤ ∑ j : Fin k, (((a j : ℕ) + 1 : ℝ) / (L : ℝ)) :=
                  Finset.sum_le_sum fun _ _ ↦ div_le_div_of_nonneg_right (by linarith) hL_pos.le
              _ = ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
                  rw [← Finset.sum_div]; push_cast; rfl
              _ ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast (Finset.mem_filter.mp ha).2)⟩
        have hslice_lb : ∀ b ∈ Finset.univ.filter (fun b : Fin L ↦ b.1 < bmax a),
            (1 - η) * γ * ((∫ s in Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ)),
                G (m.insertNth s ta)) - δ / (L : ℝ)) ≤
            ∑ tm ∈ sliceSet W R L b, y (m.insertNth tm r0) / (Nat.totient tm : ℝ) := fun b hb ↦ by
          have hb_val : b.1 < bmax a := (Finset.mem_filter.mp hb).2
          have hpt_b : ∀ tm ∈ sliceSet W R L b,
              (L : ℝ) * ((∫ s in Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ)),
                G (m.insertNth s ta)) - δ / (L : ℝ)) ≤ y (m.insertNth tm r0) := fun tm htm ↦ by
            have htm_i := (mem_sliceSet_iff hR1 hL1 b).mp htm
            have hmem_s : ∀ s ∈ Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ)),
                m.insertNth s ta ∈ standardSimplex (k + 1) := fun s hs ↦
              (insertNth_mem_standardSimplex_iff m s ta).mpr ⟨hta_mem,
                (div_nonneg (Nat.cast_nonneg _) hL_pos.le).trans hs.1, by
                  have h3 : (b : ℕ) + 1 + ∑ j : Fin k, ((a j : ℕ) + 1) ≤ L := by
                    have := (Finset.mem_filter.mp ha).2; dsimp [bmax] at hb_val; omega
                  have hsum_ta : ∑ j : Fin k, ta j ≤ ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
                    push_cast; rw [Finset.sum_div]
                    exact Finset.sum_le_sum fun _ _ ↦ div_le_div_of_nonneg_right (by linarith) hL_pos.le
                  have hb_le : ((b : ℕ) + 1 : ℝ) / (L : ℝ) + ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) ≤ 1 := by
                    rw [← add_div, div_le_one hL_pos]; exact_mod_cast h3
                  linarith [hs.2]⟩
            have hmem_pt : pt (m.insertNth tm r0) ∈ standardSimplex (k + 1) :=
              hpt_in_simplex tm (Finset.mem_biUnion.mpr ⟨b, hb, htm⟩)
            have hpoint : ∀ s ∈ Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ)),
                G (m.insertNth s ta) ≤ y (m.insertNth tm r0) + δ := fun s hs ↦ by
              have hdist : dist (m.insertNth s ta) (pt (m.insertNth tm r0)) < η_uc := by
                refine (dist_pi_lt_iff hη_uc_pos).mpr fun i ↦ ?_
                by_cases hi : i = m
                · subst hi; dsimp only [pt]; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
                  have hd : |s - Real.log (tm : ℝ) / Real.log R| ≤ 1 / (L : ℝ) := by
                    have hadd : (((b : ℕ) : ℝ) + 1) / (L : ℝ) = ((b : ℕ) : ℝ) / (L : ℝ) + 1 / (L : ℝ) := add_div _ _ _
                    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, htm_i.2.2.2.1, htm_i.2.2.2.2, hadd]
                  rw [Real.dist_eq]; exact hd.trans_lt hL_uc
                · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
                  dsimp only [pt]; rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
                  have hj := (mem_sliceSet_iff hR1 hL1 (a j)).mp (hr0_sl j)
                  have hd : |ta j - Real.log (r0 j : ℝ) / Real.log R| ≤ 1 / (L : ℝ) := by
                    dsimp [ta]
                    have hadd : (((a j : ℕ) : ℝ) + 1) / (L : ℝ) = ((a j : ℕ) : ℝ) / (L : ℝ) + 1 / (L : ℝ) := add_div _ _ _
                    rw [abs_le]; constructor <;> linarith [hj.2.2.2.1, hj.2.2.2.2, hadd]
                  rw [Real.dist_eq]; exact hd.trans_lt hL_uc
              have hdiff : |G (m.insertNth s ta) - G (pt (m.insertNth tm r0))| < δ := by
                simpa [Real.dist_eq] using huc _ (hmem_s s hs) _ hmem_pt hdist
              dsimp [y]; linarith [(abs_lt.mp hdiff).2]
            have hint_s : MeasureTheory.IntegrableOn (fun s : ℝ ↦ G (m.insertNth s ta))
                (Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ))) MeasureTheory.volume :=
              (hG_cont.comp (continuous_insertNth_left m _).continuousOn
                hmem_s).integrableOn_compact isCompact_Icc
            have hvol_s : ∫ _s in Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ)),
                (y (m.insertNth tm r0) + δ) = (y (m.insertNth tm r0) + δ) / (L : ℝ) := by
              rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Icc,
                show ((b : ℕ) + 1 : ℝ) / (L : ℝ) - ((b : ℕ) : ℝ) / (L : ℝ) = 1 / (L : ℝ) by ring,
                ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; ring
            have hle_int := (MeasureTheory.setIntegral_mono_on hint_s
              (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))
              measurableSet_Icc hpoint).trans_eq hvol_s
            have := mul_le_mul_of_nonneg_left hle_int hL_pos.le
            rw [mul_div_cancel₀ _ hL_pos.ne'] at this; rw [mul_sub, mul_div_cancel₀ _ hL_pos.ne']; linarith
          by_cases hval_nn : (∫ s in Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ)),
              G (m.insertNth s ta)) - δ / (L : ℝ) ≤ 0
          · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hγ_pos.le) hval_nn).trans
              (Finset.sum_nonneg fun _ _ ↦ div_nonneg (hG_nn _) (Nat.cast_nonneg _))
          · push Not at hval_nn
            calc (1 - η) * γ * ((∫ s in Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ)),
                    G (m.insertNth s ta)) - δ / (L : ℝ))
                = (1 - η) * (γ / (L : ℝ)) *
                    ((L : ℝ) * ((∫ s in Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ)),
                      G (m.insertNth s ta)) - δ / (L : ℝ))) := by field_simp [hL_pos.ne']
              _ ≤ (∑ tm ∈ sliceSet W R L b, (Nat.totient tm : ℝ)⁻¹) *
                    ((L : ℝ) * ((∫ s in Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ)),
                      G (m.insertNth s ta)) - δ / (L : ℝ))) :=
                  mul_le_mul_of_nonneg_right (hslice_lo b) (by positivity)
              _ = ∑ tm ∈ sliceSet W R L b,
                    ((L : ℝ) * ((∫ s in Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ)),
                      G (m.insertNth s ta)) - δ / (L : ℝ))) * (Nat.totient tm : ℝ)⁻¹ := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
              _ ≤ ∑ tm ∈ sliceSet W R L b, y (m.insertNth tm r0) / (Nat.totient tm : ℝ) :=
                  Finset.sum_le_sum fun tm htm ↦ by
                    rw [div_eq_mul_inv]
                    exact mul_le_mul_of_nonneg_right (hpt_b tm htm) (by positivity)
        have hdisj_b : Set.Pairwise (Finset.univ.filter (fun b : Fin L ↦ b.1 < bmax a) : Set (Fin L))
            fun b₁ b₂ ↦ Disjoint (sliceSet W R L b₁) (sliceSet W R L b₂) :=
          fun _ _ _ _ hne ↦ pairwise_disjoint_sliceSet hR1 hL1 (Finset.mem_univ _) (Finset.mem_univ _) hne
        have hsum_int_eq : ∑ b ∈ Finset.univ.filter (fun b : Fin L ↦ b.1 < bmax a),
            ∫ s in Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ)), G (m.insertNth s ta) =
            α a := by
          have hcu : ContinuousOn (fun s : ℝ ↦ G (m.insertNth s ta))
              (Set.Icc (0 : ℝ) ((bmax a : ℝ) / (L : ℝ))) :=
            hG_cont.comp (continuous_insertNth_left m _).continuousOn
              fun s hs ↦ (insertNth_mem_standardSimplex_iff m s ta).mpr ⟨hta_mem, hs.1, by
                have hsum_ta : ∑ j : Fin k, ta j ≤ ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
                  push_cast; rw [Finset.sum_div]
                  exact Finset.sum_le_sum fun _ _ ↦ div_le_div_of_nonneg_right (by linarith) hL_pos.le
                have hbmax_eq : (bmax a : ℝ) / (L : ℝ) + ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) = 1 := by
                  rw [← add_div, div_eq_one_iff_eq hL_pos.ne']
                  exact_mod_cast (by have := (Finset.mem_filter.mp ha).2; dsimp [bmax]; omega :
                    bmax a + ∑ j : Fin k, ((a j : ℕ) + 1) = L)
                linarith [hs.2]⟩
          have hind : ∀ n : ℕ, n ≤ bmax a →
              ∑ j ∈ Finset.range n,
                ∫ s in Set.Icc ((j : ℝ) / (L : ℝ)) (((j : ℝ) + 1) / (L : ℝ)), G (m.insertNth s ta) =
              ∫ s in Set.Icc (0 : ℝ) ((n : ℝ) / (L : ℝ)), G (m.insertNth s ta) := fun n ↦ by
            induction n with
            | zero => intro _; simp [MeasureTheory.integral_Icc_eq_integral_Ioc]
            | succ n ih =>
              intro hn
              rw [Finset.sum_range_succ, ih (by omega)]
              simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
                ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (n : ℝ) / (L : ℝ)),
                ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) hL_pos.le),
                ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (L : ℝ))]
              push_cast
              exact intervalIntegral.integral_add_adjacent_intervals
                ((hcu.mono (Set.Icc_subset_Icc_right (div_le_div_of_nonneg_right
                  (by exact_mod_cast (by omega : n ≤ bmax a)) hL_pos.le))).intervalIntegrable_of_Icc (by positivity))
                ((hcu.mono (fun s hs ↦ ⟨(by positivity : (0 : ℝ) ≤ (n : ℝ) / (L : ℝ)).trans hs.1,
                  hs.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hn) hL_pos.le)⟩)).intervalIntegrable_of_Icc
                  (div_le_div_of_nonneg_right (by linarith) hL_pos.le))
          have hcard_eq : ∑ b ∈ Finset.univ.filter (fun b : Fin L ↦ b.1 < bmax a),
              ∫ s in Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ)), G (m.insertNth s ta) =
              ∑ j ∈ Finset.range (bmax a),
              ∫ s in Set.Icc ((j : ℝ) / (L : ℝ)) (((j : ℝ) + 1) / (L : ℝ)), G (m.insertNth s ta) :=
            Finset.sum_bij (fun b _ ↦ b.1)
              (fun b hb ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hb).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun j hj ↦ ⟨⟨j, by have := Finset.mem_range.mp hj; dsimp [bmax] at this; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hcard_eq, hind (bmax a) le_rfl]
        have hcard_b_le : ((Finset.univ.filter fun b : Fin L ↦ b.1 < bmax a).card : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin L)
        calc (1 - η) * γ * (α a - δ)
            ≤ (1 - η) * γ * (α a - ((Finset.univ.filter fun b : Fin L ↦ b.1 < bmax a).card : ℝ) * (δ / (L : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) hγ_pos.le)
              have : ((Finset.univ.filter fun b : Fin L ↦ b.1 < bmax a).card : ℝ) * (δ / (L : ℝ)) ≤ δ := by
                calc _ ≤ (L : ℝ) * (δ / (L : ℝ)) := mul_le_mul_of_nonneg_right hcard_b_le (by positivity)
                  _ = δ := mul_div_cancel₀ δ hL_pos.ne'
              linarith
          _ = ∑ b ∈ Finset.univ.filter (fun b : Fin L ↦ b.1 < bmax a),
                (1 - η) * γ * ((∫ s in Set.Icc (((b : ℕ) : ℝ) / (L : ℝ)) (((b : ℕ) + 1 : ℝ) / (L : ℝ)),
                  G (m.insertNth s ta)) - δ / (L : ℝ)) := by
              rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsum_int_eq, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin L ↦ b.1 < bmax a),
                ∑ tm ∈ sliceSet W R L b, y (m.insertNth tm r0) / (Nat.totient tm : ℝ) :=
              Finset.sum_le_sum hslice_lb
          _ = I_all := (Finset.sum_biUnion hdisj_b).symm
    have hI_cop_nn : 0 ≤ I_cop := Finset.sum_nonneg fun _ _ ↦ div_nonneg (hG_nn _) (Nat.cast_nonneg _)
    have hI_cop_le_all : I_cop ≤ I_all :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ div_nonneg (hG_nn _) (Nat.cast_nonneg _)
    have hsq_diff : I_all ^ 2 - I_cop ^ 2 ≤ 2 * M ^ 2 * Sφ * E r0 := by
      calc I_all ^ 2 - I_cop ^ 2 = (I_all + I_cop) * (I_all - I_cop) := by ring
        _ ≤ (2 * M * Sφ) * (M * E r0) :=
            mul_le_mul (by linarith) hI_diff_le (by linarith) (by positivity)
        _ = 2 * M ^ 2 * Sφ * E r0 := by ring
    calc ((1 - η) * γ * max 0 (α a - δ)) ^ 2 - 2 * M ^ 2 * Sφ * E r0
        ≤ I_all ^ 2 - (I_all ^ 2 - I_cop ^ 2) :=
          sub_le_sub (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith) hγ_pos.le) (le_max_left _ _)) hI_all_lb 2) hsq_diff
      _ = I_cop ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ hI_cop_nn hI_cop_le_S 2
  have hE_sum_le : ∑ a ∈ intGrid k L, ∑ r0 ∈ goodBox a, E r0 / ∏ j : Fin k, (Nat.totient (r0 j) : ℝ) ≤
      (k : ℝ) * Sφ ^ (k + 1) * (2 / (D₀ : ℝ)) := by
    have hsub_T : (intGrid k L).biUnion goodBox ⊆ Fintype.piFinset fun _ : Fin k ↦ T :=
      fun r0 hr0 ↦ by
        obtain ⟨a, _, hr0a⟩ := Finset.mem_biUnion.mp hr0
        exact Fintype.mem_piFinset.mpr fun j ↦ sliceSet_subset_T hR1 hL1 (a j)
          (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hr0a).1 j)
    have hper_j : ∀ j : Fin k,
        ∑ r0 ∈ Fintype.piFinset (fun _ : Fin k ↦ T),
          (∑ p ∈ (r0 j).primeFactors, Sφ / ((p - 1 : ℕ) : ℝ)) /
            ∏ l : Fin k, (Nat.totient (r0 l) : ℝ) ≤
        Sφ ^ (k + 1) * (2 / (D₀ : ℝ)) := fun j ↦ by
      let Pset := (Finset.Icc (D₀ + 1) ⌊R⌋₊).filter Nat.Prime
      have hrew : ∀ r0 ∈ Fintype.piFinset (fun _ : Fin k ↦ T),
          (∑ p ∈ (r0 j).primeFactors, Sφ / ((p - 1 : ℕ) : ℝ)) /
            ∏ l : Fin k, (Nat.totient (r0 l) : ℝ) ≤
          ∑ p ∈ Pset, if p ∣ r0 j then Sφ / ((p - 1 : ℕ) : ℝ) *
            ∏ l : Fin k, (Nat.totient (r0 l) : ℝ)⁻¹ else 0 := fun r0 hr0 ↦ by
        rw [div_eq_mul_inv, Finset.prod_inv_distrib, Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun _ _ _ ↦ mul_nonneg (div_nonneg hSφ_nn (Nat.cast_nonneg _)) (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _))
        rcases Finset.mem_filter.mp (Fintype.mem_piFinset.mp hr0 j) with ⟨hI, _, hcop⟩
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpdvd := Nat.dvd_of_mem_primeFactors hp
        have hpgt : D₀ < p := gt_of_prime_dvd_coprime_primorial hcop hpp hpdvd
        have hple : p ≤ ⌊R⌋₊ := (Nat.le_of_dvd (Finset.mem_Icc.mp hI).1 hpdvd).trans (Finset.mem_Icc.mp hI).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hple⟩, hpp⟩, hpdvd⟩
      calc _ ≤ ∑ r0 ∈ Fintype.piFinset (fun _ : Fin k ↦ T),
                ∑ p ∈ Pset, if p ∣ r0 j then Sφ / ((p - 1 : ℕ) : ℝ) *
                  ∏ l : Fin k, (Nat.totient (r0 l) : ℝ)⁻¹ else 0 :=
              Finset.sum_le_sum hrew
        _ = ∑ p ∈ Pset, Sφ / ((p - 1 : ℕ) : ℝ) *
              ∑ r0 ∈ Fintype.piFinset (fun _ : Fin k ↦ T),
                if p ∣ r0 j then ∏ l : Fin k, (Nat.totient (r0 l) : ℝ)⁻¹ else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ ↦ by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
        _ ≤ ∑ p ∈ Pset, Sφ / ((p - 1 : ℕ) : ℝ) * (Sφ ^ (k - 1) * (Sφ / ((p - 1 : ℕ) : ℝ))) :=
              Finset.sum_le_sum fun p hp ↦ by
                have hpp := (Finset.mem_filter.mp hp).2
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have hfact : ∑ r0 ∈ Fintype.piFinset (fun _ : Fin k ↦ T),
                    (if p ∣ r0 j then ∏ l : Fin k, (Nat.totient (r0 l) : ℝ)⁻¹ else 0) =
                    ∏ l : Fin k, ∑ x ∈ T,
                      (if l = j then (if p ∣ x then (Nat.totient x : ℝ)⁻¹ else 0)
                       else (Nat.totient x : ℝ)⁻¹) := by
                  rw [Finset.prod_univ_sum]
                  refine Finset.sum_congr rfl fun r0 _ ↦ ?_
                  by_cases hpr : p ∣ r0 j
                  · rw [ite_eq_left hpr]
                    exact Finset.prod_congr rfl fun l _ ↦ by by_cases hlj : l = j <;> simp [hlj, hpr]
                  · rw [ite_eq_right hpr]
                    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hpr])).symm
                rw [hfact, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j)]
                have hj_eq : (∑ x ∈ T, if j = j then (if p ∣ x then (Nat.totient x : ℝ)⁻¹ else 0) else (Nat.totient x : ℝ)⁻¹) =
                    ∑ x ∈ T.filter (fun x ↦ p ∣ x), (Nat.totient x : ℝ)⁻¹ := by
                  simp [Finset.sum_filter]
                rw [hj_eq, Finset.prod_congr rfl fun l hl ↦ by
                  exact Finset.sum_congr rfl fun _ _ ↦ ite_eq_right (Finset.mem_erase.mp hl).1]
                simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
                exact mul_le_mul_of_nonneg_left
                  (by simpa [div_eq_inv_mul, T, Sφ] using
                    sum_sqfree_dvd_prime_inv_totient_le (R := R) (W := W) hpp) (by positivity)
        _ = Sφ ^ (k + 1) * ∑ p ∈ Pset, ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              have hk1 : k - 1 + 1 + 1 = k + 1 := by have := j.isLt; omega
              calc Sφ / ((p - 1 : ℕ) : ℝ) * (Sφ ^ (k - 1) * (Sφ / ((p - 1 : ℕ) : ℝ)))
                  = (Sφ ^ (k - 1) * Sφ * Sφ) * ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2 := by ring
                _ = Sφ ^ (k + 1) * ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2 := by rw [← pow_succ, ← pow_succ, hk1]
        _ ≤ Sφ ^ (k + 1) * (2 / (D₀ : ℝ)) :=
              mul_le_mul_of_nonneg_left
                ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _).trans
                  (sum_inv_pred_sq_tail_le (by omega))) (by positivity)
    rw [← Finset.sum_biUnion hdisj_box]
    calc _ ≤ ∑ r0 ∈ Fintype.piFinset (fun _ : Fin k ↦ T), E r0 / ∏ l : Fin k, (Nat.totient (r0 l) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_T fun _ _ _ ↦
            div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = ∑ j : Fin k, ∑ r0 ∈ Fintype.piFinset (fun _ : Fin k ↦ T),
            (∑ p ∈ (r0 j).primeFactors, Sφ / ((p - 1 : ℕ) : ℝ)) / ∏ l : Fin k, (Nat.totient (r0 l) : ℝ) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_div _ _ _
      _ ≤ ∑ _j : Fin k, Sφ ^ (k + 1) * (2 / (D₀ : ℝ)) := Finset.sum_le_sum fun j _ ↦ hper_j j
      _ = _ := by simp; ring
  have hbad_r0_le : ∑ a ∈ intGrid k L, ∑ r0 ∈ boxk a \ goodBox a,
      (∏ j : Fin k, (Nat.totient (r0 j) : ℝ))⁻¹ ≤
      ((k * k : ℕ) : ℝ) * Sφ ^ k * (2 / (D₀ : ℝ)) := by
    have hdisj_bad : Set.Pairwise ((intGrid k L) : Set (Fin k → Fin L))
        fun a₁ a₂ ↦ Disjoint (boxk a₁ \ goodBox a₁) (boxk a₂ \ goodBox a₂) :=
      fun a₁ _ a₂ _ hne ↦ by
        refine Finset.disjoint_left.mpr fun r0 h1 h2 ↦ ?_
        have hex : ∃ j : Fin k, a₁ j ≠ a₂ j := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨j, hj⟩ := hex
        exact Finset.disjoint_left.mp
          (pairwise_disjoint_sliceSet hR1 hL1 (Finset.mem_univ _) (Finset.mem_univ _) hj)
          (Fintype.mem_piFinset.mp (Finset.mem_sdiff.mp h1).1 j)
          (Fintype.mem_piFinset.mp (Finset.mem_sdiff.mp h2).1 j)
    let Pset := (Finset.Icc (D₀ + 1) ⌊R⌋₊).filter Nat.Prime
    let badPair : Fin k × Fin k → Finset (Fin k → ℕ) := fun e ↦
      Pset.biUnion fun p ↦ (Fintype.piFinset fun _ : Fin k ↦ T).filter fun r0 ↦ p ∣ r0 e.1 ∧ p ∣ r0 e.2
    have hsub_bad : (intGrid k L).biUnion (fun a ↦ boxk a \ goodBox a) ⊆
        (offDiagPairs k).biUnion badPair := fun r0 hr0 ↦ by
      obtain ⟨a, _, hr0a⟩ := Finset.mem_biUnion.mp hr0
      rcases Finset.mem_sdiff.mp hr0a with ⟨hin, hnot⟩
      have hr0_T : r0 ∈ Fintype.piFinset fun _ : Fin k ↦ T :=
        Fintype.mem_piFinset.mpr fun j ↦ sliceSet_subset_T hR1 hL1 (a j) (Fintype.mem_piFinset.mp hin j)
      have hnsq : ¬ Squarefree (∏ j : Fin k, r0 j) := fun hsq ↦
        hnot (Finset.mem_filter.mpr ⟨hin, hsq⟩)
      have hex : ∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧ ¬ (r0 j₁).Coprime (r0 j₂) := by
        by_contra hall; push Not at hall
        exact hnsq (Finset.squarefree_prod_of_pairwise_isCoprime
          (fun j₁ _ j₂ _ hne ↦ Nat.coprime_iff_isRelPrime.mp (hall j₁ j₂ hne))
          fun j _ ↦ (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hr0_T j)).2.1)
      obtain ⟨j₁, j₂, hne, hnc⟩ := hex
      rw [Nat.coprime_iff_gcd_eq_one] at hnc
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hnc
      have hp1 := hpg.trans (Nat.gcd_dvd_left _ _)
      have hp2 := hpg.trans (Nat.gcd_dvd_right _ _)
      rcases Finset.mem_filter.mp (Fintype.mem_piFinset.mp hr0_T j₁) with ⟨hI1, _, hcop1⟩
      have hpgt : D₀ < p := gt_of_prime_dvd_coprime_primorial hcop1 hp hp1
      have hple : p ≤ ⌊R⌋₊ := (Nat.le_of_dvd (Finset.mem_Icc.mp hI1).1 hp1).trans (Finset.mem_Icc.mp hI1).2
      exact Finset.mem_biUnion.mpr ⟨(j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hple⟩, hp⟩,
          Finset.mem_filter.mpr ⟨hr0_T, hp1, hp2⟩⟩⟩
    rw [← Finset.sum_biUnion hdisj_bad]
    calc _ ≤ ∑ e ∈ offDiagPairs k, ∑ p ∈ Pset,
              ∑ r0 ∈ (Fintype.piFinset fun _ : Fin k ↦ T).filter (fun r0 ↦ p ∣ r0 e.1 ∧ p ∣ r0 e.2),
                (∏ j : Fin k, (Nat.totient (r0 j) : ℝ))⁻¹ :=
          (Finset.sum_le_sum_of_subset_of_nonneg hsub_bad fun _ _ _ ↦ inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)).trans
            ((sum_biUnion_le_of_nonneg fun _ ↦ inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)).trans (Finset.sum_le_sum fun _ _ ↦ sum_biUnion_le_of_nonneg fun _ ↦ inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)))
      _ ≤ ∑ e ∈ offDiagPairs k, ∑ p ∈ Pset, Sφ ^ k * ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2 :=
          Finset.sum_le_sum fun e he ↦ Finset.sum_le_sum fun p hp ↦ by
            have hne : e.1 ≠ e.2 := (Finset.mem_filter.mp he).2
            have hpp := (Finset.mem_filter.mp hp).2
            have hfact : ∑ r0 ∈ (Fintype.piFinset fun _ : Fin k ↦ T).filter (fun r0 ↦ p ∣ r0 e.1 ∧ p ∣ r0 e.2),
                (∏ j : Fin k, (Nat.totient (r0 j) : ℝ))⁻¹ =
                ∏ j : Fin k, ∑ x ∈ (if j = e.1 ∨ j = e.2 then T.filter (fun x ↦ p ∣ x) else T),
                  (Nat.totient x : ℝ)⁻¹ := by
              rw [Finset.prod_univ_sum]
              have heq_f : Fintype.piFinset (fun j : Fin k ↦ if j = e.1 ∨ j = e.2 then T.filter (fun x ↦ p ∣ x) else T) =
                  (Fintype.piFinset fun _ : Fin k ↦ T).filter (fun r0 ↦ p ∣ r0 e.1 ∧ p ∣ r0 e.2) := by
                ext r0; simp only [Fintype.mem_piFinset, Finset.mem_filter]
                constructor
                · intro h
                  refine ⟨fun j ↦ ?_, ?_, ?_⟩
                  · have hj := h j; split_ifs at hj; exact (Finset.mem_filter.mp hj).1; exact hj
                  · have h1 := h e.1; simp only [true_or, ite_eq_left] at h1; exact (Finset.mem_filter.mp h1).2
                  · have h2 := h e.2; simp only [or_true, ite_eq_left] at h2; exact (Finset.mem_filter.mp h2).2
                · rintro ⟨hT, hp1, hp2⟩ j
                  by_cases h1 : j = e.1
                  · subst h1; simp [hT e.1, hp1]
                  · by_cases h2 : j = e.2
                    · subst h2; simp [hT e.2, hp2]
                    · simp [h1, h2, hT j]
              rw [heq_f]
              exact Finset.sum_congr rfl fun r _ ↦ (Finset.prod_inv_distrib (f := fun j ↦ (Nat.totient (r j) : ℝ))).symm
            have hcard_er : ((Finset.univ.erase e.1).erase e.2).card = k - 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
            rw [hfact, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ e.1),
              ← Finset.prod_erase_mul (Finset.univ.erase e.1) _
                (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
            simp only [true_or, or_true, ↓reduceIte]
            have hmid : (∏ j ∈ (Finset.univ.erase e.1).erase e.2,
                ∑ x ∈ (if j = e.1 ∨ j = e.2 then T.filter (fun x ↦ p ∣ x) else T),
                  (Nat.totient x : ℝ)⁻¹) =
                ∏ _j ∈ (Finset.univ.erase e.1).erase e.2, ∑ x ∈ T, (Nat.totient x : ℝ)⁻¹ :=
              Finset.prod_congr rfl fun j hj ↦ by
                have h1 : j ≠ e.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                have h2 : j ≠ e.2 := (Finset.mem_erase.mp hj).1
                simp [h1, h2]
            rw [hmid]
            simp only [Finset.prod_const, hcard_er]
            have hk2 : k - 2 + 1 + 1 = k := by
              have h1 := e.1.isLt; have h2 := e.2.isLt
              by_contra hlt
              have hk1 : k = 1 := by omega
              subst hk1; exact hne (Subsingleton.elim _ _)
            have hdvd_le := sum_sqfree_dvd_prime_inv_totient_le (R := R) (W := W) hpp
            calc _ ≤ Sφ ^ (k - 2) * (((p - 1 : ℕ) : ℝ)⁻¹ * Sφ) * (((p - 1 : ℕ) : ℝ)⁻¹ * Sφ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hdvd_le (by positivity)) hdvd_le
                    (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
              _ = (Sφ ^ (k - 2) * Sφ * Sφ) * ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2 := by ring
              _ = Sφ ^ k * ((p - 1 : ℕ) : ℝ)⁻¹ ^ 2 := by rw [← pow_succ, ← pow_succ, hk2]
      _ ≤ ∑ _e ∈ offDiagPairs k, Sφ ^ k * (2 / (D₀ : ℝ)) :=
          Finset.sum_le_sum fun _ _ ↦ by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ sq_nonneg _).trans
                (sum_inv_pred_sq_tail_le (by omega))) (by positivity)
      _ = ((offDiagPairs k).card : ℝ) * (Sφ ^ k * (2 / (D₀ : ℝ))) := by simp
      _ ≤ ((k * k : ℕ) : ℝ) * Sφ ^ k * (2 / (D₀ : ℝ)) := by
          have hcp : (offDiagPairs k).card ≤ k * k :=
            (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_prod])
          have : ((offDiagPairs k).card : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast hcp
          nlinarith only [this, mul_nonneg (pow_nonneg hSφ_nn k) (by positivity : (0 : ℝ) ≤ 2 / (D₀ : ℝ))]
  have hbox_lo : ∀ a : Fin k → Fin L,
      ((1 - η) * (γ / (L : ℝ))) ^ k ≤ ∑ r0 ∈ boxk a, (∏ j : Fin k, (Nat.totient (r0 j) : ℝ))⁻¹ :=
    fun a ↦ by
      calc ((1 - η) * (γ / (L : ℝ))) ^ k
          = ∏ _j : Fin k, ((1 - η) * (γ / (L : ℝ))) := by simp
        _ ≤ ∏ j : Fin k, ∑ x ∈ sliceSet W R L (a j), (Nat.totient x : ℝ)⁻¹ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (by linarith) (div_nonneg hγ_pos.le hL_pos.le)) fun j _ ↦ hslice_lo (a j)
        _ = ∑ r0 ∈ boxk a, ∏ j : Fin k, (Nat.totient (r0 j) : ℝ)⁻¹ :=
            Finset.prod_univ_sum (t := fun j ↦ sliceSet W R L (a j))
              (f := fun _ x ↦ (Nat.totient x : ℝ)⁻¹)
        _ = ∑ r0 ∈ boxk a, (∏ j : Fin k, (Nat.totient (r0 j) : ℝ))⁻¹ :=
            Finset.sum_congr rfl fun r _ ↦ (Finset.prod_inv_distrib (f := fun j ↦ (Nat.totient (r j) : ℝ))).symm.symm
  have hα_le_M : ∀ a ∈ intGrid k L, 0 ≤ α a ∧ α a ≤ M := fun a ha ↦ by
    let ta : Fin k → ℝ := fun j ↦ ((a j : ℕ) : ℝ) / (L : ℝ)
    have hta_mem : ta ∈ standardSimplex k :=
      ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) hL_pos.le, by
        calc ∑ j : Fin k, ta j ≤ ∑ j : Fin k, (((a j : ℕ) + 1 : ℝ) / (L : ℝ)) :=
              Finset.sum_le_sum fun _ _ ↦ div_le_div_of_nonneg_right (by linarith) hL_pos.le
          _ = ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
              rw [← Finset.sum_div]; push_cast; rfl
          _ ≤ 1 := (div_le_one hL_pos).mpr (by exact_mod_cast (Finset.mem_filter.mp ha).2)⟩
    have hb1 : (bmax a : ℝ) / (L : ℝ) ≤ 1 := by
      rw [div_le_one hL_pos]; exact_mod_cast (Nat.sub_le L _)
    have hmem_s : ∀ s ∈ Set.Icc (0 : ℝ) ((bmax a : ℝ) / (L : ℝ)),
        m.insertNth s ta ∈ standardSimplex (k + 1) := fun s hs ↦
      (insertNth_mem_standardSimplex_iff m s ta).mpr ⟨hta_mem, hs.1, by
        have hb_eq : (bmax a : ℝ) / (L : ℝ) + ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) = 1 := by
          rw [← add_div, div_eq_one_iff_eq hL_pos.ne']
          exact_mod_cast (by have := (Finset.mem_filter.mp ha).2; dsimp [bmax]; omega :
            bmax a + ∑ j : Fin k, ((a j : ℕ) + 1) = L)
        have hsum_ta : ∑ j : Fin k, ta j ≤ ((∑ j : Fin k, ((a j : ℕ) + 1) : ℕ) : ℝ) / (L : ℝ) := by
          push_cast; rw [Finset.sum_div]
          exact Finset.sum_le_sum fun _ _ ↦ div_le_div_of_nonneg_right (by linarith) hL_pos.le
        linarith [hs.2]⟩
    refine ⟨MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ hG_nn _, ?_⟩
    calc α a ≤ ∫ _s in Set.Icc (0 : ℝ) ((bmax a : ℝ) / (L : ℝ)), M :=
          MeasureTheory.setIntegral_mono_on
            ((hG_cont.comp (continuous_insertNth_left m _).continuousOn
              hmem_s).integrableOn_compact isCompact_Icc)
            (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc fun s hs ↦ hG_le _ (hmem_s s hs)
      _ = M * ((bmax a : ℝ) / (L : ℝ)) := by
          rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left hb1 hM_nn
      _ = M := mul_one M
  have hRiem_J := standardMarginalEnergy_riemann_upper m hL1 hM_nn hδ_pos hη_uc_pos hL_uc
    hG_cont hG_nn hG_le hfib_le huc hα_le_M
  have hterm1 : ∑ a ∈ intGrid k L, ∑ r0 ∈ goodBox a,
      ((1 - η) * γ * max 0 (α a - δ)) ^ 2 / ∏ j : Fin k, (Nat.totient (r0 j) : ℝ) =
      (∑ a ∈ intGrid k L, ((1 - η) * γ * max 0 (α a - δ)) ^ 2 *
        ∑ r0 ∈ boxk a, (∏ j : Fin k, (Nat.totient (r0 j) : ℝ))⁻¹) -
      (∑ a ∈ intGrid k L, ((1 - η) * γ * max 0 (α a - δ)) ^ 2 *
        ∑ r0 ∈ boxk a \ goodBox a, (∏ j : Fin k, (Nat.totient (r0 j) : ℝ))⁻¹) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hsub_gb : goodBox a ⊆ boxk a := Finset.filter_subset _ _
    rw [Finset.sum_sdiff_eq_sub hsub_gb, ← mul_sub, sub_sub_cancel, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]
  have hgood_sum_lb :
      (∑ a ∈ intGrid k L, ((1 - η) * γ * max 0 (α a - δ)) ^ 2 *
        ∑ r0 ∈ boxk a, (∏ j : Fin k, (Nat.totient (r0 j) : ℝ))⁻¹) -
      (∑ a ∈ intGrid k L, ((1 - η) * γ * max 0 (α a - δ)) ^ 2 *
        ∑ r0 ∈ boxk a \ goodBox a, (∏ j : Fin k, (Nat.totient (r0 j) : ℝ))⁻¹) -
      2 * M ^ 2 * Sφ * ∑ a ∈ intGrid k L, ∑ r0 ∈ goodBox a, E r0 / ∏ j : Fin k, (Nat.totient (r0 j) : ℝ) ≤
      ∑ a ∈ intGrid k L, ∑ r0 ∈ goodBox a, f_term r0 := by
    rw [← hterm1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun r0 hr0 ↦ ?_
    have := div_le_div_of_nonneg_right (hinner_lb a ha r0 hr0)
      (Finset.prod_nonneg (s := Finset.univ) fun j _ ↦ Nat.cast_nonneg (Nat.totient (r0 j)))
    dsimp [f_term]; rw [sub_div] at this; convert this using 1; ring
  have hbad_coeff : ∑ a ∈ intGrid k L, ((1 - η) * γ * max 0 (α a - δ)) ^ 2 *
      ∑ r0 ∈ boxk a \ goodBox a, (∏ j : Fin k, (Nat.totient (r0 j) : ℝ))⁻¹ ≤
      γ ^ (k + 2) * (M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ)))) := by
    calc _ ≤ ∑ a ∈ intGrid k L, (γ * M) ^ 2 *
              ∑ r0 ∈ boxk a \ goodBox a, (∏ j : Fin k, (Nat.totient (r0 j) : ℝ))⁻¹ :=
            Finset.sum_le_sum fun a ha ↦ by
              refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ by positivity)
              have hα_le : max 0 (α a - δ) ≤ M := max_le hM_nn (by linarith [(hα_le_M a ha).2])
              refine pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by linarith) hγ_pos.le) (le_max_left _ _)) ?_ 2
              exact mul_le_mul (by nlinarith only [hη_pos, hγ_pos] : (1 - η) * γ ≤ γ) hα_le (le_max_left _ _) hγ_pos.le
      _ = (γ * M) ^ 2 * ∑ a ∈ intGrid k L, ∑ r0 ∈ boxk a \ goodBox a,
            (∏ j : Fin k, (Nat.totient (r0 j) : ℝ))⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (γ * M) ^ 2 * (((k * k : ℕ) : ℝ) * Sφ ^ k * (2 / (D₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hbad_r0_le (by positivity)
      _ ≤ (γ * M) ^ 2 * (((k * k : ℕ) : ℝ) * (2 * γ) ^ k * (2 / (D₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSφ_nn hSφ_le_2γ k) (by positivity))
              (by positivity)) (by positivity)
      _ ≤ γ ^ (k + 2) * (M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ)))) := by
          rw [mul_pow, mul_pow]
          have h2le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          rw [show γ ^ 2 * M ^ 2 * (((k * k : ℕ) : ℝ) * ((2 : ℝ) ^ k * γ ^ k) * (2 / (D₀ : ℝ))) =
            γ ^ (k + 2) * (M ^ 2 * (2 : ℝ) ^ k * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ)))) by
              rw [pow_add]; ring]
          nlinarith only [h2le, mul_nonneg (pow_nonneg hγ_pos.le (k + 2))
            (mul_nonneg (sq_nonneg M) (by positivity : (0 : ℝ) ≤ ((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ))))]
  have hE_coeff : 2 * M ^ 2 * Sφ * ∑ a ∈ intGrid k L, ∑ r0 ∈ goodBox a,
      E r0 / ∏ j : Fin k, (Nat.totient (r0 j) : ℝ) ≤
      γ ^ (k + 2) * (2 * M ^ 2 * (k : ℝ) * (2 : ℝ) ^ (k + 2) * (2 / (D₀ : ℝ))) := by
    calc _ ≤ 2 * M ^ 2 * Sφ * ((k : ℝ) * Sφ ^ (k + 1) * (2 / (D₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hE_sum_le (by positivity)
      _ = 2 * M ^ 2 * (k : ℝ) * Sφ ^ (k + 2) * (2 / (D₀ : ℝ)) := by
          rw [show Sφ ^ (k + 2) = Sφ * Sφ ^ (k + 1) by rw [pow_succ']]; ring
      _ ≤ 2 * M ^ 2 * (k : ℝ) * (2 * γ) ^ (k + 2) * (2 / (D₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSφ_nn hSφ_le_2γ _) (by positivity))
            (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hbox_main :
      γ ^ (k + 2) * ((1 - η) ^ (k + 2) *
        (standardMarginalEnergy m G - (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ)))) ≤
      ∑ a ∈ intGrid k L, ((1 - η) * γ * max 0 (α a - δ)) ^ 2 *
        ∑ r0 ∈ boxk a, (∏ j : Fin k, (Nat.totient (r0 j) : ℝ))⁻¹ := by
    calc _ ≤ γ ^ (k + 2) * ((1 - η) ^ (k + 2) *
              ∑ a ∈ intGrid k L, (max 0 (α a - δ)) ^ 2 / (L : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRiem_J (pow_nonneg (by linarith) _)) (pow_nonneg hγ_pos.le _)
      _ = ∑ a ∈ intGrid k L, ((1 - η) * γ * max 0 (α a - δ)) ^ 2 * ((1 - η) * (γ / (L : ℝ))) ^ k := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [mul_pow, mul_pow, mul_pow, div_pow, show (1 - η) ^ (k + 2) = (1 - η) ^ 2 * (1 - η) ^ k by
              rw [pow_add]; ring, show γ ^ (k + 2) = γ ^ 2 * γ ^ k by rw [pow_add]; ring]
            ring
      _ ≤ _ := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (hbox_lo a) (sq_nonneg _)
  linarith

private lemma tendsto_polylog_rpow_zero (d : ℕ) {θ : ℝ} (hd : 0 < d) (hθ1 : θ < 1) :
    Filter.Tendsto (fun N : ℕ ↦ (1 + Real.log (N : ℝ)) ^ d * (N : ℝ) ^ (θ - 1))
      Filter.atTop (nhds 0) := by
  have hα : 0 < (1 - θ) / (d : ℝ) := div_pos (by linarith) (by exact_mod_cast hd)
  have h1 := (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsq : Filter.Tendsto
      (fun N : ℕ ↦ (2 * (Real.log (N : ℝ) / (N : ℝ) ^ ((1 - θ) / (d : ℝ)))) ^ d)
      Filter.atTop (nhds 0) := by
    simpa [zero_pow hd.ne'] using (h1.const_mul 2).pow d
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [Filter.eventually_ge_atTop 3] with N hN3
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hlog1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hnn : 0 ≤ (1 + Real.log (N : ℝ)) ^ d * (N : ℝ) ^ (θ - 1) := by positivity
  rw [Real.norm_of_nonneg hnn, mul_pow, div_pow, ← Real.rpow_natCast ((N : ℝ) ^ _) _,
    ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ (N : ℝ)),
    show (1 - θ) / (d : ℝ) * (d : ℝ) = 1 - θ by field_simp,
    ← mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg (by linarith : (0 : ℝ) ≤ (N : ℝ)),
    show -(1 - θ) = θ - 1 by ring, ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) (by linarith) _) (by positivity)

private lemma criterion_s1_ub {k L D₀ N : ℕ} {ρ Λ I ε₀ η M δ γ θ S1 S1Main S1Diag : ℝ}
    (hρ : 0 ≤ ρ) (hΛ_pos : 0 < Λ) (hI_nn : 0 ≤ I) (hε₀ : 0 < ε₀) (hM_nn : 0 ≤ M)
    (hδ_pos : 0 < δ) (hL_pos : 0 < (L : ℝ)) (hγ_pos : 0 < γ) (hN1 : 1 ≤ N)
    (hη_up : (1 + η) ^ (k + 1) ≤ 1 + ε₀ / ((ρ + 1) * (I + 1)))
    (hη_pow2 : (1 + η) ^ (k + 1) ≤ 2)
    (hδ_s1 : (ρ + 1) * (2 * M * δ + δ ^ 2) ≤ ε₀ / 4)
    (hL_s1 : (ρ + 1) * (M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ)) ≤ ε₀ / 4)
    (hbdy_le : (ρ + 1) * (((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k / γ) ≤ ε₀)
    (hD_s1 : (ρ + 1) * (M ^ 2 * (2 : ℝ) ^ (k + 1) *
      (2 * (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)))) ≤ ε₀)
    (hS1err_le : (ρ + 1) * (M ^ 2 * (1 + Real.log (N : ℝ)) ^ (8 * (k + 1)) * (N : ℝ) ^ (θ - 1)) ≤ ε₀)
    (hS1_main_err : |S1 - S1Main| ≤
      Λ * (M ^ 2 * (1 + Real.log (N : ℝ)) ^ (8 * (k + 1)) * (N : ℝ) ^ (θ - 1)))
    (hS1_diag_err : |S1Main - S1Diag| ≤
      Λ * (M ^ 2 * (2 : ℝ) ^ (k + 1) *
        (2 * (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)))))
    (hS1_diag_hi : S1Diag ≤
      Λ * ((1 + η) ^ (k + 1) * (I + 2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ)) +
        ((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k / γ)) :
    ρ * S1 ≤ Λ * (ρ * I + 5 * ε₀) := by
  have htri : S1 ≤ S1Diag + |S1Main - S1Diag| + |S1 - S1Main| := by
    linarith only [le_abs_self (S1 - S1Main), le_abs_self (S1Main - S1Diag)]
  have hmain_part : ρ * ((1 + η) ^ (k + 1) * (I + 2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ))) ≤
      ρ * I + 2 * ε₀ := by
    have hρ1 : 0 < ρ + 1 := by linarith only [hρ]
    have hI1 : 0 < I + 1 := by linarith only [hI_nn]
    have h1 : (1 + η) ^ (k + 1) * I ≤ I + ε₀ / (ρ + 1) := by
      have ha := mul_le_mul_of_nonneg_right hη_up hI_nn
      have hb : ε₀ / ((ρ + 1) * (I + 1)) * I ≤ ε₀ / (ρ + 1) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hρ1 hI1) hρ1]; nlinarith only [hε₀, hρ1, hI_nn]
      rw [add_mul, one_mul] at ha; linarith only [ha, hb]
    have herr_nn : 0 ≤ 2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ) :=
      add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM_nn) hδ_pos.le) (sq_nonneg δ))
        (div_nonneg (mul_nonneg (sq_nonneg M) (Nat.cast_nonneg _)) hL_pos.le)
    have h2 : (1 + η) ^ (k + 1) * (2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ)) ≤
        2 * (ε₀ / (2 * (ρ + 1))) := by
      have hsum_le : (ρ + 1) * (2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ)) ≤ ε₀ / 2 := by
        linarith only [hδ_s1, hL_s1]
      have hdiv : 2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ) ≤ ε₀ / (2 * (ρ + 1)) := by
        rw [le_div_iff₀ (mul_pos (by norm_num) hρ1)]; linarith only [hsum_le]
      exact mul_le_mul hη_pow2 hdiv herr_nn (by norm_num)
    have h3 : ρ * (ε₀ / (ρ + 1)) ≤ ε₀ := by
      rw [mul_div_assoc', div_le_iff₀ hρ1]; nlinarith only [hε₀, hρ]
    have h4 : ρ * (2 * (ε₀ / (2 * (ρ + 1)))) ≤ ε₀ := by
      rw [show 2 * (ε₀ / (2 * (ρ + 1))) = ε₀ / (ρ + 1) by field_simp [hρ1.ne']]; exact h3
    rw [mul_add]; nlinarith only [h1, h2, h3, h4, hρ]
  have hbdy' : ρ * (((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k / γ) ≤ ε₀ :=
    (mul_le_mul_of_nonneg_right (by linarith only [] : ρ ≤ ρ + 1) (by positivity)).trans hbdy_le
  have hD' : ρ * (M ^ 2 * (2 : ℝ) ^ (k + 1) *
      (2 * (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)))) ≤ ε₀ :=
    (mul_le_mul_of_nonneg_right (by linarith only [] : ρ ≤ ρ + 1) (by positivity)).trans hD_s1
  have herr' : ρ * (M ^ 2 * (1 + Real.log (N : ℝ)) ^ (8 * (k + 1)) * (N : ℝ) ^ (θ - 1)) ≤ ε₀ :=
    (mul_le_mul_of_nonneg_right (by linarith only [] : ρ ≤ ρ + 1)
      (mul_nonneg (mul_nonneg (sq_nonneg M)
        (pow_nonneg (add_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hN1))) _))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans hS1err_le
  calc ρ * S1
      ≤ ρ * (Λ * ((1 + η) ^ (k + 1) * (I + 2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ)) +
          ((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k / γ) +
        Λ * (M ^ 2 * (2 : ℝ) ^ (k + 1) * (2 * (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)))) +
        Λ * (M ^ 2 * (1 + Real.log (N : ℝ)) ^ (8 * (k + 1)) * (N : ℝ) ^ (θ - 1))) :=
        mul_le_mul_of_nonneg_left (htri.trans (add_le_add (add_le_add hS1_diag_hi hS1_diag_err) hS1_main_err)) hρ
    _ = Λ * (ρ * ((1 + η) ^ (k + 1) * (I + 2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ))) +
          ρ * (((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k / γ) +
          ρ * (M ^ 2 * (2 : ℝ) ^ (k + 1) * (2 * (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)))) +
          ρ * (M ^ 2 * (1 + Real.log (N : ℝ)) ^ (8 * (k + 1)) * (N : ℝ) ^ (θ - 1))) := by ring
    _ ≤ Λ * (ρ * I + 5 * ε₀) := mul_le_mul_of_nonneg_left (by linarith only [hmain_part, hbdy', hD', herr']) hΛ_pos.le

private lemma criterion_s2m_coeff_lb {k L D₀ : ℕ} {θ logW logN η Jm M δ πN logR N : ℝ}
    (hη_pos : 0 < η) (hη_le_half : η ≤ 1 / 2) (hM_nn : 0 ≤ M) (hδ_pos : 0 < δ)
    (hL_pos : 0 < (L : ℝ)) (hJm_nn : 0 ≤ Jm) (hπN_nn : 0 ≤ πN) (hlogR_nn : 0 ≤ logR) (hN_nn : 0 ≤ N)
    (hratio_lo : θ / 4 - logW / (4 * logN) ≤ πN * logR / N)
    (hratio_hi : πN * logR / N ≤ 1) :
    (θ / 4) * Jm - logW / (4 * logN) * Jm - (1 - (1 - η) ^ (k + 2)) * Jm -
      (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ)) -
      M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ))) -
      2 * M ^ 2 * (k : ℝ) * (2 : ℝ) ^ (k + 2) * (2 / (D₀ : ℝ)) ≤
    (πN * logR / N) *
      ((1 - η) ^ (k + 2) * (Jm - (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ))) -
        M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ))) -
        2 * M ^ 2 * (k : ℝ) * (2 : ℝ) ^ (k + 2) * (2 / (D₀ : ℝ))) := by
  have h1η_le1 : (1 - η) ^ (k + 2) ≤ 1 := pow_le_one₀ (by linarith only [hη_le_half]) (by linarith only [hη_pos])
  have h1η_nn : 0 ≤ (1 - η) ^ (k + 2) := pow_nonneg (by linarith only [hη_le_half]) _
  have hE1_nn : 0 ≤ 2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ) := by positivity
  have hneg1 : (1 - η) ^ (k + 2) * (Jm - (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ))) ≥
      (1 - η) ^ (k + 2) * Jm - (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ)) := by
    nlinarith only [h1η_le1, hE1_nn]
  have hpartA : (θ / 4 - logW / (4 * logN)) * Jm ≤ (πN * logR / N) * Jm :=
    mul_le_mul_of_nonneg_right hratio_lo hJm_nn
  have hB_nn : 0 ≤ (1 - (1 - η) ^ (k + 2)) * Jm +
      (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ)) +
      M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ))) +
      2 * M ^ 2 * (k : ℝ) * (2 : ℝ) ^ (k + 2) * (2 / (D₀ : ℝ)) := by
    have : 0 ≤ 1 - (1 - η) ^ (k + 2) := by linarith only [h1η_le1]
    positivity
  have hpartB := mul_le_mul_of_nonneg_right hratio_hi hB_nn
  have hπ_nn : 0 ≤ πN * logR / N := div_nonneg (mul_nonneg hπN_nn hlogR_nn) hN_nn
  nlinarith only [hneg1, hpartA, hpartB, hπ_nn]

private lemma criterion_s2m_err_main {k : ℕ} {πN phiW M Sφ γ Λ cD hlogR N : ℝ}
    (hπW : 0 ≤ πN / phiW) (hSφ_nn : 0 ≤ Sφ) (hSφ_le_2γ : Sφ ≤ 2 * γ)
    (hΛ_pos : 0 < Λ) (hcD : 0 ≤ cD)
    (hpref_eq : πN / phiW * γ ^ (k + 2) = Λ * (πN * hlogR / N))
    (hratio_hi : πN * hlogR / N ≤ 1) :
    πN / phiW * ((2 : ℝ) ^ k * M * Sφ) ^ 2 * (2 * Sφ) ^ k * cD ≤
      Λ * ((2 : ℝ) ^ (4 * k + 2) * M ^ 2 * cD) := by
  have hSφ_pow : Sφ ^ (k + 2) ≤ (2 : ℝ) ^ (k + 2) * γ ^ (k + 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hSφ_nn hSφ_le_2γ _
  calc πN / phiW * ((2 : ℝ) ^ k * M * Sφ) ^ 2 * (2 * Sφ) ^ k * cD
      = πN / phiW * ((2 : ℝ) ^ (3 * k) * M ^ 2 * Sφ ^ (k + 2)) * cD := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul]; ring
    _ ≤ πN / phiW * ((2 : ℝ) ^ (3 * k) * M ^ 2 * ((2 : ℝ) ^ (k + 2) * γ ^ (k + 2))) * cD :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hSφ_pow (mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg M))) hπW) hcD
    _ = (πN / phiW * γ ^ (k + 2)) * ((2 : ℝ) ^ (4 * k + 2) * M ^ 2 * cD) := by
        rw [show (2 : ℝ) ^ (4 * k + 2) = (2 : ℝ) ^ (3 * k) * (2 : ℝ) ^ (k + 2) by
          rw [← pow_add]; congr 1; omega]; ring
    _ = Λ * (πN * hlogR / N) * ((2 : ℝ) ^ (4 * k + 2) * M ^ 2 * cD) := by rw [hpref_eq]
    _ ≤ Λ * 1 * ((2 : ℝ) ^ (4 * k + 2) * M ^ 2 * cD) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_hi hΛ_pos.le)
          (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg M)) hcD)
    _ = Λ * ((2 : ℝ) ^ (4 * k + 2) * M ^ 2 * cD) := by rw [mul_one]

private lemma criterion_s2m_err_eps {k : ℕ} {πN phiW M Sφ γ Λ εD hlogR N : ℝ}
    (hπW : 0 ≤ πN / phiW) (hSφ_nn : 0 ≤ Sφ) (hSφ_le_2γ : Sφ ≤ 2 * γ)
    (hΛ_pos : 0 < Λ) (hεD : 0 ≤ εD)
    (hpref_eq : πN / phiW * γ ^ (k + 2) = Λ * (πN * hlogR / N))
    (hratio_hi : πN * hlogR / N ≤ 1) :
    πN / phiW * (2 * εD * M ^ 2 * Sφ ^ 2 * (2 * Sφ) ^ k) ≤
      Λ * (2 * εD * M ^ 2 * (2 : ℝ) ^ (2 * k + 2)) := by
  have hSφ_pow : Sφ ^ (k + 2) ≤ (2 : ℝ) ^ (k + 2) * γ ^ (k + 2) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hSφ_nn hSφ_le_2γ _
  calc πN / phiW * (2 * εD * M ^ 2 * Sφ ^ 2 * (2 * Sφ) ^ k)
      = πN / phiW * (2 * εD * M ^ 2 * (2 : ℝ) ^ k * Sφ ^ (k + 2)) := by
        rw [mul_pow]; ring
    _ ≤ πN / phiW * (2 * εD * M ^ 2 * (2 : ℝ) ^ k * ((2 : ℝ) ^ (k + 2) * γ ^ (k + 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hSφ_pow
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hεD) (sq_nonneg M)) (pow_nonneg (by norm_num) _))) hπW
    _ = (πN / phiW * γ ^ (k + 2)) * (2 * εD * M ^ 2 * (2 : ℝ) ^ (2 * k + 2)) := by
        rw [show (2 : ℝ) ^ (2 * k + 2) = (2 : ℝ) ^ k * (2 : ℝ) ^ (k + 2) by
          rw [← pow_add]; congr 1; omega]; ring
    _ = Λ * (πN * hlogR / N) * (2 * εD * M ^ 2 * (2 : ℝ) ^ (2 * k + 2)) := by rw [hpref_eq]
    _ ≤ Λ * 1 * (2 * εD * M ^ 2 * (2 : ℝ) ^ (2 * k + 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_hi hΛ_pos.le)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hεD) (sq_nonneg M)) (pow_nonneg (by norm_num) _))
    _ = Λ * (2 * εD * M ^ 2 * (2 : ℝ) ^ (2 * k + 2)) := by rw [mul_one]

private lemma exists_criterion_L (k : ℕ) {ρ M ε₀ η_uc : ℝ}
    (hη_uc_pos : 0 < η_uc) (hε₀ : 0 < ε₀) :
    ∃ L : ℕ, 1 ≤ L ∧ 1 / (L : ℝ) < η_uc ∧
      (ρ + 1) * (M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ)) ≤ ε₀ / 4 ∧
      ((k + 1 : ℕ) : ℝ) * (2 * M ^ 2 * (k : ℝ) / (L : ℝ) + M ^ 2 * (k : ℝ) / (L : ℝ)) ≤ ε₀ / 2 := by
  have ht0 : Filter.Tendsto (fun L : ℕ ↦ (1 : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  exact ((Filter.eventually_ge_atTop 1).and <|
    (ht0.eventually (gt_mem_nhds hη_uc_pos)).and <|
    (((ht0.const_mul ((ρ + 1) * M ^ 2 * ((k + 1 : ℕ) : ℝ))).congr fun L ↦ by ring).eventually
      (ge_mem_nhds (by simpa using (by positivity : (0 : ℝ) < ε₀ / 4)))).and <|
    (((ht0.const_mul (((k + 1 : ℕ) : ℝ) * (3 * M ^ 2 * (k : ℝ)))).congr fun L ↦ by push_cast; ring).eventually
      (ge_mem_nhds (by simpa using (by positivity : (0 : ℝ) < ε₀ / 2))))).exists

private lemma exists_criterion_D0 {k : ℕ} (h : Fin (k + 1) → ℕ) {ρ M ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ D₀ : ℕ, 6 ≤ D₀ ∧ Finset.univ.sup h ≤ D₀ ∧
      (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) ≤ 1 ∧
      (ρ + 1) * (M ^ 2 * (2 : ℝ) ^ (k + 1) * (2 * (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)))) ≤ ε₀ ∧
      ((k + 1 : ℕ) : ℝ) * (
        (2 : ℝ) ^ (4 * k + 2) * M ^ 2 * (2 * (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ))) +
        2 * (2 * ((k + 1 : ℕ) : ℝ) / (D₀ : ℝ) + 4 * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D₀ : ℝ)) *
          M ^ 2 * (2 : ℝ) ^ (2 * k + 2) +
        M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ))) +
        2 * M ^ 2 * (k : ℝ) * (2 : ℝ) ^ (k + 2) * (2 / (D₀ : ℝ))) ≤ ε₀ := by
  have hinvD : Filter.Tendsto (fun D₀ : ℕ ↦ (1 : ℝ) / (D₀ : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinvS : Filter.Tendsto (fun D₀ : ℕ ↦ (1 : ℝ) / Real.sqrt (D₀ : ℝ)) Filter.atTop (nhds 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact ((Filter.eventually_ge_atTop 6).and <|
    (Filter.eventually_ge_atTop (Finset.univ.sup h)).and <|
    (((hinvS.const_mul (2 * (((k + 1) * (k + 1) : ℕ) : ℝ))).congr fun _ ↦ by ring).eventually
      (ge_mem_nhds (by simp))).and <|
    (((hinvS.const_mul ((ρ + 1) * M ^ 2 * (2 : ℝ) ^ (k + 1) * 4 * (((k + 1) * (k + 1) : ℕ) : ℝ))).congr
      fun _ ↦ by ring).eventually (ge_mem_nhds (by simpa using hε₀))).and <|
    ((((hinvS.const_mul (((k + 1 : ℕ) : ℝ) *
        ((2 : ℝ) ^ (4 * k + 2) * M ^ 2 * 4 * (((k + 1) * (k + 1) : ℕ) : ℝ) +
         8 * ((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ (2 * k + 2)))).add
       (hinvD.const_mul (((k + 1 : ℕ) : ℝ) *
        (4 * ((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ (2 * k + 2) +
         2 * M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) + 2 * (k : ℝ)))))).congr
      fun _ ↦ by ring).eventually (ge_mem_nhds (by simpa using hε₀)))).exists

private lemma exists_criterion_eta (k : ℕ) {ρ I J ε₀ : ℝ}
    (hρ : 0 ≤ ρ) (hI_nn : 0 ≤ I) (hJ_nn : 0 ≤ J) (hε₀ : 0 < ε₀) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧
      (1 + η) ^ (k + 1) ≤ 2 ∧
      (1 + η) ^ (k + 1) - 1 ≤ ε₀ / ((ρ + 1) * (I + 1)) ∧
      1 - (1 - η) ^ (k + 2) ≤ ε₀ / (J + 1) := by
  have h1 : Filter.Tendsto (fun η : ℝ ↦ (1 + η) ^ (k + 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (Continuous.tendsto (f := fun η : ℝ ↦ (1 + η) ^ (k + 1)) (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h2 : Filter.Tendsto (fun η : ℝ ↦ 1 - (1 - η) ^ (k + 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (Continuous.tendsto (f := fun η : ℝ ↦ 1 - (1 - η) ^ (k + 2)) (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h1' : Filter.Tendsto (fun η : ℝ ↦ (1 + η) ^ (k + 1) - 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using h1.sub_const 1
  have hev := ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and <|
    (h1.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))).and <|
    (h1'.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε₀ / ((ρ + 1) * (I + 1))))).and <|
    (h2.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε₀ / (J + 1))))
  obtain ⟨η, ⟨h1, h2, h3, h4⟩, hp⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨η, hp, h1, h2, h3, h4⟩

/-- **Maynard–Tao Sieve Criterion (weaker constant `4ρ/θ` variant)**: under an explicit
level-of-distribution hypothesis `θ ∈ (0, 1)`, `0 ≤ ρ`, and a test function `F` continuous on
`standardSimplex (k + 1)` with `0 < standardSimplexEnergy (k + 1) F` (hence satisfying
`IsAdmissibleSimplexTest (k + 1) 1 F` via `isAdmissibleSimplexTest_of_continuousOn`) and
`4 * ρ / θ < totalStandardMarginalEnergy F / standardSimplexEnergy (k + 1) F`, every injective
admissible `(k + 1)`-tuple `h` contains at least `⌊ρ⌋₊ + 1` primes at arbitrarily large shifts `n`.

This is a weaker constant variant than Maynard's sharp `2ρ/θ` threshold (Maynard 2015,
*Small gaps between primes*, Proposition 4.2), arising from the explicit dyadic Chebyshev
bounds in `chebyshev_primes_Ioc_bounds` instead of the Prime Number Theorem; it suffices for
qualitative bounded gaps (`exists_bounded_prime_gaps_of_levelOfDistribution`), whereas quantitative
`H_1`-type records require the sharp constant `2ρ/θ`. -/
theorem maynard_tao_criterion_of_levelOfDistribution {k : ℕ} {h : Fin (k + 1) → ℕ}
    (hh_inj : Function.Injective h) (hadm : IsAdmissibleTuple h)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hdist : HasLevelOfDistribution θ)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    {F : (Fin (k + 1) → ℝ) → ℝ} (hF_cont : ContinuousOn F (standardSimplex (k + 1)))
    (hF_pos : 0 < standardSimplexEnergy (k + 1) F)
    (hratio : 4 * ρ / θ < totalStandardMarginalEnergy F / standardSimplexEnergy (k + 1) F) :
    ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      ⌊ρ⌋₊ + 1 ≤ (Finset.univ.filter fun m : Fin (k + 1) ↦ (n + h m).Prime).card := by
  -- Step 1: Replace F by G = |F| ≥ 0 (preserves I and can only increase J).
  let G : (Fin (k + 1) → ℝ) → ℝ := fun t ↦ |F t|
  have hG_cont : ContinuousOn G (standardSimplex (k + 1)) := hF_cont.abs
  have hG_nn : ∀ t, 0 ≤ G t := fun t ↦ abs_nonneg _
  have hI_eq : standardSimplexEnergy (k + 1) G = standardSimplexEnergy (k + 1) F := by
    unfold standardSimplexEnergy simplexEnergy; congr 1; ext t; dsimp [G]; exact sq_abs (F t)
  have hI_pos : 0 < standardSimplexEnergy (k + 1) G := hI_eq.symm ▸ hF_pos
  have hJ_ge : totalStandardMarginalEnergy F ≤ totalStandardMarginalEnergy G := by
    unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy
    refine Finset.sum_le_sum fun m _ ↦ ?_
    change standardMarginalEnergy m F ≤ standardMarginalEnergy m G
    rw [standardMarginalEnergy_eq, standardMarginalEnergy_eq]
    refine MeasureTheory.setIntegral_mono_on
      (((continuousOn_marginalFiberIntegral hF_cont m).pow 2).integrableOn_compact (isCompact_standardSimplex k))
      (((continuousOn_marginalFiberIntegral hG_cont m).pow 2).integrableOn_compact (isCompact_standardSimplex k))
      (measurableSet_standardSimplex k) fun t ht ↦ ?_
    have hle_abs : |marginalFiberIntegral 1 m F t| ≤ marginalFiberIntegral 1 m G t := by
      rw [marginalFiberIntegral_one_eq_setIntegral_Icc m F ht,
        marginalFiberIntegral_one_eq_setIntegral_Icc m G ht]
      exact MeasureTheory.abs_integral_le_integral_abs
        (f := fun s : ℝ ↦ F (m.insertNth s t))
    exact (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hle_abs)).mpr hle_abs |>
      fun hsq ↦ by rwa [sq_abs] at hsq
  let I : ℝ := standardSimplexEnergy (k + 1) G
  let J : ℝ := totalStandardMarginalEnergy G
  have hI_nn : 0 ≤ I := hI_pos.le
  have hJ_nn : 0 ≤ J := by
    dsimp only [J]
    unfold totalStandardMarginalEnergy totalTruncatedMarginalEnergy
    refine Finset.sum_nonneg fun m _ ↦ ?_
    change 0 ≤ standardMarginalEnergy m G
    rw [standardMarginalEnergy_eq]
    exact MeasureTheory.setIntegral_nonneg (measurableSet_standardSimplex k) fun _ _ ↦ sq_nonneg _
  have hgap : 0 < (θ / 4) * J - ρ * I := by
    have h1 : 4 * ρ / θ < J / I :=
      hratio.trans_le (by rw [← hI_eq]; exact div_le_div_of_nonneg_right hJ_ge hI_pos.le)
    have h2 : 4 * ρ / θ * I < J := (lt_div_iff₀ hI_pos).mp h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hθ0] at h2
    linarith
  let ε₀ : ℝ := ((θ / 4) * J - ρ * I) / 12
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; linarith
  -- Bound G on the compact simplex.
  obtain ⟨M, hM_bound⟩ := (isCompact_standardSimplex (k + 1)).exists_bound_of_continuousOn hG_cont
  have h0_mem : (0 : Fin (k + 1) → ℝ) ∈ standardSimplex (k + 1) := by simp [standardSimplex, dilatedSimplex]
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM_bound 0 h0_mem)
  have hG_le : ∀ t ∈ standardSimplex (k + 1), G t ≤ M := fun t ht ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hG_nn t)] using hM_bound t ht
  have hfib_le : ∀ (m : Fin (k + 1)) (t : Fin k → ℝ), t ∈ standardSimplex k →
      0 ≤ marginalFiberIntegral 1 m G t ∧ marginalFiberIntegral 1 m G t ≤ M := fun m t ht ↦ by
    rw [marginalFiberIntegral_one_eq_setIntegral_Icc m G ht]
    refine ⟨MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦ hG_nn _, ?_⟩
    calc ∫ s in Set.Icc (0 : ℝ) (1 - ∑ j : Fin k, t j), G (m.insertNth s t)
        ≤ ∫ _s in Set.Icc (0 : ℝ) (1 - ∑ j, t j), M := by
          refine MeasureTheory.setIntegral_mono_on ?_
            (MeasureTheory.integrableOn_const (hs := measure_Icc_lt_top.ne))
            measurableSet_Icc fun s hs ↦ hG_le _ ((insertNth_mem_standardSimplex_iff m s t).mpr ⟨ht, hs⟩)
          have hmap : Continuous (fun s : ℝ ↦ m.insertNth (α := fun _ ↦ ℝ) s t) := continuous_insertNth_left m t
          exact (hG_cont.comp hmap.continuousOn fun s hs ↦
            (insertNth_mem_standardSimplex_iff m s t).mpr ⟨ht, hs⟩).integrableOn_compact isCompact_Icc
      _ = M * (1 - ∑ j, t j) := by
          rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (by linarith [ht.2]), smul_eq_mul, mul_comm]
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left (by linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ ht.1 j]) hM_nn
      _ = M := mul_one M
  -- Uniform continuity of G on Δ_{k+1}.
  have huc : UniformContinuousOn G (standardSimplex (k + 1)) :=
    (isCompact_standardSimplex (k + 1)).uniformContinuousOn_of_continuous hG_cont
  -- Step 2: Choose δ > 0 and L ≥ 1.
  let δ : ℝ := min 1 (ε₀ / (16 * (ρ + 1 + (k + 1 : ℝ)) * (M + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_frac : δ ≤ ε₀ / (16 * (ρ + 1 + (k + 1 : ℝ)) * (M + 1)) := min_le_right _ _
  obtain ⟨η_uc, hη_uc_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ_pos
  obtain ⟨L, hL1, hL_uc, hL_s1, hL_s2⟩ := exists_criterion_L k (ρ := ρ) (M := M) hη_uc_pos hε₀
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hδ_s1 : (ρ + 1) * (2 * M * δ + δ ^ 2) ≤ ε₀ / 4 := by
    have h1 : 2 * M * δ + δ ^ 2 ≤ 2 * (M + 1) * δ := by nlinarith only [hδ_pos, hδ_le1]
    have h2 : (ρ + 1) * (2 * (M + 1) * δ) ≤
        (ρ + 1 + (k + 1 : ℝ)) * (2 * (M + 1) * (ε₀ / (16 * (ρ + 1 + (k + 1 : ℝ)) * (M + 1)))) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hδ_frac (by positivity))
        (by positivity) (by positivity)
    have h3 : (ρ + 1 + (k + 1 : ℝ)) * (2 * (M + 1) * (ε₀ / (16 * (ρ + 1 + (k + 1 : ℝ)) * (M + 1)))) =
        ε₀ / 8 := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ρ + 1)]
  have hδ_s2 : ((k + 1 : ℕ) : ℝ) * (4 * M * δ) ≤ ε₀ / 2 := by
    have h1 : ((k + 1 : ℕ) : ℝ) * (4 * M * δ) ≤
        (ρ + 1 + (k + 1 : ℝ)) * (4 * (M + 1) * (ε₀ / (16 * (ρ + 1 + (k + 1 : ℝ)) * (M + 1)))) :=
      mul_le_mul (by push_cast; linarith)
        (mul_le_mul (by linarith) hδ_frac hδ_pos.le (by positivity))
        (by positivity) (by positivity)
    have h2 : (ρ + 1 + (k + 1 : ℝ)) * (4 * (M + 1) * (ε₀ / (16 * (ρ + 1 + (k + 1 : ℝ)) * (M + 1)))) =
        ε₀ / 4 := by field_simp; ring
    linarith
  -- Step 3: Choose D₀ ≥ max 6 (univ.sup h) large enough (independent of W and N).
  obtain ⟨D₀, hD6, hD_sup, hsmall2, hD_s1, hD_s2⟩ := exists_criterion_D0 h (ρ := ρ) (M := M) hε₀
  have hsmall1 : ((k + 1 : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) ≤ 1 := by
    have hle : ((k + 1 : ℕ) : ℝ) ≤ (((k + 1) * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_self (k + 1)
    exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans hsmall2
  have hh_le : ∀ i : Fin (k + 1), h i ≤ D₀ := fun i ↦
    (Finset.le_sup (Finset.mem_univ i)).trans hD_sup
  -- Step 4: Choose η ∈ (0, 1/2] small enough.
  obtain ⟨η, hη_pos, hη_le_half, hη_pow2, hη_up, hη_lo⟩ := exists_criterion_eta k hρ hI_nn hJ_nn hε₀
  -- Step 5: Fix W, v₀, Mertens constant C_W, and level-of-distribution constants C_m.
  let W : ℕ := primorial D₀
  have hW_pos : 0 < W := primorial_pos D₀
  have hW_ge1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW_pos
  have hphiW_pos : (0 : ℝ) < (Nat.totient W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW_pos
  obtain ⟨v₀, hv₀⟩ := exists_residue_coprime_primorial (D₀ := D₀) hadm
  obtain ⟨C_W, hCW_pos, hCW⟩ := abs_sum_sqfree_inv_totient_sub_le W hW_pos
  have hCm_ex : ∀ m : Fin (k + 1), ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N →
      ∀ (y : (Fin (k + 1) → ℕ) → ℝ),
        let R := Real.sqrt ((N : ℝ) ^ θ / (W : ℝ))
        (∀ r ∈ maynardSupportFinset (k + 1) R W, |y r| ≤ M) →
        |maynardS2m h R W v₀ (maynardLambda (k + 1) R W y) N m -
          maynardS2mMain (k + 1) R W N (maynardLambda (k + 1) R W y) m| ≤
          C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
    fun m ↦ abs_maynardS2m_sub_main_of_levelOfDistribution hh_inj hh_le hv₀ hθ0 hθ1 hdist hM_nn m
  choose C_m hCm_pos hCm using hCm_ex
  let C_tot : ℝ := ∑ m : Fin (k + 1), C_m m
  -- Step 6: Choose N sufficiently large.
  intro N₀
  let Rof : ℕ → ℝ := fun N ↦ Real.sqrt ((N : ℝ) ^ θ / (W : ℝ))
  let γof : ℕ → ℝ := fun N ↦ (Nat.totient W : ℝ) / (W : ℝ) * Real.log (Rof N)
  have hR_atTop : Filter.Tendsto Rof Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp
      (Filter.Tendsto.atTop_div_const (by positivity : (0 : ℝ) < (W : ℝ))
        ((tendsto_rpow_atTop hθ0).comp tendsto_natCast_atTop_atTop))
  have hγ_atTop : Filter.Tendsto γof Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) (Real.tendsto_log_atTop.comp hR_atTop)
  have hlog_atTop : Filter.Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpolylog_0 := tendsto_polylog_rpow_zero (8 * (k + 1)) (by omega) hθ1
  have hN_ev : ∀ᶠ N : ℕ in Filter.atTop,
      N₀ ≤ N ∧ 15500 ≤ N ∧ 1 < Rof N ∧ 1 ≤ γof N ∧
      2 * C_W * (L : ℝ) / γof N ≤ η ∧
      Real.log (W : ℝ) / (4 * Real.log (N : ℝ)) * (J + 1) ≤ ε₀ ∧
      (ρ + 1) * (((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k / γof N) ≤ ε₀ ∧
      (ρ + 1) * (M ^ 2 * (1 + Real.log (N : ℝ)) ^ (8 * (k + 1)) * (N : ℝ) ^ (θ - 1)) ≤ ε₀ ∧
      C_tot * (W : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ ε₀ := by
    have hinvγ : Filter.Tendsto (fun N ↦ (1 : ℝ) / γof N) Filter.atTop (nhds 0) := by
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hγ_atTop
    have hinvL : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.log (N : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp hlog_atTop).congr fun N ↦ (one_div (Real.log (N : ℝ))).symm
    refine (Filter.eventually_ge_atTop N₀).and <|
      (Filter.eventually_ge_atTop 15500).and <|
      (hR_atTop.eventually_gt_atTop 1).and <|
      (hγ_atTop.eventually_ge_atTop 1).and <|
      (((hinvγ.const_mul (2 * C_W * (L : ℝ))).congr fun _ ↦ by ring).eventually
        (ge_mem_nhds (by simpa using hη_pos))).and <|
      (((hinvL.const_mul (Real.log (W : ℝ) / 4 * (J + 1))).congr fun _ ↦ by ring).eventually
        (ge_mem_nhds (by simpa using hε₀))).and <|
      (((hinvγ.const_mul ((ρ + 1) * ((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k)).congr fun _ ↦ by ring).eventually
        (ge_mem_nhds (by simpa using hε₀))).and <|
      (((hpolylog_0.const_mul ((ρ + 1) * M ^ 2)).congr fun _ ↦ by ring).eventually
        (ge_mem_nhds (by simpa using hε₀))).and <|
      (((hinvL.pow 2 |>.const_mul (C_tot * (W : ℝ))).congr fun _ ↦ by ring).eventually
        (ge_mem_nhds (by simpa using hε₀)))
  obtain ⟨N, hNN₀, hN15500, hR1, hγ1, hηN_le, hlogW_le, hbdy_le, hS1err_le, hS2err_le⟩ := hN_ev.exists
  let R : ℝ := Rof N
  let γ : ℝ := γof N
  let S := maynardSupportFinset (k + 1) R W
  let T := (Finset.Icc 1 ⌊R⌋₊).filter fun r ↦ Squarefree r ∧ r.Coprime W
  let Sφ : ℝ := ∑ r ∈ T, (Nat.totient r : ℝ)⁻¹
  let Λ : ℝ := (N : ℝ) / (W : ℝ) * γ ^ (k + 1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR1
  have hγ_pos : 0 < γ := by linarith
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
  have hR_sq : R ^ 2 = (N : ℝ) ^ θ / (W : ℝ) := Real.sq_sqrt (by positivity)
  have hlogR_le : Real.log R ≤ (θ / 2) * Real.log (N : ℝ) := by
    have h1 : Real.log (R ^ 2) = 2 * Real.log R := Real.log_pow R 2
    have h2 : Real.log ((N : ℝ) ^ θ / (W : ℝ)) ≤ θ * Real.log (N : ℝ) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hN_pos]
      linarith [Real.log_nonneg hW_ge1]
    linarith [hR_sq ▸ h2]
  have hlogR_eq : Real.log R = (θ / 2) * Real.log (N : ℝ) - Real.log (W : ℝ) / 2 := by
    have h1 : Real.log (R ^ 2) = 2 * Real.log R := Real.log_pow R 2
    have h2 : Real.log ((N : ℝ) ^ θ / (W : ℝ)) = θ * Real.log (N : ℝ) - Real.log (W : ℝ) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_rpow hN_pos]
    linarith [hR_sq ▸ h2]
  -- Bounds on Sφ and sliceSet sums.
  have hSφ_le_2γ : Sφ ≤ 2 * γ := by
    have h1 := hCW R hR1.le
    have h2 : C_W ≤ η * γ / (2 * (L : ℝ)) := by
      have hmul : 2 * C_W * (L : ℝ) ≤ η * γ := (div_le_iff₀ hγ_pos).mp hηN_le
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h3 : C_W ≤ γ := by
      have hL1R : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      have hη1 : η ≤ 1 := by linarith
      have : η * γ / (2 * (L : ℝ)) ≤ γ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hL1R, hη1, hγ_pos]
      exact h2.trans this
    have h1_hi : Sφ - γ ≤ C_W := (abs_le.mp h1).2
    linarith
  have hSφ_nn : 0 ≤ Sφ := Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)
  have hslice_lo : ∀ j : Fin L, (1 - η) * (γ / (L : ℝ)) ≤ ∑ r ∈ sliceSet W R L j, (Nat.totient r : ℝ)⁻¹ :=
    fun j ↦ by
      have h1 := (abs_le.mp (abs_sum_inv_totient_sliceSet_sub_le hR1 hL1 hCW j)).1
      have h2 : 2 * C_W ≤ η * (γ / (L : ℝ)) := by
        have hmul : 2 * C_W * (L : ℝ) ≤ η * γ := (div_le_iff₀ hγ_pos).mp hηN_le
        rw [mul_div_assoc', le_div_iff₀ hL_pos]; linarith
      linarith
  have hslice_hi : ∀ j : Fin L, ∑ r ∈ sliceSet W R L j, (Nat.totient r : ℝ)⁻¹ ≤ (1 + η) * (γ / (L : ℝ)) :=
    fun j ↦ by
      have h1 := (abs_le.mp (abs_sum_inv_totient_sliceSet_sub_le hR1 hL1 hCW j)).2
      have h2 : 2 * C_W ≤ η * (γ / (L : ℝ)) := by
        have hmul : 2 * C_W * (L : ℝ) ≤ η * γ := (div_le_iff₀ hγ_pos).mp hηN_le
        rw [mul_div_assoc', le_div_iff₀ hL_pos]; linarith
      linarith
  -- Chebyshev prime count bounds.
  obtain ⟨hpi_lo, hpi_hi⟩ := chebyshev_primes_Ioc_bounds hN15500
  let πN : ℝ := (((Finset.Ioc N (2 * N)).filter Nat.Prime).card : ℝ)
  have hratio_hi : πN * Real.log R / (N : ℝ) ≤ 1 := by
    calc πN * Real.log R / (N : ℝ)
        ≤ (2 * (N : ℝ) / Real.log (N : ℝ)) * ((θ / 2) * Real.log (N : ℝ)) / (N : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hpi_hi hlogR_le hlogR_pos.le (by positivity)) hN_pos.le
      _ = θ := by field_simp [hlogN_pos.ne', hN_pos.ne']
      _ ≤ 1 := hθ1.le
  have hratio_lo : θ / 4 - Real.log (W : ℝ) / (4 * Real.log (N : ℝ)) ≤ πN * Real.log R / (N : ℝ) := by
    calc θ / 4 - Real.log (W : ℝ) / (4 * Real.log (N : ℝ))
        = ((N : ℝ) / (2 * Real.log (N : ℝ))) *
            ((θ / 2) * Real.log (N : ℝ) - Real.log (W : ℝ) / 2) / (N : ℝ) := by
          field_simp [hlogN_pos.ne', hN_pos.ne']; ring
      _ = ((N : ℝ) / (2 * Real.log (N : ℝ))) * Real.log R / (N : ℝ) := by rw [← hlogR_eq]
      _ ≤ πN * Real.log R / (N : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_lo hlogR_pos.le) hN_pos.le
  have hpref_eq : πN / (Nat.totient W : ℝ) * γ ^ (k + 2) = Λ * (πN * Real.log R / (N : ℝ)) := by
    dsimp [Λ, γ, γof, R, Rof]
    rw [pow_succ _ (k + 1)]
    have hW_ne : (W : ℝ) ≠ 0 := by exact_mod_cast hW_pos.ne'
    field_simp [hphiW_pos.ne', hW_ne, hN_pos.ne']
  -- Define discrete test weights y.
  let pt : (Fin (k + 1) → ℕ) → (Fin (k + 1) → ℝ) := fun r i ↦ Real.log (r i : ℝ) / Real.log R
  let y : (Fin (k + 1) → ℕ) → ℝ := fun r ↦ G (pt r)
  have hpt_mem : ∀ r ∈ S, pt r ∈ standardSimplex (k + 1) := fun r hr ↦ by
    rcases mem_maynardSupportFinset_iff.mp hr with ⟨h1, hle, _, _⟩
    refine ⟨fun i ↦ div_nonneg (Real.log_nonneg (by exact_mod_cast h1 i)) hlogR_pos.le, ?_⟩
    rw [← Finset.sum_div, div_le_one hlogR_pos]
    rw [← Real.log_prod fun i _ ↦ by exact_mod_cast (Nat.pos_iff_ne_zero.mp (h1 i))]
    have hprod_le : (∏ i : Fin (k + 1), (r i : ℝ)) ≤ R := by
      rw [← Nat.cast_prod]
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))
    exact Real.log_le_log (Finset.prod_pos fun i _ ↦ by exact_mod_cast h1 i) hprod_le
  have hy_bound : ∀ r ∈ S, |y r| ≤ M := fun r hr ↦ by
    dsimp [y]; rw [abs_of_nonneg (hG_nn _)]; exact hG_le _ (hpt_mem r hr)
  let lam := maynardLambda (k + 1) R W y
  -- Step 7: Upper bound on S₁ / Λ.
  have hS1_main_err : |maynardS1 h R W v₀ lam N - maynardS1Main (k + 1) R W N lam| ≤
      Λ * (M ^ 2 * (1 + Real.log (N : ℝ)) ^ (8 * (k + 1)) * (N : ℝ) ^ (θ - 1)) := by
    have h1 := abs_maynardS1_sub_main_le (R := R) (v₀ := v₀) (D₀ := D₀) lam N hh_inj hh_le
    have h2 := sum_abs_maynardLambda_le hR1.le y hM_nn hy_bound
    have hR_le_N : R ≤ (N : ℝ) := by
      have : R ^ 2 ≤ (N : ℝ) ^ 2 := by
        rw [hR_sq]
        calc (N : ℝ) ^ θ / (W : ℝ) ≤ (N : ℝ) ^ θ := div_le_self (by positivity) hW_ge1
          _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) hθ1.le
          _ = (N : ℝ) := Real.rpow_one _
          _ ≤ (N : ℝ) ^ 2 := by nlinarith only [hN_pos, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (show 1 ≤ N by omega)]
      nlinarith only [this, show 0 ≤ R by linarith, hN_pos]
    have hlogR_leN : 1 + Real.log R ≤ 1 + Real.log (N : ℝ) := by
      linarith [Real.log_le_log (by linarith) hR_le_N]
    calc |maynardS1 h R W v₀ lam N - maynardS1Main (k + 1) R W N lam|
        ≤ (∑ d ∈ S, |lam d|) ^ 2 := h1
      _ ≤ (M * (1 + Real.log R) ^ (4 * (k + 1)) * R) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) h2 2
      _ = M ^ 2 * (1 + Real.log R) ^ (8 * (k + 1)) * R ^ 2 := by
          rw [mul_pow, mul_pow, ← pow_mul, show 4 * (k + 1) * 2 = 8 * (k + 1) by omega]
      _ ≤ M ^ 2 * (1 + Real.log (N : ℝ)) ^ (8 * (k + 1)) * ((N : ℝ) ^ θ / (W : ℝ)) := by
          rw [hR_sq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith) hlogR_leN _) (sq_nonneg M)) (by positivity)
      _ = (N : ℝ) / (W : ℝ) * (M ^ 2 * (1 + Real.log (N : ℝ)) ^ (8 * (k + 1)) * (N : ℝ) ^ (θ - 1)) := by
          rw [show (N : ℝ) ^ θ = (N : ℝ) * (N : ℝ) ^ (θ - 1) by
            rw [← Real.rpow_one_add' hN_pos.le (by linarith)]; ring_nf]
          ring
      _ ≤ Λ * (M ^ 2 * (1 + Real.log (N : ℝ)) ^ (8 * (k + 1)) * (N : ℝ) ^ (θ - 1)) := by
          have hγk : (1 : ℝ) ≤ γ ^ (k + 1) := one_le_pow₀ hγ1
          exact mul_le_mul_of_nonneg_right
            (by dsimp [Λ]; nlinarith only [hγk, div_nonneg hN_pos.le (Nat.cast_nonneg W)])
            (by positivity)
  have hS1_diag_err : |maynardS1Main (k + 1) R W N lam - maynardS1Diag (k + 1) R W N y| ≤
      Λ * (M ^ 2 * (2 : ℝ) ^ (k + 1) * (2 * (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)))) := by
    have h1 := abs_maynardS1Main_sub_diag_le hD6 y hM_nn hy_bound (by simpa [Nat.cast_mul] using hsmall2) N
    refine h1.trans ?_
    have hpow : Sφ ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * γ ^ (k + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hSφ_nn hSφ_le_2γ _
    calc (N : ℝ) / (W : ℝ) * M ^ 2 * Sφ ^ (k + 1) * _
        ≤ (N : ℝ) / (W : ℝ) * M ^ 2 * ((2 : ℝ) ^ (k + 1) * γ ^ (k + 1)) * _ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow
              (mul_nonneg (div_nonneg hN_pos.le (Nat.cast_nonneg W)) (sq_nonneg M)))
            (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
              (div_nonneg (by norm_num) (Real.sqrt_nonneg _)))
      _ = _ := by dsimp [Λ]; ring
  have hS1_diag_hi : maynardS1Diag (k + 1) R W N y ≤
      Λ * ((1 + η) ^ (k + 1) * (I + 2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ)) +
        ((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k / γ) := by
    rw [maynardS1Diag]
    have hcore := maynardS1Diag_riemann_upper hL1 hR1 hγ_pos hη_pos hM_nn hδ_pos hη_uc_pos hL_uc
      hG_cont hG_nn hG_le hη_uc hSφ_le_2γ hslice_hi
    calc (N : ℝ) / (W : ℝ) * ∑ r ∈ S, (y r) ^ 2 / ∏ i : Fin (k + 1), (Nat.totient (r i) : ℝ)
        ≤ (N : ℝ) / (W : ℝ) * (γ ^ (k + 1) * ((1 + η) ^ (k + 1) * (I + 2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ)) +
            ((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k / γ)) :=
          mul_le_mul_of_nonneg_left hcore (div_nonneg hN_pos.le (Nat.cast_nonneg W))
      _ = (N : ℝ) / (W : ℝ) * γ ^ (k + 1) * ((1 + η) ^ (k + 1) * (I + 2 * M * δ + δ ^ 2 + M ^ 2 * ((k + 1 : ℕ) : ℝ) / (L : ℝ)) +
          ((k + 1 : ℕ) : ℝ) * M ^ 2 * (2 : ℝ) ^ k / γ) := (mul_assoc _ _ _).symm
      _ = _ := rfl
  have hS1_ub : ρ * maynardS1 h R W v₀ lam N ≤ Λ * (ρ * I + 5 * ε₀) :=
    criterion_s1_ub hρ hΛ_pos hI_nn hε₀ hM_nn hδ_pos hL_pos hγ_pos (by omega)
      (by linarith only [hη_up]) hη_pow2 hδ_s1 hL_s1 hbdy_le hD_s1 hS1err_le hS1_main_err hS1_diag_err hS1_diag_hi
  -- Step 8: Lower bound on S₂^{(m)} / Λ for each m.
  have hS2m_lb : ∀ m : Fin (k + 1),
      Λ * ((θ / 4) * standardMarginalEnergy m G -
        Real.log (W : ℝ) / (4 * Real.log (N : ℝ)) * standardMarginalEnergy m G -
        (1 - (1 - η) ^ (k + 2)) * standardMarginalEnergy m G -
        (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ)) -
        ((2 : ℝ) ^ (4 * k + 2) * M ^ 2 * (2 * (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ))) +
         2 * (2 * ((k + 1 : ℕ) : ℝ) / (D₀ : ℝ) + 4 * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D₀ : ℝ)) *
           M ^ 2 * (2 : ℝ) ^ (2 * k + 2) +
         M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ))) +
         2 * M ^ 2 * (k : ℝ) * (2 : ℝ) ^ (k + 2) * (2 / (D₀ : ℝ))) -
        C_m m * (W : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤
      maynardS2m h R W v₀ lam N m := fun m ↦ by
    have hJm_nn : 0 ≤ standardMarginalEnergy m G := by
      rw [standardMarginalEnergy_eq]
      exact MeasureTheory.setIntegral_nonneg (measurableSet_standardSimplex k) fun _ _ ↦ sq_nonneg _
    have h1 := hCm m N (by omega) y hy_bound
    have h2 : |maynardS2mMain (k + 1) R W N lam m - maynardS2mDiag (k + 1) R W N y m| ≤
        πN / (Nat.totient W : ℝ) * ((2 : ℝ) ^ k * M * Sφ) ^ 2 * (2 * Sφ) ^ k *
          (2 * (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ))) := by
      simpa only [Nat.add_sub_cancel] using
        abs_maynardS2mMain_sub_diag_le hD6 y hM_nn hy_bound (by simpa [Nat.cast_mul] using hsmall2) N m
    have h3 := maynardS2mDiag_lower_bound hD6 y hM_nn hy_bound hsmall1 N m
    let Em : Finset (Fin (k + 1)) := Finset.univ.erase m
    have herr_lod : C_m m * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤
        Λ * (C_m m * (W : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
      have hγk : (1 : ℝ) ≤ γ ^ (k + 1) := one_le_pow₀ hγ1
      have hN_W : (N : ℝ) / (W : ℝ) ≤ Λ := by dsimp [Λ]; nlinarith only [hγk, div_nonneg hN_pos.le (Nat.cast_nonneg W)]
      calc C_m m * (N : ℝ) / (Real.log (N : ℝ)) ^ 2
          = (N : ℝ) / (W : ℝ) * (C_m m * (W : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
            field_simp [show (W : ℝ) ≠ 0 by exact_mod_cast hW_pos.ne']
        _ ≤ Λ * (C_m m * (W : ℝ) / (Real.log (N : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hN_W (div_nonneg (mul_nonneg (hCm_pos m).le (Nat.cast_nonneg W)) (sq_nonneg _))
    have hπW : 0 ≤ πN / (Nat.totient W : ℝ) := div_nonneg (Nat.cast_nonneg _) hphiW_pos.le
    have herr_main_diag := criterion_s2m_err_main (k := k) (M := M) hπW hSφ_nn hSφ_le_2γ hΛ_pos
      (show 0 ≤ 2 * (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ)) from
        mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (div_nonneg (by norm_num) (Real.sqrt_nonneg _)))
      hpref_eq hratio_hi
    let εD : ℝ := 2 * ((k + 1 : ℕ) : ℝ) / (D₀ : ℝ) + 4 * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D₀ : ℝ)
    have hεD_nn : 0 ≤ εD := add_nonneg
      (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg (k + 1))) (Nat.cast_nonneg D₀))
      (div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg (k + 1))) (Real.sqrt_nonneg (D₀ : ℝ)))
    have herr_eps := criterion_s2m_err_eps (k := k) (M := M) (εD := εD) hπW hSφ_nn hSφ_le_2γ hΛ_pos
      hεD_nn hpref_eq hratio_hi
    -- Main quadratic fiber sum lower bound.
    have hfib_sum_lb :
        γ ^ (k + 2) * ((1 - η) ^ (k + 2) *
          (standardMarginalEnergy m G - (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ))) -
          M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ))) -
          2 * M ^ 2 * (k : ℝ) * (2 : ℝ) ^ (k + 2) * (2 / (D₀ : ℝ))) ≤
        ∑ r ∈ S.filter (fun r ↦ r m = 1),
          (∑ t ∈ S, if (∀ i ∈ Em, t i = r i) then y t / (Nat.totient (t m) : ℝ) else 0) ^ 2 /
          ∏ i ∈ Em, (Nat.totient (r i) : ℝ) :=
      maynardS2mDiag_riemann_lower m hL1 hD6 hR1 hγ_pos hη_pos hη_le_half hM_nn hδ_pos hη_uc_pos hL_uc
        hG_cont hG_nn hG_le (hfib_le m) hη_uc hSφ_le_2γ hslice_lo
    have hdiag_lb :
        Λ * ((πN * Real.log R / (N : ℝ)) * ((1 - η) ^ (k + 2) *
          (standardMarginalEnergy m G - (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ))) -
          M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ))) -
          2 * M ^ 2 * (k : ℝ) * (2 : ℝ) ^ (k + 2) * (2 / (D₀ : ℝ))) -
          2 * εD * M ^ 2 * (2 : ℝ) ^ (2 * k + 2)) ≤
        maynardS2mDiag (k + 1) R W N y m := by
      have h1' : πN / (Nat.totient W : ℝ) *
          (γ ^ (k + 2) * ((1 - η) ^ (k + 2) *
            (standardMarginalEnergy m G - (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ))) -
            M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ))) -
            2 * M ^ 2 * (k : ℝ) * (2 : ℝ) ^ (k + 2) * (2 / (D₀ : ℝ)))) -
          Λ * (2 * εD * M ^ 2 * (2 : ℝ) ^ (2 * k + 2)) ≤
          maynardS2mDiag (k + 1) R W N y m := by
        have hstep := mul_le_mul_of_nonneg_left hfib_sum_lb hπW
        have h3' := h3
        change πN / (Nat.totient W : ℝ) *
            ((∑ r ∈ S.filter (fun r ↦ r m = 1),
              (∑ t ∈ S, if ∀ i ∈ Em, t i = r i then y t / (Nat.totient (t m) : ℝ) else 0) ^ 2 /
                ∏ i ∈ Em, (Nat.totient (r i) : ℝ)) -
              2 * εD * M ^ 2 * Sφ ^ 2 * (2 * Sφ) ^ k) ≤
          maynardS2mDiag (k + 1) R W N y m at h3'
        rw [mul_sub] at h3'
        linarith only [hstep, h3', herr_eps]
      calc _ = (πN / (Nat.totient W : ℝ) * γ ^ (k + 2)) *
              ((1 - η) ^ (k + 2) *
                (standardMarginalEnergy m G - (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ))) -
                M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ))) -
                2 * M ^ 2 * (k : ℝ) * (2 : ℝ) ^ (k + 2) * (2 / (D₀ : ℝ))) -
              Λ * (2 * εD * M ^ 2 * (2 : ℝ) ^ (2 * k + 2)) := by rw [hpref_eq]; ring
        _ ≤ _ := by linarith only [h1']
    have hcoeff_lb := criterion_s2m_coeff_lb (k := k) (L := L) (D₀ := D₀)
      hη_pos hη_le_half hM_nn hδ_pos hL_pos hJm_nn (Nat.cast_nonneg _) hlogR_pos.le hN_pos.le hratio_lo hratio_hi
    have htri : maynardS2mDiag (k + 1) R W N y m -
        |maynardS2mMain (k + 1) R W N lam m - maynardS2mDiag (k + 1) R W N y m| -
        |maynardS2m h R W v₀ lam N m - maynardS2mMain (k + 1) R W N lam m| ≤
        maynardS2m h R W v₀ lam N m := by
      linarith only [neg_abs_le (maynardS2mMain (k + 1) R W N lam m - maynardS2mDiag (k + 1) R W N y m),
        neg_abs_le (maynardS2m h R W v₀ lam N m - maynardS2mMain (k + 1) R W N lam m)]
    have h2' := h2.trans herr_main_diag
    have h1' := h1.trans herr_lod
    have hcoef_mul := mul_le_mul_of_nonneg_left hcoeff_lb hΛ_pos.le
    dsimp only [εD] at hdiag_lb herr_eps
    linarith only [htri, hdiag_lb, h1', h2', hcoef_mul, herr_eps]
  -- Step 9: Sum over m, conclude S(N, ρ) > 0, apply pigeonhole criterion.
  have hS2_lb : Λ * ((θ / 4) * J - 5 * ε₀) ≤ maynardS2 h R W v₀ lam N := by
    rw [maynardS2]
    calc Λ * ((θ / 4) * J - 5 * ε₀)
        ≤ Λ * ((θ / 4) * J -
            Real.log (W : ℝ) / (4 * Real.log (N : ℝ)) * J -
            (1 - (1 - η) ^ (k + 2)) * J -
            ((k + 1 : ℕ) : ℝ) * (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ)) -
            ((k + 1 : ℕ) : ℝ) * (
              (2 : ℝ) ^ (4 * k + 2) * M ^ 2 * (2 * (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ))) +
              2 * (2 * ((k + 1 : ℕ) : ℝ) / (D₀ : ℝ) + 4 * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D₀ : ℝ)) *
                M ^ 2 * (2 : ℝ) ^ (2 * k + 2) +
              M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ))) +
              2 * M ^ 2 * (k : ℝ) * (2 : ℝ) ^ (k + 2) * (2 / (D₀ : ℝ))) -
            C_tot * (W : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hΛ_pos.le
          have hlogW' : Real.log (W : ℝ) / (4 * Real.log (N : ℝ)) * J ≤ ε₀ :=
            (mul_le_mul_of_nonneg_left (by linarith only [] : J ≤ J + 1) (div_nonneg (Real.log_nonneg hW_ge1) (mul_nonneg (by norm_num) hlogN_pos.le))).trans hlogW_le
          have hJ1 : 0 < J + 1 := by linarith only [hJ_nn]
          have hη' : (1 - (1 - η) ^ (k + 2)) * J ≤ ε₀ := by
            have ha := mul_le_mul_of_nonneg_right hη_lo hJ_nn
            have hfrac : ε₀ / (J + 1) * J ≤ ε₀ := by
              rw [div_mul_eq_mul_div, div_le_iff₀ hJ1]; nlinarith only [hε₀, hJ_nn]
            linarith only [ha, hfrac]
          have hδL' : ((k + 1 : ℕ) : ℝ) *
              (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ)) ≤ ε₀ := by
            have heq : ((k + 1 : ℕ) : ℝ) *
                (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ)) =
                ((k + 1 : ℕ) : ℝ) * (4 * M * δ) +
                ((k + 1 : ℕ) : ℝ) * (2 * M ^ 2 * (k : ℝ) / (L : ℝ) + M ^ 2 * (k : ℝ) / (L : ℝ)) := by ring
            linarith only [heq, hδ_s2, hL_s2]
          linarith only [hlogW', hη', hδL', hD_s2, hS2err_le]
      _ = ∑ m : Fin (k + 1), Λ * ((θ / 4) * standardMarginalEnergy m G -
            Real.log (W : ℝ) / (4 * Real.log (N : ℝ)) * standardMarginalEnergy m G -
            (1 - (1 - η) ^ (k + 2)) * standardMarginalEnergy m G -
            (2 * M * (2 * δ + M * (k : ℝ) / (L : ℝ)) + M ^ 2 * (k : ℝ) / (L : ℝ)) -
            ((2 : ℝ) ^ (4 * k + 2) * M ^ 2 * (2 * (((k + 1) * (k + 1) : ℕ) : ℝ) * (2 / Real.sqrt (D₀ : ℝ))) +
             2 * (2 * ((k + 1 : ℕ) : ℝ) / (D₀ : ℝ) + 4 * ((k + 1 : ℕ) : ℝ) / Real.sqrt (D₀ : ℝ)) *
               M ^ 2 * (2 : ℝ) ^ (2 * k + 2) +
             M ^ 2 * (2 : ℝ) ^ (k + 2) * (((k * k : ℕ) : ℝ) * (2 / (D₀ : ℝ))) +
             2 * M ^ 2 * (k : ℝ) * (2 : ℝ) ^ (k + 2) * (2 / (D₀ : ℝ))) -
            C_m m * (W : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
          rw [← Finset.mul_sum]; congr 1
          simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
            ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          rfl
      _ ≤ ∑ m : Fin (k + 1), maynardS2m h R W v₀ lam N m := Finset.sum_le_sum fun m _ ↦ hS2m_lb m
  have hsum_pos : 0 < maynardSum h R W v₀ lam N ρ := by
    rw [maynardSum]
    have : 0 < Λ * (2 * ε₀) := mul_pos hΛ_pos (by linarith only [hε₀])
    have hgap_eq : ((θ / 4) * J - 5 * ε₀) - (ρ * I + 5 * ε₀) = 2 * ε₀ := by dsimp [ε₀]; ring
    nlinarith only [hS2_lb, hS1_ub, hgap_eq, hΛ_pos, this]
  obtain ⟨n, hnI, _, hcard⟩ := exists_prime_tuple_count_ge_of_maynardSum_pos hρ hsum_pos
  exact ⟨n, hNN₀.trans (Finset.mem_Ioc.mp hnI).1.le, hcard⟩

/-- **Bounded Gaps Between Primes under Level of Distribution** (Maynard 2015 / Tao):
for every `m : ℕ` and any explicit level-of-distribution hypothesis `HasLevelOfDistribution θ`
with `θ ∈ (0, 1)`, there exists a uniform bound `H : ℕ` such that infinitely many intervals
`[n, n + H]` contain at least `m + 1` primes. -/
theorem exists_bounded_prime_gaps_of_levelOfDistribution
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hdist : HasLevelOfDistribution θ)
    (m : ℕ) :
    ∃ H : ℕ, ∀ N₀ : ℕ, ∃ n : ℕ, N₀ ≤ n ∧
      m + 1 ≤ ((Finset.Icc n (n + H)).filter Nat.Prime).card := by
  obtain ⟨k, F, _, hF_cont, hF_pos, hr⟩ :=
    exists_continuousOn_standardSimplex_ratio_gt_bound (4 * (m : ℝ) / θ)
  obtain ⟨h, hh_inj, hadm⟩ := exists_isAdmissibleTuple (k + 1)
  let H : ℕ := Finset.univ.sup h
  refine ⟨H, fun N₀ ↦ ?_⟩
  obtain ⟨n, hn, hcard⟩ := maynard_tao_criterion_of_levelOfDistribution hh_inj hadm hθ0 hθ1 hdist
    (Nat.cast_nonneg m) hF_cont hF_pos hr N₀
  refine ⟨n, hn, ?_⟩
  rw [Nat.floor_natCast] at hcard
  have hinj : Set.InjOn (fun i : Fin (k + 1) ↦ n + h i)
      (Finset.univ.filter fun i : Fin (k + 1) ↦ (n + h i).Prime) :=
    fun _ _ _ _ heq ↦ hh_inj (Nat.add_left_cancel heq)
  have hmaps : ∀ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ (n + h i).Prime),
      n + h i ∈ (Finset.Icc n (n + H)).filter Nat.Prime := fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _,
      Nat.add_le_add_left (Finset.le_sup (Finset.mem_univ i)) n⟩, (Finset.mem_filter.mp hi).2⟩
  exact hcard.trans (Finset.card_le_card_of_injOn _ hmaps hinj)

end

end TruthMines.Core.NumberTheory.Sieve
