-- SPDX-License-Identifier: MIT
-- Adapted from ObuchiYuki/demorgan-probabilistic-degree (commit a461720da1) for TruthMines.Core.
-- Copyright (c) 2026 Yuki Obuchi. Released under the MIT license.
-- Distilled and adapted for Truth Mines with explicit Mathlib v4.35.0 imports.
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Ring-Universal Probabilistic Polynomials, Alphabet-Ball Interpolation, and Majority Amplification

Reusable pure-kernel machinery for probabilistic polynomials over arbitrary commutative rings:

* `ProbPoly R n`, `ProbPoly.degree`, `ProbPoly.errCount`, `ProbPoly.Computes`: uniform
  probabilistic polynomials over any commutative ring `R` computing Boolean functions
  `(Fin n → Bool) → Bool` via `{0, 1}` evaluation (`bit R`).
* `ballPoly`, `ballPoly_eval`, `ballPoly_totalDegree`: Möbius interpolation on weighted Hamming
  balls around centers `c : ∀ j, A j` in heterogeneous finite product alphabets.
* `hoeffding_one`, `hoeffding_count`: sub-Gaussian moment-generating-function counting Hoeffding
  bound on finite uniform product spaces.
* `RInd`, `compose`: random `{0, 1}`-indicator polynomial families for parts over arbitrary finite
  alphabets `A j`, composed via random-center ball interpolation with union-bound error control.
* `thr`, `amplify`: ring-universal multilinear threshold and odd-majority polynomials reducing
  probabilistic polynomial error from `ε` to `2^(2t + 1) * ε^(t + 1)` with degree blowup `2t + 1`.
* `sum_rpow_le`: concave `ℓ_p` power-sum inequality `∑ x_j^p ≤ |J|^(1 - p) (∑ x_j)^p` for
  `0 ≤ p ≤ 1`.

## References

* A. Razborov, "Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition", *Math. Notes* **41** (1987), 333–338.
* R. Smolensky, "Algebraic methods in the theory of lower bounds for Boolean circuit complexity",
  *Proc. 19th ACM STOC* (1987), 77–82.
* A. Golovnev, A. S. Kulikov, and R. Williams, "Circuit depth reductions", *Proc. 12th ITCS*
  (2021), 24:1–24:20 (`arXiv:1811.04828`).
* Y. Obuchi, *Sublinear Probabilistic Degree of De Morgan Formulas*, Zenodo (2026),
  `https://doi.org/10.5281/zenodo.24648575`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Probability.ProbabilisticPolynomials

open MvPolynomial Finset Classical MeasureTheory ProbabilityTheory

/-! ### Boolean `{0, 1}` ring embedding and degree helpers -/

/-- The `{0, 1}` element of a commutative ring `R` corresponding to a Boolean `b`. -/
def bit (R : Type) [CommRing R] (b : Bool) : R := if b then 1 else 0

section BitLemmas

variable {R : Type} [CommRing R] {n : ℕ}

lemma bit_not (b : Bool) : bit R (!b) = 1 - bit R b := by
  cases b <;> simp [bit]

lemma totalDegree_X_le' (i : Fin n) : (X i : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
  rcases subsingleton_or_nontrivial R with h | h
  · have hzero : (X i : MvPolynomial (Fin n) R) = 0 := Subsingleton.elim _ _
    rw [hzero, totalDegree_zero]
    omega
  · rw [totalDegree_X]

end BitLemmas

/-! ### Uniform probabilistic polynomials over a commutative ring -/

/-- A probabilistic polynomial over `R` in `n` variables, represented by a finite nonempty
uniform sample space `Ω` of multivariate polynomials. -/
structure ProbPoly (R : Type) [CommRing R] (n : ℕ) where
  Ω : Type
  [fintype : Fintype Ω]
  [nonempty : Nonempty Ω]
  poly : Ω → MvPolynomial (Fin n) R

attribute [instance] ProbPoly.fintype ProbPoly.nonempty

namespace ProbPoly

variable {R : Type} [CommRing R] {n : ℕ}

/-- Maximum total degree across all sampled polynomials. -/
noncomputable def degree (P : ProbPoly R n) : ℕ :=
  Finset.univ.sup fun ω => (P.poly ω).totalDegree

/-- Number of samples in `P.Ω` whose evaluation at `x` disagrees with `f x`. -/
noncomputable def errCount (P : ProbPoly R n) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun ω =>
    MvPolynomial.eval (fun i => bit R (x i)) (P.poly ω) ≠ bit R (f x)).card

/-- `P` computes `f` with worst-case per-input error probability at most `ε`. -/
def Computes (P : ProbPoly R n) (f : (Fin n → Bool) → Bool) (ε : ℝ) : Prop :=
  ∀ x, (P.errCount f x : ℝ) ≤ ε * Fintype.card P.Ω

lemma Computes.mono {P : ProbPoly R n} {f : (Fin n → Bool) → Bool} {ε ε' : ℝ}
    (h : P.Computes f ε) (hε : ε ≤ ε') : P.Computes f ε' := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg _))

/-- Deterministic probabilistic polynomial supported on a singleton sample space. -/
noncomputable def ofPoly (p : MvPolynomial (Fin n) R) : ProbPoly R n where
  Ω := Unit
  poly := fun _ => p

lemma ofPoly_degree (p : MvPolynomial (Fin n) R) : (ofPoly p).degree = p.totalDegree := by
  simp only [degree, ofPoly]
  exact Finset.sup_const Finset.univ_nonempty _

lemma ofPoly_computes (p : MvPolynomial (Fin n) R) (f : (Fin n → Bool) → Bool)
    (hp : ∀ x, MvPolynomial.eval (fun i => bit R (x i)) p = bit R (f x)) {ε : ℝ} (hε : 0 ≤ ε) :
    (ofPoly p).Computes f ε := by
  intro x
  have hzero : (ofPoly p).errCount f x = 0 := by
    simp only [errCount, ofPoly, hp x]
    simp
  rw [hzero]
  simp only [Nat.cast_zero]
  positivity

lemma totalDegree_le_degree (P : ProbPoly R n) (ω : P.Ω) :
    (P.poly ω).totalDegree ≤ P.degree :=
  Finset.le_sup (f := fun ω => (P.poly ω).totalDegree) (mem_univ ω)

lemma degree_le_iff {P : ProbPoly R n} {D : ℝ} :
    (P.degree : ℝ) ≤ D ↔ ∀ ω, ((P.poly ω).totalDegree : ℝ) ≤ D := by
  constructor
  · intro h ω
    exact le_trans (by exact_mod_cast P.totalDegree_le_degree ω) h
  · intro h
    obtain ⟨ω, -, hω⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset P.Ω) Finset.univ_nonempty
      (fun ω => (P.poly ω).totalDegree)
    rw [degree, hω]
    exact h ω

end ProbPoly

/-! ### Weighted alphabet-ball Möbius interpolation -/

section BallInterpolation

variable {J : Type} [Fintype J] {A : J → Type} [∀ j, Fintype (A j)]

/-- Coordinates where `y` differs from the center `c`. -/
noncomputable def diff (c y : ∀ j, A j) : Finset J :=
  univ.filter (fun j => y j ≠ c j)

/-- Partial order relative to center `c`: `y` agrees with `z` wherever `z` leaves `c`. -/
def Below (c z y : ∀ j, A j) : Prop :=
  ∀ j, z j ≠ c j → y j = z j

omit [∀ j, Fintype (A j)] in
lemma diff_subset_of_below {c z y : ∀ j, A j} (h : Below c z y) : diff c z ⊆ diff c y := by
  intro j hj
  simp only [diff, mem_filter, mem_univ, true_and] at hj ⊢
  rw [h j hj]
  exact hj

omit [∀ j, Fintype (A j)] in
lemma card_diff_lt {c z y : ∀ j, A j} (h : Below c z y) (hne : z ≠ y) :
    (diff c z).card < (diff c y).card := by
  apply Finset.card_lt_card
  refine ⟨diff_subset_of_below h, fun hsub => hne ?_⟩
  funext j
  by_cases hz : z j = c j
  · by_cases hy : y j = c j
    · rw [hz, hy]
    · have hmem : j ∈ diff c y := by simp [diff, hy]
      have hmem' := hsub hmem
      simp [diff, hz] at hmem'
  · exact (h j hz).symm

/-- Integer Möbius coefficients relative to center `c`. -/
noncomputable def mob (c : ∀ j, A j) (Φ : (∀ j, A j) → ℤ) (y : ∀ j, A j) : ℤ :=
  Φ y - ∑ z ∈ (univ.filter (fun z => Below c z y ∧ z ≠ y)).attach, mob c Φ z.1
termination_by (diff c y).card
decreasing_by
  have hz := z.2
  simp only [mem_filter, mem_univ, true_and] at hz
  exact card_diff_lt hz.1 hz.2

omit [Fintype J] [∀ j, Fintype (A j)] in
lemma below_refl (c y : ∀ j, A j) : Below c y y := fun _ _ => rfl

lemma sum_mob_below (c : ∀ j, A j) (Φ : (∀ j, A j) → ℤ) (y : ∀ j, A j) :
    ∑ z ∈ univ.filter (fun z => Below c z y), mob c Φ z = Φ y := by
  have hs : univ.filter (fun z => Below c z y) =
      insert y (univ.filter (fun z => Below c z y ∧ z ≠ y)) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    constructor
    · intro h
      by_cases hz : z = y
      · left; exact hz
      · right; exact ⟨h, hz⟩
    · rintro (h | h)
      · rw [h]; exact below_refl c y
      · exact h.1
  rw [hs, Finset.sum_insert (by simp), mob]
  rw [Finset.sum_attach (univ.filter (fun z => Below c z y ∧ z ≠ y)) (fun z => mob c Φ z)]
  ring

/-- Weighted Hamming ball of radius `D` around `c`. -/
def inBall (w : J → ℝ) (D : ℝ) (c y : ∀ j, A j) : Prop :=
  ∑ j ∈ diff c y, w j ≤ D

omit [∀ j, Fintype (A j)] in
lemma inBall_of_below {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {D : ℝ} {c z y : ∀ j, A j}
    (h : Below c z y) (hy : inBall w D c y) : inBall w D c z :=
  le_trans (Finset.sum_le_sum_of_subset_of_nonneg (diff_subset_of_below h)
    (fun j _ _ => hw j)) hy

/-- Weighted-ball Möbius interpolation polynomial in abstract indicator values `Y j a`. -/
noncomputable def ballPoly {K : Type} [CommRing K] (w : J → ℝ) (D : ℝ) (c : ∀ j, A j)
    (Φ : (∀ j, A j) → ℤ) (Y : ∀ j, A j → K) : K :=
  ∑ y ∈ univ.filter (fun y => inBall w D c y), (mob c Φ y) • ∏ j ∈ diff c y, Y j (y j)

lemma map_ballPoly {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) (w : J → ℝ) (D : ℝ)
    (c : ∀ j, A j) (Φ : (∀ j, A j) → ℤ) (Y : ∀ j, A j → K) :
    φ (ballPoly w D c Φ Y) = ballPoly w D c Φ (fun j a => φ (Y j a)) := by
  simp [ballPoly, map_sum, map_prod]

lemma ballPoly_eval {K : Type} [CommRing K] {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) {D : ℝ}
    (c : ∀ j, A j) (Φ : (∀ j, A j) → ℤ) (y' : ∀ j, A j) (hy' : inBall w D c y')
    (Y : ∀ j, A j → K) (hY : ∀ j a, Y j a = if y' j = a then 1 else 0) :
    ballPoly w D c Φ Y = (Φ y' : K) := by
  have hprod : ∀ y : ∀ j, A j, ∏ j ∈ diff c y, Y j (y j) = if Below c y y' then 1 else 0 := by
    intro y
    simp only [hY]
    rw [Finset.prod_boole]
    congr 1
    apply propext
    simp only [Below, diff, mem_filter, mem_univ, true_and]
  simp only [ballPoly, hprod, smul_ite, smul_zero, zsmul_one]
  rw [← Finset.sum_filter, Finset.filter_filter]
  have heq : univ.filter (fun y => inBall w D c y ∧ Below c y y') =
      univ.filter (fun y => Below c y y') := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨inBall_of_below hw h hy', h⟩⟩
  rw [heq, ← sum_mob_below c Φ y']
  push_cast
  rfl

lemma ballPoly_totalDegree {σ R : Type} [CommRing R] {w : J → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (c : ∀ j, A j) (Φ : (∀ j, A j) → ℤ) (Y : ∀ j, A j → MvPolynomial σ R)
    (hY : ∀ j a, ((Y j a).totalDegree : ℝ) ≤ w j) :
    ((ballPoly w D c Φ Y).totalDegree : ℝ) ≤ D := by
  have h : (ballPoly w D c Φ Y).totalDegree ≤ ⌊D⌋₊ := by
    apply totalDegree_finsetSum_le
    intro y hy
    have hy' : ∑ j ∈ diff c y, w j ≤ D := (Finset.mem_filter.mp hy).2
    refine (totalDegree_smul_le _ _).trans ?_
    refine (totalDegree_finsetProd _ _).trans ?_
    apply Nat.le_floor
    push_cast
    exact le_trans (Finset.sum_le_sum (fun j _ => hY j (y j))) hy'
  exact le_trans (by exact_mod_cast h) (Nat.floor_le hD)

end BallInterpolation

/-! ### Counting Hoeffding inequality on finite uniform product spaces -/

/-- One-coordinate sub-Gaussian MGF bound under the uniform distribution on `A`. -/
lemma hoeffding_one {A : Type} [Fintype A] [Nonempty A] (g : A → ℝ) (w : ℝ)
    (hg : ∀ a, 0 ≤ g a ∧ g a ≤ w) (t : ℝ) :
    ∑ a, Real.exp (t * g a) ≤
      Fintype.card A * Real.exp (t * ((∑ a, g a) / Fintype.card A) + t ^ 2 * w ^ 2 / 8) := by
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  set μ : Measure A := Measure.uniformOfFinset (Finset.univ : Finset A) with hμ
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hcard_ne : ((Finset.univ : Finset A).card : ENNReal) ≠ 0 := by
    simp [Fintype.card_ne_zero]
  have _ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self hcard_ne (ENNReal.natCast_ne_top _)
  have hint : ∀ f : A → ℝ, ∫ a, f a ∂μ = (∑ a, f a) / Fintype.card A := by
    intro f
    rw [integral_fintype Integrable.of_finite, Finset.sum_div]
    congr 1
    ext a
    simp only [Measure.real, hμ, Measure.uniformOfFinset_apply_singleton, Finset.mem_univ,
      ↓reduceIte, Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      div_eq_inv_mul]
  have hsub := hasSubgaussianMGF_of_mem_Icc (X := g) (μ := μ) (a := 0) (b := w)
    (measurable_from_top).aemeasurable (ae_of_all _ (fun a => ⟨(hg a).1, (hg a).2⟩))
  have h1 := hsub.mgf_le t
  rw [mgf, hint, hint] at h1
  set m := (∑ a, g a) / Fintype.card A
  have hc : (((‖w - 0‖₊ / 2) ^ 2 : NNReal) : ℝ) = w ^ 2 / 4 := by
    simp only [sub_zero, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs]
    push_cast
    rw [div_pow, sq_abs]
    norm_num
  rw [hc] at h1
  have h2 : ∑ a, Real.exp (t * g a) =
      Fintype.card A * Real.exp (t * m) * ((∑ a, Real.exp (t * (g a - m))) / Fintype.card A) := by
    rw [show (Fintype.card A : ℝ) * Real.exp (t * m) *
        ((∑ a, Real.exp (t * (g a - m))) / Fintype.card A) =
        Real.exp (t * m) * ∑ a, Real.exp (t * (g a - m)) by field_simp, Finset.mul_sum]
    congr 1
    ext a
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2, mul_assoc, Real.exp_add]
  gcongr
  calc (∑ a, Real.exp (t * (g a - m))) / Fintype.card A ≤ Real.exp (w ^ 2 / 4 * t ^ 2 / 2) := h1
    _ = Real.exp (t ^ 2 * w ^ 2 / 8) := by congr 1; ring

/-- Counting Hoeffding tail bound on a finite product space `∀ j, A j`. -/
theorem hoeffding_count {J : Type} [Fintype J] {A : J → Type} [∀ j, Fintype (A j)]
    [∀ j, Nonempty (A j)] (g : ∀ j, A j → ℝ) (w : J → ℝ) (hg : ∀ j a, 0 ≤ g j a ∧ g j a ≤ w j)
    (τ V : ℝ) (hτ : 0 ≤ τ) (hV : 0 < V) (hVw : ∑ j, w j ^ 2 ≤ V) :
    ((univ.filter (fun c : ∀ j, A j =>
        ∑ j, (∑ a, g j a) / Fintype.card (A j) + τ ≤ ∑ j, g j (c j))).card : ℝ)
      ≤ Fintype.card (∀ j, A j) * Real.exp (-2 * τ ^ 2 / V) := by
  set μ := ∑ j, (∑ a, g j a) / Fintype.card (A j) with hμ
  set S := univ.filter (fun c : ∀ j, A j => μ + τ ≤ ∑ j, g j (c j)) with hS
  set t := 4 * τ / V with ht
  have ht0 : 0 ≤ t := by positivity
  have hsum : ∑ c : ∀ j, A j, Real.exp (t * ∑ j, g j (c j)) =
      ∏ j, ∑ a, Real.exp (t * g j a) := by
    rw [Fintype.prod_sum]
    congr 1
    ext c
    rw [Finset.mul_sum, Real.exp_sum]
  have hprod : ∏ j, ∑ a, Real.exp (t * g j a) ≤
      ∏ j, (Fintype.card (A j) * Real.exp (t * ((∑ a, g j a) / Fintype.card (A j)) +
        t ^ 2 * w j ^ 2 / 8)) := by
    apply Finset.prod_le_prod₀
    · intro j _; positivity
    · intro j _; exact hoeffding_one (g j) (w j) (hg j) t
  have hprod2 : ∏ j, (Fintype.card (A j) * Real.exp (t * ((∑ a, g j a) / Fintype.card (A j)) +
        t ^ 2 * w j ^ 2 / 8)) =
      Fintype.card (∀ j, A j) * Real.exp (t * μ + t ^ 2 * (∑ j, w j ^ 2) / 8) := by
    rw [Finset.prod_mul_distrib, Fintype.card_pi, ← Real.exp_sum]
    push_cast
    congr 2
    rw [hμ, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  have hS1 : (S.card : ℝ) * Real.exp (t * (μ + τ)) ≤
      ∑ c : ∀ j, A j, Real.exp (t * ∑ j, g j (c j)) := by
    calc (S.card : ℝ) * Real.exp (t * (μ + τ)) = ∑ c ∈ S, Real.exp (t * (μ + τ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ c ∈ S, Real.exp (t * ∑ j, g j (c j)) := by
          apply Finset.sum_le_sum
          intro c hc
          rw [hS, Finset.mem_filter] at hc
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc.2 ht0)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => (Real.exp_pos _).le)
  have hall : (S.card : ℝ) * Real.exp (t * (μ + τ)) ≤
      Fintype.card (∀ j, A j) * Real.exp (t * μ + t ^ 2 * V / 8) := by
    calc (S.card : ℝ) * Real.exp (t * (μ + τ)) ≤ _ := hS1
      _ ≤ _ := hsum ▸ hprod
      _ = _ := hprod2
      _ ≤ _ := by gcongr
  have hpos := Real.exp_pos (t * (μ + τ))
  have key : (S.card : ℝ) ≤ Fintype.card (∀ j, A j) *
      (Real.exp (t * μ + t ^ 2 * V / 8) / Real.exp (t * (μ + τ))) := by
    rw [mul_div_assoc', le_div_iff₀ hpos]
    exact hall
  rw [← Real.exp_sub] at key
  refine key.trans (le_of_eq ?_)
  congr 2
  rw [ht]
  field_simp
  ring

/-! ### Random indicator polynomial families and ball-interpolation composition -/

/-- Random family of `{0, 1}`-indicator polynomials over `R` for an alphabet `A`. -/
structure RInd (R : Type) [CommRing R] (n : ℕ) (A : Type) where
  Ω : Type
  [ft : Fintype Ω]
  [ne : Nonempty Ω]
  Y : Ω → A → MvPolynomial (Fin n) R

attribute [instance] RInd.ft RInd.ne

section Composition

variable {R : Type} [CommRing R] {n : ℕ}

/-- Samples where at least one letter's indicator polynomial fails at input `x`. -/
noncomputable def RInd.bad {A : Type} (I : RInd R n A) (val : (Fin n → Bool) → A)
    (x : Fin n → Bool) : Finset I.Ω :=
  univ.filter fun ω => ∃ a, MvPolynomial.eval (fun i => bit R (x i)) (I.Y ω a) ≠
      bit R (decide (val x = a))

/-- `I` computes exact `{0, 1}`-indicators of `val` with error at most `ε` and degree at most `w`. -/
def RInd.Good {A : Type} (I : RInd R n A) (val : (Fin n → Bool) → A) (ε w : ℝ) : Prop :=
  (∀ x, ((I.bad val x).card : ℝ) ≤ ε * Fintype.card I.Ω) ∧
  ∀ ω a, ((I.Y ω a).totalDegree : ℝ) ≤ w

lemma card_filter_coord {J : Type} [Fintype J] {Ω : J → Type} [∀ j, Fintype (Ω j)] (j : J)
    (B : Finset (Ω j)) :
    (univ.filter (fun ω : ∀ i, Ω i => ω j ∈ B)).card * Fintype.card (Ω j) =
      B.card * Fintype.card (∀ i, Ω i) := by
  have hset : univ.filter (fun ω : ∀ i, Ω i => ω j ∈ B) =
      Fintype.piFinset (Function.update (fun i => (univ : Finset (Ω i))) j B) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i = j
      · subst hi; simpa using h
      · rw [Function.update_of_ne hi]; exact mem_univ _
    · intro h; simpa using h j
  rw [hset, Fintype.card_piFinset, Fintype.card_pi]
  have hc : ∀ i, (Function.update (fun i => (univ : Finset (Ω i))) j B i).card =
      if i = j then B.card else Fintype.card (Ω i) := by
    intro i
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi, ite_eq_right hi, card_univ]
  simp only [hc]
  rw [← Finset.mul_prod_erase univ _ (mem_univ j), ← Finset.mul_prod_erase univ
    (fun i => Fintype.card (Ω i)) (mem_univ j), ite_eq_left rfl]
  have hrest : ∏ x ∈ univ.erase j, (if x = j then B.card else Fintype.card (Ω x)) =
      ∏ x ∈ univ.erase j, Fintype.card (Ω x) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
  rw [hrest]
  ring

lemma card_filter_fst {α β : Type} [Fintype α] [Fintype β] (P : α → Prop) [DecidablePred P] :
    (univ.filter (fun p : α × β => P p.1)).card = (univ.filter P).card * Fintype.card β := by
  have hprod : univ.filter (fun p : α × β => P p.1) = (univ.filter P) ×ˢ (univ : Finset β) := by
    ext p; simp
  rw [hprod, card_product, card_univ]

lemma card_filter_snd {α β : Type} [Fintype α] [Fintype β] (P : β → Prop) [DecidablePred P] :
    (univ.filter (fun p : α × β => P p.2)).card = Fintype.card α * (univ.filter P).card := by
  have hprod : univ.filter (fun p : α × β => P p.2) = (univ : Finset α) ×ˢ (univ.filter P) := by
    ext p; simp
  rw [hprod, card_product, card_univ]

/-- Ball-interpolation composition theorem over heterogeneous finite product alphabets. -/
theorem compose {J : Type} [Fintype J] (A : J → Type) [∀ j, Fintype (A j)]
    [∀ j, Nonempty (A j)]
    (val : ∀ j, (Fin n → Bool) → A j) (f : (Fin n → Bool) → Bool)
    (hdet : ∀ x x', (∀ j, val j x = val j x') → f x = f x')
    (I : ∀ j, RInd R n (A j)) (ε w : J → ℝ) (hI : ∀ j, (I j).Good (val j) (ε j) (w j))
    (hw : ∀ j, 0 ≤ w j) (D δ : ℝ) (hD : 0 ≤ D)
    (hmiss : ∀ y : (∀ j, A j), ((univ.filter fun c => ¬ inBall w D c y).card : ℝ) ≤
      δ * Fintype.card (∀ j, A j)) :
    ∃ P : ProbPoly R n, P.Computes f (∑ j, ε j + δ) ∧ (P.degree : ℝ) ≤ D := by
  let Φ : (∀ j, A j) → ℤ := fun y => if ∃ x, (fun j => val j x) = y ∧ f x = true then 1 else 0
  have hΦ : ∀ x, (Φ (fun j => val j x) : R) = bit R (f x) := by
    intro x
    by_cases hfx : f x = true
    · have hex : ∃ x', (fun j => val j x') = (fun j => val j x) ∧ f x' = true := ⟨x, rfl, hfx⟩
      simp only [Φ, ite_eq_left hex, hfx, bit, ite_true, Int.cast_one]
    · have hnex : ¬ ∃ x', (fun j => val j x') = (fun j => val j x) ∧ f x' = true := by
        rintro ⟨x', hx', hfx'⟩
        apply hfx
        rw [← hfx']
        exact hdet x x' (fun j => (congrFun hx' j).symm)
      simp only [Φ, ite_eq_right hnex, Int.cast_zero, bit]
      simp [hfx]
  let P : ProbPoly R n :=
    { Ω := (∀ j, (I j).Ω) × (∀ j, A j)
      poly := fun p => ballPoly w D p.2 Φ (fun j a => (I j).Y (p.1 j) a) }
  refine ⟨P, ?_, ?_⟩
  · intro x
    set y : ∀ j, A j := fun j => val j x with hy
    let B : ∀ j, Finset (I j).Ω := fun j => (I j).bad (val j) x
    have hsub : univ.filter (fun p : P.Ω => MvPolynomial.eval (fun i => bit R (x i)) (P.poly p) ≠
        bit R (f x)) ⊆
        (univ.biUnion fun j => univ.filter (fun p : P.Ω => p.1 j ∈ B j)) ∪
          univ.filter (fun p : P.Ω => ¬ inBall w D p.2 y) := by
      intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      by_contra hcon
      simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_filter, not_or, not_exists,
        not_not] at hcon
      apply hp
      have hgood : ∀ j a, MvPolynomial.eval (fun i => bit R (x i)) ((I j).Y (p.1 j) a) =
          if y j = a then 1 else 0 := by
        intro j a
        have hj := hcon.1 j
        simp only [B, RInd.bad, mem_filter, mem_univ, true_and, not_exists, not_not] at hj
        rw [hj a]
        simp [bit, hy]
      show MvPolynomial.eval (fun i => bit R (x i)) (ballPoly w D p.2 Φ _) = _
      rw [map_ballPoly, ballPoly_eval hw p.2 Φ y hcon.2 _ hgood, hy, hΦ]
    have hcard := Finset.card_le_card hsub
    have hu := Finset.card_union_le (univ.biUnion fun j => univ.filter (fun p : P.Ω => p.1 j ∈ B j))
      (univ.filter (fun p : P.Ω => ¬ inBall w D p.2 y))
    have hb := Finset.card_biUnion_le (s := univ) (t := fun j => univ.filter (fun p : P.Ω => p.1 j ∈ B j))
    have hP : Fintype.card P.Ω = Fintype.card (∀ j, (I j).Ω) * Fintype.card (∀ j, A j) :=
      Fintype.card_prod _ _
    have h1 : ∀ j, ((univ.filter (fun p : (∀ j, (I j).Ω) × (∀ j, A j) => p.1 j ∈ B j)).card : ℝ) ≤
        ε j * (Fintype.card (∀ j, (I j).Ω) * Fintype.card (∀ j, A j)) := by
      intro j
      have e1 := card_filter_fst (α := ∀ j, (I j).Ω) (β := ∀ j, A j) (fun ω => ω j ∈ B j)
      have e2 := card_filter_coord (Ω := fun i => (I i).Ω) j (B j)
      have hBj : ((B j).card : ℝ) ≤ ε j * Fintype.card (I j).Ω := (hI j).1 x
      have hpos : (0 : ℝ) < Fintype.card (I j).Ω := by exact_mod_cast Fintype.card_pos
      rw [e1]
      push_cast
      have e2' : ((univ.filter (fun ω : ∀ i, (I i).Ω => ω j ∈ B j)).card : ℝ) *
          Fintype.card (I j).Ω = (B j).card * Fintype.card (∀ i, (I i).Ω) := by
        exact_mod_cast e2
      have hcoord : ((univ.filter (fun ω : ∀ i, (I i).Ω => ω j ∈ B j)).card : ℝ) ≤
          ε j * Fintype.card (∀ i, (I i).Ω) := by
        rw [← mul_le_mul_iff_left₀ hpos, e2']
        calc ((B j).card : ℝ) * Fintype.card (∀ i, (I i).Ω) ≤
            ε j * Fintype.card (I j).Ω * Fintype.card (∀ i, (I i).Ω) := by gcongr
          _ = _ := by ring
      calc ((univ.filter (fun ω : ∀ i, (I i).Ω => ω j ∈ B j)).card : ℝ) *
            Fintype.card (∀ j, A j) ≤ ε j * Fintype.card (∀ i, (I i).Ω) *
            Fintype.card (∀ j, A j) := by gcongr
        _ = _ := by ring
    have h2 : ((univ.filter (fun p : (∀ j, (I j).Ω) × (∀ j, A j) => ¬ inBall w D p.2 y)).card : ℝ) ≤
        δ * (Fintype.card (∀ j, (I j).Ω) * Fintype.card (∀ j, A j)) := by
      have e1 := card_filter_snd (α := ∀ j, (I j).Ω) (β := ∀ j, A j) (fun c => ¬ inBall w D c y)
      rw [e1]
      push_cast
      calc (Fintype.card (∀ j, (I j).Ω) : ℝ) * ((univ.filter fun c => ¬ inBall w D c y).card) ≤
          Fintype.card (∀ j, (I j).Ω) * (δ * Fintype.card (∀ j, A j)) := by
            gcongr; exact hmiss y
        _ = _ := by ring
    have hPr : (Fintype.card P.Ω : ℝ) = Fintype.card (∀ j, (I j).Ω) * Fintype.card (∀ j, A j) := by
      exact_mod_cast hP
    calc (P.errCount f x : ℝ) ≤
        ((univ.biUnion fun j => univ.filter (fun p : P.Ω => p.1 j ∈ B j)).card : ℝ) +
          (univ.filter (fun p : P.Ω => ¬ inBall w D p.2 y)).card := by
          unfold ProbPoly.errCount
          exact_mod_cast hcard.trans hu
      _ ≤ (∑ j, ((univ.filter (fun p : P.Ω => p.1 j ∈ B j)).card : ℝ)) +
          (univ.filter (fun p : P.Ω => ¬ inBall w D p.2 y)).card := by
          gcongr; exact_mod_cast hb
      _ ≤ (∑ j, ε j * Fintype.card P.Ω) + δ * Fintype.card P.Ω := by
          rw [hPr]
          gcongr with j
          exact h1 j
      _ = (∑ j, ε j + δ) * Fintype.card P.Ω := by rw [add_mul, Finset.sum_mul]
  · rw [ProbPoly.degree_le_iff]
    intro p
    exact ballPoly_totalDegree hD p.2 Φ _ (fun j a => (hI j).2 (p.1 j) a)

end Composition

/-! ### Ring-universal multilinear threshold and majority amplification -/

/-- Multilinear threshold polynomial over any commutative ring `K` evaluating to `1` when at least
`k` coordinates of `z ∈ {0, 1}^m` equal `1`, and `0` otherwise. -/
def thr {K : Type} [CommRing K] : (m : ℕ) → (Fin m → K) → ℕ → K
  | _, _, 0 => 1
  | 0, _, _ + 1 => 0
  | m + 1, z, k + 1 => z 0 * thr m (Fin.tail z) k + (1 - z 0) * thr m (Fin.tail z) (k + 1)

lemma map_thr {K L : Type} [CommRing K] [CommRing L] (φ : K →+* L) :
    ∀ (m : ℕ) (z : Fin m → K) (k : ℕ), φ (thr m z k) = thr m (fun i => φ (z i)) k
  | _, _, 0 => by simp [thr]
  | 0, _, _ + 1 => by simp [thr]
  | m + 1, z, k + 1 => by
    simp only [thr, map_add, map_mul, map_sub, map_one]
    rw [map_thr φ m (Fin.tail z) k, map_thr φ m (Fin.tail z) (k + 1)]
    rfl

lemma totalDegree_thr {σ R : Type} [CommRing R] (d : ℕ) :
    ∀ (m : ℕ) (z : Fin m → MvPolynomial σ R) (k : ℕ), (∀ i, (z i).totalDegree ≤ d) →
      (thr m z k).totalDegree ≤ m * d
  | _, _, 0, _ => by simp [thr]
  | 0, _, _ + 1, _ => by simp [thr]
  | m + 1, z, k + 1, hz => by
    simp only [thr]
    have h1 := totalDegree_thr d m (Fin.tail z) k (fun i => hz _)
    have h2 := totalDegree_thr d m (Fin.tail z) (k + 1) (fun i => hz _)
    have h0 := hz 0
    have h3 : (1 - z 0).totalDegree ≤ d :=
      (totalDegree_sub _ _).trans (max_le (by simp) h0)
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by nlinarith)
    · exact (totalDegree_mul _ _).trans (by nlinarith)

private lemma card_filter_succ {K : Type} {m : ℕ} (z : Fin (m + 1) → K) (p : K → Prop) :
    (univ.filter (fun i => p (z i))).card =
      (if p (z 0) then 1 else 0) + (univ.filter (fun i => p (Fin.tail z i))).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  rfl

lemma thr_ones {K : Type} [CommRing K] :
    ∀ (m : ℕ) (z : Fin m → K) (k : ℕ), k ≤ (univ.filter (fun i => z i = 1)).card →
      thr m z k = 1
  | _, _, 0, _ => by simp [thr]
  | 0, _, _ + 1, h => by simp at h
  | m + 1, z, k + 1, h => by
    simp only [thr]
    rw [card_filter_succ z (fun a => a = 1)] at h
    by_cases h0 : z 0 = 1
    · rw [ite_eq_left h0] at h
      rw [h0, thr_ones m (Fin.tail z) k (by omega)]
      ring
    · rw [ite_eq_right h0] at h
      rw [thr_ones m (Fin.tail z) k (by omega), thr_ones m (Fin.tail z) (k + 1) (by omega)]
      ring

lemma thr_zeros {K : Type} [CommRing K] :
    ∀ (m : ℕ) (z : Fin m → K) (k : ℕ), m + 1 ≤ k + (univ.filter (fun i => z i = 0)).card →
      thr m z k = 0
  | m, z, 0, h => by
    have hle := Finset.card_le_univ (univ.filter (fun i => z i = 0))
    simp at hle h
    omega
  | 0, _, _ + 1, _ => by simp [thr]
  | m + 1, z, k + 1, h => by
    simp only [thr]
    rw [card_filter_succ z (fun a => a = 0)] at h
    by_cases h0 : z 0 = 0
    · rw [ite_eq_left h0] at h
      rw [h0, thr_zeros m (Fin.tail z) (k + 1) (by omega)]
      ring
    · rw [ite_eq_right h0] at h
      rw [thr_zeros m (Fin.tail z) k (by omega), thr_zeros m (Fin.tail z) (k + 1) (by omega)]
      ring

/-- Combinatorial union bound on `m`-tuples having at least `k` coordinates in `B`. -/
lemma card_many_bad {Ω : Type} [Fintype Ω] (m k : ℕ) (_hk : k ≤ m) (B : Finset Ω) :
    (univ.filter (fun ω : Fin m → Ω => k ≤ (univ.filter (fun i => ω i ∈ B)).card)).card ≤
      m.choose k * (B.card ^ k * Fintype.card Ω ^ (m - k)) := by
  have hsub : univ.filter (fun ω : Fin m → Ω => k ≤ (univ.filter (fun i => ω i ∈ B)).card) ⊆
      (univ.powersetCard k).biUnion (fun S => univ.filter (fun ω : Fin m → Ω => ∀ i ∈ S, ω i ∈ B)) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and] at hω
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hω
    simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
    refine ⟨S, ⟨subset_univ _, hSc⟩, fun i hi => ?_⟩
    simpa using hS hi
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hS : ∀ S ∈ (univ : Finset (Fin m)).powersetCard k,
      (univ.filter (fun ω : Fin m → Ω => ∀ i ∈ S, ω i ∈ B)).card =
        B.card ^ k * Fintype.card Ω ^ (m - k) := by
    intro S hS
    rw [mem_powersetCard] at hS
    have hpi : univ.filter (fun ω : Fin m → Ω => ∀ i ∈ S, ω i ∈ B) =
        Fintype.piFinset (fun i => if i ∈ S then B else univ) := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h i
        by_cases hi : i ∈ S
        · rw [ite_eq_left hi]; exact h i hi
        · rw [ite_eq_right hi]; exact mem_univ _
      · intro h i hi
        have hi' := h i
        rw [ite_eq_left hi] at hi'
        exact hi'
    rw [hpi, Fintype.card_piFinset]
    simp only [apply_ite Finset.card]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, card_univ]
    have e1 : (univ.filter (fun i : Fin m => i ∈ S)) = S := by ext; simp
    have e2 : (univ.filter (fun i : Fin m => i ∉ S)).card = m - k := by
      rw [Finset.filter_not, Finset.card_sdiff_of_subset (by intro x; simp), e1, hS.2]
      simp
    rw [e1, e2, hS.2]
  rw [Finset.sum_congr rfl hS, Finset.sum_const, Finset.card_powersetCard, card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- Odd-majority amplification of a probabilistic polynomial over any commutative ring `R`. -/
theorem amplify {R : Type} [CommRing R] {n : ℕ}
    (P : ProbPoly R n) (f : (Fin n → Bool) → Bool) (ε : ℝ) (_hε : 0 ≤ ε)
    (hP : P.Computes f ε) (t : ℕ) :
    ∃ Q : ProbPoly R n, Q.Computes f (2 ^ (2 * t + 1) * ε ^ (t + 1)) ∧
      Q.degree ≤ (2 * t + 1) * P.degree := by
  set m := 2 * t + 1 with hm
  let Q : ProbPoly R n :=
    { Ω := Fin m → P.Ω
      poly := fun ω => thr m (fun i => P.poly (ω i)) (t + 1) }
  refine ⟨Q, ?_, ?_⟩
  · intro x
    set Bd : Finset P.Ω := univ.filter (fun ω => MvPolynomial.eval (fun i => bit R (x i)) (P.poly ω) ≠
      bit R (f x)) with hBd
    have hsub : univ.filter (fun ω : Q.Ω => MvPolynomial.eval (fun i => bit R (x i)) (Q.poly ω) ≠
        bit R (f x)) ⊆
        univ.filter (fun ω : Fin m → P.Ω => t + 1 ≤ (univ.filter (fun i => ω i ∈ Bd)).card) := by
      intro ω hω
      simp only [mem_filter, mem_univ, true_and] at hω ⊢
      by_contra hlt
      simp only [not_le] at hlt
      apply hω
      change MvPolynomial.eval (fun i => bit R (x i)) (thr m (fun i => P.poly (ω i)) (t + 1)) = _
      rw [map_thr]
      set z : Fin m → R := fun i => MvPolynomial.eval (fun i => bit R (x i)) (P.poly (ω i))
      have hgood : t + 1 ≤ (univ.filter (fun i => z i = bit R (f x))).card := by
        have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
          (p := fun i => ω i ∈ Bd)
        have e : univ.filter (fun i => ¬ ω i ∈ Bd) = univ.filter (fun i => z i = bit R (f x)) := by
          ext i; simp [hBd, z]
        rw [e, card_univ, Fintype.card_fin] at h
        omega
      cases hfx : f x
      · rw [hfx] at hgood
        apply thr_zeros
        have hz0 : univ.filter (fun i => z i = bit R false) = univ.filter (fun i => z i = 0) := rfl
        rw [hz0] at hgood
        omega
      · rw [hfx] at hgood
        exact thr_ones m z (t + 1) hgood
    have hcount := (Finset.card_le_card hsub).trans (card_many_bad m (t + 1) (by omega) Bd)
    have hB : (Bd.card : ℝ) ≤ ε * Fintype.card P.Ω := hP x
    have hQ : (Fintype.card Q.Ω : ℝ) = (Fintype.card P.Ω : ℝ) ^ m := by
      change ((Fintype.card (Fin m → P.Ω) : ℕ) : ℝ) = _
      rw [Fintype.card_fun, Fintype.card_fin]
      push_cast
      ring
    have hmk : m - (t + 1) = t := by omega
    rw [hmk] at hcount
    have hch : (m.choose (t + 1) : ℝ) ≤ 2 ^ m := by exact_mod_cast Nat.choose_le_two_pow m (t + 1)
    unfold ProbPoly.errCount
    calc (((univ.filter (fun ω : Q.Ω => MvPolynomial.eval (fun i => bit R (x i)) (Q.poly ω) ≠
          bit R (f x))).card : ℕ) : ℝ)
        ≤ (m.choose (t + 1) : ℝ) * ((Bd.card : ℝ) ^ (t + 1) * (Fintype.card P.Ω : ℝ) ^ t) := by
          exact_mod_cast hcount
      _ ≤ 2 ^ m * ((ε * Fintype.card P.Ω) ^ (t + 1) * (Fintype.card P.Ω : ℝ) ^ t) := by
          gcongr
      _ = 2 ^ m * ε ^ (t + 1) * Fintype.card Q.Ω := by
          rw [hQ, hm]
          ring
  · rw [ProbPoly.degree, Finset.sup_le_iff]
    intro ω _
    apply totalDegree_thr
    intro i
    exact P.totalDegree_le_degree (ω i)

/-! ### Concave `ℓ_p` power-sum inequality -/

/-- By concavity of `x ↦ x^p` for `0 ≤ p ≤ 1`, `∑ x_j^p ≤ |J|^(1 - p) (∑ x_j)^p`. -/
lemma sum_rpow_le {J : Type} [Fintype J] [Nonempty J] (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ j, x j ^ p ≤ (Fintype.card J : ℝ) ^ (1 - p) * (∑ j, x j) ^ p := by
  set N : ℝ := (Fintype.card J : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have hj := (Real.concaveOn_rpow hp0 hp1).le_map_sum (t := univ) (w := fun _ => 1 / N)
    (p := x) (fun _ _ => by positivity) (by simp [hN]) (fun j _ => hx j)
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
  rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg (fun j _ => hx j))] at hj
  have e1 : (1 / N) ^ p = N ^ (-p) := by
    rw [one_div, Real.inv_rpow hN0.le, Real.rpow_neg hN0.le]
  rw [e1] at hj
  have e2 : N ^ (1 - p) = N * N ^ (-p) := by
    rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
  rw [e2]
  have hmul := mul_le_mul_of_nonneg_left hj hN0.le
  rw [← mul_assoc, mul_one_div_cancel hN0.ne', one_mul] at hmul
  linarith

end TruthMines.Core.Probability.ProbabilisticPolynomials
