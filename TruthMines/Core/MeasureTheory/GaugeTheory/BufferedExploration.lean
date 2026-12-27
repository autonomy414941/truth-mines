module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Separated failures in a buffered exploration

Fix the first Gibbs sample. Each tested label can use a fresh uniform with
that label. The one-sided discrepancy envelope depends on the first sample,
even if the order of the tests and the second history are adaptive.
When failures are separated, the local test for one envelope applies with
the other envelopes as an exterior multiplier. No product assumption on
the first sample is required.
-/

@[expose] public section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BufferedExploration

open _root_.MeasureTheory
open scoped BigOperators

/-- The failure fraction of a maximal match at an atom or density
value x is (x - min x y)/x. Both values may be mixtures over remote
boundaries. -/
theorem ratio_envelope {x y l u : ℝ}
    (hx : 0 < x) (hxu : x ≤ u) (hl : 0 ≤ l) (hly : l ≤ y) (hlu : l ≤ u) :
    (x - min x y) / x ≤ 1 - l / u := by
  have hu : 0 < u := hx.trans_le hxu
  rw [sub_div, div_self hx.ne']
  apply sub_le_sub_left
  rcases le_total x y with h | h
  · rw [min_eq_left h, div_self hx.ne']
    exact (div_le_one hu).mpr hlu
  · rw [min_eq_right h]
    exact (div_le_div_of_nonneg_left hl hx hxu).trans
      (div_le_div_of_nonneg_right hly hx.le)

variable {α X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {a : α → X → ℝ} {p : α → ℝ} {far : α → α → Prop}

/-- For labels with far apart test boxes, the other factors are
exterior functions in the conditional integral for i. This formulation
also allows constant costs for flags. -/
structure LocalAverage (μ : Measure X) (a : α → X → ℝ) (p : α → ℝ)
    (far : α → α → Prop) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  bound : ∀ (i : α) (s : Finset α), (∀ j ∈ s, far i j) →
    (∫ x, a i x * ∏ j ∈ s, a j x ∂μ) ≤ p i * ∫ x, ∏ j ∈ s, a j x ∂μ

theorem LocalAverage.joint (h : LocalAverage μ a p far)
    (s : Finset α) (hs : Set.Pairwise (↑s : Set α) far) :
    (∫ x, ∏ i ∈ s, a i x ∂μ) ≤ ∏ i ∈ s, p i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have hi' : ∀ j ∈ s, far i j := by
      intro j hj
      exact hs (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj)
        (fun e => hi (e.symm ▸ hj))
    have hs' : Set.Pairwise (↑s : Set α) far :=
      hs.mono (by simp)
    exact (h.bound i s hi').trans (mul_le_mul_of_nonneg_left (ih hs') (h.nonneg i))

/-- Nodes stand for valid prefixes of marked paths. A child appends a
specific new label, including a particular destination of a long flag.
Duplicated destinations with different causes may have different nodes.
The weighted branching test includes past labels only through validity
of appending that edge. -/
structure Paths (ι α : Type*) [DecidableEq α] where
  labels : ι → Finset α
  kids : ι → Finset ι
  last : ι → α
  w : ι → ℝ
  pos : ∀ i, 0 ≤ w i
  app : ∀ i, ∀ j ∈ kids i, labels j = insert (last j) (labels i)
  fresh : ∀ i, ∀ j ∈ kids i, last j ∉ labels i

variable {ι : Type*} [DecidableEq α] {q : ℝ}

def Paths.Damping (T : Paths ι α) (p : α → ℝ) (q : ℝ) :=
  ∀ i, (∑ j ∈ T.kids i, p (T.last j) * T.w j) ≤ q * T.w i

/-- The quantity r n i is the probability of a terminal path extending
prefix i by at most n labels. An immediate stop costs one on the terminal
set and zero elsewhere, majorized by w. The bound on r 0 is obtained
by putting fresh independent uniforms on labels before the exploration. -/
theorem escape (T : Paths ι α) (h : LocalAverage μ a p far)
    (sep : ∀ i, Set.Pairwise (↑(T.labels i) : Set α) far)
    (hq : q < 1) (step : T.Damping p q)
    (r : ℕ → ι → ℝ)
    (stop : ∀ i, r 0 i ≤ T.w i * ∫ x, ∏ e ∈ T.labels i, a e x ∂μ)
    (cover : ∀ n i, r (n+1) i ≤ r 0 i + ∑ j ∈ T.kids i, r n j)
    (n : ℕ) (i : ι) :
    r n i ≤ (∏ e ∈ T.labels i, p e) * T.w i / (1-q) := by
  have den : 0 < 1-q := sub_pos.mpr hq
  have np (j : ι) : 0 ≤ ∏ e ∈ T.labels j, p e :=
    Finset.prod_nonneg (fun e _ => h.nonneg e)
  have init (j : ι) : r 0 j ≤ (∏ e ∈ T.labels j, p e) * T.w j := by
    rw [mul_comm]
    exact (stop j).trans (mul_le_mul_of_nonneg_left (h.joint _ (sep j)) (T.pos j))
  have branch (j : ι) : 0 ≤ q * T.w j :=
    (Finset.sum_nonneg (fun k _ => mul_nonneg (h.nonneg _) (T.pos k))).trans (step j)
  induction n generalizing i with
  | zero =>
    refine (init i).trans ((le_div_iff₀ den).mpr ?_)
    nlinarith [mul_nonneg (np i) (branch i)]
  | succ n ih =>
    refine (cover n i).trans ((add_le_add (init i)
      (Finset.sum_le_sum fun j (_ : j ∈ T.kids i) => ih j)).trans ?_)
    have he :
        (∑ j ∈ T.kids i, (∏ e ∈ T.labels j, p e) * T.w j / (1-q)) =
        (∏ e ∈ T.labels i, p e) *
          (∑ j ∈ T.kids i, p (T.last j) * T.w j) / (1-q) := by
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      rw [T.app i j hj, Finset.prod_insert (T.fresh i j hj)]
      ring
    rw [he, ← le_sub_iff_add_le']
    apply (div_le_iff₀ den).mpr
    have aux := mul_le_mul_of_nonneg_left (step i) (np i)
    rw [sub_mul, div_mul_cancel₀ _ den.ne']
    linarith

/-- For a coupling with the right copy independent of the first
support, its covariance error is bounded by the probability of a path
from one of the initial marks. The bound provided to the terminal node
can include the width of the common separating layer. -/
theorem covariance (T : Paths ι α) (h : LocalAverage μ a p far)
    (sep : ∀ i, Set.Pairwise (↑(T.labels i) : Set α) far)
    (hq : q < 1) (step : T.Damping p q)
    (r : ℕ → ι → ℝ)
    (stop : ∀ i, r 0 i ≤ T.w i * ∫ x, ∏ e ∈ T.labels i, a e x ∂μ)
    (cover : ∀ n i, r (n+1) i ≤ r 0 i + ∑ j ∈ T.kids i, r n j)
    (n : ℕ) (roots : Finset ι) (empty : ∀ i ∈ roots, T.labels i = ∅)
    (f g : X → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (diff : |(∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * ∫ x, g x ∂μ|
      ≤ C * ∑ i ∈ roots, r n i) :
    |(∫ x, f x * g x ∂μ) - (∫ x, f x ∂μ) * ∫ x, g x ∂μ|
      ≤ C * (∑ i ∈ roots, T.w i) / (1-q) := by
  rw [mul_div_assoc, Finset.sum_div]
  refine diff.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hc)
  intro i hi
  simpa only [empty i hi, Finset.prod_empty, one_mul] using
    escape T h sep hq step r stop cover n i

/-- A quadratic minorant for a discrepancy cost from the two-link
test. The application uses Y = k t² for the transverse coordinate t.
The spherical identities for its moments are separate inputs. -/
theorem transverse_floor (Y D : X → ℝ)
    (iy : Integrable Y μ) (iy2 : Integrable (fun x => Y x ^ 2) μ)
    (idisc : Integrable D μ)
    (pos : ∀ x, 0 ≤ D x)
    (large : ∀ x, 1/4 ≤ Y x → 1/7 ≤ D x)
    (low : 3/4 ≤ ∫ x, Y x ∂μ) (high : (∫ x, Y x ^ 2 ∂μ) ≤ 3) :
    1/84 ≤ ∫ x, D x ∂μ := by
  have bound : ∀ x, 84 * Y x - 7 * Y x ^ 2 - 21 ≤ 1764 * D x := by
    intro x
    rcases le_total (1/4) (Y x) with hy | hy
    · nlinarith [large x hy, sq_nonneg (Y x - 6)]
    · nlinarith [pos x, sq_nonneg (Y x)]
  have ht := integral_mono
    (((iy.const_mul 84).sub (iy2.const_mul 7)).sub (integrable_const 21))
    (idisc.const_mul 1764) bound
  simp only [Pi.sub_apply] at ht
  have hb : Integrable (fun x => 84 * Y x - 7 * Y x ^ 2) μ :=
    (iy.const_mul 84).sub (iy2.const_mul 7)
  rw [integral_sub hb (integrable_const 21),
    integral_sub (iy.const_mul 84) (iy2.const_mul 7)] at ht
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at ht
  linarith

end TruthMines.Core.MeasureTheory.GaugeTheory.BufferedExploration
