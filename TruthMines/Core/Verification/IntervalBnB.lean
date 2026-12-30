module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Rational enclosures and branch-and-bound certificates

A box assigns rational endpoints to each coordinate. Its semantics uses closed real
intervals, so dyadic bisection includes points on the cut. A certificate records only
split coordinates and leaf witnesses. The application supplies a Boolean test on a
leaf box and proves its implication for real points once in `Tree.sound`.
Use `by decide +kernel` to discharge a closed `t.check test B = true` by reduction.

`Box.sqDist` bounds Euclidean squared distance between two boxes, including singleton
boxes used for fixed centers. All endpoint calculations use exact rational arithmetic.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Verification.IntervalBnB

/-- A closed real interval with rational endpoints. Reversed endpoints denote the empty set. -/
structure Interval where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

namespace Interval

def Contains (I : Interval) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- Endpoints given as integer multiples of the same dyadic mesh. -/
def dyadic (l h : ℤ) (precision : ℕ) : Interval :=
  ⟨(l : ℚ) / 2 ^ precision, (h : ℚ) / 2 ^ precision⟩

theorem contains_dyadic_iff (l h : ℤ) (precision : ℕ) (x : ℝ) :
    (dyadic l h precision).Contains x ↔
      (l : ℝ) / 2 ^ precision ≤ x ∧ x ≤ (h : ℝ) / 2 ^ precision := by
  simp [dyadic, Contains]

def point (q : ℚ) : Interval := ⟨q, q⟩

def add (I J : Interval) : Interval := ⟨I.lo + J.lo, I.hi + J.hi⟩

def sub (I J : Interval) : Interval := ⟨I.lo - J.hi, I.hi - J.lo⟩

def mul (I J : Interval) : Interval :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
   max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩

/-- The reciprocal is bounded when the entire interval lies on one side of zero. -/
def inv? (I : Interval) : Option Interval :=
  if 0 < I.lo ∨ I.hi < 0 then some ⟨I.hi⁻¹, I.lo⁻¹⟩ else none

def div? (I J : Interval) : Option Interval :=
  J.inv?.map I.mul

/-- Squaring accounts for the shared argument, including an interval crossing zero. -/
def sq (I : Interval) : Interval :=
  ⟨(max 0 (max I.lo (-I.hi))) ^ 2, (max (-I.lo) I.hi) ^ 2⟩

def sum {ι : Type*} (s : Finset ι) (f : ι → Interval) : Interval :=
  ⟨∑ i ∈ s, (f i).lo, ∑ i ∈ s, (f i).hi⟩

theorem contains_point (q : ℚ) : (point q).Contains q :=
  ⟨le_rfl, le_rfl⟩

variable {I J : Interval} {x y : ℝ}

theorem contains_add (hx : I.Contains x) (hy : J.Contains y) :
    (I.add J).Contains (x + y) := by
  simpa [Contains, add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem contains_sub (hx : I.Contains x) (hy : J.Contains y) :
    (I.sub J).Contains (x - y) := by
  simpa [Contains, sub] using And.intro (sub_le_sub hx.1 hy.2) (sub_le_sub hx.2 hy.1)

private theorem mul_bounds {l x u : ℝ} (a : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    min (a * l) (a * u) ≤ a * x ∧ a * x ≤ max (a * l) (a * u) := by
  rcases le_total 0 a with ha | ha
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_left hl ha),
      (mul_le_mul_of_nonneg_left hu ha).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_left hu ha),
      (mul_le_mul_of_nonpos_left hl ha).trans (le_max_left ..)⟩

theorem contains_mul (hx : I.Contains x) (hy : J.Contains y) :
    (I.mul J).Contains (x * y) := by
  have hl := mul_bounds (I.lo : ℝ) hy.1 hy.2
  have hu := mul_bounds (I.hi : ℝ) hy.1 hy.2
  have h := mul_bounds y hx.1 hx.2
  simp only [mul_comm y] at h
  unfold Contains mul
  push_cast
  exact ⟨(le_min ((min_le_left ..).trans hl.1) ((min_le_right ..).trans hu.1)).trans h.1,
    h.2.trans (max_le (hl.2.trans (le_max_left ..)) (hu.2.trans (le_max_right ..)))⟩

theorem inv?_eq_none_iff : I.inv? = none ↔ I.Contains 0 := by
  simp [inv?, Contains, not_or]

theorem contains_inv {K : Interval} (hx : I.Contains x) (h : I.inv? = some K) :
    K.Contains x⁻¹ := by
  unfold inv? at h
  split at h
  · rename_i hs
    injection h with hK
    subst K
    unfold Contains
    push_cast
    rcases hs with hp | hn
    · have hl : 0 < (I.lo : ℝ) := by exact_mod_cast hp
      exact ⟨inv_anti₀ (hl.trans_le hx.1) hx.2, inv_anti₀ hl hx.1⟩
    · have hu : (I.hi : ℝ) < 0 := by exact_mod_cast hn
      have hn' := hx.2.trans_lt hu
      exact ⟨(inv_le_inv_of_neg hu hn').2 hx.2,
        (inv_le_inv_of_neg hn' (hx.1.trans_lt hn')).2 hx.1⟩
  · contradiction

theorem contains_div {K : Interval} (hx : I.Contains x) (hy : J.Contains y)
    (h : I.div? J = some K) : K.Contains (x / y) := by
  cases he : J.inv? with
  | none => simp [div?, he] at h
  | some L =>
    simp [div?, he] at h
    subst K
    simpa only [div_eq_mul_inv] using contains_mul hx (contains_inv hy he)

theorem contains_sq (hx : I.Contains x) : I.sq.Contains (x ^ 2) := by
  have hmin : max 0 (max (I.lo : ℝ) (-I.hi)) ≤ |x| :=
    max_le (abs_nonneg x) (max_le (hx.1.trans (le_abs_self x))
      ((neg_le_neg hx.2).trans (neg_le_abs x)))
  have hmax : |x| ≤ max (-(I.lo : ℝ)) I.hi :=
    abs_le.mpr ⟨by linarith [le_max_left (-(I.lo : ℝ)) (I.hi : ℝ), hx.1],
      hx.2.trans (le_max_right ..)⟩
  unfold Contains sq
  push_cast
  rw [← sq_abs x]
  exact ⟨pow_le_pow_left₀ (le_max_left ..) hmin _, pow_le_pow_left₀ (abs_nonneg x) hmax _⟩

theorem contains_sum {ι : Type*} {s : Finset ι} {f : ι → Interval} {x : ι → ℝ}
    (h : ∀ i ∈ s, (f i).Contains (x i)) : (sum s f).Contains (∑ i ∈ s, x i) := by
  unfold Contains sum
  push_cast
  exact ⟨Finset.sum_le_sum fun i hi => (h i hi).1, Finset.sum_le_sum fun i hi => (h i hi).2⟩

end Interval

abbrev Box (ι : Type*) := ι → Interval

namespace Box

variable {ι : Type*}

def Contains (B : Box ι) (x : ι → ℝ) : Prop := ∀ i, (B i).Contains (x i)

theorem isCompact (B : Box ι) : IsCompact {x : ι → ℝ | B.Contains x} :=
  isCompact_pi_infinite (s := fun i => Set.Icc ((B i).lo : ℝ) ((B i).hi : ℝ))
    (fun _ => isCompact_Icc)

theorem isCompact_euclidean [Fintype ι] (B : Box ι) :
    IsCompact {x : EuclideanSpace ℝ ι | B.Contains x} :=
  (PiLp.homeomorph 2 (fun _ : ι => ℝ)).isCompact_preimage.mpr B.isCompact

def midpoint (I : Interval) : ℚ := (I.lo + I.hi) / 2

def left [DecidableEq ι] (B : Box ι) (i : ι) : Box ι :=
  Function.update B i ⟨(B i).lo, midpoint (B i)⟩

def right [DecidableEq ι] (B : Box ι) (i : ι) : Box ι :=
  Function.update B i ⟨midpoint (B i), (B i).hi⟩

theorem contains_left_or_right [DecidableEq ι] {B : Box ι} {x : ι → ℝ}
    (hx : B.Contains x) (i : ι) : (B.left i).Contains x ∨ (B.right i).Contains x := by
  rcases le_total (x i) (midpoint (B i) : ℝ) with h | h
  · left
    intro j
    by_cases hj : j = i
    · subst j
      simpa [left, Interval.Contains] using And.intro (hx i).1 h
    · simpa [left, hj] using hx j
  · right
    intro j
    by_cases hj : j = i
    · subst j
      simpa [right, Interval.Contains] using And.intro h (hx i).2
    · simpa [right, hj] using hx j

def sqDist [Fintype ι] (A B : Box ι) : Interval :=
  Interval.sum Finset.univ fun i => ((A i).sub (B i)).sq

theorem contains_sqDist [Fintype ι] {A B : Box ι} {x y : EuclideanSpace ℝ ι}
    (hx : A.Contains x) (hy : B.Contains y) : (A.sqDist B).Contains (dist x y ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
  simpa [sqDist, Real.norm_eq_abs, sq_abs] using
    (Interval.contains_sum (s := Finset.univ)
      (fun i _ => Interval.contains_sq (Interval.contains_sub (hx i) (hy i))))

theorem dist_le_of_sqDist_hi_le [Fintype ι] {A B : Box ι} {x y : EuclideanSpace ℝ ι}
    (hx : A.Contains x) (hy : B.Contains y) {r : ℚ} (hr : 0 ≤ r)
    (h : (A.sqDist B).hi ≤ r ^ 2) : dist x y ≤ (r : ℝ) := by
  have h' : ((A.sqDist B).hi : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast h
  exact (sq_le_sq₀ dist_nonneg (by exact_mod_cast hr)).mp ((contains_sqDist hx hy).2.trans h')

end Box

/-- An adaptive bisection tree with an application-specific witness at each leaf. -/
inductive Tree (ι α : Type*) where
  | leaf (w : α)
  | split (i : ι) (left right : Tree ι α)

namespace Tree

variable {ι α : Type*} [DecidableEq ι]

def check (test : Box ι → α → Bool) : Tree ι α → Box ι → Bool
  | .leaf w, B => test B w
  | .split i l r, B => l.check test (B.left i) && r.check test (B.right i)

theorem sound {P : (ι → ℝ) → Prop} {test : Box ι → α → Bool}
    (leaf_sound : ∀ B w, test B w = true → ∀ x, B.Contains x → P x)
    (t : Tree ι α) {B : Box ι} (ht : t.check test B = true) {x : ι → ℝ}
    (hx : B.Contains x) : P x := by
  induction t generalizing B with
  | leaf w => exact leaf_sound B w ht x hx
  | split i l r ihl ihr =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp ht
    rcases B.contains_left_or_right hx i with hx' | hx'
    · exact ihl hl hx'
    · exact ihr hr hx'

end Tree

end TruthMines.Core.Verification.IntervalBnB
