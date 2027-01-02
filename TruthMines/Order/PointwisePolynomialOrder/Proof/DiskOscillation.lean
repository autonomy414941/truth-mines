module

public import TruthMines.Order.PointwisePolynomialOrder.Statement
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Set.Countable
public import Mathlib.Data.Finset.Sort

@[expose] public noncomputable section

open Finset Polynomial
open scoped Classical
namespace TruthMines.Order.PointwisePolynomialOrder

/-!
## A disk estimate independent of degree

For a polynomial bounded by M on the circle of radius t, each distinct
root in [0,u], with u < t, costs a factor of at most u/t at any point
of [0,u]. Reflect one linear factor at a time across the circle.
-/

theorem on_circle (p : ℝ[X]) (h : ∀ i, 0 ≤ p.coeff i) (t : ℝ) :
    Bounded p t (p.eval t) := by
  intro z hz
  rw [aeval_eq_sum_range, eval_eq_sum_range]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h i), norm_pow, hz]

theorem Bounded.inside {t M x : ℝ} {p : ℝ[X]} (hp : Bounded p t M)
    (hx : 0 ≤ x) (hxt : x < t) : |p.eval x| ≤ M := by
  have ht := hx.trans_lt hxt
  have hd := (p.differentiable_aeval (𝕜 := ℂ)).diffContOnCl (s := Metric.ball (0 : ℂ) t)
  have he : ‖aeval (x : ℂ) p‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd
    · rw [frontier_ball 0 ht.ne']
      intro z hz
      exact hp z (by simpa [Metric.mem_sphere] using hz)
    · apply subset_closure
      simpa [Metric.mem_ball, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx] using hxt
  have hh : aeval (x : ℂ) p = ((p.eval x : ℝ) : ℂ) := by
    exact eval₂_at_apply (algebraMap ℝ ℂ) x
  simpa only [hh, Complex.norm_real, Real.norm_eq_abs] using he

theorem reflect_circle {t : ℝ} (ht : 0 < t) (y : ℝ) (z : ℂ) (hz : ‖z‖ = t) :
    ‖(t : ℂ) ^ 2 - y * z‖ = t * ‖z - y‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
  have hn := Complex.sq_norm z
  rw [hz, Complex.normSq_apply] at hn
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow]
  linear_combination (t ^ 2 - y ^ 2) * hn

theorem interval_ratio {t u x y : ℝ} (hxt : 0 ≤ x) (hxu : x ≤ u)
    (hyt : 0 ≤ y) (hyu : y ≤ u) (hut : u < t) :
    t ^ 2 * |x - y| ≤ u * |t ^ 2 - y * x| := by
  have hu := hxt.trans hxu
  have ht := hu.trans_lt hut
  have hx : u * x ≤ t ^ 2 := by rw [sq]; exact mul_le_mul hut.le (hxu.trans hut.le) hxt ht.le
  have hy : u * y ≤ t ^ 2 := by rw [sq]; exact mul_le_mul hut.le (hyu.trans hut.le) hyt ht.le
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self (t ^ 2 - y * x)) hu)
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [mul_le_mul_of_nonneg_left hxu (sq_nonneg t),
      mul_le_mul_of_nonneg_left hx hyt]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [mul_le_mul_of_nonneg_left hyu (sq_nonneg t),
      mul_le_mul_of_nonneg_left hy hxt]

theorem root_bound {t u x : ℝ} (hx : 0 ≤ x) (hxu : x ≤ u) (hut : u < t)
    (s : Finset ℝ) {p : ℝ[X]} {M : ℝ} (hb : Bounded p t M)
    (hs : ∀ y ∈ s, y ∈ Set.Icc 0 u ∧ p.eval y = 0) :
    |p.eval x| ≤ (u / t) ^ s.card * M := by
  have hu := hx.trans hxu
  have ht := hu.trans_lt hut
  induction s using Finset.induction_on generalizing p M with
  | empty => simpa using hb.inside hx (hxu.trans_lt hut)
  | @insert y s hy ih =>
    obtain ⟨⟨hy₀, hyu⟩, he⟩ := hs y (mem_insert_self _ _)
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot y from he)
    let r := (C (t ^ 2) - C y * X) * q
    have hr : Bounded r t (t * M) := by
      intro z hz
      specialize hb z hz
      simp only [r, map_mul, map_sub, aeval_C, aeval_X,
        Complex.coe_algebraMap, Complex.ofReal_pow, norm_mul] at hb ⊢
      rw [reflect_circle ht y z hz, mul_assoc]
      exact mul_le_mul_of_nonneg_left hb ht.le
    have hz (w : ℝ) (hw : w ∈ s) : w ∈ Set.Icc 0 u ∧ r.eval w = 0 := by
      obtain ⟨hw', hr'⟩ := hs w (mem_insert_of_mem hw)
      have hn : w ≠ y := by rintro rfl; exact hy hw
      simp only [eval_mul, eval_sub, eval_X, eval_C] at hr'
      have hq := (mul_eq_zero.mp hr').resolve_left (sub_ne_zero.mpr hn)
      exact ⟨hw', by simp [r, hq]⟩
    have h₁ := ih hr hz
    have h₂ : t ^ 2 * |((X - C y) * q).eval x| ≤ u * |r.eval x| := by
      simp only [r, eval_mul, eval_sub, eval_X, eval_C, abs_mul (x - y),
        abs_mul (t ^ 2 - y * x), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (interval_ratio hx hxu hy₀ hyu hut) (abs_nonneg _)
    rw [card_insert_of_notMem hy, pow_succ]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    apply (h₂.trans (mul_le_mul_of_nonneg_left h₁ hu)).trans_eq
    field_simp

end TruthMines.Order.PointwisePolynomialOrder

end

@[expose] public noncomputable section

open Finset Polynomial
open scoped Classical
namespace TruthMines.Order.PointwisePolynomialOrder

/-!
## A countable test order

Use the finite and cofinite subsets of two rows of atoms, together
with the two rows themselves. In a pointwise representation, separating
each singleton from its complement produces a point where membership
of the atom can be read with a fixed positive gap.
-/

instance : Countable Test := by
  apply Set.Countable.to_subtype
  exact ((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_range _)

def small (s : Finset Atom) : Test := ⟨s, .inl (.inl ⟨s, rfl⟩)⟩
def large (s : Finset Atom) : Test := ⟨(s : Set Atom)ᶜ, .inl (.inr ⟨s, rfl⟩)⟩
def row (b : Bool) : Test := ⟨{i : Atom | i.2 = b}, .inr ⟨b, rfl⟩⟩

theorem le_top (a : Test) : a ≤ large ∅ := by
  change (a.val : Set Atom) ⊆ (↑(∅ : Finset Atom) : Set Atom)ᶜ
  simp

theorem atom_le {i : Atom} {a : Test} (h : i ∈ a.val) : small {i} ≤ a := by
  change (↑({i} : Finset Atom) : Set Atom) ⊆ a.val
  simpa

theorem le_coatom {i : Atom} {a : Test} (h : i ∉ a.val) : a ≤ large {i} := by
  change a.val ⊆ (↑({i} : Finset Atom) : Set Atom)ᶜ
  intro j hj
  simpa using (show j ≠ i by rintro rfl; exact h hj)

structure Witnesses (s t : ℝ) (F : Test → ℝ[X]) where
  x : Atom → ℝ
  inside : ∀ i, x i ∈ Set.Icc s t
  gap : Atom → ℝ
  positive : ∀ i, 0 < gap i
  read : ∀ (i : Atom) (a b : Test), i ∈ a.val → i ∉ b.val →
    gap i ≤ (F a - F b).eval (x i)

theorem witnesses {s t : ℝ} {F : Test → ℝ[X]} (h : Realizes s t F) :
    Nonempty (Witnesses s t F) := by
  have hh (i : Atom) : ∃ x ∈ Set.Icc s t,
      (F (large {i})).eval x < (F (small {i})).eval x := by
    have hn : ¬ small {i} ≤ large {i} := by
      intro he
      have hh : i ∈ (large {i}).val := he (show i ∈ (small {i}).val by simp [small])
      simp [large] at hh
    rw [h] at hn
    push Not at hn
    exact hn
  choose x hx hd using hh
  refine ⟨x, hx, fun i => (F (small {i})).eval (x i) - (F (large {i})).eval (x i),
    fun i => sub_pos.mpr (hd i), ?_⟩
  intro i a b ha hb
  rw [eval_sub]
  exact sub_le_sub ((h _ _).mp (atom_le ha) _ (hx i)) ((h _ _).mp (le_coatom hb) _ (hx i))

namespace Witnesses
variable {s t : ℝ} {F : Test → ℝ[X]} (w : Witnesses s t F)

theorem separates (i : Atom) (a b : Test) (ha : i ∈ a.val) (hb : i ∉ b.val) :
    (F b).eval (w.x i) < (F a).eval (w.x i) := by
  have ht := (w.positive i).trans_le (w.read i a b ha hb)
  rwa [eval_sub, sub_pos] at ht

theorem injective : Function.Injective w.x := by
  intro i j he
  by_contra hn
  have h₁ := w.separates i (small {i}) (small {j}) (by simp [small]) (by simp [small, hn])
  have h₂ := w.separates j (small {j}) (small {i}) (by simp [small]) (by simp [small, Ne.symm hn])
  rw [he] at h₁
  exact (not_lt_of_ge h₁.le) h₂

end Witnesses

end TruthMines.Order.PointwisePolynomialOrder

end

@[expose] public noncomputable section

open Finset Polynomial
open scoped Classical
namespace TruthMines.Order.PointwisePolynomialOrder

/-!
## Alternating signs with an interior anchor

A single fixed pair of polynomials, corresponding to the two rows,
prevents all of the witnesses from escaping to the right endpoint.
Then we can prescribe alternating signs on arbitrarily long increasing
lists of witnesses, always keeping the same extra witness on the
positive side.
-/

theorem root_between {p : ℝ[X]} {a b : ℝ}
    (h₁ : 0 < p.eval a) (h₂ : p.eval b < 0) :
    ∃ x ∈ Set.Ioo (min a b) (max a b), p.eval x = 0 := by
  have hc : Continuous (fun x => p.eval x) := p.differentiable.continuous
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact intermediate_value_Ioo' h hc.continuousOn ⟨h₂, h₁⟩
  rw [min_eq_right h, max_eq_left h]
  exact intermediate_value_Ioo h hc.continuousOn ⟨h₂, h₁⟩

namespace Witnesses
variable {s t : ℝ} {F : Test → ℝ[X]} (w : Witnesses s t F)
include w

theorem interior :
    ∃ u < t, ∃ a : ℕ → Atom, Function.Injective a ∧ ∀ n, w.x (a n) ≤ u := by
  let p := F (row true) - F (row false)
  have hp (n : ℕ) : 0 < p.eval (w.x (n, true)) := by
    simpa [p] using w.separates (n, true) (row true) (row false) (by simp [row]) (by simp [row])
  have hn (n : ℕ) : p.eval (w.x (n, false)) < 0 := by
    simpa [p] using w.separates (n, false) (row false) (row true) (by simp [row]) (by simp [row])
  have hne : p ≠ 0 := by intro h; have := hp 0; simp [h] at this
  let r := p.roots.toFinset.filter (· < t)
  have hh (n : ℕ) : ∃ y ∈ r, min (w.x (n, true)) (w.x (n, false)) < y := by
    obtain ⟨y, hy, he⟩ := root_between (hp n) (hn n)
    have hyt := hy.2.trans_le (max_le (w.inside _).2 (w.inside _).2)
    exact ⟨y, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hne).mpr he), hyt⟩, hy.1⟩
  obtain ⟨z, hz, _⟩ := hh 0
  let u := r.max' ⟨z, hz⟩
  have hu : u < t := (mem_filter.mp (r.max'_mem ⟨z, hz⟩)).2
  let a (n : ℕ) : Atom := (n, decide (w.x (n, true) ≤ w.x (n, false)))
  refine ⟨u, hu, a, fun _ _ h => congrArg Prod.fst h, fun n => ?_⟩
  obtain ⟨y, hy, he⟩ := hh n
  apply le_trans _ (show y ≤ u from le_max' _ _ hy)
  by_cases ht : w.x (n, true) ≤ w.x (n, false)
  · simpa [a, ht, min_eq_left ht] using he.le
  · simpa [a, ht, min_eq_right (le_of_not_ge ht)] using he.le

/-- Select n disjoint intervals with endpoints among the witnesses
of positive indices, keeping index zero free. -/
theorem pairs (a : ℕ → Atom) (ha : Function.Injective a) (n : ℕ) :
    ∃ l r : Fin n → ℕ,
      (∀ i, 0 < l i ∧ 0 < r i ∧ w.x (a (l i)) < w.x (a (r i))) ∧
      ∀ i j, i < j → w.x (a (r i)) < w.x (a (l j)) := by
  let y (i : ℕ) := w.x (a (i + 1))
  have hy : Function.Injective y := by
    intro i j h
    exact Nat.succ.inj (ha (w.injective h))
  let p := (range (2 * n)).image y
  have hc : p.card = 2 * n := by unfold p; rw [card_image_of_injective _ hy, card_range]
  let e := p.orderEmbOfFin hc
  have h (i : Fin (2 * n)) : ∃ k : ℕ, 0 < k ∧ w.x (a k) = e i := by
    obtain ⟨k, _, hk⟩ := mem_image.mp (p.orderEmbOfFin_mem hc i)
    exact ⟨k + 1, Nat.succ_pos _, hk⟩
  choose k hk he using h
  let L (i : Fin n) : Fin (2 * n) := ⟨2 * i.val, by omega⟩
  let R (i : Fin n) : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
  refine ⟨fun i => k (L i), fun i => k (R i), fun i => ⟨hk _, hk _, ?_⟩, fun i j hij => ?_⟩
  · rw [he, he]
    exact e.strictMono (show L i < R i from Nat.lt_succ_self _)
  · rw [he, he]
    exact e.strictMono (show R i < L j by change 2 * i.val + 1 < 2 * j.val; omega)

theorem oscillate (a : ℕ → Atom) (ha : Function.Injective a) {u : ℝ}
    (hu : ∀ i, w.x (a i) ≤ u) (n : ℕ) :
    ∃ A B : Test, ∃ roots : Finset ℝ, roots.card = n ∧
      w.gap (a 0) ≤ (F A - F B).eval (w.x (a 0)) ∧
      ∀ y ∈ roots, y ∈ Set.Icc s u ∧ (F A - F B).eval y = 0 := by
  obtain ⟨l, r, hl, hr⟩ := w.pairs a ha n
  let S := insert (a 0) (univ.image (fun i => a (l i)))
  let A := small S
  let B := large S
  let p := F A - F B
  have hpos (i : Atom) (hi : i ∈ S) : w.gap i ≤ p.eval (w.x i) :=
    w.read i A B hi (by simp [B, large, hi])
  have hneg (i : Fin n) : a (r i) ∉ S := by
    have h₀ : a (r i) ≠ a 0 := fun h => (hl i).2.1.ne' (ha h)
    unfold S; rw [mem_insert, mem_image]
    rintro (he | ⟨j, _, hj⟩)
    · exact h₀ he
    replace hj := congrArg w.x hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hr i j hij).ne hj.symm
    · subst j; exact (hl i).2.2.ne hj
    · exact ((hl j).2.2.trans ((hr j i hij).trans (hl i).2.2)).ne hj
  have hroot (i : Fin n) : ∃ y ∈ Set.Ioo (w.x (a (l i))) (w.x (a (r i))), p.eval y = 0 := by
    have hp := (w.positive _).trans_le (hpos (a (l i)) (by simp [S]))
    have hn : p.eval (w.x (a (r i))) < 0 := by
      unfold p; rw [eval_sub, sub_neg]
      exact w.separates _ B A (by simp [B, large, hneg i]) (hneg i)
    simpa only [min_eq_left (hl i).2.2.le, max_eq_right (hl i).2.2.le] using root_between hp hn
  choose z hz he using hroot
  have hz' : StrictMono z := fun i j h => (hz i).2.trans ((hr i j h).trans (hz j).1)
  refine ⟨A, B, univ.image z, by rw [card_image_of_injective _ hz'.injective, card_univ,
    Fintype.card_fin], hpos _ (mem_insert_self _ _), ?_⟩
  intro y hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hy
  exact ⟨⟨(w.inside _).1.trans (hz i).1.le, (hz i).2.le.trans (hu _)⟩, he i⟩

end Witnesses

end TruthMines.Order.PointwisePolynomialOrder

end
