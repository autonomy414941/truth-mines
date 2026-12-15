module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# From rectangles to triangles by bisection

A boundary is recorded by its action on arbitrary edge functions, with a sign
for traversing an edge in reverse. The estimates here work with subadditive
filling costs. In particular we need neither real multiples of fillings nor
a linear functional certifying a lower bound.

To split one side of a parallelogram as a sum of two vectors we incur two
triangular errors at the ends. Bisecting the side repeatedly sends their total
cost to zero. This gives separate subadditivity with the coefficients needed
to estimate the area of a projection of a cube.
-/

@[expose] public noncomputable section

open Filter Topology

namespace TruthMines.CircleFillingArea.Rectangles

abbrev Chain (E : Type*) := (E → E → ℝ) → ℝ

variable {E : Type*}

def edge (x y : E) : Chain E := fun W ↦ W x y - W y x

lemma edge_self (x : E) : edge x x = 0 := by ext; simp [edge]

lemma edge_rev (x y : E) : edge x y = -edge y x := by ext; simp [edge]

def tri (x y z : E) : Chain E := edge x y + edge y z - edge x z

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def box (x u v : E) : Chain E :=
  edge x (x + u) + edge (x + u) (x + u + v) - edge (x + v) (x + u + v) - edge x (x + v)

/-- Properties of an upper bound on the cost of filling an integral chain.
The initial triangular estimate only needs a quadratic bound. -/
structure Budget (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  fits : Chain E → ℝ → Prop
  zero : fits 0 0
  add : ∀ {z w a b}, fits z a → fits w b → fits (z + w) (a + b)
  neg : ∀ {z a}, fits z a → fits (-z) a
  mono : ∀ {z a b}, fits z a → a ≤ b → fits z b
  close : ∀ {z a}, (∀ ε : ℝ, 0 < ε → fits z (a + ε)) → fits z a
  bisect : ∀ x u, fits (tri x (x + u) (x + u + u)) 0
  coarse : ∀ x u v, fits (tri x (x + u) (x + v)) (4 * (‖u‖ + ‖v‖) ^ 2)
  rectangle : ∀ x u v, fits (box x u v) (‖u‖ * ‖v‖)

namespace Budget

variable {B : Budget E} {u v w : E} {d e : ℝ}

lemma sub {z w : Chain E} {a b : ℝ} (hz : B.fits z a) (hw : B.fits w b) :
    B.fits (z - w) (a + b) := by
  rw [sub_eq_add_neg]
  exact B.add hz (B.neg hw)

lemma limit {z : Chain E} {a : ℝ} {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 a))
    (h : ∀ n : ℕ, B.fits z (f n)) : B.fits z a := by
  apply B.close
  intro ε hε
  obtain ⟨n, hn⟩ := (hf.eventually_lt_const (show a < a + ε by linarith)).exists
  exact B.mono (h n) hn.le

private lemma vanish (a : ℝ) : Tendsto (fun n : ℕ ↦ a * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul a

/-- A rectangular cost bound uniform in translation and dilation. -/
def Pair (B : Budget E) (u v : E) (d : ℝ) : Prop :=
  ∀ (x : E) (s : ℝ), B.fits (box x (s • u) (s • v)) (s ^ 2 * d)

theorem product (B : Budget E) (u v : E) : B.Pair u v (‖u‖ * ‖v‖) := by
  intro x s
  convert B.rectangle x (s • u) (s • v) using 1
  rw [norm_smul, norm_smul, Real.norm_eq_abs, mul_mul_mul_comm, ← sq, sq_abs]

lemma Pair.mono (h : B.Pair u v d) (he : d ≤ e) : B.Pair u v e :=
  fun x s ↦ B.mono (h x s) (mul_le_mul_of_nonneg_left he (sq_nonneg _))

lemma Pair.swap (h : B.Pair u v d) : B.Pair v u d := by
  intro x s
  have he : box x (s • v) (s • u) = -box x (s • u) (s • v) := by
    unfold box
    rw [add_right_comm x (s • v) (s • u)]
    abel
  rw [he]
  exact B.neg (h _ _)

private lemma split (B : Budget E) {x u v : E} {r : ℝ}
    (h : ∀ y, B.fits (box y u v) r) : B.fits (box x (u + u) v) (2 * r) := by
  have he : box x (u + u) v =
      (box x u v + box (x + u) u v) - tri x (x + u) (x + u + u) +
        tri (x + v) (x + v + u) (x + v + u + u) := by
    unfold box tri
    rw [← add_assoc x u u, add_right_comm x v u, add_right_comm (x + u) v u]
    abel
  rw [he]
  convert B.add (sub (B.add (h x) (h (x + u))) (B.bisect x u))
    (B.bisect (x + v) u) using 1
  ring

private lemma glue {x u v w : E} {d e : ℝ} (h : B.fits (box x u w) d)
    (k : B.fits (box (x + u) v w) e) :
    B.fits (box x (u + v) w) (d + e + 2 * (4 * (‖u‖ + ‖u + v‖) ^ 2)) := by
  have he : box x (u + v) w =
      (box x u w + box (x + u) v w) - tri x (x + u) (x + (u + v)) +
        tri (x + w) (x + w + u) (x + w + (u + v)) := by
    unfold box tri
    rw [← add_assoc x u v, ← add_assoc (x + w) u v,
      add_right_comm x w u, add_right_comm (x + u) w v]
    abel
  rw [he]
  convert B.add (sub (B.add h k) (B.coarse x u (u + v)))
    (B.coarse (x + w) u (u + v)) using 1
  ring

private lemma stretch (h : B.Pair u v d) (x : E) (s : ℝ) (m : ℕ) :
    B.fits (box x (s • u) (((2 : ℝ) ^ m * s) • v)) (s ^ 2 * 2 ^ m * d) := by
  suffices B.fits (box x (((2 : ℝ) ^ m * s) • v) (s • u)) (s ^ 2 * 2 ^ m * d) by
    have he : box x (s • u) (((2 : ℝ) ^ m * s) • v) =
        -box x (((2 : ℝ) ^ m * s) • v) (s • u) := by
      unfold box
      rw [add_right_comm x (s • u)]
      abel
    rw [he]
    exact B.neg this
  induction m generalizing x with
  | zero => simpa using h.swap x s
  | succ m ih =>
    rw [pow_succ, mul_right_comm (2 ^ m : ℝ), mul_two, add_smul]
    convert B.split (fun y ↦ ih y) using 1
    ring

theorem Pair.add (h : B.Pair u w d) (k : B.Pair v w e) :
    B.Pair (u + v) w (d + e) := by
  let c := 8 * (‖u‖ + ‖u + v‖) ^ 2
  have bound (n m : ℕ) (x : E) (s : ℝ) :
      B.fits (box x (s • (u + v)) (((2 : ℝ) ^ m * s) • w))
        (s ^ 2 * 2 ^ m * (d + e) + s ^ 2 * c * (1 / 2 : ℝ) ^ n) := by
    induction n generalizing m x s with
    | zero =>
      rw [smul_add]
      convert glue (stretch h x s m) (stretch k (x + s • u) s m) using 1
      rw [← smul_add, norm_smul, norm_smul, Real.norm_eq_abs, ← mul_add |s|, mul_pow, sq_abs]
      unfold c
      ring
    | succ n ih =>
      have he : s • (u + v) = (s / 2) • (u + v) + (s / 2) • (u + v) := by module
      rw [he, show (2 : ℝ) ^ m * s = 2 ^ (m + 1) * (s / 2) by ring]
      convert B.split (fun y ↦ ih (m + 1) y (s / 2)) using 1
      ring
  intro x s
  have hb (n : ℕ) := bound n 0 x s
  simp only [pow_zero, one_mul, mul_one] at hb
  apply limit _ hb
  simpa using (vanish (s ^ 2 * c)).const_add (s ^ 2 * (d + e))

lemma Pair.radd (h : B.Pair u v d) (k : B.Pair u w e) : B.Pair u (v + w) (d + e) :=
  (h.swap.add k.swap).swap

lemma Pair.flip (h : B.Pair u v d) : B.Pair (-u) v d := by
  intro x s
  have he : box x (s • (-u)) (s • v) = -box (x - s • u) (s • u) (s • v) := by
    rw [smul_neg]
    unfold box
    rw [← sub_eq_add_neg, sub_add_cancel, edge_rev x (x - s • u),
      edge_rev (x + s • v) (x - s • u + s • v)]
    abel
  rw [he]
  exact B.neg (h _ _)

lemma Pair.dilate (h : B.Pair u v d) (a : ℝ) : B.Pair (a • u) (a • v) (a ^ 2 * d) := by
  intro x s
  rw [smul_smul, smul_smul, ← mul_assoc, ← mul_pow]
  exact h _ _

lemma Pair.nat (h : B.Pair u v d) (n : ℕ) : B.Pair ((n : ℝ) • u) v (n * d) := by
  induction n with
  | zero => simpa using B.product (0 : E) v
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul, add_mul, one_mul]
    exact ih.add h

lemma Pair.divide (h : B.Pair u v d) {n : ℕ} (hn : 0 < n) :
    B.Pair ((n : ℝ)⁻¹ • u) v (d / n) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have ht := ((h.swap.nat n).swap).dilate (n : ℝ)⁻¹
  rw [inv_smul_smul₀ hn'] at ht
  convert ht using 1
  field_simp

lemma Pair.scale_pos (h : B.Pair u v d) {a : ℝ} (ha : 0 ≤ a) : B.Pair (a • u) v (a * d) := by
  let p (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ * ⌊a * ((n + 1 : ℕ) : ℝ)⌋₊
  have hlim : Tendsto p atTop (𝓝 a) := by
    have h₀ : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have h₁ (n : ℕ) : a - ((n + 1 : ℕ) : ℝ)⁻¹ ≤ p n ∧ p n ≤ a := by
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      unfold p
      rw [inv_mul_eq_div, le_div_iff₀ hn, div_le_iff₀ hn, sub_mul, inv_mul_cancel₀ hn.ne']
      exact ⟨by linarith [Nat.lt_floor_add_one (a * ((n + 1 : ℕ) : ℝ))],
        Nat.floor_le (mul_nonneg ha hn.le)⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using h₀.const_sub a) tendsto_const_nhds (fun n ↦ (h₁ n).1) (fun n ↦ (h₁ n).2)
  have he (n : ℕ) : B.Pair (p n • u) v (p n * d) := by
    unfold p
    rw [mul_smul, mul_assoc, inv_mul_eq_div]
    exact (h.nat _).divide (Nat.succ_pos n)
  intro x s
  have h₁ (n : ℕ) := (he n).add (B.product (a • u - p n • u) v)
  simp only [add_sub_cancel] at h₁
  apply limit _ (fun n ↦ h₁ n x s)
  have ht := (hlim.mul_const d).add
    (((tendsto_const_nhds (x := a • u)).sub (hlim.smul_const u)).norm.mul_const ‖v‖)
  simpa using ht.const_mul (s ^ 2)

lemma Pair.scale (h : B.Pair u v d) (a : ℝ) : B.Pair (a • u) v (|a| * d) := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    exact h.scale_pos ha
  · rw [abs_of_nonpos ha]
    simpa using (h.scale_pos (neg_nonneg.mpr ha)).flip

lemma diagonal (B : Budget E) (u : E) : B.Pair u u 0 := by
  intro x s
  rw [mul_zero, show box x (s • u) (s • u) = 0 by unfold box; abel]
  exact B.zero

lemma Pair.shear (h : B.Pair u v d) (a : ℝ) : B.Pair u (v + a • u) d := by
  simpa using h.radd (((B.diagonal u).scale a).swap)

private lemma four (B : Budget E) (x u v : E) {d e : ℝ}
    (h : B.fits (box x u v) d) (k : ∀ y, B.fits (tri y (y + u) (y + v)) e) :
    B.fits (tri x (x + (u + u)) (x + (v + v))) (d + 2 * e) := by
  have hc := B.bisect (x + u + u) (v - u)
  rw [show x + u + u + (v - u) = x + u + v by abel,
      show x + u + v + (v - u) = x + v + v by abel] at hc
  have he : tri x (x + (u + u)) (x + (v + v)) =
      box x u v + tri (x + u) (x + u + u) (x + u + v) +
      tri (x + v) (x + v + u) (x + v + v) - tri x (x + u) (x + u + u) -
      tri (x + u + u) (x + u + v) (x + v + v) + tri x (x + v) (x + v + v) := by
    unfold box tri
    rw [← add_assoc x u u, ← add_assoc x v v, add_right_comm x v u]
    abel
  rw [he]
  convert B.add (sub (sub (B.add (B.add h (k (x + u))) (k (x + v))) (B.bisect x u)) hc)
    (B.bisect x v) using 1
  ring

/-- The area estimate for a parallelogram descends to one of its halves.
This uses arbitrarily fine integral subdivisions. -/
theorem Pair.triangle (h : B.Pair u v d) (x : E) :
    B.fits (tri x (x + u) (x + v)) (d / 2) := by
  let c := 4 * (‖u‖ + ‖v‖) ^ 2 - d / 2
  have bound (n : ℕ) (y : E) (s : ℝ) :
      B.fits (tri y (y + s • u) (y + s • v))
        (s ^ 2 * (d / 2 + c * (1 / 2 : ℝ) ^ n)) := by
    induction n generalizing y s with
    | zero =>
      convert B.coarse y (s • u) (s • v) using 1
      rw [norm_smul, norm_smul, Real.norm_eq_abs, ← mul_add |s|, mul_pow, sq_abs]
      unfold c
      ring
    | succ n ih =>
      rw [show s • u = (s / 2) • u + (s / 2) • u by module,
        show s • v = (s / 2) • v + (s / 2) • v by module]
      convert B.four y _ _ (h y (s / 2)) (fun z ↦ ih z (s / 2)) using 1
      ring
  have hb (n : ℕ) := bound n x 1
  simp only [one_smul, one_pow, one_mul] at hb
  apply limit _ hb
  simpa using (vanish c).const_add (d / 2)

end Budget

end TruthMines.CircleFillingArea.Rectangles
