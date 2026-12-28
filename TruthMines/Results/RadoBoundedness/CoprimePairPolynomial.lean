module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Polynomial inequalities for a coprime pair

On each of three coefficient regions the two projective coordinates are
nonnegative. After homogenization, the claimed difference has nonnegative
coefficients. The checker below multiplies dense bivariate polynomials and
tests the sign of every integer coefficient. Both signs of the product are
checked to bound its absolute value.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace TruthMines.RadoBoundedness

/-- The degree-thirteen inequality used with the coprime-pair divisibility. -/
def pairArchIneq (s u v w : ℝ) : Prop :=
  s^2 * |(u+v)*(u+w)|^3 * |u+v+w|^5 ≤ 61 * |u|^3 * (|v| * |w|)^5

private def plus {α : Type} (add : α → α → α) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => add x y :: plus add xs ys

private def times {α : Type} (z : α) (add mul : α → α → α) :
    List α → List α → List α
  | [], _ => []
  | x :: xs, ys => plus add (ys.map (mul x)) (z :: times z add mul xs ys)

private def horner {α : Type} (f : α → ℝ) (t : ℝ) : List α → ℝ
  | [] => 0
  | x :: xs => f x + t * horner f t xs

private theorem horner_plus {α : Type} {f : α → ℝ} {add : α → α → α}
    (h : ∀ a b, f (add a b) = f a + f b) (t : ℝ) (xs ys : List α) :
    horner f t (plus add xs ys) = horner f t xs + horner f t ys := by
  induction xs generalizing ys with
  | nil => simp [plus, horner]
  | cons x xs ih =>
    cases ys with
    | nil => simp [plus, horner]
    | cons y ys => simp only [plus, horner, h, ih]; ring

private theorem horner_map {α : Type} {f : α → ℝ} (t k : ℝ) (g : α → α)
    (h : ∀ a, f (g a) = k * f a) (xs : List α) :
    horner f t (xs.map g) = k * horner f t xs := by
  induction xs with
  | nil => simp [horner]
  | cons x xs ih => simp only [List.map_cons, horner, h, ih]; ring

private theorem horner_times {α : Type} {f : α → ℝ} {z : α} {add mul : α → α → α}
    (hz : f z = 0) (ha : ∀ a b, f (add a b) = f a + f b)
    (hm : ∀ a b, f (mul a b) = f a * f b) (t : ℝ) (xs ys : List α) :
    horner f t (times z add mul xs ys) = horner f t xs * horner f t ys := by
  induction xs with
  | nil => simp [times, horner]
  | cons x xs ih =>
    simp only [times, horner_plus ha, horner_map t (f x) (mul x) (hm x),
      horner, hz, ih]; ring

private abbrev Poly := List (List ℤ)
private def value (p q : ℝ) : Poly → ℝ := horner (horner (fun n : ℤ => (n : ℝ)) q) p
private def pAdd : Poly → Poly → Poly := plus (plus (·+·))
private def pMul : Poly → Poly → Poly :=
  times [] (plus (·+·)) (times 0 (·+·) (·*·))

private theorem value_add (p q : ℝ) (a b : Poly) :
    value p q (pAdd a b) = value p q a + value p q b :=
  horner_plus (horner_plus (fun _ _ => Int.cast_add ..) q) p a b

private theorem value_mul (p q : ℝ) (a b : Poly) :
    value p q (pMul a b) = value p q a * value p q b :=
  horner_times (f := horner (fun n : ℤ => (n : ℝ)) q) (z := []) rfl (horner_plus (fun _ _ => Int.cast_add ..) q)
    (horner_times Int.cast_zero (fun _ _ => Int.cast_add ..) (fun _ _ => Int.cast_mul ..) q) p a b

private inductive Expr
  | lit (n : ℤ)
  | x
  | y
  | plus (a b : Expr)
  | times (a b : Expr)
  deriving Inhabited

private instance : Add Expr := ⟨Expr.plus⟩
private instance : Mul Expr := ⟨Expr.times⟩
private instance : Neg Expr := ⟨fun a => Expr.lit (-1) * a⟩
private instance (n : ℕ) : OfNat Expr n := ⟨Expr.lit n⟩
private def epow (a : Expr) : ℕ → Expr
  | 0 => 1
  | n+1 => epow a n * a
private instance : HPow Expr ℕ Expr := ⟨epow⟩

private def coeffs : Expr → Poly
  | .lit n => [[n]]
  | .x => [[],[1]]
  | .y => [[0,1]]
  | .plus a b => pAdd (coeffs a) (coeffs b)
  | .times a b => pMul (coeffs a) (coeffs b)

private def eval (p q : ℝ) : Expr → ℝ
  | .lit n => n
  | .x => p
  | .y => q
  | .plus a b => eval p q a + eval p q b
  | .times a b => eval p q a * eval p q b

private theorem coeffs_spec (e : Expr) (p q : ℝ) :
    value p q (coeffs e) = eval p q e := by
  induction e with
  | lit _ | x | y => simp [coeffs, value, horner, eval]
  | plus a b ha hb => simp only [coeffs, value_add, eval, ha, hb]
  | times a b ha hb => simp only [coeffs, value_mul, eval, ha, hb]

private theorem horner_nonneg {α : Type} {f : α → ℝ} (t : ℝ) (ht : 0 ≤ t)
    (xs : List α) (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ horner f t xs := by
  induction xs with
  | nil => simp [horner]
  | cons x xs ih =>
    exact add_nonneg (h x (by simp)) (mul_nonneg ht (ih (fun y hy => h y (by simp [hy]))))

private def pNeg : Poly → Poly := List.map (List.map (-·))

private theorem value_neg (p q : ℝ) (a : Poly) :
    value p q (pNeg a) = -value p q a := by
  have h1 (r : List ℤ) : horner (fun n : ℤ => (n : ℝ)) q (r.map (-·)) =
      (-1 : ℝ) * horner (fun n : ℤ => (n : ℝ)) q r :=
    horner_map q (-1) (-·) (fun a => by simp) r
  simpa [pNeg, value] using horner_map p (-1) (List.map (-·)) h1 a

private def positivePoly (P : Poly) : Bool :=
  P.all fun a => a.all fun n => decide (0 ≤ n)

private theorem positivePoly_spec {P : Poly} (h : positivePoly P = true)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ value p q P := by
  apply horner_nonneg p hp
  intro row hr
  apply horner_nonneg q hq
  intro n hn
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h row hr) n hn
  exact_mod_cast (of_decide_eq_true h' : 0 ≤ n)

private def signTests (s u v w U V W : Expr) : Expr × Expr :=
  let L := 61*U^3*(V*W)^5
  let R := s^2*((u+v)*(u+w))^3*(u+v+w)^5
  (L, R)

private def both (e : Expr × Expr) : Bool :=
  let pL := coeffs e.1
  let pR := coeffs e.2
  positivePoly (pAdd pL pR) && positivePoly (pAdd pL (pNeg pR))

private theorem eval_add (p q : ℝ) (a b : Expr) : eval p q (a+b) = eval p q a + eval p q b := rfl
private theorem eval_mul (p q : ℝ) (a b : Expr) : eval p q (a*b) = eval p q a * eval p q b := rfl
private theorem eval_pow (p q : ℝ) (a : Expr) (n : ℕ) :
    eval p q (a^n) = eval p q a ^ n := by
  induction n with
  | zero => change ((1:ℤ):ℝ) = _; simp
  | succ n ih =>
    change eval p q (a^n * a) = _
    rw [eval_mul, ih, pow_succ]

private theorem signTests_spec {s u v w U V W : Expr} (h : both (signTests s u v w U V W) = true)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hU : eval p q U = |eval p q u|)
    (hV : eval p q V = |eval p q v|) (hW : eval p q W = |eval p q w|) :
    pairArchIneq (eval p q s) (eval p q u) (eval p q v) (eval p q w) := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := positivePoly_spec hl hp hq
  have h₂ := positivePoly_spec hr hp hq
  rw [value_add, coeffs_spec, coeffs_spec] at h₁
  rw [value_add, value_neg, coeffs_spec, coeffs_spec] at h₂
  simp only [signTests, eval_add, eval_mul, eval_pow, hU,hV,hW] at h₁ h₂
  rw [show eval p q 61 = 61 by change ((61 : ℤ):ℝ) = 61; norm_num] at h₁ h₂
  have hmod : |(eval p q s)^2*((eval p q u+eval p q v)*(eval p q u+eval p q w))^3*
      (eval p q u+eval p q v+eval p q w)^5| ≤
      61 * |eval p q u|^3 * (|eval p q v| * |eval p q w|)^5 := by
    apply abs_le.mpr
    constructor <;> linarith
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (eval p q s)), abs_pow, abs_pow] at hmod
  exact hmod

/-- Multiplying all four arguments by the same nonnegative factor preserves
the inequality, since both sides have degree thirteen. -/
theorem pairArchIneq_scale {s u v w t : ℝ} (ht : 0 ≤ t) (h : pairArchIneq s u v w) :
    pairArchIneq (t*s) (t*u) (t*v) (t*w) := by
  unfold pairArchIneq at h ⊢
  convert mul_le_mul_of_nonneg_left h (pow_nonneg ht 13) using 1 <;>
    simp only [← mul_add, abs_mul, abs_of_nonneg ht, mul_pow] <;> ring

private inductive Region | below | between | above

private def triple {α : Type} [Add α] [Mul α] (region : Region) (p q r : α) : α × α × α :=
  match region with
  | .below =>
    let d := p+p+q+r
    let x := p+r
    let y := p+q+r
    (x*x,y*y,d*d)
  | .between =>
    let d := p+q+r
    let x := q+r
    let y := p+r
    (x*x*y,d*d*d,d*d*y)
  | .above =>
    let d := p+p+q+r
    let x := p+q+r
    let y := p+r
    (d*y,d*x,x*y)

private def checkRegion (region : Region) : Bool :=
  let (a,b,c) := triple region Expr.x Expr.y 1
  match region with
  | .below =>
    both (signTests a a b (-c) a b c) && both (signTests a b a (-c) b a c)
  | .between =>
    both (signTests a a b (-c) a b c) && both (signTests a (-c) a b c a b)
  | .above =>
    both (signTests c a b (-c) a b c) && both (signTests c (-c) a b c a b)

private theorem check_below : checkRegion .below = true := by decide +kernel
private theorem check_between : checkRegion .between = true := by decide +kernel
private theorem check_above : checkRegion .above = true := by decide +kernel

private theorem regions_checked (region : Region) : checkRegion region = true := by
  cases region
  · exact check_below
  · exact check_between
  · exact check_above

private def conclusions (region : Region) (a b c : ℝ) : Prop :=
  match region with
  | .below => pairArchIneq a a b (-c) ∧ pairArchIneq a b a (-c)
  | .between => pairArchIneq a a b (-c) ∧ pairArchIneq a (-c) a b
  | .above => pairArchIneq c a b (-c) ∧ pairArchIneq c (-c) a b

private theorem region_at_one (region : Region) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let (a,b,c) := triple region p q 1
    conclusions region a b c := by
  have check := regions_checked region
  cases region <;> (
    simp only [checkRegion, triple, Bool.and_eq_true_iff] at check
    obtain ⟨h₁,h₂⟩ := check
    constructor
    · convert signTests_spec h₁ hp hq ?_ ?_ ?_ using 1 <;>
        simp only [eval] <;>
        simp (disch := positivity) only [Nat.cast_one, Int.cast_neg, Int.cast_one, neg_one_mul,
          abs_neg, abs_of_nonneg]
    · convert signTests_spec h₂ hp hq ?_ ?_ ?_ using 1 <;>
        simp only [eval] <;>
        simp (disch := positivity) only [Nat.cast_one, Int.cast_neg, Int.cast_one, neg_one_mul,
          abs_neg, abs_of_nonneg])

private theorem scale_conclusions (region : Region) {a b c t : ℝ} (ht : 0 ≤ t)
    (h : conclusions region a b c) : conclusions region (t*a) (t*b) (t*c) := by
  cases region <;> exact ⟨by simpa only [mul_neg] using pairArchIneq_scale ht h.1,
    by simpa only [mul_neg] using pairArchIneq_scale ht h.2⟩

private theorem homogeneous_region (region : Region) {p q r : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r) :
    let (a,b,c) := triple region p q r
    conclusions region a b c := by
  have h := region_at_one region (div_nonneg hp hr.le) (div_nonneg hq hr.le)
  cases region <;> dsimp only [triple] at h ⊢
  · convert scale_conclusions .below (sq_nonneg r) h using 1 <;> field_simp [hr.ne']
  · convert scale_conclusions .between (pow_nonneg hr.le 3) h using 1 <;> field_simp [hr.ne']
  · convert scale_conclusions .above (sq_nonneg r) h using 1 <;> field_simp [hr.ne']

theorem coprime_pair_projective_I (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r) :
    let D := 2*p+q+r
    let X := p+r
    let Y := p+q+r
    let a := X^2
    let b := Y^2
    let c := D^2
    pairArchIneq a a b (-c) ∧ pairArchIneq a b a (-c) := by
  simpa only [triple, conclusions, sq, two_mul] using homogeneous_region .below hp hq hr

theorem coprime_pair_projective_II (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r) :
    let D := p+q+r
    let X := q+r
    let Y := p+r
    let a := X^2*Y
    let b := D^3
    let c := D^2*Y
    pairArchIneq a a b (-c) ∧ pairArchIneq a (-c) a b := by
  simpa only [triple, conclusions, pow_succ, pow_zero, one_mul] using homogeneous_region .between hp hq hr

theorem coprime_pair_projective_III (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 < r) :
    let D := 2*p+q+r
    let X := p+q+r
    let Y := p+r
    let a := D*Y
    let b := D*X
    let c := X*Y
    pairArchIneq c a b (-c) ∧ pairArchIneq c (-c) a b := by
  simpa only [triple, conclusions, two_mul] using homogeneous_region .above hp hq hr

end TruthMines.RadoBoundedness
