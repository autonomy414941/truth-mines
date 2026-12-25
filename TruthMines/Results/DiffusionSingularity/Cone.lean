module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

/-! A positive certificate is a finite sum of products with nonnegative
coefficients. The indeterminates need not be algebraically independent.
All orders in this file are orders on certificates. Pointwise positivity
alone would not suffice to synthesize a finite mass-action field. -/

variable {Ω : Type}

def C (r : ℝ) : Ω → ℝ := fun _ => r

@[simp] lemma c_apply (r : ℝ) (x : Ω) : C r x = r := rfl
@[simp] lemma c_zero : C 0 = (0 : Ω → ℝ) := rfl
@[simp] lemma c_one : C 1 = (1 : Ω → ℝ) := rfl
lemma c_mul (a b : ℝ) : C (a*b) = (C a * C b : Ω → ℝ) := rfl
lemma c_neg (a : ℝ) : C (-a) = (-C a : Ω → ℝ) := rfl

/-- Arithmetic on nonnegative certificates, independent of the chosen generators. -/
structure Cone (Ω : Type) where
  mem : (Ω → ℝ) → Prop
  const : ∀ {a : ℝ}, 0 ≤ a → mem (C a)
  add : ∀ {a b}, mem a → mem b → mem (a+b)
  mul : ∀ {a b}, mem a → mem b → mem (a*b)

instance : CoeFun (Cone Ω) (fun _ => (Ω → ℝ) → Prop) := ⟨Cone.mem⟩

namespace Cone

variable (P : Cone Ω) {x y z : Ω → ℝ} {a b c d : ℝ}

@[simp] lemma zero : P 0 := P.const (a := 0) le_rfl
@[simp] lemma one : P 1 := P.const (a := 1) zero_le_one

lemma of_eq (h : P x) (he : x = y) : P y := he ▸ h
lemma of_ring (h : P x) (he : ∀ i, x i = y i) : P y := P.of_eq h (funext he)
lemma scale (ha : 0 ≤ a) (hx : P x) : P (C a * x) := P.mul (P.const ha) hx
lemma pow (hx : P x) (n : ℕ) : P (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact P.one
  | succ n ih => rw [pow_succ]; exact P.mul ih hx

lemma sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) (h : ∀ i ∈ s, P (f i)) :
    P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact P.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact P.add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Both bounds are certified, including their sign. -/
structure Bound (x : Ω → ℝ) (a b : ℝ) : Prop where
  lo : P (x - C a)
  hi : P (C b - x)
  le : a ≤ b

lemma bound_const {a b c : ℝ} (ha : a ≤ c) (hb : c ≤ b) : P.Bound (C c) a b :=
  ⟨P.const (a := c-a) (sub_nonneg.mpr ha), P.const (a := b-c) (sub_nonneg.mpr hb), ha.trans hb⟩

lemma bound_self (a : ℝ) : P.Bound (C a) a a := P.bound_const le_rfl le_rfl

lemma lower {x : Ω → ℝ} {a b : ℝ} (h : P (x - C a)) (hab : b ≤ a) : P (x - C b) :=
  P.of_ring (P.add h (P.const (a := a-b) (sub_nonneg.mpr hab))) fun i => by simp

lemma upper {x : Ω → ℝ} {a b : ℝ} (h : P (C a - x)) (hab : a ≤ b) : P (C b - x) :=
  P.of_ring (P.add h (P.const (a := b-a) (sub_nonneg.mpr hab))) fun i => by simp

lemma strip {x : Ω → ℝ} {a : ℝ} (h : P (x - C a)) (ha : 0 ≤ a) : P x :=
  P.of_ring (P.add h (P.const ha)) fun i => by simp

variable {P}

lemma Bound.weaken {a' b' : ℝ} (h : P.Bound x a b) (ha : a' ≤ a) (hb : b ≤ b') :
    P.Bound x a' b' := ⟨P.lower h.lo ha, P.upper h.hi hb, ha.trans (h.le.trans hb)⟩

lemma Bound.nonneg (h : P.Bound x a b) (ha : 0 ≤ a) : P x := P.strip h.lo ha

lemma Bound.add (hx : P.Bound x a b) (hy : P.Bound y c d) : P.Bound (x+y) (a+c) (b+d) :=
  ⟨P.of_ring (P.add hx.lo hy.lo) (fun i => by simp; ring),
   P.of_ring (P.add hx.hi hy.hi) (fun i => by simp; ring), add_le_add hx.le hy.le⟩

lemma Bound.neg (hx : P.Bound x a b) : P.Bound (-x) (-b) (-a) :=
  ⟨P.of_ring hx.hi (fun i => by simp; ring), P.of_ring hx.lo (fun i => by simp; ring),
   neg_le_neg hx.le⟩

lemma Bound.sub (hx : P.Bound x a b) (hy : P.Bound y c d) : P.Bound (x-y) (a-d) (b-c) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma Bound.scale (hx : P.Bound x a b) (hc : 0 ≤ c) : P.Bound (C c*x) (c*a) (c*b) :=
  ⟨P.of_ring (P.scale hc hx.lo) (fun i => by simp; ring),
   P.of_ring (P.scale hc hx.hi) (fun i => by simp; ring), mul_le_mul_of_nonneg_left hx.le hc⟩

lemma Bound.mul_nn (hx : P.Bound x a b) (hy : P.Bound y c d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    P.Bound (x*y) (a*c) (b*d) :=
  ⟨P.of_ring (P.add (P.mul hx.lo (hy.nonneg hc)) (P.scale ha hy.lo))
    (fun i => by simp; ring),
   P.of_ring (P.add (P.mul hx.hi (hy.nonneg hc)) (P.scale (ha.trans hx.le) hy.hi))
    (fun i => by simp; ring),
   mul_le_mul hx.le hy.le hc (ha.trans hx.le)⟩

/-- Bilinear interpolation of the four corner certificates. -/
lemma Bound.mul {l r : ℝ} (hx : P.Bound x a b) (hy : P.Bound y c d)
    (hx' : a < b) (hy' : c < d)
    (h₁ : l ≤ a*c) (h₂ : l ≤ a*d) (h₃ : l ≤ b*c) (h₄ : l ≤ b*d)
    (h₅ : a*c ≤ r) (h₆ : a*d ≤ r) (h₇ : b*c ≤ r) (h₈ : b*d ≤ r) :
    P.Bound (x*y) l r := by
  have hw : 0 < (b-a)*(d-c) := mul_pos (sub_pos.mpr hx') (sub_pos.mpr hy')
  refine ⟨?_,?_,h₁.trans h₅⟩
  · apply P.of_ring (P.scale (inv_nonneg.mpr hw.le) (P.add
      (P.add (P.scale (sub_nonneg.mpr h₁) (P.mul hx.hi hy.hi))
        (P.scale (sub_nonneg.mpr h₂) (P.mul hx.hi hy.lo)))
      (P.add (P.scale (sub_nonneg.mpr h₃) (P.mul hx.lo hy.hi))
        (P.scale (sub_nonneg.mpr h₄) (P.mul hx.lo hy.lo)))))
    intro i
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, c_apply]
    apply mul_left_cancel₀ hw.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
    ring
  · apply P.of_ring (P.scale (inv_nonneg.mpr hw.le) (P.add
      (P.add (P.scale (sub_nonneg.mpr h₅) (P.mul hx.hi hy.hi))
        (P.scale (sub_nonneg.mpr h₆) (P.mul hx.hi hy.lo)))
      (P.add (P.scale (sub_nonneg.mpr h₇) (P.mul hx.lo hy.hi))
        (P.scale (sub_nonneg.mpr h₈) (P.mul hx.lo hy.lo)))))
    intro i
    simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, c_apply]
    apply mul_left_cancel₀ hw.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
    ring

def Bdd (P : Cone Ω) (x : Ω → ℝ) : Prop := ∃ a b, P.Bound x a b

lemma Bound.bdd (h : P.Bound x a b) : P.Bdd x := ⟨a,b,h⟩
lemma bdd_const (P : Cone Ω) (a : ℝ) : P.Bdd (C a) := (P.bound_self a).bdd
lemma bdd_one (P : Cone Ω) : P.Bdd 1 := P.bdd_const 1
lemma bdd_zero (P : Cone Ω) : P.Bdd 0 := P.bdd_const 0

lemma Bdd.add (hx : P.Bdd x) (hy : P.Bdd y) : P.Bdd (x+y) := by
  obtain ⟨_,_,h⟩ := hx
  obtain ⟨_,_,k⟩ := hy
  exact (h.add k).bdd

lemma Bdd.neg (hx : P.Bdd x) : P.Bdd (-x) := by
  obtain ⟨_,_,h⟩ := hx
  exact h.neg.bdd

lemma Bdd.sub (hx : P.Bdd x) (hy : P.Bdd y) : P.Bdd (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Bdd.mul (hx : P.Bdd x) (hy : P.Bdd y) : P.Bdd (x*y) := by
  obtain ⟨a,b,h⟩ := hx
  obtain ⟨c,d,k⟩ := hy
  have ha := h.le
  have hc := k.le
  let l := min (min (a*c) (a*(d+1))) (min ((b+1)*c) ((b+1)*(d+1)))
  let r := max (max (a*c) (a*(d+1))) (max ((b+1)*c) ((b+1)*(d+1)))
  refine ⟨l,r, (h.weaken le_rfl (show b ≤ b+1 by linarith)).mul
    (k.weaken le_rfl (show d ≤ d+1 by linarith)) (by linarith) (by linarith)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> simp [l,r,min_le_iff,le_max_iff]

lemma Bdd.upper (hx : P.Bdd x) : ∃ a : ℝ, 1 ≤ a ∧ P (C a - x) := by
  obtain ⟨_,b,h⟩ := hx
  exact ⟨max 1 b, le_max_left _ _, P.upper h.hi (le_max_right _ _)⟩

lemma Bdd.split (hx : P.Bdd x) : ∃ u v, P u ∧ P v ∧ P.Bdd u ∧ P.Bdd v ∧ x = u - v := by
  obtain ⟨a,ha,he⟩ := hx.neg.upper
  exact ⟨x + C a, C a, P.of_eq he (by ring), P.const (by linarith),
    hx.add (P.bdd_const _), P.bdd_const _, by ring⟩

end Cone

end TruthMines.Results.DiffusionSingularity
