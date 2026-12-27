module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Bounds for bad plaquettes in a pair of Wilson samples

A vertex-contact crossing can be reduced to an induced path. For link
contact one can also sum all connected subsets through a fixed root.
The matrix certificate and the geometric injections are separate inputs.
-/

@[expose] public section
namespace BadFacePaths
open Finset
noncomputable section

variable {I : Type*} [Fintype I]

/-- Weighted count of length n continuations in the finite memory model. -/
def walks (T : Matrix I I ℝ) : ℕ → I → ℝ
  | 0 => fun _ => 1
  | n+1 => fun i => ∑ j, T i j * walks T n j

theorem walk_bound (T : Matrix I I ℝ) (v : I → ℝ) (r : ℝ)
    (ht : ∀ i j, 0 ≤ T i j) (hv : ∀ i, 1 ≤ v i) (hr : 0 ≤ r)
    (hc : ∀ i, (∑ j, T i j * v j) ≤ r * v i) (n : ℕ) (i : I) :
    walks T n i ≤ v i * r ^ n := by
  induction n generalizing i with
  | zero => simpa only [walks, pow_zero, mul_one] using hv i
  | succ n ih =>
    calc
      _ ≤ ∑ j, T i j * (v j * r ^ n) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j) (ht i j)
      _ = (∑ j, T i j * v j) * r ^ n := by
        rw [sum_mul]
        simp only [mul_assoc]
      _ ≤ r * v i * r ^ n :=
        mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _ = _ := by rw [pow_succ]; ring

def price : ℝ := 11458/1000000

/-- The 138560 states are three admissible steps from a root face.
There are n+4 distinct marked faces in an induced path with n more steps. -/
theorem vertex_tail (T : Matrix I I ℝ) (v : I → ℝ)
    (card : Fintype.card I ≤ 138560)
    (ht : ∀ i j, 0 ≤ T i j)
    (hv : ∀ i, 1 ≤ v i) (hu : ∀ i, v i ≤ 3)
    (hc : ∀ i, (∑ j, T i j * v j) ≤ 43411/1000 * v i)
    (n : ℕ) {q : ℝ} (hq : q ≤ (∑ i, walks T n i) * (2 * price) ^ (n+4)) :
    q ≤ 115/1000 * (995/1000)^n := by
  have hcard : (Fintype.card I : ℝ) ≤ 138560 := by exact_mod_cast card
  have hi (i) : walks T n i ≤ 3 * (43411/1000)^n :=
    (walk_bound T v _ ht hv (by norm_num : (0:ℝ) ≤ 43411/1000) hc n i).trans
      (mul_le_mul_of_nonneg_right (hu i) (by positivity))
  have hs : (∑ i, walks T n i) ≤ 138560 * (3 * (43411/1000)^n) := by
    apply (sum_le_sum (s := univ) (fun i _ => hi i)).trans
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hp : 0 ≤ price := by norm_num [price]
  apply hq.trans
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (2*price)^(n+4))).trans
  calc
    _ = 138560 * 3 * (2 * price)^4 * (43411/1000 * (2 * price))^n := by
      rw [pow_add, mul_pow (43411/1000:ℝ) (2 * price)]
      ring
    _ ≤ _ := by
      exact mul_le_mul (by norm_num [price])
        (pow_le_pow_left₀ (by positivity) (by norm_num [price]) n) (by positivity)
        (by norm_num)

/-- Optional child slots in the spanning tree of a connected face set.
At a nonroot, its incoming link has already been fully explored. -/
def branch (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => p * (1 + branch p n)^15

theorem branch_bound {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 2 * price * (11/10)) (n : ℕ) :
    0 ≤ branch p n ∧ branch p n ≤ 65/1000 := by
  induction n with
  | zero => norm_num [branch]
  | succ n ih =>
    have h := ih.1
    rw [branch]
    constructor
    · positivity
    apply (mul_le_mul hu (pow_le_pow_left₀ (by positivity)
      (add_le_add_right ih.2 1) 15) (by positivity) (by norm_num [price])).trans
    norm_num [price]

theorem link_animals {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 2 * price * (11/10)) (n : ℕ) :
    p * (1 + branch p n)^20 ≤ 89/1000 := by
  have hh := branch_bound hp hu n
  have h := hh.1
  apply (mul_le_mul hu (pow_le_pow_left₀ (by positivity)
    (add_le_add_right hh.2 1) 20) (by positivity) (by norm_num [price])).trans
  norm_num [price]

/-- Crossing along a perpendicular edge of the parent plaquette
excludes two further children that already meet the parent. -/
def pairBranches (p : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,0)
  | n+1 =>
    let b := pairBranches p n
    (p * (1+b.1)^10 * (1+b.2)^3, p * (1+b.1)^12 * (1+b.2)^3)

theorem pair_slot {p x y : ℝ} (hp : 0 ≤ p) (hu : p ≤ 2 * price * (6/5))
    (hx : 0 ≤ x ∧ x ≤ 60/1000) (hy : 0 ≤ y ∧ y ≤ 68/1000) (k l : ℕ) :
    p * (1+x)^k * (1+y)^l ≤
      2 * price * (6/5) * (1+60/1000)^k * (1+68/1000)^l := by
  have x0 := hx.1
  have y0 := hy.1
  have hq := hp.trans hu
  gcongr
  · exact hx.2
  · exact hy.2

theorem refined (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 2 * price * (6/5)) (n : ℕ) :
    let b := pairBranches p n
    (0 ≤ b.1 ∧ b.1 ≤ 60/1000) ∧ (0 ≤ b.2 ∧ b.2 ≤ 68/1000) := by
  induction n with
  | zero => norm_num [pairBranches]
  | succ n ih =>
    dsimp only at ih
    have x := ih.1.1
    have y := ih.2.1
    simp only [pairBranches]
    refine ⟨⟨by positivity, ?_⟩,⟨by positivity, ?_⟩⟩
    · apply (pair_slot hp hu ih.1 ih.2 10 3).trans
      norm_num [price]
    · apply (pair_slot hp hu ih.1 ih.2 12 3).trans
      norm_num [price]

theorem paired_animals (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 2 * price * (6/5)) (n : ℕ) :
    let b := pairBranches p n
    p * (1+b.1)^16 * (1+b.2)^4 ≤ 91/1000 := by
  have h := refined p hp hu n
  apply (pair_slot hp hu h.1 h.2 16 4).trans
  norm_num [price]

/-- Exact product expansion for assigning each prescribed face to one
of two replicas. Independence is needed only between replicas. -/
theorem replica_count [DecidableEq I] {p : ℝ} (h : (I → Bool) → ℝ)
    (hb : ∀ s, h s ≤ p ^ Fintype.card I) :
    (∑ s, h s) ≤ (2 * p)^Fintype.card I := by
  apply (sum_le_sum (s := univ) (fun i _ => hb i)).trans
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat, mul_pow]

end
end BadFacePaths
