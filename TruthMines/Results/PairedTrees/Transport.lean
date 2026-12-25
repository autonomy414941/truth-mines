module

public import TruthMines.Results.PairedTrees.Continuation

/-! Transport of port distributions through an inverse matching. -/

@[expose] public noncomputable section

open scoped Classical
open Finset Matrix
namespace TruthMines.Results.PairedTrees

open scoped ComplexOrder

section
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

/-- Pull a quantity on port pairs back to the vertex types that see them. -/
def pull (p : X → I → Prop) (q : Y → J → Prop) (g : I → J → ℝ)
    (x : X) (y : Y) : ℝ :=
  ∑ i, ∑ j, if p x i ∧ q y j then g i j else 0

def push (p : X → I → Prop) (r : X → ℝ) (i : I) : ℝ :=
  ∑ x, if p x i then r x else 0

def averagePair (r : X → ℝ) (z : Y → ℝ) (g : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, r x * z y * g x y

theorem transport (p : X → I → Prop) (q : Y → J → Prop) (r : X → ℝ)
    (z : Y → ℝ) (g : I → J → ℝ) :
    averagePair (push p r) (push q z) g = averagePair r z (pull p q g) := by
  simp only [averagePair, push, pull, Finset.sum_mul, Finset.mul_sum]
  -- Reorder both sums over types before the two port sums.
  conv_lhs =>
    enter [2, i, 2, j]
    rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hp : p x i <;> by_cases hq : q y j <;> simp [hp, hq]

end

namespace Model
variable {T A : Type} {P : T → Type} [Fintype A] [∀ t, Fintype (P t)] (a : Model A P)

/-- Mass arriving at a vertex when the old port distribution is
`r i * width i`. -/
def arrive (s : Letter T) (r : P s.2 → ℝ) (x : A) : ℝ :=
  ∑ i, r i * a.entry (rev s) x i * a.mass x

theorem arrive_nonneg (s : Letter T) {r : P s.2 → ℝ} (hr : ∀ i, 0 ≤ r i)
    (x : A) : 0 ≤ a.arrive s r x :=
  sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hr i) (a.entry_nonneg ..)) (a.pos x).le

theorem push_advance (s u : Letter T) (r : P s.2 → ℝ) :
    (fun k => a.advance s u r k * a.width u.2 k) =
      push (fun x => a.sees x u) (a.arrive s r) := by
  funext k
  unfold advance push arrive
  simp_rw [Finset.sum_mul, mul_assoc _ (a.entry u _ k), a.weighted]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : a.sees x u k <;> simp [hx]

theorem push_back (s : Letter T) (r : P s.2 → ℝ) :
    (fun i => r i * a.width s.2 i) =
      push (fun x => a.sees x (rev s)) (a.arrive s r) := by
  have he : a.advance s (rev s) r = r := by
    have hr := a.advance_row s (rev s) r
    rw [turn, a.isometry, Matrix.mul_one] at hr
    funext i
    exact Complex.ofReal_injective (congrArg (fun M => M () i) hr)
  have hp := a.push_advance s (rev s) r
  rw [he] at hp
  exact hp

end Model

end TruthMines.Results.PairedTrees
