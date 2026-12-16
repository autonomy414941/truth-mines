module

public import TruthMines.FiniteSums.Image

/-!
# Fair Bernoulli sums and independent convolution
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiniteSums

open Finset Function Real
open scoped Classical

namespace Law

variable {A B C G : Type} [AddCommGroup G]

def unit : Law G where
  s := {0}
  p x := if x = 0 then 1 else 0
  nn _ := by split <;> norm_num
  mem x := by by_cases h : x = 0 <;> simp [h]
  total := by simp

@[simp] theorem E_unit (f : G → ℝ) : unit.E f = f 0 := by simp [E, unit]

@[simp] theorem plus_unit (p : Law G) : p.plus unit = p := by
  ext f
  simp [E_plus]

@[simp] theorem unit_plus (p : Law G) : unit.plus p = p := by rw [comm, plus_unit]

def coin (b : G) : Law G :=
  image (univ : Finset Bool) (fun _ ↦ 1/2) (by intros; norm_num)
    (by norm_num) (fun i ↦ if i then b else 0)

theorem E_coin (b : G) (f : G → ℝ) :
    (coin b).E f = (f 0 + f b) / 2 := by
  rw [coin, E_image]
  simp
  ring

theorem E_step (q : Law G) (b : G) (f : G → ℝ) :
    ((coin b).plus q).E f = (q.E f + q.E (fun x ↦ f (b+x))) / 2 := by
  rw [E_plus, E_coin]
  simp

theorem p_step (q : Law G) (b t : G) :
    ((coin b).plus q).p t = (q.p t + q.p (t-b)) / 2 := by
  rw [plus_p, E_coin, sub_zero]

inductive Fair : Law G → Prop where
  | start : Fair unit
  | step {q : Law G} (b : G) : Fair q → Fair ((coin b).plus q)

theorem Fair.plus {q r : Law G} (hq : q.Fair) (hr : r.Fair) : (q.plus r).Fair := by
  induction hq with
  | start => simpa
  | step b _ ih => rw [assoc]; exact .step b ih

theorem plus_left (p q r : Law G) : p.plus (q.plus r) = q.plus (p.plus r) := by
  rw [← assoc, comm p q, assoc]

theorem p_bound {q : Law G} {a : ℝ} (h : ∀ t, q.p t ≤ a) (r : Law G) (t : G) :
    (q.plus r).p t ≤ a := by
  rw [comm, plus_p]
  exact r.bound fun _ _ ↦ h _

end Law

end TruthMines.FiniteSums
