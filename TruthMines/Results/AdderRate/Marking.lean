module

public import TruthMines.Results.AdderRate.Budget

/-!
# Marking each disagreement independently and recording its sign
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderRate

open Finset Function Real
open scoped Classical

open IntegerAdder Data TruthMines.Core.InformationTheory.ExponentialPacking

def tag (β : ℝ) (u v : Letter 0) : Mark → ℝ
  | none => 1
  | some o => if u = bit o ∧ v = bit (!o) then β else 0

private theorem tag_nonneg {β : ℝ} (h : 0 ≤ β) (u v : Letter 0) (m : Mark) :
    0 ≤ tag β u v m := by
  cases m <;> simp only [tag] <;> first | exact zero_le_one | split <;> simp [h]

private theorem sums (β : ℝ) (u v : Letter 0) :
    ∑ m, tag β u v m = 1+β*center (addLetter u v) ∧
    ∑ m, tag β u v m * marked m = β*center (addLetter u v) := by
  fin_cases u <;> fin_cases v <;>
    norm_num [Fintype.sum_option,Fintype.sum_bool,tag,marked,bit,center,point,mid,
      addLetter,Fin.ext_iff]

private theorem center_cases (j : Output 0) : center j = 0 ∨ center j = 1 := by
  unfold center point
  split <;> simp

private theorem tag_total {f : Path} {x : ℝ} (h : Bounds f x) (u v : Letter 0) :
    ∑ m, tag (f.beta x) u v m = exp (f.t x * center (addLetter u v)) := by
  rw [(sums _ _ _).1]
  rcases center_cases (addLetter u v) with e|e <;> simp [e,h.exp_t]

private theorem tag_moment {f : Path} {x : ℝ} (h : Bounds f x) (u v : Letter 0) :
    ∑ m, tag (f.beta x) u v m * marked m =
      (∑ m, tag (f.beta x) u v m) * (f.p.val x * center (addLetter u v)) := by
  rw [(sums _ _ _).2, (sums _ _ _).1]
  rcases center_cases (addLetter u v) with e|e <;> simp [e,h.beta_mark]

variable {I A B : Type} [Fintype I] (X : A → I → Letter 0) (Y : B → I → Letter 0)
  (b : I → ℝ)

def mask (β : ℝ) (m : I → Mark) (z : A × B) : ℝ :=
  ∏ i, tag β (X z.1 i) (Y z.2 i) (m i)

def weight (w : ℝ) (z : A × B) : ℝ := exp (w*fields X Y b z)

def joint (β w : ℝ) (m : I → Mark) (z : A × B) : ℝ :=
  mask X Y β m z * weight X Y b w z

def tilted (t w : ℝ) (z : A × B) : ℝ := exp (t*centers X Y z + w*fields X Y b z)

theorem joint_nonneg {β : ℝ} (h : 0 ≤ β) (w : ℝ) (m : I → Mark) (z : A × B) :
    0 ≤ joint X Y b β w m z :=
  mul_nonneg (prod_nonneg fun _ _ ↦ tag_nonneg h ..) (exp_pos _).le

variable {f : Path} {x : ℝ}

theorem joint_total (h : Bounds f x) (w : ℝ) (z : A × B) :
    ∑ m, joint X Y b (f.beta x) w m z = tilted X Y b (f.t x) w z := by
  unfold joint mask tilted weight centers
  rw [← sum_mul, ← Fintype.prod_sum (fun i ↦ tag (f.beta x) (X z.1 i) (Y z.2 i)),
    exp_add, mul_sum, exp_sum]
  exact congrArg (· * _) (prod_congr rfl fun _ _ ↦ tag_total h ..)

theorem joint_count (h : Bounds f x) (w : ℝ) (z : A × B) :
    ∑ m, joint X Y b (f.beta x) w m z * markCount m =
      tilted X Y b (f.t x) w z * (f.p.val x*centers X Y z) := by
  rw [← joint_total X Y b h]
  simp only [joint, mul_right_comm (mask X Y _ _ _) (weight X Y b w z), ← sum_mul]
  rw [mul_right_comm _ (weight X Y b w z)]
  congr 1
  unfold markCount centers
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ ↦ moment (fun j ↦ tag (f.beta x) (X z.1 j) (Y z.2 j))
    marked (fun j ↦ f.p.val x*center (output X Y z j)) (fun _ ↦ tag_moment h ..) i

end TruthMines.Results.AdderRate
