module

public import TruthMines.Results.UserGap.Independent
public import TruthMines.Core.InformationTheory.ExponentialPacking

/-!
# Marked constant columns under a centered exponential tilt
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.UserGap

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder
open TruthMines.Core.InformationTheory.ExponentialPacking

export Core.InformationTheory.ExponentialPacking (Mark)
abbrev labels (n : ℕ) := Fin n → Mark

def t (β : ℝ) := log (1+β)
def fraction (β : ℝ) := β/(1+β)

variable {h n : ℕ} {R : Fin h → Type} {β : ℝ}

def factor (β : ℝ) (x : Word h) : Mark → ℝ
  | none => 1
  | some b => if x = flat h b then β else 0

abbrev scale := markScale

theorem factor_nonneg (hβ : 0 ≤ β) (x : Word h) (m : Mark) : 0 ≤ factor β x m := by
  cases m <;> simp only [factor] <;> first | exact zero_le_one | split <;> simp [hβ]

private theorem sums (hh : 3 ≤ h) (hβ : 0 ≤ β) (x : Word h) :
    ∑ m, factor β x m = exp (t β * flag x) ∧
    ∑ m, factor β x m * marked m =
      (∑ m, factor β x m) * (fraction β*flag x) := by
  have hn : flat h false ≠ flat h true :=
    fun e ↦ Bool.false_ne_true (congrFun e ⟨0,by omega⟩)
  have he : (1+β) * fraction β = β := mul_div_cancel₀ _ (by positivity)
  have ht : exp (t β) = 1+β := exp_log (by positivity)
  simp only [Fintype.sum_option,Fintype.sum_bool,factor,marked]
  by_cases h₁ : x=flat h false
  · subst x
    simp [hn,flag_flat (by omega : 0 < h),ht,he]
  by_cases h₂ : x=flat h true
  · subst x
    simp [Ne.symm hn,flag_flat (by omega : 0 < h),ht,he]
  simp [flag,h₁,h₂]

variable (X : Books R n)

def raw (β : ℝ) (m : labels n) (z : Messages R) :=
  ∏ j, factor β (column X z j) (m j)

def joint (β : ℝ) (m : labels n) (z : Messages R) :=
  exp (-(t β*(n*q h))) * raw X β m z

theorem raw_nonneg (hβ : 0 ≤ β) (m : labels n) (z : Messages R) : 0 ≤ raw X β m z :=
  prod_nonneg fun _ _ ↦ factor_nonneg hβ ..

theorem joint_nonneg (hβ : 0 ≤ β) (m : labels n) (z : Messages R) : 0 ≤ joint X β m z :=
  mul_nonneg (exp_pos _).le (raw_nonneg X hβ m z)

theorem forced {m : labels n} {z : Messages R} (ha : raw X β m z ≠ 0)
    {j : Fin n} {b : Bool} (he : m j = some b) : column X z j = flat h b := by
  by_contra hn
  exact ha (prod_eq_zero (mem_univ j) (by rw [he,factor,ite_eq_right hn]))

theorem raw_value {m : labels n} {z : Messages R} (ha : raw X β m z ≠ 0) :
    raw X β m z = ∏ j, scale β (m j) := by
  refine prod_congr rfl fun j _ ↦ ?_
  cases e : m j with
  | none => rfl
  | some b => rw [factor,ite_eq_left (forced X ha e),scale,markScale]

theorem raw_separates (β : ℝ) (m : labels n) : Separates (raw X β m) := by
  let f (i : Fin h) (x : R i) (j : Fin n) : ℝ := match m j with
    | none => 1
    | some b => if X i x j = b then 1 else 0
  refine ⟨∏ j, scale β (m j), fun i x ↦ ∏ j, f i x j, ?_⟩
  intro z
  rw [prod_comm (f := fun i j ↦ f i (z i) j), ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  cases e : m j with
  | none => simp [factor,scale,markScale,f,e]
  | some b =>
    simp only [factor,scale,markScale,f,e]
    by_cases hz : column X z j = flat h b
    · rw [ite_eq_left hz,prod_eq_one (fun i _ ↦ ite_eq_left (show X i (z i) j = b from congrFun hz i)),mul_one]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    rw [ite_eq_right hz,prod_eq_zero (mem_univ i)
      (ite_eq_right (show X i (z i) j ≠ b from hi)),mul_zero]

theorem joint_total (hh : 3 ≤ h) (hβ : 0 ≤ β) (z : Messages R) :
    ∑ m, joint X β m z = tilt X (t β) z := by
  unfold joint raw tilt dev constants
  rw [← mul_sum, ← Fintype.prod_sum (fun j ↦ factor β (column X z j)),
    mul_sub,sub_eq_neg_add,exp_add,mul_sum,exp_sum]
  exact congrArg (_ * ·) (prod_congr rfl fun j _ ↦ (sums hh hβ (column X z j)).1)

theorem joint_count (hh : 3 ≤ h) (hβ : 0 ≤ β) (z : Messages R) :
    ∑ m, joint X β m z * markCount m =
      tilt X (t β) z * (fraction β * constants X z) := by
  rw [← joint_total X hh hβ]
  simp only [joint,mul_assoc,← mul_sum]
  congr 1
  unfold markCount constants
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold raw
  convert moment (fun i ↦ factor β (column X z i))
    marked (fun i ↦ fraction β * flag (column X z i))
    (fun i ↦ (sums hh hβ _).2) j using 1 <;>
    congr 5 <;> exact Subsingleton.elim ..

end TruthMines.Results.UserGap
