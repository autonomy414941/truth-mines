module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-! Uniform averages on finite alphabets and reindexing at a
chosen position in a word. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.StrictCircle

variable {I J : Type} {n : ℕ}

def ins (i : Fin (n+1)) (a : I) (x : (Fin n → I)) : (Fin (n+1) → I) :=
  Fin.insertNth (α := fun _ => I) i a x

@[simp] theorem ins_at (i : Fin (n+1)) (a : I) (x : (Fin n → I)) :
    ins i a x i = a := Fin.insertNth_apply_same (α := fun _ => I) i a x

@[simp] theorem ins_off (i : Fin (n+1)) (a : I) (x : (Fin n → I)) (j : Fin n) :
    ins i a x (i.succAbove j) = x j := Fin.insertNth_apply_succAbove (α := fun _ => I) i a x j

theorem ins_word (i : Fin (n+1)) (x : (Fin (n+1) → I)) :
    ins i (x i) (fun j => x (i.succAbove j)) = x := by
  funext j
  cases j using i.succAboveCases <;> simp

theorem ins_map {K : Type} (f : I → J → K) (i : Fin (n+1))
    (a : I) (b : J) (x : (Fin n → I)) (y : (Fin n → J)) :
    (fun j => f (ins i a x j) (ins i b y j)) =
      ins i (f a b) (fun j => f (x j) (y j)) := by
  funext j
  cases j using i.succAboveCases <;> simp

variable [Fintype I] [Fintype J]

theorem av_ins (i : Fin (n+1)) (f : (Fin (n+1) → I) → ℝ) :
    Finset.expect univ f = Finset.expect univ (fun x : (Fin n → I) => Finset.expect univ fun a => f (ins i a x)) := by
  let e := Fin.insertNthEquiv (fun _ => I) i
  have h : Finset.expect univ f = Finset.expect univ (fun z => f (e z)) :=
    (Fintype.expect_equiv e (fun z => f (e z)) f (fun _ => rfl)).symm
  rw [h,← Finset.univ_product_univ, Finset.expect_product,Finset.expect_comm]
  rfl

theorem av_word_prod (f : Fin n → I → ℝ) :
    Finset.expect univ (fun x : (Fin n → I) => ∏ i, f i (x i)) = ∏ i, Finset.expect univ (f i) := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

theorem av_zero_word (f : (Fin 0 → I) → ℝ) : Finset.expect univ f = f Fin.elim0 := by
  convert Fintype.expect_const (ι := (Fin 0 → I)) (f Fin.elim0) using 1
  exact Finset.expect_congr rfl (fun x _ => congrArg f (Subsingleton.elim _ _))

def mass {I : Type} [Fintype I] (s : Finset I) : ℝ := (#s : ℝ) / Fintype.card I

def bit {I : Type} [DecidableEq I] (s : Finset I) (x : I) : ℝ :=
  if x ∈ s then 1 else 0

theorem mass_av [DecidableEq I] (s : Finset I) : mass s = Finset.expect univ (bit s) := by
  simp [mass,Fintype.expect_eq_sum_div_card,bit]

theorem mass_nonneg (s : Finset I) : 0 ≤ mass s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem mass_le_one [Nonempty I] (s : Finset I) : mass s ≤ 1 := by
  rw [mass,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),one_mul]
  exact_mod_cast card_le_univ s

theorem bit_nonneg {I : Type} [DecidableEq I] (s : Finset I) (x : I) : 0 ≤ bit s x := by
  unfold bit
  split <;> norm_num

theorem bit_le_one {I : Type} [DecidableEq I] (s : Finset I) (x : I) : bit s x ≤ 1 := by
  unfold bit
  split <;> norm_num

theorem av_single {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (i : I) :
    f i ≤ Fintype.card I * Finset.expect univ f := by
  rw [Fintype.card_mul_expect]
  exact single_le_sum (fun j _ => hf j) (mem_univ i)

theorem av_ins' (i : Fin (n+1)) (f : (Fin (n+1) → I) → ℝ) :
    Finset.expect univ f = Finset.expect univ (fun a => Finset.expect univ fun x : (Fin n → I) => f (ins i a x)) := by
  rw [av_ins i f, Finset.expect_comm]

theorem av_word_pair (f : (Fin n → (I × J)) → ℝ) :
    Finset.expect univ f = Finset.expect univ (fun x : (Fin n → I) => Finset.expect univ fun y : (Fin n → J) => f fun i => (x i,y i)) := by
  let e : ((Fin n → I) × (Fin n → J)) ≃ (Fin n → (I × J)) :=
    { toFun := fun x i => (x.1 i,x.2 i)
      invFun := fun x => (fun i => (x i).1,fun i => (x i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : Finset.expect univ f = Finset.expect univ (fun z => f (e z)) :=
    (Fintype.expect_equiv e (fun z => f (e z)) f (fun _ => rfl)).symm
  rw [h,← Finset.univ_product_univ, Finset.expect_product]
  rfl

theorem mass_pos [Nonempty I] {s : Finset I} (hs : s.Nonempty) : 0 < mass s :=
  div_pos (Nat.cast_pos.mpr (card_pos.mpr hs)) (Nat.cast_pos.mpr Fintype.card_pos)

theorem av_sq (f : I → ℝ) [Nonempty I] : Finset.expect univ f ^ 2 ≤ Finset.expect univ (fun i => (f i)^2) := by
  simpa only [mul_one, one_pow, Fintype.expect_const] using
    (Finset.expect_mul_sq_le_sq_mul_sq (Finset.univ : Finset I) f (fun _ => (1 : ℝ)))

end TruthMines.Results.StrictCircle
