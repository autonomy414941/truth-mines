module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

def av (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I

theorem av_congr {f g : I → ℝ} (h : ∀ i, f i = g i) : av f = av g := congrArg av (funext h)

theorem av_le {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem av_nonneg {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

theorem av_const [Nonempty I] (c : ℝ) : av (fun _ : I => c) = c := by
  have p : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  simp [av, mul_div_cancel_left₀ _ p.ne']

theorem av_add (f g : I → ℝ) : av (fun i => f i + g i) = av f + av g := by
  simp [av, sum_add_distrib, add_div]

theorem av_sub (f g : I → ℝ) : av (fun i => f i - g i) = av f - av g := by
  simp [av, sum_sub_distrib, sub_div]

theorem av_mul (f : I → ℝ) (c : ℝ) : av (fun i => f i * c) = av f * c := by
  simp only [av,← sum_mul]
  ring

theorem mul_av (c : ℝ) (f : I → ℝ) : av (fun i => c * f i) = c * av f := by
  simp only [av,← mul_sum]
  ring

theorem av_swap (f : I → J → ℝ) : av (fun i => av (f i)) = av (fun j => av fun i => f i j) := by
  unfold av
  simp only [← sum_div]
  rw [sum_comm]
  ring

theorem av_pair (f : I × J → ℝ) : av f = av (fun i => av fun j => f (i,j)) := by
  unfold av
  rw [Fintype.sum_prod_type,← sum_div,Fintype.card_prod,Nat.cast_mul]
  ring

theorem av_sum (f : J → I → ℝ) :
    av (fun i => ∑ j, f j i) = ∑ j, av (f j) := by
  unfold av
  rw [sum_comm,sum_div]

theorem av_ins (i : Fin (n+1)) (f : (Fin (n+1) → I) → ℝ) :
    av f = av (fun x : (Fin n → I) => av fun a => f (ins i a x)) := by
  let e := Fin.insertNthEquiv (fun _ => I) i
  have h : av f = av (fun z => f (e z)) := by
    unfold av
    rw [Equiv.sum_comp, Fintype.card_congr e]
  rw [h,av_pair,av_swap]
  rfl

theorem av_word_prod (f : Fin n → I → ℝ) :
    av (fun x : (Fin n → I) => ∏ i, f i (x i)) = ∏ i, av (f i) := by
  unfold av
  rw [prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

theorem av_zero_word (f : (Fin 0 → I) → ℝ) : av f = f Fin.elim0 := by
  convert av_const (I := (Fin 0 → I)) (f Fin.elim0) using 1
  exact av_congr fun x => congrArg f (Subsingleton.elim _ _)

def mass {I : Type} [Fintype I] (s : Finset I) : ℝ := (#s : ℝ) / Fintype.card I

def bit {I : Type} [DecidableEq I] (s : Finset I) (x : I) : ℝ :=
  if x ∈ s then 1 else 0

theorem mass_av [DecidableEq I] (s : Finset I) : mass s = av (bit s) := by
  simp [mass,av,bit]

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

theorem av_bound [Nonempty I] {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : av f ≤ a :=
  (av_le (g := fun _ => a) h).trans_eq (av_const a)

theorem av_single {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (i : I) :
    f i ≤ Fintype.card I * av f := by
  let : Nonempty I := ⟨i⟩
  have p : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  rw [av, mul_div_cancel₀ _ p.ne']
  exact single_le_sum (fun j _ => hf j) (mem_univ i)

theorem av_pos {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) {i : I} (hi : 0 < f i) : 0 < av f :=
  pos_of_mul_pos_right (hi.trans_le (av_single hf i)) (Nat.cast_nonneg _)

theorem av_div (f : I → ℝ) (c : ℝ) : av (fun i => f i / c) = av f / c := by
  simp only [div_eq_mul_inv,av_mul]

theorem av_ins' (i : Fin (n+1)) (f : (Fin (n+1) → I) → ℝ) :
    av f = av (fun a => av fun x : (Fin n → I) => f (ins i a x)) := by
  rw [av_ins i f, av_swap]

theorem av_word_pair (f : (Fin n → (I × J)) → ℝ) :
    av f = av (fun x : (Fin n → I) => av fun y : (Fin n → J) => f fun i => (x i,y i)) := by
  let e : ((Fin n → I) × (Fin n → J)) ≃ (Fin n → (I × J)) :=
    { toFun := fun x i => (x.1 i,x.2 i)
      invFun := fun x => (fun i => (x i).1,fun i => (x i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : av f = av (fun z => f (e z)) := by
    unfold av
    rw [Equiv.sum_comp, Fintype.card_congr e]
  rw [h,av_pair]
  rfl

theorem mass_pos [Nonempty I] {s : Finset I} (hs : s.Nonempty) : 0 < mass s :=
  div_pos (Nat.cast_pos.mpr (card_pos.mpr hs)) (Nat.cast_pos.mpr Fintype.card_pos)

theorem av_sq (f : I → ℝ) [Nonempty I] : av f ^ 2 ≤ av (fun i => (f i)^2) := by
  have h := av_nonneg (f := fun i => (f i)^2 - 2*av f * f i + av f ^2) fun i => by
    nlinarith [sq_nonneg (f i - av f)]
  rw [av_add, av_sub, mul_av, av_const] at h
  linarith

end TruthMines.Results.StrictCircle
