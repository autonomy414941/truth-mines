module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Tactic.Ring


/-! The monic Chebyshev polynomials encode restricted blocks. Only the
evaluation at height zero and the image of the vector at zero are needed. -/

@[expose] public section

noncomputable section
open Finset Polynomial
open scoped Classical

namespace TruthMines.Results.KalaiMeagher

/-- The number of length-m walks from h to j that never visit a negative height. -/
def walk : ℕ → ℕ → ℕ → ℕ
  | 0, h, j => if h = j then 1 else 0
  | m+1, h, j => walk m h (j+1) + if j = 0 then 0 else walk m h (j-1)

namespace BlockWalk

/-- The polynomial for a block of g points in which internal pairs are forbidden. -/
def block (g : ℕ) : ℤ[X] := Chebyshev.S ℤ g

@[simp] theorem block_zero : block 0 = 1 := Chebyshev.S_zero ℤ
@[simp] theorem block_one : block 1 = X := Chebyshev.S_one ℤ

theorem block_succ_succ (g : ℕ) :
    block (g+2) = X * block (g+1) - block g := by
  simp [block,Chebyshev.S_add_two]

theorem block_mul_succ (a b : ℕ) :
    block (a+1) * block (b+1) = block (a+b+2) + block a * block b := by
  induction a generalizing b with
  | zero =>
    rw [block_one,block_zero,one_mul,zero_add,block_succ_succ]
    ring
  | succ a ih =>
    have h := ih (b+1)
    rw [show a+1+b+2=a+(b+1)+2 by omega,block_succ_succ a]
    rw [block_succ_succ b] at h
    calc
      _ = block (a+1) * (X * block (b+1) - block b) -
          block a * block (b+1) + block (a+1)*block b := by ring
      _ = _ := by rw [h]; ring

/-- Fusion of two consecutive restricted blocks. -/
theorem block_mul (a b : ℕ) :
    block a * block b = ∑ r ∈ range (min a b+1), block (a+b-2*r) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      rw [block_mul_succ,ih,show min (a+1) (b+1)=min a b+1 by omega]
      conv_rhs => rw [sum_range_succ']
      simp only [mul_zero,Nat.sub_zero]
      have h :
          (∑ r ∈ range (min a b+1), block (a+b-2*r)) =
            ∑ r ∈ range (min a b+1), block (a+1+(b+1)-2*(r+1)) := by
        apply sum_congr rfl
        intro i hi
        congr 1
        omega
      rw [← h, show a+1+(b+1)=a+b+2 by omega,add_comm]

/-- Nonnegative integral combination of the restricted-block polynomials. -/
def BlockPositive (p : ℤ[X]) : Prop :=
  ∃ lengths : List ℕ, p = (lengths.map block).sum

namespace BlockPositive

theorem zero : BlockPositive 0 := ⟨[],rfl⟩
theorem of_block (g : ℕ) : BlockPositive (block g) := ⟨[g],by simp⟩
theorem one : BlockPositive 1 := by simpa using of_block 0

theorem add {p q : ℤ[X]} (hp : BlockPositive p) (hq : BlockPositive q) :
    BlockPositive (p+q) := by
  obtain ⟨a,rfl⟩ := hp
  obtain ⟨b,rfl⟩ := hq
  exact ⟨a++b,by simp⟩

theorem sum {α : Type*} (s : Finset α) (f : α → ℤ[X])
    (hf : ∀ i ∈ s, BlockPositive (f i)) :
    BlockPositive (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using BlockPositive.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih (fun _ hi => hf _ (mem_insert_of_mem hi)))

theorem mul {p q : ℤ[X]} (hp : BlockPositive p) (hq : BlockPositive q) :
    BlockPositive (p*q) := by
  obtain ⟨as,rfl⟩ := hp
  obtain ⟨bs,rfl⟩ := hq
  have h (a : ℕ) (bs : List ℕ) : BlockPositive (block a * (bs.map block).sum) := by
    induction bs with
    | nil => simpa using BlockPositive.zero
    | cons b bs ih =>
      rw [List.map_cons,List.sum_cons,mul_add,block_mul a b]
      exact (BlockPositive.sum _ _ (fun _ _ => of_block _)).add ih
  induction as with
  | nil => simpa using BlockPositive.zero
  | cons a as ih =>
    rw [List.map_cons,List.sum_cons,add_mul]
    exact (h a bs).add ih

private theorem list_count_sum (H : ℕ) (l : List ℕ) (hH : ∀ j ∈ l, j<H) :
    (l.map block).sum = ∑ j ∈ range H, l.count j • block j := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih (by intro j hj; exact hH j (by simp [hj]))]
    have ha : a ∈ range H := mem_range.mpr (hH a (by simp))
    simp only [List.count_cons,add_nsmul,sum_add_distrib]
    have h :
        (∑ j ∈ range H, (if a == j then (1 : ℕ) else 0) • block j) = block a := by
      simp only [beq_iff_eq,ite_smul,one_nsmul,zero_nsmul,sum_ite_eq,ha,ite_true]
    rw [h,add_comm]

theorem coefficients {p : ℤ[X]} (hp : BlockPositive p) :
    ∃ H : ℕ, ∃ c : ℕ → ℕ, p = ∑ j ∈ range H, c j • block j := by
  obtain ⟨l,rfl⟩ := hp
  exact ⟨l.sum+1, l.count, list_count_sum _ _ fun j hj => Nat.lt_succ_of_le (List.le_sum_of_mem hj)⟩

end BlockPositive

/-- The vector supported at height j with value one there. -/
def delta (j : ℕ) (h : ℕ) : ℤ := if h=j then 1 else 0

def step : Module.End ℤ (ℕ → ℤ) where
  toFun f h := f (h+1) + (if h = 0 then 0 else f (h-1))
  map_add' f g := by
    funext h
    change f (h+1) + g (h+1) + (if h=0 then 0 else f (h-1)+g (h-1)) =
      f (h+1) + (if h=0 then 0 else f (h-1)) +
      (g (h+1) + (if h=0 then 0 else g (h-1)))
    split_ifs <;> ring
  map_smul' c f := by
    funext h
    change c * f (h+1) + (if h=0 then 0 else c*f (h-1)) =
      c*(f (h+1)+(if h=0 then 0 else f (h-1)))
    split_ifs <;> ring

private theorem step_apply (f : ℕ → ℤ) (h : ℕ) :
    step f h = f (h+1) + (if h=0 then 0 else f (h-1)) := rfl

private theorem step_delta (j : ℕ) :
    step (delta j) = delta (j+1) + (if j=0 then 0 else delta (j-1)) := by
  funext h
  by_cases hj : j=0
  · subst j
    simp [step_apply,delta]
    split_ifs <;> omega
  · simp only [step_apply,delta,Pi.add_apply,ite_eq_right hj]
    split_ifs <;> omega

/-- Apply a polynomial in the walk operator to a vector supported at height j
and read the entry at height h. -/
def value (p : ℤ[X]) (h j : ℕ) : ℤ := aeval step p (delta j) h

theorem value_sum {α : Type*} (s : Finset α) (p : α → ℤ[X]) (h j : ℕ) :
    value (∑ i ∈ s, p i) h j = ∑ i ∈ s, value (p i) h j := by
  simp [value,LinearMap.sum_apply]

theorem value_nsmul (p : ℤ[X]) (c h j : ℕ) :
    value (c • p) h j = (c : ℤ)*value p h j := by
  simp [value, nsmul_eq_mul]

theorem value_X_pow (m h j : ℕ) : value (X^m) h j = walk m h j := by
  induction m generalizing j with
  | zero => simp [value,delta,walk]
  | succ m ih =>
    rw [pow_succ]
    change aeval step (X^m*X) (delta j) h = _
    rw [map_mul,aeval_X,Module.End.mul_apply,step_delta,map_add,Pi.add_apply]
    by_cases hj : j=0
    · simp only [hj,ite_true,map_zero,Pi.zero_apply,add_zero,walk]
      exact ih _
    · simp only [hj,ite_false]
      rw [show aeval step (X^m) (delta (j+1)) h = _ from ih _,
        show aeval step (X^m) (delta (j-1)) h = _ from ih _]
      simp [walk,hj]

private theorem block_at_zero (g : ℕ) (f : ℕ → ℤ) :
    aeval step (block g) f 0 = f g := by
  induction g using Nat.strong_induction_on generalizing f with
  | h g ih =>
    rcases g with _ | _ | g
    · simp
    · simp [step_apply]
    · rw [block_succ_succ, map_sub, mul_comm X, map_mul, aeval_X, LinearMap.sub_apply,
        Pi.sub_apply,Module.End.mul_apply,ih (g+1) (by omega),ih g (by omega),step_apply]
      simp

private theorem block_delta_zero (g : ℕ) :
    aeval step (block g) (delta 0) = delta g := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    rcases g with _ | _ | g
    · simp
    · simp [step_delta]
    · rw [block_succ_succ,map_sub,map_mul,aeval_X,LinearMap.sub_apply,Module.End.mul_apply,
        ih (g+1) (by omega),ih g (by omega),step_delta]
      simp

theorem value_block_mul (g : ℕ) (p : ℤ[X]) (j : ℕ) :
    value (block g*p) 0 j = value p g j := by
  simp [value,block_at_zero]

theorem value_mul_block (p : ℤ[X]) (g h : ℕ) :
    value (p*block g) h 0 = value p h g := by
  simp [value,block_delta_zero]

end BlockWalk
end TruthMines.Results.KalaiMeagher
