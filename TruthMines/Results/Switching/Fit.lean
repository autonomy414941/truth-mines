module

public import TruthMines.Results.Switching.Binary
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A variable-demand rank bound. Each input of the graph can ask for
zero, one or several independent rows. The demand can also be mixed
across a finite set of fitting representations. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.Switching

variable {V I : Type} {G : SimpleGraph V} {n : ℕ}

def Code (G : SimpleGraph V) (w : I → Fin n → V) : Prop :=
  ∀ a b, a ≠ b → ∃ i, G.Adj (w a i) (w b i)

structure Fit (G : SimpleGraph V) (d : V → ℕ) where
  row : V → ℕ → Space
  col : V → ℕ → Space
  diag : ∀ v i j, i < d v → j < d v →
    row v i ⬝ᵥ col v j = if i = j then 1 else 0
  edge : ∀ v w, G.Adj v w → ∀ i j, i < d v → j < d w → row v i ⬝ᵥ col w j = 0

def tensor {K J : Type} [CommSemiring K] (x : Fin n → J → K) (z : Fin n → J) :=
  ∏ i, x i (z i)

theorem tensor_dot {K J : Type} [Fintype J] [CommSemiring K] (x y : Fin n → J → K) :
    tensor x ⬝ᵥ tensor y = ∏ i, x i ⬝ᵥ y i := by
  unfold dotProduct tensor
  rw [Fintype.prod_sum (fun i j => x i j * y i j)]
  simp_rw [prod_mul_distrib]

variable [Fintype I]

private theorem tensor_rank {A : Type} [Fintype A] (r c : A → Fin n → Space)
    (diag : ∀ a, ∀ i, r a i ⬝ᵥ c a i = 1)
    (edge : ∀ a b, a ≠ b → ∃ i, r a i ⬝ᵥ c b i = 0) : Fintype.card A ≤ 6^n := by
  let R : Matrix A (Fin n → Fin 6) F := Matrix.of fun a => tensor (r a)
  let C : Matrix (Fin n → Fin 6) A F := Matrix.of fun z a => tensor (c a) z
  have prod : R * C = 1 := by
    ext a b
    rw [Matrix.one_apply]
    change tensor (r a) ⬝ᵥ tensor (c b) = _
    rw [tensor_dot]
    split_ifs with h
    · subst b
      exact prod_eq_one fun i _ => diag a i
    obtain ⟨i,hi⟩ := edge a b h
    exact prod_eq_zero (mem_univ i) hi
  have h := (Matrix.rank_mul_le_left R C).trans (Matrix.rank_le_card_width R)
  simpa [prod, Matrix.rank_one] using h

theorem rank_bound {w : I → Fin n → V} (h : Code G w) (d : Fin n → V → ℕ)
    (R : ∀ i, Fit G (d i)) :
    ∑ a, ∏ i, d i (w a i) ≤ 6^n := by
  let A := (a : I) × ((i : Fin n) → Fin (d i (w a i)))
  let r (a : A) (i : Fin n) := (R i).row (w a.1 i) (a.2 i).val
  let c (a : A) (i : Fin n) := (R i).col (w a.1 i) (a.2 i).val
  suffices Fintype.card A ≤ 6^n by simpa [A,Fintype.card_sigma,Fintype.card_pi]
  apply tensor_rank r c
  · intro a i
    rw [show r a i ⬝ᵥ c a i = _ from (R i).diag _ _ _ (a.2 i).isLt (a.2 i).isLt]
    simp
  rintro ⟨a,s⟩ ⟨b,t⟩ ne
  by_cases e : a = b
  · subst b
    have st : s ≠ t := fun eq => ne (by rw [eq])
    obtain ⟨i,hi⟩ := Function.ne_iff.mp st
    have hh := (R i).diag (w a i) _ _ (s i).isLt (t i).isLt
    rw [ite_eq_right (fun h => hi (Fin.ext h))] at hh
    exact ⟨i,hh⟩
  obtain ⟨i,hi⟩ := h a b e
  exact ⟨i,(R i).edge _ _ hi _ _ (s i).isLt (t i).isLt⟩

theorem weighted_rank {w : I → Fin n → V} (h : Code G w) {Z : Type} [Fintype Z]
    (p : Z → ℕ) (d : Z → V → ℕ) (R : ∀ z, Fit G (d z)) :
    ∑ a, ∏ i, ∑ z, p z * d z (w a i) ≤ (6 * ∑ z, p z)^n := by
  simp_rw [fun a => Fintype.prod_sum (fun i z => p z * d z (w a i)), prod_mul_distrib]
  rw [sum_comm]
  calc
    _ ≤ ∑ t : Fin n → Z, (∏ i, p (t i)) * 6^n := by
      refine sum_le_sum fun t _ => ?_
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (rank_bound h (fun i => d (t i)) (fun i => R (t i)))
    _ = _ := by
      rw [← sum_mul, ← Fintype.prod_sum (fun _ : Fin n => fun z => p z)]
      simp [mul_comm,mul_pow]

end TruthMines.Results.Switching
