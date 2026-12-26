module

public import TruthMines.Results.LexicographicSpectrum.Independent
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Tensor words and direct sums

Product coordinates implement OR powers. One additional basis vector
selects a block in the join of copies of a power.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.LexicographicSpectrum

variable {X E : Type}

def word (v : X → E → ℂ) (k : ℕ) (x : Fin k → X) (i : Fin k → E) : ℂ :=
  ∏ j, v (x j) (i j)

def unitVec {b : ℕ} (a i : Fin b) : ℂ := if i = a then 1 else 0

def blocks (v : X → E → ℂ) (k b : ℕ)
    (x : Fin b × (Fin k → X)) (i : Fin b × (Fin k → E)) : ℂ :=
  unitVec x.1 i.1 * word v k x.2 i.2

theorem wide_word [Fintype X] (v : X → E → ℂ) (d : ℕ)
    (hd : 512 ^ 16 ≤ d) (cx : Fintype.card X = 18 * d)
    (hv : ∀ s : Finset X, #s ≤ d → LinearIndependent ℂ (fun i : ↥s => v i)) (k : ℕ) :
    Wide (word v k) := by
  induction k with
  | zero =>
    intro J h f hf
    let : Subsingleton J := ⟨fun i j => hf (Subsingleton.elim _ _)⟩
    refine ⟨J, h, id, ?_, Fintype.linearIndependent_iff.mpr ?_⟩
    · rcases isEmpty_or_nonempty J with h0|h1
      · simp [Real.zero_rpow exponent_pos.ne']
      · simp [Fintype.card_eq_one_iff.mpr ⟨h1.some, fun _ => Subsingleton.elim _ _⟩]
    intro c hc i
    rw [Fintype.sum_eq_single i (fun j ne => (ne (Subsingleton.elim j i)).elim)] at hc
    simpa [word] using congrFun hc (Fin.elim0 : Fin 0 → E)
  | succ k ih =>
    refine wide_step v (word v k) (word v (k+1)) (fun x => x 0)
      (fun x i => x i.succ) ?_ (fun i j => Fin.cons i j) ?_ d (.inr ⟨hd,cx⟩) hv ih
    · intro x y he
      funext i
      refine Fin.cases (congrArg Prod.fst he) ?_ i
      exact fun j => congrFun (congrArg Prod.snd he) j
    intro x i j
    simp [word, Fin.prod_univ_succ]

theorem wide_blocks [Fintype X] (v : X → E → ℂ) (d : ℕ)
    (hd : 512 ^ 16 ≤ d) (cx : Fintype.card X = 18 * d)
    (hv : ∀ s : Finset X, #s ≤ d → LinearIndependent ℂ (fun i : ↥s => v i)) (k b : ℕ) :
    Wide (blocks v k b) := by
  refine wide_step unitVec (word v k) _ Prod.fst Prod.snd (fun _ _ h => h)
    Prod.mk (fun _ _ _ => rfl) b (.inl (Fintype.card_fin b)) ?_
    (wide_word v d hd cx hv k)
  intro s _
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc j
  have he := congrFun hc (j : Fin b)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  rw [Fintype.sum_eq_single j] at he
  · simpa [unitVec] using he
  intro i ne
  simp [unitVec, show j.val ≠ i.val from fun e => ne (Subtype.ext e.symm)]

theorem word_orth [Fintype E] {v : X → E → ℂ} {k : ℕ} {x y : Fin k → X}
    (j : Fin k) (h : star (v (x j)) ⬝ᵥ v (y j) = 0) :
    star (word v k x) ⬝ᵥ word v k y = 0 := by
  let a := fun i e => star (v (x i) e) * v (y i) e
  have hp : ∏ i, ∑ e, a i e = 0 :=
    prod_eq_zero (mem_univ j) h
  rw [Fintype.prod_sum] at hp
  simpa only [dotProduct, Pi.star_apply, word, a, star_prod, prod_mul_distrib] using hp

theorem blocks_orth [Fintype E] {v : X → E → ℂ} {k b : ℕ}
    {x y : Fin b × (Fin k → X)}
    (h : x.1 ≠ y.1 ∨ ∃ j, star (v (x.2 j)) ⬝ᵥ v (y.2 j) = 0) :
    star (blocks v k b x) ⬝ᵥ blocks v k b y = 0 := by
  unfold dotProduct
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro i _
  by_cases a : i = x.1
  · by_cases c : i = y.1
    · obtain ⟨j,hj⟩ := h.resolve_left (by rw [← a, ← c]; simp)
      simpa [dotProduct, blocks, unitVec, a, a.symm.trans c] using word_orth j hj
    · simp [blocks, unitVec, c]
  · simp [blocks, unitVec, a]

end TruthMines.Results.LexicographicSpectrum
