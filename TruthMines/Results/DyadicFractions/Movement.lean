module

public import TruthMines.Results.DyadicFractions.Invariance

/-!
# Separation by recurring masks

The commutator of the two triangular directions acts diagonally
on the selected labels. Interpolation recovers independent
translations on labels distinguished by the available masks.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable {I : Type} [CharZero K] {p : J → I} {S : Subalgebra K (Tensor J K)}

def mark (K : Type) [Field K] (a : I → Prop) (i : I) : K := if a i then 1 else 0

def Allows (S : Subalgebra K (Tensor J K)) (p : J → I) (a : I → Prop) :=
  ∀ (x : Fin 2) (s : K), act (a ∘ p) (raise x s) ∈ S

theorem Allows.lower_dir {a : I → Prop} (h : Allows S p a) :
    Good S (fun j => lower (mark K a (p j))) := by
  refine SparseFractions.extract fun s => ?_
  convert h 1 s using 1
  unfold act
  congr 1
  funext j
  ext i k
  by_cases hn : a (p j) <;> fin_cases i <;> fin_cases k <;> simp [raise,mark,lower,hn]

theorem Allows.upper_dir {a : I → Prop} (h : Allows S p a) :
    Good S (fun j => upper (mark K a (p j))) := by
  refine SparseFractions.extract fun s => ?_
  convert h 0 s using 1
  unfold act
  congr 1
  funext j
  ext i k
  by_cases hn : a (p j) <;> fin_cases i <;> fin_cases k <;> simp [raise,mark,upper,hn]

theorem Allows.diagonal {a : I → Prop} (h : Allows S p a) :
    Good S (fun j => SparseFractions.diag (mark K a (p j))) := by
  refine (h.upper_dir.bracket h.lower_dir).cong fun j => ?_
  ext i k
  by_cases hn : a (p j) <;> fin_cases i <;> fin_cases k <;>
    simp [mark,upper,lower,SparseFractions.diag,hn]

theorem movement [Fintype I] (ha : ∀ i, ∃ a, Allows S p a ∧ a i)
    (hs : ∀ i j, i ≠ j → ∃ a, Allows S p a ∧ a i ≠ a j) (w : I → K) :
    pack (fun j => 1 + lower (w (p j))) ∈ S := by
  have hw : w ∈ weights S p (lower 1) := by
    apply interpolate
    · intro i j hij
      obtain ⟨a,h,he⟩ := hs i j hij
      refine ⟨mark K a,?_,lower_mul h.diagonal⟩
      by_cases hi : a i <;> by_cases hj : a j <;> simp [mark,hi,hj] at he ⊢
    · intro i _
      obtain ⟨a,h,hi⟩ := ha i
      exact ⟨mark K a,lower_weight.mpr h.lower_dir,by simp [mark,hi]⟩
  have hz (t : K) : lower t * lower t = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lower]
  simpa only [one_smul] using integrate (A := fun j => lower (w (p j))) (fun j => hz _)
    (lower_weight.mp hw) (1 : K)

end TruthMines.DyadicFractions
