import TruthMines.Core.Algebra.TensorStrength
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
Partition rank in coordinates. There are n inputs and one distinguished
output index. Each bipartition is oriented away from the output.
-/

open Finset

namespace TruthMines.PartitionStability

noncomputable section

abbrev Tensor (n : ℕ) (ι ο K : Type) := (Fin n → ι) → ο → K

/-- The factor on the side of the partition disjoint from the output. -/
structure Cut (n : ℕ) (ι K : Type) where
  mask : Finset (Fin n)
  active : mask.Nonempty
  coeff : (↥mask → ι) → K

/-- One product across a nontrivial partition of the n+1 slots. -/
structure Piece (n : ℕ) (ι ο K : Type) extends Cut n ι K where
  other : ({i // i ∉ mask} → ι) → ο → K

variable {n : ℕ} {ι ο K E : Type} [Field K] [Field E]

def Piece.entry (P : Piece n ι ο K) : Tensor n ι ο K :=
  fun x o => P.coeff (fun i => x i) * P.other (fun i => x i) o

def Represents {I : Type} [Fintype I] (P : I → Piece n ι ο K) (T : Tensor n ι ο K) : Prop :=
  ∀ x o, T x o = ∑ t, (P t).entry x o

def Costs (T : Tensor n ι ο K) (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (P : I → Piece n ι ο K), Fintype.card I ≤ r ∧ Represents P T

/-- Used with finite index sets and n ≥ 1. -/
def rank (T : Tensor n ι ο K) : ℕ := sInf {r | Costs T r}

def change (E : Type) [Field E] [Algebra K E] (T : Tensor n ι ο K) : Tensor n ι ο E :=
  fun x o => algebraMap K E (T x o)

/-- A single field-dependent comparison, uniform in all dimensions. -/
def Stable (n : ℕ) (K : Type) [Field K] : Prop :=
  ∃ C : ℕ, ∀ (ι ο : Type) [Fintype ι] [Fintype ο] (T : Tensor n ι ο K),
    rank T ≤ C * rank (change (AlgebraicClosure K) T)

theorem rank_le {I : Type} [Fintype I] {T : Tensor n ι ο K} {P : I → Piece n ι ο K}
    (h : Represents P T) : rank T ≤ Fintype.card I :=
  Nat.sInf_le (s := {r | Costs T r}) ⟨I,_,P,le_rfl,h⟩

theorem attained [Fintype ο] (hn : 0 < n) (T : Tensor n ι ο K) : Costs T (rank T) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let P : ο → Piece n ι ο K := fun k =>
    ⟨⟨univ,univ_nonempty,fun x => T (fun i => x ⟨i,mem_univ _⟩) k⟩,
      fun _ o => if k = o then 1 else 0⟩
  have hp : Represents P T := by intro x o; simp [P, Piece.entry]
  exact Nat.sInf_mem (s := {r | Costs T r}) ⟨_,ο,_,P,le_rfl,hp⟩

/-- Assemble a piece from functions known to depend only on the indicated slots. -/
theorem piece_of_local [Nonempty ι] (S : Finset (Fin n)) (h : S.Nonempty)
    (a : (Fin n → ι) → K) (b : Tensor n ι ο K)
    (ha : ∀ x y, (∀ i ∈ S, x i = y i) → a x = a y)
    (hb : ∀ x y, (∀ i ∉ S, x i = y i) → ∀ o, b x o = b y o) :
    ∃ P : Piece n ι ο K, ∀ x o, P.entry x o = a x * b x o := by
  let j : ι := Classical.arbitrary ι
  let f (z : ↥S → ι) (i : Fin n) := if hi : i ∈ S then z ⟨i,hi⟩ else j
  let g (z : {i // i ∉ S} → ι) (i : Fin n) := if hi : i ∉ S then z ⟨i,hi⟩ else j
  refine ⟨⟨⟨S,h,fun z => a (f z)⟩,fun z => b (g z)⟩,fun x o => ?_⟩
  exact congrArg₂ (· * ·) (ha _ x (fun i hi => by simp [f, hi]))
    (hb _ x (fun i hi => by simp [g, hi]) o)

end
end TruthMines.PartitionStability
