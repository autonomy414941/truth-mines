module

public import TruthMines.Results.PartitionSubrank.Columns
public import TruthMines.Results.PartitionSubrank.Subsets

/-! A label stands for an input vector. Each column uses n distinct labels.
Columns sharing a label share all polynomial variables of that vector. -/

@[expose] public section

open Finset MvPolynomial
open TruthMines.Core.Algebra.PartitionRank

namespace TruthMines.Results.PartitionSubrank
noncomputable section

variable {J A K ι ο : Type} [Field K] {n : ℕ}

/-- A table of ordered choices of input labels, one choice per column.
Distinct columns use different sets of labels. -/
structure Pattern (n : ℕ) (J A : Type) where
  row : J → Fin n → A
  inj : ∀ j, Function.Injective (row j)
  separate : ∀ u j, Set.range (row u) ⊆ Set.range (row j) → u = j

namespace Pattern
variable (L : Pattern n J A)

def key (j : J) (p : Fin n × ι) := (L.row j p.1,p.2)

theorem key_injective (j : J) : Function.Injective (L.key j (ι := ι)) := by
  intro p q h
  exact Prod.ext (L.inj j (congrArg Prod.fst h)) (congrArg (@Prod.snd A ι) h)

def dirs (u : J) (x : Fin n → ι) (i : Fin n) := (L.row u i,x i)

variable [Fintype ι]

def column (T : Tensor n ι ο K) (j : J) (o : ο) : MvPolynomial (A × ι) K :=
  ∑ f, C (T f o) * ∏ i, X (L.row j i,f i)

theorem eval_column (T : Tensor n ι ο K) (j : J) (b : A × ι → K) :
    (fun o => eval b (L.column T j o)) =
      contract T (fun i a => b (L.row j i,a)) := by
  funext o
  simp [column,contract]

theorem absent (T : Tensor n ι ο K) (j : J) (a : A) (t : ι) (o : ο)
    (h : a ∉ Set.range (L.row j)) :
    pderiv (a,t) (L.column T j o) = 0 := by
  have hp (s : Finset (Fin n)) (f : Fin n → ι) :
      pderiv (a,t) (∏ i ∈ s, X (L.row j i,f i) : MvPolynomial (A × ι) K) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hn : (L.row j i,f i) ≠ (a,t) := fun he => h ⟨i,congrArg Prod.fst he⟩
      simp only [prod_insert hi,pderiv_mul,pderiv_X_of_ne hn,ih,zero_mul,mul_zero,add_zero]
  simp [column,hp]

theorem off (T : Tensor n ι ο K) (u j : J) (x : Fin n → ι) (o : ο) (h : u ≠ j) :
    diff (L.dirs u x) univ.toList (L.column T j o) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, L.row u i ∉ Set.range (L.row j) := by
    by_contra! h'
    exact h (L.separate u j (by rintro _ ⟨i,rfl⟩; exact h' i))
  exact missing (i := i) (by simp) (L.absent T j _ _ o hi)

theorem diagonal (T : Tensor n ι ο K) (u : J) (x : Fin n → ι) (o : ο) :
    diff (L.dirs u x) univ.toList (L.column T u o) = C (T x o) := by
  unfold dirs
  simpa [column,polynomial,shift,key] using recover (L.key_injective u) T 0 x o

end Pattern
end
end TruthMines.Results.PartitionSubrank
