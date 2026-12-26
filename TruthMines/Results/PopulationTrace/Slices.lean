module

public import TruthMines.Results.PopulationTrace.Queries

/-!
# Restricting an inverse statistic to cylinders of fixed output length
-/

@[expose] public section

namespace TruthMines.Results.PopulationTrace

noncomputable section

open LargeAlphabetDeletion hiding prob channel
open RepeatChannel hiding rate
open Finset Real MultiTrace AverageTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {x y : Bits} {f g : Signal}

open scoped Classical

variable {U : Pattern}

/-- Restrict to a cylinder, and evaluate the inverse on the first i bits. -/
def piece (p : Parameter) (N i : ℕ) (U : Pattern) (f : Signal) : Signal :=
  fun x => if x.length = N ∧ agrees U x then invTest p f (x.take i) else 0

def indicator (q : Query) : Signal := fun x => (feature q x : ℂ)

lemma piece_const (p : Parameter) (N i : ℕ) (U : Pattern) (c : ℂ) :
    piece p N i U (fun _ => c) = c • indicator (N,U) := by
  funext x
  have he := inv_geometric p 1 c (x.take i)
  rw [show weighted 1 (fun _ : Bits => c) = fun _ => c by funext x; simp [weighted],
    inverse_one,one_pow,one_mul] at he
  simp only [piece,he,Pi.smul_apply,smul_eq_mul,indicator,feature,flag]
  split <;> simp

lemma piece_mix (p : Parameter) (N i : ℕ) (U : Pattern) (f g : Signal) (α β : ℂ) :
    piece p N i U (fun x => α*f x + β*g x) =
      α • piece p N i U f + β • piece p N i U g := by
  funext x
  simp only [piece,Pi.add_apply,Pi.smul_apply,smul_eq_mul,inv_mix]
  split <;> simp

def next (f : Signal) (z : ℂ) (r : ℕ) (b : Sym) : Signal :=
  fun x => (f (x++[b])-z*f x)/4^r

lemma agrees_cons (i : ℕ) (b : Sym) (U : Pattern) (x : Bits) :
    agrees ((i,b)::U) x ↔ x[i]? = some b ∧ agrees U x := by
  simp only [agrees,List.forall_mem_cons]

lemma piece_step (hi : i < N) (p : Parameter) (U : Pattern) (f : Signal) (z : ℂ) (r : ℕ) :
    piece p N (i+1) U f =
    inverseStep p z • piece p N i U f + (4^r/(rate p : ℂ)) •
      (piece p N i ((i,0)::U) (next f z r 0) +
       piece p N i ((i,1)::U) (next f z r 1)) := by
  funext x
  simp only [piece,Pi.add_apply,Pi.smul_apply,smul_eq_mul,agrees_cons]
  by_cases hx : x.length = N
  · have hh : i < x.length := by omega
    rw [List.take_succ_eq_append_getElem hh,List.getElem?_eq_getElem hh,
      inv_dynamic p f _ _ _ (force_step f z r _)]
    generalize x[i] = b
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl|rfl <;> by_cases hu : agrees U x <;> simp [hx,hu] <;> exact Or.inl rfl
  simp [hx]

/-- Reassemble the full inverse on all traces up to length n. -/
def assembled (p : Parameter) (n : ℕ) (f : Signal) : Signal :=
  ∑ N ∈ range (n+1), piece p N N [] f

lemma assembled_eq (p : Parameter) (f : Signal) (hx : x.length ≤ n) :
    assembled p n f x = invTest p f x := by
  simp [assembled,Finset.sum_apply,piece,agrees,Nat.lt_succ_of_le hx]

end

end TruthMines.Results.PopulationTrace
