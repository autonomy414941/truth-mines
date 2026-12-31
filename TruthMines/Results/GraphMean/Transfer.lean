module

public import TruthMines.Results.GraphMean.Edges
public import TruthMines.Core.InformationTheory.DeletionChannel.TraceComplex

/-!
# How vertex deletion acts on the edge generating function
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {G F : Graph n} {x y : Vertices} {f g : Vertices → ℂ}

def channel (p : Parameter) (z : ℂ) := (p.d:ℂ) + rate p*z

lemma length_mean (p : Parameter) (w : ℂ) (x : Vertices) :
    cm (trace p x) (fun y => w^y.length) = channel p w ^ x.length := by
  induction x with
  | nil => apply Complex.ext <;> simp [cm,trace_empty]
  | cons a x ih =>
    rw [cm_cons,ih]
    simp only [List.length_cons,pow_succ,cm_mul',ih,channel]
    ring

lemma row_mean (p : Parameter) (G : Graph n) (a : ℕ) (v w : ℂ) (x : Vertices) :
    cm (trace p x) (row G a v w) =
      rate p * row G a (channel p v) (channel p w) x := by
  induction x with
  | nil => apply Complex.ext <;> simp [cm,trace_empty,row]
  | cons b x ih =>
    rw [cm_cons,ih]
    simp only [row,cm_add,cm_mul,length_mean,ih,channel]
    ring

lemma edges_mean (p : Parameter) (G : Graph n) (z v w : ℂ) (x : Vertices) :
    cm (trace p x) (edges G z v w) =
      (rate p:ℂ)^2 * edges G (channel p z) (channel p v) (channel p w) x := by
  induction x with
  | nil => apply Complex.ext <;> simp [cm,trace_empty,edges]
  | cons a x ih =>
    rw [cm_cons,ih]
    simp only [edges,cm_add,cm_mul,row_mean,ih,channel]
    ring

def transform (p : Parameter) (G : Graph n) (z v w : ℂ) :=
  cm (survivors p n) (edges G z v w)

lemma transfer (p : Parameter) (G : Graph n) (z v w : ℂ) :
    transform p G z v w =
      (rate p:ℂ)^2 * surface G (channel p z) (channel p v) (channel p w) := by
  rw [transform,survivors,edges_mean,full_edges]

end

end TruthMines.Results.GraphMean
