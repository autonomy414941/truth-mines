module

public import TruthMines.Results.CircularTrace.Model

/-!
# A sum over retained starting positions
-/

@[expose] public section

namespace TruthMines.Results.CircularTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace SyncTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {f g : Signal} {P Q : Experiment Bits} {σ τ : Sym}

def partialCuts (f : Signal) (x y : Bits) :=
  ∑ i ∈ range x.length, f (x.drop i ++ (y ++ x.take i))

lemma partial_nil (f : Signal) (x : Bits) : partialCuts f x [] = cuts f x := by
  refine sum_congr rfl fun i hi => ?_
  rw [List.nil_append,List.rotate_eq_drop_append_take (mem_range.mp hi).le]

lemma partial_cons (f : Signal) (x y : Bits) (b : Sym) :
    partialCuts f (b::x) y = f (b::(x++y)) + partialCuts f x (y++[b]) := by
  simp only [partialCuts,List.length_cons,sum_range_succ',List.drop_succ_cons,
    List.take_succ_cons,List.drop_zero,List.take_zero,List.append_nil,List.cons_append,
    List.append_assoc,List.nil_append]
  rw [add_comm]

lemma score_plus (p : Parameter) (f g : Signal) (x : Bits) :
    score p (fun y => f y + g y) x = score p f x + score p g x := cm_add _ _ _

lemma score_multiple (p : Parameter) (f : Signal) (z : ℂ) (x : Bits) :
    score p (fun y => z*f y) x = z*score p f x := cm_mul _ _ _

lemma score_append (p : Parameter) (f : Signal) (x y : Bits) :
    score p f (x++y) = score p (fun u => score p (fun v => f (u++v)) y) x := by
  apply Complex.ext <;> simp only [score,cm,trace_append]

lemma score_last (p : Parameter) (f : Signal) (x : Bits) (b : Sym) :
    score p f (x++[b]) = p.d*score p f x + rate p*score p (fun y => f (y++[b])) x := by
  rw [score,cm_append,cm_add,cm_mul,cm_mul]
  rfl

def observedCuts (p : Parameter) (f : Signal) (x y : Bits) :=
  score p (fun u => score p (partialCuts f u) y) x

lemma observed_cons (p : Parameter) (f : Signal) (x y : Bits) (b : Sym) :
    observedCuts p f (b::x) y = rate p*score p (fun u => f (b::u)) (x++y) +
      observedCuts p f x (y++[b]) := by
  have he (u : Bits) : partialCuts f (b::u) =
      fun v => f (b::(u++v)) + partialCuts f u (v++[b]) := by
    funext v
    exact partial_cons _ _ _ _
  rw [observedCuts,observedCuts,score_cons,score_append]
  simp_rw [he,score_last,score_plus,score_multiple]
  ring

/-- At each retained letter, mix keeping and dropping the first symbol
again. The reciprocal retention factor compensates for the probability
that the position was available as a cut. -/
def reroot (p : Parameter) (f : Signal) (x : Bits) :=
  f x + (p.d/(rate p:ℂ))*f x.tail

lemma reroot_score (p : Parameter) (f : Signal) (x : Bits) (b : Sym) :
    rate p*score p (fun u => reroot p f (b::u)) x = score p f (b::x) := by
  simp only [reroot,List.tail_cons,score_plus,score_multiple,score_cons]
  have hp := Complex.ofReal_ne_zero.mpr (rate_pos p).ne'
  field_simp
  ring

lemma average_cuts (p : Parameter) (f : Signal) (x y : Bits) :
    observedCuts p (reroot p f) x y = partialCuts (score p f) x y := by
  induction x generalizing y with
  | nil =>
    have he : partialCuts (reroot p f) [] = fun _ => 0 := by funext u; simp [partialCuts]
    simp only [observedCuts,score,cm,trace_empty,he,Experiment.const]
    simp [partialCuts]
    rfl
  | cons b x ih => rw [observed_cons,partial_cons,ih,reroot_score]

lemma transfer_cuts (p : Parameter) (f : Signal) (x : Bits) :
    cm (circular p x) (cuts (reroot p f)) = cuts (score p f) x := by
  rw [circular_cuts,← partial_nil,← average_cuts]
  have he (u : Bits) : score p (partialCuts (reroot p f) u) [] = cuts (reroot p f) u := by
    apply Complex.ext <;> simp [score,cm,trace_empty,partial_nil]
  simp only [observedCuts,he]

end

end TruthMines.Results.CircularTrace
