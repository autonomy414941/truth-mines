module

public import TruthMines.Results.VariableTrace.Statement
public import TruthMines.Results.PopulationTrace.Samples

/-!
# Pulling multiplication by a geometric bit sum through independent deletions

The transform acts on an arbitrary trace statistic. The cross term carries the
change in the geometric weight when the leading bit is deleted.
-/

@[expose] public section

namespace TruthMines.Results.VariableTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace PopulationTrace
open TruthMines.Core.InformationTheory.DeletionChannel.Words hiding channel
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y z h : ℝ} {x y : Bits} {f g : Test}

def oneBit (b : Sym) : ℝ := if b = 1 then 1 else 0

def reading (w : ℕ → ℝ) (x : Bits) := ∑ i ∈ range x.length, w i * digit x i

lemma reading_cons (w : ℕ → ℝ) (b : Sym) (x : Bits) :
    reading w (b::x) = w 0 * oneBit b + reading (fun i => w (i+1)) x := by
  simp only [reading,List.length_cons,sum_range_succ',digit,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.some.injEq,oneBit]
  rw [add_comm]

def geometric (z : ℝ) := reading (fun i => z^i)

lemma geometric_cons (z : ℝ) (b : Sym) (x : Bits) :
    geometric z (b::x) = oneBit b + z * geometric z x := by
  rw [geometric,reading_cons,pow_zero,one_mul,reading,reading,mul_sum]
  simp only [pow_succ',mul_assoc]

def advance (p : Parameter) (z : ℝ) : Test → Bits → ℝ
  | _, [] => 0
  | f, b::u =>
    oneBit b * (p.d / rate p * f u + f (b::u)) +
      ((z-1)*p.d / rate p) * advance p z f u + z * advance p z (fun t => f (b::t)) u

lemma advance_mean (p : Parameter) (z : ℝ) (f : Test) (x : Bits) :
    (trace p x).E (advance p z f) = geometric z x * (trace p x).E f := by
  induction x generalizing f with
  | nil => simp [trace_empty,advance,geometric,reading]
  | cons b x ih =>
    rw [trace_cons,geometric_cons,trace_cons,ih]
    simp only [advance,(trace p x).add,(trace p x).mul,ih]
    have hp := rate_pos p
    field_simp
    ring

/-- Uniform bound on the part of the output space that can be observed. -/
def Bound (n : ℕ) (f : Test) (B : ℝ) := ∀ u : Bits, u.length ≤ n → |f u| ≤ B

end

end TruthMines.Results.VariableTrace
