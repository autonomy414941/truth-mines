module

public import TruthMines.Core.InformationTheory.FiniteExperiment.Sampling
public import TruthMines.Core.InformationTheory.DeletionChannel.Words

/-!
# Independent deletion trace experiments

The original common deletion probability and independently retained subsequence,
including the fair binary source, event tests, binomial sample length and
exact concatenation/length identities. No reconstruction bound enters this layer.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.InformationTheory.DeletionChannel.Trace

open Finset Real TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Words

structure Parameter where
  d : ℝ
  pos : 0 < d
  lt : d < 1

namespace Parameter
variable (p : Parameter)

def bit (b : Bool) : ℝ := if b then 1-p.d else p.d

lemma bit_pos (b : Bool) : 0 < p.bit b := by
  cases b
  · exact p.pos
  exact sub_pos.mpr p.lt

lemma bit_sum : ∑ b : Bool, p.bit b = 1 := by simp [bit]

end Parameter

variable {q : ℕ}

def letter (hq : 0 < q) := fair (Fin q) (by simpa)

lemma letter_mass (hq : 0 < q) (a : Fin q) : (letter hq).mass a = (q:ℝ)⁻¹ := by
  simp [letter,fair_mass]

section
variable {α : Type}

abbrev Bits := Word 2
abbrev Sym := Fin 2
abbrev Test := Bits → ℝ

def source := sample (letter (q := 2) (by decide))

def selectBits : List Bool → List α → List α
  | b::u, a::x => if b then a :: selectBits u x else selectBits u x
  | _, _ => []

def rate (p : Parameter) := 1 - p.d

def toss (p : Parameter) := law p.bit (fun b => (p.bit_pos b).le) p.bit_sum

/-- Each source position survives independently with probability 1 − d. -/
def trace (p : Parameter) (x : List α) :=
  push (sample (toss p) x.length) (fun u => selectBits u x)

end

section
variable {α β : Type} {n : ℕ}

lemma source_len {x : Bits} (hx : 0 < (source n).mass x) : x.length = n := sample_len hx

lemma select_append {u v : List Bool} {x y : List α} (h : u.length = x.length) :
    selectBits (u ++ v) (x ++ y) = selectBits u x ++ selectBits v y := by
  induction u generalizing x with
  | nil => cases x <;> simp_all [selectBits]
  | cons b u ih =>
    cases x with
    | nil => simp at h
    | cons a x =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases b <;> simp [selectBits, ih h]

lemma select_length {u : List Bool} {x : List α} (h : u.length = x.length) :
    (selectBits u x).length = u.count true := by
  induction u generalizing x with
  | nil => simp [selectBits]
  | cons b u ih =>
    cases x with
    | nil => simp at h
    | cons a x =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases b <;> simp [selectBits, ih h]

variable (p : Parameter)

lemma rate_pos : 0 < rate p := sub_pos.mpr p.lt
lemma rate_lt : rate p < 1 := sub_lt_self _ p.pos

lemma coin_mean (f : Bool → ℝ) : (toss p).E f = p.d * f false + rate p * f true := by
  simp [toss, law, Parameter.bit, rate, add_comm]

lemma trace_append (x y : List α) (f : List α → ℝ) :
    (trace p (x ++ y)).E f =
      (trace p x).E (fun a => (trace p y).E fun b => f (a ++ b)) := by
  simp only [trace,eval_push,List.length_append,sample_split]
  apply econgr
  intro u hu
  simp only [select_append (sample_len hu)]

def bin (n : ℕ) := push (sample (toss p) n) (fun u => u.count true)

lemma bin_zero (f : ℕ → ℝ) : (bin p 0).E f = f 0 := rfl

lemma bin_step (n : ℕ) (f : ℕ → ℝ) :
    (bin p (n+1)).E f = p.d * (bin p n).E f +
      rate p * (bin p n).E (fun i => f (i+1)) := by
  simp [bin,eval_push,sample_succ,coin_mean,List.count_cons]

lemma trace_count (x : Bits) (f : ℕ → ℝ) :
    (trace p x).E (fun y => f y.length) = (bin p x.length).E f := by
  simp only [trace,bin,eval_push]
  exact econgr fun u hu => congrArg f (select_length (sample_len hu))

variable {p}

lemma bin_le {i : ℕ} (h : 0 < (bin p n).mass i) : i ≤ n := by
  obtain ⟨u,hu,rfl⟩ := from_push h
  exact (List.count_le_length).trans (sample_len hu).le

lemma trace_le {x y : List α} (h : 0 < (trace p x).mass y) : y.length ≤ x.length := by
  obtain ⟨u,hu,rfl⟩ := from_push h
  rw [select_length (sample_len hu)]
  exact List.count_le_length.trans (sample_len hu).le
end

end TruthMines.Core.InformationTheory.DeletionChannel.Trace
