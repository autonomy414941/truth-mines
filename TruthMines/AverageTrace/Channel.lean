module

public import TruthMines.MultiTrace.Model

/-!
# Binary strings and independent deletion traces
-/

@[expose] public section

namespace TruthMines.AverageTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace

variable {α β : Type} {n : ℕ}

abbrev Bits := Word 2
abbrev Test := Bits → ℝ

def bounded (f : α → ℝ) := ∀ a, |f a| ≤ 1

lemma abs_mean (P : Experiment α) {f : α → ℝ} {a : ℝ}
    (h : ∀ x, 0 < P.mass x → |f x| ≤ a) : |P.E f| ≤ a := by
  apply abs_le.mpr
  constructor
  · have := P.mono_mass (f := fun _ => -a) (g := f) fun x hx => (abs_le.mp (h x hx)).1
    rwa [P.const] at this
  have := P.mono_mass (f := f) (g := fun _ => a) fun x hx => (abs_le.mp (h x hx)).2
  rwa [P.const] at this

def source := sample (letter (q := 2) (by decide))

lemma source_len {x : Bits} (hx : 0 < (source n).mass x) : x.length = n := sample_len hx

def selectBits : List Bool → List α → List α
  | b::u, a::x => if b then a :: selectBits u x else selectBits u x
  | _, _ => []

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

def rate := 1 - p.d

lemma rate_pos : 0 < rate p := sub_pos.mpr p.lt
lemma rate_lt : rate p < 1 := sub_lt_self _ p.pos

def toss := law p.bit (fun b => (p.bit_pos b).le) p.bit_sum

lemma coin_mean (f : Bool → ℝ) : (toss p).E f = p.d * f false + rate p * f true := by
  simp [toss, law, Parameter.bit, rate, add_comm]

/-- Each source position survives independently with probability 1 − d. -/
def trace (x : List α) := push (sample (toss p) x.length) (fun u => selectBits u x)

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

end TruthMines.AverageTrace
