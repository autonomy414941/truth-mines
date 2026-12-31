module

public import TruthMines.Results.HyperDeck.Weights
public import TruthMines.Results.AverageTrace.Mark

/-!
# Words depending on one common set of surviving indices

An appended position contributes one indicator, a univariate polynomial
of a linear gap length, and a mark on the preceding word. Sharing a mask
between the position, the letter and the prefix is allowed.
-/

@[expose] public section

namespace TruthMines.Results.HyperDeck

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment Finset Real

variable {n K D : ℕ} {L : ℝ} {z : ℂ}
open AverageTrace
variable {ι : Type} {Q : MarkOn ι} {ρ : (Mask → ι) → Prop}
variable {U : Mask → List ι}

/-- A word is built by appending letters with admissible dependence
on a mask. Each position may be retained by its own Boolean linear
test, and this includes the option to keep every letter. -/
inductive Family (ρ : (Mask → ι) → Prop) : (Mask → List ι) → Prop
  | nil : Family ρ (fun _ => [])
  | step {U : Mask → List ι} {X : Mask → ι} (hU : Family ρ U) (hX : ρ X)
      (p : Mask → Prop) [DecidablePred p] (hp : Low 1 (fun I => if p I then 1 else 0)) :
      Family ρ (fun I => if p I then U I ++ [X I] else U I)

lemma Family.length (hU : Family ρ U) : Low 1 (fun I => ((U I).length:ℂ)) := by
  induction hU with
  | nil => exact Low.const _
  | step _ _ p hp ih =>
    convert ih.add hp using 1
    funext I
    by_cases h : p I <;> simp [h]

def Thin (ρ : (Mask → ι) → Prop) (D : ℕ) (Q : MarkOn ι) :=
  ∀ X U, ρ X → Family ρ U → Low D (fun I => Q (X I) (U I))

def Light (K : ℕ) (W : ℕ → ℕ → ℂ) :=
  ∀ f g : Mask → ℕ, Low 1 (fun I => (f I:ℂ)) → Low 1 (fun I => (g I:ℂ)) →
    (∀ I, f I ≤ g I) → Low K (fun I => W (f I) (g I))

lemma light_before {P : ℕ → ℂ} (h : Weight n K L z P) :
    Light K (fun i _ => P i) := fun f _ hf _ _ => h.2 f hf

lemma light_after {P : ℕ → ℂ} (h : Weight n K L z P) :
    Light K (fun i j => P (j-i)) := by
  intro f g hf hg he
  apply h.2 (fun I => g I - f I)
  simpa only [Nat.cast_sub (he _)] using hg.sub hf

variable [Inhabited ι] {W : ℕ → ℕ → ℂ}

def collect (W : ℕ → ℕ → ℂ) (Q : MarkOn ι) (m : ℕ) (x : List ι) :=
  ∑ i ∈ range x.length, W i m * readAt Q x i

lemma collect_append (W : ℕ → ℕ → ℂ) (Q : MarkOn ι) (m : ℕ) (x : List ι) (b : ι) :
    collect W Q m (x++[b]) = collect W Q m x + W x.length m * Q b x := by
  rw [collect,List.length_append,List.length_singleton,sum_range_succ,readAt_last,collect]
  exact congrArg (· + W x.length m * Q b x) (sum_congr rfl fun i hi => by
    rw [readAt_append Q x _ (mem_range.mp hi)])

lemma collect_low (hQ : Thin ρ D Q) (hW : Light K W) (hU : Family ρ U)
    (g : Mask → ℕ) (hg : Low 1 (fun I => (g I:ℂ))) (he : ∀ I, (U I).length ≤ g I) :
    Low (D+K+1) (fun I => collect W Q (g I) (U I)) := by
  induction hU with
  | nil => simpa [collect] using (Low.const (k := D+K+1) 0)
  | @step U X hU hX p inst hp ih =>
    have hh (I : Mask) : (U I).length ≤ g I := by
      specialize he I
      by_cases hi : p I <;> simp [hi] at he <;> omega
    have hw := hW _ _ hU.length hg hh
    convert (ih hh).add (((hQ X U hX hU).mul hw).mul hp) using 1
    funext I
    by_cases ht : p I <;> simp [ht,collect_append,mul_comm]

def aggregate (W : ℕ → ℕ → ℂ) (Q : MarkOn ι) (x : List ι) :=
  collect W Q x.length x

lemma aggregate_low (hQ : Thin ρ D Q) (hW : Light K W) (hU : Family ρ U) :
    Low (D+K+1) (fun I => aggregate W Q (U I)) :=
  collect_low hQ hW hU _ hU.length fun _ => le_rfl

end

end TruthMines.Results.HyperDeck
