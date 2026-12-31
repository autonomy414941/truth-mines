module

public import TruthMines.Results.HyperTrace.Inverse

/-!
# Recovering an inverse from just the surviving array

A missing slice can hide the lengths of all subsequent axes. At the
first empty axis every deeper test is constant. The inverse therefore
agrees with one evaluated using the visible lengths alone.
-/

@[expose] public section

namespace TruthMines.Results.HyperTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real MatrixTrace
open scoped ComplexConjugate

variable {p : Parameter} {d n m k : ℕ}
variable {I J : Axes d} {f g : Axes d → ℂ} {α β z : ℂ}

def visible : (d : ℕ) → Tensor d → Axes d
  | 0, _ => ()
  | d+1, [] => whole 0 (d+1)
  | d+1, x::U => (List.range (U.length+1), visible d x)

def canonical : (d : ℕ) → Axes d → Axes d
  | 0, _ => ()
  | d+1, ([],_) => whole 0 (d+1)
  | d+1, (_::I,J) => (List.range (I.length+1), canonical d J)

lemma visible_restrict (d : ℕ) (I : Axes d) (X : Tensor d) :
    visible d (restrict d I X) = canonical d I := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨I,J⟩ := I
    cases I with
    | nil => rfl
    | cons i I =>
      simp only [restrict,List.map_cons,visible,List.length_map,ih,canonical]
      rfl

lemma compose {I K : List ℕ} {J U V : Axes d}
    (hk : ∀ i ∈ K, i ∈ List.range I.length)
    (h : ∀ x, restrict d U x = restrict d V (restrict d J x)) (X : Tensor (d+1)) :
    restrict (d+1) (K.map (entry I), U) X =
      restrict (d+1) (K,V) (restrict (d+1) (I,J) X) := by
  change List (Tensor d) at X
  let L := (I.map (entry X)).map (restrict d J)
  have he (i : ℕ) (hi : i ∈ K) : entry L i = restrict d J (entry X (entry I i)) := by
    have hu := List.mem_range.mp (hk i hi)
    have ht : i < L.length := by simpa [L]
    rw [entry,List.getElem?_eq_getElem ht,Option.getD_some]
    simp only [L,List.getElem_map,entry,List.getElem?_eq_getElem hu,Option.getD_some]
  change ((K.map (entry I)).map (entry X)).map (restrict d U) =
    (K.map (entry L)).map (restrict d V)
  simp only [List.map_map]
  apply List.map_congr_left
  intro i hi
  simp only [Function.comp_apply,he i hi,h]

lemma align (p : Parameter) (d : ℕ) (I : Axes d) (f g : Axes d → ℂ)
    (h : ∀ J K, (∀ X, restrict d J X = restrict d K (restrict d I X)) → f J = g K) :
    inverse p d f I = inverse p d g (canonical d I) := by
  induction d with
  | zero => exact h () () (fun _ => rfl)
  | succ d ih =>
    obtain ⟨I,J⟩ := I
    cases I with
    | nil =>
      have he (A B : Axes d) : f ([],A) = g ([],B) := h _ _ (fun _ => rfl)
      simp only [inverse,canonical,whole,List.range_zero,inv_nil]
      rw [show (fun A => f ([],A)) = fun _ => g ([],J) from funext fun _ => he _ J,
        show (fun B => g ([],B)) = fun _ => f ([],J) from funext fun _ => (he J _).symm,
        inverse_const,inverse_const,he J J]
    | cons i I =>
      let Z := i::I
      rw [inverse,canonical,inverse]
      have ht := inv_map p (entry Z) (List.range Z.length)
        (fun L => inverse p d (fun K => g (L,K)) (canonical d J))
        (fun L => inverse p d (fun K => f (L,K)) J)
        (by
          intro L _ hl
          symm
          apply ih
          exact fun A B hh => h _ _ (compose hl hh))
      rw [entry_range] at ht
      exact ht.symm

def score (p : Parameter) (d : ℕ) (F : Tensor d → ℂ) (X : Tensor d) :=
  inverse p d (fun J => F (restrict d J X)) (visible d X)

lemma score_at (p : Parameter) (d : ℕ) (I : Axes d) (F : Tensor d → ℂ) (X : Tensor d) :
    score p d F (restrict d I X) = inverse p d (fun J => F (restrict d J X)) I := by
  rw [score,visible_restrict]
  exact (align p d I _ _ (fun _ _ h => congrArg F (h X))).symm

lemma unbiased_slices (p : Parameter) (F : Tensor d → ℂ) {X : Tensor d} (h : Full n d X) :
    cm (slices p n d X) (score p d F) = F X := by
  change cm (masks p d (whole n d)) (fun I => score p d F (restrict d I X)) = _
  simp_rw [score_at]
  rw [inverse_exact,restrict_whole h]

end

end TruthMines.Results.HyperTrace
