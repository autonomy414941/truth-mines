module

public import TruthMines.Results.MatrixTrace.Unbiased
public import TruthMines.Results.MatrixTrace.Layer
public import TruthMines.Results.CircularTrace.Inverse

/-!
# Applying the column inverse to a row recurrence

No extension outside the allowed masks needs a norm bound. The inverse
on a word of length m only evaluates functionals on words of length at
most m.
-/

@[expose] public section

namespace TruthMines.Results.MatrixTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace

variable {n m D r : ℕ} {δ ε B L : ℝ} {p : Parameter} {F : Probe} {U : Grid}

variable {ι κ : Type} {Γ : Grades κ} {A : Surface ι κ}

lemma Layer.apply (hA : Layer Γ δ ε D r A) (L : (κ → ℂ) → ℂ)
    (hl : ∀ f g α β, L (fun I => α*f I+β*g I) = α*L f+β*L g)
    (hb : ∀ u, Γ.valid ε D u → ‖L u‖ ≤ 1) :
    State 0 δ r (fun U => L (A U)) := by
  induction hA with
  | coeff hu => exact .scalar (hb _ hu)
  | mix _ _ h ihA ihB =>
    simp_rw [hl]
    exact .mix ihA ihB h
  | @step r A z hz h0 hs ih =>
    refine .step hz ?_ fun x => ?_
    · have h := hl (A []) (A []) 0 0
      simpa [show A [] = fun _ => 0 from funext h0] using h
    convert ih x using 1
    funext U
    dsimp only
    rw [show (fun I => (A (U++[x]) I - z*A U I)/4^r) =
        fun I => 1/4^r*A (U++[x]) I + (-z/4^r)*A U I by funext I; ring,hl]
    ring

def cap (n : ℕ) (I : List ℕ) : Mask n := ⟨I.take n,by simp⟩

lemma cap_eq (hm : m ≤ n) (p : Parameter) (u : List ℕ → ℂ) :
    invTest p (fun I => u (cap n I).val) (List.range m) =
      invTest p u (List.range m) := by
  have ht := inv_map p id (List.range m) (fun I => u (cap n I).val) u
    (by intro I hI _; simp at hI; simp [cap,List.take_of_length_le (hI.trans hm)])
  simpa using ht

def normal (n : ℕ) (p : Parameter) (m : ℕ) (B : ℝ) (u : Mask n → ℂ) :=
  invTest p (fun I => u (cap n I)) (List.range m) / B

lemma Layer.undo_state (hA : Layer (singles n) δ ε D r (fun U I => F (columns U I.val)))
    (H : Room p 1 ε D n B) (hm : m ≤ n) :
    State 0 δ r (fun U => undo p F m U / (B:ℂ)^D) := by
  have hB := H.base
  have hh := hA.apply (normal n p m (B^D)) (by
    intro f g α β
    unfold normal
    rw [inv_mix p (fun I => f (cap n I)) (fun I => g (cap n I))]
    ring) (by
      rintro _ ⟨u,hu,rfl⟩
      unfold normal
      rw [cap_eq hm,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
        div_le_one (by positivity)]
      exact CircularTrace.inverse_bound hu H le_rfl (by simpa))
  convert hh using 1
  funext U
  rw [normal,cap_eq hm p (fun I => F (columns U I)),Complex.ofReal_pow]
  rfl

lemma inv_div {ι : Type} (p : Parameter) (g : List ι → ℂ) (U : List ι) (z : ℂ) :
    invTest p (fun y => g y/z) U = invTest p g U/z := by
  simpa [div_eq_inv_mul] using inv_mix p g g U z⁻¹ 0

lemma Layer.recover_bound (hA : Layer (singles n) δ ε D r (fun U I => F (columns U I.val)))
    (H : Room p 1 ε D n B) (H' : Room p 1 δ r n L)
    (hu : U.length ≤ n) (hw : width U ≤ n) :
    ‖recover p F U‖ ≤ L^r * B^D := by
  have hh := CircularTrace.inverse_bound (hA.undo_state H hw) H' le_rfl hu
  have hb := H.base
  rwa [inv_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < B),div_le_iff₀ (by positivity)] at hh

end

end TruthMines.Results.MatrixTrace
