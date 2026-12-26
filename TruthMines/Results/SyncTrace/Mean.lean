module

public import TruthMines.Results.SyncTrace.Block

/-!
# Complex expectations over a random block
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open Finset Real LargeAlphabetDeletion RepeatChannel MultiTrace AverageTrace
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}

lemma expand_cm {s : Finset Bits} (hs : ∀ F, P.E F = ∑ x ∈ s, P.mass x * F x)
    (f : Signal) : cm P f = ∑ x ∈ s, (P.mass x:ℂ)*f x := by
  apply Complex.ext <;> simp [cm,hs,Complex.re_sum,Complex.im_sum]

lemma cm_add (P : Experiment Bits) (f g : Signal) :
    cm P (fun x => f x + g x) = cm P f + cm P g := by
  apply Complex.ext <;> simp [cm,P.add]

lemma cm_mul (P : Experiment Bits) (z : ℂ) (f : Signal) :
    cm P (fun x => z*f x) = z * cm P f := by
  obtain ⟨s,hs⟩ := P.expand
  rw [expand_cm hs,expand_cm hs,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma cm_mul' (P : Experiment Bits) (f : Signal) (z : ℂ) :
    cm P (fun x => f x*z) = cm P f * z := by
  simp_rw [mul_comm _ z,cm_mul]

lemma cm_const (P : Experiment Bits) (z : ℂ) : cm P (fun _ => z) = z := by
  apply Complex.ext <;> simp [cm]

lemma cm_real (P : Experiment Bits) (f : Test) :
    cm P (fun x => (f x:ℂ)) = (P.E f:ℂ) := by
  apply Complex.ext <;> simp [cm]

lemma cm_norm (P : Experiment Bits) (f : Signal) : ‖cm P f‖ ≤ P.E (fun w => ‖f w‖) := by
  obtain ⟨s,hs⟩ := P.expand
  rw [expand_cm hs,hs]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun w _ => norm_rmul _ (P.mass_nonneg w) _)

lemma cm_second (hf : ∀ w : Bits, ‖f w‖ ≤ (w.length:ℝ)^2 * t)
    (hs : second P ≤ H) (ht : 0 ≤ t) : ‖cm P f‖ ≤ H*t := by
  refine ((cm_norm _ _).trans (P.mono hf)).trans ?_
  simp_rw [mul_comm _ t,P.mul]
  exact mul_le_mul_of_nonneg_left hs ht

lemma cm_snoc (C : Emission) (x : Bits) (b : Sym) (f : Signal) :
    cm (reads C (x++[b])) f = cm (reads C x) (fun u => cm (C b) (fun w => f (u++w))) := by
  apply Complex.ext <;> simp only [cm,reads_snoc]

/-- The probability generating function of the emitted length. -/
def pgf (P : Experiment Bits) (z : ℂ) := cm P fun w => z^w.length

lemma pgf_one (P : Experiment Bits) : pgf P 1 = 1 := by simp [pgf,cm_const]

lemma Regular.pgf_eq (hC : Regular C H n) (b : Sym) (z : ℂ) :
    pgf (C b) z = pgf (C 0) z := by
  apply Complex.ext
  · exact hC.common b (fun i => (z^i).re)
  exact hC.common b (fun i => (z^i).im)

end

end TruthMines.Results.SyncTrace
