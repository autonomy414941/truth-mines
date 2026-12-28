module

public import TruthMines.Results.NullFaceAttachment.Coordinates
public import TruthMines.Results.NullFaceAttachment.Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # The cone inequalities from a metric near the Minkowski form -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open scoped Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "Iₑ" => 𝓘(ℝ, Event)

namespace Atlas

open Chart
attribute [local instance] Chart.formSpace Chart.formGroup

lemma prod_square {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (p : E × F) :
    ‖p‖^2 ≤ ‖p.1‖^2 + ‖p.2‖^2 := by
  rw [Prod.norm_def p]
  rcases le_total ‖p.1‖ ‖p.2‖ with h|h
  · rw [max_eq_right h];linarith only [sq_nonneg ‖p.1‖]
  rw [max_eq_left h];linarith only [sq_nonneg ‖p.2‖]

lemma flat_lower (V : Event) :
    ‖V‖^2 ≤ matrixForm pack minkowskiMat4 V V + 2*V.1^2 := by
  have h1 := prod_square V
  have h2 := prod_square V.2
  have h3 := prod_square V.2.1
  simp only [Real.norm_eq_abs,sq_abs] at h1 h2 h3
  rw [initial]
  linarith only [h1,h2,h3]

lemma flat_upper (V : Event) :
    matrixForm pack minkowskiMat4 V V ≤ 3*‖V.2‖^2 - V.1^2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le V.2.1).trans (norm_fst_le V.2)) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le V.2.1).trans (norm_fst_le V.2)) 2
  have h3 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le V.2) 2
  simp only [Real.norm_eq_abs,sq_abs] at h1 h2 h3
  rw [initial]
  linarith only [h1,h2,h3]

lemma cone_pair {B : Matrix (Fin 4) (Fin 4) ℝ}
    (he : ‖matrixForm pack B - matrixForm pack minkowskiMat4‖ ≤ 1/2) (V : Event) :
    ‖V‖^2/2 - 2*V.1^2 ≤ matrixForm pack B V V ∧
    matrixForm pack B V V ≤ 4*‖V.2‖^2 - V.1^2/2 := by
  have h := (eval_le (matrixForm pack B - matrixForm pack minkowskiMat4) V V).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (norm_nonneg _))
  rw [sub_apply,sub_apply,abs_le] at h
  have hh := prod_square V
  rw [Real.norm_eq_abs,sq_abs] at hh
  constructor
  · linarith only [h,flat_lower V]
  · linarith only [h,flat_upper V,hh,sq_nonneg ‖V.2‖]

def components (k : Event ≃L[ℝ] Vec4) (b : Sym2Field4) (y : Event) : Form :=
  matrixForm k (b (k y))

lemma tensor_cont {b : Sym2Field4} {p : Vec4} (k : Event ≃L[ℝ] Vec4)
    (h : ∀ i j, ContinuousAt (fun q => b q i j) p) :
    ContinuousAt (fun q => matrixForm k (b q)) p := by
  unfold matrixForm
  unfold ContinuousAt
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (h i j).smul continuousAt_const

lemma tensor_smooth {b : Sym2Field4} {p : Event} (k : Event ≃L[ℝ] Vec4)
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun q => b q i j) (k p)) :
    ContDiffAt ℝ ∞ (components k b) p := by
  unfold components matrixForm
  exact ContDiffAt.sum (fun i _ => ContDiffAt.sum (fun j _ =>
    ((h i j).comp p k.contDiff.contDiffAt).smul contDiffAt_const))

end Atlas

end TruthMines.Results.NullFaceAttachment
