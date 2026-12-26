module

public import TruthMines.Results.LiftComposition.Deficit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The price of making one observable independent of a full column. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.LiftComposition

open Finset TruthMines.Core TruthMines.Core.InformationTheory
open scoped Classical InnerProductSpace

variable {Ω Γ Δ X Y U T I J : Type} [Fintype Ω] [Fintype Γ] [Fintype Δ]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype T] [Fintype I] [Fintype J]

variable (p : Law Ω) (g : Ω → Γ) (a : Ω → U)

omit [Fintype Γ] in
private theorem cell_survives {y : Γ} (hy : 0 < p.cell g y)
    (u : U) (hu : 0 < ((given p g y).observe a).w u) : 0 < (p.observe a).w u := by
  obtain ⟨w, hw,rfl⟩ := (given p g y).on_cell a hu
  exact p.cell_pos a (given_support p g hy hw).1

omit [Fintype Γ] in
/-- The conditional mean is compared with a fresh draw of the small
observable from its original marginal. -/
private theorem single (f : U → Γ → ℝ) (δ M : ℝ) (hf : ∀ u y, |f u y| ≤ M)
    (y : Γ) (hy : 0 < p.cell g y) :
    δ * (p.mean (fun w => f (a w) y) - (given p g y).mean (fun w => f (a w) (g w))) +
      (given p g y).info a ≤
    (given p g y).mean (fun w => -Real.log (p.cell a (a w))) + (δ*M)^2 := by
  have h := move_distribution ((given p g y).observe a) (p.observe a) δ M
    (fun u => f u y) (cell_survives p g a hy) (fun u => hf u y)
  rw [Law.entropy,Law.mean_observe,Law.mean_observe,Law.mean_observe,Law.mean_observe] at h
  have he : (given p g y).mean (fun w => f (a w) (g w)) =
      (given p g y).mean (fun w => f (a w) y) :=
    Law.congr _ fun w hw => by rw [(given_support p g hy hw).2]
  rw [he]
  exact h

theorem price (f : U → Γ → ℝ) (δ M : ℝ) (hf : ∀ u y, |f u y| ≤ M) :
    δ * (p.mean (fun w => p.mean fun z => f (a w) (g z)) -
      p.mean (fun w => f (a w) (g w))) +
    (p.observe g).mean (fun y => (given p g y).info a) ≤ p.info a + (δ*M)^2 := by
  have h := (p.observe g).mono (single p g a f δ M hf)
  rw [Law.add, Law.mul, Law.sub, tower,Law.add,tower,Law.const,
    Law.mean_observe p g (fun y => p.mean (fun w => f (a w) y))] at h
  rw [exchange_mean p p (fun w z => f (a w) (g z))]
  exact h

variable (μ : Law T) (x : Ω → X) (read : T → X → U)

def reserve (p : Law Ω) (μ : Law T) (x : Ω → X) (read : T → X → U) : ℝ :=
  μ.mean fun t => p.info fun w => read t (x w)

omit [Fintype X]

theorem reserve_nn : 0 ≤ reserve p μ x read :=
  μ.mean_nonneg fun _ => info_nn p _

theorem reserve_le [Nonempty U] : reserve p μ x read ≤ Real.log (Fintype.card U) :=
  μ.mean_le fun _ _ => info_le p _

theorem price_mix (f : T → U → Γ → ℝ) (δ M : ℝ) (hf : ∀ t u y, |f t u y| ≤ M) :
    δ * (p.mean (fun w => p.mean fun z => μ.mean fun t => f t (read t (x w)) (g z)) -
      p.mean (fun w => μ.mean fun t => f t (read t (x w)) (g w))) +
    (p.observe g).mean (fun y => reserve (given p g y) μ x read) ≤
      reserve p μ x read + (δ*M)^2 := by
  have h := μ.mono fun t _ => price p g (fun w => read t (x w)) (f t) δ M (hf t)
  rw [Law.add, Law.mul, Law.sub, Law.add, Law.const] at h
  unfold reserve
  simp_rw [exchange_mean p μ,exchange_mean (p.observe g) μ]
  exact h

end TruthMines.Results.LiftComposition
