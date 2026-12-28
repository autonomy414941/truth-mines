module

public import TruthMines.Results.VacuumHarmonicContinuation.CurrentDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison and linearity of slice integrals -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {t R Λ : ℝ}
  {F : Current} {f k : V → ℝ}
theorem onBall.add (hf : onBall t f) (hk : onBall t k) :
    onBall t (fun p => f p + k p) := ContinuousOn.add hf hk

theorem onBall.sub (hf : onBall t f) (hk : onBall t k) :
    onBall t (fun p => f p - k p) := ContinuousOn.sub hf hk

theorem onBall.mul (hf : onBall t f) (hk : onBall t k) :
    onBall t (fun p => f p * k p) := ContinuousOn.mul hf hk

theorem onBall.pow (hf : onBall t f) (n : ℕ) :
    onBall t (fun p => f p ^ n) := ContinuousOn.pow hf n

theorem onBall.cmul (hf : onBall t f) (c : ℝ) :
    onBall t (fun p => c * f p) := continuousOn_const.mul hf

theorem onBall.int (hf : onBall t f) :
    Integrable (fun x => f (point t x)) (volume.restrict (ball t)) :=
  ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) hf

theorem cut_add (hf : onBall t f) (hk : onBall t k) :
    cut t (fun p => f p + k p) = cut t f + cut t k :=
  integral_add hf.int hk.int

theorem cut_sub (hf : onBall t f) (hk : onBall t k) :
    cut t (fun p => f p - k p) = cut t f - cut t k :=
  integral_sub hf.int hk.int

theorem cut_mul (t c : ℝ) (f : V → ℝ) : cut t (fun p => c*f p) = c * cut t f :=
  integral_const_mul _ _

theorem cut_eq (hd : ∀ x ∈ ball t, f (point t x) = k (point t x)) :
    cut t f = cut t k :=
  setIntegral_congr_fun measurableSet_closedBall hd

theorem cut_pos (hd : ∀ x ∈ ball t, 0 ≤ f (point t x)) : 0 ≤ cut t f :=
  setIntegral_nonneg measurableSet_closedBall hd

theorem cut_mono (hf : onBall t f) (hk : onBall t k)
    (hd : ∀ x ∈ ball t, f (point t x) ≤ k (point t x)) :
    cut t f ≤ cut t k := setIntegral_mono_on hf.int hk.int measurableSet_closedBall hd

theorem onCut.balance (hf : onCut t F) (b : Patch g U R Λ) (ht : t ∈ times R) :
    HasDerivAt (fun s => cut s (densitize g F 0))
      (cut t (Ddiv g F) - boundary (densitize g F) t) t := by
  have he := moving_cut (G := densitize g F) ht.2
    fun x hx => (hf x hx).current b.geo (b.mem (point_outer ht hx))
  rwa [cut_eq (k := Ddiv g F) (fun _ hx => hf.identity b ht hx)] at he

theorem onCut.spatial (hf : onCut t F) (b : Patch g U R Λ) (ht : t ∈ times R)
    (h0 : ∀ q, F q 0 = 0) (hn : ∀ om, F (rim t om) = 0) :
    cut t (Ddiv g F) = 0 := by
  have hx (om : Sphere) : rimTerm (densitize g F) t om = 0 := by
    simp [rimTerm,densitize,vector,hn]
  have hh (s : ℝ) : cut s (densitize g F 0) = 0 := by
    simp [cut,cut_densitize,h0]
  have he := hf.balance b ht
  simp only [boundary,hx,integral_zero,mul_zero,sub_zero,hh] at he
  exact he.unique (hasDerivAt_const _ _)

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
