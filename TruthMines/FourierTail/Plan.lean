module

public import TruthMines.FourierTail.Carriers

/-!
# Prescribed cumulative probabilities and simultaneous stochastic optimality
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

open CriticalFourierDisk.Examples FourierTransport.Sharp SlicingSharpness

variable {d : ℕ} {a b k : ℝ} {M : Budget a b}
  {t g : ℕ → ℝ} {c : ℕ → Space d} {L v : ℕ → ℝ}

/-- The probability off the prescribed grid of distances can only lie at zero.
The very same coupling minimizes every distance tail. -/
structure Realizes (γ : Measure (Space d × Space d)) (k : ℝ) (t g : ℕ → ℝ) : Prop where
  grid : ∀ᵐ z ∂γ, dist z.1 z.2 = 0 ∨ ∃ i, dist z.1 z.2 = k * t i
  exact : ∀ i, distTail γ (k * t i) = g i
  least : Least γ

namespace Cells

variable (C : Cells c L) (A : Admissible M d t g) (T : Grid t)
  (V : ∀ i, Match d (v i))
include C A T

theorem realization (hk : 0 < k) (h : ∀ i, L i * v i = k * t i) :
    ∃ γ : Measure (Space d × Space d), IsProbabilityMeasure γ ∧
      γ.fst = family c L g (fun i => (V i).U.l) ∧
      γ.snd = family c L g (fun i => (V i).U.r) ∧ Realizes γ k t g := by
  let J := fun i => (V i).joint (c i) (L i)
  have he (i : ℕ) : ∀ᵐ z ∂J i, dist z.1 z.2 = k * t i := by
    rw [← h i]
    exact (V i).step _ _ (C.pos i)
  have hl : (mix g J).fst = family c L g (fun i => (V i).U.l) := by
    rw [Measure.fst,mix_map _ _ measurable_fst rfl]
    exact congrArg (mix g) (funext fun i => (V i).fst _ _)
  have hr : (mix g J).snd = family c L g (fun i => (V i).U.r) := by
    rw [Measure.snd,mix_map _ _ measurable_snd rfl]
    exact congrArg (mix g) (funext fun i => (V i).snd _ _)
  refine ⟨mix g J,A.mix_prob J,hl,hr,?_,A.tails J T hk he,?_⟩
  · refine mix_ae J (Or.inl (dist_self _)) (fun i => ?_)
    filter_upwards [he i] with z hz using Or.inr ⟨i,hz⟩
  apply nearest (Y := target c L (fun i => (V i).U.r))
  · rw [hr]
    exact C.full _
  refine mix_ae J (fun y _ => ?_) (C.joint_nearest V)
  change dist (0:Space d) 0 ≤ dist 0 y
  rw [dist_self]
  exact dist_nonneg

end Cells

end TruthMines.FourierTail
