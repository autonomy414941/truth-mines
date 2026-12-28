module

public import TruthMines.Results.VacuumCurvatureContinuation.Localized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Continuity of the largest local mean on positive scales -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
namespace Average

variable {P : Type*} [MetricSpace P] {K : Set P}

theorem max_cont {F : P → Space → ℝ}
    (hF : ContinuousOn (Function.uncurry F) (K ×ˢ ball)) :
    ContinuousOn (fun p => sSup (F p '' ball)) K := by
  let g := fun p : K => fun x : ball => F p x
  have hg : Continuous (Function.uncurry g) := by
    apply hF.comp_continuous (f := fun w : K × ball => ((w.1:P),(w.2:Space)))
      (by fun_prop) (fun w => ⟨w.1.property,w.2.property⟩)
  have : CompactSpace (↥ball) := isCompact_iff_compactSpace.mp ball_compact
  have he (p : K) : F p '' ball = g p '' univ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,mem_univ _,rfl⟩
    rintro ⟨x,_,rfl⟩
    exact ⟨x,x.property,rfl⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (isCompact_univ.continuous_sSup (f := g) hg).congr ?_
  intro p
  exact congrArg sSup (he p).symm

theorem peak_cont {F : P → Space → ℝ} {r : P → ℝ} (hk : IsCompact K)
    (hF : ContinuousOn (Function.uncurry F) (K ×ˢ ball))
    (hr : ContinuousOn r K) (hp : ∀ p ∈ K, 0 < r p) :
    ContinuousOn (fun p => peakRms (F p) (r p)) K := by
  apply max_cont (F := fun p => rms (F p) (r p))
  have hs : ContinuousOn (fun q : P × Space => r q.1) (K ×ˢ ball) :=
    hr.comp continuousOn_fst fun _ h => h.1
  refine (continuousOn_setIntegral_closedBall (hk.prod ball_compact) 0 1
    (F := fun q => (cutoff (r q.1.1) q.1.2 q.2 * F q.1.1 q.2)^2) ?_).sqrt.div
    (hs.pow 3).sqrt (fun x hx => (Real.sqrt_pos.mpr (pow_pos (hp _ hx.1) 3)).ne')
  apply ContinuousOn.pow
  have hc : ContinuousOn (fun q : (P × Space) × Space => F q.1.1 q.2) ((K ×ˢ ball) ×ˢ ball) :=
    hF.comp (f := fun q : (P × Space) × Space => (q.1.1,q.2)) (by fun_prop)
      (fun _ h => ⟨h.1.1,h.2⟩)
  refine ContinuousOn.mul ?_ hc
  unfold cutoff
  have hr' : ContinuousOn (fun q : (P × Space) × Space => r q.1.1) ((K ×ˢ ball) ×ˢ ball) :=
    hs.comp continuousOn_fst fun _ h => h.1
  have hn (q : (P × Space) × Space) (hq : q ∈ (K ×ˢ ball) ×ˢ ball) :
      r q.1.1 ≠ 0 := (hp _ hq.1.1).ne'
  have hn' : ContinuousOn (fun q : (P × Space) × Space => ‖q.2-q.1.2‖)
      ((K ×ˢ ball) ×ˢ ball) := by fun_prop
  exact (continuousOn_const (c := (0:ℝ))).sup ((continuousOn_const (c := (1:ℝ))).inf
    ((continuousOn_const (c := (2:ℝ))).sub (hn'.div hr' hn)))

end Average

end TruthMines.Results.VacuumCurvatureContinuation
