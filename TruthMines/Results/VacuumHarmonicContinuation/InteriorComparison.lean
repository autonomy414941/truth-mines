module

public import TruthMines.Results.VacuumHarmonicContinuation.CutAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Slice estimates with divergence terms that vanish after integration -/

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
abbrev openBall (t : ℝ) := Metric.ball (0 : Vec3) (2*(-t))

theorem cut_inside (hf : onBall t f) (hk : onBall t k)
    (h : ∀ x ∈ openBall t, f (point t x) ≤ k (point t x)) :
    cut t f ≤ cut t k := by
  have he : (openBall t : Set Vec3) =ᵐ[volume] ball t := ball_ae_eq_closedBall_vec3 _
  unfold cut
  rw [← setIntegral_congr_set he,← setIntegral_congr_set he]
  exact setIntegral_mono_on (IntegrableOn.mono_set hf.int Metric.ball_subset_closedBall)
    (IntegrableOn.mono_set hk.int Metric.ball_subset_closedBall) measurableSet_ball h

structure Cancels (t : ℝ) (d : V → ℝ) : Prop where
  cont : onBall t d
  eq : cut t d = 0

variable {D B : V → ℝ}

theorem Cancels.from_current (hf : onCut t F) (b : Patch g U R Λ) (ht : t ∈ times R)
    (h0 : ∀ q, F q 0 = 0) (hn : ∀ om, F (rim t om) = 0) : Cancels t (Ddiv g F) :=
  ⟨hf.cont b ht,hf.spatial b ht h0 hn⟩

theorem Cancels.sub (hd : Cancels t D) (hb : Cancels t B) :
    Cancels t (fun p => D p - B p) :=
  ⟨hd.cont.sub hb.cont,by rw [cut_sub hd.cont hb.cont,hd.eq,hb.eq,sub_zero]⟩

theorem Cancels.cmul (hd : Cancels t D) (c : ℝ) : Cancels t (fun p => c*D p) :=
  ⟨hd.cont.cmul c,by rw [cut_mul,hd.eq,mul_zero]⟩

theorem Cancels.drop (hd : Cancels t D) (hf : onBall t f) (hk : onBall t k)
    (he : ∀ x ∈ openBall t, f (point t x) ≤ D (point t x) + k (point t x)) :
    cut t f ≤ cut t k := by
  have h := cut_inside hf (hd.cont.add hk) he
  rwa [cut_add hd.cont hk,hd.eq,zero_add] at h

theorem onBall.reg {w : V → ℝ} (hw : ∀ x ∈ ball t, ContDiffAt ℝ 1 w (point t x)) :
    onBall t w := fun _ hx =>
  ((hw _ hx).continuousAt.comp (continuous_mkSpacetimePt4_slice t).continuousAt).continuousWithinAt

theorem cancel_weight (b : Patch g U R Λ) (ht : t ∈ times R)
    (hf : onCut t F) (h0 : ∀ q, F q 0 = 0)
    (hk : ∀ x ∈ ball t, ContDiffAt ℝ 1 k (point t x)) (hn : ∀ om, k (rim t om) = 0) :
    Cancels t (Ddiv g (attach k F)) :=
  Cancels.from_current (fun x hx => (hf x hx).attach (hk x hx)) b ht
    (fun q => by simp [attach,h0]) (fun om => by ext; simp [attach,hn])

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
