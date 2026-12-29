module

public import TruthMines.Results.VacuumHarmonicContinuation.MovingCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Densitization and regularity on an individual time slice -/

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
def SmoothAt (F : Current) (p : V) := ∀ a, ContDiffAt ℝ 1 (fun q => F q a) p

def onBall (t : ℝ) (f : V → ℝ) := ContinuousOn (fun x => f (point t x)) (ball t)

def onCut (t : ℝ) (F : Current) := ∀ x ∈ ball t, SmoothAt F (point t x)

theorem SmoothAt.from_step {D : Direction} (hd : VecStep g p 0 F D) : SmoothAt F p :=
  fun i => (hd i).regular

theorem SmoothAt.attach (hf : SmoothAt F p) (hk : ContDiffAt ℝ 1 k p) :
    SmoothAt (attach k F) p := fun i => hk.mul (hf i)

theorem density_smooth (h : Region g U) :
    ContDiffOn ℝ 1 (density g) U :=
  ((contDiffOn_det4 (fun i j => (h.smooth i j).of_le (by simp))).neg).sqrt
    (fun q hq => ne_of_gt (neg_pos.mpr (h.vacuum.lorentzian.det_neg q hq)))

theorem SmoothAt.current (hf : SmoothAt F p) (h : Region g U) (hp : p ∈ U) :
    Regular (densitize g F) p := by
  have hm := h.domain.mem_nhds hp
  exact fun d => ((density_smooth h).contDiffAt hm).mul (ContDiffAt.sum fun b _ =>
    (((h.axes b d).contDiffAt hm).of_le (by simp)).mul (hf b))

theorem SmoothAt.identity (hf : SmoothAt F p) (h : Region g U) (hp : p ∈ U) :
    flatDiv (densitize g F) p = density g p * divergence g (vector g F) p := by
  have hx (d : Idx) : DifferentiableAt ℝ (fun q => vector g F q d) p :=
    (ContDiffAt.sum (s := Finset.univ) fun b _ =>
      (((h.axes b d).contDiffAt (h.domain.mem_nhds hp)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).mul
        (hf b)).differentiableAt one_ne_zero
  exact pderiv_sqrt_neg_det_mul_vec_eq_covDiv4 h.domain
    (fun i j => (h.smooth i j).of_le (by simp)) h.vacuum.lorentzian hp hx

theorem flat_cont {G : Idx → V → ℝ} (hg : Regular G p) : ContinuousAt (flatDiv G) p :=
  by
    have hd (i : Idx) : ContinuousAt (pderivE4 i (G i)) p :=
      ((hg i).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    unfold flatDiv
    simp only [Fin.sum_univ_four]
    exact (((hd 0).add (hd 1)).add (hd 2)).add (hd 3)

theorem cut_densitize (g : Sym2Field4) (F : Current) (p : V) :
    densitize g F 0 p = density g p * ((admLapse4 g p)⁻¹ * F p 0) := by
  change density g p * inChart g p (F p) 0 = _
  rw [inChart_time]

theorem onBall.of_cont (hf : ContinuousOn f U) (hs : ∀ x ∈ ball t, point t x ∈ U) :
    onBall t f := hf.comp (continuous_mkSpacetimePt4_slice t).continuousOn hs

theorem Patch.on_ball (b : Patch g U R Λ) (ht : t ∈ times R) (hf : ContinuousOn f U) :
    onBall t f := onBall.of_cont hf fun _ hx => b.mem (point_outer ht hx)

def Ddiv (g : Sym2Field4) (F : Current) (p : V) :=
  density g p * divergence g (vector g F) p

theorem onCut.identity (hf : onCut t F) (b : Patch g U R Λ) (ht : t ∈ times R)
    {x : Vec3} (hx : x ∈ ball t) :
    flatDiv (densitize g F) (point t x) = Ddiv g F (point t x) :=
  (hf _ hx).identity b.geo (b.mem (point_outer ht hx))

theorem onCut.cont (hf : onCut t F) (b : Patch g U R Λ) (ht : t ∈ times R) :
    onBall t (Ddiv g F) := by
  apply ContinuousOn.congr (f := fun x => flatDiv (densitize g F) (point t x))
  · exact fun x hx => ((flat_cont ((hf x hx).current b.geo (b.mem (point_outer ht hx)))).comp
      (continuous_mkSpacetimePt4_slice t).continuousAt).continuousWithinAt
  exact fun _ hx => (hf.identity b ht hx).symm

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
