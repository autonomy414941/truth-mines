module

public import TruthMines.Results.VacuumCurvatureContinuation.Current

/-! # First derivatives of the current on a finite strip -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Energy

variable {g : Tensor} {E : Tetrad} {u : V → Col} {R Λ z : ℝ} {p : V}

theorem inverse_regular (h : Data g E R Λ) (hp : p ∈ cone R) (i j : Idx) :
    ContDiffAt ℝ 1 (fun q => (g q)⁻¹ i j) p :=
  ((Coordinate.smooth_inv h.reg.smooth
    (fun _ hq => (h.reg.vacuum.lorentzian.det_neg _ hq).ne) i j).contDiffAt
    (h.reg.domain.mem_nhds (h.sub hp))).of_le (by simp)

theorem stress_regular (h : Data g E R Λ) (hp : p ∈ cone R) (f : Fit g E p u z)
    (i j : Idx) (n : ℕ) (A B : GenTensorField4 (n+2))
    (ha : ∀ I, ContDiffAt ℝ 1 (fun q => A q I) p)
    (hb : ∀ I, ContDiffAt ℝ 1 (fun q => B q I) p) :
    ContDiffAt ℝ 1 (fun q => rankedMaxwellStress4 g q (u q) (A q) (B q) i j) p := by
  have hv := inverse_regular h hp
  have hu := contDiffAt_pi.mp f.smooth
  induction n with
  | zero =>
    unfold rankedMaxwellStress4 maxwellStress4
    refine (contDiffAt_const.mul (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      ContDiffAt.sum fun k _ => ((hv i a).mul (hv b k)).mul
        (((ha ![a,b]).mul (hb ![j,k])).add ((hb ![a,b]).mul (ha ![j,k]))))).sub ?_
    exact contDiffAt_const.mul (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      ContDiffAt.sum fun s _ => ContDiffAt.sum fun k _ =>
        (((hv a s).mul (hv b k)).mul (ha ![a,b])).mul (hb ![s,k]))
  | succ n ih =>
    have hm (a b : Idx) : ContDiffAt ℝ 1 (fun q => unitObserverInv4 g q (u q) a b) p :=
      (hv a b).add ((contDiffAt_const.mul (hu a)).mul (hu b))
    unfold rankedMaxwellStress4
    refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => (hm a b).mul ?_
    exact ih (fun q J => A q (Fin.cons a J)) (fun q J => B q (Fin.cons b J))
      (fun J => ha (Fin.cons a J)) (fun J => hb (Fin.cons b J))

theorem current_regular (h : Data g E R Λ) (hp : p ∈ cone R) (f : Fit g E p u z)
    (j : ℕ) (i : Idx) : ContDiffAt ℝ 1 (current g u j i) p := by
  have hd : ContDiffAt ℝ 1 (density g) p :=
    (((Coordinate.smooth_det h.reg.smooth).contDiffAt
      (h.reg.domain.mem_nhds (h.sub hp))).neg.sqrt
      (neg_pos.mpr (h.reg.vacuum.lorentzian.det_neg p (h.sub hp))).ne').of_le (by simp)
  have ha (I) : ContDiffAt ℝ 1 (fun q => iteratedCovRiemannGen4 g j q I) p :=
    (h.reg.reg j 1 I).contDiffAt (h.reg.domain.mem_nhds (h.sub hp))
  unfold current rankedCurvCurrent4 rankedMaxwellCurrent4
  exact hd.mul (ContDiffAt.sum fun a _ => (contDiffAt_pi.mp f.smooth a).mul
    (stress_regular h hp f i a (j+2) _ _ ha ha)).neg

end Energy

end TruthMines.Results.VacuumCurvatureContinuation
