module

public import TruthMines.Results.VacuumCurvatureContinuation.RadialFrame
public import TruthMines.Results.VacuumCurvatureContinuation.FlowExtension

/-! # Parallel transport and its radial geodesic -/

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
namespace Radial

abbrev State := V × End
abbrev Parcel := ℝ × V
abbrev Cart := State × Col
def initial (u : V) : State := (orig u,1)
def run (E : Tetrad) (z : Cart) := push E z.1.1 (z.1.2 z.2)
def spray (g : Tensor) (E : Tetrad) (z : Cart) : State :=
  (run E z,-(gauge g E z.1.1 (run E z)).comp z.1.2)

def regular (g : Tensor) (E : Tetrad) := {p : V |
  ContDiffAt ℝ ∞ (legs E) p ∧ ContDiffAt ℝ ∞ (gauge g E) p}

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V} {z : Cart}

theorem smooth_spray (hz : z.1.1 ∈ regular g E) :
    ContDiffAt ℝ ∞ (spray g E) z := by
  have hp : ContDiffAt ℝ ∞ (fun y : Cart => y.1.1) z :=
    contDiffAt_fst.fst
  have hv : ContDiffAt ℝ ∞ (run E) z :=
    vec.contDiff.contDiffAt.comp _ ((hz.1.comp (f := fun y : Cart => y.1.1) z hp).clm_apply
      (contDiffAt_fst.snd.clm_apply contDiffAt_snd))
  exact hv.prodMk (((hz.2.comp (f := fun y : Cart => y.1.1) z hp).clm_apply hv).clm_comp contDiffAt_fst.snd).neg

theorem neighborhood (h : Data g E R Λ) :
    ∃ U, IsOpen U ∧ cone R ⊆ U ∧ U ⊆ regular g E := by
  let U := h.domain ∩ h.frame.domain
  refine ⟨U,h.reg.domain.inter h.frame.opens,fun _ hp => ⟨h.sub hp,h.frame.covers hp⟩,?_⟩
  intro p hp
  have ha (a i : Idx) := (h.frame.smooth a i).contDiffAt (h.frame.opens.mem_nhds hp.2)
  have hb (i j : Idx) := (h.reg.smooth i j).contDiffAt (h.reg.domain.mem_nhds hp.1)
  have hl : ContDiffAt ℝ ∞ (legs E) p := smooth_columns ha
  have hd : ContDiffAt ℝ ∞ (project g E) p := by
    refine smooth_columns (B := fun q i a => sgn a * ((g q).mulVec (E q a)) i) ?_
    intro i a
    exact contDiffAt_const.mul (ContDiffAt.sum (s := Finset.univ) fun j _ =>
      (hb i j).mul (ha a j))
  have hs : ContDiffAt ℝ ∞ (symbol g) p := by
    apply smooth_directions
    intro μ
    apply smooth_columns
    exact fun j i => (Coordinate.smooth_christoffel d h.reg.domain h.reg.smooth
      (fun _ hq => (isUnit_det_of_lorentzian h.reg.vacuum.lorentzian hq).ne_zero) i μ j).contDiffAt
      (h.reg.domain.mem_nhds hp.1)
  refine ⟨hl,smooth_directions (B := fun q μ => (project g E q).comp
    (fderiv ℝ (legs E) q (d μ) + (symbol g q (d μ)).comp (legs E q))) ?_⟩
  intro μ
  exact hd.clm_comp (((hl.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).add
    ((hs.clm_apply contDiffAt_const).clm_comp hl))

/-- A smooth family agreeing with the radial equations on an open set. -/
structure Family (g : Tensor) (E : Tetrad) where
  D : Set Cart
  opens : IsOpen D
  reg : ∀ z ∈ D, z.1.1 ∈ regular g E
  Z : Parcel → State
  smooth : ContDiff ℝ ∞ Z
  start : ∀ u, Z (0,u) = initial u
  rate : ∀ s u, (Z (s,u),shot u) ∈ D →
    HasDerivAt (fun r => Z (r,u)) (spray g E (Z (s,u),shot u)) s

def box (R b : ℝ) : Set Cart :=
  (strip R b ×ˢ Metric.closedBall 1 1) ×ˢ Metric.closedBall 0 1

theorem family (h : Data g E R Λ) {b : ℝ} (hb : b < 0) :
    ∃ f : Family g E, box R b ⊆ f.D := by
  obtain ⟨U,ho,hs,hr⟩ := neighborhood h
  let W := {z : Cart | z.1.1 ∈ U}
  have hw : IsOpen W := ho.preimage (continuous_fst.fst)
  have hc : IsCompact (box R b) := ((strip_compact R hb).prod
    (isCompact_closedBall _ _)).prod (isCompact_closedBall _ _)
  obtain ⟨S,φ,hS,hK,hsub,hφ,h0,h1⟩ := compact_flow hc hw
    (fun _ hz => hs hz.1.1.1) (F := spray g E)
    (fun _ hz => (smooth_spray (hr hz)).contDiffWithinAt)
  let Z : Parcel → State := fun r => φ (r.1,initial r.2,shot r.2)
  have hz : ContDiff ℝ ∞ Z := by
    unfold Z initial
    fun_prop
  exact ⟨⟨S,hS,fun _ hq => hr (hsub hq),Z,hz,fun _ => h0 _,fun s u => h1 s _⟩,hK⟩

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
