module

public import TruthMines.Results.VacuumCumulativeContinuation.MagneticRate
import Mathlib.Tactic.Ring

/-! # An exact spatial divergence for the fourth power of magnetic curvature -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

variable {g : Sym2Field4} {U : Set V} {p : V}

def magError (g : Sym2Field4) (p : V) :=
  (∑ i : J, pushAt g p 0 i * magFlux (magneticPart g p) (spatialShape g p) i) +
  ∑ i : J, varyMag (magneticPart g p) (spatialShape g p) (magSlope g p i.succ)
    (shapeTilt (pushAt g p i.succ) (shape g p)) i

theorem separate_curl (B K : A3) (X Y Z : J → A3)
    (hz : ∀ i j, Z (i+2) (i+1) j - Z (i+1) (i+2) j = B i j) :
    ∑ i, varyMag B K (X i) (Z i + Y i) i =
      mag2 B ^ 2 + ∑ i, varyMag B K (X i) (Y i) i := by
  have e (i : J) : varyMag B K (X i) (Z i + Y i) i =
      mag2 B * comm B (Z i) i + varyMag B K (X i) (Y i) i := by
    unfold varyMag
    rw [comm_add']
    ring
  simp_rw [e,Finset.sum_add_distrib,← Finset.mul_sum,curl_contract B Z hz,pow_two]

theorem Region.mag_divergence (h : Region g U) (hp : p ∈ U) :
    divergence g (vector g (magVector g)) p =
      mag2 (magneticPart g p) ^ 2 + magError g p := by
  rw [h.div_components hp (fun i => (h.mag_regular hp i).differentiableAt one_ne_zero)]
  change ∑ a, diagonalPart g p (magVector g) a = _
  rw [Fin.sum_univ_succ,h.mag_time hp]
  simp_rw [h.mag_space hp]
  rw [separate_curl (magneticPart g p) (spatialShape g p)
    (fun i => magSlope g p i.succ) (fun i => shapeTilt (pushAt g p i.succ) (shape g p))
    (fun i => shapeD g p i.succ) (h.magnetic hp), magError]
  ring

theorem mag_tangent (g : Sym2Field4) (q : V) :
    vector g (magVector g) q 0 = 0 := by
  have he (i : J) : adapted g q i.succ 0 = 0 :=
    (congrFun (initLorentzFrame4_spatialIdx4 g q i) 0).trans (spatialEmbed4_zero _)
  unfold vector
  rw [Fin.sum_univ_succ]
  simp [magVector,he]

theorem Region.mag_density (h : Region g U) (hp : p ∈ U) :
    ∑ i : J, pderivE4 i.succ
      (fun q => Real.sqrt (- (g q).det) * vector g (magVector g) q i.succ) p =
      Real.sqrt (- (g p).det) * (mag2 (magneticPart g p) ^ 2 + magError g p) := by
  have hs := h.div_density hp (F := magVector g)
    (fun b q hq => (h.mag_regular hq b).contDiffWithinAt)
  rw [h.mag_divergence hp,Fin.sum_univ_succ] at hs
  simpa only [mag_tangent,mul_zero,pderivE4_const,zero_add] using hs

end TruthMines.Results.VacuumCumulativeContinuation
