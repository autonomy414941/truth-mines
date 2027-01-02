/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerEscapingGeometry
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic

/-! # Countable actual disk families in the two reflected strips

Each genuine center gets a positive disk radius determined by its
distance from the two angular ends; the four-times enlarged disk
still lies in the same strip. Mathlib's indexed countable subcover
and compact finite-subcover theorem supply the required covers.
No convergence or analytic estimate is assumed. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Topology
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def nativeCornerStrip (l u:ℝ):Set E₂:={z|l<z 1∧z 1<u}

theorem nativeCornerStrip_open (l u:ℝ):IsOpen (nativeCornerStrip l u):=
  isOpen_Ioo.preimage (EuclideanSpace.proj (1:Fin 2)).continuous

def nativeCornerDiskRadius (l u:ℝ)(z:E₂):ℝ:=
  min ((z 1-l)/8) ((u-z 1)/8)

theorem nativeCornerDiskRadius_pos {l u:ℝ}{z:E₂}(hz:z∈nativeCornerStrip l u):
    0<nativeCornerDiskRadius l u z:=
  lt_min (by linarith [hz.1]) (by linarith [hz.2])

theorem nativeCornerDiskRadius_margin {l u:ℝ}{z:E₂}(hz:z∈nativeCornerStrip l u):
    l<z 1-4*nativeCornerDiskRadius l u z∧z 1+4*nativeCornerDiskRadius l u z<u:=by
  have hL:nativeCornerDiskRadius l u z≤(z 1-l)/8:=min_le_left _ _
  have hU:nativeCornerDiskRadius l u z≤(u-z 1)/8:=min_le_right _ _
  exact ⟨by linarith [hz.1],by linarith [hz.2]⟩

structure NativeCornerStripDiskCover (l u:ℝ) where
  center : ℕ→E₂
  radius : ℕ→ℝ
  positive : ∀n,0<radius n
  lowerMargin : ∀n,l<center n 1-4*radius n
  upperMargin : ∀n,center n 1+4*radius n<u
  cover : nativeCornerStrip l u⊆⋃n,ball (center n) (radius n)

theorem NativeCornerStripDiskCover.closedBall_four_subset {l u:ℝ}
    (D:NativeCornerStripDiskCover l u)(n:ℕ):
    closedBall (D.center n) (4*D.radius n)⊆nativeCornerStrip l u:=by
  intro z hz
  have hnorm:‖z-D.center n‖≤4*D.radius n:=by
    simpa only [mem_closedBall,dist_eq_norm] using hz
  have h1:|z 1-D.center n 1|≤4*D.radius n:=by
    simpa only [PiLp.sub_apply] using
      (microscopic_coordinate_abs_le (z-D.center n) 1).trans hnorm
  obtain ⟨hL,hU⟩:=abs_le.mp h1
  exact ⟨by linarith [D.lowerMargin n],by linarith [D.upperMargin n]⟩

theorem exists_nativeCornerStripDiskCover {l u:ℝ}(hlu:l<u):
    Nonempty (NativeCornerStripDiskCover l u):=by
  let D:=nativeCornerStrip l u
  have hp:microscopicEuclidean (0,(l+u)/2)∈D:=by
    change l<(l+u)/2∧(l+u)/2<u
    exact ⟨by linarith,by linarith⟩
  let : Nonempty D:=⟨⟨_,hp⟩⟩
  let r:D→ℝ:=fun z=>nativeCornerDiskRadius l u z
  let U:D→Set E₂:=fun z=>ball (z:E₂) (r z)
  have hc:D⊆⋃z:D,U z:=by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (nativeCornerDiskRadius_pos hz)⟩
  obtain ⟨seq,hseq⟩:=(HereditarilyLindelofSpace.isLindelof D).indexed_countable_subcover
    U (fun _=>isOpen_ball) hc
  refine ⟨⟨fun n=>(seq n:E₂),fun n=>r (seq n),fun n=>nativeCornerDiskRadius_pos (seq n).2,
    fun n=>(nativeCornerDiskRadius_margin (seq n).2).1,
    fun n=>(nativeCornerDiskRadius_margin (seq n).2).2,hseq⟩⟩

theorem NativeCornerStripDiskCover.finite_subcover {l u:ℝ}
    (D:NativeCornerStripDiskCover l u){K:Set E₂}(hK:IsCompact K)(hKD:K⊆nativeCornerStrip l u):
    ∃s:Finset ℕ,K⊆⋃n∈s,ball (D.center n) (D.radius n):=
  hK.elim_finite_subcover (fun n=>ball (D.center n) (D.radius n))
    (fun _=>isOpen_ball) (hKD.trans D.cover)

theorem exists_nativeCorner_two_strip_covers :
    Nonempty (NativeCornerStripDiskCover (-(5*Real.pi/12)) (5*Real.pi/12)×
      NativeCornerStripDiskCover (Real.pi/12) (11*Real.pi/12)):=by
  obtain ⟨A⟩:=exists_nativeCornerStripDiskCover
    (show -(5*Real.pi/12)<5*Real.pi/12 by linarith [Real.pi_pos])
  obtain ⟨H⟩:=exists_nativeCornerStripDiskCover
    (show Real.pi/12<11*Real.pi/12 by linarith [Real.pi_pos])
  exact ⟨A,H⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
