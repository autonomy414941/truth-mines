/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisQSource
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAwayAxisSigmaUpper
import Mathlib.Tactic

/-! # Uniform physical Q source on the closed away-axis band

The already verified axial floor and conformal factor bound control
the actual nonnegative negative Laplacian in physical coordinates.
The regular open-horizon extension is justified by a sequence in the
interior with unchanged angular coordinate. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Function MeasureTheory
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- The actual physical logarithmic Q source is uniformly nonnegative
and bounded on the closed band, all the way to both regular horizons.
The constant depends only on the fixed class data and the band. -/
theorem fixedSpin_awayAxis_physical_Q_source_bounds {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀ z:E₂,z 0∈Icc 0 (S.μ*Real.pi)→z 1∈Icc δ (Real.pi-δ)→
      0≤ -Δ (physicalCoord S T 2) z ∧ -Δ (physicalCoord S T 2) z≤C := by
  obtain ⟨m,hm,hM⟩:=fixedSpin_awayAxis_X_floor (A:=A) hΛ hJ hδ hδ'
  obtain ⟨L,hL,hA⟩:=fixedSpin_awayAxis_sigma_bounds (A:=A) hΛ hJ hδ hδ'
  let C:ℝ:=(16/m+Λ)*Real.exp (2*L)
  have hC:0≤C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro S T hS hT hLe hRi z hz0 hz1
  let q:=physicalCoord S T 2
  have hInt (w:E₂)(hw0:w 0∈Ioo 0 (S.μ*Real.pi))(hw1:w 1∈Icc δ (Real.pi-δ)):
      0≤ -Δ q w ∧ -Δ q w≤C:=by
    have hy:w 1∈Ioo (0:ℝ) Real.pi:=⟨hδ.trans_le hw1.1,by linarith [hw1.2]⟩
    have hw:w∈interiorDomain2 S:=by
      change euclideanPlane w∈Ioo 0 (S.μ*Real.pi)×ˢIoo 0 Real.pi
      exact ⟨hw0,hy⟩
    have hp:physicalTargetPoint S w∈Icc 0 Real.pi×ˢIcc δ (Real.pi-δ):=
      ⟨Ioo_subset_Icc_self (physicalTargetPoint_mem_exterior S hw).1,hw1⟩
    have H:=physicalQ_laplacian_bound S T (by rwa [hT]) hw hm
      (hM S T hS hT hLe hRi _ hp)
    have hUp:physicalTargetScalar S S.a w≤L:=(abs_le.mp (hA S T hS hT hLe hRi _ hp)).2
    refine ⟨H.1,H.2.trans ?_⟩
    rw [hS]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (show 0≤16/m+Λ by positivity)
  have hy:z 1∈Ioo (0:ℝ) Real.pi:=⟨hδ.trans_le hz1.1,by linarith [hz1.2]⟩
  have hs:ContDiffAt ℝ ∞ q z:=(nativePhysicalPQ_smoothAt S T hy).2
  have hc0:ContinuousAt (Δ q) z:=by
    have H:ContinuousAt (iteratedFDeriv ℝ 2 q) z:=
      (hs.iteratedFDeriv_right (m:=∞) (i:=2) (by simp)).continuousAt
    have E (i:Fin 2):ContinuousAt (fun w=>iteratedFDeriv ℝ 2 q w
        ![EuclideanSpace.basisFun (Fin 2) ℝ i,EuclideanSpace.basisFun (Fin 2) ℝ i]) z:=
      (ContinuousMultilinearMap.apply ℝ (fun _:Fin 2=>E₂) ℝ
        ![EuclideanSpace.basisFun (Fin 2) ℝ i,EuclideanSpace.basisFun (Fin 2) ℝ i]).continuous.continuousAt.comp H
    rw [show Δ q=fun w=>∑i:Fin 2,iteratedFDeriv ℝ 2 q w
      ![EuclideanSpace.basisFun (Fin 2) ℝ i,EuclideanSpace.basisFun (Fin 2) ℝ i] from
      funext fun w=>congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis q
        (EuclideanSpace.basisFun (Fin 2) ℝ)) w]
    simpa only [Fin.sum_univ_two,Pi.add_def] using (E 0).add (E 1)
  have hc:ContinuousAt (fun w=> -Δ q w) z:=by
    rw [show (fun w=> -Δ q w)= -(Δ q) from funext fun _=>rfl]
    exact hc0.neg
  let W:=S.μ*Real.pi
  have hW:0<W:=mul_pos S.μ_pos Real.pi_pos
  let e:ℕ→ℝ:=fun n=>1/((n:ℝ)+2)
  have he (n:ℕ):0<e n:=by dsimp [e]; positivity
  have he1(n:ℕ):e n<1:=by
    dsimp [e]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have helim:Tendsto e atTop (𝓝 0):=by
    have H:= (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
    convert H using 1
    funext n
    simp [e,Nat.cast_add]
    ring
  let w:ℕ→E₂:=fun n=>z+(e n*(W/2-z 0))•stdBasis 0
  have hwcoord(n:ℕ):(w n) 0=(1-e n)*z 0+e n*(W/2) ∧ (w n) 1=z 1:=by
    constructor <;> simp [w,stdBasis]
    ring
  have hIntSeq(n:ℕ):(w n) 0∈Ioo 0 W:=by
    rw [(hwcoord n).1]
    have h1:0<1-e n:=sub_pos.mpr (he1 n)
    have h2:0<e n:=he n
    have h3:0≤z 0:=hz0.1
    have h4:z 0≤W:=hz0.2
    constructor
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1.le h3) (mul_pos h2 (half_pos hW))
    · have G:=mul_le_mul_of_nonneg_left h4 h1.le
      nlinarith [mul_pos h2 hW]
  have hwlim:Tendsto w atTop (𝓝 z):=by
    have H:Tendsto (fun n=>e n*(W/2-z 0)) atTop (𝓝 (0:ℝ)):=by
      simpa only [zero_mul] using helim.mul tendsto_const_nhds
    have H':Tendsto (fun n=> (e n*(W/2-z 0))•stdBasis 0) atTop (𝓝 (0:E₂)):=by
      have Hs:Tendsto (fun _ : ℕ=> (stdBasis 0:E₂)) atTop (𝓝 (stdBasis 0:E₂)):=tendsto_const_nhds
      simpa only [zero_smul] using H.smul Hs
    simpa only [add_zero] using tendsto_const_nhds.add H'
  have hB(n:ℕ):0≤ -Δ q (w n) ∧ -Δ q (w n)≤C:=
    hInt (w n) (hIntSeq n) (by rwa [(hwcoord n).2])
  have hlim:=hc.tendsto.comp hwlim
  exact ⟨ge_of_tendsto' hlim (fun n=>(hB n).1),le_of_tendsto' hlim (fun n=>(hB n).2)⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
