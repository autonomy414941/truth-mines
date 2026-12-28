/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryBoostFlat5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKTransportBOnly5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryIKTensorInvariant5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeReferenceLinearSourceBounds5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TensorPull5 IKFive IKTransportExpr5

abbrev nativePreparedIKChart5 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (_P : StationaryIKPreparation5 S (stationaryChartMetric5 Ω₁ Ω₂ g) Ω₁ Ω₂) := stationaryChartMetric5 Ω₁ Ω₂ g

def nativePreparedW5 {S : CompactT2HorizonShell3} {G : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (P : StationaryIKPreparation5 S G Ω₁ Ω₂) : Vec5→IKTensor5 3 :=
  ikTensorField13_5 (ikModifiedCurvature5 G (torusLinGen5 Ω₁ Ω₂) P.aux)

def nativePreparedYCoordinate5 {n : ℕ}
    {S : CompactT2HorizonShell3} {G : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (P : StationaryIKPreparation5 S G Ω₁ Ω₂) (q : IKTransportEquation5 n) (x : Vec5) : IKTensor5 n :=
  scaleIKTransportData5 (S.r_fn (proj4 x)) (nativeIKTransportData5 G (torusLinGen5 Ω₁ Ω₂) S.radialDir5 P.aux x) q.tag

def nativePreparedWFrame4 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (P : StationaryIKPreparation5 S (stationaryChartMetric5 Ω₁ Ω₂ g) Ω₁ Ω₂) (X : Vec4) : NativeTensorFibre5 3 :=
  packNativeTensor5 (frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ (embed4_5 0 X)) (nativePreparedW5 P (embed4_5 0 X)))

def nativePreparedYFrame4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (P : StationaryIKPreparation5 S (stationaryChartMetric5 Ω₁ Ω₂ g) Ω₁ Ω₂) (q : IKTransportEquation5 n)
    (X : Vec4) : NativeTensorFibre5 n :=
  packNativeTensor5 (frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ (embed4_5 0 X)) (nativePreparedYCoordinate5 P q (embed4_5 0 X)))

lemma nativePreparedW_flat5 {S : CompactT2HorizonShell3} {G : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (P : StationaryIKPreparation5 S G Ω₁ Ω₂) (k : Fin 5) (i : Fin 3→Fin 5) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun x=>nativePreparedW5 P x k i) :=
  P.tensors_flat.2.2.2 k (i 0) (i 1) (i 2)

lemma nativePreparedW_time_invariant5 {S : CompactT2HorizonShell3} {G : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (P : StationaryIKPreparation5 S G Ω₁ Ω₂) :
    ∀ s : ℝ,∀ x∈S.collarDomain5,nativePreparedW5 P (x+s • basisVec5 0)=nativePreparedW5 P x := by
  intro s x hx
  funext k i
  exact (stationaryIK_tensors_time_invariant5 P s x hx).2.2.2 k (i 0) (i 1) (i 2)

theorem nativePreparedYCoordinate_flat5 {n : ℕ}
    {S : CompactT2HorizonShell3} {G : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (P : StationaryIKPreparation5 S G Ω₁ Ω₂) (q : IKTransportEquation5 n) (k : Fin 5) (i : Fin n→Fin 5) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 (fun x=>nativePreparedYCoordinate5 P q x k i) := by
  let U:=S.collarDomain5
  let H:=S.horizonSet5
  have hU:=S.isOpen_collarDomain5
  have hHU : H⊆U:=fun _ hx=>hx.1
  have hr : ContDiffOn ℝ ∞ (fun x=>S.r_fn (proj4 x)) U:=S.smooth_r.comp contDiff_proj4.contDiffOn fun _ hx=>hx
  have hΓ:=IKFive.contDiffOn_christoffel5 hU P.vacuum.smooth (fun x hx=>(P.vacuum.lorentzian x hx).det_neg.ne)
  have hB:=P.tensors_flat.1
  have hBd:=P.tensors_flat.2.1
  have hP:=P.tensors_flat.2.2.1
  cases q
  · change AmbientFlat5 U H (fun x=>(S.r_fn (proj4 x))^0*ikDeformB5 G (torusLinGen5 Ω₁ Ω₂) P.aux x k (i 0))
    simpa only [pow_zero,one_mul] using hB k (i 0)
  · change AmbientFlat5 U H (fun x=>(S.r_fn (proj4 x))^1*ikDeformBdot5 G (torusLinGen5 Ω₁ Ω₂) S.radialDir5 P.aux x k (i 0))
    simpa only [pow_one] using (hBd k (i 0)).mul_left hU hHU hr
  · change AmbientFlat5 U H (fun x=>(S.r_fn (proj4 x))^0*ikCurlP5 G (torusLinGen5 Ω₁ Ω₂) P.aux x k (i 0) (i 1))
    simpa only [pow_zero,one_mul] using hP k (i 0) (i 1)
  · change AmbientFlat5 U H (fun x=>(S.r_fn (proj4 x))^0*covDeriv11_5 G (ikDeformB5 G (torusLinGen5 Ω₁ Ω₂) P.aux) x (i 0) k (i 1))
    simpa only [pow_zero,one_mul] using IKFive.flat_covDeriv11_5 hU hHU hΓ hB (i 0) k (i 1)
  · change AmbientFlat5 U H (fun x=>(S.r_fn (proj4 x))^1*covDeriv11_5 G (ikDeformBdot5 G (torusLinGen5 Ω₁ Ω₂) S.radialDir5 P.aux) x (i 0) k (i 1))
    simpa only [pow_one] using (IKFive.flat_covDeriv11_5 hU hHU hΓ hBd (i 0) k (i 1)).mul_left hU hHU hr
  · change AmbientFlat5 U H (fun x=>(S.r_fn (proj4 x))^0*covDeriv12_5 G (ikCurlP5 G (torusLinGen5 Ω₁ Ω₂) P.aux) x (i 0) k (i 1) (i 2))
    simpa only [pow_zero,one_mul] using IKFive.flat_covDeriv12_5 hU hHU hΓ hP (i 0) k (i 1) (i 2)

lemma nativePreparedWFrame_smooth4
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : StationaryIKPreparation5 S (stationaryChartMetric5 Ω₁ Ω₂ g) Ω₁ Ω₂) :
    ContDiffOn ℝ ∞ (nativePreparedWFrame4 P) (nativeSignedShell4 S) :=
  (nativePackedTensor_smooth5 (frameTensor_smooth5 (nativeStationaryBoost_smooth5 D)
    (fun _ hy=>nativeStationaryBoost_det_ne5 D hy) (fun k i=>(nativePreparedW_flat5 P k i).1.mono fun _ hx=>hx.1))).comp
      embedSection_smooth.contDiffOn (fun _ hx=>nativeSignedShell_embed_nonzero5 S g hx)

lemma nativePreparedYFrame_smooth4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : StationaryIKPreparation5 S (stationaryChartMetric5 Ω₁ Ω₂ g) Ω₁ Ω₂)
    (q : IKTransportEquation5 n) :
    ContDiffOn ℝ ∞ (nativePreparedYFrame4 P q) (nativeSignedShell4 S) :=
  (nativePackedTensor_smooth5 (frameTensor_smooth5 (nativeStationaryBoost_smooth5 D)
    (fun _ hy=>nativeStationaryBoost_det_ne5 D hy) (fun k i=>(nativePreparedYCoordinate_flat5 P q k i).1.mono fun _ hx=>hx.1))).comp
      embedSection_smooth.contDiffOn (fun _ hx=>nativeSignedShell_embed_nonzero5 S g hx)

lemma nativePreparedY_euler_eq4 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : StationaryIKPreparation5 S (stationaryChartMetric5 Ω₁ Ω₂ g) Ω₁ Ω₂)
    (q : IKTransportEquation5 n) {X : Vec4} (hx : X∈nativeSignedShell4 S) :
    nativeEulerDerivative4 S (nativePreparedYFrame4 P q) X=
      packNativeTensor5 (nativeIKOrdinaryDerivative5 q (stationaryChartMetric5 Ω₁ Ω₂ g)
        (torusLinGen5 Ω₁ Ω₂) S.radialDir5 P.aux (nativeStationaryBoostFrame5 S g Ω₁ Ω₂)
        (fun x=>S.r_fn (proj4 x)) (embed4_5 0 X)) := by
  let G:=stationaryChartMetric5 Ω₁ Ω₂ g
  let F:=nativeStationaryBoostFrame5 S g Ω₁ Ω₂
  let t:=fun x=>frameTensor (F x) (nativePreparedYCoordinate5 P q x)
  let x:=embed4_5 0 X
  have ht:=frameTensor_smooth5 (nativeStationaryBoost_smooth5 D) (fun _ hy=>nativeStationaryBoost_det_ne5 D hy)
    (fun k i=>(nativePreparedYCoordinate_flat5 P q k i).1.mono fun _ hx=>hx.1)
  have hu:=nativePreparedYFrame_smooth4 D P q
  ext p
  change fderiv ℝ (nativePreparedYFrame4 P q) X (nativeEulerRadial4 S X) p=_
  rw [nativeTensorFibre_fderiv_apply5 ((hu.contDiffAt ((nativeSignedShell_open4 S).mem_nhds hx)).differentiableAt (by simp))]
  change fderiv ℝ (fun y=>t (embed4_5 0 y) p.1 p.2) X (nativeEulerRadial4 S X)=_
  rw [nativeReferenceSlice_fderiv5 (((ht p.1 p.2).contDiffAt ((nativeNonzeroCalibratedDomain_open5 D).mem_nhds
    (nativeSignedShell_embed_nonzero5 S g hx))).differentiableAt (by simp))]
  change (∑ j : Fin 4,nativeEulerRadial4 S X j*pderiv5 j.succ (fun y=>t y p.1 p.2) x)=_
  unfold nativeIKOrdinaryDerivative5 nativeIKRadialRate5
  change _=S.r_fn (proj4 x)*(∑ j : Fin 5,S.radialDir5 x j*pderiv5 j (fun y=>t y p.1 p.2) x)
  rw [Fin.sum_univ_succ (f:=fun j : Fin 5=>S.radialDir5 x j*pderiv5 j (fun y=>t y p.1 p.2) x),show S.radialDir5 x 0=0 from rfl,zero_mul,zero_add,show proj4 x=X from proj4_embed4_5 _ _]
  simp only [nativeEulerRadial4,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _=>?_
  have he : S.radialDir5 x j.succ=S.gradR4 X j:=by unfold CompactT2HorizonShell3.radialDir5; rw [proj4_embed4_5]; fin_cases j <;> rfl
  rw [he]
  ring

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

