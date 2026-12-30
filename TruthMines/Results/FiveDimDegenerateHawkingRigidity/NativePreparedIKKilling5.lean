/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePreparedIKFlatEnergy5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing IKFive TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKTransportExpr5

variable {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}

private lemma nativeFrameTensor_zero_of_zero5 {n : ℕ}
    {F : Matrix (Fin 5) (Fin 5) ℝ} (hF : F.det≠0)
    {T : IKTensor5 n} (h : frameTensor F T=0) : T=0 := by
  have he := congrArg (frameTensor F⁻¹) h
  rw [←frameTensor_mul5,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF)] at he
  have h1 : frameTensor (1:Matrix (Fin 5) (Fin 5) ℝ) T=T := by
    unfold frameTensor mixedPull
    have hi : (1:Matrix (Fin 5) (Fin 5) ℝ)⁻¹=1 := by
      simpa only [Matrix.one_mul] using Matrix.mul_nonsing_inv (1:Matrix (Fin 5) (Fin 5) ℝ) (by simp)
    rw [hi,lowerPull_one,vectorPush_one]
  rw [h1] at he
  exact he.trans (by funext k i; simp [frameTensor,mixedPull,vectorPush,lowerPull])

/-- Vanishing of the prepared Hilbert field energy entails literal
vanishing of the mixed deformation tensor in the stationary chart,
not merely vanishing of a contracted curvature scalar. -/
theorem nativePrepared_B_zero5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    {X : Vec4} (hx : X∈nativeSignedShell4 S)
    (hE : nativePreparedFieldEnergy4 P X=0) :
    ∀ i j,ikDeformB5 (stationaryChartMetric5 Ω₁ Ω₂ g) (torusLinGen5 Ω₁ Ω₂) P.aux
      (embed4_5 0 X) i j=0 := by
  let G := stationaryChartMetric5 Ω₁ Ω₂ g
  let Z := torusLinGen5 Ω₁ Ω₂
  let x := embed4_5 0 X
  let F := nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x
  let T : IKTensor5 1 := fun k i=>ikDeformB5 G Z P.aux x k (i 0)
  have hB : nativePreparedYFrame4 P .B X=0 := by
    apply norm_eq_zero.mp
    unfold nativePreparedFieldEnergy4 nativePreparedYEnergy4 at hE
    nlinarith [sq_nonneg ‖nativePreparedWFrame4 P X‖,sq_nonneg ‖nativePreparedYFrame4 P .B X‖,
      sq_nonneg ‖nativePreparedYFrame4 P .Bd X‖,sq_nonneg ‖nativePreparedYFrame4 P .P X‖,
      sq_nonneg ‖nativePreparedYFrame4 P .dB X‖,sq_nonneg ‖nativePreparedYFrame4 P .dBd X‖,
      sq_nonneg ‖nativePreparedYFrame4 P .dP X‖]
  have hT : nativePreparedYCoordinate5 P .B x=T := by
    funext k i
    simp [nativePreparedYCoordinate5,scaleIKTransportData5,ikTransportFieldWeight5,
      IKTransportEquation5.tag,nativeIKTransportData5,T,G,Z]
  have hp : packNativeTensor5 (frameTensor F T)=0 := by
    rw [←hT]
    exact hB
  have h0 : frameTensor F T=0 := by
    funext k i
    have h := congrArg (fun v : NativeTensorFibre5 1=>v (k,i)) hp
    simpa only [packNativeTensor_apply5,PiLp.zero_apply,Pi.zero_apply] using h
  have hF := nativeStationaryBoost_det_ne5 D (nativeSignedShell_embed_nonzero5 S g hx)
  have hT0 := nativeFrameTensor_zero_of_zero5 hF h0
  intro i j
  exact congrFun (congrFun hT0 i) ![j]

/-- From the time-zero field vanishing, obtain the true torus Killing
equation on the whole stationary signed collar and on its horizon.
The horizon case uses the already proved all-order jets. -/
theorem nativePrepared_stationary_killing5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂)
    {r : ℝ}
    (hE : ∀ X∈nativeSignedShell4 S,|S.r_fn X|<r→nativePreparedFieldEnergy4 P X=0) :
    IsKillingField5 (torusLinGen5 Ω₁ Ω₂) (stationaryChartMetric5 Ω₁ Ω₂ g) (S.subcollarSet5 r) := by
  intro x hx i j
  by_cases hr : S.r_fn (proj4 x)=0
  · have h := (P.pi_flat i j).2 x ⟨hx.1,hr⟩ []
    exact h
  · let X := proj4 x
    let y := embed4_5 0 X
    have hy : y∈S.collarDomain5 := embedSection_maps S hx.1
    have hB0 := nativePrepared_B_zero5 D P ⟨hx.1,hr⟩ (hE X ⟨hx.1,hr⟩ hx.2)
    have hex : y+x 0 • basisVec5 0=x := by
      ext k; fin_cases k <;> simp [y,X,embed4_5,mkVec5,proj4,mkVec4,basisVec5,EuclideanSpace.single]
    have hBi := (stationaryIK_tensors_time_invariant5 P (x 0) y hy).1
    rw [hex] at hBi
    have hB (k l : Fin 5) :
        ikDeformB5 (stationaryChartMetric5 Ω₁ Ω₂ g) (torusLinGen5 Ω₁ Ω₂) P.aux x k l=0 :=
      (hBi k l).trans (hB0 k l)
    have hskew (k l : Fin 5) : P.aux x k l+P.aux x l k=0 := by rw [P.aux_skew x k l,add_neg_cancel]
    have h := lieDerivMetric5_eq_symm_ikDeformB5 (Z:=torusLinGen5 Ω₁ Ω₂) S.isOpen_collarDomain5
      (fun z hz=>(P.vacuum.lorentzian z hz).isSymm) (fun z hz=>(P.vacuum.lorentzian z hz).det_neg.ne)
      hx.1 hskew
    rw [h.1 i j]
    simp [hB]

/-- Pullback of a bilinear form by an invertible Jacobian is faithful. -/
lemma nativeCongruence_zero5 {J M : Matrix (Fin 5) (Fin 5) ℝ}
    (hJ : J.det≠0) (h : J.transpose*M*J=0) : M=0 := by
  have ht : J.transpose.det≠0 := by simpa only [Matrix.det_transpose] using hJ
  calc
    M= (J.transpose)⁻¹*(J.transpose*M*J)*J⁻¹ := by
      calc
        _ = ((J.transpose)⁻¹*J.transpose)*M*(J*J⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ),
            Matrix.one_mul,Matrix.mul_one]
        _ = _ := by noncomm_ring
    _=0 := by rw [h,Matrix.mul_zero,Matrix.zero_mul]

/-- Return from the co-rotating chart to the adapted metric. The
stationary Killing field then separates into the null generator
and the true torus generator. -/
theorem nativePrepared_adapted_killing5
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (P : NativePreparedIK5 S g Ω₁ Ω₂) {r : ℝ}
    (hE : ∀ X∈nativeSignedShell4 S,|S.r_fn X|<r→nativePreparedFieldEnergy4 P X=0) :
    IsKillingField5 horizonNullGen5 g (S.subcollarSet5 r) := by
  let Z := torusLinGen5 Ω₁ Ω₂
  let Φ := stationaryChart5 Ω₁ Ω₂
  let Ψ := stationaryChartInverse5 Ω₁ Ω₂
  have hstat := nativePrepared_stationary_killing5 D P hE
  intro y hy i j
  let x := Ψ y
  have hx : x∈S.collarDomain5 := stationaryChartInverse5_maps S Ω₁ Ω₂ hy.1
  have hxy : Φ x=y := stationaryChart5_right_inverse Ω₁ Ω₂ y
  have hxr : S.r_fn (proj4 x)=S.r_fn (proj4 y) := by
    have h := stationaryChart5_radius S Ω₁ Ω₂ hx
    change S.r_fn (proj4 (Φ x))=S.r_fn (proj4 x) at h
    rw [hxy] at h
    exact h.symm
  have hxR : x∈S.subcollarSet5 r := ⟨hx,by rw [hxr];exact hy.2⟩
  have h0 : lieDerivMetric5 Z (stationaryChartMetric5 Ω₁ Ω₂ g) x=0 := by ext k l;exact hstat x hxR k l
  rw [lieDerivMetric5_stationaryChart D.vacuum Ω₁ Ω₂ Ω₁ Ω₂ hx] at h0
  let H : Sym2Field5 := fun z=>lieDerivMetric5 Z g z
  have hJ0 : (jacobianMat5 Φ x).transpose*H (Φ x)*jacobianMat5 Φ x=0 := h0
  rw [hxy] at hJ0
  have hz : H y=0 := nativeCongruence_zero5 (stationaryChartJac_det_ne5 D hx) hJ0
  have ht := D.killing_T y hy.1 i j
  rw [lieDerivMetric5_stationaryGen5_split] at ht
  have hz' : lieDerivMetric5 Z g y i j=0 := congrFun (congrFun hz i) j
  rw [hz',add_zero] at ht
  rw [lieDerivMetric5_horizonNullGen5_eq]
  exact ht

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
