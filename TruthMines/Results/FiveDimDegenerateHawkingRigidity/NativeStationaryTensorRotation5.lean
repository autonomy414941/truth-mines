/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryBoostFrame5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeMovingTensorWave5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePhysicalDensity5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryDivergence5
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor IKFive

lemma frameTensor_mul5 {n : ℕ} (A B : Matrix (Fin 5) (Fin 5) ℝ)
    (T : Fin 5→(Fin n→Fin 5)→ℝ) :
    frameTensor (A*B) T=frameTensor B (frameTensor A T) := by
  unfold frameTensor mixedPull
  rw [Matrix.mul_inv_rev,vectorPush_matrix_mul,lowerPull_matrix_mul,
    vectorPush_lowerPull_comm A⁻¹ B]

lemma rotT2Matrix5_det_ne5 (a b : ℝ) : (rotT2Matrix5 a b).det≠0 := by
  have h:=rotT2Matrix5_abs_det5 a b
  exact abs_ne_zero.mp (by rw [h]; exact one_ne_zero)

lemma rotT2Matrix5_inverse5 (a b : ℝ) : (rotT2Matrix5 a b)⁻¹=rotT2Matrix5 (-a) (-b) := by
  have h : rotT2Matrix5 a b*rotT2Matrix5 (-a) (-b)=1 := by
    rw [←rotT2Matrix5_add,add_neg_cancel,add_neg_cancel,rotT2Matrix5_zero]
  have hI:=congrArg (fun M=>(rotT2Matrix5 a b)⁻¹*M) h
  rw [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (rotT2Matrix5_det_ne5 a b)),
    Matrix.one_mul,Matrix.mul_one] at hI
  exact hI.symm

lemma stationaryChartJac_translate5 (Ω₁ Ω₂ s : ℝ) (x : Vec5) :
    jacobianMat5 (stationaryChart5 Ω₁ Ω₂) (x+s • basisVec5 0)=
      rotT2Matrix5 (s*Ω₁) (s*Ω₂)*jacobianMat5 (stationaryChart5 Ω₁ Ω₂) x := by
  let F:=stationaryChart5 Ω₁ Ω₂
  let V:=stationaryFlow5 Ω₁ Ω₂ s
  have ht : (fun z=>F (z+s • basisVec5 0))=V∘F := funext fun z=>stationaryChart5_translation Ω₁ Ω₂ s z
  have h1 := jacobianMat5_comp_translate (U:=univ) isOpen_univ (s • basisVec5 0)
    (F:=F) (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn (mem_univ (x+s • basisVec5 0))
  rw [ht] at h1
  have hV : ContDiffOn ℝ ∞ V univ :=
    ((stationaryFlow5_joint_smooth Ω₁ Ω₂).comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  rw [←h1,jacobianMat5_comp (F₁:=F) (F₂:=V) (U:=univ) (V:=univ) isOpen_univ isOpen_univ
    (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn (mapsTo_univ _ _) hV (mem_univ x)]
  unfold V F
  rw [jacobianMat5_stationaryFlow5_eq,jacobianMat5_rotT2_5_eq_matrix,mul_comm Ω₁ s,mul_comm Ω₂ s]

/-- The genuine stationary-coordinate boost rotates in its frame
indices under ordinary time translation. The tensor components in
this boost must not be treated as time independent scalar functions. -/
lemma nativeStationaryBoost_translate5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (s : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    nativeStationaryBoostFrame5 S g Ω₁ Ω₂ (x+s • basisVec5 0)=
      nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x*(rotT2Matrix5 (s*Ω₁) (s*Ω₂))⁻¹ := by
  let F:=stationaryChart5 Ω₁ Ω₂
  let V:=stationaryFlow5 Ω₁ Ω₂ s
  let R:=rotT2Matrix5 (s*Ω₁) (s*Ω₂)
  let J:=jacobianMat5 F x
  let B:=nativeBoostFrameMatrix5 S g
  have hy:=stationaryChart5_maps S Ω₁ Ω₂ hx
  have hB := nativeBoost_stationary_matrix5 D s hy
  dsimp only at hB
  rw [jacobianMat5_stationaryFlow5_eq,jacobianMat5_rotT2_5_eq_matrix,mul_comm Ω₁ s,mul_comm Ω₂ s] at hB
  change B (V (F x))*R=R*B (F x) at hB
  have hR:=rotT2Matrix5_det_ne5 (s*Ω₁) (s*Ω₂)
  have hB' := congrArg (fun M=>M*R⁻¹) hB
  rw [Matrix.mul_assoc (B (V (F x))),Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR),Matrix.mul_one] at hB'
  unfold nativeStationaryBoostFrame5
  rw [stationaryChartJac_translate5,stationaryChart5_translation]
  change (R*J)⁻¹*B (V (F x))=(J⁻¹*B (F x))*R⁻¹
  rw [hB',Matrix.mul_inv_rev]
  calc
    _ = J⁻¹*(R⁻¹*R)*B (F x)*R⁻¹ := by noncomm_ring
    _ = _ := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hR),Matrix.mul_one]

/-- Exact finite-dimensional torus action on a native mixed tensor:
the upper slot rotates with the forward matrix and all lower slots
rotate with its inverse. -/
def nativeTensorRotation5 {n : ℕ} (a b : ℝ) (T : Fin 5→(Fin n→Fin 5)→ℝ) :
    Fin 5→(Fin n→Fin 5)→ℝ :=
  vectorPush (fun i j=>rotT2Matrix5 a b i j)
    (lowerPull (fun i j=>rotT2Matrix5 (-a) (-b) i j) T)

lemma nativeTensorRotation_frame5 {n : ℕ} (a b : ℝ) (T : Fin 5→(Fin n→Fin 5)→ℝ) :
    nativeTensorRotation5 a b T=frameTensor ((rotT2Matrix5 a b)⁻¹) T := by
  unfold nativeTensorRotation5 frameTensor mixedPull
  rw [rotT2Matrix5_inverse5,rotT2Matrix5_inverse5,neg_neg,neg_neg]

lemma nativeStationaryBoostedTensor_translate5 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hT : ∀ s : ℝ,∀ x∈S.collarDomain5,T (x+s • basisVec5 0)=T x)
    (s : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ (x+s • basisVec5 0)) (T (x+s • basisVec5 0))=
      nativeTensorRotation5 (s*Ω₁) (s*Ω₂) (frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x) (T x)) := by
  rw [nativeStationaryBoost_translate5 D s hx,hT s x hx,frameTensor_mul5,nativeTensorRotation_frame5]

def nativeRotationGenerator5 (a b : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
    !![0, 0, 0, 0, 0;
       0, 0, -a, 0, 0;
       0, a, 0, 0, 0;
       0, 0, 0, 0, -b;
       0, 0, 0, b, 0]

lemma nativeRotationGenerator_entry5 (a b : ℝ) (x : Vec5) (i j : Fin 5) :
    pderiv5 j (fun z=>nativeTorusVector5 a b z i) x=nativeRotationGenerator5 a b i j :=
  congrFun (congrFun (pderiv5_torusLinComb_eq a b x) i) j

lemma nativeRotationGenerator_skew5 (a b : ℝ) :
    (nativeRotationGenerator5 a b).transpose= -nativeRotationGenerator5 a b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nativeRotationGenerator5]

lemma nativeRotationGenerator_neg5 (a b : ℝ) :
    nativeRotationGenerator5 (-a) (-b)= -nativeRotationGenerator5 a b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [nativeRotationGenerator5]

lemma nativeRotationEntry_hasDeriv5 (a b : ℝ) (i j : Fin 5) :
    HasDerivAt (fun s=>rotT2Matrix5 (s*a) (s*b) i j) (nativeRotationGenerator5 a b i j) 0 := by
  have h:=hasDerivAt_jacobian_rotT2_5_zero a b (0:Vec5) i j
  simp_rw [jacobianMat5_rotT2_5_eq_matrix,mul_comm a,mul_comm b] at h
  rw [←nativeRotationGenerator_entry5 a b 0 i j]
  exact h

lemma nativeRotationEntry_inv_hasDeriv5 (a b : ℝ) (i j : Fin 5) :
    HasDerivAt (fun s=>rotT2Matrix5 (-(s*a)) (-(s*b)) i j) (-nativeRotationGenerator5 a b i j) 0 := by
  simpa only [mul_neg,nativeRotationGenerator_neg5,Matrix.neg_apply] using nativeRotationEntry_hasDeriv5 (-a) (-b) i j

lemma rotationLowerSlot_derivative5 {n : ℕ} (a b : ℝ) (T : Fin 5→(Fin n→Fin 5)→ℝ)
    (k : Fin 5) (i : Fin n→Fin 5) :
    HasDerivAt (fun s=>lowerPull (fun j l=>rotT2Matrix5 (-(s*a)) (-(s*b)) j l) T k i)
      (-(∑ t : Fin n,∑ j : Fin 5,nativeRotationGenerator5 a b j (i t)*T k (Function.update i t j))) 0 := by
  let J:=fun s : ℝ=>fun j l=>rotT2Matrix5 (-(s*a)) (-(s*b)) j l
  let K:=nativeRotationGenerator5 a b
  let e:=fun _ : Fin 5=>(1:ℝ)
  have hJ (j l : Fin 5) : DifferentiableAt ℝ (fun s=>J s j l) 0 := (nativeRotationEntry_inv_hasDeriv5 a b j l).differentiableAt
  have h0 : J 0=fun j l=>(1:Matrix (Fin 5) (Fin 5) ℝ) j l := by
    simp [J,rotT2Matrix5_zero]
  have hd (j l : Fin 5) : Coordinate.partialAlong e 0 (fun s=>J s j l) 0=-K j l := by
    unfold Coordinate.partialAlong e
    rw [fderiv_apply_one_eq_deriv]
    exact (nativeRotationEntry_inv_hasDeriv5 a b j l).deriv
  have hh := partialAlong_lowerPull e (T:=fun _ : ℝ=>T) hJ (fun _ _=>differentiableAt_const _) 0 k i
  rw [h0] at hh
  simp only [hd,Coordinate.partialAlong_const,mul_zero,Finset.sum_const_zero,zero_add] at hh
  have hD (t : Fin n) :
      (∑ j : Fin n→Fin 5,omitWeight (fun j l=>(1:Matrix (Fin 5) (Fin 5) ℝ) j l) i j t*(-K (j t) (i t))*T k j)=
        -(∑ j : Fin 5,K j (i t)*T k (Function.update i t j)) := by
    let I : Fin 5→Fin 5→ℝ := fun j l=>(1:Matrix (Fin 5) (Fin 5) ℝ) j l
    have he:=lowerWeight_slot_source I i (T k) (fun j l=>K j l) t
    have hL (j : Fin n→Fin 5) : (∑ s : Fin 5,omitWeight I i j t*I (j t) s*K s (i t)*T k j)=
        omitWeight I i j t*K (j t) (i t)*T k j := by
      have hJ (s : Fin 5) : I (j t) s=if j t=s then 1 else 0 := Matrix.one_apply
      simp_rw [hJ,mul_ite,ite_mul,mul_one,mul_zero,zero_mul]
      simp
    have hR (s : Fin 5) : (∑ j,lowerWeight I (Function.update i t s) j*T k j)=T k (Function.update i t s) := by
      exact congrFun (congrFun (lowerPull_one T) k) _
    simp_rw [hL,hR] at he
    change (∑ j,omitWeight I i j t*(-K (j t) (i t))*T k j)=_
    calc
      _ = -(∑ j,omitWeight I i j t*K (j t) (i t)*T k j) := by
        rw [←Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _=>by ring
      _ = _ := congrArg Neg.neg he
  simp_rw [hD,Finset.sum_neg_distrib] at hh
  have hdiff : DifferentiableAt ℝ (fun s=>lowerPull (J s) T k i) 0 := by
    unfold lowerPull lowerWeight
    exact DifferentiableAt.fun_sum fun j _=> (DifferentiableAt.fun_finsetProd fun t _=>hJ (j t) (i t)).mul (differentiableAt_const _)
  have h := hdiff.hasDerivAt
  change HasDerivAt (fun s=>lowerPull (J s) T k i) _ 0 at h
  unfold Coordinate.partialAlong e at hh
  rw [fderiv_apply_one_eq_deriv] at hh
  rw [←hh]
  exact h

/-- Infinitesimal generator of the genuine mixed tensor action,
obtained by differentiating the actual torus rotations. -/
lemma nativeTensorRotation_hasDeriv5 {n : ℕ} (a b : ℝ) (T : Fin 5→(Fin n→Fin 5)→ℝ)
    (k : Fin 5) (i : Fin n→Fin 5) :
    HasDerivAt (fun s=>nativeTensorRotation5 (s*a) (s*b) T k i)
      (frameSlotAction5 (nativeRotationGenerator5 a b) T k i) 0 := by
  have h:=HasDerivAt.fun_sum (u:=(Finset.univ : Finset (Fin 5))) (fun r (_ : r∈Finset.univ)=>
    (nativeRotationEntry_hasDeriv5 a b k r).fun_mul (rotationLowerSlot_derivative5 a b T r i))
  change HasDerivAt (fun s=>nativeTensorRotation5 (s*a) (s*b) T k i) _ 0 at h
  convert h using 1
  unfold frameSlotAction5
  simp only [zero_mul,neg_zero,rotT2Matrix5_zero,lowerPull_one]
  simp only [Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

lemma nativeStationaryBoostedTensor_timeDerivative5 {n : ℕ}
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {T : Vec5→Fin 5→(Fin n→Fin 5)→ℝ}
    (hT : ∀ k i,ContDiffOn ℝ ∞ (fun z=>T z k i) S.collarDomain5)
    (hTi : ∀ s : ℝ,∀ x∈S.collarDomain5,T (x+s • basisVec5 0)=T x)
    {x : Vec5} (hx : x∈nativeNonzeroCalibratedDomain5 S g) (k : Fin 5) (i : Fin n→Fin 5) :
    let t:=fun z=>frameTensor (nativeStationaryBoostFrame5 S g Ω₁ Ω₂ z) (T z)
    pderiv5 0 (fun z=>t z k i) x=frameSlotAction5 (nativeRotationGenerator5 Ω₁ Ω₂) (t x) k i := by
  intro t
  have ht := frameTensor_smooth5 (nativeStationaryBoost_smooth5 D)
    (fun z hz=>nativeStationaryBoost_det_ne5 D hz) (fun k i=>(hT k i).mono fun _ hz=>hz.1) k i
  have hdiff := ((ht.contDiffAt ((nativeNonzeroCalibratedDomain_open5 D).mem_nhds hx)).differentiableAt (by simp))
  have hp : HasDerivAt (fun s : ℝ=>x+s • basisVec5 0) (basisVec5 0) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (basisVec5 0)).const_add x)
  have hF : HasFDerivAt (fun z=>t z k i) (fderiv ℝ (fun z=>t z k i) x) (x+(0:ℝ) • basisVec5 0) := by
    simpa only [zero_smul,add_zero] using hdiff.hasFDerivAt
  have h := hF.comp_hasDerivAt 0 hp
  change HasDerivAt (fun s : ℝ=>t (x+s • basisVec5 0) k i) (pderiv5 0 (fun z=>t z k i) x) 0 at h
  have he : (fun s : ℝ=>t (x+s • basisVec5 0) k i)=fun s=>nativeTensorRotation5 (s*Ω₁) (s*Ω₂) (t x) k i :=
    funext fun s=>congrFun (congrFun (nativeStationaryBoostedTensor_translate5 D hTi s hx.1) k) i
  rw [he] at h
  exact h.unique (nativeTensorRotation_hasDeriv5 Ω₁ Ω₂ (t x) k i)

end TruthMines.Results.FiveDimDegenerateHawkingRigidity

