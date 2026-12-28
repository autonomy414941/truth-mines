/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBundleOrbitCap5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeIKFrameWaveSource5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeHorizonPrincipalRotation5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeStationaryTensorRotation5

@[expose] public noncomputable section

open Filter Finset Function Matrix MeasureTheory Set
open scoped ContDiff BigOperators Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open TensorPull5 IKFive UnadaptedReslicing

/-- The genuine components of a type (1,3) tensor in an arbitrary frame. -/
def nativeFrame13At5 (B : Matrix (Fin 5) (Fin 5) ℝ) (F : Tensor13Field5)
    (x : Vec5) (i j k l : Fin 5) : ℝ :=
  frameTensor B (ikTensorField13_5 F x) i ![j,k,l]

private def orbitTripleEquiv5 : (Fin 3 → Fin 5) ≃ Fin 5 × Fin 5 × Fin 5 where
  toFun q := (q 0,q 1,q 2)
  invFun q := ![q.1,q.2.1,q.2.2]
  left_inv q := by ext i; fin_cases i <;> rfl
  right_inv q := by rcases q with ⟨a,b,c⟩; rfl

lemma nativeFrame13At_apply5 (B : Matrix (Fin 5) (Fin 5) ℝ) (F : Tensor13Field5)
    (x : Vec5) (i j k l : Fin 5) :
    nativeFrame13At5 B F x i j k l =
      ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5, ∑ s : Fin 5,
        B⁻¹ i p * B q j * B r k * B s l * F x p q r s := by
  unfold nativeFrame13At5 frameTensor vectorPush lowerPull lowerWeight
  simp only [Fin.prod_univ_three,ikTensorField13_5,Matrix.cons_val_zero,
    Matrix.cons_val_one,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_equiv orbitTripleEquiv5 _ (fun t =>
      B⁻¹ i p * B t.1 j * B t.2.1 k * B t.2.2 l * F x p t.1 t.2.1 t.2.2) (fun t => by
        dsimp [orbitTripleEquiv5]; ring)]
  simp only [Fintype.sum_prod_type]

lemma frameTensor_torusPull13_eq5 (a b : ℝ) (F : Tensor13Field5) (x : Vec5) :
    ikTensorField13_5 (torusPull13_5 a b F) x =
      frameTensor (rotT2Matrix5 a b) (ikTensorField13_5 F (rotT2_5 a b x)) := by
  funext i v
  have hv : ![v 0,v 1,v 2] = v := by ext r; fin_cases r <;> rfl
  change torusPull13_5 a b F x i (v 0) (v 1) (v 2) =
    frameTensor (rotT2Matrix5 a b) (ikTensorField13_5 F (rotT2_5 a b x)) i v
  conv_rhs => rw [←hv]
  change _ = nativeFrame13At5 (rotT2Matrix5 a b) F (rotT2_5 a b x) i (v 0) (v 1) (v 2)
  rw [nativeFrame13At_apply5,rotT2Matrix5_inverse5,←rotT2Matrix5_transpose_neg5]
  unfold torusPull13_5
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.transpose_apply]
  ring

lemma nativeBoost_rotation_matrix5 {S : CompactT2HorizonShell3} {g : Sym2Field5}
    {Ω₁ Ω₂ : ℝ} (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (a b : ℝ) {x : Vec5} (hx : x ∈ S.collarDomain5) :
    nativeBoostFrameMatrix5 S g (rotT2_5 a b x)*rotT2Matrix5 a b =
      rotT2Matrix5 a b*nativeBoostFrameMatrix5 S g x := by
  rw [←nativeRotationMatrix_eq5,nativeBoostFrameMatrix5,nativeBoostFrameMatrix5,
    ←nativeFrameMatrix_mul5,←nativeFrameMatrix_mul5]
  congr 1
  ext w i
  simp only [ContinuousLinearMap.comp_apply,nativeBoostFrameCLM_apply5,nativeRotationCLM_apply5]
  exact congrArg (fun z : Vec5 => z i) (nativeBoostVector_rotation5 D a b hx w)

/-- The actual co-rotating frame has the same full torus covariance
as the original calibrated boost. This follows by differentiating the
commuting stationary chart, not by treating its coefficients as scalars. -/
theorem nativeStationaryBoost_rotation_matrix5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    (a b : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) :
    nativeStationaryBoostFrame5 S g Ω₁ Ω₂ (rotT2_5 a b x)*rotT2Matrix5 a b =
      rotT2Matrix5 a b*nativeStationaryBoostFrame5 S g Ω₁ Ω₂ x := by
  let F := stationaryChart5 Ω₁ Ω₂
  let V := rotT2_5 a b
  let R := rotT2Matrix5 a b
  let J := jacobianMat5 F
  have hf : ContDiffOn ℝ ∞ F univ := (stationaryChart5_smooth Ω₁ Ω₂).contDiffOn
  have hv : ContDiffOn ℝ ∞ V univ :=
    (contDiff_rotT2_5.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).contDiffOn
  have he : F ∘ V = V ∘ F := funext (stationaryChart5_rot Ω₁ Ω₂ a b)
  have h1 := jacobianMat5_comp (F₁:=V) (F₂:=F) (U:=univ) (V:=univ)
    isOpen_univ isOpen_univ hv (mapsTo_univ _ _) hf (mem_univ x)
  have h2 := jacobianMat5_comp (F₁:=F) (F₂:=V) (U:=univ) (V:=univ)
    isOpen_univ isOpen_univ hf (mapsTo_univ _ _) hv (mem_univ x)
  rw [he,h2] at h1
  have hrj (z : Vec5) : jacobianMat5 V z=R := jacobianMat5_rotT2_5_eq_matrix a b z
  rw [hrj,hrj] at h1
  change R*J x=J (V x)*R at h1
  have hy : V x∈S.collarDomain5 := S.rot_invariant_shell a b hx
  have hjx : (J x).det≠0 := stationaryChartJac_det_ne5 D hx
  have hjy : (J (V x)).det≠0 := stationaryChartJac_det_ne5 D hy
  have hj : (J (V x))⁻¹*R=R*(J x)⁻¹ := by
    calc
      _ = (J (V x))⁻¹*(R*J x)*(J x)⁻¹ := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hjx),Matrix.mul_one]
      _ = _ := by rw [h1,←Matrix.mul_assoc (J (V x))⁻¹,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hjy),Matrix.one_mul]
  let B := nativeBoostFrameMatrix5 S g
  have hb := nativeBoost_rotation_matrix5 D a b (stationaryChart5_maps S Ω₁ Ω₂ hx)
  change B (V (F x))*R=R*B (F x) at hb
  have he' : F (V x)=V (F x) := stationaryChart5_rot Ω₁ Ω₂ a b x
  change ((J (V x))⁻¹*B (F (V x)))*R=R*((J x)⁻¹*B (F x))
  rw [he',Matrix.mul_assoc,hb,←Matrix.mul_assoc,hj,Matrix.mul_assoc]

/-- The calibrated moving boost commutes with the literal pullback on a
complete torus orbit, including every tensor slot. -/
theorem nativeFrame_torusPull13_eq5
    (B : Vec5 → Matrix (Fin 5) (Fin 5) ℝ) {S : CompactT2HorizonShell3}
    (hB : ∀ a b x, x∈S.collarDomain5 →
      B (rotT2_5 a b x)*rotT2Matrix5 a b=rotT2Matrix5 a b*B x)
    (F : Tensor13Field5) (a b : ℝ) {x : Vec5} (hx : x ∈ S.collarDomain5)
    (i j k l : Fin 5) :
    torusPull13_5 a b (fun z => nativeFrame13At5 (B z) F z)
      x i j k l =
    nativeFrame13At5 (B x) (torusPull13_5 a b F) x i j k l := by
  let R := rotT2Matrix5 a b
  let y := rotT2_5 a b x
  let H : Tensor13Field5 := fun z => nativeFrame13At5 (B z) F z
  have hH : ikTensorField13_5 H y = frameTensor (B y) (ikTensorField13_5 F y) := by
    funext p v
    unfold ikTensorField13_5 H nativeFrame13At5
    rw [show ![v 0,v 1,v 2] = v from by ext r; fin_cases r <;> rfl]
    rfl
  have h := frameTensor_torusPull13_eq5 a b H x
  rw [hH,←frameTensor_mul5,hB a b x hx,frameTensor_mul5] at h
  rw [←frameTensor_torusPull13_eq5] at h
  exact congrFun (congrFun h i) ![j,k,l]

/-- Infinitesimal version of the full frame equivariance. The
localized transformed field can be smooth across the horizon even
though the unweighted frame is singular there. -/
theorem nativeFrame_lieDeriv13_eq5
    {S : CompactT2HorizonShell3} (B : Vec5 → Matrix (Fin 5) (Fin 5) ℝ)
    (hB : ∀ a b x, x∈S.collarDomain5 →
      B (rotT2_5 a b x)*rotT2Matrix5 a b=rotT2Matrix5 a b*B x)
    {F : Tensor13Field5}
    (hF : ∀ i j k l, ContDiffOn ℝ (1 : ℕ∞) (fun z=>F z i j k l) S.collarDomain5)
    (hG : ∀ i j k l, ContDiffOn ℝ (1 : ℕ∞) (fun z=>nativeFrame13At5 (B z) F z i j k l) S.collarDomain5)
    (a b : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) (i j k l : Fin 5) :
    lieDeriv13_5 (torusLinGen5 a b) (fun z=>nativeFrame13At5 (B z) F z) x i j k l =
      nativeFrame13At5 (B x) (lieDeriv13_5 (torusLinGen5 a b) F) x i j k l := by
  have h := hasDerivAt_torusPull13_5_zero hG a b hx i j k l
  have he : (fun t : ℝ=>torusPull13_5 (a*t) (b*t)
      (fun z=>nativeFrame13At5 (B z) F z) x i j k l) =
      fun t=>nativeFrame13At5 (B x) (torusPull13_5 (a*t) (b*t) F) x i j k l :=
    funext fun t=>nativeFrame_torusPull13_eq5 B hB F _ _ hx i j k l
  rw [he] at h
  simp_rw [nativeFrame13At_apply5] at h
  have h' := HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun p _=>
    HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun q _=>
      HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun r _=>
        HasDerivAt.fun_sum (u:=(univ : Finset (Fin 5))) fun s _=>
          (hasDerivAt_torusPull13_5_zero hF a b hx p q r s).const_mul
            ((B x)⁻¹ i p*B x q j*B x r k*B x s l)
  rw [nativeFrame13At_apply5]
  exact h.unique h'

private lemma boxAverage_sum_zero5 {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (Function.uncurry (f i)))
    (hz : ∀ i ∈ s, boxAverage (f i) = 0) :
    boxAverage (fun a b => ∑ i ∈ s, f i a b) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boxAverage_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : Continuous (Function.uncurry (fun a b => ∑ j ∈ s, f j a b)) :=
      continuous_finsetSum _ fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have he := boxAverage_linear5 (hf i (Finset.mem_insert_self i s)) hs 1 1
    simp only [one_mul] at he
    rw [he,hz i (Finset.mem_insert_self i s),ih
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hz j (Finset.mem_insert_of_mem hj)),add_zero]

private lemma boxAverage_const_mul_orbit5 (c : ℝ) (v : ℝ → ℝ → ℝ) :
    boxAverage (fun a b => c*v a b) = c*boxAverage v := by
  unfold boxAverage
  simp_rw [intervalIntegral.integral_const_mul]
  ring

/-- The physical Lie-derived curvature has exactly zero mean after the
calibrated boost and any invariant real scalar localization. No
smoothness of the singular unweighted frame on the horizon is used. -/
theorem nativeFrame_weighted_lie_mean_zero5
    {S : CompactT2HorizonShell3}
    (Bf : Vec5 → Matrix (Fin 5) (Fin 5) ℝ)
    (hB : ∀ a b x, x∈S.collarDomain5 →
      Bf (rotT2_5 a b x)*rotT2Matrix5 a b=rotT2Matrix5 a b*Bf x)
    {F : Tensor13Field5}
    (hF : ∀ i j k l, ContDiffOn ℝ (1 : ℕ∞) (fun z => F z i j k l) S.collarDomain5)
    (w : Vec5 → ℝ)
    (hw : ∀ a b z, z ∈ S.collarDomain5 → w (rotT2_5 a b z) = w z)
    (c d : ℝ) {x : Vec5} (hx : x ∈ S.collarDomain5) (i j k l : Fin 5) :
    boxAverage (fun a b => torusPull13_5 a b
      (fun z p q r s => w z * nativeFrame13At5 (Bf z)
        (lieDeriv13_5 (torusLinGen5 c d) F) z p q r s) x i j k l) = 0 := by
  let L := lieDeriv13_5 (torusLinGen5 c d) F
  let B := Bf x
  have he (a b : ℝ) :
      torusPull13_5 a b (fun z p q r s => w z *
        nativeFrame13At5 (Bf z) L z p q r s) x i j k l =
      w x * nativeFrame13At5 B (torusPull13_5 a b L) x i j k l := by
    rw [←nativeFrame_torusPull13_eq5 Bf hB L a b hx]
    unfold torusPull13_5
    simp only [hw a b x hx]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    ring
  change boxAverage (fun a b => torusPull13_5 a b
    (fun z p q r s => w z * nativeFrame13At5 (Bf z) L z p q r s) x i j k l)=0
  rw [show (fun a b => torusPull13_5 a b
    (fun z p q r s => w z * nativeFrame13At5 (Bf z) L z p q r s) x i j k l) =
    (fun a b => w x * nativeFrame13At5 B (torusPull13_5 a b L) x i j k l) from funext fun a => funext fun b => he a b,
    boxAverage_const_mul_orbit5]
  simp_rw [nativeFrame13At_apply5]
  have hL : ∀ p q r s, ContinuousOn (fun z => L z p q r s) S.collarDomain5 :=
    fun p q r s => (lieDeriv13_continuous5 S.isOpen_collarDomain5 hF
      (contDiff_torusLinGen5 c d).contDiffOn p q r s)
  let f (p q r s : Fin 5) (a b : ℝ) :=
    (B⁻¹ i p * B q j * B r k * B s l) * torusPull13_5 a b L x p q r s
  have hf (p q r s : Fin 5) : Continuous (Function.uncurry (f p q r s)) :=
    continuous_const.mul (continuous_torusPull13_5 hL hx _ _ _ _)
  have hz (p q r s : Fin 5) : boxAverage (f p q r s) = 0 := by
    unfold f
    rw [boxAverage_const_mul_orbit5,boxAverage_torusPull_lieDeriv13_zero hF c d hx,mul_zero]
  have hsum : boxAverage (fun a b => ∑ p : Fin 5, ∑ q : Fin 5, ∑ r : Fin 5, ∑ s : Fin 5,
      f p q r s a b) = 0 := by
    apply boxAverage_sum_zero5
    · intro p _; exact continuous_finsetSum _ fun q _ => continuous_finsetSum _ fun r _ =>
        continuous_finsetSum _ fun s _ => hf p q r s
    · intro p _; apply boxAverage_sum_zero5
      · intro q _; exact continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun s _ => hf p q r s
      · intro q _; apply boxAverage_sum_zero5
        · intro r _; exact continuous_finsetSum _ fun s _ => hf p q r s
        · intro r _; exact boxAverage_sum_zero5 _ _ (fun s _ => hf p q r s) (fun s _ => hz p q r s)
  rw [hsum,mul_zero]

/-- Covariance of the full IK correction, with the scalar weight assigned
to the deformation tensor rather than to the background curvature. -/
theorem nativeFrame13_ikCorrection5 (B : Matrix (Fin 5) (Fin 5) ℝ)
    (hB : B.det ≠ 0) (M : Vec5 → Fin 5 → Fin 5 → ℝ) (R : Tensor13Field5)
    (w : Vec5→ℝ) (x : Vec5) (i j k l : Fin 5) :
    w x * nativeFrame13At5 B (endomorphAct13_5 M R) x i j k l =
      endomorphAct13_5
        (fun z p q => w z * frameTensor B (fun s (v : Fin 1 → Fin 5) => M z s (v 0)) p ![q])
        (nativeFrame13At5 B R) x i j k l := by
  have h : ikTensorField13_5 (endomorphAct13_5 M R) x =
      ikFrameEndo3_5 (fun p (q : Fin 1 → Fin 5) => M x p (q 0)) (ikTensorField13_5 R x) := by
    funext p v
    rw [ikFrameEndo3_5_apply]
    rfl
  unfold nativeFrame13At5
  rw [h,frameTensor_ikFrameEndo3_5 B hB,ikFrameEndo3_5_apply]
  simp only [endomorphAct13_5,Matrix.cons_val_zero,Matrix.cons_val_one,
    show (![j,k,l] : Fin 3 → Fin 5) 2 = l from rfl]
  simp only [mul_sub,Finset.mul_sum]
  congr 1
  · congr 1
    · congr 1
      all_goals apply Finset.sum_congr rfl; intro q _; ring
    · apply Finset.sum_congr rfl; intro q _; ring
  · apply Finset.sum_congr rfl; intro q _; ring

/-- Frobenius estimate for the actual correction in a general
invertible frame field; no geometric definitions have to be unfolded
to use this algebraic statement at a point. -/
theorem nativeFrame_weightedCorrection_energy_le5
    (B : Vec5→Matrix (Fin 5) (Fin 5) ℝ) (w : Vec5→ℝ)
    (M : Vec5→Fin 5→Fin 5→ℝ) (R : Tensor13Field5)
    (x : Vec5) (hB : (B x).det≠0) {C : ℝ} (hC : 0≤C)
    (hR : ∀ i j k l,|nativeFrame13At5 (B x) R x i j k l|≤C) :
    orbitTensorSq5 (fun z i j k l=>w z*nativeFrame13At5 (B z) (endomorphAct13_5 M R) z i j k l) x ≤
      50000*C^2*orbitEndomorphSq5 (fun z i j=>w z*frameTensor (B z)
        (fun p (q : Fin 1→Fin 5)=>M z p (q 0)) i ![j]) x := by
  let R' : Tensor13Field5 := fun z=>nativeFrame13At5 (B z) R z
  let M' : Vec5→Fin 5→Fin 5→ℝ := fun z i j=>w z*frameTensor (B z)
    (fun p (q : Fin 1→Fin 5)=> M z p (q 0)) i ![j]
  let H : Tensor13Field5 := fun z i j k l=>w z*nativeFrame13At5 (B z) (endomorphAct13_5 M R) z i j k l
  have heq : orbitTensorSq5 H x = orbitTensorSq5 (endomorphAct13_5 M' R') x := by
    unfold orbitTensorSq5
    refine Finset.sum_congr rfl fun i _=>?_
    exact congrArg (fun z : ℝ=>z^2)
      (nativeFrame13_ikCorrection5 (B x) hB M R w x i.1 i.2.1 i.2.2.1 i.2.2.2)
  change orbitTensorSq5 H x≤50000*C^2*orbitEndomorphSq5 M' x
  rw [heq]
  exact orbitTensorSq_endomorphAct13_le5 M' R' x hC hR

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
