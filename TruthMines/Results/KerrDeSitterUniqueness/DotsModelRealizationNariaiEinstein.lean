/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationNariaiAlgebra
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationNariaiFields
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationKomar
import Mathlib.Tactic
/-! Full coordinate Ricci of the Kerr–Nariai model, with all the
reflected profiles, exact area, signed angular momentum and actual
equivariant isometry on the open rectangle. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Nariai
open ScalarJet RawCircular

variable (Q : KerrNariaiParams) (C : AngleClock Q)

theorem w_sq : (w Q)^2=4*(kx Q)^2*(radiusSq Q)^2*spinSq Q*uc Q/vc Q := by
  rw [kx_sq]
  unfold w uc vc R
  have hs : (1+spinSq Q)≠0 := by unfold spinSq; positivity
  have hb := (factorB_pos Q).ne'
  have hr := (radiusSq_pos Q).ne'
  have hx := (xi_pos Q).ne'
  have hsb := (Real.sqrt_pos.mpr (factorB_pos Q)).ne'
  rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt (factorB_pos Q).le]
  field_simp [hs,hb,hr,hx,hsb]
  ring

theorem radial_curv (z : OrbitPlane) :
    nRadialCurv (radiusSq Q) (spinSq Q) (uf Q C z) (H Q C z) (H1 Q C z) (kx Q)=Q.Λ := by
  have hs : 1+spinSq Q*(uf Q C z)^2≠0 := by unfold spinSq; positivity
  have ht : 3+spinSq Q≠0 := by unfold spinSq; positivity
  have hr := (radiusSq_pos Q).ne'
  have hb := (factorB_pos Q).ne'
  unfold nRadialCurv sigmaV H H1 Δu Polar.δ
  rw [kx_sq,show Polar.u C z.2=uf Q C z from rfl]
  field_simp [hs,hr,hb]
  unfold factorB polConst radiusSq
  field_simp [ht,Q.Λ_pos.ne']
  ring

theorem angular_curv (z : OrbitPlane) :
    nAngularCurv (radiusSq Q) (spinSq Q) (uf Q C z) (H Q C z) (H1 Q C z) (H2 Q C z)=Q.Λ := by
  have hs : 1+spinSq Q*(uf Q C z)^2≠0 := by unfold spinSq; positivity
  have ht : 3+spinSq Q≠0 := by unfold spinSq; positivity
  have hr := (radiusSq_pos Q).ne'
  unfold nAngularCurv sigmaV H H1 H2 Δu Polar.δ
  rw [show Polar.u C z.2=uf Q C z from rfl]
  field_simp [hs,hr]
  unfold polConst radiusSq
  field_simp [ht,Q.Λ_pos.ne']
  ring

theorem QB_inv (z : OrbitPlane) : (QB Q C z)⁻¹=conformalInv (sf Q C z) (kx Q) (clockScale C) := by
  have hs : sf Q C z≠0 := (sig_pos Q C z.2).ne'
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [QB,conformalInv,sym2,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp [(kx_pos Q).ne',(clockScale_pos C).ne',hs]

theorem GB_inv (z : OrbitPlane) (hz : z∈rect) :
    (GB Q C z)⁻¹=sym2 ((Vf Q C z)⁻¹-(Of Q z)^2/(Uf Q C z))
      (-(Of Q z)/(Uf Q C z)) (-(Uf Q C z)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [GB,sym2,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp [(Uf_pos Q C hz.1).ne',(Vf_pos Q C hz.2).ne'] <;> ring

theorem model_einstein (q : Vec4) (hq : q∈exteriorRectDomain4) (α β : Fin 4) :
    ricci4 (modelMetric Q C) q α β=Q.Λ*modelMetric Q C q α β := by
  let z := orbitProj q
  have hz : z∈rect := hq
  let i := slotIndex.symm α
  let j := slotIndex.symm β
  have hi : slotIndex i=α := slotIndex.apply_symm_apply α
  have hj : slotIndex j=β := slotIndex.apply_symm_apply β
  let S := nSigma (radiusSq Q) (spinSq Q) (uf Q C z) (H1 Q C z) (clockScale C) (vy Q C z)
  let U := nU (radiusSq Q) (spinSq Q) (uf Q C z) (H1 Q C z)
    (clockScale C) (vy Q C z) (Real.sin z.1) (Real.cos z.1) (uc Q)
  let V := nV (radiusSq Q) (spinSq Q) (uf Q C z) (H Q C z) (H1 Q C z) (H2 Q C z)
    (clockScale C) (vy Q C z) (vc Q)
  let O := nOmega (Real.sin z.1) (Real.cos z.1) (w Q)
  let QJ := conformalQJet S (kx Q) (clockScale C)
  let GJ := Triangular.gramJet U V O
  have hS : S.v=sf Q C z := congrArg ScalarJet.v (s_jet Q C z hz.2).symm
  have hU : U.v=Uf Q C z := congrArg ScalarJet.v (U_jet Q C z hz.2).symm
  have hV : V.v=Vf Q C z := congrArg ScalarJet.v (V_jet Q C z hz.2).symm
  have hO : O.v=Of Q z := congrArg ScalarJet.v (O_jet Q z).symm
  have HQ (a b : OrbitSlot) : actual (fun p=>QB Q C p a b) z=QJ a b := by
    rw [base_jet Q C z a b,s_jet Q C z hz.2]
  have HG (a b : OrbitSlot) : actual (fun p=>GB Q C p a b) z=GJ a b := by
    rw [gram_jet Q C z a b,U_jet Q C z hz.2,V_jet Q C z hz.2,O_jet Q z]
  have hGval : GB Q C z=jetVal GJ := actual_block_value _ _ _ HG
  let IG := sym2 ((Vf Q C z)⁻¹-(Of Q z)^2/(Uf Q C z)) (-(Of Q z)/(Uf Q C z)) (-(Uf Q C z)⁻¹)
  let B := Triangular.coframe O.v
  let E := Triangular.coframeInv O.v
  let K := Triangular.inverseDiag U.v V.v
  let M := Triangular.first U V O
  let N := Triangular.second U V O
  have hBC : B*E=1 := Triangular.coframe_mul_inv O.v
  have hIG : IG=E*K*Eᵀ := by
    unfold IG
    rw [←GB_inv Q C z hz,hGval]
    exact Triangular.value_inv U V O (hU.symm ▸ (Uf_pos Q C hz.1).ne')
      (hV.symm ▸ (Vf_pos Q C hz.2).ne')
  have hM : jetFirst GJ=fun k=>gramCongruence B (M k) := Triangular.first_frame U V O
  have hN : jetSecond GJ=fun k l=>gramCongruence B (N k l) := Triangular.second_frame U V O
  have qf : firstBlock (QB Q C) z=jetFirst QJ := funext (actual_block_first _ _ _ HQ)
  have gf : firstBlock (GB Q C) z=jetFirst GJ := funext (actual_block_first _ _ _ HG)
  have qs : secondBlock (QB Q C) z=jetSecond QJ := by funext k l; exact actual_block_second _ _ _ HQ k l
  have gs : secondBlock (GB Q C) z=jetSecond GJ := by funext k l; exact actual_block_second _ _ _ HG k l
  have hGS : jetSym (GJ 0 0) (GJ 0 1) (GJ 1 1)=GJ := by
    apply Matrix.ext; intro a b; fin_cases a <;> fin_cases b <;> rfl
  have hIS : sym2 (IG 0 0) (IG 0 1) (IG 1 1)=IG := by
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hdd : S.dd 0 1=S.dd 1 0 := by
    simp [S,nSigma,Carter.angularJet,ScalarJet.const,ScalarJet.add,ScalarJet.mul,ScalarJet.sq]
  have hs' : S.v≠0 := hS.symm ▸ (sig_pos Q C z.2).ne'
  have hvy : (vy Q C z)^2=clockScale C^2*H Q C z := by
    simpa only [vy,H,uf,u,Δu,mul_assoc] using Polar.u_rate_sq C (polConst_pos Q).le z.2
  have htrig : (Real.cos z.1)^2=1-(Real.sin z.1)^2 := by linarith [Real.sin_sq_add_cos_sq z.1]
  have hsig' : 1+spinSq Q*(uf Q C z)^2≠0 := by unfold spinSq; positivity
  have hsi := (Real.sin_pos_of_pos_of_lt_pi hz.1.1 hz.1.2).ne'
  rw [model_eq_blocks Q C,←hi,←hj,actual_ricci_jet (regular_blocks Q C) (QB_smooth Q C) (GB_smooth Q C) q hz i j]
  simp only [blockLift,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  change ricciJet (QB Q C z)⁻¹ (GB Q C z)⁻¹ (firstBlock (QB Q C) z) (firstBlock (GB Q C) z)
    (secondBlock (QB Q C) z) (secondBlock (GB Q C) z) i j=
    Q.Λ*Matrix.fromBlocks (QB Q C z) 0 0 (GB Q C z) i j
  rw [QB_inv Q C z,GB_inv Q C z hz,←hS,qf,gf,qs,gs]
  change ricciJet (conformalInv S.v (kx Q) (clockScale C)) IG (jetFirst QJ) (jetFirst GJ)
    (jetSecond QJ) (jetSecond GJ) i j=_
  cases i with
  | inl a =>
    cases j with
    | inl b =>
      have F := ricci_conformal_horizontal S (GJ 0 0) (GJ 0 1) (GJ 1 1) (kx Q) (clockScale C)
        (IG 0 0) (IG 0 1) (IG 1 1) hs' (kx_pos Q).ne' (clockScale_pos C).ne' hdd a b
      dsimp only at F
      rw [hGS,hIS] at F
      change ricciJet (conformalInv S.v (kx Q) (clockScale C)) IG (jetFirst QJ) (jetFirst GJ)
        (jetSecond QJ) (jetSecond GJ) (.inl a) (.inl b)=_ at F
      rw [F,hIG,reducedHorizontal_frame S (kx Q) (clockScale C) B E K GJ M N hBC hM hN]
      change nHorizontal (radiusSq Q) (spinSq Q) (uf Q C z) (H Q C z) (H1 Q C z) (H2 Q C z)
        (kx Q) (clockScale C) (vy Q C z) (Real.sin z.1) (Real.cos z.1) (uc Q) (vc Q) (w Q) a b=_
      rw [horiz_formula _ _ _ _ _ _ _ _ _ _ _ _ _ _ (radiusSq_pos Q).ne' hsig'
        (kx_pos Q).ne' (clockScale_pos C).ne' (H_pos Q C hz.2).ne' hsi (uc_pos Q).ne' (vc_pos Q).ne'
        htrig hvy (w_sq Q)]
      unfold nHExpected
      rw [radial_curv Q C z,angular_curv Q C z]
      fin_cases a <;> fin_cases b <;> simp [QB,sym2,sigmaV,sf,sig,uf] <;> ring
    | inr b => rw [ricci_mixed_left]; simp
  | inr a =>
    cases j with
    | inl b => rw [ricci_mixed_right]; simp
    | inr b =>
      have F := ricci_conformal_cyclic S (GJ 0 0) (GJ 0 1) (GJ 1 1) (kx Q) (clockScale C)
        (IG 0 0) (IG 0 1) (IG 1 1) hs' (kx_pos Q).ne' (clockScale_pos C).ne' a b
      dsimp only at F
      rw [hGS,hIS] at F
      change ricciJet (conformalInv S.v (kx Q) (clockScale C)) IG (jetFirst QJ) (jetFirst GJ)
        (jetSecond QJ) (jetSecond GJ) (.inr a) (.inr b)=_ at F
      rw [F,hIG,reducedCyclic_frame S (kx Q) (clockScale C) B E K GJ M N hBC hM hN]
      have Eq : cyclicFrame S (kx Q) (clockScale C) K M N=
          Q.Λ • sym2 V.v 0 (-U.v) := by
        ext k l
        change nCyclic (radiusSq Q) (spinSq Q) (uf Q C z) (H Q C z) (H1 Q C z) (H2 Q C z)
          (kx Q) (clockScale C) (vy Q C z) (Real.sin z.1) (Real.cos z.1) (uc Q) (vc Q) (w Q) k l=_
        rw [cyclic_formula _ _ _ _ _ _ _ _ _ _ _ _ _ _ (radiusSq_pos Q).ne' hsig'
          (kx_pos Q).ne' (clockScale_pos C).ne' (H_pos Q C hz.2).ne' hsi (uc_pos Q).ne' (vc_pos Q).ne'
          htrig hvy (w_sq Q)]
        unfold nCExpected
        rw [radial_curv Q C z,angular_curv Q C z]
        fin_cases k <;> fin_cases l <;> simp [sym2,U,V] <;> ring
      rw [Eq,gram_congruence_smul,←Triangular.value_frame U V O,←hGval]
      simp

theorem exists_realized (Q : KerrNariaiParams) :
    ∃ S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4,
      S.Λ=Q.Λ ∧ S.horizonAreaLeft=Q.horizonArea ∧ S.horizonAreaRight=Q.horizonArea ∧
      (∀ x∈Set.Ioo 0 Real.pi,S.komarAngularMomentumSlice x=Q.komarAngularMomentum) ∧
      Nonempty (IsEquivariantlyIsometricToKerrNariai4 S Q) := by
  obtain ⟨C⟩ := angleClock_exists Q
  let h := model_einstein Q C
  exact ⟨realized Q C h,rfl,area_left Q C h,area_right Q C h,
    fun x hx=>komar Q C h hx,⟨equivariantIsometry Q C h⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Nariai
