/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationCarterRicci
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationKerrFields
public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationKomar
import Mathlib.Tactic
/-! Full coordinate Einstein equation and actual signed-spin model
realization, not the reverse implication from field equations. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Kerr
open ScalarJet RawCircular

variable (P : SubextremalKerrDeSitterParams) (C : RadialClock P) (D : AngleClock P)

theorem radial_curv (p : OrbitPlane) :
    Carter.radialCurv (r P C p) (u P D p) P.a (Δr P C p) (D1 P C p) (D2 P C p)
      (H P D p) (H1 P D p)=P.Λ := by
  have hs : (r P C p)^2+P.a^2*(u P D p)^2≠0 := (sig_pos P C D p).ne'
  unfold Carter.radialCurv Carter.curvatureCombination Carter.sig Δr D1 D2 H H1 Δu Polar.δ kdsDeltaRScalar
  change _ = P.Λ
  have Eu : Polar.u D p.2=u P D p := rfl
  rw [Eu]
  field_simp [hs]
  ring

theorem angular_curv (p : OrbitPlane) :
    Carter.angularCurv (r P C p) (u P D p) P.a (Δr P C p) (D1 P C p) (H P D p)
      (H1 P D p) (H2 P D p)=P.Λ := by
  have hs : (r P C p)^2+P.a^2*(u P D p)^2≠0 := (sig_pos P C D p).ne'
  unfold Carter.angularCurv Carter.curvatureCombination Carter.sig Δr D1 H H1 H2 Δu Polar.δ kdsDeltaRScalar
  have Eu : Polar.u D p.2=u P D p := rfl
  rw [Eu]
  field_simp [hs]
  ring

theorem expected_einstein (p : OrbitPlane) (i j : CircularSlot) :
    Carter.expectedRicci (r P C p) (u P D p) P.a (xi P) (Δr P C p) (D1 P C p) (D2 P C p)
      (H P D p) (H1 P D p) (H2 P D p) (clockScale C) (clockScale D) i j =
      P.Λ * Matrix.fromBlocks (QB P C D p) 0 0 (GB P C D p) i j := by
  simp only [Carter.expectedRicci,radial_curv P C D p,angular_curv P C D p]
  cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
    simp [QB,GB,Carter.baseBlock,Carter.cycBlock,sym2] <;> ring

theorem model_einstein (q : Vec4) (hq : q∈exteriorRectDomain4) (α β : Fin 4) :
    ricci4 (modelMetric P C D) q α β=P.Λ*modelMetric P C D q α β := by
  let p := orbitProj q
  have hp : p∈rect := hq
  let i := slotIndex.symm α
  let j := slotIndex.symm β
  have hi : slotIndex i=α := slotIndex.apply_symm_apply α
  have hj : slotIndex j=β := slotIndex.apply_symm_apply β
  let rJ := Carter.radialJet (r P C p) (vx P C p) (clockScale C) (D1 P C p)
  let uJ := Carter.angularJet (u P D p) (vy P D p) (clockScale D) (H1 P D p)
  let dJ := Carter.radPolyJet (Δr P C p) (D1 P C p) (D2 P C p) (vx P C p) (clockScale C)
  let hJ := Carter.angPolyJet (H P D p) (H1 P D p) (H2 P D p) (vy P D p) (clockScale D)
  let QJ := Carter.baseJet P.a (clockScale C) (clockScale D) rJ uJ
  let GJ := Carter.cycJet P.a (xi P) rJ uJ dJ hJ
  have HQ (a b : OrbitSlot) : actual (fun z=>QB P C D z a b) p=QJ a b := by
    unfold QB QJ
    rw [Carter.baseBlock_jet P.a (clockScale C) (clockScale D) (r_smooth P C) (u_smooth P D) p a b,
      r_jet P C p hp.1,u_jet P D p hp.2]
  have HG (a b : OrbitSlot) : actual (fun z=>GB P C D z a b) p=GJ a b := by
    unfold GB GJ
    rw [Carter.cycBlock_jet P.a (xi P) (r_smooth P C) (u_smooth P D) (Δr_smooth P C) (H_smooth P D)
      (xi_pos P).ne' (fun z=>(sig_pos P C D z).ne') p a b,
      r_jet P C p hp.1,u_jet P D p hp.2,delta_jet P C p hp.1,H_jet P D p hp.2]
  have iQ : (QB P C D p)⁻¹=Carter.baseInv (r P C p) (u P D p) P.a (clockScale C) (clockScale D) :=
    Carter.baseBlock_inv P.a (clockScale C) (clockScale D) (r P C) (u P D) p
      (clockScale_pos C).ne' (clockScale_pos D).ne' (sig_pos P C D p).ne'
  have iG : (GB P C D p)⁻¹=Carter.cycInv (r P C p) (u P D p) P.a (xi P) (Δr P C p) (H P D p) :=
    Carter.cycBlock_inv P.a (xi P) (r P C) (u P D) (Δr P C) (H P D) p
      (xi_pos P).ne' (sig_pos P C D p).ne' (delta_pos P C hp.1).ne' (H_pos P D hp.2).ne'
  have hvx : (vx P C p)^2=clockScale C^2*Δr P C p := Radial.r_rate_sq P C p.1
  have hvy : (vy P D p)^2=clockScale D^2*H P D p := by
    simpa only [vy,H,u,Δu,mul_assoc] using Polar.u_rate_sq D (div_nonneg P.Λ_pos.le (by norm_num)) p.2
  rw [model_eq_blocks P C D,←hi,←hj,
    actual_ricci_jet (regular_blocks P C D) (QB_smooth P C D) (GB_smooth P C D) q hp i j]
  change ricciJet (QB P C D p)⁻¹ (GB P C D p)⁻¹ (firstBlock (QB P C D) p)
    (firstBlock (GB P C D) p) (secondBlock (QB P C D) p) (secondBlock (GB P C D) p) i j=_
  have qf : firstBlock (QB P C D) p=jetFirst QJ := funext (actual_block_first _ _ _ HQ)
  have gf : firstBlock (GB P C D) p=jetFirst GJ := funext (actual_block_first _ _ _ HG)
  have qs : secondBlock (QB P C D) p=jetSecond QJ := by funext k l; exact actual_block_second _ _ _ HQ k l
  have gs : secondBlock (GB P C D) p=jetSecond GJ := by funext k l; exact actual_block_second _ _ _ HG k l
  rw [iQ,iG,qf,gf,qs,gs]
  rw [Carter.offshell_ricci (r P C p) (u P D p) P.a (xi P) (Δr P C p) (D1 P C p) (D2 P C p)
    (H P D p) (H1 P D p) (H2 P D p) (clockScale C) (clockScale D) (vx P C p) (vy P D p)
    (sig_pos P C D p).ne' (xi_pos P).ne' (delta_pos P C hp.1).ne' (H_pos P D hp.2).ne'
    (clockScale_pos C).ne' (clockScale_pos D).ne' hvx hvy i j]
  rw [expected_einstein P C D p i j]
  simp [blockLift,Matrix.submatrix_apply,p]

theorem exists_realized (P : SubextremalKerrDeSitterParams) :
    ∃ S : TwoHorizonStationaryAxisymmetricDeSitterSpacetime4,
      S.Λ=P.Λ ∧ S.horizonAreaLeft=P.blackHoleArea ∧ S.horizonAreaRight=P.cosmologicalArea ∧
      (∀ x∈Set.Ioo 0 Real.pi,S.komarAngularMomentumSlice x=P.komarAngularMomentum) ∧
      Nonempty (IsEquivariantlyIsometricToKerrDeSitter4 S P) := by
  obtain ⟨C⟩ := radialClock_exists P
  obtain ⟨D⟩ := angleClock_exists P
  let h := model_einstein P C D
  exact ⟨realized P C D h,rfl,area_left P C D h,area_right P C D h,
    fun x hx=>komar P C D h hx,⟨equivariantIsometry P C D h⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.Kerr
