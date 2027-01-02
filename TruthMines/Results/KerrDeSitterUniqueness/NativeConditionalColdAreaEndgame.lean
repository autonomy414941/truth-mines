/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedCylinderLimitFamily
public import TruthMines.Results.KerrDeSitterUniqueness.NativeConditionalModulusEndgame
import Mathlib.Tactic

/-! Reduction of the actual modulus ceiling to the remaining geometric
cold-area conclusion for a genuinely represented infinite-cylinder
limit family. No splitting or cold-area conclusion is assumed proved. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness

/-- An unbounded genuine fixed-charge window yields an actual
escaping sequence, and hence a represented cylinder limit. -/
theorem fixedSpin_limitFamily_nonempty_of_unbounded_modulus {Λ J a0 A δ η:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)(ha0:0≤a0)
    (hbad:¬∃M>0,∀S:Space,fixedSpinWindow Λ J a0 A S→S.μ≤M):
    (ActualTranslatedCylinderLimitFamily η Λ J a0 A).Nonempty:=by
  push_neg at hbad
  choose S hS hμ using fun n:ℕ=>hbad ((n:ℝ)+1) (by positivity)
  let T:∀n,GlobalTwist (S n):=fun n=>Classical.choice (globalTwist_exists (S n))
  let c:ℕ→ℝ:=fun n=>(S n).μ*Real.pi/2
  have htime:Tendsto c atTop atTop:=by
    apply tendsto_atTop.2
    intro b
    have Hn:Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop:=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    filter_upwards [tendsto_atTop.1 Hn (2*b/Real.pi)] with n hn
    have h0:2*b/Real.pi≤(S n).μ:=hn.trans (hμ n).le
    have h1:2*b≤(S n).μ*Real.pi:=(div_le_iff₀ Real.pi_pos).mp h0
    change b≤(S n).μ*Real.pi/2
    linarith
  have hright:Tendsto (fun n=>(S n).μ*Real.pi-c n) atTop atTop:=by
    convert htime using 1
    funext n
    dsimp[c]
    ring
  let Q:ActualTranslatedCylinderSequence Λ J a0 A:=
    {S:=S,T:=T,c:=c,
     center_interior:=fun n=>⟨half_pos (mul_pos (S n).μ_pos Real.pi_pos),half_lt_self (mul_pos (S n).μ_pos Real.pi_pos)⟩,
     left_escape:=htime,right_escape:=hright,
     cosmological:=fun n=>(hS n).1,
     spin:=fun n=>((T n).komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩).symm.trans (hS n).2.1,
     area_floor:=fun n=>⟨(hS n).2.2.1.trans (min_le_left _ _),(hS n).2.2.1.trans (min_le_right _ _)⟩,
     left_ceiling:=fun n=>(le_max_left _ _).trans (hS n).2.2.2,
     right_ceiling:=fun n=>(le_max_right _ _).trans (hS n).2.2.2}
  obtain ⟨_,_,v,hv,_⟩:=Q.exists_family_limit hΛ hJ hδ hδπ hη hηπ ha0
  exact ⟨v,hv⟩

/-- The geometric cold-area target, with its represented family
premise explicit, would force the actual upper modulus in the window. -/
theorem fixedSpin_modulus_ceiling_of_limit_family_cold_area {Λ J a0 A δ η:ℝ}
    (K:FixedSpinAreaLevels Λ J)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η)(hηπ:η≤Real.pi)
    (ha0:4*Real.pi*K.c<a0)
    (hCold:(ActualTranslatedCylinderLimitFamily η Λ J a0 A).Nonempty→
      ∃v∈ActualTranslatedCylinderLimitFamily η Λ J a0 A,
        finiteAreaDistance 1 (translatedCylinderComparisonFields J v) infiniteAreaStrip (0,0) (0,Real.pi)≤2*K.c):
    ∃M>0,∀S:Space,fixedSpinWindow Λ J a0 A S→S.μ≤M:=by
  have hc:0<K.c:=pos_of_mul_pos_right K.c_mem.1 K.lambdaPos.le
  have ha:0≤a0:=(show 0<4*Real.pi*K.c by positivity).le.trans ha0.le
  by_contra H
  obtain ⟨v,hv,hcold⟩:=hCold (fixedSpin_limitFamily_nonempty_of_unbounded_modulus
    K.lambdaPos K.spinNe hδ hδπ hη hηπ ha H)
  have hlo:=(actualTranslatedCylinderLimitFamily_equations hη ha hv).2.2
  have hh:=((div_le_iff₀ (by positivity:0<2*Real.pi)).mp (hlo.trans hcold))
  linarith only [ha0,show a0≤4*Real.pi*K.c by calc
    _≤2*K.c*(2*Real.pi):=hh
    _=_:=by ring]

/-- A model classification conditional only on the geometric cold
area conclusion for these original fixed-spin windows. -/
theorem model_of_actual_limit_family_cold_area (S:Space)(T:GlobalTwist S)
    (hCold:∀K:FixedSpinAreaLevels S.Λ T.J,
      (ActualTranslatedCylinderLimitFamily 1 S.Λ T.J (smallerArea S) (largerArea S)).Nonempty→
      ∃v∈ActualTranslatedCylinderLimitFamily 1 S.Λ T.J (smallerArea S) (largerArea S),
        finiteAreaDistance 1 (translatedCylinderComparisonFields T.J v) infiniteAreaStrip (0,0) (0,Real.pi)≤2*K.c):
    IsModel S:=by
  have hSpin:actualSpin S=T.J:=T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  by_cases hzero:T.J=0
  · exact model_of_zero_spin S (hSpin.trans hzero)
  by_contra hnot
  obtain ⟨K⟩:=actual_fixedSpinAreaLevels_exists S T hzero
  have ha:4*Real.pi*K.c<smallerArea S:=(nonmodel_actual_cold_area_gap K S T rfl rfl hnot).1
  obtain ⟨M,hM,HM⟩:=fixedSpin_modulus_ceiling_of_limit_family_cold_area K (δ:=Real.pi/4)
    (by positivity) (by linarith [Real.pi_pos]) (η:=1) (by norm_num) (by linarith [Real.pi_gt_three]) ha (hCold K)
  exact hnot (model_of_actual_fixedSpinWindow_modulus_cap S T hM HM)

end TruthMines.Results.KerrDeSitterUniqueness
end
