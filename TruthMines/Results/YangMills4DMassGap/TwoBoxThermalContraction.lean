/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoBoxScalarContraction
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Period
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Mode
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Actual positive-thermal-transfer two-box contraction

The excited trace at temporal doubling is bounded by the square
of the previous excited trace. A spatial doubling uses the actual
two partition-trace inequalities, with its own attained top mode.
This never replaces an excited trace by the inverse of the
logarithmic defect after a step. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology
open TruthMines.Core.OperatorTheory.OsterwalderSchrader

namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

variable {H H':Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

def thermalBoxAlpha (T:ThermalTransfer H)(p:ℕ):ℝ:=Real.log (T.Z p^2/T.Z (2*p))

theorem thermalBoxAlpha_exp (T:ThermalTransfer H){p:ℕ}(hp:0<p):
    Real.exp (thermalBoxAlpha T p)=1+T.defect p:=by
  unfold thermalBoxAlpha ThermalTransfer.defect
  rw [Real.exp_log (div_pos (sq_pos_of_pos (T.pos p hp)) (T.pos _ (by omega)))]
  ring

theorem thermalBoxAlpha_nonneg (T:ThermalTransfer H){p:ℕ}(hp:0<p):0≤thermalBoxAlpha T p:=by
  have h:=T.defect_nonneg hp
  have H:1≤Real.exp (thermalBoxAlpha T p):=by rw [thermalBoxAlpha_exp T hp];linarith
  rw [←Real.exp_zero] at H
  exact Real.exp_le_exp.mp H

theorem thermal_excess_double_le_sq (T:ThermalTransfer H){i:T.Index}(hi:0<T.value i)
    {p:ℕ}(hp:0<p):T.excess (2*p) i≤(T.excess p i)^2:=by
  classical
  have hs (r : ℕ) (hr : 0 < r) :
      HasSum (fun j => if j = i then 0 else (T.value j / T.value i)^r) (T.excess r i) := by
    have he := hasSum_ite_sub_hasSum ((T.powers r hr).div_const (T.value i ^ r)) i
    simpa only [ThermalTransfer.excess, div_pow, div_self (pow_pos hi r).ne'] using he
  let a:=fun j:T.Index=>if j=i then 0 else (T.value j/T.value i)^p
  have ha:HasSum a (T.excess p i):=hs p hp
  have h0(j:T.Index):0≤a j:=by
    by_cases hj:j=i
    · simp [a,hj]
    · simp only [a,hj,ite_false]
      exact pow_nonneg (div_nonneg (T.nonneg j) hi.le) _
  have hb(j:T.Index):a j≤T.excess p i:=le_hasSum ha j (fun j _=>h0 j)
  have hsq:HasSum (fun j=>a j^2) (T.excess (2*p) i):=by
    convert hs (2*p) (by omega) using 1
    funext j
    by_cases hj:j=i
    · simp [a,hj]
    · simp only [a,hj,ite_false]
      rw [←pow_mul,Nat.mul_comm]
  have H:=hasSum_le (fun j=>by rw [pow_two];exact mul_le_mul_of_nonneg_left (hb j) (h0 j))
    hsq (ha.mul_right (T.excess p i))
  simpa [pow_two] using H

theorem thermal_phi_le_ratio (T:ThermalTransfer H){i:T.Index}(hi:0<T.value i)
    {p:ℕ}(hp:0<p):twoBoxPhi (T.excess p i)≤1+T.defect p:=by
  have hy:=T.excess_nonneg hi hp
  have hz:=T.excess_nonneg hi (p:=2*p) (by omega)
  have hz2:=thermal_excess_double_le_sq T hi hp
  have hratio:1+T.defect p=(1+T.excess p i)^2/(1+T.excess (2*p) i):=by
    unfold ThermalTransfer.defect ThermalTransfer.excess
    have hP:0<T.value i^p:=pow_pos hi _
    have hZ:0<T.Z (2*p):=T.pos _ (by omega)
    rw [show 1+(T.Z p^2/T.Z (2*p)-1)=T.Z p^2/T.Z (2*p) by ring,
      show 1+(T.Z p/T.value i^p-1)=T.Z p/T.value i^p by ring,
      show 1+(T.Z (2*p)/T.value i^(2*p)-1)=T.Z (2*p)/T.value i^(2*p) by ring,
      show T.value i^(2*p)=(T.value i^p)^2 by rw [Nat.mul_comm 2 p,pow_mul]]
    field_simp [hP.ne',hZ.ne']
  rw [hratio,twoBoxPhi]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  linarith

theorem thermal_ratio_le_square (T:ThermalTransfer H){i:T.Index}(hi:0<T.value i)
    {p:ℕ}(hp:0<p):1+T.defect p≤(1+T.excess p i)^2:=by
  have H:=T.defect_le_excess hi hp
  nlinarith only [H]

theorem thermal_seed_excess_le (T:ThermalTransfer H){i:T.Index}(hi:0<T.value i)
    (htop:∀ j,T.value j≤T.value i){p:ℕ}(hp:0<p)
    (hα:thermalBoxAlpha T p≤(23/1000:ℝ)):
    T.excess p i≤(11635/1000000:ℝ):=by
  have hR:1+T.defect p≤Real.exp (23/1000:ℝ):=by
    rw [←thermalBoxAlpha_exp T hp]
    exact Real.exp_le_exp.mpr hα
  have hy:=T.excess_nonneg hi hp
  have hd:=T.excess_le_defect hi htop hp
  have h2:Real.exp (23/1000:ℝ)<2:=twoBox_seed_exp_upper.trans (by norm_num [twoBoxPhi])
  have hy1:T.excess p i<1:=by linarith only [hR,hd,h2]
  have H:twoBoxPhi (T.excess p i)≤Real.exp (23/1000:ℝ):=(thermal_phi_le_ratio T hi hp).trans hR
  by_contra! h
  have hh:=twoBoxPhi_strictMono (by norm_num : (11635/1000000:ℝ)∈Icc 0 1) ⟨hy,hy1.le⟩ h
  exact (not_lt_of_ge H) (twoBox_seed_exp_upper.trans hh)

theorem thermal_alpha_le_two_tail (T:ThermalTransfer H){i:T.Index}(hi:0<T.value i)
    {p:ℕ}(hp:0<p):thermalBoxAlpha T p≤2*T.excess p i:=by
  have hy:=T.excess_nonneg hi hp
  have hR:=thermal_ratio_le_square T hi hp
  have pR:0<1+T.defect p:=by linarith [T.defect_nonneg hp]
  have h:=Real.log_le_log pR hR
  rw [←thermalBoxAlpha_exp T hp,Real.log_exp,Real.log_pow] at h
  have q:=Real.log_le_sub_one_of_pos (show 0<1+T.excess p i by linarith)
  norm_num at h
  linarith only [h,q]

/-- The genuine spectral trace step used in each spatial direction.
The second equality is the rotation of the same two boxes; it is
not assumed of unrelated transfer matrices automatically. -/
theorem thermal_spatial_excess_step (T:ThermalTransfer H)(U:ThermalTransfer H')
    {i:T.Index}{j:U.Index}(hi:0<T.value i)(hj:0<U.value j)
    (hTopU:∀ l,U.value l≤U.value j){p:ℕ}(hp:0<p)
    (hZ:U.Z p≤(T.Z p)^2)(hZeq:U.Z (2*p)=T.Z (4*p))
    (hy:T.excess p i∈Icc (0:ℝ) (1/10)):
    U.excess p j≤twoBoxRoot (T.excess p i):=by
  have h4:T.value i^(4*p)≤T.Z (4*p):=
    le_hasSum (T.powers _ (by omega)) i (fun l _=>pow_nonneg (T.nonneg l) _)
  have hZp:0≤U.Z p:=(U.pos _ hp).le
  have hlambda:0<T.value i^(4*p):=pow_pos hi _
  have H:1+U.defect p≤(1+T.excess p i)^4:=by
    unfold ThermalTransfer.defect
    rw [show 1+(U.Z p^2/U.Z (2*p)-1)=U.Z p^2/U.Z (2*p) by ring,hZeq]
    calc
      _≤(T.Z p)^4/T.Z (4*p):=by
        apply div_le_div_of_nonneg_right _ (T.pos _ (by omega)).le
        have L:=pow_le_pow_left₀ hZp hZ 2
        simpa only [←pow_mul] using L
      _≤(T.Z p)^4/(T.value i)^(4*p):=div_le_div_of_nonneg_left (pow_nonneg (T.pos _ hp).le _) hlambda h4
      _=_:=by
        unfold ThermalTransfer.excess
        rw [show (1+(T.Z p/T.value i^p-1))=T.Z p/T.value i^p by ring,div_pow,←pow_mul,Nat.mul_comm]
  have sy:0≤twoBoxS (T.excess p i):=twoBoxS_nonneg hy.1
  have s1:=twoBoxS_small hy
  have UY:U.excess p j∈Icc (0:ℝ) 1:=by
    refine ⟨U.excess_nonneg hj hp,?_⟩
    have Q:=U.excess_le_defect hj hTopU hp
    unfold twoBoxS at s1
    linarith only [H,Q,s1]
  have UP:=thermal_phi_le_ratio U hj hp
  have hg:=twoBoxRatio_root sy s1
  have hw:twoBoxPhi (twoBoxRoot (T.excess p i))=(1+T.excess p i)^4:=by
    rw [twoBoxPhi_eq,hg,twoBoxS]
    ring
  by_contra! hh
  have q:=twoBoxPhi_strictMono (twoBoxRoot_mem sy s1) UY hh
  rw [hw] at q
  exact (not_lt_of_ge (UP.trans H)) q

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end
