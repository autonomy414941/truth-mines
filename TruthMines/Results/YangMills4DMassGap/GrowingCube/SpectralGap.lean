/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.GrowingCube.SmallTail
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Thermal.Interval

/-! # Actual growing-spatial-box spectral gaps

At each enlarged spatial box use its own actual positive physical
Wilson transfer and attained top eigenvalue. Its excited power trace
bounds every other eigenvalue ratio (including zero modes).
The native vacuum-orthogonal spectrum theorem then gives the actual
operator gap, not a small-period trace statement on a fixed box. -/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge
open scoped InnerProductSpace

namespace TruthMines.Results.YangMills4DMassGap.GrowingCube

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every actual excited ratio is a nonnegative term of the true
relative power trace, regardless of the size of the other modes. -/
theorem thermal_ratio_pow_le_excess (T : ThermalTransfer H) {i j:T.Index}
    (hi:0<T.value i) (hj:j≠i) {p:ℕ} (hp:0<p) :
    (T.value j/T.value i)^p ≤ T.excess p i := by
  classical
  have hs : HasSum (fun j => if j=i then 0 else (T.value j/T.value i)^p) (T.excess p i) := by
    have he:=hasSum_ite_sub_hasSum ((T.powers p hp).div_const (T.value i^p)) i
    simpa only [ThermalTransfer.excess,div_pow,div_self (pow_pos hi p).ne'] using he
  have H:=le_hasSum hs j (fun a _=>by
    split
    · exact le_rfl
    · exact pow_nonneg (div_nonneg (T.nonneg a) hi.le) _)
  simpa only [ite_eq_right hj] using H

/-- Exact lower logarithmic energy of every nonvacuum positive mode
and the complete physical vacuum-orthogonal spectral interval. -/
theorem thermal_gap_of_exp_tail (T : ThermalTransfer H) {i:T.Index}
    (hi:0<T.value i) {p:ℕ} (hp:0<p) {B:ℝ}
    (h:T.excess p i≤Real.exp (-B)) :
    (∀ j, j≠i → T.value j≤Real.exp (-B/(p:ℝ))*T.value i) ∧
    spectrum ℝ (vacuumRestriction T.op (T.basis i)) ⊆
      Icc 0 (Real.exp (-B/(p:ℝ))*T.value i) ∧
    ∀ j, j≠i → 0<T.value j →
      B/(p:ℝ) ≤ -Real.log (T.value j/T.value i) := by
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp
  have hExp : (Real.exp (-B/(p:ℝ)))^p=Real.exp (-B) := by
    rw [←Real.exp_nat_mul]
    congr 1
    field_simp
  have hr (j:T.Index) (hj:j≠i) : T.value j/T.value i≤Real.exp (-B/(p:ℝ)) := by
    apply (pow_le_pow_iff_left₀ (div_nonneg (T.nonneg j) hi.le)
      (Real.exp_pos _).le hp.ne').mp
    rw [hExp]
    exact (thermal_ratio_pow_le_excess T hi hj hp).trans h
  have hr' (j:T.Index) (hj:j≠i) : T.value j≤Real.exp (-B/(p:ℝ))*T.value i :=
    (div_le_iff₀ hi).mp (hr j hj)
  refine ⟨hr',T.vacuum_interval i (by positivity) hr',?_⟩
  intro j hj hjp
  have hh := Real.strictMonoOn_log.monotoneOn
    (show T.value j/T.value i ∈ Ioi 0 from div_pos hjp hi)
    (show Real.exp (-B/(p:ℝ))∈Ioi 0 from Real.exp_pos _) (hr j hj)
  rw [Real.log_exp] at hh
  rw [neg_div] at hh
  simpa only [neg_neg] using neg_le_neg hh

/-- The physical gap assertion uses the actual vacuum-orthogonal transfer
spectrum and its positive excited eigenvalues (zero eigenvalues need no log). -/
def actualCubeGap (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β) (m:ℝ) : Prop :=
  let T:=transfer N (twoBoxStage p 0) hβ
  let i:=wilsonTop N (twoBoxStage p 0) hβ
  spectrum ℝ (vacuumRestriction T.op (T.basis i)) ⊆ Icc 0 (Real.exp (-m)*T.value i) ∧
    ∀ j,j≠i→0<T.value j→m≤ -Real.log (T.value j/T.value i)

theorem actualCubeGap_of_tail (N p:ℕ)[NeZero p]{β:ℝ}(hβ:0≤β)
    {m:ℝ} (h:wilsonTwoBoxTail N p hβ≤Real.exp (-(m*(p:ℝ)))) :
    actualCubeGap N p hβ m := by
  let T:=transfer N (twoBoxStage p 0) hβ
  let i:=wilsonTop N (twoBoxStage p 0) hβ
  have hp:=NeZero.pos p
  have hpR:0<(p:ℝ):=by exact_mod_cast hp
  have ht:T.excess p i≤Real.exp (-(m*(p:ℝ))):=h
  obtain ⟨_,hsp,hlog⟩:=thermal_gap_of_exp_tail T (wilsonTop_pos N (twoBoxStage p 0) hβ) hp ht
  have he:m*(p:ℝ)/(p:ℝ)=m:=mul_div_cancel_right₀ _ hpR.ne'
  have hneg:-(m*(p:ℝ))/(p:ℝ)=-m:=by rw [neg_div,he]
  rw [hneg] at hsp
  rw [he] at hlog
  exact ⟨hsp,hlog⟩

/-- Uniform positive physical transfer gap below the established weak
entry threshold. The constant is the genuine positive native barrier
rate; no stronger first-doubling seed is inferred from this threshold. -/
theorem wilson_growingCube_uniform_gap :
    ∃ c:ℝ,0<c ∧ ∀ (N L:ℕ)[NeZero L]{β:ℝ}(hβ:0≤β),
      wilsonTwoBoxAlpha N L hβ≤(23/1000:ℝ) → ∀ k:ℕ,
      actualCubeGap N (2^k*L) hβ (c/(L:ℝ)) := by
  obtain ⟨s,hs,hfix⟩:=exists_twoBoxBarrier
  let b:ℝ:=11635/1000000
  have hb:0<b:=by norm_num [b]
  have hbs:b<s:=by dsimp [b];linarith [hs.1]
  have hs0:0<s:=hb.trans hbs
  let c:=Real.log (s/b)
  have hc:0<c:=Real.log_pos ((one_lt_div hb).mpr hbs)
  refine ⟨c,hc,?_⟩
  intro N L _ β hβ h k
  have ht:=wilsonTwoBoxTail_iterate N L hβ hs hfix h k
  have he:(b/s)^((2:ℕ)^k)=Real.exp (-c*(2:ℝ)^k):=by
    rw [show -c=Real.log (b/s) by dsimp [c];rw [←Real.log_inv,inv_div]]
    calc
      _=Real.exp ((((2:ℕ)^k:ℕ):ℝ)*Real.log (b/s)):=by
        rw [Real.exp_nat_mul,Real.exp_log (div_pos hb hs0)]
      _=_:=by congr 1;push_cast;ring
  change wilsonTwoBoxTail N (2^k*L) hβ≤s*(b/s)^((2:ℕ)^k) at ht
  rw [he] at ht
  apply actualCubeGap_of_tail
  have hscale:c/(L:ℝ)*((2^k*L:ℕ):ℝ)=c*(2:ℝ)^k:=by
    push_cast
    have hL:((L:ℕ):ℝ)≠0:=by exact_mod_cast (NeZero.ne L)
    field_simp
  rw [hscale,←neg_mul]
  exact ht.trans (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [hs.2]))

/-- Strong-rate version at every enlarged spatial cube, with the precise
first-enlarged-box small-tail seed. The bound is strictly greater than
0.845/L even as the spatial side grows without bound. -/
theorem wilson_growingCube_strong_gap (N L:ℕ)[NeZero L]{β:ℝ}(hβ:0≤β)
    (hseed:wilsonTwoBoxTail N (2*L) hβ≤(2562/1000000:ℝ)) (k:ℕ) :
    let p:=2^(k+1)*L
    let m:ℝ:=(Real.log 72+(169/200)*(2:ℝ)^(k+1))/(p:ℝ)
    (169/200:ℝ)/(L:ℝ)<m ∧
    wilsonTwoBoxAlpha N p hβ≤(1/36:ℝ)*Real.exp (-(169/200)*(2:ℝ)^(k+1)) ∧
    actualCubeGap N p hβ m := by
  let p:=2^(k+1)*L
  let rate:ℝ:=(169/200)*(2:ℝ)^(k+1)
  let B:=Real.log 72+rate
  let m:=B/(p:ℝ)
  have hp:0<p:=by dsimp [p];exact Nat.mul_pos (pow_pos (by decide : 0<(2:ℕ)) _) (NeZero.pos L)
  have hpR:0<(p:ℝ):=by exact_mod_cast hp
  have htail:=wilsonTwoBoxTail_strong_iterate N L hβ hseed k
  have hExp:Real.exp (-B)=(1/72:ℝ)*Real.exp (-rate):=by
    dsimp only [B]
    rw [neg_add,Real.exp_add,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<72),one_div]
  have hl:0<Real.log 72:=Real.log_pos (by norm_num)
  have hrate:rate/(p:ℝ)=(169/200:ℝ)/(L:ℝ):=by
    dsimp [rate,p];push_cast;field_simp
  have hm:(169/200:ℝ)/(L:ℝ)<m:=by
    dsimp only [m,B]
    rw [add_div,hrate]
    linarith [div_pos hl hpR]
  have ha := wilsonTwoBoxAlpha_le N p hβ
  have ha' : wilsonTwoBoxAlpha N p hβ≤(1/36:ℝ)*Real.exp (-rate):=by
    have ht:wilsonTwoBoxTail N p hβ≤(1/72:ℝ)*Real.exp (-rate):=by
      simpa only [p,rate,←neg_mul] using htail
    linarith only [ha,ht]
  have hg:actualCubeGap N p hβ m:=by
    apply actualCubeGap_of_tail
    rw [show m*(p:ℝ)=B by dsimp [m];exact div_mul_cancel₀ _ hpR.ne',hExp]
    simpa only [p,rate,←neg_mul] using htail
  exact ⟨hm,by simpa only [rate,←neg_mul] using ha',hg⟩

/-- The original small-region initial tail suffices for the strong gap. -/
theorem wilson_growingCube_strong_gap_of_small (N L:ℕ)[NeZero L]{β:ℝ}(hβ:0≤β)
    (hsmall:wilsonTwoBoxTail N L hβ≤(26/10000:ℝ)) (k:ℕ) :
    let p:=2^(k+1)*L
    let m:ℝ:=(Real.log 72+(169/200)*(2:ℝ)^(k+1))/(p:ℝ)
    (169/200:ℝ)/(L:ℝ)<m ∧
    wilsonTwoBoxAlpha N p hβ≤(1/36:ℝ)*Real.exp (-(169/200)*(2:ℝ)^(k+1)) ∧
    actualCubeGap N p hβ m :=
  wilson_growingCube_strong_gap N L hβ (first_enlarged_seed_of_small N L hβ hsmall) k

end TruthMines.Results.YangMills4DMassGap.GrowingCube
