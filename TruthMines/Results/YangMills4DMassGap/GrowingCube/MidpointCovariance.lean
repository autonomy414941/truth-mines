/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.RenyiAngleActualWilson

/-! # Minimum of the actual thermal covariance at half period

The paired Lehmann summands (i,j) and (j,i) have their minimum at
the midpoint by the arithmetic-geometric mean inequality. All zero
eigenvalues are included without taking logarithms. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace TruthMines.Results.YangMills4DMassGap.GrowingCube

open TruthMines.Core.MeasureTheory.GaugeTheory WilsonTransfer WilsonThermal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.RenyiAngle
open _root_.MeasureTheory Filter Set Finset
open scoped BigOperators InnerProductSpace

private theorem midpoint_power {x y : ℝ} (hx : 0≤x) (hy : 0≤y) {m n : ℕ}
    (hn : n≤2*m) :
    2*(x^m*y^m)≤x^(2*m-n)*y^n+y^(2*m-n)*x^n := by
  let a:=x^(2*m-n)*y^n
  let b:=y^(2*m-n)*x^n
  let c:=x^m*y^m
  have hab : a*b=c^2 := by
    dsimp [a,b,c]
    calc
      _=(x^(2*m-n)*x^n)*(y^(2*m-n)*y^n):=by ring
      _=(x^m*y^m)^2:=by
        rw [←pow_add,←pow_add,Nat.sub_add_cancel hn,pow_mul,pow_mul]
        ring
  have ha:0≤a:=by dsimp [a];positivity
  have hb:0≤b:=by dsimp [b];positivity
  have hc:0≤c:=by dsimp [c];positivity
  have hs:(2*c)^2≤(a+b)^2:=by nlinarith [sq_nonneg (a-b)]
  exact (sq_le_sq₀ (by positivity : 0≤2*c) (add_nonneg ha hb)).mp hs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The true connected Lehmann covariance, for a self-adjoint insertion,
is minimized at the opposite slice. -/
theorem thermal_midpoint_covariance_le (T : ThermalTransfer H)
    {p m n : ℕ} (hp : p=2*m+2) (hm : 0<m) (hn : 2+n<p)
    (A : H→L[ℂ]H) (hA : IsSelfAdjoint A) :
    (T.covariance p 1 m A).re≤(T.covariance p 1 n A).re := by
  have hm' : 2+m<p:=by omega
  have hmid := (T.lehmann (w:=1) (p:=p) (n:=m) (by omega) A).1
  have hn' := (T.lehmann (w:=1) (p:=p) (n:=n) (by omega) A).1
  have hswap : HasSum (fun ij : T.Index×T.Index => T.weight p 1 n A (ij.2,ij.1))
      (T.pair p 1 n A).re := by
    exact (Equiv.prodComm T.Index T.Index).hasSum_iff.mpr hn'
  have hpow (ij:T.Index×T.Index) : 2*T.weight p 1 m A ij ≤
      T.weight p 1 n A ij+T.weight p 1 n A (ij.2,ij.1) := by
    rcases ij with ⟨i,j⟩
    have hinner : ‖⟪T.basis i,A (T.basis j)⟫_ℂ‖=‖⟪T.basis j,A (T.basis i)⟫_ℂ‖ := by
      rw [← A.adjoint_inner_left, hA.adjoint_eq, norm_inner_symm]
    have hz:=T.pos p (by omega)
    have hh:=midpoint_power (T.nonneg i) (T.nonneg j) (m:=m) (n:=n) (by omega)
    simp only [ThermalTransfer.weight,hinner,
      show p-(2*1+m)=m by omega,show p-(2*1+n)=2*m-n by omega]
    have ht := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hh hz.le) (sq_nonneg ‖⟪T.basis j,A (T.basis i)⟫_ℂ‖)
    convert ht using 1 <;> ring
  have h := hasSum_le hpow (hmid.mul_left 2) (hn'.add hswap)
  rw [T.covariance_eq (w:=1) (p:=p) (n:=m) (by omega) A,T.covariance_eq (w:=1) (p:=p) (n:=n) (by omega) A,Complex.sub_re,Complex.sub_re]
  linarith

variable {S : Fin 3→ℕ} [∀ j,NeZero (S j)] {N p : ℕ} [NeZero p]
local notation "Box" => (Fin.cons p S : Fin 4→ℕ)
variable [∀ i : Fin 4,NeZero ((Fin.cons p S : Fin 4→ℕ) i)]

omit [NeZero p] in
private theorem centered_score_cont (b:ℝ) (t:ZMod p) :
    Continuous (centeredOriginalScore (S:=S) (N:=N) b t) := by
  unfold centeredOriginalScore
  exact (continuous_originalSlabScore t).sub continuous_const

omit [NeZero p] in
private theorem centered_score_shift (b:ℝ) (t τ:ZMod p) (U:GaugeConfig N Box) :
    centeredOriginalScore (S:=S) (N:=N) (p:=p) b t (timeShiftConfig τ U)=centeredOriginalScore (S:=S) (N:=N) (p:=p) b (t+τ) U := by
  simp only [centeredOriginalScore,originalSlabScore_shift]

omit [NeZero p] in
/-- Actual covariance depends on the difference of its periodic time indices. -/
theorem original_centered_pair (b:ℝ) (s t:ZMod p) :
    (∫ U,centeredOriginalScore (S:=S) (N:=N) b s U*
      centeredOriginalScore (S:=S) (N:=N) (p:=p) b t U ∂wilsonMeasure N Box b)=
      originalScoreCovariance (S:=S) (N:=N) b (t-s) := by
  have h := wilsonExpectation_timeShiftConfig (N:=N) (L:=Box) b s
    (fun U=>centeredOriginalScore (S:=S) (N:=N) (p:=p) b 0 U*centeredOriginalScore (S:=S) (N:=N) (p:=p) b (t-s) U)
  simp_rw [centered_score_shift,zero_add,sub_add_cancel] at h
  simpa only [integral_wilsonMeasure,originalScoreCovariance] using h

omit [NeZero p] in
theorem original_covariance_neg (b:ℝ) (t:ZMod p) :
    originalScoreCovariance (S:=S) (N:=N) b (-t)=originalScoreCovariance (S:=S) (N:=N) (p:=p) b t := by
  have h:=original_centered_pair (S:=S) (N:=N) b t 0
  rw [zero_sub] at h
  rw [←h,originalScoreCovariance]
  congr 1
  funext U
  ring

omit [NeZero p] in
/-- The same actual covariance at zero separation dominates every lag,
by translation invariance and the elementary squared-difference inequality. -/
theorem original_covariance_le_zero (b:ℝ) (t:ZMod p) :
    originalScoreCovariance (S:=S) (N:=N) b t≤originalScoreCovariance (S:=S) (N:=N) (p:=p) b 0 := by
  let f:=centeredOriginalScore (S:=S) (N:=N) (p:=p) b 0
  let g:=centeredOriginalScore (S:=S) (N:=N) b t
  let μ:=wilsonMeasure N Box b
  have hf:Continuous f:=centered_score_cont (N:=N) (S:=S) (p:=p) b 0
  have hg:Continuous g:=centered_score_cont (N:=N) (S:=S) (p:=p) b t
  have hff:Integrable (fun U=>f U*f U) μ:=(hf.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgg:Integrable (fun U=>g U*g U) μ:=(hg.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfg:Integrable (fun U=>f U*g U) μ:=(hf.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := integral_mono (hfg.const_mul 2) (hff.add hgg)
    (fun U=>by dsimp; nlinarith [sq_nonneg (f U-g U)])
  change (∫ U,2*(f U*g U) ∂μ)≤(∫ U,f U*f U+g U*g U ∂μ) at h
  rw [integral_const_mul,integral_add hff hgg] at h
  have he:(∫ U,g U*g U ∂μ)=originalScoreCovariance (S:=S) (N:=N) (p:=p) b 0:=by
    simpa only [g,μ,sub_self] using original_centered_pair (S:=S) (N:=N) b t t
  rw [he] at h
  change 2*originalScoreCovariance (S:=S) (N:=N) b t≤
    originalScoreCovariance (S:=S) (N:=N) (p:=p) b 0+originalScoreCovariance (S:=S) (N:=N) (p:=p) b 0 at h
  linarith

private theorem finEquiv_val (j:Fin p) : (ZMod.finEquiv p j).val=j.val := by
  cases p with
  | zero => exact Fin.elim0 j
  | succ n => rfl

/-- True opposite-slice covariance bound at *every* lag, including the
zero lag and the last periodic lag not covered directly by the Lehmann API. -/
theorem original_midpoint_covariance_le {b:ℝ} (hb:0<b) {m:ℕ}
    (hp:p=2*m+2) (hm:0<m) (t:ZMod p) :
    originalScoreCovariance (S:=S) (N:=N) b ((m+1:ℕ):ZMod p)≤originalScoreCovariance (S:=S) (N:=N) (p:=p) b t := by
  let j0:Fin p:=⟨m+1,by omega⟩
  have hj0:ZMod.finEquiv p j0=((m+1:ℕ):ZMod p):=by
    apply ZMod.val_injective p
    rw [finEquiv_val,ZMod.val_natCast_of_lt (by omega : m+1<p)]
  have hmid (j:Fin p) (hj:0<j.val) (hj':j.val+1<p) :
      originalScoreCovariance (S:=S) (N:=N) b ((m+1:ℕ):ZMod p)≤
      originalScoreCovariance (S:=S) (N:=N) (p:=p) b (ZMod.finEquiv p j) := by
    let T:=transfer N S hb.le
    let A:=insertedWilsonSlabTransfer (S:=S) (N:=N) b slabScore
    have h:=thermal_midpoint_covariance_le T hp hm (n:=j.val-1) (by omega) A
      (inserted_slabScore_selfAdjoint hb)
    have h0:=originalScoreCovariance_eq_thermal (N:=N) (S:=S) hb j0 (by dsimp [j0];omega) (by dsimp [j0];omega)
    have h1:=originalScoreCovariance_eq_thermal (N:=N) (S:=S) hb j hj hj'
    change T.covariance p 1 (j0.val-1) A = _ at h0
    change T.covariance p 1 (j.val-1) A = _ at h1
    rw [show j0.val-1=m by rfl,hj0] at h0
    rw [h0,h1,Complex.ofReal_re,Complex.ofReal_re] at h
    exact h
  by_cases ht:t=0
  · rw [ht]
    exact original_covariance_le_zero (S:=S) (N:=N) b _
  have htval:0<t.val:=ZMod.val_pos.mpr ht
  by_cases htlast:t.val+1<p
  · let j:Fin p:=⟨t.val,ZMod.val_lt t⟩
    have hj:ZMod.finEquiv p j=t:=by
      apply ZMod.val_injective p
      rw [finEquiv_val]
    rw [←hj]
    exact hmid j htval htlast
  · have ht':t=-1:=by
      have htval':t.val=p-1:=by have:=ZMod.val_lt t;omega
      apply ZMod.val_injective p
      rw [htval']
      have : Fact (1<p):=⟨by omega⟩
      rw [ZMod.neg_val,ite_eq_right (one_ne_zero : (1:ZMod p)≠0),ZMod.val_one]
    rw [ht',original_covariance_neg (S:=S) (N:=N)]
    let j:Fin p:=⟨1,by omega⟩
    have hj:ZMod.finEquiv p j=(1:ZMod p):=by
      apply ZMod.val_injective p
      rw [finEquiv_val]
      have : Fact (1<p):=⟨by omega⟩
      simp [j,ZMod.val_one]
    rw [←hj]
    exact hmid j (by dsimp [j];omega) (by dsimp [j];omega)

end TruthMines.Results.YangMills4DMassGap.GrowingCube
