/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.GrowingCube.Interface
public import Mathlib.Analysis.MeanInequalities

/-! # Integer-time spectral moment comparisons for the subbox closure

The nonnegative genuine transfer spectrum supplies both the full trace
and the top-normalized excited trace on all integer multiples of a
fixed base period. The power comparison and Hölder interpolation
include the zero eigenvalues and infinite sums. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped BigOperators InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Results.YangMills4DMassGap.ContinuumBridge

namespace TruthMines.Results.YangMills4DMassGap.SubboxThreshold

/-- Nonnegative summable moments satisfy the decreasing power-mean
comparison, expressed without roots in the final result. -/
theorem moment_power_comparison {ι:Type*} (x:ι→ℝ) (hx:∀i,0≤x i)
    {s t:ℕ} (hs:0<s) (hst:s≤t) {A B:ℝ}
    (hA:HasSum (fun i=>x i^s) A) (hB:HasSum (fun i=>x i^t) B) :
    B^s≤A^t := by
  have ht:0<t:=hs.trans_le hst
  have hA0:0≤A:=hA.nonneg fun i=>pow_nonneg (hx i) _
  have hB0:0≤B:=hB.nonneg fun i=>pow_nonneg (hx i) _
  by_cases hAeq:A=0
  · have hz (i:ι):x i=0:=by
      have hle:=le_hasSum hA i (fun j _=>pow_nonneg (hx j) s)
      rw [hAeq] at hle
      by_contra hi
      exact (not_le_of_gt (pow_pos (lt_of_le_of_ne (hx i) (Ne.symm hi)) s)) hle
    have hBeq:B=0:=hB.unique (by simpa only [hz,zero_pow ht.ne'] using (hasSum_zero:HasSum (fun _ : ι=>(0:ℝ)) 0))
    simp [hAeq,hBeq,hs.ne',ht.ne']
  have hApos:0<A:=lt_of_le_of_ne hA0 (Ne.symm hAeq)
  let R:=A^(1/(s:ℝ))
  have hR0:0<R:=Real.rpow_pos_of_pos hApos _
  have hsR:0<(s:ℝ):=by exact_mod_cast hs
  have hRpow:R^s=A:=by
    dsimp [R]
    rw [←Real.rpow_natCast,←Real.rpow_mul hA0,one_div_mul_cancel hsR.ne',Real.rpow_one]
  have hxi (i:ι):x i≤R:=
    (pow_le_pow_iff_left₀ (hx i) hR0.le hs.ne').mp
      (hRpow.symm ▸ le_hasSum hA i (fun j _=>pow_nonneg (hx j) s))
  have hcompare:B≤R^t:=by
    have h:=hasSum_le (fun i=>show x i^t≤R^(t-s)*x i^s from by
      calc
        x i^t=x i^(t-s)*x i^s:=by rw [←pow_add,show t-s+s=t by omega]
        _≤R^(t-s)*x i^s:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx i) (hxi i) (t-s)) (pow_nonneg (hx i) _))
      hB (hA.mul_left (R^(t-s)))
    rw [←hRpow,←pow_add,show t-s+s=t by omega] at h
    exact h
  have h:=pow_le_pow_left₀ hB0 hcompare s
  rw [←pow_mul,Nat.mul_comm t s,pow_mul,hRpow] at h
  exact h

/-- The ordinary Hölder interpolation of three integer-time moments,
in an exact denominator-free inequality. -/
theorem moment_holder_comparison {ι:Type*} (x:ι→ℝ) (hx:∀i,0≤x i)
    {m n v:ℕ} (hm:0<m) (hmn:m<n) (hnv:n<v)
    {E Y V:ℝ} (hE:HasSum (fun i=>x i^m) E)
    (hY:HasSum (fun i=>x i^n) Y) (hV:HasSum (fun i=>x i^v) V) :
    Y^(v-m)≤E^(v-n)*V^(n-m) := by
  let a:ℝ:=((v-n:ℕ):ℝ)/((v-m:ℕ):ℝ)
  let b:ℝ:=((n-m:ℕ):ℝ)/((v-m:ℕ):ℝ)
  have hd:0<((v-m:ℕ):ℝ):=by exact_mod_cast (show 0<v-m by omega)
  have ha:0<a:=by dsimp [a];exact div_pos (by exact_mod_cast (show 0<v-n by omega)) hd
  have hb:0<b:=by dsimp [b];exact div_pos (by exact_mod_cast (show 0<n-m by omega)) hd
  have hab:a+b=1:=by
    dsimp [a,b]
    rw [←add_div,←Nat.cast_add,show v-n+(n-m)=v-m by omega,div_self hd.ne']
  have hpq:(a⁻¹).HolderConjugate (b⁻¹):=Real.HolderConjugate.inv_inv ha hb hab
  let f (i:ι):ℝ:=x i^((m:ℝ)*a)
  let g (i:ι):ℝ:=x i^((v:ℝ)*b)
  have hf (i:ι):f i^(a⁻¹)=x i^m:=by
    dsimp [f]
    rw [←Real.rpow_mul (hx i),mul_assoc,mul_inv_cancel₀ ha.ne',mul_one,Real.rpow_natCast]
  have hg (i:ι):g i^(b⁻¹)=x i^v:=by
    dsimp [g]
    rw [←Real.rpow_mul (hx i),mul_assoc,mul_inv_cancel₀ hb.ne',mul_one,Real.rpow_natCast]
  have hfg (i:ι):f i*g i=x i^n:=by
    dsimp [f,g]
    rw [←Real.rpow_add_of_nonneg (hx i) (by positivity) (by positivity)]
    have he:(m:ℝ)*a+(v:ℝ)*b=(n:ℝ):=by
      dsimp [a,b]
      rw [Nat.cast_sub hnv.le,Nat.cast_sub hmn.le,Nat.cast_sub (hmn.le.trans hnv.le)]
      have hden:(v:ℝ)-(m:ℝ)≠0:=by exact sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt (hmn.trans hnv)))
      field_simp
      ring
    rw [he,Real.rpow_natCast]
  have hf_sum:HasSum (fun i=>f i^(a⁻¹)) E:=hE.congr_fun hf
  have hg_sum:HasSum (fun i=>g i^(b⁻¹)) V:=hV.congr_fun hg
  have h : (∑'i,f i*g i)≤(∑'i,f i^(a⁻¹))^(1/a⁻¹)*(∑'i,g i^(b⁻¹))^(1/b⁻¹) := Real.inner_le_Lp_mul_Lq_tsum_of_nonneg hpq
    (fun i=>Real.rpow_nonneg (hx i) _) (fun i=>Real.rpow_nonneg (hx i) _)
    hf_sum.summable hg_sum.summable
  simp_rw [hfg] at h
  rw [hY.tsum_eq,hf_sum.tsum_eq,hg_sum.tsum_eq,one_div,inv_inv,one_div,inv_inv] at h
  have hE0:0≤E:=hE.nonneg fun i=>pow_nonneg (hx i) _
  have hV0:0≤V:=hV.nonneg fun i=>pow_nonneg (hx i) _
  have hY0:0≤Y:=hY.nonneg fun i=>pow_nonneg (hx i) _
  have hpow:=pow_le_pow_left₀ hY0 h (v-m)
  rw [mul_pow,←Real.rpow_mul_natCast hE0,←Real.rpow_mul_natCast hV0] at hpow
  have ha':a*((v-m:ℕ):ℝ)=((v-n:ℕ):ℝ):=div_mul_cancel₀ _ hd.ne'
  have hb':b*((v-m:ℕ):ℝ)=((n-m:ℕ):ℝ):=div_mul_cancel₀ _ hd.ne'
  rw [ha',hb',Real.rpow_natCast,Real.rpow_natCast] at hpow
  exact hpow

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Actual full spectral moments on a fixed spatial box. -/
theorem scaled_trace_power_comparison (T:ThermalTransfer H) {d s t:ℕ}
    (hd:0<d)(hs:0<s)(hst:s≤t):
    (T.Z (d*t))^s≤(T.Z (d*s))^t := by
  apply moment_power_comparison (fun i=>T.value i^d) (fun i=>pow_nonneg (T.nonneg i) d) hs hst
  · simpa only [pow_mul] using T.powers (d*s) (Nat.mul_pos hd hs)
  · simpa only [pow_mul] using T.powers (d*t) (Nat.mul_pos hd (hs.trans_le hst))

private def excitedBase (T:ThermalTransfer H) (i:T.Index) (d:ℕ) (j:T.Index) : ℝ := by
  classical
  exact if j=i then 0 else (T.value j/T.value i)^d

private theorem excitedBase_nonneg (T:ThermalTransfer H) (i:T.Index) (d:ℕ)
    (hi:0<T.value i) (j:T.Index) : 0≤excitedBase T i d j := by
  classical
  unfold excitedBase
  split
  · exact le_rfl
  · exact pow_nonneg (div_nonneg (T.nonneg j) hi.le) d

private theorem scaled_excited_moment (T:ThermalTransfer H) {i:T.Index}
    (hi:0<T.value i) {d t:ℕ}(hd:0<d)(ht:0<t):
    HasSum (fun j=> (excitedBase T i d j)^t)
      (T.excess (d*t) i):=by
  classical
  have h:=hasSum_ite_sub_hasSum ((T.powers (d*t) (Nat.mul_pos hd ht)).div_const (T.value i^(d*t))) i
  refine (by
    simpa only [ThermalTransfer.excess,div_pow,div_self (pow_pos hi (d*t)).ne'] using h : 
    HasSum (fun j=>if j=i then 0 else (T.value j/T.value i)^(d*t)) (T.excess (d*t) i)).congr_fun ?_
  intro j
  unfold excitedBase
  by_cases hj:j=i <;> simp [hj,ht.ne',pow_mul]

/-- Rule R1 for the actual relative excited moments. -/
theorem scaled_tail_power_comparison (T:ThermalTransfer H) {i:T.Index}
    (hi:0<T.value i) {d s t:ℕ}(hd:0<d)(hs:0<s)(hst:s≤t):
    (T.excess (d*t) i)^s≤(T.excess (d*s) i)^t :=
  moment_power_comparison (excitedBase T i d)
    (excitedBase_nonneg T i d hi) hs hst
    (scaled_excited_moment T hi hd hs) (scaled_excited_moment T hi hd (hs.trans_le hst))

/-- The actual log-convexity input to the sharper spatial update R2'. -/
theorem scaled_tail_holder (T:ThermalTransfer H) {i:T.Index}
    (hi:0<T.value i) {d m n v:ℕ}(hd:0<d)(hm:0<m)(hmn:m<n)(hnv:n<v):
    (T.excess (d*n) i)^(v-m)≤(T.excess (d*m) i)^(v-n)*(T.excess (d*v) i)^(n-m) :=
  moment_holder_comparison (excitedBase T i d)
    (excitedBase_nonneg T i d hi) hm hmn hnv
    (scaled_excited_moment T hi hd hm) (scaled_excited_moment T hi hd (hm.trans hmn))
    (scaled_excited_moment T hi hd (hm.trans (hmn.trans hnv)))

end TruthMines.Results.YangMills4DMassGap.SubboxThreshold
