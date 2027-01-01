/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.DyadicCascadeEnvelope
import all TruthMines.Results.YangMills4DMassGap.DyadicCascadeWeight
import Mathlib.Tactic

/-! # Local diffusive spectral-mass window

The cumulative mass bound is required only below the finite scaled
cutoff T. Dyadic shells intersect the actual truncated interval; the
factorial majorant is chosen for the supplied polynomial exponent.
This does not impose any bound on spectral mass outside that window.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Finset Polynomial MeasureTheory

namespace TruthMines.Results.YangMills4DMassGap

def cascadeShellPowerConstant (c ε:ℝ)(m:ℕ):ℝ:=
  2*(Nat.factorial (2*m):ℝ)/(ε*Real.sqrt c/4)^(2*m)

private theorem shellPower_nonneg {c ε:ℝ}(hc:0<c)(hε:0<ε)(m:ℕ):
    0≤cascadeShellPowerConstant c ε m:=by unfold cascadeShellPowerConstant;positivity

private theorem shell_square_power {c ε L:ℝ}(hc:0<c)(hε:0<ε)(hL:0<L)
    (hscale:c/L^2≤1/2){K k:ℕ}(hK:cascadeFirstCap c L K)(hk:k≤K)
    {s:ℝ}(hs:cascadeDelta c L k≤s)(hs':s≤1)(m:ℕ):
    |(cascadePolynomial c ε L K).eval (1-s)|^2 ≤
      cascadeShellPowerConstant c ε m/((2:ℝ)^k)^m:=by
  have hs0:=(cascadeDelta_positive hc hL k).le.trans hs
  let a:=ε*Real.sqrt c/4
  have ha:0<a:=by dsimp [a];positivity
  let y:=a*(Real.sqrt 2)^k
  have hy:0<y:=by dsimp [y];positivity
  have H:=cascadePolynomial_abs_le_shell hc hL ε hk (q:=1-s) (by linarith) (by linarith)
  have H1:=cascadePolynomial_abs_le_one hc hL ε K (q:=1-s) (by linarith) (by linarith)
  have H2:y≤(cascadeDegree ε L k:ℝ)*Real.sqrt (cascadeDelta c L k):=
    cascade_shell_exponent hc hε hL hscale hK hk
  have He:Real.exp (-(cascadeDegree ε L k:ℝ)*Real.sqrt (cascadeDelta c L k))≤Real.exp (-y):=
    Real.exp_le_exp.mpr (by linarith)
  have H3:Real.exp (-y)≤(Nat.factorial (2*m):ℝ)/y^(2*m):=by
    have hp:=Real.pow_div_factorial_le_exp y hy.le (2*m)
    rw [Real.exp_neg]
    calc
      _≤(y^(2*m)/(Nat.factorial (2*m):ℝ))⁻¹:=inv_anti₀ (by positivity) hp
      _=_:=by rw [inv_div]
  calc
    _≤|(cascadePolynomial c ε L K).eval (1-s)|:=by
      nlinarith [abs_nonneg ((cascadePolynomial c ε L K).eval (1-s))]
    _≤2*Real.exp (-y):=H.trans (mul_le_mul_of_nonneg_left He (by norm_num))
    _≤2*((Nat.factorial (2*m):ℝ)/y^(2*m)):=mul_le_mul_of_nonneg_left H3 (by norm_num)
    _=_:=by
      unfold cascadeShellPowerConstant
      change _=2*(Nat.factorial (2*m):ℝ)/a^(2*m)/((2:ℝ)^k)^m
      dsimp [y]
      rw [mul_pow,pow_mul ((Real.sqrt 2)^k) 2 m,sqrtTwo_pow_sq]
      ring

private theorem local_mass_scaled {c L M T:ℝ}(_hc:0<c)(hL:0<L)(hM:0≤M)
    (n:ℕ)(ν:Measure ℝ)
    (hm:∀s∈Icc (0:ℝ) 1,L^2*s≤T→ν.real (Icc 0 s)≤M/L*(1+L^2*s)^n)
    (j:ℕ){s:ℝ}(hs:s∈Icc (0:ℝ) 1)(hT:L^2*s≤T)(hraw:s≤c*4^j/L^2):
    L*ν.real (Icc 0 s)≤M*(1+c)^n*((2:ℝ)^j)^(2*n):=by
  have hraw':L^2*s≤c*4^j:=by
    nlinarith [(le_div_iff₀ (sq_pos_of_pos hL)).mp hraw]
  have h4:(1:ℝ)≤4^j:=one_le_pow₀ (by norm_num)
  have hpow:1+L^2*s≤(1+c)*4^j:=by nlinarith only [hraw',h4]
  calc
    _≤L*(M/L*(1+L^2*s)^n):=mul_le_mul_of_nonneg_left (hm s hs hT) hL.le
    _=M*(1+L^2*s)^n:=by field_simp [hL.ne']
    _≤M*((1+c)*4^j)^n:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity [hs.1]) hpow n) hM
    _=_:=by
      rw [mul_pow,show (4:ℝ)^j=((2:ℝ)^j)^2 by rw [←pow_mul,mul_comm j 2,pow_mul];norm_num,
        pow_mul ((2:ℝ)^j) 2 n]
      ring

def cascadeLocalWindowConstant (c ε:ℝ)(n:ℕ):ℝ:=
  (1+c)^n*(1+2*(2:ℝ)^(2*n)*cascadeShellPowerConstant c ε (2*n+1))

/-- The truncated integral is bounded with the corrected L factor.
Only scales s inside the finite window L²s≤T are used in the mass
hypothesis. The exponent n may be any nonnegative integer. -/
theorem cascade_local_window_weight {c ε L M T:ℝ}
    (hc:0<c)(hε:0<ε)(hL:0<L)(hM:0≤M)(hT:0≤T)(hscale:c/L^2≤1/2)
    {K:ℕ}(hK:cascadeFirstCap c L K)(n:ℕ)(ν:Measure ℝ)[IsFiniteMeasure ν]
    (hm:∀s∈Icc (0:ℝ) 1,L^2*s≤T→ν.real (Icc 0 s)≤M/L*(1+L^2*s)^n):
    L*(∫s in Icc (0:ℝ) (min (1/2) (T/L^2)),
      |(cascadePolynomial c ε L K).eval (1-s)|^2 ∂ν)≤
        M*cascadeLocalWindowConstant c ε n:=by
  classical
  let cut:=min (1/2:ℝ) (T/L^2)
  let μ:=ν.restrict (Icc (0:ℝ) cut)
  let G:ℝ→ℝ:=fun s=>|(cascadePolynomial c ε L K).eval (1-s)|^2
  let B:=cascadeShellPowerConstant c ε (2*n+1)
  let D:=M*(1+c)^n
  let R:=range (K+1)
  have hcut:0≤cut:=le_min (by norm_num) (by positivity)
  have hcut1:cut≤1:=(min_le_left _ _).trans (by norm_num)
  have hcutT:L^2*cut≤T:=by
    have H:cut≤T/L^2:=min_le_right _ _
    nlinarith [(le_div_iff₀ (sq_pos_of_pos hL)).mp H]
  let base:ℝ→ℝ:=(Icc 0 (cascadeDelta c L 0)).indicator (fun _=>1)
  let W:ℕ→ℝ→ℝ:=fun k=>(Icc (cascadeDelta c L k) (cascadeShellUpper c L k)).indicator
    (fun _=>B/((2:ℝ)^k)^(2*n+1))
  have hB:0≤B:=shellPower_nonneg hc hε _
  have hD:0≤D:=by dsimp [D];positivity
  have hbase:Integrable base μ:=(integrable_const _).indicator measurableSet_Icc
  have hW(k:ℕ):Integrable (W k) μ:=(integrable_const _).indicator measurableSet_Icc
  have hG:Integrable G μ:=by
    have hcont:Continuous G:=by unfold G;fun_prop
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hnW(k:ℕ)(s:ℝ):0≤W k s:=by unfold W;exact indicator_nonneg (fun _ _=>by positivity) _
  have Hpoint:∀ᵐ s ∂μ,G s≤base s+∑k∈R,W k s:=by
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_Icc (a:=(0:ℝ)) (b:=cut))] with s hs
    have hs01:s∈Icc (0:ℝ) 1:=⟨hs.1,hs.2.trans hcut1⟩
    by_cases hb:s≤cascadeDelta c L 0
    · have H:=cascadePolynomial_abs_le_one hc hL ε K (q:=1-s) (by linarith [hs01.2]) (by linarith [hs01.1])
      have HG:G s≤1:=by
        change |(cascadePolynomial c ε L K).eval (1-s)|^2≤1
        nlinarith [abs_nonneg ((cascadePolynomial c ε L K).eval (1-s))]
      have HB:base s=1:=indicator_of_mem (show s∈Set.Icc 0 (cascadeDelta c L 0) from ⟨hs01.1,hb⟩) _
      rw [HB]
      exact HG.trans (le_add_of_nonneg_right (sum_nonneg fun k _=>hnW k s))
    · obtain ⟨k,hk,hks⟩:=cascadeShell_cover hc hL hK (lt_of_not_ge hb) hs01.2
      have HG:G s≤B/((2:ℝ)^k)^(2*n+1):=
        shell_square_power hc hε hL hscale hK hk hks.1 hs01.2 (2*n+1)
      have HW:W k s=B/((2:ℝ)^k)^(2*n+1):=indicator_of_mem hks _
      have hh:W k s≤∑j∈R,W j s:=single_le_sum (fun j _=>hnW j s) (mem_range.mpr (Nat.lt_succ_of_le hk))
      have hb':0≤base s:=indicator_nonneg (fun _ _=>by norm_num) _
      exact (HG.trans (HW.symm ▸ hh)).trans (le_add_of_nonneg_left hb')
  have HI:=integral_mono_ae hG (hbase.add (integrable_finsetSum _ (fun k _=>hW k))) Hpoint
  change (∫x,G x ∂μ)≤∫x,base x+∑i∈R,W i x ∂μ at HI
  rw [integral_add hbase (integrable_finsetSum _ (fun k _=>hW k)),
    integral_finsetSum _ (fun k _=>hW k)] at HI
  have hMassAt {s:ℝ}(h0:0≤s)(j:ℕ)(hraw:s≤c*4^j/L^2):
      L*ν.real (Icc 0 (min cut s))≤D*((2:ℝ)^j)^(2*n):=by
    exact local_mass_scaled hc hL hM n ν hm j
      ⟨le_min hcut h0,(min_le_left _ _).trans hcut1⟩
      ((mul_le_mul_of_nonneg_left (min_le_left cut s) (sq_nonneg L)).trans hcutT)
      ((min_le_right cut s).trans hraw)
  have hbaseI:L*(∫s,base s ∂μ)≤D:=by
    unfold base
    rw [integral_indicator_const 1 measurableSet_Icc,smul_eq_mul,mul_one]
    have Hm:μ.real (Icc 0 (cascadeDelta c L 0))≤ν.real (Icc 0 (min cut (cascadeDelta c L 0))):=by
      rw [show μ=ν.restrict (Icc (0:ℝ) cut) from rfl,measureReal_restrict_apply measurableSet_Icc]
      exact measureReal_mono (fun x hx=>⟨hx.1.1,le_min hx.2.2 hx.1.2⟩)
    have H:=hMassAt (cascadeDelta_positive hc hL 0).le 0 (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left Hm hL.le).trans (by simpa only [pow_zero,one_pow,mul_one] using H)
  have hWI(k:ℕ)(hk:k∈R):L*(∫s,W k s ∂μ)≤(2:ℝ)^(2*n)*B*D*(1/2:ℝ)^k:=by
    unfold W
    rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul]
    have hU0:0≤cascadeShellUpper c L k:=by unfold cascadeShellUpper;positivity
    have Hm:μ.real (Icc (cascadeDelta c L k) (cascadeShellUpper c L k))≤
      ν.real (Icc 0 (min cut (cascadeShellUpper c L k))):=by
      rw [show μ=ν.restrict (Icc (0:ℝ) cut) from rfl,measureReal_restrict_apply measurableSet_Icc]
      exact measureReal_mono (fun x hx=>⟨(cascadeDelta_positive hc hL k).le.trans hx.1.1,
        le_min hx.2.2 hx.1.2⟩)
    have H:=hMassAt hU0 (k+1) (min_le_right _ _)
    calc
      _=(L*μ.real (Icc (cascadeDelta c L k) (cascadeShellUpper c L k)))*(B/((2:ℝ)^k)^(2*n+1)):=by ring
      _≤(L*ν.real (Icc 0 (min cut (cascadeShellUpper c L k))))*(B/((2:ℝ)^k)^(2*n+1)):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hm hL.le) (by positivity)
      _≤D*((2:ℝ)^(k+1))^(2*n)*(B/((2:ℝ)^k)^(2*n+1)):=
        mul_le_mul_of_nonneg_right H (by positivity)
      _=_:=by
        rw [pow_succ (2:ℝ) k,mul_pow,pow_succ ((2:ℝ)^k) (2*n),div_pow,one_pow]
        have hp:(2:ℝ)^k≠0:=by positivity
        field_simp [hp]
  change L*(∫s,G s ∂μ)≤M*cascadeLocalWindowConstant c ε n
  calc
    _≤L*((∫s,base s ∂μ)+∑k∈R,∫s,W k s ∂μ):=mul_le_mul_of_nonneg_left HI hL.le
    _=L*(∫s,base s ∂μ)+∑k∈R,L*(∫s,W k s ∂μ):=by rw [mul_add,mul_sum]
    _≤D+∑k∈R,(2:ℝ)^(2*n)*B*D*(1/2:ℝ)^k:=add_le_add hbaseI (sum_le_sum hWI)
    _=D+(2:ℝ)^(2*n)*B*D*(∑k∈R,(1/2:ℝ)^k):=by rw [mul_sum]
    _≤D+(2:ℝ)^(2*n)*B*D*2:=by gcongr;exact sum_geometric_two_le _
    _=_:=by unfold cascadeLocalWindowConstant; dsimp [D,B];ring

end TruthMines.Results.YangMills4DMassGap
