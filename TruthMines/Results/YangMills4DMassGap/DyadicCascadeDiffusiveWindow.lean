/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.DyadicCascadeLocalWindow
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! # Diffusive-window cascade weight

The local cumulative estimate is an explicit input, not a conclusion
about the interacting Wilson measure. A polynomial total-mass bound
controls the complementary tail. The prefactor of the integral is L.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Finset Polynomial MeasureTheory

namespace TruthMines.Results.YangMills4DMassGap

private theorem localConstant_nonneg {c ε:ℝ}(hc:0<c)(hε:0<ε)(n:ℕ):
    0≤cascadeLocalWindowConstant c ε n:=by
  unfold cascadeLocalWindowConstant cascadeShellPowerConstant
  positivity

/-- The repaired diffusive-window estimate. The local mass assumption
is used only up to A(log L)^4; outside it only total mass is used. -/
theorem cascade_diffusive_window_weight {c ε C0 α p:ℝ}
    (hc:0<c)(hε:0<ε)(hC0:0≤C0)(_hp:0≤p):
    ∃ A>0, ∃ C≥0, ∀ (L:ℝ), Real.exp 1≤L→c/L^2≤1/2→
      ∀ (K:ℕ),cascadeFirstCap c L K→∀ (ν:Measure ℝ) [IsFiniteMeasure ν],
      ν.real (Icc (0:ℝ) (1/2))≤2304*L^7→
      (∀t∈Icc (0:ℝ) (A*(Real.log L)^4),
        ν.real (Icc 0 (t/L^2))≤C0*(Real.log L)^α/L*(1+t)^p)→
      L*(∫s in Icc (0:ℝ) (1/2), |(cascadePolynomial c ε L K).eval (1-s)|^2 ∂ν)
        ≤C*(Real.log L)^α :=by
  obtain ⟨n,hn⟩:=exists_nat_ge p
  obtain ⟨j,hj⟩:=exists_nat_ge (-α)
  let b:=cascadeDecayRate c ε
  let B:=cascadeDecayPrefactor c ε
  let a:ℝ:=(8+(j:ℝ))/b
  let A:=a^4
  let C:=C0*cascadeLocalWindowConstant c ε n+2304*B
  have hb:0<b:=cascadeDecayRate_pos hc hε
  have hB:0≤B:=cascadeDecayPrefactor_nonneg _ _
  have ha:0<a:=by dsimp [a];positivity
  have hC:0≤C:=add_nonneg (mul_nonneg hC0 (localConstant_nonneg hc hε n))
    (mul_nonneg (by norm_num) hB)
  refine ⟨A,by dsimp [A];positivity,C,hC,?_⟩
  intro L hL hscale K hK ν inst htot hlocal
  have hLpos:0<L:=(Real.exp_pos 1).trans_le hL
  have hlog1:1≤Real.log L:=by
    have H:=Real.log_le_log (Real.exp_pos 1) hL
    rwa [Real.log_exp] at H
  have hlog:0<Real.log L:=by linarith
  have hlogL:Real.log L≤L:=by linarith [Real.log_le_sub_one_of_pos hLpos]
  let T:=A*(Real.log L)^4
  let cut:=min (1/2:ℝ) (T/L^2)
  let M:=C0*(Real.log L)^α
  let G:ℝ→ℝ:=fun s=>|(cascadePolynomial c ε L K).eval (1-s)|^2
  have hT:0≤T:=by dsimp [T,A];positivity
  have hM:0≤M:=by dsimp [M];positivity
  have hcut0:0≤cut:=le_min (by norm_num) (by positivity)
  have hcutHalf:cut≤1/2:=min_le_left _ _
  have hm:∀s∈Icc (0:ℝ) 1,L^2*s≤T→ν.real (Icc 0 s)≤M/L*(1+L^2*s)^n:=by
    intro s hs hst
    have H:=hlocal (L^2*s) ⟨mul_nonneg (sq_nonneg _) hs.1,hst⟩
    rw [show L^2*s/L^2=s by field_simp [hLpos.ne']] at H
    have Hpow:(1+L^2*s)^p≤(1+L^2*s)^n:=by
      rw [←Real.rpow_natCast (1+L^2*s) n]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [mul_nonneg (sq_nonneg L) hs.1]) hn
    exact H.trans (mul_le_mul_of_nonneg_left Hpow (div_nonneg hM hLpos.le))
  have Hlow:L*(∫s in Icc (0:ℝ) cut,G s ∂ν)≤M*cascadeLocalWindowConstant c ε n:=
    cascade_local_window_weight hc hε hLpos hM hT hscale hK n ν hm
  have hroot:Real.sqrt (Real.sqrt T)=a*Real.log L:=by
    rw [show T=(a*Real.log L)^4 by dsimp [T,A];rw [mul_pow],
      show (a*Real.log L)^4=((a*Real.log L)^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq (mul_nonneg ha.le hlog.le)]
  have hba:b*a=8+(j:ℝ):=by dsimp [a];field_simp [hb.ne']
  have HtailPoint:∀s∈Ioc cut (1/2:ℝ),G s≤B*Real.exp (-(8+(j:ℝ))*Real.log L):=by
    intro s hs
    have hcut:cut=T/L^2:=by
      rcases min_choice (1/2:ℝ) (T/L^2) with H|H
      · exfalso
        change cut=1/2 at H
        linarith [hs.1,hs.2]
      · exact H
    have hscaled:T≤L^2*s:=by
      have H:=hs.1;rw [hcut] at H
      nlinarith [(div_lt_iff₀ (sq_pos_of_pos hLpos)).mp H]
    have hv:a*Real.log L≤Real.sqrt (Real.sqrt (L^2*s)):=
      hroot ▸ Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hscaled)
    have hrate:(8+(j:ℝ))*Real.log L≤b*Real.sqrt (Real.sqrt (L^2*s)):=by
      rw [←hba,mul_assoc]
      exact mul_le_mul_of_nonneg_left hv hb.le
    calc
      _≤B*Real.exp (-b*Real.sqrt (Real.sqrt (L^2*s))):=
        cascadePolynomial_square_fourthRoot_le hc hε hLpos hscale hK
          ⟨hcut0.trans hs.1.le,hs.2.trans (by norm_num)⟩
      _≤_:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hB
  have hcont:Continuous G:=by unfold G;fun_prop
  have hi:IntegrableOn G (Icc (0:ℝ) (1/2)) ν:=hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hsub:Ioc cut (1/2:ℝ)⊆Icc 0 (1/2):=fun x hx=>⟨hcut0.trans hx.1.le,hx.2⟩
  have hiTail:IntegrableOn G (Ioc cut (1/2)) ν:=hi.mono_set hsub
  have hiLow:IntegrableOn G (Icc 0 cut) ν:=hi.mono_set (fun x hx=>⟨hx.1,hx.2.trans hcutHalf⟩)
  have Htail:=setIntegral_mono_on hiTail (integrable_const _) measurableSet_Ioc HtailPoint
  rw [setIntegral_const,smul_eq_mul] at Htail
  have hmass:ν.real (Ioc cut (1/2:ℝ))≤2304*L^7:=(measureReal_mono hsub).trans htot
  have hpow:L^8*Real.exp (-(8+(j:ℝ))*Real.log L)=L^(-(j:ℝ)):=by
    rw [←Real.rpow_natCast L 8,Real.rpow_def_of_pos hLpos,
      Real.rpow_def_of_pos hLpos,←Real.exp_add]
    congr 1
    push_cast
    ring
  have hjα:-(j:ℝ)≤α:=by linarith
  have hsmall:L^(-(j:ℝ))≤(Real.log L)^α:=
    (Real.rpow_le_rpow_of_nonpos hlog hlogL (neg_nonpos.mpr (Nat.cast_nonneg j))).trans
      (Real.rpow_le_rpow_of_exponent_le hlog1 hjα)
  have HT:L*(∫s in Ioc cut (1/2:ℝ),G s ∂ν)≤2304*B*(Real.log L)^α:=by
    calc
      _≤L*(ν.real (Ioc cut (1/2:ℝ))*(B*Real.exp (-(8+(j:ℝ))*Real.log L))):=
        mul_le_mul_of_nonneg_left Htail hLpos.le
      _≤L*((2304*L^7)*(B*Real.exp (-(8+(j:ℝ))*Real.log L))):=by gcongr
      _=2304*B*(L^8*Real.exp (-(8+(j:ℝ))*Real.log L)):=by ring
      _≤_:=by rw [hpow];gcongr
  have hd:Disjoint (Icc (0:ℝ) cut) (Ioc cut (1/2)):=Set.disjoint_left.mpr
    (fun x hx hx' =>(not_lt_of_ge hx.2) hx'.1)
  change L*(∫s in Icc (0:ℝ) (1/2),G s ∂ν)≤C*(Real.log L)^α
  rw [←Icc_union_Ioc_eq_Icc hcut0 hcutHalf,setIntegral_union hd measurableSet_Ioc hiLow hiTail,mul_add]
  calc
    _≤M*cascadeLocalWindowConstant c ε n+2304*B*(Real.log L)^α:=add_le_add Hlow HT
    _=_:=by dsimp [M,C];ring

/-- A logarithmic square bound of exponent at most two forces the
reciprocal dyadic sequence to be nonsummable. Positivity is explicit. -/
theorem dyadic_reciprocal_not_summable {α C:ℝ}(hα:α≤2)(hC:0<C)
    (K:ℕ→ℝ)(hK:∀m,0<K m)
    (hbound:∀m,(K m)^2≤C*(Real.log ((2:ℝ)^(m+2)))^α):
    ¬Summable (fun m=>(K m)⁻¹):=by
  intro hs
  have hlog2:0<Real.log (2:ℝ):=Real.log_pos (by norm_num)
  have hcoef:0<Real.sqrt C*Real.log 2:=mul_pos (Real.sqrt_pos.2 hC) hlog2
  have H(m:ℕ):((m:ℝ)+2)⁻¹≤(Real.sqrt C*Real.log 2)*(K m)⁻¹:=by
    have hlog1:1≤Real.log ((2:ℝ)^(m+2)):=by
      rw [←Real.log_exp 1]
      apply Real.log_le_log (Real.exp_pos _)
      calc
        _≤(4:ℝ):=Real.exp_one_lt_three.le.trans (by norm_num)
        _=(2:ℝ)^2:=by norm_num
        _≤_:=pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow:(Real.log ((2:ℝ)^(m+2)))^α≤(Real.log ((2:ℝ)^(m+2)))^2:=by
      rw [←Real.rpow_natCast (Real.log ((2:ℝ)^(m+2))) 2]
      exact Real.rpow_le_rpow_of_exponent_le hlog1 (by simpa using hα)
    have hsq: (K m)^2≤(Real.sqrt C*Real.log ((2:ℝ)^(m+2)))^2:=by
      calc
        _≤C*(Real.log ((2:ℝ)^(m+2)))^α:=hbound m
        _≤C*(Real.log ((2:ℝ)^(m+2)))^2:=mul_le_mul_of_nonneg_left hpow hC.le
        _=_:=by rw [mul_pow,Real.sq_sqrt hC.le]
    have hlog:0≤Real.log ((2:ℝ)^(m+2)):=by linarith
    have hKle:K m≤Real.sqrt C*Real.log ((2:ℝ)^(m+2)):=
      (sq_le_sq₀ (hK m).le (mul_nonneg (Real.sqrt_nonneg _) hlog)).mp hsq
    have hKle':K m≤(Real.sqrt C*Real.log 2)*((m:ℝ)+2):=by
      rw [Real.log_pow] at hKle
      push_cast at hKle
      linarith only [hKle,show Real.sqrt C*((m:ℝ)+2)*Real.log 2
        = (Real.sqrt C*Real.log 2)*((m:ℝ)+2) by ring]
    rw [←div_eq_mul_inv,←one_div]
    exact (div_le_div_iff₀ (by positivity) (hK m)).mpr (by simpa using hKle')
  have hS:Summable (fun m:ℕ=>((m:ℝ)+2)⁻¹):=
    Summable.of_nonneg_of_le (fun _=>by positivity) H (hs.mul_left _)
  have Hshift:Summable (fun m:ℕ=>((m+2:ℕ):ℝ)⁻¹):=by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using hS
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp Hshift)

end TruthMines.Results.YangMills4DMassGap
