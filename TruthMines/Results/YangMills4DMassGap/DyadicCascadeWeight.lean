/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.DyadicCascadeChebyshev
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Conditional uniform weight for the dyadic cascade

The cumulative spectral-measure input is the stated five-halves power
bound, written as s² sqrt(s) for s≥0. A polynomial factor controls
its associated shell; a factorial majorant of the exponential makes
the finite shell sum geometric, with a constant independent of L
and the first capped shell K. This is a measure-theoretic estimate,
not a claim that the Wilson slow modes satisfy the input.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Finset Polynomial MeasureTheory
namespace TruthMines.Results.YangMills4DMassGap

private theorem sqrtTwo_pow_sq (k:ℕ):((Real.sqrt 2)^k)^2=(2:ℝ)^k:=by
  rw [←pow_mul, mul_comm k 2,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

private theorem sqrt_cascade_raw {c L:ℝ}(hc:0<c)(hL:0<L)(k:ℕ):
    Real.sqrt (c*4^k/L^2)=Real.sqrt c*2^k/L := by
  have hs:(Real.sqrt c*2^k/L)^2=c*4^k/L^2:=by
    rw [div_pow,mul_pow,Real.sq_sqrt hc.le,←pow_mul,mul_comm k 2,pow_mul]
    norm_num
  rw [←hs,Real.sqrt_sq (by positivity)]

private theorem cascadeDegree_lower {ε L:ℝ}(hε:0<ε)(hL:0<L)(k:ℕ):
    ε*L/(2*(Real.sqrt 2)^k)≤(cascadeDegree ε L k:ℝ):=by
  let x:=ε*L/(Real.sqrt 2)^k
  have hx:0≤x:=by dsimp [x]; positivity
  have hfloor:x<⌊x⌋₊+1:=Nat.lt_floor_add_one _
  have hd: (⌊x⌋₊:ℝ)≤cascadeDegree ε L k:=by
    exact_mod_cast (show ⌊x⌋₊≤cascadeDegree ε L k from le_max_right _ _)
  have hd1:(1:ℝ)≤cascadeDegree ε L k:=by
    exact_mod_cast (show 1≤cascadeDegree ε L k from le_max_left _ _)
  have he:ε*L/(2*(Real.sqrt 2)^k)=x/2:=by dsimp [x]; ring
  rw [he]
  linarith

private theorem cascadeDegree_upper {ε L:ℝ}(hε:0<ε)(hL:0<L)(k:ℕ):
    (cascadeDegree ε L k:ℝ)≤1+ε*L/(Real.sqrt 2)^k:=by
  have hx:0≤ε*L/(Real.sqrt 2)^k:=by positivity
  unfold cascadeDegree
  rw [Nat.cast_max]
  exact max_le (by linarith) ((Nat.floor_le hx).trans (by linarith))

/-- The exact floor and max contribute at most K+1 to the source's
geometric degree budget. -/
theorem cascadeDegree_sum_le {ε L:ℝ}(hε:0<ε)(hL:0<L)(K:ℕ):
    (∑k∈range (K+1),(cascadeDegree ε L k:ℝ))≤
      (K+1:ℕ)+ε*L/(1-(Real.sqrt 2)⁻¹):=by
  have hs:1<Real.sqrt 2:=by nlinarith [Real.sq_sqrt (by norm_num:(0:ℝ)≤2),Real.sqrt_nonneg 2]
  have hr:0≤(Real.sqrt 2)⁻¹:=inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr':(Real.sqrt 2)⁻¹<1:=(inv_lt_one₀ (by linarith)).mpr hs
  have H:=geom_sum_mul_of_le_one hr'.le (K+1)
  have H':(∑ k∈range (K+1),((Real.sqrt 2)⁻¹)^k)≤1/(1-(Real.sqrt 2)⁻¹):=
    (le_div_iff₀ (by linarith)).mpr (by rw [H]; linarith [pow_nonneg hr (K+1)])
  calc
    _ ≤ ∑k∈range (K+1),(1+ε*L/(Real.sqrt 2)^k):=sum_le_sum fun k _=>cascadeDegree_upper hε hL k
    _ = (K+1:ℕ)+ε*L*(∑k∈range (K+1),((Real.sqrt 2)⁻¹)^k):=by
      simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,mul_one,
        mul_sum,inv_pow,div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (by simpa only [one_div] using H') (show 0≤ε*L by positivity))

private theorem cascade_raw_le_two {c L:ℝ}(_hc:0<c)(_hL:0<L)
    (hscale:c/L^2≤1/2){K k:ℕ}(hK:cascadeFirstCap c L K)(hk:k≤K):
    c*4^k/L^2≤2 := by
  by_cases h:k<K
  · linarith [hK.2 k h]
  · have he:k=K:=by omega
    subst k
    cases K with
    | zero=>simpa using hscale.trans (by norm_num : (1/2:ℝ)≤2)
    | succ K=>
      have H:=hK.2 K (Nat.lt_succ_self _)
      rw [pow_succ]
      calc
        _ = 4*(c*4^K/L^2):=by ring
        _ ≤ 2:=by linarith

private theorem cascadeDelta_sqrt_lower {c L:ℝ}(hc:0<c)(hL:0<L)
    (hscale:c/L^2≤1/2){K k:ℕ}(hK:cascadeFirstCap c L K)(hk:k≤K):
    Real.sqrt c*2^k/(2*L)≤Real.sqrt (cascadeDelta c L k):=by
  have hraw:=cascade_raw_le_two hc hL hscale hK hk
  have hδ:c*4^k/L^2/4≤cascadeDelta c L k:=by
    unfold cascadeDelta
    refine le_min (by linarith) ?_
    exact div_le_self (by positivity) (by norm_num)
  have hs:Real.sqrt (c*4^k/L^2/4)=Real.sqrt c*2^k/(2*L):=by
    rw [Real.sqrt_div (by positivity),sqrt_cascade_raw hc hL,show Real.sqrt 4=2 by norm_num]
    ring
  rw [←hs]
  exact Real.sqrt_le_sqrt hδ

private theorem cascade_shell_exponent {c ε L:ℝ}(hc:0<c)(hε:0<ε)(hL:0<L)
    (hscale:c/L^2≤1/2){K k:ℕ}(hK:cascadeFirstCap c L K)(hk:k≤K):
    ε*Real.sqrt c/4*(Real.sqrt 2)^k≤
      (cascadeDegree ε L k:ℝ)*Real.sqrt (cascadeDelta c L k):=by
  calc
    _ = (ε*L/(2*(Real.sqrt 2)^k))*(Real.sqrt c*2^k/(2*L)):=by
      rw [←sqrtTwo_pow_sq k]
      have h: (Real.sqrt 2)^k≠0:=by positivity
      field_simp [h,hL.ne']
      norm_num
    _ ≤ _ := mul_le_mul (cascadeDegree_lower hε hL k)
      (cascadeDelta_sqrt_lower hc hL hscale hK hk) (by positivity) (by positivity)

def cascadeWeightConstant (c ε:ℝ):ℝ :=
  2*(Nat.factorial 12:ℝ)/(ε*Real.sqrt c/4)^12

private theorem cascadeWeightConstant_nonneg {c ε:ℝ}(hc:0<c)(hε:0<ε):
    0≤cascadeWeightConstant c ε:=by unfold cascadeWeightConstant; positivity

/-- The shell exponential has a summable polynomial majorant after
multiplication by the shell's five-halves spectral weight. -/
theorem cascadePolynomial_square_shell_le {c ε L:ℝ}(hc:0<c)(hε:0<ε)(hL:0<L)
    (hscale:c/L^2≤1/2){K k:ℕ}(hK:cascadeFirstCap c L K)(hk:k≤K)
    {s:ℝ}(hs:cascadeDelta c L k≤s)(hs':s≤1):
    |(cascadePolynomial c ε L K).eval (1-s)|^2≤
      cascadeWeightConstant c ε / ((2:ℝ)^k)^6 := by
  have hs0:= (cascadeDelta_positive hc hL k).le.trans hs
  let a:=ε*Real.sqrt c/4
  have ha:0<a:=by dsimp [a]; positivity
  let y:=a*(Real.sqrt 2)^k
  have hy:0<y:=by dsimp [y]; positivity
  have H:=cascadePolynomial_abs_le_shell hc hL ε hk (q:=1-s) (by linarith) (by linarith)
  have H1:=cascadePolynomial_abs_le_one hc hL ε K (q:=1-s) (by linarith) (by linarith)
  have H2:y≤(cascadeDegree ε L k:ℝ)*Real.sqrt (cascadeDelta c L k):=cascade_shell_exponent hc hε hL hscale hK hk
  have He:Real.exp (-(cascadeDegree ε L k:ℝ)*Real.sqrt (cascadeDelta c L k))≤Real.exp (-y):=by
    apply Real.exp_le_exp.mpr
    linarith
  have H3:Real.exp (-y)≤(Nat.factorial 12:ℝ)/y^12:=by
    have hp:=Real.pow_div_factorial_le_exp y hy.le 12
    rw [Real.exp_neg]
    calc
      _ ≤ (y^12/(Nat.factorial 12:ℝ))⁻¹ :=
        inv_anti₀ (by positivity) hp
      _ = _ := by rw [inv_div]
  calc
    _ ≤ |(cascadePolynomial c ε L K).eval (1-s)| := by
      nlinarith [abs_nonneg ((cascadePolynomial c ε L K).eval (1-s))]
    _ ≤ 2*Real.exp (-y):=H.trans (mul_le_mul_of_nonneg_left He (by norm_num))
    _ ≤ 2*((Nat.factorial 12:ℝ)/y^12):=mul_le_mul_of_nonneg_left H3 (by norm_num)
    _ = _ := by
      unfold cascadeWeightConstant
      change _=2*(Nat.factorial 12:ℝ)/a^12/((2:ℝ)^k)^6
      dsimp [y]
      rw [mul_pow,show ((Real.sqrt 2)^k)^12=(((Real.sqrt 2)^k)^2)^6 by rw [←pow_mul ((Real.sqrt 2)^k) 2 6],sqrtTwo_pow_sq]
      ring

/-- Upper boundary covering the next shell, including the entire last
spectral interval rather than losing the part above one half. -/
def cascadeShellUpper (c L:ℝ)(k:ℕ):ℝ:=min 1 (c*4^(k+1)/L^2)

private theorem cascadeShell_cover {c L:ℝ}(_hc:0<c)(_hL:0<L)
    {K:ℕ}(hK:cascadeFirstCap c L K){s:ℝ}(hs:cascadeDelta c L 0<s)(hs':s≤1):
    ∃k≤K,s∈Icc (cascadeDelta c L k) (cascadeShellUpper c L k):=by
  have hlast:cascadeShellUpper c L K=1:=by
    unfold cascadeShellUpper
    apply min_eq_left
    rw [pow_succ]
    have he:c* (4:ℝ)^K*4/L^2=4*(c*4^K/L^2):=by ring
    rw [←mul_assoc,he]
    linarith [hK.1]
  have hex:∃k:ℕ,s≤cascadeShellUpper c L k:=⟨K,by rwa [hlast]⟩
  classical
  obtain ⟨k,hk,hspec,hmin⟩ : ∃k:ℕ,k≤K ∧ s≤cascadeShellUpper c L k ∧
      ∀j<k,¬s≤cascadeShellUpper c L j :=
    ⟨Nat.find hex,Nat.find_min' hex (by rwa [hlast]),Nat.find_spec hex,fun j hj=>Nat.find_min hex hj⟩
  refine ⟨k,hk,?_,hspec⟩
  cases k with
  | zero=>exact hs.le
  | succ j=>
    have hn:¬s≤cascadeShellUpper c L j:=hmin j (Nat.lt_succ_self _)
    have h: cascadeDelta c L (j+1)≤cascadeShellUpper c L j:=by
      unfold cascadeDelta cascadeShellUpper
      exact min_le_min (by norm_num) le_rfl
    exact h.trans (lt_of_not_ge hn).le

private theorem cascade_mass_scaled {c C L:ℝ}(hc:0<c)(hC:0≤C)(hL:0<L)
    (ν:Measure ℝ)
    (hm:∀s∈Icc (0:ℝ) 1,ν.real (Icc 0 s)≤C*L^3*s^2*Real.sqrt s)
    (j:ℕ){s:ℝ}(hs:s∈Set.Icc 0 1)(hraw:s≤c*4^j/L^2):
    L^2*ν.real (Icc 0 s)≤C*c^2*Real.sqrt c*((2:ℝ)^j)^5:=by
  have hr:0≤c*4^j/L^2:=by positivity
  have hs0:0≤s:=hs.1
  calc
    _ ≤ L^2*(C*L^3*s^2*Real.sqrt s):=mul_le_mul_of_nonneg_left (hm s hs) (sq_nonneg _)
    _ ≤ L^2*(C*L^3*(c*4^j/L^2)^2*Real.sqrt (c*4^j/L^2)):=by gcongr
    _ = _ := by
      rw [sqrt_cascade_raw hc hL j,show (4:ℝ)^j=((2:ℝ)^j)^2 by rw [←pow_mul,mul_comm j 2,pow_mul]; norm_num]
      field_simp [hL.ne']

/-- Nontrivial scale-uniform actual integral bound from the stated
spectral mass estimate. The choice of a first capped shell is explicit.
The right-hand side depends only on c, ε and the spectral mass constant,
not on L, K or the measure itself. -/
theorem cascade_uniform_spectral_weight {c ε C L:ℝ}
    (hc:0<c)(hε:0<ε)(hC:0≤C)(hL:0<L)(hscale:c/L^2≤1/2)
    {K:ℕ}(hK:cascadeFirstCap c L K)(ν:Measure ℝ)[IsFiniteMeasure ν]
    (hm:∀s∈Icc (0:ℝ) 1,ν.real (Icc 0 s)≤C*L^3*s^2*Real.sqrt s):
    L^2*(∫s in Icc (0:ℝ) 1,|(cascadePolynomial c ε L K).eval (1-s)|^2 ∂ν)≤
      C*c^2*Real.sqrt c*(1+64*cascadeWeightConstant c ε):=by
  classical
  let μ:=ν.restrict (Icc (0:ℝ) 1)
  let G:ℝ→ℝ:=fun s=>|(cascadePolynomial c ε L K).eval (1-s)|^2
  let B:=cascadeWeightConstant c ε
  let D:=C*c^2*Real.sqrt c
  let R:=range (K+1)
  let base:ℝ→ℝ:=(Icc 0 (cascadeDelta c L 0)).indicator (fun _=>1)
  let W:ℕ→ℝ→ℝ:=fun k=>(Icc (cascadeDelta c L k) (cascadeShellUpper c L k)).indicator
    (fun _=>B/((2:ℝ)^k)^6)
  have hB:0≤B:=cascadeWeightConstant_nonneg hc hε
  have hD:0≤D:=by dsimp [D]; positivity
  have hbase:Integrable base μ:=(integrable_const _).indicator measurableSet_Icc
  have hW(k:ℕ):Integrable (W k) μ:=(integrable_const _).indicator measurableSet_Icc
  have hG:Integrable G μ:=by
    have hcont:Continuous G:=by unfold G; fun_prop
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hnW(k:ℕ)(s:ℝ):0≤W k s:=by
    unfold W
    exact indicator_nonneg (fun _ _=>by positivity) _
  have Hpoint:∀ᵐ s ∂μ,G s≤base s+∑k∈R,W k s:=by
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with s hs
    have hs01:s∈Icc (0:ℝ) 1:=hs
    by_cases hb:s≤cascadeDelta c L 0
    · have H:=cascadePolynomial_abs_le_one hc hL ε K (q:=1-s) (by linarith [hs01.2]) (by linarith [hs01.1])
      have HG:G s≤1:=by
        change |(cascadePolynomial c ε L K).eval (1-s)|^2≤1
        nlinarith [abs_nonneg ((cascadePolynomial c ε L K).eval (1-s))]
      have HB:base s=1:=indicator_of_mem (show s∈Set.Icc 0 (cascadeDelta c L 0) from ⟨hs01.1,hb⟩) _
      rw [HB]
      exact HG.trans (le_add_of_nonneg_right (sum_nonneg fun k _=>hnW k s))
    · obtain ⟨k,hk,hks⟩:=cascadeShell_cover hc hL hK (lt_of_not_ge hb) hs01.2
      have HG:G s≤B/((2:ℝ)^k)^6:=cascadePolynomial_square_shell_le hc hε hL hscale hK hk hks.1 hs01.2
      have HW:W k s=B/((2:ℝ)^k)^6:=indicator_of_mem hks _
      have hh:W k s≤∑j∈R,W j s:=single_le_sum (fun j _=>hnW j s) (mem_range.mpr (Nat.lt_succ_of_le hk))
      have hb':0≤base s:=indicator_nonneg (fun _ _=>by norm_num) _
      exact (HG.trans (HW.symm ▸ hh)).trans (le_add_of_nonneg_left hb')
  have HI:=integral_mono_ae hG (hbase.add (integrable_finsetSum _ (fun k _=>hW k))) Hpoint
  change (∫x,G x ∂μ)≤∫x,base x+∑i∈R,W i x ∂μ at HI
  rw [integral_add hbase (integrable_finsetSum _ (fun k _=>hW k)),
    integral_finsetSum _ (fun k _=>hW k)] at HI
  have hbaseI:L^2*(∫s,base s ∂μ)≤D:=by
    unfold base
    rw [integral_indicator_const 1 measurableSet_Icc,smul_eq_mul,mul_one]
    have Hm:μ.real (Icc 0 (cascadeDelta c L 0))≤ν.real (Icc 0 (cascadeDelta c L 0)):=by
      rw [show μ=ν.restrict (Icc (0:ℝ) 1) from rfl,measureReal_restrict_apply measurableSet_Icc]
      exact measureReal_mono inter_subset_left
    have hδ:=cascadeDelta_positive hc hL 0
    have H:=cascade_mass_scaled hc hC hL ν hm 0
      ⟨hδ.le,(cascadeDelta_le_half c L 0).trans (by norm_num)⟩ (min_le_right _ _)
    exact (mul_le_mul_of_nonneg_left Hm (sq_nonneg _)).trans (by simpa [D] using H)
  have hWI(k:ℕ)(hk:k∈R):L^2*(∫s,W k s ∂μ)≤32*B*D*(1/2:ℝ)^k:=by
    unfold W
    rw [integral_indicator_const _ measurableSet_Icc,smul_eq_mul]
    have hU0:0≤cascadeShellUpper c L k:=by unfold cascadeShellUpper; positivity
    have hU1:cascadeShellUpper c L k≤1:=min_le_left _ _
    have Hm:μ.real (Icc (cascadeDelta c L k) (cascadeShellUpper c L k))≤
      ν.real (Icc 0 (cascadeShellUpper c L k)):=by
      rw [show μ=ν.restrict (Icc (0:ℝ) 1) from rfl,measureReal_restrict_apply measurableSet_Icc]
      exact measureReal_mono (fun x hx=>⟨(cascadeDelta_positive hc hL k).le.trans hx.1.1,hx.1.2⟩)
    have H:=cascade_mass_scaled hc hC hL ν hm (k+1) ⟨hU0,hU1⟩ (min_le_right _ _)
    calc
      _ = (L^2*μ.real (Icc (cascadeDelta c L k) (cascadeShellUpper c L k)))*(B/((2:ℝ)^k)^6):=by ring
      _ ≤ (L^2*ν.real (Icc 0 (cascadeShellUpper c L k)))*(B/((2:ℝ)^k)^6):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hm (sq_nonneg _)) (by positivity)
      _ ≤ D*((2:ℝ)^(k+1))^5*(B/((2:ℝ)^k)^6):=mul_le_mul_of_nonneg_right H (by positivity)
      _ = _ := by
        rw [pow_succ,div_pow,one_pow]
        have hp:(2:ℝ)^k≠0:=by positivity
        field_simp [hp]
        ring
  change L^2*(∫s,G s ∂μ)≤D*(1+64*B)
  calc
    _ ≤ L^2*((∫s,base s ∂μ)+∑k∈R,∫s,W k s ∂μ):=mul_le_mul_of_nonneg_left HI (sq_nonneg _)
    _ = L^2*(∫s,base s ∂μ)+∑k∈R,L^2*(∫s,W k s ∂μ):=by rw [mul_add,mul_sum]
    _ ≤ D+∑k∈R,32*B*D*(1/2:ℝ)^k:=add_le_add hbaseI (sum_le_sum hWI)
    _ = D+32*B*D*(∑k∈R,(1/2:ℝ)^k):=by rw [mul_sum]
    _ ≤ D+32*B*D*2:=by gcongr; exact sum_geometric_two_le _
    _ = _ := by ring

end TruthMines.Results.YangMills4DMassGap
end
