/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoTrajectoryContraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Stability of differences down to a fixed ultraviolet endpoint

A single-trajectory marginal error and irrelevant norm estimate do
not imply these two-trajectory inequalities. The full coupled
comparison and the fixed endpoint matching in the second theorem
are independent hypotheses.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Finset Filter
open scoped Topology
open TruthMines.Results.YangMills4DMassGap.TwoTrajectory
namespace TruthMines.Results.YangMills4DMassGap.FixedUV

def rootRatio (h:ℕ):ℝ:=Real.sqrt (((h:ℝ)+1)/h)
def weightedDifference (D U:ℕ→ℝ)(lam:ℝ)(j:ℕ):ℝ:=
  D j+(lam/Real.sqrt (j:ℝ))*U j

theorem rootRatio_nonneg (h:ℕ):0≤rootRatio h:=Real.sqrt_nonneg _

theorem rootRatio_bound {h j:ℕ}(hh:1≤h)(hj:h≤j):
    Real.sqrt ((j:ℝ)+1)/Real.sqrt (j:ℝ)≤rootRatio h:=by
  have hp:0<(h:ℝ):=by exact_mod_cast (show 0<h by omega)
  have hle:(h:ℝ)≤j:=by exact_mod_cast hj
  have jp:0<(j:ℝ):=hp.trans_le hle
  rw [←Real.sqrt_div (by positivity : 0≤(j:ℝ)+1)]
  apply Real.sqrt_le_sqrt
  apply (div_le_div_iff₀ jp hp).mpr
  nlinarith

theorem exists_stable_endpoint (h₀:ℕ){ρ:ℝ}(hρ:0<ρ)(hρ1:ρ<1):
    ∃h≥h₀,1≤h ∧ ρ*rootRatio h<1:=by
  have hdelta:0<1-ρ^2:=by nlinarith
  obtain ⟨h,hh⟩:=exists_nat_gt (max (ρ^2/(1-ρ^2)) (max (h₀:ℝ) 1))
  have hp:0<(h:ℝ):=lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans ((le_max_right _ _).trans hh.le))
  have hlo:(h₀:ℝ)≤h:=(le_max_left _ _).trans ((le_max_right _ _).trans hh.le)
  have hone:(1:ℝ)≤h:=(le_max_right _ _).trans ((le_max_right _ _).trans hh.le)
  have hmul:ρ^2<(h:ℝ)*(1-ρ^2):=(div_lt_iff₀ hdelta).mp ((le_max_left _ _).trans_lt hh)
  have hr:ρ^2*(((h:ℝ)+1)/h)<1:=by
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ hp).mpr
    nlinarith
  have hsq:(rootRatio h)^2=((h:ℝ)+1)/h:=Real.sq_sqrt (by positivity)
  refine ⟨h,by exact_mod_cast hlo,by exact_mod_cast hone,?_⟩
  have hnon:0≤ρ*rootRatio h:=mul_nonneg hρ.le (rootRatio_nonneg h)
  have hsq':(ρ*rootRatio h)^2<1:=by rw [mul_pow,hsq];exact hr
  nlinarith

/-- The exact source's marginal/irrelevant feedback inequalities
at one step j+1 to j. The coefficient of the irrelevant term
is at most its previous weight, not merely a uniform constant. -/
theorem weighted_step {h j:ℕ}(hh:1≤h)(hj:h≤j)(D U:ℕ→ℝ)
    {A B C ρ lam:ℝ}(hA:0≤A)(_hB:0≤B)(hC:0≤C)(hρ:0≤ρ)(hlam:0<lam)
    (hweight:B+lam*ρ*rootRatio h≤lam)
    (hD:0≤D (j+1))(hU:0≤U (j+1))
    (hd:D j≤(1+A/((j:ℝ)+1)^2)*D (j+1)+B/Real.sqrt ((j:ℝ)+1)*U (j+1))
    (hu:U j≤ρ*U (j+1)+C/(((j:ℝ)+1)*Real.sqrt ((j:ℝ)+1))*D (j+1)):
    weightedDifference D U lam j≤
      (1+(A+lam*C*rootRatio h)/((j:ℝ)+1)^2)*weightedDifference D U lam (j+1):=by
  have jp:0<(j:ℝ):=by exact_mod_cast (show 0<j by omega)
  have j1p:0<(j:ℝ)+1:=by positivity
  let s:=Real.sqrt (j:ℝ)
  let t:=Real.sqrt ((j:ℝ)+1)
  have hs:0<s:=Real.sqrt_pos.2 jp
  have ht:0<t:=Real.sqrt_pos.2 j1p
  have ht2:t^2=(j:ℝ)+1:=Real.sq_sqrt j1p.le
  have hr:t/s≤rootRatio h:=rootRatio_bound hh hj
  have hdcoef:
      lam/s*(C/(((j:ℝ)+1)*t))≤(lam*C*rootRatio h)/((j:ℝ)+1)^2:=by
    calc
      _=(lam*C*(t/s))/((j:ℝ)+1)^2:=by
        rw [←ht2];field_simp [hs.ne',ht.ne']
      _≤_:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by positivity)) (by positivity)
  have hucoef:B/t+lam/s*ρ≤lam/t:=by
    apply (le_div_iff₀ ht).mpr
    calc
      _=B+lam*ρ*(t/s):=by field_simp [hs.ne',ht.ne']
      _≤B+lam*ρ*rootRatio h:=add_le_add le_rfl (mul_le_mul_of_nonneg_left hr (mul_nonneg hlam.le hρ))
      _≤lam:=hweight
  have hk:0≤(A+lam*C*rootRatio h)/((j:ℝ)+1)^2:=
    div_nonneg (add_nonneg hA (mul_nonneg (mul_nonneg hlam.le hC) (rootRatio_nonneg h))) (by positivity)
  have hm:1≤1+(A+lam*C*rootRatio h)/((j:ℝ)+1)^2:=by linarith
  have hd1:1+A/((j:ℝ)+1)^2+lam/s*(C/(((j:ℝ)+1)*t))≤
      1+(A+lam*C*rootRatio h)/((j:ℝ)+1)^2:=by
    rw [add_div];linarith
  have hu1:B/t+lam/s*ρ≤(1+(A+lam*C*rootRatio h)/((j:ℝ)+1)^2)*(lam/t):=
    hucoef.trans (le_mul_of_one_le_left (by positivity) hm)
  unfold weightedDifference
  push_cast
  calc
    _≤((1+A/((j:ℝ)+1)^2)*D (j+1)+B/t*U (j+1))
        +lam/s*(ρ*U (j+1)+C/(((j:ℝ)+1)*t)*D (j+1)):=
      add_le_add hd (mul_le_mul_of_nonneg_left hu (by positivity))
    _=(1+A/((j:ℝ)+1)^2+lam/s*(C/(((j:ℝ)+1)*t))) * D (j+1)
        +(B/t+lam/s*ρ)*U (j+1):=by ring
    _≤(1+(A+lam*C*rootRatio h)/((j:ℝ)+1)^2)*D (j+1)
        +((1+(A+lam*C*rootRatio h)/((j:ℝ)+1)^2)*(lam/t))*U (j+1):=
      add_le_add (mul_le_mul_of_nonneg_right hd1 hD) (mul_le_mul_of_nonneg_right hu1 hU)
    _=_:=by ring

theorem exists_weight {h:ℕ}{B ρ:ℝ}(hB:0≤B)(hstable:ρ*rootRatio h<1):
    ∃lam>0,B+lam*ρ*rootRatio h≤lam:=by
  let lam:=1+B/(1-ρ*rootRatio h)
  have hp:0<1-ρ*rootRatio h:=sub_pos.mpr hstable
  have hl:0<lam:=by dsimp [lam];positivity
  refine ⟨lam,hl,?_⟩
  have hmul:lam*(1-ρ*rootRatio h)=(1-ρ*rootRatio h)+B:=by
    unfold lam;field_simp [hp.ne']
  linarith

/-- A summable-product estimate on the actual downward interval. -/
theorem downward_inverseSquare_bound {h m:ℕ}(hh:1≤h)(hm:h≤m)
    (W:ℕ→ℝ){K:ℝ}(hK:0≤K)(hW:∀j≤m,0≤W j)
    (hstep:∀j,h≤j→j<m→W j≤(1+K/((j:ℝ)+1)^2)*W (j+1)):
    W h≤Real.exp (K/(h:ℝ))*W m:=by
  have hist:∀k≤m-h,W h≤
      Real.exp (K*(∑i∈range k,1/(((h+i:ℕ):ℝ)+1)^2))*W (h+k):=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      intro hk
      have hj:h+k<m:=by omega
      have hkpos:0≤K/(((h+k:ℕ):ℝ)+1)^2:=by positivity
      have hmult:W (h+k)≤Real.exp (K/(((h+k:ℕ):ℝ)+1)^2)*W (h+k+1):=
        (hstep (h+k) (by omega) hj).trans
          (mul_le_mul_of_nonneg_right (by simpa [add_comm] using Real.add_one_le_exp (K/(((h+k:ℕ):ℝ)+1)^2)) (hW _ (by omega)))
      calc
        _≤Real.exp (K*(∑i∈range k,1/(((h+i:ℕ):ℝ)+1)^2))*W (h+k):=ih (by omega)
        _≤_:=by
          rw [sum_range_succ,mul_add,Real.exp_add]
          simp only [Nat.add_succ]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using hmult) (Real.exp_pos _).le
  have H:=hist (m-h) le_rfl
  rw [show h+(m-h)=m by omega] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (hW m le_rfl)
  apply Real.exp_le_exp.mpr
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (inverseSquare_sum_bound h (m-h) hh) hK

theorem weighted_endpoint_bound {h m:ℕ}(hh:1≤h)(hm:h≤m)(D U:ℕ→ℝ)
    {A B C ρ lam:ℝ}(hA:0≤A)(hB:0≤B)(hC:0≤C)(hρ:0≤ρ)(hlam:0<lam)
    (hweight:B+lam*ρ*rootRatio h≤lam)
    (hD:∀j≤m,0≤D j)(hU:∀j≤m,0≤U j)
    (hd:∀j,h≤j→j<m→D j≤(1+A/((j:ℝ)+1)^2)*D (j+1)+B/Real.sqrt ((j:ℝ)+1)*U (j+1))
    (hu:∀j,h≤j→j<m→U j≤ρ*U (j+1)+C/(((j:ℝ)+1)*Real.sqrt ((j:ℝ)+1))*D (j+1)):
    D h+U h≤(1+Real.sqrt (h:ℝ)/lam)*Real.exp ((A+lam*C*rootRatio h)/h)*
      weightedDifference D U lam m:=by
  have Wnon:∀j≤m,0≤weightedDifference D U lam j:=fun j hj=>
    add_nonneg (hD j hj) (mul_nonneg (by positivity) (hU j hj))
  have hK:0≤A+lam*C*rootRatio h:=
    add_nonneg hA (mul_nonneg (mul_nonneg hlam.le hC) (rootRatio_nonneg h))
  have H:=downward_inverseSquare_bound hh hm (weightedDifference D U lam) hK Wnon
    (fun j hj hjm=>weighted_step hh hj D U hA hB hC hρ hlam hweight
       (hD _ (by omega)) (hU _ (by omega)) (hd j hj hjm) (hu j hj hjm))
  have hs:0<Real.sqrt (h:ℝ):=Real.sqrt_pos.2 (by exact_mod_cast (show 0<h by omega))
  have hcomp:D h+U h≤(1+Real.sqrt (h:ℝ)/lam)*weightedDifference D U lam h:=by
    unfold weightedDifference
    have he:(1+Real.sqrt (h:ℝ)/lam)*(D h+lam/Real.sqrt (h:ℝ)*U h)=
        D h+U h+Real.sqrt (h:ℝ)/lam*D h+lam/Real.sqrt (h:ℝ)*U h:=by
      field_simp [hs.ne',hlam.ne'];ring
    rw [he]
    exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (hD h hm))).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (hU h hm)))
  exact hcomp.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left H (by positivity))

/-- The source's independent matched-endpoint mechanism. No
matching of the original sequence follows from this theorem. -/
theorem matched_endpoint_contraction {h m:ℕ}(hm:h≤m)(D U:ℕ→ℝ)
    {a b c ρ K:ℝ}(_ha:0<a)(hb:0≤b)(hc:0≤c)(hρ:0<ρ)(hK:0<K)
    (hsep:ρ+c*K<a-b/K)(_hσ:ρ+c*K<1)
    (_hD:∀j≤m,0≤D j)(hU:∀j≤m,0≤U j)(hmatch:D h=0)
    (hd:∀j,h≤j→j<m→a*D (j+1)-b*U (j+1)≤D j)
    (hu:∀j,h≤j→j<m→U j≤c*D (j+1)+ρ*U (j+1)):
    (∀j,h≤j→j≤m→D j≤K*U j) ∧ U h≤(ρ+c*K)^(m-h)*U m:=by
  have hσ0:0≤ρ+c*K:=by positivity
  have hcone:∀k≤m-h,D (h+k)≤K*U (h+k):=by
    intro k
    induction k with
    | zero=>intro _;simp only [Nat.add_zero,hmatch]; exact mul_nonneg hK.le (hU h hm)
    | succ k ih=>
      intro hk
      by_contra! hbad
      have hj:h+k<m:=by omega
      have H₁:=hd (h+k) (by omega) hj
      have H₂:=hu (h+k) (by omega) hj
      rw [Nat.add_succ] at hbad
      have H₃:=ih (by omega)
      have hratio:U (h+k+1)<D (h+k+1)/K:=(lt_div_iff₀ hK).mpr (by simpa [mul_comm] using hbad)
      have h1:(a-b/K)*D (h+k+1)≤D (h+k):=by
        have hb1:=mul_le_mul_of_nonneg_left hratio.le hb
        have he:b*(D (h+k+1)/K)=b/K*D (h+k+1):=by ring
        rw [he] at hb1
        linarith
      have h2:K*U (h+k)≤(ρ+c*K)*D (h+k+1):=by
        apply (mul_le_mul_of_nonneg_left H₂ hK.le).trans
        have he:=mul_le_mul_of_nonneg_left hratio.le hρ.le
        calc
          _≤K*(c*D (h+k+1)+ρ*(D (h+k+1)/K)):=by gcongr
          _=_:=by field_simp [hK.ne'];ring
      have hp:0<D (h+k+1):=lt_of_le_of_lt (mul_nonneg hK.le (hU _ (by omega))) hbad
      exact (not_lt_of_ge (h1.trans (H₃.trans h2))) (mul_lt_mul_of_pos_right hsep hp)
  have hcone':∀j,h≤j→j≤m→D j≤K*U j:=by
    intro j hh hj
    simpa [Nat.add_sub_of_le hh] using hcone (j-h) (by omega)
  refine ⟨hcone',?_⟩
  have hist:∀k≤m-h,U h≤(ρ+c*K)^k*U (h+k):=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      intro hk
      have hj:h+k<m:=by omega
      have H:U (h+k)≤(ρ+c*K)*U (h+k+1):=by
        apply (hu _ (by omega) hj).trans
        calc
          _≤c*(K*U (h+k+1))+ρ*U (h+k+1):=
            add_le_add (mul_le_mul_of_nonneg_left (hcone' (h+k+1) (by omega) (by omega)) hc) le_rfl
          _=_:=by ring
      exact (ih (by omega)).trans (by
        rw [pow_succ,mul_assoc,Nat.add_succ]
        exact mul_le_mul_of_nonneg_left H (pow_nonneg hσ0 _))
  simpa [Nat.add_sub_of_le hm] using hist (m-h) le_rfl

/-- The actual logarithmic loss at the moving starting index. -/
def uvInitialRate (ν:ℝ)(m:ℕ):ℝ:=(1+(Real.log (m:ℝ))^ν)/m

theorem uvInitialRate_nonneg (ν:ℝ){m:ℕ}(hm:1≤m):
    0≤uvInitialRate ν m:=by
  unfold uvInitialRate
  exact div_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hm)) _)) (by positivity)

theorem uvInitialRate_tendsto (ν:ℝ):Tendsto (uvInitialRate ν) atTop (𝓝 0):=by
  have H: (fun x:ℝ=>Real.log x^ν)=o[atTop] (fun x:ℝ=>x):=by
    simpa only [Real.rpow_one] using isLittleO_log_rpow_rpow_atTop (s:=1) ν zero_lt_one
  have T: Tendsto (fun x:ℝ=>Real.log x^ν/x) atTop (𝓝 0):=
    (Asymptotics.isLittleO_iff_tendsto' (by filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx; exact fun hz=>(hx.ne' hz).elim)).mp H
  have H₁:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have H₂:Tendsto (fun n:ℕ=>Real.log (n:ℝ)^ν/n) atTop (𝓝 0):=T.comp tendsto_natCast_atTop_atTop
  change Tendsto (fun n:ℕ=>(1+Real.log (n:ℝ)^ν)/(n:ℝ)) atTop (𝓝 0)
  simpa [add_div,one_div] using H₁.add H₂

theorem weighted_initial_rate {m:ℕ}(hm:1≤m)(D U:ℕ→ℝ)
    {D₀ U₀ lam ν:ℝ}(hD₀:0≤D₀)(hU₀:0≤U₀)(hlam:0<lam)
    (hd:D m≤D₀/(m:ℝ))(hu:U m≤U₀*(Real.log (m:ℝ))^ν/Real.sqrt (m:ℝ)):
    weightedDifference D U lam m≤(D₀+lam*U₀)*uvInitialRate ν m:=by
  have hm':0<(m:ℝ):=by exact_mod_cast (show 0<m by omega)
  have hs:0<Real.sqrt (m:ℝ):=Real.sqrt_pos.2 hm'
  have hlog:0≤(Real.log (m:ℝ))^ν:=Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hm)) _
  unfold weightedDifference uvInitialRate
  calc
    _≤D₀/(m:ℝ)+lam/Real.sqrt (m:ℝ)*(U₀*(Real.log (m:ℝ))^ν/Real.sqrt (m:ℝ)):=
      add_le_add hd (mul_le_mul_of_nonneg_left hu (by positivity))
    _=(D₀+lam*U₀*(Real.log (m:ℝ))^ν)/m:=by
      field_simp [hs.ne',hm'.ne']
      rw [Real.sq_sqrt hm'.le]
      ring
    _≤_:=by
      rw [←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hm'.le
      nlinarith [mul_nonneg hD₀ hlog,mul_nonneg hlam.le hU₀]

/-- Uniform constant for the full weighted recurrence in Theorem 3. -/
theorem fixed_endpoint_uv_rate {h:ℕ}(hh:1≤h){A B C ρ D₀ U₀ ν:ℝ}
    (hA:0≤A)(hB:0≤B)(hC:0≤C)(hρ:0≤ρ)(hstable:ρ*rootRatio h<1)
    (hD₀:0≤D₀)(hU₀:0≤U₀):
    ∃K≥0,∀m≥h,∀D U:ℕ→ℝ,
      (∀j≤m,0≤D j)→(∀j≤m,0≤U j)→
      D m≤D₀/(m:ℝ)→U m≤U₀*(Real.log (m:ℝ))^ν/Real.sqrt (m:ℝ)→
      (∀j,h≤j→j<m→D j≤(1+A/((j:ℝ)+1)^2)*D (j+1)+B/Real.sqrt ((j:ℝ)+1)*U (j+1))→
      (∀j,h≤j→j<m→U j≤ρ*U (j+1)+C/(((j:ℝ)+1)*Real.sqrt ((j:ℝ)+1))*D (j+1))→
      D h+U h≤K*uvInitialRate ν m:=by
  obtain ⟨lam,hlam,hweight⟩:=exists_weight hB hstable
  let K₀:=(1+Real.sqrt (h:ℝ)/lam)*Real.exp ((A+lam*C*rootRatio h)/h)
  have hK₀:0≤K₀:=by dsimp [K₀];positivity
  refine ⟨K₀*(D₀+lam*U₀),by positivity,?_⟩
  intro m hm D U hD hU hd₀ hu₀ hd hu
  calc
    _≤K₀*weightedDifference D U lam m:=
      weighted_endpoint_bound hh hm D U hA hB hC hρ hlam hweight hD hU hd hu
    _≤K₀*((D₀+lam*U₀)*uvInitialRate ν m):=
      mul_le_mul_of_nonneg_left (weighted_initial_rate (hh.trans hm) D U hD₀ hU₀ hlam hd₀ hu₀) hK₀
    _=_:=by ring

end TruthMines.Results.YangMills4DMassGap.FixedUV
end
