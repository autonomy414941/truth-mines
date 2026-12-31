/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Analysis.EllipticRegularity.Analyticity.WeightedComposition
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

/-! # Converting uniform factorial derivative bounds into analyticity

The resulting formal power series consists of the actual Taylor
multilinear maps. Its equality with the function follows from the
one-dimensional Taylor remainder on each segment, not merely from
convergence of the formal derivatives.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric Finset Function
open scoped NNReal ENNReal ContDiff Topology Nat
namespace TruthMines.Core.Analysis.EllipticRegularity.Analyticity

variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem multilinear_norm_le_of_unit {n:ℕ} {T:E [×n]→L[ℝ] F} {C:ℝ}
    (hC:0≤C) (h:∀ v:Fin n→E,(∀ i,‖v i‖≤1)→‖T v‖≤C) : ‖T‖≤C := by
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  let w (i:Fin n) := ‖v i‖⁻¹ • v i
  have hw : ∀ i,‖w i‖≤1 := by
    intro i
    by_cases hv:v i=0
    · simp [w,hv]
    · have hp:=norm_pos_iff.2 hv
      rw [show w i=‖v i‖⁻¹ • v i by rfl,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hp.ne']
  have hvec : v=fun i=>‖v i‖ • w i := by
    funext i
    by_cases hv:v i=0
    · simp [w,hv]
    · have hp:=norm_pos_iff.2 hv
      simp [w,smul_smul,mul_inv_cancel₀ hp.ne']
  nth_rw 1 [hvec]
  rw [ContinuousMultilinearMap.map_smul_univ,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (h w hw) (by positivity)).trans_eq (mul_comm _ _)

private theorem line_iteratedDeriv {u:E→F} (hu:ContDiff ℝ ∞ u) (p v:E) (n:ℕ) (t:ℝ) :
    iteratedDeriv n (fun s:ℝ=>u (p+s • v)) t=iteratedFDeriv ℝ n u (p+t • v) (fun _=>v) := by
  let u' := fun z:E=>u (p+z)
  let L:ℝ→L[ℝ]E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hu' : ContDiff ℝ ∞ u' := hu.comp (contDiff_const.add contDiff_id)
  have he : (fun s:ℝ=>u (p+s • v)) = u' ∘ L := by
    funext s
    simp [u',L]
  rw [he,iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right hu' t (i:=n) (by simp)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  dsimp [u']
  rw [iteratedFDeriv_comp_add_left]
  simp [L]

/-- The usual local factorial derivative criterion for real analyticity,
with no prior assumption of a power-series representation. -/
theorem analyticAt_of_factorial_bound {u:E→F} (hu:ContDiff ℝ ∞ u) {p:E}
    {R K D:ℝ} (hR:0<R) (hK:0<K) (hD:0<D)
    (hb:∀ x∈Metric.ball p R,∀ n,‖iteratedFDeriv ℝ n u x‖≤K*D^n*(n.factorial:ℝ)) :
    AnalyticAt ℝ u p := by
  let r:ℝ≥0 := ⟨min (R/2) (1/(2*D)),by positivity⟩
  have hr:0<(r:ℝ):=lt_min (by positivity) (by positivity)
  have hrR:(r:ℝ)<R:=(min_le_left _ _).trans_lt (by linarith)
  have hDr:D*(r:ℝ)<1 := by
    calc
      _ ≤ D*(1/(2*D)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le
      _ = 1/2 := by field_simp
      _ < _ := by norm_num
  let P:FormalMultilinearSeries ℝ E F := fun n=>(n.factorial:ℝ)⁻¹ • iteratedFDeriv ℝ n u p
  have hpnorm (n:ℕ) : ‖P n‖≤K*D^n := by
    have hn:(0:ℝ)<n.factorial:=by exact_mod_cast Nat.factorial_pos n
    dsimp [P]
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ (n.factorial:ℝ)⁻¹*(K*D^n*(n.factorial:ℝ)) :=
        mul_le_mul_of_nonneg_left (hb p (mem_ball_self hR) n) (by positivity)
      _ = _ := by field_simp
  have hsum : Summable (fun n=>‖P n‖*(r:ℝ)^n) :=
    Summable.of_nonneg_of_le (fun _=>by positivity) (fun n=>show ‖P n‖*(r:ℝ)^n≤K*(D*r)^n by
      rw [mul_pow]
      calc
        _ ≤ (K*D^n)*(r:ℝ)^n := mul_le_mul_of_nonneg_right (hpnorm n) (by positivity)
        _ = _ := by ring)
      ((summable_geometric_of_lt_one (by positivity : 0≤D*(r:ℝ)) hDr).mul_left K)
  have hradius:=P.le_radius_of_summable_norm hsum
  refine ⟨P,(r:ℝ≥0∞),⟨hradius,by exact_mod_cast hr,?_⟩⟩
  intro y hy
  have hy' : ‖y‖<(r:ℝ) := by
    rw [mem_eball_zero_iff] at hy
    exact_mod_cast hy
  let q:=D*‖y‖
  have hq:0≤q:=mul_nonneg hD.le (norm_nonneg _)
  have hq1:q<1:=(mul_lt_mul_of_pos_left hy' hD).trans hDr
  let line:=fun t:ℝ=>u (p+t • y)
  have hline:ContDiff ℝ ∞ line:=hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hray (t:ℝ) (ht:t∈Icc (0:ℝ) 1) : p+t • y∈Metric.ball p R := by
    rw [mem_ball,dist_eq_norm]
    have h : p+t • y-p=t • y:=by abel
    rw [h,norm_smul,Real.norm_of_nonneg ht.1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy').trans hrR
  have hwithin (j:ℕ) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
      iteratedDerivWithin j line (Icc (0:ℝ) 1) t=iteratedFDeriv ℝ j u (p+t • y) (fun _=>y) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num))
      (hline.contDiffAt.of_le (by simp)) ht]
    exact line_iteratedDeriv hu p y j t
  have hrem (n:ℕ) :
      ‖(∑ j∈Finset.range (n+1),P j (fun _=>y))-u (p+y)‖≤K*((n:ℝ)+1)*q^(n+1) := by
    have hn (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
        ‖iteratedDerivWithin (n+1) line (Icc (0:ℝ) 1) t‖≤K*q^(n+1)*((n+1).factorial:ℝ) := by
      rw [hwithin _ _ ht]
      calc
        _ ≤ ‖iteratedFDeriv ℝ (n+1) u (p+t • y)‖*‖y‖^(n+1) := by
          simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
            (iteratedFDeriv ℝ (n+1) u (p+t • y)).le_opNorm (fun _=>y)
        _ ≤ (K*D^(n+1)*((n+1).factorial:ℝ))*‖y‖^(n+1) :=
          mul_le_mul_of_nonneg_right (hb _ (hray t ht) _) (by positivity)
        _ = _ := by dsimp [q]; rw [mul_pow]; ring
    have hh := taylor_mean_remainder_bound (n:=n) (a:=0) (b:=1) (x:=1)
      (by norm_num) (hline.of_le (by simp)).contDiffOn (by norm_num) hn
    have he : taylorWithinEval line n (Icc (0:ℝ) 1) 0 1 =
        ∑ j∈Finset.range (n+1),P j (fun _=>y) := by
      rw [taylor_within_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [hwithin j 0 (by norm_num)]
      simp [P]
    rw [he] at hh
    simp only [sub_zero,one_pow,mul_one] at hh
    have hline1 : line 1=u (p+y) := by simp [line]
    rw [hline1] at hh
    rw [norm_sub_rev]
    refine hh.trans_eq ?_
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp [Nat.factorial_ne_zero]
    <;> ring
  have hlim : Tendsto (fun n:ℕ=>K*((n:ℝ)+1)*q^(n+1)) atTop (𝓝 0) := by
    have hh:=(tendsto_const_nhds (x:=K)).mul
      ((tendsto_self_mul_const_pow_of_lt_one hq hq1).comp (tendsto_add_atTop_nat 1))
    simpa only [mul_zero,Function.comp_apply,Nat.cast_add,Nat.cast_one,mul_assoc] using hh
  have hlim' : Tendsto (fun n:ℕ=>∑ j∈Finset.range (n+1),P j (fun _=>y)) atTop (𝓝 (u (p+y))) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _=>norm_nonneg _) hrem hlim)
  apply hasSum_of_subseq_of_summable (P.summable_norm_apply (Metric.eball_subset_eball hradius hy))
    (tendsto_finset_range.comp (tendsto_add_atTop_nat 1))
  exact hlim'

end TruthMines.Core.Analysis.EllipticRegularity.Analyticity
