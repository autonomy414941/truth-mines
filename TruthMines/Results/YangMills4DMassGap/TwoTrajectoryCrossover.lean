/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.TwoTrajectoryContraction
public import TruthMines.Results.YangMills4DMassGap.TerminalWeldCompactness
import Mathlib.Tactic

/-! # The uniform-response and uniform Cauchy mechanisms

The order of the refinement and box-size quantifiers matters. A
fixed-coupling crossover for each trajectory is not a uniform
crossover. This file uses the uniform summable increments derived
from the intensive response in the next file; or, separately, the
uniform Cauchy condition in the compactified supremum norm.
-/

@[expose] public noncomputable section
open Set Filter Finset
open scoped Topology ENNReal
namespace TruthMines.Results.YangMills4DMassGap.TwoTrajectory

def wilsonCrossoverEnvelope (k:ℕ):ℝ:=
  (1/36:ℝ)*Real.exp (-(169/200)*(2:ℝ)^k)

def wilsonCrossoverCap:ℝ:=(1/36:ℝ)*Real.exp (-(169/200))

/-- The source's rational comparison c_W < 0.012. -/
theorem wilsonCrossoverCap_lt : wilsonCrossoverCap<(12/1000:ℝ):=by
  have h:=Real.sum_le_exp_of_nonneg (x:=169/200) (by norm_num) 6
  norm_num [sum_range_succ,Nat.factorial] at h
  unfold wilsonCrossoverCap
  rw [Real.exp_neg]
  have hp:=Real.exp_pos (169/200:ℝ)
  apply (lt_div_iff₀ (by norm_num : (0:ℝ)<1000)).mpr
  have H:(1/36:ℝ)*1000<(12:ℝ)*Real.exp (169/200):=by linarith
  nlinarith [mul_pos hp (show 0<(12:ℝ) by norm_num),
    mul_inv_cancel₀ hp.ne']

theorem wilsonCrossoverEnvelope_le (k:ℕ):wilsonCrossoverEnvelope k≤wilsonCrossoverCap:=by
  unfold wilsonCrossoverEnvelope wilsonCrossoverCap
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  have h:1≤(2:ℝ)^k:=one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  nlinarith

theorem wilsonCrossoverEnvelope_tendsto:Tendsto wilsonCrossoverEnvelope atTop (𝓝 0):=by
  have he:|Real.exp (-(169/200:ℝ))|<1:=by
    rw [abs_of_pos (Real.exp_pos _),←Real.exp_zero]
    apply Real.exp_lt_exp.mpr;norm_num
  have hpow:Tendsto (fun k:ℕ=>(2:ℕ)^k) atTop atTop:=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have H:=((tendsto_pow_atTop_nhds_zero_of_abs_lt_one he).comp hpow).const_mul (1/36:ℝ)
  rw [mul_zero] at H
  convert H using 1
  funext k
  unfold wilsonCrossoverEnvelope
  simp only [Function.comp_apply]
  rw [←Real.exp_nat_mul]
  push_cast
  congr 2
  ring

/-- Hypothesis W after the exact bare/retained dyadic reindexing. -/
def FixedWilsonCrossover (a:ℕ→ℕ→ℝ)(q:ℕ→ℕ):Prop:=
  ∀ N p,q N≤p→a N p≤wilsonCrossoverEnvelope (p-q N)

theorem fixedWilson_cap {a:ℕ→ℕ→ℝ}{q:ℕ→ℕ}(hW:FixedWilsonCrossover a q)
    {n p:ℕ}(hp:q n≤p):a n p≤wilsonCrossoverCap:=
  (hW n p hp).trans (wilsonCrossoverEnvelope_le _)

theorem fixedWilson_row_tendsto {a:ℕ→ℕ→ℝ}{q:ℕ→ℕ}
    (ha:∀ n p,0≤a n p)(hW:FixedWilsonCrossover a q)(n:ℕ):
    Tendsto (a n) atTop (𝓝 0):=by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (wilsonCrossoverEnvelope_tendsto.comp (tendsto_sub_atTop_nat (q n)))
    (Eventually.of_forall fun p=>ha n p)
    ((eventually_ge_atTop (q n)).mono fun p hp=>hW n p hp)

def tailSup (a:ℕ→ℕ→ℝ)(m p:ℕ):ℝ:=sSup ((fun N=>a N p) '' Ici m)

def doubleTailSup (a:ℕ→ℕ→ℝ)(m q:ℕ):ℝ:=
  sSup ((fun p=>tailSup a m p) '' Ici q)

theorem tailSup_le {a:ℕ→ℕ→ℝ}{m p:ℕ}{C:ℝ}
    (h:∀ N≥m,a N p≤C):tailSup a m p≤C:=by
  unfold tailSup
  apply csSup_le ⟨a m p,Set.mem_image_of_mem (fun N=>a N p) (Set.mem_Ici.mpr (le_refl m))⟩
  rintro x ⟨N,hN,rfl⟩
  exact h N hN

theorem tailSup_nonneg {a:ℕ→ℕ→ℝ}{m p:ℕ}{C:ℝ}
    (ha:∀ N p,0≤a N p)(h:∀ N≥m,a N p≤C):0≤tailSup a m p:=by
  have hB:BddAbove ((fun N=>a N p) '' Ici m):=
    ⟨C,by rintro x ⟨N,hN,rfl⟩;exact h N hN⟩
  exact (ha m p).trans (le_csSup hB (Set.mem_image_of_mem (fun N=>a N p) (Set.mem_Ici.mpr (le_refl m))))

theorem doubleTailSup_le {a:ℕ→ℕ→ℝ}{m q:ℕ}{C:ℝ}
    (h:∀ N≥m,∀ p≥q,a N p≤C):doubleTailSup a m q≤C:=by
  apply csSup_le ⟨tailSup a m q,mem_image_of_mem _ le_rfl⟩
  rintro x ⟨p,hp,rfl⟩
  exact tailSup_le fun N hN=>h N hN p hp

/-- Telescoping a genuinely summable uniform response estimate. -/
theorem uniform_increment_bound (a:ℕ→ℕ→ℝ)(eta:ℕ→ℝ){H:ℝ}
    (hH:0≤H)(heta:∀ n,0≤eta n)(hs:Summable eta)
    (hstep:∀ n p,|a (n+1) p-a n p|≤16*H*eta n)
    {m N:ℕ}(hm:m≤N)(p:ℕ):
    |a N p-a m p|≤16*H*(∑' k:ℕ,eta (m+k)):=by
  have hsum:Summable (fun k=>eta (m+k)):=by
    simpa only [Nat.add_comm] using (summable_nat_add_iff m).2 hs
  have htel(k:ℕ):|a (m+k) p-a m p|≤16*H*(∑ i∈range k,eta (m+i)):=by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [sum_range_succ,Nat.add_succ]
      calc
        _=|(a (m+k+1) p-a (m+k) p)+(a (m+k) p-a m p)|:=by congr 1;ring
        _≤|a (m+k+1) p-a (m+k) p|+|a (m+k) p-a m p|:=abs_add_le _ _
        _≤16*H*eta (m+k)+16*H*(∑ i∈range k,eta (m+i)):=add_le_add (hstep _ _) ih
        _=_:=by ring
  have h:=htel (N-m)
  rw [Nat.add_sub_of_le hm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ (fun k _=>heta _)) (by positivity))

theorem summable_tail_tendsto (eta:ℕ→ℝ)(hs:Summable eta):
    Tendsto (fun m=>∑' k:ℕ,eta (m+k)) atTop (𝓝 0):=by
  have H: Tendsto (fun m:ℕ=>(∑' k:ℕ,eta k)-(∑ k∈range m,eta k)) atTop (𝓝 ((∑' k:ℕ,eta k)-(∑' k:ℕ,eta k))):=
    tendsto_const_nhds.sub hs.hasSum.tendsto_sum_nat
  have he (m:ℕ):(∑' k:ℕ,eta (m+k))=(∑' k:ℕ,eta k)-(∑ k∈range m,eta k):=by
    rw [←hs.sum_add_tsum_nat_add m]
    simp only [Nat.add_comm]
    ring
  simpa only [he,sub_self] using H

/-- A finite m always meets the budget for a genuinely summable
trajectory change; this does not estimate the scale q_m. -/
theorem exists_response_budget (eta:ℕ→ℝ)(hs:Summable eta)(H:ℝ):
    ∃ m≥1,16*H*(∑' k:ℕ,eta (m+k))≤(47/1000:ℝ):=by
  have h: Tendsto (fun m:ℕ=>16*H*(∑' k:ℕ,eta (m+k))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (summable_tail_tendsto eta hs).const_mul (16*H)
  obtain ⟨m,hm⟩:=eventually_atTop.mp (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<47/1000)))
  exact ⟨max m 1,le_max_right _ _,(hm _ (le_max_left _ _)).le⟩

/-- Theorem 8.2 with explicit common tail budget, and the correct
existential refinement starting point. A separate corollary handles
every prescribed starting index using finitely many crossover rows. -/
theorem uniform_response_crossover {a:ℕ→ℕ→ℝ}{q:ℕ→ℕ}(eta:ℕ→ℝ){H:ℝ}
    (hH:0≤H)(heta:∀ n,0≤eta n)(hs:Summable eta)
    (hW:FixedWilsonCrossover a q)
    (hstep:∀ n p,|a (n+1) p-a n p|≤16*H*eta n)
    (m:ℕ)(hbudget:16*H*(∑' k:ℕ,eta (m+k))≤(47/1000:ℝ)):
    doubleTailSup a m (q m)<(59/1000:ℝ) ∧
      ∀ N0,∃ p0,tailSup a N0 p0<(59/1000:ℝ):=by
  have hmain(N:ℕ)(hN:m≤N)(p:ℕ)(hp:q m≤p):
      a N p≤wilsonCrossoverCap+47/1000:=by
    have h:=uniform_increment_bound a eta hH heta hs hstep hN p
    have h' := (le_abs_self (a N p-a m p)).trans (h.trans hbudget)
    linarith [fixedWilson_cap hW hp]
  have hc:wilsonCrossoverCap+47/1000<(59/1000:ℝ):=by linarith [wilsonCrossoverCap_lt]
  refine ⟨(doubleTailSup_le hmain).trans_lt hc,?_⟩
  intro N0
  let p0:ℕ:=(range (m+1)).sup q
  have hp0:q m≤p0:=Finset.le_sup (mem_range.mpr (Nat.lt_succ_self _))
  refine ⟨p0,(tailSup_le ?_).trans_lt hc⟩
  intro N hN
  by_cases hh:m≤N
  · exact hmain N hh p0 hp0
  · have hq:q N≤p0:=Finset.le_sup (mem_range.mpr (by omega))
    exact (fixedWilson_cap hW hq).trans (by linarith)

/-- The uniform Cauchy condition as the actual compactified
supremum of absolute differences, so unbounded finite rows are
not silently assigned a zero real supremum. -/
def uniformError (a:ℕ→ℕ→ℝ)(m:ℕ):ℝ≥0∞:=
  ⨆ N : Ici m, ⨆ p:ℕ, ENNReal.ofReal |a N p-a m p|

theorem uniformError_tendsto_of_increments (a:ℕ→ℕ→ℝ)(eta:ℕ→ℝ){H:ℝ}
    (hH:0≤H)(heta:∀ n,0≤eta n)(hs:Summable eta)
    (hstep:∀ n p,|a (n+1) p-a n p|≤16*H*eta n):
    Tendsto (uniformError a) atTop (𝓝 0):=by
  have h(m:ℕ):uniformError a m≤ENNReal.ofReal (16*H*(∑' k:ℕ,eta (m+k))):=by
    apply iSup_le;intro N
    apply iSup_le;intro p
    exact ENNReal.ofReal_le_ofReal (uniform_increment_bound a eta hH heta hs hstep N.property p)
  have H' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((summable_tail_tendsto eta hs).const_mul (16*H))
  simp only [mul_zero,ENNReal.ofReal_zero] at H'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H'
    (Eventually.of_forall fun _=>bot_le) (Eventually.of_forall h)

/-- Theorem 10.1 (and the version with any prescribed starting
index). Uniform Cauchy control, not fixed-volume compactness,
transfers the individual vanishing rows to a uniform infrared limit. -/
theorem c0_uniformCauchy_bridge (a:ℕ→ℕ→ℝ)(ha:∀ n p,0≤a n p)
    (hrow:∀ n,Tendsto (a n) atTop (𝓝 0))
    (hCauchy:Tendsto (uniformError a) atTop (𝓝 0))(N0:ℕ):
    Tendsto (fun p=>tailSup a N0 p) atTop (𝓝 0):=by
  apply tendsto_order.2
  constructor
  · intro z hz
    have hε:0<(1:ℝ):=by norm_num
    have H:=hCauchy.eventually (gt_mem_nhds (by positivity:0<ENNReal.ofReal (1:ℝ)))
    obtain ⟨m,hm⟩:=eventually_atTop.mp H
    have hrows:∀ᶠ p in atTop,∀ j∈range (m+1),a j p<1:=
      (eventually_all_finset _).2 fun j _=>(hrow j).eventually (gt_mem_nhds hε)
    filter_upwards [hrows] with p hp
    have Hbound(N:ℕ)(hN:N0≤N):a N p≤2:=by
      by_cases hNm:m≤N
      · have hd:ENNReal.ofReal |a N p-a m p|<ENNReal.ofReal (1:ℝ):=
          (le_iSup_of_le ⟨N,hNm⟩ (le_iSup (fun p=>ENNReal.ofReal |a N p-a m p|) p)).trans_lt (hm m le_rfl)
        have hreal:|a N p-a m p|<1:=(ENNReal.ofReal_lt_ofReal_iff (by norm_num:0<(1:ℝ))).1 hd
        linarith [hp m (mem_range.mpr (by omega)),le_abs_self (a N p-a m p)]
      · exact (hp N (mem_range.mpr (by omega))).le.trans (by norm_num)
    exact hz.trans_le (tailSup_nonneg ha Hbound)
  · intro z hz
    have hε:0<z/3:=by positivity
    have H:=hCauchy.eventually (gt_mem_nhds (by positivity:0<ENNReal.ofReal (z/3)))
    obtain ⟨m,hm⟩:=eventually_atTop.mp H
    have hrows:∀ᶠ p in atTop,∀ j∈range (m+1),a j p<z/3:=
      (eventually_all_finset _).2 fun j _=>(hrow j).eventually (gt_mem_nhds hε)
    filter_upwards [hrows] with p hp
    have Hbound(N:ℕ)(hN:N0≤N):a N p≤2*z/3:=by
      by_cases hNm:m≤N
      · have hd:ENNReal.ofReal |a N p-a m p|<ENNReal.ofReal (z/3):=
          (le_iSup_of_le ⟨N,hNm⟩ (le_iSup (fun p=>ENNReal.ofReal |a N p-a m p|) p)).trans_lt (hm m le_rfl)
        have hreal:|a N p-a m p|<z/3:=(ENNReal.ofReal_lt_ofReal_iff hε).1 hd
        linarith [hp m (mem_range.mpr (by omega)),le_abs_self (a N p-a m p)]
      · exact (hp N (mem_range.mpr (by omega))).le.trans (by linarith)
    exact (tailSup_le Hbound).trans_lt (by linarith)

theorem response_uniform_vanishing (a:ℕ→ℕ→ℝ)(q:ℕ→ℕ)(eta:ℕ→ℝ){H:ℝ}
    (ha:∀ n p,0≤a n p)(hW:FixedWilsonCrossover a q)
    (hH:0≤H)(heta:∀ n,0≤eta n)(hs:Summable eta)
    (hstep:∀ n p,|a (n+1) p-a n p|≤16*H*eta n)(N0:ℕ):
    Tendsto (fun p=>tailSup a N0 p) atTop (𝓝 0):=
  c0_uniformCauchy_bridge a ha (fixedWilson_row_tendsto ha hW)
    (uniformError_tendsto_of_increments a eta hH heta hs hstep) N0

end TruthMines.Results.YangMills4DMassGap.TwoTrajectory
end
