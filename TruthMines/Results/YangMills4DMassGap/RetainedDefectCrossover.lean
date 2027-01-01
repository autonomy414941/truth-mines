/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! # The compactified retained-defect crossover

The equivalence is conditional on the uniform true two-box tail
estimate: entering the threshold at a scale forces a small tail at
all later scales, with a bound independent of the ultraviolet
index. No finite boundedness of the defects at a fixed scale is
assumed. All limsups and coordinatewise limiting trajectories live
in extended nonnegative reals. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal
namespace TruthMines.Results.YangMills4DMassGap.ContinuumBridge

/-- An eventual common dyadic scale where the prescribed defect
threshold is reached. -/
def DefectCommonEntry (A:ℕ→ℕ→ℝ≥0∞)(τ:ℝ≥0∞):Prop:=
  ∃ p,∀ᶠ N in atTop,A N p≤τ

def DefectStrictLimsupEntry (A:ℕ→ℕ→ℝ≥0∞)(τ:ℝ≥0∞):Prop:=
  ∃ p,limsup (fun N=>A N p) atTop<τ

def DefectSubseqCrossover (A:ℕ→ℕ→ℝ≥0∞)(τ:ℝ≥0∞):Prop:=
  ∀ (φ:ℕ→ℕ)(a:ℕ→ℝ≥0∞),StrictMono φ→
    (∀ p,Tendsto (fun j=>A (φ j) p) atTop (𝓝 (a p)))→(⨅ p,a p)<τ

def DefectSubseqVanishing (A:ℕ→ℕ→ℝ≥0∞):Prop:=
  ∀ (φ:ℕ→ℕ)(a:ℕ→ℝ≥0∞),StrictMono φ→
    (∀ p,Tendsto (fun j=>A (φ j) p) atTop (𝓝 (a p)))→Tendsto a atTop (𝓝 0)

def DefectUniformVanishing (A:ℕ→ℕ→ℝ≥0∞):Prop:=
  Tendsto (fun p=>limsup (fun N=>A N p) atTop) atTop (𝓝 0)

/-- The genuine conditional uniform tail property. The positive
offset and entry threshold are part of this hypothesis. -/
def UniformDefectTail (A:ℕ→ℕ→ℝ≥0∞)(τ:ℝ≥0∞)(g:ℕ→ℝ≥0∞):Prop:=
  ∀ N p k,1≤k→A N p≤τ→A N (p+k)≤g k

private theorem crossover_tendsto_zero_of_tail {a g:ℕ→ℝ≥0∞}{p:ℕ}
    (hg:Tendsto g atTop (𝓝 0))
    (h:∀k,1≤k→a (p+k)≤g k):Tendsto a atTop (𝓝 0):=by
  have ht:Tendsto (fun n:ℕ=>g (n-p)) atTop (𝓝 0):=
    hg.comp (tendsto_sub_atTop_nat p)
  have hb:∀ᶠ n in atTop,a n≤g (n-p):=by
    filter_upwards [eventually_ge_atTop (p+1)] with n hn
    have H:=h (n-p) (by omega)
    rwa [Nat.add_sub_of_le (by omega)] at H
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _=>bot_le) hb

private theorem crossover_common_uniform {A:ℕ→ℕ→ℝ≥0∞}{τ:ℝ≥0∞}{g:ℕ→ℝ≥0∞}
    (hg:Tendsto g atTop (𝓝 0))(hTail:UniformDefectTail A τ g)
    (h:DefectCommonEntry A τ):DefectUniformVanishing A:=by
  obtain ⟨p,hp⟩:=h
  apply crossover_tendsto_zero_of_tail hg (p:=p)
  intro k hk
  apply limsup_le_of_le (by isBoundedDefault)
  exact hp.mono fun N hN=>hTail N p k hk hN

private theorem crossover_uniform_strict {A:ℕ→ℕ→ℝ≥0∞}{τ:ℝ≥0∞}
    (hτ:0<τ)(h:DefectUniformVanishing A):DefectStrictLimsupEntry A τ:=by
  have H:=h.eventually (gt_mem_nhds hτ)
  obtain ⟨p,hp⟩:=Filter.eventually_atTop.mp H
  exact ⟨p,hp p le_rfl⟩

private theorem crossover_strict_common {A:ℕ→ℕ→ℝ≥0∞}{τ:ℝ≥0∞}
    (h:DefectStrictLimsupEntry A τ):DefectCommonEntry A τ:=by
  obtain ⟨p,hp⟩:=h
  exact ⟨p,(eventually_lt_of_limsup_lt hp (by isBoundedDefault)).mono fun _ hN=>hN.le⟩

private theorem crossover_common_subseq_vanish {A:ℕ→ℕ→ℝ≥0∞}{τ:ℝ≥0∞}{g:ℕ→ℝ≥0∞}
    (hg:Tendsto g atTop (𝓝 0))(hTail:UniformDefectTail A τ g)
    (h:DefectCommonEntry A τ):DefectSubseqVanishing A:=by
  obtain ⟨p,hp⟩:=h
  intro φ a hφ ha
  apply crossover_tendsto_zero_of_tail hg (p:=p)
  intro k hk
  exact le_of_tendsto_of_tendsto (ha (p+k)) tendsto_const_nhds
    ((hφ.tendsto_atTop.eventually hp).mono fun j hj=>hTail (φ j) p k hk hj)

private theorem crossover_subseq_vanish_hit {A:ℕ→ℕ→ℝ≥0∞}{τ:ℝ≥0∞}
    (hτ:0<τ)(h:DefectSubseqVanishing A):DefectSubseqCrossover A τ:=by
  intro φ a hφ ha
  have H:∀ᶠ p in atTop,a p<τ:=(h φ a hφ ha).eventually (gt_mem_nhds hτ)
  obtain ⟨p,hp⟩:=Filter.eventually_atTop.mp H
  exact (iInf_le a p).trans_lt (hp p le_rfl)

private theorem crossover_subseq_hit_common {A:ℕ→ℕ→ℝ≥0∞}{τ:ℝ≥0∞}{g:ℕ→ℝ≥0∞}
    (hτ:0<τ)(hg:Tendsto g atTop (𝓝 0))(hTail:UniformDefectTail A τ g)
    (h:DefectSubseqCrossover A τ):DefectCommonEntry A τ:=by
  by_contra hnot
  obtain ⟨K,hK⟩:=Filter.eventually_atTop.mp (hg.eventually (gt_mem_nhds hτ))
  have hbad(p N:ℕ):∃ M≥N,τ<A M p:=by
    by_contra! hN
    apply hnot
    exact ⟨p,Filter.eventually_atTop.2 ⟨N,hN⟩⟩
  choose chooseN hchooseN hchooseFail using hbad
  let K' := max K 1
  let φ:ℕ→ℕ:=Nat.rec (chooseN K' 0) (fun j n=>chooseN (j+1+K') (n+1))
  have hφ:StrictMono φ:=strictMono_nat_of_lt_succ fun j=>lt_of_lt_of_le (Nat.lt_succ_self _) (hchooseN _ _)
  have hfail(j:ℕ):τ<A (φ j) (j+K'):=by
    cases j
    · simpa [φ] using hchooseFail K' 0
    · exact hchooseFail _ _
  have hlate(p:ℕ):∀ᶠ j in atTop,τ<A (φ j) p:=by
    filter_upwards [eventually_ge_atTop p] with j hj
    by_contra! H
    have hk:1≤j+K'-p:=by dsimp [K']; omega
    have hKk:K≤j+K'-p:=by dsimp [K']; omega
    have Q:=hTail (φ j) p (j+K'-p) hk H
    rw [Nat.add_sub_of_le (by omega)] at Q
    exact (not_lt_of_ge Q) ((hK _ hKk).trans (hfail j))
  obtain ⟨a,ψ,hψ,ha⟩:=CompactSpace.tendsto_subseq (fun j=>A (φ j))
  have hseq:∀ p,Tendsto (fun n=>A (φ (ψ n)) p) atTop (𝓝 (a p)):=by
    intro p
    exact (continuous_apply p).continuousAt.tendsto.comp ha
  have ha_ge(p:ℕ):τ≤a p:=le_of_tendsto_of_tendsto tendsto_const_nhds (hseq p)
    ((hψ.tendsto_atTop.eventually (hlate p)).mono fun _ hj=>hj.le)
  have hh:=h (φ∘ψ) a (hφ.comp hψ) hseq
  exact (not_lt_of_ge (le_iInf ha_ge)) hh

/-- All five precise crossover conditions are equivalent under
the same uniform true contraction-tail input. -/
theorem retainedDefect_five_conditions (A:ℕ→ℕ→ℝ≥0∞)(τ:ℝ≥0∞)(g:ℕ→ℝ≥0∞)
    (hτ:0<τ)(hg:Tendsto g atTop (𝓝 0))(hTail:UniformDefectTail A τ g):
    (DefectCommonEntry A τ↔DefectStrictLimsupEntry A τ) ∧
    (DefectCommonEntry A τ↔DefectSubseqCrossover A τ) ∧
    (DefectCommonEntry A τ↔DefectSubseqVanishing A) ∧
    (DefectCommonEntry A τ↔DefectUniformVanishing A):=by
  have h15:=crossover_common_uniform hg hTail
  have h52:=crossover_uniform_strict (A:=A) hτ
  have h21:=crossover_strict_common (A:=A) (τ:=τ)
  have h14:=crossover_common_subseq_vanish hg hTail
  have h43:=crossover_subseq_vanish_hit (A:=A) hτ
  have h31:=crossover_subseq_hit_common hτ hg hTail
  exact ⟨⟨h52∘h15,h21⟩,⟨h43∘h14,h31⟩,⟨h14,h31∘h43⟩,⟨h15,h21∘h52⟩⟩

/-- The source's threshold in the compactification. -/
def retainedDefectThreshold : ℝ≥0∞ := ENNReal.ofReal (23/1000:ℝ)

def retainedTail (y c:ℝ)(k:ℕ):ℝ≥0∞:=
  ENNReal.ofReal (2*y*Real.exp (-c*(2:ℝ)^k))

theorem retainedTail_tendsto_zero {y c:ℝ}(hc:0<c):
    Tendsto (retainedTail y c) atTop (𝓝 0):=by
  have ht:Tendsto (fun k:ℕ=>(2:ℕ)^k) atTop atTop:=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hq:|Real.exp (-c)|<1:=by
    rw [abs_of_pos (Real.exp_pos _),←Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have he:Tendsto (fun k:ℕ=>(Real.exp (-c))^((2:ℕ)^k)) atTop (𝓝 0):=
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq).comp ht
  have h:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (he.const_mul (2*y))
  rw [mul_zero] at h
  have E(k:ℕ):Real.exp (-c*(2:ℝ)^k)=Real.exp (-c)^((2:ℕ)^k):=by
    rw [←Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [show retainedTail y c=(fun k:ℕ=>ENNReal.ofReal (2*y*Real.exp (-c)^((2:ℕ)^k))) from by
    funext k; unfold retainedTail; rw [E]]
  simpa [Function.comp_def] using h

/-- The paper's actual real retained defect, reindexed from p_min.
The only input beyond positive decay is the explicit uniform tail
statement for the actual family, not an assertion of UV entry. -/
def compactRetainedDefect (A:ℕ→ℕ→ℝ)(pMin:ℕ)(N k:ℕ):ℝ≥0∞:=
  ENNReal.ofReal (A N (pMin+k))

theorem compactRetainedDefect_commonEntry_iff (A:ℕ→ℕ→ℝ)(pMin:ℕ):
    DefectCommonEntry (compactRetainedDefect A pMin) retainedDefectThreshold↔
      ∃ p≥pMin,∀ᶠ N in atTop,A N p≤(23/1000:ℝ):=by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨pMin+k,by omega,?_⟩
    exact hk.mono fun _ h=>(ENNReal.ofReal_le_ofReal_iff (by norm_num : 0≤(23/1000:ℝ))).mp h
  · rintro ⟨p,hp,h⟩
    refine ⟨p-pMin,?_⟩
    filter_upwards [h] with N hN
    unfold compactRetainedDefect retainedDefectThreshold
    rw [Nat.add_sub_of_le hp]
    exact ENNReal.ofReal_le_ofReal hN

theorem actualRetainedDefect_five_conditions (A:ℕ→ℕ→ℝ)(pMin:ℕ){y c:ℝ}
    (hc:0<c)(_hy:0≤y)
    (hTail:∀ N p k,pMin≤p→1≤k→A N p≤(23/1000:ℝ)→
      A N (p+k)≤2*y*Real.exp (-c*(2:ℝ)^k)):
    let B:=compactRetainedDefect A pMin
    (DefectCommonEntry B retainedDefectThreshold↔DefectStrictLimsupEntry B retainedDefectThreshold) ∧
    (DefectCommonEntry B retainedDefectThreshold↔DefectSubseqCrossover B retainedDefectThreshold) ∧
    (DefectCommonEntry B retainedDefectThreshold↔DefectSubseqVanishing B) ∧
    (DefectCommonEntry B retainedDefectThreshold↔DefectUniformVanishing B):=by
  apply retainedDefect_five_conditions _ _ (retainedTail y c) (by unfold retainedDefectThreshold; positivity)
    (retainedTail_tendsto_zero hc)
  intro N p k hk hp
  have H:A N (pMin+p)≤(23/1000:ℝ):=
    (ENNReal.ofReal_le_ofReal_iff (by norm_num : 0≤(23/1000:ℝ))).mp hp
  exact ENNReal.ofReal_le_ofReal (by
    rw [←Nat.add_assoc]
    exact hTail N (pMin+p) k (by omega) hk H)

end TruthMines.Results.YangMills4DMassGap.ContinuumBridge
end
