module

public import TruthMines.Results.BlackwellSharp.Direction
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform upper coefficient for all adaptive protocols

Fix a small e and consider right input frequencies above 1−e as
nearly deterministic. The limiting premium is ln 2/(ln 2−h(e)),
which can be made arbitrarily close to one.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel (ln2_pos)
open scoped Classical

open scoped Topology

namespace Outer

private theorem linear_decay :
    Tendsto (fun s : ℝ ↦ 16*(1+2*s)*exp (-s)) atTop (𝓝 0) := by
  have hh := (tendsto_exp_neg_atTop_nhds_zero.const_mul (16:ℝ)).add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 32)
  rw [mul_zero,mul_zero,zero_add] at hh
  exact hh.congr fun s ↦ by ring

private theorem square_decay {e : ℝ} (he : 0 < e) :
    Tendsto (fun s : ℝ ↦ 32*s^2*exp (-e*s)) atTop (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 e he).const_mul (32:ℝ)
  rw [mul_zero] at hh
  exact hh.congr fun s ↦ by rw [Real.rpow_two,mul_assoc]

theorem remainder_zero : Tendsto remainder atTop (𝓝 0) := by
  have hh := ((tendsto_exp_neg_atTop_nhds_zero.const_mul (2:ℝ)).add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 8)).add
    ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul 8)
  norm_num only [mul_zero,zero_add] at hh
  exact hh.congr fun s ↦ by unfold remainder; ring

private theorem suitable {c : ℝ} (hc : 1 < c) : ∃ e : ℝ,
    0 < e ∧ e ≤ 1/2 ∧ binEntropy e < log 2 ∧ log 2/(log 2-binEntropy e) < c := by
  have h₀ : binEntropy 0 < log 2 := by simpa using ln2_pos
  have h₁ : log 2/(log 2-binEntropy 0) < c := by
    rwa [binEntropy_zero,sub_zero,div_self ln2_pos.ne']
  have hh : ContinuousAt (fun e ↦ log 2/(log 2-binEntropy e)) 0 := by
    fun_prop (disch := exact (sub_pos.mpr h₀).ne')
  have he : ContinuousAt binEntropy 0 := by fun_prop
  have hx : ∀ᶠ e in 𝓝 (0:ℝ),
      e < 1/2 ∧ binEntropy e < log 2 ∧ log 2/(log 2-binEntropy e) < c :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).and
      ((he.eventually (gt_mem_nhds h₀)).and (hh.eventually (gt_mem_nhds h₁)))
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hp,hu⟩ := (hpos.and (hx.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨e,he,hp.le,hu⟩

private theorem upper_exp {c : ℝ} (hc : 1 < c) :
    ∀ᶠ s in atTop, ∀ a : ℝ, Rates a ((1-exp (-2*s))*log 2) 1 →
      a ≤ binEntropy (exp (-2*s))/2 + c*exp (-2*s)*exp (-s) := by
  obtain ⟨e,he,hu,hg,hc'⟩ := suitable hc
  filter_upwards [eventually_ge_atTop (1:ℝ),linear_decay.eventually (gt_mem_nhds zero_lt_one),
    (square_decay he).eventually (gt_mem_nhds zero_lt_one),
    remainder_zero.eventually (gt_mem_nhds (sub_pos.mpr hc'))] with s hs h₁ h₂ h₃
  intro a ha
  have hh : Range s e := ⟨hs,h₁.le,h₂.le,he,hu,hg⟩
  apply (upper_price hh ha).trans
  gcongr
  linarith

end Outer

theorem upper {c : ℝ} (hc : 1 < c) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ a : ℝ, Rates a ((1-d)*log 2) 1 →
      a ≤ binEntropy d / 2 + c*d*√d := by
  have hs : Tendsto (fun d : ℝ ↦ -log d/2) (𝓝[>] 0) atTop :=
    (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).atTop_div_const (by norm_num : (0:ℝ) < 2)
  filter_upwards [hs.eventually (Outer.upper_exp hc),self_mem_nhdsWithin] with d h hd
  have hp : 0 < d := hd
  have h₁ : exp (-2*(-log d/2)) = d := by rw [show -2*(-log d/2) = log d by ring,exp_log hp]
  have h₂ : exp (-(-log d/2)) = √d := by
    apply (sq_eq_sq₀ (exp_pos _).le (sqrt_nonneg _)).mp
    rw [sq_sqrt hp.le,← exp_nat_mul]
    push_cast
    rwa [show 2*(-(-log d/2)) = -2*(-log d/2) by ring]
  simpa only [h₁,h₂] using h

end TruthMines.BMC.Corner.Sharp
