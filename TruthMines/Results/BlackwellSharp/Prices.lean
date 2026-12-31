module

public import TruthMines.Results.BlackwellSharp.Support
public import TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Rates

/-!
# From forecasts to directional rate bounds

On correct decodings use the tangent to the exponential at zero in
each Kraft bound. On errors a nonnegative description cost suffices.
The resulting finite-block bound applies to the same fixed-length
adaptive codes used by the construction.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner.Sharp

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical

open Converse
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.History
open scoped Topology

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  {ν L C : ℝ} {a b : ℝ} {n : ℕ}

private theorem kraft_average {z : A → ℝ} {g : A → A} (hz : ∀ a, 0 ≤ z a)
    (h : Fits univ g z) (E : A → Prop) (he : ∀ a, ¬ E a → g a = a) :
    (1 - avg (fun a ↦ ind (E a))) * log (mass A) ≤ avg z + avg (fun a ↦ ind (E a)) := by
  have hh (a : A) : (log (mass A) + 1) * (1-ind (E a)) ≤
      z a + mass A * kept a (g a) (z a) := by
    by_cases ha : E a
    · rw [ind_true ha,sub_self,mul_zero]
      exact add_nonneg (hz _) (mul_nonneg (mass_pos A).le (by unfold kept; split <;> positivity))
    · have h₀ := add_one_le_exp (log (mass A) - z a)
      rw [sub_eq_add_neg,exp_add,exp_log (mass_pos _)] at h₀
      rw [ind_false ha,kept,ite_eq_left (he a ha)]
      linarith
  have hs := avg_mono hh
  rw [avg_const_mul,avg_sub (fun _ ↦ 1) (fun a ↦ ind (E a)),avg_const,avg_add z,
    avg_const_mul,Fintype.card_mul_expect] at hs
  unfold Fits at h
  linarith

theorem Support.finite (r : Support ν L C) (hν : 0 ≤ ν) (hL : 0 ≤ L)
    {f : A → B → B} {g : A → B → A} (talk : Talk n f g) :
    (1 - error f g) * (log (mass A) + (L+ν) * log (mass B)) ≤
      n*C + (1+L+ν)*error f g := by
  obtain ⟨S,T,h₁,h₂,hs,ht,hb⟩ := prediction r talk (fun _ ↦ ()) (fun _ ↦ ())
  let E (a : A) (b : B) := f a b ≠ b ∨ g a b ≠ a
  have lv := avg_mono (fun b ↦ kraft_average (fun a ↦ (ht b a).1) (h₁.2 b)
    (fun a ↦ E a b) (fun _ h ↦ not_ne_iff.mp (fun he ↦ h (.inr he))))
  have rv := avg_mono (fun a ↦ kraft_average (fun b ↦ (hs a b).1) (h₂.2 a)
    (E a) (fun _ h ↦ not_ne_iff.mp (fun he ↦ h (.inl he))))
  have ov := avg_mono (fun a ↦ kraft_average (g := f a) (fun b ↦ (ht b a).2)
    (by simpa [group] using h₂.1 a ()) (E a) (fun _ h ↦ not_ne_iff.mp (fun he ↦ h (.inl he))))
  have hw (a : A) : avg (weighted ν L S T a) ≤ n*C := by
    apply le_of_mul_le_mul_left _ (mass_pos B)
    rw [Fintype.card_mul_expect]
    simpa [group,mass] using hb a ()
  have h := avg_mono hw
  unfold weighted at h
  simp only [avg_const_mul,avg_add,avg_const] at h
  simp only [mul_comm _ (log (mass A)),mul_comm _ (log (mass B)),avg_const_mul,avg_sub,avg_add,
    avg_const] at lv rv ov
  rw [avg_comm (fun b a ↦ ind (E a b)),avg_comm (fun b a ↦ T.recv b a)] at lv
  change (1-avg (fun a ↦ avg (fun b ↦ ind (E a b)))) *
    (log (mass A)+(L+ν)*log (mass B)) ≤ n*C+(1+L+ν)*avg (fun a ↦ avg (fun b ↦ ind (E a b)))
  linarith [mul_le_mul_of_nonneg_left rv hL,mul_le_mul_of_nonneg_left ov hν]

private theorem approx_support (r : Support ν L C) (hν : 0 ≤ ν) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (h : Rates a b 1) {δ : ℝ} (hd : 0 < δ) (hu : δ < 1) :
    (1-δ)*((a-δ)+(L+ν)*(b-δ)) ≤ (1+δ)*C + (1+L+ν)*δ := by
  obtain ⟨n,hn,L',R',k,f,g,h₁,h₂,hk,ht,he⟩ :=
    ((eventually_ge_atTop 1).and (h (1+δ) (by linarith) (a-δ) (by linarith)
      (b-δ) (by linarith) δ hd)).exists
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hq : (0:ℝ) < n := by linarith
  have hh := r.finite hν hL ht
  change (1 - error f g) * (size L' + (L+ν) * size R') ≤ _ at hh
  have hs := add_nonneg (size_nonneg L') (mul_nonneg (add_nonneg hL hν) (size_nonneg R'))
  have ha := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (add_nonneg hL hν))
  have hr := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu.le)
  have he' := mul_le_mul_of_nonneg_right (sub_le_sub_left he 1) hs
  have hw := mul_le_mul_of_nonneg_left he (show 0 ≤ 1+L+ν by positivity)
  have hb := mul_le_mul_of_nonneg_right hk hC
  apply le_of_mul_le_mul_left _ hq
  linarith [le_mul_of_one_le_left (show 0 ≤ (1+L+ν)*δ by positivity) hp]

theorem Support.line (r : Support ν L C) (hν : 0 ≤ ν) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (h : Rates a b 1) : a + (L+ν)*b ≤ C := by
  have hl : Continuous (fun δ ↦ (1-δ)*((a-δ)+(L+ν)*(b-δ))) := by fun_prop
  have hr : Continuous (fun δ ↦ (1+δ)*C + (1+L+ν)*δ) := by fun_prop
  have he : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (1-δ)*((a-δ)+(L+ν)*(b-δ)) ≤ (1+δ)*C + (1+L+ν)*δ := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num) : ∀ᶠ _ in 𝓝 _, _).filter_mono nhdsWithin_le_nhds]
      with δ hd hu
    exact approx_support r hν hL hC h hd hu
  simpa using le_of_tendsto_of_tendsto hl.continuousWithinAt hr.continuousWithinAt he

end TruthMines.BMC.Corner.Sharp
