module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Peak
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Dominance of the central lattice term
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge
open Finset Filter Complex
open scoped Topology ComplexConjugate Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V}
variable (H : HermitianPolarization L)

open scoped Classical

def error (t : ℝ) (v : L) := if v = 0 then 0 else Real.exp (-t * size H v)

def tail (t : ℝ) : ℝ := ∑' v, error H t v

def Large (n : ℕ) : Prop :=
  0 < n ∧ ∀ t : ℝ, (n:ℝ) / 3 ≤ t → tail H t < 1/2

theorem exp_neg_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ => Real.exp (-t * b)) atTop (𝓝 0) := by
  simp_rw [neg_mul]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hb))

variable [FiniteDimensional ℂ V] [DiscreteTopology L]

theorem summable_error {t : ℝ} (ht : 0 < t) : Summable (error H t) := by
  refine Summable.of_norm_bounded (gaussian H ht 0) ?_
  intro v
  simp only [zero_sub,size_neg,error]
  split
  · rw [norm_zero]
    exact (Real.exp_pos _).le
  · rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]

theorem tail_limit : Tendsto (tail H) atTop (𝓝 0) := by
  have he : (0 : ℝ) = ∑' _ : L, (0:ℝ) := by simp
  conv_rhs => rw [he]
  refine tendsto_tsum_of_dominated_convergence
    (f := error H) (g := fun _ => 0) (gaussian H one_pos 0) ?_ ?_
  · intro v
    by_cases h : v = 0
    · simp [error,h]
    have e : v.val ≠ 0 := fun he => h (Subtype.ext he)
    simpa only [error,ite_eq_right h] using exp_neg_limit (size_pos H e)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  intro v
  simp only [error,zero_sub,size_neg]
  split
  · rw [norm_zero]
    exact (Real.exp_pos _).le
  · rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_monotone (mul_le_mul_of_nonneg_right (neg_le_neg ht) (size_nonneg H v))

theorem exists_large : ∃ n, Large H n := by
  obtain ⟨t,ht⟩ := eventually_atTop.1
    ((tail_limit H).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (3*t))
  rw [max_lt_iff] at hn
  exact ⟨n,by exact_mod_cast hn.1,fun r hr => ht r (by linarith [hn.2])⟩

theorem central_estimate {t : ℝ} (ht : 0 < t) {f : L → ℂ} {M : ℝ}
    (hf : ∀ v, ‖f v‖ ≤ Real.exp (-t*size H v) * M) :
    ‖(∑' v, f v) - f 0‖ ≤ tail H t * M := by
  let g := fun v : L => if v = 0 then f 0 else 0
  have hg : Summable g := by
    exact (hasSum_single (f := g) 0 (fun v h => by simp [g,h])).summable
  have hs : Summable f := by
    refine Summable.of_norm_bounded ((gaussian H ht 0).mul_right M) ?_
    intro v
    simpa only [zero_sub,size_neg] using hf v
  have e : ∑' v, g v = f 0 := by simp [g]
  have b (v : L) : ‖f v - g v‖ ≤ error H t v * M := by
    by_cases h : v = 0
    · simp [h,g,error]
    simpa only [g,error,ite_eq_right h,sub_zero] using hf v
  rw [← e,← hs.tsum_sub hg,tail,← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (hs.sub hg).norm).trans
    (((hs.sub hg).norm).tsum_le_tsum b ((summable_error H ht).mul_right M))

theorem peak_diag {n : ℕ} (hn : Large H n) (a : V) : 1/2 < ‖peak H n a a‖ := by
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn.1
  have e := central_estimate H h₀ (f := piece H n a a) (M := 1)
    (fun v => by rw [piece_norm,sub_self,zero_sub,size_neg,mul_one])
  have h := norm_sub_norm_le (piece H n a a 0) (peak H n a a)
  rw [piece_norm,sub_self,Submodule.coe_zero,zero_sub,neg_zero,size_zero,mul_zero,
    Real.exp_zero,norm_sub_rev] at h
  change ‖peak H n a a - piece H n a a 0‖ ≤ _ at e
  linarith [hn.2 n (by linarith)]

theorem peak_decay {a z : V} (h : a-z ∉ L) :
    Tendsto (fun n => peak H n a z) atTop (𝓝 0) := by
  have he : (0 : ℂ) = ∑' _ : L, (0:ℂ) := by simp
  conv_rhs => rw [he]
  refine tendsto_tsum_of_dominated_convergence (f := fun n : ℕ => piece H n a z)
    (g := fun _ => 0) (gaussian H one_pos (a-z)) ?_ ?_
  · intro v
    have e : a-z-v.val ≠ 0 := fun hv => h (by rw [sub_eq_zero.mp hv];exact v.property)
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simp only [piece_norm]
    exact (exp_neg_limit (size_pos H e)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro v
  rw [piece_norm]
  exact Real.exp_monotone (mul_le_mul_of_nonneg_right
    (neg_le_neg (by exact_mod_cast hn)) (size_nonneg H _))

end Theta

end

end TruthMines.MixedRamification
