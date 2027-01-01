module

public import TruthMines.Results.DegreeTrace.Parameters

/-!
# Choosing the order for every sufficiently large graph size
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

open Filter

def scale (n : ℕ) := ((n:ℝ) / (log n)^5) ^ ((9:ℝ)⁻¹)

lemma scale_limit : Tendsto scale atTop atTop := by
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : Tendsto (fun n : ℕ => (n:ℝ)/(log n)^5) atTop atTop := by
    refine ((tendsto_exp_div_pow_atTop 5).comp hh).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply,exp_log (by positivity : 0 < (n:ℝ))]
  exact (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9⁻¹)).comp he

lemma scale_power (hl : 1 ≤ log n) : (scale n)^9 * (log n)^5 = n := by
  have ht : 0 < log n := by linarith
  have hh := rpow_inv_natCast_pow (by positivity : 0 ≤ (n:ℝ)/(log n)^5) (by decide : 9 ≠ 0)
  rw [Nat.cast_ofNat] at hh
  rw [scale,hh,div_mul_cancel₀ _ (by positivity)]

def divisor (p : Parameter) : ℝ := 6400*factor p

lemma divisor_large (p : Parameter) : 1 ≤ divisor p := by
  have hh : 100 ≤ (factor p:ℝ) := by exact_mod_cast factor_large p
  unfold divisor
  linarith

lemma scale_fits (p : Parameter) (hl : 1 ≤ log n)
    (hs : (s:ℝ) ≤ scale n / divisor p) (hu : (l:ℝ) ≤ 2*log n) :
    200 * factor p * s^9 * l^5 ≤ n := by
  have hd : 0 < divisor p := by linarith [divisor_large p]
  have hw : divisor p * s ≤ scale n := by rw [mul_comm]; exact (le_div_iff₀ hd).mp hs
  have he := one_le_pow₀ (divisor_large p) (n := 8)
  have h₁ : divisor p ≤ (divisor p)^9 := by
    rw [pow_succ']
    exact le_mul_of_one_le_right hd.le he
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  calc
    _ ≤ 200 * (factor p:ℝ) * s^9 * (2*log n)^5 := by gcongr
    _ = divisor p * (s:ℝ)^9 * (log n)^5 := by unfold divisor; ring
    _ ≤ (divisor p)^9 * (s:ℝ)^9 * (log n)^5 := by gcongr
    _ = (divisor p * s)^9 * (log n)^5 := by rw [mul_pow]
    _ ≤ (scale n)^9 * (log n)^5 := by gcongr
    _ = _ := scale_power hl

lemma scales (p : Parameter) :
    ∀ᶠ n : ℕ in atTop, ∃ s l : ℕ, 100 ≤ s ∧ 1 ≤ l ∧ log n ≤ l ∧
      200 * factor p * s^9 * l^5 ≤ n ∧ 1/(24*divisor p) * scale n ≤ (s:ℝ)/12 := by
  have hd : 0 < divisor p := by linarith [divisor_large p]
  have hh := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hh.eventually (eventually_ge_atTop 1),
    (scale_limit.atTop_div_const hd).eventually (eventually_ge_atTop 101)] with n hl hs
  change 1 ≤ log n at hl
  let l := ⌈log n⌉₊
  let s := ⌊scale n / divisor p⌋₊
  have h₁ : log n ≤ l := Nat.le_ceil _
  have h₂ : (l:ℝ) < log n+1 := Nat.ceil_lt_add_one (by linarith)
  have h₃ : scale n / divisor p < (s:ℝ)+1 := Nat.lt_floor_add_one _
  have h₄ : 100 ≤ (s:ℝ) := by linarith
  refine ⟨s,l,by exact_mod_cast h₄,by exact_mod_cast hl.trans h₁,h₁,
    scale_fits p hl (Nat.floor_le (by linarith)) (by linarith),?_⟩
  rw [show 1/(24*divisor p)*scale n = scale n/divisor p/24 by ring]
  linarith

end

end TruthMines.Results.DegreeTrace
