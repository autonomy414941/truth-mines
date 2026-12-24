module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Mix

/-!
# Uniform Gaussian domination in the multiplication formula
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

variable {n m : ℕ}

theorem size_shift (x y : V) : size H x / 2 - size H y ≤ size H (x-y) := by
  have e : size H (x-y-y) + size H x = 2 * size H (x-y) + 2 * size H y := by
    simp only [size,herm_sub_left,herm_sub_right,sub_re]
    ring
  linarith [size_nonneg H (x-y-y)]

theorem coeff_bound (hn : 0 < n) (hm : n ≤ m)
    (a b : V) (v : L) {M : ℝ} (hM : size H a ≤ M) :
    ‖coeff H n m b a v‖ ≤ Real.exp (-((n:ℝ)/6)*size H (b-v.val)) *
      Real.exp ((n:ℝ)/3*M) := by
  rw [coeff_norm,← Real.exp_add]
  apply Real.exp_monotone
  refine (mul_le_mul_of_nonneg_right (neg_le_neg (rate_ge hn hm))
    (size_nonneg H (b-v.val-a))).trans ?_
  have h : size H (b-v.val)/2 - M ≤ size H (b-v.val-a) := by
    linarith [size_shift H (b-v.val) a]
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]

theorem rate_eq (hn : 0 < n) (m : ℕ) : rate n m = n - (n:ℝ)^2/(n+m:ℝ) := by
  rw [rate]
  field_simp
  ring

theorem mix_distance (hn : 0 < n) (m : ℕ) (b a : V) :
    ((n+m:ℕ):ℝ) * size H (mix n m b a - a) =
      ((n:ℝ)^2/(n+m:ℝ)) * size H (b-a) := by
  rw [mix,add_sub_cancel_left,size_real,Nat.cast_add]
  field_simp

section

variable {r : ℕ → ℕ} {u : ℕ → V} {a : V}

theorem shrink_limit (n : ℕ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun i => (n:ℝ)^2 / (n+r i:ℝ)) atTop (𝓝 0) := by
  apply tendsto_const_nhds.div_atTop
  exact tendsto_atTop_mono (fun i => le_add_of_nonneg_left (Nat.cast_nonneg n))
    (tendsto_natCast_atTop_atTop.comp hr)

theorem rate_limit (hn : 0 < n) (hr : Tendsto r atTop atTop) :
    Tendsto (fun i => rate n (r i)) atTop (𝓝 (n:ℝ)) := by
  simp_rw [rate_eq hn]
  simpa only [sub_zero] using (shrink_limit n hr).const_sub (n:ℝ)

variable [FiniteDimensional ℂ V]

theorem mix_limit (hn : 0 < n) (hr : Tendsto r atTop atTop) (hu : Tendsto u atTop (𝓝 a))
    (b : V) :
    Tendsto (fun i => ((n+r i:ℕ):ℝ)*size H (mix n (r i) b (u i) - u i)) atTop (𝓝 0) := by
  simp_rw [mix_distance H hn]
  simpa only [zero_mul,Function.comp_def] using (shrink_limit n hr).mul
    (((continuous_size H).tendsto _).comp (hu.const_sub b))

theorem coeff_limit (hn : 0 < n) (hr : Tendsto r atTop atTop) (hu : Tendsto u atTop (𝓝 a))
    (b : V) (v : L) :
    Tendsto (fun i => coeff H n (r i) b (u i) v) atTop
      (𝓝 (factor H n b v * Complex.exp (-(n:ℂ)*size H (b-v.val-a)))) := by
  have h := (rate_limit hn hr).ofReal
  have g := (((continuous_size H).tendsto _).comp (hu.const_sub (b-v.val))).ofReal
  simpa only [coeff,ofReal_natCast,Function.comp_def] using
    ((h.neg.mul g).cexp.const_mul (factor H n b v))

theorem continuous_factor (n : ℕ) (b : V) : Continuous (factor H n b) := by
  have h : Continuous (fun x => herm H b x) := (functional H b).continuous
  have e : Continuous (fun x => herm H x b) := by
    simpa only [Function.comp_def,herm_symm] using Complex.continuous_conj.comp h
  exact Complex.continuous_exp.comp (continuous_const.mul (h.sub e))

end

end Theta

end

end TruthMines.MixedRamification
