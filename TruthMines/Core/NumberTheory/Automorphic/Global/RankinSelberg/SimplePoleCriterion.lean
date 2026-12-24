/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # First-order residue criteria for a normalized meromorphic germ -/

@[expose] public section
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace TruthMines.Core.NumberTheory.Automorphic.Global

/-- The first-order coefficient of a quotient germ whose denominator has a simple zero. -/
theorem tendsto_residue_of_quotient_germ {f N D : ℂ → ℂ} {a d : ℂ}
    (hN : ContinuousAt N a) (hD : HasDerivAt D d a) (hDa : D a = 0) (hd : d ≠ 0)
    (h : f =ᶠ[𝓝[≠] a] fun z => N z / D z) :
    Tendsto (fun z => (z-a)*f z) (𝓝[≠] a) (𝓝 (N a/d)) := by
  have hs : Tendsto (fun z => D z/(z-a)) (𝓝[≠] a) (𝓝 d) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hD).congr' ?_
    filter_upwards with z
    simp [slope_def_field,hDa]
  refine ((hN.tendsto.mono_left nhdsWithin_le_nhds).div hs hd).congr' ?_
  filter_upwards [h] with z hz
  change N z / (D z / (z-a)) = (z-a)*f z
  rw [hz,div_div_eq_mul_div]
  ring

/-- The residue determines the pole order when the contracted germ has a finite limit.
Unlike equality at a pole this uses the punctured neighbourhood. -/
theorem order_eq_neg_one_of_nonzero_residue {f : ℂ → ℂ} {a c : ℂ}
    (hf : MeromorphicAt f a) (hc : c ≠ 0)
    (hl : Tendsto (fun s => (s-a) * f s) (𝓝[≠] a) (𝓝 c)) :
    meromorphicOrderAt f a = (-1 : ℤ) := by
  let h : ℂ → ℂ := fun s => s-a
  have hh : MeromorphicAt h a := (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hsum : meromorphicOrderAt (h*f) a = 0 :=
    (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hh.mul hf)).mp ⟨c,hc,hl⟩
  rw [meromorphicOrderAt_mul hh hf, show meromorphicOrderAt h a = 1 from meromorphicOrderAt_id_sub_const] at hsum
  generalize he : meromorphicOrderAt f a = k at hsum ⊢
  induction k using WithTop.recTopCoe with
  | top => simp at hsum
  | coe k =>
    have hs : (1 : ℤ) + k = 0 := by exact_mod_cast hsum
    exact_mod_cast (show k = -1 by omega)

/-- A vanishing residue rules out a pole of a normalized meromorphic germ if the product
itself tends to zero. No separate abstract assumption of "at most a simple pole". -/
theorem analyticAt_of_zero_residue {f : ℂ → ℂ} {a : ℂ}
    (hf : MeromorphicNFAt f a)
    (hl : Tendsto (fun s => (s-a) * f s) (𝓝[≠] a) (𝓝 0)) :
    AnalyticAt ℂ f a := by
  let h : ℂ → ℂ := fun s => s-a
  have hh : MeromorphicAt h a := (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hsum : 0 < meromorphicOrderAt (h*f) a :=
    (tendsto_zero_iff_meromorphicOrderAt_pos (hh.mul hf.meromorphicAt)).mp hl
  rw [meromorphicOrderAt_mul hh hf.meromorphicAt,
    show meromorphicOrderAt h a = 1 from meromorphicOrderAt_id_sub_const] at hsum
  apply hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  generalize he : meromorphicOrderAt f a = k at hsum ⊢
  induction k using WithTop.recTopCoe with
  | top => simp
  | coe k =>
    have hs : (0 : ℤ) < 1+k := by exact_mod_cast hsum
    exact_mod_cast (show 0 ≤ k by omega)

/-- Detect a simple pole from the finite limit of the contracted normalized germ;
a vanishing limit is exactly the removable case. -/
theorem order_eq_neg_one_iff_residue_ne_zero {f : ℂ → ℂ} {a c : ℂ}
    (hf : MeromorphicNFAt f a)
    (hl : Tendsto (fun s => (s-a)*f s) (𝓝[≠] a) (𝓝 c)) :
    meromorphicOrderAt f a = (-1 : ℤ) ↔ c ≠ 0 := by
  refine ⟨?_, fun hc => order_eq_neg_one_of_nonzero_residue hf.meromorphicAt hc hl⟩
  rintro hp rfl
  have hord := hf.meromorphicOrderAt_nonneg_iff_analyticAt.mpr (analyticAt_of_zero_residue hf hl)
  rw [hp] at hord
  exact (by decide : ¬ (0 : ℤ) ≤ -1) (WithTop.coe_le_coe.mp hord)

end TruthMines.Core.NumberTheory.Automorphic.Global
