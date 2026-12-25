module

public import TruthMines.Results.SidonEntropy.Entropy

/-!
# Sharpness of the Rényi order range

Above the larger root, the derivative of the odds comparison at
one changes sign. A small bias in two identical binary inputs
then beats the uniform laws, as in Gu's Proposition 5.10.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonEntropy

open Finset Function Real
open scoped Classical

open Filter Topology

private theorem near {a : ℝ} (hh : 4*a-2 < (2:ℝ)^a) :
    ∃ b : ℝ, 1 < b ∧ ∀ x ∈ Set.Ioo 1 b, gap x a - (2 : ℝ)^a / 2 * (x-1) < 0 := by
  let f (x : ℝ) := gap x a - (2 : ℝ)^a / 2 * (x-1)
  have hd : HasDerivAt f (2*a-1-(2 : ℝ)^a / 2) 1 := by
    have hu := Real.hasDerivAt_rpow_const (x := (1:ℝ)) (p := a) (Or.inl one_ne_zero)
    have hv := Real.hasDerivAt_rpow_const (x := (1:ℝ)) (p := 1-a) (Or.inl one_ne_zero)
    convert (hu.sub hv).sub (((hasDerivAt_id' (1:ℝ)).sub_const 1).const_mul ((2:ℝ)^a / 2)) using 1
    · rfl
    · simp
      ring
  have he : f 1 = 0 := by simp [f,gap]
  have ht := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (a := (1:ℝ)))
  have hl := ht.eventually (gt_mem_nhds (show 2*a-1-(2:ℝ)^a / 2 < 0 by linarith))
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  refine ⟨b,hb,fun x hx ↦ ?_⟩
  have hg : slope f 1 x < 0 := hb' hx
  rwa [slope_def_field,he,sub_zero,div_lt_iff₀ (sub_pos.mpr hx.1),zero_mul] at hg

theorem beats_binary {a : ℝ} (ha : 1 < a) (hh : 4*a-2 < (2:ℝ)^a) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ binary a 0 < binary a t := by
  obtain ⟨b,hb,hb'⟩ := near hh
  let t := (b-1)/(b+1)
  have hp : 0 < t := div_pos (by linarith) (by linarith)
  have hu : t < 1 := (div_lt_one (by linarith : 0 < b+1)).mpr (by linarith)
  have hc := score_continuous (show 0 < a by linarith)
  have hm : StrictMonoOn (binary a) (Set.Icc (0:ℝ) t) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..)
      (f' := fun x ↦ (1-a) * (2*a) * change a (1+x) (1-x))
    · unfold binary
      fun_prop
    · rw [interior_Icc]
      exact fun _ h ↦ (binary_deriv a h.1 (h.2.trans hu)).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      have h₁ : 0 < 1+x := by linarith [hx.1]
      have h₂ : 0 < 1-x := by linarith [hx.2]
      have h₃ : x*(b+1) < b-1 := (lt_div_iff₀ (by linarith : 0 < b+1)).mp hx.2
      have h₄ := hb' ((1+x)/(1-x)) ⟨(one_lt_div h₂).mpr (by linarith [hx.1]),
        (div_lt_iff₀ h₂).mpr (by linarith)⟩
      rw [rewrite_change a h₁ h₂]
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (by linarith))
        (mul_neg_of_pos_of_neg (by positivity) h₄)
  exact ⟨t,hp,hu,hm ⟨le_rfl,hp.le⟩ ⟨hp.le,le_rfl⟩ hp⟩

end TruthMines.Results.SidonEntropy
