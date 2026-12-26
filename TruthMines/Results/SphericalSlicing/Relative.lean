module

public import TruthMines.Results.SphericalSlicing.Counts

/-!
# Reading off the relative direction from two Gaussian normals
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

def relative (p : E × E) := η (raw (gram p) p.2)

lemma relative_act (u : E ≃ₗᵢ[ℝ] E) (p : E × E) :
    relative (act u p) = relative p := by
  simp only [relative, gram_act]
  simp [raw, act]

lemma relative_range (p : E × E) : relative p = 0 ∨ ‖relative p‖ = 1 := by
  by_cases h : raw (gram p) p.2 = 0
  · left; simp [relative, h]
  · exact Or.inr (NormedSpace.norm_normalize h)

lemma raw_gram_im {p : E × E} (hp : p.1 ≠ 0) (hq : perp p ≠ 0) :
    (raw (gram p) p.2).im = ‖perp p‖ := by
  have hh : ⟪perp p,(gram p).2⟫ = ‖perp p‖ := by
    change ⟪perp p,‖perp p‖⁻¹ • perp p⟫ = ‖perp p‖
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hg := (gram_good hp hq).2.2
  rw [raw_im]
  unfold perp at hh
  rw [inner_sub_left, real_inner_smul_left, show ⟪η p.1,(gram p).2⟫ = 0 from hg,
    mul_zero, sub_zero] at hh
  exact hh

lemma lift_gram {p : E × E} (hp : p.1 ≠ 0) (hq : perp p ≠ 0) :
    lift (gram p) (raw (gram p) p.2) = p.2 := by
  rw [lift, raw_re, raw_gram_im hp hq, gram, real_inner_comm]
  simp only [NormedSpace.norm_smul_normalize]
  rw [perp, add_sub_cancel]

lemma relative_ne {p : E × E} (hp : p.1 ≠ 0) (hq : perp p ≠ 0) : relative p ≠ 0 := by
  have h : raw (gram p) p.2 ≠ 0 := by
    intro he
    have hh := raw_gram_im hp hq
    rw [he, Complex.zero_im] at hh
    exact (norm_ne_zero_iff.mpr hq) hh.symm
  simpa [relative] using h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E
local notation "N" => gaussianReal 0 1

lemma relative_measurable : Measurable (relative (E := E)) := by
  have hf := (measurable_gram (E := E)).fst
  have hs := (measurable_gram (E := E)).snd
  have h : Measurable (fun p : E × E => raw (gram p) p.2) := by unfold raw; fun_prop
  exact h.norm.inv.smul h

local notation "S" => sphere (0 : E) 1
variable (μ ν : Measure (sphere (0 : E) 1))

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma count_relative {p : E × E} (hp : p.1 ≠ 0) (hq : perp p ≠ 0) :
    count μ ν (relative p) (gram p) = discrepancy μ ν (hemi p.2) p.1 := by
  rw [count, discrepancy]
  congr 1
  apply gap_congr
  intro x
  rw [ite_eq_right (relative_ne hp hq), relative, NormedSpace.normalize, lift_smul,
    lift_gram hp hq]
  have hr : raw (gram p) p.2 ≠ 0 := by simpa [relative] using relative_ne hp hq
  rw [hemi, real_inner_smul_right, sign_scale (by positivity)]
  exact congrArg (fun t => hemi p.2 x * t) (hemi_normalize p.1 x)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
lemma count_zero (p : E × E) :
    count μ ν 0 (gram p) = discrepancy μ ν (fun _ => 1) p.1 := by
  simp only [count, discrepancy, ite_true, gram, hemi_normalize]

end TruthMines.SphericalSlicing
