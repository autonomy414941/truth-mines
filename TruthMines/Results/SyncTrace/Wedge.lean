module

public import TruthMines.Results.SyncTrace.Linear

/-!
# A uniform neighborhood for stable block inversion
-/

@[expose] public section

namespace TruthMines.Results.SyncTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped ComplexConjugate

variable {x y w : Bits} {i j k l m n N R r s d : ℕ}
variable {a b c t u δ ε E H B L K M A : ℝ} {z v q α β γ : ℂ}
variable {f g h : Signal} {P Q : Experiment Bits} {σ τ : Sym}
variable {C : Emission}

/-- The leading response of a whole block is well conditioned at the
scale δ. The length equation will be solved within distance 2Hδ of one. -/
structure Margin (H δ : ℝ) : Prop where
  large : 2 ≤ H
  positive : 0 < δ
  small : 128*H^5*δ ≤ 1

structure Wedge (δ : ℝ) (q : ℂ) : Prop where
  unit : ‖q‖ ≤ 1
  angle : ‖1-q‖^2 ≤ δ*(1-‖q‖)

lemma Wedge.one (δ : ℝ) : Wedge δ 1 := ⟨norm_one.le,by simp⟩

lemma Wedge.of_disk (hz : Disk a t r z) (ha : 0 ≤ a) (hr : r*t ≤ δ) : Wedge δ z :=
  ⟨hz.unit ha,hz.angle.trans (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (hz.unit ha)))⟩

lemma Wedge.near (h : Wedge δ q) (hδ : 0 ≤ δ) : Near δ q := by
  have hh := norm_sub_norm_le (1:ℂ) q
  rw [norm_one] at hh
  have hu := h.angle.trans (mul_le_mul_of_nonneg_left hh hδ)
  exact ⟨h.unit,by nlinarith [norm_nonneg (1-q)]⟩

namespace Margin

variable (m₀ : Margin H δ)
include m₀

lemma pos : 0 < H := by linarith [m₀.large]

lemma low (k : ℕ) (hk : k ≤ 5) : 128*H^k*δ ≤ 1 := by
  have hH := m₀.pos
  have hδ := m₀.positive
  have hh : 1 ≤ H := by linarith [m₀.large]
  refine le_trans ?_ m₀.small
  gcongr

lemma center (h : Wedge δ q) (hμ : 1 ≤ H*u) :
    ‖(u:ℂ)-1+q‖ ≤ u - (1-‖q‖)/4 := by
  have hH := m₀.pos
  have hδ := m₀.positive
  have hu : 0 < u := pos_of_mul_pos_right (by linarith : 0 < H*u) hH.le
  have hdu : 2*δ ≤ u := by
    apply le_of_mul_le_mul_left _ hH
    linarith [m₀.low 1 (by decide),mul_pos hH hδ]
  have hh := norm_sub_norm_le (1:ℂ) q
  rw [norm_one] at hh
  have hr := (h.near hδ.le).close
  have he : ‖(u:ℂ)-1+q‖^2 = u^2-u*(1-‖q‖^2)+(1-u)*‖1-q‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.one_re,Complex.one_im]
    ring
  apply le_of_sq_le_sq _ (by linarith)
  have he' : ‖q‖^2 ≤ ‖q‖ := by nlinarith [h.unit,norm_nonneg q]
  linarith only [he,mul_le_mul_of_nonneg_left he' hu.le,h.angle,
    mul_le_mul_of_nonneg_right hdu (sub_nonneg.mpr h.unit),
    mul_nonneg hu.le (sq_nonneg ‖1-q‖),sq_nonneg (1-‖q‖)]

lemma decay (h : Wedge δ q) :
    H*(2*H*‖1-q‖)^2 ≤ (1-‖q‖)/4 := by
  have hH := m₀.pos
  have hh := m₀.low 3 (by decide)
  linarith only [mul_le_mul_of_nonneg_left h.angle (show 0 ≤ H^3 by positivity),
    mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr h.unit),h.unit]

lemma lip (h : Wedge δ q) : H*(2*H*‖1-q‖)*H ≤ 1/2 := by
  have hH := m₀.pos
  have hh := (h.near m₀.positive.le).close
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ H^3 by positivity),m₀.low 3 (by decide)]

end Margin

end

end TruthMines.Results.SyncTrace
