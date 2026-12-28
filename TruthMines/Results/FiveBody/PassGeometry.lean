module

public import TruthMines.Results.FiveBody.Jacobi

/-!
# Geometric bootstrap for a fast pass

Fix the binary by its labels at the reference time. The margin is
nonpositive when it is a closest pair, and negative when it is the
unique closest pair. The scalar A bounds separation times the squared
norm of either internal momentum, as supplied by energy.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open NormedSpace

def margin (m : PairMass) (x y : Space) :=
  ‖x‖ - min ‖y+m.l • x‖ ‖y+m.r • x‖

lemma strict_closest (m : PairMass) {x y : Space} (h : 2*‖x‖ < ‖y‖) :
    margin m x y < 0 := by
  have he (z : Space) (hz : ‖z‖ ≤ ‖x‖) : ‖x‖ < ‖y+z‖ := by
    have hu := norm_sub_norm_le y (y+z)
    rw [sub_add_cancel_left, norm_neg] at hu
    linarith
  exact sub_neg.mpr (lt_min (he _ (m.left_norm _)) (he _ (m.right_norm _)))

lemma fast_momentum {w : ℝ} {p₀ p : Space} (h₀ : ‖p₀‖ = w) (h : ‖p-p₀‖ ≤ w/2) :
    w/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2*w := by
  have ht := abs_sub_le_iff.mp ((abs_norm_sub_norm_le _ _).trans h)
  constructor <;> linarith [ht.1,ht.2, norm_nonneg p₀]

lemma fast_projection {w ρ : ℝ} {p₀ p : Space} (hw : 0 < w) (hρ : 0 < ρ)
    (h₀ : ‖p₀‖ = w) (h : ‖p-p₀‖ ≤ w/2) :
    ρ*w/2 ≤ ⟪normalize p₀,ρ • p⟫ := by
  have hn := norm_pos_iff.mp (h₀.symm ▸ hw : 0 < ‖p₀‖)
  have he : ⟪normalize p₀,p₀⟫ = w := by
    rw [NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_sq, h₀]
    field_simp
  have hp := (inner_bound (norm_normalize_eq_one_iff.mpr hn) _).trans h
  rw [inner_sub_right, he] at hp
  rw [real_inner_smul_right, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hp).1]) hρ.le

lemma fast_radius {w A : ℝ} {p x z : Space} (hw : 0 < w) (ha : 0 ≤ A)
    (hp : w/2 ≤ ‖p‖) (hx : ‖x‖*‖p‖^2 ≤ A) (hz : ‖x‖*‖z‖^2 ≤ A) :
    ‖x‖ ≤ 4*A/w^2 ∧ ‖spin x z‖ ≤ 2*A/w := by
  have h : ‖x‖*(w/2)^2 ≤ A := le_trans (by gcongr) hx
  have he : ‖x‖ ≤ 4*A/w^2 := by rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨he,(norm_spin_le x z).trans (le_of_sq_le_sq ?_ (by positivity))⟩
  calc
    _ = ‖x‖ * (‖x‖*‖z‖^2) := by ring
    _ ≤ 4*A/w^2 * A := by gcongr
    _ = _ := by ring

/-- Both the centrifugal lower bound and strict improvement of the
closest-pair part of the bootstrap. -/
lemma fast_gap (m : PairMass) {w A L : ℝ} {p₀ p x z y : Space} (hw : 0 < w)
    (ha : 0 ≤ A) (h₀ : ‖p₀‖ = w) (h : ‖p-p₀‖ ≤ w/2)
    (hx : ‖x‖*‖p‖^2 ≤ A) (hz : ‖x‖*‖z‖^2 ≤ A)
    (hl : L ≤ ‖spin x z + spin y p‖) (hk : 32*A < w*L) :
    L/(4*w) ≤ ‖y‖ ∧ margin m x y < 0 := by
  obtain ⟨hp,hp'⟩ := fast_momentum h₀ h
  obtain ⟨hr,hs⟩ := fast_radius hw ha hp hx hz
  have hs' : ‖spin x z‖ ≤ L/2 := hs.trans (by rw [div_le_iff₀ hw]; nlinarith)
  have hb : L/(4*w) ≤ ‖y‖ := by
    have hy := (norm_spin_le y p).trans (mul_le_mul_of_nonneg_left hp' (norm_nonneg y))
    rw [div_le_iff₀ (by positivity)]
    linarith [norm_add_le (spin x z) (spin y p)]
  refine ⟨hb, strict_closest m (lt_of_lt_of_le ?_ hb)⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (by norm_num)) ?_
  field_simp
  linarith

end TruthMines.FiveBody
