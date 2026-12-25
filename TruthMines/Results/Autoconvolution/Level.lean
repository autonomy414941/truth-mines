module

public import TruthMines.Results.Autoconvolution.Bounds

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.Autoconvolution

variable {f g h : ℝ → ℝ} {x R S d M p : ℝ}

/-- The uniform probability density used to smooth a putative minimizing sequence. -/
def box (d : ℝ) : ℝ → ℝ := (Icc (-d) d).indicator (fun _ => (2*d)⁻¹)

lemma box_val (d x : ℝ) : box d x = if |x| ≤ d then (2*d)⁻¹ else 0 := by
  simp only [box, indicator, mem_Icc, abs_le]

lemma box_even (d : ℝ) : Function.Even (box d) := by
  intro t
  rw [box_val, box_val, abs_neg]

lemma box_prob (hd : 0 < d) : Prob (box d) d := by
  have hs : Within (box d) d := by
    intro x hx
    rw [box_val, ite_eq_right hx.not_ge]
  refine ⟨⟨measurable_const.indicator measurableSet_Icc,
    ⟨(2*d)⁻¹, by positivity, ?_⟩, d, hs⟩, ?_, hs, ?_⟩
  · intro x
    rw [box_val]
    split <;> simp [abs_of_pos hd]; positivity
  · intro x
    rw [box_val]
    split <;> positivity
  · rw [box, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, smul_eq_mul,
      max_eq_left (by linarith : 0 ≤ d - -d), show d - -d = 2*d by ring]
    exact mul_inv_cancel₀ (by positivity)

def levels (p : ℝ) : Set ℝ := {e | ∃ f, Prob f 1 ∧ energy p f = e}

def base (p : ℝ) : ℝ := sInf (levels p)

lemma levels_ne (p : ℝ) : (levels p).Nonempty :=
  ⟨_, box 1, box_prob one_pos, rfl⟩

lemma base_le (p : ℝ) (hf : Prob f 1) : base p ≤ energy p f := by
  refine csInf_le (s := levels p) ⟨0, ?_⟩ ⟨f, hf, rfl⟩
  rintro _ ⟨g, hg, rfl⟩
  exact integral_nonneg (fun _ => Real.rpow_nonneg (hg.sc _) _)

lemma base_pos (hp : 2 < p) : 0 < base p := by
  have ha : 0 < (4:ℝ)⁻¹ := by norm_num
  apply lt_of_lt_of_le (Real.rpow_pos_of_pos ha (p-1))
  apply le_csInf (levels_ne p)
  rintro e ⟨u, hu, rfl⟩
  have h := hu.convolve hu
  have hsup : Within (selfConv u) 2 := by simpa only [one_add_one_eq_two, selfConv] using h.supp
  have he : conv (box 2) (selfConv u) 0 = (4:ℝ)⁻¹ := by
    rw [conv_comm, conv]
    have he' : ∀ t, selfConv u t * box 2 (0-t) = (4:ℝ)⁻¹ * selfConv u t := by
      intro t
      rw [box_val, zero_sub, abs_neg]
      split
      · norm_num
        ring
      · rename_i ht
        rw [hsup t (lt_of_not_ge ht), zero_mul, mul_zero]
    simp_rw [he', integral_const_mul, selfConv, h.mass, mul_one]
  have hv := conv_point (p := p) (by linarith) (box_prob (by norm_num : (0:ℝ) < 2)).toGood
    hu.self (box_prob (by norm_num : (0:ℝ) < 2)).nn hu.sc one_pos
    (box_prob (by norm_num : (0:ℝ) < 2)).mass.le 0
  rw [he, Real.one_rpow, one_mul, conv_comm, conv] at hv
  have hb : (∫ t, selfConv u t ^ p * box 2 (0-t)) ≤ (4:ℝ)⁻¹ * energy p u := by
    unfold energy
    rw [← integral_const_mul]
    refine integral_mono ((hu.self.rp hu.sc (by linarith : 0 < p)).pair
      (box_prob (by norm_num : (0:ℝ) < 2)).toGood 0) ((hu.powInt (by linarith : 0 < p)).const_mul _) ?_
    intro x
    dsimp
    rw [mul_comm, box_val]
    exact mul_le_mul_of_nonneg_right (by split <;> norm_num) (Real.rpow_nonneg (hu.sc _) _)
  rw [Real.rpow_sub_one ha.ne']
  exact (div_le_iff₀ ha).mpr ((hv.trans hb).trans_eq (mul_comm _ _))

end TruthMines.Results.Autoconvolution
