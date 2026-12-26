module

public import TruthMines.Results.OddCycleCapacity.Dimension

/-! A power saving in the mean number of fixed coordinates.
The small premium for a block carrying signals is paid for by a
one-sixteenth saving on the subtree rooted at 2(m+1). -/

@[expose] public noncomputable section

namespace TruthMines.Results.OddCycleCapacity

def root (x : ℕ) := (x : ℝ) ^ ((320 : ℝ)⁻¹)

theorem root_pos {m : ℕ} (hm : 0 < m) : 0 < root m := by unfold root; positivity

theorem root_pow (m : ℕ) : root m ^ (320 : ℕ) = m := by
  simpa [root] using Real.rpow_inv_natCast_pow (x := (m : ℝ)) (n := 320)
    (by positivity) (by decide)

theorem root_upper {m : ℕ} (hm : 0 < m) : root m ≤ m := by
  calc
    _ ≤ (m : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by norm_num)
    _ = _ := Real.rpow_one _

def scale (k m : ℕ) := 2 * root m / root k

def budget (k m : ℕ) := scale k m * size k m

def premium : ℝ := 129/128

variable {k m i : ℕ}

private theorem scale_pos (hk : 0 < k) (hm : 0 < m) : 0 < scale k m :=
  div_pos (mul_pos (by norm_num) (root_pos hm)) (root_pos hk)

theorem budget_pos (hk : 0 < k) (hm : 0 < m) : 0 < budget k m :=
  mul_pos (scale_pos hk hm) (size_pos k m)

/-- Bernoulli's inequality at the ratio of two roots. -/
private theorem slope (hk : 0 < k) (hm : 0 < m) (i : ℕ) :
    320 * (scale k i - scale k m) * m ≤ ((i : ℝ) - m) * scale k m := by
  have hr := root_pos hm
  have hs : 0 ≤ root i := by unfold root; positivity
  have h := one_add_mul_le_pow (a := root i / root m - 1)
    (by linarith [div_nonneg hs hr.le]) 320
  rw [show 1 + (root i / root m - 1) = root i / root m by ring, div_pow,
    root_pow, root_pow] at h
  have hm' : 0 < (m : ℝ) := by positivity
  norm_num only [Nat.cast_ofNat] at h
  field_simp at h
  unfold scale
  have hkr := root_pos hk
  field_simp
  linarith

private theorem scale_ratio (hk : 0 < k) (hm : 0 < m) {u : ℕ} (hu : i ≤ u*m) :
    scale k i ≤ (1 + ((u : ℝ)-1)/320) * scale k m := by
  have h := slope hk hm i
  have hu' : (i : ℝ) ≤ (u : ℝ) * m := by exact_mod_cast hu
  have h' := mul_le_mul_of_nonneg_right hu' (scale_pos hk hm).le
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < m by positivity)
  linarith

theorem budget_large (hk : 0 < k) (hm : 0 < m) (h : k ≤ 2*m+2) :
    size k m ≤ budget k m := by
  have hr : root k ≤ 2 * root m := by
    have hc := scale_ratio hk hm (show k ≤ 4*m by omega)
    have hkr := root_pos hk
    have hmr := root_pos hm
    unfold scale at hc
    field_simp at hc
    norm_num at hc
    linarith
  exact le_mul_of_one_le_left (size_pos k m).le ((one_le_div (root_pos hk)).mpr hr)

theorem budget_one (k : ℕ) : budget k 1 = 2 * size k 1 / root k := by
  simp [budget, scale, show root 1 = 1 by simp [root]]
  ring

private theorem longer (hk : 0 < k) (hm : 0 < m) {j : ℕ} (hj : 0 < j) :
    budget k (m+j) ≤ scale k m * size k (m+j) +
      (j : ℝ)/320 * (scale k m * size k (2*m)) := by
  have hsize : size k (m+j) ≤ m * size k (2*m) := by
    apply le_trans _ (size_tail k hm)
    unfold size
    exact_mod_cast width_anti k (show 0 < m+1 by omega) (show m+1 ≤ m+j by omega)
  have hz : scale k m ≤ scale k (m+j) := by
    apply div_le_div_of_nonneg_right _ (root_pos hk).le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_add_right m j) (by norm_num)
  have he := slope hk hm (m+j)
  rw [Nat.cast_add] at he
  unfold budget
  linarith only [mul_le_mul_of_nonneg_left hsize (sub_nonneg.mpr hz),
    mul_le_mul_of_nonneg_right he (size_pos k (2*m)).le]

theorem budget_signal (hk : 0 < k) (hm : 0 < m) (h : m < k) :
    premium * budget k (m+1) + budget k (2*m) ≤ premium * budget k m := by
  have h₁ := longer hk hm (show 0 < 1 by decide)
  have h₂ := mul_le_mul_of_nonneg_right (scale_ratio hk hm (show 2*m ≤ 2*m by omega))
    (size_pos k (2*m)).le
  norm_num at h₁ h₂
  unfold premium budget at *
  rw [size_step hm h]
  linarith only [h₁, h₂, mul_pos (scale_pos hk hm) (size_pos k (2*m))]

theorem budget_prune (hm : 0 < m) (hk : 2*m+3 ≤ k) :
    premium * budget k (2*m) + budget k (m+2) + 15/16 * budget k (2*(m+1)) ≤
      budget k m := by
  have h0 : 0 < k := by omega
  have h₁ := longer h0 hm (show 0 < 2 by decide)
  have h₂ := mul_le_mul_of_nonneg_right (scale_ratio h0 hm (show 2*m ≤ 2*m by omega))
    (size_pos k (2*m)).le
  have h₃ := mul_le_mul_of_nonneg_right (scale_ratio h0 hm (show 2*(m+1) ≤ 4*m by omega))
    (size_pos k (2*(m+1))).le
  have h₄ := mul_le_mul_of_nonneg_left (size_compare k hm) (scale_pos h0 hm).le
  norm_num at h₁ h₂ h₃
  unfold premium budget at *
  rw [size_step hm (by omega), size_step (show 0 < m+1 by omega) (by omega)]
  linarith only [h₁, h₂, h₃, h₄, mul_pos (scale_pos h0 hm) (size_pos k (2*(m+1)))]

end TruthMines.Results.OddCycleCapacity
