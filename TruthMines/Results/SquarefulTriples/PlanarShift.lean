module

public import TruthMines.Results.SquarefulTriples.PlanarDisk

/-!
# Translating the lattice does not affect its density
-/

open Filter Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Planar

variable (b : PlaneBasis) (z : ℂ) {r : ℝ}

def shifted (r : ℝ) : Set Dir := {w | ‖place b w + z‖ ≤ r}

lemma upper (r : ℝ) : shifted b z r ⊆ disk b (r + ‖z‖) := by
  intro w hw
  change ‖place b w + z‖ ≤ r at hw
  change ‖place b w‖ ≤ _
  have he := norm_add_le (place b w + z) (-z)
  rw [add_neg_cancel_right,norm_neg] at he
  exact he.trans (add_le_add_left hw _)

lemma finite_shift (r : ℝ) : (shifted b z r).Finite :=
  (finite_disk b _).subset (upper b z r)

lemma ratio (a c : ℕ) :
    Tendsto (fun n : ℕ => ((n+a : ℕ) : ℝ) / (n+c : ℕ)) atTop (𝓝 1) := by
  have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat c)
  have ht := ((tendsto_const_nhds (x := (a : ℝ)-c)).div_atTop hc).const_add 1
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply,Nat.cast_add]
  field_simp
  ring

lemma disk_offset (hr : 0 < r) (a c : ℕ) :
    Tendsto (fun n : ℕ => ((disk b ((n+a : ℕ)*r)).ncard : ℝ) / ((n+c : ℕ) : ℝ)^2) atTop
      (𝓝 (r^2 * π / |Complex.basisOneI.det b|)) := by
  have ht := ((disk_limit b hr).comp (tendsto_add_atTop_nat a)).mul ((ratio a c).pow 2)
  rw [one_pow,mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply]
  field_simp

theorem shift_limit (hr : 0 < r) :
    Tendsto (fun n : ℕ => ((shifted b z (n*r)).ncard : ℝ) / (n : ℝ)^2) atTop
      (𝓝 (r^2 * π / |Complex.basisOneI.det b|)) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (‖z‖/r)
  rw [div_le_iff₀ hr] at hk
  apply (tendsto_add_atTop_iff_nat k).mp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (disk_offset b hr 0 k) (disk_offset b hr (k+k) k)
  · intro n
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply Nat.cast_le.mpr
    apply Set.ncard_le_ncard _ (finite_shift b z _)
    intro w hw
    change ‖place b w‖ ≤ ((n+0 : ℕ) : ℝ)*r at hw
    change ‖place b w + z‖ ≤ ((n+k : ℕ) : ℝ)*r
    push_cast at hw ⊢
    linarith [norm_add_le (place b w) z]
  · intro n
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply Nat.cast_le.mpr
    apply Set.ncard_le_ncard ((upper b z _).trans ?_) (finite_disk b _)
    intro w hw
    change ‖place b w‖ ≤ ((n+k : ℕ) : ℝ)*r + ‖z‖ at hw
    change ‖place b w‖ ≤ ((n+(k+k) : ℕ) : ℝ)*r
    push_cast at hw ⊢
    linarith

end SquarefulTriples.Planar
