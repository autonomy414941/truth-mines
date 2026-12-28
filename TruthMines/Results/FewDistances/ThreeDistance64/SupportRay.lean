module

public import TruthMines.Results.FewDistances.ThreeDistance64.ProjectionNormers

/-! # Supports in a one-dimensional annihilator have a common sign -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Proportionality of two functionals with ordered kernels, in a form
requiring only one nonzero coordinate of the first functional. -/
theorem dual_eq_smul_of_kernel_le (f g : StrongDual ℝ E)
    (hker : LinearMap.ker f.toLinearMap ≤ LinearMap.ker g.toLinearMap)
    (z : E) (hz : f z ≠ 0) : g = (g z/f z) • f := by
  ext w
  have hF : f (w-(f w/f z) • z) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hz, sub_self]
  have hG : g (w-(f w/f z) • z) = 0 :=
    LinearMap.mem_ker.mp (hker (LinearMap.mem_ker.mpr hF))
  rw [map_sub, map_smul, smul_eq_mul] at hG
  change g w = ((g z/f z) • f) w
  calc
    _ = (f w/f z)*g z := sub_eq_zero.mp hG
    _ = _ := by simp [smul_eq_mul]; ring

/-- Two diameter supports that meet the same positive margin and kill
the same codimension-one plane cannot point in opposite directions
at a pair shorter than twice that margin. Their support levels agree. -/
theorem support_level_eq_of_proportional_duals {f g : StrongDual ℝ E} {x y m : E} {ρ t : ℝ}
    (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) (hρ : 0 < ρ)
    (hxf : ρ ≤ f (x-m)) (hyg : ρ ≤ g (y-m)) (hfg : g = t • f)
    (hfx : f y ≤ f x) (hgy : g x ≤ g y) (hd : ‖x-y‖ < 2*ρ) :
    f x = f y := by
  have happ (z : E) : g z = t*f z := by rw [hfg]; simp [smul_eq_mul]
  by_cases ht : 0 < t
  · have hmul : t*f x ≤ t*f y := by simpa only [happ] using hgy
    have hxy : f x ≤ f y := by
      by_contra! hlt
      exact (not_lt_of_ge hmul) (mul_lt_mul_of_pos_left hlt ht)
    exact le_antisymm hxy hfx
  have htneg : t < 0 := by
    apply lt_of_le_of_ne (le_of_not_gt ht)
    intro ht0
    rw [happ, ht0, zero_mul] at hyg
    linarith
  exfalso
  apply (not_le_of_gt hd)
  by_cases ht1 : -1 ≤ t
  · have hyneg : f (y-m) < 0 := by
      by_contra! hy'
      have hprod := mul_nonpos_of_nonpos_of_nonneg htneg.le hy'
      rw [← happ] at hprod
      linarith
    have hcmp := mul_le_mul_of_nonpos_right ht1 hyneg.le
    rw [← happ, neg_mul, one_mul] at hcmp
    calc
      _ ≤ f (x-m) + g (y-m) := by linarith
      _ ≤ f (x-m) - f (y-m) := by linarith
      _ = f (x-y) := by simp only [map_sub]; ring
      _ ≤ _ := dual_eval_le f hf _
  · have hpos : 0 ≤ f (x-m) := hρ.le.trans hxf
    have hcmp := mul_le_mul_of_nonneg_right (le_of_not_ge ht1) hpos
    rw [← happ, neg_mul, one_mul] at hcmp
    calc
      _ ≤ f (x-m) + g (y-m) := by linarith
      _ ≤ g (y-m) - g (x-m) := by linarith
      _ = g (y-x) := by simp only [map_sub]; ring
      _ ≤ ‖y-x‖ := dual_eval_le g hg _
      _ = _ := norm_sub_rev _ _

end TruthMines.FewDistances.ThreeDistance64
