module

public import TruthMines.Results.FiveBody.Conserved

/-!
# Conservation and position control on regular initial segments

The full inertia satisfies I'' = 2(K+E). Using only its one-sided
curvature bound relates its terminal value to the terminal mixed moment.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

lemma stationary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (h : ∀ s ∈ Icc 0 t, HasDerivAt f 0 s) :
    f t = f 0 := by
  have he := change_le_const (f := f) ht (C := 0) fun s hs => ⟨_,h s hs,(norm_zero).le⟩
  rwa [mul_zero,norm_le_zero_iff,sub_eq_zero] at he

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {q u : ℝ → Config ι} {T t : ℝ}

lemma kinetic_nonneg (hm : ∀ i, 0 < m i) (v : Config ι) : 0 ≤ kinetic m v :=
  Finset.sum_nonneg fun i _ => mul_nonneg (half_pos (hm i)).le (sq_nonneg _)

namespace Regular

lemma conserve_energy (h : Regular m q u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    totalEnergy m (q t) (u t) = totalEnergy m (q 0) (u 0) :=
  stationary (f := fun s => totalEnergy m (q s) (u s)) ht.1
    fun _ hs => h.energy_deriv (Icc_subset_Icc_right ht.2 hs)

lemma conserve_spin (h : Regular m q u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    totalSpin m (q t) (u t) = totalSpin m (q 0) (u 0) :=
  stationary (f := fun s => totalSpin m (q s) (u s)) ht.1
    fun _ hs => h.spin_deriv (Icc_subset_Icc_right ht.2 hs)

lemma conserve_momentum (h : Regular m q u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    moment m (u t) = moment m (u 0) :=
  stationary (f := fun s => moment m (u s)) ht.1
    fun _ hs => h.momentum_deriv (Icc_subset_Icc_right ht.2 hs)

lemma center_position (h : Regular m q u (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    moment m (q t) = t • moment m (u 0) + moment m (q 0) := by
  have he : ‖(t-0) • moment m (u 0) + moment m (q 0) - moment m (q t)‖ ≤ (t-0)*0 := by
    refine Splitting.remainder (x := fun s => moment m (q s)) (u := fun s => moment m (u s))
      ht.1 (fun _ hs => h.center_deriv (Icc_subset_Icc_right ht.2 hs)) ?_
    intro s hs
    rw [h.conserve_momentum (Icc_subset_Icc_right ht.2 hs),sub_self,norm_zero]
  rwa [sub_zero,mul_zero,norm_le_zero_iff,sub_eq_zero,eq_comm] at he

theorem virial (h : Regular m q u (Icc 0 T)) (hm : ∀ i, 0 < m i) (ht : t ∈ Icc 0 T) :
    inertia m (q t) ≤ inertia m (q 0) + 2*t*mixed m (q t) (u t) +
      2*t^2*|totalEnergy m (q 0) (u 0)| := by
  let C := |totalEnergy m (q 0) (u 0)|
  let g (s : ℝ) := 2*s*mixed m (q s) (u s) - inertia m (q s)
  have he : (t-0)*(-(2*t*C)) ≤ g t - g 0 := by
    apply increase_le_change ht.1
    intro s hs
    have hs' : s ∈ Icc 0 T := Icc_subset_Icc_right ht.2 hs
    have h₁ := (((hasDerivAt_id' s).const_mul 2).mul (h.mixed_deriv hs')).sub
      (h.inertia_deriv hs')
    refine ⟨_,h₁,?_⟩
    rw [h.conserve_energy hs']
    have hh : -C ≤ kinetic m (u s) + totalEnergy m (q 0) (u 0) :=
      (neg_abs_le _).trans (le_add_of_nonneg_left (kinetic_nonneg hm _))
    have hc : 0 ≤ C := abs_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left hh hs.1,mul_le_mul_of_nonneg_right hs.2 hc]
  unfold g C at he
  linarith only [he]

end Regular
end TruthMines.FiveBody
