module

public import TruthMines.Results.FiveBody.ConservationLaws

/-!
# Conservation along a regular solution, and the virial derivatives
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {q u : ℝ → Config ι} {I : Set ℝ} {t : ℝ}

namespace Regular

lemma center_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => moment m (q s)) (moment m (u t)) t :=
  HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp (h.position t ht) i).const_smul (m i)

lemma momentum_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => moment m (u s)) 0 t := by
  rw [← internal_force m (q t)]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.mp (h.velocity t ht) i).const_smul (m i)

lemma spin_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => totalSpin m (q s) (u s)) 0 t := by
  rw [← internal_torque m (q t)]
  exact HasDerivAt.fun_sum fun i _ =>
    (Motion.orbit_deriv (h.moves ht i) (hasDerivAt_pi.mp (h.velocity t ht) i)).const_smul (m i)

lemma pair_deriv (h : Regular m q u I) (ht : t ∈ I) (i j : ι) :
    HasDerivAt (fun s => TruthMines.FiveBody.newton (q s j-q s i)) ⟪grav (q t j-q t i),u t j-u t i⟫ t := by
  by_cases he : j = i
  · subst j
    simp only [sub_self,inner_zero_right]
    exact hasDerivAt_const _ _
  · exact newton_deriv ((hasDerivAt_pi.mp (h.position t ht) j).fun_sub
      (hasDerivAt_pi.mp (h.position t ht) i)) (sub_ne_zero.mpr ((h.free t ht).ne he))

lemma potential_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => potential m (q s)) (-mixed m (force m (q t)) (u t)) t := by
  rw [← internal_work]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum
    (u := Finset.univ) fun j _ => (h.pair_deriv ht i j).const_mul (m i*m j)).div_const 2

lemma kinetic_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => kinetic m (u s)) (mixed m (force m (q t)) (u t)) t := by
  unfold kinetic mixed
  apply HasDerivAt.fun_sum
  intro i _
  convert (hasDerivAt_pi.mp (h.velocity t ht) i).norm_sq.const_mul (m i/2) using 1
  rw [real_inner_comm]
  ring

lemma energy_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => totalEnergy m (q s) (u s)) 0 t := by
  have he := (h.kinetic_deriv ht).add (h.potential_deriv ht)
  rw [add_neg_cancel] at he
  exact he

lemma inertia_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => inertia m (q s)) (2*mixed m (q t) (u t)) t := by
  unfold inertia mixed
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert (hasDerivAt_pi.mp (h.position t ht) i).norm_sq.const_mul (m i) using 1
  ring

lemma mixed_deriv (h : Regular m q u I) (ht : t ∈ I) :
    HasDerivAt (fun s => mixed m (q s) (u s))
      (kinetic m (u t) + totalEnergy m (q t) (u t)) t := by
  rw [totalEnergy,← internal_virial,← add_assoc,add_comm]
  simp only [mixed,kinetic,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  convert ((hasDerivAt_pi.mp (h.position t ht) i).inner ℝ
    (hasDerivAt_pi.mp (h.velocity t ht) i)).const_mul (m i) using 1
  rw [real_inner_self_eq_norm_sq,real_inner_comm]
  ring

end Regular
end TruthMines.FiveBody
