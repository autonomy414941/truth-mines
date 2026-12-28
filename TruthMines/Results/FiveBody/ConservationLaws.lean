module

public import TruthMines.Results.FiveBody.Labels

/-!
# Internal force, torque, work and virial identities

Use ordered sums with a factor one half for potential energy.
The self terms vanish, including in the virial formula.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι : Type*} [Fintype ι]

def moment (m : ι → ℝ) (q : Config ι) := ∑ i, m i • q i
def totalSpin (m : ι → ℝ) (q u : Config ι) := ∑ i, m i • spin (q i) (u i)
def kinetic (m : ι → ℝ) (u : Config ι) := ∑ i, (m i/2)*‖u i‖^2
def potential (m : ι → ℝ) (q : Config ι) :=
  (∑ i, ∑ j, m i * m j * newton (q j-q i))/2
def totalEnergy (m : ι → ℝ) (q u : Config ι) := kinetic m u + potential m q
def inertia (m : ι → ℝ) (q : Config ι) := ∑ i, m i * ‖q i‖^2
def mixed (m : ι → ℝ) (q u : Config ι) := ∑ i, m i * ⟪q i,u i⟫

lemma spin_sum (x : Space) (v : ι → Space) :
    spin x (∑ i, v i) = ∑ i, spin x (v i) :=
  map_sum (spinMap x) _ _

private lemma antisymmetric (f : ι → ι → Space) (h : ∀ i j, f i j + f j i = 0) :
    ∑ i, ∑ j, f i j = 0 := by
  have he : (∑ i, ∑ j, f i j) + ∑ j, ∑ i, f j i = 0 := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_add_distrib,h,Finset.sum_const_zero]
  rwa [← two_smul ℝ,smul_eq_zero_iff_right (by norm_num : (2:ℝ) ≠ 0)] at he

lemma internal_force (m : ι → ℝ) (q : Config ι) : moment m (force m q) = 0 := by
  simp only [moment,force,field,Finset.smul_sum]
  apply antisymmetric
  intro i j
  rw [← neg_sub (q j) (q i),grav_neg]
  module

lemma internal_torque (m : ι → ℝ) (q : Config ι) : totalSpin m q (force m q) = 0 := by
  simp only [totalSpin,force,field,spin_sum,Finset.smul_sum]
  apply antisymmetric
  intro i j
  have he : spin (q j - q i) (grav (q j - q i)) = 0 := by
    rw [grav,spin_smul_right,spin_self,smul_zero]
  rw [spin_sub_left,sub_eq_zero] at he
  rw [← neg_sub (q j) (q i),grav_neg,spin_smul_right,spin_smul_right,← neg_one_smul ℝ (grav _),spin_smul_right,he]
  module

lemma internal_work (m : ι → ℝ) (q u : Config ι) :
    (∑ i, ∑ j, m i * m j * ⟪grav (q j-q i),u j-u i⟫)/2 =
      -mixed m (force m q) u := by
  simp only [mixed,force,field,sum_inner,real_inner_smul_left,Finset.mul_sum]
  let f (i j : ι) := m i * (m j * ⟪grav (q j-q i),u i⟫)
  have he : ∀ i j, m i * m j * ⟪grav (q j-q i),u j-u i⟫ = -(f j i + f i j) := by
    intro i j
    unfold f
    rw [← neg_sub (q j) (q i),grav_neg,inner_neg_left,inner_sub_right]
    ring
  simp only [he,Finset.sum_neg_distrib,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => f j i)]
  unfold f
  ring

lemma radial_virial (x : Space) : ⟪grav x,x⟫ = -newton x := by
  rw [grav,real_inner_smul_left,real_inner_self_eq_norm_sq,newton,neg_neg]
  by_cases hx : x = 0
  · simp [hx]
  · have := norm_pos_iff.mpr hx
    field_simp

lemma internal_virial (m : ι → ℝ) (q : Config ι) :
    mixed m (force m q) q = potential m q := by
  have h := internal_work m q q
  simp only [radial_virial,mul_neg,Finset.sum_neg_distrib,neg_div,neg_inj] at h
  exact h.symm

end TruthMines.FiveBody
