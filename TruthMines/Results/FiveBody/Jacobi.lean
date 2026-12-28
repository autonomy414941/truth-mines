module

public import TruthMines.Results.FiveBody.NewtonDerivative

/-!
# Two-group Jacobi identities
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

lemma spin_add_right (x y z : Space) : spin x (y+z) = spin x y + spin x z := by
  obtain ⟨a,rfl⟩ : ∃ a, z = -a := ⟨-z,by simp⟩
  rw [← sub_eq_add_neg, spin_sub, show spin x (-a) = -spin x a by
    simpa using spin_smul_right (-1) x a]
  abel

lemma spin_add_left (x y z : Space) : spin (x+y) z = spin x z + spin y z := by
  rw [spin_swap, spin_add_right, spin_swap z x,spin_swap z y]
  abel

lemma spin_sub_left (x y z : Space) : spin (x-y) z = spin x z - spin y z := by
  rw [spin_swap, spin_sub, spin_swap z x,spin_swap z y]
  abel

@[simp] lemma spin_self (x : Space) : spin x x = 0 := by
  unfold spin
  rw [cross_self]
  rfl

namespace PairMass
variable (m : PairMass)

def center (q₁ q₂ : Space) := q₁ + m.l • (q₂-q₁)

lemma right_center (q₁ q₂ : Space) : m.center q₁ q₂ = q₂ + m.r • (q₂-q₁) := by
  unfold center
  rw [show m.l = 1+m.r by linarith [m.diff],add_smul,one_smul]
  abel

lemma momentum (q₁ q₂ : Space) :
    m.total • m.center q₁ q₂ = m.a • q₁ + m.b • q₂ := by
  rw [center,smul_add,smul_smul,l,mul_div_cancel₀ _ m.total_pos.ne',total]
  module

lemma center_sub (q₁ q₂ u₁ u₂ : Space) :
    m.center q₁ q₂ - m.center u₁ u₂ = m.center (q₁-u₁) (q₂-u₂) := by
  unfold center
  module

lemma center_deriv {q₁ q₂ : ℝ → Space} {u₁ u₂ : Space} {t : ℝ}
    (h₁ : HasDerivAt q₁ u₁ t) (h₂ : HasDerivAt q₂ u₂ t) :
    HasDerivAt (fun s => m.center (q₁ s) (q₂ s)) (m.center u₁ u₂) t :=
  h₁.add ((h₂.sub h₁).const_smul m.l)

lemma jacobi_inner (q₁ q₂ u₁ u₂ : Space) :
    m.a*⟪q₁,u₁⟫ + m.b*⟪q₂,u₂⟫ =
      m.total*⟪m.center q₁ q₂,m.center u₁ u₂⟫ + ⟪q₂-q₁,m.μ • (u₂-u₁)⟫ := by
  rw [← real_inner_smul_left (m.center q₁ q₂), m.momentum, inner_add_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,inner_sub_left]
  nth_rw 1 [center]
  rw [m.right_center u₁ u₂]
  simp only [inner_add_right,real_inner_smul_right]
  linear_combination -⟪q₁,u₂-u₁⟫ * m.l_mul - ⟪q₂,u₂-u₁⟫ * m.r_mul

lemma jacobi_norm (q₁ q₂ : Space) :
    m.a*‖q₁‖^2 + m.b*‖q₂‖^2 =
      m.total*‖m.center q₁ q₂‖^2 + m.μ*‖q₂-q₁‖^2 := by
  simpa only [real_inner_smul_right,real_inner_self_eq_norm_sq] using
    m.jacobi_inner q₁ q₂ q₁ q₂

lemma jacobi_spin (q₁ q₂ u₁ u₂ : Space) :
    m.a • spin q₁ u₁ + m.b • spin q₂ u₂ =
      m.total • spin (m.center q₁ q₂) (m.center u₁ u₂) + spin (q₂-q₁) (m.μ • (u₂-u₁)) := by
  rw [← spin_smul_left m.total, m.momentum,
    spin_add_left,spin_smul_left,spin_smul_left,spin_smul_right,spin_sub_left]
  nth_rw 1 [center]
  rw [m.right_center u₁ u₂]
  simp only [spin_add_right,spin_smul_right,smul_add,smul_smul,m.l_mul,m.r_mul,neg_smul]
  rw [smul_sub m.μ]
  abel

end PairMass
end TruthMines.FiveBody
