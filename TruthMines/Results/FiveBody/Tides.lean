module

public import TruthMines.Results.FiveBody.Kernel

/-!
# Tidal correction for two arbitrary positive masses

With separation x from the first to the second body and y from their
barycenter to an external unit mass, the displacements from the individual
bodies to that mass are y + l x and y + r x. The opposite signs make
the first-order terms cancel.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

structure PairMass where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

namespace PairMass
variable (m : PairMass)

def total := m.a + m.b
def μ := m.a*m.b/m.total
def l := m.b/m.total
def r := -(m.a/m.total)

lemma total_pos : 0 < m.total := add_pos m.ha m.hb
lemma μ_pos : 0 < m.μ := div_pos (mul_pos m.ha m.hb) m.total_pos
lemma l_mul : m.a*m.l = m.μ := by unfold l μ; ring
lemma r_mul : m.b*m.r = -m.μ := by unfold r μ; ring
lemma reduced : m.μ*m.total = m.a*m.b := div_mul_cancel₀ _ m.total_pos.ne'
lemma diff : m.l-m.r = 1 := by
  rw [l,r,sub_neg_eq_add,← add_div,add_comm]
  exact div_self m.total_pos.ne'

lemma left_norm (x : Space) : ‖m.l • x‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, l, abs_of_pos (div_pos m.hb m.total_pos)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one m.total_pos).mpr
    (le_add_of_nonneg_left m.ha.le))

lemma right_norm (x : Space) : ‖m.r • x‖ ≤ ‖x‖ := by
  rw [norm_smul, Real.norm_eq_abs, r, abs_neg, abs_of_pos (div_pos m.ha m.total_pos)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one m.total_pos).mpr
    (le_add_of_nonneg_right m.hb.le))

def correction (x y : Space) : ℝ :=
  m.a*(newton (y+m.l • x) - newton y) + m.b*(newton (y+m.r • x) - newton y)

def residual (x y : Space) : Space :=
  m.a • (grav (y+m.l • x) - grav y) + m.b • (grav (y+m.r • x) - grav y)

def perturbation (x y : Space) : Space :=
  grav (y+m.r • x) - grav (y+m.l • x)

lemma correction_bound {x y : Space} (hy : y ≠ 0) (h : ‖x‖ ≤ ‖y‖/2) :
    |m.correction x y| ≤ m.total * (3*‖x‖^2 / ‖y‖^3) := by
  have h₁ := newton_error hy ((m.left_norm x).trans h)
  have h₂ := newton_error hy ((m.right_norm x).trans h)
  have he : m.correction x y =
      m.a*(newton (y+m.l • x) - newton y - ⟪grav y,m.l • x⟫) +
      m.b*(newton (y+m.r • x) - newton y - ⟪grav y,m.r • x⟫) := by
    rw [correction,real_inner_smul_right,real_inner_smul_right, mul_sub m.a (_-_) _,
      mul_sub m.b (_-_) _, ← mul_assoc, ← mul_assoc m.b, m.l_mul, m.r_mul]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos m.ha, abs_of_pos m.hb, total, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (h₁.trans (by gcongr; exact m.left_norm x)) m.ha.le)
    (mul_le_mul_of_nonneg_left (h₂.trans (by gcongr; exact m.right_norm x)) m.hb.le)

lemma residual_bound {x y : Space} (hy : y ≠ 0) (h : ‖x‖ ≤ ‖y‖/2) :
    ‖m.residual x y‖ ≤ m.total * (38*‖x‖^2 / ‖y‖^4) := by
  have h₁ := grav_error hy ((m.left_norm x).trans h)
  have h₂ := grav_error hy ((m.right_norm x).trans h)
  have he : m.residual x y =
      m.a • (grav (y+m.l • x) - grav y - tidal y (m.l • x)) +
      m.b • (grav (y+m.r • x) - grav y - tidal y (m.r • x)) := by
    rw [residual,tidal_smul,tidal_smul,smul_sub m.a (_-_) _,smul_sub m.b (_-_) _,
      smul_smul, smul_smul, m.l_mul, m.r_mul,neg_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos m.ha, abs_of_pos m.hb, total, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (h₁.trans (by gcongr; exact m.left_norm x)) m.ha.le)
    (mul_le_mul_of_nonneg_left (h₂.trans (by gcongr; exact m.right_norm x)) m.hb.le)

lemma perturbation_bound {x y : Space} (hy : y ≠ 0) (h : ‖x‖ ≤ ‖y‖/2) :
    ‖m.perturbation x y‖ ≤ 44*‖x‖ / ‖y‖^3 := by
  have h₁ := grav_variation hy ((m.left_norm x).trans h)
  have h₂ := grav_variation hy ((m.right_norm x).trans h)
  rw [perturbation, ← sub_sub_sub_cancel_right _ _ (grav y)]
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ 22*‖x‖/‖y‖^3 + 22*‖x‖/‖y‖^3 :=
      add_le_add (h₂.trans (by gcongr; exact m.right_norm x))
        (h₁.trans (by gcongr; exact m.left_norm x))
    _ = _ := by ring

end PairMass
end TruthMines.FiveBody
