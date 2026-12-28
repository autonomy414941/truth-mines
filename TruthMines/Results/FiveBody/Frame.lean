module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Orthogonal frames for angular momentum estimates

We work with Euclidean coordinates and Lebesgue volume. The frame can depend on
the variables in an outer integral. No measurable choice of frames is needed.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

open NormedSpace
open scoped Matrix

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Orbital angular momentum of a Jacobi vector and its conjugate momentum. -/
def spin (x p : Space) : Space := WithLp.toLp 2 (x.ofLp ⨯₃ p.ofLp)

private lemma dot (x y : Space) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

lemma spin_swap (x y : Space) : spin x y = -spin y x := by
  unfold spin
  rw [← cross_anticomm]
  rfl

@[simp] lemma self_spin (x y : Space) : ⟪x, spin x y⟫ = 0 := by
  rw [dot]
  exact dot_self_cross _ _

@[simp] lemma other_spin (x y : Space) : ⟪y, spin x y⟫ = 0 := by
  rw [dot]
  exact dot_cross_self _ _

lemma spin_inner_rotate (x y z : Space) : ⟪spin x y, z⟫ = ⟪x, spin y z⟫ := by
  rw [real_inner_comm, dot, dot]
  exact triple_product_permutation _ _ _

lemma norm_spin_sq (x y : Space) : ‖spin x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ⟪x, y⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, dot, dot, dot, dot]
  change (x.ofLp ⨯₃ y.ofLp) ⬝ᵥ (x.ofLp ⨯₃ y.ofLp) = _
  rw [cross_dot_cross, dotProduct_comm y.ofLp x.ofLp, sq]

lemma norm_spin_le (x y : Space) : ‖spin x y‖ ≤ ‖x‖ * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_spin_sq, mul_pow]
  exact sub_le_self _ (sq_nonneg _)

lemma inner_bound {u : Space} (hu : ‖u‖ = 1) (p : Space) : |⟪u,p⟫| ≤ ‖p‖ := by
  simpa [Real.norm_eq_abs, hu] using norm_inner_le_norm (𝕜 := ℝ) u p

lemma spin_smul_left (r : ℝ) (x y : Space) : spin (r • x) y = r • spin x y := by
  unfold spin
  rw [WithLp.ofLp_smul, map_smul]
  rfl

lemma spin_smul_right (r : ℝ) (x y : Space) : spin x (r • y) = r • spin x y := by
  unfold spin
  rw [WithLp.ofLp_smul, map_smul]
  rfl

lemma spin_sub (x y z : Space) : spin x (y-z) = spin x y - spin x z := by
  unfold spin
  rw [WithLp.ofLp_sub, map_sub]
  rfl

lemma continuous_spin : Continuous (fun z : Space × Space => spin z.1 z.2) := by
  unfold spin
  simp only [cross_apply]
  apply (PiLp.continuous_toLp _ _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma norm_spin_of_orthogonal {x y : Space} (h : ⟪x, y⟫ = 0) :
    ‖spin x y‖ = ‖x‖ * ‖y‖ := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [norm_spin_sq, h, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_pow]

lemma ortho_frame {a b : Space} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a,b⟫ = 0) :
    ∃ B : OrthonormalBasis (Fin 3) ℝ Space, B 0 = a ∧ B 1 = b ∧ B 2 = spin a b := by
  let f : Fin 3 → Space := ![a, b, spin a b]
  have hba := (real_inner_comm _ _).trans hab
  have hc : ‖spin a b‖ = 1 := by rw [norm_spin_of_orthogonal hab, ha, hb, one_mul]
  have hca : ⟪spin a b,a⟫ = 0 := by rw [real_inner_comm, self_spin]
  have hcb : ⟪spin a b,b⟫ = 0 := by rw [real_inner_comm, other_spin]
  have ho : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, hab, hba, hca, hcb, ha, hb, hc]
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Space])
  refine ⟨OrthonormalBasis.mk ho hs.ge, ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact ⟨rfl,rfl,rfl⟩

end TruthMines.FiveBody
