import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Algebra of the intrinsic angular field in Indicial.md. The contraction
lemma works in any finite orthonormal frame, without trace assumptions.
The operator lemma applies on a real inner product space, for example
smooth section tensors with the L² inner product, without completeness.
-/

open scoped RealInnerProductSpace
open Finset

namespace IntrinsicJets
noncomputable section

/-- Terms from conjugating the rough Laplacian, drift and scalar potential.
Here P = div (d log Γ), q = |d log Γ|². -/
theorem scalar_cancellation (j P q Γ c : ℝ) :
    Γ*(j/2*(P-j*q)+(j+1/2)*j*q) +
      j/2*(-Γ*P-(j+1)*(Γ*q+c)) = -c/2*j*(j+1) := by
  ring

/-- In one slot the derivative of K enters through dK. The two gradient
corrections use opposite signs of d log Γ wedged with Γ h. -/
theorem rotation_cancellation (j dK wedge X : ℝ) :
    (j+1/2)*X + j*wedge + j*(dK-wedge) =
      (j+1/2)*(X+dK) - dK/2 := by
  ring

section Frames
variable {ι : Type*} [Fintype ι]

/-- Contract U with the first order part A_Y V minus half dY acting on V.
Use the first index on a derivative array for the derivative direction. -/
def coupling (Y : ι → ℝ) (dY U V : ι → ι → ℝ) (dV : ι → ι → ι → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ k, U a b * (Y a*dV k k b - Y k*dV a k b -
    (dY a k - dY k a)*V k b/2)

/-- Divergence of the concomitant, expanded using the product rule. -/
def concomitant (Y : ι → ℝ) (dY U V : ι → ι → ℝ)
    (dU dV : ι → ι → ι → ℝ) : ℝ :=
  ∑ a, ∑ b, ∑ k,
    (dY k a*U a b*V k b + Y a*dU k a b*V k b + Y a*U a b*dV k k b -
      (dY a k*U a b*V k b + Y k*dU a a b*V k b + Y k*U a b*dV a k b))

private theorem swap (f : ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ k, f a b k = ∑ a, ∑ b, ∑ k, f k b a := by
  calc
    _ = ∑ b, ∑ a, ∑ k, f a b k := sum_comm
    _ = ∑ b, ∑ k, ∑ a, f a b k := sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := sum_comm

/-- The pointwise adjoint identity before integrating on the closed cut. -/
theorem green (Y : ι → ℝ) (dY U V : ι → ι → ℝ)
    (dU dV : ι → ι → ι → ℝ) :
    coupling Y dY U V dV - coupling Y dY V U dU = concomitant Y dY U V dU dV := by
  unfold coupling concomitant
  rw [swap (fun a b k => V a b * (Y a*dU k k b - Y k*dU a k b -
    (dY a k - dY k a)*U k b/2))]
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun k _ => ?_
  ring

end Frames

section Operators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Pair (H K : E →ₗ[ℝ] E) : Prop where
  symm : ∀ x y, ⟪H x,y⟫ = ⟪x,H y⟫
  skew : ∀ x y, ⟪K x,y⟫ = -⟪x,K y⟫
  commute : ∀ x, H (K x) = K (H x)

variable {H K : E →ₗ[ℝ] E}

def transformed (H K : E →ₗ[ℝ] E) (j c : ℝ) (x : E) :=
  (H x - (c/2*j*(j+1)) • x) + (j+1/2) • K x

theorem Pair.orthogonal (h : Pair H K) (a : ℝ) (x : E) :
    ⟪H x - a • x, K x⟫ = 0 := by
  have h₁ := h.symm x (K x)
  rw [h.commute] at h₁
  have ha := h.skew (H x) x
  have h₂ := h.skew x x
  have he : ⟪x,K x⟫ = 0 := by linarith only [h₂, real_inner_comm x (K x)]
  rw [inner_sub_left, real_inner_smul_left, he, mul_zero, sub_zero]
  linarith only [h₁, ha, real_inner_comm x (K (H x))]

/-- Exact Pythagorean splitting. -/
theorem Pair.normSq (h : Pair H K) (j c : ℝ) (x : E) :
    ‖transformed H K j c x‖^2 =
      ‖H x - (c/2*j*(j+1)) • x‖^2 + (j+1/2)^2*‖K x‖^2 := by
  unfold transformed
  rw [norm_add_sq_real, real_inner_smul_right, h.orthogonal, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- Every nonnegative real indicial order forces invariance, regardless of
the sign of the constant c. -/
theorem Pair.kernel (h : Pair H K) {j c : ℝ} (hj : 0 ≤ j) (x : E)
    (hp : transformed H K j c x = 0) :
    K x = 0 ∧ H x = (c/2*j*(j+1)) • x := by
  have hn := h.normSq j c x
  rw [hp, norm_zero] at hn
  have hk : K x = 0 := by
    by_contra hz
    have ht : 0 < (j+1/2)^2 * ‖K x‖^2 :=
      mul_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hz))
    linarith only [ht, hn, sq_nonneg ‖H x - (c/2*j*(j+1)) • x‖]
  unfold transformed at hp
  rw [hk, smul_zero, add_zero] at hp
  exact ⟨hk, sub_eq_zero.mp hp⟩

end Operators
end
end IntrinsicJets
