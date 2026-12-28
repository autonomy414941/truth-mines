module

public import TruthMines.Results.OptimalMatrixOrbitDimension.SingleRowOrbit
public import TruthMines.Results.OptimalMatrixOrbitDimension.ShellChord

/-! # Applying the short-chord estimate inside the actual rectangular matrix quotient -/

@[expose] public section

open Real WithLp
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {n r m : ℕ}

noncomputable def circleRow (x y : RowSpace 𝕜 n) (t : ℝ) : RowSpace 𝕜 n :=
  ((cos t : ℝ) : 𝕜) • x + ((sin t : ℝ) : 𝕜) • y

theorem circleRow_inner (x y : RowSpace 𝕜 n) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hxy : ⟪x,y⟫_𝕜 = 0) (t u : ℝ) :
    ⟪circleRow x y t, circleRow x y u⟫_𝕜 = (cos (t-u) : 𝕜) := by
  simp only [circleRow,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    hxy,inner_eq_zero_symm.mp hxy,inner_self_eq_norm_sq_to_K,hx,hy,cos_sub,
    RCLike.conj_ofReal,RCLike.ofReal_add,RCLike.ofReal_mul,RCLike.ofReal_one]
  ring

theorem circleRow_norm (x y : RowSpace 𝕜 n) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hxy : ⟪x,y⟫_𝕜 = 0) (t : ℝ) : ‖circleRow x y t‖ = 1 := by
  have h := congrArg RCLike.re (circleRow_inner x y hx hy hxy t t)
  rw [inner_self_eq_norm_sq_to_K] at h
  simp at h
  exact h.resolve_right (by linarith [norm_nonneg (circleRow x y t)])

theorem circleRow_step_sq (x y : RowSpace 𝕜 n) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hxy : ⟪x,y⟫_𝕜 = 0) (t d : ℝ) :
    ‖circleRow x y t - circleRow x y (t+d)‖^2 = 4*sin (d/2)^2 := by
  rw [norm_sub_sq (𝕜 := 𝕜),circleRow_norm x y hx hy hxy t,circleRow_norm x y hx hy hxy (t+d),
    circleRow_inner x y hx hy hxy t (t+d), RCLike.ofReal_re,show t-(t+d) = -d by ring, cos_neg]
  rw [show d=2*(d/2) by ring, cos_two_mul]
  rw [show 2*(d/2)/2=d/2 by ring]
  nlinarith [sin_sq_add_cos_sq (d/2)]

theorem circleRow_quarter_orthogonal (x y : RowSpace 𝕜 n) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (hxy : ⟪x,y⟫_𝕜 = 0) (t : ℝ) :
    ⟪circleRow x y t, circleRow x y (t+π/2)⟫_𝕜 = 0 := by
  rw [circleRow_inner x y hx hy hxy, show t-(t+π/2) = -(π/2) by ring]
  simp

theorem circleRow_add_pi (x y : RowSpace 𝕜 n) (t : ℝ) :
    circleRow x y (t+π) = -circleRow x y t := by
  simp [circleRow,add_comm]

/-- Rank-one geometric data inherited from a normalized orbit embedding, kept
on all radii rather than on one sphere because translations must be controlled. -/
structure RowBounds (F : RowSpace 𝕜 n → Coordinates m) (e : ℝ) : Prop where
  upper : ∀ x y, ‖F x-F y‖ ≤ ‖x-y‖
  phase : ∀ (a : 𝕜), ‖a‖=1 → ∀ x, F (a • x) = F x
  orthogonal : ∀ x y, ⟪x,y⟫_𝕜 = 0 →
    sqrt (‖x‖^2+‖y‖^2) ≤ sqrt 2*(1+e)*‖F x-F y‖

theorem admits_rowBounds (i : Fin r) {e : ℝ}
    (h : AdmitsDistortion 𝕜 r n m (sqrt 2*(1+e))) :
    ∃ F : RowSpace 𝕜 n → Coordinates m, RowBounds F e := by
  classical
  obtain ⟨F,hInv,hD⟩ := h
  refine ⟨F ∘ singleRow i,?_,?_,?_⟩
  · intro x y
    exact (show ‖F (singleRow i x)-F (singleRow i y)‖ ≤ _ from (hD _ _).1).trans
      (orbitDistance_singleRow_le i x y)
  · intro a ha x
    let U : Matrix.unitaryGroup (Fin r) 𝕜 := ⟨Matrix.diagonal (fun _ => a), by
      apply Matrix.diagonal_mem_unitary.mpr
      apply Pi.mem_unitary_iff.mpr
      intro _
      simp [Unitary.mem_iff,← starRingEnd_apply,RCLike.conj_mul,RCLike.mul_conj,ha]⟩
    have he : (U : Matrix (Fin r) (Fin r) 𝕜) * singleRow i x = singleRow i (a • x) := by
      ext k j; rw [mul_singleRow_apply]; by_cases hk : k=i <;> simp [U,singleRow,hk,Matrix.diagonal]
    simpa [Function.comp_apply,he] using hInv U (singleRow i x)
  · intro x y ho
    simpa [Function.comp_apply,orbitDistance_singleRow_orthogonal i x y ho,dist_eq_norm]
      using (hD (singleRow i x) (singleRow i y)).2

end TruthMines.Results.OptimalMatrixOrbitDimension
