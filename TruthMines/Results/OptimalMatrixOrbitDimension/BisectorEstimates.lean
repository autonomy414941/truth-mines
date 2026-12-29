module

public import TruthMines.Results.OptimalMatrixOrbitDimension.ProjectorBisectors
public import TruthMines.Results.OptimalMatrixOrbitDimension.RadialAngularIncrement

/-! # Testing an off-shell displacement with the two rotating bisectors -/

@[expose] public section

open Real
open scoped InnerProductSpace Matrix BigOperators

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {F : RowSpace 𝕜 n → Coordinates m}

/-- The two opposite bisectors of a field-orthonormal frame are themselves
field-orthonormal, including in the complex case. -/
theorem bisectors_orthonormal (x y : RowSpace 𝕜 n) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (ho : ⟪x,y⟫_𝕜 = 0) :
    ‖bisector x y‖=1 ∧ ‖bisector x (-y)‖=1 ∧ ⟪bisector x y,bisector x (-y)⟫_𝕜 = 0 := by
  have hb (v : RowSpace 𝕜 n) : bisector x v = circleRow x v (π/4) := by
    simp only [circleRow,cos_pi_div_four,sin_pi_div_four,bisector]
    have hh : (sqrt 2)⁻¹ = sqrt 2/2 := by
      field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    rw [hh]
  refine ⟨by rw [hb]; exact circleRow_norm _ _ hx hy ho _,?_,?_⟩
  · rw [hb]; exact circleRow_norm _ _ hx (by simpa using hy) (by simpa using ho) _
  · simp only [bisector,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      inner_neg_right,ho,inner_eq_zero_symm.mp ho,inner_self_eq_norm_sq_to_K,hx,hy,
      RCLike.ofReal_one,one_pow,mul_zero,mul_one]; ring

private theorem sin_cos_approx {d : ℝ} (hd : |d|≤1/16) :
    |sin d*cos d-d| ≤ |d|^2 := by
  have hs := Real.abs_sub_sin_le (2*d)
  rw [abs_sub_comm] at hs
  rw [sin_two_mul] at hs
  have hh : |2*(sin d*cos d-d)| = 2*|sin d*cos d-d| := by rw [abs_mul]; norm_num
  rw [show 2*sin d*cos d-2*d=2*(sin d*cos d-d) by ring,hh,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hs
  nlinarith [mul_nonneg (sq_nonneg |d|) (sub_nonneg.mpr hd)]

theorem RowBounds.bisector_increment {t s d : ℝ} (h : RowBounds F ((t^6)^3))
    (ht : 0<t) (ht' : t≤1/16) (ht6 : t^6 ≤ 1/16) (hs : 0≤s) (hd : |d|=t)
    (x y : RowSpace 𝕜 n) (hx : ‖x‖=1) (hy : ‖y‖=1) (ho : ⟪x,y⟫_𝕜=0) :
    let v := bisector x y
    let w := bisector x (-y)
    let Y (u : RowSpace 𝕜 n) := F ((s:𝕜) • u)
    ‖d • (Y x-Y y)-(Y (circleRow v w d)-Y v)‖ ≤ 65*s*t^2 := by
  classical
  let v := bisector x y
  let w := bisector x (-y)
  let u := circleRow v w d
  let Y (q : RowSpace 𝕜 n) := F ((s:𝕜) • q)
  let c := sin d*cos d
  let b := sin d^2
  have ⟨hv,hw,hvw⟩ := bisectors_orthonormal x y hx hy ho
  have hu : ‖u‖=1 := circleRow_norm _ _ hv hw hvw d
  let points : Fin 5 → RowSpace 𝕜 n := ![u,v,w,x,y]
  let weights : Fin 5 → ℝ := ![1,b-1,-b,-c,c]
  have hp (i : Fin 5) : ‖points i‖=1 := by fin_cases i <;> first | exact hu | exact hv | exact hw | exact hx | exact hy
  have hsum : ∑ i, weights i=0 := by simp [weights,Fin.sum_univ_succ]; ring
  have hrel : ∑ i, weights i • rowProjector (points i)=0 := by
    have h' := rotating_bisector_relation x y d
    change rowProjector u-rowProjector v = c • (rowProjector x-rowProjector y)+
      b • (rowProjector w-rowProjector v) at h'
    simp only [weights,points,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero,one_smul,neg_smul,sub_smul,smul_sub] at h' ⊢
    abel_nf at h' ⊢
    linear_combination (norm := abel) h'
  have hh := h.projector_relation ht ht6 s hs points hp weights hsum hrel
  have hbc : 0≤b := sq_nonneg _
  have hb : b≤t^2 := by rw [← hd,sq_abs]; exact sin_sq_le_sq
  have ht2 : t^2≤1 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht')]
  have hc : |c|≤1 := by
    dsimp [c]; rw [abs_mul]
    simpa using mul_le_mul (abs_sin_le_one d) (abs_cos_le_one d) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hL : ∑ i, |weights i| ≤ 6 := by
    simp [weights,Fin.sum_univ_succ,abs_neg,abs_of_nonpos (show b-1≤0 by linarith),
      abs_of_nonneg hbc]; linarith
  have hsumY : ∑ i, weights i • Y (points i) =
      (Y u-Y v)-c • (Y x-Y y)-b • (Y w-Y v) := by
    simp [weights,points,Fin.sum_univ_succ,sub_smul,smul_sub]; abel
  change ‖∑ i, weights i • Y (points i)‖ ≤ _ at hh
  rw [hsumY] at hh
  have hshort : ‖(Y u-Y v)-c • (Y x-Y y)-b • (Y w-Y v)‖ ≤ 48*s*t^3 := by
    exact hh.trans (by nlinarith [mul_nonneg (mul_nonneg hs (pow_nonneg ht.le 3)) (sub_nonneg.mpr hL)])
  have Ypair (p q : RowSpace 𝕜 n) (hp : ‖p‖=1) (hq : ‖q‖=1) : ‖Y p-Y q‖≤2*s := by
    have h' := h.upper ((s:𝕜) • p) ((s:𝕜) • q)
    rw [← smul_sub,norm_smul,RCLike.norm_ofReal,abs_of_nonneg hs] at h'
    exact h'.trans (by nlinarith [mul_le_mul_of_nonneg_left (norm_sub_le p q) hs])
  have hc' : |d-c| ≤ t^2 := by
    rw [abs_sub_comm,← hd]; exact sin_cos_approx (hd.trans_le ht')
  let D := Y x-Y y
  let B := Y w-Y v
  let A := Y u-Y v
  have h1 : ‖(d-c) • D‖ ≤ t^2*(2*s) := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hc' (Ypair x y hx hy) (norm_nonneg _) (sq_nonneg _)
  have h2 : ‖b • B‖ ≤ t^2*(2*s) := by
    rw [norm_smul,Real.norm_of_nonneg hbc]
    exact mul_le_mul hb (Ypair w v hw hv) (norm_nonneg _) (sq_nonneg _)
  have hs' : ‖A-c • D-b • B‖ ≤ 48*s*t^3 := hshort
  change ‖d • D-A‖ ≤ _
  rw [show d • D-A=(d-c) • D-b • B-(A-c • D-b • B) by rw [sub_smul]; abel]
  have hn := (norm_sub_le ((d-c) • D-b • B) (A-c • D-b • B)).trans
    (add_le_add_left (norm_sub_le ((d-c) • D) (b • B)) _)
  nlinarith [mul_nonneg (mul_nonneg hs (sq_nonneg t)) (sub_nonneg.mpr ht')]

end TruthMines.Results.OptimalMatrixOrbitDimension
