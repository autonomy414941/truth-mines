import TruthMines.QuquartPPTSchmidtNumber.FixedRangeDescentAndHyperplaneCurve

/-!
# Birational Bordiga Surface Polynomial Parametrization, Moment-Curve First-Variation Settlement, and Alice `Gr(2, 3)` Scalar-Shift Matrix-Pencil Duality

Constructs the global inverse-free, eigenvector-free degree-`(4, 4)` polynomial parametrization of
the `2`-dimensional Bordiga determinantal surface `X_{M_2} ⊂ ℂ⁵` for Yang–Leung–Tang (2016)
Question 3.9, proves product-vector partial-transpose nonnegativity along the Hankel moment curve
together with first-variation witness negativity at moment-curve roots, and establishes the Alice
`Gr(2, 3)` scalar-shift `SR ≤ 2` lift and `r × r` matrix-pencil PSD necessity theorem:

1. **Unimodular Hankel Toeplitz Frame `U_z = [m(z) | R_z]` & Exact Two-Band Inverse
   (`hankelUnimodularFrame`, `hankelUnimodularFrameInv`, `hankelRightInv_conjTranspose_mulVec_ne_zero`)**:
   Combines the rational normal moment curve `m(z) = (1, z, z², z³, z⁴)` and lower-triangular right
   inverse `R_z` into a unit lower-triangular `5 × 5` Toeplitz frame `U_z ∈ SL_5(ℂ)` with closed-form
   two-band inverse `U_z⁻¹` valid for *every* `z ∈ ℂ` (with zero excluded roots), proving that any
   nonzero vector orthogonal to `m(z)` has nonvanishing transverse projection `R_zᴴ v ≠ 0`.

2. **Inverse-Free Birational Polynomial Parametrization of the Bordiga Surface `X_{M_2}`
   (`bordigaPolyVec`, `bordigaPolyVec_kernel`, `hasSchmidtRankAtMost_two_bordigaPolyVec`)**:
   Using `(I_4 + t M_2 R_z) adj(I_4 + t M_2 R_z) = det(I_4 + t M_2 R_z) I_4`, defines the explicit
   polynomial map `(z, t) ∈ ℂ² ↦ y_{M_2}(z, t) ∈ ℂ⁵` satisfying
   `(((-z) H_0 + H_1) + t M_2) y_{M_2}(z, t) = 0`, `y_{M_2}(z, 0) = m(z)`,
   `y_{M_2}(z, t)_0 = det(I_4 + t M_2 R_z)`, and `HasSchmidtRankAtMost 2` after Schur-graph dilation
   for *all* `(z, t) ∈ ℂ²` and *all* Bob couplings `D : Fin 2 → M_4(ℂ)`.

3. **Moment-Curve Partial-Transpose Nonnegativity & First-Variation Witness Negativity
   (`hankelMomentVec_partialTransposeB_quad_eq`, `hankelMomentVec_partialTransposeB_quad_nonneg`,
   `exists_t_bordigaPolyVec_quad_neg_of_moment_root`, `dense_momentRootTransverseSet`)**:
   Proves `⟨H m(z), Q_0^{T_B} H m(z)⟩ = ⟨u(z), Q_0 u(z)⟩ ≥ 0` on all `z ∈ ℂ` for every `Q_0 ≥ 0`
   (where `u(z) = (1, z) ⊗ (1, z̄, z̄², z̄³)`), and proves by derivative-free continuity of `det` and
   `adjugate` at `t = 0` that whenever a witness vanishes on `m(z_0)` with `J_5 m(z_0) ≠ 0`, every
   coupling `M_2` in the open dense hyperplane complement
   `{M_2 | ⟨R_{z_0}ᴴ J_5 m(z_0), M_2 m(z_0)⟩ ≠ 0}` admits `t ∈ ℂ` making
   `⟨y_{M_2}(z_0, t), J_5 y_{M_2}(z_0, t)⟩ < 0`.

4. **Alice `Gr(2, 3)` Scalar-Shift `SR ≤ 2` Plane Lift & Matrix-Pencil PSD Necessity
   (`alicePlaneLift`, `hasSchmidtRankAtMost_two_alicePlaneLift`, `schurDualLift`,
   `factor_pencil_quad_nonneg_of_schurDualLift_sr_two_nonneg`)**:
   Lifts any `2 ⊗ 4` vector `ψ` along the `2`-plane `{(u_0, u_1, c_0 u_0 + c_1 u_1)} ∈ Gr(2, 3)` to
   an unconditional `SR ≤ 2` vector in `ℂ³ ⊗ ℂ⁴`, proving that any `3 ⊗ 4` Schur-dual witness
   `W_R = S_D^* C + R² (e_2 + D^* e_{01})(e_2 + D^* e_{01})^*` nonnegative on `SR ≤ 2` vectors has
   `Tr(W_R (schurGraphDilate D τ)) = Tr(C τ)` while forcing the `2`-parameter `r × r` matrix pencil
   `Fᴴ C F + R² (M_2 + c_0 F_0 + c_1 F_1)ᴴ (M_2 + c_0 F_0 + c_1 F_1)` to be positive semidefinite
   for all `(c_0, c_1) ∈ ℂ²`.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Unimodular Hankel Toeplitz frame `U_z = [m(z) | R_z]` & exact two-band inverse -/

/-- Unit lower-triangular `5 × 5` Toeplitz frame `U_z = [m(z) | R_z]` in `SL_5(ℂ)`. -/
def hankelUnimodularFrame (z : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  ![![1, 0, 0, 0, 0],
    ![z, 1, 0, 0, 0],
    ![z ^ 2, z, 1, 0, 0],
    ![z ^ 3, z ^ 2, z, 1, 0],
    ![z ^ 4, z ^ 3, z ^ 2, z, 1]]

/-- Closed-form two-band lower-bidiagonal inverse `U_z⁻¹` of `hankelUnimodularFrame z`. -/
def hankelUnimodularFrameInv (z : ℂ) : Matrix (Fin 5) (Fin 5) ℂ :=
  ![![1, 0, 0, 0, 0],
    ![-z, 1, 0, 0, 0],
    ![0, -z, 1, 0, 0],
    ![0, 0, -z, 1, 0],
    ![0, 0, 0, -z, 1]]

theorem hankelUnimodularFrame_mul_inv (z : ℂ) :
    hankelUnimodularFrame z * hankelUnimodularFrameInv z = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp [hankelUnimodularFrame, hankelUnimodularFrameInv] <;>
    ring

theorem hankelUnimodularFrameInv_mul (z : ℂ) :
    hankelUnimodularFrameInv z * hankelUnimodularFrame z = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;>
    simp [hankelUnimodularFrame, hankelUnimodularFrameInv] <;>
    ring

theorem hankelUnimodularFrame_col_zero (z : ℂ) (i : Fin 5) :
    hankelUnimodularFrame z i 0 = hankelMomentVec z i := by
  fin_cases i <;> rfl

theorem hankelUnimodularFrame_col_succ (z : ℂ) (i : Fin 5) (j : Fin 4) :
    hankelUnimodularFrame z i j.succ = hankelRightInv z i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- **Moment-Orthogonal Transverse Nondegeneracy**:
because `U_z = [m(z) | R_z]` is unimodular for every `z ∈ ℂ`, any nonzero vector `v ∈ ℂ⁵`
orthogonal to `m(z)` (`star (m(z)) ⬝ᵥ v = 0`) has `(R_z)ᴴ v ≠ 0`. -/
theorem hankelRightInv_conjTranspose_mulVec_ne_zero (z : ℂ)
    {v : Fin 5 → ℂ} (hv_ne : v ≠ 0) (horth : star (hankelMomentVec z) ⬝ᵥ v = 0) :
    (hankelRightInv z)ᴴ.mulVec v ≠ 0 := by
  intro hR0
  have hU0 : (hankelUnimodularFrame z)ᴴ.mulVec v = 0 := by
    ext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        hankelUnimodularFrame_col_zero, Pi.zero_apply]
      exact horth
    · have hj := congrFun hR0 j
      simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        hankelUnimodularFrame_col_succ] using hj
  have hv0 : v = 0 := by
    have h1 : (hankelUnimodularFrameInv z)ᴴ.mulVec ((hankelUnimodularFrame z)ᴴ.mulVec v) = 0 := by
      rw [hU0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, ← Matrix.conjTranspose_mul,
      hankelUnimodularFrame_mul_inv, Matrix.conjTranspose_one, Matrix.one_mulVec] at h1
    exact h1
  exact hv_ne hv0

/-! ### Section 2: Inverse-free birational polynomial parametrization of the Bordiga surface `X_{M_2}` -/

/-- Explicit inverse-free, eigenvector-free degree-`(4, 4)` polynomial parametrization
`y_{M_2}(z, t) := det(I_4 + t M_2 R_z) m(z) - t R_z adj(I_4 + t M_2 R_z) (M_2 m(z))`
of the Bordiga determinantal surface `X_{M_2} ⊂ ℂ⁵`. -/
noncomputable def bordigaPolyVec (M₂ : Matrix (Fin 4) (Fin 5) ℂ) (z t : ℂ) : Fin 5 → ℂ :=
  (1 + t • (M₂ * hankelRightInv z)).det • hankelMomentVec z -
    t • (hankelRightInv z).mulVec
      ((1 + t • (M₂ * hankelRightInv z)).adjugate.mulVec
        (M₂.mulVec (hankelMomentVec z)))

/-- **Exact Bordiga Polynomial Kernel Identity**:
for every `M₂ ∈ M_{4 × 5}(ℂ)` and every `(z, t) ∈ ℂ²`,
`(((-z) H_0 + H_1) + t M_2) y_{M_2}(z, t) = 0`. -/
theorem bordigaPolyVec_kernel (M₂ : Matrix (Fin 4) (Fin 5) ℂ) (z t : ℂ) :
    (((-z) • factorBlock hankelEmbed24 0 + factorBlock hankelEmbed24 1) + t • M₂).mulVec
      (bordigaPolyVec M₂ z t) = 0 := by
  let P := (-z) • factorBlock hankelEmbed24 0 + factorBlock hankelEmbed24 1
  let B : Matrix (Fin 4) (Fin 4) ℂ := 1 + t • (M₂ * hankelRightInv z)
  let u : Fin 4 → ℂ := M₂.mulVec (hankelMomentVec z)
  have hPm : (P + t • M₂).mulVec (hankelMomentVec z) = t • u := by
    rw [Matrix.add_mulVec, hankelPencil_mulVec_momentVec z, zero_add, Matrix.smul_mulVec]
  have hPR : (P + t • M₂) * hankelRightInv z = B := by
    rw [Matrix.add_mul, hankelPencil_mul_hankelRightInv z, Matrix.smul_mul]
  change (P + t • M₂).mulVec (B.det • hankelMomentVec z -
    t • (hankelRightInv z).mulVec (B.adjugate.mulVec u)) = 0
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hPm,
    Matrix.mulVec_mulVec, hPR, Matrix.mulVec_mulVec, Matrix.mul_adjugate B,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, smul_smul, mul_comm B.det t, sub_self]

theorem bordigaPolyVec_apply_zero (M₂ : Matrix (Fin 4) (Fin 5) ℂ) (z t : ℂ) :
    bordigaPolyVec M₂ z t 0 = (1 + t • (M₂ * hankelRightInv z)).det := by
  simp [bordigaPolyVec, hankelMomentVec, hankelRightInv, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four]

theorem bordigaPolyVec_zero_right (M₂ : Matrix (Fin 4) (Fin 5) ℂ) (z : ℂ) :
    bordigaPolyVec M₂ z 0 = hankelMomentVec z := by
  simp [bordigaPolyVec]

/-- **Universal `SR ≤ 2` Embedding of the Birational Bordiga Surface Polynomial**:
for *every* Bob coupling `D : Fin 2 → M_4(ℂ)` and *every* `(z, t) ∈ ℂ²`, the dilated vector
`(schurGraphMatrix D).mulVec (hankelEmbed24.mulVec (bordigaPolyVec (factorCouplingMatrix D hankelEmbed24) z t))`
has Schmidt rank at most `2`. -/
theorem hasSchmidtRankAtMost_two_bordigaPolyVec
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (z t : ℂ) :
    let M₂ := factorCouplingMatrix D hankelEmbed24
    HasSchmidtRankAtMost 2
      ((schurGraphMatrix D).mulVec (hankelEmbed24.mulVec (bordigaPolyVec M₂ z t))) := by
  intro M₂
  let y := bordigaPolyVec M₂ z t
  rw [hasSchmidtRankAtMost_two_fin3_iff]
  let a : Fin 3 → ℂ := ![-z, 1, t]
  have ha_ne : a ≠ 0 := fun h => by simpa [a] using congrFun h 1
  refine ⟨a, ha_ne, fun b => ?_⟩
  have hSF : ∀ (i : Fin 3) (c : Fin 4),
      (schurGraphMatrix D).mulVec (hankelEmbed24.mulVec y) (i, c) =
        ((schurGraphMatrix D * hankelEmbed24).mulVec y) (i, c) := fun i c => by
    rw [Matrix.mulVec_mulVec]
  rw [hSF 0 b, hSF 1 b, hSF 2 b]
  have hr0 : ((schurGraphMatrix D * hankelEmbed24).mulVec y) (0, b) =
      (factorBlock hankelEmbed24 0).mulVec y b := by
    simp [Matrix.mulVec, dotProduct, schurGraphMatrix_mul_factor_apply]
  have hr1 : ((schurGraphMatrix D * hankelEmbed24).mulVec y) (1, b) =
      (factorBlock hankelEmbed24 1).mulVec y b := by
    simp [Matrix.mulVec, dotProduct, schurGraphMatrix_mul_factor_apply]
  have hr2 : ((schurGraphMatrix D * hankelEmbed24).mulVec y) (2, b) =
      M₂.mulVec y b := by
    simp [M₂, Matrix.mulVec, dotProduct, schurGraphMatrix_mul_factor_apply]
  rw [hr0, hr1, hr2]
  have hker := congrFun (bordigaPolyVec_kernel M₂ z t) b
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at hker
  simpa [a, y, one_mul] using hker

/-! ### Section 3: Moment-curve product-vector nonnegativity & first-variation witness negativity -/

/-- Partial-transpose conjugate product vector `u(z) = (1, z) ⊗ (1, z̄, z̄², z̄³)` on `Fin 2 × Fin 4`. -/
def hankelConjugateProductVec (z : ℂ) : Fin 2 × Fin 4 → ℂ :=
  fun p => (if p.1 = 0 then 1 else z) * (star z) ^ p.2.1

/-- **Exact Partial-Transpose Moment-Curve Duality Identity**:
for *every* `8 × 8` matrix `Q₀` on `ℂ² ⊗ ℂ⁴` and *every* `z ∈ ℂ`,
`⟨H m(z), Q₀^{T_B} H m(z)⟩ = ⟨u(z), Q₀ u(z)⟩`. -/
theorem hankelMomentVec_partialTransposeB_quad_eq
    (Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) (z : ℂ) :
    star (hankelEmbed24.mulVec (hankelMomentVec z)) ⬝ᵥ
      (partialTransposeB Q₀).mulVec (hankelEmbed24.mulVec (hankelMomentVec z)) =
    star (hankelConjugateProductVec z) ⬝ᵥ Q₀.mulVec (hankelConjugateProductVec z) := by
  have hHm : hankelEmbed24.mulVec (hankelMomentVec z) = fun p => z ^ (p.1.1 + p.2.1) := by
    ext ⟨i, b⟩
    fin_cases i <;> fin_cases b <;>
      simp [hankelEmbed24, hankelMomentVec, Matrix.mulVec, dotProduct]
  have hu : hankelConjugateProductVec z = fun p => z ^ p.1.1 * (star z) ^ p.2.1 := by
    ext ⟨i, b⟩
    fin_cases i <;> simp [hankelConjugateProductVec]
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hHm, hu]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_four, partialTransposeB, Pi.star_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, hv3, pow_zero, pow_one, star_mul', star_pow, star_star]
  ring

/-- **Moment-Curve Partial-Transpose Nonnegativity**:
for every PSD `Q₀ ≥ 0` on `ℂ² ⊗ ℂ⁴` and every `z ∈ ℂ`, the Hankel witness `Hᴴ Q₀^{T_B} H` is
nonnegative at `m(z)`. -/
theorem hankelMomentVec_partialTransposeB_quad_nonneg
    {Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hQ₀ : Q₀.PosSemidef) (z : ℂ) :
    0 ≤ (star (hankelEmbed24.mulVec (hankelMomentVec z)) ⬝ᵥ
      (partialTransposeB Q₀).mulVec (hankelEmbed24.mulVec (hankelMomentVec z))).re := by
  rw [hankelMomentVec_partialTransposeB_quad_eq]
  exact (Complex.nonneg_iff.mp
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ₀).2 (hankelConjugateProductVec z))).1

private theorem continuous_det_of_entrywise {X n : Type*} [TopologicalSpace X]
    [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ}
    (hf : ∀ i j, Continuous fun x => f x i j) :
    Continuous fun x => (f x).det := by
  simp_rw [Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ => Continuous.const_smul ?_ _
  exact continuous_finsetProd _ fun i _ => hf (σ i) i

private theorem continuous_adjugate_entry_of_entrywise {X n : Type*} [TopologicalSpace X]
    [Fintype n] [DecidableEq n] {f : X → Matrix n n ℂ}
    (hf : ∀ i j, Continuous fun x => f x i j) (i j : n) :
    Continuous fun x => (f x).adjugate i j := by
  simp_rw [Matrix.adjugate_apply]
  refine continuous_det_of_entrywise fun a b => ?_
  by_cases haj : a = j
  · subst haj; simp [Matrix.updateRow_self]; exact continuous_const
  · simp [Matrix.updateRow_ne haj]; exact hf a b

private theorem star_conjTranspose_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (x : m → ℂ) (y : n → ℂ) :
    star (Aᴴ.mulVec x) ⬝ᵥ y = star x ⬝ᵥ A.mulVec y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem hermitian_quad_eq_zero_of_re_eq_zero {n : Type*} [Fintype n]
    {J : Matrix n n ℂ} (hJ : J.IsHermitian) {x : n → ℂ}
    (hre : (star x ⬝ᵥ J.mulVec x).re = 0) :
    star x ⬝ᵥ J.mulVec x = 0 := by
  have hself : star (star x ⬝ᵥ J.mulVec x) = star x ⬝ᵥ J.mulVec x := by
    calc star (star x ⬝ᵥ J.mulVec x)
        = star (J.mulVec x) ⬝ᵥ x := by simp [dotProduct, star_sum, star_mul', mul_comm]
      _ = star (Jᴴ.mulVec x) ⬝ᵥ x := by rw [hJ.eq]
      _ = star x ⬝ᵥ J.mulVec x := star_conjTranspose_mulVec_dotProduct J x x
  have him : (star x ⬝ᵥ J.mulVec x).im = 0 := Complex.conj_eq_iff_im.mp hself
  exact Complex.ext hre him

private theorem hermitian_dotProduct_symm {n : Type*} [Fintype n]
    {J : Matrix n n ℂ} (hJ : J.IsHermitian) (x y : n → ℂ) :
    star (star x ⬝ᵥ J.mulVec y) = star y ⬝ᵥ J.mulVec x := by
  calc star (star x ⬝ᵥ J.mulVec y)
      = star (J.mulVec y) ⬝ᵥ x := by simp [dotProduct, star_sum, star_mul', mul_comm]
    _ = star (Jᴴ.mulVec y) ⬝ᵥ x := by rw [hJ.eq]
    _ = star y ⬝ᵥ J.mulVec x := star_conjTranspose_mulVec_dotProduct J y x

/-- **First-Variation Negativity Theorem at Moment-Curve Roots**:
if a Hermitian witness `J₅ ∈ Herm_5(ℂ)` vanishes at `m(z₀)` (`(star (m(z₀)) ⬝ᵥ J₅ m(z₀)).re = 0`)
and `M₂ ∈ M_{4 × 5}(ℂ)` has nonvanishing transverse pairing
`star ((R_{z₀})ᴴ (J₅ m(z₀))) ⬝ᵥ (M₂ m(z₀)) ≠ 0`, then there exists `t ∈ ℂ` such that
`(star (bordigaPolyVec M₂ z₀ t) ⬝ᵥ J₅.mulVec (bordigaPolyVec M₂ z₀ t)).re < 0`. -/
theorem exists_t_bordigaPolyVec_quad_neg_of_moment_root
    {J₅ : Matrix (Fin 5) (Fin 5) ℂ} (hJ₅ : J₅.IsHermitian)
    (M₂ : Matrix (Fin 4) (Fin 5) ℂ) (z₀ : ℂ)
    (hroot : (star (hankelMomentVec z₀) ⬝ᵥ J₅.mulVec (hankelMomentVec z₀)).re = 0)
    (htrans : star ((hankelRightInv z₀)ᴴ.mulVec (J₅.mulVec (hankelMomentVec z₀))) ⬝ᵥ
      M₂.mulVec (hankelMomentVec z₀) ≠ 0) :
    ∃ t : ℂ,
      (star (bordigaPolyVec M₂ z₀ t) ⬝ᵥ J₅.mulVec (bordigaPolyVec M₂ z₀ t)).re < 0 := by
  let m : Fin 5 → ℂ := hankelMomentVec z₀
  let R : Matrix (Fin 5) (Fin 4) ℂ := hankelRightInv z₀
  let A : Matrix (Fin 4) (Fin 4) ℂ := M₂ * R
  let u : Fin 4 → ℂ := M₂.mulVec m
  let d : ℂ → ℂ := fun t => (1 + t • A).det
  let v : ℂ → Fin 5 → ℂ := fun t => R.mulVec ((1 + t • A).adjugate.mulVec u)
  have hm0 : star m ⬝ᵥ J₅.mulVec m = 0 := hermitian_quad_eq_zero_of_re_eq_zero hJ₅ hroot
  have hv0 : v 0 = R.mulVec u := by
    simp [v, Matrix.adjugate_one]
  let c₀ : ℂ := star m ⬝ᵥ J₅.mulVec (v 0)
  have hc₀_eq : c₀ = star (Rᴴ.mulVec (J₅.mulVec m)) ⬝ᵥ u := by
    dsimp [c₀]
    rw [hv0, ← star_conjTranspose_mulVec_dotProduct J₅ m (R.mulVec u), hJ₅.eq,
      ← star_conjTranspose_mulVec_dotProduct R (J₅.mulVec m) u]
  have hc₀_ne : c₀ ≠ 0 := by rwa [hc₀_eq]
  let ζ : ℂ := star c₀
  -- Expand `(star (bordigaPolyVec M₂ z₀ t) ⬝ᵥ J₅.mulVec (bordigaPolyVec M₂ z₀ t)).re`
  have hexpand : ∀ t : ℂ,
      (star (bordigaPolyVec M₂ z₀ t) ⬝ᵥ J₅.mulVec (bordigaPolyVec M₂ z₀ t)).re =
        -2 * ((star (d t) * t) * (star m ⬝ᵥ J₅.mulVec (v t))).re +
          Complex.normSq t * (star (v t) ⬝ᵥ J₅.mulVec (v t)).re := by
    intro t
    have hy : bordigaPolyVec M₂ z₀ t = d t • m - t • v t := rfl
    rw [hy]
    have hdot : star (d t • m - t • v t) ⬝ᵥ J₅.mulVec (d t • m - t • v t) =
        (star (d t) * d t) * (star m ⬝ᵥ J₅.mulVec m) -
          (star (d t) * t) * (star m ⬝ᵥ J₅.mulVec (v t)) -
          (star t * d t) * (star (v t) ⬝ᵥ J₅.mulVec m) +
          (star t * t) * (star (v t) ⬝ᵥ J₅.mulVec (v t)) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, star_sub, star_smul,
        dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hdot, hm0, mul_zero, zero_sub]
    let w₁ : ℂ := (star (d t) * t) * (star m ⬝ᵥ J₅.mulVec (v t))
    have hconj : (star t * d t) * (star (v t) ⬝ᵥ J₅.mulVec m) = star w₁ := by
      have h1 : star w₁ = (star t * d t) * (star (v t) ⬝ᵥ J₅.mulVec m) := by
        change star ((star (d t) * t) * (star m ⬝ᵥ J₅.mulVec (v t))) = _
        rw [star_mul', star_mul', star_star, hermitian_dotProduct_symm hJ₅ m (v t),
          mul_comm (d t) (star t)]
      exact h1.symm
    have hnorm : star t * t = (Complex.normSq t : ℂ) := by
      change (starRingEnd ℂ) t * t = (Complex.normSq t : ℂ)
      rw [mul_comm, Complex.mul_conj]
    have hre_w₁ : (star w₁).re = w₁.re := Complex.conj_re w₁
    change (-w₁ - ((star t * d t) * (star (v t) ⬝ᵥ J₅.mulVec m)) +
      (star t * t) * (star (v t) ⬝ᵥ J₅.mulVec (v t))).re =
      -2 * w₁.re + Complex.normSq t * (star (v t) ⬝ᵥ J₅.mulVec (v t)).re
    rw [hconj, hnorm, Complex.add_re, Complex.sub_re, Complex.neg_re, hre_w₁]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  let tFun : ℝ → ℂ := fun ε => (ε : ℂ) * ζ
  let g : ℝ → ℝ := fun ε =>
    -2 * ((star (d (tFun ε)) * ζ) * (star m ⬝ᵥ J₅.mulVec (v (tFun ε)))).re +
      ε * Complex.normSq ζ * (star (v (tFun ε)) ⬝ᵥ J₅.mulVec (v (tFun ε))).re
  have hfactor : ∀ ε : ℝ,
      (star (bordigaPolyVec M₂ z₀ (tFun ε)) ⬝ᵥ J₅.mulVec (bordigaPolyVec M₂ z₀ (tFun ε))).re =
        ε * g ε := by
    intro ε
    rw [hexpand (tFun ε)]
    have h1 : (star (d (tFun ε)) * tFun ε) * (star m ⬝ᵥ J₅.mulVec (v (tFun ε))) =
        (ε : ℂ) * ((star (d (tFun ε)) * ζ) * (star m ⬝ᵥ J₅.mulVec (v (tFun ε)))) := by
      dsimp [tFun]; ring
    have h2 : Complex.normSq (tFun ε) = ε ^ 2 * Complex.normSq ζ := by
      dsimp [tFun]
      rw [Complex.normSq_mul, Complex.normSq_ofReal]
      ring
    rw [h1, h2]
    simp only [g, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hB_cont : ∀ i j : Fin 4, Continuous fun ε : ℝ => (1 + tFun ε • A) i j := fun i j => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, tFun]
    exact continuous_const.add ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)
  have hd_cont : Continuous fun ε : ℝ => d (tFun ε) :=
    continuous_det_of_entrywise hB_cont
  have hv_cont : ∀ k : Fin 5, Continuous fun ε : ℝ => v (tFun ε) k := fun k => by
    simp only [v, Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
    refine continuous_finsetSum _ fun l _ =>
      (continuous_adjugate_entry_of_entrywise hB_cont j l).mul continuous_const
  have hJ_cont : ∀ (f₁ f₂ : ℝ → Fin 5 → ℂ),
      (∀ k, Continuous (f₁ · k)) → (∀ k, Continuous (f₂ · k)) →
      Continuous fun ε : ℝ => star (f₁ ε) ⬝ᵥ J₅.mulVec (f₂ ε) := by
    intro f₁ f₂ hc₁ hc₂
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    refine continuous_finsetSum _ fun i _ => (hc₁ i).star.mul ?_
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hc₂ j)
  have hg_cont : Continuous g := by
    refine Continuous.add ?_ ?_
    · refine continuous_const.mul (Complex.continuous_re.comp ?_)
      exact (hd_cont.star.mul continuous_const).mul
        (hJ_cont (fun _ => m) (fun ε => v (tFun ε)) (fun _ => continuous_const) hv_cont)
    · refine (continuous_id.mul continuous_const).mul (Complex.continuous_re.comp ?_)
      exact hJ_cont (fun ε => v (tFun ε)) (fun ε => v (tFun ε)) hv_cont hv_cont
  have hg0 : g 0 < 0 := by
    have ht0 : tFun 0 = 0 := by simp [tFun]
    have hd0 : d 0 = 1 := by simp [d]
    have hprod : ((star (1 : ℂ)) * ζ) * c₀ = (Complex.normSq c₀ : ℂ) := by
      change (starRingEnd ℂ) 1 * (starRingEnd ℂ) c₀ * c₀ = (Complex.normSq c₀ : ℂ)
      rw [map_one, one_mul, mul_comm, Complex.mul_conj]
    have hg0_eq : g 0 = -2 * Complex.normSq c₀ := by
      dsimp [g]
      rw [ht0, hd0]
      change -2 * (((star (1 : ℂ)) * ζ) * c₀).re +
        0 * Complex.normSq ζ * (star (v 0) ⬝ᵥ J₅.mulVec (v 0)).re = -2 * Complex.normSq c₀
      rw [hprod, Complex.ofReal_re, zero_mul, zero_mul, add_zero]
    rw [hg0_eq]
    have hpos : 0 < Complex.normSq c₀ := Complex.normSq_pos.mpr hc₀_ne
    linarith
  have htend : Filter.Tendsto (fun n : ℕ => g (1 / ((n : ℝ) + 1))) Filter.atTop (nhds (g 0)) :=
    (hg_cont.continuousAt.tendsto).comp tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hg0)).exists
  let ε₀ : ℝ := 1 / ((n : ℝ) + 1)
  have hε₀_pos : 0 < ε₀ := one_div_pos.mpr (by positivity)
  refine ⟨tFun ε₀, ?_⟩
  rw [hfactor ε₀]
  exact mul_neg_of_pos_of_neg hε₀_pos hn

/-- **Topological Density of the Transverse Hyperplane Complement**:
for any nonzero `v₀ ∈ ℂ⁴` and any `z₀ ∈ ℂ`, the set of couplings `M₂ ∈ M_{4 × 5}(ℂ)` with
`star v₀ ⬝ᵥ M₂.mulVec (hankelMomentVec z₀) ≠ 0` is topologically dense in `M_{4 × 5}(ℂ)`. -/
theorem dense_momentRootTransverseSet
    {v₀ : Fin 4 → ℂ} (hv₀ : v₀ ≠ 0) (z₀ : ℂ) :
    Dense {M₂ : Matrix (Fin 4) (Fin 5) ℂ |
      star v₀ ⬝ᵥ M₂.mulVec (hankelMomentVec z₀) ≠ 0} := by
  rw [dense_iff_closure_eq]
  ext M₀
  simp only [Set.mem_univ, iff_true]
  by_cases hM₀ : star v₀ ⬝ᵥ M₀.mulVec (hankelMomentVec z₀) ≠ 0
  · exact subset_closure hM₀
  · push Not at hM₀
    let Δ : Matrix (Fin 4) (Fin 5) ℂ := fun b k => if k = 0 then v₀ b else 0
    have hΔm : Δ.mulVec (hankelMomentVec z₀) = v₀ := by
      ext b
      simp [Δ, hankelMomentVec, Matrix.mulVec, dotProduct]
    have hv₀_sq : star v₀ ⬝ᵥ v₀ ≠ 0 := fun h => hv₀ (dotProduct_star_self_eq_zero.mp h)
    let cSeq : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    let M_seq : ℕ → Matrix (Fin 4) (Fin 5) ℂ :=
      fun n => M₀ + cSeq n • Δ
    have hmem : ∀ n : ℕ, M_seq n ∈ {M₂ : Matrix (Fin 4) (Fin 5) ℂ |
        star v₀ ⬝ᵥ M₂.mulVec (hankelMomentVec z₀) ≠ 0} := by
      intro n
      change star v₀ ⬝ᵥ (M_seq n).mulVec (hankelMomentVec z₀) ≠ 0
      dsimp [M_seq]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        hM₀, zero_add, hΔm]
      change cSeq n * (star v₀ ⬝ᵥ v₀) ≠ 0
      have hne1 : cSeq n ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (one_div_pos.mpr (by positivity)))
      exact mul_ne_zero hne1 hv₀_sq
    have htend : Filter.Tendsto M_seq Filter.atTop (nhds M₀) := by
      refine tendsto_pi_nhds.mpr fun b => tendsto_pi_nhds.mpr fun k => ?_
      have h0 : Filter.Tendsto (fun n : ℕ => M₀ b k + cSeq n * Δ b k)
          Filter.atTop (nhds (M₀ b k + ((0 : ℝ) : ℂ) * Δ b k)) :=
        tendsto_const_nhds.add
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp
            tendsto_one_div_add_atTop_nhds_zero_nat).mul tendsto_const_nhds)
      simpa [M_seq, cSeq] using h0
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- **Hankel Cholesky-Factor Witness Settlement at Transverse Moment-Curve Roots**:
for any invertible `K₅ ∈ GL_5(ℂ)` (`K₅ * K₅_inv = 1`, `F₅ = hankelEmbed24 * K₅`), any PSD `Q₀ ≥ 0`
vanishing on `hankelConjugateProductVec z₀` with `(hankelEmbed24ᴴ * partialTransposeB Q₀ * hankelEmbed24).mulVec (hankelMomentVec z₀) ≠ 0`,
and any Bob coupling `D : Fin 2 → M_4(ℂ)` in the dense transverse set
`star ((R_{z₀})ᴴ (J_{raw} m(z₀))) ⬝ᵥ (factorCouplingMatrix D hankelEmbed24) m(z₀) ≠ 0`,
there exists `w : Fin 5 → ℂ` such that `(schurGraphMatrix D).mulVec (F₅.mulVec w)` has Schmidt rank
`≤ 2` and `(star (F₅.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F₅.mulVec w)).re < 0`. -/
theorem exists_hankel_factor_sr_le_two_neg_of_moment_root
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {K₅ K₅_inv : Matrix (Fin 5) (Fin 5) ℂ} (hK : K₅ * K₅_inv = 1)
    {Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hQ₀ : Q₀.PosSemidef)
    (z₀ : ℂ)
    (hQ₀_u : Q₀.mulVec (hankelConjugateProductVec z₀) = 0)
    (htrans :
      let J_raw := hankelEmbed24ᴴ * partialTransposeB Q₀ * hankelEmbed24
      let M₂ := factorCouplingMatrix D hankelEmbed24
      star ((hankelRightInv z₀)ᴴ.mulVec (J_raw.mulVec (hankelMomentVec z₀))) ⬝ᵥ
        M₂.mulVec (hankelMomentVec z₀) ≠ 0) :
    let F₅ := hankelEmbed24 * K₅
    ∃ w : Fin 5 → ℂ,
      HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (F₅.mulVec w)) ∧
      (star (F₅.mulVec w) ⬝ᵥ (partialTransposeB Q₀).mulVec (F₅.mulVec w)).re < 0 := by
  intro F₅
  let J_raw : Matrix (Fin 5) (Fin 5) ℂ := hankelEmbed24ᴴ * partialTransposeB Q₀ * hankelEmbed24
  let M₂ : Matrix (Fin 4) (Fin 5) ℂ := factorCouplingMatrix D hankelEmbed24
  have hJ_raw : J_raw.IsHermitian := by
    change (hankelEmbed24ᴴ * partialTransposeB Q₀ * hankelEmbed24)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (partialTransposeB_isHermitian hQ₀.isHermitian).eq, ← Matrix.mul_assoc]
  have hroot : (star (hankelMomentVec z₀) ⬝ᵥ J_raw.mulVec (hankelMomentVec z₀)).re = 0 := by
    have h1 : star (hankelMomentVec z₀) ⬝ᵥ J_raw.mulVec (hankelMomentVec z₀) =
        star (hankelEmbed24.mulVec (hankelMomentVec z₀)) ⬝ᵥ
          (partialTransposeB Q₀).mulVec (hankelEmbed24.mulVec (hankelMomentVec z₀)) := by
      dsimp [J_raw]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, hankelMomentVec_partialTransposeB_quad_eq, hQ₀_u, dotProduct_zero, Complex.zero_re]
  obtain ⟨t, ht_neg⟩ :=
    exists_t_bordigaPolyVec_quad_neg_of_moment_root hJ_raw M₂ z₀ hroot htrans
  let y : Fin 5 → ℂ := bordigaPolyVec M₂ z₀ t
  let w : Fin 5 → ℂ := K₅_inv.mulVec y
  have hFw : F₅.mulVec w = hankelEmbed24.mulVec y := by
    dsimp [F₅, w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hK, Matrix.mul_one]
  refine ⟨w, ?_, ?_⟩
  · rw [hFw]
    exact hasSchmidtRankAtMost_two_bordigaPolyVec D z₀ t
  · rw [hFw]
    have hquad : star (hankelEmbed24.mulVec y) ⬝ᵥ (partialTransposeB Q₀).mulVec (hankelEmbed24.mulVec y) =
        star y ⬝ᵥ J_raw.mulVec y := by
      dsimp [J_raw]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hquad]
    exact ht_neg

/-! ### Section 4: Alice `Gr(2, 3)` scalar-shift `SR ≤ 2` plane lift & Schur-dual matrix-pencil PSD necessity -/

/-- Lift of any `2 ⊗ 4` vector `ψ : Fin 2 × Fin 4 → ℂ` along the `2`-plane
`{(u₀, u₁, c₀ u₀ + c₁ u₁)} ∈ Gr(2, 3)` to `ℂ³ ⊗ ℂ⁴`. -/
def alicePlaneLift (c₀ c₁ : ℂ) (ψ : Fin 2 × Fin 4 → ℂ) : Fin 3 × Fin 4 → ℂ :=
  fun p =>
    if p.1 = 0 then ψ (0, p.2)
    else if p.1 = 1 then ψ (1, p.2)
    else c₀ * ψ (0, p.2) + c₁ * ψ (1, p.2)

/-- **Universal `SR ≤ 2` Property of Alice's `Gr(2, 3)` Plane Lift**:
for all `(c₀, c₁) ∈ ℂ²` and all `ψ ∈ ℂ² ⊗ ℂ⁴`, `alicePlaneLift c₀ c₁ ψ` has Schmidt rank `≤ 2`. -/
theorem hasSchmidtRankAtMost_two_alicePlaneLift
    (c₀ c₁ : ℂ) (ψ : Fin 2 × Fin 4 → ℂ) :
    HasSchmidtRankAtMost 2 (alicePlaneLift c₀ c₁ ψ) := by
  rw [hasSchmidtRankAtMost_two_fin3_iff]
  let a : Fin 3 → ℂ := ![-c₀, -c₁, 1]
  have ha_ne : a ≠ 0 := fun h => by simpa [a] using congrFun h 2
  refine ⟨a, ha_ne, fun b => ?_⟩
  simp [a, alicePlaneLift]
  ring

/-- Canonical top-`2` qutrit-block inclusion `ℂ² ⊗ ℂ⁴ ↪ ℂ³ ⊗ ℂ⁴`. -/
def aliceEmbed24 : Matrix (Fin 3 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  fun p q => if p.1.1 = q.1.1 ∧ p.2 = q.2 then 1 else 0

/-- `4 × 12` Schur-graph residual operator `Ψ ↦ Ψ(2, ·) + (D 0)ᴴ Ψ(0, ·) + (D 1)ᴴ Ψ(1, ·)`
whose kernel in `ℂ³ ⊗ ℂ⁴` is precisely `range(schurGraphMatrix D)`. -/
def schurResidualMatrix (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 4) (Fin 3 × Fin 4) ℂ :=
  fun b q =>
    if q.1 = 0 then (D 0)ᴴ b q.2
    else if q.1 = 1 then (D 1)ᴴ b q.2
    else if b = q.2 then 1 else 0

/-- Canonical `3 ⊗ 4` penalized Schur-dual witness lift
`W_R := E C Eᴴ + R² (schurResidualMatrix D)ᴴ (schurResidualMatrix D)`. -/
def schurDualLift
    (C : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (R : ℝ) :
    Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ :=
  aliceEmbed24 * C * aliceEmbed24ᴴ +
    (((R ^ 2 : ℝ) : ℂ)) • ((schurResidualMatrix D)ᴴ * schurResidualMatrix D)

theorem aliceEmbed24_conjTranspose_mul_schurGraphMatrix
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) :
    aliceEmbed24ᴴ * schurGraphMatrix D = 1 := by
  ext ⟨i, b⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  have h0 : ∀ x : Fin 4, schurGraphMatrix D (0, x) (j, c) =
      if (0 : Fin 2) = j ∧ x = c then 1 else 0 := fun x => by
    rw [show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl, schurGraphMatrix,
      Matrix.of_apply, Fin.lastCases_castSucc]
  have h1 : ∀ x : Fin 4, schurGraphMatrix D (1, x) (j, c) =
      if (1 : Fin 2) = j ∧ x = c then 1 else 0 := fun x => by
    rw [show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl, schurGraphMatrix,
      Matrix.of_apply, Fin.lastCases_castSucc]
  simp only [aliceEmbed24, Matrix.conjTranspose_apply, h0, h1]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.one_apply, Prod.ext_iff, eq_comm]

theorem schurResidualMatrix_mul_schurGraphMatrix
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) :
    schurResidualMatrix D * schurGraphMatrix D = 0 := by
  ext b ⟨j, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  have h0 : ∀ x : Fin 4, schurGraphMatrix D (0, x) (j, c) =
      if (0 : Fin 2) = j ∧ x = c then 1 else 0 := fun x => by
    rw [show (0 : Fin 3) = Fin.castSucc (0 : Fin 2) from rfl, schurGraphMatrix,
      Matrix.of_apply, Fin.lastCases_castSucc]
  have h1 : ∀ x : Fin 4, schurGraphMatrix D (1, x) (j, c) =
      if (1 : Fin 2) = j ∧ x = c then 1 else 0 := fun x => by
    rw [show (1 : Fin 3) = Fin.castSucc (1 : Fin 2) from rfl, schurGraphMatrix,
      Matrix.of_apply, Fin.lastCases_castSucc]
  have h2 : ∀ x : Fin 4, schurGraphMatrix D (2, x) (j, c) = -star (D j c x) := fun x => by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl, schurGraphMatrix, Matrix.of_apply,
      Fin.lastCases_last, Matrix.conjTranspose_apply]
  simp only [schurResidualMatrix, Fin.isValue, ↓reduceIte,
    (by decide : ¬ ((1 : Fin 3) = 0)), (by decide : ¬ ((2 : Fin 3) = 0)),
    (by decide : ¬ ((2 : Fin 3) = 1)), h0, h1, h2]
  fin_cases j <;>
    simp [Matrix.conjTranspose_apply]

/-- **Exact Schur-Graph Pullback Identity**:
for every `R ∈ ℝ`, `(schurGraphMatrix D)ᴴ * schurDualLift C D R * schurGraphMatrix D = C`. -/
theorem conjTranspose_schurGraphMatrix_mul_schurDualLift
    (C : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (R : ℝ) :
    (schurGraphMatrix D)ᴴ * schurDualLift C D R * schurGraphMatrix D = C := by
  dsimp [schurDualLift]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h1 : (schurGraphMatrix D)ᴴ * (aliceEmbed24 * C * aliceEmbed24ᴴ) * schurGraphMatrix D =
      (aliceEmbed24ᴴ * schurGraphMatrix D)ᴴ * C * (aliceEmbed24ᴴ * schurGraphMatrix D) := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h2 : (schurGraphMatrix D)ᴴ * ((schurResidualMatrix D)ᴴ * schurResidualMatrix D) *
      schurGraphMatrix D =
      (schurResidualMatrix D * schurGraphMatrix D)ᴴ *
        (schurResidualMatrix D * schurGraphMatrix D) := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [h1, h2, aliceEmbed24_conjTranspose_mul_schurGraphMatrix,
    schurResidualMatrix_mul_schurGraphMatrix, Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.conjTranspose_zero, Matrix.zero_mul, smul_zero, add_zero]

/-- **Exact Trace Invariance of `schurDualLift` on `schurGraphDilate D τ`**:
for all `C`, `D`, `R`, and `τ`, `(schurDualLift C D R * schurGraphDilate D τ).trace = (C * τ).trace`. -/
theorem trace_schurDualLift_mul_schurGraphDilate
    (C : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (R : ℝ)
    (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    (schurDualLift C D R * schurGraphDilate D τ).trace = (C * τ).trace := by
  unfold schurGraphDilate
  let W := schurDualLift C D R
  let S := schurGraphMatrix D
  calc (W * (S * τ * Sᴴ)).trace
      = ((W * (S * τ)) * Sᴴ).trace := by rw [← Matrix.mul_assoc W (S * τ) Sᴴ]
    _ = (Sᴴ * (W * (S * τ))).trace := Matrix.trace_mul_comm _ _
    _ = ((Sᴴ * W * S) * τ).trace := by simp only [Matrix.mul_assoc]
    _ = (C * τ).trace := by rw [conjTranspose_schurGraphMatrix_mul_schurDualLift]

/-- **Alice `Gr(2, 3)` Scalar-Shift Matrix-Pencil Necessity Theorem**:
if `schurDualLift C D R` is nonnegative on every `SR ≤ 2` pure vector in `ℂ³ ⊗ ℂ⁴`, then for
every factor `F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ`, every `(c₀, c₁) ∈ ℂ²`, and every `w ∈ ℂ^r`,
`0 ≤ ⟨w, (Fᴴ C F + R² (M₂ + c₀ F₀ + c₁ F₁)ᴴ (M₂ + c₀ F₀ + c₁ F₁)) w⟩.re`. -/
theorem factor_pencil_quad_nonneg_of_schurDualLift_sr_two_nonneg {r : ℕ}
    (C : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ) (R : ℝ)
    (hSR2 : ∀ Ψ : Fin 3 × Fin 4 → ℂ, HasSchmidtRankAtMost 2 Ψ →
      0 ≤ (star Ψ ⬝ᵥ (schurDualLift C D R).mulVec Ψ).re)
    (F : Matrix (Fin 2 × Fin 4) (Fin r) ℂ)
    (c₀ c₁ : ℂ) (w : Fin r → ℂ) :
    let M₂ := factorCouplingMatrix D F
    let L := M₂ + c₀ • factorBlock F 0 + c₁ • factorBlock F 1
    0 ≤ (star w ⬝ᵥ (Fᴴ * C * F + (((R ^ 2 : ℝ) : ℂ)) • (Lᴴ * L)).mulVec w).re := by
  intro M₂ L
  let ψ : Fin 2 × Fin 4 → ℂ := F.mulVec w
  let Ψ : Fin 3 × Fin 4 → ℂ := alicePlaneLift (-c₀) (-c₁) ψ
  have hΨ_sr2 : HasSchmidtRankAtMost 2 Ψ :=
    hasSchmidtRankAtMost_two_alicePlaneLift (-c₀) (-c₁) ψ
  have h0 := hSR2 Ψ hΨ_sr2
  have hE : aliceEmbed24ᴴ.mulVec Ψ = ψ := by
    ext ⟨i, b⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    fin_cases i <;>
      simp [aliceEmbed24, Matrix.conjTranspose_apply, Ψ, alicePlaneLift]
  have hRes : (schurResidualMatrix D).mulVec Ψ = -(L.mulVec w) := by
    ext b
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three]
    have hLw : L.mulVec w b =
        M₂.mulVec w b + c₀ * (factorBlock F 0).mulVec w b + c₁ * (factorBlock F 1).mulVec w b := by
      simp [L, Matrix.add_mulVec, Matrix.smul_mulVec]
    have hM₂w : M₂.mulVec w b =
        -((D 0)ᴴ.mulVec (fun x => ψ (0, x)) b + (D 1)ᴴ.mulVec (fun x => ψ (1, x)) b) := by
      simp only [M₂, factorCouplingMatrix, Matrix.neg_mulVec, Matrix.add_mulVec,
        Pi.neg_apply, Pi.add_apply]
      congr 1
      have hb0 : ((D 0)ᴴ * factorBlock F 0).mulVec w = (D 0)ᴴ.mulVec (fun x => ψ (0, x)) := by
        rw [← Matrix.mulVec_mulVec]; rfl
      have hb1 : ((D 1)ᴴ * factorBlock F 1).mulVec w = (D 1)ᴴ.mulVec (fun x => ψ (1, x)) := by
        rw [← Matrix.mulVec_mulVec]; rfl
      rw [hb0, hb1]
    have hF0 : (factorBlock F 0).mulVec w b = ψ (0, b) := rfl
    have hF1 : (factorBlock F 1).mulVec w b = ψ (1, b) := rfl
    simp only [schurResidualMatrix, Ψ, alicePlaneLift, Fin.isValue, ↓reduceIte,
      (by decide : ¬ ((1 : Fin 3) = 0)), (by decide : ¬ ((2 : Fin 3) = 0)),
      (by decide : ¬ ((2 : Fin 3) = 1)), ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ]
    rw [Pi.neg_apply, hLw, hM₂w, hF0, hF1]
    simp only [Matrix.mulVec, dotProduct]
    ring
  have hquad_eq : star Ψ ⬝ᵥ (schurDualLift C D R).mulVec Ψ =
      star w ⬝ᵥ (Fᴴ * C * F + (((R ^ 2 : ℝ) : ℂ)) • (Lᴴ * L)).mulVec w := by
    dsimp [schurDualLift]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
    have ht1 : star Ψ ⬝ᵥ (aliceEmbed24 * C * aliceEmbed24ᴴ).mulVec Ψ =
        star w ⬝ᵥ (Fᴴ * C * F).mulVec w := by
      calc star Ψ ⬝ᵥ (aliceEmbed24 * C * aliceEmbed24ᴴ).mulVec Ψ
          = star Ψ ⬝ᵥ aliceEmbed24.mulVec (C.mulVec (aliceEmbed24ᴴ.mulVec Ψ)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = star (aliceEmbed24ᴴ.mulVec Ψ) ⬝ᵥ C.mulVec (aliceEmbed24ᴴ.mulVec Ψ) :=
            (star_conjTranspose_mulVec_dotProduct aliceEmbed24 Ψ _).symm
        _ = star (F.mulVec w) ⬝ᵥ C.mulVec (F.mulVec w) := by rw [hE]
        _ = star w ⬝ᵥ (Fᴴ * C * F).mulVec w := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
              Matrix.mulVec_mulVec]
    have ht2 : star Ψ ⬝ᵥ ((schurResidualMatrix D)ᴴ * schurResidualMatrix D).mulVec Ψ =
        star w ⬝ᵥ (Lᴴ * L).mulVec w := by
      calc star Ψ ⬝ᵥ ((schurResidualMatrix D)ᴴ * schurResidualMatrix D).mulVec Ψ
          = star Ψ ⬝ᵥ (schurResidualMatrix D)ᴴ.mulVec ((schurResidualMatrix D).mulVec Ψ) := by
            rw [← Matrix.mulVec_mulVec]
        _ = star ((schurResidualMatrix D).mulVec Ψ) ⬝ᵥ (schurResidualMatrix D).mulVec Ψ := by
            have h1 := star_conjTranspose_mulVec_dotProduct (schurResidualMatrix D)ᴴ Ψ
              ((schurResidualMatrix D).mulVec Ψ)
            rw [Matrix.conjTranspose_conjTranspose] at h1
            exact h1.symm
        _ = star (-(L.mulVec w)) ⬝ᵥ (-(L.mulVec w)) := by rw [hRes]
        _ = star (L.mulVec w) ⬝ᵥ L.mulVec w := by simp [star_neg, neg_dotProduct, dotProduct_neg]
        _ = star w ⬝ᵥ (Lᴴ * L).mulVec w := by
            rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rw [ht1, ht2, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  rwa [hquad_eq] at h0

end TruthMines.QuquartPPTSchmidtNumber
