import Mathlib.Analysis.Matrix.Spectrum
import TruthMines.AbsolutePPTSeparability.Defs

/-!
# Generalized Choi Maps: Definitions, Block Duality, and Exposed-Sphere Frobenius Bounds

Defines the Cho–Kye–Lee generalized Choi maps `generalizedChoiMap b c` and `idTensorGeneralizedChoi b c`
(`arXiv:1405.5853v3`, Section 5.3) together with their positivity parameter region
`IsPositiveGeneralizedChoiParam b c`, proves complete positivity at `(0, 0)`, and establishes the
exact block-Frobenius bound `Tr(W_*(v)^2) ≤ 1 / 2` along the exposed boundary sphere
`(2 - b - c)^2 + b^2 + c^2 = 2`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

/-- Cho–Kye–Lee generalized Choi map `Φ_{b, c} : M_3(ℂ) → M_3(ℂ)` (`a = 2 - b - c`), matching
Section 5.3 of Arunachalam–Johnston–Russo (`arXiv:1405.5853v3`). -/
noncomputable def generalizedChoiMap (b c : ℝ) (X : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun p q =>
    if p = q then
      (((2 - b - c : ℝ) : ℂ) * X p p +
        (b : ℂ) * X (p + 1) (p + 1) +
        (c : ℂ) * X (p + 2) (p + 2)) / 2
    else
      -(X p q) / 2

/-- `id_3 ⊗ Φ_{b, c}` acting on two-qutrit operators `Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ`. -/
noncomputable def idTensorGeneralizedChoi (b c : ℝ)
    (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun r s =>
    generalizedChoiMap b c (Matrix.of fun p q => ρ (r.1, p) (s.1, q)) r.2 s.2

/-- Exact parameter domain for positive Cho–Kye–Lee generalized Choi maps `Φ_{b, c}`
(Cho–Kye–Lee, *Linear Algebra Appl.* **171** (1992), 213–224; Arunachalam–Johnston–Russo
`arXiv:1405.5853v3`, Section 5.3): `b, c ≥ 0`, `a = 2 - b - c ≥ 0` (`b + c ≤ 2`), and either
`b + c ≤ 1` or `(b + c - 1)^2 ≤ b * c`. -/
def IsPositiveGeneralizedChoiParam (b c : ℝ) : Prop :=
  0 ≤ b ∧ 0 ≤ c ∧ b + c ≤ 2 ∧ (b + c ≤ 1 ∨ (b + c - 1) ^ 2 ≤ b * c)

private theorem normSq_inner_fin3_le (u w : Fin 3 → ℂ) :
    Complex.normSq (∑ i : Fin 3, u i * star (w i)) ≤
      (∑ i : Fin 3, Complex.normSq (u i)) * (∑ i : Fin 3, Complex.normSq (w i)) := by
  have hid : (∑ i : Fin 3, Complex.normSq (u i)) * (∑ i : Fin 3, Complex.normSq (w i)) -
      Complex.normSq (∑ i : Fin 3, u i * star (w i)) =
      Complex.normSq (u 0 * w 1 - u 1 * w 0) +
      Complex.normSq (u 1 * w 2 - u 2 * w 1) +
      Complex.normSq (u 2 * w 0 - u 0 * w 2) := by
    simp only [Fin.sum_univ_three, Complex.normSq_apply, Complex.star_def,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hnn : 0 ≤ Complex.normSq (u 0 * w 1 - u 1 * w 0) +
      Complex.normSq (u 1 * w 2 - u 2 * w 1) +
      Complex.normSq (u 2 * w 0 - u 0 * w 2) :=
    add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  linarith

private theorem frob_three_rank_one (a c b : ℝ) (x0 x1 x2 : Fin 3 → ℂ) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      Complex.normSq ((a : ℂ) * (x0 i * star (x0 j)) +
        (c : ℂ) * (x1 i * star (x1 j)) +
        (b : ℂ) * (x2 i * star (x2 j)))) =
    a ^ 2 * (∑ i : Fin 3, Complex.normSq (x0 i)) ^ 2 +
    c ^ 2 * (∑ i : Fin 3, Complex.normSq (x1 i)) ^ 2 +
    b ^ 2 * (∑ i : Fin 3, Complex.normSq (x2 i)) ^ 2 +
    2 * a * c * Complex.normSq (∑ i : Fin 3, x0 i * star (x1 i)) +
    2 * c * b * Complex.normSq (∑ i : Fin 3, x1 i * star (x2 i)) +
    2 * a * b * Complex.normSq (∑ i : Fin 3, x0 i * star (x2 i)) := by
  simp only [Fin.sum_univ_three, Complex.normSq_apply, Complex.star_def,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

theorem idTensorGeneralizedChoi_isHermitian (b c : ℝ)
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hρ : ρ.IsHermitian) :
    (idTensorGeneralizedChoi b c ρ).IsHermitian := by
  ext ⟨i, p⟩ ⟨j, q⟩
  have hentry : ∀ p₁ q₁ : Fin 3, star (ρ (j, p₁) (i, q₁)) = ρ (i, q₁) (j, p₁) := fun p₁ q₁ =>
    congrFun (congrFun hρ (i, q₁)) (j, p₁)
  have hstar2 : star (2 : ℂ) = 2 := by simp
  simp only [Matrix.conjTranspose_apply, idTensorGeneralizedChoi, generalizedChoiMap,
    Matrix.of_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, star_div₀, star_add, star_mul, hstar2,
      hentry p p, hentry (p + 1) (p + 1), hentry (p + 2) (p + 2)]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  · have hqp : q ≠ p := Ne.symm hpq
    simp only [hpq, hqp, ↓reduceIte, star_div₀, star_neg, hstar2, hentry q p]

private theorem generalizedChoiMap_block_duality (b c : ℝ)
    (X Y : Matrix (Fin 3) (Fin 3) ℂ) :
    (∑ p : Fin 3, ∑ q : Fin 3, generalizedChoiMap b c X p q * Y q p) =
      ∑ p : Fin 3, ∑ q : Fin 3, X p q * generalizedChoiMap c b Y q p := by
  simp only [generalizedChoiMap, Matrix.of_apply, Fin.sum_univ_three, Fin.isValue,
    ↓reduceIte, Fin.reduceEq,
    show ((0 : Fin 3) + 1) = 1 from rfl, show ((0 : Fin 3) + 2) = 2 from rfl,
    show ((1 : Fin 3) + 1) = 2 from rfl, show ((1 : Fin 3) + 2) = 0 from rfl,
    show ((2 : Fin 3) + 1) = 0 from rfl, show ((2 : Fin 3) + 2) = 1 from rfl]
  push_cast
  ring

theorem idTensorGeneralizedChoi_duality (b c : ℝ)
    (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) (v : Fin 3 × Fin 3 → ℂ) :
    star v ⬝ᵥ (idTensorGeneralizedChoi b c ρ).mulVec v =
      (ρ * idTensorGeneralizedChoi c b (projVec v)).trace := by
  trans ∑ i : Fin 3, ∑ j : Fin 3,
      ∑ p : Fin 3, ∑ q : Fin 3,
        generalizedChoiMap b c (Matrix.of fun p₁ q₁ => ρ (i, p₁) (j, q₁)) p q *
          (v (j, q) * star (v (i, p)))
  · simp only [dotProduct, Matrix.mulVec, idTensorGeneralizedChoi, Matrix.of_apply,
      Pi.star_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    trans ∑ p : Fin 3, ∑ j : Fin 3, ∑ q : Fin 3,
        star (v (i, p)) *
          (generalizedChoiMap b c (Matrix.of fun p₁ q₁ => ρ (i, p₁) (j, q₁)) p q * v (j, q))
    · refine Finset.sum_congr rfl fun p _ => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun q _ => by ring
  · have hblock : ∀ i j : Fin 3,
        (∑ p : Fin 3, ∑ q : Fin 3,
          generalizedChoiMap b c (Matrix.of fun p₁ q₁ => ρ (i, p₁) (j, q₁)) p q *
            (v (j, q) * star (v (i, p)))) =
        ∑ p : Fin 3, ∑ q : Fin 3,
          ρ (i, p) (j, q) *
            generalizedChoiMap c b (Matrix.of fun p₁ q₁ => v (j, p₁) * star (v (i, q₁))) q p :=
      fun i j => generalizedChoiMap_block_duality b c
        (Matrix.of fun p₁ q₁ => ρ (i, p₁) (j, q₁))
        (Matrix.of fun p₁ q₁ => v (j, p₁) * star (v (i, q₁)))
    simp_rw [hblock]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, idTensorGeneralizedChoi,
      projVec_apply, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]

theorem idTensorGeneralizedChoi_zero_zero_posSemidef
    {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ} (hρ : ρ.PosSemidef) :
    (idTensorGeneralizedChoi 0 0 ρ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨idTensorGeneralizedChoi_isHermitian 0 0 hρ.1, fun u => ?_⟩
  let w01 : Fin 3 × Fin 3 → ℂ := fun ⟨i, r⟩ =>
    if r = 0 then u (i, 0) else if r = 1 then -u (i, 1) else 0
  let w12 : Fin 3 × Fin 3 → ℂ := fun ⟨i, r⟩ =>
    if r = 1 then u (i, 1) else if r = 2 then -u (i, 2) else 0
  let w20 : Fin 3 × Fin 3 → ℂ := fun ⟨i, r⟩ =>
    if r = 2 then u (i, 2) else if r = 0 then -u (i, 0) else 0
  have hkraus : star u ⬝ᵥ (idTensorGeneralizedChoi 0 0 ρ).mulVec u =
      ((1 : ℂ) / 2) * (star w01 ⬝ᵥ ρ.mulVec w01 +
        star w12 ⬝ᵥ ρ.mulVec w12 + star w20 ⬝ᵥ ρ.mulVec w20) := by
    have hinner : ∀ i : Fin 3,
        (∑ p : Fin 3, star (u (i, p)) *
          ∑ j : Fin 3, ∑ q : Fin 3,
            idTensorGeneralizedChoi 0 0 ρ (i, p) (j, q) * u (j, q)) =
        ((1 : ℂ) / 2) * ∑ j : Fin 3,
          ((∑ p : Fin 3, star (w01 (i, p)) * ∑ q : Fin 3, ρ (i, p) (j, q) * w01 (j, q)) +
           (∑ p : Fin 3, star (w12 (i, p)) * ∑ q : Fin 3, ρ (i, p) (j, q) * w12 (j, q)) +
           (∑ p : Fin 3, star (w20 (i, p)) * ∑ q : Fin 3, ρ (i, p) (j, q) * w20 (j, q))) := by
      intro i
      trans ∑ j : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3,
          star (u (i, p)) * (idTensorGeneralizedChoi 0 0 ρ (i, p) (j, q) * u (j, q))
      · trans ∑ p : Fin 3, ∑ j : Fin 3, ∑ q : Fin 3,
            star (u (i, p)) * (idTensorGeneralizedChoi 0 0 ρ (i, p) (j, q) * u (j, q))
        · refine Finset.sum_congr rfl fun p _ => by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        · exact Finset.sum_comm
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [w01, w12, w20, idTensorGeneralizedChoi, generalizedChoiMap, Matrix.of_apply,
          Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq, star_neg, star_zero]
        push_cast
        ring
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
    have hpull : ∀ w : Fin 3 × Fin 3 → ℂ,
        (∑ i : Fin 3, ∑ p : Fin 3, star (w (i, p)) *
          ∑ j : Fin 3, ∑ q : Fin 3, ρ (i, p) (j, q) * w (j, q)) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ p : Fin 3,
          star (w (i, p)) * ∑ q : Fin 3, ρ (i, p) (j, q) * w (j, q) := fun w => by
      refine Finset.sum_congr rfl fun i _ => ?_
      trans ∑ p : Fin 3, ∑ j : Fin 3,
          star (w (i, p)) * ∑ q : Fin 3, ρ (i, p) (j, q) * w (j, q)
      · refine Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      · exact Finset.sum_comm
    rw [hpull w01, hpull w12, hpull w20]
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hkraus]
  have hhalf : (0 : ℂ) ≤ (1 : ℂ) / 2 := by rw [Complex.le_def]; norm_num
  exact mul_nonneg hhalf
    (add_nonneg (add_nonneg (hρ.dotProduct_mulVec_nonneg w01)
      (hρ.dotProduct_mulVec_nonneg w12)) (hρ.dotProduct_mulVec_nonneg w20))

theorem dual_witness_trace_and_frob_le
    {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : b + c ≤ 2)
    (hsphere : (2 - b - c) ^ 2 + b ^ 2 + c ^ 2 = 2)
    {v : Fin 3 × Fin 3 → ℂ} (hv : (∑ r : Fin 3 × Fin 3, Complex.normSq (v r)) = 1) :
    (idTensorGeneralizedChoi c b (projVec v)).trace = 1 ∧
      (idTensorGeneralizedChoi c b (projVec v) *
        idTensorGeneralizedChoi c b (projVec v)).trace.re ≤ (1 : ℝ) / 2 := by
  have hW_herm : (idTensorGeneralizedChoi c b (projVec v)).IsHermitian :=
    idTensorGeneralizedChoi_isHermitian c b (projVec_posSemidef v).1
  let r : Fin 3 → ℝ := fun p => ∑ i : Fin 3, Complex.normSq (v (i, p))
  have hr_sum : r 0 + r 1 + r 2 = 1 := by
    have h1 : (∑ p : Fin 3 × Fin 3, Complex.normSq (v p)) = r 0 + r 1 + r 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_three]
    linarith
  have hnorm_c : ∀ z : ℂ, z * star z = (Complex.normSq z : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj]
  have htr : (idTensorGeneralizedChoi c b (projVec v)).trace = 1 := by
    have hrow : ∀ i : Fin 3,
        (∑ p : Fin 3, idTensorGeneralizedChoi c b (projVec v) (i, p) (i, p)) =
        ∑ p : Fin 3, (Complex.normSq (v (i, p)) : ℂ) := fun i => by
      have hp_val : ∀ p : Fin 3,
          idTensorGeneralizedChoi c b (projVec v) (i, p) (i, p) =
            (((2 - c - b : ℝ) : ℂ) * (Complex.normSq (v (i, p)) : ℂ) +
              (c : ℂ) * (Complex.normSq (v (i, p + 1)) : ℂ) +
              (b : ℂ) * (Complex.normSq (v (i, p + 2)) : ℂ)) / 2 := fun p => by
        simp only [idTensorGeneralizedChoi, generalizedChoiMap, projVec_apply,
          Matrix.of_apply, ↓reduceIte, hnorm_c]
      simp_rw [hp_val]
      simp only [Fin.sum_univ_three, Fin.isValue,
        show ((0 : Fin 3) + 1) = 1 from rfl, show ((0 : Fin 3) + 2) = 2 from rfl,
        show ((1 : Fin 3) + 1) = 2 from rfl, show ((1 : Fin 3) + 2) = 0 from rfl,
        show ((2 : Fin 3) + 1) = 0 from rfl, show ((2 : Fin 3) + 2) = 1 from rfl]
      push_cast; ring
    have htr_def : (idTensorGeneralizedChoi c b (projVec v)).trace =
        ∑ i : Fin 3, ∑ p : Fin 3, idTensorGeneralizedChoi c b (projVec v) (i, p) (i, p) := by
      simp only [Matrix.trace, Matrix.diag]
      exact Fintype.sum_prod_type _
    have htot : (∑ i : Fin 3, ∑ p : Fin 3, Complex.normSq (v (i, p))) = 1 := by
      simpa only [Fintype.sum_prod_type] using hv
    rw [htr_def]
    simp_rw [hrow, ← Complex.ofReal_sum]
    rw [htot, Complex.ofReal_one]
  refine ⟨htr, ?_⟩
  let Wf : Fin 3 × Fin 3 → Fin 3 × Fin 3 → ℂ :=
    fun s₁ s₂ => idTensorGeneralizedChoi c b (projVec v) s₁ s₂
  have hfrob_eq : (idTensorGeneralizedChoi c b (projVec v) *
      idTensorGeneralizedChoi c b (projVec v)).trace.re =
      ∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, Complex.normSq (Wf (i, p) (j, q)) := by
    trans ∑ s₁ : Fin 3 × Fin 3, ∑ s₂ : Fin 3 × Fin 3, Complex.normSq (Wf s₁ s₂)
    · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum, Wf]
      refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => ?_
      have hq := congrFun (congrFun hW_herm s₂) s₁
      simp only [Matrix.conjTranspose_apply] at hq
      rw [← hq]; simp [Complex.normSq_apply]
    · simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      trans ∑ i : Fin 3, ∑ q : Fin 3, ∑ j : Fin 3, Complex.normSq (Wf (i, p) (j, q))
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · exact Finset.sum_comm
  rw [hfrob_eq]
  let G : Fin 3 → Fin 3 → ℂ := fun p q => ∑ i : Fin 3, v (i, p) * star (v (i, q))
  have hG_cs : ∀ p q : Fin 3, Complex.normSq (G p q) ≤ r p * r q := fun p q =>
    normSq_inner_fin3_le (fun i => v (i, p)) (fun i => v (i, q))
  have hG_symm : ∀ p q : Fin 3, Complex.normSq (G q p) = Complex.normSq (G p q) := fun p q => by
    have hconj : star (G p q) = G q p := by
      simp [G, star_sum, star_mul]
    rw [← hconj, Complex.star_def, Complex.normSq_conj]
  let a : ℝ := 2 - b - c
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hab_nn : 0 ≤ a * b + b * c + c * a := by positivity
  have hblock_off : ∀ {p q : Fin 3}, p ≠ q →
      4 * (∑ i : Fin 3, ∑ j : Fin 3, Complex.normSq (Wf (i, p) (j, q))) = r p * r q := by
    intro p q hpq
    have hpt : ∀ i j : Fin 3,
        Complex.normSq (Wf (i, p) (j, q)) =
          (Complex.normSq (v (i, p)) * Complex.normSq (v (j, q))) / 4 := fun i j => by
      simp only [Wf, idTensorGeneralizedChoi, generalizedChoiMap, projVec_apply, Matrix.of_apply,
        hpq, ↓reduceIte, Complex.normSq_div, Complex.normSq_neg, Complex.normSq_mul]
      rw [Complex.star_def, Complex.normSq_conj]
      norm_num
    simp_rw [hpt, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    dsimp [r]; ring
  have hblock_diag : ∀ p : Fin 3,
      4 * (∑ i : Fin 3, ∑ j : Fin 3, Complex.normSq (Wf (i, p) (j, p))) =
        a ^ 2 * (r p) ^ 2 + c ^ 2 * (r (p + 1)) ^ 2 + b ^ 2 * (r (p + 2)) ^ 2 +
        2 * a * c * Complex.normSq (G p (p + 1)) +
        2 * c * b * Complex.normSq (G (p + 1) (p + 2)) +
        2 * a * b * Complex.normSq (G p (p + 2)) := by
    intro p
    have hpt : ∀ i j : Fin 3,
        4 * Complex.normSq (Wf (i, p) (j, p)) =
          Complex.normSq ((a : ℂ) * (v (i, p) * star (v (j, p))) +
            (c : ℂ) * (v (i, p + 1) * star (v (j, p + 1))) +
            (b : ℂ) * (v (i, p + 2) * star (v (j, p + 2)))) := fun i j => by
      have hWpp : Wf (i, p) (j, p) =
          ((a : ℂ) * (v (i, p) * star (v (j, p))) +
            (c : ℂ) * (v (i, p + 1) * star (v (j, p + 1))) +
            (b : ℂ) * (v (i, p + 2) * star (v (j, p + 2)))) / 2 := by
        simp only [Wf, idTensorGeneralizedChoi, generalizedChoiMap, projVec_apply,
          Matrix.of_apply, ↓reduceIte, a]
        congr 2; push_cast; ring
      rw [hWpp, Complex.normSq_div]
      have hn2 : Complex.normSq (2 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
      rw [hn2]
      ring
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, hpt]
    exact frob_three_rank_one a c b (fun i => v (i, p))
      (fun i => v (i, p + 1)) (fun i => v (i, p + 2))
  let Bsum : Fin 3 → Fin 3 → ℝ :=
    fun p q => 4 * (∑ i : Fin 3, ∑ j : Fin 3, Complex.normSq (Wf (i, p) (j, q)))
  have hBsum_eq :
      4 * (∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, Complex.normSq (Wf (i, p) (j, q))) =
        ∑ p : Fin 3, ∑ q : Fin 3, Bsum p q := by
    dsimp [Bsum]; simp_rw [← Finset.mul_sum]
  have hBsum_unroll :
      (∑ p : Fin 3, ∑ q : Fin 3, Bsum p q) =
        (Bsum 0 0 + Bsum 0 1 + Bsum 0 2) +
        (Bsum 1 0 + Bsum 1 1 + Bsum 1 2) +
        (Bsum 2 0 + Bsum 2 1 + Bsum 2 2) := by
    rw [Fin.sum_univ_three]
    simp only [Fin.sum_univ_three]
  have hexp_frob :
      (∑ p : Fin 3, ∑ q : Fin 3, Bsum p q) =
        (a ^ 2 + b ^ 2 + c ^ 2) * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) +
        2 * (a * b + b * c + c * a) *
          (Complex.normSq (G 0 1) + Complex.normSq (G 1 2) + Complex.normSq (G 2 0)) +
        2 * (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) := by
    rw [hBsum_unroll]
    dsimp only [Bsum]
    rw [hblock_diag 0, hblock_diag 1, hblock_diag 2,
      hblock_off (by decide : (0 : Fin 3) ≠ 1), hblock_off (by decide : (0 : Fin 3) ≠ 2),
      hblock_off (by decide : (1 : Fin 3) ≠ 0), hblock_off (by decide : (1 : Fin 3) ≠ 2),
      hblock_off (by decide : (2 : Fin 3) ≠ 0), hblock_off (by decide : (2 : Fin 3) ≠ 1)]
    simp only [show ((0 : Fin 3) + 1) = 1 from rfl, show ((0 : Fin 3) + 2) = 2 from rfl,
      show ((1 : Fin 3) + 1) = 2 from rfl, show ((1 : Fin 3) + 2) = 0 from rfl,
      show ((2 : Fin 3) + 1) = 0 from rfl, show ((2 : Fin 3) + 2) = 1 from rfl]
    rw [hG_symm 1 0, hG_symm 2 1, hG_symm 2 0]
    ring
  have hsum_cs : Complex.normSq (G 0 1) + Complex.normSq (G 1 2) + Complex.normSq (G 2 0) ≤
      r 0 * r 1 + r 1 * r 2 + r 2 * r 0 := by
    linarith [hG_cs 0 1, hG_cs 1 2, hG_cs 2 0]
  have hab_val : 2 * (a * b + b * c + c * a) = 2 := by
    have hsum_abc : a + b + c = 2 := by dsimp [a]; ring
    nlinarith [hsphere, hsum_abc]
  have h4 : 4 * (∑ p : Fin 3, ∑ q : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
      Complex.normSq (Wf (i, p) (j, q))) ≤ 2 := by
    rw [hBsum_eq]
    calc (∑ p : Fin 3, ∑ q : Fin 3, Bsum p q)
        ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) +
            2 * (a * b + b * c + c * a) * (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) +
            2 * (r 0 * r 1 + r 1 * r 2 + r 2 * r 0) := by
          rw [hexp_frob]; nlinarith [hab_nn, hsum_cs]
      _ = 2 * (r 0 + r 1 + r 2) ^ 2 := by
          have hs : a ^ 2 + b ^ 2 + c ^ 2 = 2 := hsphere
          rw [hs, hab_val]; ring
      _ = 2 := by rw [hr_sum]; norm_num
  linarith

private theorem real_sum_mul_sq_le {γ : Type*} (s : Finset γ) (f g : γ → ℝ) :
    (∑ x ∈ s, f x * g x) ^ 2 ≤ (∑ x ∈ s, (f x) ^ 2) * (∑ x ∈ s, (g x) ^ 2) := by
  by_cases hg0 : (∑ x ∈ s, (g x) ^ 2) = 0
  · have hall : ∀ x ∈ s, g x = 0 := fun x hx =>
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (g y)).mp hg0 x hx)
    have hfg : (∑ x ∈ s, f x * g x) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hall x hx, mul_zero]
    rw [hfg, hg0]; norm_num
  · have hg_pos : 0 < ∑ x ∈ s, (g x) ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun x _ => sq_nonneg _) (Ne.symm hg0)
    let t : ℝ := (∑ x ∈ s, f x * g x) / (∑ x ∈ s, (g x) ^ 2)
    have hnn : 0 ≤ ∑ x ∈ s, (f x - t * g x) ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hexp : (∑ x ∈ s, (f x - t * g x) ^ 2) =
        (∑ x ∈ s, (f x) ^ 2) - (∑ x ∈ s, f x * g x) ^ 2 / (∑ x ∈ s, (g x) ^ 2) := by
      have h1 : (∑ x ∈ s, (f x - t * g x) ^ 2) =
          (∑ x ∈ s, (f x) ^ 2) - 2 * t * (∑ x ∈ s, f x * g x) + t ^ 2 * (∑ x ∈ s, (g x) ^ 2) := by
        trans (∑ x ∈ s, (f x) ^ 2) - (∑ x ∈ s, 2 * t * (f x * g x)) + ∑ x ∈ s, t ^ 2 * (g x) ^ 2
        · simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => by ring
        · rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [h1]; dsimp [t]; field_simp; ring
    exact (div_le_iff₀ hg_pos).mp (by linarith)

theorem complex_frob_re_sq_le {γ : Type*} (s : Finset γ) (A B : γ → ℂ) :
    ((∑ x ∈ s, A x * star (B x)).re) ^ 2 ≤
      (∑ x ∈ s, Complex.normSq (A x)) * (∑ x ∈ s, Complex.normSq (B x)) := by
  have h1 : (∑ x ∈ s, A x * star (B x)).re =
      ∑ x ∈ s, ((A x).re * (B x).re + (A x).im * (B x).im) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => by simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [h1]
  let U : Finset (γ × Bool) := s ×ˢ Finset.univ
  let f : γ × Bool → ℝ := fun p => if p.2 then (A p.1).re else (A p.1).im
  let g : γ × Bool → ℝ := fun p => if p.2 then (B p.1).re else (B p.1).im
  have hcs := real_sum_mul_sq_le U f g
  have hfg : (∑ p ∈ U, f p * g p) = ∑ x ∈ s, ((A x).re * (B x).re + (A x).im * (B x).im) := by
    dsimp [U, f, g]; rw [Finset.sum_product]; refine Finset.sum_congr rfl fun x _ => by simp
  have hf2 : (∑ p ∈ U, (f p) ^ 2) = ∑ x ∈ s, Complex.normSq (A x) := by
    dsimp [U, f]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => by simp [Complex.normSq_apply, sq]
  have hg2 : (∑ p ∈ U, (g p) ^ 2) = ∑ x ∈ s, Complex.normSq (B x) := by
    dsimp [U, g]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => by simp [Complex.normSq_apply, sq]
  rwa [hfg, hf2, hg2] at hcs

/-- Explicit satisfiability witness `(b, c) = (1 / 3, 4 / 3)` strictly inside the exposed curved
Cho–Kye–Lee boundary (`b + c = 5 / 3 > 1` and `(b + c - 1)^2 = 4 / 9 = b * c`). -/
theorem exists_exposed_generalizedChoiParam :
    ∃ b c : ℝ, IsPositiveGeneralizedChoiParam b c ∧ 1 < b + c ∧ (b + c - 1) ^ 2 = b * c :=
  ⟨1 / 3, 4 / 3, ⟨by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩,
   by norm_num, by norm_num⟩

end TruthMines.AbsolutePPTSeparability

