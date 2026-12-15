import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic

/-!
# Orthogonal-Row Bessel Bounds and Distinct-Eigenvalue Product Inequalities

Helper algebraic and spectral lemmas supporting the universal rank-two perturbation PPT cone
theorem (`RankTwoPPTCone.lean`):
- `map_star_mul`, `isHermitian_ofReal_smul`, and `mul_conjTranspose_posSemidef`.
- `normSq_sum_le_of_orthogonal_rows`: Bessel's inequality for complex matrices `Ŷ` satisfying
  `Ŷ * Ŷᴴ = diag(d)`.
- `distinct_eigenvalue_mul_le`: for nonnegative `d : Fin m → ℝ` summing to `S` with maximum
  `M = d qStar`, every pair `p ≠ q` satisfies `d p * d q ≤ M * (S - M)`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.AbsolutePPTSeparability

theorem map_star_mul {k l r : ℕ}
    (A : Matrix (Fin k) (Fin l) ℂ) (B : Matrix (Fin l) (Fin r) ℂ) :
    (A * B).map star = A.map star * B.map star := by
  ext i j
  simp [Matrix.mul_apply]

theorem isHermitian_ofReal_smul {ι : Type*} (r : ℝ) {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) : ((r : ℂ) • M).IsHermitian := by
  ext p q
  have h := congrFun (congrFun hM p) q
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul] at h ⊢
  have hr : star (r : ℂ) = (r : ℂ) := by simp
  rw [hr, h, mul_comm]

theorem mul_conjTranspose_posSemidef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (A * Aᴴ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_mul], fun x => ?_⟩
  let y : Fin n → ℂ := Aᴴ *ᵥ x
  have hquad : star x ⬝ᵥ (A * Aᴴ).mulVec x = ∑ j : Fin n, star (y j) * y j := by
    simp only [y, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
    trans ∑ p : Fin m, ∑ j : Fin n, ∑ q : Fin m,
      star (x p) * (A p j * star (A q j) * x q)
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hquad]
  have hnorm : (∑ j : Fin n, star (y j) * y j) =
      ((∑ j : Fin n, Complex.normSq (y j) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
  rw [hnorm, Complex.le_def]
  simp only [Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (y j), trivial⟩

theorem normSq_sum_le_of_orthogonal_rows {m n : ℕ}
    (Yhat : Matrix (Fin m) (Fin n) ℂ) (d : Fin m → ℝ)
    (horth : Yhat * Yhatᴴ = Matrix.diagonal (fun q => (d q : ℂ)))
    (w : Fin n → ℂ) :
    (∀ q : Fin m, d q = 0 → Complex.normSq (∑ j : Fin n, w j * star (Yhat q j)) = 0) ∧
    (∑ q : Fin m, (if d q = 0 then (0 : ℝ) else (d q)⁻¹) *
        Complex.normSq (∑ j : Fin n, w j * star (Yhat q j))) ≤
      ∑ j : Fin n, Complex.normSq (w j) := by
  have hrow_zero : ∀ q : Fin m, d q = 0 → ∀ j : Fin n, Yhat q j = 0 := by
    intro q hdq j
    have hdiag := congrFun (congrFun horth q) q
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, hdq,
      Complex.ofReal_zero] at hdiag
    have hre := congrArg Complex.re hdiag
    have hsum : (∑ k : Fin n, Complex.normSq (Yhat q k)) = 0 := by
      simpa [Complex.mul_conj] using hre
    have hj0 : Complex.normSq (Yhat q j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp
        hsum j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hj0
  have hfirst : ∀ q : Fin m, d q = 0 →
      Complex.normSq (∑ j : Fin n, w j * star (Yhat q j)) = 0 := by
    intro q hdq
    have h0 : (∑ j : Fin n, w j * star (Yhat q j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hrow_zero q hdq j, star_zero, mul_zero]
    rw [h0, Complex.normSq_zero]
  refine ⟨hfirst, ?_⟩
  let ip : Fin m → ℂ := fun q => ∑ j : Fin n, w j * star (Yhat q j)
  let α : Fin m → ℝ := fun q => if d q = 0 then 0 else (d q)⁻¹
  let c : Fin m → ℂ := fun q => (α q : ℂ) * ip q
  have hdc : ∀ q : Fin m, (d q : ℂ) * c q = ip q := by
    intro q
    by_cases hq : d q = 0
    · have hip0 : ip q = 0 := Complex.normSq_eq_zero.mp (hfirst q hq)
      simp [c, α, hq, hip0]
    · have hinv : (d q : ℂ) * ((d q)⁻¹ : ℂ) = 1 :=
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hq)
      calc (d q : ℂ) * c q = ((d q : ℂ) * ((d q)⁻¹ : ℂ)) * ip q := by
            dsimp [c, α]; simp only [hq, ↓reduceIte]; push_cast; ring
        _ = ip q := by rw [hinv, one_mul]
  let u : Fin n → ℂ := fun j => w j - ∑ q : Fin m, c q * Yhat q j
  have hu_nn : 0 ≤ ∑ j : Fin n, Complex.normSq (u j) :=
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hexp : (∑ j : Fin n, (Complex.normSq (u j) : ℂ)) =
      (∑ j : Fin n, (Complex.normSq (w j) : ℂ)) -
        ∑ q : Fin m, (α q : ℂ) * (Complex.normSq (ip q) : ℂ) := by
    have hnorm : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp_rw [hnorm]
    have hCross1 : (∑ j : Fin n, star (w j) * ∑ q : Fin m, c q * Yhat q j) =
        ∑ q : Fin m, c q * star (ip q) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [ip]
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [star_mul, star_star]; ring
    have hCross2 : (∑ j : Fin n, (∑ p : Fin m, star (c p * Yhat p j)) * w j) =
        ∑ p : Fin m, star (c p) * ip p := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp only [ip]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [star_mul]; ring
    have hQuad : (∑ j : Fin n, (∑ p : Fin m, star (c p * Yhat p j)) *
          (∑ q : Fin m, c q * Yhat q j)) =
        ∑ p : Fin m, star (c p) * ip p := by
      trans ∑ p : Fin m, ∑ q : Fin m, star (c p) * c q *
        (∑ j : Fin n, Yhat q j * star (Yhat p j))
      · simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => by
          simp only [star_mul]; ring
      · have hentry : ∀ p q : Fin m,
            (∑ j : Fin n, Yhat q j * star (Yhat p j)) =
              if q = p then (d q : ℂ) else 0 := by
          intro p q
          have := congrFun (congrFun horth q) p
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] using this
        simp_rw [hentry]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · simp only [↓reduceIte]
          calc star (c p) * c p * (d p : ℂ) = star (c p) * ((d p : ℂ) * c p) := by ring
            _ = star (c p) * ip p := by rw [hdc p]
        · intro q _ hqp; simp [hqp]
        · intro h; exact (h (Finset.mem_univ _)).elim
    have hsplit : (∑ j : Fin n, star (u j) * u j) =
        (∑ j : Fin n, star (w j) * w j) -
          (∑ j : Fin n, star (w j) * ∑ q : Fin m, c q * Yhat q j) -
          (∑ j : Fin n, (∑ p : Fin m, star (c p * Yhat p j)) * w j) +
          (∑ j : Fin n, (∑ p : Fin m, star (c p * Yhat p j)) *
            (∑ q : Fin m, c q * Yhat q j)) := by
      simp only [u, star_sub, star_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, hCross1, hCross2, hQuad]
    have hc_ip : ∀ q : Fin m, c q * star (ip q) = (α q : ℂ) * (star (ip q) * ip q) :=
      fun q => by dsimp [c]; ring
    simp_rw [hc_ip]
    ring
  have hre := congrArg Complex.re hexp
  simp only [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.ofReal_re] at hre
  change (∑ j : Fin n, Complex.normSq (u j)) =
    (∑ j : Fin n, Complex.normSq (w j)) -
      (∑ q : Fin m, α q * Complex.normSq (ip q)) at hre
  dsimp only [α, ip] at hre
  linarith

theorem distinct_eigenvalue_mul_le {m : ℕ} (d : Fin m → ℝ)
    (hd : ∀ r, 0 ≤ d r) {qStar : Fin m} {M S : ℝ}
    (hS : (∑ r : Fin m, d r) = S)
    (hqStar : d qStar = M) (hmax : ∀ r, d r ≤ M)
    {p q : Fin m} (hpq : p ≠ q) :
    d p * d q ≤ M * (S - M) := by
  have hM_nn : 0 ≤ M := hqStar ▸ hd qStar
  have hrest : ∀ r : Fin m, r ≠ qStar → d r ≤ S - M := by
    intro r hr
    have hpair : (∑ k ∈ ({qStar, r} : Finset (Fin m)), d k) ≤ ∑ k : Fin m, d k :=
      Finset.sum_le_univ_sum_of_nonneg fun k => hd k
    rw [Finset.sum_pair (Ne.symm hr), hS, hqStar] at hpair
    linarith
  by_cases hp : p = qStar
  · subst hp
    rw [hqStar]
    exact mul_le_mul_of_nonneg_left (hrest q (Ne.symm hpq)) hM_nn
  · have h1 := mul_le_mul (hrest p hp) (hmax q) (hd q) (sub_nonneg.mpr (by
      have := Finset.single_le_sum (fun k _ => hd k) (Finset.mem_univ qStar)
      linarith [hS, hqStar]))
    linarith

end TruthMines.AbsolutePPTSeparability
