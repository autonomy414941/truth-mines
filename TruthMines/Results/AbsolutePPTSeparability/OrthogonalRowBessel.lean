module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic

/-!
# Orthogonal-Row Bessel and Spectral Rayleigh Trace Bounds

Helper algebraic and spectral lemmas supporting `WernerProjectionPT.lean` and `WernerStateDefs.lean`:
- `isHermitian_ofReal_smul`, `mul_conjTranspose_posSemidef`, and `isHermitian_dotProduct_mulVec_im_zero`.
- `normSq_sum_le_of_orthogonal_rows`: Bessel's inequality for complex matrices `Ŷ` with `Ŷ * Ŷᴴ = diag(d)`.
- `sum_rayleigh_le_trace_of_orthogonal_rows`: Bessel-spectral trace upper bound for sub-orthonormal rows.
- `sum_six_reorder`: 6-fold finite sum reordering helper.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.AbsolutePPTSeparability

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

theorem sum_rayleigh_le_trace_of_orthogonal_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hP : P.PosSemidef)
    (ξ : ι → ι → ℂ) (δ : ι → ℝ)
    (hδ : ∀ r : ι, δ r = 0 ∨ δ r = 1)
    (horth : ∀ r₁ r₂ : ι,
      (∑ x : ι, ξ r₁ x * star (ξ r₂ x)) = if r₁ = r₂ then (δ r₁ : ℂ) else 0) :
    (∑ r : ι, (star (ξ r) ⬝ᵥ P.mulVec (ξ r)).re) ≤ P.trace.re := by
  let hH : P.IsHermitian := hP.1
  let UP : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix _ _ ℂ)
  let μ : ι → ℝ := hH.eigenvalues
  have hUP_mem : UP ∈ Matrix.unitaryGroup ι ℂ := hH.eigenvectorUnitary.2
  have hUP_inv : UPᴴ * UP = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hUP_mem)
  have hP_spec : P = UP * Matrix.diagonal (fun k => (μ k : ℂ)) * UPᴴ := by
    simpa [UP, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hH.spectral_theorem
  have hμ_nn : ∀ k : ι, 0 ≤ μ k := fun k => by
    have hdiag_eq : UPᴴ * P * UP = Matrix.diagonal (fun l => (μ l : ℂ)) := by
      calc UPᴴ * P * UP = (UPᴴ * UP) * Matrix.diagonal (fun l => (μ l : ℂ)) * (UPᴴ * UP) := by
            rw [hP_spec]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun l => (μ l : ℂ)) := by
            rw [hUP_inv, Matrix.one_mul, Matrix.mul_one]
    have hkk : (UPᴴ * P * UP) k k = (Matrix.diagonal (fun l => (μ l : ℂ))) k k := by rw [hdiag_eq]
    have hquad : (UPᴴ * P * UP) k k = star (fun x => UP x k) ⬝ᵥ P.mulVec (fun x => UP x k) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    rw [Matrix.diagonal_apply_eq, hquad] at hkk
    have hnn := (Complex.le_def.mp (hP.dotProduct_mulVec_nonneg (fun x => UP x k))).1
    have hre := congrArg Complex.re hkk
    simp only [Complex.zero_re, Complex.ofReal_re] at hnn hre
    linarith
  have hP_tr : P.trace.re = ∑ k : ι, μ k := by
    have htr : P.trace = ∑ k : ι, (μ k : ℂ) := by
      calc P.trace
          = ((UP * Matrix.diagonal (fun k => (μ k : ℂ))) * UPᴴ).trace := by rw [hP_spec]
        _ = (UPᴴ * (UP * Matrix.diagonal (fun k => (μ k : ℂ)))).trace := Matrix.trace_mul_comm _ _
        _ = ((UPᴴ * UP) * Matrix.diagonal (fun k => (μ k : ℂ))).trace := by rw [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun k => (μ k : ℂ))).trace := by rw [hUP_inv, Matrix.one_mul]
        _ = ∑ k : ι, (μ k : ℂ) := by simp [Matrix.trace, Matrix.diag]
    have := congrArg Complex.re htr
    simpa [Complex.re_sum] using this
  have hray_pt : ∀ r : ι,
      (star (ξ r) ⬝ᵥ P.mulVec (ξ r)).re =
        ∑ k : ι, μ k * Complex.normSq (∑ x : ι, UP x k * star (ξ r x)) := by
    intro r
    have hc : star (ξ r) ⬝ᵥ P.mulVec (ξ r) =
        ∑ k : ι, (μ k : ℂ) * (Complex.normSq (∑ x : ι, UP x k * star (ξ r x)) : ℂ) := by
      rw [hP_spec]
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Pi.star_apply]
      have hnorm_c : ∀ z : ℂ, (Complex.normSq z : ℂ) = z * star z := fun z => by
        rw [Complex.star_def, Complex.mul_conj]
      simp_rw [hnorm_c, star_sum, star_mul, star_star]
      trans ∑ x₁ : ι, ∑ k : ι, ∑ x₂ : ι,
          star (ξ r x₁) * (UP x₁ k * (μ k : ℂ) * star (UP x₂ k)) * ξ r x₂
      · refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        trans ∑ x₂ : ι, ∑ k : ι,
            star (ξ r x₁) * (UP x₁ k * (μ k : ℂ) * star (UP x₂ k)) * ξ r x₂
        · refine Finset.sum_congr rfl fun x₂ _ => by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        · exact Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    have hre := congrArg Complex.re hc
    simpa [Complex.re_sum] using hre
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hbessel : ∀ k : ι,
      (∑ r : ι, Complex.normSq (∑ x : ι, UP x k * star (ξ r x))) ≤ 1 := by
    intro k
    let m := Fintype.card ι
    let Ymat : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b => ξ (e.symm a) (e.symm b)
    let dvec : Fin m → ℝ := fun a => δ (e.symm a)
    have hYorth : Ymat * Ymatᴴ = Matrix.diagonal (fun a => (dvec a : ℂ)) := by
      ext a b
      simp only [Ymat, dvec, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.diagonal_apply]
      rw [Equiv.sum_comp e.symm (fun x => ξ (e.symm a) x * star (ξ (e.symm b) x)),
        horth (e.symm a) (e.symm b)]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : e.symm a ≠ e.symm b := fun h => hab (e.symm.injective h)
        simp [hab, hne]
    let wvec : Fin m → ℂ := fun b => UP (e.symm b) k
    have ⟨hzero, hle⟩ := normSq_sum_le_of_orthogonal_rows Ymat dvec hYorth wvec
    have hcoeff : ∀ a : Fin m,
        Complex.normSq (∑ b : Fin m, wvec b * star (Ymat a b)) =
          (if dvec a = 0 then (0 : ℝ) else (dvec a)⁻¹) *
            Complex.normSq (∑ b : Fin m, wvec b * star (Ymat a b)) := by
      intro a
      rcases hδ (e.symm a) with h0 | h1
      · have hd0 : dvec a = 0 := h0
        rw [hzero a hd0]; simp
      · have hd1 : dvec a = 1 := h1
        simp [hd1]
    have hLHS : (∑ r : ι, Complex.normSq (∑ x : ι, UP x k * star (ξ r x))) =
        ∑ a : Fin m, (if dvec a = 0 then (0 : ℝ) else (dvec a)⁻¹) *
          Complex.normSq (∑ b : Fin m, wvec b * star (Ymat a b)) := by
      rw [← Equiv.sum_comp e.symm (fun r => Complex.normSq (∑ x : ι, UP x k * star (ξ r x)))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hcoeff a]
      congr 1
      exact (Equiv.sum_comp e.symm (fun x => UP x k * star (ξ (e.symm a) x))).symm
    have hRHS : (∑ b : Fin m, Complex.normSq (wvec b)) = 1 := by
      dsimp [wvec]
      rw [Equiv.sum_comp e.symm (fun x => Complex.normSq (UP x k))]
      have hcol : (UPᴴ * UP) k k = (1 : Matrix ι ι ℂ) k k := by rw [hUP_inv]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at hcol
      have hre := congrArg Complex.re hcol
      simpa [Complex.star_def, mul_comm, Complex.mul_conj] using hre
    linarith
  simp_rw [hray_pt]
  rw [Finset.sum_comm, hP_tr]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (hbessel k) (hμ_nn k)
  linarith

theorem isHermitian_dotProduct_mulVec_im_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (η : ι → ℂ) :
    (star η ⬝ᵥ M.mulVec η).im = 0 := by
  have hconj : star (star η ⬝ᵥ M.mulVec η) = star η ⬝ᵥ M.mulVec η := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    have hsr : star (M s r) = M r s := congrFun (congrFun hM r) s
    rw [hsr]; ring
  have := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

theorem sum_six_reorder {ι : Type*} [Fintype ι]
    (F : ι → ι → ι → ι → ι → ι → ℂ) :
    (∑ i₁ : ι, ∑ j₁ : ι, ∑ i₂ : ι, ∑ j₂ : ι, ∑ p : ι, ∑ q : ι, F i₁ j₁ i₂ j₂ p q) =
      ∑ p : ι, ∑ q : ι, ∑ i₁ : ι, ∑ i₂ : ι, ∑ j₂ : ι, ∑ j₁ : ι, F i₁ j₁ i₂ j₂ p q := by
  have hpull5 : ∀ G : ι → ι → ι → ι → ι → ℂ,
      (∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, ∑ x : ι, G a b c d x) =
        ∑ x : ι, ∑ a : ι, ∑ b : ι, ∑ c : ι, ∑ d : ι, G a b c d x := fun G => by
    calc (∑ a, ∑ b, ∑ c, ∑ d, ∑ x, G a b c d x)
        = ∑ a, ∑ b, ∑ c, ∑ x, ∑ d, G a b c d x :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ x, ∑ c, ∑ d, G a b c d x :=
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ a, ∑ x, ∑ b, ∑ c, ∑ d, G a b c d x :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ x, ∑ a, ∑ b, ∑ c, ∑ d, G a b c d x := Finset.sum_comm
  rw [hpull5 (fun i₁ j₁ i₂ j₂ p => ∑ q : ι, F i₁ j₁ i₂ j₂ p q)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [hpull5 (fun i₁ j₁ i₂ j₂ q => F i₁ j₁ i₂ j₂ p q)]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i₁ _ => ?_
  trans ∑ i₂ : ι, ∑ j₁ : ι, ∑ j₂ : ι, F i₁ j₁ i₂ j₂ p q
  · exact Finset.sum_comm
  · exact Finset.sum_congr rfl fun i₂ _ => Finset.sum_comm

end TruthMines.Results.AbsolutePPTSeparability
