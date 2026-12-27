module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import TruthMines.Core.MeasureTheory.GaugeTheory.DysonSchwingerAndFirstExitBoundary
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteWilsonTranslation
public import TruthMines.Core.MeasureTheory.GaugeTheory.FourAxisPlaquetteChessboard
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionAction
public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.ProductChart
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.CharacterExpansion
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.UnitaryDual

/-!
# Crossover Doubling Theorems, Cyclic Cylinder Partition Floors, and Perturbed-Ball Seam Collapse

Rigorous formalization on `Lattice4DWilson` and `SU2WilsonBessel` of four core pillars of the
Gear 3 crossover and intermediate-coupling bridge (`[1.04, β_*]`):

1. **Hermitian PSD Trace Superadditivity, Non-Truncated `SU(2)` Cyclic Cylinder Positivity, and
   Unconditional `d`-Dimensional / 4D Partition, Chessboard, and Griffiths Bounds**:
   - Hermitian positive-semidefinite matrix trace inequalities (`posSemidef_pow`,
     `re_entry_pow_le_re_trace_pow`, `re_trace_diag_mul_psd_pow_nonneg`,
     `re_trace_pow_tangent_le`, `re_sum_diag_pow_le_re_trace_pow`, `re_trace_pow_add_ge`);
   - Exact unitary-representation factorization of `SU2WilsonBessel.spinCharacter m (g * h⁻¹)` and
     non-truncated cyclic cylinder limits (`su2_cyclic_cylinder_norm_ge_pow`,
     `su2_cyclic_cylinder_marked_increment_nonneg`) across arbitrary compact spatial slices;
   - Unconditional `d`-dimensional periodic torus partition lower bounds
     (`su2_torusD_normPartition_ge_one`, `su2_torusD_partition_ge_wilsonCharacterCoeff_pow`,
     covering `d = 3` spatial slices and `d = 4` `su2_partitionFunction_ge_wilsonCharacterCoeff_pow`),
     unconditional four-axis chessboard Bessel large-field tail theorem
     `su2_wilsonMeasure_forall_orientedPlaquetteDefect_ge_le_bessel`, unconditional single-plaquette
     Griffiths expectation floor `su2_wilsonMeasure_plaquette_ge_normalizedCoeff`, and unconditional
     two-sided 4D action sandwich `su2_wilsonMeasure_action_sandwich`.
2. **Certified `SU(2)` Crossover Bessel Constants & Uniform Occupation-Slope Floor (`[1.04, 1.10]`)**:
   - `su2_wilsonNormalizedCoeff_one_gt_249_of_ge_104` (`249 / 1000 < wilsonNormalizedCoeff 1 β`
     for all `β ≥ 26 / 25`) and `su2_spin1_fourCycle_trace_lt_688_at_104`
     (`240 * 9 * (wilsonNormalizedCoeff 2 (26 / 25)) ^ 4 < 688 / 100000`);
   - `su2_bessel_logSlope_eq_adjacentRatio` and `su2_normalizedCoeff_logSlope_gt_81_on_104_110`:
     uniform Bessel logarithmic occupation slope
     `81 / 100 < (m : ℝ) / β + adjacentRatio (m + 1) β - adjacentRatio 1 β` for all `m ≥ 1` and
     `β ∈ [26 / 25, 11 / 10]`.
3. **Operator-Theoretic Crossover Doubling & Hadamard-Square Dressing Theorems**:
   - `blockSchur_fourthMoment_drift_cancellation` (`t = 2` Block-Schur fourth-moment identity
     cancelling the quadratic off-constant drift `4 a² r²` identically);
   - `twoMode_cubic_excess_le_centered_trCube` (`t = 3` near-cube cubic trace excess bound
     valid without spectral positivity);
   - `hadamardProd_frobenius_le_maxEntry_mul` and `hadamardProd_quad_abs_le` (Schur Hadamard-product
     Frobenius and operator-norm bounds governing disconnected 8-strand loop pairs `C₄^{\circ 2}`).
4. **Perturbed-Ball Structural Audit (`RT-45`) & Posterior-Band Square-Root Stability**:
   - `posterior_band_sqrt_stability` (`√J_Q ≤ √J_P + √(2 (1 - BC²))`);
   - `rt45_wrongSign_scalarSSB_and_seam_foil` and `rt45_quartic_ballRadius_collapse`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Filter Topology
open scoped BigOperators Matrix ComplexOrder
open SU2WilsonBessel

/-! ## Section 1A: Finite Hermitian Positive-Semidefinite Matrix Trace Inequalities -/

section HermitianPSDTraces

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem isHermitian_pow {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∀ k : ℕ, (A ^ k).IsHermitian
  | 0 => Matrix.isHermitian_one
  | k + 1 => by
      change (A ^ k * A)ᴴ = A ^ k * A
      rw [Matrix.conjTranspose_mul, hA.eq, (isHermitian_pow hA k).eq]
      exact ( pow_succ' A k ).symm.trans (pow_succ A k)

omit [DecidableEq ι] in
private theorem finsupp_quad_eq_dotProduct (A : Matrix ι ι ℂ) (x : ι →₀ ℂ) :
    (x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj) =
      star (⇑x) ⬝ᵥ (A *ᵥ ⇑x) := by
  have h1 : (x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj) =
      ∑ i : ι, x.sum fun j xj => star (x i) * A i j * xj := by
    refine Finsupp.sum_fintype x _ fun i => ?_
    simp [Finsupp.sum]
  rw [h1]
  have h2 : ∀ i : ι, (x.sum fun j xj => star (x i) * A i j * xj) =
      ∑ j : ι, star (x i) * A i j * x j := fun i =>
    Finsupp.sum_fintype x _ fun j => by simp
  simp_rw [h2]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

private theorem complex_mul_star (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj]

private theorem re_complex_mul_star (z : ℂ) : (z * star z).re = Complex.normSq z := by
  rw [complex_mul_star, Complex.ofReal_re]

omit [DecidableEq ι] in
private theorem posSemidef_of_hermitian_dotProduct {A : Matrix ι ι ℂ}
    (hHerm : A.IsHermitian) (hquad : ∀ v : ι → ℂ, 0 ≤ star v ⬝ᵥ (A *ᵥ v)) :
    A.PosSemidef := by
  refine ⟨hHerm, fun x => ?_⟩
  rw [finsupp_quad_eq_dotProduct]
  exact hquad ⇑x

omit [DecidableEq ι] in
private theorem dotProduct_nonneg_of_posSemidef {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (v : ι → ℂ) :
    0 ≤ star v ⬝ᵥ (A *ᵥ v) := by
  let x : ι →₀ ℂ := Finsupp.equivFunOnFinite.symm v
  have hx : (⇑x : ι → ℂ) = v := rfl
  rw [← hx, ← finsupp_quad_eq_dotProduct]
  exact hA.2 x

/-- Elementary spectral-free positive semidefiniteness of all natural powers of a Hermitian
positive-semidefinite matrix `A`. -/
theorem posSemidef_pow {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (k : ℕ) :
    (A ^ k).PosSemidef := by
  refine posSemidef_of_hermitian_dotProduct (isHermitian_pow hA.isHermitian k) fun x => ?_
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    have hpow : A ^ (r + r) = (A ^ r)ᴴ * (A ^ r) := by
      rw [(isHermitian_pow hA.isHermitian r).eq, ← pow_add]
    rw [hpow, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_conjTranspose, star_star]
    have h1 := dotProduct_nonneg_of_posSemidef (Matrix.posSemidef_self_mul_conjTranspose (1 : Matrix ι ι ℂ))
      ((A ^ r) *ᵥ x)
    simp only [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.one_mulVec] at h1
    exact h1
  · subst hr
    have hpow : A ^ (2 * r + 1) = (A ^ r)ᴴ * (A * (A ^ r)) := by
      rw [(isHermitian_pow hA.isHermitian r).eq, ← Matrix.mul_assoc, ← pow_succ, ← pow_add]
      ring_nf
    rw [hpow, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    exact dotProduct_nonneg_of_posSemidef hA ((A ^ r) *ᵥ x)

private theorem posSemidef_conj {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) (M : Matrix α β ℂ) :
    (Mᴴ * A * M).PosSemidef := by
  refine posSemidef_of_hermitian_dotProduct ?_ fun x => ?_
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.isHermitian.eq, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    exact dotProduct_nonneg_of_posSemidef hA (M *ᵥ x)

private theorem diag_entry_re_nonneg {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (i : ι) :
    0 ≤ (A i i).re := by
  have h := dotProduct_nonneg_of_posSemidef hA (fun j => if j = i then (1 : ℂ) else 0)
  have heq : star (fun j => if j = i then (1 : ℂ) else 0) ⬝ᵥ
      (A *ᵥ (fun j => if j = i then (1 : ℂ) else 0)) = A i i := by
    simp [Matrix.mulVec, dotProduct]
  rw [heq] at h
  exact (RCLike.nonneg_iff.mp h).1

/-- For any Hermitian positive-semidefinite matrix `G`, nonnegative diagonal weights `c, c' ≥ 0`,
and `k ∈ ℕ`, `0 ≤ Re Tr(diag(c') * G * (diag(c) * G)^k)`. -/
theorem re_trace_diag_mul_psd_pow_nonneg {G : Matrix ι ι ℂ} (hG : G.PosSemidef)
    {c c' : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hc' : ∀ i, 0 ≤ c' i) (k : ℕ) :
    0 ≤ ((Matrix.diagonal (fun i => (c' i : ℂ)) * G *
      (Matrix.diagonal (fun i => (c i : ℂ)) * G) ^ k).trace).re := by
  let Dc : Matrix ι ι ℂ := Matrix.diagonal (fun i => (c i : ℂ))
  let Dc' : Matrix ι ι ℂ := Matrix.diagonal (fun i => (c' i : ℂ))
  let S : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((Real.sqrt (c i) : ℝ) : ℂ))
  have hS_herm : Sᴴ = S := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [S]
    · simp [S, Matrix.diagonal, hij, Ne.symm hij]
  have hS_sq : S * S = Dc := by
    dsimp only [S, Dc]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hc i)]
  cases k with
  | zero =>
    simp only [pow_zero, mul_one]
    have htr : (Dc' * G).trace = ∑ i : ι, (c' i : ℂ) * G i i := by
      simp [Dc', Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    rw [htr, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simpa using mul_nonneg (hc' i) (diag_entry_re_nonneg hG i)
  | succ m =>
    let H : Matrix ι ι ℂ := Sᴴ * G * S
    have hH : H.PosSemidef := posSemidef_conj hG S
    have hpow_eq : G * (Dc * G) ^ (m + 1) = (S * G)ᴴ * (H ^ m) * (S * G) := by
      have hmid : ∀ r : ℕ, (Dc * G) ^ (r + 1) = S * (H ^ r) * (S * G) := by
        intro r
        induction r with
        | zero =>
          simp only [zero_add, pow_one, pow_zero, mul_one]
          rw [← Matrix.mul_assoc, hS_sq]
        | succ r ih =>
          rw [pow_succ, ih]
          simp only [H, hS_herm, ← hS_sq, Matrix.mul_assoc]
          rw [pow_succ]
          simp [Matrix.mul_assoc]
      rw [hmid m, Matrix.conjTranspose_mul, hG.isHermitian.eq, hS_herm]
      simp [Matrix.mul_assoc]
    have hB : (G * (Dc * G) ^ (m + 1)).PosSemidef := by
      rw [hpow_eq]
      exact posSemidef_conj (posSemidef_pow hH m) (S * G)
    rw [Matrix.mul_assoc]
    have htr : (Dc' * (G * (Dc * G) ^ (m + 1))).trace =
        ∑ i : ι, (c' i : ℂ) * (G * (Dc * G) ^ (m + 1)) i i := by
      simp [Dc', Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    rw [htr, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simpa using mul_nonneg (hc' i) (diag_entry_re_nonneg hB i)

private theorem spectral_pow_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (m : ℕ) :
    A ^ m =
      (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (fun i => ((hA.eigenvalues i ^ m : ℝ) : ℂ)) *
        (star (hA.eigenvectorUnitary : Matrix ι ι ℂ)) := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let U_star : Matrix ι ι ℂ := star U
  have hUU : U_star * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hA.eigenvectorUnitary.2
  have hU1 : U * U_star = 1 := (Matrix.mem_unitaryGroup_iff).mp hA.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * U_star := by
    have hs := hA.spectral_theorem
    exact hs
  change A ^ m = U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ m : ℝ) : ℂ)) * U_star
  induction m with
  | zero =>
    simp [hU1]
  | succ m ih =>
    calc
      A ^ (m + 1) = A ^ m * A := pow_succ A m
      _ = (U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ m : ℝ) : ℂ)) * U_star) *
            (U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * U_star) := by
          rw [ih]; exact congrArg (_ * ·) hspec
      _ = U * (Matrix.diagonal (fun i => ((hA.eigenvalues i ^ m : ℝ) : ℂ)) *
            (U_star * U) * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))) * U_star := by
          simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ (m + 1) : ℝ) : ℂ)) * U_star := by
          rw [hUU, mul_one, Matrix.diagonal_mul_diagonal]
          congr 2
          funext i
          simp [pow_succ]

private theorem re_trace_pow_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (m : ℕ) :
    ((A ^ m).trace).re = ∑ i : ι, (hA.eigenvalues i) ^ m := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  let U_star : Matrix ι ι ℂ := star U
  have hUU : U_star * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hA.eigenvectorUnitary.2
  rw [spectral_pow_eq hA m, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  change ((U_star * U * Matrix.diagonal (fun i => ((hA.eigenvalues i ^ m : ℝ) : ℂ))).trace).re = _
  rw [hUU, one_mul, Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Complex.ofReal_re _

private theorem re_entry_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i₀ : ι) :
    (A i₀ i₀).re =
      ∑ k : ι, Complex.normSq ((hA.eigenvectorUnitary : Matrix ι ι ℂ) i₀ k) * hA.eigenvalues k := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have h1 : A = U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
    hA.spectral_theorem
  have hentry : (A i₀ i₀).re =
      ((U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ) i₀ i₀).re :=
    congrArg (fun M : Matrix ι ι ℂ => (M i₀ i₀).re) h1
  rw [hentry]
  change ((U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ) i₀ i₀).re =
    ∑ k : ι, Complex.normSq (U i₀ k) * hA.eigenvalues k
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmul : U i₀ k * ((hA.eigenvalues k : ℝ) : ℂ) * star (U i₀ k) =
      ((Complex.normSq (U i₀ k) * hA.eigenvalues k : ℝ) : ℂ) := by
    calc
      U i₀ k * ((hA.eigenvalues k : ℝ) : ℂ) * star (U i₀ k)
        = (U i₀ k * star (U i₀ k)) * ((hA.eigenvalues k : ℝ) : ℂ) := by ring
      _ = ((Complex.normSq (U i₀ k) * hA.eigenvalues k : ℝ) : ℂ) := by
        rw [complex_mul_star, ← Complex.ofReal_mul]
  rw [hmul, Complex.ofReal_re]

private theorem sum_normSq_row_eigenvectorUnitary {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i₀ : ι) :
    (∑ k : ι, Complex.normSq ((hA.eigenvectorUnitary : Matrix ι ι ℂ) i₀ k)) = 1 := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU1 : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hA.eigenvectorUnitary.2
  have hentry := congrArg (fun M : Matrix ι ι ℂ => (M i₀ i₀).re) hU1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.one_re, Complex.re_sum, re_complex_mul_star] at hentry
  exact hentry

/-- For any Hermitian positive-semidefinite matrix `A`, index `i₀`, and `m ∈ ℕ`,
`0 ≤ Re(A i₀ i₀)` and `(Re(A i₀ i₀))^m ≤ Re(Tr(A^m))`. -/
theorem re_entry_pow_le_re_trace_pow {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (i₀ : ι) (m : ℕ) :
    0 ≤ (A i₀ i₀).re ∧ ((A i₀ i₀).re) ^ m ≤ ((A ^ m).trace).re := by
  refine ⟨diag_entry_re_nonneg hA i₀, ?_⟩
  let U : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  have hw_nn : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ Complex.normSq (U i₀ k) :=
    fun k _ => Complex.normSq_nonneg _
  have hw_sum : ∑ k ∈ (Finset.univ : Finset ι), Complex.normSq (U i₀ k) = 1 :=
    sum_normSq_row_eigenvectorUnitary hA.isHermitian i₀
  have hmem : ∀ k ∈ (Finset.univ : Finset ι), hA.isHermitian.eigenvalues k ∈ Ici (0 : ℝ) :=
    fun k _ => hA.eigenvalues_nonneg k
  have hjensen := (convexOn_pow m).map_sum_le hw_nn hw_sum hmem
  simp only [smul_eq_mul] at hjensen
  rw [re_entry_eq_sum_eigenvalues hA.isHermitian i₀,
    re_trace_pow_eq_sum_eigenvalues hA.isHermitian m]
  exact hjensen.trans (Finset.sum_le_sum fun k _ => by
    have hwk_le : Complex.normSq (U i₀ k) ≤ 1 := by
      rw [← hw_sum]
      exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (U i₀ j)) (Finset.mem_univ k)
    exact mul_le_of_le_one_left (pow_nonneg (hA.eigenvalues_nonneg k) m) hwk_le)

/-- Scalar convexity tangent inequality `x^m + m (y - x) x^(m - 1) ≤ y^m` on `[0, ∞)` for `m ≥ 1`. -/
private theorem pow_tangent_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ {m : ℕ}, 1 ≤ m → x ^ m + (m : ℝ) * (y - x) * x ^ (m - 1) ≤ y ^ m
  | 0, hm => absurd hm (by decide)
  | 1, _ => by norm_num
  | m + 2, _ => by
      have ih := pow_tangent_le hx hy (Nat.succ_le_succ (Nat.zero_le m))
      have hdiff : y ^ (m + 2) - (x ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * (y - x) * x ^ (m + 1)) =
          y * (y ^ (m + 1) - (x ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * (y - x) * x ^ m)) +
            ((m + 1 : ℕ) : ℝ) * (y - x) ^ 2 * x ^ m := by
        push_cast; ring
      have h1 : 0 ≤ y * (y ^ (m + 1) - (x ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * (y - x) * x ^ m)) :=
        mul_nonneg hy (sub_nonneg.mpr (by simpa using ih))
      have h2 : 0 ≤ ((m + 1 : ℕ) : ℝ) * (y - x) ^ 2 * x ^ m :=
        mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (pow_nonneg hx m)
      have hsum : 0 ≤ y ^ (m + 2) - (x ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * (y - x) * x ^ (m + 1)) := by
        rw [hdiff]; exact add_nonneg h1 h2
      simpa using sub_nonneg.mp hsum

/-- **Operator-Convexity Trace Tangent Inequality** (`gear3-changing-aspect-and-electric-windings.md` §4):
For any two Hermitian positive-semidefinite matrices `A, B` and `m ≥ 1`,
`Re Tr(A^m) + m * Re Tr((B - A) * A^(m - 1)) ≤ Re Tr(B^m)`. -/
theorem re_trace_pow_tangent_le {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {m : ℕ} (hm : 1 ≤ m) :
    ((A ^ m).trace).re + (m : ℝ) * (((B - A) * A ^ (m - 1)).trace).re ≤ ((B ^ m).trace).re := by
  let UA : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let UB : Matrix ι ι ℂ := (hB.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let W : Matrix ι ι ℂ := UAᴴ * UB
  have hW_mem : W ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hA1 : UA * UAᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hA.isHermitian.eigenvectorUnitary.2
    have hB1 : UB * UBᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hB.isHermitian.eigenvectorUnitary.2
    simp only [W, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      UAᴴ * UB * (UBᴴ * UA) = UAᴴ * (UB * UBᴴ) * UA := by simp [Matrix.mul_assoc]
      _ = UAᴴ * UA := by rw [hB1, mul_one]
      _ = 1 := (Matrix.mem_unitaryGroup_iff').mp hA.isHermitian.eigenvectorUnitary.2
  have hW_row : ∀ i : ι, ∑ j : ι, Complex.normSq (W i j) = 1 := by
    intro i
    have h1 : W * Wᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hW_mem
    have he := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum, re_complex_mul_star] at he
    exact he
  have hW_col : ∀ j : ι, ∑ i : ι, Complex.normSq (W i j) = 1 := by
    intro j
    have h1 : Wᴴ * W = 1 := (Matrix.mem_unitaryGroup_iff').mp hW_mem
    have he := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) h1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum, mul_comm (star _) _, re_complex_mul_star] at he
    exact he
  let eigA := hA.isHermitian.eigenvalues
  let eigB := hB.isHermitian.eigenvalues
  have hBA : ((B * A ^ (m - 1)).trace).re =
      ∑ i : ι, ∑ j : ι, Complex.normSq (W i j) * (eigB j * eigA i ^ (m - 1)) := by
    have hBs : B = UB * Matrix.diagonal (fun j => ((eigB j : ℝ) : ℂ)) * UBᴴ :=
      hB.isHermitian.spectral_theorem
    have hAs : A ^ (m - 1) = UA * Matrix.diagonal (fun i => ((eigA i ^ (m - 1) : ℝ) : ℂ)) * UAᴴ :=
      spectral_pow_eq hA.isHermitian (m - 1)
    have hprod_eq : B * A ^ (m - 1) =
        (UB * Matrix.diagonal (fun j => ((eigB j : ℝ) : ℂ)) * UBᴴ) *
          (UA * Matrix.diagonal (fun i => ((eigA i ^ (m - 1) : ℝ) : ℂ)) * UAᴴ) := by
      exact congrArg₂ (· * ·) hBs hAs
    rw [hprod_eq]
    have htr : ((UB * Matrix.diagonal (fun j => ((eigB j : ℝ) : ℂ)) * UBᴴ) *
        (UA * Matrix.diagonal (fun i => ((eigA i ^ (m - 1) : ℝ) : ℂ)) * UAᴴ)).trace =
        (Matrix.diagonal (fun i => ((eigA i ^ (m - 1) : ℝ) : ℂ)) * W *
          Matrix.diagonal (fun j => ((eigB j : ℝ) : ℂ)) * Wᴴ).trace := by
      calc
        ((UB * Matrix.diagonal (fun j => ((eigB j : ℝ) : ℂ)) * UBᴴ) *
            (UA * Matrix.diagonal (fun i => ((eigA i ^ (m - 1) : ℝ) : ℂ)) * UAᴴ)).trace
          = (UAᴴ * ((UB * Matrix.diagonal (fun j => ((eigB j : ℝ) : ℂ)) * UBᴴ) *
              (UA * Matrix.diagonal (fun i => ((eigA i ^ (m - 1) : ℝ) : ℂ))))).trace := by
              rw [← Matrix.mul_assoc _ (UA * _) UAᴴ, Matrix.trace_mul_comm]
        _ = ((W * Matrix.diagonal (fun j => ((eigB j : ℝ) : ℂ)) * Wᴴ) *
              Matrix.diagonal (fun i => ((eigA i ^ (m - 1) : ℝ) : ℂ))).trace := by
              simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => ((eigA i ^ (m - 1) : ℝ) : ℂ)) * W *
              Matrix.diagonal (fun j => ((eigB j : ℝ) : ℂ)) * Wᴴ).trace := by
              rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]
    rw [htr]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmul : (((eigA i ^ (m - 1) : ℝ) : ℂ) * W i j * ((eigB j : ℝ) : ℂ)) * star (W i j) =
        ((Complex.normSq (W i j) * (eigB j * eigA i ^ (m - 1)) : ℝ) : ℂ) := by
      calc
        (((eigA i ^ (m - 1) : ℝ) : ℂ) * W i j * ((eigB j : ℝ) : ℂ)) * star (W i j)
          = (W i j * star (W i j)) * (((eigB j : ℝ) : ℂ) * ((eigA i ^ (m - 1) : ℝ) : ℂ)) := by ring
        _ = ((Complex.normSq (W i j) * (eigB j * eigA i ^ (m - 1)) : ℝ) : ℂ) := by
          rw [complex_mul_star]; push_cast; ring
    rw [hmul, Complex.ofReal_re]
  have hsub : (((B - A) * A ^ (m - 1)).trace).re =
      ((B * A ^ (m - 1)).trace).re - ((A ^ m).trace).re := by
    have hpow : A * A ^ (m - 1) = A ^ m := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
      simp [pow_succ']
    rw [Matrix.sub_mul, hpow, Matrix.trace_sub, Complex.sub_re]
  rw [hsub, hBA, re_trace_pow_eq_sum_eigenvalues hA.isHermitian m,
    re_trace_pow_eq_sum_eigenvalues hB.isHermitian m]
  change (∑ i : ι, eigA i ^ m) +
      (m : ℝ) * ((∑ i : ι, ∑ j : ι, Complex.normSq (W i j) * (eigB j * eigA i ^ (m - 1))) -
        (∑ i : ι, eigA i ^ m)) ≤ (∑ j : ι, eigB j ^ m)
  have hsumA : (∑ i : ι, eigA i ^ m) =
      ∑ i : ι, ∑ j : ι, Complex.normSq (W i j) * eigA i ^ m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, hW_row i, one_mul]
  have hsumB : (∑ j : ι, eigB j ^ m) =
      ∑ i : ι, ∑ j : ι, Complex.normSq (W i j) * eigB j ^ m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, hW_col j, one_mul]
  have hsumAA : (∑ i : ι, ∑ j : ι, Complex.normSq (W i j) * (eigB j * eigA i ^ (m - 1))) -
      (∑ i : ι, ∑ j : ι, Complex.normSq (W i j) * eigA i ^ m) =
      ∑ i : ι, ∑ j : ι, Complex.normSq (W i j) * ((eigB j - eigA i) * eigA i ^ (m - 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have heig_pow : eigA i ^ m = eigA i * eigA i ^ (m - 1) := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
      simp [pow_succ']
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heig_pow]; ring
  rw [hsumA, hsumB, hsumAA, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have hpt := pow_tangent_le (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j) hm
  have hmul := mul_le_mul_of_nonneg_left hpt (Complex.normSq_nonneg (W i j))
  linarith

end HermitianPSDTraces

section HermitianPSDSuperadditivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Schur–Horn Power Inequality for Hermitian PSD Diagonals**:
For any Hermitian positive-semidefinite matrix `M` and `m ∈ ℕ`,
`∑ s, (Re(M s s))^m ≤ Re Tr(M^m)`. -/
theorem re_sum_diag_pow_le_re_trace_pow {κ : Type*} [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℂ} (hM : M.PosSemidef) (m : ℕ) :
    (∑ s : κ, ((M s s).re) ^ m) ≤ ((M ^ m).trace).re := by
  let U : Matrix κ κ ℂ := (hM.isHermitian.eigenvectorUnitary : Matrix κ κ ℂ)
  have hcol : ∀ k : κ, ∑ s : κ, Complex.normSq (U s k) = 1 := by
    intro k
    have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hM.isHermitian.eigenvectorUnitary.2
    have he := congrArg (fun X : Matrix κ κ ℂ => (X k k).re) hUU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum, mul_comm (star _) _, re_complex_mul_star] at he
    exact he
  have hstep : ∀ s : κ, ((M s s).re) ^ m ≤
      ∑ k : κ, Complex.normSq (U s k) * (hM.isHermitian.eigenvalues k) ^ m := by
    intro s
    have hw_nn : ∀ k ∈ (Finset.univ : Finset κ), 0 ≤ Complex.normSq (U s k) :=
      fun k _ => Complex.normSq_nonneg _
    have hw_sum : ∑ k ∈ (Finset.univ : Finset κ), Complex.normSq (U s k) = 1 :=
      sum_normSq_row_eigenvectorUnitary hM.isHermitian s
    have hmem : ∀ k ∈ (Finset.univ : Finset κ), hM.isHermitian.eigenvalues k ∈ Ici (0 : ℝ) :=
      fun k _ => hM.eigenvalues_nonneg k
    have hj := (convexOn_pow m).map_sum_le hw_nn hw_sum hmem
    simp only [smul_eq_mul] at hj
    rw [re_entry_eq_sum_eigenvalues hM.isHermitian s]
    exact hj
  calc
    (∑ s : κ, ((M s s).re) ^ m)
        ≤ ∑ s : κ, ∑ k : κ, Complex.normSq (U s k) * (hM.isHermitian.eigenvalues k) ^ m :=
          Finset.sum_le_sum fun s _ => hstep s
    _ = ∑ k : κ, (∑ s : κ, Complex.normSq (U s k)) * (hM.isHermitian.eigenvalues k) ^ m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ k : κ, (hM.isHermitian.eigenvalues k) ^ m := by
          refine Finset.sum_congr rfl fun k _ => by rw [hcol k, one_mul]
    _ = ((M ^ m).trace).re := (re_trace_pow_eq_sum_eigenvalues hM.isHermitian m).symm

private theorem trace_mul_conjTranspose_pow {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (X : Matrix α β ℂ) :
    ∀ {m : ℕ}, 1 ≤ m → ((X * Xᴴ) ^ m).trace = ((Xᴴ * X) ^ m).trace
  | 0, hm => absurd hm (by decide)
  | 1, _ => by simp only [pow_one]; exact Matrix.trace_mul_comm X Xᴴ
  | k + 2, _ => by
      have hshift : ∀ r : ℕ, (X * Xᴴ) ^ (r + 1) = X * ((Xᴴ * X) ^ r) * Xᴴ := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          rw [pow_succ, ih]
          calc
            (X * (Xᴴ * X) ^ r * Xᴴ) * (X * Xᴴ)
              = X * ((Xᴴ * X) ^ r * (Xᴴ * X)) * Xᴴ := by simp [Matrix.mul_assoc]
            _ = X * (Xᴴ * X) ^ (r + 1) * Xᴴ := by rw [← pow_succ]
      rw [hshift (k + 1), Matrix.trace_mul_comm]
      have h2 : Xᴴ * (X * (Xᴴ * X) ^ (k + 1)) = (Xᴴ * X) ^ (k + 2) := by
        rw [← Matrix.mul_assoc, ← pow_succ']
      rw [← Matrix.mul_assoc] at *
      simpa [Matrix.mul_assoc] using congrArg Matrix.trace h2

/-- **Trace Power Superadditivity for Hermitian PSD Matrices**
(`gear3-changing-aspect-and-electric-windings.md` §4 Eq. (6)):
For any two Hermitian positive-semidefinite matrices `A, B` and `m ≥ 1`,
`Re Tr(A^m) + Re Tr(B^m) ≤ Re Tr((A + B)^m)`. -/
theorem re_trace_pow_add_ge {A B : Matrix ι ι ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {m : ℕ} (hm : 1 ≤ m) :
    ((A ^ m).trace).re + ((B ^ m).trace).re ≤ (((A + B) ^ m).trace).re := by
  let UA : Matrix ι ι ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let UB : Matrix ι ι ℂ := (hB.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)
  let eigA := hA.isHermitian.eigenvalues
  let eigB := hB.isHermitian.eigenvalues
  have hUAU : UAᴴ * UA = 1 := (Matrix.mem_unitaryGroup_iff').mp hA.isHermitian.eigenvectorUnitary.2
  have hUBU : UBᴴ * UB = 1 := (Matrix.mem_unitaryGroup_iff').mp hB.isHermitian.eigenvectorUnitary.2
  let DA_half : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((Real.sqrt (eigA i) : ℝ) : ℂ))
  let DB_half : Matrix ι ι ℂ := Matrix.diagonal (fun i => ((Real.sqrt (eigB i) : ℝ) : ℂ))
  let XA : Matrix ι ι ℂ := UA * DA_half
  let XB : Matrix ι ι ℂ := UB * DB_half
  have hDA_herm : DA_halfᴴ = DA_half := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [DA_half]
    · simp [DA_half, Matrix.diagonal, hij, Ne.symm hij]
  have hDB_herm : DB_halfᴴ = DB_half := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [DB_half]
    · simp [DB_half, Matrix.diagonal, hij, Ne.symm hij]
  have hDA_sq : DA_half * DA_half = Matrix.diagonal (fun i => ((eigA i : ℝ) : ℂ)) := by
    dsimp only [DA_half]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt (hA.eigenvalues_nonneg i))
  have hDB_sq : DB_half * DB_half = Matrix.diagonal (fun i => ((eigB i : ℝ) : ℂ)) := by
    dsimp only [DB_half]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (Real.mul_self_sqrt (hB.eigenvalues_nonneg i))
  have hXA_sq : XA * XAᴴ = A := by
    simp only [XA, Matrix.conjTranspose_mul, hDA_herm]
    calc
      UA * DA_half * (DA_half * UAᴴ)
        = UA * (DA_half * DA_half) * UAᴴ := by simp [Matrix.mul_assoc]
      _ = A := by rw [hDA_sq]; exact hA.isHermitian.spectral_theorem.symm
  have hXB_sq : XB * XBᴴ = B := by
    simp only [XB, Matrix.conjTranspose_mul, hDB_herm]
    calc
      UB * DB_half * (DB_half * UBᴴ)
        = UB * (DB_half * DB_half) * UBᴴ := by simp [Matrix.mul_assoc]
      _ = B := by rw [hDB_sq]; exact hB.isHermitian.spectral_theorem.symm
  let R : Matrix ι (ι ⊕ ι) ℂ := fun i s => Sum.elim (XA i) (XB i) s
  have hRR : R * Rᴴ = A + B := by
    rw [← hXA_sq, ← hXB_sq]
    ext i j
    change (∑ s : ι ⊕ ι, R i s * star (R j s)) =
      (∑ k : ι, XA i k * star (XA j k)) + (∑ k : ι, XB i k * star (XB j k))
    rw [Fintype.sum_sum_type]
    rfl
  let M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := Rᴴ * R
  have hM_psd : M.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self R
  have hdiagA : ∀ i : ι, (M (Sum.inl i) (Sum.inl i)).re = eigA i := by
    intro i
    have hentry : M (Sum.inl i) (Sum.inl i) = (XAᴴ * XA) i i := rfl
    have hXAXA : XAᴴ * XA = Matrix.diagonal (fun k => ((eigA k : ℝ) : ℂ)) := by
      calc
        XAᴴ * XA = DA_halfᴴ * (UAᴴ * UA) * DA_half := by
          simp [XA, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = DA_half * DA_half := by rw [hUAU, mul_one, hDA_herm]
        _ = Matrix.diagonal (fun k => ((eigA k : ℝ) : ℂ)) := hDA_sq
    rw [hentry, hXAXA]
    simp
  have hdiagB : ∀ i : ι, (M (Sum.inr i) (Sum.inr i)).re = eigB i := by
    intro i
    have hentry : M (Sum.inr i) (Sum.inr i) = (XBᴴ * XB) i i := rfl
    have hXBXB : XBᴴ * XB = Matrix.diagonal (fun k => ((eigB k : ℝ) : ℂ)) := by
      calc
        XBᴴ * XB = DB_halfᴴ * (UBᴴ * UB) * DB_half := by
          simp [XB, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = DB_half * DB_half := by rw [hUBU, mul_one, hDB_herm]
        _ = Matrix.diagonal (fun k => ((eigB k : ℝ) : ℂ)) := hDB_sq
    rw [hentry, hXBXB]
    simp
  have hsh := re_sum_diag_pow_le_re_trace_pow hM_psd m
  rw [Fintype.sum_sum_type] at hsh
  simp_rw [hdiagA, hdiagB] at hsh
  rw [re_trace_pow_eq_sum_eigenvalues hA.isHermitian m,
    re_trace_pow_eq_sum_eigenvalues hB.isHermitian m, ← hRR,
    trace_mul_conjTranspose_pow R hm]
  exact hsh

end HermitianPSDSuperadditivity

/-! ## Section 1B: `SU(2)` Character Factorization and Cyclic Cylinder Positivity -/

section CyclicCylinderPositivity

open CompactGraph

private abbrev su2IrrepDim (m : ℕ) : ℕ := (spinDualEquiv m).dimension

private def su2IrrepMat (m : ℕ) : SUN 2 →* Matrix.unitaryGroup (Fin (su2IrrepDim m)) ℂ :=
  (spinDualEquiv m).representative.matrices

private theorem continuous_su2IrrepMat_entry (m : ℕ) (i j : Fin (su2IrrepDim m)) :
    Continuous (fun g : SUN 2 => (su2IrrepMat m g).1 i j) := by
  have hc : Continuous (fun g : SUN 2 => (su2IrrepMat m g).1) :=
    continuous_subtype_val.comp (spinDualEquiv m).representative.continuous_matrices
  exact (continuous_apply j).comp ((continuous_apply i).comp hc)

private theorem spinCharacter_eq_su2IrrepMat_trace (m : ℕ) (g : SUN 2) :
    (spinCharacter m g : ℂ) = (su2IrrepMat m g).1.trace := by
  have h := (spinDualEquiv_character m g).symm
  rw [h]
  change LinearMap.trace ℂ _ (su2IrrepMat m g).1.toLin' = _
  exact Matrix.trace_toLin'_eq _

private theorem spinCharacter_mul_inv_eq_sum (m : ℕ) (g h : SUN 2) :
    (spinCharacter m (g * h⁻¹) : ℂ) =
      ∑ i : Fin (su2IrrepDim m), ∑ j : Fin (su2IrrepDim m),
        (su2IrrepMat m g).1 i j * star ((su2IrrepMat m h).1 i j) := by
  rw [spinCharacter_eq_su2IrrepMat_trace]
  have hmul : (su2IrrepMat m (g * h⁻¹)).1 = (su2IrrepMat m g).1 * ((su2IrrepMat m h).1)ᴴ := by
    have hm : su2IrrepMat m (g * h⁻¹) = su2IrrepMat m g * (su2IrrepMat m h)⁻¹ := by
      rw [map_mul, map_inv]
    exact congrArg Subtype.val hm
  rw [hmul]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]

private theorem su2IrrepMat_zero_entry (g : SUN 2) :
    ∀ i j : Fin (su2IrrepDim 0), (su2IrrepMat 0 g).1 i j = 1 := by
  have hdim : su2IrrepDim 0 = 1 := spinDualEquiv_dimension 0
  intro i j
  have hi_eq : i = j := by
    apply Fin.ext; omega
  subst hi_eq
  have htr := spinCharacter_eq_su2IrrepMat_trace 0 g
  rw [spinCharacter_zero, Complex.ofReal_one] at htr
  have hsum : (su2IrrepMat 0 g).1.trace = (su2IrrepMat 0 g).1 i i := by
    unfold Matrix.trace Matrix.diag
    rw [Finset.sum_eq_single i]
    · intro k _ hki
      exfalso; apply hki; apply Fin.ext; omega
    · simp
  exact hsum.symm.trans htr.symm

private abbrev SpinIdx (M : ℕ) : Type :=
  Σ m : Fin (M + 1), Fin (su2IrrepDim m.1) × Fin (su2IrrepDim m.1)

private def spinIdxZero (M : ℕ) : SpinIdx M :=
  ⟨0, (⟨0, by rw [su2IrrepDim, spinDualEquiv_dimension]; omega⟩,
       ⟨0, by rw [su2IrrepDim, spinDualEquiv_dimension]; omega⟩)⟩

private def spinEntry {M : ℕ} (ι : SpinIdx M) (g : SUN 2) : ℂ :=
  (su2IrrepMat ι.1.1 g).1 ι.2.1 ι.2.2

private theorem continuous_spinEntry {M : ℕ} (ι : SpinIdx M) :
    Continuous (spinEntry ι) :=
  continuous_su2IrrepMat_entry ι.1.1 ι.2.1 ι.2.2

private theorem spinEntry_zero (M : ℕ) (g : SUN 2) :
    spinEntry (spinIdxZero M) g = 1 :=
  su2IrrepMat_zero_entry g _ _

private def spinWeight {M : ℕ} (a : ℕ → ℝ) (ι : SpinIdx M) : ℝ :=
  (((ι.1.1 + 1 : ℕ) : ℝ) * a ι.1.1)

private theorem sum_spinWeight_mul_entries {M : ℕ} (a : ℕ → ℝ) (g₂ g₁ : SUN 2) :
    (∑ ι : SpinIdx M, ((spinWeight a ι : ℝ) : ℂ) * (spinEntry ι g₂ * star (spinEntry ι g₁))) =
      ((∑ m : Fin (M + 1), (((m.1 + 1 : ℕ) : ℝ) * a m.1) * spinCharacter m.1 (g₂ * g₁⁻¹) : ℝ) : ℂ) := by
  rw [Fintype.sum_sigma, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Fintype.sum_prod_type]
  have hpull :
      (∑ x : Fin (su2IrrepDim m.1), ∑ y : Fin (su2IrrepDim m.1),
        ((spinWeight a ⟨m, (x, y)⟩ : ℝ) : ℂ) *
          (spinEntry ⟨m, (x, y)⟩ g₂ * star (spinEntry ⟨m, (x, y)⟩ g₁))) =
      ((((m.1 + 1 : ℕ) : ℝ) * a m.1 : ℝ) : ℂ) *
        (∑ x : Fin (su2IrrepDim m.1), ∑ y : Fin (su2IrrepDim m.1),
          (su2IrrepMat m.1 g₂).1 x y * star ((su2IrrepMat m.1 g₁).1 x y)) := by
    dsimp only [spinWeight, spinEntry]
    simp_rw [← Finset.mul_sum]
  rw [hpull, ← spinCharacter_mul_inv_eq_sum]
  push_cast; ring

private theorem halfTrace_conj_inv (p g₂ g₁ : SUN 2) :
    halfTrace (p⁻¹ * (g₂ * g₁⁻¹) * p) = halfTrace (g₂ * g₁⁻¹) := by
  unfold halfTrace
  have hval : (p⁻¹ * (g₂ * g₁⁻¹) * p).1 = (p⁻¹).1 * ((g₂ * g₁⁻¹).1 * p.1) := by
    simp [Matrix.mul_assoc]
  have htr : ((p⁻¹).1 * ((g₂ * g₁⁻¹).1 * p.1)).trace = (g₂ * g₁⁻¹).1.trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    have hp : p.1 * (p⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel p)
    rw [hp, mul_one]
  rw [hval, htr]

private theorem spinCharacter_gauge_pair (m : ℕ) (h₁x h₁y h₂x h₂y u₁ u₂ : SUN 2) :
    spinCharacter m ((h₂x * u₂ * h₂y⁻¹) * (h₁x * u₁ * h₁y⁻¹)⁻¹) =
      spinCharacter m ((h₁x⁻¹ * h₂x) * u₂ * (h₁y⁻¹ * h₂y)⁻¹ * u₁⁻¹) := by
  unfold spinCharacter
  congr 1
  rw [← halfTrace_conj_inv h₁x (h₂x * u₂ * h₂y⁻¹) (h₁x * u₁ * h₁y⁻¹)]
  congr 1
  group

/-- Cyclic trace expansion along `Fin (k + 1)`: summing `∏ r : Fin (k + 1), d r (α r) * G (α r) (α (r - 1))`
over all cyclic index tuples `α : Fin (k + 1) → ℐ` equals `(diag(d 0) * G * ∏ ...).trace`, and when
`d r = c` for `r ≠ 0`, equals `(diag(d 0) * G * (diag(c) * G)^k).trace`. -/
private theorem fin_cyclic_sum_eq_matrix_trace {ℐ : Type*} [Fintype ℐ] [DecidableEq ℐ]
    (G : Matrix ℐ ℐ ℂ) (c c₀ : ℐ → ℝ) :
    ∀ k : ℕ,
      (∑ α : Fin (k + 1) → ℐ,
        (((c₀ (α 0) : ℝ) : ℂ) *
          (∏ m : Fin k, ((c (α m.succ) : ℝ) : ℂ)) *
          (G (α 0) (α (Fin.last k)) *
            ∏ m : Fin k, G (α m.succ) (α m.castSucc)))) =
      (Matrix.diagonal (fun i => (c₀ i : ℂ)) * G *
        (Matrix.diagonal (fun i => (c i : ℂ)) * G) ^ k).trace := by
  let Dc : Matrix ℐ ℐ ℂ := Matrix.diagonal (fun i => (c i : ℂ))
  let Dc₀ : Matrix ℐ ℐ ℂ := Matrix.diagonal (fun i => (c₀ i : ℂ))
  -- Auxiliary open-chain identity: summing over `β : Fin k → ℐ` gives `(G * (Dc * G)^k) i₀ j_last`?
  -- Wait: for `k = 0`, `α 0 = α (Fin.last 0)`, product is `c₀ (α 0) * G (α 0) (α 0) = (Dc₀ * G).trace`!
  -- Let's prove the open-chain lemma for `(G * (Dc * G)^k) i j` by induction on `k`!
  have hchain : ∀ (k : ℕ) (i₀ : ℐ),
      (∑ β : Fin k → ℐ,
        (∏ m : Fin k, ((c (β m) : ℝ) : ℂ)) *
        (G i₀ (Fin.cases i₀ β (Fin.last k)) *
          ∏ m : Fin k, G (β m) (Fin.cases i₀ β m.castSucc))) =
      (G * (Dc * G) ^ k) i₀ i₀ := by
    -- Wait: let's generalize the right endpoint `i_start` so induction on `k` is pure algebra!
    intro k i₀
    have hopen : ∀ (r : ℕ) (i_left i_right : ℐ),
        (∑ β : Fin r → ℐ,
          (∏ m : Fin r, ((c (β m) : ℝ) : ℂ)) *
          (G i_left (Fin.cases i_right β (Fin.last r)) *
            ∏ m : Fin r, G (β m) (Fin.cases i_right β m.castSucc))) =
        (G * (Dc * G) ^ r) i_left i_right := by
      intro r
      induction r with
      | zero =>
        intro i_left i_right
        simp
      | succ r ih =>
        intro i_left i_right
        -- Split `β : Fin (r + 1) → ℐ` into `b_last : ℐ` (at `Fin.last r`) and `γ : Fin r → ℐ` (on `castSucc`)
        let eqv : (Fin (r + 1) → ℐ) ≃ (ℐ × (Fin r → ℐ)) :=
          { toFun := fun β => (β (Fin.last r), fun m => β m.castSucc)
            invFun := fun p => Fin.snoc p.2 p.1
            left_inv := fun β => Fin.snoc_init_self β
            right_inv := fun p => by ext <;> simp }
        rw [Fintype.sum_equiv eqv _ (fun p =>
          (((c p.1 : ℝ) : ℂ) * ∏ m : Fin r, ((c (p.2 m) : ℝ) : ℂ)) *
            (G i_left p.1 * (G p.1 (Fin.cases i_right p.2 (Fin.last r)) *
              ∏ m : Fin r, G (p.2 m) (Fin.cases i_right p.2 m.castSucc))))]
        · rw [Fintype.sum_prod_type]
          have hstep : ∀ b : ℐ,
              (∑ γ : Fin r → ℐ,
                (((c b : ℝ) : ℂ) * ∏ m : Fin r, ((c (γ m) : ℝ) : ℂ)) *
                  (G i_left b * (G b (Fin.cases i_right γ (Fin.last r)) *
                    ∏ m : Fin r, G (γ m) (Fin.cases i_right γ m.castSucc)))) =
              G i_left b * ((c b : ℝ) : ℂ) * (G * (Dc * G) ^ r) b i_right := by
            intro b
            calc
              _ = (G i_left b * ((c b : ℝ) : ℂ)) *
                  (∑ γ : Fin r → ℐ,
                    (∏ m : Fin r, ((c (γ m) : ℝ) : ℂ)) *
                      (G b (Fin.cases i_right γ (Fin.last r)) *
                        ∏ m : Fin r, G (γ m) (Fin.cases i_right γ m.castSucc))) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun γ _ => ?_; ring
              _ = G i_left b * ((c b : ℝ) : ℂ) * (G * (Dc * G) ^ r) b i_right := by
                rw [ih b i_right, mul_assoc]
          simp_rw [hstep]
          have hrhs_pow : G * (Dc * G) ^ (r + 1) = (G * Dc) * (G * (Dc * G) ^ r) := by
            rw [pow_succ']
            simp [Matrix.mul_assoc]
          rw [hrhs_pow]
          simp only [Dc, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · intro β
          dsimp only [eqv]
          have h1 : (∏ m : Fin (r + 1), ((c (β m) : ℝ) : ℂ)) =
              ((c (β (Fin.last r)) : ℝ) : ℂ) * ∏ m : Fin r, ((c (β m.castSucc) : ℝ) : ℂ) := by
            rw [Fin.prod_univ_castSucc, mul_comm]
          have h2 : Fin.cases i_right β (Fin.last (r + 1)) = β (Fin.last r) := by
            rw [← Fin.succ_last r, Fin.cases_succ]
          have hcases_cs : ∀ x : Fin (r + 1),
              (Fin.cases i_right β x.castSucc : ℐ) =
                (Fin.cases i_right (fun m : Fin r => β m.castSucc) x : ℐ) := by
            intro x
            by_cases hx0 : x = 0
            · subst hx0; rfl
            · obtain ⟨y, rfl⟩ := Fin.eq_succ_of_ne_zero hx0
              have hcs : y.succ.castSucc = y.castSucc.succ := by ext; simp
              rw [hcs, Fin.cases_succ, Fin.cases_succ]
          have h3 : (∏ m : Fin (r + 1), G (β m) (Fin.cases i_right β m.castSucc)) =
              G (β (Fin.last r)) (Fin.cases i_right (fun m => β m.castSucc) (Fin.last r)) *
                ∏ m : Fin r, G (β m.castSucc) (Fin.cases i_right (fun m => β m.castSucc) m.castSucc) := by
            rw [Fin.prod_univ_castSucc, mul_comm]
            congr 1
            · rw [hcases_cs (Fin.last r)]
            · refine Finset.prod_congr rfl fun m _ => ?_
              rw [hcases_cs m.castSucc]
          rw [h1, h2, h3]
          rfl
    exact hopen k i₀ i₀
  intro k
  let split0 : (Fin (k + 1) → ℐ) ≃ (ℐ × (Fin k → ℐ)) :=
    { toFun := fun α => (α 0, fun m => α m.succ)
      invFun := fun p => Fin.cases p.1 p.2
      left_inv := fun α => by
        funext t
        cases t using Fin.cases <;> rfl
      right_inv := fun p => Prod.ext rfl (funext fun _ => rfl) }
  rw [Fintype.sum_equiv split0 _ (fun p =>
    ((c₀ p.1 : ℝ) : ℂ) *
      ((∏ m : Fin k, ((c (p.2 m) : ℝ) : ℂ)) *
        (G p.1 (Fin.cases p.1 p.2 (Fin.last k)) *
          ∏ m : Fin k, G (p.2 m) (Fin.cases p.1 p.2 m.castSucc))))]
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hchain k]
    rw [Matrix.mul_assoc]
    change (∑ x : ℐ, ((c₀ x : ℝ) : ℂ) * (G * (Dc * G) ^ k) x x) =
      (Dc₀ * (G * (Dc * G) ^ k)).trace
    simp [Dc₀, Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  · intro α
    simp only [split0, Equiv.coe_fn_mk]
    have hlast : Fin.cases (α 0) (fun m : Fin k => α m.succ) (Fin.last k) = α (Fin.last k) := by
      cases hh : Fin.last k using Fin.cases <;> rfl
    have hcs : ∀ m : Fin k, Fin.cases (α 0) (fun r : Fin k => α r.succ) m.castSucc = α m.castSucc := by
      intro m
      cases hh : m.castSucc using Fin.cases <;> rfl
    rw [hlast]
    simp_rw [hcs]
    ring

section AbstractCylinder

variable {Ω V_sp E_sp : Type*}
  [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]
  [Fintype V_sp] [DecidableEq V_sp] [Fintype E_sp] [DecidableEq E_sp]

def finCycSucc {k : ℕ} (t : Fin (k + 1)) : Fin (k + 1) :=
  if h : t.1 + 1 < k + 1 then ⟨t.1 + 1, h⟩ else 0

private theorem finCycSucc_castSucc {k : ℕ} (m : Fin k) :
    finCycSucc m.castSucc = m.succ := by
  unfold finCycSucc
  have h : m.castSucc.1 + 1 < k + 1 := Nat.succ_lt_succ m.2
  split_ifs
  rfl

private theorem finCycSucc_last (k : ℕ) :
    finCycSucc (Fin.last k) = 0 := by
  unfold finCycSucc
  have h : ¬ ((Fin.last k).1 + 1 < k + 1) := by simp
  split_ifs
  rfl

private def finCycPred {k : ℕ} (s : Fin (k + 1)) : Fin (k + 1) :=
  Fin.cases (Fin.last k) Fin.castSucc s

private theorem finCycSucc_pred {k : ℕ} (s : Fin (k + 1)) :
    finCycSucc (finCycPred s) = s := by
  cases s using Fin.cases with
  | zero => exact finCycSucc_last k
  | succ m => exact finCycSucc_castSucc m

private theorem finCycPred_succ {k : ℕ} (t : Fin (k + 1)) :
    finCycPred (finCycSucc t) = t := by
  by_cases h : t.1 + 1 < k + 1
  · let m : Fin k := ⟨t.1, Nat.lt_of_succ_lt_succ h⟩
    have ht : t = m.castSucc := by ext; rfl
    rw [ht, finCycSucc_castSucc]
    rfl
  · have ht : t = Fin.last k := by ext; simp; omega
    rw [ht, finCycSucc_last]
    rfl

private def finCycEquiv (k : ℕ) : Fin (k + 1) ≃ Fin (k + 1) where
  toFun := finCycSucc
  invFun := finCycPred
  left_inv := finCycPred_succ
  right_inv := finCycSucc_pred

def cylHolonomy {k : ℕ} (src tgt : E_sp → V_sp) (linkVal : Ω → E_sp → SUN 2)
    (ω : Fin (k + 1) → Ω) (h : Fin (k + 1) → V_sp → SUN 2) (t : Fin (k + 1)) (e : E_sp) :
    SUN 2 :=
  h t (src e) * linkVal (ω (finCycSucc t)) e * (h t (tgt e))⁻¹ * (linkVal (ω t) e)⁻¹

omit [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
  [MeasurableSpace Ω] [BorelSpace Ω] [DecidableEq V_sp] in
/-- Truncated one-step gauge-averaged kernel equals the separable Hermitian sum over
`EdgeSpinIdx := E_sp → SpinIdx M`. -/
private theorem step_trunc_integral_eq_sum (src tgt : E_sp → V_sp)
    (linkVal : Ω → E_sp → SUN 2) (M : ℕ) (a_step : E_sp → ℕ → ℝ) (ω₁ ω₂ : Ω) :
    let μV : Measure (V_sp → SUN 2) := Measure.pi (fun _ => sunHaar 2)
    let ψ (α : E_sp → SpinIdx M) (ω : Ω) : ℂ :=
      ∫ hv : V_sp → SUN 2,
        (∏ e : E_sp, spinEntry (α e) (hv (src e) * linkVal ω e * (hv (tgt e))⁻¹)) ∂μV
    ((∫ hv : V_sp → SUN 2,
        (∏ e : E_sp, ∑ m : Fin (M + 1),
          (((m.1 + 1 : ℕ) : ℝ) * a_step e m.1) *
            spinCharacter m.1 (hv (src e) * linkVal ω₂ e * (hv (tgt e))⁻¹ * (linkVal ω₁ e)⁻¹)) ∂μV : ℝ) : ℂ) =
      ∑ α : E_sp → SpinIdx M,
        (((∏ e : E_sp, spinWeight (a_step e) (α e)) : ℝ) : ℂ) * (ψ α ω₂ * star (ψ α ω₁)) := by
  intro μV ψ
  have : IsProbabilityMeasure μV := by dsimp only [μV]; infer_instance
  have hstar_intV : ∀ f : (V_sp → SUN 2) → ℂ,
      star (∫ hv : V_sp → SUN 2, f hv ∂μV) = ∫ hv : V_sp → SUN 2, star (f hv) ∂μV := fun f => by
    simpa only [Complex.star_def] using (integral_conj (μ := μV) (f := f)).symm
  have hcont_entry : ∀ (α : E_sp → SpinIdx M) (ω : Ω),
      Continuous (fun hv : V_sp → SUN 2 =>
        ∏ e : E_sp, spinEntry (α e) (hv (src e) * linkVal ω e * (hv (tgt e))⁻¹)) := by
    intro α ω
    refine continuous_finsetProd _ fun e _ => ?_
    refine (continuous_spinEntry (α e)).comp ?_
    exact (((continuous_apply (src e)).mul continuous_const).mul (continuous_apply (tgt e)).inv)
  have hrhs :
      (∑ α : E_sp → SpinIdx M,
        (((∏ e : E_sp, spinWeight (a_step e) (α e)) : ℝ) : ℂ) * (ψ α ω₂ * star (ψ α ω₁))) =
      ∫ h₁ : V_sp → SUN 2,
        (∫ h₂ : V_sp → SUN 2,
          ((∏ e : E_sp, ∑ m : Fin (M + 1),
            (((m.1 + 1 : ℕ) : ℝ) * a_step e m.1) *
              spinCharacter m.1
                (((h₁ (src e))⁻¹ * h₂ (src e)) * linkVal ω₂ e *
                  ((h₁ (tgt e))⁻¹ * h₂ (tgt e))⁻¹ * (linkVal ω₁ e)⁻¹) : ℝ) : ℂ) ∂μV) ∂μV := by
    have hpull1 : ∀ (α : E_sp → SpinIdx M) (h₁ : V_sp → SUN 2),
        (((∏ e : E_sp, spinWeight (a_step e) (α e)) : ℝ) : ℂ) *
          ((∫ h₂ : V_sp → SUN 2,
            (∏ e : E_sp, spinEntry (α e) (h₂ (src e) * linkVal ω₂ e * (h₂ (tgt e))⁻¹)) ∂μV) *
            star (∏ e : E_sp, spinEntry (α e) (h₁ (src e) * linkVal ω₁ e * (h₁ (tgt e))⁻¹))) =
        ∫ h₂ : V_sp → SUN 2,
          (((∏ e : E_sp, spinWeight (a_step e) (α e)) : ℝ) : ℂ) *
            ((∏ e : E_sp, spinEntry (α e) (h₂ (src e) * linkVal ω₂ e * (h₂ (tgt e))⁻¹)) *
              star (∏ e : E_sp, spinEntry (α e) (h₁ (src e) * linkVal ω₁ e * (h₁ (tgt e))⁻¹))) ∂μV := by
      intro α h₁
      rw [← mul_assoc, mul_comm (((∏ e : E_sp, spinWeight (a_step e) (α e)) : ℝ) : ℂ),
        mul_assoc, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun h₂ => ?_)
      dsimp only
      ring
    have hpull : ∀ α : E_sp → SpinIdx M,
        (((∏ e : E_sp, spinWeight (a_step e) (α e)) : ℝ) : ℂ) * (ψ α ω₂ * star (ψ α ω₁)) =
        ∫ h₁ : V_sp → SUN 2,
          (∫ h₂ : V_sp → SUN 2,
            (((∏ e : E_sp, spinWeight (a_step e) (α e)) : ℝ) : ℂ) *
              ((∏ e : E_sp, spinEntry (α e) (h₂ (src e) * linkVal ω₂ e * (h₂ (tgt e))⁻¹)) *
                star (∏ e : E_sp, spinEntry (α e) (h₁ (src e) * linkVal ω₁ e * (h₁ (tgt e))⁻¹))) ∂μV) ∂μV := by
      intro α
      dsimp only [ψ]
      rw [hstar_intV, ← mul_assoc, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun h₁ => ?_)
      dsimp only
      rw [mul_assoc]
      exact hpull1 α h₁
    simp_rw [hpull]
    have hint_outer : ∀ α : E_sp → SpinIdx M,
        Integrable (fun h₁ : V_sp → SUN 2 =>
          ∫ h₂ : V_sp → SUN 2,
            (((∏ e : E_sp, spinWeight (a_step e) (α e)) : ℝ) : ℂ) *
              ((∏ e : E_sp, spinEntry (α e) (h₂ (src e) * linkVal ω₂ e * (h₂ (tgt e))⁻¹)) *
                star (∏ e : E_sp, spinEntry (α e) (h₁ (src e) * linkVal ω₁ e * (h₁ (tgt e))⁻¹))) ∂μV) μV := by
      intro α
      have hc : Continuous (fun h₁ : V_sp → SUN 2 =>
          (((∏ e : E_sp, spinWeight (a_step e) (α e)) : ℝ) : ℂ) *
            ((∫ h₂ : V_sp → SUN 2,
              (∏ e : E_sp, spinEntry (α e) (h₂ (src e) * linkVal ω₂ e * (h₂ (tgt e))⁻¹)) ∂μV) *
              star (∏ e : E_sp, spinEntry (α e) (h₁ (src e) * linkVal ω₁ e * (h₁ (tgt e))⁻¹)))) :=
        continuous_const.mul (continuous_const.mul (hcont_entry α ω₁).star)
      refine (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).congr ?_
      refine Eventually.of_forall fun h₁ => ?_
      dsimp only
      exact hpull1 α h₁
    rw [← integral_finsetSum _ fun α _ => hint_outer α]
    refine integral_congr_ae (Eventually.of_forall fun h₁ => ?_)
    dsimp only
    have hint_inner : ∀ α : E_sp → SpinIdx M,
        Integrable (fun h₂ : V_sp → SUN 2 =>
          (((∏ e : E_sp, spinWeight (a_step e) (α e)) : ℝ) : ℂ) *
            ((∏ e : E_sp, spinEntry (α e) (h₂ (src e) * linkVal ω₂ e * (h₂ (tgt e))⁻¹)) *
              star (∏ e : E_sp, spinEntry (α e) (h₁ (src e) * linkVal ω₁ e * (h₁ (tgt e))⁻¹)))) μV := by
      intro α
      exact (continuous_const.mul ((hcont_entry α ω₂).mul continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_finsetSum _ fun α _ => hint_inner α]
    refine integral_congr_ae (Eventually.of_forall fun h₂ => ?_)
    dsimp only
    let F_e (e : E_sp) (s : SpinIdx M) : ℂ :=
      ((spinWeight (a_step e) s : ℝ) : ℂ) *
        (spinEntry s (h₂ (src e) * linkVal ω₂ e * (h₂ (tgt e))⁻¹) *
          star (spinEntry s (h₁ (src e) * linkVal ω₁ e * (h₁ (tgt e))⁻¹)))
    have hprod_eq : ∀ α : E_sp → SpinIdx M,
        (((∏ e : E_sp, spinWeight (a_step e) (α e)) : ℝ) : ℂ) *
          ((∏ e : E_sp, spinEntry (α e) (h₂ (src e) * linkVal ω₂ e * (h₂ (tgt e))⁻¹)) *
            star (∏ e : E_sp, spinEntry (α e) (h₁ (src e) * linkVal ω₁ e * (h₁ (tgt e))⁻¹))) =
        ∏ e : E_sp, F_e e (α e) := by
      intro α
      dsimp only [F_e]
      rw [Complex.ofReal_prod, star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hprod_eq]
    rw [← Fintype.prod_sum (f := F_e)]
    dsimp only [F_e]
    simp_rw [sum_spinWeight_mul_entries]
    rw [← Complex.ofReal_prod]
    refine congrArg Complex.ofReal ?_
    refine Finset.prod_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [spinCharacter_gauge_pair]
  rw [hrhs]
  -- By left-Haar invariance `h₂ ↦ h₁ * h₂` on `μV`, the inner integral is independent of `h₁`.
  have hshift : ∀ h₁ : V_sp → SUN 2,
      (∫ h₂ : V_sp → SUN 2,
        ((∏ e : E_sp, ∑ m : Fin (M + 1),
          (((m.1 + 1 : ℕ) : ℝ) * a_step e m.1) *
            spinCharacter m.1
              (((h₁ (src e))⁻¹ * h₂ (src e)) * linkVal ω₂ e *
                ((h₁ (tgt e))⁻¹ * h₂ (tgt e))⁻¹ * (linkVal ω₁ e)⁻¹) : ℝ) : ℂ) ∂μV) =
      ((∫ hv : V_sp → SUN 2,
        (∏ e : E_sp, ∑ m : Fin (M + 1),
          (((m.1 + 1 : ℕ) : ℝ) * a_step e m.1) *
            spinCharacter m.1 (hv (src e) * linkVal ω₂ e * (hv (tgt e))⁻¹ * (linkVal ω₁ e)⁻¹)) ∂μV : ℝ) : ℂ) := by
    intro h₁
    let mulHEquiv : (V_sp → SUN 2) ≃ᵐ (V_sp → SUN 2) :=
      MeasurableEquiv.piCongrRight (fun v => MeasurableEquiv.mulLeft (h₁ v))
    have hmulH_apply : ∀ (hv : V_sp → SUN 2) (v : V_sp), mulHEquiv hv v = h₁ v * hv v :=
      fun _ _ => rfl
    have hmp : MeasurePreserving mulHEquiv μV μV :=
      MeasureTheory.measurePreserving_pi _ _ fun v => measurePreserving_mul_left (sunHaar 2) (h₁ v)
    rw [← hmp.integral_comp' (fun h₂ : V_sp → SUN 2 =>
      ((∏ e : E_sp, ∑ m : Fin (M + 1),
        (((m.1 + 1 : ℕ) : ℝ) * a_step e m.1) *
          spinCharacter m.1
            (((h₁ (src e))⁻¹ * h₂ (src e)) * linkVal ω₂ e *
              ((h₁ (tgt e))⁻¹ * h₂ (tgt e))⁻¹ * (linkVal ω₁ e)⁻¹) : ℝ) : ℂ))]
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun hv => ?_)
    dsimp only
    refine congrArg Complex.ofReal ?_
    refine Finset.prod_congr rfl fun e _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hmulH_apply hv (src e), hmulH_apply hv (tgt e),
      inv_mul_cancel_left, inv_mul_cancel_left]
  simp_rw [hshift]
  rw [integral_const]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private theorem gram_matrix_posSemidef (μ_Ω : Measure Ω) [IsProbabilityMeasure μ_Ω]
    {W_sp : Ω → ℝ} (hW_cont : Continuous W_sp) (hW_nn : ∀ ω, 0 ≤ W_sp ω)
    {ℐ : Type*} [Fintype ℐ] [DecidableEq ℐ]
    (ψ : ℐ → Ω → ℂ) (hψ : ∀ i, Continuous (ψ i)) :
    (Matrix.of (fun i j : ℐ =>
      ∫ ω : Ω, ((W_sp ω : ℝ) : ℂ) * (star (ψ i ω) * ψ j ω) ∂μ_Ω)).PosSemidef := by
  let G : Matrix ℐ ℐ ℂ := Matrix.of (fun i j : ℐ =>
    ∫ ω : Ω, ((W_sp ω : ℝ) : ℂ) * (star (ψ i ω) * ψ j ω) ∂μ_Ω)
  have hstar_intΩ : ∀ f : Ω → ℂ,
      star (∫ ω : Ω, f ω ∂μ_Ω) = ∫ ω : Ω, star (f ω) ∂μ_Ω := fun f => by
    simpa only [Complex.star_def] using (integral_conj (μ := μ_Ω) (f := f)).symm
  have hG_herm : G.IsHermitian := by
    ext i j
    simp only [G, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [hstar_intΩ]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    have hstar_real : star ((W_sp ω : ℝ) : ℂ) = ((W_sp ω : ℝ) : ℂ) := by simp
    rw [star_mul, hstar_real, star_mul, star_star]
    ring
  refine posSemidef_of_hermitian_dotProduct hG_herm fun v => ?_
  rw [RCLike.nonneg_iff]
  have hexpand : star v ⬝ᵥ (G *ᵥ v) =
      ∫ ω : Ω, ((W_sp ω : ℝ) : ℂ) *
        ((∑ i : ℐ, star (v i) * star (ψ i ω)) * (∑ j : ℐ, v j * ψ j ω)) ∂μ_Ω := by
    simp only [G, Matrix.mulVec, dotProduct, Pi.star_apply, Matrix.of_apply]
    have h1 : ∀ i : ℐ,
        star (v i) * (∑ j : ℐ, (∫ ω : Ω, ((W_sp ω : ℝ) : ℂ) * (star (ψ i ω) * ψ j ω) ∂μ_Ω) * v j) =
        ∫ ω : Ω, ((W_sp ω : ℝ) : ℂ) * (star (v i) * star (ψ i ω) * (∑ j : ℐ, v j * ψ j ω)) ∂μ_Ω := by
      intro i
      have h2 : ∀ j : ℐ,
          (∫ ω : Ω, ((W_sp ω : ℝ) : ℂ) * (star (ψ i ω) * ψ j ω) ∂μ_Ω) * v j =
          ∫ ω : Ω, ((W_sp ω : ℝ) : ℂ) * (star (ψ i ω) * (v j * ψ j ω)) ∂μ_Ω := by
        intro j
        rw [← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only; ring
      simp_rw [h2]
      rw [← integral_finsetSum]
      · rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring
      · intro j _
        exact (Complex.continuous_ofReal.comp hW_cont |>.mul
          ((hψ i).star.mul (continuous_const.mul (hψ j)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simp_rw [h1]
    rw [← integral_finsetSum]
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only
      rw [Finset.sum_mul, Finset.mul_sum]
    · intro i _
      exact (Complex.continuous_ofReal.comp hW_cont |>.mul
        ((continuous_const.mul (hψ i).star).mul
          (continuous_finsetSum _ fun j _ => continuous_const.mul (hψ j)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hreal : star v ⬝ᵥ (G *ᵥ v) =
      ((∫ ω : Ω, W_sp ω * Complex.normSq (∑ j : ℐ, v j * ψ j ω) ∂μ_Ω : ℝ) : ℂ) := by
    rw [hexpand, ← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    dsimp only
    have hconj : (∑ i : ℐ, star (v i) * star (ψ i ω)) = star (∑ j : ℐ, v j * ψ j ω) := by
      simp only [star_sum, star_mul, mul_comm]
    rw [hconj, mul_comm (star _) _, complex_mul_star]
    push_cast; ring
  rw [hreal]
  exact ⟨by simpa using integral_nonneg fun ω => mul_nonneg (hW_nn ω) (Complex.normSq_nonneg _),
    by simp⟩

omit [DecidableEq V_sp] in
/-- Exact matrix-trace formula for the `M`-truncated `(k + 1)`-step cyclic cylinder integral. -/
private theorem cyclic_trunc_cylinder_eq_trace
    (μ_Ω : Measure Ω) [IsProbabilityMeasure μ_Ω]
    {W_sp : Ω → ℝ} (hW_cont : Continuous W_sp)
    (src tgt : E_sp → V_sp) {linkVal : Ω → E_sp → SUN 2}
    (hlink : ∀ e, Continuous (fun ω => linkVal ω e))
    (k M : ℕ) (a : ℕ → ℝ) (a₀ : E_sp → ℕ → ℝ) :
    let μV : Measure (V_sp → SUN 2) := Measure.pi (fun _ => sunHaar 2)
    let μ_ωT : Measure (Fin (k + 1) → Ω) := Measure.pi (fun _ => μ_Ω)
    let μ_hT : Measure (Fin (k + 1) → V_sp → SUN 2) := Measure.pi (fun _ => μV)
    let ℐ := E_sp → SpinIdx M
    let ψ (α : ℐ) (ω : Ω) : ℂ :=
      ∫ hv : V_sp → SUN 2,
        (∏ e : E_sp, spinEntry (α e) (hv (src e) * linkVal ω e * (hv (tgt e))⁻¹)) ∂μV
    let G : Matrix ℐ ℐ ℂ := Matrix.of (fun i j : ℐ =>
      ∫ ω : Ω, ((W_sp ω : ℝ) : ℂ) * (star (ψ i ω) * ψ j ω) ∂μ_Ω)
    let c (α : ℐ) : ℝ := ∏ e : E_sp, spinWeight a (α e)
    let c₀ (α : ℐ) : ℝ := ∏ e : E_sp, spinWeight (a₀ e) (α e)
    let stepCoeff (t : Fin (k + 1)) : E_sp → ℕ → ℝ :=
      if t = 0 then a₀ else fun _ => a
    ((∫ ω : Fin (k + 1) → Ω,
        (∫ h : Fin (k + 1) → V_sp → SUN 2,
          (∏ t : Fin (k + 1), W_sp (ω t) *
            ∏ e : E_sp, ∑ m : Fin (M + 1),
              (((m.1 + 1 : ℕ) : ℝ) * stepCoeff t e m.1) *
                spinCharacter m.1 (cylHolonomy src tgt linkVal ω h t e)) ∂μ_hT) ∂μ_ωT : ℝ) : ℂ) =
      (Matrix.diagonal (fun i => (c₀ i : ℂ)) * G *
        (Matrix.diagonal (fun i => (c i : ℂ)) * G) ^ k).trace := by
  intro μV μ_ωT μ_hT ℐ ψ G c c₀ stepCoeff
  have : IsProbabilityMeasure μV := by dsimp only [μV]; infer_instance
  have hψ_cont : ∀ α : ℐ, Continuous (ψ α) := by
    intro α
    dsimp only [ψ]
    have hjoint : Continuous (fun p : Ω × (V_sp → SUN 2) =>
        ∏ e : E_sp, spinEntry (α e) (p.2 (src e) * linkVal p.1 e * (p.2 (tgt e))⁻¹)) := by
      refine continuous_finsetProd _ fun e _ => (continuous_spinEntry (α e)).comp ?_
      have hv_tgt : Continuous (fun p : Ω × (V_sp → SUN 2) => p.2 (tgt e)) :=
        (continuous_apply (tgt e)).comp continuous_snd
      exact (((continuous_apply (src e)).comp continuous_snd).mul
        ((hlink e).comp continuous_fst)).mul hv_tgt.inv
    simpa only [Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := μV) (s := Set.univ) hjoint isCompact_univ)
  have hinner_h : ∀ ω : Fin (k + 1) → Ω,
      ((∫ h : Fin (k + 1) → V_sp → SUN 2,
        (∏ t : Fin (k + 1), W_sp (ω t) *
          ∏ e : E_sp, ∑ m : Fin (M + 1),
            (((m.1 + 1 : ℕ) : ℝ) * stepCoeff t e m.1) *
              spinCharacter m.1 (cylHolonomy src tgt linkVal ω h t e)) ∂μ_hT : ℝ) : ℂ) =
      (∏ t : Fin (k + 1), ((W_sp (ω t) : ℝ) : ℂ)) *
        ∑ α : Fin (k + 1) → ℐ,
          (∏ t : Fin (k + 1),
            (((∏ e : E_sp, spinWeight (stepCoeff t e) (α t e)) : ℝ) : ℂ) *
              (ψ (α t) (ω (finCycSucc t)) * star (ψ (α t) (ω t)))) := by
    intro ω
    rw [← integral_complex_ofReal]
    let F_h (t : Fin (k + 1)) (hv : V_sp → SUN 2) : ℂ :=
      ((W_sp (ω t) : ℝ) : ℂ) *
        ((∏ e : E_sp, ∑ m : Fin (M + 1),
          (((m.1 + 1 : ℕ) : ℝ) * stepCoeff t e m.1) *
            spinCharacter m.1 (hv (src e) * linkVal (ω (finCycSucc t)) e *
              (hv (tgt e))⁻¹ * (linkVal (ω t) e)⁻¹) : ℝ) : ℂ)
    have hrewrite :
        (fun h : Fin (k + 1) → V_sp → SUN 2 =>
          ((∏ t : Fin (k + 1), W_sp (ω t) *
            ∏ e : E_sp, ∑ m : Fin (M + 1),
              (((m.1 + 1 : ℕ) : ℝ) * stepCoeff t e m.1) *
                spinCharacter m.1 (cylHolonomy src tgt linkVal ω h t e) : ℝ) : ℂ)) =
        (fun h : Fin (k + 1) → V_sp → SUN 2 => ∏ t : Fin (k + 1), F_h t (h t)) := by
      funext h
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [Complex.ofReal_mul]
      rfl
    dsimp only [μ_hT]
    rw [hrewrite, integral_fintype_prod_eq_prod (f := F_h)]
    have hfactor : ∀ t : Fin (k + 1),
        (∫ hv : V_sp → SUN 2, F_h t hv ∂μV) =
        ((W_sp (ω t) : ℝ) : ℂ) *
          ∑ β : ℐ,
            (((∏ e : E_sp, spinWeight (stepCoeff t e) (β e)) : ℝ) : ℂ) *
              (ψ β (ω (finCycSucc t)) * star (ψ β (ω t))) := by
      intro t
      dsimp only [F_h]
      rw [integral_const_mul, integral_complex_ofReal]
      congr 1
      exact step_trunc_integral_eq_sum src tgt linkVal M (stepCoeff t) (ω t) (ω (finCycSucc t))
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Fintype.prod_sum]
  rw [← integral_complex_ofReal]
  have hint_eq :
      (∫ ω : Fin (k + 1) → Ω,
        ((∫ h : Fin (k + 1) → V_sp → SUN 2,
          (∏ t : Fin (k + 1), W_sp (ω t) *
            ∏ e : E_sp, ∑ m : Fin (M + 1),
              (((m.1 + 1 : ℕ) : ℝ) * stepCoeff t e m.1) *
                spinCharacter m.1 (cylHolonomy src tgt linkVal ω h t e)) ∂μ_hT : ℝ) : ℂ) ∂μ_ωT) =
      ∑ α : Fin (k + 1) → ℐ,
        (∏ t : Fin (k + 1), (((∏ e : E_sp, spinWeight (stepCoeff t e) (α t e)) : ℝ) : ℂ)) *
          (∫ ω : Fin (k + 1) → Ω,
            (∏ s : Fin (k + 1),
              ((W_sp (ω s) : ℝ) : ℂ) * (star (ψ (α s) (ω s)) * ψ (α (finCycPred s)) (ω s))) ∂μ_ωT) := by
    simp_rw [hinner_h, Finset.mul_sum]
    have hint_α : ∀ α : Fin (k + 1) → ℐ,
        Integrable (fun ω : Fin (k + 1) → Ω =>
          (∏ t : Fin (k + 1), ((W_sp (ω t) : ℝ) : ℂ)) *
            ∏ t : Fin (k + 1),
              (((∏ e : E_sp, spinWeight (stepCoeff t e) (α t e)) : ℝ) : ℂ) *
                (ψ (α t) (ω (finCycSucc t)) * star (ψ (α t) (ω t)))) μ_ωT := by
      intro α
      have hc : Continuous (fun ω : Fin (k + 1) → Ω =>
          (∏ t : Fin (k + 1), ((W_sp (ω t) : ℝ) : ℂ)) *
            ∏ t : Fin (k + 1),
              (((∏ e : E_sp, spinWeight (stepCoeff t e) (α t e)) : ℝ) : ℂ) *
                (ψ (α t) (ω (finCycSucc t)) * star (ψ (α t) (ω t)))) := by
        refine (continuous_finsetProd _ fun t _ =>
          Complex.continuous_ofReal.comp (hW_cont.comp (continuous_apply t))).mul ?_
        refine continuous_finsetProd _ fun t _ => continuous_const.mul ?_
        exact ((hψ_cont (α t)).comp (continuous_apply (finCycSucc t))).mul
          (((hψ_cont (α t)).comp (continuous_apply t)).star)
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun α _ => hint_α α]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hreord : ∀ ω : Fin (k + 1) → Ω,
        (∏ t : Fin (k + 1), ((W_sp (ω t) : ℝ) : ℂ)) *
          (∏ t : Fin (k + 1),
            (((∏ e : E_sp, spinWeight (stepCoeff t e) (α t e)) : ℝ) : ℂ) *
              (ψ (α t) (ω (finCycSucc t)) * star (ψ (α t) (ω t)))) =
        (∏ t : Fin (k + 1), (((∏ e : E_sp, spinWeight (stepCoeff t e) (α t e)) : ℝ) : ℂ)) *
          (∏ s : Fin (k + 1),
            ((W_sp (ω s) : ℝ) : ℂ) * (star (ψ (α s) (ω s)) * ψ (α (finCycPred s)) (ω s))) := by
      intro ω
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      have hshift_ψ :
          (∏ t : Fin (k + 1), ψ (α t) (ω (finCycSucc t))) =
            ∏ s : Fin (k + 1), ψ (α (finCycPred s)) (ω s) := by
        refine Fintype.prod_equiv (finCycEquiv k) _ _ fun t => ?_
        change ψ (α t) (ω (finCycSucc t)) = ψ (α (finCycPred (finCycSucc t))) (ω (finCycSucc t))
        rw [finCycPred_succ]
      rw [hshift_ψ]
      simp only [Finset.prod_mul_distrib]
      ring
    simp_rw [hreord, integral_const_mul]
  rw [hint_eq]
  have hprod_ω : ∀ α : Fin (k + 1) → ℐ,
      (∫ ω : Fin (k + 1) → Ω,
        (∏ s : Fin (k + 1),
          ((W_sp (ω s) : ℝ) : ℂ) * (star (ψ (α s) (ω s)) * ψ (α (finCycPred s)) (ω s))) ∂μ_ωT) =
      ∏ s : Fin (k + 1),
        ∫ ω₀ : Ω, ((W_sp ω₀ : ℝ) : ℂ) * (star (ψ (α s) ω₀) * ψ (α (finCycPred s)) ω₀) ∂μ_Ω := by
    intro α
    let F_ω (s : Fin (k + 1)) (ω₀ : Ω) : ℂ :=
      ((W_sp ω₀ : ℝ) : ℂ) * (star (ψ (α s) ω₀) * ψ (α (finCycPred s)) ω₀)
    dsimp only [μ_ωT]
    exact integral_fintype_prod_eq_prod (f := F_ω)
  simp_rw [hprod_ω]
  rw [← fin_cyclic_sum_eq_matrix_trace G c c₀ k]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hc_split :
      (∏ t : Fin (k + 1), (((∏ e : E_sp, spinWeight (stepCoeff t e) (α t e)) : ℝ) : ℂ)) =
        ((c₀ (α 0) : ℝ) : ℂ) * ∏ m : Fin k, ((c (α m.succ) : ℝ) : ℂ) := by
    rw [Fin.prod_univ_succ]
    refine congrArg₂ (· * ·) ?_ ?_
    · dsimp only [stepCoeff, c₀]; simp only [↓reduceIte]
    · refine Finset.prod_congr rfl fun m _ => ?_
      have hne : m.succ ≠ 0 := Fin.succ_ne_zero m
      dsimp only [stepCoeff, c]
      simp only [hne, ↓reduceIte]
  have hG_split :
      (∏ s : Fin (k + 1),
        ∫ ω : Ω, ((W_sp ω : ℝ) : ℂ) * (star (ψ (α s) ω) * ψ (α (finCycPred s)) ω) ∂μ_Ω) =
      G (α 0) (α (Fin.last k)) * ∏ m : Fin k, G (α m.succ) (α m.castSucc) := by
    rw [Fin.prod_univ_succ]
    rfl
  rw [hc_split, hG_split]


/-! ## Section 1C: Non-Truncated Cyclic Cylinder Limits and 4D Bessel / Action Consequences -/

/-- Positivity of the spin-zero `SU(2)` Wilson character coefficient for all `β ≥ 0`. -/
theorem wilsonCharacterCoeff_zero_pos {β : ℝ} (hβ : 0 ≤ β) :
    0 < wilsonCharacterCoeff 0 β := by
  rcases eq_or_lt_of_le hβ with rfl | hb
  · have h0 : wilsonCharacterCoeff 0 0 = 1 := by
      unfold wilsonCharacterCoeff wilsonPlaquetteKernel
      simp only [neg_zero, zero_mul, Real.exp_zero, spinCharacter_zero, mul_one,
        integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul]
    linarith
  · exact wilsonCharacterCoeff_pos 0 hb

theorem wilsonNormalizedKernelContinuous_nonneg {β : ℝ} (hβ : 0 ≤ β) (U : SUN 2) :
    0 ≤ wilsonNormalizedKernelContinuous β U := by
  change 0 ≤ (wilsonCharacterCoeff 0 β)⁻¹ * wilsonPlaquetteKernel β U
  exact mul_nonneg (inv_nonneg.mpr (wilsonCharacterCoeff_zero_pos hβ).le) (Real.exp_pos _).le

private def truncCharContinuous (a : ℕ → ℝ) (M : ℕ) : C(SUN 2, ℝ) :=
  ∑ m ∈ Finset.range (M + 1),
    ⟨fun U => (((m + 1 : ℕ) : ℝ) * a m) * spinCharacter m U,
      continuous_const.mul ((Polynomial.Chebyshev.U ℝ (m : ℤ)).continuous.comp continuous_halfTrace)⟩

private theorem truncCharContinuous_apply (a : ℕ → ℝ) (M : ℕ) (U : SUN 2) :
    truncCharContinuous a M U =
      ∑ m : Fin (M + 1), (((m.1 + 1 : ℕ) : ℝ) * a m.1) * spinCharacter m.1 U := by
  unfold truncCharContinuous
  rw [ContinuousMap.coe_sum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
  rfl

private theorem tendsto_truncCharContinuous_normKernel {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (truncCharContinuous (fun m => wilsonNormalizedCoeff m β)) atTop
      (𝓝 (wilsonNormalizedKernelContinuous β)) := by
  have hu := (hasSum_wilsonNormalizedCharacterExpansion_uniform hβ).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  refine hu.congr fun M => ?_
  ext U
  simp [truncCharContinuous, wilsonNormalizedCharacterTermContinuous]

private theorem tendsto_integral_of_tendsto_continuousMap {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν]
    {Φ : ℕ → C(X, ℝ)} {Φ₀ : C(X, ℝ)} (hΦ : Tendsto Φ atTop (𝓝 Φ₀)) :
    Tendsto (fun M => ∫ x : X, Φ M x ∂ν) atTop (𝓝 (∫ x : X, Φ₀ x ∂ν)) := by
  rw [Metric.tendsto_atTop] at hΦ ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hΦ ε hε
  refine ⟨N, fun M hM => ?_⟩
  have hnorm : ‖Φ M - Φ₀‖ < ε := by simpa [dist_eq_norm] using hN M hM
  have hint_M : Integrable (fun x => Φ M x) ν :=
    (Φ M).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_0 : Integrable (fun x => Φ₀ x) ν :=
    Φ₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [Real.dist_eq, ← integral_sub hint_M hint_0]
  calc
    |∫ x : X, (Φ M x - Φ₀ x) ∂ν|
        ≤ ∫ x : X, |Φ M x - Φ₀ x| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _ : X, ‖Φ M - Φ₀‖ ∂ν := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x => ?_)
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (Φ M - Φ₀) x
    _ = ‖Φ M - Φ₀‖ := by
          rw [integral_const]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    _ < ε := hnorm

private def cylHolonomyContinuous {k : ℕ} (src tgt : E_sp → V_sp)
    {linkVal : Ω → E_sp → SUN 2} (hlink : ∀ e, Continuous (fun ω => linkVal ω e))
    (t : Fin (k + 1)) (e : E_sp) :
    C((Fin (k + 1) → Ω) × (Fin (k + 1) → V_sp → SUN 2), SUN 2) := by
  refine ⟨fun p => cylHolonomy src tgt linkVal p.1 p.2 t e, ?_⟩
  unfold cylHolonomy
  have hh_src : Continuous (fun p : (Fin (k + 1) → Ω) × (Fin (k + 1) → V_sp → SUN 2) =>
      p.2 t (src e)) :=
    (continuous_apply (src e)).comp ((continuous_apply t).comp continuous_snd)
  have hh_tgt0 : Continuous (fun p : (Fin (k + 1) → Ω) × (Fin (k + 1) → V_sp → SUN 2) =>
      p.2 t (tgt e)) :=
    (continuous_apply (tgt e)).comp ((continuous_apply t).comp continuous_snd)
  have hu2 : Continuous (fun p : (Fin (k + 1) → Ω) × (Fin (k + 1) → V_sp → SUN 2) =>
      linkVal (p.1 (finCycSucc t)) e) :=
    (hlink e).comp ((continuous_apply (finCycSucc t)).comp continuous_fst)
  have hu10 : Continuous (fun p : (Fin (k + 1) → Ω) × (Fin (k + 1) → V_sp → SUN 2) =>
      linkVal (p.1 t) e) :=
    (hlink e).comp ((continuous_apply t).comp continuous_fst)
  exact ((hh_src.mul hu2).mul hh_tgt0.inv).mul hu10.inv

private theorem tendsto_comp_continuousMap {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (g : C(P, SUN 2)) {F : ℕ → C(SUN 2, ℝ)} {F₀ : C(SUN 2, ℝ)}
    (hF : Tendsto F atTop (𝓝 F₀)) :
    Tendsto (fun M => (F M).comp g) atTop (𝓝 (F₀.comp g)) := by
  rw [Metric.tendsto_atTop] at hF ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hF ε hε
  refine ⟨N, fun M hM => ?_⟩
  have hnorm : ‖F M - F₀‖ < ε := by simpa [dist_eq_norm] using hN M hM
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ hnorm
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun p => ?_
  exact ContinuousMap.norm_coe_le_norm (F M - F₀) (g p)

omit [DecidableEq V_sp] in
/-- **Non-Truncated `SU(2)` Cyclic Cylinder Partition Lower Bound**:
On any compact spatial slice `(Ω, μ_Ω)` with nonnegative continuous spatial weight `W_sp` satisfying
`0 ≤ c_sp ≤ ∫ W_sp ∂μ_Ω`, the `(k + 1)`-step periodic `SU(2)` Wilson cylinder integral is bounded
below by `c_sp ^ (k + 1)`. Iterating from `c_sp = 1` yields `Z_norm ≥ 1` on every `d`-dimensional
periodic `SU(2)` Wilson cylinder tower. -/
theorem su2_cyclic_cylinder_norm_ge_pow
    (μ_Ω : Measure Ω) [IsProbabilityMeasure μ_Ω]
    {W_sp : Ω → ℝ} (hW_cont : Continuous W_sp) (hW_nn : ∀ ω, 0 ≤ W_sp ω)
    {c_sp : ℝ} (hc_nn : 0 ≤ c_sp) (hc_le : c_sp ≤ ∫ ω : Ω, W_sp ω ∂μ_Ω)
    (src tgt : E_sp → V_sp) {linkVal : Ω → E_sp → SUN 2}
    (hlink : ∀ e, Continuous (fun ω => linkVal ω e))
    (k : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    let μV : Measure (V_sp → SUN 2) := Measure.pi (fun _ => sunHaar 2)
    let μ_ωT : Measure (Fin (k + 1) → Ω) := Measure.pi (fun _ => μ_Ω)
    let μ_hT : Measure (Fin (k + 1) → V_sp → SUN 2) := Measure.pi (fun _ => μV)
    c_sp ^ (k + 1) ≤
      ∫ ω : Fin (k + 1) → Ω,
        (∫ h : Fin (k + 1) → V_sp → SUN 2,
          (∏ t : Fin (k + 1), W_sp (ω t) *
            ∏ e : E_sp, wilsonNormalizedKernelContinuous β
              (cylHolonomy src tgt linkVal ω h t e)) ∂μ_hT) ∂μ_ωT := by
  intro μV μ_ωT μ_hT
  have : IsProbabilityMeasure μV := by dsimp only [μV]; infer_instance
  have : IsProbabilityMeasure μ_ωT := by dsimp only [μ_ωT]; infer_instance
  have : IsProbabilityMeasure μ_hT := by dsimp only [μ_hT]; infer_instance
  let P := (Fin (k + 1) → Ω) × (Fin (k + 1) → V_sp → SUN 2)
  let a (m : ℕ) : ℝ := wilsonNormalizedCoeff m β
  have ha_nn : ∀ m, 0 ≤ a m := fun m => by
    dsimp only [a]
    rw [wilsonNormalizedCoeff_eq_normalizedRatio m hβ]
    exact normalizedRatio_nonneg m hβ
  have ha0 : a 0 = 1 := wilsonNormalizedCoeff_spin_zero hβ
  have htrunc_ge : ∀ M : ℕ,
      c_sp ^ (k + 1) ≤
        ∫ p : P,
          (∏ t : Fin (k + 1), W_sp (p.1 t) *
            ∏ e : E_sp, truncCharContinuous a M
              (cylHolonomy src tgt linkVal p.1 p.2 t e)) ∂(μ_ωT.prod μ_hT) := by
    intro M
    let ℐ := E_sp → SpinIdx M
    let ψ (α : ℐ) (ω : Ω) : ℂ :=
      ∫ hv : V_sp → SUN 2,
        (∏ e : E_sp, spinEntry (α e) (hv (src e) * linkVal ω e * (hv (tgt e))⁻¹)) ∂μV
    have hψ_cont : ∀ α : ℐ, Continuous (ψ α) := by
      intro α
      have hjoint : Continuous (fun q : Ω × (V_sp → SUN 2) =>
          ∏ e : E_sp, spinEntry (α e) (q.2 (src e) * linkVal q.1 e * (q.2 (tgt e))⁻¹)) := by
        refine continuous_finsetProd _ fun e _ => (continuous_spinEntry (α e)).comp ?_
        have hv_tgt : Continuous (fun q : Ω × (V_sp → SUN 2) => q.2 (tgt e)) :=
          (continuous_apply (tgt e)).comp continuous_snd
        exact (((continuous_apply (src e)).comp continuous_snd).mul
          ((hlink e).comp continuous_fst)).mul hv_tgt.inv
      simpa only [Measure.restrict_univ] using
        (continuous_parametric_integral_of_continuous (μ := μV) (s := Set.univ) hjoint isCompact_univ)
    let G : Matrix ℐ ℐ ℂ := Matrix.of (fun i j : ℐ =>
      ∫ ω : Ω, ((W_sp ω : ℝ) : ℂ) * (star (ψ i ω) * ψ j ω) ∂μ_Ω)
    have hG_psd : G.PosSemidef := gram_matrix_posSemidef μ_Ω hW_cont hW_nn ψ hψ_cont
    let c (α : ℐ) : ℝ := ∏ e : E_sp, spinWeight a (α e)
    have hc_wt_nn : ∀ α : ℐ, 0 ≤ c α := fun α =>
      Finset.prod_nonneg fun e _ => mul_nonneg (by positivity) (ha_nn (α e).1.1)
    let Dc : Matrix ℐ ℐ ℂ := Matrix.diagonal (fun i => (c i : ℂ))
    let S : Matrix ℐ ℐ ℂ := Matrix.diagonal (fun i => ((Real.sqrt (c i) : ℝ) : ℂ))
    have hS_herm : Sᴴ = S := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [S]
      · simp [S, Matrix.diagonal, hij, Ne.symm hij]
    have hS_sq : S * S = Dc := by
      dsimp only [S, Dc]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      rw [← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (Real.mul_self_sqrt (hc_wt_nn i))
    let H : Matrix ℐ ℐ ℂ := Sᴴ * G * S
    have hH_psd : H.PosSemidef := posSemidef_conj hG_psd S
    have htr_eq : (Dc * G * (Dc * G) ^ k).trace = (H ^ (k + 1)).trace := by
      have hmid : ∀ r : ℕ, (Dc * G) ^ (r + 1) = S * (H ^ r) * (S * G) := by
        intro r
        induction r with
        | zero =>
          simp only [zero_add, pow_one, pow_zero, mul_one]
          rw [← Matrix.mul_assoc, hS_sq]
        | succ r ih =>
          rw [pow_succ, ih]
          simp only [H, hS_herm, ← hS_sq, Matrix.mul_assoc]
          rw [pow_succ]
          simp [Matrix.mul_assoc]
      have h1 : Dc * G * (Dc * G) ^ k = (Dc * G) ^ (k + 1) := (pow_succ' (Dc * G) k).symm
      rw [h1, hmid k, Matrix.trace_mul_comm]
      have h2 : (S * G) * (S * H ^ k) = H ^ (k + 1) := by
        rw [pow_succ']
        simp [H, hS_herm, Matrix.mul_assoc]
      simpa [Matrix.mul_assoc] using congrArg Matrix.trace h2
    let α₀ : ℐ := fun _ => spinIdxZero M
    have hc_zero : c α₀ = 1 := by
      dsimp only [c, α₀, spinWeight, spinIdxZero]
      simp [ha0]
    have hψ_zero : ∀ ω : Ω, ψ α₀ ω = 1 := by
      intro ω
      dsimp only [ψ, α₀]
      simp only [spinEntry_zero, Finset.prod_const_one, integral_const, Measure.real,
        measure_univ, ENNReal.toReal_one, one_smul]
    have hH_zero : (H α₀ α₀).re = ∫ ω : Ω, W_sp ω ∂μ_Ω := by
      have hentry : H α₀ α₀ = ((Real.sqrt (c α₀) : ℝ) : ℂ) * G α₀ α₀ * ((Real.sqrt (c α₀) : ℝ) : ℂ) := by
        dsimp only [H]
        rw [hS_herm]
        simp only [S, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
          mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hentry, hc_zero, Real.sqrt_one]
      simp only [Complex.ofReal_one, one_mul, mul_one, G, Matrix.of_apply, hψ_zero, star_one]
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have hpow_le := (re_entry_pow_le_re_trace_pow hH_psd α₀ (k + 1)).2
    rw [hH_zero] at hpow_le
    have hbase_le : c_sp ^ (k + 1) ≤ ((Dc * G * (Dc * G) ^ k).trace).re := by
      rw [htr_eq]
      exact (pow_le_pow_left₀ hc_nn hc_le (k + 1)).trans hpow_le
    have htrace := congrArg Complex.re (cyclic_trunc_cylinder_eq_trace μ_Ω hW_cont src tgt hlink
      k M a (fun _ => a))
    simp only [ite_self, Complex.ofReal_re] at htrace
    let ΦM : C(P, ℝ) :=
      ∏ t : Fin (k + 1),
        (⟨fun p : P => W_sp (p.1 t), hW_cont.comp ((continuous_apply t).comp continuous_fst)⟩ *
          ∏ e : E_sp, (truncCharContinuous a M).comp (cylHolonomyContinuous src tgt hlink t e))
    have hint : Integrable (fun p : P => ΦM p) (μ_ωT.prod μ_hT) :=
      ΦM.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfub :
        ∫ p : P,
          (∏ t : Fin (k + 1), W_sp (p.1 t) *
            ∏ e : E_sp, truncCharContinuous a M
              (cylHolonomy src tgt linkVal p.1 p.2 t e)) ∂(μ_ωT.prod μ_hT) =
        ∫ ω : Fin (k + 1) → Ω,
          (∫ h : Fin (k + 1) → V_sp → SUN 2,
            (∏ t : Fin (k + 1), W_sp (ω t) *
              ∏ e : E_sp, ∑ m : Fin (M + 1),
                (((m.1 + 1 : ℕ) : ℝ) * a m.1) *
                  spinCharacter m.1 (cylHolonomy src tgt linkVal ω h t e)) ∂μ_hT) ∂μ_ωT := by
      have h1 := MeasureTheory.integral_prod (fun p : P => ΦM p) hint
      simpa [ΦM, cylHolonomyContinuous, ContinuousMap.coe_prod, ContinuousMap.coe_mul,
        Finset.prod_apply, truncCharContinuous_apply] using h1
    rw [hfub, htrace]
    exact hbase_le
  let Φ (M : ℕ) : C(P, ℝ) :=
    ∏ t : Fin (k + 1),
      (⟨fun p : P => W_sp (p.1 t), hW_cont.comp ((continuous_apply t).comp continuous_fst)⟩ *
        ∏ e : E_sp, (truncCharContinuous a M).comp (cylHolonomyContinuous src tgt hlink t e))
  let Φ₀ : C(P, ℝ) :=
    ∏ t : Fin (k + 1),
      (⟨fun p : P => W_sp (p.1 t), hW_cont.comp ((continuous_apply t).comp continuous_fst)⟩ *
        ∏ e : E_sp, (wilsonNormalizedKernelContinuous β).comp (cylHolonomyContinuous src tgt hlink t e))
  have hΦ_tendsto : Tendsto Φ atTop (𝓝 Φ₀) := by
    refine tendsto_finsetProd _ fun t _ => tendsto_const_nhds.mul ?_
    refine tendsto_finsetProd _ fun e _ => ?_
    exact tendsto_comp_continuousMap (cylHolonomyContinuous src tgt hlink t e)
      (tendsto_truncCharContinuous_normKernel hβ)
  have hint_tendsto := tendsto_integral_of_tendsto_continuousMap (μ_ωT.prod μ_hT) hΦ_tendsto
  have hlim : c_sp ^ (k + 1) ≤ ∫ p : P, Φ₀ p ∂(μ_ωT.prod μ_hT) := by
    refine ge_of_tendsto hint_tendsto (Eventually.of_forall fun M => ?_)
    simpa [Φ, cylHolonomyContinuous, ContinuousMap.coe_prod, ContinuousMap.coe_mul,
      Finset.prod_apply] using htrunc_ge M
  have hfub0 :
      ∫ p : P, Φ₀ p ∂(μ_ωT.prod μ_hT) =
      ∫ ω : Fin (k + 1) → Ω,
        (∫ h : Fin (k + 1) → V_sp → SUN 2,
          (∏ t : Fin (k + 1), W_sp (ω t) *
            ∏ e : E_sp, wilsonNormalizedKernelContinuous β
              (cylHolonomy src tgt linkVal ω h t e)) ∂μ_hT) ∂μ_ωT := by
    have hint0 : Integrable (fun p : P => Φ₀ p) (μ_ωT.prod μ_hT) :=
      Φ₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 := MeasureTheory.integral_prod (fun p : P => Φ₀ p) hint0
    simpa [Φ₀, cylHolonomyContinuous, ContinuousMap.coe_prod, ContinuousMap.coe_mul,
      Finset.prod_apply] using h1
  rwa [← hfub0]

omit [DecidableEq V_sp] in
/-- **Non-Truncated Marked Single-Plaquette Increment Positivity on `SU(2)` Cyclic Cylinders**:
Raising the coupling from `β` to `β'` (`0 ≤ β ≤ β'`) on a single marked timelike plaquette
`(t = 0, e₀)` while keeping all other plaquettes at coupling `β` preserves nonnegativity of the
gauge-averaged cylinder expectation. -/
theorem su2_cyclic_cylinder_marked_increment_nonneg
    (μ_Ω : Measure Ω) [IsProbabilityMeasure μ_Ω]
    {W_sp : Ω → ℝ} (hW_cont : Continuous W_sp) (hW_nn : ∀ ω, 0 ≤ W_sp ω)
    (src tgt : E_sp → V_sp) {linkVal : Ω → E_sp → SUN 2}
    (hlink : ∀ e, Continuous (fun ω => linkVal ω e))
    (k : ℕ) (e₀ : E_sp) {β β' : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ β') :
    let μV : Measure (V_sp → SUN 2) := Measure.pi (fun _ => sunHaar 2)
    let μ_ωT : Measure (Fin (k + 1) → Ω) := Measure.pi (fun _ => μ_Ω)
    let μ_hT : Measure (Fin (k + 1) → V_sp → SUN 2) := Measure.pi (fun _ => μV)
    let K_step (t : Fin (k + 1)) (e : E_sp) : C(SUN 2, ℝ) :=
      if t = 0 ∧ e = e₀ then
        wilsonNormalizedKernelContinuous β' - wilsonNormalizedKernelContinuous β
      else
        wilsonNormalizedKernelContinuous β
    0 ≤ ∫ ω : Fin (k + 1) → Ω,
          (∫ h : Fin (k + 1) → V_sp → SUN 2,
            (∏ t : Fin (k + 1), W_sp (ω t) *
              ∏ e : E_sp, K_step t e (cylHolonomy src tgt linkVal ω h t e)) ∂μ_hT) ∂μ_ωT := by
  intro μV μ_ωT μ_hT K_step
  have : IsProbabilityMeasure μV := by dsimp only [μV]; infer_instance
  have : IsProbabilityMeasure μ_ωT := by dsimp only [μ_ωT]; infer_instance
  have : IsProbabilityMeasure μ_hT := by dsimp only [μ_hT]; infer_instance
  let P := (Fin (k + 1) → Ω) × (Fin (k + 1) → V_sp → SUN 2)
  let a (m : ℕ) : ℝ := wilsonNormalizedCoeff m β
  let a_diff (m : ℕ) : ℝ := wilsonNormalizedCoeff m β' - wilsonNormalizedCoeff m β
  let a₀ (e : E_sp) : ℕ → ℝ := if e = e₀ then a_diff else a
  have ha_nn : ∀ m, 0 ≤ a m := fun m => by
    dsimp only [a]
    rw [wilsonNormalizedCoeff_eq_normalizedRatio m hβ]
    exact normalizedRatio_nonneg m hβ
  have hadiff_nn : ∀ m, 0 ≤ a_diff m := fun m => by
    dsimp only [a_diff]
    rw [wilsonNormalizedCoeff_eq_normalizedRatio m (hβ.trans hβ'),
      wilsonNormalizedCoeff_eq_normalizedRatio m hβ]
    exact sub_nonneg.mpr (normalizedRatio_monoOn_nonneg m hβ (hβ.trans hβ') hβ')
  let stepCoeff (t : Fin (k + 1)) : E_sp → ℕ → ℝ := if t = 0 then a₀ else fun _ => a
  have htrunc_nn : ∀ M : ℕ,
      0 ≤ ∫ p : P,
            (∏ t : Fin (k + 1), W_sp (p.1 t) *
              ∏ e : E_sp, truncCharContinuous (stepCoeff t e) M
                (cylHolonomy src tgt linkVal p.1 p.2 t e)) ∂(μ_ωT.prod μ_hT) := by
    intro M
    let ℐ := E_sp → SpinIdx M
    let ψ (α : ℐ) (ω : Ω) : ℂ :=
      ∫ hv : V_sp → SUN 2,
        (∏ e : E_sp, spinEntry (α e) (hv (src e) * linkVal ω e * (hv (tgt e))⁻¹)) ∂μV
    have hψ_cont : ∀ α : ℐ, Continuous (ψ α) := by
      intro α
      have hjoint : Continuous (fun q : Ω × (V_sp → SUN 2) =>
          ∏ e : E_sp, spinEntry (α e) (q.2 (src e) * linkVal q.1 e * (q.2 (tgt e))⁻¹)) := by
        refine continuous_finsetProd _ fun e _ => (continuous_spinEntry (α e)).comp ?_
        have hv_tgt : Continuous (fun q : Ω × (V_sp → SUN 2) => q.2 (tgt e)) :=
          (continuous_apply (tgt e)).comp continuous_snd
        exact (((continuous_apply (src e)).comp continuous_snd).mul
          ((hlink e).comp continuous_fst)).mul hv_tgt.inv
      simpa only [Measure.restrict_univ] using
        (continuous_parametric_integral_of_continuous (μ := μV) (s := Set.univ) hjoint isCompact_univ)
    let G : Matrix ℐ ℐ ℂ := Matrix.of (fun i j : ℐ =>
      ∫ ω : Ω, ((W_sp ω : ℝ) : ℂ) * (star (ψ i ω) * ψ j ω) ∂μ_Ω)
    have hG_psd : G.PosSemidef := gram_matrix_posSemidef μ_Ω hW_cont hW_nn ψ hψ_cont
    let c (α : ℐ) : ℝ := ∏ e : E_sp, spinWeight a (α e)
    let c₀ (α : ℐ) : ℝ := ∏ e : E_sp, spinWeight (a₀ e) (α e)
    have hc_nn : ∀ α : ℐ, 0 ≤ c α := fun α =>
      Finset.prod_nonneg fun e _ => mul_nonneg (by positivity) (ha_nn (α e).1.1)
    have hc₀_nn : ∀ α : ℐ, 0 ≤ c₀ α := fun α => by
      refine Finset.prod_nonneg fun e _ => mul_nonneg (by positivity) ?_
      dsimp only [a₀]
      split_ifs
      · exact hadiff_nn (α e).1.1
      · exact ha_nn (α e).1.1
    have hpsd_tr := re_trace_diag_mul_psd_pow_nonneg hG_psd hc_nn hc₀_nn k
    have htrace := congrArg Complex.re (cyclic_trunc_cylinder_eq_trace μ_Ω hW_cont src tgt hlink
      k M a a₀)
    simp only [Complex.ofReal_re] at htrace
    let ΦM : C(P, ℝ) :=
      ∏ t : Fin (k + 1),
        (⟨fun p : P => W_sp (p.1 t), hW_cont.comp ((continuous_apply t).comp continuous_fst)⟩ *
          ∏ e : E_sp, (truncCharContinuous (stepCoeff t e) M).comp
            (cylHolonomyContinuous src tgt hlink t e))
    have hint : Integrable (fun p : P => ΦM p) (μ_ωT.prod μ_hT) :=
      ΦM.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hfub :
        ∫ p : P,
          (∏ t : Fin (k + 1), W_sp (p.1 t) *
            ∏ e : E_sp, truncCharContinuous (stepCoeff t e) M
              (cylHolonomy src tgt linkVal p.1 p.2 t e)) ∂(μ_ωT.prod μ_hT) =
        ∫ ω : Fin (k + 1) → Ω,
          (∫ h : Fin (k + 1) → V_sp → SUN 2,
            (∏ t : Fin (k + 1), W_sp (ω t) *
              ∏ e : E_sp, ∑ m : Fin (M + 1),
                (((m.1 + 1 : ℕ) : ℝ) * stepCoeff t e m.1) *
                  spinCharacter m.1 (cylHolonomy src tgt linkVal ω h t e)) ∂μ_hT) ∂μ_ωT := by
      have h1 := MeasureTheory.integral_prod (fun p : P => ΦM p) hint
      simpa [ΦM, cylHolonomyContinuous, ContinuousMap.coe_prod, ContinuousMap.coe_mul,
        Finset.prod_apply, truncCharContinuous_apply] using h1
    rw [hfub, htrace]
    exact hpsd_tr
  let Φ (M : ℕ) : C(P, ℝ) :=
    ∏ t : Fin (k + 1),
      (⟨fun p : P => W_sp (p.1 t), hW_cont.comp ((continuous_apply t).comp continuous_fst)⟩ *
        ∏ e : E_sp, (truncCharContinuous (stepCoeff t e) M).comp
          (cylHolonomyContinuous src tgt hlink t e))
  let Φ₀ : C(P, ℝ) :=
    ∏ t : Fin (k + 1),
      (⟨fun p : P => W_sp (p.1 t), hW_cont.comp ((continuous_apply t).comp continuous_fst)⟩ *
        ∏ e : E_sp, (K_step t e).comp (cylHolonomyContinuous src tgt hlink t e))
  have hstep_tendsto : ∀ (t : Fin (k + 1)) (e : E_sp),
      Tendsto (truncCharContinuous (stepCoeff t e)) atTop (𝓝 (K_step t e)) := by
    intro t e
    by_cases ht : t = 0
    · by_cases he : e = e₀
      · have hcond : stepCoeff t e = a_diff := by simp [stepCoeff, a₀, ht, he]
        have hK : K_step t e =
            wilsonNormalizedKernelContinuous β' - wilsonNormalizedKernelContinuous β := by
          simp [K_step, ht, he]
        rw [hcond, hK]
        refine ((tendsto_truncCharContinuous_normKernel (hβ.trans hβ')).sub
          (tendsto_truncCharContinuous_normKernel hβ)).congr fun M => ?_
        ext U
        simp only [ContinuousMap.sub_apply, truncCharContinuous_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        dsimp only [a_diff, a]; ring
      · have hcond : stepCoeff t e = a := by simp [stepCoeff, a₀, ht, he]
        have hK : K_step t e = wilsonNormalizedKernelContinuous β := by simp [K_step, ht, he]
        rw [hcond, hK]
        exact tendsto_truncCharContinuous_normKernel hβ
    · have hcond : stepCoeff t e = a := by simp [stepCoeff, ht]
      have hK : K_step t e = wilsonNormalizedKernelContinuous β := by simp [K_step, ht]
      rw [hcond, hK]
      exact tendsto_truncCharContinuous_normKernel hβ
  have hΦ_tendsto : Tendsto Φ atTop (𝓝 Φ₀) := by
    refine tendsto_finsetProd _ fun t _ => tendsto_const_nhds.mul ?_
    refine tendsto_finsetProd _ fun e _ => ?_
    exact tendsto_comp_continuousMap (cylHolonomyContinuous src tgt hlink t e) (hstep_tendsto t e)
  have hint_tendsto := tendsto_integral_of_tendsto_continuousMap (μ_ωT.prod μ_hT) hΦ_tendsto
  have hlim : 0 ≤ ∫ p : P, Φ₀ p ∂(μ_ωT.prod μ_hT) := by
    refine ge_of_tendsto hint_tendsto (Eventually.of_forall fun M => ?_)
    simpa [Φ, cylHolonomyContinuous, ContinuousMap.coe_prod, ContinuousMap.coe_mul,
      Finset.prod_apply] using htrunc_nn M
  have hfub0 :
      ∫ p : P, Φ₀ p ∂(μ_ωT.prod μ_hT) =
      ∫ ω : Fin (k + 1) → Ω,
        (∫ h : Fin (k + 1) → V_sp → SUN 2,
          (∏ t : Fin (k + 1), W_sp (ω t) *
            ∏ e : E_sp, K_step t e (cylHolonomy src tgt linkVal ω h t e)) ∂μ_hT) ∂μ_ωT := by
    have hint0 : Integrable (fun p : P => Φ₀ p) (μ_ωT.prod μ_hT) :=
      Φ₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 := MeasureTheory.integral_prod (fun p : P => Φ₀ p) hint0
    simpa [Φ₀, cylHolonomyContinuous, ContinuousMap.coe_prod, ContinuousMap.coe_mul,
      Finset.prod_apply] using h1
  rwa [← hfub0]

end AbstractCylinder
end CyclicCylinderPositivity

/-- **Parameter-Free Four-Axis Chessboard Bessel Large-Field Tail Bound**:
Combining the full `|Site4D L|`-power four-axis chessboard inequality with the normalized Bessel
partition lower bound `(wilsonCharacterCoeff 0 β) ^ (6 * |Site4D L|) ≤ partitionFunction 2 L β`
eliminates the defect-ball radius parameter `r ∈ (0, 1)` completely:
`(wilsonMeasure 2 L β).real { U | ∀ x ∈ S, δ ≤ 1 - Re Tr U_{x,(μ,ν)} / 2 } ≤
  (exp (-(β * δ)) * (wilsonCharacterCoeff 0 β)⁻¹ ^ 6) ^ S.card`. -/
theorem su2_wilsonMeasure_forall_orientedPlaquetteDefect_ge_le_of_partition_ge
    (L : Fin 4 → ℕ) [∀ α, NeZero (L α)]
    (μ ν : Fin 4) (hμν : μ < ν)
    (heven : ∀ α : Fin 4, Even (L α))
    (hperp : ∀ ρ : Fin 4, ρ ≠ μ → ρ ≠ ν → 4 ≤ L ρ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hZ : (wilsonCharacterCoeff 0 β) ^ (6 * Fintype.card (Site4D L)) ≤ partitionFunction 2 L β)
    (δ : ℝ) (S : Finset (Site4D L)) :
    (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∀ x ∈ S,
          δ ≤ 1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 } ≤
      (Real.exp (- (β * δ)) * (wilsonCharacterCoeff 0 β)⁻¹ ^ 6) ^ S.card := by
  let V := Fintype.card (Site4D L)
  have hV_ne : V ≠ 0 := (Fintype.card_pos_iff.mpr ⟨0⟩).ne'
  have hc0_pos : 0 < wilsonCharacterCoeff 0 β := wilsonCharacterCoeff_zero_pos hβ
  let B₀ : ℝ := (wilsonCharacterCoeff 0 β)⁻¹ ^ 6
  let q : ℝ := Real.exp (- (β * δ)) * B₀
  have hq_nn : 0 ≤ q := by dsimp only [q, B₀]; positivity
  refine le_of_pow_le_pow_left₀ hV_ne (pow_nonneg hq_nn S.card) ?_
  have hchess :
      ((wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∀ x ∈ S,
          δ ≤ 1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 }) ^ V ≤
        (Real.exp (- (β * δ))) ^ (V * S.card) * (partitionFunction 2 L β)⁻¹ ^ S.card := by
    have hraw := wilsonMeasure_forall_orientedPlaquetteDefect_ge_pow_le
      (by decide : 1 ≤ 2) L μ ν hμν heven hperp hβ δ S
    simpa only [Nat.cast_ofNat] using hraw
  refine hchess.trans ?_
  have hZ_inv : (partitionFunction 2 L β)⁻¹ ≤ B₀ ^ V := by
    have hpow_pos : 0 < (wilsonCharacterCoeff 0 β) ^ (6 * V) := pow_pos hc0_pos _
    have h1 : (partitionFunction 2 L β)⁻¹ ≤ ((wilsonCharacterCoeff 0 β) ^ (6 * V))⁻¹ :=
      inv_anti₀ hpow_pos hZ
    have h2 : ((wilsonCharacterCoeff 0 β) ^ (6 * V))⁻¹ = B₀ ^ V := by
      dsimp only [B₀]
      rw [← pow_mul, inv_pow]
    rwa [h2] at h1
  have hZ_card : (partitionFunction 2 L β)⁻¹ ^ S.card ≤ (B₀ ^ V) ^ S.card :=
    pow_le_pow_left₀ (inv_nonneg.mpr (partitionFunction_pos 2 L β).le) hZ_inv S.card
  refine (mul_le_mul_of_nonneg_left hZ_card (pow_nonneg (Real.exp_pos _).le _)).trans (le_of_eq ?_)
  have hf1 : (Real.exp (- (β * δ))) ^ (V * S.card) = ((Real.exp (- (β * δ))) ^ S.card) ^ V := by
    rw [mul_comm V S.card, pow_mul]
  have hf2 : (B₀ ^ V) ^ S.card = (B₀ ^ S.card) ^ V := by
    rw [← pow_mul, mul_comm V S.card, pow_mul]
  rw [hf1, hf2, ← mul_pow, ← mul_pow]

/-- **Two-Sided Griffiths & Dyson–Schwinger 4D Plaquette Defect Sandwich**:
Combining the single-plaquette Griffiths correlation floor `q₁(β) ≤ u_bar` with the 4D `SU(2)`
Schwinger–Dyson identity `(3 / (8 * β)) * d_force ≤ 1 - u_bar` bounds the mean plaquette defect
`1 - u_bar` tightly from both sides: `(3 / (8 * β)) * d_force ≤ 1 - u_bar ≤ 1 - q₁(β)`. -/
theorem su2_wilsonMeasure_action_sandwich_of_plaquette_floor
    {β u_bar d_force : ℝ} (hβ : 0 < β)
    (hgriffiths : wilsonNormalizedCoeff 1 β ≤ u_bar)
    (hds : 3 * d_force ≤ 8 * β * (1 - u_bar)) :
    (3 / (8 * β)) * d_force ≤ 1 - u_bar ∧
      1 - u_bar ≤ 1 - wilsonNormalizedCoeff 1 β := by
  refine ⟨?_, by linarith⟩
  have h8 : 0 < 8 * β := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h8]
  linarith

/-! ## Section 1D: Unconditional `d`-Dimensional Torus Partition Floor & 4D `Lattice4DWilson` Griffiths Bounds -/

section UnconditionalTorusPartitionAndGriffiths

/-- Real trace of an `SU(N)` matrix is invariant under group inversion (`g⁻¹ = gᴴ`). -/
theorem re_trace_inv_sun {N : ℕ} (g : SUN N) :
    (g⁻¹ : SUN N).1.trace.re = g.1.trace.re := by
  have hunit : g.1 * star g.1 = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have hinv : (g⁻¹ : SUN N).1 * g.1 = 1 :=
    congrArg Subtype.val (inv_mul_cancel g)
  have heq : (g⁻¹ : SUN N).1 = star g.1 := by
    calc
      (g⁻¹ : SUN N).1 = (g⁻¹ : SUN N).1 * 1 := (Matrix.mul_one _).symm
      _ = (g⁻¹ : SUN N).1 * (g.1 * star g.1) := by rw [hunit]
      _ = ((g⁻¹ : SUN N).1 * g.1) * star g.1 := (Matrix.mul_assoc _ _ _).symm
      _ = star g.1 := by rw [hinv, Matrix.one_mul]
  rw [heq]
  change ((g.1)ᴴ).trace.re = g.1.trace.re
  rw [Matrix.trace_conjTranspose]
  exact Complex.conj_re _

theorem halfTrace_inv (g : SUN 2) : halfTrace g⁻¹ = halfTrace g := by
  unfold halfTrace
  rw [re_trace_inv_sun]

theorem wilsonPlaquetteKernel_inv (β : ℝ) (g : SUN 2) :
    wilsonPlaquetteKernel β g⁻¹ = wilsonPlaquetteKernel β g := by
  unfold wilsonPlaquetteKernel
  rw [halfTrace_inv]

theorem wilsonNormalizedKernelContinuous_inv (β : ℝ) (g : SUN 2) :
    wilsonNormalizedKernelContinuous β g⁻¹ = wilsonNormalizedKernelContinuous β g := by
  change (wilsonCharacterCoeff 0 β)⁻¹ * wilsonPlaquetteKernel β g⁻¹ =
    (wilsonCharacterCoeff 0 β)⁻¹ * wilsonPlaquetteKernel β g
  rw [wilsonPlaquetteKernel_inv]

/-- `d`-dimensional periodic torus sites `∏_{μ=0}^{d-1} (ℤ / L_μ ℤ)` (definitionally `Site4D L` at `d = 4`). -/
abbrev SiteD (d : ℕ) (L : Fin d → ℕ) := (μ : Fin d) → ZMod (L μ)

/-- Unit forward shift `x + e_μ` on `SiteD d L` (definitionally `shiftSite` at `d = 4`). -/
def shiftSiteD {d : ℕ} {L : Fin d → ℕ} (x : SiteD d L) (μ : Fin d) : SiteD d L :=
  Function.update x μ (x μ + 1)

/-- Directed links of the `d`-dimensional periodic torus (definitionally `Link4D L` at `d = 4`). -/
abbrev LinkD (d : ℕ) (L : Fin d → ℕ) := SiteD d L × Fin d

/-- Oriented elementary plaquettes `(x, μ, ν)` (`μ < ν`) of the `d`-dimensional periodic torus
(definitionally `Plaquette4D L` at `d = 4`). -/
abbrev PlaqD (d : ℕ) (L : Fin d → ℕ) :=
  { p : SiteD d L × Fin d × Fin d // p.2.1 < p.2.2 }

/-- `SU(2)` link configurations on the `d`-dimensional periodic torus
(definitionally `GaugeConfig 2 L` at `d = 4`). -/
abbrev ConfigD (d : ℕ) (L : Fin d → ℕ) := LinkD d L → SUN 2

/-- Product `SU(2)` Haar probability measure on `ConfigD d L`
(definitionally `configHaar 2 L` at `d = 4`). -/
def configHaarD (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] : Measure (ConfigD d L) :=
  Measure.pi (fun _ : LinkD d L => sunHaar 2)

instance instIsProbabilityMeasureConfigHaarD (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] :
    IsProbabilityMeasure (configHaarD d L) := by
  unfold configHaarD
  infer_instance

/-- Oriented plaquette holonomy on `ConfigD d L` (definitionally `plaquetteHolonomy` at `d = 4`). -/
def plaqHolonomyD {d : ℕ} {L : Fin d → ℕ} (U : ConfigD d L) (p : PlaqD d L) : SUN 2 :=
  U (p.1.1, p.1.2.1) * U (shiftSiteD p.1.1 p.1.2.1, p.1.2.2) *
    (U (shiftSiteD p.1.1 p.1.2.2, p.1.2.1))⁻¹ * (U (p.1.1, p.1.2.2))⁻¹

theorem continuous_plaqHolonomyD {d : ℕ} {L : Fin d → ℕ} (p : PlaqD d L) :
    Continuous (fun U : ConfigD d L => plaqHolonomyD U p) := by
  unfold plaqHolonomyD
  have c1 : Continuous (fun U : ConfigD d L => U (p.1.1, p.1.2.1)) :=
    continuous_apply (p.1.1, p.1.2.1)
  have c2 : Continuous (fun U : ConfigD d L => U (shiftSiteD p.1.1 p.1.2.1, p.1.2.2)) :=
    continuous_apply (shiftSiteD p.1.1 p.1.2.1, p.1.2.2)
  have c3 : Continuous (fun U : ConfigD d L => (U (shiftSiteD p.1.1 p.1.2.2, p.1.2.1))⁻¹) :=
    (continuous_apply (shiftSiteD p.1.1 p.1.2.2, p.1.2.1)).inv
  have c4 : Continuous (fun U : ConfigD d L => (U (p.1.1, p.1.2.2))⁻¹) :=
    (continuous_apply (p.1.1, p.1.2.2)).inv
  exact ((c1.mul c2).mul c3).mul c4

/-- Normalized `SU(2)` Wilson Boltzmann weight `∏_p (c_0(β)⁻¹ exp(-β (1 - halfTrace U_p)))` on `ConfigD d L`. -/
def normBoltzmannD (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) (U : ConfigD d L) : ℝ :=
  ∏ p : PlaqD d L, wilsonNormalizedKernelContinuous β (plaqHolonomyD U p)

theorem continuous_normBoltzmannD (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    Continuous (normBoltzmannD d L β) :=
  continuous_finsetProd _ fun p _ =>
    (wilsonNormalizedKernelContinuous β).continuous.comp (continuous_plaqHolonomyD p)

theorem normBoltzmannD_nonneg (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)]
    {β : ℝ} (hβ : 0 ≤ β) (U : ConfigD d L) :
    0 ≤ normBoltzmannD d L β U :=
  Finset.prod_nonneg fun _ _ => wilsonNormalizedKernelContinuous_nonneg hβ _

private def finZModEquiv {n k : ℕ} [NeZero n] (hn : n = k + 1) : Fin (k + 1) ≃ ZMod n where
  toFun t := (t.1 : ZMod n)
  invFun τ := ⟨τ.val, hn ▸ ZMod.val_lt τ⟩
  left_inv t := by
    ext; dsimp
    exact ZMod.val_natCast_of_lt (hn.symm ▸ t.2)
  right_inv τ := by
    dsimp
    exact ZMod.natCast_zmod_val τ

private theorem finZModEquiv_zero {n k : ℕ} [NeZero n] (hn : n = k + 1) :
    finZModEquiv hn 0 = 0 := by
  dsimp [finZModEquiv]
  exact Nat.cast_zero

private theorem finZModEquiv_finCycSucc {n k : ℕ} [NeZero n] (hn : n = k + 1) (t : Fin (k + 1)) :
    finZModEquiv hn (finCycSucc t) = finZModEquiv hn t + 1 := by
  unfold finCycSucc
  split_ifs with h
  · dsimp [finZModEquiv]
    push_cast
    rfl
  · have heq : t.1 + 1 = n := by omega
    dsimp [finZModEquiv]
    calc
      ((0 : ℕ) : ZMod n) = 0 := Nat.cast_zero
      _ = (n : ZMod n) := (ZMod.natCast_self n).symm
      _ = ((t.1 + 1 : ℕ) : ZMod n) := by rw [heq]
      _ = (t.1 : ZMod n) + 1 := by push_cast; rfl

private def axisSiteEquiv {d k : ℕ} {L : Fin (d + 1) → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1) :
    Fin (k + 1) × SiteD d (fun j => L (μ₀.succAbove j)) ≃ SiteD (d + 1) L :=
  ((finZModEquiv hk).prodCongr (Equiv.refl _)).trans
    (Fin.insertNthEquiv (fun α : Fin (d + 1) => ZMod (L α)) μ₀)

private theorem shiftSiteD_axisSiteEquiv_same {d k : ℕ} {L : Fin (d + 1) → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1)
    (t : Fin (k + 1)) (y : SiteD d (fun j => L (μ₀.succAbove j))) :
    shiftSiteD (axisSiteEquiv μ₀ hk (t, y)) μ₀ =
      axisSiteEquiv μ₀ hk (finCycSucc t, y) := by
  funext α
  refine Fin.succAboveCases μ₀ ?_ ?_ α
  · simp [axisSiteEquiv, Fin.insertNthEquiv, shiftSiteD, finZModEquiv_finCycSucc]
  · intro j
    have hne : μ₀.succAbove j ≠ μ₀ := Fin.succAbove_ne μ₀ j
    simp [axisSiteEquiv, Fin.insertNthEquiv, shiftSiteD, hne]

private theorem shiftSiteD_axisSiteEquiv_succAbove {d k : ℕ} {L : Fin (d + 1) → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1)
    (t : Fin (k + 1)) (y : SiteD d (fun j => L (μ₀.succAbove j))) (j : Fin d) :
    shiftSiteD (axisSiteEquiv μ₀ hk (t, y)) (μ₀.succAbove j) =
      axisSiteEquiv μ₀ hk (t, shiftSiteD y j) := by
  funext α
  refine Fin.succAboveCases μ₀ ?_ ?_ α
  · have hne : μ₀ ≠ μ₀.succAbove j := (Fin.succAbove_ne μ₀ j).symm
    simp [axisSiteEquiv, Fin.insertNthEquiv, shiftSiteD, hne]
  · intro i
    by_cases hij : i = j
    · subst hij
      simp [axisSiteEquiv, Fin.insertNthEquiv, shiftSiteD]
    · have hne : μ₀.succAbove i ≠ μ₀.succAbove j := fun h =>
        hij (Fin.succAbove_right_injective h)
      simp [axisSiteEquiv, Fin.insertNthEquiv, shiftSiteD, hij, hne]

private def finDirSplitEquiv {d : ℕ} (μ₀ : Fin (d + 1)) : Fin d ⊕ Unit ≃ Fin (d + 1) where
  toFun
    | Sum.inl j => μ₀.succAbove j
    | Sum.inr () => μ₀
  invFun α :=
    Fin.succAboveCases (α := fun _ => Fin d ⊕ Unit) μ₀ (Sum.inr ()) (fun j => Sum.inl j) α
  left_inv s := by
    rcases s with j | ⟨⟩ <;> simp
  right_inv α := by
    refine Fin.succAboveCases μ₀ ?_ ?_ α
    · simp
    · intro j; simp

private def axisLinkEquiv {d k : ℕ} {L : Fin (d + 1) → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1) :
    (Fin (k + 1) × LinkD d (fun j => L (μ₀.succAbove j))) ⊕
      (Fin (k + 1) × SiteD d (fun j => L (μ₀.succAbove j))) ≃
    LinkD (d + 1) L :=
  (((Equiv.prodAssoc _ _ _).symm).sumCongr (Equiv.prodPUnit _).symm).trans <|
    (Equiv.prodSumDistrib _ _ _).symm.trans <|
      (axisSiteEquiv μ₀ hk).prodCongr (finDirSplitEquiv μ₀)

private def orientPair {d : ℕ} (μ₀ : Fin (d + 1)) (j : Fin d) :
    { pair : Fin (d + 1) × Fin (d + 1) // pair.1 < pair.2 } :=
  if h : μ₀ < μ₀.succAbove j then
    ⟨(μ₀, μ₀.succAbove j), h⟩
  else
    ⟨(μ₀.succAbove j, μ₀),
      lt_of_le_of_ne (le_of_not_gt h) (Fin.succAbove_ne μ₀ j)⟩

private def pairSplitAux {d : ℕ} (μ₀ : Fin (d + 1)) :
    ∀ (s₁ s₂ : Fin d ⊕ Unit),
      finDirSplitEquiv μ₀ s₁ < finDirSplitEquiv μ₀ s₂ →
      { pair : Fin d × Fin d // pair.1 < pair.2 } ⊕ Fin d
  | Sum.inr (), Sum.inl j, _ => Sum.inr j
  | Sum.inl i, Sum.inr (), _ => Sum.inr i
  | Sum.inl i, Sum.inl j, h => Sum.inl ⟨(i, j), Fin.succAbove_lt_succAbove_iff.mp h⟩
  | Sum.inr (), Sum.inr (), h => False.elim ((lt_irrefl μ₀ h).elim)

private theorem pairSplitAux_congr {d : ℕ} (μ₀ : Fin (d + 1))
    {s₁ s₁' s₂ s₂' : Fin d ⊕ Unit} (h₁ : s₁ = s₁') (h₂ : s₂ = s₂')
    (h : finDirSplitEquiv μ₀ s₁ < finDirSplitEquiv μ₀ s₂)
    (h' : finDirSplitEquiv μ₀ s₁' < finDirSplitEquiv μ₀ s₂') :
    pairSplitAux μ₀ s₁ s₂ h = pairSplitAux μ₀ s₁' s₂' h' := by
  subst h₁; subst h₂; rfl

private def pairSplitEquiv {d : ℕ} (μ₀ : Fin (d + 1)) :
    { pair : Fin d × Fin d // pair.1 < pair.2 } ⊕ Fin d ≃
      { pair : Fin (d + 1) × Fin (d + 1) // pair.1 < pair.2 } where
  toFun
    | Sum.inl ⟨(i, j), hij⟩ =>
        ⟨(μ₀.succAbove i, μ₀.succAbove j), Fin.succAbove_lt_succAbove_iff.mpr hij⟩
    | Sum.inr j => orientPair μ₀ j
  invFun p :=
    pairSplitAux μ₀ ((finDirSplitEquiv μ₀).symm p.1.1) ((finDirSplitEquiv μ₀).symm p.1.2) (by
      rw [(finDirSplitEquiv μ₀).apply_symm_apply, (finDirSplitEquiv μ₀).apply_symm_apply]
      exact p.2)
  left_inv s := by
    rcases s with ⟨⟨i, j⟩, hij⟩ | j
    · refine (pairSplitAux_congr μ₀
        ((finDirSplitEquiv μ₀).symm_apply_apply (Sum.inl i))
        ((finDirSplitEquiv μ₀).symm_apply_apply (Sum.inl j)) _
        (Fin.succAbove_lt_succAbove_iff.mpr hij)).trans rfl
    · unfold orientPair
      by_cases h : μ₀ < μ₀.succAbove j
      · simp only [h, ↓reduceDIte]
        exact (pairSplitAux_congr μ₀
          ((finDirSplitEquiv μ₀).symm_apply_apply (Sum.inr ()))
          ((finDirSplitEquiv μ₀).symm_apply_apply (Sum.inl j)) _ h).trans rfl
      · simp only [h, ↓reduceDIte]
        have h' : μ₀.succAbove j < μ₀ :=
          lt_of_le_of_ne (le_of_not_gt h) (Fin.succAbove_ne μ₀ j)
        exact (pairSplitAux_congr μ₀
          ((finDirSplitEquiv μ₀).symm_apply_apply (Sum.inl j))
          ((finDirSplitEquiv μ₀).symm_apply_apply (Sum.inr ())) _ h').trans rfl
  right_inv p := by
    rcases p with ⟨⟨α, γ⟩, hαγ⟩
    obtain ⟨s₁, rfl⟩ := (finDirSplitEquiv μ₀).surjective α
    obtain ⟨s₂, rfl⟩ := (finDirSplitEquiv μ₀).surjective γ
    have haux := pairSplitAux_congr μ₀
      ((finDirSplitEquiv μ₀).symm_apply_apply s₁)
      ((finDirSplitEquiv μ₀).symm_apply_apply s₂)
      (by rw [(finDirSplitEquiv μ₀).apply_symm_apply, (finDirSplitEquiv μ₀).apply_symm_apply]; exact hαγ)
      hαγ
    dsimp only
    rw [haux]
    rcases s₁ with i | ⟨⟩ <;> rcases s₂ with j | ⟨⟩
    · rfl
    · have hnot : ¬ (μ₀ < μ₀.succAbove i) := not_lt_of_gt hαγ
      apply Subtype.ext; simp [pairSplitAux, orientPair, hnot, finDirSplitEquiv]
    · have hlt : μ₀ < μ₀.succAbove j := hαγ
      apply Subtype.ext; simp [pairSplitAux, orientPair, hlt, finDirSplitEquiv]
    · exact False.elim ((lt_irrefl _ hαγ).elim)

private def plaqPairEquiv (d : ℕ) (L : Fin d → ℕ) :
    SiteD d L × { pair : Fin d × Fin d // pair.1 < pair.2 } ≃ PlaqD d L where
  toFun q := ⟨(q.1, q.2.1), q.2.2⟩
  invFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  left_inv q := by rcases q with ⟨_, ⟨⟨_, _⟩, _⟩⟩; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _⟩, _⟩; rfl

private def axisPlaqEquiv {d k : ℕ} {L : Fin (d + 1) → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1) :
    (Fin (k + 1) × PlaqD d (fun j => L (μ₀.succAbove j))) ⊕
      (Fin (k + 1) × LinkD d (fun j => L (μ₀.succAbove j))) ≃
    PlaqD (d + 1) L :=
  ((((Equiv.refl (Fin (k + 1))).prodCongr (plaqPairEquiv d _).symm).trans
      (Equiv.prodAssoc _ _ _).symm).sumCongr
    (Equiv.prodAssoc _ _ _).symm).trans <|
    (Equiv.prodSumDistrib _ _ _).symm.trans <|
      ((axisSiteEquiv μ₀ hk).prodCongr (pairSplitEquiv μ₀)).trans
        (plaqPairEquiv (d + 1) L)

private theorem axisPlaqEquiv_inl {d k : ℕ} {L : Fin (d + 1) → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1)
    (t : Fin (k + 1)) (y : SiteD d (fun j => L (μ₀.succAbove j)))
    (i j : Fin d) (hij : i < j) :
    axisPlaqEquiv μ₀ hk (Sum.inl (t, ⟨(y, i, j), hij⟩)) =
      ⟨(axisSiteEquiv μ₀ hk (t, y), μ₀.succAbove i, μ₀.succAbove j),
        Fin.succAbove_lt_succAbove_iff.mpr hij⟩ := rfl

private theorem axisPlaqEquiv_inr {d k : ℕ} {L : Fin (d + 1) → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1)
    (t : Fin (k + 1)) (y : SiteD d (fun j => L (μ₀.succAbove j))) (j : Fin d) :
    axisPlaqEquiv μ₀ hk (Sum.inr (t, (y, j))) =
      ⟨(axisSiteEquiv μ₀ hk (t, y), (orientPair μ₀ j).1), (orientPair μ₀ j).2⟩ := rfl

private def axisConfigEquiv {d k : ℕ} {L : Fin (d + 1) → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1) :
    ConfigD (d + 1) L ≃ᵐ
      (Fin (k + 1) → ConfigD d (fun j => L (μ₀.succAbove j))) ×
      (Fin (k + 1) → SiteD d (fun j => L (μ₀.succAbove j)) → SUN 2) :=
  (MeasurableEquiv.piCongrLeft (fun _ => SUN 2) (axisLinkEquiv μ₀ hk).symm).trans <|
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => SUN 2)).trans <|
      (MeasurableEquiv.curry _ _ _).prodCongr (MeasurableEquiv.curry _ _ _)

private theorem measurePreserving_axisConfigEquiv {d k : ℕ} {L : Fin (d + 1) → ℕ}
    [∀ μ, NeZero (L μ)] (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1) :
    let S : Fin d → ℕ := fun j => L (μ₀.succAbove j)
    MeasurePreserving (axisConfigEquiv μ₀ hk) (configHaarD (d + 1) L)
      ((Measure.pi fun _ : Fin (k + 1) => configHaarD d S).prod
        (Measure.pi fun _ : Fin (k + 1) => Measure.pi fun _ : SiteD d S => sunHaar 2)) := by
  intro S
  unfold axisConfigEquiv configHaarD
  have h₁ := measurePreserving_piCongrLeft (fun _ => sunHaar 2) (axisLinkEquiv μ₀ hk).symm
  have h₂ := measurePreserving_sumPiEquivProdPi
    (fun _ : (Fin (k + 1) × LinkD d S) ⊕ (Fin (k + 1) × SiteD d S) => sunHaar 2)
  have h₃ := MeasurePreserving.prod
    (measurePreserving_curry_pi fun _ : Fin (k + 1) × LinkD d S => sunHaar 2)
    (measurePreserving_curry_pi fun _ : Fin (k + 1) × SiteD d S => sunHaar 2)
  exact (h₃.comp h₂).comp h₁

private theorem axisConfigEquiv_fst {d k : ℕ} {L : Fin (d + 1) → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1) (U : ConfigD (d + 1) L)
    (t : Fin (k + 1)) (e : LinkD d (fun j => L (μ₀.succAbove j))) :
    (axisConfigEquiv μ₀ hk U).1 t e =
      U (axisSiteEquiv μ₀ hk (t, e.1), μ₀.succAbove e.2) := by
  change MeasurableEquiv.piCongrLeft (fun _ => SUN 2) (axisLinkEquiv μ₀ hk).symm U
    (Sum.inl (t, e)) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ => SUN 2) (axisLinkEquiv μ₀ hk).symm U (axisLinkEquiv μ₀ hk (Sum.inl (t, e)))
  rw [Equiv.symm_apply_apply] at h
  exact h

private theorem axisConfigEquiv_snd {d k : ℕ} {L : Fin (d + 1) → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1) (U : ConfigD (d + 1) L)
    (t : Fin (k + 1)) (y : SiteD d (fun j => L (μ₀.succAbove j))) :
    (axisConfigEquiv μ₀ hk U).2 t y =
      U (axisSiteEquiv μ₀ hk (t, y), μ₀) := by
  change MeasurableEquiv.piCongrLeft (fun _ => SUN 2) (axisLinkEquiv μ₀ hk).symm U
    (Sum.inr (t, y)) = _
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ => SUN 2) (axisLinkEquiv μ₀ hk).symm U (axisLinkEquiv μ₀ hk (Sum.inr (t, y)))
  rw [Equiv.symm_apply_apply] at h
  exact h

private theorem plaqHolonomyD_axisPlaq_spatial {d k : ℕ} {L : Fin (d + 1) → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1) (U : ConfigD (d + 1) L)
    (t : Fin (k + 1)) (q : PlaqD d (fun j => L (μ₀.succAbove j))) :
    plaqHolonomyD U (axisPlaqEquiv μ₀ hk (Sum.inl (t, q))) =
      plaqHolonomyD ((axisConfigEquiv μ₀ hk U).1 t) q := by
  rcases q with ⟨⟨y, i, j⟩, hij⟩
  rw [axisPlaqEquiv_inl]
  unfold plaqHolonomyD
  simp only [axisConfigEquiv_fst, shiftSiteD_axisSiteEquiv_succAbove]

private theorem plaqHolonomyD_axisPlaq_temporal {d k : ℕ} {L : Fin (d + 1) → ℕ} [∀ μ, NeZero (L μ)]
    (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1) (U : ConfigD (d + 1) L)
    (t : Fin (k + 1)) (e : LinkD d (fun j => L (μ₀.succAbove j))) :
    plaqHolonomyD U (axisPlaqEquiv μ₀ hk (Sum.inr (t, e))) =
      if μ₀ < μ₀.succAbove e.2 then
        cylHolonomy Prod.fst (fun e' => shiftSiteD e'.1 e'.2) id
          (axisConfigEquiv μ₀ hk U).1 (axisConfigEquiv μ₀ hk U).2 t e
      else
        (cylHolonomy Prod.fst (fun e' => shiftSiteD e'.1 e'.2) id
          (axisConfigEquiv μ₀ hk U).1 (axisConfigEquiv μ₀ hk U).2 t e)⁻¹ := by
  rcases e with ⟨y, j⟩
  rw [axisPlaqEquiv_inr]
  unfold plaqHolonomyD cylHolonomy orientPair
  by_cases h : μ₀ < μ₀.succAbove j
  · simp only [h, ↓reduceDIte, ↓reduceIte, id_eq,
      axisConfigEquiv_fst, axisConfigEquiv_snd,
      shiftSiteD_axisSiteEquiv_same, shiftSiteD_axisSiteEquiv_succAbove]
  · simp only [h, ↓reduceDIte, ↓reduceIte, id_eq,
      axisConfigEquiv_fst, axisConfigEquiv_snd,
      shiftSiteD_axisSiteEquiv_same, shiftSiteD_axisSiteEquiv_succAbove]
    simp [mul_inv_rev, mul_assoc]

private theorem normBoltzmannD_eq_axisCylinder {d k : ℕ} {L : Fin (d + 1) → ℕ}
    [∀ μ, NeZero (L μ)] (μ₀ : Fin (d + 1)) (hk : L μ₀ = k + 1) (β : ℝ)
    (U : ConfigD (d + 1) L) :
    let S : Fin d → ℕ := fun j => L (μ₀.succAbove j)
    let p := axisConfigEquiv μ₀ hk U
    normBoltzmannD (d + 1) L β U =
      ∏ t : Fin (k + 1), normBoltzmannD d S β (p.1 t) *
        ∏ e : LinkD d S, wilsonNormalizedKernelContinuous β
          (cylHolonomy Prod.fst (fun e' => shiftSiteD e'.1 e'.2) id p.1 p.2 t e) := by
  intro S p
  unfold normBoltzmannD
  rw [← (axisPlaqEquiv μ₀ hk).prod_comp, Fintype.prod_sum_type,
    Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun q _ => ?_)
    (Finset.prod_congr rfl fun e _ => ?_)
  · rw [plaqHolonomyD_axisPlaq_spatial]
  · rw [plaqHolonomyD_axisPlaq_temporal]
    split_ifs
    · rfl
    · exact wilsonNormalizedKernelContinuous_inv β _

private theorem continuous_cylHolonomy_pair {d k : ℕ} {S : Fin d → ℕ}
    (t : Fin (k + 1)) (e : LinkD d S) :
    Continuous (fun p : (Fin (k + 1) → ConfigD d S) × (Fin (k + 1) → SiteD d S → SUN 2) =>
      cylHolonomy Prod.fst (fun e' => shiftSiteD e'.1 e'.2) id p.1 p.2 t e) := by
  unfold cylHolonomy
  have c1 : Continuous (fun p : (Fin (k + 1) → ConfigD d S) ×
      (Fin (k + 1) → SiteD d S → SUN 2) => p.2 t e.1) :=
    (continuous_apply e.1).comp ((continuous_apply t).comp continuous_snd)
  have c2 : Continuous (fun p : (Fin (k + 1) → ConfigD d S) ×
      (Fin (k + 1) → SiteD d S → SUN 2) => p.1 (finCycSucc t) e) :=
    (continuous_apply e).comp ((continuous_apply (finCycSucc t)).comp continuous_fst)
  have c3_base : Continuous (fun p : (Fin (k + 1) → ConfigD d S) ×
      (Fin (k + 1) → SiteD d S → SUN 2) => p.2 t (shiftSiteD e.1 e.2)) :=
    (continuous_apply (shiftSiteD e.1 e.2)).comp ((continuous_apply t).comp continuous_snd)
  have c4_base : Continuous (fun p : (Fin (k + 1) → ConfigD d S) ×
      (Fin (k + 1) → SiteD d S → SUN 2) => p.1 t e) :=
    (continuous_apply e).comp ((continuous_apply t).comp continuous_fst)
  exact ((c1.mul c2).mul c3_base.inv).mul c4_base.inv

/-- **Unconditional `d`-Dimensional `SU(2)` Normalized Periodic Partition Lower Bound**:
By dimension induction along periodic cyclic cylinders (`su2_cyclic_cylinder_norm_ge_pow`),
`1 ≤ ∫ normBoltzmannD d L β ∂(configHaarD d L)` for every dimension `d ∈ ℕ`, every periodic torus
`L : Fin d → ℕ`, and every coupling `β ≥ 0`. -/
theorem su2_torusD_normPartition_ge_one :
    ∀ (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (_hβ : 0 ≤ β),
      (1 : ℝ) ≤ ∫ U : ConfigD d L, normBoltzmannD d L β U ∂(configHaarD d L)
  | 0, L, _, β, _ => by
      have : IsEmpty (PlaqD 0 L) := ⟨fun p => Fin.elim0 p.1.2.1⟩
      have h1 : (fun U : ConfigD 0 L => normBoltzmannD 0 L β U) = fun _ => (1 : ℝ) := by
        funext U; simp [normBoltzmannD]
      rw [h1, integral_const]
      simp [Measure.real]
  | d + 1, L, hL, β, hβ => by
      let μ₀ : Fin (d + 1) := 0
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (L μ₀))
      let S : Fin d → ℕ := fun j => L (μ₀.succAbove j)
      have hS : ∀ j, NeZero (S j) := fun j => hL (μ₀.succAbove j)
      have ih := @su2_torusD_normPartition_ge_one d S hS β hβ
      let μ_Ω : Measure (ConfigD d S) := configHaarD d S
      let μV : Measure (SiteD d S → SUN 2) := Measure.pi (fun _ => sunHaar 2)
      let μ_ωT : Measure (Fin (k + 1) → ConfigD d S) := Measure.pi (fun _ => μ_Ω)
      let μ_hT : Measure (Fin (k + 1) → SiteD d S → SUN 2) := Measure.pi (fun _ => μV)
      have hcyl := su2_cyclic_cylinder_norm_ge_pow μ_Ω
        (continuous_normBoltzmannD d S β) (normBoltzmannD_nonneg d S hβ)
        zero_le_one ih Prod.fst (fun e => shiftSiteD e.1 e.2) (linkVal := id)
        (fun e => continuous_apply e) k hβ
      rw [one_pow] at hcyl
      let F : (Fin (k + 1) → ConfigD d S) × (Fin (k + 1) → SiteD d S → SUN 2) → ℝ :=
        fun p => ∏ t : Fin (k + 1), normBoltzmannD d S β (p.1 t) *
          ∏ e : LinkD d S, wilsonNormalizedKernelContinuous β
            (cylHolonomy Prod.fst (fun e' => shiftSiteD e'.1 e'.2) id p.1 p.2 t e)
      have hF_cont : Continuous F :=
        continuous_finsetProd _ fun t _ =>
          ((continuous_normBoltzmannD d S β).comp ((continuous_apply t).comp continuous_fst)).mul
            (continuous_finsetProd _ fun e _ =>
              (wilsonNormalizedKernelContinuous β).continuous.comp
                (continuous_cylHolonomy_pair t e))
      have hpres := measurePreserving_axisConfigEquiv μ₀ hk
      have heq_int :
          (∫ U : ConfigD (d + 1) L, normBoltzmannD (d + 1) L β U ∂(configHaarD (d + 1) L)) =
          ∫ ω : Fin (k + 1) → ConfigD d S,
            (∫ h : Fin (k + 1) → SiteD d S → SUN 2, F (ω, h) ∂μ_hT) ∂μ_ωT := by
        have hcomp : (fun U => normBoltzmannD (d + 1) L β U) = F ∘ (axisConfigEquiv μ₀ hk) :=
          funext fun U => normBoltzmannD_eq_axisCylinder μ₀ hk β U
        rw [hcomp]
        exact (hpres.integral_comp' F).trans (MeasureTheory.integral_prod F
          (hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)))
      rw [heq_int]
      exact hcyl

/-- Unnormalized `d`-dimensional `SU(2)` Wilson partition lower bound
`c_0(β)^{|PlaqD d L|} ≤ ∫ (∏_p exp(-β (1 - halfTrace U_p))) ∂(configHaarD d L)`
valid for every dimension `d ∈ ℕ` (including `d = 3` spatial slices and `d = 4` spacetime). -/
theorem su2_torusD_partition_ge_wilsonCharacterCoeff_pow
    (d : ℕ) (L : Fin d → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 ≤ β) :
    (wilsonCharacterCoeff 0 β) ^ (Fintype.card (PlaqD d L)) ≤
      ∫ U : ConfigD d L,
        (∏ p : PlaqD d L, wilsonPlaquetteKernel β (plaqHolonomyD U p)) ∂(configHaarD d L) := by
  have hc0_pos : 0 < wilsonCharacterCoeff 0 β := wilsonCharacterCoeff_zero_pos hβ
  have hnorm := su2_torusD_normPartition_ge_one d L hβ
  have hrew : (fun U : ConfigD d L => normBoltzmannD d L β U) =
      fun U => ((wilsonCharacterCoeff 0 β)⁻¹) ^ (Fintype.card (PlaqD d L)) *
        ∏ p : PlaqD d L, wilsonPlaquetteKernel β (plaqHolonomyD U p) := by
    funext U
    unfold normBoltzmannD
    change (∏ p : PlaqD d L,
        (wilsonCharacterCoeff 0 β)⁻¹ * wilsonPlaquetteKernel β (plaqHolonomyD U p)) = _
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hrew, integral_const_mul] at hnorm
  have hpow_pos : 0 < (wilsonCharacterCoeff 0 β) ^ (Fintype.card (PlaqD d L)) :=
    pow_pos hc0_pos _
  have hmul := mul_le_mul_of_nonneg_left hnorm hpow_pos.le
  rw [mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc0_pos.ne', one_pow, one_mul] at hmul
  exact hmul

private theorem card_plaquette4D_eq (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (Plaquette4D L) = 6 * Fintype.card (Site4D L) := by
  have hpair : Fintype.card { pair : Fin 4 × Fin 4 // pair.1 < pair.2 } = 6 := by decide
  rw [← Fintype.card_congr (plaqPairEquiv 4 L), Fintype.card_prod, hpair, mul_comm]

private theorem normBoltzmannD_four_eq (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig 2 L) :
    normBoltzmannD 4 L β U =
      ((wilsonCharacterCoeff 0 β)⁻¹) ^ (Fintype.card (Plaquette4D L)) * boltzmannWeight β U := by
  unfold normBoltzmannD boltzmannWeight wilsonAction
  change (∏ p : Plaquette4D L,
      (wilsonCharacterCoeff 0 β)⁻¹ *
        Real.exp (-β * (1 - ((plaquetteHolonomy U p).1.trace.re) / 2))) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [← Real.exp_sum]
  congr 1
  rw [← neg_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  push_cast; ring

/-- **Unconditional 4D `SU(2)` Periodic Torus Partition Lower Bound**:
On every periodic 4D torus `L : Fin 4 → ℕ` and every coupling `β ≥ 0`,
`(wilsonCharacterCoeff 0 β) ^ (6 * |Site4D L|) ≤ partitionFunction 2 L β`. -/
theorem su2_partitionFunction_ge_wilsonCharacterCoeff_pow
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 ≤ β) :
    (wilsonCharacterCoeff 0 β) ^ (6 * Fintype.card (Site4D L)) ≤ partitionFunction 2 L β := by
  rw [← card_plaquette4D_eq L]
  have hc0_pos : 0 < wilsonCharacterCoeff 0 β := wilsonCharacterCoeff_zero_pos hβ
  have hnorm := su2_torusD_normPartition_ge_one 4 L hβ
  have hrew : (fun U : ConfigD 4 L => normBoltzmannD 4 L β U) =
      fun U : GaugeConfig 2 L =>
        ((wilsonCharacterCoeff 0 β)⁻¹) ^ (Fintype.card (Plaquette4D L)) * boltzmannWeight β U :=
    funext (normBoltzmannD_four_eq L β)
  change (1 : ℝ) ≤ ∫ U : GaugeConfig 2 L, normBoltzmannD 4 L β U ∂(configHaar 2 L) at hnorm
  rw [hrew, integral_const_mul] at hnorm
  have hpow_pos : 0 < (wilsonCharacterCoeff 0 β) ^ (Fintype.card (Plaquette4D L)) :=
    pow_pos hc0_pos _
  have hmul := mul_le_mul_of_nonneg_left hnorm hpow_pos.le
  rw [mul_one, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc0_pos.ne', one_pow, one_mul] at hmul
  exact hmul

/-- **Unconditional Four-Axis Chessboard Bessel Large-Field Tail Theorem on `Lattice4DWilson`**:
For every even 4D periodic torus `L` (`L_ρ ≥ 4` perpendicular to `(μ, ν)`), `β ≥ 0`, `δ : ℝ`, and
`S : Finset (Site4D L)`,
`(wilsonMeasure 2 L β).real { U | ∀ x ∈ S, δ ≤ 1 - Re Tr U_{x,(μ,ν)} / 2 } ≤
  (exp (-(β * δ)) * (wilsonCharacterCoeff 0 β)⁻¹ ^ 6) ^ S.card`. -/
theorem su2_wilsonMeasure_forall_orientedPlaquetteDefect_ge_le_bessel
    (L : Fin 4 → ℕ) [∀ α, NeZero (L α)]
    (μ ν : Fin 4) (hμν : μ < ν)
    (heven : ∀ α : Fin 4, Even (L α))
    (hperp : ∀ ρ : Fin 4, ρ ≠ μ → ρ ≠ ν → 4 ≤ L ρ)
    {β : ℝ} (hβ : 0 ≤ β)
    (δ : ℝ) (S : Finset (Site4D L)) :
    (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∀ x ∈ S,
          δ ≤ 1 - ((plaquetteHolonomy U ⟨(x, (μ, ν)), hμν⟩).1.trace.re) / 2 } ≤
      (Real.exp (- (β * δ)) * (wilsonCharacterCoeff 0 β)⁻¹ ^ 6) ^ S.card :=
  su2_wilsonMeasure_forall_orientedPlaquetteDefect_ge_le_of_partition_ge
    L μ ν hμν heven hperp hβ (su2_partitionFunction_ge_wilsonCharacterCoeff_pow L hβ) δ S

private theorem exp_le_one_add_add_half_sq_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
  let f (t : ℝ) : ℝ := 1 + t + t ^ 2 / 2 - Real.exp t
  have hderiv : ∀ t : ℝ, HasDerivAt f (1 + t - Real.exp t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2)
    exact ((h1.add h2).sub (Real.hasDerivAt_exp t)).congr_deriv (by ring)
  have hanti : Antitone f := by
    refine antitone_of_deriv_nonpos (fun t => (hderiv t).differentiableAt) fun t => ?_
    rw [(hderiv t).deriv]
    linarith [Real.add_one_le_exp t]
  have h0 : 0 ≤ f x := by
    have hf0 : f 0 = 0 := by simp [f]
    rw [← hf0]
    exact hanti hx
  dsimp only [f] at h0
  linarith

private theorem halfTrace_mem_Icc_one (g : SUN 2) :
    0 ≤ 1 - halfTrace g ∧ 1 - halfTrace g ≤ 2 := by
  have habs : |g.1.trace.re| ≤ (2 : ℝ) := by
    simpa using abs_re_trace_le_dim_of_mem_unitaryGroup
      (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  rw [abs_le] at habs
  unfold halfTrace
  exact ⟨by linarith, by linarith⟩

private theorem wilsonNormalizedKernel_increment_le
    {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) (g : SUN 2) :
    (wilsonCharacterCoeff 0 (β + ε) / (ε * wilsonCharacterCoeff 0 β)) *
        (wilsonNormalizedKernelContinuous (β + ε) g - wilsonNormalizedKernelContinuous β g) ≤
      (halfTrace g - wilsonNormalizedCoeff 1 β + 2 * ε) *
        wilsonNormalizedKernelContinuous β g := by
  have hc0_pos : 0 < wilsonCharacterCoeff 0 β := wilsonCharacterCoeff_zero_pos hβ
  let d (u : SUN 2) : ℝ := 1 - halfTrace u
  have hd_nn : ∀ u, 0 ≤ d u := fun u => (halfTrace_mem_Icc_one u).1
  have hd_le2 : ∀ u, d u ≤ 2 := fun u => (halfTrace_mem_Icc_one u).2
  have hc0_shift_ge :
      wilsonCharacterCoeff 0 β * (1 - ε * (1 - wilsonNormalizedCoeff 1 β)) ≤
        wilsonCharacterCoeff 0 (β + ε) := by
    have hcont_k : Continuous (fun u : SUN 2 => wilsonPlaquetteKernel β u) := by
      unfold wilsonPlaquetteKernel
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_halfTrace))
    have hint_s0 : Integrable (fun u : SUN 2 => wilsonPlaquetteKernel β u * spinCharacter 0 u)
        (sunHaar 2) :=
      (hcont_k.mul ((Polynomial.Chebyshev.U ℝ (0 : ℤ)).continuous.comp
        continuous_halfTrace)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_s1 : Integrable (fun u : SUN 2 => wilsonPlaquetteKernel β u * spinCharacter 1 u)
        (sunHaar 2) :=
      (hcont_k.mul ((Polynomial.Chebyshev.U ℝ (1 : ℤ)).continuous.comp
        continuous_halfTrace)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_shift : Integrable (fun u : SUN 2 => wilsonPlaquetteKernel (β + ε) u) (sunHaar 2) := by
      have hcont : Continuous (fun u : SUN 2 => wilsonPlaquetteKernel (β + ε) u) := by
        unfold wilsonPlaquetteKernel
        exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_halfTrace))
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt : ∀ u : SUN 2,
        wilsonPlaquetteKernel β u * (1 - ε * d u) ≤ wilsonPlaquetteKernel (β + ε) u := by
      intro u
      unfold wilsonPlaquetteKernel
      have hexp : Real.exp (-(β + ε) * (1 - halfTrace u)) =
          Real.exp (-β * (1 - halfTrace u)) * Real.exp (-(ε * d u)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [d]; ring
      rw [hexp]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (-(ε * d u))]
    have heq : (fun u : SUN 2 => wilsonPlaquetteKernel β u * (1 - ε * d u)) =
        fun u => (1 - ε) * (wilsonPlaquetteKernel β u * spinCharacter 0 u) +
          (ε / 2) * (wilsonPlaquetteKernel β u * spinCharacter 1 u) := by
      funext u
      simp only [spinCharacter_zero, spinCharacter_one, d, halfTrace]
      ring
    have hint_lhs : Integrable (fun u : SUN 2 => wilsonPlaquetteKernel β u * (1 - ε * d u))
        (sunHaar 2) := by
      rw [heq]
      exact (hint_s0.const_mul (1 - ε)).add (hint_s1.const_mul (ε / 2))
    have hmono := integral_mono hint_lhs hint_shift hpt
    have hlhs_eq :
        (∫ u : SUN 2, wilsonPlaquetteKernel β u * (1 - ε * d u) ∂(sunHaar 2)) =
          wilsonCharacterCoeff 0 β * (1 - ε * (1 - wilsonNormalizedCoeff 1 β)) := by
      rw [heq, integral_add (hint_s0.const_mul (1 - ε)) (hint_s1.const_mul (ε / 2)),
        integral_const_mul, integral_const_mul]
      change (1 - ε) * wilsonCharacterCoeff 0 β + (ε / 2) * wilsonCharacterCoeff 1 β = _
      unfold wilsonNormalizedCoeff
      have hc0_ne : wilsonCharacterCoeff 0 β ≠ 0 := hc0_pos.ne'
      push_cast
      field_simp [hc0_ne]
      ring
    rw [← hlhs_eq]
    simpa [wilsonCharacterCoeff] using hmono
  have hexp_ub :
      wilsonPlaquetteKernel (β + ε) g ≤
        wilsonPlaquetteKernel β g * (1 - ε * d g + 2 * ε ^ 2) := by
    unfold wilsonPlaquetteKernel
    have hexp : Real.exp (-(β + ε) * (1 - halfTrace g)) =
        Real.exp (-β * (1 - halfTrace g)) * Real.exp (-(ε * d g)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [d]; ring
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h1 := exp_le_one_add_add_half_sq_of_nonpos (show -(ε * d g) ≤ 0 by
      exact neg_nonpos.mpr (mul_nonneg hε.le (hd_nn g)))
    have h2 : (-(ε * d g)) ^ 2 / 2 ≤ 2 * ε ^ 2 := by
      have hdg : d g ≤ 2 := hd_le2 g
      have hdg0 : 0 ≤ d g := hd_nn g
      have hsq : (d g) ^ 2 ≤ 4 := by nlinarith
      nlinarith [sq_nonneg ε]
    linarith
  change (wilsonCharacterCoeff 0 (β + ε) / (ε * wilsonCharacterCoeff 0 β)) *
      ((wilsonCharacterCoeff 0 (β + ε))⁻¹ * wilsonPlaquetteKernel (β + ε) g -
        (wilsonCharacterCoeff 0 β)⁻¹ * wilsonPlaquetteKernel β g) ≤
    (halfTrace g - wilsonNormalizedCoeff 1 β + 2 * ε) *
      ((wilsonCharacterCoeff 0 β)⁻¹ * wilsonPlaquetteKernel β g)
  have hc0s_pos : 0 < wilsonCharacterCoeff 0 (β + ε) :=
    wilsonCharacterCoeff_zero_pos (by linarith)
  have hlhs_simp :
      (wilsonCharacterCoeff 0 (β + ε) / (ε * wilsonCharacterCoeff 0 β)) *
        ((wilsonCharacterCoeff 0 (β + ε))⁻¹ * wilsonPlaquetteKernel (β + ε) g -
          (wilsonCharacterCoeff 0 β)⁻¹ * wilsonPlaquetteKernel β g) =
      (wilsonPlaquetteKernel (β + ε) g -
        (wilsonCharacterCoeff 0 (β + ε) / wilsonCharacterCoeff 0 β) *
          wilsonPlaquetteKernel β g) / (ε * wilsonCharacterCoeff 0 β) := by
    field_simp [hc0_pos.ne', hc0s_pos.ne', hε.ne']
  rw [hlhs_simp, div_le_iff₀ (mul_pos hε hc0_pos)]
  have hratio_ge : 1 - ε * (1 - wilsonNormalizedCoeff 1 β) ≤
      wilsonCharacterCoeff 0 (β + ε) / wilsonCharacterCoeff 0 β :=
    (le_div_iff₀' hc0_pos).mpr hc0_shift_ge
  have hk_nn : 0 ≤ wilsonPlaquetteKernel β g := (Real.exp_pos _).le
  have hsub_le :
      wilsonPlaquetteKernel (β + ε) g -
          (wilsonCharacterCoeff 0 (β + ε) / wilsonCharacterCoeff 0 β) *
            wilsonPlaquetteKernel β g ≤
        wilsonPlaquetteKernel β g * (1 - ε * d g + 2 * ε ^ 2) -
          (1 - ε * (1 - wilsonNormalizedCoeff 1 β)) * wilsonPlaquetteKernel β g :=
    sub_le_sub hexp_ub (mul_le_mul_of_nonneg_right hratio_ge hk_nn)
  refine hsub_le.trans (le_of_eq ?_)
  dsimp only [d]
  field_simp [hc0_pos.ne']
  ring

private def translateConfigMeasurableEquiv {L : Fin 4 → ℕ} (a : Site4D L) :
    GaugeConfig 2 L ≃ᵐ GaugeConfig 2 L :=
  MeasurableEquiv.piCongrLeft (fun _ => SUN 2) (translateLinkEquiv a).symm

private theorem coe_translateConfigMeasurableEquiv {L : Fin 4 → ℕ} (a : Site4D L) :
    (translateConfigMeasurableEquiv a : GaugeConfig 2 L → GaugeConfig 2 L) =
      translateConfig (N := 2) a := by
  funext U e
  unfold translateConfigMeasurableEquiv translateConfig
  have h := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ => SUN 2) (translateLinkEquiv a).symm U (translateLinkEquiv a e)
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- **Unconditional 4D `SU(2)` Single-Plaquette Griffiths Expectation Lower Bound**:
On every periodic 4D torus `L : Fin 4 → ℕ`, every coupling `β ≥ 0`, and every oriented plaquette
`p : Plaquette4D L`,
`wilsonNormalizedCoeff 1 β ≤ ∫ U, ((plaquetteHolonomy U p).1.trace.re) / 2 ∂(wilsonMeasure 2 L β)`. -/
theorem su2_wilsonMeasure_plaquette_ge_normalizedCoeff
    (L : Fin 4 → ℕ) [hL : ∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 ≤ β)
    (p : Plaquette4D L) :
    wilsonNormalizedCoeff 1 β ≤
      ∫ U : GaugeConfig 2 L,
        ((plaquetteHolonomy U p).1.trace.re) / 2 ∂(wilsonMeasure 2 L β) := by
  rcases p with ⟨⟨x₀, μ₀, ν₀⟩, hμν⟩
  have htrans_pres : MeasurePreserving (translateConfigMeasurableEquiv x₀)
      (wilsonMeasure 2 L β) (wilsonMeasure 2 L β) := by
    rw [coe_translateConfigMeasurableEquiv]
    exact measurePreserving_wilsonMeasure_of_configHaar β
      (measurePreserving_translateConfig x₀) (wilsonAction_translateConfig β x₀)
  let z4 : Site4D L := fun _ => 0
  let p₀ : Plaquette4D L := ⟨(z4, μ₀, ν₀), hμν⟩
  have htrans_eq :
      (∫ U : GaugeConfig 2 L,
        ((plaquetteHolonomy U ⟨(x₀, μ₀, ν₀), hμν⟩).1.trace.re) / 2 ∂(wilsonMeasure 2 L β)) =
      ∫ U : GaugeConfig 2 L,
        halfTrace (plaquetteHolonomy U p₀) ∂(wilsonMeasure 2 L β) := by
    let G : GaugeConfig 2 L → ℝ := fun U => halfTrace (plaquetteHolonomy U p₀)
    have hpt : (fun U : GaugeConfig 2 L =>
        ((plaquetteHolonomy U ⟨(x₀, μ₀, ν₀), hμν⟩).1.trace.re) / 2) =
        G ∘ (translateConfigMeasurableEquiv x₀) := by
      funext U
      rw [Function.comp_apply, coe_translateConfigMeasurableEquiv]
      dsimp only [G, halfTrace, p₀]
      have hz : z4 + x₀ = x₀ := by funext α; exact zero_add (x₀ α)
      rw [plaquetteHolonomy_translateConfig, translatePlaquetteEquiv_mk, hz]
    rw [hpt]
    exact htrans_pres.integral_comp' G
  rw [htrans_eq]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne (L μ₀))
  let S : Fin 3 → ℕ := fun j => L (μ₀.succAbove j)
  have hS : ∀ j, NeZero (S j) := fun j => hL (μ₀.succAbove j)
  obtain ⟨sν, hsν⟩ := (finDirSplitEquiv μ₀).surjective ν₀
  rcases sν with j₀ | ⟨⟩
  swap
  · exfalso
    change μ₀ = ν₀ at hsν
    exact (ne_of_lt hμν) hsν
  have hν_eq : μ₀.succAbove j₀ = ν₀ := hsν
  have hlt_j0 : μ₀ < μ₀.succAbove j₀ := by rwa [hν_eq]
  let z3 : SiteD 3 S := fun _ => 0
  let e₀ : LinkD 3 S := (z3, j₀)
  have hsite0 : axisSiteEquiv μ₀ hk (0, z3) = z4 := by
    funext α
    refine Fin.succAboveCases μ₀ ?_ ?_ α
    · change μ₀.insertNth (α := fun α : Fin 4 => ZMod (L α)) (finZModEquiv hk 0) z3 μ₀ = 0
      rw [Fin.insertNth_apply_same, finZModEquiv_zero]
    · intro j
      change μ₀.insertNth (α := fun α : Fin 4 => ZMod (L α)) (finZModEquiv hk 0) z3 (μ₀.succAbove j) = 0
      rw [Fin.insertNth_apply_succAbove]
  have hp0_eq : axisPlaqEquiv μ₀ hk (Sum.inr (0, e₀)) = p₀ := by
    rw [axisPlaqEquiv_inr]
    apply Subtype.ext
    unfold orientPair
    rw [dite_eq_left_of_eq_true (eq_true hlt_j0)]
    exact Prod.ext hsite0 (Prod.ext rfl hν_eq)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  let μ_Ω : Measure (ConfigD 3 S) := configHaarD 3 S
  let μV : Measure (SiteD 3 S → SUN 2) := Measure.pi (fun _ => sunHaar 2)
  let μ_ωT : Measure (Fin (k + 1) → ConfigD 3 S) := Measure.pi (fun _ => μ_Ω)
  let μ_hT : Measure (Fin (k + 1) → SiteD 3 S → SUN 2) := Measure.pi (fun _ => μV)
  have hinc := su2_cyclic_cylinder_marked_increment_nonneg μ_Ω
    (continuous_normBoltzmannD 3 S β) (normBoltzmannD_nonneg 3 S hβ)
    Prod.fst (fun e => shiftSiteD e.1 e.2) (linkVal := id)
    (fun e => continuous_apply e) k e₀ hβ (by linarith : β ≤ β + ε)
  let K_step (t : Fin (k + 1)) (e : LinkD 3 S) : C(SUN 2, ℝ) :=
    if t = 0 ∧ e = e₀ then
      wilsonNormalizedKernelContinuous (β + ε) - wilsonNormalizedKernelContinuous β
    else
      wilsonNormalizedKernelContinuous β
  let F_inc : (Fin (k + 1) → ConfigD 3 S) × (Fin (k + 1) → SiteD 3 S → SUN 2) → ℝ :=
    fun q => ∏ t : Fin (k + 1), normBoltzmannD 3 S β (q.1 t) *
      ∏ e : LinkD 3 S, K_step t e
        (cylHolonomy Prod.fst (fun e' => shiftSiteD e'.1 e'.2) id q.1 q.2 t e)
  have hF_inc_cont : Continuous F_inc :=
    continuous_finsetProd _ fun t _ =>
      ((continuous_normBoltzmannD 3 S β).comp ((continuous_apply t).comp continuous_fst)).mul
        (continuous_finsetProd _ fun e _ =>
          (K_step t e).continuous.comp (continuous_cylHolonomy_pair t e))
  have hpres := measurePreserving_axisConfigEquiv μ₀ hk
  have hint_F_prod : Integrable F_inc (μ_ωT.prod μ_hT) :=
    hF_inc_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hinc_4d : 0 ≤ ∫ U : ConfigD 4 L, F_inc (axisConfigEquiv μ₀ hk U) ∂(configHaarD 4 L) := by
    rw [hpres.integral_comp' F_inc, MeasureTheory.integral_prod F_inc hint_F_prod]
    exact hinc
  have hc0_pos : 0 < wilsonCharacterCoeff 0 β := wilsonCharacterCoeff_zero_pos hβ
  have hc0s_pos : 0 < wilsonCharacterCoeff 0 (β + ε) :=
    wilsonCharacterCoeff_zero_pos (by linarith)
  let κ : ℝ := wilsonCharacterCoeff 0 (β + ε) / (ε * wilsonCharacterCoeff 0 β)
  have hκ_pos : 0 < κ := div_pos hc0s_pos (mul_pos hε hc0_pos)
  have hpt_le : ∀ U : ConfigD 4 L,
      κ * F_inc (axisConfigEquiv μ₀ hk U) ≤
        (halfTrace (plaquetteHolonomy U p₀) - wilsonNormalizedCoeff 1 β + 2 * ε) *
          normBoltzmannD 4 L β U := by
    intro U
    let q := axisConfigEquiv μ₀ hk U
    let g (t : Fin (k + 1)) (e : LinkD 3 S) : SUN 2 :=
      cylHolonomy Prod.fst (fun e' => shiftSiteD e'.1 e'.2) id q.1 q.2 t e
    have hg0 : g 0 e₀ = plaquetteHolonomy U p₀ := by
      rw [← hp0_eq]
      have htemp := plaqHolonomyD_axisPlaq_temporal μ₀ hk U 0 e₀
      have he0_snd : e₀.2 = j₀ := rfl
      simp only [he0_snd, hlt_j0, ↓reduceIte] at htemp
      exact htemp.symm
    let R : ℝ :=
      (∏ t ∈ Finset.univ.erase (0 : Fin (k + 1)),
        (normBoltzmannD 3 S β (q.1 t) *
          ∏ e : LinkD 3 S, wilsonNormalizedKernelContinuous β (g t e))) *
      (normBoltzmannD 3 S β (q.1 0) *
        ∏ e ∈ Finset.univ.erase e₀, wilsonNormalizedKernelContinuous β (g 0 e))
    have hrest_nn : 0 ≤ R := by
      refine mul_nonneg (Finset.prod_nonneg fun t _ => mul_nonneg
          (normBoltzmannD_nonneg 3 S hβ _)
          (Finset.prod_nonneg fun e _ => wilsonNormalizedKernelContinuous_nonneg hβ _))
        (mul_nonneg (normBoltzmannD_nonneg 3 S hβ _)
          (Finset.prod_nonneg fun e _ => wilsonNormalizedKernelContinuous_nonneg hβ _))
    have hF_fac : F_inc q = (K_step 0 e₀ (g 0 e₀)) * R := by
      dsimp only [F_inc, R]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (k + 1)))]
      rw [← Finset.mul_prod_erase Finset.univ (fun e => K_step 0 e (g 0 e)) (Finset.mem_univ e₀)]
      have her_t :
          (∏ t ∈ Finset.univ.erase (0 : Fin (k + 1)),
            (normBoltzmannD 3 S β (q.1 t) * ∏ e : LinkD 3 S, K_step t e (g t e))) =
          ∏ t ∈ Finset.univ.erase (0 : Fin (k + 1)),
            (normBoltzmannD 3 S β (q.1 t) *
              ∏ e : LinkD 3 S, wilsonNormalizedKernelContinuous β (g t e)) := by
        refine Finset.prod_congr rfl fun t ht => congrArg (normBoltzmannD 3 S β (q.1 t) * ·) ?_
        refine Finset.prod_congr rfl fun e _ => ?_
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
        simp [K_step, ht0]
      have her_e :
          (∏ e ∈ Finset.univ.erase e₀, K_step 0 e (g 0 e)) =
          ∏ e ∈ Finset.univ.erase e₀, wilsonNormalizedKernelContinuous β (g 0 e) := by
        refine Finset.prod_congr rfl fun e he => ?_
        have he0 : e ≠ e₀ := (Finset.mem_erase.mp he).1
        simp [K_step, he0]
      rw [her_t, her_e]
      ring
    have hnorm_fac : normBoltzmannD 4 L β U = (wilsonNormalizedKernelContinuous β (g 0 e₀)) * R := by
      rw [normBoltzmannD_eq_axisCylinder μ₀ hk β U]
      dsimp only [q, g, R]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (k + 1)))]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun e => wilsonNormalizedKernelContinuous β (g 0 e)) (Finset.mem_univ e₀)]
      ring
    have hK0 : K_step 0 e₀ (g 0 e₀) =
        wilsonNormalizedKernelContinuous (β + ε) (g 0 e₀) -
          wilsonNormalizedKernelContinuous β (g 0 e₀) := by
      simp [K_step]
    change κ * F_inc q ≤ _
    rw [hF_fac, hnorm_fac, ← mul_assoc κ,
      ← mul_assoc (halfTrace (plaquetteHolonomy U p₀) - wilsonNormalizedCoeff 1 β + 2 * ε), hK0]
    refine mul_le_mul_of_nonneg_right ?_ hrest_nn
    rw [hg0]
    exact wilsonNormalizedKernel_increment_le hβ hε (plaquetteHolonomy U p₀)
  have hint_comp : Integrable (fun U : ConfigD 4 L => F_inc (axisConfigEquiv μ₀ hk U))
      (configHaarD 4 L) :=
    (hpres.integrable_comp_emb (axisConfigEquiv μ₀ hk).measurableEmbedding).mpr hint_F_prod
  have hint_lhs : Integrable (fun U : ConfigD 4 L => κ * F_inc (axisConfigEquiv μ₀ hk U))
      (configHaarD 4 L) := hint_comp.const_mul κ
  have hint_rhs : Integrable (fun U : ConfigD 4 L =>
      (halfTrace (plaquetteHolonomy U p₀) - wilsonNormalizedCoeff 1 β + 2 * ε) *
        normBoltzmannD 4 L β U) (configHaarD 4 L) :=
    ((((continuous_halfTrace.comp (continuous_plaquetteHolonomy p₀)).sub continuous_const).add
      continuous_const).mul (continuous_normBoltzmannD 4 L β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hmono_int :
      0 ≤ ∫ U : GaugeConfig 2 L,
            (halfTrace (plaquetteHolonomy U p₀) - wilsonNormalizedCoeff 1 β + 2 * ε) *
              normBoltzmannD 4 L β U ∂(configHaar 2 L) := by
    have h0 : 0 ≤ ∫ U : ConfigD 4 L, κ * F_inc (axisConfigEquiv μ₀ hk U) ∂(configHaarD 4 L) := by
      rw [integral_const_mul]
      exact mul_nonneg hκ_pos.le hinc_4d
    exact h0.trans (integral_mono hint_lhs hint_rhs hpt_le)
  have hZ_pos : 0 < partitionFunction 2 L β := partitionFunction_pos 2 L β
  have hscale_pos : 0 < (wilsonCharacterCoeff 0 β) ^ (Fintype.card (Plaquette4D L)) /
      partitionFunction 2 L β := div_pos (pow_pos hc0_pos _) hZ_pos
  have hscaled := mul_nonneg hscale_pos.le hmono_int
  have hrew_wm :
      ((wilsonCharacterCoeff 0 β) ^ (Fintype.card (Plaquette4D L)) / partitionFunction 2 L β) *
        (∫ U : GaugeConfig 2 L,
          (halfTrace (plaquetteHolonomy U p₀) - wilsonNormalizedCoeff 1 β + 2 * ε) *
            normBoltzmannD 4 L β U ∂(configHaar 2 L)) =
      ∫ U : GaugeConfig 2 L,
        (halfTrace (plaquetteHolonomy U p₀) - wilsonNormalizedCoeff 1 β + 2 * ε)
          ∂(wilsonMeasure 2 L β) := by
    rw [integral_wilsonMeasure]
    unfold wilsonExpectation
    rw [← integral_const_mul]
    have hnum :
        (∫ U : GaugeConfig 2 L,
          ((wilsonCharacterCoeff 0 β) ^ (Fintype.card (Plaquette4D L)) /
              partitionFunction 2 L β) *
            ((halfTrace (plaquetteHolonomy U p₀) - wilsonNormalizedCoeff 1 β + 2 * ε) *
              normBoltzmannD 4 L β U) ∂(configHaar 2 L)) =
        (partitionFunction 2 L β)⁻¹ *
          ∫ U : GaugeConfig 2 L,
            (halfTrace (plaquetteHolonomy U p₀) - wilsonNormalizedCoeff 1 β + 2 * ε) *
              boltzmannWeight β U ∂(configHaar 2 L) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      dsimp only
      rw [normBoltzmannD_four_eq L β U]
      have hpow_ne : (wilsonCharacterCoeff 0 β) ^ (Fintype.card (Plaquette4D L)) ≠ 0 :=
        (pow_pos hc0_pos _).ne'
      have hinv_pow : ((wilsonCharacterCoeff 0 β)⁻¹) ^ (Fintype.card (Plaquette4D L)) =
          ((wilsonCharacterCoeff 0 β) ^ (Fintype.card (Plaquette4D L)))⁻¹ := inv_pow _ _
      rw [hinv_pow]
      field_simp [hpow_ne, hZ_pos.ne']
    rw [hnum, div_eq_inv_mul]
  rw [hrew_wm] at hscaled
  have : IsProbabilityMeasure (wilsonMeasure 2 L β) := instIsProbabilityMeasureWilsonMeasure 2 L β
  have hi_ht : Integrable (fun U : GaugeConfig 2 L => halfTrace (plaquetteHolonomy U p₀))
      (wilsonMeasure 2 L β) :=
    (continuous_halfTrace.comp (continuous_plaquetteHolonomy p₀)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hexp_lin :
      (∫ U : GaugeConfig 2 L,
        (halfTrace (plaquetteHolonomy U p₀) - wilsonNormalizedCoeff 1 β + 2 * ε)
          ∂(wilsonMeasure 2 L β)) =
      (∫ U : GaugeConfig 2 L, halfTrace (plaquetteHolonomy U p₀) ∂(wilsonMeasure 2 L β)) -
        wilsonNormalizedCoeff 1 β + δ := by
    have h2e : 2 * ε = δ := by dsimp only [ε]; ring
    have hi_sub : Integrable (fun U : GaugeConfig 2 L =>
        halfTrace (plaquetteHolonomy U p₀) - wilsonNormalizedCoeff 1 β) (wilsonMeasure 2 L β) :=
      hi_ht.sub (integrable_const (wilsonNormalizedCoeff 1 β))
    calc
      (∫ U : GaugeConfig 2 L,
          ((halfTrace (plaquetteHolonomy U p₀) - wilsonNormalizedCoeff 1 β) + 2 * ε)
            ∂(wilsonMeasure 2 L β))
          = (∫ U : GaugeConfig 2 L,
              (halfTrace (plaquetteHolonomy U p₀) - wilsonNormalizedCoeff 1 β)
                ∂(wilsonMeasure 2 L β)) +
              ∫ _U : GaugeConfig 2 L, (2 * ε) ∂(wilsonMeasure 2 L β) :=
            integral_add hi_sub (integrable_const (2 * ε))
      _ = (∫ U : GaugeConfig 2 L, halfTrace (plaquetteHolonomy U p₀) ∂(wilsonMeasure 2 L β)) -
            (∫ _U : GaugeConfig 2 L, wilsonNormalizedCoeff 1 β ∂(wilsonMeasure 2 L β)) +
            ∫ _U : GaugeConfig 2 L, (2 * ε) ∂(wilsonMeasure 2 L β) := by
            rw [integral_sub hi_ht (integrable_const (wilsonNormalizedCoeff 1 β))]
      _ = (∫ U : GaugeConfig 2 L, halfTrace (plaquetteHolonomy U p₀) ∂(wilsonMeasure 2 L β)) -
            wilsonNormalizedCoeff 1 β + δ := by
            simp [h2e]
  linarith

/-- **Unconditional Two-Sided 4D `SU(2)` Wilson Action Density Sandwich on `Lattice4DWilson`**:
Combining the 4D `SU(2)` Dyson–Schwinger global action lower bound (`su2_wilsonMeasure_action_ge`)
with the unconditional single-plaquette Griffiths floor (`su2_wilsonMeasure_plaquette_ge_normalizedCoeff`)
gives, for every periodic 4D torus `L` (`∀ μ, 2 ≤ L μ`) and every `β ≥ 0`:
`|Plaquette4D L| / (1 + 4 * β) ≤ ∫ S_W(1, U) ∂μ_{L,β} ≤ (1 - q₁(β)) * |Plaquette4D L|`. -/
theorem su2_wilsonMeasure_action_sandwich
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hge2 : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 ≤ β) :
    (Fintype.card (Plaquette4D L) : ℝ) / (1 + 4 * β) ≤
        ∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β) ∧
      ∫ U, wilsonAction 1 U ∂(wilsonMeasure 2 L β) ≤
        (1 - wilsonNormalizedCoeff 1 β) * (Fintype.card (Plaquette4D L) : ℝ) := by
  refine ⟨su2_wilsonMeasure_action_ge hge2 hβ, ?_⟩
  have : IsProbabilityMeasure (wilsonMeasure 2 L β) := instIsProbabilityMeasureWilsonMeasure 2 L β
  let f (p : Plaquette4D L) (U : GaugeConfig 2 L) : ℝ :=
    1 - halfTrace (plaquetteHolonomy U p)
  have hf_cont : ∀ p : Plaquette4D L, Continuous (f p) := fun p =>
    continuous_const.sub (continuous_halfTrace.comp (continuous_plaquetteHolonomy p))
  have hpt : (fun U : GaugeConfig 2 L => wilsonAction 1 U) =
      fun U => ∑ p : Plaquette4D L, f p U := by
    funext U
    unfold wilsonAction f halfTrace
    simp
  rw [hpt, integral_finsetSum Finset.univ fun p _ =>
    (hf_cont p).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  calc
    (∑ p : Plaquette4D L, ∫ U : GaugeConfig 2 L, f p U ∂(wilsonMeasure 2 L β))
        ≤ ∑ _p : Plaquette4D L, (1 - wilsonNormalizedCoeff 1 β) := by
          refine Finset.sum_le_sum fun p _ => ?_
          dsimp only [f]
          have hi : Integrable (fun U : GaugeConfig 2 L =>
              halfTrace (plaquetteHolonomy U p)) (wilsonMeasure 2 L β) :=
            (continuous_halfTrace.comp (continuous_plaquetteHolonomy p)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [integral_sub (integrable_const _) hi]
          simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
            one_mul]
          have hp := su2_wilsonMeasure_plaquette_ge_normalizedCoeff L hβ p
          change wilsonNormalizedCoeff 1 β ≤
            ∫ U : GaugeConfig 2 L, halfTrace (plaquetteHolonomy U p) ∂(wilsonMeasure 2 L β) at hp
          linarith
    _ = (1 - wilsonNormalizedCoeff 1 β) * (Fintype.card (Plaquette4D L) : ℝ) := by
          simp; ring

end UnconditionalTorusPartitionAndGriffiths

/-! ## Section 2: Certified `SU(2)` Crossover Bessel Constants & Uniform Occupation-Slope Floor -/

/-- Exact kernel-checked enclosure `wilsonNormalizedCoeff 1 (26/25) ∈ [0.24902, 0.24903]` at `β = 1.04`. -/
theorem su2_wilsonNormalizedCoeff_one_at_104 :
    wilsonNormalizedCoeff 1 (26 / 25 : ℝ) ∈
      Icc ((24902 : ℝ) / 100000) ((24903 : ℝ) / 100000) := by
  have h := wilsonNormalizedCoeff_mem_checkedInterval (x := (26 / 25 : ℚ))
    (y := (26 / 25 : ℚ)) (l := (24902 / 100000 : ℚ)) (u := (24903 / 100000 : ℚ))
    (by norm_num) 8 1 (β := ((26 / 25 : ℚ) : ℝ)) ⟨le_rfl, le_rfl⟩
    (by decide +kernel) (by decide +kernel)
  simpa using h

/-- For every coupling `β ≥ 26 / 25 = 1.04` across the entire crossover and weak-coupling bridge,
`249 / 1000 < wilsonNormalizedCoeff 1 β`. -/
theorem su2_wilsonNormalizedCoeff_one_gt_249_of_ge_104 {β : ℝ} (hβ : (26 : ℝ) / 25 ≤ β) :
    (249 : ℝ) / 1000 < wilsonNormalizedCoeff 1 β := by
  have hbase : (249 : ℝ) / 1000 < wilsonNormalizedCoeff 1 (26 / 25 : ℝ) := by
    have hlow := su2_wilsonNormalizedCoeff_one_at_104.1
    linarith
  rcases eq_or_lt_of_le hβ with rfl | hgt
  · exact hbase
  · have hmono := wilsonNormalizedCoeff_strictMono 1 (by decide)
      (show (26 / 25 : ℝ) ∈ Ioi (0 : ℝ) by norm_num)
      (show β ∈ Ioi (0 : ℝ) by simp only [mem_Ioi]; linarith) hgt
    exact hbase.trans hmono

/-- For every coupling `β ≥ 26 / 25 = 1.04`, every single oriented plaquette expectation on any
periodic 4D `SU(2)` Wilson torus strictly exceeds `0.249`. -/
theorem su2_wilsonMeasure_plaquette_gt_249_of_ge_104
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : (26 : ℝ) / 25 ≤ β)
    (p : Plaquette4D L) :
    (249 : ℝ) / 1000 <
      ∫ U : GaugeConfig 2 L,
        ((plaquetteHolonomy U p).1.trace.re) / 2 ∂(wilsonMeasure 2 L β) :=
  (su2_wilsonNormalizedCoeff_one_gt_249_of_ge_104 hβ).trans_le
    (su2_wilsonMeasure_plaquette_ge_normalizedCoeff L (by linarith) p)

/-- Exact kernel-checked spin-1 (`m = 2`) enclosure at `β = 1.04`, certifying that all `240`
minimal spatial spin-1 four-cycles on `4³` have total trace norm `240 * 9 * q₂(1.04)⁴ < 0.00688`. -/
theorem su2_spin1_fourCycle_trace_lt_688_at_104 :
    wilsonNormalizedCoeff 2 (26 / 25 : ℝ) ∈
      Icc ((4222 : ℝ) / 100000) ((4223 : ℝ) / 100000) ∧
    240 * 9 * (wilsonNormalizedCoeff 2 (26 / 25 : ℝ)) ^ 4 < (688 : ℝ) / 100000 := by
  have hmem : wilsonNormalizedCoeff 2 (26 / 25 : ℝ) ∈
      Icc ((4222 : ℝ) / 100000) ((4223 : ℝ) / 100000) := by
    have h := wilsonNormalizedCoeff_mem_checkedInterval (x := (26 / 25 : ℚ))
      (y := (26 / 25 : ℚ)) (l := (4222 / 100000 : ℚ)) (u := (4223 / 100000 : ℚ))
      (by norm_num) 8 2 (β := ((26 / 25 : ℚ) : ℝ)) ⟨le_rfl, le_rfl⟩
      (by decide +kernel) (by decide +kernel)
    simpa using h
  refine ⟨hmem, ?_⟩
  have hnn : 0 ≤ wilsonNormalizedCoeff 2 (26 / 25 : ℝ) := by linarith [hmem.1]
  have hpow : (wilsonNormalizedCoeff 2 (26 / 25 : ℝ)) ^ 4 ≤ ((4223 : ℝ) / 100000) ^ 4 :=
    pow_le_pow_left₀ hnn hmem.2 4
  have hnum : (240 : ℝ) * 9 * ((4223 : ℝ) / 100000) ^ 4 < (688 : ℝ) / 100000 := by norm_num
  linarith

/-- Exact Bessel three-term logarithmic-slope identity: for every `m ∈ ℕ` and `β > 0`,
`((I_m(β) + I_{m+2}(β)) / (2 I_{m+1}(β))) - ((I_0(β) + I_2(β)) / (2 I_1(β))) =
  m / β + adjacentRatio (m + 1) β - adjacentRatio 1 β`. -/
theorem su2_bessel_logSlope_eq_adjacentRatio (m : ℕ) {β : ℝ} (hβ : 0 < β) :
    ((modifiedBesselI m β + modifiedBesselI (m + 2) β) / (2 * modifiedBesselI (m + 1) β)) -
      ((modifiedBesselI 0 β + modifiedBesselI 2 β) / (2 * modifiedBesselI 1 β)) =
    (m : ℝ) / β + adjacentRatio (m + 1) β - adjacentRatio 1 β := by
  have hIm_pos : 0 < modifiedBesselI (m + 1) β := modifiedBesselI_pos (m + 1) hβ
  have hI1_pos : 0 < modifiedBesselI 1 β := modifiedBesselI_pos 1 hβ
  have h3m := modifiedBesselI_three_term m β
  have h30 := modifiedBesselI_three_term 0 β
  have hadj_m := modifiedBesselI_succ_eq_adjacent (m + 1) hβ
  have hadj_0 := modifiedBesselI_succ_eq_adjacent 1 hβ
  have hterm_m : (modifiedBesselI m β + modifiedBesselI (m + 2) β) / (2 * modifiedBesselI (m + 1) β) =
      ((m + 1 : ℕ) : ℝ) / β + adjacentRatio (m + 1) β := by
    have hsum : β * (modifiedBesselI m β + modifiedBesselI (m + 2) β) =
        2 * (((m + 1 : ℕ) : ℝ) + β * adjacentRatio (m + 1) β) * modifiedBesselI (m + 1) β := by
      nlinarith [h3m, hadj_m]
    field_simp [hIm_pos.ne', hβ.ne']
    linarith
  have hterm_0 : (modifiedBesselI 0 β + modifiedBesselI 2 β) / (2 * modifiedBesselI 1 β) =
      (1 : ℝ) / β + adjacentRatio 1 β := by
    have hsum0 : β * (modifiedBesselI 0 β + modifiedBesselI 2 β) =
        2 * (1 + β * adjacentRatio 1 β) * modifiedBesselI 1 β := by
      push_cast at h30
      nlinarith [h30, hadj_0]
    field_simp [hI1_pos.ne', hβ.ne']
    linarith
  rw [hterm_m, hterm_0]
  push_cast
  ring

/-- **Uniform `SU(2)` Bessel Logarithmic Occupation-Slope Floor on `[1.04, 1.10]`**:
For every positive spin `m ≥ 1` and every `β ∈ [26 / 25, 11 / 10]`,
`81 / 100 < (m : ℝ) / β + adjacentRatio (m + 1) β - adjacentRatio 1 β`. -/
theorem su2_normalizedCoeff_logSlope_gt_81_on_104_110 {m : ℕ} (hm : 1 ≤ m)
    {β : ℝ} (hβ : β ∈ Icc ((26 : ℝ) / 25) ((11 : ℝ) / 10)) :
    (81 : ℝ) / 100 < (m : ℝ) / β + adjacentRatio (m + 1) β - adjacentRatio 1 β := by
  have hb_low : (26 : ℝ) / 25 ≤ β := hβ.1
  have hb_high : β ≤ (11 : ℝ) / 10 := hβ.2
  have hb_pos : 0 < β := by linarith
  by_cases hm2 : 2 ≤ m
  · have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hdiv : (20 : ℝ) / 11 ≤ (m : ℝ) / β := by
      rw [div_le_div_iff₀ (by norm_num) hb_pos]
      nlinarith
    have hadj_pos : 0 < adjacentRatio (m + 1) β := adjacentRatio_pos (m + 1) hb_pos
    have hadj1_lt : adjacentRatio 1 β < 1 := adjacentRatio_lt_one 1 β
    linarith
  · have hm_eq : m = 1 := by omega
    subst hm_eq
    push_cast
    have hr4_pos : 0 < adjacentRatio 4 β := adjacentRatio_pos 4 hb_pos
    have hr3_lt : adjacentRatio 3 β < (11 : ℝ) / 80 := by
      rw [adjacentRatio_eq_cf 3]
      push_cast
      have hden3 : (8 : ℝ) < 2 * (3 + 1) + β * adjacentRatio 4 β := by nlinarith
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have hr3_pos : 0 < adjacentRatio 3 β := adjacentRatio_pos 3 hb_pos
    have hr2_gt : (1 : ℝ) / 6 < adjacentRatio 2 β := by
      rw [adjacentRatio_eq_cf 2]
      push_cast
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    have hr1_lt : adjacentRatio 1 β < (165 : ℝ) / 626 := by
      rw [adjacentRatio_eq_cf 1]
      push_cast
      have hden1_gt : (313 : ℝ) / 75 < (2 : ℝ) * (1 + 1) + β * adjacentRatio 2 β := by
        nlinarith
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    have hinv_ge : (10 : ℝ) / 11 ≤ (1 : ℝ) / β := by
      rw [div_le_div_iff₀ (by norm_num) hb_pos]
      linarith
    linarith

/-! ## Section 3: Operator-Theoretic Crossover Doubling & Hadamard-Square Dressing Theorems -/

section CrossoverDoublingOperators

/-- Pointwise (Hadamard / Schur) product of two real matrices, representing disconnected multi-strand
loop pair kernels `(A ∘ B)(ω, ω') = A(ω, ω') B(ω, ω')`. -/
def hadamardProd {ι : Type*} (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => A i j * B i j)

/-- **Hadamard-Product Frobenius Norm Bound**:
If `|A_{ij}| ≤ M` (`M ≥ 0`), then `‖A ∘ B‖_F² = Tr((A ∘ B)ᵀ (A ∘ B)) ≤ M² Tr(Bᵀ B)`. -/
theorem hadamardProd_frobenius_le_maxEntry_mul {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℝ) {M : ℝ} (_hM : 0 ≤ M) (hA : ∀ i j, |A i j| ≤ M) :
    ((hadamardProd A B)ᵀ * (hadamardProd A B)).trace ≤ M ^ 2 * (Bᵀ * B).trace := by
  simp only [hadamardProd, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  have hsqA : (A i j) ^ 2 ≤ M ^ 2 :=
    sq_le_sq.mpr ((hA i j).trans (le_abs_self M))
  have hrew : (A i j * B i j) * (A i j * B i j) = (A i j) ^ 2 * (B i j * B i j) := by ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hsqA (mul_self_nonneg (B i j))

/-- **Symmetric Hadamard-Product Schur Operator-Norm Bound**:
If `A` and `B` are symmetric, `∀ i, ∑ j, |A i j| ≤ R_A`, and `∀ i j, |B i j| ≤ M_B` (`0 ≤ M_B`),
then `|x ⬝ᵥ ((A ∘ B) *ᵥ x)| ≤ (M_B * R_A) * (x ⬝ᵥ x)` for every vector `x : ι → ℝ`. -/
theorem hadamardProd_quad_abs_le {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hAsym : A.IsSymm) (hBsym : B.IsSymm)
    {R_A M_B : ℝ} (hMB : 0 ≤ M_B)
    (hrowA : ∀ i : ι, (∑ j : ι, |A i j|) ≤ R_A)
    (hmaxB : ∀ i j : ι, |B i j| ≤ M_B) (x : ι → ℝ) :
    |x ⬝ᵥ ((hadamardProd A B) *ᵥ x)| ≤ (M_B * R_A) * (x ⬝ᵥ x) := by
  have hrowH : ∀ i : ι, (∑ j : ι, |A i j * B i j|) ≤ M_B * R_A := by
    intro i
    calc
      (∑ j : ι, |A i j * B i j|)
          = ∑ j : ι, |B i j| * |A i j| := by
            refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, mul_comm]
      _ ≤ ∑ j : ι, M_B * |A i j| :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hmaxB i j) (abs_nonneg _)
      _ = M_B * ∑ j : ι, |A i j| := (Finset.mul_sum _ _ _).symm
      _ ≤ M_B * R_A := mul_le_mul_of_nonneg_left (hrowA i) hMB
  have hcolH : ∀ j : ι, (∑ i : ι, |A i j * B i j|) ≤ M_B * R_A := by
    intro j
    have heq : (∑ i : ι, |A i j * B i j|) = ∑ i : ι, |A j i * B j i| := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : A i j = A j i := by simpa [Matrix.transpose_apply] using congrFun (congrFun hAsym j) i
      have h2 : B i j = B j i := by simpa [Matrix.transpose_apply] using congrFun (congrFun hBsym j) i
      rw [h1, h2]
    rw [heq]
    exact hrowH j
  have hexp : x ⬝ᵥ ((hadamardProd A B) *ᵥ x) =
      ∑ i : ι, ∑ j : ι, x i * (A i j * B i j) * x j := by
    simp only [dotProduct, Matrix.mulVec, hadamardProd, Matrix.of_apply, Finset.mul_sum, mul_assoc]
  rw [hexp]
  calc
    |∑ i : ι, ∑ j : ι, x i * (A i j * B i j) * x j|
        ≤ ∑ i : ι, ∑ j : ι, |x i * (A i j * B i j) * x j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ∑ j : ι, |A i j * B i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have h1 : |x i * (A i j * B i j) * x j| = |A i j * B i j| * (|x i| * |x j|) := by
            rw [abs_mul, abs_mul]; ring
          rw [h1]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
          have hsq_abs : |x i| ^ 2 = x i ^ 2 ∧ |x j| ^ 2 = x j ^ 2 := ⟨sq_abs _, sq_abs _⟩
          nlinarith
    _ = ((∑ i : ι, x i ^ 2 * (∑ j : ι, |A i j * B i j|)) +
          (∑ j : ι, x j ^ 2 * (∑ i : ι, |A i j * B i j|))) / 2 := by
          have hsplit : ∀ (i j : ι),
              |A i j * B i j| * ((x i ^ 2 + x j ^ 2) / 2) =
                (x i ^ 2 * |A i j * B i j| + x j ^ 2 * |A i j * B i j|) / 2 := fun _ _ => by ring
          simp_rw [hsplit, ← Finset.sum_div, Finset.sum_add_distrib]
          congr 1
          congr 1
          · refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ (((∑ i : ι, x i ^ 2 * (M_B * R_A)) + (∑ j : ι, x j ^ 2 * (M_B * R_A))) / 2) := by
          refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)
          · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrowH i) (sq_nonneg _)
          · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcolH j) (sq_nonneg _)
    _ = (M_B * R_A) * (x ⬝ᵥ x) := by
          simp only [dotProduct, ← Finset.sum_mul, sq]
          ring

/-- **`t = 2` Block-Schur Fourth-Moment Drift-Cancellation Theorem**:
Decomposing any symmetric transfer operator into its ground-mode expectation `a = ⟨1, C 1⟩`,
off-constant drift norm `r = ‖P C 1‖`, drift-aligned fluctuation `b_v`, and orthogonal fluctuation
moments `S2_perp ≥ 0`, `S4_perp ≥ 0`, the fourth-moment discrepancy `Tr(C²)² - Tr(C⁴)` cancels the
leading `a⁴ + 4 a² r²` drift terms identically, leaving only quartic/cross residuals. -/
theorem blockSchur_fourthMoment_drift_cancellation (a r b_v S2_perp S4_perp : ℝ)
    (hS4 : 0 ≤ S4_perp) :
    let trC2 := a ^ 2 + 2 * r ^ 2 + (b_v ^ 2 + S2_perp)
    let trC4 := (a ^ 2 + r ^ 2) ^ 2 + 2 * (a * r + b_v * r) ^ 2 +
      ((r ^ 2 + b_v ^ 2) ^ 2 + S4_perp)
    trC2 ^ 2 - trC4 =
      2 * r ^ 4 - 4 * a * b_v * r ^ 2 - 4 * b_v ^ 2 * r ^ 2 +
        2 * (a ^ 2 + 2 * r ^ 2) * (b_v ^ 2 + S2_perp) +
        (b_v ^ 2 + S2_perp) ^ 2 - (b_v ^ 4 + S4_perp) ∧
    trC2 ^ 2 - trC4 ≤
      2 * r ^ 4 + 4 * |a| * |b_v| * r ^ 2 +
        2 * (a ^ 2 + 2 * r ^ 2) * (b_v ^ 2 + S2_perp) + (b_v ^ 2 + S2_perp) ^ 2 := by
  intro trC2 trC4
  have hid :
      trC2 ^ 2 - trC4 =
        2 * r ^ 4 - 4 * a * b_v * r ^ 2 - 4 * b_v ^ 2 * r ^ 2 +
          2 * (a ^ 2 + 2 * r ^ 2) * (b_v ^ 2 + S2_perp) +
          (b_v ^ 2 + S2_perp) ^ 2 - (b_v ^ 4 + S4_perp) := by
    dsimp only [trC2, trC4]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hab : -(a * b_v) ≤ |a| * |b_v| := by
    rw [← abs_mul]
    exact neg_le_abs (a * b_v)
  have hcross : - (4 * a * b_v * r ^ 2) ≤ 4 * |a| * |b_v| * r ^ 2 := by
    nlinarith [sq_nonneg r, hab]
  have hbv2 : 0 ≤ 4 * b_v ^ 2 * r ^ 2 := by positivity
  have hbv4 : 0 ≤ b_v ^ 4 := by positivity
  linarith

/-- **Unconditional `t = 3` Near-Cube Cubic Trace Excess Theorem**:
For any `2 × 2` ground-plus-drift block `[[a, r], [r, b]]` (`r : ℝ`) coupled to arbitrary real
orthogonal eigenvalues `μ : κ → ℝ` (with NO spectral positivity assumption on `a, b, μ k`), the
two block eigenvalues `λ_± = (a + b ± √((a - b)² + 4 r²)) / 2` satisfy
`Tr(T³) - √(Tr(T⁶)) ≤ b³ + ∑ k, (μ k)³ = Tr((P T P)³)`. -/
theorem twoMode_cubic_excess_le_centered_trCube {κ : Type*} [Fintype κ]
    (a r b : ℝ) (μ : κ → ℝ) :
    let δ := Real.sqrt ((a - b) ^ 2 + 4 * r ^ 2)
    let lam_plus := (a + b + δ) / 2
    let lam_minus := (a + b - δ) / 2
    let trT3 := lam_plus ^ 3 + lam_minus ^ 3 + ∑ k : κ, (μ k) ^ 3
    let trT6 := lam_plus ^ 6 + lam_minus ^ 6 + ∑ k : κ, (μ k) ^ 6
    trT3 = a ^ 3 + 3 * a * r ^ 2 + 3 * b * r ^ 2 + b ^ 3 + ∑ k : κ, (μ k) ^ 3 ∧
      trT3 - Real.sqrt trT6 ≤ b ^ 3 + ∑ k : κ, (μ k) ^ 3 := by
  intro δ lam_plus lam_minus trT3 trT6
  have hδ_sq : δ ^ 2 = (a - b) ^ 2 + 4 * r ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hcube : lam_plus ^ 3 + lam_minus ^ 3 = a ^ 3 + 3 * a * r ^ 2 + 3 * b * r ^ 2 + b ^ 3 := by
    have hraw : lam_plus ^ 3 + lam_minus ^ 3 = ((a + b) ^ 3 + 3 * (a + b) * δ ^ 2) / 4 := by
      dsimp only [lam_plus, lam_minus]
      ring
    rw [hraw, hδ_sq]
    ring
  refine ⟨by dsimp only [trT3]; linarith, ?_⟩
  have hδ_ge : a - b ≤ δ := by
    have h1 : (a - b) ^ 2 ≤ (a - b) ^ 2 + 4 * r ^ 2 := by nlinarith [sq_nonneg r]
    have h2 : |a - b| ≤ δ := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h1
    exact (le_abs_self _).trans h2
  have hminus_le : lam_minus ≤ b := by
    dsimp only [lam_minus]
    linarith
  have hminus_cube : lam_minus ^ 3 ≤ b ^ 3 := by
    have hdiff : b ^ 3 - lam_minus ^ 3 =
        (b - lam_minus) * ((b + lam_minus / 2) ^ 2 + (3 / 4) * lam_minus ^ 2) := by ring
    have hfac : 0 ≤ (b + lam_minus / 2) ^ 2 + (3 / 4) * lam_minus ^ 2 := by positivity
    nlinarith
  have hplus_le : lam_plus ^ 3 ≤ Real.sqrt trT6 := by
    by_cases hp : lam_plus ≤ 0
    · have hp3 : lam_plus ^ 3 ≤ 0 := by
        have hsq : 0 ≤ lam_plus ^ 2 := sq_nonneg _
        nlinarith
      exact hp3.trans (Real.sqrt_nonneg _)
    · push Not at hp
      have hp3_nn : 0 ≤ lam_plus ^ 3 := by positivity
      rw [← Real.sqrt_sq hp3_nn]
      refine Real.sqrt_le_sqrt ?_
      dsimp only [trT6]
      have h6_nn : 0 ≤ lam_minus ^ 6 := even_iff_two_dvd.mpr ⟨3, by norm_num⟩ |>.pow_nonneg _
      have hsum6_nn : 0 ≤ ∑ k : κ, (μ k) ^ 6 := Finset.sum_nonneg fun k _ =>
        (even_iff_two_dvd.mpr ⟨3, by norm_num⟩).pow_nonneg _
      have hpow6 : (lam_plus ^ 3) ^ 2 = lam_plus ^ 6 := by ring
      linarith
  dsimp only [trT3]
  linarith

end CrossoverDoublingOperators

/-! ## Section 4: Perturbed-Ball Structural Audit (`RT-45`) & Posterior-Band Square-Root Stability -/

section PerturbedBallAndPosteriorStability

/-- **Posterior-Band Optimal Square-Root Stability Theorem** (`posterior-band-stability.md`):
Whenever `J_P ≥ 0`, `J_Q ≥ 0`, and `BC ∈ [0, 1]` satisfy the convex-mixture variance dominance
`(r - r²) J_Q ≤ (1 - r) J_P + 2 r (1 - BC²)` across `r ∈ (0, 1)`, optimizing the mixture weight
yields `√J_Q ≤ √J_P + √(2 (1 - BC²))`. -/
theorem posterior_band_sqrt_stability {J_P J_Q BC : ℝ}
    (hJP : 0 ≤ J_P) (_hJQ : 0 ≤ J_Q) (_hBC0 : 0 ≤ BC) (hBC1 : BC ≤ 1)
    (hmix : ∀ r ∈ Ioo (0 : ℝ) 1, (r - r ^ 2) * J_Q ≤ (1 - r) * J_P + 2 * r * (1 - BC ^ 2)) :
    Real.sqrt J_Q ≤ Real.sqrt J_P + Real.sqrt (2 * (1 - BC ^ 2)) := by
  let a := Real.sqrt J_P
  let b := Real.sqrt (2 * (1 - BC ^ 2))
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have ha_sq : a ^ 2 = J_P := Real.sq_sqrt hJP
  have h1mBC : 0 ≤ 2 * (1 - BC ^ 2) := by nlinarith
  have hb_sq : b ^ 2 = 2 * (1 - BC ^ 2) := Real.sq_sqrt h1mBC
  suffices hsq : J_Q ≤ (a + b) ^ 2 by
    rw [← Real.sqrt_sq (add_nonneg ha_nn hb_nn)]
    exact Real.sqrt_le_sqrt hsq
  by_cases ha0 : a = 0
  · have hJP0 : J_P = 0 := by nlinarith [ha_sq, ha0]
    by_contra hgt
    push Not at hgt
    rw [ha0, zero_add] at hgt
    have hJQ_pos : 0 < J_Q := lt_of_le_of_lt (sq_nonneg b) hgt
    let r₀ : ℝ := min (1 / 2) ((J_Q - b ^ 2) / (2 * J_Q))
    have hr0_pos : 0 < r₀ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hr0_lt : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hinst := hmix r₀ ⟨hr0_pos, hr0_lt⟩
    have h2b : 2 * r₀ * (1 - BC ^ 2) = r₀ * b ^ 2 := by nlinarith [hb_sq]
    rw [hJP0, mul_zero, zero_add, h2b] at hinst
    have hcancel : (1 - r₀) * J_Q ≤ b ^ 2 := by
      have hfactor : (r₀ - r₀ ^ 2) * J_Q = r₀ * ((1 - r₀) * J_Q) := by ring
      rw [hfactor] at hinst
      exact le_of_mul_le_mul_left hinst hr0_pos
    have hr0_ub : r₀ ≤ (J_Q - b ^ 2) / (2 * J_Q) := min_le_right _ _
    have hmul_ub : r₀ * J_Q ≤ (J_Q - b ^ 2) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hr0_ub hJQ_pos.le
      have h2 : ((J_Q - b ^ 2) / (2 * J_Q)) * J_Q = (J_Q - b ^ 2) / 2 := by
        field_simp [hJQ_pos.ne']
      linarith
    linarith
  · by_cases hb0 : b = 0
    · have hb20 : 2 * (1 - BC ^ 2) = 0 := by nlinarith [hb_sq, hb0]
      by_contra hgt
      push Not at hgt
      rw [hb0, add_zero] at hgt
      have hJQ_pos : 0 < J_Q := lt_of_le_of_lt (sq_nonneg a) hgt
      let s₀ : ℝ := min (1 / 2) ((J_Q - a ^ 2) / (2 * J_Q))
      have hs0_pos : 0 < s₀ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hs0_le : s₀ ≤ 1 / 2 := min_le_left _ _
      let r₀ : ℝ := 1 - s₀
      have hr0_mem : r₀ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp only [r₀]; linarith, by dsimp only [r₀]; linarith⟩
      have hinst := hmix r₀ hr0_mem
      have h2z : 2 * r₀ * (1 - BC ^ 2) = 0 := by nlinarith [hb20]
      rw [h2z, add_zero, ← ha_sq] at hinst
      have h1mr : 1 - r₀ = s₀ := by dsimp only [r₀]; ring
      have hfactor : (r₀ - r₀ ^ 2) * J_Q = s₀ * (r₀ * J_Q) := by dsimp only [r₀]; ring
      rw [hfactor, h1mr] at hinst
      have hcancel : r₀ * J_Q ≤ a ^ 2 := le_of_mul_le_mul_left hinst hs0_pos
      have hs0_ub : s₀ ≤ (J_Q - a ^ 2) / (2 * J_Q) := min_le_right _ _
      have hmul_ub : s₀ * J_Q ≤ (J_Q - a ^ 2) / 2 := by
        have h1 := mul_le_mul_of_nonneg_right hs0_ub hJQ_pos.le
        have h2 : ((J_Q - a ^ 2) / (2 * J_Q)) * J_Q = (J_Q - a ^ 2) / 2 := by
          field_simp [hJQ_pos.ne']
        linarith
      have hrJ : r₀ * J_Q = J_Q - s₀ * J_Q := by dsimp only [r₀]; ring
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
      let r₀ : ℝ := a / (a + b)
      have hr0_mem : r₀ ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨div_pos ha_pos hab_pos, ?_⟩
        rw [div_lt_one hab_pos]
        linarith
      have hinst := hmix r₀ hr0_mem
      rw [← ha_sq] at hinst
      have h1mr : 1 - r₀ = b / (a + b) := by
        dsimp only [r₀]
        field_simp [hab_pos.ne']
        ring
      have hrr2 : r₀ - r₀ ^ 2 = (a * b) / (a + b) ^ 2 := by
        dsimp only [r₀]
        field_simp [hab_pos.ne']
        ring
      have hrhs : (1 - r₀) * a ^ 2 + 2 * r₀ * (1 - BC ^ 2) = a * b := by
        rw [h1mr]
        have h2 : 2 * r₀ * (1 - BC ^ 2) = r₀ * b ^ 2 := by
          calc
            2 * r₀ * (1 - BC ^ 2) = r₀ * (2 * (1 - BC ^ 2)) := by ring
            _ = r₀ * b ^ 2 := by rw [hb_sq]
        rw [h2]
        dsimp only [r₀]
        field_simp [hab_pos.ne']
      rw [hrr2, hrhs] at hinst
      have hab_mul_pos : 0 < a * b := mul_pos ha_pos hb_pos
      have hdiv_le : J_Q / (a + b) ^ 2 ≤ 1 := by
        have hrew : ((a * b) / (a + b) ^ 2) * J_Q = (a * b) * (J_Q / (a + b) ^ 2) := by ring
        rw [hrew] at hinst
        exact le_of_mul_le_mul_left (by simpa only [mul_one] using hinst) hab_mul_pos
      exact (div_le_one (sq_pos_of_pos hab_pos)).mp hdiv_le

/-- **`RT-45` Wrong-Sign Trajectory & Temporal-Only Foil Theorem**:
A wrong-sign positive coupling shift `b' = b + δb` (`δb > 0`, moving toward weaker lattice gauge
coupling rather than stronger coupling, or on a `β_spatial = 0` temporal-only plaquette model with
zero spatial coupling) simultaneously lies inside the scalar boundary `(SSB)` perturbation ball of
radius `ε_ball` whenever `2 * δb * |P₀| ≤ ε_ball`, satisfies strict single-step temporal transfer
contraction `0 < q₁(b') < 1` (`q₁(b')^t → 0`), and strictly increases `q₁(b) < q₁(b')`. -/
theorem rt45_wrongSign_scalarSSB_and_seam_foil {b δb ε_ball : ℝ} {n_plaq t : ℕ}
    (hb : 0 < b) (hδb : 0 < δb) (ht : 1 ≤ t)
    (hball : 2 * δb * (n_plaq : ℝ) ≤ ε_ball)
    (u_val u_mean : Fin n_plaq → ℝ)
    (hu_val : ∀ i, |u_val i| ≤ 1) (hu_mean : ∀ i, |u_mean i| ≤ 1) :
    let b' := b + δb
    |δb * ∑ i : Fin n_plaq, (u_val i - u_mean i)| ≤ ε_ball ∧
      wilsonNormalizedCoeff 1 b < wilsonNormalizedCoeff 1 b' ∧
      0 < (wilsonNormalizedCoeff 1 b') ^ t ∧
      (wilsonNormalizedCoeff 1 b') ^ t < 1 := by
  intro b'
  have hb' : 0 < b' := by dsimp only [b']; linarith
  have hfluc : |δb * ∑ i : Fin n_plaq, (u_val i - u_mean i)| ≤ ε_ball := by
    rw [abs_mul, abs_of_pos hδb]
    have hsum : |∑ i : Fin n_plaq, (u_val i - u_mean i)| ≤ 2 * (n_plaq : ℝ) := by
      calc
        |∑ i : Fin n_plaq, (u_val i - u_mean i)|
            ≤ ∑ i : Fin n_plaq, |u_val i - u_mean i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n_plaq, (2 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := hu_val i
              have h2 := hu_mean i
              linarith [abs_sub (u_val i) (u_mean i)]
        _ = 2 * (n_plaq : ℝ) := by simp [mul_comm]
    calc
      δb * |∑ i : Fin n_plaq, (u_val i - u_mean i)|
          ≤ δb * (2 * (n_plaq : ℝ)) := mul_le_mul_of_nonneg_left hsum hδb.le
      _ = 2 * δb * (n_plaq : ℝ) := by ring
      _ ≤ ε_ball := hball
  have hmono : wilsonNormalizedCoeff 1 b < wilsonNormalizedCoeff 1 b' :=
    wilsonNormalizedCoeff_strictMono 1 (by decide) hb hb' (by dsimp only [b']; linarith)
  have hq_pos : 0 < wilsonNormalizedCoeff 1 b' := wilsonNormalizedCoeff_pos 1 hb'
  have hq_lt1 : wilsonNormalizedCoeff 1 b' < 1 := by
    rw [wilsonNormalizedCoeff_eq_normalizedRatio 1 hb'.le]
    unfold normalizedRatio
    simpa using adjacentRatio_lt_one 1 b'
  refine ⟨hfluc, hmono, pow_pos hq_pos t, ?_⟩
  exact pow_lt_one₀ hq_pos.le hq_lt1 (by omega)

/-- **`RT-45` Quartic `(2t) × (4t)³` Unconditioned `(SSB)` Ball-Radius Collapse Theorem**:
On the `(2t) × (4t)³` doubled 4D box (`512 t⁴` links), any per-link unconditioned `(SSB)` ball
amplitude `ε_SSB` subject to total box budget `512 * t⁴ * ε_SSB ≤ η_max` satisfies
`ε_SSB ≤ η_max / (512 * t⁴)`. At `η_max = 1 / 100`, `ε_SSB < c_RG` for every `t ≥ 1` and every
fixed two-loop RG step `c_RG ≥ 232 / 10000`, collapsing to `< 3 × 10⁻¹⁰` by `t = 16`. -/
theorem rt45_quartic_ballRadius_collapse {t : ℕ} (ht : 1 ≤ t)
    {ε_SSB η_max c_RG : ℝ}
    (hbudget : 512 * (t : ℝ) ^ 4 * ε_SSB ≤ η_max)
    (hRG : (232 : ℝ) / 10000 ≤ c_RG) :
    ε_SSB ≤ η_max / (512 * (t : ℝ) ^ 4) ∧
      (η_max = (1 : ℝ) / 100 → ε_SSB < c_RG) ∧
      (η_max = (1 : ℝ) / 100 ∧ t = 16 → ε_SSB < (3 : ℝ) / 10 ^ 10) := by
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hden_pos : 0 < 512 * (t : ℝ) ^ 4 := by positivity
  have hub : ε_SSB ≤ η_max / (512 * (t : ℝ) ^ 4) :=
    (le_div_iff₀' hden_pos).mpr hbudget
  refine ⟨hub, ?_, ?_⟩
  · intro hη
    have ht4 : (1 : ℝ) ≤ (t : ℝ) ^ 4 := one_le_pow₀ htR
    have h1 : η_max / (512 * (t : ℝ) ^ 4) ≤ (1 / 100) / 512 := by
      rw [hη]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  · rintro ⟨hη, rfl⟩
    rw [hη] at hub
    push_cast at hub
    linarith

end PerturbedBallAndPosteriorStability

end TruthMines.Core.MeasureTheory.GaugeTheory
end
