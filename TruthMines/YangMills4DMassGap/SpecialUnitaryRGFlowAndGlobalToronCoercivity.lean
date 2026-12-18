module

public import TruthMines.YangMills4DMassGap.ToronModuliClassificationAndSmallFieldCoercivity

/-!
# Exact Special-Unitary (`SU(N)`) Iterated Lattice RG Flow, Perimeter-Renormalized Wilson Loops, and Global Periodic-Torus Toron-Quotient Coercivity

Advances the non-perturbative weak-coupling (`β → ∞`) core of four-dimensional `SU(N)` (`N ≥ 2`)
Wilson lattice gauge theory on periodic 4D tori in three tightly coupled directions:

1. **Complex Hadamard Determinant Inequality, Sharp Unitary Determinant Lipschitz Bound, and
   Dimension-Free Special-Unitary (`SU(N)`, `det = 1`) Polar-Determinant RG Projection
   (`rgSUNProj`, `unitary_det_lipschitz_and_rgSUNProj_dimensionFree_stability`)**:
   - Proves the rectangular complex Cauchy–Binet / Hadamard determinant inequality
     `((B * B†).det).re ≤ ∏_i ∑_j ‖B_{ij}‖²` and `‖A.det‖² ≤ ∏_i ∑_j ‖A_{ij}‖²` for all
     `A ∈ M_N(ℂ)`, deducing the sharp unitary determinant Lipschitz inequality
     `‖U.det - 1‖ ≤ √N ‖U - I_N‖_F` for every `U ∈ U(N)`.
   - Neutralizes the `U(1)` determinant phase of `rgPolarUnitaryProj M` via the principal `N`-th
     root phase `exp(-i arg(det(U_polar(M))) / N)` inside `‖I_N - M† M‖_F² < 1` (with `SU(N)`
     fallback outside), constructing a total, Borel-measurable special-unitary projection
     `rgSUNProj : M_N(ℂ) → SUN N → SUN N` that is exact on `SU(N)`, unconditionally equivariant
     under two-sided `SU(N) × SU(N)` gauge action, and satisfies the **dimension-free**
     (`N`-independent!) Frobenius stability bound
     `‖(rgSUNProj M W).1 - W.1‖_F ≤ (1 + π / 2) ‖rgPolarUnitaryProj M - W.1‖_F`
     (`‖(rgSUNProj M W).1 - W.1‖_F² ≤ 9 ‖rgPolarUnitaryProj M - W.1‖_F²`, where the `√N` determinant
     Lipschitz factor and `√N` unitary Frobenius norm cancel identically against `1 / N`).

2. **Endomorphic Multi-Step 4D `SU(N)` Lattice RG Flow, Unbroken Multi-Scale `ℤ_N` Center
   Symmetry, Flat-Moduli Fixed Points, and Perimeter-Only Wilson-Loop Renormalization Stability
   (`rgCoarseGaugeConfig`, `rgIteratedGaugeConfig`,
   `rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability`,
   `rgCoarseGaugeConfig_weakCoupling_perimeter_wilsonLoop_renormalization`)**:
   - Promotes 7-path 4D stapled RG link blocking into an exact endomorphism
     `rgCoarseGaugeConfig : GaugeConfig N L → GaugeConfig N L` and its `k`-step iterated RG flow
     `rgIteratedGaugeConfig k = (rgCoarseGaugeConfig)^[k]` directly on `GaugeConfig N L`.
   - Proves unconditional `k`-step local `SU(N)` gauge equivariance across all configurations `U`
     (small-field and large-field alike), exact `k`-step `ℤ_N` center-twist equivariance yielding
     unbroken multi-scale Polyakov confinement symmetry
     `⟨axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U)⟩_β = 0` for all `k ∈ ℕ`, exact fixed-point
     preservation `rgIteratedGaugeConfig k U = U` on the entire zero-action flat-connection moduli
     space `wilsonAction β U = 0`, global `L²(𝕋⁴)` link-drift control by `wilsonAction β U`, and
     `k`-fold non-Abelian Wilson action stability
     `wilsonAction β (rgIteratedGaugeConfig k U) ≤ (5 + 30240 N)^k wilsonAction β U`.
   - Proves that under the full 4D non-Abelian Wilson measure `μ_β` (`L_α = 2 M_α ≥ 4`, `1 ≤ β`,
     `ln β ≤ L_1, L_2, L_3`), rectangular `R × T` Wilson loops renormalize across `SU(N)` RG
     coarse-graining purely by a **perimeter** `O_N((R + T) / √β)` UV shift (never an area `R · T`
     term, and uniformly in all 4D torus extents `L_0, L_1, L_2, L_3`).

3. **Global 4D Periodic-Torus Non-Abelian Wilson Action Coercivity Modulo `(SU(N)⁴)_{comm}` and
   Weak-Coupling Global Moduli Localization (`toronQuotientDefect`,
   `allSliceToronCommutatorEnergy`, `global_toronQuotient_and_allSlice_luscher_action_coercivity`,
   `weakCoupling_global_toronQuotient_and_rgIterated_action_localization`)**:
   - Proves a variationally sharp all-slice Lüscher non-Abelian holonomy-commutator lower bound
     `(β / (2 N)) · allSliceToronCommutatorEnergy U ≤ wilsonAction β U` alongside global comb-gauge
     toron-quotient `L²(𝕋⁴)` coercivity across all `4 ∏_α L_α` bulk and wrapping links, characterizing
     the zero locus of `toronQuotientDefect U + allSliceToronCommutatorEnergy U` identically as the
     commuting flat-connection moduli space `(SU(N)⁴)_{comm}` and bounding global expectations under
     `μ_β` by `O_N(1 / β)` across `k` iterated `SU(N)` RG steps.
-/

@[expose] public section

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Matrix Filter Topology
open scoped BigOperators

/-! ## Section 1: Complex Hadamard Determinant Inequality, Sharp Unitary Determinant Lipschitz
Bound, and Dimension-Free `SU(N)` Polar-Determinant RG Projection -/

/-- Exact special-unitary (`SU(N)`, `det = 1`) polar-determinant RG projection: inside the
Newton–Schulz polar convergence ball `frobNormSq (1 - star M * M) < 1`, rotates the exact unitary
polar factor `U_p = rgPolarUnitaryProj M ∈ U(N)` by the principal `N`-th root determinant-neutralizing
phase `exp(-i arg(det U_p) / N)` to land strictly in `SUN N = SU(N)`; outside the convergence ball,
falls back gauge-covariantly to `fallback : SUN N`. -/
noncomputable def rgSUNProj {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) (fallback : SUN N) : SUN N :=
  if h : frobNormSq (1 - star M * M) < 1 then
    ⟨let Up := rgPolarUnitaryProj M
     Complex.exp (((-Complex.arg Up.det / (N : ℝ) : ℝ) : ℂ) * Complex.I) • Up, by
      have hUp : rgPolarUnitaryProj M ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        ((rgPolarUnitaryProj_exact_unitarity_and_staple_stability.1 M).1 h).1
      let Up := rgPolarUnitaryProj M
      let φ : ℝ := -Complex.arg Up.det / (N : ℝ)
      let ζ : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
      have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
      have hstar_ζ_mul : star ζ * ζ = 1 := by
        rw [Complex.star_def, Complex.conj_mul', hζ_norm]
        norm_num
      have hUp_star_l : star Up * Up = 1 := Matrix.mem_unitaryGroup_iff'.mp hUp
      have hunit : ζ • Up ∈ Matrix.unitaryGroup (Fin N) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff']
        rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hstar_ζ_mul, hUp_star_l,
          one_smul]
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨hunit, ?_⟩
      by_cases hN0 : N = 0
      · subst hN0
        simp [Matrix.det_isEmpty]
      · have hdet_norm : ‖Up.det‖ = 1 := by
          have h1 : star Up.det * Up.det = 1 := by
            have hd := congrArg Matrix.det hUp_star_l
            rwa [Matrix.star_eq_conjTranspose, Matrix.det_mul, Matrix.det_conjTranspose,
              Matrix.det_one] at hd
          have h2 : ‖star Up.det * Up.det‖ = 1 := by rw [h1, norm_one]
          rw [norm_mul, norm_star, ← sq] at h2
          nlinarith [norm_nonneg Up.det]
        have hdet_polar : Complex.exp ((Complex.arg Up.det : ℂ) * Complex.I) = Up.det := by
          have hp := Complex.norm_mul_exp_arg_mul_I Up.det
          rw [hdet_norm, Complex.ofReal_one, one_mul] at hp
          exact hp
        rw [Matrix.det_smul, Fintype.card_fin, ← Complex.exp_nat_mul]
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
        have hexp_arg :
            (N : ℂ) * (((-Complex.arg Up.det / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
              -((Complex.arg Up.det : ℂ) * Complex.I) := by
          push_cast
          field_simp [hNc]
        rw [hexp_arg, Complex.exp_neg, hdet_polar]
        have hdet_ne : Up.det ≠ 0 := fun h0 => by
          rw [h0, norm_zero] at hdet_norm
          norm_num at hdet_norm
        exact inv_mul_cancel₀ hdet_ne⟩
  else
    fallback

private theorem complex_mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = (‖z‖ : ℂ) ^ 2 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private theorem fin_prod_le_prod :
    ∀ {n : ℕ} {f g : Fin n → ℝ},
      (∀ i : Fin n, 0 ≤ f i) → (∀ i : Fin n, f i ≤ g i) →
        (∏ i : Fin n, f i) ≤ ∏ i : Fin n, g i
  | 0, _, _, _, _ => by simp
  | n + 1, f, g, hf0, hfg => by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      exact mul_le_mul (hfg 0)
        (fin_prod_le_prod (fun i => hf0 i.succ) (fun i => hfg i.succ))
        (Finset.prod_nonneg fun i _ => hf0 i.succ)
        (le_trans (hf0 0) (hfg 0))

private theorem gram_det_nonneg_and_le_prod_rowNormSq :
    ∀ (n : ℕ) {m : ℕ} (B : Matrix (Fin n) (Fin m) ℂ),
      ∃ r : ℝ,
        0 ≤ r ∧
        (B * B.conjTranspose).det = (r : ℂ) ∧
        r ≤ ∏ i : Fin n, ∑ j : Fin m, ‖B i j‖ ^ 2
  | 0, m, B => by
      refine ⟨1, by positivity, ?_, by simp⟩
      simp [Matrix.det_isEmpty]
  | n + 1, m, B => by
      let S₀ : ℝ := ∑ j : Fin m, ‖B 0 j‖ ^ 2
      have hS₀_nn : 0 ≤ S₀ := Finset.sum_nonneg fun j _ => sq_nonneg ‖B 0 j‖
      by_cases hS₀_zero : S₀ = 0
      · have hrow0 : ∀ j : Fin m, B 0 j = 0 := by
          intro j
          have hj_le : ‖B 0 j‖ ^ 2 ≤ S₀ :=
            Finset.single_le_sum (f := fun k : Fin m => ‖B 0 k‖ ^ 2)
              (fun k _ => sq_nonneg ‖B 0 k‖) (Finset.mem_univ j)
          rw [hS₀_zero] at hj_le
          have hn0 : ‖B 0 j‖ = 0 := by nlinarith [norm_nonneg (B 0 j)]
          exact norm_eq_zero.mp hn0
        have hgram_row0 : ∀ k : Fin (n + 1), (B * B.conjTranspose) 0 k = 0 := by
          intro k
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hrow0 j, zero_mul]
        have hdet0 : (B * B.conjTranspose).det = 0 := by
          rw [Matrix.det_succ_row_zero]
          refine Finset.sum_eq_zero fun k _ => ?_
          rw [hgram_row0 k, mul_zero, zero_mul]
        refine ⟨(0 : ℝ), le_refl 0, ?_, Finset.prod_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => sq_nonneg ‖B i j‖⟩
        rw [hdet0, Complex.ofReal_zero]
      · have hS₀_pos : 0 < S₀ := lt_of_le_of_ne hS₀_nn (Ne.symm hS₀_zero)
        have hS₀_c_ne : (S₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS₀_zero
        let ip : Fin n → ℂ := fun i => ∑ j : Fin m, B i.succ j * star (B 0 j)
        let c : Fin n → ℂ := fun i => ip i / (S₀ : ℂ)
        let B' : Matrix (Fin n) (Fin m) ℂ := fun i j => B i.succ j - c i * B 0 j
        let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun a b =>
          Fin.cases
            (Fin.cases 1 (fun _ => 0) b)
            (fun i => Fin.cases (-c i) (fun k => if i = k then 1 else 0) b)
            a
        have hL_lower : L.IsLowerTriangular := by
          intro a b hab
          have hlt : (a : ℕ) < (b : ℕ) := hab
          revert hlt
          refine Fin.cases ?_ (fun i => ?_) a
          · refine Fin.cases ?_ (fun k => ?_) b
            · intro hlt; exact False.elim (lt_irrefl _ hlt)
            · intro _; rfl
          · refine Fin.cases ?_ (fun k => ?_) b
            · intro hlt; exact False.elim (Nat.not_lt_zero _ hlt)
            · intro hlt
              have hik : i ≠ k := fun heq => by subst heq; exact lt_irrefl _ hlt
              change (if i = k then (1 : ℂ) else 0) = 0
              simp [hik]
        have hL_diag : ∀ a : Fin (n + 1), L a a = 1 := by
          intro a
          refine Fin.cases rfl (fun i => ?_) a
          change (if i = i then (1 : ℂ) else 0) = 1
          simp
        have hL_det : L.det = 1 := by
          rw [Matrix.det_of_isLowerTriangular L hL_lower]
          exact Finset.prod_eq_one fun a _ => hL_diag a
        have hLB_zero : ∀ j : Fin m, (L * B) 0 j = B 0 j := by
          intro j
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          change (1 : ℂ) * B 0 j + ∑ k : Fin n, (0 : ℂ) * B k.succ j = B 0 j
          simp
        have hLB_succ : ∀ (i : Fin n) (j : Fin m), (L * B) i.succ j = B' i j := by
          intro i j
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          change (-c i) * B 0 j +
              ∑ k : Fin n, (if i = k then (1 : ℂ) else 0) * B k.succ j =
            B i.succ j - c i * B 0 j
          simp [sub_eq_add_neg, add_comm]
        have hS₀_c : (∑ j : Fin m, B 0 j * star (B 0 j)) = (S₀ : ℂ) := by
          dsimp only [S₀]
          push_cast
          exact Finset.sum_congr rfl fun j _ => complex_mul_star_self_eq_norm_sq (B 0 j)
        have horth : ∀ i : Fin n, ∑ j : Fin m, B' i j * star (B 0 j) = 0 := by
          intro i
          have h1 :
              (∑ j : Fin m, B' i j * star (B 0 j)) =
                ip i - c i * (∑ j : Fin m, B 0 j * star (B 0 j)) := by
            dsimp only [B', ip]
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [h1, hS₀_c]
          dsimp only [c]
          rw [div_mul_cancel₀ _ hS₀_c_ne, sub_self]
        let H' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := (L * B) * (L * B).conjTranspose
        have hH'_det_eq : H'.det = (B * B.conjTranspose).det := by
          dsimp only [H']
          have hassoc : (L * B) * (L * B).conjTranspose =
              L * (B * B.conjTranspose) * L.conjTranspose := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [hassoc, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hL_det,
            star_one, one_mul, mul_one]
        have hH'_00 : H' 0 0 = (S₀ : ℂ) := by
          dsimp only [H']
          rw [Matrix.mul_apply]
          have hterm : ∀ j : Fin m,
              (L * B) 0 j * (L * B).conjTranspose j 0 = B 0 j * star (B 0 j) := by
            intro j
            rw [Matrix.conjTranspose_apply, hLB_zero j]
          rw [Finset.sum_congr rfl fun j _ => hterm j]
          exact hS₀_c
        have hH'_0succ : ∀ k : Fin n, H' 0 k.succ = 0 := by
          intro k
          dsimp only [H']
          rw [Matrix.mul_apply]
          have hterm : ∀ j : Fin m,
              (L * B) 0 j * (L * B).conjTranspose j k.succ = star (B' k j * star (B 0 j)) := by
            intro j
            rw [Matrix.conjTranspose_apply, hLB_zero j, hLB_succ k j, star_mul, star_star, mul_comm]
          rw [Finset.sum_congr rfl fun j _ => hterm j, ← star_sum, horth k, star_zero]
        have hH'_sub : H'.submatrix Fin.succ Fin.succ = B' * B'.conjTranspose := by
          ext i k
          dsimp only [H', Matrix.submatrix_apply]
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, hLB_succ i j, hLB_succ k j]
        have hH'_det_rec : H'.det = (S₀ : ℂ) * (B' * B'.conjTranspose).det := by
          rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul,
            Fin.succAbove_zero, hH'_00, hH'_sub]
          have hrest :
              (∑ k : Fin n,
                (-1 : ℂ) ^ (k.succ : ℕ) * H' 0 k.succ *
                  (H'.submatrix Fin.succ k.succ.succAbove).det) = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [hH'_0succ k, mul_zero, zero_mul]
          rw [hrest, add_zero]
        rcases gram_det_nonneg_and_le_prod_rowNormSq n B' with ⟨r', hr'_nn, hr'_det, hr'_le⟩
        have hrow_pyth : ∀ i : Fin n,
            (∑ j : Fin m, ‖B' i j‖ ^ 2) ≤ ∑ j : Fin m, ‖B i.succ j‖ ^ 2 := by
          intro i
          have hc_eq :
              (((∑ j : Fin m, ‖B' i j‖ ^ 2 : ℝ) : ℂ)) =
                (((∑ j : Fin m, ‖B i.succ j‖ ^ 2) - ‖c i‖ ^ 2 * S₀ : ℝ) : ℂ) := by
            push_cast
            have hlhs :
                (∑ j : Fin m, (‖B' i j‖ : ℂ) ^ 2) =
                  ∑ j : Fin m, B' i j * star (B' i j) :=
              Finset.sum_congr rfl fun j _ => (complex_mul_star_self_eq_norm_sq (B' i j)).symm
            have hrhs1 :
                (∑ j : Fin m, (‖B i.succ j‖ : ℂ) ^ 2) =
                  ∑ j : Fin m, B i.succ j * star (B i.succ j) :=
              Finset.sum_congr rfl fun j _ =>
                (complex_mul_star_self_eq_norm_sq (B i.succ j)).symm
            rw [hlhs, hrhs1, ← complex_mul_star_self_eq_norm_sq (c i)]
            have hexp :
                (∑ j : Fin m, B' i j * star (B' i j)) =
                  (∑ j : Fin m, B' i j * star (B i.succ j)) -
                    star (c i) * (∑ j : Fin m, B' i j * star (B 0 j)) := by
              rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hb : star (B' i j) = star (B i.succ j) - star (c i) * star (B 0 j) := by
                dsimp only [B']
                rw [star_sub, star_mul]
                ring
              rw [hb]
              ring
            rw [hexp, horth i, mul_zero, sub_zero]
            have hexp2 :
                (∑ j : Fin m, B' i j * star (B i.succ j)) =
                  (∑ j : Fin m, B i.succ j * star (B i.succ j)) -
                    c i * star (ip i) := by
              dsimp only [B', ip]
              rw [star_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [star_mul, star_star]
              ring
            rw [hexp2]
            have hip_eq : ip i = c i * (S₀ : ℂ) := by
              dsimp only [c]
              exact (div_mul_cancel₀ (ip i) hS₀_c_ne).symm
            have hstar_S₀ : star (S₀ : ℂ) = (S₀ : ℂ) := Complex.conj_ofReal S₀
            rw [hip_eq, star_mul, hstar_S₀]
            ring
          have hre := Complex.ofReal_injective hc_eq
          have hterm_nn : 0 ≤ ‖c i‖ ^ 2 * S₀ := mul_nonneg (sq_nonneg _) hS₀_nn
          linarith only [hre, hterm_nn]
        refine ⟨S₀ * r', mul_nonneg hS₀_nn hr'_nn, ?_, ?_⟩
        · rw [← hH'_det_eq, hH'_det_rec, hr'_det, Complex.ofReal_mul]
        · rw [Fin.prod_univ_succ]
          refine mul_le_mul_of_nonneg_left ?_ hS₀_nn
          exact le_trans hr'_le
            (fin_prod_le_prod (fun i => Finset.sum_nonneg fun j _ => sq_nonneg _) hrow_pyth)

private theorem norm_det_sq_le_prod_rowNormSq {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℂ) :
    ‖A.det‖ ^ 2 ≤ ∏ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2 := by
  rcases gram_det_nonneg_and_le_prod_rowNormSq N A with ⟨r, _, hdet, hr_le⟩
  have hgram_det : (A * A.conjTranspose).det = ((‖A.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_mul, Matrix.det_conjTranspose, complex_mul_star_self_eq_norm_sq]
    push_cast
    rfl
  rw [hgram_det] at hdet
  have hr_eq : ‖A.det‖ ^ 2 = r := Complex.ofReal_injective hdet
  rwa [hr_eq]

private def rowInterpMatrix {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun i j => if i.val < k then U i j else (1 : Matrix (Fin N) (Fin N) ℂ) i j

private theorem unitary_row_norm_sq_eq_one {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (i : Fin N) :
    (∑ j : Fin N, ‖U i j‖ ^ 2) = 1 := by
  have hmul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hii := congrFun (congrFun hmul i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
  have hc : (((∑ j : Fin N, ‖U i j‖ ^ 2 : ℝ) : ℂ)) = (1 : ℂ) := by
    push_cast
    rw [← hii]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.star_apply]
    exact (complex_mul_star_self_eq_norm_sq (U i j)).symm
  exact_mod_cast Complex.ofReal_injective hc

private theorem one_row_norm_sq_eq_one {N : ℕ} (i : Fin N) :
    (∑ j : Fin N, ‖(1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ^ 2) = 1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hij : i ≠ j := Ne.symm hji
    simp [Matrix.one_apply_ne hij]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private theorem norm_det_sub_one_le_sqrt_mul_frobNorm {N : ℕ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ‖U.det - 1‖ ≤ Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq (U - 1)) := by
  have h0 : rowInterpMatrix U 0 = 1 := by
    ext i j
    simp [rowInterpMatrix]
  have hN_eq : rowInterpMatrix U N = U := by
    ext i j
    simp [rowInterpMatrix, i.isLt]
  have htel :
      U.det - 1 =
        ∑ m ∈ Finset.range N,
          ((rowInterpMatrix U (m + 1)).det - (rowInterpMatrix U m).det) := by
    rw [Finset.sum_range_sub (fun k => (rowInterpMatrix U k).det) N, hN_eq, h0, Matrix.det_one]
  have hstep : ∀ m ∈ Finset.range N,
      ‖(rowInterpMatrix U (m + 1)).det - (rowInterpMatrix U m).det‖ ≤
        (if hm : m < N then
          Real.sqrt (∑ j : Fin N, ‖(U - 1) ⟨m, hm⟩ j‖ ^ 2)
        else 0) := by
    intro m hm
    have hm_lt : m < N := Finset.mem_range.mp hm
    simp only [hm_lt, ↓reduceDIte]
    let i₀ : Fin N := ⟨m, hm_lt⟩
    let A₀ : Matrix (Fin N) (Fin N) ℂ := rowInterpMatrix U m
    let A₁ : Matrix (Fin N) (Fin N) ℂ := rowInterpMatrix U (m + 1)
    let v_one : Fin N → ℂ := fun j => (1 : Matrix (Fin N) (Fin N) ℂ) i₀ j
    let v_diff : Fin N → ℂ := fun j => U i₀ j - (1 : Matrix (Fin N) (Fin N) ℂ) i₀ j
    let D : Matrix (Fin N) (Fin N) ℂ := A₀.updateRow i₀ v_diff
    have hA₀_upd : A₀.updateRow i₀ v_one = A₀ := by
      ext i j
      by_cases hi : i = i₀
      · subst hi
        simp [Matrix.updateRow_self, A₀, rowInterpMatrix, i₀, v_one]
      · simp [Matrix.updateRow_ne hi]
    have hA₁_upd : A₁ = A₀.updateRow i₀ (v_one + v_diff) := by
      ext i j
      by_cases hi : i = i₀
      · subst hi
        have hlt : i₀.val < m + 1 := by dsimp only [i₀]; omega
        simp [Matrix.updateRow_self, A₁, rowInterpMatrix, hlt, v_one, v_diff]
      · rw [Matrix.updateRow_ne hi]
        dsimp only [A₁, A₀, rowInterpMatrix]
        have hiff : i.val < m + 1 ↔ i.val < m := by
          have hne_val : i.val ≠ m := fun hv => hi (Fin.ext hv)
          omega
        simp [hiff]
    have hdet_diff : A₁.det - A₀.det = D.det := by
      have hadd := Matrix.det_updateRow_add A₀ i₀ v_one v_diff
      rw [← hA₁_upd, hA₀_upd] at hadd
      dsimp only [D]
      linear_combination hadd
    have hhad := norm_det_sq_le_prod_rowNormSq D
    have hprod_eq :
        (∏ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2) =
          ∑ j : Fin N, ‖(U - 1) i₀ j‖ ^ 2 := by
      rw [Finset.prod_eq_single i₀]
      · refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [D]
        rw [Matrix.updateRow_self]
        rfl
      · intro i _ hi
        dsimp only [D]
        have hrow : ∀ j : Fin N, A₀.updateRow i₀ v_diff i j = A₀ i j :=
          fun j => congrFun (Matrix.updateRow_ne hi) j
        simp only [hrow, A₀, rowInterpMatrix]
        by_cases hlt : i.val < m
        · simp only [hlt, ↓reduceIte]
          exact unitary_row_norm_sq_eq_one hU i
        · simp only [hlt, ↓reduceIte]
          exact one_row_norm_sq_eq_one i
      · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
    rw [hprod_eq] at hhad
    rw [hdet_diff]
    calc ‖D.det‖ = Real.sqrt (‖D.det‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (∑ j : Fin N, ‖(U - 1) i₀ j‖ ^ 2) := Real.sqrt_le_sqrt hhad
  have hnorm_le :
      ‖U.det - 1‖ ≤ ∑ i : Fin N, Real.sqrt (∑ j : Fin N, ‖(U - 1) i j‖ ^ 2) := by
    let g : ℕ → ℝ := fun m =>
      if hm : m < N then
        Real.sqrt (∑ j : Fin N, ‖(U - 1) ⟨m, hm⟩ j‖ ^ 2)
      else 0
    have hg_sum : (∑ m ∈ Finset.range N, g m) =
        ∑ i : Fin N, Real.sqrt (∑ j : Fin N, ‖(U - 1) i j‖ ^ 2) := by
      rw [← Fin.sum_univ_eq_sum_range g N]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [g]
      simp [i.isLt]
    rw [htel, ← hg_sum]
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum hstep)
  have hcs :
      (∑ i : Fin N, (1 : ℝ) * Real.sqrt (∑ j : Fin N, ‖(U - 1) i j‖ ^ 2)) ^ 2 ≤
        (∑ _i : Fin N, (1 : ℝ) ^ 2) *
          (∑ i : Fin N, (Real.sqrt (∑ j : Fin N, ‖(U - 1) i j‖ ^ 2)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
      (fun i => Real.sqrt (∑ j : Fin N, ‖(U - 1) i j‖ ^ 2))
  have h1_sum : (∑ _i : Fin N, (1 : ℝ) ^ 2) = (N : ℝ) := by simp
  have hsq_sum :
      (∑ i : Fin N, (Real.sqrt (∑ j : Fin N, ‖(U - 1) i j‖ ^ 2)) ^ 2) =
        frobNormSq (U - 1) := by
    unfold frobNormSq
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [h1_sum, hsq_sum] at hcs
  simp only [one_mul] at hcs
  have hsum_nn : 0 ≤ ∑ i : Fin N, Real.sqrt (∑ j : Fin N, ‖(U - 1) i j‖ ^ 2) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hsqrt_cs := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (Nat.cast_nonneg N)] at hsqrt_cs
  exact le_trans hnorm_le hsqrt_cs

private noncomputable def nsIterLocal {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Nat.rec M (fun _ Y => Y + ((1 / 2 : ℝ) : ℂ) • (Y * (1 - star Y * Y))) k

private theorem nsIterLocal_shift_one {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) :
    nsIterLocal (nsIterLocal M 1) k = nsIterLocal M (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change nsIterLocal (nsIterLocal M 1) k +
          ((1 / 2 : ℝ) : ℂ) •
            (nsIterLocal (nsIterLocal M 1) k *
              (1 - star (nsIterLocal (nsIterLocal M 1) k) * nsIterLocal (nsIterLocal M 1) k)) = _
      rw [ih]
      rfl

private theorem frobNormSq_mul_le_local {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  unfold frobNormSq
  have hentry : ∀ (i j : Fin N),
      ‖(A * B) i j‖ ^ 2 ≤ (∑ l : Fin N, ‖A i l‖ ^ 2) * (∑ l : Fin N, ‖B l j‖ ^ 2) := by
    intro i j
    rw [Matrix.mul_apply]
    have h1 : ‖∑ l : Fin N, A i l * B l j‖ ≤ ∑ l : Fin N, ‖A i l‖ * ‖B l j‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_mul]
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l => ‖A i l‖) (fun l => ‖B l j‖))
  calc (∑ i : Fin N, ∑ j : Fin N, ‖(A * B) i j‖ ^ 2)
      ≤ ∑ i : Fin N, ∑ j : Fin N,
          ((∑ l : Fin N, ‖A i l‖ ^ 2) * (∑ l : Fin N, ‖B l j‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (∑ i : Fin N, ∑ l : Fin N, ‖A i l‖ ^ 2) *
          (∑ l : Fin N, ∑ j : Fin N, ‖B l j‖ ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        exact Finset.sum_comm

private theorem nsStep_defect_frob_le {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) ℂ)
    (hR1 : Real.sqrt (frobNormSq (1 - star Y * Y)) ≤ 1) :
    let Y1 := Y + ((1 / 2 : ℝ) : ℂ) • (Y * (1 - star Y * Y))
    Real.sqrt (frobNormSq (1 - star Y1 * Y1)) ≤
      (Real.sqrt (frobNormSq (1 - star Y * Y))) ^ 2 := by
  intro Y1
  let R := 1 - star Y * Y
  let r := Real.sqrt (frobNormSq R)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hR_star : star R = R := by
    dsimp only [R]
    rw [star_sub, star_one, star_mul, star_star]
  have hYY : star Y * Y = 1 - R := by
    dsimp only [R]; abel
  have hprod1 : star Y * (Y * R) = R - R * R := by
    rw [← Matrix.mul_assoc, hYY, Matrix.sub_mul, Matrix.one_mul]
  have hprod2 : (R * star Y) * Y = R - R * R := by
    rw [Matrix.mul_assoc, hYY, Matrix.mul_sub, Matrix.mul_one]
  have hprod3 : (R * star Y) * (Y * R) = R * R - R * R * R := by
    calc (R * star Y) * (Y * R)
        = R * (star Y * (Y * R)) := Matrix.mul_assoc _ _ _
      _ = R * (R - R * R) := by rw [hprod1]
      _ = R * R - R * R * R := by rw [Matrix.mul_sub, ← Matrix.mul_assoc]
  have hstar_half : star ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  have hY1_eq : Y1 = Y + ((1 / 2 : ℝ) : ℂ) • (Y * R) := rfl
  have hstarY1 : star Y1 = star Y + ((1 / 2 : ℝ) : ℂ) • (R * star Y) := by
    rw [hY1_eq, star_add, star_smul, hstar_half, star_mul, hR_star]
  have hident : 1 - star Y1 * Y1 =
      ((3 / 4 : ℝ) : ℂ) • (R * R) + ((1 / 4 : ℝ) : ℂ) • (R * R * R) := by
    rw [hstarY1, hY1_eq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hYY, hprod1, hprod2, hprod3]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hmul_sqrt : ∀ A B : Matrix (Fin N) (Fin N) ℂ,
      Real.sqrt (frobNormSq (A * B)) ≤
        Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
    intro A B
    rw [← Real.sqrt_mul (frobNormSq_nonneg A)]
    exact Real.sqrt_le_sqrt (frobNormSq_mul_le_local A B)
  have hsmul_sqrt : ∀ {c : ℝ}, 0 ≤ c → ∀ A : Matrix (Fin N) (Fin N) ℂ,
      Real.sqrt (frobNormSq ((c : ℂ) • A)) = c * Real.sqrt (frobNormSq A) := by
    intro c hc A
    have hsq : frobNormSq ((c : ℂ) • A) = c ^ 2 * frobNormSq A := by
      unfold frobNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.smul_apply, mul_pow, abs_of_nonneg hc]
    rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]
  have hRR : Real.sqrt (frobNormSq (R * R)) ≤ r * r := hmul_sqrt R R
  have hRRR : Real.sqrt (frobNormSq (R * R * R)) ≤ r * r * r := by
    calc Real.sqrt (frobNormSq ((R * R) * R))
        ≤ Real.sqrt (frobNormSq (R * R)) * r := hmul_sqrt (R * R) R
      _ ≤ (r * r) * r := mul_le_mul_of_nonneg_right hRR hr0
  rw [hident]
  calc Real.sqrt (frobNormSq (((3 / 4 : ℝ) : ℂ) • (R * R) + ((1 / 4 : ℝ) : ℂ) • (R * R * R)))
      ≤ Real.sqrt (frobNormSq (((3 / 4 : ℝ) : ℂ) • (R * R))) +
          Real.sqrt (frobNormSq (((1 / 4 : ℝ) : ℂ) • (R * R * R))) :=
        sqrt_frobNormSq_add_le _ _
    _ = (3 / 4 : ℝ) * Real.sqrt (frobNormSq (R * R)) +
          (1 / 4 : ℝ) * Real.sqrt (frobNormSq (R * R * R)) := by
        rw [hsmul_sqrt (by positivity), hsmul_sqrt (by positivity)]
    _ ≤ (3 / 4 : ℝ) * (r * r) + (1 / 4 : ℝ) * (r * r * r) := by linarith
    _ ≤ r ^ 2 := by
        have hr3 : r * r * r ≤ (r * r) * 1 :=
          mul_le_mul_of_nonneg_left hR1 (mul_nonneg hr0 hr0)
        nlinarith

private theorem nsIterLocal_tendsto_rgPolarUnitaryProj {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ)
    (hfrob : frobNormSq (1 - star M * M) < 1) :
    Tendsto (nsIterLocal M) atTop (nhds (rgPolarUnitaryProj M)) := by
  let q := Real.sqrt (frobNormSq (1 - star M * M))
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    rw [Real.sqrt_lt' zero_lt_one, one_pow]
    exact hfrob
  have hrec : ∀ k : ℕ,
      Real.sqrt (frobNormSq (1 - star (nsIterLocal M k) * nsIterLocal M k)) ≤ q ^ (k + 1) ∧
      rgPolarUnitaryProj (nsIterLocal M k) = rgPolarUnitaryProj M := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, rfl⟩
        change q ≤ q ^ 1
        rw [pow_one]
    | succ k ih =>
        have hqk_lt1 : q ^ (k + 1) < 1 := pow_lt_one₀ hq0 hq_lt1 (Nat.succ_ne_zero k)
        have hdef_k_lt1 :
            frobNormSq (1 - star (nsIterLocal M k) * nsIterLocal M k) < 1 := by
          have hle := le_trans ih.1 (le_of_lt hqk_lt1)
          have hlt := lt_of_le_of_lt ih.1 hqk_lt1
          have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
          rwa [Real.sq_sqrt (frobNormSq_nonneg _), one_pow] at hsq
        have hstep := nsStep_defect_frob_le (nsIterLocal M k)
          (le_trans ih.1 (le_of_lt hqk_lt1))
        have hpow_le : (q ^ (k + 1)) ^ 2 ≤ q ^ (k + 2) := by
          have h1 : (q ^ (k + 1)) ^ 2 = q ^ (2 * k + 2) := by ring
          rw [h1]
          exact pow_le_pow_of_le_one hq0 (le_of_lt hq_lt1) (by omega)
        have hdef_next :
            Real.sqrt
              (frobNormSq (1 - star (nsIterLocal M (k + 1)) * nsIterLocal M (k + 1))) ≤
              q ^ (k + 2) :=
          le_trans hstep
            (le_trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) ih.1 2) hpow_le)
        have hdef_next_lt1 :
            frobNormSq (1 - star (nsIterLocal M (k + 1)) * nsIterLocal M (k + 1)) < 1 := by
          have hqk2_lt1 : q ^ (k + 2) < 1 := pow_lt_one₀ hq0 hq_lt1 (by omega)
          have hlt := lt_of_le_of_lt hdef_next hqk2_lt1
          have hsq := pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
          rwa [Real.sq_sqrt (frobNormSq_nonneg _), one_pow] at hsq
        have hproj_eq :
            rgPolarUnitaryProj (nsIterLocal M (k + 1)) =
              rgPolarUnitaryProj (nsIterLocal M k) := by
          have hsh : nsIterLocal M (k + 1) = nsIterLocal (nsIterLocal M k) 1 := rfl
          rw [hsh]
          unfold rgPolarUnitaryProj
          rw [← hsh]
          simp only [hdef_next_lt1, hdef_k_lt1, ↓reduceIte]
          change limUnder atTop (nsIterLocal (nsIterLocal (nsIterLocal M k) 1)) =
            limUnder atTop (nsIterLocal (nsIterLocal M k))
          have hfun :
              nsIterLocal (nsIterLocal (nsIterLocal M k) 1) =
                (nsIterLocal (nsIterLocal M k)) ∘ (fun m : ℕ => m + 1) := by
            funext m
            exact nsIterLocal_shift_one (nsIterLocal M k) m
          rw [hfun]
          unfold limUnder
          rw [← Filter.map_map, Filter.map_add_atTop_eq_nat 1]
        exact ⟨hdef_next, hproj_eq.trans ih.2⟩
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow_zero : Tendsto (fun k : ℕ => q ^ (k + 1)) atTop (nhds 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq_lt1).mul_const q
  have h1_sub : 0 < 1 - q := sub_pos.mpr hq_lt1
  have hbound_zero :
      Tendsto (fun k : ℕ => (q ^ (k + 1)) / (Real.sqrt 2 * (1 - q))) atTop (nhds 0) := by
    simpa only [zero_div] using hpow_zero.div_const (Real.sqrt 2 * (1 - q))
  rcases (Metric.tendsto_atTop.mp hbound_zero) ε hε with ⟨K, hK⟩
  refine ⟨K, fun k hk => ?_⟩
  have hqk_le_q : q ^ (k + 1) ≤ q := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one hq0 (le_of_lt hq_lt1) (Nat.succ_pos k)
  let qk := Real.sqrt (frobNormSq (1 - star (nsIterLocal M k) * nsIterLocal M k))
  have hqk_le : qk ≤ q ^ (k + 1) := (hrec k).1
  have hqk_lt1 : qk < 1 := lt_of_le_of_lt (le_trans hqk_le hqk_le_q) hq_lt1
  have hdef_lt1 : frobNormSq (1 - star (nsIterLocal M k) * nsIterLocal M k) < 1 := by
    have hsq := pow_lt_pow_left₀ hqk_lt1 (Real.sqrt_nonneg _) (by decide : 2 ≠ 0)
    rwa [Real.sq_sqrt (frobNormSq_nonneg _), one_pow] at hsq
  have hcl := ((rgPolarUnitaryProj_exact_unitarity_and_staple_stability.1
    (nsIterLocal M k)).1 hdef_lt1).2.2.2
  rw [(hrec k).2] at hcl
  have hentry_le :
      ‖nsIterLocal M k i j - rgPolarUnitaryProj M i j‖ ≤
        Real.sqrt (frobNormSq (rgPolarUnitaryProj M - nsIterLocal M k)) := by
    rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    unfold frobNormSq
    exact le_trans
      (Finset.single_le_sum
        (f := fun b : Fin N => ‖(rgPolarUnitaryProj M - nsIterLocal M k) i b‖ ^ 2)
        (fun b _ => sq_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum
        (f := fun a : Fin N => ∑ b : Fin N,
          ‖(rgPolarUnitaryProj M - nsIterLocal M k) a b‖ ^ 2)
        (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ i))
  have h1_sub_qk : 1 - q ≤ 1 - qk := by linarith [le_trans hqk_le hqk_le_q]
  have hdiv_le :
      qk / (Real.sqrt 2 * (1 - qk)) ≤ (q ^ (k + 1)) / (Real.sqrt 2 * (1 - q)) := by
    refine div_le_div₀ (pow_nonneg hq0 (k + 1)) hqk_le
      (mul_pos (Real.sqrt_pos.mpr zero_lt_two) h1_sub)
      (mul_le_mul_of_nonneg_left h1_sub_qk (Real.sqrt_nonneg 2))
  have hK_lt := hK k hk
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (pow_nonneg hq0 _) (by positivity))] at hK_lt
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (le_trans hentry_le (le_trans hcl hdiv_le)) hK_lt

private theorem measurable_to_SUN_of_entries {X : Type*} [MeasurableSpace X] {N : ℕ}
    (f : X → SUN N) (hf : ∀ i j : Fin N, Measurable (fun x => (f x).1 i j)) :
    Measurable f := by
  let ι : SUN N → (Fin N → Fin N → ℂ) := fun W i j => W.1 i j
  have hsub : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
  have hι_cont : Continuous ι :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply j).comp ((continuous_apply i).comp hsub)
  have hι_inj : Function.Injective ι := fun W₁ W₂ h =>
    Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j)
  rw [← (hι_cont.isClosedEmbedding hι_inj).measurableEmbedding.measurable_comp_iff]
  exact Measurable.of_eval fun i => Measurable.of_eval fun j => hf i j

private theorem measurable_nsIterLocal_entry {X : Type*} [MeasurableSpace X] {N : ℕ}
    {M : X → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ i j : Fin N, Measurable (fun x => M x i j)) :
    ∀ (k : ℕ) (i j : Fin N), Measurable (fun x => nsIterLocal (M x) k i j)
  | 0, i, j => hM i j
  | k + 1, i, j => by
      have ih := fun a b : Fin N => measurable_nsIterLocal_entry hM k a b
      have heq :
          (fun x : X => nsIterLocal (M x) (k + 1) i j) =
            fun x =>
              let Y := nsIterLocal (M x) k
              Y i j + ((1 / 2 : ℝ) : ℂ) *
                ∑ l : Fin N, Y i l *
                  ((1 : Matrix (Fin N) (Fin N) ℂ) l j -
                    ∑ m : Fin N, star (Y m l) * Y m j) := by
        funext x
        change (nsIterLocal (M x) k +
          ((1 / 2 : ℝ) : ℂ) •
            (nsIterLocal (M x) k *
              (1 - star (nsIterLocal (M x) k) * nsIterLocal (M x) k))) i j = _
        simp [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply,
          Matrix.star_apply, smul_eq_mul]
      rw [heq]
      refine (ih i j).add (measurable_const.mul (Finset.measurable_sum _ fun l _ => ?_))
      exact (ih i l).mul (measurable_const.sub
        (Finset.measurable_sum _ fun m _ =>
          (continuous_star.measurable.comp (ih m l)).mul (ih m j)))

private theorem measurable_rgPolarUnitaryProj_entry {X : Type*} [MeasurableSpace X] {N : ℕ}
    {M : X → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ i j : Fin N, Measurable (fun x => M x i j))
    (i j : Fin N) :
    Measurable (fun x => rgPolarUnitaryProj (M x) i j) := by
  have hdef_meas : Measurable (fun x : X => frobNormSq (1 - star (M x) * M x)) := by
    have heq : (fun x : X => frobNormSq (1 - star (M x) * M x)) =
        fun x => ∑ a : Fin N, ∑ b : Fin N,
          ‖(1 : Matrix (Fin N) (Fin N) ℂ) a b -
            ∑ m : Fin N, star (M x m a) * M x m b‖ ^ 2 := by
      funext x
      unfold frobNormSq
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.star_apply]
    rw [heq]
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    refine ((measurable_const.sub (Finset.measurable_sum _ fun m _ => ?_)).norm).pow_const 2
    exact (continuous_star.measurable.comp (hM m a)).mul (hM m b)
  let B : Set X := { x : X | frobNormSq (1 - star (M x) * M x) < 1 }
  have hB_meas : MeasurableSet B := measurableSet_lt hdef_meas measurable_const
  let fk : ℕ → X → ℂ := fun k => B.indicator (fun x => nsIterLocal (M x) k i j)
  have hfk_meas : ∀ k : ℕ, Measurable (fk k) := fun k =>
    (measurable_nsIterLocal_entry hM k i j).indicator hB_meas
  have hfk_tendsto :
      Tendsto fk atTop (nhds (fun x : X => rgPolarUnitaryProj (M x) i j)) := by
    rw [tendsto_pi_nhds]
    intro x
    by_cases hx : x ∈ B
    · simp only [fk, Set.indicator_of_mem hx]
      have ht := nsIterLocal_tendsto_rgPolarUnitaryProj (M x) hx
      exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ht i) j
    · simp only [fk, Set.indicator_of_notMem hx]
      have hx' : ¬ (frobNormSq (1 - star (M x) * M x) < 1) := hx
      have h0 : rgPolarUnitaryProj (M x) i j = 0 := by
        unfold rgPolarUnitaryProj
        simp [hx']
      rw [h0]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable hfk_meas hfk_tendsto

private theorem measurable_rgSUNProj_comp {X : Type*} [MeasurableSpace X] {N : ℕ}
    {M : X → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ i j : Fin N, Measurable (fun x => M x i j))
    {fallback : X → SUN N} (hfb : Measurable fallback) :
    Measurable (fun x => rgSUNProj (M x) (fallback x)) := by
  have hdef_meas : Measurable (fun x : X => frobNormSq (1 - star (M x) * M x)) := by
    have heq : (fun x : X => frobNormSq (1 - star (M x) * M x)) =
        fun x => ∑ a : Fin N, ∑ b : Fin N,
          ‖(1 : Matrix (Fin N) (Fin N) ℂ) a b -
            ∑ m : Fin N, star (M x m a) * M x m b‖ ^ 2 := by
      funext x
      unfold frobNormSq
      simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.star_apply]
    rw [heq]
    refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
    refine ((measurable_const.sub (Finset.measurable_sum _ fun m _ => ?_)).norm).pow_const 2
    exact (continuous_star.measurable.comp (hM m a)).mul (hM m b)
  let S : Set X := { x : X | frobNormSq (1 - star (M x) * M x) < 1 }
  have hS_meas : MeasurableSet S := measurableSet_lt hdef_meas measurable_const
  have hUp_entry : ∀ i j : Fin N, Measurable (fun x => rgPolarUnitaryProj (M x) i j) :=
    fun i j => measurable_rgPolarUnitaryProj_entry hM i j
  have hUp_pi : Measurable (fun x : X => (fun i j : Fin N => rgPolarUnitaryProj (M x) i j)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => hUp_entry i j
  have hcont_det_pi :
      Continuous (fun A : Fin N → Fin N → ℂ => (Matrix.of A).det) :=
    Continuous.matrix_det continuous_id
  have hdet_meas : Measurable (fun x : X => (rgPolarUnitaryProj (M x)).det) :=
    hcont_det_pi.measurable.comp hUp_pi
  have hphase_meas :
      Measurable (fun x : X =>
        Complex.exp
          (((-Complex.arg (rgPolarUnitaryProj (M x)).det / (N : ℝ) : ℝ) : ℂ) * Complex.I)) := by
    have harg : Measurable (fun x : X =>
        -Complex.arg (rgPolarUnitaryProj (M x)).det / (N : ℝ)) :=
      ((Complex.measurable_arg.comp hdet_meas).neg).div_const (N : ℝ)
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp harg).mul measurable_const)
  refine measurable_to_SUN_of_entries _ fun i j => ?_
  have hsub : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
  have hentry_cont : Continuous (fun W : SUN N => W.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hsub)
  have hfb_ij : Measurable (fun x : X => (fallback x).1 i j) :=
    hentry_cont.measurable.comp hfb
  have heq :
      (fun x : X => (rgSUNProj (M x) (fallback x)).1 i j) =
        fun x =>
          if frobNormSq (1 - star (M x) * M x) < 1 then
            Complex.exp
              (((-Complex.arg (rgPolarUnitaryProj (M x)).det / (N : ℝ) : ℝ) : ℂ) * Complex.I) *
              rgPolarUnitaryProj (M x) i j
          else
            (fallback x).1 i j := by
    funext x
    unfold rgSUNProj
    by_cases hx : frobNormSq (1 - star (M x) * M x) < 1 <;>
      simp [hx, Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact Measurable.ite hS_meas (hphase_meas.mul (hUp_entry i j)) hfb_ij

private theorem norm_exp_ofReal_mul_I_sub_one (φ : ℝ) :
    ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (φ / 2)| := by
  have hsq : ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (φ / 2)|) ^ 2 := by
    rw [Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
    have hre : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1).re =
        Real.cos φ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1).im =
        Real.sin φ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    rw [Complex.normSq_apply, hre, him, mul_pow, sq_abs]
    have h2 : φ = 2 * (φ / 2) := by ring
    conv_lhs => rw [h2]
    rw [Real.cos_two_mul, Real.sin_two_mul]
    have hpyth := Real.sin_sq_add_cos_sq (φ / 2)
    nlinarith [hpyth]
  have hnn : 0 ≤ 2 * |Real.sin (φ / 2)| := by positivity
  calc ‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖
      = Real.sqrt (‖Complex.exp ((φ : ℂ) * Complex.I) - 1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((2 * |Real.sin (φ / 2)|) ^ 2) := by rw [hsq]
    _ = 2 * |Real.sin (φ / 2)| := Real.sqrt_sq hnn

private theorem norm_phaseRoot_sub_one_le_of_norm_one {N : ℕ} (hN : 1 ≤ N)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖Complex.exp (((-Complex.arg z / (N : ℝ) : ℝ) : ℂ) * Complex.I) - 1‖ ≤
      (Real.pi / (2 * (N : ℝ))) * ‖z - 1‖ := by
  let θ := Complex.arg z
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_abs : |θ| ≤ Real.pi := Complex.abs_arg_le_pi z
  have hz_polar : Complex.exp ((θ : ℂ) * Complex.I) = z := by
    have hp := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at hp
    exact hp
  let u : ℝ := |θ| / 2
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu_pi2 : u ≤ Real.pi / 2 := by dsimp only [u]; linarith
  have huN0 : 0 ≤ u / (N : ℝ) := div_nonneg hu0 (le_of_lt hN_pos)
  have huN_pi2 : u / (N : ℝ) ≤ Real.pi / 2 := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact le_trans (div_le_self hu0 hN1) hu_pi2
  have hsin_u : |Real.sin (θ / 2)| = Real.sin u := by
    have h1 : |Real.sin (θ / 2)| = Real.sin (|θ / 2|) := by
      rcases le_total 0 (θ / 2) with h | h
      · rw [abs_of_nonneg h]
        exact abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [(abs_le.mp hθ_abs).2]))
      · rw [abs_of_nonpos h]
        have hneg : 0 ≤ -(θ / 2) := by linarith
        have hsin_nn : 0 ≤ Real.sin (-(θ / 2)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hneg (by linarith [(abs_le.mp hθ_abs).1])
        calc |Real.sin (θ / 2)|
            = |-Real.sin (-(θ / 2))| := by rw [Real.sin_neg, neg_neg]
          _ = |Real.sin (-(θ / 2))| := abs_neg _
          _ = Real.sin (-(θ / 2)) := abs_of_nonneg hsin_nn
    have h2 : |θ / 2| = u := by
      dsimp only [u]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    rw [h1, h2]
  have hsin_uN : |Real.sin ((-θ / (N : ℝ)) / 2)| = Real.sin (u / (N : ℝ)) := by
    have hrew : (-θ / (N : ℝ)) / 2 = -(θ / (2 * (N : ℝ))) := by ring
    rw [hrew, Real.sin_neg, abs_neg]
    have h1 : |Real.sin (θ / (2 * (N : ℝ)))| = Real.sin (|θ / (2 * (N : ℝ))|) := by
      rcases le_total 0 (θ / (2 * (N : ℝ))) with h | h
      · rw [abs_of_nonneg h]
        have hle : θ / (2 * (N : ℝ)) ≤ u / (N : ℝ) := by
          have heq : θ / (2 * (N : ℝ)) = (θ / 2) / (N : ℝ) := by ring
          rw [heq]
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right (le_abs_self θ) (by positivity)) (le_of_lt hN_pos)
        exact abs_of_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi h
            (le_trans hle (le_trans huN_pi2 (by linarith [Real.pi_pos]))))
      · rw [abs_of_nonpos h]
        have hneg : 0 ≤ -(θ / (2 * (N : ℝ))) := by linarith
        have hle : -(θ / (2 * (N : ℝ))) ≤ u / (N : ℝ) := by
          have heq : -(θ / (2 * (N : ℝ))) = ((-θ) / 2) / (N : ℝ) := by ring
          rw [heq]
          exact div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_right (neg_le_abs θ) (by positivity)) (le_of_lt hN_pos)
        have hsin_nn : 0 ≤ Real.sin (-(θ / (2 * (N : ℝ)))) :=
          Real.sin_nonneg_of_nonneg_of_le_pi hneg
            (le_trans hle (le_trans huN_pi2 (by linarith [Real.pi_pos])))
        calc |Real.sin (θ / (2 * (N : ℝ)))|
            = |-Real.sin (-(θ / (2 * (N : ℝ))))| := by rw [Real.sin_neg, neg_neg]
          _ = |Real.sin (-(θ / (2 * (N : ℝ))))| := abs_neg _
          _ = Real.sin (-(θ / (2 * (N : ℝ)))) := abs_of_nonneg hsin_nn
    have h2 : |θ / (2 * (N : ℝ))| = u / (N : ℝ) := by
      dsimp only [u]
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (N : ℝ))]
      ring
    rw [h1, h2]
  have hnorm_z : ‖z - 1‖ = 2 * Real.sin u := by
    rw [← hz_polar, norm_exp_ofReal_mul_I_sub_one, hsin_u]
  have hnorm_ζ :
      ‖Complex.exp (((-θ / (N : ℝ) : ℝ) : ℂ) * Complex.I) - 1‖ =
        2 * Real.sin (u / (N : ℝ)) := by
    rw [norm_exp_ofReal_mul_I_sub_one, hsin_uN]
  have hjordan : (2 / Real.pi) * u ≤ Real.sin u := Real.mul_le_sin hu0 hu_pi2
  have hu_le : u ≤ (Real.pi / 2) * Real.sin u := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h1 := mul_le_mul_of_nonneg_left hjordan (le_of_lt (half_pos hpi_pos))
    have h2 : (Real.pi / 2) * ((2 / Real.pi) * u) = u := by
      field_simp [ne_of_gt hpi_pos]
    rwa [h2] at h1
  rw [hnorm_ζ, hnorm_z]
  calc 2 * Real.sin (u / (N : ℝ))
      ≤ 2 * (u / (N : ℝ)) := mul_le_mul_of_nonneg_left (Real.sin_le huN0) zero_le_two
    _ ≤ 2 * (((Real.pi / 2) * Real.sin u) / (N : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hu_le (le_of_lt hN_pos)) zero_le_two
    _ = (Real.pi / (2 * (N : ℝ))) * (2 * Real.sin u) := by ring

/-- **Complex Hadamard Determinant Inequality, Sharp Unitary Determinant Lipschitz Bound, and
Dimension-Free Special-Unitary (`SU(N)`, `det = 1`) Polar-Determinant RG Projection**:
1. **Complex Hadamard & Sharp Unitary Determinant Lipschitz Bound**:
   - Every `A ∈ M_N(ℂ)` satisfies `‖A.det‖² ≤ ∏_{i : Fin N} ∑_{j : Fin N} ‖A_{ij}‖²`;
   - Every unitary matrix `U ∈ U(N)` satisfies the sharp Lipschitz bound
     `‖U.det - 1‖ ≤ √N ‖U - I_N‖_F`.
2. **Exact `SU(N)` Idempotence, Borel Measurability, and Unconditional Two-Sided `SU(N)` Gauge
   Equivariance**:
   - For every measurable space `X`, entrywise measurable `M : X → M_N(ℂ)`, and measurable
     `fallback : X → SUN N`, `Measurable (fun x => rgSUNProj (M x) (fallback x))`;
   - Whenever `M ∈ SU(N)`, `(rgSUNProj M fallback).1 = M`;
   - For all `gL, gR : SUN N`, every `M ∈ M_N(ℂ)` (inside or outside the polar convergence ball),
     and every `fallback : SUN N`,
     `rgSUNProj (gL.1 * M * gR.1) (gL * fallback * gR) = gL * rgSUNProj M fallback * gR`.
3. **Dimension-Free (`N`-Independent) `SU(N)` Closeness on the Polar Convergence Ball**:
   - Whenever `frobNormSq (1 - star M * M) < 1` and `W : SUN N`,
     `‖(rgSUNProj M W).1 - W.1‖_F ≤ (1 + π / 2) ‖rgPolarUnitaryProj M - W.1‖_F` and
     `frobNormSq ((rgSUNProj M W).1 - W.1) ≤ 9 * frobNormSq (rgPolarUnitaryProj M - W.1)`. -/
theorem unitary_det_lipschitz_and_rgSUNProj_dimensionFree_stability :
    (∀ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ),
      ‖A.det‖ ^ 2 ≤ ∏ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2) ∧
    (∀ {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ},
      U ∈ Matrix.unitaryGroup (Fin N) ℂ →
        ‖U.det - 1‖ ≤ Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq (U - 1))) ∧
    (∀ {X : Type} [MeasurableSpace X] {N : ℕ}
      {M : X → Matrix (Fin N) (Fin N) ℂ} {fallback : X → SUN N},
      (∀ i j : Fin N, Measurable (fun x => M x i j)) →
      Measurable fallback →
        Measurable (fun x => rgSUNProj (M x) (fallback x))) ∧
    (∀ {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ},
      M ∈ Matrix.specialUnitaryGroup (Fin N) ℂ →
      ∀ fallback : SUN N, (rgSUNProj M fallback).1 = M) ∧
    (∀ {N : ℕ} (gL gR : SUN N) (M : Matrix (Fin N) (Fin N) ℂ) (fallback : SUN N),
      rgSUNProj (gL.1 * M * gR.1) (gL * fallback * gR) = gL * rgSUNProj M fallback * gR) ∧
    (∀ {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (W : SUN N),
      frobNormSq (1 - star M * M) < 1 →
        Real.sqrt (frobNormSq ((rgSUNProj M W).1 - W.1)) ≤
          (1 + Real.pi / 2) * Real.sqrt (frobNormSq (rgPolarUnitaryProj M - W.1)) ∧
        frobNormSq ((rgSUNProj M W).1 - W.1) ≤
          9 * frobNormSq (rgPolarUnitaryProj M - W.1)) := by
  refine ⟨fun A => norm_det_sq_le_prod_rowNormSq A,
    fun hU => norm_det_sub_one_le_sqrt_mul_frobNorm hU,
    fun hM hfb => measurable_rgSUNProj_comp hM hfb, ?_, ?_, ?_⟩
  · intro N M hM fallback
    rcases Matrix.mem_specialUnitaryGroup_iff.mp hM with ⟨hM_u, hM_det⟩
    have hstarM : star M * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM_u
    have hfrob : frobNormSq (1 - star M * M) < 1 := by
      rw [hstarM, sub_self]
      have h0 : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [frobNormSq]
      linarith
    have hUp_eq : rgPolarUnitaryProj M = M :=
      (rgPolarUnitaryProj_exact_unitarity_and_staple_stability.1 M).2 hM_u
    unfold rgSUNProj
    simp only [hfrob, ↓reduceDIte, hUp_eq, hM_det, Complex.arg_one, neg_zero, zero_div,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  · intro N gL gR M fallback
    rcases Matrix.mem_specialUnitaryGroup_iff.mp gL.2 with ⟨hgL_u, hgL_det⟩
    rcases Matrix.mem_specialUnitaryGroup_iff.mp gR.2 with ⟨hgR_u, hgR_det⟩
    have hgL_star : star gL.1 * gL.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hgL_u
    have hgR_star : star gR.1 * gR.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hgR_u
    have hgR_star_r : gR.1 * star gR.1 = 1 := Matrix.mem_unitaryGroup_iff.mp hgR_u
    have hstar_gR_u : star gR.1 ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      rw [star_star, hgR_star]
    have hfrob_eq :
        frobNormSq (1 - star (gL.1 * M * gR.1) * (gL.1 * M * gR.1)) =
          frobNormSq (1 - star M * M) := by
      have h1 :
          1 - star (gL.1 * M * gR.1) * (gL.1 * M * gR.1) =
            star gR.1 * (1 - star M * M) * gR.1 := by
        simp only [star_mul]
        calc 1 - star gR.1 * (star M * star gL.1) * (gL.1 * M * gR.1)
            = star gR.1 * gR.1 -
                star gR.1 * (star M * ((star gL.1 * gL.1) * M) * gR.1) := by
                rw [hgR_star]
                simp only [Matrix.mul_assoc]
          _ = star gR.1 * (1 - star M * M) * gR.1 := by
                rw [hgL_star, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
                  Matrix.sub_mul]
                simp only [Matrix.mul_assoc]
      rw [h1, frobNormSq_mul_unitary_right _ hgR_u, frobNormSq_unitary_mul_left hstar_gR_u]
    apply Subtype.ext
    unfold rgSUNProj
    by_cases hfrob : frobNormSq (1 - star M * M) < 1
    · have hfrob' : frobNormSq (1 - star (gL.1 * M * gR.1) * (gL.1 * M * gR.1)) < 1 := by
        rwa [hfrob_eq]
      simp only [hfrob, hfrob', ↓reduceDIte]
      have hcov_polar :
          rgPolarUnitaryProj (gL.1 * M * gR.1) = gL.1 * rgPolarUnitaryProj M * gR.1 :=
        rgPolarUnitaryProj_exact_unitarity_and_staple_stability.2.1 hgL_u hgR_u M
      have hdet_eq : (rgPolarUnitaryProj (gL.1 * M * gR.1)).det =
          (rgPolarUnitaryProj M).det := by
        rw [hcov_polar, Matrix.det_mul, Matrix.det_mul, hgL_det, hgR_det, one_mul, mul_one]
      rw [hdet_eq, hcov_polar]
      change _ = gL.1 * (_ • rgPolarUnitaryProj M) * gR.1
      rw [Matrix.mul_smul, Matrix.smul_mul]
    · have hfrob' : ¬ (frobNormSq (1 - star (gL.1 * M * gR.1) * (gL.1 * M * gR.1)) < 1) := by
        rwa [hfrob_eq]
      simp only [hfrob, hfrob', ↓reduceDIte]
  · intro N M W hfrob
    by_cases hN0 : N = 0
    · subst hN0
      have hsub : ∀ A B : Matrix (Fin 0) (Fin 0) ℂ, frobNormSq (A - B) = 0 := by
        intro A B; simp [frobNormSq]
      rw [hsub, hsub, Real.sqrt_zero, mul_zero, mul_zero]
      exact ⟨le_refl 0, le_refl 0⟩
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      have hUp : rgPolarUnitaryProj M ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        ((rgPolarUnitaryProj_exact_unitarity_and_staple_stability.1 M).1 hfrob).1
      rcases Matrix.mem_specialUnitaryGroup_iff.mp W.2 with ⟨hW_u, hW_det⟩
      let Up := rgPolarUnitaryProj M
      let V := Up * star W.1
      have hstarW_u : star W.1 ∈ Matrix.unitaryGroup (Fin N) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, star_star]
        exact Matrix.mem_unitaryGroup_iff'.mp hW_u
      have hV_u : V ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        Submonoid.mul_mem _ hUp hstarW_u
      have hV_det : V.det = Up.det := by
        dsimp only [V]
        rw [Matrix.star_eq_conjTranspose, Matrix.det_mul, Matrix.det_conjTranspose,
          hW_det, star_one, mul_one]
      have hV_frob : frobNormSq (V - 1) = frobNormSq (Up - W.1) := by
        have h1 : V - 1 = (Up - W.1) * star W.1 := by
          dsimp only [V]
          rw [Matrix.sub_mul, Matrix.mem_unitaryGroup_iff.mp hW_u]
        rw [h1, frobNormSq_mul_unitary_right _ hstarW_u]
      have hdet_lip : ‖Up.det - 1‖ ≤ Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq (Up - W.1)) := by
        rw [← hV_det, ← hV_frob]
        exact norm_det_sub_one_le_sqrt_mul_frobNorm hV_u
      have hdet_norm : ‖Up.det‖ = 1 := by
        have h1 : star Up.det * Up.det = 1 := by
          have hd := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.mp hUp)
          rwa [Matrix.star_eq_conjTranspose, Matrix.det_mul, Matrix.det_conjTranspose,
            Matrix.det_one] at hd
        have h2 : ‖star Up.det * Up.det‖ = 1 := by rw [h1, norm_one]
        rw [norm_mul, norm_star, ← sq] at h2
        nlinarith [norm_nonneg Up.det]
      let ζ : ℂ := Complex.exp (((-Complex.arg Up.det / (N : ℝ) : ℝ) : ℂ) * Complex.I)
      have hζ_le : ‖ζ - 1‖ ≤ (Real.pi / (2 * (N : ℝ))) * ‖Up.det - 1‖ :=
        norm_phaseRoot_sub_one_le_of_norm_one hN1 hdet_norm
      have hUp_frob : frobNormSq Up = (N : ℝ) := by
        unfold frobNormSq
        have hrow : ∀ i : Fin N, (∑ j : Fin N, ‖Up i j‖ ^ 2) = 1 :=
          fun i => unitary_row_norm_sq_eq_one hUp i
        simp [hrow]
      have hphase_shift :
          Real.sqrt (frobNormSq (ζ • Up - Up)) ≤
            (Real.pi / 2) * Real.sqrt (frobNormSq (Up - W.1)) := by
        have hsmul_sub : ζ • Up - Up = (ζ - 1) • Up := by
          ext i j
          simp [Matrix.sub_apply, Matrix.smul_apply, sub_mul]
        have hfrob_smul : frobNormSq ((ζ - 1) • Up) = ‖ζ - 1‖ ^ 2 * frobNormSq Up := by
          unfold frobNormSq
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [Matrix.smul_apply, mul_pow]
        rw [hsmul_sub, hfrob_smul, hUp_frob, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (norm_nonneg _)]
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
        calc ‖ζ - 1‖ * Real.sqrt (N : ℝ)
            ≤ ((Real.pi / (2 * (N : ℝ))) * ‖Up.det - 1‖) * Real.sqrt (N : ℝ) :=
              mul_le_mul_of_nonneg_right hζ_le (Real.sqrt_nonneg _)
          _ ≤ ((Real.pi / (2 * (N : ℝ))) *
                (Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq (Up - W.1)))) *
                Real.sqrt (N : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdet_lip (by positivity))
                (Real.sqrt_nonneg _)
          _ = (Real.pi / 2) * ((Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / (N : ℝ)) *
                Real.sqrt (frobNormSq (Up - W.1)) := by ring
          _ = (Real.pi / 2) * Real.sqrt (frobNormSq (Up - W.1)) := by
              rw [Real.mul_self_sqrt (le_of_lt hN_pos), div_self hN_ne, mul_one]
      have hproj_val : (rgSUNProj M W).1 = ζ • Up := by
        unfold rgSUNProj
        simp [hfrob, ζ, Up]
      rw [hproj_val]
      have htri :
          Real.sqrt (frobNormSq (ζ • Up - W.1)) ≤
            (1 + Real.pi / 2) * Real.sqrt (frobNormSq (Up - W.1)) := by
        have hsplit : ζ • Up - W.1 = (ζ • Up - Up) + (Up - W.1) := by abel
        rw [hsplit]
        calc Real.sqrt (frobNormSq ((ζ • Up - Up) + (Up - W.1)))
            ≤ Real.sqrt (frobNormSq (ζ • Up - Up)) + Real.sqrt (frobNormSq (Up - W.1)) :=
              sqrt_frobNormSq_add_le _ _
          _ ≤ (Real.pi / 2) * Real.sqrt (frobNormSq (Up - W.1)) +
                Real.sqrt (frobNormSq (Up - W.1)) :=
              add_le_add hphase_shift (le_refl _)
          _ = (1 + Real.pi / 2) * Real.sqrt (frobNormSq (Up - W.1)) := by ring
      refine ⟨htri, ?_⟩
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
      rw [Real.sq_sqrt (frobNormSq_nonneg _), mul_pow,
        Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
      have hc9 : (1 + Real.pi / 2) ^ 2 ≤ (9 : ℝ) := by
        nlinarith [Real.pi_le_four, Real.pi_pos]
      exact le_trans hsq (mul_le_mul_of_nonneg_right hc9 (frobNormSq_nonneg _))


/-! ## Section 2: Endomorphic Multi-Step 4D `SU(N)` Lattice RG Flow, Unbroken Multi-Scale `ℤ_N`
Center Symmetry, Flat-Moduli Fixed Points, and Perimeter-Only Wilson-Loop Renormalization -/

/-- Single-step 4D special-unitary (`SU(N)`) renormalization-group coarse-grained gauge
configuration: maps every link `e : Link4D L` to the exact `SU(N)` polar-determinant projection
`rgSUNProj` of its 7-path 4D stapled block average `rgBlockAveragedMatrix (stapled7LinkPaths e U)`,
with gauge-covariant fallback `U e : SUN N` outside the polar convergence ball. -/
noncomputable def rgCoarseGaugeConfig {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) : GaugeConfig N L :=
  fun e => rgSUNProj (rgBlockAveragedMatrix (stapled7LinkPaths e U)) (U e)

/-- `k`-step iterated 4D special-unitary (`SU(N)`) renormalization-group flow
`(rgCoarseGaugeConfig)^[k]` acting endomorphically on `GaugeConfig N L`. -/
noncomputable def rgIteratedGaugeConfig {N : ℕ} {L : Fin 4 → ℕ}
    (k : ℕ) (U : GaugeConfig N L) : GaugeConfig N L :=
  (rgCoarseGaugeConfig)^[k] U

private theorem continuous_stapled7_entry_s2 {N : ℕ} {L : Fin 4 → ℕ}
    (e : Link4D L) (a : Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool)) (i j : Fin N) :
    Continuous (fun U : GaugeConfig N L => (stapled7LinkPaths e U a).1 i j) := by
  have hsub : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
  have hpath : Continuous (fun U : GaugeConfig N L => stapled7LinkPaths e U a) := by
    cases a with
    | none => exact continuous_apply e
    | some q =>
        rcases q with ⟨⟨σ, _⟩, b⟩
        cases b
        · dsimp only [stapled7LinkPaths]
          exact (((continuous_apply (unshiftSite e.1 σ, σ)).inv).mul
            (continuous_apply (unshiftSite e.1 σ, e.2))).mul
            (continuous_apply (shiftSite (unshiftSite e.1 σ) e.2, σ))
        · dsimp only [stapled7LinkPaths]
          exact ((continuous_apply (e.1, σ)).mul
            (continuous_apply (shiftSite e.1 σ, e.2))).mul
            ((continuous_apply (shiftSite e.1 e.2, σ)).inv)
  exact (continuous_apply j).comp ((continuous_apply i).comp (hsub.comp hpath))

private theorem measurable_rgCoarseGaugeConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] :
    Measurable (rgCoarseGaugeConfig (N := N) (L := L)) := by
  refine Measurable.of_eval fun e => ?_
  refine measurable_rgSUNProj_comp (fun i j => ?_) (measurable_pi_apply e)
  have hcont :
      Continuous (fun U : GaugeConfig N L =>
        rgBlockAveragedMatrix (stapled7LinkPaths e U) i j) := by
    have heq :
        (fun U : GaugeConfig N L =>
          rgBlockAveragedMatrix (stapled7LinkPaths e U) i j) =
        fun U =>
          ((1 / (Fintype.card (Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool)) : ℝ) : ℝ) : ℂ) *
            ∑ a : Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool),
              (stapled7LinkPaths e U a).1 i j := by
      funext U
      unfold rgBlockAveragedMatrix
      simp [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [heq]
    exact continuous_const.mul
      (continuous_finsetSum _ fun a _ => continuous_stapled7_entry_s2 e a i j)
  exact hcont.measurable

private theorem measurable_rgIteratedGaugeConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] :
    ∀ k : ℕ, Measurable (rgIteratedGaugeConfig (N := N) (L := L) k)
  | 0 => measurable_id
  | k + 1 => by
      have heq :
          rgIteratedGaugeConfig (N := N) (L := L) (k + 1) =
            (rgIteratedGaugeConfig k) ∘ rgCoarseGaugeConfig := by
        funext U
        unfold rgIteratedGaugeConfig
        exact Function.iterate_succ_apply rgCoarseGaugeConfig k U
      rw [heq]
      exact (measurable_rgIteratedGaugeConfig k).comp measurable_rgCoarseGaugeConfig

private theorem stapled7LinkPaths_gaugeTransform_s2 {N : ℕ} {L : Fin 4 → ℕ}
    (e : Link4D L) (γ : Site4D L → SUN N) (U : GaugeConfig N L)
    (a : Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool)) :
    stapled7LinkPaths e (gaugeTransform γ U) a =
      γ e.1 * stapled7LinkPaths e U a * (γ (shiftSite e.1 e.2))⁻¹ := by
  have hsh_comm : ∀ (w : Site4D L) {σ ρ : Fin 4}, σ ≠ ρ →
      shiftSite (shiftSite w σ) ρ = shiftSite (shiftSite w ρ) σ := by
    intro w σ ρ hne
    unfold shiftSite
    rw [Function.update_of_ne hne.symm, Function.update_of_ne hne, Function.update_comm hne]
  cases a with
  | none => rfl
  | some q =>
      rcases q with ⟨⟨σ, hne⟩, b⟩
      cases b
      · dsimp only [stapled7LinkPaths, gaugeTransform]
        have hz : shiftSite (unshiftSite e.1 σ) σ = e.1 := by
          ext τ; unfold shiftSite unshiftSite
          by_cases hτ : τ = σ
          · subst hτ; simp
          · simp [Function.update_of_ne hτ]
        have hz_comm : shiftSite (shiftSite (unshiftSite e.1 σ) e.2) σ = shiftSite e.1 e.2 := by
          rw [hsh_comm (unshiftSite e.1 σ) hne.symm, hz]
        rw [hz, hz_comm]
        group
      · dsimp only [stapled7LinkPaths, gaugeTransform]
        rw [hsh_comm e.1 hne]
        group

private theorem rgCoarseGaugeConfig_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    rgCoarseGaugeConfig (gaugeTransform γ U) = gaugeTransform γ (rgCoarseGaugeConfig U) := by
  funext e
  unfold rgCoarseGaugeConfig
  have hpaths :
      stapled7LinkPaths e (gaugeTransform γ U) =
        fun a => γ e.1 * stapled7LinkPaths e U a * (γ (shiftSite e.1 e.2))⁻¹ :=
    funext (stapled7LinkPaths_gaugeTransform_s2 e γ U)
  have havg :
      rgBlockAveragedMatrix (stapled7LinkPaths e (gaugeTransform γ U)) =
        (γ e.1).1 * rgBlockAveragedMatrix (stapled7LinkPaths e U) *
          ((γ (shiftSite e.1 e.2))⁻¹).1 := by
    rw [hpaths]
    exact (rgBlockAveragedMatrix_smallField_invertibility_and_staple_concentration.1
      (stapled7LinkPaths e U)).1 (γ e.1) ((γ (shiftSite e.1 e.2))⁻¹)
  rw [havg]
  exact unitary_det_lipschitz_and_rgSUNProj_dimensionFree_stability.2.2.2.2.1
    (γ e.1) ((γ (shiftSite e.1 e.2))⁻¹)
    (rgBlockAveragedMatrix (stapled7LinkPaths e U)) (U e)

private theorem rgIteratedGaugeConfig_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (k : ℕ) (γ : Site4D L → SUN N) (U : GaugeConfig N L) :
    rgIteratedGaugeConfig k (gaugeTransform γ U) =
      gaugeTransform γ (rgIteratedGaugeConfig k U) := by
  induction k generalizing U with
  | zero => rfl
  | succ k ih =>
      unfold rgIteratedGaugeConfig at ih ⊢
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        rgCoarseGaugeConfig_gaugeTransform, ih]

private noncomputable def axisCenterMult_s2 (N : ℕ) [NeZero N] {L : Fin 4 → ℕ}
    (μ : Fin 4) (s₀ : ZMod (L μ)) (m : ZMod N) : GaugeConfig N L :=
  fun e => if e.2 = μ ∧ e.1 μ = s₀ then centerPhase N m else 1

private theorem plaquetteHolonomy_axisCenterMult_s2 {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (μ : Fin 4) (s₀ : ZMod (L μ)) (m : ZMod N) (U : GaugeConfig N L) (p : Plaquette4D L) :
    plaquetteHolonomy (axisCenterMult_s2 N μ s₀ m * U) p = plaquetteHolonomy U p := by
  rcases p with ⟨⟨y, α, γ⟩, hlt⟩
  dsimp only at hlt
  have hne_αγ : α ≠ γ := ne_of_lt hlt
  unfold plaquetteHolonomy axisCenterMult_s2
  dsimp only [Pi.mul_apply]
  by_cases hα : α = μ
  · subst hα
    have hγ : γ ≠ α := hne_αγ.symm
    have hshiftγ : shiftSite y γ α = y α := by
      unfold shiftSite; exact Function.update_of_ne hγ.symm _ y
    simp only [true_and, hγ, false_and, ↓reduceIte, one_mul, hshiftγ]
    by_cases hs : y α = s₀
    · simp only [hs, ↓reduceIte]
      let M : SUN N := U (y, α) * U (shiftSite y α, γ) * (U (shiftSite y γ, α))⁻¹
      have h1 : (centerPhase N m * U (y, α)) * U (shiftSite y α, γ) *
          (centerPhase N m * U (shiftSite y γ, α))⁻¹ =
          (centerPhase N m * M) * (centerPhase N m)⁻¹ := by
        dsimp only [M]; group
      rw [h1, centerPhase_comm_matrix m M]
      dsimp only [M]; group
    · simp [hs]
  · by_cases hγ : γ = μ
    · subst hγ
      have hshiftα : shiftSite y α γ = y γ := by
        unfold shiftSite; exact Function.update_of_ne hne_αγ.symm _ y
      simp only [hα, false_and, true_and, ↓reduceIte, one_mul, hshiftα]
      by_cases hs : y γ = s₀
      · simp only [hs, ↓reduceIte]
        have h1 : U (y, α) * (centerPhase N m * U (shiftSite y α, γ)) *
            (U (shiftSite y γ, α))⁻¹ * (centerPhase N m * U (y, γ))⁻¹ =
            U (y, α) * (centerPhase N m *
              (U (shiftSite y α, γ) * (U (shiftSite y γ, α))⁻¹ * (U (y, γ))⁻¹)) *
              (centerPhase N m)⁻¹ := by
          group
        rw [h1, centerPhase_comm_matrix m
          (U (shiftSite y α, γ) * (U (shiftSite y γ, α))⁻¹ * (U (y, γ))⁻¹)]
        group
      · simp [hs]
    · simp [hα, hγ]

private theorem stapled7LinkPaths_axisCenterMult_s2 {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (μ : Fin 4) (s₀ : ZMod (L μ)) (m : ZMod N) (e : Link4D L) (U : GaugeConfig N L)
    (a : Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool)) :
    stapled7LinkPaths e (axisCenterMult_s2 N μ s₀ m * U) a =
      axisCenterMult_s2 N μ s₀ m e * stapled7LinkPaths e U a := by
  cases a with
  | none => rfl
  | some q =>
      rcases q with ⟨⟨σ, hσ_ne⟩, b⟩
      rcases e with ⟨x, ν⟩
      dsimp only at hσ_ne ⊢
      cases b
      · dsimp only [stapled7LinkPaths, Pi.mul_apply, axisCenterMult_s2]
        by_cases hν : ν = μ
        · subst hν
          have hσμ : σ ≠ ν := hσ_ne
          have hunsh_coord : unshiftSite x σ ν = x ν := by
            unfold unshiftSite; exact Function.update_of_ne hσμ.symm _ x
          simp only [hσμ, false_and, ↓reduceIte, true_and, hunsh_coord, one_mul]
          by_cases hx : x ν = s₀
          · simp only [hx, ↓reduceIte]
            have hcomm : (U (unshiftSite x σ, σ))⁻¹ * centerPhase N m =
                centerPhase N m * (U (unshiftSite x σ, σ))⁻¹ :=
              (centerPhase_comm_matrix m ((U (unshiftSite x σ, σ))⁻¹)).symm
            calc (U (unshiftSite x σ, σ))⁻¹ * (centerPhase N m * U (unshiftSite x σ, ν)) *
                  U (shiftSite (unshiftSite x σ) ν, σ)
                = ((U (unshiftSite x σ, σ))⁻¹ * centerPhase N m) *
                    U (unshiftSite x σ, ν) * U (shiftSite (unshiftSite x σ) ν, σ) := by group
              _ = centerPhase N m *
                    ((U (unshiftSite x σ, σ))⁻¹ * U (unshiftSite x σ, ν) *
                      U (shiftSite (unshiftSite x σ) ν, σ)) := by
                  rw [hcomm]; group
          · simp [hx]
        · simp only [hν, false_and, ↓reduceIte, one_mul]
          by_cases hσ : σ = μ
          · subst hσ
            have hsh_coord : shiftSite (unshiftSite x σ) ν σ = unshiftSite x σ σ := by
              unfold shiftSite; exact Function.update_of_ne (Ne.symm hν) _ _
            simp only [true_and, hsh_coord]
            by_cases hz : unshiftSite x σ σ = s₀
            · simp only [hz, ↓reduceIte]
              have h1 :
                  (centerPhase N m * U (unshiftSite x σ, σ))⁻¹ *
                    U (unshiftSite x σ, ν) *
                    (centerPhase N m * U (shiftSite (unshiftSite x σ) ν, σ)) =
                  (U (unshiftSite x σ, σ))⁻¹ *
                    ((centerPhase N m)⁻¹ * (U (unshiftSite x σ, ν) * centerPhase N m)) *
                    U (shiftSite (unshiftSite x σ) ν, σ) := by
                group
              rw [h1, (centerPhase_comm_matrix m (U (unshiftSite x σ, ν))).symm]
              group
            · simp [hz]
          · simp [hσ]
      · dsimp only [stapled7LinkPaths, Pi.mul_apply, axisCenterMult_s2]
        by_cases hν : ν = μ
        · subst hν
          have hσμ : σ ≠ ν := hσ_ne
          have hsh_coord : shiftSite x σ ν = x ν := by
            unfold shiftSite; exact Function.update_of_ne hσμ.symm _ x
          simp only [hσμ, false_and, ↓reduceIte, true_and, hsh_coord, one_mul]
          by_cases hx : x ν = s₀
          · simp only [hx, ↓reduceIte]
            calc U (x, σ) * (centerPhase N m * U (shiftSite x σ, ν)) * (U (shiftSite x ν, σ))⁻¹
                = (U (x, σ) * centerPhase N m) * U (shiftSite x σ, ν) *
                    (U (shiftSite x ν, σ))⁻¹ := by group
              _ = centerPhase N m *
                    (U (x, σ) * U (shiftSite x σ, ν) * (U (shiftSite x ν, σ))⁻¹) := by
                  rw [(centerPhase_comm_matrix m (U (x, σ))).symm]; group
          · simp [hx]
        · simp only [hν, false_and, ↓reduceIte, one_mul]
          by_cases hσ : σ = μ
          · subst hσ
            have hsh_coord : shiftSite x ν σ = x σ := by
              unfold shiftSite; exact Function.update_of_ne (Ne.symm hν) _ x
            simp only [true_and, hsh_coord]
            by_cases hx : x σ = s₀
            · simp only [hx, ↓reduceIte]
              let M3 := U (x, σ) * U (shiftSite x σ, ν) * (U (shiftSite x ν, σ))⁻¹
              have h1 :
                  (centerPhase N m * U (x, σ)) * U (shiftSite x σ, ν) *
                    (centerPhase N m * U (shiftSite x ν, σ))⁻¹ =
                  (centerPhase N m * M3) * (centerPhase N m)⁻¹ := by
                dsimp only [M3]; group
              rw [h1, centerPhase_comm_matrix m M3]
              dsimp only [M3]; group
            · simp [hx]
          · simp [hσ]

private theorem rgCoarseGaugeConfig_axisCenterMult_s2 {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (μ : Fin 4) (s₀ : ZMod (L μ)) (m : ZMod N) (U : GaugeConfig N L) :
    rgCoarseGaugeConfig (axisCenterMult_s2 N μ s₀ m * U) =
      axisCenterMult_s2 N μ s₀ m * rgCoarseGaugeConfig U := by
  funext e
  unfold rgCoarseGaugeConfig
  dsimp only [Pi.mul_apply]
  have hpaths :
      stapled7LinkPaths e (axisCenterMult_s2 N μ s₀ m * U) =
        fun a => axisCenterMult_s2 N μ s₀ m e * stapled7LinkPaths e U a * (1 : SUN N) := by
    funext a
    rw [stapled7LinkPaths_axisCenterMult_s2, mul_one]
  have havg :
      rgBlockAveragedMatrix (stapled7LinkPaths e (axisCenterMult_s2 N μ s₀ m * U)) =
        (axisCenterMult_s2 N μ s₀ m e).1 *
          rgBlockAveragedMatrix (stapled7LinkPaths e U) * (1 : SUN N).1 := by
    rw [hpaths]
    exact (rgBlockAveragedMatrix_smallField_invertibility_and_staple_concentration.1
      (stapled7LinkPaths e U)).1 (axisCenterMult_s2 N μ s₀ m e) 1
  rw [havg]
  conv_lhs => rw [← mul_one (axisCenterMult_s2 N μ s₀ m e * U e)]
  have heq := unitary_det_lipschitz_and_rgSUNProj_dimensionFree_stability.2.2.2.2.1
    (axisCenterMult_s2 N μ s₀ m e) (1 : SUN N)
    (rgBlockAveragedMatrix (stapled7LinkPaths e U)) (U e)
  rw [heq, mul_one]

private theorem rgIteratedGaugeConfig_axisCenterMult_s2 {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (k : ℕ) (μ : Fin 4) (s₀ : ZMod (L μ)) (m : ZMod N) (U : GaugeConfig N L) :
    rgIteratedGaugeConfig k (axisCenterMult_s2 N μ s₀ m * U) =
      axisCenterMult_s2 N μ s₀ m * rgIteratedGaugeConfig k U := by
  induction k generalizing U with
  | zero => rfl
  | succ k ih =>
      unfold rgIteratedGaugeConfig at ih ⊢
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        rgCoarseGaugeConfig_axisCenterMult_s2, ih]

private theorem axisLineHolonomy_axisCenterMult_s2 {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (μ : Fin 4) (x : Site4D L) (m : ZMod N) (U : GaugeConfig N L) :
    ∀ len : ℕ, 1 ≤ len → len ≤ L μ →
      axisLineHolonomy μ x (axisCenterMult_s2 N μ (x μ) m * U) len =
        centerPhase N m * axisLineHolonomy μ x U len := by
  intro len h1 hL
  induction len with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simp [axisLineHolonomy, axisCenterMult_s2]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hn_lt : n < L μ := by omega
        have hne0 : (n : ZMod (L μ)) ≠ 0 := by
          intro hcast
          have hval := congrArg ZMod.val hcast
          rw [ZMod.val_natCast_of_lt hn_lt, ZMod.val_zero] at hval
          exact hn0 hval
        have hne_x : x μ + (n : ZMod (L μ)) ≠ x μ := by
          intro hadd
          exact hne0 (add_left_cancel (hadd.trans (add_zero (x μ)).symm))
        have hupd : Function.update x μ (x μ + (n : ZMod (L μ))) μ =
            x μ + (n : ZMod (L μ)) := Function.update_self μ _ x
        rw [axisLineHolonomy, axisLineHolonomy, ih hn1 (by omega)]
        simp only [Pi.mul_apply, axisCenterMult_s2, true_and, hupd, hne_x, ↓reduceIte,
          one_mul, mul_assoc]

private theorem norm_axisPolyakovLoopC_le_one_s2 {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D L) (U : GaugeConfig N L) :
    ‖axisPolyakovLoopC μ x U‖ ≤ 1 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  unfold axisPolyakovLoopC
  rw [norm_div, Complex.norm_natCast, div_le_one hNr]
  have hU : (axisLineHolonomy μ x U (L μ)).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (axisLineHolonomy μ x U (L μ)).2).1
  unfold Matrix.trace Matrix.diag
  calc ‖∑ i : Fin N, (axisLineHolonomy μ x U (L μ)).1 i i‖
      ≤ ∑ i : Fin N, ‖(axisLineHolonomy μ x U (L μ)).1 i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => entry_norm_le_one_of_mem_unitaryGroup hU i i
    _ = (N : ℝ) := by simp

private theorem wilsonExpectationC_rgIterated_axisPolyakovLoopC_eq_zero {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) (k : ℕ) (μ : Fin 4) (x : Site4D L) :
    wilsonExpectationC N L β
      (fun U => axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U)) = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hN1 : 1 ≤ N := by omega
  have hLμ : 1 ≤ L μ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (L μ))
  have htwist_P : ∀ (m : ZMod N) (U : GaugeConfig N L),
      axisPolyakovLoopC μ x (rgIteratedGaugeConfig k (axisCenterMult_s2 N μ (x μ) m * U)) =
        centerScalar N m * axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U) := by
    intro m U
    rw [rgIteratedGaugeConfig_axisCenterMult_s2]
    unfold axisPolyakovLoopC
    rw [axisLineHolonomy_axisCenterMult_s2 μ x m (rgIteratedGaugeConfig k U) (L μ) hLμ (le_refl _)]
    change (((centerScalar N m • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (axisLineHolonomy μ x (rgIteratedGaugeConfig k U) (L μ)).1).trace) / (N : ℂ) = _
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
  have htwist_act : ∀ (m : ZMod N) (U : GaugeConfig N L),
      wilsonAction β (axisCenterMult_s2 N μ (x μ) m * U) = wilsonAction β U := by
    intro m U
    unfold wilsonAction
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [plaquetteHolonomy_axisCenterMult_s2]
  have hrot : ∀ m : ZMod N,
      wilsonExpectationC N L β
          (fun U => axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U)) =
        centerScalar N m *
          wilsonExpectationC N L β
            (fun U => axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U)) := by
    intro m
    unfold wilsonExpectationC
    have hint : ∫ U : GaugeConfig N L,
        (boltzmannWeight β U : ℂ) *
          axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U) ∂(configHaar N L) =
        centerScalar N m * ∫ U : GaugeConfig N L,
          (boltzmannWeight β U : ℂ) *
            axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U) ∂(configHaar N L) := by
      let Zm : GaugeConfig N L := axisCenterMult_s2 N μ (x μ) m
      have hleft := integral_mul_left_eq_self (μ := configHaar N L)
        (fun U : GaugeConfig N L =>
          (boltzmannWeight β U : ℂ) * axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U)) Zm
      conv_lhs => rw [← hleft]
      have hfun : (fun U : GaugeConfig N L =>
          (boltzmannWeight β (Zm * U) : ℂ) *
            axisPolyakovLoopC μ x (rgIteratedGaugeConfig k (Zm * U))) =
          fun U => centerScalar N m *
            ((boltzmannWeight β U : ℂ) * axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U)) := by
        funext U
        rw [boltzmannWeight, htwist_act m U, htwist_P m U, ← boltzmannWeight]
        ring
      rw [hfun, integral_const_mul]
    conv_lhs => rw [hint]
    rw [mul_div_assoc]
  have hsum :
      (∑ _m : ZMod N,
        wilsonExpectationC N L β (fun U => axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U))) =
      (∑ m : ZMod N, centerScalar N m) *
        wilsonExpectationC N L β (fun U => axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => hrot m
  rw [sum_centerScalar_eq_zero hN, zero_mul, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul] at hsum
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hsum).resolve_left hNc

private theorem rgCoarseGaugeConfig_eq_self_of_all_plaquettes_one {N : ℕ} {L : Fin 4 → ℕ}
    {U : GaugeConfig N L}
    (hflat : ∀ p : Plaquette4D L, plaquetteHolonomy U p = 1) :
    rgCoarseGaugeConfig U = U := by
  have hsh_comm : ∀ (w : Site4D L) {σ ρ : Fin 4}, σ ≠ ρ →
      shiftSite (shiftSite w σ) ρ = shiftSite (shiftSite w ρ) σ := by
    intro w σ ρ hne
    unfold shiftSite
    rw [Function.update_of_ne hne.symm, Function.update_of_ne hne, Function.update_comm hne]
  funext e
  have hpath_eq : ∀ a : Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool),
      stapled7LinkPaths e U a = U e := by
    intro a
    cases a with
    | none => rfl
    | some q =>
        rcases q with ⟨⟨σ, hσ_ne⟩, b⟩
        rcases e with ⟨x, μ⟩
        dsimp only at hσ_ne ⊢
        cases b
        · dsimp only [stapled7LinkPaths]
          let z := unshiftSite x σ
          have hz : shiftSite z σ = x := by
            ext τ; dsimp only [z]; unfold shiftSite unshiftSite
            by_cases hτ : τ = σ
            · subst hτ; simp
            · simp [Function.update_of_ne hτ]
          by_cases hlt : μ < σ
          · have hp := hflat ⟨(z, μ, σ), hlt⟩
            unfold plaquetteHolonomy at hp
            dsimp only at hp
            rw [hz] at hp
            calc (U (z, σ))⁻¹ * U (z, μ) * U (shiftSite z μ, σ)
                = (U (z, σ))⁻¹ *
                    ((U (z, μ) * U (shiftSite z μ, σ) * (U (x, μ))⁻¹ * (U (z, σ))⁻¹) *
                      (U (z, σ) * U (x, μ))) := by group
              _ = U (x, μ) := by rw [hp]; group
          · have hσμ : σ < μ := lt_of_le_of_ne (not_lt.mp hlt) hσ_ne
            have hp := hflat ⟨(z, σ, μ), hσμ⟩
            unfold plaquetteHolonomy at hp
            dsimp only at hp
            rw [hz] at hp
            calc (U (z, σ))⁻¹ * U (z, μ) * U (shiftSite z μ, σ)
                = (U (z, σ))⁻¹ *
                    (U (z, σ) * U (x, μ) * (U (shiftSite z μ, σ))⁻¹ * (U (z, μ))⁻¹)⁻¹ *
                    U (z, σ) * U (x, μ) := by group
              _ = U (x, μ) := by rw [hp]; group
        · dsimp only [stapled7LinkPaths]
          by_cases hlt : μ < σ
          · have hp := hflat ⟨(x, μ, σ), hlt⟩
            unfold plaquetteHolonomy at hp
            dsimp only at hp
            calc U (x, σ) * U (shiftSite x σ, μ) * (U (shiftSite x μ, σ))⁻¹
                = (U (x, μ) * U (shiftSite x μ, σ) *
                    (U (shiftSite x σ, μ))⁻¹ * (U (x, σ))⁻¹)⁻¹ * U (x, μ) := by group
              _ = U (x, μ) := by rw [hp]; group
          · have hσμ : σ < μ := lt_of_le_of_ne (not_lt.mp hlt) hσ_ne
            have hp := hflat ⟨(x, σ, μ), hσμ⟩
            unfold plaquetteHolonomy at hp
            dsimp only at hp
            calc U (x, σ) * U (shiftSite x σ, μ) * (U (shiftSite x μ, σ))⁻¹
                = (U (x, σ) * U (shiftSite x σ, μ) *
                    (U (shiftSite x μ, σ))⁻¹ * (U (x, μ))⁻¹) * U (x, μ) := by group
              _ = U (x, μ) := by rw [hp]; group
  have havg_eq : rgBlockAveragedMatrix (stapled7LinkPaths e U) = (U e).1 := by
    let c := Fintype.card (Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool))
    have hc_pos : 0 < c := Fintype.card_pos_iff.mpr ⟨none⟩
    have hc_c : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hc_pos)
    ext i j
    have hij :
        rgBlockAveragedMatrix (stapled7LinkPaths e U) i j =
          ((1 / (c : ℝ) : ℝ) : ℂ) *
            ∑ a : Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool),
              (stapled7LinkPaths e U a).1 i j := by
      unfold rgBlockAveragedMatrix
      simp [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, c]
    rw [hij]
    simp only [hpath_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change ((1 / (c : ℝ) : ℝ) : ℂ) * ((c : ℂ) * (U e).1 i j) = (U e).1 i j
    push_cast
    field_simp [hc_c]
  unfold rgCoarseGaugeConfig
  rw [havg_eq]
  apply Subtype.ext
  exact unitary_det_lipschitz_and_rgSUNProj_dimensionFree_stability.2.2.2.1 (U e).2 (U e)

private def stapleIncidentPlaq_s2 {L : Fin 4 → ℕ} (e : Link4D L)
    (q : { σ : Fin 4 // σ ≠ e.2 } × Bool) : Plaquette4D L :=
  let y := e.1
  let ρ := e.2
  let σ := q.1.1
  let base : Site4D L := if q.2 then y else unshiftSite y σ
  if h : ρ < σ then
    ⟨(base, ρ, σ), h⟩
  else
    ⟨(base, σ, ρ), lt_of_le_of_ne (not_lt.mp h) q.1.2⟩

private theorem stapleIncidentPlaq_mem_incidentPlaquettes_s2 {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (e : Link4D L) (q : { σ : Fin 4 // σ ≠ e.2 } × Bool) :
    stapleIncidentPlaq_s2 e q ∈ incidentPlaquettes e := by
  rcases e with ⟨y, ρ⟩
  rcases q with ⟨⟨σ, hne⟩, b⟩
  dsimp only at hne
  have hz : shiftSite (unshiftSite y σ) σ = y := by
    ext τ; unfold shiftSite unshiftSite
    by_cases hτ : τ = σ
    · subst hτ; simp
    · simp [Function.update_of_ne hτ]
  rw [incidentPlaquettes, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  unfold boundaryFinset
  rw [Finset.mem_image]
  cases b
  · by_cases hlt : ρ < σ
    · refine ⟨⟨2, by decide⟩, Finset.mem_univ _, ?_⟩
      simp [stapleIncidentPlaq_s2, hlt, plaquetteBoundaryLinks, hz]
    · refine ⟨⟨1, by decide⟩, Finset.mem_univ _, ?_⟩
      simp [stapleIncidentPlaq_s2, hlt, plaquetteBoundaryLinks, hz]
  · by_cases hlt : ρ < σ
    · refine ⟨⟨0, by decide⟩, Finset.mem_univ _, ?_⟩
      simp [stapleIncidentPlaq_s2, hlt, plaquetteBoundaryLinks]
    · refine ⟨⟨3, by decide⟩, Finset.mem_univ _, ?_⟩
      simp [stapleIncidentPlaq_s2, hlt, plaquetteBoundaryLinks]

private theorem frobNormSq_sub_comm_s2 {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A - B) = frobNormSq (B - A) := by
  unfold frobNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, norm_sub_rev]

private theorem frobNormSq_sub_eq_mul_inv_sub_one_s2 {N : ℕ} (A B : SUN N) :
    frobNormSq (A.1 - B.1) = frobNormSq ((A * B⁻¹).1 - 1) := by
  have hBinv : (B⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (B⁻¹).2).1
  have h1 : (A.1 - B.1) * (B⁻¹).1 = (A * B⁻¹).1 - 1 := by
    have hBB : B.1 * (B⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
    change (A.1 - B.1) * (B⁻¹).1 = A.1 * (B⁻¹).1 - 1
    rw [Matrix.sub_mul, hBB]
  rw [← frobNormSq_mul_unitary_right _ hBinv, h1]

private theorem frobNormSq_conj_sub_one_s2 {N : ℕ} (g P : SUN N) :
    frobNormSq ((g * P * g⁻¹).1 - 1) = frobNormSq (P.1 - 1) := by
  have hg : g.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have hginv : (g⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (g⁻¹).2).1
  have h1 : (g * P * g⁻¹).1 - 1 = g.1 * (P.1 - 1) * (g⁻¹).1 := by
    have hgg : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    change g.1 * P.1 * (g⁻¹).1 - 1 = _
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hgg]
  rw [h1, frobNormSq_mul_unitary_right _ hginv, frobNormSq_unitary_mul_left hg]

private theorem stapled7LinkPaths_frobNormSq_sub_eq_s2 {N : ℕ} {L : Fin 4 → ℕ}
    (e : Link4D L) (U : GaugeConfig N L) (q : { σ : Fin 4 // σ ≠ e.2 } × Bool) :
    frobNormSq ((stapled7LinkPaths e U (some q)).1 - (U e).1) =
      frobNormSq ((plaquetteHolonomy U (stapleIncidentPlaq_s2 e q)).1 - 1) := by
  rcases q with ⟨⟨σ, hne⟩, b⟩
  have hz : shiftSite (unshiftSite e.1 σ) σ = e.1 := by
    ext τ; unfold shiftSite unshiftSite
    by_cases hτ : τ = σ
    · subst hτ; simp
    · simp [Function.update_of_ne hτ]
  cases b
  · by_cases hlt : e.2 < σ
    · rw [frobNormSq_sub_eq_mul_inv_sub_one_s2,
        ← frobNormSq_conj_sub_one_s2 (U (unshiftSite e.1 σ, σ))]
      congr 2
      dsimp only [stapleIncidentPlaq_s2, stapled7LinkPaths]
      simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
      unfold plaquetteHolonomy
      dsimp only
      rw [hz]
      group
    · rw [frobNormSq_sub_comm_s2, frobNormSq_sub_eq_mul_inv_sub_one_s2,
        ← frobNormSq_conj_sub_one_s2 (U (unshiftSite e.1 σ, σ))]
      congr 2
      dsimp only [stapleIncidentPlaq_s2, stapled7LinkPaths]
      simp only [Bool.false_eq_true, ↓reduceIte, hlt, ↓reduceDIte]
      unfold plaquetteHolonomy
      dsimp only
      rw [hz]
      group
  · by_cases hlt : e.2 < σ
    · rw [frobNormSq_sub_comm_s2, frobNormSq_sub_eq_mul_inv_sub_one_s2]
      congr 2
      dsimp only [stapleIncidentPlaq_s2, stapled7LinkPaths]
      simp only [↓reduceIte, hlt, ↓reduceDIte]
      unfold plaquetteHolonomy
      dsimp only
      group
    · rw [frobNormSq_sub_eq_mul_inv_sub_one_s2]
      congr 2
      dsimp only [stapleIncidentPlaq_s2, stapled7LinkPaths]
      simp only [↓reduceIte, hlt, ↓reduceDIte]
      rfl

private theorem rgCoarseGaugeConfig_link_drift_bounds {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (U : GaugeConfig N L) (e : Link4D L) :
    (∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 / 36 →
      (∀ p ∈ incidentPlaquettes e, frobNormSq ((plaquetteHolonomy U p).1 - 1) ≤ ε) →
        frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1) ≤ 252 * ε) ∧
    (1 ≤ N →
      frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1) ≤
        (252 * (N : ℝ)) *
          ∑ p ∈ incidentPlaquettes e, frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
  have hsmall : ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 / 36 →
      (∀ p ∈ incidentPlaquettes e, frobNormSq ((plaquetteHolonomy U p).1 - 1) ≤ ε) →
        frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1) ≤ 252 * ε := by
    intro ε hε0 hε36 hplaq
    have hV : ∀ a : Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool),
        frobNormSq ((stapled7LinkPaths e U a).1 - (stapled7LinkPaths e U none).1) ≤ ε := by
      intro a
      cases a with
      | none =>
          rw [sub_self]
          have h0 : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [frobNormSq]
          linarith only [h0, hε0]
      | some q =>
          change frobNormSq ((stapled7LinkPaths e U (some q)).1 - (U e).1) ≤ ε
          rw [stapled7LinkPaths_frobNormSq_sub_eq_s2]
          exact hplaq _ (stapleIncidentPlaq_mem_incidentPlaquettes_s2 e q)
    have hε1 : ε < 1 := by linarith only [hε36]
    have hdef_le :
        frobNormSq
          (1 - star (rgBlockAveragedMatrix (stapled7LinkPaths e U)) *
            rgBlockAveragedMatrix (stapled7LinkPaths e U)) ≤ 9 * ε := by
      rw [frobNormSq_sub_comm_s2]
      exact ((rgBlockAveragedMatrix_smallField_invertibility_and_staple_concentration.1
        (stapled7LinkPaths e U)).2 none hε0 hε1 hV).2.1
    have hdef_lt1 :
        frobNormSq
          (1 - star (rgBlockAveragedMatrix (stapled7LinkPaths e U)) *
            rgBlockAveragedMatrix (stapled7LinkPaths e U)) < 1 := by
      linarith only [hdef_le, hε36]
    have hpolar_le :
        frobNormSq
          (rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U)) - (U e).1) ≤
          28 * ε :=
      (rgPolarUnitaryProj_exact_unitarity_and_staple_stability.2.2.1
        (stapled7LinkPaths e U) none hε0 hε36 hV).2
    have hsun_le :=
      (unitary_det_lipschitz_and_rgSUNProj_dimensionFree_stability.2.2.2.2.2
        (rgBlockAveragedMatrix (stapled7LinkPaths e U)) (U e) hdef_lt1).2
    unfold rgCoarseGaugeConfig
    calc frobNormSq ((rgSUNProj (rgBlockAveragedMatrix (stapled7LinkPaths e U)) (U e)).1 - (U e).1)
        ≤ 9 * frobNormSq
            (rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U)) - (U e).1) :=
          hsun_le
      _ ≤ 9 * (28 * ε) := mul_le_mul_of_nonneg_left hpolar_le (by positivity)
      _ = 252 * ε := by ring
  refine ⟨hsmall, fun hN1 => ?_⟩
  let ε_e : ℝ := ∑ p ∈ incidentPlaquettes e, frobNormSq ((plaquetteHolonomy U p).1 - 1)
  have hε_nn : 0 ≤ ε_e := Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  by_cases hle : ε_e ≤ 1 / 36
  · have h1 : frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1) ≤ 252 * ε_e := by
      refine hsmall hε_nn hle fun p hp => ?_
      exact Finset.single_le_sum
        (f := fun q => frobNormSq ((plaquetteHolonomy U q).1 - 1))
        (fun _ _ => frobNormSq_nonneg _) hp
    calc frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)
        ≤ 252 * ε_e := h1
      _ = (252 * 1) * ε_e := by ring
      _ ≤ (252 * (N : ℝ)) * ε_e :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hN1_r (by positivity)) hε_nn
  · have hgt : (1 / 36 : ℝ) < ε_e := not_le.mp hle
    have h4N : frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1) ≤ 4 * (N : ℝ) := by
      have hU' : (rgCoarseGaugeConfig U e).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp (rgCoarseGaugeConfig U e).2).1
      have hU0 : (U e).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp (U e).2).1
      have hfn1 : frobNormSq (rgCoarseGaugeConfig U e).1 = (N : ℝ) := by
        unfold frobNormSq
        simp [unitary_row_norm_sq_eq_one hU']
      have hfn2 : frobNormSq (U e).1 = (N : ℝ) := by
        unfold frobNormSq
        simp [unitary_row_norm_sq_eq_one hU0]
      have htri := sqrt_frobNormSq_add_le (rgCoarseGaugeConfig U e).1 (-(U e).1)
      have hneg : frobNormSq (-(U e).1) = frobNormSq (U e).1 := by
        unfold frobNormSq
        simp
      rw [← sub_eq_add_neg, hneg, hfn1, hfn2] at htri
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
      rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
      have h2 : (Real.sqrt (N : ℝ) + Real.sqrt (N : ℝ)) ^ 2 = 4 * (N : ℝ) := by
        have hs : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
        ring_nf
        nlinarith [hs]
      rwa [h2] at hsq
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith only [h4N, hgt, hN_nn]

private theorem frobNormSq_inv_sub_inv_s2 {N : ℕ} (A B : SUN N) :
    frobNormSq ((A⁻¹).1 - (B⁻¹).1) = frobNormSq (A.1 - B.1) := by
  have hAinv : (A⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (A⁻¹).2).1
  have hBinv : (B⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (B⁻¹).2).1
  have hident : (A⁻¹).1 - (B⁻¹).1 = (A⁻¹).1 * (B.1 - A.1) * (B⁻¹).1 := by
    have hAA : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    have hBB : B.1 * (B⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hBB, Matrix.mul_one, hAA, Matrix.one_mul]
  rw [hident, frobNormSq_mul_unitary_right _ hBinv, frobNormSq_unitary_mul_left hAinv,
    frobNormSq_sub_comm_s2]

private theorem sqrt_frobNormSq_mul_sub_mul_s2 {N : ℕ} (A₁ A₂ B₁ B₂ : SUN N) :
    Real.sqrt (frobNormSq ((A₁ * B₁).1 - (A₂ * B₂).1)) ≤
      Real.sqrt (frobNormSq (A₁.1 - A₂.1)) + Real.sqrt (frobNormSq (B₁.1 - B₂.1)) := by
  have hB₁ : B₁.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp B₁.2).1
  have hA₂ : A₂.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp A₂.2).1
  have hsplit : (A₁ * B₁).1 - (A₂ * B₂).1 = (A₁.1 - A₂.1) * B₁.1 + A₂.1 * (B₁.1 - B₂.1) := by
    change A₁.1 * B₁.1 - A₂.1 * B₂.1 = _
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hsplit]
  calc Real.sqrt (frobNormSq ((A₁.1 - A₂.1) * B₁.1 + A₂.1 * (B₁.1 - B₂.1)))
      ≤ Real.sqrt (frobNormSq ((A₁.1 - A₂.1) * B₁.1)) +
          Real.sqrt (frobNormSq (A₂.1 * (B₁.1 - B₂.1))) :=
        sqrt_frobNormSq_add_le _ _
    _ = Real.sqrt (frobNormSq (A₁.1 - A₂.1)) + Real.sqrt (frobNormSq (B₁.1 - B₂.1)) := by
        rw [frobNormSq_mul_unitary_right _ hB₁, frobNormSq_unitary_mul_left hA₂]

private theorem plaquetteHolonomy_frobNormSq_le_five_mul_s2 {N : ℕ} {L : Fin 4 → ℕ}
    (U' U : GaugeConfig N L) (p : Plaquette4D L) :
    frobNormSq ((plaquetteHolonomy U' p).1 - 1) ≤
      5 * frobNormSq ((plaquetteHolonomy U p).1 - 1) +
        5 * ∑ k : Fin 4,
          frobNormSq ((U' (plaquetteBoundaryLinks p k)).1 - (U (plaquetteBoundaryLinks p k)).1) := by
  let e0 := plaquetteBoundaryLinks p ⟨0, by decide⟩
  let e1 := plaquetteBoundaryLinks p ⟨1, by decide⟩
  let e2 := plaquetteBoundaryLinks p ⟨2, by decide⟩
  let e3 := plaquetteBoundaryLinks p ⟨3, by decide⟩
  have hdiff :
      Real.sqrt (frobNormSq ((plaquetteHolonomy U' p).1 - (plaquetteHolonomy U p).1)) ≤
        Real.sqrt (frobNormSq ((U' e0).1 - (U e0).1)) +
        Real.sqrt (frobNormSq ((U' e1).1 - (U e1).1)) +
        Real.sqrt (frobNormSq ((U' e2).1 - (U e2).1)) +
        Real.sqrt (frobNormSq ((U' e3).1 - (U e3).1)) := by
    unfold plaquetteHolonomy
    have h1 := sqrt_frobNormSq_mul_sub_mul_s2
      (U' e0 * U' e1 * (U' e2)⁻¹) (U e0 * U e1 * (U e2)⁻¹) ((U' e3)⁻¹) ((U e3)⁻¹)
    have h2 := sqrt_frobNormSq_mul_sub_mul_s2
      (U' e0 * U' e1) (U e0 * U e1) ((U' e2)⁻¹) ((U e2)⁻¹)
    have h3 := sqrt_frobNormSq_mul_sub_mul_s2 (U' e0) (U e0) (U' e1) (U e1)
    rw [frobNormSq_inv_sub_inv_s2] at h1 h2
    dsimp only [e0, e1, e2, e3, plaquetteBoundaryLinks] at h1 h2 h3 ⊢
    linarith only [h1, h2, h3]
  have htri :
      Real.sqrt (frobNormSq ((plaquetteHolonomy U' p).1 - 1)) ≤
        Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1)) +
        Real.sqrt (frobNormSq ((U' e0).1 - (U e0).1)) +
        Real.sqrt (frobNormSq ((U' e1).1 - (U e1).1)) +
        Real.sqrt (frobNormSq ((U' e2).1 - (U e2).1)) +
        Real.sqrt (frobNormSq ((U' e3).1 - (U e3).1)) := by
    have hsp : (plaquetteHolonomy U' p).1 - 1 =
        ((plaquetteHolonomy U' p).1 - (plaquetteHolonomy U p).1) +
          ((plaquetteHolonomy U p).1 - 1) := by abel
    rw [hsp]
    have ha := sqrt_frobNormSq_add_le
      ((plaquetteHolonomy U' p).1 - (plaquetteHolonomy U p).1)
      ((plaquetteHolonomy U p).1 - 1)
    linarith only [ha, hdiff]
  let a0 := Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1))
  let a1 := Real.sqrt (frobNormSq ((U' e0).1 - (U e0).1))
  let a2 := Real.sqrt (frobNormSq ((U' e1).1 - (U e1).1))
  let a3 := Real.sqrt (frobNormSq ((U' e2).1 - (U e2).1))
  let a4 := Real.sqrt (frobNormSq ((U' e3).1 - (U e3).1))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
  have h5 : (a0 + a1 + a2 + a3 + a4) ^ 2 ≤
      5 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by
    nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
      sq_nonneg (a0 - a4), sq_nonneg (a1 - a2), sq_nonneg (a1 - a3),
      sq_nonneg (a1 - a4), sq_nonneg (a2 - a3), sq_nonneg (a2 - a4),
      sq_nonneg (a3 - a4)]
  have hle := le_trans hsq h5
  have hsq0 : a0 ^ 2 = frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
    Real.sq_sqrt (frobNormSq_nonneg _)
  have hsq1 : a1 ^ 2 = frobNormSq ((U' e0).1 - (U e0).1) := Real.sq_sqrt (frobNormSq_nonneg _)
  have hsq2 : a2 ^ 2 = frobNormSq ((U' e1).1 - (U e1).1) := Real.sq_sqrt (frobNormSq_nonneg _)
  have hsq3 : a3 ^ 2 = frobNormSq ((U' e2).1 - (U e2).1) := Real.sq_sqrt (frobNormSq_nonneg _)
  have hsq4 : a4 ^ 2 = frobNormSq ((U' e3).1 - (U e3).1) := Real.sq_sqrt (frobNormSq_nonneg _)
  rw [hsq0, hsq1, hsq2, hsq3, hsq4] at hle
  have hfin4 :
      (∑ k : Fin 4,
        frobNormSq ((U' (plaquetteBoundaryLinks p k)).1 - (U (plaquetteBoundaryLinks p k)).1)) =
      frobNormSq ((U' e0).1 - (U e0).1) +
      frobNormSq ((U' e1).1 - (U e1).1) +
      frobNormSq ((U' e2).1 - (U e2).1) +
      frobNormSq ((U' e3).1 - (U e3).1) := by
    rw [Fin.sum_univ_four]
    rfl
  rw [hfin4]
  linarith only [hle]

private theorem wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 {N : ℕ} (hN1 : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β U =
      (β / (2 * (N : ℝ))) *
        ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
  have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
  unfold wilsonAction
  have hsum :
      (∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) =
        (1 / (2 * (N : ℝ))) *
          ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)]
    ring
  rw [hsum]
  ring

private theorem wilsonAction_rgCoarseGaugeConfig_le_s2 {N : ℕ} (hN1 : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (hL : ∀ α : Fin 4, 2 ≤ L α)
    {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig N L) :
    wilsonAction β (rgCoarseGaugeConfig U) ≤
      (5 + 30240 * (N : ℝ)) * wilsonAction β U := by
  let g : Link4D L → ℝ := fun e => frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)
  have hg_sum :
      (∑ e : Link4D L, g e) ≤
        (1008 * (N : ℝ)) *
          ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
    calc (∑ e : Link4D L, g e)
        ≤ ∑ e : Link4D L,
            (252 * (N : ℝ)) *
              ∑ p ∈ incidentPlaquettes e, frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
          Finset.sum_le_sum fun e _ => (rgCoarseGaugeConfig_link_drift_bounds U e).2 hN1
      _ = (252 * (N : ℝ)) *
            (∑ e : Link4D L, ∑ p ∈ incidentPlaquettes e,
              frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
          rw [← Finset.mul_sum]
      _ = (252 * (N : ℝ)) *
            (4 * ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
          rw [sum_incidentPlaquettes_eq_four_mul hL]
      _ = (1008 * (N : ℝ)) *
            ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by ring
  have hdouble :
      (∑ p : Plaquette4D L, ∑ k : Fin 4, g (plaquetteBoundaryLinks p k)) ≤
        6 * ∑ e : Link4D L, g e := by
    have h1 :
        (∑ p : Plaquette4D L, ∑ k : Fin 4, g (plaquetteBoundaryLinks p k)) =
          ∑ p : Plaquette4D L, ∑ e ∈ boundaryFinset p, g e := by
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold boundaryFinset
      rw [Finset.sum_image fun _ _ _ _ h => plaquetteBoundaryLinks_injective hL p h]
    have h2 :
        (∑ p : Plaquette4D L, ∑ e ∈ boundaryFinset p, g e) =
          ∑ e : Link4D L, ((incidentPlaquettes e).card : ℝ) * g e := by
      have ha :
          (∑ p : Plaquette4D L, ∑ e ∈ boundaryFinset p, g e) =
            ∑ p : Plaquette4D L, ∑ e : Link4D L, if e ∈ boundaryFinset p then g e else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter]
        congr 1
        ext e; simp
      rw [ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter]
      have hinc : Finset.univ.filter (fun p => e ∈ boundaryFinset p) = incidentPlaquettes e := rfl
      rw [hinc, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_incidentPlaquettes_le_six e) (frobNormSq_nonneg _)
  have hplaq_sum :
      (∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy (rgCoarseGaugeConfig U) p).1 - 1)) ≤
        (5 + 30240 * (N : ℝ)) *
          ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
    calc (∑ p : Plaquette4D L,
            frobNormSq ((plaquetteHolonomy (rgCoarseGaugeConfig U) p).1 - 1))
        ≤ ∑ p : Plaquette4D L,
            (5 * frobNormSq ((plaquetteHolonomy U p).1 - 1) +
              5 * ∑ k : Fin 4, g (plaquetteBoundaryLinks p k)) :=
          Finset.sum_le_sum fun p _ =>
            plaquetteHolonomy_frobNormSq_le_five_mul_s2 (rgCoarseGaugeConfig U) U p
      _ = 5 * (∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) +
            5 * (∑ p : Plaquette4D L, ∑ k : Fin 4, g (plaquetteBoundaryLinks p k)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 5 * (∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) +
            5 * (6 * ∑ e : Link4D L, g e) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hdouble (by positivity))
      _ ≤ 5 * (∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) +
            30 * ((1008 * (N : ℝ)) *
              ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
          linarith [hg_sum]
      _ = (5 + 30240 * (N : ℝ)) *
            ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by ring
  rw [wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β (rgCoarseGaugeConfig U),
    wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β U]
  have hfac_nn : 0 ≤ β / (2 * (N : ℝ)) := div_nonneg hβ (by positivity)
  calc (β / (2 * (N : ℝ))) *
        (∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy (rgCoarseGaugeConfig U) p).1 - 1))
      ≤ (β / (2 * (N : ℝ))) *
          ((5 + 30240 * (N : ℝ)) *
            ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) :=
        mul_le_mul_of_nonneg_left hplaq_sum hfac_nn
    _ = (5 + 30240 * (N : ℝ)) *
          ((β / (2 * (N : ℝ))) *
            ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by ring

/-- **Endomorphic Multi-Step 4D `SU(N)` Lattice RG Flow: Exact Local Gauge & `ℤ_N` Center
Symmetries, Flat-Connection Fixed-Point Theorem, and Multi-Step Action Stability**:
1. **Borel Measurability & Unconditional `k`-Step Local `SU(N)` Gauge Equivariance**:
   - `Measurable (rgIteratedGaugeConfig k)` for every `k ∈ ℕ`;
   - `rgIteratedGaugeConfig k (gaugeTransform γ U) = gaugeTransform γ (rgIteratedGaugeConfig k U)`
     for all `k ∈ ℕ`, `γ : Site4D L → SUN N`, and `U : GaugeConfig N L` (small-field and
     large-field alike), so `wilsonAction`, `rectWilsonLoop`, and `axisPolyakovLoopC` composed with
     `rgIteratedGaugeConfig k` remain strictly locally `SU(N)` gauge-invariant at every RG scale `k`.
2. **Unbroken Multi-Scale `ℤ_N` Center Confinement Symmetry**: For every `N ≥ 2`, `β ∈ ℝ`,
   `k ∈ ℕ`, `μ : Fin 4`, and `x : Site4D L`,
   `⟨axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U)⟩_β = 0`.
3. **Exact Flat-Connection & Commuting-Toron Fixed-Point Theorem**: Every flat 4D `SU(N)` lattice
   connection (`∀ p, plaquetteHolonomy U p = 1`, equivalently `wilsonAction β U = 0` for `N ≥ 1`,
   `β > 0`, including every commuting toron configuration `toronFlatConfig W`) is an exact fixed
   point of the multi-step `SU(N)` RG flow: `∀ k : ℕ, rgIteratedGaugeConfig k U = U`.
4. **Action-Controlled Global `L²(𝕋⁴)` RG Link Drift & `k`-Fold Non-Abelian Wilson Action
   Stability**: When `N ≥ 1` and `2 ≤ L_α`:
   - `∑_{e : Link4D L} ‖(rgCoarseGaugeConfig U e).1 - (U e).1‖_F² ≤ ((2016 N²) / β) wilsonAction β U`
     (`β > 0`);
   - `wilsonAction β (rgIteratedGaugeConfig k U) ≤ (5 + 30240 N)^k wilsonAction β U` for all
     `β ≥ 0` and `k ∈ ℕ`. -/
theorem rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] :
    (∀ k : ℕ,
      Measurable (rgIteratedGaugeConfig (N := N) (L := L) k) ∧
      ∀ (γ : Site4D L → SUN N) (U : GaugeConfig N L),
        rgIteratedGaugeConfig k (gaugeTransform γ U) =
          gaugeTransform γ (rgIteratedGaugeConfig k U) ∧
        (∀ β : ℝ,
          wilsonAction β (rgIteratedGaugeConfig k (gaugeTransform γ U)) =
            wilsonAction β (rgIteratedGaugeConfig k U)) ∧
        (∀ (x₀ : Site4D L) (R T : ℕ),
          rectWilsonLoop x₀ R T (rgIteratedGaugeConfig k (gaugeTransform γ U)) =
            rectWilsonLoop x₀ R T (rgIteratedGaugeConfig k U)) ∧
        (∀ (μ : Fin 4) (x : Site4D L),
          axisPolyakovLoopC μ x (rgIteratedGaugeConfig k (gaugeTransform γ U)) =
            axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U))) ∧
    (2 ≤ N → ∀ (β : ℝ) (k : ℕ) (μ : Fin 4) (x : Site4D L),
      wilsonExpectationC N L β
        (fun U => axisPolyakovLoopC μ x (rgIteratedGaugeConfig k U)) = 0) ∧
    (∀ U : GaugeConfig N L,
      ((∀ p : Plaquette4D L, plaquetteHolonomy U p = 1) →
        ∀ k : ℕ, rgIteratedGaugeConfig k U = U) ∧
      (1 ≤ N → ∀ {β : ℝ}, 0 < β → wilsonAction β U = 0 →
        ∀ k : ℕ, rgIteratedGaugeConfig k U = U)) ∧
    (1 ≤ N → (∀ α : Fin 4, 2 ≤ L α) →
      (∀ {β : ℝ}, 0 < β → ∀ U : GaugeConfig N L,
        (∑ e : Link4D L, frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) ≤
          ((2016 * (N : ℝ) ^ 2) / β) * wilsonAction β U) ∧
      (∀ {β : ℝ}, 0 ≤ β → ∀ (k : ℕ) (U : GaugeConfig N L),
        wilsonAction β (rgIteratedGaugeConfig k U) ≤
          (5 + 30240 * (N : ℝ)) ^ k * wilsonAction β U)) := by
  refine ⟨?_, fun hN2 β k μ x =>
    wilsonExpectationC_rgIterated_axisPolyakovLoopC_eq_zero hN2 β k μ x, ?_, ?_⟩
  · intro k
    refine ⟨measurable_rgIteratedGaugeConfig k, fun γ U => ?_⟩
    have hcov := rgIteratedGaugeConfig_gaugeTransform k γ U
    refine ⟨hcov, fun β => ?_, fun x₀ R T => ?_, fun μ x => ?_⟩
    · rw [hcov]
      unfold wilsonAction
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      have hp : plaquetteHolonomy (gaugeTransform γ (rgIteratedGaugeConfig k U)) p =
          γ p.1.1 * plaquetteHolonomy (rgIteratedGaugeConfig k U) p * (γ p.1.1)⁻¹ := by
        rcases p with ⟨⟨y, α, ν⟩, hlt⟩
        have hne : α ≠ ν := ne_of_lt hlt
        have hsh : shiftSite (shiftSite y α) ν = shiftSite (shiftSite y ν) α := by
          unfold shiftSite
          rw [Function.update_of_ne hne.symm, Function.update_of_ne hne, Function.update_comm hne]
        unfold plaquetteHolonomy gaugeTransform
        dsimp only
        rw [hsh]
        group
      rw [hp]
      have htr :
          ((γ p.1.1 * plaquetteHolonomy (rgIteratedGaugeConfig k U) p * (γ p.1.1)⁻¹).1).trace =
            (plaquetteHolonomy (rgIteratedGaugeConfig k U) p).1.trace := by
        change ((γ p.1.1).1 * (plaquetteHolonomy (rgIteratedGaugeConfig k U) p).1 *
          ((γ p.1.1)⁻¹).1).trace = _
        rw [Matrix.trace_mul_cycle]
        have hinv : ((γ p.1.1)⁻¹).1 * (γ p.1.1).1 = 1 :=
          congrArg Subtype.val (inv_mul_cancel (γ p.1.1))
        rw [hinv, Matrix.one_mul]
      rw [htr]
    · rw [hcov, rectWilsonLoop_gaugeTransform]
    · rw [hcov]
      unfold axisPolyakovLoopC
      have hline :
          axisLineHolonomy μ x (gaugeTransform γ (rgIteratedGaugeConfig k U)) (L μ) =
            γ x * axisLineHolonomy μ x (rgIteratedGaugeConfig k U) (L μ) * (γ x)⁻¹ := by
        have hrec : ∀ m : ℕ,
            axisLineHolonomy μ x (gaugeTransform γ (rgIteratedGaugeConfig k U)) m =
              γ x * axisLineHolonomy μ x (rgIteratedGaugeConfig k U) m *
                (γ (Function.update x μ (x μ + (m : ZMod (L μ)))))⁻¹ := by
          intro m
          induction m with
          | zero => simp [axisLineHolonomy]
          | succ n ih =>
              let yn : Site4D L := Function.update x μ (x μ + (n : ZMod (L μ)))
              have hshift : shiftSite yn μ =
                  Function.update x μ (x μ + ((n + 1 : ℕ) : ZMod (L μ))) := by
                dsimp only [yn, shiftSite]
                rw [Function.update_self, Function.update_idem]
                refine congrArg (Function.update x μ) ?_
                push_cast; ring
              change axisLineHolonomy μ x (gaugeTransform γ (rgIteratedGaugeConfig k U)) n *
                gaugeTransform γ (rgIteratedGaugeConfig k U) (yn, μ) = _
              rw [ih]
              change (γ x * axisLineHolonomy μ x (rgIteratedGaugeConfig k U) n * (γ yn)⁻¹) *
                (γ yn * rgIteratedGaugeConfig k U (yn, μ) * (γ (shiftSite yn μ))⁻¹) = _
              rw [hshift]
              change _ = γ x *
                (axisLineHolonomy μ x (rgIteratedGaugeConfig k U) n *
                  rgIteratedGaugeConfig k U (yn, μ)) *
                (γ (Function.update x μ (x μ + ((n + 1 : ℕ) : ZMod (L μ)))))⁻¹
              group
        rw [hrec (L μ)]
        have hwrap : Function.update x μ (x μ + ((L μ : ℕ) : ZMod (L μ))) = x := by
          rw [ZMod.natCast_self, add_zero, Function.update_eq_self]
        rw [hwrap]
      rw [hline]
      congr 1
      change ((γ x).1 * (axisLineHolonomy μ x (rgIteratedGaugeConfig k U) (L μ)).1 *
        ((γ x)⁻¹).1).trace = _
      rw [Matrix.trace_mul_cycle]
      have hinv : ((γ x)⁻¹).1 * (γ x).1 = 1 := congrArg Subtype.val (inv_mul_cancel (γ x))
      rw [hinv, Matrix.one_mul]
  · intro U
    have hfix : (∀ p : Plaquette4D L, plaquetteHolonomy U p = 1) →
        ∀ k : ℕ, rgIteratedGaugeConfig k U = U := by
      intro hflat k
      induction k with
      | zero => rfl
      | succ k ih =>
          unfold rgIteratedGaugeConfig at ih ⊢
          rw [Function.iterate_succ_apply', ih]
          exact rgCoarseGaugeConfig_eq_self_of_all_plaquettes_one hflat
    refine ⟨hfix, fun hN1 {β} hβ hact0 => ?_⟩
    apply hfix
    intro p
    have hsum_eq := wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β U
    rw [hact0] at hsum_eq
    have hfac_ne : β / (2 * (N : ℝ)) ≠ 0 := div_ne_zero (ne_of_gt hβ) (by positivity)
    have hsum0 : (∑ q : Plaquette4D L, frobNormSq ((plaquetteHolonomy U q).1 - 1)) = 0 :=
      (mul_eq_zero.mp hsum_eq.symm).resolve_left hfac_ne
    have hp_le : frobNormSq ((plaquetteHolonomy U p).1 - 1) ≤ 0 := by
      rw [← hsum0]
      exact Finset.single_le_sum
        (f := fun q => frobNormSq ((plaquetteHolonomy U q).1 - 1))
        (fun _ _ => frobNormSq_nonneg _) (Finset.mem_univ p)
    have hp0 : frobNormSq ((plaquetteHolonomy U p).1 - 1) = 0 :=
      le_antisymm hp_le (frobNormSq_nonneg _)
    apply Subtype.ext
    ext i j
    have hij_le : ‖((plaquetteHolonomy U p).1 - 1) i j‖ ^ 2 ≤
        frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
      unfold frobNormSq
      exact le_trans
        (Finset.single_le_sum
          (f := fun b => ‖((plaquetteHolonomy U p).1 - 1) i b‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
        (Finset.single_le_sum
          (f := fun a => ∑ b : Fin N, ‖((plaquetteHolonomy U p).1 - 1) a b‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    rw [hp0] at hij_le
    have hn0 : ‖((plaquetteHolonomy U p).1 - 1) i j‖ = 0 := by
      nlinarith [norm_nonneg (((plaquetteHolonomy U p).1 - 1) i j)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
  · intro hN1 hL
    refine ⟨?_, ?_⟩
    · intro β hβ U
      have h1 :
          (∑ e : Link4D L, frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) ≤
            (1008 * (N : ℝ)) *
              ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
        calc (∑ e : Link4D L, frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1))
            ≤ ∑ e : Link4D L,
                (252 * (N : ℝ)) *
                  ∑ p ∈ incidentPlaquettes e, frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
              Finset.sum_le_sum fun e _ => (rgCoarseGaugeConfig_link_drift_bounds U e).2 hN1
          _ = (252 * (N : ℝ)) *
                (∑ e : Link4D L, ∑ p ∈ incidentPlaquettes e,
                  frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
              rw [← Finset.mul_sum]
          _ = (252 * (N : ℝ)) *
                (4 * ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
              rw [sum_incidentPlaquettes_eq_four_mul hL]
          _ = (1008 * (N : ℝ)) *
                ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by ring
      have hact := wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β U
      have hβ_ne : β ≠ 0 := ne_of_gt hβ
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrhs :
          ((2016 * (N : ℝ) ^ 2) / β) * wilsonAction β U =
            (1008 * (N : ℝ)) *
              ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
        rw [hact]
        field_simp [hβ_ne, hN_ne]
        ring
      rwa [hrhs]
    · intro β hβ k U
      induction k with
      | zero =>
          simp [rgIteratedGaugeConfig]
      | succ k ih =>
          have hstep :
              rgIteratedGaugeConfig (k + 1) U =
                rgCoarseGaugeConfig (rgIteratedGaugeConfig k U) := by
            unfold rgIteratedGaugeConfig
            exact Function.iterate_succ_apply' rgCoarseGaugeConfig k U
          rw [hstep, pow_succ']
          calc wilsonAction β (rgCoarseGaugeConfig (rgIteratedGaugeConfig k U))
              ≤ (5 + 30240 * (N : ℝ)) * wilsonAction β (rgIteratedGaugeConfig k U) :=
                wilsonAction_rgCoarseGaugeConfig_le_s2 hN1 hL hβ (rgIteratedGaugeConfig k U)
            _ ≤ (5 + 30240 * (N : ℝ)) * ((5 + 30240 * (N : ℝ)) ^ k * wilsonAction β U) :=
                mul_le_mul_of_nonneg_left ih (by positivity)
            _ = ((5 + 30240 * (N : ℝ)) * (5 + 30240 * (N : ℝ)) ^ k) * wilsonAction β U := by
                ring

private theorem norm_trace_div_le_sqrt_frob_div_sqrt_s2 {N : ℕ} (hN1 : 1 ≤ N)
    (D : Matrix (Fin N) (Fin N) ℂ) :
    ‖D.trace / (N : ℂ)‖ ≤ Real.sqrt (frobNormSq D) / Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have htr_le : ‖D.trace‖ ≤ ∑ i : Fin N, ‖D i i‖ :=
    norm_sum_le Finset.univ (fun i : Fin N => D i i)
  have hcs :
      (∑ i : Fin N, (1 : ℝ) * ‖D i i‖) ^ 2 ≤
        (∑ _i : Fin N, (1 : ℝ) ^ 2) * (∑ i : Fin N, ‖D i i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => ‖D i i‖)
  have hdiag : (∑ i : Fin N, ‖D i i‖ ^ 2) ≤ frobNormSq D := by
    unfold frobNormSq
    exact Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j : Fin N => ‖D i j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h1_sum : (∑ _i : Fin N, (1 : ℝ) ^ 2) = (N : ℝ) := by simp
  rw [h1_sum] at hcs
  simp only [one_mul] at hcs
  have htr_sq : ‖D.trace‖ ^ 2 ≤ (N : ℝ) * frobNormSq D :=
    le_trans (pow_le_pow_left₀ (norm_nonneg _) htr_le 2)
      (le_trans hcs (mul_le_mul_of_nonneg_left hdiag (le_of_lt hN_pos)))
  have htr_sqrt : ‖D.trace‖ ≤ Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq D) := by
    calc ‖D.trace‖ = Real.sqrt (‖D.trace‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((N : ℝ) * frobNormSq D) := Real.sqrt_le_sqrt htr_sq
      _ = Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq D) := Real.sqrt_mul (le_of_lt hN_pos) _
  rw [norm_div, Complex.norm_natCast]
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hN_split : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
    (Real.mul_self_sqrt (le_of_lt hN_pos)).symm
  calc ‖D.trace‖ / (N : ℝ)
      ≤ (Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq D)) / (N : ℝ) :=
        div_le_div_of_nonneg_right htr_sqrt (le_of_lt hN_pos)
    _ = (Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq D)) /
          (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
        conv_rhs => rw [← hN_split]
    _ = Real.sqrt (frobNormSq D) / Real.sqrt (N : ℝ) :=
        mul_div_mul_left _ _ (ne_of_gt hsqrtN_pos)

private theorem lineHolonomy_sqrt_frob_telescope_s2 {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) (U' U : GaugeConfig N L) :
    ∀ m : ℕ,
      Real.sqrt (frobNormSq ((lineHolonomy x μ m U').1 - (lineHolonomy x μ m U).1)) ≤
        ∑ j ∈ Finset.range m,
          Real.sqrt (frobNormSq
            ((U' (shiftSiteN x μ j, μ)).1 - (U (shiftSiteN x μ j, μ)).1))
  | 0 => by
      simp [lineHolonomy, frobNormSq]
  | m + 1 => by
      rw [Finset.sum_range_succ]
      unfold lineHolonomy
      exact le_trans
        (sqrt_frobNormSq_mul_sub_mul_s2
          (lineHolonomy x μ m U') (lineHolonomy x μ m U)
          (U' (shiftSiteN x μ m, μ)) (U (shiftSiteN x μ m, μ)))
        (add_le_add (lineHolonomy_sqrt_frob_telescope_s2 x μ U' U m) (le_refl _))

private theorem axisLineHolonomy_sqrt_frob_telescope_s2 {N : ℕ} {L : Fin 4 → ℕ}
    (μ : Fin 4) (x : Site4D L) (U' U : GaugeConfig N L) :
    ∀ m : ℕ,
      Real.sqrt (frobNormSq ((axisLineHolonomy μ x U' m).1 - (axisLineHolonomy μ x U m).1)) ≤
        ∑ j ∈ Finset.range m,
          Real.sqrt (frobNormSq
            ((U' (Function.update x μ (x μ + (j : ZMod (L μ))), μ)).1 -
              (U (Function.update x μ (x μ + (j : ZMod (L μ))), μ)).1))
  | 0 => by
      simp [axisLineHolonomy, frobNormSq]
  | m + 1 => by
      rw [Finset.sum_range_succ]
      change Real.sqrt (frobNormSq
        ((axisLineHolonomy μ x U' m *
            U' (Function.update x μ (x μ + (m : ZMod (L μ))), μ)).1 -
          (axisLineHolonomy μ x U m *
            U (Function.update x μ (x μ + (m : ZMod (L μ))), μ)).1)) ≤ _
      exact le_trans
        (sqrt_frobNormSq_mul_sub_mul_s2
          (axisLineHolonomy μ x U' m) (axisLineHolonomy μ x U m)
          (U' (Function.update x μ (x μ + (m : ZMod (L μ))), μ))
          (U (Function.update x μ (x μ + (m : ZMod (L μ))), μ)))
        (add_le_add (axisLineHolonomy_sqrt_frob_telescope_s2 μ x U' U m) (le_refl _))

private theorem plaqFrobNormSq_wilsonExpectation_le_s2 {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] {M : Fin 4 → ℕ} {β : ℝ}
    (hN : 2 ≤ N)
    (heven : ∀ α : Fin 4, L α = 2 * M α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (q : Plaquette4D L) :
    wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U q).1 - 1)) ≤
      (2 * (N : ℝ) * stage1CancelRate N) / β := by
  have hN1 : 1 ≤ N := by omega
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hpt :
      (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U q).1 - 1)) =
      fun U => (2 * (N : ℝ)) * (1 - (plaquetteHolonomy U q).1.trace.re / (N : ℝ)) := by
    funext U
    have hd := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U q)
    have hne : (2 * (N : ℝ)) ≠ 0 := by positivity
    linarith only [(div_eq_iff hne).mp hd.symm]
  rw [hpt, wilsonExpectation_const_mul]
  have hpull :
      wilsonExpectation N L β
        (fun U => 1 - (plaquetteHolonomy U q).1.trace.re / (N : ℝ)) =
      1 - wilsonExpectation N L β
        (fun U => (plaquetteHolonomy U q).1.trace.re / (N : ℝ)) := by
    unfold wilsonExpectation
    have hsub_cont : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
    have htr_cont :
        Continuous (fun U : GaugeConfig N L =>
          (plaquetteHolonomy U q).1.trace.re / (N : ℝ)) := by
      have hre_tr : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U q).1.trace.re) := by
        have hfn : (fun U : GaugeConfig N L => (plaquetteHolonomy U q).1.trace.re) =
            fun U => ∑ i : Fin N, ((plaquetteHolonomy U q).1 i i).re := by
          funext U
          change Complex.reAddGroupHom (∑ i : Fin N, (plaquetteHolonomy U q).1 i i) = _
          exact map_sum Complex.reAddGroupHom _ _
        rw [hfn]
        refine continuous_finsetSum _ fun i _ => ?_
        exact Complex.continuous_re.comp
          ((continuous_apply i).comp
            ((continuous_apply i).comp (hsub_cont.comp (continuous_plaquetteHolonomy q))))
      exact hre_tr.div_const _
    have hint_bw : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
      (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_tr : Integrable
        (fun U : GaugeConfig N L =>
          ((plaquetteHolonomy U q).1.trace.re / (N : ℝ)) * boltzmannWeight β U)
        (configHaar N L) :=
      (htr_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hm : (fun U : GaugeConfig N L =>
        (1 - (plaquetteHolonomy U q).1.trace.re / (N : ℝ)) * boltzmannWeight β U) =
        fun U => boltzmannWeight β U -
          ((plaquetteHolonomy U q).1.trace.re / (N : ℝ)) * boltzmannWeight β U := by
      funext U; ring
    rw [hm, integral_sub hint_bw hint_tr]
    have hZ_eq : ∫ U : GaugeConfig N L, boltzmannWeight β U ∂(configHaar N L) =
        partitionFunction N L β := rfl
    rw [hZ_eq]
    field_simp [ne_of_gt hZ_pos]
  rw [hpull]
  have hind := individual_plaquetteDefect_le_inv_beta hN heven hM2 hβ hlogLs q
  calc (2 * (N : ℝ)) *
        (1 - wilsonExpectation N L β
          (fun U => (plaquetteHolonomy U q).1.trace.re / (N : ℝ)))
      ≤ (2 * (N : ℝ)) * (stage1CancelRate N / β) :=
        mul_le_mul_of_nonneg_left hind (by positivity)
    _ = (2 * (N : ℝ) * stage1CancelRate N) / β := by ring

private theorem measurable_frobNormSq_sub_rgCoarse_s2 {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (e : Link4D L) :
    Measurable (fun U : GaugeConfig N L =>
      frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) := by
  have hsub : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
  have hm1 : ∀ i j : Fin N, Measurable (fun U : GaugeConfig N L => (rgCoarseGaugeConfig U e).1 i j) :=
    fun i j =>
      (((continuous_apply j).comp ((continuous_apply i).comp hsub)).measurable).comp
        ((measurable_pi_apply e).comp measurable_rgCoarseGaugeConfig)
  have hm2 : ∀ i j : Fin N, Measurable (fun U : GaugeConfig N L => (U e).1 i j) :=
    fun i j =>
      (((continuous_apply j).comp ((continuous_apply i).comp hsub)).measurable).comp
        (measurable_pi_apply e)
  unfold frobNormSq
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have heq :
      (fun U : GaugeConfig N L => ‖((rgCoarseGaugeConfig U e).1 - (U e).1) i j‖ ^ 2) =
      fun U => ‖(rgCoarseGaugeConfig U e).1 i j - (U e).1 i j‖ ^ 2 := rfl
  rw [heq]
  exact (((hm1 i j).sub (hm2 i j)).norm).pow_const 2

private theorem frobNormSq_SUN_sub_SUN_le_four_N_s2 {N : ℕ} (A B : SUN N) :
    frobNormSq (A.1 - B.1) ≤ 4 * (N : ℝ) := by
  have hA : A.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp A.2).1
  have hB : B.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp B.2).1
  have hfnA : frobNormSq A.1 = (N : ℝ) := by
    unfold frobNormSq; simp [unitary_row_norm_sq_eq_one hA]
  have hfnB : frobNormSq (-B.1) = (N : ℝ) := by
    unfold frobNormSq; simp [unitary_row_norm_sq_eq_one hB]
  have htri := sqrt_frobNormSq_add_le A.1 (-B.1)
  rw [← sub_eq_add_neg, hfnA, hfnB] at htri
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
  have h2 : (Real.sqrt (N : ℝ) + Real.sqrt (N : ℝ)) ^ 2 = 4 * (N : ℝ) := by
    have hs : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    ring_nf
    nlinarith [hs]
  rwa [h2] at hsq

/-- **Weak-Coupling Sub-Gaussian `SU(N)` RG Link Concentration & Perimeter-Only Rectangular
`R × T` Wilson-Loop and Wrapping Polyakov-Loop RG Renormalization Stability**:
On every even 4D periodic torus (`2 ≤ N`, `L_α = 2 M_α`, `2 ≤ M_α`, `1 ≤ β`,
`ln β ≤ L_1, L_2, L_3`):
1. **Exponential Tail & 4D-Volume-Uniform `O_N(1 / β)` Link Drift**: For every link `e : Link4D L`:
   - `μ_β({ 252 ε < ‖(rgCoarseGaugeConfig U e).1 - (U e).1‖_F² }) ≤ 6 exp(stage1CancelRate N - β ε / (2 N))`
     for `0 < ε ≤ 1 / 36`;
   - `𝔼_β[‖(rgCoarseGaugeConfig U e).1 - (U e).1‖_F²] ≤ (3024 N² stage1CancelRate N) / β`.
2. **Perimeter-Only Rectangular `R × T` Wilson-Loop RG Renormalization**: For every basepoint
   `x₀ : Site4D L` and rectangle dimensions `R, T ∈ ℕ`,
   `‖⟨W_{R×T}(rgCoarseGaugeConfig U)⟩_β - ⟨W_{R×T}(U)⟩_β‖ ≤
      𝔼_β[‖W_{R×T}(rgCoarseGaugeConfig U) - W_{R×T}(U)‖] ≤
      110 (R + T) √((N · stage1CancelRate N) / β)`
   (scaling purely with the perimeter `R + T` and never the area `R · T`, uniformly in all 4D
   torus extents `L_0, L_1, L_2, L_3`).
3. **Wrapping Polyakov-Loop RG Stability**: For every axis `μ : Fin 4` and site `x : Site4D L`,
   `𝔼_β[‖axisPolyakovLoopC μ x (rgCoarseGaugeConfig U) - axisPolyakovLoopC μ x U‖] ≤
      55 L_μ √((N · stage1CancelRate N) / β)`. -/
theorem rgCoarseGaugeConfig_weakCoupling_perimeter_wilsonLoop_renormalization
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M : Fin 4 → ℕ} {β : ℝ}
    (hN : 2 ≤ N)
    (heven : ∀ α : Fin 4, L α = 2 * M α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) :
    (∀ e : Link4D L,
      (∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 36 →
        wilsonProb N L β
            { U : GaugeConfig N L |
              252 * ε < frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1) } ≤
          6 * Real.exp (stage1CancelRate N - (β * ε) / (2 * (N : ℝ)))) ∧
      wilsonExpectation N L β
          (fun U => frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) ≤
        (3024 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) ∧
    (∀ (x₀ : Site4D L) (R T : ℕ),
      ‖wilsonExpectationC N L β (fun U => rectWilsonLoop x₀ R T (rgCoarseGaugeConfig U)) -
          wilsonExpectationC N L β (rectWilsonLoop x₀ R T)‖ ≤
        wilsonExpectation N L β
          (fun U => ‖rectWilsonLoop x₀ R T (rgCoarseGaugeConfig U) - rectWilsonLoop x₀ R T U‖) ∧
      wilsonExpectation N L β
          (fun U => ‖rectWilsonLoop x₀ R T (rgCoarseGaugeConfig U) - rectWilsonLoop x₀ R T U‖) ≤
        110 * ((R + T : ℕ) : ℝ) * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β)) ∧
    (∀ (μ : Fin 4) (x : Site4D L),
      wilsonExpectation N L β
          (fun U =>
            ‖axisPolyakovLoopC μ x (rgCoarseGaugeConfig U) - axisPolyakovLoopC μ x U‖) ≤
        55 * (L μ : ℝ) * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β)) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := L) β) := continuous_boltzmannWeight β
  have hbw_int : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
    hbw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hplaq_cont : ∀ q : Plaquette4D L,
      Continuous (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U q).1 - 1)) := by
    intro q
    have hsub : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
    unfold frobNormSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hij : Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U q).1 - 1) i j) := by
      have heq : (fun U : GaugeConfig N L => ((plaquetteHolonomy U q).1 - 1) i j) =
          fun U => (plaquetteHolonomy U q).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j := rfl
      rw [heq]
      exact (((continuous_apply j).comp
        ((continuous_apply i).comp (hsub.comp (continuous_plaquetteHolonomy q)))).sub
        continuous_const)
    exact (hij.norm).pow 2
  have hlink_l2 : ∀ e : Link4D L,
      wilsonExpectation N L β
        (fun U => frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) ≤
        (3024 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by
    intro e
    let f : GaugeConfig N L → ℝ := fun U => frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)
    let g : GaugeConfig N L → ℝ := fun U =>
      (252 * (N : ℝ)) *
        ∑ q ∈ incidentPlaquettes e, frobNormSq ((plaquetteHolonomy U q).1 - 1)
    have hg_cont : Continuous g :=
      continuous_const.mul (continuous_finsetSum _ fun q _ => hplaq_cont q)
    have hg_int : Integrable (fun U => g U * boltzmannWeight β U) (configHaar N L) :=
      (hg_cont.mul hbw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hf_int : Integrable (fun U => f U * boltzmannWeight β U) (configHaar N L) := by
      refine hg_int.mono' ((measurable_frobNormSq_sub_rgCoarse_s2 e).mul hbw_cont.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
      rw [Real.norm_of_nonneg (mul_nonneg (frobNormSq_nonneg _) hbw_nn)]
      exact mul_le_mul_of_nonneg_right ((rgCoarseGaugeConfig_link_drift_bounds U e).2 hN1) hbw_nn
    have hf_le_g : wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono hf_int hg_int fun U =>
        mul_le_mul_of_nonneg_right ((rgCoarseGaugeConfig_link_drift_bounds U e).2 hN1)
          (le_of_lt (boltzmannWeight_pos β U))
    have hg_exp :
        wilsonExpectation N L β g =
          (252 * (N : ℝ)) *
            ∑ q ∈ incidentPlaquettes e,
              wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U q).1 - 1)) := by
      dsimp only [g]
      rw [wilsonExpectation_const_mul]
      congr 1
      unfold wilsonExpectation
      have hfn :
          (fun U : GaugeConfig N L =>
            (∑ q ∈ incidentPlaquettes e, frobNormSq ((plaquetteHolonomy U q).1 - 1)) *
              boltzmannWeight β U) =
          fun U => ∑ q ∈ incidentPlaquettes e,
            frobNormSq ((plaquetteHolonomy U q).1 - 1) * boltzmannWeight β U := by
        funext U; exact Finset.sum_mul _ _ _
      rw [hfn,
        integral_finsetSum (μ := configHaar N L) (incidentPlaquettes e)
          (f := fun q (U : GaugeConfig N L) =>
            frobNormSq ((plaquetteHolonomy U q).1 - 1) * boltzmannWeight β U)
          (fun q _ => ((hplaq_cont q).mul hbw_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)),
        Finset.sum_div]
    calc wilsonExpectation N L β f
        ≤ wilsonExpectation N L β g := hf_le_g
      _ = (252 * (N : ℝ)) *
            ∑ q ∈ incidentPlaquettes e,
              wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U q).1 - 1)) := hg_exp
      _ ≤ (252 * (N : ℝ)) *
            ∑ _q ∈ incidentPlaquettes e, ((2 * (N : ℝ) * stage1CancelRate N) / β) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun q _ =>
              plaqFrobNormSq_wilsonExpectation_le_s2 hN heven hM2 hβ hlogLs q)
            (by positivity)
      _ = (252 * (N : ℝ)) *
            (((incidentPlaquettes e).card : ℝ) * ((2 * (N : ℝ) * stage1CancelRate N) / β)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (252 * (N : ℝ)) * (6 * ((2 * (N : ℝ) * stage1CancelRate N) / β)) := by
          have hcard6 : ((incidentPlaquettes e).card : ℝ) ≤ 6 := by
            exact_mod_cast card_incidentPlaquettes_le_six e
          have hfac_nn : 0 ≤ (2 * (N : ℝ) * stage1CancelRate N) / β :=
            div_nonneg (mul_nonneg (by positivity) (le_of_lt (stage1CancelRate_pos hN)))
              (by linarith only [hβ])
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard6 hfac_nn) (by positivity)
      _ = (3024 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by ring
  have hlink_l1 : ∀ e : Link4D L,
      Integrable
        (fun U : GaugeConfig N L =>
          (Real.sqrt (frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) / Real.sqrt (N : ℝ)) *
            boltzmannWeight β U)
        (configHaar N L) ∧
      wilsonExpectation N L β
        (fun U =>
          Real.sqrt (frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) / Real.sqrt (N : ℝ)) ≤
        55 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) := by
    intro e
    let xfn : GaugeConfig N L → ℝ := fun U =>
      Real.sqrt (frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) / Real.sqrt (N : ℝ)
    have hxfn_meas : Measurable xfn :=
      ((Real.continuous_sqrt.measurable.comp (measurable_frobNormSq_sub_rgCoarse_s2 e)).div_const _)
    have hxfn_le_two : ∀ U : GaugeConfig N L, xfn U ≤ 2 := by
      intro U
      dsimp only [xfn]
      have h4 := frobNormSq_SUN_sub_SUN_le_four_N_s2 (rgCoarseGaugeConfig U e) (U e)
      have hs : Real.sqrt (frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) ≤
          2 * Real.sqrt (N : ℝ) := by
        calc Real.sqrt (frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1))
            ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt h4
          _ = 2 * Real.sqrt (N : ℝ) := by
              rw [Real.sqrt_mul (by positivity),
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      exact (div_le_iff₀ hsqrtN_pos).mpr hs
    have hxfn_int : Integrable (fun U => xfn U * boltzmannWeight β U) (configHaar N L) := by
      refine (hbw_int.const_mul 2).mono'
        (hxfn_meas.mul hbw_cont.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
      have hx_nn : 0 ≤ xfn U := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg hx_nn hbw_nn)]
      exact mul_le_mul_of_nonneg_right (hxfn_le_two U) hbw_nn
    refine ⟨hxfn_int, ?_⟩
    let c : ℝ := Real.sqrt ((3024 * (N : ℝ) * stage1CancelRate N) / β)
    have hc_sq : c ^ 2 = (3024 * (N : ℝ) * stage1CancelRate N) / β :=
      Real.sq_sqrt (div_nonneg
        (mul_nonneg (by positivity) (le_of_lt (stage1CancelRate_pos hN)))
        (by linarith only [hβ]))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos
      (mul_pos (by positivity) (stage1CancelRate_pos hN))
      (by linarith only [hβ]))
    let f2 : GaugeConfig N L → ℝ := fun U => frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)
    have hf2_int : Integrable (fun U => f2 U * boltzmannWeight β U) (configHaar N L) := by
      refine (hbw_int.const_mul (4 * (N : ℝ))).mono'
        ((measurable_frobNormSq_sub_rgCoarse_s2 e).mul hbw_cont.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
      rw [Real.norm_of_nonneg (mul_nonneg (frobNormSq_nonneg _) hbw_nn)]
      exact mul_le_mul_of_nonneg_right
        (frobNormSq_SUN_sub_SUN_le_four_N_s2 (rgCoarseGaugeConfig U e) (U e)) hbw_nn
    have hamgm : ∀ U : GaugeConfig N L,
        xfn U ≤ c / 2 + (1 / (2 * (N : ℝ) * c)) * f2 U := by
      intro U
      have hxfn_sq : (xfn U) ^ 2 = f2 U / (N : ℝ) := by
        dsimp only [xfn, f2]
        rw [div_pow, Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (le_of_lt hN_pos)]
      have hsq_nn : 0 ≤ (xfn U - c) ^ 2 := sq_nonneg _
      have h2c : 0 < 2 * c := by positivity
      have h1 : 2 * c * xfn U ≤ c ^ 2 + (xfn U) ^ 2 := by nlinarith only [hsq_nn]
      have h2 : xfn U ≤ (c ^ 2 + (xfn U) ^ 2) / (2 * c) :=
        (le_div_iff₀' h2c).mpr h1
      calc xfn U ≤ (c ^ 2 + (xfn U) ^ 2) / (2 * c) := h2
        _ = c / 2 + (1 / (2 * (N : ℝ) * c)) * f2 U := by
            rw [hxfn_sq]
            field_simp [ne_of_gt hc_pos, hN_ne]
    let rhsfn : GaugeConfig N L → ℝ := fun U => c / 2 + (1 / (2 * (N : ℝ) * c)) * f2 U
    have hrhs_int : Integrable (fun U => rhsfn U * boltzmannWeight β U) (configHaar N L) := by
      have hfn : (fun U => rhsfn U * boltzmannWeight β U) =
          fun U => (c / 2) * boltzmannWeight β U +
            (1 / (2 * (N : ℝ) * c)) * (f2 U * boltzmannWeight β U) := by
        funext U; dsimp only [rhsfn]; ring
      rw [hfn]
      exact (hbw_int.const_mul (c / 2)).add (hf2_int.const_mul _)
    have hexp_le : wilsonExpectation N L β xfn ≤ wilsonExpectation N L β rhsfn := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono hxfn_int hrhs_int fun U =>
        mul_le_mul_of_nonneg_right (hamgm U) (le_of_lt (boltzmannWeight_pos β U))
    have hrhs_eval :
        wilsonExpectation N L β rhsfn =
          c / 2 + (1 / (2 * (N : ℝ) * c)) * wilsonExpectation N L β f2 := by
      unfold wilsonExpectation
      have hfn : (fun U => rhsfn U * boltzmannWeight β U) =
          fun U => (c / 2) * boltzmannWeight β U +
            (1 / (2 * (N : ℝ) * c)) * (f2 U * boltzmannWeight β U) := by
        funext U; dsimp only [rhsfn]; ring
      rw [hfn,
        integral_add (hbw_int.const_mul (c / 2)) (hf2_int.const_mul _),
        integral_const_mul, integral_const_mul]
      have hZ_eq : ∫ U : GaugeConfig N L, boltzmannWeight β U ∂(configHaar N L) =
          partitionFunction N L β := rfl
      rw [hZ_eq]
      field_simp [ne_of_gt hZ_pos]
    have hc55 : c ≤ 55 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) := by
      dsimp only [c]
      have hrew : (3024 * (N : ℝ) * stage1CancelRate N) / β =
          3024 * (((N : ℝ) * stage1CancelRate N) / β) := by ring
      rw [hrew, Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [Real.sqrt_le_left (by positivity)]
      norm_num
    calc wilsonExpectation N L β xfn
        ≤ wilsonExpectation N L β rhsfn := hexp_le
      _ = c / 2 + (1 / (2 * (N : ℝ) * c)) * wilsonExpectation N L β f2 := hrhs_eval
      _ ≤ c / 2 + (1 / (2 * (N : ℝ) * c)) * ((3024 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) :=
          add_le_add (le_refl _)
            (mul_le_mul_of_nonneg_left (hlink_l2 e) (by positivity))
      _ = c / 2 + c ^ 2 / (2 * c) := by
          rw [hc_sq]
          field_simp [ne_of_gt hc_pos, hN_ne, show β ≠ 0 by linarith only [hβ]]
      _ = c := by
          field_simp [ne_of_gt hc_pos]
          ring
      _ ≤ 55 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) := hc55
  refine ⟨?_, ?_, ?_⟩
  · intro e
    refine ⟨?_, hlink_l2 e⟩
    intro ε hε0 hε36
    let E_sun : Set (GaugeConfig N L) :=
      { U : GaugeConfig N L | 252 * ε < frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1) }
    let E_pol : Set (GaugeConfig N L) :=
      { U : GaugeConfig N L |
        let U1 := rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U))
        U1 ∉ Matrix.unitaryGroup (Fin N) ℂ ∨ 28 * ε < frobNormSq (U1 - (U e).1) }
    have hsub : E_sun ⊆ E_pol := by
      intro U hU
      by_contra hnot
      change ¬ (rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U)) ∉
          Matrix.unitaryGroup (Fin N) ℂ ∨
        28 * ε < frobNormSq
          (rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U)) - (U e).1)) at hnot
      rcases not_or.mp hnot with ⟨h1, h2⟩
      have hU1_u :
          rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U)) ∈
            Matrix.unitaryGroup (Fin N) ℂ := Classical.not_not.mp h1
      have hU1_le :
          frobNormSq
            (rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U)) - (U e).1) ≤
            28 * ε := not_lt.mp h2
      let M_e := rgBlockAveragedMatrix (stapled7LinkPaths e U)
      have hfrob_lt1 : frobNormSq (1 - star M_e * M_e) < 1 := by
        by_contra hge
        have hU1_zero : rgPolarUnitaryProj M_e = 0 := by
          unfold rgPolarUnitaryProj; simp [hge]
        have h1' : star (rgPolarUnitaryProj M_e) * rgPolarUnitaryProj M_e = 1 :=
          Matrix.mem_unitaryGroup_iff'.mp hU1_u
        rw [hU1_zero, star_zero, Matrix.zero_mul] at h1'
        have h00 := congrFun (congrFun h1' ⟨0, by omega⟩) ⟨0, by omega⟩
        simp at h00
      have hsun9 :=
        (unitary_det_lipschitz_and_rgSUNProj_dimensionFree_stability.2.2.2.2.2
          M_e (U e) hfrob_lt1).2
      have hle252 : frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1) ≤ 252 * ε := by
        unfold rgCoarseGaugeConfig
        exact le_trans hsun9 (by linarith only [hU1_le])
      have hgt : 252 * ε < frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1) := hU
      linarith only [hle252, hgt]
    have hE_sun_meas : MeasurableSet E_sun :=
      measurableSet_lt measurable_const (measurable_frobNormSq_sub_rgCoarse_s2 e)
    have hE_pol_meas : MeasurableSet E_pol := by
      let U1fn : GaugeConfig N L → Matrix (Fin N) (Fin N) ℂ := fun U =>
        rgPolarUnitaryProj (rgBlockAveragedMatrix (stapled7LinkPaths e U))
      have hM_meas : ∀ i j : Fin N,
          Measurable (fun U : GaugeConfig N L =>
            rgBlockAveragedMatrix (stapled7LinkPaths e U) i j) := by
        intro i j
        have heq :
            (fun U : GaugeConfig N L =>
              rgBlockAveragedMatrix (stapled7LinkPaths e U) i j) =
            fun U =>
              ((1 / (Fintype.card (Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool)) : ℝ) : ℝ) : ℂ) *
                ∑ a : Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool),
                  (stapled7LinkPaths e U a).1 i j := by
          funext U
          unfold rgBlockAveragedMatrix
          simp [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
        rw [heq]
        exact measurable_const.mul
          (Finset.measurable_sum _ fun a _ => (continuous_stapled7_entry_s2 e a i j).measurable)
      have hU1_meas : ∀ i j : Fin N, Measurable (fun U => U1fn U i j) :=
        fun i j => measurable_rgPolarUnitaryProj_entry hM_meas i j
      have hset1 : MeasurableSet { U : GaugeConfig N L | U1fn U ∉ Matrix.unitaryGroup (Fin N) ℂ } := by
        have heq :
            { U : GaugeConfig N L | U1fn U ∈ Matrix.unitaryGroup (Fin N) ℂ } =
              { U : GaugeConfig N L | frobNormSq (star (U1fn U) * U1fn U - 1) = 0 } := by
          ext U
          change U1fn U ∈ Matrix.unitaryGroup (Fin N) ℂ ↔
            frobNormSq (star (U1fn U) * U1fn U - 1) = 0
          rw [Matrix.mem_unitaryGroup_iff']
          constructor
          · intro h; rw [h, sub_self]; simp [frobNormSq]
          · intro h
            ext i j
            have hij_le : ‖(star (U1fn U) * U1fn U - 1) i j‖ ^ 2 ≤
                frobNormSq (star (U1fn U) * U1fn U - 1) := by
              unfold frobNormSq
              exact le_trans
                (Finset.single_le_sum
                  (f := fun b => ‖(star (U1fn U) * U1fn U - 1) i b‖ ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
                (Finset.single_le_sum
                  (f := fun a => ∑ b : Fin N, ‖(star (U1fn U) * U1fn U - 1) a b‖ ^ 2)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
            rw [h] at hij_le
            have hn0 : ‖(star (U1fn U) * U1fn U - 1) i j‖ = 0 := by
              nlinarith [norm_nonneg ((star (U1fn U) * U1fn U - 1) i j)]
            exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
        have hcomp :
            { U : GaugeConfig N L | U1fn U ∉ Matrix.unitaryGroup (Fin N) ℂ } =
              { U : GaugeConfig N L | U1fn U ∈ Matrix.unitaryGroup (Fin N) ℂ }ᶜ := rfl
        rw [hcomp, heq]
        refine (measurableSet_eq_fun ?_ measurable_const).compl
        have hfn :
            (fun U : GaugeConfig N L => frobNormSq (star (U1fn U) * U1fn U - 1)) =
            fun U => ∑ a : Fin N, ∑ b : Fin N,
              ‖(∑ m : Fin N, star (U1fn U m a) * U1fn U m b) -
                (1 : Matrix (Fin N) (Fin N) ℂ) a b‖ ^ 2 := by
          funext U
          unfold frobNormSq
          simp [Matrix.sub_apply, Matrix.mul_apply, Matrix.star_apply]
        rw [hfn]
        refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
        refine (((Finset.measurable_sum _ fun m _ =>
          (continuous_star.measurable.comp (hU1_meas m a)).mul (hU1_meas m b)).sub
          measurable_const).norm).pow_const 2
      have hset2 : MeasurableSet { U : GaugeConfig N L | 28 * ε < frobNormSq (U1fn U - (U e).1) } := by
        refine measurableSet_lt measurable_const ?_
        have hsub_cont : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
        have hUe : ∀ a b : Fin N, Measurable (fun U : GaugeConfig N L => (U e).1 a b) :=
          fun a b =>
            (((continuous_apply b).comp ((continuous_apply a).comp hsub_cont)).measurable).comp
              (measurable_pi_apply e)
        unfold frobNormSq
        refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ => ?_
        have heq : (fun U : GaugeConfig N L => ‖(U1fn U - (U e).1) a b‖ ^ 2) =
            fun U => ‖U1fn U a b - (U e).1 a b‖ ^ 2 := rfl
        rw [heq]
        exact (((hU1_meas a b).sub (hUe a b)).norm).pow_const 2
      exact hset1.union hset2
    have hE_sun_int : Integrable
        (E_sun.indicator (boltzmannWeight (N := N) (L := L) β)) (configHaar N L) :=
      hbw_int.indicator hE_sun_meas
    have hE_pol_int : Integrable
        (E_pol.indicator (boltzmannWeight (N := N) (L := L) β)) (configHaar N L) :=
      hbw_int.indicator hE_pol_meas
    have hprob_mono : wilsonProb N L β E_sun ≤ wilsonProb N L β E_pol := by
      unfold wilsonProb
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      rw [← integral_indicator hE_sun_meas, ← integral_indicator hE_pol_meas]
      exact integral_mono hE_sun_int hE_pol_int fun U =>
        Set.indicator_le_indicator_of_subset hsub
          (fun _ => le_of_lt (boltzmannWeight_pos β _)) U
    exact le_trans hprob_mono
      ((rgPolarUnitaryProj_exact_unitarity_and_staple_stability.2.2.2 e).2
        hN heven hM2 hβ hlogLs hε0 hε36)
  · intro x₀ R T
    let W_coarse : GaugeConfig N L → ℂ := fun U => rectWilsonLoop x₀ R T (rgCoarseGaugeConfig U)
    let W_fine : GaugeConfig N L → ℂ := rectWilsonLoop x₀ R T
    let diffNorm : GaugeConfig N L → ℝ := fun U => ‖W_coarse U - W_fine U‖
    have hW_fine_cont : Continuous W_fine := continuous_rectWilsonLoop x₀ R T
    have hW_coarse_meas : Measurable W_coarse :=
      hW_fine_cont.measurable.comp measurable_rgCoarseGaugeConfig
    have hbw_c_cont : Continuous (fun U : GaugeConfig N L => (boltzmannWeight β U : ℂ)) :=
      Complex.continuous_ofReal.comp hbw_cont
    have hW_fine_int : Integrable (fun U => (boltzmannWeight β U : ℂ) * W_fine U) (configHaar N L) :=
      (hbw_c_cont.mul hW_fine_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hW_coarse_int : Integrable (fun U => (boltzmannWeight β U : ℂ) * W_coarse U) (configHaar N L) := by
      refine (hbw_int).mono'
        (hbw_c_cont.measurable.mul hW_coarse_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (boltzmannWeight_pos β U))]
      calc boltzmannWeight β U * ‖W_coarse U‖
          ≤ boltzmannWeight β U * 1 :=
            mul_le_mul_of_nonneg_left
              (norm_rectWilsonLoop_le_one hN1 x₀ R T (rgCoarseGaugeConfig U))
              (le_of_lt (boltzmannWeight_pos β U))
        _ = boltzmannWeight β U := mul_one _
    have hdiff_int : Integrable (fun U => diffNorm U * boltzmannWeight β U) (configHaar N L) := by
      refine (hbw_int.const_mul 2).mono'
        (((hW_coarse_meas.sub hW_fine_cont.measurable).norm).mul hbw_cont.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hbw_nn)]
      have hle2 : diffNorm U ≤ 2 := by
        calc ‖W_coarse U - W_fine U‖ ≤ ‖W_coarse U‖ + ‖W_fine U‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add
              (norm_rectWilsonLoop_le_one hN1 x₀ R T (rgCoarseGaugeConfig U))
              (norm_rectWilsonLoop_le_one hN1 x₀ R T U)
          _ = 2 := by norm_num
      exact mul_le_mul_of_nonneg_right hle2 hbw_nn
    have hjensen :
        ‖wilsonExpectationC N L β W_coarse - wilsonExpectationC N L β W_fine‖ ≤
          wilsonExpectation N L β diffNorm := by
      unfold wilsonExpectationC wilsonExpectation
      have hsub_div :
          (∫ U, (boltzmannWeight β U : ℂ) * W_coarse U ∂(configHaar N L)) /
              (partitionFunction N L β : ℂ) -
            (∫ U, (boltzmannWeight β U : ℂ) * W_fine U ∂(configHaar N L)) /
              (partitionFunction N L β : ℂ) =
          (∫ U, (boltzmannWeight β U : ℂ) * (W_coarse U - W_fine U) ∂(configHaar N L)) /
            (partitionFunction N L β : ℂ) := by
        rw [← sub_div, ← integral_sub hW_coarse_int hW_fine_int]
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
      rw [hsub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hZ_pos)]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      refine le_trans (norm_integral_le_integral_norm _) (le_of_eq ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (boltzmannWeight_pos β U)), mul_comm]
    refine ⟨hjensen, ?_⟩
    let xlnk : Link4D L → GaugeConfig N L → ℝ := fun e U =>
      Real.sqrt (frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) / Real.sqrt (N : ℝ)
    let perimSum : GaugeConfig N L → ℝ := fun U =>
      (∑ j ∈ Finset.range R, xlnk (shiftSiteN x₀ 0 j, 0) U) +
      (∑ j ∈ Finset.range T, xlnk (shiftSiteN (shiftSiteN x₀ 0 R) 1 j, 1) U) +
      (∑ j ∈ Finset.range R, xlnk (shiftSiteN (shiftSiteN x₀ 1 T) 0 j, 0) U) +
      (∑ j ∈ Finset.range T, xlnk (shiftSiteN x₀ 1 j, 1) U)
    have hpt_perim : ∀ U : GaugeConfig N L, diffNorm U ≤ perimSum U := by
      intro U
      dsimp only [diffNorm, W_coarse, W_fine, rectWilsonLoop]
      rw [← sub_div, ← Matrix.trace_sub]
      have htr := norm_trace_div_le_sqrt_frob_div_sqrt_s2 hN1
        ((rectLoopHolonomy x₀ R T (rgCoarseGaugeConfig U)).1 - (rectLoopHolonomy x₀ R T U).1)
      let U' := rgCoarseGaugeConfig U
      let L1' := lineHolonomy x₀ 0 R U'; let L1 := lineHolonomy x₀ 0 R U
      let L2' := lineHolonomy (shiftSiteN x₀ 0 R) 1 T U'
      let L2 := lineHolonomy (shiftSiteN x₀ 0 R) 1 T U
      let L3' := lineHolonomy (shiftSiteN x₀ 1 T) 0 R U'
      let L3 := lineHolonomy (shiftSiteN x₀ 1 T) 0 R U
      let L4' := lineHolonomy x₀ 1 T U'; let L4 := lineHolonomy x₀ 1 T U
      have hm1 := sqrt_frobNormSq_mul_sub_mul_s2
        (L1' * L2' * (L3')⁻¹) (L1 * L2 * L3⁻¹) ((L4')⁻¹) (L4⁻¹)
      have hm2 := sqrt_frobNormSq_mul_sub_mul_s2
        (L1' * L2') (L1 * L2) ((L3')⁻¹) (L3⁻¹)
      have hm3 := sqrt_frobNormSq_mul_sub_mul_s2 L1' L1 L2' L2
      rw [frobNormSq_inv_sub_inv_s2] at hm1 hm2
      have ht1 := lineHolonomy_sqrt_frob_telescope_s2 x₀ 0 U' U R
      have ht2 := lineHolonomy_sqrt_frob_telescope_s2 (shiftSiteN x₀ 0 R) 1 U' U T
      have ht3 := lineHolonomy_sqrt_frob_telescope_s2 (shiftSiteN x₀ 1 T) 0 U' U R
      have ht4 := lineHolonomy_sqrt_frob_telescope_s2 x₀ 1 U' U T
      have hloop_le :
          Real.sqrt (frobNormSq
            ((rectLoopHolonomy x₀ R T U').1 - (rectLoopHolonomy x₀ R T U).1)) ≤
            (∑ j ∈ Finset.range R,
              Real.sqrt (frobNormSq
                ((U' (shiftSiteN x₀ 0 j, 0)).1 - (U (shiftSiteN x₀ 0 j, 0)).1))) +
            (∑ j ∈ Finset.range T,
              Real.sqrt (frobNormSq
                ((U' (shiftSiteN (shiftSiteN x₀ 0 R) 1 j, 1)).1 -
                  (U (shiftSiteN (shiftSiteN x₀ 0 R) 1 j, 1)).1))) +
            (∑ j ∈ Finset.range R,
              Real.sqrt (frobNormSq
                ((U' (shiftSiteN (shiftSiteN x₀ 1 T) 0 j, 0)).1 -
                  (U (shiftSiteN (shiftSiteN x₀ 1 T) 0 j, 0)).1))) +
            (∑ j ∈ Finset.range T,
              Real.sqrt (frobNormSq
                ((U' (shiftSiteN x₀ 1 j, 1)).1 - (U (shiftSiteN x₀ 1 j, 1)).1))) := by
        unfold rectLoopHolonomy
        dsimp only [L1', L1, L2', L2, L3', L3, L4', L4] at hm1 hm2 hm3 ht1 ht2 ht3 ht4
        linarith only [hm1, hm2, hm3, ht1, ht2, ht3, ht4]
      have hdiv_le := div_le_div_of_nonneg_right hloop_le (Real.sqrt_nonneg (N : ℝ))
      have hrhs_eq :
          ((∑ j ∈ Finset.range R,
              Real.sqrt (frobNormSq
                ((U' (shiftSiteN x₀ 0 j, 0)).1 - (U (shiftSiteN x₀ 0 j, 0)).1))) +
            (∑ j ∈ Finset.range T,
              Real.sqrt (frobNormSq
                ((U' (shiftSiteN (shiftSiteN x₀ 0 R) 1 j, 1)).1 -
                  (U (shiftSiteN (shiftSiteN x₀ 0 R) 1 j, 1)).1))) +
            (∑ j ∈ Finset.range R,
              Real.sqrt (frobNormSq
                ((U' (shiftSiteN (shiftSiteN x₀ 1 T) 0 j, 0)).1 -
                  (U (shiftSiteN (shiftSiteN x₀ 1 T) 0 j, 0)).1))) +
            (∑ j ∈ Finset.range T,
              Real.sqrt (frobNormSq
                ((U' (shiftSiteN x₀ 1 j, 1)).1 - (U (shiftSiteN x₀ 1 j, 1)).1)))) /
            Real.sqrt (N : ℝ) = perimSum U := by
        dsimp only [perimSum, xlnk, U']
        simp only [add_div, Finset.sum_div]
      rw [hrhs_eq] at hdiv_le
      exact le_trans htr hdiv_le
    have hsum_range_exp : ∀ (K : ℕ) (efn : ℕ → Link4D L),
        Integrable
          (fun U : GaugeConfig N L =>
            (∑ j ∈ Finset.range K, xlnk (efn j) U) * boltzmannWeight β U)
          (configHaar N L) ∧
        wilsonExpectation N L β (fun U => ∑ j ∈ Finset.range K, xlnk (efn j) U) ≤
          (K : ℝ) * (55 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β)) := by
      intro K efn
      have hfn :
          (fun U : GaugeConfig N L =>
            (∑ j ∈ Finset.range K, xlnk (efn j) U) * boltzmannWeight β U) =
          fun U => ∑ j ∈ Finset.range K, xlnk (efn j) U * boltzmannWeight β U := by
        funext U; exact Finset.sum_mul _ _ _
      have hint_K : Integrable
          (fun U : GaugeConfig N L =>
            (∑ j ∈ Finset.range K, xlnk (efn j) U) * boltzmannWeight β U)
          (configHaar N L) := by
        rw [hfn]
        exact integrable_finsetSum _ fun j _ => (hlink_l1 (efn j)).1
      refine ⟨hint_K, ?_⟩
      have hexp_eq :
          wilsonExpectation N L β (fun U => ∑ j ∈ Finset.range K, xlnk (efn j) U) =
            ∑ j ∈ Finset.range K, wilsonExpectation N L β (xlnk (efn j)) := by
        unfold wilsonExpectation
        rw [hfn,
          integral_finsetSum (μ := configHaar N L) (Finset.range K)
            (f := fun j (U : GaugeConfig N L) => xlnk (efn j) U * boltzmannWeight β U)
            (fun j _ => (hlink_l1 (efn j)).1),
          Finset.sum_div]
      rw [hexp_eq]
      calc (∑ j ∈ Finset.range K, wilsonExpectation N L β (xlnk (efn j)))
          ≤ ∑ _j ∈ Finset.range K, (55 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β)) :=
            Finset.sum_le_sum fun j _ => (hlink_l1 (efn j)).2
        _ = (K : ℝ) * (55 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rcases hsum_range_exp R (fun j => (shiftSiteN x₀ 0 j, 0)) with ⟨hi1, hb1⟩
    rcases hsum_range_exp T (fun j => (shiftSiteN (shiftSiteN x₀ 0 R) 1 j, 1)) with ⟨hi2, hb2⟩
    rcases hsum_range_exp R (fun j => (shiftSiteN (shiftSiteN x₀ 1 T) 0 j, 0)) with ⟨hi3, hb3⟩
    rcases hsum_range_exp T (fun j => (shiftSiteN x₀ 1 j, 1)) with ⟨hi4, hb4⟩
    let g1 : GaugeConfig N L → ℝ :=
      fun U => (∑ j ∈ Finset.range R, xlnk (shiftSiteN x₀ 0 j, 0) U) * boltzmannWeight β U
    let g2 : GaugeConfig N L → ℝ :=
      fun U => (∑ j ∈ Finset.range T, xlnk (shiftSiteN (shiftSiteN x₀ 0 R) 1 j, 1) U) *
        boltzmannWeight β U
    let g3 : GaugeConfig N L → ℝ :=
      fun U => (∑ j ∈ Finset.range R, xlnk (shiftSiteN (shiftSiteN x₀ 1 T) 0 j, 0) U) *
        boltzmannWeight β U
    let g4 : GaugeConfig N L → ℝ :=
      fun U => (∑ j ∈ Finset.range T, xlnk (shiftSiteN x₀ 1 j, 1) U) * boltzmannWeight β U
    have hfn_perim : (fun U => perimSum U * boltzmannWeight β U) = ((g1 + g2) + (g3 + g4)) := by
      funext U
      change perimSum U * boltzmannWeight β U = (g1 U + g2 U) + (g3 U + g4 U)
      dsimp only [perimSum, g1, g2, g3, g4]
      ring
    have hperim_int : Integrable (fun U => perimSum U * boltzmannWeight β U) (configHaar N L) := by
      rw [hfn_perim]
      exact (hi1.add hi2).add (hi3.add hi4)
    have hmono : wilsonExpectation N L β diffNorm ≤ wilsonExpectation N L β perimSum := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono hdiff_int hperim_int fun U =>
        mul_le_mul_of_nonneg_right (hpt_perim U) (le_of_lt (boltzmannWeight_pos β U))
    have hperim_split :
        wilsonExpectation N L β perimSum =
          wilsonExpectation N L β (fun U => ∑ j ∈ Finset.range R, xlnk (shiftSiteN x₀ 0 j, 0) U) +
          wilsonExpectation N L β
            (fun U => ∑ j ∈ Finset.range T, xlnk (shiftSiteN (shiftSiteN x₀ 0 R) 1 j, 1) U) +
          wilsonExpectation N L β
            (fun U => ∑ j ∈ Finset.range R, xlnk (shiftSiteN (shiftSiteN x₀ 1 T) 0 j, 0) U) +
          wilsonExpectation N L β (fun U => ∑ j ∈ Finset.range T, xlnk (shiftSiteN x₀ 1 j, 1) U) := by
      unfold wilsonExpectation
      have hi1' : Integrable g1 (configHaar N L) := hi1
      have hi2' : Integrable g2 (configHaar N L) := hi2
      have hi3' : Integrable g3 (configHaar N L) := hi3
      have hi4' : Integrable g4 (configHaar N L) := hi4
      have hi12 : Integrable (fun U => g1 U + g2 U) (configHaar N L) := hi1'.add hi2'
      have hi34 : Integrable (fun U => g3 U + g4 U) (configHaar N L) := hi3'.add hi4'
      have hpt_g : ∀ U : GaugeConfig N L,
          perimSum U * boltzmannWeight β U = (g1 U + g2 U) + (g3 U + g4 U) := by
        intro U; dsimp only [perimSum, g1, g2, g3, g4]; ring
      simp_rw [hpt_g]
      rw [integral_add hi12 hi34, integral_add hi1' hi2', integral_add hi3' hi4']
      dsimp only [g1, g2, g3, g4]
      field_simp [ne_of_gt hZ_pos]
      ring
    rw [hperim_split] at hmono
    push_cast
    linarith only [hmono, hb1, hb2, hb3, hb4]
  · intro μ x
    let P_diff : GaugeConfig N L → ℝ := fun U =>
      ‖axisPolyakovLoopC μ x (rgCoarseGaugeConfig U) - axisPolyakovLoopC μ x U‖
    let xlnk : Link4D L → GaugeConfig N L → ℝ := fun e U =>
      Real.sqrt (frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) / Real.sqrt (N : ℝ)
    let polySum : GaugeConfig N L → ℝ := fun U =>
      ∑ j ∈ Finset.range (L μ),
        xlnk (Function.update x μ (x μ + (j : ZMod (L μ))), μ) U
    have hP_cont : Continuous (axisPolyakovLoopC (N := N) (L := L) μ x) := by
      unfold axisPolyakovLoopC
      have hsub : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
      have hline_cont : ∀ m : ℕ,
          Continuous (fun U : GaugeConfig N L => axisLineHolonomy μ x U m) := by
        intro m
        induction m with
        | zero => exact continuous_const
        | succ n ih => exact ih.mul (continuous_apply _)
      have htr_cont :
          Continuous (fun U : GaugeConfig N L => (axisLineHolonomy μ x U (L μ)).1.trace) := by
        unfold Matrix.trace Matrix.diag
        refine continuous_finsetSum _ fun i _ => ?_
        exact (continuous_apply i).comp
          ((continuous_apply i).comp (hsub.comp (hline_cont (L μ))))
      exact htr_cont.div_const _
    have hP_diff_int : Integrable (fun U => P_diff U * boltzmannWeight β U) (configHaar N L) := by
      refine (hbw_int.const_mul 2).mono'
        ((((hP_cont.measurable.comp measurable_rgCoarseGaugeConfig).sub
          hP_cont.measurable).norm).mul hbw_cont.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hbw_nn)]
      have hle2 : P_diff U ≤ 2 := by
        calc P_diff U
            ≤ ‖axisPolyakovLoopC μ x (rgCoarseGaugeConfig U)‖ + ‖axisPolyakovLoopC μ x U‖ :=
              norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add
              (norm_axisPolyakovLoopC_le_one_s2 hN1 μ x (rgCoarseGaugeConfig U))
              (norm_axisPolyakovLoopC_le_one_s2 hN1 μ x U)
          _ = 2 := by norm_num
      exact mul_le_mul_of_nonneg_right hle2 hbw_nn
    have hpt_poly : ∀ U : GaugeConfig N L, P_diff U ≤ polySum U := by
      intro U
      dsimp only [P_diff, axisPolyakovLoopC]
      rw [← sub_div, ← Matrix.trace_sub]
      have htr := norm_trace_div_le_sqrt_frob_div_sqrt_s2 hN1
        ((axisLineHolonomy μ x (rgCoarseGaugeConfig U) (L μ)).1 -
          (axisLineHolonomy μ x U (L μ)).1)
      have htel := div_le_div_of_nonneg_right
        (axisLineHolonomy_sqrt_frob_telescope_s2 μ x (rgCoarseGaugeConfig U) U (L μ))
        (Real.sqrt_nonneg (N : ℝ))
      rw [Finset.sum_div] at htel
      exact le_trans htr htel
    have hfn_poly :
        (fun U => polySum U * boltzmannWeight β U) =
        fun U => ∑ j ∈ Finset.range (L μ),
          xlnk (Function.update x μ (x μ + (j : ZMod (L μ))), μ) U * boltzmannWeight β U := by
      funext U; exact Finset.sum_mul _ _ _
    have hpoly_int : Integrable (fun U => polySum U * boltzmannWeight β U) (configHaar N L) := by
      rw [hfn_poly]
      exact integrable_finsetSum _ fun j _ =>
        (hlink_l1 (Function.update x μ (x μ + (j : ZMod (L μ))), μ)).1
    have hmono : wilsonExpectation N L β P_diff ≤ wilsonExpectation N L β polySum := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono hP_diff_int hpoly_int fun U =>
        mul_le_mul_of_nonneg_right (hpt_poly U) (le_of_lt (boltzmannWeight_pos β U))
    have hpoly_exp :
        wilsonExpectation N L β polySum =
          ∑ j ∈ Finset.range (L μ),
            wilsonExpectation N L β
              (xlnk (Function.update x μ (x μ + (j : ZMod (L μ))), μ)) := by
      unfold wilsonExpectation
      rw [hfn_poly,
        integral_finsetSum (μ := configHaar N L) (Finset.range (L μ))
          (f := fun j (U : GaugeConfig N L) =>
            xlnk (Function.update x μ (x μ + (j : ZMod (L μ))), μ) U * boltzmannWeight β U)
          (fun j _ => (hlink_l1 (Function.update x μ (x μ + (j : ZMod (L μ))), μ)).1),
        Finset.sum_div]
    calc wilsonExpectation N L β P_diff
        ≤ wilsonExpectation N L β polySum := hmono
      _ = ∑ j ∈ Finset.range (L μ),
            wilsonExpectation N L β
              (xlnk (Function.update x μ (x μ + (j : ZMod (L μ))), μ)) := hpoly_exp
      _ ≤ ∑ _j ∈ Finset.range (L μ),
            (55 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β)) :=
          Finset.sum_le_sum fun j _ =>
            (hlink_l1 (Function.update x μ (x μ + (j : ZMod (L μ))), μ)).2
      _ = 55 * (L μ : ℝ) * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring


/-! ## Section 3: Global 4D Periodic-Torus Non-Abelian Wilson Action Coercivity Modulo
`(SU(N)⁴)_{comm}` and Weak-Coupling Global Moduli Localization -/

/-- Global locally `SU(N)`-gauge-invariant `L²(𝕋⁴)` toron-quotient fluctuation energy across all
`4 ∏_α L_α` bulk and boundary wrapping links of the 4D periodic torus:
`∑_{e : Link4D L} ‖(combGaugeFix U e).1 - (combToronProjection U e).1‖_F²`. -/
noncomputable def toronQuotientDefect {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (U : GaugeConfig N L) : ℝ :=
  ∑ e : Link4D L, frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1)

/-- Locally `SU(N)`-gauge-invariant all-slice Lüscher non-Abelian holonomy commutator functional
integrating `‖[P_μ(U, x), P_ν(U, x)]‖_F² / (L_μ L_ν)²` over all basepoints `x ∈ Site4D L` and all
six coordinate planes `μ < ν`, where `P_μ(U, x) = axisLineHolonomy μ x U (L μ)`. -/
noncomputable def allSliceToronCommutatorEnergy {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (U : GaugeConfig N L) : ℝ :=
  ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
    (1 / (((L q.1.1 : ℝ) * (L q.1.2 : ℝ)) ^ 2)) *
      ∑ x : Site4D L,
        frobNormSq
          ((axisLineHolonomy q.1.1 x U (L q.1.1)).1 *
              (axisLineHolonomy q.1.2 x U (L q.1.2)).1 -
            (axisLineHolonomy q.1.2 x U (L q.1.2)).1 *
              (axisLineHolonomy q.1.1 x U (L q.1.1)).1)

private theorem frobNormSq_commutator_eq_groupComm_s3 {N : ℕ} (A B : SUN N) :
    frobNormSq (A.1 * B.1 - B.1 * A.1) = frobNormSq ((A * B * A⁻¹ * B⁻¹).1 - 1) := by
  have hBinv : (B⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (B⁻¹).2).1
  have hAinv : (A⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (A⁻¹).2).1
  have hAA : A.1 * (A⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel A)
  have hBB : B.1 * (B⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
  have h1 : (A.1 * B.1 - B.1 * A.1) * (A⁻¹).1 * (B⁻¹).1 = (A * B * A⁻¹ * B⁻¹).1 - 1 := by
    change (A.1 * B.1 - B.1 * A.1) * (A⁻¹).1 * (B⁻¹).1 =
      A.1 * B.1 * (A⁻¹).1 * (B⁻¹).1 - 1
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc (B.1), hAA, Matrix.mul_one, hBB]
  rw [← h1, frobNormSq_mul_unitary_right _ hBinv, frobNormSq_mul_unitary_right _ hAinv]

private theorem axisLineHolonomy_toronFlatConfig_full_s3 {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (W : Fin 4 → SUN N) (μ : Fin 4) (x : Site4D L) :
    axisLineHolonomy μ x (toronFlatConfig W) (L μ) = W μ := by
  have hL_pos : 0 < L μ := Nat.pos_of_ne_zero (NeZero.ne (L μ))
  have hx_lt : (x μ).val < L μ := (x μ).val_lt
  let j₀ : ℕ := L μ - 1 - (x μ).val
  have hj₀_lt : j₀ < L μ := by dsimp only [j₀]; omega
  have hj₀_hit : (x μ + (j₀ : ZMod (L μ))).val + 1 = L μ := by
    have hsum : (x μ).val + j₀ = L μ - 1 := by dsimp only [j₀]; omega
    have hcast : x μ + (j₀ : ZMod (L μ)) = (((x μ).val + j₀ : ℕ) : ZMod (L μ)) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [hcast, hsum, ZMod.val_natCast_of_lt (by omega)]
    omega
  have hj_miss : ∀ j : ℕ, j < L μ → j ≠ j₀ →
      (x μ + (j : ZMod (L μ))).val + 1 ≠ L μ := by
    intro j hj_lt hj_ne hhit
    have hval_eq : (x μ + (j : ZMod (L μ))).val = (x μ + (j₀ : ZMod (L μ))).val := by
      omega
    have hz_eq : x μ + (j : ZMod (L μ)) = x μ + (j₀ : ZMod (L μ)) :=
      ZMod.val_injective (L μ) hval_eq
    have hcast_eq : (j : ZMod (L μ)) = (j₀ : ZMod (L μ)) := add_left_cancel hz_eq
    have hnat_eq := congrArg ZMod.val hcast_eq
    rw [ZMod.val_natCast_of_lt hj_lt, ZMod.val_natCast_of_lt hj₀_lt] at hnat_eq
    exact hj_ne hnat_eq
  have hrec : ∀ m : ℕ, m ≤ L μ →
      axisLineHolonomy μ x (toronFlatConfig W) m = (if j₀ < m then W μ else 1) := by
    intro m hm
    induction m with
    | zero =>
        simp [axisLineHolonomy]
    | succ n ih =>
        have hn_lt : n < L μ := by omega
        have ih_n := ih (le_of_lt hn_lt)
        change axisLineHolonomy μ x (toronFlatConfig W) n *
            toronFlatConfig W (Function.update x μ (x μ + (n : ZMod (L μ))), μ) = _
        rw [ih_n]
        have htf :
            toronFlatConfig W (Function.update x μ (x μ + (n : ZMod (L μ))), μ) =
              if (x μ + (n : ZMod (L μ))).val + 1 = L μ then W μ else 1 := by
          unfold toronFlatConfig
          dsimp only
          simp only [Function.update_self]
        rw [htf]
        by_cases hnj : n = j₀
        · cases hnj
          have hlt_succ : j₀ < j₀ + 1 := Nat.lt_succ_self j₀
          simp [hj₀_hit, hlt_succ]
        · have hmiss := hj_miss n hn_lt hnj
          have hiff : (j₀ < n) ↔ (j₀ < n + 1) := by omega
          simp [hmiss, ← hiff]
  rw [hrec (L μ) (le_refl _)]
  simp [hj₀_lt]

private theorem mem_torus2DSheetPlaquettes_iff_s3 {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {μ ν : Fin 4} (hμν : μ < ν) (x : Site4D L) (p : Plaquette4D L) :
    p ∈ torus2DSheetPlaquettes μ ν hμν x ↔
      p.1.2 = (μ, ν) ∧ ∀ ρ : Fin 4, ρ ≠ μ → ρ ≠ ν → x ρ = p.1.1 ρ := by
  have hne : μ ≠ ν := ne_of_lt hμν
  constructor
  · intro hp
    unfold torus2DSheetPlaquettes at hp
    rcases Finset.mem_image.mp hp with ⟨⟨s, k⟩, _, hsk⟩
    rw [← hsk]
    refine ⟨rfl, fun ρ hρμ hρν => ?_⟩
    dsimp only
    rw [Function.update_of_ne hρν, Function.update_of_ne hρμ]
  · rintro ⟨hp_dir, hcoords⟩
    rcases p with ⟨⟨y, α, γ⟩, hlt⟩
    dsimp only at hp_dir hcoords
    have hα : α = μ := congrArg Prod.fst hp_dir
    have hγ : γ = ν := congrArg Prod.snd hp_dir
    cases hα; cases hγ
    unfold torus2DSheetPlaquettes
    rw [Finset.mem_image]
    let s : ℕ := (y μ - x μ).val
    let k : ℕ := (y ν - x ν).val
    refine ⟨(s, k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (y μ - x μ).val_lt,
      Finset.mem_range.mpr (y ν - x ν).val_lt⟩, ?_⟩
    apply Subtype.ext
    dsimp only
    congr 1
    ext ρ
    by_cases hρν : ρ = ν
    · subst hρν
      rw [Function.update_self]
      dsimp only [k]
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    · rw [Function.update_of_ne hρν]
      by_cases hρμ : ρ = μ
      · subst hρμ
        rw [Function.update_self]
        dsimp only [s]
        rw [ZMod.natCast_zmod_val, add_sub_cancel]
      · rw [Function.update_of_ne hρμ]
        exact hcoords ρ hρμ hρν

private theorem sum_sites_torus2DSheetPlaquettes_eq_s3 {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {μ ν : Fin 4} (hμν : μ < ν) (g : Plaquette4D L → ℝ) :
    (∑ x : Site4D L, ∑ p ∈ torus2DSheetPlaquettes μ ν hμν x, g p) =
      ((L μ : ℝ) * (L ν : ℝ)) *
        ∑ p : Plaquette4D L, (if p.1.2 = (μ, ν) then g p else 0) := by
  have hne : μ ≠ ν := ne_of_lt hμν
  have h1 :
      (∑ x : Site4D L, ∑ p ∈ torus2DSheetPlaquettes μ ν hμν x, g p) =
        ∑ p : Plaquette4D L,
          ((Finset.univ.filter (fun x : Site4D L => p ∈ torus2DSheetPlaquettes μ ν hμν x)).card : ℝ) *
            g p := by
    have ha :
        (∑ x : Site4D L, ∑ p ∈ torus2DSheetPlaquettes μ ν hμν x, g p) =
          ∑ x : Site4D L, ∑ p : Plaquette4D L,
            if p ∈ torus2DSheetPlaquettes μ ν hμν x then g p else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter]
      congr 1; ext p; simp
    rw [ha, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p.1.2 = (μ, ν)
  · simp only [hp, ↓reduceIte]
    have hcard :
        (Finset.univ.filter (fun x : Site4D L => p ∈ torus2DSheetPlaquettes μ ν hμν x)).card =
          L μ * L ν := by
      let φ : ZMod (L μ) × ZMod (L ν) → Site4D L :=
        fun ab => Function.update (Function.update p.1.1 μ ab.1) ν ab.2
      have hφ_inj : Function.Injective φ := by
        intro ab₁ ab₂ h
        have hν_eq : ab₁.2 = ab₂.2 := by
          have hv := congrFun h ν
          dsimp only [φ] at hv
          rwa [Function.update_self, Function.update_self] at hv
        have hμ_eq : ab₁.1 = ab₂.1 := by
          have hm := congrFun h μ
          dsimp only [φ] at hm
          rwa [Function.update_of_ne hne, Function.update_self,
            Function.update_of_ne hne, Function.update_self] at hm
        exact Prod.ext hμ_eq hν_eq
      have himg :
          (Finset.univ : Finset (ZMod (L μ) × ZMod (L ν))).image φ =
            Finset.univ.filter (fun x : Site4D L => p ∈ torus2DSheetPlaquettes μ ν hμν x) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
          mem_torus2DSheetPlaquettes_iff_s3, hp]
        constructor
        · rintro ⟨⟨a, b⟩, rfl⟩
          intro ρ hρμ hρν
          dsimp only [φ]
          rw [Function.update_of_ne hρν, Function.update_of_ne hρμ]
        · intro hcoords
          refine ⟨(x μ, x ν), ?_⟩
          ext ρ
          dsimp only [φ]
          by_cases hρν : ρ = ν
          · subst hρν; rw [Function.update_self]
          · rw [Function.update_of_ne hρν]
            by_cases hρμ : ρ = μ
            · subst hρμ; rw [Function.update_self]
            · rw [Function.update_of_ne hρμ, hcoords ρ hρμ hρν]
      rw [← himg, Finset.card_image_of_injective _ hφ_inj, Finset.card_univ,
        Fintype.card_prod, ZMod.card, ZMod.card]
    rw [hcard]
    push_cast
    ring
  · simp only [hp, ↓reduceIte, mul_zero]
    have hempty :
        Finset.univ.filter (fun x : Site4D L => p ∈ torus2DSheetPlaquettes μ ν hμν x) = ∅ := by
      ext x
      simp [mem_torus2DSheetPlaquettes_iff_s3, hp]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_mul]

private theorem allSliceToronCommutatorEnergy_le_sum_plaquettes_s3 {N : ℕ}
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (U : GaugeConfig N L) :
    allSliceToronCommutatorEnergy U ≤
      ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
  unfold allSliceToronCommutatorEnergy
  have hplane : ∀ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
      (1 / (((L q.1.1 : ℝ) * (L q.1.2 : ℝ)) ^ 2)) *
        (∑ x : Site4D L,
          frobNormSq
            ((axisLineHolonomy q.1.1 x U (L q.1.1)).1 *
                (axisLineHolonomy q.1.2 x U (L q.1.2)).1 -
              (axisLineHolonomy q.1.2 x U (L q.1.2)).1 *
                (axisLineHolonomy q.1.1 x U (L q.1.1)).1)) ≤
      ∑ p : Plaquette4D L,
        (if p.1.2 = q.1 then frobNormSq ((plaquetteHolonomy U p).1 - 1) else 0) := by
    intro q
    let μ := q.1.1
    let ν := q.1.2
    have hμν : μ < ν := q.2
    have hLμ_ne : (L μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (L μ))
    have hLν_ne : (L ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (L ν))
    have hprod_ne : (L μ : ℝ) * (L ν : ℝ) ≠ 0 := mul_ne_zero hLμ_ne hLν_ne
    have hsum_le :
        (∑ x : Site4D L,
          frobNormSq
            ((axisLineHolonomy μ x U (L μ)).1 * (axisLineHolonomy ν x U (L ν)).1 -
              (axisLineHolonomy ν x U (L ν)).1 * (axisLineHolonomy μ x U (L μ)).1)) ≤
        (((L μ : ℝ) * (L ν : ℝ)) ^ 2) *
          ∑ p : Plaquette4D L,
            (if p.1.2 = (μ, ν) then frobNormSq ((plaquetteHolonomy U p).1 - 1) else 0) := by
      calc (∑ x : Site4D L,
              frobNormSq
                ((axisLineHolonomy μ x U (L μ)).1 * (axisLineHolonomy ν x U (L ν)).1 -
                  (axisLineHolonomy ν x U (L ν)).1 * (axisLineHolonomy μ x U (L μ)).1))
          ≤ ∑ x : Site4D L,
              ((L μ * L ν : ℕ) : ℝ) *
                ∑ p ∈ torus2DSheetPlaquettes μ ν hμν x,
                  frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [frobNormSq_commutator_eq_groupComm_s3]
            exact (torus2D_holonomy_commutator_and_vortex_suppression hμν x).2.2.1 U
        _ = ((L μ : ℝ) * (L ν : ℝ)) *
              (∑ x : Site4D L, ∑ p ∈ torus2DSheetPlaquettes μ ν hμν x,
                frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
            rw [← Finset.mul_sum]
            push_cast
            rfl
        _ = (((L μ : ℝ) * (L ν : ℝ)) ^ 2) *
              ∑ p : Plaquette4D L,
                (if p.1.2 = (μ, ν) then frobNormSq ((plaquetteHolonomy U p).1 - 1) else 0) := by
            rw [sum_sites_torus2DSheetPlaquettes_eq_s3 hμν]
            ring
    calc (1 / (((L μ : ℝ) * (L ν : ℝ)) ^ 2)) *
          (∑ x : Site4D L,
            frobNormSq
              ((axisLineHolonomy μ x U (L μ)).1 * (axisLineHolonomy ν x U (L ν)).1 -
                (axisLineHolonomy ν x U (L ν)).1 * (axisLineHolonomy μ x U (L μ)).1))
        ≤ (1 / (((L μ : ℝ) * (L ν : ℝ)) ^ 2)) *
            ((((L μ : ℝ) * (L ν : ℝ)) ^ 2) *
              ∑ p : Plaquette4D L,
                (if p.1.2 = (μ, ν) then frobNormSq ((plaquetteHolonomy U p).1 - 1) else 0)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ∑ p : Plaquette4D L,
            (if p.1.2 = (μ, ν) then frobNormSq ((plaquetteHolonomy U p).1 - 1) else 0) := by
          field_simp [hprod_ne]
  have hpart :
      (∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
        ∑ p : Plaquette4D L,
          (if p.1.2 = q.1 then frobNormSq ((plaquetteHolonomy U p).1 - 1) else 0)) =
      ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single (⟨p.1.2, p.2⟩ : { q : Fin 4 × Fin 4 // q.1 < q.2 })]
    · simp
    · intro q _ hq_ne
      have hne_val : p.1.2 ≠ q.1 := fun heq => hq_ne (Subtype.ext heq.symm)
      simp [hne_val]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  exact le_trans (Finset.sum_le_sum fun q _ => hplane q) (le_of_eq hpart)

/-- **Global 4D Periodic-Torus Non-Abelian Wilson Action Coercivity Modulo `(SU(N)⁴)_{comm}`**:
On every 4D periodic torus (`[∀ α, NeZero (L α)]`, `hL : ∀ α, 2 ≤ L α`):
1. **Exact Local `SU(N)` Gauge Invariance, Nonnegativity, and Toron-Moduli Evaluation**:
   - Both `toronQuotientDefect` and `allSliceToronCommutatorEnergy` are nonnegative and strictly
     invariant under all local `SU(N)` gauge transformations `U ↦ gaugeTransform γ U`;
   - On every toron configuration `toronFlatConfig W`, `toronQuotientDefect (toronFlatConfig W) = 0`
     and `allSliceToronCommutatorEnergy (toronFlatConfig W) = (∏_α L_α) ∑_{μ < ν} ‖[W_μ, W_ν]‖_F² / (L_μ L_ν)²`.
2. **Variationally Sharp All-Slice Lüscher Commutator Lower Bound**: For `N ≥ 1`, every `β ≥ 0`,
   and every configuration `U : GaugeConfig N L`,
   `(β / (2 N)) · allSliceToronCommutatorEnergy U ≤ wilsonAction β U`.
3. **Global Periodic-Torus Non-Abelian Poincaré–Lüscher Coercivity & Moduli Zero-Locus
   Characterization**: Letting
   `S_max(L) = (L_1 + L_2 + L_3) + (L_0 + L_1 + L_2)(L_0 + L_1 + L_2 + L_3)`, for `N ≥ 1` and
   every `β > 0` and `U : GaugeConfig N L`:
   - `toronQuotientDefect U ≤ ((4 ∏_α L_α) S_max(L)² ) ((2 N) / β) wilsonAction β U`;
   - `toronQuotientDefect U + allSliceToronCommutatorEnergy U = 0 ↔ wilsonAction β U = 0 ↔
      (combGaugeFix U = combToronProjection U ∧ ∀ μ < ν, [combToronModes U μ, combToronModes U ν] = 0)`. -/
theorem global_toronQuotient_and_allSlice_luscher_action_coercivity
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (hL : ∀ α : Fin 4, 2 ≤ L α) :
    let Smax : ℕ := (L 1 + L 2 + L 3) + (L 0 + L 1 + L 2) * (L 0 + L 1 + L 2 + L 3)
    (∀ U : GaugeConfig N L,
      0 ≤ toronQuotientDefect U ∧
      0 ≤ allSliceToronCommutatorEnergy U ∧
      ∀ γ : Site4D L → SUN N,
        toronQuotientDefect (gaugeTransform γ U) = toronQuotientDefect U ∧
        allSliceToronCommutatorEnergy (gaugeTransform γ U) = allSliceToronCommutatorEnergy U) ∧
    (∀ W : Fin 4 → SUN N,
      toronQuotientDefect (toronFlatConfig (L := L) W) = 0 ∧
      allSliceToronCommutatorEnergy (toronFlatConfig (L := L) W) =
        (∏ α : Fin 4, (L α : ℝ)) *
          ∑ q : { q : Fin 4 × Fin 4 // q.1 < q.2 },
            (1 / (((L q.1.1 : ℝ) * (L q.1.2 : ℝ)) ^ 2)) *
              frobNormSq ((W q.1.1).1 * (W q.1.2).1 - (W q.1.2).1 * (W q.1.1).1)) ∧
    (1 ≤ N → ∀ {β : ℝ}, 0 ≤ β → ∀ U : GaugeConfig N L,
      (β / (2 * (N : ℝ))) * allSliceToronCommutatorEnergy U ≤ wilsonAction β U) ∧
    (1 ≤ N → ∀ {β : ℝ}, 0 < β → ∀ U : GaugeConfig N L,
      toronQuotientDefect U ≤
        (((4 * ∏ α : Fin 4, L α) * Smax ^ 2 : ℕ) : ℝ) * ((2 * (N : ℝ)) / β) *
          wilsonAction β U ∧
      (toronQuotientDefect U + allSliceToronCommutatorEnergy U = 0 ↔
        wilsonAction β U = 0) ∧
      (toronQuotientDefect U + allSliceToronCommutatorEnergy U = 0 ↔
        (combGaugeFix U = combToronProjection U ∧
          ∀ μ ν : Fin 4, μ < ν →
            combToronModes U μ * combToronModes U ν =
              combToronModes U ν * combToronModes U μ))) := by
  intro Smax
  have hmod := luscher_toron_commutator_action_and_moduli_classification (N := N) hL
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U
    have hq_nn : 0 ≤ toronQuotientDefect U :=
      Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _
    have hc_nn : 0 ≤ allSliceToronCommutatorEnergy U :=
      Finset.sum_nonneg fun _ _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _)
    refine ⟨hq_nn, hc_nn, fun γ => ⟨?_, ?_⟩⟩
    · unfold toronQuotientDefect
      refine Finset.sum_congr rfl fun e _ => ?_
      exact (((hmod.2.1 U).2.1 γ).2 e).2
    · unfold allSliceToronCommutatorEnergy
      refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      have hline_γ : ∀ μ : Fin 4,
          axisLineHolonomy μ x (gaugeTransform γ U) (L μ) =
            γ x * axisLineHolonomy μ x U (L μ) * (γ x)⁻¹ := by
        intro μ
        have hrec : ∀ m : ℕ,
            axisLineHolonomy μ x (gaugeTransform γ U) m =
              γ x * axisLineHolonomy μ x U m *
                (γ (Function.update x μ (x μ + (m : ZMod (L μ)))))⁻¹ := by
          intro m
          induction m with
          | zero => simp [axisLineHolonomy]
          | succ n ih =>
              let yn : Site4D L := Function.update x μ (x μ + (n : ZMod (L μ)))
              have hshift : shiftSite yn μ =
                  Function.update x μ (x μ + ((n + 1 : ℕ) : ZMod (L μ))) := by
                dsimp only [yn, shiftSite]
                rw [Function.update_self, Function.update_idem]
                refine congrArg (Function.update x μ) ?_
                push_cast; ring
              change axisLineHolonomy μ x (gaugeTransform γ U) n *
                gaugeTransform γ U (yn, μ) = _
              rw [ih]
              change (γ x * axisLineHolonomy μ x U n * (γ yn)⁻¹) *
                (γ yn * U (yn, μ) * (γ (shiftSite yn μ))⁻¹) = _
              rw [hshift]
              change _ = γ x * (axisLineHolonomy μ x U n * U (yn, μ)) *
                (γ (Function.update x μ (x μ + ((n + 1 : ℕ) : ZMod (L μ)))))⁻¹
              group
        rw [hrec (L μ)]
        have hwrap : Function.update x μ (x μ + ((L μ : ℕ) : ZMod (L μ))) = x := by
          rw [ZMod.natCast_self, add_zero, Function.update_eq_self]
        rw [hwrap]
      rw [hline_γ q.1.1, hline_γ q.1.2]
      let A := axisLineHolonomy q.1.1 x U (L q.1.1)
      let B := axisLineHolonomy q.1.2 x U (L q.1.2)
      let gx := γ x
      have hgg : (gx⁻¹).1 * gx.1 = 1 := congrArg Subtype.val (inv_mul_cancel gx)
      have hgx_u : gx.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp gx.2).1
      have hgx_inv_u : (gx⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp (gx⁻¹).2).1
      have hconj :
          (gx * A * gx⁻¹).1 * (gx * B * gx⁻¹).1 - (gx * B * gx⁻¹).1 * (gx * A * gx⁻¹).1 =
            gx.1 * (A.1 * B.1 - B.1 * A.1) * (gx⁻¹).1 := by
        change (gx.1 * A.1 * (gx⁻¹).1) * (gx.1 * B.1 * (gx⁻¹).1) -
            (gx.1 * B.1 * (gx⁻¹).1) * (gx.1 * A.1 * (gx⁻¹).1) = _
        have hAB : (gx.1 * A.1 * (gx⁻¹).1) * (gx.1 * B.1 * (gx⁻¹).1) =
            gx.1 * (A.1 * B.1) * (gx⁻¹).1 := by
          calc (gx.1 * A.1 * (gx⁻¹).1) * (gx.1 * B.1 * (gx⁻¹).1)
              = gx.1 * (A.1 * (((gx⁻¹).1 * gx.1) * B.1)) * (gx⁻¹).1 := by
                simp only [Matrix.mul_assoc]
            _ = gx.1 * (A.1 * B.1) * (gx⁻¹).1 := by
                rw [hgg, Matrix.one_mul]
        have hBA : (gx.1 * B.1 * (gx⁻¹).1) * (gx.1 * A.1 * (gx⁻¹).1) =
            gx.1 * (B.1 * A.1) * (gx⁻¹).1 := by
          calc (gx.1 * B.1 * (gx⁻¹).1) * (gx.1 * A.1 * (gx⁻¹).1)
              = gx.1 * (B.1 * (((gx⁻¹).1 * gx.1) * A.1)) * (gx⁻¹).1 := by
                simp only [Matrix.mul_assoc]
            _ = gx.1 * (B.1 * A.1) * (gx⁻¹).1 := by
                rw [hgg, Matrix.one_mul]
        rw [hAB, hBA, Matrix.mul_sub, Matrix.sub_mul]
      rw [hconj, frobNormSq_mul_unitary_right _ hgx_inv_u, frobNormSq_unitary_mul_left hgx_u]
  · intro W
    refine ⟨?_, ?_⟩
    · unfold toronQuotientDefect
      have hcg : combGaugeFix (toronFlatConfig (L := L) W) = toronFlatConfig W :=
        (toronFlatConfig_combGauge_and_flatness_iff hL W).1.2.2
      have htp : combToronProjection (toronFlatConfig (L := L) W) = toronFlatConfig W := by
        unfold combToronProjection
        rw [hmod.2.2.1 W]
      rw [hcg, htp]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [sub_self]
      simp [frobNormSq]
    · unfold allSliceToronCommutatorEnergy
      have hsite_card : (Fintype.card (Site4D L) : ℝ) = ∏ α : Fin 4, (L α : ℝ) := by
        simp [Fintype.card_pi, ZMod.card]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hhol : ∀ x : Site4D L,
          axisLineHolonomy q.1.1 x (toronFlatConfig W) (L q.1.1) = W q.1.1 ∧
          axisLineHolonomy q.1.2 x (toronFlatConfig W) (L q.1.2) = W q.1.2 :=
        fun x => ⟨axisLineHolonomy_toronFlatConfig_full_s3 W q.1.1 x,
          axisLineHolonomy_toronFlatConfig_full_s3 W q.1.2 x⟩
      have hsum_const :
          (∑ x : Site4D L,
            frobNormSq
              ((axisLineHolonomy q.1.1 x (toronFlatConfig W) (L q.1.1)).1 *
                  (axisLineHolonomy q.1.2 x (toronFlatConfig W) (L q.1.2)).1 -
                (axisLineHolonomy q.1.2 x (toronFlatConfig W) (L q.1.2)).1 *
                  (axisLineHolonomy q.1.1 x (toronFlatConfig W) (L q.1.1)).1)) =
          (∏ α : Fin 4, (L α : ℝ)) *
            frobNormSq ((W q.1.1).1 * (W q.1.2).1 - (W q.1.2).1 * (W q.1.1).1) := by
        have hcongr :
            (∑ x : Site4D L,
              frobNormSq
                ((axisLineHolonomy q.1.1 x (toronFlatConfig W) (L q.1.1)).1 *
                    (axisLineHolonomy q.1.2 x (toronFlatConfig W) (L q.1.2)).1 -
                  (axisLineHolonomy q.1.2 x (toronFlatConfig W) (L q.1.2)).1 *
                    (axisLineHolonomy q.1.1 x (toronFlatConfig W) (L q.1.1)).1)) =
            ∑ _x : Site4D L,
              frobNormSq ((W q.1.1).1 * (W q.1.2).1 - (W q.1.2).1 * (W q.1.1).1) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [(hhol x).1, (hhol x).2]
        rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsite_card]
      rw [hsum_const]
      ring
  · intro hN1 β hβ U
    rw [wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β U]
    exact mul_le_mul_of_nonneg_left
      (allSliceToronCommutatorEnergy_le_sum_plaquettes_s3 U)
      (div_nonneg hβ (by positivity))
  · intro hN1 β hβ U
    have hcard_le_Smax : ∀ e : Link4D L, (toronModuliSheetPlaquettes e).card ≤ Smax := by
      intro e
      have hb := (hmod.2.2.2.1 U e).1
      have hx0 : (e.1 0).val ≤ L 0 := le_of_lt (e.1 0).val_lt
      have hx1 : (e.1 1).val ≤ L 1 := le_of_lt (e.1 1).val_lt
      have hx2 : (e.1 2).val ≤ L 2 := le_of_lt (e.1 2).val_lt
      have hx3 : (e.1 3).val ≤ L 3 := le_of_lt (e.1 3).val_lt
      have hLe : L e.2 ≤ L 0 + L 1 + L 2 + L 3 := by
        have hcases : ∀ ξ : Fin 4, ξ = 0 ∨ ξ = 1 ∨ ξ = 2 ∨ ξ = 3 := fun ξ => by
          fin_cases ξ <;> simp
        rcases hcases e.2 with h | h | h | h <;> rw [h] <;> omega
      dsimp only [Smax]
      split_ifs at hb
      · calc (toronModuliSheetPlaquettes e).card
            ≤ ((e.1 1).val + (e.1 2).val + (e.1 3).val) +
                ((e.1 0).val + (e.1 1).val + (e.1 2).val) * L e.2 := hb
          _ ≤ (L 1 + L 2 + L 3) + (L 0 + L 1 + L 2) * (L 0 + L 1 + L 2 + L 3) :=
              Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) hLe)
      · omega
    have hpt_le : ∀ e : Link4D L,
        frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) ≤
          (Smax : ℝ) * ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
      intro e
      calc frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1)
          ≤ ((toronModuliSheetPlaquettes e).card : ℝ) *
              ∑ p ∈ toronModuliSheetPlaquettes e, frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
            (hmod.2.2.2.1 U e).2
        _ ≤ (Smax : ℝ) * ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
            refine mul_le_mul (by exact_mod_cast hcard_le_Smax e) ?_
              (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) (Nat.cast_nonneg _)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => frobNormSq_nonneg _
    have hSmax_ge1 : (1 : ℝ) ≤ (Smax : ℝ) := by
      have h1 : 1 ≤ Smax := by
        have hL1 := hL 1
        dsimp only [Smax]; omega
      exact_mod_cast h1
    have hlink_card : (Fintype.card (Link4D L) : ℝ) = ((4 * ∏ α : Fin 4, L α : ℕ) : ℝ) := by
      have hc : Fintype.card (Link4D L) = 4 * ∏ α : Fin 4, L α := by
        simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin]
        ring
      exact_mod_cast hc
    have hsum_plaq_eq :
        (∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
          ((2 * (N : ℝ)) / β) * wilsonAction β U := by
      rw [wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β U]
      have hβ_ne : β ≠ 0 := ne_of_gt hβ
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hβ_ne, hN_ne]
    have htoron_coercive :
        toronQuotientDefect U ≤
          (((4 * ∏ α : Fin 4, L α) * Smax ^ 2 : ℕ) : ℝ) * ((2 * (N : ℝ)) / β) *
            wilsonAction β U := by
      have h1 :
          toronQuotientDefect U ≤
            ((4 * ∏ α : Fin 4, L α : ℕ) : ℝ) * (Smax : ℝ) *
              ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
        unfold toronQuotientDefect
        calc (∑ e : Link4D L, frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1))
            ≤ ∑ _e : Link4D L,
                ((Smax : ℝ) * ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) :=
              Finset.sum_le_sum fun e _ => hpt_le e
          _ = ((4 * ∏ α : Fin 4, L α : ℕ) : ℝ) * (Smax : ℝ) *
                ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hlink_card]
              ring
      have hS_sq : (Smax : ℝ) ≤ ((Smax ^ 2 : ℕ) : ℝ) := by
        push_cast
        nlinarith only [hSmax_ge1]
      have hsum_nn : 0 ≤ ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
        Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _
      calc toronQuotientDefect U
          ≤ ((4 * ∏ α : Fin 4, L α : ℕ) : ℝ) * (Smax : ℝ) *
              ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := h1
        _ ≤ ((4 * ∏ α : Fin 4, L α : ℕ) : ℝ) * ((Smax ^ 2 : ℕ) : ℝ) *
              ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hS_sq (Nat.cast_nonneg _)) hsum_nn
        _ = (((4 * ∏ α : Fin 4, L α) * Smax ^ 2 : ℕ) : ℝ) * ((2 * (N : ℝ)) / β) *
              wilsonAction β U := by
            rw [hsum_plaq_eq]
            push_cast
            ring
    have hiff_act :
        toronQuotientDefect U + allSliceToronCommutatorEnergy U = 0 ↔ wilsonAction β U = 0 := by
      constructor
      · intro hzero
        have hq_nn : 0 ≤ toronQuotientDefect U :=
          Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _
        have hc_nn : 0 ≤ allSliceToronCommutatorEnergy U :=
          Finset.sum_nonneg fun _ _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _)
        have hq0 : toronQuotientDefect U = 0 := by linarith only [hzero, hq_nn, hc_nn]
        have hc0 : allSliceToronCommutatorEnergy U = 0 := by linarith only [hzero, hq_nn, hc_nn]
        have hcg_eq : combGaugeFix U = combToronProjection U := by
          funext e
          have he_le : frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) ≤ 0 := by
            rw [← hq0]
            unfold toronQuotientDefect
            exact Finset.single_le_sum
              (f := fun e' => frobNormSq ((combGaugeFix U e').1 - (combToronProjection U e').1))
              (fun _ _ => frobNormSq_nonneg _) (Finset.mem_univ e)
          have he0 : frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) = 0 :=
            le_antisymm he_le (frobNormSq_nonneg _)
          apply Subtype.ext; ext i j
          have hij_le : ‖((combGaugeFix U e).1 - (combToronProjection U e).1) i j‖ ^ 2 ≤
              frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) := by
            unfold frobNormSq
            exact le_trans
              (Finset.single_le_sum
                (f := fun b => ‖((combGaugeFix U e).1 - (combToronProjection U e).1) i b‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
              (Finset.single_le_sum
                (f := fun a => ∑ b : Fin N,
                  ‖((combGaugeFix U e).1 - (combToronProjection U e).1) a b‖ ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          rw [he0] at hij_le
          have hn0 : ‖((combGaugeFix U e).1 - (combToronProjection U e).1) i j‖ = 0 := by
            nlinarith [norm_nonneg (((combGaugeFix U e).1 - (combToronProjection U e).1) i j)]
          exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
        have hcomm : ∀ μ ν : Fin 4, μ < ν →
            combToronModes U μ * combToronModes U ν =
              combToronModes U ν * combToronModes U μ := by
          intro μ ν hμν
          let q0 : { q : Fin 4 × Fin 4 // q.1 < q.2 } := ⟨(μ, ν), hμν⟩
          have hq0_le :
              (1 / (((L μ : ℝ) * (L ν : ℝ)) ^ 2)) *
                (∑ x : Site4D L,
                  frobNormSq
                    ((axisLineHolonomy μ x U (L μ)).1 * (axisLineHolonomy ν x U (L ν)).1 -
                      (axisLineHolonomy ν x U (L ν)).1 * (axisLineHolonomy μ x U (L μ)).1)) ≤ 0 := by
            rw [← hc0]
            unfold allSliceToronCommutatorEnergy
            exact Finset.single_le_sum
              (f := fun q : { q : Fin 4 × Fin 4 // q.1 < q.2 } =>
                (1 / (((L q.1.1 : ℝ) * (L q.1.2 : ℝ)) ^ 2)) *
                  ∑ x : Site4D L,
                    frobNormSq
                      ((axisLineHolonomy q.1.1 x U (L q.1.1)).1 *
                          (axisLineHolonomy q.1.2 x U (L q.1.2)).1 -
                        (axisLineHolonomy q.1.2 x U (L q.1.2)).1 *
                          (axisLineHolonomy q.1.1 x U (L q.1.1)).1))
              (fun _ _ => mul_nonneg (by positivity)
                (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _))
              (Finset.mem_univ q0)
          have hLμ_pos : (0 : ℝ) < (L μ : ℝ) := Nat.cast_pos.mpr (by have := hL μ; omega)
          have hLν_pos : (0 : ℝ) < (L ν : ℝ) := Nat.cast_pos.mpr (by have := hL ν; omega)
          have hfac_pos : (0 : ℝ) < 1 / (((L μ : ℝ) * (L ν : ℝ)) ^ 2) := by positivity
          have hsum_x_le :
              (∑ x : Site4D L,
                frobNormSq
                  ((axisLineHolonomy μ x U (L μ)).1 * (axisLineHolonomy ν x U (L ν)).1 -
                    (axisLineHolonomy ν x U (L ν)).1 * (axisLineHolonomy μ x U (L μ)).1)) ≤ 0 :=
            nonpos_of_mul_nonpos_right hq0_le hfac_pos
          have h0_le :
              frobNormSq
                ((axisLineHolonomy μ (0 : Site4D L) U (L μ)).1 *
                    (axisLineHolonomy ν (0 : Site4D L) U (L ν)).1 -
                  (axisLineHolonomy ν (0 : Site4D L) U (L ν)).1 *
                    (axisLineHolonomy μ (0 : Site4D L) U (L μ)).1) ≤ 0 :=
            le_trans
              (Finset.single_le_sum
                (f := fun x : Site4D L =>
                  frobNormSq
                    ((axisLineHolonomy μ x U (L μ)).1 * (axisLineHolonomy ν x U (L ν)).1 -
                      (axisLineHolonomy ν x U (L ν)).1 * (axisLineHolonomy μ x U (L μ)).1))
                (fun _ _ => frobNormSq_nonneg _) (Finset.mem_univ (0 : Site4D L)))
              hsum_x_le
          rw [← (hmod.2.1 U).1 μ, ← (hmod.2.1 U).1 ν] at h0_le
          have hf0 :
              frobNormSq
                ((combToronModes U μ).1 * (combToronModes U ν).1 -
                  (combToronModes U ν).1 * (combToronModes U μ).1) = 0 :=
            le_antisymm h0_le (frobNormSq_nonneg _)
          apply Subtype.ext; ext i j
          have hij_le :
              ‖((combToronModes U μ).1 * (combToronModes U ν).1 -
                (combToronModes U ν).1 * (combToronModes U μ).1) i j‖ ^ 2 ≤
              frobNormSq
                ((combToronModes U μ).1 * (combToronModes U ν).1 -
                  (combToronModes U ν).1 * (combToronModes U μ).1) := by
            unfold frobNormSq
            exact le_trans
              (Finset.single_le_sum
                (f := fun b =>
                  ‖((combToronModes U μ).1 * (combToronModes U ν).1 -
                    (combToronModes U ν).1 * (combToronModes U μ).1) i b‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
              (Finset.single_le_sum
                (f := fun a => ∑ b : Fin N,
                  ‖((combToronModes U μ).1 * (combToronModes U ν).1 -
                    (combToronModes U ν).1 * (combToronModes U μ).1) a b‖ ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          rw [hf0] at hij_le
          have hn0 :
              ‖((combToronModes U μ).1 * (combToronModes U ν).1 -
                (combToronModes U ν).1 * (combToronModes U μ).1) i j‖ = 0 := by
            nlinarith [norm_nonneg (((combToronModes U μ).1 * (combToronModes U ν).1 -
              (combToronModes U ν).1 * (combToronModes U μ).1) i j)]
          exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
        exact (hmod.2.2.2.2 hN1 hβ U).mpr ⟨hcg_eq, hcomm⟩
      · intro hact0
        have hq_le := htoron_coercive
        rw [hact0, mul_zero] at hq_le
        have hq0 : toronQuotientDefect U = 0 :=
          le_antisymm hq_le (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _)
        have hc_le :
            allSliceToronCommutatorEnergy U ≤
              ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
          allSliceToronCommutatorEnergy_le_sum_plaquettes_s3 U
        rw [hsum_plaq_eq, hact0, mul_zero] at hc_le
        have hc0 : allSliceToronCommutatorEnergy U = 0 :=
          le_antisymm hc_le
            (Finset.sum_nonneg fun _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _))
        rw [hq0, hc0, add_zero]
    exact ⟨htoron_coercive, hiff_act, hiff_act.trans (hmod.2.2.2.2 hN1 hβ U)⟩

private theorem continuous_combGaugeFix_apply_s3 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (e : Link4D L) :
    Continuous (fun U : GaugeConfig N L => combGaugeFix U e) := by
  have hcont_line : ∀ (ν : Fin 4) (y : Site4D L) (k : ℕ),
      Continuous (fun U : GaugeConfig N L => axisLineHolonomy ν y U k) := by
    intro ν y k
    induction k with
    | zero => exact continuous_const
    | succ m ih => exact ih.mul (continuous_apply _)
  have hcont_map : ∀ x : Site4D L, Continuous (fun U : GaugeConfig N L => combGaugeMap U x) := by
    intro x
    unfold combGaugeMap
    exact (((hcont_line 0 0 (x 0).val).mul (hcont_line 1 _ (x 1).val)).mul
      (hcont_line 2 _ (x 2).val)).mul (hcont_line 3 _ (x 3).val)
  unfold combGaugeFix gaugeTransform
  exact ((hcont_map e.1).mul (continuous_apply e)).mul (hcont_map (shiftSite e.1 e.2)).inv

private theorem continuous_toronQuotientDefect_s3 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] :
    Continuous (toronQuotientDefect (N := N) (L := L)) := by
  have hsub_cont : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
  unfold toronQuotientDefect
  refine continuous_finsetSum _ fun e _ => ?_
  have hproj_e : Continuous (fun U : GaugeConfig N L => combToronProjection U e) := by
    unfold combToronProjection toronFlatConfig combToronModes
    by_cases hw : (e.1 e.2).val + 1 = L e.2
    · simp only [hw, ↓reduceIte]
      exact continuous_combGaugeFix_apply_s3 (toronRootLink e.2)
    · simp only [hw, ↓reduceIte]
      exact continuous_const
  unfold frobNormSq
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hij : Continuous (fun U : GaugeConfig N L =>
      ((combGaugeFix U e).1 - (combToronProjection U e).1) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp
      ((hsub_cont.comp (continuous_combGaugeFix_apply_s3 e)).sub (hsub_cont.comp hproj_e)))
  exact (hij.norm).pow 2

/-- **Weak-Coupling Global Periodic-Torus Moduli Localization and Multi-Step `k`-Fold `SU(N)` RG
Wilson Action Expectation Stability**:
On every even 4D periodic torus (`2 ≤ N`, `L_α = 2 M_α`, `2 ≤ M_α`, `1 ≤ β`,
`ln β ≤ L_1, L_2, L_3`), letting
`S_max(L) = (L_1 + L_2 + L_3) + (L_0 + L_1 + L_2)(L_0 + L_1 + L_2 + L_3)`:
1. **Global `O_N(1 / β)` All-Slice Commutator & Toron-Quotient Expectation Localization**:
   - `0 ≤ 𝔼_β[allSliceToronCommutatorEnergy] ≤ (12 (∏_α L_α) N stage1CancelRate N) / β`;
   - `0 ≤ 𝔼_β[toronQuotientDefect] ≤ (48 (∏_α L_α)² S_max(L)² N stage1CancelRate N) / β`.
2. **Multi-Step `k`-Fold `SU(N)` RG Coarse Wilson Action Expectation Bound**: For every RG step
   count `k ∈ ℕ`,
   `0 ≤ 𝔼_β[wilsonAction β (rgIteratedGaugeConfig k ·)] ≤
      (5 + 30240 N)^k · (6 (∏_α L_α) stage1CancelRate N)`
   (so the coarse per-plaquette energy density `𝔼_β[1 - Re Tr(U^{(k)}_p) / N]` averaged over
   `Plaquette4D L` scales as `O_N((5 + 30240 N)^k / β) → 0` as `β → ∞` at every fixed RG step `k`). -/
theorem weakCoupling_global_toronQuotient_and_rgIterated_action_localization
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M : Fin 4 → ℕ} {β : ℝ}
    (hN : 2 ≤ N)
    (heven : ∀ α : Fin 4, L α = 2 * M α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) :
    let Smax : ℕ := (L 1 + L 2 + L 3) + (L 0 + L 1 + L 2) * (L 0 + L 1 + L 2 + L 3)
    0 ≤ wilsonExpectation N L β allSliceToronCommutatorEnergy ∧
    wilsonExpectation N L β allSliceToronCommutatorEnergy ≤
      (12 * (∏ α : Fin 4, (L α : ℝ)) * (N : ℝ) * stage1CancelRate N) / β ∧
    0 ≤ wilsonExpectation N L β toronQuotientDefect ∧
    wilsonExpectation N L β toronQuotientDefect ≤
      (48 * (∏ α : Fin 4, (L α : ℝ)) ^ 2 * ((Smax : ℕ) : ℝ) ^ 2 *
        (N : ℝ) * stage1CancelRate N) / β ∧
    (∀ k : ℕ,
      0 ≤ wilsonExpectation N L β (fun U => wilsonAction β (rgIteratedGaugeConfig k U)) ∧
      wilsonExpectation N L β (fun U => wilsonAction β (rgIteratedGaugeConfig k U)) ≤
        (5 + 30240 * (N : ℝ)) ^ k *
          (6 * (∏ α : Fin 4, (L α : ℝ)) * stage1CancelRate N)) := by
  intro Smax
  have hN1 : 1 ≤ N := by omega
  have hL2 : ∀ α : Fin 4, 2 ≤ L α := fun α => by have := heven α; have := hM2 α; omega
  have hβ_pos : 0 < β := by linarith only [hβ]
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := L) β) := continuous_boltzmannWeight β
  have hbw_int : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
    hbw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub_cont : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
  have hplaq_card : (Fintype.card (Plaquette4D L) : ℝ) = 6 * ∏ α : Fin 4, (L α : ℝ) := by
    have h6 : Fintype.card { q : Fin 4 × Fin 4 // q.1 < q.2 } = 6 := by decide
    have hequiv : Plaquette4D L ≃ Site4D L × { q : Fin 4 × Fin 4 // q.1 < q.2 } :=
      { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
        invFun := fun sq => ⟨(sq.1, sq.2.1), sq.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hc : Fintype.card (Plaquette4D L) = 6 * ∏ α : Fin 4, L α := by
      rw [Fintype.card_congr hequiv, Fintype.card_prod, h6, Fintype.card_pi]
      simp only [ZMod.card]
      ring
    rw [hc]
    push_cast
    ring
  have hact_int : Integrable (fun U => wilsonAction β U * boltzmannWeight β U) (configHaar N L) :=
    ((continuous_wilsonAction β).mul hbw_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hplaq_frob_cont : ∀ p : Plaquette4D L,
      Continuous (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
    intro p
    unfold frobNormSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hij : Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1 - 1) i j) := by
      have heq : (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1 - 1) i j) =
          fun U => (plaquetteHolonomy U p).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j := rfl
      rw [heq]
      exact (((continuous_apply j).comp
        ((continuous_apply i).comp (hsub_cont.comp (continuous_plaquetteHolonomy p)))).sub
        continuous_const)
    exact (hij.norm).pow 2
  have hsum_frob_exp :
      wilsonExpectation N L β
        (fun U => ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) ≤
      (12 * (∏ α : Fin 4, (L α : ℝ)) * (N : ℝ) * stage1CancelRate N) / β := by
    have hlin :
        wilsonExpectation N L β
          (fun U => ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
        ∑ p : Plaquette4D L,
          wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
      unfold wilsonExpectation
      have hfn :
          (fun U : GaugeConfig N L =>
            (∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) *
              boltzmannWeight β U) =
          fun U => ∑ p : Plaquette4D L,
            frobNormSq ((plaquetteHolonomy U p).1 - 1) * boltzmannWeight β U := by
        funext U; exact Finset.sum_mul _ _ _
      rw [hfn,
        integral_finsetSum (μ := configHaar N L) Finset.univ
          (f := fun p (U : GaugeConfig N L) =>
            frobNormSq ((plaquetteHolonomy U p).1 - 1) * boltzmannWeight β U)
          (fun p _ => ((hplaq_frob_cont p).mul hbw_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)),
        Finset.sum_div]
    rw [hlin]
    calc (∑ p : Plaquette4D L,
            wilsonExpectation N L β (fun U => frobNormSq ((plaquetteHolonomy U p).1 - 1)))
        ≤ ∑ _p : Plaquette4D L, ((2 * (N : ℝ) * stage1CancelRate N) / β) :=
          Finset.sum_le_sum fun p _ =>
            plaqFrobNormSq_wilsonExpectation_le_s2 hN heven hM2 hβ hlogLs p
      _ = (Fintype.card (Plaquette4D L) : ℝ) * ((2 * (N : ℝ) * stage1CancelRate N) / β) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (12 * (∏ α : Fin 4, (L α : ℝ)) * (N : ℝ) * stage1CancelRate N) / β := by
          rw [hplaq_card]
          ring
  have hact_exp_le :
      wilsonExpectation N L β (wilsonAction β) ≤
        6 * (∏ α : Fin 4, (L α : ℝ)) * stage1CancelRate N := by
    have hpt :
        wilsonAction (N := N) (L := L) β =
          fun U => (β / (2 * (N : ℝ))) *
            ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
      funext (wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β)
    rw [hpt, wilsonExpectation_const_mul]
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (β / (2 * (N : ℝ))) *
          wilsonExpectation N L β
            (fun U => ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1))
        ≤ (β / (2 * (N : ℝ))) *
            ((12 * (∏ α : Fin 4, (L α : ℝ)) * (N : ℝ) * stage1CancelRate N) / β) :=
          mul_le_mul_of_nonneg_left hsum_frob_exp (div_nonneg (le_of_lt hβ_pos) (by positivity))
      _ = 6 * (∏ α : Fin 4, (L α : ℝ)) * stage1CancelRate N := by
          field_simp [hβ_ne, hN_ne]
          ring
  have hglob := global_toronQuotient_and_allSlice_luscher_action_coercivity (N := N) hL2
  have hallSlice_cont : Continuous (allSliceToronCommutatorEnergy (N := N) (L := L)) := by
    have hline_cont : ∀ (μ : Fin 4) (x : Site4D L) (m : ℕ),
        Continuous (fun U : GaugeConfig N L => axisLineHolonomy μ x U m) := by
      intro μ x m
      induction m with
      | zero => exact continuous_const
      | succ n ih => exact ih.mul (continuous_apply _)
    unfold allSliceToronCommutatorEnergy
    refine continuous_finsetSum _ fun q _ => continuous_const.mul
      (continuous_finsetSum _ fun x _ => ?_)
    unfold frobNormSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hmat :
        Continuous (fun U : GaugeConfig N L =>
          ((axisLineHolonomy q.1.1 x U (L q.1.1)).1 *
              (axisLineHolonomy q.1.2 x U (L q.1.2)).1 -
            (axisLineHolonomy q.1.2 x U (L q.1.2)).1 *
              (axisLineHolonomy q.1.1 x U (L q.1.1)).1) i j) := by
      have hcA := hsub_cont.comp (hline_cont q.1.1 x (L q.1.1))
      have hcB := hsub_cont.comp (hline_cont q.1.2 x (L q.1.2))
      exact (continuous_apply j).comp ((continuous_apply i).comp
        ((hcA.matrix_mul hcB).sub (hcB.matrix_mul hcA)))
    exact (hmat.norm).pow 2
  have htoronQ_cont : Continuous (toronQuotientDefect (N := N) (L := L)) :=
    continuous_toronQuotientDefect_s3
  have hallSlice_nn : 0 ≤ wilsonExpectation N L β allSliceToronCommutatorEnergy := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (hglob.1 U).2.1 (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt hZ_pos)
  have hallSlice_exp_le :
      wilsonExpectation N L β allSliceToronCommutatorEnergy ≤
        (12 * (∏ α : Fin 4, (L α : ℝ)) * (N : ℝ) * stage1CancelRate N) / β := by
    have hsum_cont :
        Continuous (fun U : GaugeConfig N L =>
          ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) :=
      continuous_finsetSum _ fun p _ => hplaq_frob_cont p
    have hi1 : Integrable (fun U => allSliceToronCommutatorEnergy U * boltzmannWeight β U)
        (configHaar N L) :=
      (hallSlice_cont.mul hbw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable
        (fun U => (∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) *
          boltzmannWeight β U)
        (configHaar N L) :=
      (hsum_cont.mul hbw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmono :
        wilsonExpectation N L β allSliceToronCommutatorEnergy ≤
          wilsonExpectation N L β
            (fun U => ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono hi1 hi2 fun U =>
        mul_le_mul_of_nonneg_right
          (allSliceToronCommutatorEnergy_le_sum_plaquettes_s3 U)
          (le_of_lt (boltzmannWeight_pos β U))
    exact le_trans hmono hsum_frob_exp
  have htoronQ_nn : 0 ≤ wilsonExpectation N L β toronQuotientDefect := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (hglob.1 U).1 (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt hZ_pos)
  have htoronQ_exp_le :
      wilsonExpectation N L β toronQuotientDefect ≤
        (48 * (∏ α : Fin 4, (L α : ℝ)) ^ 2 * ((Smax : ℕ) : ℝ) ^ 2 *
          (N : ℝ) * stage1CancelRate N) / β := by
    let C_tor : ℝ := (((4 * ∏ α : Fin 4, L α) * Smax ^ 2 : ℕ) : ℝ) * ((2 * (N : ℝ)) / β)
    have hC_nn : 0 ≤ C_tor := mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (by positivity) (le_of_lt hβ_pos))
    have hi1 : Integrable (fun U : GaugeConfig N L => toronQuotientDefect U * boltzmannWeight β U)
        (configHaar N L) :=
      (htoronQ_cont.mul hbw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable
        (fun U : GaugeConfig N L => (C_tor * wilsonAction β U) * boltzmannWeight β U)
        (configHaar N L) := by
      have hfn : (fun U : GaugeConfig N L => (C_tor * wilsonAction β U) * boltzmannWeight β U) =
          fun U => C_tor * (wilsonAction β U * boltzmannWeight β U) := by
        funext U; ring
      rw [hfn]
      exact hact_int.const_mul C_tor
    have hmono :
        wilsonExpectation N L β toronQuotientDefect ≤
          C_tor * wilsonExpectation N L β (wilsonAction β) := by
      have hm0 :
          wilsonExpectation N L β toronQuotientDefect ≤
            wilsonExpectation N L β (fun U => C_tor * wilsonAction β U) := by
        unfold wilsonExpectation
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        exact integral_mono hi1 hi2 fun U =>
          mul_le_mul_of_nonneg_right ((hglob.2.2.2 hN1 hβ_pos U).1)
            (le_of_lt (boltzmannWeight_pos β U))
      have hcm1 : wilsonExpectation N L β (fun U => C_tor * wilsonAction β U) =
          C_tor * wilsonExpectation N L β (wilsonAction β) := by
        unfold wilsonExpectation
        simp_rw [mul_assoc]
        rw [integral_const_mul, mul_div_assoc]
      rwa [hcm1] at hm0
    calc wilsonExpectation N L β toronQuotientDefect
        ≤ C_tor * wilsonExpectation N L β (wilsonAction β) := hmono
      _ ≤ C_tor * (6 * (∏ α : Fin 4, (L α : ℝ)) * stage1CancelRate N) :=
          mul_le_mul_of_nonneg_left hact_exp_le hC_nn
      _ = (48 * (∏ α : Fin 4, (L α : ℝ)) ^ 2 * ((Smax : ℕ) : ℝ) ^ 2 *
            (N : ℝ) * stage1CancelRate N) / β := by
          dsimp only [C_tor]
          push_cast
          have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
          field_simp [hβ_ne]
          ring
  refine ⟨hallSlice_nn, hallSlice_exp_le, htoronQ_nn, htoronQ_exp_le, fun k => ?_⟩
  let act_k : GaugeConfig N L → ℝ := fun U => wilsonAction β (rgIteratedGaugeConfig k U)
  have hact_k_nn_pt : ∀ U : GaugeConfig N L, 0 ≤ act_k U := fun U =>
    mul_nonneg (le_of_lt hβ_pos)
      (Finset.sum_nonneg fun p _ => plaquetteDefect_nonneg hN1 (rgIteratedGaugeConfig k U) p)
  have hact_k_meas : Measurable act_k :=
    (continuous_wilsonAction (N := N) (L := L) β).measurable.comp
      (measurable_rgIteratedGaugeConfig k)
  let Ck : ℝ := (5 + 30240 * (N : ℝ)) ^ k
  have hpt_k : ∀ U : GaugeConfig N L, act_k U ≤ Ck * wilsonAction β U :=
    ((rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability (N := N) (L := L)).2.2.2
      hN1 hL2).2 (le_of_lt hβ_pos) k
  have hCk_int : Integrable
      (fun U : GaugeConfig N L => (Ck * wilsonAction β U) * boltzmannWeight β U)
      (configHaar N L) := by
    have hfn :
        (fun U : GaugeConfig N L => (Ck * wilsonAction β U) * boltzmannWeight β U) =
          fun U => Ck * (wilsonAction β U * boltzmannWeight β U) := by
      funext U; ring
    rw [hfn]
    exact hact_int.const_mul Ck
  have hact_k_int : Integrable (fun U => act_k U * boltzmannWeight β U) (configHaar N L) := by
    refine hCk_int.mono' (hact_k_meas.mul hbw_cont.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ?_)
    have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
    rw [Real.norm_of_nonneg (mul_nonneg (hact_k_nn_pt U) hbw_nn)]
    exact mul_le_mul_of_nonneg_right (hpt_k U) hbw_nn
  have hnn_k : 0 ≤ wilsonExpectation N L β act_k := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (hact_k_nn_pt U) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt hZ_pos)
  have hle_k :
      wilsonExpectation N L β act_k ≤
        Ck * (6 * (∏ α : Fin 4, (L α : ℝ)) * stage1CancelRate N) := by
    have hmono :
        wilsonExpectation N L β act_k ≤
          Ck * wilsonExpectation N L β (wilsonAction β) := by
      have hm0 :
          wilsonExpectation N L β act_k ≤
            wilsonExpectation N L β (fun U => Ck * wilsonAction β U) := by
        unfold wilsonExpectation
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        exact integral_mono hact_k_int hCk_int fun U =>
          mul_le_mul_of_nonneg_right (hpt_k U) (le_of_lt (boltzmannWeight_pos β U))
      have hcm2 : wilsonExpectation N L β (fun U => Ck * wilsonAction β U) =
          Ck * wilsonExpectation N L β (wilsonAction β) := by
        unfold wilsonExpectation
        simp_rw [mul_assoc]
        rw [integral_const_mul, mul_div_assoc]
      rwa [hcm2] at hm0
    exact le_trans hmono (mul_le_mul_of_nonneg_left hact_exp_le (by positivity))
  exact ⟨hnn_k, hle_k⟩

end TruthMines.YangMills4DMassGap
