import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TruthMines.ReverseBrunnMinkowski.DampedLinkingKernel

/-!
# Spectral Square-Root Ellipsoids and the M-Ellipsoid Reduction for Reverse Brunn–Minkowski

This module constructs positive-definite spectral square-root ellipsoids on `Fin n → ℝ`,
proves finite maximal Ruzsa packing existence without Zorn's lemma, and establishes the complete
two-body reduction (`reverse_brunn_minkowski_of_m_ellipsoids`) from quantitative `M`-ellipsoids
to an explicit universal constant in Milman's Reverse Brunn–Minkowski Inequality with
`|LinearMap.det u| = 1`.
-/

namespace TruthMines.ReverseBrunnMinkowski

open Set MeasureTheory Matrix
open scoped Pointwise ENNReal

section EuclideanBall

/-- The closed unit Euclidean ball `{x : Fin n → ℝ | ∑ i, (x i) ^ 2 ≤ 1}` in `Fin n → ℝ`. -/
def euclideanUnitBall (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∑ i : Fin n, (x i) ^ 2 ≤ 1}

lemma zero_mem_euclideanUnitBall (n : ℕ) : (0 : Fin n → ℝ) ∈ euclideanUnitBall n := by
  simp [euclideanUnitBall]

lemma neg_mem_euclideanUnitBall {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ euclideanUnitBall n) :
    -x ∈ euclideanUnitBall n := by
  simpa [euclideanUnitBall] using hx

lemma measurableSet_euclideanUnitBall (n : ℕ) : MeasurableSet (euclideanUnitBall n) := by
  have hcont : Continuous (fun x : Fin n → ℝ => ∑ i : Fin n, (x i) ^ 2) := by
    fun_prop
  exact isClosed_le hcont continuous_const |>.measurableSet

/-- Cauchy–Schwarz on `Fin n → ℝ` for `∑ i, x i * y i`. -/
lemma sq_sum_mul_le_sum_sq_mul_sum_sq {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, x i * y i) ^ 2 ≤ (∑ i : Fin n, (x i) ^ 2) * (∑ i : Fin n, (y i) ^ 2) := by
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

/-- The Euclidean unit ball `euclideanUnitBall n` is convex. -/
lemma convex_euclideanUnitBall (n : ℕ) : Convex ℝ (euclideanUnitBall n) := by
  intro x hx y hy a b ha hb hab
  change ∑ i : Fin n, (a * x i + b * y i) ^ 2 ≤ 1
  have hcs := sq_sum_mul_le_sum_sq_mul_sum_sq x y
  have hxy_le : |∑ i : Fin n, x i * y i| ≤ 1 := by
    have hprod : (∑ i : Fin n, (x i) ^ 2) * (∑ i : Fin n, (y i) ^ 2) ≤ 1 * 1 :=
      mul_le_mul hx hy (Finset.sum_nonneg fun i _ => sq_nonneg (y i)) zero_le_one
    have hsq : (∑ i : Fin n, x i * y i) ^ 2 ≤ 1 ^ 2 := by linarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
  have hxy : ∑ i : Fin n, x i * y i ≤ 1 := (abs_le.mp hxy_le).2
  have hexp :
      ∑ i : Fin n, (a * x i + b * y i) ^ 2 =
        a ^ 2 * (∑ i : Fin n, (x i) ^ 2) + 2 * a * b * (∑ i : Fin n, x i * y i) +
          b ^ 2 * (∑ i : Fin n, (y i) ^ 2) := by
    have hpt : ∀ i : Fin n, (a * x i + b * y i) ^ 2 =
        a ^ 2 * (x i) ^ 2 + (2 * a * b) * (x i * y i) + b ^ 2 * (y i) ^ 2 := fun i => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have h1 : a ^ 2 * (∑ i : Fin n, (x i) ^ 2) ≤ a ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hx (sq_nonneg a)
  have h2 : 2 * a * b * (∑ i : Fin n, x i * y i) ≤ 2 * a * b * 1 :=
    mul_le_mul_of_nonneg_left hxy (by positivity)
  have h3 : b ^ 2 * (∑ i : Fin n, (y i) ^ 2) ≤ b ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left hy (sq_nonneg b)
  have hab2 : (a + b) ^ 2 = 1 := by rw [hab]; ring
  linarith

/-- Positive and finite volume of `euclideanUnitBall n`. -/
lemma volume_euclideanUnitBall_pos_and_lt_top (n : ℕ) :
    0 < volume (euclideanUnitBall n) ∧ volume (euclideanUnitBall n) < ⊤ := by
  -- Contain the small cube `[-1 / (n + 1), 1 / (n + 1)]^n` and embed into `[-1, 1]^n`.
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := by positivity
  let smallBox : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Icc (-r) r)
  let bigBox : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Icc (-1 : ℝ) 1)
  have hsmall_sub : smallBox ⊆ euclideanUnitBall n := by
    intro x hx
    change ∑ i : Fin n, (x i) ^ 2 ≤ 1
    have hcoord : ∀ i : Fin n, (x i) ^ 2 ≤ r ^ 2 := by
      intro i
      have hi : x i ∈ Icc (-r) r := hx i trivial
      have habs : |x i| ≤ r := abs_le.mpr hi
      have hsq : |x i| ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      simpa [sq_abs] using hsq
    calc
      ∑ i : Fin n, (x i) ^ 2 ≤ ∑ _i : Fin n, r ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = (n : ℝ) * r ^ 2 := by simp
      _ ≤ ((n : ℝ) + 1) ^ 2 * r ^ 2 := by
            have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            have hle : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg r)
      _ = 1 := by
            dsimp [r]
            have hne : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hne]
  have hbig_sub : euclideanUnitBall n ⊆ bigBox := by
    intro x hx i _
    have hsingle : (x i) ^ 2 ≤ ∑ j : Fin n, (x j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hx_le : ∑ j : Fin n, (x j) ^ 2 ≤ 1 := hx
    have hsq : (x i) ^ 2 ≤ 1 ^ 2 := by linarith
    exact abs_le_of_sq_le_sq' hsq zero_le_one
  have hsmall_vol : volume smallBox = (ENNReal.ofReal (2 * r)) ^ n := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 2
    ring
  have hbig_vol : volume bigBox = (ENNReal.ofReal 2) ^ n := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  refine ⟨?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (measure_mono hsmall_sub)
    rw [hsmall_vol]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by linarith)) n
  · refine lt_of_le_of_lt (measure_mono hbig_sub) ?_
    rw [hbig_vol]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top

end EuclideanBall

section MaximalPacking

/--
**Finite Maximal Disjoint Ruzsa Packing Existence (Zorn-Free Induction)**:
Given a convex measurable set `B ⊆ (Fin n → ℝ)` and a measurable set `E ⊆ (Fin n → ℝ)` with
`0 < s`, `0 < volume (s • (B ∩ E))`, and `volume ((1 + s) • B) < ⊤`, there exists a finite set
`F : Finset (Fin n → ℝ)` contained in `B` whose translates `{a} + s • (B ∩ E)` (`a ∈ F`) are
pairwise disjoint and maximal in `B`.
-/
theorem exists_maximal_disjoint_packing
    {n : ℕ} {B E : Set (Fin n → ℝ)}
    (hB_conv : Convex ℝ B) (hB_meas : MeasurableSet B) (hE_meas : MeasurableSet E)
    {s : ℝ} (hs : 0 < s)
    (hvol_pos : 0 < volume (s • (B ∩ E)))
    (hvol_fin : volume ((1 + s) • B) < ⊤) :
    ∃ F : Finset (Fin n → ℝ),
      (∀ a ∈ F, a ∈ B) ∧
      (F : Set (Fin n → ℝ)).PairwiseDisjoint
        (fun a => ({a} : Set (Fin n → ℝ)) + s • (B ∩ E)) ∧
      (∀ x ∈ B, ∃ a ∈ F,
        (({x} : Set (Fin n → ℝ)) + s • (B ∩ E)) ∩
          (({a} : Set (Fin n → ℝ)) + s • (B ∩ E)) ≠ ∅) := by
  classical
  let U : Set (Fin n → ℝ) := s • (B ∩ E)
  let S : (Fin n → ℝ) → Set (Fin n → ℝ) := fun a => ({a} : Set (Fin n → ℝ)) + U
  have hU_fin : volume U < ⊤ := by
    -- If `B` is empty then `U = ∅`, contradicting `0 < volume U`; otherwise pick `a₀ ∈ B`.
    by_cases hBne : B.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hBne
      have hsub := translate_smul_inter_subset_one_add_smul (E := E) hB_conv hs ha₀
      have hpre : S a₀ = (fun z => -a₀ + z) ⁻¹' U := by
        ext z
        constructor
        · rintro ⟨x, hx, u, hu, rfl⟩
          rw [mem_singleton_iff] at hx
          rw [hx]; simpa using hu
        · intro hz
          exact ⟨a₀, mem_singleton a₀, -a₀ + z, hz, by abel_nf⟩
      have hvolS : volume (S a₀) = volume U := by
        rw [hpre]; exact measure_preimage_add volume (-a₀) U
      exact hvolS ▸ lt_of_le_of_lt (measure_mono hsub) hvol_fin
    · rw [not_nonempty_iff_eq_empty] at hBne
      simp [hBne] at hvol_pos
  -- Uniform finite upper bound `N` on `F.card` for any valid disjoint packing `F`.
  let N : ℕ := Nat.floor ((volume ((1 + s) • B) / volume U).toReal)
  have hcard_le : ∀ F : Finset (Fin n → ℝ),
      (∀ a ∈ F, a ∈ B) →
      (F : Set (Fin n → ℝ)).PairwiseDisjoint S →
      F.card ≤ N := by
    intro F hFB hdisj
    have hpack := convex_ruzsa_packing_volume_le hB_conv hB_meas hE_meas hs F hFB hdisj
    have hdiv : (F.card : ℝ≥0∞) ≤ volume ((1 + s) • B) / volume U :=
      ENNReal.le_div_iff_mul_le (Or.inl (ne_of_gt hvol_pos)) (Or.inl (ne_of_lt hU_fin)) |>.mpr hpack
    have hdiv_fin : volume ((1 + s) • B) / volume U ≠ ⊤ :=
      ENNReal.div_ne_top (ne_of_lt hvol_fin) (ne_of_gt hvol_pos)
    have hreal : (F.card : ℝ) ≤ (volume ((1 + s) • B) / volume U).toReal := by
      simpa using ENNReal.toReal_mono hdiv_fin hdiv
    exact Nat.le_floor hreal
  -- Fuel-based greedy extension starting from any valid packing `F` with `k ≥ N - F.card`.
  suffices hstep : ∀ (k : ℕ) (F : Finset (Fin n → ℝ)),
      (∀ a ∈ F, a ∈ B) →
      (F : Set (Fin n → ℝ)).PairwiseDisjoint S →
      N - F.card ≤ k →
      ∃ F' : Finset (Fin n → ℝ),
        (∀ a ∈ F', a ∈ B) ∧
        (F' : Set (Fin n → ℝ)).PairwiseDisjoint S ∧
        (∀ x ∈ B, ∃ a ∈ F', S x ∩ S a ≠ ∅) by
    exact hstep N ∅ (by simp) (by simp) (by simp)
  intro k
  induction k with
  | zero =>
      intro F hFB hdisj hk
      have hFC : F.card = N := le_antisymm (hcard_le F hFB hdisj) (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hk))
      refine ⟨F, hFB, hdisj, ?_⟩
      intro x hx
      by_contra! hnone
      have hx_not_mem : x ∉ F := by
        intro hxF
        have hne_U : U.Nonempty := nonempty_of_measure_ne_zero (ne_of_gt hvol_pos)
        obtain ⟨u, hu⟩ := hne_U
        have hmem : x + u ∈ S x ∩ S x := ⟨⟨x, rfl, u, hu, rfl⟩, ⟨x, rfl, u, hu, rfl⟩⟩
        exact (nonempty_iff_ne_empty.mp ⟨x + u, hmem⟩) (hnone x hxF)
      let F1 : Finset (Fin n → ℝ) := insert x F
      have hF1B : ∀ a ∈ F1, a ∈ B := by
        intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haF
        · exact hx
        · exact hFB a haF
      have hF1_disj : (F1 : Set (Fin n → ℝ)).PairwiseDisjoint S := by
        rw [Finset.coe_insert]
        refine hdisj.insert fun a haF _ => ?_
        rw [Set.disjoint_iff_inter_eq_empty]
        exact hnone a haF
      have hF1_card : F1.card ≤ N := hcard_le F1 hF1B hF1_disj
      rw [Finset.card_insert_of_notMem hx_not_mem, hFC] at hF1_card
      omega
  | succ k ih =>
      intro F hFB hdisj hk
      by_cases hmax : ∀ x ∈ B, ∃ a ∈ F, S x ∩ S a ≠ ∅
      · exact ⟨F, hFB, hdisj, hmax⟩
      · push Not at hmax
        obtain ⟨x, hxB, hnone⟩ := hmax
        have hx_not_mem : x ∉ F := by
          intro hxF
          obtain ⟨u, hu⟩ := nonempty_of_measure_ne_zero (ne_of_gt hvol_pos)
          have hmem : x + u ∈ S x ∩ S x := ⟨⟨x, rfl, u, hu, rfl⟩, ⟨x, rfl, u, hu, rfl⟩⟩
          exact (nonempty_iff_ne_empty.mp ⟨x + u, hmem⟩) (hnone x hxF)
        let F1 : Finset (Fin n → ℝ) := insert x F
        have hF1B : ∀ a ∈ F1, a ∈ B := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | haF
          · exact hxB
          · exact hFB a haF
        have hF1_disj : (F1 : Set (Fin n → ℝ)).PairwiseDisjoint S := by
          rw [Finset.coe_insert]
          refine hdisj.insert fun a haF _ => ?_
          rw [Set.disjoint_iff_inter_eq_empty]
          exact hnone a haF
        have hcard_lt : F.card < N := by
          have h1 : F1.card ≤ N := hcard_le F1 hF1B hF1_disj
          rw [Finset.card_insert_of_notMem hx_not_mem] at h1
          omega
        refine ih F1 hF1B hF1_disj ?_
        rw [Finset.card_insert_of_notMem hx_not_mem]
        omega

end MaximalPacking

section SpectralSquareRoot

/-- Spectral square root `U * diagonal (√λ) * star U` of a real positive-definite matrix `M`. -/
noncomputable def posDefSqrtMat {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)) *
    star (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

/-- Inverse spectral square root `U * diagonal ((√λ)⁻¹) * star U` of a positive-definite `M`. -/
noncomputable def posDefInvSqrtMat {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i))⁻¹) *
    star (hM.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

lemma posDefSqrtMat_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (posDefSqrtMat hM)ᵀ = posDefSqrtMat hM := by
  have hst : ∀ B : Matrix (Fin n) (Fin n) ℝ, star B = Bᵀ := fun _ => rfl
  dsimp [posDefSqrtMat]
  simp [hst, Matrix.mul_assoc]

lemma posDefInvSqrtMat_isSymm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    (posDefInvSqrtMat hM)ᵀ = posDefInvSqrtMat hM := by
  have hst : ∀ B : Matrix (Fin n) (Fin n) ℝ, star B = Bᵀ := fun _ => rfl
  dsimp [posDefInvSqrtMat]
  simp [hst, Matrix.mul_assoc]

lemma posDefSqrtMat_mul_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    posDefSqrtMat hM * posDefSqrtMat hM = M := by
  let U : Matrix (Fin n) (Fin n) ℝ := hM.1.eigenvectorUnitary
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
  have hsq : diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)) *
      diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)) =
      diagonal (hM.1.eigenvalues) := by
    rw [diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (le_of_lt (hM.eigenvalues_pos i))
  calc
    posDefSqrtMat hM * posDefSqrtMat hM
        = U * (diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)) *
            ((star U * U) * diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)))) * star U := by
              dsimp [posDefSqrtMat, U]; noncomm_ring
    _ = U * diagonal (hM.1.eigenvalues) * star U := by
          rw [hU, Matrix.one_mul, hsq]
    _ = M := by
          have hspec := hM.1.spectral_theorem
          simpa [U, Unitary.conjStarAlgAut_apply] using hspec.symm

lemma posDefSqrtMat_mul_invSqrtMat {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    posDefSqrtMat hM * posDefInvSqrtMat hM = 1 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hM.1.eigenvectorUnitary
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
  have hdiag : diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)) *
      diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i))⁻¹) = 1 := by
    rw [diagonal_mul_diagonal]
    have h1 : (fun i : Fin n => Real.sqrt (hM.1.eigenvalues i) *
        (Real.sqrt (hM.1.eigenvalues i))⁻¹) = fun _ => 1 := by
      ext i
      exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hM.eigenvalues_pos i)))
    rw [h1, diagonal_one]
  calc
    posDefSqrtMat hM * posDefInvSqrtMat hM
        = U * (diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)) *
            ((star U * U) * diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i))⁻¹))) * star U := by
              dsimp [posDefSqrtMat, posDefInvSqrtMat, U]; noncomm_ring
    _ = U * star U := by rw [hU1, Matrix.one_mul, hdiag, Matrix.mul_one]
    _ = 1 := hU2

lemma posDefInvSqrtMat_mul_sqrtMat {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    posDefInvSqrtMat hM * posDefSqrtMat hM = 1 := by
  let U : Matrix (Fin n) (Fin n) ℝ := hM.1.eigenvectorUnitary
  have hU1 : star U * U = 1 := Unitary.coe_star_mul_self hM.1.eigenvectorUnitary
  have hU2 : U * star U = 1 := Unitary.coe_mul_star_self hM.1.eigenvectorUnitary
  have hdiag : diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i))⁻¹) *
      diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)) = 1 := by
    rw [diagonal_mul_diagonal]
    have h1 : (fun i : Fin n => (Real.sqrt (hM.1.eigenvalues i))⁻¹ *
        Real.sqrt (hM.1.eigenvalues i)) = fun _ => 1 := by
      ext i
      exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hM.eigenvalues_pos i)))
    rw [h1, diagonal_one]
  calc
    posDefInvSqrtMat hM * posDefSqrtMat hM
        = U * (diagonal (fun i => (Real.sqrt (hM.1.eigenvalues i))⁻¹) *
            ((star U * U) * diagonal (fun i => Real.sqrt (hM.1.eigenvalues i)))) * star U := by
              dsimp [posDefSqrtMat, posDefInvSqrtMat, U]; noncomm_ring
    _ = U * star U := by rw [hU1, Matrix.one_mul, hdiag, Matrix.mul_one]
    _ = 1 := hU2

lemma abs_det_posDefSqrtMat {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) :
    |(posDefSqrtMat hM).det| = Real.sqrt M.det := by
  have hsq : (posDefSqrtMat hM).det ^ 2 = M.det := by
    calc
      (posDefSqrtMat hM).det ^ 2
          = (posDefSqrtMat hM).det * (posDefSqrtMat hM).det := sq _
      _ = (posDefSqrtMat hM * posDefSqrtMat hM).det := (det_mul _ _).symm
      _ = M.det := by rw [posDefSqrtMat_mul_self]
  rw [← hsq, Real.sqrt_sq_eq_abs]

end SpectralSquareRoot

section TwoBodyMEllipsoidReduction

/--
**Two-Body M-Ellipsoid Reduction for Milman's Reverse Brunn–Minkowski Inequality**:
Let `1 ≤ n`, let `B₁, B₂ ⊆ (Fin n → ℝ)` be convex measurable sets of positive finite Lebesgue
volume, and suppose `A₁, A₂ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)` are invertible linear maps
(`LinearMap.det Aᵢ ≠ 0`) with associated ellipsoids `Eᵢ = Aᵢ '' euclideanUnitBall n` satisfying,
for some `0 < α` and `0 < γ`:
- `volume Eᵢ ≤ ENNReal.ofReal (α ^ n) * volume Bᵢ`, and
- `0 < volume (Bᵢ ∩ Eᵢ)` and `volume Bᵢ ≤ ENNReal.ofReal (γ ^ n) * volume (Bᵢ ∩ Eᵢ)`.

Then there exists a volume-preserving linear transformation
`u : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)` with `|LinearMap.det u| = 1` such that
`(volume ((u '' B₁) + B₂)).toReal ^ (1 / (n : ℝ)) ≤
  8 * α * γ ^ 2 * ((volume B₁).toReal ^ (1 / (n : ℝ)) + (volume B₂).toReal ^ (1 / (n : ℝ)))`.
-/
theorem reverse_brunn_minkowski_of_m_ellipsoids
    {n : ℕ} (hn : 1 ≤ n)
    {B₁ B₂ : Set (Fin n → ℝ)}
    (hB₁_conv : Convex ℝ B₁) (hB₁_meas : MeasurableSet B₁)
    (hB₁_pos : 0 < volume B₁) (hB₁_fin : volume B₁ < ⊤)
    (hB₂_conv : Convex ℝ B₂) (hB₂_meas : MeasurableSet B₂)
    (hB₂_pos : 0 < volume B₂) (hB₂_fin : volume B₂ < ⊤)
    {A₁ A₂ : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)}
    (hA₁_det : LinearMap.det A₁ ≠ 0) (hA₂_det : LinearMap.det A₂ ≠ 0)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hE₁_vol : volume (A₁ '' euclideanUnitBall n) ≤ ENNReal.ofReal (α ^ n) * volume B₁)
    (hE₁_pos : 0 < volume (B₁ ∩ (A₁ '' euclideanUnitBall n)))
    (hE₁_int : volume B₁ ≤ ENNReal.ofReal (γ ^ n) * volume (B₁ ∩ (A₁ '' euclideanUnitBall n)))
    (hE₂_vol : volume (A₂ '' euclideanUnitBall n) ≤ ENNReal.ofReal (α ^ n) * volume B₂)
    (hE₂_pos : 0 < volume (B₂ ∩ (A₂ '' euclideanUnitBall n)))
    (hE₂_int : volume B₂ ≤ ENNReal.ofReal (γ ^ n) * volume (B₂ ∩ (A₂ '' euclideanUnitBall n))) :
    ∃ u : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ),
      |LinearMap.det u| = 1 ∧
      (volume ((u '' B₁) + B₂)).toReal ^ (1 / (n : ℝ)) ≤
        8 * α * γ ^ 2 *
          ((volume B₁).toReal ^ (1 / (n : ℝ)) + (volume B₂).toReal ^ (1 / (n : ℝ))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  -- Normalize `A₁, A₂` to determinant `±1` equivalences `T₁, T₂` and positive radii `rad₁, rad₂`.
  let rad₁ : ℝ := |LinearMap.det A₁| ^ (1 / (n : ℝ))
  let rad₂ : ℝ := |LinearMap.det A₂| ^ (1 / (n : ℝ))
  have hrad₁_pos : 0 < rad₁ := Real.rpow_pos_of_pos (abs_pos.mpr hA₁_det) _
  have hrad₂_pos : 0 < rad₂ := Real.rpow_pos_of_pos (abs_pos.mpr hA₂_det) _
  have hrad₁_pow : rad₁ ^ n = |LinearMap.det A₁| := by
    dsimp [rad₁]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hn_ne, Real.rpow_one]
  have hrad₂_pow : rad₂ ^ n = |LinearMap.det A₂| := by
    dsimp [rad₂]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hn_ne, Real.rpow_one]
  let T₁_map : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := rad₁⁻¹ • A₁
  let T₂_map : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := rad₂⁻¹ • A₂
  have hT₁_det_abs : |LinearMap.det T₁_map| = 1 := by
    dsimp [T₁_map]
    rw [LinearMap.det_smul, Module.finrank_pi, Fintype.card_fin, abs_mul, abs_pow,
      abs_of_pos (inv_pos.mpr hrad₁_pos), inv_pow, hrad₁_pow]
    exact inv_mul_cancel₀ (abs_ne_zero.mpr hA₁_det)
  have hT₂_det_abs : |LinearMap.det T₂_map| = 1 := by
    dsimp [T₂_map]
    rw [LinearMap.det_smul, Module.finrank_pi, Fintype.card_fin, abs_mul, abs_pow,
      abs_of_pos (inv_pos.mpr hrad₂_pos), inv_pow, hrad₂_pow]
    exact inv_mul_cancel₀ (abs_ne_zero.mpr hA₂_det)
  have hT₁_ne : LinearMap.det T₁_map ≠ 0 := fun h => by simp [h] at hT₁_det_abs
  have hT₂_ne : LinearMap.det T₂_map ≠ 0 := fun h => by simp [h] at hT₂_det_abs
  let e₁ : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := T₁_map.equivOfDetNeZero hT₁_ne
  let e₂ : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := T₂_map.equivOfDetNeZero hT₂_ne
  -- Define `u = e₂ ∘ e₁⁻¹` so `|det u| = 1`.
  let u : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (e₁.symm.trans e₂).toLinearMap
  have he₁_symm_det : |LinearMap.det e₁.symm.toLinearMap| = 1 := by
    have hmul : LinearMap.det (e₁.toLinearMap.comp e₁.symm.toLinearMap) = 1 := by
      have hcomp : e₁.toLinearMap.comp e₁.symm.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [hcomp, LinearMap.det_id]
    rw [LinearMap.det_comp] at hmul
    have habs : |LinearMap.det e₁.toLinearMap| * |LinearMap.det e₁.symm.toLinearMap| = 1 := by
      rw [← abs_mul, hmul, abs_one]
    have he₁_eq : e₁.toLinearMap = T₁_map := rfl
    rw [he₁_eq, hT₁_det_abs, one_mul] at habs
    exact habs
  have he₂_symm_det : |LinearMap.det e₂.symm.toLinearMap| = 1 := by
    have hmul : LinearMap.det (e₂.toLinearMap.comp e₂.symm.toLinearMap) = 1 := by
      have hcomp : e₂.toLinearMap.comp e₂.symm.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [hcomp, LinearMap.det_id]
    rw [LinearMap.det_comp] at hmul
    have habs : |LinearMap.det e₂.toLinearMap| * |LinearMap.det e₂.symm.toLinearMap| = 1 := by
      rw [← abs_mul, hmul, abs_one]
    have he₂_eq : e₂.toLinearMap = T₂_map := rfl
    rw [he₂_eq, hT₂_det_abs, one_mul] at habs
    exact habs
  have hu_det : |LinearMap.det u| = 1 := by
    have hu_eq : u = T₂_map.comp e₁.symm.toLinearMap := rfl
    rw [hu_eq, LinearMap.det_comp, abs_mul, hT₂_det_abs, he₁_symm_det, mul_one]
  refine ⟨u, hu_det, ?_⟩
  -- Pull back `B₁, B₂` via `e₁.symm, e₂.symm` to `K₁, K₂`, whose M-ellipsoids are `rad₁ • B₂ⁿ, rad₂ • B₂ⁿ`.
  let Ball : Set (Fin n → ℝ) := euclideanUnitBall n
  let K₁ : Set (Fin n → ℝ) := e₁.symm '' B₁
  let K₂ : Set (Fin n → ℝ) := e₂.symm '' B₂
  have hBall_conv : Convex ℝ Ball := convex_euclideanUnitBall n
  have hBall_meas : MeasurableSet Ball := measurableSet_euclideanUnitBall n
  have ⟨hBall_pos, hBall_fin⟩ := volume_euclideanUnitBall_pos_and_lt_top n
  -- Relate `Aᵢ '' Ball` to `eᵢ '' (λᵢ • Ball)`.
  have hA₁_img : e₁.symm '' (A₁ '' Ball) = rad₁ • Ball := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      apply e₁.injective
      change T₁_map (rad₁ • w) = e₁ (e₁.symm (A₁ w))
      rw [e₁.apply_symm_apply]
      dsimp [T₁_map]
      rw [map_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hrad₁_pos), one_smul]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨A₁ w, ⟨w, hw, rfl⟩, ?_⟩
      apply e₁.injective
      rw [e₁.apply_symm_apply]
      change A₁ w = T₁_map (rad₁ • w)
      dsimp [T₁_map]
      rw [map_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hrad₁_pos), one_smul]
  have hA₂_img : e₂.symm '' (A₂ '' Ball) = rad₂ • Ball := by
    ext z
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨w, hw, ?_⟩
      apply e₂.injective
      change T₂_map (rad₂ • w) = e₂ (e₂.symm (A₂ w))
      rw [e₂.apply_symm_apply]
      dsimp [T₂_map]
      rw [map_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hrad₂_pos), one_smul]
    · rintro ⟨w, hw, rfl⟩
      refine ⟨A₂ w, ⟨w, hw, rfl⟩, ?_⟩
      apply e₂.injective
      rw [e₂.apply_symm_apply]
      change A₂ w = T₂_map (rad₂ • w)
      dsimp [T₂_map]
      rw [map_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hrad₂_pos), one_smul]
  -- Volumes and measurability of `K₁, K₂`.
  have hK₁_vol : volume K₁ = volume B₁ := by
    change volume (e₁.symm.toLinearMap '' B₁) = volume B₁
    rw [Measure.addHaar_image_linearMap, he₁_symm_det, ENNReal.ofReal_one, one_mul]
  have hK₂_vol : volume K₂ = volume B₂ := by
    change volume (e₂.symm.toLinearMap '' B₂) = volume B₂
    rw [Measure.addHaar_image_linearMap, he₂_symm_det, ENNReal.ofReal_one, one_mul]
  have hK₁_conv : Convex ℝ K₁ := hB₁_conv.linear_image e₁.symm.toLinearMap
  have hK₂_conv : Convex ℝ K₂ := hB₂_conv.linear_image e₂.symm.toLinearMap
  have hK₁_meas : MeasurableSet K₁ := by
    have hpre : K₁ = e₁ ⁻¹' B₁ := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hz; exact ⟨e₁ z, hz, e₁.symm_apply_apply z⟩
    rw [hpre]
    exact e₁.toLinearMap.continuous_of_finiteDimensional.measurable hB₁_meas
  have hK₂_meas : MeasurableSet K₂ := by
    have hpre : K₂ = e₂ ⁻¹' B₂ := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hz; exact ⟨e₂ z, hz, e₂.symm_apply_apply z⟩
    rw [hpre]
    exact e₂.toLinearMap.continuous_of_finiteDimensional.measurable hB₂_meas
  have hK₁_int_vol : volume (K₁ ∩ (rad₁ • Ball)) = volume (B₁ ∩ (A₁ '' Ball)) := by
    have himg : e₁.symm.toLinearMap '' (B₁ ∩ (A₁ '' Ball)) = K₁ ∩ (rad₁ • Ball) := by
      rw [← hA₁_img]
      exact Set.image_inter e₁.symm.injective
    rw [← himg, Measure.addHaar_image_linearMap, he₁_symm_det, ENNReal.ofReal_one, one_mul]
  have hK₂_int_vol : volume (K₂ ∩ (rad₂ • Ball)) = volume (B₂ ∩ (A₂ '' Ball)) := by
    have himg : e₂.symm.toLinearMap '' (B₂ ∩ (A₂ '' Ball)) = K₂ ∩ (rad₂ • Ball) := by
      rw [← hA₂_img]
      exact Set.image_inter e₂.symm.injective
    rw [← himg, Measure.addHaar_image_linearMap, he₂_symm_det, ENNReal.ofReal_one, one_mul]
  -- Measurability and symmetry/convexity of `rad₁ • Ball` and `rad₂ • Ball`.
  have hE₁'_conv : Convex ℝ (rad₁ • Ball) := hBall_conv.smul rad₁
  have hE₂'_conv : Convex ℝ (rad₂ • Ball) := hBall_conv.smul rad₂
  have hE₁'_symm : ∀ z ∈ rad₁ • Ball, -z ∈ rad₁ • Ball := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨-w, neg_mem_euclideanUnitBall hw, smul_neg rad₁ w⟩
  have hE₂'_symm : ∀ z ∈ rad₂ • Ball, -z ∈ rad₂ • Ball := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨-w, neg_mem_euclideanUnitBall hw, smul_neg rad₂ w⟩
  have hE₁'_meas : MeasurableSet (rad₁ • Ball) := by
    have hpre : rad₁ • Ball = (fun z : Fin n → ℝ => rad₁⁻¹ • z) ⁻¹' Ball := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa [inv_smul_smul₀ (ne_of_gt hrad₁_pos)] using hw
      · intro hz; exact ⟨rad₁⁻¹ • z, hz, smul_inv_smul₀ (ne_of_gt hrad₁_pos) z⟩
    rw [hpre]; exact (continuous_const_smul rad₁⁻¹).measurable hBall_meas
  have hE₂'_meas : MeasurableSet (rad₂ • Ball) := by
    have hpre : rad₂ • Ball = (fun z : Fin n → ℝ => rad₂⁻¹ • z) ⁻¹' Ball := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa [inv_smul_smul₀ (ne_of_gt hrad₂_pos)] using hw
      · intro hz; exact ⟨rad₂⁻¹ • z, hz, smul_inv_smul₀ (ne_of_gt hrad₂_pos) z⟩
    rw [hpre]; exact (continuous_const_smul rad₂⁻¹).measurable hBall_meas
  -- Construct maximal finite Ruzsa packings `F₁ ⊆ K₁` and `F₂ ⊆ K₂` at `s = 1`.
  have h2K₁_fin : volume (((1 : ℝ) + 1) • K₁) < ⊤ := by
    rw [Measure.addHaar_smul_of_nonneg volume (by norm_num), hK₁_vol]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB₁_fin
  have h2K₂_fin : volume (((1 : ℝ) + 1) • K₂) < ⊤ := by
    rw [Measure.addHaar_smul_of_nonneg volume (by norm_num), hK₂_vol]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB₂_fin
  obtain ⟨F₁, hF₁K, hF₁_disj, hF₁_max⟩ :=
    exists_maximal_disjoint_packing hK₁_conv hK₁_meas hE₁'_meas zero_lt_one
      (by simpa [one_smul, hK₁_int_vol] using hE₁_pos) h2K₁_fin
  obtain ⟨F₂, hF₂K, hF₂_disj, hF₂_max⟩ :=
    exists_maximal_disjoint_packing hK₂_conv hK₂_meas hE₂'_meas zero_lt_one
      (by simpa [one_smul, hK₂_int_vol] using hE₂_pos) h2K₂_fin
  -- Cardinality bounds `(Fᵢ.card : ℝ) ≤ (2 * γ) ^ n`.
  have hF₁_card_le : (F₁.card : ENNReal) ≤ ENNReal.ofReal ((2 * γ) ^ n) := by
    have hpack := convex_ruzsa_packing_volume_le hK₁_conv hK₁_meas hE₁'_meas zero_lt_one F₁ hF₁K hF₁_disj
    rw [one_smul, Measure.addHaar_smul_of_nonneg volume (by norm_num), Module.finrank_pi,
      Fintype.card_fin, hK₁_int_vol, hK₁_vol] at hpack
    have hint_fin : volume (B₁ ∩ (A₁ '' Ball)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left) hB₁_fin)
    have hmul : (F₁.card : ENNReal) * volume (B₁ ∩ (A₁ '' Ball)) ≤
        ENNReal.ofReal ((2 * γ) ^ n) * volume (B₁ ∩ (A₁ '' Ball)) := by
      calc
        (F₁.card : ENNReal) * volume (B₁ ∩ (A₁ '' Ball))
            ≤ ENNReal.ofReal (((1 : ℝ) + 1) ^ n) * volume B₁ := hpack
        _ ≤ ENNReal.ofReal (2 ^ n) * (ENNReal.ofReal (γ ^ n) * volume (B₁ ∩ (A₁ '' Ball))) := by
              norm_num; exact mul_le_mul_of_nonneg_left hE₁_int zero_le
        _ = ENNReal.ofReal ((2 * γ) ^ n) * volume (B₁ ∩ (A₁ '' Ball)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    have hrhs_ne : ENNReal.ofReal ((2 * γ) ^ n) * volume (B₁ ∩ (A₁ '' Ball)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint_fin
    have htr := ENNReal.toReal_mono hrhs_ne hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at htr
    have hpos_tr : 0 < (volume (B₁ ∩ (A₁ '' Ball))).toReal :=
      ENNReal.toReal_pos (ne_of_gt hE₁_pos) hint_fin
    have hreal : (F₁.card : ℝ) ≤ (2 * γ) ^ n := le_of_mul_le_mul_right htr hpos_tr
    simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hreal
  have hF₂_card_le : (F₂.card : ENNReal) ≤ ENNReal.ofReal ((2 * γ) ^ n) := by
    have hpack := convex_ruzsa_packing_volume_le hK₂_conv hK₂_meas hE₂'_meas zero_lt_one F₂ hF₂K hF₂_disj
    rw [one_smul, Measure.addHaar_smul_of_nonneg volume (by norm_num), Module.finrank_pi,
      Fintype.card_fin, hK₂_int_vol, hK₂_vol] at hpack
    have hint_fin : volume (B₂ ∩ (A₂ '' Ball)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono inter_subset_left) hB₂_fin)
    have hmul : (F₂.card : ENNReal) * volume (B₂ ∩ (A₂ '' Ball)) ≤
        ENNReal.ofReal ((2 * γ) ^ n) * volume (B₂ ∩ (A₂ '' Ball)) := by
      calc
        (F₂.card : ENNReal) * volume (B₂ ∩ (A₂ '' Ball))
            ≤ ENNReal.ofReal (((1 : ℝ) + 1) ^ n) * volume B₂ := hpack
        _ ≤ ENNReal.ofReal (2 ^ n) * (ENNReal.ofReal (γ ^ n) * volume (B₂ ∩ (A₂ '' Ball))) := by
              norm_num; exact mul_le_mul_of_nonneg_left hE₂_int zero_le
        _ = ENNReal.ofReal ((2 * γ) ^ n) * volume (B₂ ∩ (A₂ '' Ball)) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    have hrhs_ne : ENNReal.ofReal ((2 * γ) ^ n) * volume (B₂ ∩ (A₂ '' Ball)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint_fin
    have htr := ENNReal.toReal_mono hrhs_ne hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (by positivity)] at htr
    have hpos_tr : 0 < (volume (B₂ ∩ (A₂ '' Ball))).toReal :=
      ENNReal.toReal_pos (ne_of_gt hE₂_pos) hint_fin
    have hreal : (F₂.card : ℝ) ≤ (2 * γ) ^ n := le_of_mul_le_mul_right htr hpos_tr
    simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hreal
  -- Cover `K₁` and `K₂` by translates of `(2 * rad₁) • Ball` and `(2 * rad₂) • Ball`.
  have hcov₁ : K₁ ⊆ ⋃ a ∈ F₁, (({a} : Set (Fin n → ℝ)) + (2 * rad₁) • Ball) := by
    have hc := subset_biUnion_two_smul_of_intersecting_packing hE₁'_conv hE₁'_symm 1 F₁ hF₁_max
    simpa [mul_one, smul_smul] using hc
  have hcov₂ : K₂ ⊆ ⋃ b ∈ F₂, (({b} : Set (Fin n → ℝ)) + (2 * rad₂) • Ball) := by
    have hc := subset_biUnion_two_smul_of_intersecting_packing hE₂'_conv hE₂'_symm 1 F₂ hF₂_max
    simpa [mul_one, smul_smul] using hc
  -- Hence `K₁ + K₂` is covered by `(a + b) + (2 * (rad₁ + rad₂)) • Ball` for `(a, b) ∈ F₁ ×ˢ F₂`.
  have hsum_cov : K₁ + K₂ ⊆
      ⋃ p ∈ F₁ ×ˢ F₂, (({p.1 + p.2} : Set (Fin n → ℝ)) + (2 * (rad₁ + rad₂)) • Ball) := by
    rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    have hm₁ := hcov₁ hx₁
    have hm₂ := hcov₂ hx₂
    rw [mem_iUnion₂] at hm₁ hm₂ ⊢
    obtain ⟨a, haF, _, ha', v₁, ⟨w₁, hw₁, rfl⟩, rfl⟩ := hm₁
    obtain ⟨b, hbF, _, hb', v₂, ⟨w₂, hw₂, rfl⟩, rfl⟩ := hm₂
    rw [mem_singleton_iff] at ha' hb'
    dsimp only
    rw [ha', hb']
    refine ⟨(a, b), Finset.mem_product.mpr ⟨haF, hbF⟩, a + b, mem_singleton _,
      (2 * rad₁) • w₁ + (2 * rad₂) • w₂, ?_, ?_⟩
    · have htot_pos : 0 < rad₁ + rad₂ := by linarith
      have hw : (rad₁ / (rad₁ + rad₂)) • w₁ + (rad₂ / (rad₁ + rad₂)) • w₂ ∈ Ball :=
        hBall_conv hw₁ hw₂ (by positivity) (by positivity) (by field_simp [ne_of_gt htot_pos])
      refine ⟨(rad₁ / (rad₁ + rad₂)) • w₁ + (rad₂ / (rad₁ + rad₂)) • w₂, hw, ?_⟩
      change (2 * (rad₁ + rad₂)) • ((rad₁ / (rad₁ + rad₂)) • w₁ + (rad₂ / (rad₁ + rad₂)) • w₂) =
        (2 * rad₁) • w₁ + (2 * rad₂) • w₂
      rw [smul_add, smul_smul, smul_smul]
      have hne : rad₁ + rad₂ ≠ 0 := ne_of_gt htot_pos
      have hc1 : 2 * (rad₁ + rad₂) * (rad₁ / (rad₁ + rad₂)) = 2 * rad₁ := by field_simp [hne]
      have hc2 : 2 * (rad₁ + rad₂) * (rad₂ / (rad₁ + rad₂)) = 2 * rad₂ := by field_simp [hne]
      rw [hc1, hc2]
    · change (a + b) + ((2 * rad₁) • w₁ + (2 * rad₂) • w₂) = (a + (2 * rad₁) • w₁) + (b + (2 * rad₂) • w₂)
      abel
  -- Relate `volume ((u '' B₁) + B₂)` to `volume (K₁ + K₂)` via `e₂.symm`.
  have hu_sum_vol : volume ((u '' B₁) + B₂) = volume (K₁ + K₂) := by
    have himg : e₂.symm.toLinearMap '' ((u '' B₁) + B₂) = K₁ + K₂ := by
      ext z
      constructor
      · rintro ⟨_, ⟨y₁, ⟨x₁, hx₁, rfl⟩, y₂, hy₂, rfl⟩, rfl⟩
        refine ⟨e₁.symm x₁, ⟨x₁, hx₁, rfl⟩, e₂.symm y₂, ⟨y₂, hy₂, rfl⟩, ?_⟩
        change e₁.symm x₁ + e₂.symm y₂ = e₂.symm (e₂ (e₁.symm x₁) + y₂)
        rw [map_add, e₂.symm_apply_apply]
      · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨y₂, hy₂, rfl⟩, rfl⟩
        refine ⟨u x₁ + y₂, ⟨u x₁, ⟨x₁, hx₁, rfl⟩, y₂, hy₂, rfl⟩, ?_⟩
        change e₂.symm (e₂ (e₁.symm x₁) + y₂) = e₁.symm x₁ + e₂.symm y₂
        rw [map_add, e₂.symm_apply_apply]
    rw [← himg, Measure.addHaar_image_linearMap, he₂_symm_det, ENNReal.ofReal_one, one_mul]
  -- Bound `volume (K₁ + K₂)` by the union bound over `F₁ ×ˢ F₂`.
  have htrans_vol : ∀ c : Fin n → ℝ,
      volume (({c} : Set (Fin n → ℝ)) + (2 * (rad₁ + rad₂)) • Ball) =
        ENNReal.ofReal ((2 * (rad₁ + rad₂)) ^ n) * volume Ball := by
    intro c
    have hpre : ({c} : Set (Fin n → ℝ)) + (2 * (rad₁ + rad₂)) • Ball =
        (fun z => -c + z) ⁻¹' ((2 * (rad₁ + rad₂)) • Ball) := by
      ext z
      constructor
      · rintro ⟨x, hx, v, hv, rfl⟩
        rw [mem_singleton_iff] at hx; rw [hx]; simpa using hv
      · intro hz; exact ⟨c, mem_singleton c, -c + z, hz, by abel_nf⟩
    rw [hpre, measure_preimage_add,
      Measure.addHaar_smul_of_nonneg volume (by positivity), Module.finrank_pi, Fintype.card_fin]
  have hvol_sum_le : volume ((u '' B₁) + B₂) ≤
      ENNReal.ofReal ((8 * γ ^ 2 * (rad₁ + rad₂)) ^ n) * volume Ball := by
    rw [hu_sum_vol]
    calc
      volume (K₁ + K₂)
          ≤ volume (⋃ p ∈ F₁ ×ˢ F₂, (({p.1 + p.2} : Set (Fin n → ℝ)) + (2 * (rad₁ + rad₂)) • Ball)) :=
              measure_mono hsum_cov
      _ ≤ ∑ p ∈ F₁ ×ˢ F₂, volume (({p.1 + p.2} : Set (Fin n → ℝ)) + (2 * (rad₁ + rad₂)) • Ball) :=
            measure_biUnion_finset_le (F₁ ×ˢ F₂) _
      _ = ((F₁.card : ENNReal) * (F₂.card : ENNReal)) *
            (ENNReal.ofReal ((2 * (rad₁ + rad₂)) ^ n) * volume Ball) := by
            simp only [htrans_vol, Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
      _ ≤ (ENNReal.ofReal ((2 * γ) ^ n) * ENNReal.ofReal ((2 * γ) ^ n)) *
            (ENNReal.ofReal ((2 * (rad₁ + rad₂)) ^ n) * volume Ball) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hF₁_card_le hF₂_card_le zero_le zero_le) zero_le
      _ = ENNReal.ofReal ((8 * γ ^ 2 * (rad₁ + rad₂)) ^ n) * volume Ball := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            rw [← mul_pow, ← mul_pow]
            ring
  -- Convert `rad₁ * (volume Ball)^{1/n} ≤ α * (volume B₁)^{1/n}` and similarly for `rad₂`.
  have hBall_real_pos : 0 < (volume Ball).toReal :=
    ENNReal.toReal_pos (ne_of_gt hBall_pos) (ne_of_lt hBall_fin)
  have hrad₁_bound : rad₁ * (volume Ball).toReal ^ (1 / (n : ℝ)) ≤
      α * (volume B₁).toReal ^ (1 / (n : ℝ)) := by
    have hE₁_eq : volume (A₁ '' Ball) = ENNReal.ofReal (rad₁ ^ n) * volume Ball := by
      rw [Measure.addHaar_image_linearMap, ← hrad₁_pow]
    rw [hE₁_eq] at hE₁_vol
    have hfin_rhs : ENNReal.ofReal (α ^ n) * volume B₁ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hB₁_fin)
    have htr := ENNReal.toReal_mono hfin_rhs hE₁_vol
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at htr
    have hrpow := Real.rpow_le_rpow (by positivity) htr (by positivity : 0 ≤ 1 / (n : ℝ))
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast rad₁, ← Real.rpow_mul (le_of_lt hrad₁_pos),
      ← Real.rpow_natCast α, ← Real.rpow_mul (le_of_lt hα),
      mul_one_div_cancel hn_ne, Real.rpow_one, Real.rpow_one] at hrpow
    exact hrpow
  have hrad₂_bound : rad₂ * (volume Ball).toReal ^ (1 / (n : ℝ)) ≤
      α * (volume B₂).toReal ^ (1 / (n : ℝ)) := by
    have hE₂_eq : volume (A₂ '' Ball) = ENNReal.ofReal (rad₂ ^ n) * volume Ball := by
      rw [Measure.addHaar_image_linearMap, ← hrad₂_pow]
    rw [hE₂_eq] at hE₂_vol
    have hfin_rhs : ENNReal.ofReal (α ^ n) * volume B₂ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hB₂_fin)
    have htr := ENNReal.toReal_mono hfin_rhs hE₂_vol
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at htr
    have hrpow := Real.rpow_le_rpow (by positivity) htr (by positivity : 0 ≤ 1 / (n : ℝ))
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) ENNReal.toReal_nonneg,
      ← Real.rpow_natCast rad₂, ← Real.rpow_mul (le_of_lt hrad₂_pos),
      ← Real.rpow_natCast α, ← Real.rpow_mul (le_of_lt hα),
      mul_one_div_cancel hn_ne, Real.rpow_one, Real.rpow_one] at hrpow
    exact hrpow
  -- Take `.toReal ^ (1 / n)` on `hvol_sum_le` and conclude.
  have hrhs_fin : ENNReal.ofReal ((8 * γ ^ 2 * (rad₁ + rad₂)) ^ n) * volume Ball ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hBall_fin)
  have hsum_tr := ENNReal.toReal_mono hrhs_fin hvol_sum_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hsum_tr
  have hsum_rpow := Real.rpow_le_rpow ENNReal.toReal_nonneg hsum_tr (by positivity : 0 ≤ 1 / (n : ℝ))
  have hc_pos : 0 < 8 * γ ^ 2 * (rad₁ + rad₂) := by positivity
  rw [Real.mul_rpow (by positivity) (le_of_lt hBall_real_pos),
    ← Real.rpow_natCast (8 * γ ^ 2 * (rad₁ + rad₂)),
    ← Real.rpow_mul (le_of_lt hc_pos), mul_one_div_cancel hn_ne, Real.rpow_one] at hsum_rpow
  calc
    (volume ((u '' B₁) + B₂)).toReal ^ (1 / (n : ℝ))
        ≤ (8 * γ ^ 2 * (rad₁ + rad₂)) * (volume Ball).toReal ^ (1 / (n : ℝ)) := hsum_rpow
    _ = 8 * γ ^ 2 *
          (rad₁ * (volume Ball).toReal ^ (1 / (n : ℝ)) +
           rad₂ * (volume Ball).toReal ^ (1 / (n : ℝ))) := by ring
    _ ≤ 8 * γ ^ 2 *
          (α * (volume B₁).toReal ^ (1 / (n : ℝ)) +
           α * (volume B₂).toReal ^ (1 / (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hrad₁_bound hrad₂_bound) (by positivity)
    _ = 8 * α * γ ^ 2 *
          ((volume B₁).toReal ^ (1 / (n : ℝ)) + (volume B₂).toReal ^ (1 / (n : ℝ))) := by ring

end TwoBodyMEllipsoidReduction

end TruthMines.ReverseBrunnMinkowski
