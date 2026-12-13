import Lean
import TruthMines.RealGrothendieckConstant.InnerWaveHermiteCertificate
import TruthMines.RealGrothendieckConstant.HeadContractionAssemblyChecker

/-!
# Soundness of the Pure-Kernel Head Contraction Certificate (`cTableApprox_head_surplus_ge`)

Connects the `420` pure-kernel mini-band certificates (`HeadContraction*Checker`) and their
balanced signed radix assembly (`globalHeadSurplus128_ok` in `HeadContractionAssemblyChecker`)
through the zero-cache fixed-point engine (`HeadContractionFastEngine`) to the analytical
table-approximated Mehler series coefficients `cTableApprox`, proving:

`(88263153 / 100000000 : ℝ) ≤ cTableApprox 1 - ∑ j ∈ Finset.range 2943, |cTableApprox (j + 2)|`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real

namespace TruthMines.RealGrothendieckConstant

noncomputable section

/-! ## Section A: Algebraic Reduction of `cTableApprox` to Upper-Triangle Quartic Contraction -/

/-- Table-approximated Mehler series coefficient at degree `m` for
`(doublyPeriodicShift, pengPreprocessorPoly)`. -/
def cTableApprox (m : ℕ) : ℝ :=
  (π / 2) * ∑ jb ∈ headOddIndexSet,
    (tableHermiteApprox jb) ^ 2 *
      (pengPreprocessorPoly ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin 4, jb.2 r)).coeff m

/-- Degree-compressed companion `Q(u) = ∑_{d < 41} p_d u^d` satisfying
`pengPreprocessorPoly = X * Q(X²)`. -/
def pengCompressedPoly : Polynomial ℝ :=
  ∑ d : Fin 41, Polynomial.monomial d.1 (pengPolyCoeff d)

lemma pengCompressedPoly_coeff (k : ℕ) :
    pengCompressedPoly.coeff k = if h : k < 41 then pengPolyCoeff ⟨k, h⟩ else 0 := by
  unfold pengCompressedPoly
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < 41
  · simp only [hk, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp [Polynomial.coeff_monomial]
    · intro d _ hne
      rw [Polynomial.coeff_monomial]
      have hval : d.1 ≠ k := fun heq => hne (Fin.ext heq)
      simp [hval]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [Polynomial.coeff_monomial]
    have hval : d.1 ≠ k := by omega
    simp [hval]

lemma sum_abs_pengCompressedPoly_coeff_le_one (K : ℕ) :
    (∑ k ∈ Finset.range K, |pengCompressedPoly.coeff k|) ≤ 1 := by
  have hle : (∑ k ∈ Finset.range K, |pengCompressedPoly.coeff k|) ≤
      ∑ k ∈ Finset.range 41, |pengCompressedPoly.coeff k| := by
    by_cases hK : K ≤ 41
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK) (fun _ _ _ => abs_nonneg _)
    · have hsplit : Finset.range K = Finset.range 41 ∪ Finset.Ico 41 K := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro x hx hy
        rw [Finset.mem_range] at hx; rw [Finset.mem_Ico] at hy; omega)]
      have hzero : ∑ k ∈ Finset.Ico 41 K, |pengCompressedPoly.coeff k| = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hge : ¬ (k < 41) := by have := (Finset.mem_Ico.mp hk).1; omega
        rw [pengCompressedPoly_coeff, dif_neg hge, abs_zero]
      rw [hzero, add_zero]
  refine hle.trans ?_
  have heq : (∑ k ∈ Finset.range 41, |pengCompressedPoly.coeff k|) =
      ∑ d : Fin 41, |pengPolyCoeff d| := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pengCompressedPoly_coeff, dif_pos d.2]
  rw [heq]
  exact sum_abs_pengPolyCoeff_le_one

lemma coeff_comp_X_sq (R : Polynomial ℝ) (m : ℕ) :
    (R.comp (Polynomial.X ^ 2)).coeff m = if m % 2 = 0 then R.coeff (m / 2) else 0 := by
  induction R using Polynomial.induction_on' with
  | h_add p q ihp ihq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add]
      split_ifs <;> ring
  | h_monomial n a =>
      rw [Polynomial.monomial_comp, ← pow_mul, ← Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
      by_cases hm : m % 2 = 0
      · simp only [hm, ↓reduceIte]
        by_cases hmn : m = 2 * n
        · have hd : n = m / 2 := by omega
          simp [hmn, hd]
        · have hd : ¬ (n = m / 2) := by omega
          simp [hmn, hd]
      · have hmn : ¬ (m = 2 * n) := by omega
        simp [hm, hmn]

lemma pengPreprocessorPoly_eq_X_mul_comp_sq :
    pengPreprocessorPoly = Polynomial.X * pengCompressedPoly.comp (Polynomial.X ^ 2) := by
  unfold pengPreprocessorPoly pengCompressedPoly
  rw [Polynomial.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Polynomial.monomial_comp, ← pow_mul, ← Polynomial.C_mul_X_pow_eq_monomial]
  unfold pengPolyDeg
  have hpow : Polynomial.X * (Polynomial.C (pengPolyCoeff d) * Polynomial.X ^ (2 * d.1)) =
      Polynomial.C (pengPolyCoeff d) * Polynomial.X ^ (2 * d.1 + 1) := by
    rw [pow_succ]; ring
  exact hpow.symm

lemma coeff_X_pow_mul_shift (s : ℕ) (R : Polynomial ℝ) (m : ℕ) :
    (Polynomial.X ^ s * R).coeff m = if s ≤ m then R.coeff (m - s) else 0 := by
  by_cases h : s ≤ m
  · simp only [h, ↓reduceIte]
    conv_lhs => rw [show m = (m - s) + s by omega, add_comm]
    exact Polynomial.coeff_X_pow_mul R s (m - s)
  · simp only [h, ↓reduceIte]
    exact Polynomial.coeff_X_pow_mul' R s m (not_le.mp h)

lemma pengPower_mul_neg_X_pow_coeff (j B m : ℕ) :
    (pengPreprocessorPoly ^ j * (-Polynomial.X) ^ B).coeff m =
      (-1 : ℝ) ^ B *
        (if j + B ≤ m ∧ (m - (j + B)) % 2 = 0 then
          (pengCompressedPoly ^ j).coeff ((m - (j + B)) / 2)
        else 0) := by
  have hneg : (-Polynomial.X : Polynomial ℝ) ^ B =
      Polynomial.C ((-1 : ℝ) ^ B) * Polynomial.X ^ B := by
    have hX : (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
    rw [hX, mul_pow, ← Polynomial.C_pow]
  rw [pengPreprocessorPoly_eq_X_mul_comp_sq, mul_pow, hneg]
  have hrearr :
      (Polynomial.X ^ j * (pengCompressedPoly.comp (Polynomial.X ^ 2)) ^ j) *
        (Polynomial.C ((-1 : ℝ) ^ B) * Polynomial.X ^ B) =
      Polynomial.C ((-1 : ℝ) ^ B) *
        (Polynomial.X ^ (j + B) * ((pengCompressedPoly ^ j).comp (Polynomial.X ^ 2))) := by
    rw [← Polynomial.pow_comp, pow_add]; ring
  rw [hrearr, Polynomial.coeff_C_mul, coeff_X_pow_mul_shift, coeff_comp_X_sq]
  by_cases hle : j + B ≤ m
  · by_cases hev : (m - (j + B)) % 2 = 0
    · simp [hle, hev]
    · simp [hle, hev]
  · simp [hle]

theorem cTableApprox_even_succ_succ (k : ℕ) :
    cTableApprox (2 * k + 2) = 0 := by
  unfold cTableApprox
  suffices h : (∑ jb ∈ headOddIndexSet,
      (tableHermiteApprox jb) ^ 2 *
        (pengPreprocessorPoly ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin 4, jb.2 r)).coeff (2 * k + 2)) = 0 by
    rw [h, mul_zero]
  refine Finset.sum_eq_zero fun jb hjb => ?_
  have hodd : Odd (jb.1 + ∑ r : Fin 4, jb.2 r) := (Finset.mem_filter.mp hjb).2
  rcases hodd with ⟨s, hs⟩
  rw [pengPower_mul_neg_X_pow_coeff, hs]
  have hnot : ¬ (2 * s + 1 ≤ 2 * k + 2 ∧ (2 * k + 2 - (2 * s + 1)) % 2 = 0) := by omega
  simp [hnot]

lemma sum_abs_cTableApprox_tail_eq :
    (∑ j ∈ Finset.range 2943, |cTableApprox (j + 2)|) =
      ∑ k ∈ Finset.Ico 1 1472, |cTableApprox (2 * k + 1)| := by
  have hind : ∀ n : ℕ,
      (∑ j ∈ Finset.range (2 * n + 1), |cTableApprox (j + 2)|) =
        ∑ k ∈ Finset.Ico 1 (n + 1), |cTableApprox (2 * k + 1)| := by
    intro n
    induction n with
    | zero =>
        simp [cTableApprox_even_succ_succ 0]
    | succ n ih =>
        have hstep : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by omega
        rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        have heven : (2 * n + 1) + 1 + 2 = 2 * (n + 1) + 2 := by omega
        have hodd : (2 * n + 1) + 2 = 2 * (n + 1) + 1 := by omega
        rw [heven, hodd, cTableApprox_even_succ_succ (n + 1), abs_zero, add_zero]
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 1)]
  simpa using hind 1471

/-- Unsigned-parity real table coordinate `W_n(k)` satisfying
`innerQuantComplex n k = I^(k % 2) * W_n(k)`. -/
def innerQuantReal (n k : ℕ) : ℝ :=
  if k % 2 = 0 then innerQuantEven n (k / 2) else innerQuantOdd n (k / 2)

/-- Number of odd coordinates in a 4D Hermite multi-index `β`. -/
def oddCoordCount (β : Fin 4 → ℕ) : ℕ :=
  (Finset.univ.filter (fun r : Fin 4 => β r % 2 ≠ 0)).card

lemma innerQuantComplex_eq_I_mod_mul_real (n k : ℕ) :
    innerQuantComplex n k = Complex.I ^ (k % 2) * (innerQuantReal n k : ℂ) := by
  unfold innerQuantComplex innerQuantReal
  rcases Nat.mod_two_eq_zero_or_one k with hm | hm
  · simp [hm]
  · have hne : k % 2 ≠ 0 := by omega
    simp [hm, hne]

lemma sum_mod_two_eq_oddCoordCount (β : Fin 4 → ℕ) :
    (∑ r : Fin 4, β r % 2) = oddCoordCount β := by
  unfold oddCoordCount
  rw [Finset.card_eq_sum_ones, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun r : Fin 4 => β r % 2 ≠ 0)]
  have hOddPart : (∑ r ∈ Finset.univ.filter (fun r : Fin 4 => β r % 2 ≠ 0), β r % 2) =
      ∑ r ∈ Finset.univ.filter (fun r : Fin 4 => β r % 2 ≠ 0), 1 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hne := (Finset.mem_filter.mp hr).2
    rcases Nat.mod_two_eq_zero_or_one (β r) with hm | hm <;> omega
  have hEvenPart : (∑ r ∈ Finset.univ.filter (fun r : Fin 4 => ¬ (β r % 2 ≠ 0)), β r % 2) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hnot := (Finset.mem_filter.mp hr).2
    omega
  rw [hOddPart, hEvenPart, add_zero]

lemma oddCoordCount_mod_two (β : Fin 4 → ℕ) :
    oddCoordCount β % 2 = (∑ r : Fin 4, β r) % 2 := by
  rw [← sum_mod_two_eq_oddCoordCount, Fin.sum_univ_four, Fin.sum_univ_four]
  omega

lemma oddCoordCount_le_four (β : Fin 4 → ℕ) : oddCoordCount β ≤ 4 := by
  unfold oddCoordCount
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)

lemma prod_innerQuantComplex_eq_oddCoordCount (n : ℕ) (β : Fin 4 → ℕ) :
    (∏ r : Fin 4, innerQuantComplex n (β r)) =
      Complex.I ^ (oddCoordCount β) * ((∏ r : Fin 4, innerQuantReal n (β r) : ℝ) : ℂ) := by
  simp_rw [innerQuantComplex_eq_I_mod_mul_real]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_mod_two_eq_oddCoordCount,
    Complex.ofReal_prod]

lemma im_mul_im_prod_innerQuantComplex (nA nB : ℕ) (β : Fin 4 → ℕ) :
    (∏ r : Fin 4, innerQuantComplex nA (β r)).im *
      (∏ r : Fin 4, innerQuantComplex nB (β r)).im =
    if (∑ r : Fin 4, β r) % 2 = 1 then
      ∏ r : Fin 4, (innerQuantReal nA (β r) * innerQuantReal nB (β r))
    else 0 := by
  rw [prod_innerQuantComplex_eq_oddCoordCount nA β, prod_innerQuantComplex_eq_oddCoordCount nB β,
    ← Finset.prod_mul_distrib]
  have hmod := oddCoordCount_mod_two β
  have hle := oddCoordCount_le_four β
  set c := oddCoordCount β
  interval_cases c
  · have hm : (∑ r : Fin 4, β r) % 2 = 0 := by omega
    simp [hm]
  · have hm : (∑ r : Fin 4, β r) % 2 = 1 := by omega
    simp [hm]
  · have hm : (∑ r : Fin 4, β r) % 2 = 0 := by omega
    have hi : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
    simp [hm, hi]
  · have hm : (∑ r : Fin 4, β r) % 2 = 1 := by omega
    have hi : Complex.I ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq, neg_one_mul]
    simp [hm, hi]
  · have hm : (∑ r : Fin 4, β r) % 2 = 0 := by omega
    have hi : Complex.I ^ 4 = (1 : ℂ) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    simp [hm, hi]

lemma re_mul_re_prod_innerQuantComplex (nA nB : ℕ) (β : Fin 4 → ℕ) :
    (∏ r : Fin 4, innerQuantComplex nA (β r)).re *
      (∏ r : Fin 4, innerQuantComplex nB (β r)).re =
    if (∑ r : Fin 4, β r) % 2 = 0 then
      ∏ r : Fin 4, (innerQuantReal nA (β r) * innerQuantReal nB (β r))
    else 0 := by
  rw [prod_innerQuantComplex_eq_oddCoordCount nA β, prod_innerQuantComplex_eq_oddCoordCount nB β,
    ← Finset.prod_mul_distrib]
  have hmod := oddCoordCount_mod_two β
  have hle := oddCoordCount_le_four β
  set c := oddCoordCount β
  interval_cases c
  · have hm : (∑ r : Fin 4, β r) % 2 = 0 := by omega
    simp [hm]
  · have hm : (∑ r : Fin 4, β r) % 2 = 1 := by omega
    simp [hm]
  · have hm : (∑ r : Fin 4, β r) % 2 = 0 := by omega
    have hi : Complex.I ^ 2 = (-1 : ℂ) := Complex.I_sq
    simp [hm, hi]
  · have hm : (∑ r : Fin 4, β r) % 2 = 1 := by omega
    have hi : Complex.I ^ 3 = -Complex.I := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq, neg_one_mul]
    simp [hm, hi]
  · have hm : (∑ r : Fin 4, β r) % 2 = 0 := by omega
    have hi : Complex.I ^ 4 = (1 : ℂ) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    simp [hm, hi]

/-- Exact 1D even-coordinate Hadamard polynomial `A_{nA,nB}(u)` in `ℝ[u]`. -/
def hadEvenPoly (nA nB : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range 1472,
    Polynomial.monomial i (innerQuantEven nA i * innerQuantEven nB i)

/-- Exact 1D odd-coordinate Hadamard polynomial `D_{nA,nB}(u)` in `ℝ[u]`. -/
def hadOddPoly (nA nB : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range 1472,
    Polynomial.monomial i (innerQuantOdd nA i * innerQuantOdd nB i)

/-- Weighted 4D odd-degree (`|β| = 2d + 1`, even `j = 2a`) quartic polynomial for pair `(nA, nB)`. -/
def quarticEvenPoly (nA nB : ℕ) : Polynomial ℝ :=
  let A := hadEvenPoly nA nB
  let D := hadOddPoly nA nB
  Polynomial.C (if nB = nA then (4 : ℝ) else 8) * (A * D * (A ^ 2 + Polynomial.X * D ^ 2))

/-- Weighted 4D even-degree (`|β| = 2d`, odd `j = 2a + 1`) quartic polynomial for pair `(nA, nB)`. -/
def quarticOddPoly (nA nB : ℕ) : Polynomial ℝ :=
  let A := hadEvenPoly nA nB
  let D := hadOddPoly nA nB
  Polynomial.C (if nB = nA then (1 : ℝ) else 2) *
    ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2 + Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2)

lemma hadCombinedPoly_pow_four_eq (nA nB : ℕ) :
    ((hadEvenPoly nA nB).comp (Polynomial.X ^ 2) +
      Polynomial.X * (hadOddPoly nA nB).comp (Polynomial.X ^ 2)) ^ 4 =
    ∑ β ∈ auxDegreeBox,
      Polynomial.monomial (∑ r : Fin 4, β r)
        (∏ r : Fin 4, (innerQuantReal nA (β r) * innerQuantReal nB (β r))) := by
  let F : Polynomial ℝ :=
    ∑ m ∈ Finset.range 2944,
      Polynomial.monomial m (innerQuantReal nA m * innerQuantReal nB m)
  have hF_split :
      (hadEvenPoly nA nB).comp (Polynomial.X ^ 2) +
        Polynomial.X * (hadOddPoly nA nB).comp (Polynomial.X ^ 2) = F := by
    dsimp only [F, hadEvenPoly, hadOddPoly]
    have hrange : ∀ g : ℕ → Polynomial ℝ,
        (∑ m ∈ Finset.range 2944, g m) =
          (∑ i ∈ Finset.range 1472, g (2 * i)) + ∑ i ∈ Finset.range 1472, g (2 * i + 1) := by
      intro g
      rw [← Finset.sum_add_distrib]
      have hind : ∀ N : ℕ,
          (∑ m ∈ Finset.range (2 * N), g m) =
            ∑ i ∈ Finset.range N, (g (2 * i) + g (2 * i + 1)) := by
        intro N; induction N with
        | zero => simp
        | succ N ih =>
            rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
            abel
      exact hind 1472
    rw [hrange, Polynomial.sum_comp, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.C_mul_X_pow_eq_monomial]
      unfold innerQuantReal
      have hev : (2 * i) % 2 = 0 := by omega
      have hd : (2 * i) / 2 = i := by omega
      simp [hev, hd]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.monomial_comp, ← pow_mul]
      have hpow : Polynomial.X *
          (Polynomial.C (innerQuantOdd nA i * innerQuantOdd nB i) * Polynomial.X ^ (2 * i)) =
          Polynomial.monomial (2 * i + 1) (innerQuantOdd nA i * innerQuantOdd nB i) := by
        rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_succ]; ring
      rw [hpow]
      unfold innerQuantReal
      have hod : (2 * i + 1) % 2 ≠ 0 := by omega
      have hd : (2 * i + 1) / 2 = i := by omega
      simp [hod, hd]
  rw [hF_split]
  have hpowFour : F ^ 4 = ∏ _r : Fin 4, F := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpowFour]
  dsimp only [F, auxDegreeBox]
  rw [Finset.prod_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, Polynomial.monomial_mul_monomial]
  congr 1 <;> ring

lemma auxDegreeBox_quartic_coeffs (nA nB d : ℕ) :
    (∑ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d + 1),
      (∏ r : Fin 4, innerQuantComplex nA (β r)).im *
        (∏ r : Fin 4, innerQuantComplex nB (β r)).im) =
      ((hadEvenPoly nA nB * hadOddPoly nA nB *
          ((hadEvenPoly nA nB) ^ 2 + Polynomial.X * (hadOddPoly nA nB) ^ 2)) *
        Polynomial.C (4 : ℝ)).coeff d ∧
    (∑ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d),
      (∏ r : Fin 4, innerQuantComplex nA (β r)).re *
        (∏ r : Fin 4, innerQuantComplex nB (β r)).re) =
      (((hadEvenPoly nA nB) ^ 2 + Polynomial.X * (hadOddPoly nA nB) ^ 2) ^ 2 +
        Polynomial.C 4 * Polynomial.X * (hadEvenPoly nA nB) ^ 2 * (hadOddPoly nA nB) ^ 2).coeff d := by
  set A := hadEvenPoly nA nB
  set D := hadOddPoly nA nB
  set Pe := A * D * (A ^ 2 + Polynomial.X * D ^ 2) * Polynomial.C (4 : ℝ)
  set Po := (A ^ 2 + Polynomial.X * D ^ 2) ^ 2 + Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2
  have hring :
      (A.comp (Polynomial.X ^ 2) + Polynomial.X * D.comp (Polynomial.X ^ 2)) ^ 4 =
        Po.comp (Polynomial.X ^ 2) + Polynomial.X * Pe.comp (Polynomial.X ^ 2) := by
    dsimp only [Pe, Po]
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.C_comp]
    ring
  have hbox := hadCombinedPoly_pow_four_eq nA nB
  have hcoeff_box : ∀ m : ℕ,
      ((A.comp (Polynomial.X ^ 2) + Polynomial.X * D.comp (Polynomial.X ^ 2)) ^ 4).coeff m =
        ∑ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = m),
          ∏ r : Fin 4, (innerQuantReal nA (β r) * innerQuantReal nB (β r)) := by
    intro m
    rw [hbox, Polynomial.finsetSum_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Polynomial.coeff_monomial]
  constructor
  · have hOddDeg := hcoeff_box (2 * d + 1)
    rw [hring, Polynomial.coeff_add, Polynomial.coeff_X_mul,
      coeff_comp_X_sq Po (2 * d + 1), coeff_comp_X_sq Pe (2 * d)] at hOddDeg
    have hod : (2 * d + 1) % 2 ≠ 0 := by omega
    have hev : (2 * d) % 2 = 0 := by omega
    have hdiv : (2 * d) / 2 = d := by omega
    simp only [hod, hev, hdiv, ↓reduceIte, zero_add] at hOddDeg
    rw [hOddDeg]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [im_mul_im_prod_innerQuantComplex]
    have hsum : (∑ r : Fin 4, β r) % 2 = 1 := by
      have := (Finset.mem_filter.mp hβ).2; omega
    simp [hsum]
  · have hEvenDeg := hcoeff_box (2 * d)
    rw [hring, Polynomial.coeff_add, coeff_comp_X_sq Po (2 * d)] at hEvenDeg
    have hev : (2 * d) % 2 = 0 := by omega
    have hdiv : (2 * d) / 2 = d := by omega
    have hzero : (Polynomial.X * Pe.comp (Polynomial.X ^ 2)).coeff (2 * d) = 0 := by
      rcases d with _ | d'
      · exact Polynomial.coeff_X_mul_zero _
      · rw [show 2 * (d' + 1) = (2 * d' + 1) + 1 by omega, Polynomial.coeff_X_mul,
          coeff_comp_X_sq]
        have : (2 * d' + 1) % 2 ≠ 0 := by omega
        simp [this]
    simp only [hev, hdiv, ↓reduceIte, hzero, add_zero] at hEvenDeg
    rw [hEvenDeg]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [re_mul_re_prod_innerQuantComplex]
    have hsum : (∑ r : Fin 4, β r) % 2 = 0 := by
      have := (Finset.mem_filter.mp hβ).2; omega
    simp [hsum]

lemma bilinear_symm_upper_triangle :
    ∀ (N : ℕ) (S : ℕ → ℕ → ℝ), (∀ nA nB, S nA nB = S nB nA) →
      (∑ nA ∈ Finset.range N, ∑ nB ∈ Finset.range N, S nA nB) =
        ∑ nA ∈ Finset.range N, ∑ nB ∈ Finset.Ico nA N,
          (if nB = nA then (1 : ℝ) else 2) * S nA nB
  | 0, _, _ => by simp
  | N + 1, S, hS => by
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ]
      rw [Finset.sum_add_distrib, bilinear_symm_upper_triangle N S hS]
      rw [Finset.sum_range_succ]
      have hlast : (∑ nB ∈ Finset.Ico N (N + 1),
          (if nB = N then (1 : ℝ) else 2) * S N nB) = S N N := by
        have hI : Finset.Ico N (N + 1) = {N} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hI]; simp
      rw [hlast]
      have hmerge :
          (∑ nA ∈ Finset.range N, ∑ nB ∈ Finset.Ico nA N,
            (if nB = nA then (1 : ℝ) else 2) * S nA nB) +
          (∑ x ∈ Finset.range N, S x N) + (∑ x ∈ Finset.range N, S N x) =
          ∑ nA ∈ Finset.range N, ∑ nB ∈ Finset.Ico nA (N + 1),
            (if nB = nA then (1 : ℝ) else 2) * S nA nB := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun nA hnA => ?_
        have hlt : nA < N := Finset.mem_range.mp hnA
        rw [Finset.sum_Ico_succ_top (le_of_lt hlt)]
        have hne : N ≠ nA := ne_of_gt hlt
        simp only [hne, ↓reduceIte, hS N nA]
        ring
      linarith

/-- Exact row-accumulated vector polynomial `T_E(nA, q)` in `ℝ[u]`. -/
def exactRowVecEven (nA q : ℕ) : Polynomial ℝ :=
  ∑ nB ∈ Finset.Ico nA 633, Polynomial.C (outerVeCoeff q nB) * quarticEvenPoly nA nB

/-- Exact row-accumulated vector polynomial `T_O(nA, q)` in `ℝ[u]`. -/
def exactRowVecOdd (nA q : ℕ) : Polynomial ℝ :=
  ∑ nB ∈ Finset.Ico nA 633, Polynomial.C (outerVoCoeff q nB) * quarticOddPoly nA nB

/-- Exact mini-band outer-contracted even polynomial `B_Ev(nLo, count, a)` in `ℝ[u]`. -/
def exactBandPolyEven (nLo count a : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range count,
    Polynomial.C (outerEvenMatrix a (nLo + r)) *
      ∑ q ∈ Finset.range 104, Polynomial.C (outerUeCoeff a q) * exactRowVecEven (nLo + r) q

/-- Exact mini-band outer-contracted odd polynomial `B_Od(nLo, count, a)` in `ℝ[u]`. -/
def exactBandPolyOdd (nLo count a : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range count,
    Polynomial.C (outerOddMatrix a (nLo + r)) *
      ∑ q ∈ Finset.range 104, Polynomial.C (outerUoCoeff a q) * exactRowVecOdd (nLo + r) q

/-- Exact mini-band head generating polynomial in `ℝ[u]` (`u = X²`). -/
def exactMiniBandPoly (nLo count : ℕ) : Polynomial ℝ :=
  ∑ a ∈ Finset.range 1472,
    Polynomial.X ^ a *
      (exactBandPolyOdd nLo count a * pengCompressedPoly ^ (2 * a + 1) -
       exactBandPolyEven nLo count a * pengCompressedPoly ^ (2 * a))

lemma sum_auxDegreeBox_tableHermiteApprox_sq_even (a d : ℕ) :
    (∑ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d + 1),
      (tableHermiteApprox (2 * a, β)) ^ 2) =
      (exactBandPolyEven 0 633 a).coeff d := by
  have hexp : ∀ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d + 1),
      (tableHermiteApprox (2 * a, β)) ^ 2 =
        ∑ nA ∈ Finset.range 633, ∑ nB ∈ Finset.Ico nA 633,
          (if nB = nA then (1 : ℝ) else 2) *
            (outerEvenMatrix a nA * outerEvenMatrix a nB *
              ((∏ r : Fin 4, innerQuantComplex nA (β r)).im *
                (∏ r : Fin 4, innerQuantComplex nB (β r)).im)) := by
    intro β _
    unfold tableHermiteApprox
    have hev : (2 * a) % 2 = 0 := by omega
    have hdiv : (2 * a) / 2 = a := by omega
    simp only [hev, hdiv, ↓reduceIte]
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsym : ∀ nA nB,
        (outerEvenMatrix a nA * (∏ r : Fin 4, innerQuantComplex nA (β r)).im) *
          (outerEvenMatrix a nB * (∏ r : Fin 4, innerQuantComplex nB (β r)).im) =
        outerEvenMatrix a nA * outerEvenMatrix a nB *
          ((∏ r : Fin 4, innerQuantComplex nA (β r)).im *
            (∏ r : Fin 4, innerQuantComplex nB (β r)).im) := fun _ _ => by ring
    simp_rw [hsym]
    exact bilinear_symm_upper_triangle 633 _ (fun nA nB => by ring)
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := auxDegreeBox.filter _)]
  unfold exactBandPolyEven exactRowVecEven
  simp only [zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  refine Finset.sum_congr rfl fun nA _ => ?_
  have hrhs :
      outerEvenMatrix a nA *
        (∑ q ∈ Finset.range 104,
          outerUeCoeff a q *
            ∑ nB ∈ Finset.Ico nA 633, outerVeCoeff q nB * (quarticEvenPoly nA nB).coeff d) =
      ∑ nB ∈ Finset.Ico nA 633,
        outerEvenMatrix a nA * outerEvenMatrix a nB * (quarticEvenPoly nA nB).coeff d := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range 104)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun nB _ => ?_
    calc outerEvenMatrix a nA *
          (∑ q ∈ Finset.range 104, outerUeCoeff a q * (outerVeCoeff q nB * (quarticEvenPoly nA nB).coeff d))
        = outerEvenMatrix a nA *
            ((∑ q ∈ Finset.range 104, outerUeCoeff a q * outerVeCoeff q nB) *
              (quarticEvenPoly nA nB).coeff d) := by
          congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by ring
      _ = outerEvenMatrix a nA * outerEvenMatrix a nB * (quarticEvenPoly nA nB).coeff d := by
          unfold outerEvenMatrix; ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun nB _ => ?_
  have hpull :
      (∑ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d + 1),
        (if nB = nA then (1 : ℝ) else 2) *
          (outerEvenMatrix a nA * outerEvenMatrix a nB *
            ((∏ r : Fin 4, innerQuantComplex nA (β r)).im *
              (∏ r : Fin 4, innerQuantComplex nB (β r)).im))) =
      outerEvenMatrix a nA * outerEvenMatrix a nB *
        ((if nB = nA then (1 : ℝ) else 2) *
          ∑ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d + 1),
            (∏ r : Fin 4, innerQuantComplex nA (β r)).im *
              (∏ r : Fin 4, innerQuantComplex nB (β r)).im) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  rw [hpull, (auxDegreeBox_quartic_coeffs nA nB d).1]
  congr 1
  unfold quarticEvenPoly
  rw [Polynomial.coeff_C_mul, mul_comm _ (Polynomial.C (4 : ℝ)), Polynomial.coeff_C_mul]
  split_ifs <;> ring

lemma sum_auxDegreeBox_tableHermiteApprox_sq_odd (a d : ℕ) :
    (∑ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d),
      (tableHermiteApprox (2 * a + 1, β)) ^ 2) =
      (exactBandPolyOdd 0 633 a).coeff d := by
  have hexp : ∀ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d),
      (tableHermiteApprox (2 * a + 1, β)) ^ 2 =
        ∑ nA ∈ Finset.range 633, ∑ nB ∈ Finset.Ico nA 633,
          (if nB = nA then (1 : ℝ) else 2) *
            (outerOddMatrix a nA * outerOddMatrix a nB *
              ((∏ r : Fin 4, innerQuantComplex nA (β r)).re *
                (∏ r : Fin 4, innerQuantComplex nB (β r)).re)) := by
    intro β _
    unfold tableHermiteApprox
    have hod : (2 * a + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * a + 1) / 2 = a := by omega
    simp only [hod, hdiv, ↓reduceIte]
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsym : ∀ nA nB,
        (outerOddMatrix a nA * (∏ r : Fin 4, innerQuantComplex nA (β r)).re) *
          (outerOddMatrix a nB * (∏ r : Fin 4, innerQuantComplex nB (β r)).re) =
        outerOddMatrix a nA * outerOddMatrix a nB *
          ((∏ r : Fin 4, innerQuantComplex nA (β r)).re *
            (∏ r : Fin 4, innerQuantComplex nB (β r)).re) := fun _ _ => by ring
    simp_rw [hsym]
    exact bilinear_symm_upper_triangle 633 _ (fun nA nB => by ring)
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := auxDegreeBox.filter _)]
  unfold exactBandPolyOdd exactRowVecOdd
  simp only [zero_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  refine Finset.sum_congr rfl fun nA _ => ?_
  have hrhs :
      outerOddMatrix a nA *
        (∑ q ∈ Finset.range 104,
          outerUoCoeff a q *
            ∑ nB ∈ Finset.Ico nA 633, outerVoCoeff q nB * (quarticOddPoly nA nB).coeff d) =
      ∑ nB ∈ Finset.Ico nA 633,
        outerOddMatrix a nA * outerOddMatrix a nB * (quarticOddPoly nA nB).coeff d := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.range 104)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun nB _ => ?_
    calc outerOddMatrix a nA *
          (∑ q ∈ Finset.range 104, outerUoCoeff a q * (outerVoCoeff q nB * (quarticOddPoly nA nB).coeff d))
        = outerOddMatrix a nA *
            ((∑ q ∈ Finset.range 104, outerUoCoeff a q * outerVoCoeff q nB) *
              (quarticOddPoly nA nB).coeff d) := by
          congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by ring
      _ = outerOddMatrix a nA * outerOddMatrix a nB * (quarticOddPoly nA nB).coeff d := by
          unfold outerOddMatrix; ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun nB _ => ?_
  have hpull :
      (∑ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d),
        (if nB = nA then (1 : ℝ) else 2) *
          (outerOddMatrix a nA * outerOddMatrix a nB *
            ((∏ r : Fin 4, innerQuantComplex nA (β r)).re *
              (∏ r : Fin 4, innerQuantComplex nB (β r)).re))) =
      outerOddMatrix a nA * outerOddMatrix a nB *
        ((if nB = nA then (1 : ℝ) else 2) *
          ∑ β ∈ auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d),
            (∏ r : Fin 4, innerQuantComplex nA (β r)).re *
              (∏ r : Fin 4, innerQuantComplex nB (β r)).re) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => by ring
  rw [hpull, (auxDegreeBox_quartic_coeffs nA nB d).2]
  congr 1
  unfold quarticOddPoly
  rw [Polynomial.coeff_C_mul]

/-- **Exact 4D Contraction Identity**:
For every `k < 1472`, `cTableApprox (2 * k + 1) = (π / 2) * (exactMiniBandPoly 0 633).coeff k`. -/
theorem cTableApprox_odd_eq_exactMiniBandPoly_coeff {k : ℕ} (_hk : k < 1472) :
    cTableApprox (2 * k + 1) = (π / 2) * (exactMiniBandPoly 0 633).coeff k := by
  unfold cTableApprox
  congr 1
  have hfull :
      (∑ jb ∈ headOddIndexSet,
        (tableHermiteApprox jb) ^ 2 *
          (pengPreprocessorPoly ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin 4, jb.2 r)).coeff (2 * k + 1)) =
      (∑ jb ∈ headFullBox,
        (tableHermiteApprox jb) ^ 2 *
          (pengPreprocessorPoly ^ jb.1 * (-Polynomial.X) ^ (∑ r : Fin 4, jb.2 r)).coeff (2 * k + 1)) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun jb hmem hnot => ?_
    rw [headOddIndexSet, Finset.mem_filter] at hnot
    have hev : Even (jb.1 + ∑ r : Fin 4, jb.2 r) :=
      Nat.not_odd_iff_even.mp (fun ho => hnot ⟨hmem, ho⟩)
    rw [tableHermiteApprox_eq_zero_of_even hev, zero_pow two_ne_zero, zero_mul]
  rw [hfull]
  unfold headFullBox
  rw [Finset.sum_product]
  have hj_split : ∀ g : ℕ → ℝ,
      (∑ j ∈ Finset.range 2944, g j) =
        ∑ a ∈ Finset.range 1472, (g (2 * a) + g (2 * a + 1)) := by
    intro g
    have hind : ∀ m : ℕ,
        (∑ j ∈ Finset.range (2 * m), g j) =
          ∑ a ∈ Finset.range m, (g (2 * a) + g (2 * a + 1)) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          ring
    exact hind 1472
  rw [hj_split]
  unfold exactMiniBandPoly
  rw [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_X_pow_mul_shift, Polynomial.coeff_sub]
  have hev_sum :
      (∑ β ∈ auxDegreeBox,
        (tableHermiteApprox (2 * a, β)) ^ 2 *
          (pengPreprocessorPoly ^ (2 * a) * (-Polynomial.X) ^ (∑ r : Fin 4, β r)).coeff (2 * k + 1)) =
      -(if a ≤ k then (exactBandPolyEven 0 633 a * pengCompressedPoly ^ (2 * a)).coeff (k - a) else 0) := by
    have hvan : ∀ β ∈ auxDegreeBox,
        (tableHermiteApprox (2 * a, β)) ^ 2 *
          (pengPreprocessorPoly ^ (2 * a) * (-Polynomial.X) ^ (∑ r : Fin 4, β r)).coeff (2 * k + 1) =
        if a ≤ k ∧ (∑ r : Fin 4, β r) % 2 = 1 ∧ (∑ r : Fin 4, β r) / 2 ≤ k - a then
          -((tableHermiteApprox (2 * a, β)) ^ 2 *
            (pengCompressedPoly ^ (2 * a)).coeff ((k - a) - (∑ r : Fin 4, β r) / 2))
        else 0 := by
      intro β _
      by_cases hmod : (∑ r : Fin 4, β r) % 2 = 1
      · have hod_pow : (-1 : ℝ) ^ (∑ r : Fin 4, β r) = -1 :=
          Odd.neg_one_pow (Nat.odd_iff.mpr hmod)
        rw [pengPower_mul_neg_X_pow_coeff, hod_pow]
        set d := (∑ r : Fin 4, β r) / 2
        have hB : ∑ r : Fin 4, β r = 2 * d + 1 := by omega
        by_cases hcond : a ≤ k ∧ d ≤ k - a
        · have hle : 2 * a + (2 * d + 1) ≤ 2 * k + 1 := by omega
          have hev_diff : (2 * k + 1 - (2 * a + (2 * d + 1))) % 2 = 0 := by omega
          have hdiv_diff : (2 * k + 1 - (2 * a + (2 * d + 1))) / 2 = (k - a) - d := by omega
          rw [hB]
          simp only [hcond.1, hcond.2, hmod, hle, hev_diff, hdiv_diff, and_self, ↓reduceIte]
          ring
        · have hnot : ¬ (2 * a + (2 * d + 1) ≤ 2 * k + 1 ∧
              (2 * k + 1 - (2 * a + (2 * d + 1))) % 2 = 0) := by omega
          rw [hB]
          have hnotCond : ¬ (a ≤ k ∧ (2 * d + 1) % 2 = 1 ∧ d ≤ k - a) := by omega
          simp [hnot, hnotCond]
      · have hev : Even (2 * a + ∑ r : Fin 4, β r) := by
          rw [Nat.even_iff]; omega
        rw [tableHermiteApprox_eq_zero_of_even hev, zero_pow two_ne_zero, zero_mul]
        simp [hmod]
    rw [Finset.sum_congr rfl hvan]
    by_cases hak : a ≤ k
    · simp only [hak, true_and, ↓reduceIte, ← Finset.sum_filter]
      set Sev := auxDegreeBox.filter
        (fun β => (∑ r : Fin 4, β r) % 2 = 1 ∧ (∑ r : Fin 4, β r) / 2 ≤ k - a)
      have hmaps : ∀ β ∈ Sev, (∑ r : Fin 4, β r) / 2 ∈ Finset.range (k - a + 1) := by
        intro β hβ
        have := (Finset.mem_filter.mp hβ).2.2
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun d e => (exactBandPolyEven 0 633 a).coeff d * (pengCompressedPoly ^ (2 * a)).coeff e)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_le : d ≤ k - a := by rw [Finset.mem_range] at hd; omega
      have hfib : Sev.filter (fun β => (∑ r : Fin 4, β r) / 2 = d) =
          auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d + 1) := by
        ext β; simp only [Sev, Finset.mem_filter]; omega
      rw [hfib, ← sum_auxDegreeBox_tableHermiteApprox_sq_even a d, Finset.sum_mul,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hsum : (∑ r : Fin 4, β r) / 2 = d := by
        have := (Finset.mem_filter.mp hβ).2; omega
      rw [hsum]
    · simp [hak]
  have hod_sum :
      (∑ β ∈ auxDegreeBox,
        (tableHermiteApprox (2 * a + 1, β)) ^ 2 *
          (pengPreprocessorPoly ^ (2 * a + 1) * (-Polynomial.X) ^ (∑ r : Fin 4, β r)).coeff (2 * k + 1)) =
      (if a ≤ k then (exactBandPolyOdd 0 633 a * pengCompressedPoly ^ (2 * a + 1)).coeff (k - a) else 0) := by
    have hvan : ∀ β ∈ auxDegreeBox,
        (tableHermiteApprox (2 * a + 1, β)) ^ 2 *
          (pengPreprocessorPoly ^ (2 * a + 1) * (-Polynomial.X) ^ (∑ r : Fin 4, β r)).coeff (2 * k + 1) =
        if a ≤ k ∧ (∑ r : Fin 4, β r) % 2 = 0 ∧ (∑ r : Fin 4, β r) / 2 ≤ k - a then
          (tableHermiteApprox (2 * a + 1, β)) ^ 2 *
            (pengCompressedPoly ^ (2 * a + 1)).coeff ((k - a) - (∑ r : Fin 4, β r) / 2)
        else 0 := by
      intro β _
      by_cases hmod : (∑ r : Fin 4, β r) % 2 = 0
      · have hev_pow : (-1 : ℝ) ^ (∑ r : Fin 4, β r) = 1 :=
          Even.neg_one_pow (Nat.even_iff.mpr hmod)
        rw [pengPower_mul_neg_X_pow_coeff, hev_pow]
        set d := (∑ r : Fin 4, β r) / 2
        have hB : ∑ r : Fin 4, β r = 2 * d := by omega
        by_cases hcond : a ≤ k ∧ d ≤ k - a
        · have hle : (2 * a + 1) + 2 * d ≤ 2 * k + 1 := by omega
          have hev_diff : (2 * k + 1 - ((2 * a + 1) + 2 * d)) % 2 = 0 := by omega
          have hdiv_diff : (2 * k + 1 - ((2 * a + 1) + 2 * d)) / 2 = (k - a) - d := by omega
          rw [hB]
          simp only [hcond.1, hcond.2, hmod, hle, hev_diff, hdiv_diff, and_self, ↓reduceIte]
          ring
        · have hnot : ¬ ((2 * a + 1) + 2 * d ≤ 2 * k + 1 ∧
              (2 * k + 1 - ((2 * a + 1) + 2 * d)) % 2 = 0) := by omega
          rw [hB]
          have hnotCond : ¬ (a ≤ k ∧ (2 * d) % 2 = 0 ∧ d ≤ k - a) := by omega
          simp [hnot, hnotCond]
      · have hev : Even ((2 * a + 1) + ∑ r : Fin 4, β r) := by
          rw [Nat.even_iff]; omega
        rw [tableHermiteApprox_eq_zero_of_even hev, zero_pow two_ne_zero, zero_mul]
        simp [hmod]
    rw [Finset.sum_congr rfl hvan]
    by_cases hak : a ≤ k
    · simp only [hak, true_and, ↓reduceIte, ← Finset.sum_filter]
      set Sod := auxDegreeBox.filter
        (fun β => (∑ r : Fin 4, β r) % 2 = 0 ∧ (∑ r : Fin 4, β r) / 2 ≤ k - a)
      have hmaps : ∀ β ∈ Sod, (∑ r : Fin 4, β r) / 2 ∈ Finset.range (k - a + 1) := by
        intro β hβ
        have := (Finset.mem_filter.mp hβ).2.2
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun d e => (exactBandPolyOdd 0 633 a).coeff d * (pengCompressedPoly ^ (2 * a + 1)).coeff e)]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_le : d ≤ k - a := by rw [Finset.mem_range] at hd; omega
      have hfib : Sod.filter (fun β => (∑ r : Fin 4, β r) / 2 = d) =
          auxDegreeBox.filter (fun β => ∑ r : Fin 4, β r = 2 * d) := by
        ext β; simp only [Sod, Finset.mem_filter]; omega
      rw [hfib, ← sum_auxDegreeBox_tableHermiteApprox_sq_odd a d, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β hβ => ?_
      have hsum : (∑ r : Fin 4, β r) / 2 = d := by
        have := (Finset.mem_filter.mp hβ).2; omega
      rw [hsum]
    · simp [hak]
  rw [hev_sum, hod_sum]
  split_ifs <;> ring

/-! ## Section B: Exact Integer Sequence Specification and Packed Modular Radix Calculus -/

@[simp] lemma natCasesOn_eta {α : Type} (e : ℕ) (k : ℕ → α) :
    Nat.casesOn (motive := fun _ => α) e (k 0) (fun p => k (Nat.succ p)) = k e := by
  cases e <;> rfl

@[simp] lemma boolCasesOn_eta {α : Type} (e : Bool) (k : Bool → α) :
    Bool.casesOn (motive := fun _ => α) e (k false) (k true) = k e := by
  cases e <;> rfl

lemma boolCasesOn_eq_ite {α : Type} (c : Bool) (f t : α) :
    Bool.casesOn (motive := fun _ => α) c f t = if c = true then t else f := by
  cases c <;> rfl

open Lean Meta Elab Tactic in
private partial def evalSmallClosedNatOpt (e : Expr) : Option Nat :=
  if e.hasFVar || e.hasMVar then none
  else match (e.rawNatLit? <|> e.nat?) with
  | some n => some n
  | none =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``Nat.zero && args.isEmpty then some 0
    else if fn.isConstOf ``Nat.succ && args.size == 1 then
      (· + 1) <$> evalSmallClosedNatOpt args[0]!
    else if (fn.isConstOf ``HAdd.hAdd && args.size == 6) then do
      let a ← evalSmallClosedNatOpt args[4]!
      let b ← evalSmallClosedNatOpt args[5]!
      some (a + b)
    else if (fn.isConstOf ``Nat.add && args.size == 2) then do
      let a ← evalSmallClosedNatOpt args[0]!
      let b ← evalSmallClosedNatOpt args[1]!
      some (a + b)
    else if (fn.isConstOf ``HSub.hSub && args.size == 6) then do
      let a ← evalSmallClosedNatOpt args[4]!
      let b ← evalSmallClosedNatOpt args[5]!
      some (a - b)
    else if (fn.isConstOf ``Nat.sub && args.size == 2) then do
      let a ← evalSmallClosedNatOpt args[0]!
      let b ← evalSmallClosedNatOpt args[1]!
      some (a - b)
    else if (fn.isConstOf ``HMul.hMul && args.size == 6) then do
      let a ← evalSmallClosedNatOpt args[4]!
      let b ← evalSmallClosedNatOpt args[5]!
      some (a * b)
    else if (fn.isConstOf ``Nat.mul && args.size == 2) then do
      let a ← evalSmallClosedNatOpt args[0]!
      let b ← evalSmallClosedNatOpt args[1]!
      some (a * b)
    else none

open Lean Meta Elab Tactic in
private def isBigClosedExpExpr (exp : Expr) : Bool :=
  if exp.hasFVar || exp.hasMVar then false
  else match evalSmallClosedNatOpt exp with
  | some n => decide (512 ≤ n)
  | none => true

open Lean Meta Elab Tactic in
private partial def exprHasBigPowOrShift (e : Expr) : Bool :=
  let hit : Bool :=
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``HPow.hPow && args.size == 6 then isBigClosedExpExpr args[5]!
    else if fn.isConstOf ``Nat.pow && args.size == 2 then isBigClosedExpExpr args[1]!
    else if fn.isConstOf ``HShiftLeft.hShiftLeft && args.size == 6 then isBigClosedExpExpr args[5]!
    else if fn.isConstOf ``Nat.shiftLeft && args.size == 2 then isBigClosedExpExpr args[1]!
    else false
  if hit then true
  else match e with
  | .app f a => exprHasBigPowOrShift f || exprHasBigPowOrShift a
  | .lam _ t b _ => exprHasBigPowOrShift t || exprHasBigPowOrShift b
  | .forallE _ t b _ => exprHasBigPowOrShift t || exprHasBigPowOrShift b
  | .letE _ t v b _ => exprHasBigPowOrShift t || exprHasBigPowOrShift v || exprHasBigPowOrShift b
  | .mdata _ b => exprHasBigPowOrShift b
  | .proj _ _ b => exprHasBigPowOrShift b
  | _ => false

open Lean Meta Elab Tactic in
elab "omega_safe" : tactic => withMainContext do
  let mut goal ← getMainGoal
  let mdeclInit ← goal.getDecl
  for ldeclOpt in mdeclInit.lctx.decls.toList.reverse do
    if let some ldecl := ldeclOpt then
      if !ldecl.isImplementationDetail && ldecl.isLet then
        if let some v := ldecl.value? then
          if exprHasBigPowOrShift v then
            let gBefore := goal
            goal ← goal.tryClear ldecl.fvarId
            if goal == gBefore then
              try
                goal ← goal.clearValue ldecl.fvarId
              catch _ => pure ()
  let mdeclCur ← goal.getDecl
  for ldeclOpt in mdeclCur.lctx.decls.toList.reverse do
    if let some ldecl := ldeclOpt then
      if !ldecl.isImplementationDetail && !ldecl.isLet then
        if exprHasBigPowOrShift ldecl.type then
          goal ← goal.tryClear ldecl.fvarId
  replaceMainGoal [goal]
  evalTactic (← `(tactic| omega))

private theorem soundNatRecConstLit {α : Type} (e : Nat) (k : Nat → α) :
    @Nat.rec (fun _ => α) (k 0) (fun p _ => k (Nat.succ p)) e = k e := by
  cases e <;> rfl

private theorem soundNatCasesConstLit {α : Type} (e : Nat) (k : Nat → α) :
    @Nat.casesOn (fun _ => α) e (k 0) (fun p => k (Nat.succ p)) = k e := by
  cases e <;> rfl

private theorem boolRecConstSound {α : Type} (b : Bool) (k : Bool → α) :
    @Bool.rec (fun _ => α) (k false) (k true) b = k b := by
  cases b <;> rfl

private theorem soundNatRecConstZero {α : Type} (e : Nat) (k : Nat → α) :
    @Nat.rec (fun _ => α) (k Nat.zero) (fun p _ => k (Nat.succ p)) e = k e := by
  cases e <;> rfl

private theorem soundNatCasesConstZero {α : Type} (e : Nat) (k : Nat → α) :
    @Nat.casesOn (fun _ => α) e (k Nat.zero) (fun p => k (Nat.succ p)) = k e := by
  cases e <;> rfl

open Lean Meta Elab Tactic in
private def matchStrictLetPreSound (e : Expr) : Option (Expr × Expr) :=
  match e with
  | Expr.letE _ _ kVal body _ =>
    let fn := body.getAppFn
    let args := body.getAppArgs
    if args.size != 4 then none
    else if fn.isConstOf ``Nat.casesOn then
      let motive := args[0]!
      let target := args[1]!
      let zBranch := args[2]!
      let sBranch := args[3]!
      if motive.hasLooseBVars || target.hasLooseBVars then none
      else match motive, zBranch, sBranch with
      | Expr.lam _ _ α _, Expr.app (Expr.bvar 0) zArg, Expr.lam _ _ (Expr.app (Expr.bvar 1) (Expr.app succFn (Expr.bvar 0))) _ =>
        if α.hasLooseBVars || !succFn.isConstOf ``Nat.succ then none
        else if zArg.isConstOf ``Nat.zero then
          some (kVal.beta #[target], mkApp3 (mkConst ``soundNatCasesConstZero) α target kVal)
        else if zArg.nat? == some 0 || zArg.rawNatLit? == some 0 then
          some (kVal.beta #[target], mkApp3 (mkConst ``soundNatCasesConstLit) α target kVal)
        else none
      | _, _, _ => none
    else if fn.isConstOf ``Nat.rec then
      let motive := args[0]!
      let zBranch := args[1]!
      let sBranch := args[2]!
      let target := args[3]!
      if motive.hasLooseBVars || target.hasLooseBVars then none
      else match motive, zBranch, sBranch with
      | Expr.lam _ _ α _, Expr.app (Expr.bvar 0) zArg, Expr.lam _ _ (Expr.lam _ _ (Expr.app (Expr.bvar 2) (Expr.app succFn (Expr.bvar 1))) _) _ =>
        if α.hasLooseBVars || !succFn.isConstOf ``Nat.succ then none
        else if zArg.isConstOf ``Nat.zero then
          some (kVal.beta #[target], mkApp3 (mkConst ``soundNatRecConstZero) α target kVal)
        else if zArg.nat? == some 0 || zArg.rawNatLit? == some 0 then
          some (kVal.beta #[target], mkApp3 (mkConst ``soundNatRecConstLit) α target kVal)
        else none
      | _, _, _ => none
    else if fn.isConstOf ``Bool.casesOn then
      let motive := args[0]!
      let target := args[1]!
      let fBranch := args[2]!
      let tBranch := args[3]!
      if motive.hasLooseBVars || target.hasLooseBVars then none
      else match motive, fBranch, tBranch with
      | Expr.lam _ _ α _, Expr.app (Expr.bvar 0) fArg, Expr.app (Expr.bvar 0) tArg =>
        if α.hasLooseBVars || !fArg.isConstOf ``Bool.false || !tArg.isConstOf ``Bool.true then none
        else some (kVal.beta #[target], mkApp3 (mkConst ``boolCasesOn_eta) α target kVal)
      | _, _, _ => none
    else if fn.isConstOf ``Bool.rec then
      let motive := args[0]!
      let fBranch := args[1]!
      let tBranch := args[2]!
      let target := args[3]!
      if motive.hasLooseBVars || target.hasLooseBVars then none
      else match motive, fBranch, tBranch with
      | Expr.lam _ _ α _, Expr.app (Expr.bvar 0) fArg, Expr.app (Expr.bvar 0) tArg =>
        if α.hasLooseBVars || !fArg.isConstOf ``Bool.false || !tArg.isConstOf ``Bool.true then none
        else some (kVal.beta #[target], mkApp3 (mkConst ``boolRecConstSound) α target kVal)
      | _, _, _ => none
    else none
  | _ => none

open Lean Meta Elab Tactic in
elab "elim_nat_strict_sound" : tactic => withMainContext do
  let goal ← getMainGoal
  let tgt ← instantiateMVars (← goal.getType)
  let ctx ← Simp.mkContext (config := { zeta := true, beta := true, zetaDelta := false, iota := false, proj := false, eta := false })
  let res ← Simp.main tgt ctx (methods := {
    pre := fun e => do
      if let some (rhs, prf) := matchStrictLetPreSound e then
        return .visit { expr := rhs, proof? := some prf }
      return .continue
    post := fun e => do
      let fn := e.getAppFn
      if fn.isConstOf ``Nat.rec then
        let args := e.getAppArgs
        if args.size == 4 then
          let motive := args[0]!
          let zVal := args[1]!
          let stepFn := args[2]!
          let target := args[3]!
          if let Expr.lam _ _ body _ := motive then
            if !body.hasLooseBVars then
              let α := body
              let kFn? : Option Expr ← lambdaTelescope stepFn fun xs bodyInst => do
                if xs.size != 2 then return none
                let pFVar := xs[0]!
                let ihFVar := xs[1]!
                if bodyInst.containsFVar ihFVar.fvarId! then return none
                withLocalDeclD `xVal (mkConst ``Nat) fun xFVar => do
                  let succP := mkApp (mkConst ``Nat.succ) pFVar
                  let replaced ← kabstract bodyInst succP
                  if replaced.containsFVar pFVar.fvarId! then return none
                  let kBody := replaced.instantiate1 xFVar
                  some <$> mkLambdaFVars #[xFVar] kBody
              if let some kFn := kFn? then
                let kZero := kFn.beta #[mkNatLit 0]
                if (← isDefEq zVal kZero) then
                  let rhs := kFn.beta #[target]
                  return .visit { expr := rhs, proof? := some (mkApp3 (mkConst ``soundNatRecConstLit) α target kFn) }
      if fn.isConstOf ``Nat.casesOn then
        let args := e.getAppArgs
        if args.size == 4 then
          let motive := args[0]!
          let target := args[1]!
          let zVal := args[2]!
          let stepFn := args[3]!
          if let Expr.lam _ _ body _ := motive then
            if !body.hasLooseBVars then
              let α := body
              let kFn? : Option Expr ← lambdaTelescope stepFn fun xs bodyInst => do
                if xs.size != 1 then return none
                let pFVar := xs[0]!
                withLocalDeclD `xVal (mkConst ``Nat) fun xFVar => do
                  let succP := mkApp (mkConst ``Nat.succ) pFVar
                  let replaced ← kabstract bodyInst succP
                  if replaced.containsFVar pFVar.fvarId! then return none
                  let kBody := replaced.instantiate1 xFVar
                  some <$> mkLambdaFVars #[xFVar] kBody
              if let some kFn := kFn? then
                let kZero := kFn.beta #[mkNatLit 0]
                if (← isDefEq zVal kZero) then
                  let rhs := kFn.beta #[target]
                  return .visit { expr := rhs, proof? := some (mkApp3 (mkConst ``soundNatCasesConstLit) α target kFn) }
      return .continue
  })
  let finalGoal ← applySimpResultToTarget goal tgt res.1
  replaceMainGoal [finalGoal]

lemma signedTermStep_eq (s : Bool) (v a m : ℕ) :
    Nat.casesOn (motive := fun _ => ℕ) v a
      (fun _ => Bool.casesOn (motive := fun _ => ℕ) s (a + v * m) (a - v * m)) =
    Bool.casesOn (motive := fun _ => ℕ) s (a + v * m) (a - v * m) := by
  cases v <;> cases s <;> simp

lemma intShrFloor_unique (sh : ℕ) (c q : ℤ)
    (hlo : 0 ≤ c - ((2 ^ sh : ℕ) : ℤ) * q)
    (hhi : c - ((2 ^ sh : ℕ) : ℤ) * q < ((2 ^ sh : ℕ) : ℤ)) :
    intShrFloor sh c = q := by
  obtain ⟨hflo, hfhi⟩ := intShrFloor_bounds sh c
  set S : ℤ := ((2 ^ sh : ℕ) : ℤ)
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : intShrFloor sh c + 1 ≤ q := by omega_safe
    have hm : S ≤ S * (q - intShrFloor sh c) := by nlinarith
    linarith
  · have hge : q + 1 ≤ intShrFloor sh c := by omega_safe
    have hm : S ≤ S * (intShrFloor sh c - q) := by nlinarith
    linarith

lemma intShrFloor_round_abs_sub_le (sh : ℕ) (hsh : 0 < sh) (c : ℤ) :
    |((2 ^ sh : ℕ) : ℤ) * intShrFloor sh (c + ((2 ^ (sh - 1) : ℕ) : ℤ)) - c| ≤
      ((2 ^ (sh - 1) : ℕ) : ℤ) := by
  obtain ⟨hlo, hhi⟩ := intShrFloor_bounds sh (c + ((2 ^ (sh - 1) : ℕ) : ℤ))
  have hpow : ((2 ^ sh : ℕ) : ℤ) = 2 * ((2 ^ (sh - 1) : ℕ) : ℤ) := by
    have : 2 ^ sh = 2 * 2 ^ (sh - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hsh, pow_succ, mul_comm]
    exact_mod_cast this
  rw [abs_le]
  constructor <;> linarith

lemma intShrFloor_mul_abs_le (sh : ℕ) (c : ℤ) :
    ((2 ^ sh : ℕ) : ℤ) * |intShrFloor sh c| ≤ |c| + (((2 ^ sh : ℕ) : ℤ) - 1) := by
  obtain ⟨hlo, hhi⟩ := intShrFloor_bounds sh c
  set S : ℤ := ((2 ^ sh : ℕ) : ℤ)
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hS_abs : |S| = S := abs_of_pos hS_pos
  rw [← hS_abs, ← abs_mul]
  rcases le_or_gt 0 (S * intShrFloor sh c) with hnn | hneg
  · rw [abs_of_nonneg hnn]
    have hc_nn : 0 ≤ c := by linarith
    rw [abs_of_nonneg hc_nn]
    linarith
  · rw [abs_of_neg hneg]
    have hc_neg : c < 0 := by linarith
    rw [abs_of_neg hc_neg]
    omega_safe

/-- Integer table lookups (`2^32`-scaled). -/
def innerEvenInt (n r : ℕ) : ℤ := packed36Coeff (allInnerEvenRows36.getD n 0) r
def innerOddInt (n r : ℕ) : ℤ := packed36Coeff (allInnerOddRows36.getD n 0) r
def outerUeInt (a q : ℕ) : ℤ := packed36Coeff (uePackedRows36.getD a 0) q
def outerUoInt (a q : ℕ) : ℤ := packed36Coeff (uoPackedRows36.getD a 0) q
def outerVeInt (q n : ℕ) : ℤ := packed36Coeff (vePackedCols36.getD n 0) q
def outerVoInt (q n : ℕ) : ℤ := packed36Coeff (voPackedCols36.getD n 0) q

/-- Quantized `2^54`-scaled coefficients of `pengCompressedPoly`. -/
def pengQuantSeq (k : ℕ) : ℤ := mkPengQ1Scaled54.getD k 0

/-- Cauchy convolution of two integer sequences. -/
def cauchySeq (f g : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ d ∈ Finset.range (k + 1), f d * g (k - d)

/-- Monomial degree shift `u^s * f(u)` on integer sequences. -/
def shiftSeq (s : ℕ) (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  if s ≤ k then f (k - s) else 0

lemma cauchySeq_eq_filter_product (K : ℕ) (f g : ℕ → ℤ) {k : ℕ} (hk : k < K) :
    (∑ ij ∈ (Finset.range K ×ˢ Finset.range K).filter (fun ij => ij.1 + ij.2 = k),
      f ij.1 * g ij.2) = cauchySeq f g k := by
  unfold cauchySeq
  refine Finset.sum_bij (fun ij _ => ij.1) ?_ ?_ ?_ ?_
  · intro ij hij
    have heq := (Finset.mem_filter.mp hij).2
    rw [Finset.mem_range]; omega_safe
  · intro ijA hA ijB hB hfst
    have eA := (Finset.mem_filter.mp hA).2
    have eB := (Finset.mem_filter.mp hB).2
    ext
    · exact hfst
    · omega_safe
  · intro d hd
    rw [Finset.mem_range] at hd
    refine ⟨(d, k - d), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega_safe
  · intro ij hij
    have heq := (Finset.mem_filter.mp hij).2
    have h2 : ij.2 = k - ij.1 := by omega_safe
    rw [h2]

lemma sum_abs_cauchySeq_le (K : ℕ) (f g : ℕ → ℤ) :
    (∑ k ∈ Finset.range K, |cauchySeq f g k|) ≤
      (∑ i ∈ Finset.range K, |f i|) * (∑ j ∈ Finset.range K, |g j|) := by
  have hpt : ∀ k ∈ Finset.range K,
      |cauchySeq f g k| ≤
        ∑ ij ∈ (Finset.range K ×ˢ Finset.range K).filter (fun ij => ij.1 + ij.2 = k),
          |f ij.1| * |g ij.2| := by
    intro k hk
    rw [← cauchySeq_eq_filter_product K f g (Finset.mem_range.mp hk)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun ij _ => abs_mul _ _
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  rw [Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    intro ij hij
    rw [Finset.mem_biUnion] at hij
    rcases hij with ⟨_, _, hmem⟩
    exact (Finset.mem_filter.mp hmem).1
  · intro kA _ kB _ hne
    rw [Finset.disjoint_left]
    intro ij hA hB
    have eA := (Finset.mem_filter.mp hA).2
    have eB := (Finset.mem_filter.mp hB).2
    omega_safe

/-- Fixed-point `2^54`-scaled Hadamard sequences (`intShrFloor 10` of `2^64`-scaled products). -/
def hadEvenIntSeq (nA nB k : ℕ) : ℤ :=
  if k < 1472 then intShrFloor 10 (innerEvenInt nA k * innerEvenInt nB k) else 0

def hadOddIntSeq (nA nB k : ℕ) : ℤ :=
  if k < 1472 then intShrFloor 10 (innerOddInt nA k * innerOddInt nB k) else 0

/-- Fixed-point `2^54`-scaled 4D quartic even-`j` sequence (`mEv` in `innerPairs128`). -/
def quarticEvenIntSeq (nA nB : ℕ) : ℕ → ℤ :=
  let aS := hadEvenIntSeq nA nB
  let dS := hadOddIntSeq nA nB
  let aSq := fun k => intShrFloor 54 (cauchySeq aS aS k)
  let dSq := fun k => intShrFloor 54 (cauchySeq dS dS k)
  let adPr := fun k => intShrFloor 54 (cauchySeq aS dS k)
  let sumAD := fun k => aSq k + shiftSeq 1 dSq k
  let wt : ℤ := if nB = nA then 4 else 8
  fun k => intShrFloor 54 (wt * cauchySeq adPr sumAD k)

/-- Fixed-point `2^54`-scaled 4D quartic odd-`j` sequence (`mOd` in `innerPairs128`). -/
def quarticOddIntSeq (nA nB : ℕ) : ℕ → ℤ :=
  let aS := hadEvenIntSeq nA nB
  let dS := hadOddIntSeq nA nB
  let aSq := fun k => intShrFloor 54 (cauchySeq aS aS k)
  let dSq := fun k => intShrFloor 54 (cauchySeq dS dS k)
  let sumAD := fun k => aSq k + shiftSeq 1 dSq k
  let sSq := cauchySeq sumAD sumAD
  let pSq := cauchySeq aSq (shiftSeq 1 dSq)
  let wt : ℤ := if nB = nA then 1 else 2
  fun k => intShrFloor 54 (wt * (sSq k + 4 * pSq k))

/-- Fixed-point `2^54`-scaled row-accumulated vectors (`tE54` and `tO54` in `buildRows128`). -/
def rowVecEvenIntSeq (nA q k : ℕ) : ℤ :=
  intShrFloor 32 (∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k)

def rowVecOddIntSeq (nA q k : ℕ) : ℤ :=
  intShrFloor 32 (∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k)

/-- Fixed-point `2^54`-scaled outer matrix entries (`dotWeight104Shr10`). -/
def outerMatEvenInt (a nA : ℕ) : ℤ :=
  intShrFloor 10 (∑ q ∈ Finset.range 104, outerUeInt a q * outerVeInt q nA)

def outerMatOddInt (a nA : ℕ) : ℤ :=
  intShrFloor 10 (∑ q ∈ Finset.range 104, outerUoInt a q * outerVoInt q nA)

/-- Fixed-point `2^54`-scaled inner products (`pEv54` and `pOd54` in `sumRowsAtA128`). -/
def rowDotEvenIntSeq (a nA k : ℕ) : ℤ :=
  intShrFloor 32 (∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k)

def rowDotOddIntSeq (a nA k : ℕ) : ℤ :=
  intShrFloor 32 (∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k)

/-- Fixed-point `2^54`-scaled mini-band polynomials (`bEv54` and `bOd54` in `sumRowsAtA128`). -/
def bandEvenIntSeq (nLo count a k : ℕ) : ℤ :=
  intShrFloor 54 (∑ r ∈ Finset.range count,
    outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k)

def bandOddIntSeq (nLo count a k : ℕ) : ℤ :=
  intShrFloor 54 (∑ r ∈ Finset.range count,
    outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k)

/-- Fixed-point `2^54`-scaled polynomial powers `curEvQ` (`2a`) and `curOdK` (`2a + 1`). -/
def quantPengPowSeq : ℕ → ℕ → ℤ
  | 0, k => if k = 0 then ((2 ^ 54 : ℕ) : ℤ) else 0
  | j + 1, k => intShrFloor 54 (cauchySeq (quantPengPowSeq j) pengQuantSeq k + ((2 ^ 53 : ℕ) : ℤ))

/-- Fixed-point `2^108`-scaled mini-band total output sequence (`computeMiniBandAll128 nLo count`). -/
def miniBandIntSeq (nLo count k : ℕ) : ℤ :=
  ∑ a ∈ Finset.range 1472,
    (shiftSeq a (cauchySeq (bandOddIntSeq nLo count a) (quantPengPowSeq (2 * a + 1))) k -
     shiftSeq a (cauchySeq (bandEvenIntSeq nLo count a) (quantPengPowSeq (2 * a))) k)

/-! ### Packed `128`-Bit Modular Radix Predicate (`PackedMod`) -/

/-- `z : ℕ` packs integer limbs `c 0, …, c (K - 1)` in signed radix `2^128` modulo `2^(K * 128)`. -/
def PackedMod (K z : ℕ) (c : ℕ → ℤ) : Prop :=
  (((2 ^ (K * 128) : ℕ) : ℤ)) ∣
    ((z : ℤ) - ∑ k ∈ Finset.range K, c k * ((2 ^ 128 : ℕ) : ℤ) ^ k)

lemma packedMod_zero (K : ℕ) : PackedMod K 0 (fun _ => 0) := by
  unfold PackedMod; simp

lemma packedMod_initSlack {K : ℕ} (hK : K ≤ 1472) :
    PackedMod K ((1 <<< (1472 * 128)) <<< 68) (fun _ => 0) := by
  unfold PackedMod
  simp only [zero_mul, Finset.sum_const_zero, sub_zero, Nat.shiftLeft_eq, one_mul]
  have hpow : (1472 * 128 + 68) = K * 128 + ((1472 - K) * 128 + 68) := by omega_safe
  have hm : 2 ^ (1472 * 128) * 2 ^ 68 = 2 ^ (1472 * 128 + 68) := (pow_add 2 _ _).symm
  rw [hm, hpow, pow_add, Nat.cast_mul]
  exact dvd_mul_right _ _

lemma packedMod_congr {K z : ℕ} {c c' : ℕ → ℤ}
    (h : PackedMod K z c) (heq : ∀ k < K, c k = c' k) :
    PackedMod K z c' := by
  unfold PackedMod at h ⊢
  have hsum : (∑ k ∈ Finset.range K, c k * ((2 ^ 128 : ℕ) : ℤ) ^ k) =
      ∑ k ∈ Finset.range K, c' k * ((2 ^ 128 : ℕ) : ℤ) ^ k :=
    Finset.sum_congr rfl fun k hk => by rw [heq k (Finset.mem_range.mp hk)]
  rwa [← hsum]

lemma nat_and_sub_dvd_pow (z B : ℕ) :
    (((2 ^ B : ℕ) : ℤ)) ∣ ((z : ℤ) - ((z &&& (2 ^ B - 1) : ℕ) : ℤ)) := by
  rw [nat_and_two_pow_sub_one]
  refine ⟨((z / 2 ^ B : ℕ) : ℤ), ?_⟩
  have hdiv := Nat.div_add_mod z (2 ^ B)
  have hdiv_z : ((2 ^ B : ℕ) : ℤ) * ((z / 2 ^ B : ℕ) : ℤ) + ((z % 2 ^ B : ℕ) : ℤ) = (z : ℤ) := by
    exact_mod_cast hdiv
  linarith

lemma packedMod_mask {K z : ℕ} {c : ℕ → ℤ} (h : PackedMod K z c) :
    PackedMod K (z &&& (2 ^ (K * 128) - 1)) c := by
  unfold PackedMod at h ⊢
  have h1 := nat_and_sub_dvd_pow z (K * 128)
  have heq : (((z &&& (2 ^ (K * 128) - 1) : ℕ) : ℤ) -
      ∑ k ∈ Finset.range K, c k * ((2 ^ 128 : ℕ) : ℤ) ^ k) =
      ((z : ℤ) - ∑ k ∈ Finset.range K, c k * ((2 ^ 128 : ℕ) : ℤ) ^ k) -
        ((z : ℤ) - ((z &&& (2 ^ (K * 128) - 1) : ℕ) : ℤ)) := by ring
  rw [heq]
  exact dvd_sub h h1

lemma packedMod_of_le {K K' z : ℕ} {c : ℕ → ℤ} (hle : K' ≤ K) (h : PackedMod K z c) :
    PackedMod K' z c := by
  unfold PackedMod at h ⊢
  have hdvd_mod : (((2 ^ (K' * 128) : ℕ) : ℤ)) ∣ (((2 ^ (K * 128) : ℕ) : ℤ)) := by
    have : K * 128 = K' * 128 + (K - K') * 128 := by omega_safe
    rw [this, pow_add, Nat.cast_mul]
    exact dvd_mul_right _ _
  have hsplit : Finset.range K = Finset.range K' ∪ Finset.Ico K' K := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega_safe
  have hdisj : Disjoint (Finset.range K') (Finset.Ico K' K) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega_safe
  have htail : (((2 ^ (K' * 128) : ℕ) : ℤ)) ∣
      ∑ k ∈ Finset.Ico K' K, c k * ((2 ^ 128 : ℕ) : ℤ) ^ k := by
    refine Finset.dvd_sum fun k hk => ?_
    have hk_ge : K' ≤ k := (Finset.mem_Ico.mp hk).1
    have hpow : ((2 ^ 128 : ℕ) : ℤ) ^ k =
        (((2 ^ (K' * 128) : ℕ) : ℤ)) * ((2 ^ 128 : ℕ) : ℤ) ^ (k - K') := by
      rw [← Nat.cast_pow, ← pow_mul, ← Nat.cast_pow, ← pow_mul, ← Nat.cast_mul, ← pow_add]
      congr 2; omega_safe
    rw [hpow, ← mul_assoc, mul_comm (c k), mul_assoc]
    exact dvd_mul_right _ _
  have h1 := dvd_trans hdvd_mod h
  rw [hsplit, Finset.sum_union hdisj] at h1
  have heq : ((z : ℤ) - ∑ k ∈ Finset.range K', c k * ((2 ^ 128 : ℕ) : ℤ) ^ k) =
      ((z : ℤ) - (∑ k ∈ Finset.range K', c k * ((2 ^ 128 : ℕ) : ℤ) ^ k +
        ∑ k ∈ Finset.Ico K' K, c k * ((2 ^ 128 : ℕ) : ℤ) ^ k)) +
      (∑ k ∈ Finset.Ico K' K, c k * ((2 ^ 128 : ℕ) : ℤ) ^ k) := by ring
  rw [heq]
  exact dvd_add h1 htail

lemma packedMod_shrink {K K' z : ℕ} {c : ℕ → ℤ} (hle : K' ≤ K) (h : PackedMod K z c) :
    PackedMod K' (z &&& (2 ^ (K' * 128) - 1)) c :=
  packedMod_mask (packedMod_of_le hle h)

lemma packedMod_add {K zA zB : ℕ} {cA cB : ℕ → ℤ}
    (hA : PackedMod K zA cA) (hB : PackedMod K zB cB) :
    PackedMod K (zA + zB) (fun k => cA k + cB k) := by
  unfold PackedMod at hA hB ⊢
  have hsum : (∑ k ∈ Finset.range K, (cA k + cB k) * ((2 ^ 128 : ℕ) : ℤ) ^ k) =
      (∑ k ∈ Finset.range K, cA k * ((2 ^ 128 : ℕ) : ℤ) ^ k) +
        (∑ k ∈ Finset.range K, cB k * ((2 ^ 128 : ℕ) : ℤ) ^ k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => add_mul _ _ _
  rw [hsum, Nat.cast_add]
  have heq : ((zA : ℤ) + (zB : ℤ) -
      ((∑ k ∈ Finset.range K, cA k * ((2 ^ 128 : ℕ) : ℤ) ^ k) +
       (∑ k ∈ Finset.range K, cB k * ((2 ^ 128 : ℕ) : ℤ) ^ k))) =
      ((zA : ℤ) - ∑ k ∈ Finset.range K, cA k * ((2 ^ 128 : ℕ) : ℤ) ^ k) +
      ((zB : ℤ) - ∑ k ∈ Finset.range K, cB k * ((2 ^ 128 : ℕ) : ℤ) ^ k) := by ring
  rw [heq]
  exact dvd_add hA hB

lemma packedMod_add_signed_mul {K acc x mag : ℕ} {neg : Bool} {cAcc cX : ℕ → ℤ}
    (hAcc : PackedMod K acc cAcc) (hX : PackedMod K x cX)
    (hno_underflow : neg = true → mag * x ≤ acc) :
    PackedMod K (Bool.casesOn (motive := fun _ => ℕ) neg (acc + mag * x) (acc - mag * x))
      (fun k => cAcc k + (if neg = true then -(mag : ℤ) else (mag : ℤ)) * cX k) := by
  unfold PackedMod at hAcc hX ⊢
  cases neg with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul]
      have hsum : (∑ k ∈ Finset.range K, (cAcc k + (mag : ℤ) * cX k) * ((2 ^ 128 : ℕ) : ℤ) ^ k) =
          (∑ k ∈ Finset.range K, cAcc k * ((2 ^ 128 : ℕ) : ℤ) ^ k) +
            (mag : ℤ) * (∑ k ∈ Finset.range K, cX k * ((2 ^ 128 : ℕ) : ℤ) ^ k) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      have heq : ((acc : ℤ) + (mag : ℤ) * (x : ℤ) -
          ((∑ k ∈ Finset.range K, cAcc k * ((2 ^ 128 : ℕ) : ℤ) ^ k) +
           (mag : ℤ) * (∑ k ∈ Finset.range K, cX k * ((2 ^ 128 : ℕ) : ℤ) ^ k))) =
          ((acc : ℤ) - ∑ k ∈ Finset.range K, cAcc k * ((2 ^ 128 : ℕ) : ℤ) ^ k) +
          (mag : ℤ) * ((x : ℤ) - ∑ k ∈ Finset.range K, cX k * ((2 ^ 128 : ℕ) : ℤ) ^ k) := by ring
      rw [heq]
      exact dvd_add hAcc (dvd_mul_of_dvd_right hX _)
  | true =>
      simp only [↓reduceIte, Nat.cast_sub (hno_underflow rfl), Nat.cast_mul]
      have hsum : (∑ k ∈ Finset.range K, (cAcc k + -(mag : ℤ) * cX k) * ((2 ^ 128 : ℕ) : ℤ) ^ k) =
          (∑ k ∈ Finset.range K, cAcc k * ((2 ^ 128 : ℕ) : ℤ) ^ k) -
            (mag : ℤ) * (∑ k ∈ Finset.range K, cX k * ((2 ^ 128 : ℕ) : ℤ) ^ k) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum]
      have heq : ((acc : ℤ) - (mag : ℤ) * (x : ℤ) -
          ((∑ k ∈ Finset.range K, cAcc k * ((2 ^ 128 : ℕ) : ℤ) ^ k) -
           (mag : ℤ) * (∑ k ∈ Finset.range K, cX k * ((2 ^ 128 : ℕ) : ℤ) ^ k))) =
          ((acc : ℤ) - ∑ k ∈ Finset.range K, cAcc k * ((2 ^ 128 : ℕ) : ℤ) ^ k) -
          (mag : ℤ) * ((x : ℤ) - ∑ k ∈ Finset.range K, cX k * ((2 ^ 128 : ℕ) : ℤ) ^ k) := by ring
      rw [heq]
      exact dvd_sub hAcc (dvd_mul_of_dvd_right hX _)

lemma packedMod_shiftLeft_scalar {K z sh : ℕ} {c : ℕ → ℤ} (h : PackedMod K z c) :
    PackedMod K (z <<< sh) (fun k => ((2 ^ sh : ℕ) : ℤ) * c k) := by
  unfold PackedMod at h ⊢
  rw [Nat.shiftLeft_eq, Nat.cast_mul]
  have hsum : (∑ k ∈ Finset.range K, (((2 ^ sh : ℕ) : ℤ) * c k) * ((2 ^ 128 : ℕ) : ℤ) ^ k) =
      ((2 ^ sh : ℕ) : ℤ) * ∑ k ∈ Finset.range K, c k * ((2 ^ 128 : ℕ) : ℤ) ^ k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum]
  have heq : (z : ℤ) * ((2 ^ sh : ℕ) : ℤ) -
      ((2 ^ sh : ℕ) : ℤ) * (∑ k ∈ Finset.range K, c k * ((2 ^ 128 : ℕ) : ℤ) ^ k) =
      ((2 ^ sh : ℕ) : ℤ) * ((z : ℤ) - ∑ k ∈ Finset.range K, c k * ((2 ^ 128 : ℕ) : ℤ) ^ k) := by
    ring
  rw [heq]
  exact dvd_mul_of_dvd_right h _

lemma packedMod_shift_limbs {N a z : ℕ} {c : ℕ → ℤ} (ha : a ≤ N)
    (h : PackedMod (N - a) z c) :
    PackedMod N (z <<< (a * 128)) (shiftSeq a c) := by
  unfold PackedMod at h ⊢
  rw [Nat.shiftLeft_eq, Nat.cast_mul]
  have hsplit : Finset.range N = Finset.range a ∪ Finset.Ico a N := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega_safe
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a N) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega_safe
  have hlow : ∑ k ∈ Finset.range a, shiftSeq a c k * ((2 ^ 128 : ℕ) : ℤ) ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    unfold shiftSeq
    have : ¬ (a ≤ k) := not_le.mpr (Finset.mem_range.mp hk)
    simp [this]
  have hhigh : (∑ k ∈ Finset.Ico a N, shiftSeq a c k * ((2 ^ 128 : ℕ) : ℤ) ^ k) =
      (((2 ^ (a * 128) : ℕ) : ℤ)) *
        ∑ m ∈ Finset.range (N - a), c m * ((2 ^ 128 : ℕ) : ℤ) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega_safe
    · intro kA hA kB hB heq; rw [Finset.mem_Ico] at hA hB; omega_safe
    · intro m hm; rw [Finset.mem_range] at hm
      refine ⟨a + m, ?_, by omega_safe⟩
      rw [Finset.mem_Ico]; omega_safe
    · intro k hk
      have hak : a ≤ k := (Finset.mem_Ico.mp hk).1
      unfold shiftSeq
      simp only [hak, ↓reduceIte]
      have hpow : ((2 ^ 128 : ℕ) : ℤ) ^ k =
          (((2 ^ (a * 128) : ℕ) : ℤ)) * ((2 ^ 128 : ℕ) : ℤ) ^ (k - a) := by
        rw [← Nat.cast_pow, ← pow_mul, ← Nat.cast_pow, ← pow_mul, ← Nat.cast_mul, ← pow_add]
        congr 2; omega_safe
      rw [hpow]; ring
  rw [hsplit, Finset.sum_union hdisj, hlow, zero_add, hhigh]
  have hmod : (((2 ^ (N * 128) : ℕ) : ℤ)) =
      (((2 ^ (a * 128) : ℕ) : ℤ)) * (((2 ^ ((N - a) * 128) : ℕ) : ℤ)) := by
    rw [← Nat.cast_mul, ← pow_add]; congr 2; omega_safe
  rw [hmod]
  have heq : (z : ℤ) * (((2 ^ (a * 128) : ℕ) : ℤ)) -
      (((2 ^ (a * 128) : ℕ) : ℤ)) * (∑ m ∈ Finset.range (N - a), c m * ((2 ^ 128 : ℕ) : ℤ) ^ m) =
      (((2 ^ (a * 128) : ℕ) : ℤ)) *
        ((z : ℤ) - ∑ m ∈ Finset.range (N - a), c m * ((2 ^ 128 : ℕ) : ℤ) ^ m) := by ring
  rw [heq]
  exact mul_dvd_mul_left _ h

lemma packedMod_mul {K zA zB : ℕ} {cA cB : ℕ → ℤ}
    (hA : PackedMod K zA cA) (hB : PackedMod K zB cB) :
    PackedMod K (zA * zB) (cauchySeq cA cB) := by
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · unfold PackedMod; simp
  · unfold PackedMod at hA hB ⊢
    set B : ℤ := ((2 ^ 128 : ℕ) : ℤ)
    set M : ℤ := ((2 ^ (K * 128) : ℕ) : ℤ)
    set SA : ℤ := ∑ i ∈ Finset.range K, cA i * B ^ i
    set SB : ℤ := ∑ j ∈ Finset.range K, cB j * B ^ j
    have hdvd_prod : M ∣ ((zA * zB : ℕ) : ℤ) - SA * SB := by
      have hid : ((zA * zB : ℕ) : ℤ) - SA * SB =
          ((zA : ℤ) - SA) * (zB : ℤ) + SA * ((zB : ℤ) - SB) := by push_cast; ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left hA _) (dvd_mul_of_dvd_right hB _)
    have hcauchy := sum_radix_mul_eq_cauchy B K K cA cB hK_pos hK_pos
    have hsplit : Finset.range (K + K - 1) = Finset.range K ∪ Finset.Ico K (K + K - 1) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega_safe
    have hdisj : Disjoint (Finset.range K) (Finset.Ico K (K + K - 1)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega_safe
    rw [hsplit, Finset.sum_union hdisj] at hcauchy
    have hlow : (∑ k ∈ Finset.range K,
        (∑ ij ∈ (Finset.range K ×ˢ Finset.range K).filter (fun ij => ij.1 + ij.2 = k),
          cA ij.1 * cB ij.2) * B ^ k) =
        ∑ k ∈ Finset.range K, cauchySeq cA cB k * B ^ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [cauchySeq_eq_filter_product K cA cB (Finset.mem_range.mp hk)]
    rw [hlow] at hcauchy
    have hhigh : M ∣ ∑ k ∈ Finset.Ico K (K + K - 1),
        (∑ ij ∈ (Finset.range K ×ˢ Finset.range K).filter (fun ij => ij.1 + ij.2 = k),
          cA ij.1 * cB ij.2) * B ^ k := by
      refine Finset.dvd_sum fun k hk => ?_
      have hk_ge : K ≤ k := (Finset.mem_Ico.mp hk).1
      have hpow : B ^ k = M * B ^ (k - K) := by
        dsimp only [B, M]
        rw [← Nat.cast_pow, ← pow_mul, ← Nat.cast_pow, ← pow_mul, ← Nat.cast_mul, ← pow_add]
        congr 2; omega_safe
      rw [hpow, ← mul_assoc, mul_comm _ M, mul_assoc]
      exact dvd_mul_right _ _
    have heq : ((zA * zB : ℕ) : ℤ) - ∑ k ∈ Finset.range K, cauchySeq cA cB k * B ^ k =
        (((zA * zB : ℕ) : ℤ) - SA * SB) +
        (∑ k ∈ Finset.Ico K (K + K - 1),
          (∑ ij ∈ (Finset.range K ×ˢ Finset.range K).filter (fun ij => ij.1 + ij.2 = k),
            cA ij.1 * cB ij.2) * B ^ k) := by
      dsimp only [SA, SB]; rw [hcauchy]; ring
    rw [heq]
    exact dvd_add hdvd_prod hhigh

lemma packedMod_sub_mod {K acc subVal : ℕ} {cAcc cSub : ℕ → ℤ}
    (hAcc : PackedMod K acc cAcc) (hSub : PackedMod K subVal cSub)
    (hsub_lt : subVal ≤ 2 ^ (K * 128)) :
    PackedMod K ((acc + (2 ^ (K * 128) - subVal)) &&& (2 ^ (K * 128) - 1))
      (fun k => cAcc k - cSub k) := by
  apply packedMod_mask
  unfold PackedMod at hAcc hSub ⊢
  rw [Nat.cast_add, Nat.cast_sub hsub_lt]
  have hsum : (∑ k ∈ Finset.range K, (cAcc k - cSub k) * ((2 ^ 128 : ℕ) : ℤ) ^ k) =
      (∑ k ∈ Finset.range K, cAcc k * ((2 ^ 128 : ℕ) : ℤ) ^ k) -
        (∑ k ∈ Finset.range K, cSub k * ((2 ^ 128 : ℕ) : ℤ) ^ k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => sub_mul _ _ _
  rw [hsum]
  set M : ℤ := ((2 ^ (K * 128) : ℕ) : ℤ)
  have heq : ((acc : ℤ) + (M - (subVal : ℤ)) -
      ((∑ k ∈ Finset.range K, cAcc k * ((2 ^ 128 : ℕ) : ℤ) ^ k) -
       (∑ k ∈ Finset.range K, cSub k * ((2 ^ 128 : ℕ) : ℤ) ^ k))) =
      M + ((acc : ℤ) - ∑ k ∈ Finset.range K, cAcc k * ((2 ^ 128 : ℕ) : ℤ) ^ k) -
      ((subVal : ℤ) - ∑ k ∈ Finset.range K, cSub k * ((2 ^ 128 : ℕ) : ℤ) ^ k) := by ring
  rw [heq]
  exact dvd_sub (dvd_add (dvd_refl M) hAcc) hSub

/-- Master SWAR parallel floor/round shift soundness on `K` `128`-bit limbs (`sh ≤ 125`):
handles `shr54_poly128` (`sh = 54, rHalfVal = 0`), `shr32_poly128` (`sh = 32, rHalfVal = 0`),
and `step_poly_q54` (`sh = 54, rHalfVal = 2^53`). -/
lemma packedMod_shrGeneral {K sh rHalfVal x : ℕ} {c : ℕ → ℤ}
    (hK_pos : 0 < K) (hK_le : K ≤ 1472)
    (hsh_pos : 0 < sh) (hsh_le : sh ≤ 125)
    (hrHalf : rHalfVal < 2 ^ 126)
    (hx : PackedMod K x c)
    (hbd : ∀ k < K, -((2 ^ 126 : ℕ) : ℤ) ≤ c k ∧
      c k + (rHalfVal : ℤ) < ((2 ^ 126 : ℕ) : ℤ)) :
    let mK := 2 ^ (K * 128) - 1
    let bK := repLimbMask K 128 (2 ^ 126)
    let rK := repLimbMask K 128 rHalfVal
    let kpK := repLimbMask K 128 (2 ^ (128 - sh) - 1)
    let adK := (2 ^ (K * 128) - repLimbMask K 128 (2 ^ (126 - sh))) &&& mK
    let u := ((x &&& mK) + bK) &&& mK
    PackedMod K (((((u + rK) >>> sh) &&& kpK) + adK) &&& mK)
      (fun k => intShrFloor sh (c k + (rHalfVal : ℤ))) := by
  intro mK bK rK kpK adK u
  set M : ℕ := 2 ^ (K * 128)
  have hK_lt : K < 65536 := by omega_safe
  have hb_lt : 2 ^ 126 < 2 ^ 128 := by decide
  have hr_lt : rHalfVal < 2 ^ 128 := lt_trans hrHalf hb_lt
  -- Step 1: `u = ∑_{k < K} (2^126 + c k).toNat * (2^128)^k`:
  let dBase : ℕ → ℕ := fun k => ((((2 ^ 126 : ℕ) : ℤ) + c k)).toNat
  have hdBase_cast : ∀ k < K, (dBase k : ℤ) = ((2 ^ 126 : ℕ) : ℤ) + c k := by
    intro k hk
    exact Int.toNat_of_nonneg (by have := (hbd k hk).1; linarith)
  have hdBase_lt : ∀ k < K, dBase k < 2 ^ 128 := by
    intro k hk
    have hhi := (hbd k hk).2
    have hlt_z : (dBase k : ℤ) < ((2 ^ 128 : ℕ) : ℤ) := by
      rw [hdBase_cast k hk]
      have h2 : (2 : ℤ) * ((2 ^ 126 : ℕ) : ℤ) < ((2 ^ 128 : ℕ) : ℤ) := by norm_num
      linarith
    exact_mod_cast hlt_z
  set targetU : ℕ := ∑ k ∈ Finset.range K, dBase k * (2 ^ 128) ^ k
  have htargetU_lt : targetU < M := sum_lt_pow_mul 128 K dBase hdBase_lt
  have hu_lt : u < M := by
    dsimp only [u, mK, M]
    rw [nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have hbK_eq : bK = ∑ k ∈ Finset.range K, (2 ^ 126) * (2 ^ 128) ^ k :=
    repLimbMask_eq_sum K 128 (2 ^ 126) hK_lt hb_lt
  have hu_eq : u = targetU := by
    have hdvd_u : (M : ℤ) ∣ ((u : ℤ) - (targetU : ℤ)) := by
      have h1 : PackedMod K u (fun k => ((2 ^ 126 : ℕ) : ℤ) + c k) := by
        have hb_mod : PackedMod K bK (fun _ => ((2 ^ 126 : ℕ) : ℤ)) := by
          unfold PackedMod
          rw [hbK_eq, Nat.cast_sum]
          simp only [Nat.cast_mul, Nat.cast_pow, sub_self, dvd_zero]
        have hadd := packedMod_mask (packedMod_add (packedMod_mask hx) hb_mod)
        exact packedMod_congr hadd (fun k _ => add_comm _ _)
      unfold PackedMod at h1
      have ht_cast : (targetU : ℤ) =
          ∑ k ∈ Finset.range K, (((2 ^ 126 : ℕ) : ℤ) + c k) * ((2 ^ 128 : ℕ) : ℤ) ^ k := by
        dsimp only [targetU]
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Nat.cast_mul, Nat.cast_pow, hdBase_cast k (Finset.mem_range.mp hk)]
      rwa [← ht_cast] at h1
    rcases hdvd_u with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have : (M : ℤ) * q ≤ -(M : ℤ) := by
          have : q ≤ -1 := by omega_safe
          nlinarith [(by positivity : (0 : ℤ) < (M : ℤ))]
        have : (targetU : ℤ) < (M : ℤ) := by exact_mod_cast htargetU_lt
        have : (0 : ℤ) ≤ (u : ℤ) := Nat.cast_nonneg _
        linarith
      · have : (M : ℤ) ≤ (M : ℤ) * q := by
          have : 1 ≤ q := by omega_safe
          nlinarith [(by positivity : (0 : ℤ) < (M : ℤ))]
        have : (u : ℤ) < (M : ℤ) := by exact_mod_cast hu_lt
        have : (0 : ℤ) ≤ (targetU : ℤ) := Nat.cast_nonneg _
        linarith
    subst hq0
    have : (u : ℤ) = (targetU : ℤ) := by linarith
    exact_mod_cast this
  -- Step 2: `u + rK = ∑_{k < K} (dBase k + rHalfVal) * (2^128)^k` with each limb `< 2^127 < 2^128`:
  have hrK_eq : rK = ∑ k ∈ Finset.range K, rHalfVal * (2 ^ 128) ^ k :=
    repLimbMask_eq_sum K 128 rHalfVal hK_lt hr_lt
  let dFull : ℕ → ℕ := fun k => dBase k + rHalfVal
  have hdFull_lt : ∀ k < K, dFull k < 2 ^ 128 := by
    intro k hk
    have hhi := (hbd k hk).2
    have hlt_z : (dFull k : ℤ) < ((2 ^ 128 : ℕ) : ℤ) := by
      dsimp only [dFull]
      rw [Nat.cast_add, hdBase_cast k hk]
      have h2 : (2 : ℤ) * ((2 ^ 126 : ℕ) : ℤ) < ((2 ^ 128 : ℕ) : ℤ) := by norm_num
      linarith
    exact_mod_cast hlt_z
  have hur_eq : u + rK = ∑ k ∈ Finset.range K, dFull k * (2 ^ 128) ^ k := by
    rw [hu_eq, hrK_eq]
    dsimp only [targetU, dFull]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => (Nat.add_mul _ _ _).symm
  -- Step 3: Apply `swarParallelShr_eq_sum K 128 sh`:
  have hshr := swarParallelShr_eq_sum K 128 sh hK_lt (by omega_safe) dFull hdFull_lt
  rw [hur_eq]
  change PackedMod K
    ((((((∑ k ∈ Finset.range K, dFull k * (2 ^ 128) ^ k) >>> sh) &&&
        repLimbMask K 128 (2 ^ (128 - sh) - 1)) + adK) &&& mK)) _
  rw [hshr]
  -- Step 4: Identify `(dFull k / 2^sh : ℤ) = 2^(126 - sh) + intShrFloor sh (c k + rHalfVal)`:
  have hquot : ∀ k < K,
      ((dFull k / 2 ^ sh : ℕ) : ℤ) =
        ((2 ^ (126 - sh) : ℕ) : ℤ) + intShrFloor sh (c k + (rHalfVal : ℤ)) := by
    intro k hk
    have hdiv := Nat.div_add_mod (dFull k) (2 ^ sh)
    have hdiv_z : ((2 ^ sh : ℕ) : ℤ) * ((dFull k / 2 ^ sh : ℕ) : ℤ) +
        ((dFull k % 2 ^ sh : ℕ) : ℤ) = (dFull k : ℤ) := by
      exact_mod_cast hdiv
    have hcast_full : (dFull k : ℤ) =
        ((2 ^ sh : ℕ) : ℤ) * ((2 ^ (126 - sh) : ℕ) : ℤ) + (c k + (rHalfVal : ℤ)) := by
      dsimp only [dFull]
      rw [Nat.cast_add, hdBase_cast k hk]
      have hpow : 2 ^ sh * 2 ^ (126 - sh) = 2 ^ 126 := by
        rw [← pow_add]; congr 1; omega_safe
      have hpow_z : ((2 ^ sh : ℕ) : ℤ) * ((2 ^ (126 - sh) : ℕ) : ℤ) = ((2 ^ 126 : ℕ) : ℤ) := by
        exact_mod_cast hpow
      linarith
    have hmod_nn : (0 : ℤ) ≤ ((dFull k % 2 ^ sh : ℕ) : ℤ) := Nat.cast_nonneg _
    have hmod_lt : ((dFull k % 2 ^ sh : ℕ) : ℤ) < ((2 ^ sh : ℕ) : ℤ) := by
      exact_mod_cast Nat.mod_lt (dFull k) (by positivity)
    have huniq := intShrFloor_unique sh (c k + (rHalfVal : ℤ))
      (((dFull k / 2 ^ sh : ℕ) : ℤ) - ((2 ^ (126 - sh) : ℕ) : ℤ))
      (by linarith) (by linarith)
    linarith
  -- Step 5: Subtract `repLimbMask K 128 (2^(126 - sh))` modulo `M`:
  set subRep := repLimbMask K 128 (2 ^ (126 - sh))
  have hafter_lt : 2 ^ (126 - sh) < 2 ^ 128 :=
    Nat.pow_lt_pow_right (by decide) (by omega_safe)
  have hsubRep_eq : subRep = ∑ k ∈ Finset.range K, (2 ^ (126 - sh)) * (2 ^ 128) ^ k :=
    repLimbMask_eq_sum K 128 (2 ^ (126 - sh)) hK_lt hafter_lt
  have hsubRep_lt : subRep ≤ M :=
    le_of_lt (by rw [hsubRep_eq]; exact sum_lt_pow_mul 128 K _ (fun _ _ => hafter_lt))
  have h1 : PackedMod K (∑ k ∈ Finset.range K, (dFull k / 2 ^ sh) * (2 ^ 128) ^ k)
      (fun k => ((2 ^ (126 - sh) : ℕ) : ℤ) + intShrFloor sh (c k + (rHalfVal : ℤ))) := by
    unfold PackedMod
    rw [Nat.cast_sum]
    have hs : (∑ x ∈ Finset.range K, (((dFull x / 2 ^ sh) * (2 ^ 128) ^ x : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range K,
          (((2 ^ (126 - sh) : ℕ) : ℤ) + intShrFloor sh (c k + (rHalfVal : ℤ))) *
            ((2 ^ 128 : ℕ) : ℤ) ^ k := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.cast_mul, Nat.cast_pow, hquot k (Finset.mem_range.mp hk)]
    rw [hs, sub_self]
    exact dvd_zero _
  have h2 : PackedMod K subRep (fun _ => ((2 ^ (126 - sh) : ℕ) : ℤ)) := by
    unfold PackedMod
    rw [hsubRep_eq, Nat.cast_sum]
    simp only [Nat.cast_mul, Nat.cast_pow, sub_self, dvd_zero]
  have hadK_mod : PackedMod K adK (fun k => -((2 ^ (126 - sh) : ℕ) : ℤ)) := by
    have h0 := packedMod_sub_mod (packedMod_zero K) h2 hsubRep_lt
    simp only [zero_add, zero_sub] at h0
    exact h0
  have hcomb := packedMod_mask (packedMod_add h1 hadK_mod)
  exact packedMod_congr hcomb (fun k _ => by ring)

/-! ### Specializations of `packedMod_shrGeneral` and Integer Headroom Bounds -/

lemma sub_repLimbMask_and_eq (K afterBit : ℕ) (hK_pos : 0 < K) (hK_le : K ≤ 1472)
    (hafter : afterBit < 128) :
    ((2 ^ (K * 128) - repLimbMask K 128 (2 ^ afterBit)) &&& (2 ^ (K * 128) - 1)) =
      2 ^ (K * 128) - repLimbMask K 128 (2 ^ afterBit) := by
  rw [nat_and_two_pow_sub_one]
  apply Nat.mod_eq_of_lt
  have hlt : 2 ^ afterBit < 2 ^ 128 := Nat.pow_lt_pow_right (by decide) hafter
  have hrep := repLimbMask_eq_sum K 128 (2 ^ afterBit) (by omega_safe) hlt
  have hpos : 0 < repLimbMask K 128 (2 ^ afterBit) := by
    rw [hrep]
    rcases K with _ | K'
    · omega_safe
    · rw [Finset.sum_range_succ']
      positivity
  exact Nat.sub_lt (by positivity) hpos

lemma packedMod_shrFloor {K sh x : ℕ} {c : ℕ → ℤ}
    (hK_pos : 0 < K) (hK_le : K ≤ 1472)
    (hsh_pos : 0 < sh) (hsh_le : sh ≤ 125)
    (hx : PackedMod K x c)
    (hbd : ∀ k < K, |c k| < ((2 ^ 126 : ℕ) : ℤ)) :
    let mK := 2 ^ (K * 128) - 1
    let bK := repLimbMask K 128 (2 ^ 126)
    let kpK := repLimbMask K 128 (2 ^ (128 - sh) - 1)
    let adRaw := 2 ^ (K * 128) - repLimbMask K 128 (2 ^ (126 - sh))
    PackedMod K ((((((((x &&& mK) + bK) &&& mK) >>> sh) &&& kpK) + adRaw) &&& mK))
      (fun k => intShrFloor sh (c k)) ∧
    PackedMod K ((((((((x &&& mK) + bK) &&& mK) >>> sh) &&& kpK) + (adRaw &&& mK)) &&& mK))
      (fun k => intShrFloor sh (c k)) := by
  intro mK bK kpK adRaw
  have hbd' : ∀ k < K, -((2 ^ 126 : ℕ) : ℤ) ≤ c k ∧ c k + (0 : ℤ) < ((2 ^ 126 : ℕ) : ℤ) := by
    intro k hk
    have := abs_lt.mp (hbd k hk)
    exact ⟨le_of_lt this.1, by linarith⟩
  have hgen := packedMod_shrGeneral hK_pos hK_le hsh_pos hsh_le (rHalfVal := 0)
    (by decide) hx hbd'
  have hr0 : repLimbMask K 128 0 = 0 := by
    rw [repLimbMask_eq_sum K 128 0 (by omega_safe) (by decide)]
    simp
  simp only [hr0, Nat.add_zero, Int.ofNat_zero, add_zero] at hgen
  have had_eq : (adRaw &&& mK) = adRaw :=
    sub_repLimbMask_and_eq K (126 - sh) hK_pos hK_le (by omega_safe)
  refine ⟨?_, hgen⟩
  rwa [had_eq] at hgen

lemma packedMod_shrRound {K x : ℕ} {c : ℕ → ℤ}
    (hK_pos : 0 < K) (hK_le : K ≤ 1472)
    (hx : PackedMod K x c)
    (hbd : ∀ k < K, |c k| < ((2 ^ 125 : ℕ) : ℤ)) :
    let mK := 2 ^ (K * 128) - 1
    let bK := repLimbMask K 128 (2 ^ 126)
    let rK := repLimbMask K 128 (2 ^ 53)
    let kpK := repLimbMask K 128 (2 ^ 74 - 1)
    let adRaw := 2 ^ (K * 128) - repLimbMask K 128 (2 ^ 72)
    let u := ((x &&& mK) + bK) &&& mK
    PackedMod K (((((u + rK) >>> 54) &&& kpK) + adRaw) &&& mK)
      (fun k => intShrFloor 54 (c k + ((2 ^ 53 : ℕ) : ℤ))) ∧
    PackedMod K (((((u + rK) >>> 54) &&& kpK) + (adRaw &&& mK)) &&& mK)
      (fun k => intShrFloor 54 (c k + ((2 ^ 53 : ℕ) : ℤ))) := by
  intro mK bK rK kpK adRaw u
  have hbd' : ∀ k < K, -((2 ^ 126 : ℕ) : ℤ) ≤ c k ∧
      c k + ((2 ^ 53 : ℕ) : ℤ) < ((2 ^ 126 : ℕ) : ℤ) := by
    intro k hk
    have := abs_lt.mp (hbd k hk)
    have hpow : ((2 ^ 125 : ℕ) : ℤ) + ((2 ^ 53 : ℕ) : ℤ) < ((2 ^ 126 : ℕ) : ℤ) := by norm_num
    exact ⟨by linarith, by linarith⟩
  have hgen := packedMod_shrGeneral hK_pos hK_le (sh := 54) (by decide) (by decide)
    (rHalfVal := 2 ^ 53) (by decide) hx hbd'
  have had_eq : (adRaw &&& mK) = adRaw :=
    sub_repLimbMask_and_eq K 72 hK_pos hK_le (by decide)
  refine ⟨?_, hgen⟩
  rwa [had_eq] at hgen

lemma innerInt_sq_sum_le {n : ℕ} (hn : n < 633) :
    (∑ r ∈ Finset.range 1472, (innerEvenInt n r ^ 2 + innerOddInt n r ^ 2)) ≤
      ((2 ^ 64 : ℕ) : ℤ) := by
  have hreal := sum_sq_norm_innerQuantComplex_le_one hn
  have hsplit :
      (∑ k ∈ Finset.range 2944, ‖innerQuantComplex n k‖ ^ 2) =
        ((∑ r ∈ Finset.range 1472, (innerEvenInt n r ^ 2 + innerOddInt n r ^ 2) : ℤ) : ℝ) /
          (2 : ℝ) ^ 64 := by
    have hind : ∀ m : ℕ,
        (∑ k ∈ Finset.range (2 * m), ‖innerQuantComplex n k‖ ^ 2) =
          ∑ r ∈ Finset.range m,
            (‖innerQuantComplex n (2 * r)‖ ^ 2 + ‖innerQuantComplex n (2 * r + 1)‖ ^ 2) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega_safe,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          ring
    rw [show (2944 : ℕ) = 2 * 1472 from rfl, hind 1472, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hev : ‖innerQuantComplex n (2 * r)‖ ^ 2 = (innerEvenInt n r : ℝ) ^ 2 / (2 : ℝ) ^ 64 := by
      unfold innerQuantComplex innerQuantEven innerEvenInt
      have hm : (2 * r) % 2 = 0 := by omega_safe
      have hd : (2 * r) / 2 = r := by omega_safe
      simp only [hm, hd, ↓reduceIte, Complex.norm_real, sq_abs]
      ring
    have hod : ‖innerQuantComplex n (2 * r + 1)‖ ^ 2 = (innerOddInt n r : ℝ) ^ 2 / (2 : ℝ) ^ 64 := by
      unfold innerQuantComplex innerQuantOdd innerOddInt
      have hm : (2 * r + 1) % 2 ≠ 0 := by omega_safe
      have hd : (2 * r + 1) / 2 = r := by omega_safe
      simp only [hm, hd, ↓reduceIte, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, sq_abs]
      ring
    rw [hev, hod, Int.cast_add, Int.cast_pow, Int.cast_pow]
    ring
  rw [hsplit, div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)] at hreal
  have hcast : ((∑ r ∈ Finset.range 1472, (innerEvenInt n r ^ 2 + innerOddInt n r ^ 2) : ℤ) : ℝ) ≤
      (((2 ^ 64 : ℕ) : ℤ) : ℝ) := by
    refine hreal.trans (le_of_eq ?_)
    norm_num
  exact_mod_cast hcast

lemma abs_innerInt_le {n r : ℕ} (hn : n < 633) (hr : r < 1472) :
    |innerEvenInt n r| ≤ ((2 ^ 32 : ℕ) : ℤ) ∧
      |innerOddInt n r| ≤ ((2 ^ 32 : ℕ) : ℤ) := by
  have hsum := innerInt_sq_sum_le hn
  have hterm : innerEvenInt n r ^ 2 + innerOddInt n r ^ 2 ≤ ((2 ^ 64 : ℕ) : ℤ) := by
    refine (Finset.single_le_sum (fun i _ => ?_) (Finset.mem_range.mpr hr)).trans hsum
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hev_sq : |innerEvenInt n r| ^ 2 ≤ (((2 ^ 32 : ℕ) : ℤ)) ^ 2 := by
    rw [sq_abs]
    have : (((2 ^ 32 : ℕ) : ℤ)) ^ 2 = ((2 ^ 64 : ℕ) : ℤ) := by norm_num
    nlinarith [sq_nonneg (innerOddInt n r)]
  have hod_sq : |innerOddInt n r| ^ 2 ≤ (((2 ^ 32 : ℕ) : ℤ)) ^ 2 := by
    rw [sq_abs]
    have : (((2 ^ 32 : ℕ) : ℤ)) ^ 2 = ((2 ^ 64 : ℕ) : ℤ) := by norm_num
    nlinarith [sq_nonneg (innerEvenInt n r)]
  constructor
  · nlinarith [abs_nonneg (innerEvenInt n r)]
  · nlinarith [abs_nonneg (innerOddInt n r)]

lemma sum_abs_innerInt_mul_le {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    (∑ r ∈ Finset.range 1472,
      (|innerEvenInt nA r * innerEvenInt nB r| + |innerOddInt nA r * innerOddInt nB r|)) ≤
      ((2 ^ 64 : ℕ) : ℤ) := by
  have hsumA := innerInt_sq_sum_le hA
  have hsumB := innerInt_sq_sum_le hB
  have h2 : 2 * (∑ r ∈ Finset.range 1472,
      (|innerEvenInt nA r * innerEvenInt nB r| + |innerOddInt nA r * innerOddInt nB r|)) ≤
      (∑ r ∈ Finset.range 1472, (innerEvenInt nA r ^ 2 + innerOddInt nA r ^ 2)) +
      (∑ r ∈ Finset.range 1472, (innerEvenInt nB r ^ 2 + innerOddInt nB r ^ 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [abs_mul, abs_mul]
    nlinarith [sq_abs (innerEvenInt nA r), sq_abs (innerEvenInt nB r),
      sq_abs (innerOddInt nA r), sq_abs (innerOddInt nB r),
      sq_nonneg (|innerEvenInt nA r| - |innerEvenInt nB r|),
      sq_nonneg (|innerOddInt nA r| - |innerOddInt nB r|)]
  linarith

lemma sum_abs_hadIntSeq_le {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    (∑ k ∈ Finset.range 1472, |hadEvenIntSeq nA nB k|) ≤ ((2 ^ 54 : ℕ) : ℤ) + 1472 ∧
    (∑ k ∈ Finset.range 1472, |hadOddIntSeq nA nB k|) ≤ ((2 ^ 54 : ℕ) : ℤ) + 1472 := by
  have hmul := sum_abs_innerInt_mul_le hA hB
  have hev_mul : (∑ k ∈ Finset.range 1472, |innerEvenInt nA k * innerEvenInt nB k|) ≤
      ((2 ^ 64 : ℕ) : ℤ) := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans hmul
    linarith [abs_nonneg (innerOddInt nA k * innerOddInt nB k)]
  have hod_mul : (∑ k ∈ Finset.range 1472, |innerOddInt nA k * innerOddInt nB k|) ≤
      ((2 ^ 64 : ℕ) : ℤ) := by
    refine (Finset.sum_le_sum fun k _ => ?_).trans hmul
    linarith [abs_nonneg (innerEvenInt nA k * innerEvenInt nB k)]
  constructor
  · have hscaled : ((2 ^ 10 : ℕ) : ℤ) * (∑ k ∈ Finset.range 1472, |hadEvenIntSeq nA nB k|) ≤
        (∑ k ∈ Finset.range 1472, |innerEvenInt nA k * innerEvenInt nB k|) +
          1472 * (((2 ^ 10 : ℕ) : ℤ) - 1) := by
      rw [Finset.mul_sum]
      have h1 : (1472 : ℤ) * (((2 ^ 10 : ℕ) : ℤ) - 1) =
          ∑ _k ∈ Finset.range 1472, (((2 ^ 10 : ℕ) : ℤ) - 1) := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      unfold hadEvenIntSeq
      simp only [Finset.mem_range.mp hk, ↓reduceIte]
      exact intShrFloor_mul_abs_le 10 _
    have h64 : ((2 ^ 64 : ℕ) : ℤ) + 1472 * (((2 ^ 10 : ℕ) : ℤ) - 1) <
        ((2 ^ 10 : ℕ) : ℤ) * (((2 ^ 54 : ℕ) : ℤ) + 1473) := by norm_num
    omega_safe
  · have hscaled : ((2 ^ 10 : ℕ) : ℤ) * (∑ k ∈ Finset.range 1472, |hadOddIntSeq nA nB k|) ≤
        (∑ k ∈ Finset.range 1472, |innerOddInt nA k * innerOddInt nB k|) +
          1472 * (((2 ^ 10 : ℕ) : ℤ) - 1) := by
      rw [Finset.mul_sum]
      have h1 : (1472 : ℤ) * (((2 ^ 10 : ℕ) : ℤ) - 1) =
          ∑ _k ∈ Finset.range 1472, (((2 ^ 10 : ℕ) : ℤ) - 1) := by simp
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      unfold hadOddIntSeq
      simp only [Finset.mem_range.mp hk, ↓reduceIte]
      exact intShrFloor_mul_abs_le 10 _
    have h64 : ((2 ^ 64 : ℕ) : ℤ) + 1472 * (((2 ^ 10 : ℕ) : ℤ) - 1) <
        ((2 ^ 10 : ℕ) : ℤ) * (((2 ^ 54 : ℕ) : ℤ) + 1473) := by norm_num
    omega_safe

lemma sum_abs_intShrFloor_seq_le (K sh : ℕ) (f : ℕ → ℤ) {B : ℤ}
    (hsum : (∑ k ∈ Finset.range K, |f k|) ≤ B) :
    ((2 ^ sh : ℕ) : ℤ) * (∑ k ∈ Finset.range K, |intShrFloor sh (f k)|) ≤
      B + (K : ℤ) * (((2 ^ sh : ℕ) : ℤ) - 1) := by
  rw [Finset.mul_sum]
  have hK : (K : ℤ) * (((2 ^ sh : ℕ) : ℤ) - 1) =
      ∑ _k ∈ Finset.range K, (((2 ^ sh : ℕ) : ℤ) - 1) := by simp
  rw [hK, ← Finset.sum_add_distrib]
  exact (Finset.sum_le_sum fun k _ => intShrFloor_mul_abs_le sh (f k)).trans
    (add_le_add_right hsum _)

lemma abs_term_le_sum_range {K k : ℕ} (f : ℕ → ℤ) (hk : k < K) :
    |f k| ≤ ∑ i ∈ Finset.range K, |f i| :=
  Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk)

lemma sum_abs_shiftSeq_one_le (K : ℕ) (f : ℕ → ℤ) :
    (∑ k ∈ Finset.range K, |shiftSeq 1 f k|) ≤ ∑ k ∈ Finset.range K, |f k| := by
  rcases K with _ | K'
  · simp
  · rw [Finset.sum_range_succ']
    have h0 : |shiftSeq 1 f 0| = 0 := by simp [shiftSeq]
    rw [h0, add_zero]
    have heq : (∑ k ∈ Finset.range K', |shiftSeq 1 f (k + 1)|) =
        ∑ k ∈ Finset.range K', |f k| := by
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold shiftSeq
      have : 1 ≤ k + 1 := by omega_safe
      simp [this]
    rw [heq]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ K')) (fun _ _ _ => abs_nonneg _)

lemma quarticIntSeq_headroom_and_bounds {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    let aS := hadEvenIntSeq nA nB
    let dS := hadOddIntSeq nA nB
    let aSq := fun k => intShrFloor 54 (cauchySeq aS aS k)
    let dSq := fun k => intShrFloor 54 (cauchySeq dS dS k)
    let adPr := fun k => intShrFloor 54 (cauchySeq aS dS k)
    let sumAD := fun k => aSq k + shiftSeq 1 dSq k
    let wtEv : ℤ := if nB = nA then 4 else 8
    let wtOd : ℤ := if nB = nA then 1 else 2
    (∀ k < 1472, |cauchySeq aS aS k| < ((2 ^ 126 : ℕ) : ℤ)) ∧
    (∀ k < 1472, |cauchySeq dS dS k| < ((2 ^ 126 : ℕ) : ℤ)) ∧
    (∀ k < 1472, |cauchySeq aS dS k| < ((2 ^ 126 : ℕ) : ℤ)) ∧
    (∀ k < 1472, |wtEv * cauchySeq adPr sumAD k| < ((2 ^ 126 : ℕ) : ℤ)) ∧
    (∀ k < 1472, |wtOd * (cauchySeq sumAD sumAD k + 4 * cauchySeq aSq (shiftSeq 1 dSq) k)| <
      ((2 ^ 126 : ℕ) : ℤ)) ∧
    (∀ k < 1472, |quarticEvenIntSeq nA nB k| < ((2 ^ 61 : ℕ) : ℤ)) ∧
    (∀ k < 1472, |quarticOddIntSeq nA nB k| < ((2 ^ 61 : ℕ) : ℤ)) := by
  intro aS dS aSq dSq adPr sumAD wtEv wtOd
  obtain ⟨haS_sum, hdS_sum⟩ := sum_abs_hadIntSeq_le hA hB
  set B1 : ℤ := ((2 ^ 54 : ℕ) : ℤ) + 1472
  have haa_sum : (∑ k ∈ Finset.range 1472, |cauchySeq aS aS k|) ≤ B1 * B1 :=
    (sum_abs_cauchySeq_le 1472 aS aS).trans
      (mul_le_mul haS_sum haS_sum (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have hdd_sum : (∑ k ∈ Finset.range 1472, |cauchySeq dS dS k|) ≤ B1 * B1 :=
    (sum_abs_cauchySeq_le 1472 dS dS).trans
      (mul_le_mul hdS_sum hdS_sum (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have had_sum : (∑ k ∈ Finset.range 1472, |cauchySeq aS dS k|) ≤ B1 * B1 :=
    (sum_abs_cauchySeq_le 1472 aS dS).trans
      (mul_le_mul haS_sum hdS_sum (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
  have hB1_sq_lt : B1 * B1 < ((2 ^ 110 : ℕ) : ℤ) := by dsimp only [B1]; norm_num
  have haSq_sum : (∑ k ∈ Finset.range 1472, |aSq k|) < ((2 ^ 55 : ℕ) : ℤ) := by
    have h := sum_abs_intShrFloor_seq_le 1472 54 (cauchySeq aS aS) haa_sum
    have hnum : B1 * B1 + 1472 * (((2 ^ 54 : ℕ) : ℤ) - 1) <
        ((2 ^ 54 : ℕ) : ℤ) * ((2 ^ 55 : ℕ) : ℤ) := by dsimp only [B1]; norm_num
    nlinarith
  have hdSq_sum : (∑ k ∈ Finset.range 1472, |dSq k|) < ((2 ^ 55 : ℕ) : ℤ) := by
    have h := sum_abs_intShrFloor_seq_le 1472 54 (cauchySeq dS dS) hdd_sum
    have hnum : B1 * B1 + 1472 * (((2 ^ 54 : ℕ) : ℤ) - 1) <
        ((2 ^ 54 : ℕ) : ℤ) * ((2 ^ 55 : ℕ) : ℤ) := by dsimp only [B1]; norm_num
    nlinarith
  have hadPr_sum : (∑ k ∈ Finset.range 1472, |adPr k|) < ((2 ^ 55 : ℕ) : ℤ) := by
    have h := sum_abs_intShrFloor_seq_le 1472 54 (cauchySeq aS dS) had_sum
    have hnum : B1 * B1 + 1472 * (((2 ^ 54 : ℕ) : ℤ) - 1) <
        ((2 ^ 54 : ℕ) : ℤ) * ((2 ^ 55 : ℕ) : ℤ) := by dsimp only [B1]; norm_num
    nlinarith
  have hsh_dSq_sum : (∑ k ∈ Finset.range 1472, |shiftSeq 1 dSq k|) < ((2 ^ 55 : ℕ) : ℤ) :=
    lt_of_le_of_lt (sum_abs_shiftSeq_one_le 1472 dSq) hdSq_sum
  have hsumAD_sum : (∑ k ∈ Finset.range 1472, |sumAD k|) < ((2 ^ 56 : ℕ) : ℤ) := by
    have htri : (∑ k ∈ Finset.range 1472, |sumAD k|) ≤
        (∑ k ∈ Finset.range 1472, |aSq k|) + (∑ k ∈ Finset.range 1472, |shiftSeq 1 dSq k|) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ => abs_add_le _ _
    have h2 : ((2 ^ 55 : ℕ) : ℤ) + ((2 ^ 55 : ℕ) : ℤ) = ((2 ^ 56 : ℕ) : ℤ) := by norm_num
    linarith
  have hEv_prod_sum : (∑ k ∈ Finset.range 1472, |cauchySeq adPr sumAD k|) <
      ((2 ^ 111 : ℕ) : ℤ) := by
    have h := sum_abs_cauchySeq_le 1472 adPr sumAD
    have hnnA : 0 ≤ ∑ i ∈ Finset.range 1472, |adPr i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnnB : 0 ≤ ∑ j ∈ Finset.range 1472, |sumAD j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hpow : ((2 ^ 55 : ℕ) : ℤ) * ((2 ^ 56 : ℕ) : ℤ) = ((2 ^ 111 : ℕ) : ℤ) := by norm_num
    nlinarith
  have hsSq_sum : (∑ k ∈ Finset.range 1472, |cauchySeq sumAD sumAD k|) <
      ((2 ^ 112 : ℕ) : ℤ) := by
    have h := sum_abs_cauchySeq_le 1472 sumAD sumAD
    have hnn : 0 ≤ ∑ i ∈ Finset.range 1472, |sumAD i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hpow : ((2 ^ 56 : ℕ) : ℤ) * ((2 ^ 56 : ℕ) : ℤ) = ((2 ^ 112 : ℕ) : ℤ) := by norm_num
    nlinarith
  have hpSq_sum : (∑ k ∈ Finset.range 1472, |cauchySeq aSq (shiftSeq 1 dSq) k|) <
      ((2 ^ 110 : ℕ) : ℤ) := by
    have h := sum_abs_cauchySeq_le 1472 aSq (shiftSeq 1 dSq)
    have hnnA : 0 ≤ ∑ i ∈ Finset.range 1472, |aSq i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hnnB : 0 ≤ ∑ j ∈ Finset.range 1472, |shiftSeq 1 dSq j| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hpow : ((2 ^ 55 : ℕ) : ℤ) * ((2 ^ 55 : ℕ) : ℤ) = ((2 ^ 110 : ℕ) : ℤ) := by norm_num
    nlinarith
  have hwtEv : |wtEv| ≤ 8 := by dsimp only [wtEv]; split_ifs <;> norm_num
  have hwtOd : |wtOd| ≤ 2 := by dsimp only [wtOd]; split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact lt_of_le_of_lt ((abs_term_le_sum_range _ hk).trans haa_sum)
      (lt_trans hB1_sq_lt (by norm_num))
  · intro k hk
    exact lt_of_le_of_lt ((abs_term_le_sum_range _ hk).trans hdd_sum)
      (lt_trans hB1_sq_lt (by norm_num))
  · intro k hk
    exact lt_of_le_of_lt ((abs_term_le_sum_range _ hk).trans had_sum)
      (lt_trans hB1_sq_lt (by norm_num))
  · intro k hk
    rw [abs_mul]
    have h1 := lt_of_le_of_lt (abs_term_le_sum_range _ hk) hEv_prod_sum
    have h2 : (8 : ℤ) * ((2 ^ 111 : ℕ) : ℤ) < ((2 ^ 126 : ℕ) : ℤ) := by norm_num
    nlinarith [abs_nonneg (cauchySeq adPr sumAD k)]
  · intro k hk
    rw [abs_mul]
    have h1 := lt_of_le_of_lt (abs_term_le_sum_range _ hk) hsSq_sum
    have h2 := lt_of_le_of_lt (abs_term_le_sum_range _ hk) hpSq_sum
    have htri := abs_add_le (cauchySeq sumAD sumAD k) (4 * cauchySeq aSq (shiftSeq 1 dSq) k)
    rw [abs_mul, show |(4 : ℤ)| = 4 by norm_num] at htri
    have hnum : (2 : ℤ) * (((2 ^ 112 : ℕ) : ℤ) + 4 * ((2 ^ 110 : ℕ) : ℤ)) <
        ((2 ^ 126 : ℕ) : ℤ) := by norm_num
    nlinarith [abs_nonneg (cauchySeq sumAD sumAD k + 4 * cauchySeq aSq (shiftSeq 1 dSq) k)]
  · intro k hk
    unfold quarticEvenIntSeq
    have hsc := intShrFloor_mul_abs_le 54 (wtEv * cauchySeq adPr sumAD k)
    rw [abs_mul] at hsc
    have h1 := lt_of_le_of_lt (abs_term_le_sum_range _ hk) hEv_prod_sum
    have hnum : (8 : ℤ) * ((2 ^ 111 : ℕ) : ℤ) + (((2 ^ 54 : ℕ) : ℤ) - 1) <
        ((2 ^ 54 : ℕ) : ℤ) * ((2 ^ 61 : ℕ) : ℤ) := by norm_num
    nlinarith [abs_nonneg (cauchySeq adPr sumAD k)]
  · intro k hk
    unfold quarticOddIntSeq
    have hsc := intShrFloor_mul_abs_le 54
      (wtOd * (cauchySeq sumAD sumAD k + 4 * cauchySeq aSq (shiftSeq 1 dSq) k))
    rw [abs_mul] at hsc
    have h1 := lt_of_le_of_lt (abs_term_le_sum_range _ hk) hsSq_sum
    have h2 := lt_of_le_of_lt (abs_term_le_sum_range _ hk) hpSq_sum
    have htri := abs_add_le (cauchySeq sumAD sumAD k) (4 * cauchySeq aSq (shiftSeq 1 dSq) k)
    rw [abs_mul, show |(4 : ℤ)| = 4 by norm_num] at htri
    have hnum : (2 : ℤ) * (((2 ^ 112 : ℕ) : ℤ) + 4 * ((2 ^ 110 : ℕ) : ℤ)) +
        (((2 ^ 54 : ℕ) : ℤ) - 1) <
        ((2 ^ 54 : ℕ) : ℤ) * ((2 ^ 61 : ℕ) : ℤ) := by norm_num
    nlinarith [abs_nonneg (cauchySeq sumAD sumAD k + 4 * cauchySeq aSq (shiftSeq 1 dSq) k)]

lemma sum_abs_outerVeInt_lt {q : ℕ} (hq : q < 104) :
    (∑ n ∈ Finset.range 633, |outerVeInt q n|) < ((2 ^ 33 : ℕ) : ℤ) := by
  have h := (checkAll104SlotsL1_imp outerRightFactorVeL1_ok).2 q hq
  have hcast : (∑ n ∈ Finset.range 633, |outerVeInt q n|) =
      ((∑ n ∈ Finset.range 633, (packed36Coeff (vePackedCols36.getD n 0) q).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => Int.abs_eq_natAbs _
  rw [hcast]
  exact_mod_cast h

lemma sum_abs_outerVoInt_lt {q : ℕ} (hq : q < 104) :
    (∑ n ∈ Finset.range 633, |outerVoInt q n|) < ((2 ^ 33 : ℕ) : ℤ) := by
  have h := (checkAll104SlotsL1_imp outerRightFactorVoL1_ok).2 q hq
  have hcast : (∑ n ∈ Finset.range 633, |outerVoInt q n|) =
      ((∑ n ∈ Finset.range 633, (packed36Coeff (voPackedCols36.getD n 0) q).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => Int.abs_eq_natAbs _
  rw [hcast]
  exact_mod_cast h

lemma sum_abs_outerUeInt_lt {a : ℕ} (ha : a < 1472) :
    (∑ q ∈ Finset.range 104, |outerUeInt a q|) < ((2 ^ 33 : ℕ) : ℤ) := by
  have h := (checkAll1472RowsL1_imp outerLeftFactorUeL1_ok).2 a ha
  have hcast : (∑ q ∈ Finset.range 104, |outerUeInt a q|) =
      ((∑ q ∈ Finset.range 104, (packed36Coeff (uePackedRows36.getD a 0) q).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => Int.abs_eq_natAbs _
  rw [hcast]
  exact_mod_cast h

lemma sum_abs_outerUoInt_lt {a : ℕ} (ha : a < 1472) :
    (∑ q ∈ Finset.range 104, |outerUoInt a q|) < ((2 ^ 33 : ℕ) : ℤ) := by
  have h := (checkAll1472RowsL1_imp outerLeftFactorUoL1_ok).2 a ha
  have hcast : (∑ q ∈ Finset.range 104, |outerUoInt a q|) =
      ((∑ q ∈ Finset.range 104, (packed36Coeff (uoPackedRows36.getD a 0) q).natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => Int.abs_eq_natAbs _
  rw [hcast]
  exact_mod_cast h

lemma rowVecIntSeq_headroom_and_bounds {nA q k : ℕ}
    (hnA : nA < 633) (hq : q < 104) (hk : k < 1472) :
    |∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k| <
      ((2 ^ 126 : ℕ) : ℤ) ∧
    |∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k| <
      ((2 ^ 126 : ℕ) : ℤ) ∧
    |rowVecEvenIntSeq nA q k| < ((2 ^ 63 : ℕ) : ℤ) ∧
    |rowVecOddIntSeq nA q k| < ((2 ^ 63 : ℕ) : ℤ) := by
  have hVe := sum_abs_outerVeInt_lt hq
  have hVo := sum_abs_outerVoInt_lt hq
  have hsub : Finset.Ico nA 633 ⊆ Finset.range 633 := fun x hx =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2
  have hev_raw : |∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k| <
      ((2 ^ 94 : ℕ) : ℤ) := by
    have h1 : |∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k| ≤
        (∑ nB ∈ Finset.Ico nA 633, |outerVeInt q nB|) * ((2 ^ 61 : ℕ) : ℤ) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun nB hnB => ?_)
      rw [abs_mul]
      have hqbd := (quarticIntSeq_headroom_and_bounds hnA (Finset.mem_Ico.mp hnB).2).2.2.2.2.2.1 k hk
      exact mul_le_mul_of_nonneg_left (le_of_lt hqbd) (abs_nonneg _)
    have h2 : (∑ nB ∈ Finset.Ico nA 633, |outerVeInt q nB|) ≤
        ∑ nB ∈ Finset.range 633, |outerVeInt q nB| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    have hpow : ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 61 : ℕ) : ℤ) = ((2 ^ 94 : ℕ) : ℤ) := by norm_num
    nlinarith
  have hod_raw : |∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k| <
      ((2 ^ 94 : ℕ) : ℤ) := by
    have h1 : |∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k| ≤
        (∑ nB ∈ Finset.Ico nA 633, |outerVoInt q nB|) * ((2 ^ 61 : ℕ) : ℤ) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun nB hnB => ?_)
      rw [abs_mul]
      have hqbd := (quarticIntSeq_headroom_and_bounds hnA (Finset.mem_Ico.mp hnB).2).2.2.2.2.2.2 k hk
      exact mul_le_mul_of_nonneg_left (le_of_lt hqbd) (abs_nonneg _)
    have h2 : (∑ nB ∈ Finset.Ico nA 633, |outerVoInt q nB|) ≤
        ∑ nB ∈ Finset.range 633, |outerVoInt q nB| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
    have hpow : ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 61 : ℕ) : ℤ) = ((2 ^ 94 : ℕ) : ℤ) := by norm_num
    nlinarith
  refine ⟨lt_trans hev_raw (by norm_num), lt_trans hod_raw (by norm_num), ?_, ?_⟩
  · unfold rowVecEvenIntSeq
    have hsc := intShrFloor_mul_abs_le 32 _
    have hnum : ((2 ^ 94 : ℕ) : ℤ) + (((2 ^ 32 : ℕ) : ℤ) - 1) <
        ((2 ^ 32 : ℕ) : ℤ) * ((2 ^ 63 : ℕ) : ℤ) := by norm_num
    nlinarith
  · unfold rowVecOddIntSeq
    have hsc := intShrFloor_mul_abs_le 32 _
    have hnum : ((2 ^ 94 : ℕ) : ℤ) + (((2 ^ 32 : ℕ) : ℤ) - 1) <
        ((2 ^ 32 : ℕ) : ℤ) * ((2 ^ 63 : ℕ) : ℤ) := by norm_num
    nlinarith

lemma rowDotIntSeq_headroom_and_bounds {a nA k : ℕ}
    (ha : a < 1472) (hnA : nA < 633) (hk : k < 1472) :
    |∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k| <
      ((2 ^ 126 : ℕ) : ℤ) ∧
    |∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k| <
      ((2 ^ 126 : ℕ) : ℤ) ∧
    |rowDotEvenIntSeq a nA k| < ((2 ^ 65 : ℕ) : ℤ) ∧
    |rowDotOddIntSeq a nA k| < ((2 ^ 65 : ℕ) : ℤ) := by
  have hUe := sum_abs_outerUeInt_lt ha
  have hUo := sum_abs_outerUoInt_lt ha
  have hev_raw : |∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k| <
      ((2 ^ 96 : ℕ) : ℤ) := by
    have h1 : |∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k| ≤
        (∑ q ∈ Finset.range 104, |outerUeInt a q|) * ((2 ^ 63 : ℕ) : ℤ) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (le_of_lt (rowVecIntSeq_headroom_and_bounds hnA (Finset.mem_range.mp hq) hk).2.2.1)
        (abs_nonneg _)
    have hpow : ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 63 : ℕ) : ℤ) = ((2 ^ 96 : ℕ) : ℤ) := by norm_num
    nlinarith
  have hod_raw : |∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k| <
      ((2 ^ 96 : ℕ) : ℤ) := by
    have h1 : |∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k| ≤
        (∑ q ∈ Finset.range 104, |outerUoInt a q|) * ((2 ^ 63 : ℕ) : ℤ) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (le_of_lt (rowVecIntSeq_headroom_and_bounds hnA (Finset.mem_range.mp hq) hk).2.2.2)
        (abs_nonneg _)
    have hpow : ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 63 : ℕ) : ℤ) = ((2 ^ 96 : ℕ) : ℤ) := by norm_num
    nlinarith
  refine ⟨lt_trans hev_raw (by norm_num), lt_trans hod_raw (by norm_num), ?_, ?_⟩
  · unfold rowDotEvenIntSeq
    have hsc := intShrFloor_mul_abs_le 32 _
    have hnum : ((2 ^ 96 : ℕ) : ℤ) + (((2 ^ 32 : ℕ) : ℤ) - 1) <
        ((2 ^ 32 : ℕ) : ℤ) * ((2 ^ 65 : ℕ) : ℤ) := by norm_num
    nlinarith
  · unfold rowDotOddIntSeq
    have hsc := intShrFloor_mul_abs_le 32 _
    have hnum : ((2 ^ 96 : ℕ) : ℤ) + (((2 ^ 32 : ℕ) : ℤ) - 1) <
        ((2 ^ 32 : ℕ) : ℤ) * ((2 ^ 65 : ℕ) : ℤ) := by norm_num
    nlinarith

lemma sum_abs_outerMatInt_lt {a nLo count : ℕ} (ha : a < 1472) (hcnt : nLo + count ≤ 633) :
    (∑ r ∈ Finset.range count, |outerMatEvenInt a (nLo + r)|) < ((2 ^ 57 : ℕ) : ℤ) ∧
    (∑ r ∈ Finset.range count, |outerMatOddInt a (nLo + r)|) < ((2 ^ 57 : ℕ) : ℤ) := by
  have hsub_sum : ∀ f : ℕ → ℤ, (∀ n, 0 ≤ f n) →
      (∑ r ∈ Finset.range count, f (nLo + r)) ≤ ∑ n ∈ Finset.range 633, f n := by
    intro f hnn
    have hinj : (Finset.range count).image (fun r => nLo + r) ⊆ Finset.range 633 := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨r, hr, rfl⟩
      rw [Finset.mem_range] at hr ⊢; omega_safe
    rw [← Finset.sum_image (fun r1 _ r2 _ h => by omega_safe)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hinj (fun x _ _ => hnn x)
  have hUe := sum_abs_outerUeInt_lt ha
  have hUo := sum_abs_outerUoInt_lt ha
  constructor
  · refine lt_of_le_of_lt (hsub_sum _ (fun _ => abs_nonneg _)) ?_
    have hdot_sum : (∑ n ∈ Finset.range 633,
        |∑ q ∈ Finset.range 104, outerUeInt a q * outerVeInt q n|) < ((2 ^ 66 : ℕ) : ℤ) := by
      calc (∑ n ∈ Finset.range 633, |∑ q ∈ Finset.range 104, outerUeInt a q * outerVeInt q n|)
          ≤ ∑ n ∈ Finset.range 633, ∑ q ∈ Finset.range 104, |outerUeInt a q| * |outerVeInt q n| :=
            Finset.sum_le_sum fun n _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (le_of_eq (Finset.sum_congr rfl fun q _ => abs_mul _ _))
        _ = ∑ q ∈ Finset.range 104, |outerUeInt a q| * (∑ n ∈ Finset.range 633, |outerVeInt q n|) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ q ∈ Finset.range 104, |outerUeInt a q| * ((2 ^ 33 : ℕ) : ℤ) :=
            Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
              (le_of_lt (sum_abs_outerVeInt_lt (Finset.mem_range.mp hq))) (abs_nonneg _)
        _ = (∑ q ∈ Finset.range 104, |outerUeInt a q|) * ((2 ^ 33 : ℕ) : ℤ) := (Finset.sum_mul _ _ _).symm
        _ < ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 33 : ℕ) : ℤ) := by nlinarith
        _ = ((2 ^ 66 : ℕ) : ℤ) := by norm_num
    have hsc := sum_abs_intShrFloor_seq_le 633 10
      (fun n => ∑ q ∈ Finset.range 104, outerUeInt a q * outerVeInt q n) (le_of_lt hdot_sum)
    have hnum : ((2 ^ 66 : ℕ) : ℤ) + 633 * (((2 ^ 10 : ℕ) : ℤ) - 1) <
        ((2 ^ 10 : ℕ) : ℤ) * ((2 ^ 57 : ℕ) : ℤ) := by norm_num
    unfold outerMatEvenInt; nlinarith
  · refine lt_of_le_of_lt (hsub_sum _ (fun _ => abs_nonneg _)) ?_
    have hdot_sum : (∑ n ∈ Finset.range 633,
        |∑ q ∈ Finset.range 104, outerUoInt a q * outerVoInt q n|) < ((2 ^ 66 : ℕ) : ℤ) := by
      calc (∑ n ∈ Finset.range 633, |∑ q ∈ Finset.range 104, outerUoInt a q * outerVoInt q n|)
          ≤ ∑ n ∈ Finset.range 633, ∑ q ∈ Finset.range 104, |outerUoInt a q| * |outerVoInt q n| :=
            Finset.sum_le_sum fun n _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (le_of_eq (Finset.sum_congr rfl fun q _ => abs_mul _ _))
        _ = ∑ q ∈ Finset.range 104, |outerUoInt a q| * (∑ n ∈ Finset.range 633, |outerVoInt q n|) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ q ∈ Finset.range 104, |outerUoInt a q| * ((2 ^ 33 : ℕ) : ℤ) :=
            Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
              (le_of_lt (sum_abs_outerVoInt_lt (Finset.mem_range.mp hq))) (abs_nonneg _)
        _ = (∑ q ∈ Finset.range 104, |outerUoInt a q|) * ((2 ^ 33 : ℕ) : ℤ) := (Finset.sum_mul _ _ _).symm
        _ < ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 33 : ℕ) : ℤ) := by nlinarith
        _ = ((2 ^ 66 : ℕ) : ℤ) := by norm_num
    have hsc := sum_abs_intShrFloor_seq_le 633 10
      (fun n => ∑ q ∈ Finset.range 104, outerUoInt a q * outerVoInt q n) (le_of_lt hdot_sum)
    have hnum : ((2 ^ 66 : ℕ) : ℤ) + 633 * (((2 ^ 10 : ℕ) : ℤ) - 1) <
        ((2 ^ 10 : ℕ) : ℤ) * ((2 ^ 57 : ℕ) : ℤ) := by norm_num
    unfold outerMatOddInt; nlinarith

lemma bandIntSeq_headroom {nLo count a k : ℕ}
    (ha : a < 1472) (hcnt : nLo + count ≤ 633) (hk : k < 1472) :
    |∑ r ∈ Finset.range count, outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k| <
      ((2 ^ 126 : ℕ) : ℤ) ∧
    |∑ r ∈ Finset.range count, outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k| <
      ((2 ^ 126 : ℕ) : ℤ) := by
  obtain ⟨hMe, hMo⟩ := sum_abs_outerMatInt_lt ha hcnt
  constructor
  · have h1 : |∑ r ∈ Finset.range count, outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k| ≤
        (∑ r ∈ Finset.range count, |outerMatEvenInt a (nLo + r)|) * ((2 ^ 65 : ℕ) : ℤ) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      rw [abs_mul]
      have hn : nLo + r < 633 := by rw [Finset.mem_range] at hr; omega_safe
      exact mul_le_mul_of_nonneg_left
        (le_of_lt (rowDotIntSeq_headroom_and_bounds ha hn hk).2.2.1) (abs_nonneg _)
    have hnum : ((2 ^ 57 : ℕ) : ℤ) * ((2 ^ 65 : ℕ) : ℤ) < ((2 ^ 126 : ℕ) : ℤ) := by norm_num
    nlinarith
  · have h1 : |∑ r ∈ Finset.range count, outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k| ≤
        (∑ r ∈ Finset.range count, |outerMatOddInt a (nLo + r)|) * ((2 ^ 65 : ℕ) : ℤ) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      rw [abs_mul]
      have hn : nLo + r < 633 := by rw [Finset.mem_range] at hr; omega_safe
      exact mul_le_mul_of_nonneg_left
        (le_of_lt (rowDotIntSeq_headroom_and_bounds ha hn hk).2.2.2) (abs_nonneg _)
    have hnum : ((2 ^ 57 : ℕ) : ℤ) * ((2 ^ 65 : ℕ) : ℤ) < ((2 ^ 126 : ℕ) : ℤ) := by norm_num
    nlinarith

lemma pengQuantSeq_facts :
    mkPengQ1Scaled54.length = 41 ∧
    (∀ x ∈ mkPengQ1Scaled54, -(((1 <<< 126 : ℕ) : ℤ)) ≤ x) ∧
    (∑ k ∈ Finset.range 41, |pengQuantSeq k|) ≤ ((2 ^ 54 : ℕ) : ℤ) := by
  decide +kernel

lemma pengQuantSeq_eq_zero_of_ge {k : ℕ} (hk : 41 ≤ k) : pengQuantSeq k = 0 := by
  unfold pengQuantSeq
  have hlen : mkPengQ1Scaled54.length = 41 := pengQuantSeq_facts.1
  rw [List.getD, List.getElem?_eq_none (by omega_safe), Option.getD_none]

lemma sum_abs_pengQuantSeq_le (K : ℕ) :
    (∑ k ∈ Finset.range K, |pengQuantSeq k|) ≤ ((2 ^ 54 : ℕ) : ℤ) := by
  have h41 := pengQuantSeq_facts.2.2
  by_cases hK : K ≤ 41
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK)
      (fun _ _ _ => abs_nonneg _)).trans h41
  · have hsplit : Finset.range K = Finset.range 41 ∪ Finset.Ico 41 K := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega_safe
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro k h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega_safe)]
    have hz : ∑ k ∈ Finset.Ico 41 K, |pengQuantSeq k| = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [pengQuantSeq_eq_zero_of_ge (Finset.mem_Ico.mp hk).1, abs_zero]
    rw [hz, add_zero]
    exact h41

lemma sum_abs_quantPengPowSeq_le :
    ∀ j : ℕ, (∑ k ∈ Finset.range 1472, |quantPengPowSeq j k|) ≤
      ((2 ^ 54 : ℕ) : ℤ) + 736 * (j : ℤ)
  | 0 => by
      rw [Finset.sum_eq_single 0]
      · simp [quantPengPowSeq]
      · intro k _ hk0; simp [quantPengPowSeq, hk0]
      · intro h; simp at h
  | j + 1 => by
      have ih := sum_abs_quantPengPowSeq_le j
      set S : ℤ := ((2 ^ 54 : ℕ) : ℤ)
      set H : ℤ := ((2 ^ 53 : ℕ) : ℤ)
      have hpt : ∀ k : ℕ,
          S * |quantPengPowSeq (j + 1) k| ≤
            |cauchySeq (quantPengPowSeq j) pengQuantSeq k| + H := by
        intro k
        unfold quantPengPowSeq
        have hr := intShrFloor_round_abs_sub_le 54 (by decide)
          (cauchySeq (quantPengPowSeq j) pengQuantSeq k)
        have htri : |S * intShrFloor 54 (cauchySeq (quantPengPowSeq j) pengQuantSeq k + H)| ≤
            |cauchySeq (quantPengPowSeq j) pengQuantSeq k| +
              |S * intShrFloor 54 (cauchySeq (quantPengPowSeq j) pengQuantSeq k + H) -
                cauchySeq (quantPengPowSeq j) pengQuantSeq k| := by
          have hid : S * intShrFloor 54 (cauchySeq (quantPengPowSeq j) pengQuantSeq k + H) =
              cauchySeq (quantPengPowSeq j) pengQuantSeq k +
                (S * intShrFloor 54 (cauchySeq (quantPengPowSeq j) pengQuantSeq k + H) -
                  cauchySeq (quantPengPowSeq j) pengQuantSeq k) := by ring
          conv_lhs => rw [hid]
          exact abs_add_le _ _
        rw [abs_mul, abs_of_pos (by dsimp only [S]; positivity)] at htri
        exact htri.trans (add_le_add_left hr _)
      have hsum_sc : S * (∑ k ∈ Finset.range 1472, |quantPengPowSeq (j + 1) k|) ≤
          (∑ k ∈ Finset.range 1472, |cauchySeq (quantPengPowSeq j) pengQuantSeq k|) +
            1472 * H := by
        rw [Finset.mul_sum]
        have hH : 1472 * H = ∑ _k ∈ Finset.range 1472, H := by simp
        rw [hH, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => hpt k
      have hcau := (sum_abs_cauchySeq_le 1472 (quantPengPowSeq j) pengQuantSeq).trans
        (mul_le_mul ih (sum_abs_pengQuantSeq_le 1472)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
      have h1472H : (1472 : ℤ) * H = 736 * S := by dsimp only [H, S]; norm_num
      have hS_pos : 0 < S := by dsimp only [S]; positivity
      push_cast
      nlinarith

lemma quantPengPowSeq_step_headroom {j k : ℕ} (hj : j ≤ 2944) (hk : k < 1472) :
    |cauchySeq (quantPengPowSeq j) pengQuantSeq k| < ((2 ^ 125 : ℕ) : ℤ) := by
  have h1 := abs_term_le_sum_range (K := 1472) (cauchySeq (quantPengPowSeq j) pengQuantSeq) hk
  have h2 := sum_abs_cauchySeq_le 1472 (quantPengPowSeq j) pengQuantSeq
  have h3 := sum_abs_quantPengPowSeq_le j
  have h4 := sum_abs_pengQuantSeq_le 1472
  have hj_z : (j : ℤ) ≤ 2944 := by exact_mod_cast hj
  have hnnA : 0 ≤ ∑ i ∈ Finset.range 1472, |quantPengPowSeq j i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnnB : 0 ≤ ∑ i ∈ Finset.range 1472, |pengQuantSeq i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnum : (((2 ^ 54 : ℕ) : ℤ) + 736 * 2944) * ((2 ^ 54 : ℕ) : ℤ) <
      ((2 ^ 125 : ℕ) : ℤ) := by norm_num
  nlinarith

/-! ### Block-Factored Semantics of `Vec104` and `Weight104` Primitives -/

def blockSlot (b : Block8) : ℕ → ℕ
  | 0 => b.a0
  | 1 => b.a1
  | 2 => b.a2
  | 3 => b.a3
  | 4 => b.a4
  | 5 => b.a5
  | 6 => b.a6
  | 7 => b.a7
  | _ => 0

def vecBlock (v : Vec104) : ℕ → Block8
  | 0 => v.b0
  | 1 => v.b1
  | 2 => v.b2
  | 3 => v.b3
  | 4 => v.b4
  | 5 => v.b5
  | 6 => v.b6
  | 7 => v.b7
  | 8 => v.b8
  | 9 => v.b9
  | 10 => v.b10
  | 11 => v.b11
  | 12 => v.b12
  | _ => .mk 0 0 0 0 0 0 0 0

def vecSlot (v : Vec104) (q : ℕ) : ℕ :=
  blockSlot (vecBlock v (q / 8)) (q % 8)

lemma vecSlot_mkConstVec (val : ℕ) {q : ℕ} (hq : q < 104) :
    vecSlot (mkConstVec104 val) q = val := by
  unfold vecSlot mkConstVec104
  have hbi : q / 8 < 13 := by omega_safe
  have hbj : q % 8 < 8 := by omega_safe
  set bi := q / 8
  set bj := q % 8
  interval_cases bi <;> interval_cases bj <;> rfl

lemma vecEta_eq (v : Vec104) :
    (match v with
     | .mk eA eB eC eD eE eF eG eH eI eJ eK eL eM =>
       Vec104.mk eA eB eC eD eE eF eG eH eI eJ eK eL eM) = v := by
  cases v; rfl

def weightBlockSign (wb : Weight8) : ℕ → Bool
  | 0 => wb.s0
  | 1 => wb.s1
  | 2 => wb.s2
  | 3 => wb.s3
  | 4 => wb.s4
  | 5 => wb.s5
  | 6 => wb.s6
  | 7 => wb.s7
  | _ => false

def weightBlockMag (wb : Weight8) : ℕ → ℕ
  | 0 => wb.v0
  | 1 => wb.v1
  | 2 => wb.v2
  | 3 => wb.v3
  | 4 => wb.v4
  | 5 => wb.v5
  | 6 => wb.v6
  | 7 => wb.v7
  | _ => 0

def weightBlockSigned (wb : Weight8) (j : ℕ) : ℤ :=
  if weightBlockSign wb j = true then -(weightBlockMag wb j : ℤ) else (weightBlockMag wb j : ℤ)

def weightBlock (w : Weight104) : ℕ → Weight8
  | 0 => w.w0
  | 1 => w.w1
  | 2 => w.w2
  | 3 => w.w3
  | 4 => w.w4
  | 5 => w.w5
  | 6 => w.w6
  | 7 => w.w7
  | 8 => w.w8
  | 9 => w.w9
  | 10 => w.w10
  | 11 => w.w11
  | 12 => w.w12
  | _ => .mk false 0 false 0 false 0 false 0 false 0 false 0 false 0 false 0

def weightSign (w : Weight104) (q : ℕ) : Bool :=
  weightBlockSign (weightBlock w (q / 8)) (q % 8)

def weightMag (w : Weight104) (q : ℕ) : ℕ :=
  weightBlockMag (weightBlock w (q / 8)) (q % 8)

def weightSigned (w : Weight104) (q : ℕ) : ℤ :=
  weightBlockSigned (weightBlock w (q / 8)) (q % 8)

lemma weightSigned_eq (w : Weight104) (q : ℕ) :
    weightSigned w q =
      if weightSign w q = true then -(weightMag w q : ℤ) else (weightMag w q : ℤ) := rfl

lemma decodeOneSlot_sound (u idx : ℕ) :
    let v := (u >>> (36 * idx)) &&& ((1 <<< 36) - 1)
    let s := Nat.ble (v + 1) (1 <<< 35)
    let m := Bool.casesOn (motive := fun _ => ℕ) s (v - (1 <<< 35)) ((1 <<< 35) - v)
    (if s = true then -(m : ℤ) else (m : ℤ)) = packed36Coeff u idx ∧
      m = (packed36Coeff u idx).natAbs ∧
      m ≤ 2 ^ 35 := by
  intro v s m
  have hm36 : (1 <<< 36) - 1 = 2 ^ 36 - 1 := by decide
  have hb35 : (1 <<< 35 : ℕ) = 2 ^ 35 := by decide
  have hv_lt : v < 2 ^ 36 := by
    dsimp only [v]; rw [hm36, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
  have hp_eq : packed36Coeff u idx = (v : ℤ) - ((2 ^ 35 : ℕ) : ℤ) := by
    unfold packed36Coeff; dsimp only [v]; rw [hb35]
  by_cases hlt : v + 1 ≤ 2 ^ 35
  · have hs : s = true := by dsimp only [s]; rw [hb35]; exact Nat.ble_eq.mpr hlt
    have hm : m = 2 ^ 35 - v := by dsimp only [m]; rw [hs, hb35]
    rw [hs, hm, hp_eq]
    have hv_le : v ≤ 2 ^ 35 := by omega_safe
    refine ⟨?_, ?_, by omega_safe⟩
    · simp [Nat.cast_sub hv_le]; ring
    · omega_safe
  · have hge : 2 ^ 35 ≤ v := by omega_safe
    have hs : s = false := by
      dsimp only [s]; rw [hb35]
      cases hB : Nat.ble (v + 1) (2 ^ 35) with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp hB) hlt
    have hm : m = v - 2 ^ 35 := by dsimp only [m]; rw [hs, hb35]
    rw [hs, hm, hp_eq]
    refine ⟨?_, ?_, by omega_safe⟩
    · simp [Nat.cast_sub hge]
    · omega_safe

lemma unpackWeightBlock_sound {α : Type} (u base : ℕ) (k : Weight8 → ℕ → α) :
    ∃ wb : Weight8,
      unpackWeight8CPS ((1 <<< 36) - 1) (u >>> (36 * base)) k =
        k wb (u >>> (36 * (base + 8))) ∧
      ∀ j < 8,
        weightBlockSigned wb j = packed36Coeff u (base + j) ∧
        weightBlockMag wb j = (packed36Coeff u (base + j)).natAbs ∧
        weightBlockMag wb j ≤ 2 ^ 35 := by
  unfold unpackWeight8CPS
  elim_nat_strict_sound
  simp only [Nat.shiftRight_add]
  have hsh : ∀ r : ℕ, 36 * base + r = 36 * base + r := fun _ => rfl
  refine ⟨_, ?_, ?_⟩
  · congr 1
    have hadd : 36 * base + 36 + 36 + 36 + 36 + 36 + 36 + 36 + 36 = 36 * (base + 8) := by omega_safe
    rw [hadd]
  · intro j hj
    interval_cases j
    · simpa [weightBlockSigned, weightBlockSign, weightBlockMag, Nat.add_zero]
        using decodeOneSlot_sound u base
    · have ha : 36 * base + 36 = 36 * (base + 1) := by omega_safe
      simpa [weightBlockSigned, weightBlockSign, weightBlockMag, ha]
        using decodeOneSlot_sound u (base + 1)
    · have ha : 36 * base + 36 + 36 = 36 * (base + 2) := by omega_safe
      simpa [weightBlockSigned, weightBlockSign, weightBlockMag, ha]
        using decodeOneSlot_sound u (base + 2)
    · have ha : 36 * base + 36 + 36 + 36 = 36 * (base + 3) := by omega_safe
      simpa [weightBlockSigned, weightBlockSign, weightBlockMag, ha]
        using decodeOneSlot_sound u (base + 3)
    · have ha : 36 * base + 36 + 36 + 36 + 36 = 36 * (base + 4) := by omega_safe
      simpa [weightBlockSigned, weightBlockSign, weightBlockMag, ha]
        using decodeOneSlot_sound u (base + 4)
    · have ha : 36 * base + 36 + 36 + 36 + 36 + 36 = 36 * (base + 5) := by omega_safe
      simpa [weightBlockSigned, weightBlockSign, weightBlockMag, ha]
        using decodeOneSlot_sound u (base + 5)
    · have ha : 36 * base + 36 + 36 + 36 + 36 + 36 + 36 = 36 * (base + 6) := by omega_safe
      simpa [weightBlockSigned, weightBlockSign, weightBlockMag, ha]
        using decodeOneSlot_sound u (base + 6)
    · have ha : 36 * base + 36 + 36 + 36 + 36 + 36 + 36 + 36 = 36 * (base + 7) := by omega_safe
      simpa [weightBlockSigned, weightBlockSign, weightBlockMag, ha]
        using decodeOneSlot_sound u (base + 7)

lemma unpackWeightFull_sound {α : Type} (u : ℕ) (k : Weight104 → α) :
    ∃ w : Weight104,
      unpackWeight104CPS u k = k w ∧
      ∀ q < 104,
        weightSigned w q = packed36Coeff u q ∧
        weightMag w q = (packed36Coeff u q).natAbs ∧
        weightMag w q ≤ 2 ^ 35 := by
  unfold unpackWeight104CPS
  have hu0 : u = u >>> (36 * 0) := by simp
  conv in unpackWeight8CPS ((1 <<< 36) - 1) u _ => rw [hu0]
  obtain ⟨wA, hwA_eq, hwA⟩ := unpackWeightBlock_sound u 0 _
  rw [hwA_eq]; dsimp only
  obtain ⟨wB, hwB_eq, hwB⟩ := unpackWeightBlock_sound u 8 _
  rw [hwB_eq]; dsimp only
  obtain ⟨wC, hwC_eq, hwC⟩ := unpackWeightBlock_sound u 16 _
  rw [hwC_eq]; dsimp only
  obtain ⟨wD, hwD_eq, hwD⟩ := unpackWeightBlock_sound u 24 _
  rw [hwD_eq]; dsimp only
  obtain ⟨wE, hwE_eq, hwE⟩ := unpackWeightBlock_sound u 32 _
  rw [hwE_eq]; dsimp only
  obtain ⟨wF, hwF_eq, hwF⟩ := unpackWeightBlock_sound u 40 _
  rw [hwF_eq]; dsimp only
  obtain ⟨wG, hwG_eq, hwG⟩ := unpackWeightBlock_sound u 48 _
  rw [hwG_eq]; dsimp only
  obtain ⟨wH, hwH_eq, hwH⟩ := unpackWeightBlock_sound u 56 _
  rw [hwH_eq]; dsimp only
  obtain ⟨wI, hwI_eq, hwI⟩ := unpackWeightBlock_sound u 64 _
  rw [hwI_eq]; dsimp only
  obtain ⟨wJ, hwJ_eq, hwJ⟩ := unpackWeightBlock_sound u 72 _
  rw [hwJ_eq]; dsimp only
  obtain ⟨wK, hwK_eq, hwK⟩ := unpackWeightBlock_sound u 80 _
  rw [hwK_eq]; dsimp only
  obtain ⟨wL, hwL_eq, hwL⟩ := unpackWeightBlock_sound u 88 _
  rw [hwL_eq]; dsimp only
  obtain ⟨wM, hwM_eq, hwM⟩ := unpackWeightBlock_sound u 96 _
  rw [hwM_eq]; dsimp only
  refine ⟨.mk wA wB wC wD wE wF wG wH wI wJ wK wL wM, rfl, fun q hq => ?_⟩
  unfold weightSigned weightMag
  have hbi : q / 8 < 13 := by omega_safe
  have hbj : q % 8 < 8 := by omega_safe
  have hdecomp : 8 * (q / 8) + q % 8 = q := Nat.div_add_mod q 8
  set bi := q / 8
  interval_cases bi
  · simpa [weightBlock, ← hdecomp] using hwA (q % 8) hbj
  · simpa [weightBlock, ← hdecomp] using hwB (q % 8) hbj
  · simpa [weightBlock, ← hdecomp] using hwC (q % 8) hbj
  · simpa [weightBlock, ← hdecomp] using hwD (q % 8) hbj
  · simpa [weightBlock, ← hdecomp] using hwE (q % 8) hbj
  · simpa [weightBlock, ← hdecomp] using hwF (q % 8) hbj
  · simpa [weightBlock, ← hdecomp] using hwG (q % 8) hbj
  · simpa [weightBlock, ← hdecomp] using hwH (q % 8) hbj
  · simpa [weightBlock, ← hdecomp] using hwI (q % 8) hbj
  · simpa [weightBlock, ← hdecomp] using hwJ (q % 8) hbj
  · simpa [weightBlock, ← hdecomp] using hwK (q % 8) hbj
  · simpa [weightBlock, ← hdecomp] using hwL (q % 8) hbj
  · simpa [weightBlock, ← hdecomp] using hwM (q % 8) hbj

def addBlockStep (mVal : ℕ) (wb : Weight8) (b : Block8) : Block8 :=
  match wb, b with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7,
    .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    .mk (Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal))
        (Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal))
        (Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal))
        (Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal))
        (Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal))
        (Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal))
        (Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal))
        (Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal))

lemma match_addBlock_elim {α : Type} (mVal : ℕ) (wb : Weight8) (b : Block8)
    (cont : Block8 → α) :
    (match wb, b with
     | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7,
       .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
       letStrict rA := Nat.casesOn v0 a0 (fun _ => Bool.casesOn s0 (a0 + v0 * mVal) (a0 - v0 * mVal)) ;
       letStrict rB := Nat.casesOn v1 a1 (fun _ => Bool.casesOn s1 (a1 + v1 * mVal) (a1 - v1 * mVal)) ;
       letStrict rC := Nat.casesOn v2 a2 (fun _ => Bool.casesOn s2 (a2 + v2 * mVal) (a2 - v2 * mVal)) ;
       letStrict rD := Nat.casesOn v3 a3 (fun _ => Bool.casesOn s3 (a3 + v3 * mVal) (a3 - v3 * mVal)) ;
       letStrict rE := Nat.casesOn v4 a4 (fun _ => Bool.casesOn s4 (a4 + v4 * mVal) (a4 - v4 * mVal)) ;
       letStrict rF := Nat.casesOn v5 a5 (fun _ => Bool.casesOn s5 (a5 + v5 * mVal) (a5 - v5 * mVal)) ;
       letStrict rG := Nat.casesOn v6 a6 (fun _ => Bool.casesOn s6 (a6 + v6 * mVal) (a6 - v6 * mVal)) ;
       letStrict rH := Nat.casesOn v7 a7 (fun _ => Bool.casesOn s7 (a7 + v7 * mVal) (a7 - v7 * mVal)) ;
       cont (Block8.mk rA rB rC rD rE rF rG rH)) =
    cont (addBlockStep mVal wb b) := by
  cases wb; cases b
  elim_nat_strict_sound
  simp only [signedTermStep_eq, addBlockStep]

lemma blockSlot_addBlockStep (mVal : ℕ) (wb : Weight8) (b : Block8) {j : ℕ} (hj : j < 8) :
    blockSlot (addBlockStep mVal wb b) j =
      Bool.casesOn (motive := fun _ => ℕ) (weightBlockSign wb j)
        (blockSlot b j + weightBlockMag wb j * mVal)
        (blockSlot b j - weightBlockMag wb j * mVal) := by
  cases wb; cases b
  interval_cases j <;> rfl

lemma vecSlot_addVec (mVal : ℕ) (w : Weight104) (v : Vec104) {q : ℕ} (hq : q < 104) :
    vecSlot (addVec104 mVal w v) q =
      Bool.casesOn (motive := fun _ => ℕ) (weightSign w q)
        (vecSlot v q + weightMag w q * mVal)
        (vecSlot v q - weightMag w q * mVal) := by
  have heq : addVec104 mVal w v =
      Vec104.mk
        (addBlockStep mVal w.w0 v.b0) (addBlockStep mVal w.w1 v.b1)
        (addBlockStep mVal w.w2 v.b2) (addBlockStep mVal w.w3 v.b3)
        (addBlockStep mVal w.w4 v.b4) (addBlockStep mVal w.w5 v.b5)
        (addBlockStep mVal w.w6 v.b6) (addBlockStep mVal w.w7 v.b7)
        (addBlockStep mVal w.w8 v.b8) (addBlockStep mVal w.w9 v.b9)
        (addBlockStep mVal w.w10 v.b10) (addBlockStep mVal w.w11 v.b11)
        (addBlockStep mVal w.w12 v.b12) := by
    unfold addVec104
    iterate 13 rw [match_addBlock_elim]
  rw [heq]
  unfold vecSlot weightSign weightMag
  have hbi : q / 8 < 13 := by omega_safe
  have hbj : q % 8 < 8 := by omega_safe
  set bi := q / 8
  interval_cases bi <;> exact blockSlot_addBlockStep mVal _ _ hbj

def shrBlockStep (mK bK kpK adK : ℕ) (b : Block8) : Block8 :=
  match b with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    let op (a : ℕ) : ℕ := (((((((a &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK)
    .mk (op a0) (op a1) (op a2) (op a3) (op a4) (op a5) (op a6) (op a7)

lemma match_shrBlock_elim {α : Type} (mK bK kpK adK : ℕ) (b : Block8) (cont : Block8 → α) :
    (match b with
     | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
       letStrict rA := (((((((a0 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
       letStrict rB := (((((((a1 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
       letStrict rC := (((((((a2 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
       letStrict rD := (((((((a3 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
       letStrict rE := (((((((a4 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
       letStrict rF := (((((((a5 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
       letStrict rG := (((((((a6 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
       letStrict rH := (((((((a7 &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) ;
       cont (Block8.mk rA rB rC rD rE rF rG rH)) =
    cont (shrBlockStep mK bK kpK adK b) := by
  cases b; elim_nat_strict_sound; simp only [shrBlockStep]

lemma blockSlot_shrBlockStep (mK bK kpK adK : ℕ) (b : Block8) {j : ℕ} (hj : j < 8) :
    blockSlot (shrBlockStep mK bK kpK adK b) j =
      (((((((blockSlot b j &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) := by
  cases b; interval_cases j <;> rfl

lemma vecSlot_shrVec (mK bK kpK adK : ℕ) (v : Vec104) {q : ℕ} (hq : q < 104) :
    vecSlot (shr32Vec128 mK bK kpK adK v) q =
      (((((((vecSlot v q &&& mK) + bK) &&& mK) >>> 32) &&& kpK) + adK) &&& mK) := by
  have heq : shr32Vec128 mK bK kpK adK v =
      Vec104.mk
        (shrBlockStep mK bK kpK adK v.b0) (shrBlockStep mK bK kpK adK v.b1)
        (shrBlockStep mK bK kpK adK v.b2) (shrBlockStep mK bK kpK adK v.b3)
        (shrBlockStep mK bK kpK adK v.b4) (shrBlockStep mK bK kpK adK v.b5)
        (shrBlockStep mK bK kpK adK v.b6) (shrBlockStep mK bK kpK adK v.b7)
        (shrBlockStep mK bK kpK adK v.b8) (shrBlockStep mK bK kpK adK v.b9)
        (shrBlockStep mK bK kpK adK v.b10) (shrBlockStep mK bK kpK adK v.b11)
        (shrBlockStep mK bK kpK adK v.b12) := by
    unfold shr32Vec128
    iterate 13 rw [match_shrBlock_elim]
  rw [heq]
  unfold vecSlot
  have hbi : q / 8 < 13 := by omega_safe
  have hbj : q % 8 < 8 := by omega_safe
  set bi := q / 8
  interval_cases bi <;> exact blockSlot_shrBlockStep mK bK kpK adK _ hbj

def maskBlockStep (mKeep : ℕ) (b : Block8) : Block8 :=
  match b with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    .mk (a0 &&& mKeep) (a1 &&& mKeep) (a2 &&& mKeep) (a3 &&& mKeep)
        (a4 &&& mKeep) (a5 &&& mKeep) (a6 &&& mKeep) (a7 &&& mKeep)

lemma match_maskBlock_elim {α : Type} (mKeep : ℕ) (b : Block8) (cont : Block8 → α) :
    (match b with
     | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
       letStrict rA := a0 &&& mKeep ;
       letStrict rB := a1 &&& mKeep ;
       letStrict rC := a2 &&& mKeep ;
       letStrict rD := a3 &&& mKeep ;
       letStrict rE := a4 &&& mKeep ;
       letStrict rF := a5 &&& mKeep ;
       letStrict rG := a6 &&& mKeep ;
       letStrict rH := a7 &&& mKeep ;
       cont (Block8.mk rA rB rC rD rE rF rG rH)) =
    cont (maskBlockStep mKeep b) := by
  cases b; elim_nat_strict_sound; simp only [maskBlockStep]

lemma blockSlot_maskBlockStep (mKeep : ℕ) (b : Block8) {j : ℕ} (hj : j < 8) :
    blockSlot (maskBlockStep mKeep b) j = blockSlot b j &&& mKeep := by
  cases b; interval_cases j <;> rfl

lemma vecSlot_maskVec (mKeep : ℕ) (v : Vec104) {q : ℕ} (hq : q < 104) :
    vecSlot (maskVec128 mKeep v) q = vecSlot v q &&& mKeep := by
  have heq : maskVec128 mKeep v =
      Vec104.mk
        (maskBlockStep mKeep v.b0) (maskBlockStep mKeep v.b1)
        (maskBlockStep mKeep v.b2) (maskBlockStep mKeep v.b3)
        (maskBlockStep mKeep v.b4) (maskBlockStep mKeep v.b5)
        (maskBlockStep mKeep v.b6) (maskBlockStep mKeep v.b7)
        (maskBlockStep mKeep v.b8) (maskBlockStep mKeep v.b9)
        (maskBlockStep mKeep v.b10) (maskBlockStep mKeep v.b11)
        (maskBlockStep mKeep v.b12) := by
    unfold maskVec128
    iterate 13 rw [match_maskBlock_elim]
  rw [heq]
  unfold vecSlot
  have hbi : q / 8 < 13 := by omega_safe
  have hbj : q % 8 < 8 := by omega_safe
  set bi := q / 8
  interval_cases bi <;> exact blockSlot_maskBlockStep mKeep _ hbj

def dotWeightOneStep (sa : Bool) (va : ℕ) (sb : Bool) (vb : ℕ) (pn : ℕ × ℕ) : ℕ × ℕ :=
  let pr := va * vb
  let same := Bool.casesOn sa (Bool.casesOn sb true false) (Bool.casesOn sb false true)
  (Bool.casesOn same pn.1 (pn.1 + pr), Bool.casesOn same (pn.2 + pr) pn.2)

lemma dotWeightOneStep_diff (sa : Bool) (va : ℕ) (sb : Bool) (vb : ℕ) (pn : ℕ × ℕ) :
    (((dotWeightOneStep sa va sb vb pn).1 : ℤ) - ((dotWeightOneStep sa va sb vb pn).2 : ℤ)) =
      ((pn.1 : ℤ) - (pn.2 : ℤ)) +
        (if sa = true then -(va : ℤ) else (va : ℤ)) *
          (if sb = true then -(vb : ℤ) else (vb : ℤ)) := by
  unfold dotWeightOneStep
  cases sa <;> cases sb <;> simp <;> ring

def dotWeightBlockStep (wa wb : Weight8) (pn : ℕ × ℕ) : ℕ × ℕ :=
  match wa, wb with
  | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
    .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
    dotWeightOneStep sa7 va7 sb7 vb7
      (dotWeightOneStep sa6 va6 sb6 vb6
        (dotWeightOneStep sa5 va5 sb5 vb5
          (dotWeightOneStep sa4 va4 sb4 vb4
            (dotWeightOneStep sa3 va3 sb3 vb3
              (dotWeightOneStep sa2 va2 sb2 vb2
                (dotWeightOneStep sa1 va1 sb1 vb1
                  (dotWeightOneStep sa0 va0 sb0 vb0 pn)))))))

lemma match_dotWeightBlock_elim {α : Type} (wa wb : Weight8) (p n : ℕ)
    (cont : ℕ → ℕ → α) :
    (match wa, wb with
     | .mk sa0 va0 sa1 va1 sa2 va2 sa3 va3 sa4 va4 sa5 va5 sa6 va6 sa7 va7,
       .mk sb0 vb0 sb1 vb1 sb2 vb2 sb3 vb3 sb4 vb4 sb5 vb5 sb6 vb6 sb7 vb7 =>
       let pr0 := va0 * vb0
       let same0 := Bool.casesOn sa0 (Bool.casesOn sb0 true false) (Bool.casesOn sb0 false true)
       letStrict p := Bool.casesOn same0 p (p + pr0) ;
       letStrict n := Bool.casesOn same0 (n + pr0) n ;
       let pr1 := va1 * vb1
       let same1 := Bool.casesOn sa1 (Bool.casesOn sb1 true false) (Bool.casesOn sb1 false true)
       letStrict p := Bool.casesOn same1 p (p + pr1) ;
       letStrict n := Bool.casesOn same1 (n + pr1) n ;
       let pr2 := va2 * vb2
       let same2 := Bool.casesOn sa2 (Bool.casesOn sb2 true false) (Bool.casesOn sb2 false true)
       letStrict p := Bool.casesOn same2 p (p + pr2) ;
       letStrict n := Bool.casesOn same2 (n + pr2) n ;
       let pr3 := va3 * vb3
       let same3 := Bool.casesOn sa3 (Bool.casesOn sb3 true false) (Bool.casesOn sb3 false true)
       letStrict p := Bool.casesOn same3 p (p + pr3) ;
       letStrict n := Bool.casesOn same3 (n + pr3) n ;
       let pr4 := va4 * vb4
       let same4 := Bool.casesOn sa4 (Bool.casesOn sb4 true false) (Bool.casesOn sb4 false true)
       letStrict p := Bool.casesOn same4 p (p + pr4) ;
       letStrict n := Bool.casesOn same4 (n + pr4) n ;
       let pr5 := va5 * vb5
       let same5 := Bool.casesOn sa5 (Bool.casesOn sb5 true false) (Bool.casesOn sb5 false true)
       letStrict p := Bool.casesOn same5 p (p + pr5) ;
       letStrict n := Bool.casesOn same5 (n + pr5) n ;
       let pr6 := va6 * vb6
       let same6 := Bool.casesOn sa6 (Bool.casesOn sb6 true false) (Bool.casesOn sb6 false true)
       letStrict p := Bool.casesOn same6 p (p + pr6) ;
       letStrict n := Bool.casesOn same6 (n + pr6) n ;
       let pr7 := va7 * vb7
       let same7 := Bool.casesOn sa7 (Bool.casesOn sb7 true false) (Bool.casesOn sb7 false true)
       letStrict p := Bool.casesOn same7 p (p + pr7) ;
       letStrict n := Bool.casesOn same7 (n + pr7) n ;
       cont p n) =
    cont (dotWeightBlockStep wa wb (p, n)).1 (dotWeightBlockStep wa wb (p, n)).2 := by
  cases wa; cases wb
  elim_nat_strict_sound
  simp only [dotWeightBlockStep, dotWeightOneStep]

lemma dotWeightBlockStep_diff (wa wb : Weight8) (pn : ℕ × ℕ) :
    (((dotWeightBlockStep wa wb pn).1 : ℤ) - ((dotWeightBlockStep wa wb pn).2 : ℤ)) =
      ((pn.1 : ℤ) - (pn.2 : ℤ)) +
        ∑ j ∈ Finset.range 8, weightBlockSigned wa j * weightBlockSigned wb j := by
  cases wa; cases wb
  simp only [dotWeightBlockStep, dotWeightOneStep_diff]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    weightBlockSigned, weightBlockSign, weightBlockMag]
  ring

lemma sum_blocks_eight_eq {f : ℕ → ℤ} :
    (∑ q ∈ Finset.range 104, f q) =
      ∑ bi ∈ Finset.range 13, ∑ j ∈ Finset.range 8, f (8 * bi + j) := by
  have hind : ∀ B : ℕ,
      (∑ q ∈ Finset.range (8 * B), f q) =
        ∑ bi ∈ Finset.range B, ∑ j ∈ Finset.range 8, f (8 * bi + j) := by
    intro B; induction B with
    | zero => simp
    | succ B ih =>
        rw [Finset.sum_range_succ (f := fun bi => _), ← ih]
        have hstep : 8 * (B + 1) = 8 * B + 8 := by omega_safe
        rw [hstep]
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
        ring
  simpa using hind 13

lemma dotWeightFull_sound (u v : Weight104) :
    let res := dotWeight104Shr10 u v
    (if res.neg = true then -(res.mag : ℤ) else (res.mag : ℤ)) =
      intShrFloor 10 (∑ q ∈ Finset.range 104, weightSigned u q * weightSigned v q) ∧
    (res.mag : ℤ) =
      |intShrFloor 10 (∑ q ∈ Finset.range 104, weightSigned u q * weightSigned v q)| := by
  intro res
  have hfold : ∃ p n : ℕ,
      res = Bool.casesOn (motive := fun _ => SignedScalar) (Nat.ble n p)
        (.mk true (((n - p) + ((1 <<< 10) - 1)) >>> 10))
        (.mk false ((p - n) >>> 10)) ∧
      ((p : ℤ) - (n : ℤ)) = ∑ q ∈ Finset.range 104, weightSigned u q * weightSigned v q := by
    dsimp only [res]
    unfold dotWeight104Shr10
    iterate 13 rw [match_dotWeightBlock_elim]
    refine ⟨_, _, rfl, ?_⟩
    iterate 13 rw [dotWeightBlockStep_diff]
    rw [sum_blocks_eight_eq]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, sub_self]
    unfold weightSigned
    have hblk_eq : ∀ (bi : ℕ), bi < 13 →
        (∑ j ∈ Finset.range 8,
          weightBlockSigned (weightBlock u ((8 * bi + j) / 8)) ((8 * bi + j) % 8) *
            weightBlockSigned (weightBlock v ((8 * bi + j) / 8)) ((8 * bi + j) % 8)) =
        ∑ j ∈ Finset.range 8,
          weightBlockSigned (weightBlock u bi) j * weightBlockSigned (weightBlock v bi) j := by
      intro bi _
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt := Finset.mem_range.mp hj
      have hd1 : (8 * bi + j) / 8 = bi := by omega_safe
      have hd2 : (8 * bi + j) % 8 = j := by omega_safe
      rw [hd1, hd2]
    iterate 13 rw [hblk_eq _ (by decide)]
    simp only [weightBlock]
    ring
  rcases hfold with ⟨p, n, hres, hdiff⟩
  set D : ℤ := ∑ q ∈ Finset.range 104, weightSigned u q * weightSigned v q
  have h10 : ((1 <<< 10) - 1 : ℕ) = 1023 := by decide
  by_cases hle : n ≤ p
  · have hble : Nat.ble n p = true := Nat.ble_eq.mpr hle
    rw [hres, hble]
    simp only [Bool.false_eq_true, ↓reduceIte, nat_shiftRight_eq_div_pow]
    set qNat : ℕ := (p - n) / 2 ^ 10
    have hD_eq : D = ((p - n : ℕ) : ℤ) := by rw [← hdiff, Nat.cast_sub hle]
    have hdiv := Nat.div_add_mod (p - n) (2 ^ 10)
    have hdiv_z : ((2 ^ 10 : ℕ) : ℤ) * (qNat : ℤ) + (((p - n) % 2 ^ 10 : ℕ) : ℤ) = D := by
      rw [hD_eq]; exact_mod_cast hdiv
    have hmod_nn : (0 : ℤ) ≤ (((p - n) % 2 ^ 10 : ℕ) : ℤ) := Nat.cast_nonneg _
    have hmod_lt : (((p - n) % 2 ^ 10 : ℕ) : ℤ) < ((2 ^ 10 : ℕ) : ℤ) := by
      exact_mod_cast Nat.mod_lt (p - n) (by decide)
    have huniq := intShrFloor_unique 10 D (qNat : ℤ) (by linarith) (by linarith)
    rw [huniq]
    exact ⟨rfl, (abs_of_nonneg (Nat.cast_nonneg qNat)).symm⟩
  · have hgt : p < n := not_le.mp hle
    have hble : Nat.ble n p = false := by
      cases hB : Nat.ble n p with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp hB) hle
    rw [hres, hble]
    simp only [↓reduceIte, h10, nat_shiftRight_eq_div_pow]
    set m : ℕ := n - p
    have hm_pos : 0 < m := by dsimp only [m]; omega_safe
    have hD_eq : D = -(m : ℤ) := by
      dsimp only [m]; rw [← hdiff, Nat.cast_sub (le_of_lt hgt)]; ring
    set j : ℕ := (m - 1) / 1024
    set s : ℕ := (m - 1) % 1024
    have hs_lt : s < 1024 := Nat.mod_lt (m - 1) (by decide)
    have hm_div : 1024 * j + s = m - 1 := Nat.div_add_mod (m - 1) 1024
    have hq_eq : (m + 1023) / 2 ^ 10 = j + 1 := by
      have : m + 1023 = (j + 1) * 1024 + s := by omega_safe
      rw [show (2 ^ 10 : ℕ) = 1024 by decide, this,
        Nat.add_mul_div_right _ _ (by decide : 0 < 1024),
        Nat.div_eq_of_lt hs_lt, zero_add]
    rw [hq_eq]
    have hrem : D - ((2 ^ 10 : ℕ) : ℤ) * (-(((j + 1 : ℕ) : ℤ))) = (1023 : ℤ) - (s : ℤ) := by
      rw [hD_eq]
      have hm_z : (1024 : ℤ) * (j : ℤ) + (s : ℤ) + 1 = (m : ℤ) := by
        have : 1024 * j + s + 1 = m := by omega_safe
        exact_mod_cast this
      have : ((2 ^ 10 : ℕ) : ℤ) = 1024 := by norm_num
      push_cast; linarith
    have hs_z : (0 : ℤ) ≤ (s : ℤ) ∧ (s : ℤ) < 1024 := ⟨Nat.cast_nonneg s, by exact_mod_cast hs_lt⟩
    have h1024 : ((2 ^ 10 : ℕ) : ℤ) = 1024 := by norm_num
    have huniq := intShrFloor_unique 10 D (-(((j + 1 : ℕ) : ℤ))) (by linarith) (by linarith)
    rw [huniq]
    refine ⟨rfl, ?_⟩
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

def dotPolyBlockStep (wb : Weight8) (b : Block8) (acc : ℕ) : ℕ :=
  match wb, b with
  | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7,
    .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    let step (s : Bool) (v a ac : ℕ) : ℕ := Bool.casesOn s (ac + v * a) (ac - v * a)
    step s7 v7 a7 (step s6 v6 a6 (step s5 v5 a5 (step s4 v4 a4
      (step s3 v3 a3 (step s2 v2 a2 (step s1 v1 a1 (step s0 v0 a0 acc)))))))

lemma match_dotPolyBlock_elim {α : Type} (wb : Weight8) (b : Block8) (acc : ℕ)
    (cont : ℕ → α) :
    (match wb, b with
     | .mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7,
       .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
       letStrict acc := Nat.casesOn v0 acc (fun _ => Bool.casesOn s0 (acc + v0 * a0) (acc - v0 * a0)) ;
       letStrict acc := Nat.casesOn v1 acc (fun _ => Bool.casesOn s1 (acc + v1 * a1) (acc - v1 * a1)) ;
       letStrict acc := Nat.casesOn v2 acc (fun _ => Bool.casesOn s2 (acc + v2 * a2) (acc - v2 * a2)) ;
       letStrict acc := Nat.casesOn v3 acc (fun _ => Bool.casesOn s3 (acc + v3 * a3) (acc - v3 * a3)) ;
       letStrict acc := Nat.casesOn v4 acc (fun _ => Bool.casesOn s4 (acc + v4 * a4) (acc - v4 * a4)) ;
       letStrict acc := Nat.casesOn v5 acc (fun _ => Bool.casesOn s5 (acc + v5 * a5) (acc - v5 * a5)) ;
       letStrict acc := Nat.casesOn v6 acc (fun _ => Bool.casesOn s6 (acc + v6 * a6) (acc - v6 * a6)) ;
       letStrict acc := Nat.casesOn v7 acc (fun _ => Bool.casesOn s7 (acc + v7 * a7) (acc - v7 * a7)) ;
       cont acc) =
    cont (dotPolyBlockStep wb b acc) := by
  cases wb; cases b
  elim_nat_strict_sound
  simp only [signedTermStep_eq, dotPolyBlockStep]

lemma dotPolyBlockStep_sound {K M : ℕ} (wb : Weight8) (b : Block8) (acc : ℕ)
    (cAcc : ℕ → ℤ) (cSlot : ℕ → ℕ → ℤ)
    (hAcc_mod : PackedMod K acc cAcc)
    (hSlot_mod : ∀ j < 8, PackedMod K (blockSlot b j) (cSlot j))
    (hMag : ∀ j < 8, weightBlockMag wb j ≤ 2 ^ 35)
    (hSlot_lt : ∀ j < 8, blockSlot b j ≤ M)
    (hSlack : 8 * 2 ^ 35 * M ≤ acc) :
    PackedMod K (dotPolyBlockStep wb b acc)
      (fun k => cAcc k + ∑ j ∈ Finset.range 8, weightBlockSigned wb j * cSlot j k) ∧
    acc - 8 * 2 ^ 35 * M ≤ dotPolyBlockStep wb b acc := by
  have hone : ∀ {s : Bool} {v a ac : ℕ} {cA cX : ℕ → ℤ} {rem : ℕ},
      PackedMod K ac cA → PackedMod K a cX →
      v ≤ 2 ^ 35 → a ≤ M → (rem + 1) * 2 ^ 35 * M ≤ ac →
      PackedMod K (Bool.casesOn (motive := fun _ => ℕ) s (ac + v * a) (ac - v * a))
        (fun k => cA k + (if s = true then -(v : ℤ) else (v : ℤ)) * cX k) ∧
      ac - 2 ^ 35 * M ≤ Bool.casesOn (motive := fun _ => ℕ) s (ac + v * a) (ac - v * a) := by
    intro s v a ac cA cX rem h1 h2 hv ha hsl
    have hva : v * a ≤ 2 ^ 35 * M := Nat.mul_le_mul hv ha
    have hva_ac : v * a ≤ ac := le_trans hva (by nlinarith)
    refine ⟨packedMod_add_signed_mul h1 h2 (fun _ => hva_ac), ?_⟩
    cases s <;> simp <;> omega_safe
  cases wb with
  | mk s0 v0 s1 v1 s2 v2 s3 v3 s4 v4 s5 v5 s6 v6 s7 v7 =>
  cases b with
  | mk a0 a1 a2 a3 a4 a5 a6 a7 =>
  dsimp only [dotPolyBlockStep]
  obtain ⟨m0, l0⟩ := hone (rem := 7) hAcc_mod (hSlot_mod 0 (by decide))
    (hMag 0 (by decide)) (hSlot_lt 0 (by decide)) (by simpa using hSlack)
  obtain ⟨m1, l1⟩ := hone (rem := 6) m0 (hSlot_mod 1 (by decide))
    (hMag 1 (by decide)) (hSlot_lt 1 (by decide)) (by omega_safe)
  obtain ⟨m2, l2⟩ := hone (rem := 5) m1 (hSlot_mod 2 (by decide))
    (hMag 2 (by decide)) (hSlot_lt 2 (by decide)) (by omega_safe)
  obtain ⟨m3, l3⟩ := hone (rem := 4) m2 (hSlot_mod 3 (by decide))
    (hMag 3 (by decide)) (hSlot_lt 3 (by decide)) (by omega_safe)
  obtain ⟨m4, l4⟩ := hone (rem := 3) m3 (hSlot_mod 4 (by decide))
    (hMag 4 (by decide)) (hSlot_lt 4 (by decide)) (by omega_safe)
  obtain ⟨m5, l5⟩ := hone (rem := 2) m4 (hSlot_mod 5 (by decide))
    (hMag 5 (by decide)) (hSlot_lt 5 (by decide)) (by omega_safe)
  obtain ⟨m6, l6⟩ := hone (rem := 1) m5 (hSlot_mod 6 (by decide))
    (hMag 6 (by decide)) (hSlot_lt 6 (by decide)) (by omega_safe)
  obtain ⟨m7, l7⟩ := hone (rem := 0) m6 (hSlot_mod 7 (by decide))
    (hMag 7 (by decide)) (hSlot_lt 7 (by decide)) (by omega_safe)
  refine ⟨packedMod_congr m7 (fun k _ => ?_), by omega_safe⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    weightBlockSigned, weightBlockSign, weightBlockMag]
  ring

lemma dotPolyFull_sound {K : ℕ} (hK : K ≤ 1472) (w : Weight104) (v : Vec104)
    (cVec : ℕ → ℕ → ℤ)
    (hVec_mod : ∀ q < 104, PackedMod K (vecSlot v q) (cVec q))
    (hMag : ∀ q < 104, weightMag w q ≤ 2 ^ 35)
    (hSlot_lt : ∀ q < 104, vecSlot v q ≤ 2 ^ (1472 * 128)) :
    PackedMod K (dotPolyVec104 ((1 <<< (1472 * 128)) <<< 68) (2 ^ (K * 128) - 1) w v)
      (fun k => ∑ q ∈ Finset.range 104, weightSigned w q * cVec q k) := by
  unfold dotPolyVec104
  iterate 13 rw [match_dotPolyBlock_elim]
  set M : ℕ := 2 ^ (1472 * 128)
  set initSl : ℕ := (1 <<< (1472 * 128)) <<< 68
  have hinit_eq : initSl = 2 ^ 68 * M := by
    dsimp only [initSl, M]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, mul_comm]
  have hblk : ∀ (bi : ℕ), bi < 13 →
      (∀ j < 8, PackedMod K (blockSlot (vecBlock v bi) j) (cVec (8 * bi + j))) ∧
      (∀ j < 8, weightBlockMag (weightBlock w bi) j ≤ 2 ^ 35) ∧
      (∀ j < 8, blockSlot (vecBlock v bi) j ≤ M) := by
    intro bi hbi
    refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · have hq : 8 * bi + j < 104 := by omega_safe
      have hd : (8 * bi + j) / 8 = bi ∧ (8 * bi + j) % 8 = j := by omega_safe
      have := hVec_mod (8 * bi + j) hq
      unfold vecSlot at this; rwa [hd.1, hd.2] at this
    · have hq : 8 * bi + j < 104 := by omega_safe
      have hd : (8 * bi + j) / 8 = bi ∧ (8 * bi + j) % 8 = j := by omega_safe
      have := hMag (8 * bi + j) hq
      unfold weightMag at this; rwa [hd.1, hd.2] at this
    · have hq : 8 * bi + j < 104 := by omega_safe
      have hd : (8 * bi + j) / 8 = bi ∧ (8 * bi + j) % 8 = j := by omega_safe
      have := hSlot_lt (8 * bi + j) hq
      unfold vecSlot at this; rwa [hd.1, hd.2] at this
  have h104_sl : 104 * 2 ^ 35 * M ≤ initSl := by
    rw [hinit_eq]
    exact Nat.mul_le_mul_right M (by decide : 104 * 2 ^ 35 ≤ 2 ^ 68)
  obtain ⟨bA, hA1, hA2⟩ := hblk 0 (by decide)
  obtain ⟨mA, lA⟩ := dotPolyBlockStep_sound w.w0 v.b0 initSl (fun _ => 0) _
    (packedMod_initSlack hK) bA hA1 hA2 (by omega_safe)
  obtain ⟨bB, hB1, hB2⟩ := hblk 1 (by decide)
  obtain ⟨mB, lB⟩ := dotPolyBlockStep_sound w.w1 v.b1 _ _ _ mA bB hB1 hB2 (by omega_safe)
  obtain ⟨bC, hC1, hC2⟩ := hblk 2 (by decide)
  obtain ⟨mC, lC⟩ := dotPolyBlockStep_sound w.w2 v.b2 _ _ _ mB bC hC1 hC2 (by omega_safe)
  obtain ⟨bD, hD1, hD2⟩ := hblk 3 (by decide)
  obtain ⟨mD, lD⟩ := dotPolyBlockStep_sound w.w3 v.b3 _ _ _ mC bD hD1 hD2 (by omega_safe)
  obtain ⟨bE, hE1, hE2⟩ := hblk 4 (by decide)
  obtain ⟨mE, lE⟩ := dotPolyBlockStep_sound w.w4 v.b4 _ _ _ mD bE hE1 hE2 (by omega_safe)
  obtain ⟨bF, hF1, hF2⟩ := hblk 5 (by decide)
  obtain ⟨mF, lF⟩ := dotPolyBlockStep_sound w.w5 v.b5 _ _ _ mE bF hF1 hF2 (by omega_safe)
  obtain ⟨bG, hG1, hG2⟩ := hblk 6 (by decide)
  obtain ⟨mG, lG⟩ := dotPolyBlockStep_sound w.w6 v.b6 _ _ _ mF bG hG1 hG2 (by omega_safe)
  obtain ⟨bH, hH1, hH2⟩ := hblk 7 (by decide)
  obtain ⟨mH, lH⟩ := dotPolyBlockStep_sound w.w7 v.b7 _ _ _ mG bH hH1 hH2 (by omega_safe)
  obtain ⟨bI, hI1, hI2⟩ := hblk 8 (by decide)
  obtain ⟨mI, lI⟩ := dotPolyBlockStep_sound w.w8 v.b8 _ _ _ mH bI hI1 hI2 (by omega_safe)
  obtain ⟨bJ, hJ1, hJ2⟩ := hblk 9 (by decide)
  obtain ⟨mJ, lJ⟩ := dotPolyBlockStep_sound w.w9 v.b9 _ _ _ mI bJ hJ1 hJ2 (by omega_safe)
  obtain ⟨bK, hK1, hK2⟩ := hblk 10 (by decide)
  obtain ⟨mK, lK⟩ := dotPolyBlockStep_sound w.w10 v.b10 _ _ _ mJ bK hK1 hK2 (by omega_safe)
  obtain ⟨bL, hL1, hL2⟩ := hblk 11 (by decide)
  obtain ⟨mL, lL⟩ := dotPolyBlockStep_sound w.w11 v.b11 _ _ _ mK bL hL1 hL2 (by omega_safe)
  obtain ⟨bM, hM1, hM2⟩ := hblk 12 (by decide)
  obtain ⟨mM, _⟩ := dotPolyBlockStep_sound w.w12 v.b12 _ _ _ mL bM hM1 hM2 (by omega_safe)
  apply packedMod_mask
  refine packedMod_congr mM (fun k _ => ?_)
  rw [sum_blocks_eight_eq]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  unfold weightSigned
  have hdm : ∀ (bi j : ℕ), bi < 13 → j < 8 →
      (8 * bi + j) / 8 = bi ∧ (8 * bi + j) % 8 = j := fun _ _ _ _ => by omega_safe
  -- Rewrite `(8 * bi + j) / 8` and `(8 * bi + j) % 8` on each term:
  have hblk_eq : ∀ (bi : ℕ), bi < 13 →
      (∑ j ∈ Finset.range 8,
        weightBlockSigned (weightBlock w ((8 * bi + j) / 8)) ((8 * bi + j) % 8) *
          cVec (8 * bi + j) k) =
      ∑ j ∈ Finset.range 8,
        weightBlockSigned (weightBlock w bi) j * cVec (8 * bi + j) k := by
    intro bi hbi
    refine Finset.sum_congr rfl fun j hj => ?_
    have hd := hdm bi j hbi (Finset.mem_range.mp hj)
    rw [hd.1, hd.2]
  iterate 13 rw [hblk_eq _ (by decide)]
  simp only [weightBlock]
  ring

/-! ### Bit-Sliced Hadamard Multiplication, Row Accumulation, and Outer Loop Soundness -/

lemma repLimbMask_one_and_keep (b : ℕ) (hb : b < 128) :
    repLimbMask 1472 128 1 =
      repLimbMask 1472 128 (2 ^ (128 - b) - 1) &&& repLimbMask 1472 128 1 := by
  have h1 : 1 < 2 ^ 128 := by decide
  have hk : 2 ^ (128 - b) - 1 < 2 ^ 128 :=
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le 128 b))
  rw [repLimbMask_eq_sum 1472 128 1 (by decide) h1,
      repLimbMask_eq_sum 1472 128 (2 ^ (128 - b) - 1) (by decide) hk,
      radix_and_eq 128 (by decide) 1472 _ _ (fun _ _ => hk) (fun _ _ => h1)]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hge : 1 ≤ 128 - b := by omega_safe
  have hand : (2 ^ (128 - b) - 1) &&& 1 = 1 := by
    rcases Nat.exists_eq_add_of_le hge with ⟨m, hm⟩
    rw [hm, Nat.add_comm 1 m, pow_add, pow_one]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    rcases i with _ | i'
    · simp; omega_safe
    · have : (1 : ℕ).testBit (i' + 1) = false :=
        Nat.testBit_lt_two_pow (by decide : 1 < 2 ^ (i' + 1))
      simp [this]
  rw [hand]

lemma bitPlaneMul_eq_sum (uA uB : ℕ → ℕ)
    (hA : ∀ r < 1472, uA r < 2 ^ 34) (hB : ∀ r < 1472, uB r < 2 ^ 34)
    {b : ℕ} (hb : b < 34) :
    let heA := ∑ r ∈ Finset.range 1472, uA r * (2 ^ 128) ^ r
    let heB := ∑ r ∈ Finset.range 1472, uB r * (2 ^ 128) ^ r
    let plane := (((heA >>> b) &&& repLimbMask 1472 128 1) * (2 ^ 128 - 1))
    (heB &&& plane) =
      ∑ r ∈ Finset.range 1472, (((uA r / 2 ^ b) % 2) * uB r) * (2 ^ 128) ^ r := by
  intro heA heB plane
  have hA128 : ∀ r < 1472, uA r < 2 ^ 128 := fun r hr => lt_trans (hA r hr) (by decide)
  have hB128 : ∀ r < 1472, uB r < 2 ^ 128 := fun r hr => lt_trans (hB r hr) (by decide)
  have hbit : (heA >>> b) &&& repLimbMask 1472 128 1 =
      ∑ r ∈ Finset.range 1472, ((uA r / 2 ^ b) % 2) * (2 ^ 128) ^ r := by
    rw [repLimbMask_one_and_keep b (by omega_safe), ← Nat.and_assoc]
    have hshr := swarParallelShr_eq_sum 1472 128 b (by decide) (by omega_safe) uA hA128
    dsimp only [heA]
    rw [hshr, repLimbMask_eq_sum 1472 128 1 (by decide) (by decide)]
    rw [radix_and_eq 128 (by decide) 1472
      (fun r => uA r / 2 ^ b) (fun _ => 1)
      (fun r hr => lt_of_le_of_lt (Nat.div_le_self _ _) (hA128 r hr))
      (fun _ _ => by decide)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hm1 : (uA r / 2 ^ b) &&& 1 = (uA r / 2 ^ b) % 2 := by
      change (uA r / 2 ^ b) &&& (2 ^ 1 - 1) = (uA r / 2 ^ b) % 2
      rw [nat_and_two_pow_sub_one]; rfl
    rw [hm1]
  have hplane : plane =
      ∑ r ∈ Finset.range 1472, (((uA r / 2 ^ b) % 2) * (2 ^ 128 - 1)) * (2 ^ 128) ^ r := by
    dsimp only [plane]
    rw [hbit, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hplane, radix_and_eq 128 (by decide) 1472 uB
    (fun r => ((uA r / 2 ^ b) % 2) * (2 ^ 128 - 1)) hB128
    (fun r _ => by
      rcases Nat.mod_two_eq_zero_or_one (uA r / 2 ^ b) with h0 | h1 <;> simp [h0, h1])]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_lt := Finset.mem_range.mp hr
  rcases Nat.mod_two_eq_zero_or_one (uA r / 2 ^ b) with h0 | h1
  · simp [h0]
  · rw [h1, one_mul, one_mul, nat_and_two_pow_sub_one, Nat.mod_eq_of_lt (hB128 r hr_lt)]

lemma bitSliceTop_eq_sum (uA uB : ℕ → ℕ)
    (hA : ∀ r < 1472, uA r < 2 ^ 34) (hB : ∀ r < 1472, uB r < 2 ^ 34) :
    let heA := ∑ r ∈ Finset.range 1472, uA r * (2 ^ 128) ^ r
    let heB := ∑ r ∈ Finset.range 1472, uB r * (2 ^ 128) ^ r
    let one := repLimbMask 1472 128 1
    let lm := 2 ^ 128 - 1
    let mHi := ((heA >>> 33) &&& one) * lm
    let mLo := ((heA >>> 32) &&& one) * lm
    (((heB &&& mHi) <<< 1) + (heB &&& mLo)) =
      ∑ r ∈ Finset.range 1472, ((uA r / 2 ^ 32) * uB r) * (2 ^ 128) ^ r := by
  intro heA heB one lm mHi mLo
  rw [bitPlaneMul_eq_sum uA uB hA hB (b := 33) (by decide),
      bitPlaneMul_eq_sum uA uB hA hB (b := 32) (by decide),
      Nat.shiftLeft_eq, pow_one, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hlt : uA r < 2 ^ 34 := hA r (Finset.mem_range.mp hr)
  have htop : 2 * ((uA r / 2 ^ 33) % 2) + ((uA r / 2 ^ 32) % 2) = uA r / 2 ^ 32 := by omega_safe
  calc (((uA r / 2 ^ 33) % 2) * uB r) * (2 ^ 128) ^ r * 2 +
        (((uA r / 2 ^ 32) % 2) * uB r) * (2 ^ 128) ^ r
      = ((2 * ((uA r / 2 ^ 33) % 2) + ((uA r / 2 ^ 32) % 2)) * uB r) * (2 ^ 128) ^ r := by ring
    _ = ((uA r / 2 ^ 32) * uB r) * (2 ^ 128) ^ r := by rw [htop]

lemma bitSliceNibble_eq_sum (uA uB : ℕ → ℕ)
    (hA : ∀ r < 1472, uA r < 2 ^ 34) (hB : ∀ r < 1472, uB r < 2 ^ 34)
    {bShift : ℕ} (hb : bShift + 3 < 34) :
    let heA := ∑ r ∈ Finset.range 1472, uA r * (2 ^ 128) ^ r
    let heB := ∑ r ∈ Finset.range 1472, uB r * (2 ^ 128) ^ r
    let one := repLimbMask 1472 128 1
    let lm := 2 ^ 128 - 1
    let mkP (b : ℕ) : ℕ := ((heA >>> b) &&& one) * lm
    let acc := ∑ r ∈ Finset.range 1472, ((uA r / 2 ^ (bShift + 4)) * uB r) * (2 ^ 128) ^ r
    ((acc <<< 4) + ((heB &&& mkP (bShift + 3)) <<< 3) +
      ((heB &&& mkP (bShift + 2)) <<< 2) +
      ((heB &&& mkP (bShift + 1)) <<< 1) +
      (heB &&& mkP bShift)) =
      ∑ r ∈ Finset.range 1472, ((uA r / 2 ^ bShift) * uB r) * (2 ^ 128) ^ r := by
  intro heA heB one lm mkP acc
  rw [bitPlaneMul_eq_sum uA uB hA hB (b := bShift + 3) hb,
      bitPlaneMul_eq_sum uA uB hA hB (b := bShift + 2) (by omega_safe),
      bitPlaneMul_eq_sum uA uB hA hB (b := bShift + 1) (by omega_safe),
      bitPlaneMul_eq_sum uA uB hA hB (b := bShift) (by omega_safe)]
  dsimp only [acc]
  simp only [Nat.shiftLeft_eq, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  set X : ℕ := uA r / 2 ^ bShift
  have hd4 : uA r / 2 ^ (bShift + 4) = X / 16 := by
    dsimp only [X]; rw [pow_add, Nat.div_div_eq_div_mul]; rfl
  have hd3 : uA r / 2 ^ (bShift + 3) = X / 8 := by
    dsimp only [X]; rw [pow_add, Nat.div_div_eq_div_mul]; rfl
  have hd2 : uA r / 2 ^ (bShift + 2) = X / 4 := by
    dsimp only [X]; rw [pow_add, Nat.div_div_eq_div_mul]; rfl
  have hd1 : uA r / 2 ^ (bShift + 1) = X / 2 := by
    dsimp only [X]; rw [pow_add, Nat.div_div_eq_div_mul]; rfl
  rw [hd4, hd3, hd2, hd1]
  have hnib : 16 * (X / 16) + 8 * ((X / 8) % 2) + 4 * ((X / 4) % 2) +
      2 * ((X / 2) % 2) + (X % 2) = X := by omega_safe
  calc ((X / 16) * uB r) * (2 ^ 128) ^ r * 2 ^ 4 +
        (((X / 8) % 2) * uB r) * (2 ^ 128) ^ r * 2 ^ 3 +
        (((X / 4) % 2) * uB r) * (2 ^ 128) ^ r * 2 ^ 2 +
        (((X / 2) % 2) * uB r) * (2 ^ 128) ^ r * 2 ^ 1 +
        ((X % 2) * uB r) * (2 ^ 128) ^ r
      = ((16 * (X / 16) + 8 * ((X / 8) % 2) + 4 * ((X / 4) % 2) +
          2 * ((X / 2) % 2) + (X % 2)) * uB r) * (2 ^ 128) ^ r := by ring
    _ = (X * uB r) * (2 ^ 128) ^ r := by rw [hnib]

lemma hadamardBitSlice_sound (hA hB : ℕ → ℤ)
    (hAbd : ∀ r < 1472, |hA r| ≤ ((2 ^ 32 : ℕ) : ℤ))
    (hBbd : ∀ r < 1472, |hB r| ≤ ((2 ^ 32 : ℕ) : ℤ)) :
    let uA : ℕ → ℕ := fun r => ((((2 ^ 33 : ℕ) : ℤ) + hA r)).toNat
    let uB : ℕ → ℕ := fun r => ((((2 ^ 33 : ℕ) : ℤ) + hB r)).toNat
    let heA := ∑ r ∈ Finset.range 1472, uA r * (2 ^ 128) ^ r
    let heB := ∑ r ∈ Finset.range 1472, uB r * (2 ^ 128) ^ r
    let one := repLimbMask 1472 128 1
    let lm := 2 ^ 128 - 1
    let hadOff := repLimbMask 1472 128 (2 ^ 126 + 2 ^ 66)
    let kp118 := repLimbMask 1472 128 (2 ^ 118 - 1)
    let negB116 := 2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 116)
    let m128 := 2 ^ (1472 * 128) - 1
    extractBitMasks128CPS one lm heA (fun meHi meLo meQ =>
      let acc0 := ((heB &&& meHi) <<< 1) + (heB &&& meLo)
      let prodU := bitSlice4Strict meQ heB acc0
      PackedMod 1472
        (((((prodU + hadOff - ((heA + heB) <<< 33)) >>> 10) &&& kp118) + negB116) &&& m128)
        (fun r => intShrFloor 10 (hA r * hB r))) := by
  intro uA uB heA heB one lm hadOff kp118 negB116 m128
  have huA_cast : ∀ r < 1472, (uA r : ℤ) = ((2 ^ 33 : ℕ) : ℤ) + hA r := by
    intro r hr; dsimp only [uA]
    have := (abs_le.mp (hAbd r hr)).1
    exact Int.toNat_of_nonneg (by linarith)
  have huB_cast : ∀ r < 1472, (uB r : ℤ) = ((2 ^ 33 : ℕ) : ℤ) + hB r := by
    intro r hr; dsimp only [uB]
    have := (abs_le.mp (hBbd r hr)).1
    exact Int.toNat_of_nonneg (by linarith)
  have huA_lt : ∀ r < 1472, uA r < 2 ^ 34 := by
    intro r hr
    have := (abs_le.mp (hAbd r hr)).2
    have hz : (uA r : ℤ) < ((2 ^ 34 : ℕ) : ℤ) := by rw [huA_cast r hr]; linarith
    exact_mod_cast hz
  have huB_lt : ∀ r < 1472, uB r < 2 ^ 34 := by
    intro r hr
    have := (abs_le.mp (hBbd r hr)).2
    have hz : (uB r : ℤ) < ((2 ^ 34 : ℕ) : ℤ) := by rw [huB_cast r hr]; linarith
    exact_mod_cast hz
  unfold extractBitMasks128CPS
  dsimp only [extractBitMasks128CPS.go]
  elim_nat_strict_sound
  simp only [bitSlice4Strict]
  have hprod :
      (let meHi := ((heA >>> 33) &&& one) * lm
       let meLo := ((heA >>> 32) &&& one) * lm
       let mkP (b : ℕ) := ((heA >>> b) &&& one) * lm
       let acc0 := ((heB &&& meHi) <<< 1) + (heB &&& meLo)
       let s28 := (acc0 <<< 4) + ((heB &&& mkP 31) <<< 3) + ((heB &&& mkP 30) <<< 2) + ((heB &&& mkP 29) <<< 1) + (heB &&& mkP 28)
       let s24 := (s28 <<< 4) + ((heB &&& mkP 27) <<< 3) + ((heB &&& mkP 26) <<< 2) + ((heB &&& mkP 25) <<< 1) + (heB &&& mkP 24)
       let s20 := (s24 <<< 4) + ((heB &&& mkP 23) <<< 3) + ((heB &&& mkP 22) <<< 2) + ((heB &&& mkP 21) <<< 1) + (heB &&& mkP 20)
       let s16 := (s20 <<< 4) + ((heB &&& mkP 19) <<< 3) + ((heB &&& mkP 18) <<< 2) + ((heB &&& mkP 17) <<< 1) + (heB &&& mkP 16)
       let s12 := (s16 <<< 4) + ((heB &&& mkP 15) <<< 3) + ((heB &&& mkP 14) <<< 2) + ((heB &&& mkP 13) <<< 1) + (heB &&& mkP 12)
       let s8  := (s12 <<< 4) + ((heB &&& mkP 11) <<< 3) + ((heB &&& mkP 10) <<< 2) + ((heB &&& mkP 9) <<< 1) + (heB &&& mkP 8)
       let s4  := (s8 <<< 4) + ((heB &&& mkP 7) <<< 3) + ((heB &&& mkP 6) <<< 2) + ((heB &&& mkP 5) <<< 1) + (heB &&& mkP 4)
       (s4 <<< 4) + ((heB &&& mkP 3) <<< 3) + ((heB &&& mkP 2) <<< 2) + ((heB &&& mkP 1) <<< 1) + (heB &&& mkP 0)) =
      ∑ r ∈ Finset.range 1472, (uA r * uB r) * (2 ^ 128) ^ r := by
    dsimp only
    rw [bitSliceTop_eq_sum uA uB huA_lt huB_lt]
    rw [bitSliceNibble_eq_sum uA uB huA_lt huB_lt (bShift := 28) (by decide)]
    rw [bitSliceNibble_eq_sum uA uB huA_lt huB_lt (bShift := 24) (by decide)]
    rw [bitSliceNibble_eq_sum uA uB huA_lt huB_lt (bShift := 20) (by decide)]
    rw [bitSliceNibble_eq_sum uA uB huA_lt huB_lt (bShift := 16) (by decide)]
    rw [bitSliceNibble_eq_sum uA uB huA_lt huB_lt (bShift := 12) (by decide)]
    rw [bitSliceNibble_eq_sum uA uB huA_lt huB_lt (bShift := 8) (by decide)]
    rw [bitSliceNibble_eq_sum uA uB huA_lt huB_lt (bShift := 4) (by decide)]
    rw [bitSliceNibble_eq_sum uA uB huA_lt huB_lt (bShift := 0) (by decide)]
    simp [Nat.div_one]
  dsimp only at hprod ⊢
  rw [hprod]
  -- Now identify `prodU + hadOff - ((heA + heB) <<< 33)` limb by limb:
  let dHad : ℕ → ℕ := fun r => ((((2 ^ 126 : ℕ) : ℤ) + hA r * hB r)).toNat
  have hdHad_cast : ∀ r < 1472, (dHad r : ℤ) = ((2 ^ 126 : ℕ) : ℤ) + hA r * hB r := by
    intro r hr
    have hmul : |hA r * hB r| ≤ ((2 ^ 64 : ℕ) : ℤ) := by
      rw [abs_mul]
      have : ((2 ^ 32 : ℕ) : ℤ) * ((2 ^ 32 : ℕ) : ℤ) = ((2 ^ 64 : ℕ) : ℤ) := by norm_num
      nlinarith [hAbd r hr, hBbd r hr, abs_nonneg (hA r), abs_nonneg (hB r)]
    have hlo := (abs_le.mp hmul).1
    exact Int.toNat_of_nonneg (by linarith)
  have hdHad_lt : ∀ r < 1472, dHad r < 2 ^ 128 := by
    intro r hr
    have hmul : |hA r * hB r| ≤ ((2 ^ 64 : ℕ) : ℤ) := by
      rw [abs_mul]
      have : ((2 ^ 32 : ℕ) : ℤ) * ((2 ^ 32 : ℕ) : ℤ) = ((2 ^ 64 : ℕ) : ℤ) := by norm_num
      nlinarith [hAbd r hr, hBbd r hr, abs_nonneg (hA r), abs_nonneg (hB r)]
    have hhi := (abs_le.mp hmul).2
    have hz : (dHad r : ℤ) < ((2 ^ 128 : ℕ) : ℤ) := by rw [hdHad_cast r hr]; linarith
    exact_mod_cast hz
  have hhadOff_eq : hadOff = ∑ r ∈ Finset.range 1472, (2 ^ 126 + 2 ^ 66) * (2 ^ 128) ^ r :=
    repLimbMask_eq_sum 1472 128 (2 ^ 126 + 2 ^ 66) (by decide) (by decide)
  have hlimb_id : ∀ r < 1472,
      uA r * uB r + (2 ^ 126 + 2 ^ 66) = dHad r + (uA r + uB r) * 2 ^ 33 := by
    intro r hr
    have hz : ((uA r * uB r + (2 ^ 126 + 2 ^ 66) : ℕ) : ℤ) =
        ((dHad r + (uA r + uB r) * 2 ^ 33 : ℕ) : ℤ) := by
      push_cast
      rw [huA_cast r hr, huB_cast r hr, hdHad_cast r hr]
      ring
    exact_mod_cast hz
  have hcomb_sum :
      (∑ r ∈ Finset.range 1472, (uA r * uB r) * (2 ^ 128) ^ r) + hadOff -
        ((heA + heB) <<< 33) =
      ∑ r ∈ Finset.range 1472, dHad r * (2 ^ 128) ^ r := by
    have hadd_eq :
        (∑ r ∈ Finset.range 1472, (uA r * uB r) * (2 ^ 128) ^ r) + hadOff =
        (∑ r ∈ Finset.range 1472, dHad r * (2 ^ 128) ^ r) + ((heA + heB) <<< 33) := by
      rw [hhadOff_eq, Nat.shiftLeft_eq]
      dsimp only [heA, heB]
      rw [← Finset.sum_add_distrib, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hid := hlimb_id r (Finset.mem_range.mp hr)
      calc (uA r * uB r) * (2 ^ 128) ^ r + (2 ^ 126 + 2 ^ 66) * (2 ^ 128) ^ r
          = (uA r * uB r + (2 ^ 126 + 2 ^ 66)) * (2 ^ 128) ^ r := by ring
        _ = (dHad r + (uA r + uB r) * 2 ^ 33) * (2 ^ 128) ^ r := by rw [hid]
        _ = dHad r * (2 ^ 128) ^ r + (uA r * (2 ^ 128) ^ r + uB r * (2 ^ 128) ^ r) * 2 ^ 33 := by
            ring
    rw [hadd_eq, Nat.add_sub_cancel]
  rw [hcomb_sum]
  -- Apply `swarParallelShr_eq_sum 1472 128 10`:
  have hshr := swarParallelShr_eq_sum 1472 128 10 (by decide) (by decide) dHad hdHad_lt
  dsimp only [kp118] at hshr ⊢
  rw [hshr]
  have hquot : ∀ r < 1472,
      ((dHad r / 2 ^ 10 : ℕ) : ℤ) = ((2 ^ 116 : ℕ) : ℤ) + intShrFloor 10 (hA r * hB r) := by
    intro r hr
    have hdiv := Nat.div_add_mod (dHad r) (2 ^ 10)
    have hdiv_z : ((2 ^ 10 : ℕ) : ℤ) * ((dHad r / 2 ^ 10 : ℕ) : ℤ) +
        ((dHad r % 2 ^ 10 : ℕ) : ℤ) = (dHad r : ℤ) := by
      exact_mod_cast hdiv
    have hmod_nn : (0 : ℤ) ≤ ((dHad r % 2 ^ 10 : ℕ) : ℤ) := Nat.cast_nonneg _
    have hmod_lt : ((dHad r % 2 ^ 10 : ℕ) : ℤ) < ((2 ^ 10 : ℕ) : ℤ) := by
      exact_mod_cast Nat.mod_lt (dHad r) (by decide)
    have h126 : ((2 ^ 126 : ℕ) : ℤ) = ((2 ^ 10 : ℕ) : ℤ) * ((2 ^ 116 : ℕ) : ℤ) := by norm_num
    have huniq := intShrFloor_unique 10 (hA r * hB r)
      (((dHad r / 2 ^ 10 : ℕ) : ℤ) - ((2 ^ 116 : ℕ) : ℤ))
      (by rw [hdHad_cast r hr, h126] at hdiv_z; linarith)
      (by rw [hdHad_cast r hr, h126] at hdiv_z; linarith)
    linarith
  have h1 : PackedMod 1472 (∑ r ∈ Finset.range 1472, (dHad r / 2 ^ 10) * (2 ^ 128) ^ r)
      (fun r => ((2 ^ 116 : ℕ) : ℤ) + intShrFloor 10 (hA r * hB r)) := by
    unfold PackedMod
    rw [Nat.cast_sum]
    have hs : (∑ r ∈ Finset.range 1472, (((dHad r / 2 ^ 10) * (2 ^ 128) ^ r : ℕ) : ℤ)) =
        ∑ r ∈ Finset.range 1472,
          (((2 ^ 116 : ℕ) : ℤ) + intShrFloor 10 (hA r * hB r)) * ((2 ^ 128 : ℕ) : ℤ) ^ r := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Nat.cast_mul, Nat.cast_pow, hquot r (Finset.mem_range.mp hr)]
    rw [hs, sub_self]; exact dvd_zero _
  set b116 := repLimbMask 1472 128 (2 ^ 116)
  have hb116_eq : b116 = ∑ r ∈ Finset.range 1472, (2 ^ 116) * (2 ^ 128) ^ r :=
    repLimbMask_eq_sum 1472 128 (2 ^ 116) (by decide) (by decide)
  have hb116_le : b116 ≤ 2 ^ (1472 * 128) :=
    le_of_lt (by rw [hb116_eq]; exact sum_lt_pow_mul 128 1472 _ (fun _ _ => by decide))
  have h2 : PackedMod 1472 b116 (fun _ => ((2 ^ 116 : ℕ) : ℤ)) := by
    unfold PackedMod; rw [hb116_eq, Nat.cast_sum]
    simp only [Nat.cast_mul, Nat.cast_pow, sub_self, dvd_zero]
  have hsub := packedMod_sub_mod h1 h2 hb116_le
  exact packedMod_congr hsub (fun _ _ => by ring)

lemma prepOneInnerRow_eq_sum (row : ℕ)
    (hrow_lt : row < 2 ^ (1472 * 36))
    (hslot_bd : ∀ r < 1472, |packed36Coeff row r| ≤ ((2 ^ 32 : ℕ) : ℤ)) :
    applyStrideSteps (mkExpandStrideSteps 11 36 128)
      (row - repLimbMaskStrict 1472 36 ((1 <<< 35) - (1 <<< 33))) =
    ∑ r ∈ Finset.range 1472,
      ((((2 ^ 33 : ℕ) : ℤ) + packed36Coeff row r).toNat) * (2 ^ 128) ^ r := by
  rw [repLimbMaskStrict_eq]
  have hsh35 : ((1 <<< 35) - (1 <<< 33) : ℕ) = 2 ^ 35 - 2 ^ 33 := by decide
  rw [hsh35]
  have hrow_sum : row = ∑ r ∈ Finset.range 1472, natLimb 36 row r * (2 ^ 36) ^ r :=
    nat_eq_sum_natLimb 36 1472 row hrow_lt
  have hsub_sum : repLimbMask 1472 36 (2 ^ 35 - 2 ^ 33) =
      ∑ r ∈ Finset.range 1472, (2 ^ 35 - 2 ^ 33) * (2 ^ 36) ^ r :=
    repLimbMask_eq_sum 1472 36 (2 ^ 35 - 2 ^ 33) (by decide) (by decide)
  let u : ℕ → ℕ := fun r =>
    if r < 1472 then ((((2 ^ 33 : ℕ) : ℤ) + packed36Coeff row r)).toNat else 0
  have hu_lt36 : ∀ r < 2 ^ 11, u r < 2 ^ 36 := by
    intro r _
    dsimp only [u]
    split_ifs with hr
    · have hhi := (abs_le.mp (hslot_bd r hr)).2
      have hlo := (abs_le.mp (hslot_bd r hr)).1
      have hcast : (((((2 ^ 33 : ℕ) : ℤ) + packed36Coeff row r)).toNat : ℤ) =
          ((2 ^ 33 : ℕ) : ℤ) + packed36Coeff row r := Int.toNat_of_nonneg (by linarith)
      have hz : (((((2 ^ 33 : ℕ) : ℤ) + packed36Coeff row r)).toNat : ℤ) < ((2 ^ 36 : ℕ) : ℤ) := by
        rw [hcast]; linarith
      exact_mod_cast hz
    · decide
  have hdiff_eq : row - repLimbMask 1472 36 (2 ^ 35 - 2 ^ 33) =
      ∑ r ∈ Finset.range (2 ^ 11), u r * (2 ^ 36) ^ r := by
    have hsplit : Finset.range (2 ^ 11) = Finset.range 1472 ∪ Finset.Ico 1472 (2 ^ 11) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega_safe
    rw [hsplit, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro r h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega_safe)]
    have htail : ∑ r ∈ Finset.Ico 1472 (2 ^ 11), u r * (2 ^ 36) ^ r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have : ¬ (r < 1472) := by have := (Finset.mem_Ico.mp hr).1; omega_safe
      simp [u, this]
    rw [htail, add_zero]
    have hadd :
        (∑ r ∈ Finset.range 1472, u r * (2 ^ 36) ^ r) +
          repLimbMask 1472 36 (2 ^ 35 - 2 ^ 33) = row := by
      conv_rhs => rw [hrow_sum]
      rw [hsub_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr_lt := Finset.mem_range.mp hr
      dsimp only [u]
      simp only [hr_lt, ↓reduceIte]
      have hlo := (abs_le.mp (hslot_bd r hr_lt)).1
      have hcast : (((((2 ^ 33 : ℕ) : ℤ) + packed36Coeff row r)).toNat : ℤ) =
          ((2 ^ 33 : ℕ) : ℤ) + packed36Coeff row r := Int.toNat_of_nonneg (by linarith)
      have hp_eq : packed36Coeff row r = (natLimb 36 row r : ℤ) - ((2 ^ 35 : ℕ) : ℤ) := by
        unfold packed36Coeff natLimb
        have hm36 : (1 <<< 36) - 1 = 2 ^ 36 - 1 := by decide
        have hb35 : (1 <<< 35 : ℕ) = 2 ^ 35 := by decide
        rw [hm36, hb35, nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow, mul_comm 36 r]
      have hlimb : ((((2 ^ 33 : ℕ) : ℤ) + packed36Coeff row r)).toNat + (2 ^ 35 - 2 ^ 33) =
          natLimb 36 row r := by
        have hz : ((((((2 ^ 33 : ℕ) : ℤ) + packed36Coeff row r)).toNat + (2 ^ 35 - 2 ^ 33) : ℕ) : ℤ) =
            (natLimb 36 row r : ℤ) := by
          rw [Nat.cast_add, hcast, hp_eq, Nat.cast_sub (by decide : 2 ^ 33 ≤ 2 ^ 35)]
          push_cast; ring
        exact_mod_cast hz
      rw [← Nat.add_mul, hlimb]
    rw [← hadd, Nat.add_sub_cancel]
  rw [hdiff_eq,
      applyStrideSteps_mkExpandStrideSteps_eq 11 36 128 (by decide) (by decide) (by decide) u hu_lt36]
  have hsplit : Finset.range (2 ^ 11) = Finset.range 1472 ∪ Finset.Ico 1472 (2 ^ 11) := by
    ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega_safe
  rw [hsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro r h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega_safe)]
  have htail : ∑ r ∈ Finset.Ico 1472 (2 ^ 11), u r * (2 ^ 128) ^ r = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have : ¬ (r < 1472) := by have := (Finset.mem_Ico.mp hr).1; omega_safe
    simp [u, this]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr_lt := Finset.mem_range.mp hr
  dsimp only [u]; simp [hr_lt]

/-! ### Context Characterization, Row Builder, and `computeMiniBandAll128` Soundness -/

def planeMaskOf (u b : ℕ) : ℕ :=
  (((u >>> b) &&& repLimbMask 1472 128 1) * (2 ^ 128 - 1))

def planeQuadsOf (u : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  [(planeMaskOf u 31, planeMaskOf u 30, planeMaskOf u 29, planeMaskOf u 28),
   (planeMaskOf u 27, planeMaskOf u 26, planeMaskOf u 25, planeMaskOf u 24),
   (planeMaskOf u 23, planeMaskOf u 22, planeMaskOf u 21, planeMaskOf u 20),
   (planeMaskOf u 19, planeMaskOf u 18, planeMaskOf u 17, planeMaskOf u 16),
   (planeMaskOf u 15, planeMaskOf u 14, planeMaskOf u 13, planeMaskOf u 12),
   (planeMaskOf u 11, planeMaskOf u 10, planeMaskOf u 9, planeMaskOf u 8),
   (planeMaskOf u 7, planeMaskOf u 6, planeMaskOf u 5, planeMaskOf u 4),
   (planeMaskOf u 3, planeMaskOf u 2, planeMaskOf u 1, planeMaskOf u 0)]

lemma extractBitMasks_eq {α : Type} (u : ℕ)
    (k : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → α) :
    extractBitMasks128CPS (repLimbMask 1472 128 1) (2 ^ 128 - 1) u k =
      k (planeMaskOf u 33) (planeMaskOf u 32) (planeQuadsOf u) := by
  unfold extractBitMasks128CPS
  dsimp only [extractBitMasks128CPS.go]
  elim_nat_strict_sound
  simp only [planeMaskOf, planeQuadsOf]

lemma repLimbMask_and_pow_sub_one {N K val : ℕ}
    (hle : K ≤ N) (hN : N < 65536) (hval : val < 2 ^ 128) :
    (repLimbMask N 128 val) &&& (2 ^ (K * 128) - 1) = repLimbMask K 128 val := by
  rw [nat_and_two_pow_sub_one,
      repLimbMask_eq_sum N 128 val hN hval,
      repLimbMask_eq_sum K 128 val (lt_of_le_of_lt hle hN) hval]
  have hsplit : Finset.range N = Finset.range K ∪ Finset.Ico K N := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega_safe
  rw [hsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro k h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega_safe)]
  have hhigh : ∃ q : ℕ, (∑ i ∈ Finset.Ico K N, val * (2 ^ 128) ^ i) = q * 2 ^ (K * 128) := by
    have hdvd : 2 ^ (K * 128) ∣ ∑ i ∈ Finset.Ico K N, val * (2 ^ 128) ^ i := by
      refine Finset.dvd_sum fun i hi => ?_
      have hge : K ≤ i := (Finset.mem_Ico.mp hi).1
      have hpow : (2 ^ 128) ^ i = (2 ^ 128) ^ (i - K) * 2 ^ (K * 128) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega_safe
      rw [hpow, ← mul_assoc]
      exact dvd_mul_left _ _
    rcases hdvd with ⟨q, hq⟩
    exact ⟨q, by rw [hq, mul_comm]⟩
  rcases hhigh with ⟨q, hq⟩
  rw [hq, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (sum_lt_pow_mul 128 K (fun _ => val) (fun _ _ => hval))

def canonicalCtx : MiniBandCtx128 :=
  mkMiniBandCtx128CPS id

lemma mkMiniBandCtx_eq {α : Type} (k : MiniBandCtx128 → α) :
    mkMiniBandCtx128CPS k = k canonicalCtx := by
  unfold canonicalCtx mkMiniBandCtx128CPS
  generalize (1 <<< (1472 * 128)) = modFull
  generalize repLimbMaskStrict 1472 36 ((1 <<< 35) - (1 <<< 33)) = subBias
  generalize repLimbMaskStrict 1472 128 1 = oneLimb
  generalize repLimbMaskStrict 1472 128 ((1 <<< 126) + (1 <<< 66)) = hadOff
  generalize repLimbMaskStrict 1472 128 ((1 <<< 118) - 1) = keepWide
  generalize repLimbMaskStrict 1472 128 (1 <<< 116) = bWide
  generalize repLimbMaskStrict 1472 128 (1 <<< 126) = biasFull
  generalize repLimbMaskStrict 1472 128 (1 <<< 53) = rHalf
  generalize repLimbMaskStrict 1472 128 ((1 <<< 74) - 1) = keepMid
  generalize repLimbMaskStrict 1472 128 (1 <<< 72) = bMid
  generalize repLimbMaskStrict 1472 128 ((1 <<< 96) - 1) = keepHi
  generalize repLimbMaskStrict 1472 128 (1 <<< 94) = bHi
  generalize repLimbMaskStrict 41 128 (1 <<< 126) = bPeng
  generalize ((1 <<< 128) - 1) = lMask; generalize (packTreeConsume 128 (1 <<< 126) 6 mkPengQ1Scaled54).1 = uPeng
  elim_nat_strict_sound
  rfl

lemma canonicalCtx_fields :
    canonicalCtx.sub35To33 = repLimbMaskStrict 1472 36 ((1 <<< 35) - (1 <<< 33)) ∧
    canonicalCtx.one128 = repLimbMask 1472 128 1 ∧
    canonicalCtx.limbMask128 = 2 ^ 128 - 1 ∧
    canonicalCtx.mod128 = 2 ^ (1472 * 128) ∧
    canonicalCtx.mask128 = 2 ^ (1472 * 128) - 1 ∧
    canonicalCtx.initSlack128 = (1 <<< (1472 * 128)) <<< 68 ∧
    canonicalCtx.initVec128 = mkConstVec104 ((1 <<< (1472 * 128)) <<< 68) ∧
    canonicalCtx.hadOffset128 = repLimbMask 1472 128 (2 ^ 126 + 2 ^ 66) ∧
    canonicalCtx.keep118_128 = repLimbMask 1472 128 (2 ^ 118 - 1) ∧
    canonicalCtx.negBias116_128 = 2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 116) ∧
    canonicalCtx.bias128Full = repLimbMask 1472 128 (2 ^ 126) ∧
    canonicalCtx.rHalf54_128 = repLimbMask 1472 128 (2 ^ 53) ∧
    canonicalCtx.keep74_128 = repLimbMask 1472 128 (2 ^ 74 - 1) ∧
    canonicalCtx.addAfter54_128 = 2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 72) ∧
    canonicalCtx.keep96_128 = repLimbMask 1472 128 (2 ^ 96 - 1) ∧
    canonicalCtx.addAfter32_128 = 2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 94) ∧
    PackedMod 1472 canonicalCtx.q1Packed41_128 pengQuantSeq := by
  have hctx_def : canonicalCtx =
      { sub35To33 := repLimbMaskStrict 1472 36 ((1 <<< 35) - (1 <<< 33)),
        one128 := repLimbMaskStrict 1472 128 1,
        limbMask128 := (1 <<< 128) - 1,
        mod128 := 1 <<< (1472 * 128),
        mask128 := (1 <<< (1472 * 128)) - 1,
        initSlack128 := (1 <<< (1472 * 128)) <<< 68,
        initVec128 := mkConstVec104 ((1 <<< (1472 * 128)) <<< 68),
        hadOffset128 := repLimbMaskStrict 1472 128 ((1 <<< 126) + (1 <<< 66)),
        keep118_128 := repLimbMaskStrict 1472 128 ((1 <<< 118) - 1),
        negBias116_128 := (1 <<< (1472 * 128)) - repLimbMaskStrict 1472 128 (1 <<< 116),
        bias128Full := repLimbMaskStrict 1472 128 (1 <<< 126),
        rHalf54_128 := repLimbMaskStrict 1472 128 (1 <<< 53),
        keep74_128 := repLimbMaskStrict 1472 128 ((1 <<< 74) - 1),
        addAfter54_128 := (1 <<< (1472 * 128)) - repLimbMaskStrict 1472 128 (1 <<< 72),
        keep96_128 := repLimbMaskStrict 1472 128 ((1 <<< 96) - 1),
        addAfter32_128 := (1 <<< (1472 * 128)) - repLimbMaskStrict 1472 128 (1 <<< 94),
        q1Packed41_128 :=
          ((packTreeConsume 128 (1 <<< 126) 6 mkPengQ1Scaled54).1 + (1 <<< (1472 * 128)) -
            repLimbMaskStrict 41 128 (1 <<< 126)) &&& ((1 <<< (1472 * 128)) - 1) } := by
    unfold canonicalCtx mkMiniBandCtx128CPS
    generalize (1 <<< (1472 * 128)) = modFull
    generalize repLimbMaskStrict 1472 36 ((1 <<< 35) - (1 <<< 33)) = subBias
    generalize repLimbMaskStrict 1472 128 1 = oneLimb
    generalize repLimbMaskStrict 1472 128 ((1 <<< 126) + (1 <<< 66)) = hadOff
    generalize repLimbMaskStrict 1472 128 ((1 <<< 118) - 1) = keepWide
    generalize repLimbMaskStrict 1472 128 (1 <<< 116) = bWide
    generalize repLimbMaskStrict 1472 128 (1 <<< 126) = biasFull
    generalize repLimbMaskStrict 1472 128 (1 <<< 53) = rHalf
    generalize repLimbMaskStrict 1472 128 ((1 <<< 74) - 1) = keepMid
    generalize repLimbMaskStrict 1472 128 (1 <<< 72) = bMid
    generalize repLimbMaskStrict 1472 128 ((1 <<< 96) - 1) = keepHi
    generalize repLimbMaskStrict 1472 128 (1 <<< 94) = bHi
    generalize repLimbMaskStrict 41 128 (1 <<< 126) = bPeng
    generalize ((1 <<< 128) - 1) = lMask; generalize (packTreeConsume 128 (1 <<< 126) 6 mkPengQ1Scaled54).1 = uPeng
    elim_nat_strict_sound
    rfl
  rw [hctx_def]
  dsimp only
  have hs128 : (1 <<< 128 : ℕ) = 2 ^ 128 := by decide
  have hsFull : (1 <<< (1472 * 128) : ℕ) = 2 ^ (1472 * 128) := by
    rw [Nat.shiftLeft_eq, one_mul]
  have hsHad : ((1 <<< 126) + (1 <<< 66) : ℕ) = 2 ^ 126 + 2 ^ 66 := by decide
  have hs118 : ((1 <<< 118) - 1 : ℕ) = 2 ^ 118 - 1 := by decide
  have hs116 : (1 <<< 116 : ℕ) = 2 ^ 116 := by decide
  have hs126 : (1 <<< 126 : ℕ) = 2 ^ 126 := by decide
  have hs53  : (1 <<< 53 : ℕ) = 2 ^ 53 := by decide
  have hs74  : ((1 <<< 74) - 1 : ℕ) = 2 ^ 74 - 1 := by decide
  have hs72  : (1 <<< 72 : ℕ) = 2 ^ 72 := by decide
  have hs96  : ((1 <<< 96) - 1 : ℕ) = 2 ^ 96 - 1 := by decide
  have hs94  : (1 <<< 94 : ℕ) = 2 ^ 94 := by decide
  refine ⟨rfl, ?_, ?_, hsFull, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [repLimbMaskStrict_eq]
  · simp [hs128]
  · simp [hsFull]
  · simp [repLimbMaskStrict_eq, hsHad]
  · simp [repLimbMaskStrict_eq, hs118]
  · simp [repLimbMaskStrict_eq, hsFull, hs116]
  · simp [repLimbMaskStrict_eq, hs126]
  · simp [repLimbMaskStrict_eq, hs53]
  · simp [repLimbMaskStrict_eq, hs74]
  · simp [repLimbMaskStrict_eq, hsFull, hs72]
  · simp [repLimbMaskStrict_eq, hs96]
  · simp [repLimbMaskStrict_eq, hsFull, hs94]
  · -- Prove `PackedMod 1472 q1Packed41_128 pengQuantSeq`:
    obtain ⟨hlen41, hbd41, _⟩ := pengQuantSeq_facts
    obtain ⟨_, hcnt_eq, hrem_nil, hu41_eval⟩ :=
      packTreeConsume_sound 128 (1 <<< 126) 6 mkPengQ1Scaled54 hbd41
    set res := packTreeConsume 128 (1 <<< 126) 6 mkPengQ1Scaled54
    have hnil : res.2.2 = [] := hrem_nil (by rw [hlen41]; decide)
    have hcnt : res.2.1 = 41 := (hcnt_eq hnil).trans hlen41
    have htake : mkPengQ1Scaled54.take res.2.1 = mkPengQ1Scaled54 := by
      rw [hcnt, ← hlen41, List.take_length]
    rw [htake] at hu41_eval
    rw [evalRadixInt_add_const ((2 ^ 128 : ℕ) : ℤ) ((1 <<< 126 : ℕ) : ℤ) mkPengQ1Scaled54,
        hlen41] at hu41_eval
    have hrep41 : repLimbMaskStrict 41 128 (1 <<< 126) =
        ∑ i ∈ Finset.range 41, (2 ^ 126) * (2 ^ 128) ^ i := by
      rw [repLimbMaskStrict_eq, hs126]
      exact repLimbMask_eq_sum 41 128 (2 ^ 126) (by decide) (by decide)
    have hrep41_le : repLimbMaskStrict 41 128 (1 <<< 126) ≤ 1 <<< (1472 * 128) := by
      rw [hsFull, hrep41]
      exact le_of_lt (lt_trans
        (sum_lt_pow_mul 128 41 (fun _ => 2 ^ 126) (fun _ _ => by decide))
        (Nat.pow_lt_pow_right (by decide) (by decide : 41 * 128 < 1472 * 128)))
    have hsum_eval : evalRadixInt ((2 ^ 128 : ℕ) : ℤ) mkPengQ1Scaled54 =
        ∑ k ∈ Finset.range 1472, pengQuantSeq k * ((2 ^ 128 : ℕ) : ℤ) ^ k := by
      rw [evalRadixInt_eq_sum_getD, hlen41]
      have hsplit : Finset.range 1472 = Finset.range 41 ∪ Finset.Ico 41 1472 := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega_safe
      rw [hsplit, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro k h1 h2
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega_safe)]
      have htail : ∑ k ∈ Finset.Ico 41 1472, pengQuantSeq k * ((2 ^ 128 : ℕ) : ℤ) ^ k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [pengQuantSeq_eq_zero_of_ge (Finset.mem_Ico.mp hk).1, zero_mul]
      rw [htail, add_zero]; rfl
    rw [hsFull]
    apply packedMod_mask
    unfold PackedMod
    rw [Nat.cast_sub (le_trans hrep41_le (Nat.le_add_left _ _)), Nat.cast_add, hsFull]
    have hrep41_z : (repLimbMaskStrict 41 128 (1 <<< 126) : ℤ) =
        ∑ i ∈ Finset.range 41, ((1 <<< 126 : ℕ) : ℤ) * ((2 ^ 128 : ℕ) : ℤ) ^ i := by
      rw [hrep41, hs126, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [Nat.cast_mul, Nat.cast_pow]
    have hcancel : (res.1 : ℤ) + (((2 ^ (1472 * 128) : ℕ) : ℤ)) -
        (repLimbMaskStrict 41 128 (1 <<< 126) : ℤ) -
        (∑ k ∈ Finset.range 1472, pengQuantSeq k * ((2 ^ 128 : ℕ) : ℤ) ^ k) =
        (((2 ^ (1472 * 128) : ℕ) : ℤ)) := by
      rw [hu41_eval, hrep41_z, hsum_eval]; ring
    rw [hcancel]
    exact dvd_refl _

lemma strictRevCols_eq {β : Type} :
    ∀ (xs acc : List Col128) (k : List Col128 → β),
      strictRevCols128 xs acc k = k (xs.reverse ++ acc)
  | [], acc, k => by simp [strictRevCols128]
  | x :: xs, acc, k => by
      simp [strictRevCols128, strictRevCols_eq xs (x :: acc) k, List.reverse_cons]

lemma strictRevRowRes_eq {β : Type} :
    ∀ (xs acc : List RowResult128) (k : List RowResult128 → β),
      strictRevRowRes128 xs acc k = k (xs.reverse ++ acc)
  | [], acc, k => by simp [strictRevRowRes128]
  | x :: xs, acc, k => by
      simp [strictRevRowRes128, strictRevRowRes_eq xs (x :: acc) k, List.reverse_cons]

/-- Specification of a preprocessed frequency column `Col128` at index `n < 633`. -/
def ColSpec (n : ℕ) (col : Col128) : Prop :=
  n < 633 ∧
  col.he128 = ∑ r ∈ Finset.range 1472,
    ((((2 ^ 33 : ℕ) : ℤ) + innerEvenInt n r).toNat) * (2 ^ 128) ^ r ∧
  col.ho128 = ∑ r ∈ Finset.range 1472,
    ((((2 ^ 33 : ℕ) : ℤ) + innerOddInt n r).toNat) * (2 ^ 128) ^ r ∧
  (∀ q < 104, weightSigned col.veW q = outerVeInt q n ∧ weightMag col.veW q ≤ 2 ^ 35) ∧
  (∀ q < 104, weightSigned col.voW q = outerVoInt q n ∧ weightMag col.voW q ≤ 2 ^ 35)

lemma prepCols_sound {nStart : ℕ} (hn : nStart ≤ 633) (acc : List Col128)
    (k : List Col128 → ℕ) :
    ∃ cols : List Col128,
      prepCols128 canonicalCtx.sub35To33 (mkExpandStrideSteps 11 36 128)
        (allInnerEvenRows36.drop nStart) (allInnerOddRows36.drop nStart)
        (vePackedCols36.drop nStart) (voPackedCols36.drop nStart) acc k =
      k (acc.reverse ++ cols) ∧
      cols.length = 633 - nStart ∧
      ∀ i < 633 - nStart, ∃ c : Col128, cols[i]? = some c ∧ ColSpec (nStart + i) c := by
  have hlen_he : allInnerEvenRows36.length = 633 := innerStaticHeader_facts.2.2.2.2.1
  have hlen_ho : allInnerOddRows36.length = 633 := innerStaticHeader_facts.2.2.2.2.2.1
  have hlen_ve : vePackedCols36.length = 633 := (checkAll104SlotsL1_imp outerRightFactorVeL1_ok).1
  have hlen_vo : voPackedCols36.length = 633 := (checkAll104SlotsL1_imp outerRightFactorVoL1_ok).1
  set rem := 633 - nStart with hrem_def
  have hwalk : ∀ (m : ℕ) (pos : ℕ) (ac : List Col128),
      pos + m = 633 →
      ∃ cols : List Col128,
        prepCols128 canonicalCtx.sub35To33 (mkExpandStrideSteps 11 36 128)
          (allInnerEvenRows36.drop pos) (allInnerOddRows36.drop pos)
          (vePackedCols36.drop pos) (voPackedCols36.drop pos) ac k =
        k (ac.reverse ++ cols) ∧
        cols.length = m ∧
        ∀ i < m, ∃ c : Col128, cols[i]? = some c ∧ ColSpec (pos + i) c := by
    intro m; induction m with
    | zero =>
        intro pos ac hpos
        have hp : pos = 633 := by omega_safe
        subst hp
        have hd1 : allInnerEvenRows36.drop 633 = [] := List.drop_eq_nil_of_le (by omega_safe)
        rw [hd1]
        unfold prepCols128
        rw [strictRevCols_eq]
        exact ⟨[], by simp, rfl, fun i hi => by omega_safe⟩
    | succ m ih =>
        intro pos ac hpos
        have hlt : pos < 633 := by omega_safe
        have hcons_list : ∀ (xs : List ℕ), xs.length = 633 →
            xs.drop pos = xs.getD pos 0 :: xs.drop (pos + 1) := by
          intro xs hxl
          have hlt_x : pos < xs.length := by omega_safe
          rw [← List.cons_getElem_drop_succ (h := hlt_x)]
          congr 1
          rw [List.getD, List.getElem?_eq_getElem hlt_x, Option.getD_some]
        rw [hcons_list allInnerEvenRows36 hlen_he,
            hcons_list allInnerOddRows36 hlen_ho,
            hcons_list vePackedCols36 hlen_ve,
            hcons_list voPackedCols36 hlen_vo]
        unfold prepCols128
        elim_nat_strict_sound
        obtain ⟨veW, hve_eq, hveW⟩ := unpackWeightFull_sound (vePackedCols36.getD pos 0) _
        rw [hve_eq]; dsimp only
        obtain ⟨voW, hvo_eq, hvoW⟩ := unpackWeightFull_sound (voPackedCols36.getD pos 0) _
        rw [hvo_eq]; dsimp only
        set colHere : Col128 :=
          .mk (applyStrideSteps (mkExpandStrideSteps 11 36 128)
                (allInnerEvenRows36.getD pos 0 - canonicalCtx.sub35To33))
              (applyStrideSteps (mkExpandStrideSteps 11 36 128)
                (allInnerOddRows36.getD pos 0 - canonicalCtx.sub35To33))
              veW voW
        obtain ⟨colsRest, hrest_eq, hrest_len, hrest_spec⟩ :=
          ih (pos + 1) (colHere :: ac) (by omega_safe)
        rw [hrest_eq]
        have happ : (colHere :: ac).reverse ++ colsRest = ac.reverse ++ (colHere :: colsRest) := by
          simp
        rw [happ]
        refine ⟨colHere :: colsRest, rfl, by simp [hrest_len], fun i hi => ?_⟩
        rcases i with _ | i'
        · refine ⟨colHere, rfl, hlt, ?_, ?_, ?_, ?_⟩
          · rw [Nat.add_zero]
            dsimp only [colHere]
            rw [canonicalCtx_fields.1]
            exact prepOneInnerRow_eq_sum _ (allInnerRows_lt_pow hlt).1
              (fun r hr => (abs_innerInt_le hlt hr).1)
          · rw [Nat.add_zero]
            dsimp only [colHere]
            rw [canonicalCtx_fields.1]
            exact prepOneInnerRow_eq_sum _ (allInnerRows_lt_pow hlt).2
              (fun r hr => (abs_innerInt_le hlt hr).2)
          · intro q hq; rw [Nat.add_zero]
            exact ⟨(hveW q hq).1, (hveW q hq).2.2⟩
          · intro q hq; rw [Nat.add_zero]
            exact ⟨(hvoW q hq).1, (hvoW q hq).2.2⟩
        · obtain ⟨c, hc_get, hc_sp⟩ := hrest_spec i' (by omega_safe)
          have hidx : pos + 1 + i' = pos + (i' + 1) := by omega_safe
          rw [hidx] at hc_sp
          exact ⟨c, hc_get, hc_sp⟩
  exact hwalk rem nStart acc (by omega_safe)

lemma innerPairs_sound {nA : ℕ} {colA : Col128} (hcolA : ColSpec nA colA) :
    ∀ (cols : List Col128) (nStart : ℕ) (isDiag : Bool)
      (tE tO : Vec104) (cE cO : ℕ → ℕ → ℤ),
      nA ≤ nStart →
      nStart + cols.length = 633 →
      isDiag = decide (nStart = nA) →
      (∀ i < cols.length, ∃ c, cols[i]? = some c ∧ ColSpec (nStart + i) c) →
      (∀ q < 104, PackedMod 1472 (vecSlot tE q) (cE q) ∧
        (cols.length * 2 ^ 35) * 2 ^ (1472 * 128) ≤ vecSlot tE q) →
      (∀ q < 104, PackedMod 1472 (vecSlot tO q) (cO q) ∧
        (cols.length * 2 ^ 35) * 2 ^ (1472 * 128) ≤ vecSlot tO q) →
      let out := innerPairs128 canonicalCtx isDiag
        colA.he128 (planeMaskOf colA.he128 33) (planeMaskOf colA.he128 32) (planeQuadsOf colA.he128)
        colA.ho128 (planeMaskOf colA.ho128 33) (planeMaskOf colA.ho128 32) (planeQuadsOf colA.ho128)
        cols tE tO
      (∀ q < 104, PackedMod 1472 (vecSlot out.tE q)
        (fun k => cE q k + ∑ nB ∈ Finset.Ico nStart 633,
          outerVeInt q nB * quarticEvenIntSeq nA nB k)) ∧
      (∀ q < 104, PackedMod 1472 (vecSlot out.tO q)
        (fun k => cO q k + ∑ nB ∈ Finset.Ico nStart 633,
          outerVoInt q nB * quarticOddIntSeq nA nB k))
  | [], nStart, _, tE, tO, cE, cO, _, hlen, _, _, htE, htO => by
      have hn : nStart = 633 := by simp at hlen; omega_safe
      subst hn
      simp only [innerPairs128, Finset.Ico_self, Finset.sum_empty, add_zero]
      exact ⟨fun q hq => (htE q hq).1, fun q hq => (htO q hq).1⟩
  | colB :: rest, nStart, isDiag, tE, tO, cE, cO, hle, hlen, hdiag, hcols, htE, htO => by
      have hnA_lt : nA < 633 := hcolA.1
      have hnStart_lt : nStart < 633 := by simp at hlen; omega_safe
      obtain ⟨c0, hc0_eq, hcolB0⟩ := hcols 0 (by simp)
      simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hc0_eq hcolB0
      subst hc0_eq
      rcases colB with ⟨heB, hoB, veWB, voWB⟩
      obtain ⟨_, hOne, hLM, hMod, hMask, _, _, hHadOff, hKp118, hNegB, hBias, _, hKp74, hAd54, _, _, _⟩ :=
        canonicalCtx_fields
      unfold innerPairs128
      elim_nat_strict_sound
      -- 1) `aS` and `dS` pack `hadEvenIntSeq nA nStart` and `hadOddIntSeq nA nStart`:
      have haS_raw := hadamardBitSlice_sound (innerEvenInt nA) (innerEvenInt nStart)
        (fun r hr => (abs_innerInt_le hnA_lt hr).1)
        (fun r hr => (abs_innerInt_le hnStart_lt hr).1)
      rw [extractBitMasks_eq] at haS_raw
      dsimp only at haS_raw
      rw [← hcolA.2.1, ← hcolB0.2.1] at haS_raw
      have hdS_raw := hadamardBitSlice_sound (innerOddInt nA) (innerOddInt nStart)
        (fun r hr => (abs_innerInt_le hnA_lt hr).2)
        (fun r hr => (abs_innerInt_le hnStart_lt hr).2)
      rw [extractBitMasks_eq] at hdS_raw
      dsimp only at hdS_raw
      rw [← hcolA.2.2.1, ← hcolB0.2.2.1] at hdS_raw
      rw [hMask, hBias, hKp74, hAd54, hHadOff, hKp118, hNegB]
      have haS_mod : PackedMod 1472 _ (hadEvenIntSeq nA nStart) :=
        packedMod_congr haS_raw (fun k hk => by simp [hadEvenIntSeq, hk])
      have hdS_mod : PackedMod 1472 _ (hadOddIntSeq nA nStart) :=
        packedMod_congr hdS_raw (fun k hk => by simp [hadOddIntSeq, hk])
      -- 2) `a2`, `d2`, `ad`, `uD2`, `sumAD`, `mEv`, `mOd`:
      obtain ⟨hb_aa, hb_dd, hb_ad, hb_ev, hb_od, _, _⟩ :=
        quarticIntSeq_headroom_and_bounds hnA_lt hnStart_lt
      set aS_val := (((((bitSlice4Strict (planeQuadsOf colA.he128) heB
        (((heB &&& planeMaskOf colA.he128 33) <<< 1) + (heB &&& planeMaskOf colA.he128 32)) +
        repLimbMask 1472 128 (2 ^ 126 + 2 ^ 66) - ((colA.he128 + heB) <<< 33)) >>> 10) &&&
        repLimbMask 1472 128 (2 ^ 118 - 1)) +
        (2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 116))) &&& (2 ^ (1472 * 128) - 1))
      set dS_val := (((((bitSlice4Strict (planeQuadsOf colA.ho128) hoB
        (((hoB &&& planeMaskOf colA.ho128 33) <<< 1) + (hoB &&& planeMaskOf colA.ho128 32)) +
        repLimbMask 1472 128 (2 ^ 126 + 2 ^ 66) - ((colA.ho128 + hoB) <<< 33)) >>> 10) &&&
        repLimbMask 1472 128 (2 ^ 118 - 1)) +
        (2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 116))) &&& (2 ^ (1472 * 128) - 1))
      have ha2_mod := (packedMod_shrFloor (K := 1472) (sh := 54) (by decide) (le_refl _)
        (by decide) (by decide) (packedMod_mul haS_mod haS_mod) hb_aa).1
      have hd2_mod := (packedMod_shrFloor (K := 1472) (sh := 54) (by decide) (le_refl _)
        (by decide) (by decide) (packedMod_mul hdS_mod hdS_mod) hb_dd).1
      have had_mod := (packedMod_shrFloor (K := 1472) (sh := 54) (by decide) (le_refl _)
        (by decide) (by decide) (packedMod_mul haS_mod hdS_mod) hb_ad).1
      set a2_val := (((((((aS_val * aS_val) &&& (2 ^ (1472 * 128) - 1)) +
        repLimbMask 1472 128 (2 ^ 126)) &&& (2 ^ (1472 * 128) - 1)) >>> 54) &&&
        repLimbMask 1472 128 (2 ^ 74 - 1)) +
        (2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 72))) &&& (2 ^ (1472 * 128) - 1)
      set d2_val := (((((((dS_val * dS_val) &&& (2 ^ (1472 * 128) - 1)) +
        repLimbMask 1472 128 (2 ^ 126)) &&& (2 ^ (1472 * 128) - 1)) >>> 54) &&&
        repLimbMask 1472 128 (2 ^ 74 - 1)) +
        (2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 72))) &&& (2 ^ (1472 * 128) - 1)
      set ad_val := (((((((aS_val * dS_val) &&& (2 ^ (1472 * 128) - 1)) +
        repLimbMask 1472 128 (2 ^ 126)) &&& (2 ^ (1472 * 128) - 1)) >>> 54) &&&
        repLimbMask 1472 128 (2 ^ 74 - 1)) +
        (2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 72))) &&& (2 ^ (1472 * 128) - 1)
      have huD2_mod : PackedMod 1472 ((d2_val <<< 128) &&& (2 ^ (1472 * 128) - 1))
          (shiftSeq 1 (fun k => intShrFloor 54 (cauchySeq (hadOddIntSeq nA nStart) (hadOddIntSeq nA nStart) k))) := by
        have hsh1 := packedMod_shift_limbs (N := 1472) (a := 1) (by decide)
          (packedMod_of_le (by decide : 1472 - 1 ≤ 1472) hd2_mod)
        simpa using packedMod_mask hsh1
      set uD2_val := (d2_val <<< 128) &&& (2 ^ (1472 * 128) - 1)
      have hsumAD_mod := packedMod_mask (packedMod_add ha2_mod huD2_mod)
      set sumAD_val := (a2_val + uD2_val) &&& (2 ^ (1472 * 128) - 1)
      -- `mEv` and `mOd`:
      have hmEv_raw : PackedMod 1472
          ((((ad_val * sumAD_val) &&& (2 ^ (1472 * 128) - 1)) <<< (ifB isDiag then 2 else 3)))
          (fun k => (if nStart = nA then (4 : ℤ) else 8) *
            cauchySeq
              (fun i => intShrFloor 54 (cauchySeq (hadEvenIntSeq nA nStart) (hadOddIntSeq nA nStart) i))
              (fun i => intShrFloor 54 (cauchySeq (hadEvenIntSeq nA nStart) (hadEvenIntSeq nA nStart) i) +
                shiftSeq 1 (fun j => intShrFloor 54 (cauchySeq (hadOddIntSeq nA nStart) (hadOddIntSeq nA nStart) j)) i) k) := by
        have hsh := packedMod_shiftLeft_scalar (sh := Bool.casesOn isDiag 3 2)
          (packedMod_mask (packedMod_mul had_mod hsumAD_mod))
        refine packedMod_congr hsh (fun k _ => ?_)
        rw [hdiag]; by_cases hEq : nStart = nA <;> simp [hEq]
      have hmEv_mod : PackedMod 1472 _ (quarticEvenIntSeq nA nStart) :=
        (packedMod_shrFloor (K := 1472) (sh := 54) (by decide) (le_refl _)
          (by decide) (by decide) hmEv_raw hb_ev).1
      set s2_val := (sumAD_val * sumAD_val) &&& (2 ^ (1472 * 128) - 1)
      set p2_val := (a2_val * uD2_val) &&& (2 ^ (1472 * 128) - 1)
      have hs2_mod := packedMod_mask (packedMod_mul hsumAD_mod hsumAD_mod)
      have hp2_mod := packedMod_mask (packedMod_mul ha2_mod huD2_mod)
      have hmOd_raw : PackedMod 1472
          (ifB isDiag then (s2_val + (p2_val <<< 2)) else ((s2_val <<< 1) + (p2_val <<< 3)))
          (fun k => (if nStart = nA then (1 : ℤ) else 2) *
            (cauchySeq
              (fun i => intShrFloor 54 (cauchySeq (hadEvenIntSeq nA nStart) (hadEvenIntSeq nA nStart) i) +
                shiftSeq 1 (fun j => intShrFloor 54 (cauchySeq (hadOddIntSeq nA nStart) (hadOddIntSeq nA nStart) j)) i)
              (fun i => intShrFloor 54 (cauchySeq (hadEvenIntSeq nA nStart) (hadEvenIntSeq nA nStart) i) +
                shiftSeq 1 (fun j => intShrFloor 54 (cauchySeq (hadOddIntSeq nA nStart) (hadOddIntSeq nA nStart) j)) i) k +
            4 * cauchySeq
              (fun i => intShrFloor 54 (cauchySeq (hadEvenIntSeq nA nStart) (hadEvenIntSeq nA nStart) i))
              (shiftSeq 1 (fun j => intShrFloor 54 (cauchySeq (hadOddIntSeq nA nStart) (hadOddIntSeq nA nStart) j))) k)) := by
        rw [hdiag]
        by_cases hEq : nStart = nA
        · simp only [hEq, decide_true]
          have ha := packedMod_add hs2_mod (packedMod_shiftLeft_scalar (sh := 2) hp2_mod)
          exact packedMod_congr ha (fun k _ => by norm_num)
        · simp only [hEq, decide_false]
          have ha := packedMod_add (packedMod_shiftLeft_scalar (sh := 1) hs2_mod)
            (packedMod_shiftLeft_scalar (sh := 3) hp2_mod)
          exact packedMod_congr ha (fun k _ => by norm_num; ring)
      have hmOd_mod : PackedMod 1472 _ (quarticOddIntSeq nA nStart) :=
        (packedMod_shrFloor (K := 1472) (sh := 54) (by decide) (le_refl _)
          (by decide) (by decide) hmOd_raw hb_od).1
      set mEv_val := ((((((((ad_val * sumAD_val) &&& (2 ^ (1472 * 128) - 1)) <<<
        (ifB isDiag then 2 else 3)) &&& (2 ^ (1472 * 128) - 1)) +
        repLimbMask 1472 128 (2 ^ 126)) &&& (2 ^ (1472 * 128) - 1)) >>> 54) &&&
        repLimbMask 1472 128 (2 ^ 74 - 1) +
        (2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 72))) &&& (2 ^ (1472 * 128) - 1)
      set mOd_val := (((((((ifB isDiag then (s2_val + (p2_val <<< 2)) else
        ((s2_val <<< 1) + (p2_val <<< 3))) &&& (2 ^ (1472 * 128) - 1)) +
        repLimbMask 1472 128 (2 ^ 126)) &&& (2 ^ (1472 * 128) - 1)) >>> 54) &&&
        repLimbMask 1472 128 (2 ^ 74 - 1)) +
        (2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 72))) &&& (2 ^ (1472 * 128) - 1)
      have hmEv_le : mEv_val ≤ 2 ^ (1472 * 128) := by
        dsimp only [mEv_val]; rw [nat_and_two_pow_sub_one]; exact le_of_lt (Nat.mod_lt _ (by positivity))
      have hmOd_le : mOd_val ≤ 2 ^ (1472 * 128) := by
        dsimp only [mOd_val]; rw [nat_and_two_pow_sub_one]; exact le_of_lt (Nat.mod_lt _ (by positivity))
      -- 3) Advance `tE` and `tO` via `addVec104`:
      have htE_next : ∀ q < 104,
          PackedMod 1472 (vecSlot (addVec104 mEv_val veWB tE) q)
            (fun k => cE q k + outerVeInt q nStart * quarticEvenIntSeq nA nStart k) ∧
          (rest.length * 2 ^ 35) * 2 ^ (1472 * 128) ≤ vecSlot (addVec104 mEv_val veWB tE) q := by
        intro q hq
        rw [vecSlot_addVec _ _ _ hq]
        obtain ⟨hE_mod, hE_sl⟩ := htE q hq
        obtain ⟨hve_s, hve_m⟩ := hcolB0.2.2.2.1 q hq
        simp only [List.length_cons] at hE_sl
        have hmul_le : weightMag veWB q * mEv_val ≤ 2 ^ 35 * 2 ^ (1472 * 128) :=
          Nat.mul_le_mul hve_m hmEv_le
        have hsub_ok : weightMag veWB q * mEv_val ≤ vecSlot tE q :=
          le_trans hmul_le (by nlinarith)
        have hmod_step := packedMod_add_signed_mul (neg := weightSign veWB q)
          hE_mod hmEv_mod (fun _ => hsub_ok)
        rw [← weightSigned_eq, hve_s] at hmod_step
        refine ⟨hmod_step, ?_⟩
        cases weightSign veWB q <;> simp <;> nlinarith
      have htO_next : ∀ q < 104,
          PackedMod 1472 (vecSlot (addVec104 mOd_val voWB tO) q)
            (fun k => cO q k + outerVoInt q nStart * quarticOddIntSeq nA nStart k) ∧
          (rest.length * 2 ^ 35) * 2 ^ (1472 * 128) ≤ vecSlot (addVec104 mOd_val voWB tO) q := by
        intro q hq
        rw [vecSlot_addVec _ _ _ hq]
        obtain ⟨hO_mod, hO_sl⟩ := htO q hq
        obtain ⟨hvo_s, hvo_m⟩ := hcolB0.2.2.2.2 q hq
        simp only [List.length_cons] at hO_sl
        have hmul_le : weightMag voWB q * mOd_val ≤ 2 ^ 35 * 2 ^ (1472 * 128) :=
          Nat.mul_le_mul hvo_m hmOd_le
        have hsub_ok : weightMag voWB q * mOd_val ≤ vecSlot tO q :=
          le_trans hmul_le (by nlinarith)
        have hmod_step := packedMod_add_signed_mul (neg := weightSign voWB q)
          hO_mod hmOd_mod (fun _ => hsub_ok)
        rw [← weightSigned_eq, hvo_s] at hmod_step
        refine ⟨hmod_step, ?_⟩
        cases weightSign voWB q <;> simp <;> nlinarith
      -- 4) Apply induction hypothesis on `rest` at `nStart + 1`:
      have hne_succ : decide (nStart + 1 = nA) = false :=
        decide_eq_false (by omega_safe)
      have hcols_rest : ∀ i < rest.length, ∃ c, rest[i]? = some c ∧ ColSpec (nStart + 1 + i) c := by
        intro i hi
        obtain ⟨c, hc1, hc2⟩ := hcols (i + 1) (by simp; omega_safe)
        have hidx : nStart + (i + 1) = nStart + 1 + i := by omega_safe
        rw [hidx] at hc2
        exact ⟨c, hc1, hc2⟩
      obtain ⟨ihE, ihO⟩ := innerPairs_sound hcolA rest (nStart + 1) false
        (addVec104 mEv_val veWB tE) (addVec104 mOd_val voWB tO)
        (fun q k => cE q k + outerVeInt q nStart * quarticEvenIntSeq nA nStart k)
        (fun q k => cO q k + outerVoInt q nStart * quarticOddIntSeq nA nStart k)
        (by omega_safe) (by simp at hlen; omega_safe) hne_succ.symm hcols_rest htE_next htO_next
      refine ⟨fun q hq => packedMod_congr (ihE q hq) (fun k _ => ?_),
              fun q hq => packedMod_congr (ihO q hq) (fun k _ => ?_)⟩
      · rw [Finset.sum_eq_sum_Ico_succ_bot hnStart_lt]; ring
      · rw [Finset.sum_eq_sum_Ico_succ_bot hnStart_lt]; ring

/-! ### Row Builder, `sumRowsAtA128`, `outerALoop128`, and `computeMiniBandAll128` Soundness -/

/-- Specification of one `RowResult128` at frequency `nA < 633` packed modulo `2^(K * 128)`. -/
def RowSpec (K nA : ℕ) (row : RowResult128) : Prop :=
  nA < 633 ∧
  (∀ q < 104, weightSigned row.veW q = outerVeInt q nA ∧ weightMag row.veW q ≤ 2 ^ 35) ∧
  (∀ q < 104, weightSigned row.voW q = outerVoInt q nA ∧ weightMag row.voW q ≤ 2 ^ 35) ∧
  (∀ q < 104, PackedMod K (vecSlot row.tEM54 q) (rowVecEvenIntSeq nA q) ∧
    vecSlot row.tEM54 q ≤ 2 ^ (1472 * 128)) ∧
  (∀ q < 104, PackedMod K (vecSlot row.tOM54 q) (rowVecOddIntSeq nA q) ∧
    vecSlot row.tOM54 q ≤ 2 ^ (1472 * 128))

/-- Specification of a mini-band list of `RowResult128` covering `[nLo, nLo + count)`. -/
def RowListSpec (K nLo count : ℕ) (rows : List RowResult128) : Prop :=
  rows.length = count ∧
  ∀ r < count, ∃ row, rows[r]? = some row ∧ RowSpec K (nLo + r) row

lemma buildRows_sound {nLo count : ℕ} (hcnt : nLo + count ≤ 633)
    (cols : List Col128) (acc : List RowResult128) (k : List RowResult128 → ℕ)
    (hcols_len : nLo + cols.length = 633)
    (hcols_spec : ∀ i < cols.length, ∃ c, cols[i]? = some c ∧ ColSpec (nLo + i) c) :
    ∃ rows : List RowResult128,
      buildRows128 canonicalCtx count cols acc k = k (acc.reverse ++ rows) ∧
      RowListSpec 1472 nLo count rows := by
  induction count generalizing nLo cols acc with
  | zero =>
      unfold buildRows128
      rw [strictRevRowRes_eq]
      exact ⟨[], by simp, rfl, fun r hr => by omega_safe⟩
  | succ rem ih =>
      rcases cols with _ | ⟨colA, cRest⟩
      · simp at hcols_len; omega_safe
      · obtain ⟨c0, hc0_eq, hcolA⟩ := hcols_spec 0 (by simp)
        simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hc0_eq hcolA
        subst hc0_eq
        have hnLo_lt : nLo < 633 := hcolA.1
        rcases colA with ⟨heA, hoA, veA, voA⟩
        obtain ⟨_, hOne, hLM, _, hMask, _, hInitV, _, _, _, hBias, _, _, _, hKp96, hAd32, _⟩ :=
          canonicalCtx_fields
        unfold buildRows128
        rw [hOne, hLM, extractBitMasks_eq heA, extractBitMasks_eq hoA]
        dsimp only
        have hinit_sl : ((colA_len : ℕ) → colA_len ≤ 633 →
            (colA_len * 2 ^ 35) * 2 ^ (1472 * 128) ≤ (1 <<< (1472 * 128)) <<< 68) := by
          intro cl hcl
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, mul_comm (2 ^ (1472 * 128))]
          exact Nat.mul_le_mul_right _ (by nlinarith [ (by decide : 633 * 2 ^ 35 ≤ 2 ^ 68) ])
        have htInit : ∀ q < 104,
            PackedMod 1472 (vecSlot canonicalCtx.initVec128 q) (fun _ => 0) ∧
            (((Col128.mk heA hoA veA voA :: cRest).length * 2 ^ 35) * 2 ^ (1472 * 128) ≤
              vecSlot canonicalCtx.initVec128 q) := by
          intro q hq
          rw [hInitV, vecSlot_mkConstVec _ hq]
          exact ⟨packedMod_initSlack (le_refl 1472), hinit_sl _ (by simp at hcols_len ⊢; omega_safe)⟩
        obtain ⟨hpE, hpO⟩ := innerPairs_sound hcolA
          (Col128.mk heA hoA veA voA :: cRest) nLo true
          canonicalCtx.initVec128 canonicalCtx.initVec128 (fun _ _ => 0) (fun _ _ => 0)
          (le_refl nLo) hcols_len (by simp) hcols_spec htInit htInit
        set pairOut := innerPairs128 canonicalCtx true
          heA (planeMaskOf heA 33) (planeMaskOf heA 32) (planeQuadsOf heA)
          hoA (planeMaskOf hoA 33) (planeMaskOf hoA 32) (planeQuadsOf hoA)
          (Col128.mk heA hoA veA voA :: cRest) canonicalCtx.initVec128 canonicalCtx.initVec128
        simp only [vecEta_eq]
        set tE54 := shr32Vec128 canonicalCtx.mask128 canonicalCtx.bias128Full
          canonicalCtx.keep96_128 canonicalCtx.addAfter32_128 pairOut.tE
        set tO54 := shr32Vec128 canonicalCtx.mask128 canonicalCtx.bias128Full
          canonicalCtx.keep96_128 canonicalCtx.addAfter32_128 pairOut.tO
        have hrowHere : RowSpec 1472 nLo (.mk veA voA tE54 tO54) := by
          refine ⟨hnLo_lt, hcolA.2.2.2.1, hcolA.2.2.2.2, fun q hq => ?_, fun q hq => ?_⟩
          · dsimp only [tE54]
            rw [vecSlot_shrVec _ _ _ _ _ hq, hMask, hBias, hKp96, hAd32]
            have hpE_q : PackedMod 1472 (vecSlot pairOut.tE q)
                (fun k => ∑ nB ∈ Finset.Ico nLo 633, outerVeInt q nB * quarticEvenIntSeq nLo nB k) :=
              packedMod_congr (hpE q hq) (fun _ _ => zero_add _)
            have hmod := (packedMod_shrFloor (K := 1472) (sh := 32) (by decide) (le_refl _)
              (by decide) (by decide) hpE_q
              (fun k hk => (rowVecIntSeq_headroom_and_bounds hnLo_lt hq hk).1)).1
            have hle : (((((((vecSlot pairOut.tE q &&& (2 ^ (1472 * 128) - 1)) +
                repLimbMask 1472 128 (2 ^ 126)) &&& (2 ^ (1472 * 128) - 1)) >>> 32) &&&
                repLimbMask 1472 128 (2 ^ 96 - 1)) +
                (2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 94))) &&&
                (2 ^ (1472 * 128) - 1)) ≤ 2 ^ (1472 * 128) := by
              rw [nat_and_two_pow_sub_one]; exact le_of_lt (Nat.mod_lt _ (by positivity))
            exact ⟨hmod, hle⟩
          · dsimp only [tO54]
            rw [vecSlot_shrVec _ _ _ _ _ hq, hMask, hBias, hKp96, hAd32]
            have hpO_q : PackedMod 1472 (vecSlot pairOut.tO q)
                (fun k => ∑ nB ∈ Finset.Ico nLo 633, outerVoInt q nB * quarticOddIntSeq nLo nB k) :=
              packedMod_congr (hpO q hq) (fun _ _ => zero_add _)
            have hmod := (packedMod_shrFloor (K := 1472) (sh := 32) (by decide) (le_refl _)
              (by decide) (by decide) hpO_q
              (fun k hk => (rowVecIntSeq_headroom_and_bounds hnLo_lt hq hk).2.1)).1
            have hle : (((((((vecSlot pairOut.tO q &&& (2 ^ (1472 * 128) - 1)) +
                repLimbMask 1472 128 (2 ^ 126)) &&& (2 ^ (1472 * 128) - 1)) >>> 32) &&&
                repLimbMask 1472 128 (2 ^ 96 - 1)) +
                (2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 94))) &&&
                (2 ^ (1472 * 128) - 1)) ≤ 2 ^ (1472 * 128) := by
              rw [nat_and_two_pow_sub_one]; exact le_of_lt (Nat.mod_lt _ (by positivity))
            exact ⟨hmod, hle⟩
        have hcRest_spec : ∀ i < cRest.length, ∃ c, cRest[i]? = some c ∧ ColSpec (nLo + 1 + i) c := by
          intro i hi
          obtain ⟨c, hc1, hc2⟩ := hcols_spec (i + 1) (by simp; omega_safe)
          have hidx : nLo + (i + 1) = nLo + 1 + i := by omega_safe
          rw [hidx] at hc2
          exact ⟨c, hc1, hc2⟩
        obtain ⟨rowsTail, htail_eq, htail_len, htail_sp⟩ :=
          ih (nLo := nLo + 1) (by omega_safe) cRest (.mk veA voA tE54 tO54 :: acc)
            (by simp at hcols_len; omega_safe) hcRest_spec
        rw [htail_eq]
        have happ : (RowResult128.mk veA voA tE54 tO54 :: acc).reverse ++ rowsTail =
            acc.reverse ++ (RowResult128.mk veA voA tE54 tO54 :: rowsTail) := by simp
        rw [happ]
        refine ⟨.mk veA voA tE54 tO54 :: rowsTail, rfl, by simp [htail_len], fun r hr => ?_⟩
        rcases r with _ | r'
        · exact ⟨.mk veA voA tE54 tO54, rfl, by simpa using hrowHere⟩
        · obtain ⟨rw0, hrw1, hrw2⟩ := htail_sp r' (by omega_safe)
          have hidx : nLo + 1 + r' = nLo + (r' + 1) := by omega_safe
          rw [hidx] at hrw2
          exact ⟨rw0, hrw1, hrw2⟩

lemma maskRowResults_sound {β : Type} {K K' nLo count : ℕ}
    (hle : K' ≤ K) (hK'_le : K' ≤ 1472)
    (rows : List RowResult128) (hrows : RowListSpec K nLo count rows)
    (k : List RowResult128 → β) :
    ∃ rows' : List RowResult128,
      maskRowResults128 (2 ^ (K' * 128) - 1) rows [] k = k rows' ∧
      RowListSpec K' nLo count rows' := by
  have hwalk : ∀ (rs : List RowResult128) (pos cnt : ℕ) (ac : List RowResult128)
      (acSpec : List RowResult128),
      RowListSpec K pos cnt rs →
      ac.reverse = acSpec →
      ∃ out : List RowResult128,
        maskRowResults128 (2 ^ (K' * 128) - 1) rs ac k = k (acSpec ++ out) ∧
        RowListSpec K' pos cnt out := by
    intro rs; induction rs with
    | nil =>
        intro pos cnt ac acSpec ⟨hlen, _⟩ hac
        subst hlen
        unfold maskRowResults128
        rw [strictRevRowRes_eq, List.append_nil, hac]
        exact ⟨[], by simp, rfl, fun r hr => by omega_safe⟩
    | cons rw0 rtail ih =>
        intro pos cnt ac acSpec ⟨hlen, hsp⟩ hac
        rcases cnt with _ | cnt'
        · simp at hlen
        · obtain ⟨r0, hr0_eq, hr0_sp⟩ := hsp 0 (by omega_safe)
          simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hr0_eq hr0_sp
          subst hr0_eq
          rcases rw0 with ⟨veW, voW, tE, tO⟩
          unfold maskRowResults128
          simp only [vecEta_eq]
          set rwShrunk : RowResult128 :=
            .mk veW voW (maskVec128 (2 ^ (K' * 128) - 1) tE) (maskVec128 (2 ^ (K' * 128) - 1) tO)
          have hrwShrunk_sp : RowSpec K' pos rwShrunk := by
            refine ⟨hr0_sp.1, hr0_sp.2.1, hr0_sp.2.2.1, fun q hq => ?_, fun q hq => ?_⟩
            · dsimp only [rwShrunk]
              rw [vecSlot_maskVec _ _ hq]
              refine ⟨packedMod_shrink hle (hr0_sp.2.2.2.1 q hq).1, ?_⟩
              rw [nat_and_two_pow_sub_one]
              exact le_trans (le_of_lt (Nat.mod_lt _ (by positivity)))
                (Nat.pow_le_pow_right (by decide) (by omega_safe))
            · dsimp only [rwShrunk]
              rw [vecSlot_maskVec _ _ hq]
              refine ⟨packedMod_shrink hle (hr0_sp.2.2.2.2 q hq).1, ?_⟩
              rw [nat_and_two_pow_sub_one]
              exact le_trans (le_of_lt (Nat.mod_lt _ (by positivity)))
                (Nat.pow_le_pow_right (by decide) (by omega_safe))
          have htail_sp : RowListSpec K (pos + 1) cnt' rtail := by
            refine ⟨by simp at hlen; omega_safe, fun r hr => ?_⟩
            obtain ⟨rwT, h1, h2⟩ := hsp (r + 1) (by omega_safe)
            have hidx : pos + (r + 1) = pos + 1 + r := by omega_safe
            rw [hidx] at h2
            exact ⟨rwT, h1, h2⟩
          obtain ⟨outTail, hout_eq, hout_len, hout_sp⟩ :=
            ih (pos + 1) cnt' (rwShrunk :: ac) (acSpec ++ [rwShrunk]) htail_sp
              (by simp [← hac])
          rw [hout_eq, List.append_assoc]
          refine ⟨rwShrunk :: outTail, rfl, by simp [hout_len], fun r hr => ?_⟩
          rcases r with _ | r'
          · exact ⟨rwShrunk, rfl, by simpa using hrwShrunk_sp⟩
          · obtain ⟨rwT, h1, h2⟩ := hout_sp r' (by omega_safe)
            have hidx : pos + 1 + r' = pos + (r' + 1) := by omega_safe
            rw [hidx] at h2
            exact ⟨rwT, h1, h2⟩
  obtain ⟨out, heq, hsp⟩ := hwalk rows nLo count [] [] hrows rfl
  exact ⟨out, by simpa using heq, hsp⟩

lemma sumRowsAtA_sound {K nLo count aIdx : ℕ}
    (hK_pos : 0 < K) (hK_le : K ≤ 1472) (ha : aIdx < 1472) (hcnt : nLo + count ≤ 633)
    (ueW uoW : Weight104)
    (hue : ∀ q < 104, weightSigned ueW q = outerUeInt aIdx q ∧ weightMag ueW q ≤ 2 ^ 35)
    (huo : ∀ q < 104, weightSigned uoW q = outerUoInt aIdx q ∧ weightMag uoW q ≤ 2 ^ 35)
    (rows : List RowResult128) (hrows : RowListSpec K nLo count rows)
    {ad32K ad54K : ℕ}
    (had32 : ad32K = 2 ^ (K * 128) - repLimbMask K 128 (2 ^ 94) ∨
             ad32K = (2 ^ (K * 128) - repLimbMask K 128 (2 ^ 94)) &&& (2 ^ (K * 128) - 1))
    (had54 : ad54K = 2 ^ (K * 128) - repLimbMask K 128 (2 ^ 72) ∨
             ad54K = (2 ^ (K * 128) - repLimbMask K 128 (2 ^ 72)) &&& (2 ^ (K * 128) - 1)) :
    let mK := 2 ^ (K * 128) - 1
    let bK := repLimbMask K 128 (2 ^ 126)
    let kp96K := repLimbMask K 128 (2 ^ 96 - 1)
    let kp74K := repLimbMask K 128 (2 ^ 74 - 1)
    let initSl := (1 <<< (1472 * 128)) <<< 68
    match sumRowsAtA128 initSl mK bK kp96K ad32K kp74K ad54K ueW uoW rows initSl initSl with
    | .mk bEv bOd =>
      PackedMod K bEv (bandEvenIntSeq nLo count aIdx) ∧
      PackedMod K bOd (bandOddIntSeq nLo count aIdx) := by
  intro mK bK kp96K kp74K initSl
  have had32_eq : ad32K = 2 ^ (K * 128) - repLimbMask K 128 (2 ^ 94) := by
    rcases had32 with h | h
    · exact h
    · rw [h]; exact sub_repLimbMask_and_eq K 94 hK_pos hK_le (by decide)
  have had54_eq : ad54K = 2 ^ (K * 128) - repLimbMask K 128 (2 ^ 72) := by
    rcases had54 with h | h
    · exact h
    · rw [h]; exact sub_repLimbMask_and_eq K 72 hK_pos hK_le (by decide)
  rw [had32_eq, had54_eq]
  set M : ℕ := 2 ^ (1472 * 128)
  have hinit_eq : initSl = 2 ^ 68 * M := by
    dsimp only [initSl, M]; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, mul_comm]
  -- Bound each row's `geMag54 ≤ 2^58` and `goMag54 ≤ 2^58` using `∑ |outerUeInt| < 2^33` and `|ve| ≤ 2^35`:
  have hmag_row_le : ∀ nA < 633,
      |outerMatEvenInt aIdx nA|.toNat ≤ 2 ^ 58 ∧ |outerMatOddInt aIdx nA|.toNat ≤ 2 ^ 58 := by
    intro nA _
    have hUe := sum_abs_outerUeInt_lt ha
    have hUo := sum_abs_outerUoInt_lt ha
    have hve35 : ∀ q < 104, |outerVeInt q nA| ≤ ((2 ^ 35 : ℕ) : ℤ) := by
      intro q _; unfold outerVeInt
      have := decodeOneSlot_sound (vePackedCols36.getD nA 0) q
      have hm := this.2.1; have hle := this.2.2
      rw [Int.abs_eq_natAbs]; exact_mod_cast (hm ▸ hle)
    have hvo35 : ∀ q < 104, |outerVoInt q nA| ≤ ((2 ^ 35 : ℕ) : ℤ) := by
      intro q _; unfold outerVoInt
      have := decodeOneSlot_sound (voPackedCols36.getD nA 0) q
      have hm := this.2.1; have hle := this.2.2
      rw [Int.abs_eq_natAbs]; exact_mod_cast (hm ▸ hle)
    have hdotE : |∑ q ∈ Finset.range 104, outerUeInt aIdx q * outerVeInt q nA| <
        ((2 ^ 68 : ℕ) : ℤ) := by
      have h1 : |∑ q ∈ Finset.range 104, outerUeInt aIdx q * outerVeInt q nA| ≤
          (∑ q ∈ Finset.range 104, |outerUeInt aIdx q|) * ((2 ^ 35 : ℕ) : ℤ) := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hve35 q (Finset.mem_range.mp hq)) (abs_nonneg _)
      have : ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 35 : ℕ) : ℤ) = ((2 ^ 68 : ℕ) : ℤ) := by norm_num
      nlinarith
    have hdotO : |∑ q ∈ Finset.range 104, outerUoInt aIdx q * outerVoInt q nA| <
        ((2 ^ 68 : ℕ) : ℤ) := by
      have h1 : |∑ q ∈ Finset.range 104, outerUoInt aIdx q * outerVoInt q nA| ≤
          (∑ q ∈ Finset.range 104, |outerUoInt aIdx q|) * ((2 ^ 35 : ℕ) : ℤ) := by
        rw [Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q hq => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hvo35 q (Finset.mem_range.mp hq)) (abs_nonneg _)
      have : ((2 ^ 33 : ℕ) : ℤ) * ((2 ^ 35 : ℕ) : ℤ) = ((2 ^ 68 : ℕ) : ℤ) := by norm_num
      nlinarith
    constructor
    · unfold outerMatEvenInt
      have hsc := intShrFloor_mul_abs_le 10 _
      have : ((2 ^ 68 : ℕ) : ℤ) + (((2 ^ 10 : ℕ) : ℤ) - 1) <
          ((2 ^ 10 : ℕ) : ℤ) * (((2 ^ 58 : ℕ) : ℤ) + 1) := by norm_num
      have hz : |intShrFloor 10 (∑ q ∈ Finset.range 104, outerUeInt aIdx q * outerVeInt q nA)| ≤
          ((2 ^ 58 : ℕ) : ℤ) := by omega_safe
      exact Int.toNat_le.mpr hz
    · unfold outerMatOddInt
      have hsc := intShrFloor_mul_abs_le 10 _
      have : ((2 ^ 68 : ℕ) : ℤ) + (((2 ^ 10 : ℕ) : ℤ) - 1) <
          ((2 ^ 10 : ℕ) : ℤ) * (((2 ^ 58 : ℕ) : ℤ) + 1) := by norm_num
      have hz : |intShrFloor 10 (∑ q ∈ Finset.range 104, outerUoInt aIdx q * outerVoInt q nA)| ≤
          ((2 ^ 58 : ℕ) : ℤ) := by omega_safe
      exact Int.toNat_le.mpr hz
  have hwalk : ∀ (rs : List RowResult128) (pos cnt : ℕ) (accEv accOd : ℕ) (cEv cOd : ℕ → ℤ),
      pos + cnt ≤ 633 →
      RowListSpec K pos cnt rs →
      PackedMod K accEv cEv →
      PackedMod K accOd cOd →
      (cnt * 2 ^ 58) * M ≤ accEv →
      (cnt * 2 ^ 58) * M ≤ accOd →
      match sumRowsAtA128 initSl mK bK kp96K (2 ^ (K * 128) - repLimbMask K 128 (2 ^ 94))
              kp74K (2 ^ (K * 128) - repLimbMask K 128 (2 ^ 72)) ueW uoW rs accEv accOd with
      | .mk bEv bOd =>
        (∀ k < K, |cEv k + ∑ r ∈ Finset.range cnt,
            outerMatEvenInt aIdx (pos + r) * rowDotEvenIntSeq aIdx (pos + r) k| <
            ((2 ^ 126 : ℕ) : ℤ)) →
        (∀ k < K, |cOd k + ∑ r ∈ Finset.range cnt,
            outerMatOddInt aIdx (pos + r) * rowDotOddIntSeq aIdx (pos + r) k| <
            ((2 ^ 126 : ℕ) : ℤ)) →
        PackedMod K bEv (fun k => intShrFloor 54
          (cEv k + ∑ r ∈ Finset.range cnt,
            outerMatEvenInt aIdx (pos + r) * rowDotEvenIntSeq aIdx (pos + r) k)) ∧
        PackedMod K bOd (fun k => intShrFloor 54
          (cOd k + ∑ r ∈ Finset.range cnt,
            outerMatOddInt aIdx (pos + r) * rowDotOddIntSeq aIdx (pos + r) k)) := by
    intro rs; induction rs with
    | nil =>
        intro pos cnt accEv accOd cEv cOd _ ⟨hlen, _⟩ hmE hmO _ _
        subst hlen
        unfold sumRowsAtA128
        elim_nat_strict_sound
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        intro hbdE hbdO
        exact ⟨(packedMod_shrFloor hK_pos hK_le (sh := 54) (by decide) (by decide) hmE hbdE).1,
               (packedMod_shrFloor hK_pos hK_le (sh := 54) (by decide) (by decide) hmO hbdO).1⟩
    | cons rw0 rtail ih =>
        intro pos cnt accEv accOd cEv cOd hpc ⟨hlen, hsp⟩ hmE hmO hslE hslO
        rcases cnt with _ | cnt'
        · simp at hlen
        · obtain ⟨r0, hr0_eq, hr0_sp⟩ := hsp 0 (by omega_safe)
          simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hr0_eq hr0_sp
          subst hr0_eq
          have hpos_lt : pos < 633 := hr0_sp.1
          rcases rw0 with ⟨veW1, voW1, tE54, tO54⟩
          unfold sumRowsAtA128
          obtain ⟨hdE_s, hdE_m⟩ := dotWeightFull_sound ueW veW1
          obtain ⟨hdO_s, hdO_m⟩ := dotWeightFull_sound uoW voW1
          have hsum_ue_ve : (∑ q ∈ Finset.range 104, weightSigned ueW q * weightSigned veW1 q) =
              ∑ q ∈ Finset.range 104, outerUeInt aIdx q * outerVeInt q pos :=
            Finset.sum_congr rfl fun q hq => by
              rw [(hue q (Finset.mem_range.mp hq)).1, (hr0_sp.2.1 q (Finset.mem_range.mp hq)).1]
          have hsum_uo_vo : (∑ q ∈ Finset.range 104, weightSigned uoW q * weightSigned voW1 q) =
              ∑ q ∈ Finset.range 104, outerUoInt aIdx q * outerVoInt q pos :=
            Finset.sum_congr rfl fun q hq => by
              rw [(huo q (Finset.mem_range.mp hq)).1, (hr0_sp.2.2.1 q (Finset.mem_range.mp hq)).1]
          rw [hsum_ue_ve] at hdE_s hdE_m
          rw [hsum_uo_vo] at hdO_s hdO_m
          set scE := dotWeight104Shr10 ueW veW1
          set scO := dotWeight104Shr10 uoW voW1
          have hscE_eta : (match scE with | .mk gn gm => (gn, gm)) = (scE.neg, scE.mag) := by
            cases scE; rfl
          -- Simplify the `match dotWeight104Shr10` and `letStrict`:
          rcases hscE_mk : scE with ⟨geNeg, geMag54⟩
          rcases hscO_mk : scO with ⟨goNeg, goMag54⟩
          simp only [hscE_mk, hscO_mk] at hdE_s hdE_m hdO_s hdO_m
          elim_nat_strict_sound
          set pEv86 := dotPolyVec104 initSl mK ueW tE54
          set pEv54 := ((((((pEv86 &&& mK) + bK) &&& mK) >>> 32) &&& kp96K) +
            (2 ^ (K * 128) - repLimbMask K 128 (2 ^ 94))) &&& mK
          set pOd86 := dotPolyVec104 initSl mK uoW tO54
          set pOd54 := ((((((pOd86 &&& mK) + bK) &&& mK) >>> 32) &&& kp96K) +
            (2 ^ (K * 128) - repLimbMask K 128 (2 ^ 94))) &&& mK
          have hcasesE :
              Nat.casesOn (motive := fun _ => ℕ) geMag54 accEv
                (fun _ => ifB geNeg then (accEv - geMag54 * pEv54) else (accEv + geMag54 * pEv54)) =
              Bool.casesOn (motive := fun _ => ℕ) geNeg (accEv + geMag54 * pEv54) (accEv - geMag54 * pEv54) :=
            signedTermStep_eq geNeg geMag54 accEv pEv54
          have hcasesO :
              Nat.casesOn (motive := fun _ => ℕ) goMag54 accOd
                (fun _ => ifB goNeg then (accOd - goMag54 * pOd54) else (accOd + goMag54 * pOd54)) =
              Bool.casesOn (motive := fun _ => ℕ) goNeg (accOd + goMag54 * pOd54) (accOd - goMag54 * pOd54) :=
            signedTermStep_eq goNeg goMag54 accOd pOd54
          rw [hcasesE, hcasesO]
          -- Soundness of `pEv54` and `pOd54`:
          have hpEv86_mod : PackedMod K pEv86
              (fun k => ∑ q ∈ Finset.range 104, outerUeInt aIdx q * rowVecEvenIntSeq pos q k) := by
            have hd := dotPolyFull_sound hK_le ueW tE54 (rowVecEvenIntSeq pos)
              (fun q hq => (hr0_sp.2.2.2.1 q hq).1)
              (fun q hq => (hue q hq).2)
              (fun q hq => (hr0_sp.2.2.2.1 q hq).2)
            refine packedMod_congr hd (fun k _ => Finset.sum_congr rfl fun q hq => ?_)
            rw [(hue q (Finset.mem_range.mp hq)).1]
          have hpEv54_mod : PackedMod K pEv54 (rowDotEvenIntSeq aIdx pos) :=
            (packedMod_shrFloor hK_pos hK_le (sh := 32) (by decide) (by decide) hpEv86_mod
              (fun k hk => (rowDotIntSeq_headroom_and_bounds ha hpos_lt (lt_of_lt_of_le hk hK_le)).1)).1
          have hpOd86_mod : PackedMod K pOd86
              (fun k => ∑ q ∈ Finset.range 104, outerUoInt aIdx q * rowVecOddIntSeq pos q k) := by
            have hd := dotPolyFull_sound hK_le uoW tO54 (rowVecOddIntSeq pos)
              (fun q hq => (hr0_sp.2.2.2.2 q hq).1)
              (fun q hq => (huo q hq).2)
              (fun q hq => (hr0_sp.2.2.2.2 q hq).2)
            refine packedMod_congr hd (fun k _ => Finset.sum_congr rfl fun q hq => ?_)
            rw [(huo q (Finset.mem_range.mp hq)).1]
          have hpOd54_mod : PackedMod K pOd54 (rowDotOddIntSeq aIdx pos) :=
            (packedMod_shrFloor hK_pos hK_le (sh := 32) (by decide) (by decide) hpOd86_mod
              (fun k hk => (rowDotIntSeq_headroom_and_bounds ha hpos_lt (lt_of_lt_of_le hk hK_le)).2.1)).1
          have hpEv54_le : pEv54 ≤ M := by
            dsimp only [pEv54, mK, M]
            rw [nat_and_two_pow_sub_one]
            exact le_trans (le_of_lt (Nat.mod_lt _ (by positivity)))
              (Nat.pow_le_pow_right (by decide) (by omega_safe))
          have hpOd54_le : pOd54 ≤ M := by
            dsimp only [pOd54, mK, M]
            rw [nat_and_two_pow_sub_one]
            exact le_trans (le_of_lt (Nat.mod_lt _ (by positivity)))
              (Nat.pow_le_pow_right (by decide) (by omega_safe))
          have hgeMag_le : geMag54 ≤ 2 ^ 58 := by
            have h1 := (hmag_row_le pos hpos_lt).1
            unfold outerMatEvenInt at h1
            have : geMag54 = |intShrFloor 10 (∑ q ∈ Finset.range 104, outerUeInt aIdx q * outerVeInt q pos)|.toNat := by
              rw [← hdE_m]; simp
            rwa [this]
          have hgoMag_le : goMag54 ≤ 2 ^ 58 := by
            have h1 := (hmag_row_le pos hpos_lt).2
            unfold outerMatOddInt at h1
            have : goMag54 = |intShrFloor 10 (∑ q ∈ Finset.range 104, outerUoInt aIdx q * outerVoInt q pos)|.toNat := by
              rw [← hdO_m]; simp
            rwa [this]
          have hmulE_le : geMag54 * pEv54 ≤ 2 ^ 58 * M := Nat.mul_le_mul hgeMag_le hpEv54_le
          have hmulO_le : goMag54 * pOd54 ≤ 2 ^ 58 * M := Nat.mul_le_mul hgoMag_le hpOd54_le
          have haccEv_next := packedMod_add_signed_mul (neg := geNeg) hmE hpEv54_mod
            (fun _ => le_trans hmulE_le (by nlinarith))
          rw [hdE_s] at haccEv_next
          change PackedMod K _ (fun k => cEv k + outerMatEvenInt aIdx pos * rowDotEvenIntSeq aIdx pos k)
            at haccEv_next
          have haccOd_next := packedMod_add_signed_mul (neg := goNeg) hmO hpOd54_mod
            (fun _ => le_trans hmulO_le (by nlinarith))
          rw [hdO_s] at haccOd_next
          change PackedMod K _ (fun k => cOd k + outerMatOddInt aIdx pos * rowDotOddIntSeq aIdx pos k)
            at haccOd_next
          have htail_sp : RowListSpec K (pos + 1) cnt' rtail := by
            refine ⟨by simp at hlen; omega_safe, fun r hr => ?_⟩
            obtain ⟨rwT, h1, h2⟩ := hsp (r + 1) (by omega_safe)
            have hidx : pos + (r + 1) = pos + 1 + r := by omega_safe
            rw [hidx] at h2
            exact ⟨rwT, h1, h2⟩
          have hslE_next : (cnt' * 2 ^ 58) * M ≤
              Bool.casesOn geNeg (accEv + geMag54 * pEv54) (accEv - geMag54 * pEv54) := by
            cases geNeg <;> simp <;> nlinarith
          have hslO_next : (cnt' * 2 ^ 58) * M ≤
              Bool.casesOn goNeg (accOd + goMag54 * pOd54) (accOd - goMag54 * pOd54) := by
            cases goNeg <;> simp <;> nlinarith
          have hstep_ih := ih (pos + 1) cnt'
            (Bool.casesOn geNeg (accEv + geMag54 * pEv54) (accEv - geMag54 * pEv54))
            (Bool.casesOn goNeg (accOd + goMag54 * pOd54) (accOd - goMag54 * pOd54))
            (fun k => cEv k + outerMatEvenInt aIdx pos * rowDotEvenIntSeq aIdx pos k)
            (fun k => cOd k + outerMatOddInt aIdx pos * rowDotOddIntSeq aIdx pos k)
            (by omega_safe) htail_sp haccEv_next haccOd_next hslE_next hslO_next
          rcases hres_tail :
              sumRowsAtA128 initSl mK bK kp96K (2 ^ (K * 128) - repLimbMask K 128 (2 ^ 94))
                kp74K (2 ^ (K * 128) - repLimbMask K 128 (2 ^ 72)) ueW uoW rtail
                (Bool.casesOn geNeg (accEv + geMag54 * pEv54) (accEv - geMag54 * pEv54))
                (Bool.casesOn goNeg (accOd + goMag54 * pOd54) (accOd - goMag54 * pOd54))
            with ⟨bEvOut, bOdOut⟩
          rw [hres_tail] at hstep_ih
          intro hbdE hbdO
          have hsumE_rw : ∀ k : ℕ,
              cEv k + outerMatEvenInt aIdx pos * rowDotEvenIntSeq aIdx pos k +
                ∑ r ∈ Finset.range cnt',
                  outerMatEvenInt aIdx (pos + 1 + r) * rowDotEvenIntSeq aIdx (pos + 1 + r) k =
              cEv k + ∑ r ∈ Finset.range (cnt' + 1),
                outerMatEvenInt aIdx (pos + r) * rowDotEvenIntSeq aIdx (pos + r) k := by
            intro k
            rw [Finset.sum_range_succ']
            simp only [Nat.add_zero]
            have hs : (∑ r ∈ Finset.range cnt',
                outerMatEvenInt aIdx (pos + 1 + r) * rowDotEvenIntSeq aIdx (pos + 1 + r) k) =
              ∑ r ∈ Finset.range cnt',
                outerMatEvenInt aIdx (pos + (r + 1)) * rowDotEvenIntSeq aIdx (pos + (r + 1)) k :=
              Finset.sum_congr rfl fun r _ => by
                have : pos + 1 + r = pos + (r + 1) := by omega_safe
                rw [this]
            rw [hs]; ring
          have hsumO_rw : ∀ k : ℕ,
              cOd k + outerMatOddInt aIdx pos * rowDotOddIntSeq aIdx pos k +
                ∑ r ∈ Finset.range cnt',
                  outerMatOddInt aIdx (pos + 1 + r) * rowDotOddIntSeq aIdx (pos + 1 + r) k =
              cOd k + ∑ r ∈ Finset.range (cnt' + 1),
                outerMatOddInt aIdx (pos + r) * rowDotOddIntSeq aIdx (pos + r) k := by
            intro k
            rw [Finset.sum_range_succ']
            simp only [Nat.add_zero]
            have hs : (∑ r ∈ Finset.range cnt',
                outerMatOddInt aIdx (pos + 1 + r) * rowDotOddIntSeq aIdx (pos + 1 + r) k) =
              ∑ r ∈ Finset.range cnt',
                outerMatOddInt aIdx (pos + (r + 1)) * rowDotOddIntSeq aIdx (pos + (r + 1)) k :=
              Finset.sum_congr rfl fun r _ => by
                have : pos + 1 + r = pos + (r + 1) := by omega_safe
                rw [this]
            rw [hs]; ring
          obtain ⟨hOutE, hOutO⟩ := hstep_ih
            (fun k hk => by rw [hsumE_rw]; exact hbdE k hk)
            (fun k hk => by rw [hsumO_rw]; exact hbdO k hk)
          exact ⟨packedMod_congr hOutE (fun k _ => by rw [hsumE_rw]),
                 packedMod_congr hOutO (fun k _ => by rw [hsumO_rw])⟩
  have hinit_sl_cnt : (count * 2 ^ 58) * M ≤ initSl := by
    rw [hinit_eq]
    exact Nat.mul_le_mul_right M (by nlinarith [(by decide : 633 * 2 ^ 58 ≤ 2 ^ 68)])
  have hmain := hwalk rows nLo count initSl initSl (fun _ => 0) (fun _ => 0)
    hcnt hrows (packedMod_initSlack hK_le) (packedMod_initSlack hK_le)
    hinit_sl_cnt hinit_sl_cnt
  rcases hres :
      sumRowsAtA128 initSl mK bK kp96K (2 ^ (K * 128) - repLimbMask K 128 (2 ^ 94))
        kp74K (2 ^ (K * 128) - repLimbMask K 128 (2 ^ 72)) ueW uoW rows initSl initSl
    with ⟨bEv, bOd⟩
  rw [hres] at hmain
  obtain ⟨hE, hO⟩ := hmain
    (fun k hk => by
      rw [zero_add]; exact (bandIntSeq_headroom ha hcnt (lt_of_lt_of_le hk hK_le)).1)
    (fun k hk => by
      rw [zero_add]; exact (bandIntSeq_headroom ha hcnt (lt_of_lt_of_le hk hK_le)).2)
  exact ⟨packedMod_congr hE (fun _ _ => by rw [zero_add]; rfl),
         packedMod_congr hO (fun _ _ => by rw [zero_add]; rfl)⟩

def activeKeep (aIdx : ℕ) : ℕ := 1472 - 64 * (aIdx / 64)

lemma activeKeep_bounds {aIdx : ℕ} (ha : aIdx < 1472) :
    0 < activeKeep aIdx ∧ 1472 - aIdx ≤ activeKeep aIdx ∧ activeKeep aIdx ≤ 1472 := by
  unfold activeKeep; omega_safe

lemma outerALoopStep_body_sound {K nLo count aIdx : ℕ}
    (ha : aIdx < 1472) (hcnt : nLo + count ≤ 633)
    (hK_lo : 1472 - aIdx ≤ K) (hK_hi : K ≤ 1472)
    (rows : List RowResult128) (hrows : RowListSpec K nLo count rows)
    (curEv : ℕ) (hcurEv : PackedMod K curEv (quantPengPowSeq (2 * aIdx)))
    (acc : ℕ) (cAcc : ℕ → ℤ) (hacc : PackedMod 1472 acc cAcc)
    {ad32K ad54K : ℕ}
    (had32 : ad32K = 2 ^ (K * 128) - repLimbMask K 128 (2 ^ 94) ∨
             ad32K = (2 ^ (K * 128) - repLimbMask K 128 (2 ^ 94)) &&& (2 ^ (K * 128) - 1))
    (had54 : ad54K = 2 ^ (K * 128) - repLimbMask K 128 (2 ^ 72) ∨
             ad54K = (2 ^ (K * 128) - repLimbMask K 128 (2 ^ 72)) &&& (2 ^ (K * 128) - 1))
    (ueW uoW : Weight104)
    (hue : ∀ q < 104, weightSigned ueW q = outerUeInt aIdx q ∧ weightMag ueW q ≤ 2 ^ 35)
    (huo : ∀ q < 104, weightSigned uoW q = outerUoInt aIdx q ∧ weightMag uoW q ≤ 2 ^ 35) :
    let mK := 2 ^ (K * 128) - 1
    let bK := repLimbMask K 128 (2 ^ 126)
    let rh54K := repLimbMask K 128 (2 ^ 53)
    let kp96K := repLimbMask K 128 (2 ^ 96 - 1)
    let kp74K := repLimbMask K 128 (2 ^ 74 - 1)
    let q1K := canonicalCtx.q1Packed41_128 &&& mK
    let u1 := (((curEv * q1K) &&& mK) + bK) &&& mK
    let curOd := ((((u1 + rh54K) >>> 54) &&& kp74K) + ad54K) &&& mK
    let u2 := (((curOd * q1K) &&& mK) + bK) &&& mK
    let nextEv := ((((u2 + rh54K) >>> 54) &&& kp74K) + ad54K) &&& mK
    PackedMod K nextEv (quantPengPowSeq (2 * (aIdx + 1))) ∧
    match sumRowsAtA128 canonicalCtx.initSlack128 mK bK kp96K ad32K kp74K ad54K
            ueW uoW rows canonicalCtx.initSlack128 canonicalCtx.initSlack128 with
    | .mk bEv bOd =>
      let prodEv := ((bEv * curEv) <<< (aIdx * 128)) &&& canonicalCtx.mask128
      let prodOd := ((bOd * curOd) <<< (aIdx * 128)) &&& canonicalCtx.mask128
      let accNext := (acc + prodOd + (canonicalCtx.mod128 - prodEv)) &&& canonicalCtx.mask128
      PackedMod 1472 accNext
        (fun k => cAcc k +
          (shiftSeq aIdx (cauchySeq (bandOddIntSeq nLo count aIdx) (quantPengPowSeq (2 * aIdx + 1))) k -
           shiftSeq aIdx (cauchySeq (bandEvenIntSeq nLo count aIdx) (quantPengPowSeq (2 * aIdx))) k)) := by
  intro mK bK rh54K kp96K kp74K q1K u1 curOd u2 nextEv
  have hK_pos : 0 < K := by omega_safe
  obtain ⟨_, _, _, hMod, hMask, hInitSl, _, _, _, _, _, _, _, _, _, _, hQ1⟩ := canonicalCtx_fields
  have had54_eq : ad54K = 2 ^ (K * 128) - repLimbMask K 128 (2 ^ 72) := by
    rcases had54 with h | h
    · exact h
    · rw [h]; exact sub_repLimbMask_and_eq K 72 hK_pos hK_hi (by decide)
  have hq1K_mod : PackedMod K q1K pengQuantSeq := packedMod_shrink hK_hi hQ1
  have hcurOd_mod : PackedMod K curOd (quantPengPowSeq (2 * aIdx + 1)) := by
    dsimp only [curOd, u1]
    rw [had54_eq]
    have hmul1 := packedMod_mul hcurEv hq1K_mod
    exact (packedMod_shrRound hK_pos hK_hi hmul1
      (fun k hk => quantPengPowSeq_step_headroom (by omega_safe) (lt_of_lt_of_le hk hK_hi))).1
  have hnextEv_mod : PackedMod K nextEv (quantPengPowSeq (2 * (aIdx + 1))) := by
    dsimp only [nextEv, u2]
    rw [had54_eq]
    have hmul2 := packedMod_mul hcurOd_mod hq1K_mod
    have hr := (packedMod_shrRound hK_pos hK_hi hmul2
      (fun k hk => quantPengPowSeq_step_headroom (by omega_safe) (lt_of_lt_of_le hk hK_hi))).1
    have hidx : 2 * (aIdx + 1) = (2 * aIdx + 1) + 1 := by omega_safe
    rw [hidx]; exact hr
  refine ⟨hnextEv_mod, ?_⟩
  rw [hInitSl]
  have hsumRows := sumRowsAtA_sound hK_pos hK_hi ha hcnt ueW uoW hue huo rows hrows had32 had54
  rcases hsr :
      sumRowsAtA128 ((1 <<< (1472 * 128)) <<< 68) mK bK kp96K ad32K kp74K ad54K
        ueW uoW rows ((1 <<< (1472 * 128)) <<< 68) ((1 <<< (1472 * 128)) <<< 68)
    with ⟨bEv, bOd⟩
  rw [hsr] at hsumRows
  obtain ⟨hbEv_mod, hbOd_mod⟩ := hsumRows
  dsimp only
  rw [hMod, hMask]
  have hprodEv_mod : PackedMod 1472
      (((bEv * curEv) <<< (aIdx * 128)) &&& (2 ^ (1472 * 128) - 1))
      (shiftSeq aIdx (cauchySeq (bandEvenIntSeq nLo count aIdx) (quantPengPowSeq (2 * aIdx)))) :=
    packedMod_mask (packedMod_shift_limbs (N := 1472) (a := aIdx) (by omega_safe)
      (packedMod_of_le hK_lo (packedMod_mul hbEv_mod hcurEv)))
  have hprodOd_mod : PackedMod 1472
      (((bOd * curOd) <<< (aIdx * 128)) &&& (2 ^ (1472 * 128) - 1))
      (shiftSeq aIdx (cauchySeq (bandOddIntSeq nLo count aIdx) (quantPengPowSeq (2 * aIdx + 1)))) :=
    packedMod_mask (packedMod_shift_limbs (N := 1472) (a := aIdx) (by omega_safe)
      (packedMod_of_le hK_lo (packedMod_mul hbOd_mod hcurOd_mod)))
  have hprodEv_le : (((bEv * curEv) <<< (aIdx * 128)) &&& (2 ^ (1472 * 128) - 1)) ≤
      2 ^ (1472 * 128) := by
    rw [nat_and_two_pow_sub_one]; exact le_of_lt (Nat.mod_lt _ (by positivity))
  have hcomb := packedMod_sub_mod (packedMod_add hacc hprodOd_mod) hprodEv_mod hprodEv_le
  exact packedMod_congr hcomb (fun _ _ => by ring)

lemma outerALoop_sound {nLo count : ℕ} (hcnt : nLo + count ≤ 633) :
    ∀ (rem aIdx : ℕ)
      (rows : List RowResult128)
      (ad32In ad54In curEv acc : ℕ) (cAcc : ℕ → ℤ),
      aIdx + rem = 1472 →
      let KIn := if aIdx = 0 then 1472 else activeKeep (aIdx - 1)
      RowListSpec KIn nLo count rows →
      PackedMod KIn curEv (quantPengPowSeq (2 * aIdx)) →
      PackedMod 1472 acc cAcc →
      (ad32In = 2 ^ (KIn * 128) - repLimbMask KIn 128 (2 ^ 94) ∨
       ad32In = (2 ^ (KIn * 128) - repLimbMask KIn 128 (2 ^ 94)) &&& (2 ^ (KIn * 128) - 1)) →
      (ad54In = 2 ^ (KIn * 128) - repLimbMask KIn 128 (2 ^ 72) ∨
       ad54In = (2 ^ (KIn * 128) - repLimbMask KIn 128 (2 ^ 72)) &&& (2 ^ (KIn * 128) - 1)) →
      PackedMod 1472
        (outerALoop128 canonicalCtx aIdx rows
          (2 ^ (KIn * 128) - 1)
          (repLimbMask KIn 128 (2 ^ 126))
          (repLimbMask KIn 128 (2 ^ 53))
          (repLimbMask KIn 128 (2 ^ 96 - 1))
          ad32In
          (repLimbMask KIn 128 (2 ^ 74 - 1))
          ad54In
          curEv (uePackedRows36.drop aIdx) (uoPackedRows36.drop aIdx) acc)
        (fun k => cAcc k +
          ∑ a ∈ Finset.Ico aIdx 1472,
            (shiftSeq a (cauchySeq (bandOddIntSeq nLo count a) (quantPengPowSeq (2 * a + 1))) k -
             shiftSeq a (cauchySeq (bandEvenIntSeq nLo count a) (quantPengPowSeq (2 * a))) k)) := by
  have hue_len : uePackedRows36.length = 1472 := (checkAll1472RowsL1_imp outerLeftFactorUeL1_ok).1
  have huo_len : uoPackedRows36.length = 1472 := (checkAll1472RowsL1_imp outerLeftFactorUoL1_ok).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hBiasFull, hRHalfFull, hKp74Full, _, hKp96Full, _, _⟩ :=
    canonicalCtx_fields
  intro rem; induction rem with
  | zero =>
      intro aIdx rows ad32In ad54In curEv acc cAcc hsum _ _ hacc _ _
      have ha : aIdx = 1472 := by omega_safe
      subst ha
      have hd : uePackedRows36.drop 1472 = [] := List.drop_eq_nil_of_le (by omega_safe)
      rw [hd]
      unfold outerALoop128
      simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
      exact hacc
  | succ rem' ih =>
      intro aIdx rows ad32In ad54In curEv acc cAcc hsum hrows hcurEv hacc had32 had54
      have ha_lt : aIdx < 1472 := by omega_safe
      set KIn := if aIdx = 0 then 1472 else activeKeep (aIdx - 1)
      have hcons_ue : uePackedRows36.drop aIdx =
          uePackedRows36.getD aIdx 0 :: uePackedRows36.drop (aIdx + 1) := by
        have hlt : aIdx < uePackedRows36.length := by omega_safe
        rw [← List.cons_getElem_drop_succ (h := hlt)]
        congr 1; rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      have hcons_uo : uoPackedRows36.drop aIdx =
          uoPackedRows36.getD aIdx 0 :: uoPackedRows36.drop (aIdx + 1) := by
        have hlt : aIdx < uoPackedRows36.length := by omega_safe
        rw [← List.cons_getElem_drop_succ (h := hlt)]
        congr 1; rw [List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      rw [hcons_ue, hcons_uo]
      unfold outerALoop128
      obtain ⟨ueW, hue_eq, hueW⟩ := unpackWeightFull_sound (uePackedRows36.getD aIdx 0) _
      obtain ⟨uoW, huo_eq, huoW⟩ := unpackWeightFull_sound (uoPackedRows36.getD aIdx 0) _
      have hue_sp : ∀ q < 104, weightSigned ueW q = outerUeInt aIdx q ∧ weightMag ueW q ≤ 2 ^ 35 :=
        fun q hq => ⟨(hueW q hq).1, (hueW q hq).2.2⟩
      have huo_sp : ∀ q < 104, weightSigned uoW q = outerUoInt aIdx q ∧ weightMag uoW q ≤ 2 ^ 35 :=
        fun q hq => ⟨(huoW q hq).1, (huoW q hq).2.2⟩
      set doShrink := Nat.casesOn (motive := fun _ => Bool) aIdx false
        (fun _ => Nat.beq (aIdx &&& 63) 0)
      have hand63 : aIdx &&& 63 = aIdx % 64 := by
        change aIdx &&& (2 ^ 6 - 1) = aIdx % 64
        rw [nat_and_two_pow_sub_one]; rfl
      by_cases hsh : doShrink = true
      · -- `doShrink = true`: `aIdx > 0` and `aIdx % 64 = 0`, so `1472 - aIdx = activeKeep aIdx ≤ KIn`
        have ha_pos : 0 < aIdx := by
          rcases aIdx with _ | _
          · simp [doShrink] at hsh
          · omega_safe
        have hmod64 : aIdx % 64 = 0 := by
          rcases aIdx with _ | p
          · omega_safe
          · dsimp only [doShrink] at hsh
            rw [Nat.beq_eq] at hsh
            rw [← hand63]; exact hsh
        have hK_eq : 1472 - aIdx = activeKeep aIdx := by unfold activeKeep; omega_safe
        have hK_le_KIn : activeKeep aIdx ≤ KIn := by
          dsimp only [KIn]; unfold activeKeep; split_ifs <;> omega_safe
        simp only [hsh]
        elim_nat_strict_sound
        have hpow_nk : (1 <<< ((1472 - aIdx) * 128) : ℕ) = 2 ^ ((activeKeep aIdx) * 128) := by
          rw [hK_eq, Nat.shiftLeft_eq, one_mul]
        have hKA_bounds := activeKeep_bounds ha_lt
        rw [hpow_nk, hBiasFull, hRHalfFull, hKp96Full, hKp74Full]
        rw [repLimbMask_and_pow_sub_one hK_le_KIn.trans ?_ (by decide) (by decide),
            repLimbMask_and_pow_sub_one (hKA_bounds.2.2) (by decide) (by decide),
            repLimbMask_and_pow_sub_one (hKA_bounds.2.2) (by decide) (by decide),
            repLimbMask_and_pow_sub_one (hKA_bounds.2.2) (by decide) (by decide)]
        · obtain ⟨rowsShrunk, hrs_eq, hrs_sp⟩ :=
            maskRowResults_sound hK_le_KIn hKA_bounds.2.2 rows hrows _
          rw [hrs_eq]; dsimp only
          rw [hue_eq]; dsimp only
          rw [huo_eq]; dsimp only
          simp only [repLimbMaskStrict_eq, hK_eq,
            show (1 <<< 94 : ℕ) = 2 ^ 94 by decide,
            show (1 <<< 72 : ℕ) = 2 ^ 72 by decide]
          have hcurEv_sh : PackedMod (activeKeep aIdx)
              (curEv &&& (2 ^ (activeKeep aIdx * 128) - 1)) (quantPengPowSeq (2 * aIdx)) :=
            packedMod_shrink hK_le_KIn hcurEv
          have hstep := outerALoopStep_body_sound ha_lt hcnt
            hKA_bounds.2.1 hKA_bounds.2.2 rowsShrunk hrs_sp
            (curEv &&& (2 ^ (activeKeep aIdx * 128) - 1)) hcurEv_sh
            acc cAcc hacc (Or.inr rfl) (Or.inr rfl) ueW uoW hue_sp huo_sp
          obtain ⟨hnextEv, hbody⟩ := hstep
          rcases hsr : sumRowsAtA128 canonicalCtx.initSlack128
              (2 ^ (activeKeep aIdx * 128) - 1)
              (repLimbMask (activeKeep aIdx) 128 (2 ^ 126))
              (repLimbMask (activeKeep aIdx) 128 (2 ^ 96 - 1))
              ((2 ^ (activeKeep aIdx * 128) - repLimbMask (activeKeep aIdx) 128 (2 ^ 94)) &&&
                (2 ^ (activeKeep aIdx * 128) - 1))
              (repLimbMask (activeKeep aIdx) 128 (2 ^ 74 - 1))
              ((2 ^ (activeKeep aIdx * 128) - repLimbMask (activeKeep aIdx) 128 (2 ^ 72)) &&&
                (2 ^ (activeKeep aIdx * 128) - 1))
              ueW uoW rowsShrunk canonicalCtx.initSlack128 canonicalCtx.initSlack128
            with ⟨bEv, bOd⟩
          rw [hsr] at hbody ⊢
          dsimp only at hbody ⊢
          have hKNext : (if aIdx + 1 = 0 then 1472 else activeKeep ((aIdx + 1) - 1)) =
              activeKeep aIdx := by simp
          have hih := ih (aIdx + 1) rowsShrunk _ _ _ _ _
            (by omega_safe) (by rw [hKNext]; exact hrs_sp) (by rw [hKNext]; exact hnextEv) hbody
            (by rw [hKNext]; exact Or.inr rfl) (by rw [hKNext]; exact Or.inr rfl)
          rw [hKNext] at hih
          refine packedMod_congr hih (fun k _ => ?_)
          rw [Finset.sum_eq_sum_Ico_succ_bot ha_lt]; ring
        · dsimp only [KIn]; unfold activeKeep; split_ifs <;> omega_safe
      · -- `doShrink = false`: `KIn = activeKeep aIdx`!
        have hsh_f : doShrink = false := by
          cases hd : doShrink with
          | false => rfl
          | true => exact absurd hd hsh
        have hKIn_eq : KIn = activeKeep aIdx := by
          rcases aIdx with _ | p
          · rfl
          · dsimp only [doShrink] at hsh_f
            have hne0 : (p + 1) % 64 ≠ 0 := by
              intro hz
              rw [hand63, hz] at hsh_f
              simp at hsh_f
            dsimp only [KIn]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel]
            unfold activeKeep; omega_safe
        simp only [hsh_f]
        elim_nat_strict_sound
        rw [hue_eq]; dsimp only
        rw [huo_eq]; dsimp only
        have hKA_bounds := activeKeep_bounds ha_lt
        rw [hKIn_eq] at hrows hcurEv had32 had54 ⊢
        have hstep := outerALoopStep_body_sound ha_lt hcnt
          hKA_bounds.2.1 hKA_bounds.2.2 rows hrows curEv hcurEv
          acc cAcc hacc had32 had54 ueW uoW hue_sp huo_sp
        obtain ⟨hnextEv, hbody⟩ := hstep
        rcases hsr : sumRowsAtA128 canonicalCtx.initSlack128
            (2 ^ (activeKeep aIdx * 128) - 1)
            (repLimbMask (activeKeep aIdx) 128 (2 ^ 126))
            (repLimbMask (activeKeep aIdx) 128 (2 ^ 96 - 1))
            ad32In
            (repLimbMask (activeKeep aIdx) 128 (2 ^ 74 - 1))
            ad54In
            ueW uoW rows canonicalCtx.initSlack128 canonicalCtx.initSlack128
          with ⟨bEv, bOd⟩
        rw [hsr] at hbody ⊢
        dsimp only at hbody ⊢
        have hKNext : (if aIdx + 1 = 0 then 1472 else activeKeep ((aIdx + 1) - 1)) =
            activeKeep aIdx := by simp
        have hih := ih (aIdx + 1) rows ad32In ad54In _ _ _
          (by omega_safe) (by rw [hKNext]; exact hrows) (by rw [hKNext]; exact hnextEv) hbody
          (by rw [hKNext]; exact had32) (by rw [hKNext]; exact had54)
        rw [hKNext] at hih
        refine packedMod_congr hih (fun k _ => ?_)
        rw [Finset.sum_eq_sum_Ico_succ_bot ha_lt]; ring

/-- **Exact Integer Semantics of `computeMiniBandAll128`**:
For every `nLo + count ≤ 633`, `computeMiniBandAll128 nLo count` packs `miniBandIntSeq nLo count`
in signed radix `2^128` modulo `2^(1472 * 128)`. -/
theorem computeMiniBandAll_packedMod {nLo count : ℕ} (hcnt : nLo + count ≤ 633) :
    PackedMod 1472 (computeMiniBandAll128 nLo count) (miniBandIntSeq nLo count) := by
  unfold computeMiniBandAll128
  rw [mkMiniBandCtx_eq]
  dsimp only
  obtain ⟨cols, hcols_eq, hcols_len, hcols_sp⟩ :=
    prepCols_sound (nStart := nLo) (by omega_safe) [] _
  rw [hcols_eq, List.reverse_nil, List.nil_append]
  dsimp only
  obtain ⟨initRows, hrows_eq, hrows_sp⟩ :=
    buildRows_sound hcnt cols [] _ (by omega_safe) hcols_sp
  rw [hrows_eq, List.reverse_nil, List.nil_append]
  dsimp only
  obtain ⟨_, _, _, _, hMask, _, _, _, _, _, hBias, hRHalf, hKp74, hAd54, hKp96, hAd32, _⟩ :=
    canonicalCtx_fields
  rw [hMask, hBias, hRHalf, hKp96, hAd32, hKp74, hAd54]
  have hcur0 : PackedMod 1472 (1 <<< 54) (quantPengPowSeq 0) := by
    unfold PackedMod
    rw [Finset.sum_eq_single 0]
    · simp [quantPengPowSeq]; decide
    · intro k _ hk0; simp [quantPengPowSeq, hk0]
    · intro h; simp at h
  have hdrop0_ue : uePackedRows36 = uePackedRows36.drop 0 := rfl
  have hdrop0_uo : uoPackedRows36 = uoPackedRows36.drop 0 := rfl
  conv in outerALoop128 _ _ _ _ _ _ _ _ _ _ _ uePackedRows36 uoPackedRows36 _ =>
    rw [hdrop0_ue, hdrop0_uo]
  have hloop := outerALoop_sound hcnt 1472 0 initRows
    (2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 94))
    (2 ^ (1472 * 128) - repLimbMask 1472 128 (2 ^ 72))
    (1 <<< 54) 0 (fun _ => 0) rfl
    hrows_sp hcur0 (packedMod_zero 1472) (Or.inl rfl) (Or.inl rfl)
  refine packedMod_congr hloop (fun k _ => ?_)
  rw [zero_add, Nat.Ico_zero_eq_range]
  rfl

/-! ## Section C: Truncated `ℓ¹` Perturbation Calculus and `SF = 2^54` Mini-Band Error Bound -/

/-- Truncated `ℓ¹` norm on degrees `0, …, K - 1`. -/
def seqTruncNorm (K : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range K, |f k|

/-- Cauchy convolution of two real sequences. -/
def realCauchySeq (f g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (k + 1), f d * g (k - d)

/-- Monomial shift `u^s * f(u)` on real sequences. -/
def realShiftSeq (s : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  if s ≤ k then f (k - s) else 0

lemma seqTruncNorm_nonneg (K : ℕ) (f : ℕ → ℝ) : 0 ≤ seqTruncNorm K f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma seqTruncNorm_mono {K' K : ℕ} (hle : K' ≤ K) (f : ℕ → ℝ) :
    seqTruncNorm K' f ≤ seqTruncNorm K f :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) (fun _ _ _ => abs_nonneg _)

lemma seqTruncNorm_add_le (K : ℕ) (f g : ℕ → ℝ) :
    seqTruncNorm K (fun k => f k + g k) ≤ seqTruncNorm K f + seqTruncNorm K g := by
  unfold seqTruncNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => abs_add_le _ _

lemma seqTruncNorm_sub_le (K : ℕ) (f g : ℕ → ℝ) :
    seqTruncNorm K (fun k => f k - g k) ≤ seqTruncNorm K f + seqTruncNorm K g := by
  unfold seqTruncNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => abs_sub _ _

lemma seqTruncNorm_tri (K : ℕ) (f g h : ℕ → ℝ) :
    seqTruncNorm K (fun k => f k - h k) ≤
      seqTruncNorm K (fun k => f k - g k) + seqTruncNorm K (fun k => g k - h k) := by
  unfold seqTruncNorm
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => abs_sub_le (f k) (g k) (h k)

lemma seqTruncNorm_const_mul (K : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    seqTruncNorm K (fun k => c * f k) = |c| * seqTruncNorm K f := by
  unfold seqTruncNorm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => abs_mul c (f k)

lemma seqTruncNorm_finset_sum_le {ι : Type*} (S : Finset ι) (K : ℕ) (F : ι → ℕ → ℝ) :
    seqTruncNorm K (fun k => ∑ i ∈ S, F i k) ≤ ∑ i ∈ S, seqTruncNorm K (F i) := by
  unfold seqTruncNorm
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _

lemma seqTruncNorm_realShiftSeq_eq {N a : ℕ} (ha : a ≤ N) (f : ℕ → ℝ) :
    seqTruncNorm N (realShiftSeq a f) = seqTruncNorm (N - a) f := by
  unfold seqTruncNorm
  have hsplit : Finset.range N = Finset.range a ∪ Finset.Ico a N := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega_safe
  rw [hsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro k h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega_safe)]
  have hlow : ∑ k ∈ Finset.range a, |realShiftSeq a f k| = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    unfold realShiftSeq
    have : ¬ (a ≤ k) := not_le.mpr (Finset.mem_range.mp hk)
    simp [this]
  rw [hlow, zero_add]
  refine Finset.sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega_safe
  · intro kA hA kB hB heq; rw [Finset.mem_Ico] at hA hB; omega_safe
  · intro m hm; rw [Finset.mem_range] at hm
    refine ⟨a + m, ?_, by omega_safe⟩
    rw [Finset.mem_Ico]; omega_safe
  · intro k hk
    unfold realShiftSeq
    simp [(Finset.mem_Ico.mp hk).1]

lemma seqTruncNorm_realShiftSeq_one_le (K : ℕ) (f : ℕ → ℝ) :
    seqTruncNorm K (realShiftSeq 1 f) ≤ seqTruncNorm K f := by
  rcases K with _ | K'
  · simp [seqTruncNorm]
  · rw [seqTruncNorm_realShiftSeq_eq (N := K' + 1) (a := 1) (by omega_safe)]
    exact seqTruncNorm_mono (by omega_safe) f

lemma realCauchySeq_eq_filter_product (K : ℕ) (f g : ℕ → ℝ) {k : ℕ} (hk : k < K) :
    (∑ ij ∈ (Finset.range K ×ˢ Finset.range K).filter (fun ij => ij.1 + ij.2 = k),
      f ij.1 * g ij.2) = realCauchySeq f g k := by
  unfold realCauchySeq
  refine Finset.sum_bij (fun ij _ => ij.1) ?_ ?_ ?_ ?_
  · intro ij hij
    have heq := (Finset.mem_filter.mp hij).2
    rw [Finset.mem_range]; omega_safe
  · intro ijA hA ijB hB hfst
    have eA := (Finset.mem_filter.mp hA).2
    have eB := (Finset.mem_filter.mp hB).2
    ext
    · exact hfst
    · omega_safe
  · intro d hd
    rw [Finset.mem_range] at hd
    refine ⟨(d, k - d), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    omega_safe
  · intro ij hij
    have heq := (Finset.mem_filter.mp hij).2
    have h2 : ij.2 = k - ij.1 := by omega_safe
    rw [h2]

lemma seqTruncNorm_realCauchySeq_le (K : ℕ) (f g : ℕ → ℝ) :
    seqTruncNorm K (realCauchySeq f g) ≤ seqTruncNorm K f * seqTruncNorm K g := by
  unfold seqTruncNorm
  have hpt : ∀ k ∈ Finset.range K,
      |realCauchySeq f g k| ≤
        ∑ ij ∈ (Finset.range K ×ˢ Finset.range K).filter (fun ij => ij.1 + ij.2 = k),
          |f ij.1| * |g ij.2| := by
    intro k hk
    rw [← realCauchySeq_eq_filter_product K f g (Finset.mem_range.mp hk)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun ij _ => abs_mul _ _
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    intro ij hij
    rw [Finset.mem_biUnion] at hij
    rcases hij with ⟨_, _, hmem⟩
    exact (Finset.mem_filter.mp hmem).1
  · intro kA _ kB _ hne
    rw [Finset.disjoint_left]
    intro ij hA hB
    have eA := (Finset.mem_filter.mp hA).2
    have eB := (Finset.mem_filter.mp hB).2
    omega_safe

lemma seqTruncNorm_realCauchySeq_sub_le (K : ℕ) (f f' g g' : ℕ → ℝ) :
    seqTruncNorm K (fun k => realCauchySeq f g k - realCauchySeq f' g' k) ≤
      seqTruncNorm K (fun k => f k - f' k) * seqTruncNorm K g +
        seqTruncNorm K f' * seqTruncNorm K (fun k => g k - g' k) := by
  have hid : ∀ k, realCauchySeq f g k - realCauchySeq f' g' k =
      realCauchySeq (fun i => f i - f' i) g k +
        realCauchySeq f' (fun j => g j - g' j) k := by
    intro k
    unfold realCauchySeq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  simp_rw [hid]
  exact (seqTruncNorm_add_le K _ _).trans
    (add_le_add (seqTruncNorm_realCauchySeq_le K _ _) (seqTruncNorm_realCauchySeq_le K _ _))

lemma poly_mul_coeff_eq_realCauchySeq (P Q : Polynomial ℝ) (k : ℕ) :
    (P * Q).coeff k = realCauchySeq (fun i => P.coeff i) (fun j => Q.coeff j) k := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * Q.coeff j)]
  rfl

lemma cast_cauchySeq_div (f g : ℕ → ℤ) (SA SB : ℝ) (k : ℕ) :
    ((cauchySeq f g k : ℤ) : ℝ) / (SA * SB) =
      realCauchySeq (fun i => (f i : ℝ) / SA) (fun j => (g j : ℝ) / SB) k := by
  unfold cauchySeq realCauchySeq
  rw [Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Int.cast_mul]; ring

lemma cast_shiftSeq_div (s : ℕ) (f : ℕ → ℤ) (S : ℝ) (k : ℕ) :
    ((shiftSeq s f k : ℤ) : ℝ) / S = realShiftSeq s (fun i => (f i : ℝ) / S) k := by
  unfold shiftSeq realShiftSeq
  split_ifs
  · rfl
  · simp

lemma abs_intShrFloor_div_sub_le (sh : ℕ) (c : ℤ) (S : ℝ) (hS : 0 < S) :
    |((intShrFloor sh c : ℤ) : ℝ) / S - (c : ℝ) / (((2 ^ sh : ℕ) : ℝ) * S)| ≤ 1 / S := by
  obtain ⟨hlo, hhi⟩ := intShrFloor_bounds sh c
  have hlo_r : (0 : ℝ) ≤ (c : ℝ) - ((2 ^ sh : ℕ) : ℝ) * (intShrFloor sh c : ℝ) := by
    exact_mod_cast hlo
  have hhi_r : (c : ℝ) - ((2 ^ sh : ℕ) : ℝ) * (intShrFloor sh c : ℝ) ≤ ((2 ^ sh : ℕ) : ℝ) := by
    exact_mod_cast (le_of_lt hhi)
  have h2_pos : (0 : ℝ) < ((2 ^ sh : ℕ) : ℝ) := by positivity
  have heq : ((intShrFloor sh c : ℤ) : ℝ) / S - (c : ℝ) / (((2 ^ sh : ℕ) : ℝ) * S) =
      -(((c : ℝ) - ((2 ^ sh : ℕ) : ℝ) * (intShrFloor sh c : ℝ)) / (((2 ^ sh : ℕ) : ℝ) * S)) := by
    field_simp
    ring
  rw [heq, abs_neg, abs_of_nonneg (div_nonneg hlo_r (mul_pos h2_pos hS).le)]
  rw [div_le_div_iff₀ (mul_pos h2_pos hS) hS]
  linarith

lemma seqTruncNorm_intShrFloor_div_sub_le (K sh : ℕ) (f : ℕ → ℤ) (S : ℝ) (hS : 0 < S) :
    seqTruncNorm K (fun k => ((intShrFloor sh (f k) : ℤ) : ℝ) / S -
      (f k : ℝ) / (((2 ^ sh : ℕ) : ℝ) * S)) ≤ (K : ℝ) / S := by
  unfold seqTruncNorm
  have h1 : (K : ℝ) / S = ∑ _k ∈ Finset.range K, (1 / S) := by
    simp [div_eq_mul_inv]
  rw [h1]
  exact Finset.sum_le_sum fun k _ => abs_intShrFloor_div_sub_le sh (f k) S hS

/-! ### Steps 1–4: Hadamard, Quartic, and Row-Vector Truncated `ℓ¹` Error Bounds -/

lemma hadPoly_sum_truncNorm_le_one {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    seqTruncNorm 1472 (fun k => (hadEvenPoly nA nB).coeff k) +
      seqTruncNorm 1472 (fun k => (hadOddPoly nA nB).coeff k) ≤ 1 := by
  have hmul := sum_abs_innerInt_mul_le hA hB
  have hcoeffE : ∀ k < 1472, (hadEvenPoly nA nB).coeff k =
      ((innerEvenInt nA k * innerEvenInt nB k : ℤ) : ℝ) / (2 : ℝ) ^ 64 := by
    intro k hk
    unfold hadEvenPoly innerQuantEven innerEvenInt
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_monomial, ↓reduceIte, Int.cast_mul]; ring
    · intro i _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
  have hcoeffO : ∀ k < 1472, (hadOddPoly nA nB).coeff k =
      ((innerOddInt nA k * innerOddInt nB k : ℤ) : ℝ) / (2 : ℝ) ^ 64 := by
    intro k hk
    unfold hadOddPoly innerQuantOdd innerOddInt
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp only [Polynomial.coeff_monomial, ↓reduceIte, Int.cast_mul]; ring
    · intro i _ hne; simp [Polynomial.coeff_monomial, hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr hk) hmem
  unfold seqTruncNorm
  rw [← Finset.sum_add_distrib]
  have hsum_eq :
      (∑ k ∈ Finset.range 1472, (|(hadEvenPoly nA nB).coeff k| + |(hadOddPoly nA nB).coeff k|)) =
      ((∑ k ∈ Finset.range 1472,
        (|innerEvenInt nA k * innerEvenInt nB k| + |innerOddInt nA k * innerOddInt nB k|) : ℤ) : ℝ) /
        (2 : ℝ) ^ 64 := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt := Finset.mem_range.mp hk
    rw [hcoeffE k hk_lt, hcoeffO k hk_lt, abs_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64),
        Int.cast_add, Int.cast_abs, Int.cast_abs, add_div]
  rw [hsum_eq, div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)]
  have hcast :
      ((∑ k ∈ Finset.range 1472,
        (|innerEvenInt nA k * innerEvenInt nB k| + |innerOddInt nA k * innerOddInt nB k|) : ℤ) : ℝ) ≤
      (((2 ^ 64 : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hmul
  refine hcast.trans (le_of_eq ?_)
  norm_num

lemma hadIntSeq_err_and_norm {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    let SF : ℝ := (2 : ℝ) ^ 54
    seqTruncNorm 1472 (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF - (hadEvenPoly nA nB).coeff k) ≤
      1472 / SF ∧
    seqTruncNorm 1472 (fun k => (hadOddIntSeq nA nB k : ℝ) / SF - (hadOddPoly nA nB).coeff k) ≤
      1472 / SF ∧
    seqTruncNorm 1472 (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF) ≤ 1 + 1472 / SF ∧
    seqTruncNorm 1472 (fun k => (hadOddIntSeq nA nB k : ℝ) / SF) ≤ 1 + 1472 / SF := by
  intro SF
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  have hsum1 := hadPoly_sum_truncNorm_le_one hA hB
  have hnnE := seqTruncNorm_nonneg 1472 (fun k => (hadEvenPoly nA nB).coeff k)
  have hnnO := seqTruncNorm_nonneg 1472 (fun k => (hadOddPoly nA nB).coeff k)
  have herrE :
      seqTruncNorm 1472 (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF - (hadEvenPoly nA nB).coeff k) ≤
        1472 / SF := by
    have heq : seqTruncNorm 1472
        (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF - (hadEvenPoly nA nB).coeff k) =
      seqTruncNorm 1472
        (fun k => ((intShrFloor 10 (innerEvenInt nA k * innerEvenInt nB k) : ℤ) : ℝ) / SF -
          ((innerEvenInt nA k * innerEvenInt nB k : ℤ) : ℝ) / (((2 ^ 10 : ℕ) : ℝ) * SF)) := by
      unfold seqTruncNorm
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt := Finset.mem_range.mp hk
      unfold hadEvenIntSeq hadEvenPoly innerQuantEven innerEvenInt
      simp only [hk_lt, ↓reduceIte, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single k]
      · simp only [Polynomial.coeff_monomial, ↓reduceIte, Int.cast_mul]
        congr 1
        have h64 : ((2 ^ 10 : ℕ) : ℝ) * SF = (2 : ℝ) ^ 64 := by dsimp only [SF]; norm_num
        rw [h64]; ring
      · intro i _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro hm; exact absurd hk hm
    rw [heq]
    exact seqTruncNorm_intShrFloor_div_sub_le 1472 10 _ SF hSF
  have herrO :
      seqTruncNorm 1472 (fun k => (hadOddIntSeq nA nB k : ℝ) / SF - (hadOddPoly nA nB).coeff k) ≤
        1472 / SF := by
    have heq : seqTruncNorm 1472
        (fun k => (hadOddIntSeq nA nB k : ℝ) / SF - (hadOddPoly nA nB).coeff k) =
      seqTruncNorm 1472
        (fun k => ((intShrFloor 10 (innerOddInt nA k * innerOddInt nB k) : ℤ) : ℝ) / SF -
          ((innerOddInt nA k * innerOddInt nB k : ℤ) : ℝ) / (((2 ^ 10 : ℕ) : ℝ) * SF)) := by
      unfold seqTruncNorm
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt := Finset.mem_range.mp hk
      unfold hadOddIntSeq hadOddPoly innerQuantOdd innerOddInt
      simp only [hk_lt, ↓reduceIte, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single k]
      · simp only [Polynomial.coeff_monomial, ↓reduceIte, Int.cast_mul]
        congr 1
        have h64 : ((2 ^ 10 : ℕ) : ℝ) * SF = (2 : ℝ) ^ 64 := by dsimp only [SF]; norm_num
        rw [h64]; ring
      · intro i _ hne; simp [Polynomial.coeff_monomial, hne]
      · intro hm; exact absurd hk hm
    rw [heq]
    exact seqTruncNorm_intShrFloor_div_sub_le 1472 10 _ SF hSF
  have hnormE : seqTruncNorm 1472 (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF) ≤ 1 + 1472 / SF := by
    have htri : seqTruncNorm 1472 (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF) ≤
        seqTruncNorm 1472 (fun k => (hadEvenIntSeq nA nB k : ℝ) / SF - (hadEvenPoly nA nB).coeff k) +
          seqTruncNorm 1472 (fun k => (hadEvenPoly nA nB).coeff k) := by
      have hid : ∀ k, (hadEvenIntSeq nA nB k : ℝ) / SF =
          ((hadEvenIntSeq nA nB k : ℝ) / SF - (hadEvenPoly nA nB).coeff k) +
            (hadEvenPoly nA nB).coeff k := fun _ => by ring
      conv_lhs => simp_rw [hid]
      exact seqTruncNorm_add_le 1472 _ _
    linarith
  have hnormO : seqTruncNorm 1472 (fun k => (hadOddIntSeq nA nB k : ℝ) / SF) ≤ 1 + 1472 / SF := by
    have htri : seqTruncNorm 1472 (fun k => (hadOddIntSeq nA nB k : ℝ) / SF) ≤
        seqTruncNorm 1472 (fun k => (hadOddIntSeq nA nB k : ℝ) / SF - (hadOddPoly nA nB).coeff k) +
          seqTruncNorm 1472 (fun k => (hadOddPoly nA nB).coeff k) := by
      have hid : ∀ k, (hadOddIntSeq nA nB k : ℝ) / SF =
          ((hadOddIntSeq nA nB k : ℝ) / SF - (hadOddPoly nA nB).coeff k) +
            (hadOddPoly nA nB).coeff k := fun _ => by ring
      conv_lhs => simp_rw [hid]
      exact seqTruncNorm_add_le 1472 _ _
    linarith
  exact ⟨herrE, herrO, hnormE, hnormO⟩

lemma quarticExact_truncNorm_le_two {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    seqTruncNorm 1472 (fun k => (quarticEvenPoly nA nB).coeff k) ≤ 2 ∧
    seqTruncNorm 1472 (fun k => (quarticOddPoly nA nB).coeff k) ≤ 2 := by
  set A := hadEvenPoly nA nB
  set D := hadOddPoly nA nB
  set s := seqTruncNorm 1472 (fun k => A.coeff k)
  set t := seqTruncNorm 1472 (fun k => D.coeff k)
  have hs_nn : 0 ≤ s := seqTruncNorm_nonneg 1472 _
  have ht_nn : 0 ≤ t := seqTruncNorm_nonneg 1472 _
  have hst : s + t ≤ 1 := hadPoly_sum_truncNorm_le_one hA hB
  have hA2 : seqTruncNorm 1472 (fun k => (A ^ 2).coeff k) ≤ s ^ 2 := by
    simp_rw [sq, poly_mul_coeff_eq_realCauchySeq]
    exact seqTruncNorm_realCauchySeq_le 1472 _ _
  have hD2 : seqTruncNorm 1472 (fun k => (D ^ 2).coeff k) ≤ t ^ 2 := by
    simp_rw [sq, poly_mul_coeff_eq_realCauchySeq]
    exact seqTruncNorm_realCauchySeq_le 1472 _ _
  have hAD : seqTruncNorm 1472 (fun k => (A * D).coeff k) ≤ s * t := by
    simp_rw [poly_mul_coeff_eq_realCauchySeq]
    exact seqTruncNorm_realCauchySeq_le 1472 _ _
  have hXD2 : seqTruncNorm 1472 (fun k => (Polynomial.X * D ^ 2).coeff k) ≤ t ^ 2 := by
    have hsh : (fun k => (Polynomial.X * D ^ 2).coeff k) =
        realShiftSeq 1 (fun k => (D ^ 2).coeff k) := by
      ext k; rw [← pow_one Polynomial.X, coeff_X_pow_mul_shift]; rfl
    rw [hsh]
    exact (seqTruncNorm_realShiftSeq_one_le 1472 _).trans hD2
  have hsumAD : seqTruncNorm 1472 (fun k => (A ^ 2 + Polynomial.X * D ^ 2).coeff k) ≤
      s ^ 2 + t ^ 2 := by
    simp_rw [Polynomial.coeff_add]
    exact (seqTruncNorm_add_le 1472 _ _).trans (add_le_add hA2 hXD2)
  constructor
  · unfold quarticEvenPoly
    simp_rw [Polynomial.coeff_C_mul]
    rw [seqTruncNorm_const_mul]
    have hc : |if nB = nA then (4 : ℝ) else 8| ≤ 8 := by split_ifs <;> norm_num
    have hprod : seqTruncNorm 1472 (fun k => (A * D * (A ^ 2 + Polynomial.X * D ^ 2)).coeff k) ≤
        (s * t) * (s ^ 2 + t ^ 2) := by
      simp_rw [poly_mul_coeff_eq_realCauchySeq (A * D) (A ^ 2 + Polynomial.X * D ^ 2)]
      refine (seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_
      exact mul_le_mul hAD hsumAD (seqTruncNorm_nonneg _ _) (mul_nonneg hs_nn ht_nn)
    have halg : 8 * ((s * t) * (s ^ 2 + t ^ 2)) ≤ 2 := by
      have h4st : 4 * (s * t) ≤ (s + t) ^ 2 := by nlinarith [sq_nonneg (s - t)]
      have hst2 : s ^ 2 + t ^ 2 ≤ (s + t) ^ 2 := by nlinarith
      have h1 : (s + t) ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hs_nn ht_nn, add_nonneg (sq_nonneg s) (sq_nonneg t)]
    nlinarith [seqTruncNorm_nonneg 1472 (fun k => (A * D * (A ^ 2 + Polynomial.X * D ^ 2)).coeff k)]
  · unfold quarticOddPoly
    simp_rw [Polynomial.coeff_C_mul]
    rw [seqTruncNorm_const_mul]
    have hc : |if nB = nA then (1 : ℝ) else 2| ≤ 2 := by split_ifs <;> norm_num
    have hs2 : seqTruncNorm 1472 (fun k => ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2).coeff k) ≤
        (s ^ 2 + t ^ 2) ^ 2 := by
      simp_rw [sq (A ^ 2 + Polynomial.X * D ^ 2), poly_mul_coeff_eq_realCauchySeq]
      refine (seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_
      rw [sq]
      exact mul_le_mul hsumAD hsumAD (seqTruncNorm_nonneg _ _) (by positivity)
    have hp2 : seqTruncNorm 1472
        (fun k => (Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2).coeff k) ≤
        4 * (s ^ 2 * t ^ 2) := by
      have hrew : Polynomial.C (4 : ℝ) * Polynomial.X * A ^ 2 * D ^ 2 =
          Polynomial.C (4 : ℝ) * (A ^ 2 * (Polynomial.X * D ^ 2)) := by ring
      rw [hrew]
      simp_rw [Polynomial.coeff_C_mul, poly_mul_coeff_eq_realCauchySeq (A ^ 2) (Polynomial.X * D ^ 2)]
      rw [seqTruncNorm_const_mul, show |(4 : ℝ)| = 4 by norm_num]
      refine mul_le_mul_of_nonneg_left ((seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_) (by norm_num)
      exact mul_le_mul hA2 hXD2 (seqTruncNorm_nonneg _ _) (sq_nonneg s)
    have hcomb : seqTruncNorm 1472
        (fun k => (((A ^ 2 + Polynomial.X * D ^ 2) ^ 2 +
          Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2)).coeff k) ≤
        (s ^ 2 + t ^ 2) ^ 2 + 4 * (s ^ 2 * t ^ 2) := by
      simp_rw [Polynomial.coeff_add]
      exact (seqTruncNorm_add_le 1472 _ _).trans (add_le_add hs2 hp2)
    have halg : 2 * ((s ^ 2 + t ^ 2) ^ 2 + 4 * (s ^ 2 * t ^ 2)) ≤ 2 := by
      have hid : (s ^ 2 + t ^ 2) ^ 2 + 4 * (s ^ 2 * t ^ 2) ≤ (s + t) ^ 4 := by
        have : (s + t) ^ 4 - ((s ^ 2 + t ^ 2) ^ 2 + 4 * (s ^ 2 * t ^ 2)) =
            4 * s * t * (s ^ 2 + t ^ 2) := by ring
        nlinarith [mul_nonneg hs_nn ht_nn, add_nonneg (sq_nonneg s) (sq_nonneg t)]
      have h4 : (s + t) ^ 4 ≤ 1 := by
        have h2 : (s + t) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (s + t)]
      linarith
    nlinarith [seqTruncNorm_nonneg 1472
      (fun k => (((A ^ 2 + Polynomial.X * D ^ 2) ^ 2 +
        Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2)).coeff k)]

/-! ### Quartic, Row-Vector, Polynomial-Power, and Per-Mini-Band `ℓ¹` Error Bounds -/

lemma quarticIntSeq_err_le {nA nB : ℕ} (hA : nA < 633) (hB : nB < 633) :
    let SF : ℝ := (2 : ℝ) ^ 54
    seqTruncNorm 1472
      (fun k => (quarticEvenIntSeq nA nB k : ℝ) / SF - (quarticEvenPoly nA nB).coeff k) ≤
      120000 / SF ∧
    seqTruncNorm 1472
      (fun k => (quarticOddIntSeq nA nB k : ℝ) / SF - (quarticOddPoly nA nB).coeff k) ≤
      120000 / SF := by
  intro SF
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  have hSFSF : ((2 ^ 54 : ℕ) : ℝ) * SF = SF * SF := by dsimp only [SF]; norm_num
  obtain ⟨herrA, herrD, hnormAq, hnormDq⟩ := hadIntSeq_err_and_norm hA hB
  have hsumAD_ex := hadPoly_sum_truncNorm_le_one hA hB
  set A := hadEvenPoly nA nB
  set D := hadOddPoly nA nB
  have hnormA : seqTruncNorm 1472 (fun k => A.coeff k) ≤ 1 := by
    have := seqTruncNorm_nonneg 1472 (fun k => D.coeff k); linarith
  have hnormD : seqTruncNorm 1472 (fun k => D.coeff k) ≤ 1 := by
    have := seqTruncNorm_nonneg 1472 (fun k => A.coeff k); linarith
  set aS := hadEvenIntSeq nA nB
  set dS := hadOddIntSeq nA nB
  set aSq := fun k => intShrFloor 54 (cauchySeq aS aS k)
  set dSq := fun k => intShrFloor 54 (cauchySeq dS dS k)
  set adPr := fun k => intShrFloor 54 (cauchySeq aS dS k)
  -- Quadratic error helper: `intShrFloor 54 (cauchySeq x y) / SF` vs `(X * Y).coeff`:
  have hquad : ∀ (x y : ℕ → ℤ) (P Q : Polynomial ℝ),
      seqTruncNorm 1472 (fun k => (x k : ℝ) / SF - P.coeff k) ≤ 1472 / SF →
      seqTruncNorm 1472 (fun k => (y k : ℝ) / SF - Q.coeff k) ≤ 1472 / SF →
      seqTruncNorm 1472 (fun k => P.coeff k) ≤ 1 →
      seqTruncNorm 1472 (fun k => Q.coeff k) ≤ 1 →
      seqTruncNorm 1472 (fun k => (x k : ℝ) / SF) ≤ 1 + 1472 / SF →
      seqTruncNorm 1472 (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF -
        (P * Q).coeff k) ≤ 4500 / SF ∧
      seqTruncNorm 1472 (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF) ≤
        1 + 4500 / SF := by
    intro x y P Q hx hy hP hQ hxN
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 54 (cauchySeq x y) SF hSF
    simp_rw [hSFSF, cast_cauchySeq_div x y SF SF] at hfl
    have hbil : seqTruncNorm 1472
        (fun k => realCauchySeq (fun i => (x i : ℝ) / SF) (fun j => (y j : ℝ) / SF) k -
          (P * Q).coeff k) ≤
        (1472 / SF) * (1 + 1472 / SF) + 1 * (1472 / SF) := by
      simp_rw [poly_mul_coeff_eq_realCauchySeq P Q]
      have hb := seqTruncNorm_realCauchySeq_sub_le 1472
        (fun i => (x i : ℝ) / SF) (fun i => P.coeff i)
        (fun j => (y j : ℝ) / SF) (fun j => Q.coeff j)
      have hyN : seqTruncNorm 1472 (fun j => (y j : ℝ) / SF) ≤ 1 + 1472 / SF := by
        have htri : seqTruncNorm 1472 (fun j => (y j : ℝ) / SF) ≤
            seqTruncNorm 1472 (fun j => (y j : ℝ) / SF - Q.coeff j) +
              seqTruncNorm 1472 (fun j => Q.coeff j) := by
          have hid : ∀ j, (y j : ℝ) / SF = ((y j : ℝ) / SF - Q.coeff j) + Q.coeff j :=
            fun _ => by ring
          conv_lhs => simp_rw [hid]
          exact seqTruncNorm_add_le 1472 _ _
        linarith
      refine hb.trans (add_le_add ?_ ?_)
      · exact mul_le_mul hx hyN (seqTruncNorm_nonneg _ _) (by positivity)
      · exact mul_le_mul hP hy (seqTruncNorm_nonneg _ _) (by norm_num)
    have herr : seqTruncNorm 1472
        (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF - (P * Q).coeff k) ≤
        4500 / SF := by
      have ht := seqTruncNorm_tri 1472
        (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF)
        (realCauchySeq (fun i => (x i : ℝ) / SF) (fun j => (y j : ℝ) / SF))
        (fun k => (P * Q).coeff k)
      have hnum : 1472 / SF + ((1472 / SF) * (1 + 1472 / SF) + 1 * (1472 / SF)) ≤ 4500 / SF := by
        dsimp only [SF]; norm_num
      linarith
    have hPQ : seqTruncNorm 1472 (fun k => (P * Q).coeff k) ≤ 1 := by
      simp_rw [poly_mul_coeff_eq_realCauchySeq]
      refine (seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_
      nlinarith [seqTruncNorm_nonneg 1472 (fun k => P.coeff k),
        seqTruncNorm_nonneg 1472 (fun k => Q.coeff k)]
    have hnorm : seqTruncNorm 1472
        (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF) ≤ 1 + 4500 / SF := by
      have htri : seqTruncNorm 1472 (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF) ≤
          seqTruncNorm 1472 (fun k => ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF - (P * Q).coeff k) +
            seqTruncNorm 1472 (fun k => (P * Q).coeff k) := by
        have hid : ∀ k, ((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF =
            (((intShrFloor 54 (cauchySeq x y k) : ℤ) : ℝ) / SF - (P * Q).coeff k) +
              (P * Q).coeff k := fun _ => by ring
        conv_lhs => simp_rw [hid]
        exact seqTruncNorm_add_le 1472 _ _
      linarith
    exact ⟨herr, hnorm⟩
  obtain ⟨haSq_err, haSq_norm⟩ := hquad aS aS A A herrA herrA hnormA hnormA hnormAq
  obtain ⟨hdSq_err, hdSq_norm⟩ := hquad dS dS D D herrD herrD hnormD hnormD hnormDq
  obtain ⟨hadPr_err, hadPr_norm⟩ := hquad aS dS A D herrA herrD hnormA hnormD hnormAq
  rw [← sq A] at haSq_err; rw [← sq D] at hdSq_err
  -- Bound `sumAD = aSq + shiftSeq 1 dSq` vs `A^2 + X * D^2`:
  set sumAD := fun k => aSq k + shiftSeq 1 dSq k
  have hsh_err : seqTruncNorm 1472
      (fun k => ((shiftSeq 1 dSq k : ℤ) : ℝ) / SF - (Polynomial.X * D ^ 2).coeff k) ≤
      4500 / SF := by
    have hid : (fun k => ((shiftSeq 1 dSq k : ℤ) : ℝ) / SF - (Polynomial.X * D ^ 2).coeff k) =
        realShiftSeq 1 (fun k => (dSq k : ℝ) / SF - (D ^ 2).coeff k) := by
      ext k
      rw [cast_shiftSeq_div, ← pow_one Polynomial.X, coeff_X_pow_mul_shift]
      unfold realShiftSeq
      split_ifs <;> ring
    rw [hid]
    exact (seqTruncNorm_realShiftSeq_one_le 1472 _).trans hdSq_err
  have hsumAD_err : seqTruncNorm 1472
      (fun k => (sumAD k : ℝ) / SF - (A ^ 2 + Polynomial.X * D ^ 2).coeff k) ≤
      9000 / SF := by
    have hid : ∀ k, (sumAD k : ℝ) / SF - (A ^ 2 + Polynomial.X * D ^ 2).coeff k =
        ((aSq k : ℝ) / SF - (A ^ 2).coeff k) +
          (((shiftSeq 1 dSq k : ℤ) : ℝ) / SF - (Polynomial.X * D ^ 2).coeff k) := by
      intro k; dsimp only [sumAD]; rw [Int.cast_add, Polynomial.coeff_add]; ring
    simp_rw [hid]
    have h := (seqTruncNorm_add_le 1472 _ _).trans (add_le_add haSq_err hsh_err)
    linarith
  have hsumAD_ex_le : seqTruncNorm 1472 (fun k => (A ^ 2 + Polynomial.X * D ^ 2).coeff k) ≤ 1 := by
    set s := seqTruncNorm 1472 (fun k => A.coeff k)
    set t := seqTruncNorm 1472 (fun k => D.coeff k)
    have hA2 : seqTruncNorm 1472 (fun k => (A ^ 2).coeff k) ≤ s ^ 2 := by
      simp_rw [sq, poly_mul_coeff_eq_realCauchySeq]; exact seqTruncNorm_realCauchySeq_le 1472 _ _
    have hD2 : seqTruncNorm 1472 (fun k => (D ^ 2).coeff k) ≤ t ^ 2 := by
      simp_rw [sq, poly_mul_coeff_eq_realCauchySeq]; exact seqTruncNorm_realCauchySeq_le 1472 _ _
    have hXD2 : seqTruncNorm 1472 (fun k => (Polynomial.X * D ^ 2).coeff k) ≤ t ^ 2 := by
      have hsh : (fun k => (Polynomial.X * D ^ 2).coeff k) =
          realShiftSeq 1 (fun k => (D ^ 2).coeff k) := by
        ext k; rw [← pow_one Polynomial.X, coeff_X_pow_mul_shift]; rfl
      rw [hsh]; exact (seqTruncNorm_realShiftSeq_one_le 1472 _).trans hD2
    simp_rw [Polynomial.coeff_add]
    have hadd := (seqTruncNorm_add_le 1472 _ _).trans (add_le_add hA2 hXD2)
    have : s ^ 2 + t ^ 2 ≤ 1 := by
      nlinarith [seqTruncNorm_nonneg 1472 (fun k => A.coeff k),
        seqTruncNorm_nonneg 1472 (fun k => D.coeff k)]
    linarith
  have hsumAD_norm : seqTruncNorm 1472 (fun k => (sumAD k : ℝ) / SF) ≤ 1 + 9000 / SF := by
    have htri : seqTruncNorm 1472 (fun k => (sumAD k : ℝ) / SF) ≤
        seqTruncNorm 1472 (fun k => (sumAD k : ℝ) / SF - (A ^ 2 + Polynomial.X * D ^ 2).coeff k) +
          seqTruncNorm 1472 (fun k => (A ^ 2 + Polynomial.X * D ^ 2).coeff k) := by
      have hid : ∀ k, (sumAD k : ℝ) / SF =
          ((sumAD k : ℝ) / SF - (A ^ 2 + Polynomial.X * D ^ 2).coeff k) +
            (A ^ 2 + Polynomial.X * D ^ 2).coeff k := fun _ => by ring
      conv_lhs => simp_rw [hid]
      exact seqTruncNorm_add_le 1472 _ _
    linarith
  have hAD_ex_le : seqTruncNorm 1472 (fun k => (A * D).coeff k) ≤ 1 := by
    simp_rw [poly_mul_coeff_eq_realCauchySeq]
    refine (seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_
    nlinarith [seqTruncNorm_nonneg 1472 (fun k => A.coeff k),
      seqTruncNorm_nonneg 1472 (fun k => D.coeff k)]
  constructor
  · -- Even quartic `mEv`:
    unfold quarticEvenIntSeq quarticEvenPoly
    set wtZ : ℤ := if nB = nA then 4 else 8
    set wtR : ℝ := if nB = nA then 4 else 8
    have hwt_cast : (wtZ : ℝ) = wtR := by dsimp only [wtZ, wtR]; split_ifs <;> norm_num
    have hwt_abs : |wtR| ≤ 8 := by dsimp only [wtR]; split_ifs <;> norm_num
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 54
      (fun k => wtZ * cauchySeq adPr sumAD k) SF hSF
    have hpre_eq : ∀ k, ((wtZ * cauchySeq adPr sumAD k : ℤ) : ℝ) / (((2 ^ 54 : ℕ) : ℝ) * SF) -
        (Polynomial.C wtR * (A * D * (A ^ 2 + Polynomial.X * D ^ 2))).coeff k =
        wtR * (realCauchySeq (fun i => (adPr i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
          (A * D * (A ^ 2 + Polynomial.X * D ^ 2)).coeff k) := by
      intro k
      rw [hSFSF, Int.cast_mul, hwt_cast, mul_div_assoc, cast_cauchySeq_div adPr sumAD SF SF,
          Polynomial.coeff_C_mul, ← mul_sub]
    have hbil : seqTruncNorm 1472
        (fun k => realCauchySeq (fun i => (adPr i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
          (A * D * (A ^ 2 + Polynomial.X * D ^ 2)).coeff k) ≤
        (4500 / SF) * (1 + 9000 / SF) + 1 * (9000 / SF) := by
      simp_rw [poly_mul_coeff_eq_realCauchySeq (A * D) (A ^ 2 + Polynomial.X * D ^ 2)]
      refine (seqTruncNorm_realCauchySeq_sub_le 1472 _ _ _ _).trans (add_le_add ?_ ?_)
      · exact mul_le_mul hadPr_err hsumAD_norm (seqTruncNorm_nonneg _ _) (by positivity)
      · exact mul_le_mul hAD_ex_le hsumAD_err (seqTruncNorm_nonneg _ _) (by norm_num)
    have ht := seqTruncNorm_tri 1472
      (fun k => ((intShrFloor 54 (wtZ * cauchySeq adPr sumAD k) : ℤ) : ℝ) / SF)
      (fun k => ((wtZ * cauchySeq adPr sumAD k : ℤ) : ℝ) / (((2 ^ 54 : ℕ) : ℝ) * SF))
      (fun k => (Polynomial.C wtR * (A * D * (A ^ 2 + Polynomial.X * D ^ 2))).coeff k)
    simp_rw [hpre_eq] at ht
    rw [seqTruncNorm_const_mul] at ht
    have hnum : 1472 / SF + 8 * ((4500 / SF) * (1 + 9000 / SF) + 1 * (9000 / SF)) ≤ 120000 / SF := by
      dsimp only [SF]; norm_num
    nlinarith [seqTruncNorm_nonneg 1472
      (fun k => realCauchySeq (fun i => (adPr i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
        (A * D * (A ^ 2 + Polynomial.X * D ^ 2)).coeff k)]
  · -- Odd quartic `mOd`:
    unfold quarticOddIntSeq quarticOddPoly
    set wtZ : ℤ := if nB = nA then 1 else 2
    set wtR : ℝ := if nB = nA then 1 else 2
    have hwt_cast : (wtZ : ℝ) = wtR := by dsimp only [wtZ, wtR]; split_ifs <;> norm_num
    have hwt_abs : |wtR| ≤ 2 := by dsimp only [wtR]; split_ifs <;> norm_num
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 54
      (fun k => wtZ * (cauchySeq sumAD sumAD k + 4 * cauchySeq aSq (shiftSeq 1 dSq) k)) SF hSF
    have hsSq_bil : seqTruncNorm 1472
        (fun k => realCauchySeq (fun i => (sumAD i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
          ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2).coeff k) ≤
        (9000 / SF) * (1 + 9000 / SF) + 1 * (9000 / SF) := by
      simp_rw [sq (A ^ 2 + Polynomial.X * D ^ 2), poly_mul_coeff_eq_realCauchySeq]
      refine (seqTruncNorm_realCauchySeq_sub_le 1472 _ _ _ _).trans (add_le_add ?_ ?_)
      · exact mul_le_mul hsumAD_err hsumAD_norm (seqTruncNorm_nonneg _ _) (by positivity)
      · exact mul_le_mul hsumAD_ex_le hsumAD_err (seqTruncNorm_nonneg _ _) (by norm_num)
    have hA2_ex_le : seqTruncNorm 1472 (fun k => (A ^ 2).coeff k) ≤ 1 := by
      simp_rw [sq, poly_mul_coeff_eq_realCauchySeq]
      refine (seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_
      nlinarith [seqTruncNorm_nonneg 1472 (fun k => A.coeff k)]
    have hsh_norm : seqTruncNorm 1472 (fun k => ((shiftSeq 1 dSq k : ℤ) : ℝ) / SF) ≤ 1 + 4500 / SF := by
      simp_rw [cast_shiftSeq_div]
      exact (seqTruncNorm_realShiftSeq_one_le 1472 _).trans hdSq_norm
    have hpSq_bil : seqTruncNorm 1472
        (fun k => realCauchySeq (fun i => (aSq i : ℝ) / SF) (fun j => ((shiftSeq 1 dSq j : ℤ) : ℝ) / SF) k -
          (A ^ 2 * (Polynomial.X * D ^ 2)).coeff k) ≤
        (4500 / SF) * (1 + 4500 / SF) + 1 * (4500 / SF) := by
      simp_rw [poly_mul_coeff_eq_realCauchySeq (A ^ 2) (Polynomial.X * D ^ 2)]
      refine (seqTruncNorm_realCauchySeq_sub_le 1472 _ _ _ _).trans (add_le_add ?_ ?_)
      · exact mul_le_mul haSq_err hsh_norm (seqTruncNorm_nonneg _ _) (by positivity)
      · exact mul_le_mul hA2_ex_le hsh_err (seqTruncNorm_nonneg _ _) (by norm_num)
    have hpre_eq : ∀ k,
        ((wtZ * (cauchySeq sumAD sumAD k + 4 * cauchySeq aSq (shiftSeq 1 dSq) k) : ℤ) : ℝ) /
          (((2 ^ 54 : ℕ) : ℝ) * SF) -
        (Polynomial.C wtR *
          ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2 + Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2)).coeff k =
        wtR * ((realCauchySeq (fun i => (sumAD i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
            ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2).coeff k) +
          4 * (realCauchySeq (fun i => (aSq i : ℝ) / SF)
              (fun j => ((shiftSeq 1 dSq j : ℤ) : ℝ) / SF) k -
            (A ^ 2 * (Polynomial.X * D ^ 2)).coeff k)) := by
      intro k
      have hrew : Polynomial.C (4 : ℝ) * Polynomial.X * A ^ 2 * D ^ 2 =
          Polynomial.C (4 : ℝ) * (A ^ 2 * (Polynomial.X * D ^ 2)) := by ring
      rw [hrew, hSFSF, Int.cast_mul, Int.cast_add, Int.cast_mul, hwt_cast,
          Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul]
      have hc1 := cast_cauchySeq_div sumAD sumAD SF SF k
      have hc2 := cast_cauchySeq_div aSq (shiftSeq 1 dSq) SF SF k
      have hd1 : ((wtR * ((cauchySeq sumAD sumAD k : ℝ) + ((4 : ℤ) : ℝ) *
          (cauchySeq aSq (shiftSeq 1 dSq) k : ℝ))) / (SF * SF)) =
          wtR * ((cauchySeq sumAD sumAD k : ℝ) / (SF * SF) +
            4 * ((cauchySeq aSq (shiftSeq 1 dSq) k : ℝ) / (SF * SF))) := by push_cast; ring
      rw [hd1, hc1, hc2]; ring
    have ht := seqTruncNorm_tri 1472
      (fun k => ((intShrFloor 54 (wtZ * (cauchySeq sumAD sumAD k +
        4 * cauchySeq aSq (shiftSeq 1 dSq) k)) : ℤ) : ℝ) / SF)
      (fun k => ((wtZ * (cauchySeq sumAD sumAD k +
        4 * cauchySeq aSq (shiftSeq 1 dSq) k) : ℤ) : ℝ) / (((2 ^ 54 : ℕ) : ℝ) * SF))
      (fun k => (Polynomial.C wtR *
        ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2 + Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2)).coeff k)
    simp_rw [hpre_eq] at ht
    rw [seqTruncNorm_const_mul] at ht
    have hsum_in := (seqTruncNorm_add_le 1472
      (fun k => realCauchySeq (fun i => (sumAD i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
        ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2).coeff k)
      (fun k => 4 * (realCauchySeq (fun i => (aSq i : ℝ) / SF)
        (fun j => ((shiftSeq 1 dSq j : ℤ) : ℝ) / SF) k -
        (A ^ 2 * (Polynomial.X * D ^ 2)).coeff k)))
    rw [seqTruncNorm_const_mul, show |(4 : ℝ)| = 4 by norm_num] at hsum_in
    have hnum : 1472 / SF + 2 * (((9000 / SF) * (1 + 9000 / SF) + 1 * (9000 / SF)) +
        4 * ((4500 / SF) * (1 + 4500 / SF) + 1 * (4500 / SF))) ≤ 120000 / SF := by
      dsimp only [SF]; norm_num
    nlinarith [seqTruncNorm_nonneg 1472
      (fun k => (realCauchySeq (fun i => (sumAD i : ℝ) / SF) (fun j => (sumAD j : ℝ) / SF) k -
        ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2).coeff k) +
        4 * (realCauchySeq (fun i => (aSq i : ℝ) / SF)
          (fun j => ((shiftSeq 1 dSq j : ℤ) : ℝ) / SF) k -
          (A ^ 2 * (Polynomial.X * D ^ 2)).coeff k))]

lemma rowVecIntSeq_err_and_norm {nA q : ℕ} (hnA : nA < 633) (hq : q < 104) :
    let SF : ℝ := (2 : ℝ) ^ 54
    seqTruncNorm 1472 (fun k => (exactRowVecEven nA q).coeff k) ≤ 4 ∧
    seqTruncNorm 1472 (fun k => (exactRowVecOdd nA q).coeff k) ≤ 4 ∧
    seqTruncNorm 1472
      (fun k => (rowVecEvenIntSeq nA q k : ℝ) / SF - (exactRowVecEven nA q).coeff k) ≤
      250000 / SF ∧
    seqTruncNorm 1472
      (fun k => (rowVecOddIntSeq nA q k : ℝ) / SF - (exactRowVecOdd nA q).coeff k) ≤
      250000 / SF := by
  intro SF
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  have hVe_sub : (∑ nB ∈ Finset.Ico nA 633, |outerVeCoeff q nB|) ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
      (fun _ _ _ => abs_nonneg _)).trans (le_of_lt (sum_abs_outerVeCoeff_lt_two hq))
  have hVo_sub : (∑ nB ∈ Finset.Ico nA 633, |outerVoCoeff q nB|) ≤ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
      (fun _ _ _ => abs_nonneg _)).trans (le_of_lt (sum_abs_outerVoCoeff_lt_two hq))
  have hnormE : seqTruncNorm 1472 (fun k => (exactRowVecEven nA q).coeff k) ≤ 4 := by
    unfold exactRowVecEven
    simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
    simp_rw [seqTruncNorm_const_mul]
    have hpt : ∀ nB ∈ Finset.Ico nA 633,
        |outerVeCoeff q nB| * seqTruncNorm 1472 (fun k => (quarticEvenPoly nA nB).coeff k) ≤
        |outerVeCoeff q nB| * 2 := fun nB hnB =>
      mul_le_mul_of_nonneg_left
        (quarticExact_truncNorm_le_two hnA (Finset.mem_Ico.mp hnB).2).1 (abs_nonneg _)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]; linarith
  have hnormO : seqTruncNorm 1472 (fun k => (exactRowVecOdd nA q).coeff k) ≤ 4 := by
    unfold exactRowVecOdd
    simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
    simp_rw [seqTruncNorm_const_mul]
    have hpt : ∀ nB ∈ Finset.Ico nA 633,
        |outerVoCoeff q nB| * seqTruncNorm 1472 (fun k => (quarticOddPoly nA nB).coeff k) ≤
        |outerVoCoeff q nB| * 2 := fun nB hnB =>
      mul_le_mul_of_nonneg_left
        (quarticExact_truncNorm_le_two hnA (Finset.mem_Ico.mp hnB).2).2 (abs_nonneg _)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul]; linarith
  have herrE : seqTruncNorm 1472
      (fun k => (rowVecEvenIntSeq nA q k : ℝ) / SF - (exactRowVecEven nA q).coeff k) ≤
      250000 / SF := by
    unfold rowVecEvenIntSeq
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 32
      (fun k => ∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k) SF hSF
    have hpre : seqTruncNorm 1472
        (fun k => ((∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k : ℤ) : ℝ) /
            (((2 ^ 32 : ℕ) : ℝ) * SF) -
          (exactRowVecEven nA q).coeff k) ≤ 2 * (120000 / SF) := by
      have hid : ∀ k,
          ((∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k : ℤ) : ℝ) /
            (((2 ^ 32 : ℕ) : ℝ) * SF) - (exactRowVecEven nA q).coeff k =
          ∑ nB ∈ Finset.Ico nA 633,
            outerVeCoeff q nB *
              ((quarticEvenIntSeq nA nB k : ℝ) / SF - (quarticEvenPoly nA nB).coeff k) := by
        intro k
        unfold exactRowVecEven outerVeCoeff outerVeInt
        rw [Polynomial.finsetSum_coeff, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun nB _ => ?_
        rw [Polynomial.coeff_C_mul, Int.cast_mul]
        have : ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ 32 := by norm_num
        rw [this]; ring
      simp_rw [hid]
      refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
      simp_rw [seqTruncNorm_const_mul]
      have hpt : ∀ nB ∈ Finset.Ico nA 633,
          |outerVeCoeff q nB| * seqTruncNorm 1472
            (fun k => (quarticEvenIntSeq nA nB k : ℝ) / SF - (quarticEvenPoly nA nB).coeff k) ≤
          |outerVeCoeff q nB| * (120000 / SF) := fun nB hnB =>
        mul_le_mul_of_nonneg_left
          (quarticIntSeq_err_le hnA (Finset.mem_Ico.mp hnB).2).1 (abs_nonneg _)
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hVe_sub (by positivity)
    have ht := seqTruncNorm_tri 1472
      (fun k => ((intShrFloor 32
        (∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k) : ℤ) : ℝ) / SF)
      (fun k => ((∑ nB ∈ Finset.Ico nA 633, outerVeInt q nB * quarticEvenIntSeq nA nB k : ℤ) : ℝ) /
        (((2 ^ 32 : ℕ) : ℝ) * SF))
      (fun k => (exactRowVecEven nA q).coeff k)
    have hnum : 1472 / SF + 2 * (120000 / SF) ≤ 250000 / SF := by dsimp only [SF]; norm_num
    linarith
  have herrO : seqTruncNorm 1472
      (fun k => (rowVecOddIntSeq nA q k : ℝ) / SF - (exactRowVecOdd nA q).coeff k) ≤
      250000 / SF := by
    unfold rowVecOddIntSeq
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 32
      (fun k => ∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k) SF hSF
    have hpre : seqTruncNorm 1472
        (fun k => ((∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k : ℤ) : ℝ) /
            (((2 ^ 32 : ℕ) : ℝ) * SF) -
          (exactRowVecOdd nA q).coeff k) ≤ 2 * (120000 / SF) := by
      have hid : ∀ k,
          ((∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k : ℤ) : ℝ) /
            (((2 ^ 32 : ℕ) : ℝ) * SF) - (exactRowVecOdd nA q).coeff k =
          ∑ nB ∈ Finset.Ico nA 633,
            outerVoCoeff q nB *
              ((quarticOddIntSeq nA nB k : ℝ) / SF - (quarticOddPoly nA nB).coeff k) := by
        intro k
        unfold exactRowVecOdd outerVoCoeff outerVoInt
        rw [Polynomial.finsetSum_coeff, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun nB _ => ?_
        rw [Polynomial.coeff_C_mul, Int.cast_mul]
        have : ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ 32 := by norm_num
        rw [this]; ring
      simp_rw [hid]
      refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
      simp_rw [seqTruncNorm_const_mul]
      have hpt : ∀ nB ∈ Finset.Ico nA 633,
          |outerVoCoeff q nB| * seqTruncNorm 1472
            (fun k => (quarticOddIntSeq nA nB k : ℝ) / SF - (quarticOddPoly nA nB).coeff k) ≤
          |outerVoCoeff q nB| * (120000 / SF) := fun nB hnB =>
        mul_le_mul_of_nonneg_left
          (quarticIntSeq_err_le hnA (Finset.mem_Ico.mp hnB).2).2 (abs_nonneg _)
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hVo_sub (by positivity)
    have ht := seqTruncNorm_tri 1472
      (fun k => ((intShrFloor 32
        (∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k) : ℤ) : ℝ) / SF)
      (fun k => ((∑ nB ∈ Finset.Ico nA 633, outerVoInt q nB * quarticOddIntSeq nA nB k : ℤ) : ℝ) /
        (((2 ^ 32 : ℕ) : ℝ) * SF))
      (fun k => (exactRowVecOdd nA q).coeff k)
    have hnum : 1472 / SF + 2 * (120000 / SF) ≤ 250000 / SF := by dsimp only [SF]; norm_num
    linarith
  exact ⟨hnormE, hnormO, herrE, herrO⟩

/-- Row `ℓ¹` norms of the outer left factors `Ue` and `Uo`. -/
def outerRowNormEven (a : ℕ) : ℝ := ∑ q ∈ Finset.range 104, |outerUeCoeff a q|
def outerRowNormOdd  (a : ℕ) : ℝ := ∑ q ∈ Finset.range 104, |outerUoCoeff a q|

lemma outerRowNorm_nonneg (a : ℕ) :
    0 ≤ outerRowNormEven a ∧ 0 ≤ outerRowNormOdd a :=
  ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, Finset.sum_nonneg fun _ _ => abs_nonneg _⟩

lemma outerMat_err_and_sum_le (a : ℕ) :
    let SF : ℝ := (2 : ℝ) ^ 54
    (∀ nA, |(outerMatEvenInt a nA : ℝ) / SF - outerEvenMatrix a nA| ≤ 1 / SF) ∧
    (∀ nA, |(outerMatOddInt a nA : ℝ) / SF - outerOddMatrix a nA| ≤ 1 / SF) ∧
    (∑ nA ∈ Finset.range 633, |outerEvenMatrix a nA|) ≤ 2 * outerRowNormEven a ∧
    (∑ nA ∈ Finset.range 633, |outerOddMatrix a nA|) ≤ 2 * outerRowNormOdd a := by
  intro SF
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  refine ⟨fun nA => ?_, fun nA => ?_, ?_, ?_⟩
  · unfold outerMatEvenInt
    have heq : outerEvenMatrix a nA =
        ((∑ q ∈ Finset.range 104, outerUeInt a q * outerVeInt q nA : ℤ) : ℝ) /
          (((2 ^ 10 : ℕ) : ℝ) * SF) := by
      unfold outerEvenMatrix outerUeCoeff outerVeCoeff outerUeInt outerVeInt
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Int.cast_mul]
      have : ((2 ^ 10 : ℕ) : ℝ) * SF = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 32 := by dsimp only [SF]; norm_num
      rw [this]; ring
    rw [heq]
    exact abs_intShrFloor_div_sub_le 10 _ SF hSF
  · unfold outerMatOddInt
    have heq : outerOddMatrix a nA =
        ((∑ q ∈ Finset.range 104, outerUoInt a q * outerVoInt q nA : ℤ) : ℝ) /
          (((2 ^ 10 : ℕ) : ℝ) * SF) := by
      unfold outerOddMatrix outerUoCoeff outerVoCoeff outerUoInt outerVoInt
      rw [Int.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Int.cast_mul]
      have : ((2 ^ 10 : ℕ) : ℝ) * SF = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 32 := by dsimp only [SF]; norm_num
      rw [this]; ring
    rw [heq]
    exact abs_intShrFloor_div_sub_le 10 _ SF hSF
  · calc (∑ nA ∈ Finset.range 633, |outerEvenMatrix a nA|)
        ≤ ∑ nA ∈ Finset.range 633, ∑ q ∈ Finset.range 104, |outerUeCoeff a q| * |outerVeCoeff q nA| :=
          Finset.sum_le_sum fun nA _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun q _ => abs_mul _ _))
      _ = ∑ q ∈ Finset.range 104, |outerUeCoeff a q| * (∑ nA ∈ Finset.range 633, |outerVeCoeff q nA|) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ q ∈ Finset.range 104, |outerUeCoeff a q| * 2 :=
          Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
            (le_of_lt (sum_abs_outerVeCoeff_lt_two (Finset.mem_range.mp hq))) (abs_nonneg _)
      _ = 2 * outerRowNormEven a := by unfold outerRowNormEven; rw [← Finset.sum_mul]; ring
  · calc (∑ nA ∈ Finset.range 633, |outerOddMatrix a nA|)
        ≤ ∑ nA ∈ Finset.range 633, ∑ q ∈ Finset.range 104, |outerUoCoeff a q| * |outerVoCoeff q nA| :=
          Finset.sum_le_sum fun nA _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (le_of_eq (Finset.sum_congr rfl fun q _ => abs_mul _ _))
      _ = ∑ q ∈ Finset.range 104, |outerUoCoeff a q| * (∑ nA ∈ Finset.range 633, |outerVoCoeff q nA|) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ q ∈ Finset.range 104, |outerUoCoeff a q| * 2 :=
          Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
            (le_of_lt (sum_abs_outerVoCoeff_lt_two (Finset.mem_range.mp hq))) (abs_nonneg _)
      _ = 2 * outerRowNormOdd a := by unfold outerRowNormOdd; rw [← Finset.sum_mul]; ring

lemma rowDotIntSeq_err_and_norm {a nA : ℕ} (hnA : nA < 633) :
    let SF : ℝ := (2 : ℝ) ^ 54
    let PEv := ∑ q ∈ Finset.range 104, Polynomial.C (outerUeCoeff a q) * exactRowVecEven nA q
    let POd := ∑ q ∈ Finset.range 104, Polynomial.C (outerUoCoeff a q) * exactRowVecOdd nA q
    seqTruncNorm 1472 (fun k => PEv.coeff k) ≤ 4 * outerRowNormEven a ∧
    seqTruncNorm 1472 (fun k => POd.coeff k) ≤ 4 * outerRowNormOdd a ∧
    seqTruncNorm 1472 (fun k => (rowDotEvenIntSeq a nA k : ℝ) / SF - PEv.coeff k) ≤
      (250000 * outerRowNormEven a + 1472) / SF ∧
    seqTruncNorm 1472 (fun k => (rowDotOddIntSeq a nA k : ℝ) / SF - POd.coeff k) ≤
      (250000 * outerRowNormOdd a + 1472) / SF := by
  intro SF PEv POd
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  have hnE : seqTruncNorm 1472 (fun k => PEv.coeff k) ≤ 4 * outerRowNormEven a := by
    dsimp only [PEv]; simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
    simp_rw [seqTruncNorm_const_mul]
    have hpt : ∀ q ∈ Finset.range 104,
        |outerUeCoeff a q| * seqTruncNorm 1472 (fun k => (exactRowVecEven nA q).coeff k) ≤
        |outerUeCoeff a q| * 4 := fun q hq =>
      mul_le_mul_of_nonneg_left
        (rowVecIntSeq_err_and_norm hnA (Finset.mem_range.mp hq)).1 (abs_nonneg _)
    refine (Finset.sum_le_sum hpt).trans ?_
    unfold outerRowNormEven; rw [← Finset.sum_mul]; linarith
  have hnO : seqTruncNorm 1472 (fun k => POd.coeff k) ≤ 4 * outerRowNormOdd a := by
    dsimp only [POd]; simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
    simp_rw [seqTruncNorm_const_mul]
    have hpt : ∀ q ∈ Finset.range 104,
        |outerUoCoeff a q| * seqTruncNorm 1472 (fun k => (exactRowVecOdd nA q).coeff k) ≤
        |outerUoCoeff a q| * 4 := fun q hq =>
      mul_le_mul_of_nonneg_left
        (rowVecIntSeq_err_and_norm hnA (Finset.mem_range.mp hq)).2.1 (abs_nonneg _)
    refine (Finset.sum_le_sum hpt).trans ?_
    unfold outerRowNormOdd; rw [← Finset.sum_mul]; linarith
  have heE : seqTruncNorm 1472 (fun k => (rowDotEvenIntSeq a nA k : ℝ) / SF - PEv.coeff k) ≤
      (250000 * outerRowNormEven a + 1472) / SF := by
    unfold rowDotEvenIntSeq
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 32
      (fun k => ∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k) SF hSF
    have hpre : seqTruncNorm 1472
        (fun k => ((∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k : ℤ) : ℝ) /
          (((2 ^ 32 : ℕ) : ℝ) * SF) - PEv.coeff k) ≤
        outerRowNormEven a * (250000 / SF) := by
      have hid : ∀ k,
          ((∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k : ℤ) : ℝ) /
            (((2 ^ 32 : ℕ) : ℝ) * SF) - PEv.coeff k =
          ∑ q ∈ Finset.range 104,
            outerUeCoeff a q * ((rowVecEvenIntSeq nA q k : ℝ) / SF - (exactRowVecEven nA q).coeff k) := by
        intro k
        dsimp only [PEv]; unfold outerUeCoeff outerUeInt
        rw [Polynomial.finsetSum_coeff, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Polynomial.coeff_C_mul, Int.cast_mul]
        have : ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ 32 := by norm_num
        rw [this]; ring
      simp_rw [hid]
      refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
      simp_rw [seqTruncNorm_const_mul]
      have hpt : ∀ q ∈ Finset.range 104,
          |outerUeCoeff a q| * seqTruncNorm 1472
            (fun k => (rowVecEvenIntSeq nA q k : ℝ) / SF - (exactRowVecEven nA q).coeff k) ≤
          |outerUeCoeff a q| * (250000 / SF) := fun q hq =>
        mul_le_mul_of_nonneg_left
          (rowVecIntSeq_err_and_norm hnA (Finset.mem_range.mp hq)).2.2.1 (abs_nonneg _)
      refine (Finset.sum_le_sum hpt).trans ?_
      unfold outerRowNormEven; rw [← Finset.sum_mul]
    have ht := seqTruncNorm_tri 1472
      (fun k => ((intShrFloor 32
        (∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k) : ℤ) : ℝ) / SF)
      (fun k => ((∑ q ∈ Finset.range 104, outerUeInt a q * rowVecEvenIntSeq nA q k : ℤ) : ℝ) /
        (((2 ^ 32 : ℕ) : ℝ) * SF))
      (fun k => PEv.coeff k)
    have halg : 1472 / SF + outerRowNormEven a * (250000 / SF) =
        (250000 * outerRowNormEven a + 1472) / SF := by ring
    linarith
  have heO : seqTruncNorm 1472 (fun k => (rowDotOddIntSeq a nA k : ℝ) / SF - POd.coeff k) ≤
      (250000 * outerRowNormOdd a + 1472) / SF := by
    unfold rowDotOddIntSeq
    have hfl := seqTruncNorm_intShrFloor_div_sub_le 1472 32
      (fun k => ∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k) SF hSF
    have hpre : seqTruncNorm 1472
        (fun k => ((∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k : ℤ) : ℝ) /
          (((2 ^ 32 : ℕ) : ℝ) * SF) - POd.coeff k) ≤
        outerRowNormOdd a * (250000 / SF) := by
      have hid : ∀ k,
          ((∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k : ℤ) : ℝ) /
            (((2 ^ 32 : ℕ) : ℝ) * SF) - POd.coeff k =
          ∑ q ∈ Finset.range 104,
            outerUoCoeff a q * ((rowVecOddIntSeq nA q k : ℝ) / SF - (exactRowVecOdd nA q).coeff k) := by
        intro k
        dsimp only [POd]; unfold outerUoCoeff outerUoInt
        rw [Polynomial.finsetSum_coeff, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Polynomial.coeff_C_mul, Int.cast_mul]
        have : ((2 ^ 32 : ℕ) : ℝ) = (2 : ℝ) ^ 32 := by norm_num
        rw [this]; ring
      simp_rw [hid]
      refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
      simp_rw [seqTruncNorm_const_mul]
      have hpt : ∀ q ∈ Finset.range 104,
          |outerUoCoeff a q| * seqTruncNorm 1472
            (fun k => (rowVecOddIntSeq nA q k : ℝ) / SF - (exactRowVecOdd nA q).coeff k) ≤
          |outerUoCoeff a q| * (250000 / SF) := fun q hq =>
        mul_le_mul_of_nonneg_left
          (rowVecIntSeq_err_and_norm hnA (Finset.mem_range.mp hq)).2.2.2 (abs_nonneg _)
      refine (Finset.sum_le_sum hpt).trans ?_
      unfold outerRowNormOdd; rw [← Finset.sum_mul]
    have ht := seqTruncNorm_tri 1472
      (fun k => ((intShrFloor 32
        (∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k) : ℤ) : ℝ) / SF)
      (fun k => ((∑ q ∈ Finset.range 104, outerUoInt a q * rowVecOddIntSeq nA q k : ℤ) : ℝ) /
        (((2 ^ 32 : ℕ) : ℝ) * SF))
      (fun k => POd.coeff k)
    have halg : 1472 / SF + outerRowNormOdd a * (250000 / SF) =
        (250000 * outerRowNormOdd a + 1472) / SF := by ring
    linarith
  exact ⟨hnE, hnO, heE, heO⟩

/-! ### Step 8: Polynomial Power Approximation (`quantPengPowSeq` vs `pengCompressedPoly ^ j`) -/

lemma pengQuantSeq_numer_bound :
    ∀ d : Fin 41,
      2 * |pengQuantSeq d.1 * (pengPolyDenomNat : ℤ) -
        pengPolyNumer d * ((2 ^ 54 : ℕ) : ℤ)| ≤ (pengPolyDenomNat : ℤ) := by
  decide +kernel

lemma pengQuantSeq_err_le :
    seqTruncNorm 1472
      (fun k => (pengQuantSeq k : ℝ) / (2 : ℝ) ^ 54 - pengCompressedPoly.coeff k) ≤
      21 / (2 : ℝ) ^ 54 := by
  unfold seqTruncNorm
  have hsplit : Finset.range 1472 = Finset.range 41 ∪ Finset.Ico 41 1472 := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega_safe
  rw [hsplit, Finset.sum_union (by
    rw [Finset.disjoint_left]; intro k h1 h2
    rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega_safe)]
  have htail : ∑ k ∈ Finset.Ico 41 1472,
      |(pengQuantSeq k : ℝ) / (2 : ℝ) ^ 54 - pengCompressedPoly.coeff k| = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hge : 41 ≤ k := (Finset.mem_Ico.mp hk).1
    have hnot : ¬ (k < 41) := by omega_safe
    rw [pengQuantSeq_eq_zero_of_ge hge, pengCompressedPoly_coeff, dif_neg hnot]
    simp
  rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
  have hden_pos : (0 : ℝ) < pengPolyDenom := pengPolyDenom_pos
  have hpt : ∀ d : Fin 41,
      |(pengQuantSeq d.1 : ℝ) / (2 : ℝ) ^ 54 - pengCompressedPoly.coeff d.1| ≤
        (1 / 2 : ℝ) / (2 : ℝ) ^ 54 := by
    intro d
    rw [pengCompressedPoly_coeff, dif_pos d.2]
    unfold pengPolyCoeff pengPolyDenom
    have hnum_z := pengQuantSeq_numer_bound d
    have hnum_r :
        (2 : ℝ) * |(pengQuantSeq d.1 : ℝ) * (pengPolyDenomNat : ℝ) -
          (pengPolyNumer d : ℝ) * (2 : ℝ) ^ 54| ≤ (pengPolyDenomNat : ℝ) := by
      have hc : ((2 * |pengQuantSeq d.1 * (pengPolyDenomNat : ℤ) -
          pengPolyNumer d * ((2 ^ 54 : ℕ) : ℤ)| : ℤ) : ℝ) ≤ ((pengPolyDenomNat : ℤ) : ℝ) := by
        exact_mod_cast hnum_z
      have h54 : (((2 ^ 54 : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ 54 := by norm_num
      push_cast at hc
      rwa [h54] at hc
    have hfrac : (pengQuantSeq d.1 : ℝ) / (2 : ℝ) ^ 54 -
        (pengPolyNumer d : ℝ) / (pengPolyDenomNat : ℝ) =
        ((pengQuantSeq d.1 : ℝ) * (pengPolyDenomNat : ℝ) -
          (pengPolyNumer d : ℝ) * (2 : ℝ) ^ 54) /
          ((2 : ℝ) ^ 54 * (pengPolyDenomNat : ℝ)) := by
      have hd_ne : (pengPolyDenomNat : ℝ) ≠ 0 := ne_of_gt hden_pos
      field_simp
    rw [hfrac, abs_div, abs_of_pos (mul_pos (by positivity) hden_pos),
        div_le_div_iff₀ (mul_pos (by positivity) hden_pos) (by positivity)]
    linarith
  refine (Finset.sum_le_sum fun d _ => hpt d).trans ?_
  simp; norm_num

lemma seqTruncNorm_pengCompressedPoly_pow_le_one :
    ∀ j : ℕ, seqTruncNorm 1472 (fun k => (pengCompressedPoly ^ j).coeff k) ≤ 1
  | 0 => by
      unfold seqTruncNorm
      rw [pow_zero, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; rw [Polynomial.coeff_one]; simp [hk0]
      · intro h; simp at h
  | j + 1 => by
      rw [pow_succ]
      simp_rw [poly_mul_coeff_eq_realCauchySeq]
      refine (seqTruncNorm_realCauchySeq_le 1472 _ _).trans ?_
      have h1 := seqTruncNorm_pengCompressedPoly_pow_le_one j
      have h2 := sum_abs_pengCompressedPoly_coeff_le_one 1472
      change seqTruncNorm 1472 (fun k => pengCompressedPoly.coeff k) ≤ 1 at h2
      nlinarith [seqTruncNorm_nonneg 1472 (fun k => (pengCompressedPoly ^ j).coeff k),
        seqTruncNorm_nonneg 1472 (fun k => pengCompressedPoly.coeff k)]

lemma quantPengPowSeq_norm_le {j : ℕ} (hj : j ≤ 2944) :
    seqTruncNorm 1472 (fun k => (quantPengPowSeq j k : ℝ) / (2 : ℝ) ^ 54) ≤ 1001 / 1000 := by
  have hz := sum_abs_quantPengPowSeq_le j
  have heq : seqTruncNorm 1472 (fun k => (quantPengPowSeq j k : ℝ) / (2 : ℝ) ^ 54) =
      ((∑ k ∈ Finset.range 1472, |quantPengPowSeq j k| : ℤ) : ℝ) / (2 : ℝ) ^ 54 := by
    unfold seqTruncNorm
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 54), Int.cast_abs]
  rw [heq, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 54)]
  have hcast : ((∑ k ∈ Finset.range 1472, |quantPengPowSeq j k| : ℤ) : ℝ) ≤
      ((((2 ^ 54 : ℕ) : ℤ) + 736 * (j : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast hz
  have hj_r : (j : ℝ) ≤ 2944 := by exact_mod_cast hj
  push_cast at hcast
  linarith [show ((2 ^ 54 : ℕ) : ℝ) + 736 * 2944 ≤ (1001 / 1000 : ℝ) * (2 : ℝ) ^ 54 by norm_num]

lemma quantPengPowSeq_err_le :
    ∀ j : ℕ, j ≤ 2944 →
      seqTruncNorm 1472
        (fun k => (quantPengPowSeq j k : ℝ) / (2 : ℝ) ^ 54 - (pengCompressedPoly ^ j).coeff k) ≤
      (758 * (j : ℝ)) / (2 : ℝ) ^ 54
  | 0, _ => by
      unfold seqTruncNorm
      have hz : ∑ k ∈ Finset.range 1472,
          |(quantPengPowSeq 0 k : ℝ) / (2 : ℝ) ^ 54 - (pengCompressedPoly ^ 0).coeff k| = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [pow_zero]
        by_cases hk0 : k = 0
        · subst hk0; simp [quantPengPowSeq]; norm_num
        · simp [quantPengPowSeq, hk0, Polynomial.coeff_one]
      rw [hz]; simp
  | j + 1, hj1 => by
      set SF : ℝ := (2 : ℝ) ^ 54
      have hSF : 0 < SF := by dsimp only [SF]; positivity
      have ih := quantPengPowSeq_err_le j (by omega_safe)
      have hnorm_j := quantPengPowSeq_norm_le (j := j) (by omega_safe)
      -- Rounding step error (`≤ 736 / SF` across `1472` limbs):
      have hrnd : seqTruncNorm 1472
          (fun k => (quantPengPowSeq (j + 1) k : ℝ) / SF -
            realCauchySeq (fun i => (quantPengPowSeq j i : ℝ) / SF)
              (fun m => (pengQuantSeq m : ℝ) / SF) k) ≤ 736 / SF := by
        unfold seqTruncNorm
        have hpt : ∀ k ∈ Finset.range 1472,
            |(quantPengPowSeq (j + 1) k : ℝ) / SF -
              realCauchySeq (fun i => (quantPengPowSeq j i : ℝ) / SF)
                (fun m => (pengQuantSeq m : ℝ) / SF) k| ≤ (1 / 2 : ℝ) / SF := by
          intro k _
          unfold quantPengPowSeq
          rw [← cast_cauchySeq_div (quantPengPowSeq j) pengQuantSeq SF SF k]
          set C : ℤ := cauchySeq (quantPengPowSeq j) pengQuantSeq k
          have hr_z := intShrFloor_round_abs_sub_le 54 (by decide) C
          have hr_r : |SF * ((intShrFloor 54 (C + ((2 ^ 53 : ℕ) : ℤ)) : ℤ) : ℝ) - (C : ℝ)| ≤
              (2 : ℝ) ^ 53 := by
            have hc : ((|((2 ^ 54 : ℕ) : ℤ) * intShrFloor 54 (C + ((2 ^ 53 : ℕ) : ℤ)) - C| : ℤ) : ℝ) ≤
                (((2 ^ 53 : ℕ) : ℤ) : ℝ) := by exact_mod_cast hr_z
            have h54 : (((2 ^ 54 : ℕ) : ℤ) : ℝ) = SF := by dsimp only [SF]; norm_num
            have h53 : (((2 ^ 53 : ℕ) : ℤ) : ℝ) = (2 : ℝ) ^ 53 := by norm_num
            push_cast at hc
            rwa [h54, h53] at hc
          have hfrac : ((intShrFloor 54 (C + ((2 ^ 53 : ℕ) : ℤ)) : ℤ) : ℝ) / SF -
              (C : ℝ) / (SF * SF) =
              (SF * ((intShrFloor 54 (C + ((2 ^ 53 : ℕ) : ℤ)) : ℤ) : ℝ) - (C : ℝ)) /
                (SF * SF) := by field_simp
          rw [hfrac, abs_div, abs_of_pos (mul_pos hSF hSF),
              div_le_div_iff₀ (mul_pos hSF hSF) hSF]
          dsimp only [SF] at hr_r ⊢; linarith
        refine (Finset.sum_le_sum hpt).trans ?_
        simp; dsimp only [SF]; norm_num
      -- Bilinear convolution perturbation:
      have hbil : seqTruncNorm 1472
          (fun k => realCauchySeq (fun i => (quantPengPowSeq j i : ℝ) / SF)
              (fun m => (pengQuantSeq m : ℝ) / SF) k -
            (pengCompressedPoly ^ (j + 1)).coeff k) ≤
          (758 * (j : ℝ)) / SF + (1001 / 1000) * (21 / SF) := by
        have hpow_rw : ∀ k, (pengCompressedPoly ^ (j + 1)).coeff k =
            realCauchySeq (fun i => (pengCompressedPoly ^ j).coeff i)
              (fun m => pengCompressedPoly.coeff m) k := by
          intro k; rw [pow_succ, poly_mul_coeff_eq_realCauchySeq]
        simp_rw [hpow_rw]
        have hb := seqTruncNorm_realCauchySeq_sub_le 1472
          (fun i => (quantPengPowSeq j i : ℝ) / SF)
          (fun i => (pengCompressedPoly ^ j).coeff i)
          (fun m => (pengQuantSeq m : ℝ) / SF)
          (fun m => pengCompressedPoly.coeff m)
        have hQ1 : seqTruncNorm 1472 (fun m => pengCompressedPoly.coeff m) ≤ 1 :=
          sum_abs_pengCompressedPoly_coeff_le_one 1472
        have hQ_quant : seqTruncNorm 1472 (fun m => (pengQuantSeq m : ℝ) / SF) ≤ 1 := by
          have hz := sum_abs_pengQuantSeq_le 1472
          unfold seqTruncNorm
          have heq : (∑ m ∈ Finset.range 1472, |(pengQuantSeq m : ℝ) / SF|) =
              ((∑ m ∈ Finset.range 1472, |pengQuantSeq m| : ℤ) : ℝ) / SF := by
            rw [Int.cast_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun m _ => by
              rw [abs_div, abs_of_pos hSF, Int.cast_abs]
          rw [heq, div_le_one hSF]
          have hc : ((∑ m ∈ Finset.range 1472, |pengQuantSeq m| : ℤ) : ℝ) ≤
              (((2 ^ 54 : ℕ) : ℤ) : ℝ) := by exact_mod_cast hz
          refine hc.trans (le_of_eq ?_); dsimp only [SF]; norm_num
        -- Wait: note `seqTruncNorm_realCauchySeq_sub_le` puts `seqTruncNorm g` (`pengQuantSeq / SF <= 1`)
        -- on the first term and `seqTruncNorm f'` (`Q^j <= 1`) on the second term!
        have hQj : seqTruncNorm 1472 (fun i => (pengCompressedPoly ^ j).coeff i) ≤ 1 :=
          seqTruncNorm_pengCompressedPoly_pow_le_one j
        have h1 : seqTruncNorm 1472
            (fun i => (quantPengPowSeq j i : ℝ) / SF - (pengCompressedPoly ^ j).coeff i) *
            seqTruncNorm 1472 (fun m => (pengQuantSeq m : ℝ) / SF) ≤ (758 * (j : ℝ)) / SF * 1 :=
          mul_le_mul ih hQ_quant (seqTruncNorm_nonneg _ _) (by positivity)
        have h2 : seqTruncNorm 1472 (fun i => (pengCompressedPoly ^ j).coeff i) *
            seqTruncNorm 1472 (fun m => (pengQuantSeq m : ℝ) / SF - pengCompressedPoly.coeff m) ≤
            1 * (21 / SF) :=
          mul_le_mul hQj pengQuantSeq_err_le (seqTruncNorm_nonneg _ _) (by norm_num)
        linarith
      have ht := seqTruncNorm_tri 1472
        (fun k => (quantPengPowSeq (j + 1) k : ℝ) / SF)
        (realCauchySeq (fun i => (quantPengPowSeq j i : ℝ) / SF)
          (fun m => (pengQuantSeq m : ℝ) / SF))
        (fun k => (pengCompressedPoly ^ (j + 1)).coeff k)
      push_cast
      have hstep_num : 736 / SF + ((758 * (j : ℝ)) / SF + (1001 / 1000) * (21 / SF)) ≤
          (758 * ((j : ℝ) + 1)) / SF := by
        dsimp only [SF]; linarith
      linarith

/-! ### Certified Weighted `L(a)²` Totals for `Ue` and `Uo` -/

def sumWeightedOuterRowsAcc : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ × ℕ
  | [], _, sL, sL2, sEvW, sOdW => (sL, sL2, sEvW, sOdW)
  | r :: rs, a, sL, sL2, sEvW, sOdW =>
      withStrictNat (sumAbs36Tree 7 104 r) fun l =>
      withStrictNat (l * l) fun l2 =>
      withStrictNat (sL + l) fun sL' =>
      withStrictNat (sL2 + l2) fun sL2' =>
      withStrictNat (sEvW + (2 * a) * l2) fun sEvW' =>
      withStrictNat (sOdW + (2 * a + 1) * l2) fun sOdW' =>
      sumWeightedOuterRowsAcc rs (a + 1) sL' sL2' sEvW' sOdW'

lemma sumWeightedOuterRowsAcc_eq :
    ∀ (rs : List ℕ) (a0 sL sL2 sEvW sOdW : ℕ),
      let rowAbs (i : ℕ) := ∑ q ∈ Finset.range 104, (packed36Coeff (rs.getD i 0) q).natAbs
      sumWeightedOuterRowsAcc rs a0 sL sL2 sEvW sOdW =
        (sL + ∑ i ∈ Finset.range rs.length, rowAbs i,
         sL2 + ∑ i ∈ Finset.range rs.length, rowAbs i ^ 2,
         sEvW + ∑ i ∈ Finset.range rs.length, (2 * (a0 + i)) * rowAbs i ^ 2,
         sOdW + ∑ i ∈ Finset.range rs.length, (2 * (a0 + i) + 1) * rowAbs i ^ 2)
  | [], _, sL, sL2, sEvW, sOdW => by simp [sumWeightedOuterRowsAcc]
  | r :: rs, a0, sL, sL2, sEvW, sOdW => by
      simp only [sumWeightedOuterRowsAcc, withStrictNat_eq, List.length_cons]
      rw [sumWeightedOuterRowsAcc_eq rs (a0 + 1), sumAbs36Tree_eq 7 104 r (by decide)]
      simp only [Finset.sum_range_succ', List.getD_cons_zero, List.getD_cons_succ,
        Nat.add_zero, sq]
      ext <;> simp only [← Nat.add_assoc]
      · omega_safe
      · omega_safe
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have : a0 + 1 + i = a0 + (i + 1) := by omega_safe
        rw [this]
      · congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have : a0 + 1 + i = a0 + (i + 1) := by omega_safe
        rw [this]

def checkOuterWeightedNorms : Bool :=
  let (eL, eL2, eEvW, _) := sumWeightedOuterRowsAcc uePackedRows36 0 0 0 0 0
  let (oL, oL2, _, oOdW) := sumWeightedOuterRowsAcc uoPackedRows36 0 0 0 0 0
  decide (eL ≤ 180 * (1 <<< 32)) &&
  decide (eL2 ≤ 30 * (1 <<< 64)) &&
  decide (eEvW ≤ 14000 * (1 <<< 64)) &&
  decide (oL ≤ 180 * (1 <<< 32)) &&
  decide (oL2 ≤ 30 * (1 <<< 64)) &&
  decide (oOdW ≤ 14000 * (1 <<< 64))

theorem outerWeightedNorms_ok : checkOuterWeightedNorms = true := by
  decide +kernel

lemma outerRowNorm_sums_le :
    (∑ a ∈ Finset.range 1472, outerRowNormEven a) ≤ 180 ∧
    (∑ a ∈ Finset.range 1472, (outerRowNormEven a) ^ 2) ≤ 30 ∧
    (∑ a ∈ Finset.range 1472, ((2 * a : ℕ) : ℝ) * (outerRowNormEven a) ^ 2) ≤ 14000 ∧
    (∑ a ∈ Finset.range 1472, outerRowNormOdd a) ≤ 180 ∧
    (∑ a ∈ Finset.range 1472, (outerRowNormOdd a) ^ 2) ≤ 30 ∧
    (∑ a ∈ Finset.range 1472, ((2 * a + 1 : ℕ) : ℝ) * (outerRowNormOdd a) ^ 2) ≤ 14000 := by
  have hok := outerWeightedNorms_ok
  unfold checkOuterWeightedNorms at hok
  have hue_len : uePackedRows36.length = 1472 := (checkAll1472RowsL1_imp outerLeftFactorUeL1_ok).1
  have huo_len : uoPackedRows36.length = 1472 := (checkAll1472RowsL1_imp outerLeftFactorUoL1_ok).1
  have h_eval : ∀ {rs : List ℕ}, rs.length = 1472 →
      let rowAbs (a : ℕ) := ∑ q ∈ Finset.range 104, (packed36Coeff (rs.getD a 0) q).natAbs
      sumWeightedOuterRowsAcc rs 0 0 0 0 0 =
        (∑ a ∈ Finset.range 1472, rowAbs a,
         ∑ a ∈ Finset.range 1472, rowAbs a ^ 2,
         ∑ a ∈ Finset.range 1472, (2 * a) * rowAbs a ^ 2,
         ∑ a ∈ Finset.range 1472, (2 * a + 1) * rowAbs a ^ 2) := by
    intro rs hL
    rw [sumWeightedOuterRowsAcc_eq rs 0 0 0 0 0, hL]
    simp
  rw [h_eval hue_len, h_eval huo_len] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨heL, heL2⟩, heW⟩, hoL⟩, hoL2⟩, hoW⟩
  have hcastE : ∀ a, outerRowNormEven a =
      ((∑ q ∈ Finset.range 104, (packed36Coeff (uePackedRows36.getD a 0) q).natAbs : ℕ) : ℝ) /
        (2 : ℝ) ^ 32 := by
    intro a; unfold outerRowNormEven outerUeCoeff
    simp_rw [cast_abs_packed36_div_32, ← Finset.sum_div, Nat.cast_sum]
  have hcastO : ∀ a, outerRowNormOdd a =
      ((∑ q ∈ Finset.range 104, (packed36Coeff (uoPackedRows36.getD a 0) q).natAbs : ℕ) : ℝ) /
        (2 : ℝ) ^ 32 := by
    intro a; unfold outerRowNormOdd outerUoCoeff
    simp_rw [cast_abs_packed36_div_32, ← Finset.sum_div, Nat.cast_sum]
  have h32 : ((1 <<< 32 : ℕ) : ℝ) = (2 : ℝ) ^ 32 := by norm_num
  have h64 : ((1 <<< 64 : ℕ) : ℝ) = (2 : ℝ) ^ 64 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [hcastE, ← Finset.sum_div, ← Nat.cast_sum]
    rw [div_le_iff₀ (by positivity)]
    have hc : ((∑ a ∈ Finset.range 1472,
        ∑ q ∈ Finset.range 104, (packed36Coeff (uePackedRows36.getD a 0) q).natAbs : ℕ) : ℝ) ≤
        ((180 * (1 <<< 32) : ℕ) : ℝ) := Nat.cast_le.mpr heL
    rw [Nat.cast_mul, h32] at hc; simpa using hc
  · simp_rw [hcastE, div_pow, ← pow_mul, show 32 * 2 = 64 from rfl, ← Finset.sum_div]
    rw [div_le_iff₀ (by positivity)]
    have hc : ((∑ a ∈ Finset.range 1472,
        (∑ q ∈ Finset.range 104, (packed36Coeff (uePackedRows36.getD a 0) q).natAbs) ^ 2 : ℕ) : ℝ) ≤
        ((30 * (1 <<< 64) : ℕ) : ℝ) := Nat.cast_le.mpr heL2
    push_cast at hc; rw [h64] at hc; simpa using hc
  · simp_rw [hcastE, div_pow, ← pow_mul, show 32 * 2 = 64 from rfl, mul_div_assoc, ← Finset.sum_div]
    rw [div_le_iff₀ (by positivity)]
    have hc : ((∑ a ∈ Finset.range 1472,
        (2 * a) * (∑ q ∈ Finset.range 104, (packed36Coeff (uePackedRows36.getD a 0) q).natAbs) ^ 2 : ℕ) : ℝ) ≤
        ((14000 * (1 <<< 64) : ℕ) : ℝ) := Nat.cast_le.mpr heW
    push_cast at hc; rw [h64] at hc; simpa using hc
  · simp_rw [hcastO, ← Finset.sum_div, ← Nat.cast_sum]
    rw [div_le_iff₀ (by positivity)]
    have hc : ((∑ a ∈ Finset.range 1472,
        ∑ q ∈ Finset.range 104, (packed36Coeff (uoPackedRows36.getD a 0) q).natAbs : ℕ) : ℝ) ≤
        ((180 * (1 <<< 32) : ℕ) : ℝ) := Nat.cast_le.mpr hoL
    rw [Nat.cast_mul, h32] at hc; simpa using hc
  · simp_rw [hcastO, div_pow, ← pow_mul, show 32 * 2 = 64 from rfl, ← Finset.sum_div]
    rw [div_le_iff₀ (by positivity)]
    have hc : ((∑ a ∈ Finset.range 1472,
        (∑ q ∈ Finset.range 104, (packed36Coeff (uoPackedRows36.getD a 0) q).natAbs) ^ 2 : ℕ) : ℝ) ≤
        ((30 * (1 <<< 64) : ℕ) : ℝ) := Nat.cast_le.mpr hoL2
    push_cast at hc; rw [h64] at hc; simpa using hc
  · simp_rw [hcastO, div_pow, ← pow_mul, show 32 * 2 = 64 from rfl, mul_div_assoc, ← Finset.sum_div]
    rw [div_le_iff₀ (by positivity)]
    have hc : ((∑ a ∈ Finset.range 1472,
        (2 * a + 1) * (∑ q ∈ Finset.range 104, (packed36Coeff (uoPackedRows36.getD a 0) q).natAbs) ^ 2 : ℕ) : ℝ) ≤
        ((14000 * (1 <<< 64) : ℕ) : ℝ) := Nat.cast_le.mpr hoW
    push_cast at hc; rw [h64] at hc; simpa using hc

/-! ### Steps 7 & 9: Mini-Band Truncated `ℓ¹` Error Bound and Weighted Row-Charge Budget -/

lemma outerRowNorm_each_le {a : ℕ} (ha : a < 1472) :
    outerRowNormEven a ≤ 180 ∧ outerRowNormOdd a ≤ 180 := by
  have hsums := outerRowNorm_sums_le
  refine ⟨?_, ?_⟩
  · exact (Finset.single_le_sum (fun i _ => (outerRowNorm_nonneg i).1)
      (Finset.mem_range.mpr ha)).trans hsums.1
  · exact (Finset.single_le_sum (fun i _ => (outerRowNorm_nonneg i).2)
      (Finset.mem_range.mpr ha)).trans hsums.2.2.2.1

lemma bandIntSeq_err_and_norm {nLo count a : ℕ} (hcnt : nLo + count ≤ 633) (ha : a < 1472) :
    let SF : ℝ := (2 : ℝ) ^ 54
    let Ka : ℕ := 1472 - a
    seqTruncNorm Ka (fun k => (exactBandPolyEven nLo count a).coeff k) ≤
      (∑ r ∈ Finset.range count, |outerEvenMatrix a (nLo + r)| * (4 * outerRowNormEven a)) ∧
    seqTruncNorm Ka (fun k => (exactBandPolyOdd nLo count a).coeff k) ≤
      (∑ r ∈ Finset.range count, |outerOddMatrix a (nLo + r)| * (4 * outerRowNormOdd a)) ∧
    seqTruncNorm Ka
      (fun k => (bandEvenIntSeq nLo count a k : ℝ) / SF -
        (exactBandPolyEven nLo count a).coeff k) ≤
      (((1472 - a : ℕ) : ℝ) +
        ∑ r ∈ Finset.range count,
          (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
           (4 * outerRowNormEven a + 1))) / SF ∧
    seqTruncNorm Ka
      (fun k => (bandOddIntSeq nLo count a k : ℝ) / SF -
        (exactBandPolyOdd nLo count a).coeff k) ≤
      (((1472 - a : ℕ) : ℝ) +
        ∑ r ∈ Finset.range count,
          (|outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
           (4 * outerRowNormOdd a + 1))) / SF := by
  intro SF Ka
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  have hSF_nat : ((2 ^ 54 : ℕ) : ℝ) = SF := by dsimp only [SF]; norm_num
  have hKa_le : Ka ≤ 1472 := by dsimp only [Ka]; omega_safe
  obtain ⟨hLE_hi, hLO_hi⟩ := outerRowNorm_each_le ha
  obtain ⟨hLE_nn, hLO_nn⟩ := outerRowNorm_nonneg a
  obtain ⟨hMatE_err, hMatO_err, _, _⟩ := outerMat_err_and_sum_le a
  let PEv (r : ℕ) : Polynomial ℝ :=
    ∑ q ∈ Finset.range 104, Polynomial.C (outerUeCoeff a q) * exactRowVecEven (nLo + r) q
  let POd (r : ℕ) : Polynomial ℝ :=
    ∑ q ∈ Finset.range 104, Polynomial.C (outerUoCoeff a q) * exactRowVecOdd (nLo + r) q
  have hnE : seqTruncNorm Ka (fun k => (exactBandPolyEven nLo count a).coeff k) ≤
      ∑ r ∈ Finset.range count, |outerEvenMatrix a (nLo + r)| * (4 * outerRowNormEven a) := by
    refine (seqTruncNorm_mono hKa_le _).trans ?_
    unfold exactBandPolyEven
    simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_lt : nLo + r < 633 := by have := Finset.mem_range.mp hr; omega_safe
    rw [seqTruncNorm_const_mul]
    exact mul_le_mul_of_nonneg_left (rowDotIntSeq_err_and_norm hr_lt).1 (abs_nonneg _)
  have hnO : seqTruncNorm Ka (fun k => (exactBandPolyOdd nLo count a).coeff k) ≤
      ∑ r ∈ Finset.range count, |outerOddMatrix a (nLo + r)| * (4 * outerRowNormOdd a) := by
    refine (seqTruncNorm_mono hKa_le _).trans ?_
    unfold exactBandPolyOdd
    simp_rw [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_lt : nLo + r < 633 := by have := Finset.mem_range.mp hr; omega_safe
    rw [seqTruncNorm_const_mul]
    exact mul_le_mul_of_nonneg_left (rowDotIntSeq_err_and_norm hr_lt).2.1 (abs_nonneg _)
  have heE : seqTruncNorm Ka
      (fun k => (bandEvenIntSeq nLo count a k : ℝ) / SF -
        (exactBandPolyEven nLo count a).coeff k) ≤
      (((1472 - a : ℕ) : ℝ) +
        ∑ r ∈ Finset.range count,
          (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
           (4 * outerRowNormEven a + 1))) / SF := by
    unfold bandEvenIntSeq
    have hfl := seqTruncNorm_intShrFloor_div_sub_le Ka 54
      (fun k => ∑ r ∈ Finset.range count,
        outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k) SF hSF
    have hpre : seqTruncNorm Ka
        (fun k => ((∑ r ∈ Finset.range count,
            outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k : ℤ) : ℝ) /
          (((2 ^ 54 : ℕ) : ℝ) * SF) - (exactBandPolyEven nLo count a).coeff k) ≤
        (∑ r ∈ Finset.range count,
          (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
           (4 * outerRowNormEven a + 1))) / SF := by
      refine (seqTruncNorm_mono hKa_le _).trans ?_
      have hid : ∀ k,
          ((∑ r ∈ Finset.range count,
              outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k : ℤ) : ℝ) /
            (((2 ^ 54 : ℕ) : ℝ) * SF) - (exactBandPolyEven nLo count a).coeff k =
          ∑ r ∈ Finset.range count,
            (((outerMatEvenInt a (nLo + r) : ℝ) / SF) *
              ((rowDotEvenIntSeq a (nLo + r) k : ℝ) / SF - (PEv r).coeff k) +
             ((outerMatEvenInt a (nLo + r) : ℝ) / SF - outerEvenMatrix a (nLo + r)) *
              (PEv r).coeff k) := by
        intro k
        unfold exactBandPolyEven
        dsimp only [PEv]
        rw [hSF_nat, Polynomial.finsetSum_coeff, Int.cast_sum, Finset.sum_div,
            ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Polynomial.coeff_C_mul, Int.cast_mul]
        ring
      simp_rw [hid]
      refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr_lt : nLo + r < 633 := by have := Finset.mem_range.mp hr; omega_safe
      obtain ⟨hPr_norm, _, hDr_err, _⟩ := rowDotIntSeq_err_and_norm (a := a) hr_lt
      change seqTruncNorm 1472 (fun k => (PEv r).coeff k) ≤ 4 * outerRowNormEven a at hPr_norm
      change seqTruncNorm 1472
        (fun k => (rowDotEvenIntSeq a (nLo + r) k : ℝ) / SF - (PEv r).coeff k) ≤
        (250000 * outerRowNormEven a + 1472) / SF at hDr_err
      refine (seqTruncNorm_add_le 1472 _ _).trans ?_
      rw [seqTruncNorm_const_mul, seqTruncNorm_const_mul]
      have hM_abs : |(outerMatEvenInt a (nLo + r) : ℝ) / SF| ≤
          |outerEvenMatrix a (nLo + r)| + 1 / SF := by
        have htri := abs_add_le
          ((outerMatEvenInt a (nLo + r) : ℝ) / SF - outerEvenMatrix a (nLo + r))
          (outerEvenMatrix a (nLo + r))
        rw [sub_add_cancel] at htri
        linarith [hMatE_err (nLo + r)]
      have hDr_le_one :
          seqTruncNorm 1472
            (fun k => (rowDotEvenIntSeq a (nLo + r) k : ℝ) / SF - (PEv r).coeff k) ≤ 1 := by
        refine hDr_err.trans ?_
        rw [div_le_one hSF]
        dsimp only [SF]; linarith
      have h1 : |(outerMatEvenInt a (nLo + r) : ℝ) / SF| *
          seqTruncNorm 1472
            (fun k => (rowDotEvenIntSeq a (nLo + r) k : ℝ) / SF - (PEv r).coeff k) ≤
          |outerEvenMatrix a (nLo + r)| * ((250000 * outerRowNormEven a + 1472) / SF) +
            1 / SF := by
        have hm1 := mul_le_mul_of_nonneg_right hM_abs (seqTruncNorm_nonneg 1472 _)
        rw [add_mul] at hm1
        have hm2 : |outerEvenMatrix a (nLo + r)| *
            seqTruncNorm 1472
              (fun k => (rowDotEvenIntSeq a (nLo + r) k : ℝ) / SF - (PEv r).coeff k) ≤
            |outerEvenMatrix a (nLo + r)| * ((250000 * outerRowNormEven a + 1472) / SF) :=
          mul_le_mul_of_nonneg_left hDr_err (abs_nonneg _)
        have hm3 : (1 / SF) *
            seqTruncNorm 1472
              (fun k => (rowDotEvenIntSeq a (nLo + r) k : ℝ) / SF - (PEv r).coeff k) ≤
            (1 / SF) * 1 :=
          mul_le_mul_of_nonneg_left hDr_le_one (by positivity)
        linarith
      have h2 : |(outerMatEvenInt a (nLo + r) : ℝ) / SF - outerEvenMatrix a (nLo + r)| *
          seqTruncNorm 1472 (fun k => (PEv r).coeff k) ≤
          (1 / SF) * (4 * outerRowNormEven a) :=
        mul_le_mul (hMatE_err (nLo + r)) hPr_norm (seqTruncNorm_nonneg 1472 _) (by positivity)
      have halg : |outerEvenMatrix a (nLo + r)| * ((250000 * outerRowNormEven a + 1472) / SF) +
          1 / SF + (1 / SF) * (4 * outerRowNormEven a) =
          (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
           (4 * outerRowNormEven a + 1)) / SF := by ring
      linarith
    have ht := seqTruncNorm_tri Ka
      (fun k => ((intShrFloor 54
        (∑ r ∈ Finset.range count,
          outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k) : ℤ) : ℝ) / SF)
      (fun k => ((∑ r ∈ Finset.range count,
          outerMatEvenInt a (nLo + r) * rowDotEvenIntSeq a (nLo + r) k : ℤ) : ℝ) /
        (((2 ^ 54 : ℕ) : ℝ) * SF))
      (fun k => (exactBandPolyEven nLo count a).coeff k)
    dsimp only [Ka] at hfl ht ⊢
    rw [add_div]
    linarith
  have heO : seqTruncNorm Ka
      (fun k => (bandOddIntSeq nLo count a k : ℝ) / SF -
        (exactBandPolyOdd nLo count a).coeff k) ≤
      (((1472 - a : ℕ) : ℝ) +
        ∑ r ∈ Finset.range count,
          (|outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
           (4 * outerRowNormOdd a + 1))) / SF := by
    unfold bandOddIntSeq
    have hfl := seqTruncNorm_intShrFloor_div_sub_le Ka 54
      (fun k => ∑ r ∈ Finset.range count,
        outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k) SF hSF
    have hpre : seqTruncNorm Ka
        (fun k => ((∑ r ∈ Finset.range count,
            outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k : ℤ) : ℝ) /
          (((2 ^ 54 : ℕ) : ℝ) * SF) - (exactBandPolyOdd nLo count a).coeff k) ≤
        (∑ r ∈ Finset.range count,
          (|outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
           (4 * outerRowNormOdd a + 1))) / SF := by
      refine (seqTruncNorm_mono hKa_le _).trans ?_
      have hid : ∀ k,
          ((∑ r ∈ Finset.range count,
              outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k : ℤ) : ℝ) /
            (((2 ^ 54 : ℕ) : ℝ) * SF) - (exactBandPolyOdd nLo count a).coeff k =
          ∑ r ∈ Finset.range count,
            (((outerMatOddInt a (nLo + r) : ℝ) / SF) *
              ((rowDotOddIntSeq a (nLo + r) k : ℝ) / SF - (POd r).coeff k) +
             ((outerMatOddInt a (nLo + r) : ℝ) / SF - outerOddMatrix a (nLo + r)) *
              (POd r).coeff k) := by
        intro k
        unfold exactBandPolyOdd
        dsimp only [POd]
        rw [hSF_nat, Polynomial.finsetSum_coeff, Int.cast_sum, Finset.sum_div,
            ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Polynomial.coeff_C_mul, Int.cast_mul]
        ring
      simp_rw [hid]
      refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr_lt : nLo + r < 633 := by have := Finset.mem_range.mp hr; omega_safe
      obtain ⟨_, hPr_norm, _, hDr_err⟩ := rowDotIntSeq_err_and_norm (a := a) hr_lt
      change seqTruncNorm 1472 (fun k => (POd r).coeff k) ≤ 4 * outerRowNormOdd a at hPr_norm
      change seqTruncNorm 1472
        (fun k => (rowDotOddIntSeq a (nLo + r) k : ℝ) / SF - (POd r).coeff k) ≤
        (250000 * outerRowNormOdd a + 1472) / SF at hDr_err
      refine (seqTruncNorm_add_le 1472 _ _).trans ?_
      rw [seqTruncNorm_const_mul, seqTruncNorm_const_mul]
      have hM_abs : |(outerMatOddInt a (nLo + r) : ℝ) / SF| ≤
          |outerOddMatrix a (nLo + r)| + 1 / SF := by
        have htri := abs_add_le
          ((outerMatOddInt a (nLo + r) : ℝ) / SF - outerOddMatrix a (nLo + r))
          (outerOddMatrix a (nLo + r))
        rw [sub_add_cancel] at htri
        linarith [hMatO_err (nLo + r)]
      have hDr_le_one :
          seqTruncNorm 1472
            (fun k => (rowDotOddIntSeq a (nLo + r) k : ℝ) / SF - (POd r).coeff k) ≤ 1 := by
        refine hDr_err.trans ?_
        rw [div_le_one hSF]
        dsimp only [SF]; linarith
      have h1 : |(outerMatOddInt a (nLo + r) : ℝ) / SF| *
          seqTruncNorm 1472
            (fun k => (rowDotOddIntSeq a (nLo + r) k : ℝ) / SF - (POd r).coeff k) ≤
          |outerOddMatrix a (nLo + r)| * ((250000 * outerRowNormOdd a + 1472) / SF) +
            1 / SF := by
        have hm1 := mul_le_mul_of_nonneg_right hM_abs (seqTruncNorm_nonneg 1472 _)
        rw [add_mul] at hm1
        have hm2 : |outerOddMatrix a (nLo + r)| *
            seqTruncNorm 1472
              (fun k => (rowDotOddIntSeq a (nLo + r) k : ℝ) / SF - (POd r).coeff k) ≤
            |outerOddMatrix a (nLo + r)| * ((250000 * outerRowNormOdd a + 1472) / SF) :=
          mul_le_mul_of_nonneg_left hDr_err (abs_nonneg _)
        have hm3 : (1 / SF) *
            seqTruncNorm 1472
              (fun k => (rowDotOddIntSeq a (nLo + r) k : ℝ) / SF - (POd r).coeff k) ≤
            (1 / SF) * 1 :=
          mul_le_mul_of_nonneg_left hDr_le_one (by positivity)
        linarith
      have h2 : |(outerMatOddInt a (nLo + r) : ℝ) / SF - outerOddMatrix a (nLo + r)| *
          seqTruncNorm 1472 (fun k => (POd r).coeff k) ≤
          (1 / SF) * (4 * outerRowNormOdd a) :=
        mul_le_mul (hMatO_err (nLo + r)) hPr_norm (seqTruncNorm_nonneg 1472 _) (by positivity)
      have halg : |outerOddMatrix a (nLo + r)| * ((250000 * outerRowNormOdd a + 1472) / SF) +
          1 / SF + (1 / SF) * (4 * outerRowNormOdd a) =
          (|outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
           (4 * outerRowNormOdd a + 1)) / SF := by ring
      linarith
    have ht := seqTruncNorm_tri Ka
      (fun k => ((intShrFloor 54
        (∑ r ∈ Finset.range count,
          outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k) : ℤ) : ℝ) / SF)
      (fun k => ((∑ r ∈ Finset.range count,
          outerMatOddInt a (nLo + r) * rowDotOddIntSeq a (nLo + r) k : ℤ) : ℝ) /
        (((2 ^ 54 : ℕ) : ℝ) * SF))
      (fun k => (exactBandPolyOdd nLo count a).coeff k)
    dsimp only [Ka] at hfl ht ⊢
    rw [add_div]
    linarith
  exact ⟨hnE, hnO, heE, heO⟩

/-- Per-row `SF = 2^54`-scaled perturbation charge for inner wave row `nA < 633`. -/
def rowErrCharge (nA : ℕ) : ℝ :=
  ∑ a ∈ Finset.range 1472,
    ((1001 / 1000) *
      (|outerEvenMatrix a nA| * (250000 * outerRowNormEven a + 1472) +
       |outerOddMatrix a nA| * (250000 * outerRowNormOdd a + 1472) +
       (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) +
     4 * 758 *
      (((2 * a : ℕ) : ℝ) * |outerEvenMatrix a nA| * outerRowNormEven a +
       ((2 * a + 1 : ℕ) : ℝ) * |outerOddMatrix a nA| * outerRowNormOdd a))

lemma realShiftSeq_sub (s : ℕ) (f g : ℕ → ℝ) (k : ℕ) :
    realShiftSeq s f k - realShiftSeq s g k = realShiftSeq s (fun m => f m - g m) k := by
  unfold realShiftSeq
  split_ifs <;> ring

lemma miniBand_truncNorm_err_le {nLo count : ℕ} (hcnt : nLo + count ≤ 633) :
    seqTruncNorm 1472
      (fun k => (miniBandIntSeq nLo count k : ℝ) / (2 : ℝ) ^ 108 -
        (exactMiniBandPoly nLo count).coeff k) ≤
      (2171000 + ∑ r ∈ Finset.range count, rowErrCharge (nLo + r)) / (2 : ℝ) ^ 54 := by
  set SF : ℝ := (2 : ℝ) ^ 54
  have hSF : 0 < SF := by dsimp only [SF]; positivity
  have h108 : (2 : ℝ) ^ 108 = SF * SF := by dsimp only [SF]; norm_num
  have hid : ∀ k,
      (miniBandIntSeq nLo count k : ℝ) / (2 : ℝ) ^ 108 -
        (exactMiniBandPoly nLo count).coeff k =
      ∑ a ∈ Finset.range 1472,
        (realShiftSeq a
          (fun m =>
            realCauchySeq (fun i => (bandOddIntSeq nLo count a i : ℝ) / SF)
              (fun j => (quantPengPowSeq (2 * a + 1) j : ℝ) / SF) m -
            realCauchySeq (fun i => (exactBandPolyOdd nLo count a).coeff i)
              (fun j => (pengCompressedPoly ^ (2 * a + 1)).coeff j) m) k -
         realShiftSeq a
          (fun m =>
            realCauchySeq (fun i => (bandEvenIntSeq nLo count a i : ℝ) / SF)
              (fun j => (quantPengPowSeq (2 * a) j : ℝ) / SF) m -
            realCauchySeq (fun i => (exactBandPolyEven nLo count a).coeff i)
              (fun j => (pengCompressedPoly ^ (2 * a)).coeff j) m) k) := by
    intro k
    unfold miniBandIntSeq exactMiniBandPoly
    rw [h108, Int.cast_sum, Finset.sum_div, Polynomial.finsetSum_coeff, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Int.cast_sub, sub_div, coeff_X_pow_mul_shift,
        cast_shiftSeq_div a _ (SF * SF) k,
        cast_shiftSeq_div a _ (SF * SF) k]
    have hcsO : (fun i => ((cauchySeq (bandOddIntSeq nLo count a)
        (quantPengPowSeq (2 * a + 1)) i : ℤ) : ℝ) / (SF * SF)) =
        realCauchySeq (fun i => (bandOddIntSeq nLo count a i : ℝ) / SF)
          (fun j => (quantPengPowSeq (2 * a + 1) j : ℝ) / SF) := by
      ext m; exact cast_cauchySeq_div _ _ SF SF m
    have hcsE : (fun i => ((cauchySeq (bandEvenIntSeq nLo count a)
        (quantPengPowSeq (2 * a)) i : ℤ) : ℝ) / (SF * SF)) =
        realCauchySeq (fun i => (bandEvenIntSeq nLo count a i : ℝ) / SF)
          (fun j => (quantPengPowSeq (2 * a) j : ℝ) / SF) := by
      ext m; exact cast_cauchySeq_div _ _ SF SF m
    rw [hcsO, hcsE, ← realShiftSeq_sub, ← realShiftSeq_sub]
    unfold realShiftSeq
    split_ifs
    · rw [Polynomial.coeff_sub, poly_mul_coeff_eq_realCauchySeq, poly_mul_coeff_eq_realCauchySeq]
      ring
    · ring
  simp_rw [hid]
  refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
  have hper_a : ∀ a ∈ Finset.range 1472,
      seqTruncNorm 1472
        (fun k =>
          realShiftSeq a
            (fun m =>
              realCauchySeq (fun i => (bandOddIntSeq nLo count a i : ℝ) / SF)
                (fun j => (quantPengPowSeq (2 * a + 1) j : ℝ) / SF) m -
              realCauchySeq (fun i => (exactBandPolyOdd nLo count a).coeff i)
                (fun j => (pengCompressedPoly ^ (2 * a + 1)).coeff j) m) k -
          realShiftSeq a
            (fun m =>
              realCauchySeq (fun i => (bandEvenIntSeq nLo count a i : ℝ) / SF)
                (fun j => (quantPengPowSeq (2 * a) j : ℝ) / SF) m -
              realCauchySeq (fun i => (exactBandPolyEven nLo count a).coeff i)
                (fun j => (pengCompressedPoly ^ (2 * a)).coeff j) m) k) ≤
      ((2 : ℝ) * (1001 / 1000) * ((1472 - a : ℕ) : ℝ) +
        ∑ r ∈ Finset.range count,
          ((1001 / 1000) *
            (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
             |outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
             (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) +
           4 * 758 *
            (((2 * a : ℕ) : ℝ) * |outerEvenMatrix a (nLo + r)| * outerRowNormEven a +
             ((2 * a + 1 : ℕ) : ℝ) * |outerOddMatrix a (nLo + r)| * outerRowNormOdd a))) / SF := by
    intro a ha_mem
    have ha : a < 1472 := Finset.mem_range.mp ha_mem
    have ha_le : a ≤ 1472 := le_of_lt ha
    set Ka : ℕ := 1472 - a
    have hKa_le : Ka ≤ 1472 := by dsimp only [Ka]; omega_safe
    obtain ⟨hnBE, hnBO, heBE, heBO⟩ := bandIntSeq_err_and_norm hcnt ha
    refine (seqTruncNorm_sub_le 1472 _ _).trans ?_
    rw [seqTruncNorm_realShiftSeq_eq ha_le, seqTruncNorm_realShiftSeq_eq ha_le]
    have hcs_O := seqTruncNorm_realCauchySeq_sub_le Ka
      (fun i => (bandOddIntSeq nLo count a i : ℝ) / SF)
      (fun i => (exactBandPolyOdd nLo count a).coeff i)
      (fun j => (quantPengPowSeq (2 * a + 1) j : ℝ) / SF)
      (fun j => (pengCompressedPoly ^ (2 * a + 1)).coeff j)
    have hcs_E := seqTruncNorm_realCauchySeq_sub_le Ka
      (fun i => (bandEvenIntSeq nLo count a i : ℝ) / SF)
      (fun i => (exactBandPolyEven nLo count a).coeff i)
      (fun j => (quantPengPowSeq (2 * a) j : ℝ) / SF)
      (fun j => (pengCompressedPoly ^ (2 * a)).coeff j)
    have hqO_norm : seqTruncNorm Ka (fun j => (quantPengPowSeq (2 * a + 1) j : ℝ) / SF) ≤
        1001 / 1000 :=
      (seqTruncNorm_mono hKa_le _).trans (quantPengPowSeq_norm_le (by omega_safe))
    have hqE_norm : seqTruncNorm Ka (fun j => (quantPengPowSeq (2 * a) j : ℝ) / SF) ≤
        1001 / 1000 :=
      (seqTruncNorm_mono hKa_le _).trans (quantPengPowSeq_norm_le (by omega_safe))
    have hqO_err : seqTruncNorm Ka
        (fun j => (quantPengPowSeq (2 * a + 1) j : ℝ) / SF -
          (pengCompressedPoly ^ (2 * a + 1)).coeff j) ≤
        (758 * ((2 * a + 1 : ℕ) : ℝ)) / SF :=
      (seqTruncNorm_mono hKa_le _).trans (quantPengPowSeq_err_le (2 * a + 1) (by omega_safe))
    have hqE_err : seqTruncNorm Ka
        (fun j => (quantPengPowSeq (2 * a) j : ℝ) / SF -
          (pengCompressedPoly ^ (2 * a)).coeff j) ≤
        (758 * ((2 * a : ℕ) : ℝ)) / SF :=
      (seqTruncNorm_mono hKa_le _).trans (quantPengPowSeq_err_le (2 * a) (by omega_safe))
    have hmO1 := mul_le_mul heBO hqO_norm (seqTruncNorm_nonneg _ _) (by positivity)
    have hmO2 := mul_le_mul hnBO hqO_err (seqTruncNorm_nonneg _ _)
      (Finset.sum_nonneg fun r _ => mul_nonneg (abs_nonneg _)
        (mul_nonneg (by norm_num) (outerRowNorm_nonneg a).2))
    have hmE1 := mul_le_mul heBE hqE_norm (seqTruncNorm_nonneg _ _) (by positivity)
    have hmE2 := mul_le_mul hnBE hqE_err (seqTruncNorm_nonneg _ _)
      (Finset.sum_nonneg fun r _ => mul_nonneg (abs_nonneg _)
        (mul_nonneg (by norm_num) (outerRowNorm_nonneg a).1))
    have hsum_combine :
        ((((1472 - a : ℕ) : ℝ) +
          ∑ r ∈ Finset.range count,
            (|outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
             (4 * outerRowNormOdd a + 1))) / SF) * (1001 / 1000) +
        (∑ r ∈ Finset.range count, |outerOddMatrix a (nLo + r)| * (4 * outerRowNormOdd a)) *
          ((758 * ((2 * a + 1 : ℕ) : ℝ)) / SF) +
        ((((1472 - a : ℕ) : ℝ) +
          ∑ r ∈ Finset.range count,
            (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
             (4 * outerRowNormEven a + 1))) / SF) * (1001 / 1000) +
        (∑ r ∈ Finset.range count, |outerEvenMatrix a (nLo + r)| * (4 * outerRowNormEven a)) *
          ((758 * ((2 * a : ℕ) : ℝ)) / SF) =
        ((2 : ℝ) * (1001 / 1000) * ((1472 - a : ℕ) : ℝ) +
          ∑ r ∈ Finset.range count,
            ((1001 / 1000) *
              (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
               |outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
               (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) +
             4 * 758 *
              (((2 * a : ℕ) : ℝ) * |outerEvenMatrix a (nLo + r)| * outerRowNormEven a +
               ((2 * a + 1 : ℕ) : ℝ) * |outerOddMatrix a (nLo + r)| * outerRowNormOdd a))) / SF := by
      have hpull :
          (∑ r ∈ Finset.range count,
            (|outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
             (4 * outerRowNormOdd a + 1))) * (1001 / 1000) +
          (∑ r ∈ Finset.range count, |outerOddMatrix a (nLo + r)| * (4 * outerRowNormOdd a)) *
            (758 * ((2 * a + 1 : ℕ) : ℝ)) +
          (∑ r ∈ Finset.range count,
            (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
             (4 * outerRowNormEven a + 1))) * (1001 / 1000) +
          (∑ r ∈ Finset.range count, |outerEvenMatrix a (nLo + r)| * (4 * outerRowNormEven a)) *
            (758 * ((2 * a : ℕ) : ℝ)) =
          ∑ r ∈ Finset.range count,
            ((1001 / 1000) *
              (|outerEvenMatrix a (nLo + r)| * (250000 * outerRowNormEven a + 1472) +
               |outerOddMatrix a (nLo + r)| * (250000 * outerRowNormOdd a + 1472) +
               (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) +
             4 * 758 *
              (((2 * a : ℕ) : ℝ) * |outerEvenMatrix a (nLo + r)| * outerRowNormEven a +
               ((2 * a + 1 : ℕ) : ℝ) * |outerOddMatrix a (nLo + r)| * outerRowNormOdd a)) := by
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hne : SF ≠ 0 := ne_of_gt hSF
      field_simp
      linarith [hpull]
    linarith
  refine (Finset.sum_le_sum hper_a).trans ?_
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hSF)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have htri_nat : (∑ a ∈ Finset.range 1472, (1472 - a) : ℕ) = 1084128 := by decide
  have htri_real : (∑ a ∈ Finset.range 1472, ((1472 - a : ℕ) : ℝ)) = 1084128 := by
    rw [← Nat.cast_sum, htri_nat]; norm_num
  rw [htri_real]
  unfold rowErrCharge
  linarith

lemma sum_rowErrCharge_le :
    (∑ nA ∈ Finset.range 633, rowErrCharge nA) ≤ 204000000 := by
  unfold rowErrCharge
  rw [Finset.sum_comm]
  obtain ⟨hLE, hLE_sq, hLE_w, hLO, hLO_sq, hLO_w⟩ := outerRowNorm_sums_le
  have hper_a : ∀ a ∈ Finset.range 1472,
      (∑ nA ∈ Finset.range 633,
        ((1001 / 1000) *
          (|outerEvenMatrix a nA| * (250000 * outerRowNormEven a + 1472) +
           |outerOddMatrix a nA| * (250000 * outerRowNormOdd a + 1472) +
           (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) +
         4 * 758 *
          (((2 * a : ℕ) : ℝ) * |outerEvenMatrix a nA| * outerRowNormEven a +
           ((2 * a + 1 : ℕ) : ℝ) * |outerOddMatrix a nA| * outerRowNormOdd a))) ≤
      (1001 / 1000) * (500000 * (outerRowNormEven a) ^ 2 + 500000 * (outerRowNormOdd a) ^ 2 +
        5476 * outerRowNormEven a + 5476 * outerRowNormOdd a + 1266) +
      8 * 758 * (((2 * a : ℕ) : ℝ) * (outerRowNormEven a) ^ 2 +
        ((2 * a + 1 : ℕ) : ℝ) * (outerRowNormOdd a) ^ 2) := by
    intro a _
    obtain ⟨hLE_nn, hLO_nn⟩ := outerRowNorm_nonneg a
    obtain ⟨_, _, hMatE_sum, hMatO_sum⟩ := outerMat_err_and_sum_le a
    have hlin :
        (∑ nA ∈ Finset.range 633,
          ((1001 / 1000) *
            (|outerEvenMatrix a nA| * (250000 * outerRowNormEven a + 1472) +
             |outerOddMatrix a nA| * (250000 * outerRowNormOdd a + 1472) +
             (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) +
           4 * 758 *
            (((2 * a : ℕ) : ℝ) * |outerEvenMatrix a nA| * outerRowNormEven a +
             ((2 * a + 1 : ℕ) : ℝ) * |outerOddMatrix a nA| * outerRowNormOdd a))) =
        (∑ nA ∈ Finset.range 633, |outerEvenMatrix a nA|) *
          ((1001 / 1000) * (250000 * outerRowNormEven a + 1472) +
           4 * 758 * ((2 * a : ℕ) : ℝ) * outerRowNormEven a) +
        (∑ nA ∈ Finset.range 633, |outerOddMatrix a nA|) *
          ((1001 / 1000) * (250000 * outerRowNormOdd a + 1472) +
           4 * 758 * ((2 * a + 1 : ℕ) : ℝ) * outerRowNormOdd a) +
        633 * ((1001 / 1000) * (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) := by
      have hconst :
          (∑ _nA ∈ Finset.range 633,
            (1001 / 1000 : ℝ) * (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) =
          633 * ((1001 / 1000) * (4 * outerRowNormEven a + 4 * outerRowNormOdd a + 2)) := by
        simp; ring
      rw [← hconst, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun nA _ => by ring
    rw [hlin]
    have hcE_nn : 0 ≤ (1001 / 1000) * (250000 * outerRowNormEven a + 1472) +
        4 * 758 * ((2 * a : ℕ) : ℝ) * outerRowNormEven a := by positivity
    have hcO_nn : 0 ≤ (1001 / 1000) * (250000 * outerRowNormOdd a + 1472) +
        4 * 758 * ((2 * a + 1 : ℕ) : ℝ) * outerRowNormOdd a := by positivity
    have hmE := mul_le_mul_of_nonneg_right hMatE_sum hcE_nn
    have hmO := mul_le_mul_of_nonneg_right hMatO_sum hcO_nn
    linarith
  refine (Finset.sum_le_sum hper_a).trans ?_
  have hdist :
      (∑ a ∈ Finset.range 1472,
        ((1001 / 1000) * (500000 * (outerRowNormEven a) ^ 2 + 500000 * (outerRowNormOdd a) ^ 2 +
          5476 * outerRowNormEven a + 5476 * outerRowNormOdd a + 1266) +
        8 * 758 * (((2 * a : ℕ) : ℝ) * (outerRowNormEven a) ^ 2 +
          ((2 * a + 1 : ℕ) : ℝ) * (outerRowNormOdd a) ^ 2))) =
      (1001 / 1000) *
        (500000 * (∑ a ∈ Finset.range 1472, (outerRowNormEven a) ^ 2) +
         500000 * (∑ a ∈ Finset.range 1472, (outerRowNormOdd a) ^ 2) +
         5476 * (∑ a ∈ Finset.range 1472, outerRowNormEven a) +
         5476 * (∑ a ∈ Finset.range 1472, outerRowNormOdd a) +
         1472 * 1266) +
      8 * 758 *
        ((∑ a ∈ Finset.range 1472, ((2 * a : ℕ) : ℝ) * (outerRowNormEven a) ^ 2) +
         (∑ a ∈ Finset.range 1472, ((2 * a + 1 : ℕ) : ℝ) * (outerRowNormOdd a) ^ 2)) := by
    have hc : (∑ _a ∈ Finset.range 1472, (1001 / 1000 : ℝ) * 1266) =
        (1001 / 1000) * (1472 * 1266) := by simp; ring
    have heq : ∀ a : ℕ,
        ((1001 / 1000) * (500000 * (outerRowNormEven a) ^ 2 + 500000 * (outerRowNormOdd a) ^ 2 +
          5476 * outerRowNormEven a + 5476 * outerRowNormOdd a + 1266) +
        8 * 758 * (((2 * a : ℕ) : ℝ) * (outerRowNormEven a) ^ 2 +
          ((2 * a + 1 : ℕ) : ℝ) * (outerRowNormOdd a) ^ 2)) =
        ((1001 / 1000) * 500000) * (outerRowNormEven a) ^ 2 +
        ((1001 / 1000) * 500000) * (outerRowNormOdd a) ^ 2 +
        ((1001 / 1000) * 5476) * outerRowNormEven a +
        ((1001 / 1000) * 5476) * outerRowNormOdd a +
        ((1001 / 1000 : ℝ) * 1266) +
        (8 * 758) * (((2 * a : ℕ) : ℝ) * (outerRowNormEven a) ^ 2) +
        (8 * 758) * (((2 * a + 1 : ℕ) : ℝ) * (outerRowNormOdd a) ^ 2) := fun _ => by ring
    simp_rw [heq, Finset.sum_add_distrib, ← Finset.mul_sum, hc]
    ring
  rw [hdist]
  linarith

lemma exactMiniBandPoly_full_truncNorm_le :
    seqTruncNorm 1472 (fun k => (exactMiniBandPoly 0 633).coeff k) ≤ 480 := by
  have hid : ∀ k, (exactMiniBandPoly 0 633).coeff k =
      ∑ a ∈ Finset.range 1472,
        (realShiftSeq a
          (realCauchySeq (fun i => (exactBandPolyOdd 0 633 a).coeff i)
            (fun j => (pengCompressedPoly ^ (2 * a + 1)).coeff j)) k -
         realShiftSeq a
          (realCauchySeq (fun i => (exactBandPolyEven 0 633 a).coeff i)
            (fun j => (pengCompressedPoly ^ (2 * a)).coeff j)) k) := by
    intro k
    unfold exactMiniBandPoly
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coeff_X_pow_mul_shift, ← realShiftSeq_sub]
    unfold realShiftSeq
    split_ifs
    · rw [Polynomial.coeff_sub, poly_mul_coeff_eq_realCauchySeq, poly_mul_coeff_eq_realCauchySeq]
    · rfl
  simp_rw [hid]
  refine (seqTruncNorm_finset_sum_le _ 1472 _).trans ?_
  have hper_a : ∀ a ∈ Finset.range 1472,
      seqTruncNorm 1472
        (fun k =>
          realShiftSeq a
            (realCauchySeq (fun i => (exactBandPolyOdd 0 633 a).coeff i)
              (fun j => (pengCompressedPoly ^ (2 * a + 1)).coeff j)) k -
          realShiftSeq a
            (realCauchySeq (fun i => (exactBandPolyEven 0 633 a).coeff i)
              (fun j => (pengCompressedPoly ^ (2 * a)).coeff j)) k) ≤
      8 * (outerRowNormOdd a) ^ 2 + 8 * (outerRowNormEven a) ^ 2 := by
    intro a ha_mem
    have ha : a < 1472 := Finset.mem_range.mp ha_mem
    have ha_le : a ≤ 1472 := le_of_lt ha
    set Ka : ℕ := 1472 - a
    have hKa_le : Ka ≤ 1472 := by dsimp only [Ka]; omega_safe
    obtain ⟨hnBE, hnBO, _, _⟩ := bandIntSeq_err_and_norm (nLo := 0) (count := 633) (by decide) ha
    simp only [zero_add] at hnBE hnBO
    obtain ⟨_, _, hMatE_sum, hMatO_sum⟩ := outerMat_err_and_sum_le a
    refine (seqTruncNorm_sub_le 1472 _ _).trans ?_
    rw [seqTruncNorm_realShiftSeq_eq ha_le, seqTruncNorm_realShiftSeq_eq ha_le]
    have hcO := (seqTruncNorm_realCauchySeq_le Ka _ _).trans
      (mul_le_mul hnBO
        ((seqTruncNorm_mono hKa_le _).trans (seqTruncNorm_pengCompressedPoly_pow_le_one (2 * a + 1)))
        (seqTruncNorm_nonneg _ _)
        (Finset.sum_nonneg fun r _ => mul_nonneg (abs_nonneg _)
          (mul_nonneg (by norm_num) (outerRowNorm_nonneg a).2)))
    have hcE := (seqTruncNorm_realCauchySeq_le Ka _ _).trans
      (mul_le_mul hnBE
        ((seqTruncNorm_mono hKa_le _).trans (seqTruncNorm_pengCompressedPoly_pow_le_one (2 * a)))
        (seqTruncNorm_nonneg _ _)
        (Finset.sum_nonneg fun r _ => mul_nonneg (abs_nonneg _)
          (mul_nonneg (by norm_num) (outerRowNorm_nonneg a).1)))
    rw [← Finset.sum_mul] at hcO hcE
    have hBO_bd : (∑ r ∈ Finset.range 633, |outerOddMatrix a r|) * (4 * outerRowNormOdd a) * 1 ≤
        8 * (outerRowNormOdd a) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hMatO_sum
        (mul_nonneg (by norm_num) (outerRowNorm_nonneg a).2 : 0 ≤ 4 * outerRowNormOdd a)
      linarith [show (2 * outerRowNormOdd a) * (4 * outerRowNormOdd a) =
        8 * (outerRowNormOdd a) ^ 2 by ring]
    have hBE_bd : (∑ r ∈ Finset.range 633, |outerEvenMatrix a r|) * (4 * outerRowNormEven a) * 1 ≤
        8 * (outerRowNormEven a) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hMatE_sum
        (mul_nonneg (by norm_num) (outerRowNorm_nonneg a).1 : 0 ≤ 4 * outerRowNormEven a)
      linarith [show (2 * outerRowNormEven a) * (4 * outerRowNormEven a) =
        8 * (outerRowNormEven a) ^ 2 by ring]
    linarith
  refine (Finset.sum_le_sum hper_a).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  obtain ⟨_, hLE_sq, _, _, hLO_sq, _⟩ := outerRowNorm_sums_le
  linarith

/-! ## Section D: Global `420`-Band Assembly, Exact Signed Decoding, and Head Surplus Bound -/

lemma packedMod_of_miniBand_beq {nLo count target : ℕ} (hcnt : nLo + count ≤ 633)
    (hok : (computeMiniBandAll128 nLo count == target) = true) :
    PackedMod 1472 target (miniBandIntSeq nLo count) := by
  rw [← beq_iff_eq.mp hok]
  exact computeMiniBandAll_packedMod hcnt

def bandSpecsFundamental : List (ℕ × ℕ) := [
  (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1), (16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 1), (22, 1), (23, 1), (24, 1), (25, 1), (26, 1), (27, 1), (28, 1), (29, 1)
]

def bandPolysFundamental : List ℕ := [
  headMiniBandFundamentalSubFloor,
  headMiniBandFundamentalFloor,
  headMiniBandFundamentalUpperFloor,
  headMiniBandFundamentalLowestBase,
  headMiniBandFundamentalLowerBase,
  headMiniBandFundamentalMidBase,
  headMiniBandFundamentalUpperBase,
  headMiniBandFundamentalHighestBase,
  headMiniBandFundamentalLowerStep,
  headMiniBandFundamentalUpperStep,
  headMiniBandFundamentalLowerFlank,
  headMiniBandFundamentalMidFlank,
  headMiniBandFundamentalUpperFlank,
  headMiniBandFundamentalPreCore,
  headMiniBandFundamentalLowerCore,
  headMiniBandFundamentalCore,
  headMiniBandFundamentalUpperCore,
  headMiniBandFundamentalPostCore,
  headMiniBandFundamentalInnerShelf,
  headMiniBandFundamentalOuterShelf,
  headMiniBandFundamentalLowerShoulder,
  headMiniBandFundamentalMidShoulder,
  headMiniBandFundamentalUpperShoulder,
  headMiniBandFundamentalLowerRidge,
  headMiniBandFundamentalUpperRidge,
  headMiniBandFundamentalLowerCrest,
  headMiniBandFundamentalMidCrest,
  headMiniBandFundamentalUpperCrest,
  headMiniBandFundamentalSubApex,
  headMiniBandFundamentalApex
]

lemma bandForallFundamental :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysFundamental bandSpecsFundamental :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalSubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalSubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandFundamentalApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def bandSpecsSubharmonic : List (ℕ × ℕ) := [
  (30, 1), (31, 1), (32, 1), (33, 1), (34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1), (43, 1), (44, 1), (45, 1), (46, 1), (47, 1), (48, 1), (49, 1), (50, 1), (51, 1), (52, 1), (53, 1), (54, 1), (55, 1), (56, 1), (57, 1), (58, 1), (59, 1)
]

def bandPolysSubharmonic : List ℕ := [
  headMiniBandSubharmonicSubFloor,
  headMiniBandSubharmonicFloor,
  headMiniBandSubharmonicUpperFloor,
  headMiniBandSubharmonicLowestBase,
  headMiniBandSubharmonicLowerBase,
  headMiniBandSubharmonicMidBase,
  headMiniBandSubharmonicUpperBase,
  headMiniBandSubharmonicHighestBase,
  headMiniBandSubharmonicLowerStep,
  headMiniBandSubharmonicUpperStep,
  headMiniBandSubharmonicLowerFlank,
  headMiniBandSubharmonicMidFlank,
  headMiniBandSubharmonicUpperFlank,
  headMiniBandSubharmonicPreCore,
  headMiniBandSubharmonicLowerCore,
  headMiniBandSubharmonicCore,
  headMiniBandSubharmonicUpperCore,
  headMiniBandSubharmonicPostCore,
  headMiniBandSubharmonicInnerShelf,
  headMiniBandSubharmonicOuterShelf,
  headMiniBandSubharmonicLowerShoulder,
  headMiniBandSubharmonicMidShoulder,
  headMiniBandSubharmonicUpperShoulder,
  headMiniBandSubharmonicLowerRidge,
  headMiniBandSubharmonicUpperRidge,
  headMiniBandSubharmonicLowerCrest,
  headMiniBandSubharmonicMidCrest,
  headMiniBandSubharmonicUpperCrest,
  headMiniBandSubharmonicSubApex,
  headMiniBandSubharmonicApex
]

lemma bandForallSubharmonic :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysSubharmonic bandSpecsSubharmonic :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicSubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicSubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubharmonicApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def bandSpecsInfrasonic : List (ℕ × ℕ) := [
  (60, 1), (61, 1), (62, 1), (63, 1), (64, 1), (65, 1), (66, 1), (67, 1), (68, 1), (69, 1), (70, 1), (71, 1), (72, 1), (73, 1), (74, 1), (75, 1), (76, 1), (77, 1), (78, 1), (79, 1), (80, 1), (81, 1), (82, 1), (83, 1), (84, 1), (85, 1), (86, 1), (87, 1), (88, 1), (89, 1)
]

def bandPolysInfrasonic : List ℕ := [
  headMiniBandInfrasonicSubFloor,
  headMiniBandInfrasonicFloor,
  headMiniBandInfrasonicUpperFloor,
  headMiniBandInfrasonicLowestBase,
  headMiniBandInfrasonicLowerBase,
  headMiniBandInfrasonicMidBase,
  headMiniBandInfrasonicUpperBase,
  headMiniBandInfrasonicHighestBase,
  headMiniBandInfrasonicLowerStep,
  headMiniBandInfrasonicUpperStep,
  headMiniBandInfrasonicLowerFlank,
  headMiniBandInfrasonicMidFlank,
  headMiniBandInfrasonicUpperFlank,
  headMiniBandInfrasonicPreCore,
  headMiniBandInfrasonicLowerCore,
  headMiniBandInfrasonicCore,
  headMiniBandInfrasonicUpperCore,
  headMiniBandInfrasonicPostCore,
  headMiniBandInfrasonicInnerShelf,
  headMiniBandInfrasonicOuterShelf,
  headMiniBandInfrasonicLowerShoulder,
  headMiniBandInfrasonicMidShoulder,
  headMiniBandInfrasonicUpperShoulder,
  headMiniBandInfrasonicLowerRidge,
  headMiniBandInfrasonicUpperRidge,
  headMiniBandInfrasonicLowerCrest,
  headMiniBandInfrasonicMidCrest,
  headMiniBandInfrasonicUpperCrest,
  headMiniBandInfrasonicSubApex,
  headMiniBandInfrasonicApex
]

lemma bandForallInfrasonic :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysInfrasonic bandSpecsInfrasonic :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicSubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicSubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandInfrasonicApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def bandSpecsBassCarrier : List (ℕ × ℕ) := [
  (90, 1), (91, 1), (92, 1), (93, 1), (94, 1), (95, 1), (96, 1), (97, 1), (98, 1), (99, 1), (100, 1), (101, 1), (102, 1), (103, 1), (104, 1), (105, 1), (106, 1), (107, 1), (108, 1), (109, 1), (110, 1), (111, 1), (112, 1), (113, 1), (114, 1), (115, 1), (116, 1), (117, 1), (118, 1), (119, 1)
]

def bandPolysBassCarrier : List ℕ := [
  headMiniBandBassCarrierSubFloor,
  headMiniBandBassCarrierFloor,
  headMiniBandBassCarrierUpperFloor,
  headMiniBandBassCarrierLowestBase,
  headMiniBandBassCarrierLowerBase,
  headMiniBandBassCarrierMidBase,
  headMiniBandBassCarrierUpperBase,
  headMiniBandBassCarrierHighestBase,
  headMiniBandBassCarrierLowerStep,
  headMiniBandBassCarrierUpperStep,
  headMiniBandBassCarrierLowerFlank,
  headMiniBandBassCarrierMidFlank,
  headMiniBandBassCarrierUpperFlank,
  headMiniBandBassCarrierPreCore,
  headMiniBandBassCarrierLowerCore,
  headMiniBandBassCarrierCore,
  headMiniBandBassCarrierUpperCore,
  headMiniBandBassCarrierPostCore,
  headMiniBandBassCarrierInnerShelf,
  headMiniBandBassCarrierOuterShelf,
  headMiniBandBassCarrierLowerShoulder,
  headMiniBandBassCarrierMidShoulder,
  headMiniBandBassCarrierUpperShoulder,
  headMiniBandBassCarrierLowerRidge,
  headMiniBandBassCarrierUpperRidge,
  headMiniBandBassCarrierLowerCrest,
  headMiniBandBassCarrierMidCrest,
  headMiniBandBassCarrierUpperCrest,
  headMiniBandBassCarrierSubApex,
  headMiniBandBassCarrierApex
]

lemma bandForallBassCarrier :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysBassCarrier bandSpecsBassCarrier :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierSubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierSubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandBassCarrierApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def bandSpecsLowerCarrier : List (ℕ × ℕ) := [
  (120, 1), (121, 1), (122, 1), (123, 1), (124, 1), (125, 1), (126, 1), (127, 1), (128, 1), (129, 1), (130, 1), (131, 1), (132, 1), (133, 1), (134, 1), (135, 1), (136, 1), (137, 1), (138, 1), (139, 1), (140, 1), (141, 1), (142, 1), (143, 1), (144, 1), (145, 1), (146, 1), (147, 1), (148, 1), (149, 1)
]

def bandPolysLowerCarrier : List ℕ := [
  headMiniBandLowerCarrierSubFloor,
  headMiniBandLowerCarrierFloor,
  headMiniBandLowerCarrierUpperFloor,
  headMiniBandLowerCarrierLowestBase,
  headMiniBandLowerCarrierLowerBase,
  headMiniBandLowerCarrierMidBase,
  headMiniBandLowerCarrierUpperBase,
  headMiniBandLowerCarrierHighestBase,
  headMiniBandLowerCarrierLowerStep,
  headMiniBandLowerCarrierUpperStep,
  headMiniBandLowerCarrierLowerFlank,
  headMiniBandLowerCarrierMidFlank,
  headMiniBandLowerCarrierUpperFlank,
  headMiniBandLowerCarrierPreCore,
  headMiniBandLowerCarrierLowerCore,
  headMiniBandLowerCarrierCore,
  headMiniBandLowerCarrierUpperCore,
  headMiniBandLowerCarrierPostCore,
  headMiniBandLowerCarrierInnerShelf,
  headMiniBandLowerCarrierOuterShelf,
  headMiniBandLowerCarrierLowerShoulder,
  headMiniBandLowerCarrierMidShoulder,
  headMiniBandLowerCarrierUpperShoulder,
  headMiniBandLowerCarrierLowerRidge,
  headMiniBandLowerCarrierUpperRidge,
  headMiniBandLowerCarrierLowerCrest,
  headMiniBandLowerCarrierMidCrest,
  headMiniBandLowerCarrierUpperCrest,
  headMiniBandLowerCarrierSubApex,
  headMiniBandLowerCarrierApex
]

lemma bandForallLowerCarrier :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysLowerCarrier bandSpecsLowerCarrier :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierSubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierSubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandLowerCarrierApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def bandSpecsSubMidCarrier : List (ℕ × ℕ) := [
  (150, 1), (151, 1), (152, 1), (153, 1), (154, 1), (155, 1), (156, 1), (157, 1), (158, 1), (159, 1), (160, 1), (161, 1), (162, 1), (163, 1), (164, 1), (165, 1), (166, 1), (167, 1), (168, 1), (169, 1), (170, 1), (171, 1), (172, 1), (173, 1), (174, 1), (175, 1), (176, 1), (177, 1), (178, 1), (179, 1)
]

def bandPolysSubMidCarrier : List ℕ := [
  headMiniBandSubMidCarrierSubFloor,
  headMiniBandSubMidCarrierFloor,
  headMiniBandSubMidCarrierUpperFloor,
  headMiniBandSubMidCarrierLowestBase,
  headMiniBandSubMidCarrierLowerBase,
  headMiniBandSubMidCarrierMidBase,
  headMiniBandSubMidCarrierUpperBase,
  headMiniBandSubMidCarrierHighestBase,
  headMiniBandSubMidCarrierLowerStep,
  headMiniBandSubMidCarrierUpperStep,
  headMiniBandSubMidCarrierLowerFlank,
  headMiniBandSubMidCarrierMidFlank,
  headMiniBandSubMidCarrierUpperFlank,
  headMiniBandSubMidCarrierPreCore,
  headMiniBandSubMidCarrierLowerCore,
  headMiniBandSubMidCarrierCore,
  headMiniBandSubMidCarrierUpperCore,
  headMiniBandSubMidCarrierPostCore,
  headMiniBandSubMidCarrierInnerShelf,
  headMiniBandSubMidCarrierOuterShelf,
  headMiniBandSubMidCarrierLowerShoulder,
  headMiniBandSubMidCarrierMidShoulder,
  headMiniBandSubMidCarrierUpperShoulder,
  headMiniBandSubMidCarrierLowerRidge,
  headMiniBandSubMidCarrierUpperRidge,
  headMiniBandSubMidCarrierLowerCrest,
  headMiniBandSubMidCarrierMidCrest,
  headMiniBandSubMidCarrierUpperCrest,
  headMiniBandSubMidCarrierSubApex,
  headMiniBandSubMidCarrierApex
]

lemma bandForallSubMidCarrier :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysSubMidCarrier bandSpecsSubMidCarrier :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierSubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierSubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSubMidCarrierApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def bandSpecsCentralCarrier : List (ℕ × ℕ) := [
  (180, 1), (181, 1), (182, 1), (183, 1), (184, 1), (185, 1), (186, 1), (187, 1), (188, 1), (189, 1), (190, 1), (191, 1), (192, 1), (193, 1), (194, 1), (195, 1), (196, 1), (197, 1), (198, 1), (199, 1), (200, 1), (201, 1), (202, 1), (203, 1), (204, 1), (205, 1), (206, 1), (207, 1), (208, 1), (209, 1)
]

def bandPolysCentralCarrier : List ℕ := [
  headMiniBandCentralCarrierSubFloor,
  headMiniBandCentralCarrierFloor,
  headMiniBandCentralCarrierUpperFloor,
  headMiniBandCentralCarrierLowestBase,
  headMiniBandCentralCarrierLowerBase,
  headMiniBandCentralCarrierMidBase,
  headMiniBandCentralCarrierUpperBase,
  headMiniBandCentralCarrierHighestBase,
  headMiniBandCentralCarrierLowerStep,
  headMiniBandCentralCarrierUpperStep,
  headMiniBandCentralCarrierLowerFlank,
  headMiniBandCentralCarrierMidFlank,
  headMiniBandCentralCarrierUpperFlank,
  headMiniBandCentralCarrierPreCore,
  headMiniBandCentralCarrierLowerCore,
  headMiniBandCentralCarrierCore,
  headMiniBandCentralCarrierUpperCore,
  headMiniBandCentralCarrierPostCore,
  headMiniBandCentralCarrierInnerShelf,
  headMiniBandCentralCarrierOuterShelf,
  headMiniBandCentralCarrierLowerShoulder,
  headMiniBandCentralCarrierMidShoulder,
  headMiniBandCentralCarrierUpperShoulder,
  headMiniBandCentralCarrierLowerRidge,
  headMiniBandCentralCarrierUpperRidge,
  headMiniBandCentralCarrierLowerCrest,
  headMiniBandCentralCarrierMidCrest,
  headMiniBandCentralCarrierUpperCrest,
  headMiniBandCentralCarrierSubApex,
  headMiniBandCentralCarrierApex
]

lemma bandForallCentralCarrier :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysCentralCarrier bandSpecsCentralCarrier :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierSubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierSubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandCentralCarrierApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def bandSpecsSuperMidCarrier : List (ℕ × ℕ) := [
  (210, 1), (211, 1), (212, 1), (213, 1), (214, 1), (215, 1), (216, 1), (217, 1), (218, 1), (219, 1), (220, 1), (221, 1), (222, 1), (223, 1), (224, 1), (225, 1), (226, 1), (227, 1), (228, 1), (229, 1), (230, 1), (231, 1), (232, 1), (233, 1), (234, 1), (235, 1), (236, 1), (237, 1), (238, 1), (239, 1)
]

def bandPolysSuperMidCarrier : List ℕ := [
  headMiniBandSuperMidCarrierSubFloor,
  headMiniBandSuperMidCarrierFloor,
  headMiniBandSuperMidCarrierUpperFloor,
  headMiniBandSuperMidCarrierLowestBase,
  headMiniBandSuperMidCarrierLowerBase,
  headMiniBandSuperMidCarrierMidBase,
  headMiniBandSuperMidCarrierUpperBase,
  headMiniBandSuperMidCarrierHighestBase,
  headMiniBandSuperMidCarrierLowerStep,
  headMiniBandSuperMidCarrierUpperStep,
  headMiniBandSuperMidCarrierLowerFlank,
  headMiniBandSuperMidCarrierMidFlank,
  headMiniBandSuperMidCarrierUpperFlank,
  headMiniBandSuperMidCarrierPreCore,
  headMiniBandSuperMidCarrierLowerCore,
  headMiniBandSuperMidCarrierCore,
  headMiniBandSuperMidCarrierUpperCore,
  headMiniBandSuperMidCarrierPostCore,
  headMiniBandSuperMidCarrierInnerShelf,
  headMiniBandSuperMidCarrierOuterShelf,
  headMiniBandSuperMidCarrierLowerShoulder,
  headMiniBandSuperMidCarrierMidShoulder,
  headMiniBandSuperMidCarrierUpperShoulder,
  headMiniBandSuperMidCarrierLowerRidge,
  headMiniBandSuperMidCarrierUpperRidge,
  headMiniBandSuperMidCarrierLowerCrest,
  headMiniBandSuperMidCarrierMidCrest,
  headMiniBandSuperMidCarrierUpperCrest,
  headMiniBandSuperMidCarrierSubApex,
  headMiniBandSuperMidCarrierApex
]

lemma bandForallSuperMidCarrier :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysSuperMidCarrier bandSpecsSuperMidCarrier :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierSubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierSubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandSuperMidCarrierApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def bandSpecsUpperCarrier : List (ℕ × ℕ) := [
  (240, 1), (241, 1), (242, 1), (243, 1), (244, 1), (245, 1), (246, 1), (247, 1), (248, 1), (249, 1), (250, 1), (251, 1), (252, 1), (253, 1), (254, 1), (255, 1), (256, 1), (257, 1), (258, 1), (259, 1), (260, 1), (261, 1), (262, 1), (263, 1), (264, 1), (265, 1), (266, 1), (267, 1), (268, 1), (269, 1)
]

def bandPolysUpperCarrier : List ℕ := [
  headMiniBandUpperCarrierSubFloor,
  headMiniBandUpperCarrierFloor,
  headMiniBandUpperCarrierUpperFloor,
  headMiniBandUpperCarrierLowestBase,
  headMiniBandUpperCarrierLowerBase,
  headMiniBandUpperCarrierMidBase,
  headMiniBandUpperCarrierUpperBase,
  headMiniBandUpperCarrierHighestBase,
  headMiniBandUpperCarrierLowerStep,
  headMiniBandUpperCarrierUpperStep,
  headMiniBandUpperCarrierLowerFlank,
  headMiniBandUpperCarrierMidFlank,
  headMiniBandUpperCarrierUpperFlank,
  headMiniBandUpperCarrierPreCore,
  headMiniBandUpperCarrierLowerCore,
  headMiniBandUpperCarrierCore,
  headMiniBandUpperCarrierUpperCore,
  headMiniBandUpperCarrierPostCore,
  headMiniBandUpperCarrierInnerShelf,
  headMiniBandUpperCarrierOuterShelf,
  headMiniBandUpperCarrierLowerShoulder,
  headMiniBandUpperCarrierMidShoulder,
  headMiniBandUpperCarrierUpperShoulder,
  headMiniBandUpperCarrierLowerRidge,
  headMiniBandUpperCarrierUpperRidge,
  headMiniBandUpperCarrierLowerCrest,
  headMiniBandUpperCarrierMidCrest,
  headMiniBandUpperCarrierUpperCrest,
  headMiniBandUpperCarrierSubApex,
  headMiniBandUpperCarrierApex
]

lemma bandForallUpperCarrier :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysUpperCarrier bandSpecsUpperCarrier :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierSubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierSubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandUpperCarrierApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def bandSpecsHarmonicCrest : List (ℕ × ℕ) := [
  (270, 1), (271, 1), (272, 1), (273, 1), (274, 1), (275, 1), (276, 1), (277, 1), (278, 1), (279, 1), (280, 1), (281, 1), (282, 1), (283, 1), (284, 1), (285, 1), (286, 1), (287, 1), (288, 1), (289, 1), (290, 1), (291, 1), (292, 1), (293, 1), (294, 1), (295, 1), (296, 1), (297, 1), (298, 1), (299, 1)
]

def bandPolysHarmonicCrest : List ℕ := [
  headMiniBandHarmonicCrestSubFloor,
  headMiniBandHarmonicCrestFloor,
  headMiniBandHarmonicCrestUpperFloor,
  headMiniBandHarmonicCrestLowestBase,
  headMiniBandHarmonicCrestLowerBase,
  headMiniBandHarmonicCrestMidBase,
  headMiniBandHarmonicCrestUpperBase,
  headMiniBandHarmonicCrestHighestBase,
  headMiniBandHarmonicCrestLowerStep,
  headMiniBandHarmonicCrestUpperStep,
  headMiniBandHarmonicCrestLowerFlank,
  headMiniBandHarmonicCrestMidFlank,
  headMiniBandHarmonicCrestUpperFlank,
  headMiniBandHarmonicCrestPreCore,
  headMiniBandHarmonicCrestLowerCore,
  headMiniBandHarmonicCrestCore,
  headMiniBandHarmonicCrestUpperCore,
  headMiniBandHarmonicCrestPostCore,
  headMiniBandHarmonicCrestInnerShelf,
  headMiniBandHarmonicCrestOuterShelf,
  headMiniBandHarmonicCrestLowerShoulder,
  headMiniBandHarmonicCrestMidShoulder,
  headMiniBandHarmonicCrestUpperShoulder,
  headMiniBandHarmonicCrestLowerRidge,
  headMiniBandHarmonicCrestUpperRidge,
  headMiniBandHarmonicCrestLowerCrest,
  headMiniBandHarmonicCrestMidCrest,
  headMiniBandHarmonicCrestUpperCrest,
  headMiniBandHarmonicCrestSubApex,
  headMiniBandHarmonicCrestApex
]

lemma bandForallHarmonicCrest :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysHarmonicCrest bandSpecsHarmonicCrest :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestSubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestSubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHarmonicCrestApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def bandSpecsOvertoneShelf : List (ℕ × ℕ) := [
  (300, 1), (301, 1), (302, 1), (303, 1), (304, 1), (305, 1), (306, 1), (307, 1), (308, 1), (309, 1), (310, 1), (311, 1), (312, 1), (313, 1), (314, 1), (315, 1), (316, 1), (317, 1), (318, 1), (319, 1), (320, 1), (321, 1), (322, 1), (323, 2), (325, 2), (327, 2), (329, 2), (331, 2), (333, 2), (335, 2)
]

def bandPolysOvertoneShelf : List ℕ := [
  headMiniBandOvertoneShelfSubFloor,
  headMiniBandOvertoneShelfFloor,
  headMiniBandOvertoneShelfUpperFloor,
  headMiniBandOvertoneShelfLowestBase,
  headMiniBandOvertoneShelfLowerBase,
  headMiniBandOvertoneShelfMidBase,
  headMiniBandOvertoneShelfUpperBase,
  headMiniBandOvertoneShelfHighestBase,
  headMiniBandOvertoneShelfLowerStep,
  headMiniBandOvertoneShelfUpperStep,
  headMiniBandOvertoneShelfLowerFlank,
  headMiniBandOvertoneShelfMidFlank,
  headMiniBandOvertoneShelfUpperFlank,
  headMiniBandOvertoneShelfPreCore,
  headMiniBandOvertoneShelfLowerCore,
  headMiniBandOvertoneShelfCore,
  headMiniBandOvertoneShelfUpperCore,
  headMiniBandOvertoneShelfPostCore,
  headMiniBandOvertoneShelfInnerShelf,
  headMiniBandOvertoneShelfOuterShelf,
  headMiniBandOvertoneShelfLowerShoulder,
  headMiniBandOvertoneShelfMidShoulder,
  headMiniBandOvertoneShelfUpperShoulder,
  headMiniBandOvertoneShelfLowerRidge,
  headMiniBandOvertoneShelfUpperRidge,
  headMiniBandOvertoneShelfLowerCrest,
  headMiniBandOvertoneShelfMidCrest,
  headMiniBandOvertoneShelfUpperCrest,
  headMiniBandOvertoneShelfSubApex,
  headMiniBandOvertoneShelfApex
]

lemma bandForallOvertoneShelf :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysOvertoneShelf bandSpecsOvertoneShelf :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfSubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfSubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandOvertoneShelfApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def bandSpecsHighFrequency : List (ℕ × ℕ) := [
  (337, 2), (339, 2), (341, 2), (343, 2), (345, 2), (347, 2), (349, 2), (351, 2), (353, 2), (355, 2), (357, 2), (359, 2), (361, 2), (363, 2), (365, 2), (367, 2), (369, 2), (371, 2), (373, 2), (375, 2), (377, 2), (379, 2), (381, 2), (383, 2), (385, 2), (387, 2), (389, 2), (391, 2), (393, 2), (395, 2)
]

def bandPolysHighFrequency : List ℕ := [
  headMiniBandHighFrequencySubFloor,
  headMiniBandHighFrequencyFloor,
  headMiniBandHighFrequencyUpperFloor,
  headMiniBandHighFrequencyLowestBase,
  headMiniBandHighFrequencyLowerBase,
  headMiniBandHighFrequencyMidBase,
  headMiniBandHighFrequencyUpperBase,
  headMiniBandHighFrequencyHighestBase,
  headMiniBandHighFrequencyLowerStep,
  headMiniBandHighFrequencyUpperStep,
  headMiniBandHighFrequencyLowerFlank,
  headMiniBandHighFrequencyMidFlank,
  headMiniBandHighFrequencyUpperFlank,
  headMiniBandHighFrequencyPreCore,
  headMiniBandHighFrequencyLowerCore,
  headMiniBandHighFrequencyCore,
  headMiniBandHighFrequencyUpperCore,
  headMiniBandHighFrequencyPostCore,
  headMiniBandHighFrequencyInnerShelf,
  headMiniBandHighFrequencyOuterShelf,
  headMiniBandHighFrequencyLowerShoulder,
  headMiniBandHighFrequencyMidShoulder,
  headMiniBandHighFrequencyUpperShoulder,
  headMiniBandHighFrequencyLowerRidge,
  headMiniBandHighFrequencyUpperRidge,
  headMiniBandHighFrequencyLowerCrest,
  headMiniBandHighFrequencyMidCrest,
  headMiniBandHighFrequencyUpperCrest,
  headMiniBandHighFrequencySubApex,
  headMiniBandHighFrequencyApex
]

lemma bandForallHighFrequency :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysHighFrequency bandSpecsHighFrequency :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencySubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencySubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandHighFrequencyApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def bandSpecsNearCutoff : List (ℕ × ℕ) := [
  (397, 2), (399, 2), (401, 2), (403, 2), (405, 2), (407, 2), (409, 2), (411, 2), (413, 2), (415, 2), (417, 2), (419, 2), (421, 2), (423, 2), (425, 2), (427, 3), (430, 3), (433, 3), (436, 3), (439, 3), (442, 3), (445, 3), (448, 3), (451, 3), (454, 3), (457, 3), (460, 3), (463, 3), (466, 3), (469, 3)
]

def bandPolysNearCutoff : List ℕ := [
  headMiniBandNearCutoffSubFloor,
  headMiniBandNearCutoffFloor,
  headMiniBandNearCutoffUpperFloor,
  headMiniBandNearCutoffLowestBase,
  headMiniBandNearCutoffLowerBase,
  headMiniBandNearCutoffMidBase,
  headMiniBandNearCutoffUpperBase,
  headMiniBandNearCutoffHighestBase,
  headMiniBandNearCutoffLowerStep,
  headMiniBandNearCutoffUpperStep,
  headMiniBandNearCutoffLowerFlank,
  headMiniBandNearCutoffMidFlank,
  headMiniBandNearCutoffUpperFlank,
  headMiniBandNearCutoffPreCore,
  headMiniBandNearCutoffLowerCore,
  headMiniBandNearCutoffCore,
  headMiniBandNearCutoffUpperCore,
  headMiniBandNearCutoffPostCore,
  headMiniBandNearCutoffInnerShelf,
  headMiniBandNearCutoffOuterShelf,
  headMiniBandNearCutoffLowerShoulder,
  headMiniBandNearCutoffMidShoulder,
  headMiniBandNearCutoffUpperShoulder,
  headMiniBandNearCutoffLowerRidge,
  headMiniBandNearCutoffUpperRidge,
  headMiniBandNearCutoffLowerCrest,
  headMiniBandNearCutoffMidCrest,
  headMiniBandNearCutoffUpperCrest,
  headMiniBandNearCutoffSubApex,
  headMiniBandNearCutoffApex
]

lemma bandForallNearCutoff :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysNearCutoff bandSpecsNearCutoff :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffSubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffSubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandNearCutoffApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def bandSpecsEvanescentTail : List (ℕ × ℕ) := [
  (472, 3), (475, 3), (478, 4), (482, 4), (486, 4), (490, 4), (494, 4), (498, 4), (502, 4), (506, 4), (510, 5), (515, 5), (520, 5), (525, 5), (530, 6), (536, 6), (542, 7), (549, 7), (556, 8), (564, 9), (573, 10), (583, 10), (593, 10), (603, 10), (613, 10), (623, 6), (629, 1), (630, 1), (631, 1), (632, 1)
]

def bandPolysEvanescentTail : List ℕ := [
  headMiniBandEvanescentTailSubFloor,
  headMiniBandEvanescentTailFloor,
  headMiniBandEvanescentTailUpperFloor,
  headMiniBandEvanescentTailLowestBase,
  headMiniBandEvanescentTailLowerBase,
  headMiniBandEvanescentTailMidBase,
  headMiniBandEvanescentTailUpperBase,
  headMiniBandEvanescentTailHighestBase,
  headMiniBandEvanescentTailLowerStep,
  headMiniBandEvanescentTailUpperStep,
  headMiniBandEvanescentTailLowerFlank,
  headMiniBandEvanescentTailMidFlank,
  headMiniBandEvanescentTailUpperFlank,
  headMiniBandEvanescentTailPreCore,
  headMiniBandEvanescentTailLowerCore,
  headMiniBandEvanescentTailCore,
  headMiniBandEvanescentTailUpperCore,
  headMiniBandEvanescentTailPostCore,
  headMiniBandEvanescentTailInnerShelf,
  headMiniBandEvanescentTailOuterShelf,
  headMiniBandEvanescentTailLowerShoulder,
  headMiniBandEvanescentTailMidShoulder,
  headMiniBandEvanescentTailUpperShoulder,
  headMiniBandEvanescentTailLowerRidge,
  headMiniBandEvanescentTailUpperRidge,
  headMiniBandEvanescentTailLowerCrest,
  headMiniBandEvanescentTailMidCrest,
  headMiniBandEvanescentTailUpperCrest,
  headMiniBandEvanescentTailSubApex,
  headMiniBandEvanescentTailApex
]

lemma bandForallEvanescentTail :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      bandPolysEvanescentTail bandSpecsEvanescentTail :=
  (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailSubFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailUpperFloor_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailLowestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailLowerBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailMidBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailUpperBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailHighestBase_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailLowerStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailUpperStep_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailLowerFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailMidFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailUpperFlank_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailPreCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailLowerCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailUpperCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailPostCore_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailInnerShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailOuterShelf_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailLowerShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailMidShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailUpperShoulder_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailLowerRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailUpperRidge_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailLowerCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailMidCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailUpperCrest_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailSubApex_ok)
    (List.Forall₂.cons (packedMod_of_miniBand_beq (by decide) headMiniBandEvanescentTailApex_ok)
    List.Forall₂.nil))))))))))))))))))))))))))))))

def miniBandSpecs : List (ℕ × ℕ) :=
  bandSpecsFundamental ++
  bandSpecsSubharmonic ++
  bandSpecsInfrasonic ++
  bandSpecsBassCarrier ++
  bandSpecsLowerCarrier ++
  bandSpecsSubMidCarrier ++
  bandSpecsCentralCarrier ++
  bandSpecsSuperMidCarrier ++
  bandSpecsUpperCarrier ++
  bandSpecsHarmonicCrest ++
  bandSpecsOvertoneShelf ++
  bandSpecsHighFrequency ++
  bandSpecsNearCutoff ++
  bandSpecsEvanescentTail

lemma allHeadMiniBandPolys_eq_append :
    allHeadMiniBandPolys =
  bandPolysFundamental ++
  bandPolysSubharmonic ++
  bandPolysInfrasonic ++
  bandPolysBassCarrier ++
  bandPolysLowerCarrier ++
  bandPolysSubMidCarrier ++
  bandPolysCentralCarrier ++
  bandPolysSuperMidCarrier ++
  bandPolysUpperCarrier ++
  bandPolysHarmonicCrest ++
  bandPolysOvertoneShelf ++
  bandPolysHighFrequency ++
  bandPolysNearCutoff ++
  bandPolysEvanescentTail := rfl

lemma forallTwo_append {α β : Type*} {R : α → β → Prop} :
    ∀ {xsA xsB : List α} {ysA ysB : List β},
      List.Forall₂ R xsA ysA → List.Forall₂ R xsB ysB →
      List.Forall₂ R (xsA ++ xsB) (ysA ++ ysB)
  | [], _, [], _, List.Forall₂.nil, hB => hB
  | _ :: _, _, _ :: _, _, List.Forall₂.cons h hd, hB =>
      List.Forall₂.cons h (forallTwo_append hd hB)

lemma allHeadMiniBandPolys_forall_packedMod :
    List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2))
      allHeadMiniBandPolys miniBandSpecs := by
  rw [allHeadMiniBandPolys_eq_append]
  unfold miniBandSpecs
  exact (forallTwo_append (forallTwo_append (forallTwo_append (forallTwo_append (forallTwo_append (forallTwo_append (forallTwo_append (forallTwo_append (forallTwo_append (forallTwo_append (forallTwo_append (forallTwo_append (forallTwo_append bandForallFundamental bandForallSubharmonic) bandForallInfrasonic) bandForallBassCarrier) bandForallLowerCarrier) bandForallSubMidCarrier) bandForallCentralCarrier) bandForallSuperMidCarrier) bandForallUpperCarrier) bandForallHarmonicCrest) bandForallOvertoneShelf) bandForallHighFrequency) bandForallNearCutoff) bandForallEvanescentTail)

def isContiguousSpecs : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], cur, hi => cur == hi
  | (nLo, cnt) :: rest, cur, hi =>
      (nLo == cur) && decide (cur + cnt ≤ hi) && isContiguousSpecs rest (cur + cnt) hi

lemma miniBandSpecs_contiguous : isContiguousSpecs miniBandSpecs 0 633 = true := by
  decide

lemma miniBandSpecs_length : miniBandSpecs.length = 420 := by
  decide

lemma mem_le_of_isContiguousSpecs :
    ∀ (specs : List (ℕ × ℕ)) (cur hi : ℕ),
      isContiguousSpecs specs cur hi = true →
      ∀ sc ∈ specs, sc.1 + sc.2 ≤ hi
  | [], _, _, _, _, hmem => by simp at hmem
  | (nLo, cnt) :: rest, cur, hi, h, sc, hmem => by
      simp only [isContiguousSpecs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hle⟩, hrest⟩
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hmem_rest
      · exact hle
      · exact mem_le_of_isContiguousSpecs rest (nLo + cnt) hi hrest sc hmem_rest

lemma list_sum_range_of_isContiguousSpecs {α : Type*} [AddCommMonoid α] (g : ℕ → α) :
    ∀ (specs : List (ℕ × ℕ)) (cur hi : ℕ),
      isContiguousSpecs specs cur hi = true →
      (specs.map (fun sc => ∑ r ∈ Finset.range sc.2, g (sc.1 + r))).sum =
        ∑ n ∈ Finset.Ico cur hi, g n
  | [], cur, hi, h => by
      simp only [isContiguousSpecs, beq_iff_eq] at h
      subst h
      simp
  | (nLo, cnt) :: rest, cur, hi, h => by
      simp only [isContiguousSpecs, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rcases h with ⟨⟨rfl, hle⟩, hrest⟩
      simp only [List.map_cons, List.sum_cons]
      rw [list_sum_range_of_isContiguousSpecs g rest (nLo + cnt) hi hrest]
      have hhead : (∑ r ∈ Finset.range cnt, g (nLo + r)) =
          ∑ n ∈ Finset.Ico nLo (nLo + cnt), g n := by
        refine Finset.sum_bij (fun r _ => nLo + r) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_range] at hr; rw [Finset.mem_Ico]; omega_safe
        · intro rA _ rB _ heq; omega_safe
        · intro n hn; rw [Finset.mem_Ico] at hn
          exact ⟨n - nLo, Finset.mem_range.mpr (by omega_safe), by omega_safe⟩
        · intro _ _; rfl
      rw [hhead]
      have hunion : Finset.Ico nLo hi = Finset.Ico nLo (nLo + cnt) ∪ Finset.Ico (nLo + cnt) hi := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega_safe
      rw [hunion, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro x h1 h2
        rw [Finset.mem_Ico] at h1 h2; omega_safe)]

lemma list_sum_finset_sum {ι α : Type*} [AddCommMonoid α] (l : List ι) (S : Finset ℕ)
    (F : ι → ℕ → α) :
    (l.map (fun x => ∑ a ∈ S, F x a)).sum = ∑ a ∈ S, (l.map (fun x => F x a)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]

lemma list_sum_map_add {ι α : Type*} [AddCommMonoid α] (l : List ι) (A B : ι → α) :
    (l.map (fun x => A x + B x)).sum = (l.map A).sum + (l.map B).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ac_rfl

lemma list_sum_map_sub {ι α : Type*} [CommRing α] (l : List ι) (A B : ι → α) :
    (l.map (fun x => A x - B x)).sum = (l.map A).sum - (l.map B).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

lemma list_sum_map_mul_left {ι α : Type*} [Semiring α] (l : List ι) (c : α) (A : ι → α) :
    (l.map (fun x => c * A x)).sum = c * (l.map A).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add]

lemma list_sum_map_mul_right {ι α : Type*} [Semiring α] (l : List ι) (c : α) (A : ι → α) :
    (l.map (fun x => A x * c)).sum = (l.map A).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul]

lemma list_sum_map_div {ι : Type*} (l : List ι) (c : ℝ) (A : ι → ℝ) :
    (l.map (fun x => A x / c)).sum = (l.map A).sum / c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_div]

lemma list_sum_map_const {ι : Type*} (l : List ι) (c : ℝ) :
    (l.map (fun _ => c)).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      push_cast; ring

lemma list_sum_le_sum {ι : Type*} (l : List ι) (A B : ι → ℝ)
    (h : ∀ x ∈ l, A x ≤ B x) :
    (l.map A).sum ≤ (l.map B).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

lemma list_sum_poly_coeff (ps : List (Polynomial ℝ)) (k : ℕ) :
    ps.sum.coeff k = (ps.map (fun P => P.coeff k)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simp only [List.sum_cons, List.map_cons, Polynomial.coeff_add, ih]

lemma seqTruncNorm_list_sum_le {ι : Type*} (l : List ι) (K : ℕ) (F : ι → ℕ → ℝ) :
    seqTruncNorm K (fun k => (l.map (fun x => F x k)).sum) ≤
      (l.map (fun x => seqTruncNorm K (F x))).sum := by
  induction l with
  | nil =>
      simp [seqTruncNorm]
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (seqTruncNorm_add_le K _ _).trans (add_le_add (le_refl _) ih)

lemma exactMiniBandPoly_sum_specs :
    (miniBandSpecs.map (fun sc => exactMiniBandPoly sc.1 sc.2)).sum =
      exactMiniBandPoly 0 633 := by
  have hBandO : ∀ a : ℕ,
      (miniBandSpecs.map (fun sc => exactBandPolyOdd sc.1 sc.2 a)).sum =
        exactBandPolyOdd 0 633 a := by
    intro a
    unfold exactBandPolyOdd
    rw [list_sum_range_of_isContiguousSpecs
      (fun nA => Polynomial.C (outerOddMatrix a nA) *
        ∑ q ∈ Finset.range 104, Polynomial.C (outerUoCoeff a q) * exactRowVecOdd nA q)
      miniBandSpecs 0 633 miniBandSpecs_contiguous, Nat.Ico_zero_eq_range]
    simp only [zero_add]
  have hBandE : ∀ a : ℕ,
      (miniBandSpecs.map (fun sc => exactBandPolyEven sc.1 sc.2 a)).sum =
        exactBandPolyEven 0 633 a := by
    intro a
    unfold exactBandPolyEven
    rw [list_sum_range_of_isContiguousSpecs
      (fun nA => Polynomial.C (outerEvenMatrix a nA) *
        ∑ q ∈ Finset.range 104, Polynomial.C (outerUeCoeff a q) * exactRowVecEven nA q)
      miniBandSpecs 0 633 miniBandSpecs_contiguous, Nat.Ico_zero_eq_range]
    simp only [zero_add]
  unfold exactMiniBandPoly
  rw [list_sum_finset_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [list_sum_map_mul_left, list_sum_map_sub, list_sum_map_mul_right, list_sum_map_mul_right,
      hBandO a, hBandE a]

/-- Global `2^108`-scaled integer polynomial sum across all `420` spectral mini-bands. -/
def totalMiniBandIntSeq (k : ℕ) : ℤ :=
  (miniBandSpecs.map (fun sc => miniBandIntSeq sc.1 sc.2 k)).sum

lemma totalMiniBand_truncNorm_err_le :
    seqTruncNorm 1472
      (fun k => (totalMiniBandIntSeq k : ℝ) / (2 : ℝ) ^ 108 -
        (exactMiniBandPoly 0 633).coeff k) ≤
      1116000000 / (2 : ℝ) ^ 54 := by
  have hid : ∀ k,
      (totalMiniBandIntSeq k : ℝ) / (2 : ℝ) ^ 108 - (exactMiniBandPoly 0 633).coeff k =
      (miniBandSpecs.map (fun sc =>
        (miniBandIntSeq sc.1 sc.2 k : ℝ) / (2 : ℝ) ^ 108 -
          (exactMiniBandPoly sc.1 sc.2).coeff k)).sum := by
    intro k
    rw [← exactMiniBandPoly_sum_specs, list_sum_poly_coeff, list_sum_map_sub, list_sum_map_div]
    unfold totalMiniBandIntSeq
    congr 2
    induction miniBandSpecs with
    | nil => simp
    | cons sc scs ih => simp [ih]
  simp_rw [hid]
  refine (seqTruncNorm_list_sum_le miniBandSpecs 1472 _).trans ?_
  have hper_band : ∀ sc ∈ miniBandSpecs,
      seqTruncNorm 1472
        (fun k => (miniBandIntSeq sc.1 sc.2 k : ℝ) / (2 : ℝ) ^ 108 -
          (exactMiniBandPoly sc.1 sc.2).coeff k) ≤
      (2171000 + ∑ r ∈ Finset.range sc.2, rowErrCharge (sc.1 + r)) / (2 : ℝ) ^ 54 :=
    fun sc hsc =>
      miniBand_truncNorm_err_le
        (mem_le_of_isContiguousSpecs miniBandSpecs 0 633 miniBandSpecs_contiguous sc hsc)
  refine (list_sum_le_sum miniBandSpecs _ _ hper_band).trans ?_
  rw [list_sum_map_div, list_sum_map_add, list_sum_map_const, miniBandSpecs_length,
      list_sum_range_of_isContiguousSpecs rowErrCharge miniBandSpecs 0 633 miniBandSpecs_contiguous,
      Nat.Ico_zero_eq_range]
  have hrow := sum_rowErrCharge_le
  have hdiv : (0 : ℝ) < (2 : ℝ) ^ 54 := by positivity
  rw [div_le_div_iff_of_pos_right hdiv]
  push_cast
  linarith

lemma totalMiniBandIntSeq_abs_lt {k : ℕ} (hk : k < 1472) :
    |totalMiniBandIntSeq k| < ((2 ^ 127 : ℕ) : ℤ) := by
  have herr_k : |(totalMiniBandIntSeq k : ℝ) / (2 : ℝ) ^ 108 -
      (exactMiniBandPoly 0 633).coeff k| ≤ 1116000000 / (2 : ℝ) ^ 54 :=
    (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk)).trans
      totalMiniBand_truncNorm_err_le
  have hexact_k : |(exactMiniBandPoly 0 633).coeff k| ≤ 480 :=
    (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hk)).trans
      exactMiniBandPoly_full_truncNorm_le
  have htri : |(totalMiniBandIntSeq k : ℝ) / (2 : ℝ) ^ 108| ≤ 481 := by
    have h1 := abs_add_le
      ((totalMiniBandIntSeq k : ℝ) / (2 : ℝ) ^ 108 - (exactMiniBandPoly 0 633).coeff k)
      ((exactMiniBandPoly 0 633).coeff k)
    rw [sub_add_cancel] at h1
    have hsmall : (1116000000 : ℝ) / (2 : ℝ) ^ 54 ≤ 1 := by norm_num
    linarith
  have hcast_lt : |(totalMiniBandIntSeq k : ℝ)| < (((2 ^ 127 : ℕ) : ℤ) : ℝ) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 108),
        div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 108)] at htri
    have hnum : (481 : ℝ) * (2 : ℝ) ^ 108 < (((2 ^ 127 : ℕ) : ℤ) : ℝ) := by norm_num
    linarith
  rw [← Int.cast_abs] at hcast_lt
  exact_mod_cast hcast_lt

lemma sumMod_packedMod :
    ∀ (ps : List ℕ) (scs : List (ℕ × ℕ)) (acc : ℕ) (cAcc : ℕ → ℤ),
      List.Forall₂ (fun p (sc : ℕ × ℕ) => PackedMod 1472 p (miniBandIntSeq sc.1 sc.2)) ps scs →
      PackedMod 1472 acc cAcc →
      PackedMod 1472 (sumMod128Strict ((1 <<< (1472 * 128)) - 1) ps acc)
        (fun k => cAcc k + (scs.map (fun sc => miniBandIntSeq sc.1 sc.2 k)).sum) := by
  intro ps scs acc cAcc hfor hacc
  induction hfor generalizing acc cAcc with
  | nil =>
      simp only [sumMod128Strict, List.map_nil, List.sum_nil, add_zero]
      exact hacc
  | @cons p sc ps scs hp _ ih =>
      simp only [sumMod128Strict, withStrictNat_eq, List.map_cons, List.sum_cons]
      have hmask : (1 <<< (1472 * 128)) - 1 = 2 ^ (1472 * 128) - 1 := by
        rw [Nat.shiftLeft_eq, one_mul]
      have hstep : PackedMod 1472 ((acc + p) &&& ((1 <<< (1472 * 128)) - 1))
          (fun k => cAcc k + miniBandIntSeq sc.1 sc.2 k) := by
        rw [hmask]
        exact packedMod_mask (packedMod_add hacc hp)
      exact packedMod_congr (ih _ _ hstep) (fun _ _ => by ring)

lemma list_range_succ_eq_zero_cons :
    ∀ n : ℕ, List.range (n + 1) = 0 :: (List.range n).map (· + 1)
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, list_range_succ_eq_zero_cons n]
      simp [List.range_succ]

lemma list_map_range_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ n : ℕ, ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j
  | 0 => by simp
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ,
          list_map_range_sum f n]
      simp

lemma sumTailAbsInt_eq :
    ∀ (cs : List ℤ) (acc : ℕ),
      sumTailAbsInt cs acc = acc + (cs.map Int.natAbs).sum
  | [], acc => by simp [sumTailAbsInt]
  | c :: cs, acc => by
      simp only [sumTailAbsInt, withStrictNat_eq, List.map_cons, List.sum_cons]
      rw [sumTailAbsInt_eq cs (acc + c.natAbs)]
      omega_safe

lemma totalMiniBandIntSeq_surplus_ge :
    certifiedHeadRawSurplusFloor108 ≤
      totalMiniBandIntSeq 0 - ∑ j ∈ Finset.range 1471, |totalMiniBandIntSeq (j + 1)| := by
  have hok := globalHeadSurplus128_ok
  unfold checkGlobalHeadSurplus128 at hok
  simp only [withStrictNat_eq] at hok
  set totalPoly : ℕ :=
    sumMod128Strict ((1 <<< (1472 * 128)) - 1) allHeadMiniBandPolys 0
  have hmod : PackedMod 1472 totalPoly totalMiniBandIntSeq := by
    have h0 := sumMod_packedMod allHeadMiniBandPolys miniBandSpecs 0 (fun _ => 0)
      allHeadMiniBandPolys_forall_packedMod (packedMod_zero 1472)
    refine packedMod_congr h0 (fun k _ => zero_add _)
  let targetList : List ℤ := (List.range 1472).map totalMiniBandIntSeq
  have ht_len : targetList.length = 1472 := by simp [targetList]
  have ht_bd : ∀ c ∈ targetList, |c| < ((2 ^ (128 - 1) : ℕ) : ℤ) := by
    intro c hc
    simp only [targetList, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨k, hk, rfl⟩
    exact totalMiniBandIntSeq_abs_lt hk
  have ht_dvd :
      ((((2 ^ 128 : ℕ) : ℤ) ^ targetList.length) ∣
        ((totalPoly : ℤ) - evalRadixInt ((2 ^ 128 : ℕ) : ℤ) targetList)) := by
    rw [evalRadixInt_eq_sum_getD, ht_len]
    have hpow : (((2 ^ 128 : ℕ) : ℤ) ^ 1472) = (((2 ^ (1472 * 128) : ℕ) : ℤ)) := by
      rw [← Nat.cast_pow, ← pow_mul]; congr 2; decide
    have hsum :
        (∑ i ∈ Finset.range 1472, targetList.getD i 0 * ((2 ^ 128 : ℕ) : ℤ) ^ i) =
        ∑ i ∈ Finset.range 1472, totalMiniBandIntSeq i * ((2 ^ 128 : ℕ) : ℤ) ^ i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_lt : i < 1472 := Finset.mem_range.mp hi
      have hget : targetList.getD i 0 = totalMiniBandIntSeq i := by
        simp [targetList, List.getD_eq_getElem?_getD, hi_lt]
      rw [hget]
    rw [hpow, hsum]
    exact hmod
  have hdec : signedDecodeTree (mkDecodeTreeSpec 128 11) 1472 totalPoly = targetList := by
    rw [signedDecodeTree_eq_signedDecodePow2 128 11 1472 totalPoly (by decide), ← ht_len]
    exact signedDecodePow2_eq (by decide) targetList totalPoly ht_bd ht_dvd
  have ht_cons :
      targetList =
        totalMiniBandIntSeq 0 ::
          (List.range 1471).map (fun j => totalMiniBandIntSeq (j + 1)) := by
    dsimp only [targetList]
    rw [show (1472 : ℕ) = 1471 + 1 from rfl, list_range_succ_eq_zero_cons 1471,
        List.map_cons, List.map_map]
    rfl
  rw [hdec, ht_cons] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hsurp := hok.2
  rw [sumTailAbsInt_eq, zero_add, List.map_map, Function.comp_def,
      list_map_range_sum (fun j => (totalMiniBandIntSeq (j + 1)).natAbs) 1471,
      Nat.cast_sum] at hsurp
  have habs_cast :
      (∑ j ∈ Finset.range 1471, ((totalMiniBandIntSeq (j + 1)).natAbs : ℤ)) =
        ∑ j ∈ Finset.range 1471, |totalMiniBandIntSeq (j + 1)| :=
    Finset.sum_congr rfl fun j _ => Int.natCast_natAbs _
  rwa [habs_cast] at hsurp

/-- **Certified Pure-Kernel Head Contraction Surplus Theorem**:
For the 5-stream doubly-periodic Gaussian rounding kernel `(doublyPeriodicShift, pengPreprocessorPoly)`
with table-approximated Mehler coefficients `cTableApprox`,
`cTableApprox 1 - ∑_{m = 2}^{2944} |cTableApprox m| ≥ 88263153 / 100000000 = 0.88263153`
(exceeding the `88263148 / 100000000 = 0.88263148` threshold required for `K_G^ℝ < 1.779685`). -/
theorem cTableApprox_head_surplus_ge :
    (88263153 / 100000000 : ℝ) ≤
      cTableApprox 1 - ∑ j ∈ Finset.range 2943, |cTableApprox (j + 2)| := by
  have hc1 : cTableApprox 1 = (π / 2) * (exactMiniBandPoly 0 633).coeff 0 :=
    cTableApprox_odd_eq_exactMiniBandPoly_coeff (k := 0) (by decide)
  have htail :
      (∑ j ∈ Finset.range 2943, |cTableApprox (j + 2)|) =
        (π / 2) * ∑ j ∈ Finset.range 1471, |(exactMiniBandPoly 0 633).coeff (j + 1)| := by
    rw [sum_abs_cTableApprox_tail_eq, Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega_safe
    · intro kA hA kB hB heq; rw [Finset.mem_Ico] at hA hB; omega_safe
    · intro j hj; rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega_safe, by omega_safe⟩, by omega_safe⟩
    · intro k hk
      have hk_ico := Finset.mem_Ico.mp hk
      have hk_sub : k - 1 + 1 = k := by omega_safe
      rw [hk_sub, cTableApprox_odd_eq_exactMiniBandPoly_coeff hk_ico.2, abs_mul,
          abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
  rw [hc1, htail, ← mul_sub]
  set E : ℕ → ℝ := fun k => (exactMiniBandPoly 0 633).coeff k
  set A : ℕ → ℝ := fun k => (totalMiniBandIntSeq k : ℝ) / (2 : ℝ) ^ 108
  have hraw_z := totalMiniBandIntSeq_surplus_ge
  have hraw_r :
      (certifiedHeadRawSurplusFloor108 : ℝ) / (2 : ℝ) ^ 108 ≤
        A 0 - ∑ j ∈ Finset.range 1471, |A (j + 1)| := by
    have hc : (certifiedHeadRawSurplusFloor108 : ℝ) ≤
        ((totalMiniBandIntSeq 0 -
          ∑ j ∈ Finset.range 1471, |totalMiniBandIntSeq (j + 1)| : ℤ) : ℝ) := by
      exact_mod_cast hraw_z
    have hdiv_pos : (0 : ℝ) < (2 : ℝ) ^ 108 := by positivity
    have hdiv := div_le_div_of_nonneg_right hc (le_of_lt hdiv_pos)
    refine hdiv.trans (le_of_eq ?_)
    dsimp only [A]
    push_cast
    rw [sub_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [abs_div, abs_of_pos hdiv_pos]
  have hdiff :
      (A 0 - ∑ j ∈ Finset.range 1471, |A (j + 1)|) - seqTruncNorm 1472 (fun k => A k - E k) ≤
        E 0 - ∑ j ∈ Finset.range 1471, |E (j + 1)| := by
    have hnorm_split :
        seqTruncNorm 1472 (fun k => A k - E k) =
          |A 0 - E 0| + ∑ j ∈ Finset.range 1471, |A (j + 1) - E (j + 1)| := by
      unfold seqTruncNorm
      rw [show (1472 : ℕ) = 1471 + 1 from rfl, Finset.sum_range_succ']
      ring
    have h0 : A 0 - |A 0 - E 0| ≤ E 0 := by
      have := le_abs_self (A 0 - E 0)
      linarith
    have htail_le :
        (∑ j ∈ Finset.range 1471, |E (j + 1)|) ≤
          (∑ j ∈ Finset.range 1471, |A (j + 1)|) +
            (∑ j ∈ Finset.range 1471, |A (j + 1) - E (j + 1)|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have htri := abs_add_le (A (j + 1)) (E (j + 1) - A (j + 1))
      rw [add_sub_cancel, abs_sub_comm] at htri
      exact htri
    linarith
  have herr : seqTruncNorm 1472 (fun k => A k - E k) ≤ 1116000000 / (2 : ℝ) ^ 54 :=
    totalMiniBand_truncNorm_err_le
  have hE_ge :
      (certifiedHeadRawSurplusFloor108 : ℝ) / (2 : ℝ) ^ 108 - 1116000000 / (2 : ℝ) ^ 54 ≤
        E 0 - ∑ j ∈ Finset.range 1471, |E (j + 1)| := by
    linarith
  unfold certifiedHeadRawSurplusFloor108 at hE_ge
  have hpi_lo : (314159265358979323846 / 100000000000000000000 : ℝ) < π := by
    simpa using Real.pi_gt_d20
  have hpos_val :
      (0 : ℝ) < ((182347218012278997599555888637495 : ℤ) : ℝ) / (2 : ℝ) ^ 108 -
        1116000000 / (2 : ℝ) ^ 54 := by norm_num
  have hm1 :
      ((314159265358979323846 / 100000000000000000000 : ℝ) / 2) *
        (((182347218012278997599555888637495 : ℤ) : ℝ) / (2 : ℝ) ^ 108 -
          1116000000 / (2 : ℝ) ^ 54) ≤
      (π / 2) * (E 0 - ∑ j ∈ Finset.range 1471, |E (j + 1)|) := by
    have ha := mul_le_mul_of_nonneg_right (le_of_lt (div_lt_div_of_pos_right hpi_lo (by norm_num)))
      (le_of_lt hpos_val)
    have hb := mul_le_mul_of_nonneg_left hE_ge (by positivity : (0 : ℝ) ≤ π / 2)
    exact ha.trans hb
  have hnum_final :
      (88263153 / 100000000 : ℝ) ≤
        ((314159265358979323846 / 100000000000000000000 : ℝ) / 2) *
          (((182347218012278997599555888637495 : ℤ) : ℝ) / (2 : ℝ) ^ 108 -
            1116000000 / (2 : ℝ) ^ 54) := by norm_num
  exact hnum_final.trans hm1

end

end TruthMines.RealGrothendieckConstant
