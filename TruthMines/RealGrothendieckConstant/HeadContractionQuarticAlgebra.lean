import TruthMines.RealGrothendieckConstant.InnerWaveHermiteCertificate

/-!
# Radix Arithmetic & Matrix-Decode Soundness for the Head Contraction Engine

Establishes exact limb-extraction, balanced signed radix arithmetic, and packed Fourier/Hermite
matrix-decoding soundness for the quantized Hermite-Fourier factor tables,
bridging the packed integer recurrences to the analytical table-approximated Mehler series
coefficients `cTableApprox`.
-/

set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real

namespace TruthMines.RealGrothendieckConstant

noncomputable section

attribute [local irreducible]
  hevFundamentalRows36 hevLowerCarrierRows36 hevCentralCarrierRows36
  hevUpperCarrierRows36 hevEvanescentRows36
  hodFundamentalRows36 hodLowerCarrierRows36 hodCentralCarrierRows36
  hodUpperCarrierRows36 hodEvanescentRows36
  allInnerEvenRows36 allInnerOddRows36
  uePackedRows36 uoPackedRows36 vePackedRows36 voPackedRows36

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
  | add p q ihp ihq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, ihp, ihq, Polynomial.coeff_add]
      split_ifs <;> ring
  | monomial n a =>
      rw [Polynomial.monomial_comp, ← pow_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
      by_cases hm : m % 2 = 0
      · simp only [hm, ↓reduceIte]
        by_cases hmn : m = 2 * n
        · have hd : m / 2 = n := by omega
          rw [if_pos hmn, hd, if_pos rfl, mul_one]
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
    (Polynomial.X ^ s * R).coeff m = if s ≤ m then R.coeff (m - s) else 0 :=
  Polynomial.coeff_X_pow_mul' R s m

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
  have hnot : ¬ ((jb.1 + ∑ r : Fin 4, jb.2 r) ≤ 2 * k + 2 ∧ (2 * k + 2 - (jb.1 + ∑ r : Fin 4, jb.2 r)) % 2 = 0) := by omega
  rw [pengPower_mul_neg_X_pow_coeff, if_neg hnot]
  ring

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
  have h1471 := hind 1471
  have ha : 2 * 1471 + 1 = 2943 := by decide
  have hb : 1471 + 1 = 1472 := by decide
  rwa [ha, hb] at h1471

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
  rw [prod_innerQuantComplex_eq_oddCoordCount nA β, prod_innerQuantComplex_eq_oddCoordCount nB β]
  have hpr : (∏ r : Fin 4, (innerQuantReal nA (β r) * innerQuantReal nB (β r))) =
      (∏ r : Fin 4, innerQuantReal nA (β r)) * (∏ r : Fin 4, innerQuantReal nB (β r)) :=
    Finset.prod_mul_distrib
  rw [hpr]
  generalize (∏ r : Fin 4, innerQuantReal nA (β r)) = pA
  generalize (∏ r : Fin 4, innerQuantReal nB (β r)) = pB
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
  rw [prod_innerQuantComplex_eq_oddCoordCount nA β, prod_innerQuantComplex_eq_oddCoordCount nB β]
  have hpr : (∏ r : Fin 4, (innerQuantReal nA (β r) * innerQuantReal nB (β r))) =
      (∏ r : Fin 4, innerQuantReal nA (β r)) * (∏ r : Fin 4, innerQuantReal nB (β r)) :=
    Finset.prod_mul_distrib
  rw [hpr]
  generalize (∏ r : Fin 4, innerQuantReal nA (β r)) = pA
  generalize (∏ r : Fin 4, innerQuantReal nB (β r)) = pB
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

private lemma hadCombinedPoly_pow_four_gen (N nA nB : ℕ) :
    ((∑ i ∈ Finset.range N,
        Polynomial.monomial i (innerQuantEven nA i * innerQuantEven nB i)).comp (Polynomial.X ^ 2) +
      Polynomial.X *
        (∑ i ∈ Finset.range N,
          Polynomial.monomial i (innerQuantOdd nA i * innerQuantOdd nB i)).comp (Polynomial.X ^ 2)) ^ 4 =
    ∑ β ∈ Fintype.piFinset (fun _ : Fin 4 => Finset.range (2 * N)),
      Polynomial.monomial (∑ r : Fin 4, β r)
        (∏ r : Fin 4, (innerQuantReal nA (β r) * innerQuantReal nB (β r))) := by
  let F : Polynomial ℝ :=
    ∑ m ∈ Finset.range (2 * N),
      Polynomial.monomial m (innerQuantReal nA m * innerQuantReal nB m)
  have hF_split :
      (∑ i ∈ Finset.range N,
          Polynomial.monomial i (innerQuantEven nA i * innerQuantEven nB i)).comp (Polynomial.X ^ 2) +
        Polynomial.X *
          (∑ i ∈ Finset.range N,
            Polynomial.monomial i (innerQuantOdd nA i * innerQuantOdd nB i)).comp (Polynomial.X ^ 2) = F := by
    dsimp only [F]
    have hrange : ∀ g : ℕ → Polynomial ℝ,
        (∑ m ∈ Finset.range (2 * N), g m) =
          (∑ i ∈ Finset.range N, g (2 * i)) + ∑ i ∈ Finset.range N, g (2 * i + 1) := by
      intro g
      rw [← Finset.sum_add_distrib]
      induction N with
      | zero => simp
      | succ M ih =>
          rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          abel
    rw [hrange, Polynomial.sum_comp, Polynomial.sum_comp, Finset.mul_sum]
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
  dsimp only [F]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Fin.prod_univ_four, Fin.sum_univ_four, Polynomial.monomial_mul_monomial]

lemma hadCombinedPoly_pow_four_eq (nA nB : ℕ) :
    ((hadEvenPoly nA nB).comp (Polynomial.X ^ 2) +
      Polynomial.X * (hadOddPoly nA nB).comp (Polynomial.X ^ 2)) ^ 4 =
    ∑ β ∈ auxDegreeBox,
      Polynomial.monomial (∑ r : Fin 4, β r)
        (∏ r : Fin 4, (innerQuantReal nA (β r) * innerQuantReal nB (β r))) := by
  have h := hadCombinedPoly_pow_four_gen 1472 nA nB
  have h2944 : 2 * 1472 = 2944 := by decide
  rw [h2944] at h
  unfold auxDegreeBox hadEvenPoly hadOddPoly
  exact h

private lemma quartic_comp_sq_split (A D : Polynomial ℝ) :
    (A.comp (Polynomial.X ^ 2) + Polynomial.X * D.comp (Polynomial.X ^ 2)) ^ 4 =
      ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2 + Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2).comp (Polynomial.X ^ 2) +
      Polynomial.X * (A * D * (A ^ 2 + Polynomial.X * D ^ 2) * Polynomial.C (4 : ℝ)).comp (Polynomial.X ^ 2) := by
  simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.C_comp]
  rw [show (Polynomial.C (4 : ℝ)) = 4 from map_ofNat Polynomial.C 4]
  ring

private lemma quartic_coeffs_of_pow_four_eq
    (box : Finset (Fin 4 → ℕ)) (A D : Polynomial ℝ) (nA nB d : ℕ)
    (hbox : (A.comp (Polynomial.X ^ 2) + Polynomial.X * D.comp (Polynomial.X ^ 2)) ^ 4 =
      ∑ β ∈ box,
        Polynomial.monomial (∑ r : Fin 4, β r)
          (∏ r : Fin 4, (innerQuantReal nA (β r) * innerQuantReal nB (β r)))) :
    (∑ β ∈ box.filter (fun β => ∑ r : Fin 4, β r = 2 * d + 1),
      (∏ r : Fin 4, innerQuantComplex nA (β r)).im *
        (∏ r : Fin 4, innerQuantComplex nB (β r)).im) =
      ((A * D * (A ^ 2 + Polynomial.X * D ^ 2)) * Polynomial.C (4 : ℝ)).coeff d ∧
    (∑ β ∈ box.filter (fun β => ∑ r : Fin 4, β r = 2 * d),
      (∏ r : Fin 4, innerQuantComplex nA (β r)).re *
        (∏ r : Fin 4, innerQuantComplex nB (β r)).re) =
      ((A ^ 2 + Polynomial.X * D ^ 2) ^ 2 +
        Polynomial.C 4 * Polynomial.X * A ^ 2 * D ^ 2).coeff d := by
  have hring := quartic_comp_sq_split A D
  have hcoeff_box : ∀ m : ℕ,
      ((A.comp (Polynomial.X ^ 2) + Polynomial.X * D.comp (Polynomial.X ^ 2)) ^ 4).coeff m =
        ∑ β ∈ box.filter (fun β => ∑ r : Fin 4, β r = m),
          ∏ r : Fin 4, (innerQuantReal nA (β r) * innerQuantReal nB (β r)) := by
    intro m
    rw [hbox, Polynomial.finsetSum_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Polynomial.coeff_monomial]
  constructor
  · have hOddDeg := hcoeff_box (2 * d + 1)
    rw [hring, Polynomial.coeff_add, Polynomial.coeff_X_mul,
      coeff_comp_X_sq _ (2 * d + 1), coeff_comp_X_sq _ (2 * d)] at hOddDeg
    have hod : (2 * d + 1) % 2 ≠ 0 := by omega
    have hev : (2 * d) % 2 = 0 := by omega
    have hdiv : (2 * d) / 2 = d := by omega
    simp only [hod, hev, hdiv, ↓reduceIte, zero_add] at hOddDeg
    rw [hOddDeg]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [im_mul_im_prod_innerQuantComplex]
    have hsum : (∑ r : Fin 4, β r) % 2 = 1 := by
      have := (Finset.mem_filter.mp hβ).2; omega
    simp only [hsum, ↓reduceIte]
  · have hEvenDeg := hcoeff_box (2 * d)
    rw [hring, Polynomial.coeff_add, coeff_comp_X_sq _ (2 * d)] at hEvenDeg
    have hev : (2 * d) % 2 = 0 := by omega
    have hdiv : (2 * d) / 2 = d := by omega
    have hzero : (Polynomial.X *
        (A * D * (A ^ 2 + Polynomial.X * D ^ 2) * Polynomial.C (4 : ℝ)).comp (Polynomial.X ^ 2)).coeff (2 * d) = 0 := by
      rcases d with _ | d'
      · exact Polynomial.coeff_X_mul_zero _
      · rw [show 2 * (d' + 1) = (2 * d' + 1) + 1 by omega, Polynomial.coeff_X_mul,
          coeff_comp_X_sq]
        have : (2 * d' + 1) % 2 ≠ 0 := by omega
        simp only [this, ↓reduceIte]
    simp only [hev, hdiv, ↓reduceIte, hzero, add_zero] at hEvenDeg
    rw [hEvenDeg]
    refine Finset.sum_congr rfl fun β hβ => ?_
    rw [re_mul_re_prod_innerQuantComplex]
    have hsum : (∑ r : Fin 4, β r) % 2 = 0 := by
      have := (Finset.mem_filter.mp hβ).2; omega
    simp only [hsum, ↓reduceIte]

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
        Polynomial.C 4 * Polynomial.X * (hadEvenPoly nA nB) ^ 2 * (hadOddPoly nA nB) ^ 2).coeff d :=
  quartic_coeffs_of_pow_four_eq auxDegreeBox (hadEvenPoly nA nB) (hadOddPoly nA nB) nA nB d
    (hadCombinedPoly_pow_four_eq nA nB)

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


end

end TruthMines.RealGrothendieckConstant
