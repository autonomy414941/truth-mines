import TruthMines.GromovFillingAreaConjecture.PositionIndependentFourierBarrier

/-!
# Multi-Bin Escape Above `14 ζ(3) / π`, Riemannian vs. `ℓ_∞ⁿ` Kuratowski Separation, and the Symplectic Dual Barrier

Completes the four-part pure-kernel theory of `TruthMines.GromovFillingAreaConjecture`:

1. **Three-Pair Riemannian vs. `ℓ_∞³` Kuratowski Separation**
   (`threePairRiemannianExceedsZuestLInftyThree`):
   while Züst (`arXiv:2610.29593`, Theorem 1.1) proved that the minimal polyhedral filling mass of
   the three-pair Kuratowski circle `S₃ ⊂ ℓ_∞³` is `(1 / 2) π²` (no gain over `n = 2`), the
   three-pair Riemannian signed-coarea ratio already achieves `(8 √3 / 27) π² ≈ 5.06508 > (1 / 2) π²`.
2. **Universal Fraction-Free `4 × 4` Hermitian Bareiss Sylvester Criterion & Four-Pair Multi-Bin Escape**
   (`isHermitianDiagDominant_of_four_leading_minors_pos`,
   `fourPairCoarseMultiBinCertificate`, `fourPairCoarseMultiBinExceedsAllPosIndepSdp`,
   `fourPairRefinedMultiBinCertificate`, `fourPairRefinedMultiBinExceedsZuestLInftyFour`):
   - At `n = 4, q = 1` (`4` bins, `4` canonical orbits, `40` legal words), an explicit pure-kernel
     integer multi-bin table achieves normalized area ratio `1189 / 2180 ≈ 0.5454128 > 5429 / 10000`,
     strictly exceeding `posIndepSdpBarrierSeq N` for **every** `N ≥ 2` (breaking the universal
     `14 ζ(3) / π` position-independent barrier with only four antipodal pairs).
   - At `n = 4, q = 2` (`8` bins, `22` canonical orbits, `312` legal words), an explicit pure-kernel
     integer multi-bin table achieves normalized area ratio `2497 / 4504 ≈ 0.5543961 > 11 / 20`,
     strictly exceeding both Chen-Li-Zhong's orientable cubic bound (`270077 / (50000 π²) ≈ 0.54729`)
     and Züst's exact four-pair `ℓ_∞⁴` minimal polyhedral filling mass `(11 / 20) π²`
     (`arXiv:2610.29593`, Theorem 1.1).
3. **Higher-Rank Symplectic / Multi-Sheeted Rational-Chain Dual Obstruction**
   (`multiSheetSymplecticSkewDetBound`, `multiSheetSymplecticSignedRowBound`,
   `twoSheetSymplecticSaturatesSdpAndBeatsPlanarCeiling`):
   every diagonal-SDP calibration `IsHermitianDiagDominant D W` applies unchanged to `d`-sheeted /
   `ℂᵈ`-valued symplectic unit-disk tuples (`∑_{s < d} ‖v_{i, s}‖² ≤ 1`), and an explicit two-sheet
   witness (`d = 2`) on `fourPairConferenceMatrix` attains `2 √3 > 3`, saturating the diagonal-SDP
   bound while strictly violating the planar rank-two ceiling `3`.
-/

set_option autoImplicit false

namespace TruthMines.GromovFillingAreaConjecture

open scoped BigOperators

noncomputable section

/-! ## 1. Three-Pair Riemannian vs. `ℓ_∞³` Kuratowski Separation -/

/-- The three-pair unit circulant achieves normalized position-independent boundary action `4 / 3`,
giving Riemannian normalized filling-area ratio `(4 / 3) / (3 √3 / 2) = 8 √3 / 27 > 1 / 2`
(strictly exceeding Züst's `ℓ_∞³` minimal filling constant `1 / 2`). -/
theorem threePairRiemannianExceedsZuestLInftyThree :
    posIndepBoundaryAction threePairUnitCirculant = 4 / 3 ∧
    (posIndepBoundaryAction threePairUnitCirculant) /
        ((∑ _i : Fin 3, Real.sqrt 3) / 2) = 8 * Real.sqrt 3 / 27 ∧
    (1 / 2 : ℝ) < 8 * Real.sqrt 3 / 27 := by
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3_pos
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hact : posIndepBoundaryAction threePairUnitCirculant = 4 / 3 := by
    unfold posIndepBoundaryAction lagWeight
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [threePairUnitCirculant]
  refine ⟨hact, ?_, ?_⟩
  · rw [hact, Fin.sum_univ_three]
    have hrat : (4 / 3 : ℝ) / ((Real.sqrt 3 + Real.sqrt 3 + Real.sqrt 3) / 2) =
        8 / (9 * Real.sqrt 3) := by
      field_simp [hs3_ne]
      ring
    rw [hrat]
    field_simp [hs3_ne]
    nlinarith [hs3_sq]
  · have hsq_lt : (27 : ℝ) ^ 2 < (16 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, hs3_sq]
      norm_num
    have hlt16 : (27 : ℝ) < 16 * Real.sqrt 3 := by
      nlinarith
    linarith

/-! ## 2. Universal Fraction-Free `4 × 4` Hermitian Bareiss Sylvester Criterion -/

/-- First leading principal minor `m₁ = D₀` of `D + i W`. -/
def hermitianMinorAlpha (D : Fin 4 → ℝ) : ℝ :=
  D 0

/-- Second leading principal minor `m₂ = D₀ D₁ - W₀₁²` of `D + i W`. -/
def hermitianMinorBeta (D : Fin 4 → ℝ) (W : Fin 4 → Fin 4 → ℝ) : ℝ :=
  D 0 * D 1 - W 0 1 ^ 2

/-- Third leading principal minor `m₃` of `D + i W`. -/
def hermitianMinorGamma (D : Fin 4 → ℝ) (W : Fin 4 → Fin 4 → ℝ) : ℝ :=
  D 0 * D 1 * D 2 - D 0 * W 1 2 ^ 2 - D 1 * W 0 2 ^ 2 - D 2 * W 0 1 ^ 2

/-- Fourth leading principal minor `m₄ = det(D + i W)` for real diagonal `D` and real skew `W`. -/
def hermitianMinorDelta (D : Fin 4 → ℝ) (W : Fin 4 → Fin 4 → ℝ) : ℝ :=
  D 0 * D 1 * D 2 * D 3 -
    D 0 * D 1 * W 2 3 ^ 2 - D 0 * D 2 * W 1 3 ^ 2 - D 0 * D 3 * W 1 2 ^ 2 -
    D 1 * D 2 * W 0 3 ^ 2 - D 1 * D 3 * W 0 2 ^ 2 - D 2 * D 3 * W 0 1 ^ 2 +
    W 0 1 ^ 2 * W 2 3 ^ 2 - 2 * W 0 1 * W 0 2 * W 1 3 * W 2 3 +
    2 * W 0 1 * W 0 3 * W 1 2 * W 2 3 + W 0 2 ^ 2 * W 1 3 ^ 2 -
    2 * W 0 2 * W 0 3 * W 1 2 * W 1 3 + W 0 3 ^ 2 * W 1 2 ^ 2

/-- Universal fraction-free `4 × 4` Hermitian Bareiss SOS theorem: if `W` is skew-symmetric and
its four leading principal minors are positive (`m₄ ≥ 0` suffices), then `IsHermitianDiagDominant D W`. -/
theorem isHermitianDiagDominant_of_four_leading_minors_pos
    {D : Fin 4 → ℝ} {W : Fin 4 → Fin 4 → ℝ} (hW : IsSkewSymmetricMatrix W)
    (hmA : 0 < hermitianMinorAlpha D)
    (hmB : 0 < hermitianMinorBeta D W)
    (hmG : 0 < hermitianMinorGamma D W)
    (hmD : 0 ≤ hermitianMinorDelta D W) :
    IsHermitianDiagDominant D W := by
  intro x y
  have h00 := isSkewSymmetric_diag_zero hW 0
  have h11 := isSkewSymmetric_diag_zero hW 1
  have h22 := isSkewSymmetric_diag_zero hW 2
  have h33 := isSkewSymmetric_diag_zero hW 3
  have h10 := hW 0 1; have h20 := hW 0 2; have h30 := hW 0 3
  have h21 := hW 1 2; have h31 := hW 1 3; have h32 := hW 2 3
  let mA := hermitianMinorAlpha D
  let mB := hermitianMinorBeta D W
  let mG := hermitianMinorGamma D W
  let mD := hermitianMinorDelta D W
  let rA : ℝ := D 0 * x 0 - W 0 1 * y 1 - W 0 2 * y 2 - W 0 3 * y 3
  let iA : ℝ := D 0 * y 0 + W 0 1 * x 1 + W 0 2 * x 2 + W 0 3 * x 3
  let rB : ℝ :=
    D 0 * D 1 * x 1 - D 0 * W 1 2 * y 2 - D 0 * W 1 3 * y 3 -
      W 0 1 ^ 2 * x 1 - W 0 1 * W 0 2 * x 2 - W 0 1 * W 0 3 * x 3
  let iB : ℝ :=
    D 0 * D 1 * y 1 + D 0 * W 1 2 * x 2 + D 0 * W 1 3 * x 3 -
      W 0 1 ^ 2 * y 1 - W 0 1 * W 0 2 * y 2 - W 0 1 * W 0 3 * y 3
  let rG : ℝ :=
    D 0 * D 1 * D 2 * x 2 - D 0 * D 1 * W 2 3 * y 3 -
      D 0 * W 1 2 ^ 2 * x 2 - D 0 * W 1 2 * W 1 3 * x 3 -
      D 1 * W 0 2 ^ 2 * x 2 - D 1 * W 0 2 * W 0 3 * x 3 -
      D 2 * W 0 1 ^ 2 * x 2 + W 0 1 ^ 2 * W 2 3 * y 3 -
      W 0 1 * W 0 2 * W 1 3 * y 3 + W 0 1 * W 0 3 * W 1 2 * y 3
  let iG : ℝ :=
    D 0 * D 1 * D 2 * y 2 + D 0 * D 1 * W 2 3 * x 3 -
      D 0 * W 1 2 ^ 2 * y 2 - D 0 * W 1 2 * W 1 3 * y 3 -
      D 1 * W 0 2 ^ 2 * y 2 - D 1 * W 0 2 * W 0 3 * y 3 -
      D 2 * W 0 1 ^ 2 * y 2 - W 0 1 ^ 2 * W 2 3 * x 3 +
      W 0 1 * W 0 2 * W 1 3 * x 3 - W 0 1 * W 0 3 * W 1 2 * x 3
  have hbareiss :
      mA * mB * mG *
          ((∑ i : Fin 4, D i * (x i ^ 2 + y i ^ 2)) - 2 * bilinearPairing W x y) =
        mB * mG * (rA ^ 2 + iA ^ 2) + mG * (rB ^ 2 + iB ^ 2) +
          mA * (rG ^ 2 + iG ^ 2) + mA * mB * mD * (x 3 ^ 2 + y 3 ^ 2) := by
    unfold bilinearPairing
    simp only [Fin.sum_univ_four, h00, h11, h22, h33, h10, h20, h30, h21, h31, h32]
    dsimp [mA, mB, mG, mD, hermitianMinorAlpha, hermitianMinorBeta, hermitianMinorGamma,
      hermitianMinorDelta, rA, iA, rB, iB, rG, iG]
    ring
  have hrhs_nn :
      0 ≤ mB * mG * (rA ^ 2 + iA ^ 2) + mG * (rB ^ 2 + iB ^ 2) +
            mA * (rG ^ 2 + iG ^ 2) + mA * mB * mD * (x 3 ^ 2 + y 3 ^ 2) := by
    dsimp [mA, mB, mG, mD]
    positivity
  have hprod_pos : 0 < mA * mB * mG := by
    dsimp [mA, mB, mG]
    positivity
  rw [← hbareiss] at hrhs_nn
  have hdiff_nn : 0 ≤ (∑ i : Fin 4, D i * (x i ^ 2 + y i ^ 2)) - 2 * bilinearPairing W x y :=
    nonneg_of_mul_nonneg_right hrhs_nn hprod_pos
  linarith

/-! ## 3. General Four-Pair Multi-Bin Signed-Coarea Framework & Equivariance -/

/-- Four-tuple constructor on `Fin 4 → ℕ`. -/
def fourPairVec (a b c d : ℕ) (i : Fin 4) : ℕ :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/-- Four-tuple constructor on `Fin 4 → ℝ`. -/
def fourPairRealVec (a b c d : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/-- Lipschitz legality of a `4`-pair bin label word `r : Fin 4 → ℕ` in `{0, ..., b - 1}`
with step bound `q`: adjacent steps differ by `≤ q` and `|(b - 1 - r 0) - r 3| ≤ q`. -/
def IsLegalFourPairWord (b q : ℕ) (r : Fin 4 → ℕ) : Prop :=
  (r 0 ≤ r 1 + q ∧ r 1 ≤ r 0 + q) ∧
  (r 1 ≤ r 2 + q ∧ r 2 ≤ r 1 + q) ∧
  (r 2 ≤ r 3 + q ∧ r 3 ≤ r 2 + q) ∧
  (r 3 + r 0 + 1 ≤ b + q ∧ b ≤ r 3 + r 0 + 1 + q)

/-- Minimum-depth rooting condition `r 0 = min_i min(r i, b - 1 - r i)`. -/
def IsMinRootedFourPairWord (b : ℕ) (r : Fin 4 → ℕ) : Prop :=
  r 0 ≤ r 1 ∧ r 0 ≤ r 2 ∧ r 0 ≤ r 3 ∧
  2 * r 0 + 1 ≤ b ∧ r 0 + r 1 + 1 ≤ b ∧ r 0 + r 2 + 1 ≤ b ∧ r 0 + r 3 + 1 ≤ b

/-- Skew-symmetric `4 × 4` matrix induced by a multi-bin weight table `tbl` on bin word `r`. -/
def fourPairMultiBinMatrix (tbl : ℕ → ℕ → ℕ → ℝ) (r : Fin 4 → ℕ) (i j : Fin 4) : ℝ :=
  if i.val < j.val then tbl (j.val - i.val) (r i) (r j)
  else if j.val < i.val then -tbl (i.val - j.val) (r j) (r i)
  else 0

theorem fourPairMultiBinMatrix_skew (tbl : ℕ → ℕ → ℕ → ℝ) (r : Fin 4 → ℕ) :
    IsSkewSymmetricMatrix (fourPairMultiBinMatrix tbl r) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [fourPairMultiBinMatrix]

/-- Existence of a diagonal-SDP witness for `fourPairMultiBinMatrix tbl r` with half-trace `≤ B`. -/
def HasFourPairSdpBudget (tbl : ℕ → ℕ → ℕ → ℝ) (B : ℝ) (r : Fin 4 → ℕ) : Prop :=
  ∃ D : Fin 4 → ℝ,
    IsHermitianDiagDominant D (fourPairMultiBinMatrix tbl r) ∧
    (∑ i : Fin 4, D i) / 2 ≤ B

private lemma hasFourPairSdpBudget_reverse_vec {b : ℕ} {tbl : ℕ → ℕ → ℕ → ℝ} {B : ℝ}
    (hsym : ∀ d a bp : ℕ, 1 ≤ d → d ≤ 3 → a < b → bp < b → tbl d bp a = tbl d a bp)
    {c0 c1 c2 c3 : ℕ} (h0 : c0 < b) (h1 : c1 < b) (h2 : c2 < b) (h3 : c3 < b)
    (hB : HasFourPairSdpBudget tbl B (fourPairVec c0 c1 c2 c3)) :
    HasFourPairSdpBudget tbl B (fourPairVec c3 c2 c1 c0) := by
  obtain ⟨D, hDW, htr⟩ := hB
  let D' : Fin 4 → ℝ := fourPairRealVec (D 3) (D 2) (D 1) (D 0)
  refine ⟨D', ?_, ?_⟩
  · intro x y
    let x' : Fin 4 → ℝ := fourPairRealVec (-x 3) (-x 2) (-x 1) (-x 0)
    let y' : Fin 4 → ℝ := fourPairRealVec (y 3) (y 2) (y 1) (y 0)
    have htest := hDW x' y'
    have hs01 := hsym 1 c0 c1 (by omega) (by omega) h0 h1
    have hs02 := hsym 2 c0 c2 (by omega) (by omega) h0 h2
    have hs03 := hsym 3 c0 c3 (by omega) (by omega) h0 h3
    have hs12 := hsym 1 c1 c2 (by omega) (by omega) h1 h2
    have hs13 := hsym 2 c1 c3 (by omega) (by omega) h1 h3
    have hs23 := hsym 1 c2 c3 (by omega) (by omega) h2 h3
    have hbil :
        bilinearPairing (fourPairMultiBinMatrix tbl (fourPairVec c3 c2 c1 c0)) x y =
          bilinearPairing (fourPairMultiBinMatrix tbl (fourPairVec c0 c1 c2 c3)) x' y' := by
      unfold bilinearPairing
      simp only [Fin.sum_univ_four]
      dsimp [fourPairMultiBinMatrix, fourPairVec, fourPairRealVec, x', y']
      norm_num
      rw [hs01, hs02, hs03, hs12, hs13, hs23]
      ring
    have hrhs :
        (∑ i : Fin 4, D' i * (x i ^ 2 + y i ^ 2)) =
          ∑ i : Fin 4, D i * (x' i ^ 2 + y' i ^ 2) := by
      simp only [Fin.sum_univ_four]
      dsimp [D', fourPairRealVec, x', y']
      ring
    linarith
  · have htr_eq : (∑ i : Fin 4, D' i) = ∑ i : Fin 4, D i := by
      simp only [Fin.sum_univ_four]; dsimp [D', fourPairRealVec]; ring
    linarith

private lemma hasFourPairSdpBudget_shift_vec {b : ℕ} {tbl : ℕ → ℕ → ℕ → ℝ} {B : ℝ}
    (hshift : ∀ d a bp : ℕ, 1 ≤ d → d ≤ 3 → a < b → bp < b →
      tbl (4 - d) bp (b - 1 - a) = tbl d a bp)
    {c0 c1 c2 c3 : ℕ} (h0 : c0 < b) (h1 : c1 < b) (h2 : c2 < b) (h3 : c3 < b)
    (hB : HasFourPairSdpBudget tbl B (fourPairVec c0 c1 c2 c3)) :
    HasFourPairSdpBudget tbl B (fourPairVec c1 c2 c3 (b - 1 - c0)) := by
  obtain ⟨D, hDW, htr⟩ := hB
  let D' : Fin 4 → ℝ := fourPairRealVec (D 1) (D 2) (D 3) (D 0)
  refine ⟨D', ?_, ?_⟩
  · intro x y
    let x' : Fin 4 → ℝ := fourPairRealVec (-x 3) (x 0) (x 1) (x 2)
    let y' : Fin 4 → ℝ := fourPairRealVec (-y 3) (y 0) (y 1) (y 2)
    have htest := hDW x' y'
    have hs1 : tbl 3 c1 (b - 1 - c0) = tbl 1 c0 c1 := hshift 1 c0 c1 (by omega) (by omega) h0 h1
    have hs2 : tbl 2 c2 (b - 1 - c0) = tbl 2 c0 c2 := hshift 2 c0 c2 (by omega) (by omega) h0 h2
    have hs3 : tbl 1 c3 (b - 1 - c0) = tbl 3 c0 c3 := hshift 3 c0 c3 (by omega) (by omega) h0 h3
    have hbil :
        bilinearPairing (fourPairMultiBinMatrix tbl (fourPairVec c1 c2 c3 (b - 1 - c0))) x y =
          bilinearPairing (fourPairMultiBinMatrix tbl (fourPairVec c0 c1 c2 c3)) x' y' := by
      unfold bilinearPairing
      simp only [Fin.sum_univ_four]
      dsimp [fourPairMultiBinMatrix, fourPairVec, fourPairRealVec, x', y']
      norm_num
      rw [hs1, hs2, hs3]
      ring
    have hrhs :
        (∑ i : Fin 4, D' i * (x i ^ 2 + y i ^ 2)) =
          ∑ i : Fin 4, D i * (x' i ^ 2 + y' i ^ 2) := by
      simp only [Fin.sum_univ_four]
      dsimp [D', fourPairRealVec, x', y']
      ring
    linarith
  · have htr_eq : (∑ i : Fin 4, D' i) = ∑ i : Fin 4, D i := by
      simp only [Fin.sum_univ_four]; dsimp [D', fourPairRealVec]; ring
    linarith

private lemma hasFourPairSdpBudget_unshift_vec {b : ℕ} {tbl : ℕ → ℕ → ℕ → ℝ} {B : ℝ}
    (hshift : ∀ d a bp : ℕ, 1 ≤ d → d ≤ 3 → a < b → bp < b →
      tbl (4 - d) bp (b - 1 - a) = tbl d a bp)
    {c0 c1 c2 c3 : ℕ} (h0 : c0 < b) (h1 : c1 < b) (h2 : c2 < b) (h3 : c3 < b)
    (hB : HasFourPairSdpBudget tbl B (fourPairVec c1 c2 c3 (b - 1 - c0))) :
    HasFourPairSdpBudget tbl B (fourPairVec c0 c1 c2 c3) := by
  obtain ⟨D, hDW, htr⟩ := hB
  let D' : Fin 4 → ℝ := fourPairRealVec (D 3) (D 0) (D 1) (D 2)
  refine ⟨D', ?_, ?_⟩
  · intro x y
    let x' : Fin 4 → ℝ := fourPairRealVec (x 1) (x 2) (x 3) (-x 0)
    let y' : Fin 4 → ℝ := fourPairRealVec (y 1) (y 2) (y 3) (-y 0)
    have htest := hDW x' y'
    have hs1 : tbl 3 c1 (b - 1 - c0) = tbl 1 c0 c1 := hshift 1 c0 c1 (by omega) (by omega) h0 h1
    have hs2 : tbl 2 c2 (b - 1 - c0) = tbl 2 c0 c2 := hshift 2 c0 c2 (by omega) (by omega) h0 h2
    have hs3 : tbl 1 c3 (b - 1 - c0) = tbl 3 c0 c3 := hshift 3 c0 c3 (by omega) (by omega) h0 h3
    have hbil :
        bilinearPairing (fourPairMultiBinMatrix tbl (fourPairVec c0 c1 c2 c3)) x y =
          bilinearPairing (fourPairMultiBinMatrix tbl (fourPairVec c1 c2 c3 (b - 1 - c0))) x' y' := by
      unfold bilinearPairing
      simp only [Fin.sum_univ_four]
      dsimp [fourPairMultiBinMatrix, fourPairVec, fourPairRealVec, x', y']
      norm_num
      rw [hs1, hs2, hs3]
      ring
    have hrhs :
        (∑ i : Fin 4, D' i * (x i ^ 2 + y i ^ 2)) =
          ∑ i : Fin 4, D i * (x' i ^ 2 + y' i ^ 2) := by
      simp only [Fin.sum_univ_four]
      dsimp [D', fourPairRealVec, x', y']
      ring
    linarith
  · have htr_eq : (∑ i : Fin 4, D' i) = ∑ i : Fin 4, D i := by
      simp only [Fin.sum_univ_four]; dsimp [D', fourPairRealVec]; ring
    linarith

private lemma min_of_four_nat (a b c d : ℕ) :
    (a ≤ b ∧ a ≤ c ∧ a ≤ d) ∨
    (b ≤ a ∧ b ≤ c ∧ b ≤ d) ∨
    (c ≤ a ∧ c ≤ b ∧ c ≤ d) ∨
    (d ≤ a ∧ d ≤ b ∧ d ≤ c) := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · rcases le_total a c with hac | hca
    · exact Or.inl ⟨hab, hac, le_trans hac hcd⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hca, le_trans hca hab, hcd⟩))
  · rcases le_total a d with had | hda
    · exact Or.inl ⟨hab, le_trans had hdc, had⟩
    · exact Or.inr (Or.inr (Or.inr ⟨hda, le_trans hda hab, hdc⟩))
  · rcases le_total b c with hbc | hcb
    · exact Or.inr (Or.inl ⟨hba, hbc, le_trans hbc hcd⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨le_trans hcb hba, hcb, hcd⟩))
  · rcases le_total b d with hbd | hdb
    · exact Or.inr (Or.inl ⟨hba, le_trans hbd hdc, hbd⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨le_trans hdb hba, hdb, hdc⟩))

private lemma min_of_eight_nat (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) :
    (a0 ≤ a1 ∧ a0 ≤ a2 ∧ a0 ≤ a3 ∧ a0 ≤ b0 ∧ a0 ≤ b1 ∧ a0 ≤ b2 ∧ a0 ≤ b3) ∨
    (a1 ≤ a0 ∧ a1 ≤ a2 ∧ a1 ≤ a3 ∧ a1 ≤ b0 ∧ a1 ≤ b1 ∧ a1 ≤ b2 ∧ a1 ≤ b3) ∨
    (a2 ≤ a0 ∧ a2 ≤ a1 ∧ a2 ≤ a3 ∧ a2 ≤ b0 ∧ a2 ≤ b1 ∧ a2 ≤ b2 ∧ a2 ≤ b3) ∨
    (a3 ≤ a0 ∧ a3 ≤ a1 ∧ a3 ≤ a2 ∧ a3 ≤ b0 ∧ a3 ≤ b1 ∧ a3 ≤ b2 ∧ a3 ≤ b3) ∨
    (b0 ≤ a0 ∧ b0 ≤ a1 ∧ b0 ≤ a2 ∧ b0 ≤ a3 ∧ b0 ≤ b1 ∧ b0 ≤ b2 ∧ b0 ≤ b3) ∨
    (b1 ≤ a0 ∧ b1 ≤ a1 ∧ b1 ≤ a2 ∧ b1 ≤ a3 ∧ b1 ≤ b0 ∧ b1 ≤ b2 ∧ b1 ≤ b3) ∨
    (b2 ≤ a0 ∧ b2 ≤ a1 ∧ b2 ≤ a2 ∧ b2 ≤ a3 ∧ b2 ≤ b0 ∧ b2 ≤ b1 ∧ b2 ≤ b3) ∨
    (b3 ≤ a0 ∧ b3 ≤ a1 ∧ b3 ≤ a2 ∧ b3 ≤ a3 ∧ b3 ≤ b0 ∧ b3 ≤ b1 ∧ b3 ≤ b2) := by
  rcases min_of_four_nat a0 a1 a2 a3 with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    rcases min_of_four_nat b0 b1 b2 b3 with
      ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2, g3⟩
  · rcases le_total a0 b0 with h | h
    · exact Or.inl ⟨h1, h2, h3, h, le_trans h g1, le_trans h g2, le_trans h g3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, le_trans h h1, le_trans h h2, le_trans h h3, g1, g2, g3⟩))))
  · rcases le_total a0 b1 with h | h
    · exact Or.inl ⟨h1, h2, h3, le_trans h g1, h, le_trans h g2, le_trans h g3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, le_trans h h1, le_trans h h2, le_trans h h3, g1, g2, g3⟩)))))
  · rcases le_total a0 b2 with h | h
    · exact Or.inl ⟨h1, h2, h3, le_trans h g1, le_trans h g2, h, le_trans h g3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, le_trans h h1, le_trans h h2, le_trans h h3, g1, g2, g3⟩))))))
  · rcases le_total a0 b3 with h | h
    · exact Or.inl ⟨h1, h2, h3, le_trans h g1, le_trans h g2, le_trans h g3, h⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, le_trans h h1, le_trans h h2, le_trans h h3, g1, g2, g3⟩))))))
  · rcases le_total a1 b0 with h | h
    · exact Or.inr (Or.inl ⟨h1, h2, h3, h, le_trans h g1, le_trans h g2, le_trans h g3⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_trans h h1, h, le_trans h h2, le_trans h h3, g1, g2, g3⟩))))
  · rcases le_total a1 b1 with h | h
    · exact Or.inr (Or.inl ⟨h1, h2, h3, le_trans h g1, h, le_trans h g2, le_trans h g3⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_trans h h1, h, le_trans h h2, le_trans h h3, g1, g2, g3⟩)))))
  · rcases le_total a1 b2 with h | h
    · exact Or.inr (Or.inl ⟨h1, h2, h3, le_trans h g1, le_trans h g2, h, le_trans h g3⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_trans h h1, h, le_trans h h2, le_trans h h3, g1, g2, g3⟩))))))
  · rcases le_total a1 b3 with h | h
    · exact Or.inr (Or.inl ⟨h1, h2, h3, le_trans h g1, le_trans h g2, le_trans h g3, h⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨le_trans h h1, h, le_trans h h2, le_trans h h3, g1, g2, g3⟩))))))
  · rcases le_total a2 b0 with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h, le_trans h g1, le_trans h g2, le_trans h g3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_trans h h1, le_trans h h2, h, le_trans h h3, g1, g2, g3⟩))))
  · rcases le_total a2 b1 with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, le_trans h g1, h, le_trans h g2, le_trans h g3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_trans h h1, le_trans h h2, h, le_trans h h3, g1, g2, g3⟩)))))
  · rcases le_total a2 b2 with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, le_trans h g1, le_trans h g2, h, le_trans h g3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_trans h h1, le_trans h h2, h, le_trans h h3, g1, g2, g3⟩))))))
  · rcases le_total a2 b3 with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, le_trans h g1, le_trans h g2, le_trans h g3, h⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨le_trans h h1, le_trans h h2, h, le_trans h h3, g1, g2, g3⟩))))))
  · rcases le_total a3 b0 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h, le_trans h g1, le_trans h g2, le_trans h g3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_trans h h1, le_trans h h2, le_trans h h3, h, g1, g2, g3⟩))))
  · rcases le_total a3 b1 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, le_trans h g1, h, le_trans h g2, le_trans h g3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_trans h h1, le_trans h h2, le_trans h h3, h, g1, g2, g3⟩)))))
  · rcases le_total a3 b2 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, le_trans h g1, le_trans h g2, h, le_trans h g3⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_trans h h1, le_trans h h2, le_trans h h3, h, g1, g2, g3⟩))))))
  · rcases le_total a3 b3 with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, le_trans h g1, le_trans h g2, le_trans h g3, h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨le_trans h h1, le_trans h h2, le_trans h h3, h, g1, g2, g3⟩))))))

private lemma fourPairVec_lt_all {b x0 x1 x2 x3 : ℕ}
    (gx0 : x0 < b) (gx1 : x1 < b) (gx2 : x2 < b) (gx3 : x3 < b) (i : Fin 4) :
    fourPairVec x0 x1 x2 x3 i < b := by
  fin_cases i <;> simp [fourPairVec, gx0, gx1, gx2, gx3]

private lemma isLegalFourPairWord_shift {b q x0 x1 x2 x3 : ℕ}
    (hx0 : x0 < b)
    (hleg : IsLegalFourPairWord b q (fourPairVec x0 x1 x2 x3)) :
    IsLegalFourPairWord b q (fourPairVec x1 x2 x3 (b - 1 - x0)) := by
  dsimp [IsLegalFourPairWord, fourPairVec] at hleg ⊢
  norm_num at hleg ⊢
  omega

private lemma isMinRootedFourPairWord_of_le {b x0 x1 x2 x3 : ℕ}
    (h01 : x0 ≤ x1) (h02 : x0 ≤ x2) (h03 : x0 ≤ x3)
    (_hc0 : x0 ≤ b - 1 - x0) (hc1 : x0 ≤ b - 1 - x1)
    (hc2 : x0 ≤ b - 1 - x2) (hc3 : x0 ≤ b - 1 - x3)
    (_hx0 : x0 < b) (hx1 : x1 < b) (hx2 : x2 < b) (hx3 : x3 < b) :
    IsMinRootedFourPairWord b (fourPairVec x0 x1 x2 x3) := by
  dsimp [IsMinRootedFourPairWord, fourPairVec]
  norm_num
  omega

private lemma comp_lt_of_lt {b x : ℕ} (hx : x < b) : b - 1 - x < b := by omega

private lemma comp_comp_eq_of_lt {b x : ℕ} (hx : x < b) : b - 1 - (b - 1 - x) = x := by omega

private lemma budget_of_rooted_budget {b q : ℕ}
    {tbl : ℕ → ℕ → ℕ → ℝ} {B : ℝ}
    (hshift : ∀ d a bp : ℕ, 1 ≤ d → d ≤ 3 → a < b → bp < b →
      tbl (4 - d) bp (b - 1 - a) = tbl d a bp)
    (hRooted : ∀ w : Fin 4 → ℕ,
      (∀ i : Fin 4, w i < b) → IsLegalFourPairWord b q w → IsMinRootedFourPairWord b w →
        HasFourPairSdpBudget tbl B w)
    (r : Fin 4 → ℕ) (hr : ∀ i : Fin 4, r i < b) (hleg : IsLegalFourPairWord b q r) :
    HasFourPairSdpBudget tbl B r := by
  have hr_vec : r = fourPairVec (r 0) (r 1) (r 2) (r 3) := by
    ext i; fin_cases i <;> simp [fourPairVec]
  rw [hr_vec] at hleg ⊢
  have h0 : r 0 < b := hr 0
  have h1 : r 1 < b := hr 1
  have h2 : r 2 < b := hr 2
  have h3 : r 3 < b := hr 3
  have hc0 : b - 1 - r 0 < b := comp_lt_of_lt h0
  have hc1 : b - 1 - r 1 < b := comp_lt_of_lt h1
  have hc2 : b - 1 - r 2 < b := comp_lt_of_lt h2
  have hc3 : b - 1 - r 3 < b := comp_lt_of_lt h3
  have hid0 : b - 1 - (b - 1 - r 0) = r 0 := comp_comp_eq_of_lt h0
  have hid1 : b - 1 - (b - 1 - r 1) = r 1 := comp_comp_eq_of_lt h1
  have hid2 : b - 1 - (b - 1 - r 2) = r 2 := comp_comp_eq_of_lt h2
  have hid3 : b - 1 - (b - 1 - r 3) = r 3 := comp_comp_eq_of_lt h3
  have hleg1 := isLegalFourPairWord_shift h0 hleg
  have hleg2 := isLegalFourPairWord_shift h1 hleg1
  have hleg3 := isLegalFourPairWord_shift h2 hleg2
  have hleg4 := isLegalFourPairWord_shift h3 hleg3
  have hleg5 := isLegalFourPairWord_shift hc0 hleg4; rw [hid0] at hleg5
  have hleg6 := isLegalFourPairWord_shift hc1 hleg5; rw [hid1] at hleg6
  have hleg7 := isLegalFourPairWord_shift hc2 hleg6; rw [hid2] at hleg7
  rcases min_of_eight_nat (r 0) (r 1) (r 2) (r 3)
      (b - 1 - r 0) (b - 1 - r 1) (b - 1 - r 2) (b - 1 - r 3) with
    ⟨m1, m2, m3, m4, m5, m6, m7⟩ | ⟨m1, m2, m3, m4, m5, m6, m7⟩ |
    ⟨m1, m2, m3, m4, m5, m6, m7⟩ | ⟨m1, m2, m3, m4, m5, m6, m7⟩ |
    ⟨m1, m2, m3, m4, m5, m6, m7⟩ | ⟨m1, m2, m3, m4, m5, m6, m7⟩ |
    ⟨m1, m2, m3, m4, m5, m6, m7⟩ | ⟨m1, m2, m3, m4, m5, m6, m7⟩
  · exact hRooted _ (fourPairVec_lt_all h0 h1 h2 h3) hleg
      (isMinRootedFourPairWord_of_le m1 m2 m3 m4 m5 m6 m7 h0 h1 h2 h3)
  · exact hasFourPairSdpBudget_unshift_vec hshift h0 h1 h2 h3
      (hRooted _ (fourPairVec_lt_all h1 h2 h3 hc0) hleg1
        (isMinRootedFourPairWord_of_le m2 m3 m4 m5 m6 m7 (by rw [hid0]; exact m1) h1 h2 h3 hc0))
  · refine hasFourPairSdpBudget_unshift_vec hshift h0 h1 h2 h3 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h1 h2 h3 hc0 ?_
    exact hRooted _ (fourPairVec_lt_all h2 h3 hc0 hc1) hleg2
      (isMinRootedFourPairWord_of_le m3 m4 m5 m6 m7
        (by rw [hid0]; exact m1) (by rw [hid1]; exact m2) h2 h3 hc0 hc1)
  · refine hasFourPairSdpBudget_unshift_vec hshift h0 h1 h2 h3 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h1 h2 h3 hc0 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h2 h3 hc0 hc1 ?_
    exact hRooted _ (fourPairVec_lt_all h3 hc0 hc1 hc2) hleg3
      (isMinRootedFourPairWord_of_le m4 m5 m6 m7
        (by rw [hid0]; exact m1) (by rw [hid1]; exact m2) (by rw [hid2]; exact m3) h3 hc0 hc1 hc2)
  · refine hasFourPairSdpBudget_unshift_vec hshift h0 h1 h2 h3 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h1 h2 h3 hc0 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h2 h3 hc0 hc1 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h3 hc0 hc1 hc2 ?_
    exact hRooted _ (fourPairVec_lt_all hc0 hc1 hc2 hc3) hleg4
      (isMinRootedFourPairWord_of_le m5 m6 m7
        (by rw [hid0]; exact m1) (by rw [hid1]; exact m2) (by rw [hid2]; exact m3) (by rw [hid3]; exact m4)
        hc0 hc1 hc2 hc3)
  · refine hasFourPairSdpBudget_unshift_vec hshift h0 h1 h2 h3 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h1 h2 h3 hc0 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h2 h3 hc0 hc1 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h3 hc0 hc1 hc2 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift hc0 hc1 hc2 hc3 ?_
    rw [hid0]
    exact hRooted _ (fourPairVec_lt_all hc1 hc2 hc3 h0) hleg5
      (isMinRootedFourPairWord_of_le m6 m7 m1
        (by rw [hid1]; exact m2) (by rw [hid2]; exact m3) (by rw [hid3]; exact m4) m5 hc1 hc2 hc3 h0)
  · refine hasFourPairSdpBudget_unshift_vec hshift h0 h1 h2 h3 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h1 h2 h3 hc0 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h2 h3 hc0 hc1 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h3 hc0 hc1 hc2 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift hc0 hc1 hc2 hc3 ?_
    rw [hid0]
    refine hasFourPairSdpBudget_unshift_vec hshift hc1 hc2 hc3 h0 ?_
    rw [hid1]
    exact hRooted _ (fourPairVec_lt_all hc2 hc3 h0 h1) hleg6
      (isMinRootedFourPairWord_of_le m7 m1 m2
        (by rw [hid2]; exact m3) (by rw [hid3]; exact m4) m5 m6 hc2 hc3 h0 h1)
  · refine hasFourPairSdpBudget_unshift_vec hshift h0 h1 h2 h3 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h1 h2 h3 hc0 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h2 h3 hc0 hc1 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift h3 hc0 hc1 hc2 ?_
    refine hasFourPairSdpBudget_unshift_vec hshift hc0 hc1 hc2 hc3 ?_
    rw [hid0]
    refine hasFourPairSdpBudget_unshift_vec hshift hc1 hc2 hc3 h0 ?_
    rw [hid1]
    refine hasFourPairSdpBudget_unshift_vec hshift hc2 hc3 h0 h1 ?_
    rw [hid2]
    exact hRooted _ (fourPairVec_lt_all hc3 h0 h1 h2) hleg7
      (isMinRootedFourPairWord_of_le m1 m2 m3
        (by rw [hid3]; exact m4) m5 m6 m7 hc3 h0 h1 h2)

/-- Indicator `1` if grid corner `(x, y)` lies in the boundary parallelogram for lag `L` in `[0, b]²`. -/
def cornerInParallelogram (b L x y : ℕ) : ℕ :=
  if x ≤ y + L ∧ y ≤ x + L ∧ L ≤ x + y ∧ x + y ≤ 2 * b - L then 1 else 0

/-- Twice the intersection area of unit bin cell `[a, a + 1] × [bp, bp + 1]` with the lag-`L`
boundary parallelogram (taking values `0`, `1`, or `2`). -/
def doubledParallelogramCellArea (b L a bp : ℕ) : ℕ :=
  (cornerInParallelogram b L a bp +
    cornerInParallelogram b L (a + 1) bp +
    cornerInParallelogram b L a (bp + 1) +
    cornerInParallelogram b L (a + 1) (bp + 1)) - 2

/-- Recursive natural-number summation `∑_{k = 0}^{m - 1} f k` for kernel `rfl` evaluation. -/
def natRangeSum (m : ℕ) (f : ℕ → ℕ) : ℕ :=
  match m with
  | 0 => 0
  | k + 1 => natRangeSum k f + f k

private lemma natRangeSum_eq_finset_sum (m : ℕ) (f : ℕ → ℕ) :
    (natRangeSum m f : ℝ) = ∑ k ∈ Finset.range m, (f k : ℝ) := by
  induction m with
  | zero => simp [natRangeSum]
  | succ k ih =>
      simp only [natRangeSum, Nat.cast_add, Finset.sum_range_succ]
      rw [ih]

/-- Twice the unnormalized integer boundary action of a `4`-pair `ℕ`-valued multi-bin table. -/
def fourPairTwiceNatAction (b q : ℕ) (natTbl : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  natRangeSum 4 (fun d =>
    if 1 ≤ d then
      (4 - d) *
        natRangeSum b (fun a =>
          natRangeSum b (fun bp =>
            doubledParallelogramCellArea b (q * d) a bp * natTbl d a bp))
    else 0)

/-- Normalized real multi-bin boundary action (coefficient of `π²` against half-trace budget `B`). -/
def fourPairMultiBinBoundaryAction (b q : ℕ) (tbl : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  (∑ d ∈ Finset.range 4,
    if 1 ≤ d then
      ((4 - d : ℕ) : ℝ) *
        ∑ a ∈ Finset.range b, ∑ bp ∈ Finset.range b,
          (doubledParallelogramCellArea b (q * d) a bp : ℝ) * tbl d a bp
    else 0) / (2 * (b : ℝ) ^ 2)

theorem fourPairMultiBinBoundaryAction_eq_of_nat (b q : ℕ) (natTbl : ℕ → ℕ → ℕ → ℕ) :
    fourPairMultiBinBoundaryAction b q (fun d a bp => (natTbl d a bp : ℝ)) =
      (fourPairTwiceNatAction b q natTbl : ℝ) / (2 * (b : ℝ) ^ 2) := by
  unfold fourPairMultiBinBoundaryAction fourPairTwiceNatAction
  congr 1
  rw [natRangeSum_eq_finset_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  by_cases hd : 1 ≤ d
  · simp only [hd, ↓reduceIte, Nat.cast_mul, natRangeSum_eq_finset_sum]
  · simp [hd]


/-! ## 4. Four-Pair Coarse Multi-Bin Escape (`n = 4, q = 1, b = 4`): Breaking `14 ζ(3) / π` -/

def fourPairCoarseNatTable (d a bp : ℕ) : ℕ :=
  match d with
  | 1 =>
    match a with
    | 0 =>
      match bp with
      | 0 => 250
      | 1 => 188
      | _ => 0
    | 1 =>
      match bp with
      | 0 => 188
      | 1 => 114
      | 2 => 113
      | _ => 0
    | 2 =>
      match bp with
      | 1 => 113
      | 2 => 114
      | 3 => 188
      | _ => 0
    | 3 =>
      match bp with
      | 2 => 188
      | 3 => 250
      | _ => 0
    | _ => 0
  | 2 =>
    match a with
    | 1 =>
      match bp with
      | 1 => 111
      | 2 => 111
      | _ => 0
    | 2 =>
      match bp with
      | 1 => 111
      | 2 => 111
      | _ => 0
    | _ => 0
  | 3 =>
    match a with
    | 0 =>
      match bp with
      | 2 => 188
      | 3 => 250
      | _ => 0
    | 1 =>
      match bp with
      | 1 => 113
      | 2 => 114
      | 3 => 188
      | _ => 0
    | 2 =>
      match bp with
      | 0 => 188
      | 1 => 114
      | 2 => 113
      | _ => 0
    | 3 =>
      match bp with
      | 0 => 250
      | 1 => 188
      | _ => 0
    | _ => 0
  | _ => 0

private lemma coarseSym_rev_sym :
    ∀ d a bp : ℕ, 1 ≤ d → d ≤ 3 → a < 4 → bp < 4 →
      (fourPairCoarseNatTable d bp a : ℝ) = (fourPairCoarseNatTable d a bp : ℝ) := by
  intro d a bp hd1 hd3 ha hbp
  have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  have ha_c : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hbp_c : bp = 0 ∨ bp = 1 ∨ bp = 2 ∨ bp = 3 := by omega
  rcases hd with rfl | rfl | rfl <;>
    rcases ha_c with rfl | rfl | rfl | rfl <;>
    rcases hbp_c with rfl | rfl | rfl | rfl <;>
    rfl

private lemma coarseSym_shift_sym :
    ∀ d a bp : ℕ, 1 ≤ d → d ≤ 3 → a < 4 → bp < 4 →
      (fourPairCoarseNatTable (4 - d) bp (4 - 1 - a) : ℝ) = (fourPairCoarseNatTable d a bp : ℝ) := by
  intro d a bp hd1 hd3 ha hbp
  have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  have ha_c : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hbp_c : bp = 0 ∨ bp = 1 ∨ bp = 2 ∨ bp = 3 := by omega
  rcases hd with rfl | rfl | rfl <;>
    rcases ha_c with rfl | rfl | rfl | rfl <;>
    rcases hbp_c with rfl | rfl | rfl | rfl <;>
    rfl


private lemma coarseOrbitCertAlpha :
    HasFourPairSdpBudget (fun d a bp => (fourPairCoarseNatTable d a bp : ℝ)) (1090 / 2)
      (fourPairVec 0 0 1 2) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairCoarseNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 0 0 1 2
  let dv : Fin 4 → ℝ := fourPairRealVec 375 375 170 170
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (250 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (0 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (188 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (188 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (0 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (113 : ℕ) := rfl
  have hd0 : dv 0 = 375 := rfl
  have hd1 : dv 1 = 375 := rfl
  have hd2 : dv 2 = 170 := rfl
  have hd3 : dv 3 = 170 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma coarseOrbitCertBeta :
    HasFourPairSdpBudget (fun d a bp => (fourPairCoarseNatTable d a bp : ℝ)) (1090 / 2)
      (fourPairVec 0 1 1 2) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairCoarseNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 0 1 1 2
  let dv : Fin 4 → ℝ := fourPairRealVec 303 316 153 317
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (188 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (0 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (188 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (114 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (111 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (113 : ℕ) := rfl
  have hd0 : dv 0 = 303 := rfl
  have hd1 : dv 1 = 316 := rfl
  have hd2 : dv 2 = 153 := rfl
  have hd3 : dv 3 = 317 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma coarseOrbitCertGamma :
    HasFourPairSdpBudget (fun d a bp => (fourPairCoarseNatTable d a bp : ℝ)) (1090 / 2)
      (fourPairVec 1 1 1 1) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairCoarseNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 1 1 1 1
  let dv : Fin 4 → ℝ := fourPairRealVec 272 272 272 272
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (114 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (111 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (113 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (114 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (111 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (114 : ℕ) := rfl
  have hd0 : dv 0 = 272 := rfl
  have hd1 : dv 1 = 272 := rfl
  have hd2 : dv 2 = 272 := rfl
  have hd3 : dv 3 = 272 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma coarseOrbitCertDelta :
    HasFourPairSdpBudget (fun d a bp => (fourPairCoarseNatTable d a bp : ℝ)) (1090 / 2)
      (fourPairVec 1 1 2 1) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairCoarseNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 1 1 2 1
  let dv : Fin 4 → ℝ := fourPairRealVec 258 259 292 279
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (114 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (111 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (113 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (113 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (111 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (113 : ℕ) := rfl
  have hd0 : dv 0 = 258 := rfl
  have hd1 : dv 1 = 259 := rfl
  have hd2 : dv 2 = 292 := rfl
  have hd3 : dv 3 = 279 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num

private lemma coarseRootedBudget (r : Fin 4 → ℕ)
    (hb : ∀ i : Fin 4, r i < 4)
    (hleg : IsLegalFourPairWord 4 1 r)
    (hroot : IsMinRootedFourPairWord 4 r) :
    HasFourPairSdpBudget (fun d a bp => (fourPairCoarseNatTable d a bp : ℝ)) (1090 / 2) r := by
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  obtain ⟨⟨hl01a, hl01b⟩, ⟨hl12a, hl12b⟩, ⟨hl23a, hl23b⟩, ⟨hl30a, hl30b⟩⟩ := hleg
  obtain ⟨hr01, hr02, hr03, hc00, hc01, hc02, hc03⟩ := hroot
  have h_split_0 : r 0 = 0 ∨ r 0 = 1 := by omega
  rcases h_split_0 with h_c0 | h_rest_0_0
  ·
    have h_split_1 : r 1 = 0 ∨ r 1 = 1 := by omega
    rcases h_split_1 with h_c1 | h_rest_1_0
    ·
      have h_c2 : r 2 = 1 := by omega
      have h_c3 : r 3 = 2 := by omega
      have hcert := coarseOrbitCertAlpha
      have hr_eq : r = fourPairVec 0 0 1 2 := by
        ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
      rw [hr_eq]; exact hcert
    ·
      have h_c1 : r 1 = 1 := h_rest_1_0
      have h_split_2 : r 2 = 1 ∨ r 2 = 2 := by omega
      rcases h_split_2 with h_c2 | h_rest_2_0
      ·
        have h_c3 : r 3 = 2 := by omega
        have hcert := coarseOrbitCertBeta
        have hr_eq : r = fourPairVec 0 1 1 2 := by
          ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
        rw [hr_eq]; exact hcert
      ·
        have h_c2 : r 2 = 2 := h_rest_2_0
        have h_split_3 : r 3 = 2 ∨ r 3 = 3 := by omega
        rcases h_split_3 with h_c3 | h_rest_3_0
        ·
          have hcert := (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 4) coarseSym_rev_sym (by omega) (by omega) (by omega) (by omega) coarseOrbitCertBeta))))
          have hr_eq : r = fourPairVec 0 1 2 2 := by
            ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
          rw [hr_eq]; exact hcert
        ·
          have h_c3 : r 3 = 3 := h_rest_3_0
          have hcert := (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) coarseOrbitCertAlpha)
          have hr_eq : r = fourPairVec 0 1 2 3 := by
            ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
          rw [hr_eq]; exact hcert
  ·
    have h_c0 : r 0 = 1 := h_rest_0_0
    have h_split_1 : r 1 = 1 ∨ r 1 = 2 := by omega
    rcases h_split_1 with h_c1 | h_rest_1_0
    ·
      have h_split_2 : r 2 = 1 ∨ r 2 = 2 := by omega
      rcases h_split_2 with h_c2 | h_rest_2_0
      ·
        have h_split_3 : r 3 = 1 ∨ r 3 = 2 := by omega
        rcases h_split_3 with h_c3 | h_rest_3_0
        ·
          have hcert := coarseOrbitCertGamma
          have hr_eq : r = fourPairVec 1 1 1 1 := by
            ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
          rw [hr_eq]; exact hcert
        ·
          have h_c3 : r 3 = 2 := h_rest_3_0
          have hcert := (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) coarseOrbitCertGamma)
          have hr_eq : r = fourPairVec 1 1 1 2 := by
            ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
          rw [hr_eq]; exact hcert
      ·
        have h_c2 : r 2 = 2 := h_rest_2_0
        have h_split_3 : r 3 = 1 ∨ r 3 = 2 := by omega
        rcases h_split_3 with h_c3 | h_rest_3_0
        ·
          have hcert := coarseOrbitCertDelta
          have hr_eq : r = fourPairVec 1 1 2 1 := by
            ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
          rw [hr_eq]; exact hcert
        ·
          have h_c3 : r 3 = 2 := h_rest_3_0
          have hcert := (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) coarseOrbitCertGamma))
          have hr_eq : r = fourPairVec 1 1 2 2 := by
            ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
          rw [hr_eq]; exact hcert
    ·
      have h_c1 : r 1 = 2 := h_rest_1_0
      have h_split_2 : r 2 = 1 ∨ r 2 = 2 := by omega
      rcases h_split_2 with h_c2 | h_rest_2_0
      ·
        have h_split_3 : r 3 = 1 ∨ r 3 = 2 := by omega
        rcases h_split_3 with h_c3 | h_rest_3_0
        ·
          have hcert := (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) coarseOrbitCertDelta))))))
          have hr_eq : r = fourPairVec 1 2 1 1 := by
            ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
          rw [hr_eq]; exact hcert
        ·
          have h_c3 : r 3 = 2 := h_rest_3_0
          have hcert := (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) coarseOrbitCertDelta)
          have hr_eq : r = fourPairVec 1 2 1 2 := by
            ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
          rw [hr_eq]; exact hcert
      ·
        have h_c2 : r 2 = 2 := h_rest_2_0
        have h_split_3 : r 3 = 1 ∨ r 3 = 2 := by omega
        rcases h_split_3 with h_c3 | h_rest_3_0
        ·
          have hcert := (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) coarseOrbitCertDelta)))
          have hr_eq : r = fourPairVec 1 2 2 1 := by
            ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
          rw [hr_eq]; exact hcert
        ·
          have h_c3 : r 3 = 2 := h_rest_3_0
          have hcert := (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 4) coarseSym_shift_sym (by omega) (by omega) (by omega) (by omega) coarseOrbitCertGamma)))
          have hr_eq : r = fourPairVec 1 2 2 2 := by
            ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
          rw [hr_eq]; exact hcert

private lemma fourPairCoarseTwiceNatAction_eq :
    fourPairTwiceNatAction 4 1 fourPairCoarseNatTable = 9512 := rfl

/-- **Four-Pair Coarse Multi-Bin Certificate (`n = 4, q = 1, b = 4`)**:
every Lipschitz-legal `4`-bin word admits a diagonal-SDP witness of half-trace `≤ 545`,
and the normalized boundary action is `1189 / 4`, yielding normalized filling-area ratio
`1189 / 2180 ≈ 0.54541284` (including nonorientable fillings via `signedRowHalfSum_le_trace_half`). -/
theorem fourPairCoarseMultiBinCertificate :
    fourPairMultiBinBoundaryAction 4 1 (fun d a bp => (fourPairCoarseNatTable d a bp : ℝ)) =
      1189 / 4 ∧
    (∀ r : Fin 4 → ℕ, (∀ i : Fin 4, r i < 4) → IsLegalFourPairWord 4 1 r →
      HasFourPairSdpBudget (fun d a bp => (fourPairCoarseNatTable d a bp : ℝ)) (1090 / 2) r) ∧
    ((1189 / 4 : ℝ) / (1090 / 2) = 1189 / 2180) := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [fourPairMultiBinBoundaryAction_eq_of_nat, fourPairCoarseTwiceNatAction_eq]
    norm_num
  · intro r hr hleg
    exact budget_of_rooted_budget coarseSym_shift_sym coarseRootedBudget r hr hleg

/-- **Breaking the Universal Position-Independent Fourier Barrier at `n = 4`**:
the four-pair, four-bin ratio `1189 / 2180` strictly exceeds `posIndepSdpBarrierSeq N`
for **every** `N ≥ 2`. -/
theorem fourPairCoarseMultiBinExceedsAllPosIndepSdp {N : ℕ} (hN : 2 ≤ N) :
    posIndepSdpBarrierSeq N < 1189 / 2180 := by
  have hceil := posIndepSdpBarrier_lt_universalCeiling hN
  linarith

/-! ## 5. Four-Pair Refined Multi-Bin Certificate (`n = 4, q = 2, b = 8`): Exceeding Züst's `ℓ_∞⁴` Filling Mass `(11 / 20) π²` -/

def fourPairRefinedNatTable (d a bp : ℕ) : ℕ :=
  match d with
  | 1 =>
    match a with
    | 0 =>
      match bp with
      | 1 => 242
      | 2 => 150
      | _ => 0
    | 1 =>
      match bp with
      | 0 => 242
      | 1 => 236
      | 2 => 152
      | 3 => 52
      | _ => 0
    | 2 =>
      match bp with
      | 0 => 150
      | 1 => 152
      | 2 => 120
      | 3 => 57
      | 4 => 38
      | _ => 0
    | 3 =>
      match bp with
      | 1 => 52
      | 2 => 57
      | 3 => 23
      | 4 => 16
      | 5 => 38
      | _ => 0
    | 4 =>
      match bp with
      | 2 => 38
      | 3 => 16
      | 4 => 23
      | 5 => 57
      | 6 => 52
      | _ => 0
    | 5 =>
      match bp with
      | 3 => 38
      | 4 => 57
      | 5 => 120
      | 6 => 152
      | 7 => 150
      | _ => 0
    | 6 =>
      match bp with
      | 4 => 52
      | 5 => 152
      | 6 => 236
      | 7 => 242
      | _ => 0
    | 7 =>
      match bp with
      | 5 => 150
      | 6 => 242
      | _ => 0
    | _ => 0
  | 2 =>
    match a with
    | 0 =>
      match bp with
      | 3 => 134
      | 4 => 134
      | _ => 0
    | 1 =>
      match bp with
      | 2 => 41
      | 3 => 137
      | 4 => 137
      | 5 => 41
      | _ => 0
    | 2 =>
      match bp with
      | 1 => 41
      | 2 => 123
      | 3 => 190
      | 4 => 190
      | 5 => 123
      | 6 => 41
      | _ => 0
    | 3 =>
      match bp with
      | 0 => 134
      | 1 => 137
      | 2 => 190
      | 3 => 250
      | 4 => 250
      | 5 => 190
      | 6 => 137
      | 7 => 134
      | _ => 0
    | 4 =>
      match bp with
      | 0 => 134
      | 1 => 137
      | 2 => 190
      | 3 => 250
      | 4 => 250
      | 5 => 190
      | 6 => 137
      | 7 => 134
      | _ => 0
    | 5 =>
      match bp with
      | 1 => 41
      | 2 => 123
      | 3 => 190
      | 4 => 190
      | 5 => 123
      | 6 => 41
      | _ => 0
    | 6 =>
      match bp with
      | 2 => 41
      | 3 => 137
      | 4 => 137
      | 5 => 41
      | _ => 0
    | 7 =>
      match bp with
      | 3 => 134
      | 4 => 134
      | _ => 0
    | _ => 0
  | 3 =>
    match a with
    | 0 =>
      match bp with
      | 5 => 150
      | 6 => 242
      | _ => 0
    | 1 =>
      match bp with
      | 4 => 52
      | 5 => 152
      | 6 => 236
      | 7 => 242
      | _ => 0
    | 2 =>
      match bp with
      | 3 => 38
      | 4 => 57
      | 5 => 120
      | 6 => 152
      | 7 => 150
      | _ => 0
    | 3 =>
      match bp with
      | 2 => 38
      | 3 => 16
      | 4 => 23
      | 5 => 57
      | 6 => 52
      | _ => 0
    | 4 =>
      match bp with
      | 1 => 52
      | 2 => 57
      | 3 => 23
      | 4 => 16
      | 5 => 38
      | _ => 0
    | 5 =>
      match bp with
      | 0 => 150
      | 1 => 152
      | 2 => 120
      | 3 => 57
      | 4 => 38
      | _ => 0
    | 6 =>
      match bp with
      | 0 => 242
      | 1 => 236
      | 2 => 152
      | 3 => 52
      | _ => 0
    | 7 =>
      match bp with
      | 1 => 242
      | 2 => 150
      | _ => 0
    | _ => 0
  | _ => 0

private lemma refinedSym_rev_sym :
    ∀ d a bp : ℕ, 1 ≤ d → d ≤ 3 → a < 8 → bp < 8 →
      (fourPairRefinedNatTable d bp a : ℝ) = (fourPairRefinedNatTable d a bp : ℝ) := by
  intro d a bp hd1 hd3 ha hbp
  have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  have ha_c : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  have hbp_c : bp = 0 ∨ bp = 1 ∨ bp = 2 ∨ bp = 3 ∨ bp = 4 ∨ bp = 5 ∨ bp = 6 ∨ bp = 7 := by omega
  rcases hd with rfl | rfl | rfl <;>
    rcases ha_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hbp_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl

private lemma refinedSym_shift_sym :
    ∀ d a bp : ℕ, 1 ≤ d → d ≤ 3 → a < 8 → bp < 8 →
      (fourPairRefinedNatTable (4 - d) bp (8 - 1 - a) : ℝ) = (fourPairRefinedNatTable d a bp : ℝ) := by
  intro d a bp hd1 hd3 ha hbp
  have hd : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  have ha_c : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  have hbp_c : bp = 0 ∨ bp = 1 ∨ bp = 2 ∨ bp = 3 ∨ bp = 4 ∨ bp = 5 ∨ bp = 6 ∨ bp = 7 := by omega
  rcases hd with rfl | rfl | rfl <;>
    rcases ha_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hbp_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rfl


private lemma refinedOrbitCertAlpha :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 0 1 3 5) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 0 1 3 5
  let dv : Fin 4 → ℝ := fourPairRealVec 510 275 169 169
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (242 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (134 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (150 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (52 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (41 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (38 : ℕ) := rfl
  have hd0 : dv 0 = 510 := rfl
  have hd1 : dv 1 = 275 := rfl
  have hd2 : dv 2 = 169 := rfl
  have hd3 : dv 3 = 169 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertBeta :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 0 2 3 5) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 0 2 3 5
  let dv : Fin 4 → ℝ := fourPairRealVec 327 278 259 260
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (150 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (134 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (150 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (57 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (123 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (38 : ℕ) := rfl
  have hd0 : dv 0 = 327 := rfl
  have hd1 : dv 1 = 278 := rfl
  have hd2 : dv 2 = 259 := rfl
  have hd3 : dv 3 = 260 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertGamma :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 1 1 2 4) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 1 1 2 4
  let dv : Fin 4 → ℝ := fourPairRealVec 266 475 191 192
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (236 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (41 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (52 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (152 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (137 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (38 : ℕ) := rfl
  have hd0 : dv 0 = 266 := rfl
  have hd1 : dv 1 = 475 := rfl
  have hd2 : dv 2 = 191 := rfl
  have hd3 : dv 3 = 192 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertDelta :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 1 1 3 4) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 1 1 3 4
  let dv : Fin 4 → ℝ := fourPairRealVec 361 360 201 201
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (236 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (137 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (52 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (52 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (137 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (16 : ℕ) := rfl
  have hd0 : dv 0 = 361 := rfl
  have hd1 : dv 1 = 360 := rfl
  have hd2 : dv 2 = 201 := rfl
  have hd3 : dv 3 = 201 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertEpsilon :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 1 2 2 4) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 1 2 2 4
  let dv : Fin 4 → ℝ := fourPairRealVec 286 302 256 256
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (152 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (41 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (52 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (120 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (190 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (38 : ℕ) := rfl
  have hd0 : dv 0 = 286 := rfl
  have hd1 : dv 1 = 302 := rfl
  have hd2 : dv 2 = 256 := rfl
  have hd3 : dv 3 = 256 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertZeta :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 1 2 3 4) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 1 2 3 4
  let dv : Fin 4 → ℝ := fourPairRealVec 254 319 284 254
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (152 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (137 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (52 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (57 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (190 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (16 : ℕ) := rfl
  have hd0 : dv 0 = 254 := rfl
  have hd1 : dv 1 = 319 := rfl
  have hd2 : dv 2 = 284 := rfl
  have hd3 : dv 3 = 254 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertEta :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 1 2 3 5) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 1 2 3 5
  let dv : Fin 4 → ℝ := fourPairRealVec 388 279 229 229
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (152 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (137 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (152 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (57 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (123 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (38 : ℕ) := rfl
  have hd0 : dv 0 = 388 := rfl
  have hd1 : dv 1 = 279 := rfl
  have hd2 : dv 2 = 229 := rfl
  have hd3 : dv 3 = 229 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertTheta :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 1 2 4 4) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 1 2 4 4
  let dv : Fin 4 → ℝ := fourPairRealVec 300 276 264 264
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (152 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (137 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (52 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (38 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (190 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (23 : ℕ) := rfl
  have hd0 : dv 0 = 300 := rfl
  have hd1 : dv 1 = 276 := rfl
  have hd2 : dv 2 = 264 := rfl
  have hd3 : dv 3 = 264 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertIota :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 1 3 2 4) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 1 3 2 4
  let dv : Fin 4 → ℝ := fourPairRealVec 275 276 265 268
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (52 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (41 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (52 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (57 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (250 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (38 : ℕ) := rfl
  have hd0 : dv 0 = 275 := rfl
  have hd1 : dv 1 = 276 := rfl
  have hd2 : dv 2 = 265 := rfl
  have hd3 : dv 3 = 268 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertKappa :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 1 3 3 4) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 1 3 3 4
  let dv : Fin 4 → ℝ := fourPairRealVec 275 272 268 269
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (52 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (137 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (52 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (23 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (250 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (16 : ℕ) := rfl
  have hd0 : dv 0 = 275 := rfl
  have hd1 : dv 1 = 272 := rfl
  have hd2 : dv 2 = 268 := rfl
  have hd3 : dv 3 = 269 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertLambda :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 2 2 2 3) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 2 2 2 3
  let dv : Fin 4 → ℝ := fourPairRealVec 253 337 283 253
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (120 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (123 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (38 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (120 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (190 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (57 : ℕ) := rfl
  have hd0 : dv 0 = 253 := rfl
  have hd1 : dv 1 = 337 := rfl
  have hd2 : dv 2 = 283 := rfl
  have hd3 : dv 3 = 253 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertMu :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 2 2 3 3) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 2 2 3 3
  let dv : Fin 4 → ℝ := fourPairRealVec 269 310 276 269
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (120 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (190 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (38 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (57 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (190 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (23 : ℕ) := rfl
  have hd0 : dv 0 = 269 := rfl
  have hd1 : dv 1 = 310 := rfl
  have hd2 : dv 2 = 276 := rfl
  have hd3 : dv 3 = 269 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertNu :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 2 2 3 4) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 2 2 3 4
  let dv : Fin 4 → ℝ := fourPairRealVec 317 317 246 246
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (120 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (190 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (57 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (57 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (190 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (16 : ℕ) := rfl
  have hd0 : dv 0 = 317 := rfl
  have hd1 : dv 1 = 317 := rfl
  have hd2 : dv 2 = 246 := rfl
  have hd3 : dv 3 = 246 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertXi :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 2 2 4 3) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 2 2 4 3
  let dv : Fin 4 → ℝ := fourPairRealVec 280 277 269 270
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (120 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (190 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (38 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (38 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (190 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (16 : ℕ) := rfl
  have hd0 : dv 0 = 280 := rfl
  have hd1 : dv 1 = 277 := rfl
  have hd2 : dv 2 = 269 := rfl
  have hd3 : dv 3 = 270 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertOmicron :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 2 3 2 3) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 2 3 2 3
  let dv : Fin 4 → ℝ := fourPairRealVec 270 304 270 272
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (57 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (123 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (38 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (57 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (250 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (57 : ℕ) := rfl
  have hd0 : dv 0 = 270 := rfl
  have hd1 : dv 1 = 304 := rfl
  have hd2 : dv 2 = 270 := rfl
  have hd3 : dv 3 = 272 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertPi :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 2 3 3 3) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 2 3 3 3
  let dv : Fin 4 → ℝ := fourPairRealVec 270 288 291 271
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (57 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (190 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (38 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (23 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (250 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (23 : ℕ) := rfl
  have hd0 : dv 0 = 270 := rfl
  have hd1 : dv 1 = 288 := rfl
  have hd2 : dv 2 = 291 := rfl
  have hd3 : dv 3 = 271 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertRho :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 2 3 3 4) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 2 3 3 4
  let dv : Fin 4 → ℝ := fourPairRealVec 274 300 274 275
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (57 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (190 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (57 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (23 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (250 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (16 : ℕ) := rfl
  have hd0 : dv 0 = 274 := rfl
  have hd1 : dv 1 = 300 := rfl
  have hd2 : dv 2 = 274 := rfl
  have hd3 : dv 3 = 275 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertSigma :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 2 3 4 3) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 2 3 4 3
  let dv : Fin 4 → ℝ := fourPairRealVec 276 279 272 273
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (57 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (190 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (38 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (16 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (250 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (16 : ℕ) := rfl
  have hd0 : dv 0 = 276 := rfl
  have hd1 : dv 1 = 279 := rfl
  have hd2 : dv 2 = 272 := rfl
  have hd3 : dv 3 = 273 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertTau :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 2 3 5 3) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 2 3 5 3
  let dv : Fin 4 → ℝ := fourPairRealVec 278 276 273 273
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (57 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (123 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (38 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (38 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (250 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (38 : ℕ) := rfl
  have hd0 : dv 0 = 278 := rfl
  have hd1 : dv 1 = 276 := rfl
  have hd2 : dv 2 = 273 := rfl
  have hd3 : dv 3 = 273 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertUpsilon :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 2 4 3 3) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 2 4 3 3
  let dv : Fin 4 → ℝ := fourPairRealVec 268 270 271 273
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (38 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (190 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (38 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (16 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (250 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (23 : ℕ) := rfl
  have hd0 : dv 0 = 268 := rfl
  have hd1 : dv 1 = 270 := rfl
  have hd2 : dv 2 = 271 := rfl
  have hd3 : dv 3 = 273 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertPhi :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 3 3 3 3) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 3 3 3 3
  let dv : Fin 4 → ℝ := fourPairRealVec 271 288 290 272
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (23 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (250 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (16 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (23 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (250 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (23 : ℕ) := rfl
  have hd0 : dv 0 = 271 := rfl
  have hd1 : dv 1 = 288 := rfl
  have hd2 : dv 2 = 290 := rfl
  have hd3 : dv 3 = 272 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
private lemma refinedOrbitCertChi :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2)
      (fourPairVec 3 3 4 3) := by
  let tbl : ℕ → ℕ → ℕ → ℝ := fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)
  let rv : Fin 4 → ℕ := fourPairVec 3 3 4 3
  let dv : Fin 4 → ℝ := fourPairRealVec 280 277 272 272
  have hw01 : fourPairMultiBinMatrix tbl rv 0 1 = (23 : ℕ) := rfl
  have hw02 : fourPairMultiBinMatrix tbl rv 0 2 = (250 : ℕ) := rfl
  have hw03 : fourPairMultiBinMatrix tbl rv 0 3 = (16 : ℕ) := rfl
  have hw12 : fourPairMultiBinMatrix tbl rv 1 2 = (16 : ℕ) := rfl
  have hw13 : fourPairMultiBinMatrix tbl rv 1 3 = (250 : ℕ) := rfl
  have hw23 : fourPairMultiBinMatrix tbl rv 2 3 = (16 : ℕ) := rfl
  have hd0 : dv 0 = 280 := rfl
  have hd1 : dv 1 = 277 := rfl
  have hd2 : dv 2 = 272 := rfl
  have hd3 : dv 3 = 272 := rfl
  refine ⟨dv, ?_, ?_⟩
  · refine isHermitianDiagDominant_of_four_leading_minors_pos (fourPairMultiBinMatrix_skew tbl rv) ?_ ?_ ?_ ?_
    · unfold hermitianMinorAlpha; rw [hd0]; norm_num
    · unfold hermitianMinorBeta; rw [hd0, hd1, hw01]; norm_num
    · unfold hermitianMinorGamma; rw [hd0, hd1, hd2, hw01, hw02, hw12]; norm_num
    · unfold hermitianMinorDelta; rw [hd0, hd1, hd2, hd3, hw01, hw02, hw03, hw12, hw13, hw23]; norm_num
  · rw [Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num

private lemma refinedRootedBudget (r : Fin 4 → ℕ)
    (hb : ∀ i : Fin 4, r i < 8)
    (hleg : IsLegalFourPairWord 8 2 r)
    (hroot : IsMinRootedFourPairWord 8 r) :
    HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2) r := by
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  obtain ⟨⟨hl01a, hl01b⟩, ⟨hl12a, hl12b⟩, ⟨hl23a, hl23b⟩, ⟨hl30a, hl30b⟩⟩ := hleg
  obtain ⟨hr01, hr02, hr03, hc00, hc01, hc02, hc03⟩ := hroot
  have h_split_0 : r 0 = 0 ∨ r 0 = 1 ∨ r 0 = 2 ∨ r 0 = 3 := by omega
  rcases h_split_0 with h_c0 | h_rest_0_0
  ·
    have h_split_1 : r 1 = 1 ∨ r 1 = 2 := by omega
    rcases h_split_1 with h_c1 | h_rest_1_0
    ·
      have h_c2 : r 2 = 3 := by omega
      have h_c3 : r 3 = 5 := by omega
      have hcert := refinedOrbitCertAlpha
      have hr_eq : r = fourPairVec 0 1 3 5 := by
        ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
      rw [hr_eq]; exact hcert
    ·
      have h_c1 : r 1 = 2 := h_rest_1_0
      have h_split_2 : r 2 = 3 ∨ r 2 = 4 := by omega
      rcases h_split_2 with h_c2 | h_rest_2_0
      ·
        have h_c3 : r 3 = 5 := by omega
        have hcert := refinedOrbitCertBeta
        have hr_eq : r = fourPairVec 0 2 3 5 := by
          ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
        rw [hr_eq]; exact hcert
      ·
        have h_c2 : r 2 = 4 := h_rest_2_0
        have h_split_3 : r 3 = 5 ∨ r 3 = 6 := by omega
        rcases h_split_3 with h_c3 | h_rest_3_0
        ·
          have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertBeta))))
          have hr_eq : r = fourPairVec 0 2 4 5 := by
            ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
          rw [hr_eq]; exact hcert
        ·
          have h_c3 : r 3 = 6 := h_rest_3_0
          have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertAlpha))))
          have hr_eq : r = fourPairVec 0 2 4 6 := by
            ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
          rw [hr_eq]; exact hcert
  ·
    rcases h_rest_0_0 with h_c0 | h_rest_0_1
    ·
      have h_split_1 : r 1 = 1 ∨ r 1 = 2 ∨ r 1 = 3 := by omega
      rcases h_split_1 with h_c1 | h_rest_1_0
      ·
        have h_split_2 : r 2 = 2 ∨ r 2 = 3 := by omega
        rcases h_split_2 with h_c2 | h_rest_2_0
        ·
          have h_c3 : r 3 = 4 := by omega
          have hcert := refinedOrbitCertGamma
          have hr_eq : r = fourPairVec 1 1 2 4 := by
            ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
          rw [hr_eq]; exact hcert
        ·
          have h_c2 : r 2 = 3 := h_rest_2_0
          have h_split_3 : r 3 = 4 ∨ r 3 = 5 := by omega
          rcases h_split_3 with h_c3 | h_rest_3_0
          ·
            have hcert := refinedOrbitCertDelta
            have hr_eq : r = fourPairVec 1 1 3 4 := by
              ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
            rw [hr_eq]; exact hcert
          ·
            have h_c3 : r 3 = 5 := h_rest_3_0
            have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertGamma)))
            have hr_eq : r = fourPairVec 1 1 3 5 := by
              ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
            rw [hr_eq]; exact hcert
      ·
        rcases h_rest_1_0 with h_c1 | h_rest_1_1
        ·
          have h_split_2 : r 2 = 2 ∨ r 2 = 3 ∨ r 2 = 4 := by omega
          rcases h_split_2 with h_c2 | h_rest_2_0
          ·
            have h_c3 : r 3 = 4 := by omega
            have hcert := refinedOrbitCertEpsilon
            have hr_eq : r = fourPairVec 1 2 2 4 := by
              ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
            rw [hr_eq]; exact hcert
          ·
            rcases h_rest_2_0 with h_c2 | h_rest_2_1
            ·
              have h_split_3 : r 3 = 4 ∨ r 3 = 5 := by omega
              rcases h_split_3 with h_c3 | h_rest_3_0
              ·
                have hcert := refinedOrbitCertZeta
                have hr_eq : r = fourPairVec 1 2 3 4 := by
                  ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                rw [hr_eq]; exact hcert
              ·
                have h_c3 : r 3 = 5 := h_rest_3_0
                have hcert := refinedOrbitCertEta
                have hr_eq : r = fourPairVec 1 2 3 5 := by
                  ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                rw [hr_eq]; exact hcert
            ·
              have h_c2 : r 2 = 4 := h_rest_2_1
              have h_split_3 : r 3 = 4 ∨ r 3 = 5 ∨ r 3 = 6 := by omega
              rcases h_split_3 with h_c3 | h_rest_3_0
              ·
                have hcert := refinedOrbitCertTheta
                have hr_eq : r = fourPairVec 1 2 4 4 := by
                  ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                rw [hr_eq]; exact hcert
              ·
                rcases h_rest_3_0 with h_c3 | h_rest_3_1
                ·
                  have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertEta))))
                  have hr_eq : r = fourPairVec 1 2 4 5 := by
                    ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                  rw [hr_eq]; exact hcert
                ·
                  have h_c3 : r 3 = 6 := h_rest_3_1
                  have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertGamma)
                  have hr_eq : r = fourPairVec 1 2 4 6 := by
                    ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                  rw [hr_eq]; exact hcert
        ·
          have h_c1 : r 1 = 3 := h_rest_1_1
          have h_split_2 : r 2 = 2 ∨ r 2 = 3 ∨ r 2 = 4 ∨ r 2 = 5 := by omega
          rcases h_split_2 with h_c2 | h_rest_2_0
          ·
            have h_c3 : r 3 = 4 := by omega
            have hcert := refinedOrbitCertIota
            have hr_eq : r = fourPairVec 1 3 2 4 := by
              ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
            rw [hr_eq]; exact hcert
          ·
            rcases h_rest_2_0 with h_c2 | h_rest_2_1
            ·
              have h_split_3 : r 3 = 4 ∨ r 3 = 5 := by omega
              rcases h_split_3 with h_c3 | h_rest_3_0
              ·
                have hcert := refinedOrbitCertKappa
                have hr_eq : r = fourPairVec 1 3 3 4 := by
                  ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                rw [hr_eq]; exact hcert
              ·
                have h_c3 : r 3 = 5 := h_rest_3_0
                have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertTheta))))
                have hr_eq : r = fourPairVec 1 3 3 5 := by
                  ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                rw [hr_eq]; exact hcert
            ·
              rcases h_rest_2_1 with h_c2 | h_rest_2_2
              ·
                have h_split_3 : r 3 = 4 ∨ r 3 = 5 ∨ r 3 = 6 := by omega
                rcases h_split_3 with h_c3 | h_rest_3_0
                ·
                  have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertKappa))))
                  have hr_eq : r = fourPairVec 1 3 4 4 := by
                    ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                  rw [hr_eq]; exact hcert
                ·
                  rcases h_rest_3_0 with h_c3 | h_rest_3_1
                  ·
                    have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertZeta))))
                    have hr_eq : r = fourPairVec 1 3 4 5 := by
                      ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                    rw [hr_eq]; exact hcert
                  ·
                    have h_c3 : r 3 = 6 := h_rest_3_1
                    have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertDelta)
                    have hr_eq : r = fourPairVec 1 3 4 6 := by
                      ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                    rw [hr_eq]; exact hcert
              ·
                have h_c2 : r 2 = 5 := h_rest_2_2
                have h_split_3 : r 3 = 4 ∨ r 3 = 5 ∨ r 3 = 6 := by omega
                rcases h_split_3 with h_c3 | h_rest_3_0
                ·
                  have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertIota))))
                  have hr_eq : r = fourPairVec 1 3 5 4 := by
                    ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                  rw [hr_eq]; exact hcert
                ·
                  rcases h_rest_3_0 with h_c3 | h_rest_3_1
                  ·
                    have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertEpsilon))))
                    have hr_eq : r = fourPairVec 1 3 5 5 := by
                      ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                    rw [hr_eq]; exact hcert
                  ·
                    have h_c3 : r 3 = 6 := h_rest_3_1
                    have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertGamma))))
                    have hr_eq : r = fourPairVec 1 3 5 6 := by
                      ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                    rw [hr_eq]; exact hcert
    ·
      rcases h_rest_0_1 with h_c0 | h_rest_0_2
      ·
        have h_split_1 : r 1 = 2 ∨ r 1 = 3 ∨ r 1 = 4 := by omega
        rcases h_split_1 with h_c1 | h_rest_1_0
        ·
          have h_split_2 : r 2 = 2 ∨ r 2 = 3 ∨ r 2 = 4 := by omega
          rcases h_split_2 with h_c2 | h_rest_2_0
          ·
            have h_split_3 : r 3 = 3 ∨ r 3 = 4 := by omega
            rcases h_split_3 with h_c3 | h_rest_3_0
            ·
              have hcert := refinedOrbitCertLambda
              have hr_eq : r = fourPairVec 2 2 2 3 := by
                ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
              rw [hr_eq]; exact hcert
            ·
              have h_c3 : r 3 = 4 := h_rest_3_0
              have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertLambda))
              have hr_eq : r = fourPairVec 2 2 2 4 := by
                ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
              rw [hr_eq]; exact hcert
          ·
            rcases h_rest_2_0 with h_c2 | h_rest_2_1
            ·
              have h_split_3 : r 3 = 3 ∨ r 3 = 4 ∨ r 3 = 5 := by omega
              rcases h_split_3 with h_c3 | h_rest_3_0
              ·
                have hcert := refinedOrbitCertMu
                have hr_eq : r = fourPairVec 2 2 3 3 := by
                  ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                rw [hr_eq]; exact hcert
              ·
                rcases h_rest_3_0 with h_c3 | h_rest_3_1
                ·
                  have hcert := refinedOrbitCertNu
                  have hr_eq : r = fourPairVec 2 2 3 4 := by
                    ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                  rw [hr_eq]; exact hcert
                ·
                  have h_c3 : r 3 = 5 := h_rest_3_1
                  have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertLambda)
                  have hr_eq : r = fourPairVec 2 2 3 5 := by
                    ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                  rw [hr_eq]; exact hcert
            ·
              have h_c2 : r 2 = 4 := h_rest_2_1
              have h_split_3 : r 3 = 3 ∨ r 3 = 4 ∨ r 3 = 5 := by omega
              rcases h_split_3 with h_c3 | h_rest_3_0
              ·
                have hcert := refinedOrbitCertXi
                have hr_eq : r = fourPairVec 2 2 4 3 := by
                  ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                rw [hr_eq]; exact hcert
              ·
                rcases h_rest_3_0 with h_c3 | h_rest_3_1
                ·
                  have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertMu)))
                  have hr_eq : r = fourPairVec 2 2 4 4 := by
                    ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                  rw [hr_eq]; exact hcert
                ·
                  have h_c3 : r 3 = 5 := h_rest_3_1
                  have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertLambda)))
                  have hr_eq : r = fourPairVec 2 2 4 5 := by
                    ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                  rw [hr_eq]; exact hcert
        ·
          rcases h_rest_1_0 with h_c1 | h_rest_1_1
          ·
            have h_split_2 : r 2 = 2 ∨ r 2 = 3 ∨ r 2 = 4 ∨ r 2 = 5 := by omega
            rcases h_split_2 with h_c2 | h_rest_2_0
            ·
              have h_split_3 : r 3 = 3 ∨ r 3 = 4 := by omega
              rcases h_split_3 with h_c3 | h_rest_3_0
              ·
                have hcert := refinedOrbitCertOmicron
                have hr_eq : r = fourPairVec 2 3 2 3 := by
                  ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                rw [hr_eq]; exact hcert
              ·
                have h_c3 : r 3 = 4 := h_rest_3_0
                have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertOmicron))
                have hr_eq : r = fourPairVec 2 3 2 4 := by
                  ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                rw [hr_eq]; exact hcert
            ·
              rcases h_rest_2_0 with h_c2 | h_rest_2_1
              ·
                have h_split_3 : r 3 = 3 ∨ r 3 = 4 ∨ r 3 = 5 := by omega
                rcases h_split_3 with h_c3 | h_rest_3_0
                ·
                  have hcert := refinedOrbitCertPi
                  have hr_eq : r = fourPairVec 2 3 3 3 := by
                    ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                  rw [hr_eq]; exact hcert
                ·
                  rcases h_rest_3_0 with h_c3 | h_rest_3_1
                  ·
                    have hcert := refinedOrbitCertRho
                    have hr_eq : r = fourPairVec 2 3 3 4 := by
                      ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                    rw [hr_eq]; exact hcert
                  ·
                    have h_c3 : r 3 = 5 := h_rest_3_1
                    have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertMu)
                    have hr_eq : r = fourPairVec 2 3 3 5 := by
                      ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                    rw [hr_eq]; exact hcert
              ·
                rcases h_rest_2_1 with h_c2 | h_rest_2_2
                ·
                  have h_split_3 : r 3 = 3 ∨ r 3 = 4 ∨ r 3 = 5 := by omega
                  rcases h_split_3 with h_c3 | h_rest_3_0
                  ·
                    have hcert := refinedOrbitCertSigma
                    have hr_eq : r = fourPairVec 2 3 4 3 := by
                      ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                    rw [hr_eq]; exact hcert
                  ·
                    rcases h_rest_3_0 with h_c3 | h_rest_3_1
                    ·
                      have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertRho))))
                      have hr_eq : r = fourPairVec 2 3 4 4 := by
                        ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                      rw [hr_eq]; exact hcert
                    ·
                      have h_c3 : r 3 = 5 := h_rest_3_1
                      have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertNu)
                      have hr_eq : r = fourPairVec 2 3 4 5 := by
                        ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                      rw [hr_eq]; exact hcert
                ·
                  have h_c2 : r 2 = 5 := h_rest_2_2
                  have h_split_3 : r 3 = 3 ∨ r 3 = 4 ∨ r 3 = 5 := by omega
                  rcases h_split_3 with h_c3 | h_rest_3_0
                  ·
                    have hcert := refinedOrbitCertTau
                    have hr_eq : r = fourPairVec 2 3 5 3 := by
                      ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                    rw [hr_eq]; exact hcert
                  ·
                    rcases h_rest_3_0 with h_c3 | h_rest_3_1
                    ·
                      have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertOmicron))
                      have hr_eq : r = fourPairVec 2 3 5 4 := by
                        ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                      rw [hr_eq]; exact hcert
                    ·
                      have h_c3 : r 3 = 5 := h_rest_3_1
                      have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertLambda))
                      have hr_eq : r = fourPairVec 2 3 5 5 := by
                        ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                      rw [hr_eq]; exact hcert
          ·
            have h_c1 : r 1 = 4 := h_rest_1_1
            have h_split_2 : r 2 = 2 ∨ r 2 = 3 ∨ r 2 = 4 ∨ r 2 = 5 := by omega
            rcases h_split_2 with h_c2 | h_rest_2_0
            ·
              have h_split_3 : r 3 = 3 ∨ r 3 = 4 := by omega
              rcases h_split_3 with h_c3 | h_rest_3_0
              ·
                have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertTau))))))
                have hr_eq : r = fourPairVec 2 4 2 3 := by
                  ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                rw [hr_eq]; exact hcert
              ·
                have h_c3 : r 3 = 4 := h_rest_3_0
                have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertTau))))
                have hr_eq : r = fourPairVec 2 4 2 4 := by
                  ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                rw [hr_eq]; exact hcert
            ·
              rcases h_rest_2_0 with h_c2 | h_rest_2_1
              ·
                have h_split_3 : r 3 = 3 ∨ r 3 = 4 ∨ r 3 = 5 := by omega
                rcases h_split_3 with h_c3 | h_rest_3_0
                ·
                  have hcert := refinedOrbitCertUpsilon
                  have hr_eq : r = fourPairVec 2 4 3 3 := by
                    ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                  rw [hr_eq]; exact hcert
                ·
                  rcases h_rest_3_0 with h_c3 | h_rest_3_1
                  ·
                    have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertSigma))))
                    have hr_eq : r = fourPairVec 2 4 3 4 := by
                      ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                    rw [hr_eq]; exact hcert
                  ·
                    have h_c3 : r 3 = 5 := h_rest_3_1
                    have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertXi)
                    have hr_eq : r = fourPairVec 2 4 3 5 := by
                      ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                    rw [hr_eq]; exact hcert
              ·
                rcases h_rest_2_1 with h_c2 | h_rest_2_2
                ·
                  have h_split_3 : r 3 = 3 ∨ r 3 = 4 ∨ r 3 = 5 := by omega
                  rcases h_split_3 with h_c3 | h_rest_3_0
                  ·
                    have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertUpsilon))))
                    have hr_eq : r = fourPairVec 2 4 4 3 := by
                      ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                    rw [hr_eq]; exact hcert
                  ·
                    rcases h_rest_3_0 with h_c3 | h_rest_3_1
                    ·
                      have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertPi))))
                      have hr_eq : r = fourPairVec 2 4 4 4 := by
                        ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                      rw [hr_eq]; exact hcert
                    ·
                      have h_c3 : r 3 = 5 := h_rest_3_1
                      have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertMu))))
                      have hr_eq : r = fourPairVec 2 4 4 5 := by
                        ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                      rw [hr_eq]; exact hcert
                ·
                  have h_c2 : r 2 = 5 := h_rest_2_2
                  have h_split_3 : r 3 = 3 ∨ r 3 = 4 ∨ r 3 = 5 := by omega
                  rcases h_split_3 with h_c3 | h_rest_3_0
                  ·
                    have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertTau))))))
                    have hr_eq : r = fourPairVec 2 4 5 3 := by
                      ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                    rw [hr_eq]; exact hcert
                  ·
                    rcases h_rest_3_0 with h_c3 | h_rest_3_1
                    ·
                      have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertOmicron))))
                      have hr_eq : r = fourPairVec 2 4 5 4 := by
                        ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                      rw [hr_eq]; exact hcert
                    ·
                      have h_c3 : r 3 = 5 := h_rest_3_1
                      have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_reverse_vec (b := 8) refinedSym_rev_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertLambda))))
                      have hr_eq : r = fourPairVec 2 4 5 5 := by
                        ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
                      rw [hr_eq]; exact hcert
      ·
        have h_c0 : r 0 = 3 := h_rest_0_2
        have h_split_1 : r 1 = 3 ∨ r 1 = 4 := by omega
        rcases h_split_1 with h_c1 | h_rest_1_0
        ·
          have h_split_2 : r 2 = 3 ∨ r 2 = 4 := by omega
          rcases h_split_2 with h_c2 | h_rest_2_0
          ·
            have h_split_3 : r 3 = 3 ∨ r 3 = 4 := by omega
            rcases h_split_3 with h_c3 | h_rest_3_0
            ·
              have hcert := refinedOrbitCertPhi
              have hr_eq : r = fourPairVec 3 3 3 3 := by
                ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
              rw [hr_eq]; exact hcert
            ·
              have h_c3 : r 3 = 4 := h_rest_3_0
              have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertPhi)
              have hr_eq : r = fourPairVec 3 3 3 4 := by
                ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
              rw [hr_eq]; exact hcert
          ·
            have h_c2 : r 2 = 4 := h_rest_2_0
            have h_split_3 : r 3 = 3 ∨ r 3 = 4 := by omega
            rcases h_split_3 with h_c3 | h_rest_3_0
            ·
              have hcert := refinedOrbitCertChi
              have hr_eq : r = fourPairVec 3 3 4 3 := by
                ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
              rw [hr_eq]; exact hcert
            ·
              have h_c3 : r 3 = 4 := h_rest_3_0
              have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertPhi))
              have hr_eq : r = fourPairVec 3 3 4 4 := by
                ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
              rw [hr_eq]; exact hcert
        ·
          have h_c1 : r 1 = 4 := h_rest_1_0
          have h_split_2 : r 2 = 3 ∨ r 2 = 4 := by omega
          rcases h_split_2 with h_c2 | h_rest_2_0
          ·
            have h_split_3 : r 3 = 3 ∨ r 3 = 4 := by omega
            rcases h_split_3 with h_c3 | h_rest_3_0
            ·
              have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertChi))))))
              have hr_eq : r = fourPairVec 3 4 3 3 := by
                ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
              rw [hr_eq]; exact hcert
            ·
              have h_c3 : r 3 = 4 := h_rest_3_0
              have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertChi)
              have hr_eq : r = fourPairVec 3 4 3 4 := by
                ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
              rw [hr_eq]; exact hcert
          ·
            have h_c2 : r 2 = 4 := h_rest_2_0
            have h_split_3 : r 3 = 3 ∨ r 3 = 4 := by omega
            rcases h_split_3 with h_c3 | h_rest_3_0
            ·
              have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertChi)))
              have hr_eq : r = fourPairVec 3 4 4 3 := by
                ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
              rw [hr_eq]; exact hcert
            ·
              have h_c3 : r 3 = 4 := h_rest_3_0
              have hcert := (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) (hasFourPairSdpBudget_shift_vec (b := 8) refinedSym_shift_sym (by omega) (by omega) (by omega) (by omega) refinedOrbitCertPhi)))
              have hr_eq : r = fourPairVec 3 4 4 4 := by
                ext i; fin_cases i <;> simp [fourPairVec, h_c0, h_c1, h_c2, h_c3]
              rw [hr_eq]; exact hcert

private lemma fourPairRefinedTwiceNatAction_eq :
    fourPairTwiceNatAction 8 2 fourPairRefinedNatTable = 39952 := rfl

/-- **Four-Pair Refined Multi-Bin Certificate (`n = 4, q = 2, b = 8`)**:
every Lipschitz-legal `8`-bin word (`312` words across `22` dihedral orbits) admits a
diagonal-SDP witness of half-trace `≤ 563`, and the normalized boundary action is `2497 / 8`,
yielding normalized filling-area ratio `2497 / 4504 ≈ 0.55439609 > 11 / 20 = 0.55`. -/
theorem fourPairRefinedMultiBinCertificate :
    fourPairMultiBinBoundaryAction 8 2 (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) =
      2497 / 8 ∧
    (∀ r : Fin 4 → ℕ, (∀ i : Fin 4, r i < 8) → IsLegalFourPairWord 8 2 r →
      HasFourPairSdpBudget (fun d a bp => (fourPairRefinedNatTable d a bp : ℝ)) (1126 / 2) r) ∧
    ((2497 / 8 : ℝ) / (1126 / 2) = 2497 / 4504) := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [fourPairMultiBinBoundaryAction_eq_of_nat, fourPairRefinedTwiceNatAction_eq]
    norm_num
  · intro r hr hleg
    exact budget_of_rooted_budget refinedSym_shift_sym refinedRootedBudget r hr hleg

/-- **Four-Pair Riemannian vs. `ℓ_∞⁴` Kuratowski Separation**:
the four-pair refined Riemannian signed-coarea ratio `2497 / 4504` strictly exceeds Züst's
exact four-pair `ℓ_∞⁴` minimal polyhedral filling constant `11 / 20` (`arXiv:2610.29593`,
Theorem 1.1) as well as Chen-Li-Zhong's orientable cubic constant `270077 / (50000 π²)`. -/
theorem fourPairRefinedMultiBinExceedsZuestLInftyFour :
    (11 / 20 : ℝ) < 2497 / 4504 ∧
    (270077 / 50000 : ℝ) < (2497 / 4504 : ℝ) * Real.pi ^ 2 := by
  refine ⟨by norm_num, ?_⟩
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 :=
    pow_lt_pow_left₀ hpi (by norm_num) (by norm_num)
  nlinarith

/-! ## 6. Higher-Rank Symplectic / Multi-Sheeted Rational-Chain Dual Obstruction -/

/-- A `d`-sheeted (or `ℂᵈ`-symplectic) unit-disk tuple: at each coordinate `i : Fin n`,
the total squared Euclidean norm summed across all `d` sheets is at most `1`. -/
def IsMultiSheetUnitDiskTuple {n d : ℕ} (v : Fin n → Fin d → ℝ × ℝ) : Prop :=
  ∀ i : Fin n, (∑ s : Fin d, planarNormSq (v i s)) ≤ 1

/-- Exact `d`-sheeted symplectic norm equality `∑_{s < d} ‖v_{i, s}‖² = 1`. -/
def IsMultiSheetUnitSphereTuple {n d : ℕ} (v : Fin n → Fin d → ℝ × ℝ) : Prop :=
  ∀ i : Fin n, (∑ s : Fin d, planarNormSq (v i s)) = 1

/-- **Diagonal-SDP Symplectic / Multi-Sheet Indistinguishability (Orientable Form)**:
every `IsHermitianDiagDominant D W` certificate bounds `|∑_{s < d} skewDetForm W (v · s)|`
by the **exact same** half-trace `(∑ i, D i) / 2` across all sheet counts `d : ℕ`. -/
theorem multiSheetSymplecticSkewDetBound {n d : ℕ} {D : Fin n → ℝ} {W : Fin n → Fin n → ℝ}
    (hW : IsSkewSymmetricMatrix W) (hDW : IsHermitianDiagDominant D W)
    {v : Fin n → Fin d → ℝ × ℝ} (hv : IsMultiSheetUnitDiskTuple v) :
    |∑ s : Fin d, skewDetForm W (fun i => v i s)| ≤ (∑ i : Fin n, D i) / 2 := by
  have hpos_sheet :
      ∀ s : Fin d,
        2 * skewDetForm W (fun i => v i s) ≤
          ∑ i : Fin n, D i * planarNormSq (v i s) := by
    intro s
    rw [skewDetForm_eq_bilinearPairing hW]
    exact hDW (fun i => (v i s).1) (fun i => (v i s).2)
  have hneg_sheet :
      ∀ s : Fin d,
        2 * (-skewDetForm W (fun i => v i s)) ≤
          ∑ i : Fin n, D i * planarNormSq (v i s) := by
    intro s
    rw [skewDetForm_eq_bilinearPairing hW]
    have hneg_bil :
        -bilinearPairing W (fun i => (v i s).1) (fun i => (v i s).2) =
          bilinearPairing W (fun i => -(v i s).1) (fun i => (v i s).2) := by
      unfold bilinearPairing
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hneg_bil]
    have h1 := hDW (fun i => -(v i s).1) (fun i => (v i s).2)
    have hsq_eq :
        (∑ i : Fin n, D i * ((-(v i s).1) ^ 2 + (v i s).2 ^ 2)) =
          ∑ i : Fin n, D i * planarNormSq (v i s) := by
      refine Finset.sum_congr rfl (fun i _ => by unfold planarNormSq; ring)
    linarith
  have hsum_budget :
      (∑ s : Fin d, ∑ i : Fin n, D i * planarNormSq (v i s)) ≤ ∑ i : Fin n, D i := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← Finset.mul_sum]
    have hDi : 0 ≤ D i := diag_nonneg_of_hermitianDiagDominant hDW i
    nlinarith [hv i]
  have hpos_tot :
      2 * (∑ s : Fin d, skewDetForm W (fun i => v i s)) ≤ ∑ i : Fin n, D i := by
    rw [Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum (fun s _ => hpos_sheet s)) hsum_budget
  have hneg_tot :
      2 * -(∑ s : Fin d, skewDetForm W (fun i => v i s)) ≤ ∑ i : Fin n, D i := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum (fun s _ => hneg_sheet s)) hsum_budget
  rw [abs_le]
  constructor <;> linarith

/-- **Diagonal-SDP Symplectic / Multi-Sheet Indistinguishability (Signed-Row Coarea Form)**:
Elliott's signed-row bound `(∑ i, |∑_{s < d} rowDetSum W (v · s) i|) / 2 ≤ (∑ i, D i) / 2`
also holds unchanged for every `d`-sheeted symplectic unit-disk tuple. -/
theorem multiSheetSymplecticSignedRowBound {n d : ℕ} {D : Fin n → ℝ} {W : Fin n → Fin n → ℝ}
    (hW : IsSkewSymmetricMatrix W) (hDW : IsHermitianDiagDominant D W)
    {v : Fin n → Fin d → ℝ × ℝ} (hv : IsMultiSheetUnitDiskTuple v) :
    (∑ i : Fin n, |∑ s : Fin d, rowDetSum W (fun k => v k s) i|) / 2 ≤
      (∑ i : Fin n, D i) / 2 := by
  classical
  let sgn : Fin n → ℝ := fun i =>
    if 0 ≤ ∑ s : Fin d, rowDetSum W (fun k => v k s) i then 1 else -1
  have hsgn_abs :
      ∀ i : Fin n,
        |∑ s : Fin d, rowDetSum W (fun k => v k s) i| =
          sgn i * ∑ s : Fin d, rowDetSum W (fun k => v k s) i := by
    intro i; dsimp [sgn]
    split_ifs with hi
    · simp [abs_of_nonneg hi]
    · simp [abs_of_neg (lt_of_not_ge hi)]
  have hsgn_sq : ∀ i : Fin n, sgn i ^ 2 = 1 := by
    intro i; dsimp [sgn]; split_ifs <;> norm_num
  have hsheet_bound :
      ∀ s : Fin d,
        (∑ i : Fin n, sgn i * rowDetSum W (fun k => v k s) i) ≤
          ∑ i : Fin n, D i * planarNormSq (v i s) := by
    intro s
    have h1 := hDW (fun i => sgn i * (v i s).1) (fun i => (v i s).2)
    have h2 := hDW (fun i => (v i s).1) (fun i => sgn i * (v i s).2)
    have heq :
        (∑ i : Fin n, sgn i * rowDetSum W (fun k => v k s) i) =
          bilinearPairing W (fun i => sgn i * (v i s).1) (fun i => (v i s).2) +
            bilinearPairing W (fun i => (v i s).1) (fun i => sgn i * (v i s).2) := by
      unfold bilinearPairing
      conv_rhs => rhs; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold rowDetSum planarDet
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hW i j]; ring
    have hr1 :
        (∑ i : Fin n, D i * ((sgn i * (v i s).1) ^ 2 + (v i s).2 ^ 2)) =
          ∑ i : Fin n, D i * planarNormSq (v i s) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold planarNormSq
      calc
        D i * ((sgn i * (v i s).1) ^ 2 + (v i s).2 ^ 2)
            = D i * (sgn i ^ 2 * (v i s).1 ^ 2 + (v i s).2 ^ 2) := by ring
        _ = D i * ((v i s).1 ^ 2 + (v i s).2 ^ 2) := by rw [hsgn_sq i, one_mul]
    have hr2 :
        (∑ i : Fin n, D i * ((v i s).1 ^ 2 + (sgn i * (v i s).2) ^ 2)) =
          ∑ i : Fin n, D i * planarNormSq (v i s) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      unfold planarNormSq
      calc
        D i * ((v i s).1 ^ 2 + (sgn i * (v i s).2) ^ 2)
            = D i * ((v i s).1 ^ 2 + sgn i ^ 2 * (v i s).2 ^ 2) := by ring
        _ = D i * ((v i s).1 ^ 2 + (v i s).2 ^ 2) := by rw [hsgn_sq i, one_mul]
    linarith
  have hsum_budget :
      (∑ s : Fin d, ∑ i : Fin n, D i * planarNormSq (v i s)) ≤ ∑ i : Fin n, D i := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [← Finset.mul_sum]
    have hDi : 0 ≤ D i := diag_nonneg_of_hermitianDiagDominant hDW i
    nlinarith [hv i]
  have htot :
      (∑ i : Fin n, |∑ s : Fin d, rowDetSum W (fun k => v k s) i|) ≤ ∑ i : Fin n, D i := by
    simp_rw [hsgn_abs, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact le_trans (Finset.sum_le_sum (fun s _ => hsheet_bound s)) hsum_budget
  linarith

/-- Explicit two-sheet (`d = 2`, `ℂ²`-symplectic) unit-sphere witness on `fourPairConferenceMatrix`
built from the two orthonormal `+√3` eigenvectors of `i W₄`. -/
def twoSheetConferenceWitness (i : Fin 4) (s : Fin 2) : ℝ × ℝ :=
  if s = 0 then
    if i = 0 then (1, 0) else (0, 1 / Real.sqrt 3)
  else
    if i = 0 then (0, 0)
    else if i = 1 then (Real.sqrt 2 / Real.sqrt 3, 0)
    else if i = 2 then (-1 / (Real.sqrt 2 * Real.sqrt 3), 1 / Real.sqrt 2)
    else (-1 / (Real.sqrt 2 * Real.sqrt 3), -1 / Real.sqrt 2)

/-- **Two-Sheet Symplectic Saturation & Separation from Planar Riemannian Fillings**:
`twoSheetConferenceWitness` satisfies `∑_{s < 2} ‖v_{i, s}‖² = 1` for every `i : Fin 4` and
achieves `∑_{s < 2} skewDetForm fourPairConferenceMatrix (v · s) = 2 √3 > 3`, saturating the
diagonal-SDP bound `2 √3` while strictly exceeding the sharp planar (`d = 1`) ceiling `3`. -/
theorem twoSheetSymplecticSaturatesSdpAndBeatsPlanarCeiling :
    IsMultiSheetUnitSphereTuple twoSheetConferenceWitness ∧
    (∑ s : Fin 2, skewDetForm fourPairConferenceMatrix (fun i => twoSheetConferenceWitness i s)) =
      2 * Real.sqrt 3 ∧
    3 < ∑ s : Fin 2,
      skewDetForm fourPairConferenceMatrix (fun i => twoSheetConferenceWitness i s) := by
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3_pos
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hval :
      (∑ s : Fin 2, skewDetForm fourPairConferenceMatrix (fun i => twoSheetConferenceWitness i s)) =
        2 * Real.sqrt 3 := by
    rw [Fin.sum_univ_two]
    unfold skewDetForm planarDet
    simp only [Fin.sum_univ_four]
    dsimp [twoSheetConferenceWitness]
    norm_num [fourPairConferenceMatrix]
    field_simp [hs2_ne, hs3_ne]
    nlinarith [hs2_sq, hs3_sq]
  refine ⟨?_, hval, ?_⟩
  · intro i
    rw [Fin.sum_univ_two]
    fin_cases i
    · dsimp [twoSheetConferenceWitness, planarNormSq]; norm_num
    · dsimp [twoSheetConferenceWitness, planarNormSq]; norm_num
      field_simp [hs3_ne]; nlinarith [hs2_sq, hs3_sq]
    · dsimp [twoSheetConferenceWitness, planarNormSq]; norm_num
      field_simp [hs2_ne, hs3_ne]; nlinarith [hs2_sq, hs3_sq]
    · dsimp [twoSheetConferenceWitness, planarNormSq]; norm_num
      field_simp [hs2_ne, hs3_ne]; nlinarith [hs2_sq, hs3_sq]
  · rw [hval]
    exact fourPairConferenceStrictSdpGap.2.1

end

end TruthMines.GromovFillingAreaConjecture
