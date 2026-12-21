module

public import TruthMines.MultiplicativeBsdRegulator.EllipticCoverKummerAndHeisenberg

/-!
# Transcendence of the Birch–Swinnerton-Dyer Regulator and Néron–Tate Height for Multiplicative Reduction

Establishes transcendence over `ℚ` of the canonical Néron–Tate height and the arbitrary-rank
Néron–Tate height Gram determinant (subgroup / Birch–Swinnerton-Dyer regulator) for every elliptic
curve `W / ℚ` having at least one prime `p` of multiplicative or potentially multiplicative
reduction (`1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖`, i.e., `v_p(j(W)) < 0`), addressing the
archimedean canonical height and elliptic regulator transcendence problem discussed by J. H.
Silverman (MathOverflow #56331, 2013; MathOverflow #291723, 2018) in the 1-motivic third-kind
elliptic period setting of M. Kontsevich and D. Zagier (*Mathematics Unlimited — 2001 and Beyond*,
Springer (2001), 771–808) and C. Bertolin, Y. André, and M. Waldschmidt (*J. Pure Appl. Algebra*
**224**(10) (2020), 106396):

* `transcendental_bsdRegulator_of_multiplicativeReduction`: for every rank `r ≥ 1` and every
  `ℤ`-linearly independent family `P : Fin r → W.toAffine.Point`, the Néron–Tate height Gram
  determinant `bsdRegulator W P = det (⟨Pᵢ, Pⱼ⟩_NT)_{1 ≤ i, j ≤ r}` (which equals the classical
  Birch–Swinnerton-Dyer regulator `R_{W/ℚ}` when `P` is a `ℤ`-basis of `W(ℚ) / W(ℚ)_tors`,
  multiplies `R_{W/ℚ}` by the squared sublattice index on finite-index full-rank sublattices, and
  gives the subgroup height regulator when `1 ≤ r < rank W(ℚ)`) is transcendental over `ℚ`.
* `transcendental_neronTateHeight_of_multiplicativeReduction`: for every non-torsion rational point
  `P : W.toAffine.Point` (`¬ IsOfFinAddOrder P`), the canonical Néron–Tate height
  `neronTateHeight W P` is transcendental over `ℚ`.
* `curve37a1_neronTateHeight_and_bsdRegulator_transcendental`: explicit non-vacuity witness on
  Cremona `37a1` (`y² + y = x³ - x`), proving in Lean ellipticity, multiplicative reduction
  `1 < ‖j(37a1)‖_{37}` at `p = 37`, and infinite order of `P = (0, 0)` (in external LMFDB `37.a1`
  tabulation: conductor `N = 37`, non-CM, rank `1` with generator `(0, 0)`, and non-split
  multiplicative reduction `#E_ns(𝔽_37) = 38`).
-/

@[expose] public section

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine Matrix

namespace TruthMines.MultiplicativeBsdRegulator

section MainTheoremsAndWitness

private def pointEquivOfEq {W₁ W₂ : WeierstrassCurve ℚ} (h : W₁ = W₂) :
    W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  h ▸ AddEquiv.refl _

private theorem pointEquivOfEq_some {W₁ W₂ : WeierstrassCurve ℚ} (h : W₁ = W₂)
    (x y : ℚ) (hns₁ : W₁.toAffine.Nonsingular x y) (hns₂ : W₂.toAffine.Nonsingular x y) :
    pointEquivOfEq h (Point.some x y hns₁) = Point.some x y hns₂ := by
  subst h
  rfl

private theorem bsdRegulator_of_eq {W₁ W₂ : WeierstrassCurve ℚ}
    [h₁ : W₁.IsElliptic] [h₂ : W₂.IsElliptic] (h : W₁ = W₂)
    {r : ℕ} (Q : Fin r → W₁.toAffine.Point) :
    bsdRegulator W₁ Q = bsdRegulator W₂ (fun i ↦ pointEquivOfEq h (Q i)) := by
  subst h
  have hinst : h₁ = h₂ := Subsingleton.elim _ _
  subst hinst
  rfl

/-- **Transcendence of the Arbitrary-Rank Birch–Swinnerton-Dyer Regulator for Multiplicative
Reduction Over `ℚ`** (proving over `ℚ` the multiplicative-reduction case of the archimedean
canonical height and elliptic regulator transcendence problem discussed by J. H. Silverman,
MathOverflow #56331 & #291723, in the 1-motivic third-kind elliptic period framework of
M. Kontsevich & D. Zagier, *Mathematics Unlimited — 2001 and Beyond* (2001), 771–808, and
C. Bertolin, Y. André & M. Waldschmidt, *J. Pure Appl. Algebra* **224**(10) (2020), 106396):

Let `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) be any elliptic curve over `ℚ` having a prime `p`
with `1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖` (`v_p(j(W)) < 0`), let `r ≥ 1`, and let
`P : Fin r → W.toAffine.Point` be any `ℤ`-linearly independent `r`-tuple of rational points on
`W(ℚ)`. Then the Néron–Tate height Gram determinant
`bsdRegulator W P = det (⟨Pᵢ, Pⱼ⟩_NT)_{1 ≤ i, j ≤ r} ∈ ℝ` (equal to the classical BSD regulator
`R_{W/ℚ}` when `P` is a full Mordell–Weil basis modulo torsion, differing by squared index on
finite-index sublattices, and giving the subgroup height regulator for any rank-`r` free subgroup)
is transcendental over `ℚ` (proved unconditionally via `TruthMines.Core`'s curve-period Galois
stability theorem `LoopD.DQual.assembled` in
`TruthMines/Core/NumberTheory/Transcendence/Proofs/HoffmanBasis.lean`). -/
theorem transcendental_bsdRegulator_of_multiplicativeReduction
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hW_mult : 1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖)
    {r : ℕ} (hr : 0 < r)
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (bsdRegulator W P) := by
  let C := shortIntegralChange W
  let A := shortIntegralA W
  let B := shortIntegralB W
  let E := shortWeierstrassCurve (A : ℚ) (B : ℚ)
  have hEq : C • W = E := shortIntegralChange_smul_eq W
  let _ : E.IsElliptic := shortIntegralModel_isElliptic W
  have hE_mult : 1 < ‖(E.map (algebraMap ℚ ℚ_[p])).j‖ := by
    rw [WeierstrassCurve.map_j, shortIntegralModel_j W, ← WeierstrassCurve.map_j]
    exact hW_mult
  let P_CW : Fin r → (C • W).toAffine.Point :=
    fun i ↦ (variableChangePointEquiv C W).symm (P i)
  let φ : W.toAffine.Point ≃+ E.toAffine.Point :=
    (variableChangePointEquiv C W).symm.trans (pointEquivOfEq hEq)
  let P_E : Fin r → E.toAffine.Point := fun i ↦ φ (P i)
  have hP_E_indep : LinearIndependent ℤ P_E := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    refine Fintype.linearIndependent_iff.mp hP c ?_ i
    apply φ.injective
    rw [map_sum, map_zero]
    simpa only [P_E, map_zsmul] using hc
  have hreg_eq : bsdRegulator W P = bsdRegulator E P_E := by
    have hP_back : (fun i ↦ variableChangePointEquiv C W (P_CW i)) = P := by
      ext i; exact (variableChangePointEquiv C W).apply_symm_apply (P i)
    calc bsdRegulator W P
        = bsdRegulator W (fun i ↦ variableChangePointEquiv C W (P_CW i)) := by rw [hP_back]
      _ = bsdRegulator (C • W) P_CW := bsdRegulator_variableChange C W P_CW
      _ = bsdRegulator E P_E := bsdRegulator_of_eq hEq P_CW
  rw [hreg_eq]
  exact transcendental_bsdRegulator_shortIntegral A B p hE_mult hr hP_E_indep

private theorem linearIndependent_fin_one_of_not_isOfFinAddOrder
    {W : WeierstrassCurve ℚ} {P : W.toAffine.Point} (hP : ¬ IsOfFinAddOrder P) :
    LinearIndependent ℤ (![P] : Fin 1 → W.toAffine.Point) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  fin_cases i
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero] at hg ⊢
  by_contra hg0
  have hnsmul : (g 0).natAbs • P = 0 := by
    rcases Int.natAbs_eq (g 0) with hpos | hneg
    · have h1 : ((g 0).natAbs : ℤ) • P = 0 := hpos ▸ hg
      simpa [natCast_zsmul] using h1
    · have h1 : -(((g 0).natAbs : ℤ) • P) = 0 := by
        rw [← neg_smul, ← hneg]; exact hg
      simpa [natCast_zsmul] using neg_eq_zero.mp h1
  exact hP (isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨(g 0).natAbs, Int.natAbs_pos.mpr hg0, hnsmul⟩)

/-- **Transcendence of the Canonical Néron–Tate Height for Multiplicative Reduction Over `ℚ`**
(proving the multiplicative-reduction case over `ℚ` of the canonical height transcendence
conjecture stated by J. H. Silverman, MathOverflow #56331 & #291723):

For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) having at least one prime `p`
with `1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖`, and every non-torsion rational point
`P : W.toAffine.Point` (`¬ IsOfFinAddOrder P`), the canonical Néron–Tate height
`neronTateHeight W P ∈ ℝ` is transcendental over `ℚ`. -/
theorem transcendental_neronTateHeight_of_multiplicativeReduction
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime]
    (hW_mult : 1 < ‖(W.map (algebraMap ℚ ℚ_[p])).j‖)
    {P : W.toAffine.Point} (hP : ¬ IsOfFinAddOrder P) :
    Transcendental ℚ (neronTateHeight W P) := by
  have hreg_trans : Transcendental ℚ (bsdRegulator W (![P] : Fin 1 → W.toAffine.Point)) :=
    transcendental_bsdRegulator_of_multiplicativeReduction W p hW_mult Nat.one_pos
      (linearIndependent_fin_one_of_not_isOfFinAddOrder hP)
  have hreg_eq : bsdRegulator W (![P] : Fin 1 → W.toAffine.Point) =
      (2 : ℚ) • neronTateHeight W P := by
    simp [bsdRegulator, bsdHeightMatrix, neronTatePairing_self, Rat.smul_def]
  intro halg
  exact hreg_trans (hreg_eq ▸ halg.smul (2 : ℚ))

/-- Cremona's elliptic curve `37a1` (`y² + y = x³ - x`, discriminant `Δ = 37`, `j = 110592 / 37`;
in external LMFDB `37.a1` data: minimal rank-`1` non-CM curve over `ℚ`, conductor `N = 37`,
non-split multiplicative reduction at `p = 37` with `#E_ns(𝔽_37) = 38`). -/
def curve37a1 : WeierstrassCurve ℚ :=
  ⟨0, 0, 1, -1, 0⟩

instance curve37a1_isElliptic : curve37a1.IsElliptic := by
  constructor
  norm_num [curve37a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- Rational point `P = (0, 0) ∈ curve37a1(ℚ)` (proved non-torsion in
`point37a1_not_isOfFinAddOrder`; generator of `curve37a1(ℚ) ≅ ℤ` in external LMFDB `37.a1` data). -/
def point37a1 : curve37a1.toAffine.Point :=
  Point.some 0 0 ((curve37a1.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curve37a1]))

theorem curve37a1_prime37 : Nat.Prime 37 := by decide

theorem curve37a1_multiplicativeReduction_at_37 :
    letI : Fact (Nat.Prime 37) := ⟨curve37a1_prime37⟩
    1 < ‖(curve37a1.map (algebraMap ℚ ℚ_[37])).j‖ := by
  let _ : Fact (Nat.Prime 37) := ⟨curve37a1_prime37⟩
  have hj : curve37a1.j = (110592 : ℚ) / 37 := by
    norm_num [curve37a1, WeierstrassCurve.j, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  rw [WeierstrassCurve.map_j, hj]
  change 1 < ‖((110592 / 37 : ℚ) : ℚ_[37])‖
  have hcast : ((110592 / 37 : ℚ) : ℚ_[37]) = (110592 : ℚ_[37]) / (37 : ℚ_[37]) := by
    push_cast; rfl
  rw [hcast, norm_div]
  have h37 : ‖(37 : ℚ_[37])‖ = (37 : ℝ)⁻¹ := Padic.norm_p (p := 37)
  have hnum_not_dvd : ¬ (37 : ℤ) ∣ (110592 : ℤ) := by decide
  have hnum_norm : ‖(110592 : ℚ_[37])‖ = 1 := by
    have hcastZ : (110592 : ℚ_[37]) = ((110592 : ℚ) : ℚ_[37]) := by norm_num
    rw [hcastZ, Padic.norm_eq_zpow_neg_valuation (by norm_num : ((110592 : ℚ) : ℚ_[37]) ≠ 0),
      Padic.valuation_ratCast]
    have hvp0 : padicValRat 37 (110592 : ℚ) = 0 := by
      have h1 : (110592 : ℚ) = ((110592 : ℤ) : ℚ) := by norm_num
      rw [h1, padicValRat.of_int]
      have h2 : padicValInt 37 110592 = 0 :=
        padicValInt.eq_zero_of_not_dvd hnum_not_dvd
      simp [h2]
    rw [hvp0]
    simp
  rw [hnum_norm, h37]
  norm_num

theorem point37a1_not_isOfFinAddOrder : ¬ IsOfFinAddOrder point37a1 := by
  let C : VariableChange ℚ :=
    ⟨Units.mk0 (1 / 2 : ℚ) (by norm_num), 0, 0, -1 / 2⟩
  have hsmul : C • curve37a1 = shortWeierstrassCurve ((-16 : ℤ) : ℚ) ((16 : ℤ) : ℚ) := by
    ext
    · rw [variableChange_a₁]; norm_num [C, curve37a1, shortWeierstrassCurve]
    · rw [variableChange_a₂]; norm_num [C, curve37a1, shortWeierstrassCurve, WeierstrassCurve.b₂]
    · rw [variableChange_a₃]; norm_num [C, curve37a1, shortWeierstrassCurve]
    · rw [variableChange_a₄]
      norm_num [C, curve37a1, shortWeierstrassCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    · rw [variableChange_a₆]
      norm_num [C, curve37a1, shortWeierstrassCurve, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆]
  set E37 := shortWeierstrassCurve ((-16 : ℤ) : ℚ) ((16 : ℤ) : ℚ)
  have : E37.IsElliptic := by
    constructor
    norm_num [E37, shortWeierstrassCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  let P₁ : E37.toAffine.Point :=
    Point.some 0 4 ((E37.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, E37, shortWeierstrassCurve]))
  let P₂ : E37.toAffine.Point :=
    Point.some 4 4 ((E37.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, E37, shortWeierstrassCurve]))
  let P₄ : E37.toAffine.Point :=
    Point.some 8 (-20) ((E37.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, E37, shortWeierstrassCurve]))
  let P₅ : E37.toAffine.Point :=
    Point.some 1 (-1) ((E37.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, E37, shortWeierstrassCurve]))
  let P₁₀ : E37.toAffine.Point :=
    Point.some (161 / 4) (-2033 / 8) ((E37.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, E37, shortWeierstrassCurve]))
  have h2P₁ : (2 : ℕ) • P₁ = P₂ := by
    rw [two_nsmul]
    dsimp [P₁, P₂]
    rw [Point.add_self_of_Y_ne (by norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve])]
    congr 1
    · rw [WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve]
  have h2P₂ : (2 : ℕ) • P₂ = P₄ := by
    rw [two_nsmul]
    dsimp [P₂, P₄]
    rw [Point.add_self_of_Y_ne (by norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve])]
    congr 1
    · rw [WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve]
  have hP₅ : P₄ + P₁ = P₅ := by
    dsimp [P₄, P₁, P₅]
    rw [Point.add_of_X_ne (by norm_num)]
    congr 1
    · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [E37, shortWeierstrassCurve]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve]
  have h2P₅ : (2 : ℕ) • P₅ = P₁₀ := by
    rw [two_nsmul]
    dsimp [P₅, P₁₀]
    rw [Point.add_self_of_Y_ne (by norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve])]
    congr 1
    · rw [WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl
          (by norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve])]
      norm_num [WeierstrassCurve.Affine.negY, E37, shortWeierstrassCurve]
  have h10P₁ : (10 : ℕ) • P₁ = P₁₀ := by
    have h4P₁ : (4 : ℕ) • P₁ = P₄ := by
      have h4 : (4 : ℕ) • P₁ = (2 : ℕ) • ((2 : ℕ) • P₁) := by rw [← mul_nsmul]
      rw [h4, h2P₁, h2P₂]
    have h5P₁ : (5 : ℕ) • P₁ = P₅ := by
      have h5 : (5 : ℕ) • P₁ = (4 : ℕ) • P₁ + (1 : ℕ) • P₁ := by rw [← add_nsmul]
      rw [h5, one_nsmul, h4P₁, hP₅]
    have h10 : (10 : ℕ) • P₁ = (2 : ℕ) • ((5 : ℕ) • P₁) := by rw [← mul_nsmul]
    rw [h10, h5P₁, h2P₅]
  have hden_P₁₀ : shortDen (-16) 16 P₁₀ = 2 := by
    dsimp [shortDen, P₁₀]
    norm_num
  have hP₁₀_inf : ¬ IsOfFinAddOrder P₁₀ :=
    not_isOfFinAddOrder_of_two_dvd_shortDen (-16) 16 P₁₀ (by rw [hden_P₁₀])
  have hP₁_inf : ¬ IsOfFinAddOrder P₁ := by
    intro hfin
    obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
    refine hP₁₀_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩)
    rw [← h10P₁, ← mul_nsmul, mul_comm, mul_nsmul, hn0, nsmul_zero]
  let φ : E37.toAffine.Point ≃+ curve37a1.toAffine.Point :=
    (pointEquivOfEq hsmul.symm).trans (variableChangePointEquiv C curve37a1)
  have hφ_P₁ : φ P₁ = point37a1 := by
    have hns_C : (C • curve37a1).toAffine.Nonsingular 0 4 :=
      ((C • curve37a1).toAffine.equation_iff_nonsingular).mp
        (by rw [hsmul]; norm_num [WeierstrassCurve.Affine.equation_iff, E37, shortWeierstrassCurve])
    have heq_pt : pointEquivOfEq hsmul.symm P₁ = Point.some 0 4 hns_C :=
      pointEquivOfEq_some hsmul.symm 0 4 _ hns_C
    dsimp [φ]
    rw [heq_pt]
    change Point.some (variableChangeX C 0) (variableChangeY C 0 4) _ = point37a1
    dsimp [point37a1]
    congr 1 <;> norm_num [variableChangeX, variableChangeY, C]
  intro hfin
  obtain ⟨n, hn_pos, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin
  refine hP₁_inf (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn_pos, ?_⟩)
  apply φ.injective
  rw [map_nsmul, hφ_P₁, hn0, map_zero]

/-- Explicit non-vacuity corollary on Cremona `37a1` (`y² + y = x³ - x`), proving in Lean that
both the canonical Néron–Tate height `ĥ(P)` of `P = (0, 0)` and the rank-`1` height regulator
`bsdRegulator curve37a1 ![P] = 2 ĥ(P)` are transcendental over `ℚ` (in external LMFDB `37.a1`
data, `37a1` is non-CM of rank `1` with generator `P = (0, 0)` and non-split multiplicative
reduction at `p = 37`). -/
theorem curve37a1_neronTateHeight_and_bsdRegulator_transcendental :
    Transcendental ℚ (neronTateHeight curve37a1 point37a1) ∧
      Transcendental ℚ (bsdRegulator curve37a1 (![point37a1] : Fin 1 → curve37a1.toAffine.Point)) := by
  let _ : Fact (Nat.Prime 37) := ⟨curve37a1_prime37⟩
  exact ⟨transcendental_neronTateHeight_of_multiplicativeReduction curve37a1 37
      curve37a1_multiplicativeReduction_at_37 point37a1_not_isOfFinAddOrder,
    transcendental_bsdRegulator_of_multiplicativeReduction curve37a1 37
      curve37a1_multiplicativeReduction_at_37 Nat.one_pos
      (linearIndependent_fin_one_of_not_isOfFinAddOrder point37a1_not_isOfFinAddOrder)⟩

end MainTheoremsAndWitness

end TruthMines.MultiplicativeBsdRegulator

end
