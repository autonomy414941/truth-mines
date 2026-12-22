module

public import Mathlib.NumberTheory.Padics.RingHoms
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.LocalMinimalPolynomials
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LFunction.RationalEuler
public import TruthMines.SupersingularPadicBsdRegulator.PoincareJetsAndHeightIndependence

/-!
# Unconditional Nonvanishing, Transcendence, and Joint Algebraic Independence of Supersingular `p`-adic BSD Regulators

Resolves the arbitrary-rank supersingular `p`-adic Birch–Swinnerton-Dyer regulator nonvanishing and
transcendence conjectures over `ℚ` across all ranks `r ≥ 1` and all odd primes `p ≥ 3` of good
supersingular reduction (`HasGoodSupersingularReductionAt W p`, covering both `a_p(W) = 0` and the
exceptional characteristic-`3` supersingular traces `a₃(W) ∈ {0, ±3}`):

1. **Joint Algebraic Independence of Bernardi's `σ`-Regulator and the Strict `p`-adic BSD Regulator**
   (`algebraicIndependent_bernardi_and_strict_regulators`):
   For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every odd supersingular
   prime `p ≥ 3`, every `r ≥ 1`, and every `ℤ`-linearly independent `r`-tuple
   `P : Fin r → W.toAffine.Point`, the pair `(bernardiRegulator W p P, strictPadicRegulator W p P)`
   is jointly algebraically independent over `cpAlg p` (`ℚ̄ ⊂ ℂ_[p]`) and over `ℚ` (natively in
   `ℚ_[p]`).
2. **Bernardi–Perrin-Riou's 1993 Conjecture on Supersingular `D_cris`-Regulator Nonvanishing**
   (`perrinRiou_and_bernardi_supersingular_regulator_nonvanishing`, resolving D. Bernardi &
   B. Perrin-Riou, *C. R. Acad. Sci. Paris Sér. I Math.* **317** (1993), 227–232; B. Perrin-Riou,
   *Ann. Inst. Fourier* **43** (1993), §3.3; F. Sprung, *Compos. Math.* **153** (2017),
   `arXiv:1512.09362v1`, Question 1.3):
   `perrinRiouRegulator W p P ≠ 0`, `Transcendental ℚ (bernardiRegulator W p P)`, and
   `bernardiRegulator W p P ≠ 0` across all ranks `r ≥ 1` and all odd supersingular primes `p ≥ 3`.
3. **Perrin-Riou / Wuthrich / Castella Strict (Fine) Mordell–Weil Regulator Nonvanishing**
   (`strict_supersingular_regulator_and_gram_determinant_nonvanishing`, resolving B. Perrin-Riou,
   *Invent. Math.* **115** (1994); C. Wuthrich, *J. Algebraic Geom.* **16** (2007), 201–228;
   F. Castella, `arXiv:2502.19618v2`, Definition 2.3.2, Theorem 2.4.1 & Theorem A; Kundu–Ray
   Conjecture 3.15, and unconditionally removing the `Reg_p^str ≠ 0` hypothesis from supersingular
   `p`-adic BSD):
   `Transcendental ℚ (strictPadicRegulator W p P)`, `strictPadicRegulator W p P ≠ 0`, and the
   splitting-invariant `m × m` (`m = r - 1`) strict-kernel height Gram determinant on a unimodular
   `ℤ_[p]`-basis of `ker(log_ω : ℤ_[p]^r → ℚ_[p])` is unconditionally nonzero.
4. **Sprung's Tandem (`♯ / ♭`) Chromatic Supersingular Regulator Nonvanishing**
   (`sprung_tandem_supersingular_regulator_nonvanishing`, F. Sprung, `arXiv:1512.09362v1`,
   Definition 2.4 & Theorem 1.5):
   `sprungTandemRegulator W p φ P ≠ 0` for every crystalline Frobenius operator `φ` satisfying
   `IsSupersingularCrystallineFrobenius W p φ` (witnessed by `canonicalSupersingularFrobenius W p`).
5. **Concrete Non-CM Exceptional-Trace Witness on Cremona `37a1` at `p = 3` (`a₃ = -3`)**
   (`curve37a1_supersingular_regulators_at_three`):
   Unconditional instantiation on non-CM `curve37a1` (`y² + y = x³ - x`) with generator
   `point37a1 = (0, 0)` at supersingular prime `p = 3` (`apTrace curve37a1 3 = -3`).
-/

@[expose] public section

noncomputable section

open Matrix WeierstrassCurve WeierstrassCurve.Affine
open TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms (cpAlg)
open TruthMines.SprungChromaticConjectures
  (apTrace HasGoodReductionAt HasGoodSupersingularReductionAt)

namespace TruthMines.SupersingularPadicBsdRegulator

/-! ## Section 1: Main Unconditional Supersingular `p`-adic BSD Regulator Theorems -/

/-- **Theorem 1 (Joint Algebraic Independence of Bernardi's `σ`-Regulator and the Strict `p`-adic
BSD Regulator Across All Ranks `r ≥ 1` and All Odd Supersingular Primes `p ≥ 3`)**:

For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every odd prime `p ≥ 3` of
good supersingular reduction (`HasGoodSupersingularReductionAt W p`), every `r ≥ 1`, and every
`ℤ`-linearly independent `r`-tuple `P : Fin r → W.toAffine.Point`, Bernardi's canonical `σ`-height
regulator `bernardiRegulator W p P` and the Perrin-Riou / Wuthrich / Castella strict `p`-adic
regulator `strictPadicRegulator W p P` are jointly algebraically independent over `cpAlg p`
(`ℚ̄ ⊂ ℂ_[p]`) and over `ℚ` (natively inside `ℚ_[p]`). -/
theorem algebraicIndependent_bernardi_and_strict_regulators
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (hss : HasGoodSupersingularReductionAt W p)
    {r : ℕ} (hr : 1 ≤ r)
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    AlgebraicIndependent (cpAlg p)
      ![algebraMap ℚ_[p] ℂ_[p] (bernardiRegulator W p P),
        algebraMap ℚ_[p] ℂ_[p] (strictPadicRegulator W p P)] ∧
    AlgebraicIndependent ℚ ![bernardiRegulator W p P, strictPadicRegulator W p P] := by
  have hmain :=
    supersingular_regulators_of_entry_independence W p hss hr P
      (algebraicIndependent_bernardiHeightEntries_and_ellFormalLogs W p hp3 hss hr hP)
  exact ⟨hmain.1, hmain.2.1⟩

/-- **Theorem 2 (Resolution of Bernardi–Perrin-Riou's 1993 Conjecture Across All Ranks `r ≥ 1` and
All Odd Supersingular Primes `p ≥ 3`)**:

For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every odd prime `p ≥ 3` of
good supersingular reduction (`HasGoodSupersingularReductionAt W p`), every `r ≥ 1`, and every
`ℤ`-linearly independent `r`-tuple `P : Fin r → W.toAffine.Point`:
1. Perrin-Riou's `D_cris(V_p W)`-valued `p`-adic regulator `perrinRiouRegulator W p P` is nonzero,
   and satisfies Perrin-Riou's symplectic determinant identity
   `det H_{p, ν}(P) = ν₁^(r - 1) · [perrinRiouRegulator W p P, ν]_dR` for all `ν ∈ DieudonneSpace p`;
2. Bernardi's canonical `p`-adic `σ`-regulator `bernardiRegulator W p P ∈ ℚ_[p]` is transcendental
   over `ℚ` and nonzero. -/
theorem perrinRiou_and_bernardi_supersingular_regulator_nonvanishing
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (hss : HasGoodSupersingularReductionAt W p)
    {r : ℕ} (hr : 1 ≤ r)
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    perrinRiouRegulator W p P ≠ 0 ∧
    (∀ ν : DieudonneSpace p,
      (padicSplittingHeightMatrix W p ν P).det =
        ν 1 ^ (r - 1) * deRhamSymplectic (perrinRiouRegulator W p P) ν) ∧
    Transcendental ℚ (bernardiRegulator W p P) ∧
    bernardiRegulator W p P ≠ 0 := by
  have hmain :=
    supersingular_regulators_of_entry_independence W p hss hr P
      (algebraicIndependent_bernardiHeightEntries_and_ellFormalLogs W p hp3 hss hr hP)
  exact ⟨hmain.2.2.1, fun ν => perrinRiou_symplectic_det_identity W p hr ν P,
    hmain.2.2.2.1, hmain.2.2.2.2.1⟩

/-- **Theorem 3 (Perrin-Riou / Wuthrich / Castella Strict Mordell–Weil Regulator & Strict-Kernel
Gram Determinant Nonvanishing Across All Ranks `r = m + 1 ≥ 1` and All Odd Supersingular `p ≥ 3`)**:

For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every odd prime `p ≥ 3` of
good supersingular reduction (`HasGoodSupersingularReductionAt W p`), every `m : ℕ`
(`r = m + 1 ≥ 1`), and every `ℤ`-linearly independent `(m + 1)`-tuple
`P : Fin (m + 1) → W.toAffine.Point`:
1. The strict (fine) `p`-adic BSD regulator `strictPadicRegulator W p P ∈ ℚ_[p]` is transcendental
   over `ℚ` and nonzero (`strictPadicRegulator W p P ≠ 0`), unconditionally discharging the
   regulator nonvanishing hypothesis of Perrin-Riou's arithmetic `p`-adic BSD theorem and
   Castella's signed-Selmer `p`-adic BSD theorem (`arXiv:2502.19618v2`, Theorem 2.4.1 & Theorem A);
2. There exist a pivot index `i₀ : Fin (m + 1)` (`ellFormalLog W p (P i₀) ≠ 0`) and a unimodular
   basis matrix `V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ_[p]` (`V.det = 1 ∨ V.det = -1`) whose
   first `m` columns form a `ℤ_[p]`-basis of the strict subgroup
   `ker(log_ω : ℤ_[p]^{m+1} → ℚ_[p])` such that for **every** normalized `D_cris`-splitting
   `ν = ![ν₀, 1]`, the `m × m` strict-kernel height Gram determinant
   `det ((Vᵀ H_{p, ![ν₀, 1]}(P) V)_{1 ≤ a, b ≤ m})` is **nonzero** and satisfies
   `det ((Vᵀ H_{p, ![ν₀, 1]}(P) V)_{1 ≤ a, b ≤ m}) * (ellFormalLog W p (P i₀))² =
     strictPadicRegulator W p P`. -/
theorem strict_supersingular_regulator_and_gram_determinant_nonvanishing
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (hss : HasGoodSupersingularReductionAt W p)
    {m : ℕ} {P : Fin (m + 1) → W.toAffine.Point} (hP : LinearIndependent ℤ P) :
    Transcendental ℚ (strictPadicRegulator W p P) ∧
    strictPadicRegulator W p P ≠ 0 ∧
    ∃ (i₀ : Fin (m + 1)) (V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ_[p]),
      ellFormalLog W p (P i₀) ≠ 0 ∧
      (V.det = 1 ∨ V.det = -1) ∧
      (∀ x : Fin (m + 1) → ℤ_[p],
        (∑ i : Fin (m + 1), ellFormalLog W p (P i) * (x i : ℚ_[p])) = 0 ↔
          ∃ y : Fin m → ℤ_[p], ∀ i, x i = ∑ j : Fin m, V i j.castSucc * y j) ∧
      ∀ ν₀ : ℚ_[p],
        let V_Q := V.map (algebraMap ℤ_[p] ℚ_[p])
        let H_ν := padicSplittingHeightMatrix W p ![ν₀, 1] P
        ((V_Q.transpose * H_ν * V_Q).submatrix Fin.castSucc Fin.castSucc).det ≠ 0 ∧
        ((V_Q.transpose * H_ν * V_Q).submatrix Fin.castSucc Fin.castSucc).det *
            (ellFormalLog W p (P i₀)) ^ 2 =
          strictPadicRegulator W p P := by
  have hr : 1 ≤ m + 1 := Nat.succ_pos m
  have hmain :=
    supersingular_regulators_of_entry_independence W p hss hr P
      (algebraicIndependent_bernardiHeightEntries_and_ellFormalLogs W p hp3 hss hr hP)
  have hstr_trans : Transcendental ℚ (strictPadicRegulator W p P) := hmain.2.2.2.2.2.1
  have hstr_ne : strictPadicRegulator W p P ≠ 0 := hmain.2.2.2.2.2.2.1
  have hq_ne : ellFormalLogVec W p P ≠ 0 := ellFormalLogVec_ne_zero W p hp3 hss.1 hr hP
  obtain ⟨i₀, V, hqi₀, hV_det, hspan, hfac⟩ :=
    exists_strictSubgroupGram_factorization W p P hq_ne
  refine ⟨hstr_trans, hstr_ne, i₀, V, hqi₀, hV_det, hspan, fun ν₀ => ?_⟩
  have hfac_ν := hfac ν₀
  refine ⟨?_, hfac_ν⟩
  intro hdet0
  apply hstr_ne
  rw [← hfac_ν, hdet0, zero_mul]

/-- **Theorem 4 (Sprung's Tandem `♯ / ♭` Chromatic Supersingular Regulator Nonvanishing Across All
Ranks `r ≥ 1` and All Odd Supersingular Primes `p ≥ 3`)**:

For every elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`), every odd prime `p ≥ 3` of
good supersingular reduction (`HasGoodSupersingularReductionAt W p`, including `p = 3` with
`a₃(W) ∈ {0, ±3}`), every `r ≥ 1`, every `ℤ`-linearly independent `r`-tuple
`P : Fin r → W.toAffine.Point`, and every crystalline Frobenius matrix
`φ : Matrix (Fin 2) (Fin 2) ℚ_[p]` satisfying `IsSupersingularCrystallineFrobenius W p φ`
(witnessed unconditionally by `canonicalSupersingularFrobenius W p`):
1. `sprungTandemRegulator W p φ P ≠ 0` (`(Reg_p^♯, Reg_p^♭) ≠ (0, 0)` in `ℚ_[p]²`);
2. `perrinRiouRegulator W p P = Reg_p^♯ · N^♯ + Reg_p^♭ · N^♭` in `DieudonneSpace p`. -/
theorem sprung_tandem_supersingular_regulator_nonvanishing
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (hss : HasGoodSupersingularReductionAt W p)
    {r : ℕ} (hr : 1 ≤ r)
    {P : Fin r → W.toAffine.Point} (hP : LinearIndependent ℤ P)
    {φ : Matrix (Fin 2) (Fin 2) ℚ_[p]}
    (hφ : IsSupersingularCrystallineFrobenius W p φ) :
    sprungTandemRegulator W p φ P ≠ 0 ∧
    perrinRiouRegulator W p P =
      (sprungTandemRegulator W p φ P 0) •
        (![(apTrace W p : ℚ_[p]) - (p : ℚ_[p]) * φ 0 0, -((p : ℚ_[p]) * φ 1 0)] :
          DieudonneSpace p) +
      (sprungTandemRegulator W p φ P 1) • (![1, 0] : DieudonneSpace p) := by
  have hmain :=
    supersingular_regulators_of_entry_independence W p hss hr P
      (algebraicIndependent_bernardiHeightEntries_and_ellFormalLogs W p hp3 hss hr hP)
  exact ⟨hmain.2.2.2.2.2.2.2 φ hφ,
    (sprungTandemRegulator_basis_and_ne_zero_iff W p hss hφ P).1⟩

/-! ## Section 2: Concrete Non-Vacuity Witness on Non-CM `curve37a1` at Supersingular `p = 3` (`a₃ = -3`) -/

section ConcreteWitness37a1

open IsDiscreteValuationRing IsLocalRing IsDedekindDomain.HeightOneSpectrum
open TruthMines.Core.NumberTheory.EllipticArithmetic.RationalEuler
  (dvr_exists_integral_variableChange_of_isMinimal
   dvr_reduction_and_classes_of_integral_variableChange
   weierstrassPointEquivOfRingEquiv)

private lemma linearIndependent_singleton_of_not_isOfFinAddOrder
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

/-- For any `ℤ`-integral Weierstrass curve `W_Z : WeierstrassCurve ℤ` whose discriminant `W_Z.Δ` is
not divisible by a prime `p`, `W = W_Z.baseChange ℚ` has good reduction at `p` and Frobenius trace
`apTrace W p = p + 1 - Nat.card (W_Z.map (Int.castRingHom (ZMod p))).toAffine.Point`. -/
private theorem hasGoodReductionAt_and_apTrace_of_intModel
    (W_Z : WeierstrassCurve ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hndvd : ¬ ((p : ℤ) ∣ W_Z.Δ)) :
    let W : WeierstrassCurve ℚ := W_Z.baseChange ℚ
    HasGoodReductionAt W p ∧
    apTrace W p =
      (p : ℤ) + 1 - (Nat.card (W_Z.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ) := by
  let W : WeierstrassCurve ℚ := W_Z.baseChange ℚ
  let W_Zp : WeierstrassCurve ℤ_[p] := W_Z.baseChange ℤ_[p]
  let W_p : WeierstrassCurve ℚ_[p] := W.baseChange ℚ_[p]
  have hWp_bc : W_Zp.baseChange ℚ_[p] = W_p := by
    dsimp [W_Zp, W_p, W]
    ext <;> simp [WeierstrassCurve.baseChange]
  have hInt : WeierstrassCurve.IsIntegral ℤ_[p] W_p := ⟨⟨W_Zp, hWp_bc.symm⟩⟩
  have hΔ_ne_mod : (W_Z.Δ : ZMod p) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd W_Z.Δ p).mp h0)
  have hres_Δ : PadicInt.residueField (IsLocalRing.residue ℤ_[p] W_Zp.Δ) = (W_Z.Δ : ZMod p) := by
    have hΔ_eq : W_Zp.Δ = (W_Z.Δ : ℤ_[p]) := by
      dsimp [W_Zp]; simp [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [hΔ_eq, map_intCast, map_intCast]
  have hnot_mem : W_Zp.Δ ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    intro h0
    apply hΔ_ne_mod
    rw [← hres_Δ, h0, map_zero]
  have hv_one : valuation ℚ_[p] (maximalIdeal ℤ_[p]) W_p.Δ = 1 := by
    have hΔ_Wp : W_p.Δ = algebraMap ℤ_[p] ℚ_[p] W_Zp.Δ := by
      rw [← hWp_bc, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    rw [hΔ_Wp]
    have hle := valuation_le_one (K := ℚ_[p]) (maximalIdeal ℤ_[p]) W_Zp.Δ
    have hnot_lt : ¬ (valuation ℚ_[p] (maximalIdeal ℤ_[p]) (algebraMap ℤ_[p] ℚ_[p] W_Zp.Δ) < 1) := by
      rwa [valuation_lt_one_iff_mem]
    exact le_antisymm hle (not_lt.mp hnot_lt)
  have hMin₁ : WeierstrassCurve.IsMinimal ℤ_[p] W_p := by
    refine ⟨⟨by simpa [one_smul] using hInt, ?_⟩⟩
    intro C _ _
    change (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W_p)).1 ≤
      (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (1 • W_p)).1
    rw [one_smul, WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral ℤ_[p] W_p, hv_one]
    exact (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C • W_p)).2
  have hGood₁ : W_p.HasGoodReduction ℤ_[p] :=
    { toIsMinimal := hMin₁, goodReduction := hv_one }
  have hΔ_Wp_ne : W_p.Δ ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hv_one
    exact zero_ne_one hv_one
  let C₀ := (W_p.exists_isMinimal ℤ_[p]).choose
  have hmin_def : C₀ • W_p = W_p.minimal ℤ_[p] := rfl
  obtain ⟨CR, hCR⟩ :=
    @dvr_exists_integral_variableChange_of_isMinimal ℤ_[p] _ _ _ ℚ_[p] _ _ _
      W_p (W_p.minimal ℤ_[p]) hMin₁ inferInstance hΔ_Wp_ne C₀ hmin_def
  have hCR_smul : CR.baseChange ℚ_[p] • W_p = W_p.minimal ℤ_[p] := by
    rw [hCR]; exact hmin_def
  obtain ⟨hcard_min, hgood_iff, _, _⟩ :=
    @dvr_reduction_and_classes_of_integral_variableChange ℤ_[p] _ _ _ ℚ_[p] _ _ _
      W_p (W_p.minimal ℤ_[p]) hMin₁ inferInstance CR hCR_smul
  have hgood_W : HasGoodReductionAt W p := hgood_iff.mpr hGood₁
  have hIM_eq : @WeierstrassCurve.integralModel ℤ_[p] _ ℚ_[p] _ _ W_p hInt = W_Zp := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective ℤ_[p] ℚ_[p])
    exact (@WeierstrassCurve.baseChange_integralModel_eq ℤ_[p] _ ℚ_[p] _ _ W_p hInt).trans
      hWp_bc.symm
  have hred_map :
      (@WeierstrassCurve.reduction ℤ_[p] _ _ _ ℚ_[p] _ _ _ W_p hMin₁).map
        PadicInt.residueField.toRingHom =
        W_Z.map (Int.castRingHom (ZMod p)) := by
    change ((@WeierstrassCurve.integralModel ℤ_[p] _ ℚ_[p] _ _ W_p hInt).map
      (IsLocalRing.residue ℤ_[p])).map PadicInt.residueField.toRingHom = _
    rw [hIM_eq]
    dsimp [W_Zp, WeierstrassCurve.baseChange]
    ext <;> simp
  have hcard_red :
      Nat.card (@WeierstrassCurve.reduction ℤ_[p] _ _ _ ℚ_[p] _ _ _ W_p hMin₁).toAffine.Point =
        Nat.card (W_Z.map (Int.castRingHom (ZMod p))).toAffine.Point := by
    rw [← hred_map]
    exact Nat.card_congr
      (weierstrassPointEquivOfRingEquiv PadicInt.residueField
        (@WeierstrassCurve.reduction ℤ_[p] _ _ _ ℚ_[p] _ _ _ W_p hMin₁))
  refine ⟨hgood_W, ?_⟩
  unfold apTrace
  change (p : ℤ) + 1 - (Nat.card ((W_p.minimal ℤ_[p]).reduction ℤ_[p]).toAffine.Point : ℤ) = _
  rw [hcard_min, hcard_red]

/-- Cremona's minimal rank-`1` non-CM elliptic curve `37a1` (`y² + y = x³ - x`, `Δ = 37`,
`j = 110592 / 37 ∉ ℤ`). -/
def curve37a1 : WeierstrassCurve ℚ :=
  ⟨0, 0, 1, -1, 0⟩

instance curve37a1_isElliptic : curve37a1.IsElliptic := by
  constructor
  norm_num [curve37a1, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- Generator `P = (0, 0) ∈ curve37a1(ℚ)`. -/
def point37a1 : curve37a1.toAffine.Point :=
  Point.some 0 0 ((curve37a1.toAffine.equation_iff_nonsingular).mp
    (by norm_num [WeierstrassCurve.Affine.equation_iff, curve37a1]))

/-- Non-CM Cremona `37a1` (`y² + y = x³ - x`, `Δ = 37`) has good supersingular reduction at `p = 3`
with exceptional nonzero Frobenius trace `apTrace curve37a1 3 = -3`. -/
theorem curve37a1_goodSupersingularReduction_at_three :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    HasGoodSupersingularReductionAt curve37a1 3 ∧
      apTrace curve37a1 3 = -3 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let W37_Z : WeierstrassCurve ℤ := ⟨0, 0, 1, -1, 0⟩
  have hbc : W37_Z.baseChange ℚ = curve37a1 := by
    ext <;> simp [W37_Z, curve37a1, WeierstrassCurve.baseChange]
  have hΔ : W37_Z.Δ = 37 := by
    norm_num [W37_Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  have hndvd : ¬ ((3 : ℤ) ∣ W37_Z.Δ) := by rw [hΔ]; decide
  obtain ⟨hgood, htrace⟩ := hasGoodReductionAt_and_apTrace_of_intModel W37_Z 3 hndvd
  rw [hbc] at hgood htrace
  let W37_F3 : WeierstrassCurve (ZMod 3) := W37_Z.map (Int.castRingHom (ZMod 3))
  have : W37_F3.IsElliptic := by
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    have hΔ3 : W37_F3.Δ = (1 : ZMod 3) := by
      dsimp [W37_F3, W37_Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      decide
    rw [hΔ3]; decide
  have hcard : Nat.card W37_F3.toAffine.Point = 7 := by
    rw [Nat.card_congr W37_F3.toAffine.pointEquiv]
    change Nat.card (Option {xy : ZMod 3 × ZMod 3 // W37_F3.toAffine.Equation xy.1 xy.2}) = 7
    have heq_dec : DecidablePred (fun xy : ZMod 3 × ZMod 3 => W37_F3.toAffine.Equation xy.1 xy.2) :=
      fun xy => by
        dsimp only
        rw [WeierstrassCurve.Affine.equation_iff]
        infer_instance
    let : Fintype {xy : ZMod 3 × ZMod 3 // W37_F3.toAffine.Equation xy.1 xy.2} :=
      @Subtype.fintype _ _ heq_dec inferInstance
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype]
    have hfilt :
        (Finset.univ.filter fun xy : ZMod 3 × ZMod 3 =>
          xy.2 ^ 2 + W37_F3.a₁ * xy.1 * xy.2 + W37_F3.a₃ * xy.2 =
            xy.1 ^ 3 + W37_F3.a₂ * xy.1 ^ 2 + W37_F3.a₄ * xy.1 + W37_F3.a₆).card = 6 := by
      dsimp [W37_F3, W37_Z]
      decide
    simpa only [WeierstrassCurve.Affine.equation_iff] using congrArg (· + 1) hfilt
  have hap : apTrace curve37a1 3 = -3 := by
    rw [htrace]
    change (3 : ℤ) + 1 - (Nat.card W37_F3.toAffine.Point : ℤ) = -3
    rw [hcard]
    norm_num
  refine ⟨⟨hgood, ?_⟩, hap⟩
  rw [hap]
  exact ⟨-1, by norm_num⟩

theorem point37a1_not_isOfFinAddOrder : ¬ IsOfFinAddOrder point37a1 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let W37_Z : WeierstrassCurve ℤ := ⟨0, 0, 1, -1, 0⟩
  have hbc : W37_Z.baseChange ℚ = curve37a1 := by
    ext <;> simp [W37_Z, curve37a1, WeierstrassCurve.baseChange]
  let P₂ : curve37a1.toAffine.Point :=
    Point.some 1 0 ((curve37a1.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, curve37a1]))
  let P₃ : curve37a1.toAffine.Point :=
    Point.some (-1) (-1) ((curve37a1.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, curve37a1]))
  let P₄ : curve37a1.toAffine.Point :=
    Point.some 2 (-3) ((curve37a1.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, curve37a1]))
  have hns₇ : curve37a1.toAffine.Nonsingular (-5 / 9) (8 / 27) :=
    (curve37a1.toAffine.equation_iff_nonsingular).mp
      (by norm_num [WeierstrassCurve.Affine.equation_iff, curve37a1])
  let P₇ : curve37a1.toAffine.Point := Point.some (-5 / 9) (8 / 27) hns₇
  have h2P : (2 : ℕ) • point37a1 = P₂ := by
    rw [two_nsmul]; dsimp [point37a1, P₂]
    rw [Point.add_self_of_Y_ne (by norm_num [WeierstrassCurve.Affine.negY, curve37a1])]
    congr 1
    · rw [WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl (by norm_num [WeierstrassCurve.Affine.negY, curve37a1])]
      norm_num [curve37a1]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl (by norm_num [WeierstrassCurve.Affine.negY, curve37a1])]
      norm_num [WeierstrassCurve.Affine.negY, curve37a1]
  have h3P : P₂ + point37a1 = P₃ := by
    dsimp [P₂, point37a1, P₃]
    rw [Point.add_of_X_ne (by norm_num)]
    congr 1
    · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [curve37a1]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [WeierstrassCurve.Affine.negY, curve37a1]
  have h4P : (2 : ℕ) • P₂ = P₄ := by
    rw [two_nsmul]; dsimp [P₂, P₄]
    rw [Point.add_self_of_Y_ne (by norm_num [WeierstrassCurve.Affine.negY, curve37a1])]
    congr 1
    · rw [WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl (by norm_num [WeierstrassCurve.Affine.negY, curve37a1])]
      norm_num [curve37a1]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl (by norm_num [WeierstrassCurve.Affine.negY, curve37a1])]
      norm_num [WeierstrassCurve.Affine.negY, curve37a1]
  have h7P_add : P₄ + P₃ = P₇ := by
    dsimp [P₄, P₃, P₇]
    rw [Point.add_of_X_ne (by norm_num)]
    congr 1
    · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [curve37a1]
    · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      norm_num [WeierstrassCurve.Affine.negY, curve37a1]
  have h7P : (7 : ℕ) • point37a1 = P₇ := by
    have h4 : (4 : ℕ) • point37a1 = P₄ := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul, h2P, h4P]
    have h3 : (3 : ℕ) • point37a1 = P₃ := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul, h2P, h3P]
    rw [show (7 : ℕ) = 4 + 3 by rfl, add_nsmul, h4, h3, h7P_add]
  have hnorm_gt : 1 < ‖((-5 / 9 : ℚ) : ℚ_[3])‖ := by
    have hcast : ((-5 / 9 : ℚ) : ℚ_[3]) = -((5 : ℕ) : ℚ_[3]) / ((3 : ℚ_[3]) ^ 2) := by norm_num
    have h5 : ‖((5 : ℕ) : ℚ_[3])‖ = 1 :=
      (Padic.norm_natCast_eq_one_iff (p := 3) (n := 5)).mpr (by decide)
    have h3 : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by simpa using (Padic.norm_p (p := 3))
    rw [hcast, norm_div, norm_neg, h5, norm_pow, h3]
    norm_num
  have hΔ_lt : W37_Z.Δ.natAbs < 2 ^ 12 := by
    have hΔ : W37_Z.Δ = 37 := by
      norm_num [W37_Z, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    rw [hΔ]; decide
  have hlog_ne : ellFormalLog curve37a1 3 P₇ ≠ 0 :=
    ellFormalLog_ne_zero_of_small_intDisc_and_norm_gt_one curve37a1 W37_Z hbc hΔ_lt 3 le_rfl
      hns₇ hnorm_gt
  obtain ⟨hss, _⟩ := curve37a1_goodSupersingularReduction_at_three
  intro hfin
  have hlog0 : ellFormalLog curve37a1 3 point37a1 = 0 :=
    (ellFormalLog_eq_zero_iff_isOfFinAddOrder curve37a1 3 le_rfl hss.1 point37a1).mpr hfin
  apply hlog_ne
  rw [← h7P, map_nsmul, hlog0, nsmul_zero]

/-- **Theorem 5 (Concrete Non-Vacuity Corollary on Non-CM `curve37a1` at Supersingular `p = 3`,
`a₃ = -3`)**:

Instantiates Theorems 1–4 unconditionally on Cremona `37a1` (`y² + y = x³ - x`, non-CM,
`j = 110592 / 37`) with non-torsion point `point37a1 = (0, 0)` at the exceptional supersingular
prime `p = 3` (`apTrace curve37a1 3 = -3`). -/
theorem curve37a1_supersingular_regulators_at_three :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    let P37 : Fin 1 → curve37a1.toAffine.Point := ![point37a1]
    HasGoodSupersingularReductionAt curve37a1 3 ∧
    apTrace curve37a1 3 = -3 ∧
    AlgebraicIndependent ℚ ![bernardiRegulator curve37a1 3 P37,
      strictPadicRegulator curve37a1 3 P37] ∧
    perrinRiouRegulator curve37a1 3 P37 ≠ 0 ∧
    Transcendental ℚ (bernardiRegulator curve37a1 3 P37) ∧
    Transcendental ℚ (strictPadicRegulator curve37a1 3 P37) ∧
    sprungTandemRegulator curve37a1 3
      (canonicalSupersingularFrobenius curve37a1 3) P37 ≠ 0 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P37 : Fin 1 → curve37a1.toAffine.Point := ![point37a1]
  obtain ⟨hss, hap⟩ := curve37a1_goodSupersingularReduction_at_three
  have hli : LinearIndependent ℤ P37 :=
    linearIndependent_singleton_of_not_isOfFinAddOrder point37a1_not_isOfFinAddOrder
  have h1 := algebraicIndependent_bernardi_and_strict_regulators curve37a1 3 le_rfl hss
    Nat.one_pos hli
  have h2 := perrinRiou_and_bernardi_supersingular_regulator_nonvanishing curve37a1 3 le_rfl hss
    Nat.one_pos hli
  have h3 := strict_supersingular_regulator_and_gram_determinant_nonvanishing curve37a1 3 le_rfl
    hss (m := 0) hli
  have h4 := sprung_tandem_supersingular_regulator_nonvanishing curve37a1 3 le_rfl hss
    Nat.one_pos hli (canonicalSupersingularFrobenius_spec curve37a1 3)
  exact ⟨hss, hap, h1.2, h2.1, h2.2.2.1, h3.1, h4.1⟩

end ConcreteWitness37a1

end TruthMines.SupersingularPadicBsdRegulator

end
