import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetric-Matrix Congruence Parametrization and Repair of the Veronese Off-Diagonal Invariant

In May 2025, Lasse Grimmelt and Jori Merikoski (`arXiv:2505.00493v2`, *On the greatest prime factor
and uniform equidistribution of quadratic polynomials*) proved unconditionally that the greatest
prime factor of `n² + h` satisfies `P⁺(n² + h) ≥ n^{1.312}` infinitely often, removing the
Selberg eigenvalue conjecture assumption from Merikoski's `2023` conditional exponent `1.312` by
performing divisor switching directly in physical space on `2 × 2` symmetric integer matrices under
the congruence action `γ ⋄ g = γ g γᵗ` of `SL₂(ℤ)` and `Γ₀(q)`.

This module formalizes their physical-space algebraic machinery and establishes a pure-kernel
correction to Proposition 4.1 (the off-diagonal Heegner-point automorphic kernel bound) of
`arXiv:2505.00493v2`:

1. **`SL₂` congruence invariance and Type II lower-triangular pair alignment** (Section 3,
   Lemmas 3.1–3.2 of `arXiv:2505.00493v2`):
   - Exact preservation of the discriminant `𝔞𝔠 - 𝔟²` under `γ ⋄ g = γ g γᵗ` for `γ ∈ SL₂(R)`.
   - Exact `Γ₀(a * d)` congruence preservation of `a * d ∣ 𝔠` and `a ∣ 𝔟`.
   - Complete proof of the Type II symmetric-pair alignment theorem (`typeTwoSymmetricPair_align`,
     Grimmelt–Merikoski Lemma 3.2): automatic coprimality `IsCoprime a (s * 𝔞)` deduced from
     `𝔞𝔠 - 𝔟² = a * h` and `IsCoprime a h`, existence of lower-triangular unipotent shifts
     `n[a s n₁ u₁]ᵗ ⋄ g₁ = n[a s n₂ u₂]ᵗ ⋄ g₂` landing in level `a * s * n₁ * n₂`, and exact
     uniqueness modulo the lattice `(n₂, n₁) ℤ`.
2. **Refutation of the misprinted `u₂² - 2 u₁ u₃` invariant and exact Veronese resultant repair**
   (Proposition 4.1, page 8 of `arXiv:2505.00493v2`):
   - In `arXiv:2505.00493v2`, Proposition 4.1, the off-diagonal congruence divisor indicator uses
     the quartic form `F_GM(w₁, z₂) := u₂² - 2 u₁ u₃` on the cross-product
     `(u₁, u₂, u₃) = (𝔞₁, 𝔟₁, 𝔠₁) × (𝔞₂, 𝔟₂, 𝔠₂)`. We prove (`misprintedHeegnerQuartic_counterexample`
     and `misprintedHeegnerQuartic_dvd_iff_two_mul_ends_dvd`) that `q ∣ (u₂² - 2 u₁ u₃)` **fails**
     already at `h = 1, q = 5` (`w₁ = (1, 0, 1), z₂ = (2, 1, 1), τ = [[1, 1], [1, 2]] ∈ SL₂(ℤ)`),
     and in fact fails whenever `q ∤ 2 u₁ u₃`.
   - Replacing `2` by the Veronese conic discriminant coefficient `4`, i.e.,
     `veroneseHeegnerQuartic := u₂² - 4 u₁ u₃`, we prove the **universal Bezout resultant identity**
     `(a₀ d₀ - b₀ c₀)⁵ (u₂² - 4 u₁ u₃) ∈ (L₁, L₂)` over *every* commutative ring `R`, establishing
     unconditional divisibility `q ∣ veroneseHeegnerQuartic fLeft fRight` for *every* `q ∈ ℤ` and
     *every* `τ ∈ SL₂(ℤ)` without even requiring `gcd(h, q²)` squarefree!
   - Furthermore, we prove the **exact hyperbolic point-pair factorization**
     `u₂² - 4 u₁ u₃ = (𝔞₁ 𝔠₂ + 𝔠₁ 𝔞₂ - 2 𝔟₁ 𝔟₂)² - 4 (𝔞₁ 𝔠₁ - 𝔟₁²)(𝔞₂ 𝔠₂ - 𝔟₂²)` and the
     **sharp off-diagonal lower bound** `4 h + 1 ≤ u₂² - 4 u₁ u₃` for all distinct positive forms
     `fLeft ≠ fRight` of discriminant `h > 0` (attained for every `h ≥ 1` by
     `fLeft = (h, 0, 1), fRight = (h + 1, 1, 1)`).
-/

set_option autoImplicit false

namespace TruthMines.LandauFourthProblem

/-- A symmetric `2 × 2` matrix `[[topLeft, offDiag], [offDiag, botRight]]` (`[[𝔞, 𝔟], [𝔟, 𝔠]]`). -/
@[ext]
structure SymTwoForm (R : Type*) where
  topLeft : R
  offDiag : R
  botRight : R
  deriving DecidableEq, Repr

/-- Positive-definite discriminant convention `𝔞 * 𝔠 - 𝔟² = h` of `SymTwoForm`. -/
def SymTwoForm.discriminant {R : Type*} [CommRing R] (f : SymTwoForm R) : R :=
  f.topLeft * f.botRight - f.offDiag ^ 2

/-- An element `[[topLeft, topRight], [botLeft, botRight]]` of `SL₂(R)`. -/
structure SpecialLinearTwo (R : Type*) [CommRing R] where
  topLeft : R
  topRight : R
  botLeft : R
  botRight : R
  det_eq_one : topLeft * botRight - topRight * botLeft = 1

/-- The congruence action `γ ⋄ f = γ f γᵗ` of `SL₂(R)` on symmetric `2 × 2` forms. -/
def symCongruenceAction {R : Type*} [CommRing R]
    (g : SpecialLinearTwo R) (f : SymTwoForm R) : SymTwoForm R where
  topLeft :=
    g.topLeft ^ 2 * f.topLeft + 2 * g.topLeft * g.topRight * f.offDiag +
      g.topRight ^ 2 * f.botRight
  offDiag :=
    g.topLeft * g.botLeft * f.topLeft +
      (g.topLeft * g.botRight + g.topRight * g.botLeft) * f.offDiag +
      g.topRight * g.botRight * f.botRight
  botRight :=
    g.botLeft ^ 2 * f.topLeft + 2 * g.botLeft * g.botRight * f.offDiag +
      g.botRight ^ 2 * f.botRight

/-- Lower-triangular unipotent matrix `n[x]ᵗ = [[1, 0], [x, 1]] ∈ SL₂(R)`. -/
def lowerUnipotentTwo {R : Type*} [CommRing R] (x : R) : SpecialLinearTwo R where
  topLeft := 1
  topRight := 0
  botLeft := x
  botRight := 1
  det_eq_one := by ring

/-- Projective binary quadratic evaluation `c² 𝔞 + 2 c d 𝔟 + d² 𝔠 = (τ ⋄ f).botRight`. -/
def binaryQuadEval {R : Type*} [CommRing R] (f : SymTwoForm R) (cVal dVal : R) : R :=
  cVal ^ 2 * f.topLeft + 2 * cVal * dVal * f.offDiag + dVal ^ 2 * f.botRight

/-! ## `SL₂` invariance, `Γ₀(q)` level preservation, and Type II pair alignment -/

/-- Exact discriminant invariance `(γ ⋄ f).discriminant = f.discriminant` for `γ ∈ SL₂(R)`. -/
theorem symCongruenceAction_discriminant {R : Type*} [CommRing R]
    (g : SpecialLinearTwo R) (f : SymTwoForm R) :
    (symCongruenceAction g f).discriminant = f.discriminant := by
  unfold symCongruenceAction SymTwoForm.discriminant
  dsimp only
  have hdet := g.det_eq_one
  linear_combination
    (f.topLeft * f.botRight - f.offDiag ^ 2) *
      (g.topLeft * g.botRight - g.topRight * g.botLeft + 1) * hdet

/-- Bottom-right entry identity `(γ ⋄ f).botRight = binaryQuadEval f γ.botLeft γ.botRight`
(Grimmelt–Merikoski `arXiv:2505.00493v2`, equation `(3.2)`). -/
theorem symCongruenceAction_botRight {R : Type*} [CommRing R]
    (g : SpecialLinearTwo R) (f : SymTwoForm R) :
    (symCongruenceAction g f).botRight = binaryQuadEval f g.botLeft g.botRight :=
  rfl

/-- Action of the Hecke congruence subgroup `Γ₀(a * d)` (`a * d ∣ γ.botLeft`) preserves the
divisibility conditions `a * d ∣ 𝔠` and `a ∣ 𝔟` defining `S_{a,h}(d)`. -/
theorem heckeCongruence_preserves_level {R : Type*} [CommRing R]
    (a d : R) (g : SpecialLinearTwo R) (f : SymTwoForm R)
    (hgamma : a * d ∣ g.botLeft) (hc : a * d ∣ f.botRight) (hb : a ∣ f.offDiag) :
    a * d ∣ (symCongruenceAction g f).botRight ∧
      a ∣ (symCongruenceAction g f).offDiag := by
  rcases hgamma with ⟨kGamma, hkGamma⟩
  rcases hc with ⟨kC, hkC⟩
  rcases hb with ⟨kB, hkB⟩
  constructor
  · refine ⟨a * d * kGamma ^ 2 * f.topLeft + 2 * kGamma * g.botRight * f.offDiag +
      g.botRight ^ 2 * kC, ?_⟩
    unfold symCongruenceAction
    dsimp only
    rw [hkGamma, hkC]
    ring
  · refine ⟨g.topLeft * d * kGamma * f.topLeft +
      (g.topLeft * g.botRight + g.topRight * g.botLeft) * kB +
      g.topRight * g.botRight * d * kC, ?_⟩
    unfold symCongruenceAction
    dsimp only
    rw [hkGamma, hkB, hkC]
    ring

/-- Explicit formula for the lower-triangular unipotent shift `n[x]ᵗ ⋄ f`. -/
theorem symCongruenceAction_lowerUnipotentTwo {R : Type*} [CommRing R]
    (x : R) (f : SymTwoForm R) :
    symCongruenceAction (lowerUnipotentTwo x) f =
      ⟨f.topLeft, f.offDiag + x * f.topLeft,
        x ^ 2 * f.topLeft + 2 * x * f.offDiag + f.botRight⟩ := by
  ext
  · simp [symCongruenceAction, lowerUnipotentTwo]
  · simp [symCongruenceAction, lowerUnipotentTwo, add_comm]
  · simp [symCongruenceAction, lowerUnipotentTwo]

/-- **Grimmelt–Merikoski Type II Symmetric-Pair Alignment Theorem** (`arXiv:2505.00493v2`,
Lemma 3.2, `lem:para2`):
Given two symmetric integer forms `fLeft, fRight` of discriminant `a * h` sharing top-left entry
`𝔞 ≠ 0`, with `(a * s * nLeft) ∣ fLeft.botRight`, `(a * s * nRight) ∣ fRight.botRight`,
`a ∣ fLeft.offDiag`, `a ∣ fRight.offDiag`, and `(s * 𝔞) ∣ (fRight.offDiag - fLeft.offDiag)`,
where `IsCoprime a h` and `IsCoprime nLeft nRight`:
1. `IsCoprime a (s * 𝔞)` follows automatically from the discriminant equation;
2. There exist `(uLeft, uRight) ∈ ℤ²` aligning the full `2 × 2` matrices:
   `n[a s nLeft uLeft]ᵗ ⋄ fLeft = n[a s nRight uRight]ᵗ ⋄ fRight`, and the common aligned matrix
   belongs to level `a * s * nLeft * nRight`;
3. Any two aligning shift pairs `(uLeft, uRight)` and `(uLeft', uRight')` differ by an integer
   multiple of `(nRight, nLeft)` (provided `a ≠ 0` and `s ≠ 0`). -/
theorem typeTwoSymmetricPair_align
    {a h s nLeft nRight : ℤ} {fLeft fRight : SymTwoForm ℤ}
    (hcop_ah : IsCoprime a h)
    (hcop_n : IsCoprime nLeft nRight)
    (hdiscL : fLeft.discriminant = a * h)
    (hdiscR : fRight.discriminant = a * h)
    (htop : fLeft.topLeft = fRight.topLeft)
    (htop_ne : fLeft.topLeft ≠ 0)
    (ha_ne : a ≠ 0)
    (hs_ne : s ≠ 0)
    (hcL : a * s * nLeft ∣ fLeft.botRight)
    (hcR : a * s * nRight ∣ fRight.botRight)
    (hbL : a ∣ fLeft.offDiag)
    (hbR : a ∣ fRight.offDiag)
    (hbDiff : s * fLeft.topLeft ∣ (fRight.offDiag - fLeft.offDiag)) :
    IsCoprime a (s * fLeft.topLeft) ∧
      ∃ uLeft uRight : ℤ,
        symCongruenceAction (lowerUnipotentTwo (a * s * nLeft * uLeft)) fLeft =
          symCongruenceAction (lowerUnipotentTwo (a * s * nRight * uRight)) fRight ∧
        (a * s * nLeft * nRight) ∣
          (symCongruenceAction (lowerUnipotentTwo (a * s * nLeft * uLeft)) fLeft).botRight ∧
        ∀ uLeft' uRight' : ℤ,
          (symCongruenceAction (lowerUnipotentTwo (a * s * nLeft * uLeft')) fLeft =
            symCongruenceAction (lowerUnipotentTwo (a * s * nRight * uRight')) fRight ↔
            ∃ k : ℤ, uLeft' = uLeft + nRight * k ∧ uRight' = uRight + nLeft * k) := by
  rcases hcL with ⟨kCL, hkCL⟩
  rcases hbL with ⟨kBL, hkBL⟩
  have hreduced : fLeft.topLeft * s * nLeft * kCL - a * kBL ^ 2 = h := by
    unfold SymTwoForm.discriminant at hdiscL
    rw [hkCL, hkBL] at hdiscL
    have hmul : a * (fLeft.topLeft * s * nLeft * kCL - a * kBL ^ 2) = a * h := by
      linarith
    exact mul_left_cancel₀ ha_ne hmul
  rcases hcop_ah with ⟨uA, vH, huv_ah⟩
  have hcop_asa : IsCoprime a (s * fLeft.topLeft) := by
    refine ⟨uA - vH * kBL ^ 2, vH * nLeft * kCL, ?_⟩
    calc
      (uA - vH * kBL ^ 2) * a + vH * nLeft * kCL * (s * fLeft.topLeft)
          = uA * a + vH * (fLeft.topLeft * s * nLeft * kCL - a * kBL ^ 2) := by ring
      _ = uA * a + vH * h := by rw [hreduced]
      _ = 1 := huv_ah
  refine ⟨hcop_asa, ?_⟩
  have ha_dvd_diff : a ∣ (fRight.offDiag - fLeft.offDiag) :=
    dvd_sub hbR ⟨kBL, hkBL⟩
  have hasa_dvd_diff : a * (s * fLeft.topLeft) ∣ (fRight.offDiag - fLeft.offDiag) :=
    hcop_asa.mul_dvd ha_dvd_diff hbDiff
  rcases hasa_dvd_diff with ⟨delta, hdelta⟩
  rcases hcop_n with ⟨alphaN, betaN, hbez_n⟩
  let uLeft : ℤ := alphaN * delta
  let uRight : ℤ := -betaN * delta
  have hu_diff : nLeft * uLeft - nRight * uRight = delta := by
    dsimp only [uLeft, uRight]
    calc
      nLeft * (alphaN * delta) - nRight * (-betaN * delta)
          = (alphaN * nLeft + betaN * nRight) * delta := by ring
      _ = 1 * delta := by rw [hbez_n]
      _ = delta := one_mul delta
  have halign_of_diff :
      ∀ vL vR : ℤ,
        symCongruenceAction (lowerUnipotentTwo (a * s * nLeft * vL)) fLeft =
          symCongruenceAction (lowerUnipotentTwo (a * s * nRight * vR)) fRight ↔
          nLeft * vL - nRight * vR = delta := by
    intro vL vR
    constructor
    · intro hmat
      have hoff := congr_arg SymTwoForm.offDiag hmat
      simp only [symCongruenceAction_lowerUnipotentTwo] at hoff
      rw [← htop] at hoff
      have hsub :
          (a * s * fLeft.topLeft) * (nLeft * vL - nRight * vR) =
            (a * s * fLeft.topLeft) * delta := by
        linarith
      have hne_prod : a * s * fLeft.topLeft ≠ 0 :=
        mul_ne_zero (mul_ne_zero ha_ne hs_ne) htop_ne
      exact mul_left_cancel₀ hne_prod hsub
    · intro hv
      let gL := symCongruenceAction (lowerUnipotentTwo (a * s * nLeft * vL)) fLeft
      let gR := symCongruenceAction (lowerUnipotentTwo (a * s * nRight * vR)) fRight
      have hgL_top : gL.topLeft = fLeft.topLeft := by
        dsimp only [gL]
        simp [symCongruenceAction_lowerUnipotentTwo]
      have hgR_top : gR.topLeft = fLeft.topLeft := by
        dsimp only [gR]
        simp [symCongruenceAction_lowerUnipotentTwo, htop]
      have hg_off : gL.offDiag = gR.offDiag := by
        dsimp only [gL, gR]
        simp only [symCongruenceAction_lowerUnipotentTwo]
        rw [← htop]
        have : fRight.offDiag - fLeft.offDiag = a * s * fLeft.topLeft * (nLeft * vL - nRight * vR) := by
          rw [hv]
          linarith
        linarith
      have hgL_disc : gL.discriminant = a * h := by
        dsimp only [gL]
        rw [symCongruenceAction_discriminant, hdiscL]
      have hgR_disc : gR.discriminant = a * h := by
        dsimp only [gR]
        rw [symCongruenceAction_discriminant, hdiscR]
      have hg_bot : gL.botRight = gR.botRight := by
        unfold SymTwoForm.discriminant at hgL_disc hgR_disc
        rw [hgL_top] at hgL_disc
        rw [hgR_top, ← hg_off] at hgR_disc
        have : fLeft.topLeft * gL.botRight = fLeft.topLeft * gR.botRight := by linarith
        exact mul_left_cancel₀ htop_ne this
      ext
      · exact hgL_top.trans hgR_top.symm
      · exact hg_off
      · exact hg_bot
  have hmain_eq :
      symCongruenceAction (lowerUnipotentTwo (a * s * nLeft * uLeft)) fLeft =
        symCongruenceAction (lowerUnipotentTwo (a * s * nRight * uRight)) fRight :=
    (halign_of_diff uLeft uRight).mpr hu_diff
  refine ⟨uLeft, uRight, hmain_eq, ?_, ?_⟩
  · have hL_level :
        a * s * nLeft ∣
          (symCongruenceAction (lowerUnipotentTwo (a * s * nLeft * uLeft)) fLeft).botRight := by
      have htmp :
          a * (s * nLeft) ∣
            (symCongruenceAction (lowerUnipotentTwo (a * s * nLeft * uLeft)) fLeft).botRight := by
        refine (heckeCongruence_preserves_level a (s * nLeft)
          (lowerUnipotentTwo (a * s * nLeft * uLeft)) fLeft ?_ ?_ ⟨kBL, hkBL⟩).1
        · refine ⟨uLeft, ?_⟩
          dsimp only [lowerUnipotentTwo]
          ring
        · refine ⟨kCL, ?_⟩
          linarith
      rwa [← mul_assoc] at htmp
    have hR_level :
        a * s * nRight ∣
          (symCongruenceAction (lowerUnipotentTwo (a * s * nRight * uRight)) fRight).botRight := by
      have htmp :
          a * (s * nRight) ∣
            (symCongruenceAction (lowerUnipotentTwo (a * s * nRight * uRight)) fRight).botRight := by
        refine (heckeCongruence_preserves_level a (s * nRight)
          (lowerUnipotentTwo (a * s * nRight * uRight)) fRight ?_ ?_ hbR).1
        · refine ⟨uRight, ?_⟩
          dsimp only [lowerUnipotentTwo]
          ring
        · rcases hcR with ⟨kCR, hkCR⟩
          refine ⟨kCR, ?_⟩
          linarith
      rwa [← mul_assoc] at htmp
    rw [← hmain_eq] at hR_level
    rcases hL_level with ⟨qL, hqL⟩
    rcases hR_level with ⟨qR, hqR⟩
    have hqn_eq : nLeft * qL = nRight * qR := by
      have : (a * s) * (nLeft * qL) = (a * s) * (nRight * qR) := by linarith
      exact mul_left_cancel₀ (mul_ne_zero ha_ne hs_ne) this
    have hnR_dvd_qL : nRight ∣ qL := by
      have hcop_symm : IsCoprime nRight nLeft := ⟨betaN, alphaN, by linarith⟩
      exact hcop_symm.dvd_of_dvd_mul_left ⟨qR, hqn_eq⟩
    rcases hnR_dvd_qL with ⟨qBoth, rfl⟩
    refine ⟨qBoth, ?_⟩
    linarith
  · intro uLeft' uRight'
    rw [halign_of_diff]
    constructor
    · intro hdiff'
      have hzero : nLeft * (uLeft' - uLeft) = nRight * (uRight' - uRight) := by
        linarith
      by_cases hnR0 : nRight = 0
      · rw [hnR0] at hbez_n hzero
        have hunit : alphaN * nLeft = 1 := by linarith
        have huL_sub : uLeft' - uLeft = 0 := by
          calc
            uLeft' - uLeft = (alphaN * nLeft) * (uLeft' - uLeft) := by rw [hunit, one_mul]
            _ = alphaN * (nLeft * (uLeft' - uLeft)) := by ring
            _ = 0 := by rw [hzero]; ring
        refine ⟨alphaN * (uRight' - uRight), by rw [hnR0]; linarith, ?_⟩
        have huR_sub : uRight' - uRight = nLeft * (alphaN * (uRight' - uRight)) := by
          calc
            uRight' - uRight = (alphaN * nLeft) * (uRight' - uRight) := by rw [hunit, one_mul]
            _ = nLeft * (alphaN * (uRight' - uRight)) := by ring
        linarith
      · have hcop_symm : IsCoprime nRight nLeft := ⟨betaN, alphaN, by linarith⟩
        have hnR_dvd : nRight ∣ (uLeft' - uLeft) :=
          hcop_symm.dvd_of_dvd_mul_left ⟨uRight' - uRight, hzero⟩
        rcases hnR_dvd with ⟨k, hk⟩
        refine ⟨k, by linarith, ?_⟩
        rw [hk] at hzero
        have : nRight * (uRight' - uRight) = nRight * (nLeft * k) := by linarith
        have hsub_uR : uRight' - uRight = nLeft * k := mul_left_cancel₀ hnR0 this
        linarith
    · rintro ⟨k, rfl, rfl⟩
      linarith

/-! ## Counterexample to `arXiv:2505.00493v2` Prop. 4.1 (`u₂² - 2 u₁ u₃`) and Veronese Repair -/

/-- First cross-product coordinate `u₁ = 𝔟₁ 𝔠₂ - 𝔠₁ 𝔟₂`. -/
def symCrossFirst {R : Type*} [CommRing R] (fLeft fRight : SymTwoForm R) : R :=
  fLeft.offDiag * fRight.botRight - fLeft.botRight * fRight.offDiag

/-- Middle cross-product coordinate `u₂ = 𝔠₁ 𝔞₂ - 𝔞₁ 𝔠₂`. -/
def symCrossMid {R : Type*} [CommRing R] (fLeft fRight : SymTwoForm R) : R :=
  fLeft.botRight * fRight.topLeft - fLeft.topLeft * fRight.botRight

/-- Third cross-product coordinate `u₃ = 𝔞₁ 𝔟₂ - 𝔟₁ 𝔞₂`. -/
def symCrossLast {R : Type*} [CommRing R] (fLeft fRight : SymTwoForm R) : R :=
  fLeft.topLeft * fRight.offDiag - fLeft.offDiag * fRight.topLeft

/-- The misprinted quartic form `u₂² - 2 u₁ u₃` written in Proposition 4.1 (page 8) of
Grimmelt and Merikoski (`arXiv:2505.00493v2`). -/
def misprintedHeegnerQuartic {R : Type*} [CommRing R] (fLeft fRight : SymTwoForm R) : R :=
  (symCrossMid fLeft fRight) ^ 2 -
    2 * symCrossFirst fLeft fRight * symCrossLast fLeft fRight

/-- The true Veronese conic resultant quartic form `u₂² - 4 u₁ u₃`. -/
def veroneseHeegnerQuartic {R : Type*} [CommRing R] (fLeft fRight : SymTwoForm R) : R :=
  (symCrossMid fLeft fRight) ^ 2 -
    4 * symCrossFirst fLeft fRight * symCrossLast fLeft fRight

/-- **Explicit Counterexample to the Uncorrected `u₂² - 2 u₁ u₃` Divisibility Claim**:
At discriminant `h = 1` and level `q = 5`, the distinct symmetric forms `fLeft = (1, 0, 1)` and
`fRight = (2, 1, 1)` and `τ = [[1, 1], [1, 2]] ∈ SL₂(ℤ)` satisfy `5 ∣ (τ ⋄ fLeft).botRight` (`= 5`)
and `5 ∣ (τ ⋄ fRight).botRight` (`= 10`), yet `misprintedHeegnerQuartic fLeft fRight = 3` is NOT
divisible by `5`, whereas `veroneseHeegnerQuartic fLeft fRight = 5` IS divisible by `5`. -/
theorem misprintedHeegnerQuartic_counterexample :
    ∃ (fLeft fRight : SymTwoForm ℤ) (g : SpecialLinearTwo ℤ),
      fLeft ≠ fRight ∧
      fLeft.discriminant = 1 ∧
      fRight.discriminant = 1 ∧
      (5 : ℤ) ∣ (symCongruenceAction g fLeft).botRight ∧
      (5 : ℤ) ∣ (symCongruenceAction g fRight).botRight ∧
      ¬ ((5 : ℤ) ∣ misprintedHeegnerQuartic fLeft fRight) ∧
      ((5 : ℤ) ∣ veroneseHeegnerQuartic fLeft fRight) := by
  refine ⟨⟨1, 0, 1⟩, ⟨2, 1, 1⟩, ⟨1, 1, 1, 2, by decide⟩, ?_⟩
  decide

/-- Whenever `q ∣ veroneseHeegnerQuartic fLeft fRight`, the written form `u₂² - 2 u₁ u₃` is
divisible by `q` if and only if `q ∣ 2 u₁ u₃` (hence fails generically for every odd prime
`q ∤ u₁ u₃`). -/
theorem misprintedHeegnerQuartic_dvd_iff_two_mul_ends_dvd
    {q : ℤ} {fLeft fRight : SymTwoForm ℤ}
    (hver : q ∣ veroneseHeegnerQuartic fLeft fRight) :
    q ∣ misprintedHeegnerQuartic fLeft fRight ↔
      q ∣ (2 * symCrossFirst fLeft fRight * symCrossLast fLeft fRight) := by
  have hdiff :
      misprintedHeegnerQuartic fLeft fRight - veroneseHeegnerQuartic fLeft fRight =
        2 * symCrossFirst fLeft fRight * symCrossLast fLeft fRight := by
    unfold misprintedHeegnerQuartic veroneseHeegnerQuartic
    ring
  constructor
  · intro hmis
    rw [← hdiff]
    exact dvd_sub hmis hver
  · intro htwo
    have heq :
        misprintedHeegnerQuartic fLeft fRight =
          veroneseHeegnerQuartic fLeft fRight +
            2 * symCrossFirst fLeft fRight * symCrossLast fLeft fRight := by
      linarith
    rw [heq]
    exact dvd_add hver htwo

/-- Cubic `c³` resultant identity eliminating `d` from `(binaryQuadEval fLeft c d,
binaryQuadEval fRight c d)` over any commutative ring. -/
theorem cCube_mul_veroneseHeegnerQuartic_eq {R : Type*} [CommRing R]
    (fLeft fRight : SymTwoForm R) (cVal dVal : R) :
    cVal ^ 3 * veroneseHeegnerQuartic fLeft fRight =
      (-(fRight.botRight * (cVal * symCrossMid fLeft fRight + 2 * dVal * symCrossFirst fLeft fRight)) -
          4 * cVal * symCrossFirst fLeft fRight * fRight.offDiag) *
        binaryQuadEval fLeft cVal dVal +
      (fLeft.botRight * (cVal * symCrossMid fLeft fRight + 2 * dVal * symCrossFirst fLeft fRight) +
          4 * cVal * symCrossFirst fLeft fRight * fLeft.offDiag) *
        binaryQuadEval fRight cVal dVal := by
  unfold veroneseHeegnerQuartic binaryQuadEval symCrossFirst symCrossMid symCrossLast
  ring

/-- Cubic `d³` resultant identity eliminating `c` from `(binaryQuadEval fLeft c d,
binaryQuadEval fRight c d)` over any commutative ring. -/
theorem dCube_mul_veroneseHeegnerQuartic_eq {R : Type*} [CommRing R]
    (fLeft fRight : SymTwoForm R) (cVal dVal : R) :
    dVal ^ 3 * veroneseHeegnerQuartic fLeft fRight =
      (fRight.topLeft * (dVal * symCrossMid fLeft fRight + 2 * cVal * symCrossLast fLeft fRight) +
          4 * dVal * symCrossLast fLeft fRight * fRight.offDiag) *
        binaryQuadEval fLeft cVal dVal +
      (-(fLeft.topLeft * (dVal * symCrossMid fLeft fRight + 2 * cVal * symCrossLast fLeft fRight)) -
          4 * dVal * symCrossLast fLeft fRight * fLeft.offDiag) *
        binaryQuadEval fRight cVal dVal := by
  unfold veroneseHeegnerQuartic binaryQuadEval symCrossFirst symCrossMid symCrossLast
  ring

/-- **Universal `SL₂` Bezout Resultant Identity for the Repaired Veronese Quartic**:
Over *any* commutative ring `R` and for *any* `a, b, c, d ∈ R`, `(a d - b c)⁵ * (u₂² - 4 u₁ u₃)`
lies explicitly in the ideal generated by `binaryQuadEval fLeft c d` and
`binaryQuadEval fRight c d`. -/
theorem detPowFive_mul_veroneseHeegnerQuartic_mem_ideal {R : Type*} [CommRing R]
    (fLeft fRight : SymTwoForm R) (aVal bVal cVal dVal : R) :
    ∃ coeffLeft coeffRight : R,
      (aVal * dVal - bVal * cVal) ^ 5 * veroneseHeegnerQuartic fLeft fRight =
        coeffLeft * binaryQuadEval fLeft cVal dVal +
          coeffRight * binaryQuadEval fRight cVal dVal := by
  have hbinom :
      (aVal * dVal - bVal * cVal) ^ 5 =
        (aVal ^ 5 * dVal ^ 2 - 5 * aVal ^ 4 * bVal * cVal * dVal +
            10 * aVal ^ 3 * bVal ^ 2 * cVal ^ 2) * dVal ^ 3 +
          (-10 * aVal ^ 2 * bVal ^ 3 * dVal ^ 2 + 5 * aVal * bVal ^ 4 * cVal * dVal -
            bVal ^ 5 * cVal ^ 2) * cVal ^ 3 := by
    ring
  let pD : R :=
    aVal ^ 5 * dVal ^ 2 - 5 * aVal ^ 4 * bVal * cVal * dVal +
      10 * aVal ^ 3 * bVal ^ 2 * cVal ^ 2
  let pC : R :=
    -10 * aVal ^ 2 * bVal ^ 3 * dVal ^ 2 + 5 * aVal * bVal ^ 4 * cVal * dVal -
      bVal ^ 5 * cVal ^ 2
  let cL_C : R :=
    -(fRight.botRight * (cVal * symCrossMid fLeft fRight + 2 * dVal * symCrossFirst fLeft fRight)) -
      4 * cVal * symCrossFirst fLeft fRight * fRight.offDiag
  let cR_C : R :=
    fLeft.botRight * (cVal * symCrossMid fLeft fRight + 2 * dVal * symCrossFirst fLeft fRight) +
      4 * cVal * symCrossFirst fLeft fRight * fLeft.offDiag
  let cL_D : R :=
    fRight.topLeft * (dVal * symCrossMid fLeft fRight + 2 * cVal * symCrossLast fLeft fRight) +
      4 * dVal * symCrossLast fLeft fRight * fRight.offDiag
  let cR_D : R :=
    -(fLeft.topLeft * (dVal * symCrossMid fLeft fRight + 2 * cVal * symCrossLast fLeft fRight)) -
      4 * dVal * symCrossLast fLeft fRight * fLeft.offDiag
  refine ⟨pD * cL_D + pC * cL_C, pD * cR_D + pC * cR_C, ?_⟩
  have hC := cCube_mul_veroneseHeegnerQuartic_eq fLeft fRight cVal dVal
  have hD := dCube_mul_veroneseHeegnerQuartic_eq fLeft fRight cVal dVal
  calc
    (aVal * dVal - bVal * cVal) ^ 5 * veroneseHeegnerQuartic fLeft fRight
        = pD * (dVal ^ 3 * veroneseHeegnerQuartic fLeft fRight) +
            pC * (cVal ^ 3 * veroneseHeegnerQuartic fLeft fRight) := by
          dsimp only [pD, pC]
          rw [hbinom]
          ring
    _ = pD * (cL_D * binaryQuadEval fLeft cVal dVal + cR_D * binaryQuadEval fRight cVal dVal) +
          pC * (cL_C * binaryQuadEval fLeft cVal dVal + cR_C * binaryQuadEval fRight cVal dVal) := by
          rw [hD, hC]
    _ = (pD * cL_D + pC * cL_C) * binaryQuadEval fLeft cVal dVal +
          (pD * cR_D + pC * cR_C) * binaryQuadEval fRight cVal dVal := by
          ring

/-- **Unconditional Repaired Off-Diagonal Congruence Theorem** (repairing Proposition 4.1 of
`arXiv:2505.00493v2`):
For *every* commutative ring `R`, *every* modulus `q ∈ R` (without any squarefreeness or
coprimality hypothesis!), *every* `g ∈ SL₂(R)`, and *every* pair `fLeft, fRight : SymTwoForm R`,
if `q ∣ (g ⋄ fLeft).botRight` and `q ∣ (g ⋄ fRight).botRight`, then
`q ∣ veroneseHeegnerQuartic fLeft fRight`. -/
theorem dvd_veroneseHeegnerQuartic_of_common_slTwo_coset {R : Type*} [CommRing R]
    {q : R} (g : SpecialLinearTwo R) (fLeft fRight : SymTwoForm R)
    (hL : q ∣ (symCongruenceAction g fLeft).botRight)
    (hR : q ∣ (symCongruenceAction g fRight).botRight) :
    q ∣ veroneseHeegnerQuartic fLeft fRight := by
  obtain ⟨coeffLeft, coeffRight, hid⟩ :=
    detPowFive_mul_veroneseHeegnerQuartic_mem_ideal fLeft fRight
      g.topLeft g.topRight g.botLeft g.botRight
  rw [g.det_eq_one, one_pow, one_mul] at hid
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_right hL coeffLeft) (dvd_mul_of_dvd_right hR coeffRight)

/-- **Universal Hyperbolic Bilinear-Trace Factorization of `u₂² - 4 u₁ u₃`**:
Over any commutative ring `R`,
`u₂² - 4 u₁ u₃ = (𝔞₁ 𝔠₂ + 𝔠₁ 𝔞₂ - 2 𝔟₁ 𝔟₂)² - 4 (𝔞₁ 𝔠₁ - 𝔟₁²)(𝔞₂ 𝔠₂ - 𝔟₂²)`. -/
theorem veroneseHeegnerQuartic_eq_trace_sq_sub_four_discriminants {R : Type*} [CommRing R]
    (fLeft fRight : SymTwoForm R) :
    veroneseHeegnerQuartic fLeft fRight =
      (fLeft.topLeft * fRight.botRight + fLeft.botRight * fRight.topLeft -
        2 * fLeft.offDiag * fRight.offDiag) ^ 2 -
        4 * fLeft.discriminant * fRight.discriminant := by
  unfold veroneseHeegnerQuartic symCrossFirst symCrossMid symCrossLast SymTwoForm.discriminant
  ring

/-- Exact sum-of-squares hyperbolic distance numerator identity for equal-discriminant forms
`fLeft.discriminant = h = fRight.discriminant`:
`𝔠₁ 𝔠₂ (𝔞₁ 𝔠₂ + 𝔠₁ 𝔞₂ - 2 𝔟₁ 𝔟₂ - 2 h) = (𝔟₁ 𝔠₂ - 𝔠₁ 𝔟₂)² + h (𝔠₁ - 𝔠₂)²`. -/
theorem hyperbolicPointPair_numerator_identity {R : Type*} [CommRing R]
    {h : R} {fLeft fRight : SymTwoForm R}
    (hdiscL : fLeft.discriminant = h) (hdiscR : fRight.discriminant = h) :
    fLeft.botRight * fRight.botRight *
        (fLeft.topLeft * fRight.botRight + fLeft.botRight * fRight.topLeft -
          2 * fLeft.offDiag * fRight.offDiag - 2 * h) =
      (fLeft.offDiag * fRight.botRight - fLeft.botRight * fRight.offDiag) ^ 2 +
        h * (fLeft.botRight - fRight.botRight) ^ 2 := by
  unfold SymTwoForm.discriminant at hdiscL hdiscR
  linear_combination
    fRight.botRight ^ 2 * hdiscL + fLeft.botRight ^ 2 * hdiscR

/-- **Sharp Off-Diagonal Positivity and Zero Characterization of the Repaired Veronese Invariant**:
For any positive discriminant `h > 0` and any `fLeft, fRight : SymTwoForm ℤ` with
`fLeft.discriminant = h`, `fRight.discriminant = h`, `0 < fLeft.botRight`, and
`0 < fRight.botRight`:
1. `veroneseHeegnerQuartic fLeft fRight = 0 ↔ fLeft = fRight`,
2. Whenever `fLeft ≠ fRight`, `4 * h + 1 ≤ veroneseHeegnerQuartic fLeft fRight` (strictly positive
   over `ℤ`, justifying the divisor bound on off-diagonal pairs), and
3. The lower bound `4 * h + 1` is sharp for every `h > 0`, attained by `(h, 0, 1)` and
   `(h + 1, 1, 1)`. -/
theorem veroneseHeegnerQuartic_zero_iff_and_sharp_offDiag_lower_bound
    {h : ℤ} (hh : 0 < h) :
    (∀ fLeft fRight : SymTwoForm ℤ,
      fLeft.discriminant = h →
      fRight.discriminant = h →
      0 < fLeft.botRight →
      0 < fRight.botRight →
      (veroneseHeegnerQuartic fLeft fRight = 0 ↔ fLeft = fRight) ∧
        (fLeft ≠ fRight → 4 * h + 1 ≤ veroneseHeegnerQuartic fLeft fRight)) ∧
    (∃ fLeft fRight : SymTwoForm ℤ,
      fLeft ≠ fRight ∧
      fLeft.discriminant = h ∧
      fRight.discriminant = h ∧
      0 < fLeft.botRight ∧
      0 < fRight.botRight ∧
      veroneseHeegnerQuartic fLeft fRight = 4 * h + 1) := by
  refine ⟨?_, ?_⟩
  · intro fLeft fRight hdiscL hdiscR hcL hcR
    let traceVal : ℤ :=
      fLeft.topLeft * fRight.botRight + fLeft.botRight * fRight.topLeft -
        2 * fLeft.offDiag * fRight.offDiag
    have hnum := hyperbolicPointPair_numerator_identity hdiscL hdiscR
    change fLeft.botRight * fRight.botRight * (traceVal - 2 * h) =
      (fLeft.offDiag * fRight.botRight - fLeft.botRight * fRight.offDiag) ^ 2 +
        h * (fLeft.botRight - fRight.botRight) ^ 2 at hnum
    have hfac : veroneseHeegnerQuartic fLeft fRight = (traceVal - 2 * h) * (traceVal + 2 * h) := by
      have h1 := veroneseHeegnerQuartic_eq_trace_sq_sub_four_discriminants fLeft fRight
      change veroneseHeegnerQuartic fLeft fRight =
        traceVal ^ 2 - 4 * fLeft.discriminant * fRight.discriminant at h1
      rw [h1, hdiscL, hdiscR]
      ring
    have hrhs_nn :
        0 ≤ (fLeft.offDiag * fRight.botRight - fLeft.botRight * fRight.offDiag) ^ 2 +
          h * (fLeft.botRight - fRight.botRight) ^ 2 := by
      have hsq1 : 0 ≤ (fLeft.offDiag * fRight.botRight - fLeft.botRight * fRight.offDiag) ^ 2 :=
        sq_nonneg _
      have hsq2 : 0 ≤ (fLeft.botRight - fRight.botRight) ^ 2 := sq_nonneg _
      nlinarith
    have hc_prod_pos : 0 < fLeft.botRight * fRight.botRight := mul_pos hcL hcR
    have htrace_ge : 2 * h ≤ traceVal := by
      by_contra hlt
      have hneg : traceVal - 2 * h < 0 := by linarith
      have : fLeft.botRight * fRight.botRight * (traceVal - 2 * h) < 0 :=
        mul_neg_of_pos_of_neg hc_prod_pos hneg
      linarith
    have heq_of_trace_eq : traceVal = 2 * h → fLeft = fRight := by
      intro ht
      rw [ht, sub_self, mul_zero] at hnum
      have hsq1_nn : 0 ≤ (fLeft.offDiag * fRight.botRight - fLeft.botRight * fRight.offDiag) ^ 2 :=
        sq_nonneg _
      have hsq2_nn : 0 ≤ (fLeft.botRight - fRight.botRight) ^ 2 := sq_nonneg _
      have hc_diff_sq : (fLeft.botRight - fRight.botRight) ^ 2 = 0 := by nlinarith
      have hc_eq : fLeft.botRight = fRight.botRight := by
        have := sq_eq_zero_iff.mp hc_diff_sq
        linarith
      have hb_cross_sq :
          (fLeft.offDiag * fRight.botRight - fLeft.botRight * fRight.offDiag) ^ 2 = 0 := by
        nlinarith
      have hb_cross : fLeft.offDiag * fRight.botRight - fLeft.botRight * fRight.offDiag = 0 :=
        sq_eq_zero_iff.mp hb_cross_sq
      rw [← hc_eq] at hb_cross
      have hb_eq : fLeft.offDiag = fRight.offDiag := by
        have : fLeft.botRight * (fLeft.offDiag - fRight.offDiag) = 0 := by linarith
        have hsub0 := (mul_eq_zero.mp this).resolve_left (ne_of_gt hcL)
        linarith
      have ha_eq : fLeft.topLeft = fRight.topLeft := by
        unfold SymTwoForm.discriminant at hdiscL hdiscR
        rw [← hc_eq, ← hb_eq] at hdiscR
        have : fLeft.botRight * (fLeft.topLeft - fRight.topLeft) = 0 := by linarith
        have hsub0 := (mul_eq_zero.mp this).resolve_left (ne_of_gt hcL)
        linarith
      ext
      · exact ha_eq
      · exact hb_eq
      · exact hc_eq
    refine ⟨?_, ?_⟩
    · constructor
      · intro hv0
        rw [hfac] at hv0
        rcases mul_eq_zero.mp hv0 with h1 | h2
        · exact heq_of_trace_eq (by linarith)
        · linarith
      · rintro rfl
        rw [hfac]
        have hself : traceVal = 2 * h := by
          dsimp only [traceVal]
          unfold SymTwoForm.discriminant at hdiscL
          linarith
        rw [hself]
        ring
    · intro hne
      have hne_trace : traceVal ≠ 2 * h := fun ht => hne (heq_of_trace_eq ht)
      have hgt : 2 * h + 1 ≤ traceVal := by omega
      rw [hfac]
      have h1 : 1 ≤ traceVal - 2 * h := by linarith
      have h2 : 4 * h + 1 ≤ traceVal + 2 * h := by linarith
      nlinarith
  · refine ⟨⟨h, 0, 1⟩, ⟨h + 1, 1, 1⟩, ?_, ?_, ?_, by norm_num, by norm_num, ?_⟩
    · intro heq
      have := congr_arg SymTwoForm.offDiag heq
      norm_num at this
    · unfold SymTwoForm.discriminant; ring
    · unfold SymTwoForm.discriminant; ring
    · unfold veroneseHeegnerQuartic symCrossFirst symCrossMid symCrossLast
      ring

end TruthMines.LandauFourthProblem
