import TruthMines.HeilbronnLanglandsAndStepanovWronskian.BinaryIcosahedralHeilbronnLanglands

/-!
# Unconditional `SL(2, 5)` Artin Zero-Multiplicity Ceilings, Subfield Blindness, and Zero-Simplicity

Building directly on `BinaryIcosahedralHeilbronnLanglands`, this module establishes three
unconditional representation-theoretic and analytic-number-theoretic theorems for binary
icosahedral (`SL(2, 𝔽₅)`, order `120`) Artin `L`-functions without assuming Artin's holomorphy
conjecture:

1. **Sharp Unconditional Zero-Multiplicity Multipliers Across All 9 Irreps (`8/9` Full-Degree Theorem)**:
   - On the classical Brauer/Hecke monomial dual cone `Mon(SL(2, 5))^∨`, the exact tuple of maximum
     integer multipliers `k_i` satisfying `k_i · ord_{s₀} L(s, η_i) ≤ ord_{s₀} ζ_E(s)` is
     `[1, 3, 3, 4, 5, 2, 2, 2, 2]` (failing to reach full degree `d_i` on both `η_{4f}` of degree `4`
     and `η_{6f}` of degree `6`).
   - Adjoining the solvable `GL(2)` Langlands–Tunnell induced character
     `Ind_{SL(2,3)}^{SL(2,5)}(ψ₂) = η_{2a} + η_{2b} + η_{6f}` upgrades the sharp multiplier tuple on
     `HL(SL(2, 5))^∨` to `[1, 3, 3, 4, 5, 2, 2, 4, 2]`: **8 out of all 9 irreducible representations
     of `SL(2, 5)` achieve their full degree `d_i · ord_{s₀} L(s, η_i) ≤ ord_{s₀} ζ_E(s)`
     unconditionally** (strictly upgrading `η_{4f}` from `2` to `4` via
     `Reg_odd - 4 e_{4f} = 4 G₃ + 2 G₁₃`), with `θ_{HL} = η_{6f} - η_{4f}` certifying sharpness at
     `k₈ = 2` on `η_{6f}`.
   - **Cofactor Non-Vanishing & Saturation Rigidity**: At full-degree odd-zeta saturation
     `2 · n₅ = oddZetaOrd n` (respectively `2 · n₆ = oddZetaOrd n`), all three complementary
     faithful `SL(2, 5)` multiplicities vanish identically (`n₆ = n₇ = n₈ = 0`); at
     `4 · n₇ = oddZetaOrd n` in `HL(SL(2, 5))^∨`, `n₈ = 0`, `n₅ + n₆ = 0`, and `-n₇ ≤ n₅ ≤ n₇`.

2. **Quantifier-Complete Dedekind Subfield Blindness on `SL(2, 5)`**:
   For **every** non-trivial subgroup `H : Subgroup SL2F5` (`H ≠ ⊥`), both faithful 2-dimensional
   icosahedral characters satisfy
   `(∑ h : H, sl2f5Irrep 5 h.1 = 0) ∧ (∑ h : H, sl2f5Irrep 6 h.1 = 0)`.
   Hence every intermediate Dedekind zeta function `ζ_{E^H}(s)` (`H ≠ ⊥`) has Frobenius multiplicity
   `0` on `L(s, η_{2a})` and `L(s, η_{2b})`, proving that intermediate subfield Dedekind zeta
   ratios alone are completely blind to faithful 2D icosahedral `L`-functions and explaining why
   nontrivial `GL(1)` Hecke + solvable `GL(2)` character induction is structurally indispensable.

3. **Unconditional Zero-Simplicity Reduction Without Assuming Artin's Conjecture**:
   - Exact half-integral identities express all `9` irreducible `SL(2, 5)` multiplicities `n_i` in
     terms of `9` `GL(1)` Hecke/Dedekind generators (`G₀, G₁, G₂, G₃, G₄, G₈, G₉, G₁₀, G₁₁`) plus the
     single solvable `GL(2)` Langlands–Tunnell generator `G₁₃ = Ind_{SL(2,3)}^{SL(2,5)}(ψ₂)`.
   - Across `HL(SL(2, 5))^∨`, `7` of the `9` irreps (`0, 3, 4, 5, 6, 7, 8`) admit a **single**
     primitive `GL(1)` Hecke dominator `n_i ≤ ⟨n, G_k⟩`, while `η_{3a}` and `η_{3b}` provably admit
     **no** single-generator dominator on `HL(SL(2, 5))^∨` yet satisfy the minimal two-generator
     bounds `2 n₁ ≤ ⟨n, G₄⟩ + ⟨n, G₁₁⟩` and `2 n₂ ≤ ⟨n, G₄⟩ + ⟨n, G₁₀⟩`.
   - Under simple zeros (`0 ≤ ⟨n, G_k⟩ ≤ 1`) of the multiplicity-free generators (`k ∈ {0..11, 13}`),
     **all 9 irreducible `SL(2, 5)` Artin `L`-functions satisfy `n_i ≤ 1`** without assuming Artin's
     conjecture; all `5` `A₅`-quotient irreps and `η_{6f}` satisfy `0 ≤ n_i ≤ 1`; and the faithful
     block `(n₅, n₆, n₇, n₈)` is classified into exactly `8` states (`5` holomorphic simple-zero
     states plus `3` pole-cancellation states requiring `n₈ = ⟨n, G₃⟩ = 1`), eliminating `6` spurious
     monomial states (including simultaneous 2D zeros `(1, 1, 0, 0)` and simultaneous 2D poles
     `(-1, -1, 0, 1)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096

namespace TruthMines.HeilbronnLanglandsAndStepanovWronskian

open scoped BigOperators

/-! ## 1. Sharp Unconditional Zero-Multiplicity Ceilings (`8/9` Full-Degree Theorem & Saturation) -/

/-- Standard basis vector `e_i : Fin 9 → ℤ` representing a single irreducible character `η_i`. -/
def unitIrrepVec (i : Fin 9) (j : Fin 9) : ℤ :=
  if j = i then 1 else 0

theorem unitIrrepVec_inHLDualCone (i : Fin 9) : InHLDualCone (unitIrrepVec i) := by
  fin_cases i <;> exact inHLDualCone_of_check rfl

theorem unitIrrepVec_virtDeg (i : Fin 9) :
    virtDeg (unitIrrepVec i) = (sl2f5IrrepDeg i : ℤ) := by
  fin_cases i <;> rfl

/-- Exact sharp unconditional zero-multiplicity multipliers `[1, 3, 3, 4, 5, 2, 2, 2, 2]`
on the classical monomial dual cone `Mon(SL(2, 5))^∨`. -/
def monSharpMult (i : Fin 9) : ℤ :=
  match i.1 with
  | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 4 | 4 => 5
  | 5 => 2 | 6 => 2 | 7 => 2 | _ => 2

/-- Exact sharp unconditional zero-multiplicity multipliers `[1, 3, 3, 4, 5, 2, 2, 4, 2]`
on the Heilbronn–Langlands dual cone `HL(SL(2, 5))^∨` (upgrading `η_{4f}` at index `7` from `2` to `4`). -/
def hlSharpMult (i : Fin 9) : ℤ :=
  match i.1 with
  | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 4 | 4 => 5
  | 5 => 2 | 6 => 2 | 7 => 4 | _ => 2

/-- **Exact Subfield-Separated Farkas Identities for Unfaithful (`A₅`-Quotient) Irreps**:
Inside `evenZetaOrd n = ord_{s₀} ζ_{E^Z}(s)`, every `n : Fin 9 → ℤ` satisfies explicit nonnegative
combinations of `G₀, G₁, G₂, G₄, G₇, G₁₀, G₁₁`. -/
theorem even_block_farkas_identities (n : Fin 9 → ℤ) :
    evenZetaOrd n - 1 * n 0 =
      charPairing n (monHilbertGen 1) + charPairing n (monHilbertGen 4) +
      2 * charPairing n (monHilbertGen 10) + 2 * charPairing n (monHilbertGen 11) ∧
    evenZetaOrd n - 3 * n 1 =
      2 * charPairing n (monHilbertGen 1) + charPairing n (monHilbertGen 2) +
      3 * charPairing n (monHilbertGen 10) ∧
    evenZetaOrd n - 3 * n 2 =
      2 * charPairing n (monHilbertGen 1) + charPairing n (monHilbertGen 2) +
      3 * charPairing n (monHilbertGen 11) ∧
    evenZetaOrd n - 4 * n 3 =
      charPairing n (monHilbertGen 0) + 5 * charPairing n (monHilbertGen 1) +
      3 * charPairing n (monHilbertGen 4) ∧
    evenZetaOrd n - 5 * n 4 =
      charPairing n (monHilbertGen 2) + 3 * charPairing n (monHilbertGen 7) := by
  have e0 : charPairing n (monHilbertGen 0) = n 0 := by
    unfold charPairing; change n 0 * 1 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e1 : charPairing n (monHilbertGen 1) = n 4 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e2 : charPairing n (monHilbertGen 2) = n 0 + n 3 := by
    unfold charPairing; change n 0 * 1 + n 1 * 0 + n 2 * 0 + n 3 * 1 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e4 : charPairing n (monHilbertGen 4) = n 1 + n 2 := by
    unfold charPairing; change n 0 * 0 + n 1 * 1 + n 2 * 1 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e7 : charPairing n (monHilbertGen 7) = n 1 + n 2 + n 3 := by
    unfold charPairing; change n 0 * 0 + n 1 * 1 + n 2 * 1 + n 3 * 1 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e10 : charPairing n (monHilbertGen 10) = n 2 + n 3 + n 4 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 1 + n 3 * 1 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e11 : charPairing n (monHilbertGen 11) = n 1 + n 3 + n 4 := by
    unfold charPairing; change n 0 * 0 + n 1 * 1 + n 2 * 0 + n 3 * 1 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  rw [e0, e1, e2, e4, e7, e10, e11]
  unfold evenZetaOrd
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **Exact Subfield-Separated Farkas Identities for Faithful (`SL(2, 5)`) Irreps**:
Inside `oddZetaOrd n = ord_{s₀}(ζ_E / ζ_{E^Z})(s)`, `η_{2a}, η_{2b}, η_{6f}` have monomial ceiling
`2`, while `η_{4f}` (`n 7`) upgrades from `2` in `Mon` (`2 G₃ + 2 G₁₂`) to full degree `4` in `HL`
(`4 G₃ + 2 G₁₃`). -/
theorem odd_block_farkas_identities (n : Fin 9 → ℤ) :
    oddZetaOrd n - 2 * n 5 =
      2 * charPairing n (monHilbertGen 3) + 2 * charPairing n (monHilbertGen 6) +
      2 * charPairing n (monHilbertGen 8) ∧
    oddZetaOrd n - 2 * n 6 =
      2 * charPairing n (monHilbertGen 3) + 2 * charPairing n (monHilbertGen 6) +
      2 * charPairing n (monHilbertGen 9) ∧
    oddZetaOrd n - 2 * n 7 =
      2 * charPairing n (monHilbertGen 3) + 2 * charPairing n (monHilbertGen 12) ∧
    oddZetaOrd n - 4 * n 7 =
      4 * charPairing n (monHilbertGen 3) + 2 * charPairing n hlExtraGenerator ∧
    oddZetaOrd n - 2 * n 8 =
      2 * charPairing n (monHilbertGen 8) + 2 * charPairing n (monHilbertGen 9) := by
  have e3 : charPairing n (monHilbertGen 3) = n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 1 = _; ring
  have e6 : charPairing n (monHilbertGen 6) = n 7 + n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 1 + n 8 * 1 = _; ring
  have e8 : charPairing n (monHilbertGen 8) = n 6 + n 7 + n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 1 + n 7 * 1 + n 8 * 1 = _; ring
  have e9 : charPairing n (monHilbertGen 9) = n 5 + n 7 + n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 1 + n 6 * 0 + n 7 * 1 + n 8 * 1 = _; ring
  have e12 : charPairing n (monHilbertGen 12) = n 5 + n 6 + n 7 + 2 * n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 1 + n 6 * 1 + n 7 * 1 + n 8 * 2 = _; ring
  have e13 : charPairing n hlExtraGenerator = n 5 + n 6 + n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 1 + n 6 * 1 + n 7 * 0 + n 8 * 1 = _; ring
  rw [e3, e6, e8, e9, e12, e13]
  unfold oddZetaOrd
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- **Subfield-Refined Unconditional Zero-Multiplicity Bounds on `HL(SL(2, 5))^∨`**:
All `5` unfaithful (`A₅`) irreps satisfy `d_i · n_i ≤ evenZetaOrd n`, while `η_{2a}, η_{2b}, η_{4f}`
satisfy full-degree bounds `2 n₅ ≤ oddZetaOrd n`, `2 n₆ ≤ oddZetaOrd n`, `4 n₇ ≤ oddZetaOrd n`,
and `η_{6f}` satisfies `2 n₈ ≤ oddZetaOrd n`. -/
theorem hl_subfield_refined_zero_multiplicity_bounds {n : Fin 9 → ℤ} (h : InHLDualCone n) :
    1 * n 0 ≤ evenZetaOrd n ∧
    3 * n 1 ≤ evenZetaOrd n ∧
    3 * n 2 ≤ evenZetaOrd n ∧
    4 * n 3 ≤ evenZetaOrd n ∧
    5 * n 4 ≤ evenZetaOrd n ∧
    2 * n 5 ≤ oddZetaOrd n ∧
    2 * n 6 ≤ oddZetaOrd n ∧
    4 * n 7 ≤ oddZetaOrd n ∧
    2 * n 8 ≤ oddZetaOrd n := by
  have hm := h.1
  have hhl := h.2
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
  have h4 := hm 4; have h6 := hm 6; have h7 := hm 7; have h8 := hm 8
  have h9 := hm 9; have h10 := hm 10; have h11 := hm 11
  rcases even_block_farkas_identities n with ⟨fe0, fe1, fe2, fe3, fe4⟩
  rcases odd_block_farkas_identities n with ⟨fo5, fo6, -, fo7hl, fo8⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-- **Exact and Sharp Monomial Zero-Multiplicity Ceiling Theorem (`[1, 3, 3, 4, 5, 2, 2, 2, 2]`)**:
For every `i : Fin 9`, `monSharpMult i * n i ≤ virtDeg n` holds for all `n ∈ Mon(SL(2, 5))^∨`, and
`monSharpMult i + 1` fails on `Mon(SL(2, 5))^∨` (witnessed by `unitIrrepVec i` for `i ≤ 6`,
`thetaFW2 = η_{4f} - η_{2a}` for `i = 7`, and `thetaHL = η_{6f} - η_{4f}` for `i = 8`). -/
theorem mon_sharp_zero_multiplicity_theorem (i : Fin 9) :
    (∀ n : Fin 9 → ℤ, InMonDualCone n → monSharpMult i * n i ≤ virtDeg n) ∧
    (∃ n : Fin 9 → ℤ, InMonDualCone n ∧ (monSharpMult i + 1) * n i > virtDeg n) := by
  constructor
  · intro n hm
    have h0 := hm 0; have h1 := hm 1; have h2 := hm 2; have h3 := hm 3
    have h4 := hm 4; have h6 := hm 6; have h7 := hm 7; have h8 := hm 8
    have h9 := hm 9; have h10 := hm 10; have h11 := hm 11; have h12 := hm 12
    rcases even_block_farkas_identities n with ⟨fe0, fe1, fe2, fe3, fe4⟩
    rcases odd_block_farkas_identities n with ⟨fo5, fo6, fo7mon, -, fo8⟩
    rcases evenZetaOrd_nonneg_of_inMonDualCone hm with ⟨hev, hodd, -⟩
    have hv := virtDeg_eq_even_add_odd n
    fin_cases i
    · change 1 * n 0 ≤ virtDeg n; linarith
    · change 3 * n 1 ≤ virtDeg n; linarith
    · change 3 * n 2 ≤ virtDeg n; linarith
    · change 4 * n 3 ≤ virtDeg n; linarith
    · change 5 * n 4 ≤ virtDeg n; linarith
    · change 2 * n 5 ≤ virtDeg n; linarith
    · change 2 * n 6 ≤ virtDeg n; linarith
    · change 2 * n 7 ≤ virtDeg n; linarith
    · change 2 * n 8 ≤ virtDeg n; linarith
  · fin_cases i
    · exact ⟨unitIrrepVec 0, (unitIrrepVec_inHLDualCone 0).1, by decide⟩
    · exact ⟨unitIrrepVec 1, (unitIrrepVec_inHLDualCone 1).1, by decide⟩
    · exact ⟨unitIrrepVec 2, (unitIrrepVec_inHLDualCone 2).1, by decide⟩
    · exact ⟨unitIrrepVec 3, (unitIrrepVec_inHLDualCone 3).1, by decide⟩
    · exact ⟨unitIrrepVec 4, (unitIrrepVec_inHLDualCone 4).1, by decide⟩
    · exact ⟨unitIrrepVec 5, (unitIrrepVec_inHLDualCone 5).1, by decide⟩
    · exact ⟨unitIrrepVec 6, (unitIrrepVec_inHLDualCone 6).1, by decide⟩
    · exact ⟨thetaFW2, inMonDualCone_of_check rfl, by decide⟩
    · exact ⟨thetaHL, inMonDualCone_of_check rfl, by decide⟩

/-- **Exact and Sharp Heilbronn–Langlands Zero-Multiplicity Theorem (`[1, 3, 3, 4, 5, 2, 2, 4, 2]`)**:
Adjoining `Ind_{SL(2,3)}^{SL(2,5)}(ψ₂)` upgrades `η_{4f}` (`i = 7`) from `2` to full degree `4`,
so **8 of the 9 irreducible representations of `SL(2, 5)` achieve full-degree unconditional
zero-multiplicity bounds `d_i · n_i ≤ virtDeg n`**, while `thetaHL` certifies sharpness `k₈ = 2`. -/
theorem hl_sharp_zero_multiplicity_theorem (i : Fin 9) :
    (∀ n : Fin 9 → ℤ, InHLDualCone n → hlSharpMult i * n i ≤ virtDeg n) ∧
    (∃ n : Fin 9 → ℤ, InHLDualCone n ∧ (hlSharpMult i + 1) * n i > virtDeg n) := by
  constructor
  · intro n h
    rcases hl_subfield_refined_zero_multiplicity_bounds h with
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
    rcases evenZetaOrd_nonneg_of_inMonDualCone h.1 with ⟨hev, hodd, -⟩
    have hv := virtDeg_eq_even_add_odd n
    fin_cases i
    · change 1 * n 0 ≤ virtDeg n; linarith
    · change 3 * n 1 ≤ virtDeg n; linarith
    · change 3 * n 2 ≤ virtDeg n; linarith
    · change 4 * n 3 ≤ virtDeg n; linarith
    · change 5 * n 4 ≤ virtDeg n; linarith
    · change 2 * n 5 ≤ virtDeg n; linarith
    · change 2 * n 6 ≤ virtDeg n; linarith
    · change 4 * n 7 ≤ virtDeg n; linarith
    · change 2 * n 8 ≤ virtDeg n; linarith
  · fin_cases i
    · exact ⟨unitIrrepVec 0, unitIrrepVec_inHLDualCone 0, by decide⟩
    · exact ⟨unitIrrepVec 1, unitIrrepVec_inHLDualCone 1, by decide⟩
    · exact ⟨unitIrrepVec 2, unitIrrepVec_inHLDualCone 2, by decide⟩
    · exact ⟨unitIrrepVec 3, unitIrrepVec_inHLDualCone 3, by decide⟩
    · exact ⟨unitIrrepVec 4, unitIrrepVec_inHLDualCone 4, by decide⟩
    · exact ⟨unitIrrepVec 5, unitIrrepVec_inHLDualCone 5, by decide⟩
    · exact ⟨unitIrrepVec 6, unitIrrepVec_inHLDualCone 6, by decide⟩
    · exact ⟨unitIrrepVec 7, unitIrrepVec_inHLDualCone 7, by decide⟩
    · exact ⟨thetaHL, inHLDualCone_of_check rfl, by decide⟩

/-- **8-of-9 Unconditional Full-Degree Artin Zero-Multiplicity Corollary**:
Every irreducible character `η_i` of `SL(2, 5)` except `η_{6f}` (`i = 8`) satisfies
`(sl2f5IrrepDeg i : ℤ) * n i ≤ virtDeg n` across the entire Heilbronn–Langlands dual cone
`HL(SL(2, 5))^∨` without assuming Artin's conjecture. -/
theorem hl_eight_of_nine_full_degree_unconditional (i : Fin 9) (hi : i ≠ 8)
    {n : Fin 9 → ℤ} (h : InHLDualCone n) :
    (sl2f5IrrepDeg i : ℤ) * n i ≤ virtDeg n := by
  have hmain := (hl_sharp_zero_multiplicity_theorem i).1 n h
  have hdeg : (sl2f5IrrepDeg i : ℤ) = hlSharpMult i := by
    fin_cases i <;> first | rfl | exact False.elim (hi rfl)
  rwa [hdeg]

/-- **Cofactor Non-Vanishing & Rigidity at Full-Degree Saturation**:
1. Whenever `2 * n 5 = oddZetaOrd n` on `Mon(SL(2, 5))^∨` (or `HL(SL(2, 5))^∨`), all three
   complementary faithful `SL(2, 5)` cofactors have order `0` (`n 6 = 0 ∧ n 7 = 0 ∧ n 8 = 0`), and
   if `2 * n 5 = virtDeg n` then `evenZetaOrd n = 0` as well (symmetrically for `n 6`).
2. Whenever `4 * n 7 = oddZetaOrd n` on `HL(SL(2, 5))^∨`, `n 8 = 0`, `n 5 + n 6 = 0`, and
   `-n 7 ≤ n 5 ∧ n 5 ≤ n 7` (and if `4 * n 7 = virtDeg n` then `evenZetaOrd n = 0`). -/
theorem faithful_saturation_cofactor_rigidity {n : Fin 9 → ℤ} (h : InHLDualCone n) :
    (2 * n 5 = oddZetaOrd n → n 6 = 0 ∧ n 7 = 0 ∧ n 8 = 0) ∧
    (2 * n 6 = oddZetaOrd n → n 5 = 0 ∧ n 7 = 0 ∧ n 8 = 0) ∧
    (4 * n 7 = oddZetaOrd n → n 8 = 0 ∧ n 5 + n 6 = 0 ∧ -n 7 ≤ n 5 ∧ n 5 ≤ n 7) ∧
    (4 * n 7 = virtDeg n → evenZetaOrd n = 0 ∧ n 8 = 0 ∧ n 5 + n 6 = 0) := by
  rcases mon_cone_ineqs h.1 with
    ⟨-, -, -, h8, -, -, h78, -, h678, h578, -, -, -⟩
  have hhl := hl_extra_ineq h
  have hev := (evenZetaOrd_nonneg_of_inMonDualCone h.1).1
  have hv := virtDeg_eq_even_add_odd n
  unfold oddZetaOrd at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq; omega
  · intro heq; omega
  · intro heq; omega
  · intro heq; omega

/-! ## 2. Quantifier-Complete Dedekind Subfield Blindness Across All Non-Trivial Subgroups -/

private def powSL2 : SL2F5 → ℕ → SL2F5
  | _, 0 => 1
  | g, k + 1 => g * powSL2 g k

private lemma powSL2_mem_subgroup {H : Subgroup SL2F5} {g : SL2F5} (hg : g ∈ H) :
    ∀ k : ℕ, powSL2 g k ∈ H
  | 0 => H.one_mem
  | k + 1 => H.mul_mem hg (powSL2_mem_subgroup hg k)

private def eqSL2Bool (x y : SL2F5) : Bool :=
  (x.a.val == y.a.val) && (x.b.val == y.b.val) && (x.c.val == y.c.val) && (x.d.val == y.d.val)

private lemma eq_of_eqSL2Bool {x y : SL2F5} (h : eqSL2Bool x y = true) : x = y := by
  simp only [eqSL2Bool, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
  ext
  · exact Fin.ext ha
  · exact Fin.ext hb
  · exact Fin.ext hc
  · exact Fin.ext hd

private def isZeroGoldenBool (z : GoldenInt) : Bool :=
  (z.a == 0) && (z.b == 0)

private lemma eq_zero_of_isZeroGoldenBool {z : GoldenInt} (h : isZeroGoldenBool z = true) :
    z = 0 := by
  simp only [isZeroGoldenBool, Bool.and_eq_true, beq_iff_eq] at h
  ext
  · exact h.1
  · exact h.2

private def repOrd3 : SL2F5 := ⟨0, 1, 4, 4, by decide⟩
private def repOrd5a : SL2F5 := SL2F5.genT
private def repOrd5b : SL2F5 := ⟨1, 2, 0, 1, by decide⟩

private def primePowerExp (g : SL2F5) : ℕ :=
  match (SL2F5.classOf g).1 with
  | 1 => 1
  | 2 => 1
  | 3 => 3
  | 4 => 2
  | 5 => 1
  | 6 => 1
  | _ => 5

private theorem nonid_primePower_conj_bool :
    (SL2F5.elemsList.all fun g =>
      let u := powSL2 g (primePowerExp g)
      eqSL2Bool g 1 ||
      eqSL2Bool u SL2F5.negOne ||
      SL2F5.elemsList.any (fun w => eqSL2Bool (w * repOrd3 * w⁻¹) u) ||
      SL2F5.elemsList.any (fun w => eqSL2Bool (w * repOrd5a * w⁻¹) u) ||
      SL2F5.elemsList.any (fun w => eqSL2Bool (w * repOrd5b * w⁻¹) u)) = true := rfl

private theorem repOrd2_coset_zero_bool :
    (SL2F5.elemsList.all fun y =>
      isZeroGoldenBool (sl2f5Irrep 5 y + sl2f5Irrep 5 (SL2F5.negOne * y)) &&
      isZeroGoldenBool (sl2f5Irrep 6 y + sl2f5Irrep 6 (SL2F5.negOne * y))) = true := rfl

private theorem repOrd3_coset_zero_bool :
    (SL2F5.elemsList.all fun y =>
      let y1 := repOrd3 * y
      let y2 := repOrd3 * y1
      isZeroGoldenBool (sl2f5Irrep 5 y + sl2f5Irrep 5 y1 + sl2f5Irrep 5 y2) &&
      isZeroGoldenBool (sl2f5Irrep 6 y + sl2f5Irrep 6 y1 + sl2f5Irrep 6 y2)) = true := rfl

private theorem repOrd5a_coset_zero_bool :
    (SL2F5.elemsList.all fun y =>
      let y1 := repOrd5a * y
      let y2 := repOrd5a * y1
      let y3 := repOrd5a * y2
      let y4 := repOrd5a * y3
      isZeroGoldenBool (sl2f5Irrep 5 y + sl2f5Irrep 5 y1 + sl2f5Irrep 5 y2 + sl2f5Irrep 5 y3 + sl2f5Irrep 5 y4) &&
      isZeroGoldenBool (sl2f5Irrep 6 y + sl2f5Irrep 6 y1 + sl2f5Irrep 6 y2 + sl2f5Irrep 6 y3 + sl2f5Irrep 6 y4)) = true := rfl

private theorem repOrd5b_coset_zero_bool :
    (SL2F5.elemsList.all fun y =>
      let y1 := repOrd5b * y
      let y2 := repOrd5b * y1
      let y3 := repOrd5b * y2
      let y4 := repOrd5b * y3
      isZeroGoldenBool (sl2f5Irrep 5 y + sl2f5Irrep 5 y1 + sl2f5Irrep 5 y2 + sl2f5Irrep 5 y3 + sl2f5Irrep 5 y4) &&
      isZeroGoldenBool (sl2f5Irrep 6 y + sl2f5Irrep 6 y1 + sl2f5Irrep 6 y2 + sl2f5Irrep 6 y3 + sl2f5Irrep 6 y4)) = true := rfl

private lemma irrep_conj_step (i : Fin 9) (w r x : SL2F5) :
    sl2f5Irrep i ((w * r * w⁻¹) * x) = sl2f5Irrep i (r * (w⁻¹ * x * w)) := by
  have hmul : (w * r * w⁻¹) * x = w * (r * (w⁻¹ * x * w)) * w⁻¹ := by
    simp [mul_assoc]
  rw [hmul, sl2f5Irrep_conj]

private lemma irrep_conj_iter (i : Fin 9) (w r x : SL2F5) :
    sl2f5Irrep i x = sl2f5Irrep i (w⁻¹ * x * w) ∧
    sl2f5Irrep i ((w * r * w⁻¹) * x) = sl2f5Irrep i (r * (w⁻¹ * x * w)) ∧
    sl2f5Irrep i ((w * r * w⁻¹) * ((w * r * w⁻¹) * x)) =
      sl2f5Irrep i (r * (r * (w⁻¹ * x * w))) ∧
    sl2f5Irrep i ((w * r * w⁻¹) * ((w * r * w⁻¹) * ((w * r * w⁻¹) * x))) =
      sl2f5Irrep i (r * (r * (r * (w⁻¹ * x * w)))) ∧
    sl2f5Irrep i ((w * r * w⁻¹) * ((w * r * w⁻¹) * ((w * r * w⁻¹) * ((w * r * w⁻¹) * x)))) =
      sl2f5Irrep i (r * (r * (r * (r * (w⁻¹ * x * w))))) := by
  have e0 : x = w * (w⁻¹ * x * w) * w⁻¹ := by simp [mul_assoc]
  have e2 : (w * r * w⁻¹) * ((w * r * w⁻¹) * x) =
      w * (r * (r * (w⁻¹ * x * w))) * w⁻¹ := by simp [mul_assoc]
  have e3 : (w * r * w⁻¹) * ((w * r * w⁻¹) * ((w * r * w⁻¹) * x)) =
      w * (r * (r * (r * (w⁻¹ * x * w)))) * w⁻¹ := by simp [mul_assoc]
  have e4 : (w * r * w⁻¹) * ((w * r * w⁻¹) * ((w * r * w⁻¹) * ((w * r * w⁻¹) * x))) =
      w * (r * (r * (r * (r * (w⁻¹ * x * w))))) * w⁻¹ := by simp [mul_assoc]
  refine ⟨?_, irrep_conj_step i w r x, ?_, ?_, ?_⟩
  · conv_lhs => rw [e0]
    exact sl2f5Irrep_conj i w (w⁻¹ * x * w)
  · rw [e2]; exact sl2f5Irrep_conj i w _
  · rw [e3]; exact sl2f5Irrep_conj i w _
  · rw [e4]; exact sl2f5Irrep_conj i w _

open Classical in
private lemma subgroup_sum_mulLeft {H : Subgroup SL2F5} (u : H) (f : SL2F5 → GoldenInt) :
    (∑ h : H, f (u.1 * h.1)) = ∑ h : H, f h.1 := by
  simpa using Equiv.sum_comp (Equiv.mulLeft u) (fun h : H => f h.1)

private lemma goldenInt_eq_zero_of_pos_nat_mul {p : ℕ} (hp : 0 < p) {z : GoldenInt}
    (hz : (p : GoldenInt) * z = 0) : z = 0 := by
  have ha : (p : ℤ) * z.a = 0 := by
    have h1 := congrArg GoldenInt.a hz
    simpa using h1
  have hb : (p : ℤ) * z.b = 0 := by
    have h2 := congrArg GoldenInt.b hz
    simpa using h2
  have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  ext
  · exact (mul_eq_zero.mp ha).resolve_left hpz
  · exact (mul_eq_zero.mp hb).resolve_left hpz

open Classical in
private lemma sum_eq_zero_of_ord3_conj {H : Subgroup SL2F5} {u w : SL2F5}
    (huH : u ∈ H) (hw : w * repOrd3 * w⁻¹ = u) (i : Fin 9)
    (hi : ∀ y : SL2F5,
      sl2f5Irrep i y + sl2f5Irrep i (repOrd3 * y) + sl2f5Irrep i (repOrd3 * (repOrd3 * y)) = 0) :
    (∑ h : H, sl2f5Irrep i h.1) = 0 := by
  let uSub : H := ⟨u, huH⟩
  apply goldenInt_eq_zero_of_pos_nat_mul (p := 3) (by decide)
  have s1 := subgroup_sum_mulLeft uSub (sl2f5Irrep i)
  have s2 : (∑ h : H, sl2f5Irrep i (u * (u * h.1))) = ∑ h : H, sl2f5Irrep i h.1 := by
    rw [subgroup_sum_mulLeft uSub (fun x => sl2f5Irrep i (u * x)), s1]
  have hpoint : ∀ x : SL2F5,
      sl2f5Irrep i x + sl2f5Irrep i (u * x) + sl2f5Irrep i (u * (u * x)) = 0 := by
    intro x
    rw [← hw]
    rcases irrep_conj_iter i w repOrd3 x with ⟨c0, c1, c2, -, -⟩
    rw [c0, c1, c2]
    exact hi (w⁻¹ * x * w)
  have h0 : (∑ h : H, (sl2f5Irrep i h.1 + sl2f5Irrep i (u * h.1) + sl2f5Irrep i (u * (u * h.1)))) = 0 :=
    Finset.sum_eq_zero (fun h _ => hpoint h.1)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, s1, s2] at h0
  calc
    (3 : GoldenInt) * (∑ h : H, sl2f5Irrep i h.1)
      = (∑ h : H, sl2f5Irrep i h.1) + (∑ h : H, sl2f5Irrep i h.1) + (∑ h : H, sl2f5Irrep i h.1) := by ring
    _ = 0 := h0

open Classical in
private lemma sum_eq_zero_of_ord5_conj {H : Subgroup SL2F5} {u w r : SL2F5}
    (huH : u ∈ H) (hw : w * r * w⁻¹ = u) (i : Fin 9)
    (hi : ∀ y : SL2F5,
      sl2f5Irrep i y + sl2f5Irrep i (r * y) + sl2f5Irrep i (r * (r * y)) +
        sl2f5Irrep i (r * (r * (r * y))) + sl2f5Irrep i (r * (r * (r * (r * y)))) = 0) :
    (∑ h : H, sl2f5Irrep i h.1) = 0 := by
  let uSub : H := ⟨u, huH⟩
  apply goldenInt_eq_zero_of_pos_nat_mul (p := 5) (by decide)
  have s1 := subgroup_sum_mulLeft uSub (sl2f5Irrep i)
  have s2 : (∑ h : H, sl2f5Irrep i (u * (u * h.1))) = ∑ h : H, sl2f5Irrep i h.1 := by
    rw [subgroup_sum_mulLeft uSub (fun x => sl2f5Irrep i (u * x)), s1]
  have s3 : (∑ h : H, sl2f5Irrep i (u * (u * (u * h.1)))) = ∑ h : H, sl2f5Irrep i h.1 := by
    rw [subgroup_sum_mulLeft uSub (fun x => sl2f5Irrep i (u * (u * x))), s2]
  have s4 : (∑ h : H, sl2f5Irrep i (u * (u * (u * (u * h.1))))) = ∑ h : H, sl2f5Irrep i h.1 := by
    rw [subgroup_sum_mulLeft uSub (fun x => sl2f5Irrep i (u * (u * (u * x)))), s3]
  have hpoint : ∀ x : SL2F5,
      sl2f5Irrep i x + sl2f5Irrep i (u * x) + sl2f5Irrep i (u * (u * x)) +
        sl2f5Irrep i (u * (u * (u * x))) + sl2f5Irrep i (u * (u * (u * (u * x)))) = 0 := by
    intro x
    rw [← hw]
    rcases irrep_conj_iter i w r x with ⟨c0, c1, c2, c3, c4⟩
    rw [c0, c1, c2, c3, c4]
    exact hi (w⁻¹ * x * w)
  have h0 : (∑ h : H,
      (sl2f5Irrep i h.1 + sl2f5Irrep i (u * h.1) + sl2f5Irrep i (u * (u * h.1)) +
       sl2f5Irrep i (u * (u * (u * h.1))) + sl2f5Irrep i (u * (u * (u * (u * h.1)))))) = 0 :=
    Finset.sum_eq_zero (fun h _ => hpoint h.1)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, s1, s2, s3, s4] at h0
  calc
    (5 : GoldenInt) * (∑ h : H, sl2f5Irrep i h.1)
      = (∑ h : H, sl2f5Irrep i h.1) + (∑ h : H, sl2f5Irrep i h.1) +
        (∑ h : H, sl2f5Irrep i h.1) + (∑ h : H, sl2f5Irrep i h.1) +
        (∑ h : H, sl2f5Irrep i h.1) := by ring
    _ = 0 := h0

open Classical in
/-- **Quantifier-Complete Dedekind Subfield Blindness on `SL(2, 5)`**:
For **every** non-trivial subgroup `H : Subgroup SL2F5` (`H ≠ ⊥`), the character sums of both
faithful 2-dimensional icosahedral representations `η_{2a}` (`i = 5`) and `η_{2b}` (`i = 6`)
over `H` vanish identically in `ℤ[φ]`:
`(∑ h : H, sl2f5Irrep 5 h.1 = 0) ∧ (∑ h : H, sl2f5Irrep 6 h.1 = 0)`.
Consequently, by Frobenius reciprocity, **no** intermediate subfield Dedekind zeta function
`ζ_{E^H}(s)` (`H ≠ ⊥`) contains `L(s, η_{2a})` or `L(s, η_{2b})` with nonzero multiplicity. -/
theorem dedekind_subfield_blindness_all_nontrivial_subgroups
    (H : Subgroup SL2F5) (hH : H ≠ ⊥) :
    (∑ h : H, sl2f5Irrep 5 h.1 = 0) ∧ (∑ h : H, sl2f5Irrep 6 h.1 = 0) := by
  have hex : ∃ g ∈ H, g ≠ 1 := by
    by_contra hall
    apply hH
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    by_contra hne
    exact hall ⟨g, hg, hne⟩
  rcases hex with ⟨g, hgH, hg1⟩
  have hsel := List.all_eq_true.mp nonid_primePower_conj_bool g (SL2F5.mem_elemsList g)
  simp only [Bool.or_eq_true, List.any_eq_true] at hsel
  set u : SL2F5 := powSL2 g (primePowerExp g)
  have huH : u ∈ H := powSL2_mem_subgroup hgH (primePowerExp g)
  rcases hsel with (((h1 | hu2) | ⟨w, -, hw3⟩) | ⟨w, -, hw5a⟩) | ⟨w, -, hw5b⟩
  · exact False.elim (hg1 (eq_of_eqSL2Bool h1))
  · let uSub : H := ⟨u, huH⟩
    have hu_eq : u = SL2F5.negOne := eq_of_eqSL2Bool hu2
    have hpoint : ∀ y : SL2F5,
        sl2f5Irrep 5 y + sl2f5Irrep 5 (u * y) = 0 ∧
        sl2f5Irrep 6 y + sl2f5Irrep 6 (u * y) = 0 := by
      intro y
      rw [hu_eq]
      have hy := List.all_eq_true.mp repOrd2_coset_zero_bool y (SL2F5.mem_elemsList y)
      simp only [Bool.and_eq_true] at hy
      exact ⟨eq_zero_of_isZeroGoldenBool hy.1, eq_zero_of_isZeroGoldenBool hy.2⟩
    constructor
    · apply goldenInt_eq_zero_of_pos_nat_mul (p := 2) (by decide)
      have s1 := subgroup_sum_mulLeft uSub (sl2f5Irrep 5)
      have h0 : (∑ h : H, (sl2f5Irrep 5 h.1 + sl2f5Irrep 5 (u * h.1))) = 0 :=
        Finset.sum_eq_zero (fun h _ => (hpoint h.1).1)
      rw [Finset.sum_add_distrib, s1] at h0
      calc
        (2 : GoldenInt) * (∑ h : H, sl2f5Irrep 5 h.1)
          = (∑ h : H, sl2f5Irrep 5 h.1) + (∑ h : H, sl2f5Irrep 5 h.1) := by ring
        _ = 0 := h0
    · apply goldenInt_eq_zero_of_pos_nat_mul (p := 2) (by decide)
      have s1 := subgroup_sum_mulLeft uSub (sl2f5Irrep 6)
      have h0 : (∑ h : H, (sl2f5Irrep 6 h.1 + sl2f5Irrep 6 (u * h.1))) = 0 :=
        Finset.sum_eq_zero (fun h _ => (hpoint h.1).2)
      rw [Finset.sum_add_distrib, s1] at h0
      calc
        (2 : GoldenInt) * (∑ h : H, sl2f5Irrep 6 h.1)
          = (∑ h : H, sl2f5Irrep 6 h.1) + (∑ h : H, sl2f5Irrep 6 h.1) := by ring
        _ = 0 := h0
  · have h3 : ∀ y : SL2F5,
        sl2f5Irrep 5 y + sl2f5Irrep 5 (repOrd3 * y) + sl2f5Irrep 5 (repOrd3 * (repOrd3 * y)) = 0 ∧
        sl2f5Irrep 6 y + sl2f5Irrep 6 (repOrd3 * y) + sl2f5Irrep 6 (repOrd3 * (repOrd3 * y)) = 0 := by
      intro y
      have hy := List.all_eq_true.mp repOrd3_coset_zero_bool y (SL2F5.mem_elemsList y)
      simp only [Bool.and_eq_true] at hy
      exact ⟨eq_zero_of_isZeroGoldenBool hy.1, eq_zero_of_isZeroGoldenBool hy.2⟩
    exact ⟨sum_eq_zero_of_ord3_conj huH (eq_of_eqSL2Bool hw3) 5 (fun y => (h3 y).1),
      sum_eq_zero_of_ord3_conj huH (eq_of_eqSL2Bool hw3) 6 (fun y => (h3 y).2)⟩
  · have h5a : ∀ y : SL2F5,
        sl2f5Irrep 5 y + sl2f5Irrep 5 (repOrd5a * y) + sl2f5Irrep 5 (repOrd5a * (repOrd5a * y)) +
          sl2f5Irrep 5 (repOrd5a * (repOrd5a * (repOrd5a * y))) +
          sl2f5Irrep 5 (repOrd5a * (repOrd5a * (repOrd5a * (repOrd5a * y)))) = 0 ∧
        sl2f5Irrep 6 y + sl2f5Irrep 6 (repOrd5a * y) + sl2f5Irrep 6 (repOrd5a * (repOrd5a * y)) +
          sl2f5Irrep 6 (repOrd5a * (repOrd5a * (repOrd5a * y))) +
          sl2f5Irrep 6 (repOrd5a * (repOrd5a * (repOrd5a * (repOrd5a * y)))) = 0 := by
      intro y
      have hy := List.all_eq_true.mp repOrd5a_coset_zero_bool y (SL2F5.mem_elemsList y)
      simp only [Bool.and_eq_true] at hy
      exact ⟨eq_zero_of_isZeroGoldenBool hy.1, eq_zero_of_isZeroGoldenBool hy.2⟩
    exact ⟨sum_eq_zero_of_ord5_conj huH (eq_of_eqSL2Bool hw5a) 5 (fun y => (h5a y).1),
      sum_eq_zero_of_ord5_conj huH (eq_of_eqSL2Bool hw5a) 6 (fun y => (h5a y).2)⟩
  · have h5b : ∀ y : SL2F5,
        sl2f5Irrep 5 y + sl2f5Irrep 5 (repOrd5b * y) + sl2f5Irrep 5 (repOrd5b * (repOrd5b * y)) +
          sl2f5Irrep 5 (repOrd5b * (repOrd5b * (repOrd5b * y))) +
          sl2f5Irrep 5 (repOrd5b * (repOrd5b * (repOrd5b * (repOrd5b * y)))) = 0 ∧
        sl2f5Irrep 6 y + sl2f5Irrep 6 (repOrd5b * y) + sl2f5Irrep 6 (repOrd5b * (repOrd5b * y)) +
          sl2f5Irrep 6 (repOrd5b * (repOrd5b * (repOrd5b * y))) +
          sl2f5Irrep 6 (repOrd5b * (repOrd5b * (repOrd5b * (repOrd5b * y)))) = 0 := by
      intro y
      have hy := List.all_eq_true.mp repOrd5b_coset_zero_bool y (SL2F5.mem_elemsList y)
      simp only [Bool.and_eq_true] at hy
      exact ⟨eq_zero_of_isZeroGoldenBool hy.1, eq_zero_of_isZeroGoldenBool hy.2⟩
    exact ⟨sum_eq_zero_of_ord5_conj huH (eq_of_eqSL2Bool hw5b) 5 (fun y => (h5b y).1),
      sum_eq_zero_of_ord5_conj huH (eq_of_eqSL2Bool hw5b) 6 (fun y => (h5b y).2)⟩

/-! ## 3. Unconditional Zero-Simplicity Reduction Across All 9 Irreducible `SL(2, 5)` `L`-Functions -/

/-- **Exact Half-Integral Automorphic Decomposition of All 9 `SL(2, 5)` Irreducible Multiplicities**:
Every virtual multiplicity vector `n : Fin 9 → ℤ` is uniquely reconstructed (with denominator at
most `2`) from `9` `GL(1)` Hecke/Dedekind pairings (`G₀, G₁, G₂, G₃, G₄, G₈, G₉, G₁₀, G₁₁`) plus the
single solvable `GL(2)` Langlands–Tunnell pairing `G₁₃ = Ind_{SL(2,3)}^{SL(2,5)}(ψ₂)`. -/
theorem hl_all_nine_irrep_automorphic_identities (n : Fin 9 → ℤ) :
    n 0 = charPairing n (monHilbertGen 0) ∧
    2 * n 1 = charPairing n (monHilbertGen 4) + charPairing n (monHilbertGen 11) -
      charPairing n (monHilbertGen 10) ∧
    2 * n 2 = charPairing n (monHilbertGen 4) + charPairing n (monHilbertGen 10) -
      charPairing n (monHilbertGen 11) ∧
    n 3 = charPairing n (monHilbertGen 2) - charPairing n (monHilbertGen 0) ∧
    n 4 = charPairing n (monHilbertGen 1) ∧
    2 * n 5 = charPairing n (monHilbertGen 9) + charPairing n hlExtraGenerator -
      charPairing n (monHilbertGen 8) - charPairing n (monHilbertGen 3) ∧
    2 * n 6 = charPairing n (monHilbertGen 8) + charPairing n hlExtraGenerator -
      charPairing n (monHilbertGen 9) - charPairing n (monHilbertGen 3) ∧
    2 * n 7 = charPairing n (monHilbertGen 8) + charPairing n (monHilbertGen 9) -
      charPairing n hlExtraGenerator - charPairing n (monHilbertGen 3) ∧
    n 8 = charPairing n (monHilbertGen 3) := by
  have e0 : charPairing n (monHilbertGen 0) = n 0 := by
    unfold charPairing; change n 0 * 1 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e1 : charPairing n (monHilbertGen 1) = n 4 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e2 : charPairing n (monHilbertGen 2) = n 0 + n 3 := by
    unfold charPairing; change n 0 * 1 + n 1 * 0 + n 2 * 0 + n 3 * 1 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e3 : charPairing n (monHilbertGen 3) = n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 1 = _; ring
  have e4 : charPairing n (monHilbertGen 4) = n 1 + n 2 := by
    unfold charPairing; change n 0 * 0 + n 1 * 1 + n 2 * 1 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e8 : charPairing n (monHilbertGen 8) = n 6 + n 7 + n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 1 + n 7 * 1 + n 8 * 1 = _; ring
  have e9 : charPairing n (monHilbertGen 9) = n 5 + n 7 + n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 1 + n 6 * 0 + n 7 * 1 + n 8 * 1 = _; ring
  have e10 : charPairing n (monHilbertGen 10) = n 2 + n 3 + n 4 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 1 + n 3 * 1 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e11 : charPairing n (monHilbertGen 11) = n 1 + n 3 + n 4 := by
    unfold charPairing; change n 0 * 0 + n 1 * 1 + n 2 * 0 + n 3 * 1 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e13 : charPairing n hlExtraGenerator = n 5 + n 6 + n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 1 + n 6 * 1 + n 7 * 0 + n 8 * 1 = _; ring
  rw [e0, e1, e2, e3, e4, e8, e9, e10, e11, e13]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- **Unconditional Primitive `GL(1)` Dominator Bounds Across `Mon(SL(2, 5))^∨` (No Cross-Disjointness Needed)**:
Without assuming Artin's conjecture or cross-disjointness of zeros between distinct irreducible
`L`-functions:
- `7` of the `9` irreps (`0, 3, 4, 5, 6, 7, 8`) are bounded above by a **single** primitive `GL(1)`
  `L`-function order (`G₀, G₇, G₁, G₉, G₈, G₆, G₃` respectively), and
- the two icosahedral 3D irreps `η_{3a}, η_{3b}` satisfy the two-generator `GL(1)` bounds
  `2 * n 1 ≤ ⟨n, G₄⟩ + ⟨n, G₁₁⟩` and `2 * n 2 ≤ ⟨n, G₄⟩ + ⟨n, G₁₀⟩`.
Hence **if any irreducible `SL(2, 5)` Artin `L`-function had a multiple zero `n_i ≥ 2` at `s₀`, at
least one of the `10` primitive `GL(1)` `L`-functions `G₀, G₁, G₃, G₄, G₆, G₇, G₈, G₉, G₁₀, G₁₁`
would unconditionally have a multiple zero `⟨n, G_k⟩ ≥ 2` at `s₀`**. -/
theorem unconditional_gl1_hecke_dominator_bounds {n : Fin 9 → ℤ} (hm : InMonDualCone n) :
    n 0 = charPairing n (monHilbertGen 0) ∧
    2 * n 1 ≤ charPairing n (monHilbertGen 4) + charPairing n (monHilbertGen 11) ∧
    2 * n 2 ≤ charPairing n (monHilbertGen 4) + charPairing n (monHilbertGen 10) ∧
    n 3 ≤ charPairing n (monHilbertGen 7) ∧
    n 4 = charPairing n (monHilbertGen 1) ∧
    n 5 ≤ charPairing n (monHilbertGen 9) ∧
    n 6 ≤ charPairing n (monHilbertGen 8) ∧
    n 7 ≤ charPairing n (monHilbertGen 6) ∧
    n 8 = charPairing n (monHilbertGen 3) := by
  have h3 := hm 3; have h4 := hm 4; have h6 := hm 6; have h10 := hm 10; have h11 := hm 11
  rcases hl_all_nine_irrep_automorphic_identities n with
    ⟨id0, id1, id2, -, id4, -, -, -, id8⟩
  have e3 : charPairing n (monHilbertGen 3) = n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 1 = _; ring
  have e4 : charPairing n (monHilbertGen 4) = n 1 + n 2 := by
    unfold charPairing; change n 0 * 0 + n 1 * 1 + n 2 * 1 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e6 : charPairing n (monHilbertGen 6) = n 7 + n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 1 + n 8 * 1 = _; ring
  have e7 : charPairing n (monHilbertGen 7) = n 1 + n 2 + n 3 := by
    unfold charPairing; change n 0 * 0 + n 1 * 1 + n 2 * 1 + n 3 * 1 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
  have e8 : charPairing n (monHilbertGen 8) = n 6 + n 7 + n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 1 + n 7 * 1 + n 8 * 1 = _; ring
  have e9 : charPairing n (monHilbertGen 9) = n 5 + n 7 + n 8 := by
    unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 1 + n 6 * 0 + n 7 * 1 + n 8 * 1 = _; ring
  refine ⟨id0, by linarith, by linarith, ?_, id4, ?_, ?_, ?_, id8⟩
  · rw [e7]; rw [e4] at h4; linarith
  · rw [e9]; rw [e6] at h6; linarith
  · rw [e8]; rw [e6] at h6; linarith
  · rw [e6]; rw [e3] at h3; linarith

/-- **Unconditional Zero-Simplicity Corollary (Contrapositive Multiple-Zero Transfer)**:
For any `n ∈ Mon(SL(2, 5))^∨` (hence a fortiori any `n ∈ HL(SL(2, 5))^∨`), if each of the `10`
primitive `GL(1)` `L`-functions `G_k` (`k ∈ {0, 1, 3, 4, 6, 7, 8, 9, 10, 11}`) has order at most `1`
at `s₀`, then **every** irreducible `SL(2, 5)` Artin `L`-function satisfies `n i ≤ 1` (zero
multiplicity at most `1`, **without** assuming Artin's conjecture). -/
theorem unconditional_all_nine_zero_simplicity_of_gl1_simple {n : Fin 9 → ℤ}
    (hm : InMonDualCone n)
    (hsimple : ∀ k : Fin 13, k.1 ≠ 2 → k.1 ≠ 5 → k.1 ≠ 12 →
      charPairing n (monHilbertGen k) ≤ 1) :
    ∀ i : Fin 9, n i ≤ 1 := by
  rcases unconditional_gl1_hecke_dominator_bounds hm with
    ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
  have s0 : charPairing n (monHilbertGen 0) ≤ 1 := hsimple 0 (by decide) (by decide) (by decide)
  have s1 : charPairing n (monHilbertGen 1) ≤ 1 := hsimple 1 (by decide) (by decide) (by decide)
  have s3 : charPairing n (monHilbertGen 3) ≤ 1 := hsimple 3 (by decide) (by decide) (by decide)
  have s4 : charPairing n (monHilbertGen 4) ≤ 1 := hsimple 4 (by decide) (by decide) (by decide)
  have s6 : charPairing n (monHilbertGen 6) ≤ 1 := hsimple 6 (by decide) (by decide) (by decide)
  have s7 : charPairing n (monHilbertGen 7) ≤ 1 := hsimple 7 (by decide) (by decide) (by decide)
  have s8 : charPairing n (monHilbertGen 8) ≤ 1 := hsimple 8 (by decide) (by decide) (by decide)
  have s9 : charPairing n (monHilbertGen 9) ≤ 1 := hsimple 9 (by decide) (by decide) (by decide)
  have s10 : charPairing n (monHilbertGen 10) ≤ 1 := hsimple 10 (by decide) (by decide) (by decide)
  have s11 : charPairing n (monHilbertGen 11) ≤ 1 := hsimple 11 (by decide) (by decide) (by decide)
  intro i
  fin_cases i
  · change n 0 ≤ 1; omega
  · change n 1 ≤ 1; omega
  · change n 2 ≤ 1; omega
  · change n 3 ≤ 1; omega
  · change n 4 ≤ 1; omega
  · change n 5 ≤ 1; omega
  · change n 6 ≤ 1; omega
  · change n 7 ≤ 1; omega
  · change n 8 ≤ 1; omega

/-- Witnesses in `HL(SL(2, 5))^∨` proving that no single generator `G_k` (`0 ≤ k ≤ 12`) or `G₁₃`
dominates `n 1` (`η_{3a}`), certifying structural minimality of `2 n₁ ≤ ⟨n, G₄⟩ + ⟨n, G₁₁⟩`. -/
def witnessNoSingleDomA (i : Fin 9) : ℤ :=
  match i.1 with | 1 => 2 | 2 => -1 | 3 => 1 | _ => 0
def witnessNoSingleDomB (i : Fin 9) : ℤ :=
  match i.1 with | 0 => 1 | 1 => 2 | 2 => 1 | 3 => -1 | _ => 0
def witnessNoSingleDomC (i : Fin 9) : ℤ :=
  match i.1 with | 0 => 1 | 1 => 2 | 2 => -1 | 3 => -1 | 4 => 2 | _ => 0

theorem no_single_hl_generator_dominates_eta3a :
    InHLDualCone witnessNoSingleDomA ∧
    InHLDualCone witnessNoSingleDomB ∧
    InHLDualCone witnessNoSingleDomC ∧
    (∀ k : Fin 13, ∃ n : Fin 9 → ℤ, InHLDualCone n ∧ charPairing n (monHilbertGen k) < n 1) ∧
    (∃ n : Fin 9 → ℤ, InHLDualCone n ∧ charPairing n hlExtraGenerator < n 1) := by
  refine ⟨inHLDualCone_of_check rfl, inHLDualCone_of_check rfl, inHLDualCone_of_check rfl, ?_, ?_⟩
  · intro k
    fin_cases k
    · exact ⟨witnessNoSingleDomA, inHLDualCone_of_check rfl, by decide⟩
    · exact ⟨witnessNoSingleDomA, inHLDualCone_of_check rfl, by decide⟩
    · exact ⟨witnessNoSingleDomA, inHLDualCone_of_check rfl, by decide⟩
    · exact ⟨witnessNoSingleDomA, inHLDualCone_of_check rfl, by decide⟩
    · exact ⟨witnessNoSingleDomA, inHLDualCone_of_check rfl, by decide⟩
    · exact ⟨witnessNoSingleDomA, inHLDualCone_of_check rfl, by decide⟩
    · exact ⟨witnessNoSingleDomA, inHLDualCone_of_check rfl, by decide⟩
    · exact ⟨witnessNoSingleDomC, inHLDualCone_of_check rfl, by decide⟩
    · exact ⟨witnessNoSingleDomA, inHLDualCone_of_check rfl, by decide⟩
    · exact ⟨witnessNoSingleDomA, inHLDualCone_of_check rfl, by decide⟩
    · exact ⟨witnessNoSingleDomA, inHLDualCone_of_check rfl, by decide⟩
    · exact ⟨witnessNoSingleDomB, inHLDualCone_of_check rfl, by decide⟩
    · exact ⟨witnessNoSingleDomA, inHLDualCone_of_check rfl, by decide⟩
  · exact ⟨witnessNoSingleDomA, inHLDualCone_of_check rfl, by decide⟩

/-- Predicate stating that every multiplicity-free generator of `HL(SL(2, 5))` (`G₀..G₁₁` and `G₁₃`)
has order in `{0, 1}` at `s₀`. -/
def HasSimpleMultiplicityFreeHLGenerators (n : Fin 9 → ℤ) : Prop :=
  InHLDualCone n ∧
  (∀ k : Fin 13, k.1 ≠ 12 → charPairing n (monHilbertGen k) ≤ 1) ∧
  charPairing n hlExtraGenerator ≤ 1

/-- **Complete Heilbronn–Langlands Simple-Zero Classification Theorem on `SL(2, 5)`**:
Under `HasSimpleMultiplicityFreeHLGenerators n` (without assuming Artin's conjecture):
1. All `5` even (`A₅`-quotient) multiplicities and `n 8` (`η_{6f}`) satisfy `0 ≤ n i ∧ n i ≤ 1`
   (simultaneous holomorphy and zero-simplicity).
2. Every faithful `SL(2, 5)` multiplicity satisfies `-1 ≤ n i ∧ n i ≤ 1`, and whenever
   `L(s₀, η_{6f}) ≠ 0` (`n 8 = 0`, i.e., `charPairing n (monHilbertGen 3) = 0`), **all 9
   irreducible `SL(2, 5)` Artin `L`-functions are simultaneously holomorphic with at most simple
   zeros (`0 ≤ n i ∧ n i ≤ 1`)**, and **at most one** faithful `SL(2, 5)` `L`-function vanishes at
   `s₀` (`n 5 + n 6 + n 7 + n 8 ≤ 1`).
3. When `n 8 = 1` (`L(s₀, η_{6f}) = 0`), `(n 5, n 6, n 7)` is either `(0, 0, 0)` or one of the `3`
   surviving pole-cancellation triples `(-1, 0, 0), (0, -1, 0), (0, 0, -1)`. -/
theorem hl_simple_zero_complete_classification {n : Fin 9 → ℤ}
    (h : HasSimpleMultiplicityFreeHLGenerators n) :
    (∀ i : Fin 9, (i.1 ≤ 4 ∨ i.1 = 8) → 0 ≤ n i ∧ n i ≤ 1) ∧
    (∀ i : Fin 9, -1 ≤ n i ∧ n i ≤ 1) ∧
    (n 8 = 0 → (∀ i : Fin 9, 0 ≤ n i ∧ n i ≤ 1) ∧ n 5 + n 6 + n 7 + n 8 ≤ 1) ∧
    (n 8 = 1 →
      (n 5 = 0 ∧ n 6 = 0 ∧ n 7 = 0) ∨
      (n 5 = -1 ∧ n 6 = 0 ∧ n 7 = 0) ∨
      (n 5 = 0 ∧ n 6 = -1 ∧ n 7 = 0) ∨
      (n 5 = 0 ∧ n 6 = 0 ∧ n 7 = -1)) := by
  rcases h with ⟨hhl, hmon1, hhl1⟩
  rcases mon_cone_ineqs hhl.1 with
    ⟨ge0, ge4, ge03, ge8, ge12, ge04, ge78, ge123, ge678, ge578, ge234, ge134, ge5678⟩
  have gehl := hl_extra_ineq hhl
  have le0 : n 0 ≤ 1 := by
    have s := hmon1 0 (by decide)
    have e : charPairing n (monHilbertGen 0) = n 0 := by
      unfold charPairing; change n 0 * 1 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
    omega
  have le1 : n 4 ≤ 1 := by
    have s := hmon1 1 (by decide)
    have e : charPairing n (monHilbertGen 1) = n 4 := by
      unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
    omega
  have le2 : n 0 + n 3 ≤ 1 := by
    have s := hmon1 2 (by decide)
    have e : charPairing n (monHilbertGen 2) = n 0 + n 3 := by
      unfold charPairing; change n 0 * 1 + n 1 * 0 + n 2 * 0 + n 3 * 1 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
    omega
  have le3 : n 8 ≤ 1 := by
    have s := hmon1 3 (by decide)
    have e : charPairing n (monHilbertGen 3) = n 8 := by
      unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 1 = _; ring
    omega
  have le4 : n 1 + n 2 ≤ 1 := by
    have s := hmon1 4 (by decide)
    have e : charPairing n (monHilbertGen 4) = n 1 + n 2 := by
      unfold charPairing; change n 0 * 0 + n 1 * 1 + n 2 * 1 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
    omega
  have le5 : n 0 + n 4 ≤ 1 := by
    have s := hmon1 5 (by decide)
    have e : charPairing n (monHilbertGen 5) = n 0 + n 4 := by
      unfold charPairing; change n 0 * 1 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
    omega
  have le6 : n 7 + n 8 ≤ 1 := by
    have s := hmon1 6 (by decide)
    have e : charPairing n (monHilbertGen 6) = n 7 + n 8 := by
      unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 1 + n 8 * 1 = _; ring
    omega
  have le7 : n 1 + n 2 + n 3 ≤ 1 := by
    have s := hmon1 7 (by decide)
    have e : charPairing n (monHilbertGen 7) = n 1 + n 2 + n 3 := by
      unfold charPairing; change n 0 * 0 + n 1 * 1 + n 2 * 1 + n 3 * 1 + n 4 * 0 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
    omega
  have le8 : n 6 + n 7 + n 8 ≤ 1 := by
    have s := hmon1 8 (by decide)
    have e : charPairing n (monHilbertGen 8) = n 6 + n 7 + n 8 := by
      unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 0 + n 6 * 1 + n 7 * 1 + n 8 * 1 = _; ring
    omega
  have le9 : n 5 + n 7 + n 8 ≤ 1 := by
    have s := hmon1 9 (by decide)
    have e : charPairing n (monHilbertGen 9) = n 5 + n 7 + n 8 := by
      unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 1 + n 6 * 0 + n 7 * 1 + n 8 * 1 = _; ring
    omega
  have le10 : n 2 + n 3 + n 4 ≤ 1 := by
    have s := hmon1 10 (by decide)
    have e : charPairing n (monHilbertGen 10) = n 2 + n 3 + n 4 := by
      unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 1 + n 3 * 1 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
    omega
  have le11 : n 1 + n 3 + n 4 ≤ 1 := by
    have s := hmon1 11 (by decide)
    have e : charPairing n (monHilbertGen 11) = n 1 + n 3 + n 4 := by
      unfold charPairing; change n 0 * 0 + n 1 * 1 + n 2 * 0 + n 3 * 1 + n 4 * 1 + n 5 * 0 + n 6 * 0 + n 7 * 0 + n 8 * 0 = _; ring
    omega
  have le13 : n 5 + n 6 + n 8 ≤ 1 := by
    have e : charPairing n hlExtraGenerator = n 5 + n 6 + n 8 := by
      unfold charPairing; change n 0 * 0 + n 1 * 0 + n 2 * 0 + n 3 * 0 + n 4 * 0 + n 5 * 1 + n 6 * 1 + n 7 * 0 + n 8 * 1 = _; ring
    omega
  have hb0 : 0 ≤ n 0 ∧ n 0 ≤ 1 := by omega
  have hb1 : 0 ≤ n 1 ∧ n 1 ≤ 1 := by omega
  have hb2 : 0 ≤ n 2 ∧ n 2 ≤ 1 := by omega
  have hb3 : 0 ≤ n 3 ∧ n 3 ≤ 1 := by omega
  have hb4 : 0 ≤ n 4 ∧ n 4 ≤ 1 := by omega
  have hb8 : 0 ≤ n 8 ∧ n 8 ≤ 1 := by omega
  have hb5 : -1 ≤ n 5 ∧ n 5 ≤ 1 := by omega
  have hb6 : -1 ≤ n 6 ∧ n 6 ≤ 1 := by omega
  have hb7 : -1 ≤ n 7 ∧ n 7 ≤ 1 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    fin_cases i
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exfalso; dsimp at hi; omega
    · exfalso; dsimp at hi; omega
    · exfalso; dsimp at hi; omega
    · exact hb8
  · intro i
    fin_cases i
    · change -1 ≤ n 0 ∧ n 0 ≤ 1; omega
    · change -1 ≤ n 1 ∧ n 1 ≤ 1; omega
    · change -1 ≤ n 2 ∧ n 2 ≤ 1; omega
    · change -1 ≤ n 3 ∧ n 3 ≤ 1; omega
    · change -1 ≤ n 4 ∧ n 4 ≤ 1; omega
    · exact hb5
    · exact hb6
    · exact hb7
    · change -1 ≤ n 8 ∧ n 8 ≤ 1; omega
  · intro hn8
    have h50 : 0 ≤ n 5 ∧ n 5 ≤ 1 := by omega
    have h60 : 0 ≤ n 6 ∧ n 6 ≤ 1 := by omega
    have h70 : 0 ≤ n 7 ∧ n 7 ≤ 1 := by omega
    have hsum1 : n 5 + n 6 + n 7 + n 8 ≤ 1 := by omega
    refine ⟨?_, hsum1⟩
    intro i
    fin_cases i
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact h50
    · exact h60
    · exact h70
    · exact hb8
  · intro hn8
    have h7cases : n 7 = 0 ∨ n 7 = -1 := by omega
    rcases h7cases with h7z | h7m
    · have h56 : (n 5 = 0 ∧ n 6 = 0) ∨ (n 5 = -1 ∧ n 6 = 0) ∨ (n 5 = 0 ∧ n 6 = -1) := by omega
      rcases h56 with ⟨c5, c6⟩ | ⟨c5, c6⟩ | ⟨c5, c6⟩
      · exact Or.inl ⟨c5, c6, h7z⟩
      · exact Or.inr (Or.inl ⟨c5, c6, h7z⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨c5, c6, h7z⟩))
    · have c5 : n 5 = 0 := by omega
      have c6 : n 6 = 0 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨c5, c6, h7m⟩))

/-- Simultaneous 2D icosahedral vanishing vector `η_{2a} + η_{2b}`: satisfies all 12 multiplicity-free
monomial bounds `0 ≤ ⟨n, G_k⟩ ≤ 1` (`k ≤ 11`) and `InMonDualCone`, yet is excluded by `⟨n, G₁₃⟩ ≤ 1`
(`⟨n, G₁₃⟩ = 2`), while `thetaFW1 = η_{6f} - η_{2a} - η_{2b}` satisfies all 13 monomial bounds
`0 ≤ ⟨n, G_k⟩ ≤ 1` (`k ≤ 12`) yet is excluded by `0 ≤ ⟨n, G₁₃⟩` (`⟨n, G₁₃⟩ = -1`). -/
def sim2dZeroVec (i : Fin 9) : ℤ :=
  match i.1 with | 5 => 1 | 6 => 1 | _ => 0

theorem monomial_alone_allows_simultaneous_2d_zeros_and_poles :
    (InMonDualCone sim2dZeroVec ∧
      (∀ k : Fin 13, k.1 ≠ 12 → charPairing sim2dZeroVec (monHilbertGen k) ≤ 1) ∧
      charPairing sim2dZeroVec hlExtraGenerator = 2) ∧
    (InMonDualCone thetaFW1 ∧
      (∀ k : Fin 13, charPairing thetaFW1 (monHilbertGen k) ≤ 1) ∧
      charPairing thetaFW1 hlExtraGenerator = -1) := by
  refine ⟨⟨inMonDualCone_of_check rfl, ?_, rfl⟩, ⟨inMonDualCone_of_check rfl, ?_, rfl⟩⟩
  · intro k hk
    fin_cases k <;> first | decide | exact False.elim (hk rfl)
  · intro k
    fin_cases k <;> decide

end TruthMines.HeilbronnLanglandsAndStepanovWronskian
