import TruthMines.Frontier
import TruthMines.SteinitzWedgeAndSzpiroReductions.SteinitzProjectiveWedgeAndClassShift
import TruthMines.SteinitzWedgeAndSzpiroReductions.SzpiroOverFieldAndWildTateGap

/-!
# Named Questions and Frontier for Steinitz Projective Wedge Indices and `SzpiroConjectureSharp`

This module registers the settled theorems and open frontier question for
`TruthMines/SteinitzWedgeAndSzpiroReductions/`:

1. **Settled — Non-free Steinitz projective `wedgeIndex` identity & `ℤ[√-5]` non-free witness**
   (`SteinitzProjectiveWedgeClassShiftTheorem`): settles `BogomolovMiyaokaYau.lean` (lines
   178–211) over arbitrary number fields `E` of any class number `h_E ≥ 1` without assuming
   `Module.Free (𝓞 E) M`, together with the explicit non-principal / non-free ideal witness
   `zSqrtNegFiveIdealTwo` in `ℤ[√-5]`.
2. **Settled — Non-weakening 3-to-1 `SzpiroConjectureSharp.OverField` reduction**
   (`SzpiroOverFieldThreeToOneReduction`): proves
   `(SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C) ↔ GeneralisedSzpiroFieldSharpWith C`
   for every constant function `C : ℕ → ℕ → ℕ`, and instantiates it directly at Alpöge's prescribed
   constant function `szpiroOverFieldConst` (`SzpiroOverField ↔ GeneralisedSzpiroFieldSharpWith szpiroOverFieldConst`).
3. **Settled — Tame `condExp ≤ 2` cap, wild `p ∈ {2, 3}` Type-II `szpiroOggValues` membership,
   and `p`-adic discriminant minimality**
   (`WildTypeIIOggMembershipAndDiscriminantMinimality`): proves `szpiroCondExp v W ≤ 2` everywhere,
   proves `6 ∈ szpiroOggValues (wildTwoCubic.baseChange ℚ_[2])` on `y² = x³ + 2` over `ℤ_[2]` with
   `6 ≤ W'.Δ.valuation` across all `ℤ_[2]`-models `W'`, and proves
   `5 ∈ szpiroOggValues (wildThreeCubic.baseChange ℚ_[3])` on `y² = x³ + 3` over `ℤ_[3]` with
   `5 ≤ W'.Δ.valuation` across all `ℤ_[3]`-models `W'`.
4. **Open — `AlpogeGeneralisedSzpiroFieldSharpConjecture`**: `GeneralisedSzpiroFieldSharpWith szpiroOverFieldConst`
   at Alpöge's prescribed explicit function `szpiroOverFieldConst d m`, which by
   `SzpiroOverFieldThreeToOneReduction` is equivalent to `SzpiroConjectureSharp.OverField`.
-/

set_option autoImplicit false

namespace TruthMines.SteinitzWedgeAndSzpiroReductions

open scoped NumberField
open IsDedekindDomain

/-! ## Open next question in the vein -/

/-- **Generalised Sharp Szpiro Conjecture over Arbitrary Number Fields at Alpöge's Prescribed
Constant Function**:
`GeneralisedSzpiroFieldSharpWith szpiroOverFieldConst`, where
`szpiroOverFieldConst d m = 7 * 2 ^ 2 ^ ((d + 3).factorial ^ 160 * (36 * m + 42) ^ 2) + 72`
is the exact constant function prescribed in `SzpiroConjectureSharp.OverField` (lines 236–239).
By `SzpiroOverFieldThreeToOneReduction`, this single statement is equivalent (`↔`) to the full
3-clause `SzpiroConjectureSharp.OverField` conjecture (`SzpiroOverField`). -/
@[open_question, search_keys "Szpiro conjecture" "Generalised Szpiro conjecture" "SzpiroConjectureSharp" "abc conjecture elliptic curves"]
def AlpogeGeneralisedSzpiroFieldSharpConjecture : Prop :=
  GeneralisedSzpiroFieldSharpWith szpiroOverFieldConst

/-! ## Settled questions -/

/-- **Non-Free Steinitz Projective `wedgeIndex` Identity & `ℤ[√-5]` Non-Free Witness**:
for every number field `E`, every ideal `I : Ideal (𝓞 E)`, every rank `m`, and every
`(𝓞 E)`-linearly independent family `ξ : Fin (m + 1) → SteinitzModule (𝓞 E) I m`, the
exterior-power quotient index `alpogeWedgeIndex (𝓞 E) ξ` is nonzero, equals
`Nat.card (SteinitzModule (𝓞 E) I m ⧸ Submodule.span (𝓞 E) (Set.range ξ))`, and satisfies
`alpogeWedgeIndex (𝓞 E) ξ * Ideal.absNorm I = (Algebra.norm ℤ (steinitzMatrix ξ).det).natAbs`
(and `(alpogeWedgeIndex (𝓞 E) ξ : ℝ) = (∏ σ : E →+* ℂ, ‖σ (steinitzMatrix ξ).det‖) / Ideal.absNorm I`),
together with the explicit non-principal, non-free rank-`1` ideal `zSqrtNegFiveIdealTwo` in
`Zsqrtd (-5)`. -/
@[open_question, search_keys "Steinitz theorem Dedekind domain" "exterior power lattice index" "BogomolovMiyaokaYau wedgeIndex" "Alpoge 41 statements"]
def SteinitzProjectiveWedgeClassShiftTheorem : Prop :=
  (∀ (E : Type) [Field E] [NumberField E] (I : Ideal (𝓞 E)) (m : ℕ)
      (ξ : Fin (m + 1) → SteinitzModule (𝓞 E) I m),
      LinearIndependent (𝓞 E) ξ →
        alpogeWedgeIndex (𝓞 E) ξ ≠ 0 ∧
          alpogeWedgeIndex (𝓞 E) ξ =
            Nat.card (SteinitzModule (𝓞 E) I m ⧸ Submodule.span (𝓞 E) (Set.range ξ)) ∧
          alpogeWedgeIndex (𝓞 E) ξ * Ideal.absNorm I =
            (Algebra.norm ℤ (steinitzMatrix ξ).det).natAbs) ∧
    (zSqrtNegFiveIdealTwo ≠ ⊥ ∧ zSqrtNegFiveIdealTwo ≠ ⊤ ∧
      ¬ zSqrtNegFiveIdealTwo.IsPrincipal ∧
      ¬ Nonempty (Module.Basis (Fin 1) (Zsqrtd (-5)) zSqrtNegFiveIdealTwo))

/-- Proof of `SteinitzProjectiveWedgeClassShiftTheorem`. -/
theorem steinitzProjectiveWedgeClassShiftTheorem_proved :
    SteinitzProjectiveWedgeClassShiftTheorem := by
  refine ⟨fun E _ _ I m ξ hξ => ?_, ?_⟩
  · have h := steinitz_alpogeWedgeIndex_ringOfIntegers_eq_quotient_card E I m hξ
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · exact ⟨zSqrtNegFiveIdealTwo_not_principal.1, zSqrtNegFiveIdealTwo_not_principal.2.1,
      zSqrtNegFiveIdealTwo_not_principal.2.2, zSqrtNegFiveIdealTwo_not_free_rank_one⟩

/-- **Non-Weakening 3-to-1 Reduction of `SzpiroConjectureSharp.OverField`**:
for every constant function `C : ℕ → ℕ → ℕ`, the 3-clause conjunction
`SzpiroFieldSharpWith C ∧ JInvariantHeightFieldSharpWith C ∧ GeneralisedSzpiroFieldSharpWith C`
is equivalent without weakening (same constant `C d m`) to `GeneralisedSzpiroFieldSharpWith C`; in
particular, Alpöge's exact `SzpiroOverField` statement is equivalent (`↔`) to
`AlpogeGeneralisedSzpiroFieldSharpConjecture` (`GeneralisedSzpiroFieldSharpWith szpiroOverFieldConst`). -/
@[open_question, search_keys "SzpiroConjectureSharp" "GeneralisedSzpiroFieldSharpWith" "JInvariantHeightFieldSharpWith" "Szpiro conjecture number fields"]
def SzpiroOverFieldThreeToOneReduction : Prop :=
  (∀ C : ℕ → ℕ → ℕ,
    (SzpiroFieldSharpWith C ∧
      JInvariantHeightFieldSharpWith C ∧
      GeneralisedSzpiroFieldSharpWith C) ↔
      GeneralisedSzpiroFieldSharpWith C) ∧
  (SzpiroOverField ↔ AlpogeGeneralisedSzpiroFieldSharpConjecture)

/-- Proof of `SzpiroOverFieldThreeToOneReduction`. -/
theorem szpiroOverFieldThreeToOneReduction_proved :
    SzpiroOverFieldThreeToOneReduction :=
  ⟨szpiro_overField_iff_generalised, szpiroOverField_iff_generalised_prescribed⟩

/-- **Tame `condExp ≤ 2` Cap, Wild `p ∈ {2, 3}` Type-II `szpiroOggValues` Membership, and `p`-Adic
Discriminant Minimality**:
`szpiroCondExp v W ≤ 2` at every height-one prime `v` of every number field `F`; `(6 : ℕ)` belongs
to `szpiroOggValues (wildTwoCubic.baseChange ℚ_[2])` on `y² = x³ + 2` over `ℤ_[2]` with
`6 ≤ W'.Δ.valuation` across all `ℤ_[2]`-models `W'`; and `(5 : ℕ)` belongs to
`szpiroOggValues (wildThreeCubic.baseChange ℚ_[3])` on `y² = x³ + 3` over `ℤ_[3]` with
`5 ≤ W'.Δ.valuation` across all `ℤ_[3]`-models `W'`. -/
@[open_question, search_keys "Ogg-Tate conductor formula" "Tate algorithm wild ramification" "SzpiroConjectureSharp ConductorCount" "oggValues"]
def WildTypeIIOggMembershipAndDiscriminantMinimality : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
      szpiroCondExp v W ≤ 2) ∧
    (haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
     (6 : ℕ) ∈ szpiroOggValues (wildTwoCubic.baseChange ℚ_[2]) ∧
       ∀ W' : WeierstrassCurve ℤ_[2],
         SzpiroIsModelOf W' (wildTwoCubic.baseChange ℚ_[2]) → 6 ≤ W'.Δ.valuation) ∧
    (haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
     (5 : ℕ) ∈ szpiroOggValues (wildThreeCubic.baseChange ℚ_[3]) ∧
       ∀ W' : WeierstrassCurve ℤ_[3],
         SzpiroIsModelOf W' (wildThreeCubic.baseChange ℚ_[3]) → 5 ≤ W'.Δ.valuation)

/-- Proof of `WildTypeIIOggMembershipAndDiscriminantMinimality`. -/
theorem wildTypeIIOggMembershipAndDiscriminantMinimality_proved :
    WildTypeIIOggMembershipAndDiscriminantMinimality :=
  ⟨fun _ _ _ v W => szpiroCondExp_le_two v W,
    ⟨wildTwoCubic_oggValue_six_and_minimal.2.2.1, wildTwoCubic_oggValue_six_and_minimal.2.2.2⟩,
    ⟨wildThreeCubic_oggValue_five_and_minimal.2.2.1, wildThreeCubic_oggValue_five_and_minimal.2.2.2⟩⟩

end TruthMines.SteinitzWedgeAndSzpiroReductions
