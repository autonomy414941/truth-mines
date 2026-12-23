module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.IndexFormula
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Finite

/-!
# Selmer groups, the Mordell–Weil rank and the Tate–Shafarevich group

Let `W` be an elliptic curve over a number field `F` and `n ≠ 0`. `Selmer/Finite.lean` gives the
exact sequence `0 → W(F)/n W(F) → Sel_n(W/F) → Ш(W/F)[n] → 0`, and the Mordell–Weil theorem gives
`#(W(F)/n W(F)) = n ^ r · #W(F)[n]` with `r = rank W(F)`. Together:

* `card_kummerQuotient`: `#(W(F)/n W(F)) = n ^ r · #W(F)[n]`, for the Core quotient
  `KummerQuotient W n`;
* `card_pointSelmerN`: `#Sel_n(W/F) = n ^ r · #W(F)[n] · #Ш(W/F)[n]`;
* `finite_pointSelmerN_iff`: `Sel_n(W/F)` is finite if and only if `Ш(W/F)[n]` is finite;
* `pow_finrank_mul_card_ker_le_card_pointSelmerN`: if `Sel_n(W/F)` is finite, then
  `n ^ r · #W(F)[n] ≤ #Sel_n(W/F)`, the form in which `n`-descent bounds the rank.

Cardinalities are `Nat.card`, which is `0` for an infinite type. Finiteness of `Sel_n(W/F)` is a
theorem (Silverman X.4.2(b)) that is **not** proved here; until it is, `card_pointSelmerN` reads
`0 = 0` in the case that both groups are infinite, and the rank bound keeps finiteness as a
hypothesis.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Theorem X.4.2(a) for the exact
  sequence and Theorem VIII.6.7 for the Mordell–Weil theorem. The counts in this file follow from
  these two statements by counting along the exact sequence; no further source is used.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open Module
open TruthMines.Core.NumberTheory.Transcendence

variable (F : IntermediateField ℚ ℂ) [NumberField F]

attribute [local instance] qbAlg

/-- `#(W(F)/n W(F)) = n ^ r · #W(F)[n]` for `n ≠ 0`, with `r = rank W(F)`. -/
theorem card_kummerQuotient (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (KummerQuotient W n) =
      n ^ finrank ℤ (BasePoints W) * Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker := by
  have hrange : (LinearMap.range (baseMul W n)).toAddSubgroup =
      (nsmulAddMonoidHom (α := BasePoints W) n).range := by
    ext P
    exact Iff.rfl
  rw [← index_nsmul_eq (W.baseChange F) hn, ← hrange]
  rfl

/-- **Selmer count.** `#Sel_n(W/F) = n ^ r · #W(F)[n] · #Ш(W/F)[n]` for `n ≠ 0`, with
`r = rank W(F)`. Cardinalities are `Nat.card`; if the Selmer group is infinite, both sides
are `0`. -/
theorem card_pointSelmerN (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    Nat.card (pointSelmerN F W n) =
      n ^ finrank ℤ (BasePoints W) * Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker *
        Nat.card (pointShaN F W n) := by
  obtain ⟨hι, hE, hπ⟩ := pointSelmer_shortExact F W n hn
  have hker : (selmerProjection F W n hn).ker = (selmerInjection F W n hn).range := by
    ext x
    exact hE x
  have h := AddSubgroup.card_mul_index (selmerProjection F W n hn).ker
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr hπ, AddSubgroup.card_top, hker,
    ← Nat.card_congr (AddMonoidHom.ofInjective hι).toEquiv, card_kummerQuotient F W hn] at h
  exact h.symm

/-- `Sel_n(W/F)` is finite if and only if `Ш(W/F)[n]` is finite. -/
theorem finite_pointSelmerN_iff (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    Finite (pointSelmerN F W n) ↔ Finite (pointShaN F W n) := by
  refine ⟨fun _ ↦ Finite.of_surjective _ (pointSelmer_shortExact F W n hn).2.2, fun hfin ↦ ?_⟩
  have hsha : Nat.card (pointShaN F W n) ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨⟨⟨0, zero_mem _⟩⟩, hfin⟩
  have hker : Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨⟨⟨0, zero_mem _⟩⟩, finite_ker_nsmul (W.baseChange F) hn⟩
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_pointSelmerN F W hn]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hn) hker) hsha

/-- **The Selmer group bounds the rank.** If `Sel_n(W/F)` is finite, then
`n ^ r · #W(F)[n] ≤ #Sel_n(W/F)` with `r = rank W(F)`. -/
theorem pow_finrank_mul_card_ker_le_card_pointSelmerN (W : WeierstrassCurve F) [W.IsElliptic]
    {n : ℕ} (hn : n ≠ 0) [Finite (pointSelmerN F W n)] :
    n ^ finrank ℤ (BasePoints W) * Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker ≤
      Nat.card (pointSelmerN F W n) :=
  Nat.le_of_dvd Nat.card_pos ⟨_, card_pointSelmerN F W hn⟩

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
