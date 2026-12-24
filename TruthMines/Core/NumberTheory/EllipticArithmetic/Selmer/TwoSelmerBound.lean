module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.RationalTorsionBound
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.RankBound

/-!
# The 2-Selmer group of a curve with full rational 2-torsion

Let `W : y² = (x - e₁)(x - e₂)(x - e₃)` be a split model of an elliptic curve over a number field
`F`, and let `s` be a finite set of rational primes that contains `2` and the primes below the
finite places where the given equation does not have integral coefficients and unit
discriminant. Let `S` be the set of primes of `𝓞 F` above `s`. This file bounds the Core
`2`-Selmer group and `Ш(W/F)[2]` explicitly:

`#Sel_2(W/F) ≤ #F⟮S, 2⟯² ≤ (2 ^ (#S + r_F + 1) · #Cl(F)[2])²`,

`2 ^ (rank W(F) + 2) · #Ш(W/F)[2] ≤ (2 ^ (#S + r_F + 1) · #Cl(F)[2])²`,

where `r_F` is the unit rank of `F`.

## Main statements

* `card_pointSelmerN_two_le`, `card_pointSelmerN_two_le_pow`: the bounds for `Sel_2(W/F)`.
* `two_pow_finrank_add_two_mul_card_pointShaN_le`: the bound for the rank and `Ш(W/F)[2]`.

## Proof

The geometric two-torsion points of a split model are `0` and the three points `(eᵢ, 0)`. So they
are rational, and `W(F)[2]` has at most four elements. The bound for `Sel_2(W/F)` is the case
`n = 2`, `ζ = -1`, `d = 2` of `card_pointSelmerN_le`. The bound for `Ш[2]` follows from
`#Sel_2 = 2 ^ rank · #W(F)[2] · #Ш[2]` (`card_pointSelmerN`) and `#W(F)[2] ≥ 4`.

This refines `IsSplitModel.two_pow_finrank_add_two_le` by the factor `#Ш(W/F)[2]`, with a
different set `S`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Proposition X.1.4 and the proof
  of Theorem X.4.2(b).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open Module NumberField IsDedekindDomain
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open scoped TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence
open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

attribute [local instance] qbAlg

section Split

variable (F : IntermediateField ℚ ℂ) [NumberField F]

private theorem isSplitModel_baseChange {L M : Type*} [Field L] [Field M] [Algebra L M]
    {W : WeierstrassCurve L} {e₁ e₂ e₃ : L} (h : IsSplitModel W e₁ e₂ e₃) :
    IsSplitModel (W.baseChange M) (algebraMap L M e₁) (algebraMap L M e₂)
      (algebraMap L M e₃) where
  a₁ := by simp [h.a₁]
  a₃ := by simp [h.a₃]
  a₂ := by simp [h.a₂]
  a₄ := by simp [h.a₄]
  a₆ := by simp [h.a₆]
  ne₁₂ := (algebraMap L M).injective.ne h.ne₁₂
  ne₁₃ := (algebraMap L M).injective.ne h.ne₁₃
  ne₂₃ := (algebraMap L M).injective.ne h.ne₂₃

private theorem isSplitModel_swap₁₃ {L : Type*} [Field L] {W : WeierstrassCurve L}
    {e₁ e₂ e₃ : L} (h : IsSplitModel W e₁ e₂ e₃) : IsSplitModel W e₃ e₂ e₁ where
  a₁ := h.a₁
  a₃ := h.a₃
  a₂ := by rw [h.a₂]; ring
  a₄ := by rw [h.a₄]; ring
  a₆ := by rw [h.a₆]; ring
  ne₁₂ := h.ne₂₃.symm
  ne₁₃ := h.ne₁₃.symm
  ne₂₃ := h.ne₁₂.symm

variable {F} {W : WeierstrassCurve F} {e₁ e₂ e₃ : F}

/-- The geometric two-torsion points of a split model are `0` and the three points `(eᵢ, 0)`. -/
private theorem two_torsion_cases (h : IsSplitModel W e₁ e₂ e₃) {P : GeometricPoints W}
    (hP : 2 • P = 0) :
    P = 0 ∨ P = (isSplitModel_baseChange (M := qbar) h).torsionPoint ∨
      P = (isSplitModel_baseChange (M := qbar) h).swap₁₂.torsionPoint ∨
      P = (isSplitModel_swap₁₃ (isSplitModel_baseChange (M := qbar) h)).torsionPoint := by
  set h' := isSplitModel_baseChange (M := qbar) h
  cases P with
  | zero => exact Or.inl rfl
  | some x y hxy =>
    right
    have hneg : (Point.some x y hxy : GeometricPoints W) = -Point.some x y hxy :=
      eq_neg_of_add_eq_zero_left (by rw [← two_nsmul]; exact hP)
    rw [Point.neg_some, Point.some.injEq] at hneg
    have hy : y = 0 := by
      have e : y = -y := hneg.2.trans (h'.negY_eq x y)
      have e2 : (2 : qbar) * y = 0 := by linear_combination e
      exact (mul_eq_zero.mp e2).resolve_left two_ne_zero
    have he := (h'.equation_iff x y).mp hxy.1
    rw [hy] at he
    have h0 : (x - algebraMap F qbar e₁) * (x - algebraMap F qbar e₂) *
        (x - algebraMap F qbar e₃) = 0 := by rw [← he]; ring
    rcases mul_eq_zero.mp h0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl (h'.some_eq_torsionPoint hxy (sub_eq_zero.mp h1))
      · exact Or.inr (Or.inl (h'.swap₁₂.some_eq_torsionPoint hxy (sub_eq_zero.mp h2)))
    · exact Or.inr (Or.inr ((isSplitModel_swap₁₃ h').some_eq_torsionPoint hxy (sub_eq_zero.mp h3)))

/-- `G_F` fixes the geometric two-torsion points of a split model. -/
private theorem pointGaloisMap_eq_of_two_nsmul (h : IsSplitModel W e₁ e₂ e₃) (g : GK F)
    {P : GeometricPoints W} (hP : 2 • P = 0) : pointGaloisMap W g P = P := by
  rcases two_torsion_cases h hP with rfl | rfl | rfl | rfl
  · exact map_zero _
  all_goals simp only [pointGaloisMap, IsSplitModel.torsionPoint, Point.map_some, AlgHom.commutes,
    map_zero]

/-- A split model has at most four geometric two-torsion points. -/
private theorem card_wTorsion_two_le (h : IsSplitModel W e₁ e₂ e₃) :
    Nat.card (WTorsion W 2) ≤ 2 ^ 2 := by
  set h' := isSplitModel_baseChange (M := qbar) h
  let S : Finset (GeometricPoints W) := {0, h'.torsionPoint, h'.swap₁₂.torsionPoint,
    (isSplitModel_swap₁₃ h').torsionPoint}
  have hS : ∀ P : GeometricPoints W, 2 • P = 0 → P ∈ S := fun P hP ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    exact two_torsion_cases h hP
  calc Nat.card (WTorsion W 2)
      ≤ Nat.card S := Nat.card_le_card_of_injective (fun a ↦ ⟨a.val, hS a.val a.2⟩)
        fun a b hab ↦ Subtype.ext (congrArg (fun q : S ↦ (q : GeometricPoints W)) hab)
    _ = S.card := Nat.card_eq_finsetCard S
    _ ≤ 2 ^ 2 := Finset.card_le_four

variable (F) in
/-- **The 2-Selmer group of a split model.** Let `W` be a split model of an elliptic curve over
a number field `F`, and let `s` be a finite set of primes containing `2` and the primes below the
finite places where the given equation does not have integral coefficients and unit
discriminant. Then `#Sel_2(W/F) ≤ #F⟮S, 2⟯²` for the set `S` of primes of `𝓞 F` above `s`. -/
theorem card_pointSelmerN_two_le (W : WeierstrassCurve F) [W.IsElliptic]
    (h : IsSplitModel W e₁ e₂ e₃) {s : Set Nat.Primes} (hs : s.Finite)
    (h2 : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) :
    Nat.card (pointSelmerN F W 2) ≤
      Nat.card (selmerGroup (R := 𝓞 F) (K := F) (S := {v : FinPlace F | v.resPrime ∈ s})
        (n := 2)) ^ 2 := by
  have htor : ∀ P : GeometricPoints W, 2 • P = 0 → ∃ Q : BasePoints W, basePointMap W Q = P :=
    fun P hP ↦ ⟨(basePointsEquivInvariants W).symm
      ⟨P, fun g ↦ pointGaloisMap_eq_of_two_nsmul h g hP⟩,
      congrArg Subtype.val ((basePointsEquivInvariants W).apply_symm_apply _)⟩
  refine card_pointSelmerN_le F W (IsPrimitiveRoot.neg_one 0 (by decide)) htor hs (fun p hp ↦ ?_)
    hW (((card_wTorsion_eq_of_rational htor).symm.trans_le (card_wTorsion_two_le h)).trans_eq
      (by rw [Nat.prime_two.minFac_eq]))
  rwa [show p = ⟨2, Nat.prime_two⟩ from
    Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.2 Nat.prime_two).mp hp)]

variable (F) in
/-- **An explicit bound for the 2-Selmer group of a split model.** Under the hypotheses of
`card_pointSelmerN_two_le`, `#Sel_2(W/F) ≤ (2 ^ (#S + r + 1) · #Cl(F)[2])²`, where `r` is the unit
rank of `F`. -/
theorem card_pointSelmerN_two_le_pow (W : WeierstrassCurve F) [W.IsElliptic]
    (h : IsSplitModel W e₁ e₂ e₃) {s : Set Nat.Primes} (hs : s.Finite)
    (h2 : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) :
    Nat.card (pointSelmerN F W 2) ≤
      (2 ^ ({v : FinPlace F | v.resPrime ∈ s}.ncard + Units.rank F + 1) *
        Nat.card (powMonoidHom 2 : ClassGroup (𝓞 F) →* ClassGroup (𝓞 F)).ker) ^ 2 :=
  (card_pointSelmerN_two_le F W h hs h2 hW).trans
    (Nat.pow_le_pow_left (card_selmerGroup_le (finite_setOf_resPrime_mem hs) two_pos) 2)

variable (F) in
/-- **An explicit bound for the rank and `Ш[2]` of a split model.** Under the hypotheses of
`card_pointSelmerN_two_le`,
`2 ^ (rank W(F) + 2) · #Ш(W/F)[2] ≤ (2 ^ (#S + r + 1) · #Cl(F)[2])²`, where `r` is the unit rank
of `F`. -/
theorem two_pow_finrank_add_two_mul_card_pointShaN_le (W : WeierstrassCurve F) [W.IsElliptic]
    (h : IsSplitModel W e₁ e₂ e₃) {s : Set Nat.Primes} (hs : s.Finite)
    (h2 : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) :
    2 ^ (finrank ℤ (BasePoints W) + 2) * Nat.card (pointShaN F W 2) ≤
      (2 ^ ({v : FinPlace F | v.resPrime ∈ s}.ncard + Units.rank F + 1) *
        Nat.card (powMonoidHom 2 : ClassGroup (𝓞 F) →* ClassGroup (𝓞 F)).ker) ^ 2 := by
  classical
  have h4 : 4 ≤ Nat.card (nsmulAddMonoidHom (α := BasePoints W) 2).ker :=
    (isSplitModel_baseChange (M := F) h).four_le_card_two_torsion
  calc 2 ^ (finrank ℤ (BasePoints W) + 2) * Nat.card (pointShaN F W 2)
      = 2 ^ finrank ℤ (BasePoints W) * 4 * Nat.card (pointShaN F W 2) := by ring
    _ ≤ 2 ^ finrank ℤ (BasePoints W) * Nat.card (nsmulAddMonoidHom (α := BasePoints W) 2).ker *
          Nat.card (pointShaN F W 2) := by gcongr
    _ = Nat.card (pointSelmerN F W 2) := (card_pointSelmerN F W two_ne_zero).symm
    _ ≤ _ := card_pointSelmerN_two_le_pow F W h hs h2 hW

end Split

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
