module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.Invariants
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.SelmerBound
public import Mathlib.GroupTheory.PGroup

/-!
# The rank bound from complete 2-descent

Let `W : y² = (x - e₁)(x - e₂)(x - e₃)` be a split model of an elliptic curve over a number
field `L`, and let `S` be a finite set of primes of `𝓞 L` such that at every prime outside `S`
the three root differences `e₁ - e₂`, `e₁ - e₃`, `e₂ - e₃` have a common even order. The descent
maps embed `W(L) / 2 W(L)` into `L⟮S, 2⟯ × L⟮S, 2⟯` (`IsSplitModel.index_two_nsmul_le`),
`[W(L) : 2 W(L)] = 2^r · #W(L)[2]` with `#W(L)[2] ≥ 4`, and
`#L⟮S, 2⟯ ≤ 2^(#S + r_L + 1) · #Cl(L)[2]` (`card_selmerGroup_le`). Together they bound the rank:

`rank W(L) + 2 ≤ 2 · (#S + r_L + 1 + dim_{𝔽₂} Cl(L)[2])`,

where `r_L + 1 = r₁ + r₂` is the number of infinite places of `L`
(`IsSplitModel.finrank_add_two_le`).

## Relation to the literature

This is a variant of Silverman's Exercise 8.1 for `m = 2`, which states
`rank_{ℤ/m} E(K)/mE(K) ≤ 2 #S + 2 rank_{ℤ/m} Cl(K)[m]` when `E[m] ⊆ E(K)`. There `S` consists of
the places of bad reduction, the places above `m` and the infinite places. Here the infinite
places are counted by `r_L + 1`, and the finite part of `S` is described by the given equation:
it must contain every prime at which the root differences do not have a common even order. This
condition does not change under the changes of split model `x ↦ u² x + r`, which multiply all
three differences by `u²`. Its comparison with the places of bad reduction and the places above
`2` is not formalized here.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Proposition X.1.4 and
  Exercise 8.1.
-/

@[expose] public section

set_option autoImplicit false

open WeierstrassCurve WeierstrassCurve.Affine

namespace TruthMines.Core.NumberTheory.EllipticArithmetic

open NumberField IsDedekindDomain Module

namespace IsSplitModel

variable {L : Type*} [Field L] [NumberField L] [DecidableEq L]
  {W : WeierstrassCurve L} {e₁ e₂ e₃ : L}

/-- A split model has at least four two-torsion points: `0`, `(e₁, 0)`, `(e₂, 0)` and their
sum. -/
lemma four_le_card_two_torsion [W.IsElliptic] (h : IsSplitModel W e₁ e₂ e₃) :
    4 ≤ Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker := by
  classical
  have : Finite (AddCommGroup.torsion W.toAffine.Point) := Affine.finite_torsion
  have : Finite (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker :=
    Finite.of_injective (fun x => (⟨x.1, (AddCommGroup.mem_torsion _).mpr
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, x.2⟩)⟩ :
        AddCommGroup.torsion W.toAffine.Point))
      fun x y hxy => Subtype.ext
        (congrArg (fun z : AddCommGroup.torsion W.toAffine.Point => (z : W.toAffine.Point)) hxy)
  set T₁ := h.torsionPoint with hT₁
  set T₂ := h.swap₁₂.torsionPoint with hT₂
  have h₁ : T₁ + T₁ = 0 := h.torsionPoint_add_self
  have h₂ : T₂ + T₂ = 0 := h.swap₁₂.torsionPoint_add_self
  have ha : T₁ ≠ 0 := Point.some_ne_zero _
  have hb : T₂ ≠ 0 := Point.some_ne_zero _
  have hc : T₁ ≠ T₂ := fun hc => h.ne₁₂ (Point.some.inj hc).1
  have hd : T₁ + T₂ ≠ 0 := fun hd => hc (add_right_cancel (hd.trans h₂.symm))
  have he : T₁ ≠ T₁ + T₂ := fun he => hb (left_eq_add.mp he)
  have hf : T₂ ≠ T₁ + T₂ := fun hf => ha (right_eq_add.mp hf)
  have hcard : ({0, T₁, T₂, T₁ + T₂} : Finset W.toAffine.Point).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [ha.symm, hb.symm, hd.symm]),
      Finset.card_insert_of_notMem (by simp [hc, he]),
      Finset.card_insert_of_notMem (by simp [hf]), Finset.card_singleton]
  have hmem : ∀ x ∈ ({0, T₁, T₂, T₁ + T₂} : Finset W.toAffine.Point),
      x ∈ (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, two_nsmul]
    rcases hx with rfl | rfl | rfl | rfl
    · exact add_zero 0
    · exact h₁
    · exact h₂
    · rw [add_add_add_comm, h₁, h₂, add_zero]
  calc 4 = Nat.card ({0, T₁, T₂, T₁ + T₂} : Finset W.toAffine.Point) := by
        rw [Nat.card_eq_finsetCard, hcard]
    _ ≤ Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker :=
        Nat.card_le_card_of_injective (fun x => ⟨x.1, hmem x.1 x.2⟩)
          fun x y hxy => Subtype.ext (congrArg
            (fun z : (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker => (z : W.toAffine.Point))
            hxy)

/-- **Rank bound from complete 2-descent, multiplicative form.** For a split model of an
elliptic curve over a number field `L` and a finite set `S` of primes outside which the three
root differences have a common even order, `2 ^ (rank + 2) ≤ (2 ^ (#S + r_L + 1) · #Cl(L)[2])²`. -/
theorem two_pow_finrank_add_two_le [W.IsElliptic] (h : IsSplitModel W e₁ e₂ e₃)
    {S : Set (HeightOneSpectrum (𝓞 L))} (hSfin : S.Finite)
    (hS : ∀ v ∉ S, ∃ k : ℤ, ordPlace (FinitePlace.mk v) (e₁ - e₂) = 2 * k ∧
      ordPlace (FinitePlace.mk v) (e₁ - e₃) = 2 * k ∧ ordPlace (FinitePlace.mk v) (e₂ - e₃) = 2 * k) :
    2 ^ (finrank ℤ W.toAffine.Point + 2) ≤
      (2 ^ (S.ncard + Units.rank L + 1) *
        Nat.card (powMonoidHom 2 : ClassGroup (𝓞 L) →* ClassGroup (𝓞 L)).ker) ^ 2 :=
  calc 2 ^ (finrank ℤ W.toAffine.Point + 2)
      = 2 ^ finrank ℤ W.toAffine.Point * 4 := by ring
    _ ≤ 2 ^ finrank ℤ W.toAffine.Point *
          Nat.card (nsmulAddMonoidHom (α := W.toAffine.Point) 2).ker :=
        Nat.mul_le_mul_left _ h.four_le_card_two_torsion
    _ = (nsmulAddMonoidHom (α := W.toAffine.Point) 2).range.index := (index_two_nsmul_eq W).symm
    _ ≤ Nat.card (selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := 2)) ^ 2 :=
        (h.index_two_nsmul_le hSfin hS).2
    _ ≤ (2 ^ (S.ncard + Units.rank L + 1) *
          Nat.card (powMonoidHom 2 : ClassGroup (𝓞 L) →* ClassGroup (𝓞 L)).ker) ^ 2 :=
        Nat.pow_le_pow_left (card_selmerGroup_le hSfin two_pos) 2

/-- **Rank bound from complete 2-descent.** For a split model of an elliptic curve over a
number field `L` and a finite set `S` of primes outside which the three root differences have a
common even order,
`rank W(L) + 2 ≤ 2 · (#S + r_L + 1 + dim_{𝔽₂} Cl(L)[2])`,
where `r_L` is the unit rank of `L` and `dim_{𝔽₂} Cl(L)[2] = log₂ #Cl(L)[2]`. The set `S` depends
on the equation and is in general not the set of places of bad reduction and places above `2`
of Silverman's Exercise 8.1. -/
theorem finrank_add_two_le [W.IsElliptic] (h : IsSplitModel W e₁ e₂ e₃)
    {S : Set (HeightOneSpectrum (𝓞 L))} (hSfin : S.Finite)
    (hS : ∀ v ∉ S, ∃ k : ℤ, ordPlace (FinitePlace.mk v) (e₁ - e₂) = 2 * k ∧
      ordPlace (FinitePlace.mk v) (e₁ - e₃) = 2 * k ∧ ordPlace (FinitePlace.mk v) (e₂ - e₃) = 2 * k) :
    finrank ℤ W.toAffine.Point + 2 ≤ 2 * (S.ncard + Units.rank L + 1 +
      Nat.log 2 (Nat.card (powMonoidHom 2 : ClassGroup (𝓞 L) →* ClassGroup (𝓞 L)).ker)) := by
  have hp : IsPGroup 2 (powMonoidHom 2 : ClassGroup (𝓞 L) →* ClassGroup (𝓞 L)).ker := fun g =>
    ⟨1, Subtype.ext (by
      rw [pow_one, Subgroup.coe_pow, Subgroup.coe_one]
      exact MonoidHom.mem_ker.mp g.2)⟩
  obtain ⟨d, hd⟩ := hp.exists_card_eq
  have hle := h.two_pow_finrank_add_two_le hSfin hS
  rw [hd, ← pow_add, ← pow_mul] at hle
  rw [hd, Nat.log_pow one_lt_two, mul_comm]
  exact (Nat.pow_le_pow_iff_right one_lt_two).mp hle

end IsSplitModel

end TruthMines.Core.NumberTheory.EllipticArithmetic
