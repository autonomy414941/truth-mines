module

public import TruthMines.Core.NumberTheory.Arith.CFT.Existence
public import TruthMines.Core.NumberTheory.Arith.CFT.FieldLocal
public import TruthMines.Core.NumberTheory.EllipticArithmetic.MordellWeil.SelmerBound
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory

/-!
# Kummer characters with restricted ramification

Let `K` be a number field containing a primitive `n`-th root of unity `ζ`, and let `s` be a finite
set of rational primes. This file counts the Galois characters `χ` of `K` with `χ ^ n = 1` that
are unramified at every finite place above a prime outside `s`: there are at most
`#K⟮S, n⟯ ≤ n ^ (#S + r + 1) · #Cl(K)[n]` of them, where `S` is the set of primes of `𝓞 K` above
`s` and `r` is the unit rank. For `n = 2` no root of unity is needed. This makes
`finite_galChar_unramifiedOutside` quantitative when `μ_n ⊆ K`.

## Main statements

* `exists_symbol_eq`: every Galois character `χ` with `χ ^ n = 1` is a Kummer symbol
  `σ ↦ σ(t^{1/n}) / t^{1/n}`.
* `dvd_ord_of_isUnramified`: if the Kummer symbol of `t` is unramified at `v`, then `n` divides
  `ord_v(t)`. This is the converse of Core's `Kummer.symbol_unramified`, and it needs no
  hypothesis on the residue characteristic of `v`.
* `card_galChar_unramifiedOutside_le`: the characters above inject into Mathlib's Selmer group
  `K⟮S, n⟯`.
* `card_galChar_unramifiedOutside_le_pow`, `card_quadraticChar_unramifiedOutside_le_pow`: the
  explicit bounds.

## Proof

Surjectivity of the Kummer symbol comes from Core's class field theory: Core's existence theorem
in the Kummer case shows that every Hecke character of exponent `n` is matched by a Kummer
symbol (`Kummer.exists_match_symbol`), and matching is injective.

For the valuation, let `L` be the field cut out by `χ = symbol t`. It contains an `n`-th root `y`
of `t`, because `y` is fixed by the kernel of `χ`. If `χ` is unramified at `v`, a place `w` of `L`
above `v` has ramification index `1` (`Char.IsUnramified.relE`), so
`ord_v(t) = ord_w(t) = n · ord_w(y)` (`ord_mapUnits`).

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter IV, Proposition 3.3 (Kummer theory) and
  Chapter V, Proposition 3.3 (ramification in Kummer extensions).
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., proof of Proposition VIII.1.6.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open NumberField IsDedekindDomain
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Arith.Local (finPlace comap_finPlace)
open scoped TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence

variable {K : IntermediateField ℚ ℂ} [NumberField K]

/-- The finite places above a finite set of rational primes form a finite set. -/
theorem finite_setOf_resPrime_mem {s : Set Nat.Primes} (hs : s.Finite) :
    {v : FinPlace K | v.resPrime ∈ s}.Finite :=
  (places_finite (K := K) hs).preimage (f := Place.fin) fun _ _ _ _ h ↦ Place.fin.inj h

/-- The Core order of the image of `x` in the completion at `v` is the order `ordPlace` used for
Mathlib's Selmer group. -/
theorem ord_algebraUnits_eq_ordPlace (v : FinPlace K) (x : Kˣ) :
    v.ord ((Place.fin v).algebraUnits x) = ordPlace (FinitePlace.mk v) (x : K) :=
  (v.ord_algebraUnits x).trans (count_spanSingleton_eq_ordPlace v x)

variable {n : ℕ} [NeZero n] {ζ : K}

/-- **Kummer theory.** If `K` contains a primitive `n`-th root of unity, every Galois character
`χ` of `K` with `χ ^ n = 1` is the Kummer symbol of an element of `K`. -/
theorem exists_symbol_eq (hζ : IsPrimitiveRoot ζ n) (χ : GalChar K) (hχ : χ ^ n = 1) :
    ∃ t : Kˣ, Kummer.symbol hζ t = χ := by
  have : Reciprocity := ExtendedRiemannHypothesis.classFieldTheory.toReciprocity
  obtain ⟨t, ht⟩ := Kummer.exists_match_symbol hζ χ.hecke (by
    rw [← heckeHom_apply, ← map_pow, hχ, map_one])
  exact ⟨t, Match.unique_left ht (GalChar.match_hecke χ)⟩

/-- **Ramification of Kummer characters.** If the Kummer symbol of `t` is unramified at the
finite place `v`, then `n` divides the order of `t` at `v`. -/
theorem dvd_ord_of_isUnramified (hζ : IsPrimitiveRoot ζ n) (t : Kˣ) {v : FinPlace K}
    (h : (Kummer.symbol hζ t).IsUnramified v) :
    (n : ℤ) ∣ v.ord ((Place.fin v).algebraUnits t) := by
  set χ := Kummer.symbol hζ t
  -- a place of the kernel field above `v`
  have hw : (finPlace χ.H (pointAt v)).comap (algebraMap K χ.H) = v :=
    (comap_finPlace (pointAt v) χ.le_H).trans (finPlace_pointAt v)
  set w := finPlace χ.H (pointAt v)
  -- an `n`-th root of `t` lies in the kernel field
  have hmem : ((Kummer.root n t : qbar) : ℂ) ∈ χ.H := by
    refine (forall_GK_apply_eq_iff (K := χ.H)).mp fun g hg ↦ ?_
    have hk : (⟨g, GK_antitone χ.le_H hg⟩ : GK K) ∈ χ.ker := by
      rw [← χ.GKrel_H]
      exact hg
    exact (div_eq_one_iff_eq (Kummer.root_ne t)).mp ((Kummer.symbol_apply hζ t _).symm.trans hk)
  have hy0 : (⟨_, hmem⟩ : χ.H) ≠ 0 := fun h ↦ by
    have h' : ((Kummer.root n t : qbar) : ℂ) = 0 := congrArg Subtype.val h
    exact Kummer.root_ne (n := n) t (Subtype.ext h')
  let y : (χ.H)ˣ := Units.mk0 _ hy0
  have hty : Units.map (algebraMap K χ.H).toMonoidHom t = y ^ n := by
    refine Units.ext (Subtype.ext ?_)
    change (t : ℂ) = ((Kummer.root n t : qbar) : ℂ) ^ n
    rw [← IntermediateField.coe_pow, Kummer.root_pow]
    rfl
  have hpow (m : ℕ) (x : (Place.fin w).Completionˣ) : w.ord (x ^ m) = m * w.ord x := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, FinPlace.ord_mul, ih]; push_cast; ring
  have ho := FinPlace.ord_mapUnits (FinPlace.over hw) ((Place.fin v).algebraUnits t)
  rw [Place.mapUnits_algebraUnits, h.relE hw, Nat.cast_one, one_mul, hty, map_pow, hpow] at ho
  exact ⟨_, ho.symm⟩

/-- **Characters with restricted ramification and `K⟮S, n⟯`.** If `K` contains a primitive
`n`-th root of unity, the Galois characters `χ` with `χ ^ n = 1` that are unramified at every
finite place above a prime outside the finite set `s` are at most as many as the elements of
Mathlib's Selmer group `K⟮S, n⟯`, where `S` is the set of primes of `𝓞 K` above `s`. -/
theorem card_galChar_unramifiedOutside_le (hζ : IsPrimitiveRoot ζ n) {s : Set Nat.Primes}
    (hs : s.Finite) :
    Nat.card {χ : GalChar K // χ ^ n = 1 ∧ ∀ v : FinPlace K, v.resPrime ∉ s → χ.IsUnramified v} ≤
      Nat.card (selmerGroup (R := 𝓞 K) (K := K) (S := {v : FinPlace K | v.resPrime ∈ s})
        (n := n)) := by
  have := finite_selmerGroup (K := K) (finite_setOf_resPrime_mem hs) (Nat.pos_of_neZero n)
  choose t ht using fun χ : {χ : GalChar K // χ ^ n = 1 ∧
    ∀ v : FinPlace K, v.resPrime ∉ s → χ.IsUnramified v} ↦ exists_symbol_eq hζ χ.1 χ.2.1
  refine Nat.card_le_card_of_injective
    (fun χ ↦ ⟨(t χ : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range),
      (mk_mem_selmerGroup_iff _).mpr fun v hv ↦ ?_⟩) fun χ χ' he ↦ ?_
  · rw [← ord_algebraUnits_eq_ordPlace]
    exact dvd_ord_of_isUnramified hζ _ ((ht χ).symm ▸ χ.2.2 v hv)
  · obtain ⟨y, hy⟩ := QuotientGroup.eq.mp (congrArg Subtype.val he)
    refine Subtype.ext ?_
    rw [← ht χ, ← ht χ', ← mul_inv_cancel_left (t χ) (t χ'), map_mul, ← hy]
    change _ = _ * Kummer.symbol hζ (y ^ n)
    rw [map_pow, Kummer.symbol_pow, mul_one]

/-- **The number of Kummer characters with restricted ramification.** If `K` contains a
primitive `n`-th root of unity, there are at most `n ^ (#S + r + 1) · #Cl(K)[n]` Galois characters
`χ` with `χ ^ n = 1` unramified at every finite place above a prime outside the finite set `s`.
Here `S` is the set of primes of `𝓞 K` above `s` and `r` is the unit rank. -/
theorem card_galChar_unramifiedOutside_le_pow (hζ : IsPrimitiveRoot ζ n) {s : Set Nat.Primes}
    (hs : s.Finite) :
    Nat.card {χ : GalChar K // χ ^ n = 1 ∧ ∀ v : FinPlace K, v.resPrime ∉ s → χ.IsUnramified v} ≤
      n ^ ({v : FinPlace K | v.resPrime ∈ s}.ncard + Units.rank K + 1) *
        Nat.card (powMonoidHom n : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker :=
  (card_galChar_unramifiedOutside_le hζ hs).trans
    (card_selmerGroup_le (finite_setOf_resPrime_mem hs) (Nat.pos_of_neZero n))

/-- **The number of quadratic characters with restricted ramification.** A number field has at
most `2 ^ (#S + r + 1) · #Cl(K)[2]` Galois characters `χ` with `χ ^ 2 = 1` unramified at every
finite place above a prime outside the finite set `s`. -/
theorem card_quadraticChar_unramifiedOutside_le_pow {s : Set Nat.Primes} (hs : s.Finite) :
    Nat.card {χ : GalChar K // χ ^ 2 = 1 ∧ ∀ v : FinPlace K, v.resPrime ∉ s → χ.IsUnramified v} ≤
      2 ^ ({v : FinPlace K | v.resPrime ∈ s}.ncard + Units.rank K + 1) *
        Nat.card (powMonoidHom 2 : ClassGroup (𝓞 K) →* ClassGroup (𝓞 K)).ker :=
  card_galChar_unramifiedOutside_le_pow (IsPrimitiveRoot.neg_one 0 (by decide)) hs

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
