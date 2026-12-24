module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.TrivialCoefficients
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.KummerBound
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.Unramified

/-!
# Selmer groups of curves with rational `n`-torsion

Let `W` be an elliptic curve over a number field `F` and let `n` be a positive integer. Assume
that `F` contains a primitive `n`-th root of unity and that every geometric `n`-torsion point of
`W` is defined over `F`. Let `s` be a finite set of rational primes containing the prime divisors
of `n` and the primes below the finite places where the given equation does not have integral
coefficients and unit discriminant, and let `S` be the set of primes of `𝓞 F` above `s`. Let `p`
be the least prime factor of `n`, with `p = 1` for `n = 1`. If `#W(F)[n] ≤ p ^ d`, this file
proves

`#Sel_n(W/F) ≤ #F⟮S, n⟯ ^ d ≤ (n ^ (#S + r_F + 1) · #Cl(F)[n]) ^ d`,

`n ^ rank W(F) · #W(F)[n] · #Ш(W/F)[n] ≤ (n ^ (#S + r_F + 1) · #Cl(F)[n]) ^ d`,

where `r_F` is the unit rank of `F`, so that `r_F + 1` is the number of infinite places of `F`.
The root of unity is a hypothesis: the Weil pairing, which would provide it, is not used. The
factor `n ^ rank W(F)` bounds the rank only for `n ≥ 2`.

## Relation to the literature

Silverman's Exercise 8.1 states, for `n ≥ 2` and `E[n] ⊆ E(K)`,
`rank_{ℤ/n} E(K)/nE(K) ≤ 2 #S' + 2 rank_{ℤ/n} Cl(K)[n]`, where `S'` consists of all infinite
places, the places of bad reduction and the places dividing `n`. For prime `n = p` and
`#W(F)[p] ≤ p²`, the case `d = 2` together with `E(F)/pE(F) ↪ Sel_p` is a variant of this
inequality, not that statement: `S'` is replaced by `S` and the `r_F + 1` infinite places. The set
`S` contains the places above `p` and every place where the given equation does not have good
reduction, hence the finite part of `S'`, but it can be strictly larger for two reasons. It
consists of all primes of `F` above the rational primes in `s`, including primes of good reduction
above the same rational prime as a place of bad reduction, and any further primes of `s`; and it
is defined by the given equation, which need not be minimal. So the bound can be strictly weaker
than Silverman's, even for a globally minimal equation. Core does not prove `#W[n] = n²` or
`W[n] ≅ (ℤ/n)²`, so the exponent is `d` with `#W(F)[n] ≤ p ^ d`; for composite `n` the equality
`#W(F)[n] = n²` only gives `d ≥ 2 · log_p n`. `card_pointSelmerN_le_of_injective` gives the
exponent `2` for every `n` once an embedding `W[n] ↪ (ℤ/n)²` is available.

## Main statements

* `card_wTorsion_eq_of_rational`: `#W[n] = #W(F)[n]` when every geometric `n`-torsion point is
  rational.
* `card_pointSelmerN_le_of_injective`: `#Sel_n(W/F) ≤ #F⟮S, n⟯ ^ #ι` for every embedding
  `W[n] ↪ (ℤ/n)^ι`.
* `card_pointSelmerN_le`, `card_pointSelmerN_le_pow`: the bounds for `Sel_n(W/F)` displayed above.
* `pow_finrank_mul_card_mul_card_pointShaN_le`: the bound for the rank, `W(F)[n]` and
  `Ш(W/F)[n]`.

## Proof

Since the `n`-torsion points are rational, `G_F` acts trivially on `W[n]`. The Selmer classes are
unramified outside `s` (`pointSelmerN_le_unramifiedOutside`), so they are counted by
`card_unramifiedOutside_le_of_injective` with an embedding from `exists_injective_pi_zmod`, and the
characters of exponent `n` unramified outside `s` inject into `F⟮S, n⟯`
(`card_galChar_unramifiedOutside_le`). The last bound follows from
`#Sel_n = n ^ rank · #W(F)[n] · #Ш[n]` (`card_pointSelmerN`).

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Lemma X.4.3, Corollary X.4.4,
  Example X.4.5.1, the proof of Theorem X.4.2(b) and Exercise 8.1.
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

variable {F : IntermediateField ℚ ℂ} [NumberField F]

/-- If every geometric `n`-torsion point is rational, `G_F` acts trivially on `W[n]`. -/
private theorem wTorsion_trivial {W : WeierstrassCurve F} {n : ℕ}
    (htor : ∀ P : GeometricPoints W, n • P = 0 → ∃ Q : BasePoints W, basePointMap W Q = P)
    (g : GK F) (a : WTorsion W n) : (WTorsion W n).ρ g a = a := by
  obtain ⟨Q, hQ⟩ := htor a.val a.2
  exact Subtype.ext (show pointGaloisMap W g a.val = a.val by rw [← hQ, basePointMap_fixed])

/-- **Rational torsion.** If every geometric `n`-torsion point of `W` is rational, the geometric
`n`-torsion module and the rational `n`-torsion subgroup have the same number of elements. -/
theorem card_wTorsion_eq_of_rational {W : WeierstrassCurve F} {n : ℕ}
    (htor : ∀ P : GeometricPoints W, n • P = 0 → ∃ Q : BasePoints W, basePointMap W Q = P) :
    Nat.card (WTorsion W n) = Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker := by
  have hinj : Function.Injective (basePointMap W) := Point.map_injective (Algebra.ofId F qbar)
  have hmem : ∀ Q : (nsmulAddMonoidHom (α := BasePoints W) n).ker,
      n • basePointMap W Q = 0 := fun Q ↦ by
    rw [← map_nsmul, show n • (Q : BasePoints W) = 0 from Q.2, map_zero]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun Q : (nsmulAddMonoidHom (α := BasePoints W) n).ker ↦
      (⟨basePointMap W Q, hmem Q⟩ : WTorsion W n)) ⟨fun Q Q' h ↦ ?_, fun a ↦ ?_⟩)).symm
  · exact Subtype.ext (hinj (congrArg Subtype.val h))
  · obtain ⟨Q, hQ⟩ := htor a.val a.2
    have hQn : n • Q = 0 := hinj (by rw [map_nsmul, hQ, map_zero]; exact a.2)
    exact ⟨⟨Q, hQn⟩, Subtype.ext hQ⟩

variable (F) in
/-- **Selmer classes are unramified outside `s`.** If `s` contains the prime divisors of `n` and
`W` has an integral good model at every finite place above a prime outside `s`, the `n`-Selmer
group has at most as many elements as the group of classes in `H¹(G_F, W[n])` unramified outside
`s`. -/
theorem card_pointSelmerN_le_card_unramifiedOutside (W : WeierstrassCurve F)
    [W.IsElliptic] {n : ℕ} [NeZero n] {s : Set Nat.Primes} (hs : s.Finite)
    (hn : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) :
    Nat.card (pointSelmerN F W n) ≤ Nat.card (unramifiedOutside (WTorsion W n) s) := by
  have : Finite (WTorsion W n) := finite_wTorsion W (NeZero.ne n)
  have := finite_unramifiedOutside (WTorsion W n)
    (repTorsion_locallyConstant (WModule W) n (locallyConstant_pointOrbit W)) hs
  exact Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective
    (pointSelmerN_le_unramifiedOutside F W (fun p hp hd ↦ hp (hn p hd)) hW))

variable (F) in
/-- **The `n`-Selmer group of a curve with rational `n`-torsion.** Let `F` contain a primitive
`n`-th root of unity, let every geometric `n`-torsion point of `W` be rational, and let `s` be a
finite set of primes containing the prime divisors of `n` such that `W` has an integral good model
at every finite place above a prime outside `s`. For every embedding `W[n] ↪ (ℤ/n)^ι`,
`#Sel_n(W/F) ≤ #F⟮S, n⟯ ^ #ι`, where `S` is the set of primes of `𝓞 F` above `s`. -/
theorem card_pointSelmerN_le_of_injective (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ}
    [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (htor : ∀ P : GeometricPoints W, n • P = 0 → ∃ Q : BasePoints W, basePointMap W Q = P)
    {ι : Type*} [Finite ι] (f : WTorsion W n →+ (ι → ZMod n)) (hf : Function.Injective f)
    {s : Set Nat.Primes} (hs : s.Finite) (hn : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) :
    Nat.card (pointSelmerN F W n) ≤
      Nat.card (selmerGroup (R := 𝓞 F) (K := F) (S := {v : FinPlace F | v.resPrime ∈ s})
        (n := n)) ^ Nat.card ι := by
  have : Finite (WTorsion W n) := finite_wTorsion W (NeZero.ne n)
  calc Nat.card (pointSelmerN F W n)
      ≤ Nat.card (unramifiedOutside (WTorsion W n) s) :=
        card_pointSelmerN_le_card_unramifiedOutside F W hs hn hW
    _ ≤ _ := card_unramifiedOutside_le_of_injective _ (wTorsion_trivial htor) f hf hs
    _ ≤ _ := Nat.pow_le_pow_left (card_galChar_unramifiedOutside_le hζ hs) _

variable (F) in
/-- **An explicit bound for the `n`-Selmer group of a curve with rational `n`-torsion.** Under
the hypotheses of `card_pointSelmerN_le_of_injective`, if `#W(F)[n] ≤ p ^ d` for the least prime
factor `p` of `n`, then `#Sel_n(W/F) ≤ #F⟮S, n⟯ ^ d`. -/
theorem card_pointSelmerN_le (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} [NeZero n]
    {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (htor : ∀ P : GeometricPoints W, n • P = 0 → ∃ Q : BasePoints W, basePointMap W Q = P)
    {s : Set Nat.Primes} (hs : s.Finite) (hn : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) {d : ℕ}
    (hd : Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker ≤ n.minFac ^ d) :
    Nat.card (pointSelmerN F W n) ≤
      Nat.card (selmerGroup (R := 𝓞 F) (K := F) (S := {v : FinPlace F | v.resPrime ∈ s})
        (n := n)) ^ d := by
  have : Finite (WTorsion W n) := finite_wTorsion W (NeZero.ne n)
  have := finite_selmerGroup (K := F) (finite_setOf_resPrime_mem hs) (Nat.pos_of_neZero n)
  obtain ⟨ι, _, f, hf, hι⟩ := exists_injective_pi_zmod (WTorsion W n) (n := n)
    (fun a ↦ Subtype.ext a.2) ((card_wTorsion_eq_of_rational htor).trans_le hd)
  exact (card_pointSelmerN_le_of_injective F W hζ htor f hf hs hn hW).trans
    (Nat.pow_le_pow_right Nat.card_pos hι)

variable (F) in
/-- **An explicit bound for the `n`-Selmer group of a curve with rational `n`-torsion.** Under
the hypotheses of `card_pointSelmerN_le`,
`#Sel_n(W/F) ≤ (n ^ (#S + r + 1) · #Cl(F)[n]) ^ d`, where `r` is the unit rank of `F`. -/
theorem card_pointSelmerN_le_pow (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} [NeZero n]
    {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (htor : ∀ P : GeometricPoints W, n • P = 0 → ∃ Q : BasePoints W, basePointMap W Q = P)
    {s : Set Nat.Primes} (hs : s.Finite) (hn : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) {d : ℕ}
    (hd : Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker ≤ n.minFac ^ d) :
    Nat.card (pointSelmerN F W n) ≤
      (n ^ ({v : FinPlace F | v.resPrime ∈ s}.ncard + Units.rank F + 1) *
        Nat.card (powMonoidHom n : ClassGroup (𝓞 F) →* ClassGroup (𝓞 F)).ker) ^ d :=
  (card_pointSelmerN_le F W hζ htor hs hn hW hd).trans
    (Nat.pow_le_pow_left (card_selmerGroup_le (finite_setOf_resPrime_mem hs)
      (Nat.pos_of_neZero n)) d)

variable (F) in
/-- **An explicit bound for the rank, the rational `n`-torsion and `Ш[n]`.** Under the hypotheses
of `card_pointSelmerN_le`,
`n ^ rank W(F) · #W(F)[n] · #Ш(W/F)[n] ≤ (n ^ (#S + r + 1) · #Cl(F)[n]) ^ d`, where `r` is the unit
rank of `F`. -/
theorem pow_finrank_mul_card_mul_card_pointShaN_le (W : WeierstrassCurve F) [W.IsElliptic]
    {n : ℕ} [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (htor : ∀ P : GeometricPoints W, n • P = 0 → ∃ Q : BasePoints W, basePointMap W Q = P)
    {s : Set Nat.Primes} (hs : s.Finite) (hn : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) {d : ℕ}
    (hd : Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker ≤ n.minFac ^ d) :
    n ^ finrank ℤ (BasePoints W) * Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker *
        Nat.card (pointShaN F W n) ≤
      (n ^ ({v : FinPlace F | v.resPrime ∈ s}.ncard + Units.rank F + 1) *
        Nat.card (powMonoidHom n : ClassGroup (𝓞 F) →* ClassGroup (𝓞 F)).ker) ^ d :=
  (card_pointSelmerN F W (NeZero.ne n)).symm.trans_le
    (card_pointSelmerN_le_pow F W hζ htor hs hn hW hd)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
