module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.RationalTorsionBound

/-!
# Selmer groups bounded over a field that trivializes the torsion

Let `W` be an elliptic curve over a number field `F` and let `n` be a positive integer. Let
`L ⊇ F` be a number field that contains a primitive `n`-th root of unity and over which `G_L`
fixes every geometric `n`-torsion point; such fields exist (`exists_le_trivializing`). Let `s` be a
finite set of rational primes containing the prime divisors of `n` and the primes below the finite
places where the given equation does not have integral coefficients and unit discriminant, and let
`S_L` be the set of primes of `𝓞 L` above `s`. Let `p` be the least prime factor of `n`, with
`p = 1` for `n = 1`. If `#W[n] ≤ p ^ d`, this file proves

`#Sel_n(W/F) ≤ #W[n] ^ ([G_F : G_L] - 1) · #L⟮S_L, n⟯ ^ d`,

`#L⟮S_L, n⟯ ≤ n ^ (#S_L + r_L + 1) · #Cl(L)[n]`,

and the same bound for `n ^ rank W(F) · #W(F)[n] · #Ш(W/F)[n]`, where `[G_F : G_L] = [L : F]`
(`index_GKrel`) and `r_L` is the unit rank of `L`. Unlike `RationalTorsionBound.lean`, there is no
hypothesis on the torsion of `W` or on the roots of unity in `F`; for `L = F` the bound is the one
of `card_pointSelmerN_le`. The factor `n ^ rank W(F)` bounds the rank only for `n ≥ 2`.

## Main statements

* `exists_le_trivializing`: a number field `L ⊇ F` containing a primitive `n`-th root of unity on
  which `G_L` fixes `W[n]`.
* `card_pointSelmerN_le_of_le`, `card_pointSelmerN_le_of_le_pow`: the bounds displayed above.
* `pow_finrank_mul_card_mul_card_pointShaN_le_of_le`: the same bound for
  `n ^ rank W(F) · #W(F)[n] · #Ш(W/F)[n]`, via `card_pointSelmerN`.

Together, `exists_le_trivializing` and `card_pointSelmerN_le_of_le_pow` bound `#Sel_n(W/F)` for
every elliptic curve and every `n`.

## Proof

The Selmer classes are unramified outside `s` (`card_pointSelmerN_le_card_unramifiedOutside`) and
are counted by `card_unramifiedOutside_le_of_le` over `L`, with an embedding of `W[n]` into
`(ℤ/n)^ι` from `exists_injective_pi_zmod`; the characters of `L` of exponent `n` unramified outside
`s` inject into `L⟮S_L, n⟯` (`card_galChar_unramifiedOutside_le`). The field `L` is the fixed field
of the open subgroup of `G_F` fixing a primitive `n`-th root of unity and the finitely many points
of `W[n]` (`exists_GKrel_eq`); it is not constructed explicitly.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Lemma VIII.1.1.1 and its proof
  (the reduction to a finite Galois extension, whose kernel is bounded by maps `Gal(L/K) → E[m]`;
  `L/F` need not be Galois here) and the proof of Theorem X.4.2(b).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open NumberField IsDedekindDomain
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Transcendence
open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

attribute [local instance] qbAlg

section Curve

variable {F L : IntermediateField ℚ ℂ} [NumberField F] [NumberField L]

variable (F) in
/-- **A field trivializing the `n`-torsion.** For an elliptic curve `W` over a number field `F`
and a positive integer `n`, there is a number field `L ⊇ F` containing a primitive `n`-th root of
unity such that `G_L` fixes every geometric `n`-torsion point of `W`. -/
theorem exists_le_trivializing (W : WeierstrassCurve F) [W.IsElliptic] (n : ℕ) [NeZero n] :
    ∃ L : IntermediateField ℚ ℂ, ∃ _ : NumberField L, F ≤ L ∧
      (∃ ζ : L, IsPrimitiveRoot ζ n) ∧
      ∀ g ∈ GKrel F L, ∀ P : GeometricPoints W, n • P = 0 → pointGaloisMap W g P = P := by
  have : NeZero (n : qbar) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne n)⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot qbar n
  have : (W.toAffine⁄qbar).IsElliptic := inferInstanceAs (W.map (algebraMap F qbar)).IsElliptic
  have hfin : {P : GeometricPoints W | n • P = 0}.Finite :=
    finite_torsion_algebraicallyClosed (W.toAffine⁄qbar) (NeZero.ne n)
  -- the subgroup of `G_F` fixing `ω` and `W[n]`
  let U : Subgroup (GK F) :=
    { carrier := {g | (g : GQ) ω = ω ∧
        ∀ P : GeometricPoints W, n • P = 0 → pointGaloisMap W g P = P}
      mul_mem' := fun {a b} ha hb ↦ ⟨by rw [Subgroup.coe_mul, AlgEquiv.mul_apply, hb.1, ha.1],
        fun P hP ↦ by rw [pointGaloisMap_mul, hb.2 P hP, ha.2 P hP]⟩
      one_mem' := ⟨rfl, fun P _ ↦ pointGaloisMap_one W P⟩
      inv_mem' := fun {a} ha ↦ ⟨by
          conv_lhs => rw [← ha.1]
          rw [Subgroup.coe_inv, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply],
        fun P hP ↦ by
          conv_lhs => rw [← ha.2 P hP]
          rw [← pointGaloisMap_mul, inv_mul_cancel, pointGaloisMap_one]⟩ }
  have hω' : IsOpen {g : GK F | (g : GQ) ω = ω} := by
    have : IsLocallyConstant fun g : GK F ↦ (g : GQ) ω := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      exact (continuous_subtype_val.tendsto g).eventually
        (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic ω) (g : GQ))
    exact this.isOpen_fiber ω
  have hU : IsOpen (U : Set (GK F)) := by
    have hset : (U : Set (GK F)) = {g : GK F | (g : GQ) ω = ω} ∩
        ⋂ P ∈ {P : GeometricPoints W | n • P = 0}, {g : GK F | pointGaloisMap W g P = P} := by
      ext g
      simp only [U, Subgroup.coe_set_mk, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rfl
    rw [hset]
    exact hω'.inter (hfin.isOpen_biInter fun P _ ↦ (locallyConstant_pointOrbit W P).isOpen_fiber P)
  obtain ⟨L, hL, hFL, hLU⟩ := exists_GKrel_eq U hU
  refine ⟨L, hL, hFL, ?_, fun g hg ↦ (hLU.le hg).2⟩
  have hωL : ((ω : qbar) : ℂ) ∈ L := (forall_GK_apply_eq_iff L).mp fun g hg ↦
    (hLU.le (show (⟨g, GK_antitone hFL hg⟩ : GK F) ∈ GKrel F L from hg)).1
  refine ⟨⟨ω, hωL⟩, (IsPrimitiveRoot.map_iff_of_injective (f := inclAlg L)
    (inclAlg L).injective).mp ?_⟩
  rw [show inclAlg L ⟨ω, hωL⟩ = ω from Subtype.ext rfl]
  exact hω

variable (F) in
/-- **An explicit bound for the `n`-Selmer group of every elliptic curve.** Let `L ⊇ F` be a number
field containing a primitive `n`-th root of unity such that `G_L` fixes every geometric `n`-torsion
point of `W`, and let `s` be a finite set of primes containing the prime divisors of `n` such that
`W` has an integral good model at every finite place above a prime outside `s`. If
`#W[n] ≤ p ^ d` for the least prime factor `p` of `n`, then
`#Sel_n(W/F) ≤ #W[n] ^ ([G_F : G_L] - 1) · #L⟮S_L, n⟯ ^ d`, where `S_L` is the set of primes of
`𝓞 L` above `s` and `[G_F : G_L] = [L : F]`. -/
theorem card_pointSelmerN_le_of_le (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} [NeZero n]
    (h : F ≤ L) {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (htriv : ∀ g ∈ GKrel F L, ∀ P : GeometricPoints W, n • P = 0 → pointGaloisMap W g P = P)
    {s : Set Nat.Primes} (hs : s.Finite) (hn : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) {d : ℕ}
    (hd : Nat.card (WTorsion W n) ≤ n.minFac ^ d) :
    Nat.card (pointSelmerN F W n) ≤
      Nat.card (WTorsion W n) ^ ((GKrel F L).index - 1) *
        Nat.card (selmerGroup (R := 𝓞 L) (K := L) (S := {v : FinPlace L | v.resPrime ∈ s})
          (n := n)) ^ d := by
  have : Finite (WTorsion W n) := finite_wTorsion W (NeZero.ne n)
  have := finite_selmerGroup (K := L) (finite_setOf_resPrime_mem hs) (Nat.pos_of_neZero n)
  obtain ⟨ι, _, f, hf, hιd⟩ := exists_injective_pi_zmod (WTorsion W n) (n := n)
    (fun a ↦ Subtype.ext a.2) hd
  calc Nat.card (pointSelmerN F W n)
      ≤ Nat.card (unramifiedOutside (WTorsion W n) s) :=
        card_pointSelmerN_le_card_unramifiedOutside F W hs hn hW
    _ ≤ _ := card_unramifiedOutside_le_of_le _
        (repTorsion_locallyConstant (WModule W) n (locallyConstant_pointOrbit W)) h
        (fun g hg a ↦ Subtype.ext (htriv g hg a.val a.2)) f hf hs
    _ ≤ _ := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (card_galChar_unramifiedOutside_le hζ hs) _).trans
          (Nat.pow_le_pow_right Nat.card_pos hιd))

variable (F) in
/-- **An explicit bound for the `n`-Selmer group of every elliptic curve.** Under the hypotheses
of `card_pointSelmerN_le_of_le`,
`#Sel_n(W/F) ≤ #W[n] ^ ([G_F : G_L] - 1) · (n ^ (#S_L + r_L + 1) · #Cl(L)[n]) ^ d`, where `r_L`
is the unit rank of `L`. -/
theorem card_pointSelmerN_le_of_le_pow (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ}
    [NeZero n] (h : F ≤ L) {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (htriv : ∀ g ∈ GKrel F L, ∀ P : GeometricPoints W, n • P = 0 → pointGaloisMap W g P = P)
    {s : Set Nat.Primes} (hs : s.Finite) (hn : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) {d : ℕ}
    (hd : Nat.card (WTorsion W n) ≤ n.minFac ^ d) :
    Nat.card (pointSelmerN F W n) ≤
      Nat.card (WTorsion W n) ^ ((GKrel F L).index - 1) *
        (n ^ ({v : FinPlace L | v.resPrime ∈ s}.ncard + Units.rank L + 1) *
          Nat.card (powMonoidHom n : ClassGroup (𝓞 L) →* ClassGroup (𝓞 L)).ker) ^ d :=
  (card_pointSelmerN_le_of_le F W h hζ htriv hs hn hW hd).trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (card_selmerGroup_le (finite_setOf_resPrime_mem hs)
      (Nat.pos_of_neZero n)) d))

variable (F) in
/-- **An explicit bound for the rank and `Ш[n]` of every elliptic curve.** Under the hypotheses of
`card_pointSelmerN_le_of_le`, `n ^ rank W(F) · #W(F)[n] · #Ш(W/F)[n]` is at most
`#W[n] ^ ([G_F : G_L] - 1) · (n ^ (#S_L + r_L + 1) · #Cl(L)[n]) ^ d`. This bounds the rank only for
`n ≥ 2`. -/
theorem pow_finrank_mul_card_mul_card_pointShaN_le_of_le (W : WeierstrassCurve F)
    [W.IsElliptic] {n : ℕ} [NeZero n] (h : F ≤ L) {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (htriv : ∀ g ∈ GKrel F L, ∀ P : GeometricPoints W, n • P = 0 → pointGaloisMap W g P = P)
    {s : Set Nat.Primes} (hs : s.Finite) (hn : ∀ p : Nat.Primes, (p : ℕ) ∣ n → p ∈ s)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) {d : ℕ}
    (hd : Nat.card (WTorsion W n) ≤ n.minFac ^ d) :
    n ^ Module.finrank ℤ (BasePoints W) *
        Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker * Nat.card (pointShaN F W n) ≤
      Nat.card (WTorsion W n) ^ ((GKrel F L).index - 1) *
        (n ^ ({v : FinPlace L | v.resPrime ∈ s}.ncard + Units.rank L + 1) *
          Nat.card (powMonoidHom n : ClassGroup (𝓞 L) →* ClassGroup (𝓞 L)).ker) ^ d :=
  (card_pointSelmerN F W (NeZero.ne n)).symm.trans_le
    (card_pointSelmerN_le_of_le_pow F W h hζ htriv hs hn hW hd)

end Curve

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
