module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.MordellWeilCount
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer.RestrictedRamification
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Kummer.GeometricTorsion
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.FormalDiscTorsion
public import TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction.IntegralGoodModel
public import TruthMines.Core.NumberTheory.Arith.Place.Padic

/-!
# Finiteness of the `n`-Selmer group and of `Ш[n]`

Let `W` be an elliptic curve over a number field `F` and `n ≠ 0`. The classes of the Core
`n`-Selmer group `pointSelmerN F W n` are unramified outside a finite set of primes, and
`Sel_n(W/F)` and `Ш(W/F)[n]` are finite (Silverman, Theorem X.4.2(b)).

## Main statements

* `nativeRestriction_inertiaAt_eq_zero`: let `ι : ℚ̄ → ℚ̄_p` be an embedding with `p ∤ n` such
  that the given equation has integral coefficients and unit discriminant at the place of `F`
  defined by `ι`. Every class of `Sel_n(W/F)` restricts to zero on the inertia subgroup at `ι`.
* `pointSelmerN_le_unramifiedOutside`: `Sel_n(W/F)` consists of classes unramified outside any
  set of primes that contains the prime divisors of `n` and the primes below the places where
  the equation is not integral with unit discriminant.
* `finite_pointSelmerN`, `finite_pointShaN`: `Sel_n(W/F)` and `Ш(W/F)[n]` are finite.
* `pow_finrank_mul_card_ker_le_card_pointSelmerN_of_ne_zero`, `pow_finrank_le_card_pointSelmerN`:
  `n ^ r · #W(F)[n] ≤ #Sel_n(W/F)` and `n ^ r ≤ #Sel_n(W/F)` for the rank `r` of `W(F)`.

## Proof

Fix `ι` as above, let `v` be the place of `F` it defines and `F_v` its completion. The embedding
`F → ℚ̄_p` extends to an isometric embedding `F_v → ℚ̄_p`, which makes `ℚ̄_p` an algebraic
closure of `F_v`; let `Ψ : F̄_v ≃ ℚ̄_p` be an `F_v`-isomorphism. Let `j : ℚ̄ → F̄_v` be the
embedding of the Selmer package and choose `τ₀ ∈ G_F` with `ι ∘ τ₀ = Ψ ∘ j`.

Let `g` be in the inertia group at `ι` and `σ ∈ G_F` its restriction. Since `g` fixes `ι(F)`, it
fixes the image of `F_v`, so `h = Ψ⁻¹ g Ψ` lies in the absolute Galois group of `F_v`, and its
restriction to `ℚ̄` is `τ₀⁻¹ σ τ₀`. Let `z` be a cocycle of a Selmer class. The local condition at
`v` gives a point `b` over `F̄_v` with `j(z(τ₀⁻¹ σ τ₀)) = h b - b`. After applying `Ψ`, the point
`Ψ(j(z(τ₀⁻¹ σ τ₀)))` is `g P - P` for `P = Ψ b` and is killed by `n`, so it is zero by
`map_eq_self_of_nsmul_sub_eq_zero`. Hence `z(τ₀⁻¹ σ τ₀) = 0`, and the cocycle relation gives
`z(σ) = σ a - a` with `a = -z(τ₀)`, which does not depend on `σ`.

Finiteness then follows from `finite_unramifiedOutside`, `finite_wTorsion` and the finiteness
of the set of places where the equation is not integral with unit discriminant.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Theorem X.4.2(b) and
  Corollary X.4.4. Proposition VIII.1.5(b) is the analogous argument for the points of
  `[n]⁻¹ W(F)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer

open Module
open TruthMines.Core.NumberTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local (Qpbar GQp inertia integers mem_integers resQ
  resQ_apply exists_gq_comp resK mem_inertia_iff_norm norm_algHom_of_isAlgebraic)
open scoped TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction
  (map_eq_self_of_nsmul_sub_eq_zero)
open CategoryTheory groupCohomology WeierstrassCurve.Affine
open scoped Classical WeierstrassCurve.Affine

attribute [local instance] qbAlg

variable (F : IntermediateField ℚ ℂ) [NumberField F]

/-- The local condition of `Sel_n(W/F)` at a place `v`, read on a cocycle `z` of the class: the
image of `z` in the points over `F̄_v` is a coboundary. -/
private theorem exists_coboundary_of_mem_pointSelmerN (W : WeierstrassCurve F) [W.IsElliptic]
    {n : ℕ} {x : nativeH1 (WTorsion W n)} (hx : x ∈ pointSelmerN F W n) (v : Place F)
    (z : cocycles₁ (WTorsion W n))
    (hz : H1π _ z = (discreteH1Comparison _ (repTorsion_locallyConstant (WModule W) n
      (locallyConstant_pointOrbit W)) x).val) :
    ∃ b : (W.toAffine⁄(AlgebraicClosure v.Completion)).Point,
      ∀ h : Field.absoluteGaloisGroup v.Completion,
        Point.map (W' := W.toAffine) (placeQbarMap F v) (z (gkPlaceRestriction F v h)).val =
          Point.map (W' := W.toAffine) (absAutOver F v.Completion h).toAlgHom b - b := by
  have hmap : pointTorsionMap W n ≫ placePointH1Map F v W =
      _root_.ContinuousCohomology.map (gkPlaceRestriction F v)
        (discreteTopHom (placeTorsionCoeff F v W n ≫
          repTorsionInclusion (absPointRep F v.Completion W) n)) 1 := by
    rw [placeTorsionComm]
    unfold placeTorsionH1Map nativeCoeffMap
    rw [← _root_.ContinuousCohomology.map_comp]
    rfl
  have hxv : placePointH1Map F v W (pointTorsionMap W n x) = 0 := by
    change ∀ v : Place F, placePointH1Map F v W (pointTorsionMap W n x) = 0 at hx
    exact hx v
  rw [show placePointH1Map F v W (pointTorsionMap W n x) = _ from
    congrArg (fun f : nativeH1 (WTorsion W n) ⟶ nativeH1 (absPointRep F v.Completion W) ↦
      f x) hmap] at hxv
  obtain ⟨b, hb⟩ := (nativeH1_map_eq_zero_iff (gkPlaceRestriction F v)
    (placeTorsionCoeff F v W n ≫ repTorsionInclusion _ n) _
    (absPointRep_locallyConstant F v.Completion W) x z hz).mp hxv
  exact ⟨b, hb⟩

/-- **Selmer classes are unramified at good places prime to `n`.** Let `ι : ℚ̄ → ℚ̄_p` be an
embedding with `p ∤ n`, at whose place of `F` the given equation has integral coefficients and
unit discriminant. Every class of `Sel_n(W/F)` restricts to zero on the inertia subgroup at
`ι` (Silverman, Corollary X.4.4). -/
theorem nativeRestriction_inertiaAt_eq_zero (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ}
    {p : ℕ} [Fact p.Prime] (hpn : ¬p ∣ n) (ι : qbar →+* Qpbar p)
    (hW : integralGoodModelAt W (PPlace.ofHom p (ι.comp (inclAlg F))).place)
    {x : nativeH1 (WTorsion W n)} (hx : x ∈ pointSelmerN F W n) :
    nativeRestriction (WTorsion W n) (inertiaAt F ι) x = 0 := by
  obtain ⟨u, hu⟩ : ∃ u, PPlace.ofHom p (ι.comp (inclAlg F)) = u := ⟨_, rfl⟩
  rw [hu] at hW
  obtain ⟨h₁, h₂, h₃, h₄, h₆, hΔ⟩ := hW
  have hnorm (a : F) : ‖ι (inclAlg F a)‖ = u.place.abv a :=
    (PPlace.ofHom_eq_iff (ι.comp (inclAlg F)) u).mp hu a
  -- the completion embeds isometrically into `ℚ̄_p`, an algebraic closure of it
  let τ : u.place.Completion →ₐ[ℚ_[p]] Qpbar p := u.extension (ι.comp (inclAlg F)) hu
  have hτ (a : F) : τ (algebraMap F u.place.Completion a) = ι (inclAlg F a) :=
    u.extension_apply (ι.comp (inclAlg F)) hu a
  let : Algebra u.place.Completion (Qpbar p) := τ.toRingHom.toAlgebra
  let : Algebra F (Qpbar p) := (ι.comp (inclAlg F)).toAlgebra
  have : IsScalarTower F u.place.Completion (Qpbar p) :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (hτ a).symm
  have : IsScalarTower ℚ_[p] u.place.Completion (Qpbar p) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (τ.commutes r).symm
  have : IsAlgClosure u.place.Completion (Qpbar p) := ⟨inferInstance, .tower_top (K := ℚ_[p]) _⟩
  let Ψ : AlgebraicClosure u.place.Completion ≃ₐ[u.place.Completion] Qpbar p :=
    IsAlgClosure.equiv _ _ _
  let ΨF : AlgebraicClosure u.place.Completion →ₐ[F] Qpbar p := Ψ.toAlgHom.restrictScalars F
  -- a cocycle and the local condition at the place of `ι`
  have hA := repTorsion_locallyConstant (WModule W) n (locallyConstant_pointOrbit W)
  obtain ⟨z, -, hz⟩ := (mem_continuousClasses_iff _ _).mp (discreteH1Comparison _ hA x).2
  obtain ⟨b, hb⟩ := exists_coboundary_of_mem_pointSelmerN F W hx u.place z hz
  -- compare the two embeddings of `ℚ̄` into `ℚ̄_p`
  obtain ⟨τ₀, hτ₀⟩ :=
    exists_gq_comp ι (Ψ.toAlgHom.toRingHom.comp (placeQbarMap F u.place).toRingHom)
  have hτ₀' (y : qbar) : ι (τ₀ y) = Ψ (placeQbarMap F u.place y) := RingHom.congr_fun hτ₀ y
  have hτ₀K : τ₀ ∈ GK F := mem_GK_iff_alg.mpr fun a ↦ ι.injective (by
    rw [hτ₀']
    change Ψ (placeQbarMap F u.place (algebraMap F qbar a)) = ι (inclAlg F a)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply F u.place.Completion
      (AlgebraicClosure u.place.Completion), AlgEquiv.commutes]
    exact hτ a)
  let τ₀' : GK F := ⟨τ₀, hτ₀K⟩
  refine (nativeRestriction_eq_zero_iff _ hA _ x z hz).mpr ⟨-z τ₀', ?_⟩
  rintro ⟨σ, hσ⟩
  obtain ⟨g, hgI, rfl⟩ := Subgroup.mem_map.mp hσ
  have hgI' : (g : GQp p) ∈ inertia p := Subgroup.mem_subgroupOf.mp hgI
  have hgK : resQ ι g ∈ GK F := g.2
  -- `g` fixes the image of the completion, so it comes from the completion
  have hgτ (c : u.place.Completion) : g.1 (τ c) = τ c := by
    have e : g.1.toAlgHom.comp τ = τ := u.algHom_ext fun a ↦ by
      change g.1 (τ (algebraMap F _ a)) = τ (algebraMap F _ a)
      rw [hτ, ← resQ_apply ι g.1]
      exact congrArg ι (mem_GK_iff_alg.mp hgK a)
    exact AlgHom.congr_fun e c
  let gC : Qpbar p ≃ₐ[u.place.Completion] Qpbar p :=
    AlgEquiv.ofRingEquiv (f := g.1.toRingEquiv) hgτ
  let h : AlgebraicClosure u.place.Completion ≃ₐ[u.place.Completion]
      AlgebraicClosure u.place.Completion := (Ψ.trans gC).trans Ψ.symm
  have hh (w : AlgebraicClosure u.place.Completion) : Ψ (h w) = g.1 (Ψ w) :=
    Ψ.apply_symm_apply (gC (Ψ w))
  -- the restriction of `h` to `ℚ̄` is `τ₀⁻¹ σ τ₀`
  let ρ : GK F := gkPlaceRestriction F u.place h
  have hconj : τ₀' * ρ = resK F ι g * τ₀' := by
    refine Subtype.ext (AlgEquiv.ext fun y ↦ ι.injective ?_)
    have e := AlgHom.congr_fun (placeQbarMap_commutes F u.place h) y
    change placeQbarMap F u.place ((ρ : GQ) y) = h (placeQbarMap F u.place y) at e
    change ι (τ₀ ((ρ : GQ) y)) = ι (resQ ι g.1 (τ₀ y))
    rw [hτ₀', resQ_apply, hτ₀', ← hh, e]
  -- the Selmer condition and the inertia lemma make `z ρ` vanish
  have hzρ : z ρ = 0 := by
    let t : (W.toAffine⁄qbar).Point := (z ρ).val
    have hnz : n • t = 0 := (z ρ).2
    have hbρ : Point.map (W' := W.toAffine) (placeQbarMap F u.place) t =
        Point.map (W' := W.toAffine) (absAutOver F u.place.Completion h).toAlgHom b - b := hb h
    let gF : Qpbar p →ₐ[F] Qpbar p := gC.toAlgHom.restrictScalars F
    have hcomm : ΨF.comp (absAutOver F u.place.Completion h).toAlgHom = gF.comp ΨF :=
      AlgHom.ext fun w ↦ hh w
    have himg : Point.map (W' := W.toAffine) (ΨF.comp (placeQbarMap F u.place)) t =
        Point.map (W' := W.toAffine) gF (Point.map (W' := W.toAffine) ΨF b) -
          Point.map (W' := W.toAffine) ΨF b := by
      rw [← Point.map_map (W' := W.toAffine) (placeQbarMap F u.place) ΨF t, hbρ, map_sub,
        Point.map_map (W' := W.toAffine) (absAutOver F u.place.Completion h).toAlgHom ΨF b,
        hcomm, ← Point.map_map (W' := W.toAffine) ΨF gF b]
    have htor : n • (Point.map (W' := W.toAffine) gF (Point.map (W' := W.toAffine) ΨF b) -
        Point.map (W' := W.toAffine) ΨF b) = 0 := by
      rw [← himg, ← map_nsmul, hnz, map_zero]
    have hm : ‖(n : Qpbar p)‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] (Qpbar p)), norm_algebraMap',
        Padic.norm_natCast_eq_one_iff]
      exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpn
    have hlift (a : F) (ha : u.place.abv a ≤ 1) :
        ∃ r : integers (Qpbar p), algebraMap (integers (Qpbar p)) (Qpbar p) r =
          algebraMap F (Qpbar p) a :=
      ⟨⟨ι (inclAlg F a), mem_integers.mpr ((hnorm a).trans_le ha)⟩, rfl⟩
    have : (W.baseChange (Qpbar p)).IsIntegral (integers (Qpbar p)) :=
      WeierstrassCurve.isIntegral_of_exists_lift _ (hlift _ h₁) (hlift _ h₂) (hlift _ h₃)
        (hlift _ h₄) (hlift _ h₆)
    have hfix := map_eq_self_of_nsmul_sub_eq_zero (algebraMap (PadicAlgCl p) ℂ_[p])
      (PadicComplex.norm_extends p) W ((hnorm _).trans hΔ) gF
      (fun w ↦ norm_algHom_of_isAlgebraic g.1.toAlgHom (Algebra.IsAlgebraic.isAlgebraic w))
      (mem_inertia_iff_norm.mp hgI') hm htor
    rw [hfix, sub_self] at himg
    exact Subtype.ext (Point.map_injective (W' := W.toAffine) _ (himg.trans (map_zero _).symm))
  -- the cocycle relation
  have e₁ := (mem_cocycles₁_iff z).mp z.2 τ₀' ρ
  have e₂ := (mem_cocycles₁_iff z).mp z.2 (resK F ι g) τ₀'
  rw [hconj, hzρ, map_zero, zero_add] at e₁
  rw [e₁] at e₂
  change z (resK F ι g) = (WTorsion W n).ρ (resK F ι g) (-z τ₀') - -z τ₀'
  rw [map_neg, sub_neg_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq, add_comm]
  exact e₂.symm

/-- **`n`-Selmer classes are unramified outside a finite set.** If `s` contains every prime
dividing `n` and every prime below a finite place where the given equation does not have
integral coefficients and unit discriminant, every class of `Sel_n(W/F)` is unramified outside
`s` (Silverman, Corollary X.4.4). -/
theorem pointSelmerN_le_unramifiedOutside (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ}
    {s : Set Nat.Primes} (hn : ∀ p : Nat.Primes, p ∉ s → ¬(p : ℕ) ∣ n)
    (hW : ∀ w : FinPlace F, w.resPrime ∉ s → integralGoodModelAt W (Place.fin w)) :
    pointSelmerN F W n ≤ unramifiedOutside (WTorsion W n) s := by
  intro x hx p hp ι
  let w := PPlace.ofHom (p : ℕ) (ι.comp (inclAlg F))
  have hw : w.val.resPrime = p := Subtype.ext w.2
  exact nativeRestriction_inertiaAt_eq_zero F W (hn p hp) ι (hW w.val (by rwa [hw])) hx

/-- **Finiteness of the `n`-Selmer group** (Silverman, Theorem X.4.2(b)). -/
theorem finite_pointSelmerN (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    Finite (pointSelmerN F W n) := by
  let s : Set Nat.Primes := {p | (p : ℕ) ∣ n} ∪
    FinPlace.resPrime '' {w : FinPlace F | ¬integralGoodModelAt W (Place.fin w)}
  have hs : s.Finite := by
    refine .union ?_ ((Filter.eventually_cofinite.mp (integralGoodModelAt_eventually W)).image _)
    refine (n.divisors.finite_toSet.preimage Subtype.val_injective.injOn).subset fun p hp ↦ ?_
    exact Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hp, hn⟩)
  have hle := pointSelmerN_le_unramifiedOutside F W (s := s) (fun p hp hd ↦ hp (Or.inl hd))
    fun w hw ↦ Classical.byContradiction fun h ↦ hw (Or.inr ⟨w, h, rfl⟩)
  have : Finite (WTorsion W n) := finite_wTorsion W hn
  have := finite_unramifiedOutside (WTorsion W n)
    (repTorsion_locallyConstant (WModule W) n (locallyConstant_pointOrbit W)) hs
  exact Finite.of_injective _ (AddSubgroup.inclusion_injective hle)

/-- **Finiteness of `Ш(W/F)[n]`.** -/
theorem finite_pointShaN (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    Finite (pointShaN F W n) :=
  (finite_pointSelmerN_iff F W hn).mp (finite_pointSelmerN F W hn)

/-- **The `n`-descent bound.** For the rank `r` of `W(F)`, `n ^ r · #W(F)[n] ≤ #Sel_n(W/F)`. -/
theorem pow_finrank_mul_card_ker_le_card_pointSelmerN_of_ne_zero (W : WeierstrassCurve F)
    [W.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    n ^ finrank ℤ (BasePoints W) * Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker ≤
      Nat.card (pointSelmerN F W n) := by
  have := finite_pointSelmerN F W hn
  exact pow_finrank_mul_card_ker_le_card_pointSelmerN F W hn

/-- **The `n`-descent bound on the rank.** For the rank `r` of `W(F)`, `n ^ r ≤ #Sel_n(W/F)`. -/
theorem pow_finrank_le_card_pointSelmerN (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ}
    (hn : n ≠ 0) : n ^ finrank ℤ (BasePoints W) ≤ Nat.card (pointSelmerN F W n) := by
  have hker : 0 < Nat.card (nsmulAddMonoidHom (α := BasePoints W) n).ker :=
    Nat.card_pos_iff.mpr ⟨⟨⟨0, zero_mem _⟩⟩, finite_ker_nsmul (W.baseChange F) hn⟩
  exact (Nat.le_mul_of_pos_right _ hker).trans
    (pow_finrank_mul_card_ker_le_card_pointSelmerN_of_ne_zero F W hn)

end TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
