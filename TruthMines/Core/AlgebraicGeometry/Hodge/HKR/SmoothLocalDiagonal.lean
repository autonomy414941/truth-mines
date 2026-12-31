module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ChartCovector
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.LocalizedLift
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.CovectorLocalExactness
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Positive exactness of the smooth diagonal on local coefficient rings

At a local coefficient ring over the diagonal, a genuine standard
étale polynomial chart supplies a known exact Koszul complex. Its
generator module is identified with the scalar-extended actual
Kähler differentials. The two covectors generate the same ideal, so
Nakayama's lemma identifies the complexes by their generators.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TensorProduct TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialHKR.Koszul

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild

universe u

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  (L : Type u) [CommRing L] [IsLocalRing L] [Algebra (Envelope R A) L]
  [Module.Flat (Envelope R A) L] [Algebra A L] [IsScalarTower A (Envelope R A) L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- At a local coefficient ring receiving the smooth diagonal, any
projective system of generators obtained from the actual Kähler module
has a positively exact Koszul complex. -/
theorem smoothLocalDiagonal_exact [Algebra.Smooth R A]
    (hI : Ideal.map (algebraMap (Envelope R A) L) (KaehlerDifferential.ideal R A) ≤
      IsLocalRing.maximalIdeal L)
    {V : Type u} [AddCommGroup V] [Module L V] [Module.Projective L V]
    (f : V →ₗ[L] L)
    (hf : LinearMap.range f =
      Ideal.map (algebraMap (Envelope R A) L) (KaehlerDifferential.ideal R A))
    (eV : V ≃ₗ[L] L ⊗[A] Ω[A⁄R]) (n : ℕ) :
    Function.Exact (contract f (n + 1)) (contract f n) := by
  let D := Envelope R A
  let I := KaehlerDifferential.ideal R A
  let J := I.map (algebraMap D L)
  let q := (IsLocalRing.maximalIdeal L).comap (algebraMap D L)
  let p := q.map (multiplication R A)
  have hq : I ≤ q := Ideal.map_le_iff_le_comap.mp hI
  let : q.IsPrime := Ideal.IsPrime.comap _
  have hμ := multiplication_surjective R A
  have hpq : p.comap (multiplication R A) = q := by
    dsimp only [p]
    rw [Ideal.comap_map_of_surjective _ hμ, ← RingHom.ker_eq_comap_bot, sup_eq_left]
    exact hq
  let : p.IsPrime := Ideal.map_isPrime_of_surjective hμ hq
  obtain ⟨a, ha, m, hPB, htower, heta⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := R) (p := p)
  let B := Localization.Away a
  let E := Envelope R B
  let P := PolynomialHKR.Poly R m
  let : Algebra P B := hPB
  let : IsScalarTower R P B := htower
  let : Algebra.IsStandardEtale P B := heta
  let dE : Algebra D E := envelopeExtension R A B
  let s : D := a ⊗ₜ[R] a
  let : IsLocalization.Away s E := envelope_isLocalization R A B a
  have hs : IsUnit (algebraMap D L s) := IsLocalRing.notMem_maximalIdeal.mp (by
    intro hs'
    have hh : multiplication R A s ∈ p := by
      change s ∈ p.comap (multiplication R A)
      rw [hpq]
      exact hs'
    have he : multiplication R A s = a * a := rfl
    rw [he] at hh
    exact ha ((‹p.IsPrime›.mem_or_mem hh).elim id id))
  let ρ : E →+* L := IsLocalization.Away.lift s hs
  let eL : Algebra E L := ρ.toAlgebra
  have hρ : ρ.comp (algebraMap D E) = algebraMap D L :=
    IsLocalization.Away.lift_comp s hs
  let : IsScalarTower D E L := IsScalarTower.of_algebraMap_eq' hρ.symm
  let : Module.Flat E L :=
    (Module.flat_iff_of_isLocalization E (Submonoid.powers s) L).mpr inferInstance
  have hE : (KaehlerDifferential.ideal R B).map ρ = J := by
    rw [← envelopeIdeal_map_away R A B a, Ideal.map_map]
    change I.map (ρ.comp (algebraMap D E)) = I.map (algebraMap D L)
    rw [hρ]
  obtain ⟨t, _, ht⟩ := exists_liftedEtaleDiagonal R P B
  have hunit : IsUnit (multiplication R B t) := liftedEtaleDiagonalUnit R P B t ht
  have htρ : IsUnit (ρ t) := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro ht'
    obtain ⟨u, hu⟩ := hunit
    obtain ⟨r, hr⟩ := multiplication_surjective R B (↑u⁻¹ : B)
    have htr : t * r - 1 ∈ KaehlerDifferential.ideal R B := by
      change multiplication R B (t * r - 1) = 0
      rw [map_sub, map_mul, map_one, ← hu, hr, Units.mul_inv, sub_self]
    have hb := hI (hE ▸ Ideal.mem_map_of_mem ρ htr)
    have hz : ρ (t * r) ∈ IsLocalRing.maximalIdeal L := by
      rw [map_mul]
      exact Ideal.mul_mem_right _ _ ht'
    have ho : (1 : L) ∈ IsLocalRing.maximalIdeal L := by
      convert Ideal.sub_mem _ hz hb using 1
      rw [map_sub, map_one, sub_sub_cancel]
    exact (inferInstance : (IsLocalRing.maximalIdeal L).IsMaximal).ne_top
      (Ideal.eq_top_of_isUnit_mem _ ho isUnit_one)
  let T := Localization.Away t
  let τ : T →+* L := IsLocalization.Away.lift t htρ
  let tL : Algebra T L := τ.toAlgebra
  have hτ : τ.comp (algebraMap E T) = ρ := IsLocalization.Away.lift_comp t htρ
  let : IsScalarTower E T L := IsScalarTower.of_algebraMap_eq' hτ.symm
  let : Module.Flat T L :=
    (Module.flat_iff_of_isLocalization T (Submonoid.powers t) L).mpr inferInstance
  let g₀ := localizedChartCovector R m B t
  let g := extendCovector L g₀
  have hg₀ : LinearMap.range g₀ = RingHom.ker (localizedMultiplication R P B t ht) :=
    range_of_covector_resolution _ _ (localizedChartResolution R m B t ht)
      (localizedChartKoszulIso R m B t ht)
  have hg : LinearMap.range g = J := by
    dsimp only [g]
    rw [range_extendCovector, hg₀]
    unfold localizedMultiplication
    rw [ker_away_lift, Ideal.map_map]
    change (KaehlerDifferential.ideal R B).map (τ.comp (algebraMap E T)) = J
    rw [hτ, hE]
  have hex (i : ℕ) : Function.Exact (contract g (i + 1)) (contract g i) :=
    exact_extendCovector g₀ i (exact_localizedChartCovector R m B t ht i)
  let bL : Algebra B L := (ρ.comp (algebraMap B E)).toAlgebra
  have hbTower : algebraMap A L = (algebraMap B L).comp (algebraMap A B) := by
    apply RingHom.ext
    intro x
    change algebraMap A L x = ρ (algebraMap A B x ⊗ₜ[R] (1 : B))
    rw [IsScalarTower.algebraMap_apply A D L]
    change algebraMap D L (x ⊗ₜ[R] 1) = _
    have he := RingHom.congr_fun hρ (x ⊗ₜ[R] (1 : A))
    change ρ (envelopeMap R A B (x ⊗ₜ[R] 1)) = _ at he
    rw [envelopeMap_tmul, map_one] at he
    exact he.symm
  let : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' hbTower
  let hform := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R A B
  let b := ((KaehlerDifferential.mvPolynomialBasis R (Fin m)).baseChange B).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R P B)
  let eW : (L ⊗[T] (Fin m → T)) ≃ₗ[L] (Fin m → L) := piScalarRight T L L (Fin m)
  let eForms : (L ⊗[A] Ω[A⁄R]) ≃ₗ[L] (L ⊗[B] Ω[B⁄R]) :=
    (AlgebraTensorModule.cancelBaseChange A B L L Ω[A⁄R]).symm.trans
      (AlgebraTensorModule.congr (LinearEquiv.refl L L) hform)
  let e : V ≃ₗ[L] L ⊗[T] (Fin m → T) :=
    eV.trans (eForms.trans ((b.baseChange L).equivFun.trans eW.symm))
  have hJ : J ≤ (⊥ : Ideal L).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    exact hI
  exact exact_contract_of_same_ideal J hJ f g hf hg e hex n

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
