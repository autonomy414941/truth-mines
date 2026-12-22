import CasselsH2FiniteFieldTowersScratch
import Mathlib.FieldTheory.Galois.IsGaloisGroup

open CategoryTheory Rep groupCohomology AlgEquiv
open CasselsH2FiniteFieldTowersScratch CasselsH2InflationCochainInjectiveScratch
open CasselsH2DescentCochainScratch CasselsH2MixedGaugeScratch

noncomputable section
set_option autoImplicit false

namespace CasselsNaturalFiniteUnitInflationScratch

attribute [local instance] CasselsH2FiniteFieldTowersScratch.finiteUnitAction

section AlgebraMap

variable {E L : Type} [Field E] [Field L] [Algebra E L]

abbrev unitMap : Additive Eˣ →ₗ[ℤ] Additive Lˣ :=
  (Units.map (algebraMap E L).toMonoidHom).toAdditive.toIntLinearMap

theorem unitMap_injective : Function.Injective (unitMap (E := E) (L := L)) := by
  intro a b hab
  apply Additive.toMul.injective
  exact Units.map_injective (algebraMap E L).injective (congrArg Additive.toMul hab)

end AlgebraMap

variable {K E L : Type} [Field K] [Field E] [Field L]
variable [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
variable [IsGalois K E]

abbrev restrictStage : Gal(L/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E

theorem unitMap_equivariant (s : Gal(L/K)) (a : Additive Eˣ) :
    unitMap (E := E) (L := L) ((restrictStage s : Gal(E/K)) • a) =
      s • unitMap a := by
  apply congrArg Additive.ofMul
  apply Units.ext
  exact s.restrictNormal_commutes E a.toMul.val

variable [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] in
/-- The native restriction kernel fixes exactly the units of the given
intermediate field, realized via its actual scalar-tower map. -/
theorem unitMap_surjective_to_fixed (b : Additive Lˣ)
    (hb : ∀ s : (restrictStage (K := K) (E := E) (L := L)).ker, s.val • b = b) :
    ∃ a : Additive Eˣ, unitMap a = b := by
  let : IsGalois E L := IsGalois.tower_top_of_isGalois K E L
  let sE (s : Gal(L/E)) : Gal(L/K) := s.restrictScalars K
  have hsE (s : Gal(L/E)) : sE s ∈ (restrictStage (K := K) (E := E) (L := L)).ker := by
    change restrictStage (sE s) = (1 : Gal(E/K))
    ext x
    apply (algebraMap E L).injective
    change algebraMap E L ((sE s).restrictNormal E x) = algebraMap E L x
    rw [AlgEquiv.restrictNormal_commutes]
    exact s.commutes x
  have hfix (s : Gal(L/E)) : s • b.toMul.val = b.toMul.val :=
    congrArg (fun x : Additive Lˣ => x.toMul.val) (hb ⟨sE s,hsE s⟩)
  obtain ⟨a,ha⟩ := Algebra.IsInvariant.isInvariant (A := E) (G := Gal(L/E)) b.toMul.val hfix
  have ha' : a ≠ 0 := by
    intro h
    exact b.toMul.ne_zero (ha.symm.trans (h ▸ map_zero _))
  refine ⟨Additive.ofMul (Units.mk0 a ha'),?_⟩
  apply congrArg Additive.ofMul
  apply Units.ext
  exact ha

/-- If the ordinary inflation of a finite-stage unit cocycle has a
primitive upstairs, its original native H² class was already zero. -/
theorem finite_unit_cocycle_zero_of_upstairs_primitive
    (z : cocycles₂ (Rep.ofAlgebraAutOnUnits K E))
    (a : Gal(L/K) → Additive Lˣ)
    (ha : ∀ s t, s • a t - a (s*t) + a s =
      unitMap (z (restrictStage s,restrictStage t))) :
    H2π (Rep.ofAlgebraAutOnUnits K E) z = 0 := by
  let q : Gal(L/K) →* Gal(E/K) := restrictStage
  let N := q.ker
  let ρ : Gal(L/K) ⧸ N →* Gal(E/K) := QuotientGroup.kerLift q
  have hρ (s : Gal(L/K)) : ρ (quotientMap N s) = q s := rfl
  have hq : Function.Surjective q :=
    AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) (E := L)
  let d (p : (Gal(L/K) ⧸ N) × (Gal(L/K) ⧸ N)) : Additive Lˣ :=
    unitMap (z (ρ p.1,ρ p.2))
  have hFixed (n : N) (x y : Gal(L/K) ⧸ N) : n.val • d (x,y) = d (x,y) := by
    let b : Additive Eˣ := z (ρ x,ρ y)
    have h := unitMap_equivariant (K := K) (L := L) n.val b
    have hn : q n.val = 1 := n.prop
    change unitMap (q n.val • b) = n.val • unitMap b at h
    rw [hn,one_smul] at h
    exact h.symm
  have hD (s t : Gal(L/K)) :
      delta a (s,t) = d (quotientMap N s,quotientMap N t) := ha s t
  obtain ⟨u,hu,hdu⟩ := descend_coboundary_witness N d hFixed a hD
    (hilbert90_of_fixedField N)
  let e : (Gal(L/K) ⧸ N) ≃* Gal(E/K) := QuotientGroup.quotientKerEquivOfSurjective q hq
  have he (s : Gal(L/K)) : e (quotientMap N s) = q s := rfl
  have hU (v : Gal(E/K)) : ∃ b : Additive Eˣ, unitMap b = u (e.symm v) :=
    unitMap_surjective_to_fixed (K := K) _ (fun n => hu n (e.symm v))
  let b (v : Gal(E/K)) : Additive Eˣ := (hU v).choose
  have hb (v : Gal(E/K)) : unitMap (b v) = u (e.symm v) := (hU v).choose_spec
  have hb' (s : Gal(L/K)) : unitMap (b (q s)) = u (quotientMap N s) := by
    rw [hb,← he,e.symm_apply_apply]
  apply (H2π_eq_zero_iff z).2
  apply (coboundariesOfIsCoboundary₂ (k := ℤ) (G := Gal(E/K)) (A := Additive Eˣ) ?_).prop
  refine ⟨b,fun s t => ?_⟩
  obtain ⟨s,rfl⟩ := hq s
  obtain ⟨t,rfl⟩ := hq t
  apply unitMap_injective (E := E) (L := L)
  change unitMap (q s • b (q t) - b (q s*q t) + b (q s)) = unitMap (z (q s,q t))
  rw [map_add,map_sub,unitMap_equivariant,← q.map_mul,hb',hb',hb']
  exact hdu s t

#print axioms finite_unit_cocycle_zero_of_upstairs_primitive

end CasselsNaturalFiniteUnitInflationScratch
