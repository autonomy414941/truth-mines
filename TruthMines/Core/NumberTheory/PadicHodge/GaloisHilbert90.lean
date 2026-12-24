module

public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

/-!
# Hilbert's Theorem 90 for continuous Galois cohomology

The coefficients are the discrete multiplicative group of a Galois extension
(not a finite quotient chosen in advance). A locally constant cocycle descends
to a finite Galois intermediate field by compactness of the Krull topology.
Mathlib's finite Hilbert 90 then supplies a coboundary.

Reference: Sharifi, *Group and Galois Cohomology*, Theorem 2.4.3.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open scoped Topology
open Filter IntermediateField InfiniteGalois groupCohomology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- The natural Galois action on each element of the extension is locally constant. -/
theorem galois_element_orbit_locallyConstant (a : L) :
    IsLocallyConstant (fun g : Gal(L/K) => g a) := by
  let M := FiniteGaloisIntermediateField.adjoin K ({a} : Set L)
  let aM : M := ⟨a, FiniteGaloisIntermediateField.subset_adjoin K _ (by simp)⟩
  have h : IsLocallyConstant (AlgEquiv.restrictNormalHom M.toIntermediateField :
      Gal(L/K) → Gal(M/K)) :=
    (IsLocallyConstant.iff_continuous _).2 (restrictNormalHom_continuous _)
  convert h.comp (fun g : Gal(M/K) => (g aM : L)) using 1
  ext g
  exact (AlgEquiv.restrictNormalHom_apply M.toIntermediateField g aM).symm

/-- The action on the actual group of units is locally constant. -/
theorem galois_unit_orbit_locallyConstant (a : Lˣ) :
    IsLocallyConstant (fun g : Gal(L/K) => g • a) := by
  apply IsLocallyConstant.desc (fun g : Gal(L/K) => g • a) Units.val
    (galois_element_orbit_locallyConstant a.val) Units.val_injective

/-- A continuous multiplicative cocycle on the full Galois group is a coboundary. -/
theorem continuous_hilbert90 (f : Gal(L/K) → Lˣ)
    (hloc : IsLocallyConstant f) (hf : IsMulCocycle₁ f) :
    IsMulCoboundary₁ f := by
  classical
  let S : Set L := Set.range (fun g => (f g : L))
  have hS : S.Finite := (hloc.comp (fun u : Lˣ => (u : L))).range_finite
  let : Finite S := hS
  have hneigh : f ⁻¹' {1} ∈ 𝓝 (1 : Gal(L/K)) :=
    (hloc.eventually_eq 1).mono fun g h => by
      simpa only [Set.mem_preimage, Set.mem_singleton_iff, map_one_of_isMulCocycle₁ hf] using h
  obtain ⟨N, hN⟩ := (krullTopology_mem_nhds_one_iff_of_isGalois (k := K) (K := L) _).1 hneigh
  let M := N ⊔ FiniteGaloisIntermediateField.adjoin K S
  let q : Gal(L/K) →* Gal(M/K) := AlgEquiv.restrictNormalHom M.toIntermediateField
  have hq : Function.Surjective q := AlgEquiv.restrictNormalHom_surjective _
  have hker : ∀ g, q g = 1 → f g = 1 := by
    intro g hg
    have hm : g ∈ M.fixingSubgroup := (FiniteGaloisIntermediateField.mem_fixingSubgroup_iff g M).2 hg
    exact hN (IntermediateField.fixingSubgroup_antitone (show N.toIntermediateField ≤
      M.toIntermediateField from le_sup_left (a := N) (b := FiniteGaloisIntermediateField.adjoin K S)) hm)
  have hfactor : ∀ g h, q g = q h → f g = f h := by
    intro g h he
    have hh : f (h⁻¹ * g) = 1 := hker _ (by simp [he])
    have e := hf h (h⁻¹ * g)
    simpa [hh] using e
  have hmem (g : Gal(L/K)) : (f g : L) ∈ M.toIntermediateField :=
    (show (FiniteGaloisIntermediateField.adjoin K S).toIntermediateField ≤
      M.toIntermediateField from le_sup_right (a := N) (b := FiniteGaloisIntermediateField.adjoin K S))
      (FiniteGaloisIntermediateField.subset_adjoin K S ⟨g,rfl⟩)
  let F : Gal(M/K) → Mˣ := fun g =>
    Units.mk0 ⟨(f (hq g).choose : L), hmem _⟩
      (fun h => (f (hq g).choose).ne_zero (congrArg Subtype.val h))
  have hF (g : Gal(L/K)) : ((F (q g) : M) : L) = f g :=
    congrArg Units.val (hfactor _ _ (hq (q g)).choose_spec)
  have hFc : IsMulCocycle₁ F := by
    intro g h
    obtain ⟨g,rfl⟩ := hq g
    obtain ⟨h,rfl⟩ := hq h
    apply Units.ext
    apply Subtype.ext
    change ((F (q g * q h) : M) : L) =
      (((q g) (F (q h) : M)) : L) * ((F (q g) : M) : L)
    rw [← map_mul q g h, hF]
    have hres : (((q g) (F (q h) : M)) : L) = g ((F (q h) : M) : L) :=
      AlgEquiv.restrictNormalHom_apply M.toIntermediateField g _
    rw [hres, hF, hF]
    exact congrArg Units.val (hf g h)
  obtain ⟨b,hb⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units F hFc
  let bL := Units.map M.toIntermediateField.val.toMonoidHom b
  refine ⟨bL, fun g => ?_⟩
  apply Units.ext
  have h := congrArg (fun x : Mˣ => ((x : M) : L)) (hb (q g))
  change M.toIntermediateField.val ((q g • b / b : Mˣ) : M) = _ at h
  simp only [Units.val_div_eq_div_val, AlgEquiv.smul_units_def, Units.coe_map,
    MonoidHom.coe_ofClass] at h
  change ((((q g) (b : M) / (b : M) : M)) : L) = _ at h
  rw [show (((q g) (b : M) / (b : M) : M) : L) =
       (((q g) (b : M)) : L) / ((b : M) : L) from
       IntermediateField.coe_div M.toIntermediateField ((q g) (b : M)) (b : M)] at h
  have hres : (((q g) (b : M)) : L) = g ((b : M) : L) :=
    AlgEquiv.restrictNormalHom_apply M.toIntermediateField g _
  rw [hres, hF] at h
  simp only [bL, Units.val_div_eq_div_val, AlgEquiv.smul_units_def, Units.coe_map,
    MonoidHom.coe_ofClass]
  exact h

/-- Orbit hypothesis for the native discrete cohomology comparison on the units. -/
theorem units_rep_orbit_locallyConstant (a : Rep.ofAlgebraAutOnUnits K L) :
    IsLocallyConstant (fun g : Gal(L/K) => (Rep.ofAlgebraAutOnUnits K L).ρ g a) :=
  galois_unit_orbit_locallyConstant a.toMul

/-- Continuous Hilbert 90 stated in Mathlib's actual continuous cohomology. -/
theorem nativeH1_units_eq_zero (x : nativeH1 (Rep.ofAlgebraAutOnUnits K L)) : x = 0 := by
  let e := discreteH1Comparison (Rep.ofAlgebraAutOnUnits K L) units_rep_orbit_locallyConstant
  apply e.injective
  rw [map_zero]
  obtain ⟨z,hz,he⟩ := (mem_continuousClasses_iff _ _).1 (e x).prop
  apply Subtype.ext
  rw [← he]
  apply (H1π_eq_zero_iff _).2
  exact (coboundariesOfIsMulCoboundary₁
    (continuous_hilbert90 (Additive.toMul ∘ z.val) (hz.comp Additive.toMul)
      (isMulCocycle₁_of_mem_cocycles₁ _ z.prop))).prop

end TruthMines.Core.NumberTheory.PadicHodge
