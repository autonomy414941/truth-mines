/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Adele.Norm
public import TruthMines.Core.NumberTheory.Arith.Place.LocalGlobal

/-!
# Functorial adele ring maps and Galois descent

The ring version of the existing idelic functoriality uses the actual
restricted product and the native maps on completions. For finite Galois
number-field extensions, the fixed adele ring is exactly the base adele
ring: the local field fixed-point theorem at stabilizers and transitivity
on places supply compatible local coordinates; the finite set of bad
places descends under the place projection.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter NumberField Topology Set
open scoped RestrictedProduct

namespace TruthMines.Core.NumberTheory.Arith.Adele

variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M]

theorem map_mem_subring (i : K →+* L) {v : Place K} {w : Place L}
    (h : w.comap i = v) (x : v.Completion) :
    Place.map i h x ∈ w.subring ↔ x ∈ v.subring := by
  subst v
  rw [Place.mem_subring,Place.mem_subring,Place.isInf_comap,Place.norm_map]

/-- Covariant map of the existing restricted-product adele rings. -/
def mapRing (i : K →+* L) : Adele K →+* Adele L :=
  RestrictedProduct.mapAlongRingHom (fun v : Place K => v.Completion)
    (fun w : Place L => w.Completion) (Place.comap i) (Place.tendsto_comap i)
    (fun _ => Place.map i rfl)
    (.of_forall fun _ _ => (map_mem_subring i rfl _).mpr)

theorem mapRing_apply (i : K →+* L) (x : Adele K) (w : Place L) :
    mapRing i x w = Place.map i rfl (x (w.comap i)) := rfl

theorem mapRing_apply_of (i : K →+* L) {v : Place K} {w : Place L}
    (h : w.comap i = v) (x : Adele K) :
    mapRing i x w = Place.map i h (x v) := by subst v; rfl

/-- On ideles the new ring map is exactly the existing placewise
idele map. Both use the native map on the completion units. -/
@[simp] theorem mapRing_toAdele (i : K →+* L) (x : Idele K) :
    mapRing i (Idele.toAdele x) = Idele.toAdele (Idele.map i x) :=
  Adele.ext fun _ => rfl

/-- Compatibility with the existing equivalence between ideles and
units of the adele ring. -/
theorem units_mapRing (i : K →+* L) (x : Idele K) :
    Units.map (mapRing i).toMonoidHom (Idele.unitsEquiv x) =
      Idele.unitsEquiv (Idele.map i x) :=
  Units.ext (mapRing_toAdele i x)

theorem mapRing_injective (i : K →+* L) :
    Function.Injective (mapRing i) := by
  intro x y h
  apply Adele.ext
  intro v
  let w := Classical.ofNonempty (α := Place.Above i v)
  apply (Place.map i w.property).injective
  rw [← mapRing_apply_of i w.property, ← mapRing_apply_of i w.property, h]

theorem continuous_mapRing (i : K →+* L) : Continuous (mapRing i) :=
  RestrictedProduct.mapAlong_continuous (fun v : Place K => v.Completion)
    (fun w : Place L => w.Completion)
    (A₁ := fun v : Place K => v.subring) (A₂ := fun w : Place L => w.subring)
    (Place.comap i) (Place.tendsto_comap i) (fun _ => Place.map i rfl)
    (.of_forall fun _ _ => (map_mem_subring i rfl _).mpr)
    (fun _ => Place.continuous_map i rfl)

@[simp] theorem mapRing_algebraMap (i : K →+* L) (x : K) :
    mapRing i (algebraMap K (Adele K) x) = algebraMap L (Adele L) (i x) :=
  Adele.ext fun _w => Place.map_algebraMap i rfl x

@[simp] theorem mapRing_id : mapRing (RingHom.id K) = RingHom.id (Adele K) := by
  apply RingHom.ext
  intro x
  apply Adele.ext
  intro v
  rw [mapRing_apply_of _ v.comap_id,Place.map_id]
  rfl

theorem mapRing_comp (i : K →+* L) (j : L →+* M) :
    mapRing (j.comp i) = (mapRing j).comp (mapRing i) := by
  apply RingHom.ext
  intro x
  apply Adele.ext
  intro w
  rw [mapRing_apply_of _ (Place.comap_comp w j i),RingHom.comp_apply,mapRing_apply,mapRing_apply]
  exact Place.map_comp_apply i j rfl rfl _

/-- Actual topological ring isomorphism associated to a number-field isomorphism. -/
def mapRingEquiv (e : K ≃+* L) : Adele K ≃+* Adele L where
  __ := mapRing e.toRingHom
  invFun := mapRing e.symm.toRingHom
  left_inv x := by
    change ((mapRing e.symm.toRingHom).comp (mapRing e.toRingHom)) x = x
    rw [← mapRing_comp,show e.symm.toRingHom.comp e.toRingHom = RingHom.id K from
      RingHom.ext e.symm_apply_apply, mapRing_id]
    rfl
  right_inv x := by
    change ((mapRing e.toRingHom).comp (mapRing e.symm.toRingHom)) x = x
    rw [← mapRing_comp,show e.toRingHom.comp e.symm.toRingHom = RingHom.id L from
      RingHom.ext e.apply_symm_apply,mapRing_id]
    rfl

theorem continuous_mapRingEquiv (e : K ≃+* L) : Continuous (mapRingEquiv e) :=
  continuous_mapRing e.toRingHom

variable [Algebra K L]

/-- The Galois action on the actual adele ring. -/
def galRingAut : Gal(L/K) →* (Adele L ≃+* Adele L) where
  toFun σ := mapRingEquiv σ.toRingEquiv
  map_one' := by
    apply RingEquiv.ext
    intro x
    change mapRing (RingHom.id L) x = x
    rw [mapRing_id]
    rfl
  map_mul' σ τ := by
    apply RingEquiv.ext
    intro x
    exact DFunLike.congr_fun (mapRing_comp τ.toRingHom σ.toRingHom) x

omit [NumberField K] in
theorem galRingAut_apply (σ : Gal(L/K)) (x : Adele L) :
    galRingAut σ x = mapRing σ.toRingHom x := rfl

omit [NumberField K] in
/-- The Galois action restricts to the existing idelic action. -/
@[simp] theorem galRingAut_toAdele (σ : Gal(L/K)) (x : Idele L) :
    galRingAut σ (Idele.toAdele x) = Idele.toAdele (σ • x) :=
  mapRing_toAdele σ.toRingHom x

@[simp] theorem galRingAut_mapRing (σ : Gal(L/K)) (x : Adele K) :
    galRingAut σ (mapRing (algebraMap K L) x) = mapRing (algebraMap K L) x := by
  change ((mapRing σ.toRingHom).comp (mapRing (algebraMap K L))) x = _
  rw [← mapRing_comp,show σ.toRingHom.comp (algebraMap K L) = algebraMap K L from
    RingHom.ext σ.commutes]

section Descent

variable [IsGalois K L] (x : Adele L)
variable (hx : ∀ σ : Gal(L/K), galRingAut σ x = x)

include hx in
private theorem localFixed_lift (v : Place K) (w : Place.Above (algebraMap K L) v) :
    ∃ y : v.Completion, Place.map (algebraMap K L) w.property y = x w.val := by
  let := Place.mapAlgebra (algebraMap K L) w.property
  let := Place.mapAlgebra_finite (algebraMap K L) w.property
  let := Place.mapAlgebra_isGalois w.property
  change x w.val ∈ Set.range (algebraMap v.Completion w.val.Completion)
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F:=v.Completion) (x w.val)).mpr
  intro τ
  obtain ⟨g,rfl⟩ := (Place.stabilizerEquiv w.property).surjective τ
  rw [Place.stabilizerEquiv_apply]
  have he := congrArg (fun z : Adele L => z w.val) (hx g.val)
  rw [galRingAut_apply] at he
  change mapRing (g.val : L →+* L) x w.val = x w.val at he
  rw [mapRing_apply_of _ (Place.stabilizer_comap g)] at he
  exact he

/-- Descent of the actual adele ring through a finite Galois extension.
There is no restriction on archimedean types or splitting at finite places. -/
theorem mem_range_mapRing_iff_galFixed :
    x ∈ Set.range (mapRing (algebraMap K L)) ↔
      ∀ σ : Gal(L/K), galRingAut σ x = x := by
  classical
  constructor
  · rintro ⟨y,rfl⟩ σ
    exact galRingAut_mapRing σ y
  · intro hx
    let w (v : Place K) : Place.Above (algebraMap K L) v := Classical.ofNonempty
    choose y hy using fun v => localFixed_lift x hx v (w v)
    have hcoord (v : Place K) (z : Place.Above (algebraMap K L) v) :
        Place.map (algebraMap K L) z.property (y v) = x z.val := by
      obtain ⟨σ,hσ⟩ := MulAction.exists_smul_eq Gal(L/K) (w v) z
      have hz : z.val.comap σ.toRingHom = (w v).val :=
        (Place.smul_eq_iff σ (w v).val z.val).mp (congrArg Subtype.val hσ)
      have he := Place.map_comp_apply (algebraMap K L) σ.toRingHom (w v).property hz (y v)
      have hc : σ.toRingHom.comp (algebraMap K L) = algebraMap K L := RingHom.ext σ.commutes
      have hc' : Place.map (σ.toRingHom.comp (algebraMap K L))
          (Place.comap_comp_eq (w v).property hz) = Place.map (algebraMap K L) z.property :=
        Place.continuous_ringHom_ext (Place.continuous_map _ _) (Place.continuous_map _ _)
          (fun a => by simp only [Place.map_algebraMap,hc])
      rw [hc'] at he
      calc
        _ = Place.map σ.toRingHom hz (Place.map (algebraMap K L) (w v).property (y v)) := he
        _ = Place.map σ.toRingHom hz (x (w v).val) := by rw [hy v]
        _ = x z.val := by
          have h := congrArg (fun t : Adele L => t z.val) (hx σ)
          rwa [galRingAut_apply,mapRing_apply_of _ hz] at h
    have hbad : {z : Place L | x z ∉ (z.subring : Set z.Completion)}.Finite :=
      Filter.eventually_cofinite.mp (show ∀ᶠ z in Filter.cofinite, x z ∈ (z.subring : Set z.Completion) from x.property)
    have hfin : {v : Place K | y v ∉ (v.subring : Set v.Completion)}.Finite := by
      apply (hbad.image (Place.comap (algebraMap K L))).subset
      intro v hv
      refine ⟨(w v).val,?_,(w v).property⟩
      rw [Set.mem_ofPred_eq,← hy v]
      exact fun h => hv ((map_mem_subring _ (w v).property _).mp h)
    let yd : Adele K := ⟨y,Filter.eventually_cofinite.mpr hfin⟩
    refine ⟨yd,Adele.ext fun z => ?_⟩
    exact hcoord (z.comap (algebraMap K L)) ⟨z,rfl⟩

end Descent

end TruthMines.Core.NumberTheory.Arith.Adele
