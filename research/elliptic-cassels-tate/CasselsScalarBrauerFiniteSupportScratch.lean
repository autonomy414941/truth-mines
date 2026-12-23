import CasselsRelativeBrauerCharacterLocalizationScratch
import CasselsUnramifiedPrereq
import CasselsCompletionUnitProjectionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsScalarBrauerFiniteSupportScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsRelativeBrauerCharacterLocalizationScratch CasselsRelativeBrauerDetectionScratch
open CasselsUnitInflationScratch CasselsCompletionUnitProjectionScratch
open CategoryTheory Rep groupCohomology Filter
open scoped Classical

variable {K W : Type} [Field K] [NumberField K] [Field W] [NumberField W]
variable [Algebra K W] [IsGalois K W]

section Generic

variable {G : Type} [Group G] {A B : Rep ℤ G}

/-- A cocycle all of whose values lie in a coefficient submodule lifts
as a cocycle there; vanishing of H² on the submodule then suffices. -/
theorem H2π_eq_zero_of_values_in_range
    (i : A ⟶ B) (hinj : Function.Injective i.hom) [Subsingleton (H2 A)]
    (z : cocycles₂ B) (hz : ∀ q, ∃ x : A, i.hom x = z q) : H2π B z = 0 := by
  let a (q : G × G) : A := (hz q).choose
  have ha (q : G × G) : i.hom (a q) = z q := (hz q).choose_spec
  have hd : a ∈ cocycles₂ A := (mem_cocycles₂_iff a).2 (by
    intro s t u
    apply hinj
    simp only [map_add,map_sub,hom_comm_apply,ha]
    exact (mem_cocycles₂_iff (show G × G → B from z)).1 z.prop s t u)
  let d : cocycles₂ A := ⟨a,hd⟩
  have hco : mapCocycles₂ (MonoidHom.id G) i d = z :=
    cocycles₂_ext (fun s t => ha (s,t))
  calc
    _ = H2π B (mapCocycles₂ (MonoidHom.id G) i d) := congrArg _ hco.symm
    _ = groupCohomology.map (MonoidHom.id G) i 2 (H2π A d) :=
      (H2π_comp_map_apply (MonoidHom.id G) i d).symm
    _ = _ := by rw [Subsingleton.elim (H2π A d) 0,map_zero]

end Generic

section Local

variable (w : FinPlace W)
private abbrev v := w.comap (algebraMap K W)

private abbrev over :=
  FinPlace.over (i := algebraMap K W) (w := w) rfl

set_option maxHeartbeats 85000 in
theorem unramified_class_zero_of_unit_cocycle (he : w.relE (algebraMap K W) = 1)
    (z : cocycles₂ (localRep (over (K := K) w)))
    (hu : ∀ s t, w.ord (show Additive (Place.fin w).Completionˣ from z (s,t)).toMul = 0) :
    H2π (localRep (over (K := K) w)) z = 0 := by
  let h := over (K := K) w
  let := Place.mapAlgebra (algebraMap K W) h
  let V := valuationUnitRep h
  let A := localRep h
  let i := valuationUnitIncl h
  have hi : Function.Injective i.hom := fun x y hxy =>
    Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul hxy))
  letI : Subsingleton (H2 V) := unramified_valuationUnit_H2_zero h he
  apply H2π_eq_zero_of_values_in_range i hi z
  intro q
  let t : Additive (Place.fin w).Completionˣ := z q
  have hm : t.toMul ∈ valuationUnits w := congrArg Multiplicative.ofAdd (hu q.1 q.2)
  exact ⟨Additive.ofMul (⟨t.toMul,hm⟩ : valuationUnits w),rfl⟩

end Local

set_option maxHeartbeats 115000 in
/-- An arbitrary relative scalar Brauer class is zero at every upper
finite completion except finitely many. The bound is derived from one
actual finite cocycle and the ramification set, not assumed. -/
theorem relativeLocalization_eventually_zero
    (x : H2 (Rep.ofAlgebraAutOnUnits K W)) :
    ∀ᶠ w : FinPlace W in cofinite, relativeBrauerLocalization (K := K) (Place.fin w) x = 0 := by
  refine H2_induction_on x (fun z => ?_)
  let A := Rep.ofAlgebraAutOnUnits K W
  let S : Finset Wˣ := Finset.univ.image (fun st : Gal(W/K) × Gal(W/K) =>
    (show Additive Wˣ from z st).toMul)
  have hGood : ∀ᶠ w : FinPlace W in cofinite, Good (K := K) S (Place.fin w) := by
    apply Set.Finite.of_finite_image ?_ (Place.fin_injective (K := W)).injOn
    exact (show {u : Place W | ¬ Good (K := K) S u}.Finite from good_eventually S).subset
      (by rintro u ⟨w, hw, rfl⟩; exact hw)
  filter_upwards [hGood] with w hw
  let h := over (K := K) w
  let := Place.mapAlgebra (algebraMap K W) h
  let f := placeAutToGlobal (K := K) (Place.fin w)
  let p := completionUnitCoeff (K := K) (Place.fin w)
  let d : cocycles₂ (localRep h) := mapCocycles₂ f p z
  have hd (s t : Gal((Place.fin w).Completion/(Place.fin (v (K := K) w)).Completion)) :
      w.ord (show Additive (Place.fin w).Completionˣ from d (s,t)).toMul = 0 := by
    let b : Wˣ := (show Additive Wˣ from z (f s,f t)).toMul
    have hb : b ∈ S := Finset.mem_image.mpr ⟨(f s,f t),Finset.mem_univ _,rfl⟩
    have hs : Idele.diag b (Place.fin w) ∈ (Place.fin w).subgroup := hw.2 b hb
    change w.ord (Idele.diag b (Place.fin w)) = 0
    rw [FinPlace.ord_eq_iff,neg_zero,zpow_zero]
    rw [Place.mem_subgroup_fin] at hs
    exact hs
  rw [relativeLocalization_eq_native_map]
  calc
    _ = H2π (localRep h) d := H2π_comp_map_apply f p z
    _ = _ := unramified_class_zero_of_unit_cocycle w hw.1 d hd

#print axioms unramified_class_zero_of_unit_cocycle
#print axioms relativeLocalization_eventually_zero

end CasselsScalarBrauerFiniteSupportScratch
