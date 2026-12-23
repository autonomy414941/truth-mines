import CasselsCompletionUnitProjectionScratch
import CasselsIdeleOrbitRetractionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsActualIdelePrimitiveFromOrbitsScratch

open TruthMines.Core.NumberTheory.Arith
open Filter
open CasselsCompletionUnitProjectionScratch CasselsIdeleOrbitRetractionScratch
open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L]
variable {A : Type} [CommGroup A] [MulDistribMulAction Gal(L/K) A]

private abbrev under (w : Place L) : Place K := w.comap (algebraMap K L)

private theorem smul_single_fixed_place (w : Place L) (g : Gal(L/K))
    (h : g • w = w) (x : w.Completionˣ) :
    g • Idele.single w x =
      Idele.single w (Place.mapUnits (Place.stabilizer_comap ⟨g,h⟩) x) := by
  apply Idele.ext
  intro u
  by_cases hu : u = w
  · subst u
    rw [Idele.smul_def,Idele.map_apply_of (Place.stabilizer_comap ⟨g,h⟩)]
    rw [Idele.single_same,Idele.single_same]
  · rw [Idele.smul_single]
    have he : u ≠ g • w := fun e => hu (e.trans h)
    rw [Idele.single_ne he,Idele.single_ne hu]

/-- A family of stabilizer-equivariant local evaluations of the
original rational units gives, after normalizing at good places, one
map into the actual idèles. The normalization preserves every
specified scalar, including all its Galois conjugates. -/
theorem exists_idele_evaluation
    (r : ∀ v : Place K, Place.Above (algebraMap K L) v)
    (b : ∀ v, A →* (r v).val.Completionˣ)
    (hStab : ∀ (v : Place K) (s : Gal(L/K)) (hs : s • (r v).val = (r v).val),
      ∀ a : A, Place.mapUnits (Place.stabilizer_comap ⟨s,hs⟩) (b v a) = b v (s • a))
    (i : Lˣ →* A) (hi : ∀ (g : Gal(L/K)) x, i (g • x) = g • i x)
    (hiLocal : ∀ (v : Place K) (x : Lˣ), b v (i x) = Idele.diag x (r v).val)
    (U : Finset Lˣ) :
    ∃ e : A →* Idele L,
      (∀ (g : Gal(L/K)) a, e (g • a) = g • e a) ∧
      ∀ x ∈ U, e (i x) = Idele.diag x := by
  letI := AlgEquiv.fintype K L
  let S := (Finset.univ.product U).image (fun p : Gal(L/K) × Lˣ => p.1 • p.2)
  let b' (v : Place K) := (projection (K := K) S (r v).val).comp (b v)
  have hStab' (v : Place K) (s : Gal(L/K)) (hs : s • (r v).val = (r v).val) (a : A) :
      s • Idele.single (r v).val (b' v a) = Idele.single (r v).val (b' v (s • a)) := by
    let w := (r v).val
    let h := Place.stabilizer_comap (K := K) (L := L) (w := w) ⟨s,hs⟩
    rw [smul_single_fixed_place w s hs]
    apply congrArg (Idele.single w)
    change Place.mapUnits h (projection (K := K) S w (b v a)) =
      projection (K := K) S w (b v (s • a))
    rw [← projection_equivariant S w s h,hStab v s hs]
  have hAll := (Place.eventually_above (algebraMap K L) (good_eventually (K := K) S))
  have hUnit : ∀ᶠ w : Place L in cofinite,
      ∀ a : A, b' (under w) a ∈ (r (under w)).val.subgroup := by
    filter_upwards [(Place.tendsto_comap (algebraMap K L)).eventually hAll] with w hw
    intro a
    exact projection_units_of_good S (r (under w)).val (hw (r (under w))) _
  have hT (w : Place L) : ∃ g : Gal(L/K), g • (r (under w)).val = w :=
    Place.exists_smul (r (under w)).property
  choose t ht using hT
  refine ⟨glue r b' t hUnit,glue_equivariant r b' t ht hStab' hUnit,?_⟩
  intro u hu
  refine glue_of_scalar r b' t ht hUnit i hi u ?_
  intro v g
  change projection (K := K) S (r v).val (b v (i (g • u))) = _
  rw [hiLocal]
  apply projection_preserves_scalar
  exact Finset.mem_image.mpr ⟨(g,u),Finset.mem_product.mpr ⟨Finset.mem_univ _,hu⟩,rfl⟩

#print axioms exists_idele_evaluation

end CasselsActualIdelePrimitiveFromOrbitsScratch
