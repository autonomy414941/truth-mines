import CasselsUnramifiedPrereq
import TruthMines.Core.NumberTheory.Arith.CFT.FieldLocal
import Mathlib.Data.Fin.Tuple.Basic

open IntermediateField Filter
open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsInertiaSpreadScratch CasselsUnramifiedGlobalCoverScratch
open CasselsFiniteNativeGlueScratch CasselsUnitInflationScratch
open scoped Classical Topology

set_option autoImplicit false

noncomputable section
namespace CasselsUnramifiedModelScratch

variable (F : IntermediateField ℚ ℂ) [NumberField F]
variable {p : ℕ} [Fact p.Prime] {i : qbar →+* Qpbar p}
local notation "B" => Place.Completion (PPlace.place (pPlace F i))
local notation "A" => AlgebraicClosure B
local notation "G" => Field.absoluteGaloisGroup B

def transportAut (e : A ≃+* Qpbar p)
    (he : ∀ x : B, e (algebraMap B A x) = completionPadicEmbedding F i x) : G →* GQp p where
  toFun := padicClosureAut F (i := i) e he
  map_one' := by
    apply AlgEquiv.ext
    intro x
    change e (e.symm x) = x
    exact e.apply_symm_apply x
  map_mul' s t := by
    apply AlgEquiv.ext
    intro x
    change e (closureAut B s (closureAut B t (e.symm x))) =
      e (closureAut B s (e.symm (e (closureAut B t (e.symm x)))))
    rw [e.symm_apply_apply]

abbrev actualInertia (e : A ≃+* Qpbar p)
    (he : ∀ x : B, e (algebraMap B A x) = completionPadicEmbedding F i x) : Subgroup G :=
  (inertia p).comap (transportAut F (i := i) e he)

theorem lift_inertia (e : A ≃+* Qpbar p)
    (he : ∀ x : B, e (algebraMap B A x) = completionPadicEmbedding F i x)
    (hF : localField F i ≤ unram p) (g : GQp p) (hg : g ∈ inertia p) :
    ∃ s : G, s ∈ actualInertia F (i := i) e he ∧ transportAut F (i := i) e he s = g := by
  let s : G :=
    { toRingEquiv := (e.trans g.toRingEquiv).trans e.symm
      commutes' := by
        intro x
        change e.symm (g (e (algebraMap B A x))) = algebraMap B A x
        apply e.injective
        rw [e.apply_symm_apply,he]
        have hx : completionPadicEmbedding F i x ∈ unram p := hF (completionEquiv F i x).prop
        exact (mem_unram p).1 hx g hg }
  have hs : transportAut F (i := i) e he s = g := by
    apply AlgEquiv.ext
    intro x
    change e (e.symm (g (e (e.symm x)))) = g x
    rw [e.apply_symm_apply,e.apply_symm_apply]
  refine ⟨s,?_,hs⟩
  change transportAut F (i := i) e he s ∈ inertia p
  rw [hs]
  exact hg

theorem fixedField_mem_unram (e : A ≃+* Qpbar p)
    (he : ∀ x : B, e (algebraMap B A x) = completionPadicEmbedding F i x)
    (hF : localField F i ≤ unram p) (M : Subgroup G)
    (hI : actualInertia F (i := i) e he ≤ M) (x : IntermediateField.fixedField M) :
    e x.val ∈ unram p := by
  apply (mem_unram p).2
  intro g hg
  obtain ⟨s,hs,hsg⟩ := lift_inertia F (i := i) e he hF g hg
  have hx : ∀ g : Gal(A/B), g ∈ M → g x.val = x.val :=
    (IntermediateField.mem_fixedField_iff M x.val).1 x.prop
  have hsx := hx s (hI hs)
  rw [← hsg]
  change e (closureAut B s (e.symm (e x.val))) = e x.val
  rw [e.symm_apply_apply]
  exact congrArg e hsx

variable {L : IntermediateField ℚ ℂ} [NumberField L]

theorem placeAbove (hFL : F ≤ L) :
    (PPlace.place (pPlace L i)).comap (inc hFL) = PPlace.place (pPlace F i) :=
  congrArg PPlace.place (comap_pPlace i hFL)

theorem completionPadicEmbedding_norm (x : B) :
    ‖completionPadicEmbedding F i x‖ = ‖x‖ := norm_completionEquiv F i x

theorem completionPadicEmbedding_on_base (x : F) :
    completionPadicEmbedding F i (algebraMap F B x) = i (inclQbar F x) :=
  (congrArg (fun y : localField F i => y.val) (completionEquiv_apply F i x)).trans
    (coe_toLocal F i x)

theorem completionPadicEmbedding_compat (hFL : F ≤ L) (x : B) :
    completionPadicEmbedding L i (Place.map (inc hFL) (placeAbove F (i := i) hFL) x) =
      completionPadicEmbedding F i x := by
  have hcF : Continuous (completionPadicEmbedding F i) :=
    (isometry_algHom (completionPadicEmbedding F i)).continuous
  have hcL : Continuous (completionPadicEmbedding L i) :=
    (isometry_algHom (completionPadicEmbedding L i)).continuous
  have hcM : Continuous (Place.map (inc hFL) (placeAbove F (i := i) hFL)) :=
    Place.continuous_map _ _
  refine (pPlace F i).place.denseRange_algebraMap.induction_on
    (p := fun z => completionPadicEmbedding L i (Place.map (inc hFL)
      (placeAbove F (i := i) hFL) z) = completionPadicEmbedding F i z) x
    (isClosed_eq (hcL.comp hcM) hcF) ?_
  intro z
  rw [Place.map_algebraMap,completionPadicEmbedding_on_base,completionPadicEmbedding_on_base]
  apply congrArg i
  apply Subtype.ext
  rw [coe_inclQbar,coe_inclQbar]
  rfl

/-- The actual completion of the global extension in the chosen local closure. -/
def closureCompletion (e : A ≃+* Qpbar p)
    (he : ∀ x : B, e (algebraMap B A x) = completionPadicEmbedding F i x)
    (hFL : F ≤ L) :
    letI := Place.mapAlgebra _ (placeAbove F (i := i) hFL)
    (PPlace.place (pPlace L i)).Completion →ₐ[B] A := by
  let h := placeAbove F (i := i) hFL
  let := Place.mapAlgebra _ h
  refine { toRingHom := e.symm.toRingHom.comp (completionPadicEmbedding L i).toRingHom
           commutes' := ?_ }
  intro x
  apply e.injective
  change e (e.symm (completionPadicEmbedding L i (Place.map (inc hFL) h x))) =
    e (algebraMap B A x)
  rw [e.apply_symm_apply,he]
  exact completionPadicEmbedding_compat F hFL x

theorem closureCompletion_range (e : A ≃+* Qpbar p)
    (he : ∀ x : B, e (algebraMap B A x) = completionPadicEmbedding F i x)
    (hFL : F ≤ L) (x : A) :
    letI := Place.mapAlgebra _ (placeAbove F (i := i) hFL)
    x ∈ Set.range (closureCompletion F (i := i) e he hFL) ↔ e x ∈ localField L i := by
  let := Place.mapAlgebra _ (placeAbove F (i := i) hFL)
  constructor
  · rintro ⟨y,rfl⟩
    change e (e.symm (completionPadicEmbedding L i y)) ∈ localField L i
    rw [e.apply_symm_apply]
    exact (completionEquiv L i y).prop
  · intro hx
    obtain ⟨y,hy⟩ := (completionEquiv L i).surjective ⟨e x,hx⟩
    refine ⟨y,e.injective ?_⟩
    change e (e.symm (completionPadicEmbedding L i y)) = e x
    rw [e.apply_symm_apply]
    exact congrArg Subtype.val hy

theorem relE_eq_one_of_cover (hFL : F ≤ L) (hU : localField L i ≤ unram p) :
    (finPlace L i).relE (inc hFL) = 1 := by
  apply (inertiaAt_le_GKrel_iff hFL i).mp
  intro σ hσ
  obtain ⟨g,hg,rfl⟩ := hσ
  apply (localField_le_unram L i).mp hU
  exact hg

/-- The fixed field of an open argument subgroup and a finite set of
unramified values fit inside one actual unramified global completion. -/
theorem finite_model (e : A ≃+* Qpbar p)
    (he : ∀ x : B, e (algebraMap B A x) = completionPadicEmbedding F i x)
    (hF : localField F i ≤ unram p) (M : Subgroup G)
    (hMo : IsOpen (M : Set G)) (hI : actualInertia F (i := i) e he ≤ M)
    (S : Set A) (hS : S.Finite) (hV : ∀ x ∈ S, e x ∈ unram p) :
    ∃ L : IntermediateField ℚ ℂ, ∃ hL : NumberField L, ∃ hFL : F ≤ L,
      (letI := incAlg hFL; IsGalois F L) ∧
      (letI := hL; localField L i ≤ unram p ∧
        (∀ x : IntermediateField.fixedField M, e x.val ∈ localField L i) ∧
        ∀ x ∈ S, e x ∈ localField L i) := by
  let : IsGalois B A := ⟨⟩
  let E := IntermediateField.fixedField M
  have hFix : E.fixingSubgroup = M :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨M, M.isClosed_of_isOpen hMo⟩
  let : FiniteDimensional B E := (InfiniteGalois.isOpen_iff_finite E).1 (hFix.symm ▸ hMo)
  let b := Module.finBasis B E
  let J := Set.range (fun n => e (b n).val) ∪ e '' S
  have hJ : J.Finite := (Set.finite_range _).union (hS.image _)
  have hJu : J ⊆ unram p := by
    rintro z (⟨n,rfl⟩|⟨x,hx,rfl⟩)
    · exact fixedField_mem_unram F (i := i) e he hF M hI (b n)
    · exact hV x hx
  obtain ⟨L,hL,hFL,hLG,hLu,hJc⟩ :=
    finite_unramified_elements_global_cover F i hF hJ hJu
  let : NumberField L := hL
  refine ⟨L,hL,hFL,hLG,hLu,?_,fun x hx => hJc (Or.inr ⟨x,hx,rfl⟩)⟩
  intro x
  let q := e.toRingHom.comp E.val.toRingHom
  have hb := congrArg q (b.sum_repr x)
  rw [map_sum] at hb
  change (∑ n, q ((b.repr x n : B) • b n)) = e x.val at hb
  rw [← hb]
  refine (localField L i).sum_mem (fun n _ => ?_)
  rw [Algebra.smul_def,map_mul]
  apply (localField L i).mul_mem
  · change e (algebraMap B A (b.repr x n)) ∈ localField L i
    rw [he,← completionPadicEmbedding_compat F hFL]
    exact (completionEquiv L i _).prop
  · exact hJc (Or.inl ⟨n,rfl⟩)

#print axioms finite_model
#print axioms closureCompletion_range
#print axioms relE_eq_one_of_cover

end CasselsUnramifiedModelScratch
