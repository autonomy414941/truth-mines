/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Category.BddDistLat
public import Mathlib.Order.Category.FinBddDistLat
public import Mathlib.Order.Category.FinPartOrd
public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.Hom.Basic
public import Mathlib.Topology.Order.Priestley
import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Sets.Order
public import TruthMines.Core.Order.PriestleyStoneDuality.PrimeIdeal

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Order.PriestleyStoneDuality

/-!
# Priestley Duality and Functorial Birkhoff Duality

This module establishes **Priestley Duality** between the category of bounded distributive
lattices and the category of compact Priestley spaces (H. A. Priestley, 1970, 1972;
Davey & Priestley, *Introduction to Lattices and Order*, 2nd ed., Ch. 11 Ch. 11), together
with its specialization to finite structures, **Functorial Birkhoff Duality**
(G. Birkhoff, 1937; extending the object-level `Mathlib.Order.Birkhoff` to full categorical
equivalence):

- `PriestleySpec L`: the Priestley spectrum of a bounded distributive lattice `L`, carrying the
  pointwise partial order and the subspace topology induced from `L → Bool`, proved to be compact,
  Hausdorff, and a `PriestleySpace`.
- `priestleyRepIso`: **Priestley's Representation Theorem** `L ≃o ClopenUpperSet (PriestleySpec L)`.
- `PriestleyCat`: the category of compact Priestley spaces and `ContinuousOrderHom` morphisms.
- `priestleySpaceHomeo`, `priestleySpaceOrderIso`, `priestleySpaceIso`: reconstruction of any
  compact Priestley space `X` as `PriestleySpec (ClopenUpperSet X)`.
- `priestleyDuality : BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u}`: full categorical Priestley duality.
- `birkhoffDuality : FinBddDistLat.{u}ᵒᵖ ≌ FinPartOrd.{u}`: full categorical Birkhoff duality.
-/

open CategoryTheory TopologicalSpace

universe u

private lemma bool_eq_true_and_false_of_not_le {x y : Bool} (h : ¬ x ≤ y) :
    x = true ∧ y = false := by
  cases x <;> cases y <;> simp_all

section ClopenUpperDistrib

/-- Scoped `DistribLattice` instance on `ClopenUpperSet α`, inheriting
distributivity from `Set α` without adding a global orphan instance. -/
scoped instance instDistribLatticeClopenUpperSet {α : Type*} [TopologicalSpace α] [LE α] :
    DistribLattice (ClopenUpperSet α) :=
  { (inferInstance : Lattice (ClopenUpperSet α)) with
    le_sup_inf := fun s t u x hx => by
      change x ∈ ((s : Set α) ∪ (t : Set α)) ∩ ((s : Set α) ∪ (u : Set α)) at hx
      change x ∈ (s : Set α) ∪ ((t : Set α) ∩ (u : Set α))
      rcases hx with ⟨hs | ht, hs' | hu⟩
      · exact Or.inl hs
      · exact Or.inl hs
      · exact Or.inl hs'
      · exact Or.inr ⟨ht, hu⟩ }

end ClopenUpperDistrib

section PriestleySpec

/-- The Priestley spectrum of a bounded distributive lattice `L`, whose points are bounded
lattice homomorphisms `L → Bool` (equivalently prime ideal/filter pairs of `L`). -/
@[ext]
structure PriestleySpec (L : Type u) [DistribLattice L] [BoundedOrder L] where
  /-- The underlying bounded lattice homomorphism `L → Bool`. -/
  toHom : BoundedLatticeHom L Bool

variable {L : Type u} [DistribLattice L] [BoundedOrder L]

/-- Evaluation coercion from `PriestleySpec L` to `L → Bool`. -/
def PriestleySpec.toFun (p : PriestleySpec L) : L → Bool := p.toHom

theorem PriestleySpec.toFun_injective : Function.Injective (PriestleySpec.toFun (L := L)) := by
  intro p q h
  ext a
  exact congrFun h a

instance : PartialOrder (PriestleySpec L) :=
  PartialOrder.lift PriestleySpec.toFun PriestleySpec.toFun_injective

theorem PriestleySpec.le_iff {p q : PriestleySpec L} :
    p ≤ q ↔ ∀ a : L, p.toHom a ≤ q.toHom a :=
  Iff.rfl

instance : TopologicalSpace (PriestleySpec L) :=
  TopologicalSpace.induced PriestleySpec.toFun inferInstance

theorem PriestleySpec.isInducing_toFun :
    Topology.IsInducing (PriestleySpec.toFun (L := L)) :=
  ⟨rfl⟩

theorem PriestleySpec.isEmbedding_toFun :
    Topology.IsEmbedding (PriestleySpec.toFun (L := L)) :=
  ⟨PriestleySpec.isInducing_toFun, PriestleySpec.toFun_injective⟩

theorem PriestleySpec.continuous_eval (a : L) :
    Continuous (fun p : PriestleySpec L => p.toHom a) :=
  (continuous_apply a).comp continuous_induced_dom

theorem PriestleySpec.isClosed_range_toFun :
    IsClosed (Set.range (PriestleySpec.toFun (L := L))) := by
  have hrange :
      Set.range (PriestleySpec.toFun (L := L)) =
        {g : L → Bool | g ⊥ = false} ∩
        {g : L → Bool | g ⊤ = true} ∩
        (⋂ a : L, ⋂ b : L, {g : L → Bool | g (a ⊔ b) = (g a ⊔ g b)}) ∩
        (⋂ a : L, ⋂ b : L, {g : L → Bool | g (a ⊓ b) = (g a ⊓ g b)}) := by
    ext g
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨⟨⟨map_bot p.toHom, map_top p.toHom⟩,
        fun a b => map_sup p.toHom a b⟩,
        fun a b => map_inf p.toHom a b⟩
    · rintro ⟨⟨⟨hbot, htop⟩, hsup⟩, hinf⟩
      exact ⟨⟨{
        toFun := g
        map_sup' := hsup
        map_inf' := hinf
        map_top' := htop
        map_bot' := hbot }⟩, rfl⟩
  rw [hrange]
  refine (((isClosed_eq (continuous_apply ⊥) continuous_const).inter
    (isClosed_eq (continuous_apply ⊤) continuous_const)).inter ?_).inter ?_
  · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    have hcont : Continuous (fun g : L → Bool => g a ⊔ g b) := by
      change Continuous ((fun xy : Bool × Bool => xy.1 ⊔ xy.2) ∘
        fun g : L → Bool => (g a, g b))
      exact continuous_of_discreteTopology.comp
        ((continuous_apply a).prodMk (continuous_apply b))
    exact isClosed_eq (continuous_apply (a ⊔ b)) hcont
  · refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    have hcont : Continuous (fun g : L → Bool => g a ⊓ g b) := by
      change Continuous ((fun xy : Bool × Bool => xy.1 ⊓ xy.2) ∘
        fun g : L → Bool => (g a, g b))
      exact continuous_of_discreteTopology.comp
        ((continuous_apply a).prodMk (continuous_apply b))
    exact isClosed_eq (continuous_apply (a ⊓ b)) hcont

theorem PriestleySpec.isClosedEmbedding_toFun :
    Topology.IsClosedEmbedding (PriestleySpec.toFun (L := L)) :=
  ⟨PriestleySpec.isEmbedding_toFun, PriestleySpec.isClosed_range_toFun⟩

instance : CompactSpace (PriestleySpec L) :=
  PriestleySpec.isClosedEmbedding_toFun.compactSpace

instance : T2Space (PriestleySpec L) :=
  PriestleySpec.isEmbedding_toFun.t2Space

/-- The canonical clopen upper set `{p | p.toHom a = true}` of `PriestleySpec L` associated with
`a : L`. -/
def evalClopenUpper (a : L) : ClopenUpperSet (PriestleySpec L) where
  carrier := {p : PriestleySpec L | p.toHom a = true}
  isClopen' := (isClopen_discrete ({true} : Set Bool)).preimage (PriestleySpec.continuous_eval a)
  upper' := fun p q hpq hp => by
    have hle : p.toHom a ≤ q.toHom a := hpq a
    change p.toHom a = true at hp
    change q.toHom a = true
    rw [hp] at hle
    exact top_le_iff.mp hle

@[simp]
theorem mem_evalClopenUpper (a : L) (p : PriestleySpec L) :
    p ∈ evalClopenUpper a ↔ p.toHom a = true :=
  Iff.rfl

instance : PriestleySpace (PriestleySpec L) where
  priestley {p q} hnot := by
    rw [PriestleySpec.le_iff] at hnot
    have hex : ∃ a : L, ¬ p.toHom a ≤ q.toHom a := Classical.not_forall.mp hnot
    obtain ⟨a, ha⟩ := hex
    obtain ⟨hpa, hqa⟩ := bool_eq_true_and_false_of_not_le ha
    refine ⟨evalClopenUpper a, (evalClopenUpper a).isClopen, (evalClopenUpper a).upper, hpa, ?_⟩
    change q.toHom a ≠ true
    rw [hqa]
    decide

/-- The Priestley representation homomorphism `L → ClopenUpperSet (PriestleySpec L)`. -/
def priestleyRepHom (L : Type u) [DistribLattice L] [BoundedOrder L] :
    BoundedLatticeHom L (ClopenUpperSet (PriestleySpec L)) where
  toFun := evalClopenUpper
  map_sup' a b := by
    ext p
    simp only [ClopenUpperSet.coe_sup, Set.mem_union, SetLike.mem_coe, mem_evalClopenUpper,
      map_sup]
    cases p.toHom a <;> cases p.toHom b <;> decide
  map_inf' a b := by
    ext p
    simp only [ClopenUpperSet.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, mem_evalClopenUpper,
      map_inf]
    cases p.toHom a <;> cases p.toHom b <;> decide
  map_top' := by
    ext p
    simp [map_top]
  map_bot' := by
    ext p
    simp [map_bot]

@[simp]
theorem priestleyRepHom_apply (a : L) : priestleyRepHom L a = evalClopenUpper a :=
  rfl

theorem priestleyRepHom_le_iff {a b : L} :
    priestleyRepHom L a ≤ priestleyRepHom L b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hnot
    obtain ⟨f, hfa, hfb⟩ := exists_boolHom_of_not_le hnot
    have hmem : (⟨f⟩ : PriestleySpec L) ∈ evalClopenUpper b := h hfa
    change f b = true at hmem
    rw [hfb] at hmem
    exact Bool.false_ne_true hmem
  · intro hab p hp
    have hle : p.toHom a ≤ p.toHom b := OrderHomClass.monotone p.toHom hab
    change p.toHom a = true at hp
    change p.toHom b = true
    rw [hp] at hle
    exact top_le_iff.mp hle

private lemma mem_evalClopenUpper_finset_inf {ι : Type*} (s : Finset ι) (f : ι → L)
    (p : PriestleySpec L) :
    p ∈ evalClopenUpper (s.inf f) ↔ ∀ i ∈ s, p ∈ evalClopenUpper (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty, Finset.notMem_empty, false_implies, implies_true, iff_true]
    exact map_top p.toHom
  | insert a t hat ih =>
    rw [Finset.inf_insert]
    have hinf : evalClopenUpper (f a ⊓ t.inf f) =
        evalClopenUpper (f a) ⊓ evalClopenUpper (t.inf f) :=
      (priestleyRepHom L).map_inf' (f a) (t.inf f)
    rw [hinf]
    change p ∈ (evalClopenUpper (f a) : Set (PriestleySpec L)) ∩
        (evalClopenUpper (t.inf f) : Set (PriestleySpec L)) ↔ _
    rw [Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe, ih]
    simp

private lemma mem_evalClopenUpper_finset_sup {ι : Type*} (s : Finset ι) (f : ι → L)
    (p : PriestleySpec L) :
    p ∈ evalClopenUpper (s.sup f) ↔ ∃ i ∈ s, p ∈ evalClopenUpper (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty, Finset.notMem_empty, false_and, exists_false, iff_false]
    change p.toHom ⊥ ≠ true
    rw [map_bot p.toHom]
    decide
  | insert a t hat ih =>
    rw [Finset.sup_insert]
    have hsup : evalClopenUpper (f a ⊔ t.sup f) =
        evalClopenUpper (f a) ⊔ evalClopenUpper (t.sup f) :=
      (priestleyRepHom L).map_sup' (f a) (t.sup f)
    rw [hsup]
    change p ∈ (evalClopenUpper (f a) : Set (PriestleySpec L)) ∪
        (evalClopenUpper (t.sup f) : Set (PriestleySpec L)) ↔ _
    rw [Set.mem_union, SetLike.mem_coe, SetLike.mem_coe, ih]
    simp

theorem priestleyRepHom_surjective (L : Type u) [DistribLattice L] [BoundedOrder L] :
    Function.Surjective (priestleyRepHom L) := by
  intro U
  have hpoint : ∀ x ∈ (U : Set (PriestleySpec L)),
      ∃ a : L, x ∈ evalClopenUpper a ∧ (evalClopenUpper a : Set (PriestleySpec L)) ⊆ U := by
    intro x hxU
    have hcover : (U : Set (PriestleySpec L))ᶜ ⊆
        ⋃ a : {a : L // x ∈ evalClopenUpper a}, (evalClopenUpper a.1 : Set (PriestleySpec L))ᶜ := by
      intro y hyUc
      have hnotle : ¬ x ≤ y := fun hxy => hyUc (U.upper hxy hxU)
      rw [PriestleySpec.le_iff] at hnotle
      have hex : ∃ a : L, ¬ x.toHom a ≤ y.toHom a := Classical.not_forall.mp hnotle
      obtain ⟨a, ha⟩ := hex
      obtain ⟨hxa, hya⟩ := bool_eq_true_and_false_of_not_le ha
      refine Set.mem_iUnion.mpr ⟨⟨a, hxa⟩, ?_⟩
      change y.toHom a ≠ true
      rw [hya]
      decide
    have hcompact : IsCompact (U : Set (PriestleySpec L))ᶜ := U.isClopen.compl.isClosed.isCompact
    obtain ⟨s, hs⟩ := hcompact.elim_finite_subcover
      (fun a : {a : L // x ∈ evalClopenUpper a} => (evalClopenUpper a.1 : Set (PriestleySpec L))ᶜ)
      (fun a => (evalClopenUpper a.1).isClopen.compl.isOpen)
      hcover
    refine ⟨s.inf Subtype.val, (mem_evalClopenUpper_finset_inf s Subtype.val x).mpr (fun a _ => a.2),
      ?_⟩
    intro p hpax
    by_contra hpUc
    have hpU : p ∈ ⋃ a ∈ s, (evalClopenUpper a.1 : Set (PriestleySpec L))ᶜ := hs hpUc
    rw [Set.mem_iUnion₂] at hpU
    obtain ⟨a, has, hpa⟩ := hpU
    exact hpa ((mem_evalClopenUpper_finset_inf s Subtype.val p).mp hpax a has)
  choose fa hfa_mem hfa_sub using hpoint
  have hcoverU : (U : Set (PriestleySpec L)) ⊆
      ⋃ x : {x : PriestleySpec L // x ∈ U}, (evalClopenUpper (fa x.1 x.2) : Set (PriestleySpec L)) := by
    intro x hxU
    exact Set.mem_iUnion.mpr ⟨⟨x, hxU⟩, hfa_mem x hxU⟩
  have hcompactU : IsCompact (U : Set (PriestleySpec L)) := U.isClopen.isClosed.isCompact
  obtain ⟨t, ht⟩ := hcompactU.elim_finite_subcover
    (fun x : {x : PriestleySpec L // x ∈ U} => (evalClopenUpper (fa x.1 x.2) : Set (PriestleySpec L)))
    (fun x => (evalClopenUpper (fa x.1 x.2)).isClopen.isOpen)
    hcoverU
  refine ⟨t.sup (fun x => fa x.1 x.2), ?_⟩
  ext p
  rw [priestleyRepHom_apply, SetLike.mem_coe, SetLike.mem_coe,
    mem_evalClopenUpper_finset_sup t (fun x => fa x.1 x.2) p]
  constructor
  · rintro ⟨x, _, hpx⟩
    exact hfa_sub x.1 x.2 hpx
  · intro hpU
    have hp := ht hpU
    rw [Set.mem_iUnion₂] at hp
    obtain ⟨x, hxt, hpx⟩ := hp
    exact ⟨x, hxt, hpx⟩

/-- **Priestley's Representation Theorem**: every bounded distributive lattice `L` is canonically
order-isomorphic (hence bounded-lattice-isomorphic) to the lattice of clopen upper sets of its
Priestley spectrum `PriestleySpec L`. -/
noncomputable def priestleyRepIso (L : Type u) [DistribLattice L] [BoundedOrder L] :
    L ≃o ClopenUpperSet (PriestleySpec L) :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (priestleyRepHom L) (fun _ _ => priestleyRepHom_le_iff))
    (priestleyRepHom_surjective L)

@[simp]
theorem priestleyRepIso_apply (a : L) :
    priestleyRepIso L a = evalClopenUpper a :=
  rfl

end PriestleySpec

section PriestleyCategory

/-- The category of compact Priestley spaces with continuous monotone maps (`ContinuousOrderHom`).
-/
structure PriestleyCat : Type (u + 1) where
  /-- Construct a bundled `PriestleyCat` from a compact partially ordered `PriestleySpace`. -/
  of ::
  /-- The underlying type. -/
  carrier : Type u
  [partialOrder : PartialOrder carrier]
  [topologicalSpace : TopologicalSpace carrier]
  [compactSpace : CompactSpace carrier]
  [priestleySpace : PriestleySpace carrier]

namespace PriestleyCat

instance : CoeSort PriestleyCat.{u} (Type u) :=
  ⟨PriestleyCat.carrier⟩

attribute [instance] PriestleyCat.partialOrder PriestleyCat.topologicalSpace
  PriestleyCat.compactSpace PriestleyCat.priestleySpace

instance (X : PriestleyCat.{u}) : T2Space X :=
  inferInstance

/-- Morphisms in `PriestleyCat`, i.e., continuous monotone maps. -/
@[ext]
structure Hom (X Y : PriestleyCat.{u}) where
  /-- The underlying `ContinuousOrderHom`. -/
  hom' : X →Co Y

instance : Category PriestleyCat.{u} where
  Hom X Y := Hom X Y
  id X := ⟨ContinuousOrderHom.id X⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩

instance : ConcreteCategory PriestleyCat.{u} (· →Co ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

/-- Turn a morphism in `PriestleyCat` back into a `ContinuousOrderHom`. -/
abbrev Hom.hom {X Y : PriestleyCat.{u}} (f : X ⟶ Y) : X →Co Y :=
  ConcreteCategory.hom (C := PriestleyCat) f

/-- Typecheck a `ContinuousOrderHom` as a morphism in `PriestleyCat`. -/
abbrev ofHom {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y]
    [PriestleySpace Y] (f : X →Co Y) :
    of X ⟶ of Y :=
  ConcreteCategory.ofHom (C := PriestleyCat) f

@[simp]
lemma hom_id {X : PriestleyCat.{u}} : (𝟙 X : X ⟶ X).hom = ContinuousOrderHom.id X :=
  rfl

@[simp]
lemma hom_comp {X Y Z : PriestleyCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

@[simp]
lemma hom_ofHom {X Y : Type u} [PartialOrder X] [TopologicalSpace X] [CompactSpace X]
    [PriestleySpace X] [PartialOrder Y] [TopologicalSpace Y] [CompactSpace Y]
    [PriestleySpace Y] (f : X →Co Y) :
    (ofHom f).hom = f :=
  rfl

@[ext]
lemma ext {X Y : PriestleyCat.{u}} {f g : X ⟶ Y} (h : ∀ x : X, f.hom x = g.hom x) : f = g :=
  Hom.ext (ContinuousOrderHom.ext h)

/-- Construct an isomorphism in `PriestleyCat` from an order-preserving homeomorphism. -/
def Iso.mk {X Y : PriestleyCat.{u}} (e : X ≃ₜ Y) (he : Monotone e) (he_inv : Monotone e.symm) :
    X ≅ Y where
  hom := ⟨⟨⟨e, he⟩, e.continuous⟩⟩
  inv := ⟨⟨⟨e.symm, he_inv⟩, e.symm.continuous⟩⟩
  hom_inv_id := by
    ext x
    exact e.symm_apply_apply x
  inv_hom_id := by
    ext y
    exact e.apply_symm_apply y

end PriestleyCat

end PriestleyCategory

section FunctorsAndReconstruction

/-- Contravariant action of `PriestleySpec` on bounded lattice homomorphisms. -/
noncomputable def priestleySpecMap {L₁ L₂ : Type u} [DistribLattice L₁] [BoundedOrder L₁]
    [DistribLattice L₂] [BoundedOrder L₂] (φ : BoundedLatticeHom L₁ L₂) :
    PriestleySpec L₂ →Co PriestleySpec L₁ where
  toFun p := ⟨p.toHom.comp φ⟩
  monotone' _ _ hpq a := hpq (φ a)
  continuous_toFun :=
    continuous_induced_rng.mpr (continuous_pi fun a => PriestleySpec.continuous_eval (φ a))

@[simp]
theorem priestleySpecMap_apply {L₁ L₂ : Type u} [DistribLattice L₁] [BoundedOrder L₁]
    [DistribLattice L₂] [BoundedOrder L₂] (φ : BoundedLatticeHom L₁ L₂)
    (p : PriestleySpec L₂) (a : L₁) :
    (priestleySpecMap φ p).toHom a = p.toHom (φ a) :=
  rfl

/-- Contravariant action of `ClopenUpperSet` on continuous monotone maps by preimage. -/
def clopenUpperComap {X Y : Type u} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (f : X →Co Y) :
    BoundedLatticeHom (ClopenUpperSet Y) (ClopenUpperSet X) where
  toFun U := ⟨⟨f ⁻¹' U, U.isClopen.preimage f.continuous_toFun⟩, U.upper.preimage f.monotone⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp]
theorem mem_clopenUpperComap {X Y : Type u} [PartialOrder X] [TopologicalSpace X]
    [PartialOrder Y] [TopologicalSpace Y] (f : X →Co Y) (U : ClopenUpperSet Y) (x : X) :
    x ∈ clopenUpperComap f U ↔ f x ∈ U :=
  Iff.rfl

/-- The Priestley spectrum functor `BddDistLatᵒᵖ ⥤ PriestleyCat`. -/
noncomputable def priestleySpecFunctor : BddDistLat.{u}ᵒᵖ ⥤ PriestleyCat.{u} where
  obj L := PriestleyCat.of (PriestleySpec L.unop)
  map f := PriestleyCat.ofHom (priestleySpecMap f.unop.hom)
  map_id _ := by
    ext p a
    rfl
  map_comp _ _ := by
    ext p a
    rfl

/-- The clopen upper sets functor `PriestleyCat ⥤ BddDistLatᵒᵖ`. -/
def clopenUpperFunctor : PriestleyCat.{u} ⥤ BddDistLat.{u}ᵒᵖ where
  obj X := Opposite.op (BddDistLat.of (ClopenUpperSet X))
  map f := Quiver.Hom.op (BddDistLat.ofHom (clopenUpperComap f.hom))
  map_id _ := by
    apply Quiver.Hom.unop_inj
    ext U x
    rfl
  map_comp _ _ := by
    apply Quiver.Hom.unop_inj
    ext U x
    rfl

section PointHom

variable (X : Type u) [PartialOrder X] [TopologicalSpace X]

/-- Evaluation at a point `x : X` as a bounded lattice homomorphism `ClopenUpperSet X → Bool`. -/
noncomputable def priestleyPointHom (x : X) : BoundedLatticeHom (ClopenUpperSet X) Bool where
  toFun U := open Classical in if x ∈ U then true else false
  map_sup' U V := by
    have hmem : (x ∈ U ⊔ V) ↔ x ∈ U ∨ x ∈ V := Iff.rfl
    by_cases hU : x ∈ U <;> by_cases hV : x ∈ V <;> simp [hmem, hU, hV]
  map_inf' U V := by
    have hmem : (x ∈ U ⊓ V) ↔ x ∈ U ∧ x ∈ V := Iff.rfl
    by_cases hU : x ∈ U <;> by_cases hV : x ∈ V <;> simp [hmem, hU, hV]
  map_top' := by
    have hmem : x ∈ (⊤ : ClopenUpperSet X) := Set.mem_univ x
    simp [hmem]
  map_bot' := by
    have hmem : x ∉ (⊥ : ClopenUpperSet X) := Set.notMem_empty x
    simp [hmem]

@[simp]
theorem priestleyPointHom_eq_true_iff (x : X) (U : ClopenUpperSet X) :
    priestleyPointHom X x U = true ↔ x ∈ U := by
  classical
  change (if x ∈ U then true else false) = true ↔ x ∈ U
  by_cases h : x ∈ U <;> simp [h]

@[simp]
theorem priestleyPointHom_eq_false_iff (x : X) (U : ClopenUpperSet X) :
    priestleyPointHom X x U = false ↔ x ∉ U := by
  rw [← Bool.not_eq_true, priestleyPointHom_eq_true_iff]

/-- The canonical evaluation map `X →Co PriestleySpec (ClopenUpperSet X)`. -/
noncomputable def priestleyEval : X →Co PriestleySpec (ClopenUpperSet X) where
  toFun x := ⟨priestleyPointHom X x⟩
  monotone' x y hxy U := by
    change priestleyPointHom X x U ≤ priestleyPointHom X y U
    by_cases hx : x ∈ U
    · have hy : y ∈ U := U.upper hxy hx
      rw [(priestleyPointHom_eq_true_iff X x U).mpr hx,
        (priestleyPointHom_eq_true_iff X y U).mpr hy]
    · rw [(priestleyPointHom_eq_false_iff X x U).mpr hx]
      exact bot_le
  continuous_toFun := by
    refine continuous_induced_rng.mpr (continuous_pi fun U => ?_)
    rw [continuous_discrete_rng]
    intro b
    change IsOpen ((fun x : X => priestleyPointHom X x U) ⁻¹' {b})
    cases b
    · have hpre : (fun x : X => priestleyPointHom X x U) ⁻¹' {false} = (U : Set X)ᶜ := by
        ext x
        simp [priestleyPointHom_eq_false_iff]
      rw [hpre]
      exact U.isClopen.compl.isOpen
    · have hpre : (fun x : X => priestleyPointHom X x U) ⁻¹' {true} = (U : Set X) := by
        ext x
        simp [priestleyPointHom_eq_true_iff]
      rw [hpre]
      exact U.isClopen.isOpen

@[simp]
theorem priestleyEval_apply_toHom (x : X) (U : ClopenUpperSet X) :
    (priestleyEval X x).toHom U = priestleyPointHom X x U :=
  rfl

end PointHom

section SpaceReconstruction

variable (X : Type u) [PartialOrder X] [TopologicalSpace X]

theorem priestleyEval_le_iff [PriestleySpace X] {x y : X} :
    priestleyEval X x ≤ priestleyEval X y ↔ x ≤ y := by
  constructor
  · intro hxy
    by_contra hnot
    obtain ⟨U, hUclopen, hUupper, hxU, hyU⟩ := exists_isClopen_upper_of_not_le hnot
    let V : ClopenUpperSet X := ⟨⟨U, hUclopen⟩, hUupper⟩
    have hle : (priestleyEval X x).toHom V ≤ (priestleyEval X y).toHom V := hxy V
    have hx : (priestleyEval X x).toHom V = true :=
      (priestleyPointHom_eq_true_iff X x V).mpr hxU
    have hy : (priestleyEval X y).toHom V = false :=
      (priestleyPointHom_eq_false_iff X y V).mpr hyU
    rw [hx, hy] at hle
    exact absurd hle (by decide)
  · intro hxy
    exact (priestleyEval X).monotone hxy

theorem priestleyEval_injective [PriestleySpace X] : Function.Injective (priestleyEval X) := by
  intro x y hxy
  exact le_antisymm
    ((priestleyEval_le_iff X).mp hxy.le)
    ((priestleyEval_le_iff X).mp hxy.ge)

theorem priestleyEval_surjective [CompactSpace X] : Function.Surjective (priestleyEval X) := by
  intro p
  let K : ClopenUpperSet X → Set X := fun U =>
    if p.toHom U = true then (U : Set X) else (U : Set X)ᶜ
  have hKclosed : ∀ U : ClopenUpperSet X, IsClosed (K U) := by
    intro U
    dsimp [K]
    split_ifs
    · exact U.isClopen.isClosed
    · exact U.isClopen.compl.isClosed
  have hfin : ∀ s : Finset (ClopenUpperSet X), (⋂ U ∈ s, K U).Nonempty := by
    intro s
    classical
    let st : Finset (ClopenUpperSet X) := s.filter (fun U => p.toHom U = true)
    let sf : Finset (ClopenUpperSet X) := s.filter (fun U => p.toHom U = false)
    let A : ClopenUpperSet X := st.inf id
    let B : ClopenUpperSet X := sf.sup id
    have hpA : p.toHom A = true := by
      have : ∀ t : Finset (ClopenUpperSet X), (∀ U ∈ t, p.toHom U = true) →
          p.toHom (t.inf id) = true := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp [map_top]
        | insert U r hUr ih =>
          rw [Finset.inf_insert, map_inf]
          have hU : p.toHom U = true := ht U (Finset.mem_insert_self U r)
          have hr : p.toHom (r.inf id) = true :=
            ih (fun V hV => ht V (Finset.mem_insert_of_mem hV))
          simp [hU, hr]
      exact this st (fun U hU => (Finset.mem_filter.mp hU).2)
    have hpB : p.toHom B = false := by
      have : ∀ t : Finset (ClopenUpperSet X), (∀ U ∈ t, p.toHom U = false) →
          p.toHom (t.sup id) = false := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp [map_bot]
        | insert U r hUr ih =>
          rw [Finset.sup_insert, map_sup]
          have hU : p.toHom U = false := ht U (Finset.mem_insert_self U r)
          have hr : p.toHom (r.sup id) = false :=
            ih (fun V hV => ht V (Finset.mem_insert_of_mem hV))
          simp [hU, hr]
      exact this sf (fun U hU => (Finset.mem_filter.mp hU).2)
    have hnotle : ¬ A ≤ B := by
      intro hAB
      have hle : p.toHom A ≤ p.toHom B := OrderHomClass.monotone p.toHom hAB
      rw [hpA, hpB] at hle
      exact absurd hle (by decide)
    have hnotSub : ¬ (A : Set X) ⊆ (B : Set X) := hnotle
    rw [Set.not_subset] at hnotSub
    obtain ⟨x, hxA, hxB⟩ := hnotSub
    refine ⟨x, ?_⟩
    rw [Set.mem_iInter₂]
    intro U hUs
    dsimp [K]
    cases hpU : p.toHom U
    · simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff]
      intro hxU
      have hUsf : U ∈ sf := Finset.mem_filter.mpr ⟨hUs, hpU⟩
      have hUB : U ≤ B := Finset.le_sup (f := id) hUsf
      exact hxB (hUB hxU)
    · simp only [↓reduceIte]
      have hUst : U ∈ st := Finset.mem_filter.mpr ⟨hUs, hpU⟩
      have hAU : A ≤ U := Finset.inf_le (f := id) hUst
      exact hAU hxA
  have hnonempty : (⋂ U : ClopenUpperSet X, K U).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcover : (Set.univ : Set X) ⊆ ⋃ U : ClopenUpperSet X, (K U)ᶜ := by
      rw [← Set.compl_iInter, hempty, Set.compl_empty]
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun U => (K U)ᶜ) (fun U => (hKclosed U).isOpen_compl) hcover
    obtain ⟨x, hx⟩ := hfin s
    have hxU : x ∈ ⋃ U ∈ s, (K U)ᶜ := hs (Set.mem_univ x)
    rw [Set.mem_iUnion₂] at hxU
    obtain ⟨U, hUs, hxKUc⟩ := hxU
    rw [Set.mem_iInter₂] at hx
    exact hxKUc (hx U hUs)
  obtain ⟨x, hx⟩ := hnonempty
  refine ⟨x, ?_⟩
  ext U
  have hxU : x ∈ K U := Set.mem_iInter.mp hx U
  dsimp [K] at hxU
  cases hpU : p.toHom U
  · rw [hpU] at hxU
    simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_compl_iff] at hxU
    exact (priestleyPointHom_eq_false_iff X x U).mpr hxU
  · rw [hpU] at hxU
    simp only [↓reduceIte] at hxU
    exact (priestleyPointHom_eq_true_iff X x U).mpr hxU

theorem priestleyEval_bijective [CompactSpace X] [PriestleySpace X] :
    Function.Bijective (priestleyEval X) :=
  ⟨priestleyEval_injective X, priestleyEval_surjective X⟩

/-- Reconstruction homeomorphism `X ≃ₜ PriestleySpec (ClopenUpperSet X)` for any compact
Priestley space `X`. -/
noncomputable def priestleySpaceHomeo [CompactSpace X] [PriestleySpace X] :
    X ≃ₜ PriestleySpec (ClopenUpperSet X) :=
  let e : X ≃ PriestleySpec (ClopenUpperSet X) :=
    Equiv.ofBijective (priestleyEval X) (priestleyEval_bijective X)
  Continuous.homeoOfEquivCompactToT2 (f := e) (priestleyEval X).continuous_toFun

@[simp]
theorem priestleySpaceHomeo_apply [CompactSpace X] [PriestleySpace X] (x : X) :
    priestleySpaceHomeo X x = priestleyEval X x :=
  rfl

/-- Reconstruction order-isomorphism `X ≃o PriestleySpec (ClopenUpperSet X)` for any compact
Priestley space `X`. -/
noncomputable def priestleySpaceOrderIso [CompactSpace X] [PriestleySpace X] :
    X ≃o PriestleySpec (ClopenUpperSet X) :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (priestleyEval X) (fun _ _ => priestleyEval_le_iff X))
    (priestleyEval_surjective X)

@[simp]
theorem priestleySpaceOrderIso_apply [CompactSpace X] [PriestleySpace X] (x : X) :
    priestleySpaceOrderIso X x = priestleyEval X x :=
  rfl

/-- Reconstruction isomorphism `Y ≅ PriestleyCat.of (PriestleySpec (ClopenUpperSet Y))` in
`PriestleyCat`. -/
noncomputable def priestleySpaceIso (Y : PriestleyCat.{u}) :
    Y ≅ PriestleyCat.of (PriestleySpec (ClopenUpperSet Y)) :=
  PriestleyCat.Iso.mk (X := Y) (Y := PriestleyCat.of (PriestleySpec (ClopenUpperSet Y)))
    (priestleySpaceHomeo Y)
    (fun _ _ hxy => (priestleyEval Y).monotone hxy)
    (fun p q hpq => (priestleyEval_le_iff Y).mp (by
      have hp : priestleyEval Y ((priestleySpaceHomeo Y).symm p) = p :=
        (priestleySpaceHomeo Y).apply_symm_apply p
      have hq : priestleyEval Y ((priestleySpaceHomeo Y).symm q) = q :=
        (priestleySpaceHomeo Y).apply_symm_apply q
      rw [hp, hq]
      exact hpq))

end SpaceReconstruction

/-- **Categorical Priestley Duality**: the contravariant equivalence
`BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u}` between bounded distributive lattices and compact Priestley
spaces (H. A. Priestley, 1970, 1972; Davey & Priestley, Ch. 11 Ch. 11). -/
noncomputable def priestleyDuality : BddDistLat.{u}ᵒᵖ ≌ PriestleyCat.{u} :=
  CategoryTheory.Equivalence.mk priestleySpecFunctor clopenUpperFunctor
    (NatIso.ofComponents
      (fun L => (BddDistLat.Iso.mk (priestleyRepIso L.unop)).symm.op)
      (fun {L₁ L₂} f => by
        apply Quiver.Hom.unop_inj
        change (BddDistLat.Iso.mk (priestleyRepIso L₂.unop)).inv ≫ f.unop =
          BddDistLat.ofHom (clopenUpperComap (priestleySpecMap f.unop.hom)) ≫
            (BddDistLat.Iso.mk (priestleyRepIso L₁.unop)).inv
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        ext a p
        rfl))
    (NatIso.ofComponents
      (fun X => (priestleySpaceIso X).symm)
      (fun {X Y} f => by
        have hnat :
            (priestleySpaceIso X).hom ≫
              PriestleyCat.ofHom (priestleySpecMap (clopenUpperComap f.hom)) =
            f ≫ (priestleySpaceIso Y).hom := by
          apply PriestleyCat.ext
          intro x
          apply PriestleySpec.ext
          ext U
          change priestleyPointHom X x (clopenUpperComap f.hom U) =
            priestleyPointHom Y (f.hom x) U
          by_cases h : f.hom x ∈ U
          · rw [(priestleyPointHom_eq_true_iff X x (clopenUpperComap f.hom U)).mpr h,
              (priestleyPointHom_eq_true_iff Y (f.hom x) U).mpr h]
          · rw [(priestleyPointHom_eq_false_iff X x (clopenUpperComap f.hom U)).mpr h,
              (priestleyPointHom_eq_false_iff Y (f.hom x) U).mpr h]
        change PriestleyCat.ofHom (priestleySpecMap (clopenUpperComap f.hom)) ≫
            (priestleySpaceIso Y).inv = (priestleySpaceIso X).inv ≫ f
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact hnat))

end FunctorsAndReconstruction

section BirkhoffDuality

/-- Every finite bounded distributive lattice has a finite Priestley spectrum. -/
instance instFinitePriestleySpec {L : Type u} [DistribLattice L] [BoundedOrder L] [Finite L] :
    Finite (PriestleySpec L) :=
  Finite.of_injective PriestleySpec.toFun PriestleySpec.toFun_injective

/-- For a discrete partial order `X`, clopen upper sets of `X` coincide with lower sets of `Xᵒᵈ`
(since Mathlib orders `LowerSet` by set inclusion). -/
def clopenUpperEquivLowerSetDual (X : Type u) [PartialOrder X] [TopologicalSpace X]
    [DiscreteTopology X] :
    ClopenUpperSet X ≃o LowerSet Xᵒᵈ where
  toFun U := ⟨OrderDual.ofDual ⁻¹' (U : Set X), U.upper.ofDual⟩
  invFun V := ⟨⟨OrderDual.toDual ⁻¹' (V : Set Xᵒᵈ), isClopen_discrete _⟩,
    IsUpperSet.toDual V.lower⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **Birkhoff's Representation Theorem**: every finite bounded distributive lattice `L` is
canonically order-isomorphic to `LowerSet (PriestleySpec L)ᵒᵈ`. -/
noncomputable def birkhoffRepIso (L : Type u) [DistribLattice L] [BoundedOrder L] [Fintype L] :
    L ≃o LowerSet (PriestleySpec L)ᵒᵈ :=
  (priestleyRepIso L).trans (clopenUpperEquivLowerSetDual (PriestleySpec L))

@[simp]
theorem mem_birkhoffRepIso {L : Type u} [DistribLattice L] [BoundedOrder L] [Fintype L]
    (a : L) (p : (PriestleySpec L)ᵒᵈ) :
    p ∈ birkhoffRepIso L a ↔ (OrderDual.ofDual p).toHom a = true :=
  Iff.rfl

/-- Reconstruction of a finite partial order `X` as `(PriestleySpec (LowerSet X))ᵒᵈ`, obtained
directly from `priestleySpaceOrderIso` on `Xᵒᵈ` equipped with the discrete topology. -/
noncomputable def birkhoffSpaceIso (X : Type u) [PartialOrder X] [Fintype X] :
    X ≃o (PriestleySpec (LowerSet X))ᵒᵈ := by
  letI : TopologicalSpace Xᵒᵈ := ⊥
  haveI : DiscreteTopology Xᵒᵈ := ⟨rfl⟩
  haveI : CompactSpace Xᵒᵈ := Finite.compactSpace
  haveI : PriestleySpace Xᵒᵈ :=
    { priestley := fun {x y} hnot =>
        ⟨Set.Ici x, isClopen_discrete _, isUpperSet_Ici x, le_rfl, hnot⟩ }
  let e₁ : Xᵒᵈ ≃o PriestleySpec (ClopenUpperSet Xᵒᵈ) := priestleySpaceOrderIso Xᵒᵈ
  let φ : BoundedLatticeHom (LowerSet X) (ClopenUpperSet Xᵒᵈ) :=
    { toFun := fun V => ⟨⟨OrderDual.ofDual ⁻¹' (V : Set X), isClopen_discrete _⟩,
        fun _ _ hab ha => V.lower hab ha⟩
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl
      map_top' := rfl
      map_bot' := rfl }
  let ψ : BoundedLatticeHom (ClopenUpperSet Xᵒᵈ) (LowerSet X) :=
    { toFun := fun U => ⟨OrderDual.toDual ⁻¹' (U : Set Xᵒᵈ),
        fun _ _ hab ha => U.upper hab ha⟩
      map_sup' := fun _ _ => rfl
      map_inf' := fun _ _ => rfl
      map_top' := rfl
      map_bot' := rfl }
  let e₃ : PriestleySpec (ClopenUpperSet Xᵒᵈ) ≃o PriestleySpec (LowerSet X) :=
    { toFun := fun p => priestleySpecMap φ p
      invFun := fun q => priestleySpecMap ψ q
      left_inv := fun p => by
        ext U
        rfl
      right_inv := fun q => by
        ext U
        rfl
      map_rel_iff' := fun {p q} => by
        constructor
        · intro h U
          exact h (ψ U)
        · intro h U
          exact h (φ U) }
  exact (OrderIso.dualDual X).symm.trans (e₁.trans e₃).dual

@[simp]
theorem birkhoffSpaceIso_apply_eq_true_iff {X : Type u} [PartialOrder X] [Fintype X]
    (x : X) (U : LowerSet X) :
    (OrderDual.ofDual (birkhoffSpaceIso X x)).toHom U = true ↔ x ∈ U := by
  let _ : TopologicalSpace Xᵒᵈ := ⊥
  have _ : DiscreteTopology Xᵒᵈ := ⟨rfl⟩
  have _ : CompactSpace Xᵒᵈ := Finite.compactSpace
  have _ : PriestleySpace Xᵒᵈ :=
    { priestley := fun {a b} hnot =>
        ⟨Set.Ici a, isClopen_discrete _, isUpperSet_Ici a, le_rfl, hnot⟩ }
  exact priestleyPointHom_eq_true_iff Xᵒᵈ (OrderDual.toDual x)
    ⟨⟨OrderDual.ofDual ⁻¹' (U : Set X), isClopen_discrete _⟩, fun _ _ hab ha => U.lower hab ha⟩

/-- Bundled object constructor for the finite spectrum functor. -/
noncomputable abbrev finPriestleySpecObj (L : FinBddDistLat.{u}) : FinPartOrd.{u} :=
  letI : Fintype (PriestleySpec L) := Fintype.ofFinite _
  FinPartOrd.of (PriestleySpec L)ᵒᵈ

/-- The finite spectrum functor `FinBddDistLatᵒᵖ ⥤ FinPartOrd`. -/
noncomputable def finPriestleySpecFunctor : FinBddDistLat.{u}ᵒᵖ ⥤ FinPartOrd.{u} where
  obj L := finPriestleySpecObj L.unop
  map {L₁ L₂} f :=
    ConcreteCategory.ofHom (C := FinPartOrd) (X := finPriestleySpecObj L₁.unop)
      (Y := finPriestleySpecObj L₂.unop)
      (priestleySpecMap f.unop.hom).toOrderHom.dual
  map_id _ := FinPartOrd.hom_ext (OrderHom.ext _ _ (funext fun _ => rfl))
  map_comp _ _ := FinPartOrd.hom_ext (OrderHom.ext _ _ (funext fun _ => rfl))

/-- Preimage of lower sets along a monotone map as a bounded lattice homomorphism. -/
def lowerSetComap {X Y : Type u} [PartialOrder X] [PartialOrder Y] (f : X →o Y) :
    BoundedLatticeHom (LowerSet Y) (LowerSet X) where
  toFun U := ⟨f ⁻¹' U, U.lower.preimage f.monotone⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- Bundled object constructor for the finite lower-sets functor. -/
noncomputable abbrev finLowerSetObj (X : FinPartOrd.{u}) : FinBddDistLat.{u} :=
  letI : Finite (LowerSet X) :=
    Finite.of_injective (fun U : LowerSet X => (U : Set X)) SetLike.coe_injective
  letI : Fintype (LowerSet X) := Fintype.ofFinite _
  FinBddDistLat.of (LowerSet X)

/-- The lower-sets functor `FinPartOrd ⥤ FinBddDistLatᵒᵖ`. -/
noncomputable def finLowerSetFunctor : FinPartOrd.{u} ⥤ FinBddDistLat.{u}ᵒᵖ where
  obj X := Opposite.op (finLowerSetObj X)
  map {X Y} f :=
    Quiver.Hom.op (ConcreteCategory.ofHom (C := FinBddDistLat)
      (X := finLowerSetObj Y) (Y := finLowerSetObj X)
      (lowerSetComap f.hom.hom))
  map_id _ := by
    apply Quiver.Hom.unop_inj
    ext U
    rfl
  map_comp _ _ := by
    apply Quiver.Hom.unop_inj
    ext U
    rfl

/-- Unit isomorphism component for `birkhoffDuality`. -/
noncomputable def birkhoffRepCatIso (L : FinBddDistLat.{u}ᵒᵖ) :
    L ≅ (finPriestleySpecFunctor ⋙ finLowerSetFunctor).obj L :=
  (FinBddDistLat.Iso.mk (α := L.unop)
    (β := finLowerSetObj (finPriestleySpecObj L.unop))
    (birkhoffRepIso L.unop)).symm.op

/-- Counit inverse isomorphism component for `birkhoffDuality`. -/
noncomputable def birkhoffSpaceCatIso (X : FinPartOrd.{u}) :
    X ≅ (finLowerSetFunctor ⋙ finPriestleySpecFunctor).obj X :=
  FinPartOrd.Iso.mk (α := X)
    (β := finPriestleySpecObj (finLowerSetObj X))
    (birkhoffSpaceIso X)

/-- **Functorial Birkhoff Duality**: the contravariant equivalence
`FinBddDistLat.{u}ᵒᵖ ≌ FinPartOrd.{u}` between finite bounded distributive lattices and finite
partial orders (G. Birkhoff, 1937; Davey & Priestley, Ch. 5 & Ch. 11). -/
noncomputable def birkhoffDuality : FinBddDistLat.{u}ᵒᵖ ≌ FinPartOrd.{u} :=
  CategoryTheory.Equivalence.mk finPriestleySpecFunctor finLowerSetFunctor
    (NatIso.ofComponents
      (fun L => birkhoffRepCatIso L)
      (fun {L₁ L₂} f => by
        apply Quiver.Hom.unop_inj
        change (FinBddDistLat.Iso.mk (α := L₂.unop)
          (β := finLowerSetObj (finPriestleySpecObj L₂.unop))
          (birkhoffRepIso L₂.unop)).inv ≫ f.unop =
          ConcreteCategory.ofHom (C := FinBddDistLat)
            (X := finLowerSetObj (finPriestleySpecObj L₂.unop))
            (Y := finLowerSetObj (finPriestleySpecObj L₁.unop))
            (lowerSetComap (priestleySpecMap f.unop.hom).toOrderHom.dual) ≫
            (FinBddDistLat.Iso.mk (α := L₁.unop)
              (β := finLowerSetObj (finPriestleySpecObj L₁.unop))
              (birkhoffRepIso L₁.unop)).inv
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        ext a
        rfl))
    (NatIso.ofComponents
      (fun X => (birkhoffSpaceCatIso X).symm)
      (fun {X Y} f => by
        change (finLowerSetFunctor ⋙ finPriestleySpecFunctor).map f ≫
          (birkhoffSpaceCatIso Y).inv = (birkhoffSpaceCatIso X).inv ≫ f
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        apply FinPartOrd.hom_ext
        apply OrderHom.ext
        funext x
        change birkhoffSpaceIso Y (f x) =
          OrderDual.toDual (priestleySpecMap (lowerSetComap f.hom.hom)
            (OrderDual.ofDual (birkhoffSpaceIso X x)))
        apply OrderDual.ofDual.injective
        apply PriestleySpec.ext
        ext U
        change (OrderDual.ofDual (birkhoffSpaceIso Y (f x))).toHom U =
          (OrderDual.ofDual (birkhoffSpaceIso X x)).toHom (lowerSetComap f.hom.hom U)
        cases h : (OrderDual.ofDual (birkhoffSpaceIso Y (f x))).toHom U
        · symm
          rw [← Bool.not_eq_true, birkhoffSpaceIso_apply_eq_true_iff]
          intro hx
          have htrue : (OrderDual.ofDual (birkhoffSpaceIso Y (f x))).toHom U = true :=
            (birkhoffSpaceIso_apply_eq_true_iff (f x) U).mpr hx
          rw [h] at htrue
          exact Bool.false_ne_true htrue
        · symm
          exact (birkhoffSpaceIso_apply_eq_true_iff x (lowerSetComap f.hom.hom U)).mpr
            ((birkhoffSpaceIso_apply_eq_true_iff (f x) U).mp h)))

end BirkhoffDuality

end TruthMines.Core.Order.PriestleyStoneDuality
