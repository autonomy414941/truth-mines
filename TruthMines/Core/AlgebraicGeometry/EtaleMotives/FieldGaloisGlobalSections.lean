module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldGaloisGeometricStalk
public import Mathlib.RepresentationTheory.Invariants

/-!
# Global sections are Galois invariants

The actual global sections of an abelian étale sheaf over a field
identify with the invariants in its discrete continuous Galois module.
In degree zero this compares the previously defined native étale
cohomology directly to the native representation invariant submodule.

References: Stacks Project, Lemma 59.56.5 (04JM), and Lemma 59.59.2(2) (03QU).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry
open scoped FintypeCatDiscrete

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

local notation "G" => Ω ≃ₐ[K] Ω
local notation "C" => FiniteGaloisAction K Ω
local notation "D" => DiscreteGaloisModule K Ω
local notation "X₀" => Spec (CommRingCat.of K)
local notation "E" => affineEtaleGaloisEquiv K Ω
local notation "Ψ" => fieldEtalePoint K Ω

/-- Sections on a one-point Galois set are precisely invariant vectors. -/
def galoisEquivariantSectionsOfUnique (M : D) (X : C) [Unique X.obj.V] :
    galoisEquivariantSections K Ω M X ≃+ M.obj.ρ.invariants where
  toFun a := ⟨a.val default, fun g ↦ by
    rw [← galoisEquivariantSections_smul]
    exact congrArg a.val (Subsingleton.elim _ _)⟩
  invFun m := ⟨fun _ ↦ m.val, fun g _ ↦ (m.property g).symm⟩
  left_inv a := by
    apply Subtype.ext
    funext x
    exact congrArg a.val (Subsingleton.elim _ _)
  right_inv m := rfl
  map_add' _ _ := rfl

/-- The affine identity neighbourhood of the field. -/
abbrev fieldAffineTerminal : (X₀).AffineEtale :=
  Scheme.AffineEtale.mk (𝟙 X₀)

/-- The finite Galois action of the identity neighbourhood. -/
abbrev fieldGaloisTerminal : C :=
  (E).functor.obj (fieldAffineTerminal K)

/-- Realizing the finite terminal Galois set as a scheme gives the
actual terminal object of the small étale site. -/
def fieldGaloisTerminalEtaleIso :
    (finiteGaloisEtaleEmbedding K Ω).obj (fieldGaloisTerminal K Ω) ≅ terminalEtale X₀ :=
  (Scheme.AffineEtale.Spec X₀).mapIso ((E).unitIso.app (fieldAffineTerminal K)).symm

/-- The genuine geometric fibre of the terminal neighbourhood has one
point, so also the finite Galois set used for global sections. -/
@[instance_reducible]
def fieldGaloisTerminalUnique : Unique (fieldGaloisTerminal K Ω).obj.V := by
  let e := (finiteGaloisEtaleFiberEquiv K Ω (fieldGaloisTerminal K Ω)).trans
    (((Ψ).fiber.mapIso (fieldGaloisTerminalEtaleIso K Ω)).toEquiv)
  letI := (Ψ).uniqueFiberObj (terminalEtale X₀) (isTerminalEtale X₀)
  exact
    { default := e.symm default
      uniq := fun x ↦ e.injective (Subsingleton.elim _ _) }

/-- Global sections of the actual abelian field étale sheaf are the
invariant vectors of its native discrete integral representation. -/
def fieldEtaleGlobalSectionsEquiv (F : Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u}) :
    F.obj.obj (op (terminalEtale X₀)) ≃+
      (((fieldEtaleAbelianGaloisEquivalence K Ω).functor.obj F).obj.ρ.invariants) := by
  let P := (fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F
  let X := fieldGaloisTerminal K Ω
  letI := fieldGaloisTerminalUnique K Ω
  exact ((F.obj.mapIso (fieldGaloisTerminalEtaleIso K Ω).op).addCommGroupIsoToAddEquiv).trans
    ((finiteGaloisSectionGermsEquiv K Ω P X).trans
      (galoisEquivariantSectionsOfUnique K Ω (finiteGaloisStalkModule K Ω P) X))

/-- The global-sections comparison is the germ of the original global
section, after transporting to the finite terminal neighbourhood. -/
@[simp]
theorem fieldEtaleGlobalSectionsEquiv_val
    (F : Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u})
    (a : F.obj.obj (op (terminalEtale X₀))) :
    (fieldEtaleGlobalSectionsEquiv K Ω F a).val =
      finiteGaloisGerm K Ω ((fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F)
        (fieldGaloisTerminal K Ω) (fieldGaloisTerminalUnique K Ω).default
        (F.obj.map (fieldGaloisTerminalEtaleIso K Ω).hom.op a) := rfl

/-- Naturality of the comparison with the invariant submodule for
every morphism of abelian étale sheaves. -/
theorem fieldEtaleGlobalSectionsEquiv_natural
    {F F' : Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u}} (f : F ⟶ F')
    (a : F.obj.obj (op (terminalEtale X₀))) :
    (fieldEtaleGlobalSectionsEquiv K Ω F' (f.hom.app (op (terminalEtale X₀)) a)).val =
      ((fieldEtaleAbelianGaloisEquivalence K Ω).functor.map f).hom.hom
        (fieldEtaleGlobalSectionsEquiv K Ω F a).val := by
  let P := (fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F
  let P' := (fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.obj F'
  let q := (fieldEtaleAbSheafGaloisSiteEquiv K Ω).functor.map f
  let X := fieldGaloisTerminal K Ω
  let x := (fieldGaloisTerminalUnique K Ω).default
  let i := fieldGaloisTerminalEtaleIso K Ω
  change finiteGaloisGerm K Ω P' X x
      (F'.obj.map i.hom.op (f.hom.app (op (terminalEtale X₀)) a)) =
    (finiteGaloisPoint K Ω).sheafFiber.map q
      (finiteGaloisGerm K Ω P X x (F.obj.map i.hom.op a))
  have h := congrArg (fun p ↦ p a) (f.hom.naturality i.hom.op)
  change f.hom.app (op ((finiteGaloisEtaleEmbedding K Ω).obj X))
      (F.obj.map i.hom.op a) =
        F'.obj.map i.hom.op (f.hom.app (op (terminalEtale X₀)) a) at h
  exact (congrArg (finiteGaloisGerm K Ω P' X x) h.symm).trans
    (finiteGaloisGerm_map K Ω q X x (F.obj.map i.hom.op a)).symm

/-- The degree-zero comparison with actual native étale cohomology. -/
def fieldEtaleHZeroGaloisEquiv (F : Sheaf (X₀).smallEtaleTopology AddCommGrpCat.{u}) :
    etaleH X₀ F 0 ≃+
      (((fieldEtaleAbelianGaloisEquivalence K Ω).functor.obj F).obj.ρ.invariants) :=
  (Sheaf.H.equiv₀ F (isTerminalEtale X₀)).trans (fieldEtaleGlobalSectionsEquiv K Ω F)

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
