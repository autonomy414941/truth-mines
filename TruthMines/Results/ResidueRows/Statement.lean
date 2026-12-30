module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! The two weight rows of a hyperplane section.

The two differentials have respective indices r+1 and r. The vertical
operator is invertible only at the middle term. The claims concern the
linear algebra, with no formal assumption about geometric coniveau or
mixed Hodge structures. -/

@[expose] public section

namespace TruthMines.Results.ResidueRows

open LinearMap Submodule

/-- A morphism of two complexes, invertible at the central term. -/
structure Rows (k U V W U' V' W' : Type*)
  [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U'] [Module k U']
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W'] where
  i : U →ₗ[k] V
  d : V →ₗ[k] W
  j : U' →ₗ[k] V'
  e : V' →ₗ[k] W'
  A : U →ₗ[k] U'
  L : V ≃ₗ[k] V'
  B : W →ₗ[k] W'
  di : ∀ u, d (i u) = 0
  ej : ∀ u, e (j u) = 0
  left : ∀ u, L (i u) = j (A u)
  right : ∀ v, B (d v) = e (L v)

variable {k U V W U' V' W' : Type*}
  [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U'] [Module k U']
  [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']

namespace Rows

variable (R : Rows k U V W U' V' W')

/-- Cycles in the section row and the incoming boundaries inside them. -/
def cycles : Submodule k V := ker (R.B.comp R.d)

def boundaries : Submodule k R.cycles := R.i.range.comap R.cycles.subtype

/-- The quotient of section cycles. -/
abbrev T := ↥R.cycles ⧸ R.boundaries

/-- Primitive elements obtainable by the outgoing differential. -/
def primitive : Submodule k W := R.d.range ⊓ R.B.ker

/-- The two obvious sources of indeterminacy of a deeper representative. -/
def relations : Submodule k U' := R.A.range ⊔ R.j.ker

/-- The simultaneous lift before taking the quotient. -/
def lift : U' →ₗ[k] V := R.L.symm.toLinearMap.comp R.j

/-- Exactness is only required in the two middle positions. -/
def Exact : Prop := R.i.range = R.d.ker ∧ R.j.range = R.e.ker

end Rows

/-- The primitive presentation and the formula on representatives. -/
def Claim.primitive : Prop :=
  ∀ {k U V W U' V' W' : Type*}
    [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup U'] [Module k U']
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (R : Rows k U V W U' V' W'), R.i.range = R.d.ker →
      ∃ f : R.T ≃ₗ[k] R.primitive, ∀ v : R.cycles,
        (f (R.boundaries.mkQ v)).val = R.d v.val

/-- The deeper presentation. The inverse sends a class to any deeper
representative satisfying the boundary equation. -/
def Claim.deeper : Prop :=
  ∀ {k U V W U' V' W' : Type*}
    [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup U'] [Module k U']
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (R : Rows k U V W U' V' W'), R.j.range = R.e.ker →
      ∃ f : (U' ⧸ R.relations) ≃ₗ[k] R.T, ∀ (u : U') (v : R.cycles),
        f (R.relations.mkQ u) = R.boundaries.mkQ v ↔
          R.j u - R.L v.val ∈ (R.j.comp R.A).range

/-- Direct comparison without the intermediate quotient. -/
def Claim.comparison : Prop :=
  ∀ {k U V W U' V' W' : Type*}
    [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup U'] [Module k U']
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (R : Rows k U V W U' V' W'), R.Exact →
      ∃ f : (U' ⧸ R.relations) ≃ₗ[k] R.primitive, ∀ u,
        (f (R.relations.mkQ u)).val = R.d (R.lift u)

/-- Two residue targets have identical kernels precisely when
the simultaneous lift detects membership in the designated subspaces. -/
def Claim.residues : Prop :=
  ∀ {k U V W U' V' W' : Type*}
    [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup U'] [Module k U']
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (R : Rows k U V W U' V' W'), R.j.range = R.e.ker →
    ∀ (N : Submodule k V) (P : Submodule k U'), R.i.range ≤ N → R.relations ≤ P →
      ∃ (f : R.T →ₗ[k] V ⧸ N) (g : R.T →ₗ[k] U' ⧸ P),
        (∀ v : R.cycles, f (R.boundaries.mkQ v) = N.mkQ v.val) ∧
        (∀ (u : U') (v : R.cycles), R.j u = R.L v.val →
          g (R.boundaries.mkQ v) = P.mkQ u) ∧
        Function.Surjective g ∧
        (f.ker = g.ker ↔ ∀ u, R.lift u ∈ N ↔ u ∈ P)

/-- Under injectivity of the incoming map modulo supports and preservation
of supports by the vertical map, the two kernels are nested. Equality has
exactly one remaining condition, on the inverse vertical map. -/
def Claim.support : Prop :=
  ∀ {k U V W U' V' W' : Type*}
    [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup U'] [Module k U']
    [AddCommGroup V'] [Module k V'] [AddCommGroup W'] [Module k W']
    (R : Rows k U V W U' V' W'), R.j.range = R.e.ker →
    ∀ (N : Submodule k V) (P : Submodule k U') (Q : Submodule k V'),
      R.i.range ≤ N → R.relations ≤ P →
      (∀ v ∈ N, R.L v ∈ Q) → (∀ u, R.j u ∈ Q → u ∈ P) →
      ∃ (f : R.T →ₗ[k] V ⧸ N) (g : R.T →ₗ[k] U' ⧸ P),
        (∀ v : R.cycles, f (R.boundaries.mkQ v) = N.mkQ v.val) ∧
        (∀ (u : U') (v : R.cycles), R.j u = R.L v.val →
          g (R.boundaries.mkQ v) = P.mkQ u) ∧
        Function.Surjective g ∧ f.ker ≤ g.ker ∧
        g.ker.map f = P.map (N.mkQ.comp R.lift) ∧
        (f.ker = g.ker ↔ ∀ u ∈ P, R.lift u ∈ N)

end TruthMines.Results.ResidueRows
