module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! Adjoint comparisons for support filtrations.

In the blowup diagram the letters stand for the degree-m cohomology
spaces of an ambient variety, a center, a modification and its exceptional
divisor. The induction theorem is independent of this diagram. It
uses first-stage generation and adjoint maps of strictly lower degree.
The geometric inputs are not asserted here. -/

@[expose] public section

namespace TruthMines.Results.AdjointSupport

open LinearMap Submodule

/-- Data on the four spaces. The lift is adjoint to projection under
the two polarizations. The center is pulled back into the exceptional
space and the other terms of its bundle decomposition are in L. -/
structure Comparison (k T Z Y E : Type*) [Field k]
    [AddCommGroup T] [Module k T] [AddCommGroup Z] [Module k Z]
    [AddCommGroup Y] [Module k Y] [AddCommGroup E] [Module k E] where
  Q : LinearMap.BilinForm k T
  F : LinearMap.BilinForm k E
  f : T →ₗ[k] Z
  p : Z →ₗ[k] E
  r : Y →ₗ[k] E
  pull : T →ₗ[k] Y
  proj : Y →ₗ[k] T
  lift : T →ₗ[k] Y
  test : Z →ₗ[k] Y
  L : Submodule k E
  a : k
  nonzero : a ≠ 0
  qreg : Q.Nondegenerate
  qrefl : Q.IsRefl
  freg : F.Nondegenerate
  square : ∀ x, r (pull x) = p (f x)
  detected : Function.Injective p
  split : ∀ y, r y = 0 → pull (proj y) = y
  linj : Function.Injective lift
  scaling : ∀ x, f x = 0 → lift (a • x) = pull x
  primitive : ∀ x, r (lift x) ∈ F.orthogonal L
  bundle : p.range ⊔ L = ⊤
  adjoint : ∀ z x, Q (proj (test z)) x = F (p z) (r (lift x))

universe u

/-- An arbitrary orthogonal descent system. N is the desired step,
U the inverse image of the shifted step under the Lefschetz map, and
F the first support step. The auxiliary F may be zero for a trivial
stage U=N. The degree can encode any grading giving strict descent. -/
structure Stages (k : Type*) (ι : Type u) (V : ι → Type*) [Field k]
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] where
  degree : ι → ℕ
  N : ∀ i, Submodule k (V i)
  U : ∀ i, Submodule k (V i)
  F : ∀ i, Submodule k (V i)
  Q : ∀ i, LinearMap.BilinForm k (V i)
  refl : ∀ i, (Q i).IsRefl
  forward : ∀ i, N i ≤ U i
  firstReg : ∀ i, Disjoint (F i) ((Q i).orthogonal (F i))
  source : ι → Type u
  prev : ∀ i, source i → ι
  push : ∀ i a, V (prev i a) →ₗ[k] V i
  back : ∀ i a, V i →ₗ[k] V (prev i a)
  drop : ∀ i a, degree (prev i a) < degree i
  adjoint : ∀ i a y x, Q i (push i a y) x = Q (prev i a) y (back i a x)
  generate : ∀ i, F i ≤ ⨆ a, (push i a).range
  pushN : ∀ i a x, x ∈ N (prev i a) → push i a x ∈ N i
  backU : ∀ i a x, x ∈ U i → back i a x ∈ U (prev i a)
  primitive : ∀ i, Disjoint (N i) ((Q i).orthogonal (N i)) ∨
    ∃ j, degree j < degree i ∧
      ∃ (L : V j →ₗ[k] V i) (P : V i →ₗ[k] V j),
        (∀ y x, Q i (L y) x = Q j y (P x)) ∧
        (∀ y ∈ N j, L y ∈ N i) ∧ (∀ x ∈ N i, P x ∈ U j) ∧
        Disjoint (N i ⊓ P.ker) ((Q i).orthogonal (N i ⊓ P.ker))

namespace Stages

variable {k ι : Type*} {V : ι → Type*} [Field k]
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

/-- First support for all inverse classes. Trivial stages need no test. -/
def First (S : Stages k ι V) : Prop := ∀ i, S.U i ≤ S.F i ∨ S.U i = S.N i

end Stages

/-- The projected tests give precisely the dual image of the center. -/
def Claim.recovery : Prop :=
  ∀ {k T Z Y E : Type*} [Field k]
    [AddCommGroup T] [Module k T] [AddCommGroup Z] [Module k Z]
    [AddCommGroup Y] [Module k Y] [AddCommGroup E] [Module k E]
    [FiniteDimensional k T] (D : Comparison k T Z Y E),
    (D.proj.comp D.test).range = D.Q.orthogonal D.f.ker

/-- The same comparison after an adjoint trace, for a graph center. -/
def Claim.trace : Prop :=
  ∀ {k T Z Y E X : Type*} [Field k]
    [AddCommGroup T] [Module k T] [AddCommGroup Z] [Module k Z]
    [AddCommGroup Y] [Module k Y] [AddCommGroup E] [Module k E]
    [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    (D : Comparison k T Z Y E) (B : LinearMap.BilinForm k X),
    B.Nondegenerate → B.IsRefl → ∀ (l : X →ₗ[k] T) (b : T →ₗ[k] X),
    (∀ t x, B (b t) x = D.Q t (l x)) →
    (b.comp (D.proj.comp D.test)).range = B.orthogonal (D.f.comp l).ker

/-- A first support condition detected in either space, including for
a single center of top cohomology rank one. -/
def Claim.transfer : Prop :=
  ∀ {k T Z Y E X : Type*} [Field k]
    [AddCommGroup T] [Module k T] [AddCommGroup Z] [Module k Z]
    [AddCommGroup Y] [Module k Y] [AddCommGroup E] [Module k E]
    [AddCommGroup X] [Module k X] [FiniteDimensional k X]
    (D : Comparison k T Z Y E) (B : LinearMap.BilinForm k X),
    B.Nondegenerate → B.IsRefl → ∀ (l : X →ₗ[k] T) (b : T →ₗ[k] X),
    (∀ t x, B (b t) x = D.Q t (l x)) →
    ∀ (N : Submodule k Y) (M : Submodule k X), M.comap (b.comp D.proj) = N →
    (D.test.range ≤ N ↔ B.orthogonal (D.f.comp l).ker ≤ M)

/-- Defects are viewed as images in the ambient quotients. -/
def Claim.quotient : Prop :=
  ∀ {k Y X : Type*} [Field k]
    [AddCommGroup Y] [Module k Y] [AddCommGroup X] [Module k X]
    (U N : Submodule k Y) (A M : Submodule k X)
    (b : Y →ₗ[k] X) (h : N ≤ M.comap b), U.map b = A →
    (U.map N.mkQ).map (N.mapQ M b h) = A.map M.mkQ ∧
    (Function.Injective (N.mapQ M b h) ↔ M.comap b = N)

/-- If the first step holds, adjoint descent establishes all the
steps and nondegeneracy on each of them simultaneously. -/
def Claim.descent : Prop :=
  ∀ {k ι : Type*} {V : ι → Type*} [Field k]
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, FiniteDimensional k (V i)] (S : Stages k ι V), S.First →
    ∀ i, S.U i = S.N i ∧ IsCompl (S.N i) ((S.Q i).orthogonal (S.N i))

end TruthMines.Results.AdjointSupport
