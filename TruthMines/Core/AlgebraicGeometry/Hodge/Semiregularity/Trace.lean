module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.SmallExtension

/-!
# Semiregularity with values in a trace complex

Bandiera–Lepri–Manetti, Definition 2.9 and the obstruction consequence
of Corollary 2.10. The trace may take values in an arbitrary graded
complex. Its image on I^(k+1)A is divided out before taking cohomology.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair

open DirectSum TensorProduct

variable {K R V : Type*} [Field K] [Ring R] [Algebra K R] [AddCommGroup V] [Module K V]

/-- A trace with values in a graded cochain complex. -/
structure Trace (P : Pair K R) (V : Type*) [AddCommGroup V] [Module K V] where
  degree : ℤ → Submodule K V
  grading : Decomposition degree
  d : V →ₗ[K] V
  raises : ∀ i, ∀ y ∈ degree i, d y ∈ degree (i+1)
  sq : ∀ y, d (d y) = 0
  tr : R →ₗ[K] V
  homogeneous : ∀ i, ∀ z ∈ P.degree i, tr z ∈ degree i
  chain : ∀ z, tr (P.D z) = d (tr z)
  cyclic : ∀ z ∈ P.commutators, tr z = 0

attribute [instance] Trace.grading

variable {P : Pair K R}

namespace Trace

variable (T : P.Trace V)

theorem project (i : ℤ) (z : R) :
    (decompose T.degree (T.tr z) i : V) = T.tr (GradedAlgebra.proj P.degree i z) := by
  induction z using Decomposition.inductionOn P.degree with
  | zero => simp
  | @homogeneous j z =>
    have h := T.homogeneous j _ z.property
    rw [GradedAlgebra.proj_apply]
    by_cases h' : j = i
    · subst j
      rw [decompose_of_mem_same _ h, decompose_of_mem_same _ z.property]
    · rw [decompose_of_mem_ne _ h h', decompose_of_mem_ne _ z.property h', map_zero]
  | add x y hx hy =>
    rw [map_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy, map_add, map_add]

/-- The trace target truncated by the actual image of the product
filtration. No strictness of the original trace is assumed. -/
def target (k : ℕ) : QuotientData T.degree T.d where
  N := (P.I^(k+1) * ⊤).map T.tr
  graded i y hy := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨_,P.ideal_graded _ i z hz, (T.project i z).symm⟩
  stable y hy := by
    obtain ⟨z,hz,rfl⟩ := hy
    exact ⟨_,P.ideal_stable _ z hz,T.chain z⟩
  square y := by rw [T.sq]; exact Submodule.zero_mem _

theorem truncation_mem (k : ℕ) {z : R} (hz : z ∈ P.truncation k) :
    T.tr z ∈ (T.target k).N := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add,T.cyclic x hx,zero_add]
  exact ⟨y,hy,rfl⟩

/-- The trace passes from the universal cyclic complex to this target. -/
def onCycles (k : ℕ) (Q : QuotientData T.degree T.d) (le : (T.target k).N ≤ Q.N) (n : ℤ) :
    (P.cyclicQuotient k).cycles n →ₗ[K] Q.cycles n :=
  (T.tr.comp ((P.cyclicQuotient k).cycles n).subtype).codRestrict _ (by
    intro z
    refine ⟨T.homogeneous _ _ z.property.1,?_⟩
    change T.d (T.tr z.val) ∈ Q.N
    rw [← T.chain]
    exact le (T.truncation_mem k z.property.2))

theorem on_boundaries (k : ℕ) (Q : QuotientData T.degree T.d) (le : (T.target k).N ≤ Q.N) (n : ℤ) (z : (P.cyclicQuotient k).cycles n)
    (hz : z.val ∈ (P.cyclicQuotient k).coboundaries n) :
    (T.onCycles k Q le n z).val ∈ Q.coboundaries n := by
  obtain ⟨v,hv,_,⟨u,hu,rfl⟩,he⟩ := Submodule.mem_sup.mp hz
  change T.tr z.val ∈ _
  rw [← he, map_add,T.chain]
  exact Submodule.add_mem_sup (le (T.truncation_mem k hv)) ⟨_,T.homogeneous _ _ hu, rfl⟩

/-- The induced map on Hⁿ of the truncated complexes. -/
def onH (k : ℕ) (Q : QuotientData T.degree T.d) (le : (T.target k).N ≤ Q.N) (n : ℤ) :
    (P.cyclicQuotient k).H n →ₗ[K] Q.H n :=
  Submodule.mapQ
    (((P.cyclicQuotient k).coboundaries n).comap ((P.cyclicQuotient k).cycles n).subtype)
    ((Q.coboundaries n).comap (Q.cycles n).subtype)
    (T.onCycles k Q le n) (fun z hz => T.on_boundaries k Q le n z hz)

variable [CharZero K]

/-- Semiregularity followed by the given trace. -/
def sigmaTo (k : ℕ) (Q : QuotientData T.degree T.d) (le : (T.target k).N ≤ Q.N) : P.lieQuotient.H 2 →ₗ[K] Q.H (2*(k:ℤ)+2) :=
  (T.onH k Q le _).comp (P.sigma k)

theorem sigmaTo_apply (k : ℕ) (Q : QuotientData T.degree T.d) (le : (T.target k).N ≤ Q.N)
    (z : P.lieQuotient.cycles 2) :
    T.sigmaTo k Q le (P.lieQuotient.toH 2 z) =
      (k.factorial : K)⁻¹ • Q.toH _ (T.onCycles k Q le _ (P.powerOnCycles k z)) := by
  rw [sigmaTo, LinearMap.comp_apply,P.sigma_apply, map_smul]
  rfl

variable {B C : Type*} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]

/-- **Annihilation for every trace map.** This lands in the cohomology
of V modulo any subcomplex containing Tr(I^(k+1)A). -/
theorem sigmaTo_obstruction {m J : Ideal B} {x : B ⊗[K] R}
    (h : P.Lift m J x) (k : ℕ) (Q : QuotientData T.degree T.d) (le : (T.target k).N ≤ Q.N) :
    (T.sigmaTo k Q le).lTensor (J.restrictScalars K) h.obstructionTensor = 0 := by
  apply subspace_tensor_ext
  intro l
  rw [extract_lTensor, h.extract_obstructionTensor, sigmaTo, LinearMap.comp_apply,
    h.sigma_obstruction, map_zero, map_zero]

/-- Semiregularity with the precise image filtration of Definition 2.9. -/
def sigma (k : ℕ) : P.lieQuotient.H 2 →ₗ[K] (T.target k).H (2*(k:ℤ)+2) :=
  T.sigmaTo k (T.target k) le_rfl

theorem sigma_obstruction {m J : Ideal B} {x : B ⊗[K] R}
    (h : P.Lift m J x) (k : ℕ) :
    (T.sigma k).lTensor (J.restrictScalars K) h.obstructionTensor = 0 :=
  T.sigmaTo_obstruction h k _ le_rfl

/-- Joint injectivity of the traced components suffices to lift
arbitrary inputs over the smaller ring. -/
theorem lift_of_semiregular {m : Ideal C} {q : B →ₐ[K] C} {y : C ⊗[K] R}
    (hq : Function.Surjective q) (h : Small (m.comap q) (RingHom.ker q))
    (hy : P.MaurerCartan m y)
    (Q : ℕ → QuotientData T.degree T.d) (le : ∀ k, (T.target k).N ≤ (Q k).N)
    (hinj : Function.Injective (fun a : P.lieQuotient.H 2 =>
      fun k => T.sigmaTo k (Q k) (le k) a)) :
    ∃ x : B ⊗[K] R, P.MaurerCartan (m.comap q) x ∧ q.toLinearMap.rTensor R x = y := by
  apply Pair.lift_of_semiregular hq h hy
  intro a b he
  apply hinj
  funext k
  exact congrArg (T.onH k (Q k) (le k) _) (congrFun he k)

end Trace
end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair
