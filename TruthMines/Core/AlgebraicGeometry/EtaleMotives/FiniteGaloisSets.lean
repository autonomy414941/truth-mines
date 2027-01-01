module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GaloisDescent
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Finite continuous Galois sets

The stabilizer of each point is open; its fixed field is finite separable.
Consequently the descent algebra of a finite continuous Galois set is finite
étale over the base field. Its geometric points are exactly the original
points, with their original Galois action.

Reference: Stacks Project, Lemma 58.2.2 (03QR), and the finite-set equivalence
assertion of Lemma 58.6.3 (0BNE).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

universe u

variable (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (X : Type u) [MulAction (Ω ≃ₐ[K] Ω) X]
variable [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul (Ω ≃ₐ[K] Ω) X]

/-- The orbit representative stabilizer is recovered from its fixed field. -/
theorem orbitField_fixingSubgroup (i : OrbitIndex K Ω X) :
    (orbitField K Ω X i).fixingSubgroup = MulAction.stabilizer (Ω ≃ₐ[K] Ω) i.out := by
  let H : ClosedSubgroup (Ω ≃ₐ[K] Ω) :=
    ⟨MulAction.stabilizer _ i.out, (MulAction.stabilizer _ i.out).isClosed_of_isOpen
      (stabilizer_isOpen _ i.out)⟩
  exact InfiniteGalois.fixingSubgroup_fixedField H

/-- The orbit fixed fields of a continuous action on a discrete set are finite
separable extensions of the base field. -/
instance orbitField_finite (i : OrbitIndex K Ω X) :
    Module.Finite K (orbitField K Ω X i) := by
  apply (InfiniteGalois.isOpen_iff_finite _).mp
  rw [orbitField_fixingSubgroup]
  exact stabilizer_isOpen _ i.out

/-- Finite continuous Galois sets descend to finite étale algebras. -/
instance equivariantFunctions_etale [Finite X] :
    Algebra.Etale K (equivariantFunctions (K := K) (Ω := Ω) X) := by
  classical
  refine (Algebra.Etale.iff_exists_algEquiv_prod K _).mpr
    ⟨OrbitIndex K Ω X, inferInstance, fun i ↦ orbitField K Ω X i, inferInstance,
      inferInstance, orbitCoordinatesEquiv K Ω X, ?_⟩
  intro i
  exact ⟨inferInstance, Algebra.isSeparable_tower_bot_of_isSeparable K
    (orbitField K Ω X i) Ω⟩

instance equivariantFunctions_finite [Finite X] :
    Module.Finite K (equivariantFunctions (K := K) (Ω := Ω) X) :=
  Algebra.FormallyUnramified.finite_of_free K _

section Evaluation

attribute [local instance] algHomPostcompositionAction

omit [IsSepClosure K Ω] [TopologicalSpace X] [DiscreteTopology X]
  [ContinuousSMul (Ω ≃ₐ[K] Ω) X] in
/-- Evaluation at a point of a Galois set, giving an algebra homomorphism from the descent
algebra into the separable closure. -/
def setEvaluation (x : X) : equivariantFunctions (K := K) (Ω := Ω) X →ₐ[K] Ω :=
  (Pi.evalAlgHom K (fun _ : X ↦ Ω) x).comp (equivariantFunctions X).val

omit [IsSepClosure K Ω] [TopologicalSpace X] [DiscreteTopology X]
  [ContinuousSMul (Ω ≃ₐ[K] Ω) X] in
@[simp] theorem setEvaluation_apply (x : X)
    (f : equivariantFunctions (K := K) (Ω := Ω) X) :
    setEvaluation K Ω X x f = f.val x := rfl

omit [IsSepClosure K Ω] [TopologicalSpace X] [DiscreteTopology X]
  [ContinuousSMul (Ω ≃ₐ[K] Ω) X] in
theorem setEvaluation_smul (g : Ω ≃ₐ[K] Ω) (x : X) :
    setEvaluation K Ω X (g • x) = g • setEvaluation K Ω X x := by
  ext f
  exact equivariantFunctions_apply_smul f g x

omit [IsSepClosure K Ω] [TopologicalSpace X] [DiscreteTopology X]
  [ContinuousSMul (Ω ≃ₐ[K] Ω) X] in
private theorem setEvaluation_orbit (i : OrbitIndex K Ω X) (g : Ω ≃ₐ[K] Ω) :
    setEvaluation K Ω X (g • i.out) =
      ((g.toAlgHom.comp (orbitField K Ω X i).val).comp
        (Pi.evalAlgHom K (orbitField K Ω X ·) i)).comp
        (orbitCoordinates K Ω X) := by
  ext f
  exact equivariantFunctions_apply_smul f g i.out

private theorem setEvaluation_orbit_injective [Finite X] (i j : OrbitIndex K Ω X)
    (g h : Ω ≃ₐ[K] Ω)
    (he : setEvaluation K Ω X (g • i.out) = setEvaluation K Ω X (h • j.out)) :
    g • i.out = h • j.out := by
  classical
  rw [setEvaluation_orbit, setEvaluation_orbit] at he
  have hp :
      (⟨i, g.toAlgHom.comp (orbitField K Ω X i).val⟩ :
        Σ q : OrbitIndex K Ω X, orbitField K Ω X q →ₐ[K] Ω) =
      ⟨j, h.toAlgHom.comp (orbitField K Ω X j).val⟩ := by
    apply productFiberEquiv.injective
    ext a
    obtain ⟨f, rfl⟩ := (orbitCoordinates_bijective K Ω X).2 a
    exact DFunLike.congr_fun he f
  have hij : i = j := congrArg Sigma.fst hp
  subst j
  have hemb : g.toAlgHom.comp (orbitField K Ω X i).val =
      h.toAlgHom.comp (orbitField K Ω X i).val :=
    eq_of_heq (Sigma.mk.inj hp).2
  have hstab : h⁻¹ * g ∈ MulAction.stabilizer (Ω ≃ₐ[K] Ω) i.out := by
    rw [← orbitField_fixingSubgroup K Ω X]
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro a ha
    have hh := DFunLike.congr_fun hemb ⟨a, ha⟩
    change g a = h a at hh
    change h.symm (g a) = a
    rw [hh, AlgEquiv.symm_apply_apply]
  have hh := MulAction.mem_stabilizer_iff.mp hstab
  have hh' : h⁻¹ • (g • i.out) = i.out := by simpa only [mul_smul] using hh
  exact inv_smul_eq_iff.mp hh'

/-- The descent algebra recovers every point of a finite continuous Galois
set by actual algebra evaluation, bijectively. -/
theorem setEvaluation_bijective [Finite X] :
    Function.Bijective (setEvaluation K Ω X) := by
  classical
  constructor
  · intro x y hxy
    let i := orbitIndex K Ω X x
    let j := orbitIndex K Ω X y
    let g := orbitTransport K Ω X x
    let h := orbitTransport K Ω X y
    have hg : g • i.out = x := orbitTransport_smul K Ω X x
    have hh : h • j.out = y := orbitTransport_smul K Ω X y
    rw [← hg, ← hh]
    exact setEvaluation_orbit_injective K Ω X i j g h (by rwa [hg, hh])
  · intro f
    let e := orbitCoordinatesEquiv K Ω X
    obtain ⟨⟨i, ψ⟩, hψ, _⟩ := existsUnique_product_factor (f.comp e.symm.toAlgHom)
    obtain ⟨g, hg⟩ := exists_automorphism_extending (orbitField K Ω X i) ψ
    refine ⟨g • i.out, ?_⟩
    rw [setEvaluation_orbit, hg]
    ext a
    have h := DFunLike.congr_fun hψ (e a)
    simpa [e, orbitCoordinatesEquiv] using h.symm

/-- The canonical bijection from a finite continuous Galois set to its
descent algebra's geometric points. -/
def setEvaluationEquiv [Finite X] :
    X ≃ (equivariantFunctions (K := K) (Ω := Ω) X →ₐ[K] Ω) :=
  Equiv.ofBijective _ (setEvaluation_bijective K Ω X)

@[simp] theorem setEvaluationEquiv_apply [Finite X] (x : X)
    (f : equivariantFunctions (K := K) (Ω := Ω) X) :
    setEvaluationEquiv K Ω X x f = f.val x := rfl

theorem setEvaluationEquiv_smul [Finite X] (g : Ω ≃ₐ[K] Ω) (x : X) :
    setEvaluationEquiv K Ω X (g • x) = g • setEvaluationEquiv K Ω X x :=
  setEvaluation_smul K Ω X g x

end Evaluation

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
