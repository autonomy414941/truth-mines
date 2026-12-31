module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.TorusInjective
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.ScalarMatrices
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Primary
import Mathlib.Tactic.FinCases

/-!
# A nonzero small-extension obstruction on a compact complex torus

On the free rank-two module take scalar curvature the flat Kähler
form. An off-diagonal invariant first-order cochain has a nonzero
second-order obstruction. All semiregularity components annihilate it.
The first positive traced component has kernel precisely the classes
with zero cohomological trace.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Torus

open TorusHodge TorusHodge.Spectral TorusLefschetz Forms TorusHodgeRiemann
open CurvedAlgebra SecondOrder TensorProduct
open scoped ContDiff Manifold

attribute [local instance] torusChartedSpace torus_isRealManifold torus_isManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
  {n : ℕ} (B : Module.Basis (Fin n) ℂ E)
  (L : Submodule ℤ E) [DiscreteTopology L]

local notation "X" => ComplexTorus L
local notation "Ω" => SmoothExteriorRing E X
local notation "ins" => DirectSum.of (SmoothForm E X)
local notation "S" => scalarPair L (flatOmega_type11 B)

def positive : (S).toCurvedAlgebra.DifferentialIdeal where
  sub := (S).I
  homogeneous := (S).homogeneous
  stable := (S).stable
  left := (filtration E X 1).left
  right := (filtration E X 1).right

theorem commutative : (S).toCurvedAlgebra.GradedComm := gradedComm (E := E) (M := X)

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- Arbitrary matrix size, scalar Kähler curvature. -/
abbrev matrixPair := (positive B L).matrixPair ι (S).contains

abbrev tracedSigma := (positive B L).matrixSigma ι (S).contains (commutative B L)

variable [IsZLattice ℝ L]

theorem tracedSigma_one_eq_zero (hn : 3 ≤ n) (z : (matrixPair B L ι).lieQuotient.cycles 2) :
    tracedSigma B L ι 1 ((matrixPair B L ι).lieQuotient.toH 2 z) = 0 ↔
      (S).lieQuotient.toH 2 ((positive B L).traceCycle ι (S).contains z) = 0 := by
  have he := (positive B L).matrixSigma_apply ι (S).contains (commutative B L) 1 z
  exact (iff_of_eq (congrArg (· = 0) he)).trans (map_eq_zero_iff _ (sigma_one_injective L B hn))

local notation "P" => matrixPair B L (Fin 2)

/-- The traced first positive component is nonzero on the very same
pair used for the second-order obstruction below. -/
theorem tracedSigma_one_ne_zero (hn : 3 ≤ n) : tracedSigma B L (Fin 2) 1 ≠ 0 := by
  intro e
  apply (nonvanishing B L hn).2
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ : ∃ z : (S).lieQuotient.cycles 2, (S).lieQuotient.toH _ z = x :=
    Submodule.mkQ_surjective _ x
  let w : (P).lieQuotient.cycles 2 := by
    refine ⟨!![z.val,0;0,0], ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · exact z.property.1
      all_goals exact Submodule.zero_mem _
    · intro i j
      change (S).D ((!![z.val,0;0,0] : Matrix (Fin 2) (Fin 2) Ω) i j) ∈ (S).I
      fin_cases i <;> fin_cases j
      · exact z.property.2
      all_goals simp
  have eq : (positive B L).traceCycle (Fin 2) (S).contains w = z := by
    apply Subtype.ext
    change ( !![z.val,0;0,0] : Matrix (Fin 2) (Fin 2) Ω).trace = z.val
    simp [Matrix.trace, Fin.sum_univ_two]
  have h := (tracedSigma_one_eq_zero B L (Fin 2) hn w).mp (by rw [e]; rfl)
  rw [eq] at h
  rw [h,map_zero]
  rfl

private def first (a b : Alt 1 E) : Matrix (Fin 2) (Fin 2) Ω :=
  !![0, ins 1 (invariant L a); ins 1 (invariant L b), 0]

omit [IsZLattice ℝ L] in
private theorem first_degree (a b : Alt 1 E) : first L a b ∈ (P).degree 1 := by
  intro i j
  change (first L a b) i j ∈ degree E X 1
  fin_cases i <;> fin_cases j
  · exact Submodule.zero_mem _
  · exact of_mem _
  · exact of_mem _
  · exact Submodule.zero_mem _

omit [IsZLattice ℝ L] in
private theorem first_closed (a b : Alt 1 E) : (P).D (first L a b) = 0 := by
  apply Matrix.ext
  intro i j
  change smoothExteriorDifferential ((first L a b) i j) = 0
  fin_cases i <;> fin_cases j <;>
    simp [first, smoothExteriorDifferential_of, invariant_closed]

private theorem first_obstructed (a b : Alt 1 E)
    (hw : K (wedgeCovector a b) = weight 2 0 • wedgeCovector a b)
    (hne : wedgeCovector a b ≠ 0) (u : Matrix (Fin 2) (Fin 2) Ω) :
    first L a b * first L a b - (P).D u ∉ (P).I := by
  intro h
  have H : FilteredSum 1 ((first L a b * first L a b) 0 0 - smoothExteriorDifferential (u 0 0)) :=
    h 0 0
  rw [Matrix.mul_apply, Fin.sum_univ_two] at H
  change FilteredSum 1 (0 * 0 + ins 1 (invariant L a) * ins 1 (invariant L b) -
    smoothExteriorDifferential (u 0 0)) at H
  rw [zero_mul,zero_add,smoothExterior_of_mul,wedge_invariant] at H
  have hf := invariant_mod_filtration L (k := 1) (a := wedgeCovector a b) _ H
  have e := hf 0 (by decide)
  rw [isolateWeight_eq_of_eigen K 2 0 0 (by decide) hw,ite_eq_left rfl] at e
  exact hne e

/-- On the rank-two free module over the torus, a concrete solution
over the dual numbers fails to lift over ℂ[t]/(t³). Its nonzero
obstruction lies in the kernel of every semiregularity component. -/
theorem obstructed (hn : 2 ≤ n) :
    ∃ (a : Matrix (Fin 2) (Fin 2) Ω)
      (h : (P).Lift (m ℂ) (J ℂ) (t ℂ ⊗ₜ[ℂ] a)),
      h.obstructionTensor ≠ 0 ∧
      (¬ ∃ y, t ℂ ⊗ₜ[ℂ] a - y ∈ coefficients (J ℂ) ((P).degree 1) ∧
        (P).MaurerCartan (m ℂ) y) ∧
      (∀ k, ((P).sigma k).lTensor ((J ℂ).restrictScalars ℂ) h.obstructionTensor = 0) ∧
      ∀ k, (tracedSigma B L (Fin 2) k).lTensor ((J ℂ).restrictScalars ℂ) h.obstructionTensor = 0 := by
  obtain ⟨a,b,hw,hne⟩ := exists_anti_pair B hn
  have ha := first_degree B L a b
  have hd := first_closed B L a b
  have h := (P).firstOrder ha hd
  have he := (P).primary_nonzero ha hd (fun u _ => first_obstructed B L a b hw hne u)
  refine ⟨first L a b,h,he,fun e => he (h.tensor_eq_zero_iff.mpr e),h.sigma_tensor,?_⟩
  exact fun k => ((positive B L).matrixTrace (Fin 2) (S).contains (commutative B L)).sigmaTo_obstruction
    h k _ ((positive B L).matrixTarget_le (Fin 2) (S).contains (commutative B L) k)

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Torus
