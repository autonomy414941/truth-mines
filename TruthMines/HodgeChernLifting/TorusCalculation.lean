module

public import TruthMines.HodgeChernLifting.TorusModel
public import TruthMines.HodgeChernLifting.Full
import Mathlib.LinearAlgebra.StdBasis

/-!
# A non-smooth central fibre for the propagation theorem

Here the linear kernel is nonzero, every nonzero tangent has nonzero
primary obstruction, and the transverse family can be taken empty
because the marked cycles form an actual basis of the whole degree-one
space. The conclusion concerns this equivariant cohomology model.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Torus

open IsLocalRing Module
open scoped TensorProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (L : Submodule ℤ (Space ι × Space ι)) [DiscreteTopology L] [IsZLattice ℝ L]

omit [DecidableEq ι] in
private theorem full_primary {U W T : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] [Zero T]
    (C : Frame ℂ U W ι) (e : (ι → ℂ) ≃ₗ[ℂ] U) (h : ∀ r, mix r C.v = e r)
    (g : W → T) (hg : g 0 = 0) (hs : ∀ r : ι → ℂ, r ≠ 0 → g (C.square r) ≠ 0)
    (u : U) (hu : u ≠ 0) : C.prod u u ≠ 0 := by
  obtain ⟨r,rfl⟩ := e.surjective u
  intro he
  have hr : r ≠ 0 := by rintro rfl; exact hu (map_zero _)
  exact hs r hr (by rw [Frame.square,h,he,hg])

theorem all_obstructed (u : fixedSpace L 1) (hu : u ≠ 0) : (model L).prod u u ≠ 0 :=
  full_primary (model L) (tangentEquiv L) (mix_model L) Subtype.val rfl
    (fun r hr he => obstructed L r hr ((square_model L r).symm.trans he)) u hu

/-- The actual kernel of the ordinary trace on the fixed degree-two
cohomology, as a subspace of classes modulo boundaries. -/
abbrev modelKernel :=
  (realization L).kernel (AlgHom.id ℂ ℂ) special_residue (model_small L) (planeComponents L)

theorem marked_basis (i : ι) :
    ((Pi.basisFun ℂ ι).map (tangentEquiv L)) i = (model L).v i := by
  rw [Basis.map_apply, Pi.basisFun_apply]
  have e : Pi.single i (1:ℂ) = axis i := by
    funext j
    simp [Pi.single_apply,axis,eq_comm]
  rw [e]
  rfl

universe s

variable [Nontrivial ι]

/-- The complete fixed H¹ and a nonzero semiregularity kernel on the
same torus. The whole basis is obstructed, yet gives a finite flat
square-zero chart. -/
theorem model_calculation :
    finrank ℂ (fixedSpace L 1) = Fintype.card ι ∧
    (∀ u : fixedSpace L 1, u ≠ 0 → (model L).prod u u ≠ 0) ∧
    FiniteDimensional ℂ (modelKernel L) ∧
    finrank ℂ (modelKernel L) = (Fintype.card ι + 1).choose 2 ∧
    (realization L).detectsCommutant (AlgHom.id ℂ ℂ) special_residue (model_small L)
      (planeComponents L) ∧
    Propagates.{0,s} (model L) ∧ Represented.{s} (model L) := by
  have : IsPrecomplete (maximalIdeal ℂ) (fixedSpace L 1) := by
    rw [maximalIdeal_eq_bot]; exact IsPrecomplete.bot _
  have : IsHausdorff (maximalIdeal ℂ) (fixedSpace L 2) := by
    rw [maximalIdeal_eq_bot]; exact IsHausdorff.bot _
  have h := (modelComparison L).propagation separates_free separates_free
    (fun _ => Submodule.zero_mem _) (plane_filtered L)
  exact ⟨tangent_dimension L,all_obstructed L,h.1,h.2.1,h.2.2.2.1,h.2.2.2.2,
    h.2.2.2.2.of_basis _ (marked_basis L)⟩

end TruthMines.HodgeChernLifting.Torus
