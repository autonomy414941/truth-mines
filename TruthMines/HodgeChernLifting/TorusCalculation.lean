module

public import TruthMines.HodgeChernLifting.TorusModel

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

private theorem special_residue :
    ∀ a : ℂ, (AlgHom.id ℂ ℂ) a = 0 ↔ a ∈ maximalIdeal ℂ := by
  intro a
  rw [maximalIdeal_eq_bot, Ideal.mem_bot]
  rfl

private theorem special_thick {W : Type*} [AddCommGroup W] [Module ℂ W] {z : W}
    (h : z ∈ thick W (maximalIdeal ℂ)) : z = 0 := by
  simpa [thick,maximalIdeal_eq_bot] using h

variable [Nontrivial ι]

omit [DecidableEq ι] in
private theorem special_fibre {U W R : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W] [Ring R] [Algebra ℂ R]
    {C : Frame ℂ U W ι} (P : Ambient C R) (hf : C.f = 0) (hv : ∀ i, C.d (C.v i) = 0)
    (ht : P.minorTraces (RingHom.id ℂ))
    (hd : FiniteDimensional ℂ P.obstructionSpace ∧
      finrank ℂ P.obstructionSpace ≤ (Fintype.card ι + 1).choose 2) :
    finrank ℂ P.obstructionSpace = (Fintype.card ι + 1).choose 2 ∧
      C.normalForm 0 C.v := by
  have := hd.1
  have : IsPrecomplete (maximalIdeal ℂ) U := by
    rw [maximalIdeal_eq_bot]; exact IsPrecomplete.bot _
  have : IsHausdorff (maximalIdeal ℂ) W := by
    rw [maximalIdeal_eq_bot]; exact IsHausdorff.bot _
  have hf' : C.f ∈ thick W (maximalIdeal ℂ) := hf ▸ Submodule.zero_mem _
  have hv' (i : ι) : C.d (C.v i) ∈ thick W (maximalIdeal ℂ) :=
    (hv i) ▸ Submodule.zero_mem _
  refine ⟨le_antisymm hd.2 (P.lower_bound (AlgHom.id ℂ ℂ)
    (isUnit_iff_ne_zero.mpr (by norm_num)) hf' hv' special_residue ht), ?_⟩
  obtain ⟨x,hx,w,_,hw,H⟩ := normal_form_of_bound P (AlgHom.id ℂ ℂ)
    special_residue separates_free separates_free hf' hv' ht hd.2
  have ew : w = C.v := funext fun i => sub_eq_zero.mp (special_thick (hw i).1)
  rwa [special_thick hx, ew] at H

/-- The actual cohomology model realizes a fat point with n independent
tangent directions and n(n+1)/2 independent obstruction classes. -/
theorem model_calculation :
    finrank ℂ (fixedSpace L 1) = Fintype.card ι ∧
    (∀ u : fixedSpace L 1, u ≠ 0 → (model L).prod u u ≠ 0) ∧
    FiniteDimensional ℂ (realization L).obstructionSpace ∧
    finrank ℂ (realization L).obstructionSpace = (Fintype.card ι + 1).choose 2 ∧
    (model L).normalForm 0 (model L).v :=
  ⟨tangent_dimension L, all_obstructed L, (model_upper L).1, special_fibre
    (realization L) rfl (fun _ => rfl) (model_minors L) (model_upper L)⟩

end TruthMines.HodgeChernLifting.Torus
