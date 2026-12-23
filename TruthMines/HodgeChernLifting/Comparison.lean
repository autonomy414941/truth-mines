module

public import TruthMines.HodgeChernLifting.Hodge
public import TruthMines.HodgeChernLifting.FixedTangent

/-!
# Propagation from the central equivariant Dolbeault algebra

The comparisons below involve only the special-fibre classes, their
products and the restrictions of the stated trace maps. In particular
we do not require the family algebra to be formal, its multiplication
to be constant, or its differential to vanish.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Torus

open IsLocalRing Module

variable {A R U W ι S J : Type*} [CommRing A] [IsLocalRing A]
  [Ring R] [Algebra A R] [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  [Algebra ℂ A] [Module ℂ W] [IsScalarTower ℂ A W] [Ring S]
  [Fintype ι] {C : Frame A U W ι} {P : Ambient C R}
  (L : Submodule ℤ (Space ι × Space ι)) [DiscreteTopology L] [IsZLattice ℝ L]

/-- Comparison in bidegrees (0,2) and (0,4). The map on the quotient
by boundaries need only be faithful on cycles. The trace comparisons
are required there, and the product comparison only on squares of
the marked cycles. -/
structure Comparison (ρ : A →ₐ[ℂ] ℂ) (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
    (hf : C.f ∈ thick W (maximalIdeal A)) (F : J → Component P S) where
  cl : (W ⧸ C.boundaries) →ₗ[ℂ] fixedSpace L 2
  faithful : ∀ z ∈ P.centralH2, cl z = 0 → z = 0
  marked : ∀ a, (cl (C.boundaries.mkQ (C.square a))).val = obstruction L (ρ ∘ a)
  degreeTwo : ∀ v : Fin 2 → Space ι × Space ι, ∃ j : J, ∀ z ∈ P.centralH2,
    (F j).sigma ρ hρ hf z = rep (cl z).val.trace v
  degreeFour : ∀ v : Fin 4 → Space ι × Space ι, ∃ τ : R →ₗ[A] A,
    IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom ∧
    ∀ a c, ρ (τ (P.two (C.square a) * P.two (C.square c))) =
      rep (k := 4) (compose (cl (C.boundaries.mkQ (C.square a))).val
        (cl (C.boundaries.mkQ (C.square c))).val).trace v

variable {L} [DecidableEq ι] {ρ : A →ₐ[ℂ] ℂ}
  {hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A} {hf : C.f ∈ thick W (maximalIdeal A)}
  {F : J → Component P S}

namespace Comparison

variable (T : Comparison L ρ hρ hf F)

include T

theorem minors : P.minorTraces ρ.toRingHom := by
  intro i j _
  obtain ⟨τ,ht,h⟩ := T.degreeFour (plane i j)
  refine ⟨τ, -8, ht, by norm_num, ?_⟩
  intro a c
  change ρ (τ (P.two (C.square a) * (P.one (mix c C.v) * P.one (mix c C.v)))) = _
  rw [← P.multiply]
  change ρ (τ (P.two (C.square a) * P.two (C.square c))) = _
  rw [h, T.marked, T.marked]
  exact quartic_trace L (ρ ∘ a) (ρ ∘ c) i j

theorem kernel_upper :
    FiniteDimensional ℂ (P.kernel ρ hρ hf F) ∧
    finrank ℂ (P.kernel ρ hρ hf F) ≤ (Fintype.card ι + 1).choose 2 := by
  let K := P.kernel ρ hρ hf F
  let g : K →ₗ[ℂ] Mat (H L 2) := (fixedSpace L 2).subtype.comp (T.cl.comp K.subtype)
  apply fixed_bound g (fun z => (T.cl z.val).property)
  · intro z
    refine rep_ext (a := (g z).trace) (b := 0) fun v => ?_
    obtain ⟨i,hi⟩ := T.degreeTwo v
    have h : (F i).sigma ρ hρ hf z.val = 0 :=
      congrFun (LinearMap.mem_ker.mp z.property.2) i
    rw [hi z.val z.property.1] at h
    change rep (T.cl z.val).val.trace v = _
    exact h.trans (congrArg (fun t : TruthMines.Core.Geometry.Hodge.TorusHodge.Alt 2
      (Space ι × Space ι) => t v) ((rep (L := L) (k := 2)).map_zero.symm))
  · intro z w he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply T.faithful _ (Submodule.sub_mem _ z.property.1 w.property.1)
    rw [map_sub, sub_eq_zero]
    exact Subtype.ext he

variable [Algebra ℚ A] [Nontrivial ι] [IsPrecomplete (maximalIdeal A) U]
  [IsHausdorff (maximalIdeal A) W]

/-- Every curved family with these central identifications and Hodge
conditions propagates. In particular there is no residual-dimension
or obstruction-spanning hypothesis left to check. -/
theorem propagation (hs : SeparatesReduction A R) (hs' : SeparatesReduction A W)
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (hF : ∀ j, (F j).staysFiltered) :
    FiniteDimensional ℂ (P.kernel ρ hρ hf F) ∧
    finrank ℂ (P.kernel ρ hρ hf F) = (Fintype.card ι + 1).choose 2 ∧
    (∀ a : ι → A, (∃ i, ρ (a i) ≠ 0) → C.square a ∉ C.boundaries) ∧
    P.detectsCommutant ρ hρ hf F ∧ Propagates C := by
  have h := T.kernel_upper
  have := h.1
  exact ⟨h.1, propagate P ρ hρ hs hs' hf hv F hF h.2 T.minors⟩

end Comparison
end TruthMines.HodgeChernLifting.Torus
