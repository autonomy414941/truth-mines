module

public import TruthMines.HodgeChernLifting.Semiregularity

/-!
# Propagation over a Hodge locus through a non-smooth fibre

This is a theorem about formal curved cochains. In particular no
algebraization or existence of an object with prescribed Chern
character is presumed in the statement.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing Module

universe u v

variable {A R U W ι K S J : Type*} [CommRing A] [IsLocalRing A]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  [Fintype ι] [DecidableEq ι] {C : Frame A U W ι}

/-- Simultaneous solution over A, with uniform finite flat charts
on the translated frame. The coordinate description of the equivalence
specifies its action on every local test algebra. -/
structure Propagates (C : Frame A U W ι) : Prop where
  finite : Module.Finite A (ChartAlgebra A ι)
  free : Module.Free A (ChartAlgebra A ι)
  flat : Module.Flat A (ChartAlgebra A ι)
  degree : finrank A (ChartAlgebra A ι) = Fintype.card ι + 1
  charts : ∃ x ∈ thick U (maximalIdeal A), ∃ w : ι → U,
    C.f + C.d x + C.prod x x = 0 ∧
    (∀ i, w i - C.v i ∈ thick U (maximalIdeal A) ∧ C.linearAt x (w i) = 0) ∧
    ∀ {κ : Type u} [Fintype κ] (h : κ → U), C.transverse h →
    ∀ {B : Type v} [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)],
      ∃ e : (ChartAlgebra A ι →ₐ[A] B) ≃ C.points x w h B,
        ∀ φ, (e φ).val = (fun i => φ (parameter A i), 0)

variable [Ring R] [Algebra A R] [Ring S]
  [Field K] [CharZero K] [Algebra K A] [Module K W] [IsScalarTower K A W]
  [Algebra ℚ A] [Nontrivial ι]
  [IsPrecomplete (maximalIdeal A) U] [IsHausdorff (maximalIdeal A) W]
  (P : Ambient C R)

/-- The geometric dimension bound and the degree-four pairings produce
a finite flat chart even when there are more residual obstruction
classes than marked tangent directions. -/
theorem propagate_of_bound (ρ : A →ₐ[K] K) (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
    (hs : SeparatesReduction A R) (hs' : SeparatesReduction A W)
    (hf : C.f ∈ thick W (maximalIdeal A))
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (ht : P.minorTraces ρ.toRingHom)
    (hd : FiniteDimensional K P.obstructionSpace ∧
      finrank K P.obstructionSpace ≤ (Fintype.card ι + 1).choose 2) :
    Propagates C := by
  have := hd.1
  obtain ⟨x,hx,w,he,hw,H⟩ := normal_form_of_bound P ρ hρ hs hs' hf hv ht hd.2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := chart_finite_flat A ι
  refine ⟨h₁,h₂,h₃,h₄,x,hx,w,he,hw,?_⟩
  intro κ _ h hh B _ _ _ _
  exact ⟨H.pointsEquiv hh, H.pointsEquiv_apply hh⟩

/-- **Hodge-locus propagation criterion.** Assume the total classes
stay in the required filtration steps, and the kernel of the
corresponding semiregularity components in central H² has dimension
at most n(n+1)/2. The minor pairings force equality, every nonzero
marked tangent has nonzero primary obstruction, and nonetheless the
object and the entire marked frame lift over the original base. -/
theorem propagate (ρ : A →ₐ[K] K) (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
    (hs : SeparatesReduction A R) (hs' : SeparatesReduction A W)
    (hf : C.f ∈ thick W (maximalIdeal A))
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (F : J → Component P S) (hF : ∀ j, (F j).staysFiltered)
    [FiniteDimensional K (P.kernel ρ hρ hf F)]
    (hd : finrank K (P.kernel ρ hρ hf F) ≤ (Fintype.card ι + 1).choose 2)
    (ht : P.minorTraces ρ.toRingHom) :
    finrank K (P.kernel ρ hρ hf F) = (Fintype.card ι + 1).choose 2 ∧
    (∀ a : ι → A, (∃ i, ρ (a i) ≠ 0) → C.square a ∉ C.boundaries) ∧
    Propagates C := by
  have h := kernel_bound P ρ hρ hf F hF hd
  have := h.1
  have hr : Residue ρ.toRingHom := ⟨fun r => ⟨algebraMap K A r,ρ.commutes r⟩,hρ⟩
  have hu : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr
      (show (2:K) ≠ 0 by norm_num)).map (algebraMap K A)
  refine ⟨le_antisymm hd ?_,P.primary_nonzero ρ.toRingHom hu hr hv ht,
    propagate_of_bound P ρ hρ hs hs' hf hv ht h⟩
  exact (P.lower_bound ρ hu hf hv hρ ht).trans
    (LinearMap.finrank_le_finrank_of_injective
      (Submodule.inclusion_injective (P.obstruction_le_kernel ρ hρ hf F hF)))

end TruthMines.HodgeChernLifting
