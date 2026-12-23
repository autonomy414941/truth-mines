module

public import TruthMines.HodgeChernLifting.Projection
public import TruthMines.HodgeChernLifting.Full

/-!
# The finite flat slice with extra parameters

An arbitrary family of extra coordinates may be fixed over the base.
The same formal theorem then computes the entire fibre whenever the
remaining marked and transverse directions are coordinates there.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing Module

variable {A R U W ι K S J M : Type*} [CommRing A] [IsLocalRing A]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  [AddCommGroup M] [Module A M]
  [Fintype ι] [DecidableEq ι] {C : Frame A U W ι}

private theorem separates_prod (hw : SeparatesReduction A W) (hm : SeparatesReduction A M) :
    SeparatesReduction A (W × M) := by
  intro z h
  exact Frame.thick_prod (hw z.1 fun l => h (l.comp (LinearMap.fst A W M)))
    (hm z.2 fun l => h (l.comp (LinearMap.snd A W M)))

variable [Ring R] [Algebra A R] [Ring S]
  [Field K] [CharZero K] [Algebra K A] [Module K W] [IsScalarTower K A W]
  [Module K M] [IsScalarTower K A M]
  [Algebra ℚ A] [Nontrivial ι]
  [IsPrecomplete (maximalIdeal A) U] [IsHausdorff (maximalIdeal A) W]
  [IsHausdorff (maximalIdeal A) M] (P : Ambient C R)

/-- **Lifting with extra parameters.** Fix additional coordinates whose
restriction to the central cycles is surjective and which vanish on
the marked frame modulo the maximal ideal. For every small value of
these coordinates the same finite flat charts persist in that fibre. -/
theorem propagate_prescribed (ρ : A →ₐ[K] K) (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
    (hs : SeparatesReduction A R) (hs' : SeparatesReduction A W)
    (hf : C.f ∈ thick W (maximalIdeal A))
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (F : J → Component P S) (hF : ∀ j, (F j).staysFiltered)
    [FiniteDimensional K (P.kernel ρ hρ hf F)]
    (hd : finrank K (P.kernel ρ hρ hf F) ≤ (Fintype.card ι + 1).choose 2)
    (ht : P.minorTraces ρ.toRingHom) (hm : SeparatesReduction A M)
    (p : U →ₗ[A] M) (hp : C.freeCoordinates p) (t : M) (h : t ∈ thick M (maximalIdeal A)) :
    Propagates (C.prescribed p t) := by
  have := Frame.hausdorff_prod (W := W) (M := M) (maximalIdeal A)
  refine propagate_of_bound (P.prescribed p t) ρ hρ hs (separates_prod hs' hm)
    (Frame.thick_prod hf (Submodule.neg_mem _ h))
    (fun i => Frame.thick_prod (hv i) (hp.1 i)) ?_
    (P.prescribed_bound p t hp (kernel_bound P ρ hρ hf F hF hd))
  intro i j hij
  obtain ⟨τ,r,H⟩ := ht i j hij
  exact ⟨τ,r,H.trace,H.nonzero,H.formula⟩

end TruthMines.HodgeChernLifting
