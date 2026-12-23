module

public import TruthMines.HodgeChernLifting.Semiregularity

/-!
# Semiregularity on the commutant of the tangent frame

A degree-two class coming from a natural transformation of the identity
commutes with all degree-one endomorphisms. Here it suffices to commute,
in cohomology on the closed fibre, with just the chosen frame. Under
the dimension and minor tests, semiregularity detects all such classes
even though its full kernel is large.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting.Ambient

open IsLocalRing Module

variable {A R U W ι K S J : Type*} [CommRing A] [IsLocalRing A] [Ring R] [Algebra A R]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  {C : Frame A U W ι} (P : Ambient C R)

/-- Commutation with each marked class up to a coboundary upon reduction. -/
def commutes (z : W) : Prop :=
  ∀ i, P.two z * P.one (C.v i) - P.one (C.v i) * P.two z ∈
    LinearMap.range P.D ⊔ thick R (maximalIdeal A)

variable [Fintype ι] [Field K] [CharZero K] [Algebra K A] [Module K W]
  [IsScalarTower K A W] (ρ : A →ₐ[K] K) (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
  (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))

omit [Module K W] [IsScalarTower K A W] in
include hρ hv in
theorem commutes_pairing {z : W} (hz : P.commutes z)
    (τ : R →ₗ[A] A) (T : IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom)
    (c : ι → A) : P.pairing τ c z ∈ maximalIdeal A := by
  let v := P.one (mix c C.v)
  let u := P.two z
  let g := (LinearMap.mulLeft A u - LinearMap.mulRight A u).comp P.one
  have hc : g (mix c C.v) ∈ LinearMap.range P.D ⊔ thick R (maximalIdeal A) := by
    rw [← mix_map, mix_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hz i)
  have hd : P.D v ∈ thick R (maximalIdeal A) := by
    unfold v
    rw [← P.differential]
    exact thick_map P.two (C.mixed_cycle hv c)
  have h : τ ((u * v - v * u) * v) ∈ maximalIdeal A := P.exact_mul_mem τ T hc hd
  have e : τ (v * (u * v)) = τ (u * v * P.s v) := T.cyclic _ _
  have ev : P.s v = -v := P.odd _
  rw [sub_mul, map_sub, mul_assoc v, e, ev, mul_neg, map_neg, sub_neg_eq_add,
    ← two_mul, mul_assoc u] at h
  have h' := (hρ _).mpr h
  rw [map_mul, map_ofNat] at h'
  exact (hρ _).mp ((mul_eq_zero.mp h').resolve_left (by norm_num))

variable [Nontrivial ι] [Ring S] (hf : C.f ∈ thick W (maximalIdeal A))
  (F : J → Component P S)

/-- No semiregularity-kernel class can centralize the marked frame. -/
def detectsCommutant (ρ : A →ₐ[K] K) (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
    (hf : C.f ∈ thick W (maximalIdeal A)) (F : J → Component P S) : Prop :=
  ∀ z, C.boundaries.mkQ z ∈ P.kernel ρ hρ hf F → P.commutes z → z ∈ C.boundaries

include hv in
theorem detects_of_bound (hF : ∀ j, (F j).staysFiltered)
    [FiniteDimensional K (P.kernel ρ hρ hf F)]
    (hd : finrank K (P.kernel ρ hρ hf F) ≤ (Fintype.card ι + 1).choose 2)
    (ht : P.minorTraces ρ.toRingHom) :
    finrank K (P.kernel ρ hρ hf F) = (Fintype.card ι + 1).choose 2 ∧
      P.detectsCommutant ρ hρ hf F := by
  have h := kernel_bound P ρ hρ hf F hF hd
  have := h.1
  have hr : Residue ρ.toRingHom := ⟨fun r => ⟨algebraMap K A r,ρ.commutes r⟩,hρ⟩
  have hu : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr
      (show (2:K) ≠ 0 by norm_num)).map (algebraMap K A)
  let g : P.obstructionSpace →ₗ[K] P.kernel ρ hρ hf F :=
    Submodule.inclusion (P.obstruction_le_kernel ρ hρ hf F hF)
  have hi : Function.Injective g := Submodule.inclusion_injective _
  have le := P.lower_bound ρ hu hf hv hρ ht
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) (hd.trans le)
  refine ⟨le_antisymm hd (le.trans eq.le), ?_⟩
  intro z hz hc
  obtain ⟨y,hy⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hi
      ⟨C.boundaries.mkQ z,hz⟩
  have hz' : C.boundaries.mkQ z ∈ P.obstructionSpace :=
    (show y.val = C.boundaries.mkQ z from congrArg Subtype.val hy) ▸ y.property
  exact P.detect_squareSpan hr ht hv z (P.span_of_bound ρ hu hf hv hρ ht h.2 z hz')
    (P.commutes_pairing ρ hρ hv hc)

end TruthMines.HodgeChernLifting.Ambient
