module

public import TruthMines.HodgeChernLifting.Products
public import TruthMines.HodgeChernLifting.Primary
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Counting the obstruction kernel

For n marked cycles, the minor traces force at least n(n+1)/2
linearly independent classes in the semiregularity kernel. A matching
upper bound therefore proves the spanning condition for lifting.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing Module

variable {A R U W ι K : Type*} [CommRing A] [IsLocalRing A] [Ring R] [Algebra A R]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  {C : Frame A U W ι} (P : Ambient C R)

namespace Ambient

/-- The space in central degree-two cohomology surviving the linear tests.
Take the span after passing to classes, so the definition works with
any realization of the cochain spaces. -/
def obstructionSpace : Submodule A (W ⧸ C.boundaries) :=
  (Submodule.span A {z | P.residual z}).map C.boundaries.mkQ

theorem obstruction_mem {z : W} (hz : P.residual z) : C.boundaries.mkQ z ∈ P.obstructionSpace :=
  Submodule.mem_map.mpr ⟨z,Submodule.subset_span hz,rfl⟩

variable [Field K] [Algebra K A] [Module K W] [IsScalarTower K A W]
  [Fintype ι]

private def entries (A : Type*) [CommRing A] [Algebra K A] :
    (Sym2 ι → K) →ₗ[K] (ι → ι → A) where
  toFun f i j := algebraMap K A (f s(i,j))
  map_add' f g := by ext i j; simp
  map_smul' a f := by ext i j; simp [Algebra.smul_def]

omit [IsLocalRing A] [Fintype ι] in
private theorem entries_symm (f : Sym2 ι → K) (i j : ι) :
    entries A f i j = entries A f j i := by
  change algebraMap K A (f s(i,j)) = algebraMap K A (f s(j,i))
  rw [Sym2.eq_swap]

variable (ρ : A →ₐ[K] K)
  (h₂ : IsUnit (2:A)) (hf : C.f ∈ thick W (maximalIdeal A))
  (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))

private def products (ρ : A →ₐ[K] K) (h₂ : IsUnit (2:A))
    (hf : C.f ∈ thick W (maximalIdeal A))
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A)) : (Sym2 ι → K) →ₗ[K] P.obstructionSpace :=
  ((C.boundaries.mkQ.restrictScalars K).comp
    ((C.contract.restrictScalars K).comp (entries A))).codRestrict
    (P.obstructionSpace.restrictScalars K) (by
      intro f
      have h := (P.symmetric_contract ρ.toRingHom h₂ (entries A f) (entries_symm f)).1
      exact Submodule.mem_map.mpr ⟨_,(Submodule.span_mono (show Set.range C.square ⊆
        {z | P.residual z} from by
          rintro _ ⟨a,rfl⟩
          exact P.residual_square h₂ hf hv a)) h,rfl⟩)

variable [CharZero K] [Nontrivial ι]
  (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A) (ht : P.minorTraces ρ.toRingHom)

include hρ ht

private theorem products_injective :
    Function.Injective (P.products ρ h₂ hf hv) := by
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro f h
  have e : C.boundaries.mkQ (C.contract (entries A f)) = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp h)
  have hr : Residue ρ.toRingHom := ⟨fun x => ⟨algebraMap K A x,ρ.commutes x⟩,hρ⟩
  have hz := P.independent_products ρ.toRingHom h₂ hr hv ht (entries A f)
    (entries_symm f) ((Submodule.Quotient.mk_eq_zero _).mp e)
  change f = 0
  funext i
  induction i using Sym2.ind with
  | _ i j =>
    have h' : ρ (algebraMap K A (f s(i,j))) = 0 := hz i j
    rw [ρ.commutes] at h'
    exact h'

variable [FiniteDimensional K P.obstructionSpace]

include h₂ hf hv

theorem lower_bound :
    (Fintype.card ι + 1).choose 2 ≤ finrank K P.obstructionSpace := by
  have h := LinearMap.finrank_le_finrank_of_injective (P.products_injective ρ h₂ hf hv hρ ht)
  rwa [finrank_pi, Sym2.card] at h

theorem span_of_bound (hd : finrank K P.obstructionSpace ≤ (Fintype.card ι + 1).choose 2)
    (z : W) (hz : C.boundaries.mkQ z ∈ P.obstructionSpace) : z ∈ C.squareSpan := by
  have e : finrank K (Sym2 ι → K) = finrank K P.obstructionSpace := by
    rw [finrank_pi, Sym2.card]
    exact le_antisymm (P.lower_bound ρ h₂ hf hv hρ ht) hd
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e).mp
    (P.products_injective ρ h₂ hf hv hρ ht)
  obtain ⟨f,he⟩ := hs ⟨C.boundaries.mkQ z,hz⟩
  have eq : z - C.contract (entries A f) ∈ C.boundaries :=
    (Submodule.Quotient.eq _).mp (congrArg Subtype.val he.symm)
  exact Submodule.mem_sup.mpr ⟨_,eq,_,(P.symmetric_contract ρ.toRingHom h₂
    (entries A f) (entries_symm f)).1,sub_add_cancel _ _⟩

end Ambient

variable [Field K] [CharZero K] [Algebra K A] [Module K W] [IsScalarTower K A W]
  [Fintype ι] [Nontrivial ι] [Algebra ℚ A] [FiniteDimensional K P.obstructionSpace]
  [IsPrecomplete (maximalIdeal A) U] [IsHausdorff (maximalIdeal A) W]

/-- **Dimension criterion for propagation with nonzero primary obstructions.**
With n marked cycles and the stated degree-four pairings it suffices to
bound the linear obstruction kernel by n(n+1)/2. All n tangent vectors
persist and the branch uses the original parameters. -/
theorem lift_of_bound (ρ : A →ₐ[K] K)
    (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A) (hsep : SeparatesReduction A R)
    (hf : C.f ∈ thick W (maximalIdeal A))
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (ht : P.minorTraces ρ.toRingHom)
    (hd : finrank K P.obstructionSpace ≤ (Fintype.card ι + 1).choose 2) :
    ∃ x ∈ thick U (maximalIdeal A), C.f + C.d x + C.prod x x = 0 ∧
      ∀ i, ∃ u : U, u - C.v i ∈ thick U (maximalIdeal A) ∧ C.d u + C.bracket x u = 0 := by
  have hr : Residue ρ.toRingHom := ⟨fun x => ⟨algebraMap K A x,ρ.commutes x⟩,hρ⟩
  have h₂ : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (show (2:K) ≠ 0 by norm_num)).map (algebraMap K A)
  exact liftVeronese P _ hr hsep hf hv
    (fun z hz => P.span_of_bound ρ h₂ hf hv hρ ht hd z (P.obstruction_mem hz)) ht

end TruthMines.HodgeChernLifting
