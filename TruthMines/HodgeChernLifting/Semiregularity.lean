module

public import TruthMines.HodgeChernLifting.Filtration
public import TruthMines.HodgeChernLifting.ChartAlgebra

/-!
# The semiregularity kernel on the special fibre

In the connection presentation the (1,1) curvature b represents
the Atiyah class up to the sign convention. Its powers are closed
modulo the maximal ideal. We descend the scalar components
tr(z b^j)/j! to classes and use only the kernel of these linear maps
on closed degree-two classes. The separate Hodge hypothesis is on
the classes of the total power traces.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing Module

variable {A R U W ι K S J : Type*} [CommRing A] [IsLocalRing A]
  [Ring R] [Algebra A R] [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  {C : Frame A U W ι} {P : Ambient C R} [Ring S]

/-- A choice of a connection, a scalar component of cohomology
and an index in the semiregularity map. -/
structure Component (P : Ambient C R) (S : Type*) [Ring S] where
  τ : R →ₗ[A] A
  b : R
  L : Connection P τ b
  Q : Period L S
  j : ℕ

namespace Component

variable (q : Component P S)

def staysFiltered : Prop :=
  q.Q.chernClass q.j ∈ q.Q.forms.filtration (q.j+1)

/-- The unnormalized scalar test before reduction. -/
def test : W →ₗ[A] A := q.τ.comp ((LinearMap.mulRight A (q.b ^ q.j)).comp P.two)

omit [IsLocalRing A] in
theorem test_apply (z : W) : q.test z = q.τ (P.two z * q.b ^ q.j) := rfl

theorem on_boundaries (hf : C.f ∈ thick W (maximalIdeal A)) {z : W}
    (hz : z ∈ C.boundaries) : q.test z ∈ maximalIdeal A := by
  obtain ⟨u,hu⟩ := (C.mem_boundaries z).mp hz
  have he := thick_coeff q.test hu
  rw [map_sub] at he
  apply (Submodule.sub_mem_iff_left _ _).mp he
  rw [test_apply, P.differential]
  have h := q.L.trace.closed (P.one u * q.b ^ q.j)
  rw [P.curved.leibniz] at h
  change q.τ (P.D (P.one u) * q.b ^ q.j + P.s (P.one u) * P.D (q.b ^ q.j)) = 0 at h
  rw [map_add] at h
  rw [eq_neg_of_add_eq_zero_left h]
  exact Submodule.neg_mem _ (thick_coeff q.τ (thick_map (LinearMap.mulLeft A _)
    (q.L.mixed_power_closed hf q.j)))

variable [Field K] [Algebra K A] [Module K W] [IsScalarTower K A W]
  (ρ : A →ₐ[K] K) (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
  (hf : C.f ∈ thick W (maximalIdeal A))

/-- A scalar component of the semiregularity map. It is defined on the
whole quotient, then restricted to cycles when taking the kernel. -/
def sigma (ρ : A →ₐ[K] K) (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
    (hf : C.f ∈ thick W (maximalIdeal A)) : (W ⧸ C.boundaries) →ₗ[K] K :=
  (q.j.factorial : K)⁻¹ •
    (C.boundaries.restrictScalars K).liftQ
      (ρ.toLinearMap.comp (q.test.restrictScalars K))
      (by intro z hz; exact (hρ _).mpr (q.on_boundaries hf hz))

theorem sigma_apply (z : W) :
    q.sigma ρ hρ hf (C.boundaries.mkQ z) =
      (q.j.factorial : K)⁻¹ * ρ (q.τ (P.two z * q.b ^ q.j)) := rfl

end Component

namespace Ambient

variable (P : Ambient C R)

/-- Closed degree-two classes in the given low degrees of the algebra. -/
def centralH2 : Submodule A (W ⧸ C.boundaries) :=
  ((thick R (maximalIdeal A)).comap (P.D.comp P.two)).map C.boundaries.mkQ

variable [Field K] [Algebra K A] [Module K W] [IsScalarTower K A W]
  (ρ : A →ₐ[K] K) (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
  (hf : C.f ∈ thick W (maximalIdeal A)) (F : J → Component P S)

/-- The kernel of the chosen linear semiregularity components on H². -/
def kernel (ρ : A →ₐ[K] K) (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
    (hf : C.f ∈ thick W (maximalIdeal A)) (F : J → Component P S) :
    Submodule K (W ⧸ C.boundaries) :=
  P.centralH2.restrictScalars K ⊓ LinearMap.ker (LinearMap.pi fun j => (F j).sigma ρ hρ hf)

/-- From the cohomological Hodge conditions, all the linear tests
annihilate the residual classes in the lifting theorem. -/
theorem obstruction_le_kernel (hF : ∀ j, (F j).staysFiltered) :
    P.obstructionSpace.restrictScalars K ≤ P.kernel ρ hρ hf F := by
  rintro _ ⟨z,hz,rfl⟩
  constructor
  · have h : Submodule.span A {z | P.residual z} ≤
        (thick R (maximalIdeal A)).comap (P.D.comp P.two) :=
      Submodule.span_le.mpr fun _ h => h.1
    exact Submodule.mem_map.mpr ⟨z,h hz,rfl⟩
  · change (LinearMap.pi fun i => (F i).sigma ρ hρ hf) (C.boundaries.mkQ z) = 0
    funext i
    change (F i).sigma ρ hρ hf (C.boundaries.mkQ z) = 0
    have h : Submodule.span A {z | P.residual z} ≤
        Submodule.comap (F i).test (maximalIdeal A) := by
      refine Submodule.span_le.mpr ?_
      intro y hy
      exact (show P.residual y from hy).2.2 _ _ (F i).L _
        ((F i).Q.hodge_of_filtered (hF i))
    rw [Component.sigma_apply, ← (F i).test_apply z, (hρ _).mpr (h hz), mul_zero]

end Ambient

variable [Field K] [CharZero K] [Algebra K A] [Module K W] [IsScalarTower K A W]
  [Algebra ℚ A] [Fintype ι] [Nontrivial ι] (P : Ambient C R)

omit [Algebra ℚ A] [CharZero K] [Nontrivial ι] in
/-- The Hodge hypothesis is on total cohomology. The dimension
hypothesis uses the kernel of the selected semiregularity components
on central cycles. There is no assumed bound on the space of possible
higher-order obstruction values. -/
theorem kernel_bound (ρ : A →ₐ[K] K) (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
    (hf : C.f ∈ thick W (maximalIdeal A)) (F : J → Component P S)
    (hF : ∀ j, (F j).staysFiltered) [FiniteDimensional K (P.kernel ρ hρ hf F)]
    (hd : finrank K (P.kernel ρ hρ hf F) ≤ (Fintype.card ι + 1).choose 2) :
    FiniteDimensional K P.obstructionSpace ∧
    finrank K P.obstructionSpace ≤ (Fintype.card ι + 1).choose 2 := by
  let g : P.obstructionSpace →ₗ[K] P.kernel ρ hρ hf F :=
    Submodule.inclusion (P.obstruction_le_kernel ρ hρ hf F hF)
  have hi : Function.Injective g := Submodule.inclusion_injective _
  exact ⟨FiniteDimensional.of_injective g hi,
    (LinearMap.finrank_le_finrank_of_injective hi).trans hd⟩

end TruthMines.HodgeChernLifting
