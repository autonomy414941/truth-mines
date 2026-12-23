module

public import TruthMines.HodgeChernLifting.Connection
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Abel

/-!
# A simultaneous lifting criterion beyond injective semiregularity

All product tests in the criterion can be checked on the special fibre.
The second test is on a linear map out of the chosen tangent space.
It is important to use the *same* coefficients in the tangent error
and the square against which it is tested.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing

variable {A R U W ι : Type*} [CommRing A] [IsLocalRing A] [Ring R] [Algebra A R]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]

namespace Frame

variable (C : Frame A U W ι)

/-- Preimage of the central boundaries. -/
def boundaries : Submodule A W := LinearMap.range C.d ⊔ thick W (maximalIdeal A)

theorem mem_boundaries (z : W) :
    z ∈ C.boundaries ↔ ∃ x, z - C.d x ∈ thick W (maximalIdeal A) := by
  constructor
  · intro hz
    obtain ⟨_,⟨x,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    exact ⟨x,by simpa using hy⟩
  · rintro ⟨x,hx⟩
    exact Submodule.mem_sup.mpr ⟨C.d x,⟨x,rfl⟩,z-C.d x,hx,by abel⟩

end Frame

/-- Separation of the reduction of the ambient cochains by scalar coefficients.
For a free module the coordinate projections suffice. -/
def SeparatesReduction (A R : Type*) [CommRing A] [IsLocalRing A] [AddCommGroup R]
    [Module A R] : Prop :=
  ∀ z : R, (∀ l : R →ₗ[A] A, l z ∈ maximalIdeal A) → z ∈ thick R (maximalIdeal A)

namespace Ambient

variable {C : Frame A U W ι} (P : Ambient C R)

/-- Central cycles killed by the available linear tests. These include
ordinary closed traces vanishing on the reference curvature and all
semiregularity maps for which the corresponding Chern equation holds. -/
def residual (z : W) : Prop :=
  P.D (P.two z) ∈ thick R (maximalIdeal A) ∧
  (∀ τ : R →ₗ[A] A, IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom →
    τ (P.two C.f) = 0 → τ (P.two z) ∈ maximalIdeal A) ∧
  (∀ (τ : R →ₗ[A] A) (b : R) (L : Connection P τ b) (j : ℕ),
    L.hodge j → τ (P.two z * b^j) ∈ maximalIdeal A)

variable [Algebra ℚ A]

omit [IsLocalRing A] in
private theorem nat_unit (j : ℕ) : IsUnit ((j+1 : ℕ) : A) := by
  have h : IsUnit ((j+1 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (by positivity)
  simpa only [map_natCast] using h.map (algebraMap ℚ A)

omit [IsLocalRing A] in
private theorem unique_div : HasUniqueDiv A where
  nsmul_right_injective := by
    rintro (_|j) h
    · exact (h rfl).elim
    · intro x y e
      change (j+1) • x = (j+1) • y at e
      rw [nsmul_eq_mul, nsmul_eq_mul] at e
      exact (nat_unit j).mul_left_cancel e

variable (hsep : SeparatesReduction A R)
include hsep

private theorem object_residual {z : W}
    (h : ∀ s ∈ C.objectTests, s z ∈ maximalIdeal A) : P.residual z := by
  let _ : HasUniqueDiv A := unique_div
  refine ⟨hsep _ fun l => h _ (P.bianchi_object l),?_,?_⟩
  · intro τ T hτ
    exact h _ (P.trace_object T (by simpa using (nat_unit (A := A) 1)) hτ)
  · intro τ b L j hj
    exact h _ (L.object_test (nat_unit j) hj)

omit [Algebra ℚ A] in
private theorem frame_residual {z : ι → W}
    (h : ∀ s ∈ C.frameTests, s z ∈ maximalIdeal A) (i : ι) : P.residual (z i) := by
  refine ⟨hsep _ fun l => h _ (P.bianchi_frame l i),?_,?_⟩
  · intro τ T _
    exact h _ (P.trace_frame T i)
  · intro τ b L j _
    exact h _ (L.frame_test j i)

variable [Fintype ι] [IsPrecomplete (maximalIdeal A) U] [IsHausdorff (maximalIdeal A) W]

/-- **Framed formal lifting.** The first test detects classes by pairing
with squares. The second asserts that the kernel of the resulting cubic
map on tuples consists of changes of centre. The conclusion holds over
the given complete base, with no change of parameters. It simultaneously
lifts the marked tangent cycles. -/
theorem liftFrame
    (hf : C.f ∈ thick W (maximalIdeal A))
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (ho : ∀ z, P.residual z →
      (∀ τ : R →ₗ[A] A, IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom →
        ∀ c : ι → A, P.pairing τ c z ∈ maximalIdeal A) → z ∈ C.boundaries)
    (ht : ∀ z : ι → W, (∀ i, P.residual (z i)) →
      (∀ τ : R →ₗ[A] A, IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom →
        ∀ c : ι → A, P.pairing τ c (mix c z) ∈ maximalIdeal A) →
      ∃ w, C.d w ∈ thick W (maximalIdeal A) ∧
        ∀ i, z i - C.bracket w (C.v i) ∈ C.boundaries) :
    ∃ x ∈ thick U (maximalIdeal A), C.f + C.d x + C.prod x x = 0 ∧
      ∀ i, ∃ u : U, u - C.v i ∈ thick U (maximalIdeal A) ∧ C.d u + C.bracket x u = 0 := by
  apply C.solve hf hv
  · intro z h
    apply (C.mem_boundaries z).mp
    exact ho z (P.object_residual hsep h)
      fun _ T c => h _ (P.quadratic_test T (by simpa using (nat_unit (A := A) 1)) c)
  · intro z h
    obtain ⟨w,hw,hz⟩ := ht z (P.frame_residual hsep h)
      fun _ T c => h _ (P.cubic_test T (by simpa using (nat_unit (A := A) 2)) c)
    choose u hu using fun i => (C.mem_boundaries _).mp (hz i)
    let y : C.changes := ⟨fun i => i.elim w u,hw⟩
    refine ⟨y,thick_pi fun i => ?_⟩
    change z i - (C.d (u i) + C.bracket w (C.v i)) ∈ _
    rw [add_comm, ← sub_sub]
    exact hu i

end Ambient
end TruthMines.HodgeChernLifting
