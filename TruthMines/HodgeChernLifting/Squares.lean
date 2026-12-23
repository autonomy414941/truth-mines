module

public import TruthMines.HodgeChernLifting.LiftFrame
public import TruthMines.HodgeChernLifting.Minors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Presenting central obstructions by degree-one squares

The presentation uses products of actual lifted degree-one cochains
only modulo boundaries and the maximal ideal. Pairing with any other
square is well defined modulo that ideal. We never assume that the
products of a basis of tangent vectors are independent.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing

variable {A R U W ι K : Type*} [CommRing A] [Ring R] [Algebra A R]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W] [Fintype ι]

namespace Frame

variable (C : Frame A U W ι)

/-- The central quadratic obstruction map, evaluated before reduction. -/
def square (c : ι → A) : W := C.prod (mix c C.v) (mix c C.v)

/-- Contract a coefficient tensor against ordered products. -/
def contract : (ι → ι → A) →ₗ[A] W where
  toFun B := ∑ i, ∑ j, B i j • C.prod (C.v i) (C.v j)
  map_add' B D := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a B := by simp [Finset.smul_sum, mul_smul]

theorem contract_product (a b : ι → A) :
    C.contract (fun i j => a i * b j) = C.prod (mix a C.v) (mix b C.v) := by
  simp [contract, mix_apply, map_sum, LinearMap.sum_apply, Finset.smul_sum,
    mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

variable [IsLocalRing A]

/-- Preimage of the linear span of primary obstructions from the frame. -/
def squareSpan : Submodule A W :=
  C.boundaries ⊔ Submodule.span A (Set.range C.square)

theorem mixed_cycle (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A)) (c : ι → A) :
    C.d (mix c C.v) ∈ thick W (maximalIdeal A) := by
  rw [← mix_map]
  exact thick_map (mix c) (thick_pi hv)

end Frame

variable [Field K] {C : Frame A U W ι}

namespace Ambient

variable (P : Ambient C R) (ρ : A →+* K)

/-- A scalar component of the closed trace pairing of two squares.
Equality is required only on the closed fibre. -/
structure DetectsMinor (i j : ι) (τ : R →ₗ[A] A) (r : K) : Prop where
  trace : IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom
  nonzero : r ≠ 0
  formula : ∀ a c : ι → A, ρ (P.pairing τ c (C.square a)) =
    r * (ρ (a i) * ρ (c j) - ρ (a j) * ρ (c i))^2

variable [IsLocalRing A]

omit [Fintype ι] in
theorem exact_mul_mem (τ : R →ₗ[A] A)
    (T : IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom)
    {z w : R} (hz : z ∈ LinearMap.range P.D ⊔ thick R (maximalIdeal A))
    (hw : P.D w ∈ thick R (maximalIdeal A)) :
    τ (z * w) ∈ maximalIdeal A := by
  obtain ⟨_,⟨u,rfl⟩,e,he,rfl⟩ := Submodule.mem_sup.mp hz
  have ht : τ (P.D u * w) + τ (P.s u * P.D w) = 0 := by
    rw [← map_add]
    exact (congrArg τ (P.curved.leibniz u w)).symm.trans (T.closed _)
  rw [add_mul, map_add, eq_neg_of_add_eq_zero_left ht]
  exact Submodule.add_mem _ (Submodule.neg_mem _
    (thick_coeff τ (thick_map (LinearMap.mulLeft A _) hw)))
    (thick_coeff τ (thick_map (LinearMap.mulRight A _) he))

theorem pairing_boundary (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (τ : R →ₗ[A] A) (T : IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom)
    (c : ι → A) {z : W} (hz : z ∈ C.boundaries) :
    P.pairing τ c z ∈ maximalIdeal A := by
  obtain ⟨u,hu⟩ := (C.mem_boundaries z).mp hz
  let v := P.one (mix c C.v)
  have hd : P.D v ∈ thick R (maximalIdeal A) := by
    unfold v
    rw [← P.differential]
    exact thick_map P.two (C.mixed_cycle hv c)
  have hd' : P.D (v*v) ∈ thick R (maximalIdeal A) := by
    have h : P.D (v*v) = P.D v * v + P.s v * P.D v := P.curved.leibniz _ _
    rw [h]
    exact Submodule.add_mem _ (thick_map (LinearMap.mulRight A v) hd)
      (thick_map (LinearMap.mulLeft A (P.s v)) hd)
  apply P.exact_mul_mem τ T _ hd'
  refine Submodule.mem_sup.mpr ⟨P.D (P.one u), ⟨_,rfl⟩, _, thick_map P.two hu, ?_⟩
  rw [map_sub, P.differential, add_sub_cancel]

/-- A coefficient tensor for a class, with its pairings. -/
def Represents (z : W) (B : ι → ι → A) : Prop :=
  z - C.contract B ∈ C.boundaries ∧
  ∀ i j τ r, P.DetectsMinor ρ i j τ r → ∀ c : ι → A,
    ρ (P.pairing τ c z) = r * minor (fun p q => ρ (B p q)) i j (ρ (c i)) (ρ (c j))

theorem represents_add {z w : W} {B D : ι → ι → A}
    (h : P.Represents ρ z B) (g : P.Represents ρ w D) :
    P.Represents ρ (z+w) (B+D) := by
  refine ⟨?_,fun i j τ r t c => ?_⟩
  · rw [map_add, add_sub_add_comm]
    exact Submodule.add_mem _ h.1 g.1
  · rw [map_add, map_add, h.2 i j τ r t c, g.2 i j τ r t c]
    simp only [minor, Pi.add_apply, map_add]
    ring

theorem represents_smul {z : W} {B : ι → ι → A} (a : A) (h : P.Represents ρ z B) :
    P.Represents ρ (a • z) (a • B) := by
  refine ⟨?_,fun i j τ r t c => ?_⟩
  · rw [map_smul, ← smul_sub]
    exact Submodule.smul_mem _ a h.1
  · rw [map_smul, smul_eq_mul, map_mul, h.2 i j τ r t c]
    simp only [minor, Pi.smul_apply, smul_eq_mul, map_mul]
    ring

theorem represents_square (v : ι → A) :
    P.Represents ρ (C.square v) (fun i j => v i * v j) := by
  refine ⟨?_,fun i j τ r t c => ?_⟩
  · rw [C.contract_product, Frame.square, sub_self]
    exact Submodule.zero_mem _
  · rw [t.formula]
    simp only [minor, map_mul]
    ring

theorem represents_zero : P.Represents ρ 0 0 :=
  ⟨by simp,fun i j τ r _ c => by simp [minor]⟩

theorem presentation (hρ : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A)
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A)) {z : W}
    (hz : z ∈ C.squareSpan) : ∃ B, P.Represents ρ z B := by
  have hb (z : W) (h : z ∈ C.boundaries) : P.Represents ρ z 0 := by
    refine ⟨by simpa using h,fun i j τ r t c => ?_⟩
    rw [(hρ _).mpr (P.pairing_boundary hv τ t.trace c h)]
    simp [minor]
  obtain ⟨a,ha',b,hb',rfl⟩ := Submodule.mem_sup.mp hz
  suffices ∃ B, P.Represents ρ b B by
    obtain ⟨B,hB⟩ := this
    exact ⟨0+B,P.represents_add ρ (hb a ha') hB⟩
  clear ha' hz
  induction hb' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v,rfl⟩ := hy
    exact ⟨_,P.represents_square ρ v⟩
  | zero => exact ⟨0,P.represents_zero ρ⟩
  | add y z _ _ hy hz =>
    obtain ⟨B,hB⟩ := hy
    obtain ⟨D,hD⟩ := hz
    exact ⟨B+D,P.represents_add ρ hB hD⟩
  | smul a y _ hy =>
    obtain ⟨B,hB⟩ := hy
    exact ⟨_,P.represents_smul ρ a hB⟩

end Ambient
end TruthMines.HodgeChernLifting
