module

public import TruthMines.HodgeChernLifting.Squares
import Mathlib.Tactic.Abel

/-!
# Lifting despite a full space of primary obstructions

In dimension n the obstruction kernel can have dimension n(n+1)/2.
No new parameters are introduced. We retain all n tangent directions
and use traces in degree four to recover a single correcting translation
from the cubic identities.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing

variable {A R U W ι K : Type*} [CommRing A] [IsLocalRing A] [Ring R] [Algebra A R]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  [Fintype ι] [Field K] [CharZero K] {C : Frame A U W ι}

/-- An identification of the residue field. -/
structure Residue (ρ : A →+* K) : Prop where
  onto : Function.Surjective ρ
  kernel : ∀ a, ρ a = 0 ↔ a ∈ maximalIdeal A

variable (P : Ambient C R) (ρ : A →+* K)

namespace Ambient

/-- A potentially different trace for each two-dimensional projection. -/
def minorTraces : Prop :=
  ∀ i j, i ≠ j → ∃ τ r, P.DetectsMinor ρ i j τ r

variable {ρ}
variable (hρ : Residue ρ)
include hρ

omit [CharZero K] in
private theorem contract_congr {z : W} {B D : ι → ι → A}
    (h : z - C.contract B ∈ C.boundaries)
    (he : ∀ i j, ρ (B i j) = ρ (D i j)) :
    z - C.contract D ∈ C.boundaries := by
  have hm : B - D ∈ thick _ (maximalIdeal A) := by
    apply thick_pi
    intro i
    apply thick_pi
    intro j
    have e : B i j - D i j ∈ maximalIdeal A :=
      (hρ.kernel _).mp (by rw [map_sub, he, sub_self])
    rwa [thick, Ideal.smul_eq_mul, Ideal.mul_top]
  have h' := thick_map C.contract hm
  rw [map_sub] at h'
  have hh := Submodule.add_mem C.boundaries h
    (show C.contract B - C.contract D ∈ C.boundaries from
      (show thick W (maximalIdeal A) ≤ C.boundaries from le_sup_right) h')
  rwa [sub_add_sub_cancel] at hh

variable (ht : P.minorTraces ρ)

include ht

theorem detect_squareSpan [Nontrivial ι]
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (z : W) (hz : z ∈ C.squareSpan)
    (h : ∀ τ : R →ₗ[A] A, IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom →
        ∀ c : ι → A, P.pairing τ c z ∈ maximalIdeal A) :
    z ∈ C.boundaries := by
  classical
  obtain ⟨B,hB⟩ := P.presentation ρ hρ.kernel hv hz
  have zero := minor_detects (fun i j => ρ (B i j)) (by
    intro i j hij c
    obtain ⟨τ,r,t⟩ := ht i j hij
    choose a ha using fun k => hρ.onto (c k)
    have e := hB.2 i j τ r t a
    rw [(hρ.kernel _).mpr (h τ t.trace a), ha, ha] at e
    exact (mul_eq_zero.mp e.symm).resolve_left t.nonzero)
  have h₀ := contract_congr hρ (D := 0) hB.1 (fun i j => by rw [zero]; simp)
  simpa using h₀

theorem translate_squareSpan
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (z : ι → W) (hz : ∀ i, z i ∈ C.squareSpan)
    (h : ∀ τ : R →ₗ[A] A, IsTrace P.s P.D.toAddMonoidHom τ.toAddMonoidHom →
        ∀ c : ι → A, P.pairing τ c (mix c z) ∈ maximalIdeal A) :
    ∃ w, C.d w ∈ thick W (maximalIdeal A) ∧
      ∀ i, z i - C.bracket w (C.v i) ∈ C.boundaries := by
  classical
  choose B hB using fun i => P.presentation ρ hρ.kernel hv (hz i)
  obtain ⟨a,ha⟩ := minor_rigidity (fun k i j => ρ (B k i j)) (by
    intro i j hij c
    obtain ⟨τ,r,t⟩ := ht i j hij
    choose u hu using fun k => hρ.onto (c k)
    have he := (hρ.kernel _).mpr (h τ t.trace u)
    rw [mix_apply, map_sum, map_sum] at he
    apply mul_left_cancel₀ t.nonzero
    rw [mul_zero, Finset.mul_sum, ← he]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, smul_eq_mul, map_mul, (hB k).2 i j τ r t, hu, hu, hu]
    ring)
  choose w hw using fun k => hρ.onto (a k)
  refine ⟨mix w C.v,C.mixed_cycle hv w,fun k => ?_⟩
  let e : ι → A := Pi.single k 1
  let M : ι → ι → A := (fun i j => w i * e j) + (fun i j => e i * w j)
  have hM : C.contract M = C.bracket (mix w C.v) (C.v k) := by
    have he : mix e C.v = C.v k := by simp [mix_apply, e, Pi.single_apply]
    unfold M
    rw [map_add, C.contract_product, C.contract_product, he, Frame.bracket_apply]
  rw [← hM]
  apply contract_congr hρ (hB k).1
  intro i j
  simp [ha, M, e, Pi.single_apply, hw, apply_ite ρ]

end Ambient

/-- **Formal propagation for a Veronese primary obstruction map.**
The hypotheses are on the central cohomology and on Chern periods.
It suffices that the residual obstruction classes are represented by
sums of squares of the chosen cycles and that the trace pairing of
squares detects the indicated minors. The original family may have
positive-dimensional base, arbitrary nilpotents and a nonsmooth
central object. The correction and the marked frame are defined over
that very base. -/
theorem liftVeronese [Nontrivial ι] [Algebra ℚ A]
    [IsPrecomplete (maximalIdeal A) U] [IsHausdorff (maximalIdeal A) W]
    (hρ : Residue ρ) (hsep : SeparatesReduction A R)
    (hf : C.f ∈ thick W (maximalIdeal A))
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (hspan : ∀ z, P.residual z → z ∈ C.squareSpan)
    (htr : P.minorTraces ρ) :
    ∃ x ∈ thick U (maximalIdeal A), C.f + C.d x + C.prod x x = 0 ∧
      ∀ i, ∃ u : U, u - C.v i ∈ thick U (maximalIdeal A) ∧ C.d u + C.bracket x u = 0 :=
  P.liftFrame hsep hf hv
    (fun z hz => P.detect_squareSpan hρ htr hv z (hspan z hz))
    (fun z hz => P.translate_squareSpan hρ htr hv z fun i => hspan _ (hz i))

end TruthMines.HodgeChernLifting
