module

public import Mathlib.Algebra.Exact.Basic
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicColumnKernelEmbedding

/-!
# The Bernstein–Zelevinsky mirabolic short exact sequence

For any smooth representation of the actual mirabolic at a finite
place, the ordinary column kernel is the compact induction of its
standard twisted column quotient. This is the exact sequence of
Bernstein–Zelevinsky I, Proposition 3.2(e), with the inclusion
characterized by theta evaluation. The two modulus factors cancel in
each classical composite. The adjunctions and their other unit and
counit isomorphisms are not formalized here.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open NumberField Representation Set Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "Fv" => Place.Completion (Place.fin v)
local notation "Ov" => Place.subring (Place.fin v)
local notation "P" => mirabolicSubgroup (n + 2) Fv

variable (ρ : Representation ℂ (mirabolicSubgroup (n + 2) (Place.fin v).Completion) V)

private def kernelThetaFunctions : (MirabolicOrdinaryKernelSpace v ρ) →ₗ[ℂ] (P → (MirabolicThetaQuotientSpace v ρ)) :=
  (mirabolicThetaEvaluation v ρ).comp (mirabolicOrdinaryColumnKernel v ρ).toSubmodule.subtype

private theorem mirabolicOrdinaryColumnKernel_isSmooth (hρ : IsSmooth ρ) :
    IsSmooth (mirabolicOrdinaryColumnKernel v ρ).toRepresentation := by
  intro z
  change IsOpen {p : P | (mirabolicOrdinaryColumnKernel v ρ).toRepresentation p z = z}
  have he : {p : P | (mirabolicOrdinaryColumnKernel v ρ).toRepresentation p z = z} =
      {p : P | ρ p z.val = z.val} := by
    ext p
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [he]
  exact hρ z.val

private theorem kernelThetaFunctions_cut (hρ : IsSmooth ρ) (c : Fv)
    (r : Fin (n + 1) → Fv) (w : (MirabolicOrdinaryKernelSpace v ρ)) :
    ∃ z : (MirabolicOrdinaryKernelSpace v ρ), ∀ p : P,
      (integerColumnCharacter v c (mirabolicColumnOrbitRow p) = integerColumnCharacter v c r →
        kernelThetaFunctions v ρ z p = kernelThetaFunctions v ρ w p) ∧
      (integerColumnCharacter v c (mirabolicColumnOrbitRow p) ≠ integerColumnCharacter v c r →
        kernelThetaFunctions v ρ z p = 0) := by
  let _ : CompactSpace Ov :=
    isCompact_iff_compactSpace.mp ((Place.fin v).isCompact_subring (by simp))
  let _ : CompactSpace (Multiplicative (Fin (n + 1) → Ov)) :=
    inferInstanceAs (CompactSpace (Fin (n + 1) → Ov))
  obtain ⟨z, hz⟩ := exists_compact_character_cut (W := (MirabolicThetaQuotientSpace v ρ))
    (mirabolicOrdinaryColumnKernel v ρ).toRepresentation
    (mirabolicOrdinaryColumnKernel_isSmooth v ρ hρ)
    (scaledMirabolicColumn v (n + 1) c) (continuous_scaledMirabolicColumn v (n + 1) c)
    (integerColumnCharacter v c r) (integerColumnCharacter_kernel_open v c r) w
  refine ⟨z, fun p => ?_⟩
  let ev : (MirabolicOrdinaryKernelSpace v ρ) →ₗ[ℂ] (MirabolicThetaQuotientSpace v ρ) := (LinearMap.proj p).comp (kernelThetaFunctions v ρ)
  apply hz (integerColumnCharacter v c (mirabolicColumnOrbitRow p)) ev
  intro b x
  let u := (scaledIntegerColumn v (n + 1) c).toMultiplicative b
  change Coinvariants.mk (mirabolicColumnThetaTwist v ρ)
      (ρ p (ρ (mirabolicColumn (n + 1) Fv u) x.val)) =
    (integerColumnCharacter v c (mirabolicColumnOrbitRow p) b).val •
      Coinvariants.mk (mirabolicColumnThetaTwist v ρ) (ρ p x.val)
  rw [mirabolicThetaEvaluation_column v ρ p u x.val, ← mirabolicRowColumnCharacter_restrict]
  rfl

private theorem kernelThetaFunctions_match_near (hρ : IsSmooth ρ) (f : (MirabolicCompactThetaInductionSpace v ρ))
    (r : Fin (n + 1) → Fv) (hr : r ≠ 0) :
    ∃ (c : Fv) (z : (MirabolicOrdinaryKernelSpace v ρ)), ∀ p : P,
      integerColumnCharacter v c (mirabolicColumnOrbitRow p) = integerColumnCharacter v c r →
        kernelThetaFunctions v ρ z p = f.val.val p := by
  have hcoord : ∃ j, r j ≠ 0 := by
    by_contra! h
    exact hr (funext h)
  obtain ⟨j, hj⟩ := hcoord
  let r0 : {y : Fin (n + 1) → Fv // y j ≠ 0} := ⟨r, hj⟩
  let p0 := mirabolicColumnOrbitSection j r0
  obtain ⟨z0, hz0⟩ := mirabolicKernelThetaProjection_surjective v ρ hρ (f.val.val p0)
  let z : (MirabolicOrdinaryKernelSpace v ρ) := (mirabolicOrdinaryColumnKernel v ρ).toRepresentation p0⁻¹ z0
  have hMatch : kernelThetaFunctions v ρ z p0 = f.val.val p0 := by
    change Coinvariants.mk (mirabolicColumnThetaTwist v ρ) (ρ p0 (ρ p0⁻¹ z0.val)) = _
    change Coinvariants.mk (mirabolicColumnThetaTwist v ρ) ((ρ p0 * ρ p0⁻¹) z0.val) = _
    rw [← map_mul, mul_inv_cancel, map_one]
    exact hz0
  have heLoc : IsLocallyConstant (kernelThetaFunctions v ρ z) :=
    isLocallyConstant_mirabolicThetaEvaluation v ρ hρ z.val
  have hfLoc : IsLocallyConstant f.val.val := f.prop.1
  obtain ⟨A, hA, hAp, heq⟩ := ((IsLocallyConstant.iff_exists_open _).1 heLoc) p0
  obtain ⟨B, hB, hBp, hfeq⟩ := ((IsLocallyConstant.iff_exists_open _).1 hfLoc) p0
  let S := (mirabolicColumnOrbitSection (F := Fv) j) ⁻¹' (A ∩ B)
  have hS : IsOpen S := (hA.inter hB).preimage (continuous_mirabolicColumnOrbitSection j)
  have hChart : IsOpen {y : Fin (n + 1) → Fv | y j ≠ 0} :=
    (isClosed_singleton.preimage (continuous_apply j)).isOpen_compl
  let R := Subtype.val '' S
  have hR : IsOpen R := hChart.isOpenMap_subtype_val _ hS
  have hrR : r ∈ R := ⟨r0, ⟨hAp, hBp⟩, rfl⟩
  obtain ⟨c, hc⟩ := exists_integerColumnCharacter_fiber_subset v r (hR.mem_nhds hrR)
  refine ⟨c, z, fun p hp => ?_⟩
  obtain ⟨y, hy, hrow⟩ := hc hp
  let q := mirabolicColumnOrbitSection j y
  have hrq : mirabolicColumnOrbitRow q = mirabolicColumnOrbitRow p :=
    (mirabolicColumnOrbitRow_section j y).trans hrow
  let h : mirabolicColumnOrbitStabilizer n Fv :=
    ⟨p * q⁻¹, (mirabolicColumnOrbitRow_eq_iff p q).1 hrq.symm⟩
  have hpq : p = h.val * q := by simp [h]
  have hqEq : kernelThetaFunctions v ρ z q = f.val.val q :=
    (heq q hy.1).trans (hMatch.trans (hfeq q hy.2).symm)
  rw [hpq]
  change mirabolicThetaEvaluation v ρ z.val (h.val * q) = f.val.val (h.val * q)
  rw [mirabolicThetaEvaluation_covariant, mirabolicOrbitCompactInduction_covariant]
  exact congrArg (mirabolicTwistedColumnQuotient v ρ h) hqEq

theorem mirabolicKernelCompactEvaluation_surjective (hρ : IsSmooth ρ) :
    Function.Surjective (mirabolicKernelCompactEvaluation v ρ hρ) := by
  intro f
  have hCov := f.prop.2
  obtain ⟨D, hD, hcover⟩ := hCov
  let S := mirabolicColumnOrbitRow (F := Fv) '' D
  have hS : IsCompact S := hD.image continuous_mirabolicColumnOrbitRow
  have hS0 : 0 ∉ S := by
    rintro ⟨p, _, hp⟩
    exact mirabolicColumnOrbitRow_ne_zero p hp
  have hzero : ∀ p : P, mirabolicColumnOrbitRow p ∉ S → f.val.val p = 0 := by
    intro p hp
    by_contra h
    obtain ⟨u, q, hq, hpq⟩ := hcover p h
    change p = u.val * q at hpq
    have he : p * q⁻¹ ∈ mirabolicColumnOrbitStabilizer n Fv := by
      rw [hpq, mul_assoc, mul_inv_cancel, mul_one]
      exact u.prop
    exact hp ⟨q, hq, ((mirabolicColumnOrbitRow_eq_iff p q).2 he).symm⟩
  obtain ⟨x, hx⟩ := exists_from_compact_row_cuts (kernelThetaFunctions v ρ)
    mirabolicColumnOrbitRow f.val.val S hS hzero (by
      intro r hr
      obtain ⟨c, z, hMatch⟩ := kernelThetaFunctions_match_near v ρ hρ f r
        (fun he => hS0 (he ▸ hr))
      let W := {y | integerColumnCharacter v c y = integerColumnCharacter v c r}
      refine ⟨W, z, integerColumnCharacter_fiber_open v c r, rfl, hMatch, ?_⟩
      intro w
      exact kernelThetaFunctions_cut v ρ hρ c r w)
  refine ⟨x, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hx

/-- The canonical equivalence, in the category of representations, between
the ordinary column kernel and compact induction from the theta quotient. -/
def mirabolicKernelCompactEquiv (hρ : IsSmooth ρ) :
    Representation.Equiv (mirabolicOrdinaryColumnKernel v ρ).toRepresentation
      (mirabolicOrbitCompactInduction v (mirabolicTwistedColumnQuotient v ρ)).toRepresentation :=
  (mirabolicKernelCompactEvaluation v ρ hρ).ofBijective
    ⟨mirabolicKernelCompactEvaluation_injective v ρ hρ,
      mirabolicKernelCompactEvaluation_surjective v ρ hρ⟩

/-- The canonical left arrow, inverse evaluation followed by the actual
ordinary kernel inclusion. -/
def mirabolicBernsteinZelevinsky_inclusion (hρ : IsSmooth ρ) :
    (mirabolicOrbitCompactInduction v (mirabolicTwistedColumnQuotient v ρ)).toRepresentation.IntertwiningMap ρ :=
  let e := mirabolicKernelCompactEquiv v ρ hρ
  let M := mirabolicOrdinaryColumnKernel v ρ
  let j : M.toRepresentation.IntertwiningMap ρ :=
    ⟨M.toSubmodule.subtype, fun _ => rfl⟩
  j.comp e.symm.toIntertwiningMap

@[simp] theorem mirabolicBernsteinZelevinsky_inclusion_evaluate (hρ : IsSmooth ρ)
    (f : MirabolicCompactThetaInductionSpace v ρ) (p : P) :
    Coinvariants.mk (mirabolicColumnThetaTwist v ρ)
      (ρ p (mirabolicBernsteinZelevinsky_inclusion v ρ hρ f)) = f.val.val p := by
  let e := mirabolicKernelCompactEquiv v ρ hρ
  have h := congrArg (fun y : MirabolicCompactThetaInductionSpace v ρ => y.val.val p)
    (e.apply_symm_apply f)
  change (mirabolicKernelCompactEvaluation v ρ hρ (e.symm f)).val.val p = _ at h
  rw [mirabolicKernelCompactEvaluation_apply] at h
  exact h

/-- The sequence is in the smooth category: the stabilizer coefficients
and both outer terms are smooth, and the right-hand term is exactly
inflation along last-column deletion of a smooth general-linear
representation. -/
theorem mirabolicBernsteinZelevinsky_smoothTerms (hρ : IsSmooth ρ) :
    IsSmooth (mirabolicTwistedColumnQuotient v ρ) ∧
    IsSmooth (G := P) (V := MirabolicCompactThetaInductionSpace v ρ)
      (mirabolicOrbitCompactInduction v (mirabolicTwistedColumnQuotient v ρ)).toRepresentation ∧
    IsSmooth (mirabolicOrdinaryColumnQuotient ρ) ∧
    IsSmooth (mirabolicOrdinaryLeviQuotient ρ) ∧
    (mirabolicOrdinaryLeviQuotient ρ).comp (mirabolicLeviProjection (n + 1) Fv) =
      mirabolicOrdinaryColumnQuotient ρ := by
  have h := mirabolicOrdinaryColumnQuotient_isSmooth ρ hρ
  refine ⟨mirabolicTwistedColumnQuotient_isSmooth v ρ hρ,
    mirabolicOrbitCompactInduction_isSmooth v _, h, ?_, mirabolicOrdinaryLeviQuotient_inflate ρ⟩
  intro x
  exact (h x).preimage (continuous_mirabolicLevi (F := Fv) (n := n + 1))

/-- The natural Bernstein–Zelevinsky short exact sequence: compact
induction of the theta quotient, the smooth mirabolic representation,
and its ordinary column quotient, with the stated canonical maps. -/
theorem mirabolicBernsteinZelevinsky_shortExact (hρ : IsSmooth ρ) :
    Function.Injective (mirabolicBernsteinZelevinsky_inclusion v ρ hρ) ∧
    Function.Exact (mirabolicBernsteinZelevinsky_inclusion v ρ hρ)
      (mirabolicOrdinaryColumnProjection ρ) ∧
    Function.Surjective (mirabolicOrdinaryColumnProjection ρ) := by
  let e := mirabolicKernelCompactEquiv v ρ hρ
  refine ⟨?_, ?_, mirabolicOrdinaryColumnProjection_surjective ρ⟩
  · intro f g hfg
    apply e.symm.injective
    exact Subtype.ext hfg
  · intro x
    constructor
    · intro hx
      let z : MirabolicOrdinaryKernelSpace v ρ := ⟨x, hx⟩
      exact ⟨e z, congrArg Subtype.val (e.symm_apply_apply z)⟩
    · rintro ⟨f, rfl⟩
      exact (e.symm f).prop

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
