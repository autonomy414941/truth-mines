module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient.GlobalFlow
public import TruthMines.Core.MeasureTheory.GaugeTheory.OSReflectionPositivity
public import Mathlib.Tactic.NoncommRing

/-!
# Weighted global Wilson flow on the site-reflecting half torus

Mirror the native positive half and restrict the actual complete Wilson
gradient flow. Both fixed hyperplanes have half plaquette-action weights and
half link-metric weights. Mirror-prepared flow yields a gauge-covariant
deterministic pullback of site-reflection-positive observables, not preservation
of the Wilson probability by flow.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient

open Matrix Set Metric Filter
open scoped Matrix.Norms.Elementwise ContDiff Topology

noncomputable section

private theorem closedPosHalf_of_isBoundaryLink {L : Fin 4 → ℕ} {M : ℕ} {e : Link4D L}
    (h : IsBoundaryLink M e) : IsClosedPosHalfLink M e := by
  rcases h with ⟨hμ, hzero | hmid⟩
  · simp [IsClosedPosHalfLink, hμ, hzero]
  · simp [IsClosedPosHalfLink, hμ, hmid]

private theorem reflectPartner_closedPosHalf_iff_not_of_nonBoundary
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2*M)
    {e : Link4D L} (hNB : ¬IsBoundaryLink M e) :
    IsClosedPosHalfLink M (reflectPartnerLink e) ↔ ¬IsClosedPosHalfLink M e := by
  rcases e with ⟨x, μ⟩
  have hltL : (x 0).val < L 0 := ZMod.val_lt (x 0)
  have hDim : 0 < L 0 := Nat.pos_of_ne_zero (NeZero.ne _)
  by_cases hμ : μ = 0
  · subst hμ
    simp only [reflectPartnerLink, ↓reduceIte, siteReflectShift, Function.update_self,
      IsClosedPosHalfLink, zmod_val_neg_sub_one]
    omega
  · simp only [reflectPartnerLink, hμ, ↓reduceIte, siteReflect, Function.update_self,
      IsClosedPosHalfLink]
    have hnot0M : ¬((x 0).val = 0 ∨ (x 0).val = M) := fun h => hNB ⟨hμ, h⟩
    rw [zmod_val_neg_of_pos (by omega)]
    omega

private theorem siteReflectConfig_congr_at {N : ℕ} {L : Fin 4 → ℕ}
    {e : Link4D L} {U V : GaugeConfig N L} (h : U (reflectPartnerLink e) = V (reflectPartnerLink e)) :
    siteReflectConfig U e = siteReflectConfig V e := by
  simp only [siteReflectConfig, h]

/-- The canonical mirror extension of links in the closed positive half. -/
def mirrorPositiveHalf {N : ℕ} {L : Fin 4 → ℕ} (M : ℕ) (U : GaugeConfig N L) :
    GaugeConfig N L := fun e =>
  if IsClosedPosHalfLink M e then U e else siteReflectConfig U e

theorem mirrorPositiveHalf_fixed {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2*M) (U : GaugeConfig N L) :
    siteReflectConfig (mirrorPositiveHalf M U) = mirrorPositiveHalf M U := by
  funext e
  by_cases hB : IsBoundaryLink M e
  · exact siteReflectConfig_eq_self_of_isBoundaryLink heven _ hB
  have hiff := reflectPartner_closedPosHalf_iff_not_of_nonBoundary heven hB
  by_cases hP : IsClosedPosHalfLink M e
  · have hR : ¬IsClosedPosHalfLink M (reflectPartnerLink e) := fun h => (hiff.mp h) hP
    have hQ : mirrorPositiveHalf M U (reflectPartnerLink e) = siteReflectConfig U (reflectPartnerLink e) := by
      simp [mirrorPositiveHalf, hR]
    calc
      _ = siteReflectConfig (siteReflectConfig U) e := siteReflectConfig_congr_at hQ
      _ = _ := by simp [siteReflectConfig_involutive, mirrorPositiveHalf, hP]
  · have hR := hiff.mpr hP
    have hQ : mirrorPositiveHalf M U (reflectPartnerLink e) = U (reflectPartnerLink e) := by
      simp [mirrorPositiveHalf, hR]
    calc
      _ = siteReflectConfig U e := siteReflectConfig_congr_at hQ
      _ = _ := by simp [mirrorPositiveHalf, hP]

theorem mirrorPositiveHalf_supported {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2*M) (U V : GaugeConfig N L)
    (h : ∀ e, IsClosedPosHalfLink M e → U e = V e) :
    mirrorPositiveHalf M U = mirrorPositiveHalf M V := by
  funext e
  by_cases hP : IsClosedPosHalfLink M e
  · simpa [mirrorPositiveHalf, hP] using h e hP
  · have hNB : ¬ IsBoundaryLink M e := fun hB => hP (closedPosHalf_of_isBoundaryLink hB)
    have hR := (reflectPartner_closedPosHalf_iff_not_of_nonBoundary heven hNB).mpr hP
    simpa [mirrorPositiveHalf, hP] using siteReflectConfig_congr_at (h (reflectPartnerLink e) hR)

theorem wilsonAction_mirrorPositiveHalf {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2*M) (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β (mirrorPositiveHalf M U) = 2 * (actionPosHalf M β U + actionBoundary M β U / 2) := by
  have hp : actionPosHalf M β (mirrorPositiveHalf M U) = actionPosHalf M β U :=
    actionPosHalf_congr heven β (fun e he => by simp [mirrorPositiveHalf, he])
  have hb : actionBoundary M β (mirrorPositiveHalf M U) = actionBoundary M β U :=
    actionBoundary_congr M β (fun e he => by simp [mirrorPositiveHalf, closedPosHalf_of_isBoundaryLink he])
  rw [wilsonAction_siteReflect_decomposition heven, mirrorPositiveHalf_fixed heven, hp, hb]
  ring



theorem continuous_mirrorPositiveHalf {N : ℕ} {L : Fin 4 → ℕ} (M : ℕ) :
    Continuous (mirrorPositiveHalf (N := N) (L := L) M) := by
  refine continuous_pi fun e => ?_
  by_cases hP : IsClosedPosHalfLink M e
  · simp only [mirrorPositiveHalf, hP, ↓reduceIte]
    exact continuous_apply (A := fun _ : Link4D L => SUN N) e
  · simp only [mirrorPositiveHalf, hP, ↓reduceIte]
    change Continuous ((fun V : GaugeConfig N L => V e) ∘ siteReflectConfig)
    exact (continuous_apply (A := fun _ : Link4D L => SUN N) e).comp continuous_siteReflectConfig

/-- Positive interior links have metric mass one; boundary links have mass one half. -/
def halfLinkWeight {L : Fin 4 → ℕ} (M : ℕ) (e : Link4D L) : ℝ :=
  if IsBoundaryLink M e then 1/2 else if IsClosedPosHalfLink M e then 1 else 0

private theorem halfLinkWeight_reflect_sum {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2*M) (e : Link4D L) :
    halfLinkWeight M e + halfLinkWeight M (reflectPartnerLink e) = 1 := by
  by_cases hb : IsBoundaryLink M e
  · norm_num [halfLinkWeight, hb, reflectPartnerLink_eq_self_of_isBoundaryLink heven hb]
  · have hbr := not_isBoundaryLink_reflectPartnerLink heven hb
    have hP := reflectPartner_closedPosHalf_iff_not_of_nonBoundary heven hb
    by_cases he : IsClosedPosHalfLink M e
    · have hr : ¬IsClosedPosHalfLink M (reflectPartnerLink e) := fun h => hP.mp h he
      simp [halfLinkWeight, hb, hbr, he, hr]
    · simp [halfLinkWeight, hb, hbr, he, hP.mpr he]

private theorem sum_eq_twice_halfWeighted_links {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2*M) (f : Link4D L → ℝ)
    (hf : ∀ e, f (reflectPartnerLink e) = f e) :
    ∑ e, f e = 2 * ∑ e, halfLinkWeight M e * f e := by
  let R : Link4D L ≃ Link4D L :=
    ⟨reflectPartnerLink, reflectPartnerLink, reflectPartnerLink_involutive, reflectPartnerLink_involutive⟩
  have hS : (∑ e, halfLinkWeight M (reflectPartnerLink e) * f e) =
      ∑ e, halfLinkWeight M e * f e := by
    calc
      _ = ∑ e, halfLinkWeight M (reflectPartnerLink e) * f (reflectPartnerLink e) := by simp only [hf]
      _ = _ := Fintype.sum_equiv R _ _ (fun _ => rfl)
  calc
    _ = ∑ e, (halfLinkWeight M e + halfLinkWeight M (reflectPartnerLink e)) * f e := by
      simp only [halfLinkWeight_reflect_sum heven, one_mul]
    _ = _ := by simp only [add_mul, Finset.sum_add_distrib, hS]; ring

private def mirrorMatrixPositiveHalf {N : ℕ} {L : Fin 4 → ℕ} (M : ℕ) (U : WilsonMatrixConfig N L) :
    WilsonMatrixConfig N L := fun e =>
  if IsClosedPosHalfLink M e then U e else reflectMatrixConfig U e

private theorem mirrorMatrixPositiveHalf_on_SUN {N : ℕ} {L : Fin 4 → ℕ}
    (M : ℕ) (U : GaugeConfig N L) :
    mirrorMatrixPositiveHalf M (fun e => (U e).1) = fun e => (mirrorPositiveHalf M U e).1 := by
  funext e
  by_cases he : IsClosedPosHalfLink M e
  · simp [mirrorMatrixPositiveHalf, mirrorPositiveHalf, he]
  · simp [mirrorMatrixPositiveHalf, mirrorPositiveHalf, he, reflectMatrixConfig_on_SUN]

private theorem reflectMatrixConfig_congr_at {N : ℕ} {L : Fin 4 → ℕ}
    {e : Link4D L} {U V : WilsonMatrixConfig N L} (h : U (reflectPartnerLink e) = V (reflectPartnerLink e)) :
    reflectMatrixConfig U e = reflectMatrixConfig V e := by
  simp only [reflectMatrixConfig, h]

private theorem mirrorMatrixPositiveHalf_fixed {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2*M) (U : WilsonMatrixConfig N L) :
    reflectMatrixConfig (mirrorMatrixPositiveHalf M U) = mirrorMatrixPositiveHalf M U := by
  funext e
  by_cases hB : IsBoundaryLink M e
  · simp only [reflectMatrixConfig, hB.1, ↓reduceIte, reflectPartnerLink_eq_self_of_isBoundaryLink heven hB]
  have hiff := reflectPartner_closedPosHalf_iff_not_of_nonBoundary heven hB
  by_cases hP : IsClosedPosHalfLink M e
  · have hR : ¬IsClosedPosHalfLink M (reflectPartnerLink e) := fun h => (hiff.mp h) hP
    have hQ : mirrorMatrixPositiveHalf M U (reflectPartnerLink e) =
        reflectMatrixConfig U (reflectPartnerLink e) := by
      simp [mirrorMatrixPositiveHalf, hR]
    calc
      _ = reflectMatrixConfig (reflectMatrixConfig U) e := reflectMatrixConfig_congr_at hQ
      _ = _ := by simp [reflectMatrixConfig_involutive, mirrorMatrixPositiveHalf, hP]
  · have hR := hiff.mpr hP
    have hQ : mirrorMatrixPositiveHalf M U (reflectPartnerLink e) = U (reflectPartnerLink e) := by
      simp [mirrorMatrixPositiveHalf, hR]
    calc
      _ = reflectMatrixConfig U e := reflectMatrixConfig_congr_at hQ
      _ = _ := by simp [mirrorMatrixPositiveHalf, hP]

private theorem norm_mirrorMatrixPositiveHalf_le {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (M : ℕ) (U : WilsonMatrixConfig N L) :
    ‖mirrorMatrixPositiveHalf M U‖ ≤ ‖U‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg U)).2
  intro e
  by_cases he : IsClosedPosHalfLink M e
  · simpa only [mirrorMatrixPositiveHalf, he, ↓reduceIte] using norm_le_pi_norm U e
  · simpa only [mirrorMatrixPositiveHalf, he, ↓reduceIte] using
      (norm_le_pi_norm (reflectMatrixConfig U) e).trans (norm_reflectMatrixConfig_le U)

private def mirrorMatrixPositiveHalfCLM {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (M : ℕ) : WilsonMatrixConfig N L →L[ℝ] WilsonMatrixConfig N L :=
  ({ toFun := mirrorMatrixPositiveHalf M
     map_add' := fun U V => by
       have hr : reflectMatrixConfig (U + V) = reflectMatrixConfig U + reflectMatrixConfig V :=
         (reflectMatrixConfigCLM (N := N) (L := L)).map_add U V
       funext e
       by_cases h : IsClosedPosHalfLink M e <;> simp [mirrorMatrixPositiveHalf, h, hr]
     map_smul' := fun r U => by
       have hr : reflectMatrixConfig (r • U) = r • reflectMatrixConfig U :=
         (reflectMatrixConfigCLM (N := N) (L := L)).map_smul r U
       funext e
       by_cases h : IsClosedPosHalfLink M e <;> simp [mirrorMatrixPositiveHalf, h, hr] } :
       WilsonMatrixConfig N L →ₗ[ℝ] WilsonMatrixConfig N L).mkContinuous 1
    (fun U => by simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using norm_mirrorMatrixPositiveHalf_le M U)

@[no_expose] def ambientHalfWilsonAction {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (M : ℕ) (β : ℝ) (A : WilsonMatrixConfig N L) : ℝ :=
  ambientWilsonAction β (mirrorMatrixPositiveHalf M A) / 2

theorem ambientHalfWilsonAction_on_SUN {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2*M) (β : ℝ) (U : GaugeConfig N L) :
    ambientHalfWilsonAction M β (fun e => (U e).1) =
      actionPosHalf M β U + actionBoundary M β U / 2 := by
  rw [ambientHalfWilsonAction, mirrorMatrixPositiveHalf_on_SUN, ambientWilsonAction_on_SUN,
    wilsonAction_mirrorPositiveHalf heven]
  ring

private theorem ambientHalfWilsonAction_fderiv {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M : ℕ) (β : ℝ) (A B : WilsonMatrixConfig N L) :
    fderiv ℝ (ambientHalfWilsonAction M β) A B =
    fderiv ℝ (ambientWilsonAction β) (mirrorMatrixPositiveHalf M A) (mirrorMatrixPositiveHalf M B) / 2 := by
  let J : WilsonMatrixConfig N L →L[ℝ] WilsonMatrixConfig N L := mirrorMatrixPositiveHalfCLM M
  have h := (((contDiff_ambientWilsonAction β).differentiable (by simp) (J A)).hasFDerivAt.comp
    A J.hasFDerivAt).const_smul (1/2 : ℝ)
  have heq : ((1/2 : ℝ) • (ambientWilsonAction β ∘
      (J : WilsonMatrixConfig N L → WilsonMatrixConfig N L))) = ambientHalfWilsonAction M β := by
    funext X
    change (1/2 : ℝ) * ambientWilsonAction β (J X) = ambientWilsonAction β (J X) / 2
    ring
  have hB := DFunLike.congr_fun h.fderiv B
  rw [heq] at hB
  change fderiv ℝ (ambientHalfWilsonAction M β) A B =
    (1/2 : ℝ) * fderiv ℝ (ambientWilsonAction β) (J A) (J B) at hB
  rw [hB]
  change (1/2 : ℝ) * fderiv ℝ (ambientWilsonAction β)
    (mirrorMatrixPositiveHalf M A) (mirrorMatrixPositiveHalf M B) = _
  ring


private def mirrorLieDirection {N : ℕ} {L : Fin 4 → ℕ} (M : ℕ) (A Z : WilsonMatrixConfig N L) :
    WilsonMatrixConfig N L := fun e =>
  if IsClosedPosHalfLink M e then Z e
  else if e.2 = 0 then -( (A (reflectPartnerLink e))ᴴ * Z (reflectPartnerLink e) * A (reflectPartnerLink e))
  else Z (reflectPartnerLink e)

private theorem mirrorLieDirection_in_LieAlgebra {N : ℕ} {L : Fin 4 → ℕ}
    (M : ℕ) (A Z : WilsonMatrixConfig N L) (hA : ∀ e, A e ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hZ : ∀ e, (Z e)ᴴ = -Z e ∧ (Z e).trace = 0) (e : Link4D L) :
    (mirrorLieDirection M A Z e)ᴴ = -mirrorLieDirection M A Z e ∧
      (mirrorLieDirection M A Z e).trace = 0 := by
  by_cases he : IsClosedPosHalfLink M e
  · simpa only [mirrorLieDirection, he, ↓reduceIte] using hZ e
  by_cases ht : e.2 = 0
  · let b := A (reflectPartnerLink e)
    let z := Z (reflectPartnerLink e)
    have hb : b * bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hA _)
    have hz1 : zᴴ = -z := (hZ _).1
    have hz2 : z.trace = 0 := (hZ _).2
    simp only [mirrorLieDirection, he, ht, ↓reduceIte]
    change (-(bᴴ * z * b))ᴴ = -(-(bᴴ * z * b)) ∧ (-(bᴴ * z * b)).trace = 0
    constructor
    · simp [conjTranspose_mul, hz1, Matrix.mul_assoc]
    · rw [Matrix.trace_neg, Matrix.trace_mul_cycle, hb, Matrix.one_mul, hz2, neg_zero]
  · simpa only [mirrorLieDirection, he, ht, ↓reduceIte] using hZ (reflectPartnerLink e)

private theorem mirrorMatrix_left_direction
    {N : ℕ} {L : Fin 4 → ℕ} (M : ℕ) (A Z : WilsonMatrixConfig N L)
    (hA : ∀ e, A e ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hZ : ∀ e, (Z e)ᴴ = -Z e) :
    mirrorMatrixPositiveHalf M (fun e => Z e * A e) =
      fun e => mirrorLieDirection M A Z e * mirrorMatrixPositiveHalf M A e := by
  funext e
  by_cases he : IsClosedPosHalfLink M e
  · simp only [mirrorMatrixPositiveHalf, mirrorLieDirection, he, ↓reduceIte]
  by_cases ht : e.2 = 0
  · let b := A (reflectPartnerLink e)
    let z := Z (reflectPartnerLink e)
    have hb : b * bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hA _)
    have hz : zᴴ = -z := hZ _
    simp only [mirrorMatrixPositiveHalf, mirrorLieDirection, reflectMatrixConfig, he, ht, ↓reduceIte]
    change (z * b)ᴴ = -(bᴴ * z * b) * bᴴ
    simp only [conjTranspose_mul, hz, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, hb, Matrix.mul_one]
  · simp only [mirrorMatrixPositiveHalf, mirrorLieDirection, reflectMatrixConfig, he, ht, ↓reduceIte]

private theorem realTrace_pair_right_unitary {N : ℕ} (A B U : Matrix (Fin N) (Fin N) ℂ)
    (hu : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ((A * U)ᴴ * (B * U)).trace.re = (Aᴴ * B).trace.re := by
  have he : (A * U)ᴴ * (B * U) = Uᴴ * (Aᴴ * B) * U := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  have hU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu
  rw [he, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

private theorem realTrace_pair_under_reflection {N : ℕ} {L : Fin 4 → ℕ}
    (A B : WilsonMatrixConfig N L) (e : Link4D L) :
    ((reflectMatrixConfig A e)ᴴ * reflectMatrixConfig B e).trace.re =
      ((A (reflectPartnerLink e))ᴴ * B (reflectPartnerLink e)).trace.re := by
  by_cases h : e.2 = 0
  · simp only [reflectMatrixConfig, h, ↓reduceIte, conjTranspose_conjTranspose]
    let a := A (reflectPartnerLink e)
    let b := B (reflectPartnerLink e)
    have ht : (a * bᴴ).trace = ((aᴴ * b)ᴴ).trace := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.trace_mul_comm]
    rw [ht, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  · simp only [reflectMatrixConfig, h, ↓reduceIte]

/-- The exact boundary-weighted first variation, evaluated on genuine Wilson link configurations. -/
theorem weightedHalfWilson_exact_firstVariation {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2*M) (β : ℝ)
    (U : GaugeConfig N L) (Z : WilsonMatrixConfig N L)
    (hZ : ∀ e, (Z e)ᴴ = -Z e ∧ (Z e).trace = 0) :
    let A : WilsonMatrixConfig N L := fun e => (U e).1
    let W := rawGaugeConfig (mirrorPositiveHalf M U)
    fderiv ℝ (ambientHalfWilsonAction M β) A (fun e => Z e * A e) =
      -∑ e, halfLinkWeight M e * ((wilsonLeftLogForce β W e)ᴴ * Z e).trace.re := by
  change _ = -∑ e, halfLinkWeight M e *
    ((wilsonLeftLogForce β (fun k => (mirrorPositiveHalf M U k).1) e)ᴴ * Z e).trace.re
  rw [← mirrorMatrixPositiveHalf_on_SUN M U]
  let A : WilsonMatrixConfig N L := fun e => (U e).1
  let W := mirrorMatrixPositiveHalf M A
  let Y := mirrorLieDirection M A Z
  let B := mirrorMatrixPositiveHalf M (fun e => Z e * A e)
  let V := wilsonFlowVectorField β W
  let f (e : Link4D L) := ((V e)ᴴ * B e).trace.re
  have hWu : ∀ e, W e ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    intro e
    change (mirrorMatrixPositiveHalf M (fun k => (U k).1)) e ∈ _
    rw [mirrorMatrixPositiveHalf_on_SUN]
    exact (Matrix.mem_specialUnitaryGroup_iff.mp (mirrorPositiveHalf M U e).2).1
  have hAu : ∀ e, A e ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    fun e => (Matrix.mem_specialUnitaryGroup_iff.mp (U e).2).1
  have hY (e : Link4D L) : (Y e)ᴴ = -(Y e) ∧ (Y e).trace = 0 :=
    mirrorLieDirection_in_LieAlgebra M A Z hAu hZ e
  have hB : B = fun e => Y e * W e := mirrorMatrix_left_direction M A Z hAu (fun e => (hZ e).1)
  have hrW : reflectMatrixConfig W = W := mirrorMatrixPositiveHalf_fixed heven A
  have hrB : reflectMatrixConfig B = B := mirrorMatrixPositiveHalf_fixed heven _
  have hrV : reflectMatrixConfig V = V := by
    change reflectMatrixConfig (wilsonFlowVectorField β W) = wilsonFlowVectorField β W
    rw [← wilsonFlowVectorField_reflect β W hWu, hrW]
  have hRf (e : Link4D L) : f (reflectPartnerLink e) = f e := by
    simpa only [hrV, hrB, f] using (realTrace_pair_under_reflection V B e).symm
  have hPair (e : Link4D L) : f e = ((wilsonLeftLogForce β W e)ᴴ * Y e).trace.re := by
    change ((wilsonLeftLogForce β W e * W e)ᴴ * B e).trace.re = _
    rw [hB]
    exact realTrace_pair_right_unitary _ _ _ (hWu e)
  change fderiv ℝ (ambientHalfWilsonAction M β) A (fun e => Z e * A e) = _
  rw [ambientHalfWilsonAction_fderiv]
  change fderiv ℝ (ambientWilsonAction β) W B / 2 = _
  rw [hB, wilsonLeftLogForce_exact_firstVariation β W Y hY]
  simp_rw [← hPair]
  rw [sum_eq_twice_halfWeighted_links heven f hRf]
  calc
    _ = -∑ e, halfLinkWeight M e * f e := by ring
    _ = _ := by
      congr 1
      refine Finset.sum_congr rfl (fun e _ => ?_)
      by_cases he : IsClosedPosHalfLink M e
      · simp only [hPair, Y, mirrorLieDirection, he, ↓reduceIte]
        rfl
      · have hb : ¬ IsBoundaryLink M e := fun h => he (closedPosHalf_of_isBoundaryLink h)
        simp only [halfLinkWeight, hb, he, ↓reduceIte, zero_mul]


private theorem ambientHalfWilsonAction_descent_at_fixed {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) {M : ℕ} (heven : L 0 = 2*M) (β : ℝ)
    (U : GaugeConfig N L)
    (hU : reflectMatrixConfig (fun e => (U e).1) = (fun e => (U e).1)) :
    let A : WilsonMatrixConfig N L := fun e => (U e).1
    fderiv ℝ (ambientHalfWilsonAction M β) A (wilsonFlowVectorField β A) =
      -∑ e, halfLinkWeight M e * ((wilsonLeftLogForce β A e)ᴴ *
        wilsonLeftLogForce β A e).trace.re := by
  let A : WilsonMatrixConfig N L := fun e => (U e).1
  have hJ : mirrorMatrixPositiveHalf M A = A := by
    funext e
    by_cases hp : IsClosedPosHalfLink M e
    · simp [mirrorMatrixPositiveHalf, hp]
    · simp only [mirrorMatrixPositiveHalf, hp, ↓reduceIte]
      exact congrFun hU e
  have hJ' : rawGaugeConfig (mirrorPositiveHalf M U) = A :=
    (mirrorMatrixPositiveHalf_on_SUN M U).symm.trans hJ
  have h := weightedHalfWilson_exact_firstVariation heven β U (wilsonLeftLogForce β A)
    (wilsonLeftLogForce_in_LieAlgebra hN β A)
  change fderiv ℝ (ambientHalfWilsonAction M β) A (wilsonFlowVectorField β A) =
    -∑ e, halfLinkWeight M e *
      ((wilsonLeftLogForce β (rawGaugeConfig (mirrorPositiveHalf M U)) e)ᴴ *
        wilsonLeftLogForce β A e).trace.re at h
  rw [hJ'] at h
  exact h

private theorem mirrorPositiveHalf_of_fixed {N : ℕ} {L : Fin 4 → ℕ}
    (M : ℕ) (U : GaugeConfig N L) (hU : siteReflectConfig U = U) :
    mirrorPositiveHalf M U = U := by
  funext e
  simp [mirrorPositiveHalf, hU]

private theorem differentiableAt_ambientHalfWilsonAction {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (M : ℕ) (β : ℝ) (A : WilsonMatrixConfig N L) :
    DifferentiableAt ℝ (ambientHalfWilsonAction M β) A := by
  let J : WilsonMatrixConfig N L →L[ℝ] WilsonMatrixConfig N L := mirrorMatrixPositiveHalfCLM M
  have hW : DifferentiableAt ℝ (ambientWilsonAction β) (J A) :=
    (contDiff_ambientWilsonAction β).differentiable (by simp) _
  have hd := (hW.hasFDerivAt.comp A J.hasFDerivAt).const_smul (1/2 : ℝ)
  have heq : ((1/2 : ℝ) • (ambientWilsonAction β ∘
      (J : WilsonMatrixConfig N L → WilsonMatrixConfig N L))) = ambientHalfWilsonAction M β := by
    funext X
    change (1/2 : ℝ) * ambientWilsonAction β (J X) = ambientWilsonAction β (J X) / 2
    ring
  rw [← heq]
  exact hd.differentiableAt

private theorem siteReflectConfig_gaugeTransform_forFlow {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    siteReflectConfig (gaugeTransform g U) =
      gaugeTransform (g ∘ siteReflect) (siteReflectConfig U) := by
  funext e
  rcases e with ⟨x,i⟩
  by_cases hi : i = 0
  · subst i
    simp only [siteReflectConfig, reflectPartnerLink, ↓reduceIte, gaugeTransform,
      Function.comp_apply, reflect_time_shift, shift_reflect_time, _root_.mul_inv_rev, inv_inv]
    group
  · simp only [siteReflectConfig, reflectPartnerLink, hi, ↓reduceIte, gaugeTransform,
      Function.comp_apply, reflect_spatial_shift _ hi]

/-- Mirror the gauge change from the closed positive half of the sites. -/
def mirrorGaugeSites {N : ℕ} {L : Fin 4 → ℕ}
    (M : ℕ) (g : Site4D L → SUN N) : Site4D L → SUN N :=
  fun x => if (x 0).val ≤ M then g x else g (siteReflect x)

private theorem mirrorGaugeSites_reflect {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2*M) (g : Site4D L → SUN N) :
    mirrorGaugeSites M g ∘ siteReflect = mirrorGaugeSites M g := by
  funext x
  let e : Link4D L := (x, 1)
  have hdir : e.2 ≠ 0 := by change (1 : Fin 4) ≠ 0; decide
  by_cases hb : IsBoundaryLink M e
  · have hx : siteReflect x = x := by
      have h := congrArg Prod.fst (reflectPartnerLink_eq_self_of_isBoundaryLink heven hb)
      simpa [reflectPartnerLink, hdir, e] using h
    simp [Function.comp_apply, hx]
  · have h := reflectPartner_closedPosHalf_iff_not_of_nonBoundary heven hb
    have hx : ((siteReflect x) 0).val ≤ M ↔ ¬(x 0).val ≤ M := by
      simpa [IsClosedPosHalfLink, reflectPartnerLink, hdir, e] using h
    have hI : siteReflect (siteReflect x) = x := siteReflect_involutive x
    simp only [Function.comp_apply, mirrorGaugeSites, hx, hI]
    split <;> simp_all

private theorem edge_end_closedHalf {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2*M) {e : Link4D L} (hp : IsClosedPosHalfLink M e) :
    (e.1 0).val ≤ M ∧ (shiftSite e.1 e.2 0).val ≤ M := by
  by_cases hi : e.2 = 0
  · have hlt : (e.1 0).val < M := by simpa [IsClosedPosHalfLink, hi] using hp
    have hM : 0 < M := by omega
    have hdim : (e.1 0).val + 1 < L 0 := by omega
    rw [hi, val_shiftSite_self_of_lt hdim]
    exact ⟨hlt.le, by omega⟩
  · have hle : (e.1 0).val ≤ M := by simpa [IsClosedPosHalfLink, hi] using hp
    exact ⟨hle, by simpa [shiftSite, Function.update_of_ne (Ne.symm hi)] using hle⟩

theorem mirrorPositiveHalf_gaugeTransform_forFlow {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2*M) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    mirrorPositiveHalf M (gaugeTransform g U) =
      gaugeTransform (mirrorGaugeSites M g) (mirrorPositiveHalf M U) := by
  let V := gaugeTransform (mirrorGaugeSites M g) (mirrorPositiveHalf M U)
  have hV : siteReflectConfig V = V := by
    dsimp only [V]
    rw [siteReflectConfig_gaugeTransform_forFlow, mirrorGaugeSites_reflect heven,
      mirrorPositiveHalf_fixed heven]
  have hmatch (e : Link4D L) (hp : IsClosedPosHalfLink M e) : gaugeTransform g U e = V e := by
    obtain ⟨h₁,h₂⟩ := edge_end_closedHalf heven hp
    simp only [V, gaugeTransform, mirrorGaugeSites, mirrorPositiveHalf, hp, h₁, h₂, ↓reduceIte]
  exact (mirrorPositiveHalf_supported heven _ V hmatch).trans (mirrorPositiveHalf_of_fixed M V hV)

/-- Complete weighted half-space Wilson dynamics on a lattice torus reflected
at both fixed time slices. The time parameter is flow time. On the
reflection-fixed fields the composition law is the actual autonomous flow
law; for a general input the initial operation is mirror preparation.

Reflection positivity refers to the induced observable on the original
Wilson measure, not to conservation of that measure along the flow. -/
theorem exists_globalGaugeCovariantWeightedSiteHalfWilsonFlow {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) {M : ℕ} (heven : L 0 = 2*M)
    (β : ℝ) :
    ∃ Γ : GaugeConfig N L → ℝ → GaugeConfig N L,
      (∀ U, Γ U 0 = mirrorPositiveHalf M U) ∧
      (∀ U V : GaugeConfig N L, (∀ e, IsClosedPosHalfLink M e → U e = V e) → Γ U = Γ V) ∧
      (∀ t, Continuous (fun U => Γ U t)) ∧
      (∀ (g : Site4D L → SUN N) U t,
        Γ (gaugeTransform g U) t = gaugeTransform (mirrorGaugeSites M g) (Γ U t)) ∧
      (∀ (U : GaugeConfig N L) s t, Γ (Γ U s) t = Γ U (t+s)) ∧
      (∀ (U : GaugeConfig N L) t, let A := rawGaugeConfig (Γ U t)
        siteReflectConfig (Γ U t) = Γ U t ∧
          HasDerivAt (fun s => rawGaugeConfig (Γ U s)) (wilsonFlowVectorField β A) t ∧
          HasDerivAt (fun s => actionPosHalf M β (Γ U s) + actionBoundary M β (Γ U s) / 2)
            (-∑ e, halfLinkWeight M e *
              ((wilsonLeftLogForce β A e)ᴴ * wilsonLeftLogForce β A e).trace.re) t) ∧
      (∀ t, ∀ (f : GaugeConfig N L → ℂ), Continuous f →
        let g U := f (Γ U t)
        (wilsonExpectationC N L β (fun U => star (g (siteReflectConfig U)) * g U)).im = 0 ∧
          0 ≤ (wilsonExpectationC N L β (fun U => star (g (siteReflectConfig U)) * g U)).re) := by
  obtain ⟨Φ, hΦ0, hΦder, hΦcont, hΦflow, hΦR⟩ := exists_globalWilsonGradientFlow (L := L) hN β
  let Γ (U : GaugeConfig N L) (t : ℝ) := Φ (mirrorPositiveHalf M U) t
  have hR (U : GaugeConfig N L) (t : ℝ) : siteReflectConfig (Γ U t) = Γ U t := by
    dsimp [Γ]
    rw [← hΦR, mirrorPositiveHalf_fixed heven]
  have hCont (t : ℝ) : Continuous (fun U => Γ U t) :=
    (hΦcont t).comp (continuous_mirrorPositiveHalf M)
  have hSupp (U V : GaugeConfig N L) (h : ∀ e, IsClosedPosHalfLink M e → U e = V e) :
      Γ U = Γ V := congrArg Φ (mirrorPositiveHalf_supported heven U V h)
  refine ⟨Γ, fun U => hΦ0 _, hSupp, hCont, ?_, ?_, ?_, ?_⟩
  · intro g U t
    change Φ (mirrorPositiveHalf M (gaugeTransform g U)) t = _
    rw [mirrorPositiveHalf_gaugeTransform_forFlow heven]
    exact globalWilsonFlow_gauge_of_derivative β Φ hΦ0 hΦder _ _ _
  · intro U s t
    change Φ (mirrorPositiveHalf M (Γ U s)) t = Γ U (t+s)
    rw [mirrorPositiveHalf_of_fixed M _ (hR U s)]
    exact hΦflow _ s t
  · intro U t
    have hd := hΦder (mirrorPositiveHalf M U) t
    let A := rawGaugeConfig (Γ U t)
    have hr : reflectMatrixConfig A = A := by
      change reflectMatrixConfig (rawGaugeConfig (Γ U t)) = rawGaugeConfig (Γ U t)
      rw [show reflectMatrixConfig (rawGaugeConfig (Γ U t)) = rawGaugeConfig (siteReflectConfig (Γ U t))
        from reflectMatrixConfig_on_SUN _, hR]
    refine ⟨hR U t, hd, ?_⟩
    have hE := (differentiableAt_ambientHalfWilsonAction M β A).hasFDerivAt.comp_hasDerivAt t hd
    change HasDerivAt _ (fderiv ℝ (ambientHalfWilsonAction M β) A (wilsonFlowVectorField β A)) t at hE
    rw [ambientHalfWilsonAction_descent_at_fixed hN heven β (Γ U t) hr] at hE
    apply hE.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun q => (ambientHalfWilsonAction_on_SUN heven β (Γ U q)).symm
  · intro t f hf
    exact wilsonExpectationC_siteReflect_pos heven β (hf.comp (hCont t))
      (fun U V huv => congrArg (fun P : ℝ → GaugeConfig N L => f (P t)) (hSupp U V huv))

end

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
