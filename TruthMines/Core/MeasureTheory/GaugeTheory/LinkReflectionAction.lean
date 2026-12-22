module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TruthMines.Core.MeasureTheory.GaugeTheory.LinkReflectionGeometry

/-!
# Crossing action for link-hyperplane reflection

The original exact plaquette split and finite-entry kernel of the Wilson crossing action.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ### Three-Way Link-Reflection Plaquette Decomposition & Matrix-Entry Factorization -/

def IsCrossingPlaquette (M : ℕ) {L : Fin 4 → ℕ} (p : Plaquette4D L) : Prop :=
  p.1.2.1 = 0 ∧ ((p.1.1 0).val = 0 ∨ (p.1.1 0).val = M)

instance instDecidablePredIsCrossingPlaquette (M : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsCrossingPlaquette M (L := L)) := by
  intro p; unfold IsCrossingPlaquette; infer_instance

def IsLinkPosPlaquette (M : ℕ) {L : Fin 4 → ℕ} (p : Plaquette4D L) : Prop :=
  if p.1.2.1 = 0 then 1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val < M
  else 1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val ≤ M

instance instDecidablePredIsLinkPosPlaquette (M : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsLinkPosPlaquette M (L := L)) := by
  intro p; unfold IsLinkPosPlaquette; infer_instance

private def IsLinkNegPlaquette (M : ℕ) {L : Fin 4 → ℕ} (p : Plaquette4D L) : Prop :=
  ¬IsCrossingPlaquette M p ∧ ¬IsLinkPosPlaquette M p

private instance instDecidablePredIsLinkNegPlaquette (M : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsLinkNegPlaquette M (L := L)) := by
  intro p; unfold IsLinkNegPlaquette; infer_instance

private theorem not_isCrossingPlaquette_of_isLinkPosPlaquette {M : ℕ} {L : Fin 4 → ℕ}
    {p : Plaquette4D L} (hp : IsLinkPosPlaquette M p) : ¬IsCrossingPlaquette M p := by
  rintro ⟨hμ, ht⟩
  unfold IsLinkPosPlaquette at hp
  simp only [hμ, ↓reduceIte] at hp
  omega

def linkReflectPlaquette {L : Fin 4 → ℕ} (p : Plaquette4D L) : Plaquette4D L :=
  ⟨(timeShiftSite 1 (reflectPlaquette p).1.1, (reflectPlaquette p).1.2.1,
    (reflectPlaquette p).1.2.2), (reflectPlaquette p).2⟩

theorem linkReflectPlaquette_apply {L : Fin 4 → ℕ} (p : Plaquette4D L) :
    linkReflectPlaquette p =
      if p.1.2.1 = 0 then ⟨(siteReflect p.1.1, 0, p.1.2.2), p.1.2.1.zero_le.trans_lt p.2⟩
      else ⟨(linkReflectSite p.1.1, p.1.2.1, p.1.2.2), p.2⟩ := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  by_cases hμ : μ = 0
  · subst hμ
    unfold linkReflectPlaquette reflectPlaquette
    simp only [↓reduceIte]
    ext1
    refine Prod.ext ?_ rfl
    ext τ
    by_cases hτ : τ = 0
    · subst hτ
      simp only [timeShiftSite, siteReflectShift, siteReflect, Function.update_self]
      ring
    · simp [timeShiftSite, siteReflectShift, siteReflect, Function.update_of_ne hτ]
  · unfold linkReflectPlaquette reflectPlaquette
    simp [hμ, linkReflectSite]

theorem linkReflectPlaquette_involutive {L : Fin 4 → ℕ} (p : Plaquette4D L) :
    linkReflectPlaquette (linkReflectPlaquette p) = p := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  by_cases hμ : μ = 0
  · subst hμ
    simp [linkReflectPlaquette_apply, siteReflect_involutive]
  · simp [linkReflectPlaquette_apply, hμ, linkReflectSite_involutive]

theorem plaquetteHolonomy_linkReflectConfig_re_trace {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (U : GaugeConfig N L) (p : Plaquette4D L) :
    (plaquetteHolonomy (linkReflectConfig U) p).1.trace.re =
      (plaquetteHolonomy U (linkReflectPlaquette p)).1.trace.re := by
  unfold linkReflectConfig
  rw [plaquetteHolonomy_siteReflectConfig_re_trace]
  have hhol : plaquetteHolonomy (timeShiftConfig 1 U) (reflectPlaquette p) =
      plaquetteHolonomy U (linkReflectPlaquette p) := by
    unfold plaquetteHolonomy linkReflectPlaquette
    simp only [timeShiftConfig_apply, timeShiftSite_shiftSite]
  rw [hhol]

private theorem isLinkPosPlaquette_boundary_links {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {p : Plaquette4D L} (hp : IsLinkPosPlaquette M p) :
    IsLinkPosHalf M (p.1.1, p.1.2.1) ∧
    IsLinkPosHalf M (shiftSite p.1.1 p.1.2.1, p.1.2.2) ∧
    IsLinkPosHalf M (shiftSite p.1.1 p.1.2.2, p.1.2.1) ∧
    IsLinkPosHalf M (p.1.1, p.1.2.2) := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  unfold IsLinkPosPlaquette at hp
  dsimp only at hp ⊢
  have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  by_cases hμ : μ = 0
  · subst hμ
    simp only [↓reduceIte] at hp
    have hx_eq : ((x 0).val : ZMod (L 0)) = x 0 := ZMod.natCast_zmod_val (x 0)
    have hs0_val : ((shiftSite x 0) 0).val = (x 0).val + 1 := by
      have hcast : (shiftSite x 0) 0 = (((x 0).val + 1 : ℕ) : ZMod (L 0)) := by
        simp only [shiftSite, Function.update_self, Nat.cast_add, Nat.cast_one]
        rw [hx_eq]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    have hsν_val : ((shiftSite x ν) 0).val = (x 0).val := by
      simp [shiftSite, Function.update_of_ne (Ne.symm hν)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold IsLinkPosHalf; simp only [↓reduceIte]; exact hp
    · unfold IsLinkPosHalf; simp only [hν, ↓reduceIte, hs0_val]; omega
    · unfold IsLinkPosHalf; simp only [↓reduceIte, hsν_val]; exact hp
    · unfold IsLinkPosHalf; simp only [hν, ↓reduceIte]; omega
  · simp only [hμ, ↓reduceIte] at hp
    have hsμ_val : ((shiftSite x μ) 0).val = (x 0).val := by
      simp [shiftSite, Function.update_of_ne (Ne.symm hμ)]
    have hsν_val : ((shiftSite x ν) 0).val = (x 0).val := by
      simp [shiftSite, Function.update_of_ne (Ne.symm hν)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold IsLinkPosHalf; simp only [hμ, ↓reduceIte]; exact hp
    · unfold IsLinkPosHalf; simp only [hν, ↓reduceIte, hsμ_val]; exact hp
    · unfold IsLinkPosHalf; simp only [hμ, ↓reduceIte, hsν_val]; exact hp
    · unfold IsLinkPosHalf; simp only [hν, ↓reduceIte]; exact hp

private theorem isLinkNegPlaquette_iff_reflect_pos {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (p : Plaquette4D L) :
    IsLinkNegPlaquette M p ↔ IsLinkPosPlaquette M (linkReflectPlaquette p) := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  have hltL : (x 0).val < L 0 := ZMod.val_lt (x 0)
  by_cases hμ : μ = 0
  · subst hμ
    simp only [IsLinkNegPlaquette, IsCrossingPlaquette, IsLinkPosPlaquette,
      linkReflectPlaquette_apply, ↓reduceIte, true_and, siteReflect, Function.update_self]
    by_cases h0 : (x 0).val = 0
    · have hx0 : x 0 = 0 := by rw [← ZMod.natCast_zmod_val (x 0), h0, Nat.cast_zero]
      simp [hx0]
    · rw [zmod_val_neg_of_pos (by omega)]
      omega
  · simp only [IsLinkNegPlaquette, IsCrossingPlaquette, IsLinkPosPlaquette,
      linkReflectPlaquette_apply, hμ, ↓reduceIte, false_and, not_false_eq_true, true_and,
      linkReflectSite_time_val (by omega : 2 ≤ L 0)]
    split_ifs with h0 h1 <;> omega

noncomputable def actionLinkPos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) (uP : LinkPosSub M L → SUN N) : ℝ :=
  β * ∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsLinkPosPlaquette M),
    (1 - (plaquetteHolonomy (pairLinkCfg heven hM2 uP (fun _ => 1)) p).1.trace.re / (N : ℝ))

theorem continuous_actionLinkPos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (β : ℝ) :
    Continuous (actionLinkPos (N := N) heven hM2 β) := by
  unfold actionLinkPos
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => ?_)
  refine continuous_const.sub ((Complex.continuous_re.comp ?_).div_const _)
  exact (((continuous_plaquetteHolonomy p).comp
    ((continuous_pairLinkCfg heven hM2).comp
      (continuous_id.prodMk continuous_const))).subtype_val).matrix_trace

abbrev CrossingPlaqSub (M : ℕ) (L : Fin 4 → ℕ) :=
  { p : Plaquette4D L // IsCrossingPlaquette M p }

def crossPosLink {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (pc : CrossingPlaqSub M L) : LinkPosSub M L :=
  let x := pc.1.1.1
  let ν := pc.1.1.2.2
  have hν : ν ≠ 0 := by
    have h0 : pc.1.1.2.1 = 0 := pc.2.1
    have hlt := pc.1.2
    omega
  if h0 : (x 0).val = 0 then
    have hpos : IsLinkPosHalf M (shiftSite x 0, ν) := by
      unfold IsLinkPosHalf
      simp only [hν, ↓reduceIte]
      have hx0 : x 0 = 0 := by rw [← ZMod.natCast_zmod_val (x 0), h0, Nat.cast_zero]
      have hcast : (shiftSite x 0) 0 = ((1 : ℕ) : ZMod (L 0)) := by simp [shiftSite, hx0]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
      omega
    ⟨⟨(shiftSite x 0, ν), not_isCrossingLink_of_isLinkPosHalf hpos⟩, hpos⟩
  else
    have hM : (x 0).val = M := pc.2.2.resolve_left h0
    have hpos : IsLinkPosHalf M (x, ν) := by
      unfold IsLinkPosHalf
      simp only [hν, ↓reduceIte, hM]
      omega
    ⟨⟨(x, ν), not_isCrossingLink_of_isLinkPosHalf hpos⟩, hpos⟩

theorem re_trace_sun_inv {N : ℕ} (g : SUN N) :
    (g⁻¹).1.trace.re = g.1.trace.re := by
  have hinv : (g⁻¹).1 = (g.1)ᴴ := by
    change (star g).1 = (g.1)ᴴ
    simp [Matrix.star_eq_conjTranspose]
  rw [hinv, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem crossingPlaquette_trace_pairLinkCfg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (uP vP : LinkPosSub M L → SUN N) (pc : CrossingPlaqSub M L) :
    (plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) pc.1).1.trace.re =
      ((uP (crossPosLink heven hM2 pc)) * (vP (crossPosLink heven hM2 pc))⁻¹).1.trace.re := by
  rcases pc with ⟨⟨⟨x, μ, ν⟩, hlt⟩, ⟨hμ, ht⟩⟩
  dsimp only at hμ ht
  subst hμ
  have hν : ν ≠ 0 := ne_of_gt hlt
  have hC0 : IsCrossingLink M (x, 0) := ⟨rfl, ht⟩
  have hC2 : IsCrossingLink M (shiftSite x ν, 0) := by
    refine ⟨rfl, ?_⟩
    simpa [shiftSite, Function.update_of_ne (Ne.symm hν)] using ht
  by_cases h0 : (x 0).val = 0
  · have hx0 : x 0 = 0 := by rw [← ZMod.natCast_zmod_val (x 0), h0, Nat.cast_zero]
    let ep := crossPosLink heven hM2 ⟨⟨(x, 0, ν), hlt⟩, ⟨rfl, ht⟩⟩
    have hep_val : ep.1.1 = (shiftSite x 0, ν) := by
      dsimp only [ep, crossPosLink]; simp [h0]
    have hL0 : pairLinkCfg heven hM2 uP vP (x, 0) = 1 :=
      pairLinkCfg_crossing heven hM2 uP vP hC0
    have hL2 : pairLinkCfg heven hM2 uP vP (shiftSite x ν, 0) = 1 :=
      pairLinkCfg_crossing heven hM2 uP vP hC2
    have hL1 : pairLinkCfg heven hM2 uP vP (shiftSite x 0, ν) = uP ep := by
      have hp1 : IsLinkPosHalf M (shiftSite x 0, ν) := by rw [← hep_val]; exact ep.2
      rw [pairLinkCfg_pos heven hM2 uP vP hp1]
      congr 1; ext1; ext1; exact hep_val.symm
    have hNC3 : ¬IsCrossingLink M (x, ν) := fun h => hν h.1
    have hNP3 : ¬IsLinkPosHalf M (x, ν) := by
      unfold IsLinkPosHalf; simp [hν, h0]
    have hL3 : pairLinkCfg heven hM2 uP vP (x, ν) = vP ep := by
      unfold pairLinkCfg
      rw [assembleLinkCfg_neg _ _ _ hNC3 hNP3, posToNegLinkMeasurableEquiv_apply]
      simp only [hν, ↓reduceIte]
      congr 1
      ext1; ext1
      change linkReflectPartner (x, ν) = ep.1.1
      rw [hep_val]
      unfold linkReflectPartner
      simp only [hν, ↓reduceIte, Prod.mk.injEq, and_true]
      ext τ
      by_cases hτ : τ = 0
      · subst hτ
        simp [linkReflectSite, timeShiftSite, siteReflect, shiftSite, hx0]
      · simp [linkReflectSite, timeShiftSite, siteReflect, shiftSite, Function.update_of_ne hτ]
    have hhol : plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) ⟨(x, 0, ν), hlt⟩ =
        uP ep * (vP ep)⁻¹ := by
      unfold plaquetteHolonomy
      dsimp only
      rw [hL0, hL1, hL2, hL3]
      group
    rw [hhol]
  · have hM : (x 0).val = M := ht.resolve_left h0
    let ep := crossPosLink heven hM2 ⟨⟨(x, 0, ν), hlt⟩, ⟨rfl, ht⟩⟩
    have hep_val : ep.1.1 = (x, ν) := by
      dsimp only [ep, crossPosLink]; simp [h0]
    have hL0 : pairLinkCfg heven hM2 uP vP (x, 0) = 1 :=
      pairLinkCfg_crossing heven hM2 uP vP hC0
    have hL2 : pairLinkCfg heven hM2 uP vP (shiftSite x ν, 0) = 1 :=
      pairLinkCfg_crossing heven hM2 uP vP hC2
    have hL3 : pairLinkCfg heven hM2 uP vP (x, ν) = uP ep := by
      have hp3 : IsLinkPosHalf M (x, ν) := by rw [← hep_val]; exact ep.2
      rw [pairLinkCfg_pos heven hM2 uP vP hp3]
      congr 1; ext1; ext1; exact hep_val.symm
    have hs0_val : ((shiftSite x 0) 0).val = M + 1 := by
      have hxM : x 0 = (M : ZMod (L 0)) := by rw [← ZMod.natCast_zmod_val (x 0), hM]
      have hcast : (shiftSite x 0) 0 = ((M + 1 : ℕ) : ZMod (L 0)) := by
        simp [shiftSite, hxM]
      rw [hcast, ZMod.val_natCast_of_lt (by omega)]
    have hNC1 : ¬IsCrossingLink M (shiftSite x 0, ν) := fun h => hν h.1
    have hNP1 : ¬IsLinkPosHalf M (shiftSite x 0, ν) := by
      unfold IsLinkPosHalf; simp [hν, hs0_val]
    have hL1 : pairLinkCfg heven hM2 uP vP (shiftSite x 0, ν) = vP ep := by
      unfold pairLinkCfg
      rw [assembleLinkCfg_neg _ _ _ hNC1 hNP1, posToNegLinkMeasurableEquiv_apply]
      simp only [hν, ↓reduceIte]
      congr 1
      ext1; ext1
      change linkReflectPartner (shiftSite x 0, ν) = ep.1.1
      rw [hep_val]
      unfold linkReflectPartner
      simp only [hν, ↓reduceIte, Prod.mk.injEq, and_true]
      ext τ
      by_cases hτ : τ = 0
      · subst hτ
        simp only [linkReflectSite, timeShiftSite, siteReflect, shiftSite, Function.update_self]
        have hneg : -(x 0) = x 0 := zmod_neg_eq_self_of_val_zero_or_half heven (Or.inr hM)
        have h1 : -(x 0 + 1) + 1 = -(x 0) := by ring
        rw [h1, hneg]
      · simp [linkReflectSite, timeShiftSite, siteReflect, shiftSite, Function.update_of_ne hτ]
    have hhol : plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) ⟨(x, 0, ν), hlt⟩ =
        ((uP ep * (vP ep)⁻¹))⁻¹ := by
      unfold plaquetteHolonomy
      dsimp only
      rw [hL0, hL1, hL2, hL3]
      group
    rw [hhol, re_trace_sun_inv]

/-- Real and imaginary components `cPart 0 z = z.re`, `cPart 1 z = z.im` of a complex number. -/
def cPart (s : Fin 2) (z : ℂ) : ℝ :=
  if s = 0 then z.re else z.im

theorem continuous_cPart (s : Fin 2) : Continuous (cPart s) := by
  unfold cPart
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]; exact Complex.continuous_re
  · simp only [hs, ↓reduceIte]; exact Complex.continuous_im

theorem abs_cPart_le_norm (s : Fin 2) (z : ℂ) : |cPart s z| ≤ ‖z‖ := by
  unfold cPart
  by_cases hs : s = 0
  · simp only [hs, ↓reduceIte]; exact Complex.abs_re_le_norm z
  · simp only [hs, ↓reduceIte]; exact Complex.abs_im_le_norm z

theorem re_trace_mul_inv_eq_sum_cPart {N : ℕ} (A B : SUN N) :
    ((A * B⁻¹).1.trace).re =
      ∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
        cPart s (A.1 a b) * cPart s (B.1 a b) := by
  have hinv : (B⁻¹).1 = (B.1)ᴴ := by
    change (star B).1 = (B.1)ᴴ
    simp [Matrix.star_eq_conjTranspose]
  have hmul : (A * B⁻¹).1 = A.1 * (B.1)ᴴ := by
    change A.1 * (B⁻¹).1 = _
    rw [hinv]
  rw [hmul]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fin.sum_univ_two]
  simp [cPart, Complex.mul_re, Complex.conj_re, Complex.conj_im]

abbrev CrossEntryIdx (N M : ℕ) (L : Fin 4 → ℕ) :=
  CrossingPlaqSub M L × Fin N × Fin N × Fin 2

def crossEntryFn {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (α : CrossEntryIdx N M L) (uP : LinkPosSub M L → SUN N) : ℝ :=
  cPart α.2.2.2 ((uP (crossPosLink heven hM2 α.1)).1 α.2.1 α.2.2.1)

theorem continuous_crossEntryFn {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (α : CrossEntryIdx N M L) :
    Continuous (crossEntryFn heven hM2 α) := by
  unfold crossEntryFn
  refine (continuous_cPart _).comp ?_
  exact ((continuous_apply α.2.2.1).comp ((continuous_apply α.2.1).comp
    ((continuous_apply (crossPosLink heven hM2 α.1)).subtype_val)))

theorem abs_crossEntryFn_le_one {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (α : CrossEntryIdx N M L) (uP : LinkPosSub M L → SUN N) :
    |crossEntryFn heven hM2 α uP| ≤ 1 := by
  unfold crossEntryFn
  exact le_trans (abs_cPart_le_norm _ _)
    (entry_norm_bound_of_unitary
      ((Matrix.mem_specialUnitaryGroup_iff.mp (uP (crossPosLink heven hM2 α.1)).2).1) _ _)

private theorem plaquetteHolonomy_pairLinkCfg_pos_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (uP vP : LinkPosSub M L → SUN N) {p : Plaquette4D L} (hp : IsLinkPosPlaquette M p) :
    plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) p =
      plaquetteHolonomy (pairLinkCfg heven hM2 uP (fun _ => 1)) p := by
  have hb := isLinkPosPlaquette_boundary_links heven hM2 hp
  unfold plaquetteHolonomy
  rw [pairLinkCfg_pos heven hM2 uP vP hb.1,
    pairLinkCfg_pos heven hM2 uP vP hb.2.1,
    pairLinkCfg_pos heven hM2 uP vP hb.2.2.1,
    pairLinkCfg_pos heven hM2 uP vP hb.2.2.2,
    pairLinkCfg_pos heven hM2 uP (fun _ => 1) hb.1,
    pairLinkCfg_pos heven hM2 uP (fun _ => 1) hb.2.1,
    pairLinkCfg_pos heven hM2 uP (fun _ => 1) hb.2.2.1,
    pairLinkCfg_pos heven hM2 uP (fun _ => 1) hb.2.2.2]

theorem wilsonAction_pairLinkCfg_split {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) (uP vP : LinkPosSub M L → SUN N) :
    wilsonAction β (pairLinkCfg heven hM2 uP vP) =
      actionLinkPos heven hM2 β uP + actionLinkPos heven hM2 β vP +
        β * (Fintype.card (CrossingPlaqSub M L) : ℝ) -
        (β / (N : ℝ)) * ∑ α : CrossEntryIdx N M L,
          crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP := by
  let U := pairLinkCfg heven hM2 uP vP
  let g : Plaquette4D L → ℝ := fun p => 1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)
  have hpart1 :
      (∑ p : Plaquette4D L, g p) =
        (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsCrossingPlaquette M), g p) +
        (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => ¬IsCrossingPlaquette M p),
          g p) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (IsCrossingPlaquette M) g).symm
  have hpart2 :
      (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (fun p => ¬IsCrossingPlaquette M p),
        g p) =
      (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsLinkPosPlaquette M), g p) +
      (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsLinkNegPlaquette M), g p) := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Plaquette4D L)).filter (fun p => ¬IsCrossingPlaquette M p))
      (IsLinkPosPlaquette M) g).symm
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit
    have hf1 : (Finset.univ : Finset (Plaquette4D L)).filter
        (fun p => ¬IsCrossingPlaquette M p ∧ IsLinkPosPlaquette M p) =
        (Finset.univ : Finset (Plaquette4D L)).filter (IsLinkPosPlaquette M) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨not_isCrossingPlaquette_of_isLinkPosPlaquette h, h⟩⟩
    rw [hf1] at hsplit
    exact hsplit
  have hpos_eq :
      β * (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsLinkPosPlaquette M), g p) =
        actionLinkPos heven hM2 β uP := by
    unfold actionLinkPos
    apply congrArg (β * ·)
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp only [g, U]
    rw [plaquetteHolonomy_pairLinkCfg_pos_eq heven hM2 uP vP (Finset.mem_filter.mp hp).2]
  have hneg_eq :
      β * (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsLinkNegPlaquette M), g p) =
        actionLinkPos heven hM2 β vP := by
    unfold actionLinkPos
    apply congrArg (β * ·)
    refine Finset.sum_bij (fun p _ => linkReflectPlaquette p) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, (isLinkNegPlaquette_iff_reflect_pos heven hM2 p).mp hp.2⟩
    · intro p₁ _ p₂ _ heq
      have := congrArg linkReflectPlaquette heq
      rwa [linkReflectPlaquette_involutive, linkReflectPlaquette_involutive] at this
    · intro q hq
      refine ⟨linkReflectPlaquette q, ?_, linkReflectPlaquette_involutive q⟩
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [isLinkNegPlaquette_iff_reflect_pos heven hM2, linkReflectPlaquette_involutive]
      exact hq.2
    · intro p hp
      have hpos_rp : IsLinkPosPlaquette M (linkReflectPlaquette p) :=
        (isLinkNegPlaquette_iff_reflect_pos heven hM2 p).mp (Finset.mem_filter.mp hp).2
      have htr : (plaquetteHolonomy U p).1.trace.re =
          (plaquetteHolonomy (pairLinkCfg heven hM2 vP uP) (linkReflectPlaquette p)).1.trace.re := by
        have h1 := plaquetteHolonomy_linkReflectConfig_re_trace
          (pairLinkCfg heven hM2 vP uP) p
        rw [linkReflectConfig_pairLinkCfg] at h1
        exact h1
      dsimp only [g]
      rw [htr, plaquetteHolonomy_pairLinkCfg_pos_eq heven hM2 vP uP hpos_rp]
  have hcross_eq :
      β * (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsCrossingPlaquette M), g p) =
        β * (Fintype.card (CrossingPlaqSub M L) : ℝ) -
          (β / (N : ℝ)) * ∑ α : CrossEntryIdx N M L,
            crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP := by
    have hsub :
        (∑ p ∈ (Finset.univ : Finset (Plaquette4D L)).filter (IsCrossingPlaquette M), g p) =
          ∑ pc : CrossingPlaqSub M L, g pc.1 := by
      refine (Finset.sum_bij (fun (pc : CrossingPlaqSub M L) _ => pc.1)
        (fun pc _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, pc.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)).symm
    rw [hsub]
    have hterm : ∀ pc : CrossingPlaqSub M L,
        g pc.1 = 1 - (∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
          crossEntryFn heven hM2 (pc, a, b, s) uP *
            crossEntryFn heven hM2 (pc, a, b, s) vP) / (N : ℝ) := by
      intro pc
      dsimp only [g, U]
      rw [crossingPlaquette_trace_pairLinkCfg, re_trace_mul_inv_eq_sum_cPart]
      rfl
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Finset.sum_div]
    have hprod_sum :
        (∑ α : CrossEntryIdx N M L,
          crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP) =
        ∑ pc : CrossingPlaqSub M L, ∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
          crossEntryFn heven hM2 (pc, a, b, s) uP *
            crossEntryFn heven hM2 (pc, a, b, s) vP := by
      change (∑ α : CrossingPlaqSub M L × Fin N × Fin N × Fin 2,
          crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP) = _
      simp only [Fintype.sum_prod_type]
    rw [← hprod_sum]
    ring
  change β * (∑ p : Plaquette4D L, g p) = _
  rw [hpart1, hpart2, mul_add, mul_add, hpos_eq, hneg_eq, hcross_eq]
  ring

noncomputable def linkModeInt {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) (F : GaugeConfig N L → ℂ) {n : ℕ} (f : Fin n → CrossEntryIdx N M L) : ℂ :=
  ∫ uP, ((Real.exp (-actionLinkPos heven hM2 β uP) *
    ∏ m, crossEntryFn heven hM2 (f m) uP : ℝ) : ℂ) *
    F (pairLinkCfg heven hM2 uP (fun _ => 1))
    ∂(Measure.pi fun _ : LinkPosSub M L => sunHaar N)

/-- Partial sums of the exponential series of the crossing action. The entry `α` of a crossing
plaquette carries the additional weight `c α`. -/
noncomputable def linkSeriesPartial {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) (c : CrossEntryIdx N M L → ℝ) (F : GaugeConfig N L → ℂ) (K : ℕ) : ℝ :=
  Real.exp (-(β * (Fintype.card (CrossingPlaqSub M L) : ℝ))) *
    ∑ n ∈ Finset.range K,
      ((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) *
        ∑ f : (Fin n → CrossEntryIdx N M L), (∏ m, c (f m)) * ‖linkModeInt heven hM2 β F f‖ ^ 2

/-- The crossing action in matrix entries, with the weight `c α` at the entry `α`. -/
noncomputable def linkCrossSum {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) (c : CrossEntryIdx N M L → ℝ) (uP vP : LinkPosSub M L → SUN N) : ℝ :=
  (β / (N : ℝ)) * ∑ α : CrossEntryIdx N M L,
    c α * (crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP)

theorem continuous_linkCrossSum {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (β : ℝ)
    (c : CrossEntryIdx N M L → ℝ) :
    Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
      linkCrossSum heven hM2 β c q.1 q.2) := by
  unfold linkCrossSum
  refine continuous_const.mul (continuous_finsetSum _ fun α _ => continuous_const.mul ?_)
  exact ((continuous_crossEntryFn heven hM2 α).comp continuous_fst).mul
    ((continuous_crossEntryFn heven hM2 α).comp continuous_snd)

noncomputable def linkBaseWt {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) (F : GaugeConfig N L → ℂ) (uP : LinkPosSub M L → SUN N) : ℂ :=
  (Real.exp (-actionLinkPos heven hM2 β uP) : ℂ) * F (pairLinkCfg heven hM2 uP (fun _ => 1))

/-! ### Four-Dimensional Hypercubic Coordinate-Permutation Transport (`S₄`) -/

/-- Permuted 4D torus extents `(σ · L)_μ = L (σ⁻¹ μ)`. -/
abbrev spacetimePermDim (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) : Fin 4 → ℕ :=
  fun μ => L (σ.symm μ)

scoped instance instNeZeroSpacetimePermDim (σ : Equiv.Perm (Fin 4)) {L : Fin 4 → ℕ}
    [h : ∀ μ, NeZero (L μ)] (μ : Fin 4) : NeZero (spacetimePermDim σ L μ) :=
  h (σ.symm μ)

/-- Site equivalence `Site4D L ≃ Site4D (spacetimePermDim σ L)` transporting coordinates along `σ`. -/
def spacetimePermSiteEquiv (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    Site4D L ≃ Site4D (spacetimePermDim σ L) :=
  Equiv.piCongrLeft' (fun μ : Fin 4 => ZMod (L μ)) σ

theorem spacetimePermSiteEquiv_shiftSite (σ : Equiv.Perm (Fin 4)) {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) :
    spacetimePermSiteEquiv σ L (shiftSite x μ) =
      shiftSite (spacetimePermSiteEquiv σ L x) (σ μ) := by
  ext ρ
  change shiftSite x μ (σ.symm ρ) = shiftSite (spacetimePermSiteEquiv σ L x) (σ μ) ρ
  unfold shiftSite
  by_cases h : σ.symm ρ = μ
  · subst h
    rw [Equiv.apply_symm_apply, Function.update_self, Function.update_self]
    rfl
  · have h' : ρ ≠ σ μ := fun heq => h ((Equiv.symm_apply_eq σ).mpr heq)
    rw [Function.update_of_ne h, Function.update_of_ne h']
    rfl

/-- Link equivalence `Link4D L ≃ Link4D (spacetimePermDim σ L)` induced by `σ`. -/
def spacetimePermLinkEquiv (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    Link4D L ≃ Link4D (spacetimePermDim σ L) :=
  Equiv.prodCongr (spacetimePermSiteEquiv σ L) σ

/-- Measurable configuration pullback along an `S₄` coordinate permutation `σ`. -/
noncomputable def pullSpacetimePerm (N : ℕ) (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    GaugeConfig N (spacetimePermDim σ L) ≃ᵐ GaugeConfig N L :=
  MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) (spacetimePermLinkEquiv σ L).symm

theorem pullSpacetimePerm_apply {N : ℕ} (σ : Equiv.Perm (Fin 4)) {L : Fin 4 → ℕ}
    (U' : GaugeConfig N (spacetimePermDim σ L)) (x : Site4D L) (μ : Fin 4) :
    pullSpacetimePerm N σ L U' (x, μ) =
      U' (spacetimePermSiteEquiv σ L x, σ μ) := by
  simp only [pullSpacetimePerm, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
    Equiv.symm_symm, spacetimePermLinkEquiv, Equiv.prodCongr_apply, Prod.map_apply, eqRec_eq_cast,
    cast_eq]

/-- Bijection on oriented coordinate planes `{ q : Fin 4 × Fin 4 // q.1 < q.2 }` induced by `σ`. -/
def permOrientedPair4D (σ : Equiv.Perm (Fin 4)) :
    { q : Fin 4 × Fin 4 // q.1 < q.2 } ≃ { q : Fin 4 × Fin 4 // q.1 < q.2 } where
  toFun q :=
    ⟨(min (σ q.1.1) (σ q.1.2), max (σ q.1.1) (σ q.1.2)),
      min_lt_max.mpr (σ.injective.ne (ne_of_lt q.2))⟩
  invFun q' :=
    ⟨(min (σ.symm q'.1.1) (σ.symm q'.1.2), max (σ.symm q'.1.1) (σ.symm q'.1.2)),
      min_lt_max.mpr (σ.symm.injective.ne (ne_of_lt q'.2))⟩
  left_inv q := by
    rcases q with ⟨⟨a, b⟩, hab⟩
    ext1; dsimp only
    rcases lt_trichotomy (σ a) (σ b) with hlt | heq | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
        σ.symm_apply_apply, σ.symm_apply_apply,
        min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    · exact absurd (σ.injective heq) (ne_of_lt hab)
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
        σ.symm_apply_apply, σ.symm_apply_apply,
        min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]
  right_inv q' := by
    rcases q' with ⟨⟨a, b⟩, hab⟩
    ext1; dsimp only
    rcases lt_trichotomy (σ.symm a) (σ.symm b) with hlt | heq | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt),
        σ.apply_symm_apply, σ.apply_symm_apply,
        min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    · exact absurd (σ.symm.injective heq) (ne_of_lt hab)
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt),
        σ.apply_symm_apply, σ.apply_symm_apply,
        min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]

/-- Plaquette bijection `Plaquette4D L ≃ Plaquette4D (spacetimePermDim σ L)` sorting oriented planes. -/
def spacetimePlaquetteEquiv (σ : Equiv.Perm (Fin 4)) (L : Fin 4 → ℕ) :
    Plaquette4D L ≃ Plaquette4D (spacetimePermDim σ L) where
  toFun p :=
    let q' := permOrientedPair4D σ ⟨p.1.2, p.2⟩
    ⟨(spacetimePermSiteEquiv σ L p.1.1, q'.1), q'.2⟩
  invFun p' :=
    let q := (permOrientedPair4D σ).symm ⟨p'.1.2, p'.2⟩
    ⟨((spacetimePermSiteEquiv σ L).symm p'.1.1, q.1), q.2⟩
  left_inv p := by
    rcases p with ⟨⟨x, pair⟩, h⟩
    ext1
    simp only [Prod.mk.injEq, Equiv.symm_apply_apply, true_and]
    exact congrArg Subtype.val ((permOrientedPair4D σ).left_inv ⟨pair, h⟩)
  right_inv p' := by
    rcases p' with ⟨⟨x', pair'⟩, h'⟩
    ext1
    simp only [Prod.mk.injEq, Equiv.apply_symm_apply, true_and]
    exact congrArg Subtype.val ((permOrientedPair4D σ).right_inv ⟨pair', h'⟩)

theorem plaquetteHolonomy_pullSpacetimePerm_re_trace {N : ℕ} (σ : Equiv.Perm (Fin 4))
    {L : Fin 4 → ℕ} (U' : GaugeConfig N (spacetimePermDim σ L)) (p : Plaquette4D L) :
    (plaquetteHolonomy (pullSpacetimePerm N σ L U') p).1.trace.re =
      (plaquetteHolonomy U' (spacetimePlaquetteEquiv σ L p)).1.trace.re := by
  rcases p with ⟨⟨x, ⟨μ, ν⟩⟩, hμν⟩
  rcases lt_trichotomy (σ μ) (σ ν) with hlt | heq | hgt
  · have hhol : plaquetteHolonomy (pullSpacetimePerm N σ L U') ⟨(x, (μ, ν)), hμν⟩ =
        plaquetteHolonomy U' (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩) := by
      unfold plaquetteHolonomy
      rw [pullSpacetimePerm_apply, pullSpacetimePerm_apply,
        pullSpacetimePerm_apply, pullSpacetimePerm_apply,
        spacetimePermSiteEquiv_shiftSite, spacetimePermSiteEquiv_shiftSite]
      have hp1 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.1 =
          spacetimePermSiteEquiv σ L x := rfl
      have hp2 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.2.1 = σ μ :=
        min_eq_left (le_of_lt hlt)
      have hp3 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.2.2 = σ ν :=
        max_eq_right (le_of_lt hlt)
      rw [hp1, hp2, hp3]
    rw [hhol]
  · exact absurd (σ.injective heq) (ne_of_lt hμν)
  · have hhol : plaquetteHolonomy (pullSpacetimePerm N σ L U') ⟨(x, (μ, ν)), hμν⟩ =
        (plaquetteHolonomy U' (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩))⁻¹ := by
      unfold plaquetteHolonomy
      rw [pullSpacetimePerm_apply, pullSpacetimePerm_apply,
        pullSpacetimePerm_apply, pullSpacetimePerm_apply,
        spacetimePermSiteEquiv_shiftSite, spacetimePermSiteEquiv_shiftSite]
      have hp1 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.1 =
          spacetimePermSiteEquiv σ L x := rfl
      have hp2 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.2.1 = σ ν :=
        min_eq_right (le_of_lt hgt)
      have hp3 : (spacetimePlaquetteEquiv σ L ⟨(x, (μ, ν)), hμν⟩).1.2.2 = σ μ :=
        max_eq_left (le_of_lt hgt)
      rw [hp1, hp2, hp3]
      group
    rw [hhol, re_trace_sun_inv]

theorem wilsonAction_pullSpacetimePerm {N : ℕ} (σ : Equiv.Perm (Fin 4))
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (U' : GaugeConfig N (spacetimePermDim σ L)) :
    wilsonAction β (pullSpacetimePerm N σ L U') = wilsonAction β U' := by
  unfold wilsonAction
  apply congrArg (β * ·)
  simp_rw [plaquetteHolonomy_pullSpacetimePerm_re_trace]
  exact Fintype.sum_equiv (spacetimePlaquetteEquiv σ L) _ _ (fun _ => rfl)

theorem partitionFunction_spacetimePerm (N : ℕ) (σ : Equiv.Perm (Fin 4))
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) :
    partitionFunction N L β = partitionFunction N (spacetimePermDim σ L) β := by
  have hmp : MeasurePreserving (pullSpacetimePerm N σ L)
      (configHaar N (spacetimePermDim σ L)) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N)
      (spacetimePermLinkEquiv σ L).symm
  unfold partitionFunction
  rw [← hmp.integral_comp' (boltzmannWeight β)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U' => ?_)
  dsimp only
  unfold boltzmannWeight
  rw [wilsonAction_pullSpacetimePerm]

theorem wilsonExpectation_pullSpacetimePerm (N : ℕ) (σ : Equiv.Perm (Fin 4))
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (β : ℝ) (F : GaugeConfig N L → ℝ) :
    wilsonExpectation N (spacetimePermDim σ L) β (fun U' => F (pullSpacetimePerm N σ L U')) =
      wilsonExpectation N L β F := by
  have hmp : MeasurePreserving (pullSpacetimePerm N σ L)
      (configHaar N (spacetimePermDim σ L)) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N)
      (spacetimePermLinkEquiv σ L).symm
  unfold wilsonExpectation
  rw [partitionFunction_spacetimePerm N σ L β]
  congr 1
  rw [← hmp.integral_comp' (fun U => F U * boltzmannWeight β U)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U' => ?_)
  dsimp only
  unfold boltzmannWeight
  rw [wilsonAction_pullSpacetimePerm]

end TruthMines.Core.MeasureTheory.GaugeTheory
