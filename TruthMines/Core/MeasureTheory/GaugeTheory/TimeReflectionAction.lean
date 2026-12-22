module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Lattice4DWilson

/-!
# Euclidean Time Reflection on `ZMod (2 * M)` and Exact Half-Torus 4D Wilson Action Split

Defines the Osterwalder–Schrader site-hyperplane reflection `siteReflectConfig` across `x_0 = 0`
and `x_0 = M` on 4D periodic tori with even temporal extent `L 0 = 2 * M` (`1 ≤ M`), proving:
- Involutive symmetry `siteReflectConfig_involutive`, `configHaar` preservation
  `measurePreserving_siteReflectConfig`, and Wilson action invariance
  `wilsonAction_siteReflectConfig`;
- Boundary-link fixation `siteReflectConfig_eq_self_of_isBoundaryLink` and exact additive half-torus
  action split `wilsonAction_siteReflect_decomposition` with zero cross-terms between the open
  positive and negative half-tori.
-/

@[expose] public section

set_option autoImplicit false

namespace MeasurableEquiv

/-- Reassemble a dependent product on a coordinate in the selected subtype. -/
theorem piEquivPiSubtypeProd_symm_apply_pos {ι : Type*} (α : ι → Type*)
    [∀ i, MeasurableSpace (α i)] (p : ι → Prop) [DecidablePred p]
    (q : ((i : Subtype p) → α i) × ((i : { j // ¬p j }) → α i)) {i : ι} (hi : p i) :
    (MeasurableEquiv.piEquivPiSubtypeProd α p).symm q i = q.1 ⟨i, hi⟩ := by
  change (Equiv.piEquivPiSubtypeProd p α).symm q i = q.1 ⟨i, hi⟩
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]

/-- Reassemble a dependent product on a coordinate in the complementary subtype. -/
theorem piEquivPiSubtypeProd_symm_apply_neg {ι : Type*} (α : ι → Type*)
    [∀ i, MeasurableSpace (α i)] (p : ι → Prop) [DecidablePred p]
    (q : ((i : Subtype p) → α i) × ((i : { j // ¬p j }) → α i)) {i : ι} (hi : ¬p i) :
    (MeasurableEquiv.piEquivPiSubtypeProd α p).symm q i = q.2 ⟨i, hi⟩ := by
  change (Equiv.piEquivPiSubtypeProd p α).symm q i = q.2 ⟨i, hi⟩
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]

end MeasurableEquiv

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Euclidean Time Reflection on `ZMod (2 * M)` and Measure Invariance -/

/-- Exact `ZMod n` valuation formula `(-t - 1).val = n - 1 - t.val` for every `t : ZMod n`. -/
theorem zmod_val_neg_sub_one {n : ℕ} [NeZero n] (t : ZMod n) :
    (-t - 1).val = n - 1 - t.val := by
  have hneg : (-1 : ZMod n).val = n - 1 := by
    cases n with
    | zero => exact (NeZero.ne (0 : ℕ) rfl).elim
    | succ _ => simp
  have hle : t.val ≤ (-1 : ZMod n).val := by
    rw [hneg]
    have hlt := ZMod.val_lt t
    omega
  rw [show -t - 1 = (-1 : ZMod n) - t by abel, ZMod.val_sub hle, hneg]

/-- Exact `ZMod n` valuation formula `(-t).val = n - t.val` whenever `1 ≤ t.val`. -/
theorem zmod_val_neg_of_pos {n : ℕ} [NeZero n] {t : ZMod n} (ht : 1 ≤ t.val) :
    (-t).val = n - t.val := by
  exact ZMod.val_neg_of_ne_zero t (na := ⟨ZMod.val_pos.mp (by omega)⟩)

theorem zmod_neg_eq_self_of_val_zero_or_half {n M : ℕ} [NeZero n]
    (hn : n = 2 * M) {t : ZMod n} (ht : t.val = 0 ∨ t.val = M) :
    -t = t := by
  rcases ht with h0 | hM
  · have ht0 : t = 0 := by
      rw [← ZMod.natCast_zmod_val t, h0, Nat.cast_zero]
    simp [ht0]
  · have hn_pos : 0 < n := NeZero.pos n
    apply ZMod.val_injective
    have hval := zmod_val_neg_of_pos (t := t) (by omega)
    omega

/-- Site-hyperplane Euclidean time reflection `x ↦ (-x_0, x_1, x_2, x_3)`. -/
def siteReflect {L : Fin 4 → ℕ} (x : Site4D L) : Site4D L :=
  Function.update x 0 (-x 0)

/-- Shifted time reflection `x ↦ (-x_0 - 1, x_1, x_2, x_3)` indexing reflected temporal links. -/
def siteReflectShift {L : Fin 4 → ℕ} (x : Site4D L) : Site4D L :=
  Function.update x 0 (-x 0 - 1)

theorem siteReflect_involutive {L : Fin 4 → ℕ} (x : Site4D L) :
    siteReflect (siteReflect x) = x := by
  ext μ
  by_cases h : μ = 0
  · subst h; simp [siteReflect]
  · simp [siteReflect, Function.update_of_ne h]

theorem siteReflectShift_involutive {L : Fin 4 → ℕ} (x : Site4D L) :
    siteReflectShift (siteReflectShift x) = x := by
  ext μ
  by_cases h : μ = 0
  · subst h
    simp only [siteReflectShift, Function.update_self]
    ring
  · simp [siteReflectShift, Function.update_of_ne h]

/-- Partner link of `e : Link4D L` under site-hyperplane Euclidean time reflection. -/
def reflectPartnerLink {L : Fin 4 → ℕ} (e : Link4D L) : Link4D L :=
  if e.2 = 0 then (siteReflectShift e.1, 0) else (siteReflect e.1, e.2)

theorem reflectPartnerLink_snd {L : Fin 4 → ℕ} (e : Link4D L) :
    (reflectPartnerLink e).2 = e.2 := by
  unfold reflectPartnerLink
  split_ifs with h <;> simp [h]

theorem reflectPartnerLink_involutive {L : Fin 4 → ℕ} (e : Link4D L) :
    reflectPartnerLink (reflectPartnerLink e) = e := by
  rcases e with ⟨x, μ⟩
  by_cases h : μ = 0
  · subst h
    simp [reflectPartnerLink, siteReflectShift_involutive]
  · simp [reflectPartnerLink, h, siteReflect_involutive]

/-- Osterwalder–Schrader site-hyperplane reflection on 4D `SU(N)` gauge configurations:
reverses and inverts temporal links `(x, 0) ↦ U(-x_0 - 1, 0)⁻¹` and reflects spatial links
`(x, μ) ↦ U(-x_0, μ)` (`μ ≠ 0`). -/
def siteReflectConfig {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) : GaugeConfig N L :=
  fun e =>
    if e.2 = 0 then (U (reflectPartnerLink e))⁻¹ else U (reflectPartnerLink e)

theorem siteReflectConfig_involutive {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) :
    siteReflectConfig (siteReflectConfig U) = U := by
  funext e
  unfold siteReflectConfig
  by_cases h : e.2 = 0
  · have hp : (reflectPartnerLink e).2 = 0 := by rw [reflectPartnerLink_snd, h]
    simp only [h, hp, ↓reduceIte, reflectPartnerLink_involutive, inv_inv]
  · have hp : (reflectPartnerLink e).2 ≠ 0 := by rw [reflectPartnerLink_snd]; exact h
    simp only [h, hp, ↓reduceIte, reflectPartnerLink_involutive]

theorem continuous_siteReflectConfig {N : ℕ} {L : Fin 4 → ℕ} :
    Continuous (siteReflectConfig (N := N) (L := L)) := by
  refine continuous_pi fun e => ?_
  unfold siteReflectConfig
  by_cases h : e.2 = 0
  · simp only [h, ↓reduceIte]
    exact (continuous_apply (reflectPartnerLink e)).inv
  · simp only [h, ↓reduceIte]
    exact continuous_apply (reflectPartnerLink e)

theorem measurable_siteReflectConfig {N : ℕ} {L : Fin 4 → ℕ} :
    Measurable (siteReflectConfig (N := N) (L := L)) := by
  refine Measurable.of_eval fun e => ?_
  unfold siteReflectConfig
  by_cases h : e.2 = 0
  · simp only [h, ↓reduceIte]
    exact (measurable_pi_apply (reflectPartnerLink e)).inv
  · simp only [h, ↓reduceIte]
    exact measurable_pi_apply (reflectPartnerLink e)

/-- `siteReflectConfig` as a `MeasurableEquiv` on `GaugeConfig N L`. -/
noncomputable def siteReflectMeasurableEquiv (N : ℕ) (L : Fin 4 → ℕ) :
    GaugeConfig N L ≃ᵐ GaugeConfig N L where
  toFun := siteReflectConfig
  invFun := siteReflectConfig
  left_inv := siteReflectConfig_involutive
  right_inv := siteReflectConfig_involutive
  measurable_toFun := measurable_siteReflectConfig
  measurable_invFun := measurable_siteReflectConfig

theorem measurePreserving_siteReflectConfig (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    MeasurePreserving (siteReflectMeasurableEquiv N L) (configHaar N L) (configHaar N L) := by
  let permEquiv : Link4D L ≃ Link4D L :=
    { toFun := reflectPartnerLink
      invFun := reflectPartnerLink
      left_inv := reflectPartnerLink_involutive
      right_inv := reflectPartnerLink_involutive }
  have hmp_perm : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) permEquiv)
      (configHaar N L) (configHaar N L) :=
    measurePreserving_piCongrLeft (fun _ : Link4D L => sunHaar N) permEquiv
  have hmp_inv : MeasurePreserving
      (fun (U : GaugeConfig N L) (e : Link4D L) => if e.2 = 0 then (U e)⁻¹ else U e)
      (configHaar N L) (configHaar N L) := by
    unfold configHaar
    refine measurePreserving_pi
      (μ := fun _ : Link4D L => sunHaar N)
      (ν := fun _ : Link4D L => sunHaar N)
      (f := fun (e : Link4D L) (g : SUN N) => if e.2 = 0 then g⁻¹ else g) fun e => ?_
    by_cases h : e.2 = 0
    · simp only [h, ↓reduceIte]
      exact Measure.measurePreserving_inv (sunHaar N)
    · simp only [h, ↓reduceIte]
      exact MeasurePreserving.id (sunHaar N)
  have hcomp : (siteReflectMeasurableEquiv N L : GaugeConfig N L → GaugeConfig N L) =
      (fun (U : GaugeConfig N L) (e : Link4D L) => if e.2 = 0 then (U e)⁻¹ else U e) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : Link4D L => SUN N) permEquiv) := by
    funext U e
    simp [siteReflectMeasurableEquiv, siteReflectConfig, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply, permEquiv]
  simpa only [hcomp] using hmp_inv.comp hmp_perm

/-! ## Section 2: Plaquette Reflection Invariance and Exact Half-Torus Action Split -/

/-- Reflected partner plaquette under site-hyperplane Euclidean time reflection. -/
def reflectPlaquette {L : Fin 4 → ℕ} (p : Plaquette4D L) : Plaquette4D L :=
  if p.1.2.1 = 0 then
    ⟨(siteReflectShift p.1.1, p.1.2.1, p.1.2.2), p.2⟩
  else
    ⟨(siteReflect p.1.1, p.1.2.1, p.1.2.2), p.2⟩

theorem reflectPlaquette_involutive {L : Fin 4 → ℕ} (p : Plaquette4D L) :
    reflectPlaquette (reflectPlaquette p) = p := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  by_cases h : μ = 0
  · subst h
    simp [reflectPlaquette, siteReflectShift_involutive]
  · simp [reflectPlaquette, h, siteReflect_involutive]

/-- A positive time step becomes the reflected time step with its base reversed. -/
theorem siteReflect_shiftSite_time {L : Fin 4 → ℕ} (x : Site4D L) :
    siteReflect (shiftSite x 0) = siteReflectShift x := by
  ext τ
  by_cases hτ : τ = 0
  · subst hτ
    simp only [siteReflect, shiftSite, siteReflectShift, Function.update_self]
    ring
  · simp [siteReflect, shiftSite, siteReflectShift, Function.update_of_ne hτ]

/-- Recover the reflected base from the reversed oriented time edge. -/
theorem shiftSite_siteReflectShift_time {L : Fin 4 → ℕ} (x : Site4D L) :
    shiftSite (siteReflectShift x) 0 = siteReflect x := by
  ext τ
  by_cases hτ : τ = 0
  · subst hτ
    simp only [siteReflect, shiftSite, siteReflectShift, Function.update_self]
    ring
  · simp [siteReflect, shiftSite, siteReflectShift, Function.update_of_ne hτ]

/-- Site reflection commutes with spatial shifts. -/
theorem siteReflect_shiftSite_spatial {L : Fin 4 → ℕ} (x : Site4D L) {μ : Fin 4} (hμ : μ ≠ 0) :
    siteReflect (shiftSite x μ) = shiftSite (siteReflect x) μ := by
  ext τ
  by_cases hτ0 : τ = 0
  · subst hτ0
    simp [siteReflect, shiftSite, Function.update_of_ne (Ne.symm hμ)]
  · by_cases hτμ : τ = μ
    · subst hτμ
      simp [siteReflect, shiftSite, Function.update_of_ne hμ]
    · simp [siteReflect, shiftSite, Function.update_of_ne hτ0, Function.update_of_ne hτμ]

/-- Time-edge base reflection commutes with spatial shifts. -/
theorem siteReflectShift_shiftSite_spatial {L : Fin 4 → ℕ} (x : Site4D L)
    {μ : Fin 4} (hμ : μ ≠ 0) :
    siteReflectShift (shiftSite x μ) = shiftSite (siteReflectShift x) μ := by
  ext τ
  by_cases hτ0 : τ = 0
  · subst hτ0
    simp [siteReflectShift, shiftSite, Function.update_of_ne (Ne.symm hμ)]
  · by_cases hτμ : τ = μ
    · subst hτμ
      simp [siteReflectShift, shiftSite, Function.update_of_ne hμ]
    · simp [siteReflectShift, shiftSite, Function.update_of_ne hτ0, Function.update_of_ne hτμ]

/-- Site reflection intertwines local gauge change with its reflected site field. -/
theorem siteReflectConfig_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    siteReflectConfig (gaugeTransform g U) =
      gaugeTransform (fun x => g (siteReflect x)) (siteReflectConfig U) := by
  funext ⟨x,i⟩
  by_cases hi : i = 0
  · subst i
    simp only [siteReflectConfig, reflectPartnerLink, ↓reduceIte, gaugeTransform,
      siteReflect_shiftSite_time, shiftSite_siteReflectShift_time, _root_.mul_inv_rev, inv_inv]
    group
  · simp only [siteReflectConfig, reflectPartnerLink, hi, ↓reduceIte, gaugeTransform,
      siteReflect_shiftSite_spatial _ hi]

private theorem re_trace_conj_inv_eq {N : ℕ} (g W : SUN N) :
    (((g⁻¹ * W⁻¹ * g).1).trace).re = (W.1.trace).re := by
  have htr : ((g⁻¹ * W⁻¹ * g).1).trace = (W⁻¹).1.trace := by
    change ((g⁻¹).1 * (W⁻¹).1 * g.1).trace = _
    rw [Matrix.trace_mul_cycle]
    have h1 : g.1 * (g⁻¹).1 = 1 := by
      change (g * g⁻¹).1 = 1
      rw [mul_inv_cancel]
      rfl
    rw [h1, Matrix.one_mul]
  have hstar : (W⁻¹).1 = W.1ᴴ := rfl
  rw [htr, hstar, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem plaquetteHolonomy_siteReflectConfig_re_trace {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (p : Plaquette4D L) :
    ((plaquetteHolonomy (siteReflectConfig U) p).1.trace).re =
      ((plaquetteHolonomy U (reflectPlaquette p)).1.trace).re := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  by_cases hμ : μ = 0
  · subst hμ
    have hν : ν ≠ 0 := ne_of_gt hlt
    let y : Site4D L := siteReflectShift x
    have hy1 : siteReflect (shiftSite x 0) = y := siteReflect_shiftSite_time x
    have hy2 : siteReflectShift (shiftSite x ν) = shiftSite y ν :=
      siteReflectShift_shiftSite_spatial x hν
    have hy3 : siteReflect x = shiftSite y 0 := (shiftSite_siteReflectShift_time x).symm
    have hhol : plaquetteHolonomy (siteReflectConfig U) ⟨(x, 0, ν), hlt⟩ =
        (U (y, 0))⁻¹ * (plaquetteHolonomy U ⟨(y, 0, ν), hlt⟩)⁻¹ * U (y, 0) := by
      unfold plaquetteHolonomy siteReflectConfig reflectPartnerLink
      dsimp only
      simp only [↓reduceIte, hν, hy1, hy2, hy3]
      dsimp only [y]
      group
    have href : reflectPlaquette ⟨(x, 0, ν), hlt⟩ = ⟨(y, 0, ν), hlt⟩ := by
      simp [reflectPlaquette, y]
    rw [hhol, href, re_trace_conj_inv_eq]
  · have hμ' : μ ≠ 0 := hμ
    have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
    have hsμ := siteReflect_shiftSite_spatial x hμ'
    have hsν := siteReflect_shiftSite_spatial x hν
    have hhol : plaquetteHolonomy (siteReflectConfig U) ⟨(x, μ, ν), hlt⟩ =
        plaquetteHolonomy U (reflectPlaquette ⟨(x, μ, ν), hlt⟩) := by
      unfold plaquetteHolonomy siteReflectConfig reflectPartnerLink reflectPlaquette
      dsimp only
      simp only [hμ', hν, ↓reduceIte, hsμ, hsν]
    rw [hhol]

/-- Exact invariance of the 4D `SU(N)` Wilson action under site-hyperplane Euclidean reflection. -/
theorem wilsonAction_siteReflectConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β (siteReflectConfig U) = wilsonAction β U := by
  unfold wilsonAction
  apply congrArg (β * ·)
  simp_rw [plaquetteHolonomy_siteReflectConfig_re_trace]
  let ePlaq : Plaquette4D L ≃ Plaquette4D L :=
    { toFun := reflectPlaquette
      invFun := reflectPlaquette
      left_inv := reflectPlaquette_involutive
      right_inv := reflectPlaquette_involutive }
  exact Fintype.sum_equiv ePlaq _ _ (fun _ => rfl)

/-- Spatial links lying inside the reflection hyperplanes `x_0 = 0` or `x_0 = M`. -/
def IsBoundaryLink (M : ℕ) {L : Fin 4 → ℕ} (e : Link4D L) : Prop :=
  e.2 ≠ 0 ∧ ((e.1 0).val = 0 ∨ (e.1 0).val = M)

instance instDecidablePredIsBoundaryLink (M : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsBoundaryLink M (L := L)) := by
  intro e
  unfold IsBoundaryLink
  infer_instance

/-- The site reflection fixes spatial links on either of the two even-torus boundary slices. -/
theorem reflectPartnerLink_eq_self_of_isBoundaryLink
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {e : Link4D L} (he : IsBoundaryLink M e) :
    reflectPartnerLink e = e := by
  rcases e with ⟨x, μ⟩
  rcases he with ⟨hμ, ht⟩
  unfold reflectPartnerLink
  simp only [hμ, ↓reduceIte, Prod.mk.injEq, and_true]
  ext τ
  by_cases hτ : τ = 0
  · subst hτ
    simp only [siteReflect, Function.update_self]
    exact zmod_neg_eq_self_of_val_zero_or_half heven ht
  · simp [siteReflect, Function.update_of_ne hτ]

/-- A nonboundary link is reflected to a nonboundary link. -/
theorem not_isBoundaryLink_reflectPartnerLink
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {e : Link4D L} (hNB : ¬IsBoundaryLink M e) :
    ¬IsBoundaryLink M (reflectPartnerLink e) := by
  intro hB
  have hfix := reflectPartnerLink_eq_self_of_isBoundaryLink heven hB
  rw [reflectPartnerLink_involutive] at hfix
  rw [← hfix] at hB
  exact hNB hB

/-- Closed positive-time half-torus links: temporal links with `0 ≤ x_0 < M` and spatial links
with `0 ≤ x_0 ≤ M`. -/
def IsClosedPosHalfLink (M : ℕ) {L : Fin 4 → ℕ} (e : Link4D L) : Prop :=
  if e.2 = 0 then (e.1 0).val < M else (e.1 0).val ≤ M

instance instDecidablePredIsClosedPosHalfLink (M : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsClosedPosHalfLink M (L := L)) := by
  intro e
  unfold IsClosedPosHalfLink
  infer_instance

/-- Reflection exchanges positive and negative time coordinates on
nonboundary links, including the reversal of temporal links. -/
theorem reflectPartnerLink_time_lt_half_iff_not_of_nonBoundary
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {e : Link4D L} (hNB : ¬IsBoundaryLink M e) :
    ((reflectPartnerLink e).1 0).val < M ↔ ¬(e.1 0).val < M := by
  rcases e with ⟨x, μ⟩
  have hltL : (x 0).val < L 0 := ZMod.val_lt (x 0)
  by_cases hμ : μ = 0
  · subst hμ
    simp only [reflectPartnerLink, ↓reduceIte, siteReflectShift, Function.update_self,
      zmod_val_neg_sub_one]
    omega
  · simp only [reflectPartnerLink, hμ, ↓reduceIte, siteReflect, Function.update_self]
    have hnot0M : ¬((x 0).val = 0 ∨ (x 0).val = M) := fun h => hNB ⟨hμ, h⟩
    rw [zmod_val_neg_of_pos (by omega)]
    omega

/-- Outside the fixed spatial boundary, the closed positive-half condition
reduces to a strict test of the time coordinate. -/
theorem isClosedPosHalfLink_iff_time_lt_of_nonBoundary
    {L : Fin 4 → ℕ} {M : ℕ} {e : Link4D L} (hNB : ¬IsBoundaryLink M e) :
    IsClosedPosHalfLink M e ↔ (e.1 0).val < M := by
  by_cases hμ : e.2 = 0
  · simp [IsClosedPosHalfLink, hμ]
  · simp only [IsClosedPosHalfLink, hμ, ↓reduceIte]
    have hnot : (e.1 0).val ≠ M := fun h => hNB ⟨hμ, Or.inr h⟩
    omega

theorem siteReflectConfig_eq_self_of_isBoundaryLink {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (U : GaugeConfig N L)
    {e : Link4D L} (he : IsBoundaryLink M e) :
    siteReflectConfig U e = U e := by
  rcases e with ⟨x, μ⟩
  rcases he with ⟨hμ, ht⟩
  unfold siteReflectConfig reflectPartnerLink
  simp only [hμ, ↓reduceIte]
  have hx : siteReflect x = x := by
    ext τ
    by_cases hτ : τ = 0
    · subst hτ
      simp only [siteReflect, Function.update_self]
      exact zmod_neg_eq_self_of_val_zero_or_half heven ht
    · simp [siteReflect, Function.update_of_ne hτ]
  rw [hx]

/-- Spatial plaquettes lying inside the reflection hyperplanes `x_0 = 0` or `x_0 = M`. -/
def IsBoundaryPlaquette (M : ℕ) {L : Fin 4 → ℕ} (p : Plaquette4D L) : Prop :=
  p.1.2.1 ≠ 0 ∧ ((p.1.1 0).val = 0 ∨ (p.1.1 0).val = M)

instance instDecidablePredIsBoundaryPlaquette (M : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsBoundaryPlaquette M (L := L)) := by
  intro p; unfold IsBoundaryPlaquette; infer_instance

/-- Positive-half plaquettes: temporal plaquettes at `0 ≤ x_0 < M` and spatial plaquettes at
`1 ≤ x_0 < M`. -/
def IsPosHalfPlaquette (M : ℕ) {L : Fin 4 → ℕ} (p : Plaquette4D L) : Prop :=
  if p.1.2.1 = 0 then (p.1.1 0).val < M else (1 ≤ (p.1.1 0).val ∧ (p.1.1 0).val < M)

instance instDecidablePredIsPosHalfPlaquette (M : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsPosHalfPlaquette M (L := L)) := by
  intro p; unfold IsPosHalfPlaquette; infer_instance

/-- Negative-half plaquettes: temporal plaquettes at `M ≤ x_0 < 2M` and spatial plaquettes at
`M < x_0 < 2M`. -/
def IsNegHalfPlaquette (M : ℕ) {L : Fin 4 → ℕ} (p : Plaquette4D L) : Prop :=
  if p.1.2.1 = 0 then M ≤ (p.1.1 0).val else M < (p.1.1 0).val

instance instDecidablePredIsNegHalfPlaquette (M : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsNegHalfPlaquette M (L := L)) := by
  intro p; unfold IsNegHalfPlaquette; infer_instance

/-- Boundary hyperplane contribution to the 4D Wilson action. -/
noncomputable def actionBoundary {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M : ℕ) (β : ℝ) (U : GaugeConfig N L) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (IsBoundaryPlaquette M),
    (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

/-- Positive half-torus contribution to the 4D Wilson action. -/
noncomputable def actionPosHalf {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M : ℕ) (β : ℝ) (U : GaugeConfig N L) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (IsPosHalfPlaquette M),
    (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

theorem actionBoundary_congr {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M : ℕ) (β : ℝ) {U V : GaugeConfig N L}
    (h : ∀ e : Link4D L, IsBoundaryLink M e → U e = V e) :
    actionBoundary M β U = actionBoundary M β V := by
  unfold actionBoundary
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_filter] at hp
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  rcases hp.2 with ⟨hμ, ht⟩
  dsimp only at hμ ht
  have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  have hb0 : IsBoundaryLink M (x, μ) := ⟨hμ, ht⟩
  have hb1 : IsBoundaryLink M (shiftSite x μ, ν) := by
    refine ⟨hν, ?_⟩
    dsimp only [shiftSite]
    rwa [Function.update_of_ne (Ne.symm hμ)]
  have hb2 : IsBoundaryLink M (shiftSite x ν, μ) := by
    refine ⟨hμ, ?_⟩
    dsimp only [shiftSite]
    rwa [Function.update_of_ne (Ne.symm hν)]
  have hb3 : IsBoundaryLink M (x, ν) := ⟨hν, ht⟩
  have hhol : plaquetteHolonomy U ⟨(x, μ, ν), hlt⟩ =
      plaquetteHolonomy V ⟨(x, μ, ν), hlt⟩ := by
    unfold plaquetteHolonomy
    dsimp only
    rw [h _ hb0, h _ hb1, h _ hb2, h _ hb3]
  rw [hhol]

theorem actionPosHalf_congr {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ) {U V : GaugeConfig N L}
    (h : ∀ e : Link4D L, IsClosedPosHalfLink M e → U e = V e) :
    actionPosHalf M β U = actionPosHalf M β V := by
  unfold actionPosHalf
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_filter] at hp
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  have hpos := hp.2
  unfold IsPosHalfPlaquette at hpos
  dsimp only at hpos
  by_cases hμ : μ = 0
  · subst hμ
    simp only [↓reduceIte] at hpos
    have hν : ν ≠ 0 := ne_of_gt hlt
    have hc0 : IsClosedPosHalfLink M (x, 0) := by
      simp [IsClosedPosHalfLink, hpos]
    have hc1 : IsClosedPosHalfLink M (shiftSite x 0, ν) := by
      unfold IsClosedPosHalfLink
      simp only [hν, ↓reduceIte, shiftSite, Function.update_self]
      have hlt_2M : (x 0).val + 1 < L 0 := by omega
      have hcast : x 0 + 1 = (((x 0).val + 1 : ℕ) : ZMod (L 0)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (x 0)]
        rw [Nat.cast_add, Nat.cast_one]
      rw [hcast, ZMod.val_natCast_of_lt hlt_2M]
      omega
    have hc2 : IsClosedPosHalfLink M (shiftSite x ν, 0) := by
      unfold IsClosedPosHalfLink
      simp only [↓reduceIte, shiftSite, Function.update_of_ne (Ne.symm hν), hpos]
    have hc3 : IsClosedPosHalfLink M (x, ν) := by
      unfold IsClosedPosHalfLink
      simp only [hν, ↓reduceIte]
      omega
    have hhol : plaquetteHolonomy U ⟨(x, 0, ν), hlt⟩ =
        plaquetteHolonomy V ⟨(x, 0, ν), hlt⟩ := by
      unfold plaquetteHolonomy
      dsimp only
      rw [h _ hc0, h _ hc1, h _ hc2, h _ hc3]
    rw [hhol]
  · have hμ' : μ ≠ 0 := hμ
    simp only [hμ', ↓reduceIte] at hpos
    have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
    have hleM : (x 0).val ≤ M := le_of_lt hpos.2
    have hc0 : IsClosedPosHalfLink M (x, μ) := by simp [IsClosedPosHalfLink, hμ', hleM]
    have hc1 : IsClosedPosHalfLink M (shiftSite x μ, ν) := by
      unfold IsClosedPosHalfLink
      simp only [hν, ↓reduceIte, shiftSite, Function.update_of_ne (Ne.symm hμ'), hleM]
    have hc2 : IsClosedPosHalfLink M (shiftSite x ν, μ) := by
      unfold IsClosedPosHalfLink
      simp only [hμ', ↓reduceIte, shiftSite, Function.update_of_ne (Ne.symm hν), hleM]
    have hc3 : IsClosedPosHalfLink M (x, ν) := by simp [IsClosedPosHalfLink, hν, hleM]
    have hhol : plaquetteHolonomy U ⟨(x, μ, ν), hlt⟩ =
        plaquetteHolonomy V ⟨(x, μ, ν), hlt⟩ := by
      unfold plaquetteHolonomy
      dsimp only
      rw [h _ hc0, h _ hc1, h _ hc2, h _ hc3]
    rw [hhol]

theorem isNegHalfPlaquette_iff_reflect_isPosHalfPlaquette
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (p : Plaquette4D L) :
    IsNegHalfPlaquette M p ↔ IsPosHalfPlaquette M (reflectPlaquette p) := by
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  have hltL : (x 0).val < L 0 := ZMod.val_lt (x 0)
  by_cases hμ : μ = 0
  · subst hμ
    unfold IsNegHalfPlaquette IsPosHalfPlaquette reflectPlaquette siteReflectShift
    simp only [↓reduceIte, Function.update_self, zmod_val_neg_sub_one]
    omega
  · unfold IsNegHalfPlaquette IsPosHalfPlaquette reflectPlaquette siteReflect
    simp only [hμ, ↓reduceIte, Function.update_self]
    by_cases hx0 : (x 0).val = 0
    · have h0 : x 0 = 0 := by rw [← ZMod.natCast_zmod_val (x 0), hx0, Nat.cast_zero]
      simp only [h0, neg_zero, ZMod.val_zero]
      omega
    · rw [zmod_val_neg_of_pos (by omega)]
      omega

/-- Exact 3-way Osterwalder–Schrader decomposition of the 4D `SU(N)` Wilson action across the
reflection hyperplanes `x_0 = 0` and `x_0 = M` on any torus with `L 0 = 2 * M`. -/
theorem wilsonAction_siteReflect_decomposition {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β U =
      actionBoundary M β U + actionPosHalf M β U + actionPosHalf M β (siteReflectConfig U) := by
  let sB := Finset.univ.filter (IsBoundaryPlaquette M (L := L))
  let sP := Finset.univ.filter (IsPosHalfPlaquette M (L := L))
  let sN := Finset.univ.filter (IsNegHalfPlaquette M (L := L))
  have hdisj_BP : Disjoint sB sP := by
    rw [Finset.disjoint_left]
    intro p hpB hpP
    rw [Finset.mem_filter] at hpB hpP
    rcases hpB.2 with ⟨hμ, ht⟩
    unfold IsPosHalfPlaquette at hpP
    simp only [hμ, ↓reduceIte] at hpP
    omega
  have hdisj_BPN : Disjoint (sB ∪ sP) sN := by
    rw [Finset.disjoint_left]
    intro p hpBP hpN
    rw [Finset.mem_filter] at hpN
    rcases Finset.mem_union.mp hpBP with hpB | hpP
    · rw [Finset.mem_filter] at hpB
      rcases hpB.2 with ⟨hμ, ht⟩
      unfold IsNegHalfPlaquette at hpN
      simp only [hμ, ↓reduceIte] at hpN
      omega
    · rw [Finset.mem_filter] at hpP
      unfold IsPosHalfPlaquette at hpP
      unfold IsNegHalfPlaquette at hpN
      by_cases hμ : p.1.2.1 = 0 <;> simp only [hμ, ↓reduceIte] at hpP hpN <;> omega
  have hunion : (sB ∪ sP) ∪ sN = Finset.univ := by
    ext p
    dsimp only [sB, sP, sN]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hltL : (p.1.1 0).val < L 0 := ZMod.val_lt (p.1.1 0)
    unfold IsBoundaryPlaquette IsPosHalfPlaquette IsNegHalfPlaquette
    by_cases hμ : p.1.2.1 = 0
    · simp only [hμ, ne_eq, not_true_eq_false, false_and, ↓reduceIte, false_or]
      omega
    · simp only [hμ, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      omega
  have hneg_eq : (∑ p ∈ sN, (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) =
      ∑ p ∈ sP, (1 - ((plaquetteHolonomy (siteReflectConfig U) p).1.trace.re) / (N : ℝ)) := by
    simp_rw [plaquetteHolonomy_siteReflectConfig_re_trace]
    refine Finset.sum_bij (fun p _ => reflectPlaquette p) ?_ ?_ ?_ ?_
    · intro p hpN
      have hN' : IsNegHalfPlaquette M p := (Finset.mem_filter.mp hpN).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isNegHalfPlaquette_iff_reflect_isPosHalfPlaquette heven p).mp hN'⟩
    · intro p₁ _ p₂ _ h
      have := congrArg reflectPlaquette h
      rwa [reflectPlaquette_involutive, reflectPlaquette_involutive] at this
    · intro q hqP
      refine ⟨reflectPlaquette q, ?_, reflectPlaquette_involutive q⟩
      have hP' : IsPosHalfPlaquette M q := (Finset.mem_filter.mp hqP).2
      rw [← reflectPlaquette_involutive q] at hP'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (isNegHalfPlaquette_iff_reflect_isPosHalfPlaquette heven (reflectPlaquette q)).mpr hP'⟩
    · intro p _
      rw [reflectPlaquette_involutive]
  conv_lhs =>
    unfold wilsonAction
    rw [← hunion, Finset.sum_union hdisj_BPN, Finset.sum_union hdisj_BP, hneg_eq]
  change β * ((∑ x ∈ sB, (1 - (plaquetteHolonomy U x).1.trace.re / (N : ℝ))) +
      (∑ x ∈ sP, (1 - (plaquetteHolonomy U x).1.trace.re / (N : ℝ))) +
      (∑ x ∈ sP, (1 - (plaquetteHolonomy (siteReflectConfig U) x).1.trace.re / (N : ℝ)))) =
    β * (∑ x ∈ sB, (1 - (plaquetteHolonomy U x).1.trace.re / (N : ℝ))) +
      β * (∑ x ∈ sP, (1 - (plaquetteHolonomy U x).1.trace.re / (N : ℝ))) +
      β * (∑ x ∈ sP, (1 - (plaquetteHolonomy (siteReflectConfig U) x).1.trace.re / (N : ℝ)))
  ring


end TruthMines.Core.MeasureTheory.GaugeTheory
