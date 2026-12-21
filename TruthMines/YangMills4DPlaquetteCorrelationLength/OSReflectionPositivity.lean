module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TimeReflectionAction

/-!
# Exact 4D Non-Abelian `SU(N)` Osterwalder–Schrader Reflection Positivity and Cauchy–Schwarz

Disintegrates the 4D product `SU(N)` Haar measure into boundary, positive-half, and negative-half
link coordinates and matches the negative-half integral to the conjugate positive-half integral via
`negToPosMeasurableEquiv`, establishing for all `N`, all `β ∈ ℝ`, and all `L 0 = 2 * M` (`1 ≤ M`):
- Exact OS reflection positivity `wilsonExpectationC_siteReflect_pos`:
  `(⟨star (F ∘ siteReflectConfig) * F⟩_{N, L, β}).im = 0` and
  `0 ≤ (⟨star (F ∘ siteReflectConfig) * F⟩_{N, L, β}).re` for every continuous `F` supported on
  `IsClosedPosHalfLink M`;
- Complex Gibbs expectation linearity, Hermitian symmetry `wilsonExpectationC_siteReflect_symm`,
  and OS sesquilinear Cauchy–Schwarz `wilsonExpectationC_siteReflect_cauchy_schwarz`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.MeasureTheory.GaugeTheory

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 3: Exact 4D Non-Abelian Osterwalder–Schrader Reflection Positivity & Cauchy–Schwarz -/

private abbrev BoundarySub (M : ℕ) (L : Fin 4 → ℕ) :=
  { e : Link4D L // IsBoundaryLink M e }

private abbrev NonBoundarySub (M : ℕ) (L : Fin 4 → ℕ) :=
  { e : Link4D L // ¬IsBoundaryLink M e }

private def IsPosNonBoundary (M : ℕ) {L : Fin 4 → ℕ} (e : NonBoundarySub M L) : Prop :=
  (e.1.1 0).val < M

private instance instDecidablePredIsPosNonBoundary (M : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsPosNonBoundary M (L := L)) := by
  intro e; unfold IsPosNonBoundary; infer_instance

private abbrev PosSub (M : ℕ) (L : Fin 4 → ℕ) :=
  { e : NonBoundarySub M L // IsPosNonBoundary M e }

private abbrev NegSub (M : ℕ) (L : Fin 4 → ℕ) :=
  { e : NonBoundarySub M L // ¬IsPosNonBoundary M e }

private theorem piEquivPiSubtypeProd_symm_apply_pos {ι : Type*} (α : ι → Type*)
    [∀ i, MeasurableSpace (α i)] (p : ι → Prop) [DecidablePred p]
    (q : ((i : Subtype p) → α i) × ((i : { j // ¬p j }) → α i)) {i : ι} (hi : p i) :
    (MeasurableEquiv.piEquivPiSubtypeProd α p).symm q i = q.1 ⟨i, hi⟩ := by
  change (Equiv.piEquivPiSubtypeProd p α).symm q i = q.1 ⟨i, hi⟩
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]

private theorem piEquivPiSubtypeProd_symm_apply_neg {ι : Type*} (α : ι → Type*)
    [∀ i, MeasurableSpace (α i)] (p : ι → Prop) [DecidablePred p]
    (q : ((i : Subtype p) → α i) × ((i : { j // ¬p j }) → α i)) {i : ι} (hi : ¬p i) :
    (MeasurableEquiv.piEquivPiSubtypeProd α p).symm q i = q.2 ⟨i, hi⟩ := by
  change (Equiv.piEquivPiSubtypeProd p α).symm q i = q.2 ⟨i, hi⟩
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]

private theorem reflectPartnerLink_eq_self_of_isBoundaryLink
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

private theorem not_isBoundaryLink_reflectPartnerLink
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {e : Link4D L} (hNB : ¬IsBoundaryLink M e) :
    ¬IsBoundaryLink M (reflectPartnerLink e) := by
  intro hB
  have hfix := reflectPartnerLink_eq_self_of_isBoundaryLink heven hB
  rw [reflectPartnerLink_involutive] at hfix
  rw [← hfix] at hB
  exact hNB hB

private theorem isPosNonBoundary_reflect_iff
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (e : NonBoundarySub M L) :
    IsPosNonBoundary M ⟨reflectPartnerLink e.1,
      not_isBoundaryLink_reflectPartnerLink heven e.2⟩ ↔
      ¬IsPosNonBoundary M e := by
  rcases e with ⟨⟨x, μ⟩, hNB⟩
  unfold IsPosNonBoundary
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

private def partnerPosNegEquiv {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) :
    PosSub M L ≃ NegSub M L where
  toFun ep :=
    ⟨⟨reflectPartnerLink ep.1.1, not_isBoundaryLink_reflectPartnerLink heven ep.1.2⟩,
      fun h => absurd ep.2 ((isPosNonBoundary_reflect_iff heven ep.1).mp h)⟩
  invFun en :=
    ⟨⟨reflectPartnerLink en.1.1, not_isBoundaryLink_reflectPartnerLink heven en.1.2⟩,
      (isPosNonBoundary_reflect_iff heven en.1).mpr en.2⟩
  left_inv ep := by
    ext1; ext1
    exact reflectPartnerLink_involutive ep.1.1
  right_inv en := by
    ext1; ext1
    exact reflectPartnerLink_involutive en.1.1

private noncomputable def negToPosMeasurableEquiv (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) :
    (NegSub M L → SUN N) ≃ᵐ (PosSub M L → SUN N) :=
  (MeasurableEquiv.piCongrLeft (fun _ : PosSub M L => SUN N)
    (partnerPosNegEquiv heven).symm).trans
    { toFun := fun uP ep => if ep.1.1.2 = 0 then (uP ep)⁻¹ else uP ep
      invFun := fun uP ep => if ep.1.1.2 = 0 then (uP ep)⁻¹ else uP ep
      left_inv := fun uP => by
        funext ep
        by_cases h : ep.1.1.2 = 0
        · simp only [h, ↓reduceIte, inv_inv]
        · simp only [h, ↓reduceIte]
      right_inv := fun uP => by
        funext ep
        by_cases h : ep.1.1.2 = 0
        · simp only [h, ↓reduceIte, inv_inv]
        · simp only [h, ↓reduceIte]
      measurable_toFun := by
        refine (continuous_pi fun ep => ?_).measurable
        dsimp only [Equiv.coe_fn_mk]
        by_cases h : ep.1.1.2 = 0
        · simp only [h, ↓reduceIte]
          exact (continuous_apply (A := fun _ : PosSub M L => SUN N) ep).inv
        · simp only [h, ↓reduceIte]
          exact continuous_apply (A := fun _ : PosSub M L => SUN N) ep
      measurable_invFun := by
        refine (continuous_pi fun ep => ?_).measurable
        dsimp only [Equiv.coe_fn_symm_mk]
        by_cases h : ep.1.1.2 = 0
        · simp only [h, ↓reduceIte]
          exact (continuous_apply (A := fun _ : PosSub M L => SUN N) ep).inv
        · simp only [h, ↓reduceIte]
          exact continuous_apply (A := fun _ : PosSub M L => SUN N) ep }

private theorem measurePreserving_negToPos (N : ℕ) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) :
    MeasurePreserving (negToPosMeasurableEquiv N heven)
      (Measure.pi fun _ : NegSub M L => sunHaar N)
      (Measure.pi fun _ : PosSub M L => sunHaar N) := by
  unfold negToPosMeasurableEquiv
  refine MeasurePreserving.trans
    (measurePreserving_piCongrLeft (fun _ : PosSub M L => sunHaar N)
      (partnerPosNegEquiv heven).symm) ?_
  change MeasurePreserving
    (fun (uP : PosSub M L → SUN N) (ep : PosSub M L) =>
      if ep.1.1.2 = 0 then (uP ep)⁻¹ else uP ep)
    (Measure.pi fun _ : PosSub M L => sunHaar N)
    (Measure.pi fun _ : PosSub M L => sunHaar N)
  refine measurePreserving_pi
    (μ := fun _ : PosSub M L => sunHaar N)
    (ν := fun _ : PosSub M L => sunHaar N)
    (f := fun (ep : PosSub M L) (g : SUN N) => if ep.1.1.2 = 0 then g⁻¹ else g) fun ep => ?_
  by_cases h : ep.1.1.2 = 0
  · simp only [h, ↓reduceIte]; exact Measure.measurePreserving_inv (sunHaar N)
  · simp only [h, ↓reduceIte]; exact MeasurePreserving.id (sunHaar N)

private noncomputable def assembleCfg {N : ℕ} {L : Fin 4 → ℕ} {M : ℕ}
    (uB : BoundarySub M L → SUN N)
    (uP : PosSub M L → SUN N)
    (uN : NegSub M L → SUN N) : GaugeConfig N L :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => SUN N) (IsBoundaryLink M)).symm
    (uB, (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : NonBoundarySub M L => SUN N) (IsPosNonBoundary M)).symm (uP, uN))

private noncomputable def halfCfg {N : ℕ} {L : Fin 4 → ℕ} {M : ℕ}
    (uB : BoundarySub M L → SUN N)
    (uP : PosSub M L → SUN N) : GaugeConfig N L :=
  assembleCfg uB uP (fun _ => 1)

private theorem assembleCfg_eq_halfCfg_on_boundary {N : ℕ} {L : Fin 4 → ℕ} {M : ℕ}
    (uB : BoundarySub M L → SUN N) (uP : PosSub M L → SUN N) (uN : NegSub M L → SUN N)
    {e : Link4D L} (he : IsBoundaryLink M e) :
    assembleCfg uB uP uN e = halfCfg uB (fun _ => 1) e := by
  unfold halfCfg assembleCfg
  rw [piEquivPiSubtypeProd_symm_apply_pos _ _ _ he,
    piEquivPiSubtypeProd_symm_apply_pos _ _ _ he]

private theorem isPosNonBoundary_of_closedPos_not_boundary {M : ℕ} {L : Fin 4 → ℕ}
    {e : Link4D L} (hc : IsClosedPosHalfLink M e) (hNB : ¬IsBoundaryLink M e) :
    IsPosNonBoundary M ⟨e, hNB⟩ := by
  unfold IsClosedPosHalfLink at hc
  unfold IsPosNonBoundary
  dsimp only
  by_cases hμ : e.2 = 0
  · simpa [hμ] using hc
  · simp only [hμ, ↓reduceIte] at hc
    have hnot : ¬((e.1 0).val = 0 ∨ (e.1 0).val = M) := fun h => hNB ⟨hμ, h⟩
    omega

private theorem assembleCfg_eq_halfCfg_on_closedPos {N : ℕ} {L : Fin 4 → ℕ} {M : ℕ}
    (uB : BoundarySub M L → SUN N) (uP : PosSub M L → SUN N) (uN : NegSub M L → SUN N)
    {e : Link4D L} (hc : IsClosedPosHalfLink M e) :
    assembleCfg uB uP uN e = halfCfg uB uP e := by
  unfold halfCfg assembleCfg
  by_cases hB : IsBoundaryLink M e
  · rw [piEquivPiSubtypeProd_symm_apply_pos _ _ _ hB,
      piEquivPiSubtypeProd_symm_apply_pos _ _ _ hB]
  · have hP := isPosNonBoundary_of_closedPos_not_boundary hc hB
    rw [piEquivPiSubtypeProd_symm_apply_neg _ _ _ hB,
      piEquivPiSubtypeProd_symm_apply_neg _ _ _ hB]
    dsimp only
    rw [piEquivPiSubtypeProd_symm_apply_pos _ _ _ hP,
      piEquivPiSubtypeProd_symm_apply_pos _ _ _ hP]

private theorem siteReflect_assembleCfg_eq_halfCfg_on_closedPos
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (uB : BoundarySub M L → SUN N) (uP : PosSub M L → SUN N) (uN : NegSub M L → SUN N)
    {e : Link4D L} (hc : IsClosedPosHalfLink M e) :
    siteReflectConfig (assembleCfg uB uP uN) e =
      halfCfg uB (negToPosMeasurableEquiv N heven uN) e := by
  by_cases hB : IsBoundaryLink M e
  · rw [siteReflectConfig_eq_self_of_isBoundaryLink heven _ hB]
    unfold halfCfg assembleCfg
    rw [piEquivPiSubtypeProd_symm_apply_pos _ _ _ hB,
      piEquivPiSubtypeProd_symm_apply_pos _ _ _ hB]
  · have hP := isPosNonBoundary_of_closedPos_not_boundary hc hB
    let ep : PosSub M L := ⟨⟨e, hB⟩, hP⟩
    have hNB_ref : ¬IsBoundaryLink M (reflectPartnerLink e) :=
      not_isBoundaryLink_reflectPartnerLink heven hB
    have hN_ref : ¬IsPosNonBoundary M ⟨reflectPartnerLink e, hNB_ref⟩ :=
      fun h => absurd hP ((isPosNonBoundary_reflect_iff heven ⟨e, hB⟩).mp h)
    have hRHS : halfCfg uB (negToPosMeasurableEquiv N heven uN) e =
        negToPosMeasurableEquiv N heven uN ep := by
      unfold halfCfg assembleCfg
      rw [piEquivPiSubtypeProd_symm_apply_neg _ _ _ hB]
      dsimp only
      rw [piEquivPiSubtypeProd_symm_apply_pos _ _ _ hP]
    have hLHS_inner : assembleCfg uB uP uN (reflectPartnerLink e) =
        uN (partnerPosNegEquiv heven ep) := by
      unfold assembleCfg
      rw [piEquivPiSubtypeProd_symm_apply_neg _ _ _ hNB_ref]
      dsimp only
      rw [piEquivPiSubtypeProd_symm_apply_neg _ _ _ hN_ref]
      rfl
    have hEquiv_apply : negToPosMeasurableEquiv N heven uN ep =
        if e.2 = 0 then (uN (partnerPosNegEquiv heven ep))⁻¹
        else uN (partnerPosNegEquiv heven ep) := by
      unfold negToPosMeasurableEquiv
      have hpc : (MeasurableEquiv.piCongrLeft (fun _ : PosSub M L => SUN N)
          (partnerPosNegEquiv heven).symm) uN ep = uN (partnerPosNegEquiv heven ep) := by
        simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      change (if ep.1.1.2 = 0 then
          ((MeasurableEquiv.piCongrLeft (fun _ : PosSub M L => SUN N)
            (partnerPosNegEquiv heven).symm) uN ep)⁻¹
        else (MeasurableEquiv.piCongrLeft (fun _ : PosSub M L => SUN N)
          (partnerPosNegEquiv heven).symm) uN ep) = _
      rw [hpc]
    rw [hRHS, hEquiv_apply]
    unfold siteReflectConfig
    rw [hLHS_inner]

/-- **Exact 4D Non-Abelian Osterwalder–Schrader Site-Hyperplane Reflection Positivity**:
On any 4D periodic torus `L` with even temporal extent `L 0 = 2 * M` (`N : ℕ`, `β : ℝ`),
every continuous observable `F : GaugeConfig N L → ℂ` supported on the closed positive half-torus
`IsClosedPosHalfLink M` satisfies
`(wilsonExpectationC N L β (fun U => star (F (siteReflectConfig U)) * F U)).im = 0`
and
`0 ≤ (wilsonExpectationC N L β (fun U => star (F (siteReflectConfig U)) * F U)).re`. -/
theorem wilsonExpectationC_siteReflect_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    {F : GaugeConfig N L → ℂ} (hF_cont : Continuous F)
    (hF_supp : ∀ U V : GaugeConfig N L,
      (∀ e : Link4D L, IsClosedPosHalfLink M e → U e = V e) → F U = F V) :
    (wilsonExpectationC N L β (fun U => star (F (siteReflectConfig U)) * F U)).im = 0 ∧
      0 ≤ (wilsonExpectationC N L β (fun U => star (F (siteReflectConfig U)) * F U)).re := by
  let μB : Measure (BoundarySub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let μNB : Measure (NonBoundarySub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let μP : Measure (PosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let μN : Measure (NegSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => SUN N) (IsBoundaryLink M)
  let e2 := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : NonBoundarySub M L => SUN N) (IsPosNonBoundary M)
  have hmp1 : MeasurePreserving e1 (configHaar N L) (μB.prod μNB) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => sunHaar N) (IsBoundaryLink M)
  have hmp2 : MeasurePreserving e2 μNB (μP.prod μN) :=
    measurePreserving_piEquivPiSubtypeProd
      (fun _ : NonBoundarySub M L => sunHaar N) (IsPosNonBoundary M)
  let wB : (BoundarySub M L → SUN N) → ℝ := fun uB =>
    Real.exp (-actionBoundary M β (halfCfg uB (fun _ => 1)))
  let wHalf : (BoundarySub M L → SUN N) → (PosSub M L → SUN N) → ℂ := fun uB uP =>
    (Real.exp (-actionPosHalf M β (halfCfg uB uP)) : ℂ) * F (halfCfg uB uP)
  let G : GaugeConfig N L → ℂ := fun U =>
    (boltzmannWeight β U : ℂ) * (star (F (siteReflectConfig U)) * F U)
  have hG_cont : Continuous G :=
    (Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul
      ((continuous_star.comp (hF_cont.comp continuous_siteReflectConfig)).mul hF_cont)
  have hG_assemble : ∀ (uB : BoundarySub M L → SUN N)
      (uP : PosSub M L → SUN N) (uN : NegSub M L → SUN N),
      G (assembleCfg uB uP uN) =
        (wB uB : ℂ) *
          (wHalf uB uP * star (wHalf uB (negToPosMeasurableEquiv N heven uN))) := by
    intro uB uP uN
    dsimp only [G, wB, wHalf]
    have hact := wilsonAction_siteReflect_decomposition heven β (assembleCfg uB uP uN)
    have hB_eq : actionBoundary M β (assembleCfg uB uP uN) =
        actionBoundary M β (halfCfg uB (fun _ => 1)) :=
      actionBoundary_congr M β (fun _ he => assembleCfg_eq_halfCfg_on_boundary uB uP uN he)
    have hP_eq : actionPosHalf M β (assembleCfg uB uP uN) =
        actionPosHalf M β (halfCfg uB uP) :=
      actionPosHalf_congr heven β (fun _ hc => assembleCfg_eq_halfCfg_on_closedPos uB uP uN hc)
    have hN_eq : actionPosHalf M β (siteReflectConfig (assembleCfg uB uP uN)) =
        actionPosHalf M β (halfCfg uB (negToPosMeasurableEquiv N heven uN)) :=
      actionPosHalf_congr heven β
        (fun _ hc => siteReflect_assembleCfg_eq_halfCfg_on_closedPos heven uB uP uN hc)
    have hFP : F (assembleCfg uB uP uN) = F (halfCfg uB uP) :=
      hF_supp _ _ (fun _ hc => assembleCfg_eq_halfCfg_on_closedPos uB uP uN hc)
    have hFN : F (siteReflectConfig (assembleCfg uB uP uN)) =
        F (halfCfg uB (negToPosMeasurableEquiv N heven uN)) :=
      hF_supp _ _
        (fun _ hc => siteReflect_assembleCfg_eq_halfCfg_on_closedPos heven uB uP uN hc)
    unfold boltzmannWeight
    rw [hact, hB_eq, hP_eq, hN_eq, hFP, hFN]
    have hexp : Real.exp (-(actionBoundary M β (halfCfg uB (fun _ => 1)) +
        actionPosHalf M β (halfCfg uB uP) +
        actionPosHalf M β (halfCfg uB (negToPosMeasurableEquiv N heven uN)))) =
      Real.exp (-actionBoundary M β (halfCfg uB (fun _ => 1))) *
        Real.exp (-actionPosHalf M β (halfCfg uB uP)) *
        Real.exp (-actionPosHalf M β (halfCfg uB (negToPosMeasurableEquiv N heven uN))) := by
      rw [neg_add_rev, neg_add_rev, Real.exp_add, Real.exp_add]
      ring
    rw [hexp, star_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have he1_cont : Continuous (fun q : (BoundarySub M L → SUN N) × (NonBoundarySub M L → SUN N) =>
      e1.symm q) := by
    refine continuous_pi fun e => ?_
    by_cases hB : IsBoundaryLink M e
    · let eb : BoundarySub M L := ⟨e, hB⟩
      have hfn : (fun q : (BoundarySub M L → SUN N) × (NonBoundarySub M L → SUN N) => e1.symm q e) =
          fun q => q.1 eb :=
        funext fun q => piEquivPiSubtypeProd_symm_apply_pos (fun _ : Link4D L => SUN N) (IsBoundaryLink M) q hB
      rw [hfn]
      exact (continuous_apply eb).comp continuous_fst
    · let enb : NonBoundarySub M L := ⟨e, hB⟩
      have hfn : (fun q : (BoundarySub M L → SUN N) × (NonBoundarySub M L → SUN N) => e1.symm q e) =
          fun q => q.2 enb :=
        funext fun q => piEquivPiSubtypeProd_symm_apply_neg (fun _ : Link4D L => SUN N) (IsBoundaryLink M) q hB
      rw [hfn]
      exact (continuous_apply enb).comp continuous_snd
  have hint_prod : Integrable (fun q : (BoundarySub M L → SUN N) × (NonBoundarySub M L → SUN N) =>
      G (e1.symm q)) (μB.prod μNB) :=
    (hG_cont.comp he1_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hstep1 : (∫ U : GaugeConfig N L, G U ∂(configHaar N L)) =
      ∫ uB, (∫ uNB, G (e1.symm (uB, uNB)) ∂μNB) ∂μB := by
    rw [← hmp1.symm.integral_comp' G, integral_prod _ hint_prod]
  have hinner : ∀ uB : BoundarySub M L → SUN N,
      (∫ uNB, G (e1.symm (uB, uNB)) ∂μNB) =
        ((wB uB * ‖∫ uP, wHalf uB uP ∂μP‖ ^ 2 : ℝ) : ℂ) := by
    intro uB
    rw [← hmp2.symm.integral_comp' (fun uNB => G (e1.symm (uB, uNB)))]
    have hpt : ∀ r : (PosSub M L → SUN N) × (NegSub M L → SUN N),
        G (e1.symm (uB, e2.symm r)) =
          (wB uB : ℂ) *
            (wHalf uB r.1 * star (wHalf uB (negToPosMeasurableEquiv N heven r.2))) :=
      fun r => hG_assemble uB r.1 r.2
    simp_rw [hpt]
    rw [integral_const_mul]
    have hprod_mul := integral_prod_mul (μ := μP) (ν := μN)
      (fun uP : PosSub M L → SUN N => wHalf uB uP)
      (fun uN : NegSub M L → SUN N => star (wHalf uB (negToPosMeasurableEquiv N heven uN)))
    change (wB uB : ℂ) *
        (∫ z : (PosSub M L → SUN N) × (NegSub M L → SUN N),
          wHalf uB z.1 * star (wHalf uB (negToPosMeasurableEquiv N heven z.2)) ∂(μP.prod μN)) = _
    rw [hprod_mul]
    have hneg_int : (∫ uN, star (wHalf uB (negToPosMeasurableEquiv N heven uN)) ∂μN) =
        star (∫ uP, wHalf uB uP ∂μP) := by
      have hcomp := (measurePreserving_negToPos N heven).integral_comp'
        (fun uP => star (wHalf uB uP))
      rw [hcomp]
      simp only [Complex.star_def]
      exact integral_conj
    rw [hneg_int]
    simp only [Complex.star_def, Complex.mul_conj']
    push_cast
    rfl
  simp_rw [hinner] at hstep1
  rw [integral_complex_ofReal] at hstep1
  have hnum_nonneg : 0 ≤ ∫ uB, wB uB * ‖∫ uP, wHalf uB uP ∂μP‖ ^ 2 ∂μB := by
    refine integral_nonneg fun uB => ?_
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  unfold wilsonExpectationC
  change ((∫ U, G U ∂(configHaar N L)) / (partitionFunction N L β : ℂ)).im = 0 ∧
    0 ≤ ((∫ U, G U ∂(configHaar N L)) / (partitionFunction N L β : ℂ)).re
  rw [hstep1, ← Complex.ofReal_div, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_nonneg hnum_nonneg (le_of_lt hZ_pos)⟩

theorem wilsonExpectationC_add {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℂ} (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectationC N L β (fun U => f U + g U) =
      wilsonExpectationC N L β f + wilsonExpectationC N L β g := by
  unfold wilsonExpectationC
  have hfi : Integrable (fun U => (boltzmannWeight β U : ℂ) * f U) (configHaar N L) :=
    ((Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (fun U => (boltzmannWeight β U : ℂ) * g U) (configHaar N L) :=
    ((Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [mul_add]
  rw [integral_add hfi hgi, add_div]

theorem wilsonExpectationC_sub {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) {f g : GaugeConfig N L → ℂ} (hf : Continuous f) (hg : Continuous g) :
    wilsonExpectationC N L β (fun U => f U - g U) =
      wilsonExpectationC N L β f - wilsonExpectationC N L β g := by
  unfold wilsonExpectationC
  have hfi : Integrable (fun U => (boltzmannWeight β U : ℂ) * f U) (configHaar N L) :=
    ((Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (fun U => (boltzmannWeight β U : ℂ) * g U) (configHaar N L) :=
    ((Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul hg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [mul_sub]
  rw [integral_sub hfi hgi, sub_div]

theorem wilsonExpectationC_const_mul {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (c : ℂ) (f : GaugeConfig N L → ℂ) :
    wilsonExpectationC N L β (fun U => c * f U) = c * wilsonExpectationC N L β f := by
  unfold wilsonExpectationC
  have hcomm : ∀ U : GaugeConfig N L,
      (boltzmannWeight β U : ℂ) * (c * f U) = c * ((boltzmannWeight β U : ℂ) * f U) :=
    fun U => by ring
  simp_rw [hcomm]
  rw [integral_const_mul, mul_div_assoc]

theorem wilsonExpectationC_finsetSum {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {ι : Type*} (s : Finset ι) (β : ℝ) (f : ι → GaugeConfig N L → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    wilsonExpectationC N L β (fun U => ∑ i ∈ s, f i U) =
      ∑ i ∈ s, wilsonExpectationC N L β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold wilsonExpectationC
    simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [wilsonExpectationC_add β (hf a (Finset.mem_insert_self a t))
      (continuous_finsetSum t fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

theorem wilsonExpectationC_siteReflect_symm {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (F G : GaugeConfig N L → ℂ) :
    wilsonExpectationC N L β (fun U => star (G (siteReflectConfig U)) * F U) =
      star (wilsonExpectationC N L β (fun U => star (F (siteReflectConfig U)) * G U)) := by
  unfold wilsonExpectationC
  have hcomp := (measurePreserving_siteReflectConfig N L).integral_comp'
    (fun U : GaugeConfig N L =>
      (boltzmannWeight β U : ℂ) * (star (G (siteReflectConfig U)) * F U))
  rw [← hcomp]
  have hpt : ∀ U : GaugeConfig N L,
      (boltzmannWeight β (siteReflectMeasurableEquiv N L U) : ℂ) *
        (star (G (siteReflectConfig (siteReflectMeasurableEquiv N L U))) *
          F (siteReflectMeasurableEquiv N L U)) =
      star ((boltzmannWeight β U : ℂ) * (star (F (siteReflectConfig U)) * G U)) := by
    intro U
    have hbw : boltzmannWeight β (siteReflectConfig U) = boltzmannWeight β U := by
      unfold boltzmannWeight
      rw [wilsonAction_siteReflectConfig]
    change (boltzmannWeight β (siteReflectConfig U) : ℂ) *
        (star (G (siteReflectConfig (siteReflectConfig U))) * F (siteReflectConfig U)) = _
    rw [hbw, siteReflectConfig_involutive, star_mul, star_mul, star_star,
      Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [hpt]
  simp only [Complex.star_def]
  rw [integral_conj, map_div₀, Complex.conj_ofReal]

/-- **Osterwalder–Schrader Sesquilinear Cauchy–Schwarz Inequality** on 4D `SU(N)` tori with
`L 0 = 2 * M`. -/
theorem wilsonExpectationC_siteReflect_cauchy_schwarz {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (β : ℝ)
    {ι : Type*} [Fintype ι] (F G : ι → GaugeConfig N L → ℂ)
    (hF_cont : ∀ α, Continuous (F α)) (hG_cont : ∀ α, Continuous (G α))
    (hF_supp : ∀ α U V, (∀ e, IsClosedPosHalfLink M e → U e = V e) → F α U = F α V)
    (hG_supp : ∀ α U V, (∀ e, IsClosedPosHalfLink M e → U e = V e) → G α U = G α V) :
    ‖∑ α : ι, wilsonExpectationC N L β
        (fun U => star (F α (siteReflectConfig U)) * G α U)‖ ^ 2 ≤
      (∑ α : ι, (wilsonExpectationC N L β
        (fun U => star (F α (siteReflectConfig U)) * F α U)).re) *
      (∑ α : ι, (wilsonExpectationC N L β
        (fun U => star (G α (siteReflectConfig U)) * G α U)).re) := by
  let A : ℝ := ∑ α : ι, (wilsonExpectationC N L β
    (fun U => star (F α (siteReflectConfig U)) * F α U)).re
  let B : ℝ := ∑ α : ι, (wilsonExpectationC N L β
    (fun U => star (G α (siteReflectConfig U)) * G α U)).re
  let z : ℂ := ∑ α : ι, wilsonExpectationC N L β
    (fun U => star (F α (siteReflectConfig U)) * G α U)
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun α _ =>
    (wilsonExpectationC_siteReflect_pos heven β (hF_cont α) (hF_supp α)).2
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun α _ =>
    (wilsonExpectationC_siteReflect_pos heven β (hG_cont α) (hG_supp α)).2
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * ‖z‖ ^ 2 + t ^ 2 * ‖z‖ ^ 2 * B := by
    intro t
    let c : ℂ := (t : ℂ) * star z
    let H : ι → GaugeConfig N L → ℂ := fun α U => F α U - c * G α U
    have hH_nn : 0 ≤ ∑ α : ι, (wilsonExpectationC N L β
        (fun U => star (H α (siteReflectConfig U)) * H α U)).re := by
      refine Finset.sum_nonneg fun α _ => ?_
      refine (wilsonExpectationC_siteReflect_pos heven β
        ((hF_cont α).sub (continuous_const.mul (hG_cont α))) ?_).2
      intro U V hUV
      show F α U - c * G α U = F α V - c * G α V
      rw [hF_supp α U V hUV, hG_supp α U V hUV]
    have hexpand : ∀ α : ι,
        wilsonExpectationC N L β (fun U => star (H α (siteReflectConfig U)) * H α U) =
          wilsonExpectationC N L β (fun U => star (F α (siteReflectConfig U)) * F α U) -
          c * wilsonExpectationC N L β (fun U => star (F α (siteReflectConfig U)) * G α U) -
          star c * star (wilsonExpectationC N L β
            (fun U => star (F α (siteReflectConfig U)) * G α U)) +
          (star c * c) * wilsonExpectationC N L β
            (fun U => star (G α (siteReflectConfig U)) * G α U) := by
      intro α
      have hpt : (fun U => star (H α (siteReflectConfig U)) * H α U) =
          fun U =>
            ((star (F α (siteReflectConfig U)) * F α U -
                c * (star (F α (siteReflectConfig U)) * G α U)) -
              star c * (star (G α (siteReflectConfig U)) * F α U)) +
            (star c * c) * (star (G α (siteReflectConfig U)) * G α U) := by
        funext U
        dsimp only [H]
        rw [star_sub, star_mul]
        ring
      have hcFF : Continuous (fun U => star (F α (siteReflectConfig U)) * F α U) :=
        (continuous_star.comp ((hF_cont α).comp continuous_siteReflectConfig)).mul (hF_cont α)
      have hcFG : Continuous (fun U => star (F α (siteReflectConfig U)) * G α U) :=
        (continuous_star.comp ((hF_cont α).comp continuous_siteReflectConfig)).mul (hG_cont α)
      have hcGF : Continuous (fun U => star (G α (siteReflectConfig U)) * F α U) :=
        (continuous_star.comp ((hG_cont α).comp continuous_siteReflectConfig)).mul (hF_cont α)
      have hcGG : Continuous (fun U => star (G α (siteReflectConfig U)) * G α U) :=
        (continuous_star.comp ((hG_cont α).comp continuous_siteReflectConfig)).mul (hG_cont α)
      rw [hpt,
        wilsonExpectationC_add β
          (f := fun U => (star (F α (siteReflectConfig U)) * F α U -
            c * (star (F α (siteReflectConfig U)) * G α U)) -
            star c * (star (G α (siteReflectConfig U)) * F α U))
          (g := fun U => (star c * c) * (star (G α (siteReflectConfig U)) * G α U))
          ((hcFF.sub (continuous_const.mul hcFG)).sub (continuous_const.mul hcGF))
          (continuous_const.mul hcGG),
        wilsonExpectationC_sub β
          (f := fun U => star (F α (siteReflectConfig U)) * F α U -
            c * (star (F α (siteReflectConfig U)) * G α U))
          (g := fun U => star c * (star (G α (siteReflectConfig U)) * F α U))
          (hcFF.sub (continuous_const.mul hcFG))
          (continuous_const.mul hcGF),
        wilsonExpectationC_sub β
          (f := fun U => star (F α (siteReflectConfig U)) * F α U)
          (g := fun U => c * (star (F α (siteReflectConfig U)) * G α U))
          hcFF (continuous_const.mul hcFG),
        wilsonExpectationC_const_mul, wilsonExpectationC_const_mul,
        wilsonExpectationC_const_mul, wilsonExpectationC_siteReflect_symm β (F α) (G α)]
    have hsum_c : (∑ α : ι,
        wilsonExpectationC N L β (fun U => star (H α (siteReflectConfig U)) * H α U)).re =
        A - 2 * t * ‖z‖ ^ 2 + t ^ 2 * ‖z‖ ^ 2 * B := by
      have hre_sum : (∑ α : ι,
          (wilsonExpectationC N L β (fun U => star (H α (siteReflectConfig U)) * H α U)).re) =
          (∑ α : ι,
            wilsonExpectationC N L β (fun U => star (H α (siteReflectConfig U)) * H α U)).re := by
        change ∑ α : ι, Complex.reAddGroupHom _ = Complex.reAddGroupHom (∑ α : ι, _)
        exact (map_sum Complex.reAddGroupHom _ _).symm
      simp_rw [hexpand]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
      have hstar_sum : (∑ α : ι, star (wilsonExpectationC N L β
          (fun U => star (F α (siteReflectConfig U)) * G α U))) = star z := by
        dsimp only [z]
        exact (map_sum (starRingEnd ℂ) _ _).symm
      rw [hstar_sum, ← Finset.mul_sum]
      have hcz : c * z = ((t * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [c]
        rw [mul_assoc]
        simp only [Complex.star_def, Complex.conj_mul']
        push_cast
        ring
      have hscz : star c * star z = ((t * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        have h : star c * star z = star (c * z) :=
          (mul_comm (star c) (star z)).trans (star_mul c z).symm
        rw [h, hcz, Complex.star_def, Complex.conj_ofReal]
      have hcc : star c * c = ((t ^ 2 * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.star_def, Complex.conj_mul']
        have hn : ‖c‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 := by
          dsimp only [c]
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, mul_pow, sq_abs]
        exact_mod_cast hn
      change ((∑ α : ι, wilsonExpectationC N L β
          (fun U => star (F α (siteReflectConfig U)) * F α U)) - c * z - star c * star z +
        (star c * c) * (∑ α : ι, wilsonExpectationC N L β
          (fun U => star (G α (siteReflectConfig U)) * G α U))).re = _
      rw [hcz, hscz, hcc]
      have hreA : (∑ α : ι, wilsonExpectationC N L β
          (fun U => star (F α (siteReflectConfig U)) * F α U)).re = A := by
        dsimp only [A]
        change Complex.reAddGroupHom (∑ α : ι, _) = ∑ α : ι, Complex.reAddGroupHom _
        exact map_sum Complex.reAddGroupHom _ _
      have hreB : (∑ α : ι, wilsonExpectationC N L β
          (fun U => star (G α (siteReflectConfig U)) * G α U)).re = B := by
        dsimp only [B]
        change Complex.reAddGroupHom (∑ α : ι, _) = ∑ α : ι, Complex.reAddGroupHom _
        exact map_sum Complex.reAddGroupHom _ _
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero, hreA, hreB]
      ring
    have hre_map : (∑ α : ι,
        (wilsonExpectationC N L β (fun U => star (H α (siteReflectConfig U)) * H α U)).re) =
        (∑ α : ι,
          wilsonExpectationC N L β (fun U => star (H α (siteReflectConfig U)) * H α U)).re := by
      change ∑ α : ι, Complex.reAddGroupHom _ = Complex.reAddGroupHom (∑ α : ι, _)
      exact (map_sum Complex.reAddGroupHom _ _).symm
    linarith [hH_nn, hsum_c, hre_map]
  change ‖z‖ ^ 2 ≤ A * B
  by_cases hz : ‖z‖ = 0
  · rw [hz, sq, mul_zero]
    exact mul_nonneg hA_nn hB_nn
  · have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero hz
    by_cases hB0 : B = 0
    · exfalso
      have hq := hquad ((A + 1) / (2 * ‖z‖ ^ 2))
      rw [hB0, mul_zero, add_zero] at hq
      have hcancel : 2 * ((A + 1) / (2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2 = A + 1 := by
        field_simp [ne_of_gt hz_pos]
      linarith
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hq := hquad (1 / B)
      have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt hB_pos)
      rw [mul_zero] at hmul
      have hsimp : B * (A - 2 * (1 / B) * ‖z‖ ^ 2 + (1 / B) ^ 2 * ‖z‖ ^ 2 * B) =
          A * B - ‖z‖ ^ 2 := by
        field_simp [ne_of_gt hB_pos]
        ring
      linarith


end TruthMines.YangMills4DPlaquetteCorrelationLength
