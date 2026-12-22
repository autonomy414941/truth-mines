module

public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeShift

/-!
# Geometry of finite link-hyperplane reflection

The original mid-plane reflection, positive/negative half partitions, and
product-Haar configuration and gauge-change maps used by the Wilson
Osterwalder–Seiler link-reflection positivity proof.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix Topology

/-! ## Section 1: 4D Mid-Plane (Link-Hyperplane) Euclidean Time Reflection `linkReflectConfig` -/

/-- Mid-plane Euclidean time reflection `x ↦ (1 - x_0, x_1, x_2, x_3)` across `x_0 = 1/2`. -/
def linkReflectSite {L : Fin 4 → ℕ} (x : Site4D L) : Site4D L :=
  timeShiftSite 1 (siteReflect x)

theorem linkReflectSite_involutive {L : Fin 4 → ℕ} (x : Site4D L) :
    linkReflectSite (linkReflectSite x) = x := by
  ext μ
  by_cases hμ : μ = 0
  · subst hμ
    simp only [linkReflectSite, timeShiftSite, siteReflect, Function.update_self]
    ring
  · simp [linkReflectSite, timeShiftSite, siteReflect, Function.update_of_ne hμ]

/-- Partner link of `e : Link4D L` under mid-plane Euclidean time reflection across `x_0 = 1/2`:
temporal links `(x, 0)` pair with `(siteReflect x, 0)` (reversed), and spatial links `(x, μ)` pair
with `(linkReflectSite x, μ)`. -/
def linkReflectPartner {L : Fin 4 → ℕ} (e : Link4D L) : Link4D L :=
  if e.2 = 0 then (siteReflect e.1, 0) else (linkReflectSite e.1, e.2)

theorem linkReflectPartner_snd {L : Fin 4 → ℕ} (e : Link4D L) :
    (linkReflectPartner e).2 = e.2 := by
  unfold linkReflectPartner
  split_ifs with h <;> simp [h]

theorem linkReflectPartner_involutive {L : Fin 4 → ℕ} (e : Link4D L) :
    linkReflectPartner (linkReflectPartner e) = e := by
  rcases e with ⟨x, μ⟩
  by_cases hμ : μ = 0
  · subst hμ
    simp [linkReflectPartner, siteReflect_involutive]
  · simp [linkReflectPartner, hμ, linkReflectSite_involutive]

/-- Osterwalder–Seiler link-hyperplane (mid-plane) reflection across `x_0 = 1/2` and `x_0 = M + 1/2`
on 4D `SU(N)` gauge configurations, defined as `siteReflectConfig (timeShiftConfig 1 U)`. -/
noncomputable def linkReflectConfig {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) :
    GaugeConfig N L :=
  siteReflectConfig (timeShiftConfig 1 U)

theorem linkReflectConfig_apply {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) (e : Link4D L) :
    linkReflectConfig U e =
      if e.2 = 0 then (U (linkReflectPartner e))⁻¹ else U (linkReflectPartner e) := by
  rcases e with ⟨x, μ⟩
  by_cases hμ : μ = 0
  · subst hμ
    unfold linkReflectConfig siteReflectConfig reflectPartnerLink linkReflectPartner
    simp only [↓reduceIte, timeShiftConfig_apply]
    have hx : timeShiftSite 1 (siteReflectShift x) = siteReflect x := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp only [timeShiftSite, siteReflectShift, siteReflect, Function.update_self]
        ring
      · simp [timeShiftSite, siteReflectShift, siteReflect, Function.update_of_ne hν]
    rw [hx]
  · unfold linkReflectConfig siteReflectConfig reflectPartnerLink linkReflectPartner
    simp only [hμ, ↓reduceIte, timeShiftConfig_apply, linkReflectSite]

theorem continuous_linkReflectConfig {N : ℕ} {L : Fin 4 → ℕ} :
    Continuous (linkReflectConfig (N := N) (L := L)) :=
  continuous_siteReflectConfig.comp (continuous_timeShiftConfig 1)

theorem timeShiftConfig_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    timeShiftConfig τ (gaugeTransform g U) =
      gaugeTransform (fun x => g (timeShiftSite τ x)) (timeShiftConfig τ U) := by
  funext ⟨x, μ⟩
  rw [timeShiftConfig_apply]
  unfold gaugeTransform
  dsimp only
  rw [timeShiftConfig_apply, timeShiftSite_shiftSite]

theorem siteReflectConfig_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    siteReflectConfig (gaugeTransform g U) =
      gaugeTransform (fun x => g (siteReflect x)) (siteReflectConfig U) := by
  funext ⟨x, μ⟩
  by_cases hμ : μ = 0
  · subst hμ
    unfold siteReflectConfig reflectPartnerLink gaugeTransform
    simp only [↓reduceIte]
    have h1 : shiftSite (siteReflectShift x) 0 = siteReflect x := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp only [shiftSite, siteReflectShift, siteReflect, Function.update_self]
        ring
      · simp [shiftSite, siteReflectShift, siteReflect, Function.update_of_ne hν]
    have h2 : siteReflect (shiftSite x 0) = siteReflectShift x := by
      ext ν
      by_cases hν : ν = 0
      · subst hν
        simp only [shiftSite, siteReflectShift, siteReflect, Function.update_self]
        ring
      · simp [shiftSite, siteReflectShift, siteReflect, Function.update_of_ne hν]
    rw [h1, h2]
    group
  · unfold siteReflectConfig reflectPartnerLink gaugeTransform
    simp only [hμ, ↓reduceIte]
    have hs : shiftSite (siteReflect x) μ = siteReflect (shiftSite x μ) := by
      ext ν
      by_cases hν0 : ν = 0
      · subst hν0
        simp [shiftSite, siteReflect, Function.update_of_ne (Ne.symm hμ)]
      · by_cases hνμ : ν = μ
        · subst hνμ
          simp [shiftSite, siteReflect, Function.update_of_ne hμ]
        · simp [shiftSite, siteReflect, Function.update_of_ne hν0, Function.update_of_ne hνμ]
    rw [hs]

/-- Exact gauge covariance of mid-plane link reflection `linkReflectConfig`. -/
theorem linkReflectConfig_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (U : GaugeConfig N L) :
    linkReflectConfig (gaugeTransform g U) =
      gaugeTransform (fun x => g (linkReflectSite x)) (linkReflectConfig U) := by
  unfold linkReflectConfig linkReflectSite
  rw [timeShiftConfig_gaugeTransform, siteReflectConfig_gaugeTransform]

/-! ## Section 2: Link-Hyperplane Half-Torus Partition & Exact 4D `SU(N)` Reflection Positivity -/

/-- Temporal links crossing the mid-planes `x_0 = 1/2` (`x_0 = 0`) and `x_0 = M + 1/2` (`x_0 = M`). -/
def IsCrossingLink (M : ℕ) {L : Fin 4 → ℕ} (e : Link4D L) : Prop :=
  e.2 = 0 ∧ ((e.1 0).val = 0 ∨ (e.1 0).val = M)

instance instDecidablePredIsCrossingLink (M : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsCrossingLink M (L := L)) := by
  intro e; unfold IsCrossingLink; infer_instance

/-- Strictly positive link-reflection half-torus `S_+`: interior temporal links with `1 ≤ x_0 < M`
and spatial links on the `M` slices `1 ≤ x_0 ≤ M`. -/
def IsLinkPosHalf (M : ℕ) {L : Fin 4 → ℕ} (e : Link4D L) : Prop :=
  if e.2 = 0 then 1 ≤ (e.1 0).val ∧ (e.1 0).val < M
  else 1 ≤ (e.1 0).val ∧ (e.1 0).val ≤ M

instance instDecidablePredIsLinkPosHalf (M : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsLinkPosHalf M (L := L)) := by
  intro e; unfold IsLinkPosHalf; infer_instance

theorem not_isCrossingLink_of_isLinkPosHalf {M : ℕ} {L : Fin 4 → ℕ}
    {e : Link4D L} (hp : IsLinkPosHalf M e) : ¬IsCrossingLink M e := by
  rintro ⟨hμ, ht⟩
  unfold IsLinkPosHalf at hp
  simp only [hμ, ↓reduceIte] at hp
  omega

abbrev CrossingSub (M : ℕ) (L : Fin 4 → ℕ) :=
  { e : Link4D L // IsCrossingLink M e }

abbrev NonCrossingSub (M : ℕ) (L : Fin 4 → ℕ) :=
  { e : Link4D L // ¬IsCrossingLink M e }

def IsPosNonCrossing (M : ℕ) {L : Fin 4 → ℕ} (e : NonCrossingSub M L) : Prop :=
  IsLinkPosHalf M e.1

instance instDecidablePredIsPosNonCrossing (M : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsPosNonCrossing M (L := L)) := by
  intro e; unfold IsPosNonCrossing; infer_instance

abbrev LinkPosSub (M : ℕ) (L : Fin 4 → ℕ) :=
  { e : NonCrossingSub M L // IsPosNonCrossing M e }

abbrev LinkNegSub (M : ℕ) (L : Fin 4 → ℕ) :=
  { e : NonCrossingSub M L // ¬IsPosNonCrossing M e }

theorem linkReflectSite_time_val {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (hL0 : 2 ≤ L 0) (x : Site4D L) :
    (linkReflectSite x 0).val =
      if (x 0).val = 0 then 1
      else if (x 0).val = 1 then 0
      else L 0 + 1 - (x 0).val := by
  have hlt : (x 0).val < L 0 := ZMod.val_lt (x 0)
  have hx_eq : ((x 0).val : ZMod (L 0)) = x 0 := ZMod.natCast_zmod_val (x 0)
  have h1val : (1 : ZMod (L 0)).val = 1 := by
    have h1cast : ((1 : ℕ) : ZMod (L 0)) = 1 := Nat.cast_one
    rw [← h1cast, ZMod.val_natCast_of_lt (by omega)]
  have hl0 : linkReflectSite x 0 = 1 - x 0 := by
    simp only [linkReflectSite, timeShiftSite, siteReflect, Function.update_self]
    ring
  rw [hl0]
  by_cases h0 : (x 0).val = 0
  · conv_rhs => simp only [h0, ↓reduceIte]
    have hx0 : x 0 = 0 := by rw [← hx_eq, h0, Nat.cast_zero]
    rw [hx0, sub_zero, h1val]
  · by_cases h1 : (x 0).val = 1
    · conv_rhs => simp only [h0, h1, ↓reduceIte]
      have hx1 : x 0 = 1 := by rw [← hx_eq, h1, Nat.cast_one]
      rw [hx1, sub_self, ZMod.val_zero]
      norm_num
    · conv_rhs => simp only [h0, h1, ↓reduceIte]
      have hsum : (((L 0 + 1 - (x 0).val : ℕ) : ZMod (L 0))) + x 0 = 1 := by
        rw [← hx_eq]
        have hnat : (((L 0 + 1 - (x 0).val + (x 0).val : ℕ) : ZMod (L 0))) =
            ((L 0 + 1 : ℕ) : ZMod (L 0)) := congrArg Nat.cast (by omega)
        simpa [Nat.cast_add, ZMod.natCast_self] using hnat
      have heq : (((L 0 + 1 - (x 0).val : ℕ) : ZMod (L 0))) = 1 - x 0 :=
        eq_sub_of_add_eq hsum
      rw [← heq, ZMod.val_natCast_of_lt (by omega)]

private theorem linkReflectPartner_eq_self_of_isCrossingLink
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {e : Link4D L} (he : IsCrossingLink M e) :
    linkReflectPartner e = e := by
  rcases e with ⟨x, μ⟩
  rcases he with ⟨hμ, ht⟩
  subst hμ
  unfold linkReflectPartner
  simp only [↓reduceIte, Prod.mk.injEq, and_true]
  ext τ
  by_cases hτ : τ = 0
  · subst hτ
    simp only [siteReflect, Function.update_self]
    exact zmod_neg_eq_self_of_val_zero_or_half heven ht
  · simp [siteReflect, Function.update_of_ne hτ]

theorem not_isCrossingLink_linkReflectPartner
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {e : Link4D L} (hNC : ¬IsCrossingLink M e) :
    ¬IsCrossingLink M (linkReflectPartner e) := by
  intro hC
  have hfix := linkReflectPartner_eq_self_of_isCrossingLink heven hC
  rw [linkReflectPartner_involutive] at hfix
  rw [← hfix] at hC
  exact hNC hC

theorem isPosNonCrossing_reflect_iff
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (e : NonCrossingSub M L) :
    IsPosNonCrossing M ⟨linkReflectPartner e.1,
      not_isCrossingLink_linkReflectPartner heven e.2⟩ ↔
      ¬IsPosNonCrossing M e := by
  rcases e with ⟨⟨x, μ⟩, hNC⟩
  unfold IsPosNonCrossing IsLinkPosHalf
  have hltL : (x 0).val < L 0 := ZMod.val_lt (x 0)
  by_cases hμ : μ = 0
  · subst hμ
    have hnot0M : ¬((x 0).val = 0 ∨ (x 0).val = M) := fun h => hNC ⟨rfl, h⟩
    simp only [linkReflectPartner, ↓reduceIte, siteReflect, Function.update_self]
    rw [zmod_val_neg_of_pos (by omega)]
    omega
  · simp only [linkReflectPartner, hμ, ↓reduceIte, linkReflectSite_time_val (by omega : 2 ≤ L 0)]
    split_ifs with h0 h1 <;> omega

def linkPartnerPosNegEquiv {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) :
    LinkPosSub M L ≃ LinkNegSub M L where
  toFun ep :=
    ⟨⟨linkReflectPartner ep.1.1, not_isCrossingLink_linkReflectPartner heven ep.1.2⟩,
      fun h => absurd ep.2 ((isPosNonCrossing_reflect_iff heven hM2 ep.1).mp h)⟩
  invFun en :=
    ⟨⟨linkReflectPartner en.1.1, not_isCrossingLink_linkReflectPartner heven en.1.2⟩,
      (isPosNonCrossing_reflect_iff heven hM2 en.1).mpr en.2⟩
  left_inv ep := by
    ext1; ext1
    exact linkReflectPartner_involutive ep.1.1
  right_inv en := by
    ext1; ext1
    exact linkReflectPartner_involutive en.1.1

noncomputable def posToNegLinkMeasurableEquiv (N : ℕ)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) :
    (LinkPosSub M L → SUN N) ≃ᵐ (LinkNegSub M L → SUN N) :=
  (MeasurableEquiv.piCongrLeft (fun _ : LinkNegSub M L => SUN N)
    (linkPartnerPosNegEquiv heven hM2)).trans
    { toFun := fun uN en => if en.1.1.2 = 0 then (uN en)⁻¹ else uN en
      invFun := fun uN en => if en.1.1.2 = 0 then (uN en)⁻¹ else uN en
      left_inv := fun uN => by
        funext en
        by_cases h : en.1.1.2 = 0 <;> simp [h]
      right_inv := fun uN => by
        funext en
        by_cases h : en.1.1.2 = 0 <;> simp [h]
      measurable_toFun := by
        refine (continuous_pi fun en => ?_).measurable
        dsimp only [Equiv.coe_fn_mk]
        by_cases h : en.1.1.2 = 0
        · simp only [h, ↓reduceIte]
          exact (continuous_apply (A := fun _ : LinkNegSub M L => SUN N) en).inv
        · simp only [h, ↓reduceIte]
          exact continuous_apply (A := fun _ : LinkNegSub M L => SUN N) en
      measurable_invFun := by
        refine (continuous_pi fun en => ?_).measurable
        dsimp only [Equiv.coe_fn_symm_mk]
        by_cases h : en.1.1.2 = 0
        · simp only [h, ↓reduceIte]
          exact (continuous_apply (A := fun _ : LinkNegSub M L => SUN N) en).inv
        · simp only [h, ↓reduceIte]
          exact continuous_apply (A := fun _ : LinkNegSub M L => SUN N) en }

theorem posToNegLinkMeasurableEquiv_apply {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (vP : LinkPosSub M L → SUN N) (en : LinkNegSub M L) :
    posToNegLinkMeasurableEquiv N heven hM2 vP en =
      if en.1.1.2 = 0 then (vP ((linkPartnerPosNegEquiv heven hM2).symm en))⁻¹
      else vP ((linkPartnerPosNegEquiv heven hM2).symm en) := by
  unfold posToNegLinkMeasurableEquiv
  have hpc : (MeasurableEquiv.piCongrLeft (fun _ : LinkNegSub M L => SUN N)
      (linkPartnerPosNegEquiv heven hM2)) vP en =
      vP ((linkPartnerPosNegEquiv heven hM2).symm en) := by
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  change (if en.1.1.2 = 0 then
      ((MeasurableEquiv.piCongrLeft (fun _ : LinkNegSub M L => SUN N)
        (linkPartnerPosNegEquiv heven hM2)) vP en)⁻¹
    else (MeasurableEquiv.piCongrLeft (fun _ : LinkNegSub M L => SUN N)
      (linkPartnerPosNegEquiv heven hM2)) vP en) = _
  rw [hpc]

theorem measurePreserving_posToNegLink (N : ℕ)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) :
    MeasurePreserving (posToNegLinkMeasurableEquiv N heven hM2)
      (Measure.pi fun _ : LinkPosSub M L => sunHaar N)
      (Measure.pi fun _ : LinkNegSub M L => sunHaar N) := by
  unfold posToNegLinkMeasurableEquiv
  refine MeasurePreserving.trans
    (measurePreserving_piCongrLeft (fun _ : LinkNegSub M L => sunHaar N)
      (linkPartnerPosNegEquiv heven hM2)) ?_
  change MeasurePreserving
    (fun (uN : LinkNegSub M L → SUN N) (en : LinkNegSub M L) =>
      if en.1.1.2 = 0 then (uN en)⁻¹ else uN en)
    (Measure.pi fun _ : LinkNegSub M L => sunHaar N)
    (Measure.pi fun _ : LinkNegSub M L => sunHaar N)
  refine measurePreserving_pi
    (μ := fun _ : LinkNegSub M L => sunHaar N)
    (ν := fun _ : LinkNegSub M L => sunHaar N)
    (f := fun (en : LinkNegSub M L) (g : SUN N) => if en.1.1.2 = 0 then g⁻¹ else g) fun en => ?_
  by_cases h : en.1.1.2 = 0
  · simp only [h, ↓reduceIte]; exact Measure.measurePreserving_inv (sunHaar N)
  · simp only [h, ↓reduceIte]; exact MeasurePreserving.id (sunHaar N)

noncomputable def assembleLinkCfg {N : ℕ} {L : Fin 4 → ℕ} {M : ℕ}
    (uC : CrossingSub M L → SUN N)
    (uP : LinkPosSub M L → SUN N)
    (uN : LinkNegSub M L → SUN N) : GaugeConfig N L :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => SUN N) (IsCrossingLink M)).symm
    (uC, (MeasurableEquiv.piEquivPiSubtypeProd
      (fun _ : NonCrossingSub M L => SUN N) (IsPosNonCrossing M)).symm (uP, uN))

private theorem assembleLinkCfg_crossing {N : ℕ} {L : Fin 4 → ℕ} {M : ℕ}
    (uC : CrossingSub M L → SUN N) (uP : LinkPosSub M L → SUN N) (uN : LinkNegSub M L → SUN N)
    {e : Link4D L} (he : IsCrossingLink M e) :
    assembleLinkCfg uC uP uN e = uC ⟨e, he⟩ := by
  unfold assembleLinkCfg
  exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos (fun _ : Link4D L => SUN N) _ _ he

private theorem assembleLinkCfg_pos {N : ℕ} {L : Fin 4 → ℕ} {M : ℕ}
    (uC : CrossingSub M L → SUN N) (uP : LinkPosSub M L → SUN N) (uN : LinkNegSub M L → SUN N)
    {e : Link4D L} (hp : IsLinkPosHalf M e) :
    assembleLinkCfg uC uP uN e = uP ⟨⟨e, not_isCrossingLink_of_isLinkPosHalf hp⟩, hp⟩ := by
  have hNC : ¬IsCrossingLink M e := not_isCrossingLink_of_isLinkPosHalf hp
  unfold assembleLinkCfg
  rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg (fun _ : Link4D L => SUN N) _ _ hNC]
  dsimp only
  exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_pos (fun _ : NonCrossingSub M L => SUN N) _ _ hp

theorem assembleLinkCfg_neg {N : ℕ} {L : Fin 4 → ℕ} {M : ℕ}
    (uC : CrossingSub M L → SUN N) (uP : LinkPosSub M L → SUN N) (uN : LinkNegSub M L → SUN N)
    {e : Link4D L} (hNC : ¬IsCrossingLink M e) (hn : ¬IsLinkPosHalf M e) :
    assembleLinkCfg uC uP uN e = uN ⟨⟨e, hNC⟩, hn⟩ := by
  unfold assembleLinkCfg
  rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg (fun _ : Link4D L => SUN N) _ _ hNC]
  dsimp only
  exact MeasurableEquiv.piEquivPiSubtypeProd_symm_apply_neg (fun _ : NonCrossingSub M L => SUN N) _ _ hn

noncomputable def pairLinkCfg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (uP vP : LinkPosSub M L → SUN N) : GaugeConfig N L :=
  assembleLinkCfg (fun _ => 1) uP (posToNegLinkMeasurableEquiv N heven hM2 vP)

theorem pairLinkCfg_crossing {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (uP vP : LinkPosSub M L → SUN N) {e : Link4D L} (he : IsCrossingLink M e) :
    pairLinkCfg heven hM2 uP vP e = 1 :=
  assembleLinkCfg_crossing _ _ _ he

theorem pairLinkCfg_pos {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (uP vP : LinkPosSub M L → SUN N) {e : Link4D L} (hp : IsLinkPosHalf M e) :
    pairLinkCfg heven hM2 uP vP e = uP ⟨⟨e, not_isCrossingLink_of_isLinkPosHalf hp⟩, hp⟩ :=
  assembleLinkCfg_pos _ _ _ hp

theorem continuous_pairLinkCfg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) :
    Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
      pairLinkCfg heven hM2 q.1 q.2) := by
  refine continuous_pi fun e => ?_
  by_cases hC : IsCrossingLink M e
  · have hpt : (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        pairLinkCfg heven hM2 q.1 q.2 e) = fun _ => 1 := by
      funext q
      exact pairLinkCfg_crossing heven hM2 q.1 q.2 hC
    rw [hpt]; exact continuous_const
  · by_cases hP : IsLinkPosHalf M e
    · have hpt : (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          pairLinkCfg heven hM2 q.1 q.2 e) =
          fun q => q.1 ⟨⟨e, hC⟩, hP⟩ := by
        funext q
        exact pairLinkCfg_pos heven hM2 q.1 q.2 hP
      rw [hpt]
      exact (continuous_apply _).comp continuous_fst
    · let en : LinkNegSub M L := ⟨⟨e, hC⟩, hP⟩
      let ep : LinkPosSub M L := (linkPartnerPosNegEquiv heven hM2).symm en
      have hpt : (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          pairLinkCfg heven hM2 q.1 q.2 e) =
          fun q => if e.2 = 0 then (q.2 ep)⁻¹ else q.2 ep := by
        funext q
        unfold pairLinkCfg
        rw [assembleLinkCfg_neg _ _ _ hC hP, posToNegLinkMeasurableEquiv_apply]
      rw [hpt]
      by_cases h0 : e.2 = 0
      · simp only [h0, ↓reduceIte]
        exact ((continuous_apply ep).comp continuous_snd).inv
      · simp only [h0, ↓reduceIte]
        exact (continuous_apply ep).comp continuous_snd

theorem linkReflectConfig_pairLinkCfg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (uP vP : LinkPosSub M L → SUN N) :
    linkReflectConfig (pairLinkCfg heven hM2 uP vP) = pairLinkCfg heven hM2 vP uP := by
  funext e
  rw [linkReflectConfig_apply]
  by_cases hC : IsCrossingLink M e
  · have hfix := linkReflectPartner_eq_self_of_isCrossingLink heven hC
    rw [hfix, pairLinkCfg_crossing heven hM2 uP vP hC,
      pairLinkCfg_crossing heven hM2 vP uP hC]
    rcases hC with ⟨h0, _⟩
    simp [h0]
  · have hNC_ref := not_isCrossingLink_linkReflectPartner heven hC
    by_cases hP : IsLinkPosHalf M e
    · let ep : LinkPosSub M L := ⟨⟨e, hC⟩, hP⟩
      have hN_ref : ¬IsLinkPosHalf M (linkReflectPartner e) :=
        fun h => absurd hP ((isPosNonCrossing_reflect_iff heven hM2 ⟨e, hC⟩).mp h)
      let en_ref : LinkNegSub M L := ⟨⟨linkReflectPartner e, hNC_ref⟩, hN_ref⟩
      have hRHS : pairLinkCfg heven hM2 vP uP e = vP ep :=
        pairLinkCfg_pos heven hM2 vP uP hP
      have hsymm : (linkPartnerPosNegEquiv heven hM2).symm en_ref = ep := by
        apply (linkPartnerPosNegEquiv heven hM2).injective
        rw [Equiv.apply_symm_apply]
        rfl
      have hLHS_inner : pairLinkCfg heven hM2 uP vP (linkReflectPartner e) =
          if e.2 = 0 then (vP ep)⁻¹ else vP ep := by
        unfold pairLinkCfg
        rw [assembleLinkCfg_neg _ _ _ hNC_ref hN_ref, posToNegLinkMeasurableEquiv_apply, hsymm]
        have hsnd : en_ref.1.1.2 = e.2 := linkReflectPartner_snd e
        rw [hsnd]
      rw [hRHS, hLHS_inner]
      by_cases h0 : e.2 = 0 <;> simp [h0]
    · let en : LinkNegSub M L := ⟨⟨e, hC⟩, hP⟩
      have hP_ref : IsLinkPosHalf M (linkReflectPartner e) :=
        (isPosNonCrossing_reflect_iff heven hM2 ⟨e, hC⟩).mpr hP
      let ep_ref : LinkPosSub M L := ⟨⟨linkReflectPartner e, hNC_ref⟩, hP_ref⟩
      have hLHS_inner : pairLinkCfg heven hM2 uP vP (linkReflectPartner e) = uP ep_ref :=
        pairLinkCfg_pos heven hM2 uP vP hP_ref
      have hsymm : (linkPartnerPosNegEquiv heven hM2).symm en = ep_ref := by
        ext1; ext1; rfl
      have hRHS : pairLinkCfg heven hM2 vP uP e =
          if e.2 = 0 then (uP ep_ref)⁻¹ else uP ep_ref := by
        unfold pairLinkCfg
        rw [assembleLinkCfg_neg _ _ _ hC hP, posToNegLinkMeasurableEquiv_apply, hsymm]
      rw [hLHS_inner, hRHS]

/-- Conditional gauge transformation setting both crossing temporal link slabs `x_0 = 0` and
`x_0 = M` (`2 ≤ M`, `L 0 = 2 * M`) simultaneously to the identity `1 ∈ SU(N)`. -/
noncomputable def crossingGauge {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (uC : CrossingSub M L → SUN N) (x : Site4D L) : SUN N :=
  if (x 0).val = 1 then
    uC ⟨(Function.update x 0 0, 0), ⟨rfl, Or.inl (by simp)⟩⟩
  else if (x 0).val = M + 1 then
    uC ⟨(Function.update x 0 (M : ZMod (L 0)), 0),
      ⟨rfl, Or.inr (by simp [ZMod.val_natCast_of_lt (by omega : M < L 0)])⟩⟩
  else 1

theorem gaugeTransform_crossingGauge_eq {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (uC : CrossingSub M L → SUN N)
    (uP : LinkPosSub M L → SUN N)
    (uN : LinkNegSub M L → SUN N) :
    gaugeTransform (crossingGauge heven hM2 uC) (assembleLinkCfg uC uP uN) =
      assembleLinkCfg (fun _ => 1)
        (fun ep => crossingGauge heven hM2 uC ep.1.1.1 * uP ep *
          (crossingGauge heven hM2 uC (shiftSite ep.1.1.1 ep.1.1.2))⁻¹)
        (fun en => crossingGauge heven hM2 uC en.1.1.1 * uN en *
          (crossingGauge heven hM2 uC (shiftSite en.1.1.1 en.1.1.2))⁻¹) := by
  let g := crossingGauge heven hM2 uC
  funext e
  by_cases hC : IsCrossingLink M e
  · rw [assembleLinkCfg_crossing _ _ _ hC]
    rcases e with ⟨y, μ⟩
    rcases hC with ⟨hμ, ht⟩
    dsimp only at hμ ht
    subst hμ
    have hc_y : IsCrossingLink M (y, 0) := ⟨rfl, ht⟩
    change g y * assembleLinkCfg uC uP uN (y, 0) * (g (shiftSite y 0))⁻¹ = 1
    rw [assembleLinkCfg_crossing uC uP uN hc_y]
    rcases ht with h0 | hM
    · have hy0 : y 0 = 0 := by
        rw [← ZMod.natCast_zmod_val (y 0), h0, Nat.cast_zero]
      have hgy : g y = 1 := by
        dsimp only [g, crossingGauge]
        have hne1 : (y 0).val ≠ 1 := by omega
        have hneM1 : (y 0).val ≠ M + 1 := by omega
        simp [hne1, hneM1]
      have hsy_val : ((shiftSite y 0) 0).val = 1 := by
        have hcast : (shiftSite y 0) 0 = ((1 : ℕ) : ZMod (L 0)) := by
          simp [shiftSite, hy0]
        rw [hcast, ZMod.val_natCast_of_lt (by omega)]
      have hupd : Function.update (shiftSite y 0) 0 0 = y := by
        ext ν
        by_cases hν : ν = 0
        · subst hν; simp [hy0]
        · simp [shiftSite, Function.update_of_ne hν]
      have hgsy : g (shiftSite y 0) = uC ⟨(y, 0), hc_y⟩ := by
        dsimp only [g, crossingGauge]
        simp only [hsy_val, ↓reduceIte]
        congr 1
        ext1
        exact Prod.ext hupd rfl
      rw [hgy, hgsy, one_mul, mul_inv_cancel]
    · have hyM : y 0 = (M : ZMod (L 0)) := by
        rw [← ZMod.natCast_zmod_val (y 0), hM]
      have hgy : g y = 1 := by
        dsimp only [g, crossingGauge]
        have hne1 : (y 0).val ≠ 1 := by omega
        have hneM1 : (y 0).val ≠ M + 1 := by omega
        simp [hne1, hneM1]
      have hsy_val : ((shiftSite y 0) 0).val = M + 1 := by
        have hcast : (shiftSite y 0) 0 = ((M + 1 : ℕ) : ZMod (L 0)) := by
          simp only [shiftSite, Function.update_self, hyM, Nat.cast_add, Nat.cast_one]
        rw [hcast, ZMod.val_natCast_of_lt (by omega)]
      have hupd : Function.update (shiftSite y 0) 0 (M : ZMod (L 0)) = y := by
        ext ν
        by_cases hν : ν = 0
        · subst hν; simp [hyM]
        · simp [shiftSite, Function.update_of_ne hν]
      have hgsy : g (shiftSite y 0) = uC ⟨(y, 0), hc_y⟩ := by
        dsimp only [g, crossingGauge]
        have hne1 : M + 1 ≠ 1 := by omega
        simp only [hsy_val, hne1, ↓reduceIte]
        congr 1
        ext1
        exact Prod.ext hupd rfl
      rw [hgy, hgsy, one_mul, mul_inv_cancel]
  · by_cases hP : IsLinkPosHalf M e
    · rw [assembleLinkCfg_pos _ _ _ hP]
      unfold gaugeTransform
      rw [assembleLinkCfg_pos _ _ _ hP]
    · rw [assembleLinkCfg_neg _ _ _ hC hP]
      unfold gaugeTransform
      rw [assembleLinkCfg_neg _ _ _ hC hP]

noncomputable def leftRightMulPiEquiv {N : ℕ} {ι : Type*} [Fintype ι]
    (a b : ι → SUN N) : (ι → SUN N) ≃ᵐ (ι → SUN N) where
  toFun u i := a i * u i * b i
  invFun u i := (a i)⁻¹ * u i * (b i)⁻¹
  left_inv u := by funext i; group
  right_inv u := by funext i; group
  measurable_toFun := by
    refine (continuous_pi fun i => ?_).measurable
    exact (continuous_const.mul (continuous_apply i)).mul continuous_const
  measurable_invFun := by
    refine (continuous_pi fun i => ?_).measurable
    exact (continuous_const.mul (continuous_apply i)).mul continuous_const

theorem measurePreserving_leftRightMulPiEquiv {N : ℕ} {ι : Type*} [Fintype ι]
    (a b : ι → SUN N) :
    MeasurePreserving (leftRightMulPiEquiv a b)
      (Measure.pi fun _ : ι => sunHaar N)
      (Measure.pi fun _ : ι => sunHaar N) := by
  change MeasurePreserving (fun (u : ι → SUN N) (i : ι) => a i * u i * b i)
    (Measure.pi fun _ : ι => sunHaar N)
    (Measure.pi fun _ : ι => sunHaar N)
  refine measurePreserving_pi
    (μ := fun _ : ι => sunHaar N)
    (ν := fun _ : ι => sunHaar N)
    (f := fun (i : ι) (x : SUN N) => a i * x * b i) fun i => ?_
  have hcomp : (fun x : SUN N => a i * x * b i) =
      (fun y : SUN N => y * b i) ∘ (fun x : SUN N => a i * x) := rfl
  rw [hcomp]
  exact (measurePreserving_mul_right (sunHaar N) (b i)).comp
    (measurePreserving_mul_left (sunHaar N) (a i))

end TruthMines.Core.MeasureTheory.GaugeTheory
