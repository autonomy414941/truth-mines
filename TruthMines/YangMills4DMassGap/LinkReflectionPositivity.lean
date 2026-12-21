module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TruthMines.YangMills4DMassGap.CenterNeutralClusterGap

/-!
# 4D `SU(N)` Link-Hyperplane (Mid-Plane) Osterwalder–Seiler Reflection Positivity

Complements site-hyperplane reflection (`siteReflectConfig` across `x_0 = 0` and `x_0 = M`) with
**link-hyperplane (mid-plane) reflection** `linkReflectConfig` across `x_0 = 1/2` and
`x_0 = M + 1/2` (`t ↦ 1 - t mod 2M`) on 4D periodic `SU(N)` tori `L 0 = 2 * M` (`2 ≤ M`), proving
exact 4D `SU(N)` link-hyperplane Osterwalder–Seiler reflection positivity
(`wilsonExpectationC_linkReflect_pos`) for every gauge-invariant continuous observable
`F : GaugeConfig N L → ℂ` supported on `IsLinkPosHalf M`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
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

theorem linkReflectConfig_involutive {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) :
    linkReflectConfig (linkReflectConfig U) = U := by
  unfold linkReflectConfig
  rw [siteReflectConfig_timeShiftConfig, siteReflectConfig_involutive,
    timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero]

theorem measurePreserving_linkReflectConfig (N : ℕ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    MeasurePreserving (linkReflectConfig (N := N) (L := L)) (configHaar N L) (configHaar N L) :=
  (measurePreserving_siteReflectConfig N L).comp (measurePreserving_timeShiftConfig N L 1)

theorem wilsonAction_linkReflectConfig {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β (linkReflectConfig U) = wilsonAction β U :=
  (wilsonAction_siteReflectConfig β _).trans (wilsonAction_timeShiftConfig β 1 U)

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

/-- Dihedral reflection identity for shifted zero-slice spatial observables under `linkReflectConfig`:
`O (timeShiftConfig k (linkReflectConfig U)) = O (timeShiftConfig (1 - k) U)`. -/
theorem IsZeroSliceSpatialObservable.timeShift_linkReflect_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (k : ZMod (L 0)) (U : GaugeConfig N L) :
    O (timeShiftConfig k (linkReflectConfig U)) =
      O (timeShiftConfig (1 - k) U) := by
  unfold linkReflectConfig
  have hcomm := siteReflectConfig_timeShiftConfig (-k) (timeShiftConfig 1 U)
  rw [neg_neg] at hcomm
  rw [← hcomm, hO.siteReflectConfig_eq heven, timeShiftConfig_add]
  ring_nf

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

/-- Shifting a zero-slice spatial observable forward by `j + 1` with `j + 1 ≤ M` (`L 0 = 2 * M`)
produces an observable supported strictly on `IsLinkPosHalf M`. -/
theorem IsZeroSliceSpatialObservable.shifted_succ_congr_linkPosHalf {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    {j : ℕ} (hj : j + 1 ≤ M)
    {U₁ U₂ : GaugeConfig N L}
    (h_eq : ∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) :
    O (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U₁) =
      O (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U₂) := by
  refine hO _ _ fun e hμ hx0 => ?_
  rcases e with ⟨x, μ⟩
  dsimp only at hμ hx0
  rw [timeShiftConfig_apply, timeShiftConfig_apply]
  refine h_eq (timeShiftSite (((j + 1 : ℕ) : ZMod (L 0))) x, μ) ?_
  unfold IsLinkPosHalf
  simp only [hμ, ↓reduceIte, timeShiftSite, Function.update_self, hx0, zero_add]
  have hlt : j + 1 < L 0 := by omega
  rw [ZMod.val_natCast_of_lt hlt]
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

private theorem piEquiv_symm_pos {ι : Type*} (α : ι → Type*)
    [∀ i, MeasurableSpace (α i)] (p : ι → Prop) [DecidablePred p]
    (q : ((i : Subtype p) → α i) × ((i : { j // ¬p j }) → α i)) {i : ι} (hi : p i) :
    (MeasurableEquiv.piEquivPiSubtypeProd α p).symm q i = q.1 ⟨i, hi⟩ := by
  change (Equiv.piEquivPiSubtypeProd p α).symm q i = q.1 ⟨i, hi⟩
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]

private theorem piEquiv_symm_neg {ι : Type*} (α : ι → Type*)
    [∀ i, MeasurableSpace (α i)] (p : ι → Prop) [DecidablePred p]
    (q : ((i : Subtype p) → α i) × ((i : { j // ¬p j }) → α i)) {i : ι} (hi : ¬p i) :
    (MeasurableEquiv.piEquivPiSubtypeProd α p).symm q i = q.2 ⟨i, hi⟩ := by
  change (Equiv.piEquivPiSubtypeProd p α).symm q i = q.2 ⟨i, hi⟩
  simp [Equiv.piEquivPiSubtypeProd_symm_apply, hi]

private theorem linkReflectSite_time_val {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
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

private theorem posToNegLinkMeasurableEquiv_apply {N : ℕ}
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

private theorem measurePreserving_posToNegLink (N : ℕ)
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
  exact piEquiv_symm_pos (fun _ : Link4D L => SUN N) _ _ he

private theorem assembleLinkCfg_pos {N : ℕ} {L : Fin 4 → ℕ} {M : ℕ}
    (uC : CrossingSub M L → SUN N) (uP : LinkPosSub M L → SUN N) (uN : LinkNegSub M L → SUN N)
    {e : Link4D L} (hp : IsLinkPosHalf M e) :
    assembleLinkCfg uC uP uN e = uP ⟨⟨e, not_isCrossingLink_of_isLinkPosHalf hp⟩, hp⟩ := by
  have hNC : ¬IsCrossingLink M e := not_isCrossingLink_of_isLinkPosHalf hp
  unfold assembleLinkCfg
  rw [piEquiv_symm_neg (fun _ : Link4D L => SUN N) _ _ hNC]
  dsimp only
  exact piEquiv_symm_pos (fun _ : NonCrossingSub M L => SUN N) _ _ hp

private theorem assembleLinkCfg_neg {N : ℕ} {L : Fin 4 → ℕ} {M : ℕ}
    (uC : CrossingSub M L → SUN N) (uP : LinkPosSub M L → SUN N) (uN : LinkNegSub M L → SUN N)
    {e : Link4D L} (hNC : ¬IsCrossingLink M e) (hn : ¬IsLinkPosHalf M e) :
    assembleLinkCfg uC uP uN e = uN ⟨⟨e, hNC⟩, hn⟩ := by
  unfold assembleLinkCfg
  rw [piEquiv_symm_neg (fun _ : Link4D L => SUN N) _ _ hNC]
  dsimp only
  exact piEquiv_symm_neg (fun _ : NonCrossingSub M L => SUN N) _ _ hn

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
private noncomputable def crossingGauge {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (uC : CrossingSub M L → SUN N) (x : Site4D L) : SUN N :=
  if (x 0).val = 1 then
    uC ⟨(Function.update x 0 0, 0), ⟨rfl, Or.inl (by simp)⟩⟩
  else if (x 0).val = M + 1 then
    uC ⟨(Function.update x 0 (M : ZMod (L 0)), 0),
      ⟨rfl, Or.inr (by simp [ZMod.val_natCast_of_lt (by omega : M < L 0)])⟩⟩
  else 1

private theorem gaugeTransform_crossingGauge_eq {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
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

private noncomputable def leftRightMulPiEquiv {N : ℕ} {ι : Type*} [Fintype ι]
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

private theorem measurePreserving_leftRightMulPiEquiv {N : ℕ} {ι : Type*} [Fintype ι]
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
    (entry_norm_le_one_of_mem_unitaryGroup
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

private theorem wilsonAction_pairLinkCfg_split {N : ℕ}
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

private noncomputable def linkModeInt {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) (F : GaugeConfig N L → ℂ) {n : ℕ} (f : Fin n → CrossEntryIdx N M L) : ℂ :=
  ∫ uP, ((Real.exp (-actionLinkPos heven hM2 β uP) *
    ∏ m, crossEntryFn heven hM2 (f m) uP : ℝ) : ℂ) *
    F (pairLinkCfg heven hM2 uP (fun _ => 1))
    ∂(Measure.pi fun _ : LinkPosSub M L => sunHaar N)

private noncomputable def linkSeriesPartial {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) (F : GaugeConfig N L → ℂ) (K : ℕ) : ℝ :=
  Real.exp (-(β * (Fintype.card (CrossingPlaqSub M L) : ℝ))) *
    ∑ n ∈ Finset.range K,
      ((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) *
        ∑ f : (Fin n → CrossEntryIdx N M L), ‖linkModeInt heven hM2 β F f‖ ^ 2

private noncomputable def linkCrossSum {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) (uP vP : LinkPosSub M L → SUN N) : ℝ :=
  (β / (N : ℝ)) * ∑ α : CrossEntryIdx N M L,
    crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP

private theorem continuous_linkCrossSum {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) (β : ℝ) :
    Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
      linkCrossSum heven hM2 β q.1 q.2) := by
  unfold linkCrossSum
  refine continuous_const.mul (continuous_finsetSum _ fun α _ => ?_)
  exact ((continuous_crossEntryFn heven hM2 α).comp continuous_fst).mul
    ((continuous_crossEntryFn heven hM2 α).comp continuous_snd)

private noncomputable def linkBaseWt {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) (F : GaugeConfig N L → ℂ) (uP : LinkPosSub M L → SUN N) : ℂ :=
  (Real.exp (-actionLinkPos heven hM2 β uP) : ℂ) * F (pairLinkCfg heven hM2 uP (fun _ => 1))

theorem continuous_pairLinkCfg_one {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M) :
    Continuous (fun uP : LinkPosSub M L → SUN N =>
      pairLinkCfg heven hM2 uP (fun _ => 1)) := by
  refine continuous_pi fun e => ?_
  by_cases hC : IsCrossingLink M e
  · have hpt : (fun uP : LinkPosSub M L → SUN N =>
        pairLinkCfg heven hM2 uP (fun _ => 1) e) = fun _ => 1 := by
      funext uP; exact pairLinkCfg_crossing heven hM2 uP (fun _ => 1) hC
    rw [hpt]; exact continuous_const
  · by_cases hP : IsLinkPosHalf M e
    · have hpt : (fun uP : LinkPosSub M L → SUN N =>
          pairLinkCfg heven hM2 uP (fun _ => 1) e) =
          fun uP => uP ⟨⟨e, hC⟩, hP⟩ := by
        funext uP; exact pairLinkCfg_pos heven hM2 uP (fun _ => 1) hP
      rw [hpt]; exact continuous_apply _
    · have hpt : (fun uP : LinkPosSub M L → SUN N =>
          pairLinkCfg heven hM2 uP (fun _ => 1) e) = fun _ => 1 := by
        funext uP
        unfold pairLinkCfg
        rw [assembleLinkCfg_neg _ _ _ hC hP, posToNegLinkMeasurableEquiv_apply]
        split_ifs <;> simp
      rw [hpt]; exact continuous_const

private theorem continuous_linkBaseWt {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) {F : GaugeConfig N L → ℂ} (hF_cont : Continuous F) :
    Continuous (linkBaseWt heven hM2 β F) := by
  unfold linkBaseWt
  refine Continuous.mul ?_ ?_
  · exact Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_actionLinkPos (N := N) heven hM2 β).neg)
  · exact Continuous.comp (g := F) hF_cont (continuous_pairLinkCfg_one (N := N) heven hM2)

private theorem linkReflect_integral_eq_pairIntegral {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {G : GaugeConfig N L → ℂ} (hG_cont : Continuous G)
    (hG_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), G (gaugeTransform g U) = G U) :
    (∫ U : GaugeConfig N L, G U ∂(configHaar N L)) =
      ∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
        G (pairLinkCfg heven hM2 q.1 q.2)
        ∂((Measure.pi fun _ : LinkPosSub M L => sunHaar N).prod
          (Measure.pi fun _ : LinkPosSub M L => sunHaar N)) := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let μC : Measure (CrossingSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let μNC : Measure (NonCrossingSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let μN : Measure (LinkNegSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => SUN N) (IsCrossingLink M)
  let e2 := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : NonCrossingSub M L => SUN N) (IsPosNonCrossing M)
  have hmp1 : MeasurePreserving e1 (configHaar N L) (μC.prod μNC) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => sunHaar N) (IsCrossingLink M)
  have hmp2 : MeasurePreserving e2 μNC (μP.prod μN) :=
    measurePreserving_piEquivPiSubtypeProd
      (fun _ : NonCrossingSub M L => sunHaar N) (IsPosNonCrossing M)
  have he1_cont : Continuous (fun q : (CrossingSub M L → SUN N) × (NonCrossingSub M L → SUN N) =>
      e1.symm q) := by
    refine continuous_pi fun e => ?_
    by_cases hC : IsCrossingLink M e
    · have hfn : (fun q : (CrossingSub M L → SUN N) × (NonCrossingSub M L → SUN N) =>
          e1.symm q e) = fun q => q.1 ⟨e, hC⟩ :=
        funext fun q => piEquiv_symm_pos (fun _ : Link4D L => SUN N) (IsCrossingLink M) q hC
      rw [hfn]; exact (continuous_apply _).comp continuous_fst
    · have hfn : (fun q : (CrossingSub M L → SUN N) × (NonCrossingSub M L → SUN N) =>
          e1.symm q e) = fun q => q.2 ⟨e, hC⟩ :=
        funext fun q => piEquiv_symm_neg (fun _ : Link4D L => SUN N) (IsCrossingLink M) q hC
      rw [hfn]; exact (continuous_apply _).comp continuous_snd
  have hG1_int : Integrable (fun p => G (e1.symm p)) (μC.prod μNC) :=
    (hG_cont.comp he1_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← hmp1.symm.integral_comp' G, integral_prod _ hG1_int]
  have hfiber_const : ∀ uC : CrossingSub M L → SUN N,
      (∫ uNC : NonCrossingSub M L → SUN N, G (e1.symm (uC, uNC)) ∂μNC) =
        ∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
          G (pairLinkCfg heven hM2 q.1 q.2) ∂(μP.prod μP) := by
    intro uC
    rw [← hmp2.symm.integral_comp' (fun uNC => G (e1.symm (uC, uNC)))]
    change (∫ r : (LinkPosSub M L → SUN N) × (LinkNegSub M L → SUN N),
      G (assembleLinkCfg uC r.1 r.2) ∂(μP.prod μN)) = _
    let gC := crossingGauge heven hM2 uC
    let eqP := leftRightMulPiEquiv
      (fun ep : LinkPosSub M L => gC ep.1.1.1)
      (fun ep : LinkPosSub M L => (gC (shiftSite ep.1.1.1 ep.1.1.2))⁻¹)
    let eqN := leftRightMulPiEquiv
      (fun en : LinkNegSub M L => gC en.1.1.1)
      (fun en : LinkNegSub M L => (gC (shiftSite en.1.1.1 en.1.1.2))⁻¹)
    have hpt_gauge : ∀ r : (LinkPosSub M L → SUN N) × (LinkNegSub M L → SUN N),
        G (assembleLinkCfg uC r.1 r.2) =
          G (assembleLinkCfg (fun _ => 1) (eqP r.1) (eqN r.2)) := by
      intro r
      rw [← hG_gauge gC (assembleLinkCfg uC r.1 r.2), gaugeTransform_crossingGauge_eq]
      rfl
    simp_rw [hpt_gauge]
    let eqProd1 := MeasurableEquiv.prodCongr eqP eqN
    have hmp_prod1 : MeasurePreserving eqProd1 (μP.prod μN) (μP.prod μN) :=
      (measurePreserving_leftRightMulPiEquiv _ _).prod
        (measurePreserving_leftRightMulPiEquiv _ _)
    change (∫ r, G (assembleLinkCfg (fun _ => 1) (eqProd1 r).1 (eqProd1 r).2) ∂(μP.prod μN)) = _
    rw [hmp_prod1.integral_comp' (fun s => G (assembleLinkCfg (fun _ => 1) s.1 s.2))]
    let eqProd2 := MeasurableEquiv.prodCongr (MeasurableEquiv.refl (LinkPosSub M L → SUN N))
      (posToNegLinkMeasurableEquiv N heven hM2)
    have hmp_prod2 : MeasurePreserving eqProd2 (μP.prod μP) (μP.prod μN) :=
      (MeasurePreserving.id μP).prod (measurePreserving_posToNegLink N heven hM2)
    rw [← hmp_prod2.integral_comp' (fun s => G (assembleLinkCfg (fun _ => 1) s.1 s.2))]
    rfl
  simp_rw [hfiber_const, integral_const]
  have hμC1 : μC.real Set.univ = 1 := by simp [Measure.real, measure_univ]
  rw [hμC1, one_smul]

private theorem linkReflect_partial_integral_eq {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) {F : GaugeConfig N L → ℂ} (hF_cont : Continuous F) (K : ℕ) :
    (∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
      ((∑ n ∈ Finset.range K, (linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) *
        (star (linkBaseWt heven hM2 β F q.2) * linkBaseWt heven hM2 β F q.1)
      ∂((Measure.pi fun _ : LinkPosSub M L => sunHaar N).prod
        (Measure.pi fun _ : LinkPosSub M L => sunHaar N))) =
      ∑ n ∈ Finset.range K,
        ((((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) *
          ∑ f : (Fin n → CrossEntryIdx N M L),
            ((‖linkModeInt heven hM2 β F f‖ ^ 2 : ℝ) : ℂ) := by
  have hX_cont := continuous_linkCrossSum (N := N) heven hM2 β
  have hbaseWt_cont := continuous_linkBaseWt heven hM2 β hF_cont
  have hFpos_cont : Continuous (fun uP : LinkPosSub M L → SUN N =>
      F (pairLinkCfg heven hM2 uP (fun _ => 1))) :=
    Continuous.comp (g := F) hF_cont (continuous_pairLinkCfg_one (N := N) heven hM2)
  let term : ℕ → (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℂ := fun n q =>
    ((((linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) *
      (star (linkBaseWt heven hM2 β F q.2) * linkBaseWt heven hM2 β F q.1)
  have hSK_sum :
      (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        ((∑ n ∈ Finset.range K, (linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) *
          (star (linkBaseWt heven hM2 β F q.2) * linkBaseWt heven hM2 β F q.1)) =
      fun q => ∑ n ∈ Finset.range K, term n q := by
    funext q; dsimp only [term]; push_cast; rw [Finset.sum_mul]
  rw [hSK_sum, integral_finsetSum _ (fun n _ => by
    have hc : Continuous (term n) :=
      Continuous.mul
        (Complex.continuous_ofReal.comp ((hX_cont.pow n).div_const _))
        (Continuous.mul (continuous_star.comp (hbaseWt_cont.comp continuous_snd))
          (hbaseWt_cont.comp continuous_fst))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl fun n _ => ?_
  let ψ : (Fin n → CrossEntryIdx N M L) → (LinkPosSub M L → SUN N) → ℂ := fun f uP =>
    ((Real.exp (-actionLinkPos heven hM2 β uP) *
      ∏ m : Fin n, crossEntryFn heven hM2 (f m) uP : ℝ) : ℂ) *
      F (pairLinkCfg heven hM2 uP (fun _ => 1))
  let modeTerm : (Fin n → CrossEntryIdx N M L) →
      (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℂ := fun f q =>
    ψ f q.1 * star (ψ f q.2)
  have hterm_eq : ∀ q, term n q =
      ((((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) *
        ∑ f : (Fin n → CrossEntryIdx N M L), modeTerm f q := by
    intro ⟨uP, vP⟩
    dsimp only [term, linkCrossSum, modeTerm, ψ, linkBaseWt]
    have hreal :
        (((β / (N : ℝ)) * ∑ α : CrossEntryIdx N M L,
            crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP) ^ n /
          (n.factorial : ℝ)) =
        ((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) *
          ∑ f : (Fin n → CrossEntryIdx N M L),
            (∏ m : Fin n, crossEntryFn heven hM2 (f m) uP) *
              (∏ m : Fin n, crossEntryFn heven hM2 (f m) vP) := by
      rw [mul_pow, Fintype.sum_pow, mul_div_right_comm]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib)
    rw [hreal, Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc, Finset.sum_mul]
    refine congrArg ((((β / (N : ℝ)) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) * ·)
      (Finset.sum_congr rfl fun f _ => ?_)
    simp only [Complex.ofReal_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [hterm_eq, integral_const_mul]
  refine congrArg (_ * ·) ?_
  rw [integral_finsetSum _ (fun f _ => by
    have hψ_cont : Continuous (ψ f) := by
      dsimp only [ψ]
      refine Continuous.mul ?_ hFpos_cont
      refine Complex.continuous_ofReal.comp (Continuous.mul ?_ ?_)
      · exact Real.continuous_exp.comp (continuous_actionLinkPos (N := N) heven hM2 β).neg
      · exact continuous_finsetProd _ fun m _ =>
          continuous_crossEntryFn (N := N) heven hM2 (f m)
    have hc : Continuous (modeTerm f) :=
      (hψ_cont.comp continuous_fst).mul (continuous_star.comp (hψ_cont.comp continuous_snd))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl fun f _ => ?_
  dsimp only [modeTerm]
  rw [integral_prod_mul
    (μ := Measure.pi fun _ : LinkPosSub M L => sunHaar N)
    (ν := Measure.pi fun _ : LinkPosSub M L => sunHaar N)
    (ψ f) (fun vP => star (ψ f vP))]
  have hstar_int :
      (∫ vP, star (ψ f vP) ∂(Measure.pi fun _ : LinkPosSub M L => sunHaar N)) =
        star (∫ uP, ψ f uP ∂(Measure.pi fun _ : LinkPosSub M L => sunHaar N)) :=
    integral_conj
  rw [hstar_int, mul_comm]
  exact TruthMines.Core.complex_star_mul_eq_norm_sq (linkModeInt heven hM2 β F f)

/-- Master series representation of the 4D `SU(N)` link-reflection inner product. -/
private theorem linkReflect_series_tendsto {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) {F : GaugeConfig N L → ℂ} (hF_cont : Continuous F)
    (hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U)
    (hF_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → F U₁ = F U₂) :
    Tendsto (fun K : ℕ => (linkSeriesPartial heven hM2 β F K : ℂ))
      atTop
      (nhds (∫ U : GaugeConfig N L,
        (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U) ∂(configHaar N L))) := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let G : GaugeConfig N L → ℂ := fun U =>
    (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U)
  have hG_cont : Continuous G :=
    (Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul
      ((continuous_star.comp (hF_cont.comp continuous_linkReflectConfig)).mul hF_cont)
  have hG_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
      G (gaugeTransform g U) = G U := by
    intro g U
    dsimp only [G]
    unfold boltzmannWeight
    rw [wilsonAction_gaugeTransform, hF_gauge, linkReflectConfig_gaugeTransform, hF_gauge]
  rw [linkReflect_integral_eq_pairIntegral heven hM2 hG_cont hG_gauge]
  have hF_pos : ∀ uP vP : LinkPosSub M L → SUN N,
      F (pairLinkCfg heven hM2 uP vP) = F (pairLinkCfg heven hM2 uP (fun _ => 1)) := by
    intro uP vP
    refine hF_supp _ _ fun e he => ?_
    rw [pairLinkCfg_pos heven hM2 uP vP he, pairLinkCfg_pos heven hM2 uP (fun _ => 1) he]
  have hX_cont := continuous_linkCrossSum (N := N) heven hM2 β
  have hbaseWt_cont := continuous_linkBaseWt heven hM2 β hF_cont
  let c0 : ℝ := Real.exp (-(β * (Fintype.card (CrossingPlaqSub M L) : ℝ)))
  have hG_pair : ∀ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
      G (pairLinkCfg heven hM2 q.1 q.2) =
        (c0 : ℂ) * ((Real.exp (linkCrossSum heven hM2 β q.1 q.2) : ℂ) *
          (star (linkBaseWt heven hM2 β F q.2) * linkBaseWt heven hM2 β F q.1)) := by
    intro ⟨uP, vP⟩
    dsimp only [G, c0, linkBaseWt, linkCrossSum]
    rw [linkReflectConfig_pairLinkCfg, hF_pos uP vP, hF_pos vP uP]
    unfold boltzmannWeight
    rw [wilsonAction_pairLinkCfg_split]
    have hexp :
        Real.exp (-(actionLinkPos heven hM2 β uP + actionLinkPos heven hM2 β vP +
            β * (Fintype.card (CrossingPlaqSub M L) : ℝ) -
            (β / (N : ℝ)) * ∑ α : CrossEntryIdx N M L,
              crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP)) =
          Real.exp (-(β * (Fintype.card (CrossingPlaqSub M L) : ℝ))) *
            Real.exp ((β / (N : ℝ)) * ∑ α : CrossEntryIdx N M L,
              crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP) *
            Real.exp (-actionLinkPos heven hM2 β vP) *
            Real.exp (-actionLinkPos heven hM2 β uP) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    change (Real.exp (-(actionLinkPos heven hM2 β uP + actionLinkPos heven hM2 β vP +
        β * (Fintype.card (CrossingPlaqSub M L) : ℝ) -
        (β / (N : ℝ)) * ∑ α : CrossEntryIdx N M L,
          crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP)) : ℂ) *
      (star (F (pairLinkCfg heven hM2 vP (fun _ => 1))) *
        F (pairLinkCfg heven hM2 uP (fun _ => 1))) = _
    rw [hexp]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hcast_partial : (fun K : ℕ => (linkSeriesPartial heven hM2 β F K : ℂ)) =
      fun K : ℕ => (c0 : ℂ) *
        ∑ n ∈ Finset.range K,
          ((((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) *
            ∑ f : (Fin n → CrossEntryIdx N M L),
              ((‖linkModeInt heven hM2 β F f‖ ^ 2 : ℝ) : ℂ) := by
    funext K; unfold linkSeriesPartial; dsimp only [c0]; push_cast; rfl
  rw [hcast_partial]
  simp_rw [hG_pair, integral_const_mul]
  refine Tendsto.const_mul (c0 : ℂ) ?_
  let S : ℕ → (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℂ := fun K q =>
    ((∑ n ∈ Finset.range K, (linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ) : ℝ) : ℂ) *
      (star (linkBaseWt heven hM2 β F q.2) * linkBaseWt heven hM2 β F q.1)
  have hS_cont : ∀ K : ℕ, Continuous (S K) := by
    intro K
    refine (Complex.continuous_ofReal.comp ?_).mul
      ((continuous_star.comp (hbaseWt_cont.comp continuous_snd)).mul
        (hbaseWt_cont.comp continuous_fst))
    refine continuous_finsetSum _ fun n _ => ?_
    exact (hX_cont.pow n).div_const _
  obtain ⟨M_F, hMF⟩ : ∃ M_F : ℝ, ∀ uP, ‖linkBaseWt heven hM2 β F uP‖ ≤ M_F :=
    IsCompact.exists_bound_of_continuousOn isCompact_univ hbaseWt_cont.continuousOn
      |> fun ⟨C, hC⟩ => ⟨max C 0, fun uP => le_trans (hC uP (Set.mem_univ _)) (le_max_left _ _)⟩
  have hMF_nn : 0 ≤ M_F := le_trans (norm_nonneg (linkBaseWt heven hM2 β F (fun _ => 1))) (hMF _)
  let M_X : ℝ := (|β| / (N : ℝ)) * (Fintype.card (CrossEntryIdx N M L) : ℝ)
  have hX_le : ∀ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
      |linkCrossSum heven hM2 β q.1 q.2| ≤ M_X := by
    intro ⟨uP, vP⟩
    dsimp only [linkCrossSum, M_X]
    have habsN : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    rw [abs_mul, abs_div, habsN]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg β) (Nat.cast_nonneg N))
    calc
      |∑ α : CrossEntryIdx N M L, crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP|
          ≤ ∑ α : CrossEntryIdx N M L,
              |crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _α : CrossEntryIdx N M L, (1 : ℝ) := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [abs_mul]
            have h1 := abs_crossEntryFn_le_one heven hM2 α uP
            have h2 := abs_crossEntryFn_le_one heven hM2 α vP
            nlinarith [abs_nonneg (crossEntryFn heven hM2 α uP),
              abs_nonneg (crossEntryFn heven hM2 α vP)]
      _ = (Fintype.card (CrossEntryIdx N M L) : ℝ) := by simp
  let bound : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℝ :=
    fun _ => Real.exp M_X * (M_F * M_F)
  have hS_bound : ∀ K : ℕ, ∀ᵐ q ∂(μP.prod μP), ‖S K q‖ ≤ bound q := by
    intro K
    refine Filter.Eventually.of_forall fun q => ?_
    dsimp only [S, bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
    have hsum_le :
        |∑ n ∈ Finset.range K, (linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ)| ≤
          Real.exp M_X := by
      calc
        |∑ n ∈ Finset.range K, (linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ)|
            ≤ ∑ n ∈ Finset.range K,
                |(linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.range K, M_X ^ n / (n.factorial : ℝ) := by
              refine Finset.sum_le_sum fun n _ => ?_
              have habsF : |(n.factorial : ℝ)| = (n.factorial : ℝ) :=
                abs_of_nonneg (Nat.cast_nonneg n.factorial)
              rw [abs_div, abs_pow, habsF]
              exact div_le_div_of_nonneg_right
                (pow_le_pow_left₀ (abs_nonneg _) (hX_le q) n) (Nat.cast_nonneg _)
        _ ≤ ∑' n : ℕ, M_X ^ n / (n.factorial : ℝ) :=
              (NormedSpace.expSeries_div_summable M_X).sum_le_tsum (Finset.range K)
                (fun n _ => div_nonneg (pow_nonneg (le_trans (abs_nonneg _) (hX_le q)) n)
                  (Nat.cast_nonneg _))
        _ = Real.exp M_X := by
              rw [Real.exp_eq_exp_ℝ]
              exact (NormedSpace.expSeries_div_hasSum_exp M_X).tsum_eq
    have hb_le : ‖linkBaseWt heven hM2 β F q.2‖ * ‖linkBaseWt heven hM2 β F q.1‖ ≤ M_F * M_F :=
      mul_le_mul (hMF q.2) (hMF q.1) (norm_nonneg _) hMF_nn
    exact mul_le_mul hsum_le hb_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (le_of_lt (Real.exp_pos M_X))
  have hS_lim : ∀ᵐ q ∂(μP.prod μP),
      Tendsto (fun K => S K q) atTop
        (nhds ((Real.exp (linkCrossSum heven hM2 β q.1 q.2) : ℂ) *
          (star (linkBaseWt heven hM2 β F q.2) * linkBaseWt heven hM2 β F q.1))) := by
    refine Filter.Eventually.of_forall fun q => ?_
    have hexp_hasSum :
        HasSum (fun n : ℕ => (linkCrossSum heven hM2 β q.1 q.2) ^ n / (n.factorial : ℝ))
          (Real.exp (linkCrossSum heven hM2 β q.1 q.2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (linkCrossSum heven hM2 β q.1 q.2)
    exact (Complex.continuous_ofReal.tendsto _).comp hexp_hasSum.tendsto_sum_nat |>.mul_const _
  have hdom := tendsto_integral_of_dominated_convergence bound
    (fun K => (hS_cont K).aestronglyMeasurable)
    (integrable_const _) hS_bound hS_lim
  simpa only [S, μP, linkReflect_partial_integral_eq heven hM2 β hF_cont] using hdom

/-- **Exact 4D Non-Abelian `SU(N)` Osterwalder–Seiler Link-Hyperplane (Mid-Plane) Reflection Positivity**:
On any 4D periodic torus `L` with even temporal extent `L 0 = 2 * M` (`2 ≤ M`) and ferromagnetic
inverse coupling `0 ≤ β`, every gauge-invariant continuous observable `F : GaugeConfig N L → ℂ`
supported on `IsLinkPosHalf M` satisfies
`(wilsonExpectationC N L β (fun U => star (F (linkReflectConfig U)) * F U)).im = 0` and
`0 ≤ (wilsonExpectationC N L β (fun U => star (F (linkReflectConfig U)) * F U)).re`. -/
theorem wilsonExpectationC_linkReflect_pos {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {F : GaugeConfig N L → ℂ} (hF_cont : Continuous F)
    (hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U)
    (hF_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → F U₁ = F U₂) :
    (wilsonExpectationC N L β (fun U => star (F (linkReflectConfig U)) * F U)).im = 0 ∧
      0 ≤ (wilsonExpectationC N L β (fun U => star (F (linkReflectConfig U)) * F U)).re := by
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hlim := linkReflect_series_tendsto heven hM2 β hF_cont hF_gauge hF_supp
  have him_lim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop
      (nhds (∫ U : GaugeConfig N L,
        (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U) ∂(configHaar N L)).im) := by
    have h := (Complex.continuous_im.tendsto _).comp hlim
    simpa only [Function.comp_def, Complex.ofReal_im] using h
  have hre_lim : Tendsto (linkSeriesPartial heven hM2 β F) atTop
      (nhds (∫ U : GaugeConfig N L,
        (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U) ∂(configHaar N L)).re) := by
    have h := (Complex.continuous_re.tendsto _).comp hlim
    simpa only [Function.comp_def, Complex.ofReal_re] using h
  have him_zero : (∫ U : GaugeConfig N L,
      (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U) ∂(configHaar N L)).im = 0 :=
    (tendsto_nhds_unique him_lim tendsto_const_nhds)
  have hre_nn : 0 ≤ (∫ U : GaugeConfig N L,
      (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U) ∂(configHaar N L)).re := by
    refine ge_of_tendsto' hre_lim fun K => ?_
    unfold linkSeriesPartial
    refine mul_nonneg (le_of_lt (Real.exp_pos _)) (Finset.sum_nonneg fun n _ => ?_)
    refine mul_nonneg ?_ (Finset.sum_nonneg fun f _ => sq_nonneg _)
    exact div_nonneg (pow_nonneg (div_nonneg hβ (Nat.cast_nonneg N)) n) (Nat.cast_nonneg _)
  unfold wilsonExpectationC
  dsimp only
  set I := ∫ U : GaugeConfig N L,
    (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U) ∂(configHaar N L)
  have hI_eq : I = (I.re : ℂ) := Complex.ext rfl (by simp [him_zero])
  rw [hI_eq, ← Complex.ofReal_div, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, div_nonneg hre_nn (le_of_lt hZ_pos)⟩


end TruthMines.YangMills4DMassGap
