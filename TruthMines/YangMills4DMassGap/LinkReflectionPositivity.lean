module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TruthMines.YangMills4DMassGap.CenterNeutralClusterGap

/-!
# 4D `SU(N)` Link-Hyperplane (Mid-Plane) Osterwalder–Seiler Reflection Positivity, Stieltjes Shifted-Hankel Positivity, Unit-Step Log-Convexity, and All-Coupling Positive-Time Non-Vanishing

Complements site-hyperplane reflection (`siteReflectConfig` across `x_0 = 0` and `x_0 = M`) with
**link-hyperplane (mid-plane) reflection** `linkReflectConfig` across `x_0 = 1/2` and
`x_0 = M + 1/2` (`t ↦ 1 - t mod 2M`) on 4D periodic `SU(N)` tori `L 0 = 2 * M` (`2 ≤ M`), proving:

1. **Exact 4D `SU(N)` Link-Hyperplane Osterwalder–Seiler Reflection Positivity**
   (`wilsonExpectationC_linkReflect_pos`):
   Eliminating the two disjoint crossing temporal link slabs `x_0 = 0` and `x_0 = M` via
   conditional Haar gauge invariance and expanding the crossing temporal plaquette Boltzmann factor
   in real/imaginary `SU(N)` matrix-entry monomials yields
   `(⟨star (F ∘ linkReflectConfig) * F⟩_{N, L, β}).im = 0` and
   `0 ≤ (⟨star (F ∘ linkReflectConfig) * F⟩_{N, L, β}).re`
   for all `N : ℕ`, `β ≥ 0`, `L 0 = 2 * M` (`2 ≤ M`), and every gauge-invariant continuous
   observable `F : GaugeConfig N L → ℂ` supported on `IsLinkPosHalf M`.
2. **All-Order Shifted OS Hankel Positivity, All-Time Non-Negativity, Unit-Step Log-Convexity,
   Unit-Step Monotonicity & Parity-Free Block-Transfer Decay**
   (`sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg`,
   `sliceConnectedCorrelator_shiftedHankel_complex_nonneg`,
   `sliceConnectedCorrelator_nonneg_all_times`,
   `sliceConnectedCorrelator_unit_logConvex`,
   `sliceConnectedCorrelator_unit_antitone`,
   `sliceConnectedCorrelator_unit_le_of_blockTransferContraction`):
   Every gauge-invariant continuous zero-slice spatial observable `O` satisfies **both** unshifted
   (`C_O(τ_i + τ_j)`) and shifted (`C_O(τ_i + τ_j + 1)`) all-order Hankel positivity (characterizing
   a positive-semidefinite transfer spectrum `0 ≤ T ≤ I`), hence `0 ≤ C_O(τ)` at all times `τ : ℕ`,
   unit-step log-convexity `C_O(τ)² ≤ C_O(τ - 1) * C_O(τ + 1)` (`1 ≤ τ ≤ M`), unit-step
   monotonicity `C_O(τ₂) ≤ C_O(τ₁)` (`τ₁ ≤ τ₂ ≤ M`), and fractional exponential decay across any
   block thickness `ℓ ≥ 1` (odd or even).
3. **Strict All-Coupling (`β > 0`) Positive-Time Non-Vanishing of 4D `SU(N)` Spatial-Plaquette
   Correlators** (`zeroSliceSpatialPlaquette_correlator_pos`,
   `zeroSliceCubicScalarPlaquette_correlator_pos`):
   Extracting the `n = 0` and `n = 4` terms of the non-negative mid-plane series and expanding
   spatial plaquettes in degree-4 matrix-entry monomials proves that for every `N ≥ 2`, `β > 0`,
   `L 0 = 2 * M` (`2 ≤ M`), `∀ μ, 2 ≤ L μ`, and **every** Euclidean time `τ : ℕ`,
   `0 < C_{P_{12}}(τ)` and `0 < C_{P_{\mathrm{cubic}}}(τ)`.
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

/-! ## Section 3: Shifted OS Hankel Positivity, All-Time Non-Negativity, Unit-Step Log-Convexity & Monotonicity -/

private theorem wilsonExpectationC_linkReflect_shifted_eq_correlator {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O) (i j : ℕ) :
    wilsonExpectationC N L β (fun U =>
      (((O (timeShiftConfig (((i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) -
          wilsonExpectation N L β O : ℝ) : ℂ)) *
      (((O (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U) -
          wilsonExpectation N L β O : ℝ) : ℂ))) =
    (sliceConnectedCorrelator N L β O (i + j + 1) : ℂ) := by
  set Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hrefl : ∀ U : GaugeConfig N L,
      Otilde (timeShiftConfig (((i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) =
        Otilde (timeShiftConfig (-(i : ZMod (L 0))) U) := by
    intro U
    rw [hOtilde.timeShift_linkReflect_eq heven]
    congr 2
    push_cast
    abel_nf
  have hpt : (fun U : GaugeConfig N L =>
      ((Otilde (timeShiftConfig (((i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) : ℝ) : ℂ) *
        ((Otilde (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U) : ℝ) : ℂ)) =
      fun U => (((Otilde (timeShiftConfig (-(i : ZMod (L 0))) U) *
        Otilde (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U) : ℝ)) : ℂ) := by
    funext U; rw [hrefl U]; push_cast; rfl
  change wilsonExpectationC N L β (fun U =>
    ((Otilde (timeShiftConfig (((i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) : ℝ) : ℂ) *
      ((Otilde (timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) U) : ℝ) : ℂ)) = _
  rw [hpt, wilsonExpectationC_ofReal]
  apply congrArg Complex.ofReal
  rw [← wilsonExpectation_timeShiftConfig β (i : ZMod (L 0))]
  unfold sliceConnectedCorrelator
  apply congrArg (wilsonExpectation N L β)
  funext U
  have h1 : timeShiftConfig (-(i : ZMod (L 0))) (timeShiftConfig (i : ZMod (L 0)) U) = U := by
    rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero]
  have h2 : timeShiftConfig (((j + 1 : ℕ) : ZMod (L 0))) (timeShiftConfig (i : ZMod (L 0)) U) =
      timeShiftConfig (((i + j + 1 : ℕ) : ZMod (L 0))) U := by
    rw [timeShiftConfig_add]
    congr 2
    push_cast
    ring
  rw [h1, h2]

/-- **All-Order Sampled Shifted OS Hankel Matrix Positivity (`C_O(τ_i + τ_j + 1)`)**:
For every gauge-invariant continuous zero-slice spatial observable `O` on an even-time 4D torus
`L 0 = 2 * M` (`2 ≤ M`), ferromagnetic coupling `0 ≤ β`, order `K : ℕ`, time samples
`τ : Fin (K + 1) → ℕ` with `∀ j, τ j + 1 ≤ M`, and weights `c : Fin (K + 1) → ℂ`,
`0 ≤ (∑ i, ∑ j, star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j + 1) : ℂ)).re`
and the imaginary part vanishes. -/
theorem sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {K : ℕ} (τ : Fin (K + 1) → ℕ) (hτM : ∀ j, τ j + 1 ≤ M)
    (c : Fin (K + 1) → ℂ) :
    (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j + 1) : ℂ)).im = 0 ∧
      0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j + 1) : ℂ)).re := by
  let Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hOtilde_cont : Continuous Otilde := hO_cont.sub continuous_const
  let F : GaugeConfig N L → ℂ := fun U =>
    ∑ j : Fin (K + 1), c j *
      ((Otilde (timeShiftConfig (((τ j + 1 : ℕ) : ZMod (L 0))) U) : ℝ) : ℂ)
  have hF_cont : Continuous F := by
    refine continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _)))
  have hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
      F (gaugeTransform g U) = F U := by
    intro g U
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [Otilde]
    rw [timeShiftConfig_gaugeTransform, hO_gauge]
  have hF_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → F U₁ = F U₂ := by
    intro U₁ U₂ heq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hOtilde.shifted_succ_congr_linkPosHalf heven (hτM j) heq]
  have hRP := wilsonExpectationC_linkReflect_pos heven hM2 hβ hF_cont hF_gauge hF_supp
  have hexpand :
      wilsonExpectationC N L β (fun U => star (F (linkReflectConfig U)) * F U) =
        ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          star (c i) * c j * (sliceConnectedCorrelator N L β O (τ i + τ j + 1) : ℂ) := by
    have hpt : (fun U : GaugeConfig N L => star (F (linkReflectConfig U)) * F U) =
        fun U => ∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
          (star (c i) * c j) *
            (((Otilde (timeShiftConfig (((τ i + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) : ℝ) : ℂ) *
              ((Otilde (timeShiftConfig (((τ j + 1 : ℕ) : ZMod (L 0))) U) : ℝ) : ℂ)) := by
      funext U
      dsimp only [F]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      ring
    rw [hpt, wilsonExpectationC_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [wilsonExpectationC_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [wilsonExpectationC_const_mul,
          wilsonExpectationC_linkReflect_shifted_eq_correlator heven β hO (τ i) (τ j)]
      · intro j _
        exact continuous_const.mul
          ((Complex.continuous_ofReal.comp
              (hOtilde_cont.comp ((continuous_timeShiftConfig _).comp continuous_linkReflectConfig))).mul
            (Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _))))
    · intro i _
      refine continuous_finsetSum _ fun j _ => ?_
      exact continuous_const.mul
        ((Complex.continuous_ofReal.comp
            (hOtilde_cont.comp ((continuous_timeShiftConfig _).comp continuous_linkReflectConfig))).mul
          (Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _))))
  rwa [hexpand] at hRP

/-- **Unit-Step Shifted OS Hankel Matrix Positivity (`C_O(i + j + 1)`)**:
For every `K + 1 ≤ M` and `c : Fin (K + 1) → ℂ`,
`0 ≤ (∑ i, ∑ j, star (c i) * c j * (C_O(i + j + 1) : ℂ)).re`. -/
theorem sliceConnectedCorrelator_shiftedHankel_complex_nonneg {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {K : ℕ} (hKM : K + 1 ≤ M) (c : Fin (K + 1) → ℂ) :
    (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (sliceConnectedCorrelator N L β O (i.1 + j.1 + 1) : ℂ)).im = 0 ∧
      0 ≤ (∑ i : Fin (K + 1), ∑ j : Fin (K + 1),
        star (c i) * c j * (sliceConnectedCorrelator N L β O (i.1 + j.1 + 1) : ℂ)).re :=
  sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg heven hM2 hβ hO hO_gauge hO_cont
    (fun j => j.1) (fun j => by omega) c

/-- Periodic wrap-around invariance `C_O(τ + L 0) = C_O(τ)` of connected slice correlators. -/
theorem sliceConnectedCorrelator_add_period {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ) (O : GaugeConfig N L → ℝ) (τ : ℕ) :
    sliceConnectedCorrelator N L β O (τ + L 0) = sliceConnectedCorrelator N L β O τ := by
  unfold sliceConnectedCorrelator
  have hcast : (((τ + L 0 : ℕ) : ZMod (L 0))) = (τ : ZMod (L 0)) := by
    rw [Nat.cast_add, ZMod.natCast_self, add_zero]
  rw [hcast]

/-- Time-reversal symmetry `C_O(2 * M - τ) = C_O(τ)` (`τ ≤ 2 * M`) on `L 0 = 2 * M`. -/
theorem sliceConnectedCorrelator_reflect_period {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    {τ : ℕ} (hτ : τ ≤ 2 * M) :
    sliceConnectedCorrelator N L β O (2 * M - τ) = sliceConnectedCorrelator N L β O τ := by
  set Otilde : GaugeConfig N L → ℝ := fun U => O U - wilsonExpectation N L β O
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hcast : (((2 * M - τ : ℕ) : ZMod (L 0))) = -(τ : ZMod (L 0)) := by
    have hsum : (((2 * M - τ : ℕ) : ZMod (L 0))) + (τ : ZMod (L 0)) = 0 := by
      have hnat : (((2 * M - τ + τ : ℕ) : ZMod (L 0))) = ((L 0 : ℕ) : ZMod (L 0)) :=
        congrArg Nat.cast (by omega)
      simpa [Nat.cast_add, ZMod.natCast_self] using hnat
    exact eq_neg_of_add_eq_zero_left hsum
  unfold sliceConnectedCorrelator
  change wilsonExpectation N L β
    (fun U => Otilde U * Otilde (timeShiftConfig (((2 * M - τ : ℕ) : ZMod (L 0))) U)) =
    wilsonExpectation N L β
      (fun U => Otilde U * Otilde (timeShiftConfig (τ : ZMod (L 0)) U))
  rw [hcast, ← wilsonExpectation_timeShiftConfig β (τ : ZMod (L 0))]
  apply congrArg (wilsonExpectation N L β)
  funext U
  have h1 : timeShiftConfig (-(τ : ZMod (L 0))) (timeShiftConfig (τ : ZMod (L 0)) U) = U := by
    rw [timeShiftConfig_add, add_neg_cancel, timeShiftConfig_zero]
  rw [h1, mul_comm]

/-- **All-Time Non-Negativity of 4D `SU(N)` Gauge-Invariant Connected Slice Correlators**:
`0 ≤ C_O(τ)` for **every** Euclidean time `τ : ℕ` (both odd and even!) whenever `0 ≤ β`,
`L 0 = 2 * M` (`2 ≤ M`), and `O` is a gauge-invariant continuous zero-slice spatial observable. -/
theorem sliceConnectedCorrelator_nonneg_all_times {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) (τ : ℕ) :
    0 ≤ sliceConnectedCorrelator N L β O τ := by
  have hhalf : ∀ r : ℕ, r ≤ M → 0 ≤ sliceConnectedCorrelator N L β O r := by
    intro r hr
    rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
    · exact (sliceConnectedCorrelator_even_nonneg heven β hO hO_cont (t := k) (by omega)).1
    · have hkM : k + 1 ≤ M := by omega
      have hsh := (sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg
        heven hM2 hβ hO hO_gauge hO_cont (K := 0) (fun _ => k) (fun _ => hkM) (fun _ => 1)).2
      rw [Fin.sum_univ_one, Fin.sum_univ_one] at hsh
      simp only [star_one, one_mul, Complex.ofReal_re] at hsh
      rwa [show k + k + 1 = 2 * k + 1 by omega] at hsh
  have hfull : ∀ r : ℕ, r < 2 * M → 0 ≤ sliceConnectedCorrelator N L β O r := by
    intro r hr
    by_cases hrM : r ≤ M
    · exact hhalf r hrM
    · rw [← sliceConnectedCorrelator_reflect_period heven β hO (τ := r) (by omega)]
      exact hhalf (2 * M - r) (by omega)
  have hmod_eq : ∀ q : ℕ,
      sliceConnectedCorrelator N L β O (τ % (2 * M) + (2 * M) * q) =
        sliceConnectedCorrelator N L β O (τ % (2 * M)) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : τ % (2 * M) + (2 * M) * (q + 1) =
          (τ % (2 * M) + (2 * M) * q) + L 0 := by
        rw [heven]; ring
      rw [hstep, sliceConnectedCorrelator_add_period, ih]
  have hdiv : τ = τ % (2 * M) + (2 * M) * (τ / (2 * M)) :=
    (Nat.mod_add_div τ (2 * M)).symm
  rw [hdiv, hmod_eq]
  exact hfull (τ % (2 * M)) (Nat.mod_lt τ (by omega))

/-- Real `2 × 2` Cauchy–Schwarz determinant inequality from a positive-semidefinite real symmetric
`2 × 2` quadratic form `∀ w₀ w₁ : ℝ, 0 ≤ w₀² a + 2 w₀ w₁ b + w₁² c` with `0 ≤ a, 0 ≤ c`. -/
private theorem real_quad2_cauchy_schwarz {a b c : ℝ}
    (ha : 0 ≤ a) (_hc : 0 ≤ c)
    (hquad : ∀ w₀ w₁ : ℝ, 0 ≤ w₀ ^ 2 * a + 2 * w₀ * w₁ * b + w₁ ^ 2 * c) :
    b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · subst ha0
    have h1 := hquad (-b) 1
    by_cases hb0 : b = 0
    · simp [hb0]
    · have h3 := hquad (-(c + 1)) (2 * b)
      nlinarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hquad (-b) a
    have hrew : (-b) ^ 2 * a + 2 * (-b) * a * b + a ^ 2 * c = a * (a * c - b ^ 2) := by ring
    rw [hrew] at h
    nlinarith

/-- **Shifted Two-Point OS Hankel Cauchy–Schwarz Inequality**:
`C_O(a + b + 1)² ≤ C_O(2a + 1) * C_O(2b + 1)` for all `a + 1 ≤ M, b + 1 ≤ M` (`0 ≤ β`, `2 ≤ M`). -/
theorem sliceConnectedCorrelator_shiftedHankel_cauchy_schwarz {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {a b : ℕ} (ha : a + 1 ≤ M) (hb : b + 1 ≤ M) :
    (sliceConnectedCorrelator N L β O (a + b + 1)) ^ 2 ≤
      sliceConnectedCorrelator N L β O (2 * a + 1) *
        sliceConnectedCorrelator N L β O (2 * b + 1) := by
  refine real_quad2_cauchy_schwarz
    (sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont (2 * a + 1))
    (sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont (2 * b + 1))
    fun w₀ w₁ => ?_
  let τ : Fin 2 → ℕ := ![a, b]
  let c : Fin 2 → ℂ := ![(w₀ : ℂ), (w₁ : ℂ)]
  have hτM : ∀ j : Fin 2, τ j + 1 ≤ M := by
    intro j; fin_cases j <;> simpa [τ]
  have hsh := (sliceConnectedCorrelator_shiftedHankel_sampled_complex_nonneg
    heven hM2 hβ hO hO_gauge hO_cont τ hτM c).2
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hsh
  simp only [τ, c, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, Complex.conj_ofReal] at hsh
  have hrew :
      (((w₀ : ℂ) * (w₀ : ℂ) * (sliceConnectedCorrelator N L β O (a + a + 1) : ℂ) +
        (w₀ : ℂ) * (w₁ : ℂ) * (sliceConnectedCorrelator N L β O (a + b + 1) : ℂ)) +
       ((w₁ : ℂ) * (w₀ : ℂ) * (sliceConnectedCorrelator N L β O (b + a + 1) : ℂ) +
        (w₁ : ℂ) * (w₁ : ℂ) * (sliceConnectedCorrelator N L β O (b + b + 1) : ℂ))).re =
      w₀ ^ 2 * sliceConnectedCorrelator N L β O (2 * a + 1) +
        2 * w₀ * w₁ * sliceConnectedCorrelator N L β O (a + b + 1) +
        w₁ ^ 2 * sliceConnectedCorrelator N L β O (2 * b + 1) := by
    rw [show a + a + 1 = 2 * a + 1 by omega,
      show b + a + 1 = a + b + 1 by omega,
      show b + b + 1 = 2 * b + 1 by omega]
    norm_cast
    ring
  linarith

/-- **Full Unit-Step Three-Point OS Log-Convexity of 4D `SU(N)` Connected Slice Correlators**:
`C_O(τ)² ≤ C_O(τ - 1) * C_O(τ + 1)` across **every** integer time `1 ≤ τ` with `τ ≤ M`
(`0 ≤ β`, `L 0 = 2 * M`, `2 ≤ M`). -/
theorem sliceConnectedCorrelator_unit_logConvex {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {τ : ℕ} (hτ1 : 1 ≤ τ) (hτM : τ ≤ M) :
    (sliceConnectedCorrelator N L β O τ) ^ 2 ≤
      sliceConnectedCorrelator N L β O (τ - 1) *
        sliceConnectedCorrelator N L β O (τ + 1) := by
  rcases Nat.even_or_odd' τ with ⟨k, rfl | rfl⟩
  · have hk1 : 1 ≤ k := by omega
    have hcs := sliceConnectedCorrelator_shiftedHankel_cauchy_schwarz
      heven hM2 hβ hO hO_gauge hO_cont (a := k - 1) (b := k) (by omega) (by omega)
    rwa [show (k - 1) + k + 1 = 2 * k by omega,
      show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at hcs
  · have hcs := sliceConnectedCorrelator_hankel_cauchy_schwarz
      heven β hO hO_cont (a := k) (b := k + 1) (by omega) (by omega)
    rwa [show k + (k + 1) = 2 * k + 1 by omega,
      show 2 * k = (2 * k + 1) - 1 by omega,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega] at hcs

/-- **Full Unit-Step Monotonicity of 4D `SU(N)` Connected Slice Correlators Across the Half-Torus**:
`C_O(τ₂) ≤ C_O(τ₁)` for all `τ₁ ≤ τ₂ ≤ M` (`0 ≤ β`, `L 0 = 2 * M`, `2 ≤ M`). -/
theorem sliceConnectedCorrelator_unit_antitone {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) :
    ∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ ≤ M →
      sliceConnectedCorrelator N L β O τ₂ ≤ sliceConnectedCorrelator N L β O τ₁ := by
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β O
  have hC_nn : ∀ t : ℕ, 0 ≤ C t :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont
  have hbase_M : C M ≤ C (M - 1) := by
    have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
      (τ := M) (by omega) le_rfl
    have hsym : C (M + 1) = C (M - 1) := by
      have hr := sliceConnectedCorrelator_reflect_period heven β hO (τ := M + 1) (by omega)
      rw [show 2 * M - (M + 1) = M - 1 by omega] at hr
      exact hr.symm
    change (C M) ^ 2 ≤ C (M - 1) * C (M + 1) at hlc
    rw [hsym, ← sq] at hlc
    nlinarith [hC_nn M, hC_nn (M - 1)]
  have hstep_down : ∀ d : ℕ, d < M → C (M - d) ≤ C (M - d - 1) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hbase_M
    | succ d ih =>
      intro hd
      have hprev : C (M - d) ≤ C (M - d - 1) := ih (by omega)
      have hidx : M - (d + 1) = M - d - 1 := by omega
      rw [hidx]
      have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
        (τ := M - d - 1) (by omega) (by omega)
      change (C (M - d - 1)) ^ 2 ≤ C (M - d - 1 - 1) * C (M - d - 1 + 1) at hlc
      rw [show M - d - 1 + 1 = M - d by omega] at hlc
      by_cases h0 : C (M - d - 1) = 0
      · rw [h0]; exact hC_nn _
      · have hpos : 0 < C (M - d - 1) := lt_of_le_of_ne (hC_nn _) (Ne.symm h0)
        have hmul : C (M - d - 1) * C (M - d - 1) ≤ C (M - d - 1 - 1) * C (M - d - 1) := by
          rw [← sq]
          exact le_trans hlc (mul_le_mul_of_nonneg_left hprev (hC_nn _))
        exact (mul_le_mul_iff_left₀ hpos).mp hmul
  have hunit : ∀ t : ℕ, t + 1 ≤ M → C (t + 1) ≤ C t := by
    intro t ht
    have h := hstep_down (M - (t + 1)) (by omega)
    rwa [show M - (M - (t + 1)) = t + 1 by omega,
      show t + 1 - 1 = t by omega] at h
  intro τ₁ τ₂ h12 h2M
  induction h12 with
  | refl => exact le_rfl
  | @step m h1m ih =>
    exact le_trans (hunit m h2M) (ih (by omega))

/-- **Parity-Free Unit-Step Fractional Half-Torus Exponential Decay from True Block-Transfer Contraction**:
Combining `HasBlockTransferContraction N L M ℓ β q` (for **any** block thickness `1 ≤ ℓ`, odd or
even!) with full unit-step OS log-convexity eliminates remainder loss across all integer times
`0 ≤ τ ≤ (M / ℓ) * ℓ`:
`0 ≤ C_O(τ) ≤ C_O(0) * exp(-((-log q) / ℓ) * τ)`. -/
theorem sliceConnectedCorrelator_unit_le_of_blockTransferContraction {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M ℓ : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (hℓ : 1 ≤ ℓ) {β q : ℝ} (hβ : 0 ≤ β) (hq_pos : 0 < q)
    (hblock : HasBlockTransferContraction N L M ℓ β q)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {τ : ℕ} (hτ : τ ≤ (M / ℓ) * ℓ) :
    0 ≤ sliceConnectedCorrelator N L β O τ ∧
      sliceConnectedCorrelator N L β O τ ≤
        sliceConnectedCorrelator N L β O 0 *
          Real.exp (-((-Real.log q) / (ℓ : ℝ)) * (τ : ℝ)) := by
  set B : ℕ := M / ℓ
  set K : ℕ := B * ℓ
  have hKM : K ≤ M := Nat.div_mul_le_self M ℓ
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β O
  have hC_nn : ∀ s, 0 ≤ C s :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont
  refine ⟨hC_nn τ, ?_⟩
  by_cases hK0 : K = 0
  · have hτ0 : τ = 0 := by omega
    subst hτ0
    simp
  · have hK1 : 1 ≤ K := Nat.pos_of_ne_zero hK0
    have hℓ_pos_r : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlc_K : ∀ j, 1 ≤ j → j + 1 ≤ K → (C j) ^ 2 ≤ C (j - 1) * C (j + 1) :=
      fun j hj1 hjK => sliceConnectedCorrelator_unit_logConvex
        heven hM2 hβ hO hO_gauge hO_cont hj1 (by omega)
    have hinterp : (C τ) ^ K ≤ (C 0) ^ (K - τ) * (C K) ^ τ :=
      logConvex_pow_le_endpoints hK1 (fun j _ => hC_nn j) hlc_K hτ
    have hCK_le : C K ≤ C 0 * q ^ B := by
      have habs := sliceConnectedCorrelator_le_of_blockTransferContraction
        heven hℓ (le_of_lt hq_pos) hblock hO hO_cont hKM
      have hdiv : K / ℓ = B := Nat.mul_div_cancel B (by omega)
      rw [hdiv] at habs
      exact le_trans (le_abs_self _) habs
    have hpow_le : (C τ) ^ K ≤ (C 0) ^ K * q ^ (B * τ) := by
      calc
        (C τ) ^ K ≤ (C 0) ^ (K - τ) * (C K) ^ τ := hinterp
        _ ≤ (C 0) ^ (K - τ) * (C 0 * q ^ B) ^ τ :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (hC_nn K) hCK_le τ)
                (pow_nonneg (hC_nn 0) _)
        _ = (C 0) ^ (K - τ + τ) * q ^ (B * τ) := by
              rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
        _ = (C 0) ^ K * q ^ (B * τ) := by rw [Nat.sub_add_cancel hτ]
    have hq_exp : q ^ (B * τ) =
        (Real.exp (-((-Real.log q) / (ℓ : ℝ)) * (τ : ℝ))) ^ K := by
      conv_lhs => rw [← Real.exp_log hq_pos]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      apply congrArg Real.exp
      have hK_cast : (K : ℝ) = (B : ℝ) * (ℓ : ℝ) := by dsimp only [K]; push_cast; rfl
      rw [hK_cast]
      push_cast
      field_simp [ne_of_gt hℓ_pos_r]
    rw [hq_exp, ← mul_pow] at hpow_le
    have hrhs_nn : 0 ≤ C 0 * Real.exp (-((-Real.log q) / (ℓ : ℝ)) * (τ : ℝ)) :=
      mul_nonneg (hC_nn 0) (le_of_lt (Real.exp_pos _))
    by_contra hlt
    rw [not_le] at hlt
    exact absurd hpow_le (not_le_of_gt (pow_lt_pow_left₀ hlt hrhs_nn hK0))

/-! ## Section 4: Strict All-Coupling (`β > 0`) Positive-Time Non-Vanishing of Spatial-Plaquette Correlators -/

def cSign (conj : Bool) (s : Fin 2) : ℂ :=
  if s = 0 then 1 else if conj then -Complex.I else Complex.I

private theorem complex_eq_sum_cPart (z : ℂ) :
    z = ∑ s : Fin 2, (cPart s z : ℂ) * cSign false s := by
  rw [Fin.sum_univ_two]
  apply Complex.ext <;> simp [cPart, cSign]

private theorem star_complex_eq_sum_cPart (z : ℂ) :
    star z = ∑ s : Fin 2, (cPart s z : ℂ) * cSign true s := by
  rw [Fin.sum_univ_two]
  apply Complex.ext <;> simp [cPart, cSign, Complex.conj_re, Complex.conj_im]

def coeff4 (s : Fin 4 → Fin 2) : ℝ :=
  (cSign false (s 0) * cSign false (s 1) * cSign true (s 2) * cSign true (s 3)).re

private theorem re_mul4_conj_eq_sum_cPart (z₀ z₁ z₂ z₃ : ℂ) :
    (z₀ * z₁ * star z₂ * star z₃).re =
      ∑ s : (Fin 4 → Fin 2),
        coeff4 s *
          (cPart (s 0) z₀ * cPart (s 1) z₁ * cPart (s 2) z₂ * cPart (s 3) z₃) := by
  have h01 : z₀ * z₁ =
      ∑ s₀ : Fin 2, ∑ s₁ : Fin 2,
        (((cPart s₀ z₀ * cPart s₁ z₁ : ℝ) : ℂ)) * (cSign false s₀ * cSign false s₁) := by
    conv_lhs => rw [complex_eq_sum_cPart z₀, complex_eq_sum_cPart z₁]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    push_cast; ring
  have h23 : star z₂ * star z₃ =
      ∑ s₂ : Fin 2, ∑ s₃ : Fin 2,
        (((cPart s₂ z₂ * cPart s₃ z₃ : ℝ) : ℂ)) * (cSign true s₂ * cSign true s₃) := by
    conv_lhs => rw [star_complex_eq_sum_cPart z₂, star_complex_eq_sum_cPart z₃]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₃ _ => ?_
    push_cast; ring
  have hprod :
      z₀ * z₁ * star z₂ * star z₃ =
        ∑ s₀ : Fin 2, ∑ s₁ : Fin 2, ∑ s₂ : Fin 2, ∑ s₃ : Fin 2,
          (((cPart s₀ z₀ * cPart s₁ z₁ * cPart s₂ z₂ * cPart s₃ z₃ : ℝ) : ℂ)) *
            (cSign false s₀ * cSign false s₁ * cSign true s₂ * cSign true s₃) := by
    rw [mul_assoc (z₀ * z₁), h01, h23, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s₃ _ => ?_
    push_cast; ring
  have hre :
      (z₀ * z₁ * star z₂ * star z₃).re =
        ∑ s₀ : Fin 2, ∑ s₁ : Fin 2, ∑ s₂ : Fin 2, ∑ s₃ : Fin 2,
          (cPart s₀ z₀ * cPart s₁ z₁ * cPart s₂ z₂ * cPart s₃ z₃) *
            (cSign false s₀ * cSign false s₁ * cSign true s₂ * cSign true s₃).re := by
    rw [hprod]
    simp only [Complex.re_sum, Complex.re_ofReal_mul]
  rw [hre]
  let eqv : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2.1, t.2.2.2]
      invFun := fun s => (s 0, s 1, s 2, s 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun s => by funext m; fin_cases m <;> rfl }
  have hflat :
      (∑ t : (Fin 2 × Fin 2 × Fin 2 × Fin 2),
        (cPart t.1 z₀ * cPart t.2.1 z₁ * cPart t.2.2.1 z₂ * cPart t.2.2.2 z₃) *
          (cSign false t.1 * cSign false t.2.1 * cSign true t.2.2.1 * cSign true t.2.2.2).re) =
      ∑ s₀ : Fin 2, ∑ s₁ : Fin 2, ∑ s₂ : Fin 2, ∑ s₃ : Fin 2,
        (cPart s₀ z₀ * cPart s₁ z₁ * cPart s₂ z₂ * cPart s₃ z₃) *
          (cSign false s₀ * cSign false s₁ * cSign true s₂ * cSign true s₃).re := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Fintype.sum_prod_type]
  rw [← hflat]
  refine Fintype.sum_equiv eqv _ _ fun ⟨s₀, s₁, s₂, s₃⟩ => ?_
  dsimp only [eqv, coeff4, Equiv.coe_fn_mk]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change _ =
    (cSign false s₀ * cSign false s₁ * cSign true s₂ * cSign true s₃).re *
      (cPart s₀ z₀ * cPart s₁ z₁ * cPart s₂ z₂ * cPart s₃ z₃)
  ring

theorem trace_re_four_sun_eq_sum {N : ℕ} (A B C D : SUN N) :
    ((A * B * C⁻¹ * D⁻¹).1.trace).re =
      ∑ a : Fin N, ∑ d : Fin N, ∑ c : Fin N, ∑ b : Fin N, ∑ s : (Fin 4 → Fin 2),
        coeff4 s *
          (cPart (s 0) (A.1 a b) *
            cPart (s 1) (B.1 b c) *
            cPart (s 2) (C.1 d c) *
            cPart (s 3) (D.1 a d)) := by
  have hC : (C⁻¹).1 = (C.1)ᴴ := by change (star C).1 = _; simp [Matrix.star_eq_conjTranspose]
  have hD : (D⁻¹).1 = (D.1)ᴴ := by change (star D).1 = _; simp [Matrix.star_eq_conjTranspose]
  have hmul : (A * B * C⁻¹ * D⁻¹).1 = A.1 * B.1 * (C.1)ᴴ * (D.1)ᴴ := by
    change A.1 * B.1 * (C⁻¹).1 * (D⁻¹).1 = _
    rw [hC, hD]
  rw [hmul]
  unfold Matrix.trace
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun b _ => ?_
  exact re_mul4_conj_eq_sum_cPart (A.1 a b) (B.1 b c) (C.1 d c) (D.1 a d)

def pcOfZeroSliceLink {L : Fin 4 → ℕ} (M : ℕ)
    (y : Site4D L) (hy0 : y 0 = 0) {μ : Fin 4} (hμ : μ ≠ 0) : CrossingPlaqSub M L :=
  ⟨⟨(y, 0, μ), Fin.pos_iff_ne_zero.mpr hμ⟩,
    ⟨rfl, Or.inl (by dsimp only; rw [hy0, ZMod.val_zero])⟩⟩

theorem shifted_pairLinkCfg_zeroSliceLink {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (uP : LinkPosSub M L → SUN N) (y : Site4D L) (hy0 : y 0 = 0) {μ : Fin 4} (hμ : μ ≠ 0) :
    timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)) (y, μ) =
      uP (crossPosLink heven hM2 (pcOfZeroSliceLink M y hy0 hμ)) := by
  rw [timeShiftConfig_apply]
  have hshift_eq : timeShiftSite 1 y = shiftSite y 0 := by
    ext ν
    by_cases hν : ν = 0
    · subst hν; simp [timeShiftSite, shiftSite]
    · simp [timeShiftSite, shiftSite, Function.update_of_ne hν]
  rw [hshift_eq]
  let pc := pcOfZeroSliceLink M y hy0 hμ
  have hep_eq : (crossPosLink heven hM2 pc).1.1 = (shiftSite y 0, μ) := by
    dsimp only [pc, crossPosLink, pcOfZeroSliceLink]
    simp [hy0]
  have hpos : IsLinkPosHalf M (shiftSite y 0, μ) := by
    rw [← hep_eq]; exact (crossPosLink heven hM2 pc).2
  rw [pairLinkCfg_pos heven hM2 uP (fun _ => 1) hpos]
  congr 1; ext1; ext1; exact hep_eq.symm

private theorem zeroSlicePlaquette_mode_integral_eq_zero {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) {H : (LinkPosSub M L → SUN N) → ℝ} (hH_cont : Continuous H)
    (hmode4 : ∀ f : (Fin 4 → CrossEntryIdx N M L),
      (∫ uP, Real.exp (-actionLinkPos heven hM2 β uP) *
        (∏ m : Fin 4, crossEntryFn heven hM2 (f m) uP) * H uP
        ∂(Measure.pi fun _ : LinkPosSub M L => sunHaar N)) = 0)
    (p : Plaquette4D L) (hp0 : p.1.1 0 = 0) (hpμ : p.1.2.1 ≠ 0) :
    (∫ uP, Real.exp (-actionLinkPos heven hM2 β uP) *
      (plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) p).1.trace.re *
      H uP ∂(Measure.pi fun _ : LinkPosSub M L => sunHaar N)) = 0 := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  rcases p with ⟨⟨y, μ, ν⟩, hlt⟩
  dsimp only at hp0 hpμ
  have hν : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  have hsyμ0 : (shiftSite y μ) 0 = 0 := by
    simp [shiftSite, Function.update_of_ne (Ne.symm hpμ), hp0]
  have hsyν0 : (shiftSite y ν) 0 = 0 := by
    simp [shiftSite, Function.update_of_ne (Ne.symm hν), hp0]
  let pc0 := pcOfZeroSliceLink M y hp0 hpμ
  let pc1 := pcOfZeroSliceLink M (shiftSite y μ) hsyμ0 hν
  let pc2 := pcOfZeroSliceLink M (shiftSite y ν) hsyν0 hpμ
  let pc3 := pcOfZeroSliceLink M y hp0 hν
  let mkF : Fin N → Fin N → Fin N → Fin N → (Fin 4 → Fin 2) →
      (Fin 4 → CrossEntryIdx N M L) :=
    fun a d c b s => ![(pc0, a, b, s 0), (pc1, b, c, s 1), (pc2, d, c, s 2), (pc3, a, d, s 3)]
  have htr : ∀ uP : LinkPosSub M L → SUN N,
      (plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
        ⟨(y, μ, ν), hlt⟩).1.trace.re =
        ∑ a : Fin N, ∑ d : Fin N, ∑ c : Fin N, ∑ b : Fin N, ∑ s : (Fin 4 → Fin 2),
          coeff4 s * ∏ m : Fin 4, crossEntryFn heven hM2 (mkF a d c b s m) uP := by
    intro uP
    unfold plaquetteHolonomy
    dsimp only
    rw [shifted_pairLinkCfg_zeroSliceLink heven hM2 uP y hp0 hpμ,
      shifted_pairLinkCfg_zeroSliceLink heven hM2 uP (shiftSite y μ) hsyμ0 hν,
      shifted_pairLinkCfg_zeroSliceLink heven hM2 uP (shiftSite y ν) hsyν0 hpμ,
      shifted_pairLinkCfg_zeroSliceLink heven hM2 uP y hp0 hν,
      trace_re_four_sun_eq_sum]
    refine Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun s _ => ?_
    rw [Fin.prod_univ_four]
    have hm0 : mkF a d c b s 0 = (pc0, a, b, s 0) := rfl
    have hm1 : mkF a d c b s 1 = (pc1, b, c, s 1) := rfl
    have hm2 : mkF a d c b s 2 = (pc2, d, c, s 2) := rfl
    have hm3 : mkF a d c b s 3 = (pc3, a, d, s 3) := rfl
    rw [hm0, hm1, hm2, hm3]
    dsimp only [crossEntryFn]
  let term : (Fin N × Fin N × Fin N × Fin N × (Fin 4 → Fin 2)) →
      (LinkPosSub M L → SUN N) → ℝ := fun q uP =>
    coeff4 q.2.2.2.2 *
      (Real.exp (-actionLinkPos heven hM2 β uP) *
        (∏ m : Fin 4, crossEntryFn heven hM2
          (mkF q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 m) uP) * H uP)
  have hint_eq : ∀ uP : LinkPosSub M L → SUN N,
      Real.exp (-actionLinkPos heven hM2 β uP) *
        (plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
          ⟨(y, μ, ν), hlt⟩).1.trace.re * H uP =
      ∑ q : (Fin N × Fin N × Fin N × Fin N × (Fin 4 → Fin 2)), term q uP := by
    intro uP
    rw [htr uP]
    simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun c _ =>
          Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun s _ => ?_
    dsimp only [term]
    ring
  simp_rw [hint_eq]
  rw [integral_finsetSum _ (fun q _ => by
    have hc : Continuous (term q) :=
      continuous_const.mul
        (((Real.continuous_exp.comp (continuous_actionLinkPos heven hM2 β).neg).mul
          (continuous_finsetProd _ fun m _ =>
            continuous_crossEntryFn heven hM2 _)).mul hH_cont)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_eq_zero fun q _ => ?_
  dsimp only [term]
  rw [integral_const_mul, hmode4 _, mul_zero]

private theorem correlator_one_pos_of_plaquetteSpan {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 < β) {O : GaugeConfig N L → ℝ}
    (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O)
    (hO_nonconst : ∃ U₁ U₂ : GaugeConfig N L, O U₁ ≠ O U₂)
    (hO_span : ∀ (H : (LinkPosSub M L → SUN N) → ℝ), Continuous H →
      (∀ p : Plaquette4D L, p.1.1 0 = 0 → p.1.2.1 ≠ 0 →
        (∫ uP, Real.exp (-actionLinkPos heven hM2 β uP) *
          (plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) p).1.trace.re *
          H uP ∂(Measure.pi fun _ : LinkPosSub M L => sunHaar N)) = 0) →
      (∫ uP, Real.exp (-actionLinkPos heven hM2 β uP) *
        O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) * H uP
        ∂(Measure.pi fun _ : LinkPosSub M L => sunHaar N)) = 0) :
    0 < sliceConnectedCorrelator N L β O 1 := by
  have hβ_nn : 0 ≤ β := le_of_lt hβ
  have hnn : 0 ≤ sliceConnectedCorrelator N L β O 1 :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ_nn hO hO_gauge hO_cont 1
  by_contra hnot_pos
  have hzero : sliceConnectedCorrelator N L β O 1 = 0 :=
    le_antisymm (not_lt.mp hnot_pos) hnn
  let μO : ℝ := wilsonExpectation N L β O
  let Otilde : GaugeConfig N L → ℝ := fun U => O U - μO
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hOtilde_cont : Continuous Otilde := hO_cont.sub continuous_const
  let F : GaugeConfig N L → ℂ := fun U =>
    ((Otilde (timeShiftConfig (((0 + 1 : ℕ) : ZMod (L 0))) U) : ℝ) : ℂ)
  have hF_cont : Continuous F :=
    Complex.continuous_ofReal.comp (hOtilde_cont.comp (continuous_timeShiftConfig _))
  have hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
      F (gaugeTransform g U) = F U := by
    intro g U
    dsimp only [F, Otilde]
    rw [timeShiftConfig_gaugeTransform, hO_gauge]
  have hF_supp : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsLinkPosHalf M e → U₁ e = U₂ e) → F U₁ = F U₂ := by
    intro U₁ U₂ heq
    dsimp only [F]
    rw [hOtilde.shifted_succ_congr_linkPosHalf heven (j := 0) (by omega) heq]
  have hexp_zero :
      (∫ U : GaugeConfig N L,
        (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U)
        ∂(configHaar N L)).re = 0 := by
    have hcorr := wilsonExpectationC_linkReflect_shifted_eq_correlator heven β hO 0 0
    rw [show 0 + 0 + 1 = 1 by omega, hzero, Complex.ofReal_zero] at hcorr
    have hstarF : ∀ U : GaugeConfig N L,
        star (F (linkReflectConfig U)) = F (linkReflectConfig U) := by
      intro U
      change (starRingEnd ℂ) ((Otilde (timeShiftConfig (((0 + 1 : ℕ) : ZMod (L 0)))
        (linkReflectConfig U)) : ℝ) : ℂ) = _
      exact Complex.conj_ofReal _
    have hfun_eq : (fun U : GaugeConfig N L =>
        (((O (timeShiftConfig (((0 + 1 : ℕ) : ZMod (L 0))) (linkReflectConfig U)) -
            wilsonExpectation N L β O : ℝ) : ℂ)) *
        (((O (timeShiftConfig (((0 + 1 : ℕ) : ZMod (L 0))) U) -
            wilsonExpectation N L β O : ℝ) : ℂ))) =
        fun U => star (F (linkReflectConfig U)) * F U := by
      funext U
      rw [hstarF U]
    rw [hfun_eq] at hcorr
    unfold wilsonExpectationC at hcorr
    dsimp only at hcorr
    have hZ_ne : (partitionFunction N L β : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (partitionFunction_pos N L β))
    have hint0 : (∫ U : GaugeConfig N L,
        (boltzmannWeight β U : ℂ) * (star (F (linkReflectConfig U)) * F U)
        ∂(configHaar N L)) = 0 :=
      (div_eq_zero_iff.mp hcorr).resolve_right hZ_ne
    rw [hint0, Complex.zero_re]
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let Fpos : (LinkPosSub M L → SUN N) → ℂ := fun uP => F (pairLinkCfg heven hM2 uP (fun _ => 1))
  let H : (LinkPosSub M L → SUN N) → ℝ := fun uP =>
    O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) - μO
  have hH_cont : Continuous H :=
    (hO_cont.comp ((continuous_timeShiftConfig 1).comp
      ((continuous_pairLinkCfg heven hM2).comp
        (continuous_id.prodMk continuous_const)))).sub continuous_const
  have hFpos_eq : ∀ uP, Fpos uP = (H uP : ℂ) := by
    intro uP
    dsimp only [Fpos, F, Otilde, H]
    have h1 : (((0 + 1 : ℕ) : ZMod (L 0))) = 1 := by norm_num
    rw [h1]
  let modeInt : ∀ {n : ℕ}, (Fin n → CrossEntryIdx N M L) → ℂ := fun f =>
    linkModeInt heven hM2 β F f
  let modeIntR : ∀ {n : ℕ}, (Fin n → CrossEntryIdx N M L) → ℝ := fun f =>
    ∫ uP, Real.exp (-actionLinkPos heven hM2 β uP) *
      (∏ m, crossEntryFn heven hM2 (f m) uP) * H uP ∂μP
  have hmode_eq : ∀ {n : ℕ} (f : Fin n → CrossEntryIdx N M L),
      modeInt f = (modeIntR f : ℂ) := by
    intro n f
    dsimp only [modeInt, linkModeInt, modeIntR]
    have hpt : (fun uP => ((Real.exp (-actionLinkPos heven hM2 β uP) *
        ∏ m, crossEntryFn heven hM2 (f m) uP : ℝ) : ℂ) *
        F (pairLinkCfg heven hM2 uP (fun _ => 1))) =
        fun uP => (((Real.exp (-actionLinkPos heven hM2 β uP) *
          (∏ m, crossEntryFn heven hM2 (f m) uP) * H uP : ℝ)) : ℂ) := by
      funext uP; change _ * Fpos uP = _; rw [hFpos_eq uP]; push_cast; ring
    rw [hpt]
    exact integral_ofReal
  let seqR : ℕ → ℝ := linkSeriesPartial heven hM2 β F
  have hlim_re : Tendsto seqR atTop (nhds 0) := by
    have hlimC := linkReflect_series_tendsto heven hM2 β hF_cont hF_gauge hF_supp
    have h := (Complex.continuous_re.tendsto _).comp hlimC
    rw [hexp_zero] at h
    simpa only [Function.comp_def, Complex.ofReal_re] using h
  have hterm_zero : ∀ (n : ℕ) (f : Fin n → CrossEntryIdx N M L), modeIntR f = 0 := by
    intro n f
    have hc0_pos : 0 < Real.exp (-(β * (Fintype.card (CrossingPlaqSub M L) : ℝ))) :=
      Real.exp_pos _
    have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_fac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hcoeff_pos : 0 < (β / (N : ℝ)) ^ n / (n.factorial : ℝ) :=
      div_pos (pow_pos (div_pos hβ hNr_pos) n) hn_fac_pos
    have hle_seq : ∀ᶠ K : ℕ in atTop,
        Real.exp (-(β * (Fintype.card (CrossingPlaqSub M L) : ℝ))) *
          (((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) * ‖modeInt f‖ ^ 2) ≤ seqR K := by
      filter_upwards [Filter.eventually_ge_atTop (n + 1)] with K hK
      dsimp only [seqR, linkSeriesPartial, modeInt]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hc0_pos)
      have hsingle_f : ‖modeInt f‖ ^ 2 ≤
          ∑ g : (Fin n → CrossEntryIdx N M L), ‖modeInt g‖ ^ 2 :=
        Finset.single_le_sum (f := fun g : (Fin n → CrossEntryIdx N M L) => ‖modeInt g‖ ^ 2)
          (fun g _ => sq_nonneg _) (Finset.mem_univ f)
      have hsingle_n :
          ((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) * ‖modeInt f‖ ^ 2 ≤
          ((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) *
            ∑ g : (Fin n → CrossEntryIdx N M L), ‖modeInt g‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsingle_f (le_of_lt hcoeff_pos)
      exact le_trans hsingle_n
        (Finset.single_le_sum
          (f := fun m : ℕ => ((β / (N : ℝ)) ^ m / (m.factorial : ℝ)) *
            ∑ g : (Fin m → CrossEntryIdx N M L), ‖modeInt g‖ ^ 2)
          (fun m _ => mul_nonneg
            (div_nonneg (pow_nonneg (div_nonneg hβ_nn (Nat.cast_nonneg N)) m) (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun g _ => sq_nonneg _))
          (Finset.mem_range.mpr (by omega)))
    have hle0 := ge_of_tendsto hlim_re hle_seq
    have hnorm0 : ‖modeInt f‖ ^ 2 ≤ 0 := by
      by_contra hgt
      rw [not_le] at hgt
      have : 0 < Real.exp (-(β * (Fintype.card (CrossingPlaqSub M L) : ℝ))) *
          (((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) * ‖modeInt f‖ ^ 2) :=
        mul_pos hc0_pos (mul_pos hcoeff_pos hgt)
      linarith
    have hsq_eq : ‖modeInt f‖ ^ 2 = (modeIntR f) ^ 2 := by
      rw [hmode_eq f, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hsq_eq] at hnorm0
    nlinarith [sq_nonneg (modeIntR f)]
  have hI0 : (∫ uP, Real.exp (-actionLinkPos heven hM2 β uP) * H uP ∂μP) = 0 := by
    have h0 := hterm_zero 0 Fin.elim0
    simpa [modeIntR] using h0
  have hIO : (∫ uP, Real.exp (-actionLinkPos heven hM2 β uP) *
      O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) * H uP ∂μP) = 0 :=
    hO_span H hH_cont fun p hp0 hpμ =>
      zeroSlicePlaquette_mode_integral_eq_zero heven hM2 β hH_cont (hterm_zero 4) p hp0 hpμ
  have hIH2 : (∫ uP, Real.exp (-actionLinkPos heven hM2 β uP) * (H uP * H uP) ∂μP) = 0 := by
    have hsplit : (fun uP => Real.exp (-actionLinkPos heven hM2 β uP) * (H uP * H uP)) =
        fun uP =>
          (Real.exp (-actionLinkPos heven hM2 β uP) *
            O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) * H uP) -
          μO * (Real.exp (-actionLinkPos heven hM2 β uP) * H uP) := by
      funext uP; dsimp only [H]; ring
    have hc1 : Continuous (fun uP =>
        Real.exp (-actionLinkPos heven hM2 β uP) *
          O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) * H uP) :=
      ((Real.continuous_exp.comp (continuous_actionLinkPos heven hM2 β).neg).mul
        (hO_cont.comp ((continuous_timeShiftConfig 1).comp
          ((continuous_pairLinkCfg heven hM2).comp
            (continuous_id.prodMk continuous_const))))).mul hH_cont
    have hc2 : Continuous (fun uP => μO * (Real.exp (-actionLinkPos heven hM2 β uP) * H uP)) :=
      continuous_const.mul
        ((Real.continuous_exp.comp (continuous_actionLinkPos heven hM2 β).neg).mul hH_cont)
    rw [hsplit, integral_sub
      (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      hIO, integral_const_mul, hI0, mul_zero, sub_zero]
  rcases hO_nonconst with ⟨U₁, U₂, hne⟩
  let pullPos : GaugeConfig N L → (LinkPosSub M L → SUN N) :=
    fun U ep => timeShiftConfig (-1) U ep.1.1
  have hH_pull : ∀ U : GaugeConfig N L, H (pullPos U) = O U - μO := by
    intro U
    dsimp only [H]
    apply congrArg (· - μO)
    refine hO _ _ fun e hμ hx0 => ?_
    rcases e with ⟨y, μ⟩
    dsimp only at hμ hx0
    rw [timeShiftConfig_apply]
    have hpos : IsLinkPosHalf M (timeShiftSite 1 y, μ) := by
      unfold IsLinkPosHalf
      simp only [hμ, ↓reduceIte, timeShiftSite, Function.update_self, hx0, zero_add]
      have h1cast : ((1 : ℕ) : ZMod (L 0)) = 1 := Nat.cast_one
      rw [← h1cast, ZMod.val_natCast_of_lt (by omega)]
      omega
    rw [pairLinkCfg_pos heven hM2 (pullPos U) (fun _ => 1) hpos]
    dsimp only [pullPos]
    rw [timeShiftConfig_apply, timeShiftSite_add, neg_add_cancel, timeShiftSite_zero]
  have hex_uP : ∃ uP₀ : LinkPosSub M L → SUN N, H uP₀ ≠ 0 := by
    by_cases h1 : O U₁ = μO
    · refine ⟨pullPos U₂, ?_⟩
      rw [hH_pull U₂]
      intro h2; exact hne (by linarith)
    · refine ⟨pullPos U₁, ?_⟩
      rw [hH_pull U₁]
      exact sub_ne_zero.mpr h1
  rcases hex_uP with ⟨uP₀, huP₀⟩
  let gPos : (LinkPosSub M L → SUN N) → ℝ :=
    fun uP => Real.exp (-actionLinkPos heven hM2 β uP) * (H uP * H uP)
  have hg_cont : Continuous gPos :=
    (Real.continuous_exp.comp (continuous_actionLinkPos heven hM2 β).neg).mul (hH_cont.mul hH_cont)
  have hg_nn : 0 ≤ gPos := fun uP =>
    mul_nonneg (le_of_lt (Real.exp_pos _)) (mul_self_nonneg _)
  have hg_ne : gPos uP₀ ≠ 0 :=
    mul_ne_zero (ne_of_gt (Real.exp_pos _)) (mul_ne_zero huP₀ huP₀)
  have hpos_int : 0 < ∫ uP, gPos uP ∂μP :=
    hg_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.of_compactSpace _) hg_nn hg_ne
  exact ne_of_gt hpos_int hIH2

private theorem correlator_pos_all_times_of_one_pos {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ}
    (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O)
    (hone : 0 < sliceConnectedCorrelator N L β O 1) (τ : ℕ) :
    0 < sliceConnectedCorrelator N L β O τ := by
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β O
  have hC_nn : ∀ t : ℕ, 0 ≤ C t :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont
  have hC0_pos : 0 < C 0 :=
    lt_of_lt_of_le hone
      (sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont
        (Nat.zero_le 1) (by omega))
  have hhalf : ∀ r : ℕ, r ≤ M → 0 < C r := by
    intro r
    induction r with
    | zero => intro _; exact hC0_pos
    | succ r ih =>
      intro hrM
      by_cases hr0 : r = 0
      · subst hr0; exact hone
      · have hr1 : 1 ≤ r := by omega
        have hcr_pos : 0 < C r := ih (by omega)
        have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
          (τ := r) hr1 (by omega)
        change (C r) ^ 2 ≤ C (r - 1) * C (r + 1) at hlc
        have hsq_pos : 0 < (C r) ^ 2 := sq_pos_of_pos hcr_pos
        have hprod_pos : 0 < C (r - 1) * C (r + 1) := lt_of_lt_of_le hsq_pos hlc
        by_contra hnot
        have hle0 : C (r + 1) ≤ 0 := not_lt.mp hnot
        have : C (r - 1) * C (r + 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hC_nn (r - 1)) hle0
        linarith
  have hfull : ∀ r : ℕ, r < 2 * M → 0 < C r := by
    intro r hr
    by_cases hrM : r ≤ M
    · exact hhalf r hrM
    · change 0 < sliceConnectedCorrelator N L β O r
      rw [← sliceConnectedCorrelator_reflect_period heven β hO (τ := r) (by omega)]
      exact hhalf (2 * M - r) (by omega)
  have hmod_eq : ∀ q : ℕ, C (τ % (2 * M) + (2 * M) * q) = C (τ % (2 * M)) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hstep : τ % (2 * M) + (2 * M) * (q + 1) =
          (τ % (2 * M) + (2 * M) * q) + L 0 := by
        rw [heven]; ring
      change sliceConnectedCorrelator N L β O _ = _
      rw [hstep, sliceConnectedCorrelator_add_period]
      exact ih
  have hdiv : τ = τ % (2 * M) + (2 * M) * (τ / (2 * M)) :=
    (Nat.mod_add_div τ (2 * M)).symm
  change 0 < C τ
  rw [hdiv, hmod_eq]
  exact hfull (τ % (2 * M)) (Nat.mod_lt τ (by omega))

/-- **Strict All-Coupling (`β > 0`) Positive-Time Non-Vanishing of the 4D `SU(N)` Spatial-Plaquette
Two-Point Correlator (`0 < C_{P_{12}}(τ)`)**:
For every `N ≥ 2`, every even-time 4D periodic torus `L` (`L 0 = 2 * M`, `2 ≤ M`, `∀ μ, 2 ≤ L μ`),
every inverse coupling `0 < β`, every anchor site `x`, and **every** Euclidean time `τ : ℕ`
(both odd and even), `0 < sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) τ`. -/
theorem zeroSliceSpatialPlaquette_correlator_pos {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) (x : Site4D L) (τ : ℕ) :
    0 < sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) τ := by
  refine correlator_pos_all_times_of_one_pos heven hM2 (le_of_lt hβ)
    (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
    (zeroSliceSpatialPlaquette_gaugeTransform x)
    (continuous_zeroSliceSpatialPlaquette x) ?_ τ
  refine correlator_one_pos_of_plaquetteSpan hN heven hM2 hβ
    (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
    (zeroSliceSpatialPlaquette_gaugeTransform x)
    (continuous_zeroSliceSpatialPlaquette x)
    (zeroSliceSpatialPlaquette_nonconstant hN hL x)
    fun H _ hpl => ?_
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  have hp0 : (zeroSlicePlaquette12 x).1.1 0 = 0 := by simp [zeroSlicePlaquette12]
  have hpμ : (zeroSlicePlaquette12 x).1.2.1 ≠ 0 := by
    change (1 : Fin 4) ≠ 0; decide
  have hzero := hpl (zeroSlicePlaquette12 x) hp0 hpμ
  have hpt : (fun uP : LinkPosSub M L → SUN N =>
      Real.exp (-actionLinkPos heven hM2 β uP) *
        zeroSliceSpatialPlaquette x
          (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) * H uP) =
      fun uP => ((N : ℝ))⁻¹ *
        (Real.exp (-actionLinkPos heven hM2 β uP) *
          (plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
            (zeroSlicePlaquette12 x)).1.trace.re * H uP) := by
    funext uP; unfold zeroSliceSpatialPlaquette; ring
  change (∫ uP, Real.exp (-actionLinkPos heven hM2 β uP) *
    zeroSliceSpatialPlaquette x
      (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) * H uP ∂μP) = 0
  rw [hpt, integral_const_mul, hzero, mul_zero]

/-- **Strict All-Coupling (`β > 0`) Positive-Time Non-Vanishing of the `S₃`-Symmetric Cubic Spatial
Scalar Plaquette Two-Point Correlator (`0 < C_{P_{\mathrm{cubic}}}(τ)`)**:
For every `N ≥ 2`, every even-time 4D periodic torus `L` (`L 0 = 2 * M`, `2 ≤ M`, `∀ μ, 2 ≤ L μ`),
every inverse coupling `0 < β`, every anchor site `x`, and **every** Euclidean time `τ : ℕ`
(both odd and even), `0 < sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) τ`. -/
theorem zeroSliceCubicScalarPlaquette_correlator_pos {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (hL : ∀ μ, 2 ≤ L μ) {β : ℝ} (hβ : 0 < β) (x : Site4D L) (τ : ℕ) :
    0 < sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) τ := by
  refine correlator_pos_all_times_of_one_pos heven hM2 (le_of_lt hβ)
    (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette x)
    (zeroSliceCubicScalarPlaquette_gaugeTransform x)
    (continuous_zeroSliceCubicScalarPlaquette x) ?_ τ
  refine correlator_one_pos_of_plaquetteSpan hN heven hM2 hβ
    (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette x)
    (zeroSliceCubicScalarPlaquette_gaugeTransform x)
    (continuous_zeroSliceCubicScalarPlaquette x)
    (zeroSliceCubicScalarPlaquette_nonconstant hN hL x)
    fun H hH_cont hpl => ?_
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let term : { q : Fin 3 × Fin 3 // q.1 < q.2 } → (LinkPosSub M L → SUN N) → ℝ := fun q uP =>
    Real.exp (-actionLinkPos heven hM2 β uP) *
      (plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
        (zeroSliceSpatialPlanePlaquette x q)).1.trace.re * H uP
  have hpt : (fun uP : LinkPosSub M L → SUN N =>
      Real.exp (-actionLinkPos heven hM2 β uP) *
        zeroSliceCubicScalarPlaquette x
          (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) * H uP) =
      fun uP => ((3 * (N : ℝ)))⁻¹ * ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, term q uP := by
    funext uP
    unfold zeroSliceCubicScalarPlaquette
    dsimp only [term]
    rw [div_eq_mul_inv]
    have h1 :
        Real.exp (-actionLinkPos heven hM2 β uP) *
          ((∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
            (plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
              (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) *
            (3 * (N : ℝ))⁻¹) * H uP =
        (3 * (N : ℝ))⁻¹ *
          ((Real.exp (-actionLinkPos heven hM2 β uP) *
            ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
              (plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
                (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) * H uP) := by
      ring
    rw [h1, Finset.mul_sum, Finset.sum_mul]
  change (∫ uP, Real.exp (-actionLinkPos heven hM2 β uP) *
    zeroSliceCubicScalarPlaquette x
      (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) * H uP ∂μP) = 0
  rw [hpt, integral_const_mul,
    integral_finsetSum _ (fun q _ => by
      have hc : Continuous (term q) :=
        ((Real.continuous_exp.comp (continuous_actionLinkPos heven hM2 β).neg).mul
          (Complex.continuous_re.comp
            ((((continuous_plaquetteHolonomy _).comp
              ((continuous_timeShiftConfig 1).comp
                ((continuous_pairLinkCfg heven hM2).comp
                  (continuous_id.prodMk continuous_const)))).subtype_val).matrix_trace))).mul
          hH_cont
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hsum0 : (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 }, ∫ uP, term q uP ∂μP) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    exact hpl (zeroSliceSpatialPlanePlaquette x q)
      (by simp [zeroSliceSpatialPlanePlaquette])
      (Fin.succ_ne_zero q.1.1)
  rw [hsum0, mul_zero]

/-! ## Section 5: Localized Crossing-Plaquette OS Reflection Series and 4D-Volume-Uniform All-Coupling Unit-Step Lower Bounds -/

/-- **All-Coupling OS Log-Convexity Geometric Lower Bound Across the Half-Torus**:
For every gauge-invariant continuous zero-slice spatial observable `O` on an even-time 4D torus
`L 0 = 2 * M` (`2 ≤ M`) at ferromagnetic coupling `0 ≤ β`, unit-step OS three-point log-convexity
(`sliceConnectedCorrelator_unit_logConvex`) implies
`C_O(0) * (C_O(1) / C_O(0)) ^ τ ≤ C_O(τ)` for every `0 ≤ τ ≤ M`. -/
theorem sliceConnectedCorrelator_ge_pow_unit_ratio {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ}
    (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) {τ : ℕ} (hτM : τ ≤ M) :
    sliceConnectedCorrelator N L β O 0 *
        (sliceConnectedCorrelator N L β O 1 / sliceConnectedCorrelator N L β O 0) ^ τ ≤
      sliceConnectedCorrelator N L β O τ := by
  let C : ℕ → ℝ := sliceConnectedCorrelator N L β O
  have hC_nn : ∀ t : ℕ, 0 ≤ C t :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont
  by_cases hC1_pos : 0 < C 1
  · have hC_pos : ∀ t : ℕ, 0 < C t :=
      correlator_pos_all_times_of_one_pos heven hM2 hβ hO hO_gauge hO_cont hC1_pos
    have hratio_mono : ∀ j : ℕ, 1 ≤ j → j ≤ M → C 1 / C 0 ≤ C j / C (j - 1) := by
      intro j
      induction j with
      | zero => intro h1 _; omega
      | succ j ih =>
        intro _ hjM
        by_cases hj0 : j = 0
        · subst hj0; exact le_rfl
        · have hj1 : 1 ≤ j := by omega
          have hprev := ih hj1 (by omega)
          have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
            (τ := j) hj1 (by omega)
          change (C j) ^ 2 ≤ C (j - 1) * C (j + 1) at hlc
          have hstep : C j / C (j - 1) ≤ C (j + 1) / C j := by
            rw [div_le_div_iff₀ (hC_pos (j - 1)) (hC_pos j)]
            linarith
          exact le_trans hprev hstep
    induction τ with
    | zero => simp
    | succ t ih =>
      have ht_le : C 0 * (C 1 / C 0) ^ t ≤ C t := ih (by omega)
      have hrat : C 1 / C 0 ≤ C (t + 1) / C t := hratio_mono (t + 1) (by omega) hτM
      have hstep : C t * (C 1 / C 0) ≤ C (t + 1) := by
        have h := mul_le_mul_of_nonneg_left hrat (le_of_lt (hC_pos t))
        rwa [mul_div_cancel₀ _ (ne_of_gt (hC_pos t))] at h
      have hrat_nn : 0 ≤ C 1 / C 0 := div_nonneg (le_of_lt hC1_pos) (le_of_lt (hC_pos 0))
      calc
        C 0 * (C 1 / C 0) ^ (t + 1)
            = (C 0 * (C 1 / C 0) ^ t) * (C 1 / C 0) := by rw [pow_succ]; ring
        _ ≤ C t * (C 1 / C 0) := mul_le_mul_of_nonneg_right ht_le hrat_nn
        _ ≤ C (t + 1) := hstep
  · have hC1_eq : C 1 = 0 := le_antisymm (not_lt.mp hC1_pos) (hC_nn 1)
    change C 0 * (C 1 / C 0) ^ τ ≤ C τ
    rw [hC1_eq, zero_div]
    cases τ with
    | zero => simp
    | succ t =>
      rw [zero_pow (Nat.succ_ne_zero t), mul_zero]
      exact hC_nn (t + 1)

theorem abs_coeff4_le_one (s : Fin 4 → Fin 2) : |coeff4 s| ≤ 1 := by
  have hnorm : ∀ (b : Bool) (t : Fin 2), ‖cSign b t‖ = 1 := by
    intro b t
    fin_cases b <;> fin_cases t <;> simp [cSign]
  unfold coeff4
  refine le_trans (Complex.abs_re_le_norm _) ?_
  rw [norm_mul, norm_mul, norm_mul, hnorm, hnorm, hnorm, hnorm]
  norm_num

theorem linkReflect_real_integral_eq_pairIntegral {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {G : GaugeConfig N L → ℝ} (hG_cont : Continuous G)
    (hG_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), G (gaugeTransform g U) = G U) :
    (∫ U : GaugeConfig N L, G U ∂(configHaar N L)) =
      ∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
        G (pairLinkCfg heven hM2 q.1 q.2)
        ∂((Measure.pi fun _ : LinkPosSub M L => sunHaar N).prod
          (Measure.pi fun _ : LinkPosSub M L => sunHaar N)) := by
  have hC := linkReflect_integral_eq_pairIntegral heven hM2
    (G := fun U => ((G U : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp hG_cont)
    (fun g U => congrArg Complex.ofReal (hG_gauge g U))
  have h1 : (∫ U : GaugeConfig N L, ((G U : ℝ) : ℂ) ∂(configHaar N L)) =
      ((∫ U : GaugeConfig N L, G U ∂(configHaar N L) : ℝ) : ℂ) := integral_ofReal
  have h2 : (∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
      ((G (pairLinkCfg heven hM2 q.1 q.2) : ℝ) : ℂ)
      ∂((Measure.pi fun _ : LinkPosSub M L => sunHaar N).prod
        (Measure.pi fun _ : LinkPosSub M L => sunHaar N))) =
      ((∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
        G (pairLinkCfg heven hM2 q.1 q.2)
        ∂((Measure.pi fun _ : LinkPosSub M L => sunHaar N).prod
          (Measure.pi fun _ : LinkPosSub M L => sunHaar N)) : ℝ) : ℂ) := integral_ofReal
  rw [h1, h2] at hC
  exact Complex.ofReal_injective hC

abbrev SubCrossEntryIdx (N M : ℕ) (L : Fin 4 → ℕ)
    (S : Finset (CrossingPlaqSub M L)) :=
  { pc : CrossingPlaqSub M L // pc ∈ S } × Fin N × Fin N × Fin 2

def subCrossEntryFn {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {S : Finset (CrossingPlaqSub M L)} (α : SubCrossEntryIdx N M L S)
    (uP : LinkPosSub M L → SUN N) : ℝ :=
  crossEntryFn heven hM2 (α.1.1, α.2.1, α.2.2.1, α.2.2.2) uP

theorem continuous_subCrossEntryFn {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {S : Finset (CrossingPlaqSub M L)} (α : SubCrossEntryIdx N M L S) :
    Continuous (subCrossEntryFn heven hM2 α) :=
  continuous_crossEntryFn heven hM2 _

theorem abs_subCrossEntryFn_le_one {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {S : Finset (CrossingPlaqSub M L)} (α : SubCrossEntryIdx N M L S)
    (uP : LinkPosSub M L → SUN N) :
    |subCrossEntryFn heven hM2 α uP| ≤ 1 :=
  abs_crossEntryFn_le_one heven hM2 _ uP

noncomputable def linkCrossSubSum {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (uP vP : LinkPosSub M L → SUN N) : ℝ :=
  (β / (N : ℝ)) * ∑ α : SubCrossEntryIdx N M L S,
    subCrossEntryFn heven hM2 α uP * subCrossEntryFn heven hM2 α vP

theorem continuous_linkCrossSubSum {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ) :
    Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
      linkCrossSubSum heven hM2 S β q.1 q.2) := by
  unfold linkCrossSubSum
  refine continuous_const.mul (continuous_finsetSum _ fun α _ => ?_)
  exact ((continuous_subCrossEntryFn heven hM2 α).comp continuous_fst).mul
    ((continuous_subCrossEntryFn heven hM2 α).comp continuous_snd)

theorem linkCrossSubSum_symm {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (uP vP : LinkPosSub M L → SUN N) :
    linkCrossSubSum heven hM2 S β vP uP = linkCrossSubSum heven hM2 S β uP vP := by
  unfold linkCrossSubSum
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun α _ => mul_comm _ _)

noncomputable def actionCrossSub {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (uP vP : LinkPosSub M L → SUN N) : ℝ :=
  β * (S.card : ℝ) - linkCrossSubSum heven hM2 S β uP vP

noncomputable def actionRestSub {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (uP vP : LinkPosSub M L → SUN N) : ℝ :=
  actionLinkPos heven hM2 β uP + actionLinkPos heven hM2 β vP +
    actionCrossSub heven hM2 (Finset.univ \ S) β uP vP

theorem sum_subCrossEntryIdx_eq {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (uP vP : LinkPosSub M L → SUN N) :
    (∑ α : SubCrossEntryIdx N M L S,
      subCrossEntryFn heven hM2 α uP * subCrossEntryFn heven hM2 α vP) =
    ∑ pc ∈ S, ∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
      crossEntryFn heven hM2 (pc, a, b, s) uP * crossEntryFn heven hM2 (pc, a, b, s) vP := by
  change (∑ α : { pc : CrossingPlaqSub M L // pc ∈ S } × Fin N × Fin N × Fin 2,
    subCrossEntryFn heven hM2 α uP * subCrossEntryFn heven hM2 α vP) = _
  simp only [Fintype.sum_prod_type]
  rw [← Finset.sum_attach S]
  rfl

theorem wilsonAction_pairLinkCfg_eq_rest_add_sub {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ) (uP vP : LinkPosSub M L → SUN N) :
    wilsonAction β (pairLinkCfg heven hM2 uP vP) =
      actionRestSub heven hM2 S β uP vP + actionCrossSub heven hM2 S β uP vP := by
  rw [wilsonAction_pairLinkCfg_split]
  unfold actionRestSub actionCrossSub linkCrossSubSum
  rw [sum_subCrossEntryIdx_eq, sum_subCrossEntryIdx_eq]
  have hcard_nat : (Finset.univ \ S).card + S.card = Fintype.card (CrossingPlaqSub M L) :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hcard : ((Finset.univ \ S).card : ℝ) + (S.card : ℝ) =
      (Fintype.card (CrossingPlaqSub M L) : ℝ) := by exact_mod_cast hcard_nat
  let hfn : CrossingPlaqSub M L → ℝ := fun pc =>
    ∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
      crossEntryFn heven hM2 (pc, a, b, s) uP * crossEntryFn heven hM2 (pc, a, b, s) vP
  have hsum_split :
      (∑ pc ∈ (Finset.univ \ S), hfn pc) + (∑ pc ∈ S, hfn pc) =
        ∑ pc : CrossingPlaqSub M L, hfn pc :=
    Finset.sum_sdiff (Finset.subset_univ S)
  have hprod_sum :
      (∑ α : CrossEntryIdx N M L,
        crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP) =
      ∑ pc : CrossingPlaqSub M L, hfn pc := by
    change (∑ α : CrossingPlaqSub M L × Fin N × Fin N × Fin 2,
      crossEntryFn heven hM2 α uP * crossEntryFn heven hM2 α vP) = _
    simp only [Fintype.sum_prod_type, hfn]
  rw [hprod_sum, ← hcard, ← hsum_split]
  ring

theorem actionCrossSub_eq_sum_defect {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (uP vP : LinkPosSub M L → SUN N) :
    actionCrossSub heven hM2 S β uP vP =
      ∑ pc ∈ S, β *
        (1 - (plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) pc.1).1.trace.re / (N : ℝ)) := by
  have _ := hN
  unfold actionCrossSub linkCrossSubSum
  rw [sum_subCrossEntryIdx_eq]
  have hterm : ∀ pc : CrossingPlaqSub M L,
      (∑ a : Fin N, ∑ b : Fin N, ∑ s : Fin 2,
        crossEntryFn heven hM2 (pc, a, b, s) uP * crossEntryFn heven hM2 (pc, a, b, s) vP) =
      (plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) pc.1).1.trace.re := by
    intro pc
    rw [crossingPlaquette_trace_pairLinkCfg, re_trace_mul_inv_eq_sum_cPart]
    rfl
  simp_rw [hterm]
  rw [Finset.mul_sum]
  have hsub :
      (∑ pc ∈ S, β *
        (1 - (plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) pc.1).1.trace.re / (N : ℝ))) =
      (∑ _pc ∈ S, β) -
        ∑ pc ∈ S, (β / (N : ℝ)) *
          (plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) pc.1).1.trace.re := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun pc _ => ?_
    ring
  rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ) β]

theorem actionCrossSub_bounds {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) {β : ℝ} (hβ : 0 ≤ β)
    (uP vP : LinkPosSub M L → SUN N) :
    0 ≤ actionCrossSub heven hM2 S β uP vP ∧
      actionCrossSub heven hM2 S β uP vP ≤ 2 * β * (S.card : ℝ) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq := actionCrossSub_eq_sum_defect hN heven hM2 S β uP vP
  rw [heq]
  refine ⟨Finset.sum_nonneg fun pc _ => ?_, ?_⟩
  · exact mul_nonneg hβ (plaquetteDefect_nonneg hN _ _)
  · calc
      ∑ pc ∈ S, β *
          (1 - (plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) pc.1).1.trace.re / (N : ℝ))
          ≤ ∑ _pc ∈ S, (2 * β) := by
            refine Finset.sum_le_sum fun pc _ => ?_
            have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
              ((Matrix.mem_specialUnitaryGroup_iff.mp
                (plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) pc.1).2).1)
            have hge : -(1 : ℝ) ≤
                (plaquetteHolonomy (pairLinkCfg heven hM2 uP vP) pc.1).1.trace.re / (N : ℝ) := by
              rw [le_div_iff₀ hNr_pos]
              linarith [(abs_le.mp habs).1]
            nlinarith
      _ = 2 * β * (S.card : ℝ) := by simp [mul_comm]

noncomputable def restKernel {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (uP vP : LinkPosSub M L → SUN N) : ℝ :=
  Real.exp (-actionRestSub heven hM2 S β uP vP)

theorem continuous_restKernel {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ) :
    Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
      restKernel heven hM2 S β q.1 q.2) := by
  unfold restKernel actionRestSub actionCrossSub
  refine Real.continuous_exp.comp (Continuous.neg ?_)
  exact (((continuous_actionLinkPos heven hM2 β).comp continuous_fst).add
    ((continuous_actionLinkPos heven hM2 β).comp continuous_snd)).add
    (continuous_const.sub (continuous_linkCrossSubSum heven hM2 (Finset.univ \ S) β))

theorem restKernel_symm {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (uP vP : LinkPosSub M L → SUN N) :
    restKernel heven hM2 S β vP uP = restKernel heven hM2 S β uP vP := by
  unfold restKernel actionRestSub actionCrossSub
  rw [linkCrossSubSum_symm, add_comm (actionLinkPos heven hM2 β vP)]

theorem restKernel_bounds {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) {β : ℝ} (hβ : 0 ≤ β)
    (uP vP : LinkPosSub M L → SUN N) :
    boltzmannWeight β (pairLinkCfg heven hM2 uP vP) ≤ restKernel heven hM2 S β uP vP ∧
      restKernel heven hM2 S β uP vP ≤
        Real.exp (2 * β * (S.card : ℝ)) * boltzmannWeight β (pairLinkCfg heven hM2 uP vP) := by
  have hb := actionCrossSub_bounds hN heven hM2 S hβ uP vP
  unfold boltzmannWeight restKernel
  rw [wilsonAction_pairLinkCfg_eq_rest_add_sub heven hM2 S β uP vP]
  refine ⟨Real.exp_le_exp.mpr (by linarith [hb.1]), ?_⟩
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith [hb.2])

noncomputable def restPair {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (f g : (LinkPosSub M L → SUN N) → ℝ) : ℝ :=
  (∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
    restKernel heven hM2 S β q.1 q.2 * (f q.2 * g q.1)
    ∂((Measure.pi fun _ : LinkPosSub M L => sunHaar N).prod
      (Measure.pi fun _ : LinkPosSub M L => sunHaar N))) /
    partitionFunction N L β

theorem restPair_symm {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    (f g : (LinkPosSub M L → SUN N) → ℝ) :
    restPair heven hM2 S β f g = restPair heven hM2 S β g f := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let eSwap := MeasurableEquiv.prodComm
    (α := LinkPosSub M L → SUN N) (β := LinkPosSub M L → SUN N)
  have hswap : MeasurePreserving eSwap (μP.prod μP) (μP.prod μP) :=
    ⟨eSwap.measurable, Measure.prod_swap⟩
  change (∫ q, restKernel heven hM2 S β q.1 q.2 * (f q.2 * g q.1) ∂(μP.prod μP)) /
      partitionFunction N L β =
    (∫ q, restKernel heven hM2 S β q.1 q.2 * (g q.2 * f q.1) ∂(μP.prod μP)) /
      partitionFunction N L β
  apply congrArg (· / partitionFunction N L β)
  rw [← hswap.integral_comp' (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
    restKernel heven hM2 S β q.1 q.2 * (g q.2 * f q.1))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨uP, vP⟩ => ?_)
  change restKernel heven hM2 S β uP vP * (f vP * g uP) =
    restKernel heven hM2 S β vP uP * (g uP * f vP)
  rw [restKernel_symm heven hM2 S β vP uP]
  ring

theorem restPair_self_nonneg {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) {β : ℝ} (hβ : 0 ≤ β)
    {f : (LinkPosSub M L → SUN N) → ℝ} (hf : Continuous f) :
    0 ≤ restPair heven hM2 S β f f := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let T : Finset (CrossingPlaqSub M L) := Finset.univ \ S
  unfold restPair
  refine div_nonneg ?_ (le_of_lt (partitionFunction_pos N L β))
  let baseF : (LinkPosSub M L → SUN N) → ℝ := fun uP =>
    Real.exp (-actionLinkPos heven hM2 β uP) * f uP
  have hbase_cont : Continuous baseF :=
    (Real.continuous_exp.comp (continuous_actionLinkPos heven hM2 β).neg).mul hf
  have hX_cont := continuous_linkCrossSubSum (N := N) heven hM2 T β
  let c0 : ℝ := Real.exp (-(β * (T.card : ℝ)))
  have hker_eq : ∀ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
      restKernel heven hM2 S β q.1 q.2 * (f q.2 * f q.1) =
        c0 * (Real.exp (linkCrossSubSum heven hM2 T β q.1 q.2) *
          (baseF q.2 * baseF q.1)) := by
    intro ⟨uP, vP⟩
    dsimp only [restKernel, actionRestSub, actionCrossSub, c0, baseF, T]
    have hexp :
        Real.exp (-(actionLinkPos heven hM2 β uP + actionLinkPos heven hM2 β vP +
            (β * (T.card : ℝ) - linkCrossSubSum heven hM2 T β uP vP))) =
          Real.exp (-(β * (T.card : ℝ))) *
            Real.exp (linkCrossSubSum heven hM2 T β uP vP) *
            Real.exp (-actionLinkPos heven hM2 β vP) *
            Real.exp (-actionLinkPos heven hM2 β uP) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hexp]
    ring
  simp_rw [hker_eq, integral_const_mul]
  refine mul_nonneg (le_of_lt (Real.exp_pos _)) ?_
  let SK : ℕ → (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℝ := fun K q =>
    (∑ n ∈ Finset.range K, (linkCrossSubSum heven hM2 T β q.1 q.2) ^ n / (n.factorial : ℝ)) *
      (baseF q.2 * baseF q.1)
  have hSK_cont : ∀ K : ℕ, Continuous (SK K) := by
    intro K
    refine (continuous_finsetSum _ fun n _ => (hX_cont.pow n).div_const _).mul
      ((hbase_cont.comp continuous_snd).mul (hbase_cont.comp continuous_fst))
  obtain ⟨M_F, hMF⟩ : ∃ M_F : ℝ, ∀ uP, |baseF uP| ≤ M_F :=
    IsCompact.exists_bound_of_continuousOn isCompact_univ hbase_cont.continuousOn
      |> fun ⟨C, hC⟩ => ⟨max C 0, fun uP => le_trans (hC uP (Set.mem_univ _)) (le_max_left _ _)⟩
  have hMF_nn : 0 ≤ M_F := le_trans (abs_nonneg (baseF (fun _ => 1))) (hMF _)
  let M_X : ℝ := (|β| / (N : ℝ)) * (Fintype.card (SubCrossEntryIdx N M L T) : ℝ)
  have hX_le : ∀ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
      |linkCrossSubSum heven hM2 T β q.1 q.2| ≤ M_X := by
    intro ⟨uP, vP⟩
    dsimp only [linkCrossSubSum, M_X]
    have habsN : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
    rw [abs_mul, abs_div, habsN]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg β) (Nat.cast_nonneg N))
    calc
      |∑ α : SubCrossEntryIdx N M L T,
          subCrossEntryFn heven hM2 α uP * subCrossEntryFn heven hM2 α vP|
          ≤ ∑ α : SubCrossEntryIdx N M L T,
              |subCrossEntryFn heven hM2 α uP * subCrossEntryFn heven hM2 α vP| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _α : SubCrossEntryIdx N M L T, (1 : ℝ) := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [abs_mul]
            have h1 := abs_subCrossEntryFn_le_one heven hM2 α uP
            have h2 := abs_subCrossEntryFn_le_one heven hM2 α vP
            nlinarith [abs_nonneg (subCrossEntryFn heven hM2 α uP),
              abs_nonneg (subCrossEntryFn heven hM2 α vP)]
      _ = (Fintype.card (SubCrossEntryIdx N M L T) : ℝ) := by simp
  let bound : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℝ :=
    fun _ => Real.exp M_X * (M_F * M_F)
  have hSK_bound : ∀ K : ℕ, ∀ᵐ q ∂(μP.prod μP), ‖SK K q‖ ≤ bound q := by
    intro K
    refine Filter.Eventually.of_forall fun q => ?_
    dsimp only [SK, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hsum_le :
        |∑ n ∈ Finset.range K,
          (linkCrossSubSum heven hM2 T β q.1 q.2) ^ n / (n.factorial : ℝ)| ≤ Real.exp M_X := by
      calc
        |∑ n ∈ Finset.range K,
            (linkCrossSubSum heven hM2 T β q.1 q.2) ^ n / (n.factorial : ℝ)|
            ≤ ∑ n ∈ Finset.range K,
                |(linkCrossSubSum heven hM2 T β q.1 q.2) ^ n / (n.factorial : ℝ)| :=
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
    have hb_le : |baseF q.2| * |baseF q.1| ≤ M_F * M_F :=
      mul_le_mul (hMF q.2) (hMF q.1) (abs_nonneg _) hMF_nn
    exact mul_le_mul hsum_le hb_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (le_of_lt (Real.exp_pos M_X))
  have hSK_lim : ∀ᵐ q ∂(μP.prod μP),
      Tendsto (fun K => SK K q) atTop
        (nhds (Real.exp (linkCrossSubSum heven hM2 T β q.1 q.2) * (baseF q.2 * baseF q.1))) := by
    refine Filter.Eventually.of_forall fun q => ?_
    have hexp_hasSum :
        HasSum (fun n : ℕ => (linkCrossSubSum heven hM2 T β q.1 q.2) ^ n / (n.factorial : ℝ))
          (Real.exp (linkCrossSubSum heven hM2 T β q.1 q.2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (linkCrossSubSum heven hM2 T β q.1 q.2)
    exact hexp_hasSum.tendsto_sum_nat.mul_const _
  have hdom := tendsto_integral_of_dominated_convergence bound
    (fun K => (hSK_cont K).aestronglyMeasurable)
    (integrable_const _) hSK_bound hSK_lim
  refine ge_of_tendsto' hdom fun K => ?_
  let term : ℕ → (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℝ := fun n q =>
    ((linkCrossSubSum heven hM2 T β q.1 q.2) ^ n / (n.factorial : ℝ)) * (baseF q.2 * baseF q.1)
  have hSK_sum : SK K = fun q => ∑ n ∈ Finset.range K, term n q := by
    funext q; dsimp only [SK, term]; rw [Finset.sum_mul]
  rw [hSK_sum, integral_finsetSum _ (fun n _ => by
    have hc : Continuous (term n) :=
      ((hX_cont.pow n).div_const _).mul
        ((hbase_cont.comp continuous_snd).mul (hbase_cont.comp continuous_fst))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_nonneg fun n _ => ?_
  let ψ : (Fin n → SubCrossEntryIdx N M L T) → (LinkPosSub M L → SUN N) → ℝ := fun g uP =>
    (∏ m : Fin n, subCrossEntryFn heven hM2 (g m) uP) * baseF uP
  have hterm_eq : ∀ q, term n q =
      ((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) *
        ∑ g : (Fin n → SubCrossEntryIdx N M L T), ψ g q.1 * ψ g q.2 := by
    intro ⟨uP, vP⟩
    dsimp only [term, linkCrossSubSum, ψ]
    have hreal :
        (((β / (N : ℝ)) * ∑ α : SubCrossEntryIdx N M L T,
            subCrossEntryFn heven hM2 α uP * subCrossEntryFn heven hM2 α vP) ^ n /
          (n.factorial : ℝ)) =
        ((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) *
          ∑ g : (Fin n → SubCrossEntryIdx N M L T),
            (∏ m : Fin n, subCrossEntryFn heven hM2 (g m) uP) *
              (∏ m : Fin n, subCrossEntryFn heven hM2 (g m) vP) := by
      rw [mul_pow, Fintype.sum_pow, mul_div_right_comm]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun g _ => Finset.prod_mul_distrib)
    rw [hreal, mul_assoc, Finset.sum_mul]
    refine congrArg (((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) * ·)
      (Finset.sum_congr rfl fun g _ => by ring)
  simp_rw [hterm_eq, integral_const_mul]
  refine mul_nonneg
    (div_nonneg (pow_nonneg (div_nonneg hβ (Nat.cast_nonneg N)) n) (Nat.cast_nonneg _)) ?_
  rw [integral_finsetSum _ (fun g _ => by
    have hψ : Continuous (ψ g) :=
      (continuous_finsetProd _ fun m _ => continuous_subCrossEntryFn heven hM2 (g m)).mul
        hbase_cont
    have hc : Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        ψ g q.1 * ψ g q.2) :=
      (hψ.comp continuous_fst).mul (hψ.comp continuous_snd)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_nonneg fun g _ => ?_
  rw [integral_prod_mul (μ := μP) (ν := μP) (ψ g) (ψ g)]
  exact mul_self_nonneg _

theorem restPair_cauchy_schwarz {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) {β : ℝ} (hβ : 0 ≤ β)
    {f g : (LinkPosSub M L → SUN N) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (restPair heven hM2 S β f g) ^ 2 ≤
      restPair heven hM2 S β f f * restPair heven hM2 S β g g := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  have hker_cont := continuous_restKernel (N := N) heven hM2 S β
  have hquad : ∀ t : ℝ,
      0 ≤ restPair heven hM2 S β f f + 2 * t * restPair heven hM2 S β f g +
        t ^ 2 * restPair heven hM2 S β g g := by
    intro t
    have hlc_cont : Continuous (fun u : LinkPosSub M L → SUN N => f u + t * g u) :=
      hf.add (continuous_const.mul hg)
    have hnn := restPair_self_nonneg heven hM2 S hβ hlc_cont
    have hexp :
        restPair heven hM2 S β (fun u => f u + t * g u) (fun u => f u + t * g u) =
          restPair heven hM2 S β f f + t * restPair heven hM2 S β f g +
            t * restPair heven hM2 S β g f + t ^ 2 * restPair heven hM2 S β g g := by
      unfold restPair
      have hpt :
          (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
            restKernel heven hM2 S β q.1 q.2 *
              ((f q.2 + t * g q.2) * (f q.1 + t * g q.1))) =
          fun q =>
            ((restKernel heven hM2 S β q.1 q.2 * (f q.2 * f q.1) +
              t * (restKernel heven hM2 S β q.1 q.2 * (f q.2 * g q.1))) +
             t * (restKernel heven hM2 S β q.1 q.2 * (g q.2 * f q.1))) +
            t ^ 2 * (restKernel heven hM2 S β q.1 q.2 * (g q.2 * g q.1)) := by
        funext q; ring
      have hint_ff : Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          restKernel heven hM2 S β q.1 q.2 * (f q.2 * f q.1)) :=
        hker_cont.mul ((hf.comp continuous_snd).mul (hf.comp continuous_fst))
      have hint_fg : Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          restKernel heven hM2 S β q.1 q.2 * (f q.2 * g q.1)) :=
        hker_cont.mul ((hf.comp continuous_snd).mul (hg.comp continuous_fst))
      have hint_gf : Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          restKernel heven hM2 S β q.1 q.2 * (g q.2 * f q.1)) :=
        hker_cont.mul ((hg.comp continuous_snd).mul (hf.comp continuous_fst))
      have hint_gg : Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          restKernel heven hM2 S β q.1 q.2 * (g q.2 * g q.1)) :=
        hker_cont.mul ((hg.comp continuous_snd).mul (hg.comp continuous_fst))
      have hint : ∀ {h : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℝ},
          Continuous h → Integrable h (μP.prod μP) := fun hh =>
        hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi1 : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          (restKernel heven hM2 S β q.1 q.2 * (f q.2 * f q.1) +
            t * (restKernel heven hM2 S β q.1 q.2 * (f q.2 * g q.1))) +
          t * (restKernel heven hM2 S β q.1 q.2 * (g q.2 * f q.1))) (μP.prod μP) :=
        hint (((hint_ff.add (continuous_const.mul hint_fg)).add (continuous_const.mul hint_gf)))
      have hi2 : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          t ^ 2 * (restKernel heven hM2 S β q.1 q.2 * (g q.2 * g q.1))) (μP.prod μP) :=
        hint (continuous_const.mul hint_gg)
      have hi3 : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          restKernel heven hM2 S β q.1 q.2 * (f q.2 * f q.1) +
            t * (restKernel heven hM2 S β q.1 q.2 * (f q.2 * g q.1))) (μP.prod μP) :=
        hint (hint_ff.add (continuous_const.mul hint_fg))
      have hi4 : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          t * (restKernel heven hM2 S β q.1 q.2 * (g q.2 * f q.1))) (μP.prod μP) :=
        hint (continuous_const.mul hint_gf)
      have hi5 : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          restKernel heven hM2 S β q.1 q.2 * (f q.2 * f q.1)) (μP.prod μP) :=
        hint hint_ff
      have hi6 : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          t * (restKernel heven hM2 S β q.1 q.2 * (f q.2 * g q.1))) (μP.prod μP) :=
        hint (continuous_const.mul hint_fg)
      change (∫ q, restKernel heven hM2 S β q.1 q.2 *
          ((f q.2 + t * g q.2) * (f q.1 + t * g q.1)) ∂(μP.prod μP)) /
        partitionFunction N L β = _
      rw [hpt, integral_add hi1 hi2, integral_add hi3 hi4, integral_add hi5 hi6,
        integral_const_mul, integral_const_mul, integral_const_mul]
      ring
    rw [hexp, restPair_symm heven hM2 S β g f] at hnn
    linarith
  have hgg_nn : 0 ≤ restPair heven hM2 S β g g := restPair_self_nonneg heven hM2 S hβ hg
  by_cases hgg0 : restPair heven hM2 S β g g = 0
  · rw [hgg0, mul_zero]
    have hfg0 : restPair heven hM2 S β f g = 0 := by
      by_contra hne
      have h := hquad (-(restPair heven hM2 S β f f + 1) / (2 * restPair heven hM2 S β f g))
      rw [hgg0, mul_zero, add_zero] at h
      have hmul :
          2 * (-(restPair heven hM2 S β f f + 1) / (2 * restPair heven hM2 S β f g)) *
            restPair heven hM2 S β f g = -(restPair heven hM2 S β f f + 1) := by
        field_simp [hne]
      linarith
    rw [hfg0]; norm_num
  · have hgg_pos : 0 < restPair heven hM2 S β g g := lt_of_le_of_ne hgg_nn (Ne.symm hgg0)
    have h := hquad (-restPair heven hM2 S β f g / restPair heven hM2 S β g g)
    have hmul :
        0 ≤ (restPair heven hM2 S β f f +
          2 * (-restPair heven hM2 S β f g / restPair heven hM2 S β g g) *
            restPair heven hM2 S β f g +
          (-restPair heven hM2 S β f g / restPair heven hM2 S β g g) ^ 2 *
            restPair heven hM2 S β g g) * restPair heven hM2 S β g g :=
      mul_nonneg h (le_of_lt hgg_pos)
    have hsimp :
        (restPair heven hM2 S β f f +
          2 * (-restPair heven hM2 S β f g / restPair heven hM2 S β g g) *
            restPair heven hM2 S β f g +
          (-restPair heven hM2 S β f g / restPair heven hM2 S β g g) ^ 2 *
            restPair heven hM2 S β g g) * restPair heven hM2 S β g g =
        restPair heven hM2 S β f f * restPair heven hM2 S β g g -
          (restPair heven hM2 S β f g) ^ 2 := by
      field_simp [hgg0]
      ring
    linarith

private theorem restPair_one_one_le {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) {β : ℝ} (hβ : 0 ≤ β) :
    restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 1) ≤
      Real.exp (2 * β * (S.card : ℝ)) := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hZ_pair :
      partitionFunction N L β =
        ∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
          boltzmannWeight β (pairLinkCfg heven hM2 q.1 q.2) ∂(μP.prod μP) :=
    linkReflect_real_integral_eq_pairIntegral heven hM2 (continuous_boltzmannWeight β)
      (fun g U => by unfold boltzmannWeight; rw [wilsonAction_gaugeTransform])
  unfold restPair
  rw [div_le_iff₀ hZ_pos]
  calc
    ∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
        restKernel heven hM2 S β q.1 q.2 * ((1 : ℝ) * 1) ∂(μP.prod μP)
        ≤ ∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
            Real.exp (2 * β * (S.card : ℝ)) *
              boltzmannWeight β (pairLinkCfg heven hM2 q.1 q.2) ∂(μP.prod μP) := by
          refine integral_mono
            (((continuous_restKernel heven hM2 S β).mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            ((continuous_const.mul
              ((continuous_boltzmannWeight β).comp
                (continuous_pairLinkCfg heven hM2))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
            fun q => ?_
          simpa only [mul_one] using (restKernel_bounds hN heven hM2 S hβ q.1 q.2).2
    _ = Real.exp (2 * β * (S.card : ℝ)) * partitionFunction N L β := by
          rw [integral_const_mul, ← hZ_pair]

theorem restPair_one_one_eq_wilsonExpectation_exp {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ) :
    restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 1) =
      wilsonExpectation N L β (fun U =>
        Real.exp (∑ pc ∈ S,
          β * (1 - (plaquetteHolonomy U pc.1).1.trace.re / (N : ℝ)))) := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  let F : GaugeConfig N L → ℝ := fun U =>
    Real.exp (∑ pc ∈ S, β * (1 - (plaquetteHolonomy U pc.1).1.trace.re / (N : ℝ)))
  have hF_cont : Continuous F := by
    refine Real.continuous_exp.comp (continuous_finsetSum _ fun pc _ => ?_)
    refine continuous_const.mul (continuous_const.sub ((Complex.continuous_re.comp ?_).div_const _))
    exact ((continuous_plaquetteHolonomy pc.1).subtype_val).matrix_trace
  have hF_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
      F (gaugeTransform g U) = F U := by
    intro g U
    dsimp only [F]
    congr 1
    refine Finset.sum_congr rfl fun pc _ => ?_
    rw [trace_plaquetteHolonomy_gaugeTransform]
  unfold restPair wilsonExpectation
  apply congrArg (· / partitionFunction N L β)
  have hpair := linkReflect_real_integral_eq_pairIntegral heven hM2
    (G := fun U => F U * boltzmannWeight β U)
    (hF_cont.mul (continuous_boltzmannWeight β))
    (fun g U => by unfold boltzmannWeight; rw [hF_gauge, wilsonAction_gaugeTransform])
  rw [hpair]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨uP, vP⟩ => ?_)
  dsimp only [F]
  rw [mul_one, mul_one, ← actionCrossSub_eq_sum_defect hN heven hM2 S β uP vP]
  unfold restKernel boltzmannWeight
  rw [wilsonAction_pairLinkCfg_eq_rest_add_sub heven hM2 S β uP vP, ← Real.exp_add]
  congr 1
  ring

theorem sliceConnectedCorrelator_one_eq_pairIntegral {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (β : ℝ) {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) :
    let H : (LinkPosSub M L → SUN N) → ℝ := fun uP =>
      O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) -
        wilsonExpectation N L β O
    sliceConnectedCorrelator N L β O 1 =
      (∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
        boltzmannWeight β (pairLinkCfg heven hM2 q.1 q.2) * (H q.2 * H q.1)
        ∂((Measure.pi fun _ : LinkPosSub M L => sunHaar N).prod
          (Measure.pi fun _ : LinkPosSub M L => sunHaar N))) /
        partitionFunction N L β := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  set μO : ℝ := wilsonExpectation N L β O
  let Otilde : GaugeConfig N L → ℝ := fun U => O U - μO
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hOtilde_cont : Continuous Otilde := hO_cont.sub continuous_const
  let H : (LinkPosSub M L → SUN N) → ℝ := fun uP =>
    O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) - μO
  have hH_pair : ∀ uP vP : LinkPosSub M L → SUN N,
      Otilde (timeShiftConfig 1 (pairLinkCfg heven hM2 uP vP)) = H uP := by
    intro uP vP
    have h1 : (1 : ZMod (L 0)) = (((0 + 1 : ℕ) : ZMod (L 0))) := by norm_num
    dsimp only [Otilde, H]
    change Otilde (timeShiftConfig 1 (pairLinkCfg heven hM2 uP vP)) =
      Otilde (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
    rw [h1]
    refine hOtilde.shifted_succ_congr_linkPosHalf heven (j := 0) (by omega) fun e he => ?_
    rw [pairLinkCfg_pos heven hM2 uP vP he, pairLinkCfg_pos heven hM2 uP (fun _ => 1) he]
  have hcorr := wilsonExpectationC_linkReflect_shifted_eq_correlator heven β hO 0 0
  rw [show 0 + 0 + 1 = 1 by omega] at hcorr
  have h1 : (((0 + 1 : ℕ) : ZMod (L 0))) = 1 := by norm_num
  simp_rw [h1] at hcorr
  have hpt : (fun U : GaugeConfig N L =>
      (((O (timeShiftConfig 1 (linkReflectConfig U)) -
          wilsonExpectation N L β O : ℝ) : ℂ)) *
      (((O (timeShiftConfig 1 U) -
          wilsonExpectation N L β O : ℝ) : ℂ))) =
      fun U =>
        (((Otilde (timeShiftConfig 1 (linkReflectConfig U)) *
            Otilde (timeShiftConfig 1 U) : ℝ)) : ℂ) := by
    funext U; dsimp only [Otilde]; push_cast; rfl
  rw [hpt, wilsonExpectationC_ofReal] at hcorr
  have hreal := Complex.ofReal_injective hcorr
  rw [← hreal]
  unfold wilsonExpectation
  apply congrArg (· / partitionFunction N L β)
  have hG1_pair := linkReflect_real_integral_eq_pairIntegral heven hM2
    (G := fun U =>
      (Otilde (timeShiftConfig 1 (linkReflectConfig U)) *
        Otilde (timeShiftConfig 1 U)) * boltzmannWeight β U)
    (((hOtilde_cont.comp ((continuous_timeShiftConfig 1).comp continuous_linkReflectConfig)).mul
      (hOtilde_cont.comp (continuous_timeShiftConfig 1))).mul
      (continuous_boltzmannWeight β))
    (fun g U => by
      dsimp only [Otilde]
      unfold boltzmannWeight
      rw [wilsonAction_gaugeTransform, linkReflectConfig_gaugeTransform,
        timeShiftConfig_gaugeTransform, timeShiftConfig_gaugeTransform, hO_gauge, hO_gauge])
  rw [hG1_pair]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨uP, vP⟩ => ?_)
  dsimp only
  rw [linkReflectConfig_pairLinkCfg, hH_pair vP uP, hH_pair uP vP, mul_comm]

theorem correlator_zero_and_one_localized_bounds {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) {β : ℝ} (hβ : 0 ≤ β)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) :
    let H : (LinkPosSub M L → SUN N) → ℝ := fun uP =>
      O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) -
        wilsonExpectation N L β O
    sliceConnectedCorrelator N L β O 0 ≤
        restPair heven hM2 S β (fun _ => 1) (fun uP => (H uP) ^ 2) ∧
      Real.exp (-(β * (S.card : ℝ))) *
          (restPair heven hM2 S β H H +
            ((β / (N : ℝ)) ^ 4 / 24) *
              ∑ f : (Fin 4 → SubCrossEntryIdx N M L S),
                restPair heven hM2 S β
                  (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (f m) uP) * H uP)
                  (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (f m) uP) * H uP)) ≤
        sliceConnectedCorrelator N L β O 1 := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  set μO : ℝ := wilsonExpectation N L β O
  let Otilde : GaugeConfig N L → ℝ := fun U => O U - μO
  have hOtilde : IsZeroSliceSpatialObservable Otilde := hO.sub_const _
  have hOtilde_cont : Continuous Otilde := hO_cont.sub continuous_const
  let H : (LinkPosSub M L → SUN N) → ℝ := fun uP =>
    O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) - μO
  have hH_cont : Continuous H :=
    (hO_cont.comp ((continuous_timeShiftConfig 1).comp
      (continuous_pairLinkCfg_one heven hM2))).sub continuous_const
  have hH_pair : ∀ uP vP : LinkPosSub M L → SUN N,
      Otilde (timeShiftConfig 1 (pairLinkCfg heven hM2 uP vP)) = H uP := by
    intro uP vP
    have h1 : (1 : ZMod (L 0)) = (((0 + 1 : ℕ) : ZMod (L 0))) := by norm_num
    dsimp only [Otilde, H]
    change Otilde (timeShiftConfig 1 (pairLinkCfg heven hM2 uP vP)) =
      Otilde (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
    rw [h1]
    refine hOtilde.shifted_succ_congr_linkPosHalf heven (j := 0) (by omega) fun e he => ?_
    rw [pairLinkCfg_pos heven hM2 uP vP he, pairLinkCfg_pos heven hM2 uP (fun _ => 1) he]
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  refine ⟨?_, ?_⟩
  · -- Lower bound on `restPair S β 1 (H^2)` by `C_O(0)`
    have hC0_shift :
        sliceConnectedCorrelator N L β O 0 =
          wilsonExpectation N L β (fun U => (Otilde (timeShiftConfig 1 U)) ^ 2) := by
      have hts := wilsonExpectation_timeShiftConfig β (1 : ZMod (L 0))
        (fun U : GaugeConfig N L => (Otilde U) ^ 2)
      rw [hts]
      unfold sliceConnectedCorrelator
      dsimp only [Otilde]
      have h0 : ((0 : ℕ) : ZMod (L 0)) = 0 := Nat.cast_zero
      simp_rw [h0, timeShiftConfig_zero, sq]
      rfl
    rw [hC0_shift]
    unfold wilsonExpectation restPair
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    have hG0_pair := linkReflect_real_integral_eq_pairIntegral heven hM2
      (G := fun U => (Otilde (timeShiftConfig 1 U)) ^ 2 * boltzmannWeight β U)
      (((hOtilde_cont.comp (continuous_timeShiftConfig 1)).pow 2).mul
        (continuous_boltzmannWeight β))
      (fun g U => by
        dsimp only [Otilde]
        unfold boltzmannWeight
        rw [timeShiftConfig_gaugeTransform, hO_gauge, wilsonAction_gaugeTransform])
    rw [hG0_pair]
    refine integral_mono
      (((((hOtilde_cont.comp ((continuous_timeShiftConfig 1).comp
        (continuous_pairLinkCfg heven hM2))).pow 2).mul
        ((continuous_boltzmannWeight β).comp
          (continuous_pairLinkCfg heven hM2)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (((continuous_restKernel heven hM2 S β).mul
        (continuous_const.mul ((hH_cont.pow 2).comp continuous_fst))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun ⟨uP, vP⟩ => ?_
    dsimp only
    rw [hH_pair uP vP, one_mul, mul_comm ((H uP) ^ 2)]
    exact mul_le_mul_of_nonneg_right (restKernel_bounds hN heven hM2 S hβ uP vP).1 (sq_nonneg _)
  · -- Lower bound on `C_O(1)` by localized `n = 0` and `n = 4` non-negative series terms
    have hC1_eq :
        sliceConnectedCorrelator N L β O 1 =
          (∫ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
            boltzmannWeight β (pairLinkCfg heven hM2 q.1 q.2) * (H q.2 * H q.1)
            ∂(μP.prod μP)) / partitionFunction N L β := by
      have hcorr := wilsonExpectationC_linkReflect_shifted_eq_correlator heven β hO 0 0
      rw [show 0 + 0 + 1 = 1 by omega] at hcorr
      have h1 : (((0 + 1 : ℕ) : ZMod (L 0))) = 1 := by norm_num
      simp_rw [h1] at hcorr
      have hpt : (fun U : GaugeConfig N L =>
          (((O (timeShiftConfig 1 (linkReflectConfig U)) -
              wilsonExpectation N L β O : ℝ) : ℂ)) *
          (((O (timeShiftConfig 1 U) -
              wilsonExpectation N L β O : ℝ) : ℂ))) =
          fun U =>
            (((Otilde (timeShiftConfig 1 (linkReflectConfig U)) *
                Otilde (timeShiftConfig 1 U) : ℝ)) : ℂ) := by
        funext U; dsimp only [Otilde]; push_cast; rfl
      rw [hpt, wilsonExpectationC_ofReal] at hcorr
      have hreal := Complex.ofReal_injective hcorr
      rw [← hreal]
      unfold wilsonExpectation
      apply congrArg (· / partitionFunction N L β)
      have hG1_pair := linkReflect_real_integral_eq_pairIntegral heven hM2
        (G := fun U =>
          (Otilde (timeShiftConfig 1 (linkReflectConfig U)) *
            Otilde (timeShiftConfig 1 U)) * boltzmannWeight β U)
        (((hOtilde_cont.comp ((continuous_timeShiftConfig 1).comp continuous_linkReflectConfig)).mul
          (hOtilde_cont.comp (continuous_timeShiftConfig 1))).mul
          (continuous_boltzmannWeight β))
        (fun g U => by
          dsimp only [Otilde]
          unfold boltzmannWeight
          rw [wilsonAction_gaugeTransform, linkReflectConfig_gaugeTransform,
            timeShiftConfig_gaugeTransform, timeShiftConfig_gaugeTransform, hO_gauge, hO_gauge])
      rw [hG1_pair]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨uP, vP⟩ => ?_)
      dsimp only
      rw [linkReflectConfig_pairLinkCfg, hH_pair vP uP, hH_pair uP vP, mul_comm]
    rw [hC1_eq]
    have hker_cont := continuous_restKernel (N := N) heven hM2 S β
    have hX_cont := continuous_linkCrossSubSum (N := N) heven hM2 S β
    let c0 : ℝ := Real.exp (-(β * (S.card : ℝ)))
    have hbw_eq : ∀ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
        boltzmannWeight β (pairLinkCfg heven hM2 q.1 q.2) * (H q.2 * H q.1) =
          c0 * (Real.exp (linkCrossSubSum heven hM2 S β q.1 q.2) *
            (restKernel heven hM2 S β q.1 q.2 * (H q.2 * H q.1))) := by
      intro ⟨uP, vP⟩
      unfold boltzmannWeight restKernel
      rw [wilsonAction_pairLinkCfg_eq_rest_add_sub heven hM2 S β uP vP]
      dsimp only [actionCrossSub, c0]
      have hexp :
          Real.exp (-(actionRestSub heven hM2 S β uP vP +
              (β * (S.card : ℝ) - linkCrossSubSum heven hM2 S β uP vP))) =
            Real.exp (-(β * (S.card : ℝ))) *
              Real.exp (linkCrossSubSum heven hM2 S β uP vP) *
              Real.exp (-actionRestSub heven hM2 S β uP vP) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      rw [hexp]
      ring
    let baseQ : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℝ := fun q =>
      restKernel heven hM2 S β q.1 q.2 * (H q.2 * H q.1)
    have hbaseQ_cont : Continuous baseQ :=
      hker_cont.mul ((hH_cont.comp continuous_snd).mul (hH_cont.comp continuous_fst))
    let SK : ℕ → (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℝ := fun K q =>
      (∑ n ∈ Finset.range K, (linkCrossSubSum heven hM2 S β q.1 q.2) ^ n / (n.factorial : ℝ)) *
        baseQ q
    have hSK_cont : ∀ K : ℕ, Continuous (SK K) := fun K =>
      (continuous_finsetSum _ fun n _ => (hX_cont.pow n).div_const _).mul hbaseQ_cont
    obtain ⟨M_Q, hMQ⟩ : ∃ M_Q : ℝ, ∀ q, |baseQ q| ≤ M_Q :=
      IsCompact.exists_bound_of_continuousOn isCompact_univ hbaseQ_cont.continuousOn
        |> fun ⟨C, hC⟩ => ⟨max C 0, fun q => le_trans (hC q (Set.mem_univ _)) (le_max_left _ _)⟩
    let M_X : ℝ := (|β| / (N : ℝ)) * (Fintype.card (SubCrossEntryIdx N M L S) : ℝ)
    have hX_le : ∀ q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N),
        |linkCrossSubSum heven hM2 S β q.1 q.2| ≤ M_X := by
      intro ⟨uP, vP⟩
      dsimp only [linkCrossSubSum, M_X]
      have habsN : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
      rw [abs_mul, abs_div, habsN]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (abs_nonneg β) (Nat.cast_nonneg N))
      calc
        |∑ α : SubCrossEntryIdx N M L S,
            subCrossEntryFn heven hM2 α uP * subCrossEntryFn heven hM2 α vP|
            ≤ ∑ α : SubCrossEntryIdx N M L S,
                |subCrossEntryFn heven hM2 α uP * subCrossEntryFn heven hM2 α vP| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _α : SubCrossEntryIdx N M L S, (1 : ℝ) := by
              refine Finset.sum_le_sum fun α _ => ?_
              rw [abs_mul]
              have h1 := abs_subCrossEntryFn_le_one heven hM2 α uP
              have h2 := abs_subCrossEntryFn_le_one heven hM2 α vP
              nlinarith [abs_nonneg (subCrossEntryFn heven hM2 α uP),
                abs_nonneg (subCrossEntryFn heven hM2 α vP)]
        _ = (Fintype.card (SubCrossEntryIdx N M L S) : ℝ) := by simp
    let bound : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℝ :=
      fun _ => Real.exp M_X * M_Q
    have hSK_bound : ∀ K : ℕ, ∀ᵐ q ∂(μP.prod μP), ‖SK K q‖ ≤ bound q := by
      intro K
      refine Filter.Eventually.of_forall fun q => ?_
      dsimp only [SK, bound]
      rw [Real.norm_eq_abs, abs_mul]
      have hsum_le :
          |∑ n ∈ Finset.range K,
            (linkCrossSubSum heven hM2 S β q.1 q.2) ^ n / (n.factorial : ℝ)| ≤ Real.exp M_X := by
        calc
          |∑ n ∈ Finset.range K,
              (linkCrossSubSum heven hM2 S β q.1 q.2) ^ n / (n.factorial : ℝ)|
              ≤ ∑ n ∈ Finset.range K,
                  |(linkCrossSubSum heven hM2 S β q.1 q.2) ^ n / (n.factorial : ℝ)| :=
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
      exact mul_le_mul hsum_le (hMQ q) (abs_nonneg _) (le_of_lt (Real.exp_pos M_X))
    have hSK_lim : ∀ᵐ q ∂(μP.prod μP),
        Tendsto (fun K => SK K q) atTop
          (nhds (Real.exp (linkCrossSubSum heven hM2 S β q.1 q.2) * baseQ q)) := by
      refine Filter.Eventually.of_forall fun q => ?_
      have hexp_hasSum :
          HasSum (fun n : ℕ => (linkCrossSubSum heven hM2 S β q.1 q.2) ^ n / (n.factorial : ℝ))
            (Real.exp (linkCrossSubSum heven hM2 S β q.1 q.2)) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp (linkCrossSubSum heven hM2 S β q.1 q.2)
      exact hexp_hasSum.tendsto_sum_nat.mul_const _
    have hdom := tendsto_integral_of_dominated_convergence bound
      (fun K => (hSK_cont K).aestronglyMeasurable)
      (integrable_const _) hSK_bound hSK_lim
    let seriesTerm : ℕ → ℝ := fun n =>
      ((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) *
        ∑ f : (Fin n → SubCrossEntryIdx N M L S),
          restPair heven hM2 S β
            (fun uP => (∏ m : Fin n, subCrossEntryFn heven hM2 (f m) uP) * H uP)
            (fun uP => (∏ m : Fin n, subCrossEntryFn heven hM2 (f m) uP) * H uP)
    have hSK_int : ∀ K : ℕ,
        (c0 * ∫ q, SK K q ∂(μP.prod μP)) / partitionFunction N L β =
          c0 * ∑ n ∈ Finset.range K, seriesTerm n := by
      intro K
      let term : ℕ → (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) → ℝ := fun n q =>
        ((linkCrossSubSum heven hM2 S β q.1 q.2) ^ n / (n.factorial : ℝ)) * baseQ q
      have hSK_sum : SK K = fun q => ∑ n ∈ Finset.range K, term n q := by
        funext q; dsimp only [SK, term]; rw [Finset.sum_mul]
      rw [hSK_sum, integral_finsetSum _ (fun n _ => by
        have hc : Continuous (term n) := ((hX_cont.pow n).div_const _).mul hbaseQ_cont
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        mul_div_assoc, Finset.sum_div]
      refine congrArg (c0 * ·) (Finset.sum_congr rfl fun n _ => ?_)
      have hterm_eq : ∀ q, term n q =
          ((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) *
            ∑ f : (Fin n → SubCrossEntryIdx N M L S),
              restKernel heven hM2 S β q.1 q.2 *
                (((∏ m : Fin n, subCrossEntryFn heven hM2 (f m) q.2) * H q.2) *
                  ((∏ m : Fin n, subCrossEntryFn heven hM2 (f m) q.1) * H q.1)) := by
        intro ⟨uP, vP⟩
        dsimp only [term, linkCrossSubSum, baseQ]
        have hreal :
            (((β / (N : ℝ)) * ∑ α : SubCrossEntryIdx N M L S,
                subCrossEntryFn heven hM2 α uP * subCrossEntryFn heven hM2 α vP) ^ n /
              (n.factorial : ℝ)) =
            ((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) *
              ∑ f : (Fin n → SubCrossEntryIdx N M L S),
                (∏ m : Fin n, subCrossEntryFn heven hM2 (f m) uP) *
                  (∏ m : Fin n, subCrossEntryFn heven hM2 (f m) vP) := by
          rw [mul_pow, Fintype.sum_pow, mul_div_right_comm]
          refine congrArg (_ * ·) (Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib)
        rw [hreal, mul_assoc, Finset.sum_mul]
        refine congrArg (((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) * ·)
          (Finset.sum_congr rfl fun f _ => by ring)
      simp_rw [hterm_eq, integral_const_mul]
      rw [mul_div_assoc]
      refine congrArg (((β / (N : ℝ)) ^ n / (n.factorial : ℝ)) * ·) ?_
      rw [integral_finsetSum _ (fun f _ => by
        have hφH : Continuous (fun uP =>
            (∏ m : Fin n, subCrossEntryFn heven hM2 (f m) uP) * H uP) :=
          (continuous_finsetProd _ fun m _ =>
            continuous_subCrossEntryFn heven hM2 (f m)).mul hH_cont
        have hc : Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
            restKernel heven hM2 S β q.1 q.2 *
              (((∏ m : Fin n, subCrossEntryFn heven hM2 (f m) q.2) * H q.2) *
                ((∏ m : Fin n, subCrossEntryFn heven hM2 (f m) q.1) * H q.1))) :=
          hker_cont.mul ((hφH.comp continuous_snd).mul (hφH.comp continuous_fst))
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        Finset.sum_div]
      rfl
    have hseries_lim :
        Tendsto (fun K : ℕ => c0 * ∑ n ∈ Finset.range K, seriesTerm n) atTop
          (nhds ((∫ q, boltzmannWeight β (pairLinkCfg heven hM2 q.1 q.2) * (H q.2 * H q.1)
            ∂(μP.prod μP)) / partitionFunction N L β)) := by
      have h1 : Tendsto (fun K : ℕ => (c0 * ∫ q, SK K q ∂(μP.prod μP)) / partitionFunction N L β)
          atTop
          (nhds ((c0 * ∫ q, Real.exp (linkCrossSubSum heven hM2 S β q.1 q.2) * baseQ q
            ∂(μP.prod μP)) / partitionFunction N L β)) :=
        (hdom.const_mul c0).div_const (partitionFunction N L β)
      simp_rw [hSK_int] at h1
      have hbw_int :
          (∫ q, boltzmannWeight β (pairLinkCfg heven hM2 q.1 q.2) * (H q.2 * H q.1)
            ∂(μP.prod μP)) =
          c0 * ∫ q, Real.exp (linkCrossSubSum heven hM2 S β q.1 q.2) * baseQ q ∂(μP.prod μP) := by
        simp_rw [hbw_eq]; exact integral_const_mul c0 _
      rwa [← hbw_int] at h1
    have hterm_nn : ∀ n : ℕ, 0 ≤ seriesTerm n := by
      intro n
      dsimp only [seriesTerm]
      refine mul_nonneg
        (div_nonneg (pow_nonneg (div_nonneg hβ (Nat.cast_nonneg N)) n) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun f _ => restPair_self_nonneg heven hM2 S hβ
          ((continuous_finsetProd _ fun m _ =>
            continuous_subCrossEntryFn heven hM2 (f m)).mul hH_cont))
    have hterm0 : seriesTerm 0 = restPair heven hM2 S β H H := by
      dsimp only [seriesTerm]
      have huniv : (Finset.univ : Finset (Fin 0 → SubCrossEntryIdx N M L S)) = {Fin.elim0} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i
        exact Fin.elim0 i
      rw [huniv, Finset.sum_singleton]
      simp [one_mul]
    have hterm4 : seriesTerm 4 =
        ((β / (N : ℝ)) ^ 4 / 24) *
          ∑ f : (Fin 4 → SubCrossEntryIdx N M L S),
            restPair heven hM2 S β
              (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (f m) uP) * H uP)
              (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (f m) uP) * H uP) := by
      dsimp only [seriesTerm]
      have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hfac]
    refine ge_of_tendsto hseries_lim ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with K hK
    dsimp only [c0]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
    rw [← hterm0, ← hterm4]
    have hsub : ({0, 4} : Finset ℕ) ⊆ Finset.range K := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [Finset.mem_range]
      rcases hm with rfl | rfl <;> omega
    have hpair : ∑ m ∈ ({0, 4} : Finset ℕ), seriesTerm m = seriesTerm 0 + seriesTerm 4 :=
      Finset.sum_pair (by decide : (0 : ℕ) ≠ 4)
    rw [← hpair]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hterm_nn m

/-- **General 4D-Volume-Uniform All-Coupling (`β > 0`) Unit-Step Positive-Time Lower Bound for Finite Zero-Slice Spatial Plaquette Averages**:
For any nonempty finite family `p : ι → Plaquette4D L` of zero-slice spatial plaquettes
(`(p r).1.1 0 = 0` and `(p r).1.2.1 ≠ 0`) on an even-time 4D periodic torus (`L 0 = 2 * M`, `2 ≤ M`)
at coupling `0 < β` and `1 ≤ N`, the normalized average
`O(U) = (∑ r : ι, Re Tr(U_{p r})) / (|ι| * N)` satisfies
`(C_O(0))² ≤ e^{12 |ι| β} (2 + 768 N⁶ / β⁴) C_O(1)`
with constants completely independent of the 4D torus dimensions `L 0, L 1, L 2, L 3`. -/
theorem plaquetteAvg_correlator_zero_sq_le_one {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 < β) {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ι → Plaquette4D L) (hp0 : ∀ r, (p r).1.1 0 = 0) (hpμ : ∀ r, (p r).1.2.1 ≠ 0) :
    let O : GaugeConfig N L → ℝ := fun U =>
      (∑ r : ι, (plaquetteHolonomy U (p r)).1.trace.re) /
        ((Fintype.card ι : ℝ) * (N : ℝ))
    (sliceConnectedCorrelator N L β O 0) ^ 2 ≤
      Real.exp (12 * (Fintype.card ι : ℝ) * β) *
        (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) *
        sliceConnectedCorrelator N L β O 1 := by
  classical
  have hβ_nn : 0 ≤ β := le_of_lt hβ
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 := ne_of_gt hcard_pos
  let O : GaugeConfig N L → ℝ := fun U =>
    (∑ r : ι, (plaquetteHolonomy U (p r)).1.trace.re) / ((Fintype.card ι : ℝ) * (N : ℝ))
  have hO_cont : Continuous O :=
    (continuous_finsetSum _ fun r _ =>
      Complex.continuous_re.comp (((continuous_plaquetteHolonomy (p r)).subtype_val).matrix_trace)).div_const _
  have hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U := by
    intro g U
    dsimp only [O]
    refine congrArg (· / ((Fintype.card ι : ℝ) * (N : ℝ))) (Finset.sum_congr rfl fun r _ => ?_)
    rw [trace_plaquetteHolonomy_gaugeTransform]
  have hO_zero : IsZeroSliceSpatialObservable O := by
    intro U₁ U₂ heq
    dsimp only [O]
    refine congrArg (· / ((Fintype.card ι : ℝ) * (N : ℝ))) (Finset.sum_congr rfl fun r _ => ?_)
    rcases hr : p r with ⟨⟨y, μ, ν⟩, hlt⟩
    have hy0 : y 0 = 0 := by simpa [hr] using hp0 r
    have hμ0 : μ ≠ 0 := by simpa [hr] using hpμ r
    have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
    have h1 : U₁ (y, μ) = U₂ (y, μ) := heq _ hμ0 hy0
    have h2 : U₁ (shiftSite y μ, ν) = U₂ (shiftSite y μ, ν) :=
      heq _ hν0 (by simp [shiftSite, Function.update_of_ne (Ne.symm hμ0), hy0])
    have h3 : U₁ (shiftSite y ν, μ) = U₂ (shiftSite y ν, μ) :=
      heq _ hμ0 (by simp [shiftSite, Function.update_of_ne (Ne.symm hν0), hy0])
    have h4 : U₁ (y, ν) = U₂ (y, ν) := heq _ hν0 hy0
    unfold plaquetteHolonomy
    dsimp only
    rw [h1, h2, h3, h4]
  -- Build localized crossing-plaquette set `S` (`S.card ≤ 4 * card ι`)
  have hν_ne0 : ∀ r : ι, (p r).1.2.2 ≠ 0 := fun r =>
    ne_of_gt (lt_of_le_of_lt (Fin.zero_le (p r).1.2.1) (p r).2)
  have hsyμ_zero : ∀ r : ι, (shiftSite (p r).1.1 (p r).1.2.1) 0 = 0 := fun r => by
    unfold shiftSite
    rw [Function.update_of_ne (Ne.symm (hpμ r))]
    exact hp0 r
  have hsyν_zero : ∀ r : ι, (shiftSite (p r).1.1 (p r).1.2.2) 0 = 0 := fun r => by
    unfold shiftSite
    rw [Function.update_of_ne (Ne.symm (hν_ne0 r))]
    exact hp0 r
  let pc0Of : ι → CrossingPlaqSub M L := fun r =>
    pcOfZeroSliceLink M (p r).1.1 (hp0 r) (hpμ r)
  let pc1Of : ι → CrossingPlaqSub M L := fun r =>
    pcOfZeroSliceLink M (shiftSite (p r).1.1 (p r).1.2.1) (hsyμ_zero r) (hν_ne0 r)
  let pc2Of : ι → CrossingPlaqSub M L := fun r =>
    pcOfZeroSliceLink M (shiftSite (p r).1.1 (p r).1.2.2) (hsyν_zero r) (hpμ r)
  let pc3Of : ι → CrossingPlaqSub M L := fun r =>
    pcOfZeroSliceLink M (p r).1.1 (hp0 r) (hν_ne0 r)
  let pcSet : ι → Finset (CrossingPlaqSub M L) := fun r =>
    {pc0Of r, pc1Of r, pc2Of r, pc3Of r}
  let S : Finset (CrossingPlaqSub M L) := Finset.univ.biUnion pcSet
  have hS_card : S.card ≤ 4 * Fintype.card ι := by
    calc
      S.card ≤ ∑ r : ι, (pcSet r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r : ι, 4 := by
            refine Finset.sum_le_sum fun r _ => ?_
            dsimp only [pcSet]
            exact le_trans (Finset.card_insert_le _ _)
              (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
                (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _)
                  (by simp)) 1)) 1)
      _ = 4 * Fintype.card ι := by simp [mul_comm]
  set μO : ℝ := wilsonExpectation N L β O
  have habs_μO : |μO| ≤ 1 := by
    have hO_bd : ∀ U : GaugeConfig N L, -1 ≤ O U ∧ O U ≤ 1 := by
      intro U
      have habs : |O U| ≤ 1 := by
        dsimp only [O]
        rw [abs_div, abs_of_pos (mul_pos hcard_pos hNr_pos),
          div_le_one (mul_pos hcard_pos hNr_pos)]
        calc
          |∑ r : ι, (plaquetteHolonomy U (p r)).1.trace.re|
              ≤ ∑ r : ι, |(plaquetteHolonomy U (p r)).1.trace.re| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : ι, (N : ℝ) :=
                Finset.sum_le_sum fun r _ =>
                  abs_re_trace_le_dim_of_mem_unitaryGroup
                    ((Matrix.mem_specialUnitaryGroup_iff.mp
                      (plaquetteHolonomy U (p r)).2).1)
          _ = (Fintype.card ι : ℝ) * (N : ℝ) := by simp
      exact abs_le.mp habs
    have hZ_pos := partitionFunction_pos N L β
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 : (-1 : ℝ) = wilsonExpectation N L β (fun _ => (-1 : ℝ)) :=
        (wilsonExpectation_const β (-1)).symm
      rw [h1]
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      refine integral_mono
        ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hO_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (hO_bd U).1 (le_of_lt (boltzmannWeight_pos β U))
    · have h1 : (1 : ℝ) = wilsonExpectation N L β (fun _ => (1 : ℝ)) :=
        (wilsonExpectation_const β 1).symm
      rw [h1]
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      refine integral_mono
        ((hO_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (hO_bd U).2 (le_of_lt (boltzmannWeight_pos β U))
  let O1 : (LinkPosSub M L → SUN N) → ℝ := fun uP =>
    O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
  have hO1_cont : Continuous O1 :=
    hO_cont.comp ((continuous_timeShiftConfig 1).comp (continuous_pairLinkCfg_one heven hM2))
  let H : (LinkPosSub M L → SUN N) → ℝ := fun uP => O1 uP - μO
  have hH_cont : Continuous H := hO1_cont.sub continuous_const
  have hloc := correlator_zero_and_one_localized_bounds hN heven hM2 S hβ_nn hO_zero hO_gauge hO_cont
  dsimp only at hloc
  have h11_le : restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 1) ≤
      Real.exp (2 * β * (S.card : ℝ)) :=
    restPair_one_one_le hN heven hM2 S hβ_nn
  -- Decompose `restPair S β 1 (H^2) = restPair S β 1 (O1 * H) - μO * restPair S β 1 H`
  have hH2_split :
      restPair heven hM2 S β (fun _ => 1) (fun uP => (H uP) ^ 2) =
        restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP) -
          μO * restPair heven hM2 S β (fun _ => 1) H := by
    let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
    have hker_cont := continuous_restKernel (N := N) heven hM2 S β
    have hi1 : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        restKernel heven hM2 S β q.1 q.2 * (1 * (O1 q.1 * H q.1))) (μP.prod μP) :=
      (hker_cont.mul (continuous_const.mul
        ((hO1_cont.mul hH_cont).comp continuous_fst))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        μO * (restKernel heven hM2 S β q.1 q.2 * (1 * H q.1))) (μP.prod μP) :=
      (continuous_const.mul (hker_cont.mul
        (continuous_const.mul (hH_cont.comp continuous_fst)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt :
        (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          restKernel heven hM2 S β q.1 q.2 * (1 * (H q.1) ^ 2)) =
        fun q =>
          restKernel heven hM2 S β q.1 q.2 * (1 * (O1 q.1 * H q.1)) -
            μO * (restKernel heven hM2 S β q.1 q.2 * (1 * H q.1)) := by
      funext q; dsimp only [H]; ring
    change (∫ q, restKernel heven hM2 S β q.1 q.2 * (1 * (H q.1) ^ 2) ∂(μP.prod μP)) /
        partitionFunction N L β =
      (∫ q, restKernel heven hM2 S β q.1 q.2 * (1 * (O1 q.1 * H q.1)) ∂(μP.prod μP)) /
        partitionFunction N L β -
      μO * ((∫ q, restKernel heven hM2 S β q.1 q.2 * (1 * H q.1) ∂(μP.prod μP)) /
        partitionFunction N L β)
    rw [hpt, integral_sub hi1 hi2, integral_const_mul, sub_div, mul_div_assoc]
  -- Bound `(restPair S β 1 H)^2`
  have h1H_sq :
      (restPair heven hM2 S β (fun _ => 1) H) ^ 2 ≤
        Real.exp (2 * β * (S.card : ℝ)) * restPair heven hM2 S β H H :=
    le_trans (restPair_cauchy_schwarz heven hM2 S hβ_nn continuous_const hH_cont)
      (mul_le_mul_of_nonneg_right h11_le (restPair_self_nonneg heven hM2 S hβ_nn hH_cont))
  -- Bound `(restPair S β 1 (O1 * H))^2` via 4-mode expansion of each `p r`
  let modeSum4 : ℝ :=
    ∑ f : (Fin 4 → SubCrossEntryIdx N M L S),
      restPair heven hM2 S β
        (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (f m) uP) * H uP)
        (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (f m) uP) * H uP)
  have hmodeSum4_nn : 0 ≤ modeSum4 :=
    Finset.sum_nonneg fun f _ => restPair_self_nonneg heven hM2 S hβ_nn
      ((continuous_finsetProd _ fun m _ => continuous_subCrossEntryFn heven hM2 (f m)).mul hH_cont)
  let P1 : ι → (LinkPosSub M L → SUN N) → ℝ := fun r uP =>
    (plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
      (p r)).1.trace.re / (N : ℝ)
  have hP1_cont : ∀ r : ι, Continuous (P1 r) := fun r =>
    (Complex.continuous_re.comp
      ((((continuous_plaquetteHolonomy (p r)).comp
        ((continuous_timeShiftConfig 1).comp
          (continuous_pairLinkCfg_one heven hM2))).subtype_val).matrix_trace)).div_const _
  have hP1_bound : ∀ r : ι,
      (restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2 ≤
        16 * (N : ℝ) ^ 2 * Real.exp (2 * β * (S.card : ℝ)) * modeSum4 := by
    intro r
    have hmem_pcSet : pcSet r ⊆ S := Finset.subset_biUnion_of_mem pcSet (Finset.mem_univ r)
    have hpc0 : pc0Of r ∈ S := hmem_pcSet (by dsimp [pcSet]; simp)
    have hpc1 : pc1Of r ∈ S := hmem_pcSet (by dsimp [pcSet]; simp)
    have hpc2 : pc2Of r ∈ S := hmem_pcSet (by dsimp [pcSet]; simp)
    have hpc3 : pc3Of r ∈ S := hmem_pcSet (by dsimp [pcSet]; simp)
    let Idx4 := Fin N × Fin N × Fin N × Fin N × (Fin 4 → Fin 2)
    let mkSub : Idx4 → (Fin 4 → SubCrossEntryIdx N M L S) := fun q m =>
      match m with
      | 0 => (⟨pc0Of r, hpc0⟩, q.1, q.2.2.2.1, q.2.2.2.2 0)
      | 1 => (⟨pc1Of r, hpc1⟩, q.2.2.2.1, q.2.2.1, q.2.2.2.2 1)
      | 2 => (⟨pc2Of r, hpc2⟩, q.2.1, q.2.2.1, q.2.2.2.2 2)
      | 3 => (⟨pc3Of r, hpc3⟩, q.1, q.2.1, q.2.2.2.2 3)
    have hmkSub_inj : Function.Injective mkSub := by
      rintro ⟨a₁, d₁, c₁, b₁, s₁⟩ ⟨a₂, d₂, c₂, b₂, s₂⟩ heq
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      have h2 := congrFun heq 2
      have h3 := congrFun heq 3
      dsimp only [mkSub] at h0 h1 h2 h3
      simp only [Prod.mk.injEq] at h0 h1 h2 h3
      have hs : s₁ = s₂ := by
        funext m
        fin_cases m
        · exact h0.2.2.2
        · exact h1.2.2.2
        · exact h2.2.2.2
        · exact h3.2.2.2
      rw [h0.2.1, h2.2.1, h1.2.2.1, h0.2.2.1, hs]
    have hP1_expand : ∀ uP : LinkPosSub M L → SUN N,
        P1 r uP * H uP =
          ∑ q : Idx4,
            (coeff4 q.2.2.2.2 / (N : ℝ)) *
              ((∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) uP) * H uP) := by
      intro uP
      dsimp only [P1]
      have htr :
          (plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
            (p r)).1.trace.re =
          ∑ q : Idx4, coeff4 q.2.2.2.2 *
            ∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) uP := by
        have hhol_eq :
            plaquetteHolonomy (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) (p r) =
              uP (crossPosLink heven hM2 (pc0Of r)) *
                uP (crossPosLink heven hM2 (pc1Of r)) *
                (uP (crossPosLink heven hM2 (pc2Of r)))⁻¹ *
                (uP (crossPosLink heven hM2 (pc3Of r)))⁻¹ := by
          unfold plaquetteHolonomy
          dsimp only [pc0Of, pc1Of, pc2Of, pc3Of]
          rw [shifted_pairLinkCfg_zeroSliceLink heven hM2 uP (p r).1.1 (hp0 r) (hpμ r),
            shifted_pairLinkCfg_zeroSliceLink heven hM2 uP (shiftSite (p r).1.1 (p r).1.2.1)
              (hsyμ_zero r) (hν_ne0 r),
            shifted_pairLinkCfg_zeroSliceLink heven hM2 uP (shiftSite (p r).1.1 (p r).1.2.2)
              (hsyν_zero r) (hpμ r),
            shifted_pairLinkCfg_zeroSliceLink heven hM2 uP (p r).1.1 (hp0 r) (hν_ne0 r)]
        rw [hhol_eq, trace_re_four_sun_eq_sum]
        dsimp only [Idx4]
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun d _ =>
            Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun s _ => ?_
        rw [Fin.prod_univ_four]
        rfl
      rw [htr, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => by ring
    let aTerm : Idx4 → ℝ := fun q =>
      restPair heven hM2 S β (fun _ => 1)
        (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) uP) * H uP)
    have hlin :
        restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP) =
          ∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) * aTerm q := by
      unfold restPair
      have hker_cont := continuous_restKernel (N := N) heven hM2 S β
      have hpt :
          (fun qp : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
            restKernel heven hM2 S β qp.1 qp.2 * (1 * (P1 r qp.1 * H qp.1))) =
          fun qp => ∑ q : Idx4,
            (coeff4 q.2.2.2.2 / (N : ℝ)) *
              (restKernel heven hM2 S β qp.1 qp.2 *
                (1 * ((∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) qp.1) * H qp.1))) := by
        funext qp
        rw [hP1_expand qp.1, mul_comm (1 : ℝ), mul_one, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hpt,
        integral_finsetSum _ (fun q _ => by
          have hφH : Continuous (fun uP =>
              (∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) uP) * H uP) :=
            (continuous_finsetProd _ fun m _ =>
              continuous_subCrossEntryFn heven hM2 (mkSub q m)).mul hH_cont
          have hc : Continuous (fun qp : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
              (coeff4 q.2.2.2.2 / (N : ℝ)) *
                (restKernel heven hM2 S β qp.1 qp.2 *
                  (1 * ((∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) qp.1) * H qp.1)))) :=
            continuous_const.mul (hker_cont.mul (continuous_const.mul (hφH.comp continuous_fst)))
          exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_const_mul, mul_div_assoc]
      rfl
    rw [hlin]
    have hcs_idx :
        (∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) * aTerm q) ^ 2 ≤
          (∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) ^ 2) * ∑ q : Idx4, (aTerm q) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    have hcoeff_sum :
        (∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) ^ 2) ≤ 16 * (N : ℝ) ^ 2 := by
      have hcard_idx4 : (Fintype.card Idx4 : ℝ) = 16 * (N : ℝ) ^ 4 := by
        have hc : Fintype.card Idx4 = N * (N * (N * (N * 16))) := by
          dsimp only [Idx4]
          simp [Fintype.card_prod]
        rw [hc]
        push_cast
        ring
      calc
        (∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) ^ 2)
            ≤ ∑ _q : Idx4, (1 / (N : ℝ) ^ 2) := by
              refine Finset.sum_le_sum fun q _ => ?_
              rw [div_pow]
              have hc1 : (coeff4 q.2.2.2.2) ^ 2 ≤ 1 := by
                rw [← sq_abs]
                nlinarith [abs_coeff4_le_one q.2.2.2.2, abs_nonneg (coeff4 q.2.2.2.2)]
              exact div_le_div_of_nonneg_right hc1 (sq_nonneg _)
        _ = (Fintype.card Idx4 : ℝ) * (1 / (N : ℝ) ^ 2) := by simp
        _ = 16 * (N : ℝ) ^ 2 := by rw [hcard_idx4]; field_simp [hNr_ne]
    have haTerm_sum :
        (∑ q : Idx4, (aTerm q) ^ 2) ≤ Real.exp (2 * β * (S.card : ℝ)) * modeSum4 := by
      calc
        (∑ q : Idx4, (aTerm q) ^ 2)
            ≤ ∑ q : Idx4,
                Real.exp (2 * β * (S.card : ℝ)) *
                  restPair heven hM2 S β
                    (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) uP) * H uP)
                    (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) uP) * H uP) := by
              refine Finset.sum_le_sum fun q _ => ?_
              have hφH : Continuous (fun uP =>
                  (∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) uP) * H uP) :=
                (continuous_finsetProd _ fun m _ =>
                  continuous_subCrossEntryFn heven hM2 (mkSub q m)).mul hH_cont
              exact le_trans (restPair_cauchy_schwarz heven hM2 S hβ_nn continuous_const hφH)
                (mul_le_mul_of_nonneg_right h11_le (restPair_self_nonneg heven hM2 S hβ_nn hφH))
        _ = Real.exp (2 * β * (S.card : ℝ)) *
              ∑ q : Idx4,
                restPair heven hM2 S β
                  (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) uP) * H uP)
                  (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (mkSub q m) uP) * H uP) := by
              rw [← Finset.mul_sum]
        _ ≤ Real.exp (2 * β * (S.card : ℝ)) * modeSum4 := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
              let valF : (Fin 4 → SubCrossEntryIdx N M L S) → ℝ := fun f =>
                restPair heven hM2 S β
                  (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (f m) uP) * H uP)
                  (fun uP => (∏ m : Fin 4, subCrossEntryFn heven hM2 (f m) uP) * H uP)
              have himg :
                  (∑ q : Idx4, valF (mkSub q)) = ∑ f ∈ Finset.univ.image mkSub, valF f :=
                (Finset.sum_image (f := valF) (g := mkSub) (s := Finset.univ)
                  fun _ _ _ _ h => hmkSub_inj h).symm
              change (∑ q : Idx4, valF (mkSub q)) ≤ ∑ f : (Fin 4 → SubCrossEntryIdx N M L S), valF f
              rw [himg]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun f _ _ => restPair_self_nonneg heven hM2 S hβ_nn
                  ((continuous_finsetProd _ fun m _ =>
                    continuous_subCrossEntryFn heven hM2 (f m)).mul hH_cont)
    calc
      (∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) * aTerm q) ^ 2
          ≤ (∑ q : Idx4, (coeff4 q.2.2.2.2 / (N : ℝ)) ^ 2) * ∑ q : Idx4, (aTerm q) ^ 2 := hcs_idx
      _ ≤ (16 * (N : ℝ) ^ 2) * (Real.exp (2 * β * (S.card : ℝ)) * modeSum4) :=
            mul_le_mul hcoeff_sum haTerm_sum
              (Finset.sum_nonneg fun q _ => sq_nonneg _) (by positivity)
      _ = 16 * (N : ℝ) ^ 2 * Real.exp (2 * β * (S.card : ℝ)) * modeSum4 := by ring
  -- Average `P1 r` over `r : ι` to bound `(restPair S β 1 (O1 * H))^2`
  have hO1_avg :
      restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP) =
        (∑ r : ι, restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) /
          (Fintype.card ι : ℝ) := by
    unfold restPair
    dsimp only
    have hker_cont := continuous_restKernel (N := N) heven hM2 S β
    have hO1_eq : ∀ uP : LinkPosSub M L → SUN N,
        O1 uP = ((Fintype.card ι : ℝ))⁻¹ * ∑ r : ι, P1 r uP := by
      intro uP
      dsimp only [O1, O, P1]
      rw [← Finset.sum_div, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    have hpt :
        (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
          restKernel heven hM2 S β q.1 q.2 * (1 * (O1 q.1 * H q.1))) =
        fun q => ((Fintype.card ι : ℝ))⁻¹ *
          ∑ r : ι, restKernel heven hM2 S β q.1 q.2 * (1 * (P1 r q.1 * H q.1)) := by
      funext q
      rw [hO1_eq q.1]
      have hsum_mul :
          restKernel heven hM2 S β q.1 q.2 *
            (1 * ((((Fintype.card ι : ℝ))⁻¹ * ∑ r : ι, P1 r q.1) * H q.1)) =
          ((Fintype.card ι : ℝ))⁻¹ *
            ((∑ r : ι, P1 r q.1) * (restKernel heven hM2 S β q.1 q.2 * H q.1)) := by
        ring
      rw [hsum_mul, Finset.sum_mul]
      refine congrArg (((Fintype.card ι : ℝ))⁻¹ * ·) (Finset.sum_congr rfl fun r _ => by ring)
    rw [hpt, integral_const_mul,
      integral_finsetSum _ (fun r _ => by
        have hc : Continuous (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
            restKernel heven hM2 S β q.1 q.2 * (1 * (P1 r q.1 * H q.1))) :=
          hker_cont.mul (continuous_const.mul (((hP1_cont r).mul hH_cont).comp continuous_fst))
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      ← Finset.sum_div, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hO1H_sq :
      (restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)) ^ 2 ≤
        16 * (N : ℝ) ^ 2 * Real.exp (2 * β * (S.card : ℝ)) * modeSum4 := by
    rw [hO1_avg, div_pow]
    have hcs_r :
        (∑ r : ι, 1 * restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2 ≤
          (∑ _r : ι, (1 : ℝ) ^ 2) *
            ∑ r : ι, (restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs_r
    have hsum_r :
        ∑ r : ι, (restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2 ≤
          (Fintype.card ι : ℝ) *
            (16 * (N : ℝ) ^ 2 * Real.exp (2 * β * (S.card : ℝ)) * modeSum4) := by
      calc
        ∑ r : ι, (restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2
            ≤ ∑ _r : ι, (16 * (N : ℝ) ^ 2 * Real.exp (2 * β * (S.card : ℝ)) * modeSum4) :=
              Finset.sum_le_sum fun r _ => hP1_bound r
        _ = (Fintype.card ι : ℝ) *
              (16 * (N : ℝ) ^ 2 * Real.exp (2 * β * (S.card : ℝ)) * modeSum4) := by simp
    rw [div_le_iff₀ (sq_pos_of_pos hcard_pos)]
    calc
      (∑ r : ι, restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2
          ≤ (Fintype.card ι : ℝ) *
              ∑ r : ι, (restPair heven hM2 S β (fun _ => 1) (fun uP => P1 r uP * H uP)) ^ 2 := hcs_r
      _ ≤ (Fintype.card ι : ℝ) *
            ((Fintype.card ι : ℝ) *
              (16 * (N : ℝ) ^ 2 * Real.exp (2 * β * (S.card : ℝ)) * modeSum4)) :=
            mul_le_mul_of_nonneg_left hsum_r (le_of_lt hcard_pos)
      _ = (16 * (N : ℝ) ^ 2 * Real.exp (2 * β * (S.card : ℝ)) * modeSum4) *
            (Fintype.card ι : ℝ) ^ 2 := by ring
  -- Combine `C_O(0)` upper bound and `C_O(1)` lower bound
  have hC0_nn : 0 ≤ sliceConnectedCorrelator N L β O 0 :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ_nn hO_zero hO_gauge hO_cont 0
  have hC0_sq_1 :
      (sliceConnectedCorrelator N L β O 0) ^ 2 ≤
        2 * (restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)) ^ 2 +
          2 * (restPair heven hM2 S β (fun _ => 1) H) ^ 2 := by
    have hle : sliceConnectedCorrelator N L β O 0 ≤
        |restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)| +
          |restPair heven hM2 S β (fun _ => 1) H| := by
      have h1 := hloc.1
      rw [hH2_split] at h1
      have h2 :
          restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP) -
            μO * restPair heven hM2 S β (fun _ => 1) H ≤
          |restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)| +
            |μO| * |restPair heven hM2 S β (fun _ => 1) H| := by
        rw [← abs_mul]
        exact le_trans (le_abs_self _) (abs_sub _ _)
      have h3 : |μO| * |restPair heven hM2 S β (fun _ => 1) H| ≤
          1 * |restPair heven hM2 S β (fun _ => 1) H| :=
        mul_le_mul_of_nonneg_right habs_μO (abs_nonneg _)
      linarith
    have hsq1 :
        (sliceConnectedCorrelator N L β O 0) ^ 2 ≤
          (|restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)| +
            |restPair heven hM2 S β (fun _ => 1) H|) ^ 2 :=
      pow_le_pow_left₀ hC0_nn hle 2
    have hsq2 :
        (|restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)| +
          |restPair heven hM2 S β (fun _ => 1) H|) ^ 2 ≤
        2 * (restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)) ^ 2 +
          2 * (restPair heven hM2 S β (fun _ => 1) H) ^ 2 := by
      have h := sq_nonneg
        (|restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)| -
          |restPair heven hM2 S β (fun _ => 1) H|)
      have ha1 := sq_abs (restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP))
      have ha2 := sq_abs (restPair heven hM2 S β (fun _ => 1) H)
      nlinarith
    exact le_trans hsq1 hsq2
  have hHH_le : restPair heven hM2 S β H H ≤
      Real.exp (β * (S.card : ℝ)) * sliceConnectedCorrelator N L β O 1 := by
    have h2 := hloc.2
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos (β * (S.card : ℝ))))
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    have h4_nn : 0 ≤ ((β / (N : ℝ)) ^ 4 / 24) * modeSum4 :=
      mul_nonneg (by positivity) hmodeSum4_nn
    dsimp only [modeSum4] at h4_nn
    linarith
  have hmode_le : modeSum4 ≤
      (24 * (N : ℝ) ^ 4 / β ^ 4) *
        (Real.exp (β * (S.card : ℝ)) * sliceConnectedCorrelator N L β O 1) := by
    have h2 := hloc.2
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt (Real.exp_pos (β * (S.card : ℝ))))
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
    have hHH_nn := restPair_self_nonneg heven hM2 S hβ_nn hH_cont
    have hle4 : ((β / (N : ℝ)) ^ 4 / 24) * modeSum4 ≤
        Real.exp (β * (S.card : ℝ)) * sliceConnectedCorrelator N L β O 1 := by
      dsimp only [modeSum4]; linarith
    have hc_pos : 0 < (β / (N : ℝ)) ^ 4 / 24 := by positivity
    have hinv_eq : ((β / (N : ℝ)) ^ 4 / 24)⁻¹ = 24 * (N : ℝ) ^ 4 / β ^ 4 := by
      field_simp [ne_of_gt hβ, hNr_ne]
    have hm := mul_le_mul_of_nonneg_left hle4 (le_of_lt (inv_pos.mpr hc_pos))
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc_pos), one_mul, hinv_eq] at hm
  have hexp3_le : Real.exp (3 * β * (S.card : ℝ)) ≤
      Real.exp (12 * (Fintype.card ι : ℝ) * β) := by
    apply Real.exp_le_exp.mpr
    have hSc : (S.card : ℝ) ≤ 4 * (Fintype.card ι : ℝ) := by exact_mod_cast hS_card
    nlinarith
  have hC1_nn : 0 ≤ sliceConnectedCorrelator N L β O 1 :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ_nn hO_zero hO_gauge hO_cont 1
  calc
    (sliceConnectedCorrelator N L β O 0) ^ 2
        ≤ 2 * (restPair heven hM2 S β (fun _ => 1) (fun uP => O1 uP * H uP)) ^ 2 +
            2 * (restPair heven hM2 S β (fun _ => 1) H) ^ 2 := hC0_sq_1
    _ ≤ 2 * (16 * (N : ℝ) ^ 2 * Real.exp (2 * β * (S.card : ℝ)) * modeSum4) +
          2 * (Real.exp (2 * β * (S.card : ℝ)) * restPair heven hM2 S β H H) := by
          linarith [hO1H_sq, h1H_sq]
    _ ≤ 2 * (16 * (N : ℝ) ^ 2 * Real.exp (2 * β * (S.card : ℝ)) *
          ((24 * (N : ℝ) ^ 4 / β ^ 4) *
            (Real.exp (β * (S.card : ℝ)) * sliceConnectedCorrelator N L β O 1))) +
        2 * (Real.exp (2 * β * (S.card : ℝ)) *
          (Real.exp (β * (S.card : ℝ)) * sliceConnectedCorrelator N L β O 1)) := by
          have h1 : 16 * (N : ℝ) ^ 2 * Real.exp (2 * β * (S.card : ℝ)) * modeSum4 ≤
              16 * (N : ℝ) ^ 2 * Real.exp (2 * β * (S.card : ℝ)) *
                ((24 * (N : ℝ) ^ 4 / β ^ 4) *
                  (Real.exp (β * (S.card : ℝ)) * sliceConnectedCorrelator N L β O 1)) :=
            mul_le_mul_of_nonneg_left hmode_le (by positivity)
          have h2 : Real.exp (2 * β * (S.card : ℝ)) * restPair heven hM2 S β H H ≤
              Real.exp (2 * β * (S.card : ℝ)) *
                (Real.exp (β * (S.card : ℝ)) * sliceConnectedCorrelator N L β O 1) :=
            mul_le_mul_of_nonneg_left hHH_le (le_of_lt (Real.exp_pos _))
          linarith
    _ = Real.exp (3 * β * (S.card : ℝ)) *
          (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) *
          sliceConnectedCorrelator N L β O 1 := by
          have hexp_mul :
              Real.exp (2 * β * (S.card : ℝ)) * Real.exp (β * (S.card : ℝ)) =
                Real.exp (3 * β * (S.card : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
          have hrew :
              2 * (16 * (N : ℝ) ^ 2 * Real.exp (2 * β * (S.card : ℝ)) *
                ((24 * (N : ℝ) ^ 4 / β ^ 4) *
                  (Real.exp (β * (S.card : ℝ)) * sliceConnectedCorrelator N L β O 1))) +
              2 * (Real.exp (2 * β * (S.card : ℝ)) *
                (Real.exp (β * (S.card : ℝ)) * sliceConnectedCorrelator N L β O 1)) =
              (Real.exp (2 * β * (S.card : ℝ)) * Real.exp (β * (S.card : ℝ))) *
                (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) *
                sliceConnectedCorrelator N L β O 1 := by
            field_simp [ne_of_gt hβ]
            ring
          rw [hrew, hexp_mul]
    _ ≤ Real.exp (12 * (Fintype.card ι : ℝ) * β) *
          (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) *
          sliceConnectedCorrelator N L β O 1 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hexp3_le (by positivity)) hC1_nn

/-- **4D-Volume-Uniform All-Coupling (`β > 0`) Unit-Step Positive-Time Lower Bound for `zeroSliceSpatialPlaquette`**:
On **every** even-time 4D periodic torus `L` (`L 0 = 2 * M`, `2 ≤ M`) at **every** coupling `0 < β`
and `1 ≤ N`,
`(C_{P_{12}}(0))² ≤ e^{12β} (2 + 768 N⁶ / β⁴) C_{P_{12}}(1)`
with constants **completely independent of the 4D torus dimensions `L 0, L 1, L 2, L 3`**. -/
theorem zeroSliceSpatialPlaquette_correlator_zero_sq_le_one {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 < β) (x : Site4D L) :
    (sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 0) ^ 2 ≤
      Real.exp (12 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) *
        sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) 1 := by
  have h := plaquetteAvg_correlator_zero_sq_le_one (N := N) hN heven hM2 hβ
    (ι := Unit) (fun _ => zeroSlicePlaquette12 x)
    (fun _ => by simp [zeroSlicePlaquette12])
    (fun _ => by change (1 : Fin 4) ≠ 0; decide)
  dsimp only at h
  have hO_eq :
      (fun U : GaugeConfig N L =>
        (∑ _r : Unit, (plaquetteHolonomy U (zeroSlicePlaquette12 x)).1.trace.re) /
          ((Fintype.card Unit : ℝ) * (N : ℝ))) =
      zeroSliceSpatialPlaquette x := by
    funext U
    unfold zeroSliceSpatialPlaquette
    simp
  rw [hO_eq] at h
  have hcard : (Fintype.card Unit : ℝ) = 1 := by simp
  rw [hcard, mul_one] at h
  exact h

/-- **4D-Volume-Uniform All-Coupling (`β > 0`) Unit-Step Positive-Time Lower Bound for `zeroSliceCubicScalarPlaquette`**:
On **every** even-time 4D periodic torus `L` (`L 0 = 2 * M`, `2 ≤ M`) at **every** coupling `0 < β`
and `1 ≤ N`,
`(C_{P_{\mathrm{cubic}}}(0))² ≤ e^{36β} (2 + 768 N⁶ / β⁴) C_{P_{\mathrm{cubic}}}(1)`
with constants **completely independent of the 4D torus dimensions `L 0, L 1, L 2, L 3`**. -/
theorem zeroSliceCubicScalarPlaquette_correlator_zero_sq_le_one {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {β : ℝ} (hβ : 0 < β) (x : Site4D L) :
    (sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 0) ^ 2 ≤
      Real.exp (36 * β) * (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) *
        sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) 1 := by
  have : Nonempty { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨⟨(0, 1), by decide⟩⟩
  have h := plaquetteAvg_correlator_zero_sq_le_one (N := N) hN heven hM2 hβ
    (ι := { q : Fin 3 × Fin 3 // q.1 < q.2 })
    (fun q => zeroSliceSpatialPlanePlaquette x q)
    (fun q => by simp [zeroSliceSpatialPlanePlaquette])
    (fun q => Fin.succ_ne_zero q.1.1)
  dsimp only at h
  have hcard3 : (Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } : ℝ) = 3 := by
    have hc : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
    exact_mod_cast hc
  have hO_eq :
      (fun U : GaugeConfig N L =>
        (∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
          (plaquetteHolonomy U (zeroSliceSpatialPlanePlaquette x q)).1.trace.re) /
          ((Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } : ℝ) * (N : ℝ))) =
      zeroSliceCubicScalarPlaquette x := by
    funext U
    unfold zeroSliceCubicScalarPlaquette
    rw [hcard3]
  have h36 : 12 * (3 : ℝ) * β = 36 * β := by ring
  rwa [hO_eq, hcard3, h36] at h

end TruthMines.YangMills4DMassGap
