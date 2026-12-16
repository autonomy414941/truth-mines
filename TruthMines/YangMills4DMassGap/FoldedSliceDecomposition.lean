module

public import TruthMines.YangMills4DMassGap.TimeShiftAndZeroSlice

/-!
# Folded Euclidean Time-Slice Decomposition and Rung-Action Bounds on 4D Periodic Tori

Folds the periodic Euclidean time circle `ℤ / (2M)ℤ` around slice `x_0 = 0` into nested link regions
`IsPastFoldedLink M k` (`0 ≤ k < M`), partitioning all 4D plaquettes into `IsPastPlaquette M k`,
`IsRungPlaquette M k`, and `IsCompPlaquette M k` so that:
- `wilsonAction β U = actionPast M k β U + actionRung M k β U + actionComp M k β U`;
- `actionPast M k` depends only on `IsPastFoldedLink M k`, `actionComp M k` depends only on
  `¬ IsPastFoldedLink M k`, and `actionRung M k` depends only on `IsPastFoldedLink M (k + 1)`
  (while at `k = 0`, `IsPastFoldedLink M 0` consists exclusively of `x_0 = 0` spatial links);
- `0 ≤ actionRung M k β U ≤ 12 * β * (L 1 * L 2 * L 3 : ℝ)` for all `β ≥ 0` and `k < M`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Folded Link Regions and `ZMod` Step Arithmetic -/

/-- Nested folded link region around slice `0` at radius `k` on an even torus `L 0 = 2 * M`:
spatial links with `(x 0).val ≤ k` or `2M - k ≤ (x 0).val`, and temporal links with
`(x 0).val < k` or `2M - k ≤ (x 0).val`. -/
def IsPastFoldedLink (M k : ℕ) {L : Fin 4 → ℕ} (e : Link4D L) : Prop :=
  if e.2 = 0 then
    (e.1 0).val < k ∨ 2 * M - k ≤ (e.1 0).val
  else
    (e.1 0).val ≤ k ∨ 2 * M - k ≤ (e.1 0).val

instance instDecidablePredIsPastFoldedLink (M k : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsPastFoldedLink M k (L := L)) := by
  intro e; unfold IsPastFoldedLink; infer_instance

theorem IsPastFoldedLink.mono {M j k : ℕ} {L : Fin 4 → ℕ} (hjk : j ≤ k)
    {e : Link4D L} (he : IsPastFoldedLink M j e) :
    IsPastFoldedLink M k e := by
  unfold IsPastFoldedLink at he ⊢
  split_ifs at he ⊢ <;> omega

theorem isPastFoldedLink_zero_iff {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M : ℕ} (heven : L 0 = 2 * M) (e : Link4D L) :
    IsPastFoldedLink M 0 e ↔ (e.2 ≠ 0 ∧ e.1 0 = 0) := by
  have hlt : (e.1 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (e.1 0)
  unfold IsPastFoldedLink
  by_cases hμ : e.2 = 0
  · simp only [hμ, ↓reduceIte, ne_eq, not_true_eq_false, false_and, iff_false]
    omega
  · simp only [hμ, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    constructor
    · intro h
      have hv0 : (e.1 0).val = 0 := by omega
      exact ZMod.val_injective (L 0) (by simpa [ZMod.val_zero] using hv0)
    · intro h
      left
      simp [h]

/-- Forward-shifting a zero-slice spatial observable by `1 ≤ τ ≤ M` on `L 0 = 2 * M` produces an
observable supported on `¬ IsPastFoldedLink M (τ - 1)`. -/
theorem IsZeroSliceSpatialObservable.timeShift_congr_not_isPastFoldedLink {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : ℕ} (heven : L 0 = 2 * M)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτM : τ ≤ M)
    {U₁ U₂ : GaugeConfig N L}
    (heq : ∀ e : Link4D L, ¬IsPastFoldedLink M (τ - 1) e → U₁ e = U₂ e) :
    O (timeShiftConfig (τ : ZMod (L 0)) U₁) =
      O (timeShiftConfig (τ : ZMod (L 0)) U₂) := by
  refine hO _ _ fun ⟨x, μ⟩ hμ hx0 => ?_
  dsimp only at hμ hx0
  rw [timeShiftConfig_apply, timeShiftConfig_apply]
  refine heq (timeShiftSite (τ : ZMod (L 0)) x, μ) ?_
  unfold IsPastFoldedLink
  simp only [hμ, ↓reduceIte, timeShiftSite, Function.update_self, hx0, zero_add]
  have hτ_lt : τ < L 0 := by omega
  rw [ZMod.val_natCast_of_lt hτ_lt]
  omega

private theorem zmod_val_add_one {n : ℕ} [NeZero n] (t : ZMod n) :
    (t + 1).val = if t.val + 1 < n then t.val + 1 else 0 := by
  have hlt : t.val < n := ZMod.val_lt t
  have hcast : t + 1 = ((t.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hcast]
  split_ifs with h
  · exact ZMod.val_natCast_of_lt h
  · have heq : t.val + 1 = n := by omega
    rw [heq, ZMod.natCast_self, ZMod.val_zero]

/-! ## Section 2: Three-Way Plaquette Partition (`Past`, `Rung`, `Comp`) and Action Splitting -/

/-- Plaquettes lying entirely inside `IsPastFoldedLink M k`. -/
def IsPastPlaquette (M k : ℕ) {L : Fin 4 → ℕ} (p : Plaquette4D L) : Prop :=
  if p.1.2.1 = 0 then
    (p.1.1 0).val < k ∨ 2 * M - k ≤ (p.1.1 0).val
  else
    (p.1.1 0).val ≤ k ∨ 2 * M - k ≤ (p.1.1 0).val

/-- The `6 L_1 L_2 L_3` temporal rung plaquettes at `x_0 = k` and `x_0 = 2M - 1 - k` bridging
folded slice `k` to folded slice `k + 1`. -/
def IsRungPlaquette (M k : ℕ) {L : Fin 4 → ℕ} (p : Plaquette4D L) : Prop :=
  p.1.2.1 = 0 ∧ ((p.1.1 0).val = k ∨ (p.1.1 0).val = 2 * M - 1 - k)

/-- Plaquettes lying strictly inside the future folded complement `¬ IsPastFoldedLink M k`. -/
def IsCompPlaquette (M k : ℕ) {L : Fin 4 → ℕ} (p : Plaquette4D L) : Prop :=
  if p.1.2.1 = 0 then
    k < (p.1.1 0).val ∧ (p.1.1 0).val < 2 * M - 1 - k
  else
    k < (p.1.1 0).val ∧ (p.1.1 0).val < 2 * M - k

instance instDecidablePredIsPastPlaquette (M k : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsPastPlaquette M k (L := L)) := by
  intro p; unfold IsPastPlaquette; infer_instance

instance instDecidablePredIsRungPlaquette (M k : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsRungPlaquette M k (L := L)) := by
  intro p; unfold IsRungPlaquette; infer_instance

instance instDecidablePredIsCompPlaquette (M k : ℕ) {L : Fin 4 → ℕ} :
    DecidablePred (IsCompPlaquette M k (L := L)) := by
  intro p; unfold IsCompPlaquette; infer_instance

/-- Partial Wilson action on `IsPastPlaquette M k`. -/
noncomputable def actionPast {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (U : GaugeConfig N L) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (IsPastPlaquette M k),
    (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

/-- Partial Wilson action on the temporal rung `IsRungPlaquette M k`. -/
noncomputable def actionRung {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (U : GaugeConfig N L) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (IsRungPlaquette M k),
    (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

/-- Partial Wilson action on `IsCompPlaquette M k`. -/
noncomputable def actionComp {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) (U : GaugeConfig N L) : ℝ :=
  β * ∑ p ∈ Finset.univ.filter (IsCompPlaquette M k),
    (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))

theorem continuous_actionPast {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) :
    Continuous (actionPast (N := N) (L := L) M k β) := by
  unfold actionPast
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_const.sub ?_)
  exact (Complex.continuous_re.comp
    ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _

theorem continuous_actionRung {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) (β : ℝ) :
    Continuous (actionRung (N := N) (L := L) M k β) := by
  unfold actionRung
  refine continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_const.sub ?_)
  exact (Complex.continuous_re.comp
    ((continuous_plaquetteHolonomy p).subtype_val.matrix_trace)).div_const _

/-- Exact three-way folded decomposition of the 4D Wilson action for every `k < M` (`L 0 = 2 * M`). -/
theorem wilsonAction_folded_decomposition {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β U =
      actionPast M k β U + actionRung M k β U + actionComp M k β U := by
  unfold wilsonAction actionPast actionRung actionComp
  let f : Plaquette4D L → ℝ :=
    fun p => 1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)
  let sP := Finset.univ.filter (IsPastPlaquette M k (L := L))
  let sR := Finset.univ.filter (IsRungPlaquette M k (L := L))
  let sC := Finset.univ.filter (IsCompPlaquette M k (L := L))
  have hdisjPR : Disjoint sP sR := by
    rw [Finset.disjoint_filter]
    intro p _ hpP hpR
    dsimp only [IsPastPlaquette, IsRungPlaquette] at hpP hpR
    rcases hpR with ⟨h0, ht⟩
    simp only [h0, ↓reduceIte] at hpP
    omega
  have hdisjPRC : Disjoint (sP ∪ sR) sC := by
    rw [Finset.disjoint_left]
    intro p hpPR hpC
    have hC : IsCompPlaquette M k p := (Finset.mem_filter.mp hpC).2
    rcases Finset.mem_union.mp hpPR with hpP | hpR
    · have hP : IsPastPlaquette M k p := (Finset.mem_filter.mp hpP).2
      dsimp only [IsPastPlaquette, IsCompPlaquette] at hP hC
      split_ifs at hP hC <;> omega
    · have hR : IsRungPlaquette M k p := (Finset.mem_filter.mp hpR).2
      dsimp only [IsRungPlaquette, IsCompPlaquette] at hR hC
      rcases hR with ⟨h0, ht⟩
      simp only [h0, ↓reduceIte] at hC
      omega
  have hunion : (sP ∪ sR) ∪ sC = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
      sP, sR, sC]
    have hlt : (p.1.1 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (p.1.1 0)
    dsimp only [IsPastPlaquette, IsRungPlaquette, IsCompPlaquette]
    by_cases h0 : p.1.2.1 = 0
    · simp only [h0, ↓reduceIte, true_and]; omega
    · simp only [h0, ↓reduceIte, false_and, or_false]; omega
  have hsum : (∑ p : Plaquette4D L, f p) =
      (∑ p ∈ sP, f p) + (∑ p ∈ sR, f p) + (∑ p ∈ sC, f p) := by
    rw [← hunion, Finset.sum_union hdisjPRC, Finset.sum_union hdisjPR]
  rw [hsum]
  ring

theorem actionPast_congr {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {U V : GaugeConfig N L}
    (hUV : ∀ e : Link4D L, IsPastFoldedLink M k e → U e = V e) :
    actionPast M k β U = actionPast M k β V := by
  unfold actionPast
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpP := (Finset.mem_filter.mp hp).2
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  dsimp only at hlt
  have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  have hshiftν0 : shiftSite x ν 0 = x 0 := by
    unfold shiftSite; exact Function.update_of_ne hν0.symm _ x
  unfold IsPastPlaquette at hpP
  dsimp only at hpP
  unfold plaquetteHolonomy
  dsimp only
  by_cases hμ0 : μ = 0
  · subst hμ0
    simp only [↓reduceIte] at hpP
    have h1 : IsPastFoldedLink M k (x, 0) := by
      unfold IsPastFoldedLink; simp only [↓reduceIte]; omega
    have h3 : IsPastFoldedLink M k (shiftSite x ν, 0) := by
      unfold IsPastFoldedLink; simp only [↓reduceIte, hshiftν0]; omega
    have h4 : IsPastFoldedLink M k (x, ν) := by
      unfold IsPastFoldedLink; simp only [hν0, ↓reduceIte]; omega
    have h2 : IsPastFoldedLink M k (shiftSite x 0, ν) := by
      unfold IsPastFoldedLink
      simp only [hν0, ↓reduceIte, shiftSite, Function.update_self, zmod_val_add_one, heven]
      have hlt2M : (x 0).val < 2 * M := by rw [← heven]; exact ZMod.val_lt (x 0)
      split_ifs <;> omega
    rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]
  · simp only [hμ0, ↓reduceIte] at hpP
    have hshiftμ0 : shiftSite x μ 0 = x 0 := by
      unfold shiftSite; exact Function.update_of_ne (Ne.symm hμ0) _ x
    have h1 : IsPastFoldedLink M k (x, μ) := by
      unfold IsPastFoldedLink; simp only [hμ0, ↓reduceIte]; omega
    have h2 : IsPastFoldedLink M k (shiftSite x μ, ν) := by
      unfold IsPastFoldedLink; simp only [hν0, ↓reduceIte, hshiftμ0]; omega
    have h3 : IsPastFoldedLink M k (shiftSite x ν, μ) := by
      unfold IsPastFoldedLink; simp only [hμ0, ↓reduceIte, hshiftν0]; omega
    have h4 : IsPastFoldedLink M k (x, ν) := by
      unfold IsPastFoldedLink; simp only [hν0, ↓reduceIte]; omega
    rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]

theorem actionComp_congr {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {U V : GaugeConfig N L}
    (hUV : ∀ e : Link4D L, ¬IsPastFoldedLink M k e → U e = V e) :
    actionComp M k β U = actionComp M k β V := by
  unfold actionComp
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpC := (Finset.mem_filter.mp hp).2
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  dsimp only at hlt
  have hν0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  have hshiftν0 : shiftSite x ν 0 = x 0 := by
    unfold shiftSite; exact Function.update_of_ne hν0.symm _ x
  unfold IsCompPlaquette at hpC
  dsimp only at hpC
  unfold plaquetteHolonomy
  dsimp only
  by_cases hμ0 : μ = 0
  · subst hμ0
    simp only [↓reduceIte] at hpC
    have h1 : ¬IsPastFoldedLink M k (x, 0) := by unfold IsPastFoldedLink; simp; omega
    have h3 : ¬IsPastFoldedLink M k (shiftSite x ν, 0) := by
      unfold IsPastFoldedLink; simp [hshiftν0]; omega
    have h4 : ¬IsPastFoldedLink M k (x, ν) := by
      unfold IsPastFoldedLink; simp only [hν0, ↓reduceIte]; omega
    have h2 : ¬IsPastFoldedLink M k (shiftSite x 0, ν) := by
      unfold IsPastFoldedLink
      simp only [hν0, ↓reduceIte, shiftSite, Function.update_self, zmod_val_add_one, heven]
      have hlt2M : (x 0).val + 1 < 2 * M := by omega
      simp only [hlt2M, ↓reduceIte]; omega
    rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]
  · simp only [hμ0, ↓reduceIte] at hpC
    have hshiftμ0 : shiftSite x μ 0 = x 0 := by
      unfold shiftSite; exact Function.update_of_ne (Ne.symm hμ0) _ x
    have h1 : ¬IsPastFoldedLink M k (x, μ) := by
      unfold IsPastFoldedLink; simp only [hμ0, ↓reduceIte]; omega
    have h2 : ¬IsPastFoldedLink M k (shiftSite x μ, ν) := by
      unfold IsPastFoldedLink; simp only [hν0, ↓reduceIte, hshiftμ0]; omega
    have h3 : ¬IsPastFoldedLink M k (shiftSite x ν, μ) := by
      unfold IsPastFoldedLink; simp only [hμ0, ↓reduceIte, hshiftν0]; omega
    have h4 : ¬IsPastFoldedLink M k (x, ν) := by
      unfold IsPastFoldedLink; simp only [hν0, ↓reduceIte]; omega
    rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]

/-- For every `k < M` (`L 0 = 2 * M`), every boundary link of `IsRungPlaquette M k` lies inside
`IsPastFoldedLink M (k + 1)`. -/
theorem actionRung_congr_succ {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M k : ℕ} (heven : L 0 = 2 * M) (hk : k < M) (β : ℝ)
    {U V : GaugeConfig N L}
    (hUV : ∀ e : Link4D L, IsPastFoldedLink M (k + 1) e → U e = V e) :
    actionRung M k β U = actionRung M k β V := by
  unfold actionRung
  apply congrArg (β * ·)
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpR := (Finset.mem_filter.mp hp).2
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  rcases hpR with ⟨hμ0, ht⟩
  dsimp only at hlt hμ0 ht
  subst hμ0
  have hν0 : ν ≠ 0 := ne_of_gt hlt
  have hshiftν0 : shiftSite x ν 0 = x 0 := by
    unfold shiftSite; exact Function.update_of_ne hν0.symm _ x
  have h1 : IsPastFoldedLink M (k + 1) (x, 0) := by
    unfold IsPastFoldedLink; simp only [↓reduceIte]; omega
  have h3 : IsPastFoldedLink M (k + 1) (shiftSite x ν, 0) := by
    unfold IsPastFoldedLink; simp only [↓reduceIte, hshiftν0]; omega
  have h4 : IsPastFoldedLink M (k + 1) (x, ν) := by
    unfold IsPastFoldedLink; simp only [hν0, ↓reduceIte]; omega
  have h2 : IsPastFoldedLink M (k + 1) (shiftSite x 0, ν) := by
    unfold IsPastFoldedLink
    simp only [hν0, ↓reduceIte, shiftSite, Function.update_self, zmod_val_add_one, heven]
    split_ifs <;> omega
  unfold plaquetteHolonomy
  dsimp only
  rw [hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]

/-! ## Section 3: Exact Spatial-Cross-Section Rung Cardinality and Action Bounds -/

theorem card_rungPlaquettes_le {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (M k : ℕ) :
    (Finset.univ.filter (IsRungPlaquette M k (L := L))).card ≤
      6 * (L 1 * L 2 * L 3) := by
  let Target := Bool × Fin 3 × ZMod (L 1) × ZMod (L 2) × ZMod (L 3)
  let phi : Plaquette4D L → Target := fun p =>
    (decide ((p.1.1 0).val = k),
      ⟨p.1.2.2.val - 1, by have := p.1.2.2.isLt; omega⟩,
      p.1.1 1, p.1.1 2, p.1.1 3)
  have hle :
      (Finset.univ.filter (IsRungPlaquette M k (L := L))).card ≤
        (Finset.univ : Finset Target).card := by
    refine Finset.card_le_card_of_injOn phi (fun _ _ => Finset.mem_univ _) ?_
    intro p₁ hp₁ p₂ hp₂ heq
    have hR₁ : IsRungPlaquette M k p₁ := (Finset.mem_filter.mp hp₁).2
    have hR₂ : IsRungPlaquette M k p₂ := (Finset.mem_filter.mp hp₂).2
    rcases p₁ with ⟨⟨x₁, μ₁, ν₁⟩, hlt₁⟩
    rcases p₂ with ⟨⟨x₂, μ₂, ν₂⟩, hlt₂⟩
    rcases hR₁ with ⟨hμ₁, ht₁⟩
    rcases hR₂ with ⟨hμ₂, ht₂⟩
    dsimp only [phi] at heq hμ₁ hμ₂ ht₁ ht₂ hlt₁ hlt₂
    subst hμ₁; subst hμ₂
    rcases Prod.mk.inj heq with ⟨hb, heq1⟩
    rcases Prod.mk.inj heq1 with ⟨hν_fin, heq2⟩
    rcases Prod.mk.inj heq2 with ⟨hx1, heq3⟩
    rcases Prod.mk.inj heq3 with ⟨hx2, hx3⟩
    have hν_sub : ν₁.val - 1 = ν₂.val - 1 := congrArg Fin.val hν_fin
    have hν1_pos : 1 ≤ ν₁.val := hlt₁
    have hν2_pos : 1 ≤ ν₂.val := hlt₂
    have hν : ν₁ = ν₂ := Fin.ext (by omega)
    have hx0_val : (x₁ 0).val = (x₂ 0).val := by
      have hiff : ((x₁ 0).val = k) ↔ ((x₂ 0).val = k) := decide_eq_decide.mp hb
      omega
    have hx0 : x₁ 0 = x₂ 0 := ZMod.val_injective (L 0) hx0_val
    have hx : x₁ = x₂ := by
      funext τ
      match τ with
      | ⟨0, _⟩ => exact hx0
      | ⟨1, _⟩ => exact hx1
      | ⟨2, _⟩ => exact hx2
      | ⟨3, _⟩ => exact hx3
    subst hx; subst hν
    rfl
  have hcard_T : (Finset.univ : Finset Target).card = 6 * (L 1 * L 2 * L 3) := by
    rw [Finset.card_univ]
    dsimp only [Target]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, ZMod.card]
    ring
  omega

/-- Uniform cross-section bounds `0 ≤ actionRung M k β U ≤ 12 * β * (L 1 * L 2 * L 3)` for every
`N ≥ 1`, `β ≥ 0`, and `M, k : ℕ`, independent of temporal circumference `L 0`. -/
theorem actionRung_bounds {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (M k : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (U : GaugeConfig N L) :
    0 ≤ actionRung M k β U ∧
      actionRung M k β U ≤ 12 * β * ((L 1 * L 2 * L 3 : ℕ) : ℝ) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold actionRung
  refine ⟨mul_nonneg hβ (Finset.sum_nonneg fun p _ => plaquetteDefect_nonneg hN U p), ?_⟩
  have hsum_le : (∑ p ∈ Finset.univ.filter (IsRungPlaquette M k (L := L)),
      (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ))) ≤
      2 * (6 * ((L 1 * L 2 * L 3 : ℕ) : ℝ)) := by
    calc
      (∑ p ∈ Finset.univ.filter (IsRungPlaquette M k (L := L)),
          (1 - ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ)))
          ≤ ∑ _p ∈ Finset.univ.filter (IsRungPlaquette M k (L := L)), (2 : ℝ) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have habs := abs_re_trace_le_dim_of_mem_unitaryGroup
              ((Matrix.mem_specialUnitaryGroup_iff.mp (plaquetteHolonomy U p).2).1)
            have hge : -(N : ℝ) ≤ (plaquetteHolonomy U p).1.trace.re := (abs_le.mp habs).1
            have hdiv : (-1 : ℝ) ≤ ((plaquetteHolonomy U p).1.trace.re) / (N : ℝ) := by
              rw [le_div_iff₀ hNr]; linarith
            linarith
      _ = ((Finset.univ.filter (IsRungPlaquette M k (L := L))).card : ℝ) * 2 := by simp
      _ ≤ ((6 * (L 1 * L 2 * L 3) : ℕ) : ℝ) * 2 := by
            gcongr
            exact card_rungPlaquettes_le M k
      _ = 2 * (6 * ((L 1 * L 2 * L 3 : ℕ) : ℝ)) := by push_cast; ring
  have hmul := mul_le_mul_of_nonneg_left hsum_le hβ
  linarith

end TruthMines.YangMills4DMassGap
