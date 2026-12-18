module

public import TruthMines.YangMills4DMassGap.InterScaleRGFluctuationAndTemporalCorrelatorRatio

/-!
# Balaban Block-Axial Haar Gauge Elimination, Exact Wilson–Balaban Effective RG Action, Orthogonal UV–IR Conditional Variance Decomposition, and Zero-Momentum Glueball Step-Ratio Positivity

Advances the weak-coupling (`β → ∞`) and multi-scale renormalization-group (`2^k • M → M`) mass-gap
core of four-dimensional non-Abelian `SU(N)` Wilson lattice gauge theory in three coupled steps:

1. **Exact `15 + 4 + 45 = 64` Block-Axial Link Partition and Non-Perturbative Haar Gauge-Orbit &
   Coarse-Fiber Factorization (`blockTreeProject`, `spliceCoarseBackbone`,
   `dressCoarseProlongation`)**:
   - Decomposes the `64 ∏_α M_α` directed fine links on `Link4D (2 • M)` into `15 ∏_α M_α`
     intra-block axial spanning-tree gauge links (`isBlockTreeLink`), `4 ∏_α M_α` coarse backbone
     links (`isCoarseBackboneLink`, bijecting via `coarseBackboneEmbed` with `Link4D M` without
     periodic wraparound even at `M_α = 1`), and `45 ∏_α M_α` ultraviolet fluctuation chord links
     (`isUVChordLink`).
   - Proves pointwise gauge invariance `pureDecimatedGaugeConfig (blockAxialGaugeFix U) = pureDecimatedGaugeConfig U`,
     exact section recovery `pureDecimatedGaugeConfig (spliceCoarseBackbone V W) = V` and
     `dressCoarseProlongation V 1 = prolongCoarseConfig V`, exact non-perturbative Haar elimination
     `∫ F(blockAxialGaugeFix U) dU = ∫ F(blockTreeProject U) dU` of all `15 ∏_α M_α` intra-block
     spanning-tree integrals for **every** continuous observable `F` (gauge-invariant or not), and
     exact Fubini–Haar coarse-backbone × UV-fiber factorization into `GaugeConfig N M` and
     `GaugeConfig N (2 • M)`.

2. **Exact Non-Perturbative Wilson–Balaban Effective RG Action (`effectiveRGAction`) and Two-Sided
   `45 (N² - 1)` Lie-Dimensional Coercive Action Sandwich**:
   - Defines the exact coarse effective Boltzmann weight `effectiveRGBoltzmannWeight β V > 0` and
     effective RG action `effectiveRGAction β V = -ln(effectiveRGBoltzmannWeight β V)` by
     integrating out all `45 (N² - 1) ∏_α M_α` ultraviolet fluctuation degrees of freedom at fixed
     coarse gauge configuration `V : GaugeConfig N M`, proving continuity, exact partition-function
     conservation, exact pushforward of every coarse observable and every even-time connected
     two-point correlator, coarse local `SU(N)^M` gauge invariance, coarse Euclidean time-shift
     invariance, and unbroken `ℤ_N` center Polyakov-loop confinement.
   - Constructs an explicit 45-stage translation-invariant block-axial plaquette DAG peeling all
     `45 ∏_α M_α` UV chord links with **zero periodic boundary surface loss** across all `M_α ≥ 1`,
     combining it with `2 × 2` Stokes coercivity and `45 ∏_α M_α`-link small-field `SU(N)` Lie-ball
     integration to prove the matching two-sided Lie-dimensional sandwich
     `(1 / 8) S_W(β, V) + ((45 (N² - 1) / 2) ln β - C_low(N)) ∏_α M_α ≤ effectiveRGAction β V ≤ 4 (1 + η) S_W(β, V) + ((45 (N² - 1) / 2) ln β + C_up(N, η)) ∏_α M_α`.

3. **Orthogonal $L^2(\mu_\beta)$ UV–IR Conditional RG Variance & Correlator Decomposition,
   `3 (16^k - 1)` Multi-Scale Degree-of-Freedom Cascade, and All-Coupling / Weak-Coupling Extensive
   3D Zero-Momentum ($\mathbf{p} = \mathbf{0}$) $A_1^{++}$ Glueball Positivity**:
   - Constructs the exact conditional RG fiber expectation `condRGExpectation β F` and variance
     `condRGVariance β F`, proving $L^2(\mu_\beta)$ orthogonality of UV fluctuations to all coarse
     IR observables, the exact non-perturbative UV–IR Law of Total Variance, Euclidean time-shift
     equivariance (`2τ ↦ τ`), and orthogonal two-point temporal correlator splitting without UV–IR
     cross terms.
   - Iterates the block-axial UV peeling across `k` dyadic scales (`∑_{j < k} 45 · 16^j = 3 (16^k - 1)`),
     eliminating `O((ln β) / L_3)` boundary surface loss on `(2^k)⁴` tori down to the pure
     topological `1 / 16^k = 1 / |Λ|` global toron fraction, and proves constructive 4D-volume-uniform
     3D zero-momentum $A_1^{++}$ susceptibility lower bounds together with **all-coupling (`∀ β > 0`)
     strict all-time positive-time non-vanishing**, monotone step-ratio hierarchy, periodic midpoint
     turnaround, and secant-to-single-step root sharpening for `sliceZeroMomentumOctahedralClover 0`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Matrix Filter Topology
open scoped BigOperators

/-! ## Section 1: Exact `15 + 4 + 45 = 64` Block-Axial Partition and Non-Perturbative Haar
Elimination (`blockTreeProject`, `spliceCoarseBackbone`, `dressCoarseProlongation`) -/

/-- Projection setting all `15 ∏_α M_α` intra-block axial spanning-tree links
(`isBlockTreeLink e = true`) to `1 ∈ SU(N)` while leaving the remaining `49 ∏_α M_α` non-tree
links untouched. -/
def blockTreeProject {N : ℕ} {M : Fin 4 → ℕ}
    (U : GaugeConfig N (fun α => 2 * M α)) : GaugeConfig N (fun α => 2 * M α) :=
  fun e => if isBlockTreeLink e then 1 else U e

/-- Boolean predicate identifying the `4 ∏_α M_α` coarse backbone links on
`Link4D (fun α => 2 * M α)`: inter-block boundary steps `(x, μ)` starting at coordinate parity
`(x μ).val % 2 = 1` along `μ` and even parity `(x α).val % 2 = 0` along all transverse axes
`α ≠ μ`. In Balaban block-axial gauge (`blockTreeProject`), `pureDecimatedGaugeConfig` evaluates on
coarse link `(y, μ)` directly to this single fine link `(shiftSite (embedEvenSite y) μ, μ)`. -/
def isCoarseBackboneLink {M : Fin 4 → ℕ} (e : Link4D (fun α => 2 * M α)) : Bool :=
  ((e.1 e.2).val % 2 == 1) && decide (∀ α : Fin 4, α ≠ e.2 → (e.1 α).val % 2 = 0)

/-- Boolean predicate identifying the `45 ∏_α M_α` ultraviolet fluctuation chord links on
`Link4D (fun α => 2 * M α)` integrated out in a single `2×` Wilson–Balaban RG step
(`64 - 15 - 4 = 45` independent `SU(N)` link variables per `2^4` hypercube block). -/
def isUVChordLink {M : Fin 4 → ℕ} (e : Link4D (fun α => 2 * M α)) : Bool :=
  (!isBlockTreeLink e) && (!isCoarseBackboneLink e)

/-- Canonical embedding of each coarse link `(y, μ) : Link4D M` as its unique coarse backbone link
`(shiftSite (embedEvenSite y) μ, μ)` on `Link4D (fun α => 2 * M α)`. -/
def coarseBackboneEmbed {M : Fin 4 → ℕ}
    (ec : Link4D M) : Link4D (fun α => 2 * M α) :=
  (shiftSite (embedEvenSite ec.1) ec.2, ec.2)

/-- Direct block-axial assembly `GaugeConfig N M → GaugeConfig N (2 • M) → GaugeConfig N (2 • M)`:
fixes all `15 ∏_α M_α` intra-block tree links to `1`, places the coarse configuration `V` on the
`4 ∏_α M_α` coarse backbone links, and reads the `45 ∏_α M_α` ultraviolet fluctuation links from `W`. -/
def spliceCoarseBackbone {N : ℕ} {M : Fin 4 → ℕ}
    (V : GaugeConfig N M) (W : GaugeConfig N (fun α => 2 * M α)) :
    GaugeConfig N (fun α => 2 * M α) :=
  fun e =>
    if isBlockTreeLink e then 1
    else if isCoarseBackboneLink e then V (blockCoarseSite e.1, e.2)
    else W e

/-- Multiplicatively dressed block-axial assembly multiplying each of the `45 ∏_α M_α` ultraviolet
chord links on the right by the prolonged coarse background `prolongCoarseConfig V e`, so that
`dressCoarseProlongation V 1 = prolongCoarseConfig V` identically across all `64 ∏_α M_α` links. -/
def dressCoarseProlongation {N : ℕ} {M : Fin 4 → ℕ}
    (V : GaugeConfig N M) (W : GaugeConfig N (fun α => 2 * M α)) :
    GaugeConfig N (fun α => 2 * M α) :=
  fun e =>
    if isBlockTreeLink e then 1
    else if isCoarseBackboneLink e then V (blockCoarseSite e.1, e.2)
    else W e * prolongCoarseConfig V e

private theorem embedEvenSite_val_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (α : Fin 4) :
    (embedEvenSite y α).val = 2 * (y α).val := by
  have hy : (y α).val < M α := (y α).val_lt
  unfold embedEvenSite
  dsimp only
  exact ZMod.val_natCast_of_lt (by omega)

private theorem blockCoarseSite_val_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (α : Fin 4) :
    (blockCoarseSite x α).val = (x α).val / 2 := by
  have hx : (x α).val < 2 * M α := (x α).val_lt
  unfold blockCoarseSite
  exact ZMod.val_natCast_of_lt (by omega)

private theorem shift_embedEvenSite_val_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ α : Fin 4) :
    (shiftSite (embedEvenSite y) μ α).val =
      if α = μ then 2 * (y μ).val + 1 else 2 * (y α).val := by
  by_cases hα : α = μ
  · subst hα
    simp only [↓reduceIte, shiftSite, Function.update_self]
    have hy : (y α).val < M α := (y α).val_lt
    have hev := embedEvenSite_val_b43 y α
    have h1 : embedEvenSite y α + 1 = ((2 * (y α).val + 1 : ℕ) : ZMod (2 * M α)) := by
      rw [Nat.cast_add, Nat.cast_one, ← hev, ZMod.natCast_zmod_val]
    rw [h1]
    exact ZMod.val_natCast_of_lt (by omega)
  · simp only [hα, ↓reduceIte, shiftSite, Function.update_of_ne hα]
    exact embedEvenSite_val_b43 y α

private theorem shift_shift_embedEvenSite_eq_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ : Fin 4) :
    shiftSite (shiftSite (embedEvenSite y) μ) μ = embedEvenSite (shiftSite y μ) := by
  ext α
  by_cases hα : α = μ
  · subst hα
    simp only [shiftSite, embedEvenSite, Function.update_self]
    have hy : (y α).val < M α := (y α).val_lt
    by_cases hlt : (y α).val + 1 < M α
    · have h1 : y α + 1 = (((y α).val + 1 : ℕ) : ZMod (M α)) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [h1, ZMod.val_natCast_of_lt hlt]
      push_cast; ring
    · have hM_eq : (y α).val + 1 = M α := by omega
      have h1 : y α + 1 = 0 := by
        have hc : (((y α).val + 1 : ℕ) : ZMod (M α)) = ((M α : ℕ) : ZMod (M α)) := by rw [hM_eq]
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_self] at hc
        exact hc
      rw [h1, ZMod.val_zero, Nat.mul_zero, Nat.cast_zero]
      have h2 : ((2 * (y α).val : ℕ) : ZMod (2 * M α)) + 1 + 1 =
          ((2 * M α : ℕ) : ZMod (2 * M α)) := by
        have hm : 2 * (y α).val + 2 = 2 * M α := by omega
        rw [← hm]; push_cast; ring
      rw [h2, ZMod.natCast_self]
  · simp [shiftSite, embedEvenSite, Function.update_of_ne hα]

private theorem isBlockTreeLink_iff_b43 {M : Fin 4 → ℕ}
    (e : Link4D (fun α => 2 * M α)) :
    isBlockTreeLink e = true ↔
      (e.1 e.2).val % 2 = 0 ∧ ∀ α : Fin 4, e.2 < α → (e.1 α).val % 2 = 0 := by
  unfold isBlockTreeLink
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

private theorem isCoarseBackboneLink_iff_b43 {M : Fin 4 → ℕ}
    (e : Link4D (fun α => 2 * M α)) :
    isCoarseBackboneLink e = true ↔
      (e.1 e.2).val % 2 = 1 ∧ ∀ α : Fin 4, α ≠ e.2 → (e.1 α).val % 2 = 0 := by
  unfold isCoarseBackboneLink
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]

private theorem isTree_not_backbone_b43 {M : Fin 4 → ℕ}
    (e : Link4D (fun α => 2 * M α)) (ht : isBlockTreeLink e = true) :
    isCoarseBackboneLink e = false := by
  rw [Bool.eq_false_iff]
  intro hb
  have h0 := (isBlockTreeLink_iff_b43 e).mp ht
  have h1 := (isCoarseBackboneLink_iff_b43 e).mp hb
  omega

private theorem isBackbone_not_tree_b43 {M : Fin 4 → ℕ}
    (e : Link4D (fun α => 2 * M α)) (hb : isCoarseBackboneLink e = true) :
    isBlockTreeLink e = false := by
  rw [Bool.eq_false_iff]
  intro ht
  have := isTree_not_backbone_b43 e ht
  rw [hb] at this
  exact Bool.noConfusion this

private theorem isBlockTreeLink_embedEvenSite_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ : Fin 4) :
    isBlockTreeLink (embedEvenSite y, μ) = true := by
  rw [isBlockTreeLink_iff_b43]
  refine ⟨?_, fun α _ => ?_⟩
  · rw [embedEvenSite_val_b43]; omega
  · rw [embedEvenSite_val_b43]; omega

private theorem isCoarseBackboneLink_embed_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (ec : Link4D M) :
    isCoarseBackboneLink (coarseBackboneEmbed ec) = true := by
  rw [isCoarseBackboneLink_iff_b43]
  unfold coarseBackboneEmbed
  dsimp only
  refine ⟨?_, fun α hα => ?_⟩
  · rw [shift_embedEvenSite_val_b43]; simp
  · rw [shift_embedEvenSite_val_b43]; simp [hα]

private def coarseBackboneEquiv_b43 (M : Fin 4 → ℕ) [∀ α, NeZero (M α)] :
    Link4D M ≃ { e : Link4D (fun α => 2 * M α) // isCoarseBackboneLink e = true } where
  toFun ec := ⟨coarseBackboneEmbed ec, isCoarseBackboneLink_embed_b43 ec⟩
  invFun e := (blockCoarseSite e.1.1, e.1.2)
  left_inv ec := by
    rcases ec with ⟨y, μ⟩
    ext α
    · apply ZMod.val_injective
      rw [blockCoarseSite_val_b43]
      unfold coarseBackboneEmbed
      dsimp only
      rw [shift_embedEvenSite_val_b43]
      by_cases hα : α = μ
      · subst hα; simp; omega
      · simp [hα]
    · rfl
  right_inv e := by
    rcases e with ⟨⟨x, μ⟩, hb⟩
    rcases (isCoarseBackboneLink_iff_b43 (x, μ)).mp hb with ⟨hodd, hev⟩
    apply Subtype.ext
    apply Prod.ext
    · ext α
      apply ZMod.val_injective
      unfold coarseBackboneEmbed
      dsimp only at hodd hev ⊢
      rw [shift_embedEvenSite_val_b43]
      by_cases hα : α = μ
      · subst hα
        simp only [↓reduceIte, blockCoarseSite_val_b43]
        omega
      · simp only [hα, ↓reduceIte, blockCoarseSite_val_b43]
        have h0 := hev α hα
        omega
    · rfl

private theorem card_links_partition_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ((Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
        (fun e => isBlockTreeLink e = true)).card =
      15 * (∏ α : Fin 4, M α) ∧
    ((Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
        (fun e => isCoarseBackboneLink e = true)).card =
      4 * (∏ α : Fin 4, M α) ∧
    ((Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
        (fun e => isUVChordLink e = true)).card =
      45 * (∏ α : Fin 4, M α) := by
  have htree :
      ((Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
        (fun e => isBlockTreeLink e = true)).card =
      15 * (∏ α : Fin 4, M α) :=
    (blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
      (N := 1) (M := M)).1
  have hcard_M : Fintype.card (Site4D M) = ∏ α : Fin 4, M α := by
    unfold Site4D
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun α _ => ZMod.card (M α)
  have hcard_L_M : Fintype.card (Link4D M) = 4 * (∏ α : Fin 4, M α) := by
    unfold Link4D
    rw [Fintype.card_prod, hcard_M, Fintype.card_fin, mul_comm]
  have hbb :
      ((Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
        (fun e => isCoarseBackboneLink e = true)).card =
      4 * (∏ α : Fin 4, M α) := by
    rw [← Fintype.card_coe]
    have heq := Fintype.card_congr (coarseBackboneEquiv_b43 M)
    have hsub :
        Fintype.card { e : Link4D (fun α => 2 * M α) // isCoarseBackboneLink e = true } =
        Fintype.card ((Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
          (fun e => isCoarseBackboneLink e = true)) := by
      refine Fintype.card_congr
        { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
          invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    omega
  have htot : Fintype.card (Link4D (fun α => 2 * M α)) = 64 * (∏ α : Fin 4, M α) := by
    unfold Link4D Site4D
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
    have hp : (∏ α : Fin 4, Fintype.card (ZMod (2 * M α))) =
        16 * (∏ α : Fin 4, M α) := by
      have h1 : (∏ α : Fin 4, Fintype.card (ZMod (2 * M α))) =
          ∏ α : Fin 4, (2 * M α) :=
        Finset.prod_congr rfl fun α _ => ZMod.card (2 * M α)
      rw [h1, Finset.prod_mul_distrib]
      norm_num
    rw [hp]; ring
  let Tset := (Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
    (fun e => isBlockTreeLink e = true)
  let Bset := (Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
    (fun e => isCoarseBackboneLink e = true)
  let Uset := (Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
    (fun e => isUVChordLink e = true)
  have hdisj_TB : Disjoint Tset Bset := by
    rw [Finset.disjoint_filter]
    intro e _ ht hb
    have := isTree_not_backbone_b43 e ht
    rw [hb] at this
    exact Bool.noConfusion this
  have hdisj_TBU : Disjoint (Tset ∪ Bset) Uset := by
    rw [Finset.disjoint_left]
    intro e hTB hU
    simp only [Tset, Bset, Uset, isUVChordLink, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true'] at hTB hU
    rcases hTB with ht | hb
    · rw [ht] at hU; exact Bool.noConfusion hU.1
    · rw [hb] at hU; exact Bool.noConfusion hU.2
  have hunion : (Tset ∪ Bset) ∪ Uset = Finset.univ := by
    ext e
    simp only [Tset, Bset, Uset, isUVChordLink, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true, Bool.and_eq_true, Bool.not_eq_true']
    cases ht : isBlockTreeLink e <;> cases hb : isCoarseBackboneLink e <;> simp
  have hsum_card : Tset.card + Bset.card + Uset.card =
      Fintype.card (Link4D (fun α => 2 * M α)) := by
    have h1 := Finset.card_union_of_disjoint hdisj_TBU
    have h2 := Finset.card_union_of_disjoint hdisj_TB
    rw [hunion, Finset.card_univ] at h1
    omega
  refine ⟨htree, hbb, ?_⟩
  change Uset.card = 45 * (∏ α : Fin 4, M α)
  rw [htree, hbb, htot] at hsum_card
  omega

private theorem blockCornerHolonomy_update_of_not_tree_b43 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (U : GaugeConfig N (fun α => 2 * M α))
    {e₀ : Link4D (fun α => 2 * M α)} (he₀ : isBlockTreeLink e₀ = false)
    (g : SUN N) (x : Site4D (fun α => 2 * M α)) :
    blockCornerHolonomy (Function.update U e₀ g) x = blockCornerHolonomy U x := by
  let z₀ : Site4D (fun α => 2 * M α) := embedEvenSite (blockCoarseSite x)
  let z₁ : Site4D (fun α => 2 * M α) := Function.update z₀ 0 (x 0)
  let z₂ : Site4D (fun α => 2 * M α) := Function.update z₁ 1 (x 1)
  let z₃ : Site4D (fun α => 2 * M α) := Function.update z₂ 2 (x 2)
  have hz₀_ev : ∀ α : Fin 4, (z₀ α).val % 2 = 0 := fun α => by
    dsimp only [z₀]; rw [embedEvenSite_val_b43]; omega
  have ht0 : isBlockTreeLink (z₀, 0) = true := by
    rw [isBlockTreeLink_iff_b43]; exact ⟨hz₀_ev 0, fun α _ => hz₀_ev α⟩
  have ht1 : isBlockTreeLink (z₁, 1) = true := by
    rw [isBlockTreeLink_iff_b43]
    refine ⟨?_, fun α hα => ?_⟩
    · dsimp only [z₁]; rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]; exact hz₀_ev 1
    · change (1 : Fin 4) < α at hα
      dsimp only [z₁]
      rw [Function.update_of_ne (fun h => by subst h; exact absurd hα (by decide))]
      exact hz₀_ev α
  have ht2 : isBlockTreeLink (z₂, 2) = true := by
    rw [isBlockTreeLink_iff_b43]
    refine ⟨?_, fun α hα => ?_⟩
    · dsimp only [z₂, z₁]
      rw [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)]
      exact hz₀_ev 2
    · change (2 : Fin 4) < α at hα
      dsimp only [z₂, z₁]
      rw [Function.update_of_ne (fun h => by subst h; exact absurd hα (by decide)),
        Function.update_of_ne (fun h => by subst h; exact absurd hα (by decide))]
      exact hz₀_ev α
  have ht3 : isBlockTreeLink (z₃, 3) = true := by
    rw [isBlockTreeLink_iff_b43]
    refine ⟨?_, fun α hα => False.elim (by change (3 : Fin 4) < α at hα; have := α.isLt; omega)⟩
    dsimp only [z₃, z₂, z₁]
    rw [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
      Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
    exact hz₀_ev 3
  have hne : ∀ {e : Link4D (fun α => 2 * M α)}, isBlockTreeLink e = true → e ≠ e₀ := by
    intro e het h_eq
    rw [h_eq, he₀] at het
    exact Bool.noConfusion het
  unfold blockCornerHolonomy
  dsimp only
  change (if (x 0).val % 2 = 1 then Function.update U e₀ g (z₀, 0) else 1) *
      (if (x 1).val % 2 = 1 then Function.update U e₀ g (z₁, 1) else 1) *
      (if (x 2).val % 2 = 1 then Function.update U e₀ g (z₂, 2) else 1) *
      (if (x 3).val % 2 = 1 then Function.update U e₀ g (z₃, 3) else 1) =
    (if (x 0).val % 2 = 1 then U (z₀, 0) else 1) *
      (if (x 1).val % 2 = 1 then U (z₁, 1) else 1) *
      (if (x 2).val % 2 = 1 then U (z₂, 2) else 1) *
      (if (x 3).val % 2 = 1 then U (z₃, 3) else 1)
  rw [Function.update_of_ne (hne ht0), Function.update_of_ne (hne ht1),
    Function.update_of_ne (hne ht2), Function.update_of_ne (hne ht3)]

private theorem continuous_blockCornerHolonomy_b43 {N : ℕ} {M : Fin 4 → ℕ}
    (x : Site4D (fun α => 2 * M α)) :
    Continuous (fun U : GaugeConfig N (fun α => 2 * M α) => blockCornerHolonomy U x) := by
  unfold blockCornerHolonomy
  dsimp only
  have hc : ∀ (p : Prop) [Decidable p] (e : Link4D (fun α => 2 * M α)),
      Continuous (fun U : GaugeConfig N (fun α => 2 * M α) => if p then U e else 1) := by
    intro p _ e
    by_cases hp : p
    · simpa only [hp, ↓reduceIte] using continuous_apply e
    · simpa only [hp, ↓reduceIte] using continuous_const
  exact (((hc _ _).mul (hc _ _)).mul (hc _ _)).mul (hc _ _)

private theorem continuous_blockAxialGaugeFix_b43 {N : ℕ} {M : Fin 4 → ℕ} :
    Continuous (blockAxialGaugeFix (N := N) (M := M)) := by
  refine continuous_pi fun e => ?_
  unfold blockAxialGaugeFix gaugeTransform
  exact ((continuous_blockCornerHolonomy_b43 e.1).mul (continuous_apply e)).mul
    (continuous_blockCornerHolonomy_b43 (shiftSite e.1 e.2)).inv

private theorem pureDecimated_algebraic_identities_b43 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] :
    (∀ U : GaugeConfig N (fun α => 2 * M α),
      pureDecimatedGaugeConfig (blockAxialGaugeFix U) = pureDecimatedGaugeConfig U) ∧
    (∀ (U : GaugeConfig N (fun α => 2 * M α)) (ec : Link4D M),
      pureDecimatedGaugeConfig (blockTreeProject U) ec = U (coarseBackboneEmbed ec)) ∧
    (∀ (V : GaugeConfig N M) (W : GaugeConfig N (fun α => 2 * M α)),
      pureDecimatedGaugeConfig (spliceCoarseBackbone V W) = V ∧
      pureDecimatedGaugeConfig (dressCoarseProlongation V W) = V ∧
      blockAxialGaugeFix (spliceCoarseBackbone V W) = spliceCoarseBackbone V W ∧
      blockAxialGaugeFix (dressCoarseProlongation V W) = dressCoarseProlongation V W) ∧
    (∀ V : GaugeConfig N M,
      dressCoarseProlongation V (1 : GaugeConfig N (fun α => 2 * M α)) =
        prolongCoarseConfig V) := by
  have hsec := blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
    (N := N) (M := M)
  have htree_one_corner : ∀ (X : GaugeConfig N (fun α => 2 * M α)),
      (∀ e, isBlockTreeLink e = true → X e = 1) →
      ∀ x, blockCornerHolonomy X x = 1 := by
    intro X hX x
    let z₀ : Site4D (fun α => 2 * M α) := embedEvenSite (blockCoarseSite x)
    let z₁ : Site4D (fun α => 2 * M α) := Function.update z₀ 0 (x 0)
    let z₂ : Site4D (fun α => 2 * M α) := Function.update z₁ 1 (x 1)
    let z₃ : Site4D (fun α => 2 * M α) := Function.update z₂ 2 (x 2)
    have hz₀_ev : ∀ α : Fin 4, (z₀ α).val % 2 = 0 := fun α => by
      dsimp only [z₀]; rw [embedEvenSite_val_b43]; omega
    have ht0 : X (z₀, 0) = 1 := hX _ ((isBlockTreeLink_iff_b43 _).mpr ⟨hz₀_ev 0, fun α _ => hz₀_ev α⟩)
    have ht1 : X (z₁, 1) = 1 := hX _ ((isBlockTreeLink_iff_b43 _).mpr ⟨by
      dsimp only [z₁]; rw [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)]; exact hz₀_ev 1,
      fun α hα => by
        change (1 : Fin 4) < α at hα
        dsimp only [z₁]
        rw [Function.update_of_ne (fun h => by subst h; exact absurd hα (by decide))]
        exact hz₀_ev α⟩)
    have ht2 : X (z₂, 2) = 1 := hX _ ((isBlockTreeLink_iff_b43 _).mpr ⟨by
      dsimp only [z₂, z₁]
      rw [Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0)]
      exact hz₀_ev 2,
      fun α hα => by
        change (2 : Fin 4) < α at hα
        dsimp only [z₂, z₁]
        rw [Function.update_of_ne (fun h => by subst h; exact absurd hα (by decide)),
          Function.update_of_ne (fun h => by subst h; exact absurd hα (by decide))]
        exact hz₀_ev α⟩)
    have ht3 : X (z₃, 3) = 1 := hX _ ((isBlockTreeLink_iff_b43 _).mpr ⟨by
      dsimp only [z₃, z₂, z₁]
      rw [Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
      exact hz₀_ev 3,
      fun α hα => False.elim (by change (3 : Fin 4) < α at hα; have := α.isLt; omega)⟩)
    unfold blockCornerHolonomy
    dsimp only
    change (if (x 0).val % 2 = 1 then X (z₀, 0) else 1) *
        (if (x 1).val % 2 = 1 then X (z₁, 1) else 1) *
        (if (x 2).val % 2 = 1 then X (z₂, 2) else 1) *
        (if (x 3).val % 2 = 1 then X (z₃, 3) else 1) = 1
    rw [ht0, ht1, ht2, ht3]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U
    funext ⟨y, μ⟩
    unfold pureDecimatedGaugeConfig blockAxialGaugeFix gaugeTransform
    dsimp only
    have hc1 : blockCornerHolonomy U (embedEvenSite y) = 1 := (hsec.2.1 U).2.2.2.1 y
    have hc2 : blockCornerHolonomy U (shiftSite (shiftSite (embedEvenSite y) μ) μ) = 1 := by
      rw [shift_shift_embedEvenSite_eq_b43]
      exact (hsec.2.1 U).2.2.2.1 (shiftSite y μ)
    rw [hc1, hc2, one_mul, inv_one, mul_one]
    group
  · intro U ⟨y, μ⟩
    unfold pureDecimatedGaugeConfig blockTreeProject coarseBackboneEmbed
    dsimp only
    have ht1 : isBlockTreeLink (embedEvenSite y, μ) = true :=
      isBlockTreeLink_embedEvenSite_b43 y μ
    have ht2 : isBlockTreeLink (shiftSite (embedEvenSite y) μ, μ) = false :=
      isBackbone_not_tree_b43 _ (isCoarseBackboneLink_embed_b43 (y, μ))
    simp [ht1, ht2]
  · intro V W
    have hbb_eval : ∀ ec : Link4D M,
        (blockCoarseSite (coarseBackboneEmbed ec).1, (coarseBackboneEmbed ec).2) = ec :=
      (coarseBackboneEquiv_b43 M).left_inv
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext ec
      rcases ec with ⟨y, μ⟩
      unfold pureDecimatedGaugeConfig spliceCoarseBackbone
      dsimp only
      have ht1 := isBlockTreeLink_embedEvenSite_b43 y μ
      have hb2 := isCoarseBackboneLink_embed_b43 (y, μ)
      have ht2 := isBackbone_not_tree_b43 _ hb2
      change (if isBlockTreeLink (embedEvenSite y, μ) = true then 1 else _) *
        (if isBlockTreeLink (coarseBackboneEmbed (y, μ)) = true then 1
          else if isCoarseBackboneLink (coarseBackboneEmbed (y, μ)) = true
            then V (blockCoarseSite (coarseBackboneEmbed (y, μ)).1,
              (coarseBackboneEmbed (y, μ)).2)
            else _) = V (y, μ)
      rw [ht1, ht2, hb2, hbb_eval (y, μ)]
      simp
    · funext ec
      rcases ec with ⟨y, μ⟩
      unfold pureDecimatedGaugeConfig dressCoarseProlongation
      dsimp only
      have ht1 := isBlockTreeLink_embedEvenSite_b43 y μ
      have hb2 := isCoarseBackboneLink_embed_b43 (y, μ)
      have ht2 := isBackbone_not_tree_b43 _ hb2
      change (if isBlockTreeLink (embedEvenSite y, μ) = true then 1 else _) *
        (if isBlockTreeLink (coarseBackboneEmbed (y, μ)) = true then 1
          else if isCoarseBackboneLink (coarseBackboneEmbed (y, μ)) = true
            then V (blockCoarseSite (coarseBackboneEmbed (y, μ)).1,
              (coarseBackboneEmbed (y, μ)).2)
            else _) = V (y, μ)
      rw [ht1, ht2, hb2, hbb_eval (y, μ)]
      simp
    · have hc : ∀ x, blockCornerHolonomy (spliceCoarseBackbone V W) x = 1 :=
        htree_one_corner _ fun e ht => by unfold spliceCoarseBackbone; simp [ht]
      funext e
      unfold blockAxialGaugeFix gaugeTransform
      simp [hc]
    · have hc : ∀ x, blockCornerHolonomy (dressCoarseProlongation V W) x = 1 :=
        htree_one_corner _ fun e ht => by unfold dressCoarseProlongation; simp [ht]
      funext e
      unfold blockAxialGaugeFix gaugeTransform
      simp [hc]
  · intro V
    funext e
    unfold dressCoarseProlongation prolongCoarseConfig
    by_cases ht : isBlockTreeLink e = true
    · have h0 := ((isBlockTreeLink_iff_b43 e).mp ht).1
      have hnot1 : ¬ (e.1 e.2).val % 2 = 1 := by omega
      simp [ht, hnot1]
    · have htf : isBlockTreeLink e = false := Bool.eq_false_iff.mpr ht
      by_cases hb : isCoarseBackboneLink e = true
      · have h1 := ((isCoarseBackboneLink_iff_b43 e).mp hb).1
        simp [htf, hb, h1]
      · have hbf : isCoarseBackboneLink e = false := Bool.eq_false_iff.mpr hb
        simp [htf, hbf]

private theorem integral_blockAxialGaugeFix_eq_blockTreeProject_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF : Continuous F) :
    (∫ U : GaugeConfig N (fun α => 2 * M α),
        F (blockAxialGaugeFix U) ∂(configHaar N (fun α => 2 * M α))) =
      ∫ U : GaugeConfig N (fun α => 2 * M α),
        F (blockTreeProject U) ∂(configHaar N (fun α => 2 * M α)) := by
  classical
  let hsec := blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
    (N := N) (M := M)
  let Φpart : Finset (Link4D (fun α => 2 * M α)) →
      GaugeConfig N (fun α => 2 * M α) → GaugeConfig N (fun α => 2 * M α) :=
    fun S U e =>
      if isBlockTreeLink e = true then 1
      else if e ∈ S then U e
      else blockAxialGaugeFix U e
  have hΦ_cont : ∀ S, Continuous (Φpart S) := fun S => by
    refine continuous_pi fun e => ?_
    dsimp only [Φpart]
    by_cases ht : isBlockTreeLink e = true
    · simp only [ht, ↓reduceIte]; exact continuous_const
    · by_cases hS : e ∈ S
      · simp only [ht, hS, ↓reduceIte]; exact continuous_apply e
      · simp only [ht, hS, ↓reduceIte]
        exact (continuous_apply e).comp continuous_blockAxialGaugeFix_b43
  have hΦ_empty : ∀ U, Φpart ∅ U = blockAxialGaugeFix U := by
    intro U; funext e
    dsimp only [Φpart]
    by_cases ht : isBlockTreeLink e = true
    · simp only [ht, ↓reduceIte]
      exact ((hsec.2.1 U).2.2.1 e ht).symm
    · simp [ht]
  let Sall : Finset (Link4D (fun α => 2 * M α)) :=
    Finset.univ.filter (fun e => isBlockTreeLink e = false)
  have hΦ_all : ∀ U, Φpart Sall U = blockTreeProject U := by
    intro U; funext e
    dsimp only [Φpart, Sall]
    unfold blockTreeProject
    by_cases ht : isBlockTreeLink e = true
    · simp [ht]
    · have htf : isBlockTreeLink e = false := Bool.eq_false_iff.mpr ht
      have hmem : e ∈ Finset.univ.filter (fun e' => isBlockTreeLink e' = false) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, htf⟩
      simp [ht, hmem]
  have hind : ∀ (S : Finset (Link4D (fun α => 2 * M α))),
      S ⊆ Sall →
      (∫ U, F (Φpart S U) ∂(configHaar N (fun α => 2 * M α))) =
        ∫ U, F (Φpart ∅ U) ∂(configHaar N (fun α => 2 * M α)) := by
    intro S
    refine Finset.induction_on S (fun _ => rfl) ?_
    intro e₀ S he₀_notMem ih hsub
    have hS_sub : S ⊆ Sall := Finset.Subset.trans (Finset.subset_insert e₀ S) hsub
    have he₀_mem : e₀ ∈ Sall := hsub (Finset.mem_insert_self e₀ S)
    have he₀_nt : isBlockTreeLink e₀ = false := (Finset.mem_filter.mp he₀_mem).2
    have he₀_nt' : ¬ isBlockTreeLink e₀ = true := by rw [he₀_nt]; decide
    rw [← ih hS_sub]
    rw [integral_configHaar_eq_integral_update e₀
        (Φ := fun U => F (Φpart (insert e₀ S) U)) (hF.comp (hΦ_cont (insert e₀ S))),
      integral_configHaar_eq_integral_update e₀
        (Φ := fun U => F (Φpart S U)) (hF.comp (hΦ_cont S))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have hupd_ins : ∀ g : SUN N,
        Φpart (insert e₀ S) (Function.update U e₀ g) =
          Function.update (Φpart (insert e₀ S) U) e₀ g := by
      intro g; funext e
      by_cases he : e = e₀
      · subst he
        simp [Φpart, he₀_nt']
      · rw [Function.update_of_ne he]
        dsimp only [Φpart]
        by_cases ht : isBlockTreeLink e = true
        · simp [ht]
        · by_cases hmem : e ∈ insert e₀ S
          · simp [ht, hmem, Function.update_of_ne he]
          · simp only [ht, hmem, ↓reduceIte, blockAxialGaugeFix, gaugeTransform,
              blockCornerHolonomy_update_of_not_tree_b43 U he₀_nt g,
              Function.update_of_ne he]
    have hupd_S : ∀ g : SUN N,
        Φpart S (Function.update U e₀ g) =
          Function.update (Φpart (insert e₀ S) U) e₀
            (blockCornerHolonomy U e₀.1 * g *
              (blockCornerHolonomy U (shiftSite e₀.1 e₀.2))⁻¹) := by
      intro g; funext e
      by_cases he : e = e₀
      · subst he
        rw [Function.update_self]
        dsimp only [Φpart]
        simp [he₀_nt, he₀_notMem, blockAxialGaugeFix, gaugeTransform,
          blockCornerHolonomy_update_of_not_tree_b43 U he₀_nt g]
      · rw [Function.update_of_ne he]
        dsimp only [Φpart]
        by_cases ht : isBlockTreeLink e = true
        · simp [ht]
        · have hmem_iff : e ∈ insert e₀ S ↔ e ∈ S := by simp [he]
          by_cases hmem : e ∈ S
          · have hmem' : e ∈ insert e₀ S := hmem_iff.mpr hmem
            simp [ht, hmem, hmem', Function.update_of_ne he]
          · have hmem' : e ∉ insert e₀ S := fun h => hmem (hmem_iff.mp h)
            simp only [ht, hmem, hmem', ↓reduceIte, blockAxialGaugeFix, gaugeTransform,
              blockCornerHolonomy_update_of_not_tree_b43 U he₀_nt g,
              Function.update_of_ne he]
    simp_rw [hupd_ins, hupd_S]
    let Ψ : SUN N → ℝ := fun Z => F (Function.update (Φpart (insert e₀ S) U) e₀ Z)
    let hL : SUN N := blockCornerHolonomy U e₀.1
    let hR : SUN N := (blockCornerHolonomy U (shiftSite e₀.1 e₀.2))⁻¹
    change (∫ g : SUN N, Ψ g ∂(sunHaar N)) = ∫ g : SUN N, Ψ (hL * g * hR) ∂(sunHaar N)
    symm
    have hassoc : (fun g : SUN N => Ψ (hL * g * hR)) =
        fun g : SUN N => (fun Z : SUN N => Ψ (Z * hR)) (hL * g) := by
      funext g; rfl
    rw [hassoc, integral_mul_left_eq_self (μ := sunHaar N) (fun Z : SUN N => Ψ (Z * hR)) hL,
      integral_mul_right_eq_self (μ := sunHaar N) Ψ hR]
  have hmain := hind Sall (Finset.Subset.refl _)
  simp_rw [hΦ_all, hΦ_empty] at hmain
  exact hmain.symm

private theorem integral_blockTreeProject_eq_spliceCoarseBackbone_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF : Continuous F) :
    (∫ U : GaugeConfig N (fun α => 2 * M α),
        F (blockTreeProject U) ∂(configHaar N (fun α => 2 * M α))) =
      ∫ V : GaugeConfig N M,
        (∫ W : GaugeConfig N (fun α => 2 * M α),
          F (spliceCoarseBackbone V W) ∂(configHaar N (fun α => 2 * M α)))
        ∂(configHaar N M) := by
  classical
  let Ψpart : Finset (Link4D M) →
      GaugeConfig N M → GaugeConfig N (fun α => 2 * M α) →
      GaugeConfig N (fun α => 2 * M α) :=
    fun T V W e =>
      if isBlockTreeLink e = true then 1
      else if isCoarseBackboneLink e = true ∧ (blockCoarseSite e.1, e.2) ∈ T
        then V (blockCoarseSite e.1, e.2)
      else W e
  have hΨ_cont : ∀ T,
      Continuous (fun p : GaugeConfig N M × GaugeConfig N (fun α => 2 * M α) =>
        Ψpart T p.1 p.2) := fun T => by
    refine continuous_pi fun e => ?_
    dsimp only [Ψpart]
    by_cases ht : isBlockTreeLink e = true
    · simp only [ht, ↓reduceIte]; exact continuous_const
    · by_cases hb : isCoarseBackboneLink e = true ∧ (blockCoarseSite e.1, e.2) ∈ T
      · simp [ht, hb]
        exact (continuous_apply (blockCoarseSite e.1, e.2)).comp continuous_fst
      · simp [ht, hb]
        exact (continuous_apply e).comp continuous_snd
  have hΨ_empty : ∀ V W, Ψpart ∅ V W = blockTreeProject W := by
    intro V W; funext e
    dsimp only [Ψpart]
    unfold blockTreeProject
    by_cases ht : isBlockTreeLink e = true <;> simp [ht]
  have hΨ_univ : ∀ V W, Ψpart Finset.univ V W = spliceCoarseBackbone V W := by
    intro V W; funext e
    dsimp only [Ψpart]
    unfold spliceCoarseBackbone
    by_cases ht : isBlockTreeLink e = true
    · simp [ht]
    · by_cases hb : isCoarseBackboneLink e = true <;> simp [ht, hb]
  have hind : ∀ (T : Finset (Link4D M)),
      (∫ V : GaugeConfig N M,
        (∫ W : GaugeConfig N (fun α => 2 * M α),
          F (Ψpart T V W) ∂(configHaar N (fun α => 2 * M α)))
        ∂(configHaar N M)) =
      ∫ V : GaugeConfig N M,
        (∫ W : GaugeConfig N (fun α => 2 * M α),
          F (Ψpart ∅ V W) ∂(configHaar N (fun α => 2 * M α)))
        ∂(configHaar N M) := by
    intro T
    refine Finset.induction_on T rfl ?_
    intro ec₀ T hec₀_notMem ih
    rw [← ih]
    let e₀ : Link4D (fun α => 2 * M α) := coarseBackboneEmbed ec₀
    have he₀_bb : isCoarseBackboneLink e₀ = true := isCoarseBackboneLink_embed_b43 ec₀
    have he₀_nt : ¬ isBlockTreeLink e₀ = true := by
      rw [isBackbone_not_tree_b43 e₀ he₀_bb]; decide
    have he₀_inv : (blockCoarseSite e₀.1, e₀.2) = ec₀ :=
      (coarseBackboneEquiv_b43 M).left_inv ec₀
    have hunique_bb : ∀ e : Link4D (fun α => 2 * M α),
        isCoarseBackboneLink e = true →
        ((blockCoarseSite e.1, e.2) = ec₀ ↔ e = e₀) := by
      intro e heb
      constructor
      · intro h_eq
        have hr := (coarseBackboneEquiv_b43 M).right_inv ⟨e, heb⟩
        have h1 : coarseBackboneEmbed (blockCoarseSite e.1, e.2) = e :=
          congrArg Subtype.val hr
        rw [h_eq] at h1
        exact h1.symm
      · intro h_eq; subst h_eq; exact he₀_inv
    have hmatch : ∀ (V : GaugeConfig N M) (W : GaugeConfig N (fun α => 2 * M α)) (g : SUN N),
        Ψpart (insert ec₀ T) (Function.update V ec₀ g) W =
          Ψpart T V (Function.update W e₀ g) := by
      intro V W g; funext e
      dsimp only [Ψpart]
      by_cases ht : isBlockTreeLink e = true
      · simp [ht]
      · simp only [ht]
        by_cases he : e = e₀
        · subst he
          simp [he₀_bb, he₀_inv, hec₀_notMem]
        · rw [Function.update_of_ne he]
          by_cases heb : isCoarseBackboneLink e = true
          · have hne_ec : (blockCoarseSite e.1, e.2) ≠ ec₀ :=
              fun h => he ((hunique_bb e heb).mp h)
            simp [heb, hne_ec]
          · simp [heb]
    have houter_cont :
        Continuous (fun V : GaugeConfig N M =>
          ∫ W : GaugeConfig N (fun α => 2 * M α),
            F (Ψpart (insert ec₀ T) V W) ∂(configHaar N (fun α => 2 * M α))) := by
      have hc := continuous_parametric_integral_of_continuous
        (μ := configHaar N (fun α => 2 * M α))
        (f := fun (V : GaugeConfig N M) (W : GaugeConfig N (fun α => 2 * M α)) =>
          F (Ψpart (insert ec₀ T) V W))
        (hF.comp (hΨ_cont (insert ec₀ T)))
        (s := Set.univ) isCompact_univ
      simpa only [Measure.restrict_univ] using hc
    rw [integral_configHaar_eq_integral_update ec₀ houter_cont]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    dsimp only
    have hinner_cont : Continuous (fun W : GaugeConfig N (fun α => 2 * M α) =>
        F (Ψpart T V W)) :=
      hF.comp ((hΨ_cont T).comp (continuous_const.prodMk continuous_id))
    rw [integral_configHaar_eq_integral_update e₀
      (Φ := fun W => F (Ψpart T V W)) hinner_cont]
    simp_rw [hmatch V]
    have hswap_cont :
        Continuous (fun p : SUN N × GaugeConfig N (fun α => 2 * M α) =>
          F (Ψpart T V (Function.update p.2 e₀ p.1))) := by
      refine hinner_cont.comp (continuous_pi fun e => ?_)
      by_cases he : e = e₀
      · subst he; simp only [Function.update_self]; exact continuous_fst
      · simp only [Function.update_of_ne he]; exact (continuous_apply e).comp continuous_snd
    have hswap_int :
        Integrable (Function.uncurry fun (g : SUN N)
            (W : GaugeConfig N (fun α => 2 * M α)) =>
          F (Ψpart T V (Function.update W e₀ g)))
          ((sunHaar N).prod (configHaar N (fun α => 2 * M α))) := by
      have hfn : (Function.uncurry fun (g : SUN N)
            (W : GaugeConfig N (fun α => 2 * M α)) =>
          F (Ψpart T V (Function.update W e₀ g))) =
          fun p : SUN N × GaugeConfig N (fun α => 2 * M α) =>
            F (Ψpart T V (Function.update p.2 e₀ p.1)) := by
        funext ⟨g, W⟩; rfl
      rw [hfn]
      exact hswap_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact integral_integral_swap hswap_int
  have hmain := hind Finset.univ
  simp_rw [hΨ_univ, hΨ_empty] at hmain
  rw [hmain]
  simp [Measure.real, measure_univ]

private theorem integral_spliceCoarseBackbone_eq_dressCoarseProlongation_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (V : GaugeConfig N M)
    {F : GaugeConfig N (fun α => 2 * M α) → ℝ} :
    (∫ W : GaugeConfig N (fun α => 2 * M α),
        F (spliceCoarseBackbone V W) ∂(configHaar N (fun α => 2 * M α))) =
      ∫ W : GaugeConfig N (fun α => 2 * M α),
        F (dressCoarseProlongation V W) ∂(configHaar N (fun α => 2 * M α)) := by
  have hmul : ∀ W : GaugeConfig N (fun α => 2 * M α),
      dressCoarseProlongation V W = spliceCoarseBackbone V (W * prolongCoarseConfig V) := by
    intro W; funext e
    unfold dressCoarseProlongation spliceCoarseBackbone
    by_cases ht : isBlockTreeLink e = true
    · simp [ht]
    · by_cases hb : isCoarseBackboneLink e = true <;> simp [ht, hb]
  simp_rw [hmul]
  exact (integral_mul_right_eq_self (μ := configHaar N (fun α => 2 * M α))
    (fun W => F (spliceCoarseBackbone V W)) (prolongCoarseConfig V)).symm

/-- **Exact `15 + 4 + 45 = 64` Block-Axial Partition and Non-Perturbative Haar Gauge Elimination &
Coarse-Fiber Factorization Theorem**:
1. The `64 ∏_α M_α` fine links on `Link4D (fun α => 2 * M α)` decompose disjointly into
   `15 ∏_α M_α` intra-block spanning-tree links (`isBlockTreeLink`), `4 ∏_α M_α` coarse backbone
   links (`isCoarseBackboneLink`), and `45 ∏_α M_α` ultraviolet fluctuation chord links
   (`isUVChordLink`);
2. `pureDecimatedGaugeConfig` is pointwise invariant under `blockAxialGaugeFix`, evaluates on
   `blockTreeProject U` directly to the single backbone link `U (coarseBackboneEmbed ec)`, and
   satisfies `pureDecimatedGaugeConfig (spliceCoarseBackbone V W) = V`,
   `pureDecimatedGaugeConfig (dressCoarseProlongation V W) = V`, and
   `dressCoarseProlongation V 1 = prolongCoarseConfig V`;
3. For **every** continuous function `F : GaugeConfig N (fun α => 2 * M α) → ℝ` (whether
   gauge-invariant or not), integrating `F (blockAxialGaugeFix U)` over `configHaar N (2 • M)`
   eliminates all `15 ∏_α M_α` intra-block tree integrals (`= ∫ F (blockTreeProject U)`) and
   factors across `(configHaar N M) × (configHaar N (2 • M))` via both `spliceCoarseBackbone V W`
   and `dressCoarseProlongation V W`. -/
theorem blockTreeProject_and_spliceCoarseBackbone_exact_haar_elimination
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    (((Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
          (fun e => isBlockTreeLink e = true)).card =
        15 * (∏ α : Fin 4, M α) ∧
      ((Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
          (fun e => isCoarseBackboneLink e = true)).card =
        4 * (∏ α : Fin 4, M α) ∧
      ((Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
          (fun e => isUVChordLink e = true)).card =
        45 * (∏ α : Fin 4, M α)) ∧
    (∀ U : GaugeConfig N (fun α => 2 * M α),
      pureDecimatedGaugeConfig (blockAxialGaugeFix U) = pureDecimatedGaugeConfig U ∧
      ∀ ec : Link4D M,
        pureDecimatedGaugeConfig (blockTreeProject U) ec = U (coarseBackboneEmbed ec)) ∧
    (∀ (V : GaugeConfig N M) (W : GaugeConfig N (fun α => 2 * M α)),
      pureDecimatedGaugeConfig (spliceCoarseBackbone V W) = V ∧
      pureDecimatedGaugeConfig (dressCoarseProlongation V W) = V ∧
      blockAxialGaugeFix (spliceCoarseBackbone V W) = spliceCoarseBackbone V W ∧
      blockAxialGaugeFix (dressCoarseProlongation V W) = dressCoarseProlongation V W ∧
      dressCoarseProlongation V (1 : GaugeConfig N (fun α => 2 * M α)) =
        prolongCoarseConfig V) ∧
    (∀ {F : GaugeConfig N (fun α => 2 * M α) → ℝ}, Continuous F →
      (∫ U : GaugeConfig N (fun α => 2 * M α),
          F (blockAxialGaugeFix U) ∂(configHaar N (fun α => 2 * M α))) =
        (∫ U : GaugeConfig N (fun α => 2 * M α),
          F (blockTreeProject U) ∂(configHaar N (fun α => 2 * M α))) ∧
      (∫ U : GaugeConfig N (fun α => 2 * M α),
          F (blockTreeProject U) ∂(configHaar N (fun α => 2 * M α))) =
        (∫ V : GaugeConfig N M,
          (∫ W : GaugeConfig N (fun α => 2 * M α),
            F (spliceCoarseBackbone V W) ∂(configHaar N (fun α => 2 * M α)))
          ∂(configHaar N M)) ∧
      (∀ V : GaugeConfig N M,
        (∫ W : GaugeConfig N (fun α => 2 * M α),
            F (spliceCoarseBackbone V W) ∂(configHaar N (fun α => 2 * M α))) =
          ∫ W : GaugeConfig N (fun α => 2 * M α),
            F (dressCoarseProlongation V W) ∂(configHaar N (fun α => 2 * M α)))) := by
  rcases pureDecimated_algebraic_identities_b43 (N := N) (M := M) with
    ⟨hpure_ax, hpure_tree, hsp, hdress1⟩
  refine ⟨card_links_partition_b43, fun U => ⟨hpure_ax U, hpure_tree U⟩,
    fun V W => ⟨(hsp V W).1, (hsp V W).2.1, (hsp V W).2.2.1, (hsp V W).2.2.2, hdress1 V⟩,
    fun hF => ⟨integral_blockAxialGaugeFix_eq_blockTreeProject_b43 hF,
      integral_blockTreeProject_eq_spliceCoarseBackbone_b43 hF,
      fun V => integral_spliceCoarseBackbone_eq_dressCoarseProlongation_b43 V⟩⟩

/-! ## Section 2: Exact Non-Perturbative Wilson–Balaban Effective RG Action (`effectiveRGAction`)
and Two-Sided `45 (N² - 1)` Lie-Dimensional Coercive Action Sandwich -/

private instance instNeZeroTwoMul_b43 {m : ℕ} [NeZero m] : NeZero (2 * m) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩

/-- Exact coarse Wilson–Balaban effective Boltzmann weight on `GaugeConfig N M` obtained by
integrating out all `45 (N² - 1) ∏_α M_α` ultraviolet fluctuation degrees of freedom in Balaban
`2^4` block-axial gauge at fixed coarse configuration `V : GaugeConfig N M`. -/
noncomputable def effectiveRGBoltzmannWeight {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) (V : GaugeConfig N M) : ℝ :=
  ∫ W : GaugeConfig N (fun α => 2 * M α),
    boltzmannWeight β (spliceCoarseBackbone V W) ∂(configHaar N (fun α => 2 * M α))

/-- Exact non-perturbative Wilson–Balaban effective RG action
`S_eff(β, V) = -ln(effectiveRGBoltzmannWeight β V)` on `GaugeConfig N M`. -/
noncomputable def effectiveRGAction {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) (V : GaugeConfig N M) : ℝ :=
  -Real.log (effectiveRGBoltzmannWeight β V)

/-- Expectation `<O>^{eff}_{N, M, β}` of a coarse observable `O : GaugeConfig N M → ℝ` with respect
to the exact Wilson–Balaban effective RG probability measure on `GaugeConfig N M`. -/
noncomputable def effectiveRGExpectation {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) (O : GaugeConfig N M → ℝ) : ℝ :=
  (∫ V : GaugeConfig N M, O V * effectiveRGBoltzmannWeight β V ∂(configHaar N M)) /
    (∫ V : GaugeConfig N M, effectiveRGBoltzmannWeight β V ∂(configHaar N M))

/-- Connected two-point Euclidean temporal correlator of a coarse observable
`O : GaugeConfig N M → ℝ` at coarse integer lag `τ : ℕ` under the exact Wilson–Balaban effective RG
measure on `GaugeConfig N M`. -/
noncomputable def effectiveRGConnectedCorrelator {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) (O : GaugeConfig N M → ℝ) (τ : ℕ) : ℝ :=
  effectiveRGExpectation β (fun V => O V * O (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)) -
    (effectiveRGExpectation β O) ^ 2

/-- Explicit `N`-only lower-bound zero-point entropy constant in the one-step `2×` Wilson–Balaban
effective RG action sandwich. -/
noncomputable def rgEffectiveLowerOffset (N : ℕ) : ℝ :=
  45 * Real.log (sunGaussPeelConst N) +
    ((45 * ((N : ℝ) ^ 2 - 1)) / 2) * Real.log 2

/-- Explicit `(N, η)`-dependent upper-bound zero-point entropy constant in the one-step `2×`
Wilson–Balaban effective RG action sandwich. -/
noncomputable def rgEffectiveUpperOffset (N : ℕ) (η : ℝ) : ℝ :=
  (768 * (1 + 1 / η)) / (N : ℝ) -
    45 * Real.log
      (sunLieLowerConst N *
        (min 1 (16 * (N : ℝ) ^ 2 / (sunLieChartDenom N : ℝ))) ^ (N ^ 2 - 1))

private theorem continuous_spliceCoarseBackbone_b43 {N : ℕ} {M : Fin 4 → ℕ} :
    Continuous (fun p : GaugeConfig N M × GaugeConfig N (fun α => 2 * M α) =>
      spliceCoarseBackbone p.1 p.2) := by
  refine continuous_pi fun e => ?_
  unfold spliceCoarseBackbone
  by_cases ht : isBlockTreeLink e = true
  · simp only [ht, ↓reduceIte]; exact continuous_const
  · by_cases hb : isCoarseBackboneLink e = true
    · simp [ht, hb]
      exact (continuous_apply (blockCoarseSite e.1, e.2)).comp continuous_fst
    · simp [ht, hb]
      exact (continuous_apply e).comp continuous_snd

private theorem continuous_effectiveRGBoltzmannWeight_b43 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (β : ℝ) :
    Continuous (effectiveRGBoltzmannWeight (N := N) (M := M) β) := by
  have hc := continuous_parametric_integral_of_continuous
    (μ := configHaar N (fun α => 2 * M α))
    (f := fun (V : GaugeConfig N M) (W : GaugeConfig N (fun α => 2 * M α)) =>
      boltzmannWeight β (spliceCoarseBackbone V W))
    ((continuous_boltzmannWeight β).comp continuous_spliceCoarseBackbone_b43)
    (s := Set.univ) isCompact_univ
  unfold effectiveRGBoltzmannWeight
  simpa only [Measure.restrict_univ] using hc

private theorem effectiveRGBoltzmannWeight_pos_b43 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (β : ℝ) (V : GaugeConfig N M) :
    0 < effectiveRGBoltzmannWeight β V := by
  unfold effectiveRGBoltzmannWeight
  have hcont : Continuous (fun W : GaugeConfig N (fun α => 2 * M α) =>
      boltzmannWeight β (spliceCoarseBackbone V W)) :=
    (continuous_boltzmannWeight β).comp
      (continuous_spliceCoarseBackbone_b43.comp
        (Continuous.prodMk (continuous_const (y := V)) continuous_id))
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _)
    (fun _ => le_of_lt (boltzmannWeight_pos β _))
    (ne_of_gt (boltzmannWeight_pos β (spliceCoarseBackbone V 1)))

private theorem continuous_effectiveRGAction_b43 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (β : ℝ) :
    Continuous (effectiveRGAction (N := N) (M := M) β) := by
  unfold effectiveRGAction
  exact ((continuous_effectiveRGBoltzmannWeight_b43 β).log fun V =>
    ne_of_gt (effectiveRGBoltzmannWeight_pos_b43 β V)).neg

private theorem integral_effectiveRGBoltzmannWeight_eq_partition_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ) :
    (∫ V : GaugeConfig N M, effectiveRGBoltzmannWeight β V ∂(configHaar N M)) =
      partitionFunction N (fun α => 2 * M α) β := by
  have hsec := blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
    (N := N) (M := M)
  have hbw_ax : ∀ U : GaugeConfig N (fun α => 2 * M α),
      boltzmannWeight β (blockAxialGaugeFix U) = boltzmannWeight β U := by
    intro U
    unfold boltzmannWeight
    rw [(hsec.2.1 U).2.1 β]
  unfold partitionFunction effectiveRGBoltzmannWeight
  calc (∫ V : GaugeConfig N M,
          (∫ W : GaugeConfig N (fun α => 2 * M α),
            boltzmannWeight β (spliceCoarseBackbone V W) ∂(configHaar N (fun α => 2 * M α)))
          ∂(configHaar N M))
      = ∫ U : GaugeConfig N (fun α => 2 * M α),
          boltzmannWeight β (blockTreeProject U) ∂(configHaar N (fun α => 2 * M α)) :=
        (integral_blockTreeProject_eq_spliceCoarseBackbone_b43 (continuous_boltzmannWeight β)).symm
    _ = ∫ U : GaugeConfig N (fun α => 2 * M α),
          boltzmannWeight β (blockAxialGaugeFix U) ∂(configHaar N (fun α => 2 * M α)) :=
        (integral_blockAxialGaugeFix_eq_blockTreeProject_b43 (continuous_boltzmannWeight β)).symm
    _ = ∫ U : GaugeConfig N (fun α => 2 * M α),
          boltzmannWeight β U ∂(configHaar N (fun α => 2 * M α)) := by
        simp_rw [hbw_ax]

private theorem continuous_pureDecimatedGaugeConfig_b43 {N : ℕ} {M : Fin 4 → ℕ} :
    Continuous (pureDecimatedGaugeConfig (N := N) (M := M)) := by
  refine continuous_pi fun ec => ?_
  unfold pureDecimatedGaugeConfig
  exact (continuous_apply _).mul (continuous_apply _)

private theorem wilsonExpectation_pureDecimated_eq_effectiveRGExpectation_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {O : GaugeConfig N M → ℝ} (hO : Continuous O) :
    wilsonExpectation N (fun α => 2 * M α) β (fun U => O (pureDecimatedGaugeConfig U)) =
      effectiveRGExpectation β O := by
  have hsec := blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
    (N := N) (M := M)
  rcases pureDecimated_algebraic_identities_b43 (N := N) (M := M) with
    ⟨hpure_ax, _, hsp, _⟩
  let F : GaugeConfig N (fun α => 2 * M α) → ℝ :=
    fun U => O (pureDecimatedGaugeConfig U) * boltzmannWeight β U
  have hF_cont : Continuous F :=
    (hO.comp continuous_pureDecimatedGaugeConfig_b43).mul (continuous_boltzmannWeight β)
  have hF_ax : ∀ U, F (blockAxialGaugeFix U) = F U := by
    intro U
    dsimp only [F]
    rw [hpure_ax U]
    unfold boltzmannWeight
    rw [(hsec.2.1 U).2.1 β]
  unfold wilsonExpectation effectiveRGExpectation
  rw [integral_effectiveRGBoltzmannWeight_eq_partition_b43 β]
  congr 1
  change (∫ U, F U ∂(configHaar N (fun α => 2 * M α))) = _
  calc (∫ U, F U ∂(configHaar N (fun α => 2 * M α)))
      = ∫ U, F (blockAxialGaugeFix U) ∂(configHaar N (fun α => 2 * M α)) := by
          simp_rw [hF_ax]
    _ = ∫ U, F (blockTreeProject U) ∂(configHaar N (fun α => 2 * M α)) :=
          integral_blockAxialGaugeFix_eq_blockTreeProject_b43 hF_cont
    _ = ∫ V : GaugeConfig N M,
          (∫ W : GaugeConfig N (fun α => 2 * M α),
            F (spliceCoarseBackbone V W) ∂(configHaar N (fun α => 2 * M α)))
          ∂(configHaar N M) :=
          integral_blockTreeProject_eq_spliceCoarseBackbone_b43 hF_cont
    _ = ∫ V : GaugeConfig N M,
          O V * effectiveRGBoltzmannWeight β V ∂(configHaar N M) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
          dsimp only [F, effectiveRGBoltzmannWeight]
          have hpt : ∀ W : GaugeConfig N (fun α => 2 * M α),
              O (pureDecimatedGaugeConfig (spliceCoarseBackbone V W)) *
                boltzmannWeight β (spliceCoarseBackbone V W) =
              O V * boltzmannWeight β (spliceCoarseBackbone V W) := fun W => by
            rw [(hsp V W).1]
          simp_rw [hpt]
          exact integral_const_mul (O V) _

private theorem embedEvenSite_timeShiftSite_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (τ : ℕ) (y : Site4D M) :
    embedEvenSite (timeShiftSite ((τ : ZMod (M 0))) y) =
      timeShiftSite (((2 * τ : ℕ) : ZMod (2 * M 0))) (embedEvenSite y) := by
  ext α
  by_cases hα : α = 0
  · subst hα
    simp only [embedEvenSite, timeShiftSite, Function.update_self]
    have hadd : y 0 + (τ : ZMod (M 0)) = (((y 0).val + τ : ℕ) : ZMod (M 0)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [hadd]
    have hval : ((((y 0).val + τ : ℕ) : ZMod (M 0))).val = ((y 0).val + τ) % (M 0) :=
      ZMod.val_natCast (M 0) ((y 0).val + τ)
    rw [hval]
    have hmod2 : 2 * (((y 0).val + τ) % (M 0)) =
        (2 * (y 0).val + 2 * τ) % (2 * M 0) := by
      have hdiv := Nat.div_add_mod ((y 0).val + τ) (M 0)
      have hlt : ((y 0).val + τ) % (M 0) < M 0 := Nat.mod_lt _ (NeZero.pos (M 0))
      have hlt2 : 2 * (((y 0).val + τ) % (M 0)) < 2 * M 0 := by omega
      have heq : 2 * (y 0).val + 2 * τ =
          (2 * M 0) * (((y 0).val + τ) / (M 0)) + 2 * (((y 0).val + τ) % (M 0)) := by
        linarith
      rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt2]
    rw [hmod2, ZMod.natCast_mod (2 * (y 0).val + 2 * τ) (2 * M 0), Nat.cast_add]
  · simp [embedEvenSite, timeShiftSite, Function.update_of_ne hα]

private theorem timeShiftSite_shiftSite_b43 {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (x : Site4D L) (μ : Fin 4) :
    timeShiftSite τ (shiftSite x μ) = shiftSite (timeShiftSite τ x) μ := by
  ext α
  by_cases hα0 : α = 0
  · subst hα0
    by_cases hμ0 : μ = 0
    · subst hμ0
      simp only [timeShiftSite, shiftSite, Function.update_self]
      ring
    · simp [timeShiftSite, shiftSite, Function.update_of_ne (Ne.symm hμ0)]
  · by_cases hαμ : α = μ
    · subst hαμ
      simp [timeShiftSite, shiftSite, Function.update_of_ne hα0]
    · simp [timeShiftSite, shiftSite, Function.update_of_ne hα0, Function.update_of_ne hαμ]

private theorem pureDecimated_timeShiftConfig_b43 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (τ : ℕ) (U : GaugeConfig N (fun α => 2 * M α)) :
    pureDecimatedGaugeConfig
        (timeShiftConfig (((2 * τ : ℕ) : ZMod (2 * M 0))) U) =
      timeShiftConfig ((τ : ZMod (M 0))) (pureDecimatedGaugeConfig U) := by
  funext ⟨y, μ⟩
  simp only [pureDecimatedGaugeConfig, timeShiftConfig_apply]
  rw [embedEvenSite_timeShiftSite_b43 τ y, timeShiftSite_shiftSite_b43]

private theorem sliceConnectedCorrelator_eq_expect_mul_sub_sq_b43
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {A : GaugeConfig N L → ℝ} (hA : Continuous A) (t : ℕ) :
    sliceConnectedCorrelator N L β A t =
      wilsonExpectation N L β (fun U => A U * A (timeShiftConfig ((t : ZMod (L 0))) U)) -
        (wilsonExpectation N L β A) ^ 2 := by
  unfold sliceConnectedCorrelator
  let τz : ZMod (L 0) := (t : ZMod (L 0))
  let μA : ℝ := wilsonExpectation N L β A
  let At : GaugeConfig N L → ℝ := fun U => A (timeShiftConfig τz U)
  have hAt_cont : Continuous At := hA.comp (continuous_timeShiftConfig τz)
  have hbw : Continuous (boltzmannWeight (N := N) (L := L) β) := continuous_boltzmannWeight β
  have hint_prod : Integrable (fun U => (A U * At U) * boltzmannWeight β U) (configHaar N L) :=
    ((hA.mul hAt_cont).mul hbw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_A : Integrable (fun U => A U * boltzmannWeight β U) (configHaar N L) :=
    (hA.mul hbw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_At : Integrable (fun U => At U * boltzmannWeight β U) (configHaar N L) :=
    (hAt_cont.mul hbw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_c : Integrable (fun U => μA ^ 2 * boltzmannWeight β U) (configHaar N L) :=
    (continuous_const.mul hbw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp_At : wilsonExpectation N L β At = μA :=
    wilsonExpectation_timeShiftConfig β τz A
  have hexp_c : wilsonExpectation N L β (fun _ => μA ^ 2) = μA ^ 2 :=
    wilsonExpectation_const β (μA ^ 2)
  have hsplit :
      wilsonExpectation N L β (fun U => (A U - μA) * (At U - μA)) =
        wilsonExpectation N L β (fun U => A U * At U) -
          μA * wilsonExpectation N L β A -
          μA * wilsonExpectation N L β At +
          wilsonExpectation N L β (fun _ => μA ^ 2) := by
    unfold wilsonExpectation
    have hpt : (fun U => ((A U - μA) * (At U - μA)) * boltzmannWeight β U) =
        fun U => (((A U * At U) * boltzmannWeight β U -
          μA * (A U * boltzmannWeight β U)) -
          μA * (At U * boltzmannWeight β U)) +
          (μA ^ 2 * boltzmannWeight β U) := by
      funext U; ring
    have hint1 : Integrable (fun U =>
        (A U * At U) * boltzmannWeight β U - μA * (A U * boltzmannWeight β U))
        (configHaar N L) := hint_prod.sub (hint_A.const_mul μA)
    have hint2 : Integrable (fun U =>
        ((A U * At U) * boltzmannWeight β U - μA * (A U * boltzmannWeight β U)) -
          μA * (At U * boltzmannWeight β U))
        (configHaar N L) := hint1.sub (hint_At.const_mul μA)
    rw [hpt,
      integral_add hint2 hint_c,
      integral_sub hint1 (hint_At.const_mul μA),
      integral_sub hint_prod (hint_A.const_mul μA),
      integral_const_mul, integral_const_mul]
    ring
  change wilsonExpectation N L β (fun U => (A U - μA) * (At U - μA)) =
    wilsonExpectation N L β (fun U => A U * At U) - μA ^ 2
  rw [hsplit, hexp_At, hexp_c]
  dsimp only [μA]
  ring

private theorem sliceConnectedCorrelator_pureDecimated_eq_effectiveRG_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {O : GaugeConfig N M → ℝ} (hO : Continuous O) (τ : ℕ) :
    sliceConnectedCorrelator N (fun α => 2 * M α) β
        (fun U => O (pureDecimatedGaugeConfig U)) (2 * τ) =
      effectiveRGConnectedCorrelator β O τ := by
  rw [sliceConnectedCorrelator_eq_expect_mul_sub_sq_b43 β
    (A := fun U => O (pureDecimatedGaugeConfig U))
    (hO.comp continuous_pureDecimatedGaugeConfig_b43) (2 * τ)]
  unfold effectiveRGConnectedCorrelator
  have h1 := wilsonExpectation_pureDecimated_eq_effectiveRGExpectation_b43
    (N := N) (M := M) β hO
  let O2 : GaugeConfig N M → ℝ :=
    fun V => O V * O (timeShiftConfig ((τ : ZMod (M 0))) V)
  have hO2_cont : Continuous O2 :=
    hO.mul (hO.comp (continuous_timeShiftConfig _))
  have h2 := wilsonExpectation_pureDecimated_eq_effectiveRGExpectation_b43
    (N := N) (M := M) β hO2_cont
  have hfn :
      (fun U : GaugeConfig N (fun α => 2 * M α) =>
        O (pureDecimatedGaugeConfig U) *
          O (pureDecimatedGaugeConfig
            (timeShiftConfig (((2 * τ : ℕ) : ZMod (2 * M 0))) U))) =
      fun U => O2 (pureDecimatedGaugeConfig U) := by
    funext U
    dsimp only [O2]
    rw [pureDecimated_timeShiftConfig_b43 τ U]
  rw [hfn, h2, h1]

private theorem blockCoarseSite_shiftSite_of_even_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {x : Site4D (fun α => 2 * M α)} {μ : Fin 4} (hev : (x μ).val % 2 = 0) :
    blockCoarseSite (shiftSite x μ) = blockCoarseSite x := by
  ext α
  apply ZMod.val_injective
  rw [blockCoarseSite_val_b43, blockCoarseSite_val_b43]
  by_cases hα : α = μ
  · subst hα
    simp only [shiftSite, Function.update_self]
    have hx : (x α).val < 2 * M α := (x α).val_lt
    have hlt : (x α).val + 1 < 2 * M α := by omega
    have h1 : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (2 * M α)) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast_of_lt hlt]
    omega
  · simp [shiftSite, Function.update_of_ne hα]

private theorem integral_gaugeTransform_eq_self_b43 {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (Γ : Site4D L → SUN N)
    (F : GaugeConfig N L → ℝ) :
    (∫ W : GaugeConfig N L, F (gaugeTransform Γ W) ∂(configHaar N L)) =
      ∫ W : GaugeConfig N L, F W ∂(configHaar N L) := by
  let Lcfg : GaugeConfig N L := fun e => Γ e.1
  let Rcfg : GaugeConfig N L := fun e => (Γ (shiftSite e.1 e.2))⁻¹
  have hmul : ∀ W : GaugeConfig N L, gaugeTransform Γ W = Lcfg * W * Rcfg := by
    intro W; funext e; rfl
  simp_rw [hmul]
  have hassoc : (fun W : GaugeConfig N L => F (Lcfg * W * Rcfg)) =
      fun W => (fun Z : GaugeConfig N L => F (Z * Rcfg)) (Lcfg * W) := by
    funext W; rfl
  rw [hassoc,
    integral_mul_left_eq_self (μ := configHaar N L) (fun Z => F (Z * Rcfg)) Lcfg,
    integral_mul_right_eq_self (μ := configHaar N L) F Rcfg]

private theorem integral_timeShiftConfig_eq_self_b43 {N : ℕ} {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (τ : ZMod (L 0))
    (F : GaugeConfig N L → ℝ) :
    (∫ W : GaugeConfig N L, F (timeShiftConfig τ W) ∂(configHaar N L)) =
      ∫ W : GaugeConfig N L, F W ∂(configHaar N L) :=
  (measurePreserving_timeShiftConfig N L τ).integral_comp' F

private theorem spliceCoarseBackbone_timeShiftConfig_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (τ : ℕ) (V : GaugeConfig N M) (W : GaugeConfig N (fun α => 2 * M α)) :
    spliceCoarseBackbone (timeShiftConfig ((τ : ZMod (M 0))) V)
      (timeShiftConfig (((2 * τ : ℕ) : ZMod ((fun α => 2 * M α) 0))) W) =
    timeShiftConfig (((2 * τ : ℕ) : ZMod ((fun α => 2 * M α) 0)))
      (spliceCoarseBackbone V W) := by
  let τ2 : ZMod ((fun α => 2 * M α) 0) := ((2 * τ : ℕ) : ZMod (2 * M 0))
  have hmod_pres : ∀ (x : Site4D (fun α => 2 * M α)) (α : Fin 4),
      (timeShiftSite τ2 x α).val % 2 = (x α).val % 2 := by
    intro x α
    by_cases hα : α = 0
    · subst hα
      simp only [timeShiftSite, Function.update_self]
      have hadd : x 0 + τ2 = (((x 0).val + 2 * τ : ℕ) : ZMod (2 * M 0)) := by
        dsimp only [τ2]
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hadd, ZMod.val_natCast (2 * M 0) ((x 0).val + 2 * τ),
        Nat.mod_mod_of_dvd _ ⟨M 0, rfl⟩]
      omega
    · simp [timeShiftSite, Function.update_of_ne hα]
  have hcoarse_shift : ∀ (x : Site4D (fun α => 2 * M α)),
      blockCoarseSite (timeShiftSite τ2 x) =
        timeShiftSite ((τ : ZMod (M 0))) (blockCoarseSite x) := by
    intro x; ext α
    by_cases hα : α = 0
    · subst hα
      simp only [blockCoarseSite, timeShiftSite, Function.update_self]
      have hadd : x 0 + τ2 = (((x 0).val + 2 * τ : ℕ) : ZMod (2 * M 0)) := by
        dsimp only [τ2]
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hadd, ZMod.val_natCast (2 * M 0) ((x 0).val + 2 * τ)]
      have hdiv2 : (((x 0).val + 2 * τ) % (2 * M 0)) / 2 =
          ((x 0).val / 2 + τ) % (M 0) := by
        have h2 : (x 0).val + 2 * τ =
            (2 * M 0) * (((x 0).val / 2 + τ) / (M 0)) +
              (2 * (((x 0).val / 2 + τ) % (M 0)) + (x 0).val % 2) := by
          have h1 := Nat.div_add_mod ((x 0).val / 2 + τ) (M 0)
          have hx2 := Nat.div_add_mod (x 0).val 2
          linarith
        have hlt2 : 2 * (((x 0).val / 2 + τ) % (M 0)) + (x 0).val % 2 < 2 * M 0 := by
          have := Nat.mod_lt ((x 0).val / 2 + τ) (NeZero.pos (M 0))
          have := Nat.mod_lt (x 0).val (by decide : 0 < 2)
          omega
        rw [h2, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt2]
        omega
      rw [hdiv2, ZMod.natCast_mod ((x 0).val / 2 + τ) (M 0), Nat.cast_add]
    · simp [blockCoarseSite, timeShiftSite, Function.update_of_ne hα]
  have htree_shift : ∀ e : Link4D (fun α => 2 * M α),
      isBlockTreeLink (timeShiftSite τ2 e.1, e.2) = isBlockTreeLink e := by
    intro e
    apply Bool.eq_iff_iff.mpr
    rw [isBlockTreeLink_iff_b43, isBlockTreeLink_iff_b43]
    simp only [hmod_pres]
  have hbb_shift : ∀ e : Link4D (fun α => 2 * M α),
      isCoarseBackboneLink (timeShiftSite τ2 e.1, e.2) = isCoarseBackboneLink e := by
    intro e
    apply Bool.eq_iff_iff.mpr
    rw [isCoarseBackboneLink_iff_b43, isCoarseBackboneLink_iff_b43]
    simp only [hmod_pres]
  funext ⟨x, μ⟩
  rw [timeShiftConfig_apply]
  unfold spliceCoarseBackbone
  rw [htree_shift (x, μ), hbb_shift (x, μ), hcoarse_shift x]
  by_cases ht : isBlockTreeLink (x, μ) = true
  · simp [ht]
  · have htf : isBlockTreeLink (x, μ) = false := Bool.eq_false_iff.mpr ht
    by_cases hb : isCoarseBackboneLink (x, μ) = true
    · simp only [htf, hb, Bool.false_eq_true, ↓reduceIte]
      exact timeShiftConfig_apply ((τ : ZMod (M 0))) V (blockCoarseSite x) μ
    · have hbf : isCoarseBackboneLink (x, μ) = false := Bool.eq_false_iff.mpr hb
      simp only [htf, hbf, Bool.false_eq_true, ↓reduceIte]
      exact timeShiftConfig_apply (L := fun α => 2 * M α) τ2 W x μ

private theorem spliceCoarseBackbone_prolongCoarseGauge_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (γ_c : Site4D M → SUN N) (V : GaugeConfig N M)
    (W : GaugeConfig N (fun α => 2 * M α)) :
    spliceCoarseBackbone (gaugeTransform γ_c V)
      (gaugeTransform (prolongCoarseGauge γ_c) W) =
    gaugeTransform (prolongCoarseGauge γ_c) (spliceCoarseBackbone V W) := by
  funext e
  unfold spliceCoarseBackbone
  by_cases ht : isBlockTreeLink e = true
  · have hev : (e.1 e.2).val % 2 = 0 := ((isBlockTreeLink_iff_b43 e).mp ht).1
    simp only [ht, ↓reduceIte, gaugeTransform, prolongCoarseGauge,
      blockCoarseSite_shiftSite_of_even_b43 hev, mul_one, mul_inv_cancel]
  · have htf : isBlockTreeLink e = false := Bool.eq_false_iff.mpr ht
    by_cases hb : isCoarseBackboneLink e = true
    · have hrinv := congrArg Subtype.val
        ((coarseBackboneEquiv_b43 M).right_inv ⟨e, hb⟩)
      have he_eq : e = (shiftSite (embedEvenSite (blockCoarseSite e.1)) e.2, e.2) :=
        hrinv.symm
      have hsh : blockCoarseSite (shiftSite e.1 e.2) =
          shiftSite (blockCoarseSite e.1) e.2 := by
        conv_lhs => rw [show e.1 = (shiftSite (embedEvenSite (blockCoarseSite e.1)) e.2)
          from congrArg Prod.fst he_eq]
        rw [shift_shift_embedEvenSite_eq_b43]
        ext α
        apply ZMod.val_injective
        rw [blockCoarseSite_val_b43, embedEvenSite_val_b43]
        omega
      simp [htf, hb, gaugeTransform, prolongCoarseGauge, hsh]
    · have hbf : isCoarseBackboneLink e = false := Bool.eq_false_iff.mpr hb
      simp [htf, hbf, gaugeTransform]

private theorem effectiveRGBoltzmannWeight_gauge_and_timeShift_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ) :
    (∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M),
      effectiveRGBoltzmannWeight β (gaugeTransform γ_c V) =
        effectiveRGBoltzmannWeight β V ∧
      effectiveRGAction β (gaugeTransform γ_c V) = effectiveRGAction β V) ∧
    (∀ (τ : ℕ) (V : GaugeConfig N M),
      effectiveRGBoltzmannWeight β (timeShiftConfig ((τ : ZMod (M 0))) V) =
        effectiveRGBoltzmannWeight β V ∧
      effectiveRGAction β (timeShiftConfig ((τ : ZMod (M 0))) V) =
        effectiveRGAction β V) ∧
    (2 ≤ N → ∀ (μ : Fin 4) (y : Site4D M),
      effectiveRGExpectation (N := N) β (fun V => (axisPolyakovLoopC μ y V).re) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ_c V
    have hbw : effectiveRGBoltzmannWeight β (gaugeTransform γ_c V) =
        effectiveRGBoltzmannWeight β V := by
      unfold effectiveRGBoltzmannWeight
      rw [← integral_gaugeTransform_eq_self_b43 (prolongCoarseGauge γ_c)
        (fun W => boltzmannWeight β (spliceCoarseBackbone (gaugeTransform γ_c V) W))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
      dsimp only [boltzmannWeight]
      rw [spliceCoarseBackbone_prolongCoarseGauge_b43 γ_c V W, wilsonAction_gaugeTransform]
    exact ⟨hbw, by unfold effectiveRGAction; rw [hbw]⟩
  · intro τ V
    have hbw : effectiveRGBoltzmannWeight β (timeShiftConfig ((τ : ZMod (M 0))) V) =
        effectiveRGBoltzmannWeight β V := by
      unfold effectiveRGBoltzmannWeight
      rw [← integral_timeShiftConfig_eq_self_b43
        (((2 * τ : ℕ) : ZMod ((fun α => 2 * M α) 0)))
        (fun W => boltzmannWeight β
          (spliceCoarseBackbone (timeShiftConfig ((τ : ZMod (M 0))) V) W))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
      dsimp only [boltzmannWeight]
      rw [spliceCoarseBackbone_timeShiftConfig_b43 τ V W, wilsonAction_timeShiftConfig]
    exact ⟨hbw, by unfold effectiveRGAction; rw [hbw]⟩
  · intro hN μ y
    have hline_cont_gen : ∀ {L : Fin 4 → ℕ} (n : ℕ) (z : Site4D L),
        Continuous (fun V : GaugeConfig N L => axisLineHolonomy μ z V n) := by
      intro L n
      induction n with
      | zero => intro _; exact continuous_const
      | succ n ih =>
          intro z
          change Continuous (fun V : GaugeConfig N L =>
            axisLineHolonomy μ z V n * V (Function.update z μ (z μ + (n : ZMod (L μ))), μ))
          exact (ih z).mul (continuous_apply _)
    have hcont_poly : Continuous (fun V : GaugeConfig N M => (axisPolyakovLoopC μ y V).re) := by
      unfold axisPolyakovLoopC
      exact Complex.continuous_re.comp
        ((((hline_cont_gen (M μ) y).subtype_val).matrix_trace).div_const _)
    rw [← wilsonExpectation_pureDecimated_eq_effectiveRGExpectation_b43 β hcont_poly]
    have hpull : ∀ U : GaugeConfig N (fun α => 2 * M α),
        axisPolyakovLoopC μ y (pureDecimatedGaugeConfig U) =
          axisPolyakovLoopC μ (embedEvenSite y) U := by
      intro U
      unfold axisPolyakovLoopC
      have hline : ∀ (n : ℕ),
          axisLineHolonomy μ y (pureDecimatedGaugeConfig U) n =
            axisLineHolonomy μ (embedEvenSite y) U (2 * n) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
            have hstep1 : axisLineHolonomy μ y (pureDecimatedGaugeConfig U) (n + 1) =
                axisLineHolonomy μ y (pureDecimatedGaugeConfig U) n *
                  pureDecimatedGaugeConfig U
                    (Function.update y μ (y μ + (n : ZMod (M μ))), μ) := rfl
            have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
            rw [hstep1, ih, h2n]
            change _ = (axisLineHolonomy μ (embedEvenSite y) U (2 * n) *
              U (Function.update (embedEvenSite y) μ
                  (embedEvenSite y μ + ((2 * n : ℕ) : ZMod (2 * M μ))), μ)) *
              U (Function.update (embedEvenSite y) μ
                  (embedEvenSite y μ + ((2 * n + 1 : ℕ) : ZMod (2 * M μ))), μ)
            unfold pureDecimatedGaugeConfig
            dsimp only
            have hem : embedEvenSite (Function.update y μ (y μ + (n : ZMod (M μ)))) =
                Function.update (embedEvenSite y) μ
                  (embedEvenSite y μ + ((2 * n : ℕ) : ZMod (2 * M μ))) := by
              ext α
              by_cases hα : α = μ
              · subst hα
                simp only [embedEvenSite, Function.update_self]
                have hadd : y α + (n : ZMod (M α)) =
                    (((y α).val + n : ℕ) : ZMod (M α)) := by
                  rw [Nat.cast_add, ZMod.natCast_zmod_val]
                rw [hadd, ZMod.val_natCast (M α) ((y α).val + n)]
                have hm2 : 2 * (((y α).val + n) % (M α)) =
                    (2 * (y α).val + 2 * n) % (2 * M α) := by
                  have hd := Nat.div_add_mod ((y α).val + n) (M α)
                  have hlt := Nat.mod_lt ((y α).val + n) (NeZero.pos (M α))
                  have hlt2 : 2 * (((y α).val + n) % (M α)) < 2 * M α := by omega
                  have he : 2 * (y α).val + 2 * n =
                      (2 * M α) * (((y α).val + n) / (M α)) +
                        2 * (((y α).val + n) % (M α)) := by linarith
                  rw [he, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt2]
                rw [hm2, ZMod.natCast_mod (2 * (y α).val + 2 * n) (2 * M α), Nat.cast_add]
              · simp [embedEvenSite, Function.update_of_ne hα]
            have hem_sh :
                shiftSite (Function.update (embedEvenSite y) μ
                  (embedEvenSite y μ + ((2 * n : ℕ) : ZMod (2 * M μ)))) μ =
                Function.update (embedEvenSite y) μ
                  (embedEvenSite y μ + ((2 * n + 1 : ℕ) : ZMod (2 * M μ))) := by
              ext α
              by_cases hα : α = μ
              · subst hα
                simp only [shiftSite, Function.update_self]
                push_cast; ring
              · simp [shiftSite, Function.update_of_ne hα]
            rw [hem, hem_sh, mul_assoc]
      have hM_eq : axisLineHolonomy μ y (pureDecimatedGaugeConfig U) (M μ) =
          axisLineHolonomy μ (embedEvenSite y) U ((fun α => 2 * M α) μ) := hline (M μ)
      rw [hM_eq]
    simp_rw [hpull]
    have hzeroC :
        wilsonExpectationC N (fun α => 2 * M α) β
          (axisPolyakovLoopC μ (embedEvenSite y)) = 0 := by
      have h := (rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability
        (N := N) (L := fun α => 2 * M α)).2.1 hN β 0 μ (embedEvenSite y)
      simpa only [rgIteratedGaugeConfig, Function.iterate_zero, id_eq] using h
    have hre_eq :
        wilsonExpectation N (fun α => 2 * M α) β
            (fun U => (axisPolyakovLoopC μ (embedEvenSite y) U).re) =
          (wilsonExpectationC N (fun α => 2 * M α) β
            (axisPolyakovLoopC μ (embedEvenSite y))).re := by
      unfold wilsonExpectation wilsonExpectationC
      have hintC :
          Integrable (fun U : GaugeConfig N (fun α => 2 * M α) =>
            (boltzmannWeight β U : ℂ) * axisPolyakovLoopC μ (embedEvenSite y) U)
            (configHaar N (fun α => 2 * M α)) := by
        have hc : Continuous (fun U : GaugeConfig N (fun α => 2 * M α) =>
            (boltzmannWeight β U : ℂ) * axisPolyakovLoopC μ (embedEvenSite y) U) :=
          (Complex.continuous_ofReal.comp (continuous_boltzmannWeight β)).mul
            ((((hline_cont_gen (2 * M μ) (embedEvenSite y)).subtype_val).matrix_trace).div_const _)
        exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [Complex.div_ofReal_re]
      congr 1
      have hir := integral_re hintC
      simp only [RCLike.re_eq_complex_re] at hir
      rw [← hir]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
    rw [hre_eq, hzeroC, Complex.zero_re]

/-! ### 45-Stage Block-Axial UV Plaquette Peeling Table and Two-Sided `45 (N² - 1)` Lie-Dimensional
Effective RG Action Sandwich -/

private def planeOfFin6_b43 : Fin 6 → { pq : Fin 4 × Fin 4 // pq.1 < pq.2 }
  | ⟨0, _⟩ => ⟨(0, 1), by decide⟩
  | ⟨1, _⟩ => ⟨(0, 2), by decide⟩
  | ⟨2, _⟩ => ⟨(0, 3), by decide⟩
  | ⟨3, _⟩ => ⟨(1, 2), by decide⟩
  | ⟨4, _⟩ => ⟨(1, 3), by decide⟩
  | ⟨5, _⟩ => ⟨(2, 3), by decide⟩

private theorem planeOfFin6_injective_b43 : Function.Injective planeOfFin6_b43 := by
  decide

private def codeBit_b43 (c : Fin 16) (α : Fin 4) : Nat :=
  (c.val / (2 ^ α.val)) % 2

private def flipCode_b43 (c : Fin 16) (μ : Fin 4) : Fin 16 :=
  let b0 := if μ.val = 0 then 1 - codeBit_b43 c 0 else codeBit_b43 c 0
  let b1 := if μ.val = 1 then 1 - codeBit_b43 c 1 else codeBit_b43 c 1
  let b2 := if μ.val = 2 then 1 - codeBit_b43 c 2 else codeBit_b43 c 2
  let b3 := if μ.val = 3 then 1 - codeBit_b43 c 3 else codeBit_b43 c 3
  ⟨b0 + 2 * b1 + 4 * b2 + 8 * b3, by
    have h0 : b0 < 2 := by dsimp only [b0, codeBit_b43]; split_ifs <;> omega
    have h1 : b1 < 2 := by dsimp only [b1, codeBit_b43]; split_ifs <;> omega
    have h2 : b2 < 2 := by dsimp only [b2, codeBit_b43]; split_ifs <;> omega
    have h3 : b3 < 2 := by dsimp only [b3, codeBit_b43]; split_ifs <;> omega
    omega⟩

private theorem codeBit_flipCode_b43 :
    ∀ (μ : Fin 4) (c : Fin 16) (α : Fin 4),
      codeBit_b43 (flipCode_b43 c μ) α =
        if α = μ then 1 - codeBit_b43 c μ else codeBit_b43 c α := by
  decide

private def isTreeCode_b43 (lt : Fin 16 × Fin 4) : Bool :=
  (codeBit_b43 lt.1 lt.2 == 0) &&
    decide (∀ α : Fin 4, lt.2 < α → codeBit_b43 lt.1 α = 0)

private def isBackboneCode_b43 (lt : Fin 16 × Fin 4) : Bool :=
  (codeBit_b43 lt.1 lt.2 == 1) &&
    decide (∀ α : Fin 4, α ≠ lt.2 → codeBit_b43 lt.1 α = 0)

private def isUVCode_b43 (lt : Fin 16 × Fin 4) : Bool :=
  (!isTreeCode_b43 lt) && (!isBackboneCode_b43 lt)

private def plaqBoundaryCodes_b43 (pt : Fin 16 × Fin 6) (k : Fin 4) : Fin 16 × Fin 4 :=
  let pq := (planeOfFin6_b43 pt.2).1
  match k with
  | ⟨0, _⟩ => (pt.1, pq.1)
  | ⟨1, _⟩ => (flipCode_b43 pt.1 pq.1, pq.2)
  | ⟨2, _⟩ => (flipCode_b43 pt.1 pq.2, pq.1)
  | ⟨3, _⟩ => (pt.1, pq.2)

private def uvStageArray_b43 : Array ((Fin 16 × Fin 4) × (Fin 16 × Fin 6)) := #[
  ((⟨2, by decide⟩, ⟨0, by decide⟩), (⟨0, by decide⟩, ⟨0, by decide⟩)),
  ((⟨4, by decide⟩, ⟨0, by decide⟩), (⟨0, by decide⟩, ⟨1, by decide⟩)),
  ((⟨8, by decide⟩, ⟨0, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩)),
  ((⟨4, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨3, by decide⟩)),
  ((⟨8, by decide⟩, ⟨1, by decide⟩), (⟨0, by decide⟩, ⟨4, by decide⟩)),
  ((⟨8, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨5, by decide⟩)),
  ((⟨3, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩)),
  ((⟨5, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨1, by decide⟩)),
  ((⟨9, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩)),
  ((⟨5, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩)),
  ((⟨9, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨4, by decide⟩)),
  ((⟨9, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨5, by decide⟩)),
  ((⟨3, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨0, by decide⟩)),
  ((⟨6, by decide⟩, ⟨0, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩)),
  ((⟨10, by decide⟩, ⟨0, by decide⟩), (⟨2, by decide⟩, ⟨2, by decide⟩)),
  ((⟨6, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩)),
  ((⟨10, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨4, by decide⟩)),
  ((⟨10, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨5, by decide⟩)),
  ((⟨7, by decide⟩, ⟨0, by decide⟩), (⟨3, by decide⟩, ⟨1, by decide⟩)),
  ((⟨11, by decide⟩, ⟨0, by decide⟩), (⟨3, by decide⟩, ⟨2, by decide⟩)),
  ((⟨7, by decide⟩, ⟨1, by decide⟩), (⟨3, by decide⟩, ⟨3, by decide⟩)),
  ((⟨11, by decide⟩, ⟨1, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩)),
  ((⟨11, by decide⟩, ⟨2, by decide⟩), (⟨3, by decide⟩, ⟨5, by decide⟩)),
  ((⟨5, by decide⟩, ⟨2, by decide⟩), (⟨4, by decide⟩, ⟨1, by decide⟩)),
  ((⟨12, by decide⟩, ⟨0, by decide⟩), (⟨4, by decide⟩, ⟨2, by decide⟩)),
  ((⟨6, by decide⟩, ⟨2, by decide⟩), (⟨4, by decide⟩, ⟨3, by decide⟩)),
  ((⟨12, by decide⟩, ⟨1, by decide⟩), (⟨4, by decide⟩, ⟨4, by decide⟩)),
  ((⟨12, by decide⟩, ⟨2, by decide⟩), (⟨4, by decide⟩, ⟨5, by decide⟩)),
  ((⟨13, by decide⟩, ⟨0, by decide⟩), (⟨5, by decide⟩, ⟨2, by decide⟩)),
  ((⟨7, by decide⟩, ⟨2, by decide⟩), (⟨5, by decide⟩, ⟨3, by decide⟩)),
  ((⟨13, by decide⟩, ⟨1, by decide⟩), (⟨5, by decide⟩, ⟨4, by decide⟩)),
  ((⟨13, by decide⟩, ⟨2, by decide⟩), (⟨5, by decide⟩, ⟨5, by decide⟩)),
  ((⟨14, by decide⟩, ⟨0, by decide⟩), (⟨6, by decide⟩, ⟨2, by decide⟩)),
  ((⟨14, by decide⟩, ⟨1, by decide⟩), (⟨6, by decide⟩, ⟨4, by decide⟩)),
  ((⟨14, by decide⟩, ⟨2, by decide⟩), (⟨6, by decide⟩, ⟨5, by decide⟩)),
  ((⟨15, by decide⟩, ⟨0, by decide⟩), (⟨7, by decide⟩, ⟨2, by decide⟩)),
  ((⟨15, by decide⟩, ⟨1, by decide⟩), (⟨7, by decide⟩, ⟨4, by decide⟩)),
  ((⟨15, by decide⟩, ⟨2, by decide⟩), (⟨7, by decide⟩, ⟨5, by decide⟩)),
  ((⟨9, by decide⟩, ⟨3, by decide⟩), (⟨8, by decide⟩, ⟨2, by decide⟩)),
  ((⟨10, by decide⟩, ⟨3, by decide⟩), (⟨8, by decide⟩, ⟨4, by decide⟩)),
  ((⟨12, by decide⟩, ⟨3, by decide⟩), (⟨8, by decide⟩, ⟨5, by decide⟩)),
  ((⟨11, by decide⟩, ⟨3, by decide⟩), (⟨9, by decide⟩, ⟨4, by decide⟩)),
  ((⟨13, by decide⟩, ⟨3, by decide⟩), (⟨9, by decide⟩, ⟨5, by decide⟩)),
  ((⟨14, by decide⟩, ⟨3, by decide⟩), (⟨10, by decide⟩, ⟨5, by decide⟩)),
  ((⟨15, by decide⟩, ⟨3, by decide⟩), (⟨11, by decide⟩, ⟨5, by decide⟩))
]

private def uvStageTable_b43 (s : Fin 45) : (Fin 16 × Fin 4) × (Fin 16 × Fin 6) :=
  uvStageArray_b43[s.val]'(by have := s.isLt; simp [uvStageArray_b43])

private theorem uvStageTable_dag_certified_b43 :
    (∀ s : Fin 45, isUVCode_b43 (uvStageTable_b43 s).1 = true) ∧
    (∀ s₁ s₂ : Fin 45, (uvStageTable_b43 s₁).1 = (uvStageTable_b43 s₂).1 → s₁ = s₂) ∧
    (∀ s₁ s₂ : Fin 45, (uvStageTable_b43 s₁).2 = (uvStageTable_b43 s₂).2 → s₁ = s₂) ∧
    (∀ s : Fin 45, ∃ k₀ : Fin 4,
      plaqBoundaryCodes_b43 (uvStageTable_b43 s).2 k₀ = (uvStageTable_b43 s).1 ∧
      ∀ k : Fin 4, k ≠ k₀ →
        isUVCode_b43 (plaqBoundaryCodes_b43 (uvStageTable_b43 s).2 k) = false ∨
        ∃ s' : Fin 45, s'.val < s.val ∧
          plaqBoundaryCodes_b43 (uvStageTable_b43 s).2 k = (uvStageTable_b43 s').1) := by
  decide

private def siteParityCode_b43 {M : Fin 4 → ℕ}
    (x : Site4D (fun α => 2 * M α)) : Fin 16 :=
  ⟨((x 0).val % 2) + 2 * ((x 1).val % 2) + 4 * ((x 2).val % 2) + 8 * ((x 3).val % 2),
    by omega⟩

private def decodeFineSite_b43 {M : Fin 4 → ℕ}
    (y : Site4D M) (c : Fin 16) : Site4D (fun α => 2 * M α) :=
  fun α => ((2 * (y α).val + codeBit_b43 c α : ℕ) : ZMod (2 * M α))

private theorem codeBit_lt_two_b43 (c : Fin 16) (α : Fin 4) :
    codeBit_b43 c α < 2 := by
  unfold codeBit_b43; omega

private theorem codeBit_mk4_b43 {b0 b1 b2 b3 : ℕ}
    (h0 : b0 < 2) (h1 : b1 < 2) (h2 : b2 < 2) (h3 : b3 < 2) :
    let c : Fin 16 := ⟨b0 + 2 * b1 + 4 * b2 + 8 * b3, by omega⟩
    codeBit_b43 c 0 = b0 ∧ codeBit_b43 c 1 = b1 ∧
      codeBit_b43 c 2 = b2 ∧ codeBit_b43 c 3 = b3 := by
  intro c
  dsimp only [c, codeBit_b43]
  norm_num
  omega

private theorem codeBit_siteParityCode_b43 {M : Fin 4 → ℕ}
    (x : Site4D (fun α => 2 * M α)) (α : Fin 4) :
    codeBit_b43 (siteParityCode_b43 x) α = (x α).val % 2 := by
  have hm := codeBit_mk4_b43
    (Nat.mod_lt (x 0).val (by decide))
    (Nat.mod_lt (x 1).val (by decide))
    (Nat.mod_lt (x 2).val (by decide))
    (Nat.mod_lt (x 3).val (by decide))
  fin_cases α
  · exact hm.1
  · exact hm.2.1
  · exact hm.2.2.1
  · exact hm.2.2.2

private theorem decodeFineSite_val_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (c : Fin 16) (α : Fin 4) :
    (decodeFineSite_b43 y c α).val = 2 * (y α).val + codeBit_b43 c α := by
  have hy : (y α).val < M α := (y α).val_lt
  have hb := codeBit_lt_two_b43 c α
  have hlt : 2 * (y α).val + codeBit_b43 c α < 2 * M α := by omega
  unfold decodeFineSite_b43
  exact ZMod.val_natCast_of_lt hlt

private theorem decodeFineSite_inj_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {y₁ y₂ : Site4D M} {c₁ c₂ : Fin 16}
    (heq : decodeFineSite_b43 y₁ c₁ = decodeFineSite_b43 y₂ c₂) :
    y₁ = y₂ ∧ c₁ = c₂ := by
  have hval : ∀ α : Fin 4,
      2 * (y₁ α).val + codeBit_b43 c₁ α = 2 * (y₂ α).val + codeBit_b43 c₂ α := fun α => by
    have h := congrArg (fun x => (x α).val) heq
    dsimp only at h
    rwa [decodeFineSite_val_b43, decodeFineSite_val_b43] at h
  have hy_eq : y₁ = y₂ := by
    ext α
    apply ZMod.val_injective
    have h1 := hval α
    have hb1 := codeBit_lt_two_b43 c₁ α
    have hb2 := codeBit_lt_two_b43 c₂ α
    omega
  have hc_eq : c₁ = c₂ := by
    have hb : ∀ α : Fin 4, codeBit_b43 c₁ α = codeBit_b43 c₂ α := fun α => by
      have h1 := hval α
      have hb1 := codeBit_lt_two_b43 c₁ α
      have hb2 := codeBit_lt_two_b43 c₂ α
      omega
    have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
    dsimp only [codeBit_b43] at hb0 hb1 hb2 hb3
    norm_num at hb0 hb1 hb2 hb3
    have hc1_lt := c₁.isLt; have hc2_lt := c₂.isLt
    ext; omega
  exact ⟨hy_eq, hc_eq⟩

private theorem siteParityCode_decodeFineSite_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (c : Fin 16) :
    siteParityCode_b43 (decodeFineSite_b43 y c) = c := by
  have hb : ∀ α : Fin 4,
      codeBit_b43 (siteParityCode_b43 (decodeFineSite_b43 y c)) α = codeBit_b43 c α := fun α => by
    rw [codeBit_siteParityCode_b43, decodeFineSite_val_b43]
    have hlt := codeBit_lt_two_b43 c α
    omega
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  dsimp only [codeBit_b43] at hb0 hb1 hb2 hb3
  norm_num at hb0 hb1 hb2 hb3
  have hc1 := (siteParityCode_b43 (decodeFineSite_b43 y c)).isLt
  have hc2 := c.isLt
  ext; omega

private theorem siteParityCode_shiftSite_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (μ : Fin 4) :
    siteParityCode_b43 (shiftSite x μ) = flipCode_b43 (siteParityCode_b43 x) μ := by
  have hmod : ∀ α : Fin 4,
      (shiftSite x μ α).val % 2 =
        if α = μ then 1 - ((x μ).val % 2) else (x α).val % 2 := by
    intro α
    by_cases hα : α = μ
    · subst hα
      simp only [↓reduceIte, shiftSite, Function.update_self]
      have hx : (x α).val < 2 * M α := (x α).val_lt
      by_cases hlt : (x α).val + 1 < 2 * M α
      · have h1 : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (2 * M α)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast_of_lt hlt]
        omega
      · have heq : (x α).val + 1 = 2 * M α := by omega
        have h1 : x α + 1 = 0 := by
          have hc : (((x α).val + 1 : ℕ) : ZMod (2 * M α)) =
              ((2 * M α : ℕ) : ZMod (2 * M α)) := by rw [heq]
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_self] at hc
          exact hc
        rw [h1, ZMod.val_zero]
        omega
    · simp [hα, shiftSite]
  have hb : ∀ α : Fin 4,
      codeBit_b43 (siteParityCode_b43 (shiftSite x μ)) α =
        codeBit_b43 (flipCode_b43 (siteParityCode_b43 x) μ) α := fun α => by
    rw [codeBit_siteParityCode_b43, hmod α, codeBit_flipCode_b43, codeBit_siteParityCode_b43]
    by_cases hα : α = μ
    · subst hα; simp
    · simp [hα, codeBit_siteParityCode_b43]
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  dsimp only [codeBit_b43] at hb0 hb1 hb2 hb3
  norm_num at hb0 hb1 hb2 hb3
  have hc1 := (siteParityCode_b43 (shiftSite x μ)).isLt
  have hc2 := (flipCode_b43 (siteParityCode_b43 x) μ).isLt
  ext; omega

private theorem isUVChordLink_eq_isUVCode_b43 {M : Fin 4 → ℕ}
    (e : Link4D (fun α => 2 * M α)) :
    isUVChordLink e = isUVCode_b43 (siteParityCode_b43 e.1, e.2) := by
  have ht : isBlockTreeLink e = isTreeCode_b43 (siteParityCode_b43 e.1, e.2) := by
    apply Bool.eq_iff_iff.mpr
    unfold isTreeCode_b43
    rw [isBlockTreeLink_iff_b43]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, codeBit_siteParityCode_b43]
  have hb : isCoarseBackboneLink e = isBackboneCode_b43 (siteParityCode_b43 e.1, e.2) := by
    apply Bool.eq_iff_iff.mpr
    unfold isBackboneCode_b43
    rw [isCoarseBackboneLink_iff_b43]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, codeBit_siteParityCode_b43]
  unfold isUVChordLink isUVCode_b43
  rw [ht, hb]

private def uvPeelPlaq_b43 {M : Fin 4 → ℕ}
    (sy : Fin 45 × Site4D M) : Plaquette4D (fun α => 2 * M α) :=
  let pt := (uvStageTable_b43 sy.1).2
  let pq := planeOfFin6_b43 pt.2
  ⟨(decodeFineSite_b43 sy.2 pt.1, pq.1.1, pq.1.2), pq.2⟩

private theorem uvPeelPlaq_injective_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Function.Injective (uvPeelPlaq_b43 (M := M)) := by
  intro ⟨s₁, y₁⟩ ⟨s₂, y₂⟩ heq
  have h1 := congrArg Subtype.val heq
  dsimp only [uvPeelPlaq_b43] at h1
  have hsite : decodeFineSite_b43 y₁ (uvStageTable_b43 s₁).2.1 =
      decodeFineSite_b43 y₂ (uvStageTable_b43 s₂).2.1 := congrArg Prod.fst h1
  have hdir : (planeOfFin6_b43 (uvStageTable_b43 s₁).2.2).1 =
      (planeOfFin6_b43 (uvStageTable_b43 s₂).2.2).1 := congrArg Prod.snd h1
  have hpq : (uvStageTable_b43 s₁).2.2 = (uvStageTable_b43 s₂).2.2 :=
    planeOfFin6_injective_b43 (Subtype.ext hdir)
  rcases decodeFineSite_inj_b43 hsite with ⟨hy_eq, hc_eq⟩
  have hs : s₁ = s₂ :=
    uvStageTable_dag_certified_b43.2.2.1 s₁ s₂ (Prod.ext hc_eq hpq)
  exact Prod.ext hs hy_eq

private def plaqBoundarySlot_b43 {L : Fin 4 → ℕ}
    (p : Plaquette4D L) (k : Fin 4) : Link4D L :=
  match k with
  | ⟨0, _⟩ => (p.1.1, p.1.2.1)
  | ⟨1, _⟩ => (shiftSite p.1.1 p.1.2.1, p.1.2.2)
  | ⟨2, _⟩ => (shiftSite p.1.1 p.1.2.2, p.1.2.1)
  | ⟨3, _⟩ => (p.1.1, p.1.2.2)

private theorem plaqBoundarySlot_code_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (sy : Fin 45 × Site4D M) (k : Fin 4) :
    (siteParityCode_b43 (plaqBoundarySlot_b43 (uvPeelPlaq_b43 sy) k).1,
      (plaqBoundarySlot_b43 (uvPeelPlaq_b43 sy) k).2) =
    plaqBoundaryCodes_b43 (uvStageTable_b43 sy.1).2 k := by
  fin_cases k <;>
    simp [plaqBoundarySlot_b43, uvPeelPlaq_b43, plaqBoundaryCodes_b43,
      siteParityCode_decodeFineSite_b43, siteParityCode_shiftSite_b43]

private theorem plaqBoundarySlot_injective_in_y_b43 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (s : Fin 45) (k : Fin 4) {y₁ y₂ : Site4D M}
    (heq : plaqBoundarySlot_b43 (uvPeelPlaq_b43 (s, y₁)) k =
      plaqBoundarySlot_b43 (uvPeelPlaq_b43 (s, y₂)) k) :
    y₁ = y₂ := by
  have hshift_inj : ∀ {μ : Fin 4} {x₁ x₂ : Site4D (fun α => 2 * M α)},
      shiftSite x₁ μ = shiftSite x₂ μ → x₁ = x₂ := by
    intro μ x₁ x₂ h
    ext α
    have hα := congrArg (fun z => z α) h
    by_cases hμ : α = μ
    · subst hμ
      simp only [shiftSite, Function.update_self] at hα
      exact add_right_cancel hα
    · simpa only [shiftSite, Function.update_of_ne hμ] using hα
  have hsite := congrArg Prod.fst heq
  fin_cases k
  · dsimp only [plaqBoundarySlot_b43, uvPeelPlaq_b43] at hsite
    exact (decodeFineSite_inj_b43 hsite).1
  · dsimp only [plaqBoundarySlot_b43, uvPeelPlaq_b43] at hsite
    exact (decodeFineSite_inj_b43 (hshift_inj hsite)).1
  · dsimp only [plaqBoundarySlot_b43, uvPeelPlaq_b43] at hsite
    exact (decodeFineSite_inj_b43 (hshift_inj hsite)).1
  · dsimp only [plaqBoundarySlot_b43, uvPeelPlaq_b43] at hsite
    exact (decodeFineSite_inj_b43 hsite).1

private theorem peel_single_plaq_slot_b43 {N : ℕ} {L : Fin 4 → ℕ}
    (g1 : SUN N → ℝ) (X : GaugeConfig N L)
    (p₀ : Plaquette4D L) (k₀ : Fin 4)
    (hnot : ∀ k : Fin 4, k ≠ k₀ →
      plaqBoundarySlot_b43 p₀ k ≠ plaqBoundarySlot_b43 p₀ k₀) :
    (∫ Z : SUN N,
      g1 (plaquetteHolonomy (Function.update X (plaqBoundarySlot_b43 p₀ k₀) Z) p₀)
      ∂(sunHaar N)) =
    ∫ Z : SUN N, g1 Z ∂(sunHaar N) := by
  have haib : ∀ (A B : SUN N),
      (∫ Z : SUN N, g1 (A * Z * B) ∂(sunHaar N)) = ∫ Z : SUN N, g1 Z ∂(sunHaar N) ∧
      (∫ Z : SUN N, g1 (A * Z⁻¹ * B) ∂(sunHaar N)) = ∫ Z : SUN N, g1 Z ∂(sunHaar N) := by
    intro A B
    have h1 : (∫ Z : SUN N, g1 (A * Z * B) ∂(sunHaar N)) =
        ∫ Z : SUN N, g1 Z ∂(sunHaar N) := by
      have hm : (fun Z : SUN N => g1 (A * Z * B)) =
          fun Z => (fun Y : SUN N => g1 (Y * B)) (A * Z) := by funext Z; rfl
      rw [hm, integral_mul_left_eq_self (μ := sunHaar N) (fun Y => g1 (Y * B)) A,
        integral_mul_right_eq_self (μ := sunHaar N) g1 B]
    refine ⟨h1, ?_⟩
    rw [← integral_inv_eq_self (μ := sunHaar N) (fun Z : SUN N => g1 (A * Z⁻¹ * B))]
    simpa only [inv_inv] using h1
  fin_cases k₀
  · have h1 := hnot ⟨1, by decide⟩ (by decide)
    have h2 := hnot ⟨2, by decide⟩ (by decide)
    have h3 := hnot ⟨3, by decide⟩ (by decide)
    dsimp only [plaqBoundarySlot_b43] at h1 h2 h3 ⊢
    have hhol : ∀ Z : SUN N,
        plaquetteHolonomy (Function.update X (p₀.1.1, p₀.1.2.1) Z) p₀ =
          (1 : SUN N) * Z *
            (X (shiftSite p₀.1.1 p₀.1.2.1, p₀.1.2.2) *
              (X (shiftSite p₀.1.1 p₀.1.2.2, p₀.1.2.1))⁻¹ *
              (X (p₀.1.1, p₀.1.2.2))⁻¹) := by
      intro Z; unfold plaquetteHolonomy
      rw [Function.update_self, Function.update_of_ne h1,
        Function.update_of_ne h2, Function.update_of_ne h3]
      group
    have hfn : (fun Z : SUN N =>
        g1 (plaquetteHolonomy (Function.update X (p₀.1.1, p₀.1.2.1) Z) p₀)) =
        fun Z => g1 ((1 : SUN N) * Z *
          (X (shiftSite p₀.1.1 p₀.1.2.1, p₀.1.2.2) *
            (X (shiftSite p₀.1.1 p₀.1.2.2, p₀.1.2.1))⁻¹ *
            (X (p₀.1.1, p₀.1.2.2))⁻¹)) := by
      funext Z; rw [hhol Z]
    rw [hfn]; exact (haib 1 _).1
  · have h0 := hnot ⟨0, by decide⟩ (by decide)
    have h2 := hnot ⟨2, by decide⟩ (by decide)
    have h3 := hnot ⟨3, by decide⟩ (by decide)
    dsimp only [plaqBoundarySlot_b43] at h0 h2 h3 ⊢
    have hhol : ∀ Z : SUN N,
        plaquetteHolonomy
            (Function.update X (shiftSite p₀.1.1 p₀.1.2.1, p₀.1.2.2) Z) p₀ =
          X (p₀.1.1, p₀.1.2.1) * Z *
            ((X (shiftSite p₀.1.1 p₀.1.2.2, p₀.1.2.1))⁻¹ *
              (X (p₀.1.1, p₀.1.2.2))⁻¹) := by
      intro Z; unfold plaquetteHolonomy
      rw [Function.update_of_ne h0, Function.update_self,
        Function.update_of_ne h2, Function.update_of_ne h3]
      group
    have hfn : (fun Z : SUN N =>
        g1 (plaquetteHolonomy
          (Function.update X (shiftSite p₀.1.1 p₀.1.2.1, p₀.1.2.2) Z) p₀)) =
        fun Z => g1 (X (p₀.1.1, p₀.1.2.1) * Z *
          ((X (shiftSite p₀.1.1 p₀.1.2.2, p₀.1.2.1))⁻¹ *
            (X (p₀.1.1, p₀.1.2.2))⁻¹)) := by
      funext Z; rw [hhol Z]
    rw [hfn]; exact (haib _ _).1
  · have h0 := hnot ⟨0, by decide⟩ (by decide)
    have h1 := hnot ⟨1, by decide⟩ (by decide)
    have h3 := hnot ⟨3, by decide⟩ (by decide)
    dsimp only [plaqBoundarySlot_b43] at h0 h1 h3 ⊢
    have hhol : ∀ Z : SUN N,
        plaquetteHolonomy
            (Function.update X (shiftSite p₀.1.1 p₀.1.2.2, p₀.1.2.1) Z) p₀ =
          (X (p₀.1.1, p₀.1.2.1) * X (shiftSite p₀.1.1 p₀.1.2.1, p₀.1.2.2)) * Z⁻¹ *
            (X (p₀.1.1, p₀.1.2.2))⁻¹ := by
      intro Z; unfold plaquetteHolonomy
      rw [Function.update_of_ne h0, Function.update_of_ne h1,
        Function.update_self, Function.update_of_ne h3]
    have hfn : (fun Z : SUN N =>
        g1 (plaquetteHolonomy
          (Function.update X (shiftSite p₀.1.1 p₀.1.2.2, p₀.1.2.1) Z) p₀)) =
        fun Z => g1 ((X (p₀.1.1, p₀.1.2.1) * X (shiftSite p₀.1.1 p₀.1.2.1, p₀.1.2.2)) *
          Z⁻¹ * (X (p₀.1.1, p₀.1.2.2))⁻¹) := by
      funext Z; rw [hhol Z]
    rw [hfn]; exact (haib _ _).2
  · have h0 := hnot ⟨0, by decide⟩ (by decide)
    have h1 := hnot ⟨1, by decide⟩ (by decide)
    have h2 := hnot ⟨2, by decide⟩ (by decide)
    dsimp only [plaqBoundarySlot_b43] at h0 h1 h2 ⊢
    have hhol : ∀ Z : SUN N,
        plaquetteHolonomy (Function.update X (p₀.1.1, p₀.1.2.2) Z) p₀ =
          (X (p₀.1.1, p₀.1.2.1) * X (shiftSite p₀.1.1 p₀.1.2.1, p₀.1.2.2) *
            (X (shiftSite p₀.1.1 p₀.1.2.2, p₀.1.2.1))⁻¹) * Z⁻¹ * (1 : SUN N) := by
      intro Z; unfold plaquetteHolonomy
      rw [Function.update_of_ne h0, Function.update_of_ne h1,
        Function.update_of_ne h2, Function.update_self]
      group
    have hfn : (fun Z : SUN N =>
        g1 (plaquetteHolonomy (Function.update X (p₀.1.1, p₀.1.2.2) Z) p₀)) =
        fun Z => g1 ((X (p₀.1.1, p₀.1.2.1) * X (shiftSite p₀.1.1 p₀.1.2.1, p₀.1.2.2) *
          (X (shiftSite p₀.1.1 p₀.1.2.2, p₀.1.2.1))⁻¹) * Z⁻¹ * (1 : SUN N)) := by
      funext Z; rw [hhol Z]
    rw [hfn]; exact (haib _ 1).2

private theorem peel_indexed_plaquettes_b43 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rank : ι → ℕ) (P : ι → Plaquette4D (fun α => 2 * M α))
    (g1 : SUN N → ℝ) (hg1_cont : Continuous g1) (V : GaugeConfig N M)
    (hstep : ∀ sy₀ : ι,
      ∃ e₀ : Link4D (fun α => 2 * M α),
        isUVChordLink e₀ = true ∧
        (∀ X : GaugeConfig N (fun α => 2 * M α),
          (∫ Z : SUN N, g1 (plaquetteHolonomy (Function.update X e₀ Z) (P sy₀)) ∂(sunHaar N)) =
            ∫ Z : SUN N, g1 Z ∂(sunHaar N)) ∧
        (∀ sy : ι, sy ≠ sy₀ → rank sy ≤ rank sy₀ →
          ∀ (X : GaugeConfig N (fun α => 2 * M α)) (Z : SUN N),
            plaquetteHolonomy (Function.update X e₀ Z) (P sy) =
              plaquetteHolonomy X (P sy))) :
    ∀ (m : ℕ) (S : Finset ι), S.card = m →
      (∫ W : GaugeConfig N (fun α => 2 * M α),
        (∏ sy ∈ S, g1 (plaquetteHolonomy (spliceCoarseBackbone V W) (P sy)))
        ∂(configHaar N (fun α => 2 * M α))) =
      (∫ Z : SUN N, g1 Z ∂(sunHaar N)) ^ m := by
  intro m
  induction m with
  | zero =>
      intro S hcard
      rw [Finset.card_eq_zero.mp hcard]
      simp [Measure.real, measure_univ]
  | succ m ih =>
      intro S hcard
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨sy₀, hsy₀_S, hsy₀_max⟩ := S.exists_max_image rank hSne
      rcases hstep sy₀ with ⟨e₀, he₀_uv, hself, hother⟩
      have he₀_nt : isBlockTreeLink e₀ = false := by
        unfold isUVChordLink at he₀_uv
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at he₀_uv
        exact he₀_uv.1
      have he₀_nb : isCoarseBackboneLink e₀ = false := by
        unfold isUVChordLink at he₀_uv
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at he₀_uv
        exact he₀_uv.2
      have hsp_upd : ∀ (W : GaugeConfig N (fun α => 2 * M α)) (Z : SUN N),
          spliceCoarseBackbone V (Function.update W e₀ Z) =
            Function.update (spliceCoarseBackbone V W) e₀ Z := by
        intro W Z; funext e
        by_cases he : e = e₀
        · subst he; simp [spliceCoarseBackbone, he₀_nt, he₀_nb]
        · simp [spliceCoarseBackbone, he]
      have hprod_cont : Continuous (fun W : GaugeConfig N (fun α => 2 * M α) =>
          ∏ sy ∈ S, g1 (plaquetteHolonomy (spliceCoarseBackbone V W) (P sy))) :=
        continuous_finsetProd _ fun sy _ =>
          hg1_cont.comp ((continuous_plaquetteHolonomy _).comp
            (continuous_spliceCoarseBackbone_b43.comp
              (Continuous.prodMk (continuous_const (y := V)) continuous_id)))
      rw [integral_configHaar_eq_integral_update e₀
        (Φ := fun W => ∏ sy ∈ S, g1 (plaquetteHolonomy (spliceCoarseBackbone V W) (P sy)))
        hprod_cont]
      have hinner_eval : ∀ W : GaugeConfig N (fun α => 2 * M α),
          (∫ Z : SUN N,
            (∏ sy ∈ S,
              g1 (plaquetteHolonomy (spliceCoarseBackbone V (Function.update W e₀ Z))
                (P sy))) ∂(sunHaar N)) =
          (∏ sy ∈ S.erase sy₀,
            g1 (plaquetteHolonomy (spliceCoarseBackbone V W) (P sy))) *
          (∫ Z : SUN N, g1 Z ∂(sunHaar N)) := by
        intro W
        have hfac : ∀ Z : SUN N,
            (∏ sy ∈ S,
              g1 (plaquetteHolonomy (spliceCoarseBackbone V (Function.update W e₀ Z))
                (P sy))) =
            (∏ sy ∈ S.erase sy₀,
              g1 (plaquetteHolonomy (spliceCoarseBackbone V W) (P sy))) *
            g1 (plaquetteHolonomy (Function.update (spliceCoarseBackbone V W) e₀ Z)
              (P sy₀)) := by
          intro Z
          conv_lhs => rw [← Finset.insert_erase hsy₀_S]
          rw [Finset.prod_insert (Finset.notMem_erase sy₀ S), mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun sy hsy => ?_
            rcases Finset.mem_erase.mp hsy with ⟨hne, hmem⟩
            rw [hsp_upd W Z, hother sy hne (hsy₀_max sy hmem)]
          · rw [hsp_upd W Z]
        simp_rw [hfac]
        rw [integral_const_mul, hself (spliceCoarseBackbone V W)]
      have hint_congr :
          (∫ W : GaugeConfig N (fun α => 2 * M α),
            (∫ Z : SUN N,
              (∏ sy ∈ S,
                g1 (plaquetteHolonomy (spliceCoarseBackbone V (Function.update W e₀ Z))
                  (P sy))) ∂(sunHaar N)) ∂(configHaar N (fun α => 2 * M α))) =
          ∫ W : GaugeConfig N (fun α => 2 * M α),
            ((∏ sy ∈ S.erase sy₀,
              g1 (plaquetteHolonomy (spliceCoarseBackbone V W) (P sy))) *
              (∫ Z : SUN N, g1 Z ∂(sunHaar N))) ∂(configHaar N (fun α => 2 * M α)) :=
        integral_congr_ae (Filter.Eventually.of_forall hinner_eval)
      rw [hint_congr, integral_mul_const]
      have hcard_er : (S.erase sy₀).card = m := by
        have := Finset.card_erase_add_one hsy₀_S; omega
      rw [ih (S.erase sy₀) hcard_er, pow_succ]

private theorem uvPeel_all45_integral_le_b43 {N : ℕ} (hN : 2 ≤ N)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {γ : ℝ} (hγ : 0 < γ) (V : GaugeConfig N M) :
    (∫ W : GaugeConfig N (fun α => 2 * M α),
        boltzmannWeight γ (spliceCoarseBackbone V W) ∂(configHaar N (fun α => 2 * M α))) ≤
      (sunGaussPeelConst N * (γ ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2)))) ^
        (45 * (∏ α : Fin 4, M α)) := by
  classical
  have hN1 : 1 ≤ N := by omega
  let g1 : SUN N → ℝ := fun Z =>
    Real.exp (-(γ / (2 * (N : ℝ))) * frobNormSq (Z.1 - 1))
  have hg1_cont : Continuous g1 := by
    dsimp only [g1]
    have hfrob : Continuous (fun Z : SUN N => frobNormSq (Z.1 - 1)) := by
      unfold frobNormSq
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have hm : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) := by
        change Continuous (fun A : Fin N → Fin N → ℂ => A i j)
        exact (continuous_apply j).comp (continuous_apply i)
      exact (((hm.comp continuous_subtype_val).sub continuous_const).norm).pow 2
    exact Real.continuous_exp.comp (continuous_const.mul hfrob)
  let P : (Fin 45 × Site4D M) → Plaquette4D (fun α => 2 * M α) := uvPeelPlaq_b43
  have hP_inj : Function.Injective P := uvPeelPlaq_injective_b43
  have hpt : ∀ W : GaugeConfig N (fun α => 2 * M α),
      boltzmannWeight γ (spliceCoarseBackbone V W) ≤
        ∏ sy : Fin 45 × Site4D M,
          g1 (plaquetteHolonomy (spliceCoarseBackbone V W) (P sy)) := by
    intro W
    unfold boltzmannWeight wilsonAction
    dsimp only [g1]
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hdef_nn : ∀ p : Plaquette4D (fun α => 2 * M α),
        0 ≤ 1 - (plaquetteHolonomy (spliceCoarseBackbone V W) p).1.trace.re / (N : ℝ) := fun p => by
      rw [plaquetteDefect_eq_frobNormSq_div hN1]
      exact div_nonneg (frobNormSq_nonneg _) (by positivity)
    have himg :
        (∑ sy : Fin 45 × Site4D M,
          (γ / (2 * (N : ℝ))) *
            frobNormSq ((plaquetteHolonomy (spliceCoarseBackbone V W) (P sy)).1 - 1)) =
        ∑ p ∈ (Finset.univ : Finset (Fin 45 × Site4D M)).image P,
          γ * (1 - (plaquetteHolonomy (spliceCoarseBackbone V W) p).1.trace.re / (N : ℝ)) := by
      rw [Finset.sum_image fun a _ b _ h => hP_inj h]
      refine Finset.sum_congr rfl fun sy _ => ?_
      rw [plaquetteDefect_eq_frobNormSq_div hN1]
      ring
    have hsub :
        (∑ p ∈ (Finset.univ : Finset (Fin 45 × Site4D M)).image P,
          γ * (1 - (plaquetteHolonomy (spliceCoarseBackbone V W) p).1.trace.re / (N : ℝ))) ≤
        γ * ∑ p : Plaquette4D (fun α => 2 * M α),
          (1 - (plaquetteHolonomy (spliceCoarseBackbone V W) p).1.trace.re / (N : ℝ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun p _ _ => mul_nonneg (le_of_lt hγ) (hdef_nn p)
    have hneg_sum :
        (∑ x : Fin 45 × Site4D M,
          -(γ / (2 * (N : ℝ))) *
            frobNormSq ((plaquetteHolonomy (spliceCoarseBackbone V W) (P x)).1 - 1)) =
        -∑ x : Fin 45 × Site4D M,
          (γ / (2 * (N : ℝ))) *
            frobNormSq ((plaquetteHolonomy (spliceCoarseBackbone V W) (P x)).1 - 1) := by
      simp_rw [neg_mul]
      exact Finset.sum_neg_distrib _
    rw [hneg_sum]
    linarith
  have hpeel_step : ∀ (sy₀ : Fin 45 × Site4D M),
      ∃ e₀ : Link4D (fun α => 2 * M α),
        isUVChordLink e₀ = true ∧
        (∀ X : GaugeConfig N (fun α => 2 * M α),
          (∫ Z : SUN N, g1 (plaquetteHolonomy (Function.update X e₀ Z) (P sy₀)) ∂(sunHaar N)) =
            ∫ Z : SUN N, g1 Z ∂(sunHaar N)) ∧
        (∀ sy : Fin 45 × Site4D M, sy ≠ sy₀ → sy.1.val ≤ sy₀.1.val →
          ∀ (X : GaugeConfig N (fun α => 2 * M α)) (Z : SUN N),
            plaquetteHolonomy (Function.update X e₀ Z) (P sy) =
              plaquetteHolonomy X (P sy)) := by
    intro sy₀
    rcases uvStageTable_dag_certified_b43 with ⟨hisUV, hinj1, _, hdag⟩
    rcases hdag sy₀.1 with ⟨k₀, hk₀_code, hother_codes⟩
    let e₀ := plaqBoundarySlot_b43 (uvPeelPlaq_b43 sy₀) k₀
    have he₀_code : (siteParityCode_b43 e₀.1, e₀.2) = (uvStageTable_b43 sy₀.1).1 := by
      dsimp only [e₀]; rw [plaqBoundarySlot_code_b43, hk₀_code]
    have he₀_uv : isUVChordLink e₀ = true := by
      rw [isUVChordLink_eq_isUVCode_b43, he₀_code]; exact hisUV sy₀.1
    have hnot_self : ∀ k : Fin 4, k ≠ k₀ →
        plaqBoundarySlot_b43 (uvPeelPlaq_b43 sy₀) k ≠ e₀ := by
      intro k hkne h_eq
      have hcode_eq :
          plaqBoundaryCodes_b43 (uvStageTable_b43 sy₀.1).2 k =
            (uvStageTable_b43 sy₀.1).1 := by
        rw [← plaqBoundarySlot_code_b43 sy₀ k, h_eq, he₀_code]
      rcases hother_codes k hkne with hfalse | ⟨s', hs'_lt, hs'_code⟩
      · rw [hcode_eq, hisUV sy₀.1] at hfalse; exact Bool.noConfusion hfalse
      · rw [hcode_eq] at hs'_code
        have := hinj1 _ _ hs'_code
        subst this; omega
    refine ⟨e₀, he₀_uv, fun X => peel_single_plaq_slot_b43 g1 X (uvPeelPlaq_b43 sy₀) k₀ hnot_self,
      ?_⟩
    intro sy hsy_ne hs_le X Z
    have hnot_other : ∀ k : Fin 4,
        plaqBoundarySlot_b43 (uvPeelPlaq_b43 sy) k ≠ e₀ := by
      intro k h_eq
      have hcode_eq :
          plaqBoundaryCodes_b43 (uvStageTable_b43 sy.1).2 k =
            (uvStageTable_b43 sy₀.1).1 := by
        rw [← plaqBoundarySlot_code_b43 sy k, h_eq, he₀_code]
      rcases hdag sy.1 with ⟨k₁, hk₁_code, hother₁⟩
      by_cases hk : k = k₁
      · rw [hk, hk₁_code] at hcode_eq
        have hs_eq : sy.1 = sy₀.1 := hinj1 _ _ hcode_eq
        rcases sy with ⟨s, y⟩
        rcases sy₀ with ⟨s₀, y₀⟩
        dsimp only at hs_eq
        subst hs_eq
        have hk_eq : k₁ = k₀ := by
          by_contra hkne
          rcases hother_codes k₁ hkne with hfalse | ⟨s', hs'_lt, hs'_code⟩
          · rw [hk₁_code, hisUV s] at hfalse; exact Bool.noConfusion hfalse
          · rw [hk₁_code] at hs'_code
            have hs'_eq := hinj1 _ _ hs'_code
            dsimp only at hs'_lt hs'_eq
            rw [hs'_eq] at hs'_lt
            omega
        rw [hk, hk_eq] at h_eq
        have hy_eq : y = y₀ := plaqBoundarySlot_injective_in_y_b43 s k₀ h_eq
        exact hsy_ne (Prod.ext rfl hy_eq)
      · rcases hother₁ k hk with hfalse | ⟨s', hs'_lt, hs'_code⟩
        · rw [hcode_eq, hisUV sy₀.1] at hfalse; exact Bool.noConfusion hfalse
        · rw [hcode_eq] at hs'_code
          have hs_eq : sy₀.1 = s' := hinj1 _ _ hs'_code
          omega
    have h0 := hnot_other ⟨0, by decide⟩
    have h1 := hnot_other ⟨1, by decide⟩
    have h2 := hnot_other ⟨2, by decide⟩
    have h3 := hnot_other ⟨3, by decide⟩
    dsimp only [P, plaqBoundarySlot_b43] at h0 h1 h2 h3 ⊢
    unfold plaquetteHolonomy
    rw [Function.update_of_ne h0, Function.update_of_ne h1,
      Function.update_of_ne h2, Function.update_of_ne h3]
  have hpeel_sub :=
    peel_indexed_plaquettes_b43 (fun sy : Fin 45 × Site4D M => sy.1.val) P g1 hg1_cont V hpeel_step
  have hcard_univ : (Finset.univ : Finset (Fin 45 × Site4D M)).card =
      45 * (∏ α : Fin 4, M α) := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    congr 1
    unfold Site4D
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun α _ => ZMod.card (M α)
  have hint_mono :
      (∫ W : GaugeConfig N (fun α => 2 * M α),
        boltzmannWeight γ (spliceCoarseBackbone V W) ∂(configHaar N (fun α => 2 * M α))) ≤
      ∫ W : GaugeConfig N (fun α => 2 * M α),
        (∏ sy : Fin 45 × Site4D M,
          g1 (plaquetteHolonomy (spliceCoarseBackbone V W) (P sy)))
        ∂(configHaar N (fun α => 2 * M α)) := by
    have hc1 : Continuous (fun W : GaugeConfig N (fun α => 2 * M α) =>
        boltzmannWeight γ (spliceCoarseBackbone V W)) :=
      (continuous_boltzmannWeight γ).comp
        (continuous_spliceCoarseBackbone_b43.comp
          (Continuous.prodMk (continuous_const (y := V)) continuous_id))
    have hc2 : Continuous (fun W : GaugeConfig N (fun α => 2 * M α) =>
        ∏ sy : Fin 45 × Site4D M,
          g1 (plaquetteHolonomy (spliceCoarseBackbone V W) (P sy))) :=
      continuous_finsetProd _ fun sy _ =>
        hg1_cont.comp ((continuous_plaquetteHolonomy _).comp
          (continuous_spliceCoarseBackbone_b43.comp
            (Continuous.prodMk (continuous_const (y := V)) continuous_id)))
    exact integral_mono
      (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hpt
  calc (∫ W : GaugeConfig N (fun α => 2 * M α),
          boltzmannWeight γ (spliceCoarseBackbone V W) ∂(configHaar N (fun α => 2 * M α)))
      ≤ ∫ W : GaugeConfig N (fun α => 2 * M α),
          (∏ sy ∈ (Finset.univ : Finset (Fin 45 × Site4D M)),
            g1 (plaquetteHolonomy (spliceCoarseBackbone V W) (P sy)))
          ∂(configHaar N (fun α => 2 * M α)) := hint_mono
    _ = (∫ Z : SUN N, g1 Z ∂(sunHaar N)) ^ (45 * (∏ α : Fin 4, M α)) :=
          hpeel_sub (45 * (∏ α : Fin 4, M α)) Finset.univ hcard_univ
    _ ≤ (sunGaussPeelConst N * (γ ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2)))) ^
          (45 * (∏ α : Fin 4, M α)) := by
          have hg1_nn : 0 ≤ ∫ Z : SUN N, g1 Z ∂(sunHaar N) :=
            integral_nonneg fun _ => le_of_lt (Real.exp_pos _)
          exact pow_le_pow_left₀ hg1_nn (integral_exp_neg_frobNormSq_le_lieDim hN hγ) _

private theorem wilsonAction_pureDecimated_le_four_mul_b43 {N : ℕ} (hN1 : 1 ≤ N)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {γ : ℝ} (hγ : 0 ≤ γ)
    (X : GaugeConfig N (fun α => 2 * M α)) :
    wilsonAction γ (pureDecimatedGaugeConfig X) ≤ 4 * wilsonAction γ X := by
  have hact_eq : ∀ {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (U : GaugeConfig N L),
      wilsonAction γ U =
        (γ / (2 * (N : ℝ))) *
          ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
    intro L _ U
    unfold wilsonAction
    have hsum :
        (∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) =
          (1 / (2 * (N : ℝ))) *
            ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)]; ring
    rw [hsum]; ring
  rw [hact_eq (pureDecimatedGaugeConfig X), hact_eq X]
  have hc_nn : 0 ≤ γ / (2 * (N : ℝ)) := div_nonneg hγ (by positivity)
  suffices hsum_le :
      (∑ p : Plaquette4D M,
        frobNormSq ((plaquetteHolonomy (pureDecimatedGaugeConfig X) p).1 - 1)) ≤
      4 * ∑ q : Plaquette4D (fun α => 2 * M α),
        frobNormSq ((plaquetteHolonomy X q).1 - 1) by
    have hm := mul_le_mul_of_nonneg_left hsum_le hc_nn
    linarith only [hm]
  let B : Plaquette4D M → Finset (Plaquette4D (fun α => 2 * M α)) :=
    fun p => blockSquarePlaquettes p.1.2.1 p.1.2.2 p.2 2 (embedEvenSite p.1.1)
  have hL2 : ∀ α : Fin 4, 2 ≤ 2 * M α := fun α => by
    have : 1 ≤ M α := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (M α)); omega
  have hhol_eq : ∀ p : Plaquette4D M,
      plaquetteHolonomy (pureDecimatedGaugeConfig X) p =
        coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 (embedEvenSite p.1.1) X := by
    intro ⟨⟨y, μ, ν⟩, hμν⟩
    unfold plaquetteHolonomy coarseBlockPlaquetteHolonomy pureDecimatedGaugeConfig
    dsimp only
    have hl2 : ∀ (z : Site4D M) (σ : Fin 4),
        X (embedEvenSite z, σ) * X (shiftSite (embedEvenSite z) σ, σ) =
          axisLineHolonomy σ (embedEvenSite z) X 2 := by
      intro z σ
      change _ = ((1 : SUN N) *
        X (Function.update (embedEvenSite z) σ
          (embedEvenSite z σ + ((0 : ℕ) : ZMod (2 * M σ))), σ)) *
        X (Function.update (embedEvenSite z) σ
          (embedEvenSite z σ + ((1 : ℕ) : ZMod (2 * M σ))), σ)
      rw [one_mul, Nat.cast_zero, add_zero, Function.update_eq_self, Nat.cast_one]
      rfl
    have hsh2 : ∀ (z : Site4D M) (σ : Fin 4),
        embedEvenSite (shiftSite z σ) =
          Function.update (embedEvenSite z) σ
            (embedEvenSite z σ + ((2 : ℕ) : ZMod (2 * M σ))) := by
      intro z σ
      rw [← shift_shift_embedEvenSite_eq_b43 z σ]
      ext α
      by_cases hα : α = σ
      · subst hα
        simp only [shiftSite, Function.update_self]
        push_cast; ring
      · simp [shiftSite, Function.update_of_ne hα]
    rw [hl2 y μ, hl2 (shiftSite y μ) ν, hl2 (shiftSite y ν) μ, hl2 y ν, hsh2 y μ, hsh2 y ν]
  have hdisj : ∀ p₁ p₂ : Plaquette4D M, p₁ ≠ p₂ → Disjoint (B p₁) (B p₂) := by
    intro p₁ p₂ hne
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    apply hne
    have howner : ∀ (p : Plaquette4D M), q ∈ B p →
        p.1.2 = q.1.2 ∧ p.1.1 = blockCoarseSite q.1.1 := by
      intro ⟨⟨y, μ, ν⟩, hμν⟩ hq
      dsimp only [B, blockSquarePlaquettes] at hq
      rw [Finset.mem_image] at hq
      rcases hq with ⟨⟨i, j⟩, hij_mem, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range] at hij_mem
      rcases hij_mem with ⟨hi_lt, hj_lt⟩
      refine ⟨rfl, ?_⟩
      ext α
      apply ZMod.val_injective
      dsimp only
      rw [blockCoarseSite_val_b43]
      have hne_μν : μ ≠ ν := ne_of_lt hμν
      by_cases hαν : α = ν
      · subst hαν
        rw [Function.update_self]
        have hy : (y α).val < M α := (y α).val_lt
        have hev := embedEvenSite_val_b43 y α
        have hadd : embedEvenSite y α + ((j : ℕ) : ZMod (2 * M α)) =
            ((2 * (y α).val + j : ℕ) : ZMod (2 * M α)) := by
          rw [Nat.cast_add, ← hev, ZMod.natCast_zmod_val]
        have hlt_j : 2 * (y α).val + j < 2 * M α := by omega
        rw [hadd, ZMod.val_natCast_of_lt hlt_j]
        omega
      · rw [Function.update_of_ne hαν]
        by_cases hαμ : α = μ
        · subst hαμ
          rw [Function.update_self]
          have hy : (y α).val < M α := (y α).val_lt
          have hev := embedEvenSite_val_b43 y α
          have hadd : embedEvenSite y α + ((i : ℕ) : ZMod (2 * M α)) =
              ((2 * (y α).val + i : ℕ) : ZMod (2 * M α)) := by
            rw [Nat.cast_add, ← hev, ZMod.natCast_zmod_val]
          have hlt_i : 2 * (y α).val + i < 2 * M α := by omega
          rw [hadd, ZMod.val_natCast_of_lt hlt_i]
          omega
        · rw [Function.update_of_ne hαμ, embedEvenSite_val_b43]; omega
    rcases howner p₁ hq₁ with ⟨hd₁, hs₁⟩
    rcases howner p₂ hq₂ with ⟨hd₂, hs₂⟩
    apply Subtype.ext
    exact Prod.ext (hs₁.trans hs₂.symm) (hd₁.trans hd₂.symm)
  calc (∑ p : Plaquette4D M,
          frobNormSq ((plaquetteHolonomy (pureDecimatedGaugeConfig X) p).1 - 1))
      ≤ ∑ p : Plaquette4D M,
          (4 * ∑ q ∈ B p, frobNormSq ((plaquetteHolonomy X q).1 - 1)) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [hhol_eq p]
        have hst := ((coarseBlockPlaquette_stokes_and_peierls_concentration
          (N := N) (L := fun α => 2 * M α) p.2 2 (embedEvenSite p.1.1)).2.2.1
          (hL2 p.1.2.1) (hL2 p.1.2.2)).2 X
        norm_num at hst
        exact hst
    _ = 4 * ∑ q ∈ Finset.univ.biUnion B,
          frobNormSq ((plaquetteHolonomy X q).1 - 1) := by
        rw [← Finset.mul_sum]
        congr 1
        exact (Finset.sum_biUnion fun p₁ _ p₂ _ hne => hdisj p₁ p₂ hne).symm
    _ ≤ 4 * ∑ q : Plaquette4D (fun α => 2 * M α),
          frobNormSq ((plaquetteHolonomy X q).1 - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => frobNormSq_nonneg _

private theorem effectiveRGBoltzmannWeight_upper_and_action_lower_b43
    {N : ℕ} (hN : 2 ≤ N) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {β : ℝ} (hβ : 0 < β) (V : GaugeConfig N M) :
    effectiveRGBoltzmannWeight β V ≤
      Real.exp (-(1 / 8) * wilsonAction β V) *
        (sunGaussPeelConst N *
          ((β / 2) ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2)))) ^
          (45 * (∏ α : Fin 4, M α)) ∧
    (1 / 8) * wilsonAction β V +
        (((45 * ((N : ℝ) ^ 2 - 1)) / 2) * Real.log β - rgEffectiveLowerOffset N) *
          ((∏ α : Fin 4, M α : ℕ) : ℝ) ≤
      effectiveRGAction β V := by
  have hN1 : 1 ≤ N := by omega
  have hβ2_pos : 0 < β / 2 := half_pos hβ
  rcases pureDecimated_algebraic_identities_b43 (N := N) (M := M) with ⟨_, _, hsp, _⟩
  have hpt_split : ∀ W : GaugeConfig N (fun α => 2 * M α),
      boltzmannWeight β (spliceCoarseBackbone V W) ≤
        Real.exp (-(1 / 8) * wilsonAction β V) *
          boltzmannWeight (β / 2) (spliceCoarseBackbone V W) := by
    intro W
    unfold boltzmannWeight
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hact_split : wilsonAction β (spliceCoarseBackbone V W) =
        wilsonAction (β / 2) (spliceCoarseBackbone V W) +
          wilsonAction (β / 2) (spliceCoarseBackbone V W) := by
      unfold wilsonAction; ring
    have hcoarse := wilsonAction_pureDecimated_le_four_mul_b43 hN1 (le_of_lt hβ2_pos)
      (spliceCoarseBackbone V W)
    rw [(hsp V W).1] at hcoarse
    have hv_half : wilsonAction (β / 2) V = (1 / 2) * wilsonAction β V := by
      unfold wilsonAction; ring
    rw [hv_half] at hcoarse
    linarith
  have hbw_le :
      effectiveRGBoltzmannWeight β V ≤
        Real.exp (-(1 / 8) * wilsonAction β V) *
          (sunGaussPeelConst N *
            ((β / 2) ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2)))) ^
            (45 * (∏ α : Fin 4, M α)) := by
    unfold effectiveRGBoltzmannWeight
    have hc1 : Continuous (fun W : GaugeConfig N (fun α => 2 * M α) =>
        boltzmannWeight β (spliceCoarseBackbone V W)) :=
      (continuous_boltzmannWeight β).comp
        (continuous_spliceCoarseBackbone_b43.comp
          (Continuous.prodMk (continuous_const (y := V)) continuous_id))
    have hc2 : Continuous (fun W : GaugeConfig N (fun α => 2 * M α) =>
        Real.exp (-(1 / 8) * wilsonAction β V) *
          boltzmannWeight (β / 2) (spliceCoarseBackbone V W)) :=
      continuous_const.mul ((continuous_boltzmannWeight (β / 2)).comp
        (continuous_spliceCoarseBackbone_b43.comp
          (Continuous.prodMk (continuous_const (y := V)) continuous_id)))
    calc (∫ W, boltzmannWeight β (spliceCoarseBackbone V W)
            ∂(configHaar N (fun α => 2 * M α)))
        ≤ ∫ W, (Real.exp (-(1 / 8) * wilsonAction β V) *
            boltzmannWeight (β / 2) (spliceCoarseBackbone V W))
            ∂(configHaar N (fun α => 2 * M α)) :=
          integral_mono
            (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            hpt_split
      _ = Real.exp (-(1 / 8) * wilsonAction β V) *
            ∫ W, boltzmannWeight (β / 2) (spliceCoarseBackbone V W)
              ∂(configHaar N (fun α => 2 * M α)) :=
          integral_const_mul _ _
      _ ≤ Real.exp (-(1 / 8) * wilsonAction β V) *
            (sunGaussPeelConst N *
              ((β / 2) ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2)))) ^
              (45 * (∏ α : Fin 4, M α)) :=
          mul_le_mul_of_nonneg_left (uvPeel_all45_integral_le_b43 hN hβ2_pos V)
            (le_of_lt (Real.exp_pos _))
  refine ⟨hbw_le, ?_⟩
  have hbw_pos := effectiveRGBoltzmannWeight_pos_b43 β V
  have hpeel_pos : 0 < sunGaussPeelConst N := by
    have hint_pos : 0 < ∫ Z : SUN N,
        Real.exp (-((1 : ℝ) / (2 * (N : ℝ))) * frobNormSq (Z.1 - 1)) ∂(sunHaar N) := by
      have hc : Continuous (fun Z : SUN N =>
          Real.exp (-((1 : ℝ) / (2 * (N : ℝ))) * frobNormSq (Z.1 - 1))) := by
        have hfrob : Continuous (fun Z : SUN N => frobNormSq (Z.1 - 1)) := by
          unfold frobNormSq
          refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
          have hm : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) := by
            change Continuous (fun A : Fin N → Fin N → ℂ => A i j)
            exact (continuous_apply j).comp (continuous_apply i)
          exact (((hm.comp continuous_subtype_val).sub continuous_const).norm).pow 2
        exact Real.continuous_exp.comp (continuous_const.mul hfrob)
      exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (HasCompactSupport.of_compactSpace _)
        (fun _ => le_of_lt (Real.exp_pos _))
        (ne_of_gt (Real.exp_pos (-((1 : ℝ) / (2 * (N : ℝ))) * frobNormSq ((1 : SUN N).1 - 1))))
    have hle := integral_exp_neg_frobNormSq_le_lieDim hN zero_lt_one
    rw [Real.one_rpow, mul_one] at hle
    exact lt_of_lt_of_le hint_pos hle
  have hrpow_pos : 0 < (β / 2) ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2)) :=
    Real.rpow_pos_of_pos hβ2_pos _
  have hbase_pos : 0 < sunGaussPeelConst N *
      ((β / 2) ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2))) := mul_pos hpeel_pos hrpow_pos
  have hlog_le := Real.log_le_log hbw_pos hbw_le
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (pow_pos hbase_pos _)),
    Real.log_exp, Real.log_pow, Real.log_mul (ne_of_gt hpeel_pos) (ne_of_gt hrpow_pos),
    Real.log_rpow hβ2_pos, Real.log_div (ne_of_gt hβ) (by norm_num)] at hlog_le
  have hN2_cast : ((N ^ 2 - 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 1 := by
    have h1 : 1 ≤ N ^ 2 := by nlinarith
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  rw [hN2_cast, Nat.cast_mul, Nat.cast_ofNat] at hlog_le
  unfold effectiveRGAction rgEffectiveLowerOffset
  linarith

private theorem frobNormSq_young_b43 {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) {η : ℝ} (hη : 0 < η) :
    frobNormSq A ≤ (1 + η) * frobNormSq B + (1 + 1 / η) * frobNormSq (A - B) := by
  unfold frobNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have htri : ‖A i j‖ ≤ ‖B i j‖ + ‖(A - B) i j‖ := by
    have h1 : A i j = B i j + (A - B) i j := by simp
    rw [h1]; exact norm_add_le _ _
  have hsq1 : ‖A i j‖ ^ 2 ≤ (‖B i j‖ + ‖(A - B) i j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hrt_pos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hdiff :
      (1 + η) * ‖B i j‖ ^ 2 + (1 + 1 / η) * ‖(A - B) i j‖ ^ 2 -
        (‖B i j‖ + ‖(A - B) i j‖) ^ 2 =
      (Real.sqrt η * ‖B i j‖ - (1 / Real.sqrt η) * ‖(A - B) i j‖) ^ 2 := by
    have hs2 : Real.sqrt η ^ 2 = η := Real.sq_sqrt (le_of_lt hη)
    have hne_η : η ≠ 0 := ne_of_gt hη
    have hne_rt : Real.sqrt η ≠ 0 := ne_of_gt hrt_pos
    field_simp [hne_η, hne_rt]
    rw [hs2]
    ring
  have hnn : 0 ≤ (Real.sqrt η * ‖B i j‖ - (1 / Real.sqrt η) * ‖(A - B) i j‖) ^ 2 :=
    sq_nonneg _
  linarith

private theorem plaquette_frobNormSq_diff_four_links_b43 {N : ℕ}
    {L : Fin 4 → ℕ} (X Y : GaugeConfig N L) (p : Plaquette4D L) :
    frobNormSq ((plaquetteHolonomy X p).1 - (plaquetteHolonomy Y p).1) ≤
      4 * (frobNormSq ((X (p.1.1, p.1.2.1)).1 - (Y (p.1.1, p.1.2.1)).1) +
        frobNormSq ((X (shiftSite p.1.1 p.1.2.1, p.1.2.2)).1 -
          (Y (shiftSite p.1.1 p.1.2.1, p.1.2.2)).1) +
        frobNormSq ((X (shiftSite p.1.1 p.1.2.2, p.1.2.1)).1 -
          (Y (shiftSite p.1.1 p.1.2.2, p.1.2.1)).1) +
        frobNormSq ((X (p.1.1, p.1.2.2)).1 - (Y (p.1.1, p.1.2.2)).1)) := by
  have hmul2 : ∀ (A₁ B₁ A₂ B₂ : SUN N),
      Real.sqrt (frobNormSq ((A₁ * B₁).1 - (A₂ * B₂).1)) ≤
        Real.sqrt (frobNormSq (A₁.1 - A₂.1)) + Real.sqrt (frobNormSq (B₁.1 - B₂.1)) := by
    intro A₁ B₁ A₂ B₂
    have hB₁ : B₁.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp B₁.2).1
    have hA₂ : A₂.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp A₂.2).1
    have hsplit : (A₁ * B₁).1 - (A₂ * B₂).1 =
        (A₁.1 - A₂.1) * B₁.1 + A₂.1 * (B₁.1 - B₂.1) := by
      change A₁.1 * B₁.1 - A₂.1 * B₂.1 = _; noncomm_ring
    rw [hsplit]
    calc Real.sqrt (frobNormSq ((A₁.1 - A₂.1) * B₁.1 + A₂.1 * (B₁.1 - B₂.1)))
        ≤ Real.sqrt (frobNormSq ((A₁.1 - A₂.1) * B₁.1)) +
            Real.sqrt (frobNormSq (A₂.1 * (B₁.1 - B₂.1))) :=
          sqrt_frobNormSq_add_le _ _
      _ = Real.sqrt (frobNormSq (A₁.1 - A₂.1)) + Real.sqrt (frobNormSq (B₁.1 - B₂.1)) := by
          rw [frobNormSq_mul_unitary_right _ hB₁, frobNormSq_unitary_mul_left hA₂]
  have hinv_eq : ∀ (A B : SUN N), frobNormSq ((A⁻¹).1 - (B⁻¹).1) = frobNormSq (A.1 - B.1) := by
    intro A B
    have hAi : (A⁻¹).1 = star A.1 := rfl
    have hBi : (B⁻¹).1 = star B.1 := rfl
    rw [hAi, hBi, ← star_sub]
    exact frobNormSq_conjTranspose (A.1 - B.1)
  unfold plaquetteHolonomy
  let a₁ := X (p.1.1, p.1.2.1); let b₁ := Y (p.1.1, p.1.2.1)
  let a₂ := X (shiftSite p.1.1 p.1.2.1, p.1.2.2)
  let b₂ := Y (shiftSite p.1.1 p.1.2.1, p.1.2.2)
  let a₃ := X (shiftSite p.1.1 p.1.2.2, p.1.2.1)
  let b₃ := Y (shiftSite p.1.1 p.1.2.2, p.1.2.1)
  let a₄ := X (p.1.1, p.1.2.2); let b₄ := Y (p.1.1, p.1.2.2)
  have hrt :
      Real.sqrt (frobNormSq ((a₁ * a₂ * a₃⁻¹ * a₄⁻¹).1 - (b₁ * b₂ * b₃⁻¹ * b₄⁻¹).1)) ≤
        Real.sqrt (frobNormSq (a₁.1 - b₁.1)) + Real.sqrt (frobNormSq (a₂.1 - b₂.1)) +
          Real.sqrt (frobNormSq (a₃.1 - b₃.1)) + Real.sqrt (frobNormSq (a₄.1 - b₄.1)) := by
    calc Real.sqrt (frobNormSq ((a₁ * a₂ * a₃⁻¹ * a₄⁻¹).1 - (b₁ * b₂ * b₃⁻¹ * b₄⁻¹).1))
        ≤ Real.sqrt (frobNormSq ((a₁ * a₂ * a₃⁻¹).1 - (b₁ * b₂ * b₃⁻¹).1)) +
            Real.sqrt (frobNormSq ((a₄⁻¹).1 - (b₄⁻¹).1)) := hmul2 _ _ _ _
      _ ≤ Real.sqrt (frobNormSq ((a₁ * a₂).1 - (b₁ * b₂).1)) +
            Real.sqrt (frobNormSq ((a₃⁻¹).1 - (b₃⁻¹).1)) +
            Real.sqrt (frobNormSq ((a₄⁻¹).1 - (b₄⁻¹).1)) := by
          linarith [hmul2 (a₁ * a₂) (a₃⁻¹) (b₁ * b₂) (b₃⁻¹)]
      _ ≤ Real.sqrt (frobNormSq (a₁.1 - b₁.1)) + Real.sqrt (frobNormSq (a₂.1 - b₂.1)) +
            Real.sqrt (frobNormSq ((a₃⁻¹).1 - (b₃⁻¹).1)) +
            Real.sqrt (frobNormSq ((a₄⁻¹).1 - (b₄⁻¹).1)) := by
          linarith [hmul2 a₁ a₂ b₁ b₂]
      _ = _ := by rw [hinv_eq a₃ b₃, hinv_eq a₄ b₄]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
  rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
  let s₁ := Real.sqrt (frobNormSq (a₁.1 - b₁.1))
  let s₂ := Real.sqrt (frobNormSq (a₂.1 - b₂.1))
  let s₃ := Real.sqrt (frobNormSq (a₃.1 - b₃.1))
  let s₄ := Real.sqrt (frobNormSq (a₄.1 - b₄.1))
  have hcs4 : (s₁ + s₂ + s₃ + s₄) ^ 2 ≤ 4 * (s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 + s₄ ^ 2) := by
    nlinarith [sq_nonneg (s₁ - s₂), sq_nonneg (s₁ - s₃), sq_nonneg (s₁ - s₄),
      sq_nonneg (s₂ - s₃), sq_nonneg (s₂ - s₄), sq_nonneg (s₃ - s₄)]
  have hs_sq : s₁ ^ 2 + s₂ ^ 2 + s₃ ^ 2 + s₄ ^ 2 =
      frobNormSq (a₁.1 - b₁.1) + frobNormSq (a₂.1 - b₂.1) +
        frobNormSq (a₃.1 - b₃.1) + frobNormSq (a₄.1 - b₄.1) := by
    dsimp only [s₁, s₂, s₃, s₄]
    rw [Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _),
      Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _)]
  linarith

private theorem effectiveRGAction_upper_bound_b43
    {N : ℕ} (hN : 2 ≤ N) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {β : ℝ} (hβ : 1 ≤ β) {η : ℝ} (hη : 0 < η) (V : GaugeConfig N M) :
    effectiveRGAction β V ≤
      4 * (1 + η) * wilsonAction β V +
        (((45 * ((N : ℝ) ^ 2 - 1)) / 2) * Real.log β + rgEffectiveUpperOffset N η) *
          ((∏ α : Fin 4, M α : ℕ) : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hK₀_pos_nat : 1 ≤ sunLieChartDenom N := by
    unfold sunLieChartDenom
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos N)) (by omega))
      (Nat.two_pow_pos N)
  have hK₀_pos : (0 : ℝ) < (sunLieChartDenom N : ℝ) := Nat.cast_pos.mpr hK₀_pos_nat
  have hlie_low_pos : 0 < sunLieLowerConst N := by
    unfold sunLieLowerConst sunLieChartBaseVol
    positivity
  have hmeas_ball : ∀ s : ℝ, MeasurableSet (sunFrobBall N s) := fun s => by
    have hfrob : Continuous (fun Z : SUN N => frobNormSq (Z.1 - 1)) := by
      unfold frobNormSq
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have hm : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) := by
        change Continuous (fun A : Fin N → Fin N → ℂ => A i j)
        exact (continuous_apply j).comp (continuous_apply i)
      exact (((hm.comp continuous_subtype_val).sub continuous_const).norm).pow 2
    exact measurableSet_le hfrob.measurable measurable_const
  set r₀ : ℝ := min 1 (16 * (N : ℝ) ^ 2 / (sunLieChartDenom N : ℝ))
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  set r : ℝ := r₀ / Real.sqrt β
  have hr_pos : 0 < r := div_pos hr₀_pos (Real.sqrt_pos.mpr hβ_pos)
  have hsqrtβ_ge1 : 1 ≤ Real.sqrt β :=
    (Real.le_sqrt zero_le_one (le_of_lt hβ_pos)).mpr (by simpa using hβ)
  have hr_le_r₀ : r ≤ r₀ := div_le_self (le_of_lt hr₀_pos) hsqrtβ_ge1
  have hr_le_chart : r ≤ 16 * (N : ℝ) ^ 2 / (sunLieChartDenom N : ℝ) :=
    le_trans hr_le_r₀ (min_le_right _ _)
  have hr_sq_le : r ^ 2 ≤ 1 / β := by
    have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
    have hr_le : r ≤ 1 / Real.sqrt β :=
      div_le_div_of_nonneg_right hr₀_le1 (Real.sqrt_nonneg β)
    calc r ^ 2 ≤ (1 / Real.sqrt β) ^ 2 := pow_le_pow_left₀ (le_of_lt hr_pos) hr_le 2
      _ = 1 / β := by rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hβ_pos)]
  let Tuv : Set (GaugeConfig N (fun α => 2 * M α)) :=
    Set.univ.pi (fun e : Link4D (fun α => 2 * M α) =>
      if isUVChordLink e = true then sunFrobBall N (r ^ 2) else Set.univ)
  have hTuv_meas : MeasurableSet Tuv := by
    refine MeasurableSet.univ_pi fun e => ?_
    by_cases h : isUVChordLink e = true
    · simp [h, hmeas_ball (r ^ 2)]
    · simp [h]
  have hTuv_vol : (configHaar N (fun α => 2 * M α)).real Tuv =
      ((sunHaar N).real (sunFrobBall N (r ^ 2))) ^ (45 * (∏ α : Fin 4, M α)) := by
    unfold configHaar
    dsimp only [Tuv]
    simp only [Measure.real, Measure.pi_pi]
    have hprod :
        (∏ e : Link4D (fun α => 2 * M α),
          (sunHaar N) (if isUVChordLink e = true then sunFrobBall N (r ^ 2) else Set.univ)) =
        ((sunHaar N) (sunFrobBall N (r ^ 2))) ^ (45 * (∏ α : Fin 4, M α)) := by
      have hrew :
          (∏ e : Link4D (fun α => 2 * M α),
            (sunHaar N) (if isUVChordLink e = true then sunFrobBall N (r ^ 2) else Set.univ)) =
          ∏ e : Link4D (fun α => 2 * M α),
            if isUVChordLink e = true then (sunHaar N) (sunFrobBall N (r ^ 2)) else 1 := by
        refine Finset.prod_congr rfl fun e _ => ?_
        by_cases h : isUVChordLink e = true
        · simp [h]
        · simp [h, measure_univ]
      rw [hrew, ← Finset.prod_filter, Finset.prod_const, card_links_partition_b43.2.2]
    rw [hprod, ENNReal.toReal_pow]
  have hact_dress_le : ∀ W ∈ Tuv,
      wilsonAction β (dressCoarseProlongation V W) ≤
        4 * (1 + η) * wilsonAction β V +
          ((768 * (1 + 1 / η)) / (N : ℝ)) * ((∏ α : Fin 4, M α : ℕ) : ℝ) := by
    intro W hW
    have hlink_le : ∀ e : Link4D (fun α => 2 * M α),
        frobNormSq ((dressCoarseProlongation V W e).1 - (prolongCoarseConfig V e).1) ≤ r ^ 2 := by
      intro e
      have hd1 := (pureDecimated_algebraic_identities_b43 (N := N) (M := M)).2.2.2 V
      rw [← hd1]
      unfold dressCoarseProlongation
      by_cases ht : isBlockTreeLink e = true
      · simp only [ht, ↓reduceIte, sub_self]
        have : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [frobNormSq]
        rw [this]; positivity
      · have htf : isBlockTreeLink e = false := Bool.eq_false_iff.mpr ht
        by_cases hb : isCoarseBackboneLink e = true
        · simp only [htf, hb, Bool.false_eq_true, ↓reduceIte, sub_self]
          have : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [frobNormSq]
          rw [this]; positivity
        · have hbf : isCoarseBackboneLink e = false := Bool.eq_false_iff.mpr hb
          have huv : isUVChordLink e = true := by
            unfold isUVChordLink; simp [htf, hbf]
          have hmem : W e ∈ sunFrobBall N (r ^ 2) := by
            have := hW e trivial
            simpa only [huv, ↓reduceIte] using this
          simp only [htf, hbf, Bool.false_eq_true, ↓reduceIte]
          have hP_u : (prolongCoarseConfig V e).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
            (Matrix.mem_specialUnitaryGroup_iff.mp (prolongCoarseConfig V e).2).1
          have hsub : (W e * prolongCoarseConfig V e).1 -
              ((1 : GaugeConfig N (fun α => 2 * M α)) e * prolongCoarseConfig V e).1 =
              ((W e).1 - 1) * (prolongCoarseConfig V e).1 := by
            change (W e).1 * (prolongCoarseConfig V e).1 - 1 * (prolongCoarseConfig V e).1 = _
            noncomm_ring
          rw [hsub, frobNormSq_mul_unitary_right _ hP_u]
          exact hmem
    have hplaq_card :
        (Fintype.card (Plaquette4D (fun α => 2 * M α)) : ℝ) =
          96 * ((∏ α : Fin 4, M α : ℕ) : ℝ) := by
      have h1 := three_mul_card_link4D_eq_two_mul_card_plaquette4D (fun α => 2 * M α)
      have h2 : Fintype.card (Link4D (fun α => 2 * M α)) = 64 * (∏ α : Fin 4, M α) := by
        unfold Link4D Site4D
        rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
        have hp : (∏ α : Fin 4, Fintype.card (ZMod (2 * M α))) = 16 * (∏ α : Fin 4, M α) := by
          have hc : (∏ α : Fin 4, Fintype.card (ZMod (2 * M α))) = ∏ α : Fin 4, (2 * M α) :=
            Finset.prod_congr rfl fun α _ => ZMod.card (2 * M α)
          rw [hc, Finset.prod_mul_distrib]; norm_num
        rw [hp]; ring
      have h3 : Fintype.card (Plaquette4D (fun α => 2 * M α)) = 96 * (∏ α : Fin 4, M α) := by
        omega
      rw [h3]; push_cast; ring
    have hact_eq : ∀ (U : GaugeConfig N (fun α => 2 * M α)),
        wilsonAction β U =
          (β / (2 * (N : ℝ))) *
            ∑ p : Plaquette4D (fun α => 2 * M α),
              frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
      intro U; unfold wilsonAction
      have hs :
          (∑ p : Plaquette4D (fun α => 2 * M α),
            (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) =
          (1 / (2 * (N : ℝ))) *
            ∑ p : Plaquette4D (fun α => 2 * M α),
              frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [plaquetteDefect_eq_frobNormSq_div hN1]; ring
      rw [hs]; ring
    have hprolong_act : wilsonAction β (prolongCoarseConfig V) = 4 * wilsonAction β V :=
      ((blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
        (N := N) (M := M)).2.2.2.2 hN1 β V).1
    have hsum_young :
        (∑ p : Plaquette4D (fun α => 2 * M α),
          frobNormSq ((plaquetteHolonomy (dressCoarseProlongation V W) p).1 - 1)) ≤
        (1 + η) * (∑ p : Plaquette4D (fun α => 2 * M α),
          frobNormSq ((plaquetteHolonomy (prolongCoarseConfig V) p).1 - 1)) +
        (1 + 1 / η) * (1536 * ((∏ α : Fin 4, M α : ℕ) : ℝ) * r ^ 2) := by
      calc (∑ p : Plaquette4D (fun α => 2 * M α),
              frobNormSq ((plaquetteHolonomy (dressCoarseProlongation V W) p).1 - 1))
          ≤ ∑ p : Plaquette4D (fun α => 2 * M α),
              ((1 + η) * frobNormSq ((plaquetteHolonomy (prolongCoarseConfig V) p).1 - 1) +
                (1 + 1 / η) * frobNormSq
                  (((plaquetteHolonomy (dressCoarseProlongation V W) p).1 - 1) -
                    ((plaquetteHolonomy (prolongCoarseConfig V) p).1 - 1))) :=
            Finset.sum_le_sum fun p _ => frobNormSq_young_b43 _ _ hη
        _ = (1 + η) * (∑ p, frobNormSq ((plaquetteHolonomy (prolongCoarseConfig V) p).1 - 1)) +
              (1 + 1 / η) * ∑ p : Plaquette4D (fun α => 2 * M α),
                frobNormSq ((plaquetteHolonomy (dressCoarseProlongation V W) p).1 -
                  (plaquetteHolonomy (prolongCoarseConfig V) p).1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            congr 2; refine Finset.sum_congr rfl fun p _ => ?_; congr 1; abel
        _ ≤ (1 + η) * (∑ p, frobNormSq ((plaquetteHolonomy (prolongCoarseConfig V) p).1 - 1)) +
              (1 + 1 / η) * ∑ _p : Plaquette4D (fun α => 2 * M α), (16 * r ^ 2) := by
            refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
            refine Finset.sum_le_sum fun p _ => ?_
            have h4 := plaquette_frobNormSq_diff_four_links_b43
              (dressCoarseProlongation V W) (prolongCoarseConfig V) p
            linarith [hlink_le (p.1.1, p.1.2.1),
              hlink_le (shiftSite p.1.1 p.1.2.1, p.1.2.2),
              hlink_le (shiftSite p.1.1 p.1.2.2, p.1.2.1),
              hlink_le (p.1.1, p.1.2.2)]
        _ = (1 + η) * (∑ p, frobNormSq ((plaquetteHolonomy (prolongCoarseConfig V) p).1 - 1)) +
              (1 + 1 / η) * (1536 * ((∏ α : Fin 4, M α : ℕ) : ℝ) * r ^ 2) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hplaq_card]
            ring
    rw [hact_eq (dressCoarseProlongation V W)]
    have hm := mul_le_mul_of_nonneg_left hsum_young
      (show 0 ≤ β / (2 * (N : ℝ)) from div_nonneg (le_of_lt hβ_pos) (by positivity))
    have h1 : (β / (2 * (N : ℝ))) *
        ((1 + η) * ∑ p, frobNormSq ((plaquetteHolonomy (prolongCoarseConfig V) p).1 - 1)) =
        (1 + η) * wilsonAction β (prolongCoarseConfig V) := by
      rw [hact_eq (prolongCoarseConfig V)]; ring
    have h2 : (β / (2 * (N : ℝ))) *
        ((1 + 1 / η) * (1536 * ((∏ α : Fin 4, M α : ℕ) : ℝ) * r ^ 2)) ≤
        ((768 * (1 + 1 / η)) / (N : ℝ)) * ((∏ α : Fin 4, M α : ℕ) : ℝ) := by
      have hbr : β * r ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hr_sq_le (le_of_lt hβ_pos)
        rwa [mul_one_div_cancel (ne_of_gt hβ_pos)] at this
      have hrew : (β / (2 * (N : ℝ))) *
          ((1 + 1 / η) * (1536 * ((∏ α : Fin 4, M α : ℕ) : ℝ) * r ^ 2)) =
          (((768 * (1 + 1 / η)) / (N : ℝ)) * ((∏ α : Fin 4, M α : ℕ) : ℝ)) *
            (β * r ^ 2) := by
        field_simp [ne_of_gt hNr_pos]; ring
      rw [hrew]
      exact mul_le_of_le_one_right (by positivity) hbr
    rw [hprolong_act] at h1
    linarith
  let c_low : ℝ := Real.exp (-(4 * (1 + η) * wilsonAction β V +
    ((768 * (1 + 1 / η)) / (N : ℝ)) * ((∏ α : Fin 4, M α : ℕ) : ℝ)))
  have hbw_ge :
      c_low * ((sunLieLowerConst N * r ^ (N ^ 2 - 1)) ^ (45 * (∏ α : Fin 4, M α))) ≤
        effectiveRGBoltzmannWeight β V := by
    unfold effectiveRGBoltzmannWeight
    rw [integral_spliceCoarseBackbone_eq_dressCoarseProlongation_b43 V]
    have hdress_cont : Continuous (fun W : GaugeConfig N (fun α => 2 * M α) =>
        boltzmannWeight β (dressCoarseProlongation V W)) := by
      refine (continuous_boltzmannWeight β).comp (continuous_pi fun e => ?_)
      unfold dressCoarseProlongation
      by_cases ht : isBlockTreeLink e = true
      · simp only [ht, ↓reduceIte]; exact continuous_const
      · by_cases hb : isCoarseBackboneLink e = true
        · simp [ht, hb]; exact continuous_const
        · simp [ht, hb]; exact (continuous_apply e).mul continuous_const
    have hint : Integrable (fun W : GaugeConfig N (fun α => 2 * M α) =>
        boltzmannWeight β (dressCoarseProlongation V W))
        (configHaar N (fun α => 2 * M α)) :=
      hdress_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hset_le :
        (∫ W in Tuv, boltzmannWeight β (dressCoarseProlongation V W)
          ∂(configHaar N (fun α => 2 * M α))) ≤
        ∫ W, boltzmannWeight β (dressCoarseProlongation V W)
          ∂(configHaar N (fun α => 2 * M α)) :=
      setIntegral_le_integral hint
        (Filter.Eventually.of_forall fun _ => le_of_lt (boltzmannWeight_pos β _))
    have hconst_le :
        c_low * (configHaar N (fun α => 2 * M α)).real Tuv ≤
          ∫ W in Tuv, boltzmannWeight β (dressCoarseProlongation V W)
            ∂(configHaar N (fun α => 2 * M α)) := by
      have hconst_int :
          c_low * (configHaar N (fun α => 2 * M α)).real Tuv =
            ∫ _W in Tuv, c_low ∂(configHaar N (fun α => 2 * M α)) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst_int]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hint.integrableOn hTuv_meas fun W hW => ?_
      dsimp only [c_low, boltzmannWeight]
      exact Real.exp_le_exp.mpr (neg_le_neg (hact_dress_le W hW))
    have hv_ge : sunLieLowerConst N * r ^ (N ^ 2 - 1) ≤
        (sunHaar N).real (sunFrobBall N (r ^ 2)) :=
      (sunFrobBall_measureReal_twoSided_lieDim hN hr_pos hr_le_chart).1
    have hv_pos : 0 < sunLieLowerConst N * r ^ (N ^ 2 - 1) :=
      mul_pos hlie_low_pos (pow_pos hr_pos _)
    calc c_low * ((sunLieLowerConst N * r ^ (N ^ 2 - 1)) ^ (45 * (∏ α : Fin 4, M α)))
        ≤ c_low * (configHaar N (fun α => 2 * M α)).real Tuv := by
          rw [hTuv_vol]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hv_pos) hv_ge _) (le_of_lt (Real.exp_pos _))
      _ ≤ _ := le_trans hconst_le hset_le
  have hlhs_pos :
      0 < c_low * ((sunLieLowerConst N * r ^ (N ^ 2 - 1)) ^ (45 * (∏ α : Fin 4, M α))) :=
    mul_pos (Real.exp_pos _) (pow_pos (mul_pos hlie_low_pos (pow_pos hr_pos _)) _)
  have hlog_ge := Real.log_le_log hlhs_pos hbw_ge
  have hbase_r_eq :
      sunLieLowerConst N * r ^ (N ^ 2 - 1) =
        (sunLieLowerConst N * r₀ ^ (N ^ 2 - 1)) *
          (Real.sqrt β) ^ (-((N ^ 2 - 1 : ℕ) : ℝ)) := by
    dsimp only [r]
    rw [div_pow, div_eq_mul_inv, ← mul_assoc,
      Real.rpow_neg (Real.sqrt_nonneg β), Real.rpow_natCast]
  have hc0_pos : 0 < sunLieLowerConst N * r₀ ^ (N ^ 2 - 1) :=
    mul_pos hlie_low_pos (pow_pos hr₀_pos _)
  have hrt_pow_pos : 0 < (Real.sqrt β) ^ (-((N ^ 2 - 1 : ℕ) : ℝ)) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hβ_pos) _
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _))
        (ne_of_gt (pow_pos (mul_pos hlie_low_pos (pow_pos hr_pos _)) _)),
    Real.log_exp, Real.log_pow, hbase_r_eq,
    Real.log_mul (ne_of_gt hc0_pos) (ne_of_gt hrt_pow_pos),
    Real.log_rpow (Real.sqrt_pos.mpr hβ_pos),
    Real.log_sqrt (le_of_lt hβ_pos)] at hlog_ge
  have hN2_cast : ((N ^ 2 - 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 1 := by
    have h1 : 1 ≤ N ^ 2 := by nlinarith
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  rw [hN2_cast, Nat.cast_mul, Nat.cast_ofNat] at hlog_ge
  unfold effectiveRGAction rgEffectiveUpperOffset
  have hlog_c : Real.log c_low =
      -(4 * (1 + η) * wilsonAction β V +
        ((768 * (1 + 1 / η)) / (N : ℝ)) * ((∏ α : Fin 4, M α : ℕ) : ℝ)) := by
    dsimp only [c_low]; exact Real.log_exp _
  have hlog_ge' :
      -(4 * (1 + η) * wilsonAction β V +
          ((768 * (1 + 1 / η)) / (N : ℝ)) * ((∏ α : Fin 4, M α : ℕ) : ℝ)) +
        45 * ((∏ α : Fin 4, M α : ℕ) : ℝ) *
          (Real.log
              (sunLieLowerConst N *
                (min 1 (16 * (N : ℝ) ^ 2 / (sunLieChartDenom N : ℝ))) ^ (N ^ 2 - 1)) +
            -((N : ℝ) ^ 2 - 1) * (Real.log β / 2)) ≤
      Real.log (effectiveRGBoltzmannWeight β V) := by
    simpa only [c_low, r₀, Real.log_exp] using hlog_ge
  linarith

/-- **Exact Non-Perturbative Wilson–Balaban Effective RG Action Pushforward, Symmetry, and
Two-Sided `45 (N² - 1)` Lie-Dimensional Coercive Sandwich Theorem**:
1. `effectiveRGBoltzmannWeight β` is strictly positive and continuous on `GaugeConfig N M`,
   conserves the 4D partition function `∫ V, effectiveRGBoltzmannWeight β V = partitionFunction N (2 • M) β`,
   and pushes forward every continuous coarse observable `O` and every even-time connected two-point
   correlator `C_{O ∘ pureDecimated}(2τ) = effectiveRGConnectedCorrelator β O τ`;
2. `effectiveRGAction β` is continuous, coarse local `SU(N)^M` gauge-invariant, coarse Euclidean
   `timeShiftConfig`-invariant, and preserves unbroken `ℤ_N` center Polyakov-loop confinement
   `effectiveRGExpectation β (fun V => (axisPolyakovLoopC μ y V).re) = 0` (`N ≥ 2`);
3. For all `N ≥ 2`, `effectiveRGAction β V` satisfies the matching two-sided `45 (N² - 1)`
   Lie-dimensional non-Abelian Wilson action sandwich across all `V : GaugeConfig N M` and converges
   on commuting toron flat connections `toronFlatConfig W` (`[W_μ, W_ν] = 0`) at the exact UV
   Gaussian free-energy slope `45 (N² - 1) / 2` per coarse site as `β → ∞`. -/
theorem effectiveRGAction_symmetry_pushforward_and_twoSided_lieDim_sandwich
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    (∀ β : ℝ,
      Continuous (effectiveRGBoltzmannWeight (N := N) (M := M) β) ∧
      Continuous (effectiveRGAction (N := N) (M := M) β) ∧
      (∀ V : GaugeConfig N M, 0 < effectiveRGBoltzmannWeight β V) ∧
      (∫ V : GaugeConfig N M, effectiveRGBoltzmannWeight β V ∂(configHaar N M)) =
        partitionFunction N (fun α => 2 * M α) β ∧
      (∀ {O : GaugeConfig N M → ℝ}, Continuous O →
        wilsonExpectation N (fun α => 2 * M α) β (fun U => O (pureDecimatedGaugeConfig U)) =
          effectiveRGExpectation β O ∧
        ∀ τ : ℕ,
          sliceConnectedCorrelator N (fun α => 2 * M α) β
              (fun U => O (pureDecimatedGaugeConfig U)) (2 * τ) =
            effectiveRGConnectedCorrelator β O τ)) ∧
    (∀ β : ℝ,
      (∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M),
        effectiveRGBoltzmannWeight β (gaugeTransform γ_c V) = effectiveRGBoltzmannWeight β V ∧
        effectiveRGAction β (gaugeTransform γ_c V) = effectiveRGAction β V) ∧
      (∀ (τ : ℕ) (V : GaugeConfig N M),
        effectiveRGBoltzmannWeight β (timeShiftConfig ((τ : ZMod (M 0))) V) =
          effectiveRGBoltzmannWeight β V ∧
        effectiveRGAction β (timeShiftConfig ((τ : ZMod (M 0))) V) =
          effectiveRGAction β V) ∧
      (2 ≤ N → ∀ (μ : Fin 4) (y : Site4D M),
        effectiveRGExpectation (N := N) β (fun V => (axisPolyakovLoopC μ y V).re) = 0)) ∧
    (2 ≤ N →
      (∀ {β : ℝ}, 0 < β → ∀ V : GaugeConfig N M,
        (1 / 8) * wilsonAction β V +
            (((45 * ((N : ℝ) ^ 2 - 1)) / 2) * Real.log β - rgEffectiveLowerOffset N) *
              ((∏ α : Fin 4, M α : ℕ) : ℝ) ≤
          effectiveRGAction β V) ∧
      (∀ {β : ℝ}, 1 ≤ β → ∀ {η : ℝ}, 0 < η → ∀ V : GaugeConfig N M,
        effectiveRGAction β V ≤
          4 * (1 + η) * wilsonAction β V +
            (((45 * ((N : ℝ) ^ 2 - 1)) / 2) * Real.log β + rgEffectiveUpperOffset N η) *
              ((∏ α : Fin 4, M α : ℕ) : ℝ)) ∧
      (∀ {β : ℝ}, 1 < β → ∀ (W : Fin 4 → SUN N),
        (∀ {μ ν : Fin 4}, μ < ν → W μ * W ν = W ν * W μ) →
        |effectiveRGAction β (toronFlatConfig (L := M) W) /
            (((∏ α : Fin 4, M α : ℕ) : ℝ) * Real.log β) -
          (45 * ((N : ℝ) ^ 2 - 1)) / 2| ≤
        max (|rgEffectiveLowerOffset N|) (|rgEffectiveUpperOffset N 1|) / Real.log β)) := by
  refine ⟨fun β => ⟨continuous_effectiveRGBoltzmannWeight_b43 β,
      continuous_effectiveRGAction_b43 β,
      effectiveRGBoltzmannWeight_pos_b43 β,
      integral_effectiveRGBoltzmannWeight_eq_partition_b43 β,
      fun hO => ⟨wilsonExpectation_pureDecimated_eq_effectiveRGExpectation_b43 β hO,
        sliceConnectedCorrelator_pureDecimated_eq_effectiveRG_b43 β hO⟩⟩,
    effectiveRGBoltzmannWeight_gauge_and_timeShift_b43,
    fun hN => ⟨fun {_β} hβ V => (effectiveRGBoltzmannWeight_upper_and_action_lower_b43 hN hβ V).2,
      fun {_β} hβ {_η} hη V => effectiveRGAction_upper_bound_b43 hN hβ hη V, ?_⟩⟩
  intro β hβ1 W hcomm
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one (le_of_lt hβ1)
  have hlog_pos : 0 < Real.log β := Real.log_pos hβ1
  have hvol_pos : (0 : ℝ) < ((∏ α : Fin 4, M α : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun α _ => NeZero.pos (M α))
  have hflat_act : wilsonAction β (toronFlatConfig (L := M) W) = 0 := by
    have hflat : ∀ p : Plaquette4D M,
        plaquetteHolonomy (toronFlatConfig (L := M) W) p = 1 := by
      intro p
      have hμ_ne_ν : p.1.2.1 ≠ p.1.2.2 := ne_of_lt p.2
      unfold plaquetteHolonomy toronFlatConfig
      dsimp only
      have hs1 : shiftSite p.1.1 p.1.2.1 p.1.2.2 = p.1.1 p.1.2.2 := by
        simp [shiftSite, Function.update_of_ne (Ne.symm hμ_ne_ν)]
      have hs2 : shiftSite p.1.1 p.1.2.2 p.1.2.1 = p.1.1 p.1.2.1 := by
        simp [shiftSite, Function.update_of_ne hμ_ne_ν]
      simp only [hs1, hs2]
      have hab :
          (if (p.1.1 p.1.2.1).val + 1 = M p.1.2.1 then W p.1.2.1 else 1) *
            (if (p.1.1 p.1.2.2).val + 1 = M p.1.2.2 then W p.1.2.2 else 1) =
          (if (p.1.1 p.1.2.2).val + 1 = M p.1.2.2 then W p.1.2.2 else 1) *
            (if (p.1.1 p.1.2.1).val + 1 = M p.1.2.1 then W p.1.2.1 else 1) := by
        split_ifs <;> simp [hcomm p.2]
      rw [hab]
      group
    unfold wilsonAction
    have h0 : ∑ p : Plaquette4D M,
        (1 - (plaquetteHolonomy (toronFlatConfig (L := M) W) p).1.trace.re / (N : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [hflat p]
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have htr : ((1 : SUN N).1).trace.re = (N : ℝ) := by
        change (1 : Matrix (Fin N) (Fin N) ℂ).trace.re = (N : ℝ)
        simp [Matrix.trace]
      rw [htr, div_self hN_ne, sub_self]
    rw [h0, mul_zero]
  have hlow := (effectiveRGBoltzmannWeight_upper_and_action_lower_b43
    hN hβ_pos (toronFlatConfig (L := M) W)).2
  have hup := effectiveRGAction_upper_bound_b43
    hN (le_of_lt hβ1) zero_lt_one (toronFlatConfig (L := M) W)
  rw [hflat_act, mul_zero, zero_add] at hlow hup
  set K := max (|rgEffectiveLowerOffset N|) (|rgEffectiveUpperOffset N 1|)
  have hK1 : -K ≤ -rgEffectiveLowerOffset N :=
    neg_le_neg (le_trans (le_abs_self _) (le_max_left _ _))
  have hK2 : rgEffectiveUpperOffset N 1 ≤ K :=
    le_trans (le_abs_self _) (le_max_right _ _)
  have hdenom_pos : 0 < ((∏ α : Fin 4, M α : ℕ) : ℝ) * Real.log β :=
    mul_pos hvol_pos hlog_pos
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← neg_div]
    have hle : (((45 * ((N : ℝ) ^ 2 - 1)) / 2) * Real.log β - K) *
        ((∏ α : Fin 4, M α : ℕ) : ℝ) ≤
        effectiveRGAction β (toronFlatConfig (L := M) W) := by
      have hm := mul_le_mul_of_nonneg_right
        (add_le_add_left hK1 (((45 * ((N : ℝ) ^ 2 - 1)) / 2) * Real.log β))
        (le_of_lt hvol_pos)
      linarith
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hdenom_pos)
    have hsplit : ((((45 * ((N : ℝ) ^ 2 - 1)) / 2) * Real.log β - K) *
        ((∏ α : Fin 4, M α : ℕ) : ℝ)) /
        (((∏ α : Fin 4, M α : ℕ) : ℝ) * Real.log β) =
        (45 * ((N : ℝ) ^ 2 - 1)) / 2 + (-K / Real.log β) := by
      field_simp [ne_of_gt hvol_pos, ne_of_gt hlog_pos]
      ring
    rw [hsplit] at hdiv
    linarith
  · rw [sub_le_iff_le_add]
    have hle : effectiveRGAction β (toronFlatConfig (L := M) W) ≤
        (((45 * ((N : ℝ) ^ 2 - 1)) / 2) * Real.log β + K) *
          ((∏ α : Fin 4, M α : ℕ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right
        (add_le_add_left hK2 (((45 * ((N : ℝ) ^ 2 - 1)) / 2) * Real.log β))
        (le_of_lt hvol_pos)
      linarith
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hdenom_pos)
    have hsplit : ((((45 * ((N : ℝ) ^ 2 - 1)) / 2) * Real.log β + K) *
        ((∏ α : Fin 4, M α : ℕ) : ℝ)) /
        (((∏ α : Fin 4, M α : ℕ) : ℝ) * Real.log β) =
        (45 * ((N : ℝ) ^ 2 - 1)) / 2 + K / Real.log β := by
      field_simp [ne_of_gt hvol_pos, ne_of_gt hlog_pos]
    rw [hsplit] at hdiv
    linarith

/-! ## Section 3: Orthogonal $L^2(\mu_\beta)$ UV–IR Conditional RG Variance & Correlator
Decomposition, `3 (16^k - 1)` Multi-Scale Degree-of-Freedom Cascade, and Extensive 3D
Zero-Momentum ($\mathbf{p} = \mathbf{0}$) $A_1^{++}$ Glueball Step-Ratio Positivity -/

/-- Exact conditional Wilson–Balaban RG fiber expectation `𝔼_β[F | V]`: integrates out all
`45 ∏_α M_α` ultraviolet chord links in Balaban block-axial gauge (`spliceCoarseBackbone V W`) at
fixed coarse gauge configuration `V : GaugeConfig N M`, normalized by
`effectiveRGBoltzmannWeight β V > 0`. -/
noncomputable def condRGExpectation {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) (F : GaugeConfig N (fun α => 2 * M α) → ℝ) (V : GaugeConfig N M) : ℝ :=
  (∫ W : GaugeConfig N (fun α => 2 * M α),
    F (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W)
      ∂(configHaar N (fun α => 2 * M α))) /
    effectiveRGBoltzmannWeight β V

/-- Exact conditional Wilson–Balaban RG fiber variance
`Var_β(F | V) = 𝔼_β[(F - (𝔼_β[F | ·] ∘ pureDecimatedGaugeConfig))² | V]` measuring the local
ultraviolet fluctuation energy of `F` above the coarse background `V : GaugeConfig N M`. -/
noncomputable def condRGVariance {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) (F : GaugeConfig N (fun α => 2 * M α) → ℝ) (V : GaugeConfig N M) : ℝ :=
  condRGExpectation β
    (fun U => (F U - condRGExpectation β F (pureDecimatedGaugeConfig U)) ^ 2) V

private theorem continuous_condRGExpectation_b43 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF : Continuous F) :
    Continuous (condRGExpectation β F) := by
  unfold condRGExpectation
  have hc := continuous_parametric_integral_of_continuous
    (μ := configHaar N (fun α => 2 * M α))
    (f := fun (V : GaugeConfig N M) (W : GaugeConfig N (fun α => 2 * M α)) =>
      F (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W))
    ((hF.comp continuous_spliceCoarseBackbone_b43).mul
      ((continuous_boltzmannWeight β).comp continuous_spliceCoarseBackbone_b43))
    (s := Set.univ) isCompact_univ
  have hnum : Continuous (fun V : GaugeConfig N M =>
      ∫ W : GaugeConfig N (fun α => 2 * M α),
        F (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W)
          ∂(configHaar N (fun α => 2 * M α))) := by
    simpa only [Measure.restrict_univ] using hc
  exact hnum.div (continuous_effectiveRGBoltzmannWeight_b43 β)
    (fun V => ne_of_gt (effectiveRGBoltzmannWeight_pos_b43 β V))

private theorem continuous_condRGVariance_b43 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF : Continuous F) :
    Continuous (condRGVariance β F) := by
  unfold condRGVariance
  refine continuous_condRGExpectation_b43 β ?_
  exact (hF.sub ((continuous_condRGExpectation_b43 β hF).comp
    continuous_pureDecimatedGaugeConfig_b43)).pow 2

private theorem condRGVariance_eq_fiber_b43 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) (F : GaugeConfig N (fun α => 2 * M α) → ℝ) (V : GaugeConfig N M) :
    condRGVariance β F V =
      (∫ W : GaugeConfig N (fun α => 2 * M α),
        (F (spliceCoarseBackbone V W) - condRGExpectation β F V) ^ 2 *
          boltzmannWeight β (spliceCoarseBackbone V W)
          ∂(configHaar N (fun α => 2 * M α))) /
        effectiveRGBoltzmannWeight β V := by
  unfold condRGVariance
  rw [condRGExpectation]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
  dsimp only
  rw [(pureDecimated_algebraic_identities_b43.2.2.1 V W).1]

private theorem condRGVariance_nonneg_b43 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) (F : GaugeConfig N (fun α => 2 * M α) → ℝ) (V : GaugeConfig N M) :
    0 ≤ condRGVariance β F V := by
  rw [condRGVariance_eq_fiber_b43]
  exact div_nonneg
    (integral_nonneg fun W =>
      mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β _)))
    (le_of_lt (effectiveRGBoltzmannWeight_pos_b43 β V))

private theorem condRGExpectation_pullback_b43 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (β : ℝ) (O : GaugeConfig N M → ℝ) (V : GaugeConfig N M) :
    condRGExpectation β (O ∘ pureDecimatedGaugeConfig) V = O V ∧
      condRGVariance β (O ∘ pureDecimatedGaugeConfig) V = 0 := by
  have hexp : condRGExpectation β (O ∘ pureDecimatedGaugeConfig) V = O V := by
    unfold condRGExpectation
    have hpt : (fun W : GaugeConfig N (fun α => 2 * M α) =>
        (O ∘ pureDecimatedGaugeConfig) (spliceCoarseBackbone V W) *
          boltzmannWeight β (spliceCoarseBackbone V W)) =
        fun W => O V * boltzmannWeight β (spliceCoarseBackbone V W) := by
      funext W
      simp only [Function.comp_apply, (pureDecimated_algebraic_identities_b43.2.2.1 V W).1]
    rw [hpt, integral_const_mul]
    exact mul_div_cancel_right₀ (O V)
      (ne_of_gt (effectiveRGBoltzmannWeight_pos_b43 β V))
  refine ⟨hexp, ?_⟩
  rw [condRGVariance_eq_fiber_b43, hexp]
  have hzero : (fun W : GaugeConfig N (fun α => 2 * M α) =>
      ((O ∘ pureDecimatedGaugeConfig) (spliceCoarseBackbone V W) - O V) ^ 2 *
        boltzmannWeight β (spliceCoarseBackbone V W)) = fun _ => 0 := by
    funext W
    simp only [Function.comp_apply, (pureDecimated_algebraic_identities_b43.2.2.1 V W).1,
      sub_self, sq, zero_mul]
  rw [hzero, integral_zero, zero_div]

private theorem condRGExpectation_gauge_and_timeShift_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    (F : GaugeConfig N (fun α => 2 * M α) → ℝ) :
    ((∀ (Γ : Site4D (fun α => 2 * M α) → SUN N) (U : GaugeConfig N (fun α => 2 * M α)),
        F (gaugeTransform Γ U) = F U) →
      ∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M),
        condRGExpectation β F (gaugeTransform γ_c V) = condRGExpectation β F V ∧
          condRGVariance β F (gaugeTransform γ_c V) = condRGVariance β F V) ∧
    (∀ (τ : ℕ) (V : GaugeConfig N M),
      condRGExpectation β
          (fun U => F (timeShiftConfig (((2 * τ : ℕ) : ZMod ((fun α => 2 * M α) 0))) U)) V =
        condRGExpectation β F (timeShiftConfig ((τ : ZMod (M 0))) V) ∧
      condRGVariance β
          (fun U => F (timeShiftConfig (((2 * τ : ℕ) : ZMod ((fun α => 2 * M α) 0))) U)) V =
        condRGVariance β F (timeShiftConfig ((τ : ZMod (M 0))) V)) := by
  have hbw_sym := effectiveRGBoltzmannWeight_gauge_and_timeShift_b43 (N := N) (M := M) β
  refine ⟨?_, ?_⟩
  · intro hFg γ_c V
    have hexp : condRGExpectation β F (gaugeTransform γ_c V) = condRGExpectation β F V := by
      unfold condRGExpectation
      rw [(hbw_sym.1 γ_c V).1]
      congr 1
      rw [← integral_gaugeTransform_eq_self_b43 (prolongCoarseGauge γ_c)
        (fun W => F (spliceCoarseBackbone (gaugeTransform γ_c V) W) *
          boltzmannWeight β (spliceCoarseBackbone (gaugeTransform γ_c V) W))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
      dsimp only [boltzmannWeight]
      rw [spliceCoarseBackbone_prolongCoarseGauge_b43 γ_c V W, hFg,
        wilsonAction_gaugeTransform]
    refine ⟨hexp, ?_⟩
    rw [condRGVariance_eq_fiber_b43, condRGVariance_eq_fiber_b43, hexp, (hbw_sym.1 γ_c V).1]
    congr 1
    rw [← integral_gaugeTransform_eq_self_b43 (prolongCoarseGauge γ_c)
      (fun W => (F (spliceCoarseBackbone (gaugeTransform γ_c V) W) -
        condRGExpectation β F V) ^ 2 *
        boltzmannWeight β (spliceCoarseBackbone (gaugeTransform γ_c V) W))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    dsimp only [boltzmannWeight]
    rw [spliceCoarseBackbone_prolongCoarseGauge_b43 γ_c V W, hFg,
      wilsonAction_gaugeTransform]
  · intro τ V
    let τ2 : ZMod ((fun α => 2 * M α) 0) := ((2 * τ : ℕ) : ZMod ((fun α => 2 * M α) 0))
    let τc : ZMod (M 0) := (τ : ZMod (M 0))
    have hexp : condRGExpectation β (fun U => F (timeShiftConfig τ2 U)) V =
        condRGExpectation β F (timeShiftConfig τc V) := by
      unfold condRGExpectation
      rw [← (hbw_sym.2.1 τ V).1]
      congr 1
      rw [← integral_timeShiftConfig_eq_self_b43 τ2
        (fun W => F (spliceCoarseBackbone (timeShiftConfig τc V) W) *
          boltzmannWeight β (spliceCoarseBackbone (timeShiftConfig τc V) W))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
      dsimp only [boltzmannWeight, τ2, τc]
      rw [spliceCoarseBackbone_timeShiftConfig_b43 τ V W, wilsonAction_timeShiftConfig]
    refine ⟨hexp, ?_⟩
    rw [condRGVariance_eq_fiber_b43, condRGVariance_eq_fiber_b43, hexp, ← (hbw_sym.2.1 τ V).1]
    congr 1
    rw [← integral_timeShiftConfig_eq_self_b43 τ2
      (fun W => (F (spliceCoarseBackbone (timeShiftConfig τc V) W) -
        condRGExpectation β F (timeShiftConfig τc V)) ^ 2 *
        boltzmannWeight β (spliceCoarseBackbone (timeShiftConfig τc V) W))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    dsimp only [boltzmannWeight, τ2, τc]
    rw [spliceCoarseBackbone_timeShiftConfig_b43 τ V W, wilsonAction_timeShiftConfig]

private theorem wilsonExpectation_eq_effectiveRG_condRG_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {G : GaugeConfig N (fun α => 2 * M α) → ℝ} (hG : Continuous G)
    (hax : ∀ U : GaugeConfig N (fun α => 2 * M α), G (blockAxialGaugeFix U) = G U) :
    wilsonExpectation N (fun α => 2 * M α) β G =
      effectiveRGExpectation β (condRGExpectation β G) := by
  unfold wilsonExpectation effectiveRGExpectation
  rw [integral_effectiveRGBoltzmannWeight_eq_partition_b43 β]
  congr 1
  have hbw_fn : (fun U : GaugeConfig N (fun α => 2 * M α) => G U * boltzmannWeight β U) =
      fun U => (fun X => G X * boltzmannWeight β X) (blockAxialGaugeFix U) := by
    funext U
    dsimp only [boltzmannWeight]
    rw [hax U, blockAxialGaugeFix, wilsonAction_gaugeTransform]
  rw [hbw_fn]
  have hGb_cont : Continuous (fun X : GaugeConfig N (fun α => 2 * M α) =>
      G X * boltzmannWeight β X) := hG.mul (continuous_boltzmannWeight β)
  rw [integral_blockAxialGaugeFix_eq_blockTreeProject_b43 hGb_cont,
    integral_blockTreeProject_eq_spliceCoarseBackbone_b43 hGb_cont]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  unfold condRGExpectation
  exact (div_mul_cancel₀ _ (ne_of_gt (effectiveRGBoltzmannWeight_pos_b43 β V))).symm

private theorem blockAxialGaugeFix_even_timeShift_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (τ : ℕ) (U : GaugeConfig N (fun α => 2 * M α)) :
    blockAxialGaugeFix
        (timeShiftConfig (((2 * τ : ℕ) : ZMod ((fun α => 2 * M α) 0))) U) =
      timeShiftConfig (((2 * τ : ℕ) : ZMod ((fun α => 2 * M α) 0)))
        (blockAxialGaugeFix U) := by
  let τ2 : ZMod ((fun α => 2 * M α) 0) := ((2 * τ : ℕ) : ZMod (2 * M 0))
  have hmod_pres : ∀ (x : Site4D (fun α => 2 * M α)) (α : Fin 4),
      (timeShiftSite τ2 x α).val % 2 = (x α).val % 2 := by
    intro x α
    by_cases hα : α = 0
    · subst hα
      simp only [timeShiftSite, Function.update_self]
      have hadd : x 0 + τ2 = (((x 0).val + 2 * τ : ℕ) : ZMod (2 * M 0)) := by
        dsimp only [τ2]
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hadd, ZMod.val_natCast (2 * M 0) ((x 0).val + 2 * τ),
        Nat.mod_mod_of_dvd _ ⟨M 0, rfl⟩]
      omega
    · simp [timeShiftSite, Function.update_of_ne hα]
  have hcoarse_shift : ∀ (x : Site4D (fun α => 2 * M α)),
      blockCoarseSite (timeShiftSite τ2 x) =
        timeShiftSite ((τ : ZMod (M 0))) (blockCoarseSite x) := by
    intro x; ext α
    by_cases hα : α = 0
    · subst hα
      simp only [blockCoarseSite, timeShiftSite, Function.update_self]
      have hadd : x 0 + τ2 = (((x 0).val + 2 * τ : ℕ) : ZMod (2 * M 0)) := by
        dsimp only [τ2]
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hadd, ZMod.val_natCast (2 * M 0) ((x 0).val + 2 * τ)]
      have hdiv2 : (((x 0).val + 2 * τ) % (2 * M 0)) / 2 =
          ((x 0).val / 2 + τ) % (M 0) := by
        have h2 : (x 0).val + 2 * τ =
            (2 * M 0) * (((x 0).val / 2 + τ) / (M 0)) +
              (2 * (((x 0).val / 2 + τ) % (M 0)) + (x 0).val % 2) := by
          have h1 := Nat.div_add_mod ((x 0).val / 2 + τ) (M 0)
          have hx2 := Nat.div_add_mod (x 0).val 2
          linarith
        have hlt2 : 2 * (((x 0).val / 2 + τ) % (M 0)) + (x 0).val % 2 < 2 * M 0 := by
          have := Nat.mod_lt ((x 0).val / 2 + τ) (NeZero.pos (M 0))
          have := Nat.mod_lt (x 0).val (by decide : 0 < 2)
          omega
        rw [h2, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt2]
        omega
      rw [hdiv2, ZMod.natCast_mod ((x 0).val / 2 + τ) (M 0), Nat.cast_add]
    · simp [blockCoarseSite, timeShiftSite, Function.update_of_ne hα]
  have hcorner : ∀ x : Site4D (fun α => 2 * M α),
      blockCornerHolonomy (timeShiftConfig τ2 U) x =
        blockCornerHolonomy U (timeShiftSite τ2 x) := by
    intro x
    unfold blockCornerHolonomy
    have hz₀ : timeShiftSite τ2 (embedEvenSite (blockCoarseSite x)) =
        embedEvenSite (blockCoarseSite (timeShiftSite τ2 x)) := by
      rw [hcoarse_shift x, embedEvenSite_timeShiftSite_b43]
    have hz₁ : timeShiftSite τ2 (Function.update (embedEvenSite (blockCoarseSite x)) 0 (x 0)) =
        Function.update (embedEvenSite (blockCoarseSite (timeShiftSite τ2 x))) 0
          (timeShiftSite τ2 x 0) := by
      ext α
      by_cases hα : α = 0
      · subst hα; simp [timeShiftSite]
      · rw [ ← hz₀]; simp [timeShiftSite, Function.update_of_ne hα]
    have hz₂ : timeShiftSite τ2
        (Function.update (Function.update (embedEvenSite (blockCoarseSite x)) 0 (x 0)) 1 (x 1)) =
        Function.update
          (Function.update (embedEvenSite (blockCoarseSite (timeShiftSite τ2 x))) 0
            (timeShiftSite τ2 x 0)) 1 (timeShiftSite τ2 x 1) := by
      ext α
      by_cases hα : α = 1
      · subst hα; simp [timeShiftSite]
      · rw [← hz₁]
        by_cases hα0 : α = 0
        · subst hα0; simp [timeShiftSite]
        · simp [timeShiftSite, Function.update_of_ne hα, Function.update_of_ne hα0]
    have hz₃ : timeShiftSite τ2
        (Function.update
          (Function.update (Function.update (embedEvenSite (blockCoarseSite x)) 0 (x 0)) 1 (x 1))
          2 (x 2)) =
        Function.update
          (Function.update
            (Function.update (embedEvenSite (blockCoarseSite (timeShiftSite τ2 x))) 0
              (timeShiftSite τ2 x 0)) 1 (timeShiftSite τ2 x 1))
          2 (timeShiftSite τ2 x 2) := by
      ext α
      by_cases hα : α = 2
      · subst hα; simp [timeShiftSite]
      · rw [← hz₂]
        by_cases hα0 : α = 0
        · subst hα0; simp [timeShiftSite]
        · simp [timeShiftSite, Function.update_of_ne hα, Function.update_of_ne hα0]
    dsimp only
    rw [hmod_pres x 0, hmod_pres x 1, hmod_pres x 2, hmod_pres x 3]
    rw [timeShiftConfig_apply (L := fun α => 2 * M α) τ2 U,
      timeShiftConfig_apply (L := fun α => 2 * M α) τ2 U,
      timeShiftConfig_apply (L := fun α => 2 * M α) τ2 U,
      timeShiftConfig_apply (L := fun α => 2 * M α) τ2 U]
    rw [hz₃, hz₂, hz₁, hz₀]
  funext ⟨x, μ⟩
  rw [timeShiftConfig_apply (L := fun α => 2 * M α) τ2 (blockAxialGaugeFix U) x μ]
  unfold blockAxialGaugeFix gaugeTransform
  dsimp only
  rw [hcorner x, hcorner (shiftSite x μ), timeShiftSite_shiftSite_b43]
  rw [timeShiftConfig_apply (L := fun α => 2 * M α) τ2 U x μ]

private theorem abs_correlator_le_variance_of_mean_zero_b43
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    {A : GaugeConfig N L → ℝ} (hA : Continuous A)
    (hmean0 : wilsonExpectation N L β A = 0) (t : ℕ) :
    |sliceConnectedCorrelator N L β A t| ≤ wilsonVariance N L β A := by
  let τz : ZMod (L 0) := (t : ZMod (L 0))
  let At : GaugeConfig N L → ℝ := fun U => A (timeShiftConfig τz U)
  have hAt : Continuous At := hA.comp (continuous_timeShiftConfig τz)
  have hbw : Continuous (boltzmannWeight (N := N) (L := L) β) := continuous_boltzmannWeight β
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hcorr : sliceConnectedCorrelator N L β A t =
      wilsonExpectation N L β (fun U => A U * At U) := by
    rw [sliceConnectedCorrelator_eq_expect_mul_sub_sq_b43 β hA t, hmean0]
    ring
  have hvar : wilsonVariance N L β A = wilsonExpectation N L β (fun U => A U ^ 2) := by
    unfold wilsonVariance
    simp only [hmean0, sub_zero]
  have hvar_t : wilsonExpectation N L β (fun U => At U ^ 2) =
      wilsonExpectation N L β (fun U => A U ^ 2) :=
    wilsonExpectation_timeShiftConfig β τz (fun U => A U ^ 2)
  rw [hcorr, hvar]
  unfold wilsonExpectation
  rw [abs_div, abs_of_pos hZ_pos]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
  have hint_abs : Integrable (fun U => |A U * At U * boltzmannWeight β U|) (configHaar N L) :=
    (((hA.mul hAt).mul hbw).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_A2 : Integrable (fun U => A U ^ 2 * boltzmannWeight β U) (configHaar N L) :=
    ((hA.pow 2).mul hbw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_At2 : Integrable (fun U => At U ^ 2 * boltzmannWeight β U) (configHaar N L) :=
    ((hAt.pow 2).mul hbw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_avg : Integrable
      (fun U => ((1 / 2 : ℝ) * (A U ^ 2 + At U ^ 2)) * boltzmannWeight β U) (configHaar N L) :=
    ((continuous_const.mul ((hA.pow 2).add (hAt.pow 2))).mul hbw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ U : GaugeConfig N L,
      |A U * At U * boltzmannWeight β U| ≤
        ((1 / 2 : ℝ) * (A U ^ 2 + At U ^ 2)) * boltzmannWeight β U := by
    intro U
    have hw_pos : 0 < boltzmannWeight β U := boltzmannWeight_pos β U
    rw [abs_mul, abs_of_pos hw_pos]
    refine mul_le_mul_of_nonneg_right ?_ (le_of_lt hw_pos)
    have hsq : 0 ≤ (|A U| - |At U|) ^ 2 := sq_nonneg _
    have hexp_sq : (|A U| - |At U|) ^ 2 = A U ^ 2 + At U ^ 2 - 2 * |A U * At U| := by
      rw [sub_sq, sq_abs, sq_abs, mul_assoc 2 |A U| |At U|, ← abs_mul]
      ring
    linarith
  have hsame : (∫ U, At U ^ 2 * boltzmannWeight β U ∂(configHaar N L)) =
      ∫ U, A U ^ 2 * boltzmannWeight β U ∂(configHaar N L) := by
    unfold wilsonExpectation at hvar_t
    exact (div_left_inj' (ne_of_gt hZ_pos)).mp hvar_t
  calc |∫ U, A U * At U * boltzmannWeight β U ∂(configHaar N L)|
      ≤ ∫ U, |A U * At U * boltzmannWeight β U| ∂(configHaar N L) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ U, ((1 / 2 : ℝ) * (A U ^ 2 + At U ^ 2)) * boltzmannWeight β U ∂(configHaar N L) :=
        integral_mono hint_abs hint_avg hpt
    _ = (1 / 2 : ℝ) * ((∫ U, A U ^ 2 * boltzmannWeight β U ∂(configHaar N L)) +
          (∫ U, At U ^ 2 * boltzmannWeight β U ∂(configHaar N L))) := by
        have hrew : (fun U : GaugeConfig N L =>
            ((1 / 2 : ℝ) * (A U ^ 2 + At U ^ 2)) * boltzmannWeight β U) =
            fun U => (1 / 2 : ℝ) *
              (A U ^ 2 * boltzmannWeight β U + At U ^ 2 * boltzmannWeight β U) := by
          funext U; ring
        rw [hrew, integral_const_mul, integral_add hint_A2 hint_At2]
    _ = ∫ U, A U ^ 2 * boltzmannWeight β U ∂(configHaar N L) := by
        rw [hsame]; ring

private theorem condRG_uvIr_orthogonality_and_totalVariance_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF : Continuous F)
    (hax : ∀ U : GaugeConfig N (fun α => 2 * M α), F (blockAxialGaugeFix U) = F U) :
    let F_IR : GaugeConfig N (fun α => 2 * M α) → ℝ :=
      (condRGExpectation β F) ∘ pureDecimatedGaugeConfig
    let F_UV : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U => F U - F_IR U
    wilsonExpectation N (fun α => 2 * M α) β F =
      effectiveRGExpectation β (condRGExpectation β F) ∧
    wilsonExpectation N (fun α => 2 * M α) β F_UV = 0 ∧
    (∀ {O : GaugeConfig N M → ℝ}, Continuous O →
      wilsonExpectation N (fun α => 2 * M α) β
        (fun U => F_UV U * O (pureDecimatedGaugeConfig U)) = 0) ∧
    wilsonVariance N (fun α => 2 * M α) β F_UV =
      effectiveRGExpectation β (condRGVariance β F) ∧
    wilsonVariance N (fun α => 2 * M α) β F =
      wilsonVariance N (fun α => 2 * M α) β F_IR +
        effectiveRGExpectation β (condRGVariance β F) := by
  let f_c : GaugeConfig N M → ℝ := condRGExpectation β F
  have hf_c_cont : Continuous f_c := continuous_condRGExpectation_b43 β hF
  let F_IR : GaugeConfig N (fun α => 2 * M α) → ℝ := f_c ∘ pureDecimatedGaugeConfig
  let F_UV : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U => F U - F_IR U
  have hF_IR_cont : Continuous F_IR := hf_c_cont.comp continuous_pureDecimatedGaugeConfig_b43
  have hF_UV_cont : Continuous F_UV := hF.sub hF_IR_cont
  have hF_IR_ax : ∀ U : GaugeConfig N (fun α => 2 * M α),
      F_IR (blockAxialGaugeFix U) = F_IR U := by
    intro U; dsimp only [F_IR, Function.comp_apply]
    rw [pureDecimated_algebraic_identities_b43.1 U]
  have hF_UV_ax : ∀ U : GaugeConfig N (fun α => 2 * M α),
      F_UV (blockAxialGaugeFix U) = F_UV U := by
    intro U; dsimp only [F_UV]; rw [hax U, hF_IR_ax U]
  have htower_F : wilsonExpectation N (fun α => 2 * M α) β F =
      effectiveRGExpectation β f_c :=
    wilsonExpectation_eq_effectiveRG_condRG_b43 β hF hax
  have hcond_UV_zero : ∀ V : GaugeConfig N M, condRGExpectation β F_UV V = 0 := by
    intro V
    unfold condRGExpectation
    have hpt : (fun W : GaugeConfig N (fun α => 2 * M α) =>
        F_UV (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W)) =
        fun W => F (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W) -
          f_c V * boltzmannWeight β (spliceCoarseBackbone V W) := by
      funext W
      dsimp only [F_UV, F_IR, Function.comp_apply]
      rw [(pureDecimated_algebraic_identities_b43.2.2.1 V W).1]
      ring
    have hint1 : Integrable (fun W : GaugeConfig N (fun α => 2 * M α) =>
        F (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W))
        (configHaar N (fun α => 2 * M α)) :=
      ((hF.comp (continuous_spliceCoarseBackbone_b43.comp
        (Continuous.prodMk continuous_const continuous_id))).mul
        ((continuous_boltzmannWeight β).comp (continuous_spliceCoarseBackbone_b43.comp
          (Continuous.prodMk continuous_const continuous_id)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun W : GaugeConfig N (fun α => 2 * M α) =>
        f_c V * boltzmannWeight β (spliceCoarseBackbone V W))
        (configHaar N (fun α => 2 * M α)) :=
      ((continuous_const.mul
        ((continuous_boltzmannWeight β).comp (continuous_spliceCoarseBackbone_b43.comp
          (Continuous.prodMk continuous_const continuous_id))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hpt, integral_sub hint1 hint2, integral_const_mul]
    have hfc_mul : f_c V * effectiveRGBoltzmannWeight β V =
        ∫ W : GaugeConfig N (fun α => 2 * M α),
          F (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W)
            ∂(configHaar N (fun α => 2 * M α)) :=
      div_mul_cancel₀ _ (ne_of_gt (effectiveRGBoltzmannWeight_pos_b43 β V))
    change ((∫ W, F (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W)
        ∂(configHaar N (fun α => 2 * M α))) -
      f_c V * effectiveRGBoltzmannWeight β V) / effectiveRGBoltzmannWeight β V = 0
    rw [hfc_mul, sub_self, zero_div]
  have horth : ∀ {O : GaugeConfig N M → ℝ}, Continuous O →
      wilsonExpectation N (fun α => 2 * M α) β
        (fun U => F_UV U * O (pureDecimatedGaugeConfig U)) = 0 := by
    intro O hO
    have hprod_cont : Continuous (fun U => F_UV U * O (pureDecimatedGaugeConfig U)) :=
      hF_UV_cont.mul (hO.comp continuous_pureDecimatedGaugeConfig_b43)
    have hprod_ax : ∀ U : GaugeConfig N (fun α => 2 * M α),
        F_UV (blockAxialGaugeFix U) * O (pureDecimatedGaugeConfig (blockAxialGaugeFix U)) =
          F_UV U * O (pureDecimatedGaugeConfig U) := by
      intro U; rw [hF_UV_ax U, pureDecimated_algebraic_identities_b43.1 U]
    rw [wilsonExpectation_eq_effectiveRG_condRG_b43 β hprod_cont hprod_ax]
    have hcond0 : condRGExpectation β (fun U => F_UV U * O (pureDecimatedGaugeConfig U)) =
        fun _ => 0 := by
      funext V
      unfold condRGExpectation
      have hpt : (fun W : GaugeConfig N (fun α => 2 * M α) =>
          (F_UV (spliceCoarseBackbone V W) *
            O (pureDecimatedGaugeConfig (spliceCoarseBackbone V W))) *
            boltzmannWeight β (spliceCoarseBackbone V W)) =
          fun W => O V *
            (F_UV (spliceCoarseBackbone V W) * boltzmannWeight β (spliceCoarseBackbone V W)) := by
        funext W
        rw [(pureDecimated_algebraic_identities_b43.2.2.1 V W).1]
        ring
      rw [hpt, integral_const_mul, mul_div_assoc]
      change O V * condRGExpectation β F_UV V = 0
      rw [hcond_UV_zero V, mul_zero]
    rw [hcond0]
    unfold effectiveRGExpectation
    simp only [zero_mul, integral_zero, zero_div]
  have hmean_UV : wilsonExpectation N (fun α => 2 * M α) β F_UV = 0 := by
    have h1 := horth (O := fun _ => (1 : ℝ)) continuous_const
    simpa only [mul_one] using h1
  have hvar_UV : wilsonVariance N (fun α => 2 * M α) β F_UV =
      effectiveRGExpectation β (condRGVariance β F) := by
    unfold wilsonVariance
    simp only [hmean_UV, sub_zero]
    exact wilsonExpectation_eq_effectiveRG_condRG_b43 β (hF_UV_cont.pow 2)
      (fun U => by rw [hF_UV_ax U])
  have hZ_pos : 0 < partitionFunction N (fun α => 2 * M α) β :=
    partitionFunction_pos N (fun α => 2 * M α) β
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) :=
    continuous_boltzmannWeight β
  have hmean_IR : wilsonExpectation N (fun α => 2 * M α) β F_IR =
      wilsonExpectation N (fun α => 2 * M α) β F := by
    rw [htower_F]
    exact wilsonExpectation_pureDecimated_eq_effectiveRGExpectation_b43 β hf_c_cont
  have hlaw_var : wilsonVariance N (fun α => 2 * M α) β F =
      wilsonVariance N (fun α => 2 * M α) β F_IR +
        effectiveRGExpectation β (condRGVariance β F) := by
    rw [← hvar_UV]
    let μF : ℝ := wilsonExpectation N (fun α => 2 * M α) β F
    let A : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U => F_IR U - μF
    have hA_cont : Continuous A := hF_IR_cont.sub continuous_const
    have hcross0 : wilsonExpectation N (fun α => 2 * M α) β
        (fun U => F_UV U * A U) = 0 :=
      horth (O := fun V => f_c V - μF) (hf_c_cont.sub continuous_const)
    unfold wilsonVariance
    simp only [hmean_IR, hmean_UV, sub_zero]
    change wilsonExpectation N (fun α => 2 * M α) β (fun U => (F U - μF) ^ 2) =
      wilsonExpectation N (fun α => 2 * M α) β (fun U => A U ^ 2) +
        wilsonExpectation N (fun α => 2 * M α) β (fun U => F_UV U ^ 2)
    have hpt : ∀ U : GaugeConfig N (fun α => 2 * M α),
        (F U - μF) ^ 2 * boltzmannWeight β U =
          (A U ^ 2 * boltzmannWeight β U + F_UV U ^ 2 * boltzmannWeight β U) +
            (2 * ((F_UV U * A U) * boltzmannWeight β U)) := by
      intro U
      have hsum : F U - μF = A U + F_UV U := by
        dsimp only [A, F_UV]; ring
      rw [hsum]; ring
    have hint_A2 : Integrable (fun U => A U ^ 2 * boltzmannWeight β U)
        (configHaar N (fun α => 2 * M α)) :=
      ((hA_cont.pow 2).mul hbw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_UV2 : Integrable (fun U => F_UV U ^ 2 * boltzmannWeight β U)
        (configHaar N (fun α => 2 * M α)) :=
      ((hF_UV_cont.pow 2).mul hbw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_sum : Integrable
        (fun U => A U ^ 2 * boltzmannWeight β U + F_UV U ^ 2 * boltzmannWeight β U)
        (configHaar N (fun α => 2 * M α)) :=
      (((hA_cont.pow 2).mul hbw_cont).add ((hF_UV_cont.pow 2).mul hbw_cont)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_cr2 : Integrable (fun U => 2 * ((F_UV U * A U) * boltzmannWeight β U))
        (configHaar N (fun α => 2 * M α)) :=
      (continuous_const.mul ((hF_UV_cont.mul hA_cont).mul hbw_cont)
        ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold wilsonExpectation at hcross0 ⊢
    have hcr_int0 : (∫ U, (F_UV U * A U) * boltzmannWeight β U
        ∂(configHaar N (fun α => 2 * M α))) = 0 :=
      (div_eq_zero_iff.mp hcross0).resolve_right (ne_of_gt hZ_pos)
    simp_rw [hpt]
    rw [integral_add hint_sum hint_cr2,
      integral_add hint_A2 hint_UV2, integral_const_mul, hcr_int0, mul_zero, add_zero, add_div]
  exact ⟨htower_F, hmean_UV, fun hO => horth hO, hvar_UV, hlaw_var⟩

private theorem condRG_correlator_split_b43
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {F : GaugeConfig N (fun α => 2 * M α) → ℝ} (hF : Continuous F)
    (hax : ∀ U : GaugeConfig N (fun α => 2 * M α), F (blockAxialGaugeFix U) = F U)
    (τ : ℕ) :
    let F_IR : GaugeConfig N (fun α => 2 * M α) → ℝ :=
      (condRGExpectation β F) ∘ pureDecimatedGaugeConfig
    let F_UV : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U => F U - F_IR U
    sliceConnectedCorrelator N (fun α => 2 * M α) β F (2 * τ) =
      effectiveRGConnectedCorrelator β (condRGExpectation β F) τ +
        sliceConnectedCorrelator N (fun α => 2 * M α) β F_UV (2 * τ) ∧
    |sliceConnectedCorrelator N (fun α => 2 * M α) β F (2 * τ) -
        effectiveRGConnectedCorrelator β (condRGExpectation β F) τ| ≤
      effectiveRGExpectation β (condRGVariance β F) := by
  rcases condRG_uvIr_orthogonality_and_totalVariance_b43 β hF hax with
    ⟨htower_F, hmean_UV, horth, hvar_UV, _⟩
  let f_c : GaugeConfig N M → ℝ := condRGExpectation β F
  have hf_c_cont : Continuous f_c := continuous_condRGExpectation_b43 β hF
  let F_IR : GaugeConfig N (fun α => 2 * M α) → ℝ := f_c ∘ pureDecimatedGaugeConfig
  let F_UV : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U => F U - F_IR U
  have hF_IR_cont : Continuous F_IR := hf_c_cont.comp continuous_pureDecimatedGaugeConfig_b43
  have hF_UV_cont : Continuous F_UV := hF.sub hF_IR_cont
  have hZ_pos : 0 < partitionFunction N (fun α => 2 * M α) β :=
    partitionFunction_pos N (fun α => 2 * M α) β
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) :=
    continuous_boltzmannWeight β
  have hmean_IR : wilsonExpectation N (fun α => 2 * M α) β F_IR =
      wilsonExpectation N (fun α => 2 * M α) β F := by
    rw [htower_F]
    exact wilsonExpectation_pureDecimated_eq_effectiveRGExpectation_b43 β hf_c_cont
  let τ2 : ZMod ((fun α => 2 * M α) 0) := ((2 * τ : ℕ) : ZMod ((fun α => 2 * M α) 0))
  let τc : ZMod (M 0) := (τ : ZMod (M 0))
  have hτ2_cont : Continuous (timeShiftConfig (N := N) (L := fun α => 2 * M α) τ2) :=
    continuous_timeShiftConfig (N := N) (L := fun α => 2 * M α) τ2
  have hτc_cont : Continuous (timeShiftConfig (N := N) (L := M) τc) :=
    continuous_timeShiftConfig (N := N) (L := M) τc
  have hcr1 : wilsonExpectation N (fun α => 2 * M α) β
      (fun U => F_UV U * F_IR (timeShiftConfig τ2 U)) = 0 := by
    have hpull_t : ∀ U : GaugeConfig N (fun α => 2 * M α),
        F_IR (timeShiftConfig τ2 U) =
          (fun V => f_c (timeShiftConfig τc V)) (pureDecimatedGaugeConfig U) := by
      intro U
      dsimp only [F_IR, Function.comp_apply, τ2, τc]
      rw [pureDecimated_timeShiftConfig_b43 τ U]
    simp_rw [hpull_t]
    exact horth (O := fun V => f_c (timeShiftConfig τc V)) (hf_c_cont.comp hτc_cont)
  have hcr2 : wilsonExpectation N (fun α => 2 * M α) β
      (fun U => F_IR U * F_UV (timeShiftConfig τ2 U)) = 0 := by
    let F_t : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U => F (timeShiftConfig τ2 U)
    have hF_t_cont : Continuous F_t := hF.comp hτ2_cont
    have hF_t_ax : ∀ U : GaugeConfig N (fun α => 2 * M α),
        F_t (blockAxialGaugeFix U) = F_t U := by
      intro U; dsimp only [F_t]
      rw [← blockAxialGaugeFix_even_timeShift_b43 τ U, hax]
    rcases condRG_uvIr_orthogonality_and_totalVariance_b43 β hF_t_cont hF_t_ax with
      ⟨_, _, horth_t, _, _⟩
    have hcond_Ft : condRGExpectation β F_t = fun V => f_c (timeShiftConfig τc V) := by
      funext V
      exact ((condRGExpectation_gauge_and_timeShift_b43 β F).2 τ V).1
    have hUV_t : ∀ U : GaugeConfig N (fun α => 2 * M α),
        F_IR U * F_UV (timeShiftConfig τ2 U) =
          (F_t U - condRGExpectation β F_t (pureDecimatedGaugeConfig U)) *
            f_c (pureDecimatedGaugeConfig U) := by
      intro U
      dsimp only [F_UV, F_IR, F_t, Function.comp_apply, τ2, τc]
      rw [hcond_Ft, pureDecimated_timeShiftConfig_b43 τ U]
      ring
    simp_rw [hUV_t]
    exact horth_t (O := f_c) hf_c_cont
  have hsplit_corr :
      sliceConnectedCorrelator N (fun α => 2 * M α) β F (2 * τ) =
        effectiveRGConnectedCorrelator β f_c τ +
          sliceConnectedCorrelator N (fun α => 2 * M α) β F_UV (2 * τ) := by
    rw [← sliceConnectedCorrelator_pureDecimated_eq_effectiveRG_b43 β hf_c_cont τ]
    change sliceConnectedCorrelator N (fun α => 2 * M α) β F (2 * τ) =
      sliceConnectedCorrelator N (fun α => 2 * M α) β F_IR (2 * τ) +
        sliceConnectedCorrelator N (fun α => 2 * M α) β F_UV (2 * τ)
    rw [sliceConnectedCorrelator_eq_expect_mul_sub_sq_b43 β hF (2 * τ),
      sliceConnectedCorrelator_eq_expect_mul_sub_sq_b43 β hF_IR_cont (2 * τ),
      sliceConnectedCorrelator_eq_expect_mul_sub_sq_b43 β hF_UV_cont (2 * τ),
      hmean_IR, hmean_UV]
    have hprod_split :
        wilsonExpectation N (fun α => 2 * M α) β (fun U => F U * F (timeShiftConfig τ2 U)) =
          wilsonExpectation N (fun α => 2 * M α) β
            (fun U => F_IR U * F_IR (timeShiftConfig τ2 U)) +
          wilsonExpectation N (fun α => 2 * M α) β
            (fun U => F_UV U * F_UV (timeShiftConfig τ2 U)) := by
      have hpt : ∀ U : GaugeConfig N (fun α => 2 * M α),
          (F U * F (timeShiftConfig τ2 U)) * boltzmannWeight β U =
            ((F_IR U * F_IR (timeShiftConfig τ2 U)) * boltzmannWeight β U +
              (F_UV U * F_UV (timeShiftConfig τ2 U)) * boltzmannWeight β U) +
            ((F_UV U * F_IR (timeShiftConfig τ2 U)) * boltzmannWeight β U +
              (F_IR U * F_UV (timeShiftConfig τ2 U)) * boltzmannWeight β U) := by
        intro U
        have h1 : F U = F_IR U + F_UV U := by dsimp only [F_UV]; ring
        have h2 : F (timeShiftConfig τ2 U) =
            F_IR (timeShiftConfig τ2 U) + F_UV (timeShiftConfig τ2 U) := by
          dsimp only [F_UV]; ring
        rw [h1, h2]; ring
      have hint_ii : Integrable
          (fun U => (F_IR U * F_IR (timeShiftConfig τ2 U)) * boltzmannWeight β U)
          (configHaar N (fun α => 2 * M α)) :=
        ((hF_IR_cont.mul (hF_IR_cont.comp hτ2_cont)).mul
          hbw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_uu : Integrable
          (fun U => (F_UV U * F_UV (timeShiftConfig τ2 U)) * boltzmannWeight β U)
          (configHaar N (fun α => 2 * M α)) :=
        ((hF_UV_cont.mul (hF_UV_cont.comp hτ2_cont)).mul
          hbw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_ui : Integrable
          (fun U => (F_UV U * F_IR (timeShiftConfig τ2 U)) * boltzmannWeight β U)
          (configHaar N (fun α => 2 * M α)) :=
        ((hF_UV_cont.mul (hF_IR_cont.comp hτ2_cont)).mul
          hbw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_iu : Integrable
          (fun U => (F_IR U * F_UV (timeShiftConfig τ2 U)) * boltzmannWeight β U)
          (configHaar N (fun α => 2 * M α)) :=
        ((hF_IR_cont.mul (hF_UV_cont.comp hτ2_cont)).mul
          hbw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_diag : Integrable
          (fun U => (F_IR U * F_IR (timeShiftConfig τ2 U)) * boltzmannWeight β U +
            (F_UV U * F_UV (timeShiftConfig τ2 U)) * boltzmannWeight β U)
          (configHaar N (fun α => 2 * M α)) :=
        (((hF_IR_cont.mul (hF_IR_cont.comp hτ2_cont)).mul hbw_cont).add
          ((hF_UV_cont.mul (hF_UV_cont.comp hτ2_cont)).mul hbw_cont)
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_off : Integrable
          (fun U => (F_UV U * F_IR (timeShiftConfig τ2 U)) * boltzmannWeight β U +
            (F_IR U * F_UV (timeShiftConfig τ2 U)) * boltzmannWeight β U)
          (configHaar N (fun α => 2 * M α)) :=
        (((hF_UV_cont.mul (hF_IR_cont.comp hτ2_cont)).mul hbw_cont).add
          ((hF_IR_cont.mul (hF_UV_cont.comp hτ2_cont)).mul hbw_cont)
          ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      unfold wilsonExpectation at hcr1 hcr2 ⊢
      have hc10 : (∫ U, (F_UV U * F_IR (timeShiftConfig τ2 U)) * boltzmannWeight β U
          ∂(configHaar N (fun α => 2 * M α))) = 0 :=
        (div_eq_zero_iff.mp hcr1).resolve_right (ne_of_gt hZ_pos)
      have hc20 : (∫ U, (F_IR U * F_UV (timeShiftConfig τ2 U)) * boltzmannWeight β U
          ∂(configHaar N (fun α => 2 * M α))) = 0 :=
        (div_eq_zero_iff.mp hcr2).resolve_right (ne_of_gt hZ_pos)
      simp_rw [hpt]
      rw [integral_add hint_diag hint_off,
        integral_add hint_ii hint_uu, integral_add hint_ui hint_iu,
        hc10, hc20, add_zero, add_zero, add_div]
    change wilsonExpectation N (fun α => 2 * M α) β (fun U => F U * F (timeShiftConfig τ2 U)) -
        (wilsonExpectation N (fun α => 2 * M α) β F) ^ 2 =
      (wilsonExpectation N (fun α => 2 * M α) β
          (fun U => F_IR U * F_IR (timeShiftConfig τ2 U)) -
        (wilsonExpectation N (fun α => 2 * M α) β F) ^ 2) +
      (wilsonExpectation N (fun α => 2 * M α) β
          (fun U => F_UV U * F_UV (timeShiftConfig τ2 U)) - 0 ^ 2)
    rw [hprod_split]; ring
  refine ⟨hsplit_corr, ?_⟩
  have hdiff :
      sliceConnectedCorrelator N (fun α => 2 * M α) β F (2 * τ) -
        effectiveRGConnectedCorrelator β f_c τ =
      sliceConnectedCorrelator N (fun α => 2 * M α) β F_UV (2 * τ) := by
    linarith
  rw [hdiff, ← hvar_UV]
  exact abs_correlator_le_variance_of_mean_zero_b43 β hF_UV_cont hmean_UV (2 * τ)

/-- **Flagship Theorem 3 (Orthogonal $L^2(\mu_\beta)$ UV–IR Conditional RG Expectation,
Non-Perturbative Law of Total Variance, and Two-Point Temporal Correlator Decomposition)**:
For every `N : ℕ`, `M : Fin 4 → ℕ` (`[∀ α, NeZero (M α)]`), and inverse coupling `β : ℝ`:
1. **Continuity, Positivity, Coarse Pullback Idempotence, and RG Equivariance**:
   For every continuous `F : GaugeConfig N (fun α => 2 * M α) → ℝ`:
   - `condRGExpectation β F` and `condRGVariance β F` are continuous on `GaugeConfig N M`, with
     `0 ≤ condRGVariance β F V` for all `V`;
   - Every coarse pullback `O ∘ pureDecimatedGaugeConfig` satisfies exact projection idempotence
     `condRGExpectation β (O ∘ pureDecimatedGaugeConfig) = O` and zero ultraviolet fiber variance
     `condRGVariance β (O ∘ pureDecimatedGaugeConfig) = 0`;
   - Fine `SU(N)^{2M}` gauge invariance of `F` implies coarse `SU(N)^M` gauge invariance of both
     `condRGExpectation β F` and `condRGVariance β F`, and Euclidean `2τ` time translation on
     `2 • M` intertwines equivariantly with `τ` time translation on `M`;
2. **Exact Tower Law, $L^2(\mu_\beta)$ UV–IR Orthogonality, Law of Total Variance, and Orthogonal
   Two-Point Temporal Correlator Split**:
   For every continuous `F : GaugeConfig N (fun α => 2 * M α) → ℝ` invariant under Balaban
   block-axial gauge fixing (`∀ U, F (blockAxialGaugeFix U) = F U`, which automatically holds for
   every fine gauge-invariant observable), letting
   `F_IR := (condRGExpectation β F) ∘ pureDecimatedGaugeConfig` and
   `F_UV := fun U => F U - F_IR U`:
   - **Tower Law & Zero UV Mean**:
     `wilsonExpectation N (2 • M) β F = effectiveRGExpectation β (condRGExpectation β F)` and
     `wilsonExpectation N (2 • M) β F_UV = 0`;
   - **$L^2(\mu_\beta)$ UV–IR Orthogonality**: for every continuous coarse observable
     `O : GaugeConfig N M → ℝ`,
     `wilsonExpectation N (2 • M) β (fun U => F_UV U * O (pureDecimatedGaugeConfig U)) = 0`;
   - **Exact Non-Perturbative UV–IR Law of Total Variance**:
     `wilsonVariance N (2 • M) β F_UV = effectiveRGExpectation β (condRGVariance β F)` and
     `wilsonVariance N (2 • M) β F = wilsonVariance N (2 • M) β F_IR + effectiveRGExpectation β (condRGVariance β F)`;
   - **Exact Orthogonal Even-Time Two-Point Correlator Split & UV Residual Bound**:
     for every coarse time lag `τ : ℕ`, both cross correlators between `F_IR` and `F_UV` vanish, yielding
     `sliceConnectedCorrelator N (2 • M) β F (2 * τ) = effectiveRGConnectedCorrelator β (condRGExpectation β F) τ + sliceConnectedCorrelator N (2 • M) β F_UV (2 * τ)`
     and
     `|sliceConnectedCorrelator N (2 • M) β F (2 * τ) - effectiveRGConnectedCorrelator β (condRGExpectation β F) τ| ≤ effectiveRGExpectation β (condRGVariance β F)`. -/
theorem condRGExpectation_orthogonal_uvIr_variance_and_correlator_decomposition
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ) :
    (∀ {F : GaugeConfig N (fun α => 2 * M α) → ℝ}, Continuous F →
      Continuous (condRGExpectation β F) ∧
      Continuous (condRGVariance β F) ∧
      (∀ V : GaugeConfig N M, 0 ≤ condRGVariance β F V) ∧
      ((∀ (Γ : Site4D (fun α => 2 * M α) → SUN N) (U : GaugeConfig N (fun α => 2 * M α)),
          F (gaugeTransform Γ U) = F U) →
        ∀ (γ_c : Site4D M → SUN N) (V : GaugeConfig N M),
          condRGExpectation β F (gaugeTransform γ_c V) = condRGExpectation β F V ∧
            condRGVariance β F (gaugeTransform γ_c V) = condRGVariance β F V) ∧
      (∀ (τ : ℕ) (V : GaugeConfig N M),
        condRGExpectation β
            (fun U => F (timeShiftConfig (((2 * τ : ℕ) : ZMod ((fun α => 2 * M α) 0))) U)) V =
          condRGExpectation β F (timeShiftConfig ((τ : ZMod (M 0))) V) ∧
        condRGVariance β
            (fun U => F (timeShiftConfig (((2 * τ : ℕ) : ZMod ((fun α => 2 * M α) 0))) U)) V =
          condRGVariance β F (timeShiftConfig ((τ : ZMod (M 0))) V))) ∧
    (∀ (O : GaugeConfig N M → ℝ) (V : GaugeConfig N M),
      condRGExpectation β (O ∘ pureDecimatedGaugeConfig) V = O V ∧
        condRGVariance β (O ∘ pureDecimatedGaugeConfig) V = 0) ∧
    (∀ {F : GaugeConfig N (fun α => 2 * M α) → ℝ}, Continuous F →
      (∀ U : GaugeConfig N (fun α => 2 * M α), F (blockAxialGaugeFix U) = F U) →
      let F_IR : GaugeConfig N (fun α => 2 * M α) → ℝ :=
        (condRGExpectation β F) ∘ pureDecimatedGaugeConfig
      let F_UV : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U => F U - F_IR U
      wilsonExpectation N (fun α => 2 * M α) β F =
        effectiveRGExpectation β (condRGExpectation β F) ∧
      wilsonExpectation N (fun α => 2 * M α) β F_UV = 0 ∧
      (∀ {O : GaugeConfig N M → ℝ}, Continuous O →
        wilsonExpectation N (fun α => 2 * M α) β
          (fun U => F_UV U * O (pureDecimatedGaugeConfig U)) = 0) ∧
      wilsonVariance N (fun α => 2 * M α) β F_UV =
        effectiveRGExpectation β (condRGVariance β F) ∧
      wilsonVariance N (fun α => 2 * M α) β F =
        wilsonVariance N (fun α => 2 * M α) β F_IR +
          effectiveRGExpectation β (condRGVariance β F) ∧
      (∀ τ : ℕ,
        sliceConnectedCorrelator N (fun α => 2 * M α) β F (2 * τ) =
          effectiveRGConnectedCorrelator β (condRGExpectation β F) τ +
            sliceConnectedCorrelator N (fun α => 2 * M α) β F_UV (2 * τ) ∧
        |sliceConnectedCorrelator N (fun α => 2 * M α) β F (2 * τ) -
            effectiveRGConnectedCorrelator β (condRGExpectation β F) τ| ≤
          effectiveRGExpectation β (condRGVariance β F))) := by
  refine ⟨?_, condRGExpectation_pullback_b43 β, ?_⟩
  · intro F hF
    have hsym := condRGExpectation_gauge_and_timeShift_b43 β F
    exact ⟨continuous_condRGExpectation_b43 β hF, continuous_condRGVariance_b43 β hF,
      condRGVariance_nonneg_b43 β F, hsym.1, hsym.2⟩
  · intro F hF hax
    rcases condRG_uvIr_orthogonality_and_totalVariance_b43 β hF hax with
      ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5, condRG_correlator_split_b43 β hF hax⟩

/-- Cumulative `β`-independent Haar/Gaussian UV peeling entropy offset accumulated across `k`
successive `2×` Balaban block-axial RG steps (`dyadicLattice k M → dyadicLattice 0 M = M`). -/
noncomputable def dyadicPeelEntropyOffset (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
      dyadicPeelEntropyOffset N k +
        (16 : ℝ) ^ k * rgEffectiveLowerOffset N +
        ((3 * ((N : ℝ) ^ 2 - 1)) / 2) * ((16 ^ k - 1 : ℕ) : ℝ) * Real.log 8

private theorem prod_dyadicLattice_b43 (k : ℕ) (M : Fin 4 → ℕ) :
    (∏ α : Fin 4, dyadicLattice k M α) = 16 ^ k * (∏ α : Fin 4, M α) := by
  simp only [Fin.prod_univ_four, dyadicLattice]
  have h16 : (16 : ℕ) ^ k = 2 ^ k * 2 ^ k * 2 ^ k * 2 ^ k := by
    calc 16 ^ k = (2 * 2 * 2 * 2) ^ k := by norm_num
      _ = 2 ^ k * 2 ^ k * 2 ^ k * 2 ^ k := by simp only [Nat.mul_pow]
  rw [h16]
  ring

private theorem dyadic_uv_dof_sum_b43 (k : ℕ) (M : Fin 4 → ℕ) :
    (∑ j ∈ Finset.range k, 45 * (∏ α : Fin 4, dyadicLattice j M α)) =
      3 * (16 ^ k - 1) * (∏ α : Fin 4, M α) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, prod_dyadicLattice_b43]
      have h1 : 1 ≤ 16 ^ k := Nat.one_le_pow k 16 (by decide)
      have h2 : 1 ≤ 16 ^ (k + 1) := Nat.one_le_pow (k + 1) 16 (by decide)
      zify [h1, h2]
      ring

private theorem partitionFunction_congr_lattice_b43 {N : ℕ}
    {L₁ L₂ : Fin 4 → ℕ} (h : L₁ = L₂)
    [inst₁ : ∀ α, NeZero (L₁ α)] [inst₂ : ∀ α, NeZero (L₂ α)] (β : ℝ) :
    @partitionFunction N L₁ inst₁ β = @partitionFunction N L₂ inst₂ β := by
  subst h
  rfl

private theorem partitionFunction_le_one_of_pos_b43 {N : ℕ} (hN1 : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {β : ℝ} (hβ : 0 < β) :
    partitionFunction N L β ≤ 1 := by
  unfold partitionFunction
  have hpt : ∀ U : GaugeConfig N L, boltzmannWeight β U ≤ 1 := by
    intro U
    unfold boltzmannWeight
    rw [Real.exp_le_one_iff]
    have hact_nn : 0 ≤ wilsonAction β U :=
      mul_nonneg (le_of_lt hβ)
        (Finset.sum_nonneg fun p _ => plaquetteDefect_nonneg hN1 U p)
    linarith
  have hint1 : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
    (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun _ : GaugeConfig N L => (1 : ℝ)) (configHaar N L) :=
    integrable_const 1
  calc (∫ U : GaugeConfig N L, boltzmannWeight β U ∂(configHaar N L))
      ≤ ∫ _U : GaugeConfig N L, (1 : ℝ) ∂(configHaar N L) :=
        integral_mono hint1 hint2 hpt
    _ = 1 := by simp [Measure.real]

private theorem log_partitionFunction_oneStep_rg_le_b43
    {N : ℕ} (hN : 2 ≤ N) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {β : ℝ} (hβ : 0 < β) :
    Real.log (partitionFunction N (fun α => 2 * M α) β) ≤
      -((45 * ((N : ℝ) ^ 2 - 1)) / 2) * ((∏ α : Fin 4, M α : ℕ) : ℝ) * Real.log β +
        rgEffectiveLowerOffset N * ((∏ α : Fin 4, M α : ℕ) : ℝ) +
        Real.log (partitionFunction N M (β / 8)) := by
  have hβ2_pos : 0 < β / 2 := by positivity
  let c_peel : ℝ :=
    (sunGaussPeelConst N * ((β / 2) ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2)))) ^
      (45 * (∏ α : Fin 4, M α))
  have hpeel_pos : 0 < sunGaussPeelConst N := by
    have hint_pos : 0 < ∫ Z : SUN N,
        Real.exp (-((1 : ℝ) / (2 * (N : ℝ))) * frobNormSq (Z.1 - 1)) ∂(sunHaar N) := by
      have hc : Continuous (fun Z : SUN N =>
          Real.exp (-((1 : ℝ) / (2 * (N : ℝ))) * frobNormSq (Z.1 - 1))) := by
        have hfrob : Continuous (fun Z : SUN N => frobNormSq (Z.1 - 1)) := by
          unfold frobNormSq
          refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
          have hm : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) := by
            change Continuous (fun A : Fin N → Fin N → ℂ => A i j)
            exact (continuous_apply j).comp (continuous_apply i)
          exact (((hm.comp continuous_subtype_val).sub continuous_const).norm).pow 2
        exact Real.continuous_exp.comp (continuous_const.mul hfrob)
      exact hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
        (HasCompactSupport.of_compactSpace _)
        (fun _ => le_of_lt (Real.exp_pos _))
        (ne_of_gt (Real.exp_pos (-((1 : ℝ) / (2 * (N : ℝ))) * frobNormSq ((1 : SUN N).1 - 1))))
    have hle := integral_exp_neg_frobNormSq_le_lieDim hN zero_lt_one
    rw [Real.one_rpow, mul_one] at hle
    exact lt_of_lt_of_le hint_pos hle
  have hrpow_pos : 0 < (β / 2) ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2)) :=
    Real.rpow_pos_of_pos hβ2_pos _
  have hc_peel_pos : 0 < c_peel := pow_pos (mul_pos hpeel_pos hrpow_pos) _
  have hpt : ∀ V : GaugeConfig N M,
      effectiveRGBoltzmannWeight β V ≤ c_peel * boltzmannWeight (β / 8) V := by
    intro V
    have h1 := (effectiveRGBoltzmannWeight_upper_and_action_lower_b43 hN hβ V).1
    have hexp_eq : Real.exp (-(1 / 8) * wilsonAction β V) = boltzmannWeight (β / 8) V := by
      unfold boltzmannWeight wilsonAction
      congr 1; ring
    rw [hexp_eq, mul_comm] at h1
    exact h1
  have hint_lhs : Integrable (effectiveRGBoltzmannWeight (N := N) (M := M) β) (configHaar N M) :=
    (continuous_effectiveRGBoltzmannWeight_b43 β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun V : GaugeConfig N M => c_peel * boltzmannWeight (β / 8) V)
      (configHaar N M) :=
    (continuous_const.mul (continuous_boltzmannWeight (β / 8))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hZ_le : partitionFunction N (fun α => 2 * M α) β ≤
      c_peel * partitionFunction N M (β / 8) := by
    rw [← integral_effectiveRGBoltzmannWeight_eq_partition_b43 β]
    calc (∫ V : GaugeConfig N M, effectiveRGBoltzmannWeight β V ∂(configHaar N M))
        ≤ ∫ V : GaugeConfig N M, c_peel * boltzmannWeight (β / 8) V ∂(configHaar N M) :=
          integral_mono hint_lhs hint_rhs hpt
      _ = c_peel * partitionFunction N M (β / 8) := integral_const_mul _ _
  have hlog := Real.log_le_log (partitionFunction_pos N (fun α => 2 * M α) β) hZ_le
  rw [Real.log_mul (ne_of_gt hc_peel_pos) (ne_of_gt (partitionFunction_pos N M (β / 8)))] at hlog
  dsimp only [c_peel] at hlog
  rw [Real.log_pow, Real.log_mul (ne_of_gt hpeel_pos) (ne_of_gt hrpow_pos),
    Real.log_rpow hβ2_pos, Real.log_div (ne_of_gt hβ) (by norm_num)] at hlog
  have hN2_cast : ((N ^ 2 - 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 1 := by
    have h1 : 1 ≤ N ^ 2 := by nlinarith
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
  rw [hN2_cast, Nat.cast_mul, Nat.cast_ofNat] at hlog
  unfold rgEffectiveLowerOffset
  linarith

private theorem dyadic_log_partitionFunction_upper_b43
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {β : ℝ} (hβ : 0 < β) :
    Real.log (partitionFunction N (dyadicLattice k M) β) ≤
      -((3 * ((N : ℝ) ^ 2 - 1)) / 2) * ((16 ^ k - 1 : ℕ) : ℝ) *
          ((∏ α : Fin 4, M α : ℕ) : ℝ) * Real.log β +
        dyadicPeelEntropyOffset N k * ((∏ α : Fin 4, M α : ℕ) : ℝ) := by
  induction k generalizing β with
  | zero =>
      simp only [Nat.pow_zero, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul,
        dyadicPeelEntropyOffset, add_zero]
      have hZ_le := partitionFunction_le_one_of_pos_b43 (by omega : 1 ≤ N)
        (L := dyadicLattice 0 M) hβ
      have hlog := Real.log_le_log (partitionFunction_pos N (dyadicLattice 0 M) β) hZ_le
      simpa only [Real.log_one] using hlog
  | succ k ih =>
      have hL_eq : dyadicLattice (k + 1) M = fun α => 2 * dyadicLattice k M α := by
        funext α; dsimp only [dyadicLattice]; ring
      rw [partitionFunction_congr_lattice_b43 hL_eq β]
      have h1step := log_partitionFunction_oneStep_rg_le_b43 (N := N) (M := dyadicLattice k M)
        hN hβ
      have hβ8_pos : 0 < β / 8 := by positivity
      have hih := ih hβ8_pos
      rw [Real.log_div (ne_of_gt hβ) (by norm_num)] at hih
      rw [prod_dyadicLattice_b43 k M, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1step
      have hpow1 : 1 ≤ 16 ^ k := Nat.one_le_pow k 16 (by decide)
      have hpow2 : 1 ≤ 16 ^ (k + 1) := Nat.one_le_pow (k + 1) 16 (by decide)
      have hc1 : ((16 ^ k - 1 : ℕ) : ℝ) = (16 : ℝ) ^ k - 1 := by
        rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have hc2 : ((16 ^ (k + 1) - 1 : ℕ) : ℝ) = 16 * (16 : ℝ) ^ k - 1 := by
        rw [Nat.cast_sub hpow2, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ]
        ring
      unfold dyadicPeelEntropyOffset
      rw [hc1] at hih ⊢
      rw [hc2]
      linarith

private def unshiftSpatial3D_b43 {L : Fin 4 → ℕ} (i : Fin 3) (b : Bool) :
    (ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) ≃ (ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) :=
  if b then
    match i with
    | ⟨0, _⟩ =>
      { toFun := fun y => (y.1 - 1, y.2.1, y.2.2)
        invFun := fun y => (y.1 + 1, y.2.1, y.2.2)
        left_inv := fun y => by ext <;> simp
        right_inv := fun y => by ext <;> simp }
    | ⟨1, _⟩ =>
      { toFun := fun y => (y.1, y.2.1 - 1, y.2.2)
        invFun := fun y => (y.1, y.2.1 + 1, y.2.2)
        left_inv := fun y => by ext <;> simp
        right_inv := fun y => by ext <;> simp }
    | ⟨2, _⟩ =>
      { toFun := fun y => (y.1, y.2.1, y.2.2 - 1)
        invFun := fun y => (y.1, y.2.1, y.2.2 + 1)
        left_inv := fun y => by ext <;> simp
        right_inv := fun y => by ext <;> simp }
  else Equiv.refl _

private theorem unshiftSiteIf_embedZeroSliceSite_b43 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (i : Fin 3) (b : Bool) (y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) :
    unshiftSiteIf (embedZeroSliceSite y) i.succ b =
      embedZeroSliceSite (unshiftSpatial3D_b43 i b y) := by
  fin_cases i <;> cases b <;> ext α <;> fin_cases α <;>
    simp [unshiftSiteIf, embedZeroSliceSite, unshiftSpatial3D_b43]

private theorem update_zero_embedZeroSliceSite_b43 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) :
    Function.update (embedZeroSliceSite y) 0 0 = embedZeroSliceSite y := by
  ext α; fin_cases α <;> simp [embedZeroSliceSite]

private theorem sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_b43
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (U : GaugeConfig N L) :
    sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)) U =
      (1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) *
        ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
          zeroSliceCubicScalarPlaquette (embedZeroSliceSite y) U := by
  unfold sliceZeroMomentumOctahedralClover
  apply congrArg ((1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) * ·)
  have hshift0 : ∀ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
      sliceOctahedralScalarPlaquette (0 : ZMod (L 0)) (embedZeroSliceSite y) U =
        zeroSliceOctahedralScalarPlaquette (embedZeroSliceSite y) U := by
    intro y
    unfold sliceOctahedralScalarPlaquette
    rw [timeShiftConfig_zero]
  simp_rw [hshift0]
  unfold zeroSliceOctahedralScalarPlaquette zeroSliceCubicScalarPlaquette
  rw [← Finset.sum_div, ← Finset.sum_div]
  have hsum_clover :
      (∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
        ∑ c : CloverIdx,
          (plaquetteHolonomy U (zeroSliceCloverPlaquette (embedZeroSliceSite y) c)).1.trace.re) =
      4 * ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
        ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
          (plaquetteHolonomy U
            (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite y) q)).1.trace.re := by
    rw [Finset.sum_comm]
    have hper_c : ∀ c : CloverIdx,
        (∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
          (plaquetteHolonomy U (zeroSliceCloverPlaquette (embedZeroSliceSite y) c)).1.trace.re) =
        ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
          (plaquetteHolonomy U
            (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite y) c.1)).1.trace.re := by
      intro ⟨q, b₁, b₂⟩
      let eqY : (ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) ≃
          (ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) :=
        (unshiftSpatial3D_b43 q.1.1 b₁).trans (unshiftSpatial3D_b43 q.1.2 b₂)
      refine Fintype.sum_equiv eqY _ _ fun y => ?_
      have hpl : zeroSliceCloverPlaquette (embedZeroSliceSite y) (q, b₁, b₂) =
          zeroSliceSpatialPlanePlaquette (embedZeroSliceSite (eqY y)) q := by
        unfold zeroSliceCloverPlaquette zeroSliceSpatialPlanePlaquette
        dsimp only [eqY, Equiv.trans_apply]
        rw [update_zero_embedZeroSliceSite_b43 y,
          unshiftSiteIf_embedZeroSliceSite_b43 q.1.1 b₁ y,
          unshiftSiteIf_embedZeroSliceSite_b43 q.1.2 b₂,
          update_zero_embedZeroSliceSite_b43]
      rw [hpl]
    simp_rw [hper_c]
    rw [Fintype.sum_prod_type]
    have hcard_b : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
    have hinner : ∀ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
        (∑ _b : Bool × Bool,
          ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
            (plaquetteHolonomy U
              (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite y) q)).1.trace.re) =
        4 * ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
          (plaquetteHolonomy U
            (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite y) q)).1.trace.re := by
      intro q
      rw [Finset.sum_const, hcard_b, nsmul_eq_mul, Nat.cast_ofNat]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hsum_clover]
  ring

private abbrev SpatialPlaneIdx_b43 (L : Fin 4 → ℕ) : Type :=
  (ZMod (L 1) × ZMod (L 2) × ZMod (L 3)) × { q : Fin 3 × Fin 3 // q.1 < q.2 }

private def zmSpatialPlaq_b43 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (yq : SpatialPlaneIdx_b43 L) : Plaquette4D L :=
  zeroSliceSpatialPlanePlaquette (embedZeroSliceSite yq.1) yq.2

private theorem card_spatialPlaneIdx_b43 (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card (SpatialPlaneIdx_b43 L) = 3 * (L 1 * L 2 * L 3) := by
  have hq : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, hq,
    ZMod.card, ZMod.card, ZMod.card]
  ring

private theorem sliceZeroMomentumOctahedralClover_isZero_gauge_cont_b43
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] :
    IsZeroSliceSpatialObservable (sliceZeroMomentumOctahedralClover (N := N) (0 : ZMod (L 0))) ∧
      (∀ (g : Site4D L → SUN N) (U : GaugeConfig N L),
        sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)) (gaugeTransform g U) =
          sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)) U) ∧
      Continuous (sliceZeroMomentumOctahedralClover (N := N) (0 : ZMod (L 0))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U₁ U₂ heq
    rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_b43 U₁,
      sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_b43 U₂]
    apply congrArg ((1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) * ·)
    refine Finset.sum_congr rfl fun y _ => ?_
    exact isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette (embedZeroSliceSite y)
      U₁ U₂ heq
  · intro g U
    rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_b43,
      sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_b43]
    apply congrArg ((1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) * ·)
    refine Finset.sum_congr rfl fun y _ => ?_
    exact zeroSliceCubicScalarPlaquette_gaugeTransform (embedZeroSliceSite y) g U
  · have hfn : sliceZeroMomentumOctahedralClover (N := N) (0 : ZMod (L 0)) =
        fun U => (1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) *
          ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
            zeroSliceCubicScalarPlaquette (embedZeroSliceSite y) U :=
      funext sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_b43
    rw [hfn]
    exact continuous_const.mul (continuous_finsetSum _ fun y _ =>
      continuous_zeroSliceCubicScalarPlaquette (embedZeroSliceSite y))

private theorem sliceConnectedCorrelator_const_mul_b43
    {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    (c : ℝ) (O : GaugeConfig N L → ℝ) (τ : ℕ) :
    sliceConnectedCorrelator N L β (fun U => c * O U) τ =
      c ^ 2 * sliceConnectedCorrelator N L β O τ := by
  have hexp_c : ∀ (a : ℝ) (f : GaugeConfig N L → ℝ),
      wilsonExpectation N L β (fun U => a * f U) = a * wilsonExpectation N L β f := by
    intro a f
    unfold wilsonExpectation
    have hpt : (fun U : GaugeConfig N L => (a * f U) * boltzmannWeight β U) =
        fun U => a * (f U * boltzmannWeight β U) := by
      funext U; ring
    rw [hpt, integral_const_mul, mul_div_assoc]
  unfold sliceConnectedCorrelator
  rw [hexp_c c O]
  let μO := wilsonExpectation N L β O
  have hpt2 : (fun U : GaugeConfig N L =>
      (c * O U - c * μO) * (c * O (timeShiftConfig ((τ : ZMod (L 0))) U) - c * μO)) =
      fun U => c ^ 2 * ((O U - μO) * (O (timeShiftConfig ((τ : ZMod (L 0))) U) - μO)) := by
    funext U; ring
  change wilsonExpectation N L β
      (fun U => (c * O U - c * μO) * (c * O (timeShiftConfig ((τ : ZMod (L 0))) U) - c * μO)) =
    c ^ 2 * wilsonExpectation N L β
      (fun U => (O U - μO) * (O (timeShiftConfig ((τ : ZMod (L 0))) U) - μO))
  rw [hpt2]
  exact hexp_c (c ^ 2) _

private theorem allCoupling_zeroMomentum_octahedralClover_pos_b43
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {M₀ : ℕ} (heven : L 0 = 2 * M₀) (hM2 : 2 ≤ M₀)
    (hLs : ∀ i : Fin 3, 2 ≤ L i.succ) {β : ℝ} (hβ : 0 < β) :
    let C_zm := sliceConnectedCorrelator N L β
      (sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)))
    (∀ τ : ℕ, 0 < C_zm τ) ∧
    (∀ {τ : ℕ}, τ ≤ L 0 → C_zm (L 0 - τ) = C_zm τ) ∧
    1 ≤ C_zm (M₀ + 1) / C_zm M₀ ∧
    (∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ < M₀ →
      0 < C_zm 1 / C_zm 0 ∧
      C_zm 1 / C_zm 0 ≤ C_zm (τ₁ + 1) / C_zm τ₁ ∧
      C_zm (τ₁ + 1) / C_zm τ₁ ≤ C_zm (τ₂ + 1) / C_zm τ₂ ∧
      C_zm (τ₂ + 1) / C_zm τ₂ ≤ 1) ∧
    (∀ {t₀ m : ℕ}, t₀ < m → m < M₀ →
      C_zm m / C_zm t₀ ≤ (C_zm (m + 1) / C_zm m) ^ (m - t₀) ∧
      Real.exp (-(Real.log (C_zm t₀ / C_zm m)) / ((m - t₀ : ℕ) : ℝ)) ≤
        C_zm (m + 1) / C_zm m ∧
      ∀ {s : ℕ}, m + s ≤ M₀ → (C_zm (m + 1) / C_zm m) ^ s ≤ C_zm (m + s) / C_zm m) := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : ∀ μ : Fin 4, 2 ≤ L μ :=
    fun μ => Fin.cases (by omega : 2 ≤ L 0) hLs μ
  let V3_nat : ℕ := L 1 * L 2 * L 3
  have hV3_pos : (0 : ℝ) < (V3_nat : ℝ) := by
    dsimp only [V3_nat]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (NeZero.pos _) (NeZero.pos _)) (NeZero.pos _))
  have hsqrt_pos : 0 < Real.sqrt (V3_nat : ℝ) := Real.sqrt_pos.mpr hV3_pos
  have : Nonempty (SpatialPlaneIdx_b43 L) := ⟨(0, ⟨(0, 1), by decide⟩)⟩
  let O_avg : GaugeConfig N L → ℝ := fun U =>
    (∑ yq : SpatialPlaneIdx_b43 L, (plaquetteHolonomy U (zmSpatialPlaq_b43 yq)).1.trace.re) /
      ((Fintype.card (SpatialPlaneIdx_b43 L) : ℝ) * (N : ℝ))
  have hO_zm_eq : sliceZeroMomentumOctahedralClover (N := N) (0 : ZMod (L 0)) =
      fun U => Real.sqrt (V3_nat : ℝ) * O_avg U := by
    funext U
    rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_b43 U]
    unfold zeroSliceCubicScalarPlaquette
    dsimp only [O_avg, zmSpatialPlaq_b43]
    have hcard_cast : (Fintype.card (SpatialPlaneIdx_b43 L) : ℝ) = 3 * (V3_nat : ℝ) := by
      rw [card_spatialPlaneIdx_b43 L, Nat.cast_mul, Nat.cast_ofNat]
    rw [hcard_cast, ← Finset.sum_div,
      Fintype.sum_prod_type
        (α₁ := ZMod (L 1) × ZMod (L 2) × ZMod (L 3))
        (α₂ := { q : Fin 3 × Fin 3 // q.1 < q.2 })]
    dsimp only
    have hV3_def : ((L 1 * L 2 * L 3 : ℕ) : ℝ) = (V3_nat : ℝ) := rfl
    rw [hV3_def]
    have hsq : Real.sqrt (V3_nat : ℝ) ^ 2 = (V3_nat : ℝ) := Real.sq_sqrt (le_of_lt hV3_pos)
    field_simp [ne_of_gt hsqrt_pos, ne_of_gt hV3_pos, ne_of_gt hNr_pos]
    rw [hsq]; ring
  have hO_avg_cont : Continuous O_avg :=
    (continuous_finsetSum _ fun yq _ =>
      Complex.continuous_re.comp
        (((continuous_plaquetteHolonomy (zmSpatialPlaq_b43 yq)).subtype_val).matrix_trace)
      ).div_const _
  have hO_avg_nonconst : ∃ U₁ U₂ : GaugeConfig N L, O_avg U₁ ≠ O_avg U₂ := by
    let U₁ : GaugeConfig N L := fun _ => 1
    have hcard_pos : (0 : ℝ) < (Fintype.card (SpatialPlaneIdx_b43 L) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hU₁ : O_avg U₁ = 1 := by
      dsimp only [O_avg]
      have h1 : ∀ yq : SpatialPlaneIdx_b43 L,
          (plaquetteHolonomy U₁ (zmSpatialPlaq_b43 yq)).1.trace.re = (N : ℝ) := by
        intro yq
        have hp1 : plaquetteHolonomy U₁ (zmSpatialPlaq_b43 yq) = 1 := by
          unfold plaquetteHolonomy; simp [U₁]
        rw [hp1]
        change ((1 : Matrix (Fin N) (Fin N) ℂ).trace).re = (N : ℝ)
        simp [Matrix.trace_one]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact div_self (ne_of_gt (mul_pos hcard_pos hNr_pos))
    rcases zeroSliceSpatialPlaquette_nonconstant (N := N) hN hL (embedZeroSliceSite 0) with
      ⟨Ua, Ub, hne⟩
    have hex_ne1 : ∃ U₂ : GaugeConfig N L,
        zeroSliceSpatialPlaquette (embedZeroSliceSite 0) U₂ ≠ 1 := by
      by_cases ha : zeroSliceSpatialPlaquette (embedZeroSliceSite 0) Ua = 1
      · refine ⟨Ub, fun hb => hne (ha.trans hb.symm)⟩
      · exact ⟨Ua, ha⟩
    rcases hex_ne1 with ⟨U₂, hU₂_ne⟩
    refine ⟨U₁, U₂, ?_⟩
    rw [hU₁]
    intro heq
    have hle_all : ∀ yq : SpatialPlaneIdx_b43 L,
        (plaquetteHolonomy U₂ (zmSpatialPlaq_b43 yq)).1.trace.re ≤ (N : ℝ) := by
      intro yq
      have hd := plaquetteDefect_nonneg hN1 U₂ (zmSpatialPlaq_b43 yq)
      have hdiv : (plaquetteHolonomy U₂ (zmSpatialPlaq_b43 yq)).1.trace.re / (N : ℝ) ≤ 1 := by
        linarith
      exact (div_le_one hNr_pos).mp hdiv
    let yq₀ : SpatialPlaneIdx_b43 L := (0, ⟨(0, 1), by decide⟩)
    have hp₀ : zmSpatialPlaq_b43 yq₀ = zeroSlicePlaquette12 (embedZeroSliceSite 0) := rfl
    have hlt₀ : (plaquetteHolonomy U₂ (zmSpatialPlaq_b43 yq₀)).1.trace.re < (N : ℝ) := by
      have hle₀ := hle_all yq₀
      refine lt_of_le_of_ne hle₀ fun htr => hU₂_ne ?_
      unfold zeroSliceSpatialPlaquette
      rw [← hp₀, htr, div_self (ne_of_gt hNr_pos)]
    have hsum_lt :
        (∑ yq : SpatialPlaneIdx_b43 L,
          (plaquetteHolonomy U₂ (zmSpatialPlaq_b43 yq)).1.trace.re) <
        ∑ _yq : SpatialPlaneIdx_b43 L, (N : ℝ) :=
      Finset.sum_lt_sum (fun yq _ => hle_all yq) ⟨yq₀, Finset.mem_univ yq₀, hlt₀⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
    have havg_lt : O_avg U₂ < 1 :=
      (div_lt_one (mul_pos hcard_pos hNr_pos)).mpr hsum_lt
    linarith
  have hC0_avg_pos : 0 < sliceConnectedCorrelator N L β O_avg 0 :=
    sliceConnectedCorrelator_zero_pos_of_nonconstant β hO_avg_cont hO_avg_nonconst
  have hp0 : ∀ r : SpatialPlaneIdx_b43 L, (zmSpatialPlaq_b43 r).1.1 0 = 0 := by
    intro r; simp [zmSpatialPlaq_b43, zeroSliceSpatialPlanePlaquette]
  have hpμ : ∀ r : SpatialPlaneIdx_b43 L, (zmSpatialPlaq_b43 r).1.2.1 ≠ 0 := by
    intro r; exact Fin.succ_ne_zero _
  have hsq_le_one := plaquetteAvg_correlator_zero_sq_le_one (N := N) hN1 heven hM2 hβ
    zmSpatialPlaq_b43 hp0 hpμ
  dsimp only at hsq_le_one
  have hK_pos : 0 < Real.exp (12 * (Fintype.card (SpatialPlaneIdx_b43 L) : ℝ) * β) *
      (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) := by positivity
  have hC1_avg_pos : 0 < sliceConnectedCorrelator N L β O_avg 1 := by
    have hmul_pos : 0 < Real.exp (12 * (Fintype.card (SpatialPlaneIdx_b43 L) : ℝ) * β) *
        (2 + 768 * (N : ℝ) ^ 6 / β ^ 4) * sliceConnectedCorrelator N L β O_avg 1 :=
      lt_of_lt_of_le (sq_pos_of_pos hC0_avg_pos) hsq_le_one
    exact pos_of_mul_pos_right hmul_pos (le_of_lt hK_pos)
  let C_zm := sliceConnectedCorrelator N L β (sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)))
  have hC_zm_scale : ∀ τ : ℕ, C_zm τ = (V3_nat : ℝ) * sliceConnectedCorrelator N L β O_avg τ := by
    intro τ
    dsimp only [C_zm]
    rw [hO_zm_eq, sliceConnectedCorrelator_const_mul_b43,
      Real.sq_sqrt (le_of_lt hV3_pos)]
  have hC0_pos : 0 < C_zm 0 := by rw [hC_zm_scale 0]; exact mul_pos hV3_pos hC0_avg_pos
  have hC1_pos : 0 < C_zm 1 := by rw [hC_zm_scale 1]; exact mul_pos hV3_pos hC1_avg_pos
  rcases sliceZeroMomentumOctahedralClover_isZero_gauge_cont_b43 (N := N) (L := L) with
    ⟨hO_zero, hO_gauge, hO_cont⟩
  have hgen := temporalCorrelator_periodicTurnaround_secantRoot_and_weakCoupling_stepRatio_bounds.1
    (N := N) (L := L) heven hM2 (le_of_lt hβ) hO_zero hO_gauge hO_cont
  dsimp only at hgen
  have hpos_le_M : ∀ {t : ℕ}, t ≤ M₀ → 0 < C_zm t := by
    intro t ht
    have hpow := sliceConnectedCorrelator_ge_pow_unit_ratio heven hM2 (le_of_lt hβ)
      hO_zero hO_gauge hO_cont ht
    exact lt_of_lt_of_le (mul_pos hC0_pos (pow_pos (div_pos hC1_pos hC0_pos) t)) hpow
  have hpos_le_L0 : ∀ {t : ℕ}, t ≤ L 0 → 0 < C_zm t := by
    intro t ht
    by_cases htM : t ≤ M₀
    · exact hpos_le_M htM
    · have hsub_le : L 0 - t ≤ M₀ := by omega
      have hsym : C_zm (L 0 - (L 0 - t)) = C_zm (L 0 - t) :=
        hgen.2.1 (by omega : L 0 - t ≤ L 0)
      have hsub_sub : L 0 - (L 0 - t) = t := by omega
      rw [hsub_sub] at hsym
      rw [hsym]
      exact hpos_le_M hsub_le
  have hpos_all : ∀ τ : ℕ, 0 < C_zm τ := by
    intro τ
    have hmod_eq : C_zm τ = C_zm (τ % L 0) := by
      dsimp only [C_zm]
      unfold sliceConnectedCorrelator
      rw [ZMod.natCast_mod τ (L 0)]
    rw [hmod_eq]
    exact hpos_le_L0 (le_of_lt (Nat.mod_lt τ (NeZero.pos (L 0))))
  refine ⟨hpos_all, fun {τ} hτ => hgen.2.1 hτ, hgen.2.2.1 (hpos_all M₀), ?_, ?_⟩
  · intro τ₁ τ₂ h12 h2M
    rcases hgen.2.2.2.1 h12 h2M (hpos_all (τ₂ + 1)) with
      ⟨_, _, _, _, _, hr1, hr2, hr3⟩
    exact ⟨div_pos hC1_pos hC0_pos, hr1, hr2, hr3⟩
  · intro t₀ m htm hmM
    rcases hgen.2.2.2.2 htm hmM (hpos_all m) with ⟨_, _, hs1, hs2, hs3⟩
    exact ⟨hs1, hs2, hs3⟩

private abbrev ZMAnchorIdx_b43 (M L : Fin 4 → ℕ) : Type :=
  Fin (M 1) × ZMod (L 2) × Fin (M 3)

private def zmAnchorLink_b43 {M L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (a : ZMAnchorIdx_b43 M L) : Link4D L :=
  (embedZeroSliceSite (((2 * a.1.1 : ℕ) : ZMod (L 1)), a.2.1,
    ((2 * a.2.2.1 : ℕ) : ZMod (L 3))), (2 : Fin 4))

private theorem zmAnchorLink_plaquetteDisjoint_b43
    {M L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ)
    {a b : ZMAnchorIdx_b43 M L} (hab : a ≠ b) :
    zmAnchorLink_b43 a ≠ zmAnchorLink_b43 b ∧
      sharedIncidentPlaquettes (zmAnchorLink_b43 a) (zmAnchorLink_b43 b) = ∅ := by
  have heven_inj : ∀ {m l : ℕ} [NeZero l] (hl : l = 2 * m)
      {i j : ℕ} (hi : i < m) (hj : j < m),
      ((2 * i : ℕ) : ZMod l) = ((2 * j : ℕ) : ZMod l) → i = j := by
    intro m l _ hl i j hi hj heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have heven_ne_add_one : ∀ {m l : ℕ} [NeZero l] (hl : l = 2 * m)
      {i j : ℕ} (hi : i < m) (hj : j < m),
      ((2 * i : ℕ) : ZMod l) ≠ ((2 * j : ℕ) : ZMod l) + 1 := by
    intro m l _ hl i j hi hj heq
    have hrw : (((2 * j : ℕ) : ZMod l) + 1) = ((2 * j + 1 : ℕ) : ZMod l) := by
      push_cast; rfl
    rw [hrw] at heq
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    omega
  have hcoord : ∀ {p : Plaquette4D L} {c : ZMAnchorIdx_b43 M L},
      zmAnchorLink_b43 c ∈ boundaryFinset p →
      c.2.1 = p.1.1 2 ∧
        ((p.1.2.1 = 2 ∧ p.1.2.2 = 3 ∧
            ((2 * c.1.1 : ℕ) : ZMod (L 1)) = p.1.1 1 ∧
            (((2 * c.2.2.1 : ℕ) : ZMod (L 3)) = p.1.1 3 ∨
              ((2 * c.2.2.1 : ℕ) : ZMod (L 3)) = p.1.1 3 + 1)) ∨
         (p.1.2.1 = 0 ∧ p.1.2.2 = 2 ∧
            ((2 * c.1.1 : ℕ) : ZMod (L 1)) = p.1.1 1 ∧
            ((2 * c.2.2.1 : ℕ) : ZMod (L 3)) = p.1.1 3) ∨
         (p.1.2.1 = 1 ∧ p.1.2.2 = 2 ∧
            ((2 * c.2.2.1 : ℕ) : ZMod (L 3)) = p.1.1 3 ∧
            (((2 * c.1.1 : ℕ) : ZMod (L 1)) = p.1.1 1 ∨
              ((2 * c.1.1 : ℕ) : ZMod (L 1)) = p.1.1 1 + 1))) := by
    intro ⟨⟨x, μ, ν⟩, hlt⟩ c hmem
    have hlt_val : μ.val < ν.val := hlt
    rcases Finset.mem_image.mp hmem with ⟨idx, _, hidx⟩
    have hdir := congrArg Prod.snd hidx
    have hsite := congrArg Prod.fst hidx
    fin_cases idx
    · dsimp only [plaquetteBoundaryLinks, zmAnchorLink_b43] at hdir hsite
      subst hdir
      have hν3 : ν = 3 := Fin.ext (by have := ν.isLt; change 2 < ν.val at hlt_val; omega)
      subst hν3
      have h1 := congrFun hsite 1; have h2 := congrFun hsite 2; have h3 := congrFun hsite 3
      simp only [embedZeroSliceSite] at h1 h2 h3
      exact ⟨h2.symm, Or.inl ⟨rfl, rfl, h1.symm, Or.inl h3.symm⟩⟩
    · dsimp only [plaquetteBoundaryLinks, zmAnchorLink_b43] at hdir hsite
      subst hdir
      have h1 := congrFun hsite 1; have h2 := congrFun hsite 2; have h3 := congrFun hsite 3
      change μ.val < 2 at hlt_val
      have hμ01 : μ = 0 ∨ μ = 1 := by
        by_cases h0 : μ.val = 0
        · left; exact Fin.ext h0
        · right; exact Fin.ext (by omega)
      rcases hμ01 with rfl | rfl
      · simp only [shiftSite, embedZeroSliceSite, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
          Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0)] at h1 h2 h3
        exact ⟨h2.symm, Or.inr (Or.inl ⟨rfl, rfl, h1.symm, h3.symm⟩)⟩
      · simp only [shiftSite, embedZeroSliceSite, Function.update_self,
          Function.update_of_ne (by decide : (2 : Fin 4) ≠ 1),
          Function.update_of_ne (by decide : (3 : Fin 4) ≠ 1)] at h1 h2 h3
        exact ⟨h2.symm, Or.inr (Or.inr ⟨rfl, rfl, h3.symm, Or.inr h1.symm⟩)⟩
    · dsimp only [plaquetteBoundaryLinks, zmAnchorLink_b43] at hdir hsite
      subst hdir
      have hν3 : ν = 3 := Fin.ext (by have := ν.isLt; change 2 < ν.val at hlt_val; omega)
      subst hν3
      have h1 := congrFun hsite 1; have h2 := congrFun hsite 2; have h3 := congrFun hsite 3
      simp only [shiftSite, embedZeroSliceSite, Function.update_self,
        Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)] at h1 h2 h3
      exact ⟨h2.symm, Or.inl ⟨rfl, rfl, h1.symm, Or.inr h3.symm⟩⟩
    · dsimp only [plaquetteBoundaryLinks, zmAnchorLink_b43] at hdir hsite
      subst hdir
      have h1 := congrFun hsite 1; have h2 := congrFun hsite 2; have h3 := congrFun hsite 3
      change μ.val < 2 at hlt_val
      have hμ01 : μ = 0 ∨ μ = 1 := by
        by_cases h0 : μ.val = 0
        · left; exact Fin.ext h0
        · right; exact Fin.ext (by omega)
      rcases hμ01 with rfl | rfl
      · simp only [embedZeroSliceSite] at h1 h2 h3
        exact ⟨h2.symm, Or.inr (Or.inl ⟨rfl, rfl, h1.symm, h3.symm⟩)⟩
      · simp only [embedZeroSliceSite] at h1 h2 h3
        exact ⟨h2.symm, Or.inr (Or.inr ⟨rfl, rfl, h3.symm, Or.inl h1.symm⟩)⟩
  refine ⟨?_, ?_⟩
  · intro heq
    apply hab
    have hs := congrArg Prod.fst heq
    have h1 := congrFun hs 1; have h2 := congrFun hs 2; have h3 := congrFun hs 3
    simp only [zmAnchorLink_b43, embedZeroSliceSite] at h1 h2 h3
    ext
    · exact heven_inj (heven 1) a.1.isLt b.1.isLt h1
    · exact h2
    · exact heven_inj (heven 3) a.2.2.isLt b.2.2.isLt h3
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    unfold sharedIncidentPlaquettes incidentPlaquettes at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hcoord hp.1 with ⟨ha2, ha_cases⟩
    rcases hcoord hp.2 with ⟨hb2, hb_cases⟩
    apply hab
    have h2_eq : a.2.1 = b.2.1 := ha2.trans hb2.symm
    rcases ha_cases with ⟨hp1, hp2, ha1, ha3⟩ | ⟨hp1, hp2, ha1, ha3⟩ | ⟨hp1, hp2, ha3, ha1⟩
    · rcases hb_cases with ⟨_, _, hb1, hb3⟩ | ⟨hq1, _, _, _⟩ | ⟨hq1, _, _, _⟩
      · have h1_eq : a.1 = b.1 := Fin.ext (heven_inj (heven 1) a.1.isLt b.1.isLt (ha1.trans hb1.symm))
        have h3_eq : a.2.2 = b.2.2 := by
          rcases ha3 with ha3 | ha3 <;> rcases hb3 with hb3 | hb3
          · exact Fin.ext (heven_inj (heven 3) a.2.2.isLt b.2.2.isLt (ha3.trans hb3.symm))
          · exact False.elim (heven_ne_add_one (heven 3) b.2.2.isLt a.2.2.isLt (hb3.trans (by rw [ha3])))
          · exact False.elim (heven_ne_add_one (heven 3) a.2.2.isLt b.2.2.isLt (ha3.trans (by rw [hb3])))
          · exact Fin.ext (heven_inj (heven 3) a.2.2.isLt b.2.2.isLt (ha3.trans hb3.symm))
        ext <;> [exact congrArg Fin.val h1_eq; exact h2_eq; exact congrArg Fin.val h3_eq]
      · exact False.elim (by rw [hp1] at hq1; exact absurd hq1 (by decide))
      · exact False.elim (by rw [hp1] at hq1; exact absurd hq1 (by decide))
    · rcases hb_cases with ⟨hq1, _, _, _⟩ | ⟨_, _, hb1, hb3⟩ | ⟨hq1, _, _, _⟩
      · exact False.elim (by rw [hp1] at hq1; exact absurd hq1 (by decide))
      · have h1_eq := heven_inj (heven 1) a.1.isLt b.1.isLt (ha1.trans hb1.symm)
        have h3_eq := heven_inj (heven 3) a.2.2.isLt b.2.2.isLt (ha3.trans hb3.symm)
        ext <;> [exact h1_eq; exact h2_eq; exact h3_eq]
      · exact False.elim (by rw [hp1] at hq1; exact absurd hq1 (by decide))
    · rcases hb_cases with ⟨hq1, _, _, _⟩ | ⟨hq1, _, _, _⟩ | ⟨_, _, hb3, hb1⟩
      · exact False.elim (by rw [hp1] at hq1; exact absurd hq1 (by decide))
      · exact False.elim (by rw [hp1] at hq1; exact absurd hq1 (by decide))
      · have h3_eq : a.2.2 = b.2.2 :=
          Fin.ext (heven_inj (heven 3) a.2.2.isLt b.2.2.isLt (ha3.trans hb3.symm))
        have h1_eq : a.1 = b.1 := by
          rcases ha1 with ha1 | ha1 <;> rcases hb1 with hb1 | hb1
          · exact Fin.ext (heven_inj (heven 1) a.1.isLt b.1.isLt (ha1.trans hb1.symm))
          · exact False.elim (heven_ne_add_one (heven 1) b.1.isLt a.1.isLt (hb1.trans (by rw [ha1])))
          · exact False.elim (heven_ne_add_one (heven 1) a.1.isLt b.1.isLt (ha1.trans (by rw [hb1])))
          · exact Fin.ext (heven_inj (heven 1) a.1.isLt b.1.isLt (ha1.trans hb1.symm))
        ext <;> [exact congrArg Fin.val h1_eq; exact h2_eq; exact congrArg Fin.val h3_eq]

private theorem constructive_zeroMomentum_octahedralClover_drop_b43
    {N : ℕ} (hN : 2 ≤ N) {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ}
    (heven : ∀ μ : Fin 4, L μ = 2 * M μ) (hM2 : ∀ μ : Fin 4, 2 ≤ M μ)
    {β : ℝ} (hβ : constructiveWeakCouplingThreshold N ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) :
    let O_zm := sliceZeroMomentumOctahedralClover (N := N) (0 : ZMod (L 0))
    let C_zm := sliceConnectedCorrelator N L β O_zm
    let Δ₀ := wilsonExpectation N L β (fun U => (O_zm U - foldedTransfer (M 0) 0 β O_zm U) ^ 2)
    ((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2) ≤ Δ₀ ∧
      Δ₀ ≤ C_zm 0 ∧
      ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ L 0 - 1 →
        ((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2) ≤ C_zm 0 - C_zm 1 ∧
        C_zm 0 - C_zm 1 ≤ C_zm 0 - C_zm τ ∧
        ∀ {χ_max : ℝ}, 0 < χ_max → C_zm 0 ≤ χ_max →
          C_zm τ ≤
            (1 - ((N : ℝ) ^ 2 - 1) / (5184 * χ_max * (N : ℝ) ^ 2 * β ^ 2)) * C_zm 0 := by
  have hβ2 : 2 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_rate : 2 * stage1CancelRate N ≤ β := le_trans (le_max_right _ _) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hL2 : ∀ μ : Fin 4, 2 ≤ L μ := fun μ => by
    have := heven μ; have := hM2 μ; omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  let V3_nat : ℕ := L 1 * L 2 * L 3
  have hV3_pos : (0 : ℝ) < (V3_nat : ℝ) := by
    dsimp only [V3_nat]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (NeZero.pos _) (NeZero.pos _)) (NeZero.pos _))
  have hsqrt_pos : 0 < Real.sqrt (V3_nat : ℝ) := Real.sqrt_pos.mpr hV3_pos
  let w₀ : ℝ := 1 / (3 * Real.sqrt (V3_nat : ℝ))
  have hw₀_pos : 0 < w₀ := by dsimp only [w₀]; positivity
  let eqA : ZMAnchorIdx_b43 M L ≃ Fin (Fintype.card (ZMAnchorIdx_b43 M L)) :=
    Fintype.equivFin (ZMAnchorIdx_b43 M L)
  let r : ℕ := Fintype.card (ZMAnchorIdx_b43 M L)
  have hr_card : r = M 1 * L 2 * M 3 := by
    dsimp only [r, ZMAnchorIdx_b43]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin]
    ring
  have hV3_eq : V3_nat = 4 * r := by
    dsimp only [V3_nat]
    rw [hr_card, heven 1, heven 3]
    ring
  let links : Fin r → Link4D L := fun i => zmAnchorLink_b43 (eqA.symm i)
  have hlinks_disj : ∀ i j : Fin r, i ≠ j →
      links i ≠ links j ∧ sharedIncidentPlaquettes (links i) (links j) = ∅ := by
    intro i j hij
    exact zmAnchorLink_plaquetteDisjoint_b43 heven (fun h => hij (eqA.symm.injective h))
  let S : Fin r → Finset (SpatialPlaneIdx_b43 L) := fun i =>
    Finset.univ.filter (fun yq => links i ∈ boundaryFinset (zmSpatialPlaq_b43 yq))
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r))) S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro yq hi hj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hmem : zmSpatialPlaq_b43 yq ∈ sharedIncidentPlaquettes (links i) (links j) := by
      unfold sharedIncidentPlaquettes incidentPlaquettes
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hi, hj⟩
    rw [(hlinks_disj i j hij).2] at hmem
    exact Finset.notMem_empty _ hmem
  let fs : Fin r → GaugeConfig N L → ℝ := fun i U =>
    ∑ yq ∈ S i, w₀ * (((plaquetteHolonomy U (zmSpatialPlaq_b43 yq)).1.trace.re) / (N : ℝ))
  let S_rest : Finset (SpatialPlaneIdx_b43 L) := Finset.univ \ (Finset.univ.biUnion S)
  let f₀ : GaugeConfig N L → ℝ := fun U =>
    ∑ yq ∈ S_rest, w₀ * (((plaquetteHolonomy U (zmSpatialPlaq_b43 yq)).1.trace.re) / (N : ℝ))
  let O_zm := sliceZeroMomentumOctahedralClover (N := N) (0 : ZMod (L 0))
  have hO_decomp : (fun U : GaugeConfig N L => (∑ i : Fin r, fs i U) + f₀ U) = O_zm := by
    funext U
    dsimp only [fs, f₀, S_rest, O_zm]
    rw [← Finset.sum_biUnion hS_disj, add_comm,
      Finset.sum_sdiff (Finset.subset_univ (Finset.univ.biUnion S)),
      sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_b43 U]
    unfold zeroSliceCubicScalarPlaquette
    dsimp only [w₀, zmSpatialPlaq_b43, V3_nat]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_div]
    field_simp [ne_of_gt hNr_pos, ne_of_gt hsqrt_pos]
  have hfs_cont : ∀ i : Fin r, Continuous (fs i) := fun i =>
    continuous_finsetSum _ fun yq _ =>
      continuous_const.mul
        ((Complex.continuous_re.comp
          (((continuous_plaquetteHolonomy (zmSpatialPlaq_b43 yq)).subtype_val).matrix_trace)
          ).div_const _)
  have hf₀_cont : Continuous f₀ :=
    continuous_finsetSum _ fun yq _ =>
      continuous_const.mul
        ((Complex.continuous_re.comp
          (((continuous_plaquetteHolonomy (zmSpatialPlaq_b43 yq)).subtype_val).matrix_trace)
          ).div_const _)
  have hfs_indep : ∀ i j : Fin r, i ≠ j →
      ∀ (U : GaugeConfig N L) (V : SUN N), fs i (Function.update U (links j) V) = fs i U := by
    intro i j hij U V
    dsimp only [fs]
    refine Finset.sum_congr rfl fun yq hyq => ?_
    have hnot : links j ∉ boundaryFinset (zmSpatialPlaq_b43 yq) := by
      intro hj_mem
      have hdis := hS_disj (Finset.mem_univ i) (Finset.mem_univ j) hij
      exact Finset.disjoint_left.mp hdis hyq
        (Finset.mem_filter.mpr ⟨Finset.mem_univ yq, hj_mem⟩)
    rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset hnot]
  have hf₀_indep : ∀ i : Fin r,
      ∀ (U : GaugeConfig N L) (V : SUN N), f₀ (Function.update U (links i) V) = f₀ U := by
    intro i U V
    dsimp only [f₀]
    refine Finset.sum_congr rfl fun yq hyq => ?_
    have hnot : links i ∉ boundaryFinset (zmSpatialPlaq_b43 yq) := by
      intro hi_mem
      have hmem_bi : yq ∈ Finset.univ.biUnion S :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ yq, hi_mem⟩⟩
      exact (Finset.mem_sdiff.mp hyq).2 hmem_bi
    rw [plaquetteHolonomy_update_of_not_mem_boundaryFinset hnot]
  have hfluct_sum := pastLinkGibbsFluctSum_eq_sum_of_plaquetteDisjoint
    links fs f₀ β hfs_cont hf₀_cont hlinks_disj hfs_indep hf₀_indep
  rw [hO_decomp] at hfluct_sum
  have hμ_ge_half : ∀ yq : SpatialPlaneIdx_b43 L,
      (1 / 2 : ℝ) ≤ wilsonExpectation N L β
        (fun U => (plaquetteHolonomy U (zmSpatialPlaq_b43 yq)).1.trace.re / (N : ℝ)) := by
    intro yq
    have hdef := individual_plaquetteDefect_le_inv_beta hN heven hM2 hβ1 hlogLs (zmSpatialPlaq_b43 yq)
    have h1 : stage1CancelRate N / β ≤ 1 / 2 := by
      rw [div_le_iff₀ hβ_pos]; linarith
    linarith
  have hS_card_ge4 : ∀ i : Fin r, 4 ≤ (S i).card := by
    intro i
    let a := eqA.symm i
    let x1 : ZMod (L 1) := ((2 * a.1.1 : ℕ) : ZMod (L 1))
    let x2 : ZMod (L 2) := a.2.1
    let x3 : ZMod (L 3) := ((2 * a.2.2.1 : ℕ) : ZMod (L 3))
    let q12 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(0, 1), by decide⟩
    let q23 : { q : Fin 3 × Fin 3 // q.1 < q.2 } := ⟨(1, 2), by decide⟩
    let u1 : SpatialPlaneIdx_b43 L := ((x1, x2, x3), q12)
    let u2 : SpatialPlaneIdx_b43 L := ((x1 - 1, x2, x3), q12)
    let u3 : SpatialPlaneIdx_b43 L := ((x1, x2, x3), q23)
    let u4 : SpatialPlaneIdx_b43 L := ((x1, x2, x3 - 1), q23)
    have hone_ne0 : ∀ {m : ℕ} [NeZero m], 2 ≤ m → (1 : ZMod m) ≠ 0 := by
      intro m _ hm h10
      have hv := congrArg ZMod.val h10
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm, ZMod.val_zero] at hv
      omega
    have hu1_mem : u1 ∈ S i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨3, Finset.mem_univ _, ?_⟩⟩
      dsimp only [plaquetteBoundaryLinks, zmSpatialPlaq_b43, zeroSliceSpatialPlanePlaquette,
        links, zmAnchorLink_b43, u1, q12, a, x1, x2, x3]
      ext1
      · exact update_zero_embedZeroSliceSite_b43 _
      · rfl
    have hu2_mem : u2 ∈ S i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, ?_⟩⟩
      dsimp only [plaquetteBoundaryLinks, zmSpatialPlaq_b43, zeroSliceSpatialPlanePlaquette,
        links, zmAnchorLink_b43, u2, q12, a, x1, x2, x3]
      ext1
      · rw [update_zero_embedZeroSliceSite_b43]
        ext α; fin_cases α <;> simp [shiftSite, embedZeroSliceSite]
      · rfl
    have hu3_mem : u3 ∈ S i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩⟩
      dsimp only [plaquetteBoundaryLinks, zmSpatialPlaq_b43, zeroSliceSpatialPlanePlaquette,
        links, zmAnchorLink_b43, u3, q23, a, x1, x2, x3]
      ext1
      · exact update_zero_embedZeroSliceSite_b43 _
      · rfl
    have hu4_mem : u4 ∈ S i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨2, Finset.mem_univ _, ?_⟩⟩
      dsimp only [plaquetteBoundaryLinks, zmSpatialPlaq_b43, zeroSliceSpatialPlanePlaquette,
        links, zmAnchorLink_b43, u4, q23, a, x1, x2, x3]
      ext1
      · rw [update_zero_embedZeroSliceSite_b43]
        ext α; fin_cases α <;> simp [shiftSite, embedZeroSliceSite]
      · rfl
    have hq_ne : q12 ≠ q23 := by decide
    have hu12 : u1 ≠ u2 := fun h => by
      have hx : x1 = x1 - 1 := congrArg (fun z => z.1.1) h
      exact hone_ne0 (hL2 1) (sub_eq_self.mp hx.symm)
    have hu34 : u3 ≠ u4 := fun h => by
      have hx : x3 = x3 - 1 := congrArg (fun z => z.1.2.2) h
      exact hone_ne0 (hL2 3) (sub_eq_self.mp hx.symm)
    let Q4 : Finset (SpatialPlaneIdx_b43 L) := {u1, u2, u3, u4}
    have hQ4_sub : Q4 ⊆ S i := by
      intro u hu
      simp only [Q4, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact hu1_mem
      · exact hu2_mem
      · exact hu3_mem
      · exact hu4_mem
    have hQ4_card : Q4.card = 4 := by
      have hu1_not : u1 ∉ ({u2, u3, u4} : Finset (SpatialPlaneIdx_b43 L)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hu12, fun h => hq_ne (congrArg Prod.snd h),
          fun h => hq_ne (congrArg Prod.snd h)⟩
      have hu2_not : u2 ∉ ({u3, u4} : Finset (SpatialPlaneIdx_b43 L)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hq_ne (congrArg Prod.snd h),
          fun h => hq_ne (congrArg Prod.snd h)⟩
      have hu3_not : u3 ∉ ({u4} : Finset (SpatialPlaneIdx_b43 L)) := by
        simp only [Finset.mem_singleton]
        exact hu34
      dsimp only [Q4]
      rw [Finset.card_insert_of_notMem hu1_not,
        Finset.card_insert_of_notMem hu2_not,
        Finset.card_insert_of_notMem hu3_not, Finset.card_singleton]
    rw [← hQ4_card]
    exact Finset.card_le_card hQ4_sub
  have hsingle_link : ∀ i : Fin r,
      (((N : ℝ) ^ 2 - 1) / (648 * (V3_nat : ℝ) * (N : ℝ) ^ 2 * β ^ 2)) ≤
        wilsonExpectation N L β (fun U => (fs i U - linkGibbsUpdate (links i) β (fs i) U) ^ 2) := by
    intro i
    let w_i : SpatialPlaneIdx_b43 L → ℝ := fun yq => if yq ∈ S i then w₀ else 0
    have hfs_eq : (fun U : GaugeConfig N L =>
        (∑ yq : SpatialPlaneIdx_b43 L,
          w_i yq * (((plaquetteHolonomy U (zmSpatialPlaq_b43 yq)).1.trace.re) / (N : ℝ))) + 0) =
        fs i := by
      funext U
      dsimp only [w_i, fs]
      rw [add_zero]
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    have hds := linkGibbsUpdate_fluct_indexedPlaquette_ge_inv_beta_sq hN hL2 hβ_pos
      (links i) zmSpatialPlaq_b43 w_i 0
    dsimp only at hds
    have hrhs_eq :
        (fun U : GaugeConfig N L =>
          ((∑ yq : SpatialPlaneIdx_b43 L,
              w_i yq * (((plaquetteHolonomy U (zmSpatialPlaq_b43 yq)).1.trace.re) / (N : ℝ))) + 0 -
            linkGibbsUpdate (links i) β
              (fun W => (∑ yq : SpatialPlaneIdx_b43 L,
                w_i yq * (((plaquetteHolonomy W (zmSpatialPlaq_b43 yq)).1.trace.re) / (N : ℝ))) + 0)
              U) ^ 2) =
        fun U => (fs i U - linkGibbsUpdate (links i) β (fs i) U) ^ 2 := by
      funext U; have hu := congrFun hfs_eq U; rw [hu, hfs_eq]
    rw [hrhs_eq] at hds
    have hsum_w :
        2 * w₀ ≤
          ∑ yq ∈ Finset.univ.filter (fun yq => links i ∈ boundaryFinset (zmSpatialPlaq_b43 yq)),
            w_i yq * wilsonExpectation N L β
              (fun U => ((plaquetteHolonomy U (zmSpatialPlaq_b43 yq)).1.trace.re) / (N : ℝ)) := by
      change 2 * w₀ ≤ ∑ yq ∈ S i, w_i yq * wilsonExpectation N L β
        (fun U => ((plaquetteHolonomy U (zmSpatialPlaq_b43 yq)).1.trace.re) / (N : ℝ))
      have hterm_ge : ∀ yq ∈ S i,
          w₀ * (1 / 2 : ℝ) ≤
            w_i yq * wilsonExpectation N L β
              (fun U => ((plaquetteHolonomy U (zmSpatialPlaq_b43 yq)).1.trace.re) / (N : ℝ)) := by
        intro yq hyq
        have hw : w_i yq = w₀ := by simp only [w_i, hyq, ↓reduceIte]
        rw [hw]
        exact mul_le_mul_of_nonneg_left (hμ_ge_half yq) (le_of_lt hw₀_pos)
      have h1 := Finset.sum_le_sum hterm_ge
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hc4 : (4 : ℝ) ≤ ((S i).card : ℝ) := by exact_mod_cast hS_card_ge4 i
      calc 2 * w₀ = 4 * (w₀ * (1 / 2 : ℝ)) := by ring
        _ ≤ ((S i).card : ℝ) * (w₀ * (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hc4 (by positivity)
        _ ≤ _ := h1
    have hsq_w :
        4 / (9 * (V3_nat : ℝ)) ≤
          (∑ yq ∈ Finset.univ.filter (fun yq => links i ∈ boundaryFinset (zmSpatialPlaq_b43 yq)),
            w_i yq * wilsonExpectation N L β
              (fun U => ((plaquetteHolonomy U (zmSpatialPlaq_b43 yq)).1.trace.re) / (N : ℝ))) ^ 2 := by
      have hw2 : (2 * w₀) ^ 2 = 4 / (9 * (V3_nat : ℝ)) := by
        dsimp only [w₀]
        field_simp [ne_of_gt hsqrt_pos]
        rw [Real.sq_sqrt (le_of_lt hV3_pos)]
        ring
      rw [← hw2]
      exact pow_le_pow_left₀ (by positivity) hsum_w 2
    refine le_trans ?_ hds
    calc ((N : ℝ) ^ 2 - 1) / (648 * (V3_nat : ℝ) * (N : ℝ) ^ 2 * β ^ 2)
        = (((N : ℝ) ^ 2 - 1) * (4 / (9 * (V3_nat : ℝ)))) / (288 * (N : ℝ) ^ 2 * β ^ 2) := by
            field_simp [ne_of_gt hV3_pos, ne_of_gt hNr_pos, ne_of_gt hβ_pos]
            ring
      _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsq_w (le_of_lt hN21_pos)) (by positivity)
  have hpast_ge :
      ((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2) ≤
        pastLinkGibbsFluctSum N L (List.ofFn links) β O_zm := by
    rw [hfluct_sum]
    have hsum_ge := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
      (fun i _ => hsingle_link i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_ge
    refine le_trans ?_ hsum_ge
    have hr_pos : (0 : ℝ) < (r : ℝ) := by
      have : (0 : ℝ) < (4 * r : ℕ) := by rw [← hV3_eq]; exact hV3_pos
      push_cast at this; linarith
    have hV3_cast : (V3_nat : ℝ) = 4 * (r : ℝ) := by exact_mod_cast hV3_eq
    rw [hV3_cast]
    exact le_of_eq (by
      field_simp [ne_of_gt hr_pos, ne_of_gt hNr_pos, ne_of_gt hβ_pos]
      ring)
  rcases sliceZeroMomentumOctahedralClover_isZero_gauge_cont_b43 (N := N) (L := L) with
    ⟨hO_zero, hO_gauge, hO_cont⟩
  have hlinks_past : ∀ e ∈ List.ofFn links, IsPastFoldedLink (M 0) 0 e := by
    intro e he
    rcases List.mem_ofFn.mp he with ⟨i, rfl⟩
    rw [isPastFoldedLink_zero_iff (heven 0)]
    exact ⟨by dsimp [links, zmAnchorLink_b43]; decide, rfl⟩
  have hO_past0 : ∀ U₁ U₂ : GaugeConfig N L,
      (∀ e : Link4D L, IsPastFoldedLink (M 0) 0 e → U₁ e = U₂ e) → O_zm U₁ = O_zm U₂ :=
    fun U₁ U₂ heq => hO_zero U₁ U₂ fun ⟨z, μ⟩ hμ hz0 =>
      heq (z, μ) ((isPastFoldedLink_zero_iff (heven 0) (z, μ)).mpr ⟨hμ, hz0⟩)
  have h0M : 0 < M 0 := by have := hM2 0; omega
  have hdecomp := wilsonExpectation_foldedCondVariance_eq_pastLinkGibbsFluctSum
    (heven 0) h0M (List.ofFn links) hlinks_past β hO_cont hO_past0
  rw [wilsonExpectation_foldedCondVariance_eq (heven 0) h0M β hO_cont hO_past0] at hdecomp
  let Δ₀ := wilsonExpectation N L β (fun U => (O_zm U - foldedTransfer (M 0) 0 β O_zm U) ^ 2)
  have hres_nn : 0 ≤ wilsonExpectation N L β
      (fun U => (pastLinkGibbsSweep (List.ofFn links) β O_zm U -
        foldedTransfer (M 0) 0 β O_zm U) ^ 2) := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hΔ_ge : ((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2) ≤ Δ₀ := by
    have hp_le : pastLinkGibbsFluctSum N L (List.ofFn links) β O_zm ≤ Δ₀ := by
      dsimp only [Δ₀]; rw [hdecomp]; exact le_add_of_nonneg_right hres_nn
    exact le_trans hpast_ge hp_le
  let C_zm := sliceConnectedCorrelator N L β O_zm
  have hC0_eq_var : C_zm 0 = wilsonVariance N L β O_zm := by
    unfold C_zm sliceConnectedCorrelator wilsonVariance
    congr 1; funext U
    rw [Nat.cast_zero, timeShiftConfig_zero, sq]
  have hpyth := wilsonVariance_foldedTransfer_pythagoras (heven 0) h0M β hO_cont hO_past0
  have hvar_T_nn : 0 ≤ wilsonVariance N L β (foldedTransfer (M 0) 0 β O_zm) := by
    unfold wilsonVariance wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hΔ_le_C0 : Δ₀ ≤ C_zm 0 := by
    rw [hC0_eq_var]; dsimp only [Δ₀] at hpyth ⊢; linarith
  have hdrop_gen := (positiveTime_sliceConnectedCorrelator_drop_ge_inv_beta_sq hN).1
    L (heven 0) (by have := hM2 0; omega) (le_of_lt hβ_pos) hO_zero hO_gauge hO_cont
  refine ⟨hΔ_ge, hΔ_le_C0, ?_⟩
  intro τ hτ1 hτL
  have hτ2M : τ ≤ 2 * M 0 - 1 := by rw [← heven 0]; exact hτL
  rcases hdrop_gen.2 hτ1 hτ2M with ⟨hhalf_Δ, h1_le_τ⟩
  have h5184 : ((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2) ≤ C_zm 0 - C_zm 1 := by
    calc ((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)
        = (1 / 2 : ℝ) * (((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2)) := by ring
      _ ≤ (1 / 2 : ℝ) * Δ₀ := mul_le_mul_of_nonneg_left hΔ_ge (by norm_num)
      _ ≤ C_zm 0 - C_zm 1 := hhalf_Δ
  refine ⟨h5184, h1_le_τ, ?_⟩
  intro χ_max hχ_pos hC0_le_χ
  have hC0_nn : 0 ≤ C_zm 0 := le_trans (by positivity) (le_trans hΔ_ge hΔ_le_C0)
  have hdrop_τ : ((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2) ≤ C_zm 0 - C_zm τ :=
    le_trans h5184 h1_le_τ
  have hmul_χ :
      (((N : ℝ) ^ 2 - 1) / (5184 * χ_max * (N : ℝ) ^ 2 * β ^ 2)) * C_zm 0 ≤
        ((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2) := by
    have hrew :
        (((N : ℝ) ^ 2 - 1) / (5184 * χ_max * (N : ℝ) ^ 2 * β ^ 2)) * C_zm 0 =
          (((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2)) * (C_zm 0 / χ_max) := by
      field_simp [ne_of_gt hχ_pos, ne_of_gt hNr_pos, ne_of_gt hβ_pos]
    rw [hrew]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hχ_pos).mpr hC0_le_χ)
  linarith

/-- **Flagship Theorem 4 (`3 (16^k - 1)` Multi-Scale Dyadic UV Degree-of-Freedom Cascade,
Topological-Toron-Sharp Partition-Function Peeling, and All-Coupling / Constructive Weak-Coupling
Extensive 3D Zero-Momentum ($\mathbf{p} = \mathbf{0}$) $A_1^{++}$ Glueball Positivity)**:
1. **Multi-Scale `3 (16^k - 1)` Dyadic Block-Axial UV Cascade & Boundary-Loss-Free Partition
   Function Upper Bound**:
   - Across `k` successive `2×` dyadic RG steps `dyadicLattice k M → ⋯ → dyadicLattice 0 M = M`,
     the total number of ultraviolet fluctuation chord links peeled by the 45-stage block-axial
     plaquette DAG telescopes to
     `∑ j ∈ Finset.range k, 45 * (∏ α : Fin 4, dyadicLattice j M α) = 3 * (16 ^ k - 1) * (∏ α : Fin 4, M α)`;
   - For every `N ≥ 2`, `[∀ α, NeZero (M α)]`, `k : ℕ`, and `0 < β`, iterating the 1-step
     effective-RG upper bound across all `k` dyadic scales eliminates the `O((ln β) / L_3)`
     comb-tree periodic boundary surface defect down to the `k`-independent `3 (N² - 1)` global
     toron zero-mode count:
     `Real.log (partitionFunction N (dyadicLattice k M) β) ≤ -((3 * (N² - 1)) / 2) * (16^k - 1) * (∏_α M_α) * Real.log β + dyadicPeelEntropyOffset N k * (∏_α M_α)`.
2. **Exact Periodic 3D Clover-to-Cubic Zero-Momentum Identity**:
   On every 4D periodic torus `L` (`[∀ μ, NeZero (L μ)]`), summing the 12-plaquette octahedral
   clover over all `L_1 L_2 L_3` spatial sites equals the normalized sum of `S₃`-cubic spatial
   plaquettes:
   `sliceZeroMomentumOctahedralClover 0 U = (1 / √(L_1 L_2 L_3)) * ∑ y, zeroSliceCubicScalarPlaquette (embedZeroSliceSite y) U`.
3. **Unconditional All-Coupling (`∀ β > 0`) All-Time Strict Positivity, Step-Ratio Hierarchy,
   Midpoint Turnaround, Secant Root Sharpening, and Effective-RG Pushforward for
   `sliceZeroMomentumOctahedralClover 0`**:
   For every `N ≥ 2`, even-time 4D periodic torus `L` (`L 0 = 2 * M₀`, `2 ≤ M₀`,
   `∀ i : Fin 3, 2 ≤ L i.succ`), and **every** `0 < β` (with zero threshold `β₀`), letting
   `C_zm := sliceConnectedCorrelator N L β (sliceZeroMomentumOctahedralClover 0)`:
   - `∀ τ : ℕ, 0 < C_zm τ` (both odd and even Euclidean time lags);
   - `∀ {τ : ℕ}, τ ≤ L 0 → C_zm (L 0 - τ) = C_zm τ` and `1 ≤ C_zm (M₀ + 1) / C_zm M₀`;
   - `0 < C_zm 1 / C_zm 0 ≤ C_zm (τ₁ + 1) / C_zm τ₁ ≤ C_zm (τ₂ + 1) / C_zm τ₂ ≤ 1` for all
     `τ₁ ≤ τ₂ < M₀`;
   - `Real.exp (-(Real.log (C_zm t₀ / C_zm m)) / (m - t₀)) ≤ C_zm (m + 1) / C_zm m` and
     `(C_zm (m + 1) / C_zm m)^s ≤ C_zm (m + s) / C_zm m` for all `t₀ < m < M₀` and `m + s ≤ M₀`;
   - Coarse Wilson–Balaban effective-RG Osterwalder–Schrader spectral inheritance (`2 ≤ M 0`,
     `0 ≤ β`): for every coarse zero-slice gauge-invariant continuous observable
     `O : GaugeConfig N M → ℝ`, `0 ≤ effectiveRGConnectedCorrelator β O τ` for all `τ : ℕ`,
     `effectiveRGConnectedCorrelator β O τ₂ ≤ effectiveRGConnectedCorrelator β O τ₁` for
     `τ₁ ≤ τ₂` with `2 * τ₂ ≤ M 0`,
     `(effectiveRGConnectedCorrelator β O τ)² ≤ effectiveRGConnectedCorrelator β O (τ - 1) * effectiveRGConnectedCorrelator β O (τ + 1)`
     for `1 ≤ τ` with `2 * τ + 1 ≤ M 0`, and for `sliceZeroMomentumOctahedralClover 0`
     (`2 ≤ N`, `∀ α, 2 ≤ M α`), `0 < effectiveRGConnectedCorrelator β (sliceZeroMomentumOctahedralClover 0) 0`.
4. **Constructive `∃ β₀`-Free (`576×`-Sharpened) 4D-Volume-Uniform 3D Zero-Momentum $A_1^{++}$
   Susceptibility Floor and Positive-Time Correlator Drop**:
   For every `N ≥ 2`, anisotropic even 4D periodic torus `L μ = 2 * M μ` (`∀ μ, 2 ≤ M μ`), and
   `β ≥ constructiveWeakCouplingThreshold N` satisfying `∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)`
   (with **zero** `∃ β₀` and **zero** `Real.log β ≤ L 0` requirement):
   - `(N² - 1) / (2592 * N² * β²) ≤ ⟨(O_zm - foldedTransfer (M 0) 0 β O_zm)²⟩_β ≤ C_zm 0`;
   - For every `1 ≤ τ ≤ L 0 - 1`,
     `(N² - 1) / (5184 * N² * β²) ≤ C_zm 0 - C_zm 1 ≤ C_zm 0 - C_zm τ`, and whenever
     `C_zm 0 ≤ χ_max` (`0 < χ_max`),
     `C_zm τ ≤ (1 - (N² - 1) / (5184 * χ_max * N² * β²)) * C_zm 0`. -/
theorem dyadicEffectiveRGTower_degreeOfFreedom_cascade_and_zeroMomentum_glueball_positivity :
    (∀ (k : ℕ) (M : Fin 4 → ℕ),
      (∑ j ∈ Finset.range k, 45 * (∏ α : Fin 4, dyadicLattice j M α)) =
        3 * (16 ^ k - 1) * (∏ α : Fin 4, M α)) ∧
    (∀ {N : ℕ}, 2 ≤ N →
      ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {β : ℝ}, 0 < β →
        Real.log (partitionFunction N (dyadicLattice k M) β) ≤
          -((3 * ((N : ℝ) ^ 2 - 1)) / 2) * ((16 ^ k - 1 : ℕ) : ℝ) *
              ((∏ α : Fin 4, M α : ℕ) : ℝ) * Real.log β +
            dyadicPeelEntropyOffset N k * ((∏ α : Fin 4, M α : ℕ) : ℝ)) ∧
    (∀ {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (U : GaugeConfig N L),
      sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)) U =
        (1 / Real.sqrt ((L 1 * L 2 * L 3 : ℕ) : ℝ)) *
          ∑ y : ZMod (L 1) × ZMod (L 2) × ZMod (L 3),
            zeroSliceCubicScalarPlaquette (embedZeroSliceSite y) U) ∧
    (∀ {N : ℕ}, 2 ≤ N →
      ∀ {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M₀ : ℕ},
        L 0 = 2 * M₀ → 2 ≤ M₀ → (∀ i : Fin 3, 2 ≤ L i.succ) →
        ∀ {β : ℝ}, 0 < β →
          let C_zm := sliceConnectedCorrelator N L β
            (sliceZeroMomentumOctahedralClover (0 : ZMod (L 0)))
          (∀ τ : ℕ, 0 < C_zm τ) ∧
          (∀ {τ : ℕ}, τ ≤ L 0 → C_zm (L 0 - τ) = C_zm τ) ∧
          1 ≤ C_zm (M₀ + 1) / C_zm M₀ ∧
          (∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ < M₀ →
            0 < C_zm 1 / C_zm 0 ∧
            C_zm 1 / C_zm 0 ≤ C_zm (τ₁ + 1) / C_zm τ₁ ∧
            C_zm (τ₁ + 1) / C_zm τ₁ ≤ C_zm (τ₂ + 1) / C_zm τ₂ ∧
            C_zm (τ₂ + 1) / C_zm τ₂ ≤ 1) ∧
          (∀ {t₀ m : ℕ}, t₀ < m → m < M₀ →
            C_zm m / C_zm t₀ ≤ (C_zm (m + 1) / C_zm m) ^ (m - t₀) ∧
            Real.exp (-(Real.log (C_zm t₀ / C_zm m)) / ((m - t₀ : ℕ) : ℝ)) ≤
              C_zm (m + 1) / C_zm m ∧
            ∀ {s : ℕ}, m + s ≤ M₀ → (C_zm (m + 1) / C_zm m) ^ s ≤ C_zm (m + s) / C_zm m)) ∧
    (∀ {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      2 ≤ M 0 → ∀ {β : ℝ}, 0 ≤ β →
        (∀ {O : GaugeConfig N M → ℝ},
          IsZeroSliceSpatialObservable O →
          (∀ (g : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform g V) = O V) →
          Continuous O →
          (∀ τ : ℕ, 0 ≤ effectiveRGConnectedCorrelator β O τ) ∧
          (∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → 2 * τ₂ ≤ M 0 →
            effectiveRGConnectedCorrelator β O τ₂ ≤ effectiveRGConnectedCorrelator β O τ₁) ∧
          (∀ {τ : ℕ}, 1 ≤ τ → 2 * τ + 1 ≤ M 0 →
            (effectiveRGConnectedCorrelator β O τ) ^ 2 ≤
              effectiveRGConnectedCorrelator β O (τ - 1) *
                effectiveRGConnectedCorrelator β O (τ + 1))) ∧
        (2 ≤ N → (∀ α : Fin 4, 2 ≤ M α) →
          0 < effectiveRGConnectedCorrelator (N := N) β
            (sliceZeroMomentumOctahedralClover (0 : ZMod (M 0))) 0)) ∧
    (∀ {N : ℕ}, 2 ≤ N →
      ∀ {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ},
        (∀ μ : Fin 4, L μ = 2 * M μ) → (∀ μ : Fin 4, 2 ≤ M μ) →
        ∀ {β : ℝ}, constructiveWeakCouplingThreshold N ≤ β →
        (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
          let O_zm := sliceZeroMomentumOctahedralClover (N := N) (0 : ZMod (L 0))
          let C_zm := sliceConnectedCorrelator N L β O_zm
          let Δ₀ := wilsonExpectation N L β
            (fun U => (O_zm U - foldedTransfer (M 0) 0 β O_zm U) ^ 2)
          ((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * β ^ 2) ≤ Δ₀ ∧
            Δ₀ ≤ C_zm 0 ∧
            ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ L 0 - 1 →
              ((N : ℝ) ^ 2 - 1) / (5184 * (N : ℝ) ^ 2 * β ^ 2) ≤ C_zm 0 - C_zm 1 ∧
              C_zm 0 - C_zm 1 ≤ C_zm 0 - C_zm τ ∧
              ∀ {χ_max : ℝ}, 0 < χ_max → C_zm 0 ≤ χ_max →
                C_zm τ ≤
                  (1 - ((N : ℝ) ^ 2 - 1) / (5184 * χ_max * (N : ℝ) ^ 2 * β ^ 2)) * C_zm 0) := by
  refine ⟨dyadic_uv_dof_sum_b43,
    fun {_} hN k {_} _ {_} hβ => dyadic_log_partitionFunction_upper_b43 hN k hβ,
    fun U => sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_b43 U,
    fun {_} hN {_} _ {_} heven hM2 hLs {_} hβ =>
      allCoupling_zeroMomentum_octahedralClover_pos_b43 hN heven hM2 hLs hβ,
    ?_,
    fun {_} hN {_} _ {_} heven hM2 {_} hβ hlogLs =>
      constructive_zeroMomentum_octahedralClover_drop_b43 hN heven hM2 hβ hlogLs⟩
  intro N M _ hM0_2 β hβ
  have heven_fine : (fun α => 2 * M α) 0 = 2 * M 0 := rfl
  have hdec_gauge : ∀ (Γ : Site4D (fun α => 2 * M α) → SUN N)
      (U : GaugeConfig N (fun α => 2 * M α)),
      pureDecimatedGaugeConfig (gaugeTransform Γ U) =
        gaugeTransform (fun y => Γ (embedEvenSite y)) (pureDecimatedGaugeConfig U) := by
    intro Γ U; funext ⟨y, μ⟩
    unfold pureDecimatedGaugeConfig gaugeTransform
    dsimp only
    rw [shift_shift_embedEvenSite_eq_b43 y μ]
    group
  refine ⟨?_, ?_⟩
  · intro O hO_zero hO_gauge hO_cont
    let O_pull : GaugeConfig N (fun α => 2 * M α) → ℝ := O ∘ pureDecimatedGaugeConfig
    have hpull_cont : Continuous O_pull := hO_cont.comp continuous_pureDecimatedGaugeConfig_b43
    have hpull_gauge : ∀ (Γ : Site4D (fun α => 2 * M α) → SUN N)
        (U : GaugeConfig N (fun α => 2 * M α)),
        O_pull (gaugeTransform Γ U) = O_pull U := by
      intro Γ U
      dsimp only [O_pull, Function.comp_apply]
      rw [hdec_gauge Γ U, hO_gauge]
    have hpull_zero : IsZeroSliceSpatialObservable O_pull := by
      intro U₁ U₂ heq
      dsimp only [O_pull, Function.comp_apply]
      refine hO_zero (pureDecimatedGaugeConfig U₁) (pureDecimatedGaugeConfig U₂) ?_
      intro ⟨y, μ⟩ hμ hy0
      dsimp only at hμ hy0
      unfold pureDecimatedGaugeConfig
      have hev0 : (embedEvenSite y) 0 = 0 := by
        apply ZMod.val_injective
        rw [embedEvenSite_val_b43, hy0, ZMod.val_zero, mul_zero, ZMod.val_zero]
      have hsh0 : (shiftSite (embedEvenSite y) μ) 0 = 0 := by
        simp [shiftSite, Function.update_of_ne (Ne.symm hμ), hev0]
      rw [heq (embedEvenSite y, μ) hμ hev0,
        heq (shiftSite (embedEvenSite y) μ, μ) hμ hsh0]
    have hpush : ∀ t : ℕ,
        sliceConnectedCorrelator N (fun α => 2 * M α) β O_pull (2 * t) =
          effectiveRGConnectedCorrelator β O t :=
      fun t => sliceConnectedCorrelator_pureDecimated_eq_effectiveRG_b43 β hO_cont t
    have hnn_all : ∀ s : ℕ, 0 ≤ sliceConnectedCorrelator N (fun α => 2 * M α) β O_pull s :=
      (temporalCorrelator_periodicTurnaround_secantRoot_and_weakCoupling_stepRatio_bounds.1
        heven_fine hM0_2 hβ hpull_zero hpull_gauge hpull_cont).1
    refine ⟨fun τ => by rw [← hpush τ]; exact hnn_all (2 * τ), ?_, ?_⟩
    · intro τ₁ τ₂ h12 h2M
      rw [← hpush τ₂, ← hpush τ₁]
      exact sliceConnectedCorrelator_unit_antitone heven_fine hM0_2 hβ
        hpull_zero hpull_gauge hpull_cont (by omega) h2M
    · intro τ hτ1 hτM
      rw [← hpush τ, ← hpush (τ - 1), ← hpush (τ + 1)]
      let C := sliceConnectedCorrelator N (fun α => 2 * M α) β O_pull
      change (C (2 * τ)) ^ 2 ≤ C (2 * (τ - 1)) * C (2 * (τ + 1))
      by_cases hC0 : C (2 * τ) = 0
      · rw [hC0, sq, zero_mul]
        exact mul_nonneg (hnn_all _) (hnn_all _)
      · have hC_pos : 0 < C (2 * τ) := lt_of_le_of_ne (hnn_all (2 * τ)) (Ne.symm hC0)
        have hlc0 := sliceConnectedCorrelator_unit_logConvex heven_fine hM0_2 hβ
          hpull_zero hpull_gauge hpull_cont (τ := 2 * τ) (by omega) (by omega)
        have hlc_m := sliceConnectedCorrelator_unit_logConvex heven_fine hM0_2 hβ
          hpull_zero hpull_gauge hpull_cont (τ := 2 * τ - 1) (by omega) (by omega)
        have hlc_p := sliceConnectedCorrelator_unit_logConvex heven_fine hM0_2 hβ
          hpull_zero hpull_gauge hpull_cont (τ := 2 * τ + 1) (by omega) hτM
        change (C (2 * τ)) ^ 2 ≤ C (2 * τ - 1) * C (2 * τ + 1) at hlc0
        change (C (2 * τ - 1)) ^ 2 ≤ C ((2 * τ - 1) - 1) * C ((2 * τ - 1) + 1) at hlc_m
        change (C (2 * τ + 1)) ^ 2 ≤ C ((2 * τ + 1) - 1) * C ((2 * τ + 1) + 1) at hlc_p
        rw [show (2 * τ - 1) - 1 = 2 * (τ - 1) by omega,
          show (2 * τ - 1) + 1 = 2 * τ by omega] at hlc_m
        rw [show (2 * τ + 1) - 1 = 2 * τ by omega,
          show (2 * τ + 1) + 1 = 2 * (τ + 1) by omega] at hlc_p
        have hsq0 : ((C (2 * τ)) ^ 2) ^ 2 ≤ (C (2 * τ - 1)) ^ 2 * (C (2 * τ + 1)) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hlc0 2
          rwa [mul_pow] at h1
        have hprod_le : (C (2 * τ - 1)) ^ 2 * (C (2 * τ + 1)) ^ 2 ≤
            (C (2 * τ)) ^ 2 * (C (2 * (τ - 1)) * C (2 * (τ + 1))) := by
          calc (C (2 * τ - 1)) ^ 2 * (C (2 * τ + 1)) ^ 2
              ≤ (C (2 * (τ - 1)) * C (2 * τ)) * (C (2 * τ) * C (2 * (τ + 1))) :=
                mul_le_mul hlc_m hlc_p (sq_nonneg _)
                  (mul_nonneg (hnn_all _) (le_of_lt hC_pos))
            _ = (C (2 * τ)) ^ 2 * (C (2 * (τ - 1)) * C (2 * (τ + 1))) := by ring
        have h4 := le_trans hsq0 hprod_le
        rw [sq ((C (2 * τ)) ^ 2)] at h4
        exact le_of_mul_le_mul_left h4 (sq_pos_of_pos hC_pos)
  · intro hN hM2_all
    let O_zm : GaugeConfig N M → ℝ := sliceZeroMomentumOctahedralClover (0 : ZMod (M 0))
    have hO_zm_cont :=
      (sliceZeroMomentumOctahedralClover_isZero_gauge_cont_b43 (N := N) (L := M)).2.2
    rw [← sliceConnectedCorrelator_pureDecimated_eq_effectiveRG_b43 β hO_zm_cont 0, mul_zero]
    refine sliceConnectedCorrelator_zero_pos_of_nonconstant β
      (hO_zm_cont.comp continuous_pureDecimatedGaugeConfig_b43) ?_
    rcases zeroSliceSpatialPlaquette_nonconstant (N := N) hN hM2_all (embedZeroSliceSite 0) with
      ⟨Va, Vb, hVne⟩
    let V3_nat : ℕ := M 1 * M 2 * M 3
    have hV3_pos : (0 : ℝ) < (V3_nat : ℝ) := by
      dsimp only [V3_nat]
      exact Nat.cast_pos.mpr
        (Nat.mul_pos (Nat.mul_pos (NeZero.pos _) (NeZero.pos _)) (NeZero.pos _))
    have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hex_ne : ∃ V₂ : GaugeConfig N M,
        zeroSliceSpatialPlaquette (embedZeroSliceSite 0) V₂ ≠ 1 := by
      by_cases ha : zeroSliceSpatialPlaquette (embedZeroSliceSite 0) Va = 1
      · exact ⟨Vb, fun hb => hVne (ha.trans hb.symm)⟩
      · exact ⟨Va, ha⟩
    rcases hex_ne with ⟨V₂, hV₂_ne⟩
    let V₁ : GaugeConfig N M := fun _ => 1
    refine ⟨spliceCoarseBackbone V₁ 1, spliceCoarseBackbone V₂ 1, ?_⟩
    simp only [(pureDecimated_algebraic_identities_b43.2.2.1 V₁ 1).1,
      (pureDecimated_algebraic_identities_b43.2.2.1 V₂ 1).1]
    intro heq
    rw [sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_b43 V₁,
      sliceZeroMomentumOctahedralClover_zero_eq_sum_cubic_b43 V₂] at heq
    have hrt_ne : (1 : ℝ) / Real.sqrt ((M 1 * M 2 * M 3 : ℕ) : ℝ) ≠ 0 :=
      one_div_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hV3_pos))
    have hsum_eq := mul_left_cancel₀ hrt_ne heq
    unfold zeroSliceCubicScalarPlaquette at hsum_eq
    have hprod_sum : ∀ V : GaugeConfig N M,
        (∑ i : ZMod (M 1) × ZMod (M 2) × ZMod (M 3),
          ∑ q : { q : Fin 3 × Fin 3 // q.1 < q.2 },
            (plaquetteHolonomy V
              (zeroSliceSpatialPlanePlaquette (embedZeroSliceSite i) q)).1.trace.re) =
        ∑ yq : SpatialPlaneIdx_b43 M,
          (plaquetteHolonomy V (zmSpatialPlaq_b43 yq)).1.trace.re := fun V =>
      (Fintype.sum_prod_type
        (α₁ := ZMod (M 1) × ZMod (M 2) × ZMod (M 3))
        (α₂ := { q : Fin 3 × Fin 3 // q.1 < q.2 })
        (f := fun yq : SpatialPlaneIdx_b43 M =>
          (plaquetteHolonomy V (zmSpatialPlaq_b43 yq)).1.trace.re)).symm
    rw [← Finset.sum_div, ← Finset.sum_div, hprod_sum V₁, hprod_sum V₂] at hsum_eq
    have h3N_ne : (3 * (N : ℝ)) ≠ 0 := by positivity
    have htr_sum_eq :
        (∑ yq : SpatialPlaneIdx_b43 M,
          (plaquetteHolonomy V₁ (zmSpatialPlaq_b43 yq)).1.trace.re) =
        ∑ yq : SpatialPlaneIdx_b43 M,
          (plaquetteHolonomy V₂ (zmSpatialPlaq_b43 yq)).1.trace.re :=
      (div_left_inj' h3N_ne).mp hsum_eq
    have h1 : ∀ yq : SpatialPlaneIdx_b43 M,
        (plaquetteHolonomy V₁ (zmSpatialPlaq_b43 yq)).1.trace.re = (N : ℝ) := by
      intro yq
      have hp1 : plaquetteHolonomy V₁ (zmSpatialPlaq_b43 yq) = 1 := by
        unfold plaquetteHolonomy; simp [V₁]
      rw [hp1]
      change ((1 : Matrix (Fin N) (Fin N) ℂ).trace).re = (N : ℝ)
      simp [Matrix.trace_one]
    have hle2 : ∀ yq : SpatialPlaneIdx_b43 M,
        (plaquetteHolonomy V₂ (zmSpatialPlaq_b43 yq)).1.trace.re ≤ (N : ℝ) := by
      intro yq
      have hd := plaquetteDefect_nonneg (by omega : 1 ≤ N) V₂ (zmSpatialPlaq_b43 yq)
      exact (div_le_one hNr_pos).mp (by linarith)
    let yq₀ : SpatialPlaneIdx_b43 M := (0, ⟨(0, 1), by decide⟩)
    have hlt₀ : (plaquetteHolonomy V₂ (zmSpatialPlaq_b43 yq₀)).1.trace.re < (N : ℝ) := by
      refine lt_of_le_of_ne (hle2 yq₀) fun htr => hV₂_ne ?_
      unfold zeroSliceSpatialPlaquette
      change (plaquetteHolonomy V₂ (zmSpatialPlaq_b43 yq₀)).1.trace.re / (N : ℝ) = 1
      rw [htr, div_self (ne_of_gt hNr_pos)]
    have hlt_sum :
        (∑ yq : SpatialPlaneIdx_b43 M,
          (plaquetteHolonomy V₂ (zmSpatialPlaq_b43 yq)).1.trace.re) <
        ∑ yq : SpatialPlaneIdx_b43 M,
          (plaquetteHolonomy V₁ (zmSpatialPlaq_b43 yq)).1.trace.re := by
      simp_rw [h1]
      exact Finset.sum_lt_sum (fun yq _ => hle2 yq) ⟨yq₀, Finset.mem_univ yq₀, hlt₀⟩
    linarith

end TruthMines.YangMills4DMassGap
