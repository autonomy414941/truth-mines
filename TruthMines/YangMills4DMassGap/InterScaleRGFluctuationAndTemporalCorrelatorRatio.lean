module

public import TruthMines.YangMills4DMassGap.DecimatedLatticeRGAndTwistedToronCoercivity

/-!
# Balaban `2^4`-Block Axial Gauge Fixing, Covariant Inter-Scale RG Fluctuation Separation, 4D-Volume-Free Ultraviolet Mass Coercivity, and Temporal Correlator Step-Ratio Bounds

Advances the weak-coupling (`β → ∞`) and multi-scale renormalization-group (`2^k • M → M`) mass-gap
core of four-dimensional non-Abelian `SU(N)` Wilson lattice gauge theory in two coupled directions:

1. **Balaban `2^4`-Block Axial Gauge Fixing (`blockAxialGaugeFix`), Canonical Coarse-to-Fine
   Prolongation (`prolongCoarseConfig` & `prolongDyadicConfig`), and Covariant Inter-Scale UV
   Fluctuation Separation (`interScaleFluctuation`)**:
   - Decomposes every fine site on `2 • M` uniquely into coarse block origin `blockCoarseSite x` and
     intra-block parity `(Fin 4 → Fin 2)`, constructs the intra-block axial spanning-tree gauge
     transformation `blockCornerHolonomy U` / `blockAxialGaugeFix U` trivializing all `15 ∏_α M_α`
     intra-block tree links (`isBlockTreeLink e = true`) while leaving every even-sublattice line,
     Wilson-loop, and Polyakov-loop holonomy invariant and reducing all fine local `SU(N)` gauge
     transformations `γ` on `2 • M` strictly to prolonged coarse sublattice gauge transformations
     `prolongCoarseGauge (fun y => γ (embedEvenSite y))`.
   - Constructs canonical coarse-to-fine prolongation `prolongCoarseConfig` / `prolongDyadicConfig k`
     satisfying exact `4×` (and `4^k×`) non-Abelian Wilson action scaling
     `wilsonAction β (prolongDyadicConfig k V) = 4^k wilsonAction β V`, exact toron preservation
     `prolongCoarseConfig (toronFlatConfig W) = toronFlatConfig W`, and exact right-inverse section
     recovery `rgDyadicGaugeConfig k (prolongDyadicConfig k V) = V` on flat connections.
   - Separates `blockAxialGaugeFix U e = interScaleFluctuation U e * prolongCoarseConfig (rgDecimatedGaugeConfig U) e`
     into coarse modes and a pure same-site coarse-adjoint-covariant inter-scale UV fluctuation
     field `interScaleFluctuation U` (`δU`), proving:
     * exact fine-gauge invariance of `‖(interScaleFluctuation U e).1 - I_N‖_F²`,
     * complete annihilation `interScaleFluctuation U = 1` of all tree and commuting-toron zero-modes,
     * **unconditional 4D-volume-independent (`M_0, M_1, M_2, M_3`-free!) global ultraviolet mass
       coercivity** `∑_{e : Link4D (2M)} ‖δU(e) - I_N‖_F² ≤ ((706176 N²) / β) wilsonAction β U`
       with zero small-field hypothesis,
     * two-sided effective Wilson action decomposition sandwiching `S_W(β, U)` and
       `4 S_W(β, rgDecimatedGaugeConfig U)` via `∑_e ‖δU(e) - I_N‖_F²`,
     * weak-coupling `O_N(1 / β)` link-wise fluctuation variance, sub-Gaussian Peierls exponential
       tail bounds, and multi-scale `2^k • M → M` dyadic fluctuation tower scaling.

2. **Non-Perturbative Temporal Correlator Turnaround Symmetry, Secant-to-Single-Step Root
   Sharpening, Constructive Polynomial Positive-Time Step-Ratio Persistence, and Dyadic RG
   Block-Correlator Matching**:
   - Proves universal periodic turnaround symmetry `C(L_0 - τ) = C(τ)`, monotone consecutive
     step-ratio persistence `C(1)/C(0) ≤ C(τ_1 + 1)/C(τ_1) ≤ C(τ_2 + 1)/C(τ_2) ≤ 1` across all
     positive Euclidean time lags `0 ≤ τ_1 ≤ τ_2 < M_0`, and general `(r, m)` secant-to-step root
     sharpening `exp(-(ln(C(r)/C(m))) / (m - r)) ≤ C(m + 1) / C(m)` (reducing the continuum
     single-step effective-mass ceiling `hsingle_step` to two-time survival across any macroscopic
     positive physical gap `(m - r) a(β) ≥ δ_gap > 0`).
   - Upgrades consecutive positive-time step ratios `C(τ + 1) / C(τ)` and multi-step ratios
     `C(τ + s) / C(τ)` across all `0 ≤ τ < M_0` for `zeroSliceSpatialPlaquette`,
     `zeroSliceCubicScalarPlaquette`, and `zeroSliceOctahedralScalarPlaquette` from exponential
     `e^{-O(β)}` decay to constructive (`∃ β₀`-free), 4D-volume-uniform polynomial `Ω_N(β^{-(D+2)})`
     lower bounds.
   - Proves exact multi-scale time-translation equivariance of `pureDyadicGaugeConfig k` and
     `rgDyadicGaugeConfig k`, exact 4D OS reflection positivity and log-convexity of `2^k`-blocked
     zero-slice spatial observables `O ∘ pureDyadicGaugeConfig k`, and weak-coupling `O_N(1 / √β)`
     connected two-point temporal correlator matching between full 4D stapled RG decimation
     `O ∘ rgDecimatedGaugeConfig` and exact OS reflection-positive `2 × 2` block correlators
     uniformly across all coarse time lags `τ` and all 4D torus volumes.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Matrix Filter Topology
open scoped BigOperators

/-! ## Section 1: Balaban `2^4`-Block Axial Gauge Fixing (`blockAxialGaugeFix`) and Canonical
Coarse-to-Fine Prolongation (`prolongCoarseConfig` & `prolongDyadicConfig`) -/

/-- Coarse block origin `y_α = ⌊x_α / 2⌋ mod M_α` of a fine lattice site
`x : Site4D (fun α => 2 * M α)`. -/
def blockCoarseSite {M : Fin 4 → ℕ} (x : Site4D (fun α => 2 * M α)) : Site4D M :=
  fun α => (((x α).val / 2 : ℕ) : ZMod (M α))

/-- Boolean predicate identifying the `15` intra-block axial spanning-tree links inside each
`2 × 2 × 2 × 2` hypercube block on `Site4D (fun α => 2 * M α)`: links `(x, μ)` whose starting
coordinate along `μ` and along every higher axis `α > μ` has even parity `(x α).val % 2 = 0`. -/
def isBlockTreeLink {M : Fin 4 → ℕ} (e : Link4D (fun α => 2 * M α)) : Bool :=
  ((e.1 e.2).val % 2 == 0) && decide (∀ α : Fin 4, e.2 < α → (e.1 α).val % 2 = 0)

/-- Intra-block axial spanning-tree parallel transport from the even block corner
`embedEvenSite (blockCoarseSite x)` to `x` inside the local `2^4` block of `x` along axes
`0 → 1 → 2 → 3`. -/
def blockCornerHolonomy {N : ℕ} {M : Fin 4 → ℕ}
    (U : GaugeConfig N (fun α => 2 * M α))
    (x : Site4D (fun α => 2 * M α)) : SUN N :=
  let z₀ : Site4D (fun α => 2 * M α) := embedEvenSite (blockCoarseSite x)
  let z₁ : Site4D (fun α => 2 * M α) := Function.update z₀ 0 (x 0)
  let z₂ : Site4D (fun α => 2 * M α) := Function.update z₁ 1 (x 1)
  let z₃ : Site4D (fun α => 2 * M α) := Function.update z₂ 2 (x 2)
  (if (x 0).val % 2 = 1 then U (z₀, 0) else 1) *
  (if (x 1).val % 2 = 1 then U (z₁, 1) else 1) *
  (if (x 2).val % 2 = 1 then U (z₂, 2) else 1) *
  (if (x 3).val % 2 = 1 then U (z₃, 3) else 1)

/-- Balaban `2^4`-block axial gauge-fixed configuration `gaugeTransform (blockCornerHolonomy U) U`,
trivializing all `15 ∏_α M_α` intra-block spanning-tree links to `1 ∈ SU(N)` while leaving every
even-sublattice vertex gauge frame untouched (`blockCornerHolonomy U (embedEvenSite y) = 1`). -/
def blockAxialGaugeFix {N : ℕ} {M : Fin 4 → ℕ}
    (U : GaugeConfig N (fun α => 2 * M α)) : GaugeConfig N (fun α => 2 * M α) :=
  gaugeTransform (blockCornerHolonomy U) U

/-- Piecewise-constant prolongation of a coarse-lattice gauge function `γ : Site4D M → G` to every
`2^4` hypercube block on `Site4D (fun α => 2 * M α)`. -/
def prolongCoarseGauge {G : Type*} {M : Fin 4 → ℕ}
    (γ : Site4D M → G) : Site4D (fun α => 2 * M α) → G :=
  fun x => γ (blockCoarseSite x)

/-- Canonical block-axial coarse-to-fine gauge field prolongation
`GaugeConfig N M → GaugeConfig N (fun α => 2 * M α)`: assigns `1 ∈ SU(N)` to every intra-block
step `(x μ).val % 2 = 0` and `V (blockCoarseSite x, μ)` to every inter-block boundary step
`(x μ).val % 2 = 1`. -/
def prolongCoarseConfig {N : ℕ} {M : Fin 4 → ℕ}
    (V : GaugeConfig N M) : GaugeConfig N (fun α => 2 * M α) :=
  fun e => if (e.1 e.2).val % 2 = 1 then V (blockCoarseSite e.1, e.2) else 1

/-- `k`-step dyadic coarse-to-fine prolongation `GaugeConfig N M → GaugeConfig N (dyadicLattice k M)`
iterating `prolongCoarseConfig` across `k` successive `2×` lattice refinements. -/
def prolongDyadicConfig {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ}, GaugeConfig N M → GaugeConfig N (dyadicLattice k M)
  | 0, M, V =>
      fun e => V (fun α => (((e.1 α).val : ℕ) : ZMod (M α)), e.2)
  | k + 1, M, V =>
      let Vk : GaugeConfig N (fun α => 2 * dyadicLattice k M α) :=
        prolongCoarseConfig (M := dyadicLattice k M) (prolongDyadicConfig k V)
      fun e => Vk (fun α => (((e.1 α).val : ℕ) : ZMod (2 * dyadicLattice k M α)), e.2)

private def blockParity_s1 {M : Fin 4 → ℕ}
    (x : Site4D (fun α => 2 * M α)) : Fin 4 → Fin 2 :=
  fun α => ⟨(x α).val % 2, Nat.mod_lt _ (by decide)⟩

private def mkFineSite_s1 {M : Fin 4 → ℕ}
    (qr : Site4D M × (Fin 4 → Fin 2)) : Site4D (fun α => 2 * M α) :=
  fun α => ((2 * (qr.1 α).val + (qr.2 α).val : ℕ) : ZMod (2 * M α))

private theorem mkFineSite_val_s1 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (r : Fin 4 → Fin 2) (α : Fin 4) :
    (mkFineSite_s1 (y, r) α).val = 2 * (y α).val + (r α).val := by
  have hy : (y α).val < M α := (y α).val_lt
  have hr : (r α).val < 2 := (r α).isLt
  unfold mkFineSite_s1
  dsimp only
  exact ZMod.val_natCast_of_lt (by omega)

private theorem blockCoarseSite_val_s1 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (α : Fin 4) :
    (blockCoarseSite x α).val = (x α).val / 2 := by
  have hx : (x α).val < 2 * M α := (x α).val_lt
  unfold blockCoarseSite
  exact ZMod.val_natCast_of_lt (by omega)

private theorem embedEvenSite_val_s1 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (α : Fin 4) :
    (embedEvenSite y α).val = 2 * (y α).val := by
  have hy : (y α).val < M α := (y α).val_lt
  unfold embedEvenSite
  dsimp only
  exact ZMod.val_natCast_of_lt (by omega)

private theorem embedEvenSite_blockCoarseSite_val_s1 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (α : Fin 4) :
    (embedEvenSite (blockCoarseSite x) α).val = 2 * ((x α).val / 2) := by
  rw [embedEvenSite_val_s1, blockCoarseSite_val_s1]

private def blockSiteEquiv_s1 (M : Fin 4 → ℕ) [∀ α, NeZero (M α)] :
    (Site4D M × (Fin 4 → Fin 2)) ≃ Site4D (fun α => 2 * M α) where
  toFun := mkFineSite_s1
  invFun x := (blockCoarseSite x, blockParity_s1 x)
  left_inv := fun ⟨y, r⟩ => by
    refine Prod.ext (funext fun α => ?_) (funext fun α => ?_)
    · dsimp only
      apply ZMod.val_injective
      rw [blockCoarseSite_val_s1, mkFineSite_val_s1]
      have hr : (r α).val < 2 := (r α).isLt
      omega
    · apply Fin.ext
      dsimp only [blockParity_s1]
      rw [mkFineSite_val_s1]
      have hr : (r α).val < 2 := (r α).isLt
      omega
  right_inv := fun x => by
    funext α
    apply ZMod.val_injective
    rw [mkFineSite_val_s1, blockCoarseSite_val_s1]
    dsimp only [blockParity_s1]
    omega

private theorem blockCoarseSite_embedEvenSite_s1 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) :
    blockCoarseSite (embedEvenSite y) = y := by
  funext α
  apply ZMod.val_injective
  rw [blockCoarseSite_val_s1, embedEvenSite_val_s1]
  omega

private theorem coord_eq_embedEven_of_even_s1 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (α : Fin 4) (h0 : (x α).val % 2 = 0) :
    x α = embedEvenSite (blockCoarseSite x) α := by
  apply ZMod.val_injective
  rw [embedEvenSite_blockCoarseSite_val_s1]
  omega

private theorem coord_eq_embedEven_add_one_of_odd_s1 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (α : Fin 4) (h1 : (x α).val % 2 = 1) :
    x α = embedEvenSite (blockCoarseSite x) α + 1 := by
  have hx : (x α).val < 2 * M α := (x α).val_lt
  have h2lt : 2 * ((x α).val / 2) + 1 < 2 * M α := by omega
  have hcast :
      embedEvenSite (blockCoarseSite x) α + 1 =
        (((embedEvenSite (blockCoarseSite x) α).val + 1 : ℕ) : ZMod (2 * M α)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  apply ZMod.val_injective
  dsimp only
  rw [hcast, embedEvenSite_blockCoarseSite_val_s1, ZMod.val_natCast_of_lt h2lt]
  omega

private theorem shiftSite_val_of_even_s1 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (μ : Fin 4) (h0 : (x μ).val % 2 = 0) :
    (shiftSite x μ μ).val = (x μ).val + 1 := by
  have hx : (x μ).val < 2 * M μ := (x μ).val_lt
  unfold shiftSite
  rw [Function.update_self]
  have hcast : x μ + 1 = (((x μ).val + 1 : ℕ) : ZMod (2 * M μ)) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [hcast, ZMod.val_natCast_of_lt (by omega)]

private theorem blockCoarseSite_shiftSite_of_even_s1 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (μ : Fin 4) (h0 : (x μ).val % 2 = 0) :
    blockCoarseSite (shiftSite x μ) = blockCoarseSite x := by
  funext α
  apply ZMod.val_injective
  rw [blockCoarseSite_val_s1, blockCoarseSite_val_s1]
  by_cases hα : α = μ
  · subst hα
    rw [shiftSite_val_of_even_s1 x α h0]
    omega
  · unfold shiftSite
    rw [Function.update_of_ne hα]

private theorem blockCoarseSite_shiftSite_of_odd_s1 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (μ : Fin 4) (h1 : (x μ).val % 2 = 1) :
    blockCoarseSite (shiftSite x μ) = shiftSite (blockCoarseSite x) μ := by
  funext α
  by_cases hα : α = μ
  · subst hα
    unfold shiftSite
    rw [Function.update_self]
    have hx : (x α).val < 2 * M α := (x α).val_lt
    by_cases hwrap : (x α).val / 2 + 1 = M α
    · have hx_val : (x α).val + 1 = 2 * M α := by omega
      have hfine0 : x α + 1 = 0 := by
        have hc : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (2 * M α)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [hc, hx_val, ZMod.natCast_self]
      have hcoarse0 : blockCoarseSite x α + 1 = 0 := by
        have hc : blockCoarseSite x α + 1 =
            (((blockCoarseSite x α).val + 1 : ℕ) : ZMod (M α)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [hc, blockCoarseSite_val_s1, hwrap, ZMod.natCast_self]
      rw [hcoarse0]
      unfold blockCoarseSite
      simp [Function.update_self, hfine0]
    · have hlt_M : (x α).val / 2 + 1 < M α := by omega
      have hlt_2M : (x α).val + 1 < 2 * M α := by omega
      apply ZMod.val_injective
      rw [blockCoarseSite_val_s1, Function.update_self]
      have hcf : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (2 * M α)) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      have hcc : blockCoarseSite x α + 1 =
          (((blockCoarseSite x α).val + 1 : ℕ) : ZMod (M α)) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hcf, hcc, ZMod.val_natCast_of_lt hlt_2M, blockCoarseSite_val_s1,
        ZMod.val_natCast_of_lt hlt_M]
      omega
  · unfold shiftSite
    rw [Function.update_of_ne hα]
    unfold blockCoarseSite
    simp [Function.update_of_ne hα]

private theorem shiftSite_parity_flip_s1 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (μ : Fin 4) :
    (shiftSite x μ μ).val % 2 = 1 - (x μ).val % 2 := by
  have hx : (x μ).val < 2 * M μ := (x μ).val_lt
  by_cases h0 : (x μ).val % 2 = 0
  · rw [shiftSite_val_of_even_s1 x μ h0]
    omega
  · have h1 : (x μ).val % 2 = 1 := by omega
    by_cases hwrap : (x μ).val + 1 = 2 * M μ
    · unfold shiftSite
      rw [Function.update_self]
      have hc : x μ + 1 = (((x μ).val + 1 : ℕ) : ZMod (2 * M μ)) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hc, hwrap, ZMod.natCast_self, ZMod.val_zero, h1]
    · unfold shiftSite
      rw [Function.update_self]
      have hc : x μ + 1 = (((x μ).val + 1 : ℕ) : ZMod (2 * M μ)) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast_of_lt (by omega)]
      omega

private theorem blockCornerHolonomy_embedEvenSite_s1 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (U : GaugeConfig N (fun α => 2 * M α)) (y : Site4D M) :
    blockCornerHolonomy U (embedEvenSite y) = 1 := by
  have hmod : ∀ α : Fin 4, (embedEvenSite y α).val % 2 = 0 := fun α => by
    rw [embedEvenSite_val_s1]; omega
  unfold blockCornerHolonomy
  simp [hmod]

private theorem blockCornerHolonomy_gaugeTransform_s1 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)]
    (γ : Site4D (fun α => 2 * M α) → SUN N)
    (U : GaugeConfig N (fun α => 2 * M α))
    (x : Site4D (fun α => 2 * M α)) :
    blockCornerHolonomy (gaugeTransform γ U) x =
      γ (embedEvenSite (blockCoarseSite x)) * blockCornerHolonomy U x * (γ x)⁻¹ := by
  let z₀ : Site4D (fun α => 2 * M α) := embedEvenSite (blockCoarseSite x)
  let z₁ : Site4D (fun α => 2 * M α) := Function.update z₀ 0 (x 0)
  let z₂ : Site4D (fun α => 2 * M α) := Function.update z₁ 1 (x 1)
  let z₃ : Site4D (fun α => 2 * M α) := Function.update z₂ 2 (x 2)
  let z₄ : Site4D (fun α => 2 * M α) := Function.update z₃ 3 (x 3)
  have hz₄ : z₄ = x := by
    funext α
    have hc : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
    rcases hc with rfl | rfl | rfl | rfl <;>
      simp [z₄, z₃, z₂, z₁]
  have hstep :
      ∀ (z z' : Site4D (fun α => 2 * M α)) (α : Fin 4),
        z α = z₀ α → z' = Function.update z α (x α) →
        (if (x α).val % 2 = 1 then gaugeTransform γ U (z, α) else 1) =
          γ z * (if (x α).val % 2 = 1 then U (z, α) else 1) * (γ z')⁻¹ := by
    intro z z' α hzα hz'
    by_cases h1 : (x α).val % 2 = 1
    · simp only [h1, ↓reduceIte]
      have hxα : x α = z α + 1 := by
        rw [hzα]
        exact coord_eq_embedEven_add_one_of_odd_s1 x α h1
      have hsh : shiftSite z α = z' := by
        rw [hz', hxα]; rfl
      unfold gaugeTransform
      dsimp only
      rw [hsh]
    · have h0 : (x α).val % 2 = 0 := by omega
      simp only [h1, ↓reduceIte]
      have hxα : x α = z α := by
        rw [hzα]
        exact coord_eq_embedEven_of_even_s1 x α h0
      have hzz' : z' = z := by
        rw [hz', hxα, Function.update_eq_self]
      rw [hzz']
      group
  have hs0 :
      (if (x 0).val % 2 = 1 then gaugeTransform γ U (z₀, 0) else 1) =
        γ z₀ * (if (x 0).val % 2 = 1 then U (z₀, 0) else 1) * (γ z₁)⁻¹ :=
    hstep z₀ z₁ 0 rfl rfl
  have hs1 :
      (if (x 1).val % 2 = 1 then gaugeTransform γ U (z₁, 1) else 1) =
        γ z₁ * (if (x 1).val % 2 = 1 then U (z₁, 1) else 1) * (γ z₂)⁻¹ :=
    hstep z₁ z₂ 1 (by simp [z₁]) rfl
  have hs2 :
      (if (x 2).val % 2 = 1 then gaugeTransform γ U (z₂, 2) else 1) =
        γ z₂ * (if (x 2).val % 2 = 1 then U (z₂, 2) else 1) * (γ z₃)⁻¹ :=
    hstep z₂ z₃ 2 (by simp [z₂, z₁]) rfl
  have hs3 :
      (if (x 3).val % 2 = 1 then gaugeTransform γ U (z₃, 3) else 1) =
        γ z₃ * (if (x 3).val % 2 = 1 then U (z₃, 3) else 1) * (γ z₄)⁻¹ :=
    hstep z₃ z₄ 3 (by simp [z₃, z₂, z₁]) rfl
  change (if (x 0).val % 2 = 1 then gaugeTransform γ U (z₀, 0) else 1) *
      (if (x 1).val % 2 = 1 then gaugeTransform γ U (z₁, 1) else 1) *
      (if (x 2).val % 2 = 1 then gaugeTransform γ U (z₂, 2) else 1) *
      (if (x 3).val % 2 = 1 then gaugeTransform γ U (z₃, 3) else 1) =
    γ z₀ * blockCornerHolonomy U x * (γ x)⁻¹
  rw [hs0, hs1, hs2, hs3, hz₄]
  unfold blockCornerHolonomy
  dsimp only [z₃, z₂, z₁, z₀]
  group

private theorem blockAxialGaugeFix_gaugeTransform_s1 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)]
    (γ : Site4D (fun α => 2 * M α) → SUN N)
    (U : GaugeConfig N (fun α => 2 * M α)) :
    blockAxialGaugeFix (gaugeTransform γ U) =
      gaugeTransform (prolongCoarseGauge (fun y => γ (embedEvenSite y)))
        (blockAxialGaugeFix U) := by
  funext ⟨x, μ⟩
  change blockCornerHolonomy (gaugeTransform γ U) x *
      (gaugeTransform γ U (x, μ)) *
      (blockCornerHolonomy (gaugeTransform γ U) (shiftSite x μ))⁻¹ =
    γ (embedEvenSite (blockCoarseSite x)) *
      (blockCornerHolonomy U x * U (x, μ) * (blockCornerHolonomy U (shiftSite x μ))⁻¹) *
      (γ (embedEvenSite (blockCoarseSite (shiftSite x μ))))⁻¹
  rw [blockCornerHolonomy_gaugeTransform_s1 γ U x,
    blockCornerHolonomy_gaugeTransform_s1 γ U (shiftSite x μ)]
  unfold gaugeTransform
  dsimp only
  group

private theorem isBlockTreeLink_iff_s1 {M : Fin 4 → ℕ}
    (e : Link4D (fun α => 2 * M α)) :
    isBlockTreeLink e = true ↔
      (e.1 e.2).val % 2 = 0 ∧ ∀ α : Fin 4, e.2 < α → (e.1 α).val % 2 = 0 := by
  unfold isBlockTreeLink
  simp

private theorem blockAxialGaugeFix_eq_one_of_isBlockTreeLink_s1 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α))
    {e : Link4D (fun α => 2 * M α)} (he : isBlockTreeLink e = true) :
    blockAxialGaugeFix U e = 1 := by
  rcases e with ⟨x, μ⟩
  rcases (isBlockTreeLink_iff_s1 (x, μ)).mp he with ⟨hμ0, hgt⟩
  dsimp only at hμ0 hgt
  have hc_eq : blockCoarseSite (shiftSite x μ) = blockCoarseSite x :=
    blockCoarseSite_shiftSite_of_even_s1 x μ hμ0
  have hsh_mod : (shiftSite x μ μ).val % 2 = 1 := by
    rw [shiftSite_parity_flip_s1 x μ, hμ0]
  have hsh_ne : ∀ α : Fin 4, α ≠ μ → shiftSite x μ α = x α := fun α hα => by
    unfold shiftSite; exact Function.update_of_ne hα _ _
  let z₀ : Site4D (fun α => 2 * M α) := embedEvenSite (blockCoarseSite x)
  have hsame : ∀ α : Fin 4, μ ≤ α → x α = z₀ α := by
    intro α hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq]; exact coord_eq_embedEven_of_even_s1 x μ hμ0
    · exact coord_eq_embedEven_of_even_s1 x α (hgt α hlt)
  have hhol_sh : blockCornerHolonomy U (shiftSite x μ) = blockCornerHolonomy U x * U (x, μ) := by
    have hcases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
    rcases hcases with rfl | rfl | rfl | rfl
    · have hx : x = z₀ := funext fun α => hsame α (Fin.zero_le α)
      have hm1 : (x 1).val % 2 = 0 := hgt 1 (by decide)
      have hm2 : (x 2).val % 2 = 0 := hgt 2 (by decide)
      have hm3 : (x 3).val % 2 = 0 := hgt 3 (by decide)
      unfold blockCornerHolonomy
      dsimp only
      rw [hc_eq]
      simp only [hsh_mod, hμ0, Nat.zero_ne_one, ↓reduceIte,
        hsh_ne 1 (by decide), hsh_ne 2 (by decide), hsh_ne 3 (by decide),
        hm1, hm2, hm3, mul_one, one_mul]
      dsimp only [z₀] at hx
      rw [hx, blockCoarseSite_embedEvenSite_s1]
    · have hz₁_eq : Function.update z₀ 0 (x 0) = x := by
        funext α
        have hc : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
        rcases hc with rfl | rfl | rfl | rfl
        · simp
        · rw [Function.update_of_ne (by decide), (hsame 1 le_rfl).symm]
        · rw [Function.update_of_ne (by decide), (hsame 2 (by decide)).symm]
        · rw [Function.update_of_ne (by decide), (hsame 3 (by decide)).symm]
      have hm2 : (x 2).val % 2 = 0 := hgt 2 (by decide)
      have hm3 : (x 3).val % 2 = 0 := hgt 3 (by decide)
      unfold blockCornerHolonomy
      dsimp only
      rw [hc_eq]
      simp only [hsh_ne 0 (by decide), hsh_mod, hμ0, Nat.zero_ne_one, ↓reduceIte,
        hsh_ne 2 (by decide), hsh_ne 3 (by decide), hm2, hm3, mul_one]
      dsimp only [z₀] at hz₁_eq
      rw [hz₁_eq]
    · have hz₂_eq : Function.update (Function.update z₀ 0 (x 0)) 1 (x 1) = x := by
        funext α
        have hc : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
        rcases hc with rfl | rfl | rfl | rfl
        · simp
        · simp
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            (hsame 2 le_rfl).symm]
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            (hsame 3 (by decide)).symm]
      have hm3 : (x 3).val % 2 = 0 := hgt 3 (by decide)
      unfold blockCornerHolonomy
      dsimp only
      rw [hc_eq]
      simp only [hsh_ne 0 (by decide), hsh_ne 1 (by decide),
        hsh_mod, hμ0, Nat.zero_ne_one, ↓reduceIte,
        hsh_ne 3 (by decide), hm3, mul_one]
      dsimp only [z₀] at hz₂_eq
      rw [hz₂_eq]
    · have hz₃_eq :
          Function.update (Function.update (Function.update z₀ 0 (x 0)) 1 (x 1)) 2 (x 2) = x := by
        funext α
        have hc : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
        rcases hc with rfl | rfl | rfl | rfl
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self]
        · rw [Function.update_of_ne (by decide), Function.update_self]
        · simp
        · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_of_ne (by decide), (hsame 3 le_rfl).symm]
      unfold blockCornerHolonomy
      dsimp only
      rw [hc_eq]
      simp only [hsh_ne 0 (by decide), hsh_ne 1 (by decide), hsh_ne 2 (by decide),
        hsh_mod, hμ0, Nat.zero_ne_one, ↓reduceIte, mul_one]
      dsimp only [z₀] at hz₃_eq
      rw [hz₃_eq]
  unfold blockAxialGaugeFix gaugeTransform
  dsimp only
  rw [hhol_sh]
  group

private theorem card_isBlockTreeLink_eq_s1 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ((Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
        (fun e => isBlockTreeLink e = true)).card =
      15 * ∏ α : Fin 4, M α := by
  let P : ((Fin 4 → Fin 2) × Fin 4) → Bool :=
    fun rμ => ((rμ.1 rμ.2).val == 0) && decide (∀ α : Fin 4, rμ.2 < α → (rμ.1 α).val = 0)
  have hP15 : ((Finset.univ : Finset ((Fin 4 → Fin 2) × Fin 4)).filter (fun q => P q = true)).card = 15 := by
    decide
  let linkEquiv : (Site4D M × ((Fin 4 → Fin 2) × Fin 4)) ≃ Link4D (fun α => 2 * M α) :=
    ((Equiv.prodAssoc (Site4D M) (Fin 4 → Fin 2) (Fin 4)).symm).trans
      (Equiv.prodCongr (blockSiteEquiv_s1 M) (Equiv.refl (Fin 4)))
  have hpred : ∀ w : Site4D M × ((Fin 4 → Fin 2) × Fin 4),
      isBlockTreeLink (linkEquiv w) = P w.2 := by
    rintro ⟨y, ⟨r, μ⟩⟩
    dsimp only [linkEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.prodAssoc]
    change isBlockTreeLink (mkFineSite_s1 (y, r), μ) = P (r, μ)
    unfold isBlockTreeLink P
    dsimp only
    have hmod : ∀ α : Fin 4, (mkFineSite_s1 (y, r) α).val % 2 = (r α).val := fun α => by
      rw [mkFineSite_val_s1]
      have hr : (r α).val < 2 := (r α).isLt
      omega
    simp_rw [hmod]
  let S_prod : Finset (Site4D M × ((Fin 4 → Fin 2) × Fin 4)) :=
    (Finset.univ : Finset (Site4D M)) ×ˢ
      ((Finset.univ : Finset ((Fin 4 → Fin 2) × Fin 4)).filter (fun q => P q = true))
  have himg :
      S_prod.map linkEquiv.toEmbedding =
        (Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
          (fun e => isBlockTreeLink e = true) := by
    ext e
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
      true_and, S_prod, Finset.mem_product]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [hpred w]
    · intro he
      refine ⟨linkEquiv.symm e, ?_, linkEquiv.apply_symm_apply e⟩
      rw [← hpred (linkEquiv.symm e), linkEquiv.apply_symm_apply]
      exact he
  have hcard_M : (Finset.univ : Finset (Site4D M)).card = ∏ α : Fin 4, M α := by
    rw [Finset.card_univ, Fintype.card_pi]
    exact Finset.prod_congr rfl fun α _ => ZMod.card (M α)
  rw [← himg, Finset.card_map, Finset.card_product, hcard_M, hP15, mul_comm]

private theorem axisLineHolonomy_gaugeTransform_general_s1 {N : ℕ} {L : Fin 4 → ℕ}
    (γ : Site4D L → SUN N) (U : GaugeConfig N L)
    (μ : Fin 4) (x : Site4D L) :
    ∀ n : ℕ,
      axisLineHolonomy μ x (gaugeTransform γ U) n =
        γ x * axisLineHolonomy μ x U n * (γ (Function.update x μ (x μ + (n : ZMod (L μ)))))⁻¹
  | 0 => by
      simp only [axisLineHolonomy, Nat.cast_zero, add_zero, Function.update_eq_self]
      group
  | n + 1 => by
      simp only [axisLineHolonomy]
      rw [axisLineHolonomy_gaugeTransform_general_s1 γ U μ x n]
      unfold gaugeTransform shiftSite
      dsimp only
      have hupd :
          Function.update (Function.update x μ (x μ + (n : ZMod (L μ)))) μ
              (Function.update x μ (x μ + (n : ZMod (L μ))) μ + 1) =
            Function.update x μ (x μ + ((n + 1 : ℕ) : ZMod (L μ))) := by
        rw [Function.update_self, Function.update_idem, Nat.cast_add, Nat.cast_one, add_assoc]
      rw [hupd]
      group

private theorem update_embedEvenSite_add_two_mul_s1 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ : Fin 4) (n : ℕ) :
    Function.update (embedEvenSite y) μ
        (embedEvenSite y μ + ((2 * n : ℕ) : ZMod (2 * M μ))) =
      embedEvenSite (Function.update y μ (y μ + (n : ZMod (M μ)))) := by
  funext α
  by_cases hα : α = μ
  · subst hα
    rw [Function.update_self]
    unfold embedEvenSite
    rw [Function.update_self]
    have hmod : (y α + (n : ZMod (M α))).val = ((y α).val + n) % M α := by
      have hc : y α + (n : ZMod (M α)) = (((y α).val + n : ℕ) : ZMod (M α)) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    rw [hmod]
    have hdiv_eq :
        2 * ((y α).val + n) =
          2 * M α * (((y α).val + n) / M α) + 2 * (((y α).val + n) % M α) := by
      calc 2 * ((y α).val + n)
          = 2 * (M α * (((y α).val + n) / M α) + ((y α).val + n) % M α) := by
              rw [Nat.div_add_mod]
        _ = 2 * M α * (((y α).val + n) / M α) + 2 * (((y α).val + n) % M α) := by ring
    calc ((2 * (y α).val : ℕ) : ZMod (2 * M α)) + ((2 * n : ℕ) : ZMod (2 * M α))
        = ((2 * ((y α).val + n) : ℕ) : ZMod (2 * M α)) := by
            push_cast; ring
      _ = ((2 * (((y α).val + n) % M α) : ℕ) : ZMod (2 * M α)) := by
            rw [hdiv_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  · rw [Function.update_of_ne hα]
    unfold embedEvenSite
    rw [Function.update_of_ne hα]

private theorem axisLineHolonomy_two_mul_blockAxialGaugeFix_s1 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α))
    (μ : Fin 4) (y : Site4D M) (n : ℕ) :
    axisLineHolonomy μ (embedEvenSite y) (blockAxialGaugeFix U) (2 * n) =
      axisLineHolonomy μ (embedEvenSite y) U (2 * n) := by
  unfold blockAxialGaugeFix
  rw [axisLineHolonomy_gaugeTransform_general_s1 (blockCornerHolonomy U) U μ (embedEvenSite y) (2 * n),
    update_embedEvenSite_add_two_mul_s1 y μ n,
    blockCornerHolonomy_embedEvenSite_s1 U y,
    blockCornerHolonomy_embedEvenSite_s1 U (Function.update y μ (y μ + (n : ZMod (M μ))))]
  group

private theorem prolongCoarseConfig_gaugeTransform_s1 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)]
    (γ : Site4D M → SUN N) (V : GaugeConfig N M) :
    prolongCoarseConfig (gaugeTransform γ V) =
      gaugeTransform (prolongCoarseGauge γ) (prolongCoarseConfig V) := by
  funext ⟨x, μ⟩
  unfold prolongCoarseConfig gaugeTransform prolongCoarseGauge
  dsimp only
  by_cases h1 : (x μ).val % 2 = 1
  · simp only [h1, ↓reduceIte]
    rw [blockCoarseSite_shiftSite_of_odd_s1 x μ h1]
  · have h0 : (x μ).val % 2 = 0 := by omega
    simp only [h1, ↓reduceIte]
    rw [blockCoarseSite_shiftSite_of_even_s1 x μ h0]
    group

private theorem blockCornerHolonomy_prolongCoarseConfig_s1 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (V : GaugeConfig N M) (x : Site4D (fun α => 2 * M α)) :
    blockCornerHolonomy (prolongCoarseConfig V) x = 1 := by
  let z₀ : Site4D (fun α => 2 * M α) := embedEvenSite (blockCoarseSite x)
  let z₁ : Site4D (fun α => 2 * M α) := Function.update z₀ 0 (x 0)
  let z₂ : Site4D (fun α => 2 * M α) := Function.update z₁ 1 (x 1)
  let z₃ : Site4D (fun α => 2 * M α) := Function.update z₂ 2 (x 2)
  have hz0 : (z₀ 0).val % 2 = 0 := by
    dsimp only [z₀]; rw [embedEvenSite_val_s1]; omega
  have hz1 : (z₁ 1).val % 2 = 0 := by
    dsimp only [z₁, z₀]; rw [Function.update_of_ne (by decide), embedEvenSite_val_s1]; omega
  have hz2 : (z₂ 2).val % 2 = 0 := by
    dsimp only [z₂, z₁, z₀]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      embedEvenSite_val_s1]
    omega
  have hz3 : (z₃ 3).val % 2 = 0 := by
    dsimp only [z₃, z₂, z₁, z₀]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), embedEvenSite_val_s1]
    omega
  dsimp only [z₃, z₂, z₁, z₀] at hz0 hz1 hz2 hz3
  unfold blockCornerHolonomy prolongCoarseConfig
  dsimp only
  simp only [hz0, hz1, hz2, hz3, Nat.zero_ne_one, ↓reduceIte, ite_self, mul_one]

private theorem blockAxialGaugeFix_prolongCoarseConfig_s1 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (V : GaugeConfig N M) :
    blockAxialGaugeFix (prolongCoarseConfig V) = prolongCoarseConfig V := by
  funext ⟨x, μ⟩
  unfold blockAxialGaugeFix gaugeTransform
  dsimp only
  rw [blockCornerHolonomy_prolongCoarseConfig_s1 V x,
    blockCornerHolonomy_prolongCoarseConfig_s1 V (shiftSite x μ)]
  group

private theorem shiftSiteN_eq_update_add_s1 {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) :
    ∀ m : ℕ, shiftSiteN x μ m = Function.update x μ (x μ + (m : ZMod (L μ)))
  | 0 => by simp [shiftSiteN]
  | m + 1 => by
      rw [shiftSiteN, shiftSiteN_eq_update_add_s1 x μ m]
      unfold shiftSite
      rw [Function.update_self, Function.update_idem, Nat.cast_add, Nat.cast_one, add_assoc]

private theorem lineHolonomy_eq_axisLineHolonomy_s1 {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) (U : GaugeConfig N L) :
    ∀ m : ℕ, lineHolonomy x μ m U = axisLineHolonomy μ x U m
  | 0 => rfl
  | m + 1 => by
      change lineHolonomy x μ m U * U (shiftSiteN x μ m, μ) =
        axisLineHolonomy μ x U m * U (Function.update x μ (x μ + (m : ZMod (L μ))), μ)
      rw [lineHolonomy_eq_axisLineHolonomy_s1 x μ U m, shiftSiteN_eq_update_add_s1]

private theorem axisLineHolonomy_two_mul_prolongCoarseConfig_s1 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (V : GaugeConfig N M) (μ : Fin 4) (y : Site4D M) :
    ∀ n : ℕ,
      axisLineHolonomy μ (embedEvenSite y) (prolongCoarseConfig V) (2 * n) =
        axisLineHolonomy μ y V n
  | 0 => rfl
  | n + 1 => by
      have h2n : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [h2n, axisLineHolonomy, axisLineHolonomy,
        axisLineHolonomy_two_mul_prolongCoarseConfig_s1 V μ y n]
      let y_n : Site4D M := Function.update y μ (y μ + (n : ZMod (M μ)))
      have hev :
          Function.update (embedEvenSite y) μ
              (embedEvenSite y μ + ((2 * n : ℕ) : ZMod (2 * M μ))) =
            embedEvenSite y_n :=
        update_embedEvenSite_add_two_mul_s1 y μ n
      have hodd :
          Function.update (embedEvenSite y) μ
              (embedEvenSite y μ + ((2 * n + 1 : ℕ) : ZMod (2 * M μ))) =
            shiftSite (embedEvenSite y_n) μ := by
        calc Function.update (embedEvenSite y) μ
              (embedEvenSite y μ + ((2 * n + 1 : ℕ) : ZMod (2 * M μ)))
            = shiftSite
                (Function.update (embedEvenSite y) μ
                  (embedEvenSite y μ + ((2 * n : ℕ) : ZMod (2 * M μ)))) μ := by
                unfold shiftSite
                rw [Function.update_self, Function.update_idem, Nat.cast_add, Nat.cast_one,
                  add_assoc]
          _ = shiftSite (embedEvenSite y_n) μ := by rw [hev]
      rw [hev, hodd]
      have hm0 : (embedEvenSite y_n μ).val % 2 = 0 := by
        rw [embedEvenSite_val_s1]; omega
      have hm1 : (shiftSite (embedEvenSite y_n) μ μ).val % 2 = 1 := by
        rw [shiftSite_parity_flip_s1 (embedEvenSite y_n) μ, hm0]
      have hc1 : blockCoarseSite (shiftSite (embedEvenSite y_n) μ) = y_n := by
        rw [blockCoarseSite_shiftSite_of_even_s1 (embedEvenSite y_n) μ hm0,
          blockCoarseSite_embedEvenSite_s1]
      have hl0 : prolongCoarseConfig V (embedEvenSite y_n, μ) = 1 := by
        unfold prolongCoarseConfig; simp [hm0]
      have hl1 : prolongCoarseConfig V (shiftSite (embedEvenSite y_n) μ, μ) = V (y_n, μ) := by
        unfold prolongCoarseConfig; simp [hm1, hc1]
      rw [hl0, hl1, mul_one]
      rfl

private theorem prolongCoarseConfig_toronFlatConfig_s1 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (W : Fin 4 → SUN N) :
    prolongCoarseConfig (M := M) (toronFlatConfig W) =
      toronFlatConfig (L := fun α => 2 * M α) W := by
  funext ⟨x, μ⟩
  unfold prolongCoarseConfig toronFlatConfig
  dsimp only
  have hx : (x μ).val < 2 * M μ := (x μ).val_lt
  rw [blockCoarseSite_val_s1]
  by_cases h1 : (x μ).val % 2 = 1
  · simp only [h1, ↓reduceIte]
    by_cases hw : (x μ).val / 2 + 1 = M μ
    · have hfw : (x μ).val + 1 = 2 * M μ := by omega
      simp [hw, hfw]
    · have hfnw : (x μ).val + 1 ≠ 2 * M μ := by omega
      simp [hw, hfnw]
  · have hfnw : (x μ).val + 1 ≠ 2 * M μ := by omega
    simp [h1, hfnw]

private theorem plaquetteHolonomy_prolongCoarseConfig_s1 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (V : GaugeConfig N M)
    (y : Site4D M) (r : Fin 4 → Fin 2) {μ ν : Fin 4} (hμν : μ < ν) :
    plaquetteHolonomy (prolongCoarseConfig V)
        ⟨(mkFineSite_s1 (y, r), μ, ν), hμν⟩ =
      if (r μ).val = 1 ∧ (r ν).val = 1 then
        plaquetteHolonomy V ⟨(y, μ, ν), hμν⟩
      else 1 := by
  have hne : μ ≠ ν := ne_of_lt hμν
  let x := mkFineSite_s1 (y, r)
  have hcy : blockCoarseSite x = y := by
    funext α; dsimp only [x]; apply ZMod.val_injective
    rw [blockCoarseSite_val_s1, mkFineSite_val_s1]
    have := (r α).isLt; omega
  have hmod : ∀ α : Fin 4, (x α).val % 2 = (r α).val := fun α => by
    dsimp only [x]; rw [mkFineSite_val_s1]
    have hr : (r α).val < 2 := (r α).isLt; omega
  have hrμ_cases : (r μ).val = 0 ∨ (r μ).val = 1 := by
    have := (r μ).isLt; omega
  have hrν_cases : (r ν).val = 0 ∨ (r ν).val = 1 := by
    have := (r ν).isLt; omega
  unfold plaquetteHolonomy prolongCoarseConfig
  dsimp only
  have hsh_μ_ν : (shiftSite x μ ν).val % 2 = (r ν).val := by
    unfold shiftSite; rw [Function.update_of_ne hne.symm]; exact hmod ν
  have hsh_ν_μ : (shiftSite x ν μ).val % 2 = (r μ).val := by
    unfold shiftSite; rw [Function.update_of_ne hne]; exact hmod μ
  rw [hmod μ, hmod ν, hsh_μ_ν, hsh_ν_μ, hcy]
  rcases hrμ_cases with hμ0 | hμ1 <;> rcases hrν_cases with hν0 | hν1
  · simp [hμ0, hν0]
  · have hc_μ : blockCoarseSite (shiftSite (mkFineSite_s1 (y, r)) μ) = y := by
      change blockCoarseSite (shiftSite x μ) = y
      rw [blockCoarseSite_shiftSite_of_even_s1 x μ (by rw [hmod μ]; exact hμ0), hcy]
    simp [hμ0, hν1, hc_μ]
  · have hc_ν : blockCoarseSite (shiftSite (mkFineSite_s1 (y, r)) ν) = y := by
      change blockCoarseSite (shiftSite x ν) = y
      rw [blockCoarseSite_shiftSite_of_even_s1 x ν (by rw [hmod ν]; exact hν0), hcy]
    simp [hμ1, hν0, hc_ν]
  · have hc_μ : blockCoarseSite (shiftSite (mkFineSite_s1 (y, r)) μ) = shiftSite y μ := by
      change blockCoarseSite (shiftSite x μ) = shiftSite y μ
      rw [blockCoarseSite_shiftSite_of_odd_s1 x μ (by rw [hmod μ]; exact hμ1), hcy]
    have hc_ν : blockCoarseSite (shiftSite (mkFineSite_s1 (y, r)) ν) = shiftSite y ν := by
      change blockCoarseSite (shiftSite x ν) = shiftSite y ν
      rw [blockCoarseSite_shiftSite_of_odd_s1 x ν (by rw [hmod ν]; exact hν1), hcy]
    simp only [hμ1, hν1, and_self, ↓reduceIte, hc_μ, hc_ν]

private theorem wilsonAction_prolongCoarseConfig_s1 {N : ℕ} (hN1 : 1 ≤ N)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ) (V : GaugeConfig N M) :
    wilsonAction β (prolongCoarseConfig V) = 4 * wilsonAction β V := by
  have h1_def : (1 : ℝ) - ((1 : SUN N).1.trace.re) / (N : ℝ) = 0 := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htr : ((1 : SUN N).1.trace.re) = (N : ℝ) := by
      change (1 : Matrix (Fin N) (Fin N) ℂ).trace.re = (N : ℝ)
      simp [Matrix.trace]
    rw [htr, div_self hNne, sub_self]
  let plaqEquiv : (Plaquette4D M × (Fin 4 → Fin 2)) ≃ Plaquette4D (fun α => 2 * M α) :=
    { toFun := fun ⟨p, r⟩ => ⟨(mkFineSite_s1 (p.1.1, r), p.1.2.1, p.1.2.2), p.2⟩
      invFun := fun q =>
        (⟨(blockCoarseSite q.1.1, q.1.2.1, q.1.2.2), q.2⟩, blockParity_s1 q.1.1)
      left_inv := fun ⟨⟨⟨y, μ, ν⟩, hμν⟩, r⟩ => by
        dsimp only
        have h1 : blockCoarseSite (mkFineSite_s1 (y, r)) = y :=
          congrArg Prod.fst ((blockSiteEquiv_s1 M).left_inv (y, r))
        have h2 : blockParity_s1 (mkFineSite_s1 (y, r)) = r :=
          congrArg Prod.snd ((blockSiteEquiv_s1 M).left_inv (y, r))
        refine Prod.ext ?_ h2
        apply Subtype.ext
        exact Prod.ext h1 rfl
      right_inv := fun ⟨⟨x, μ, ν⟩, hμν⟩ => by
        apply Subtype.ext
        exact Prod.ext ((blockSiteEquiv_s1 M).right_inv x) rfl }
  have hcard4 : ∀ (μ ν : Fin 4), μ < ν →
      ((Finset.univ : Finset (Fin 4 → Fin 2)).filter
        (fun r => (r μ).val = 1 ∧ (r ν).val = 1)).card = 4 := by
    decide
  unfold wilsonAction
  rw [← Fintype.sum_equiv plaqEquiv _
    (fun q => 1 - (plaquetteHolonomy (prolongCoarseConfig V) q).1.trace.re / (N : ℝ))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ p : Plaquette4D M,
      (∑ r : Fin 4 → Fin 2,
        (1 - (plaquetteHolonomy (prolongCoarseConfig V) (plaqEquiv (p, r))).1.trace.re /
          (N : ℝ))) =
        4 * (1 - (plaquetteHolonomy V p).1.trace.re / (N : ℝ)) := by
    intro ⟨⟨y, μ, ν⟩, hμν⟩
    have hpt : ∀ r : Fin 4 → Fin 2,
        (1 - (plaquetteHolonomy (prolongCoarseConfig V)
            (plaqEquiv (⟨(y, μ, ν), hμν⟩, r))).1.trace.re / (N : ℝ)) =
          if (r μ).val = 1 ∧ (r ν).val = 1 then
            (1 - (plaquetteHolonomy V ⟨(y, μ, ν), hμν⟩).1.trace.re / (N : ℝ))
          else 0 := by
      intro r
      change (1 - (plaquetteHolonomy (prolongCoarseConfig V)
          ⟨(mkFineSite_s1 (y, r), μ, ν), hμν⟩).1.trace.re / (N : ℝ)) = _
      rw [plaquetteHolonomy_prolongCoarseConfig_s1 V y r hμν]
      split_ifs
      · rfl
      · exact h1_def
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard4 μ ν hμν]
    norm_num
  simp_rw [hinner, ← Finset.mul_sum]
  ring

private theorem rgDecimatedGaugeConfig_prolongCoarseConfig_of_flat_s1 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (V : GaugeConfig N M)
    (hflat : ∀ p : Plaquette4D M, plaquetteHolonomy V p = 1) :
    rgDecimatedGaugeConfig (prolongCoarseConfig V) = V := by
  have hfine_flat : ∀ q : Plaquette4D (fun α => 2 * M α),
      plaquetteHolonomy (prolongCoarseConfig V) q = 1 := by
    intro ⟨⟨x, μ, ν⟩, hμν⟩
    have hxr : mkFineSite_s1 (blockCoarseSite x, blockParity_s1 x) = x :=
      (blockSiteEquiv_s1 M).right_inv x
    have hq : (⟨(x, μ, ν), hμν⟩ : Plaquette4D (fun α => 2 * M α)) =
        ⟨(mkFineSite_s1 (blockCoarseSite x, blockParity_s1 x), μ, ν), hμν⟩ := by
      apply Subtype.ext; exact Prod.ext hxr.symm rfl
    rw [hq, plaquetteHolonomy_prolongCoarseConfig_s1]
    split_ifs
    · exact hflat _
    · rfl
  have hrg1 : rgCoarseGaugeConfig (prolongCoarseConfig V) = prolongCoarseConfig V :=
    ((rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability
      (N := N) (L := fun α => 2 * M α)).2.2.1 (prolongCoarseConfig V)).1 hfine_flat 1
  funext ⟨y, μ⟩
  unfold rgDecimatedGaugeConfig
  dsimp only
  rw [hrg1]
  have hline := axisLineHolonomy_two_mul_prolongCoarseConfig_s1 V μ y 1
  have h21 : 2 * 1 = 2 := rfl
  rw [h21] at hline
  simp only [axisLineHolonomy, Nat.cast_zero, add_zero, Function.update_eq_self,
    one_mul, Nat.cast_one] at hline
  exact hline

private theorem wilsonAction_reindex_s1 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : L₁ = L₂) (β : ℝ) (U : GaugeConfig N L₁) :
    wilsonAction β (fun e : Link4D L₂ =>
      U (fun α => (((e.1 α).val : ℕ) : ZMod (L₁ α)), e.2)) =
      wilsonAction β U := by
  subst hL
  have hU : (fun e : Link4D L₁ =>
      U (fun α => (((e.1 α).val : ℕ) : ZMod (L₁ α)), e.2)) = U := by
    funext ⟨x, μ⟩
    congr 1
    refine Prod.ext (funext fun α => ?_) rfl
    exact ZMod.natCast_zmod_val (x α)
  rw [hU]

private theorem plaquetteHolonomy_reindex_eq_one_s1 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : L₁ = L₂) (U : GaugeConfig N L₁)
    (hflat : ∀ p : Plaquette4D L₁, plaquetteHolonomy U p = 1) :
    ∀ q : Plaquette4D L₂,
      plaquetteHolonomy
        (fun e : Link4D L₂ => U (fun α => (((e.1 α).val : ℕ) : ZMod (L₁ α)), e.2)) q = 1 := by
  subst hL
  intro q
  have hU : (fun e : Link4D L₁ =>
      U (fun α => (((e.1 α).val : ℕ) : ZMod (L₁ α)), e.2)) = U := by
    funext ⟨x, μ⟩
    congr 1
    refine Prod.ext (funext fun α => ?_) rfl
    exact ZMod.natCast_zmod_val (x α)
  rw [hU]
  exact hflat q

private theorem wilsonAction_prolongDyadicConfig_s1 {N : ℕ} (hN1 : 1 ≤ N)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ∀ (k : ℕ) (β : ℝ) (V : GaugeConfig N M),
      wilsonAction β (prolongDyadicConfig k V) = ((4 : ℝ) ^ k) * wilsonAction β V
  | 0, β, V => by
      have h0 : M = dyadicLattice 0 M := by
        funext α; unfold dyadicLattice; simp
      unfold prolongDyadicConfig
      rw [wilsonAction_reindex_s1 h0 β V]
      simp
  | k + 1, β, V => by
      have hsucc : (fun α => 2 * dyadicLattice k M α) = dyadicLattice (k + 1) M := by
        funext α; unfold dyadicLattice; rw [pow_succ']; ring
      unfold prolongDyadicConfig
      rw [wilsonAction_reindex_s1 hsucc β
        (prolongCoarseConfig (M := dyadicLattice k M) (prolongDyadicConfig k V)),
        wilsonAction_prolongCoarseConfig_s1 hN1 β (prolongDyadicConfig k V),
        wilsonAction_prolongDyadicConfig_s1 hN1 k β V]
      ring

private theorem prolongDyadicConfig_flat_and_section_s1 {N : ℕ}
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (V : GaugeConfig N M)
    (hflat : ∀ p : Plaquette4D M, plaquetteHolonomy V p = 1) :
    ∀ k : ℕ,
      (∀ q : Plaquette4D (dyadicLattice k M),
        plaquetteHolonomy (prolongDyadicConfig k V) q = 1) ∧
      rgDyadicGaugeConfig k (prolongDyadicConfig k V) = V
  | 0 => by
      have h0 : M = dyadicLattice 0 M := by
        funext α; unfold dyadicLattice; simp
      refine ⟨?_, ?_⟩
      · unfold prolongDyadicConfig
        exact plaquetteHolonomy_reindex_eq_one_s1 h0 V hflat
      · funext ⟨y, μ⟩
        unfold rgDyadicGaugeConfig prolongDyadicConfig
        dsimp only
        have hsite :
            (fun α =>
              (((((y α).val : ℕ) : ZMod (dyadicLattice 0 M α)).val : ℕ) : ZMod (M α))) = y := by
          funext α
          have hy : (y α).val < dyadicLattice 0 M α := by
            unfold dyadicLattice; simpa using (y α).val_lt
          rw [ZMod.val_natCast_of_lt hy, ZMod.natCast_zmod_val]
        rw [hsite]
  | k + 1 => by
      rcases prolongDyadicConfig_flat_and_section_s1 V hflat k with ⟨hfk, hsec_k⟩
      have hsucc : (fun α => 2 * dyadicLattice k M α) = dyadicLattice (k + 1) M := by
        funext α; unfold dyadicLattice; rw [pow_succ']; ring
      have hf_prol : ∀ q : Plaquette4D (fun α => 2 * dyadicLattice k M α),
          plaquetteHolonomy (prolongCoarseConfig (prolongDyadicConfig k V)) q = 1 := by
        intro ⟨⟨x, μ, ν⟩, hμν⟩
        have hxr : mkFineSite_s1 (blockCoarseSite x, blockParity_s1 x) = x :=
          (blockSiteEquiv_s1 (dyadicLattice k M)).right_inv x
        have hq : (⟨(x, μ, ν), hμν⟩ : Plaquette4D (fun α => 2 * dyadicLattice k M α)) =
            ⟨(mkFineSite_s1 (blockCoarseSite x, blockParity_s1 x), μ, ν), hμν⟩ := by
          apply Subtype.ext; exact Prod.ext hxr.symm rfl
        rw [hq, plaquetteHolonomy_prolongCoarseConfig_s1]
        split_ifs
        · exact hfk _
        · rfl
      refine ⟨?_, ?_⟩
      · unfold prolongDyadicConfig
        exact plaquetteHolonomy_reindex_eq_one_s1 hsucc
          (prolongCoarseConfig (prolongDyadicConfig k V)) hf_prol
      · unfold rgDyadicGaugeConfig prolongDyadicConfig
        dsimp only
        have hreind :
            (fun e : Link4D (fun α => 2 * dyadicLattice k M α) =>
              prolongCoarseConfig (prolongDyadicConfig k V)
                (fun α =>
                  (((((e.1 α).val : ℕ) : ZMod (dyadicLattice (k + 1) M α)).val : ℕ) :
                    ZMod (2 * dyadicLattice k M α)),
                  e.2)) =
              prolongCoarseConfig (prolongDyadicConfig k V) := by
          funext ⟨x, μ⟩
          congr 1
          refine Prod.ext (funext fun α => ?_) rfl
          have hx : (x α).val < dyadicLattice (k + 1) M α := by
            rw [← hsucc]; exact (x α).val_lt
          dsimp only
          rw [ZMod.val_natCast_of_lt hx, ZMod.natCast_zmod_val]
        rw [hreind, rgDecimatedGaugeConfig_prolongCoarseConfig_of_flat_s1 _ hfk, hsec_k]

/-- **Balaban `2^4`-Block Axial Gauge Fixing & Canonical Coarse-to-Fine Prolongation Theorem**:
1. **Intra-Block Axial Gauge Trivialization & Complete Elimination of Fine Intra-Block Gauge
   Redundancy**: For every `U : GaugeConfig N (fun α => 2 * M α)`:
   - `blockAxialGaugeFix U = gaugeTransform (blockCornerHolonomy U) U` preserves `wilsonAction β`
     and every plaquette Frobenius curvature `‖U_p - I_N‖_F²` identically;
   - `blockAxialGaugeFix U e = 1` on all `15 ∏_α M_α` intra-block spanning-tree links
     (`isBlockTreeLink e = true`, `card {e | isBlockTreeLink e = true} = 15 * ∏_α M_α`);
   - `blockCornerHolonomy U (embedEvenSite y) = 1` at every coarse sublattice vertex `y : Site4D M`,
     leaving all `2 n`-step even-sublattice line holonomies, `(2R) × (2T)` rectangular Wilson loops,
     and wrapping Polyakov loops strictly invariant;
   - Every fine local `SU(N)` gauge transformation `γ : Site4D (fun α => 2 * M α) → SUN N` collapses
     on `blockAxialGaugeFix U` to the prolonged coarse sublattice gauge transformation
     `prolongCoarseGauge (fun y => γ (embedEvenSite y))`.
2. **Canonical Coarse-to-Fine Prolongation, `4^k` Exact Wilson Action Scaling, and Flat-Moduli RG
   Right-Inverse Section**: For every `V : GaugeConfig N M`:
   - `prolongCoarseConfig (gaugeTransform γ_c V) = gaugeTransform (prolongCoarseGauge γ_c) (prolongCoarseConfig V)`
     and `blockAxialGaugeFix (prolongCoarseConfig V) = prolongCoarseConfig V`;
   - `axisLineHolonomy μ (embedEvenSite y) (prolongCoarseConfig V) (2 * n) = axisLineHolonomy μ y V n`,
     `rectWilsonLoop (embedEvenSite y₀) (2 * R) (2 * T) (prolongCoarseConfig V) = rectWilsonLoop y₀ R T V`,
     `axisPolyakovLoopC μ (embedEvenSite y) (prolongCoarseConfig V) = axisPolyakovLoopC μ y V`,
     and `prolongCoarseConfig (toronFlatConfig W) = toronFlatConfig W` for all `W : Fin 4 → SUN N`;
   - For `1 ≤ N`, `wilsonAction β (prolongCoarseConfig V) = 4 * wilsonAction β V` and
     `∀ k : ℕ, wilsonAction β (prolongDyadicConfig k V) = 4^k * wilsonAction β V`;
   - Whenever `∀ p, plaquetteHolonomy V p = 1`, `∀ k : ℕ, rgDyadicGaugeConfig k (prolongDyadicConfig k V) = V`. -/
theorem blockAxialGaugeFix_and_prolongCoarseConfig_exact_section_and_action_scaling
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    (((Finset.univ : Finset (Link4D (fun α => 2 * M α))).filter
        (fun e => isBlockTreeLink e = true)).card =
      15 * ∏ α : Fin 4, M α) ∧
    (∀ U : GaugeConfig N (fun α => 2 * M α),
      blockAxialGaugeFix U = gaugeTransform (blockCornerHolonomy U) U ∧
      (∀ β : ℝ, wilsonAction β (blockAxialGaugeFix U) = wilsonAction β U) ∧
      (∀ e : Link4D (fun α => 2 * M α),
        isBlockTreeLink e = true → blockAxialGaugeFix U e = 1) ∧
      (∀ y : Site4D M, blockCornerHolonomy U (embedEvenSite y) = 1) ∧
      (∀ (μ : Fin 4) (y : Site4D M) (n : ℕ),
        axisLineHolonomy μ (embedEvenSite y) (blockAxialGaugeFix U) (2 * n) =
          axisLineHolonomy μ (embedEvenSite y) U (2 * n)) ∧
      (∀ (y₀ : Site4D M) (R T : ℕ),
        rectWilsonLoop (embedEvenSite y₀) (2 * R) (2 * T) (blockAxialGaugeFix U) =
          rectWilsonLoop (embedEvenSite y₀) (2 * R) (2 * T) U) ∧
      (∀ (μ : Fin 4) (y : Site4D M),
        axisPolyakovLoopC μ (embedEvenSite y) (blockAxialGaugeFix U) =
          axisPolyakovLoopC μ (embedEvenSite y) U) ∧
      (∀ γ : Site4D (fun α => 2 * M α) → SUN N,
        blockAxialGaugeFix (gaugeTransform γ U) =
          gaugeTransform (prolongCoarseGauge (fun y => γ (embedEvenSite y)))
            (blockAxialGaugeFix U))) ∧
    (∀ V : GaugeConfig N M,
      (∀ γ_c : Site4D M → SUN N,
        prolongCoarseConfig (gaugeTransform γ_c V) =
          gaugeTransform (prolongCoarseGauge γ_c) (prolongCoarseConfig V)) ∧
      blockAxialGaugeFix (prolongCoarseConfig V) = prolongCoarseConfig V ∧
      (∀ (μ : Fin 4) (y : Site4D M) (n : ℕ),
        axisLineHolonomy μ (embedEvenSite y) (prolongCoarseConfig V) (2 * n) =
          axisLineHolonomy μ y V n) ∧
      (∀ (y₀ : Site4D M) (R T : ℕ),
        rectWilsonLoop (embedEvenSite y₀) (2 * R) (2 * T) (prolongCoarseConfig V) =
          rectWilsonLoop y₀ R T V) ∧
      (∀ (μ : Fin 4) (y : Site4D M),
        axisPolyakovLoopC μ (embedEvenSite y) (prolongCoarseConfig V) =
          axisPolyakovLoopC μ y V) ∧
      ((∀ p : Plaquette4D M, plaquetteHolonomy V p = 1) →
        rgDecimatedGaugeConfig (prolongCoarseConfig V) = V ∧
        ∀ k : ℕ, rgDyadicGaugeConfig k (prolongDyadicConfig k V) = V)) ∧
    (∀ W : Fin 4 → SUN N,
      prolongCoarseConfig (M := M) (toronFlatConfig W) =
        toronFlatConfig (L := fun α => 2 * M α) W) ∧
    (1 ≤ N → ∀ (β : ℝ) (V : GaugeConfig N M),
      wilsonAction β (prolongCoarseConfig V) = 4 * wilsonAction β V ∧
      ∀ k : ℕ, wilsonAction β (prolongDyadicConfig k V) = ((4 : ℝ) ^ k) * wilsonAction β V) := by
  refine ⟨card_isBlockTreeLink_eq_s1, fun U => ?_, fun V => ?_,
    prolongCoarseConfig_toronFlatConfig_s1, fun hN1 β V =>
      ⟨wilsonAction_prolongCoarseConfig_s1 hN1 β V,
        fun k => wilsonAction_prolongDyadicConfig_s1 hN1 k β V⟩⟩
  · refine ⟨rfl, fun β => wilsonAction_gaugeTransform β (blockCornerHolonomy U) U,
      fun e he => blockAxialGaugeFix_eq_one_of_isBlockTreeLink_s1 U he,
      fun y => blockCornerHolonomy_embedEvenSite_s1 U y,
      fun μ y n => axisLineHolonomy_two_mul_blockAxialGaugeFix_s1 U μ y n,
      fun y₀ R T => by
        unfold blockAxialGaugeFix
        rw [rectWilsonLoop_gaugeTransform],
      fun μ y => ?_,
      fun γ => blockAxialGaugeFix_gaugeTransform_s1 γ U⟩
    unfold axisPolyakovLoopC
    rw [axisLineHolonomy_two_mul_blockAxialGaugeFix_s1 U μ y (M μ)]
  · refine ⟨fun γ_c => prolongCoarseConfig_gaugeTransform_s1 γ_c V,
      blockAxialGaugeFix_prolongCoarseConfig_s1 V,
      fun μ y n => axisLineHolonomy_two_mul_prolongCoarseConfig_s1 V μ y n,
      fun y₀ R T => ?_,
      fun μ y => ?_,
      fun hflat => ⟨rgDecimatedGaugeConfig_prolongCoarseConfig_of_flat_s1 V hflat,
        fun k => (prolongDyadicConfig_flat_and_section_s1 V hflat k).2⟩⟩
    · unfold rectWilsonLoop rectLoopHolonomy
      simp_rw [lineHolonomy_eq_axisLineHolonomy_s1, shiftSiteN_eq_update_add_s1,
        update_embedEvenSite_add_two_mul_s1, axisLineHolonomy_two_mul_prolongCoarseConfig_s1]
    · unfold axisPolyakovLoopC
      rw [axisLineHolonomy_two_mul_prolongCoarseConfig_s1 V μ y (M μ)]







/-! ## Section 2: Covariant Inter-Scale RG Fluctuation Field (`interScaleFluctuation`),
4D-Volume-Free Ultraviolet Mass Coercivity, Effective Action Sandwich, Weak-Coupling Peierls
Concentration, and Multi-Scale Dyadic Fluctuation Tower -/

/-- Same-site coarse-adjoint-covariant inter-scale ultraviolet fluctuation gauge field on `2 • M`:
`δU(e) = blockAxialGaugeFix U e * (prolongCoarseConfig (rgDecimatedGaugeConfig U) e)⁻¹`, yielding
the exact non-Abelian multiplicative scale separation
`blockAxialGaugeFix U e = interScaleFluctuation U e * prolongCoarseConfig (rgDecimatedGaugeConfig U) e`. -/
noncomputable def interScaleFluctuation {N : ℕ} {M : Fin 4 → ℕ}
    (U : GaugeConfig N (fun α => 2 * M α)) : GaugeConfig N (fun α => 2 * M α) :=
  fun e => blockAxialGaugeFix U e * (prolongCoarseConfig (rgDecimatedGaugeConfig U) e)⁻¹

/-- Total multi-scale ultraviolet inter-scale fluctuation `L²` energy summed across all `k`
successive dyadic lattice-halving scales `(2^k • M) → (2^{k-1} • M) → ⋯ → M`. -/
noncomputable def dyadicTotalFluctuationSq {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)], GaugeConfig N (dyadicLattice k M) → ℝ
  | 0, _, _, _ => 0
  | k + 1, M, _, U =>
      let U_fine : GaugeConfig N (fun α => 2 * dyadicLattice k M α) :=
        fun e => U (fun α => (((e.1 α).val : ℕ) : ZMod (dyadicLattice (k + 1) M α)), e.2)
      (∑ e : Link4D (fun α => 2 * dyadicLattice k M α),
        frobNormSq ((interScaleFluctuation U_fine e).1 - 1)) +
      dyadicTotalFluctuationSq k (M := M)
        (rgDecimatedGaugeConfig (M := dyadicLattice k M) U_fine)

private theorem frobNormSq_sub_comm_s2 {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A - B) = frobNormSq (B - A) := by
  unfold frobNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, Matrix.sub_apply, norm_sub_rev]

private theorem frobNormSq_sub_eq_mul_inv_sub_one_s2 {N : ℕ} (A B : SUN N) :
    frobNormSq (A.1 - B.1) = frobNormSq ((A * B⁻¹).1 - 1) := by
  have hBinv : (B⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (B⁻¹).2).1
  have h1 : (A.1 - B.1) * (B⁻¹).1 = (A * B⁻¹).1 - 1 := by
    have hBB : B.1 * (B⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
    change (A.1 - B.1) * (B⁻¹).1 = A.1 * (B⁻¹).1 - 1
    rw [Matrix.sub_mul, hBB]
  rw [← frobNormSq_mul_unitary_right _ hBinv, h1]

private theorem frobNormSq_conj_sub_one_s2 {N : ℕ} (g P : SUN N) :
    frobNormSq ((g * P * g⁻¹).1 - 1) = frobNormSq (P.1 - 1) := by
  have hg : g.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have hginv : (g⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (g⁻¹).2).1
  have h1 : (g * P * g⁻¹).1 - 1 = g.1 * (P.1 - 1) * (g⁻¹).1 := by
    have hgg : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    change g.1 * P.1 * (g⁻¹).1 - 1 = _
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hgg]
  rw [h1, frobNormSq_mul_unitary_right _ hginv, frobNormSq_unitary_mul_left hg]

private theorem frobNormSq_inv_sub_inv_s2 {N : ℕ} (A B : SUN N) :
    frobNormSq ((A⁻¹).1 - (B⁻¹).1) = frobNormSq (A.1 - B.1) := by
  have hAinv : (A⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (A⁻¹).2).1
  have hBinv : (B⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (B⁻¹).2).1
  have hident : (A⁻¹).1 - (B⁻¹).1 = (A⁻¹).1 * (B.1 - A.1) * (B⁻¹).1 := by
    have hAA : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    have hBB : B.1 * (B⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hBB, Matrix.mul_one, hAA, Matrix.one_mul]
  rw [hident, frobNormSq_mul_unitary_right _ hBinv, frobNormSq_unitary_mul_left hAinv,
    frobNormSq_sub_comm_s2]

private theorem frobNormSq_inv_sub_one_s2 {N : ℕ} (A : SUN N) :
    frobNormSq ((A⁻¹).1 - 1) = frobNormSq (A.1 - 1) := by
  have h := frobNormSq_inv_sub_inv_s2 A 1
  simpa using h

private theorem sqrt_frobNormSq_sub_le_s2 {N : ℕ}
    (A B C : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A - C)) ≤
      Real.sqrt (frobNormSq (A - B)) + Real.sqrt (frobNormSq (B - C)) := by
  have hsp : A - C = (A - B) + (B - C) := by abel
  rw [hsp]
  exact sqrt_frobNormSq_add_le (A - B) (B - C)

private theorem sqrt_frobNormSq_mul_sub_mul_s2 {N : ℕ} (A₁ A₂ B₁ B₂ : SUN N) :
    Real.sqrt (frobNormSq ((A₁ * B₁).1 - (A₂ * B₂).1)) ≤
      Real.sqrt (frobNormSq (A₁.1 - A₂.1)) + Real.sqrt (frobNormSq (B₁.1 - B₂.1)) := by
  have hB₁ : B₁.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp B₁.2).1
  have hA₂ : A₂.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp A₂.2).1
  have hsplit : (A₁ * B₁).1 - (A₂ * B₂).1 = (A₁.1 - A₂.1) * B₁.1 + A₂.1 * (B₁.1 - B₂.1) := by
    change A₁.1 * B₁.1 - A₂.1 * B₂.1 = _
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hsplit]
  calc Real.sqrt (frobNormSq ((A₁.1 - A₂.1) * B₁.1 + A₂.1 * (B₁.1 - B₂.1)))
      ≤ Real.sqrt (frobNormSq ((A₁.1 - A₂.1) * B₁.1)) +
          Real.sqrt (frobNormSq (A₂.1 * (B₁.1 - B₂.1))) :=
        sqrt_frobNormSq_add_le _ _
    _ = Real.sqrt (frobNormSq (A₁.1 - A₂.1)) + Real.sqrt (frobNormSq (B₁.1 - B₂.1)) := by
        rw [frobNormSq_mul_unitary_right _ hB₁, frobNormSq_unitary_mul_left hA₂]

private theorem frobNormSq_eq_zero_iff_eq_s2 {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A - B) = 0 ↔ A = B := by
  constructor
  · intro h0
    ext i j
    unfold frobNormSq at h0
    have h1 : ∀ a ∈ (Finset.univ : Finset (Fin N)),
        (∑ b : Fin N, ‖(A - B) a b‖ ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _).mp h0
    have h2 : ∀ b ∈ (Finset.univ : Finset (Fin N)), ‖(A - B) i b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp (h1 i (Finset.mem_univ i))
    have hij := sq_eq_zero_iff.mp (h2 j (Finset.mem_univ j))
    exact sub_eq_zero.mp (norm_eq_zero.mp hij)
  · rintro rfl
    unfold frobNormSq
    simp

private theorem frobNormSq_SUN_one_sub_one_s2 {N : ℕ} :
    frobNormSq (((1 : SUN N).1) - 1) = 0 := by
  change frobNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - 1) = 0
  rw [sub_self]; unfold frobNormSq; simp

private theorem interScaleFluctuation_gaugeTransform_s2 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)]
    (γ : Site4D (fun α => 2 * M α) → SUN N)
    (U : GaugeConfig N (fun α => 2 * M α))
    (e : Link4D (fun α => 2 * M α)) :
    interScaleFluctuation (gaugeTransform γ U) e =
      prolongCoarseGauge (fun y => γ (embedEvenSite y)) e.1 *
        interScaleFluctuation U e *
        (prolongCoarseGauge (fun y => γ (embedEvenSite y)) e.1)⁻¹ := by
  rcases e with ⟨x, μ⟩
  have hblk := congrFun (blockAxialGaugeFix_gaugeTransform_s1 γ U) (x, μ)
  have hrg :=
    ((rgDecimatedGaugeConfig_symmetry_toronFlow_and_observable_rescaling
      (N := N) (M := M)).1.2.2 γ U).1
  have hprol := congrFun
    (prolongCoarseConfig_gaugeTransform_s1 (fun y => γ (embedEvenSite y))
      (rgDecimatedGaugeConfig U)) (x, μ)
  unfold interScaleFluctuation
  rw [hblk, hrg, hprol]
  unfold gaugeTransform
  dsimp only
  group

private theorem frobNormSq_interScaleFluctuation_gaugeTransform_s2 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)]
    (γ : Site4D (fun α => 2 * M α) → SUN N)
    (U : GaugeConfig N (fun α => 2 * M α))
    (e : Link4D (fun α => 2 * M α)) :
    frobNormSq ((interScaleFluctuation (gaugeTransform γ U) e).1 - 1) =
      frobNormSq ((interScaleFluctuation U e).1 - 1) := by
  rw [interScaleFluctuation_gaugeTransform_s2, frobNormSq_conj_sub_one_s2]

private theorem measurable_interScaleFluctuation_s2 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] :
    Measurable (interScaleFluctuation (N := N) (M := M)) := by
  have hcont_blk : Continuous (blockAxialGaugeFix (N := N) (M := M)) := by
    refine continuous_pi fun e => ?_
    have hcorn : ∀ z : Site4D (fun α => 2 * M α),
        Continuous (fun U : GaugeConfig N (fun α => 2 * M α) => blockCornerHolonomy U z) := by
      intro z
      unfold blockCornerHolonomy
      have hc : ∀ (w : Site4D (fun α => 2 * M α)) (α : Fin 4),
          Continuous (fun U : GaugeConfig N (fun α => 2 * M α) =>
            if (z α).val % 2 = 1 then U (w, α) else 1) := by
        intro w α
        by_cases h : (z α).val % 2 = 1
        · simp only [h, ↓reduceIte]; exact continuous_apply (w, α)
        · simp only [h, ↓reduceIte]; exact continuous_const
      exact (((hc _ 0).mul (hc _ 1)).mul (hc _ 2)).mul (hc _ 3)
    unfold blockAxialGaugeFix gaugeTransform
    exact ((hcorn e.1).mul (continuous_apply e)).mul (hcorn (shiftSite e.1 e.2)).inv
  have hcont_prol : Continuous (prolongCoarseConfig (N := N) (M := M)) := by
    refine continuous_pi fun e => ?_
    unfold prolongCoarseConfig
    by_cases h : (e.1 e.2).val % 2 = 1
    · simp only [h, ↓reduceIte]; exact continuous_apply (blockCoarseSite e.1, e.2)
    · simp only [h, ↓reduceIte]; exact continuous_const
  have hmeas_dec : Measurable (rgDecimatedGaugeConfig (N := N) (M := M)) :=
    (rgDecimatedGaugeConfig_symmetry_toronFlow_and_observable_rescaling (N := N) (M := M)).1.2.1
  have hmeas_ir :
      Measurable (fun U : GaugeConfig N (fun α => 2 * M α) =>
        prolongCoarseConfig (rgDecimatedGaugeConfig U)) :=
    hcont_prol.measurable.comp hmeas_dec
  refine Measurable.of_eval fun e => ?_
  unfold interScaleFluctuation
  exact ((measurable_pi_apply e).comp hcont_blk.measurable).mul
    (((measurable_pi_apply e).comp hmeas_ir).inv)

private theorem measurable_interScaleFluctuation_frob_s2 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (e : Link4D (fun α => 2 * M α)) :
    Measurable (fun U : GaugeConfig N (fun α => 2 * M α) =>
      frobNormSq ((interScaleFluctuation U e).1 - 1)) := by
  have hsub : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
  have hm : ∀ i j : Fin N,
      Measurable (fun U : GaugeConfig N (fun α => 2 * M α) => (interScaleFluctuation U e).1 i j) :=
    fun i j =>
      (((continuous_apply j).comp ((continuous_apply i).comp hsub)).measurable).comp
        ((measurable_pi_apply e).comp measurable_interScaleFluctuation_s2)
  unfold frobNormSq
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have heq :
      (fun U : GaugeConfig N (fun α => 2 * M α) =>
        ‖((interScaleFluctuation U e).1 - 1) i j‖ ^ 2) =
      fun U => ‖(interScaleFluctuation U e).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ^ 2 := rfl
  rw [heq]
  exact (((hm i j).sub measurable_const).norm).pow_const 2

private theorem interScaleFluctuation_eq_one_of_isBlockTreeLink_s2 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α))
    {e : Link4D (fun α => 2 * M α)} (he : isBlockTreeLink e = true) :
    interScaleFluctuation U e = 1 := by
  have h0 : (e.1 e.2).val % 2 = 0 := ((isBlockTreeLink_iff_s1 e).mp he).1
  have hblk : blockAxialGaugeFix U e = 1 := blockAxialGaugeFix_eq_one_of_isBlockTreeLink_s1 U he
  have hir : prolongCoarseConfig (rgDecimatedGaugeConfig U) e = 1 := by
    unfold prolongCoarseConfig
    simp [h0]
  unfold interScaleFluctuation
  rw [hblk, hir]
  group

private theorem interScaleFluctuation_toronFlatConfig_s2 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (W : Fin 4 → SUN N)
    (hcomm : ∀ {μ ν : Fin 4}, μ < ν → W μ * W ν = W ν * W μ) :
    ∀ e : Link4D (fun α => 2 * M α),
      interScaleFluctuation (toronFlatConfig (L := fun α => 2 * M α) W) e = 1 := by
  intro e
  have hprol : prolongCoarseConfig (M := M) (toronFlatConfig W) =
      toronFlatConfig (L := fun α => 2 * M α) W :=
    prolongCoarseConfig_toronFlatConfig_s1 W
  have hblk :
      blockAxialGaugeFix (toronFlatConfig (L := fun α => 2 * M α) W) =
        toronFlatConfig (L := fun α => 2 * M α) W := by
    rw [← hprol, blockAxialGaugeFix_prolongCoarseConfig_s1]
  have hrg :
      rgDecimatedGaugeConfig (toronFlatConfig (L := fun α => 2 * M α) W) =
        toronFlatConfig (L := M) W :=
    (rgDecimatedGaugeConfig_symmetry_toronFlow_and_observable_rescaling
      (N := N) (M := M)).2.2.1 W hcomm
  unfold interScaleFluctuation
  rw [hblk, hrg, hprol]
  group

private theorem plaquette_frobNormSq_blockAxialGaugeFix_s2 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α))
    (p : Plaquette4D (fun α => 2 * M α)) :
    frobNormSq ((plaquetteHolonomy (blockAxialGaugeFix U) p).1 - 1) =
      frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
  rcases p with ⟨⟨z, α, ν⟩, hlt⟩
  have hne : α ≠ ν := ne_of_lt hlt
  have hsh : shiftSite (shiftSite z α) ν = shiftSite (shiftSite z ν) α := by
    unfold shiftSite
    rw [Function.update_of_ne hne.symm, Function.update_of_ne hne, Function.update_comm hne]
  have hp :
      plaquetteHolonomy (blockAxialGaugeFix U) ⟨(z, α, ν), hlt⟩ =
        blockCornerHolonomy U z * plaquetteHolonomy U ⟨(z, α, ν), hlt⟩ *
          (blockCornerHolonomy U z)⁻¹ := by
    unfold blockAxialGaugeFix plaquetteHolonomy gaugeTransform
    dsimp only
    rw [hsh]
    group
  rw [hp, frobNormSq_conj_sub_one_s2]

private theorem mkFineSite_shiftSite_of_parity_zero_s2 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (q : Fin 4 → Fin 2) (σ : Fin 4) (hq0 : (q σ).val = 0) :
    shiftSite (mkFineSite_s1 (y, q)) σ =
      mkFineSite_s1 (y, Function.update q σ 1) := by
  funext α
  by_cases hα : α = σ
  · subst hα
    apply ZMod.val_injective
    have hev : (mkFineSite_s1 (y, q) α).val % 2 = 0 := by
      rw [mkFineSite_val_s1, hq0]; omega
    rw [shiftSite_val_of_even_s1 _ α hev, mkFineSite_val_s1, mkFineSite_val_s1, hq0]
    simp
  · unfold shiftSite
    rw [Function.update_of_ne hα]
    unfold mkFineSite_s1
    dsimp only
    rw [Function.update_of_ne hα]

private theorem mkFineSite_shiftSite_of_parity_one_s2 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (q : Fin 4 → Fin 2) (μ : Fin 4) (hq1 : (q μ).val = 1) :
    shiftSite (mkFineSite_s1 (y, q)) μ =
      mkFineSite_s1 (shiftSite y μ, Function.update q μ 0) := by
  let z := shiftSite (mkFineSite_s1 (y, q)) μ
  have hodd : (mkFineSite_s1 (y, q) μ).val % 2 = 1 := by
    rw [mkFineSite_val_s1, hq1]; omega
  have hcy : blockCoarseSite (mkFineSite_s1 (y, q)) = y := by
    funext α; apply ZMod.val_injective
    rw [blockCoarseSite_val_s1, mkFineSite_val_s1]
    have := (q α).isLt; omega
  have hcz : blockCoarseSite z = shiftSite y μ := by
    dsimp only [z]
    rw [blockCoarseSite_shiftSite_of_odd_s1 _ μ hodd, hcy]
  have hpz : blockParity_s1 z = Function.update q μ 0 := by
    funext α
    apply Fin.ext
    dsimp only [blockParity_s1, z]
    by_cases hα : α = μ
    · subst hα
      rw [shiftSite_parity_flip_s1, hodd, Function.update_self]
      rfl
    · unfold shiftSite
      rw [Function.update_of_ne hα, Function.update_of_ne hα, mkFineSite_val_s1]
      have := (q α).isLt; omega
  calc z = mkFineSite_s1 (blockCoarseSite z, blockParity_s1 z) :=
        ((blockSiteEquiv_s1 M).right_inv z).symm
    _ = mkFineSite_s1 (shiftSite y μ, Function.update q μ 0) := by rw [hcz, hpz]

private def intraStepParity_s2 (μ σ : Fin 4) (q : Fin 4 → Fin 2) : Fin 4 → Fin 2 :=
  if μ < σ then Function.update q σ 0 else q

private def intraStepPlaq_s2 {M : Fin 4 → ℕ}
    (y : Site4D M) (q : Fin 4 → Fin 2) (μ σ : Fin 4) :
    Option (Plaquette4D (fun α => 2 * M α)) :=
  if h : μ < σ then
    some ⟨(mkFineSite_s1 (y, Function.update q σ 0), μ, σ), h⟩
  else none

private theorem intraStepPlaq_coarseSite_s2 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (q : Fin 4 → Fin 2) (μ σ : Fin 4)
    {p : Plaquette4D (fun α => 2 * M α)}
    (hp : intraStepPlaq_s2 y q μ σ = some p) :
    blockCoarseSite p.1.1 = y := by
  unfold intraStepPlaq_s2 at hp
  split_ifs at hp with h
  injection hp with hp_eq
  rw [← hp_eq]
  funext α
  apply ZMod.val_injective
  rw [blockCoarseSite_val_s1, mkFineSite_val_s1]
  have := (Function.update q σ 0 α).isLt
  omega

private theorem intraStep_sqrt_frobNormSq_le_s2 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α))
    (y : Site4D M) (q : Fin 4 → Fin 2) (μ σ : Fin 4)
    (hqμ : (q μ).val = 0)
    (hqgt : ∀ α : Fin 4, σ < α → μ < α → (q α).val = 0) :
    ((intraStepParity_s2 μ σ q μ).val = 0 ∧
      ∀ α : Fin 4, σ ≤ α → μ < α → (intraStepParity_s2 μ σ q α).val = 0) ∧
    Real.sqrt (frobNormSq
        ((blockAxialGaugeFix U (mkFineSite_s1 (y, q), μ)).1 -
          (blockAxialGaugeFix U (mkFineSite_s1 (y, intraStepParity_s2 μ σ q), μ)).1)) ≤
      Option.elim (intraStepPlaq_s2 y q μ σ) 0
        (fun p => Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1))) := by
  by_cases hμσ : μ < σ
  · have hne : μ ≠ σ := ne_of_lt hμσ
    have hinv1 : (intraStepParity_s2 μ σ q μ).val = 0 := by
      unfold intraStepParity_s2
      simp [hμσ, Function.update_of_ne hne, hqμ]
    have hinv2 : ∀ α : Fin 4, σ ≤ α → μ < α → (intraStepParity_s2 μ σ q α).val = 0 := by
      intro α hσα _
      unfold intraStepParity_s2
      simp only [hμσ, ↓reduceIte]
      rcases eq_or_lt_of_le hσα with rfl | hlt
      · simp
      · rw [Function.update_of_ne (ne_of_gt hlt)]
        exact hqgt α hlt (lt_trans hμσ hlt)
    refine ⟨⟨hinv1, hinv2⟩, ?_⟩
    unfold intraStepParity_s2 intraStepPlaq_s2
    simp only [hμσ, ↓reduceIte, ↓reduceDIte, Option.elim_some]
    by_cases hqσ0 : (q σ).val = 0
    · have hupd_eq : Function.update q σ 0 = q := by
        funext α
        by_cases hα : α = σ
        · subst hα; apply Fin.ext; simpa using hqσ0.symm
        · rw [Function.update_of_ne hα]
      rw [hupd_eq, sub_self]
      have h0 : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
        unfold frobNormSq; simp
      rw [h0, Real.sqrt_zero]
      exact Real.sqrt_nonneg _
    · have hqσ1 : (q σ).val = 1 := by
        have := (q σ).isLt; omega
      let q' : Fin 4 → Fin 2 := Function.update q σ 0
      have hupd1 : Function.update q' σ 1 = q := by
        funext α
        dsimp only [q']
        by_cases hα : α = σ
        · subst hα; apply Fin.ext; simp [hqσ1]
        · rw [Function.update_of_ne hα, Function.update_of_ne hα]
      have hsh_σ : shiftSite (mkFineSite_s1 (y, q')) σ = mkFineSite_s1 (y, q) := by
        rw [mkFineSite_shiftSite_of_parity_zero_s2 y q' σ (by simp [q']), hupd1]
      have htree_left : isBlockTreeLink (mkFineSite_s1 (y, q'), σ) = true := by
        rw [isBlockTreeLink_iff_s1]
        refine ⟨?_, fun α hα => ?_⟩
        · dsimp only [q']; rw [mkFineSite_val_s1]; simp
        · dsimp only [q']
          rw [mkFineSite_val_s1, Function.update_of_ne (ne_of_gt hα), hqgt α hα (lt_trans hμσ hα)]
          omega
      have htree_right :
          isBlockTreeLink (shiftSite (mkFineSite_s1 (y, q')) μ, σ) = true := by
        have hq'μ : (q' μ).val = 0 := by
          dsimp only [q']; rw [Function.update_of_ne hne]; exact hqμ
        rw [mkFineSite_shiftSite_of_parity_zero_s2 y q' μ hq'μ, isBlockTreeLink_iff_s1]
        refine ⟨?_, fun α hα => ?_⟩
        · dsimp only [q']
          rw [mkFineSite_val_s1, Function.update_of_ne hne.symm, Function.update_self]
          simp
        · dsimp only [q']
          have hαμ : α ≠ μ := ne_of_gt (lt_trans hμσ hα)
          rw [mkFineSite_val_s1, Function.update_of_ne hαμ,
            Function.update_of_ne (ne_of_gt hα), hqgt α hα (lt_trans hμσ hα)]
          omega
      have hblk_l : blockAxialGaugeFix U (mkFineSite_s1 (y, q'), σ) = 1 :=
        blockAxialGaugeFix_eq_one_of_isBlockTreeLink_s1 U htree_left
      have hblk_r : blockAxialGaugeFix U (shiftSite (mkFineSite_s1 (y, q')) μ, σ) = 1 :=
        blockAxialGaugeFix_eq_one_of_isBlockTreeLink_s1 U htree_right
      let p : Plaquette4D (fun α => 2 * M α) := ⟨(mkFineSite_s1 (y, q'), μ, σ), hμσ⟩
      have hp_hol :
          plaquetteHolonomy (blockAxialGaugeFix U) p =
            blockAxialGaugeFix U (mkFineSite_s1 (y, q'), μ) *
              (blockAxialGaugeFix U (mkFineSite_s1 (y, q), μ))⁻¹ := by
        dsimp only [p]
        unfold plaquetteHolonomy
        dsimp only
        rw [hblk_r, hsh_σ, hblk_l]
        group
      have heq_frob :
          frobNormSq
              ((blockAxialGaugeFix U (mkFineSite_s1 (y, q), μ)).1 -
                (blockAxialGaugeFix U (mkFineSite_s1 (y, q'), μ)).1) =
            frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
        rw [frobNormSq_sub_comm_s2, frobNormSq_sub_eq_mul_inv_sub_one_s2, ← hp_hol,
          plaquette_frobNormSq_blockAxialGaugeFix_s2]
      exact le_of_eq (congrArg Real.sqrt heq_frob)
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold intraStepParity_s2; simp [hμσ, hqμ]
    · intro α hσα hμα
      unfold intraStepParity_s2
      simp only [hμσ, ↓reduceIte]
      exact hqgt α (lt_of_le_of_lt (not_lt.mp hμσ) hμα) hμα
    · unfold intraStepParity_s2 intraStepPlaq_s2
      simp only [hμσ, ↓reduceIte, ↓reduceDIte, sub_self, Option.elim_none]
      have h0 : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
        unfold frobNormSq; simp
      rw [h0, Real.sqrt_zero]

private def intraLinkPlaqs_s2 {M : Fin 4 → ℕ}
    (y : Site4D M) (r : Fin 4 → Fin 2) (μ : Fin 4) :
    Fin 3 → Option (Plaquette4D (fun α => 2 * M α))
  | ⟨0, _⟩ => intraStepPlaq_s2 y r μ 3
  | ⟨1, _⟩ => intraStepPlaq_s2 y (intraStepParity_s2 μ 3 r) μ 2
  | ⟨2, _⟩ => intraStepPlaq_s2 y (intraStepParity_s2 μ 2 (intraStepParity_s2 μ 3 r)) μ 1

private theorem intraLinkPlaqs_coarseSite_s2 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (r : Fin 4 → Fin 2) (μ : Fin 4) (j : Fin 3)
    {p : Plaquette4D (fun α => 2 * M α)}
    (hp : intraLinkPlaqs_s2 y r μ j = some p) :
    blockCoarseSite p.1.1 = y := by
  fin_cases j <;>
    exact intraStepPlaq_coarseSite_s2 _ _ _ _ (by simpa [intraLinkPlaqs_s2] using hp)

private theorem intraBlock_link_frobNormSq_le_s2 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α))
    (y : Site4D M) (r : Fin 4 → Fin 2) (μ : Fin 4)
    (hr0 : (r μ).val = 0) :
    frobNormSq ((blockAxialGaugeFix U (mkFineSite_s1 (y, r), μ)).1 - 1) ≤
      3 * ∑ j : Fin 3,
        Option.elim (intraLinkPlaqs_s2 y r μ j) 0
          (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
  let q₂ := intraStepParity_s2 μ 3 r
  let q₁ := intraStepParity_s2 μ 2 q₂
  let q₀ := intraStepParity_s2 μ 1 q₁
  have hs3 := intraStep_sqrt_frobNormSq_le_s2 U y r μ 3 hr0 (fun α hα _ => by omega)
  have hs2 := intraStep_sqrt_frobNormSq_le_s2 U y q₂ μ 2 hs3.1.1 (fun α hα hμα =>
    hs3.1.2 α (by omega) hμα)
  have hs1 := intraStep_sqrt_frobNormSq_le_s2 U y q₁ μ 1 hs2.1.1 (fun α hα hμα =>
    hs2.1.2 α (by omega) hμα)
  have htree0 : isBlockTreeLink (mkFineSite_s1 (y, q₀), μ) = true := by
    rw [isBlockTreeLink_iff_s1]
    refine ⟨?_, fun α hα => ?_⟩
    · rw [mkFineSite_val_s1, hs1.1.1]; omega
    · have h1 : (1 : Fin 4) ≤ α := by omega
      rw [mkFineSite_val_s1, hs1.1.2 α h1 hα]; omega
  have hblk0 : blockAxialGaugeFix U (mkFineSite_s1 (y, q₀), μ) = 1 :=
    blockAxialGaugeFix_eq_one_of_isBlockTreeLink_s1 U htree0
  let b0 := Option.elim (intraStepPlaq_s2 y r μ 3) (0 : ℝ)
    (fun p => Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1)))
  let b1 := Option.elim (intraStepPlaq_s2 y q₂ μ 2) (0 : ℝ)
    (fun p => Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1)))
  let b2 := Option.elim (intraStepPlaq_s2 y q₁ μ 1) (0 : ℝ)
    (fun p => Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1)))
  have htri :
      Real.sqrt (frobNormSq ((blockAxialGaugeFix U (mkFineSite_s1 (y, r), μ)).1 - 1)) ≤
        b0 + b1 + b2 := by
    have h12 := sqrt_frobNormSq_sub_le_s2
      (blockAxialGaugeFix U (mkFineSite_s1 (y, r), μ)).1
      (blockAxialGaugeFix U (mkFineSite_s1 (y, q₂), μ)).1 1
    have h21 := sqrt_frobNormSq_sub_le_s2
      (blockAxialGaugeFix U (mkFineSite_s1 (y, q₂), μ)).1
      (blockAxialGaugeFix U (mkFineSite_s1 (y, q₁), μ)).1 1
    have h10 := sqrt_frobNormSq_sub_le_s2
      (blockAxialGaugeFix U (mkFineSite_s1 (y, q₁), μ)).1
      (blockAxialGaugeFix U (mkFineSite_s1 (y, q₀), μ)).1 1
    rw [hblk0, frobNormSq_SUN_one_sub_one_s2, Real.sqrt_zero, add_zero] at h10
    have h1_mat : ((1 : SUN N).1) = (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
    rw [h1_mat] at h10
    have hs3_2 : Real.sqrt (frobNormSq
        ((blockAxialGaugeFix U (mkFineSite_s1 (y, r), μ)).1 -
          (blockAxialGaugeFix U (mkFineSite_s1 (y, q₂), μ)).1)) ≤ b0 := hs3.2
    have hs2_2 : Real.sqrt (frobNormSq
        ((blockAxialGaugeFix U (mkFineSite_s1 (y, q₂), μ)).1 -
          (blockAxialGaugeFix U (mkFineSite_s1 (y, q₁), μ)).1)) ≤ b1 := hs2.2
    have hs1_2 : Real.sqrt (frobNormSq
        ((blockAxialGaugeFix U (mkFineSite_s1 (y, q₁), μ)).1 -
          (blockAxialGaugeFix U (mkFineSite_s1 (y, q₀), μ)).1)) ≤ b2 := hs1.2
    rw [hblk0, h1_mat] at hs1_2
    linarith [hs3_2, hs2_2, hs1_2, h12, h21, h10]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
  have h3 : (b0 + b1 + b2) ^ 2 ≤ 3 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
    nlinarith [sq_nonneg (b0 - b1), sq_nonneg (b0 - b2), sq_nonneg (b1 - b2)]
  have hopt_sq : ∀ o : Option (Plaquette4D (fun α => 2 * M α)),
      (Option.elim o (0 : ℝ)
        (fun p => Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1)))) ^ 2 =
      Option.elim o 0 (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
    intro o; cases o with
    | none => norm_num
    | some p => exact Real.sq_sqrt (frobNormSq_nonneg _)
  calc frobNormSq ((blockAxialGaugeFix U (mkFineSite_s1 (y, r), μ)).1 - 1)
      ≤ 3 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := le_trans hsq h3
    _ = 3 * ∑ j : Fin 3,
          Option.elim (intraLinkPlaqs_s2 y r μ j) 0
            (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
        rw [Fin.sum_univ_three]
        change 3 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) =
          3 * (Option.elim (intraStepPlaq_s2 y r μ 3) 0
                (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) +
              Option.elim (intraStepPlaq_s2 y q₂ μ 2) 0
                (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) +
              Option.elim (intraStepPlaq_s2 y q₁ μ 1) 0
                (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)))
        dsimp only [b0, b1, b2]
        rw [hopt_sq, hopt_sq, hopt_sq]

private def transStepParity_s2 (μ σ : Fin 4) (q : Fin 4 → Fin 2) : Fin 4 → Fin 2 :=
  if σ ≠ μ then Function.update q σ 0 else q

private def transStepCenterPlaq_s2 {M : Fin 4 → ℕ}
    (y : Site4D M) (q : Fin 4 → Fin 2) (μ σ : Fin 4) :
    Option (Plaquette4D (fun α => 2 * M α)) :=
  if h1 : μ < σ then
    some ⟨(mkFineSite_s1 (y, Function.update q σ 0), μ, σ), h1⟩
  else if h2 : σ < μ then
    some ⟨(mkFineSite_s1 (y, Function.update q σ 0), σ, μ), h2⟩
  else none

private def transStep7Plaqs_s2 {M : Fin 4 → ℕ}
    (y : Site4D M) (q : Fin 4 → Fin 2) (μ σ : Fin 4) :
    Fin 7 → Option (Plaquette4D (fun α => 2 * M α)) :=
  if σ ≠ μ then
    let q' := Function.update q σ 0
    let q'_sh := Function.update q' μ 0
    fun k =>
      if hk3 : k.val < 3 then
        intraLinkPlaqs_s2 y q' σ ⟨k.val, hk3⟩
      else if k.val = 3 then
        transStepCenterPlaq_s2 y q μ σ
      else
        intraLinkPlaqs_s2 (shiftSite y μ) q'_sh σ ⟨k.val - 4, by omega⟩
  else fun _ => none

private theorem transStep7Plaqs_inj_s2 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (q : Fin 4 → Fin 2) (μ σ : Fin 4) (k : Fin 7) :
    ∀ (y₁ y₂ : Site4D M) (p : Plaquette4D (fun α => 2 * M α)),
      transStep7Plaqs_s2 y₁ q μ σ k = some p →
      transStep7Plaqs_s2 y₂ q μ σ k = some p →
      y₁ = y₂ := by
  intro y₁ y₂ p h1 h2
  unfold transStep7Plaqs_s2 at h1 h2
  by_cases hσ : σ ≠ μ
  · simp only [ne_eq, hσ, not_false_eq_true, ↓reduceIte] at h1 h2
    by_cases hk3 : k.val < 3
    · simp only [hk3, ↓reduceDIte] at h1 h2
      have c1 := intraLinkPlaqs_coarseSite_s2 y₁ _ σ _ h1
      have c2 := intraLinkPlaqs_coarseSite_s2 y₂ _ σ _ h2
      exact c1.symm.trans c2
    · simp only [hk3, ↓reduceDIte] at h1 h2
      by_cases hk_eq : k.val = 3
      · simp only [hk_eq, ↓reduceIte] at h1 h2
        have hc : ∀ (y : Site4D M),
            transStepCenterPlaq_s2 y q μ σ = some p → blockCoarseSite p.1.1 = y := by
          intro y hy
          unfold transStepCenterPlaq_s2 at hy
          by_cases hm1 : μ < σ
          · simp only [hm1, ↓reduceDIte] at hy
            injection hy with hpeq; rw [← hpeq]
            funext α; apply ZMod.val_injective
            rw [blockCoarseSite_val_s1, mkFineSite_val_s1]
            have := (Function.update q σ 0 α).isLt; omega
          · have hm2 : σ < μ := lt_of_le_of_ne (not_lt.mp hm1) hσ
            simp only [hm1, hm2, ↓reduceDIte] at hy
            injection hy with hpeq; rw [← hpeq]
            funext α; apply ZMod.val_injective
            rw [blockCoarseSite_val_s1, mkFineSite_val_s1]
            have := (Function.update q σ 0 α).isLt; omega
        exact (hc y₁ h1).symm.trans (hc y₂ h2)
      · simp only [hk_eq, ↓reduceIte] at h1 h2
        have c1 := intraLinkPlaqs_coarseSite_s2 (shiftSite y₁ μ) _ σ _ h1
        have c2 := intraLinkPlaqs_coarseSite_s2 (shiftSite y₂ μ) _ σ _ h2
        have hsh_eq : shiftSite y₁ μ = shiftSite y₂ μ := c1.symm.trans c2
        have hun : ∀ z : Site4D M, unshiftSite (shiftSite z μ) μ = z := fun z => by
          funext α; unfold unshiftSite shiftSite
          by_cases hα : α = μ
          · subst hα; simp
          · simp [Function.update_of_ne hα]
        rw [← hun y₁, ← hun y₂, hsh_eq]
  · simp [hσ] at h1

private theorem transStep_frobNormSq_le_s2 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α))
    (y : Site4D M) (q : Fin 4 → Fin 2) (μ σ : Fin 4)
    (hq1 : (q μ).val = 1) :
    (transStepParity_s2 μ σ q μ).val = 1 ∧
    frobNormSq
        ((blockAxialGaugeFix U (mkFineSite_s1 (y, q), μ)).1 -
          (blockAxialGaugeFix U (mkFineSite_s1 (y, transStepParity_s2 μ σ q), μ)).1) ≤
      (if σ ≠ μ then (1 : ℝ) else 0) *
        (9 * ∑ k : Fin 7,
          Option.elim (transStep7Plaqs_s2 y q μ σ k) 0
            (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) := by
  by_cases hσ : σ ≠ μ
  · have hinv : (transStepParity_s2 μ σ q μ).val = 1 := by
      unfold transStepParity_s2
      simp [hσ, Function.update_of_ne hσ.symm, hq1]
    refine ⟨hinv, ?_⟩
    simp only [hσ, ne_eq, not_false_eq_true, ↓reduceIte, one_mul]
    unfold transStepParity_s2
    simp only [ne_eq, hσ, not_false_eq_true, ↓reduceIte]
    let q' := Function.update q σ 0
    by_cases hqσ0 : (q σ).val = 0
    · have hqq' : Function.update q σ 0 = q := by
        funext α
        by_cases hα : α = σ
        · subst hα; apply Fin.ext; simpa using hqσ0.symm
        · rw [Function.update_of_ne hα]
      rw [hqq', sub_self]
      have h0 : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
        unfold frobNormSq; simp
      rw [h0]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => by
        cases transStep7Plaqs_s2 y q μ σ k <;> simp [frobNormSq_nonneg])
    · have hqσ1 : (q σ).val = 1 := by have := (q σ).isLt; omega
      have hupd1 : Function.update q' σ 1 = q := by
        funext α; dsimp only [q']
        by_cases hα : α = σ
        · subst hα; apply Fin.ext; simp [hqσ1]
        · rw [Function.update_of_ne hα, Function.update_of_ne hα]
      have hsh_σ : shiftSite (mkFineSite_s1 (y, q')) σ = mkFineSite_s1 (y, q) := by
        rw [mkFineSite_shiftSite_of_parity_zero_s2 y q' σ (by simp [q']), hupd1]
      have hq'μ : (q' μ).val = 1 := by
        dsimp only [q']; rw [Function.update_of_ne hσ.symm]; exact hq1
      let q'_sh := Function.update q' μ 0
      have hsh_μ : shiftSite (mkFineSite_s1 (y, q')) μ = mkFineSite_s1 (shiftSite y μ, q'_sh) :=
        mkFineSite_shiftSite_of_parity_one_s2 y q' μ hq'μ
      let A := blockAxialGaugeFix U (mkFineSite_s1 (y, q'), μ)
      let C := blockAxialGaugeFix U (mkFineSite_s1 (y, q), μ)
      let D := blockAxialGaugeFix U (mkFineSite_s1 (y, q'), σ)
      let B := blockAxialGaugeFix U (mkFineSite_s1 (shiftSite y μ, q'_sh), σ)
      have htri_step :
          Real.sqrt (frobNormSq (C.1 - A.1)) ≤
            Real.sqrt (frobNormSq (D.1 - 1)) +
            Option.elim (transStepCenterPlaq_s2 y q μ σ) 0
              (fun p => Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1))) +
            Real.sqrt (frobNormSq (B.1 - 1)) := by
        rcases lt_or_gt_of_ne hσ.symm with hμσ | hσμ
        · let p : Plaquette4D (fun α => 2 * M α) := ⟨(mkFineSite_s1 (y, q'), μ, σ), hμσ⟩
          have hcent : transStepCenterPlaq_s2 y q μ σ = some p := by
            unfold transStepCenterPlaq_s2; simp [hμσ, p, q']
          rw [hcent, Option.elim_some]
          let P := plaquetteHolonomy (blockAxialGaugeFix U) p
          have hC_eq : C = D⁻¹ * P⁻¹ * A * B := by
            have hP : P = A * B * C⁻¹ * D⁻¹ := by
              dsimp only [P, p, A, B, C, D]
              unfold plaquetteHolonomy
              dsimp only
              rw [hsh_μ, hsh_σ]
            rw [hP]
            group
          have hA_eq : A = (1 : SUN N) * 1 * A * 1 := by group
          have hsub_eq : C.1 - A.1 = (D⁻¹ * P⁻¹ * A * B).1 - ((1 : SUN N) * 1 * A * 1).1 := by
            rw [← hC_eq, ← hA_eq]
          rw [hsub_eq]
          have hm1 := sqrt_frobNormSq_mul_sub_mul_s2 (D⁻¹ * P⁻¹ * A) ((1 : SUN N) * 1 * A) B 1
          have hm2 := sqrt_frobNormSq_mul_sub_mul_s2 (D⁻¹ * P⁻¹) ((1 : SUN N) * 1) A A
          have hm3 := sqrt_frobNormSq_mul_sub_mul_s2 (D⁻¹) 1 (P⁻¹) 1
          have hAA0 : Real.sqrt (frobNormSq (A.1 - A.1)) = 0 := by
            rw [sub_self]
            have h0 : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by unfold frobNormSq; simp
            rw [h0, Real.sqrt_zero]
          have hDinv : frobNormSq ((D⁻¹).1 - (1 : SUN N).1) = frobNormSq (D.1 - 1) :=
            frobNormSq_inv_sub_one_s2 D
          have hPinv : frobNormSq ((P⁻¹).1 - (1 : SUN N).1) =
              frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
            change frobNormSq ((P⁻¹).1 - 1) = _
            rw [frobNormSq_inv_sub_one_s2 P]
            exact plaquette_frobNormSq_blockAxialGaugeFix_s2 U p
          have hB1 : frobNormSq (B.1 - (1 : SUN N).1) = frobNormSq (B.1 - 1) := rfl
          rw [hAA0, add_zero] at hm2
          rw [hDinv, hPinv] at hm3
          rw [hB1] at hm1
          linarith [hm1, hm2, hm3]
        · let p : Plaquette4D (fun α => 2 * M α) := ⟨(mkFineSite_s1 (y, q'), σ, μ), hσμ⟩
          have hnot : ¬ (μ < σ) := not_lt.mpr (le_of_lt hσμ)
          have hcent : transStepCenterPlaq_s2 y q μ σ = some p := by
            unfold transStepCenterPlaq_s2; simp [hnot, hσμ, p, q']
          rw [hcent, Option.elim_some]
          let P := plaquetteHolonomy (blockAxialGaugeFix U) p
          have hC_eq : C = D⁻¹ * P * A * B := by
            have hP : P = D * C * B⁻¹ * A⁻¹ := by
              dsimp only [P, p, A, B, C, D]
              unfold plaquetteHolonomy
              dsimp only
              rw [hsh_σ, hsh_μ]
            rw [hP]
            group
          have hA_eq : A = (1 : SUN N) * 1 * A * 1 := by group
          have hsub_eq : C.1 - A.1 = (D⁻¹ * P * A * B).1 - ((1 : SUN N) * 1 * A * 1).1 := by
            rw [← hC_eq, ← hA_eq]
          rw [hsub_eq]
          have hm1 := sqrt_frobNormSq_mul_sub_mul_s2 (D⁻¹ * P * A) ((1 : SUN N) * 1 * A) B 1
          have hm2 := sqrt_frobNormSq_mul_sub_mul_s2 (D⁻¹ * P) ((1 : SUN N) * 1) A A
          have hm3 := sqrt_frobNormSq_mul_sub_mul_s2 (D⁻¹) 1 P 1
          have hAA0 : Real.sqrt (frobNormSq (A.1 - A.1)) = 0 := by
            rw [sub_self]
            have h0 : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by unfold frobNormSq; simp
            rw [h0, Real.sqrt_zero]
          have hDinv : frobNormSq ((D⁻¹).1 - (1 : SUN N).1) = frobNormSq (D.1 - 1) :=
            frobNormSq_inv_sub_one_s2 D
          have hPeq : frobNormSq (P.1 - (1 : SUN N).1) =
              frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
            plaquette_frobNormSq_blockAxialGaugeFix_s2 U p
          have hB1 : frobNormSq (B.1 - (1 : SUN N).1) = frobNormSq (B.1 - 1) := rfl
          rw [hAA0, add_zero] at hm2
          rw [hDinv, hPeq] at hm3
          rw [hB1] at hm1
          linarith [hm1, hm2, hm3]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri_step 2
      rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
      let sD := Real.sqrt (frobNormSq (D.1 - 1))
      let sP := Option.elim (transStepCenterPlaq_s2 y q μ σ) (0 : ℝ)
        (fun p => Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1)))
      let sB := Real.sqrt (frobNormSq (B.1 - 1))
      have h3 : (sD + sP + sB) ^ 2 ≤ 3 * (sD ^ 2 + sP ^ 2 + sB ^ 2) := by
        nlinarith [sq_nonneg (sD - sP), sq_nonneg (sD - sB), sq_nonneg (sP - sB)]
      have hsD_sq : sD ^ 2 = frobNormSq (D.1 - 1) := Real.sq_sqrt (frobNormSq_nonneg _)
      have hsB_sq : sB ^ 2 = frobNormSq (B.1 - 1) := Real.sq_sqrt (frobNormSq_nonneg _)
      have hsP_sq : sP ^ 2 = Option.elim (transStepCenterPlaq_s2 y q μ σ) 0
          (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
        dsimp only [sP]
        cases transStepCenterPlaq_s2 y q μ σ with
        | none => norm_num
        | some p => exact Real.sq_sqrt (frobNormSq_nonneg _)
      have hD_le := intraBlock_link_frobNormSq_le_s2 U y q' σ (by simp [q'])
      have hB_le := intraBlock_link_frobNormSq_le_s2 U (shiftSite y μ) q'_sh σ
        (by dsimp only [q'_sh, q']; rw [Function.update_of_ne hσ, Function.update_self]; rfl)
      have hsum7 :
          (∑ k : Fin 7,
            Option.elim (transStep7Plaqs_s2 y q μ σ k) 0
              (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) =
          (∑ j : Fin 3,
            Option.elim (intraLinkPlaqs_s2 y q' σ j) 0
              (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) +
          Option.elim (transStepCenterPlaq_s2 y q μ σ) 0
            (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) +
          (∑ j : Fin 3,
            Option.elim (intraLinkPlaqs_s2 (shiftSite y μ) q'_sh σ j) 0
              (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) := by
        rw [Fin.sum_univ_seven, Fin.sum_univ_three, Fin.sum_univ_three]
        unfold transStep7Plaqs_s2
        simp only [ne_eq, hσ, not_false_eq_true, ↓reduceIte]
        dsimp only [q'_sh, q']
        norm_num
        ring
      have hsP_nn : 0 ≤ Option.elim (transStepCenterPlaq_s2 y q μ σ) 0
          (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
        cases transStepCenterPlaq_s2 y q μ σ <;> simp [frobNormSq_nonneg]
      have hle1 : frobNormSq (C.1 - A.1) ≤ 3 * (sD ^ 2 + sP ^ 2 + sB ^ 2) := le_trans hsq h3
      rw [hsD_sq, hsP_sq, hsB_sq] at hle1
      rw [hsum7]
      dsimp only [D, B] at hle1
      linarith [hle1, hD_le, hB_le, hsP_nn]
  · have hinv : (transStepParity_s2 μ σ q μ).val = 1 := by
      unfold transStepParity_s2; simp [hσ, hq1]
    refine ⟨hinv, ?_⟩
    unfold transStepParity_s2
    simp only [hσ, ↓reduceIte, sub_self, zero_mul]
    have h0 : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by unfold frobNormSq; simp
    rw [h0]

private theorem blockAxialGaugeFix_shiftSite_embedEven_eq_mul_s2 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) (y : Site4D M) (μ : Fin 4) :
    blockAxialGaugeFix U (shiftSite (embedEvenSite y) μ, μ) =
      U (embedEvenSite y, μ) * U (shiftSite (embedEvenSite y) μ, μ) := by
  have htree : isBlockTreeLink (embedEvenSite y, μ) = true := by
    rw [isBlockTreeLink_iff_s1]
    refine ⟨?_, fun α _ => ?_⟩ <;> (rw [embedEvenSite_val_s1]; omega)
  have hblk0 : blockAxialGaugeFix U (embedEvenSite y, μ) = 1 :=
    blockAxialGaugeFix_eq_one_of_isBlockTreeLink_s1 U htree
  have hline := axisLineHolonomy_two_mul_blockAxialGaugeFix_s1 U μ y 1
  have h2 : 2 * 1 = 2 := rfl
  rw [h2] at hline
  simp only [axisLineHolonomy, Nat.cast_zero, add_zero, Function.update_eq_self,
    one_mul, Nat.cast_one] at hline
  have hsh :
      Function.update (embedEvenSite y) μ (embedEvenSite y μ + 1) =
        shiftSite (embedEvenSite y) μ := rfl
  rw [hsh, hblk0, one_mul] at hline
  exact hline

private theorem boundaryBase_frobNormSq_le_s2 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) (y : Site4D M) (μ : Fin 4) :
    frobNormSq
        ((blockAxialGaugeFix U (shiftSite (embedEvenSite y) μ, μ)).1 -
          (rgDecimatedGaugeConfig U (y, μ)).1) ≤
      2 * frobNormSq ((rgCoarseGaugeConfig U (embedEvenSite y, μ)).1 -
            (U (embedEvenSite y, μ)).1) +
      2 * frobNormSq ((rgCoarseGaugeConfig U (shiftSite (embedEvenSite y) μ, μ)).1 -
            (U (shiftSite (embedEvenSite y) μ, μ)).1) := by
  rw [blockAxialGaugeFix_shiftSite_embedEven_eq_mul_s2]
  unfold rgDecimatedGaugeConfig
  dsimp only
  have htri := sqrt_frobNormSq_mul_sub_mul_s2
    (U (embedEvenSite y, μ)) (rgCoarseGaugeConfig U (embedEvenSite y, μ))
    (U (shiftSite (embedEvenSite y) μ, μ))
    (rgCoarseGaugeConfig U (shiftSite (embedEvenSite y) μ, μ))
  rw [frobNormSq_sub_comm_s2 (U (embedEvenSite y, μ)).1,
    frobNormSq_sub_comm_s2 (U (shiftSite (embedEvenSite y) μ, μ)).1] at htri
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
  let a := Real.sqrt (frobNormSq
    ((rgCoarseGaugeConfig U (embedEvenSite y, μ)).1 - (U (embedEvenSite y, μ)).1))
  let b := Real.sqrt (frobNormSq
    ((rgCoarseGaugeConfig U (shiftSite (embedEvenSite y) μ, μ)).1 -
      (U (shiftSite (embedEvenSite y) μ, μ)).1))
  have h2 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have ha : a ^ 2 = frobNormSq
      ((rgCoarseGaugeConfig U (embedEvenSite y, μ)).1 - (U (embedEvenSite y, μ)).1) :=
    Real.sq_sqrt (frobNormSq_nonneg _)
  have hb : b ^ 2 = frobNormSq
      ((rgCoarseGaugeConfig U (shiftSite (embedEvenSite y) μ, μ)).1 -
        (U (shiftSite (embedEvenSite y) μ, μ)).1) :=
    Real.sq_sqrt (frobNormSq_nonneg _)
  linarith [hsq, h2, ha, hb]

private def transChainParity_s2 (μ : Fin 4) (r : Fin 4 → Fin 2) : Fin 4 → (Fin 4 → Fin 2)
  | 0 => r
  | 1 => transStepParity_s2 μ 3 r
  | 2 => transStepParity_s2 μ 2 (transStepParity_s2 μ 3 r)
  | 3 => transStepParity_s2 μ 1 (transStepParity_s2 μ 2 (transStepParity_s2 μ 3 r))

private def transChainAxis_s2 : Fin 4 → Fin 4
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 0

private theorem transStepParity_eval_s2 (μ σ α : Fin 4) (q : Fin 4 → Fin 2) :
    transStepParity_s2 μ σ q α = if σ ≠ μ ∧ α = σ then 0 else q α := by
  unfold transStepParity_s2
  by_cases hσ : σ ≠ μ <;> by_cases hα : α = σ <;> simp [hσ, hα]

private theorem interBlock_link_frobNormSq_le_s2 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α))
    (y : Site4D M) (r : Fin 4 → Fin 2) (μ : Fin 4)
    (hr1 : (r μ).val = 1) :
    frobNormSq ((interScaleFluctuation U (mkFineSite_s1 (y, r), μ)).1 - 1) ≤
      10 * frobNormSq ((rgCoarseGaugeConfig U (embedEvenSite y, μ)).1 -
            (U (embedEvenSite y, μ)).1) +
      10 * frobNormSq ((rgCoarseGaugeConfig U (shiftSite (embedEvenSite y) μ, μ)).1 -
            (U (shiftSite (embedEvenSite y) μ, μ)).1) +
      45 * ∑ s : Fin 4,
        (if transChainAxis_s2 s ≠ μ then (1 : ℝ) else 0) *
          ∑ k : Fin 7,
            Option.elim (transStep7Plaqs_s2 y (transChainParity_s2 μ r s) μ
              (transChainAxis_s2 s) k) 0
              (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
  have hmod1 : (mkFineSite_s1 (y, r) μ).val % 2 = 1 := by
    rw [mkFineSite_val_s1, hr1]; omega
  have hcy : blockCoarseSite (mkFineSite_s1 (y, r)) = y := by
    funext α; apply ZMod.val_injective
    rw [blockCoarseSite_val_s1, mkFineSite_val_s1]
    have := (r α).isLt; omega
  have hir_eq :
      prolongCoarseConfig (rgDecimatedGaugeConfig U) (mkFineSite_s1 (y, r), μ) =
        rgDecimatedGaugeConfig U (y, μ) := by
    unfold prolongCoarseConfig
    simp [hmod1, hcy]
  have hfrob_eq :
      frobNormSq ((interScaleFluctuation U (mkFineSite_s1 (y, r), μ)).1 - 1) =
        frobNormSq
          ((blockAxialGaugeFix U (mkFineSite_s1 (y, r), μ)).1 -
            (rgDecimatedGaugeConfig U (y, μ)).1) := by
    unfold interScaleFluctuation
    rw [← frobNormSq_sub_eq_mul_inv_sub_one_s2, hir_eq]
  rw [hfrob_eq]
  let q₀ := transChainParity_s2 μ r 0
  let q₁ := transChainParity_s2 μ r 1
  let q₂ := transChainParity_s2 μ r 2
  let q₃ := transChainParity_s2 μ r 3
  let q₄ := transStepParity_s2 μ 0 q₃
  have hs0 := transStep_frobNormSq_le_s2 U y q₀ μ 3 hr1
  have hs1 := transStep_frobNormSq_le_s2 U y q₁ μ 2 hs0.1
  have hs2 := transStep_frobNormSq_le_s2 U y q₂ μ 1 hs1.1
  have hs3 := transStep_frobNormSq_le_s2 U y q₃ μ 0 hs2.1
  have hq₄_site : mkFineSite_s1 (y, q₄) = shiftSite (embedEvenSite y) μ := by
    have h0_zero : mkFineSite_s1 (y, fun _ => 0) = embedEvenSite y := by
      funext α; apply ZMod.val_injective
      rw [mkFineSite_val_s1, embedEvenSite_val_s1]; simp
    rw [← h0_zero, mkFineSite_shiftSite_of_parity_zero_s2 y (fun _ => 0) μ rfl]
    congr 1; refine Prod.ext rfl ?_
    funext α; apply Fin.ext
    dsimp only [q₄, q₃, transChainParity_s2]
    simp only [transStepParity_eval_s2]
    have hα_cases : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
    by_cases hαμ : α = μ
    · subst hαμ
      rcases hα_cases with rfl | rfl | rfl | rfl <;> simpa using hr1
    · rcases hα_cases with rfl | rfl | rfl | rfl <;> simp [hαμ]
  let M0 := (blockAxialGaugeFix U (mkFineSite_s1 (y, q₀), μ)).1
  let M1 := (blockAxialGaugeFix U (mkFineSite_s1 (y, q₁), μ)).1
  let M2 := (blockAxialGaugeFix U (mkFineSite_s1 (y, q₂), μ)).1
  let M3 := (blockAxialGaugeFix U (mkFineSite_s1 (y, q₃), μ)).1
  let M4 := (blockAxialGaugeFix U (mkFineSite_s1 (y, q₄), μ)).1
  let Mir := (rgDecimatedGaugeConfig U (y, μ)).1
  let d0 := Real.sqrt (frobNormSq (M0 - M1))
  let d1 := Real.sqrt (frobNormSq (M1 - M2))
  let d2 := Real.sqrt (frobNormSq (M2 - M3))
  let d3 := Real.sqrt (frobNormSq (M3 - M4))
  let d4 := Real.sqrt (frobNormSq
    ((blockAxialGaugeFix U (shiftSite (embedEvenSite y) μ, μ)).1 - Mir))
  have htri :
      Real.sqrt (frobNormSq
        ((blockAxialGaugeFix U (mkFineSite_s1 (y, r), μ)).1 - Mir)) ≤
        d0 + d1 + d2 + d3 + d4 := by
    have ht0 : Real.sqrt (frobNormSq (M0 - Mir)) ≤ d0 + Real.sqrt (frobNormSq (M1 - Mir)) :=
      sqrt_frobNormSq_sub_le_s2 M0 M1 Mir
    have ht1 : Real.sqrt (frobNormSq (M1 - Mir)) ≤ d1 + Real.sqrt (frobNormSq (M2 - Mir)) :=
      sqrt_frobNormSq_sub_le_s2 M1 M2 Mir
    have ht2 : Real.sqrt (frobNormSq (M2 - Mir)) ≤ d2 + Real.sqrt (frobNormSq (M3 - Mir)) :=
      sqrt_frobNormSq_sub_le_s2 M2 M3 Mir
    have ht3 : Real.sqrt (frobNormSq (M3 - Mir)) ≤ d3 + d4 := by
      have h := sqrt_frobNormSq_sub_le_s2 M3 M4 Mir
      have hd4_eq : Real.sqrt (frobNormSq (M4 - Mir)) = d4 := by
        dsimp only [M4, d4]; rw [hq₄_site]
      rwa [hd4_eq] at h
    have hM0 : Real.sqrt (frobNormSq
        ((blockAxialGaugeFix U (mkFineSite_s1 (y, r), μ)).1 - Mir)) =
        Real.sqrt (frobNormSq (M0 - Mir)) := rfl
    rw [hM0]
    linarith only [ht0, ht1, ht2, ht3]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
  have h5 : (d0 + d1 + d2 + d3 + d4) ^ 2 ≤
      5 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) := by
    nlinarith [sq_nonneg (d0 - d1), sq_nonneg (d0 - d2), sq_nonneg (d0 - d3),
      sq_nonneg (d0 - d4), sq_nonneg (d1 - d2), sq_nonneg (d1 - d3),
      sq_nonneg (d1 - d4), sq_nonneg (d2 - d3), sq_nonneg (d2 - d4),
      sq_nonneg (d3 - d4)]
  have hd0 : d0 ^ 2 ≤ (if (3 : Fin 4) ≠ μ then (1 : ℝ) else 0) *
      (9 * ∑ k : Fin 7, Option.elim (transStep7Plaqs_s2 y q₀ μ 3 k) 0
        (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) := by
    rw [Real.sq_sqrt (frobNormSq_nonneg _)]; exact hs0.2
  have hd1 : d1 ^ 2 ≤ (if (2 : Fin 4) ≠ μ then (1 : ℝ) else 0) *
      (9 * ∑ k : Fin 7, Option.elim (transStep7Plaqs_s2 y q₁ μ 2 k) 0
        (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) := by
    rw [Real.sq_sqrt (frobNormSq_nonneg _)]; exact hs1.2
  have hd2 : d2 ^ 2 ≤ (if (1 : Fin 4) ≠ μ then (1 : ℝ) else 0) *
      (9 * ∑ k : Fin 7, Option.elim (transStep7Plaqs_s2 y q₂ μ 1 k) 0
        (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) := by
    rw [Real.sq_sqrt (frobNormSq_nonneg _)]; exact hs2.2
  have hd3 : d3 ^ 2 ≤ (if (0 : Fin 4) ≠ μ then (1 : ℝ) else 0) *
      (9 * ∑ k : Fin 7, Option.elim (transStep7Plaqs_s2 y q₃ μ 0 k) 0
        (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) := by
    rw [Real.sq_sqrt (frobNormSq_nonneg _)]; exact hs3.2
  have hd4 : d4 ^ 2 ≤
      2 * frobNormSq ((rgCoarseGaugeConfig U (embedEvenSite y, μ)).1 -
            (U (embedEvenSite y, μ)).1) +
      2 * frobNormSq ((rgCoarseGaugeConfig U (shiftSite (embedEvenSite y) μ, μ)).1 -
            (U (shiftSite (embedEvenSite y) μ, μ)).1) := by
    rw [Real.sq_sqrt (frobNormSq_nonneg _)]; exact boundaryBase_frobNormSq_le_s2 U y μ
  have hle1 : frobNormSq
      ((blockAxialGaugeFix U (mkFineSite_s1 (y, r), μ)).1 - Mir) ≤
      5 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2 + d4 ^ 2) := le_trans hsq h5
  have hfin4 :
      (∑ s : Fin 4,
        (if transChainAxis_s2 s ≠ μ then (1 : ℝ) else 0) *
          ∑ k : Fin 7,
            Option.elim (transStep7Plaqs_s2 y (transChainParity_s2 μ r s) μ
              (transChainAxis_s2 s) k) 0
              (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) =
      (if (3 : Fin 4) ≠ μ then (1 : ℝ) else 0) *
        (∑ k : Fin 7, Option.elim (transStep7Plaqs_s2 y q₀ μ 3 k) 0
          (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) +
      (if (2 : Fin 4) ≠ μ then (1 : ℝ) else 0) *
        (∑ k : Fin 7, Option.elim (transStep7Plaqs_s2 y q₁ μ 2 k) 0
          (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) +
      (if (1 : Fin 4) ≠ μ then (1 : ℝ) else 0) *
        (∑ k : Fin 7, Option.elim (transStep7Plaqs_s2 y q₂ μ 1 k) 0
          (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) +
      (if (0 : Fin 4) ≠ μ then (1 : ℝ) else 0) *
        (∑ k : Fin 7, Option.elim (transStep7Plaqs_s2 y q₃ μ 0 k) 0
          (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) := by
    rw [Fin.sum_univ_four]; rfl
  rw [hfin4]
  linarith only [hle1, hd0, hd1, hd2, hd3, hd4]

private theorem sum_option_plaq_le_total_s2 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α))
    (F : Site4D M → Option (Plaquette4D (fun α => 2 * M α)))
    (hinj : ∀ y₁ y₂ p, F y₁ = some p → F y₂ = some p → y₁ = y₂) :
    (∑ y : Site4D M,
      Option.elim (F y) 0 (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) ≤
    ∑ p : Plaquette4D (fun α => 2 * M α), frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
  let g : Plaquette4D (fun α => 2 * M α) → ℝ :=
    fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)
  have hrew : ∀ y : Site4D M,
      Option.elim (F y) 0 g =
        ∑ p : Plaquette4D (fun α => 2 * M α), if F y = some p then g p else 0 := by
    intro y
    cases F y with
    | none =>
        dsimp only [Option.elim]
        symm
        exact Finset.sum_eq_zero fun _ _ => rfl
    | some p₀ =>
        dsimp only [Option.elim]
        have hite : (∑ p : Plaquette4D (fun α => 2 * M α),
            if some p₀ = some p then g p else 0) =
            ∑ p : Plaquette4D (fun α => 2 * M α), if p₀ = p then g p else 0 :=
          Finset.sum_congr rfl fun p _ => by simp only [Option.some.injEq]
        rw [hite, Finset.sum_ite_eq Finset.univ p₀ g]
        split_ifs with hmem
        · rfl
        · exact False.elim (hmem (Finset.mem_univ p₀))
  change (∑ y : Site4D M, Option.elim (F y) 0 g) ≤ ∑ p : Plaquette4D (fun α => 2 * M α), g p
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard :
      ((Finset.univ : Finset (Site4D M)).filter (fun y => F y = some p)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun y₁ hy₁ y₂ hy₂ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    exact hinj y₁ y₂ p hy₁ hy₂
  have hcard_r :
      (((Finset.univ : Finset (Site4D M)).filter (fun y => F y = some p)).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  calc (((Finset.univ : Finset (Site4D M)).filter (fun y => F y = some p)).card : ℝ) * g p
      ≤ 1 * g p := mul_le_mul_of_nonneg_right hcard_r (frobNormSq_nonneg _)
    _ = g p := one_mul _

private theorem sum_boundary_pair_le_total_links_s2 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (f : Link4D (fun α => 2 * M α) → ℝ) (hf : ∀ e, 0 ≤ f e) (μ : Fin 4) :
    (∑ y : Site4D M,
      (f (embedEvenSite y, μ) + f (shiftSite (embedEvenSite y) μ, μ))) ≤
    ∑ e : Link4D (fun α => 2 * M α), f e := by
  let emb : (Site4D M × Bool) ↪ Link4D (fun α => 2 * M α) :=
    { toFun := fun yb =>
        if yb.2 then (shiftSite (embedEvenSite yb.1) μ, μ) else (embedEvenSite yb.1, μ)
      inj' := by
        rintro ⟨y₁, b₁⟩ ⟨y₂, b₂⟩ h
        dsimp only at h
        have hpar : ∀ y : Site4D M,
            (embedEvenSite y μ).val % 2 = 0 ∧
            (shiftSite (embedEvenSite y) μ μ).val % 2 = 1 := fun y => by
          have h0 : (embedEvenSite y μ).val % 2 = 0 := by rw [embedEvenSite_val_s1]; omega
          refine ⟨h0, ?_⟩
          rw [shiftSite_parity_flip_s1, h0]
        cases b₁ <;> cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true] at h
          have hc := congrArg blockCoarseSite h
          rw [blockCoarseSite_embedEvenSite_s1, blockCoarseSite_embedEvenSite_s1] at hc
          exact Prod.ext hc rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true] at h
          have hv := congrArg (fun z : Site4D (fun α => 2 * M α) => (z μ).val % 2) h
          dsimp only at hv
          rw [(hpar y₁).1, (hpar y₂).2] at hv
          omega
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true] at h
          have hv := congrArg (fun z : Site4D (fun α => 2 * M α) => (z μ).val % 2) h
          dsimp only at hv
          rw [(hpar y₁).2, (hpar y₂).1] at hv
          omega
        · simp only [↓reduceIte, Prod.mk.injEq, and_true] at h
          have hc := congrArg blockCoarseSite h
          have h01 : (embedEvenSite y₁ μ).val % 2 = 0 := (hpar y₁).1
          have h02 : (embedEvenSite y₂ μ).val % 2 = 0 := (hpar y₂).1
          rw [blockCoarseSite_shiftSite_of_even_s1 _ μ h01,
            blockCoarseSite_shiftSite_of_even_s1 _ μ h02,
            blockCoarseSite_embedEvenSite_s1, blockCoarseSite_embedEvenSite_s1] at hc
          exact Prod.ext hc rfl }
  have hrew :
      (∑ y : Site4D M,
        (f (embedEvenSite y, μ) + f (shiftSite (embedEvenSite y) μ, μ))) =
      ∑ p ∈ (Finset.univ : Finset (Site4D M × Bool)).map emb, f p := by
    rw [Finset.sum_map, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_bool]
    change f (embedEvenSite y, μ) + f (shiftSite (embedEvenSite y) μ, μ) =
      f (shiftSite (embedEvenSite y) μ, μ) + f (embedEvenSite y, μ)
    exact add_comm _ _
  rw [hrew]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hf e)

private theorem global_interScaleFluctuation_sum_le_drift_and_plaqs_s2
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) :
    (∑ e : Link4D (fun α => 2 * M α), frobNormSq ((interScaleFluctuation U e).1 - 1)) ≤
      320 * (∑ e : Link4D (fun α => 2 * M α),
        frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) +
      30528 * (∑ p : Plaquette4D (fun α => 2 * M α),
        frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
  let linkEquiv : (((Fin 4 → Fin 2) × Fin 4) × Site4D M) ≃ Link4D (fun α => 2 * M α) :=
    ((Equiv.prodComm (Site4D M) ((Fin 4 → Fin 2) × Fin 4)).symm).trans
      (((Equiv.prodAssoc (Site4D M) (Fin 4 → Fin 2) (Fin 4)).symm).trans
        (Equiv.prodCongr (blockSiteEquiv_s1 M) (Equiv.refl (Fin 4))))
  let D : ℝ := ∑ e : Link4D (fun α => 2 * M α),
    frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)
  let P : ℝ := ∑ p : Plaquette4D (fun α => 2 * M α),
    frobNormSq ((plaquetteHolonomy U p).1 - 1)
  rw [← Fintype.sum_equiv linkEquiv _
    (fun e => frobNormSq ((interScaleFluctuation U e).1 - 1)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hchan : ∀ rm : (Fin 4 → Fin 2) × Fin 4,
      (∑ y : Site4D M,
        frobNormSq ((interScaleFluctuation U (mkFineSite_s1 (y, rm.1), rm.2)).1 - 1)) ≤
      if (rm.1 rm.2).val = 1 then 10 * D + 945 * P else 9 * P := by
    rintro ⟨r, μ⟩
    dsimp only
    by_cases hr1 : (r μ).val = 1
    · simp only [hr1, ↓reduceIte]
      have hsum_le :
          (∑ y : Site4D M,
            frobNormSq ((interScaleFluctuation U (mkFineSite_s1 (y, r), μ)).1 - 1)) ≤
          10 * (∑ y : Site4D M,
            (frobNormSq ((rgCoarseGaugeConfig U (embedEvenSite y, μ)).1 -
                (U (embedEvenSite y, μ)).1) +
              frobNormSq ((rgCoarseGaugeConfig U (shiftSite (embedEvenSite y) μ, μ)).1 -
                (U (shiftSite (embedEvenSite y) μ, μ)).1))) +
          45 * ∑ s : Fin 4,
            (if transChainAxis_s2 s ≠ μ then (1 : ℝ) else 0) *
              ∑ k : Fin 7, ∑ y : Site4D M,
                Option.elim (transStep7Plaqs_s2 y (transChainParity_s2 μ r s) μ
                  (transChainAxis_s2 s) k) 0
                  (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
        calc (∑ y : Site4D M,
              frobNormSq ((interScaleFluctuation U (mkFineSite_s1 (y, r), μ)).1 - 1))
            ≤ ∑ y : Site4D M,
                (10 * frobNormSq ((rgCoarseGaugeConfig U (embedEvenSite y, μ)).1 -
                      (U (embedEvenSite y, μ)).1) +
                 10 * frobNormSq ((rgCoarseGaugeConfig U (shiftSite (embedEvenSite y) μ, μ)).1 -
                      (U (shiftSite (embedEvenSite y) μ, μ)).1) +
                 45 * ∑ s : Fin 4,
                   (if transChainAxis_s2 s ≠ μ then (1 : ℝ) else 0) *
                     ∑ k : Fin 7,
                       Option.elim (transStep7Plaqs_s2 y (transChainParity_s2 μ r s) μ
                         (transChainAxis_s2 s) k) 0
                         (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) :=
              Finset.sum_le_sum fun y _ => interBlock_link_frobNormSq_le_s2 U y r μ hr1
          _ = _ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 1
              · ring
              · congr 1
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [← Finset.mul_sum, Finset.sum_comm]
      have hdr := sum_boundary_pair_le_total_links_s2
        (fun e => frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1))
        (fun _ => frobNormSq_nonneg _) μ
      have hpl_s : ∀ s : Fin 4,
          (∑ k : Fin 7, ∑ y : Site4D M,
            Option.elim (transStep7Plaqs_s2 y (transChainParity_s2 μ r s) μ
              (transChainAxis_s2 s) k) 0
              (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) ≤ 7 * P := by
        intro s
        calc (∑ k : Fin 7, ∑ y : Site4D M,
              Option.elim (transStep7Plaqs_s2 y (transChainParity_s2 μ r s) μ
                (transChainAxis_s2 s) k) 0
                (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)))
            ≤ ∑ _k : Fin 7, P :=
              Finset.sum_le_sum fun k _ =>
                sum_option_plaq_le_total_s2 U _
                  (transStep7Plaqs_inj_s2 (transChainParity_s2 μ r s) μ (transChainAxis_s2 s) k)
          _ = 7 * P := by simp [Finset.sum_const, nsmul_eq_mul]
      have h3axes :
          (∑ s : Fin 4, (if transChainAxis_s2 s ≠ μ then (1 : ℝ) else 0)) = 3 := by
        fin_cases μ <;> norm_num [Fin.sum_univ_four, transChainAxis_s2]
      have h45_le :
          (∑ s : Fin 4,
            (if transChainAxis_s2 s ≠ μ then (1 : ℝ) else 0) *
              ∑ k : Fin 7, ∑ y : Site4D M,
                Option.elim (transStep7Plaqs_s2 y (transChainParity_s2 μ r s) μ
                  (transChainAxis_s2 s) k) 0
                  (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) ≤ 21 * P := by
        calc _ ≤ ∑ s : Fin 4, (if transChainAxis_s2 s ≠ μ then (1 : ℝ) else 0) * (7 * P) := by
              refine Finset.sum_le_sum fun s _ => ?_
              refine mul_le_mul_of_nonneg_left (hpl_s s) ?_
              split_ifs <;> positivity
          _ = (∑ s : Fin 4, (if transChainAxis_s2 s ≠ μ then (1 : ℝ) else 0)) * (7 * P) := by
              rw [← Finset.sum_mul]
          _ = 21 * P := by rw [h3axes]; ring
      dsimp only [D, P] at hdr h45_le ⊢
      linarith [hsum_le, hdr, h45_le]
    · have hr0 : (r μ).val = 0 := by have := (r μ).isLt; omega
      simp only [hr1, ↓reduceIte]
      have heq_case1 : ∀ y : Site4D M,
          frobNormSq ((interScaleFluctuation U (mkFineSite_s1 (y, r), μ)).1 - 1) =
            frobNormSq ((blockAxialGaugeFix U (mkFineSite_s1 (y, r), μ)).1 - 1) := by
        intro y
        have hm0 : (mkFineSite_s1 (y, r) μ).val % 2 = 0 := by
          rw [mkFineSite_val_s1, hr0]; omega
        have hir1 : prolongCoarseConfig (rgDecimatedGaugeConfig U) (mkFineSite_s1 (y, r), μ) = 1 := by
          unfold prolongCoarseConfig; simp [hm0]
        unfold interScaleFluctuation
        rw [hir1, inv_one, mul_one]
      simp_rw [heq_case1]
      calc (∑ y : Site4D M,
            frobNormSq ((blockAxialGaugeFix U (mkFineSite_s1 (y, r), μ)).1 - 1))
          ≤ ∑ y : Site4D M,
              3 * ∑ j : Fin 3,
                Option.elim (intraLinkPlaqs_s2 y r μ j) 0
                  (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) :=
            Finset.sum_le_sum fun y _ => intraBlock_link_frobNormSq_le_s2 U y r μ hr0
        _ = 3 * ∑ j : Fin 3, ∑ y : Site4D M,
              Option.elim (intraLinkPlaqs_s2 y r μ j) 0
                (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ 3 * ∑ _j : Fin 3, P := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by positivity)
            exact sum_option_plaq_le_total_s2 U _ fun y₁ y₂ p h1 h2 =>
              (intraLinkPlaqs_coarseSite_s2 y₁ r μ j h1).symm.trans
                (intraLinkPlaqs_coarseSite_s2 y₂ r μ j h2)
        _ = 9 * P := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hcard1 :
      ((Finset.univ : Finset ((Fin 4 → Fin 2) × Fin 4)).filter
        (fun rm => (rm.1 rm.2).val = 1)).card = 32 := by decide
  have hcard0 :
      ((Finset.univ : Finset ((Fin 4 → Fin 2) × Fin 4)).filter
        (fun rm => ¬ ((rm.1 rm.2).val = 1))).card = 32 := by decide
  calc (∑ x : (Fin 4 → Fin 2) × Fin 4, ∑ y : Site4D M,
        frobNormSq ((interScaleFluctuation U (linkEquiv (x, y))).1 - 1))
      = ∑ rm : (Fin 4 → Fin 2) × Fin 4, ∑ y : Site4D M,
          frobNormSq ((interScaleFluctuation U (mkFineSite_s1 (y, rm.1), rm.2)).1 - 1) := rfl
    _ ≤ ∑ rm : (Fin 4 → Fin 2) × Fin 4,
          if (rm.1 rm.2).val = 1 then 10 * D + 945 * P else 9 * P :=
        Finset.sum_le_sum fun rm _ => hchan rm
    _ = 32 * (10 * D + 945 * P) + 32 * (9 * P) := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard1, hcard0,
          nsmul_eq_mul, nsmul_eq_mul]
        norm_num
    _ = 320 * D + 30528 * P := by ring

private theorem plaquetteHolonomy_frobNormSq_le_five_mul_s2 {N : ℕ} {L : Fin 4 → ℕ}
    (U' U : GaugeConfig N L) (p : Plaquette4D L) :
    frobNormSq ((plaquetteHolonomy U' p).1 - 1) ≤
      5 * frobNormSq ((plaquetteHolonomy U p).1 - 1) +
        5 * ∑ k : Fin 4,
          frobNormSq ((U' (plaquetteBoundaryLinks p k)).1 - (U (plaquetteBoundaryLinks p k)).1) := by
  let e0 := plaquetteBoundaryLinks p ⟨0, by decide⟩
  let e1 := plaquetteBoundaryLinks p ⟨1, by decide⟩
  let e2 := plaquetteBoundaryLinks p ⟨2, by decide⟩
  let e3 := plaquetteBoundaryLinks p ⟨3, by decide⟩
  have hdiff :
      Real.sqrt (frobNormSq ((plaquetteHolonomy U' p).1 - (plaquetteHolonomy U p).1)) ≤
        Real.sqrt (frobNormSq ((U' e0).1 - (U e0).1)) +
        Real.sqrt (frobNormSq ((U' e1).1 - (U e1).1)) +
        Real.sqrt (frobNormSq ((U' e2).1 - (U e2).1)) +
        Real.sqrt (frobNormSq ((U' e3).1 - (U e3).1)) := by
    unfold plaquetteHolonomy
    have h1 := sqrt_frobNormSq_mul_sub_mul_s2
      (U' e0 * U' e1 * (U' e2)⁻¹) (U e0 * U e1 * (U e2)⁻¹) ((U' e3)⁻¹) ((U e3)⁻¹)
    have h2 := sqrt_frobNormSq_mul_sub_mul_s2
      (U' e0 * U' e1) (U e0 * U e1) ((U' e2)⁻¹) ((U e2)⁻¹)
    have h3 := sqrt_frobNormSq_mul_sub_mul_s2 (U' e0) (U e0) (U' e1) (U e1)
    rw [frobNormSq_inv_sub_inv_s2] at h1 h2
    dsimp only [e0, e1, e2, e3, plaquetteBoundaryLinks] at h1 h2 h3 ⊢
    linarith only [h1, h2, h3]
  have htri :
      Real.sqrt (frobNormSq ((plaquetteHolonomy U' p).1 - 1)) ≤
        Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1)) +
        Real.sqrt (frobNormSq ((U' e0).1 - (U e0).1)) +
        Real.sqrt (frobNormSq ((U' e1).1 - (U e1).1)) +
        Real.sqrt (frobNormSq ((U' e2).1 - (U e2).1)) +
        Real.sqrt (frobNormSq ((U' e3).1 - (U e3).1)) := by
    have hsp : (plaquetteHolonomy U' p).1 - 1 =
        ((plaquetteHolonomy U' p).1 - (plaquetteHolonomy U p).1) +
          ((plaquetteHolonomy U p).1 - 1) := by abel
    rw [hsp]
    have ha := sqrt_frobNormSq_add_le
      ((plaquetteHolonomy U' p).1 - (plaquetteHolonomy U p).1)
      ((plaquetteHolonomy U p).1 - 1)
    linarith only [ha, hdiff]
  let a0 := Real.sqrt (frobNormSq ((plaquetteHolonomy U p).1 - 1))
  let a1 := Real.sqrt (frobNormSq ((U' e0).1 - (U e0).1))
  let a2 := Real.sqrt (frobNormSq ((U' e1).1 - (U e1).1))
  let a3 := Real.sqrt (frobNormSq ((U' e2).1 - (U e2).1))
  let a4 := Real.sqrt (frobNormSq ((U' e3).1 - (U e3).1))
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
  have h5 : (a0 + a1 + a2 + a3 + a4) ^ 2 ≤
      5 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) := by
    nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
      sq_nonneg (a0 - a4), sq_nonneg (a1 - a2), sq_nonneg (a1 - a3),
      sq_nonneg (a1 - a4), sq_nonneg (a2 - a3), sq_nonneg (a2 - a4),
      sq_nonneg (a3 - a4)]
  have hle := le_trans hsq h5
  rw [Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _),
    Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (frobNormSq_nonneg _),
    Real.sq_sqrt (frobNormSq_nonneg _)] at hle
  have hfin4 :
      (∑ k : Fin 4,
        frobNormSq ((U' (plaquetteBoundaryLinks p k)).1 - (U (plaquetteBoundaryLinks p k)).1)) =
      frobNormSq ((U' e0).1 - (U e0).1) +
      frobNormSq ((U' e1).1 - (U e1).1) +
      frobNormSq ((U' e2).1 - (U e2).1) +
      frobNormSq ((U' e3).1 - (U e3).1) := by
    rw [Fin.sum_univ_four]; rfl
  rw [hfin4]
  linarith only [hle]

private theorem wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 {N : ℕ} (hN1 : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) (U : GaugeConfig N L) :
    wilsonAction β U =
      (β / (2 * (N : ℝ))) *
        ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
  unfold wilsonAction
  have hsum :
      (∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) =
        (1 / (2 * (N : ℝ))) *
          ∑ p : Plaquette4D L, frobNormSq ((plaquetteHolonomy U p).1 - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)]
    ring
  rw [hsum]; ring

private theorem effective_action_sandwich_s2 {N : ℕ} (hN1 : 1 ≤ N)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig N (fun α => 2 * M α)) :
    wilsonAction β U ≤
      20 * wilsonAction β (rgDecimatedGaugeConfig U) +
        ((15 * β) / (N : ℝ)) *
          ∑ e : Link4D (fun α => 2 * M α), frobNormSq ((interScaleFluctuation U e).1 - 1) ∧
    4 * wilsonAction β (rgDecimatedGaugeConfig U) ≤
      5 * wilsonAction β U +
        ((15 * β) / (N : ℝ)) *
          ∑ e : Link4D (fun α => 2 * M α), frobNormSq ((interScaleFluctuation U e).1 - 1) := by
  have hL2 : ∀ α : Fin 4, 2 ≤ 2 * M α := fun α => by
    have hM1 : 1 ≤ M α := Nat.pos_of_ne_zero (NeZero.ne (M α))
    omega
  let U_blk := blockAxialGaugeFix U
  let U_ir := prolongCoarseConfig (rgDecimatedGaugeConfig U)
  let g : Link4D (fun α => 2 * M α) → ℝ :=
    fun e => frobNormSq ((interScaleFluctuation U e).1 - 1)
  have hg_eq : ∀ e : Link4D (fun α => 2 * M α),
      frobNormSq ((U_blk e).1 - (U_ir e).1) = g e := fun e => by
    dsimp only [U_blk, U_ir, g, interScaleFluctuation]
    exact frobNormSq_sub_eq_mul_inv_sub_one_s2 _ _
  have hg_sym : ∀ e : Link4D (fun α => 2 * M α),
      frobNormSq ((U_ir e).1 - (U_blk e).1) = g e := fun e => by
    rw [frobNormSq_sub_comm_s2, hg_eq]
  have hdouble :
      (∑ p : Plaquette4D (fun α => 2 * M α),
        ∑ k : Fin 4, g (plaquetteBoundaryLinks p k)) ≤
      6 * ∑ e : Link4D (fun α => 2 * M α), g e := by
    have h1 :
        (∑ p : Plaquette4D (fun α => 2 * M α),
          ∑ k : Fin 4, g (plaquetteBoundaryLinks p k)) =
        ∑ p : Plaquette4D (fun α => 2 * M α), ∑ e ∈ boundaryFinset p, g e := by
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold boundaryFinset
      rw [Finset.sum_image fun _ _ _ _ h => plaquetteBoundaryLinks_injective hL2 p h]
    have h2 :
        (∑ p : Plaquette4D (fun α => 2 * M α), ∑ e ∈ boundaryFinset p, g e) =
          ∑ e : Link4D (fun α => 2 * M α), ((incidentPlaquettes e).card : ℝ) * g e := by
      have ha :
          (∑ p : Plaquette4D (fun α => 2 * M α), ∑ e ∈ boundaryFinset p, g e) =
            ∑ p : Plaquette4D (fun α => 2 * M α),
              ∑ e : Link4D (fun α => 2 * M α), if e ∈ boundaryFinset p then g e else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter]; congr 1; ext e; simp
      rw [ha, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_filter]
      have hinc : Finset.univ.filter (fun p => e ∈ boundaryFinset p) = incidentPlaquettes e := rfl
      rw [hinc, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_incidentPlaquettes_le_six e) (frobNormSq_nonneg _)
  have hact_blk : wilsonAction β U_blk = wilsonAction β U :=
    wilsonAction_gaugeTransform β (blockCornerHolonomy U) U
  have hact_ir : wilsonAction β U_ir = 4 * wilsonAction β (rgDecimatedGaugeConfig U) :=
    wilsonAction_prolongCoarseConfig_s1 hN1 β (rgDecimatedGaugeConfig U)
  have hfac_nn : 0 ≤ β / (2 * (N : ℝ)) := div_nonneg hβ (by positivity)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · have hpl :
        (∑ p : Plaquette4D (fun α => 2 * M α),
          frobNormSq ((plaquetteHolonomy U_blk p).1 - 1)) ≤
        5 * (∑ p : Plaquette4D (fun α => 2 * M α),
          frobNormSq ((plaquetteHolonomy U_ir p).1 - 1)) +
        30 * ∑ e : Link4D (fun α => 2 * M α), g e := by
      calc (∑ p : Plaquette4D (fun α => 2 * M α),
              frobNormSq ((plaquetteHolonomy U_blk p).1 - 1))
          ≤ ∑ p : Plaquette4D (fun α => 2 * M α),
              (5 * frobNormSq ((plaquetteHolonomy U_ir p).1 - 1) +
                5 * ∑ k : Fin 4, g (plaquetteBoundaryLinks p k)) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have h5 := plaquetteHolonomy_frobNormSq_le_five_mul_s2 U_blk U_ir p
            simp_rw [hg_eq] at h5
            exact h5
        _ = 5 * (∑ p, frobNormSq ((plaquetteHolonomy U_ir p).1 - 1)) +
              5 * (∑ p, ∑ k : Fin 4, g (plaquetteBoundaryLinks p k)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 5 * (∑ p, frobNormSq ((plaquetteHolonomy U_ir p).1 - 1)) +
              30 * ∑ e, g e := by linarith [hdouble]
    rw [← hact_blk, wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β U_blk]
    have hir_w := wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β U_ir
    calc (β / (2 * (N : ℝ))) *
          (∑ p, frobNormSq ((plaquetteHolonomy U_blk p).1 - 1))
        ≤ (β / (2 * (N : ℝ))) *
            (5 * (∑ p, frobNormSq ((plaquetteHolonomy U_ir p).1 - 1)) +
              30 * ∑ e, g e) :=
          mul_le_mul_of_nonneg_left hpl hfac_nn
      _ = 5 * ((β / (2 * (N : ℝ))) * ∑ p, frobNormSq ((plaquetteHolonomy U_ir p).1 - 1)) +
            ((15 * β) / (N : ℝ)) * ∑ e, g e := by
          field_simp [hN_ne]; ring
      _ = 20 * wilsonAction β (rgDecimatedGaugeConfig U) +
            ((15 * β) / (N : ℝ)) * ∑ e, g e := by
          rw [← hir_w, hact_ir]; ring
  · have hpl :
        (∑ p : Plaquette4D (fun α => 2 * M α),
          frobNormSq ((plaquetteHolonomy U_ir p).1 - 1)) ≤
        5 * (∑ p : Plaquette4D (fun α => 2 * M α),
          frobNormSq ((plaquetteHolonomy U_blk p).1 - 1)) +
        30 * ∑ e : Link4D (fun α => 2 * M α), g e := by
      calc (∑ p : Plaquette4D (fun α => 2 * M α),
              frobNormSq ((plaquetteHolonomy U_ir p).1 - 1))
          ≤ ∑ p : Plaquette4D (fun α => 2 * M α),
              (5 * frobNormSq ((plaquetteHolonomy U_blk p).1 - 1) +
                5 * ∑ k : Fin 4, g (plaquetteBoundaryLinks p k)) := by
            refine Finset.sum_le_sum fun p _ => ?_
            have h5 := plaquetteHolonomy_frobNormSq_le_five_mul_s2 U_ir U_blk p
            simp_rw [hg_sym] at h5
            exact h5
        _ = 5 * (∑ p, frobNormSq ((plaquetteHolonomy U_blk p).1 - 1)) +
              5 * (∑ p, ∑ k : Fin 4, g (plaquetteBoundaryLinks p k)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 5 * (∑ p, frobNormSq ((plaquetteHolonomy U_blk p).1 - 1)) +
              30 * ∑ e, g e := by linarith [hdouble]
    rw [← hact_ir, wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β U_ir]
    have hblk_w := wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β U_blk
    calc (β / (2 * (N : ℝ))) *
          (∑ p, frobNormSq ((plaquetteHolonomy U_ir p).1 - 1))
        ≤ (β / (2 * (N : ℝ))) *
            (5 * (∑ p, frobNormSq ((plaquetteHolonomy U_blk p).1 - 1)) +
              30 * ∑ e, g e) :=
          mul_le_mul_of_nonneg_left hpl hfac_nn
      _ = 5 * ((β / (2 * (N : ℝ))) * ∑ p, frobNormSq ((plaquetteHolonomy U_blk p).1 - 1)) +
            ((15 * β) / (N : ℝ)) * ∑ e, g e := by
          field_simp [hN_ne]; ring
      _ = 5 * wilsonAction β U +
            ((15 * β) / (N : ℝ)) * ∑ e, g e := by
          rw [← hblk_w, hact_blk]

private theorem global_interScaleFluctuation_coercivity_s2 {N : ℕ} (hN1 : 1 ≤ N)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {β : ℝ} (hβ : 0 < β) (U : GaugeConfig N (fun α => 2 * M α)) :
    (∑ e : Link4D (fun α => 2 * M α), frobNormSq ((interScaleFluctuation U e).1 - 1)) ≤
      ((706176 * (N : ℝ) ^ 2) / β) * wilsonAction β U := by
  have hL2 : ∀ α : Fin 4, 2 ≤ 2 * M α := fun α => by
    have hM1 : 1 ≤ M α := Nat.pos_of_ne_zero (NeZero.ne (M α))
    omega
  have hdr :=
    ((rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability
      (N := N) (L := fun α => 2 * M α)).2.2.2 hN1 hL2).1 hβ U
  have hact_eq := wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β U
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hpl_eq :
      (∑ p : Plaquette4D (fun α => 2 * M α), frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
        ((2 * (N : ℝ)) / β) * wilsonAction β U := by
    rw [hact_eq]
    field_simp [hβ_ne, ne_of_gt hN_pos]
  have hact_nn : 0 ≤ wilsonAction β U := by
    rw [hact_eq]
    exact mul_nonneg (div_nonneg (le_of_lt hβ) (by positivity))
      (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _)
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    nlinarith
  have hpl_le :
      ((2 * (N : ℝ)) / β) * wilsonAction β U ≤
        ((2 * (N : ℝ) ^ 2) / β) * wilsonAction β U := by
    refine mul_le_mul_of_nonneg_right ?_ hact_nn
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hβ)
    linarith
  have hglob := global_interScaleFluctuation_sum_le_drift_and_plaqs_s2 U
  calc (∑ e : Link4D (fun α => 2 * M α), frobNormSq ((interScaleFluctuation U e).1 - 1))
      ≤ 320 * (∑ e, frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) +
          30528 * (∑ p, frobNormSq ((plaquetteHolonomy U p).1 - 1)) := hglob
    _ ≤ 320 * (((2016 * (N : ℝ) ^ 2) / β) * wilsonAction β U) +
          30528 * (((2 * (N : ℝ) ^ 2) / β) * wilsonAction β U) := by
        rw [hpl_eq]
        linarith [hdr, hpl_le]
    _ = ((706176 * (N : ℝ) ^ 2) / β) * wilsonAction β U := by ring

private theorem interScaleFluctuation_flat_section_s2 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (U : GaugeConfig N (fun α => 2 * M α))
    (hflat : ∀ p : Plaquette4D (fun α => 2 * M α), plaquetteHolonomy U p = 1) :
    (∀ e : Link4D (fun α => 2 * M α), interScaleFluctuation U e = 1) ∧
    blockAxialGaugeFix U = prolongCoarseConfig (rgDecimatedGaugeConfig U) := by
  have hrg : rgCoarseGaugeConfig U = U :=
    ((rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability
      (N := N) (L := fun α => 2 * M α)).2.2.1 U).1 hflat 1
  have h0 : frobNormSq ((1 : Matrix (Fin N) (Fin N) ℂ) - 1) = 0 := by
    rw [sub_self]; unfold frobNormSq; simp
  have hdr0 : (∑ e : Link4D (fun α => 2 * M α),
      frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) = 0 := by
    rw [hrg]
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [sub_self]; unfold frobNormSq; simp
  have hpl0 : (∑ p : Plaquette4D (fun α => 2 * M α),
      frobNormSq ((plaquetteHolonomy U p).1 - 1)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [hflat p]; exact h0
  have hsum_le := global_interScaleFluctuation_sum_le_drift_and_plaqs_s2 U
  rw [hdr0, hpl0] at hsum_le
  have hsum0 :
      (∑ e : Link4D (fun α => 2 * M α), frobNormSq ((interScaleFluctuation U e).1 - 1)) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _)
  have hall1 : ∀ e : Link4D (fun α => 2 * M α), interScaleFluctuation U e = 1 := by
    intro e
    have he0 : frobNormSq ((interScaleFluctuation U e).1 - 1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => frobNormSq_nonneg _).mp hsum0 e
        (Finset.mem_univ e)
    apply Subtype.ext
    exact (frobNormSq_eq_zero_iff_eq_s2 _ _).mp he0
  refine ⟨hall1, funext fun e => ?_⟩
  have hfact :
      blockAxialGaugeFix U e =
        interScaleFluctuation U e * prolongCoarseConfig (rgDecimatedGaugeConfig U) e := by
    unfold interScaleFluctuation; group
  rw [hfact, hall1 e, one_mul]

/-- **Covariant Inter-Scale RG Fluctuation Separation, 4D-Volume-Free Ultraviolet Mass Coercivity,
and Two-Sided Effective Wilson Action Sandwich Theorem**:
1. **Exact Multiplicative Scale Factorization & Coarse-Adjoint Local `SU(N)` Gauge Covariance**:
   - `Measurable (interScaleFluctuation (N := N) (M := M))`;
   - `blockAxialGaugeFix U e = interScaleFluctuation U e * prolongCoarseConfig (rgDecimatedGaugeConfig U) e`
     for every `U` and every fine link `e : Link4D (fun α => 2 * M α)`;
   - Under any fine local `SU(N)` gauge transformation `γ : Site4D (fun α => 2 * M α) → SUN N`,
     `interScaleFluctuation` transforms by **same-site** coarse-block adjoint conjugation
     `prolongCoarseGauge (fun y => γ (embedEvenSite y)) e.1 * interScaleFluctuation U e * (prolongCoarseGauge (fun y => γ (embedEvenSite y)) e.1)⁻¹`,
     so `frobNormSq ((interScaleFluctuation U e).1 - 1)` is strictly locally `SU(N)` gauge-invariant
     link-by-link.
2. **Complete Tree, Commuting-Toron, and Flat-Moduli Annihilation (Bijective Moduli Split)**:
   - `interScaleFluctuation U e = 1` on all `15 ∏_α M_α` intra-block spanning-tree links
     (`isBlockTreeLink e = true`);
   - `interScaleFluctuation (toronFlatConfig W) e = 1` for every commuting `4`-tuple
     `W : Fin 4 → SUN N` (`∀ {μ ν}, μ < ν → W μ * W ν = W ν * W μ`);
   - Whenever `∀ p, plaquetteHolonomy U p = 1`, `∀ e, interScaleFluctuation U e = 1` and
     `blockAxialGaugeFix U = prolongCoarseConfig (rgDecimatedGaugeConfig U)` (proving that
     `rgDecimatedGaugeConfig` and `prolongCoarseConfig` are mutually inverse up to local `SU(N)`
     gauge transformations on the full flat-connection moduli space).
3. **Unconditional 4D-Volume-Independent (`M`-Free!) Global Ultraviolet Mass Coercivity**:
   For `1 ≤ N` and `0 < β` (across **all** `[∀ α, NeZero (M α)]`, with zero small-field hypothesis):
   `∑_{e : Link4D (2M)} ‖(interScaleFluctuation U e).1 - I_N‖_F² ≤ ((706176 N²) / β) wilsonAction β U`.
4. **Two-Sided Effective Wilson Action Sandwich & Exact Zero-Action Vacuum Equivalence**:
   For `1 ≤ N` and `0 ≤ β`:
   - `wilsonAction β U ≤ 20 * wilsonAction β (rgDecimatedGaugeConfig U) + ((15 β) / N) ∑_e ‖δU(e) - I_N‖_F²`;
   - `4 * wilsonAction β (rgDecimatedGaugeConfig U) ≤ 5 * wilsonAction β U + ((15 β) / N) ∑_e ‖δU(e) - I_N‖_F²`;
   - For `0 < β`: `wilsonAction β U = 0 ↔ wilsonAction β (rgDecimatedGaugeConfig U) = 0 ∧ ∀ e, interScaleFluctuation U e = 1`. -/
theorem interScaleFluctuation_adjointCovariance_volumeFree_coercivity_and_action_sandwich
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Measurable (interScaleFluctuation (N := N) (M := M)) ∧
    (∀ U : GaugeConfig N (fun α => 2 * M α),
      (∀ e : Link4D (fun α => 2 * M α),
        blockAxialGaugeFix U e =
          interScaleFluctuation U e * prolongCoarseConfig (rgDecimatedGaugeConfig U) e) ∧
      (∀ e : Link4D (fun α => 2 * M α),
        isBlockTreeLink e = true → interScaleFluctuation U e = 1) ∧
      (∀ (γ : Site4D (fun α => 2 * M α) → SUN N) (e : Link4D (fun α => 2 * M α)),
        interScaleFluctuation (gaugeTransform γ U) e =
          prolongCoarseGauge (fun y => γ (embedEvenSite y)) e.1 *
            interScaleFluctuation U e *
            (prolongCoarseGauge (fun y => γ (embedEvenSite y)) e.1)⁻¹ ∧
        frobNormSq ((interScaleFluctuation (gaugeTransform γ U) e).1 - 1) =
          frobNormSq ((interScaleFluctuation U e).1 - 1)) ∧
      ((∀ p : Plaquette4D (fun α => 2 * M α), plaquetteHolonomy U p = 1) →
        (∀ e : Link4D (fun α => 2 * M α), interScaleFluctuation U e = 1) ∧
        blockAxialGaugeFix U = prolongCoarseConfig (rgDecimatedGaugeConfig U))) ∧
    (∀ W : Fin 4 → SUN N,
      (∀ {μ ν : Fin 4}, μ < ν → W μ * W ν = W ν * W μ) →
      ∀ e : Link4D (fun α => 2 * M α),
        interScaleFluctuation (toronFlatConfig (L := fun α => 2 * M α) W) e = 1) ∧
    (1 ≤ N →
      (∀ {β : ℝ}, 0 < β → ∀ U : GaugeConfig N (fun α => 2 * M α),
        (∑ e : Link4D (fun α => 2 * M α), frobNormSq ((interScaleFluctuation U e).1 - 1)) ≤
          ((706176 * (N : ℝ) ^ 2) / β) * wilsonAction β U) ∧
      (∀ {β : ℝ}, 0 ≤ β → ∀ U : GaugeConfig N (fun α => 2 * M α),
        wilsonAction β U ≤
          20 * wilsonAction β (rgDecimatedGaugeConfig U) +
            ((15 * β) / (N : ℝ)) *
              ∑ e : Link4D (fun α => 2 * M α),
                frobNormSq ((interScaleFluctuation U e).1 - 1) ∧
        4 * wilsonAction β (rgDecimatedGaugeConfig U) ≤
          5 * wilsonAction β U +
            ((15 * β) / (N : ℝ)) *
              ∑ e : Link4D (fun α => 2 * M α),
                frobNormSq ((interScaleFluctuation U e).1 - 1)) ∧
      (∀ {β : ℝ}, 0 < β → ∀ U : GaugeConfig N (fun α => 2 * M α),
        wilsonAction β U = 0 ↔
          wilsonAction β (rgDecimatedGaugeConfig U) = 0 ∧
          ∀ e : Link4D (fun α => 2 * M α), interScaleFluctuation U e = 1)) := by
  refine ⟨measurable_interScaleFluctuation_s2,
    fun U => ⟨fun e => by unfold interScaleFluctuation; group,
      fun e he => interScaleFluctuation_eq_one_of_isBlockTreeLink_s2 U he,
      fun γ e => ⟨interScaleFluctuation_gaugeTransform_s2 γ U e,
        frobNormSq_interScaleFluctuation_gaugeTransform_s2 γ U e⟩,
      fun hflat => interScaleFluctuation_flat_section_s2 U hflat⟩,
    fun W hcomm e => interScaleFluctuation_toronFlatConfig_s2 W hcomm e,
    fun hN1 => ⟨fun hβ U => global_interScaleFluctuation_coercivity_s2 hN1 hβ U,
      fun hβ U => effective_action_sandwich_s2 hN1 hβ U,
      fun {β} hβ U => ?_⟩⟩
  constructor
  · intro hact0
    have hcoer := global_interScaleFluctuation_coercivity_s2 hN1 hβ U
    rw [hact0, mul_zero] at hcoer
    have hsum0 :
        (∑ e : Link4D (fun α => 2 * M α), frobNormSq ((interScaleFluctuation U e).1 - 1)) = 0 :=
      le_antisymm hcoer (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _)
    have hall1 : ∀ e : Link4D (fun α => 2 * M α), interScaleFluctuation U e = 1 := by
      intro e
      have he0 : frobNormSq ((interScaleFluctuation U e).1 - 1) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => frobNormSq_nonneg _).mp hsum0 e
          (Finset.mem_univ e)
      apply Subtype.ext
      exact (frobNormSq_eq_zero_iff_eq_s2 _ _).mp he0
    have hlow := (effective_action_sandwich_s2 hN1 (le_of_lt hβ) U).2
    rw [hact0, hsum0] at hlow
    have hdec_nn : 0 ≤ wilsonAction β (rgDecimatedGaugeConfig U) := by
      rw [wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β]
      exact mul_nonneg (div_nonneg (le_of_lt hβ) (by positivity))
        (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _)
    exact ⟨by linarith, hall1⟩
  · rintro ⟨hdec0, hall1⟩
    have hsum0 :
        (∑ e : Link4D (fun α => 2 * M α), frobNormSq ((interScaleFluctuation U e).1 - 1)) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [hall1 e]; exact frobNormSq_SUN_one_sub_one_s2
    have hup := (effective_action_sandwich_s2 hN1 (le_of_lt hβ) U).1
    rw [hdec0, hsum0, mul_zero, mul_zero, add_zero] at hup
    have hact_nn : 0 ≤ wilsonAction β U := by
      rw [wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β]
      exact mul_nonneg (div_nonneg (le_of_lt hβ) (by positivity))
        (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _)
    linarith

private theorem singleLink_interScaleFluctuation_peierls_and_moment_s2
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {β : ℝ}
    (hN : 2 ≤ N) (hM2 : ∀ α : Fin 4, 2 ≤ M α) (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ))
    (e : Link4D (fun α => 2 * M α)) :
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 36 →
      wilsonProb N (fun α => 2 * M α) β
          { U : GaugeConfig N (fun α => 2 * M α) |
            5985 * δ < frobNormSq ((interScaleFluctuation U e).1 - 1) } ≤
        33 * Real.exp (stage1CancelRate N - (β * δ) / (2 * (N : ℝ)))) ∧
    wilsonExpectation N (fun α => 2 * M α) β
        (fun U => frobNormSq ((interScaleFluctuation U e).1 - 1)) ≤
      (62370 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by
  have heven : ∀ α : Fin 4, (fun γ => 2 * M γ) α = 2 * M α := fun _ => rfl
  have hN1 : 1 ≤ N := by omega
  have hL1 : ∀ α : Fin 4, 1 ≤ 2 * M α := fun α => by have := hM2 α; omega
  have hZ_pos : 0 < partitionFunction N (fun α => 2 * M α) β :=
    partitionFunction_pos N (fun α => 2 * M α) β
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) :=
    continuous_boltzmannWeight β
  have hRG1 := (rgCoarseGaugeConfig_weakCoupling_perimeter_wilsonLoop_renormalization
    (N := N) (L := fun α => 2 * M α) hN heven hM2 hβ hlogLs).1
  have hsub_val : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
  have hsingle_plaq : ∀ q : Plaquette4D (fun α => 2 * M α),
      Continuous (fun U : GaugeConfig N (fun α => 2 * M α) =>
        frobNormSq ((plaquetteHolonomy U q).1 - 1)) ∧
      wilsonExpectation N (fun α => 2 * M α) β
        (fun U => frobNormSq ((plaquetteHolonomy U q).1 - 1)) ≤
        (2 * (N : ℝ) * stage1CancelRate N) / β ∧
      ∀ {δ : ℝ}, 0 < δ →
        wilsonProb N (fun α => 2 * M α) β
          { U : GaugeConfig N (fun α => 2 * M α) |
            δ ≤ frobNormSq ((plaquetteHolonomy U q).1 - 1) } ≤
          Real.exp (stage1CancelRate N - (β * δ) / (2 * (N : ℝ))) := by
    intro q
    have hcont : Continuous (fun U : GaugeConfig N (fun α => 2 * M α) =>
        frobNormSq ((plaquetteHolonomy U q).1 - 1)) := by
      unfold frobNormSq
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have hij : Continuous (fun U : GaugeConfig N (fun α => 2 * M α) =>
          ((plaquetteHolonomy U q).1 - 1) i j) := by
        have heq : (fun U : GaugeConfig N (fun α => 2 * M α) =>
            ((plaquetteHolonomy U q).1 - 1) i j) =
            fun U => (plaquetteHolonomy U q).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j := rfl
        rw [heq]
        exact (((continuous_apply j).comp ((continuous_apply i).comp
          (hsub_val.comp (continuous_plaquetteHolonomy q)))).sub continuous_const)
      exact (hij.norm).pow 2
    have h1x1 : ∀ U : GaugeConfig N (fun α => 2 * M α),
        coarseBlockPlaquetteHolonomy q.1.2.1 q.1.2.2 1 q.1.1 U = plaquetteHolonomy U q := by
      intro U
      rcases q with ⟨⟨z, α, γ⟩, _⟩
      unfold coarseBlockPlaquetteHolonomy plaquetteHolonomy shiftSite
      simp only [axisLineHolonomy, Nat.cast_zero, add_zero, Function.update_eq_self,
        one_mul, Nat.cast_one]
    have hcb := (coarseBlockPlaquette_stokes_and_peierls_concentration
      (N := N) (L := fun α => 2 * M α) q.2 1 q.1.1).2.2.2
      hN heven hM2 le_rfl (hL1 _) (hL1 _) hβ hlogLs
    have hexp := hcb.1
    simp_rw [h1x1] at hexp
    refine ⟨hcont, by simpa only [Nat.cast_one, one_pow, mul_one] using hexp, fun {δ} hδ => ?_⟩
    have ht := hcb.2.2 hδ
    simp_rw [h1x1] at ht
    simpa only [Nat.cast_one, one_pow, mul_one] using ht
  have hrg_meas : Measurable (rgCoarseGaugeConfig (N := N) (L := fun α => 2 * M α)) := by
    have h1 := ((rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability
      (N := N) (L := fun α => 2 * M α)).1 1).1
    exact h1
  have hdr_meas : ∀ e₀ : Link4D (fun α => 2 * M α),
      Measurable (fun U : GaugeConfig N (fun α => 2 * M α) =>
        frobNormSq ((rgCoarseGaugeConfig U e₀).1 - (U e₀).1)) ∧
      Integrable (fun U : GaugeConfig N (fun α => 2 * M α) =>
        frobNormSq ((rgCoarseGaugeConfig U e₀).1 - (U e₀).1) * boltzmannWeight β U)
        (configHaar N (fun α => 2 * M α)) := by
    intro e₀
    have hm1 : ∀ i j : Fin N,
        Measurable (fun U : GaugeConfig N (fun α => 2 * M α) =>
          (rgCoarseGaugeConfig U e₀).1 i j) :=
      fun i j =>
        (((continuous_apply j).comp ((continuous_apply i).comp hsub_val)).measurable).comp
          ((measurable_pi_apply e₀).comp hrg_meas)
    have hm2 : ∀ i j : Fin N,
        Measurable (fun U : GaugeConfig N (fun α => 2 * M α) => (U e₀).1 i j) :=
      fun i j =>
        (((continuous_apply j).comp ((continuous_apply i).comp hsub_val)).measurable).comp
          (measurable_pi_apply e₀)
    have hm : Measurable (fun U : GaugeConfig N (fun α => 2 * M α) =>
        frobNormSq ((rgCoarseGaugeConfig U e₀).1 - (U e₀).1)) := by
      unfold frobNormSq
      refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
      have heq :
          (fun U : GaugeConfig N (fun α => 2 * M α) =>
            ‖((rgCoarseGaugeConfig U e₀).1 - (U e₀).1) i j‖ ^ 2) =
          fun U => ‖(rgCoarseGaugeConfig U e₀).1 i j - (U e₀).1 i j‖ ^ 2 := rfl
      rw [heq]
      exact (((hm1 i j).sub (hm2 i j)).norm).pow_const 2
    have hbdd : ∀ U : GaugeConfig N (fun α => 2 * M α),
        frobNormSq ((rgCoarseGaugeConfig U e₀).1 - (U e₀).1) ≤ 4 * (N : ℝ) := by
      intro U
      rw [frobNormSq_sub_eq_mul_inv_sub_one_s2]
      have hd := plaquetteDefect_eq_frobNormSq_div hN1
        (rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹)
      have hW_u : (rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp (rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).2).1
      have htr_ge : -((N : ℝ)) ≤ ((rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1.trace).re := by
        have htr_norm : ‖(rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1.trace‖ ≤ (N : ℝ) := by
          unfold Matrix.trace Matrix.diag
          calc ‖∑ i : Fin N, (rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1 i i‖
              ≤ ∑ i : Fin N, ‖(rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1 i i‖ := norm_sum_le _ _
            _ ≤ ∑ _i : Fin N, (1 : ℝ) := by
                refine Finset.sum_le_sum fun i _ => ?_
                have hrow := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hW_u) i) i
                simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
                  RCLike.star_def] at hrow
                have hre := congrArg Complex.re hrow
                simp only [Complex.re_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                  Complex.ofReal_re, Complex.one_re] at hre
                have hle1 : ‖(rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1 i i‖ ^ 2 ≤ 1 := by
                  rw [← hre]
                  exact Finset.single_le_sum
                    (f := fun j : Fin N => ‖(rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1 i j‖ ^ 2)
                    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
                nlinarith [norm_nonneg ((rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1 i i)]
            _ = (N : ℝ) := by simp
        linarith [neg_abs_le ((rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1.trace).re,
          Complex.abs_re_le_norm ((rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1.trace), htr_norm]
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
      have h2 : frobNormSq ((rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1 - 1) =
          2 * (N : ℝ) * (1 - ((rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1.trace).re / (N : ℝ)) := by
        rw [hd]; field_simp [ne_of_gt hN_pos]
      have h2' : frobNormSq ((rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1 - 1) =
          2 * (N : ℝ) - 2 * ((rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1.trace).re := by
        rw [h2]; field_simp [ne_of_gt hN_pos]
      rw [h2']
      linarith
    have hdom_int : Integrable (fun U : GaugeConfig N (fun α => 2 * M α) =>
        (4 * (N : ℝ)) * boltzmannWeight β U) (configHaar N (fun α => 2 * M α)) :=
      (hbw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
    refine ⟨hm, hdom_int.mono' (hm.mul hbw_cont.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ?_)⟩
    have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
    rw [Real.norm_of_nonneg (mul_nonneg (frobNormSq_nonneg _) hbw_nn)]
    exact mul_le_mul_of_nonneg_right (hbdd U) hbw_nn
  let y : Site4D M := blockCoarseSite e.1
  let r : Fin 4 → Fin 2 := blockParity_s1 e.1
  let μ : Fin 4 := e.2
  have he_eq : e = (mkFineSite_s1 (y, r), μ) :=
    Prod.ext ((blockSiteEquiv_s1 M).right_inv e.1).symm rfl
  let e_ev : Link4D (fun α => 2 * M α) := (embedEvenSite y, μ)
  let e_od : Link4D (fun α => 2 * M α) := (shiftSite (embedEvenSite y) μ, μ)
  let optSlot : (Fin 4 × Fin 7) → Option (Plaquette4D (fun α => 2 * M α)) :=
    if (r μ).val = 1 then
      fun sk =>
        if transChainAxis_s2 sk.1 ≠ μ then
          transStep7Plaqs_s2 y (transChainParity_s2 μ r sk.1) μ (transChainAxis_s2 sk.1) sk.2
        else none
    else
      fun sk =>
        if h0 : sk.1 = 0 ∧ sk.2.val < 3 then
          intraLinkPlaqs_s2 y r μ ⟨sk.2.val, h0.2⟩
        else none
  have hactive_card :
      ((Finset.univ : Finset (Fin 4 × Fin 7)).filter
        (fun sk => (optSlot sk).isSome)).card ≤ 21 := by
    by_cases hr1 : (r μ).val = 1
    · have hsub :
          ((Finset.univ : Finset (Fin 4 × Fin 7)).filter (fun sk => (optSlot sk).isSome)) ⊆
            ((Finset.univ : Finset (Fin 4 × Fin 7)).filter
              (fun sk => transChainAxis_s2 sk.1 ≠ μ)) := by
        intro sk hsk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, optSlot, hr1, ↓reduceIte] at hsk ⊢
        by_contra hnot
        simp [hnot] at hsk
      have hc21_all : ∀ μ₀ : Fin 4,
          ((Finset.univ : Finset (Fin 4 × Fin 7)).filter
            (fun sk => transChainAxis_s2 sk.1 ≠ μ₀)).card = 21 := by
        intro μ₀; fin_cases μ₀ <;> decide
      have hc21 := hc21_all μ
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hc21)
    · have hsub :
          ((Finset.univ : Finset (Fin 4 × Fin 7)).filter (fun sk => (optSlot sk).isSome)) ⊆
            ((Finset.univ : Finset (Fin 4 × Fin 7)).filter
              (fun sk => sk.1 = 0 ∧ sk.2.val < 3)) := by
        intro sk hsk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, optSlot, hr1, ↓reduceIte] at hsk ⊢
        by_contra hnot
        simp only [hnot, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true] at hsk
      have hc3 :
          ((Finset.univ : Finset (Fin 4 × Fin 7)).filter
            (fun sk => sk.1 = 0 ∧ sk.2.val < 3)).card = 3 := by decide
      exact le_trans (Finset.card_le_card hsub) (by omega)
  let upperFn : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U =>
    10 * frobNormSq ((rgCoarseGaugeConfig U e_ev).1 - (U e_ev).1) +
    10 * frobNormSq ((rgCoarseGaugeConfig U e_od).1 - (U e_od).1) +
    45 * ∑ sk : Fin 4 × Fin 7,
      Option.elim (optSlot sk) 0 (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))
  have hpt_upper : ∀ U : GaugeConfig N (fun α => 2 * M α),
      frobNormSq ((interScaleFluctuation U e).1 - 1) ≤ upperFn U := by
    intro U
    rw [he_eq]
    dsimp only [upperFn]
    by_cases hr1 : (r μ).val = 1
    · have hb := interBlock_link_frobNormSq_le_s2 U y r μ hr1
      have hsum_eq :
          (∑ sk : Fin 4 × Fin 7,
            Option.elim (optSlot sk) 0
              (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) =
          ∑ s : Fin 4, (if transChainAxis_s2 s ≠ μ then (1 : ℝ) else 0) *
            ∑ k : Fin 7,
              Option.elim (transStep7Plaqs_s2 y (transChainParity_s2 μ r s) μ
                (transChainAxis_s2 s) k) 0
                (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only [optSlot]
        simp only [hr1, ↓reduceIte]
        by_cases hs : transChainAxis_s2 s ≠ μ
        · simp [hs]
        · simp [hs]
      rw [hsum_eq]
      exact hb
    · have hr0 : (r μ).val = 0 := by have := (r μ).isLt; omega
      have hm0 : (mkFineSite_s1 (y, r) μ).val % 2 = 0 := by
        rw [mkFineSite_val_s1, hr0]; omega
      have hir1 : prolongCoarseConfig (rgDecimatedGaugeConfig U) (mkFineSite_s1 (y, r), μ) = 1 := by
        unfold prolongCoarseConfig; simp [hm0]
      have heq1 : frobNormSq ((interScaleFluctuation U (mkFineSite_s1 (y, r), μ)).1 - 1) =
          frobNormSq ((blockAxialGaugeFix U (mkFineSite_s1 (y, r), μ)).1 - 1) := by
        unfold interScaleFluctuation; rw [hir1, inv_one, mul_one]
      rw [heq1]
      have hb := intraBlock_link_frobNormSq_le_s2 U y r μ hr0
      have hsum_ge :
          (∑ j : Fin 3,
            Option.elim (intraLinkPlaqs_s2 y r μ j) 0
              (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) ≤
          ∑ sk : Fin 4 × Fin 7,
            Option.elim (optSlot sk) 0
              (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
        let emb3 : Fin 3 ↪ Fin 4 × Fin 7 :=
          { toFun := fun j => (0, ⟨j.val, by omega⟩)
            inj' := fun j₁ j₂ h => Fin.ext (congrArg (fun p : Fin 4 × Fin 7 => p.2.val) h) }
        have himg :
            (∑ j : Fin 3,
              Option.elim (intraLinkPlaqs_s2 y r μ j) 0
                (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) =
            ∑ sk ∈ (Finset.univ : Finset (Fin 3)).map emb3,
              Option.elim (optSlot sk) 0
                (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun j _ => ?_
          change Option.elim (intraLinkPlaqs_s2 y r μ j) 0 _ =
            Option.elim (optSlot (0, ⟨j.val, by omega⟩)) 0 _
          have hj3 : j.val < 3 := j.isLt
          dsimp only [optSlot]
          simp only [hr1, ↓reduceIte, hj3, and_self, ↓reduceDIte, Fin.eta]
        rw [himg]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun sk _ _ => by
          cases optSlot sk <;> simp [frobNormSq_nonneg]
      have h10_ev : 0 ≤ frobNormSq ((rgCoarseGaugeConfig U e_ev).1 - (U e_ev).1) :=
        frobNormSq_nonneg _
      have h10_od : 0 ≤ frobNormSq ((rgCoarseGaugeConfig U e_od).1 - (U e_od).1) :=
        frobNormSq_nonneg _
      have hsum_nn : 0 ≤ ∑ j : Fin 3,
          Option.elim (intraLinkPlaqs_s2 y r μ j) 0
            (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) :=
        Finset.sum_nonneg fun j _ => by
          cases intraLinkPlaqs_s2 y r μ j <;> simp [frobNormSq_nonneg]
      linarith [hb, hsum_ge, h10_ev, h10_od, hsum_nn]
  let Aset : Finset (Fin 4 × Fin 7) :=
    (Finset.univ : Finset (Fin 4 × Fin 7)).filter (fun sk => (optSlot sk).isSome)
  have hsum_Aset : ∀ U : GaugeConfig N (fun α => 2 * M α),
      (∑ sk : Fin 4 × Fin 7,
        Option.elim (optSlot sk) 0 (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) =
      ∑ sk ∈ Aset,
        Option.elim (optSlot sk) 0 (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
    intro U
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun sk _ hnot => ?_
    simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    cases h : optSlot sk with
    | none => rfl
    | some p => rw [h] at hnot; simp at hnot
  constructor
  · intro δ hδ0 hδ36
    let Efl := { U : GaugeConfig N (fun α => 2 * M α) |
      5985 * δ < frobNormSq ((interScaleFluctuation U e).1 - 1) }
    let Eev := { U : GaugeConfig N (fun α => 2 * M α) |
      252 * δ < frobNormSq ((rgCoarseGaugeConfig U e_ev).1 - (U e_ev).1) }
    let Eod := { U : GaugeConfig N (fun α => 2 * M α) |
      252 * δ < frobNormSq ((rgCoarseGaugeConfig U e_od).1 - (U e_od).1) }
    let Esk : (Fin 4 × Fin 7) → Set (GaugeConfig N (fun α => 2 * M α)) := fun sk =>
      { U | δ ≤ Option.elim (optSlot sk) 0 (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) }
    have hcov : Efl ⊆ Eev ∪ Eod ∪ ⋃ sk ∈ Aset, Esk sk := by
      intro U hU
      have hU_lt : 5985 * δ < frobNormSq ((interScaleFluctuation U e).1 - 1) := hU
      by_contra hnot
      have hnot' : U ∉ Eev ∧ U ∉ Eod ∧ ∀ sk ∈ Aset, U ∉ Esk sk := by
        simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
        exact ⟨hnot.1.1, hnot.1.2, hnot.2⟩
      rcases hnot' with ⟨hev0, hod0, hsk0⟩
      have hev : frobNormSq ((rgCoarseGaugeConfig U e_ev).1 - (U e_ev).1) ≤ 252 * δ :=
        not_lt.mp hev0
      have hod : frobNormSq ((rgCoarseGaugeConfig U e_od).1 - (U e_od).1) ≤ 252 * δ :=
        not_lt.mp hod0
      have hsk : ∀ sk ∈ Aset,
          Option.elim (optSlot sk) 0
            (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) < δ :=
        fun sk hmem => not_le.mp (hsk0 sk hmem)

      have hsum_le :
          (∑ sk ∈ Aset,
            Option.elim (optSlot sk) 0
              (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) ≤ 21 * δ := by
        calc (∑ sk ∈ Aset,
              Option.elim (optSlot sk) 0
                (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)))
            ≤ ∑ _sk ∈ Aset, δ := Finset.sum_le_sum fun sk hmem => le_of_lt (hsk sk hmem)
          _ = (Aset.card : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 21 * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hactive_card) (le_of_lt hδ0)
      have hup := hpt_upper U
      dsimp only [upperFn] at hup
      rw [hsum_Aset U] at hup
      linarith [hU_lt, hup, hev, hod, hsum_le]
    have hEev_m : MeasurableSet Eev :=
      measurableSet_lt measurable_const (hdr_meas e_ev).1
    have hEod_m : MeasurableSet Eod :=
      measurableSet_lt measurable_const (hdr_meas e_od).1
    have hEsk_m : ∀ sk : Fin 4 × Fin 7, MeasurableSet (Esk sk) := fun sk => by
      dsimp only [Esk]
      cases optSlot sk with
      | none => exact measurableSet_le measurable_const measurable_const
      | some p => exact measurableSet_le measurable_const (hsingle_plaq p).1.measurable
    have hEfl_m : MeasurableSet Efl :=
      measurableSet_lt measurable_const (measurable_interScaleFluctuation_frob_s2 e)
    have hprob_union :
        wilsonProb N (fun α => 2 * M α) β Efl ≤
          wilsonProb N (fun α => 2 * M α) β Eev +
          wilsonProb N (fun α => 2 * M α) β Eod +
          ∑ sk ∈ Aset, wilsonProb N (fun α => 2 * M α) β (Esk sk) := by
      unfold wilsonProb
      let bw := boltzmannWeight (N := N) (L := fun α => 2 * M α) β
      have hbw_int : Integrable bw (configHaar N (fun α => 2 * M α)) :=
        hbw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_fl := hbw_int.indicator hEfl_m
      have hint_ev := hbw_int.indicator hEev_m
      have hint_od := hbw_int.indicator hEod_m
      have hint_sk : ∀ sk ∈ Aset,
          Integrable ((Esk sk).indicator bw) (configHaar N (fun α => 2 * M α)) :=
        fun sk _ => hbw_int.indicator (hEsk_m sk)
      have hpt_ind : ∀ U : GaugeConfig N (fun α => 2 * M α),
          Efl.indicator bw U ≤
            (Eev.indicator bw U + Eod.indicator bw U) +
            ∑ sk ∈ Aset, (Esk sk).indicator bw U := by
        intro U
        have hev_nn : 0 ≤ Eev.indicator bw U :=
          Set.indicator_nonneg (fun V _ => le_of_lt (boltzmannWeight_pos β V)) U
        have hod_nn : 0 ≤ Eod.indicator bw U :=
          Set.indicator_nonneg (fun V _ => le_of_lt (boltzmannWeight_pos β V)) U
        have hsum_nn : 0 ≤ ∑ sk ∈ Aset, (Esk sk).indicator bw U :=
          Finset.sum_nonneg fun _ _ =>
            Set.indicator_nonneg (fun V _ => le_of_lt (boltzmannWeight_pos β V)) U
        by_cases hU : U ∈ Efl
        · rw [Set.indicator_of_mem hU bw]
          have hu := hcov hU
          simp only [Set.mem_union, Set.mem_iUnion] at hu
          rcases hu with (h1 | h2) | ⟨sk₀, hsk₀_mem, hsk₀⟩
          · rw [Set.indicator_of_mem h1 bw]; linarith
          · rw [Set.indicator_of_mem h2 bw]; linarith
          · have hsingle : bw U ≤ ∑ sk ∈ Aset, (Esk sk).indicator bw U := by
              rw [← Set.indicator_of_mem hsk₀ bw]
              exact Finset.single_le_sum
                (fun _ _ => Set.indicator_nonneg
                  (fun V _ => le_of_lt (boltzmannWeight_pos β V)) U)
                hsk₀_mem
            linarith
        · rw [Set.indicator_of_notMem hU]; linarith
      rw [← Finset.sum_div, ← add_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      change (∫ U in Efl, bw U ∂configHaar N (fun α => 2 * M α)) ≤
        ((∫ U in Eev, bw U ∂configHaar N (fun α => 2 * M α)) +
          (∫ U in Eod, bw U ∂configHaar N (fun α => 2 * M α))) +
        ∑ sk ∈ Aset, ∫ U in Esk sk, bw U ∂configHaar N (fun α => 2 * M α)
      rw [← MeasureTheory.integral_indicator hEfl_m,
        ← MeasureTheory.integral_indicator hEev_m,
        ← MeasureTheory.integral_indicator hEod_m]
      have hsum_sk_eq :
          (∑ sk ∈ Aset, ∫ U in Esk sk, bw U ∂configHaar N (fun α => 2 * M α)) =
            ∫ U, (∑ sk ∈ Aset, (Esk sk).indicator bw U)
              ∂configHaar N (fun α => 2 * M α) := by
        simp_rw [← MeasureTheory.integral_indicator (hEsk_m _)]
        exact (integral_finsetSum Aset hint_sk).symm
      have hint_ev_od :
          Integrable (fun U => Eev.indicator bw U + Eod.indicator bw U)
            (configHaar N (fun α => 2 * M α)) := hint_ev.add hint_od
      have hint_rhs :
          Integrable (fun U => (Eev.indicator bw U + Eod.indicator bw U) +
            ∑ sk ∈ Aset, (Esk sk).indicator bw U)
            (configHaar N (fun α => 2 * M α)) :=
        hint_ev_od.add (integrable_finsetSum Aset hint_sk)
      rw [hsum_sk_eq, ← integral_add hint_ev hint_od,
        ← integral_add hint_ev_od (integrable_finsetSum Aset hint_sk)]
      exact integral_mono hint_fl hint_rhs hpt_ind
    have hEsk_le : ∀ sk ∈ Aset,
        wilsonProb N (fun α => 2 * M α) β (Esk sk) ≤
          Real.exp (stage1CancelRate N - (β * δ) / (2 * (N : ℝ))) := by
      intro sk hsk_mem
      dsimp only [Esk]
      cases h : optSlot sk with
      | none =>
          exfalso
          simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and, h,
            Option.isSome_none, Bool.false_eq_true] at hsk_mem
      | some p =>
          simpa only [Option.elim_some] using (hsingle_plaq p).2.2 hδ0
    let R_exp := Real.exp (stage1CancelRate N - (β * δ) / (2 * (N : ℝ)))
    calc wilsonProb N (fun α => 2 * M α) β Efl
        ≤ wilsonProb N (fun α => 2 * M α) β Eev +
            wilsonProb N (fun α => 2 * M α) β Eod +
            ∑ sk ∈ Aset, wilsonProb N (fun α => 2 * M α) β (Esk sk) := hprob_union
      _ ≤ 6 * R_exp + 6 * R_exp + ∑ _sk ∈ Aset, R_exp := by
          refine add_le_add (add_le_add ((hRG1 e_ev).1 hδ0 hδ36) ((hRG1 e_od).1 hδ0 hδ36))
            (Finset.sum_le_sum hEsk_le)
      _ = (12 + (Aset.card : ℝ)) * R_exp := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 33 * R_exp := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          have hc : (Aset.card : ℝ) ≤ 21 := by exact_mod_cast hactive_card
          linarith
  · have hslot_int : ∀ sk : Fin 4 × Fin 7,
        Integrable (fun U : GaugeConfig N (fun α => 2 * M α) =>
          Option.elim (optSlot sk) 0 (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) *
            boltzmannWeight β U) (configHaar N (fun α => 2 * M α)) := by
      intro sk
      cases optSlot sk with
      | none => simp
      | some p =>
          dsimp only [Option.elim]
          exact (((hsingle_plaq p).1.mul hbw_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
    have hupper_eq :
        (fun U => upperFn U * boltzmannWeight β U) =
        fun U =>
          10 * (frobNormSq ((rgCoarseGaugeConfig U e_ev).1 - (U e_ev).1) * boltzmannWeight β U) +
          10 * (frobNormSq ((rgCoarseGaugeConfig U e_od).1 - (U e_od).1) * boltzmannWeight β U) +
          45 * ∑ sk ∈ Aset,
            (Option.elim (optSlot sk) 0 (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) *
              boltzmannWeight β U) := by
      funext U
      dsimp only [upperFn]
      rw [hsum_Aset U, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, Finset.sum_mul]
    have h1_int : Integrable (fun U =>
        10 * (frobNormSq ((rgCoarseGaugeConfig U e_ev).1 - (U e_ev).1) * boltzmannWeight β U))
        (configHaar N (fun α => 2 * M α)) := (hdr_meas e_ev).2.const_mul 10
    have h2_int : Integrable (fun U =>
        10 * (frobNormSq ((rgCoarseGaugeConfig U e_od).1 - (U e_od).1) * boltzmannWeight β U))
        (configHaar N (fun α => 2 * M α)) := (hdr_meas e_od).2.const_mul 10
    have h12_int : Integrable (fun U =>
        10 * (frobNormSq ((rgCoarseGaugeConfig U e_ev).1 - (U e_ev).1) * boltzmannWeight β U) +
        10 * (frobNormSq ((rgCoarseGaugeConfig U e_od).1 - (U e_od).1) * boltzmannWeight β U))
        (configHaar N (fun α => 2 * M α)) := h1_int.add h2_int
    have h3_int : Integrable (fun U =>
        45 * ∑ sk ∈ Aset,
          (Option.elim (optSlot sk) 0 (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1)) *
            boltzmannWeight β U))
        (configHaar N (fun α => 2 * M α)) :=
      (integrable_finsetSum Aset fun sk _ => hslot_int sk).const_mul 45
    have hupper_int : Integrable (fun U => upperFn U * boltzmannWeight β U)
        (configHaar N (fun α => 2 * M α)) := by
      rw [hupper_eq]; exact h12_int.add h3_int
    have hfl_int : Integrable (fun U : GaugeConfig N (fun α => 2 * M α) =>
        frobNormSq ((interScaleFluctuation U e).1 - 1) * boltzmannWeight β U)
        (configHaar N (fun α => 2 * M α)) := by
      refine hupper_int.mono'
        ((measurable_interScaleFluctuation_frob_s2 e).mul hbw_cont.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
      rw [Real.norm_of_nonneg (mul_nonneg (frobNormSq_nonneg _) hbw_nn)]
      exact mul_le_mul_of_nonneg_right (hpt_upper U) hbw_nn
    have hmono :
        wilsonExpectation N (fun α => 2 * M α) β
          (fun U => frobNormSq ((interScaleFluctuation U e).1 - 1)) ≤
        wilsonExpectation N (fun α => 2 * M α) β upperFn := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono hfl_int hupper_int fun U =>
        mul_le_mul_of_nonneg_right (hpt_upper U) (le_of_lt (boltzmannWeight_pos β U))
    have hsplit :
        wilsonExpectation N (fun α => 2 * M α) β upperFn =
          10 * wilsonExpectation N (fun α => 2 * M α) β
            (fun U => frobNormSq ((rgCoarseGaugeConfig U e_ev).1 - (U e_ev).1)) +
          10 * wilsonExpectation N (fun α => 2 * M α) β
            (fun U => frobNormSq ((rgCoarseGaugeConfig U e_od).1 - (U e_od).1)) +
          45 * ∑ sk ∈ Aset, wilsonExpectation N (fun α => 2 * M α) β
            (fun U => Option.elim (optSlot sk) 0
              (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) := by
      unfold wilsonExpectation
      rw [hupper_eq, integral_add h12_int h3_int, integral_add h1_int h2_int,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_finsetSum Aset fun sk _ => hslot_int sk]
      rw [add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc, Finset.sum_div]
    have hslot_exp : ∀ sk ∈ Aset,
        wilsonExpectation N (fun α => 2 * M α) β
          (fun U => Option.elim (optSlot sk) 0
            (fun p => frobNormSq ((plaquetteHolonomy U p).1 - 1))) ≤
        (2 * (N : ℝ) * stage1CancelRate N) / β := by
      intro sk _
      cases optSlot sk with
      | none =>
          simp only [Option.elim_none, wilsonExpectation, zero_mul, integral_zero, zero_div]
          exact div_nonneg (mul_nonneg (by positivity) (le_of_lt (stage1CancelRate_pos hN)))
            (by linarith)
      | some p => exact (hsingle_plaq p).2.1
    have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      nlinarith
    have hst_nn : 0 ≤ stage1CancelRate N := le_of_lt (stage1CancelRate_pos hN)
    have hβ_pos : 0 < β := by linarith
    calc wilsonExpectation N (fun α => 2 * M α) β
          (fun U => frobNormSq ((interScaleFluctuation U e).1 - 1))
        ≤ wilsonExpectation N (fun α => 2 * M α) β upperFn := hmono
      _ ≤ 10 * ((3024 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) +
          10 * ((3024 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) +
          45 * ∑ _sk ∈ Aset, ((2 * (N : ℝ) * stage1CancelRate N) / β) := by
          rw [hsplit]
          refine add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left (hRG1 e_ev).2 (by positivity))
              (mul_le_mul_of_nonneg_left (hRG1 e_od).2 (by positivity)))
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hslot_exp) (by positivity))
      _ = (60480 * (N : ℝ) ^ 2 * stage1CancelRate N +
            90 * (Aset.card : ℝ) * (N : ℝ) * stage1CancelRate N) / β := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (62370 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hβ_pos)
          have hc : (Aset.card : ℝ) ≤ 21 := by exact_mod_cast hactive_card
          have h1 : (Aset.card : ℝ) * (N : ℝ) ≤ 21 * (N : ℝ) ^ 2 := by
            calc (Aset.card : ℝ) * (N : ℝ)
                ≤ 21 * (N : ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
              _ ≤ 21 * (N : ℝ) ^ 2 := by linarith only [hN_le_sq]
          have h2 := mul_le_mul_of_nonneg_right h1 hst_nn
          linarith only [h2]

private theorem dyadicTotalFluctuationSq_nonneg_and_meas_s2 {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ U : GaugeConfig N (dyadicLattice k M), 0 ≤ dyadicTotalFluctuationSq k U) ∧
      Measurable (dyadicTotalFluctuationSq (N := N) (M := M) k)
  | 0, _, _ => ⟨fun _ => le_rfl, measurable_const⟩
  | k + 1, M, _ => by
      rcases dyadicTotalFluctuationSq_nonneg_and_meas_s2 k (M := M) with
        ⟨hnn_k, hmeas_k⟩
      have hreind_cont :
          Continuous (fun U : GaugeConfig N (dyadicLattice (k + 1) M) =>
            (fun e : Link4D (fun α => 2 * dyadicLattice k M α) =>
              U (fun α => (((e.1 α).val : ℕ) : ZMod (dyadicLattice (k + 1) M α)), e.2))) :=
        continuous_pi fun e =>
          continuous_apply (fun α => (((e.1 α).val : ℕ) : ZMod (dyadicLattice (k + 1) M α)), e.2)
      refine ⟨fun U => add_nonneg (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) (hnn_k _), ?_⟩
      have hdef : dyadicTotalFluctuationSq (N := N) (M := M) (k + 1) =
          fun U : GaugeConfig N (dyadicLattice (k + 1) M) =>
            (∑ e : Link4D (fun α => 2 * dyadicLattice k M α),
              frobNormSq ((interScaleFluctuation
                (fun e' => U (fun α => (((e'.1 α).val : ℕ) : ZMod (dyadicLattice (k + 1) M α)),
                  e'.2)) e).1 - 1)) +
            dyadicTotalFluctuationSq k (M := M) (rgDecimatedGaugeConfig
              (fun e' => U (fun α => (((e'.1 α).val : ℕ) : ZMod (dyadicLattice (k + 1) M α)),
                e'.2))) := funext fun _ => rfl
      rw [hdef]
      have hm1 : Measurable (fun U : GaugeConfig N (dyadicLattice (k + 1) M) =>
          ∑ e : Link4D (fun α => 2 * dyadicLattice k M α),
            frobNormSq ((interScaleFluctuation
              (fun e' => U (fun α => (((e'.1 α).val : ℕ) : ZMod (dyadicLattice (k + 1) M α)),
                e'.2)) e).1 - 1)) := by
        refine Finset.measurable_sum Finset.univ fun e _ => ?_
        exact (measurable_interScaleFluctuation_frob_s2 e).comp hreind_cont.measurable
      have hm2 : Measurable (fun U : GaugeConfig N (dyadicLattice (k + 1) M) =>
          dyadicTotalFluctuationSq k (rgDecimatedGaugeConfig
            (fun e' => U (fun α => (((e'.1 α).val : ℕ) : ZMod (dyadicLattice (k + 1) M α)),
              e'.2)))) :=
        hmeas_k.comp
          ((rgDecimatedGaugeConfig_symmetry_toronFlow_and_observable_rescaling
            (N := N) (M := dyadicLattice k M)).1.2.1.comp hreind_cont.measurable)
      exact hm1.add hm2

private theorem dyadicTotalFluctuationSq_properties_s2 {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      (∀ (γ : Site4D (dyadicLattice k M) → SUN N)
         (U : GaugeConfig N (dyadicLattice k M)),
        dyadicTotalFluctuationSq k (gaugeTransform γ U) =
          dyadicTotalFluctuationSq k U) ∧
      (∀ W : Fin 4 → SUN N,
        (∀ {μ ν : Fin 4}, μ < ν → W μ * W ν = W ν * W μ) →
        dyadicTotalFluctuationSq k (toronFlatConfig (L := dyadicLattice k M) W) = 0) ∧
      (1 ≤ N →
        (∀ {β : ℝ}, 0 < β → ∀ U : GaugeConfig N (dyadicLattice k M),
          dyadicTotalFluctuationSq k U ≤
            ((706176 * (N : ℝ) ^ 2) / β) *
              ((k : ℝ) * (4 * (5 + 30240 * (N : ℝ))) ^ k) * wilsonAction β U) ∧
        (∀ {β : ℝ}, 0 ≤ β → ∀ U : GaugeConfig N (dyadicLattice k M),
          wilsonAction β U ≤
            ((20 : ℝ) ^ k) * wilsonAction β (rgDyadicGaugeConfig k U) +
              (((20 : ℝ) ^ k) * (15 * β) / (N : ℝ)) * dyadicTotalFluctuationSq k U ∧
          ((4 : ℝ) ^ k) * wilsonAction β (rgDyadicGaugeConfig k U) ≤
            ((5 : ℝ) ^ k) * wilsonAction β U +
              (((5 : ℝ) ^ k) * (15 * β) / (N : ℝ)) * dyadicTotalFluctuationSq k U) ∧
        (∀ {β : ℝ}, 0 < β → ∀ U : GaugeConfig N (dyadicLattice k M),
          wilsonAction β U = 0 ↔
            wilsonAction β (rgDyadicGaugeConfig k U) = 0 ∧
            dyadicTotalFluctuationSq k U = 0))
  | 0, M, _ => by
      have h0 : M = dyadicLattice 0 M := by funext α; unfold dyadicLattice; simp
      refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨fun _ U => ?_, fun _ U => ?_, fun _ U => ?_⟩⟩
      · unfold dyadicTotalFluctuationSq
        simp
      · unfold dyadicTotalFluctuationSq rgDyadicGaugeConfig
        rw [wilsonAction_reindex_s1 h0.symm _ U]
        simp
      · unfold dyadicTotalFluctuationSq rgDyadicGaugeConfig
        rw [wilsonAction_reindex_s1 h0.symm _ U]
        simp
  | k + 1, M, _ => by
      rcases dyadicTotalFluctuationSq_properties_s2 k (M := M) with
        ⟨hg_k, htor_k, hN_k⟩
      have hsucc : (fun α => 2 * dyadicLattice k M α) = dyadicLattice (k + 1) M := by
        funext α; unfold dyadicLattice; rw [pow_succ']; ring
      let reindSite : Site4D (fun α => 2 * dyadicLattice k M α) →
          Site4D (dyadicLattice (k + 1) M) :=
        fun x α => (((x α).val : ℕ) : ZMod (dyadicLattice (k + 1) M α))
      have hreind_shift : ∀ (x : Site4D (fun α => 2 * dyadicLattice k M α)) (μ : Fin 4),
          reindSite (shiftSite x μ) = shiftSite (reindSite x) μ := by
        intro x μ; funext α
        by_cases hα : α = μ
        · subst hα
          dsimp only [reindSite]
          unfold shiftSite
          simp only [Function.update_self]
          have h1 : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (2 * dyadicLattice k M α)) := by
            rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
          rw [h1, ZMod.val_natCast]
          have hEq : dyadicLattice (k + 1) M α = 2 * dyadicLattice k M α :=
            (congrFun hsucc α).symm
          have hdiv : (x α).val + 1 =
              (dyadicLattice (k + 1) M α) * (((x α).val + 1) / (2 * dyadicLattice k M α)) +
                (((x α).val + 1) % (2 * dyadicLattice k M α)) := by
            rw [hEq]; exact (Nat.div_add_mod _ _).symm
          have hcast :
              ((((x α).val + 1) % (2 * dyadicLattice k M α) : ℕ) :
                ZMod (dyadicLattice (k + 1) M α)) =
              (((x α).val + 1 : ℕ) : ZMod (dyadicLattice (k + 1) M α)) := by
            conv_rhs => rw [hdiv]
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
          rw [hcast, Nat.cast_add, Nat.cast_one]
        · dsimp only [reindSite]; unfold shiftSite
          simp [Function.update_of_ne hα]
      have hreind_gauge :
          ∀ (γ : Site4D (dyadicLattice (k + 1) M) → SUN N)
            (U : GaugeConfig N (dyadicLattice (k + 1) M)),
          (fun e : Link4D (fun α => 2 * dyadicLattice k M α) =>
            (gaugeTransform γ U) (reindSite e.1, e.2)) =
          gaugeTransform (fun x => γ (reindSite x))
            (fun e => U (reindSite e.1, e.2)) := by
        intro γ U; funext ⟨x, μ⟩
        unfold gaugeTransform; dsimp only
        rw [hreind_shift]
      have hreind_toron : ∀ W : Fin 4 → SUN N,
          (fun e : Link4D (fun α => 2 * dyadicLattice k M α) =>
            (toronFlatConfig (L := dyadicLattice (k + 1) M) W) (reindSite e.1, e.2)) =
          toronFlatConfig (L := fun α => 2 * dyadicLattice k M α) W := by
        intro W; funext ⟨x, μ⟩
        unfold toronFlatConfig; dsimp only [reindSite]
        have hEq : dyadicLattice (k + 1) M μ = 2 * dyadicLattice k M μ :=
          (congrFun hsucc μ).symm
        have hx : (x μ).val < dyadicLattice (k + 1) M μ := by
          rw [hEq]; exact (x μ).val_lt
        rw [ZMod.val_natCast_of_lt hx, hEq]
      refine ⟨fun γ U => ?_, fun W hcomm => ?_, fun hN1 => ?_⟩
      · let Uf : GaugeConfig N (fun α => 2 * dyadicLattice k M α) :=
          fun e => U (reindSite e.1, e.2)
        let γf : Site4D (fun α => 2 * dyadicLattice k M α) → SUN N :=
          fun x => γ (reindSite x)
        have hrg_g : rgDecimatedGaugeConfig (gaugeTransform γf Uf) =
            gaugeTransform (fun y => γf (embedEvenSite y)) (rgDecimatedGaugeConfig Uf) :=
          ((rgDecimatedGaugeConfig_symmetry_toronFlow_and_observable_rescaling
            (N := N) (M := dyadicLattice k M)).1.2.2 γf Uf).1
        have hsum_g :
            (∑ e : Link4D (fun α => 2 * dyadicLattice k M α),
              frobNormSq ((interScaleFluctuation (gaugeTransform γf Uf) e).1 - 1)) =
            ∑ e : Link4D (fun α => 2 * dyadicLattice k M α),
              frobNormSq ((interScaleFluctuation Uf e).1 - 1) :=
          Finset.sum_congr rfl fun e _ =>
            frobNormSq_interScaleFluctuation_gaugeTransform_s2 γf Uf e
        have hdyad_g :
            dyadicTotalFluctuationSq k (M := M) (rgDecimatedGaugeConfig (gaugeTransform γf Uf)) =
              dyadicTotalFluctuationSq k (M := M) (rgDecimatedGaugeConfig Uf) := by
          rw [hrg_g]
          exact hg_k (fun y => γf (embedEvenSite y)) (rgDecimatedGaugeConfig Uf)
        change (∑ e, frobNormSq ((interScaleFluctuation
            (fun e' => (gaugeTransform γ U) (reindSite e'.1, e'.2)) e).1 - 1)) +
          dyadicTotalFluctuationSq k (M := M) (rgDecimatedGaugeConfig
            (fun e' => (gaugeTransform γ U) (reindSite e'.1, e'.2))) =
          (∑ e, frobNormSq ((interScaleFluctuation Uf e).1 - 1)) +
            dyadicTotalFluctuationSq k (M := M) (rgDecimatedGaugeConfig Uf)
        rw [hreind_gauge γ U]
        change (∑ e, frobNormSq ((interScaleFluctuation (gaugeTransform γf Uf) e).1 - 1)) +
          dyadicTotalFluctuationSq k (M := M) (rgDecimatedGaugeConfig (gaugeTransform γf Uf)) = _
        rw [hsum_g, hdyad_g]
      · change (∑ e, frobNormSq ((interScaleFluctuation
            (fun e' => (toronFlatConfig W) (reindSite e'.1, e'.2)) e).1 - 1)) +
          dyadicTotalFluctuationSq k (M := M) (rgDecimatedGaugeConfig
            (fun e' => (toronFlatConfig W) (reindSite e'.1, e'.2))) = 0
        rw [hreind_toron W]
        have hrg_t :
            rgDecimatedGaugeConfig (toronFlatConfig (L := fun α => 2 * dyadicLattice k M α) W) =
              toronFlatConfig (L := dyadicLattice k M) W :=
          (rgDecimatedGaugeConfig_symmetry_toronFlow_and_observable_rescaling
            (N := N) (M := dyadicLattice k M)).2.2.1 W hcomm
        rw [hrg_t, htor_k W hcomm, add_zero]
        refine Finset.sum_eq_zero fun e _ => ?_
        rw [interScaleFluctuation_toronFlatConfig_s2 W hcomm e]
        exact frobNormSq_SUN_one_sub_one_s2
      · rcases hN_k hN1 with ⟨hcoer_k, hsand_k, hvac_k⟩
        refine ⟨fun {β} hβ U => ?_, fun {β} hβ U => ?_, fun {β} hβ U => ?_⟩
        · let Uf : GaugeConfig N (fun α => 2 * dyadicLattice k M α) :=
            fun e => U (reindSite e.1, e.2)
          have hact_Uf : wilsonAction β Uf = wilsonAction β U :=
            wilsonAction_reindex_s1 hsucc.symm β U
          have hc0 := global_interScaleFluctuation_coercivity_s2 hN1 hβ Uf
          have hck := hcoer_k hβ (rgDecimatedGaugeConfig Uf)
          have hdec_act :=
            ((rgDecimatedGaugeConfig_symmetry_toronFlow_and_observable_rescaling
              (N := N) (M := dyadicLattice k M)).2.2.2.2 hN1 (le_of_lt hβ) Uf).2
          let Λ : ℝ := 4 * (5 + 30240 * (N : ℝ))
          have hΛ1 : 1 ≤ Λ := by
            dsimp only [Λ]; have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N; linarith
          have hΛ_pow1 : 1 ≤ Λ ^ (k + 1) := one_le_pow₀ hΛ1
          have hact_nn : 0 ≤ wilsonAction β Uf := by
            rw [wilsonAction_eq_beta_div_two_N_sum_frobNormSq_s2 hN1 β Uf]
            exact mul_nonneg (div_nonneg (le_of_lt hβ) (by positivity))
              (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _)
          have hC_nn : 0 ≤ (706176 * (N : ℝ) ^ 2) / β := div_nonneg (by positivity) (le_of_lt hβ)
          unfold dyadicTotalFluctuationSq
          change (∑ e, frobNormSq ((interScaleFluctuation Uf e).1 - 1)) +
              dyadicTotalFluctuationSq k (rgDecimatedGaugeConfig Uf) ≤ _
          calc (∑ e, frobNormSq ((interScaleFluctuation Uf e).1 - 1)) +
                dyadicTotalFluctuationSq k (rgDecimatedGaugeConfig Uf)
              ≤ ((706176 * (N : ℝ) ^ 2) / β) * wilsonAction β Uf +
                  ((706176 * (N : ℝ) ^ 2) / β) * ((k : ℝ) * Λ ^ k) *
                    (Λ * wilsonAction β Uf) := by
                refine add_le_add hc0 ?_
                exact le_trans hck
                  (mul_le_mul_of_nonneg_left hdec_act
                    (mul_nonneg hC_nn (mul_nonneg (Nat.cast_nonneg k)
                      (pow_nonneg (by linarith) k))))
            _ = ((706176 * (N : ℝ) ^ 2) / β) *
                  (1 + (k : ℝ) * Λ ^ (k + 1)) * wilsonAction β Uf := by
                rw [pow_succ]; ring
            _ ≤ ((706176 * (N : ℝ) ^ 2) / β) *
                  (((k + 1 : ℕ) : ℝ) * Λ ^ (k + 1)) * wilsonAction β U := by
                rw [← hact_Uf, Nat.cast_add, Nat.cast_one]
                refine mul_le_mul_of_nonneg_right ?_ hact_nn
                refine mul_le_mul_of_nonneg_left ?_ hC_nn
                linarith
        · let Uf : GaugeConfig N (fun α => 2 * dyadicLattice k M α) :=
            fun e => U (reindSite e.1, e.2)
          have hact_Uf : wilsonAction β Uf = wilsonAction β U :=
            wilsonAction_reindex_s1 hsucc.symm β U
          rcases effective_action_sandwich_s2 hN1 hβ Uf with ⟨hup0, hlow0⟩
          rcases hsand_k hβ (rgDecimatedGaugeConfig Uf) with ⟨hup_k, hlow_k⟩
          have hE0_nn : 0 ≤ ∑ e, frobNormSq ((interScaleFluctuation Uf e).1 - 1) :=
            Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _
          have hEk_nn : 0 ≤ dyadicTotalFluctuationSq k (rgDecimatedGaugeConfig Uf) :=
            (dyadicTotalFluctuationSq_nonneg_and_meas_s2 k).1 _
          have hfac_nn : 0 ≤ (15 * β) / (N : ℝ) := div_nonneg (by linarith) (by positivity)
          have h20_1 : (1 : ℝ) ≤ (20 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
          have h5_pos : (0 : ℝ) ≤ (5 : ℝ) ^ k := by positivity
          unfold dyadicTotalFluctuationSq rgDyadicGaugeConfig
          rw [← hact_Uf]
          change (wilsonAction β Uf ≤
              ((20 : ℝ) ^ (k + 1)) * wilsonAction β (rgDyadicGaugeConfig k (rgDecimatedGaugeConfig Uf)) +
              (((20 : ℝ) ^ (k + 1)) * (15 * β) / (N : ℝ)) *
                ((∑ e, frobNormSq ((interScaleFluctuation Uf e).1 - 1)) +
                  dyadicTotalFluctuationSq k (rgDecimatedGaugeConfig Uf))) ∧
            (((4 : ℝ) ^ (k + 1)) * wilsonAction β (rgDyadicGaugeConfig k (rgDecimatedGaugeConfig Uf)) ≤
              ((5 : ℝ) ^ (k + 1)) * wilsonAction β Uf +
              (((5 : ℝ) ^ (k + 1)) * (15 * β) / (N : ℝ)) *
                ((∑ e, frobNormSq ((interScaleFluctuation Uf e).1 - 1)) +
                  dyadicTotalFluctuationSq k (rgDecimatedGaugeConfig Uf)))
          let E0 : ℝ := ∑ e, frobNormSq ((interScaleFluctuation Uf e).1 - 1)
          let Ek : ℝ := dyadicTotalFluctuationSq k (rgDecimatedGaugeConfig Uf)
          let SIR : ℝ := wilsonAction β (rgDyadicGaugeConfig k (rgDecimatedGaugeConfig Uf))
          constructor
          · have hpow20 : (20 : ℝ) ^ (k + 1) = 20 * (20 : ℝ) ^ k := by rw [pow_succ']
            have h1 : ((15 * β) / (N : ℝ)) * E0 ≤
                ((20 : ℝ) ^ (k + 1)) * (((15 * β) / (N : ℝ)) * E0) :=
              le_mul_of_one_le_left (mul_nonneg hfac_nn hE0_nn) h20_1
            have hexp20 :
                ((20 : ℝ) ^ (k + 1)) * SIR +
                  (((20 : ℝ) ^ (k + 1)) * (15 * β) / (N : ℝ)) * (E0 + Ek) =
                20 * (((20 : ℝ) ^ k) * SIR + (((20 : ℝ) ^ k) * (15 * β) / (N : ℝ)) * Ek) +
                  ((20 : ℝ) ^ (k + 1)) * (((15 * β) / (N : ℝ)) * E0) := by
              rw [hpow20]; ring
            change wilsonAction β Uf ≤
              ((20 : ℝ) ^ (k + 1)) * SIR +
                (((20 : ℝ) ^ (k + 1)) * (15 * β) / (N : ℝ)) * (E0 + Ek)
            rw [hexp20]
            linarith [hup0, hup_k, h1]
          · have hpow4 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by rw [pow_succ']
            have hpow5 : (5 : ℝ) ^ (k + 1) = 5 * (5 : ℝ) ^ k := by rw [pow_succ']
            have h4le5 : 4 * ((((5 : ℝ) ^ k) * (15 * β) / (N : ℝ)) * Ek) ≤
                5 * ((((5 : ℝ) ^ k) * (15 * β) / (N : ℝ)) * Ek) := by
              have hterm_nn : 0 ≤ (((5 : ℝ) ^ k) * (15 * β) / (N : ℝ)) * Ek := by
                have heq : (((5 : ℝ) ^ k) * (15 * β) / (N : ℝ)) * Ek =
                    ((5 : ℝ) ^ k) * ((15 * β) / (N : ℝ)) * Ek := by ring
                rw [heq]
                exact mul_nonneg (mul_nonneg h5_pos hfac_nn) hEk_nn
              linarith
            have hstep1 : 4 * (((4 : ℝ) ^ k) * SIR) ≤
                4 * (((5 : ℝ) ^ k) * wilsonAction β (rgDecimatedGaugeConfig Uf) +
                  (((5 : ℝ) ^ k) * (15 * β) / (N : ℝ)) * Ek) :=
              mul_le_mul_of_nonneg_left hlow_k (by positivity)
            have hstep2 : ((5 : ℝ) ^ k) * (4 * wilsonAction β (rgDecimatedGaugeConfig Uf)) ≤
                ((5 : ℝ) ^ k) * (5 * wilsonAction β Uf + ((15 * β) / (N : ℝ)) * E0) :=
              mul_le_mul_of_nonneg_left hlow0 h5_pos
            have hlhs : ((4 : ℝ) ^ (k + 1)) * SIR = 4 * (((4 : ℝ) ^ k) * SIR) := by
              rw [hpow4]; ring
            have h1le5_E0 :
                ((5 : ℝ) ^ k) * (((15 * β) / (N : ℝ)) * E0) ≤
                  5 * (((5 : ℝ) ^ k) * (((15 * β) / (N : ℝ)) * E0)) := by
              have hterm0_nn : 0 ≤ ((5 : ℝ) ^ k) * (((15 * β) / (N : ℝ)) * E0) :=
                mul_nonneg h5_pos (mul_nonneg hfac_nn hE0_nn)
              linarith
            have hrhs :
                ((5 : ℝ) ^ (k + 1)) * wilsonAction β Uf +
                  (((5 : ℝ) ^ (k + 1)) * (15 * β) / (N : ℝ)) * (E0 + Ek) =
                ((5 : ℝ) ^ k) * (5 * wilsonAction β Uf) +
                  5 * (((5 : ℝ) ^ k) * (((15 * β) / (N : ℝ)) * E0)) +
                  5 * ((((5 : ℝ) ^ k) * (15 * β) / (N : ℝ)) * Ek) := by
              rw [hpow5]; ring
            have hstep2_exp :
                ((5 : ℝ) ^ k) * (5 * wilsonAction β Uf + ((15 * β) / (N : ℝ)) * E0) =
                ((5 : ℝ) ^ k) * (5 * wilsonAction β Uf) +
                  ((5 : ℝ) ^ k) * (((15 * β) / (N : ℝ)) * E0) := by ring
            rw [hstep2_exp] at hstep2
            change ((4 : ℝ) ^ (k + 1)) * SIR ≤
              ((5 : ℝ) ^ (k + 1)) * wilsonAction β Uf +
                (((5 : ℝ) ^ (k + 1)) * (15 * β) / (N : ℝ)) * (E0 + Ek)
            rw [hlhs, hrhs]
            have hmid :
                4 * (((5 : ℝ) ^ k) * wilsonAction β (rgDecimatedGaugeConfig Uf) +
                  (((5 : ℝ) ^ k) * (15 * β) / (N : ℝ)) * Ek) =
                ((5 : ℝ) ^ k) * (4 * wilsonAction β (rgDecimatedGaugeConfig Uf)) +
                  4 * ((((5 : ℝ) ^ k) * (15 * β) / (N : ℝ)) * Ek) := by ring
            rw [hmid] at hstep1
            linarith [hstep1, hstep2, h4le5, h1le5_E0]
        · let Uf : GaugeConfig N (fun α => 2 * dyadicLattice k M α) :=
            fun e => U (reindSite e.1, e.2)
          have hact_Uf : wilsonAction β Uf = wilsonAction β U :=
            wilsonAction_reindex_s1 hsucc.symm β U
          have hv1 := (interScaleFluctuation_adjointCovariance_volumeFree_coercivity_and_action_sandwich
            (N := N) (M := dyadicLattice k M)).2.2.2 hN1 |>.2.2 hβ Uf
          have hvk := hvac_k hβ (rgDecimatedGaugeConfig Uf)
          have hE0_nn : 0 ≤ ∑ e, frobNormSq ((interScaleFluctuation Uf e).1 - 1) :=
            Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _
          have hEk_nn : 0 ≤ dyadicTotalFluctuationSq k (rgDecimatedGaugeConfig Uf) :=
            (dyadicTotalFluctuationSq_nonneg_and_meas_s2 k).1 _
          have hsum_zero_iff :
              (∑ e, frobNormSq ((interScaleFluctuation Uf e).1 - 1)) = 0 ↔
                ∀ e, interScaleFluctuation Uf e = 1 := by
            constructor
            · intro hs e
              have he0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
                frobNormSq_nonneg _).mp hs e (Finset.mem_univ e)
              apply Subtype.ext
              exact (frobNormSq_eq_zero_iff_eq_s2 _ _).mp he0
            · intro hall
              refine Finset.sum_eq_zero fun e _ => ?_
              rw [hall e]; exact frobNormSq_SUN_one_sub_one_s2
          unfold dyadicTotalFluctuationSq rgDyadicGaugeConfig
          rw [← hact_Uf]
          change wilsonAction β Uf = 0 ↔
            wilsonAction β (rgDyadicGaugeConfig k (rgDecimatedGaugeConfig Uf)) = 0 ∧
            (∑ e, frobNormSq ((interScaleFluctuation Uf e).1 - 1)) +
              dyadicTotalFluctuationSq k (rgDecimatedGaugeConfig Uf) = 0
          rw [hv1, hvk, ← hsum_zero_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by linarith⟩
          · rintro ⟨h1, h23⟩
            have h3 : (∑ e, frobNormSq ((interScaleFluctuation Uf e).1 - 1)) = 0 := by linarith
            have h2 : dyadicTotalFluctuationSq k (rgDecimatedGaugeConfig Uf) = 0 := by linarith
            exact ⟨⟨h1, h2⟩, h3⟩

/-- **Weak-Coupling (`β → ∞`) Inter-Scale Fluctuation Peierls Exponential Concentration, `O_N(1 / β)`
Per-Link Variance, and Multi-Scale `2^k • M → M` Dyadic Fluctuation Tower Theorem**:
1. **Weak-Coupling Link-Wise Sub-Gaussian Peierls Tail & `O_N(1 / β)` Variance**:
   Under `μ_{β, 2M}` (`2 ≤ N`, `∀ α, 2 ≤ M α`, `1 ≤ β`, `∀ i : Fin 3, Real.log β ≤ (2 * M i.succ : ℝ)`),
   uniformly for every fine link `e : Link4D (fun α => 2 * M α)` and all 4D torus volumes:
   - `∀ 0 < δ ≤ 1 / 36`, `μ_{β, 2M}({ 5985 δ < ‖(interScaleFluctuation U e).1 - I_N‖_F² }) ≤
       33 exp(stage1CancelRate N - β δ / (2 N))`;
   - `𝔼_{β, 2M}[‖(interScaleFluctuation U e).1 - I_N‖_F²] ≤ (62370 N² · stage1CancelRate N) / β`.
2. **All-Scale `k`-Step Dyadic Fluctuation Tower (`2^k • M → M`)**:
   For every scale depth `k ∈ ℕ`:
   - `dyadicTotalFluctuationSq k` is Borel measurable, non-negative, strictly locally `SU(N)`
     gauge-invariant on `dyadicLattice k M`, and vanishes on every commuting toron `toronFlatConfig W`;
   - For `1 ≤ N` and `0 < β`:
     * `dyadicTotalFluctuationSq k U ≤ ((706176 N²) / β) (k (4 (5 + 30240 N))^k) wilsonAction β U`
       (`M_0, M_1, M_2, M_3`-free!);
     * `wilsonAction β U ≤ 20^k wilsonAction β (rgDyadicGaugeConfig k U) + ((20^k · 15 β) / N) dyadicTotalFluctuationSq k U`
       and `4^k wilsonAction β (rgDyadicGaugeConfig k U) ≤ 5^k wilsonAction β U + ((5^k · 15 β) / N) dyadicTotalFluctuationSq k U`;
     * `wilsonAction β U = 0 ↔ wilsonAction β (rgDyadicGaugeConfig k U) = 0 ∧ dyadicTotalFluctuationSq k U = 0`;
   - At weak coupling (`2 ≤ N`, `∀ α, 2 ≤ M α`, `1 ≤ k`, `1 ≤ β`,
     `∀ i : Fin 3, Real.log β ≤ (dyadicLattice k M i.succ : ℝ)`):
     `𝔼_{β, 2^k M}[dyadicTotalFluctuationSq k U] ≤
       ((4237056 N² · stage1CancelRate N) / β) * (k * (4 * (5 + 30240 N))^k * ∏_α (dyadicLattice k M α))`. -/
theorem interScaleFluctuation_weakCoupling_peierls_and_multiscale_dyadic_tower
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    (2 ≤ N → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ {β : ℝ}, 1 ≤ β →
        (∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ)) →
        ∀ e : Link4D (fun α => 2 * M α),
          (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 36 →
            wilsonProb N (fun α => 2 * M α) β
                { U : GaugeConfig N (fun α => 2 * M α) |
                  5985 * δ < frobNormSq ((interScaleFluctuation U e).1 - 1) } ≤
              33 * Real.exp (stage1CancelRate N - (β * δ) / (2 * (N : ℝ)))) ∧
          wilsonExpectation N (fun α => 2 * M α) β
              (fun U => frobNormSq ((interScaleFluctuation U e).1 - 1)) ≤
            (62370 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) ∧
    (∀ k : ℕ,
      Measurable (dyadicTotalFluctuationSq (N := N) (M := M) k) ∧
      (∀ U : GaugeConfig N (dyadicLattice k M), 0 ≤ dyadicTotalFluctuationSq k U) ∧
      (∀ (γ : Site4D (dyadicLattice k M) → SUN N)
         (U : GaugeConfig N (dyadicLattice k M)),
        dyadicTotalFluctuationSq k (gaugeTransform γ U) = dyadicTotalFluctuationSq k U) ∧
      (∀ W : Fin 4 → SUN N,
        (∀ {μ ν : Fin 4}, μ < ν → W μ * W ν = W ν * W μ) →
        dyadicTotalFluctuationSq k (toronFlatConfig (L := dyadicLattice k M) W) = 0) ∧
      (1 ≤ N →
        (∀ {β : ℝ}, 0 < β → ∀ U : GaugeConfig N (dyadicLattice k M),
          dyadicTotalFluctuationSq k U ≤
            ((706176 * (N : ℝ) ^ 2) / β) *
              ((k : ℝ) * (4 * (5 + 30240 * (N : ℝ))) ^ k) * wilsonAction β U) ∧
        (∀ {β : ℝ}, 0 ≤ β → ∀ U : GaugeConfig N (dyadicLattice k M),
          wilsonAction β U ≤
            ((20 : ℝ) ^ k) * wilsonAction β (rgDyadicGaugeConfig k U) +
              (((20 : ℝ) ^ k) * (15 * β) / (N : ℝ)) * dyadicTotalFluctuationSq k U ∧
          ((4 : ℝ) ^ k) * wilsonAction β (rgDyadicGaugeConfig k U) ≤
            ((5 : ℝ) ^ k) * wilsonAction β U +
              (((5 : ℝ) ^ k) * (15 * β) / (N : ℝ)) * dyadicTotalFluctuationSq k U) ∧
        (∀ {β : ℝ}, 0 < β → ∀ U : GaugeConfig N (dyadicLattice k M),
          wilsonAction β U = 0 ↔
            wilsonAction β (rgDyadicGaugeConfig k U) = 0 ∧
            dyadicTotalFluctuationSq k U = 0))) ∧
    (2 ≤ N → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ {k : ℕ} {β : ℝ}, 1 ≤ k → 1 ≤ β →
        (∀ i : Fin 3, Real.log β ≤ ((dyadicLattice k M i.succ : ℕ) : ℝ)) →
        wilsonExpectation N (dyadicLattice k M) β (dyadicTotalFluctuationSq k) ≤
          ((4237056 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) *
            ((k : ℝ) * (4 * (5 + 30240 * (N : ℝ))) ^ k *
              ∏ α : Fin 4, (dyadicLattice k M α : ℝ))) := by
  refine ⟨fun hN hM2 {β} hβ hlog e =>
      singleLink_interScaleFluctuation_peierls_and_moment_s2 hN hM2 hβ hlog e,
    fun k => ?_,
    fun hN2 hM2 {k} {β} hk1 hβ hlog => ?_⟩
  · rcases dyadicTotalFluctuationSq_nonneg_and_meas_s2 (N := N) (M := M) k with ⟨hnn, hmeas⟩
    rcases dyadicTotalFluctuationSq_properties_s2 (N := N) (M := M) k with ⟨hg, htor, hN_p⟩
    exact ⟨hmeas, hnn, hg, htor, hN_p⟩
  · have hN1 : 1 ≤ N := by omega
    have hβ_pos : 0 < β := by linarith
    let Lk := dyadicLattice k M
    let Mprev := dyadicLattice (k - 1) M
    have hk_eq : k = (k - 1) + 1 := by omega
    have heven_k : ∀ α : Fin 4, Lk α = 2 * Mprev α := by
      intro α; dsimp only [Lk, Mprev]
      conv_lhs => rw [hk_eq]
      unfold dyadicLattice; rw [pow_succ']; ring
    have hMprev2 : ∀ α : Fin 4, 2 ≤ Mprev α := by
      intro α; dsimp only [Mprev, dyadicLattice]
      have hpow1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by decide)
      exact le_trans (by have := hM2 α; omega) (Nat.mul_le_mul_right (M α) hpow1)
    have hZ_pos : 0 < partitionFunction N Lk β := partitionFunction_pos N Lk β
    have hbw_cont : Continuous (boltzmannWeight (N := N) (L := Lk) β) :=
      continuous_boltzmannWeight β
    have hact_int :
        Integrable (fun U : GaugeConfig N Lk => wilsonAction β U * boltzmannWeight β U)
          (configHaar N Lk) :=
      ((continuous_wilsonAction β).mul hbw_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rcases dyadicTotalFluctuationSq_nonneg_and_meas_s2 (N := N) (M := M) k with ⟨hnn, hmeas⟩
    let Ck : ℝ := ((706176 * (N : ℝ) ^ 2) / β) * ((k : ℝ) * (4 * (5 + 30240 * (N : ℝ))) ^ k)
    have hCk_nn : 0 ≤ Ck := mul_nonneg (div_nonneg (by positivity) (le_of_lt hβ_pos))
      (mul_nonneg (Nat.cast_nonneg k) (by positivity))
    have hpt : ∀ U : GaugeConfig N Lk, dyadicTotalFluctuationSq k U ≤ Ck * wilsonAction β U :=
      (dyadicTotalFluctuationSq_properties_s2 (N := N) (M := M) k).2.2 hN1 |>.1 hβ_pos
    have hCk_int :
        Integrable (fun U : GaugeConfig N Lk => (Ck * wilsonAction β U) * boltzmannWeight β U)
          (configHaar N Lk) := by
      have hfn : (fun U : GaugeConfig N Lk => (Ck * wilsonAction β U) * boltzmannWeight β U) =
          fun U => Ck * (wilsonAction β U * boltzmannWeight β U) := by funext U; ring
      rw [hfn]; exact hact_int.const_mul Ck
    have hdyad_int :
        Integrable (fun U : GaugeConfig N Lk => dyadicTotalFluctuationSq k U * boltzmannWeight β U)
          (configHaar N Lk) := by
      refine hCk_int.mono' (hmeas.mul hbw_cont.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
      rw [Real.norm_of_nonneg (mul_nonneg (hnn U) hbw_nn)]
      exact mul_le_mul_of_nonneg_right (hpt U) hbw_nn
    have hmono :
        wilsonExpectation N Lk β (dyadicTotalFluctuationSq k) ≤
          Ck * wilsonExpectation N Lk β (wilsonAction β) := by
      have hm0 :
          wilsonExpectation N Lk β (dyadicTotalFluctuationSq k) ≤
            wilsonExpectation N Lk β (fun U => Ck * wilsonAction β U) := by
        unfold wilsonExpectation
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
        exact integral_mono hdyad_int hCk_int fun U =>
          mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))
      rwa [wilsonExpectation_const_mul] at hm0
    have hfine_exp :
        wilsonExpectation N Lk β (wilsonAction β) ≤
          6 * (∏ α : Fin 4, (Lk α : ℝ)) * stage1CancelRate N := by
      have hl := (weakCoupling_global_toronQuotient_and_rgIterated_action_localization
        (N := N) (L := Lk) hN2 heven_k hMprev2 hβ hlog).2.2.2.2 0
      simpa [rgIteratedGaugeConfig] using hl.2
    calc wilsonExpectation N Lk β (dyadicTotalFluctuationSq k)
        ≤ Ck * (6 * (∏ α : Fin 4, (Lk α : ℝ)) * stage1CancelRate N) :=
          le_trans hmono (mul_le_mul_of_nonneg_left hfine_exp hCk_nn)
      _ = ((4237056 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) *
            ((k : ℝ) * (4 * (5 + 30240 * (N : ℝ))) ^ k *
              ∏ α : Fin 4, (dyadicLattice k M α : ℝ)) := by
          dsimp only [Ck, Lk]
          ring
/-! ## Section 3: Non-Perturbative Temporal Correlator Turnaround Symmetry, Secant-to-Single-Step
Root Sharpening, Constructive Polynomial Positive-Time Step-Ratio Persistence, and Multi-Scale
Dyadic RG Block-Correlator Matching -/

/-- Un-stapled `2×` sublattice-decimated gauge configuration `GaugeConfig N (fun α => 2 * M α) →
GaugeConfig N M` assigning to each coarse link `(y, μ)` the direct `2`-step fine parallel transport
`U (2 y, μ) * U (2 y + e_μ, μ)`, preserving strict zero-time-slice spatial locality (`t = 0`) and
exact 4D Osterwalder–Schrader reflection positivity. -/
def pureDecimatedGaugeConfig {N : ℕ} {M : Fin 4 → ℕ}
    (U : GaugeConfig N (fun α => 2 * M α)) : GaugeConfig N M :=
  fun e => U (embedEvenSite e.1, e.2) * U (shiftSite (embedEvenSite e.1) e.2, e.2)

/-- `k`-step dyadic un-stapled sublattice-decimated gauge configuration
`GaugeConfig N (dyadicLattice k M) → GaugeConfig N M` iterating `pureDecimatedGaugeConfig` across
`k` successive `2×` lattice-halving scales while preserving strict `t = 0` spatial locality and 4D
Osterwalder–Schrader reflection positivity. -/
def pureDyadicGaugeConfig {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ}, GaugeConfig N (dyadicLattice k M) → GaugeConfig N M
  | 0, M, U =>
      fun e => U (fun α => (((e.1 α).val : ℕ) : ZMod (dyadicLattice 0 M α)), e.2)
  | k + 1, M, U =>
      pureDyadicGaugeConfig k
        (pureDecimatedGaugeConfig (M := dyadicLattice k M)
          (fun e => U (fun α => (((e.1 α).val : ℕ) : ZMod (dyadicLattice (k + 1) M α)), e.2)))

private theorem correlator_step_ratio_hierarchy_and_secant_s3 {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M₀ : ℕ} (heven : L 0 = 2 * M₀) (hM2 : 2 ≤ M₀)
    {β : ℝ} (hβ : 0 ≤ β) {O : GaugeConfig N L → ℝ}
    (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O) :
    let C := sliceConnectedCorrelator N L β O
    (∀ τ : ℕ, 0 ≤ C τ) ∧
    (∀ {τ : ℕ}, τ ≤ L 0 → C (L 0 - τ) = C τ) ∧
    (0 < C M₀ → 1 ≤ C (M₀ + 1) / C M₀) ∧
    (∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ < M₀ → 0 < C (τ₂ + 1) →
      0 < C 0 ∧ 0 < C 1 ∧ 0 < C τ₁ ∧ 0 < C (τ₁ + 1) ∧ 0 < C τ₂ ∧
      C 1 / C 0 ≤ C (τ₁ + 1) / C τ₁ ∧
      C (τ₁ + 1) / C τ₁ ≤ C (τ₂ + 1) / C τ₂ ∧
      C (τ₂ + 1) / C τ₂ ≤ 1) ∧
    (∀ {t₀ m : ℕ}, t₀ < m → m < M₀ → 0 < C m →
      0 < C (m + 1) ∧ 0 < C t₀ ∧
      C m / C t₀ ≤ (C (m + 1) / C m) ^ (m - t₀) ∧
      Real.exp (-(Real.log (C t₀ / C m)) / ((m - t₀ : ℕ) : ℝ)) ≤ C (m + 1) / C m ∧
      ∀ {s : ℕ}, m + s ≤ M₀ → (C (m + 1) / C m) ^ s ≤ C (m + s) / C m) := by
  intro C
  have hnn : ∀ τ : ℕ, 0 ≤ C τ :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ hO hO_gauge hO_cont
  have hrefl : ∀ {τ : ℕ}, τ ≤ L 0 → C (L 0 - τ) = C τ := by
    intro τ hτ
    rw [heven] at hτ ⊢
    exact sliceConnectedCorrelator_reflect_period heven β hO hτ
  have hturn : 0 < C M₀ → 1 ≤ C (M₀ + 1) / C M₀ := by
    intro hCM_pos
    have hsym : C (M₀ + 1) = C (M₀ - 1) := by
      have hr := sliceConnectedCorrelator_reflect_period heven β hO (τ := M₀ + 1) (by omega)
      rw [show 2 * M₀ - (M₀ + 1) = M₀ - 1 by omega] at hr
      exact hr.symm
    have hant := sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont
      (show M₀ - 1 ≤ M₀ by omega) le_rfl
    rw [hsym]
    exact (one_le_div hCM_pos).mpr hant
  have hpos_down : ∀ {K : ℕ}, K ≤ M₀ → 0 < C K → ∀ t : ℕ, t ≤ K → 0 < C t := by
    intro K hKM hCK t htK
    exact lt_of_lt_of_le hCK
      (sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont htK hKM)
  have hratio_step : ∀ {t : ℕ}, t + 1 < M₀ → 0 < C (t + 2) →
      C (t + 1) / C t ≤ C (t + 2) / C (t + 1) := by
    intro t htM hCt2
    have hpos : ∀ j : ℕ, j ≤ t + 2 → 0 < C j := hpos_down (by omega) hCt2
    have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
      (τ := t + 1) (by omega) (by omega)
    change (C (t + 1)) ^ 2 ≤ C (t + 1 - 1) * C (t + 1 + 1) at hlc
    rw [show t + 1 - 1 = t by omega, show t + 1 + 1 = t + 2 by omega] at hlc
    rw [div_le_div_iff₀ (hpos t (by omega)) (hpos (t + 1) (by omega))]
    nlinarith
  have hratio_chain : ∀ (a d : ℕ), a + d < M₀ → 0 < C (a + d + 1) →
      C (a + 1) / C a ≤ C (a + d + 1) / C (a + d) := by
    intro a d
    induction d with
    | zero => intro _ _; simp
    | succ d ih =>
        intro hadM hpos1
        have hpos_prev : 0 < C (a + d + 1) :=
          hpos_down (by omega) hpos1 (a + d + 1) (by omega)
        have h1 := ih (by omega) hpos_prev
        have h2 := hratio_step (t := a + d) (by omega)
          (by simpa [Nat.add_assoc] using hpos1)
        simpa [Nat.add_assoc] using le_trans h1 h2
  refine ⟨hnn, hrefl, hturn, ?_, ?_⟩
  · intro τ₁ τ₂ h12 h2M hC21
    have hpos : ∀ t : ℕ, t ≤ τ₂ + 1 → 0 < C t := hpos_down (by omega) hC21
    have hc01 := hratio_chain 0 τ₁ (by omega) (by simpa using hpos (τ₁ + 1) (by omega))
    simp only [zero_add] at hc01
    have hc12 : C (τ₁ + 1) / C τ₁ ≤ C (τ₂ + 1) / C τ₂ := by
      have hd := hratio_chain τ₁ (τ₂ - τ₁) (by omega)
        (by rw [Nat.add_sub_of_le h12]; exact hC21)
      rwa [Nat.add_sub_of_le h12] at hd
    have hle1 : C (τ₂ + 1) / C τ₂ ≤ 1 :=
      (div_le_one (hpos τ₂ (by omega))).mpr
        (sliceConnectedCorrelator_unit_antitone heven hM2 hβ hO hO_gauge hO_cont
          (show τ₂ ≤ τ₂ + 1 by omega) (by omega))
    exact ⟨hpos 0 (by omega), hpos 1 (by omega), hpos τ₁ (by omega),
      hpos (τ₁ + 1) (by omega), hpos τ₂ (by omega), hc01, hc12, hle1⟩
  · intro t₀ m htm hmM hCm
    have hCm1 : 0 < C (m + 1) := by
      have hlc := sliceConnectedCorrelator_unit_logConvex heven hM2 hβ hO hO_gauge hO_cont
        (τ := m) (by omega) (by omega)
      change (C m) ^ 2 ≤ C (m - 1) * C (m + 1) at hlc
      by_contra hnot
      have hz : C (m + 1) = 0 := le_antisymm (not_lt.mp hnot) (hnn (m + 1))
      rw [hz, mul_zero] at hlc
      linarith [sq_pos_of_pos hCm]
    have hpos : ∀ t : ℕ, t ≤ m + 1 → 0 < C t := hpos_down (by omega) hCm1
    let r : ℝ := C (m + 1) / C m
    have hr_pos : 0 < r := div_pos hCm1 hCm
    have htelescope : ∀ k : ℕ, t₀ + k ≤ m →
        C (t₀ + k) / C t₀ ≤ r ^ k := by
      intro k
      induction k with
      | zero =>
          intro _
          simp only [add_zero, pow_zero]
          rw [div_self (ne_of_gt (hpos t₀ (by omega)))]
      | succ k ih =>
          intro htk
          have hprev := ih (by omega)
          have hstep_k : C (t₀ + k + 1) / C (t₀ + k) ≤ r := by
            have hd := hratio_chain (t₀ + k) (m - (t₀ + k)) (by omega)
              (by rw [Nat.add_sub_of_le (by omega)]; exact hCm1)
            rwa [Nat.add_sub_of_le (by omega)] at hd
          have hprod : (C (t₀ + k) / C t₀) * (C (t₀ + k + 1) / C (t₀ + k)) ≤ r ^ k * r :=
            mul_le_mul hprev hstep_k
              (div_nonneg (le_of_lt (hpos _ (by omega))) (le_of_lt (hpos _ (by omega))))
              (le_of_lt (pow_pos hr_pos k))
          have htk_ne : C (t₀ + k) ≠ 0 := ne_of_gt (hpos (t₀ + k) (by omega))
          have htel : (C (t₀ + k) / C t₀) * (C (t₀ + k + 1) / C (t₀ + k)) =
              C (t₀ + (k + 1)) / C t₀ := by
            rw [show t₀ + (k + 1) = t₀ + k + 1 by omega]
            field_simp [htk_ne, ne_of_gt (hpos t₀ (by omega))]
          rw [htel, ← pow_succ] at hprod
          exact hprod
    have hsec : C m / C t₀ ≤ r ^ (m - t₀) := by
      have ht := htelescope (m - t₀) (by omega)
      rwa [Nat.add_sub_of_le (le_of_lt htm)] at ht
    have hCt₀_pos : 0 < C t₀ := hpos t₀ (by omega)
    have hroot : Real.exp (-(Real.log (C t₀ / C m)) / ((m - t₀ : ℕ) : ℝ)) ≤ r := by
      have hratio_pos : 0 < C m / C t₀ := div_pos hCm hCt₀_pos
      have hlog_le : Real.log (C m / C t₀) ≤ ((m - t₀ : ℕ) : ℝ) * Real.log r := by
        rw [← Real.log_pow]
        exact Real.log_le_log hratio_pos hsec
      have hlog_inv : Real.log (C m / C t₀) = -Real.log (C t₀ / C m) := by
        have hinv : C m / C t₀ = (C t₀ / C m)⁻¹ := (inv_div (C t₀) (C m)).symm
        rw [hinv, Real.log_inv]
      rw [hlog_inv] at hlog_le
      have hgap_pos : (0 : ℝ) < ((m - t₀ : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt htm
      have hdiv_le : -(Real.log (C t₀ / C m)) / ((m - t₀ : ℕ) : ℝ) ≤ Real.log r :=
        (div_le_iff₀ hgap_pos).mpr (by linarith)
      calc Real.exp (-(Real.log (C t₀ / C m)) / ((m - t₀ : ℕ) : ℝ))
          ≤ Real.exp (Real.log r) := Real.exp_le_exp.mpr hdiv_le
        _ = r := Real.exp_log hr_pos
    refine ⟨hCm1, hCt₀_pos, hsec, hroot, fun {s} hms => ?_⟩
    have hr_mul : r * C m ≤ C (m + 1) :=
      le_of_eq (div_mul_cancel₀ (C (m + 1)) (ne_of_gt hCm))
    have hprop := (sliceConnectedCorrelator_ge_pow_posTime_unit_ratio
      heven hM2 hβ hO hO_gauge hO_cont hr_pos hCm hr_mul s hms).2.2
    exact (le_div_iff₀ hCm).mpr hprop

private theorem ratio_from_log_inv_and_allTime_pos_s3
    {C : ℕ → ℝ} {M₀ D : ℕ} {c_var K β : ℝ}
    (hc_pos : 0 < c_var) (hK_pos : 0 < K) (hβ_pos : 0 < β)
    (hstep_law :
      (∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ < M₀ → 0 < C (τ₂ + 1) →
        0 < C 0 ∧ 0 < C 1 ∧ 0 < C τ₁ ∧ 0 < C (τ₁ + 1) ∧ 0 < C τ₂ ∧
        C 1 / C 0 ≤ C (τ₁ + 1) / C τ₁ ∧
        C (τ₁ + 1) / C τ₁ ≤ C (τ₂ + 1) / C τ₂ ∧
        C (τ₂ + 1) / C τ₂ ≤ 1) ∧
      (∀ {m s : ℕ}, m < M₀ → 0 < C (m + 1) → m + s ≤ M₀ →
        (C (m + 1) / C m) ^ s ≤ C (m + s) / C m))
    (hC_pos_all : ∀ {t : ℕ}, t ≤ M₀ → 0 < C t)
    (hlog01 : Real.log (C 0 / C 1) ≤ Real.log (K / c_var) + (D : ℝ) * Real.log β) :
    ∀ {τ : ℕ}, τ < M₀ →
      (c_var / K) / β ^ D ≤ C (τ + 1) / C τ ∧
      C (τ + 1) / C τ ≤ 1 ∧
      ∀ {s : ℕ}, τ + s ≤ M₀ →
        ((c_var / K) / β ^ D) ^ s ≤ C (τ + s) / C τ := by
  intro τ hτM
  have hC0_pos : 0 < C 0 := hC_pos_all (Nat.zero_le M₀)
  have hC1_pos : 0 < C 1 := hC_pos_all (by omega : 1 ≤ M₀)
  have hKc_pos : 0 < K / c_var := div_pos hK_pos hc_pos
  have hexp_le : C 0 / C 1 ≤ (K / c_var) * β ^ D := by
    have he := Real.exp_le_exp.mpr hlog01
    rw [Real.exp_log (div_pos hC0_pos hC1_pos), Real.exp_add, Real.exp_log hKc_pos] at he
    have hb_pow : Real.exp ((D : ℝ) * Real.log β) = β ^ D := by
      have h1 : Real.exp ((D : ℝ) * Real.log β) = (Real.exp (Real.log β)) ^ D := by
        rw [← Real.exp_nat_mul, mul_comm]
      rw [h1, Real.exp_log hβ_pos]
    rwa [hb_pow] at he
  have h01_ge : (c_var / K) / β ^ D ≤ C 1 / C 0 := by
    have hinv := one_div_le_one_div_of_le (div_pos hC0_pos hC1_pos) hexp_le
    have hl : 1 / ((K / c_var) * β ^ D) = (c_var / K) / β ^ D := by
      field_simp [ne_of_gt hc_pos, ne_of_gt hK_pos, ne_of_gt (pow_pos hβ_pos D)]
    have hr : 1 / (C 0 / C 1) = C 1 / C 0 := one_div_div (C 0) (C 1)
    rwa [hl, hr] at hinv
  have hCτ1_pos : 0 < C (τ + 1) := hC_pos_all (by omega)
  rcases hstep_law.1 le_rfl hτM hCτ1_pos with ⟨_, _, _, _, _, h01_le, _, hle1⟩
  have hstep_ge : (c_var / K) / β ^ D ≤ C (τ + 1) / C τ := le_trans h01_ge h01_le
  refine ⟨hstep_ge, hle1, fun {s} hτs => ?_⟩
  have hpow_le : ((c_var / K) / β ^ D) ^ s ≤ (C (τ + 1) / C τ) ^ s :=
    pow_le_pow_left₀ (by positivity) hstep_ge s
  exact le_trans hpow_le (hstep_law.2 hτM hCτ1_pos hτs)

/-- **Temporal Correlator Periodic Turnaround Symmetry, Positive-Time Monotone Step-Ratio Hierarchy,
Secant-to-Single-Step Root Sharpening, and Constructive Polynomial Weak-Coupling Step-Ratio Bounds**:
1. **Universal OS Correlator Ratio & Secant-to-Single-Step Root Sharpening Laws**:
   For every gauge-invariant continuous zero-slice spatial observable `O : GaugeConfig N L → ℝ`
   on an even-time 4D torus `L 0 = 2 * M₀` (`2 ≤ M₀`, `0 ≤ β`, `C := sliceConnectedCorrelator N L β O`):
   - `∀ τ : ℕ, 0 ≤ C τ`, `∀ τ ≤ L 0, C (L 0 - τ) = C τ`, and `0 < C M₀ → 1 ≤ C (M₀ + 1) / C M₀`;
   - Across all positive lags `0 ≤ τ₁ ≤ τ₂ < M₀` with `0 < C (τ₂ + 1)`:
     `C 1 / C 0 ≤ C (τ₁ + 1) / C τ₁ ≤ C (τ₂ + 1) / C τ₂ ≤ 1`;
   - Across any positive-time secant interval `0 ≤ t₀ < m < M₀` with `0 < C m`:
     `0 < C (m + 1)`, `C m / C t₀ ≤ (C (m + 1) / C m) ^ (m - t₀)`,
     `exp(-(ln(C t₀ / C m)) / (m - t₀)) ≤ C (m + 1) / C m`, and
     `∀ s : ℕ, m + s ≤ M₀ → (C (m + 1) / C m) ^ s ≤ C (m + s) / C m`.
2. **Constructive (`∃ β₀`-Free, `e^{-cβ}`-Free) Polynomial Weak-Coupling Consecutive & Multi-Step
   Temporal Correlator Ratio Lower Bounds**:
   For every `N ≥ 2` and `β ≥ constructiveWeakCouplingThreshold N` (`L μ = 2 * M μ`,
   `∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)`), uniformly across all `0 ≤ τ < M 0` and `τ + s ≤ M 0`:
   - `zeroSliceSpatialPlaquette x` (`2 ≤ M μ`, `c_var_sp = (N² - 1) / (1152 N²)`):
     `(c_var_sp / spatialPlaqSharpPolyConst N) / β^(4 N² + 2) ≤ C_sp (τ + 1) / C_sp τ ≤ 1` and
     `((c_var_sp / spatialPlaqSharpPolyConst N) / β^(4 N² + 2))^s ≤ C_sp (τ + s) / C_sp τ`;
   - `zeroSliceCubicScalarPlaquette x` (`2 ≤ M μ`, `c_var_cub = (N² - 1) / (10368 N²)`):
     `(c_var_cub / cubicPlaqPolyConst N) / β^(cubicPlaqPolyDeg N + 2) ≤ C_cub (τ + 1) / C_cub τ ≤ 1`
     and `((c_var_cub / cubicPlaqPolyConst N) / β^(cubicPlaqPolyDeg N + 2))^s ≤ C_cub (τ + s) / C_cub τ`;
   - `zeroSliceOctahedralScalarPlaquette x` (`2 ≤ M 0`, `3 ≤ M i.succ`, `c_var_oct = (N² - 1) / (165888 N²)`):
     `(c_var_oct / octahedralPlaqPolyConst N) / β^(octahedralPlaqPolyDeg N + 2) ≤ C_oct (τ + 1) / C_oct τ ≤ 1`
     and `((c_var_oct / octahedralPlaqPolyConst N) / β^(octahedralPlaqPolyDeg N + 2))^s ≤ C_oct (τ + s) / C_oct τ`. -/
theorem temporalCorrelator_periodicTurnaround_secantRoot_and_weakCoupling_stepRatio_bounds :
    (∀ {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {M₀ : ℕ},
      L 0 = 2 * M₀ → 2 ≤ M₀ →
      ∀ {β : ℝ}, 0 ≤ β →
      ∀ {O : GaugeConfig N L → ℝ},
        IsZeroSliceSpatialObservable O →
        (∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U) →
        Continuous O →
        let C := sliceConnectedCorrelator N L β O
        (∀ τ : ℕ, 0 ≤ C τ) ∧
        (∀ {τ : ℕ}, τ ≤ L 0 → C (L 0 - τ) = C τ) ∧
        (0 < C M₀ → 1 ≤ C (M₀ + 1) / C M₀) ∧
        (∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ < M₀ → 0 < C (τ₂ + 1) →
          0 < C 0 ∧ 0 < C 1 ∧ 0 < C τ₁ ∧ 0 < C (τ₁ + 1) ∧ 0 < C τ₂ ∧
          C 1 / C 0 ≤ C (τ₁ + 1) / C τ₁ ∧
          C (τ₁ + 1) / C τ₁ ≤ C (τ₂ + 1) / C τ₂ ∧
          C (τ₂ + 1) / C τ₂ ≤ 1) ∧
        (∀ {t₀ m : ℕ}, t₀ < m → m < M₀ → 0 < C m →
          0 < C (m + 1) ∧ 0 < C t₀ ∧
          C m / C t₀ ≤ (C (m + 1) / C m) ^ (m - t₀) ∧
          Real.exp (-(Real.log (C t₀ / C m)) / ((m - t₀ : ℕ) : ℝ)) ≤ C (m + 1) / C m ∧
          ∀ {s : ℕ}, m + s ≤ M₀ → (C (m + 1) / C m) ^ s ≤ C (m + s) / C m)) ∧
    (∀ {N : ℕ}, 2 ≤ N →
      let c_var_sp : ℝ := ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2)
      let c_var_cub : ℝ := ((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2)
      let c_var_oct : ℝ := ((N : ℝ) ^ 2 - 1) / (165888 * (N : ℝ) ^ 2)
      (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ},
        (∀ μ : Fin 4, L μ = 2 * M μ) → (∀ μ : Fin 4, 2 ≤ M μ) →
        ∀ {β : ℝ}, constructiveWeakCouplingThreshold N ≤ β →
        (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
        ∀ (x : Site4D L) {τ : ℕ}, τ < M 0 →
          let C_sp := sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x)
          (c_var_sp / spatialPlaqSharpPolyConst N) / β ^ (4 * N ^ 2 + 2) ≤
            C_sp (τ + 1) / C_sp τ ∧
          C_sp (τ + 1) / C_sp τ ≤ 1 ∧
          ∀ {s : ℕ}, τ + s ≤ M 0 →
            ((c_var_sp / spatialPlaqSharpPolyConst N) / β ^ (4 * N ^ 2 + 2)) ^ s ≤
              C_sp (τ + s) / C_sp τ) ∧
      (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ},
        (∀ μ : Fin 4, L μ = 2 * M μ) → (∀ μ : Fin 4, 2 ≤ M μ) →
        ∀ {β : ℝ}, constructiveWeakCouplingThreshold N ≤ β →
        (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
        ∀ (x : Site4D L) {τ : ℕ}, τ < M 0 →
          let C_cub := sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x)
          (c_var_cub / cubicPlaqPolyConst N) / β ^ (cubicPlaqPolyDeg N + 2) ≤
            C_cub (τ + 1) / C_cub τ ∧
          C_cub (τ + 1) / C_cub τ ≤ 1 ∧
          ∀ {s : ℕ}, τ + s ≤ M 0 →
            ((c_var_cub / cubicPlaqPolyConst N) / β ^ (cubicPlaqPolyDeg N + 2)) ^ s ≤
              C_cub (τ + s) / C_cub τ) ∧
      (∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {M : Fin 4 → ℕ},
        (∀ μ : Fin 4, L μ = 2 * M μ) → 2 ≤ M 0 → (∀ i : Fin 3, 3 ≤ M i.succ) →
        ∀ {β : ℝ}, constructiveWeakCouplingThreshold N ≤ β →
        (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
        ∀ (x : Site4D L) {τ : ℕ}, τ < M 0 →
          let C_oct := sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x)
          (c_var_oct / octahedralPlaqPolyConst N) / β ^ (octahedralPlaqPolyDeg N + 2) ≤
            C_oct (τ + 1) / C_oct τ ∧
          C_oct (τ + 1) / C_oct τ ≤ 1 ∧
          ∀ {s : ℕ}, τ + s ≤ M 0 →
            ((c_var_oct / octahedralPlaqPolyConst N) / β ^ (octahedralPlaqPolyDeg N + 2)) ^ s ≤
              C_oct (τ + s) / C_oct τ)) := by
  refine ⟨?_, fun {N} hN => ?_⟩
  · intro N L _ M₀ heven hM2 β hβ O hO hO_g hO_c
    exact correlator_step_ratio_hierarchy_and_secant_s3 heven hM2 hβ hO hO_g hO_c
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  let c_var_sp : ℝ := ((N : ℝ) ^ 2 - 1) / (1152 * (N : ℝ) ^ 2)
  let c_var_cub : ℝ := ((N : ℝ) ^ 2 - 1) / (10368 * (N : ℝ) ^ 2)
  let c_var_oct : ℝ := ((N : ℝ) ^ 2 - 1) / (165888 * (N : ℝ) ^ 2)
  have hc_sp_pos : 0 < c_var_sp := by dsimp only [c_var_sp]; positivity
  have hc_cub_pos : 0 < c_var_cub := by dsimp only [c_var_cub]; positivity
  have hc_oct_pos : 0 < c_var_oct := by dsimp only [c_var_oct]; positivity
  rcases constructive_weakCoupling_correlator_poly_survival_all_times hN with
    ⟨hpoly_sp, hpoly_cub, hpoly_oct⟩
  refine ⟨?_, ?_, ?_⟩
  · intro L _ M heven hM2 β hβ hlogLs x τ hτM
    have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
      (le_trans (le_max_left _ _) hβ)
    rcases hpoly_sp L heven hM2 hβ hlogLs x with ⟨_, hlog01, hall⟩
    have hK_pos : 0 < spatialPlaqSharpPolyConst N := spatialPlaqSharpPolyConst_pos N
    have hpos_all : ∀ {t : ℕ}, t ≤ M 0 →
        0 < sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) t := fun {t} ht =>
      lt_of_lt_of_le (by positivity) (hall ht).1
    have hgen := correlator_step_ratio_hierarchy_and_secant_s3 (N := N) (heven 0) (hM2 0)
      (le_of_lt hβ_pos)
      (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
      (zeroSliceSpatialPlaquette_gaugeTransform x)
      (continuous_zeroSliceSpatialPlaquette x)
    exact ratio_from_log_inv_and_allTime_pos_s3 hc_sp_pos hK_pos hβ_pos
      ⟨hgen.2.2.2.1, fun {m s} hm hCm1 hms => by
        have hCm : 0 < sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) m :=
          (hgen.2.2.2.1 le_rfl hm hCm1).2.2.2.2.1
        have hr_pos :
            0 < sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) (m + 1) /
              sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) m :=
          div_pos hCm1 hCm
        have hr_mul := le_of_eq (div_mul_cancel₀
          (sliceConnectedCorrelator N L β (zeroSliceSpatialPlaquette x) (m + 1))
          (ne_of_gt hCm))
        exact (le_div_iff₀ hCm).mpr ((sliceConnectedCorrelator_ge_pow_posTime_unit_ratio
          (heven 0) (hM2 0) (le_of_lt hβ_pos)
          (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette x)
          (zeroSliceSpatialPlaquette_gaugeTransform x)
          (continuous_zeroSliceSpatialPlaquette x) hr_pos hCm hr_mul s hms).2.2)⟩
      hpos_all hlog01 hτM
  · intro L _ M heven hM2 β hβ hlogLs x τ hτM
    have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
      (le_trans (le_max_left _ _) hβ)
    rcases hpoly_cub L heven hM2 hβ hlogLs x with ⟨_, hlog01, hall⟩
    have hK_pos : 0 < cubicPlaqPolyConst N := cubicPlaqPolyConst_pos N
    have hpos_all : ∀ {t : ℕ}, t ≤ M 0 →
        0 < sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) t := fun {t} ht =>
      lt_of_lt_of_le (by positivity) (hall ht).1
    have hgen := correlator_step_ratio_hierarchy_and_secant_s3 (N := N) (heven 0) (hM2 0)
      (le_of_lt hβ_pos)
      (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette x)
      (zeroSliceCubicScalarPlaquette_gaugeTransform x)
      (continuous_zeroSliceCubicScalarPlaquette x)
    exact ratio_from_log_inv_and_allTime_pos_s3 hc_cub_pos hK_pos hβ_pos
      ⟨hgen.2.2.2.1, fun {m s} hm hCm1 hms => by
        have hCm : 0 < sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) m :=
          (hgen.2.2.2.1 le_rfl hm hCm1).2.2.2.2.1
        have hr_pos : 0 < sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) (m + 1) /
            sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) m := div_pos hCm1 hCm
        have hr_mul := le_of_eq (div_mul_cancel₀
          (sliceConnectedCorrelator N L β (zeroSliceCubicScalarPlaquette x) (m + 1)) (ne_of_gt hCm))
        exact (le_div_iff₀ hCm).mpr ((sliceConnectedCorrelator_ge_pow_posTime_unit_ratio
          (heven 0) (hM2 0) (le_of_lt hβ_pos)
          (isZeroSliceSpatialObservable_zeroSliceCubicScalarPlaquette x)
          (zeroSliceCubicScalarPlaquette_gaugeTransform x)
          (continuous_zeroSliceCubicScalarPlaquette x) hr_pos hCm hr_mul s hms).2.2)⟩
      hpos_all hlog01 hτM
  · intro L _ M heven hM02 hM3 β hβ hlogLs x τ hτM
    have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2)
      (le_trans (le_max_left _ _) hβ)
    rcases hpoly_oct L heven hM02 hM3 hβ hlogLs x with ⟨_, hlog01, hall⟩
    have hK_pos : 0 < octahedralPlaqPolyConst N := octahedralPlaqPolyConst_pos N
    have hpos_all : ∀ {t : ℕ}, t ≤ M 0 →
        0 < sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) t := fun {t} ht =>
      lt_of_lt_of_le (by positivity) (hall ht).1
    have hgen := correlator_step_ratio_hierarchy_and_secant_s3 (N := N) (heven 0) hM02
      (le_of_lt hβ_pos)
      (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x)
      (zeroSliceOctahedralScalarPlaquette_gaugeTransform x)
      (continuous_zeroSliceOctahedralScalarPlaquette x)
    exact ratio_from_log_inv_and_allTime_pos_s3 hc_oct_pos hK_pos hβ_pos
      ⟨hgen.2.2.2.1, fun {m s} hm hCm1 hms => by
        have hCm : 0 < sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) m :=
          (hgen.2.2.2.1 le_rfl hm hCm1).2.2.2.2.1
        have hr_pos :
            0 < sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) (m + 1) /
              sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) m :=
          div_pos hCm1 hCm
        have hr_mul := le_of_eq (div_mul_cancel₀
          (sliceConnectedCorrelator N L β (zeroSliceOctahedralScalarPlaquette x) (m + 1))
          (ne_of_gt hCm))
        exact (le_div_iff₀ hCm).mpr ((sliceConnectedCorrelator_ge_pow_posTime_unit_ratio
          (heven 0) hM02 (le_of_lt hβ_pos)
          (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette x)
          (zeroSliceOctahedralScalarPlaquette_gaugeTransform x)
          (continuous_zeroSliceOctahedralScalarPlaquette x) hr_pos hCm hr_mul s hms).2.2)⟩
      hpos_all hlog01 hτM

private theorem timeShiftSite_unshiftSite_s3 {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (x : Site4D L) (σ : Fin 4) :
    timeShiftSite τ (unshiftSite x σ) = unshiftSite (timeShiftSite τ x) σ := by
  ext ν
  by_cases hν0 : ν = 0
  · subst hν0
    by_cases hσ0 : σ = 0
    · subst hσ0
      simp only [timeShiftSite, unshiftSite, Function.update_self]
      ring
    · simp [timeShiftSite, unshiftSite, Function.update_of_ne (Ne.symm hσ0)]
  · by_cases hνσ : ν = σ
    · subst hνσ
      simp [timeShiftSite, unshiftSite, Function.update_of_ne hν0]
    · simp [timeShiftSite, unshiftSite, Function.update_of_ne hν0, Function.update_of_ne hνσ]

private theorem rgCoarseGaugeConfig_timeShiftConfig_s3 {N : ℕ} {L : Fin 4 → ℕ}
    (τ : ZMod (L 0)) (U : GaugeConfig N L) :
    rgCoarseGaugeConfig (timeShiftConfig τ U) = timeShiftConfig τ (rgCoarseGaugeConfig U) := by
  funext e
  rw [timeShiftConfig_apply]
  unfold rgCoarseGaugeConfig
  have hpaths :
      stapled7LinkPaths e (timeShiftConfig τ U) =
        stapled7LinkPaths (timeShiftSite τ e.1, e.2) U := by
    funext a
    cases a with
    | none =>
        dsimp only [stapled7LinkPaths]
        rw [timeShiftConfig_apply]
    | some q =>
        rcases q with ⟨⟨σ, _⟩, b⟩
        cases b
        · dsimp only [stapled7LinkPaths]
          simp only [timeShiftConfig_apply, timeShiftSite_unshiftSite_s3, timeShiftSite_shiftSite]
        · dsimp only [stapled7LinkPaths]
          simp only [timeShiftConfig_apply, timeShiftSite_shiftSite]
  rw [hpaths, timeShiftConfig_apply]

private theorem timeShiftSite_two_mul_embedEvenSite_s3 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (τ : ℕ) :
    timeShiftSite ((2 * τ : ℕ) : ZMod (2 * M 0)) (embedEvenSite y) =
      embedEvenSite (timeShiftSite (τ : ZMod (M 0)) y) :=
  update_embedEvenSite_add_two_mul_s1 y 0 τ

private theorem pureDecimatedGaugeConfig_timeShiftConfig_s3 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (τ : ℕ) (U : GaugeConfig N (fun α => 2 * M α)) :
    pureDecimatedGaugeConfig (timeShiftConfig ((2 * τ : ℕ) : ZMod (2 * M 0)) U) =
      timeShiftConfig (τ : ZMod (M 0)) (pureDecimatedGaugeConfig U) := by
  funext ⟨y, μ⟩
  rw [timeShiftConfig_apply]
  unfold pureDecimatedGaugeConfig
  dsimp only
  simp only [timeShiftConfig_apply, timeShiftSite_shiftSite,
    timeShiftSite_two_mul_embedEvenSite_s3]

private theorem rgDecimatedGaugeConfig_timeShiftConfig_s3 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)] (τ : ℕ) (U : GaugeConfig N (fun α => 2 * M α)) :
    rgDecimatedGaugeConfig (timeShiftConfig ((2 * τ : ℕ) : ZMod (2 * M 0)) U) =
      timeShiftConfig (τ : ZMod (M 0)) (rgDecimatedGaugeConfig U) := by
  funext ⟨y, μ⟩
  rw [timeShiftConfig_apply]
  unfold rgDecimatedGaugeConfig
  dsimp only
  rw [rgCoarseGaugeConfig_timeShiftConfig_s3]
  simp only [timeShiftConfig_apply, timeShiftSite_shiftSite,
    timeShiftSite_two_mul_embedEvenSite_s3]

private theorem pureDecimatedGaugeConfig_gaugeTransform_s3 {N : ℕ} {M : Fin 4 → ℕ}
    [∀ α, NeZero (M α)]
    (γ : Site4D (fun α => 2 * M α) → SUN N)
    (U : GaugeConfig N (fun α => 2 * M α)) :
    pureDecimatedGaugeConfig (gaugeTransform γ U) =
      gaugeTransform (fun y => γ (embedEvenSite y)) (pureDecimatedGaugeConfig U) := by
  funext ⟨y, μ⟩
  have hsh2 : shiftSite (shiftSite (embedEvenSite y) μ) μ = embedEvenSite (shiftSite y μ) := by
    have hu := update_embedEvenSite_add_two_mul_s1 y μ 1
    have h2 : ((2 * 1 : ℕ) : ZMod (2 * M μ)) = 1 + 1 := by norm_num
    rw [h2, Nat.cast_one] at hu
    calc shiftSite (shiftSite (embedEvenSite y) μ) μ
        = Function.update (embedEvenSite y) μ (embedEvenSite y μ + (1 + 1)) := by
            unfold shiftSite
            rw [Function.update_self, Function.update_idem, add_assoc]
      _ = embedEvenSite (shiftSite y μ) := hu
  unfold pureDecimatedGaugeConfig gaugeTransform
  dsimp only
  rw [hsh2]
  group

private theorem isZeroSlice_pureDecimated_s3 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {O : GaugeConfig N M → ℝ} (hO : IsZeroSliceSpatialObservable O) :
    IsZeroSliceSpatialObservable (fun U => O (pureDecimatedGaugeConfig U)) := by
  intro U₁ U₂ heq
  refine hO _ _ fun ⟨y, μ⟩ hμ hy0 => ?_
  dsimp only at hμ hy0
  have hev0 : embedEvenSite y 0 = 0 := by
    unfold embedEvenSite
    rw [hy0, ZMod.val_zero, mul_zero, Nat.cast_zero]
  have hsh0 : shiftSite (embedEvenSite y) μ 0 = 0 := by
    unfold shiftSite
    rw [Function.update_of_ne hμ.symm, hev0]
  unfold pureDecimatedGaugeConfig
  dsimp only
  rw [heq (embedEvenSite y, μ) hμ hev0, heq (shiftSite (embedEvenSite y) μ, μ) hμ hsh0]

private theorem dyadic_timeShift_reindex_s3 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : L₁ = L₂) (m : ℕ) (U : GaugeConfig N L₂) :
    (fun e : Link4D L₁ =>
      (timeShiftConfig ((m : ℕ) : ZMod (L₂ 0)) U)
        (fun α => (((e.1 α).val : ℕ) : ZMod (L₂ α)), e.2)) =
    timeShiftConfig ((m : ℕ) : ZMod (L₁ 0))
      (fun e : Link4D L₁ => U (fun α => (((e.1 α).val : ℕ) : ZMod (L₂ α)), e.2)) := by
  subst hL
  funext ⟨x, μ⟩
  rw [timeShiftConfig_apply, timeShiftConfig_apply]
  have hid : ∀ z : Site4D L₁, (fun α => (((z α).val : ℕ) : ZMod (L₁ α))) = z := fun z =>
    funext fun α => ZMod.natCast_zmod_val (z α)
  rw [hid, hid]

private theorem embedDyadicSite_succ_eq_s3 (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) :
    (fun α => (((embedEvenSite (embedDyadicSite k y) α).val : ℕ) :
      ZMod (dyadicLattice (k + 1) M α))) =
    embedDyadicSite (k + 1) y := by
  funext α
  have hEq : dyadicLattice (k + 1) M α = 2 * dyadicLattice k M α := by
    unfold dyadicLattice; rw [pow_succ']; ring
  have hk_val : (embedDyadicSite k y α).val = 2 ^ k * (y α).val := by
    unfold embedDyadicSite dyadicLattice
    have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
    exact ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (y α).val_lt hpos)
  have hev_val : (embedEvenSite (embedDyadicSite k y) α).val = 2 ^ (k + 1) * (y α).val := by
    rw [embedEvenSite_val_s1, hk_val, pow_succ']; ring
  rw [hev_val]
  rfl

private theorem pureDyadic_and_rgDyadic_equivariance_s3 {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      Continuous (pureDyadicGaugeConfig (N := N) (M := M) k) ∧
      (∀ (γ : Site4D (dyadicLattice k M) → SUN N)
         (U : GaugeConfig N (dyadicLattice k M)),
        pureDyadicGaugeConfig k (gaugeTransform γ U) =
          gaugeTransform (fun y => γ (embedDyadicSite k y)) (pureDyadicGaugeConfig k U)) ∧
      (∀ (τ : ℕ) (U : GaugeConfig N (dyadicLattice k M)),
        pureDyadicGaugeConfig k
            (timeShiftConfig ((2 ^ k * τ : ℕ) : ZMod (dyadicLattice k M 0)) U) =
          timeShiftConfig (τ : ZMod (M 0)) (pureDyadicGaugeConfig k U) ∧
        rgDyadicGaugeConfig k
            (timeShiftConfig ((2 ^ k * τ : ℕ) : ZMod (dyadicLattice k M 0)) U) =
          timeShiftConfig (τ : ZMod (M 0)) (rgDyadicGaugeConfig k U)) ∧
      (∀ {O : GaugeConfig N M → ℝ},
        IsZeroSliceSpatialObservable O →
          IsZeroSliceSpatialObservable (fun U => O (pureDyadicGaugeConfig k U)))
  | 0, M, _ => by
      have h0 : M = dyadicLattice 0 M := by funext α; unfold dyadicLattice; simp
      have hcont0 : Continuous (pureDyadicGaugeConfig (N := N) (M := M) 0) :=
        continuous_pi fun e =>
          continuous_apply (fun α => (((e.1 α).val : ℕ) : ZMod (dyadicLattice 0 M α)), e.2)
      refine ⟨hcont0, fun γ U => ?_, fun τ U => ?_, fun {O} hO => ?_⟩
      · funext ⟨y, μ⟩
        unfold pureDyadicGaugeConfig gaugeTransform embedDyadicSite
        dsimp only
        have hsh :
            shiftSite (fun α => (((y α).val : ℕ) : ZMod (dyadicLattice 0 M α))) μ =
              (fun α => ((((shiftSite y μ α).val : ℕ)) : ZMod (dyadicLattice 0 M α))) := by
          funext α
          by_cases hα : α = μ
          · subst hα
            unfold shiftSite
            simp only [Function.update_self]
            have hEq : dyadicLattice 0 M α = M α := by unfold dyadicLattice; simp
            have h1 : y α + 1 = (((y α).val + 1 : ℕ) : ZMod (M α)) := by
              rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
            rw [h1, ZMod.val_natCast]
            have hdiv : (y α).val + 1 =
                dyadicLattice 0 M α * (((y α).val + 1) / M α) + (((y α).val + 1) % M α) := by
              rw [hEq]; exact (Nat.div_add_mod _ _).symm
            conv_lhs =>
              rw [show (((y α).val : ℕ) : ZMod (dyadicLattice 0 M α)) + 1 =
                (((y α).val + 1 : ℕ) : ZMod (dyadicLattice 0 M α)) by push_cast; rfl]
            conv_lhs => rw [hdiv]
            rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
          · unfold shiftSite
            simp [Function.update_of_ne hα]
        have hmul : ∀ z : Site4D M,
            (fun α => ((2 ^ 0 * (z α).val : ℕ) : ZMod (dyadicLattice 0 M α))) =
            (fun α => (((z α).val : ℕ) : ZMod (dyadicLattice 0 M α))) := by
          intro z; funext α; simp
        rw [hmul, hmul, hsh]
      · have h1 : 2 ^ 0 * τ = τ := by simp
        rw [h1]
        have hre := dyadic_timeShift_reindex_s3 h0 τ U
        exact ⟨hre, hre⟩
      · intro U₁ U₂ heq
        refine hO _ _ fun ⟨y, μ⟩ hμ hy0 => ?_
        dsimp only at hμ hy0
        unfold pureDyadicGaugeConfig
        refine heq (fun α => (((y α).val : ℕ) : ZMod (dyadicLattice 0 M α)), μ) hμ ?_
        dsimp only
        rw [hy0, ZMod.val_zero, Nat.cast_zero]
  | k + 1, M, _ => by
      rcases pureDyadic_and_rgDyadic_equivariance_s3 k (M := M) with
        ⟨hcont_k, hg_k, ht_k, hzero_k⟩
      have hsucc : (fun α => 2 * dyadicLattice k M α) = dyadicLattice (k + 1) M := by
        funext α; unfold dyadicLattice; rw [pow_succ']; ring
      let reindSite : Site4D (fun α => 2 * dyadicLattice k M α) →
          Site4D (dyadicLattice (k + 1) M) :=
        fun x α => (((x α).val : ℕ) : ZMod (dyadicLattice (k + 1) M α))
      have hreind_cont :
          Continuous (fun U : GaugeConfig N (dyadicLattice (k + 1) M) =>
            (fun e : Link4D (fun α => 2 * dyadicLattice k M α) => U (reindSite e.1, e.2))) :=
        continuous_pi fun e => continuous_apply (reindSite e.1, e.2)
      have hdec_cont :
          Continuous (pureDecimatedGaugeConfig (N := N) (M := dyadicLattice k M)) :=
        continuous_pi fun e =>
          (continuous_apply (embedEvenSite e.1, e.2)).mul
            (continuous_apply (shiftSite (embedEvenSite e.1) e.2, e.2))
      have hcont_succ : Continuous (pureDyadicGaugeConfig (N := N) (M := M) (k + 1)) := by
        have hdef : pureDyadicGaugeConfig (N := N) (M := M) (k + 1) =
            fun U => pureDyadicGaugeConfig k
              (pureDecimatedGaugeConfig (fun e => U (reindSite e.1, e.2))) := funext fun _ => rfl
        rw [hdef]
        exact hcont_k.comp (hdec_cont.comp hreind_cont)
      refine ⟨hcont_succ, fun γ U => ?_, fun τ U => ?_, fun {O} hO => ?_⟩
      · have hreind_shift : ∀ (x : Site4D (fun α => 2 * dyadicLattice k M α)) (μ : Fin 4),
            reindSite (shiftSite x μ) = shiftSite (reindSite x) μ := by
          intro x μ; funext α
          by_cases hα : α = μ
          · subst hα
            dsimp only [reindSite]; unfold shiftSite; simp only [Function.update_self]
            have h1 : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (2 * dyadicLattice k M α)) := by
              rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
            rw [h1, ZMod.val_natCast]
            have hEq : dyadicLattice (k + 1) M α = 2 * dyadicLattice k M α :=
              (congrFun hsucc α).symm
            have hdiv : (x α).val + 1 =
                (dyadicLattice (k + 1) M α) * (((x α).val + 1) / (2 * dyadicLattice k M α)) +
                  (((x α).val + 1) % (2 * dyadicLattice k M α)) := by
              rw [hEq]; exact (Nat.div_add_mod _ _).symm
            have hcast :
                ((((x α).val + 1) % (2 * dyadicLattice k M α) : ℕ) :
                  ZMod (dyadicLattice (k + 1) M α)) =
                (((x α).val + 1 : ℕ) : ZMod (dyadicLattice (k + 1) M α)) := by
              conv_rhs => rw [hdiv]
              rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
            rw [hcast, Nat.cast_add, Nat.cast_one]
          · dsimp only [reindSite]; unfold shiftSite; simp [Function.update_of_ne hα]
        have hreind_g :
            (fun e : Link4D (fun α => 2 * dyadicLattice k M α) =>
              (gaugeTransform γ U) (reindSite e.1, e.2)) =
            gaugeTransform (fun x => γ (reindSite x))
              (fun e => U (reindSite e.1, e.2)) := by
          funext ⟨x, μ⟩; unfold gaugeTransform; dsimp only; rw [hreind_shift]
        change pureDyadicGaugeConfig k (pureDecimatedGaugeConfig
            (fun e => (gaugeTransform γ U) (reindSite e.1, e.2))) = _
        rw [hreind_g, pureDecimatedGaugeConfig_gaugeTransform_s3, hg_k]
        congr 1
        funext y
        dsimp only [reindSite]
        rw [embedDyadicSite_succ_eq_s3 k y]
      · have h2pow : 2 ^ (k + 1) * τ = 2 * (2 ^ k * τ) := by rw [pow_succ']; ring
        have hre := dyadic_timeShift_reindex_s3 hsucc (2 ^ (k + 1) * τ) U
        let Uf : GaugeConfig N (fun α => 2 * dyadicLattice k M α) :=
          fun e => U (reindSite e.1, e.2)
        constructor
        · change pureDyadicGaugeConfig k (pureDecimatedGaugeConfig
              (fun e => (timeShiftConfig ((2 ^ (k + 1) * τ : ℕ) :
                ZMod (dyadicLattice (k + 1) M 0)) U) (reindSite e.1, e.2))) = _
          rw [hre, h2pow, pureDecimatedGaugeConfig_timeShiftConfig_s3 (2 ^ k * τ) Uf,
            (ht_k τ (pureDecimatedGaugeConfig Uf)).1]
          rfl
        · change rgDyadicGaugeConfig k (rgDecimatedGaugeConfig
              (fun e => (timeShiftConfig ((2 ^ (k + 1) * τ : ℕ) :
                ZMod (dyadicLattice (k + 1) M 0)) U) (reindSite e.1, e.2))) = _
          rw [hre, h2pow, rgDecimatedGaugeConfig_timeShiftConfig_s3 (2 ^ k * τ) Uf,
            (ht_k τ (rgDecimatedGaugeConfig Uf)).2]
          rfl
      · have hO_k : IsZeroSliceSpatialObservable
            (fun V : GaugeConfig N (dyadicLattice k M) => O (pureDyadicGaugeConfig k V)) :=
          hzero_k hO
        have hO_dec : IsZeroSliceSpatialObservable
            (fun W : GaugeConfig N (fun α => 2 * dyadicLattice k M α) =>
              O (pureDyadicGaugeConfig k (pureDecimatedGaugeConfig W))) :=
          isZeroSlice_pureDecimated_s3 hO_k
        intro U₁ U₂ heq
        change O (pureDyadicGaugeConfig k (pureDecimatedGaugeConfig
            (fun e => U₁ (reindSite e.1, e.2)))) =
          O (pureDyadicGaugeConfig k (pureDecimatedGaugeConfig
            (fun e => U₂ (reindSite e.1, e.2))))
        refine hO_dec _ _ fun ⟨x, μ⟩ hμ hx0 => ?_
        dsimp only at hμ hx0
        refine heq (reindSite x, μ) hμ ?_
        dsimp only [reindSite]
        rw [hx0, ZMod.val_zero, Nat.cast_zero]

private theorem correlator_diff_le_eight_mul_l1_s3 {N : ℕ}
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (β : ℝ)
    {A B : GaugeConfig N L → ℝ}
    (hA_meas : Measurable A) (hB_meas : Measurable B)
    (hA_bdd : ∀ U, |A U| ≤ 1) (hB_bdd : ∀ U, |B U| ≤ 1)
    (t : ℕ) :
    |sliceConnectedCorrelator N L β A t - sliceConnectedCorrelator N L β B t| ≤
      8 * wilsonExpectation N L β (fun U => |A U - B U|) := by
  have hZ_pos : 0 < partitionFunction N L β := partitionFunction_pos N L β
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := L) β) :=
    continuous_boltzmannWeight β
  have hbw_int : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
    hbw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_of_bdd : ∀ {f : GaugeConfig N L → ℝ} (C : ℝ),
      Measurable f → (∀ U, |f U| ≤ C) →
      Integrable (fun U => f U * boltzmannWeight β U) (configHaar N L) := by
    intro f C hfm hfb
    refine (hbw_int.const_mul C).mono' (hfm.mul hbw_cont.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ?_)
    have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbw_nn]
    exact mul_le_mul_of_nonneg_right (hfb U) hbw_nn
  have hexp_abs_le : ∀ (f : GaugeConfig N L → ℝ),
      |wilsonExpectation N L β f| ≤ wilsonExpectation N L β (fun U => |f U|) := by
    intro f
    unfold wilsonExpectation
    rw [abs_div, abs_of_pos hZ_pos]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    calc |∫ U, f U * boltzmannWeight β U ∂(configHaar N L)|
        ≤ ∫ U, |f U * boltzmannWeight β U| ∂(configHaar N L) :=
          by simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun U => f U * boltzmannWeight β U)
      _ = ∫ U, |f U| * boltzmannWeight β U ∂(configHaar N L) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          dsimp only
          rw [abs_mul, abs_of_pos (boltzmannWeight_pos β U)]
  let μA := wilsonExpectation N L β A
  let μB := wilsonExpectation N L β B
  have hμ_bdd : ∀ {f : GaugeConfig N L → ℝ}, Measurable f → (∀ U, |f U| ≤ 1) →
      |wilsonExpectation N L β f| ≤ 1 := by
    intro f hfm hfb
    have h1 := hexp_abs_le f
    have h2 : wilsonExpectation N L β (fun U => |f U|) ≤ wilsonExpectation N L β (fun _ => 1) := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono (hint_of_bdd 1 hfm.norm (fun U => by rw [abs_abs]; exact hfb U))
        (hint_of_bdd 1 measurable_const (fun _ => by norm_num))
        fun U => mul_le_mul_of_nonneg_right (hfb U) (le_of_lt (boltzmannWeight_pos β U))
    rw [wilsonExpectation_const] at h2
    exact le_trans h1 h2
  have hμA_le1 : |μA| ≤ 1 := hμ_bdd hA_meas hA_bdd
  have hμB_le1 : |μB| ≤ 1 := hμ_bdd hB_meas hB_bdd
  have hμ_diff : |μA - μB| ≤ wilsonExpectation N L β (fun U => |A U - B U|) := by
    have hsub_eq : μA - μB = wilsonExpectation N L β (fun U => A U - B U) := by
      dsimp only [μA, μB]
      unfold wilsonExpectation
      rw [← sub_div]
      congr 1
      have hfn : (fun U => (A U - B U) * boltzmannWeight β U) =
          fun U => A U * boltzmannWeight β U - B U * boltzmannWeight β U := by
        funext U; ring
      rw [hfn, integral_sub (hint_of_bdd 1 hA_meas hA_bdd)
        (hint_of_bdd 1 hB_meas hB_bdd)]
    rw [hsub_eq]
    exact hexp_abs_le (fun U => A U - B U)
  let τz : ZMod (L 0) := (t : ZMod (L 0))
  let cA : GaugeConfig N L → ℝ := fun U => (A U - μA) * (A (timeShiftConfig τz U) - μA)
  let cB : GaugeConfig N L → ℝ := fun U => (B U - μB) * (B (timeShiftConfig τz U) - μB)
  have hcA_m : Measurable cA :=
    (hA_meas.sub measurable_const).mul
      ((hA_meas.comp (timeShiftConfig τz).measurable).sub measurable_const)
  have hcB_m : Measurable cB :=
    (hB_meas.sub measurable_const).mul
      ((hB_meas.comp (timeShiftConfig τz).measurable).sub measurable_const)
  have hc_bdd : ∀ {f : GaugeConfig N L → ℝ}, (∀ U, |f U| ≤ 1) → |wilsonExpectation N L β f| ≤ 1 →
      ∀ U, |(f U - wilsonExpectation N L β f) *
        (f (timeShiftConfig τz U) - wilsonExpectation N L β f)| ≤ 4 := by
    intro f hfb hμb U
    rw [abs_mul]
    have h1 : |f U - wilsonExpectation N L β f| ≤ 2 :=
      le_trans (abs_sub _ _) (by linarith [hfb U, hμb])
    have h2 : |f (timeShiftConfig τz U) - wilsonExpectation N L β f| ≤ 2 :=
      le_trans (abs_sub _ _) (by linarith [hfb (timeShiftConfig τz U), hμb])
    nlinarith [abs_nonneg (f U - wilsonExpectation N L β f),
      abs_nonneg (f (timeShiftConfig τz U) - wilsonExpectation N L β f)]
  have hcorr_diff_eq :
      sliceConnectedCorrelator N L β A t - sliceConnectedCorrelator N L β B t =
        wilsonExpectation N L β (fun U => cA U - cB U) := by
    change wilsonExpectation N L β cA - wilsonExpectation N L β cB =
      wilsonExpectation N L β (fun U => cA U - cB U)
    unfold wilsonExpectation
    rw [← sub_div]; congr 1
    have hfn : (fun U => (cA U - cB U) * boltzmannWeight β U) =
        fun U => cA U * boltzmannWeight β U - cB U * boltzmannWeight β U := by
      funext U; ring
    rw [hfn, integral_sub (hint_of_bdd 4 hcA_m (hc_bdd hA_bdd hμA_le1))
      (hint_of_bdd 4 hcB_m (hc_bdd hB_bdd hμB_le1))]
  have hpt_c : ∀ U : GaugeConfig N L,
      |cA U - cB U| ≤
        2 * |A U - B U| + 2 * |A (timeShiftConfig τz U) - B (timeShiftConfig τz U)| +
          4 * |μA - μB| := by
    intro U
    have hid : cA U - cB U =
        ((A U - B U) - (μA - μB)) * (A (timeShiftConfig τz U) - μA) +
          (B U - μB) * ((A (timeShiftConfig τz U) - B (timeShiftConfig τz U)) - (μA - μB)) := by
      dsimp only [cA, cB]; ring
    have hYA : |A (timeShiftConfig τz U) - μA| ≤ 2 :=
      le_trans (abs_sub _ _) (by linarith [hA_bdd (timeShiftConfig τz U), hμA_le1])
    have hXB : |B U - μB| ≤ 2 :=
      le_trans (abs_sub _ _) (by linarith [hB_bdd U, hμB_le1])
    have hXdiff : |(A U - B U) - (μA - μB)| ≤ |A U - B U| + |μA - μB| := abs_sub _ _
    have hYdiff : |(A (timeShiftConfig τz U) - B (timeShiftConfig τz U)) - (μA - μB)| ≤
        |A (timeShiftConfig τz U) - B (timeShiftConfig τz U)| + |μA - μB| := abs_sub _ _
    rw [hid]
    calc |((A U - B U) - (μA - μB)) * (A (timeShiftConfig τz U) - μA) +
            (B U - μB) * ((A (timeShiftConfig τz U) - B (timeShiftConfig τz U)) - (μA - μB))|
        ≤ |((A U - B U) - (μA - μB)) * (A (timeShiftConfig τz U) - μA)| +
            |(B U - μB) * ((A (timeShiftConfig τz U) - B (timeShiftConfig τz U)) - (μA - μB))| :=
          abs_add_le _ _
      _ = |(A U - B U) - (μA - μB)| * |A (timeShiftConfig τz U) - μA| +
            |B U - μB| * |(A (timeShiftConfig τz U) - B (timeShiftConfig τz U)) - (μA - μB)| := by
          rw [abs_mul, abs_mul]
      _ ≤ (|A U - B U| + |μA - μB|) * 2 +
            2 * (|A (timeShiftConfig τz U) - B (timeShiftConfig τz U)| + |μA - μB|) := by
          refine add_le_add
            (mul_le_mul hXdiff hYA (abs_nonneg _) (by positivity))
            (mul_le_mul hXB hYdiff (abs_nonneg _) (by positivity))
      _ = 2 * |A U - B U| + 2 * |A (timeShiftConfig τz U) - B (timeShiftConfig τz U)| +
            4 * |μA - μB| := by ring
  let d0 : GaugeConfig N L → ℝ := fun U => |A U - B U|
  let dt : GaugeConfig N L → ℝ := fun U => |A (timeShiftConfig τz U) - B (timeShiftConfig τz U)|
  have hd0_m : Measurable d0 := (hA_meas.sub hB_meas).norm
  have hdt_m : Measurable dt := hd0_m.comp (timeShiftConfig τz).measurable
  have hd0_int := hint_of_bdd 2 hd0_m
    (fun U => by
      change |(|A U - B U|)| ≤ 2
      rw [abs_abs]
      exact le_trans (abs_sub _ _) (by linarith [hA_bdd U, hB_bdd U]))
  have hdt_int := hint_of_bdd 2 hdt_m
    (fun U => by
      change |(|A (timeShiftConfig τz U) - B (timeShiftConfig τz U)|)| ≤ 2
      rw [abs_abs]
      exact le_trans (abs_sub _ _)
        (by linarith [hA_bdd (timeShiftConfig τz U), hB_bdd (timeShiftConfig τz U)]))
  let upperC : GaugeConfig N L → ℝ := fun U => 2 * d0 U + 2 * dt U + 4 * |μA - μB|
  have hup_eq : (fun U => upperC U * boltzmannWeight β U) =
      fun U => (2 * (d0 U * boltzmannWeight β U) + 2 * (dt U * boltzmannWeight β U)) +
        (4 * |μA - μB|) * boltzmannWeight β U := by
    funext U; dsimp only [upperC]; ring
  have h12_int : Integrable (fun U =>
      2 * (d0 U * boltzmannWeight β U) + 2 * (dt U * boltzmannWeight β U)) (configHaar N L) :=
    (hd0_int.const_mul 2).add (hdt_int.const_mul 2)
  have h3_int := hbw_int.const_mul (4 * |μA - μB|)
  have hup_int : Integrable (fun U => upperC U * boltzmannWeight β U) (configHaar N L) := by
    rw [hup_eq]; exact h12_int.add h3_int
  have hc_sub_int := hint_of_bdd 8 (hcA_m.sub hcB_m).norm
    (fun U => by
      change |(|cA U - cB U|)| ≤ 8
      rw [abs_abs]
      exact le_trans (abs_sub _ _)
        (by linarith [hc_bdd hA_bdd hμA_le1 U, hc_bdd hB_bdd hμB_le1 U]))
  have hexp_up :
      wilsonExpectation N L β (fun U => |cA U - cB U|) ≤ wilsonExpectation N L β upperC := by
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    exact integral_mono hc_sub_int hup_int fun U =>
      mul_le_mul_of_nonneg_right (hpt_c U) (le_of_lt (boltzmannWeight_pos β U))
  have hup_eval :
      wilsonExpectation N L β upperC =
        4 * wilsonExpectation N L β d0 + 4 * |μA - μB| := by
    have hsplit : wilsonExpectation N L β upperC =
        2 * wilsonExpectation N L β d0 + 2 * wilsonExpectation N L β dt +
          wilsonExpectation N L β (fun _ => 4 * |μA - μB|) := by
      unfold wilsonExpectation
      rw [hup_eq, integral_add h12_int h3_int,
        integral_add (hd0_int.const_mul 2) (hdt_int.const_mul 2),
        integral_const_mul, integral_const_mul,
        add_div, add_div, mul_div_assoc, mul_div_assoc]
    have hdt_eq : wilsonExpectation N L β dt = wilsonExpectation N L β d0 :=
      wilsonExpectation_timeShiftConfig β τz d0
    rw [hsplit, hdt_eq, wilsonExpectation_const]
    ring
  rw [hcorr_diff_eq]
  have h1 := hexp_abs_le (fun U => cA U - cB U)
  linarith [h1, hexp_up, hup_eval, hμ_diff]

private theorem sun_trace_re_div_le_one_and_diff_le_s3 {N : ℕ} (hN1 : 1 ≤ N) :
    (∀ W : SUN N, |W.1.trace.re / (N : ℝ)| ≤ 1) ∧
    (∀ A B : SUN N,
      |A.1.trace.re / (N : ℝ) - B.1.trace.re / (N : ℝ)| ≤
        Real.sqrt (frobNormSq (A.1 - B.1)) / Real.sqrt (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  constructor
  · intro W
    have hWu : W.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
    have htr_norm : |W.1.trace.re| ≤ (N : ℝ) := by
      refine le_trans (Complex.abs_re_le_norm W.1.trace) ?_
      unfold Matrix.trace Matrix.diag
      calc ‖∑ i : Fin N, W.1 i i‖
          ≤ ∑ i : Fin N, ‖W.1 i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hrow := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hWu) i) i
            simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq,
              RCLike.star_def] at hrow
            have hre := congrArg Complex.re hrow
            simp only [Complex.re_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.ofReal_re, Complex.one_re] at hre
            have hle1 : ‖W.1 i i‖ ^ 2 ≤ 1 := by
              rw [← hre]
              exact Finset.single_le_sum (f := fun j : Fin N => ‖W.1 i j‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
            nlinarith [norm_nonneg (W.1 i i)]
        _ = (N : ℝ) := by simp
    rw [abs_div, abs_of_pos hN_pos]
    exact (div_le_one hN_pos).mpr htr_norm
  · intro A B
    rw [← sub_div, abs_div, abs_of_pos hN_pos]
    have hre : A.1.trace.re - B.1.trace.re = (A.1 - B.1).trace.re := by
      simp [Matrix.trace]
    rw [hre]
    have hcs : |(A.1 - B.1).trace.re| ≤
        Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq (A.1 - B.1)) := by
      have h1 : |(A.1 - B.1).trace.re| ≤ ∑ i : Fin N, ‖(A.1 - B.1) i i‖ := by
        refine le_trans (Complex.abs_re_le_norm _) ?_
        unfold Matrix.trace Matrix.diag
        exact norm_sum_le _ _
      have hsq_le : (∑ i : Fin N, ‖(A.1 - B.1) i i‖) ^ 2 ≤
          (N : ℝ) * frobNormSq (A.1 - B.1) := by
        have hdiag_le : (∑ i : Fin N, ‖(A.1 - B.1) i i‖ ^ 2) ≤ frobNormSq (A.1 - B.1) := by
          unfold frobNormSq
          refine Finset.sum_le_sum fun i _ => ?_
          exact Finset.single_le_sum (f := fun j : Fin N => ‖(A.1 - B.1) i j‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        have hcs_fin : (∑ i : Fin N, (1 : ℝ) * ‖(A.1 - B.1) i i‖) ^ 2 ≤
            (∑ _i : Fin N, (1 : ℝ) ^ 2) * (∑ i : Fin N, ‖(A.1 - B.1) i i‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
            (fun i => ‖(A.1 - B.1) i i‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hcs_fin
        exact le_trans hcs_fin (mul_le_mul_of_nonneg_left hdiag_le (by positivity))
      have hrt := Real.sqrt_le_sqrt hsq_le
      rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _),
        Real.sqrt_mul (by positivity)] at hrt
      exact le_trans h1 hrt
    have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    calc |(A.1 - B.1).trace.re| / (N : ℝ)
        ≤ (Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq (A.1 - B.1))) / (N : ℝ) :=
          div_le_div_of_nonneg_right hcs (le_of_lt hN_pos)
      _ = Real.sqrt (frobNormSq (A.1 - B.1)) / Real.sqrt (N : ℝ) := by
          field_simp [ne_of_gt hN_pos, ne_of_gt hsqrtN_pos]
          rw [Real.sq_sqrt (le_of_lt hN_pos)]
          ring

private theorem singleCoarsePlaquette_rg_vs_pure_l1_le_s3
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {β : ℝ}
    (hN : 2 ≤ N) (hM2 : ∀ α : Fin 4, 2 ≤ M α) (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ))
    (p : Plaquette4D M) :
    wilsonExpectation N (fun α => 2 * M α) β
      (fun U =>
        |(plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1.trace.re / (N : ℝ) -
          (plaquetteHolonomy (pureDecimatedGaugeConfig U) p).1.trace.re / (N : ℝ)|) ≤
      440 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) := by
  have heven : ∀ α : Fin 4, (fun γ => 2 * M γ) α = 2 * M α := fun _ => rfl
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hZ_pos : 0 < partitionFunction N (fun α => 2 * M α) β :=
    partitionFunction_pos N (fun α => 2 * M α) β
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) :=
    continuous_boltzmannWeight β
  have hbw_int : Integrable (boltzmannWeight (N := N) (L := fun α => 2 * M α) β)
      (configHaar N (fun α => 2 * M α)) :=
    hbw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hRG1 := (rgCoarseGaugeConfig_weakCoupling_perimeter_wilsonLoop_renormalization
    (N := N) (L := fun α => 2 * M α) hN heven hM2 hβ hlogLs).1
  have hrg_meas : Measurable (rgCoarseGaugeConfig (N := N) (L := fun α => 2 * M α)) :=
    ((rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability
      (N := N) (L := fun α => 2 * M α)).1 1).1
  have hsub_val : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
  have hlink_l1 : ∀ e₀ : Link4D (fun α => 2 * M α),
      Integrable (fun U : GaugeConfig N (fun α => 2 * M α) =>
        (Real.sqrt (frobNormSq ((rgCoarseGaugeConfig U e₀).1 - (U e₀).1)) /
          Real.sqrt (N : ℝ)) * boltzmannWeight β U)
        (configHaar N (fun α => 2 * M α)) ∧
      wilsonExpectation N (fun α => 2 * M α) β
        (fun U => Real.sqrt (frobNormSq ((rgCoarseGaugeConfig U e₀).1 - (U e₀).1)) /
          Real.sqrt (N : ℝ)) ≤
        55 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) := by
    intro e₀
    have hm1 : ∀ i j : Fin N, Measurable (fun U : GaugeConfig N (fun α => 2 * M α) =>
        (rgCoarseGaugeConfig U e₀).1 i j) := fun i j =>
      (((continuous_apply j).comp ((continuous_apply i).comp hsub_val)).measurable).comp
        ((measurable_pi_apply e₀).comp hrg_meas)
    have hm2 : ∀ i j : Fin N, Measurable (fun U : GaugeConfig N (fun α => 2 * M α) =>
        (U e₀).1 i j) := fun i j =>
      (((continuous_apply j).comp ((continuous_apply i).comp hsub_val)).measurable).comp
        (measurable_pi_apply e₀)
    let f2 : GaugeConfig N (fun α => 2 * M α) → ℝ :=
      fun U => frobNormSq ((rgCoarseGaugeConfig U e₀).1 - (U e₀).1)
    have hf2_m : Measurable f2 := by
      unfold f2 frobNormSq
      refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
      have heq : (fun U : GaugeConfig N (fun α => 2 * M α) =>
          ‖((rgCoarseGaugeConfig U e₀).1 - (U e₀).1) i j‖ ^ 2) =
          fun U => ‖(rgCoarseGaugeConfig U e₀).1 i j - (U e₀).1 i j‖ ^ 2 := rfl
      rw [heq]
      exact (((hm1 i j).sub (hm2 i j)).norm).pow_const 2
    have hf2_bdd : ∀ U, f2 U ≤ 4 * (N : ℝ) := by
      intro U
      dsimp only [f2]
      rw [frobNormSq_sub_eq_mul_inv_sub_one_s2]
      have hd := plaquetteDefect_eq_frobNormSq_div hN1 (rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹)
      have htr1 := (sun_trace_re_div_le_one_and_diff_le_s3 hN1).1
        (rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹)
      have hge : -1 ≤ (rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1.trace.re / (N : ℝ) :=
        (abs_le.mp htr1).1
      have h2 : frobNormSq ((rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1 - 1) =
          2 * (N : ℝ) * (1 - (rgCoarseGaugeConfig U e₀ * (U e₀)⁻¹).1.trace.re / (N : ℝ)) := by
        rw [hd]; field_simp [ne_of_gt hN_pos]
      rw [h2]; nlinarith
    let xfn : GaugeConfig N (fun α => 2 * M α) → ℝ :=
      fun U => Real.sqrt (f2 U) / Real.sqrt (N : ℝ)
    have hxfn_m : Measurable xfn :=
      (Real.continuous_sqrt.measurable.comp hf2_m).div_const _
    have hxfn_le2 : ∀ U, xfn U ≤ 2 := fun U => by
      dsimp only [xfn]
      have hs : Real.sqrt (f2 U) ≤ 2 * Real.sqrt (N : ℝ) := by
        calc Real.sqrt (f2 U) ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt (hf2_bdd U)
          _ = 2 * Real.sqrt (N : ℝ) := by
              rw [Real.sqrt_mul (by positivity),
                show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
      exact (div_le_iff₀ (Real.sqrt_pos.mpr hN_pos)).mpr hs
    have hxfn_int : Integrable (fun U => xfn U * boltzmannWeight β U)
        (configHaar N (fun α => 2 * M α)) := by
      refine (hbw_int.const_mul 2).mono' (hxfn_m.mul hbw_cont.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
      have hx_nn : 0 ≤ xfn U := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg hx_nn hbw_nn)]
      exact mul_le_mul_of_nonneg_right (hxfn_le2 U) hbw_nn
    have hf2_int : Integrable (fun U => f2 U * boltzmannWeight β U)
        (configHaar N (fun α => 2 * M α)) := by
      refine (hbw_int.const_mul (4 * (N : ℝ))).mono'
        (hf2_m.mul hbw_cont.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => ?_)
      have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
      rw [Real.norm_of_nonneg (mul_nonneg (frobNormSq_nonneg _) hbw_nn)]
      exact mul_le_mul_of_nonneg_right (hf2_bdd U) hbw_nn
    refine ⟨hxfn_int, ?_⟩
    let c : ℝ := Real.sqrt ((3024 * (N : ℝ) * stage1CancelRate N) / β)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos
      (mul_pos (by positivity) (stage1CancelRate_pos hN)) (by linarith))
    have hc_sq : c ^ 2 = (3024 * (N : ℝ) * stage1CancelRate N) / β :=
      Real.sq_sqrt (div_nonneg
        (mul_nonneg (by positivity) (le_of_lt (stage1CancelRate_pos hN))) (by linarith))
    have hamgm : ∀ U, xfn U ≤ c / 2 + (1 / (2 * (N : ℝ) * c)) * f2 U := fun U => by
      have hxfn_sq : (xfn U) ^ 2 = f2 U / (N : ℝ) := by
        dsimp only [xfn]
        rw [div_pow, Real.sq_sqrt (frobNormSq_nonneg _), Real.sq_sqrt (le_of_lt hN_pos)]
      have h1 : 2 * c * xfn U ≤ c ^ 2 + (xfn U) ^ 2 := by nlinarith [sq_nonneg (xfn U - c)]
      calc xfn U ≤ (c ^ 2 + (xfn U) ^ 2) / (2 * c) :=
            (le_div_iff₀' (by positivity : 0 < 2 * c)).mpr h1
        _ = c / 2 + (1 / (2 * (N : ℝ) * c)) * f2 U := by
            rw [hxfn_sq]; field_simp [ne_of_gt hc_pos, ne_of_gt hN_pos]
    let rhsfn : GaugeConfig N (fun α => 2 * M α) → ℝ :=
      fun U => c / 2 + (1 / (2 * (N : ℝ) * c)) * f2 U
    have hrhs_eq : (fun U => rhsfn U * boltzmannWeight β U) =
        fun U => (c / 2) * boltzmannWeight β U +
          (1 / (2 * (N : ℝ) * c)) * (f2 U * boltzmannWeight β U) := by
      funext U; dsimp only [rhsfn]; ring
    have hrhs_int : Integrable (fun U => rhsfn U * boltzmannWeight β U)
        (configHaar N (fun α => 2 * M α)) := by
      rw [hrhs_eq]; exact (hbw_int.const_mul (c / 2)).add (hf2_int.const_mul _)
    have hexp_le : wilsonExpectation N (fun α => 2 * M α) β xfn ≤
        wilsonExpectation N (fun α => 2 * M α) β rhsfn := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono hxfn_int hrhs_int fun U =>
        mul_le_mul_of_nonneg_right (hamgm U) (le_of_lt (boltzmannWeight_pos β U))
    have hrhs_eval : wilsonExpectation N (fun α => 2 * M α) β rhsfn =
        c / 2 + (1 / (2 * (N : ℝ) * c)) * wilsonExpectation N (fun α => 2 * M α) β f2 := by
      unfold wilsonExpectation
      rw [hrhs_eq, integral_add (hbw_int.const_mul (c / 2)) (hf2_int.const_mul _),
        integral_const_mul, integral_const_mul]
      have hZ_eq : ∫ U : GaugeConfig N (fun α => 2 * M α), boltzmannWeight β U
          ∂(configHaar N (fun α => 2 * M α)) =
          partitionFunction N (fun α => 2 * M α) β := rfl
      rw [hZ_eq]; field_simp [ne_of_gt hZ_pos]
    have hf2_le : wilsonExpectation N (fun α => 2 * M α) β f2 ≤ (N : ℝ) * c ^ 2 := by
      rw [hc_sq]
      have h := (hRG1 e₀).2
      dsimp only [f2]
      calc wilsonExpectation N (fun α => 2 * M α) β
            (fun U => frobNormSq ((rgCoarseGaugeConfig U e₀).1 - (U e₀).1))
          ≤ (3024 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := h
        _ = (N : ℝ) * ((3024 * (N : ℝ) * stage1CancelRate N) / β) := by ring
    have hc_bound : wilsonExpectation N (fun α => 2 * M α) β xfn ≤ c := by
      have h1 : (1 / (2 * (N : ℝ) * c)) * wilsonExpectation N (fun α => 2 * M α) β f2 ≤ c / 2 := by
        calc (1 / (2 * (N : ℝ) * c)) * wilsonExpectation N (fun α => 2 * M α) β f2
            ≤ (1 / (2 * (N : ℝ) * c)) * ((N : ℝ) * c ^ 2) :=
              mul_le_mul_of_nonneg_left hf2_le (by positivity)
          _ = c / 2 := by field_simp [ne_of_gt hc_pos, ne_of_gt hN_pos]
      linarith [hexp_le, hrhs_eval, h1]
    have hc55 : c ≤ 55 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) := by
      dsimp only [c]
      have hrew : (3024 * (N : ℝ) * stage1CancelRate N) / β =
          3024 * (((N : ℝ) * stage1CancelRate N) / β) := by ring
      rw [hrew, Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      rw [show (55 : ℝ) = Real.sqrt (55 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact le_trans hc_bound hc55
  rcases p with ⟨⟨y, μ, ν⟩, hμν⟩
  let ep : Fin 8 → Link4D (fun α => 2 * M α)
    | ⟨0, _⟩ => (embedEvenSite y, μ)
    | ⟨1, _⟩ => (shiftSite (embedEvenSite y) μ, μ)
    | ⟨2, _⟩ => (embedEvenSite (shiftSite y μ), ν)
    | ⟨3, _⟩ => (shiftSite (embedEvenSite (shiftSite y μ)) ν, ν)
    | ⟨4, _⟩ => (embedEvenSite (shiftSite y ν), μ)
    | ⟨5, _⟩ => (shiftSite (embedEvenSite (shiftSite y ν)) μ, μ)
    | ⟨6, _⟩ => (embedEvenSite y, ν)
    | ⟨7, _⟩ => (shiftSite (embedEvenSite y) ν, ν)
  let diffFn : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U =>
    |(plaquetteHolonomy (rgDecimatedGaugeConfig U) ⟨(y, μ, ν), hμν⟩).1.trace.re / (N : ℝ) -
      (plaquetteHolonomy (pureDecimatedGaugeConfig U) ⟨(y, μ, ν), hμν⟩).1.trace.re / (N : ℝ)|
  let sum8Fn : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U =>
    ∑ r : Fin 8,
      Real.sqrt (frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1)) /
        Real.sqrt (N : ℝ)
  have hpt8 : ∀ U : GaugeConfig N (fun α => 2 * M α), diffFn U ≤ sum8Fn U := by
    intro U
    have htr := (sun_trace_re_div_le_one_and_diff_le_s3 hN1).2
      (plaquetteHolonomy (rgDecimatedGaugeConfig U) ⟨(y, μ, ν), hμν⟩)
      (plaquetteHolonomy (pureDecimatedGaugeConfig U) ⟨(y, μ, ν), hμν⟩)
    let R := rgCoarseGaugeConfig U
    let L0_r := rgDecimatedGaugeConfig U (y, μ)
    let L1_r := rgDecimatedGaugeConfig U (shiftSite y μ, ν)
    let L2_r := rgDecimatedGaugeConfig U (shiftSite y ν, μ)
    let L3_r := rgDecimatedGaugeConfig U (y, ν)
    let L0_p := pureDecimatedGaugeConfig U (y, μ)
    let L1_p := pureDecimatedGaugeConfig U (shiftSite y μ, ν)
    let L2_p := pureDecimatedGaugeConfig U (shiftSite y ν, μ)
    let L3_p := pureDecimatedGaugeConfig U (y, ν)
    have h4 :
        Real.sqrt (frobNormSq
          ((plaquetteHolonomy (rgDecimatedGaugeConfig U) ⟨(y, μ, ν), hμν⟩).1 -
            (plaquetteHolonomy (pureDecimatedGaugeConfig U) ⟨(y, μ, ν), hμν⟩).1)) ≤
        Real.sqrt (frobNormSq (L0_r.1 - L0_p.1)) +
        Real.sqrt (frobNormSq (L1_r.1 - L1_p.1)) +
        Real.sqrt (frobNormSq (L2_r.1 - L2_p.1)) +
        Real.sqrt (frobNormSq (L3_r.1 - L3_p.1)) := by
      unfold plaquetteHolonomy
      dsimp only
      have hm1 := sqrt_frobNormSq_mul_sub_mul_s2
        (L0_r * L1_r * L2_r⁻¹) (L0_p * L1_p * L2_p⁻¹) (L3_r⁻¹) (L3_p⁻¹)
      have hm2 := sqrt_frobNormSq_mul_sub_mul_s2
        (L0_r * L1_r) (L0_p * L1_p) (L2_r⁻¹) (L2_p⁻¹)
      have hm3 := sqrt_frobNormSq_mul_sub_mul_s2 L0_r L0_p L1_r L1_p
      rw [frobNormSq_inv_sub_inv_s2] at hm1 hm2
      dsimp only [L0_r, L1_r, L2_r, L3_r, L0_p, L1_p, L2_p, L3_p] at hm1 hm2 hm3 ⊢
      linarith only [hm1, hm2, hm3]
    have hc0 := sqrt_frobNormSq_mul_sub_mul_s2 (R (ep 0)) (U (ep 0)) (R (ep 1)) (U (ep 1))
    have hc1 := sqrt_frobNormSq_mul_sub_mul_s2 (R (ep 2)) (U (ep 2)) (R (ep 3)) (U (ep 3))
    have hc2 := sqrt_frobNormSq_mul_sub_mul_s2 (R (ep 4)) (U (ep 4)) (R (ep 5)) (U (ep 5))
    have hc3 := sqrt_frobNormSq_mul_sub_mul_s2 (R (ep 6)) (U (ep 6)) (R (ep 7)) (U (ep 7))
    have h8 :
        Real.sqrt (frobNormSq
          ((plaquetteHolonomy (rgDecimatedGaugeConfig U) ⟨(y, μ, ν), hμν⟩).1 -
            (plaquetteHolonomy (pureDecimatedGaugeConfig U) ⟨(y, μ, ν), hμν⟩).1)) ≤
        ∑ r : Fin 8, Real.sqrt (frobNormSq ((R (ep r)).1 - (U (ep r)).1)) := by
      rw [Fin.sum_univ_eight]
      dsimp only [L0_r, L1_r, L2_r, L3_r, L0_p, L1_p, L2_p, L3_p,
        rgDecimatedGaugeConfig, pureDecimatedGaugeConfig, ep, R] at h4 hc0 hc1 hc2 hc3 ⊢
      linarith only [h4, hc0, hc1, hc2, hc3]
    have hdiv8 :
        Real.sqrt (frobNormSq
          ((plaquetteHolonomy (rgDecimatedGaugeConfig U) ⟨(y, μ, ν), hμν⟩).1 -
            (plaquetteHolonomy (pureDecimatedGaugeConfig U) ⟨(y, μ, ν), hμν⟩).1)) /
          Real.sqrt (N : ℝ) ≤ sum8Fn U := by
      dsimp only [sum8Fn, R]
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right h8 (Real.sqrt_nonneg _)
    exact le_trans htr hdiv8
  have htr_cont : Continuous (fun V : GaugeConfig N M =>
      (plaquetteHolonomy V ⟨(y, μ, ν), hμν⟩).1.trace.re / (N : ℝ)) :=
    (Complex.continuous_re.comp
      ((continuous_plaquetteHolonomy _).subtype_val.matrix_trace)).div_const _
  have hpure_cont : Continuous (pureDecimatedGaugeConfig (N := N) (M := M)) :=
    continuous_pi fun e =>
      (continuous_apply (embedEvenSite e.1, e.2)).mul
        (continuous_apply (shiftSite (embedEvenSite e.1) e.2, e.2))
  have hdec_meas : Measurable (rgDecimatedGaugeConfig (N := N) (M := M)) :=
    (rgDecimatedGaugeConfig_symmetry_toronFlow_and_observable_rescaling (N := N) (M := M)).1.2.1
  have hdiff_m : Measurable diffFn :=
    ((htr_cont.measurable.comp hdec_meas).sub (htr_cont.comp hpure_cont).measurable).norm
  have hsum8_eq : (fun U => sum8Fn U * boltzmannWeight β U) =
      fun U => ∑ r : Fin 8,
        (Real.sqrt (frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1)) /
          Real.sqrt (N : ℝ)) * boltzmannWeight β U := by
    funext U; dsimp only [sum8Fn]; exact Finset.sum_mul _ _ _
  have hsum8_int : Integrable (fun U => sum8Fn U * boltzmannWeight β U)
      (configHaar N (fun α => 2 * M α)) := by
    rw [hsum8_eq]; exact integrable_finsetSum Finset.univ fun r _ => (hlink_l1 (ep r)).1
  have hdiff_int : Integrable (fun U => diffFn U * boltzmannWeight β U)
      (configHaar N (fun α => 2 * M α)) := by
    refine hsum8_int.mono' (hdiff_m.mul hbw_cont.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ?_)
    have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hbw_nn)]
    exact mul_le_mul_of_nonneg_right (hpt8 U) hbw_nn
  have hmono : wilsonExpectation N (fun α => 2 * M α) β diffFn ≤
      wilsonExpectation N (fun α => 2 * M α) β sum8Fn := by
    unfold wilsonExpectation
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    exact integral_mono hdiff_int hsum8_int fun U =>
      mul_le_mul_of_nonneg_right (hpt8 U) (le_of_lt (boltzmannWeight_pos β U))
  have hsum8_eval : wilsonExpectation N (fun α => 2 * M α) β sum8Fn =
      ∑ r : Fin 8, wilsonExpectation N (fun α => 2 * M α) β
        (fun U => Real.sqrt (frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1)) /
          Real.sqrt (N : ℝ)) := by
    unfold wilsonExpectation
    rw [hsum8_eq, integral_finsetSum Finset.univ fun r _ => (hlink_l1 (ep r)).1, Finset.sum_div]
  calc wilsonExpectation N (fun α => 2 * M α) β diffFn
      ≤ ∑ r : Fin 8, wilsonExpectation N (fun α => 2 * M α) β
          (fun U => Real.sqrt (frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1)) /
            Real.sqrt (N : ℝ)) := by rwa [← hsum8_eval]
    _ ≤ ∑ _r : Fin 8, (55 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β)) :=
        Finset.sum_le_sum fun r _ => (hlink_l1 (ep r)).2
    _ = 440 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private theorem indexedPlaquetteAvg_rg_vs_pure_correlator_matching_s3
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {β : ℝ}
    (hN : 2 ≤ N) (hM2 : ∀ α : Fin 4, 2 ≤ M α) (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ))
    {ι : Type*} [Fintype ι] [Nonempty ι] (P : ι → Plaquette4D M)
    {O : GaugeConfig N M → ℝ}
    (hO_eq : ∀ V : GaugeConfig N M,
      O V = (∑ i : ι, (plaquetteHolonomy V (P i)).1.trace.re) /
        ((Fintype.card ι : ℝ) * (N : ℝ))) :
    wilsonExpectation N (fun α => 2 * M α) β
        (fun U => |O (rgDecimatedGaugeConfig U) - O (pureDecimatedGaugeConfig U)|) ≤
      440 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) ∧
    ∀ τ : ℕ,
      |sliceConnectedCorrelator N (fun α => 2 * M α) β
            (fun U => O (rgDecimatedGaugeConfig U)) (2 * τ) -
          sliceConnectedCorrelator N (fun α => 2 * M α) β
            (fun U => O (pureDecimatedGaugeConfig U)) (2 * τ)| ≤
        3520 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) := by
  have hN1 : 1 ≤ N := by omega
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hZ_pos : 0 < partitionFunction N (fun α => 2 * M α) β :=
    partitionFunction_pos N (fun α => 2 * M α) β
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) :=
    continuous_boltzmannWeight β
  have hbw_int : Integrable (boltzmannWeight (N := N) (L := fun α => 2 * M α) β)
      (configHaar N (fun α => 2 * M α)) :=
    hbw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hO_cont : Continuous O := by
    have hfn : O = fun V => (∑ i : ι, (plaquetteHolonomy V (P i)).1.trace.re) /
        ((Fintype.card ι : ℝ) * (N : ℝ)) := funext hO_eq
    rw [hfn]
    refine (continuous_finsetSum _ fun i _ => ?_).div_const _
    exact Complex.continuous_re.comp ((continuous_plaquetteHolonomy _).subtype_val.matrix_trace)
  have hO_bdd : ∀ V : GaugeConfig N M, |O V| ≤ 1 := by
    intro V
    rw [hO_eq V]
    have h1 : ∀ i : ι, |(plaquetteHolonomy V (P i)).1.trace.re / (N : ℝ)| ≤ 1 := fun i =>
      (sun_trace_re_div_le_one_and_diff_le_s3 hN1).1 (plaquetteHolonomy V (P i))
    have hrew : (∑ i : ι, (plaquetteHolonomy V (P i)).1.trace.re) /
        ((Fintype.card ι : ℝ) * (N : ℝ)) =
        (∑ i : ι, (plaquetteHolonomy V (P i)).1.trace.re / (N : ℝ)) / (Fintype.card ι : ℝ) := by
      rw [← Finset.sum_div, div_div, mul_comm]
    rw [hrew, abs_div, abs_of_pos hcard_pos]
    refine (div_le_one hcard_pos).mpr ?_
    calc |∑ i : ι, (plaquetteHolonomy V (P i)).1.trace.re / (N : ℝ)|
        ≤ ∑ i : ι, |(plaquetteHolonomy V (P i)).1.trace.re / (N : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => h1 i
      _ = (Fintype.card ι : ℝ) := by simp
  have hpure_cont : Continuous (pureDecimatedGaugeConfig (N := N) (M := M)) :=
    continuous_pi fun e =>
      (continuous_apply (embedEvenSite e.1, e.2)).mul
        (continuous_apply (shiftSite (embedEvenSite e.1) e.2, e.2))
  have hdec_meas : Measurable (rgDecimatedGaugeConfig (N := N) (M := M)) :=
    (rgDecimatedGaugeConfig_symmetry_toronFlow_and_observable_rescaling (N := N) (M := M)).1.2.1
  let A : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U => O (rgDecimatedGaugeConfig U)
  let B : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U => O (pureDecimatedGaugeConfig U)
  have hA_m : Measurable A := hO_cont.measurable.comp hdec_meas
  have hB_m : Measurable B := (hO_cont.comp hpure_cont).measurable
  let di : ι → GaugeConfig N (fun α => 2 * M α) → ℝ := fun i U =>
    |(plaquetteHolonomy (rgDecimatedGaugeConfig U) (P i)).1.trace.re / (N : ℝ) -
      (plaquetteHolonomy (pureDecimatedGaugeConfig U) (P i)).1.trace.re / (N : ℝ)|
  have hdi_int : ∀ i : ι, Integrable (fun U => di i U * boltzmannWeight β U)
      (configHaar N (fun α => 2 * M α)) := by
    intro i
    have hpi_cont : Continuous (fun V : GaugeConfig N M =>
        (plaquetteHolonomy V (P i)).1.trace.re / (N : ℝ)) :=
      (Complex.continuous_re.comp
        ((continuous_plaquetteHolonomy _).subtype_val.matrix_trace)).div_const _
    have hm : Measurable (di i) :=
      ((hpi_cont.measurable.comp hdec_meas).sub (hpi_cont.comp hpure_cont).measurable).norm
    refine (hbw_int.const_mul 2).mono' (hm.mul hbw_cont.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ?_)
    have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hbw_nn)]
    have hb1 := (sun_trace_re_div_le_one_and_diff_le_s3 hN1).1
      (plaquetteHolonomy (rgDecimatedGaugeConfig U) (P i))
    have hb2 := (sun_trace_re_div_le_one_and_diff_le_s3 hN1).1
      (plaquetteHolonomy (pureDecimatedGaugeConfig U) (P i))
    exact mul_le_mul_of_nonneg_right (le_trans (abs_sub _ _) (by linarith)) hbw_nn
  have hpt_avg : ∀ U, |A U - B U| ≤ (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, di i U := by
    intro U
    dsimp only [A, B, di]
    rw [hO_eq (rgDecimatedGaugeConfig U), hO_eq (pureDecimatedGaugeConfig U)]
    have hrew :
        (∑ i : ι, (plaquetteHolonomy (rgDecimatedGaugeConfig U) (P i)).1.trace.re) /
            ((Fintype.card ι : ℝ) * (N : ℝ)) -
          (∑ i : ι, (plaquetteHolonomy (pureDecimatedGaugeConfig U) (P i)).1.trace.re) /
            ((Fintype.card ι : ℝ) * (N : ℝ)) =
        (1 / (Fintype.card ι : ℝ)) *
          ∑ i : ι, ((plaquetteHolonomy (rgDecimatedGaugeConfig U) (P i)).1.trace.re / (N : ℝ) -
            (plaquetteHolonomy (pureDecimatedGaugeConfig U) (P i)).1.trace.re / (N : ℝ)) := by
      rw [← sub_div, ← Finset.sum_sub_distrib, mul_comm (Fintype.card ι : ℝ) (N : ℝ),
        ← div_div, Finset.sum_div, one_div_mul_eq_div]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => sub_div _ _ _
    rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hcard_pos)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  let avgDi : GaugeConfig N (fun α => 2 * M α) → ℝ :=
    fun U => (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, di i U
  have havg_eq : (fun U => avgDi U * boltzmannWeight β U) =
      fun U => (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (di i U * boltzmannWeight β U) := by
    funext U; dsimp only [avgDi]; rw [mul_assoc, Finset.sum_mul]
  have havg_int : Integrable (fun U => avgDi U * boltzmannWeight β U)
      (configHaar N (fun α => 2 * M α)) := by
    rw [havg_eq]; exact (integrable_finsetSum Finset.univ fun i _ => hdi_int i).const_mul _
  have hab_int : Integrable (fun U => |A U - B U| * boltzmannWeight β U)
      (configHaar N (fun α => 2 * M α)) := by
    refine havg_int.mono' (((hA_m.sub hB_m).norm).mul hbw_cont.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ?_)
    have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hbw_nn)]
    exact mul_le_mul_of_nonneg_right (hpt_avg U) hbw_nn
  have hl1 :
      wilsonExpectation N (fun α => 2 * M α) β (fun U => |A U - B U|) ≤
        440 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) := by
    have hmono : wilsonExpectation N (fun α => 2 * M α) β (fun U => |A U - B U|) ≤
        wilsonExpectation N (fun α => 2 * M α) β avgDi := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono hab_int havg_int fun U =>
        mul_le_mul_of_nonneg_right (hpt_avg U) (le_of_lt (boltzmannWeight_pos β U))
    have heval : wilsonExpectation N (fun α => 2 * M α) β avgDi =
        (1 / (Fintype.card ι : ℝ)) *
          ∑ i : ι, wilsonExpectation N (fun α => 2 * M α) β (di i) := by
      unfold wilsonExpectation
      rw [havg_eq, integral_const_mul,
        integral_finsetSum Finset.univ fun i _ => hdi_int i,
        mul_div_assoc, Finset.sum_div]
    calc wilsonExpectation N (fun α => 2 * M α) β (fun U => |A U - B U|)
        ≤ (1 / (Fintype.card ι : ℝ)) *
            ∑ i : ι, wilsonExpectation N (fun α => 2 * M α) β (di i) := by rwa [← heval]
      _ ≤ (1 / (Fintype.card ι : ℝ)) *
            ∑ _i : ι, (440 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ =>
              singleCoarsePlaquette_rg_vs_pure_l1_le_s3 hN hM2 hβ hlogLs (P i))
            (by positivity)
      _ = 440 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp [ne_of_gt hcard_pos]
  refine ⟨hl1, fun τ => ?_⟩
  have h8 := correlator_diff_le_eight_mul_l1_s3 β hA_m hB_m
    (fun U => hO_bdd _) (fun U => hO_bdd _) (2 * τ)
  linarith [h8, hl1]

/-- **Multi-Scale Dyadic RG Euclidean Time-Translation Equivariance, Exact OS Log-Convexity of
`2^k`-Blocked Observables, and Weak-Coupling Rescaled Two-Point Temporal Correlator Matching**:
1. **Exact All-Scale Euclidean Time-Translation Equivariance**:
   - `rgCoarseGaugeConfig (timeShiftConfig τ U) = timeShiftConfig τ (rgCoarseGaugeConfig U)` on any
     4D torus `L` (`τ : ZMod (L 0)`);
   - For every dyadic depth `k ∈ ℕ`, `pureDyadicGaugeConfig k` is continuous and coarse-sublattice
     `SU(N)` gauge-equivariant (`embedDyadicSite k`), and both `pureDyadicGaugeConfig k` and the
     full 4D stapled `SU(N)` RG decimation `rgDyadicGaugeConfig k` intertwine fine time shift
     `2^k * τ` with coarse time shift `τ`:
     `pureDyadicGaugeConfig k (timeShiftConfig (2^k * τ) U) = timeShiftConfig τ (pureDyadicGaugeConfig k U)`
     and `rgDyadicGaugeConfig k (timeShiftConfig (2^k * τ) U) = timeShiftConfig τ (rgDyadicGaugeConfig k U)`.
2. **Exact 4D Osterwalder–Schrader Reflection Positivity & Coarse-Step Log-Convexity of
   `2^k`-Blocked Zero-Slice Spatial Observables**:
   Whenever `O : GaugeConfig N M → ℝ` is a gauge-invariant continuous zero-slice spatial observable
   and `M 0 = 2 * M₀` (`2 ≤ M₀`, `0 ≤ β`), for every dyadic blocking depth `k ∈ ℕ`,
   `O_k := fun U : GaugeConfig N (dyadicLattice k M) => O (pureDyadicGaugeConfig k U)` is a
   gauge-invariant continuous zero-slice spatial observable whose rescaled coarse-time correlator
   `C_k(τ) := sliceConnectedCorrelator N (dyadicLattice k M) β O_k (2^k * τ)` satisfies:
   `∀ τ, 0 ≤ C_k τ`, `∀ τ ≤ M 0, C_k (M 0 - τ) = C_k τ`,
   `∀ τ₁ ≤ τ₂ ≤ M₀, C_k τ₂ ≤ C_k τ₁`, and
   `∀ 1 ≤ τ ≤ M₀, (C_k τ)² ≤ C_k (τ - 1) * C_k (τ + 1)`.
3. **Weak-Coupling (`β → ∞`) `O_N(1 / √β)` Two-Point Temporal Correlator Matching Between Full 4D
   Stapled `SU(N)` RG Decimation and Exact OS Reflection-Positive Block Decimation**:
   For `2 ≤ N`, `∀ α, 2 ≤ M α`, `1 ≤ β`, `∀ i : Fin 3, Real.log β ≤ (2 * M i.succ : ℝ)`, and every
   coarse site `y : Site4D M` and coarse lag `τ ∈ ℕ`, across **all three** physical glueball
   observables `O ∈ {zeroSliceSpatialPlaquette y, zeroSliceCubicScalarPlaquette y, zeroSliceOctahedralScalarPlaquette y}`:
   - `𝔼_{β, 2M}[|O(rgDecimatedGaugeConfig U) - O(pureDecimatedGaugeConfig U)|] ≤
       440 √((N · stage1CancelRate N) / β)`;
   - `|C_{O ∘ rgDecimatedGaugeConfig}(2 τ) - C_{O ∘ pureDecimatedGaugeConfig}(2 τ)| ≤
       3520 √((N · stage1CancelRate N) / β)` (uniformly across all coarse lags `τ` and all 4D torus volumes). -/
theorem dyadicRG_timeShift_equivariance_and_rescaled_temporalCorrelator_matching :
    (∀ {N : ℕ} {L : Fin 4 → ℕ} (τ : ZMod (L 0)) (U : GaugeConfig N L),
      rgCoarseGaugeConfig (timeShiftConfig τ U) = timeShiftConfig τ (rgCoarseGaugeConfig U)) ∧
    (∀ {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (k : ℕ),
      Continuous (pureDyadicGaugeConfig (N := N) (M := M) k) ∧
      (∀ (γ : Site4D (dyadicLattice k M) → SUN N)
         (U : GaugeConfig N (dyadicLattice k M)),
        pureDyadicGaugeConfig k (gaugeTransform γ U) =
          gaugeTransform (fun y => γ (embedDyadicSite k y)) (pureDyadicGaugeConfig k U)) ∧
      (∀ (τ : ℕ) (U : GaugeConfig N (dyadicLattice k M)),
        pureDyadicGaugeConfig k
            (timeShiftConfig ((2 ^ k * τ : ℕ) : ZMod (dyadicLattice k M 0)) U) =
          timeShiftConfig (τ : ZMod (M 0)) (pureDyadicGaugeConfig k U) ∧
        rgDyadicGaugeConfig k
            (timeShiftConfig ((2 ^ k * τ : ℕ) : ZMod (dyadicLattice k M 0)) U) =
          timeShiftConfig (τ : ZMod (M 0)) (rgDyadicGaugeConfig k U))) ∧
    (∀ {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
      M 0 = 2 * M₀ → 2 ≤ M₀ →
      ∀ {β : ℝ}, 0 ≤ β →
      ∀ {O : GaugeConfig N M → ℝ},
        IsZeroSliceSpatialObservable O →
        (∀ (g : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform g V) = O V) →
        Continuous O →
        ∀ (k : ℕ),
          let O_k : GaugeConfig N (dyadicLattice k M) → ℝ :=
            fun U => O (pureDyadicGaugeConfig k U)
          let C_k : ℕ → ℝ := fun τ =>
            sliceConnectedCorrelator N (dyadicLattice k M) β O_k (2 ^ k * τ)
          IsZeroSliceSpatialObservable O_k ∧
          Continuous O_k ∧
          (∀ (γ : Site4D (dyadicLattice k M) → SUN N)
             (U : GaugeConfig N (dyadicLattice k M)),
            O_k (gaugeTransform γ U) = O_k U) ∧
          (∀ τ : ℕ, 0 ≤ C_k τ) ∧
          (∀ {τ : ℕ}, τ ≤ M 0 → C_k (M 0 - τ) = C_k τ) ∧
          (∀ {τ₁ τ₂ : ℕ}, τ₁ ≤ τ₂ → τ₂ ≤ M₀ → C_k τ₂ ≤ C_k τ₁) ∧
          (∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M₀ → (C_k τ) ^ 2 ≤ C_k (τ - 1) * C_k (τ + 1))) ∧
    (∀ {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {β : ℝ},
      2 ≤ N → (∀ α : Fin 4, 2 ≤ M α) → 1 ≤ β →
      (∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ)) →
      ∀ (y : Site4D M),
        (wilsonExpectation N (fun α => 2 * M α) β
            (fun U => |zeroSliceSpatialPlaquette y (rgDecimatedGaugeConfig U) -
              zeroSliceSpatialPlaquette y (pureDecimatedGaugeConfig U)|) ≤
          440 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) ∧
         ∀ τ : ℕ,
           |sliceConnectedCorrelator N (fun α => 2 * M α) β
                (fun U => zeroSliceSpatialPlaquette y (rgDecimatedGaugeConfig U)) (2 * τ) -
              sliceConnectedCorrelator N (fun α => 2 * M α) β
                (fun U => zeroSliceSpatialPlaquette y (pureDecimatedGaugeConfig U)) (2 * τ)| ≤
            3520 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β)) ∧
        (wilsonExpectation N (fun α => 2 * M α) β
            (fun U => |zeroSliceCubicScalarPlaquette y (rgDecimatedGaugeConfig U) -
              zeroSliceCubicScalarPlaquette y (pureDecimatedGaugeConfig U)|) ≤
          440 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) ∧
         ∀ τ : ℕ,
           |sliceConnectedCorrelator N (fun α => 2 * M α) β
                (fun U => zeroSliceCubicScalarPlaquette y (rgDecimatedGaugeConfig U)) (2 * τ) -
              sliceConnectedCorrelator N (fun α => 2 * M α) β
                (fun U => zeroSliceCubicScalarPlaquette y (pureDecimatedGaugeConfig U)) (2 * τ)| ≤
            3520 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β)) ∧
        (wilsonExpectation N (fun α => 2 * M α) β
            (fun U => |zeroSliceOctahedralScalarPlaquette y (rgDecimatedGaugeConfig U) -
              zeroSliceOctahedralScalarPlaquette y (pureDecimatedGaugeConfig U)|) ≤
          440 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β) ∧
         ∀ τ : ℕ,
           |sliceConnectedCorrelator N (fun α => 2 * M α) β
                (fun U => zeroSliceOctahedralScalarPlaquette y (rgDecimatedGaugeConfig U)) (2 * τ) -
              sliceConnectedCorrelator N (fun α => 2 * M α) β
                (fun U => zeroSliceOctahedralScalarPlaquette y (pureDecimatedGaugeConfig U)) (2 * τ)| ≤
            3520 * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β))) := by
  refine ⟨fun τ U => rgCoarseGaugeConfig_timeShiftConfig_s3 τ U, ?_, ?_, ?_⟩
  · intro N M _ k
    rcases pureDyadic_and_rgDyadic_equivariance_s3 (N := N) (M := M) k with ⟨hc, hg, ht, _⟩
    exact ⟨hc, hg, ht⟩
  · intro N M _ M₀ hM0 hM02 β hβ O hO hO_g hO_c k
    rcases pureDyadic_and_rgDyadic_equivariance_s3 (N := N) (M := M) k with ⟨hc, hg, _, hzero⟩
    let O_k : GaugeConfig N (dyadicLattice k M) → ℝ := fun U => O (pureDyadicGaugeConfig k U)
    have hOk_z : IsZeroSliceSpatialObservable O_k := hzero hO
    have hOk_c : Continuous O_k := hO_c.comp hc
    have hOk_g : ∀ (γ : Site4D (dyadicLattice k M) → SUN N)
        (U : GaugeConfig N (dyadicLattice k M)), O_k (gaugeTransform γ U) = O_k U := by
      intro γ U; dsimp only [O_k]; rw [hg, hO_g]
    have hLk0 : dyadicLattice k M 0 = 2 * (2 ^ k * M₀) := by
      unfold dyadicLattice; rw [hM0]; ring
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hMk2 : 2 ≤ 2 ^ k * M₀ := by
      calc 2 = 1 * 2 := by norm_num
        _ ≤ 2 ^ k * M₀ := Nat.mul_le_mul h2k_pos hM02
    refine ⟨hOk_z, hOk_c, hOk_g,
      fun τ => sliceConnectedCorrelator_nonneg_all_times hLk0 hMk2 hβ hOk_z hOk_g hOk_c _,
      fun {τ} hτ => ?_,
      fun {τ₁ τ₂} h12 h2M => ?_,
      fun {τ} hτ1 hτM => ?_⟩
    · have hsub : 2 ^ k * (M 0 - τ) = 2 * (2 ^ k * M₀) - 2 ^ k * τ := by
        rw [Nat.mul_sub_left_distrib, hM0,
          show 2 ^ k * (2 * M₀) = 2 * (2 ^ k * M₀) by ring]
      have hle : 2 ^ k * τ ≤ 2 * (2 ^ k * M₀) := by
        have hm := Nat.mul_le_mul_left (2 ^ k) hτ
        rwa [hM0, show 2 ^ k * (2 * M₀) = 2 * (2 ^ k * M₀) by ring] at hm
      dsimp only
      rw [hsub]
      exact sliceConnectedCorrelator_reflect_period hLk0 β hOk_z hle
    · exact sliceConnectedCorrelator_unit_antitone hLk0 hMk2 hβ hOk_z hOk_g hOk_c
        (Nat.mul_le_mul_left (2 ^ k) h12) (Nat.mul_le_mul_left (2 ^ k) h2M)
    · cases k with
      | zero =>
          dsimp only
          simpa only [pow_zero, one_mul] using
            sliceConnectedCorrelator_unit_logConvex hLk0 hMk2 hβ hOk_z hOk_g hOk_c hτ1
              (by simpa using hτM)
      | succ k' =>
          rcases lt_or_eq_of_le hτM with hlt | hτ_eq
          · have ha : 2 ^ k' * (τ - 1) ≤ 2 ^ (k' + 1) * M₀ := by
              have h1 : τ - 1 ≤ 2 * M₀ := by omega
              calc 2 ^ k' * (τ - 1) ≤ 2 ^ k' * (2 * M₀) := Nat.mul_le_mul_left _ h1
                _ = 2 ^ (k' + 1) * M₀ := by rw [pow_succ']; ring
            have hb : 2 ^ k' * (τ + 1) ≤ 2 ^ (k' + 1) * M₀ := by
              have h1 : τ + 1 ≤ 2 * M₀ := by omega
              calc 2 ^ k' * (τ + 1) ≤ 2 ^ k' * (2 * M₀) := Nat.mul_le_mul_left _ h1
                _ = 2 ^ (k' + 1) * M₀ := by rw [pow_succ']; ring
            have hcs := sliceConnectedCorrelator_hankel_cauchy_schwarz hLk0 β hOk_z hOk_c ha hb
            have hsum : 2 ^ k' * (τ - 1) + 2 ^ k' * (τ + 1) = 2 ^ (k' + 1) * τ := by
              rw [pow_succ']
              have h2τ : (τ - 1) + (τ + 1) = 2 * τ := by omega
              calc 2 ^ k' * (τ - 1) + 2 ^ k' * (τ + 1)
                  = 2 ^ k' * ((τ - 1) + (τ + 1)) := by ring
                _ = 2 ^ k' * (2 * τ) := by rw [h2τ]
                _ = 2 * 2 ^ k' * τ := by ring
            have h2a : 2 * (2 ^ k' * (τ - 1)) = 2 ^ (k' + 1) * (τ - 1) := by
              rw [pow_succ']; ring
            have h2b : 2 * (2 ^ k' * (τ + 1)) = 2 ^ (k' + 1) * (τ + 1) := by
              rw [pow_succ']; ring
            dsimp only
            rwa [hsum, h2a, h2b] at hcs
          · have hsym :
                sliceConnectedCorrelator N (dyadicLattice (k' + 1) M) β O_k
                    (2 ^ (k' + 1) * (M₀ + 1)) =
                  sliceConnectedCorrelator N (dyadicLattice (k' + 1) M) β O_k
                    (2 ^ (k' + 1) * (M₀ - 1)) := by
              have hle : 2 ^ (k' + 1) * (M₀ + 1) ≤ 2 * (2 ^ (k' + 1) * M₀) := by
                have h1 : M₀ + 1 ≤ 2 * M₀ := by omega
                calc 2 ^ (k' + 1) * (M₀ + 1) ≤ 2 ^ (k' + 1) * (2 * M₀) :=
                      Nat.mul_le_mul_left _ h1
                  _ = 2 * (2 ^ (k' + 1) * M₀) := by ring
              have hr := sliceConnectedCorrelator_reflect_period hLk0 β hOk_z hle
              have hsub : 2 * (2 ^ (k' + 1) * M₀) - 2 ^ (k' + 1) * (M₀ + 1) =
                  2 ^ (k' + 1) * (M₀ - 1) := by
                have h1 : 2 * M₀ - (M₀ + 1) = M₀ - 1 := by omega
                calc 2 * (2 ^ (k' + 1) * M₀) - 2 ^ (k' + 1) * (M₀ + 1)
                    = 2 ^ (k' + 1) * (2 * M₀) - 2 ^ (k' + 1) * (M₀ + 1) := by
                        rw [show 2 * (2 ^ (k' + 1) * M₀) = 2 ^ (k' + 1) * (2 * M₀) by ring]
                  _ = 2 ^ (k' + 1) * (2 * M₀ - (M₀ + 1)) :=
                      (Nat.mul_sub_left_distrib _ _ _).symm
                  _ = 2 ^ (k' + 1) * (M₀ - 1) := by rw [h1]
              rw [hsub] at hr
              exact hr.symm
            have hant := sliceConnectedCorrelator_unit_antitone hLk0 hMk2 hβ hOk_z hOk_g hOk_c
              (Nat.mul_le_mul_left (2 ^ (k' + 1)) (show M₀ - 1 ≤ M₀ by omega)) le_rfl
            have hnn := sliceConnectedCorrelator_nonneg_all_times hLk0 hMk2 hβ hOk_z hOk_g hOk_c
              (2 ^ (k' + 1) * M₀)
            rw [hτ_eq]
            dsimp only
            rw [hsym, ← sq]
            exact pow_le_pow_left₀ hnn hant 2
  · intro N M _ β hN hM2 hβ hlogLs y
    refine ⟨?_, ?_, ?_⟩
    · exact indexedPlaquetteAvg_rg_vs_pure_correlator_matching_s3 hN hM2 hβ hlogLs
        (fun _ : Unit => zeroSlicePlaquette12 y)
        (fun V => by unfold zeroSliceSpatialPlaquette; simp)
    · have : Nonempty { q : Fin 3 × Fin 3 // q.1 < q.2 } :=
        Fintype.card_pos_iff.mp (by decide)
      exact indexedPlaquetteAvg_rg_vs_pure_correlator_matching_s3 hN hM2 hβ hlogLs
        (fun q : { q : Fin 3 × Fin 3 // q.1 < q.2 } => zeroSliceSpatialPlanePlaquette y q)
        (fun V => by
          have hc3 : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
          unfold zeroSliceCubicScalarPlaquette
          rw [hc3]; norm_num)
    · have : Nonempty CloverIdx := Fintype.card_pos_iff.mp (by decide)
      exact indexedPlaquetteAvg_rg_vs_pure_correlator_matching_s3 hN hM2 hβ hlogLs
        (fun c : CloverIdx => zeroSliceCloverPlaquette y c)
        (fun V => by
          have hc12 : Fintype.card CloverIdx = 12 := by decide
          unfold zeroSliceOctahedralScalarPlaquette
          rw [hc12]; norm_num)

end TruthMines.YangMills4DMassGap
