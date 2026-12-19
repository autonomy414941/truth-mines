module

public import TruthMines.YangMills4DMassGap.PhysicalScaleRGCollarContractionAndDimensionalTransmutation

/-!
# Multi-Scale Wilson–Balaban RG Semigroup Composition, Sub-Horizon UV Convergence, Non-Abelian 3D Cylinder-Wall Loop Smoothness, Dyadic Subdivision Survival Sandwich, and Intermediate-Scale Collar-Contraction Continuum Mass-Gap Bridge

Advances the weak-coupling (`β → ∞`), multi-scale Wilson–Balaban renormalization-group
(`2^k • M → M`), and continuum-limit (`a(β) → 0`) mass-gap core of four-dimensional non-Abelian
`SU(N)` Wilson lattice gauge theory in three coupled steps:

1. **Exact `(m + r)` Multi-Scale Wilson–Balaban RG Semigroup Composition, Zero-Loss UV Pushforward
   of Physical-Scale Observables, and Unconditional Sub-Horizon UV Convergence + `Ω_N(β^{-15/8})`
   Anti-Screening (`rgScaleLattice_add`, `halfUVPerturbativeRGScale`)**:
   - Proves cast-free `(m + r)` semigroup composition across arbitrary intermediate dyadic splits
     `k = m + r` for `rgScaleLattice`, `pureRGDecimate`, `prolongRGScale`, pointwise iterated
     effective Boltzmann weights
     `iteratedPushWeight (m + r) (boltzmannWeight β) V = iteratedPushWeight m (iteratedPushWeight r (boltzmannWeight β)) V`,
     `iteratedCondExpectation (m + r)`, and `iteratedExpectedUVVarianceSum (m + r)`, together with
     exact zero-loss UV pushforward of any physical-scale observable `O : GaugeConfig N M → ℝ`
     through the first `r` ultraviolet RG steps onto `(rgScaleLattice m M, w_r)`
     (`iteratedCondExpectation r = O ∘ pureRGDecimate m`, `iteratedExpectedUVVarianceSum r = 0`,
     and `C^{w_r}_{O ∘ pureRGDecimate m}(2^m · τ) = C^{w_{m + r}}_O(τ)` for all `τ : ℕ`).
   - Defines the computable sub-horizon dyadic UV RG depth
     `halfUVPerturbativeRGScale N β = uvPerturbativeRGScale N β / 2` (`~ (1 / (8 ln 2)) ln β → +∞`,
     `r_half / k_phys → 0`), proving that **simultaneously** at `r_half`:
     (a) cumulative multi-scale UV conditional variance, prolongation discrepancy, and all-time
     macroscopic-lag correlator error across `1 × 1` plaquettes, `zeroSliceSpatialPlaquette`,
     `zeroSliceCubicScalarPlaquette`, and `zeroSliceOctahedralScalarPlaquette` are bounded by
     `(72 exp(c₁(N) / 6)) / β² + 6 / β → 0` (with color-free leading coefficient `6 / β`), while
     (b) the coarse `0^{++}` octahedral clover variance and 3D zero-momentum (`p = 0`) temporal
     susceptibility on `w_{r_half}` enjoy unconditional `Ω_N(β^{-15/8})` anti-screened enhancement
     (`β² Var_{w_{r_half}} ≥ c_N β^{1/8} → +∞`).

2. **Non-Abelian 3D Cylinder-Wall Wilson-Loop Curvature Bound, `4^k`-Sharpened `N²`-Cancelled
   `O_N(64^k / β²)` Single-Step `L²(μ_β)` Loop Smoothness, Exact Coarse Temporal Dirichlet Identity,
   and Dyadic Subdivision Survival Sandwich (`temporalWallPlaquette`,
   `coarseUnitStepDirichletEnergy`)**:
   - Proves the exact non-Abelian parallel-transport wall telescoping identity and Frobenius
     curvature bound along `m`-step spatial line holonomies `lineHolonomy` and `R × S` rectangular
     spatial Wilson loops `planarRectLoopHolonomy` (`μ, ν ≠ 0`), bounding the `1`-step Euclidean
     time-shift holonomy defect exclusively by the `2 (R + S)` temporal-spatial cylinder-wall
     plaquettes `temporalWallPlaquette` with zero interior `R · S` area contribution.
   - Combines quadratic unitary trace cancellation `(Re Tr(g₁ - g₂) / N)² ≤ … / (4 N²)` with
     entrywise quadratic Frobenius difference
     `(frobNormSq X - frobNormSq Y)² ≤ 2 (frobNormSq X + frobNormSq Y) frobNormSq (X - Y)` and
     `joint_plaquette_frobNormSq_moment_le` to prove `N²`-cancelled `O_N((R + S)⁴ / β²)` single-step
     `L²(μ_β)` temporal smoothness of arbitrary `R × S` planar Wilson loops, sharpening at dyadic
     side `R = S = 2^k` (`(2 · 2^{k+1})⁴ = 256 · 16^k`, improving naive `256^k` to `64^k`) to
     `𝔼_β[(O(pureRGDecimate k U) - O(pureRGDecimate k (timeShiftConfig 1 U)))²] ≤ (4608 · 64^k · exp(c₁(N) / 6)) / β²`
     across `zeroSliceSpatialPlaquette`, `zeroSliceCubicScalarPlaquette`, and
     `zeroSliceOctahedralScalarPlaquette`.
   - Proves the exact coarse temporal Dirichlet identity
     `weightedVariance w_k O - weightedConnectedCorrelator w_k O 1 = (1 / 2) coarseUnitStepDirichletEnergy w_k O`,
     the two-sided dyadic subdivision survival sandwich across every intermediate scale `0 ≤ r ≤ k`
     (`(C^{w_{k-r}}_{O^{(r)}}(1) / Var)^({2^{k-r}}) ≤ C^{w_k}_O(1) / Var ≤ C^{w_{k-r}}_{O^{(r)}}(1) / Var`),
     and the closed-form exponential physical-scale survival floor
     `exp(-(x / (1 - x)) · 2^{k - r}) · Var_{w_k}(O) ≤ C^{w_k}_O(1)` whenever
     `coarseUnitStepDirichletEnergy w_{k-r} (O ∘ pureRGDecimate (k - r)) ≤ 2 x · Var_{w_k}(O)`
     (`0 ≤ x < 1`).

3. **Inter-Scale Coarse Collar Amplification (`r_n → k_n`), Factor-2-Free & `d_RG`-Free Physical-Rate
   `OSQuotientSpace` Construction, and Intermediate-Scale Collar + Dirichlet-Smoothness Continuum
   Mass-Gap Closure**:
   - Proves exact pushforward of `HasCoarseSpatialBoundaryCovarianceDecay` from any intermediate RG
     scale `r` on `rgScaleLattice m M` to physical scale `m + r` on `M`, amplifying spatial collar
     separation by `2^m` with zero loss of contraction factor `q`.
   - Proves that scale-covariant antipodal coarse collar contraction
     `HasCoarseSpatialBoundaryCovarianceDecay N (rgScaleLattice (k_n - r_n) (Mseq_c n)) (2^{k_n - r_n} M_{0,n}) 0 (2^{k_n - r_n} M_{0,n}) w_{r_n} (exp(-η_n · 2^{k_n - r_n} M_{0,n}))`
     with physical per-step rate `γ_phys · (2^{r_n} a_n) ≤ η_n` (`γ_phys > 0`) at **any**
     intermediate RG depth `0 ≤ r_n ≤ k_n` constructs the multi-channel `OSQuotientSpace hΓ` with
     `|Γ o₁ o₂ r| ≤ exp(-γ_phys · (r + 1) δ_RG)`, `‖T_1‖_op ≤ exp(-γ_phys · δ_RG) < 1`, exact 3-way
     `0^{++}` non-triviality `↔`, and **factor-2-free, `d_RG`-free** lower spectral bound
     `0 < γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG`; combining with intermediate-scale single-step
     Dirichlet smoothness `coarseUnitStepDirichletEnergy w_{r'_n} (O_oct ∘ pureRGDecimate (k_n - r'_n)) ≤ 2 K_phys (2^{r'_n} a_n) · Var_{w_{k_n}}(O_oct)`
     at any `r'_n ≤ k_n` (`k_n - r'_n → +∞`, satisfied unconditionally by `0`, `halfUVPerturbativeRGScale`,
     and `uvPerturbativeRGScale`) closes the two-sided `d_RG`-free, `δ_RG`-free, factor-2-free
     continuum mass-gap sandwich `0 < γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ≤ K_phys`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Complex Matrix Filter Topology
open scoped BigOperators

/-! ## Public Definitions & Semigroup Dimension Law -/

/-- Exact cast-free dyadic lattice semigroup dimension law
`rgScaleLattice (m + r) M α = rgScaleLattice r (rgScaleLattice m M) α` across arbitrary dyadic scale
splits `(m, r : ℕ)`. -/
theorem rgScaleLattice_add (m r : ℕ) (M : Fin 4 → ℕ) (α : Fin 4) :
    rgScaleLattice (m + r) M α = rgScaleLattice r (rgScaleLattice m M) α := by
  induction r with
  | zero => rfl
  | succ r ih =>
      change 2 * rgScaleLattice (m + r) M α = 2 * rgScaleLattice r (rgScaleLattice m M) α
      rw [ih]

/-- Computable sub-horizon ultraviolet dyadic RG blocking depth
`r_half(N, β) = ⌊uvPerturbativeRGScale N β / 2⌋`, growing logarithmically as
`(1 / (8 ln 2)) ln β → +∞` while keeping `256^{r_half} ≤ β / (12 exp(c₁(N) / 6))` so that cumulative
`r_half`-scale UV conditional variance vanishes at color-free leading rate `6 / β → 0` while coarse
`0^{++}` variances and 4D susceptibility enjoy simultaneous `Ω_N(β^{-15/8})` anti-screening. -/
noncomputable def halfUVPerturbativeRGScale (N : ℕ) (β : ℝ) : ℕ :=
  uvPerturbativeRGScale N β / 2

/-- Elementary temporal-spatial cylinder-wall plaquette `(z, 0, ρ)` (`ρ ≠ 0`) anchored at 4D site
`z : Site4D L` and spanning the unit Euclidean time step `0` and spatial link direction `ρ`. -/
def temporalWallPlaquette {L : Fin 4 → ℕ} (z : Site4D L) (ρ : Fin 4) (hρ : ρ ≠ 0) :
    Plaquette4D L :=
  ⟨(z, (0, ρ)), Nat.pos_of_ne_zero (fun h0 => hρ (Fin.ext h0))⟩

/-- Coarse unit-step Euclidean temporal Dirichlet energy
`𝔼_w[(O(V) - O(timeShiftConfig 1 V))²]` of a coarse observable `O : GaugeConfig N M → ℝ` under
density `w : GaugeConfig N M → ℝ`. -/
noncomputable def coarseUnitStepDirichletEnergy {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (w : GaugeConfig N M → ℝ) (O : GaugeConfig N M → ℝ) : ℝ :=
  weightedExpectation w (fun V => (O V - O (timeShiftConfig (1 : ZMod (M 0)) V)) ^ 2)

/-! ## Section 1: Exact `(m + r)` Multi-Scale Wilson–Balaban RG Semigroup Composition, Zero-Loss
UV Pushforward, and Unconditional Sub-Horizon UV Convergence + `Ω_N(β^{-15/8})` Anti-Screening -/

private theorem integral_comp_measurePreserving_cont_m51
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y}
    (hT_cont : Continuous T) (hmp : MeasurePreserving T μ ν)
    {G : Y → ℝ} (hG_cont : Continuous G) :
    (∫ x : X, G (T x) ∂μ) = ∫ y : Y, G y ∂ν := by
  have hmap := integral_map (μ := μ) hT_cont.measurable.aemeasurable
    (hG_cont.aestronglyMeasurable (μ := Measure.map T μ))
  rw [hmp.map_eq] at hmap
  exact hmap.symm

private theorem reindexSite_val_m51 {L₁ L₂ : Fin 4 → ℕ} [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (x : Site4D L₁) (α : Fin 4) :
    (reindexSite hL x α).val = (x α).val := by
  have : NeZero (L₁ α) := ⟨by rw [hL α]; exact NeZero.ne (L₂ α)⟩
  have hlt : (x α).val < L₂ α := by rw [← hL α]; exact (x α).val_lt
  unfold reindexSite
  exact ZMod.val_natCast_of_lt hlt

private theorem reindexSite_left_inv_m51 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (x : Site4D L₁) :
    reindexSite (fun α => (hL α).symm) (reindexSite hL x) = x := by
  ext α
  apply ZMod.val_injective
  rw [reindexSite_val_m51, reindexSite_val_m51]

private theorem reindexSite_refl_m51 {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (hL : ∀ α : Fin 4, L α = L α) (x : Site4D L) :
    reindexSite hL x = x := by
  ext α
  unfold reindexSite
  exact ZMod.natCast_zmod_val (x α)

private theorem reindexSite_comp_m51 {L₁ L₂ L₃ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)] [∀ α, NeZero (L₃ α)]
    (h₁₂ : ∀ α : Fin 4, L₁ α = L₂ α) (h₂₃ : ∀ α : Fin 4, L₂ α = L₃ α) (x : Site4D L₁) :
    reindexSite h₂₃ (reindexSite h₁₂ x) =
      reindexSite (fun α => (h₁₂ α).trans (h₂₃ α)) x := by
  ext α
  apply ZMod.val_injective
  rw [reindexSite_val_m51, reindexSite_val_m51, reindexSite_val_m51]

private theorem reindexSite_shiftSite_m51 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (x : Site4D L₁) (μ : Fin 4) :
    reindexSite hL (shiftSite x μ) = shiftSite (reindexSite hL x) μ := by
  ext α
  by_cases hα : α = μ
  · subst hα
    simp only [reindexSite, shiftSite, Function.update_self]
    have hv : (x α).val < L₁ α := (x α).val_lt
    by_cases hwrap : (x α).val + 1 < L₁ α
    · have h1 : (x α + 1).val = (x α).val + 1 := by
        have hx : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (L₁ α)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [hx, ZMod.val_natCast_of_lt hwrap]
      rw [h1, Nat.cast_add, Nat.cast_one]
    · have heq : (x α).val + 1 = L₁ α := by omega
      have h1 : x α + 1 = 0 := by
        have hx : x α + 1 = (((x α).val + 1 : ℕ) : ZMod (L₁ α)) := by
          rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
        rw [hx, heq, ZMod.natCast_self]
      have h2 : (((x α).val : ℕ) : ZMod (L₂ α)) + 1 = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add, heq, hL α, ZMod.natCast_self]
      rw [h1, ZMod.val_zero, Nat.cast_zero, h2]
  · simp [reindexSite, shiftSite, Function.update_of_ne hα]

private theorem reindexSite_timeShiftSite_m51 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (τ : ℕ) (x : Site4D L₁) :
    reindexSite hL (timeShiftSite ((τ : ZMod (L₁ 0))) x) =
      timeShiftSite ((τ : ZMod (L₂ 0))) (reindexSite hL x) := by
  ext α
  by_cases hα : α = 0
  · subst hα
    apply ZMod.val_injective
    rw [reindexSite_val_m51]
    simp only [timeShiftSite, Function.update_self]
    have h1 : x 0 + (τ : ZMod (L₁ 0)) = (((x 0).val + τ : ℕ) : ZMod (L₁ 0)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    have h2 : reindexSite hL x 0 + (τ : ZMod (L₂ 0)) = (((x 0).val + τ : ℕ) : ZMod (L₂ 0)) := by
      rw [Nat.cast_add, ← reindexSite_val_m51 hL x 0, ZMod.natCast_zmod_val]
    let m : ℕ := (x 0).val + τ
    rw [h1, h2]
    rw [ZMod.val_natCast (n := L₁ 0) m, ZMod.val_natCast (n := L₂ 0) m, hL 0]
  · simp [reindexSite, timeShiftSite, Function.update_of_ne hα]

private theorem embedEvenSite_val_m51 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (α : Fin 4) :
    (embedEvenSite y α).val = 2 * (y α).val := by
  have hy : (y α).val < M α := (y α).val_lt
  unfold embedEvenSite
  dsimp only
  exact ZMod.val_natCast_of_lt (by omega)

private theorem blockCoarseSite_val_m51 {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (x : Site4D (fun α => 2 * M α)) (α : Fin 4) :
    (blockCoarseSite x α).val = (x α).val / 2 := by
  have hx : (x α).val < 2 * M α := (x α).val_lt
  unfold blockCoarseSite
  exact ZMod.val_natCast_of_lt (by omega)

private theorem reindexSite_embedEvenSite_m51 {M₁ M₂ : Fin 4 → ℕ}
    [∀ α, NeZero (M₁ α)] [∀ α, NeZero (M₂ α)]
    (hL : ∀ α : Fin 4, M₁ α = M₂ α) (h2L : ∀ α : Fin 4, 2 * M₁ α = 2 * M₂ α) (y : Site4D M₁) :
    reindexSite h2L (embedEvenSite y) = embedEvenSite (reindexSite hL y) := by
  ext α
  apply ZMod.val_injective
  rw [reindexSite_val_m51, embedEvenSite_val_m51, embedEvenSite_val_m51, reindexSite_val_m51]

private theorem blockCoarseSite_reindexSite_m51 {M₁ M₂ : Fin 4 → ℕ}
    [∀ α, NeZero (M₁ α)] [∀ α, NeZero (M₂ α)]
    (hL : ∀ α : Fin 4, M₁ α = M₂ α) (h2L : ∀ α : Fin 4, 2 * M₁ α = 2 * M₂ α)
    (x : Site4D (fun α => 2 * M₁ α)) :
    blockCoarseSite (reindexSite h2L x) = reindexSite hL (blockCoarseSite x) := by
  ext α
  apply ZMod.val_injective
  rw [blockCoarseSite_val_m51, reindexSite_val_m51, reindexSite_val_m51, blockCoarseSite_val_m51]

private theorem isBlockTreeLink_reindexSite_m51 {M₁ M₂ : Fin 4 → ℕ}
    [∀ α, NeZero (M₁ α)] [∀ α, NeZero (M₂ α)]
    (h2L : ∀ α : Fin 4, 2 * M₁ α = 2 * M₂ α) (e : Link4D (fun α => 2 * M₁ α)) :
    isBlockTreeLink (M := M₂) (reindexSite h2L e.1, e.2) = isBlockTreeLink (M := M₁) e := by
  unfold isBlockTreeLink
  dsimp only
  simp_rw [reindexSite_val_m51 h2L e.1]

private theorem isCoarseBackboneLink_reindexSite_m51 {M₁ M₂ : Fin 4 → ℕ}
    [∀ α, NeZero (M₁ α)] [∀ α, NeZero (M₂ α)]
    (h2L : ∀ α : Fin 4, 2 * M₁ α = 2 * M₂ α) (e : Link4D (fun α => 2 * M₁ α)) :
    isCoarseBackboneLink (M := M₂) (reindexSite h2L e.1, e.2) =
      isCoarseBackboneLink (M := M₁) e := by
  unfold isCoarseBackboneLink
  dsimp only
  simp_rw [reindexSite_val_m51 h2L e.1]

private theorem reindexGaugeConfig_refl_m51 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (hL : ∀ α : Fin 4, L α = L α) (U : GaugeConfig N L) :
    reindexGaugeConfig hL U = U := by
  funext ⟨x, μ⟩
  unfold reindexGaugeConfig
  dsimp only
  rw [reindexSite_refl_m51]

private theorem reindexGaugeConfig_left_inv_m51 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (U : GaugeConfig N L₁) :
    reindexGaugeConfig (fun α => (hL α).symm) (reindexGaugeConfig hL U) = U := by
  funext ⟨x, μ⟩
  unfold reindexGaugeConfig
  dsimp only
  rw [reindexSite_left_inv_m51]

private theorem reindexGaugeConfig_comp_m51 {N : ℕ} {L₁ L₂ L₃ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)] [∀ α, NeZero (L₃ α)]
    (h₁₂ : ∀ α : Fin 4, L₁ α = L₂ α) (h₂₃ : ∀ α : Fin 4, L₂ α = L₃ α)
    (U : GaugeConfig N L₁) :
    reindexGaugeConfig h₂₃ (reindexGaugeConfig h₁₂ U) =
      reindexGaugeConfig (fun α => (h₁₂ α).trans (h₂₃ α)) U := by
  funext ⟨x, μ⟩
  unfold reindexGaugeConfig
  dsimp only
  rw [reindexSite_comp_m51]

private theorem continuous_reindexGaugeConfig_m51 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) :
    Continuous (reindexGaugeConfig (N := N) hL) :=
  continuous_pi fun e => continuous_apply (reindexSite (fun α => (hL α).symm) e.1, e.2)

private def reindexLinkEquiv_m51 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) : Link4D L₁ ≃ Link4D L₂ where
  toFun e := (reindexSite hL e.1, e.2)
  invFun e := (reindexSite (fun α => (hL α).symm) e.1, e.2)
  left_inv e := Prod.ext (reindexSite_left_inv_m51 hL e.1) rfl
  right_inv e := Prod.ext (reindexSite_left_inv_m51 (fun α => (hL α).symm) e.1) rfl

private theorem measurePreserving_reindexGaugeConfig_m51 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) :
    MeasurePreserving (reindexGaugeConfig (N := N) hL)
      (configHaar N L₁) (configHaar N L₂) := by
  have heq : (reindexGaugeConfig (N := N) hL : GaugeConfig N L₁ → GaugeConfig N L₂) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : Link4D L₂ => SUN N) (reindexLinkEquiv_m51 hL)) := by
    funext U ⟨x, μ⟩
    simp only [reindexGaugeConfig, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      reindexLinkEquiv_m51, Equiv.coe_fn_symm_mk, eqRec_eq_cast, cast_eq]
  rw [heq]
  exact measurePreserving_piCongrLeft (fun _ : Link4D L₂ => sunHaar N) (reindexLinkEquiv_m51 hL)

private def reindexPlaquetteEquiv_m51 {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) : Plaquette4D L₁ ≃ Plaquette4D L₂ where
  toFun p := ⟨(reindexSite hL p.1.1, p.1.2), p.2⟩
  invFun p := ⟨(reindexSite (fun α => (hL α).symm) p.1.1, p.1.2), p.2⟩
  left_inv p := Subtype.ext (Prod.ext (reindexSite_left_inv_m51 hL p.1.1) rfl)
  right_inv p := Subtype.ext (Prod.ext (reindexSite_left_inv_m51 (fun α => (hL α).symm) p.1.1) rfl)

private theorem boltzmannWeight_reindexGaugeConfig_m51 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α) (β : ℝ) (U : GaugeConfig N L₁) :
    boltzmannWeight β (reindexGaugeConfig hL U) = boltzmannWeight β U := by
  unfold boltzmannWeight wilsonAction
  congr 1
  congr 1
  apply congrArg (β * ·)
  have hplaq : ∀ p : Plaquette4D L₂,
      plaquetteHolonomy (reindexGaugeConfig hL U) p =
        plaquetteHolonomy U ((reindexPlaquetteEquiv_m51 hL).symm p) := by
    intro p
    unfold plaquetteHolonomy reindexGaugeConfig reindexPlaquetteEquiv_m51
    dsimp only [Equiv.coe_fn_symm_mk]
    rw [reindexSite_shiftSite_m51 (fun α => (hL α).symm) p.1.1 p.1.2.1,
      reindexSite_shiftSite_m51 (fun α => (hL α).symm) p.1.1 p.1.2.2]
  simp_rw [hplaq]
  exact Fintype.sum_equiv (reindexPlaquetteEquiv_m51 hL).symm _ _ (fun _ => rfl)

private theorem pureDecimatedGaugeConfig_reindexGaugeConfig_m51 {N : ℕ} {M₁ M₂ : Fin 4 → ℕ}
    [∀ α, NeZero (M₁ α)] [∀ α, NeZero (M₂ α)]
    (hL : ∀ α : Fin 4, M₁ α = M₂ α) (h2L : ∀ α : Fin 4, 2 * M₁ α = 2 * M₂ α)
    (U : GaugeConfig N (fun α => 2 * M₁ α)) :
    pureDecimatedGaugeConfig (reindexGaugeConfig h2L U) =
      reindexGaugeConfig hL (pureDecimatedGaugeConfig U) := by
  funext ⟨y, μ⟩
  unfold pureDecimatedGaugeConfig reindexGaugeConfig
  dsimp only
  rw [reindexSite_shiftSite_m51 (fun α => (h2L α).symm) (embedEvenSite y) μ,
    reindexSite_embedEvenSite_m51 (fun α => (hL α).symm) (fun α => (h2L α).symm) y]

private theorem prolongCoarseConfig_reindexGaugeConfig_m51 {N : ℕ} {M₁ M₂ : Fin 4 → ℕ}
    [∀ α, NeZero (M₁ α)] [∀ α, NeZero (M₂ α)]
    (hL : ∀ α : Fin 4, M₁ α = M₂ α) (h2L : ∀ α : Fin 4, 2 * M₁ α = 2 * M₂ α)
    (V : GaugeConfig N M₁) :
    prolongCoarseConfig (reindexGaugeConfig hL V) =
      reindexGaugeConfig h2L (prolongCoarseConfig V) := by
  funext ⟨x, μ⟩
  unfold prolongCoarseConfig reindexGaugeConfig
  dsimp only
  rw [reindexSite_val_m51 (fun α => (h2L α).symm) x μ,
    blockCoarseSite_reindexSite_m51 (fun α => (hL α).symm) (fun α => (h2L α).symm) x]

private theorem spliceCoarseBackbone_reindexGaugeConfig_m51 {N : ℕ} {M₁ M₂ : Fin 4 → ℕ}
    [∀ α, NeZero (M₁ α)] [∀ α, NeZero (M₂ α)]
    (hL : ∀ α : Fin 4, M₁ α = M₂ α) (h2L : ∀ α : Fin 4, 2 * M₁ α = 2 * M₂ α)
    (V : GaugeConfig N M₁) (W : GaugeConfig N (fun α => 2 * M₁ α)) :
    spliceCoarseBackbone (reindexGaugeConfig hL V) (reindexGaugeConfig h2L W) =
      reindexGaugeConfig h2L (spliceCoarseBackbone V W) := by
  funext ⟨x, μ⟩
  unfold spliceCoarseBackbone reindexGaugeConfig
  dsimp only
  have htree := (isBlockTreeLink_reindexSite_m51 (fun α => (h2L α).symm) (x, μ)).symm
  have hback := (isCoarseBackboneLink_reindexSite_m51 (fun α => (h2L α).symm) (x, μ)).symm
  dsimp only at htree hback
  rw [htree, hback,
    blockCoarseSite_reindexSite_m51 (fun α => (hL α).symm) (fun α => (h2L α).symm) x]

private theorem continuous_spliceCoarseBackbone_right_m51 {N : ℕ} {M : Fin 4 → ℕ}
    (V : GaugeConfig N M) :
    Continuous (fun W : GaugeConfig N (fun α => 2 * M α) => spliceCoarseBackbone V W) := by
  refine continuous_pi fun e => ?_
  unfold spliceCoarseBackbone
  by_cases ht : isBlockTreeLink e = true
  · simp only [ht, ↓reduceIte]; exact continuous_const
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : isCoarseBackboneLink e = true
    · simp only [hb, ↓reduceIte]; exact continuous_const
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact continuous_apply e

private theorem gaugeTransform_reindexGaugeConfig_m51 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α)
    (Γ : Site4D L₁ → SUN N) (U : GaugeConfig N L₁) :
    reindexGaugeConfig hL (gaugeTransform Γ U) =
      gaugeTransform (fun x => Γ (reindexSite (fun α => (hL α).symm) x))
        (reindexGaugeConfig hL U) := by
  funext ⟨x, μ⟩
  unfold reindexGaugeConfig gaugeTransform
  dsimp only
  rw [reindexSite_shiftSite_m51 (fun α => (hL α).symm) x μ]

private theorem weightedExpectation_reindexGaugeConfig_m51 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : ∀ α : Fin 4, L₁ α = L₂ α)
    {w₁ : GaugeConfig N L₁ → ℝ} {w₂ : GaugeConfig N L₂ → ℝ}
    (hw₂_cont : Continuous w₂)
    (hw_eq : ∀ U : GaugeConfig N L₁, w₂ (reindexGaugeConfig hL U) = w₁ U)
    {F₁ : GaugeConfig N L₁ → ℝ} {F₂ : GaugeConfig N L₂ → ℝ}
    (hF₂_cont : Continuous F₂)
    (hF_eq : ∀ U : GaugeConfig N L₁, F₂ (reindexGaugeConfig hL U) = F₁ U) :
    weightedExpectation w₁ F₁ = weightedExpectation w₂ F₂ := by
  have hT_cont := continuous_reindexGaugeConfig_m51 (N := N) hL
  have hT_mp := measurePreserving_reindexGaugeConfig_m51 (N := N) hL
  unfold weightedExpectation
  have hnum :
      (∫ U : GaugeConfig N L₁, F₁ U * w₁ U ∂(configHaar N L₁)) =
        ∫ U' : GaugeConfig N L₂, F₂ U' * w₂ U' ∂(configHaar N L₂) := by
    have hfn : (fun U : GaugeConfig N L₁ => F₁ U * w₁ U) =
        fun U => F₂ (reindexGaugeConfig hL U) * w₂ (reindexGaugeConfig hL U) := by
      funext U; rw [hF_eq U, hw_eq U]
    rw [hfn]
    exact integral_comp_measurePreserving_cont_m51 hT_cont hT_mp (hF₂_cont.mul hw₂_cont)
  have hden :
      (∫ U : GaugeConfig N L₁, w₁ U ∂(configHaar N L₁)) =
        ∫ U' : GaugeConfig N L₂, w₂ U' ∂(configHaar N L₂) := by
    have hfn : w₁ = fun U => w₂ (reindexGaugeConfig hL U) := funext fun U => (hw_eq U).symm
    rw [hfn]
    exact integral_comp_measurePreserving_cont_m51 hT_cont hT_mp hw₂_cont
  rw [hnum, hden]

private theorem rgPushWeight_reindexGaugeConfig_m51 {N : ℕ} {M₁ M₂ : Fin 4 → ℕ}
    [∀ α, NeZero (M₁ α)] [∀ α, NeZero (M₂ α)]
    (hL : ∀ α : Fin 4, M₁ α = M₂ α) (h2L : ∀ α : Fin 4, 2 * M₁ α = 2 * M₂ α)
    {w₁ : GaugeConfig N (fun α => 2 * M₁ α) → ℝ}
    {w₂ : GaugeConfig N (fun α => 2 * M₂ α) → ℝ}
    (hw₂_cont : Continuous w₂)
    (hw_eq : ∀ U : GaugeConfig N (fun α => 2 * M₁ α),
      w₂ (reindexGaugeConfig h2L U) = w₁ U)
    (V : GaugeConfig N M₁) :
    rgPushWeight w₂ (reindexGaugeConfig hL V) = rgPushWeight w₁ V := by
  have hT_cont := continuous_reindexGaugeConfig_m51 (N := N) h2L
  have hT_mp := measurePreserving_reindexGaugeConfig_m51 (N := N) h2L
  unfold rgPushWeight
  have hG_cont : Continuous (fun W₂ : GaugeConfig N (fun α => 2 * M₂ α) =>
      w₂ (spliceCoarseBackbone (reindexGaugeConfig hL V) W₂)) :=
    hw₂_cont.comp (continuous_spliceCoarseBackbone_right_m51 (reindexGaugeConfig hL V))
  rw [← integral_comp_measurePreserving_cont_m51 hT_cont hT_mp hG_cont]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W₁ => ?_)
  dsimp only
  rw [spliceCoarseBackbone_reindexGaugeConfig_m51 hL h2L V W₁]
  exact hw_eq (spliceCoarseBackbone V W₁)

private theorem rgWeightedCondExpectation_reindexGaugeConfig_m51 {N : ℕ} {M₁ M₂ : Fin 4 → ℕ}
    [∀ α, NeZero (M₁ α)] [∀ α, NeZero (M₂ α)]
    (hL : ∀ α : Fin 4, M₁ α = M₂ α) (h2L : ∀ α : Fin 4, 2 * M₁ α = 2 * M₂ α)
    {w₁ : GaugeConfig N (fun α => 2 * M₁ α) → ℝ}
    {w₂ : GaugeConfig N (fun α => 2 * M₂ α) → ℝ}
    (hw₂_cont : Continuous w₂)
    (hw_eq : ∀ U : GaugeConfig N (fun α => 2 * M₁ α),
      w₂ (reindexGaugeConfig h2L U) = w₁ U)
    {F₁ : GaugeConfig N (fun α => 2 * M₁ α) → ℝ}
    {F₂ : GaugeConfig N (fun α => 2 * M₂ α) → ℝ}
    (hF₂_cont : Continuous F₂)
    (hF_eq : ∀ U : GaugeConfig N (fun α => 2 * M₁ α),
      F₂ (reindexGaugeConfig h2L U) = F₁ U)
    (V : GaugeConfig N M₁) :
    rgWeightedCondExpectation w₂ F₂ (reindexGaugeConfig hL V) =
      rgWeightedCondExpectation w₁ F₁ V := by
  have hT_cont := continuous_reindexGaugeConfig_m51 (N := N) h2L
  have hT_mp := measurePreserving_reindexGaugeConfig_m51 (N := N) h2L
  unfold rgWeightedCondExpectation
  rw [rgPushWeight_reindexGaugeConfig_m51 hL h2L hw₂_cont hw_eq V]
  congr 1
  have hG_cont : Continuous (fun W₂ : GaugeConfig N (fun α => 2 * M₂ α) =>
      F₂ (spliceCoarseBackbone (reindexGaugeConfig hL V) W₂) *
        w₂ (spliceCoarseBackbone (reindexGaugeConfig hL V) W₂)) :=
    (hF₂_cont.mul hw₂_cont).comp
      (continuous_spliceCoarseBackbone_right_m51 (reindexGaugeConfig hL V))
  rw [← integral_comp_measurePreserving_cont_m51 hT_cont hT_mp hG_cont]
  refine integral_congr_ae (Filter.Eventually.of_forall fun W₁ => ?_)
  dsimp only
  rw [spliceCoarseBackbone_reindexGaugeConfig_m51 hL h2L V W₁,
    hF_eq (spliceCoarseBackbone V W₁), hw_eq (spliceCoarseBackbone V W₁)]

private theorem rgWeightedCondVariance_reindexGaugeConfig_m51 {N : ℕ} {M₁ M₂ : Fin 4 → ℕ}
    [∀ α, NeZero (M₁ α)] [∀ α, NeZero (M₂ α)]
    (hL : ∀ α : Fin 4, M₁ α = M₂ α) (h2L : ∀ α : Fin 4, 2 * M₁ α = 2 * M₂ α)
    {w₁ : GaugeConfig N (fun α => 2 * M₁ α) → ℝ}
    {w₂ : GaugeConfig N (fun α => 2 * M₂ α) → ℝ}
    (hw₂_cont : Continuous w₂) (hw₂_pos : ∀ U, 0 < w₂ U)
    (hw₂_gauge : ∀ (Γ : Site4D (fun α => 2 * M₂ α) → SUN N) U, w₂ (gaugeTransform Γ U) = w₂ U)
    (hw_eq : ∀ U : GaugeConfig N (fun α => 2 * M₁ α),
      w₂ (reindexGaugeConfig h2L U) = w₁ U)
    {F₁ : GaugeConfig N (fun α => 2 * M₁ α) → ℝ}
    {F₂ : GaugeConfig N (fun α => 2 * M₂ α) → ℝ}
    (hF₂_cont : Continuous F₂)
    (hF₂_gauge : ∀ (Γ : Site4D (fun α => 2 * M₂ α) → SUN N) U, F₂ (gaugeTransform Γ U) = F₂ U)
    (hF_eq : ∀ U : GaugeConfig N (fun α => 2 * M₁ α),
      F₂ (reindexGaugeConfig h2L U) = F₁ U)
    (V : GaugeConfig N M₁) :
    rgWeightedCondVariance w₂ F₂ (reindexGaugeConfig hL V) =
      rgWeightedCondVariance w₁ F₁ V := by
  have hc1 := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) 1 (M := M₂))
  have hE₂_cont : Continuous (rgWeightedCondExpectation w₂ F₂) :=
    ((hc1.2.1 hw₂_cont hw₂_pos hw₂_gauge).2.2.2.2.2 hF₂_cont hF₂_gauge).1
  have hpure₂_cont : Continuous (pureDecimatedGaugeConfig (N := N) (M := M₂)) := hc1.1.2.1
  have hG₂_cont : Continuous (fun U : GaugeConfig N (fun α => 2 * M₂ α) =>
      (F₂ U - rgWeightedCondExpectation w₂ F₂ (pureDecimatedGaugeConfig U)) ^ 2) :=
    (hF₂_cont.sub (hE₂_cont.comp hpure₂_cont)).pow 2
  unfold rgWeightedCondVariance
  refine rgWeightedCondExpectation_reindexGaugeConfig_m51 hL h2L hw₂_cont hw_eq hG₂_cont
    (fun U => ?_) V
  rw [hF_eq U, pureDecimatedGaugeConfig_reindexGaugeConfig_m51 hL h2L U,
    rgWeightedCondExpectation_reindexGaugeConfig_m51 hL h2L hw₂_cont hw_eq hF₂_cont hF_eq
      (pureDecimatedGaugeConfig U)]

private theorem pureRGDecimate_add_m51 {N : ℕ} (m r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ∀ U : GaugeConfig N (rgScaleLattice (m + r) M),
      pureRGDecimate (m + r) U =
        pureRGDecimate m (pureRGDecimate r (reindexGaugeConfig (rgScaleLattice_add m r M) U)) := by
  induction r with
  | zero =>
      intro U
      exact congrArg (pureRGDecimate m)
        (reindexGaugeConfig_refl_m51 (rgScaleLattice_add m 0 M) U).symm
  | succ r ih =>
      intro U
      dsimp only [Nat.add_succ, rgScaleLattice, pureRGDecimate] at *
      rw [pureDecimatedGaugeConfig_reindexGaugeConfig_m51
        (rgScaleLattice_add m r M) (rgScaleLattice_add m (r + 1) M) U]
      exact ih (pureDecimatedGaugeConfig U)

private theorem prolongRGScale_add_m51 {N : ℕ} (m r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (V : GaugeConfig N M) :
    prolongRGScale (m + r) V =
      reindexGaugeConfig (fun α => (rgScaleLattice_add m r M α).symm)
        (prolongRGScale r (prolongRGScale m V)) := by
  induction r with
  | zero =>
      exact (reindexGaugeConfig_refl_m51
        (fun α => (rgScaleLattice_add m 0 M α).symm) (prolongRGScale m V)).symm
  | succ r ih =>
      dsimp only [Nat.add_succ, rgScaleLattice, prolongRGScale] at *
      rw [ih,
        prolongCoarseConfig_reindexGaugeConfig_m51
          (fun α => (rgScaleLattice_add m r M α).symm)
          (fun α => (rgScaleLattice_add m (r + 1) M α).symm)
          (prolongRGScale r (prolongRGScale m V))]

private theorem iteratedRG_semigroup_general_m51
    {N : ℕ} (m r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ∀ {w₁ : GaugeConfig N (rgScaleLattice (m + r) M) → ℝ}
      {w₂ : GaugeConfig N (rgScaleLattice r (rgScaleLattice m M)) → ℝ},
      Continuous w₂ → (∀ U, 0 < w₂ U) →
      (∀ (Γ : Site4D (rgScaleLattice r (rgScaleLattice m M)) → SUN N) U,
        w₂ (gaugeTransform Γ U) = w₂ U) →
      (∀ U : GaugeConfig N (rgScaleLattice (m + r) M),
        w₂ (reindexGaugeConfig (rgScaleLattice_add m r M) U) = w₁ U) →
      iteratedPushWeight (m + r) w₁ = iteratedPushWeight m (iteratedPushWeight r w₂) ∧
      (∀ {F₁ : GaugeConfig N (rgScaleLattice (m + r) M) → ℝ}
         {F₂ : GaugeConfig N (rgScaleLattice r (rgScaleLattice m M)) → ℝ},
        Continuous F₂ →
        (∀ (Γ : Site4D (rgScaleLattice r (rgScaleLattice m M)) → SUN N) U,
          F₂ (gaugeTransform Γ U) = F₂ U) →
        (∀ U : GaugeConfig N (rgScaleLattice (m + r) M),
          F₂ (reindexGaugeConfig (rgScaleLattice_add m r M) U) = F₁ U) →
        iteratedCondExpectation (m + r) w₁ F₁ =
          iteratedCondExpectation m (iteratedPushWeight r w₂) (iteratedCondExpectation r w₂ F₂) ∧
        iteratedExpectedUVVarianceSum (m + r) w₁ F₁ =
          iteratedExpectedUVVarianceSum r w₂ F₂ +
            iteratedExpectedUVVarianceSum m
              (iteratedPushWeight r w₂) (iteratedCondExpectation r w₂ F₂)) := by
  induction r with
  | zero =>
      intro w₁ w₂ hw₂_cont hw₂_pos hw₂_gauge hw_eq
      have hw₁₂ : w₁ = w₂ :=
        funext fun U =>
          (hw_eq U).symm.trans (congrArg w₂ (reindexGaugeConfig_refl_m51 _ U))
      subst hw₁₂
      refine ⟨rfl, fun {F₁ F₂} _ _ hF_eq => ?_⟩
      have hF₁₂ : F₁ = F₂ :=
        funext fun U =>
          (hF_eq U).symm.trans (congrArg F₂ (reindexGaugeConfig_refl_m51 _ U))
      subst hF₁₂
      exact ⟨rfl, (zero_add _).symm⟩
  | succ r ih =>
      intro w₁ w₂ hw₂_cont hw₂_pos hw₂_gauge hw_eq
      let M₂ := rgScaleLattice r (rgScaleLattice m M)
      dsimp only [Nat.add_succ, rgScaleLattice, iteratedPushWeight, iteratedCondExpectation,
        iteratedExpectedUVVarianceSum] at *
      have hc1 := (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) 1 (M := M₂)).2.1 hw₂_cont hw₂_pos hw₂_gauge
      have hw₂'_cont : Continuous (rgPushWeight (M := M₂) w₂) := hc1.1
      have hw₂'_pos : ∀ V, 0 < rgPushWeight (M := M₂) w₂ V := hc1.2.1
      have hw₂'_gauge : ∀ (γ : Site4D M₂ → SUN N) V,
          rgPushWeight (M := M₂) w₂ (gaugeTransform γ V) = rgPushWeight (M := M₂) w₂ V :=
        hc1.2.2.2.1
      have hw'_eq : ∀ V : GaugeConfig N (rgScaleLattice (m + r) M),
          rgPushWeight (M := M₂) w₂ (reindexGaugeConfig (rgScaleLattice_add m r M) V) =
            rgPushWeight (M := rgScaleLattice (m + r) M) w₁ V :=
        fun V => rgPushWeight_reindexGaugeConfig_m51
          (rgScaleLattice_add m r M) (rgScaleLattice_add m (r + 1) M) hw₂_cont hw_eq V
      rcases ih hw₂'_cont hw₂'_pos hw₂'_gauge hw'_eq with ⟨hpush_ih, hcond_ih⟩
      refine ⟨hpush_ih, fun {F₁ F₂} hF₂_cont hF₂_gauge hF_eq => ?_⟩
      have hF₂'_pack := hc1.2.2.2.2.2 hF₂_cont hF₂_gauge
      have hF₂'_cont : Continuous (rgWeightedCondExpectation (M := M₂) w₂ F₂) := hF₂'_pack.1
      have hF₂'_gauge : ∀ (γ : Site4D M₂ → SUN N) V,
          rgWeightedCondExpectation (M := M₂) w₂ F₂ (gaugeTransform γ V) =
            rgWeightedCondExpectation (M := M₂) w₂ F₂ V := hF₂'_pack.2.1
      have hF'_eq : ∀ V : GaugeConfig N (rgScaleLattice (m + r) M),
          rgWeightedCondExpectation (M := M₂) w₂ F₂
              (reindexGaugeConfig (rgScaleLattice_add m r M) V) =
            rgWeightedCondExpectation (M := rgScaleLattice (m + r) M) w₁ F₁ V :=
        fun V => rgWeightedCondExpectation_reindexGaugeConfig_m51
          (rgScaleLattice_add m r M) (rgScaleLattice_add m (r + 1) M) hw₂_cont hw_eq hF₂_cont hF_eq V
      rcases hcond_ih hF₂'_cont hF₂'_gauge hF'_eq with ⟨hce_ih, huv_ih⟩
      refine ⟨hce_ih, ?_⟩
      have hV₂_cont : Continuous (rgWeightedCondVariance (M := M₂) w₂ F₂) := by
        have hpure_cont :=
          (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
            (N := N) 1 (M := M₂)).1.2.1
        have hsq_cont : Continuous (fun U : GaugeConfig N (fun α => 2 * M₂ α) =>
            (F₂ U - rgWeightedCondExpectation (M := M₂) w₂ F₂ (pureDecimatedGaugeConfig U)) ^ 2) :=
          (hF₂_cont.sub (hF₂'_cont.comp hpure_cont)).pow 2
        have hsq_gauge : ∀ (Γ : Site4D (fun α => 2 * M₂ α) → SUN N) U,
            (F₂ (gaugeTransform Γ U) -
                rgWeightedCondExpectation (M := M₂) w₂ F₂
                  (pureDecimatedGaugeConfig (gaugeTransform Γ U))) ^ 2 =
              (F₂ U -
                rgWeightedCondExpectation (M := M₂) w₂ F₂ (pureDecimatedGaugeConfig U)) ^ 2 := by
          intro Γ U
          rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
            (N := N) 1 (M := M₂)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ_c⟩
          change (F₂ (gaugeTransform Γ U) -
              rgWeightedCondExpectation (M := M₂) w₂ F₂
                (pureRGDecimate 1 (gaugeTransform Γ U))) ^ 2 = _
          rw [hF₂_gauge Γ U, hγ_c]
          change (F₂ U -
              rgWeightedCondExpectation (M := M₂) w₂ F₂
                (gaugeTransform γ_c (pureDecimatedGaugeConfig U))) ^ 2 = _
          rw [hF₂'_gauge γ_c (pureDecimatedGaugeConfig U)]
        exact (hc1.2.2.2.2.2 hsq_cont hsq_gauge).1
      have hV_eq : ∀ V : GaugeConfig N (rgScaleLattice (m + r) M),
          rgWeightedCondVariance (M := M₂) w₂ F₂
              (reindexGaugeConfig (rgScaleLattice_add m r M) V) =
            rgWeightedCondVariance (M := rgScaleLattice (m + r) M) w₁ F₁ V :=
        fun V => rgWeightedCondVariance_reindexGaugeConfig_m51
          (rgScaleLattice_add m r M) (rgScaleLattice_add m (r + 1) M)
          hw₂_cont hw₂_pos hw₂_gauge hw_eq hF₂_cont hF₂_gauge hF_eq V
      have hstep_exp :
          weightedExpectation (rgPushWeight (M := rgScaleLattice (m + r) M) w₁)
            (rgWeightedCondVariance (M := rgScaleLattice (m + r) M) w₁ F₁) =
          weightedExpectation (rgPushWeight (M := M₂) w₂)
            (rgWeightedCondVariance (M := M₂) w₂ F₂) :=
        weightedExpectation_reindexGaugeConfig_m51 (rgScaleLattice_add m r M)
          hw₂'_cont hw'_eq hV₂_cont hV_eq
      rw [hstep_exp, huv_ih, add_assoc]

private theorem iteratedExpectedUVVarianceSum_pullback_zero_m51
    {N : ℕ} (r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (rgScaleLattice r M) → ℝ}
    (hw_cont : Continuous w) (hw_pos : ∀ U, 0 < w U)
    (hw_gauge : ∀ (Γ : Site4D (rgScaleLattice r M) → SUN N) U, w (gaugeTransform Γ U) = w U)
    {O : GaugeConfig N M → ℝ} (hO_cont : Continuous O)
    (hO_gauge : ∀ (γ : Site4D M → SUN N) V, O (gaugeTransform γ V) = O V) :
    iteratedExpectedUVVarianceSum r w (O ∘ pureRGDecimate r) = 0 := by
  have hm44 := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) r (M := M)
  have hF_cont : Continuous (O ∘ pureRGDecimate (N := N) (M := M) r) :=
    hO_cont.comp hm44.1.2.1
  have hF_gauge : ∀ (Γ : Site4D (rgScaleLattice r M) → SUN N) U,
      (O ∘ pureRGDecimate r) (gaugeTransform Γ U) = (O ∘ pureRGDecimate r) U := by
    intro Γ U
    rcases hm44.1.2.2.2.2.1 Γ U with ⟨γ_c, hγ_c⟩
    dsimp only [Function.comp_apply]
    rw [hγ_c, hO_gauge]
  have hcore := hm44.2.1 hw_cont hw_pos hw_gauge
  have hce_eq : iteratedCondExpectation r w (O ∘ pureRGDecimate r) = O :=
    funext (hcore.2.2.2.2.1 hO_cont).2
  have hpyth := (hcore.2.2.2.2.2 hF_cont hF_gauge).2.2.2.2.2.2 (G := O) hO_cont
  rw [hce_eq] at hpyth
  have hzero_rhs :
      weightedExpectation w
        (fun U => ((O ∘ pureRGDecimate r) U - O (pureRGDecimate r U)) ^ 2) = 0 := by
    unfold weightedExpectation
    simp
  have hzero_mid :
      weightedExpectation (iteratedPushWeight r w) (fun V => (O V - O V) ^ 2) = 0 := by
    unfold weightedExpectation
    simp
  linarith

private theorem weightedPullback_moments_pureRGDecimate_m51
    {N : ℕ} (m : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N (rgScaleLattice m M) → ℝ}
    (hw_cont : Continuous w) (hw_pos : ∀ U, 0 < w U)
    (hw_gauge : ∀ (Γ : Site4D (rgScaleLattice m M) → SUN N) U, w (gaugeTransform Γ U) = w U) :
    let wm := iteratedPushWeight m w
    (∀ {O : GaugeConfig N M → ℝ}, Continuous O →
      weightedExpectation w (O ∘ pureRGDecimate m) = weightedExpectation wm O ∧
      weightedVariance w (O ∘ pureRGDecimate m) = weightedVariance wm O ∧
      (∀ τ : ℕ,
        weightedConnectedCorrelator w (O ∘ pureRGDecimate m) (2 ^ m * τ) =
          weightedConnectedCorrelator wm O τ) ∧
      coarseUnitStepDirichletEnergy wm O =
        weightedExpectation w
          (fun U =>
            ((O ∘ pureRGDecimate m) U -
              (O ∘ pureRGDecimate m)
                (timeShiftConfig (((2 ^ m : ℕ) : ZMod (rgScaleLattice m M 0))) U)) ^ 2)) ∧
    (∀ {A B : GaugeConfig N M → ℝ}, Continuous A → Continuous B →
      weightedCovariance w (A ∘ pureRGDecimate m) (B ∘ pureRGDecimate m) =
        weightedCovariance wm A B) := by
  intro wm
  have hm44 := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) m (M := M)
  have hcore := hm44.2.1 hw_cont hw_pos hw_gauge
  refine ⟨fun {O} hO_cont => ?_, fun {A B} hA_cont hB_cont => ?_⟩
  · have hexp : weightedExpectation w (O ∘ pureRGDecimate m) = weightedExpectation wm O :=
      (hcore.2.2.2.2.1 hO_cont).1
    have hvar : weightedVariance w (O ∘ pureRGDecimate m) = weightedVariance wm O := by
      unfold weightedVariance
      rw [hexp]
      have hfn :
          (fun U : GaugeConfig N (rgScaleLattice m M) =>
            ((O ∘ pureRGDecimate m) U - weightedExpectation wm O) ^ 2) =
          (fun V : GaugeConfig N M => (O V - weightedExpectation wm O) ^ 2) ∘
            pureRGDecimate m := rfl
      rw [hfn]
      exact (hcore.2.2.2.2.1 ((hO_cont.sub continuous_const).pow 2)).1
    have hcorr : ∀ τ : ℕ,
        weightedConnectedCorrelator w (O ∘ pureRGDecimate m) (2 ^ m * τ) =
          weightedConnectedCorrelator wm O τ := by
      intro τ
      unfold weightedConnectedCorrelator
      rw [hexp]
      congr 1
      let P : GaugeConfig N M → ℝ :=
        fun V => O V * O (timeShiftConfig ((τ : ℕ) : ZMod (M 0)) V)
      have hP_cont : Continuous P :=
        hO_cont.mul (hO_cont.comp (continuous_timeShiftConfig _))
      have hfn :
          (fun U : GaugeConfig N (rgScaleLattice m M) =>
            (O ∘ pureRGDecimate m) U *
              (O ∘ pureRGDecimate m)
                (timeShiftConfig (((2 ^ m * τ : ℕ) : ZMod (rgScaleLattice m M 0))) U)) =
          P ∘ pureRGDecimate m := by
        funext U
        dsimp only [P, Function.comp_apply]
        rw [hm44.1.2.2.2.2.2 τ U]
      rw [hfn]
      exact (hcore.2.2.2.2.1 hP_cont).1
    have hdir :
        coarseUnitStepDirichletEnergy wm O =
          weightedExpectation w
            (fun U =>
              ((O ∘ pureRGDecimate m) U -
                (O ∘ pureRGDecimate m)
                  (timeShiftConfig (((2 ^ m : ℕ) : ZMod (rgScaleLattice m M 0))) U)) ^ 2) := by
      unfold coarseUnitStepDirichletEnergy
      let D : GaugeConfig N M → ℝ :=
        fun V => (O V - O (timeShiftConfig (1 : ZMod (M 0)) V)) ^ 2
      have hD_cont : Continuous D :=
        (hO_cont.sub (hO_cont.comp (continuous_timeShiftConfig _))).pow 2
      have hfn :
          (fun U : GaugeConfig N (rgScaleLattice m M) =>
            ((O ∘ pureRGDecimate m) U -
              (O ∘ pureRGDecimate m)
                (timeShiftConfig (((2 ^ m : ℕ) : ZMod (rgScaleLattice m M 0))) U)) ^ 2) =
          D ∘ pureRGDecimate m := by
        funext U
        dsimp only [D, Function.comp_apply]
        have h1 : 2 ^ m * 1 = 2 ^ m := Nat.mul_one _
        have hts := hm44.1.2.2.2.2.2 1 U
        rw [h1] at hts
        rw [hts, Nat.cast_one]
      rw [hfn]
      exact ((hcore.2.2.2.2.1 hD_cont).1).symm
    exact ⟨hexp, hvar, hcorr, hdir⟩
  · unfold weightedCovariance
    have hexpA : weightedExpectation w (A ∘ pureRGDecimate m) = weightedExpectation wm A :=
      (hcore.2.2.2.2.1 hA_cont).1
    have hexpB : weightedExpectation w (B ∘ pureRGDecimate m) = weightedExpectation wm B :=
      (hcore.2.2.2.2.1 hB_cont).1
    rw [hexpA, hexpB]
    let C : GaugeConfig N M → ℝ :=
      fun V => (A V - weightedExpectation wm A) * (B V - weightedExpectation wm B)
    have hC_cont : Continuous C :=
      (hA_cont.sub continuous_const).mul (hB_cont.sub continuous_const)
    have hfn :
        (fun U : GaugeConfig N (rgScaleLattice m M) =>
          ((A ∘ pureRGDecimate m) U - weightedExpectation wm A) *
            ((B ∘ pureRGDecimate m) U - weightedExpectation wm B)) =
        C ∘ pureRGDecimate m := rfl
    rw [hfn]
    exact (hcore.2.2.2.2.1 hC_cont).1

private theorem halfUVPerturbativeRGScale_window_and_asymptotics_m51 (N : ℕ) :
    (∀ {β : ℝ}, 12 * Real.exp (stage1CancelRate N / 6) ≤ β →
      let K_uv : ℝ := 12 * Real.exp (stage1CancelRate N / 6)
      let r_half : ℕ := halfUVPerturbativeRGScale N β
      r_half ≤ uvPerturbativeRGScale N β ∧
      ((256 ^ r_half : ℕ) : ℝ) ≤ β / K_uv ∧
      (1 / (2 * K_uv ^ ((1 : ℝ) / 8))) * β ^ ((1 : ℝ) / 8) < ((2 ^ r_half : ℕ) : ℝ) ∧
      (constructiveWeakCouplingThreshold N ≤ β →
        ∀ r : ℕ, r ≤ r_half → constructiveMultiscaleThreshold N r ≤ β)) ∧
    Tendsto (halfUVPerturbativeRGScale N) atTop atTop ∧
    Tendsto
      (fun β : ℝ => ((halfUVPerturbativeRGScale N β : ℕ) : ℝ) / Real.log β)
      atTop (nhds (1 / (8 * Real.log 2))) ∧
    (1 ≤ N → ∀ {Λ_L d_RG : ℝ}, 0 < Λ_L → 0 < d_RG →
      (∀ᶠ β in atTop,
        halfUVPerturbativeRGScale N β <
          dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β)) ∧
      Tendsto
        (fun β : ℝ =>
          ((halfUVPerturbativeRGScale N β : ℕ) : ℝ) /
            ((dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β) : ℕ) : ℝ))
        atTop (nhds 0)) := by
  have hm50 := (asymptoticFreedom_dyadicPhysicalRGScale_and_uvPerturbative_antiScreening (N := N)).2.1
  rcases hm50 with ⟨hwin_uv, huv_top, huv_log, huv_sep⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro β hβ K_uv r_half
    have hK_pos : 0 < K_uv := by dsimp only [K_uv]; positivity
    have hβ_pos : 0 < β := lt_of_lt_of_le hK_pos hβ
    rcases hwin_uv hβ with ⟨h16_le, h2_gt, hthresh⟩
    set r_UV := uvPerturbativeRGScale N β
    have hr_le : r_half ≤ r_UV := Nat.div_le_self r_UV 2
    have h2rh_le : 2 * r_half ≤ r_UV := Nat.mul_div_le r_UV 2
    have hr_hi : r_UV ≤ 2 * r_half + 1 := by
      have hmod := Nat.div_add_mod r_UV 2
      have hlt : r_UV % 2 < 2 := Nat.mod_lt r_UV (by decide)
      dsimp only [r_half, halfUVPerturbativeRGScale, r_UV] at *
      omega
    have h256_le : ((256 ^ r_half : ℕ) : ℝ) ≤ β / K_uv := by
      have hpow_nat : 256 ^ r_half ≤ 16 ^ r_UV := by
        calc 256 ^ r_half
            = (16 ^ 2) ^ r_half := by norm_num
          _ = 16 ^ (2 * r_half) := (Nat.pow_mul 16 2 r_half).symm
          _ ≤ 16 ^ r_UV := Nat.pow_le_pow_right (by decide : 1 ≤ 16) h2rh_le
      exact le_trans (by exact_mod_cast hpow_nat) h16_le
    have h2rh_gt :
        (1 / (2 * K_uv ^ ((1 : ℝ) / 8))) * β ^ ((1 : ℝ) / 8) < ((2 ^ r_half : ℕ) : ℝ) := by
      set A : ℝ := (1 / (2 * K_uv ^ ((1 : ℝ) / 8))) * β ^ ((1 : ℝ) / 8)
      have hK8_pos : 0 < K_uv ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hK_pos _
      have hβ8_pos : 0 < β ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hβ_pos _
      have hA_pos : 0 < A := by dsimp only [A]; positivity
      have hK8_sq : (K_uv ^ ((1 : ℝ) / 8)) ^ 2 = K_uv ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast (K_uv ^ ((1 : ℝ) / 8)) 2,
          ← Real.rpow_mul (le_of_lt hK_pos)]
        norm_num
      have hβ8_sq : (β ^ ((1 : ℝ) / 8)) ^ 2 = β ^ ((1 : ℝ) / 4) := by
        rw [← Real.rpow_natCast (β ^ ((1 : ℝ) / 8)) 2,
          ← Real.rpow_mul (le_of_lt hβ_pos)]
        norm_num
      have h2A_sq : 2 * A ^ 2 = (1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4) := by
        dsimp only [A]
        calc 2 * ((1 / (2 * K_uv ^ ((1 : ℝ) / 8))) * β ^ ((1 : ℝ) / 8)) ^ 2
            = 2 * ((1 / (4 * (K_uv ^ ((1 : ℝ) / 8)) ^ 2)) * (β ^ ((1 : ℝ) / 8)) ^ 2) := by ring
          _ = (1 / (2 * K_uv ^ ((1 : ℝ) / 4))) * β ^ ((1 : ℝ) / 4) := by
                rw [hK8_sq, hβ8_sq]; ring
      have hpow_hi : 2 ^ r_UV ≤ 2 * (2 ^ r_half) ^ 2 := by
        have h1 : 2 ^ r_UV ≤ 2 ^ (2 * r_half + 1) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 2) hr_hi
        have h2 : 2 ^ (2 * r_half + 1) = 2 * (2 ^ r_half) ^ 2 := by
          rw [pow_succ', Nat.mul_comm 2 r_half, Nat.pow_mul]
        omega
      have hpow_hi_r : ((2 ^ r_UV : ℕ) : ℝ) ≤ 2 * ((2 ^ r_half : ℕ) : ℝ) ^ 2 := by
        exact_mod_cast hpow_hi
      have hsq_lt : A ^ 2 < ((2 ^ r_half : ℕ) : ℝ) ^ 2 := by linarith
      have hB_pos : (0 : ℝ) < ((2 ^ r_half : ℕ) : ℝ) := by positivity
      nlinarith
    exact ⟨hr_le, h256_le, h2rh_gt,
      fun hwc r hr => hthresh hwc r (le_trans hr hr_le)⟩
  · -- `Tendsto (halfUVPerturbativeRGScale N) atTop atTop`:
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [huv_top.eventually_ge_atTop (2 * b)] with β hβ
    unfold halfUVPerturbativeRGScale
    omega
  · -- `Tendsto (fun β => (r_half : ℝ) / Real.log β) atTop (nhds (1 / (8 * Real.log 2)))`:
    have hhalf_log :
        Tendsto
          (fun β : ℝ => (1 / 2 : ℝ) * (((uvPerturbativeRGScale N β : ℕ) : ℝ) / Real.log β))
          atTop (nhds ((1 / 2 : ℝ) * (1 / (4 * Real.log 2)))) :=
      tendsto_const_nhds.mul huv_log
    have htarget : (1 / 2 : ℝ) * (1 / (4 * Real.log 2)) = 1 / (8 * Real.log 2) := by ring
    rw [htarget] at hhalf_log
    have hinv_log : Tendsto (fun β : ℝ => (Real.log β)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
    have hlo_t :
        Tendsto
          (fun β : ℝ =>
            (1 / 2 : ℝ) * (((uvPerturbativeRGScale N β : ℕ) : ℝ) / Real.log β) -
              (1 / 2 : ℝ) * (Real.log β)⁻¹)
          atTop (nhds (1 / (8 * Real.log 2) - (1 / 2 : ℝ) * 0)) :=
      hhalf_log.sub (tendsto_const_nhds.mul hinv_log)
    simp only [mul_zero, sub_zero] at hlo_t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhalf_log ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with β hβ1
      have hlog_pos : 0 < Real.log β := Real.log_pos hβ1
      have hmod := Nat.div_add_mod (uvPerturbativeRGScale N β) 2
      have hlt : uvPerturbativeRGScale N β % 2 < 2 := Nat.mod_lt _ (by decide)
      have hnat : uvPerturbativeRGScale N β ≤ 2 * halfUVPerturbativeRGScale N β + 1 := by
        unfold halfUVPerturbativeRGScale; omega
      have hreal : ((uvPerturbativeRGScale N β : ℕ) : ℝ) - 1 ≤
          2 * ((halfUVPerturbativeRGScale N β : ℕ) : ℝ) := by
        have hcast : ((uvPerturbativeRGScale N β : ℕ) : ℝ) ≤
            ((2 * halfUVPerturbativeRGScale N β + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast
        linarith
      have hdiv := div_le_div_of_nonneg_right hreal (le_of_lt hlog_pos)
      calc (1 / 2 : ℝ) * (((uvPerturbativeRGScale N β : ℕ) : ℝ) / Real.log β) -
              (1 / 2 : ℝ) * (Real.log β)⁻¹
          = (1 / 2 : ℝ) * ((((uvPerturbativeRGScale N β : ℕ) : ℝ) - 1) / Real.log β) := by
              field_simp [ne_of_gt hlog_pos]
        _ ≤ (1 / 2 : ℝ) * ((2 * ((halfUVPerturbativeRGScale N β : ℕ) : ℝ)) / Real.log β) :=
              mul_le_mul_of_nonneg_left hdiv (by norm_num)
        _ = ((halfUVPerturbativeRGScale N β : ℕ) : ℝ) / Real.log β := by ring
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with β hβ1
      have hlog_pos : 0 < Real.log β := Real.log_pos hβ1
      have hnat : 2 * halfUVPerturbativeRGScale N β ≤ uvPerturbativeRGScale N β :=
        Nat.mul_div_le _ 2
      have hreal : 2 * ((halfUVPerturbativeRGScale N β : ℕ) : ℝ) ≤
          ((uvPerturbativeRGScale N β : ℕ) : ℝ) := by exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hreal (le_of_lt hlog_pos)
      calc ((halfUVPerturbativeRGScale N β : ℕ) : ℝ) / Real.log β
          = (1 / 2 : ℝ) * ((2 * ((halfUVPerturbativeRGScale N β : ℕ) : ℝ)) / Real.log β) := by ring
        _ ≤ (1 / 2 : ℝ) * (((uvPerturbativeRGScale N β : ℕ) : ℝ) / Real.log β) :=
              mul_le_mul_of_nonneg_left hdiv (by norm_num)
  · intro hN1 Λ_L d_RG hΛ hd_RG
    rcases huv_sep hN1 hΛ hd_RG with ⟨hev_lt, hrat_uv⟩
    refine ⟨?_, ?_⟩
    · filter_upwards [hev_lt] with β hβ_lt
      exact lt_of_le_of_lt (Nat.div_le_self _ 2) hβ_lt
    · refine squeeze_zero_norm' ?_ hrat_uv
      filter_upwards [hev_lt] with β _
      have hle : ((halfUVPerturbativeRGScale N β : ℕ) : ℝ) ≤
          ((uvPerturbativeRGScale N β : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_le_self (uvPerturbativeRGScale N β) 2
      have hnn : (0 : ℝ) ≤
          ((halfUVPerturbativeRGScale N β : ℕ) : ℝ) /
            ((dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β) : ℕ) : ℝ) := by
        positivity
      rw [Real.norm_of_nonneg hnn]
      exact div_le_div_of_nonneg_right hle (by positivity)

/-- **Section 1 Public Theorem — Exact `(m + r)` Multi-Scale Wilson–Balaban RG Semigroup
Composition, Zero-Loss UV Pushforward of Physical-Scale Observables, and Unconditional Sub-Horizon
(`halfUVPerturbativeRGScale`) Color-Free `6 / β` UV Convergence + `Ω_N(β^{-15/8})` Anti-Screening**:
1. **Cast-Free `(m + r)` Multi-Scale Wilson–Balaban RG Semigroup Composition**:
   Across every dyadic scale split `(m, r : ℕ)` and coarse 4D torus `M` (`[∀ α, NeZero (M α)]`):
   - `pureRGDecimate (m + r) U = pureRGDecimate m (pureRGDecimate r (reindexGaugeConfig (rgScaleLattice_add m r M) U))`
     and
     `prolongRGScale (m + r) V = reindexGaugeConfig (fun α => (rgScaleLattice_add m r M α).symm) (prolongRGScale r (prolongRGScale m V))`;
   - For every coupling `β : ℝ`, letting
     `w₁ := boltzmannWeight β` on `rgScaleLattice (m + r) M`,
     `w₂ := boltzmannWeight β` on `rgScaleLattice r (rgScaleLattice m M)`, and
     `w_r := iteratedPushWeight r w₂` on `rgScaleLattice m M`, the iterated effective Boltzmann
     densities compose **pointwise everywhere on `GaugeConfig N M`**:
     `∀ V : GaugeConfig N M, iteratedPushWeight (m + r) w₁ V = iteratedPushWeight m w_r V`;
   - For every continuous gauge-invariant observable `F₂` on `rgScaleLattice r (rgScaleLattice m M)`
     and `F₁ := F₂ ∘ reindexGaugeConfig (rgScaleLattice_add m r M)` on `rgScaleLattice (m + r) M`,
     `iteratedCondExpectation (m + r) w₁ F₁ = iteratedCondExpectation m w_r (iteratedCondExpectation r w₂ F₂)`
     and
     `iteratedExpectedUVVarianceSum (m + r) w₁ F₁ = iteratedExpectedUVVarianceSum r w₂ F₂ + iteratedExpectedUVVarianceSum m w_r (iteratedCondExpectation r w₂ F₂)`;
   - **Zero-Loss UV Pushforward of Physical-Scale Observables**: for every continuous physical-scale
     observable `O : GaugeConfig N M → ℝ`, letting `O_m := O ∘ pureRGDecimate m` on
     `rgScaleLattice m M`, across the first `r` ultraviolet RG steps
     `iteratedCondExpectation r w₂ (O_m ∘ pureRGDecimate r) = O_m`,
     `(gauge-invariant O ⇒ iteratedExpectedUVVarianceSum r w₂ (O_m ∘ pureRGDecimate r) = 0)`,
     `weightedExpectation w_r O_m = weightedExpectation (iteratedPushWeight (m + r) w₁) O`,
     `weightedVariance w_r O_m = weightedVariance (iteratedPushWeight (m + r) w₁) O`, and
     `∀ τ : ℕ, weightedConnectedCorrelator w_r O_m (2^m * τ) = weightedConnectedCorrelator (iteratedPushWeight (m + r) w₁) O τ`.
2. **Unconditional Sub-Horizon UV Convergence (`6 / β → 0`) + Simultaneous `Ω_N(β^{-15/8})`
   Anti-Screening at `halfUVPerturbativeRGScale N β`**:
   - `halfUVPerturbativeRGScale N β → +∞` with logarithmic slope
     `(halfUVPerturbativeRGScale N β : ℝ) / ln β → 1 / (8 ln 2)`, satisfies
     `256^{r_half} ≤ β / K_uv` and `(1 / (2 K_uv^{1/8})) β^{1/8} < 2^{r_half}` for `β ≥ K_uv`, and
     satisfies `r_half < k_phys` eventually with `r_half / k_phys → 0`;
   - For `2 ≤ N` and `β ≥ max (constructiveWeakCouplingThreshold N) (256 * K_uv)`, at the diverging
     RG depth `r_half = halfUVPerturbativeRGScale N β ≥ 1`, **simultaneously**:
     (a) across all `1 × 1` fine plaquettes, `zeroSliceSpatialPlaquette x`,
     `zeroSliceCubicScalarPlaquette x`, and `zeroSliceOctahedralScalarPlaquette x`, the cumulative
     `r_half`-scale UV conditional variance sum `iteratedExpectedUVVarianceSum r_half w_0 F` and
     the uniform all-time (`∀ τ : ℕ`) macroscopic-lag (`2^{r_half} · τ`) correlator approximation
     error `|C_F(2^{r_half} · τ) - C^{w_{r_half}}_{E_{r_half} F}(τ)|` are bounded by
     `(72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 + 6 / β` (with color-free leading coefficient
     `6 / β → 0`), and
     (b) on `w_{r_half}`, `zeroSliceOctahedralScalarPlaquette y` (`y 0 = 0`) and
     `sliceZeroMomentumOctahedralClover 0` satisfy unconditional 4D-volume-uniform `Ω_N(β^{-15/8})`
     variance, correlator-drop, and 4D temporal-susceptibility anti-screening lower bounds
     (`c_N β^{1/8} ≤ β² Var_{w_{r_half}}`). -/
theorem multiscaleRG_semigroup_composition_and_subHorizon_uv_convergence
    {N : ℕ} :
    ((∀ (m r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
        (∀ U : GaugeConfig N (rgScaleLattice (m + r) M),
          pureRGDecimate (m + r) U =
            pureRGDecimate m
              (pureRGDecimate r (reindexGaugeConfig (rgScaleLattice_add m r M) U))) ∧
        (∀ V : GaugeConfig N M,
          prolongRGScale (m + r) V =
            reindexGaugeConfig (fun α => (rgScaleLattice_add m r M α).symm)
              (prolongRGScale r (prolongRGScale m V))) ∧
        (∀ (β : ℝ),
          let w₁ := boltzmannWeight (N := N) (L := rgScaleLattice (m + r) M) β
          let w₂ := boltzmannWeight (N := N) (L := rgScaleLattice r (rgScaleLattice m M)) β
          let w_r := iteratedPushWeight r w₂
          (∀ V : GaugeConfig N M,
            iteratedPushWeight (m + r) w₁ V = iteratedPushWeight m w_r V) ∧
          (∀ {F₂ : GaugeConfig N (rgScaleLattice r (rgScaleLattice m M)) → ℝ},
            Continuous F₂ →
            (∀ (Γ : Site4D (rgScaleLattice r (rgScaleLattice m M)) → SUN N) U,
              F₂ (gaugeTransform Γ U) = F₂ U) →
            let F₁ : GaugeConfig N (rgScaleLattice (m + r) M) → ℝ :=
              fun U => F₂ (reindexGaugeConfig (rgScaleLattice_add m r M) U)
            iteratedCondExpectation (m + r) w₁ F₁ =
              iteratedCondExpectation m w_r (iteratedCondExpectation r w₂ F₂) ∧
            iteratedExpectedUVVarianceSum (m + r) w₁ F₁ =
              iteratedExpectedUVVarianceSum r w₂ F₂ +
                iteratedExpectedUVVarianceSum m w_r (iteratedCondExpectation r w₂ F₂)) ∧
          (∀ {O : GaugeConfig N M → ℝ}, Continuous O →
            let O_m : GaugeConfig N (rgScaleLattice m M) → ℝ := O ∘ pureRGDecimate m
            (∀ V_m : GaugeConfig N (rgScaleLattice m M),
              iteratedCondExpectation r w₂ (O_m ∘ pureRGDecimate r) V_m = O_m V_m) ∧
            ((∀ (γ : Site4D M → SUN N) V, O (gaugeTransform γ V) = O V) →
              iteratedExpectedUVVarianceSum r w₂ (O_m ∘ pureRGDecimate r) = 0) ∧
            weightedExpectation w_r O_m =
              weightedExpectation (iteratedPushWeight (m + r) w₁) O ∧
            weightedVariance w_r O_m =
              weightedVariance (iteratedPushWeight (m + r) w₁) O ∧
            ∀ τ : ℕ,
              weightedConnectedCorrelator w_r O_m (2 ^ m * τ) =
                weightedConnectedCorrelator (iteratedPushWeight (m + r) w₁) O τ)))) ∧
    (((∀ {β : ℝ}, 12 * Real.exp (stage1CancelRate N / 6) ≤ β →
        let K_uv : ℝ := 12 * Real.exp (stage1CancelRate N / 6)
        let r_half : ℕ := halfUVPerturbativeRGScale N β
        r_half ≤ uvPerturbativeRGScale N β ∧
        ((256 ^ r_half : ℕ) : ℝ) ≤ β / K_uv ∧
        (1 / (2 * K_uv ^ ((1 : ℝ) / 8))) * β ^ ((1 : ℝ) / 8) < ((2 ^ r_half : ℕ) : ℝ) ∧
        (constructiveWeakCouplingThreshold N ≤ β →
          ∀ r : ℕ, r ≤ r_half → constructiveMultiscaleThreshold N r ≤ β)) ∧
      Tendsto (halfUVPerturbativeRGScale N) atTop atTop ∧
      Tendsto
        (fun β : ℝ => ((halfUVPerturbativeRGScale N β : ℕ) : ℝ) / Real.log β)
        atTop (nhds (1 / (8 * Real.log 2))) ∧
      (1 ≤ N → ∀ {Λ_L d_RG : ℝ}, 0 < Λ_L → 0 < d_RG →
        (∀ᶠ β in atTop,
          halfUVPerturbativeRGScale N β <
            dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β)) ∧
        Tendsto
          (fun β : ℝ =>
            ((halfUVPerturbativeRGScale N β : ℕ) : ℝ) /
              ((dyadicPhysicalRGScale d_RG (twoLoopLatticeSpacing N Λ_L β) : ℕ) : ℝ))
          atTop (nhds 0))) ∧
    (2 ≤ N →
      let K_uv : ℝ := 12 * Real.exp (stage1CancelRate N / 6)
      let c_oct_half : ℝ :=
        ((N : ℝ) ^ 2 - 1) / (41472 * (N : ℝ) ^ 2 * K_uv ^ ((1 : ℝ) / 8))
      let c_zm_half : ℝ :=
        ((N : ℝ) ^ 2 - 1) / (2592 * (N : ℝ) ^ 2 * K_uv ^ ((1 : ℝ) / 8))
      0 < c_oct_half ∧
      0 < c_zm_half ∧
      ∀ {β : ℝ},
        max (constructiveWeakCouplingThreshold N) (256 * K_uv) ≤ β →
        let r_half : ℕ := halfUVPerturbativeRGScale N β
        let E_uv : ℝ := (72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 + 6 / β
        1 ≤ r_half ∧
        ∀ {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
          (∀ α : Fin 4, M α = 2 * M_half α) →
          2 ≤ M_half 0 →
          (∀ i : Fin 3, 3 ≤ M_half i.succ) →
          (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice r_half M i.succ : ℕ) : ℝ)) →
          let Lk := rgScaleLattice r_half M
          let w0 := boltzmannWeight (N := N) (L := Lk) β
          let wk := iteratedPushWeight r_half w0
          let O_zm := sliceZeroMomentumOctahedralClover (N := N) (L := M) (0 : ZMod (M 0))
          ((∀ p : Plaquette4D Lk,
              let F : GaugeConfig N Lk → ℝ :=
                fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)
              iteratedExpectedUVVarianceSum r_half w0 F ≤ E_uv ∧
              ∀ τ : ℕ,
                |sliceConnectedCorrelator N Lk β F (2 ^ r_half * τ) -
                    weightedConnectedCorrelator wk (iteratedCondExpectation r_half w0 F) τ| ≤
                  E_uv) ∧
            (∀ x : Site4D Lk,
              (iteratedExpectedUVVarianceSum r_half w0 (zeroSliceSpatialPlaquette x) ≤ E_uv ∧
                ∀ τ : ℕ,
                  |sliceConnectedCorrelator N Lk β (zeroSliceSpatialPlaquette x) (2 ^ r_half * τ) -
                      weightedConnectedCorrelator wk
                        (iteratedCondExpectation r_half w0 (zeroSliceSpatialPlaquette x)) τ| ≤
                    E_uv) ∧
              (iteratedExpectedUVVarianceSum r_half w0 (zeroSliceCubicScalarPlaquette x) ≤ E_uv ∧
                ∀ τ : ℕ,
                  |sliceConnectedCorrelator N Lk β
                      (zeroSliceCubicScalarPlaquette x) (2 ^ r_half * τ) -
                      weightedConnectedCorrelator wk
                        (iteratedCondExpectation r_half w0 (zeroSliceCubicScalarPlaquette x)) τ| ≤
                    E_uv) ∧
              (iteratedExpectedUVVarianceSum r_half w0
                  (zeroSliceOctahedralScalarPlaquette x) ≤ E_uv ∧
                ∀ τ : ℕ,
                  |sliceConnectedCorrelator N Lk β
                      (zeroSliceOctahedralScalarPlaquette x) (2 ^ r_half * τ) -
                      weightedConnectedCorrelator wk
                        (iteratedCondExpectation r_half w0
                          (zeroSliceOctahedralScalarPlaquette x)) τ| ≤
                    E_uv))) ∧
          (∀ {y : Site4D M}, y 0 = 0 →
            c_oct_half * β ^ (-(15 : ℝ) / 8) ≤
              weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
            c_oct_half * β ^ ((1 : ℝ) / 8) ≤
              β ^ 2 * weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
            ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
              c_oct_half * β ^ (-(15 : ℝ) / 8) ≤
                weightedConnectedCorrelator wk (zeroSliceOctahedralScalarPlaquette (N := N) y) 0 -
                  weightedConnectedCorrelator wk
                    (zeroSliceOctahedralScalarPlaquette (N := N) y) τ) ∧
          c_zm_half * β ^ (-(15 : ℝ) / 8) ≤ weightedVariance wk O_zm ∧
          c_zm_half * β ^ (-(15 : ℝ) / 8) ≤ coarseTemporalSusceptibility wk O_zm ∧
          c_zm_half * β ^ ((1 : ℝ) / 8) ≤ β ^ 2 * weightedVariance wk O_zm ∧
          c_zm_half * β ^ ((1 : ℝ) / 8) ≤ β ^ 2 * coarseTemporalSusceptibility wk O_zm)) := by
  refine ⟨?_, halfUVPerturbativeRGScale_window_and_asymptotics_m51 N, ?_⟩
  · intro m r M _
    refine ⟨fun U => pureRGDecimate_add_m51 m r U,
      fun V => prolongRGScale_add_m51 m r V, fun β => ?_⟩
    intro w₁ w₂ w_r
    have hw₂_cont : Continuous w₂ := continuous_boltzmannWeight β
    have hw₂_pos : ∀ U, 0 < w₂ U := boltzmannWeight_pos β
    have hw₂_gauge : ∀ (Γ : Site4D (rgScaleLattice r (rgScaleLattice m M)) → SUN N) U,
        w₂ (gaugeTransform Γ U) = w₂ U := by
      intro Γ U; dsimp only [w₂]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
    have hw_eq : ∀ U : GaugeConfig N (rgScaleLattice (m + r) M),
        w₂ (reindexGaugeConfig (rgScaleLattice_add m r M) U) = w₁ U :=
      fun U => boltzmannWeight_reindexGaugeConfig_m51 (rgScaleLattice_add m r M) β U
    rcases iteratedRG_semigroup_general_m51 m r hw₂_cont hw₂_pos hw₂_gauge hw_eq with
      ⟨hpush_eq, hcond_eq⟩
    refine ⟨fun V => congrFun hpush_eq V,
      fun {F₂} hF₂_cont hF₂_gauge => hcond_eq hF₂_cont hF₂_gauge (fun _ => rfl),
      fun {O} hO_cont => ?_⟩
    intro O_m
    have hm44_m := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) m (M := M)
    have hm44_r := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) r (M := rgScaleLattice m M)
    have hOm_cont : Continuous O_m := hO_cont.comp hm44_m.1.2.1
    have hcore_r := hm44_r.2.1 hw₂_cont hw₂_pos hw₂_gauge
    have hce_Om : ∀ V_m, iteratedCondExpectation r w₂ (O_m ∘ pureRGDecimate r) V_m = O_m V_m :=
      (hcore_r.2.2.2.2.1 hOm_cont).2
    have huv0 : (∀ (γ : Site4D M → SUN N) V, O (gaugeTransform γ V) = O V) →
        iteratedExpectedUVVarianceSum r w₂ (O_m ∘ pureRGDecimate r) = 0 := by
      intro hO_gauge
      have hOm_gauge : ∀ (Γ : Site4D (rgScaleLattice m M) → SUN N) U,
          O_m (gaugeTransform Γ U) = O_m U := by
        intro Γ U
        rcases hm44_m.1.2.2.2.2.1 Γ U with ⟨γ_c, hγ_c⟩
        dsimp only [O_m, Function.comp_apply]
        rw [hγ_c, hO_gauge]
      exact iteratedExpectedUVVarianceSum_pullback_zero_m51 r hw₂_cont hw₂_pos hw₂_gauge
        hOm_cont hOm_gauge
    have hmom := (weightedPullback_moments_pureRGDecimate_m51 m
      hcore_r.1 hcore_r.2.1 hcore_r.2.2.2.1).1 hO_cont
    rw [hpush_eq]
    exact ⟨hce_Om, huv0, hmom.1, hmom.2.1, hmom.2.2.1⟩
  · intro hN K_uv c_oct_half c_zm_half
    have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
    have hNr_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hK_pos : 0 < K_uv := by dsimp only [K_uv]; positivity
    have hK8_pos : 0 < K_uv ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hK_pos _
    have hcoct_pos : 0 < c_oct_half := by
      dsimp only [c_oct_half]; exact div_pos hN21_pos (by positivity)
    have hczm_pos : 0 < c_zm_half := by
      dsimp only [c_zm_half]; exact div_pos hN21_pos (by positivity)
    refine ⟨hcoct_pos, hczm_pos, fun {β} hβ_max => ?_⟩
    intro r_half E_uv
    have hβ_wc : constructiveWeakCouplingThreshold N ≤ β := le_trans (le_max_left _ _) hβ_max
    have hβ_256K : 256 * K_uv ≤ β := le_trans (le_max_right _ _) hβ_max
    have hβ_K : K_uv ≤ β := by linarith
    have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity : 0 < 256 * K_uv) hβ_256K
    rcases (halfUVPerturbativeRGScale_window_and_asymptotics_m51 N).1 hβ_K with
      ⟨_, h256_le, h2rh_gt, hthresh_all⟩
    have hthresh_rh : constructiveMultiscaleThreshold N r_half ≤ β :=
      hthresh_all hβ_wc r_half le_rfl
    -- Prove `1 ≤ r_half` from `256 * K_uv ≤ β` (`2^8 = 256 ≤ ⌊β / K_uv⌋₊ ⇒ 8 ≤ log₂ ⇒ 2 ≤ r_UV ⇒ 1 ≤ r_half`):
    have hr_ge1 : 1 ≤ r_half := by
      have hX_ge256 : (256 : ℝ) ≤ β / K_uv := (le_div_iff₀ hK_pos).mpr (by linarith)
      have hfl_ge256 : 256 ≤ Nat.floor (β / K_uv) := Nat.le_floor hX_ge256
      have hfl_ge1 : 1 ≤ Nat.floor (β / K_uv) := by omega
      have hwin :=
        (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := 2)).1.1
          (Nat.floor (β / K_uv)) hfl_ge1
      have hlt_pow : 256 < 2 ^ (dyadicFloorLog2 (Nat.floor (β / K_uv)) + 1) :=
        lt_of_le_of_lt hfl_ge256 hwin.2
      have hge8 : 8 ≤ dyadicFloorLog2 (Nat.floor (β / K_uv)) := by
        by_contra hlt8
        have hle8 : dyadicFloorLog2 (Nat.floor (β / K_uv)) + 1 ≤ 8 := by omega
        have hp : 2 ^ (dyadicFloorLog2 (Nat.floor (β / K_uv)) + 1) ≤ 2 ^ 8 :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle8
        omega
      dsimp only [K_uv] at hge8
      dsimp only [r_half, halfUVPerturbativeRGScale, uvPerturbativeRGScale]
      omega
    refine ⟨hr_ge1, fun {M M_half} _ heven hM0 hMs hlogLs => ?_⟩
    intro Lk w0 wk O_zm
    have hM2_half : ∀ α : Fin 4, 2 ≤ M_half α := by
      intro α
      fin_cases α
      · exact hM0
      · exact le_trans (by decide : 2 ≤ 3) (hMs 0)
      · exact le_trans (by decide : 2 ≤ 3) (hMs 1)
      · exact le_trans (by decide : 2 ≤ 3) (hMs 2)
    have hM2_coarse : ∀ α : Fin 4, 2 ≤ M α := fun α => by
      have h1 := heven α; have h2 := hM2_half α; omega
    -- Color-free leading `6 / β` bound on `U2_{r_half}`:
    have hU2_le :
        (72 * (1 + (256 : ℝ) ^ r_half) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 ≤ E_uv := by
      have h256_cast : ((256 : ℝ) ^ r_half) = ((256 ^ r_half : ℕ) : ℝ) := by push_cast; rfl
      rw [h256_cast]
      have hexp_pos : 0 < Real.exp (stage1CancelRate N / 6) := Real.exp_pos _
      have hterm :
          72 * ((256 ^ r_half : ℕ) : ℝ) * Real.exp (stage1CancelRate N / 6) ≤ 6 * β := by
        calc 72 * ((256 ^ r_half : ℕ) : ℝ) * Real.exp (stage1CancelRate N / 6)
            ≤ 72 * (β / K_uv) * Real.exp (stage1CancelRate N / 6) := by
                have hm := mul_le_mul_of_nonneg_left h256_le (by norm_num : (0 : ℝ) ≤ 72)
                exact mul_le_mul_of_nonneg_right hm (le_of_lt hexp_pos)
          _ = 6 * β := by
                dsimp only [K_uv]
                field_simp [ne_of_gt hexp_pos]
                ring
      dsimp only [E_uv]
      calc (72 * (1 + ((256 ^ r_half : ℕ) : ℝ)) * Real.exp (stage1CancelRate N / 6)) / β ^ 2
          = (72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 +
              (72 * ((256 ^ r_half : ℕ) : ℝ) * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
                ring
        _ ≤ (72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 + (6 * β) / β ^ 2 :=
              add_le_add le_rfl (div_le_div_of_nonneg_right hterm (sq_nonneg β))
        _ = (72 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 + 6 / β := by
              congr 1; field_simp [ne_of_gt hβ_pos]
    -- Apply Module #45 Flagship Theorem 1 at `k = r_half`:
    have hm45 :=
      (quadraticPlaquetteCurvature_and_sharp_inv_beta_sq_multiscale_condRGVariance
        (N := N) (M := M)).2.2 hN hM2_coarse r_half hr_ge1 hβ_wc hlogLs
    dsimp only at hm45
    have huv_pack :
        (∀ p : Plaquette4D Lk,
          let F : GaugeConfig N Lk → ℝ :=
            fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)
          iteratedExpectedUVVarianceSum r_half w0 F ≤ E_uv ∧
          ∀ τ : ℕ,
            |sliceConnectedCorrelator N Lk β F (2 ^ r_half * τ) -
                weightedConnectedCorrelator wk (iteratedCondExpectation r_half w0 F) τ| ≤
              E_uv) ∧
        (∀ x : Site4D Lk,
          (iteratedExpectedUVVarianceSum r_half w0 (zeroSliceSpatialPlaquette x) ≤ E_uv ∧
            ∀ τ : ℕ,
              |sliceConnectedCorrelator N Lk β (zeroSliceSpatialPlaquette x) (2 ^ r_half * τ) -
                  weightedConnectedCorrelator wk
                    (iteratedCondExpectation r_half w0 (zeroSliceSpatialPlaquette x)) τ| ≤
                E_uv) ∧
          (iteratedExpectedUVVarianceSum r_half w0 (zeroSliceCubicScalarPlaquette x) ≤ E_uv ∧
            ∀ τ : ℕ,
              |sliceConnectedCorrelator N Lk β
                  (zeroSliceCubicScalarPlaquette x) (2 ^ r_half * τ) -
                  weightedConnectedCorrelator wk
                    (iteratedCondExpectation r_half w0 (zeroSliceCubicScalarPlaquette x)) τ| ≤
                E_uv) ∧
          (iteratedExpectedUVVarianceSum r_half w0
              (zeroSliceOctahedralScalarPlaquette x) ≤ E_uv ∧
            ∀ τ : ℕ,
              |sliceConnectedCorrelator N Lk β
                  (zeroSliceOctahedralScalarPlaquette x) (2 ^ r_half * τ) -
                  weightedConnectedCorrelator wk
                    (iteratedCondExpectation r_half w0
                      (zeroSliceOctahedralScalarPlaquette x)) τ| ≤
                E_uv)) := by
      refine ⟨fun p =>
          ⟨le_trans (hm45.1 p).1.2 hU2_le, fun τ => le_trans ((hm45.1 p).2 τ) hU2_le⟩,
        fun x => ?_⟩
      rcases hm45.2.1 x with ⟨hsp_x, hcub_x, hoct_x⟩
      exact ⟨⟨le_trans hsp_x.2.1 hU2_le, fun τ => le_trans (hsp_x.2.2 τ) hU2_le⟩,
        ⟨le_trans hcub_x.2.1 hU2_le, fun τ => le_trans (hcub_x.2.2 τ) hU2_le⟩,
        ⟨le_trans hoct_x.2.1 hU2_le, fun τ => le_trans (hoct_x.2.2 τ) hU2_le⟩⟩
    -- Simultaneous `Ω_N(β^{-15/8})` anti-screening at `r_half`:
    have hpow_158 : β ^ ((1 : ℝ) / 8) / β ^ 2 = β ^ (-(15 : ℝ) / 8) := by
      have hsq : β ^ 2 = β ^ ((2 : ℝ)) := (Real.rpow_ofNat β 2).symm
      rw [hsq, ← Real.rpow_sub hβ_pos]
      norm_num
    have h2r_cast : ((2 : ℝ) ^ r_half) = ((2 ^ r_half : ℕ) : ℝ) := by push_cast; rfl
    have hoct_part :
        ∀ {y : Site4D M}, y 0 = 0 →
          c_oct_half * β ^ (-(15 : ℝ) / 8) ≤
            weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
          c_oct_half * β ^ ((1 : ℝ) / 8) ≤
            β ^ 2 * weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) ∧
          ∀ {τ : ℕ}, 1 ≤ τ → τ ≤ M 0 - 1 →
            c_oct_half * β ^ (-(15 : ℝ) / 8) ≤
              weightedConnectedCorrelator wk (zeroSliceOctahedralScalarPlaquette (N := N) y) 0 -
                weightedConnectedCorrelator wk
                  (zeroSliceOctahedralScalarPlaquette (N := N) y) τ := by
      intro y hy0
      have hm48 :=
        (coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival hN r_half).2.2
          heven hM0 hMs hthresh_rh hlogLs hy0
      dsimp only at hm48
      have hkey_oct :
          c_oct_half * β ^ ((1 : ℝ) / 8) ≤ coarseOctahedralGlueballVarianceConst N r_half := by
        unfold coarseOctahedralGlueballVarianceConst
        rw [h2r_cast]
        have hfac_pos : 0 ≤ ((N : ℝ) ^ 2 - 1) / (20736 * (N : ℝ) ^ 2) :=
          div_nonneg (le_of_lt hN21_pos) (by positivity)
        calc c_oct_half * β ^ ((1 : ℝ) / 8)
            = ((1 / (2 * K_uv ^ ((1 : ℝ) / 8))) * β ^ ((1 : ℝ) / 8)) *
                (((N : ℝ) ^ 2 - 1) / (20736 * (N : ℝ) ^ 2)) := by
                  dsimp only [c_oct_half]
                  field_simp [ne_of_gt hNr_pos, ne_of_gt hK8_pos]
                  ring
          _ ≤ ((2 ^ r_half : ℕ) : ℝ) * (((N : ℝ) ^ 2 - 1) / (20736 * (N : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_right (le_of_lt h2rh_gt) hfac_pos
      have hkey_div :
          c_oct_half * β ^ (-(15 : ℝ) / 8) ≤
            coarseOctahedralGlueballVarianceConst N r_half / β ^ 2 := by
        calc c_oct_half * β ^ (-(15 : ℝ) / 8)
            = (c_oct_half * β ^ ((1 : ℝ) / 8)) / β ^ 2 := by
                rw [← hpow_158, mul_div_assoc]
          _ ≤ coarseOctahedralGlueballVarianceConst N r_half / β ^ 2 :=
                div_le_div_of_nonneg_right hkey_oct (sq_nonneg β)
      have hvar_lo : c_oct_half * β ^ (-(15 : ℝ) / 8) ≤
          weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) :=
        le_trans hkey_div hm48.2.1.2.2.2.1
      have hβ2_var :
          c_oct_half * β ^ ((1 : ℝ) / 8) ≤
            β ^ 2 * weightedVariance wk (zeroSliceOctahedralScalarPlaquette (N := N) y) := by
        have hm := mul_le_mul_of_nonneg_left hm48.2.1.2.2.2.1 (sq_nonneg β)
        rw [mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hβ_pos))] at hm
        exact le_trans hkey_oct hm
      exact ⟨hvar_lo, hβ2_var, fun {τ} hτ1 hτ_hi =>
        le_trans hkey_div (hm48.2.1.2.2.1 hτ1 hτ_hi)⟩
    have hm49_zm :=
      (coarseZeroMomentumGlueball_spatialSusceptibility_and_volumeUniform_contraction (N := N)).2.2
        hN r_half heven hM2_half hthresh_rh hlogLs
    dsimp only at hm49_zm
    rcases hm49_zm.2.2.2.1 hr_ge1 with ⟨hzm_var_raw, hzm_susc_raw⟩
    have hkey_zm :
        c_zm_half * β ^ ((1 : ℝ) / 8) ≤
          ((2 : ℝ) ^ r_half) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2)) := by
      rw [h2r_cast]
      have hfac_pos : 0 ≤ ((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2) :=
        div_nonneg (le_of_lt hN21_pos) (by positivity)
      calc c_zm_half * β ^ ((1 : ℝ) / 8)
          = ((1 / (2 * K_uv ^ ((1 : ℝ) / 8))) * β ^ ((1 : ℝ) / 8)) *
              (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2)) := by
                dsimp only [c_zm_half]
                field_simp [ne_of_gt hNr_pos, ne_of_gt hK8_pos]
                ring
        _ ≤ ((2 ^ r_half : ℕ) : ℝ) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right (le_of_lt h2rh_gt) hfac_pos
    have hzm_rhs_eq :
        ((2 : ℝ) ^ r_half) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) =
          (((2 : ℝ) ^ r_half) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2))) / β ^ 2 := by
      field_simp [ne_of_gt hNr_pos, ne_of_gt (sq_pos_of_pos hβ_pos)]
    have hkey_zm_div :
        c_zm_half * β ^ (-(15 : ℝ) / 8) ≤
          ((2 : ℝ) ^ r_half) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2 * β ^ 2)) := by
      rw [hzm_rhs_eq]
      calc c_zm_half * β ^ (-(15 : ℝ) / 8)
          = (c_zm_half * β ^ ((1 : ℝ) / 8)) / β ^ 2 := by
              rw [← hpow_158, mul_div_assoc]
        _ ≤ (((2 : ℝ) ^ r_half) * (((N : ℝ) ^ 2 - 1) / (1296 * (N : ℝ) ^ 2))) / β ^ 2 :=
              div_le_div_of_nonneg_right hkey_zm (sq_nonneg β)
    have hzm_var : c_zm_half * β ^ (-(15 : ℝ) / 8) ≤ weightedVariance wk O_zm :=
      le_trans hkey_zm_div hzm_var_raw
    have hzm_susc : c_zm_half * β ^ (-(15 : ℝ) / 8) ≤ coarseTemporalSusceptibility wk O_zm :=
      le_trans hkey_zm_div hzm_susc_raw
    have hβ2_zm_var : c_zm_half * β ^ ((1 : ℝ) / 8) ≤ β ^ 2 * weightedVariance wk O_zm := by
      have hm := mul_le_mul_of_nonneg_left hzm_var_raw (sq_nonneg β)
      rw [hzm_rhs_eq, mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hβ_pos))] at hm
      exact le_trans hkey_zm hm
    have hβ2_zm_susc :
        c_zm_half * β ^ ((1 : ℝ) / 8) ≤ β ^ 2 * coarseTemporalSusceptibility wk O_zm := by
      have hm := mul_le_mul_of_nonneg_left hzm_susc_raw (sq_nonneg β)
      rw [hzm_rhs_eq, mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hβ_pos))] at hm
      exact le_trans hkey_zm hm
    exact ⟨huv_pack, hoct_part, hzm_var, hzm_susc, hβ2_zm_var, hβ2_zm_susc⟩

/-! ## Section 2: Non-Abelian 3D Cylinder-Wall Wilson-Loop Curvature Bound, `4^k`-Sharpened
`N²`-Cancelled `O_N(64^k / β²)` Single-Step `L²(μ_β)` Loop Smoothness, Exact Coarse Temporal
Dirichlet Identity, and Dyadic Subdivision Survival Sandwich -/

private theorem sq_sum_le_card_mul_sum_sq_m51 {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hdiff :
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
        2 * (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i : ι,
        (∑ j ∈ s, (f i - f j) ^ 2) =
          (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i
      have hpt : ∀ j : ι, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 :=
        fun j => by ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    have h2 : (∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j) = 2 * (∑ i ∈ s, f i) ^ 2 := by
      have hf : ∀ x : ι, 2 * f x * (∑ j ∈ s, f j) = f x * (2 * ∑ j ∈ s, f j) := fun _ => by ring
      simp_rw [hf, ← Finset.sum_mul]
      ring
    rw [h2]
    ring
  linarith

private theorem frobNormSq_nonneg_m51 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem frobNormSq_neg_m51 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (-A) = frobNormSq A := by
  unfold frobNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

private theorem continuous_const_mul_fn_m51
    {X : Type*} [TopologicalSpace X] (c : ℝ) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x : X => c * f x) :=
  continuous_const.mul hf

private theorem continuous_add_fn_m51
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x + g x) :=
  continuous_add.comp (hf.prodMk hg)

private theorem continuous_sub_fn_m51
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x - g x) :=
  continuous_sub.comp (hf.prodMk hg)

private theorem continuous_mul_fn_m51
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x * g x) :=
  continuous_mul.comp (hf.prodMk hg)

private theorem continuous_sq_fn_m51
    {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x : X => (f x) ^ 2) :=
  hf.pow 2

private theorem frobNormSq_sum_le_card_mul_m51 {N : ℕ} {ι : Type} (s : Finset ι)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (∑ k ∈ s, A k) ≤ (s.card : ℝ) * ∑ k ∈ s, frobNormSq (A k) := by
  unfold frobNormSq
  have hentry : ∀ (i j : Fin N),
      ‖(∑ k ∈ s, A k) i j‖ ^ 2 ≤ (s.card : ℝ) * ∑ k ∈ s, ‖A k i j‖ ^ 2 := by
    intro i j
    have happ : (∑ k ∈ s, A k) i j = ∑ k ∈ s, A k i j :=
      (congrFun (Finset.sum_apply i s A) j).trans (Finset.sum_apply j s (fun k => A k i))
    rw [happ]
    have htr : ‖∑ k ∈ s, A k i j‖ ≤ ∑ k ∈ s, ‖A k i j‖ := norm_sum_le s (fun k => A k i j)
    have hsq : ‖∑ k ∈ s, A k i j‖ ^ 2 ≤ (∑ k ∈ s, ‖A k i j‖) ^ 2 := by
      have hnn := norm_nonneg (∑ k ∈ s, A k i j)
      nlinarith
    exact le_trans hsq (sq_sum_le_card_mul_sum_sq_m51 s (fun k => ‖A k i j‖))
  calc (∑ i : Fin N, ∑ j : Fin N, ‖(∑ k ∈ s, A k) i j‖ ^ 2)
      ≤ ∑ i : Fin N, ∑ j : Fin N, ((s.card : ℝ) * ∑ k ∈ s, ‖A k i j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (s.card : ℝ) * ∑ i : Fin N, ∑ j : Fin N, ∑ k ∈ s, ‖A k i j‖ ^ 2 := by
        simp_rw [← Finset.mul_sum]
    _ = (s.card : ℝ) * ∑ k ∈ s, ∑ i : Fin N, ∑ j : Fin N, ‖A k i j‖ ^ 2 := by
        congr 1
        have hswap1 :
            (∑ i : Fin N, ∑ j : Fin N, ∑ k ∈ s, ‖A k i j‖ ^ 2) =
              ∑ i : Fin N, ∑ k ∈ s, ∑ j : Fin N, ‖A k i j‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
        rw [hswap1, Finset.sum_comm]

private theorem frobNormSq_sun_mul_left_m51 {N : ℕ} (g : SUN N)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (g.1 * M) = frobNormSq M :=
  frobNormSq_unitary_mul_left (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1 M

private theorem frobNormSq_sun_mul_right_m51 {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℂ) (g : SUN N) :
    frobNormSq (M * g.1) = frobNormSq M :=
  frobNormSq_mul_unitary_right M (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1

private theorem frobNormSq_sun_inv_diff_m51 {N : ℕ} (g₁ g₂ : SUN N) :
    frobNormSq ((g₁⁻¹).1 - (g₂⁻¹).1) = frobNormSq (g₁.1 - g₂.1) := by
  have h1 : (g₁⁻¹).1 * g₁.1 = 1 := by
    change (g₁⁻¹ * g₁).1 = (1 : SUN N).1
    rw [inv_mul_cancel]
  have h2 : g₂.1 * (g₂⁻¹).1 = 1 := by
    change (g₂ * g₂⁻¹).1 = (1 : SUN N).1
    rw [mul_inv_cancel]
  have hid : (g₁⁻¹).1 - (g₂⁻¹).1 = (g₁⁻¹).1 * (-(g₁.1 - g₂.1)) * (g₂⁻¹).1 := by
    symm
    calc (g₁⁻¹).1 * (-(g₁.1 - g₂.1)) * (g₂⁻¹).1
        = ((g₁⁻¹).1 * g₁.1) * (-(g₂⁻¹).1) + (g₁⁻¹).1 * (g₂.1 * (g₂⁻¹).1) := by
            noncomm_ring
      _ = 1 * (-(g₂⁻¹).1) + (g₁⁻¹).1 * 1 := by rw [h1, h2]
      _ = (g₁⁻¹).1 - (g₂⁻¹).1 := by noncomm_ring
  rw [hid, frobNormSq_sun_mul_right_m51 _ (g₂⁻¹),
    frobNormSq_sun_mul_left_m51 (g₁⁻¹), frobNormSq_neg_m51]

private theorem frobNormSq_sun_conj_sub_one_m51 {N : ℕ} (g w : SUN N) :
    frobNormSq ((g * w * g⁻¹).1 - 1) = frobNormSq (w.1 - 1) := by
  have hgg : g.1 * (g⁻¹).1 = 1 := by
    change (g * g⁻¹).1 = (1 : SUN N).1
    rw [mul_inv_cancel]
  have hid : (g * w * g⁻¹).1 - 1 = g.1 * (w.1 - 1) * (g⁻¹).1 := by
    change g.1 * w.1 * (g⁻¹).1 - 1 = g.1 * (w.1 - 1) * (g⁻¹).1
    calc g.1 * w.1 * (g⁻¹).1 - 1
        = g.1 * w.1 * (g⁻¹).1 - g.1 * (g⁻¹).1 := by rw [hgg]
      _ = g.1 * (w.1 - 1) * (g⁻¹).1 := by noncomm_ring
  rw [hid, frobNormSq_sun_mul_right_m51 _ (g⁻¹), frobNormSq_sun_mul_left_m51 g]

private theorem frobNormSq_diff_sq_le_m51 {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    (frobNormSq X - frobNormSq Y) ^ 2 ≤
      2 * (frobNormSq X + frobNormSq Y) * frobNormSq (X - Y) := by
  let u : Fin N × Fin N → ℝ := fun p => ‖X p.1 p.2‖ + ‖Y p.1 p.2‖
  let v : Fin N × Fin N → ℝ := fun p => ‖(X - Y) p.1 p.2‖
  have habs_le :
      |frobNormSq X - frobNormSq Y| ≤ ∑ p : Fin N × Fin N, u p * v p := by
    have hdiff :
        frobNormSq X - frobNormSq Y =
          ∑ p : Fin N × Fin N, (‖X p.1 p.2‖ ^ 2 - ‖Y p.1 p.2‖ ^ 2) := by
      unfold frobNormSq
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_sub_distrib]
    rw [hdiff]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
    have hfac : |‖X p.1 p.2‖ ^ 2 - ‖Y p.1 p.2‖ ^ 2| =
        |‖X p.1 p.2‖ - ‖Y p.1 p.2‖| * (‖X p.1 p.2‖ + ‖Y p.1 p.2‖) := by
      have h1 : ‖X p.1 p.2‖ ^ 2 - ‖Y p.1 p.2‖ ^ 2 =
          (‖X p.1 p.2‖ - ‖Y p.1 p.2‖) * (‖X p.1 p.2‖ + ‖Y p.1 p.2‖) := by ring
      rw [h1, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [hfac, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hsub_entry : (X - Y) p.1 p.2 = X p.1 p.2 - Y p.1 p.2 := rfl
    dsimp only [v]
    rw [hsub_entry]
    exact abs_norm_sub_norm_le (X p.1 p.2) (Y p.1 p.2)
  have hsq_le :
      (frobNormSq X - frobNormSq Y) ^ 2 ≤ (∑ p : Fin N × Fin N, u p * v p) ^ 2 := by
    have hnn := abs_nonneg (frobNormSq X - frobNormSq Y)
    have h1 : (frobNormSq X - frobNormSq Y) ^ 2 = |frobNormSq X - frobNormSq Y| ^ 2 :=
      (sq_abs _).symm
    rw [h1]
    nlinarith
  have hcs :
      (∑ p : Fin N × Fin N, u p * v p) ^ 2 ≤
        (∑ p : Fin N × Fin N, (u p) ^ 2) * (∑ p : Fin N × Fin N, (v p) ^ 2) := by
    have hlag :
        0 ≤ ∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N, (u p * v q - u q * v p) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp :
        (∑ p : Fin N × Fin N, ∑ q : Fin N × Fin N, (u p * v q - u q * v p) ^ 2) =
          2 * (∑ p : Fin N × Fin N, (u p) ^ 2) * (∑ q : Fin N × Fin N, (v q) ^ 2) -
            2 * (∑ p : Fin N × Fin N, u p * v p) ^ 2 := by
      have hinner : ∀ p : Fin N × Fin N,
          (∑ q : Fin N × Fin N, (u p * v q - u q * v p) ^ 2) =
            (u p) ^ 2 * (∑ q : Fin N × Fin N, (v q) ^ 2) -
              (2 * u p * v p) * (∑ q : Fin N × Fin N, u q * v q) +
              (v p) ^ 2 * (∑ q : Fin N × Fin N, (u q) ^ 2) := by
        intro p
        have hpt : ∀ q : Fin N × Fin N,
            (u p * v q - u q * v p) ^ 2 =
              (u p) ^ 2 * (v q) ^ 2 - (2 * u p * v p) * (u q * v q) + (v p) ^ 2 * (u q) ^ 2 :=
          fun _ => by ring
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      have hmid : (∑ x : Fin N × Fin N, 2 * u x * v x) = 2 * ∑ x : Fin N × Fin N, u x * v x := by
        have hf : ∀ x : Fin N × Fin N, 2 * u x * v x = 2 * (u x * v x) := fun _ => by ring
        simp_rw [hf, ← Finset.mul_sum]
      rw [hmid]
      ring
    linarith
  have hu_le :
      (∑ p : Fin N × Fin N, (u p) ^ 2) ≤ 2 * (frobNormSq X + frobNormSq Y) := by
    have hpt : ∀ p : Fin N × Fin N,
        (u p) ^ 2 ≤ 2 * (‖X p.1 p.2‖ ^ 2 + ‖Y p.1 p.2‖ ^ 2) := fun p => by
      dsimp only [u]
      nlinarith [sq_nonneg (‖X p.1 p.2‖ - ‖Y p.1 p.2‖)]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N × Fin N)))
      fun p _ => hpt p
    have hrhs :
        (∑ p : Fin N × Fin N, 2 * (‖X p.1 p.2‖ ^ 2 + ‖Y p.1 p.2‖ ^ 2)) =
          2 * (frobNormSq X + frobNormSq Y) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      rfl
    rwa [hrhs] at hsum
  have hv_eq : (∑ p : Fin N × Fin N, (v p) ^ 2) = frobNormSq (X - Y) :=
    Fintype.sum_prod_type _
  rw [hv_eq] at hcs
  calc (frobNormSq X - frobNormSq Y) ^ 2
      ≤ (∑ p : Fin N × Fin N, (u p) ^ 2) * frobNormSq (X - Y) := le_trans hsq_le hcs
    _ ≤ 2 * (frobNormSq X + frobNormSq Y) * frobNormSq (X - Y) :=
        mul_le_mul_of_nonneg_right hu_le (frobNormSq_nonneg_m51 (X - Y))

/-- Non-Abelian parallel-transport wall telescope along `m` steps in direction `ν` transversely
transported by 1 step in direction `μ` (`μ < ν`): covers both 3D temporal-spatial cylinder walls
(`μ = 0 < ρ`) and 2D spatial rectangular strips (`0 < μ < ν`). -/
private theorem lineHolonomy_parallelTransport_frobNormSq_le_m51
    {N : ℕ} {L : Fin 4 → ℕ}
    (z : Site4D L) {μ ν : Fin 4} (hμν : μ < ν) (m : ℕ) (U : GaugeConfig N L) :
    frobNormSq
        ((U (z, μ) * lineHolonomy (shiftSite z μ) ν m U *
            (U (shiftSiteN z ν m, μ))⁻¹).1 -
          (lineHolonomy z ν m U).1) ≤
      (m : ℝ) *
        ∑ j ∈ Finset.range m,
          frobNormSq ((plaquetteHolonomy U ⟨(shiftSiteN z ν j, (μ, ν)), hμν⟩).1 - 1) := by
  let B : ℕ → SUN N := fun k => lineHolonomy z ν k U
  let T : ℕ → SUN N := fun k =>
    U (z, μ) * lineHolonomy (shiftSite z μ) ν k U * (U (shiftSiteN z ν k, μ))⁻¹
  let P : ℕ → SUN N := fun j => plaquetteHolonomy U ⟨(shiftSiteN z ν j, (μ, ν)), hμν⟩
  let S : ℕ → SUN N := fun k => T k * (B k)⁻¹ * B m
  have hS0 : S 0 = B m := by
    dsimp only [S, T, B, lineHolonomy, shiftSiteN]
    group
  have hSm : S m = T m := by
    dsimp only [S]
    group
  have hstep : ∀ j : ℕ,
      (S (j + 1)).1 - (S j).1 =
        (T j).1 * ((P j).1 - 1) * ((B j)⁻¹ * B m).1 := by
    intro j
    have hcomm_j : shiftSiteN (shiftSite z μ) ν j = shiftSite (shiftSiteN z ν j) μ :=
      shiftSiteN_comm z μ ν 1 j
    have hT_succ : T (j + 1) = T j * P j * U (shiftSiteN z ν j, ν) := by
      dsimp only [T, P, lineHolonomy, plaquetteHolonomy]
      rw [hcomm_j]
      change U (z, μ) *
          (lineHolonomy (shiftSite z μ) ν j U * U (shiftSite (shiftSiteN z ν j) μ, ν)) *
          (U (shiftSite (shiftSiteN z ν j) ν, μ))⁻¹ =
        (U (z, μ) * lineHolonomy (shiftSite z μ) ν j U * (U (shiftSiteN z ν j, μ))⁻¹) *
          (U (shiftSiteN z ν j, μ) * U (shiftSite (shiftSiteN z ν j) μ, ν) *
            (U (shiftSite (shiftSiteN z ν j) ν, μ))⁻¹ * (U (shiftSiteN z ν j, ν))⁻¹) *
          U (shiftSiteN z ν j, ν)
      group
    have hS_succ : S (j + 1) = T j * P j * ((B j)⁻¹ * B m) := by
      dsimp only [S]
      rw [hT_succ]
      change T j * P j * U (shiftSiteN z ν j, ν) *
          (B j * U (shiftSiteN z ν j, ν))⁻¹ * B m =
        T j * P j * ((B j)⁻¹ * B m)
      group
    rw [hS_succ]
    dsimp only [S]
    change ((T j).1 * (P j).1) * (((B j)⁻¹).1 * (B m).1) -
        ((T j).1 * ((B j)⁻¹).1) * (B m).1 =
      ((T j).1 * ((P j).1 - 1)) * (((B j)⁻¹).1 * (B m).1)
    noncomm_ring
  have htel :
      (T m).1 - (B m).1 =
        ∑ j ∈ Finset.range m, (T j).1 * ((P j).1 - 1) * ((B j)⁻¹ * B m).1 := by
    have hsub := Finset.sum_range_sub (fun k => (S k).1) m
    rw [hSm, hS0] at hsub
    rw [← hsub]
    exact Finset.sum_congr rfl fun j _ => hstep j
  change frobNormSq ((T m).1 - (B m).1) ≤ _
  rw [htel]
  have hsum_le := frobNormSq_sum_le_card_mul_m51 (Finset.range m)
    (fun j => (T j).1 * ((P j).1 - 1) * ((B j)⁻¹ * B m).1)
  rw [Finset.card_range] at hsum_le
  refine le_trans hsum_le (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg m))
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [frobNormSq_sun_mul_right_m51 _ ((B j)⁻¹ * B m),
    frobNormSq_sun_mul_left_m51 (T j)]

/-- Non-Abelian 2D `R × S` rectangular Stokes bound (`μ < ν`) bounding
`frobNormSq ((planarRectLoopHolonomy x₀ μ ν R S U).1 - 1)` by `R · S` times the sum of its `R · S`
interior elementary plaquette Frobenius defects. -/
private theorem planarRectLoopHolonomy_stokes_frobNormSq_le_m51
    {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ < ν) (R S : ℕ) (U : GaugeConfig N L) :
    frobNormSq ((planarRectLoopHolonomy x₀ μ ν R S U).1 - 1) ≤
      ((R * S : ℕ) : ℝ) *
        ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range S,
          frobNormSq
            ((plaquetteHolonomy U
                ⟨(shiftSiteN (shiftSiteN x₀ μ i) ν j, (μ, ν)), hμν⟩).1 - 1) := by
  let W : ℕ → SUN N := fun r => planarRectLoopHolonomy x₀ μ ν r S U
  let Strip : ℕ → SUN N := fun i =>
    let z := shiftSiteN x₀ μ i
    U (z, μ) * lineHolonomy (shiftSite z μ) ν S U *
      (U (shiftSiteN z ν S, μ))⁻¹ * (lineHolonomy z ν S U)⁻¹
  let A : ℕ → SUN N := fun i => lineHolonomy x₀ μ i U
  have hW0 : W 0 = 1 := by
    dsimp only [W, planarRectLoopHolonomy, lineHolonomy, shiftSiteN]
    group
  have hW_succ : ∀ i : ℕ,
      (W (i + 1)).1 - (W i).1 =
        (A i).1 * ((Strip i).1 - 1) * ((A i)⁻¹ * W i).1 := by
    intro i
    have hcomm : shiftSiteN (shiftSiteN x₀ ν S) μ i = shiftSiteN (shiftSiteN x₀ μ i) ν S :=
      shiftSiteN_comm x₀ ν μ S i
    have hgrp : W (i + 1) = A i * Strip i * ((A i)⁻¹ * W i) := by
      dsimp only [W, Strip, A, planarRectLoopHolonomy, lineHolonomy]
      change (lineHolonomy x₀ μ i U * U (shiftSiteN x₀ μ i, μ)) *
          lineHolonomy (shiftSite (shiftSiteN x₀ μ i) μ) ν S U *
          (lineHolonomy (shiftSiteN x₀ ν S) μ i U *
            U (shiftSiteN (shiftSiteN x₀ ν S) μ i, μ))⁻¹ *
          (lineHolonomy x₀ ν S U)⁻¹ =
        lineHolonomy x₀ μ i U *
          (U (shiftSiteN x₀ μ i, μ) *
            lineHolonomy (shiftSite (shiftSiteN x₀ μ i) μ) ν S U *
            (U (shiftSiteN (shiftSiteN x₀ μ i) ν S, μ))⁻¹ *
            (lineHolonomy (shiftSiteN x₀ μ i) ν S U)⁻¹) *
          ((lineHolonomy x₀ μ i U)⁻¹ *
            (lineHolonomy x₀ μ i U *
              lineHolonomy (shiftSiteN x₀ μ i) ν S U *
              (lineHolonomy (shiftSiteN x₀ ν S) μ i U)⁻¹ *
              (lineHolonomy x₀ ν S U)⁻¹))
      rw [hcomm]
      group
    rw [hgrp]
    change (A i).1 * (Strip i).1 * ((A i)⁻¹ * W i).1 - (W i).1 =
      (A i).1 * ((Strip i).1 - 1) * ((A i)⁻¹ * W i).1
    have hAA : (A i).1 * ((A i)⁻¹ * W i).1 = (W i).1 := by
      change (A i * ((A i)⁻¹ * W i)).1 = (W i).1
      congr 1; group
    calc (A i).1 * (Strip i).1 * ((A i)⁻¹ * W i).1 - (W i).1
        = (A i).1 * (Strip i).1 * ((A i)⁻¹ * W i).1 - (A i).1 * ((A i)⁻¹ * W i).1 := by
            rw [hAA]
      _ = (A i).1 * ((Strip i).1 - 1) * ((A i)⁻¹ * W i).1 := by noncomm_ring
  have htel :
      (W R).1 - 1 =
        ∑ i ∈ Finset.range R, (A i).1 * ((Strip i).1 - 1) * ((A i)⁻¹ * W i).1 := by
    have hsub := Finset.sum_range_sub (fun i => (W i).1) R
    rw [hW0] at hsub
    exact hsub.symm.trans (Finset.sum_congr rfl fun i _ => hW_succ i)
  change frobNormSq ((W R).1 - 1) ≤ _
  rw [htel]
  have hsum_R := frobNormSq_sum_le_card_mul_m51 (Finset.range R)
    (fun i => (A i).1 * ((Strip i).1 - 1) * ((A i)⁻¹ * W i).1)
  rw [Finset.card_range] at hsum_R
  have hstrip_le : ∀ i : ℕ,
      frobNormSq ((A i).1 * ((Strip i).1 - 1) * ((A i)⁻¹ * W i).1) ≤
        (S : ℝ) * ∑ j ∈ Finset.range S,
          frobNormSq
            ((plaquetteHolonomy U
                ⟨(shiftSiteN (shiftSiteN x₀ μ i) ν j, (μ, ν)), hμν⟩).1 - 1) := by
    intro i
    rw [frobNormSq_sun_mul_right_m51 _ ((A i)⁻¹ * W i),
      frobNormSq_sun_mul_left_m51 (A i)]
    let z := shiftSiteN x₀ μ i
    have hid :
        (Strip i).1 - 1 =
          ((U (z, μ) * lineHolonomy (shiftSite z μ) ν S U * (U (shiftSiteN z ν S, μ))⁻¹).1 -
              (lineHolonomy z ν S U).1) *
            ((lineHolonomy z ν S U)⁻¹).1 := by
      have hBB : (lineHolonomy z ν S U).1 * ((lineHolonomy z ν S U)⁻¹).1 = 1 := by
        change (lineHolonomy z ν S U * (lineHolonomy z ν S U)⁻¹).1 = (1 : SUN N).1
        rw [mul_inv_cancel]
      change (U (z, μ) * lineHolonomy (shiftSite z μ) ν S U *
          (U (shiftSiteN z ν S, μ))⁻¹).1 * ((lineHolonomy z ν S U)⁻¹).1 - 1 = _
      calc (U (z, μ) * lineHolonomy (shiftSite z μ) ν S U *
              (U (shiftSiteN z ν S, μ))⁻¹).1 * ((lineHolonomy z ν S U)⁻¹).1 - 1
          = (U (z, μ) * lineHolonomy (shiftSite z μ) ν S U *
              (U (shiftSiteN z ν S, μ))⁻¹).1 * ((lineHolonomy z ν S U)⁻¹).1 -
              (lineHolonomy z ν S U).1 * ((lineHolonomy z ν S U)⁻¹).1 := by rw [hBB]
        _ = ((U (z, μ) * lineHolonomy (shiftSite z μ) ν S U * (U (shiftSiteN z ν S, μ))⁻¹).1 -
              (lineHolonomy z ν S U).1) *
            ((lineHolonomy z ν S U)⁻¹).1 := by noncomm_ring
    rw [hid, frobNormSq_sun_mul_right_m51 _ ((lineHolonomy z ν S U)⁻¹)]
    exact lineHolonomy_parallelTransport_frobNormSq_le_m51 z hμν S U
  calc frobNormSq (∑ i ∈ Finset.range R, (A i).1 * ((Strip i).1 - 1) * ((A i)⁻¹ * W i).1)
      ≤ (R : ℝ) *
          ∑ i ∈ Finset.range R,
            frobNormSq ((A i).1 * ((Strip i).1 - 1) * ((A i)⁻¹ * W i).1) := hsum_R
    _ ≤ (R : ℝ) *
          ∑ i ∈ Finset.range R,
            ((S : ℝ) * ∑ j ∈ Finset.range S,
              frobNormSq
                ((plaquetteHolonomy U
                    ⟨(shiftSiteN (shiftSiteN x₀ μ i) ν j, (μ, ν)), hμν⟩).1 - 1)) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => hstrip_le i) (Nat.cast_nonneg R)
    _ = ((R * S : ℕ) : ℝ) *
          ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range S,
            frobNormSq
              ((plaquetteHolonomy U
                  ⟨(shiftSiteN (shiftSiteN x₀ μ i) ν j, (μ, ν)), hμν⟩).1 - 1) := by
        rw [← Finset.mul_sum, Nat.cast_mul, mul_assoc]

private theorem frobNormSq_four_sun_mul_diff_le_m51 {N : ℕ}
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : SUN N) :
    frobNormSq ((a₁ * a₂ * a₃ * a₄).1 - (b₁ * b₂ * b₃ * b₄).1) ≤
      4 * (frobNormSq (a₁.1 - b₁.1) + frobNormSq (a₂.1 - b₂.1) +
        frobNormSq (a₃.1 - b₃.1) + frobNormSq (a₄.1 - b₄.1)) := by
  let D : Fin 4 → Matrix (Fin N) (Fin N) ℂ := fun k =>
    if k = 0 then (a₁.1 - b₁.1) * (a₂ * a₃ * a₄).1
    else if k = 1 then b₁.1 * (a₂.1 - b₂.1) * (a₃ * a₄).1
    else if k = 2 then (b₁ * b₂).1 * (a₃.1 - b₃.1) * a₄.1
    else (b₁ * b₂ * b₃).1 * (a₄.1 - b₄.1)
  have hD0 : D 0 = (a₁.1 - b₁.1) * (a₂ * a₃ * a₄).1 := rfl
  have hD1 : D 1 = b₁.1 * (a₂.1 - b₂.1) * (a₃ * a₄).1 := rfl
  have hD2 : D 2 = (b₁ * b₂).1 * (a₃.1 - b₃.1) * a₄.1 := rfl
  have hD3 : D 3 = (b₁ * b₂ * b₃).1 * (a₄.1 - b₄.1) := rfl
  have htel : (a₁ * a₂ * a₃ * a₄).1 - (b₁ * b₂ * b₃ * b₄).1 = ∑ k : Fin 4, D k := by
    rw [Fin.sum_univ_four, hD0, hD1, hD2, hD3]
    change a₁.1 * a₂.1 * a₃.1 * a₄.1 - b₁.1 * b₂.1 * b₃.1 * b₄.1 =
      (a₁.1 - b₁.1) * (a₂.1 * a₃.1 * a₄.1) +
        b₁.1 * (a₂.1 - b₂.1) * (a₃.1 * a₄.1) +
        (b₁.1 * b₂.1) * (a₃.1 - b₃.1) * a₄.1 +
        (b₁.1 * b₂.1 * b₃.1) * (a₄.1 - b₄.1)
    noncomm_ring
  rw [htel]
  have hle := frobNormSq_sum_le_card_mul_m51 (Finset.univ : Finset (Fin 4)) D
  have hc : ((Finset.univ : Finset (Fin 4)).card : ℝ) = 4 := by simp
  rw [hc, Fin.sum_univ_four (fun k => frobNormSq (D k)), hD0, hD1, hD2, hD3] at hle
  rw [frobNormSq_sun_mul_right_m51 _ (a₂ * a₃ * a₄),
    frobNormSq_sun_mul_right_m51 _ (a₃ * a₄), frobNormSq_sun_mul_left_m51 b₁,
    frobNormSq_sun_mul_right_m51 _ a₄, frobNormSq_sun_mul_left_m51 (b₁ * b₂),
    frobNormSq_sun_mul_left_m51 (b₁ * b₂ * b₃)] at hle
  exact hle

/-- Non-Abelian 4-wall 3D cylinder-wall holonomy bound comparing
`U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U * (U (x₀, 0))⁻¹` against
`planarRectLoopHolonomy x₀ μ ν R S U` (`μ ≠ 0, ν ≠ 0`) exclusively along the `2 (R + S)`
temporal-spatial cylinder-wall plaquettes `temporalWallPlaquette`. -/
private theorem planarRectLoopHolonomy_cylinderWall_frobNormSq_le_m51
    {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0)
    (R S : ℕ) (U : GaugeConfig N L) :
    frobNormSq
        ((U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U *
            (U (x₀, 0))⁻¹).1 -
          (planarRectLoopHolonomy x₀ μ ν R S U).1) ≤
      4 *
        ((R : ℝ) *
            (∑ i ∈ Finset.range R,
              frobNormSq
                ((plaquetteHolonomy U (temporalWallPlaquette (shiftSiteN x₀ μ i) μ hμ)).1 - 1)) +
          (S : ℝ) *
            (∑ j ∈ Finset.range S,
              frobNormSq
                ((plaquetteHolonomy U
                    (temporalWallPlaquette (shiftSiteN (shiftSiteN x₀ μ R) ν j) ν hν)).1 - 1)) +
          (R : ℝ) *
            (∑ i ∈ Finset.range R,
              frobNormSq
                ((plaquetteHolonomy U
                    (temporalWallPlaquette (shiftSiteN (shiftSiteN x₀ ν S) μ i) μ hμ)).1 - 1)) +
          (S : ℝ) *
            (∑ j ∈ Finset.range S,
              frobNormSq
                ((plaquetteHolonomy U (temporalWallPlaquette (shiftSiteN x₀ ν j) ν hν)).1 - 1))) := by
  have hμ0 : (0 : Fin 4) < μ := Nat.pos_of_ne_zero (fun h0 => hμ (Fin.ext h0))
  have hν0 : (0 : Fin 4) < ν := Nat.pos_of_ne_zero (fun h0 => hν (Fin.ext h0))
  let x₁ := shiftSiteN x₀ μ R
  let x₂ := shiftSiteN x₀ ν S
  let x₃ := shiftSiteN x₁ ν S
  have hx₃_eq : shiftSiteN x₂ μ R = x₃ := shiftSiteN_comm x₀ ν μ S R
  have hsh₁ : shiftSiteN (shiftSite x₀ 0) μ R = shiftSite x₁ 0 := shiftSiteN_comm x₀ 0 μ 1 R
  have hsh₂ : shiftSiteN (shiftSite x₀ 0) ν S = shiftSite x₂ 0 := shiftSiteN_comm x₀ 0 ν 1 S
  let T₁ : SUN N := U (x₀, 0) * lineHolonomy (shiftSite x₀ 0) μ R U * (U (x₁, 0))⁻¹
  let T₂ : SUN N := U (x₁, 0) * lineHolonomy (shiftSite x₁ 0) ν S U * (U (x₃, 0))⁻¹
  let T₃ : SUN N := U (x₂, 0) * lineHolonomy (shiftSite x₂ 0) μ R U * (U (x₃, 0))⁻¹
  let T₄ : SUN N := U (x₀, 0) * lineHolonomy (shiftSite x₀ 0) ν S U * (U (x₂, 0))⁻¹
  let E₁ : SUN N := lineHolonomy x₀ μ R U
  let E₂ : SUN N := lineHolonomy x₁ ν S U
  let E₃ : SUN N := lineHolonomy x₂ μ R U
  let E₄ : SUN N := lineHolonomy x₀ ν S U
  have hconj :
      U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U * (U (x₀, 0))⁻¹ =
        T₁ * T₂ * T₃⁻¹ * T₄⁻¹ := by
    unfold planarRectLoopHolonomy
    rw [hsh₁, hsh₂]
    dsimp only [T₁, T₂, T₃, T₄]
    group
  have hbase : planarRectLoopHolonomy x₀ μ ν R S U = E₁ * E₂ * E₃⁻¹ * E₄⁻¹ := rfl
  rw [hconj, hbase]
  have h4 := frobNormSq_four_sun_mul_diff_le_m51 T₁ T₂ (T₃⁻¹) (T₄⁻¹) E₁ E₂ (E₃⁻¹) (E₄⁻¹)
  rw [frobNormSq_sun_inv_diff_m51 T₃ E₃, frobNormSq_sun_inv_diff_m51 T₄ E₄] at h4
  have hw1 : frobNormSq (T₁.1 - E₁.1) ≤
      (R : ℝ) * ∑ i ∈ Finset.range R,
        frobNormSq ((plaquetteHolonomy U (temporalWallPlaquette (shiftSiteN x₀ μ i) μ hμ)).1 - 1) :=
    lineHolonomy_parallelTransport_frobNormSq_le_m51 x₀ hμ0 R U
  have hw2 : frobNormSq (T₂.1 - E₂.1) ≤
      (S : ℝ) * ∑ j ∈ Finset.range S,
        frobNormSq ((plaquetteHolonomy U (temporalWallPlaquette (shiftSiteN x₁ ν j) ν hν)).1 - 1) :=
    lineHolonomy_parallelTransport_frobNormSq_le_m51 x₁ hν0 S U
  have hw3 : frobNormSq (T₃.1 - E₃.1) ≤
      (R : ℝ) * ∑ i ∈ Finset.range R,
        frobNormSq ((plaquetteHolonomy U (temporalWallPlaquette (shiftSiteN x₂ μ i) μ hμ)).1 - 1) := by
    have h := lineHolonomy_parallelTransport_frobNormSq_le_m51 x₂ hμ0 R U
    rwa [hx₃_eq] at h
  have hw4 : frobNormSq (T₄.1 - E₄.1) ≤
      (S : ℝ) * ∑ j ∈ Finset.range S,
        frobNormSq ((plaquetteHolonomy U (temporalWallPlaquette (shiftSiteN x₀ ν j) ν hν)).1 - 1) :=
    lineHolonomy_parallelTransport_frobNormSq_le_m51 x₀ hν0 S U
  linarith

private theorem lineHolonomy_unitTimeShiftConfig_m51 {N : ℕ} {L : Fin 4 → ℕ}
    (z : Site4D L) (ρ : Fin 4) (m : ℕ) (U : GaugeConfig N L) :
    lineHolonomy z ρ m (timeShiftConfig (1 : ZMod (L 0)) U) =
      lineHolonomy (shiftSite z 0) ρ m U := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [lineHolonomy]
      rw [ih, timeShiftConfig_apply]
      have hsite : timeShiftSite (1 : ZMod (L 0)) (shiftSiteN z ρ m) =
          shiftSiteN (shiftSite z 0) ρ m := by
        change shiftSite (shiftSiteN z ρ m) 0 = shiftSiteN (shiftSite z 0) ρ m
        exact (shiftSiteN_comm z 0 ρ 1 m).symm
      rw [hsite]

private theorem planarRectLoopHolonomy_unitTimeShiftConfig_m51 {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R S : ℕ) (U : GaugeConfig N L) :
    planarRectLoopHolonomy x₀ μ ν R S (timeShiftConfig (1 : ZMod (L 0)) U) =
      planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U := by
  have h1 : shiftSite (shiftSiteN x₀ μ R) 0 = shiftSiteN (shiftSite x₀ 0) μ R :=
    (shiftSiteN_comm x₀ 0 μ 1 R).symm
  have h2 : shiftSite (shiftSiteN x₀ ν S) 0 = shiftSiteN (shiftSite x₀ 0) ν S :=
    (shiftSiteN_comm x₀ 0 ν 1 S).symm
  unfold planarRectLoopHolonomy
  rw [lineHolonomy_unitTimeShiftConfig_m51 x₀ μ R U,
    lineHolonomy_unitTimeShiftConfig_m51 (shiftSiteN x₀ μ R) ν S U,
    lineHolonomy_unitTimeShiftConfig_m51 (shiftSiteN x₀ ν S) μ R U,
    lineHolonomy_unitTimeShiftConfig_m51 x₀ ν S U, h1, h2]

private theorem planarRectWilsonLoopRe_unitTimeShiftConfig_m51 {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R S : ℕ) (U : GaugeConfig N L) :
    planarRectWilsonLoopRe x₀ μ ν R S (timeShiftConfig (1 : ZMod (L 0)) U) =
      planarRectWilsonLoopRe (shiftSite x₀ 0) μ ν R S U := by
  unfold planarRectWilsonLoopRe
  rw [planarRectLoopHolonomy_unitTimeShiftConfig_m51]

private theorem wilsonExpectation_mono_cont_m51 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (β : ℝ) {f g : GaugeConfig N L → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hpt : ∀ U : GaugeConfig N L, f U ≤ g U) :
    wilsonExpectation N L β f ≤ wilsonExpectation N L β g := by
  have hbw : Continuous (boltzmannWeight (N := N) (L := L) β) := continuous_boltzmannWeight β
  unfold wilsonExpectation
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
  exact integral_mono
    ((hf.mul hbw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hg.mul hbw).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun U => mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))

private theorem wilsonExpectation_finset_sum_m51 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {ι : Type*} [DecidableEq ι] (β : ℝ) (s : Finset ι) (f : ι → GaugeConfig N L → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    wilsonExpectation N L β (fun U => ∑ i ∈ s, f i U) =
      ∑ i ∈ s, wilsonExpectation N L β (f i) := by
  induction s using Finset.induction_on with
  | empty =>
      simp [wilsonExpectation]
  | @insert a s ha ih =>
      have hfn : (fun U : GaugeConfig N L => ∑ i ∈ insert a s, f i U) =
          fun U => f a U + ∑ i ∈ s, f i U := by
        funext U; exact Finset.sum_insert ha
      rw [hfn,
        wilsonExpectation_add β
          (hf a (Finset.mem_insert_self a s))
          (continuous_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        Finset.sum_insert ha]

private theorem single_plaquette_frobNormSq_sq_expect_le_m51
    {N : ℕ} (hN : 2 ≤ N)
    {L M_half : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (heven : ∀ α : Fin 4, L α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (p : Plaquette4D L) :
    wilsonExpectation N L β
        (fun U => (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2) ≤
      (288 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
  classical
  have hmom := joint_plaquette_frobNormSq_moment_le hN heven hM2 hβ hlogLs ({p} : Finset _) 2
  simp only [Finset.prod_singleton, Finset.card_singleton, Nat.mul_one, pow_one] at hmom
  have hfac2 : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac2] at hmom
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hrhs :
      (2 * Real.exp (stage1CancelRate N / 6)) * ((12 * (N : ℝ)) / β) ^ 2 =
        (288 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
    field_simp [ne_of_gt hβ_pos]
    ring
  rwa [hrhs] at hmom

private theorem continuous_frobNormSq_plaq_sub_one_m51 {N : ℕ} {L : Fin 4 → ℕ}
    (p : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
  unfold frobNormSq
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hentry : Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1 - 1) i j) := by
    have hmat : Continuous (fun U : GaugeConfig N L => (plaquetteHolonomy U p).1 - 1) :=
      (continuous_plaquetteHolonomy p).subtype_val.sub continuous_const
    exact (continuous_apply j).comp ((continuous_apply i).comp hmat)
  exact hentry.norm.pow 2

private theorem weighted_amgm_m51 {lam Z Y : ℝ} (hlam : 0 < lam) :
    2 * Z * Y ≤ lam * Z ^ 2 + (1 / lam) * Y ^ 2 := by
  have hdiv := div_nonneg (sq_nonneg (lam * Z - Y)) (le_of_lt hlam)
  have hid : (lam * Z - Y) ^ 2 / lam = lam * Z ^ 2 + (1 / lam) * Y ^ 2 - 2 * Z * Y := by
    field_simp [ne_of_gt hlam]
    ring
  linarith

private theorem add_sq_le_two_mul_m51 (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * (b ^ 2 + a ^ 2) := by
  nlinarith [sq_nonneg (a - b)]

private theorem sq_mono_nonneg_mul_m51 {a c s : ℝ} (ha : 0 ≤ a) (hle : a ≤ c * s) :
    a ^ 2 ≤ c ^ 2 * s ^ 2 := by
  have hrhs : 0 ≤ c * s := le_trans ha hle
  nlinarith

private theorem sq_le_64_sum_four_m51 {Y s1 s2 s3 s4 b1 b2 b3 b4 : ℝ}
    (hY0 : 0 ≤ Y) (hcw : Y ≤ 4 * (s1 + s2 + s3 + s4))
    (h1 : s1 ^ 2 ≤ b1) (h2 : s2 ^ 2 ≤ b2) (h3 : s3 ^ 2 ≤ b3) (h4 : s4 ^ 2 ≤ b4) :
    Y ^ 2 ≤ 64 * (((b1 + b2) + b3) + b4) := by
  have h4cs : (s1 + s2 + s3 + s4) ^ 2 ≤ 4 * (s1 ^ 2 + s2 ^ 2 + s3 ^ 2 + s4 ^ 2) := by
    nlinarith [sq_nonneg (s1 - s2), sq_nonneg (s1 - s3), sq_nonneg (s1 - s4),
      sq_nonneg (s2 - s3), sq_nonneg (s2 - s4), sq_nonneg (s3 - s4)]
  have hrhs : 0 ≤ 4 * (s1 + s2 + s3 + s4) := le_trans hY0 hcw
  have hY_sq1 : Y ^ 2 ≤ 16 * (s1 + s2 + s3 + s4) ^ 2 := by nlinarith
  linarith

private theorem trace_re_div_eq_one_sub_frob_m51 {N : ℕ} (hN1 : 1 ≤ N) (g : SUN N) :
    g.1.trace.re / (N : ℝ) = 1 - frobNormSq (g.1 - 1) / (2 * (N : ℝ)) := by
  have h := plaquetteDefect_eq_frobNormSq_div hN1 g
  linarith

private noncomputable def plaqFrobSq2_m51 {N : ℕ} {L : Fin 4 → ℕ}
    (p : Plaquette4D L) (U : GaugeConfig N L) : ℝ :=
  (frobNormSq ((plaquetteHolonomy U p).1 - 1)) ^ 2

private theorem continuous_plaqFrobSq2_m51 {N : ℕ} {L : Fin 4 → ℕ}
    (p : Plaquette4D L) :
    Continuous (plaqFrobSq2_m51 (N := N) p) :=
  continuous_sq_fn_m51 (continuous_frobNormSq_plaq_sub_one_m51 p)

private noncomputable def plaqFrobSq2RangeSum_m51 {N : ℕ} {L : Fin 4 → ℕ}
    (K : ℕ) (P : ℕ → Plaquette4D L) (U : GaugeConfig N L) : ℝ :=
  ∑ i ∈ Finset.range K, plaqFrobSq2_m51 (P i) U

private noncomputable def plaqFrobSq2Range2Sum_m51 {N : ℕ} {L : Fin 4 → ℕ}
    (R S : ℕ) (P : ℕ → ℕ → Plaquette4D L) (U : GaugeConfig N L) : ℝ :=
  ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range S, plaqFrobSq2_m51 (P i j) U

private theorem continuous_plaqFrobSq2RangeSum_m51 {N : ℕ} {L : Fin 4 → ℕ}
    (K : ℕ) (P : ℕ → Plaquette4D L) :
    Continuous (plaqFrobSq2RangeSum_m51 (N := N) K P) := by
  unfold plaqFrobSq2RangeSum_m51
  exact continuous_finsetSum _ fun i _ => continuous_plaqFrobSq2_m51 (P i)

private theorem continuous_plaqFrobSq2Range2Sum_m51 {N : ℕ} {L : Fin 4 → ℕ}
    (R S : ℕ) (P : ℕ → ℕ → Plaquette4D L) :
    Continuous (plaqFrobSq2Range2Sum_m51 (N := N) R S P) := by
  unfold plaqFrobSq2Range2Sum_m51
  exact continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_plaqFrobSq2_m51 (P i j)

private theorem wilsonExpectation_plaqFrobSq2RangeSum_le_m51
    {N : ℕ} (hN : 2 ≤ N)
    {L M_half : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (heven : ∀ α : Fin 4, L α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (K : ℕ) (P : ℕ → Plaquette4D L) :
    wilsonExpectation N L β (plaqFrobSq2RangeSum_m51 K P) ≤
      (K : ℝ) * ((288 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) := by
  unfold plaqFrobSq2RangeSum_m51
  rw [wilsonExpectation_finset_sum_m51 β (Finset.range K)
    (fun i U => plaqFrobSq2_m51 (P i) U)
    (fun i _ => continuous_plaqFrobSq2_m51 (P i))]
  have h1 := Finset.sum_le_sum (s := Finset.range K) fun i _ =>
    single_plaquette_frobNormSq_sq_expect_le_m51 hN heven hM2 hβ hlogLs (P i)
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1

private theorem wilsonExpectation_plaqFrobSq2Range2Sum_le_m51
    {N : ℕ} (hN : 2 ≤ N)
    {L M_half : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (heven : ∀ α : Fin 4, L α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (R S : ℕ) (P : ℕ → ℕ → Plaquette4D L) :
    wilsonExpectation N L β (plaqFrobSq2Range2Sum_m51 R S P) ≤
      ((R * S : ℕ) : ℝ) * ((288 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) := by
  have h1 : plaqFrobSq2Range2Sum_m51 (N := N) R S P =
      fun U => ∑ i ∈ Finset.range R, plaqFrobSq2RangeSum_m51 S (P i) U := rfl
  rw [h1, wilsonExpectation_finset_sum_m51 β (Finset.range R)
    (fun i U => plaqFrobSq2RangeSum_m51 S (P i) U)
    (fun i _ => continuous_plaqFrobSq2RangeSum_m51 S (P i))]
  have houter := Finset.sum_le_sum (s := Finset.range R) fun i _ =>
    wilsonExpectation_plaqFrobSq2RangeSum_le_m51 hN heven hM2 hβ hlogLs S (P i)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at houter
  calc (∑ i ∈ Finset.range R, wilsonExpectation N L β (plaqFrobSq2RangeSum_m51 S (P i)))
      ≤ (R : ℝ) * ((S : ℝ) * ((288 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) / β ^ 2)) :=
        houter
    _ = ((R * S : ℕ) : ℝ) * ((288 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) / β ^ 2) := by
        rw [Nat.cast_mul]; ring

private noncomputable def loopShiftBoundFn_m51
    {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) (hμν : μ < ν)
    (R S : ℕ) (lam : ℝ) (U : GaugeConfig N L) : ℝ :=
  (1 / (4 * (N : ℝ) ^ 2)) *
    (lam *
        ((2 * ((R * S : ℕ) : ℝ) ^ 3) *
          (plaqFrobSq2Range2Sum_m51 R S
              (fun i j => ⟨(shiftSiteN (shiftSiteN x₀ μ i) ν j, (μ, ν)), hμν⟩) U +
            plaqFrobSq2Range2Sum_m51 R S
              (fun i j => ⟨(shiftSiteN (shiftSiteN (shiftSite x₀ 0) μ i) ν j, (μ, ν)), hμν⟩) U)) +
      (1 / lam) *
        (64 *
          ((((R : ℝ) ^ 3 *
                plaqFrobSq2RangeSum_m51 R
                  (fun i => temporalWallPlaquette (shiftSiteN x₀ μ i) μ hμ) U +
              (S : ℝ) ^ 3 *
                plaqFrobSq2RangeSum_m51 S
                  (fun j => temporalWallPlaquette (shiftSiteN (shiftSiteN x₀ μ R) ν j) ν hν) U) +
            (R : ℝ) ^ 3 *
              plaqFrobSq2RangeSum_m51 R
                (fun i => temporalWallPlaquette (shiftSiteN (shiftSiteN x₀ ν S) μ i) μ hμ) U) +
            (S : ℝ) ^ 3 *
              plaqFrobSq2RangeSum_m51 S
                (fun j => temporalWallPlaquette (shiftSiteN x₀ ν j) ν hν) U)))

private theorem continuous_loopShiftBoundFn_m51
    {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) (hμν : μ < ν)
    (R S : ℕ) (lam : ℝ) :
    Continuous (loopShiftBoundFn_m51 (N := N) x₀ hμ hν hμν R S lam) := by
  unfold loopShiftBoundFn_m51
  exact continuous_const.mul
    ((continuous_const.mul
        (continuous_const.mul
          ((continuous_plaqFrobSq2Range2Sum_m51 R S _).add
            (continuous_plaqFrobSq2Range2Sum_m51 R S _)))).add
      (continuous_const.mul
        (continuous_const.mul
          ((((continuous_const.mul (continuous_plaqFrobSq2RangeSum_m51 R _)).add
              (continuous_const.mul (continuous_plaqFrobSq2RangeSum_m51 S _))).add
            (continuous_const.mul (continuous_plaqFrobSq2RangeSum_m51 R _))).add
            (continuous_const.mul (continuous_plaqFrobSq2RangeSum_m51 S _))))))

private theorem sun_conj_trace_eq_m51 {N : ℕ} (g w : SUN N) :
    (g * w * g⁻¹).1.trace = w.1.trace := by
  change (g.1 * w.1 * (g⁻¹).1).trace = w.1.trace
  rw [Matrix.trace_mul_cycle]
  have hinv : (g⁻¹).1 * g.1 = 1 := by
    change (g⁻¹ * g).1 = (1 : SUN N).1
    rw [inv_mul_cancel]
  rw [hinv, Matrix.one_mul]

private theorem one_sub_div_two_diff_sq_m51 {a b d : ℝ} (hd : d ≠ 0) :
    ((1 - a / (2 * d)) - (1 - b / (2 * d))) ^ 2 = (b - a) ^ 2 / (4 * d ^ 2) := by
  field_simp [hd]
  ring

private theorem sq_mul_self_mul_eq_cube_m51 (c s : ℝ) :
    c ^ 2 * (c * s) = c ^ 3 * s := by
  ring

private theorem two_mul_add_same_left_m51 (c s0 s1 : ℝ) :
    2 * (c * s0 + c * s1) = (2 * c) * (s0 + s1) := by
  ring

private theorem planarRectWilsonLoopRe_shiftSite0_diff_sq_pt_le_m51
    {N : ℕ} (hN1 : 1 ≤ N) {L : Fin 4 → ℕ}
    (x₀ : Site4D L) {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0) (hμν : μ < ν)
    (R S : ℕ) {lam : ℝ} (hlam_pos : 0 < lam) (U : GaugeConfig N L) :
    (planarRectWilsonLoopRe x₀ μ ν R S U -
        planarRectWilsonLoopRe (shiftSite x₀ 0) μ ν R S U) ^ 2 ≤
      loopShiftBoundFn_m51 x₀ hμ hν hμν R S lam U := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hts_eq :
      planarRectWilsonLoopRe (shiftSite x₀ 0) μ ν R S U =
        (U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U *
            (U (x₀, 0))⁻¹).1.trace.re / (N : ℝ) := by
    unfold planarRectWilsonLoopRe
    rw [sun_conj_trace_eq_m51 (U (x₀, 0)) (planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U)]
  have hdiff_tr :
      (planarRectWilsonLoopRe x₀ μ ν R S U -
          planarRectWilsonLoopRe (shiftSite x₀ 0) μ ν R S U) ^ 2 =
        (frobNormSq
            ((U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U *
                (U (x₀, 0))⁻¹).1 - 1) -
          frobNormSq ((planarRectLoopHolonomy x₀ μ ν R S U).1 - 1)) ^ 2 /
        (4 * (N : ℝ) ^ 2) := by
    rw [hts_eq]
    unfold planarRectWilsonLoopRe
    rw [trace_re_div_eq_one_sub_frob_m51 hN1 (planarRectLoopHolonomy x₀ μ ν R S U),
      trace_re_div_eq_one_sub_frob_m51 hN1
        (U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U * (U (x₀, 0))⁻¹)]
    exact one_sub_div_two_diff_sq_m51 hNr_ne
  rw [hdiff_tr,
    frobNormSq_sun_conj_sub_one_m51 (U (x₀, 0))
      (planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U)]
  have hquad_frob :=
    frobNormSq_diff_sq_le_m51
      ((U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U * (U (x₀, 0))⁻¹).1 - 1)
      ((planarRectLoopHolonomy x₀ μ ν R S U).1 - 1)
  rw [sub_sub_sub_cancel_right,
    frobNormSq_sun_conj_sub_one_m51 (U (x₀, 0))
      (planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U)] at hquad_frob
  have hamgm :
      2 *
          (frobNormSq ((planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U).1 - 1) +
            frobNormSq ((planarRectLoopHolonomy x₀ μ ν R S U).1 - 1)) *
          frobNormSq
            ((U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U *
                (U (x₀, 0))⁻¹).1 -
              (planarRectLoopHolonomy x₀ μ ν R S U).1) ≤
        lam *
            (frobNormSq ((planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U).1 - 1) +
              frobNormSq ((planarRectLoopHolonomy x₀ μ ν R S U).1 - 1)) ^ 2 +
          (1 / lam) *
            (frobNormSq
              ((U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U *
                  (U (x₀, 0))⁻¹).1 -
                (planarRectLoopHolonomy x₀ μ ν R S U).1)) ^ 2 :=
    weighted_amgm_m51 hlam_pos
  have hrect_sq : ∀ z₀ : Site4D L,
      (frobNormSq ((planarRectLoopHolonomy z₀ μ ν R S U).1 - 1)) ^ 2 ≤
        ((R * S : ℕ) : ℝ) ^ 3 *
          plaqFrobSq2Range2Sum_m51 R S
            (fun i j => ⟨(shiftSiteN (shiftSiteN z₀ μ i) ν j, (μ, ν)), hμν⟩) U := by
    intro z₀
    have hst := planarRectLoopHolonomy_stokes_frobNormSq_le_m51 z₀ hμν R S U
    have hnn := frobNormSq_nonneg_m51 ((planarRectLoopHolonomy z₀ μ ν R S U).1 - 1)
    have hsq1 := sq_mono_nonneg_mul_m51 hnn hst
    have hcs_outer := sq_sum_le_card_mul_sum_sq_m51 (Finset.range R)
      (fun i => ∑ j ∈ Finset.range S,
        frobNormSq
          ((plaquetteHolonomy U ⟨(shiftSiteN (shiftSiteN z₀ μ i) ν j, (μ, ν)), hμν⟩).1 - 1))
    rw [Finset.card_range] at hcs_outer
    have hcs_inner : ∀ i : ℕ,
        (∑ j ∈ Finset.range S,
          frobNormSq
            ((plaquetteHolonomy U
                ⟨(shiftSiteN (shiftSiteN z₀ μ i) ν j, (μ, ν)), hμν⟩).1 - 1)) ^ 2 ≤
          (S : ℝ) * ∑ j ∈ Finset.range S,
            plaqFrobSq2_m51 ⟨(shiftSiteN (shiftSiteN z₀ μ i) ν j, (μ, ν)), hμν⟩ U := by
      intro i
      have h := sq_sum_le_card_mul_sum_sq_m51 (Finset.range S)
        (fun j => frobNormSq
          ((plaquetteHolonomy U ⟨(shiftSiteN (shiftSiteN z₀ μ i) ν j, (μ, ν)), hμν⟩).1 - 1))
      rwa [Finset.card_range] at h
    have hcs2 :
        (∑ i ∈ Finset.range R, ∑ j ∈ Finset.range S,
          frobNormSq
            ((plaquetteHolonomy U
                ⟨(shiftSiteN (shiftSiteN z₀ μ i) ν j, (μ, ν)), hμν⟩).1 - 1)) ^ 2 ≤
          ((R * S : ℕ) : ℝ) *
            plaqFrobSq2Range2Sum_m51 R S
              (fun i j => ⟨(shiftSiteN (shiftSiteN z₀ μ i) ν j, (μ, ν)), hμν⟩) U := by
      unfold plaqFrobSq2Range2Sum_m51
      refine le_trans hcs_outer ?_
      refine le_trans
        (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ => hcs_inner i) (Nat.cast_nonneg R)) ?_
      rw [← Finset.mul_sum, Nat.cast_mul, mul_assoc]
    refine le_trans hsq1 ?_
    refine le_trans (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)) ?_
    rw [sq_mul_self_mul_eq_cube_m51]
  have hZ_sq :
      (frobNormSq ((planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U).1 - 1) +
          frobNormSq ((planarRectLoopHolonomy x₀ μ ν R S U).1 - 1)) ^ 2 ≤
        (2 * ((R * S : ℕ) : ℝ) ^ 3) *
          (plaqFrobSq2Range2Sum_m51 R S
              (fun i j => ⟨(shiftSiteN (shiftSiteN x₀ μ i) ν j, (μ, ν)), hμν⟩) U +
            plaqFrobSq2Range2Sum_m51 R S
              (fun i j => ⟨(shiftSiteN (shiftSiteN (shiftSite x₀ 0) μ i) ν j, (μ, ν)), hμν⟩) U) := by
    refine le_trans
      (add_sq_le_two_mul_m51
        (frobNormSq ((planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U).1 - 1))
        (frobNormSq ((planarRectLoopHolonomy x₀ μ ν R S U).1 - 1))) ?_
    refine le_trans
      (mul_le_mul_of_nonneg_left
        (add_le_add (hrect_sq x₀) (hrect_sq (shiftSite x₀ 0))) (by norm_num)) ?_
    rw [two_mul_add_same_left_m51]
  have hw_sq : ∀ (K : ℕ) (Pw : ℕ → Plaquette4D L),
      ((K : ℝ) * ∑ i ∈ Finset.range K,
        frobNormSq ((plaquetteHolonomy U (Pw i)).1 - 1)) ^ 2 ≤
      (K : ℝ) ^ 3 * plaqFrobSq2RangeSum_m51 K Pw U := by
    intro K Pw
    rw [mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq_m51 (Finset.range K)
      (fun i => frobNormSq ((plaquetteHolonomy U (Pw i)).1 - 1))
    rw [Finset.card_range] at hcs
    have hcs' :
        (∑ i ∈ Finset.range K, frobNormSq ((plaquetteHolonomy U (Pw i)).1 - 1)) ^ 2 ≤
          (K : ℝ) * plaqFrobSq2RangeSum_m51 K Pw U := hcs
    refine le_trans (mul_le_mul_of_nonneg_left hcs' (sq_nonneg _)) ?_
    rw [sq_mul_self_mul_eq_cube_m51]
  have hY_sq := sq_le_64_sum_four_m51 (frobNormSq_nonneg_m51 _)
    (planarRectLoopHolonomy_cylinderWall_frobNormSq_le_m51 x₀ hμ hν R S U)
    (hw_sq R (fun i => temporalWallPlaquette (shiftSiteN x₀ μ i) μ hμ))
    (hw_sq S (fun j => temporalWallPlaquette (shiftSiteN (shiftSiteN x₀ μ R) ν j) ν hν))
    (hw_sq R (fun i => temporalWallPlaquette (shiftSiteN (shiftSiteN x₀ ν S) μ i) μ hμ))
    (hw_sq S (fun j => temporalWallPlaquette (shiftSiteN x₀ ν j) ν hν))
  have hnum_le :=
    le_trans hquad_frob
      (le_trans hamgm
        (add_le_add
          (mul_le_mul_of_nonneg_left hZ_sq (le_of_lt hlam_pos))
          (mul_le_mul_of_nonneg_left hY_sq (le_of_lt (div_pos zero_lt_one hlam_pos)))))
  unfold loopShiftBoundFn_m51
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hnum_le (by positivity)

/-- Sharp `N²`-cancelled single-step `L²(μ_β)` temporal smoothness of arbitrary `R × S` (`1 ≤ R`,
`1 ≤ S`) spatial rectangular Wilson loops (`0 < μ < ν`):
`𝔼_β[(W_{R × S}(U) - W_{R × S}(timeShiftConfig 1 U))²] ≤ (2304 √(2 (R⁴ + S⁴)) (R S)² exp(c₁(N) / 6)) / β²`,
specializing at `R = S = m` to `(4608 m⁶ exp(c₁(N) / 6)) / β²` and at `m = 2^k` to
`(4608 · 64^k · exp(c₁(N) / 6)) / β²`. -/
private theorem planarRectWilsonLoopRe_shiftSite0_diff_sq_expect_le_m51
    {N : ℕ} (hN : 2 ≤ N)
    {L M_half : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (heven : ∀ α : Fin 4, L α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (x₀ : Site4D L) {μ ν : Fin 4} (hμ : μ ≠ 0) (hμν : μ < ν)
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S) :
    wilsonExpectation N L β
        (fun U =>
          (planarRectWilsonLoopRe x₀ μ ν R S U -
            planarRectWilsonLoopRe (shiftSite x₀ 0) μ ν R S U) ^ 2) ≤
      (2304 * Real.sqrt (2 * ((R : ℝ) ^ 4 + (S : ℝ) ^ 4)) * ((R * S : ℕ) : ℝ) ^ 2 *
          Real.exp (stage1CancelRate N / 6)) /
        β ^ 2 := by
  have hN1 : 1 ≤ N := le_trans (by decide : 1 ≤ 2) hN
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hν0 : (0 : Fin 4) < ν :=
    lt_trans (Nat.pos_of_ne_zero (fun h0 => hμ (Fin.ext h0))) hμν
  have hν : ν ≠ 0 := fun h0 => by subst h0; exact lt_irrefl _ hν0
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRS_pos : (0 : ℝ) < ((R * S : ℕ) : ℝ) := by rw [Nat.cast_mul]; positivity
  set Q4 : ℝ := Real.sqrt (2 * ((R : ℝ) ^ 4 + (S : ℝ) ^ 4))
  have hQ4_pos : 0 < Q4 := Real.sqrt_pos.mpr (by positivity)
  set lam : ℝ := (4 * Q4) / ((R * S : ℕ) : ℝ) ^ 2
  have hlam_pos : 0 < lam := div_pos (by positivity) (sq_pos_of_pos hRS_pos)
  have hlhs_cont :
      Continuous (fun U : GaugeConfig N L =>
        (planarRectWilsonLoopRe x₀ μ ν R S U -
          planarRectWilsonLoopRe (shiftSite x₀ 0) μ ν R S U) ^ 2) :=
    continuous_sq_fn_m51
      (continuous_sub_fn_m51
        (continuous_planarRectWilsonLoopRe x₀ μ ν R S)
        (continuous_planarRectWilsonLoopRe (shiftSite x₀ 0) μ ν R S))
  have hexp_mono := wilsonExpectation_mono_cont_m51 β hlhs_cont
    (continuous_loopShiftBoundFn_m51 x₀ hμ hν hμν R S lam)
    (planarRectWilsonLoopRe_shiftSite0_diff_sq_pt_le_m51 hN1 x₀ hμ hν hμν R S hlam_pos)
  set M2 : ℝ := (288 * (N : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) / β ^ 2
  set cZ0 := plaqFrobSq2Range2Sum_m51 (N := N) R S
    (fun i j => ⟨(shiftSiteN (shiftSiteN x₀ μ i) ν j, (μ, ν)), hμν⟩)
  set cZ1 := plaqFrobSq2Range2Sum_m51 (N := N) R S
    (fun i j => ⟨(shiftSiteN (shiftSiteN (shiftSite x₀ 0) μ i) ν j, (μ, ν)), hμν⟩)
  set cW1 := plaqFrobSq2RangeSum_m51 (N := N) R
    (fun i => temporalWallPlaquette (shiftSiteN x₀ μ i) μ hμ)
  set cW2 := plaqFrobSq2RangeSum_m51 (N := N) S
    (fun j => temporalWallPlaquette (shiftSiteN (shiftSiteN x₀ μ R) ν j) ν hν)
  set cW3 := plaqFrobSq2RangeSum_m51 (N := N) R
    (fun i => temporalWallPlaquette (shiftSiteN (shiftSiteN x₀ ν S) μ i) μ hμ)
  set cW4 := plaqFrobSq2RangeSum_m51 (N := N) S
    (fun j => temporalWallPlaquette (shiftSiteN x₀ ν j) ν hν)
  have hcZ0 : Continuous cZ0 := continuous_plaqFrobSq2Range2Sum_m51 R S _
  have hcZ1 : Continuous cZ1 := continuous_plaqFrobSq2Range2Sum_m51 R S _
  have hcW1 : Continuous cW1 := continuous_plaqFrobSq2RangeSum_m51 R _
  have hcW2 : Continuous cW2 := continuous_plaqFrobSq2RangeSum_m51 S _
  have hcW3 : Continuous cW3 := continuous_plaqFrobSq2RangeSum_m51 R _
  have hcW4 : Continuous cW4 := continuous_plaqFrobSq2RangeSum_m51 S _
  have hBound_exp_eq :
      wilsonExpectation N L β (loopShiftBoundFn_m51 x₀ hμ hν hμν R S lam) =
        (1 / (4 * (N : ℝ) ^ 2)) *
          (lam * ((2 * ((R * S : ℕ) : ℝ) ^ 3) *
              (wilsonExpectation N L β cZ0 + wilsonExpectation N L β cZ1)) +
            (1 / lam) * (64 *
              ((((R : ℝ) ^ 3 * wilsonExpectation N L β cW1 +
                  (S : ℝ) ^ 3 * wilsonExpectation N L β cW2) +
                (R : ℝ) ^ 3 * wilsonExpectation N L β cW3) +
                (S : ℝ) ^ 3 * wilsonExpectation N L β cW4))) := by
    change wilsonExpectation N L β
      (fun U =>
        (1 / (4 * (N : ℝ) ^ 2)) *
          (lam * ((2 * ((R * S : ℕ) : ℝ) ^ 3) * (cZ0 U + cZ1 U)) +
            (1 / lam) * (64 *
              ((((R : ℝ) ^ 3 * cW1 U + (S : ℝ) ^ 3 * cW2 U) +
                (R : ℝ) ^ 3 * cW3 U) + (S : ℝ) ^ 3 * cW4 U)))) = _
    rw [wilsonExpectation_const_mul,
      wilsonExpectation_add β
        (continuous_const_mul_fn_m51 _ (continuous_const_mul_fn_m51 _ (continuous_add_fn_m51 hcZ0 hcZ1)))
        (continuous_const_mul_fn_m51 _ (continuous_const_mul_fn_m51 _
          (continuous_add_fn_m51
            (continuous_add_fn_m51
              (continuous_add_fn_m51
                (continuous_const_mul_fn_m51 _ hcW1) (continuous_const_mul_fn_m51 _ hcW2))
              (continuous_const_mul_fn_m51 _ hcW3))
            (continuous_const_mul_fn_m51 _ hcW4)))),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul,
      wilsonExpectation_add β hcZ0 hcZ1,
      wilsonExpectation_const_mul, wilsonExpectation_const_mul,
      wilsonExpectation_add β
        (continuous_add_fn_m51
          (continuous_add_fn_m51
            (continuous_const_mul_fn_m51 _ hcW1) (continuous_const_mul_fn_m51 _ hcW2))
          (continuous_const_mul_fn_m51 _ hcW3))
        (continuous_const_mul_fn_m51 _ hcW4),
      wilsonExpectation_add β
        (continuous_add_fn_m51
          (continuous_const_mul_fn_m51 _ hcW1) (continuous_const_mul_fn_m51 _ hcW2))
        (continuous_const_mul_fn_m51 _ hcW3),
      wilsonExpectation_add β
        (continuous_const_mul_fn_m51 _ hcW1) (continuous_const_mul_fn_m51 _ hcW2),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul,
      wilsonExpectation_const_mul, wilsonExpectation_const_mul]
  have hz0 : wilsonExpectation N L β cZ0 ≤ ((R * S : ℕ) : ℝ) * M2 :=
    wilsonExpectation_plaqFrobSq2Range2Sum_le_m51 hN heven hM2 hβ hlogLs R S _
  have hz1 : wilsonExpectation N L β cZ1 ≤ ((R * S : ℕ) : ℝ) * M2 :=
    wilsonExpectation_plaqFrobSq2Range2Sum_le_m51 hN heven hM2 hβ hlogLs R S _
  have hw1 : wilsonExpectation N L β cW1 ≤ (R : ℝ) * M2 :=
    wilsonExpectation_plaqFrobSq2RangeSum_le_m51 hN heven hM2 hβ hlogLs R _
  have hw2 : wilsonExpectation N L β cW2 ≤ (S : ℝ) * M2 :=
    wilsonExpectation_plaqFrobSq2RangeSum_le_m51 hN heven hM2 hβ hlogLs S _
  have hw3 : wilsonExpectation N L β cW3 ≤ (R : ℝ) * M2 :=
    wilsonExpectation_plaqFrobSq2RangeSum_le_m51 hN heven hM2 hβ hlogLs R _
  have hw4 : wilsonExpectation N L β cW4 ≤ (S : ℝ) * M2 :=
    wilsonExpectation_plaqFrobSq2RangeSum_le_m51 hN heven hM2 hβ hlogLs S _
  have hZ_part :
      (2 * ((R * S : ℕ) : ℝ) ^ 3) *
          (wilsonExpectation N L β cZ0 + wilsonExpectation N L β cZ1) ≤
        4 * ((R * S : ℕ) : ℝ) ^ 4 * M2 := by
    calc (2 * ((R * S : ℕ) : ℝ) ^ 3) *
            (wilsonExpectation N L β cZ0 + wilsonExpectation N L β cZ1)
        ≤ (2 * ((R * S : ℕ) : ℝ) ^ 3) * (((R * S : ℕ) : ℝ) * M2 + ((R * S : ℕ) : ℝ) * M2) :=
          mul_le_mul_of_nonneg_left (add_le_add hz0 hz1) (by positivity)
      _ = 4 * ((R * S : ℕ) : ℝ) ^ 4 * M2 := by ring
  have hY_part :
      64 *
          ((((R : ℝ) ^ 3 * wilsonExpectation N L β cW1 +
              (S : ℝ) ^ 3 * wilsonExpectation N L β cW2) +
            (R : ℝ) ^ 3 * wilsonExpectation N L β cW3) +
            (S : ℝ) ^ 3 * wilsonExpectation N L β cW4) ≤
        128 * ((R : ℝ) ^ 4 + (S : ℝ) ^ 4) * M2 := by
    have hsum4 :
        (((R : ℝ) ^ 3 * wilsonExpectation N L β cW1 +
            (S : ℝ) ^ 3 * wilsonExpectation N L β cW2) +
          (R : ℝ) ^ 3 * wilsonExpectation N L β cW3) +
          (S : ℝ) ^ 3 * wilsonExpectation N L β cW4 ≤
        (((R : ℝ) ^ 3 * ((R : ℝ) * M2) + (S : ℝ) ^ 3 * ((S : ℝ) * M2)) +
          (R : ℝ) ^ 3 * ((R : ℝ) * M2)) + (S : ℝ) ^ 3 * ((S : ℝ) * M2) :=
      add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hw1 (by positivity))
        (mul_le_mul_of_nonneg_left hw2 (by positivity)))
        (mul_le_mul_of_nonneg_left hw3 (by positivity)))
        (mul_le_mul_of_nonneg_left hw4 (by positivity))
    calc 64 * _
        ≤ 64 * ((((R : ℝ) ^ 3 * ((R : ℝ) * M2) + (S : ℝ) ^ 3 * ((S : ℝ) * M2)) +
            (R : ℝ) ^ 3 * ((R : ℝ) * M2)) + (S : ℝ) ^ 3 * ((S : ℝ) * M2)) :=
          mul_le_mul_of_nonneg_left hsum4 (by norm_num)
      _ = 128 * ((R : ℝ) ^ 4 + (S : ℝ) ^ 4) * M2 := by ring
  have hBound_exp_le :
      wilsonExpectation N L β (loopShiftBoundFn_m51 x₀ hμ hν hμν R S lam) ≤
        (1 / (4 * (N : ℝ) ^ 2)) *
          (lam * (4 * ((R * S : ℕ) : ℝ) ^ 4 * M2) +
            (1 / lam) * (128 * ((R : ℝ) ^ 4 + (S : ℝ) ^ 4) * M2)) := by
    rw [hBound_exp_eq]
    exact mul_le_mul_of_nonneg_left
      (add_le_add
        (mul_le_mul_of_nonneg_left hZ_part (le_of_lt hlam_pos))
        (mul_le_mul_of_nonneg_left hY_part (le_of_lt (div_pos zero_lt_one hlam_pos))))
      (by positivity)
  have hQ4_sq : Q4 ^ 2 = 2 * ((R : ℝ) ^ 4 + (S : ℝ) ^ 4) :=
    Real.sq_sqrt (by positivity)
  have halg :
      (1 / (4 * (N : ℝ) ^ 2)) *
          (lam * (4 * ((R * S : ℕ) : ℝ) ^ 4 * M2) +
            (1 / lam) * (128 * ((R : ℝ) ^ 4 + (S : ℝ) ^ 4) * M2)) =
        (2304 * Q4 * ((R * S : ℕ) : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
    have h1 : lam * (4 * ((R * S : ℕ) : ℝ) ^ 4 * M2) =
        16 * Q4 * ((R * S : ℕ) : ℝ) ^ 2 * M2 := by
      dsimp only [lam]
      field_simp [ne_of_gt hRS_pos]
      ring
    have h2 : (1 / lam) * (128 * ((R : ℝ) ^ 4 + (S : ℝ) ^ 4) * M2) =
        16 * Q4 * ((R * S : ℕ) : ℝ) ^ 2 * M2 := by
      have hR4S4 : 128 * ((R : ℝ) ^ 4 + (S : ℝ) ^ 4) = 64 * Q4 ^ 2 := by
        rw [hQ4_sq]; ring
      rw [hR4S4]
      dsimp only [lam]
      field_simp [ne_of_gt hQ4_pos, ne_of_gt hRS_pos]
      ring
    rw [h1, h2]
    dsimp only [M2]
    field_simp [hNr_ne, ne_of_gt hβ_pos]
    ring
  exact le_trans hexp_mono (by rwa [halg] at hBound_exp_le)

private theorem planarRectWilsonLoopRe_unitTimeShift_diff_sq_expect_le_m51
    {N : ℕ} (hN : 2 ≤ N)
    {L M_half : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (heven : ∀ α : Fin 4, L α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ))
    (x₀ : Site4D L) {μ ν : Fin 4} (hμ : μ ≠ 0) (hμν : μ < ν)
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S) :
    wilsonExpectation N L β
        (fun U =>
          (planarRectWilsonLoopRe x₀ μ ν R S U -
            planarRectWilsonLoopRe x₀ μ ν R S (timeShiftConfig (1 : ZMod (L 0)) U)) ^ 2) ≤
      (2304 * Real.sqrt (2 * ((R : ℝ) ^ 4 + (S : ℝ) ^ 4)) * ((R * S : ℕ) : ℝ) ^ 2 *
          Real.exp (stage1CancelRate N / 6)) /
        β ^ 2 := by
  have hfn :
      (fun U : GaugeConfig N L =>
        (planarRectWilsonLoopRe x₀ μ ν R S U -
          planarRectWilsonLoopRe x₀ μ ν R S (timeShiftConfig (1 : ZMod (L 0)) U)) ^ 2) =
      fun U =>
        (planarRectWilsonLoopRe x₀ μ ν R S U -
          planarRectWilsonLoopRe (shiftSite x₀ 0) μ ν R S U) ^ 2 := by
    funext U
    rw [planarRectWilsonLoopRe_unitTimeShiftConfig_m51]
  rw [hfn]
  exact planarRectWilsonLoopRe_shiftSite0_diff_sq_expect_le_m51
    hN heven hM2 hβ hlogLs x₀ hμ hμν hR hS

private theorem rgScaleLattice_even_lift_m51 (k : ℕ) {M M_half : Fin 4 → ℕ}
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α) :
    (∀ α : Fin 4, rgScaleLattice k M α = 2 * rgScaleLattice k M_half α) ∧
    (∀ α : Fin 4, 2 ≤ rgScaleLattice k M_half α) := by
  induction k with
  | zero => exact ⟨heven, hM2⟩
  | succ k ih =>
      refine ⟨fun α => ?_, fun α => ?_⟩
      · change 2 * rgScaleLattice k M α = 2 * (2 * rgScaleLattice k M_half α)
        rw [ih.1 α]
      · change 2 ≤ 2 * rgScaleLattice k M_half α
        have := ih.2 α
        omega

private theorem coarseSpatialPlaquetteAverage_fineUnitStep_diff_sq_le_m51
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven : ∀ α : Fin 4, M α = 2 * M_half α)
    (hM2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    {ι : Type} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (P : ι → Plaquette4D M) (hP_sp : ∀ c ∈ s, (P c).1.2.1 ≠ 0) :
    let Lk := rgScaleLattice k M
    let O : GaugeConfig N M → ℝ :=
      fun V => (∑ c ∈ s, (plaquetteHolonomy V (P c)).1.trace.re / (N : ℝ)) / (s.card : ℝ)
    wilsonExpectation N Lk β
        (fun U =>
          (O (pureRGDecimate k U) -
            O (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2) ≤
      (4608 * (64 : ℝ) ^ k * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
  intro Lk O
  rcases rgScaleLattice_even_lift_m51 k heven hM2 with ⟨heven_Lk, hM2_Lk⟩
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hs)
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hpure_cont : Continuous (pureRGDecimate (N := N) (M := M) k) :=
    (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade (N := N) k (M := M)).1.2.1
  have hplaq_pull :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 k |>.2.2.1
  let d : ι → GaugeConfig N Lk → ℝ := fun c U =>
    planarRectWilsonLoopRe (embedRGScaleSite k (P c).1.1) (P c).1.2.1 (P c).1.2.2
        (2 ^ k) (2 ^ k) U -
      planarRectWilsonLoopRe (embedRGScaleSite k (P c).1.1) (P c).1.2.1 (P c).1.2.2
        (2 ^ k) (2 ^ k) (timeShiftConfig (1 : ZMod (Lk 0)) U)
  have hd_cont : ∀ c : ι, Continuous (d c) := fun c =>
    (continuous_planarRectWilsonLoopRe _ _ _ _ _).sub
      ((continuous_planarRectWilsonLoopRe _ _ _ _ _).comp (continuous_timeShiftConfig _))
  have hO_cont : Continuous O :=
    (continuous_finsetSum s fun c _ =>
      (Complex.continuous_re.comp
        (continuous_plaquetteHolonomy (P c)).subtype_val.matrix_trace).div_const _).div_const _
  have hpt : ∀ U : GaugeConfig N Lk,
      (O (pureRGDecimate k U) -
          O (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2 ≤
        (1 / (s.card : ℝ)) * ∑ c ∈ s, (d c U) ^ 2 := by
    intro U
    have hdiff :
        O (pureRGDecimate k U) -
            O (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U)) =
          (∑ c ∈ s, d c U) / (s.card : ℝ) := by
      dsimp only [O, d]
      rw [← sub_div, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hplaq_pull (P c) U, hplaq_pull (P c) (timeShiftConfig (1 : ZMod (Lk 0)) U)]
    rw [hdiff, div_pow]
    have hcs := sq_sum_le_card_mul_sum_sq_m51 s (fun c => d c U)
    have hdiv := div_le_div_of_nonneg_right hcs (sq_nonneg (s.card : ℝ))
    calc (∑ c ∈ s, d c U) ^ 2 / (s.card : ℝ) ^ 2
        ≤ ((s.card : ℝ) * ∑ c ∈ s, (d c U) ^ 2) / (s.card : ℝ) ^ 2 := hdiv
      _ = (1 / (s.card : ℝ)) * ∑ c ∈ s, (d c U) ^ 2 := by
          field_simp [hcard_ne]
  have hlhs_cont :
      Continuous (fun U : GaugeConfig N Lk =>
        (O (pureRGDecimate k U) -
          O (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2) :=
    ((hO_cont.comp hpure_cont).sub
      ((hO_cont.comp hpure_cont).comp (continuous_timeShiftConfig _))).pow 2
  have hrhs_cont :
      Continuous (fun U : GaugeConfig N Lk => (1 / (s.card : ℝ)) * ∑ c ∈ s, (d c U) ^ 2) :=
    continuous_const.mul (continuous_finsetSum s fun c _ => (hd_cont c).pow 2)
  have hmono := wilsonExpectation_mono_cont_m51 β hlhs_cont hrhs_cont hpt
  rw [wilsonExpectation_const_mul,
    wilsonExpectation_finset_sum_m51 β s (fun c U => (d c U) ^ 2)
      (fun c _ => (hd_cont c).pow 2)] at hmono
  have hdyad_alg :
      (2304 * Real.sqrt (2 * (((2 ^ k : ℕ) : ℝ) ^ 4 + ((2 ^ k : ℕ) : ℝ) ^ 4)) *
          (((2 ^ k * 2 ^ k : ℕ) : ℝ) ^ 2) *
          Real.exp (stage1CancelRate N / 6)) /
        β ^ 2 =
      (4608 * (64 : ℝ) ^ k * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
    have hpow_cast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
    have hmul_cast : ((2 ^ k * 2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by push_cast; rfl
    rw [hpow_cast, hmul_cast]
    have hrad :
        Real.sqrt (2 * (((2 : ℝ) ^ k) ^ 4 + ((2 : ℝ) ^ k) ^ 4)) = 2 * ((2 : ℝ) ^ k) ^ 2 := by
      have hsq : 2 * (((2 : ℝ) ^ k) ^ 4 + ((2 : ℝ) ^ k) ^ 4) = (2 * ((2 : ℝ) ^ k) ^ 2) ^ 2 := by
        ring
      rw [hsq]
      exact Real.sqrt_sq (by positivity)
    rw [hrad]
    have h64 : ((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) ^ 2 = (64 : ℝ) ^ k := by
      calc ((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) ^ 2
          = ((2 : ℝ) ^ k) ^ 6 := by ring
        _ = ((2 : ℝ) ^ 6) ^ k := by rw [← pow_mul, Nat.mul_comm, pow_mul]
        _ = (64 : ℝ) ^ k := by norm_num
    calc (2304 * (2 * ((2 : ℝ) ^ k) ^ 2) * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) ^ 2 *
            Real.exp (stage1CancelRate N / 6)) /
          β ^ 2
        = (4608 * (((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) ^ 2) *
            Real.exp (stage1CancelRate N / 6)) /
          β ^ 2 := by ring
      _ = (4608 * (64 : ℝ) ^ k * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by rw [h64]
  have h2k_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hterm_le : ∀ c ∈ s,
      wilsonExpectation N Lk β (fun U => (d c U) ^ 2) ≤
        (4608 * (64 : ℝ) ^ k * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
    intro c hc
    have h1 := planarRectWilsonLoopRe_unitTimeShift_diff_sq_expect_le_m51
      hN heven_Lk hM2_Lk hβ hlogLs (embedRGScaleSite k (P c).1.1)
      (hP_sp c hc) (P c).2 h2k_ge1 h2k_ge1
    rwa [hdyad_alg] at h1
  have hsum_le := Finset.sum_le_sum hterm_le
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  calc wilsonExpectation N Lk β
          (fun U =>
            (O (pureRGDecimate k U) -
              O (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2)
      ≤ (1 / (s.card : ℝ)) *
          ((s.card : ℝ) *
            ((4608 * (64 : ℝ) ^ k * Real.exp (stage1CancelRate N / 6)) / β ^ 2)) :=
        le_trans hmono (mul_le_mul_of_nonneg_left hsum_le (by positivity))
    _ = (4608 * (64 : ℝ) ^ k * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
        field_simp [hcard_ne]

private theorem coarseTemporalDirichlet_identity_m51
    {N : ℕ} (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
    {O : GaugeConfig N M → ℝ} (hO_cont : Continuous O) :
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
    weightedVariance wk O - weightedConnectedCorrelator wk O 1 =
      (1 / 2 : ℝ) * coarseUnitStepDirichletEnergy wk O := by
  intro wk
  let Lk := rgScaleLattice k M
  let w0 := boltzmannWeight (N := N) (L := Lk) β
  have hw0_cont : Continuous w0 := continuous_boltzmannWeight β
  have hw0_pos : ∀ U, 0 < w0 U := boltzmannWeight_pos β
  have hw0_gauge : ∀ (Γ : Site4D Lk → SUN N) U, w0 (gaugeTransform Γ U) = w0 U := by
    intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hmom := (weightedPullback_moments_pureRGDecimate_m51 k hw0_cont hw0_pos hw0_gauge).1 hO_cont
  have hcorr1 := hmom.2.2.1 1
  rw [Nat.mul_one] at hcorr1
  rw [← hmom.2.1, ← hcorr1, hmom.2.2.2]
  let F : GaugeConfig N Lk → ℝ := O ∘ pureRGDecimate k
  have hF_cont : Continuous F :=
    hO_cont.comp
      (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade (N := N) k (M := M)).1.2.1
  set s : ZMod (Lk 0) := ((2 ^ k : ℕ) : ZMod (Lk 0))
  have hwe_eq : ∀ H : GaugeConfig N Lk → ℝ,
      weightedExpectation w0 H = wilsonExpectation N Lk β H := fun _ => rfl
  let μ : ℝ := wilsonExpectation N Lk β F
  have hvar_eq : weightedVariance w0 F = wilsonExpectation N Lk β (fun U => (F U - μ) ^ 2) := rfl
  have hvar_shift :
      wilsonExpectation N Lk β (fun U => (F (timeShiftConfig s U) - μ) ^ 2) =
        wilsonExpectation N Lk β (fun U => (F U - μ) ^ 2) :=
    wilsonExpectation_timeShiftConfig β s (fun U => (F U - μ) ^ 2)
  have hmean_shift :
      wilsonExpectation N Lk β (fun U => F (timeShiftConfig s U)) = μ :=
    wilsonExpectation_timeShiftConfig β s F
  have hcorr_eq :
      weightedConnectedCorrelator w0 F (2 ^ k) =
        wilsonExpectation N Lk β (fun U => (F U - μ) * (F (timeShiftConfig s U) - μ)) := by
    unfold weightedConnectedCorrelator
    rw [hwe_eq, hwe_eq]
    dsimp only [μ, s]
    have hsplit :
        (fun U : GaugeConfig N Lk => (F U - μ) * (F (timeShiftConfig s U) - μ)) =
        fun U =>
          ((F U * F (timeShiftConfig s U) + (-μ) * F U) +
            (-μ) * F (timeShiftConfig s U)) + (μ ^ 2 : ℝ) * (1 : ℝ) := by
      funext U; ring
    have hFs_cont : Continuous (fun U : GaugeConfig N Lk => F (timeShiftConfig s U)) :=
      hF_cont.comp (continuous_timeShiftConfig s)
    rw [hsplit,
      wilsonExpectation_add β
        (continuous_add_fn_m51
          (continuous_add_fn_m51
            (continuous_mul_fn_m51 hF_cont hFs_cont)
            (continuous_const_mul_fn_m51 (-μ) hF_cont))
          (continuous_const_mul_fn_m51 (-μ) hFs_cont))
        continuous_const,
      wilsonExpectation_add β
        (continuous_add_fn_m51
          (continuous_mul_fn_m51 hF_cont hFs_cont)
          (continuous_const_mul_fn_m51 (-μ) hF_cont))
        (continuous_const_mul_fn_m51 (-μ) hFs_cont),
      wilsonExpectation_add β
        (continuous_mul_fn_m51 hF_cont hFs_cont)
        (continuous_const_mul_fn_m51 (-μ) hF_cont),
      wilsonExpectation_const_mul, wilsonExpectation_const_mul, wilsonExpectation_const_mul,
      hmean_shift]
    have hone : wilsonExpectation N Lk β (fun _ => (1 : ℝ)) = 1 := by
      unfold wilsonExpectation partitionFunction
      simp only [one_mul]
      exact div_self (ne_of_gt (partitionFunction_pos N Lk β))
    rw [hone]
    dsimp only [μ, s]
    ring
  have hdir_eq :
      weightedExpectation w0 (fun U => (F U - F (timeShiftConfig s U)) ^ 2) =
        2 * wilsonExpectation N Lk β (fun U => (F U - μ) ^ 2) -
          2 * wilsonExpectation N Lk β (fun U => (F U - μ) * (F (timeShiftConfig s U) - μ)) := by
    rw [hwe_eq]
    have hFs_cont : Continuous (fun U : GaugeConfig N Lk => F (timeShiftConfig s U)) :=
      hF_cont.comp (continuous_timeShiftConfig s)
    have hFm_cont : Continuous (fun U : GaugeConfig N Lk => F U - μ) :=
      continuous_sub_fn_m51 hF_cont continuous_const
    have hFsm_cont : Continuous (fun U : GaugeConfig N Lk => F (timeShiftConfig s U) - μ) :=
      continuous_sub_fn_m51 hFs_cont continuous_const
    have hpt :
        (fun U : GaugeConfig N Lk => (F U - F (timeShiftConfig s U)) ^ 2) =
        fun U =>
          ((F U - μ) ^ 2 + (F (timeShiftConfig s U) - μ) ^ 2) +
            (-2 : ℝ) * ((F U - μ) * (F (timeShiftConfig s U) - μ)) := by
      funext U; ring
    rw [hpt,
      wilsonExpectation_add β
        (continuous_add_fn_m51
          (continuous_sq_fn_m51 hFm_cont)
          (continuous_sq_fn_m51 hFsm_cont))
        (continuous_const_mul_fn_m51 (-2 : ℝ)
          (continuous_mul_fn_m51 hFm_cont hFsm_cont)),
      wilsonExpectation_add β
        (continuous_sq_fn_m51 hFm_cont)
        (continuous_sq_fn_m51 hFsm_cont),
      wilsonExpectation_const_mul, hvar_shift]
    ring
  rw [hvar_eq, hcorr_eq]
  change wilsonExpectation N Lk β (fun U => (F U - μ) ^ 2) -
      wilsonExpectation N Lk β (fun U => (F U - μ) * (F (timeShiftConfig s U) - μ)) =
    (1 / 2 : ℝ) * weightedExpectation w0 (fun U => (F U - F (timeShiftConfig s U)) ^ 2)
  rw [hdir_eq]
  ring

private theorem logConvex_pow_unitStep_le_m51
    {C : ℕ → ℝ} {M₀' : ℕ} (hM₀' : 1 ≤ M₀')
    (hnn : ∀ t : ℕ, 0 ≤ C t)
    (hmono : ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → t₂ ≤ M₀' → C t₂ ≤ C t₁)
    (hlc : ∀ {t : ℕ}, 1 ≤ t → t ≤ M₀' → (C t) ^ 2 ≤ C (t - 1) * C (t + 1)) :
    ∀ {t : ℕ}, t ≤ M₀' → (C 1 / C 0) ^ t * C 0 ≤ C t := by
  intro t ht
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp
  · rcases eq_or_lt_of_le (hnn 1) with hC1_zero | hC1_pos
    · rw [← hC1_zero, zero_div, zero_pow (Nat.ne_of_gt ht_pos), zero_mul]
      exact hnn t
    · have hC0_pos : 0 < C 0 := lt_of_lt_of_le hC1_pos (hmono (Nat.zero_le 1) hM₀')
      have hrat_nn : 0 ≤ C 1 / C 0 := div_nonneg (le_of_lt hC1_pos) (le_of_lt hC0_pos)
      have hind : ∀ s : ℕ, 1 ≤ s → s ≤ M₀' →
          0 < C s ∧ C 1 / C 0 ≤ C s / C (s - 1) ∧ (C 1 / C 0) ^ s * C 0 ≤ C s := by
        intro s
        induction s with
        | zero => intro h; omega
        | succ s ih =>
            rcases Nat.eq_zero_or_pos s with rfl | hs_pos
            · intro _ _
              refine ⟨hC1_pos, le_rfl, ?_⟩
              rw [pow_one, div_mul_cancel₀ _ (ne_of_gt hC0_pos)]
            · intro _ hs1_le
              have hs_le : s ≤ M₀' := by omega
              rcases ih hs_pos hs_le with ⟨hCs_pos, hrat_s, hpow_s⟩
              have hCsub_pos : 0 < C (s - 1) :=
                lt_of_lt_of_le hCs_pos (hmono (Nat.sub_le s 1) hs_le)
              have hlc_s := hlc hs_pos hs_le
              have hCs_sq_pos : 0 < (C s) ^ 2 := sq_pos_of_pos hCs_pos
              have hCs1_pos : 0 < C (s + 1) := by
                rcases eq_or_lt_of_le (hnn (s + 1)) with h0 | hpos
                · rw [← h0, mul_zero] at hlc_s; linarith
                · exact hpos
              have hstep_mono : C s / C (s - 1) ≤ C (s + 1) / C s := by
                rw [div_le_div_iff₀ hCsub_pos hCs_pos]
                nlinarith
              have hrat_s1 : C 1 / C 0 ≤ C (s + 1) / C s := le_trans hrat_s hstep_mono
              have hpow_s1 : (C 1 / C 0) ^ (s + 1) * C 0 ≤ C (s + 1) := by
                calc (C 1 / C 0) ^ (s + 1) * C 0
                    = (C 1 / C 0) * ((C 1 / C 0) ^ s * C 0) := by rw [pow_succ']; ring
                  _ ≤ (C (s + 1) / C s) * C s :=
                      mul_le_mul hrat_s1 hpow_s
                        (mul_nonneg (pow_nonneg hrat_nn s) (le_of_lt hC0_pos))
                        (div_nonneg (le_of_lt hCs1_pos) (le_of_lt hCs_pos))
                  _ = C (s + 1) := div_mul_cancel₀ _ (ne_of_gt hCs_pos)
              exact ⟨hCs1_pos, by simpa using hrat_s1, hpow_s1⟩
      exact (hind t ht_pos ht).2.2

private theorem rgScaleLattice_time_pow_m51 (m : ℕ) (M : Fin 4 → ℕ) :
    rgScaleLattice m M 0 = 2 ^ m * M 0 := by
  induction m with
  | zero => simp [rgScaleLattice]
  | succ m ih =>
      change 2 * rgScaleLattice m M 0 = 2 ^ (m + 1) * M 0
      rw [ih, pow_succ']
      ring

private theorem dyadicSubdivision_survival_sandwich_m51
    {N : ℕ} (m r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β : ℝ} (hβ0 : 0 ≤ β)
    {O : GaugeConfig N M → ℝ}
    (hO_zs : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V)
    (hO_cont : Continuous O) :
    let w_k :=
      iteratedPushWeight (m + r) (boltzmannWeight (N := N) (L := rgScaleLattice (m + r) M) β)
    let M_m := rgScaleLattice m M
    let w_r := iteratedPushWeight r (boltzmannWeight (N := N) (L := rgScaleLattice r M_m) β)
    let O_m : GaugeConfig N M_m → ℝ := O ∘ pureRGDecimate m
    weightedVariance w_r O_m = weightedVariance w_k O ∧
    weightedConnectedCorrelator w_r O_m (2 ^ m) = weightedConnectedCorrelator w_k O 1 ∧
    weightedVariance w_r O_m - weightedConnectedCorrelator w_r O_m 1 =
      (1 / 2 : ℝ) * coarseUnitStepDirichletEnergy w_r O_m ∧
    ((weightedConnectedCorrelator w_r O_m 1 / weightedVariance w_k O) ^ (2 ^ m)) *
        weightedVariance w_k O ≤
      weightedConnectedCorrelator w_k O 1 ∧
    weightedConnectedCorrelator w_k O 1 ≤ weightedConnectedCorrelator w_r O_m 1 ∧
    (∀ {x : ℝ}, 0 ≤ x → x < 1 →
      coarseUnitStepDirichletEnergy w_r O_m ≤ 2 * x * weightedVariance w_k O →
        Real.exp (-((x / (1 - x)) * ((2 ^ m : ℕ) : ℝ))) * weightedVariance w_k O ≤
          weightedConnectedCorrelator w_k O 1) := by
  intro w_k M_m w_r O_m
  have hsemi :=
    ((multiscaleRG_semigroup_composition_and_subHorizon_uv_convergence (N := N)).1 m r (M := M)).2.2 β
  have hmom := hsemi.2.2 hO_cont
  have hvar_eq : weightedVariance w_r O_m = weightedVariance w_k O := hmom.2.2.2.1
  have hcorr_eq : weightedConnectedCorrelator w_r O_m (2 ^ m) = weightedConnectedCorrelator w_k O 1 := by
    have h1 := hmom.2.2.2.2 1
    rwa [Nat.mul_one] at h1
  have hm44_m := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) m (M := M)
  have hOm_cont : Continuous O_m := hO_cont.comp hm44_m.1.2.1
  have hOm_zs : IsZeroSliceSpatialObservable O_m :=
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).1 m).1 hO_zs
  have hOm_gauge : ∀ (Γ : Site4D M_m → SUN N) (V_m : GaugeConfig N M_m),
      O_m (gaugeTransform Γ V_m) = O_m V_m := by
    intro Γ V_m
    rcases hm44_m.1.2.2.2.2.1 Γ V_m with ⟨γ_c, hγ_c⟩
    dsimp only [O_m, Function.comp_apply]
    rw [hγ_c, hO_gauge]
  have hdir_r :
      weightedVariance w_r O_m - weightedConnectedCorrelator w_r O_m 1 =
        (1 / 2 : ℝ) * coarseUnitStepDirichletEnergy w_r O_m :=
    coarseTemporalDirichlet_identity_m51 r (M := M_m) β hOm_cont
  have hMm0_eq : M_m 0 = 2 * (2 ^ m * M₀) := by
    dsimp only [M_m]
    rw [rgScaleLattice_time_pow_m51 m M, heven_M0]
    ring
  have h2m_ge1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hMm₀_ge2 : 2 ≤ 2 ^ m * M₀ := by nlinarith
  have hos_r :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M_m)).2.1 r hMm0_eq hMm₀_ge2 hβ0 hOm_zs hOm_gauge hOm_cont
  have hCr0_eq : weightedConnectedCorrelator w_r O_m 0 = weightedVariance w_k O := by
    rw [← hvar_eq, hos_r.1.2.1, hos_r.1.2.2 0, Nat.mul_zero]
    unfold sliceConnectedCorrelator wilsonVariance
    simp [timeShiftConfig_zero, sq]
  have h2m_le : 2 ^ m ≤ 2 ^ m * M₀ := Nat.le_mul_of_pos_right _ (by omega)
  have hhi : weightedConnectedCorrelator w_k O 1 ≤ weightedConnectedCorrelator w_r O_m 1 := by
    rw [← hcorr_eq]
    exact hos_r.2.2.2.2.1 h2m_ge1 h2m_le
  have hlo :
      ((weightedConnectedCorrelator w_r O_m 1 / weightedVariance w_k O) ^ (2 ^ m)) *
          weightedVariance w_k O ≤
        weightedConnectedCorrelator w_k O 1 := by
    have hlc_pow := logConvex_pow_unitStep_le_m51 (C := weightedConnectedCorrelator w_r O_m)
      (le_trans (by decide : 1 ≤ 2) hMm₀_ge2) hos_r.2.1 hos_r.2.2.2.2.1 hos_r.2.2.2.1 h2m_le
    rwa [hCr0_eq, hcorr_eq] at hlc_pow
  refine ⟨hvar_eq, hcorr_eq, hdir_r, hlo, hhi, ?_⟩
  intro x hx_nn hx_lt1 hdir_le
  have hVk_nn : 0 ≤ weightedVariance w_k O := by
    rw [← hCr0_eq]; exact hos_r.2.1 0
  rcases eq_or_lt_of_le hVk_nn with hVk0 | hVk_pos
  · rw [← hVk0, mul_zero]
    rw [← hcorr_eq]; exact hos_r.2.1 (2 ^ m)
  · have h1mx_pos : 0 < 1 - x := by linarith
    have hCr1_ge :
        (1 - x) * weightedVariance w_k O ≤ weightedConnectedCorrelator w_r O_m 1 := by
      rw [hvar_eq] at hdir_r
      linarith
    have hrat_ge : 1 - x ≤ weightedConnectedCorrelator w_r O_m 1 / weightedVariance w_k O :=
      (le_div_iff₀ hVk_pos).mpr hCr1_ge
    have hexp_1mx : Real.exp (-(x / (1 - x))) ≤ 1 - x := by
      have hexp_hi : 1 / (1 - x) ≤ Real.exp (x / (1 - x)) := by
        have h1 : 1 / (1 - x) = x / (1 - x) + 1 := by
          field_simp [ne_of_gt h1mx_pos]; ring
        rw [h1]
        exact Real.add_one_le_exp (x / (1 - x))
      rw [Real.exp_neg]
      have hinv := inv_anti₀ (div_pos zero_lt_one h1mx_pos) hexp_hi
      simpa using hinv
    have hpow_exp :
        Real.exp (-((x / (1 - x)) * ((2 ^ m : ℕ) : ℝ))) ≤
          (weightedConnectedCorrelator w_r O_m 1 / weightedVariance w_k O) ^ (2 ^ m) := by
      have hexp_pow :
          Real.exp (-((x / (1 - x)) * ((2 ^ m : ℕ) : ℝ))) =
            (Real.exp (-(x / (1 - x)))) ^ (2 ^ m) := by
        rw [← Real.exp_nat_mul]
        congr 1; ring
      rw [hexp_pow]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _))
        (le_trans hexp_1mx hrat_ge) (2 ^ m)
    exact le_trans (mul_le_mul_of_nonneg_right hpow_exp (le_of_lt hVk_pos)) hlo

/-- **Section 2 Public Theorem — Non-Abelian 3D Cylinder-Wall Wilson-Loop Curvature Bound,
`4^k`-Sharpened `N²`-Cancelled `O_N(64^k / β²)` Single-Step `L²(μ_β)` Loop Smoothness, Exact Coarse
Temporal Dirichlet Identity, and Dyadic Subdivision Survival Sandwich**:
1. **Non-Abelian 3D Cylinder-Wall & 2D Stokes Curvature Bounds + Universal Entrywise Quadratic
   Frobenius Difference**:
   - Every pair of complex `N × N` matrices `X, Y` satisfies
     `(frobNormSq X - frobNormSq Y)² ≤ 2 (frobNormSq X + frobNormSq Y) frobNormSq (X - Y)`;
   - Along any `m`-step spatial line `lineHolonomy z ρ m U` (`ρ ≠ 0`),
     `frobNormSq ((U(z, 0) * lineHolonomy (shiftSite z 0) ρ m U * (U(shiftSiteN z ρ m, 0))⁻¹).1 - (lineHolonomy z ρ m U).1) ≤ m * ∑_{j < m} frobNormSq ((plaquetteHolonomy U (temporalWallPlaquette (shiftSiteN z ρ j) ρ hρ)).1 - 1)`;
   - Along any `R × S` rectangular spatial loop `planarRectLoopHolonomy x₀ μ ν R S U` (`μ ≠ 0`,
     `ν ≠ 0`), the `1`-step Euclidean time-shift holonomy defect is bounded exclusively by the
     `2 (R + S)` 3D temporal-spatial cylinder-wall plaquettes `temporalWallPlaquette`, while for
     `μ < ν` the loop defect from `1` is bounded by `R · S` times its `R · S` interior spatial
     plaquette defects.
2. **`4^k`-Sharpened `N²`-Cancelled `O_N(64^k / β²)` Single-Fine-Step `L²(μ_β)` Loop Smoothness**:
   For `2 ≤ N`, `1 ≤ β`, even 4D torus dimensions `L α = 2 M_half α` (`2 ≤ M_half α`) with
   `ln β ≤ L i.succ`:
   - Every `R × S` (`1 ≤ R, S`) spatial rectangular Wilson loop (`0 < μ < ν`) satisfies
     `𝔼_β[(W_{R × S}(U) - W_{R × S}(timeShiftConfig 1 U))²] ≤ (2304 √(2 (R⁴ + S⁴)) (R S)² exp(c₁(N) / 6)) / β²`;
   - Across any dyadic RG depth `k : ℕ` on `rgScaleLattice k M` (`M α = 2 M_half α`,
     `2 ≤ M_half α`, `ln β ≤ rgScaleLattice k M i.succ`), all three canonical zero-slice `0^{++}`
     spatial observables `O ∈ {zeroSliceSpatialPlaquette y, zeroSliceCubicScalarPlaquette y, zeroSliceOctahedralScalarPlaquette y}`
     satisfy the **`4^k`-sharpened (`64^k` vs. naive `256^k`), `N²`-cancelled** single-fine-step
     `L²(μ_β)` smoothness bound
     `𝔼_β[(O(pureRGDecimate k U) - O(pureRGDecimate k (timeShiftConfig 1 U)))²] ≤ (4608 · 64^k · exp(c₁(N) / 6)) / β²`.
3. **Exact Coarse Temporal Dirichlet Identity & Two-Sided Dyadic Subdivision Survival Sandwich**:
   - For every `k : ℕ`, `β : ℝ`, and continuous `O : GaugeConfig N M → ℝ`,
     `weightedVariance w_k O - weightedConnectedCorrelator w_k O 1 = (1 / 2) coarseUnitStepDirichletEnergy w_k O`;
   - Across every dyadic scale split `k = m + r` on an even-time coarse torus `M 0 = 2 M₀`
     (`2 ≤ M₀`, `0 ≤ β`) and continuous gauge-invariant zero-slice observable `O`, letting
     `O_m := O ∘ pureRGDecimate m` on `(rgScaleLattice m M, w_r)`,
     `((C^{w_r}_{O_m}(1) / Var_{w_k}(O))^{2^m}) · Var_{w_k}(O) ≤ C^{w_k}_O(1) ≤ C^{w_r}_{O_m}(1)`,
     and whenever `coarseUnitStepDirichletEnergy w_r O_m ≤ 2 x · Var_{w_k}(O)` (`0 ≤ x < 1`),
     `exp(-(x / (1 - x)) · 2^m) · Var_{w_k}(O) ≤ C^{w_k}_O(1)`. -/
theorem cylinderWall_loopSmoothness_and_dyadicSubdivision_survival_sandwich
    {N : ℕ} :
    ((∀ (X Y : Matrix (Fin N) (Fin N) ℂ),
        (frobNormSq X - frobNormSq Y) ^ 2 ≤
          2 * (frobNormSq X + frobNormSq Y) * frobNormSq (X - Y)) ∧
      (∀ {L : Fin 4 → ℕ} (z : Site4D L) {ρ : Fin 4} (hρ : ρ ≠ 0) (m : ℕ) (U : GaugeConfig N L),
        frobNormSq
            ((U (z, 0) * lineHolonomy (shiftSite z 0) ρ m U *
                (U (shiftSiteN z ρ m, 0))⁻¹).1 -
              (lineHolonomy z ρ m U).1) ≤
          (m : ℝ) *
            ∑ j ∈ Finset.range m,
              frobNormSq
                ((plaquetteHolonomy U (temporalWallPlaquette (shiftSiteN z ρ j) ρ hρ)).1 - 1)) ∧
      (∀ {L : Fin 4 → ℕ} (x₀ : Site4D L) {μ ν : Fin 4} (hμ : μ ≠ 0) (hν : ν ≠ 0)
        (R S : ℕ) (U : GaugeConfig N L),
        frobNormSq
            ((U (x₀, 0) * planarRectLoopHolonomy (shiftSite x₀ 0) μ ν R S U *
                (U (x₀, 0))⁻¹).1 -
              (planarRectLoopHolonomy x₀ μ ν R S U).1) ≤
          4 *
            ((R : ℝ) *
                (∑ i ∈ Finset.range R,
                  frobNormSq
                    ((plaquetteHolonomy U
                        (temporalWallPlaquette (shiftSiteN x₀ μ i) μ hμ)).1 - 1)) +
              (S : ℝ) *
                (∑ j ∈ Finset.range S,
                  frobNormSq
                    ((plaquetteHolonomy U
                        (temporalWallPlaquette
                          (shiftSiteN (shiftSiteN x₀ μ R) ν j) ν hν)).1 - 1)) +
              (R : ℝ) *
                (∑ i ∈ Finset.range R,
                  frobNormSq
                    ((plaquetteHolonomy U
                        (temporalWallPlaquette
                          (shiftSiteN (shiftSiteN x₀ ν S) μ i) μ hμ)).1 - 1)) +
              (S : ℝ) *
                (∑ j ∈ Finset.range S,
                  frobNormSq
                    ((plaquetteHolonomy U
                        (temporalWallPlaquette (shiftSiteN x₀ ν j) ν hν)).1 - 1)))) ∧
      (∀ {L : Fin 4 → ℕ} (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ < ν)
        (R S : ℕ) (U : GaugeConfig N L),
        frobNormSq ((planarRectLoopHolonomy x₀ μ ν R S U).1 - 1) ≤
          ((R * S : ℕ) : ℝ) *
            ∑ i ∈ Finset.range R, ∑ j ∈ Finset.range S,
              frobNormSq
                ((plaquetteHolonomy U
                    ⟨(shiftSiteN (shiftSiteN x₀ μ i) ν j, (μ, ν)), hμν⟩).1 - 1))) ∧
    ((2 ≤ N →
        ∀ {L M_half : Fin 4 → ℕ} [∀ α, NeZero (L α)],
          (∀ α : Fin 4, L α = 2 * M_half α) →
          (∀ α : Fin 4, 2 ≤ M_half α) →
          ∀ {β : ℝ}, 1 ≤ β →
          (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
          ∀ (x₀ : Site4D L) {μ ν : Fin 4}, μ ≠ 0 → μ < ν →
          ∀ {R S : ℕ}, 1 ≤ R → 1 ≤ S →
            wilsonExpectation N L β
              (fun U =>
                (planarRectWilsonLoopRe x₀ μ ν R S U -
                  planarRectWilsonLoopRe x₀ μ ν R S
                    (timeShiftConfig (1 : ZMod (L 0)) U)) ^ 2) ≤
              (2304 * Real.sqrt (2 * ((R : ℝ) ^ 4 + (S : ℝ) ^ 4)) *
                  ((R * S : ℕ) : ℝ) ^ 2 * Real.exp (stage1CancelRate N / 6)) /
                β ^ 2) ∧
      (2 ≤ N →
        ∀ (k : ℕ) {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)],
          (∀ α : Fin 4, M α = 2 * M_half α) →
          (∀ α : Fin 4, 2 ≤ M_half α) →
          ∀ {β : ℝ}, 1 ≤ β →
          (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
          ∀ (y : Site4D M),
            let Lk := rgScaleLattice k M
            let B64 : ℝ := (4608 * (64 : ℝ) ^ k * Real.exp (stage1CancelRate N / 6)) / β ^ 2
            wilsonExpectation N Lk β
              (fun U =>
                (zeroSliceSpatialPlaquette y (pureRGDecimate k U) -
                  zeroSliceSpatialPlaquette y
                    (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2) ≤ B64 ∧
            wilsonExpectation N Lk β
              (fun U =>
                (zeroSliceCubicScalarPlaquette y (pureRGDecimate k U) -
                  zeroSliceCubicScalarPlaquette y
                    (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2) ≤ B64 ∧
            wilsonExpectation N Lk β
              (fun U =>
                (zeroSliceOctahedralScalarPlaquette y (pureRGDecimate k U) -
                  zeroSliceOctahedralScalarPlaquette y
                    (pureRGDecimate k (timeShiftConfig (1 : ZMod (Lk 0)) U))) ^ 2) ≤ B64)) ∧
    ((∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ)
        {O : GaugeConfig N M → ℝ}, Continuous O →
        let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
        weightedVariance wk O - weightedConnectedCorrelator wk O 1 =
          (1 / 2 : ℝ) * coarseUnitStepDirichletEnergy wk O) ∧
      (∀ (m r : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
        M 0 = 2 * M₀ → 2 ≤ M₀ →
        ∀ {β : ℝ}, 0 ≤ β →
        ∀ {O : GaugeConfig N M → ℝ},
          IsZeroSliceSpatialObservable O →
          (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V) →
          Continuous O →
          let w_k :=
            iteratedPushWeight (m + r)
              (boltzmannWeight (N := N) (L := rgScaleLattice (m + r) M) β)
          let M_m := rgScaleLattice m M
          let w_r :=
            iteratedPushWeight r (boltzmannWeight (N := N) (L := rgScaleLattice r M_m) β)
          let O_m : GaugeConfig N M_m → ℝ := O ∘ pureRGDecimate m
          weightedVariance w_r O_m = weightedVariance w_k O ∧
          weightedConnectedCorrelator w_r O_m (2 ^ m) = weightedConnectedCorrelator w_k O 1 ∧
          weightedVariance w_r O_m - weightedConnectedCorrelator w_r O_m 1 =
            (1 / 2 : ℝ) * coarseUnitStepDirichletEnergy w_r O_m ∧
          ((weightedConnectedCorrelator w_r O_m 1 / weightedVariance w_k O) ^ (2 ^ m)) *
              weightedVariance w_k O ≤
            weightedConnectedCorrelator w_k O 1 ∧
          weightedConnectedCorrelator w_k O 1 ≤ weightedConnectedCorrelator w_r O_m 1 ∧
          (∀ {x : ℝ}, 0 ≤ x → x < 1 →
            coarseUnitStepDirichletEnergy w_r O_m ≤ 2 * x * weightedVariance w_k O →
              Real.exp (-((x / (1 - x)) * ((2 ^ m : ℕ) : ℝ))) * weightedVariance w_k O ≤
                weightedConnectedCorrelator w_k O 1))) := by
  refine ⟨⟨frobNormSq_diff_sq_le_m51,
      by intro L z ρ hρ m U
         exact lineHolonomy_parallelTransport_frobNormSq_le_m51 z
           (Nat.pos_of_ne_zero (fun h0 => hρ (Fin.ext h0))) m U,
      by intro L x₀ μ ν hμ hν R S U
         exact planarRectLoopHolonomy_cylinderWall_frobNormSq_le_m51 x₀ hμ hν R S U,
      by intro L x₀ μ ν hμν R S U
         exact planarRectLoopHolonomy_stokes_frobNormSq_le_m51 x₀ hμν R S U⟩,
    ⟨by intro hN L M_half _ heven hM2 β hβ hlog x₀ μ ν hμ hμν R S hR hS
        exact planarRectWilsonLoopRe_unitTimeShift_diff_sq_expect_le_m51
          hN heven hM2 hβ hlog x₀ hμ hμν hR hS,
      ?smooth_3⟩,
    ⟨by intro k M _ β O hO_cont
        exact coarseTemporalDirichlet_identity_m51 k β hO_cont,
      by intro m r M _ M₀ hev hM₀ β hβ0 O hO_zs hO_g hO_cont
         exact dyadicSubdivision_survival_sandwich_m51 m r hev hM₀ hβ0 hO_zs hO_g hO_cont⟩⟩
  intro hN k M M_half _ heven hM2 β hβ hlog y
  classical
  -- 1. `zeroSliceSpatialPlaquette y`:
  have hsp :
      wilsonExpectation N (rgScaleLattice k M) β
        (fun U =>
          (zeroSliceSpatialPlaquette y (pureRGDecimate k U) -
            zeroSliceSpatialPlaquette y
              (pureRGDecimate k (timeShiftConfig (1 : ZMod (rgScaleLattice k M 0)) U))) ^ 2) ≤
      (4608 * (64 : ℝ) ^ k * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
    let s1 : Finset Unit := {()}
    have h1 := coarseSpatialPlaquetteAverage_fineUnitStep_diff_sq_le_m51
      hN k heven hM2 hβ hlog s1 (Finset.singleton_nonempty ())
      (fun _ => zeroSlicePlaquette12 y)
      (fun _ _ => show (1 : Fin 4) ≠ 0 by decide)
    have hfn : ∀ V : GaugeConfig N M,
        (∑ _c ∈ s1,
          (plaquetteHolonomy V (zeroSlicePlaquette12 y)).1.trace.re / (N : ℝ)) /
        (s1.card : ℝ) = zeroSliceSpatialPlaquette y V := by
      intro V
      dsimp only [s1]
      unfold zeroSliceSpatialPlaquette
      simp
    have hfn_eq :
        (fun U : GaugeConfig N (rgScaleLattice k M) =>
          ((∑ _c ∈ s1,
              (plaquetteHolonomy (pureRGDecimate k U) (zeroSlicePlaquette12 y)).1.trace.re /
                (N : ℝ)) / (s1.card : ℝ) -
            (∑ _c ∈ s1,
              (plaquetteHolonomy
                (pureRGDecimate k (timeShiftConfig (1 : ZMod (rgScaleLattice k M 0)) U))
                (zeroSlicePlaquette12 y)).1.trace.re / (N : ℝ)) / (s1.card : ℝ)) ^ 2) =
        (fun U =>
          (zeroSliceSpatialPlaquette y (pureRGDecimate k U) -
            zeroSliceSpatialPlaquette y
              (pureRGDecimate k (timeShiftConfig (1 : ZMod (rgScaleLattice k M 0)) U))) ^ 2) := by
      funext U
      rw [hfn (pureRGDecimate k U),
        hfn (pureRGDecimate k (timeShiftConfig (1 : ZMod (rgScaleLattice k M 0)) U))]
    exact hfn_eq ▸ h1
  -- 2. `zeroSliceCubicScalarPlaquette y`:
  have hcub :
      wilsonExpectation N (rgScaleLattice k M) β
        (fun U =>
          (zeroSliceCubicScalarPlaquette y (pureRGDecimate k U) -
            zeroSliceCubicScalarPlaquette y
              (pureRGDecimate k (timeShiftConfig (1 : ZMod (rgScaleLattice k M 0)) U))) ^ 2) ≤
      (4608 * (64 : ℝ) ^ k * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
    let s3 : Finset { q : Fin 3 × Fin 3 // q.1 < q.2 } := Finset.univ
    have hs3_ne : s3.Nonempty := ⟨⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩, Finset.mem_univ _⟩
    have hcard3 : (s3.card : ℝ) = 3 := by
      have hc : Fintype.card { q : Fin 3 × Fin 3 // q.1 < q.2 } = 3 := by decide
      dsimp only [s3]; rw [Finset.card_univ, hc]; norm_num
    have h3 := coarseSpatialPlaquetteAverage_fineUnitStep_diff_sq_le_m51
      hN k heven hM2 hβ hlog s3 hs3_ne (zeroSliceSpatialPlanePlaquette y)
      (fun q _ => Fin.succ_ne_zero q.1.1)
    have hfn : ∀ V : GaugeConfig N M,
        (∑ q ∈ s3,
          (plaquetteHolonomy V (zeroSliceSpatialPlanePlaquette y q)).1.trace.re / (N : ℝ)) /
        (s3.card : ℝ) = zeroSliceCubicScalarPlaquette y V := by
      intro V
      unfold zeroSliceCubicScalarPlaquette
      rw [hcard3]
      dsimp only [s3]
      rw [← Finset.sum_div]
      ring
    have hfn_eq :
        (fun U : GaugeConfig N (rgScaleLattice k M) =>
          ((∑ q ∈ s3,
              (plaquetteHolonomy (pureRGDecimate k U)
                (zeroSliceSpatialPlanePlaquette y q)).1.trace.re / (N : ℝ)) / (s3.card : ℝ) -
            (∑ q ∈ s3,
              (plaquetteHolonomy
                (pureRGDecimate k (timeShiftConfig (1 : ZMod (rgScaleLattice k M 0)) U))
                (zeroSliceSpatialPlanePlaquette y q)).1.trace.re / (N : ℝ)) /
              (s3.card : ℝ)) ^ 2) =
        (fun U =>
          (zeroSliceCubicScalarPlaquette y (pureRGDecimate k U) -
            zeroSliceCubicScalarPlaquette y
              (pureRGDecimate k (timeShiftConfig (1 : ZMod (rgScaleLattice k M 0)) U))) ^ 2) := by
      funext U
      rw [hfn (pureRGDecimate k U),
        hfn (pureRGDecimate k (timeShiftConfig (1 : ZMod (rgScaleLattice k M 0)) U))]
    exact hfn_eq ▸ h3
  -- 3. `zeroSliceOctahedralScalarPlaquette y`:
  have hoct :
      wilsonExpectation N (rgScaleLattice k M) β
        (fun U =>
          (zeroSliceOctahedralScalarPlaquette y (pureRGDecimate k U) -
            zeroSliceOctahedralScalarPlaquette y
              (pureRGDecimate k (timeShiftConfig (1 : ZMod (rgScaleLattice k M 0)) U))) ^ 2) ≤
      (4608 * (64 : ℝ) ^ k * Real.exp (stage1CancelRate N / 6)) / β ^ 2 := by
    let s12 : Finset CloverIdx := Finset.univ
    have hs12_ne : s12.Nonempty :=
      ⟨(⟨((0 : Fin 3), (1 : Fin 3)), by decide⟩, false, false), Finset.mem_univ _⟩
    have hcard12 : (s12.card : ℝ) = 12 := by
      dsimp only [s12]; rw [Finset.card_univ, card_cloverIdx]; norm_num
    have h12 := coarseSpatialPlaquetteAverage_fineUnitStep_diff_sq_le_m51
      hN k heven hM2 hβ hlog s12 hs12_ne (zeroSliceCloverPlaquette y)
      (fun c _ => Fin.succ_ne_zero c.1.1.1)
    have hfn : ∀ V : GaugeConfig N M,
        (∑ c ∈ s12,
          (plaquetteHolonomy V (zeroSliceCloverPlaquette y c)).1.trace.re / (N : ℝ)) /
        (s12.card : ℝ) = zeroSliceOctahedralScalarPlaquette y V := by
      intro V
      unfold zeroSliceOctahedralScalarPlaquette
      rw [hcard12]
      dsimp only [s12]
      rw [← Finset.sum_div]
      ring
    have hfn_eq :
        (fun U : GaugeConfig N (rgScaleLattice k M) =>
          ((∑ c ∈ s12,
              (plaquetteHolonomy (pureRGDecimate k U)
                (zeroSliceCloverPlaquette y c)).1.trace.re / (N : ℝ)) / (s12.card : ℝ) -
            (∑ c ∈ s12,
              (plaquetteHolonomy
                (pureRGDecimate k (timeShiftConfig (1 : ZMod (rgScaleLattice k M 0)) U))
                (zeroSliceCloverPlaquette y c)).1.trace.re / (N : ℝ)) / (s12.card : ℝ)) ^ 2) =
        (fun U =>
          (zeroSliceOctahedralScalarPlaquette y (pureRGDecimate k U) -
            zeroSliceOctahedralScalarPlaquette y
              (pureRGDecimate k (timeShiftConfig (1 : ZMod (rgScaleLattice k M 0)) U))) ^ 2) := by
      funext U
      rw [hfn (pureRGDecimate k U),
        hfn (pureRGDecimate k (timeShiftConfig (1 : ZMod (rgScaleLattice k M 0)) U))]
    exact hfn_eq ▸ h12
  exact ⟨hsp, hcub, hoct⟩

/-! ## Section 3: Inter-Scale Coarse Collar Amplification (`r_n → k_n`), Factor-2-Free &
`d_RG`-Free Physical-Rate `OSQuotientSpace` Construction, and Unified Intermediate-Scale Collar +
Dirichlet-Smoothness Continuum Mass-Gap Bridge -/

private theorem rgScaleLattice_apply_m51 (k : ℕ) (M : Fin 4 → ℕ) (α : Fin 4) :
    rgScaleLattice k M α = 2 ^ k * M α := by
  induction k with
  | zero => simp [rgScaleLattice]
  | succ k ih =>
      change 2 * rgScaleLattice k M α = 2 ^ (k + 1) * M α
      rw [ih, pow_succ']
      ring

private theorem pureDecimatedGaugeConfig_eq_of_foldedBoundary_m51
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ s : ℕ}
    {U₁ U₂ : GaugeConfig N (fun α => 2 * M α)}
    (hU : ∀ e' : Link4D (fun α => 2 * M α),
      IsFoldedBoundarySpatialLink (2 * M₀) (2 * s) e' → U₁ e' = U₂ e')
    {e : Link4D M} (he : IsFoldedBoundarySpatialLink M₀ s e) :
    pureDecimatedGaugeConfig U₁ e = pureDecimatedGaugeConfig U₂ e := by
  rcases he with ⟨hi, ht⟩
  have hval_lt : (e.1 0).val < M 0 := ZMod.val_lt (e.1 0)
  have hval_emb : ((embedEvenSite e.1) 0).val = 2 * (e.1 0).val := by
    unfold embedEvenSite
    exact ZMod.val_natCast_of_lt (show 2 * (e.1 0).val < 2 * M 0 by omega)
  have hval_sh : ((shiftSite (embedEvenSite e.1) e.2) 0).val = 2 * (e.1 0).val := by
    unfold shiftSite
    rw [Function.update_of_ne (Ne.symm hi), hval_emb]
  have he1 : IsFoldedBoundarySpatialLink (2 * M₀) (2 * s) (embedEvenSite e.1, e.2) := by
    refine ⟨hi, ?_⟩
    dsimp only
    rw [hval_emb]
    omega
  have he2 :
      IsFoldedBoundarySpatialLink (2 * M₀) (2 * s)
        (shiftSite (embedEvenSite e.1) e.2, e.2) := by
    refine ⟨hi, ?_⟩
    dsimp only
    rw [hval_sh]
    omega
  unfold pureDecimatedGaugeConfig
  rw [hU _ he1, hU _ he2]

private theorem pureRGDecimate_eq_of_foldedBoundary_m51
    {N : ℕ} (m : ℕ) :
    ∀ {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ s : ℕ}
      {U₁ U₂ : GaugeConfig N (rgScaleLattice m M)},
      (∀ e' : Link4D (rgScaleLattice m M),
        IsFoldedBoundarySpatialLink (2 ^ m * M₀) (2 ^ m * s) e' → U₁ e' = U₂ e') →
      ∀ {e : Link4D M}, IsFoldedBoundarySpatialLink M₀ s e →
        pureRGDecimate m U₁ e = pureRGDecimate m U₂ e := by
  induction m with
  | zero =>
      intro M _ M₀ s U₁ U₂ hU e he
      change ∀ e' : Link4D M, IsFoldedBoundarySpatialLink (1 * M₀) (1 * s) e' → U₁ e' = U₂ e' at hU
      rw [Nat.one_mul, Nat.one_mul] at hU
      exact hU e he
  | succ m ih =>
      intro M _ M₀ s U₁ U₂ hU e he
      have hp1 : 2 ^ (m + 1) * M₀ = 2 * (2 ^ m * M₀) := by rw [pow_succ']; ring
      have hp2 : 2 ^ (m + 1) * s = 2 * (2 ^ m * s) := by rw [pow_succ']; ring
      exact ih
        (fun e'' he'' =>
          pureDecimatedGaugeConfig_eq_of_foldedBoundary_m51 (M := rgScaleLattice m M)
            (fun e' he' => hU e' (by rwa [hp1, hp2])) he'')
        he

private theorem hasCoarseSpatialBoundaryCovarianceDecay_iteratedPushWeight_m51
    {N : ℕ} (m : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (M₀ s₁ s₂ : ℕ) {q : ℝ}
    {w : GaugeConfig N (rgScaleLattice m M) → ℝ}
    (hw_cont : Continuous w) (hw_pos : ∀ U, 0 < w U)
    (hw_gauge : ∀ (Γ : Site4D (rgScaleLattice m M) → SUN N) U, w (gaugeTransform Γ U) = w U)
    (hdecay :
      HasCoarseSpatialBoundaryCovarianceDecay N (rgScaleLattice m M)
        (2 ^ m * M₀) (2 ^ m * s₁) (2 ^ m * s₂) w q) :
    HasCoarseSpatialBoundaryCovarianceDecay N M M₀ s₁ s₂ (iteratedPushWeight m w) q := by
  intro h g hh_cont hg_cont hh_gauge hg_gauge hh_supp hg_supp
  have hm44 := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) m (M := M)
  let h' : GaugeConfig N (rgScaleLattice m M) → ℝ := h ∘ pureRGDecimate m
  let g' : GaugeConfig N (rgScaleLattice m M) → ℝ := g ∘ pureRGDecimate m
  have hh'_cont : Continuous h' := hh_cont.comp hm44.1.2.1
  have hg'_cont : Continuous g' := hg_cont.comp hm44.1.2.1
  have hh'_gauge : ∀ (Γ : Site4D (rgScaleLattice m M) → SUN N) U,
      h' (gaugeTransform Γ U) = h' U := by
    intro Γ U
    rcases hm44.1.2.2.2.2.1 Γ U with ⟨γ_c, hγ_c⟩
    dsimp only [h', Function.comp_apply]
    rw [hγ_c, hh_gauge]
  have hg'_gauge : ∀ (Γ : Site4D (rgScaleLattice m M) → SUN N) U,
      g' (gaugeTransform Γ U) = g' U := by
    intro Γ U
    rcases hm44.1.2.2.2.2.1 Γ U with ⟨γ_c, hγ_c⟩
    dsimp only [g', Function.comp_apply]
    rw [hγ_c, hg_gauge]
  have hh'_supp :
      ∀ U₁ U₂ : GaugeConfig N (rgScaleLattice m M),
        (∀ e' : Link4D (rgScaleLattice m M),
          IsFoldedBoundarySpatialLink (2 ^ m * M₀) (2 ^ m * s₁) e' → U₁ e' = U₂ e') →
        h' U₁ = h' U₂ :=
    fun U₁ U₂ hU => hh_supp _ _ (fun e he => pureRGDecimate_eq_of_foldedBoundary_m51 m hU he)
  have hg'_supp :
      ∀ U₁ U₂ : GaugeConfig N (rgScaleLattice m M),
        (∀ e' : Link4D (rgScaleLattice m M),
          IsFoldedBoundarySpatialLink (2 ^ m * M₀) (2 ^ m * s₂) e' → U₁ e' = U₂ e') →
        g' U₁ = g' U₂ :=
    fun U₁ U₂ hU => hg_supp _ _ (fun e he => pureRGDecimate_eq_of_foldedBoundary_m51 m hU he)
  have hbd_m := hdecay h' g' hh'_cont hg'_cont hh'_gauge hg'_gauge hh'_supp hg'_supp
  have hmom := weightedPullback_moments_pureRGDecimate_m51 m hw_cont hw_pos hw_gauge
  have hcov_eq : weightedCovariance w h' g' = weightedCovariance (iteratedPushWeight m w) h g :=
    hmom.2 hh_cont hg_cont
  have hvar_h : weightedVariance w h' = weightedVariance (iteratedPushWeight m w) h :=
    (hmom.1 hh_cont).2.1
  have hvar_g : weightedVariance w g' = weightedVariance (iteratedPushWeight m w) g :=
    (hmom.1 hg_cont).2.1
  rwa [hcov_eq, hvar_h, hvar_g] at hbd_m

private theorem iteratedPushWeight_sub_add_eq_m51
    {N : ℕ} {m r k : ℕ} (hk : m + r = k) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ) :
    iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β) =
      iteratedPushWeight m
        (iteratedPushWeight r
          (boltzmannWeight (N := N) (L := rgScaleLattice r (rgScaleLattice m M)) β)) := by
  subst hk
  funext V
  exact (((multiscaleRG_semigroup_composition_and_subHorizon_uv_convergence
    (N := N)).1 m r (M := M)).2.2 β).1 V

private theorem dyadicSubdivision_survival_of_add_eq_m51
    {N : ℕ} {m r k : ℕ} (hk : m + r = k)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β : ℝ} (hβ0 : 0 ≤ β)
    {O : GaugeConfig N M → ℝ}
    (hO_zs : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V)
    (hO_cont : Continuous O)
    {x : ℝ} (hx_nn : 0 ≤ x) (hx_lt1 : x < 1)
    (hdir_le :
      coarseUnitStepDirichletEnergy
        (iteratedPushWeight r
          (boltzmannWeight (N := N) (L := rgScaleLattice r (rgScaleLattice m M)) β))
        (O ∘ pureRGDecimate m) ≤
      2 * x *
        weightedVariance
          (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)) O) :
    Real.exp (-((x / (1 - x)) * ((2 ^ m : ℕ) : ℝ))) *
        weightedVariance
          (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)) O ≤
      weightedConnectedCorrelator
        (iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)) O 1 := by
  subst hk
  exact (dyadicSubdivision_survival_sandwich_m51 m r heven_M0 hM₀ hβ0
    hO_zs hO_gauge hO_cont).2.2.2.2.2 hx_nn hx_lt1 hdir_le

private theorem interScale_antipodalCollar_amplification_m51
    {N : ℕ} {r k : ℕ} (hrk : r ≤ k)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ}
    (heven_M0 : M 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β η : ℝ} (hβ0 : 0 ≤ β) (_hη0 : 0 ≤ η)
    (hant_r :
      HasCoarseSpatialBoundaryCovarianceDecay N (rgScaleLattice (k - r) M)
        (2 ^ (k - r) * M₀) 0 (2 ^ (k - r) * M₀)
        (iteratedPushWeight r
          (boltzmannWeight (N := N)
            (L := rgScaleLattice r (rgScaleLattice (k - r) M)) β))
        ((Real.exp (-η)) ^ (2 ^ (k - r) * M₀))) :
    let m := k - r
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
    let q_amp : ℝ := Real.exp (-η * ((2 ^ m : ℕ) : ℝ))
    HasCoarseSpatialBoundaryCovarianceDecay N M M₀ 0 M₀ wk (q_amp ^ M₀) ∧
    (∀ {O : GaugeConfig N M → ℝ},
      IsZeroSliceSpatialObservable O →
      (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V) →
      Continuous O →
      (∀ {τ : ℕ}, τ ≤ M₀ →
        0 ≤ weightedConnectedCorrelator wk O τ ∧
        weightedConnectedCorrelator wk O τ ≤ q_amp ^ τ * weightedVariance wk O) ∧
      (0 < η →
        coarseTemporalSusceptibility wk O ≤
          ((1 + q_amp) / (1 - q_amp)) * weightedVariance wk O ∧
        ∀ {μ_RG : ℝ}, 0 ≤ μ_RG → μ_RG < η * ((2 ^ m : ℕ) : ℝ) →
          coarseMassTiltedSusceptibility wk μ_RG O ≤
            ((1 + Real.exp μ_RG * q_amp) / (1 - Real.exp μ_RG * q_amp)) *
              weightedVariance wk O) ∧
      (∀ {γ_phys a : ℝ}, 0 ≤ a → γ_phys * (((2 ^ r : ℕ) : ℝ) * a) ≤ η →
        ∀ {τ : ℕ}, τ ≤ M₀ →
          weightedConnectedCorrelator wk O τ ≤
            Real.exp (-γ_phys * (((2 ^ k * τ : ℕ) : ℝ) * a)) * weightedVariance wk O)) := by
  intro m wk q_amp
  have hmr : m + r = k := Nat.sub_add_cancel hrk
  let M_m := rgScaleLattice m M
  have hcore_r :=
    (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) r (M := M_m)).2.1
      (continuous_boltzmannWeight β) (boltzmannWeight_pos β)
      (fun Γ U => by unfold boltzmannWeight; rw [wilsonAction_gaugeTransform])
  have hpow_q : (Real.exp (-η)) ^ (2 ^ m * M₀) = q_amp ^ M₀ := by
    dsimp only [q_amp]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hant_r' :
      HasCoarseSpatialBoundaryCovarianceDecay N M_m
        (2 ^ m * M₀) (2 ^ m * 0) (2 ^ m * M₀)
        (iteratedPushWeight r (boltzmannWeight (N := N) (L := rgScaleLattice r M_m) β))
        (q_amp ^ M₀) := by
    dsimp only [M_m, m]
    rw [Nat.mul_zero, ← hpow_q]
    exact hant_r
  have hant_k : HasCoarseSpatialBoundaryCovarianceDecay N M M₀ 0 M₀ wk (q_amp ^ M₀) := by
    dsimp only [wk]
    rw [iteratedPushWeight_sub_add_eq_m51 hmr β]
    exact hasCoarseSpatialBoundaryCovarianceDecay_iteratedPushWeight_m51 m M₀ 0 M₀
      hcore_r.1 hcore_r.2.1 hcore_r.2.2.2.1 hant_r'
  refine ⟨hant_k, fun {O} hO_zs hO_gauge hO_cont => ?_⟩
  have hm45 :=
    (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := M)).2.1 k heven_M0 hM₀ hβ0 hO_zs hO_gauge hO_cont
  have hq_pos : 0 < q_amp := Real.exp_pos _
  have hm50_ant :=
    (coarseEffectiveRG_physicalBlockCollar_and_transverseIsotropy_reduction (N := N)).1.2
      k heven_M0 hM₀ hβ0 (le_of_lt hq_pos) hO_zs hO_gauge hO_cont hant_k
  refine ⟨fun {τ} hτ => ⟨hm45.2.1 τ, hm50_ant.1 hτ⟩, fun hη_pos => ?_, fun {γ_phys a} ha0 hγη {τ} hτ => ?_⟩
  · have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have hq_lt1 : q_amp < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    rcases hm50_ant.2 hq_lt1 with ⟨hchi_t, hchi_m⟩
    refine ⟨hchi_t, fun {μ_RG} hμ_nn hμ_lt => hchi_m hq_pos hμ_nn ?_⟩
    dsimp only [q_amp]
    rw [Real.log_exp]
    linarith
  · have hVk_nn : 0 ≤ weightedVariance wk O := by
      have hC0 : weightedConnectedCorrelator wk O 0 = weightedVariance wk O := by
        dsimp only [wk]
        rw [hm45.1.2.1, hm45.1.2.2 0, Nat.mul_zero]
        unfold sliceConnectedCorrelator wilsonVariance
        simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
      exact hC0 ▸ hm45.2.1 0
    have hpow_mr : ((2 ^ m : ℕ) : ℝ) * ((2 ^ r : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
      norm_cast
      rw [← pow_add, hmr]
    have hrate :
        γ_phys * (((2 ^ k : ℕ) : ℝ) * a) ≤ η * ((2 ^ m : ℕ) : ℝ) := by
      calc γ_phys * (((2 ^ k : ℕ) : ℝ) * a)
          = (γ_phys * (((2 ^ r : ℕ) : ℝ) * a)) * ((2 ^ m : ℕ) : ℝ) := by
              rw [← hpow_mr]; ring
        _ ≤ η * ((2 ^ m : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hγη (Nat.cast_nonneg _)
    have hq_pow_le :
        q_amp ^ τ ≤ Real.exp (-γ_phys * (((2 ^ k * τ : ℕ) : ℝ) * a)) := by
      dsimp only [q_amp]
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hm_tau := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg τ)
      have hrw :
          (γ_phys * (((2 ^ k : ℕ) : ℝ) * a)) * (τ : ℝ) =
            γ_phys * (((2 ^ k * τ : ℕ) : ℝ) * a) := by
        push_cast; ring
      linarith
    exact (hm50_ant.1 hτ).trans (mul_le_mul_of_nonneg_right hq_pow_le hVk_nn)

private theorem sub_tendsto_atTop_of_div_tendsto_zero_m51
    {rseq kseq : ℕ → ℕ}
    (hk_top : Tendsto kseq atTop atTop)
    (hdiv0 : Tendsto (fun n => ((rseq n : ℕ) : ℝ) / ((kseq n : ℕ) : ℝ)) atTop (nhds 0)) :
    (∀ᶠ n in atTop, rseq n ≤ kseq n) ∧
    Tendsto (fun n => kseq n - rseq n) atTop atTop := by
  have hlt_half :
      ∀ᶠ n in atTop, ((rseq n : ℕ) : ℝ) / ((kseq n : ℕ) : ℝ) < (1 / 2 : ℝ) :=
    hdiv0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have h2r_lt : ∀ᶠ n in atTop, 2 * rseq n < kseq n := by
    filter_upwards [hk_top.eventually_ge_atTop 2, hlt_half] with n hk2 hhalf
    have hk_pos : (0 : ℝ) < (kseq n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_lt : ((rseq n : ℕ) : ℝ) < (1 / 2 : ℝ) * (kseq n : ℝ) :=
      (div_lt_iff₀ hk_pos).mp hhalf
    have h2 : ((2 * rseq n : ℕ) : ℝ) < (kseq n : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  refine ⟨h2r_lt.mono fun n hn => by omega, ?_⟩
  rw [Filter.tendsto_atTop]
  intro R
  filter_upwards [hk_top.eventually_ge_atTop (2 * R), h2r_lt] with n hkR h2r
  omega

private theorem canonical_uvScales_admissible_m51
    {N : ℕ} (hN1 : 1 ≤ N) {Λ_L d_RG : ℝ} (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG)
    {βseq : ℕ → ℝ} (hβ_top : Tendsto βseq atTop atTop) :
    let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
    let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
    ((∀ᶠ n in atTop, 0 ≤ kseq n) ∧ Tendsto (fun n => kseq n - 0) atTop atTop) ∧
    ((∀ᶠ n in atTop, halfUVPerturbativeRGScale N (βseq n) ≤ kseq n) ∧
      Tendsto (fun n => kseq n - halfUVPerturbativeRGScale N (βseq n)) atTop atTop) ∧
    ((∀ᶠ n in atTop, uvPerturbativeRGScale N (βseq n) ≤ kseq n) ∧
      Tendsto (fun n => kseq n - uvPerturbativeRGScale N (βseq n)) atTop atTop) := by
  intro aseq kseq
  have hk_top : Tendsto kseq atTop atTop :=
    (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.2.1
      hN1 hΛ hd_RG hβ_top
  have hhalf_div0 :
      Tendsto
        (fun n => ((halfUVPerturbativeRGScale N (βseq n) : ℕ) : ℝ) / ((kseq n : ℕ) : ℝ))
        atTop (nhds 0) :=
    (((halfUVPerturbativeRGScale_window_and_asymptotics_m51 N).2.2.2 hN1 hΛ hd_RG).2).comp hβ_top
  have huv_div0 :
      Tendsto
        (fun n => ((uvPerturbativeRGScale N (βseq n) : ℕ) : ℝ) / ((kseq n : ℕ) : ℝ))
        atTop (nhds 0) :=
    (((asymptoticFreedom_dyadicPhysicalRGScale_and_uvPerturbative_antiScreening
      (N := N)).2.1.2.2.2 hN1 hΛ hd_RG).2).comp hβ_top
  exact ⟨⟨Filter.Eventually.of_forall fun _ => Nat.zero_le _, by simpa using hk_top⟩,
    sub_tendsto_atTop_of_div_tendsto_zero_m51 hk_top hhalf_div0,
    sub_tendsto_atTop_of_div_tendsto_zero_m51 hk_top huv_div0⟩

private theorem two_mul_two_pow_sub_one_m51 {k : ℕ} (hk1 : 1 ≤ k) :
    2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
  rcases Nat.exists_eq_add_of_le hk1 with ⟨m, rfl⟩
  simp only [Nat.add_sub_cancel_left]
  rw [add_comm 1 m, pow_succ']
  omega

private theorem two_pow_sub_one_lt_two_pow_two_mul_m51 (k M₀ : ℕ) (hM₀ : 1 ≤ M₀) :
    2 ^ (k - 1) < 2 ^ k * (2 * M₀) := by
  have hk_le : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le k 1)
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  nlinarith

private theorem half_window_le_fine_half_m51 {k M₀ r : ℕ}
    (hk1 : 1 ≤ k) (_hM02 : 2 ≤ M₀) (hr : r + 1 ≤ M₀) :
    (r * 2 ^ k + 1) / 2 + max (2 ^ (k - 1)) (2 ^ (k - 1)) ≤ 2 ^ k * M₀ := by
  rw [max_self]
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hdiv2 : 2 * ((r * 2 ^ k + 1) / 2) ≤ r * 2 ^ k + 1 := Nat.mul_div_le _ 2
  have h2m : 2 * (2 ^ (k - 1)) = 2 ^ k := by
    rw [two_mul, two_mul_two_pow_sub_one_m51 hk1]
  have hsum2 :
      2 * ((r * 2 ^ k + 1) / 2 + 2 ^ (k - 1)) ≤ 2 * (2 ^ k * M₀) := by
    have hr2 : r + 2 ≤ 2 * M₀ := by omega
    have hmul_le : (r + 2) * 2 ^ k ≤ (2 * M₀) * 2 ^ k := Nat.mul_le_mul_right _ hr2
    nlinarith
  omega

private theorem wilsonVariance_timeShiftConfig_m51
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ)
    (t : ZMod (L 0)) (F : GaugeConfig N L → ℝ) :
    wilsonVariance N L β (fun U => F (timeShiftConfig t U)) = wilsonVariance N L β F := by
  unfold wilsonVariance
  rw [wilsonExpectation_timeShiftConfig β t F]
  exact wilsonExpectation_timeShiftConfig β t (fun U => (F U - wilsonExpectation N L β F) ^ 2)

private theorem chargeConjConfig_timeShiftConfig_m51
    {N : ℕ} {L : Fin 4 → ℕ} (t : ZMod (L 0)) (U : GaugeConfig N L) :
    chargeConjConfig (timeShiftConfig t U) = timeShiftConfig t (chargeConjConfig U) := by
  funext ⟨x, μ⟩
  simp [chargeConjConfig, timeShiftConfig_apply]

private theorem inv_sqrt_sq_mul_le_one_m51 {v : ℝ} (hv : 0 ≤ v) :
    ((Real.sqrt v)⁻¹) ^ 2 * v ≤ 1 := by
  rcases eq_or_lt_of_le hv with rfl | hpos
  · simp
  · rw [inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]

private theorem inv_sqrt_sq_mul_eq_div_m51 {v : ℝ} (hv : 0 < v) (x : ℝ) :
    ((Real.sqrt v)⁻¹) ^ 2 * x = x / v := by
  rw [inv_pow, Real.sq_sqrt (le_of_lt hv), div_eq_inv_mul]

private theorem le_of_sq_le_sq_nonneg_m51 {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
    _ ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt h
    _ = b := Real.sqrt_sq hb

private theorem logConvex_pow_lower_bound_m51 {g : ℕ → ℝ}
    (hnn : ∀ r : ℕ, 0 ≤ g r)
    (h01 : (g 0) ^ 2 ≤ g 1)
    (hlc : ∀ r : ℕ, (g (r + 1)) ^ 2 ≤ g r * g (r + 2)) :
    ∀ r : ℕ, (g 0) ^ (r + 1) ≤ g r := by
  by_cases hg0 : g 0 = 0
  · intro r; rw [hg0, zero_pow (Nat.succ_ne_zero r)]; exact hnn r
  · have hg0_pos : 0 < g 0 := lt_of_le_of_ne (hnn 0) (Ne.symm hg0)
    have hpair : ∀ r : ℕ,
        0 < g r ∧ (g 0) ^ (r + 1) ≤ g r ∧ g 0 * g r ≤ g (r + 1) := by
      intro r
      induction r with
      | zero =>
          exact ⟨hg0_pos, by simp, by simpa only [sq] using h01⟩
      | succ r ih =>
          rcases ih with ⟨hgr_pos, hpow_r, hstep_r⟩
          have hgr1_pos : 0 < g (r + 1) :=
            lt_of_lt_of_le (mul_pos hg0_pos hgr_pos) hstep_r
          have hpow_r1 : (g 0) ^ (r + 2) ≤ g (r + 1) := by
            calc (g 0) ^ (r + 2)
                = g 0 * (g 0) ^ (r + 1) := by rw [pow_succ']
              _ ≤ g 0 * g r := mul_le_mul_of_nonneg_left hpow_r (le_of_lt hg0_pos)
              _ ≤ g (r + 1) := hstep_r
          have hstep_r1 : g 0 * g (r + 1) ≤ g (r + 2) := by
            have hm : (g 0 * g (r + 1)) * g r ≤ g (r + 2) * g r := by
              calc (g 0 * g (r + 1)) * g r
                  = (g 0 * g r) * g (r + 1) := by ring
                _ ≤ g (r + 1) * g (r + 1) :=
                    mul_le_mul_of_nonneg_right hstep_r (le_of_lt hgr1_pos)
                _ = (g (r + 1)) ^ 2 := (sq _).symm
                _ ≤ g r * g (r + 2) := hlc r
                _ = g (r + 2) * g r := mul_comm _ _
            exact le_of_mul_le_mul_right hm hgr_pos
          exact ⟨hgr1_pos, hpow_r1, hstep_r1⟩
    exact fun r => (hpair r).2.1

private theorem logConvex_unit0_pow_lower_bound_m51 {g : ℕ → ℝ}
    (h0 : g 0 = 1) (h1_pos : 0 < g 1)
    (hlc : ∀ r : ℕ, 1 ≤ r → (g r) ^ 2 ≤ g (r - 1) * g (r + 1)) :
    ∀ r : ℕ, (g 1) ^ r ≤ g r := by
  have hpair : ∀ r : ℕ, 0 < g r ∧ (g 1) ^ r ≤ g r ∧ g 1 * g r ≤ g (r + 1) := by
    intro r
    induction r with
    | zero =>
        refine ⟨by rw [h0]; exact zero_lt_one, by simp [h0], by simp [h0]⟩
    | succ r ih =>
        rcases ih with ⟨hgr_pos, hpow_r, hstep_r⟩
        have hgr1_pos : 0 < g (r + 1) := lt_of_lt_of_le (mul_pos h1_pos hgr_pos) hstep_r
        have hpow_r1 : (g 1) ^ (r + 1) ≤ g (r + 1) := by
          calc (g 1) ^ (r + 1)
              = g 1 * (g 1) ^ r := by rw [pow_succ']
            _ ≤ g 1 * g r := mul_le_mul_of_nonneg_left hpow_r (le_of_lt h1_pos)
            _ ≤ g (r + 1) := hstep_r
        have hstep_r1 : g 1 * g (r + 1) ≤ g (r + 2) := by
          have hlc_r1 := hlc (r + 1) (Nat.succ_le_succ (Nat.zero_le r))
          simp only [Nat.add_sub_cancel] at hlc_r1
          have hm : (g 1 * g (r + 1)) * g r ≤ g (r + 2) * g r := by
            calc (g 1 * g (r + 1)) * g r
                = (g 1 * g r) * g (r + 1) := by ring
              _ ≤ g (r + 1) * g (r + 1) :=
                  mul_le_mul_of_nonneg_right hstep_r (le_of_lt hgr1_pos)
              _ = (g (r + 1)) ^ 2 := (sq _).symm
              _ ≤ g r * g (r + 2) := hlc_r1
              _ = g (r + 2) * g r := mul_comm _ _
          exact le_of_mul_le_mul_right hm hgr_pos
        exact ⟨hgr1_pos, hpow_r1, hstep_r1⟩
  exact fun r => (hpair r).2.1

private theorem varianceNormalized_interScaleCollar_osQuotient_m51
    {N : ℕ} (hN : 2 ≤ N)
    {Λ_L d_RG γ_phys : ℝ}
    (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG) (hγ_pos : 0 < γ_phys)
    {ι : Type*} [Fintype ι]
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (M0_seq Ls_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ls_seq n)]
    (r_seq : ℕ → ℕ) (η_seq : ℕ → ℝ) :
    let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
    let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
    let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (Ls_seq n)
    let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
    let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
    let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
    ∀ (O_ch : ∀ n, ι → GaugeConfig N (Mseq_c n) → ℝ),
      (∀ n α, IsZeroSliceSpatialObservable (O_ch n α)) →
      (∀ n α (γ : Site4D (Mseq_c n) → SUN N) V, O_ch n α (gaugeTransform γ V) = O_ch n α V) →
      (∀ n α, Continuous (O_ch n α)) →
      Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
      Tendsto (fun n => ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n) atTop atTop →
      (∀ᶠ n in atTop,
        r_seq n ≤ kseq n ∧
        γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) * aseq n) ≤ η_seq n ∧
        HasCoarseSpatialBoundaryCovarianceDecay N
          (rgScaleLattice (kseq n - r_seq n) (Mseq_c n))
          (2 ^ (kseq n - r_seq n) * M0_seq n) 0 (2 ^ (kseq n - r_seq n) * M0_seq n)
          (iteratedPushWeight (r_seq n)
            (boltzmannWeight (N := N)
              (L := rgScaleLattice (r_seq n)
                (rgScaleLattice (kseq n - r_seq n) (Mseq_c n)))
              (βseq n)))
          ((Real.exp (-η_seq n)) ^ (2 ^ (kseq n - r_seq n) * M0_seq n))) →
      let O_ext : ∀ n, Option ι → GaugeConfig N (Mseq_c n) → ℝ :=
        fun n o => Option.elim o (O_oct n) (O_ch n)
      let F_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
        fun n o U =>
          O_ext n o
            (pureRGDecimate (kseq n)
              (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
      let Z_var : ℕ → Option ι → ℝ :=
        fun n o => (Real.sqrt (weightedVariance (wk_seq n) (O_ext n o)))⁻¹
      (∀ᶠ n in atTop,
        ∀ {O : GaugeConfig N (Mseq_c n) → ℝ},
          IsZeroSliceSpatialObservable O →
          (∀ (γ : Site4D (Mseq_c n) → SUN N) (V : GaugeConfig N (Mseq_c n)),
            O (gaugeTransform γ V) = O V) →
          Continuous O →
          ∀ {τ : ℕ}, τ ≤ M0_seq n →
            0 ≤ weightedConnectedCorrelator (wk_seq n) O τ ∧
            weightedConnectedCorrelator (wk_seq n) O τ ≤
              Real.exp (-γ_phys * (((2 ^ (kseq n) * τ : ℕ) : ℝ) * aseq n)) *
                weightedVariance (wk_seq n) O) ∧
      ∃ (φ : ℕ → ℕ) (δ_RG : ℝ)
        (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B),
        StrictMono φ ∧
        d_RG / 2 ≤ δ_RG ∧
        δ_RG ≤ d_RG ∧
        Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
        (∀ (o₁ o₂ : Option ι) (r : ℕ),
          Tendsto
            (fun j =>
              (Z_var (φ j) o₁ * Z_var (φ j) o₂) *
                osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                  (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
            atTop (nhds (Γ o₁ o₂ r))) ∧
        (∀ (o₁ o₂ : Option ι) (r : ℕ),
          |Γ o₁ o₂ r| ≤ Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * δ_RG))) ∧
        (∀ o : Option ι,
          IsStieltjesHankelPositiveCorrelator (Γ o o) ∧
            IsContinuumOSCorrelator (Γ o o) ∧
            Antitone (Γ o o) ∧
            0 ≤ Γ o o 0 ∧
            Γ o o 0 ≤ Real.exp (-γ_phys * δ_RG) ∧
            (Γ o o 0) ^ 2 ≤ Γ o o 1 ∧
            ∀ r : ℕ, (Γ o o 0) ^ (r + 1) ≤ Γ o o r) ∧
        (∀ Ψ : OSQuotientSpace hΓ,
          0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
        (∀ o : Option ι, osQuotientNormSq hΓ (osChannelClass hΓ o) = Γ o o 0) ∧
        (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
        (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
            osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
        (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
          osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
            osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
        (∀ (o₁ o₂ : Option ι) (r : ℕ),
          osQuotientInner hΓ (osChannelClass hΓ o₁)
            (osQuotientShift hΓ hbd r (osChannelClass hΓ o₂)) = (Γ o₁ o₂ r : ℂ)) ∧
        (∀ α : ι,
          (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
            O_ch n α (chargeConjConfig V) = -O_ch n α V) →
          ∀ r : ℕ,
            Γ none (some α) r = 0 ∧
            osQuotientInner hΓ (osChannelClass hΓ none)
              (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) ∧
        osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-γ_phys * δ_RG) ∧
        (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
            Real.exp (-2 * γ_phys * ((r : ℝ) * δ_RG)) * osQuotientNormSq hΓ Ψ) ∧
        ((osChannelClass hΓ none ≠ 0 ↔ 0 < Γ none none 0) ∧
          (0 < Γ none none 0 ↔
            ∃ c_RG : ℝ, 0 < c_RG ∧
              ∀ᶠ j in atTop,
                c_RG * weightedVariance (wk_seq (φ j)) (O_oct (φ j)) ≤
                  weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1)) ∧
        (∀ o : Option ι,
          osChannelClass hΓ o ≠ 0 →
            Γ o o 0 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
            (∀ r : ℕ, osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
            (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
              osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
                Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                  osQuotientNormSq hΓ Ψ) ∧
            0 < γ_phys ∧
            γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
            osQuotientSpectralGap hΓ hbd δ_RG ≤ (-Real.log (Γ o o 0)) / δ_RG) := by
  intro aseq kseq Mseq_c Lk_seq wk_seq O_oct O_ch hOch_zs hOch_gauge hOch_cont
    hphys_time hphys_space hcollar_ev O_ext F_ext Z_var
  have hN1 : 1 ≤ N := by omega
  have hk_top : Tendsto kseq atTop atTop :=
    (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.2.1
      hN1 hΛ hd_RG hβ_top
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ n in atTop, 0 < aseq n :=
    (hβ_top.eventually_gt_atTop 0).mono fun n hβn => twoLoopLatticeSpacing_pos hN1 hΛ hβn
  have hwin_ev : ∀ᶠ n in atTop,
      d_RG / 2 < ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ∧
        ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ≤ d_RG :=
    (ha_pos_ev.and ((ha0.eventually (gt_mem_nhds hd_RG)).mono fun _ h => le_of_lt h)).mono
      fun _ ⟨hp, hle⟩ =>
        (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.1 hp hle
  have hM0_top : Tendsto M0_seq atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    filter_upwards [hphys_time.eventually_ge_atTop (2 * ((R : ℝ) + 1) * d_RG), hwin_ev]
      with n hpt hwn
    have hprod : ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n =
        (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by
      push_cast; ring
    have hle_d :
        (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤
          (2 * (M0_seq n : ℝ)) * d_RG :=
      mul_le_mul_of_nonneg_left hwn.2 (by positivity)
    have h1 : 2 * ((R : ℝ) + 1) ≤ 2 * (M0_seq n : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hd_RG
    exact_mod_cast (show (R : ℝ) ≤ (M0_seq n : ℝ) by linarith)
  have hLs_top : Tendsto Ls_seq atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    filter_upwards [hphys_space.eventually_ge_atTop (((R : ℝ) + 1) * d_RG), hwin_ev]
      with n hps hwn
    have hprod : ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n =
        (Ls_seq n : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by
      push_cast; ring
    have hle_d :
        (Ls_seq n : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤ (Ls_seq n : ℝ) * d_RG :=
      mul_le_mul_of_nonneg_left hwn.2 (Nat.cast_nonneg _)
    have h1 : (R : ℝ) + 1 ≤ (Ls_seq n : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hd_RG
    exact_mod_cast (show (R : ℝ) ≤ (Ls_seq n : ℝ) by linarith)
  have hclust_ev :
      ∀ᶠ n in atTop,
        ∀ {O : GaugeConfig N (Mseq_c n) → ℝ},
          IsZeroSliceSpatialObservable O →
          (∀ (γ : Site4D (Mseq_c n) → SUN N) (V : GaugeConfig N (Mseq_c n)),
            O (gaugeTransform γ V) = O V) →
          Continuous O →
          ∀ {τ : ℕ}, τ ≤ M0_seq n →
            0 ≤ weightedConnectedCorrelator (wk_seq n) O τ ∧
            weightedConnectedCorrelator (wk_seq n) O τ ≤
              Real.exp (-γ_phys * (((2 ^ (kseq n) * τ : ℕ) : ℝ) * aseq n)) *
                weightedVariance (wk_seq n) O := by
    filter_upwards [hM0_top.eventually_ge_atTop 2, hβ_top.eventually_ge_atTop 0,
      ha_pos_ev, hcollar_ev] with n hM02 hβ0 ha_pos ⟨hrk, hγη, hant_r⟩
    have hη_nn : 0 ≤ η_seq n :=
      le_trans (mul_nonneg (le_of_lt hγ_pos) (mul_nonneg (Nat.cast_nonneg _) (le_of_lt ha_pos))) hγη
    have hamp := interScale_antipodalCollar_amplification_m51 hrk
      (rfl : Mseq_c n 0 = 2 * M0_seq n) hM02 hβ0 hη_nn hant_r
    intro O hO_zs hO_gauge hO_cont τ hτ
    exact ⟨((hamp.2 hO_zs hO_gauge hO_cont).1 hτ).1,
      (hamp.2 hO_zs hO_gauge hO_cont).2.2 (le_of_lt ha_pos) hγη hτ⟩
  have hwin_Icc_ev :
      ∀ᶠ n in atTop, ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ∈ Set.Icc (d_RG / 2) d_RG :=
    hwin_ev.mono fun _ ⟨h1, h2⟩ => ⟨le_of_lt h1, h2⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hwin_Icc_ev
  obtain ⟨δ_RG, ⟨hδ_lo, hδ_hi⟩, φ₀, hφ₀_mono, hφ₀_lim⟩ :=
    isCompact_Icc.tendsto_subseq
      (x := fun m : ℕ => ((2 ^ (kseq (m + N₀)) : ℕ) : ℝ) * aseq (m + N₀))
      (fun m => hN₀ (m + N₀) (Nat.le_add_left N₀ m))
  let φ₁ : ℕ → ℕ := fun j => φ₀ j + N₀
  have hφ₁_mono : StrictMono φ₁ := fun a b hab => Nat.add_lt_add_right (hφ₀_mono hab) N₀
  have hmesh_φ₁ :
      Tendsto (fun j => ((2 ^ (kseq (φ₁ j)) : ℕ) : ℝ) * aseq (φ₁ j)) atTop (nhds δ_RG) :=
    hφ₀_lim
  have hδ_pos : 0 < δ_RG := lt_of_lt_of_le (half_pos hd_RG) hδ_lo
  have hOext_zs : ∀ n o, IsZeroSliceSpatialObservable (O_ext n o) := by
    intro n o; cases o with
    | none => exact isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
    | some α => exact hOch_zs n α
  have hOext_gauge : ∀ n o (γ : Site4D (Mseq_c n) → SUN N) V,
      O_ext n o (gaugeTransform γ V) = O_ext n o V := by
    intro n o; cases o with
    | none => exact zeroSliceOctahedralScalarPlaquette_gaugeTransform (0 : Site4D (Mseq_c n))
    | some α => exact hOch_gauge n α
  have hOext_cont : ∀ n o, Continuous (O_ext n o) := by
    intro n o; cases o with
    | none => exact continuous_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
    | some α => exact hOch_cont n α
  let F0_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
    fun n o => O_ext n o ∘ pureRGDecimate (kseq n)
  have hF0_zs : ∀ n o, IsZeroSliceSpatialObservable (F0_ext n o) := fun n o =>
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := Mseq_c n)).1 (kseq n)).1 (hOext_zs n o)
  have hF0_cont : ∀ n o, Continuous (F0_ext n o) := fun n o =>
    (hOext_cont n o).comp
      (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) (kseq n) (M := Mseq_c n)).1.2.1
  have hF0_gauge : ∀ n o Γ U, F0_ext n o (gaugeTransform Γ U) = F0_ext n o U := by
    intro n o Γ U
    rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) (kseq n) (M := Mseq_c n)).1.2.2.2.2.1 Γ U with ⟨γ_c, hγ⟩
    dsimp only [F0_ext, Function.comp_apply]
    rw [hγ, hOext_gauge n o]
  let rseq_all : ℕ → Option ι → ℕ := fun n _ => 2 ^ (kseq n - 1)
  have hFext_win : ∀ (n : ℕ) (o : Option ι),
      IsMultiTimePosWindowObservable (rseq_all n o) (F_ext n o) := by
    intro n o
    have h0 : IsMultiTimePosWindowObservable 0 (F0_ext n o) :=
      isMultiTimePosWindowObservable_of_zeroSlice (hF0_zs n o) (hF0_cont n o) (hF0_gauge n o)
    have hLk0 : Lk_seq n 0 = 2 ^ (kseq n) * (2 * M0_seq n) :=
      rgScaleLattice_apply_m51 (kseq n) (Mseq_c n) 0
    have hM0_ge1 : 1 ≤ M0_seq n := NeZero.pos (M0_seq n)
    have haL : 2 ^ (kseq n - 1) + 0 < Lk_seq n 0 := by
      rw [hLk0, Nat.add_zero]
      exact two_pow_sub_one_lt_two_pow_two_mul_m51 (kseq n) (M0_seq n) hM0_ge1
    have hts := h0.timeShift (2 ^ (kseq n - 1)) haL
    rw [Nat.add_zero] at hts
    exact hts
  have hFext_eval : ∀ {n : ℕ}, 1 ≤ kseq n → 2 ≤ M0_seq n → 0 ≤ βseq n →
      ∀ (o : Option ι),
        wilsonVariance N (Lk_seq n) (βseq n) (F_ext n o) =
          weightedVariance (wk_seq n) (O_ext n o) ∧
        ∀ (r : ℕ),
          osCorrelator N (Lk_seq n) (βseq n) (F_ext n o) (r * 2 ^ (kseq n)) =
            weightedConnectedCorrelator (wk_seq n) (O_ext n o) (r + 1) := by
    intro n hk1 hM02 hβ0 o
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 hβ0
        (hOext_zs n o) (hOext_gauge n o) (hOext_cont n o)
    have hvar :
        wilsonVariance N (Lk_seq n) (βseq n) (F_ext n o) =
          weightedVariance (wk_seq n) (O_ext n o) := by
      change wilsonVariance N (Lk_seq n) (βseq n)
        (fun U => F0_ext n o (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U)) = _
      rw [wilsonVariance_timeShiftConfig_m51, ← hm45_os.1.2.1]
    refine ⟨hvar, fun r => ?_⟩
    have heven_fine : Lk_seq n 0 = 2 * (2 ^ (kseq n) * M0_seq n) := by
      dsimp only [Lk_seq]
      rw [rgScaleLattice_apply_m51 (kseq n) (Mseq_c n) 0]
      change 2 ^ (kseq n) * (2 * M0_seq n) = 2 * (2 ^ (kseq n) * M0_seq n)
      ring
    unfold osCorrelator
    change osCrossCorrelator N (Lk_seq n) (βseq n)
      (fun U => F0_ext n o (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
      (fun U => F0_ext n o (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
      (r * 2 ^ (kseq n)) = _
    rw [osCrossCorrelator_timeShift]
    change osCorrelator N (Lk_seq n) (βseq n) (F0_ext n o)
      (2 ^ (kseq n - 1) + 2 ^ (kseq n - 1) + r * 2 ^ (kseq n)) = _
    have hlag : 2 ^ (kseq n - 1) + 2 ^ (kseq n - 1) + r * 2 ^ (kseq n) =
        2 ^ (kseq n) * (r + 1) := by
      rw [two_mul_two_pow_sub_one_m51 hk1]; ring
    rw [hlag,
      osCorrelator_eq_sliceConnectedCorrelator heven_fine (βseq n) (hF0_zs n o) (hF0_cont n o),
      ← hm45_os.1.2.2 (r + 1)]
  let L_φ₁ : ℕ → Fin 4 → ℕ := fun j => Lk_seq (φ₁ j)
  let Mfine_φ₁ : ℕ → ℕ := fun j => 2 ^ (kseq (φ₁ j)) * M0_seq (φ₁ j)
  have heven_φ₁ : ∀ j, L_φ₁ j 0 = 2 * Mfine_φ₁ j := by
    intro j
    dsimp only [L_φ₁, Lk_seq, Mfine_φ₁]
    rw [rgScaleLattice_apply_m51 (kseq (φ₁ j)) (Mseq_c (φ₁ j)) 0]
    change 2 ^ (kseq (φ₁ j)) * (2 * M0_seq (φ₁ j)) = 2 * (2 ^ (kseq (φ₁ j)) * M0_seq (φ₁ j))
    ring
  have hβ_φ₁ : Tendsto (fun j => βseq (φ₁ j)) atTop atTop :=
    hβ_top.comp hφ₁_mono.tendsto_atTop
  have hphys_vol_φ₁ : ∀ μ : Fin 4,
      Tendsto (fun j => (L_φ₁ j μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq (φ₁ j))) atTop atTop := by
    intro μ
    by_cases hμ : μ = 0
    · subst hμ
      have h0 : (fun j => (L_φ₁ j 0 : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq (φ₁ j))) =
          fun j => ((2 ^ (kseq (φ₁ j)) * (2 * M0_seq (φ₁ j)) : ℕ) : ℝ) * aseq (φ₁ j) := by
        funext j; dsimp only [L_φ₁, Lk_seq, aseq]
        rw [rgScaleLattice_apply_m51 (kseq (φ₁ j)) (Mseq_c (φ₁ j)) 0]
      rw [h0]; exact hphys_time.comp hφ₁_mono.tendsto_atTop
    · have hMc : ∀ j, Mseq_c (φ₁ j) μ = Ls_seq (φ₁ j) := by
        intro j; dsimp only [Mseq_c]; fin_cases μ <;> first | contradiction | rfl
      have hs : (fun j => (L_φ₁ j μ : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq (φ₁ j))) =
          fun j => ((2 ^ (kseq (φ₁ j)) * Ls_seq (φ₁ j) : ℕ) : ℝ) * aseq (φ₁ j) := by
        funext j; dsimp only [L_φ₁, Lk_seq, aseq]
        rw [rgScaleLattice_apply_m51 (kseq (φ₁ j)) (Mseq_c (φ₁ j)) μ, hMc j]
      rw [hs]; exact hphys_space.comp hφ₁_mono.tendsto_atTop
  have hR_phys_φ₁ :
      ∃ R_phys : ℝ, 0 ≤ R_phys ∧ ∀ᶠ j in atTop,
        ∀ o : Option ι,
          (rseq_all (φ₁ j) o : ℝ) * twoLoopLatticeSpacing N Λ_L (βseq (φ₁ j)) ≤ R_phys := by
    refine ⟨d_RG, le_of_lt hd_RG, ?_⟩
    filter_upwards [(hφ₁_mono.tendsto_atTop.eventually (ha_pos_ev.and hwin_ev))]
      with j ⟨ha_pos, _, hle_d⟩ o
    dsimp only [rseq_all]
    have hpow_le :
        ((2 ^ (kseq (φ₁ j) - 1) : ℕ) : ℝ) ≤ ((2 ^ (kseq (φ₁ j)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le (kseq (φ₁ j)) 1)
    exact (mul_le_mul_of_nonneg_right hpow_le (le_of_lt ha_pos)).trans hle_d
  have hZvar_bds_ev :
      ∀ᶠ n in atTop,
        ∀ o : Option ι,
          (Z_var n o) ^ 2 * wilsonVariance N (Lk_seq n) (βseq n) (F_ext n o) ≤ 1 ∧
          ∀ {r : ℕ}, r + 1 ≤ M0_seq n →
            0 ≤ (Z_var n o) ^ 2 *
              osCorrelator N (Lk_seq n) (βseq n) (F_ext n o) (r * 2 ^ (kseq n)) ∧
            (Z_var n o) ^ 2 *
              osCorrelator N (Lk_seq n) (βseq n) (F_ext n o) (r * 2 ^ (kseq n)) ≤
              Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n))) := by
    filter_upwards [hk_top.eventually_ge_atTop 1, hM0_top.eventually_ge_atTop 2,
      hβ_top.eventually_ge_atTop 0, hclust_ev]
      with n hk1 hM02 hβ0 hcoarse_cl o
    rcases hFext_eval hk1 hM02 hβ0 o with ⟨hvar_eq, hos_eq⟩
    have hvar_nn : 0 ≤ weightedVariance (wk_seq n) (O_ext n o) := by
      have hm45_os :=
        (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
          (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 hβ0
          (hOext_zs n o) (hOext_gauge n o) (hOext_cont n o)
      have hCc0 : weightedConnectedCorrelator (wk_seq n) (O_ext n o) 0 =
          weightedVariance (wk_seq n) (O_ext n o) := by
        rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
        unfold sliceConnectedCorrelator wilsonVariance
        simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
      exact hCc0 ▸ hm45_os.2.1 0
    have hZ_var_le1 : (Z_var n o) ^ 2 * weightedVariance (wk_seq n) (O_ext n o) ≤ 1 :=
      inv_sqrt_sq_mul_le_one_m51 hvar_nn
    refine ⟨by rwa [hvar_eq], fun {r} hr_le => ?_⟩
    rw [hos_eq r]
    rcases hcoarse_cl (hOext_zs n o) (hOext_gauge n o) (hOext_cont n o) hr_le with ⟨hC_nn, hC_le⟩
    refine ⟨mul_nonneg (sq_nonneg _) hC_nn, ?_⟩
    have hexp_rew :
        Real.exp (-γ_phys * (((2 ^ (kseq n) * (r + 1) : ℕ) : ℝ) * aseq n)) =
          Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n))) := by
      congr 1; push_cast; ring
    rw [hexp_rew] at hC_le
    calc (Z_var n o) ^ 2 * weightedConnectedCorrelator (wk_seq n) (O_ext n o) (r + 1)
        ≤ (Z_var n o) ^ 2 *
            (Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n))) *
              weightedVariance (wk_seq n) (O_ext n o)) :=
          mul_le_mul_of_nonneg_left hC_le (sq_nonneg _)
      _ = Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n))) *
            ((Z_var n o) ^ 2 * weightedVariance (wk_seq n) (O_ext n o)) := by ring
      _ ≤ Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n))) * 1 :=
          mul_le_mul_of_nonneg_left hZ_var_le1 (le_of_lt (Real.exp_pos _))
      _ = _ := mul_one _
  have hos_bd_φ₁ :
      ∃ B_os : ℝ, 0 ≤ B_os ∧ ∀ᶠ j in atTop,
        ∀ o : Option ι,
          (Z_var (φ₁ j) o) ^ 2 *
            osCorrelator N (L_φ₁ j) (βseq (φ₁ j)) (F_ext (φ₁ j) o) 0 ≤ B_os := by
    refine ⟨1, zero_le_one, ?_⟩
    filter_upwards [(hφ₁_mono.tendsto_atTop.eventually
      ((hM0_top.eventually_ge_atTop 2).and (ha_pos_ev.and hZvar_bds_ev)))]
      with j ⟨hM02, ha_pos, hj⟩ o
    have h0 := ((hj o).2 (by omega : 0 + 1 ≤ M0_seq (φ₁ j))).2
    have hexp_le1 :
        Real.exp (-γ_phys * (((0 + 1 : ℕ) : ℝ) * (((2 ^ (kseq (φ₁ j)) : ℕ) : ℝ) * aseq (φ₁ j)))) ≤
          1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hnn :
          (0 : ℝ) ≤
            γ_phys * (((0 + 1 : ℕ) : ℝ) * (((2 ^ (kseq (φ₁ j)) : ℕ) : ℝ) * aseq (φ₁ j))) :=
        mul_nonneg (le_of_lt hγ_pos)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (le_of_lt ha_pos)))
      linarith
    simpa only [Nat.zero_mul] using h0.trans hexp_le1
  have huv_os_φ₁ : ∀ o : Option ι,
      Tendsto
        (fun j =>
          (((2 ^ (kseq (φ₁ j)) : ℕ) : ℝ) *
            Real.log
              (max 1
                ((Z_var (φ₁ j) o) ^ 2 *
                  wilsonVariance N (L_φ₁ j) (βseq (φ₁ j)) (F_ext (φ₁ j) o)))) /
            (Mfine_φ₁ j : ℝ))
        atTop (nhds 0) := by
    intro o
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hφ₁_mono.tendsto_atTop.eventually hZvar_bds_ev)] with j hj
    have hmax1 :
        max 1 ((Z_var (φ₁ j) o) ^ 2 *
          wilsonVariance N (L_φ₁ j) (βseq (φ₁ j)) (F_ext (φ₁ j) o)) = 1 :=
      max_eq_left (hj o).1
    rw [hmax1, Real.log_one, mul_zero, zero_div]
  rcases exists_subseq_continuum_jointMultiChannel_osQuotient_of_osNormBound
    hN1 hΛ hδ_pos L_φ₁ Mfine_φ₁ heven_φ₁ (fun j => βseq (φ₁ j)) hβ_φ₁ hphys_vol_φ₁
    (fun j => 2 ^ (kseq (φ₁ j))) hmesh_φ₁
    (fun j o => rseq_all (φ₁ j) o) hR_phys_φ₁
    (fun j o => F_ext (φ₁ j) o) (fun j o => hFext_win (φ₁ j) o)
    (fun j o => Z_var (φ₁ j) o) hos_bd_φ₁ huv_os_φ₁ with
    ⟨ψ, Γ, hΓ, hbd, hψ_mono, hΓ_conv, hΓ_diag, hnorm_pos, hT0, hTcomp, hTsa, hTch, _hTcs⟩
  let φ : ℕ → ℕ := fun j => φ₁ (ψ j)
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hψ_mono
  have hmesh_φ :
      Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) :=
    hmesh_φ₁.comp hψ_mono.tendsto_atTop
  let q_δ : ℝ := Real.exp (-γ_phys * δ_RG)
  have hqδ_pos : 0 < q_δ := Real.exp_pos _
  have hqδ_pow : ∀ r : ℕ, q_δ ^ (r + 1) = Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * δ_RG)) := by
    intro r
    dsimp only [q_δ]
    rw [← Real.exp_nat_mul]
    congr 1; ring
  have hΓ_diag_qr : ∀ (o : Option ι) (r : ℕ), 0 ≤ Γ o o r ∧ Γ o o r ≤ q_δ ^ (r + 1) := by
    intro o r
    have hconv_r :
        Tendsto
          (fun j =>
            (Z_var (φ j) o) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o)
                (r * 2 ^ (kseq (φ j))))
          atTop (nhds (Γ o o r)) := by
      simpa only [sq, osCorrelator] using hΓ_conv o o r
    have hrhs_lim :
        Tendsto
          (fun j =>
            Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)))))
          atTop (nhds (q_δ ^ (r + 1))) := by
      rw [hqδ_pow r]
      have hc : Continuous (fun x : ℝ => Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * x))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id))
      exact (hc.tendsto δ_RG).comp hmesh_φ
    have hev_r :
        ∀ᶠ j in atTop,
          0 ≤ (Z_var (φ j) o) ^ 2 *
            osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o)
              (r * 2 ^ (kseq (φ j))) ∧
          (Z_var (φ j) o) ^ 2 *
            osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o)
              (r * 2 ^ (kseq (φ j))) ≤
            Real.exp
              (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)))) := by
      filter_upwards [(hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop (r + 1))),
        (hφ_mono.tendsto_atTop.eventually hZvar_bds_ev)] with j hr_le hj
      exact (hj o).2 hr_le
    exact ⟨ge_of_tendsto hconv_r (hev_r.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto hconv_r hrhs_lim (hev_r.mono fun _ h => h.2)⟩
  have hΓ_cross_qr :
      ∀ (o₁ o₂ : Option ι) (r : ℕ),
        |Γ o₁ o₂ r| ≤ Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * δ_RG)) := by
    intro o₁ o₂ r
    rw [← hqδ_pow r]
    have hsq_lim : (Γ o₁ o₂ r) ^ 2 ≤ Γ o₁ o₁ r * Γ o₂ o₂ r := by
      have hlhs :
          Tendsto
            (fun j =>
              ((Z_var (φ j) o₁ * Z_var (φ j) o₂) *
                osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                  (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j)))) ^ 2)
            atTop (nhds ((Γ o₁ o₂ r) ^ 2)) :=
        (hΓ_conv o₁ o₂ r).pow 2
      have hrhs :
          Tendsto
            (fun j =>
              ((Z_var (φ j) o₁) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁)
                  (r * 2 ^ (kseq (φ j)))) *
              ((Z_var (φ j) o₂) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                  (r * 2 ^ (kseq (φ j)))))
            atTop (nhds (Γ o₁ o₁ r * Γ o₂ o₂ r)) := by
        have h1 :
            Tendsto
              (fun j =>
                (Z_var (φ j) o₁) ^ 2 *
                  osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁)
                    (r * 2 ^ (kseq (φ j))))
              atTop (nhds (Γ o₁ o₁ r)) := by
          simpa only [sq, osCorrelator] using hΓ_conv o₁ o₁ r
        have h2 :
            Tendsto
              (fun j =>
                (Z_var (φ j) o₂) ^ 2 *
                  osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                    (r * 2 ^ (kseq (φ j))))
              atTop (nhds (Γ o₂ o₂ r)) := by
          simpa only [sq, osCorrelator] using hΓ_conv o₂ o₂ r
        exact h1.mul h2
      refine le_of_tendsto_of_tendsto hlhs hrhs ?_
      filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
        (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop (max 2 (r + 1)))),
        (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0))]
        with j hk1 hM0_max hβ0
      have hM02 : 2 ≤ M0_seq (φ j) := le_trans (le_max_left _ _) hM0_max
      have hr_le : r + 1 ≤ M0_seq (φ j) := le_trans (le_max_right _ _) hM0_max
      have hpow1 : 1 ≤ 2 ^ (kseq (φ j)) := Nat.one_le_pow _ 2 (by decide)
      have hMf2 : 2 ≤ 2 ^ (kseq (φ j)) * M0_seq (φ j) := by simpa only [Nat.one_mul] using Nat.mul_le_mul hpow1 hM02
      have heven_fine : Lk_seq (φ j) 0 = 2 * (2 ^ (kseq (φ j)) * M0_seq (φ j)) := by
        dsimp only [Lk_seq]
        rw [rgScaleLattice_apply_m51 (kseq (φ j)) (Mseq_c (φ j)) 0]
        change 2 ^ (kseq (φ j)) * (2 * M0_seq (φ j)) = 2 * (2 ^ (kseq (φ j)) * M0_seq (φ j))
        ring
      have hcs := osCrossCorrelator_sq_le_mul heven_fine hMf2 hβ0
        (hFext_win (φ j) o₁) (hFext_win (φ j) o₂)
        (half_window_le_fine_half_m51 hk1 hM02 hr_le)
      have hm := mul_le_mul_of_nonneg_left hcs (sq_nonneg (Z_var (φ j) o₁ * Z_var (φ j) o₂))
      calc ((Z_var (φ j) o₁ * Z_var (φ j) o₂) *
              osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j)))) ^ 2
          = (Z_var (φ j) o₁ * Z_var (φ j) o₂) ^ 2 *
              (osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j)))) ^ 2 := by ring
        _ ≤ (Z_var (φ j) o₁ * Z_var (φ j) o₂) ^ 2 *
              (osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁) (r * 2 ^ (kseq (φ j))) *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                  (r * 2 ^ (kseq (φ j)))) := hm
        _ = ((Z_var (φ j) o₁) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁)
                (r * 2 ^ (kseq (φ j)))) *
            ((Z_var (φ j) o₂) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                (r * 2 ^ (kseq (φ j)))) := by ring
    have h1 := hΓ_diag_qr o₁ r
    have h2 := hΓ_diag_qr o₂ r
    have hB_nn : 0 ≤ q_δ ^ (r + 1) := pow_nonneg (le_of_lt hqδ_pos) _
    have hprod_le : Γ o₁ o₁ r * Γ o₂ o₂ r ≤ (q_δ ^ (r + 1)) ^ 2 := by
      calc Γ o₁ o₁ r * Γ o₂ o₂ r
          ≤ (q_δ ^ (r + 1)) * (q_δ ^ (r + 1)) := mul_le_mul h1.2 h2.2 h2.1 hB_nn
        _ = (q_δ ^ (r + 1)) ^ 2 := by ring
    have habs_sq : |Γ o₁ o₂ r| ^ 2 ≤ (q_δ ^ (r + 1)) ^ 2 := by
      rw [sq_abs]; exact hsq_lim.trans hprod_le
    exact le_of_sq_le_sq_nonneg_m51 (abs_nonneg _) hB_nn habs_sq
  have hΓ_sq_le_1 : ∀ o : Option ι, (Γ o o 0) ^ 2 ≤ Γ o o 1 := by
    intro o
    have hlhs :
        Tendsto
          (fun j =>
            ((Z_var (φ j) o) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o) 0) ^ 2)
          atTop (nhds ((Γ o o 0) ^ 2)) := by
      have h0 :
          Tendsto
            (fun j =>
              (Z_var (φ j) o) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o) 0)
            atTop (nhds (Γ o o 0)) := by
        simpa only [sq, osCorrelator, Nat.zero_mul] using hΓ_conv o o 0
      exact h0.pow 2
    have hrhs :
        Tendsto
          (fun j =>
            (Z_var (φ j) o) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o) (2 ^ (kseq (φ j))))
          atTop (nhds (Γ o o 1)) := by
      simpa only [sq, osCorrelator, Nat.one_mul] using hΓ_conv o o 1
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
      (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop 2)),
      (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0))]
      with j hk1 hM02 hβ0
    rcases hFext_eval hk1 hM02 hβ0 o with ⟨_, hos_eq⟩
    have hos0 : osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o) 0 =
        weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 1 := by
      simpa using hos_eq 0
    have hos1 : osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o) (2 ^ (kseq (φ j))) =
        weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2 := by
      simpa using hos_eq 1
    rw [hos0, hos1]
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c (φ j))).2.1 (kseq (φ j)) rfl hM02 hβ0
        (hOext_zs (φ j) o) (hOext_gauge (φ j) o) (hOext_cont (φ j) o)
    have hCc0 : weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 0 =
        weightedVariance (wk_seq (φ j)) (O_ext (φ j) o) := by
      rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    have hvar_nn : 0 ≤ weightedVariance (wk_seq (φ j)) (O_ext (φ j) o) :=
      hCc0 ▸ hm45_os.2.1 0
    have hC2_nn : 0 ≤ weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2 :=
      hm45_os.2.1 2
    have hlc1 :
        (weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 1) ^ 2 ≤
          weightedVariance (wk_seq (φ j)) (O_ext (φ j) o) *
            weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2 := by
      have h := hm45_os.2.2.2.1 (by decide : 1 ≤ 1) (by omega : 1 ≤ M0_seq (φ j))
      dsimp only [wk_seq, Lk_seq] at hCc0 ⊢
      rw [Nat.sub_self, hCc0] at h
      exact h
    have hZ_var_le1 := inv_sqrt_sq_mul_le_one_m51 hvar_nn
    calc ((Z_var (φ j) o) ^ 2 *
            weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 1) ^ 2
        = ((Z_var (φ j) o) ^ 2) ^ 2 *
            (weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 1) ^ 2 := by ring
      _ ≤ ((Z_var (φ j) o) ^ 2) ^ 2 *
            (weightedVariance (wk_seq (φ j)) (O_ext (φ j) o) *
              weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2) :=
          mul_le_mul_of_nonneg_left hlc1 (sq_nonneg _)
      _ = ((Z_var (φ j) o) ^ 2 * weightedVariance (wk_seq (φ j)) (O_ext (φ j) o)) *
            ((Z_var (φ j) o) ^ 2 *
              weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2) := by ring
      _ ≤ 1 * ((Z_var (φ j) o) ^ 2 *
            weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2) :=
          mul_le_mul_of_nonneg_right hZ_var_le1 (mul_nonneg (sq_nonneg _) hC2_nn)
      _ = (Z_var (φ j) o) ^ 2 *
            weightedConnectedCorrelator (wk_seq (φ j)) (O_ext (φ j) o) 2 := one_mul _
  have hΓ_pow_lb : ∀ (o : Option ι) (r : ℕ), (Γ o o 0) ^ (r + 1) ≤ Γ o o r := by
    intro o
    refine logConvex_pow_lower_bound_m51 (fun r => (hΓ_diag_qr o r).1) (hΓ_sq_le_1 o) fun r => ?_
    have h := (hΓ_diag o).2.1.logConvex (r + 1) (Nat.le_add_left 1 r)
    simpa only [Nat.add_sub_cancel] using h
  have hΓ_diag_full : ∀ o : Option ι,
      IsStieltjesHankelPositiveCorrelator (Γ o o) ∧
        IsContinuumOSCorrelator (Γ o o) ∧
        Antitone (Γ o o) ∧
        0 ≤ Γ o o 0 ∧
        Γ o o 0 ≤ Real.exp (-γ_phys * δ_RG) ∧
        (Γ o o 0) ^ 2 ≤ Γ o o 1 ∧
        ∀ r : ℕ, (Γ o o 0) ^ (r + 1) ≤ Γ o o r := by
    intro o
    refine ⟨(hΓ_diag o).1, (hΓ_diag o).2.1, (hΓ_diag o).2.2,
      (hΓ_diag_qr o 0).1, ?_, hΓ_sq_le_1 o, hΓ_pow_lb o⟩
    simpa only [zero_add, pow_one] using (hΓ_diag_qr o 0).2
  have hch_norm_eq : ∀ o : Option ι, osQuotientNormSq hΓ (osChannelClass hΓ o) = Γ o o 0 := by
    intro o
    have h0 := hTch o o 0
    rw [hT0] at h0
    unfold osQuotientNormSq
    rw [h0, Complex.ofReal_re]
  have hsuper_orth :
      ∀ α : ι,
        (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
          O_ch n α (chargeConjConfig V) = -O_ch n α V) →
        ∀ r : ℕ,
          Γ none (some α) r = 0 ∧
          osQuotientInner hΓ (osChannelClass hΓ none)
            (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0 := by
    intro α hodd_ev r
    have hzero_ev :
        (fun j =>
          (Z_var (φ j) none * Z_var (φ j) (some α)) *
            osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
              (F_ext (φ j) none) (F_ext (φ j) (some α)) (r * 2 ^ (kseq (φ j))))
        =ᶠ[atTop] fun _ => (0 : ℝ) := by
      filter_upwards [(hφ_mono.tendsto_atTop.eventually hodd_ev)] with j hodd
      have hpure_cc := (multiscaleEffectiveRG_octahedralCharge_and_hypercubic_symmetry
        (N := N)).1 (kseq (φ j)) (M := Mseq_c (φ j))
      have heven_F : ∀ U : GaugeConfig N (Lk_seq (φ j)),
          F_ext (φ j) none (chargeConjConfig U) = F_ext (φ j) none U := by
        intro U
        dsimp only [F_ext, O_ext, Option.elim, O_oct]
        rw [← chargeConjConfig_timeShiftConfig_m51, hpure_cc.1,
          zeroSliceOctahedralScalarPlaquette_chargeConjConfig]
      have hodd_F : ∀ U : GaugeConfig N (Lk_seq (φ j)),
          F_ext (φ j) (some α) (chargeConjConfig U) = -F_ext (φ j) (some α) U := by
        intro U
        dsimp only [F_ext, O_ext, Option.elim]
        rw [← chargeConjConfig_timeShiftConfig_m51, hpure_cc.1, hodd]
      have hos0 := (osCrossCorrelator_eq_zero_of_chargeConj_even_odd
        (βseq (φ j)) heven_F hodd_F (r * 2 ^ (kseq (φ j)))).2
      rw [hos0, mul_zero]
    have hΓ0 : Γ none (some α) r = 0 :=
      tendsto_nhds_unique ((hΓ_conv none (some α) r).congr' hzero_ev) tendsto_const_nhds
    refine ⟨hΓ0, ?_⟩
    rw [hTch none (some α) r, hΓ0, Complex.ofReal_zero]
  have hdec_q : ∀ o₁ o₂ : Option ι, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ r : ℕ,
      |Γ o₁ o₂ r| ≤ C₀ * Real.exp (-(γ_phys * δ_RG) * (r : ℝ)) := by
    intro o₁ o₂
    refine ⟨q_δ, le_of_lt hqδ_pos, fun r => ?_⟩
    have hexp_eq :
        q_δ * Real.exp (-(γ_phys * δ_RG) * (r : ℝ)) =
          Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * δ_RG)) := by
      dsimp only [q_δ]
      rw [← Real.exp_add]
      congr 1; push_cast; ring
    rw [hexp_eq]
    exact hΓ_cross_qr o₁ o₂ r
  rcases osQuotientShift_semigroup_and_contraction hΓ hbd
    (mul_nonneg (le_of_lt hγ_pos) (le_of_lt hδ_pos)) hdec_q with
    ⟨_, _, _, _, _, hTnorm_q⟩
  have hTnorm_phys : ∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
      osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
        Real.exp (-2 * γ_phys * ((r : ℝ) * δ_RG)) * osQuotientNormSq hΓ Ψ := by
    intro r Ψ
    have h := hTnorm_q r Ψ
    have harg : -2 * γ_phys * ((r : ℝ) * δ_RG) = -2 * (γ_phys * δ_RG) * (r : ℝ) := by ring
    rw [harg, mul_comm]
    exact h
  have hT1_le_q : osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-γ_phys * δ_RG) := by
    refine ((osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd 1).2.2.2 (le_of_lt hqδ_pos)).mpr
      fun Ψ => ?_
    have h := hTnorm_q 1 Ψ
    have hexp_q2 : Real.exp (-2 * (γ_phys * δ_RG) * ((1 : ℕ) : ℝ)) = q_δ ^ 2 := by
      dsimp only [q_δ]
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hexp_q2, mul_comm] at h
    exact h
  have hvar_oct_pos_ev :
      ∀ᶠ n in atTop, 0 < weightedVariance (wk_seq n) (O_oct n) := by
    filter_upwards [hM0_top.eventually_ge_atTop 2, hLs_top.eventually_ge_atTop 2,
      hβ_top.eventually_ge_atTop 2] with n hM02 hLs2 hβ2
    have hMc2 : ∀ α : Fin 4, 2 ≤ Mseq_c n α := by
      intro α; dsimp only [Mseq_c]; fin_cases α
      · change 2 ≤ 2 * M0_seq n; omega
      · exact hLs2
      · exact hLs2
      · exact hLs2
    have hβ0 : 0 ≤ βseq n := by linarith
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 hβ0
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (0 : Site4D (Mseq_c n)))
        (continuous_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
    have hCc0 : weightedConnectedCorrelator (wk_seq n) (O_oct n) 0 =
        weightedVariance (wk_seq n) (O_oct n) := by
      dsimp only [wk_seq, Lk_seq, O_oct]
      rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    rw [← hCc0]
    exact ((coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival
      hN (kseq n)).1.1 (rfl : Mseq_c n 0 = 2 * M0_seq n) hM02 hMc2 hβ2
      (rfl : (0 : Site4D (Mseq_c n)) 0 = 0)).2.2.2 0
  have hiff_ne0 : osChannelClass hΓ none ≠ 0 ↔ 0 < Γ none none 0 := by
    constructor
    · intro hne
      have hne_norm : osQuotientNormSq hΓ (osChannelClass hΓ none) ≠ 0 :=
        fun hz => hne ((hnorm_pos (osChannelClass hΓ none)).2.mp hz)
      rw [hch_norm_eq none] at hne_norm
      exact lt_of_le_of_ne (hΓ_diag_qr none 0).1 (Ne.symm hne_norm)
    · intro hpos hz
      have h0 : osQuotientNormSq hΓ (osChannelClass hΓ none) = 0 :=
        (hnorm_pos (osChannelClass hΓ none)).2.mpr hz
      rw [hch_norm_eq none] at h0
      linarith
  have hratio_oct_conv :
      Tendsto
        (fun j =>
          weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 /
            weightedVariance (wk_seq (φ j)) (O_oct (φ j)))
        atTop (nhds (Γ none none 0)) := by
    have h0 :
        Tendsto
          (fun j =>
            (Z_var (φ j) none) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) none) 0)
          atTop (nhds (Γ none none 0)) := by
      simpa only [sq, osCorrelator, Nat.zero_mul] using hΓ_conv none none 0
    refine h0.congr' ?_
    filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
      (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop 2)),
      (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0)),
      (hφ_mono.tendsto_atTop.eventually hvar_oct_pos_ev)]
      with j hk1 hM02 hβ0 hvar_pos
    rcases hFext_eval hk1 hM02 hβ0 none with ⟨_, hos_eq⟩
    have hos0 : osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) none) 0 =
        weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 := by
      have h := hos_eq 0
      dsimp only [O_ext, Option.elim] at h
      simpa using h
    rw [hos0]
    dsimp only [Z_var, O_ext, Option.elim]
    exact inv_sqrt_sq_mul_eq_div_m51 hvar_pos _
  have hiff_surv :
      0 < Γ none none 0 ↔
        ∃ c_RG : ℝ, 0 < c_RG ∧
          ∀ᶠ j in atTop,
            c_RG * weightedVariance (wk_seq (φ j)) (O_oct (φ j)) ≤
              weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 := by
    constructor
    · intro hΓ_pos
      refine ⟨Γ none none 0 / 2, half_pos hΓ_pos, ?_⟩
      filter_upwards [hratio_oct_conv.eventually (Ioi_mem_nhds (half_lt_self hΓ_pos)),
        (hφ_mono.tendsto_atTop.eventually hvar_oct_pos_ev)]
        with j hlt hvar_pos
      exact le_of_lt ((lt_div_iff₀ hvar_pos).mp hlt)
    · rintro ⟨c_RG, hc_pos, hsurv_φ⟩
      have hle_ev :
          ∀ᶠ j in atTop,
            c_RG ≤
              weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 /
                weightedVariance (wk_seq (φ j)) (O_oct (φ j)) := by
        filter_upwards [hsurv_φ, (hφ_mono.tendsto_atTop.eventually hvar_oct_pos_ev)]
          with j hj hvar_pos
        exact (le_div_iff₀ hvar_pos).mpr hj
      exact lt_of_lt_of_le hc_pos (ge_of_tendsto hratio_oct_conv hle_ev)
  have hch_sandwich :
      ∀ o : Option ι,
        osChannelClass hΓ o ≠ 0 →
          Γ o o 0 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
          (∀ r : ℕ, osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
          (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
            osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
              Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                osQuotientNormSq hΓ Ψ) ∧
          0 < γ_phys ∧
          γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
          osQuotientSpectralGap hΓ hbd δ_RG ≤ (-Real.log (Γ o o 0)) / δ_RG := by
    intro o ho_ne
    have hne_norm : osQuotientNormSq hΓ (osChannelClass hΓ o) ≠ 0 :=
      fun hz => ho_ne ((hnorm_pos (osChannelClass hΓ o)).2.mp hz)
    rw [hch_norm_eq o] at hne_norm
    have hΓ0_pos : 0 < Γ o o 0 := lt_of_le_of_ne (hΓ_diag_qr o 0).1 (Ne.symm hne_norm)
    have hnorm_T1 :
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd 1 (osChannelClass hΓ o)) = Γ o o 2 := by
      unfold osQuotientNormSq
      rw [hTsa 1, hTcomp 1 1, show 1 + 1 = 2 by decide, hTch o o 2, Complex.ofReal_re]
    have hpt1 := (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd 1).2.2.1 (osChannelClass hΓ o)
    rw [hnorm_T1, hch_norm_eq o] at hpt1
    have hpow2 : (Γ o o 0) ^ 3 ≤ Γ o o 2 := hΓ_pow_lb o 2
    have hsq_le : (Γ o o 0) ^ 2 ≤ (osQuotientShiftOpNorm hΓ hbd 1) ^ 2 := by
      have hm : (Γ o o 0) ^ 2 * Γ o o 0 ≤ (osQuotientShiftOpNorm hΓ hbd 1) ^ 2 * Γ o o 0 := by
        calc (Γ o o 0) ^ 2 * Γ o o 0
            = (Γ o o 0) ^ 3 := by ring
          _ ≤ Γ o o 2 := hpow2
          _ ≤ (osQuotientShiftOpNorm hΓ hbd 1) ^ 2 * Γ o o 0 := hpt1
      exact le_of_mul_le_mul_right hm hΓ0_pos
    have hT1_nn : 0 ≤ osQuotientShiftOpNorm hΓ hbd 1 :=
      (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd 1).1
    have hΓ0_le_T1 : Γ o o 0 ≤ osQuotientShiftOpNorm hΓ hbd 1 := by
      calc Γ o o 0
          = Real.sqrt ((Γ o o 0) ^ 2) := (Real.sqrt_sq (le_of_lt hΓ0_pos)).symm
        _ ≤ Real.sqrt ((osQuotientShiftOpNorm hΓ hbd 1) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = osQuotientShiftOpNorm hΓ hbd 1 := Real.sqrt_sq hT1_nn
    have hT1_pos : 0 < osQuotientShiftOpNorm hΓ hbd 1 := lt_of_lt_of_le hΓ0_pos hΓ0_le_T1
    have hTn_pow : ∀ r : ℕ,
        osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r :=
      osQuotientShiftOpNorm_eq_pow hΓ hbd ⟨osChannelClass hΓ o, ho_ne⟩
    have hT_gap_dec : ∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
          Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
            osQuotientNormSq hΓ Ψ := by
      intro r Ψ
      have hpt := (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd r).2.2.1 Ψ
      rw [hTn_pow r] at hpt
      have hpow_eq :
          ((osQuotientShiftOpNorm hΓ hbd 1) ^ r) ^ 2 =
            Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) := by
        conv_lhs => rw [← Real.exp_log hT1_pos]
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        unfold osQuotientSpectralGap
        congr 1; push_cast; field_simp [ne_of_gt hδ_pos]
      rwa [hpow_eq] at hpt
    have hγ_le_gap : γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG := by
      unfold osQuotientSpectralGap
      have hlog := Real.log_le_log hT1_pos hT1_le_q
      rw [Real.log_exp] at hlog
      rw [le_div_iff₀ hδ_pos]
      linarith
    have hgap_le_Γ0 : osQuotientSpectralGap hΓ hbd δ_RG ≤ (-Real.log (Γ o o 0)) / δ_RG := by
      unfold osQuotientSpectralGap
      have hlog := Real.log_le_log hΓ0_pos hΓ0_le_T1
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hδ_pos)
    exact ⟨hΓ0_le_T1, hTn_pow, hT_gap_dec, hγ_pos, hγ_le_gap, hgap_le_Γ0⟩
  exact ⟨hclust_ev,
    ⟨φ, δ_RG, Γ, hΓ, hbd,
      hφ_mono, hδ_lo, hδ_hi, hmesh_φ,
      hΓ_conv, hΓ_cross_qr, hΓ_diag_full,
      hnorm_pos, hch_norm_eq, hT0, hTcomp, hTsa, hTch, hsuper_orth,
      hT1_le_q, hTnorm_phys,
      ⟨hiff_ne0, hiff_surv⟩, hch_sandwich⟩⟩

private theorem interScaleCollar_and_dirichletSmoothness_continuum_closure_m51
    {N : ℕ} (hN : 2 ≤ N)
    {Λ_L d_RG γ_phys K_phys : ℝ}
    (hΛ : 0 < Λ_L) (hd_RG : 0 < d_RG) (hγ_pos : 0 < γ_phys) (hK_pos : 0 < K_phys)
    {ι : Type*} [Fintype ι]
    (βseq : ℕ → ℝ) (hβ_top : Tendsto βseq atTop atTop)
    (M0_seq Ls_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ls_seq n)]
    (r_seq r'_seq : ℕ → ℕ) (η_seq : ℕ → ℝ) :
    let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
    let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
    let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (Ls_seq n)
    let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
    let Lseq : ℕ → Fin 4 → ℕ := fun n =>
      spIsoTorus (2 ^ (kseq n) * (2 * M0_seq n)) (2 ^ (kseq n) * Ls_seq n)
    let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
    let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
      zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
    let F_phys : ∀ n, GaugeConfig N (Lseq n) → ℝ := fun n =>
      O_oct n ∘ spIsoPureRGDecimate (kseq n)
    ∀ (O_ch : ∀ n, ι → GaugeConfig N (Mseq_c n) → ℝ),
      (∀ n α, IsZeroSliceSpatialObservable (O_ch n α)) →
      (∀ n α (γ : Site4D (Mseq_c n) → SUN N) V, O_ch n α (gaugeTransform γ V) = O_ch n α V) →
      (∀ n α, Continuous (O_ch n α)) →
      Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
      Tendsto (fun n => ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n) atTop atTop →
      (∀ᶠ n in atTop,
        r_seq n ≤ kseq n ∧
        γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) * aseq n) ≤ η_seq n ∧
        HasCoarseSpatialBoundaryCovarianceDecay N
          (rgScaleLattice (kseq n - r_seq n) (Mseq_c n))
          (2 ^ (kseq n - r_seq n) * M0_seq n) 0 (2 ^ (kseq n - r_seq n) * M0_seq n)
          (iteratedPushWeight (r_seq n)
            (boltzmannWeight (N := N)
              (L := rgScaleLattice (r_seq n)
                (rgScaleLattice (kseq n - r_seq n) (Mseq_c n)))
              (βseq n)))
          ((Real.exp (-η_seq n)) ^ (2 ^ (kseq n - r_seq n) * M0_seq n))) →
      (∀ᶠ n in atTop, r'_seq n ≤ kseq n) →
      Tendsto (fun n => kseq n - r'_seq n) atTop atTop →
      (∀ᶠ n in atTop,
        coarseUnitStepDirichletEnergy
          (iteratedPushWeight (r'_seq n)
            (boltzmannWeight (N := N)
              (L := rgScaleLattice (r'_seq n)
                (rgScaleLattice (kseq n - r'_seq n) (Mseq_c n)))
              (βseq n)))
          (O_oct n ∘ pureRGDecimate (kseq n - r'_seq n)) ≤
        2 * (K_phys * (((2 ^ (r'_seq n) : ℕ) : ℝ) * aseq n)) *
          weightedVariance (wk_seq n) (O_oct n)) →
      let O_ext : ∀ n, Option ι → GaugeConfig N (Mseq_c n) → ℝ :=
        fun n o => Option.elim o (O_oct n) (O_ch n)
      let F_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
        fun n o U =>
          O_ext n o
            (pureRGDecimate (kseq n)
              (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
      let Z_ext : ℕ → Option ι → ℝ :=
        fun n o =>
          Option.elim o
            ((Real.sqrt (weightedConnectedCorrelator (wk_seq n) (O_oct n) 1))⁻¹)
            (fun α => (Real.sqrt (weightedVariance (wk_seq n) (O_ch n α)))⁻¹)
      Fintype.card OctahedralGroup48 = 48 ∧
      Fintype.card OctahedralChargeGroup96 = 96 ∧
      (∀ (n : ℕ) (gc : OctahedralChargeGroup96) (U : GaugeConfig N (Lseq n)),
        F_phys n (octahedralChargeActConfig gc U) = F_phys n U) ∧
      ∃ (φ : ℕ → ℕ) (δ_RG : ℝ) (H_cont : ℝ → ℝ)
        (Γ : Option ι → Option ι → ℕ → ℝ)
        (hΓ : IsJointMultiChannelOSGramFamily Γ)
        (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B),
        StrictMono φ ∧
        d_RG / 2 ≤ δ_RG ∧
        δ_RG ≤ d_RG ∧
        Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
        (∀ (o₁ o₂ : Option ι) (r : ℕ),
          Tendsto
            (fun j =>
              (Z_ext (φ j) o₁ * Z_ext (φ j) o₂) *
                osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                  (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
            atTop (nhds (Γ o₁ o₂ r))) ∧
        (∀ r : ℕ, Γ none none r = H_cont ((r : ℝ) * δ_RG)) ∧
        Γ none none 0 = 1 ∧
        Real.exp (-K_phys * δ_RG) ≤ Γ none none 1 ∧
        (∀ r : ℕ,
          Real.exp (-K_phys * ((r : ℝ) * δ_RG)) ≤ Γ none none r ∧
            Γ none none r ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG))) ∧
        (∀ (o₁ o₂ : Option ι) (r : ℕ),
          |Γ o₁ o₂ r| ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG))) ∧
        Continuous H_cont ∧
        (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
        (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
          ∀ t ∈ Set.Icc (0 : ℝ) T,
            |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
              (2 ^ (kseq (φ j))) (aseq (φ j)) t - H_cont t| < ε) ∧
        (∀ Ψ : OSQuotientSpace hΓ,
          0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
        osChannelClass hΓ none ≠ 0 ∧
        osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
        (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
        (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
            osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
        (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
          osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
            osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
        (∀ (o₁ o₂ : Option ι) (r : ℕ),
          osQuotientInner hΓ (osChannelClass hΓ o₁)
            (osQuotientShift hΓ hbd r (osChannelClass hΓ o₂)) = (Γ o₁ o₂ r : ℂ)) ∧
        (∀ α : ι,
          (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
            O_ch n α (chargeConjConfig V) = -O_ch n α V) →
          ∀ r : ℕ,
            Γ none (some α) r = 0 ∧
            osQuotientInner hΓ (osChannelClass hΓ none)
              (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) ∧
        Real.exp (-K_phys * δ_RG) ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
        osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-γ_phys * δ_RG) ∧
        (∀ r : ℕ, osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
        (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
          osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
            Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
              osQuotientNormSq hΓ Ψ) ∧
        (∃ m_gap : ℝ,
          0 < γ_phys ∧
          γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
          osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ∧
          m_gap ≤ K_phys ∧
          Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
          (∀ Δt : ℝ, 0 < Δt →
            Tendsto (continuumEffectiveMass Δt (fun r : ℕ => H_cont ((r : ℝ) * Δt)))
              atTop (nhds m_gap)) ∧
          Tendsto (continuumEffectiveMass δ_RG (Γ none none)) atTop (nhds m_gap)) := by
  intro aseq kseq Mseq_c Lk_seq Lseq wk_seq O_oct F_phys
    O_ch hOch_zs hOch_gauge hOch_cont
    hphys_time hphys_space hcollar_ev hr'_le_ev hsub_top hdir_ev
    O_ext F_ext Z_ext
  have hN1 : 1 ≤ N := by omega
  have hk_top : Tendsto kseq atTop atTop :=
    (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.2.1
      hN1 hΛ hd_RG hβ_top
  have ha0 : Tendsto aseq atTop (nhds 0) :=
    (tendsto_twoLoopLatticeSpacing_zero hN1 hΛ).comp hβ_top
  have ha_pos_ev : ∀ᶠ n in atTop, 0 < aseq n :=
    (hβ_top.eventually_gt_atTop 0).mono fun n hβn => twoLoopLatticeSpacing_pos hN1 hΛ hβn
  have hwin_ev : ∀ᶠ n in atTop,
      d_RG / 2 < ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ∧
        ((2 ^ (kseq n) : ℕ) : ℝ) * aseq n ≤ d_RG :=
    (ha_pos_ev.and ((ha0.eventually (gt_mem_nhds hd_RG)).mono fun _ h => le_of_lt h)).mono
      fun _ ⟨hp, hle⟩ =>
        (dyadicPhysicalRGScale_A1ppCertified_continuum_massGap_bridge (N := N)).1.2.1 hp hle
  have hM0_top : Tendsto M0_seq atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    filter_upwards [hphys_time.eventually_ge_atTop (2 * ((R : ℝ) + 1) * d_RG), hwin_ev]
      with n hpt hwn
    have hprod : ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n =
        (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by
      push_cast; ring
    have hle_d :
        (2 * (M0_seq n : ℝ)) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤
          (2 * (M0_seq n : ℝ)) * d_RG :=
      mul_le_mul_of_nonneg_left hwn.2 (by positivity)
    have h1 : 2 * ((R : ℝ) + 1) ≤ 2 * (M0_seq n : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hd_RG
    exact_mod_cast (show (R : ℝ) ≤ (M0_seq n : ℝ) by linarith)
  have hLs_top : Tendsto Ls_seq atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro R
    filter_upwards [hphys_space.eventually_ge_atTop (((R : ℝ) + 1) * d_RG), hwin_ev]
      with n hps hwn
    have hprod : ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n =
        (Ls_seq n : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by
      push_cast; ring
    have hle_d :
        (Ls_seq n : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) ≤ (Ls_seq n : ℝ) * d_RG :=
      mul_le_mul_of_nonneg_left hwn.2 (Nat.cast_nonneg _)
    have h1 : (R : ℝ) + 1 ≤ (Ls_seq n : ℝ) :=
      le_of_mul_le_mul_right (by linarith) hd_RG
    exact_mod_cast (show (R : ℝ) ≤ (Ls_seq n : ℝ) by linarith)
  let x_seq : ℕ → ℝ := fun n => K_phys * (((2 ^ (r'_seq n) : ℕ) : ℝ) * aseq n)
  have hx_tendsto0 : Tendsto x_seq atTop (nhds 0) := by
    have hdiv_pow0 :
        Tendsto (fun n => (K_phys * d_RG) / (2 : ℝ) ^ (kseq n - r'_seq n)) atTop (nhds 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).comp hsub_top
    have hx_nn : ∀ᶠ n in atTop, 0 ≤ x_seq n :=
      ha_pos_ev.mono fun n ha => mul_nonneg (le_of_lt hK_pos)
        (mul_nonneg (Nat.cast_nonneg _) (le_of_lt ha))
    have hx_le :
        ∀ᶠ n in atTop, x_seq n ≤ (K_phys * d_RG) / (2 : ℝ) ^ (kseq n - r'_seq n) := by
      filter_upwards [hr'_le_ev, ha_pos_ev, hwin_ev] with n hr'_le ha_pos ⟨_, hblk_le⟩
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (kseq n - r'_seq n) := by positivity
      rw [le_div_iff₀ hpow_pos]
      have hpow_eq :
          ((2 ^ (r'_seq n) : ℕ) : ℝ) * (2 : ℝ) ^ (kseq n - r'_seq n) =
            ((2 ^ (kseq n) : ℕ) : ℝ) := by
        have hnat : 2 ^ (r'_seq n) * 2 ^ (kseq n - r'_seq n) = 2 ^ (kseq n) := by
          rw [← pow_add, Nat.add_sub_of_le hr'_le]
        exact_mod_cast hnat
      calc x_seq n * (2 : ℝ) ^ (kseq n - r'_seq n)
          = K_phys * ((((2 ^ (r'_seq n) : ℕ) : ℝ) * (2 : ℝ) ^ (kseq n - r'_seq n)) * aseq n) := by
              dsimp only [x_seq]; ring
        _ = K_phys * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by rw [hpow_eq]
        _ ≤ K_phys * d_RG := mul_le_mul_of_nonneg_left hblk_le (le_of_lt hK_pos)
    exact squeeze_zero' hx_nn hx_le hdiv_pow0
  have hsurv_exact_ev :
      ∀ᶠ n in atTop,
        Real.exp (-((K_phys * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n)) / (1 - x_seq n))) *
            weightedVariance (wk_seq n) (O_oct n) ≤
          weightedConnectedCorrelator (wk_seq n) (O_oct n) 1 := by
    filter_upwards [hr'_le_ev, hM0_top.eventually_ge_atTop 2, hβ_top.eventually_ge_atTop 0,
      ha_pos_ev, hx_tendsto0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)), hdir_ev]
      with n hr'_le hM02 hβ0 ha_pos hx_half hdir
    have hx_nn : 0 ≤ x_seq n :=
      mul_nonneg (le_of_lt hK_pos) (mul_nonneg (Nat.cast_nonneg _) (le_of_lt ha_pos))
    have hx_lt1 : x_seq n < 1 := by linarith
    have hfl := dyadicSubdivision_survival_of_add_eq_m51
      (Nat.sub_add_cancel hr'_le) (rfl : Mseq_c n 0 = 2 * M0_seq n) hM02 hβ0
      (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
      (zeroSliceOctahedralScalarPlaquette_gaugeTransform (0 : Site4D (Mseq_c n)))
      (continuous_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
      hx_nn hx_lt1 hdir
    have hpow_eq :
        ((2 ^ (r'_seq n) : ℕ) : ℝ) * ((2 ^ (kseq n - r'_seq n) : ℕ) : ℝ) =
          ((2 ^ (kseq n) : ℕ) : ℝ) := by
      norm_cast
      rw [← pow_add, Nat.add_sub_of_le hr'_le]
    have hexp_eq :
        (x_seq n / (1 - x_seq n)) * ((2 ^ (kseq n - r'_seq n) : ℕ) : ℝ) =
          (K_phys * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n)) / (1 - x_seq n) := by
      dsimp only [x_seq]
      rw [div_mul_eq_mul_div]
      congr 1
      rw [← hpow_eq]
      ring
    rwa [hexp_eq] at hfl
  let q_win : ℝ := Real.exp (-γ_phys * (d_RG / 2))
  let c_win : ℝ := Real.exp (-(2 * K_phys * d_RG))
  have hq_win_pos : 0 < q_win := Real.exp_pos _
  have hq_win_lt1 : q_win < 1 := Real.exp_lt_one_iff.mpr (by
    have hp : 0 < γ_phys * (d_RG / 2) := mul_pos hγ_pos (half_pos hd_RG)
    linarith only [hp])
  have hc_win_pos : 0 < c_win := Real.exp_pos _
  have hc_win_lt1 : c_win < 1 := Real.exp_lt_one_iff.mpr (by
    have hp : 0 < 2 * K_phys * d_RG := by positivity
    linarith only [hp])
  have hsurv_win_ev :
      ∀ᶠ n in atTop,
        c_win * weightedVariance (wk_seq n) (O_oct n) ≤
          weightedConnectedCorrelator (wk_seq n) (O_oct n) 1 := by
    filter_upwards [hM0_top.eventually_ge_atTop 2, hβ_top.eventually_ge_atTop 0,
      hwin_ev, hx_tendsto0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hsurv_exact_ev] with n hM02 hβ0 ⟨_, hblk_le⟩ hx_half hfl
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 hβ0
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (0 : Site4D (Mseq_c n)))
        (continuous_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
    have hCc0 : weightedConnectedCorrelator (wk_seq n) (O_oct n) 0 =
        weightedVariance (wk_seq n) (O_oct n) := by
      rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    have hVk_nn : 0 ≤ weightedVariance (wk_seq n) (O_oct n) := hCc0 ▸ hm45_os.2.1 0
    have hc_le :
        c_win ≤ Real.exp (-((K_phys * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n)) / (1 - x_seq n))) := by
      dsimp only [c_win]
      refine Real.exp_le_exp.mpr ?_
      have h1mx_pos : 0 < 1 - x_seq n := by linarith
      have hdiv_le :
          (K_phys * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n)) / (1 - x_seq n) ≤ 2 * K_phys * d_RG := by
        rw [div_le_iff₀ h1mx_pos]
        have h1mx_half : (1 / 2 : ℝ) ≤ 1 - x_seq n := by linarith only [hx_half]
        have hKd_nn : 0 ≤ 2 * K_phys * d_RG := by positivity
        calc K_phys * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n)
            ≤ K_phys * d_RG := mul_le_mul_of_nonneg_left hblk_le (le_of_lt hK_pos)
          _ = (2 * K_phys * d_RG) * (1 / 2 : ℝ) := by ring
          _ ≤ (2 * K_phys * d_RG) * (1 - x_seq n) := mul_le_mul_of_nonneg_left h1mx_half hKd_nn
      linarith
    exact (mul_le_mul_of_nonneg_right hc_le hVk_nn).trans hfl
  have hclust_ev :
      ∀ᶠ n in atTop,
        ∀ {O : GaugeConfig N (Mseq_c n) → ℝ},
          IsZeroSliceSpatialObservable O →
          (∀ (γ : Site4D (Mseq_c n) → SUN N) (V : GaugeConfig N (Mseq_c n)),
            O (gaugeTransform γ V) = O V) →
          Continuous O →
          ∀ {τ : ℕ}, τ ≤ M0_seq n →
            0 ≤ weightedConnectedCorrelator (wk_seq n) O τ ∧
            weightedConnectedCorrelator (wk_seq n) O τ ≤
              Real.exp (-γ_phys * (((2 ^ (kseq n) * τ : ℕ) : ℝ) * aseq n)) *
                weightedVariance (wk_seq n) O := by
    filter_upwards [hM0_top.eventually_ge_atTop 2, hβ_top.eventually_ge_atTop 0,
      ha_pos_ev, hcollar_ev] with n hM02 hβ0 ha_pos ⟨hrk, hγη, hant_r⟩
    have hη_nn : 0 ≤ η_seq n :=
      le_trans (mul_nonneg (le_of_lt hγ_pos) (mul_nonneg (Nat.cast_nonneg _) (le_of_lt ha_pos))) hγη
    have hamp := interScale_antipodalCollar_amplification_m51 hrk
      (rfl : Mseq_c n 0 = 2 * M0_seq n) hM02 hβ0 hη_nn hant_r
    intro O hO_zs hO_gauge hO_cont τ hτ
    exact ⟨((hamp.2 hO_zs hO_gauge hO_cont).1 hτ).1,
      (hamp.2 hO_zs hO_gauge hO_cont).2.2 (le_of_lt ha_pos) hγη hτ⟩
  have hmid_win :
      ∀ {O : ∀ n, GaugeConfig N (Mseq_c n) → ℝ},
        (∀ n, IsZeroSliceSpatialObservable (O n)) →
        (∀ n (γ : Site4D (Mseq_c n) → SUN N) V, O n (gaugeTransform γ V) = O n V) →
        (∀ n, Continuous (O n)) →
        ∀ᶠ n in atTop,
          weightedConnectedCorrelator (wk_seq n) (O n) (M0_seq n) ≤
            q_win ^ (M0_seq n) * weightedVariance (wk_seq n) (O n) := by
    intro O hzs hgauge hcont
    filter_upwards [hwin_ev, hclust_ev] with n ⟨hlo_d, _⟩ hcl
    rcases hcl (hzs n) (hgauge n) (hcont n) le_rfl with ⟨_, hbd⟩
    have hVk_nn : 0 ≤ weightedVariance (wk_seq n) (O n) := by
      rcases hcl (hzs n) (hgauge n) (hcont n) (Nat.zero_le _) with ⟨hC0_nn, hC0_le⟩
      have hexp0 : Real.exp (-γ_phys * (((2 ^ (kseq n) * 0 : ℕ) : ℝ) * aseq n)) = 1 := by simp
      rw [hexp0, one_mul] at hC0_le
      exact le_trans hC0_nn hC0_le
    refine hbd.trans (mul_le_mul_of_nonneg_right ?_ hVk_nn)
    dsimp only [q_win]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hm :
        (M0_seq n : ℝ) * (d_RG / 2) ≤
          (M0_seq n : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) :=
      mul_le_mul_of_nonneg_left (le_of_lt hlo_d) (Nat.cast_nonneg _)
    have hrw :
        ((2 ^ (kseq n) * M0_seq n : ℕ) : ℝ) * aseq n =
          (M0_seq n : ℝ) * (((2 ^ (kseq n) : ℕ) : ℝ) * aseq n) := by
      push_cast; ring
    rw [hrw]
    have hmγ := mul_le_mul_of_nonneg_left hm (le_of_lt hγ_pos)
    linarith only [hmγ]
  have hmid_oct := hmid_win
    (fun n => isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
    (fun n => zeroSliceOctahedralScalarPlaquette_gaugeTransform (0 : Site4D (Mseq_c n)))
    (fun n => continuous_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
  have hmid_ch : ∀ α : ι, ∀ᶠ n in atTop,
      weightedConnectedCorrelator (wk_seq n) (O_ch n α) (M0_seq n) ≤
        q_win ^ (M0_seq n) * weightedVariance (wk_seq n) (O_ch n α) :=
    fun α => hmid_win (fun n => hOch_zs n α) (fun n => hOch_gauge n α) (fun n => hOch_cont n α)
  rcases (dyadicPhysicalRGScale_susceptibility_and_osQuotient_continuum_massGap_bridge.{_, 0} hN).1
    hΛ hd_RG hq_win_pos hq_win_lt1 hc_win_pos hc_win_lt1 βseq hβ_top M0_seq Ls_seq
    O_ch hOch_zs hOch_gauge hOch_cont hphys_time hphys_space
    hsurv_win_ev hmid_oct hmid_ch with
    ⟨hcard48, hcard96, hF_oct,
      φ, δ_RG, H_cont, Γ, hΓ, hbd,
      hφ_mono, hδ_lo, hδ_hi, hmesh_φ, hΓ_conv,
      hΓ_H, hΓ00, _hc_Γ1, _hΓ_qwin,
      hH_cont, hH_le0, _hH_lip, hH_unif, _hH_env,
      hnorm_pos, hne0, hnorm_none,
      hT0, hTcomp, hTsa, hTch, hsuper,
      _hc_le_T1, _hT1_le_qwin, hTn_pow, hT_gap_dec,
      m_gap, _, _, _, hgap_le_m, _, _, hH_lim, heff_Δt, heff_δ⟩
  have hδ_pos : 0 < δ_RG := lt_of_lt_of_le (half_pos hd_RG) hδ_lo
  have hOext_zs : ∀ n o, IsZeroSliceSpatialObservable (O_ext n o) := by
    intro n o; cases o with
    | none => exact isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
    | some α => exact hOch_zs n α
  have hOext_gauge : ∀ n o (γ : Site4D (Mseq_c n) → SUN N) V,
      O_ext n o (gaugeTransform γ V) = O_ext n o V := by
    intro n o; cases o with
    | none => exact zeroSliceOctahedralScalarPlaquette_gaugeTransform (0 : Site4D (Mseq_c n))
    | some α => exact hOch_gauge n α
  have hOext_cont : ∀ n o, Continuous (O_ext n o) := by
    intro n o; cases o with
    | none => exact continuous_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
    | some α => exact hOch_cont n α
  let F0_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
    fun n o => O_ext n o ∘ pureRGDecimate (kseq n)
  have hF0_zs : ∀ n o, IsZeroSliceSpatialObservable (F0_ext n o) := fun n o =>
    ((multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
      (N := N) (M := Mseq_c n)).1 (kseq n)).1 (hOext_zs n o)
  have hF0_cont : ∀ n o, Continuous (F0_ext n o) := fun n o =>
    (hOext_cont n o).comp
      (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
        (N := N) (kseq n) (M := Mseq_c n)).1.2.1
  have hF0_gauge : ∀ n o Γ' U, F0_ext n o (gaugeTransform Γ' U) = F0_ext n o U := by
    intro n o Γ' U
    rcases (multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) (kseq n) (M := Mseq_c n)).1.2.2.2.2.1 Γ' U with ⟨γ_c, hγ⟩
    dsimp only [F0_ext, Function.comp_apply]
    rw [hγ, hOext_gauge n o]
  have hFext_win : ∀ (n : ℕ) (o : Option ι),
      IsMultiTimePosWindowObservable (2 ^ (kseq n - 1)) (F_ext n o) := by
    intro n o
    have h0 : IsMultiTimePosWindowObservable 0 (F0_ext n o) :=
      isMultiTimePosWindowObservable_of_zeroSlice (hF0_zs n o) (hF0_cont n o) (hF0_gauge n o)
    have hLk0 : Lk_seq n 0 = 2 ^ (kseq n) * (2 * M0_seq n) :=
      rgScaleLattice_apply_m51 (kseq n) (Mseq_c n) 0
    have hts := h0.timeShift (2 ^ (kseq n - 1)) (by
      rw [hLk0, Nat.add_zero]
      exact two_pow_sub_one_lt_two_pow_two_mul_m51 (kseq n) (M0_seq n) (NeZero.pos (M0_seq n)))
    rwa [Nat.add_zero] at hts
  have hFext_os_eq : ∀ {n : ℕ}, 1 ≤ kseq n → 2 ≤ M0_seq n → 0 ≤ βseq n →
      ∀ (o : Option ι) (r : ℕ),
        osCorrelator N (Lk_seq n) (βseq n) (F_ext n o) (r * 2 ^ (kseq n)) =
          weightedConnectedCorrelator (wk_seq n) (O_ext n o) (r + 1) := by
    intro n hk1 hM02 hβ0 o r
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 hβ0
        (hOext_zs n o) (hOext_gauge n o) (hOext_cont n o)
    have heven_fine : Lk_seq n 0 = 2 * (2 ^ (kseq n) * M0_seq n) := by
      dsimp only [Lk_seq]
      rw [rgScaleLattice_apply_m51 (kseq n) (Mseq_c n) 0]
      change 2 ^ (kseq n) * (2 * M0_seq n) = 2 * (2 ^ (kseq n) * M0_seq n)
      ring
    unfold osCorrelator
    change osCrossCorrelator N (Lk_seq n) (βseq n)
      (fun U => F0_ext n o (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
      (fun U => F0_ext n o (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
      (r * 2 ^ (kseq n)) = _
    rw [osCrossCorrelator_timeShift]
    change osCorrelator N (Lk_seq n) (βseq n) (F0_ext n o)
      (2 ^ (kseq n - 1) + 2 ^ (kseq n - 1) + r * 2 ^ (kseq n)) = _
    have hlag : 2 ^ (kseq n - 1) + 2 ^ (kseq n - 1) + r * 2 ^ (kseq n) =
        2 ^ (kseq n) * (r + 1) := by
      rw [two_mul_two_pow_sub_one_m51 hk1]; ring
    rw [hlag,
      osCorrelator_eq_sliceConnectedCorrelator heven_fine (βseq n) (hF0_zs n o) (hF0_cont n o),
      ← hm45_os.1.2.2 (r + 1)]
  have hvar_oct_pos_ev :
      ∀ᶠ n in atTop, 0 < weightedVariance (wk_seq n) (O_oct n) := by
    filter_upwards [hM0_top.eventually_ge_atTop 2, hLs_top.eventually_ge_atTop 2,
      hβ_top.eventually_ge_atTop 2] with n hM02 hLs2 hβ2
    have hMc2 : ∀ α : Fin 4, 2 ≤ Mseq_c n α := by
      intro α; dsimp only [Mseq_c]; fin_cases α
      · change 2 ≤ 2 * M0_seq n; omega
      · exact hLs2
      · exact hLs2
      · exact hLs2
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c n)).2.1 (kseq n) rfl hM02 (by linarith : 0 ≤ βseq n)
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (0 : Site4D (Mseq_c n)))
        (continuous_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n)))
    have hCc0 : weightedConnectedCorrelator (wk_seq n) (O_oct n) 0 =
        weightedVariance (wk_seq n) (O_oct n) := by
      dsimp only [wk_seq, Lk_seq, O_oct]
      rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    rw [← hCc0]
    exact ((coarseCubicAndOctahedralGlueball_2pow_coercivity_and_allTime_poly_survival
      hN (kseq n)).1.1 (rfl : Mseq_c n 0 = 2 * M0_seq n) hM02 hMc2 hβ2
      (rfl : (0 : Site4D (Mseq_c n)) 0 = 0)).2.2.2 0
  have hexpK_le_Γ1 : Real.exp (-K_phys * δ_RG) ≤ Γ none none 1 := by
    have hrhs_conv :
        Tendsto
          (fun j =>
            (Z_ext (φ j) none) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) none)
                (2 ^ (kseq (φ j))))
          atTop (nhds (Γ none none 1)) := by
      simpa only [sq, osCorrelator, Nat.one_mul] using hΓ_conv none none 1
    have hlhs_conv :
        Tendsto
          (fun j =>
            Real.exp
              (-((K_phys * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j))) /
                (1 - x_seq (φ j)))))
          atTop (nhds (Real.exp (-K_phys * δ_RG))) := by
      have hx_φ : Tendsto (fun j => x_seq (φ j)) atTop (nhds 0) :=
        hx_tendsto0.comp hφ_mono.tendsto_atTop
      have h1mx : Tendsto (fun j => 1 - x_seq (φ j)) atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub hx_φ
      rw [sub_zero] at h1mx
      have hnum :
          Tendsto (fun j => K_phys * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)))
            atTop (nhds (K_phys * δ_RG)) :=
        tendsto_const_nhds.mul hmesh_φ
      have hquot := hnum.div h1mx one_ne_zero
      rw [div_one] at hquot
      have hneg := hquot.neg
      rw [show -(K_phys * δ_RG) = -K_phys * δ_RG by ring] at hneg
      exact Real.continuous_exp.continuousAt.tendsto.comp hneg
    refine le_of_tendsto_of_tendsto hlhs_conv hrhs_conv ?_
    filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
      (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop 2)),
      (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0)),
      (hφ_mono.tendsto_atTop.eventually hvar_oct_pos_ev),
      (hφ_mono.tendsto_atTop.eventually hsurv_win_ev),
      (hφ_mono.tendsto_atTop.eventually hsurv_exact_ev)]
      with j hk1 hM02 hβ0 hvar_pos hsw hex
    have hC1_pos : 0 < weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 :=
      lt_of_lt_of_le (mul_pos hc_win_pos hvar_pos) hsw
    have hos1 := hFext_os_eq hk1 hM02 hβ0 none 1
    dsimp only [O_ext, Option.elim] at hos1
    rw [Nat.one_mul] at hos1
    rw [hos1]
    dsimp only [Z_ext, Option.elim]
    rw [inv_sqrt_sq_mul_eq_div_m51 hC1_pos]
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c (φ j))).2.1 (kseq (φ j)) rfl hM02 hβ0
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c (φ j))))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (0 : Site4D (Mseq_c (φ j))))
        (continuous_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c (φ j))))
    have hCc0 : weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 0 =
        weightedVariance (wk_seq (φ j)) (O_oct (φ j)) := by
      rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    have hlc1 :
        (weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1) ^ 2 ≤
          weightedVariance (wk_seq (φ j)) (O_oct (φ j)) *
            weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 2 := by
      have h := hm45_os.2.2.2.1 (by decide : 1 ≤ 1) (by omega : 1 ≤ M0_seq (φ j))
      dsimp only [wk_seq, Lk_seq, O_oct] at hCc0 ⊢
      rw [Nat.sub_self, hCc0] at h
      exact h
    have hrat_le :
        weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 /
            weightedVariance (wk_seq (φ j)) (O_oct (φ j)) ≤
          weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 2 /
            weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 := by
      rw [div_le_div_iff₀ hvar_pos hC1_pos]
      rw [sq] at hlc1
      linarith only [hlc1]
    exact le_trans ((le_div_iff₀ hvar_pos).mpr hex) hrat_le
  have hΓ_none_lc : ∀ r : ℕ, 1 ≤ r →
      (Γ none none r) ^ 2 ≤ Γ none none (r - 1) * Γ none none (r + 1) := by
    intro r hr1
    have hlhs :
        Tendsto
          (fun j =>
            ((Z_ext (φ j) none) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) none)
                (r * 2 ^ (kseq (φ j)))) ^ 2)
          atTop (nhds ((Γ none none r) ^ 2)) := by
      have h0 :
          Tendsto
            (fun j =>
              (Z_ext (φ j) none) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) none)
                  (r * 2 ^ (kseq (φ j))))
            atTop (nhds (Γ none none r)) := by
        simpa only [sq, osCorrelator] using hΓ_conv none none r
      exact h0.pow 2
    have hrhs :
        Tendsto
          (fun j =>
            ((Z_ext (φ j) none) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) none)
                ((r - 1) * 2 ^ (kseq (φ j)))) *
            ((Z_ext (φ j) none) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) none)
                ((r + 1) * 2 ^ (kseq (φ j)))))
          atTop (nhds (Γ none none (r - 1) * Γ none none (r + 1))) := by
      have h1 :
          Tendsto
            (fun j =>
              (Z_ext (φ j) none) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) none)
                  ((r - 1) * 2 ^ (kseq (φ j))))
            atTop (nhds (Γ none none (r - 1))) := by
        simpa only [sq, osCorrelator] using hΓ_conv none none (r - 1)
      have h2 :
          Tendsto
            (fun j =>
              (Z_ext (φ j) none) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) none)
                  ((r + 1) * 2 ^ (kseq (φ j))))
            atTop (nhds (Γ none none (r + 1))) := by
        simpa only [sq, osCorrelator] using hΓ_conv none none (r + 1)
      exact h1.mul h2
    refine le_of_tendsto_of_tendsto hlhs hrhs ?_
    filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
      (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop (r + 2))),
      (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0))]
      with j hk1 hM0r hβ0
    have hM02 : 2 ≤ M0_seq (φ j) := by omega
    have hm := hFext_os_eq hk1 hM02 hβ0 none r
    have hml := hFext_os_eq hk1 hM02 hβ0 none (r - 1)
    have hmr := hFext_os_eq hk1 hM02 hβ0 none (r + 1)
    dsimp only [O_ext, Option.elim] at hm hml hmr
    rw [hm, hml, hmr]
    have hm45_os :=
      (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
        (N := N) (M := Mseq_c (φ j))).2.1 (kseq (φ j)) rfl hM02 hβ0
        (isZeroSliceSpatialObservable_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c (φ j))))
        (zeroSliceOctahedralScalarPlaquette_gaugeTransform (0 : Site4D (Mseq_c (φ j))))
        (continuous_zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c (φ j))))
    have hlc := hm45_os.2.2.2.1 (by omega : 1 ≤ r + 1) (by omega : r + 1 ≤ M0_seq (φ j))
    have hsub1 : r + 1 - 1 = r - 1 + 1 := by omega
    rw [hsub1] at hlc
    calc ((Z_ext (φ j) none) ^ 2 *
            weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) (r + 1)) ^ 2
        = ((Z_ext (φ j) none) ^ 2) ^ 2 *
            (weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) (r + 1)) ^ 2 := by ring
      _ ≤ ((Z_ext (φ j) none) ^ 2) ^ 2 *
            (weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) (r - 1 + 1) *
              weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) (r + 1 + 1)) :=
          mul_le_mul_of_nonneg_left hlc (sq_nonneg _)
      _ = ((Z_ext (φ j) none) ^ 2 *
            weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) (r - 1 + 1)) *
          ((Z_ext (φ j) none) ^ 2 *
            weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) (r + 1 + 1)) := by ring
  have hΓ1_pos : 0 < Γ none none 1 := lt_of_lt_of_le (Real.exp_pos _) hexpK_le_Γ1
  have hΓ_none_lb : ∀ r : ℕ, Real.exp (-K_phys * ((r : ℝ) * δ_RG)) ≤ Γ none none r := by
    intro r
    have hpow := logConvex_unit0_pow_lower_bound_m51 hΓ00 hΓ1_pos hΓ_none_lc r
    have hexp_pow :
        Real.exp (-K_phys * ((r : ℝ) * δ_RG)) = (Real.exp (-K_phys * δ_RG)) ^ r := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hexp_pow]
    exact (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hexpK_le_Γ1 r).trans hpow
  let C₀_ext : ℝ := 1 / c_win
  have hC₀_pos : 0 < C₀_ext := div_pos zero_lt_one hc_win_pos
  have hC₀_ge1 : 1 ≤ C₀_ext := by
    dsimp only [C₀_ext]
    rw [le_div_iff₀ hc_win_pos, one_mul]
    exact le_of_lt hc_win_lt1
  have hdiag_C0 : ∀ (o : Option ι) (r : ℕ),
      0 ≤ Γ o o r ∧ Γ o o r ≤ C₀_ext * Real.exp (-(γ_phys * δ_RG) * (r : ℝ)) := by
    intro o r
    have hconv_r :
        Tendsto
          (fun j =>
            (Z_ext (φ j) o) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o)
                (r * 2 ^ (kseq (φ j))))
          atTop (nhds (Γ o o r)) := by
      simpa only [sq, osCorrelator] using hΓ_conv o o r
    have hrhs_lim :
        Tendsto
          (fun j =>
            C₀_ext *
              Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)))))
          atTop (nhds (C₀_ext * Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * δ_RG)))) := by
      have hc : Continuous (fun x : ℝ =>
          C₀_ext * Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * x))) :=
        continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul continuous_id)))
      exact (hc.tendsto δ_RG).comp hmesh_φ
    have hev_r :
        ∀ᶠ j in atTop,
          0 ≤ (Z_ext (φ j) o) ^ 2 *
            osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o)
              (r * 2 ^ (kseq (φ j))) ∧
          (Z_ext (φ j) o) ^ 2 *
            osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o)
              (r * 2 ^ (kseq (φ j))) ≤
            C₀_ext *
              Real.exp
                (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)))) := by
      filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
        (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop (max 2 (r + 1)))),
        (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0)),
        (hφ_mono.tendsto_atTop.eventually hvar_oct_pos_ev),
        (hφ_mono.tendsto_atTop.eventually hsurv_win_ev),
        (hφ_mono.tendsto_atTop.eventually hclust_ev)]
        with j hk1 hM0_max hβ0 hvar_pos hsw hcl
      have hM02 : 2 ≤ M0_seq (φ j) := le_trans (le_max_left _ _) hM0_max
      have hr_le : r + 1 ≤ M0_seq (φ j) := le_trans (le_max_right _ _) hM0_max
      rw [hFext_os_eq hk1 hM02 hβ0 o r]
      rcases hcl (hOext_zs (φ j) o) (hOext_gauge (φ j) o) (hOext_cont (φ j) o) hr_le with
        ⟨hC_nn, hC_le⟩
      have hexp_rew :
          Real.exp (-γ_phys * (((2 ^ (kseq (φ j)) * (r + 1) : ℕ) : ℝ) * aseq (φ j))) =
            Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)))) := by
        congr 1; push_cast; ring
      rw [hexp_rew] at hC_le
      refine ⟨mul_nonneg (sq_nonneg _) hC_nn, ?_⟩
      cases o with
      | none =>
          dsimp only [Z_ext, O_ext, Option.elim] at *
          have hC1_pos : 0 < weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1 :=
            lt_of_lt_of_le (mul_pos hc_win_pos hvar_pos) hsw
          rw [inv_sqrt_sq_mul_eq_div_m51 hC1_pos, div_le_iff₀ hC1_pos]
          calc weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) (r + 1)
              ≤ Real.exp
                  (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)))) *
                weightedVariance (wk_seq (φ j)) (O_oct (φ j)) := hC_le
            _ = (C₀_ext *
                  Real.exp
                    (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j))))) *
                (c_win * weightedVariance (wk_seq (φ j)) (O_oct (φ j))) := by
                  dsimp only [C₀_ext]
                  field_simp [ne_of_gt hc_win_pos]
            _ ≤ _ := mul_le_mul_of_nonneg_left hsw (by positivity)
      | some α =>
          dsimp only [Z_ext, O_ext, Option.elim] at *
          have hm45_os :=
            (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
              (N := N) (M := Mseq_c (φ j))).2.1 (kseq (φ j)) rfl hM02 hβ0
              (hOch_zs (φ j) α) (hOch_gauge (φ j) α) (hOch_cont (φ j) α)
          have hCc0 : weightedConnectedCorrelator (wk_seq (φ j)) (O_ch (φ j) α) 0 =
              weightedVariance (wk_seq (φ j)) (O_ch (φ j) α) := by
            rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
            unfold sliceConnectedCorrelator wilsonVariance
            simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
          have hvar_nn : 0 ≤ weightedVariance (wk_seq (φ j)) (O_ch (φ j) α) :=
            hCc0 ▸ hm45_os.2.1 0
          have hZ_le1 := inv_sqrt_sq_mul_le_one_m51 hvar_nn
          calc ((Real.sqrt (weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)))⁻¹) ^ 2 *
                  weightedConnectedCorrelator (wk_seq (φ j)) (O_ch (φ j) α) (r + 1)
              ≤ ((Real.sqrt (weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)))⁻¹) ^ 2 *
                  (Real.exp
                    (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)))) *
                    weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)) :=
                mul_le_mul_of_nonneg_left hC_le (sq_nonneg _)
            _ = Real.exp
                  (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)))) *
                (((Real.sqrt (weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)))⁻¹) ^ 2 *
                  weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)) := by ring
            _ ≤ Real.exp
                  (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)))) * 1 :=
                mul_le_mul_of_nonneg_left hZ_le1 (le_of_lt (Real.exp_pos _))
            _ ≤ C₀_ext *
                  Real.exp
                    (-γ_phys * (((r + 1 : ℕ) : ℝ) * (((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)))) := by
                rw [mul_one]
                exact le_mul_of_one_le_left (le_of_lt (Real.exp_pos _)) hC₀_ge1
    have hnn := ge_of_tendsto hconv_r (hev_r.mono fun _ h => h.1)
    have hhi := le_of_tendsto_of_tendsto hconv_r hrhs_lim (hev_r.mono fun _ h => h.2)
    refine ⟨hnn, hhi.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hC₀_pos))⟩
    have hγδ : 0 < γ_phys * δ_RG := mul_pos hγ_pos hδ_pos
    push_cast; linarith
  have hΓ_diag0_le1 : ∀ o : Option ι, 0 ≤ Γ o o 0 ∧ Γ o o 0 ≤ 1 := by
    intro o
    refine ⟨(hdiag_C0 o 0).1, ?_⟩
    cases o with
    | none => rw [hΓ00]
    | some α =>
        have hconv0 :
            Tendsto
              (fun j =>
                (Z_ext (φ j) (some α)) ^ 2 *
                  osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) (some α)) 0)
              atTop (nhds (Γ (some α) (some α) 0)) := by
          simpa only [sq, osCorrelator, Nat.zero_mul] using hΓ_conv (some α) (some α) 0
        refine le_of_tendsto hconv0 ?_
        filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
          (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop 2)),
          (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0)),
          (hφ_mono.tendsto_atTop.eventually ha_pos_ev),
          (hφ_mono.tendsto_atTop.eventually hclust_ev)]
          with j hk1 hM02 hβ0 ha_pos hcl
        have h0 := hFext_os_eq hk1 hM02 hβ0 (some α) 0
        dsimp only [Z_ext, O_ext, Option.elim] at *
        rw [Nat.zero_mul] at h0
        rw [h0]
        rcases hcl (hOch_zs (φ j) α) (hOch_gauge (φ j) α) (hOch_cont (φ j) α)
          (by omega : 1 ≤ M0_seq (φ j)) with ⟨_, hC_le⟩
        have hm45_os :=
          (multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
            (N := N) (M := Mseq_c (φ j))).2.1 (kseq (φ j)) rfl hM02 hβ0
            (hOch_zs (φ j) α) (hOch_gauge (φ j) α) (hOch_cont (φ j) α)
        have hCc0 : weightedConnectedCorrelator (wk_seq (φ j)) (O_ch (φ j) α) 0 =
            weightedVariance (wk_seq (φ j)) (O_ch (φ j) α) := by
          rw [hm45_os.1.2.1, hm45_os.1.2.2 0, Nat.mul_zero]
          unfold sliceConnectedCorrelator wilsonVariance
          simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
        have hvar_nn : 0 ≤ weightedVariance (wk_seq (φ j)) (O_ch (φ j) α) :=
          hCc0 ▸ hm45_os.2.1 0
        have hexp_le1 :
            Real.exp (-γ_phys * (((2 ^ (kseq (φ j)) * 1 : ℕ) : ℝ) * aseq (φ j))) ≤ 1 := by
          refine Real.exp_le_one_iff.mpr ?_
          have hnn :
              (0 : ℝ) ≤ γ_phys * (((2 ^ (kseq (φ j)) * 1 : ℕ) : ℝ) * aseq (φ j)) :=
            mul_nonneg (le_of_lt hγ_pos) (mul_nonneg (Nat.cast_nonneg _) (le_of_lt ha_pos))
          linarith
        calc ((Real.sqrt (weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)))⁻¹) ^ 2 *
                weightedConnectedCorrelator (wk_seq (φ j)) (O_ch (φ j) α) 1
            ≤ ((Real.sqrt (weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)))⁻¹) ^ 2 *
                (1 * weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)) :=
              mul_le_mul_of_nonneg_left
                (hC_le.trans (mul_le_mul_of_nonneg_right hexp_le1 hvar_nn)) (sq_nonneg _)
          _ = ((Real.sqrt (weightedVariance (wk_seq (φ j)) (O_ch (φ j) α)))⁻¹) ^ 2 *
                weightedVariance (wk_seq (φ j)) (O_ch (φ j) α) := by ring
          _ ≤ 1 := inv_sqrt_sq_mul_le_one_m51 hvar_nn
  have hdec_C0 : ∀ o₁ o₂ : Option ι, ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ r : ℕ,
      |Γ o₁ o₂ r| ≤ C₀ * Real.exp (-(γ_phys * δ_RG) * (r : ℝ)) := by
    intro o₁ o₂
    refine ⟨C₀_ext, le_of_lt hC₀_pos, fun r => ?_⟩
    have hsq_lim : (Γ o₁ o₂ r) ^ 2 ≤ Γ o₁ o₁ r * Γ o₂ o₂ r := by
      have hlhs :
          Tendsto
            (fun j =>
              ((Z_ext (φ j) o₁ * Z_ext (φ j) o₂) *
                osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                  (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j)))) ^ 2)
            atTop (nhds ((Γ o₁ o₂ r) ^ 2)) :=
        (hΓ_conv o₁ o₂ r).pow 2
      have hrhs :
          Tendsto
            (fun j =>
              ((Z_ext (φ j) o₁) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁)
                  (r * 2 ^ (kseq (φ j)))) *
              ((Z_ext (φ j) o₂) ^ 2 *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                  (r * 2 ^ (kseq (φ j)))))
            atTop (nhds (Γ o₁ o₁ r * Γ o₂ o₂ r)) := by
        have h1 :
            Tendsto
              (fun j =>
                (Z_ext (φ j) o₁) ^ 2 *
                  osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁)
                    (r * 2 ^ (kseq (φ j))))
              atTop (nhds (Γ o₁ o₁ r)) := by
          simpa only [sq, osCorrelator] using hΓ_conv o₁ o₁ r
        have h2 :
            Tendsto
              (fun j =>
                (Z_ext (φ j) o₂) ^ 2 *
                  osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                    (r * 2 ^ (kseq (φ j))))
              atTop (nhds (Γ o₂ o₂ r)) := by
          simpa only [sq, osCorrelator] using hΓ_conv o₂ o₂ r
        exact h1.mul h2
      refine le_of_tendsto_of_tendsto hlhs hrhs ?_
      filter_upwards [(hφ_mono.tendsto_atTop.eventually (hk_top.eventually_ge_atTop 1)),
        (hφ_mono.tendsto_atTop.eventually (hM0_top.eventually_ge_atTop (max 2 (r + 1)))),
        (hφ_mono.tendsto_atTop.eventually (hβ_top.eventually_ge_atTop 0))]
        with j hk1 hM0_max hβ0
      have hM02 : 2 ≤ M0_seq (φ j) := le_trans (le_max_left _ _) hM0_max
      have hr_le : r + 1 ≤ M0_seq (φ j) := le_trans (le_max_right _ _) hM0_max
      have hpow1 : 1 ≤ 2 ^ (kseq (φ j)) := Nat.one_le_pow _ 2 (by decide)
      have hMf2 : 2 ≤ 2 ^ (kseq (φ j)) * M0_seq (φ j) := by simpa only [Nat.one_mul] using Nat.mul_le_mul hpow1 hM02
      have heven_fine : Lk_seq (φ j) 0 = 2 * (2 ^ (kseq (φ j)) * M0_seq (φ j)) := by
        dsimp only [Lk_seq]
        rw [rgScaleLattice_apply_m51 (kseq (φ j)) (Mseq_c (φ j)) 0]
        change 2 ^ (kseq (φ j)) * (2 * M0_seq (φ j)) = 2 * (2 ^ (kseq (φ j)) * M0_seq (φ j))
        ring
      have hcs := osCrossCorrelator_sq_le_mul heven_fine hMf2 hβ0
        (hFext_win (φ j) o₁) (hFext_win (φ j) o₂)
        (half_window_le_fine_half_m51 hk1 hM02 hr_le)
      have hm := mul_le_mul_of_nonneg_left hcs (sq_nonneg (Z_ext (φ j) o₁ * Z_ext (φ j) o₂))
      calc ((Z_ext (φ j) o₁ * Z_ext (φ j) o₂) *
              osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j)))) ^ 2
          = (Z_ext (φ j) o₁ * Z_ext (φ j) o₂) ^ 2 *
              (osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j)))) ^ 2 := by ring
        _ ≤ (Z_ext (φ j) o₁ * Z_ext (φ j) o₂) ^ 2 *
              (osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁) (r * 2 ^ (kseq (φ j))) *
                osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                  (r * 2 ^ (kseq (φ j)))) := hm
        _ = ((Z_ext (φ j) o₁) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₁)
                (r * 2 ^ (kseq (φ j)))) *
            ((Z_ext (φ j) o₂) ^ 2 *
              osCorrelator N (Lk_seq (φ j)) (βseq (φ j)) (F_ext (φ j) o₂)
                (r * 2 ^ (kseq (φ j)))) := by ring
    have h1 := hdiag_C0 o₁ r
    have h2 := hdiag_C0 o₂ r
    set B := C₀_ext * Real.exp (-(γ_phys * δ_RG) * (r : ℝ))
    have hB_nn : 0 ≤ B := by positivity
    have hprod_le : Γ o₁ o₁ r * Γ o₂ o₂ r ≤ B ^ 2 := by
      calc Γ o₁ o₁ r * Γ o₂ o₂ r
          ≤ B * B := mul_le_mul h1.2 h2.2 h2.1 hB_nn
        _ = B ^ 2 := by ring
    have habs_sq : |Γ o₁ o₂ r| ^ 2 ≤ B ^ 2 := by
      rw [sq_abs]; exact hsq_lim.trans hprod_le
    exact le_of_sq_le_sq_nonneg_m51 (abs_nonneg _) hB_nn habs_sq
  rcases osQuotientShift_semigroup_and_contraction hΓ hbd
    (mul_nonneg (le_of_lt hγ_pos) (le_of_lt hδ_pos)) hdec_C0 with
    ⟨_, _, _, _, hTinner_γ, hTnorm_γ⟩
  have hΓ_cross_γ :
      ∀ (o₁ o₂ : Option ι) (r : ℕ),
        |Γ o₁ o₂ r| ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG)) := by
    intro o₁ o₂ r
    have hch_le1 : ∀ o : Option ι,
        0 ≤ osQuotientNormSq hΓ (osChannelClass hΓ o) ∧
          osQuotientNormSq hΓ (osChannelClass hΓ o) ≤ 1 := by
      intro o
      have h0 := hTch o o 0
      rw [hT0] at h0
      unfold osQuotientNormSq
      rw [h0, Complex.ofReal_re]
      exact hΓ_diag0_le1 o
    have hin := hTinner_γ r (osChannelClass hΓ o₁) (osChannelClass hΓ o₂)
    rw [hTch o₁ o₂ r, Complex.norm_real, Real.norm_eq_abs] at hin
    have hsqrt_le1 :
        Real.sqrt (osQuotientNormSq hΓ (osChannelClass hΓ o₁) *
          osQuotientNormSq hΓ (osChannelClass hΓ o₂)) ≤ 1 := by
      calc Real.sqrt (osQuotientNormSq hΓ (osChannelClass hΓ o₁) *
              osQuotientNormSq hΓ (osChannelClass hΓ o₂))
          ≤ Real.sqrt (1 * 1) :=
            Real.sqrt_le_sqrt
              (mul_le_mul (hch_le1 o₁).2 (hch_le1 o₂).2 (hch_le1 o₂).1 zero_le_one)
        _ = 1 := by simp
    have harg : -(γ_phys * δ_RG) * (r : ℝ) = -γ_phys * ((r : ℝ) * δ_RG) := by ring
    rw [harg] at hin
    exact hin.trans (by
      calc Real.sqrt (osQuotientNormSq hΓ (osChannelClass hΓ o₁) *
              osQuotientNormSq hΓ (osChannelClass hΓ o₂)) *
            Real.exp (-γ_phys * ((r : ℝ) * δ_RG))
          ≤ 1 * Real.exp (-γ_phys * ((r : ℝ) * δ_RG)) :=
            mul_le_mul_of_nonneg_right hsqrt_le1 (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-γ_phys * ((r : ℝ) * δ_RG)) := one_mul _)
  have hΓ_none_ub : ∀ r : ℕ, Γ none none r ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG)) :=
    fun r => (le_abs_self _).trans (hΓ_cross_γ none none r)
  have hT1_le_γ : osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-γ_phys * δ_RG) := by
    refine ((osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd 1).2.2.2
      (le_of_lt (Real.exp_pos _))).mpr fun Ψ => ?_
    have h := hTnorm_γ 1 Ψ
    have hexp_sq :
        Real.exp (-2 * (γ_phys * δ_RG) * ((1 : ℕ) : ℝ)) =
          (Real.exp (-γ_phys * δ_RG)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hexp_sq, mul_comm] at h
    exact h
  have hexpK_le_T1 : Real.exp (-K_phys * δ_RG) ≤ osQuotientShiftOpNorm hΓ hbd 1 := by
    have hnorm_T1 :
        osQuotientNormSq hΓ (osQuotientShift hΓ hbd 1 (osChannelClass hΓ none)) =
          Γ none none 2 := by
      unfold osQuotientNormSq
      rw [hTsa 1, hTcomp 1 1, show 1 + 1 = 2 by decide, hTch none none 2, Complex.ofReal_re]
    have hpt1 := (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd 1).2.2.1
      (osChannelClass hΓ none)
    rw [hnorm_T1, hnorm_none, mul_one] at hpt1
    have hlc1 := hΓ_none_lc 1 le_rfl
    rw [Nat.sub_self, hΓ00, one_mul] at hlc1
    have hsq_le : (Γ none none 1) ^ 2 ≤ (osQuotientShiftOpNorm hΓ hbd 1) ^ 2 :=
      hlc1.trans hpt1
    have hT1_nn := (osQuotientShiftOpNorm_bounds_and_le_iff hΓ hbd 1).1
    have hΓ1_le_T1 : Γ none none 1 ≤ osQuotientShiftOpNorm hΓ hbd 1 := by
      calc Γ none none 1
          = Real.sqrt ((Γ none none 1) ^ 2) := (Real.sqrt_sq (le_of_lt hΓ1_pos)).symm
        _ ≤ Real.sqrt ((osQuotientShiftOpNorm hΓ hbd 1) ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = osQuotientShiftOpNorm hΓ hbd 1 := Real.sqrt_sq hT1_nn
    exact hexpK_le_Γ1.trans hΓ1_le_T1
  have hT1_pos : 0 < osQuotientShiftOpNorm hΓ hbd 1 :=
    lt_of_lt_of_le (Real.exp_pos _) hexpK_le_T1
  have hγ_le_gap : γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG := by
    unfold osQuotientSpectralGap
    have hlog := Real.log_le_log hT1_pos hT1_le_γ
    rw [Real.log_exp] at hlog
    rw [le_div_iff₀ hδ_pos]
    linarith
  have hm_le_K : m_gap ≤ K_phys := by
    have ht_top : Tendsto (fun r : ℕ => (((r + 1 : ℕ) : ℝ) * δ_RG)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hδ_pos
    have hsub_lim :
        Tendsto
          (fun r : ℕ =>
            (-Real.log (H_cont (((r + 1 : ℕ) : ℝ) * δ_RG))) / (((r + 1 : ℕ) : ℝ) * δ_RG))
          atTop (nhds m_gap) :=
      hH_lim.comp ht_top
    refine le_of_tendsto hsub_lim (Filter.Eventually.of_forall fun r => ?_)
    have ht_pos : 0 < ((r + 1 : ℕ) : ℝ) * δ_RG := mul_pos (by positivity) hδ_pos
    rw [← hΓ_H (r + 1)]
    have hlb := hΓ_none_lb (r + 1)
    have hlog := Real.log_le_log (Real.exp_pos _) hlb
    rw [Real.log_exp] at hlog
    rw [div_le_iff₀ ht_pos]
    linarith
  exact ⟨hcard48, hcard96, hF_oct,
    ⟨φ, δ_RG, H_cont, Γ, hΓ, hbd,
      hφ_mono, hδ_lo, hδ_hi, hmesh_φ, hΓ_conv,
      hΓ_H, hΓ00, hexpK_le_Γ1,
      fun r => ⟨hΓ_none_lb r, hΓ_none_ub r⟩,
      hΓ_cross_γ,
      hH_cont, hH_le0, hH_unif,
      hnorm_pos, hne0, hnorm_none,
      hT0, hTcomp, hTsa, hTch, hsuper,
      hexpK_le_T1, hT1_le_γ, hTn_pow, hT_gap_dec,
      ⟨m_gap, hγ_pos, hγ_le_gap, hgap_le_m, hm_le_K, hH_lim, heff_Δt, heff_δ⟩⟩⟩

/-- **Section 3 Public Theorem — Inter-Scale Coarse Collar Amplification (`r_n → k_n`),
Factor-2-Free & `d_RG`-Free Physical-Rate `OSQuotientSpace` Construction, and Unified
Intermediate-Scale Collar + Dirichlet-Smoothness Continuum Mass-Gap Bridge**:
1. **Exact Inter-Scale Pushforward & Exponential Amplification of
   `HasCoarseSpatialBoundaryCovarianceDecay`, plus Unconditional Admissibility of Canonical UV
   Scales (`0`, `halfUVPerturbativeRGScale`, `uvPerturbativeRGScale`)**:
   - Across any `m : ℕ` dyadic RG steps, `HasCoarseSpatialBoundaryCovarianceDecay` at spatial-collar
     radii `(2^m · M₀, 2^m · s₁, 2^m · s₂)` on `rgScaleLattice m M` pushes forward with zero loss
     of contraction factor `q` to `(M₀, s₁, s₂)` on `(M, iteratedPushWeight m w)`;
   - For any `r ≤ k` on `M 0 = 2 M₀` (`2 ≤ M₀`, `0 ≤ β`, `0 ≤ η`), antipodal collar decay at
     intermediate scale `r` with rate `η` amplifies by `2^{k - r}` to `q_amp = exp(-η · 2^{k - r})`
     per physical `k`-block (`C^{w_k}_O(τ) ≤ exp(-γ_phys · (2^k τ · a)) · Var_{w_k}(O)` whenever
     `γ_phys · (2^r a) ≤ η`), while `0`, `halfUVPerturbativeRGScale N (β_n)`, and
     `uvPerturbativeRGScale N (β_n)` unconditionally satisfy `r'_n ≤ k_n` eventually and
     `k_n - r'_n → +∞`.
2. **Single-Input (`c_RG`-Free, Per-Channel-Hypothesis-Free) Intermediate-Scale Antipodal Collar
   Contraction to Factor-2-Free & `d_RG`-Free Multi-Channel `OSQuotientSpace hΓ`**:
   Given scale-covariant antipodal coarse collar contraction at **any** intermediate RG depth
   `r_seq n ≤ kseq n` with physical inverse-length rate `0 < γ_phys`
   (`γ_phys · (2^{r_n} a_n) ≤ η_n`), extracts `(φ, δ_RG, Γ, hΓ, hbd)` under variance normalization
   `Z_var` with `|Γ o₁ o₂ r| ≤ exp(-γ_phys · (r + 1) δ_RG)`, `‖T_1‖_op ≤ exp(-γ_phys · δ_RG) < 1`,
   exact `C = +1 / -1` superselection orthogonality, exact 3-way `0^{++}` non-triviality `↔`, and
   **factor-2-free, `d_RG`-free** lower spectral gap bound
   `0 < γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ≤ (-ln (Γ o o 0)) / δ_RG` on any surviving
   channel `osChannelClass hΓ o ≠ 0`.
3. **Unified Two-Sided Factor-2-Free, `d_RG`-Free, `δ_RG`-Free Continuum Mass-Gap Closure
   (`0 < γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ≤ K_phys`)**:
   Combining intermediate-scale antipodal collar contraction (`0 < γ_phys` at `r_seq n ≤ kseq n`)
   with intermediate-scale unit-step Dirichlet smoothness (`0 < K_phys` at any `r'_seq n ≤ kseq n`
   with `kseq n - r'_seq n → +∞`) constructs the 96-element `O_h × ℤ_2^C`-invariant continuous-time
   `H_cont` + multi-channel `OSQuotientSpace hΓ` limit satisfying
   `exp(-K_phys · r δ_RG) ≤ Γ none none r = H_cont (r · δ_RG) ≤ exp(-γ_phys · r δ_RG)`,
   `exp(-K_phys · δ_RG) ≤ ‖T_1‖_op ≤ exp(-γ_phys · δ_RG)`, and the unified two-sided physical
   continuum mass-gap sandwich
   `0 < γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ≤ K_phys`. -/
theorem interScale_collarAmplification_and_dirichletSmoothness_continuum_massGap_bridge
    {N : ℕ} :
    ((∀ (m : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (M₀ s₁ s₂ : ℕ) {q : ℝ}
        {w : GaugeConfig N (rgScaleLattice m M) → ℝ},
        Continuous w → (∀ U, 0 < w U) →
        (∀ (Γ : Site4D (rgScaleLattice m M) → SUN N) U, w (gaugeTransform Γ U) = w U) →
        HasCoarseSpatialBoundaryCovarianceDecay N (rgScaleLattice m M)
          (2 ^ m * M₀) (2 ^ m * s₁) (2 ^ m * s₂) w q →
          HasCoarseSpatialBoundaryCovarianceDecay N M M₀ s₁ s₂ (iteratedPushWeight m w) q) ∧
      (∀ {r k : ℕ}, r ≤ k →
        ∀ {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {M₀ : ℕ},
          M 0 = 2 * M₀ → 2 ≤ M₀ →
          ∀ {β η : ℝ}, 0 ≤ β → 0 ≤ η →
            HasCoarseSpatialBoundaryCovarianceDecay N (rgScaleLattice (k - r) M)
              (2 ^ (k - r) * M₀) 0 (2 ^ (k - r) * M₀)
              (iteratedPushWeight r
                (boltzmannWeight (N := N)
                  (L := rgScaleLattice r (rgScaleLattice (k - r) M)) β))
              ((Real.exp (-η)) ^ (2 ^ (k - r) * M₀)) →
            let m := k - r
            let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := rgScaleLattice k M) β)
            let q_amp : ℝ := Real.exp (-η * ((2 ^ m : ℕ) : ℝ))
            HasCoarseSpatialBoundaryCovarianceDecay N M M₀ 0 M₀ wk (q_amp ^ M₀) ∧
            (∀ {O : GaugeConfig N M → ℝ},
              IsZeroSliceSpatialObservable O →
              (∀ (γ : Site4D M → SUN N) (V : GaugeConfig N M), O (gaugeTransform γ V) = O V) →
              Continuous O →
              (∀ {τ : ℕ}, τ ≤ M₀ →
                0 ≤ weightedConnectedCorrelator wk O τ ∧
                weightedConnectedCorrelator wk O τ ≤ q_amp ^ τ * weightedVariance wk O) ∧
              (0 < η →
                coarseTemporalSusceptibility wk O ≤
                  ((1 + q_amp) / (1 - q_amp)) * weightedVariance wk O ∧
                ∀ {μ_RG : ℝ}, 0 ≤ μ_RG → μ_RG < η * ((2 ^ m : ℕ) : ℝ) →
                  coarseMassTiltedSusceptibility wk μ_RG O ≤
                    ((1 + Real.exp μ_RG * q_amp) / (1 - Real.exp μ_RG * q_amp)) *
                      weightedVariance wk O) ∧
              (∀ {γ_phys a : ℝ}, 0 ≤ a → γ_phys * (((2 ^ r : ℕ) : ℝ) * a) ≤ η →
                ∀ {τ : ℕ}, τ ≤ M₀ →
                  weightedConnectedCorrelator wk O τ ≤
                    Real.exp (-γ_phys * (((2 ^ k * τ : ℕ) : ℝ) * a)) *
                      weightedVariance wk O))) ∧
      (1 ≤ N → ∀ {Λ_L d_RG : ℝ}, 0 < Λ_L → 0 < d_RG →
        ∀ {βseq : ℕ → ℝ}, Tendsto βseq atTop atTop →
          let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
          let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
          ((∀ᶠ n in atTop, 0 ≤ kseq n) ∧ Tendsto (fun n => kseq n - 0) atTop atTop) ∧
          ((∀ᶠ n in atTop, halfUVPerturbativeRGScale N (βseq n) ≤ kseq n) ∧
            Tendsto (fun n => kseq n - halfUVPerturbativeRGScale N (βseq n)) atTop atTop) ∧
          ((∀ᶠ n in atTop, uvPerturbativeRGScale N (βseq n) ≤ kseq n) ∧
            Tendsto (fun n => kseq n - uvPerturbativeRGScale N (βseq n)) atTop atTop))) ∧
    (2 ≤ N →
      ∀ {Λ_L d_RG γ_phys : ℝ},
        0 < Λ_L → 0 < d_RG → 0 < γ_phys →
        ∀ {ι : Type*} [Fintype ι]
          (βseq : ℕ → ℝ), Tendsto βseq atTop atTop →
        ∀ (M0_seq Ls_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ls_seq n)]
          (r_seq : ℕ → ℕ) (η_seq : ℕ → ℝ),
          let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
          let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
          let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (Ls_seq n)
          let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
          let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
            iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
          let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
            zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
          ∀ (O_ch : ∀ n, ι → GaugeConfig N (Mseq_c n) → ℝ),
            (∀ n α, IsZeroSliceSpatialObservable (O_ch n α)) →
            (∀ n α (γ : Site4D (Mseq_c n) → SUN N) V, O_ch n α (gaugeTransform γ V) = O_ch n α V) →
            (∀ n α, Continuous (O_ch n α)) →
            Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
            Tendsto (fun n => ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n) atTop atTop →
            (∀ᶠ n in atTop,
              r_seq n ≤ kseq n ∧
              γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) * aseq n) ≤ η_seq n ∧
              HasCoarseSpatialBoundaryCovarianceDecay N
                (rgScaleLattice (kseq n - r_seq n) (Mseq_c n))
                (2 ^ (kseq n - r_seq n) * M0_seq n) 0 (2 ^ (kseq n - r_seq n) * M0_seq n)
                (iteratedPushWeight (r_seq n)
                  (boltzmannWeight (N := N)
                    (L := rgScaleLattice (r_seq n)
                      (rgScaleLattice (kseq n - r_seq n) (Mseq_c n)))
                    (βseq n)))
                ((Real.exp (-η_seq n)) ^ (2 ^ (kseq n - r_seq n) * M0_seq n))) →
            let O_ext : ∀ n, Option ι → GaugeConfig N (Mseq_c n) → ℝ :=
              fun n o => Option.elim o (O_oct n) (O_ch n)
            let F_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
              fun n o U =>
                O_ext n o
                  (pureRGDecimate (kseq n)
                    (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
            let Z_var : ℕ → Option ι → ℝ :=
              fun n o => (Real.sqrt (weightedVariance (wk_seq n) (O_ext n o)))⁻¹
            (∀ᶠ n in atTop,
              ∀ {O : GaugeConfig N (Mseq_c n) → ℝ},
                IsZeroSliceSpatialObservable O →
                (∀ (γ : Site4D (Mseq_c n) → SUN N) (V : GaugeConfig N (Mseq_c n)),
                  O (gaugeTransform γ V) = O V) →
                Continuous O →
                ∀ {τ : ℕ}, τ ≤ M0_seq n →
                  0 ≤ weightedConnectedCorrelator (wk_seq n) O τ ∧
                  weightedConnectedCorrelator (wk_seq n) O τ ≤
                    Real.exp (-γ_phys * (((2 ^ (kseq n) * τ : ℕ) : ℝ) * aseq n)) *
                      weightedVariance (wk_seq n) O) ∧
            ∃ (φ : ℕ → ℕ) (δ_RG : ℝ)
              (Γ : Option ι → Option ι → ℕ → ℝ)
              (hΓ : IsJointMultiChannelOSGramFamily Γ)
              (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B),
              StrictMono φ ∧
              d_RG / 2 ≤ δ_RG ∧
              δ_RG ≤ d_RG ∧
              Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
              (∀ (o₁ o₂ : Option ι) (r : ℕ),
                Tendsto
                  (fun j =>
                    (Z_var (φ j) o₁ * Z_var (φ j) o₂) *
                      osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                        (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
                  atTop (nhds (Γ o₁ o₂ r))) ∧
              (∀ (o₁ o₂ : Option ι) (r : ℕ),
                |Γ o₁ o₂ r| ≤ Real.exp (-γ_phys * (((r + 1 : ℕ) : ℝ) * δ_RG))) ∧
              (∀ o : Option ι,
                IsStieltjesHankelPositiveCorrelator (Γ o o) ∧
                  IsContinuumOSCorrelator (Γ o o) ∧
                  Antitone (Γ o o) ∧
                  0 ≤ Γ o o 0 ∧
                  Γ o o 0 ≤ Real.exp (-γ_phys * δ_RG) ∧
                  (Γ o o 0) ^ 2 ≤ Γ o o 1 ∧
                  ∀ r : ℕ, (Γ o o 0) ^ (r + 1) ≤ Γ o o r) ∧
              (∀ Ψ : OSQuotientSpace hΓ,
                0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
              (∀ o : Option ι, osQuotientNormSq hΓ (osChannelClass hΓ o) = Γ o o 0) ∧
              (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
              (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
                osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
                  osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
              (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
                osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
                  osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
              (∀ (o₁ o₂ : Option ι) (r : ℕ),
                osQuotientInner hΓ (osChannelClass hΓ o₁)
                  (osQuotientShift hΓ hbd r (osChannelClass hΓ o₂)) = (Γ o₁ o₂ r : ℂ)) ∧
              (∀ α : ι,
                (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
                  O_ch n α (chargeConjConfig V) = -O_ch n α V) →
                ∀ r : ℕ,
                  Γ none (some α) r = 0 ∧
                  osQuotientInner hΓ (osChannelClass hΓ none)
                    (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) ∧
              osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-γ_phys * δ_RG) ∧
              (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
                osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
                  Real.exp (-2 * γ_phys * ((r : ℝ) * δ_RG)) * osQuotientNormSq hΓ Ψ) ∧
              ((osChannelClass hΓ none ≠ 0 ↔ 0 < Γ none none 0) ∧
                (0 < Γ none none 0 ↔
                  ∃ c_RG : ℝ, 0 < c_RG ∧
                    ∀ᶠ j in atTop,
                      c_RG * weightedVariance (wk_seq (φ j)) (O_oct (φ j)) ≤
                        weightedConnectedCorrelator (wk_seq (φ j)) (O_oct (φ j)) 1)) ∧
              (∀ o : Option ι,
                osChannelClass hΓ o ≠ 0 →
                  Γ o o 0 ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
                  (∀ r : ℕ,
                    osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
                  (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
                    osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
                      Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                        osQuotientNormSq hΓ Ψ) ∧
                  0 < γ_phys ∧
                  γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
                  osQuotientSpectralGap hΓ hbd δ_RG ≤ (-Real.log (Γ o o 0)) / δ_RG)) ∧
    (2 ≤ N →
      ∀ {Λ_L d_RG γ_phys K_phys : ℝ},
        0 < Λ_L → 0 < d_RG → 0 < γ_phys → 0 < K_phys →
        ∀ {ι : Type*} [Fintype ι]
          (βseq : ℕ → ℝ), Tendsto βseq atTop atTop →
        ∀ (M0_seq Ls_seq : ℕ → ℕ) [∀ n, NeZero (M0_seq n)] [∀ n, NeZero (Ls_seq n)]
          (r_seq r'_seq : ℕ → ℕ) (η_seq : ℕ → ℝ),
          let aseq : ℕ → ℝ := fun n => twoLoopLatticeSpacing N Λ_L (βseq n)
          let kseq : ℕ → ℕ := fun n => dyadicPhysicalRGScale d_RG (aseq n)
          let Mseq_c : ℕ → Fin 4 → ℕ := fun n => spIsoTorus (2 * M0_seq n) (Ls_seq n)
          let Lk_seq : ℕ → Fin 4 → ℕ := fun n => rgScaleLattice (kseq n) (Mseq_c n)
          let Lseq : ℕ → Fin 4 → ℕ := fun n =>
            spIsoTorus (2 ^ (kseq n) * (2 * M0_seq n)) (2 ^ (kseq n) * Ls_seq n)
          let wk_seq : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
            iteratedPushWeight (kseq n) (boltzmannWeight (N := N) (L := Lk_seq n) (βseq n))
          let O_oct : ∀ n, GaugeConfig N (Mseq_c n) → ℝ := fun n =>
            zeroSliceOctahedralScalarPlaquette (0 : Site4D (Mseq_c n))
          let F_phys : ∀ n, GaugeConfig N (Lseq n) → ℝ := fun n =>
            O_oct n ∘ spIsoPureRGDecimate (kseq n)
          ∀ (O_ch : ∀ n, ι → GaugeConfig N (Mseq_c n) → ℝ),
            (∀ n α, IsZeroSliceSpatialObservable (O_ch n α)) →
            (∀ n α (γ : Site4D (Mseq_c n) → SUN N) V, O_ch n α (gaugeTransform γ V) = O_ch n α V) →
            (∀ n α, Continuous (O_ch n α)) →
            Tendsto (fun n => ((2 ^ (kseq n) * (2 * M0_seq n) : ℕ) : ℝ) * aseq n) atTop atTop →
            Tendsto (fun n => ((2 ^ (kseq n) * Ls_seq n : ℕ) : ℝ) * aseq n) atTop atTop →
            (∀ᶠ n in atTop,
              r_seq n ≤ kseq n ∧
              γ_phys * (((2 ^ (r_seq n) : ℕ) : ℝ) * aseq n) ≤ η_seq n ∧
              HasCoarseSpatialBoundaryCovarianceDecay N
                (rgScaleLattice (kseq n - r_seq n) (Mseq_c n))
                (2 ^ (kseq n - r_seq n) * M0_seq n) 0 (2 ^ (kseq n - r_seq n) * M0_seq n)
                (iteratedPushWeight (r_seq n)
                  (boltzmannWeight (N := N)
                    (L := rgScaleLattice (r_seq n)
                      (rgScaleLattice (kseq n - r_seq n) (Mseq_c n)))
                    (βseq n)))
                ((Real.exp (-η_seq n)) ^ (2 ^ (kseq n - r_seq n) * M0_seq n))) →
            (∀ᶠ n in atTop, r'_seq n ≤ kseq n) →
            Tendsto (fun n => kseq n - r'_seq n) atTop atTop →
            (∀ᶠ n in atTop,
              coarseUnitStepDirichletEnergy
                (iteratedPushWeight (r'_seq n)
                  (boltzmannWeight (N := N)
                    (L := rgScaleLattice (r'_seq n)
                      (rgScaleLattice (kseq n - r'_seq n) (Mseq_c n)))
                    (βseq n)))
                (O_oct n ∘ pureRGDecimate (kseq n - r'_seq n)) ≤
              2 * (K_phys * (((2 ^ (r'_seq n) : ℕ) : ℝ) * aseq n)) *
                weightedVariance (wk_seq n) (O_oct n)) →
            let O_ext : ∀ n, Option ι → GaugeConfig N (Mseq_c n) → ℝ :=
              fun n o => Option.elim o (O_oct n) (O_ch n)
            let F_ext : ∀ n, Option ι → GaugeConfig N (Lk_seq n) → ℝ :=
              fun n o U =>
                O_ext n o
                  (pureRGDecimate (kseq n)
                    (timeShiftConfig ((2 ^ (kseq n - 1) : ℕ) : ZMod (Lk_seq n 0)) U))
            let Z_ext : ℕ → Option ι → ℝ :=
              fun n o =>
                Option.elim o
                  ((Real.sqrt (weightedConnectedCorrelator (wk_seq n) (O_oct n) 1))⁻¹)
                  (fun α => (Real.sqrt (weightedVariance (wk_seq n) (O_ch n α)))⁻¹)
            Fintype.card OctahedralGroup48 = 48 ∧
            Fintype.card OctahedralChargeGroup96 = 96 ∧
            (∀ (n : ℕ) (gc : OctahedralChargeGroup96) (U : GaugeConfig N (Lseq n)),
              F_phys n (octahedralChargeActConfig gc U) = F_phys n U) ∧
            ∃ (φ : ℕ → ℕ) (δ_RG : ℝ) (H_cont : ℝ → ℝ)
              (Γ : Option ι → Option ι → ℕ → ℝ)
              (hΓ : IsJointMultiChannelOSGramFamily Γ)
              (hbd : ∀ o₁ o₂ : Option ι, ∃ B : ℝ, ∀ r : ℕ, |Γ o₁ o₂ r| ≤ B),
              StrictMono φ ∧
              d_RG / 2 ≤ δ_RG ∧
              δ_RG ≤ d_RG ∧
              Tendsto (fun j => ((2 ^ (kseq (φ j)) : ℕ) : ℝ) * aseq (φ j)) atTop (nhds δ_RG) ∧
              (∀ (o₁ o₂ : Option ι) (r : ℕ),
                Tendsto
                  (fun j =>
                    (Z_ext (φ j) o₁ * Z_ext (φ j) o₂) *
                      osCrossCorrelator N (Lk_seq (φ j)) (βseq (φ j))
                        (F_ext (φ j) o₁) (F_ext (φ j) o₂) (r * 2 ^ (kseq (φ j))))
                  atTop (nhds (Γ o₁ o₂ r))) ∧
              (∀ r : ℕ, Γ none none r = H_cont ((r : ℝ) * δ_RG)) ∧
              Γ none none 0 = 1 ∧
              Real.exp (-K_phys * δ_RG) ≤ Γ none none 1 ∧
              (∀ r : ℕ,
                Real.exp (-K_phys * ((r : ℝ) * δ_RG)) ≤ Γ none none r ∧
                  Γ none none r ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG))) ∧
              (∀ (o₁ o₂ : Option ι) (r : ℕ),
                |Γ o₁ o₂ r| ≤ Real.exp (-γ_phys * ((r : ℝ) * δ_RG))) ∧
              Continuous H_cont ∧
              (∀ t : ℝ, t ≤ 0 → H_cont t = 1) ∧
              (∀ T : ℝ, 0 ≤ T → ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
                ∀ t ∈ Set.Icc (0 : ℝ) T,
                  |posTimeStepCorrelator N (Lseq (φ j)) (βseq (φ j)) (F_phys (φ j))
                    (2 ^ (kseq (φ j))) (aseq (φ j)) t - H_cont t| < ε) ∧
              (∀ Ψ : OSQuotientSpace hΓ,
                0 ≤ osQuotientNormSq hΓ Ψ ∧ (osQuotientNormSq hΓ Ψ = 0 ↔ Ψ = 0)) ∧
              osChannelClass hΓ none ≠ 0 ∧
              osQuotientNormSq hΓ (osChannelClass hΓ none) = 1 ∧
              (∀ Ψ : OSQuotientSpace hΓ, osQuotientShift hΓ hbd 0 Ψ = Ψ) ∧
              (∀ (τ₁ τ₂ : ℕ) (Ψ : OSQuotientSpace hΓ),
                osQuotientShift hΓ hbd τ₁ (osQuotientShift hΓ hbd τ₂ Ψ) =
                  osQuotientShift hΓ hbd (τ₁ + τ₂) Ψ) ∧
              (∀ (τ : ℕ) (Ψ Φ : OSQuotientSpace hΓ),
                osQuotientInner hΓ (osQuotientShift hΓ hbd τ Ψ) Φ =
                  osQuotientInner hΓ Ψ (osQuotientShift hΓ hbd τ Φ)) ∧
              (∀ (o₁ o₂ : Option ι) (r : ℕ),
                osQuotientInner hΓ (osChannelClass hΓ o₁)
                  (osQuotientShift hΓ hbd r (osChannelClass hΓ o₂)) = (Γ o₁ o₂ r : ℂ)) ∧
              (∀ α : ι,
                (∀ᶠ n in atTop, ∀ V : GaugeConfig N (Mseq_c n),
                  O_ch n α (chargeConjConfig V) = -O_ch n α V) →
                ∀ r : ℕ,
                  Γ none (some α) r = 0 ∧
                  osQuotientInner hΓ (osChannelClass hΓ none)
                    (osQuotientShift hΓ hbd r (osChannelClass hΓ (some α))) = 0) ∧
              Real.exp (-K_phys * δ_RG) ≤ osQuotientShiftOpNorm hΓ hbd 1 ∧
              osQuotientShiftOpNorm hΓ hbd 1 ≤ Real.exp (-γ_phys * δ_RG) ∧
              (∀ r : ℕ,
                osQuotientShiftOpNorm hΓ hbd r = (osQuotientShiftOpNorm hΓ hbd 1) ^ r) ∧
              (∀ (r : ℕ) (Ψ : OSQuotientSpace hΓ),
                osQuotientNormSq hΓ (osQuotientShift hΓ hbd r Ψ) ≤
                  Real.exp (-2 * osQuotientSpectralGap hΓ hbd δ_RG * ((r : ℝ) * δ_RG)) *
                    osQuotientNormSq hΓ Ψ) ∧
              (∃ m_gap : ℝ,
                0 < γ_phys ∧
                γ_phys ≤ osQuotientSpectralGap hΓ hbd δ_RG ∧
                osQuotientSpectralGap hΓ hbd δ_RG ≤ m_gap ∧
                m_gap ≤ K_phys ∧
                Tendsto (fun t : ℝ => (-Real.log (H_cont t)) / t) atTop (nhds m_gap) ∧
                (∀ Δt : ℝ, 0 < Δt →
                  Tendsto (continuumEffectiveMass Δt (fun r : ℕ => H_cont ((r : ℝ) * Δt)))
                    atTop (nhds m_gap)) ∧
                Tendsto (continuumEffectiveMass δ_RG (Γ none none)) atTop (nhds m_gap))) := by
  refine ⟨⟨fun m _ _ M₀ s₁ s₂ _ _ hwc hwp hwg hd =>
        hasCoarseSpatialBoundaryCovarianceDecay_iteratedPushWeight_m51 m M₀ s₁ s₂ hwc hwp hwg hd,
      fun hrk _ _ _ hev hM₀ _ _ hβ0 hη0 hant =>
        interScale_antipodalCollar_amplification_m51 hrk hev hM₀ hβ0 hη0 hant,
      fun hN1 _ _ hΛ hd _ hβ =>
        canonical_uvScales_admissible_m51 hN1 hΛ hd hβ⟩,
    fun hN _ _ _ hΛ hd hγ _ _ βseq hβ M0 Ls _ _ rseq ηseq Och hzs hg hc hpt hps hcol =>
      varianceNormalized_interScaleCollar_osQuotient_m51 hN hΛ hd hγ βseq hβ M0 Ls rseq ηseq
        Och hzs hg hc hpt hps hcol,
    fun hN _ _ _ _ hΛ hd hγ hK _ _ βseq hβ M0 Ls _ _ rseq r'seq ηseq Och hzs hg hc hpt hps
      hcol hr'le hsub hdir =>
      interScaleCollar_and_dirichletSmoothness_continuum_closure_m51 hN hΛ hd hγ hK
        βseq hβ M0 Ls rseq r'seq ηseq Och hzs hg hc hpt hps hcol hr'le hsub hdir⟩

end TruthMines.YangMills4DMassGap
