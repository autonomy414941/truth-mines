module

public import TruthMines.YangMills4DMassGap.SpecialUnitaryRGFlowAndGlobalToronCoercivity

/-!
# Scale-Changing `2×` & `2^k` Lattice-Decimated 4D `SU(N)` RG Blocking, Lüscher Twisted Background-Field Covariant Exterior Derivative `d_W`, and Infinite-Time-Horizon Cylinder Coercivity

Advances the non-perturbative weak-coupling (`β → ∞`) and multi-scale renormalization-group core of
four-dimensional `SU(N)` (`N ≥ 2`) Wilson lattice gauge theory on periodic 4D tori in three tightly
coupled directions:

1. **True Scale-Changing `2×` Lattice-Decimated 4D `SU(N)` RG Coarse-Graining and All-Scale `2^k`
   Dyadic RG Tower (`embedEvenSite`, `rgDecimatedGaugeConfig`, `dyadicLattice`, `embedDyadicSite`,
   `rgDyadicGaugeConfig`, `rgDecimatedGaugeConfig_symmetry_toronFlow_and_observable_rescaling`,
   `rgDecimatedGaugeConfig_weakCoupling_plaquette_and_rescaled_wilsonLoop_matching`,
   `rgDyadicGaugeConfig_multiscale_tower_symmetry_and_action_scaling`)**:
   - Upgrades same-lattice link smoothing (`rgCoarseGaugeConfig`) to genuine scale-changing real-space
     renormalization-group decimation `rgDecimatedGaugeConfig : GaugeConfig N (fun α => 2 * M α) →
     GaugeConfig N M` (halving the lattice sites `(2 M_α) ↦ M_α` along all four Euclidean axes and
     doubling physical lattice spacing `a ↦ 2 a`), together with its `k`-step multi-scale dyadic RG
     tower `rgDyadicGaugeConfig k : GaugeConfig N (dyadicLattice k M) → GaugeConfig N M`
     (`dyadicLattice k M α = 2^k * M α`).
   - Proves Borel measurability, unconditional `2^k`-sublattice `SU(N)` gauge equivariance across all
     configurations (small-field and large-field alike), exact single-hyperplane `ℤ_N` center-twist
     pushforward yielding unbroken coarse Polyakov confinement symmetry
     `⟨axisPolyakovLoopC μ y (rgDyadicGaugeConfig k U)⟩_{β, 2^k M} = 0` for all `N ≥ 2` (including
     `SU(2)`) and all dyadic scales `k ∈ ℕ`, exact preservation of the fundamental-group commuting
     toron holonomy representation `toronFlatConfig W ↦ toronFlatConfig W` across scales, disjoint
     `2 × 2` coarse-to-fine Wilson action stability `(4 (5 + 30240 N))^k`, sub-Gaussian Peierls
     coarse-plaquette concentration & `O_N(1 / β)` expected defect, and perimeter-only
     `O_N((R + T) / √β)` matching between coarse `R × T` Wilson loops on `M` and fine `(2 R) × (2 T)`
     Wilson loops on `2 M`.

2. **Lüscher's Twisted Background-Field Covariant Exterior Derivative `d_W`, Zariski Tangent 1st
   Cohomology & Off-Diagonal Root-Mode Mass Lifting, and Arbitrary-Toron Plaquette Linearization
   (`twistedToronExteriorDeriv`,
   `twistedToronExteriorDeriv_cohomology_modeLifting_and_plaquette_linearization`)**:
   - Introduces the twisted background-field covariant exterior derivative `twistedToronExteriorDeriv W`
     (`d_W`) incorporating adjoint holonomy conjugation `Ad(W_μ)` across periodic wrapping seams.
   - Proves that on comb-tree-vanishing 1-forms, `ker(d_W)` is canonically isomorphic to the Zariski
     tangent space `{(τ_0, …, τ_3) | ∀ μ < ν, (Ad(W_μ) - I) τ_ν = (Ad(W_ν) - I) τ_μ}` of the commuting
     toron moduli space `(SU(N)⁴)_{comm}` at `W`, establishes explicit off-diagonal root-mode mass
     lifting `4 (‖(τ_s)_{0,1}‖² + ‖(τ_s)_{1,0}‖²) ≤ ‖(d_W (linearToron1Form τ))_{p_corner}‖_F²` at
     Cartan toron `W_0 = cartanDiagSUN hN (π / 2)` (`ker(d_W) ⊊ ker(d)`), proves a `W`-independent
     global `𝕋⁴` Poincaré inequality for `d_W`, and derives exact 4-link non-Abelian plaquette
     linearization around **arbitrary** commuting toron backgrounds `W ∈ (SU(N)⁴)_{comm}` (with
     quartic remainder constant `16` completely independent of `‖W_μ - I_N‖_F`).

3. **Infinite-Time-Horizon (`L_0`-Uniform) Full Periodic-Cylinder & Global `𝕋⁴` Twisted Toron
   Balaban Small-Field Quadratic Coercivity (`isCylinderBoxLink`, `isCylinderBoxPlaquette`,
   `periodicCylinder_timeUniform_and_global_twistedToron_balaban_coercivity`)**:
   - Closes the periodic Euclidean time circle `ZMod (L 0)` completely (including the wrapping
     temporal seam `x_0 = L_0 - 1` carrying thermal Polyakov holonomy `W_0 = combToronModes U 0`) on
     spatial cylinder `[0, L_0) × ∏_{s=1}^3 [0, R_s]`, proving unconditional non-Abelian quadratic
     Wilson action coercivity with constant `8 * (4 (R_1 + 1)(R_2 + 1)(R_3 + 1)(R_1 + R_2 + R_3))`
     **100% independent of the Euclidean time extent `L_0`**, alongside global `𝕋⁴` small-field
     quadratic coercivity improving the global Poincaré exponent from `S_max²` to `S_max¹`.
-/

@[expose] public section

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Matrix Filter Topology
open scoped BigOperators

/-! ## Section 1: True Scale-Changing `2×` Lattice-Decimated 4D `SU(N)` RG Blocking, Rescaled
Wilson & Polyakov Loops, and Multi-Scale `2^k` Dyadic RG Tower -/

/-- Even-sublattice embedding `y ↦ 2 y` from the coarse 4D periodic torus `Site4D M` into the
`2×`-refined fine periodic torus `Site4D (fun α => 2 * M α)`. -/
def embedEvenSite {M : Fin 4 → ℕ} (y : Site4D M) : Site4D (fun α => 2 * M α) :=
  fun α => ((2 * (y α).val : ℕ) : ZMod (2 * M α))

/-- True scale-changing `2×` lattice-decimated 4D special-unitary (`SU(N)`) renormalization-group
blocking map `GaugeConfig N (fun α => 2 * M α) → GaugeConfig N M`: smooths every fine link via the
7-path 4D stapled `SU(N)` polar-determinant RG map `rgCoarseGaugeConfig U` and contracts pairs of
consecutive fine links along each coarse edge `(y, μ) : Link4D M` into the 2-step `SU(N)` parallel
transport `(rgCoarseGaugeConfig U)(2y, μ) * (rgCoarseGaugeConfig U)(2y + e_μ, μ)`. -/
noncomputable def rgDecimatedGaugeConfig {N : ℕ} {M : Fin 4 → ℕ}
    (U : GaugeConfig N (fun α => 2 * M α)) : GaugeConfig N M :=
  let U' := rgCoarseGaugeConfig U
  fun e => U' (embedEvenSite e.1, e.2) * U' (shiftSite (embedEvenSite e.1) e.2, e.2)

/-- `k`-step dyadically refined 4D torus lattice dimensions `dyadicLattice k M α = 2^k * M α`. -/
def dyadicLattice (k : ℕ) (M : Fin 4 → ℕ) : Fin 4 → ℕ :=
  fun α => 2 ^ k * M α

/-- Fast `NeZero (2 * m)` synthesis bypassing expensive numeric semiring search on `Fin 4 → ℕ`. -/
instance (priority := 3000) instNeZeroTwoMul (m : ℕ) [NeZero m] : NeZero (2 * m) :=
  ⟨Nat.mul_ne_zero (by decide) (NeZero.ne m)⟩

/-- Fast `NeZero (m * 2)` synthesis bypassing expensive numeric semiring search on `Fin 4 → ℕ`. -/
instance (priority := 3000) instNeZeroMulTwo (m : ℕ) [NeZero m] : NeZero (m * 2) :=
  ⟨Nat.mul_ne_zero (NeZero.ne m) (by decide)⟩

/-- Fast `NeZero (dyadicLattice k M α)` synthesis across all dyadic scales `k : ℕ`. -/
instance (priority := 2000) instNeZeroDyadicLattice
    (k : ℕ) (M : Fin 4 → ℕ) [∀ α, NeZero (M α)] (α : Fin 4) :
    NeZero (dyadicLattice k M α) :=
  ⟨Nat.mul_ne_zero (by positivity) (NeZero.ne (M α))⟩

/-- `2^k`-sublattice embedding `y ↦ 2^k y` from coarse `Site4D M` into fine `Site4D (dyadicLattice k M)`. -/
def embedDyadicSite (k : ℕ) {M : Fin 4 → ℕ} (y : Site4D M) : Site4D (dyadicLattice k M) :=
  fun α => ((2 ^ k * (y α).val : ℕ) : ZMod (dyadicLattice k M α))

/-- All-scale `k`-step dyadic 4D `SU(N)` renormalization-group blocking tower
`GaugeConfig N (dyadicLattice k M) → GaugeConfig N M` iterating `rgDecimatedGaugeConfig` across `k`
successive lattice-halving scales `(2^k M_α) → (2^{k-1} M_α) → ⋯ → M_α`. -/
noncomputable def rgDyadicGaugeConfig {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ}, GaugeConfig N (dyadicLattice k M) → GaugeConfig N M
  | 0, M, U =>
      fun e => U (fun α => (((e.1 α).val : ℕ) : ZMod (dyadicLattice 0 M α)), e.2)
  | k + 1, M, U =>
      rgDyadicGaugeConfig k
        (rgDecimatedGaugeConfig (M := dyadicLattice k M)
          (fun e => U (fun α => (((e.1 α).val : ℕ) : ZMod (dyadicLattice (k + 1) M α)), e.2)))

private theorem dyadicLattice_eq_pow_mul (k : ℕ) (M : Fin 4 → ℕ) (α : Fin 4) :
    dyadicLattice k M α = 2 ^ k * M α :=
  rfl

private theorem dyadicLattice_succ_eq (k : ℕ) (M : Fin 4 → ℕ) :
    dyadicLattice (k + 1) M = fun α => 2 * dyadicLattice k M α := by
  funext α
  unfold dyadicLattice
  rw [pow_succ']
  ring

private def reindexSite_d1 {L₁ L₂ : Fin 4 → ℕ} (x : Site4D L₁) : Site4D L₂ :=
  fun α => (((x α).val : ℕ) : ZMod (L₂ α))

private def reindexConfig_d1 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ}
    (U : GaugeConfig N L₂) : GaugeConfig N L₁ :=
  fun e => U (reindexSite_d1 e.1, e.2)

private theorem reindexSite_d1_self {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (x : Site4D L) :
    reindexSite_d1 (L₁ := L) (L₂ := L) x = x := by
  ext α
  exact ZMod.natCast_zmod_val (x α)

private theorem reindexConfig_d1_self {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (U : GaugeConfig N L) :
    reindexConfig_d1 (L₁ := L) (L₂ := L) U = U := by
  funext e
  rcases e with ⟨x, μ⟩
  change U (reindexSite_d1 x, μ) = U (x, μ)
  rw [reindexSite_d1_self]

private theorem embedEvenSite_val {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (α : Fin 4) :
    (embedEvenSite y α).val = 2 * (y α).val := by
  unfold embedEvenSite
  have hlt : 2 * (y α).val < 2 * M α := Nat.mul_lt_mul_of_pos_left (y α).val_lt (by decide)
  exact ZMod.val_natCast_of_lt hlt

private theorem embedEvenSite_injective {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Function.Injective (embedEvenSite (M := M)) := by
  intro y₁ y₂ h
  ext α
  apply ZMod.val_injective
  have hv := congrArg (fun z : Site4D (fun β => 2 * M β) => (z α).val) h
  dsimp only at hv
  rw [embedEvenSite_val, embedEvenSite_val] at hv
  omega

private theorem shiftSite_embedEvenSite_val_self {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ : Fin 4) :
    ((shiftSite (embedEvenSite y) μ) μ).val = 2 * (y μ).val + 1 := by
  unfold shiftSite
  rw [Function.update_self]
  have hlt1 : 2 * (y μ).val + 1 < 2 * M μ := by
    have h := (y μ).val_lt
    omega
  have heq : embedEvenSite y μ + 1 = ((2 * (y μ).val + 1 : ℕ) : ZMod (2 * M μ)) := by
    unfold embedEvenSite
    push_cast
    rfl
  rw [heq, ZMod.val_natCast_of_lt hlt1]

private theorem shiftSite_shiftSite_embedEvenSite {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ : Fin 4) :
    shiftSite (shiftSite (embedEvenSite y) μ) μ = embedEvenSite (shiftSite y μ) := by
  ext α
  by_cases hα : α = μ
  · subst hα
    unfold shiftSite embedEvenSite
    simp only [Function.update_self]
    have hz : y α + 1 = (((y α).val + 1 : ℕ) : ZMod (M α)) := by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
    rw [hz, ZMod.val_natCast]
    have hdiv : 2 * ((y α).val + 1) =
        (2 * M α) * (((y α).val + 1) / M α) + 2 * (((y α).val + 1) % M α) := by
      calc 2 * ((y α).val + 1)
          = 2 * (M α * (((y α).val + 1) / M α) + ((y α).val + 1) % M α) := by
              rw [Nat.div_add_mod]
        _ = (2 * M α) * (((y α).val + 1) / M α) + 2 * (((y α).val + 1) % M α) := by ring
    have hcast : ((2 * ((y α).val + 1) : ℕ) : ZMod (2 * M α)) =
        ((2 * (((y α).val + 1) % M α) : ℕ) : ZMod (2 * M α)) := by
      have hzero : ((2 * M α : ℕ) : ZMod (2 * M α)) = 0 := ZMod.natCast_self (2 * M α)
      rw [hdiv, Nat.cast_add, Nat.cast_mul, hzero, zero_mul, zero_add]
    rw [← hcast]
    push_cast
    ring
  · unfold shiftSite embedEvenSite
    simp [Function.update_of_ne hα]

private theorem embedDyadicSite_val (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (α : Fin 4) :
    (embedDyadicSite k y α).val = 2 ^ k * (y α).val := by
  unfold embedDyadicSite dyadicLattice
  have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity)
  exact ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (y α).val_lt hpos)

private theorem shiftSiteN_embedEvenSite {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ : Fin 4) :
    ∀ m : ℕ, embedEvenSite (shiftSiteN y μ m) = shiftSiteN (embedEvenSite y) μ (2 * m)
  | 0 => rfl
  | m + 1 => by
      rw [shiftSiteN, ← shiftSite_shiftSite_embedEvenSite, shiftSiteN_embedEvenSite y μ m]
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2]
      rfl

private theorem shiftSiteN_eq_update_add {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) (m : ℕ) :
    shiftSiteN x μ m = Function.update x μ (x μ + (m : ZMod (L μ))) := by
  ext τ
  by_cases hτ : τ = μ
  · subst hτ
    rw [shiftSiteN_coord_self, Function.update_self]
  · rw [shiftSiteN_coord_ne _ hτ, Function.update_of_ne hτ]

private theorem lineHolonomy_eq_axisLineHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) (U : GaugeConfig N L) :
    ∀ m : ℕ, lineHolonomy x μ m U = axisLineHolonomy μ x U m
  | 0 => rfl
  | m + 1 => by
      change lineHolonomy x μ m U * U (shiftSiteN x μ m, μ) =
        axisLineHolonomy μ x U m * U (Function.update x μ (x μ + (m : ZMod (L μ))), μ)
      rw [lineHolonomy_eq_axisLineHolonomy x μ U m, shiftSiteN_eq_update_add]

private theorem lineHolonomy_rgDecimatedGaugeConfig {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y : Site4D M) (μ : Fin 4) (U : GaugeConfig N (fun α => 2 * M α)) :
    ∀ m : ℕ,
      lineHolonomy y μ m (rgDecimatedGaugeConfig U) =
        lineHolonomy (embedEvenSite y) μ (2 * m) (rgCoarseGaugeConfig U)
  | 0 => rfl
  | m + 1 => by
      rw [lineHolonomy, lineHolonomy_rgDecimatedGaugeConfig y μ U m]
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2, lineHolonomy, lineHolonomy]
      dsimp only [rgDecimatedGaugeConfig]
      rw [shiftSiteN_embedEvenSite]
      change _ =
        lineHolonomy (embedEvenSite y) μ (2 * m) (rgCoarseGaugeConfig U) *
          rgCoarseGaugeConfig U (shiftSiteN (embedEvenSite y) μ (2 * m), μ) *
          rgCoarseGaugeConfig U (shiftSite (shiftSiteN (embedEvenSite y) μ (2 * m)) μ, μ)
      group

private theorem axisLineHolonomy_rgDecimatedGaugeConfig {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (μ : Fin 4) (y : Site4D M) (U : GaugeConfig N (fun α => 2 * M α)) (m : ℕ) :
    axisLineHolonomy μ y (rgDecimatedGaugeConfig U) m =
      axisLineHolonomy μ (embedEvenSite y) (rgCoarseGaugeConfig U) (2 * m) := by
  rw [← lineHolonomy_eq_axisLineHolonomy, ← lineHolonomy_eq_axisLineHolonomy]
  exact lineHolonomy_rgDecimatedGaugeConfig y μ U m

private theorem rectLoopHolonomy_rgDecimatedGaugeConfig {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y₀ : Site4D M) (R T : ℕ) (U : GaugeConfig N (fun α => 2 * M α)) :
    rectLoopHolonomy y₀ R T (rgDecimatedGaugeConfig U) =
      rectLoopHolonomy (embedEvenSite y₀) (2 * R) (2 * T) (rgCoarseGaugeConfig U) := by
  unfold rectLoopHolonomy
  rw [lineHolonomy_rgDecimatedGaugeConfig, lineHolonomy_rgDecimatedGaugeConfig,
    lineHolonomy_rgDecimatedGaugeConfig, lineHolonomy_rgDecimatedGaugeConfig,
    shiftSiteN_embedEvenSite, shiftSiteN_embedEvenSite]

private theorem rectWilsonLoop_rgDecimatedGaugeConfig {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (y₀ : Site4D M) (R T : ℕ) (U : GaugeConfig N (fun α => 2 * M α)) :
    rectWilsonLoop y₀ R T (rgDecimatedGaugeConfig U) =
      rectWilsonLoop (embedEvenSite y₀) (2 * R) (2 * T) (rgCoarseGaugeConfig U) := by
  unfold rectWilsonLoop
  rw [rectLoopHolonomy_rgDecimatedGaugeConfig]

private theorem axisPolyakovLoopC_rgDecimatedGaugeConfig {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (μ : Fin 4) (y : Site4D M) (U : GaugeConfig N (fun α => 2 * M α)) :
    axisPolyakovLoopC μ y (rgDecimatedGaugeConfig U) =
      axisPolyakovLoopC μ (embedEvenSite y) (rgCoarseGaugeConfig U) := by
  unfold axisPolyakovLoopC
  rw [axisLineHolonomy_rgDecimatedGaugeConfig]

private theorem plaquetteHolonomy_rgDecimatedGaugeConfig {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) (p : Plaquette4D M) :
    plaquetteHolonomy (rgDecimatedGaugeConfig U) p =
      coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 (embedEvenSite p.1.1) (rgCoarseGaugeConfig U) := by
  rcases p with ⟨⟨y, μ, ν⟩, hμν⟩
  dsimp only
  unfold plaquetteHolonomy coarseBlockPlaquetteHolonomy
  have h1 : ∀ (z : Site4D M) (σ : Fin 4),
      rgDecimatedGaugeConfig U (z, σ) =
        axisLineHolonomy σ (embedEvenSite z) (rgCoarseGaugeConfig U) 2 := by
    intro z σ
    have ha := axisLineHolonomy_rgDecimatedGaugeConfig σ z U 1
    have hlen1 : axisLineHolonomy σ z (rgDecimatedGaugeConfig U) 1 =
        rgDecimatedGaugeConfig U (z, σ) := by
      change axisLineHolonomy σ z (rgDecimatedGaugeConfig U) 0 *
        rgDecimatedGaugeConfig U (Function.update z σ (z σ + ((0 : ℕ) : ZMod (M σ))), σ) = _
      have h0 : axisLineHolonomy σ z (rgDecimatedGaugeConfig U) 0 = 1 := rfl
      rw [h0, one_mul, Nat.cast_zero, add_zero, Function.update_eq_self]
    rw [← hlen1]
    exact ha
  have hsh : ∀ (z : Site4D M) (σ : Fin 4),
      embedEvenSite (shiftSite z σ) =
        Function.update (embedEvenSite z) σ
          (embedEvenSite z σ + ((2 : ℕ) : ZMod (2 * M σ))) := by
    intro z σ
    have hs1 : shiftSite z σ = shiftSiteN z σ 1 := rfl
    rw [hs1, shiftSiteN_embedEvenSite, Nat.mul_one, shiftSiteN_eq_update_add]
  rw [h1 y μ, h1 (shiftSite y μ) ν, h1 (shiftSite y ν) μ, h1 y ν, hsh y μ, hsh y ν]

private theorem measurable_rgDecimatedGaugeConfig {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Measurable (rgDecimatedGaugeConfig (N := N) (M := M)) := by
  have hm_coarse :
      Measurable (rgCoarseGaugeConfig (N := N) (L := fun α => 2 * M α)) :=
    ((rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability
      (N := N) (L := fun α => 2 * M α)).1 1).1
  refine Measurable.of_eval fun e => ?_
  have hm1 : Measurable (fun U : GaugeConfig N (fun α => 2 * M α) =>
      rgCoarseGaugeConfig U (embedEvenSite e.1, e.2)) :=
    (measurable_pi_apply (embedEvenSite e.1, e.2)).comp hm_coarse
  have hm2 : Measurable (fun U : GaugeConfig N (fun α => 2 * M α) =>
      rgCoarseGaugeConfig U (shiftSite (embedEvenSite e.1) e.2, e.2)) :=
    (measurable_pi_apply (shiftSite (embedEvenSite e.1) e.2, e.2)).comp hm_coarse
  exact hm1.mul hm2

private theorem rgDecimatedGaugeConfig_gaugeTransform {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (γ : Site4D (fun α => 2 * M α) → SUN N)
    (U : GaugeConfig N (fun α => 2 * M α)) :
    rgDecimatedGaugeConfig (gaugeTransform γ U) =
      gaugeTransform (fun y => γ (embedEvenSite y)) (rgDecimatedGaugeConfig U) := by
  have hcoarse :
      rgCoarseGaugeConfig (gaugeTransform γ U) =
        gaugeTransform γ (rgCoarseGaugeConfig U) :=
    (((rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability
      (N := N) (L := fun α => 2 * M α)).1 1).2 γ U).1
  funext e
  rcases e with ⟨y, μ⟩
  unfold rgDecimatedGaugeConfig
  dsimp only
  rw [hcoarse]
  unfold gaugeTransform
  dsimp only
  rw [shiftSite_shiftSite_embedEvenSite]
  group

private noncomputable def axisCenterMult_d1 (N : ℕ) [NeZero N] {L : Fin 4 → ℕ}
    (μ : Fin 4) (s₀ : ZMod (L μ)) (m : ZMod N) : GaugeConfig N L :=
  fun e => if e.2 = μ ∧ e.1 μ = s₀ then centerPhase N m else 1

private theorem plaquetteHolonomy_axisCenterMult_d1 {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (μ : Fin 4) (s₀ : ZMod (L μ)) (m : ZMod N) (U : GaugeConfig N L) (p : Plaquette4D L) :
    plaquetteHolonomy (axisCenterMult_d1 N μ s₀ m * U) p = plaquetteHolonomy U p := by
  rcases p with ⟨⟨y, α, γ⟩, hlt⟩
  dsimp only at hlt
  have hne_αγ : α ≠ γ := ne_of_lt hlt
  unfold plaquetteHolonomy axisCenterMult_d1
  dsimp only [Pi.mul_apply]
  by_cases hα : α = μ
  · subst hα
    have hγ : γ ≠ α := hne_αγ.symm
    have hshiftγ : shiftSite y γ α = y α := by
      unfold shiftSite; exact Function.update_of_ne hγ.symm _ y
    simp only [true_and, hγ, false_and, ↓reduceIte, one_mul, hshiftγ]
    by_cases hs : y α = s₀
    · simp only [hs, ↓reduceIte]
      let M0 : SUN N := U (y, α) * U (shiftSite y α, γ) * (U (shiftSite y γ, α))⁻¹
      have h1 : (centerPhase N m * U (y, α)) * U (shiftSite y α, γ) *
          (centerPhase N m * U (shiftSite y γ, α))⁻¹ =
          (centerPhase N m * M0) * (centerPhase N m)⁻¹ := by
        dsimp only [M0]; group
      rw [h1, centerPhase_comm_matrix m M0]
      dsimp only [M0]; group
    · simp [hs]
  · by_cases hγ : γ = μ
    · subst hγ
      have hshiftα : shiftSite y α γ = y γ := by
        unfold shiftSite; exact Function.update_of_ne hne_αγ.symm _ y
      simp only [hα, false_and, true_and, ↓reduceIte, one_mul, hshiftα]
      by_cases hs : y γ = s₀
      · simp only [hs, ↓reduceIte]
        have h1 : U (y, α) * (centerPhase N m * U (shiftSite y α, γ)) *
            (U (shiftSite y γ, α))⁻¹ * (centerPhase N m * U (y, γ))⁻¹ =
            U (y, α) * (centerPhase N m *
              (U (shiftSite y α, γ) * (U (shiftSite y γ, α))⁻¹ * (U (y, γ))⁻¹)) *
              (centerPhase N m)⁻¹ := by
          group
        rw [h1, centerPhase_comm_matrix m
          (U (shiftSite y α, γ) * (U (shiftSite y γ, α))⁻¹ * (U (y, γ))⁻¹)]
        group
      · simp [hs]
    · simp [hα, hγ]

private theorem stapled7LinkPaths_axisCenterMult_d1 {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (μ : Fin 4) (s₀ : ZMod (L μ)) (m : ZMod N) (e : Link4D L) (U : GaugeConfig N L)
    (a : Option ({ σ : Fin 4 // σ ≠ e.2 } × Bool)) :
    stapled7LinkPaths e (axisCenterMult_d1 N μ s₀ m * U) a =
      axisCenterMult_d1 N μ s₀ m e * stapled7LinkPaths e U a := by
  cases a with
  | none => rfl
  | some q =>
      rcases q with ⟨⟨σ, hσ_ne⟩, b⟩
      rcases e with ⟨x, ν⟩
      dsimp only at hσ_ne ⊢
      cases b
      · dsimp only [stapled7LinkPaths, Pi.mul_apply, axisCenterMult_d1]
        by_cases hν : ν = μ
        · subst hν
          have hσμ : σ ≠ ν := hσ_ne
          have hunsh_coord : unshiftSite x σ ν = x ν := by
            unfold unshiftSite; exact Function.update_of_ne hσμ.symm _ x
          simp only [hσμ, false_and, ↓reduceIte, true_and, hunsh_coord, one_mul]
          by_cases hx : x ν = s₀
          · simp only [hx, ↓reduceIte]
            have hcomm : (U (unshiftSite x σ, σ))⁻¹ * centerPhase N m =
                centerPhase N m * (U (unshiftSite x σ, σ))⁻¹ :=
              (centerPhase_comm_matrix m ((U (unshiftSite x σ, σ))⁻¹)).symm
            calc (U (unshiftSite x σ, σ))⁻¹ * (centerPhase N m * U (unshiftSite x σ, ν)) *
                  U (shiftSite (unshiftSite x σ) ν, σ)
                = ((U (unshiftSite x σ, σ))⁻¹ * centerPhase N m) *
                    U (unshiftSite x σ, ν) * U (shiftSite (unshiftSite x σ) ν, σ) := by group
              _ = centerPhase N m *
                    ((U (unshiftSite x σ, σ))⁻¹ * U (unshiftSite x σ, ν) *
                      U (shiftSite (unshiftSite x σ) ν, σ)) := by
                  rw [hcomm]; group
          · simp [hx]
        · simp only [hν, false_and, ↓reduceIte, one_mul]
          by_cases hσ : σ = μ
          · subst hσ
            have hsh_coord : shiftSite (unshiftSite x σ) ν σ = unshiftSite x σ σ := by
              unfold shiftSite; exact Function.update_of_ne (Ne.symm hν) _ _
            simp only [true_and, hsh_coord]
            by_cases hz : unshiftSite x σ σ = s₀
            · simp only [hz, ↓reduceIte]
              have h1 :
                  (centerPhase N m * U (unshiftSite x σ, σ))⁻¹ *
                    U (unshiftSite x σ, ν) *
                    (centerPhase N m * U (shiftSite (unshiftSite x σ) ν, σ)) =
                  (U (unshiftSite x σ, σ))⁻¹ *
                    ((centerPhase N m)⁻¹ * (U (unshiftSite x σ, ν) * centerPhase N m)) *
                    U (shiftSite (unshiftSite x σ) ν, σ) := by
                group
              rw [h1, (centerPhase_comm_matrix m (U (unshiftSite x σ, ν))).symm]
              group
            · simp [hz]
          · simp [hσ]
      · dsimp only [stapled7LinkPaths, Pi.mul_apply, axisCenterMult_d1]
        by_cases hν : ν = μ
        · subst hν
          have hσμ : σ ≠ ν := hσ_ne
          have hsh_coord : shiftSite x σ ν = x ν := by
            unfold shiftSite; exact Function.update_of_ne hσμ.symm _ x
          simp only [hσμ, false_and, ↓reduceIte, true_and, hsh_coord, one_mul]
          by_cases hx : x ν = s₀
          · simp only [hx, ↓reduceIte]
            calc U (x, σ) * (centerPhase N m * U (shiftSite x σ, ν)) * (U (shiftSite x ν, σ))⁻¹
                = (U (x, σ) * centerPhase N m) * U (shiftSite x σ, ν) *
                    (U (shiftSite x ν, σ))⁻¹ := by group
              _ = centerPhase N m *
                    (U (x, σ) * U (shiftSite x σ, ν) * (U (shiftSite x ν, σ))⁻¹) := by
                  rw [(centerPhase_comm_matrix m (U (x, σ))).symm]; group
          · simp [hx]
        · simp only [hν, false_and, ↓reduceIte, one_mul]
          by_cases hσ : σ = μ
          · subst hσ
            have hsh_coord : shiftSite x ν σ = x σ := by
              unfold shiftSite; exact Function.update_of_ne (Ne.symm hν) _ x
            simp only [true_and, hsh_coord]
            by_cases hx : x σ = s₀
            · simp only [hx, ↓reduceIte]
              let M3 := U (x, σ) * U (shiftSite x σ, ν) * (U (shiftSite x ν, σ))⁻¹
              have h1 :
                  (centerPhase N m * U (x, σ)) * U (shiftSite x σ, ν) *
                    (centerPhase N m * U (shiftSite x ν, σ))⁻¹ =
                  (centerPhase N m * M3) * (centerPhase N m)⁻¹ := by
                dsimp only [M3]; group
              rw [h1, centerPhase_comm_matrix m M3]
              dsimp only [M3]; group
            · simp [hx]
          · simp [hσ]

private theorem rgCoarseGaugeConfig_axisCenterMult_d1 {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    (μ : Fin 4) (s₀ : ZMod (L μ)) (m : ZMod N) (U : GaugeConfig N L) :
    rgCoarseGaugeConfig (axisCenterMult_d1 N μ s₀ m * U) =
      axisCenterMult_d1 N μ s₀ m * rgCoarseGaugeConfig U := by
  funext e
  unfold rgCoarseGaugeConfig
  dsimp only [Pi.mul_apply]
  have hpaths :
      stapled7LinkPaths e (axisCenterMult_d1 N μ s₀ m * U) =
        fun a => axisCenterMult_d1 N μ s₀ m e * stapled7LinkPaths e U a * (1 : SUN N) := by
    funext a
    rw [stapled7LinkPaths_axisCenterMult_d1, mul_one]
  have havg :
      rgBlockAveragedMatrix (stapled7LinkPaths e (axisCenterMult_d1 N μ s₀ m * U)) =
        (axisCenterMult_d1 N μ s₀ m e).1 *
          rgBlockAveragedMatrix (stapled7LinkPaths e U) * (1 : SUN N).1 := by
    rw [hpaths]
    exact (rgBlockAveragedMatrix_smallField_invertibility_and_staple_concentration.1
      (stapled7LinkPaths e U)).1 (axisCenterMult_d1 N μ s₀ m e) 1
  rw [havg]
  conv_lhs => rw [← mul_one (axisCenterMult_d1 N μ s₀ m e * U e)]
  have heq := unitary_det_lipschitz_and_rgSUNProj_dimensionFree_stability.2.2.2.2.1
    (axisCenterMult_d1 N μ s₀ m e) (1 : SUN N)
    (rgBlockAveragedMatrix (stapled7LinkPaths e U)) (U e)
  rw [heq, mul_one]

private theorem rgDecimatedGaugeConfig_axisCenterMult {N : ℕ} [NeZero N]
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (μ : Fin 4) (s₀ : ZMod (M μ)) (m : ZMod N)
    (U : GaugeConfig N (fun α => 2 * M α)) :
    rgDecimatedGaugeConfig
      (axisCenterMult_d1 N μ (((2 * s₀.val : ℕ) : ZMod (2 * M μ))) m * U) =
      axisCenterMult_d1 N μ s₀ m * rgDecimatedGaugeConfig U := by
  funext e
  rcases e with ⟨y, ν⟩
  unfold rgDecimatedGaugeConfig
  dsimp only [Pi.mul_apply]
  rw [rgCoarseGaugeConfig_axisCenterMult_d1]
  dsimp only [Pi.mul_apply, axisCenterMult_d1]
  have hs0_val : (((2 * s₀.val : ℕ) : ZMod (2 * M μ))).val = 2 * s₀.val :=
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left s₀.val_lt (by decide))
  by_cases hν : ν = μ
  · subst hν
    have hodd_ne :
        (shiftSite (embedEvenSite y) ν) ν ≠ (((2 * s₀.val : ℕ) : ZMod (2 * M ν))) := by
      intro heq
      have hv := congrArg ZMod.val heq
      rw [shiftSite_embedEvenSite_val_self, hs0_val] at hv
      omega
    have heven_iff :
        embedEvenSite y ν = (((2 * s₀.val : ℕ) : ZMod (2 * M ν))) ↔ y ν = s₀ := by
      constructor
      · intro heq
        apply ZMod.val_injective
        have hv := congrArg ZMod.val heq
        rw [embedEvenSite_val, hs0_val] at hv
        omega
      · intro hy
        unfold embedEvenSite
        rw [hy]
    simp only [true_and, hodd_ne, ↓reduceIte, one_mul, heven_iff]
    by_cases hy : y ν = s₀ <;> simp [hy, mul_assoc]
  · simp [hν]

private theorem dyadicLattice_zero_eq (M : Fin 4 → ℕ) :
    dyadicLattice 0 M = M := by
  funext α
  unfold dyadicLattice
  simp

private theorem reindexConfig_axisCenterMult_d1 {N : ℕ} [NeZero N]
    {L₁ L₂ : Fin 4 → ℕ} [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : L₁ = L₂) (μ : Fin 4) (s₁ : ZMod (L₁ μ)) (s₂ : ZMod (L₂ μ))
    (hval : s₁.val = s₂.val) (m : ZMod N) (U : GaugeConfig N L₂) :
    reindexConfig_d1 (L₁ := L₁) (axisCenterMult_d1 N μ s₂ m * U) =
      axisCenterMult_d1 N μ s₁ m * reindexConfig_d1 (L₁ := L₁) U := by
  subst hL
  have hs : s₁ = s₂ := ZMod.val_injective (L₁ μ) hval
  subst hs
  rw [reindexConfig_d1_self, reindexConfig_d1_self]

private theorem rgDyadicGaugeConfig_axisCenterMult {N : ℕ} [NeZero N] :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
      (μ : Fin 4) (y₀ : Site4D M) (m : ZMod N)
      (U : GaugeConfig N (dyadicLattice k M)),
      rgDyadicGaugeConfig k
        (axisCenterMult_d1 N μ (embedDyadicSite k y₀ μ) m * U) =
        axisCenterMult_d1 N μ (y₀ μ) m * rgDyadicGaugeConfig k U
  | 0, M, _, μ, y₀, m, U => by
      change reindexConfig_d1 (L₁ := M)
        (axisCenterMult_d1 N μ (embedDyadicSite 0 y₀ μ) m * U) =
        axisCenterMult_d1 N μ (y₀ μ) m * reindexConfig_d1 (L₁ := M) U
      have hval : (y₀ μ).val = (embedDyadicSite 0 y₀ μ).val := by
        rw [embedDyadicSite_val 0 y₀ μ, pow_zero, one_mul]
      exact reindexConfig_axisCenterMult_d1 (dyadicLattice_zero_eq M).symm μ
        (y₀ μ) (embedDyadicSite 0 y₀ μ) hval m U
  | k + 1, M, _, μ, y₀, m, U => by
      change rgDyadicGaugeConfig k
        (rgDecimatedGaugeConfig (M := dyadicLattice k M)
          (reindexConfig_d1 (L₁ := fun α => 2 * dyadicLattice k M α)
            (axisCenterMult_d1 N μ (embedDyadicSite (k + 1) y₀ μ) m * U))) =
        axisCenterMult_d1 N μ (y₀ μ) m *
          rgDyadicGaugeConfig k
            (rgDecimatedGaugeConfig (M := dyadicLattice k M)
              (reindexConfig_d1 (L₁ := fun α => 2 * dyadicLattice k M α) U))
      let s₁ : ZMod (2 * dyadicLattice k M μ) :=
        ((2 * (embedDyadicSite k y₀ μ).val : ℕ) : ZMod (2 * dyadicLattice k M μ))
      have hval : s₁.val = (embedDyadicSite (k + 1) y₀ μ).val := by
        dsimp only [s₁]
        rw [ZMod.val_natCast_of_lt
          (Nat.mul_lt_mul_of_pos_left (embedDyadicSite k y₀ μ).val_lt (by decide)),
          embedDyadicSite_val, embedDyadicSite_val, pow_succ']
        ring
      rw [reindexConfig_axisCenterMult_d1 (dyadicLattice_succ_eq k M).symm μ s₁
        (embedDyadicSite (k + 1) y₀ μ) hval m U,
        rgDecimatedGaugeConfig_axisCenterMult,
        rgDyadicGaugeConfig_axisCenterMult k μ y₀ m]

private theorem axisLineHolonomy_axisCenterMult_d1 {N : ℕ} [NeZero N] {L : Fin 4 → ℕ}
    [∀ α, NeZero (L α)] (μ : Fin 4) (x : Site4D L) (m : ZMod N) (U : GaugeConfig N L) :
    ∀ len : ℕ, 1 ≤ len → len ≤ L μ →
      axisLineHolonomy μ x (axisCenterMult_d1 N μ (x μ) m * U) len =
        centerPhase N m * axisLineHolonomy μ x U len := by
  intro len h1 hL
  induction len with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        simp [axisLineHolonomy, axisCenterMult_d1]
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
        have hn_lt : n < L μ := by omega
        have hne0 : (n : ZMod (L μ)) ≠ 0 := by
          intro hcast
          have hval := congrArg ZMod.val hcast
          rw [ZMod.val_natCast_of_lt hn_lt, ZMod.val_zero] at hval
          exact hn0 hval
        have hne_x : x μ + (n : ZMod (L μ)) ≠ x μ := by
          intro hadd
          exact hne0 (add_left_cancel (hadd.trans (add_zero (x μ)).symm))
        have hupd : Function.update x μ (x μ + (n : ZMod (L μ))) μ =
            x μ + (n : ZMod (L μ)) := Function.update_self μ _ x
        rw [axisLineHolonomy, axisLineHolonomy, ih hn1 (by omega)]
        simp only [Pi.mul_apply, axisCenterMult_d1, true_and, hupd, hne_x, ↓reduceIte,
          one_mul, mul_assoc]

private theorem wilsonExpectationC_rgDyadic_axisPolyakovLoopC_eq_zero {N : ℕ} (hN : 2 ≤ N)
    (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (β : ℝ) (μ : Fin 4) (y : Site4D M) :
    wilsonExpectationC N (dyadicLattice k M) β
      (fun U => axisPolyakovLoopC μ y (rgDyadicGaugeConfig k U)) = 0 := by
  have : NeZero N := ⟨by omega⟩
  have hMμ : 1 ≤ M μ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (M μ))
  have htwist_P : ∀ (m : ZMod N) (U : GaugeConfig N (dyadicLattice k M)),
      axisPolyakovLoopC μ y
        (rgDyadicGaugeConfig k
          (axisCenterMult_d1 N μ (embedDyadicSite k y μ) m * U)) =
        centerScalar N m * axisPolyakovLoopC μ y (rgDyadicGaugeConfig k U) := by
    intro m U
    rw [rgDyadicGaugeConfig_axisCenterMult]
    unfold axisPolyakovLoopC
    rw [axisLineHolonomy_axisCenterMult_d1 μ y m (rgDyadicGaugeConfig k U) (M μ) hMμ (le_refl _)]
    change (((centerScalar N m • (1 : Matrix (Fin N) (Fin N) ℂ)) *
      (axisLineHolonomy μ y (rgDyadicGaugeConfig k U) (M μ)).1).trace) / (N : ℂ) = _
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
  have htwist_act : ∀ (m : ZMod N) (U : GaugeConfig N (dyadicLattice k M)),
      wilsonAction β (axisCenterMult_d1 N μ (embedDyadicSite k y μ) m * U) =
        wilsonAction β U := by
    intro m U
    unfold wilsonAction
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [plaquetteHolonomy_axisCenterMult_d1]
  have hrot : ∀ m : ZMod N,
      wilsonExpectationC N (dyadicLattice k M) β
          (fun U => axisPolyakovLoopC μ y (rgDyadicGaugeConfig k U)) =
        centerScalar N m *
          wilsonExpectationC N (dyadicLattice k M) β
            (fun U => axisPolyakovLoopC μ y (rgDyadicGaugeConfig k U)) := by
    intro m
    unfold wilsonExpectationC
    have hint : ∫ U : GaugeConfig N (dyadicLattice k M),
        (boltzmannWeight β U : ℂ) *
          axisPolyakovLoopC μ y (rgDyadicGaugeConfig k U) ∂(configHaar N (dyadicLattice k M)) =
        centerScalar N m * ∫ U : GaugeConfig N (dyadicLattice k M),
          (boltzmannWeight β U : ℂ) *
            axisPolyakovLoopC μ y (rgDyadicGaugeConfig k U) ∂(configHaar N (dyadicLattice k M)) := by
      let Zm : GaugeConfig N (dyadicLattice k M) :=
        axisCenterMult_d1 N μ (embedDyadicSite k y μ) m
      have hleft := integral_mul_left_eq_self (μ := configHaar N (dyadicLattice k M))
        (fun U : GaugeConfig N (dyadicLattice k M) =>
          (boltzmannWeight β U : ℂ) * axisPolyakovLoopC μ y (rgDyadicGaugeConfig k U)) Zm
      conv_lhs => rw [← hleft]
      have hfun : (fun U : GaugeConfig N (dyadicLattice k M) =>
          (boltzmannWeight β (Zm * U) : ℂ) *
            axisPolyakovLoopC μ y (rgDyadicGaugeConfig k (Zm * U))) =
          fun U => centerScalar N m *
            ((boltzmannWeight β U : ℂ) * axisPolyakovLoopC μ y (rgDyadicGaugeConfig k U)) := by
        funext U
        rw [boltzmannWeight, htwist_act m U, htwist_P m U, ← boltzmannWeight]
        ring
      rw [hfun, integral_const_mul]
    conv_lhs => rw [hint]
    rw [mul_div_assoc]
  have hsum :
      (∑ _m : ZMod N,
        wilsonExpectationC N (dyadicLattice k M) β
          (fun U => axisPolyakovLoopC μ y (rgDyadicGaugeConfig k U))) =
      (∑ m : ZMod N, centerScalar N m) *
        wilsonExpectationC N (dyadicLattice k M) β
          (fun U => axisPolyakovLoopC μ y (rgDyadicGaugeConfig k U)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ => hrot m
  rw [sum_centerScalar_eq_zero hN, zero_mul, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at hsum
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (mul_eq_zero.mp hsum).resolve_left hN_ne

private theorem rgDecimatedGaugeConfig_toronFlatConfig {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (W : Fin 4 → SUN N)
    (hcomm : ∀ {μ ν : Fin 4}, μ < ν → W μ * W ν = W ν * W μ) :
    rgDecimatedGaugeConfig (toronFlatConfig (L := fun α => 2 * M α) W) =
      toronFlatConfig (L := M) W := by
  have hL2 : ∀ α : Fin 4, 2 ≤ 2 * M α := fun α => by
    have h1 : 1 ≤ M α := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (M α))
    omega
  have hflat : ∀ p : Plaquette4D (fun α => 2 * M α),
      plaquetteHolonomy (toronFlatConfig (L := fun α => 2 * M α) W) p = 1 := by
    intro p
    rw [(toronFlatConfig_combGauge_and_flatness_iff hL2 W).2.2.1 p]
    split_ifs with hc
    · rw [hcomm p.2]; group
    · rfl
  have hcoarse :
      rgCoarseGaugeConfig (toronFlatConfig (L := fun α => 2 * M α) W) =
        toronFlatConfig (L := fun α => 2 * M α) W :=
    ((rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability
      (N := N) (L := fun α => 2 * M α)).2.2.1
      (toronFlatConfig (L := fun α => 2 * M α) W)).1 hflat 1
  funext e
  rcases e with ⟨y, μ⟩
  unfold rgDecimatedGaugeConfig
  dsimp only
  rw [hcoarse]
  unfold toronFlatConfig
  dsimp only
  have h1_lt : (embedEvenSite y μ).val + 1 < 2 * M μ := by
    rw [embedEvenSite_val]
    have h := (y μ).val_lt
    omega
  have h1_ne : (embedEvenSite y μ).val + 1 ≠ 2 * M μ := ne_of_lt h1_lt
  have h2_iff : ((shiftSite (embedEvenSite y) μ) μ).val + 1 = 2 * M μ ↔ (y μ).val + 1 = M μ := by
    rw [shiftSite_embedEvenSite_val_self]
    omega
  simp only [h1_ne, ↓reduceIte, one_mul, h2_iff]

private theorem disjoint_blockSquarePlaquettes_embedEvenSite
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    ∀ {p₁ p₂ : Plaquette4D M}, p₁ ≠ p₂ →
      Disjoint
        (blockSquarePlaquettes p₁.1.2.1 p₁.1.2.2 p₁.2 2 (embedEvenSite p₁.1.1))
        (blockSquarePlaquettes p₂.1.2.1 p₂.1.2.2 p₂.2 2 (embedEvenSite p₂.1.1)) := by
  intro p₁ p₂ hne
  rw [Finset.disjoint_left]
  intro q hq₁ hq₂
  apply hne
  rcases p₁ with ⟨⟨y₁, μ₁, ν₁⟩, h₁⟩
  rcases p₂ with ⟨⟨y₂, μ₂, ν₂⟩, h₂⟩
  unfold blockSquarePlaquettes at hq₁ hq₂
  dsimp only at hq₁ hq₂
  rcases Finset.mem_image.mp hq₁ with ⟨⟨s₁, t₁⟩, hst₁, hq_eq₁⟩
  rcases Finset.mem_image.mp hq₂ with ⟨⟨s₂, t₂⟩, hst₂, hq_eq₂⟩
  rcases Finset.mem_product.mp hst₁ with ⟨hs₁, ht₁⟩
  rcases Finset.mem_product.mp hst₂ with ⟨hs₂, ht₂⟩
  have hs₁_lt : s₁ < 2 := Finset.mem_range.mp hs₁
  have ht₁_lt : t₁ < 2 := Finset.mem_range.mp ht₁
  have hs₂_lt : s₂ < 2 := Finset.mem_range.mp hs₂
  have ht₂_lt : t₂ < 2 := Finset.mem_range.mp ht₂
  have hcomb := hq_eq₁.trans hq_eq₂.symm
  have hdir₁ : μ₁ = μ₂ := congrArg (fun p : Plaquette4D (fun α => 2 * M α) => p.1.2.1) hcomb
  have hdir₂ : ν₁ = ν₂ := congrArg (fun p : Plaquette4D (fun α => 2 * M α) => p.1.2.2) hcomb
  subst hdir₁; subst hdir₂
  have hsite := congrArg (fun p : Plaquette4D (fun α => 2 * M α) => p.1.1) hcomb
  dsimp only at hsite
  have hne_μν : μ₁ ≠ ν₁ := ne_of_lt h₁
  have hy_eq : y₁ = y₂ := by
    ext α
    apply ZMod.val_injective
    have hcoord := congrArg (fun z : Site4D (fun β => 2 * M β) => (z α).val) hsite
    dsimp only at hcoord
    by_cases hαμ : α = μ₁
    · subst hαμ
      rw [Function.update_of_ne hne_μν, Function.update_of_ne hne_μν,
        Function.update_self, Function.update_self] at hcoord
      have hv1 : (embedEvenSite y₁ α + (s₁ : ZMod (2 * M α))).val = 2 * (y₁ α).val + s₁ := by
        have hc : embedEvenSite y₁ α + (s₁ : ZMod (2 * M α)) =
            ((2 * (y₁ α).val + s₁ : ℕ) : ZMod (2 * M α)) := by
          unfold embedEvenSite; push_cast; rfl
        have hlt : 2 * (y₁ α).val + s₁ < 2 * M α := by have := (y₁ α).val_lt; omega
        rw [hc]
        exact ZMod.val_natCast_of_lt hlt
      have hv2 : (embedEvenSite y₂ α + (s₂ : ZMod (2 * M α))).val = 2 * (y₂ α).val + s₂ := by
        have hc : embedEvenSite y₂ α + (s₂ : ZMod (2 * M α)) =
            ((2 * (y₂ α).val + s₂ : ℕ) : ZMod (2 * M α)) := by
          unfold embedEvenSite; push_cast; rfl
        have hlt : 2 * (y₂ α).val + s₂ < 2 * M α := by have := (y₂ α).val_lt; omega
        rw [hc]
        exact ZMod.val_natCast_of_lt hlt
      rw [hv1, hv2] at hcoord
      omega
    · by_cases hαν : α = ν₁
      · subst hαν
        rw [Function.update_self, Function.update_self] at hcoord
        have hv1 : (embedEvenSite y₁ α + (t₁ : ZMod (2 * M α))).val = 2 * (y₁ α).val + t₁ := by
          have hc : embedEvenSite y₁ α + (t₁ : ZMod (2 * M α)) =
              ((2 * (y₁ α).val + t₁ : ℕ) : ZMod (2 * M α)) := by
            unfold embedEvenSite; push_cast; rfl
          have hlt : 2 * (y₁ α).val + t₁ < 2 * M α := by have := (y₁ α).val_lt; omega
          rw [hc]
          exact ZMod.val_natCast_of_lt hlt
        have hv2 : (embedEvenSite y₂ α + (t₂ : ZMod (2 * M α))).val = 2 * (y₂ α).val + t₂ := by
          have hc : embedEvenSite y₂ α + (t₂ : ZMod (2 * M α)) =
              ((2 * (y₂ α).val + t₂ : ℕ) : ZMod (2 * M α)) := by
            unfold embedEvenSite; push_cast; rfl
          have hlt : 2 * (y₂ α).val + t₂ < 2 * M α := by have := (y₂ α).val_lt; omega
          rw [hc]
          exact ZMod.val_natCast_of_lt hlt
        rw [hv1, hv2] at hcoord
        omega
      · rw [Function.update_of_ne hαν, Function.update_of_ne hαν,
          Function.update_of_ne hαμ, Function.update_of_ne hαμ,
          embedEvenSite_val, embedEvenSite_val] at hcoord
        omega
  subst hy_eq
  rfl

private theorem wilsonAction_eq_beta_div_two_N_sum_frobNormSq_d1 {N : ℕ} (hN1 : 1 ≤ N)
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
  rw [hsum]
  ring

private theorem sum_plaquette_frobNormSq_rgDecimated_le {N : ℕ}
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (U : GaugeConfig N (fun α => 2 * M α)) :
    (∑ p : Plaquette4D M,
      frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1)) ≤
      4 * ∑ q : Plaquette4D (fun α => 2 * M α),
        frobNormSq ((plaquetteHolonomy (rgCoarseGaugeConfig U) q).1 - 1) := by
  let U' := rgCoarseGaugeConfig U
  let B : Plaquette4D M → Finset (Plaquette4D (fun α => 2 * M α)) :=
    fun p => blockSquarePlaquettes p.1.2.1 p.1.2.2 p.2 2 (embedEvenSite p.1.1)
  have hL2 : ∀ α : Fin 4, 2 ≤ 2 * M α := fun α => by
    have h1 : 1 ≤ M α := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (M α))
    omega
  have hpt : ∀ p : Plaquette4D M,
      frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1) ≤
        4 * ∑ q ∈ B p, frobNormSq ((plaquetteHolonomy U' q).1 - 1) := by
    intro p
    rw [plaquetteHolonomy_rgDecimatedGaugeConfig]
    have hst := ((coarseBlockPlaquette_stokes_and_peierls_concentration
      (N := N) (L := fun α => 2 * M α) p.2 2 (embedEvenSite p.1.1)).2.2.1
      (hL2 p.1.2.1) (hL2 p.1.2.2)).2 U'
    norm_num at hst
    exact hst
  calc (∑ p : Plaquette4D M,
          frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1))
      ≤ ∑ p : Plaquette4D M,
          (4 * ∑ q ∈ B p, frobNormSq ((plaquetteHolonomy U' q).1 - 1)) :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = 4 * ∑ p : Plaquette4D M,
          ∑ q ∈ B p, frobNormSq ((plaquetteHolonomy U' q).1 - 1) := by
        rw [← Finset.mul_sum]
    _ = 4 * ∑ q ∈ Finset.univ.biUnion B,
          frobNormSq ((plaquetteHolonomy U' q).1 - 1) := by
        congr 1
        refine (Finset.sum_biUnion ?_).symm
        intro p₁ _ p₂ _ hne
        exact disjoint_blockSquarePlaquettes_embedEvenSite hne
    _ ≤ 4 * ∑ q : Plaquette4D (fun α => 2 * M α),
          frobNormSq ((plaquetteHolonomy U' q).1 - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => frobNormSq_nonneg _

private theorem wilsonAction_rgDecimatedGaugeConfig_le {N : ℕ} (hN1 : 1 ≤ N)
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {β : ℝ} (hβ : 0 ≤ β) (U : GaugeConfig N (fun α => 2 * M α)) :
    wilsonAction β (rgDecimatedGaugeConfig U) ≤
      4 * wilsonAction β (rgCoarseGaugeConfig U) ∧
    wilsonAction β (rgDecimatedGaugeConfig U) ≤
      4 * (5 + 30240 * (N : ℝ)) * wilsonAction β U := by
  have h1 :
      wilsonAction β (rgDecimatedGaugeConfig U) ≤
        4 * wilsonAction β (rgCoarseGaugeConfig U) := by
    rw [wilsonAction_eq_beta_div_two_N_sum_frobNormSq_d1 hN1 β (rgDecimatedGaugeConfig U),
      wilsonAction_eq_beta_div_two_N_sum_frobNormSq_d1 hN1 β (rgCoarseGaugeConfig U)]
    have hc : 0 ≤ β / (2 * (N : ℝ)) := div_nonneg hβ (by positivity)
    have hle := mul_le_mul_of_nonneg_left (sum_plaquette_frobNormSq_rgDecimated_le U) hc
    linarith only [hle]
  have hL2 : ∀ α : Fin 4, 2 ≤ 2 * M α := fun α => by
    have hM1 : 1 ≤ M α := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (M α))
    omega
  have h2 := (((rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability
    (N := N) (L := fun α => 2 * M α)).2.2.2 hN1 hL2).2 hβ 1 U)
  have h2' : wilsonAction β (rgCoarseGaugeConfig U) ≤
      (5 + 30240 * (N : ℝ)) * wilsonAction β U := by
    simpa [rgIteratedGaugeConfig] using h2
  refine ⟨h1, ?_⟩
  calc wilsonAction β (rgDecimatedGaugeConfig U)
      ≤ 4 * wilsonAction β (rgCoarseGaugeConfig U) := h1
    _ ≤ 4 * ((5 + 30240 * (N : ℝ)) * wilsonAction β U) :=
        mul_le_mul_of_nonneg_left h2' (by positivity)
    _ = 4 * (5 + 30240 * (N : ℝ)) * wilsonAction β U := by ring

/-- **True Scale-Changing `2×` Lattice-Decimated 4D `SU(N)` RG Blocking, Coarse-Sublattice Gauge &
`ℤ_N` Center Symmetry, Toron Moduli Flow, and `2×` Observable Rescaling**:
1. **Measurability & Fine-to-Coarse Local `SU(N)` Gauge Equivariance**:
   `rgDecimatedGaugeConfig : GaugeConfig N (fun α => 2 * M α) → GaugeConfig N M` is Borel-measurable,
   intertwines arbitrary fine-lattice gauge transformations `γ : Site4D (fun α => 2 * M α) → SUN N`
   with their even-sublattice restriction `fun y => γ (embedEvenSite y)` (`embedEvenSite` injective),
   and leaves coarse `wilsonAction β`, `rectWilsonLoop`, and `axisPolyakovLoopC` invariant under the
   entire fine gauge group.
2. **Unbroken `ℤ_N` Center Confinement Symmetry (`2 ≤ N`)**:
   `⟨axisPolyakovLoopC μ y (rgDecimatedGaugeConfig U)⟩_{β, 2M} = 0` for every coarse axis `μ` and site `y`.
3. **Exact Fundamental-Group Holonomy Preservation on Commuting Torons**:
   Whenever `∀ μ < ν, W μ * W ν = W ν * W μ`,
   `rgDecimatedGaugeConfig (toronFlatConfig (L := fun α => 2 * M α) W) = toronFlatConfig (L := M) W`.
4. **Exact `2×` Observable Rescaling & Disjoint `2 × 2` Action Stability**:
   - `plaquetteHolonomy (rgDecimatedGaugeConfig U) p =
       coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 (embedEvenSite p.1.1) (rgCoarseGaugeConfig U)`;
   - `rectWilsonLoop y₀ R T (rgDecimatedGaugeConfig U) =
       rectWilsonLoop (embedEvenSite y₀) (2 * R) (2 * T) (rgCoarseGaugeConfig U)`;
   - `axisPolyakovLoopC μ y (rgDecimatedGaugeConfig U) =
       axisPolyakovLoopC μ (embedEvenSite y) (rgCoarseGaugeConfig U)`;
   - `wilsonAction β (rgDecimatedGaugeConfig U) ≤ 4 * wilsonAction β (rgCoarseGaugeConfig U) ≤
       4 * (5 + 30240 N) * wilsonAction β U` (`1 ≤ N`, `0 ≤ β`). -/
theorem rgDecimatedGaugeConfig_symmetry_toronFlow_and_observable_rescaling
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    (Function.Injective (embedEvenSite (M := M)) ∧
      Measurable (rgDecimatedGaugeConfig (N := N) (M := M)) ∧
      ∀ (γ : Site4D (fun α => 2 * M α) → SUN N)
        (U : GaugeConfig N (fun α => 2 * M α)),
        rgDecimatedGaugeConfig (gaugeTransform γ U) =
          gaugeTransform (fun y => γ (embedEvenSite y)) (rgDecimatedGaugeConfig U) ∧
        (∀ β : ℝ,
          wilsonAction β (rgDecimatedGaugeConfig (gaugeTransform γ U)) =
            wilsonAction β (rgDecimatedGaugeConfig U)) ∧
        (∀ (y₀ : Site4D M) (R T : ℕ),
          rectWilsonLoop y₀ R T (rgDecimatedGaugeConfig (gaugeTransform γ U)) =
            rectWilsonLoop y₀ R T (rgDecimatedGaugeConfig U)) ∧
        (∀ (μ : Fin 4) (y : Site4D M),
          axisPolyakovLoopC μ y (rgDecimatedGaugeConfig (gaugeTransform γ U)) =
            axisPolyakovLoopC μ y (rgDecimatedGaugeConfig U))) ∧
    (2 ≤ N → ∀ (β : ℝ) (μ : Fin 4) (y : Site4D M),
      wilsonExpectationC N (fun α => 2 * M α) β
        (fun U => axisPolyakovLoopC μ y (rgDecimatedGaugeConfig U)) = 0) ∧
    (∀ W : Fin 4 → SUN N,
      (∀ {μ ν : Fin 4}, μ < ν → W μ * W ν = W ν * W μ) →
        rgDecimatedGaugeConfig (toronFlatConfig (L := fun α => 2 * M α) W) =
          toronFlatConfig (L := M) W) ∧
    (∀ U : GaugeConfig N (fun α => 2 * M α),
      (∀ p : Plaquette4D M,
        plaquetteHolonomy (rgDecimatedGaugeConfig U) p =
          coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 (embedEvenSite p.1.1)
            (rgCoarseGaugeConfig U)) ∧
      (∀ (y₀ : Site4D M) (R T : ℕ),
        rectWilsonLoop y₀ R T (rgDecimatedGaugeConfig U) =
          rectWilsonLoop (embedEvenSite y₀) (2 * R) (2 * T) (rgCoarseGaugeConfig U)) ∧
      (∀ (μ : Fin 4) (y : Site4D M),
        axisPolyakovLoopC μ y (rgDecimatedGaugeConfig U) =
          axisPolyakovLoopC μ (embedEvenSite y) (rgCoarseGaugeConfig U))) ∧
    (1 ≤ N → ∀ {β : ℝ}, 0 ≤ β → ∀ U : GaugeConfig N (fun α => 2 * M α),
      wilsonAction β (rgDecimatedGaugeConfig U) ≤
        4 * wilsonAction β (rgCoarseGaugeConfig U) ∧
      wilsonAction β (rgDecimatedGaugeConfig U) ≤
        4 * (5 + 30240 * (N : ℝ)) * wilsonAction β U) := by
  refine ⟨⟨embedEvenSite_injective, measurable_rgDecimatedGaugeConfig, fun γ U => ?_⟩,
    fun hN2 β μ y => ?_,
    fun W hcomm => rgDecimatedGaugeConfig_toronFlatConfig W hcomm,
    fun U => ⟨fun p => plaquetteHolonomy_rgDecimatedGaugeConfig U p,
      fun y₀ R T => rectWilsonLoop_rgDecimatedGaugeConfig y₀ R T U,
      fun μ y => axisPolyakovLoopC_rgDecimatedGaugeConfig μ y U⟩,
    fun hN1 _ hβ U => wilsonAction_rgDecimatedGaugeConfig_le hN1 hβ U⟩
  · have hcov := rgDecimatedGaugeConfig_gaugeTransform γ U
    have hg0 := (rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability
      (N := N) (L := M)).1 0
    refine ⟨hcov, fun β => ?_, fun y₀ R T => ?_, fun μ y => ?_⟩
    · rw [hcov]
      exact ((hg0.2 (fun z => γ (embedEvenSite z)) (rgDecimatedGaugeConfig U)).2.1 β)
    · rw [hcov, rectWilsonLoop_gaugeTransform]
    · rw [hcov]
      exact ((hg0.2 (fun z => γ (embedEvenSite z)) (rgDecimatedGaugeConfig U)).2.2.2 μ y)
  · simp_rw [axisPolyakovLoopC_rgDecimatedGaugeConfig]
    exact (rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability
      (N := N) (L := fun α => 2 * M α)).2.1 hN2 β 1 μ (embedEvenSite y)

private def block2PerimeterLinks {L : Fin 4 → ℕ}
    (x : Site4D L) (μ ν : Fin 4) : Fin 8 → Link4D L
  | ⟨0, _⟩ => (x, μ)
  | ⟨1, _⟩ => (Function.update x μ (x μ + ((1 : ℕ) : ZMod (L μ))), μ)
  | ⟨2, _⟩ => (Function.update x μ (x μ + ((2 : ℕ) : ZMod (L μ))), ν)
  | ⟨3, _⟩ =>
      let xμ2 := Function.update x μ (x μ + ((2 : ℕ) : ZMod (L μ)))
      (Function.update xμ2 ν (xμ2 ν + ((1 : ℕ) : ZMod (L ν))), ν)
  | ⟨4, _⟩ => (Function.update x ν (x ν + ((2 : ℕ) : ZMod (L ν))), μ)
  | ⟨5, _⟩ =>
      let xν2 := Function.update x ν (x ν + ((2 : ℕ) : ZMod (L ν)))
      (Function.update xν2 μ (xν2 μ + ((1 : ℕ) : ZMod (L μ))), μ)
  | ⟨6, _⟩ => (x, ν)
  | ⟨7, _⟩ => (Function.update x ν (x ν + ((1 : ℕ) : ZMod (L ν))), ν)

private theorem frobNormSq_inv_sub_inv_d1 {N : ℕ} (A B : SUN N) :
    frobNormSq ((A⁻¹).1 - (B⁻¹).1) = frobNormSq (A.1 - B.1) := by
  have hA : A.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp A.2).1
  have hB : B.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp B.2).1
  have hAinv : (A⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (A⁻¹).2).1
  have hBinv : (B⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (B⁻¹).2).1
  have hident : (A⁻¹).1 - (B⁻¹).1 = (A⁻¹).1 * (B.1 - A.1) * (B⁻¹).1 := by
    have hAA : (A⁻¹).1 * A.1 = 1 := congrArg Subtype.val (inv_mul_cancel A)
    have hBB : B.1 * (B⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B)
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hBB, Matrix.mul_one, hAA, Matrix.one_mul]
  have hneg : frobNormSq (B.1 - A.1) = frobNormSq (A.1 - B.1) := by
    have hn : B.1 - A.1 = -(A.1 - B.1) := by abel
    rw [hn, frobNormSq_neg]
  rw [hident, frobNormSq_mul_unitary_right _ hBinv, frobNormSq_unitary_mul_left hAinv, hneg]

private theorem sqrt_frobNormSq_mul_sub_mul_d1 {N : ℕ} (A₁ A₂ B₁ B₂ : SUN N) :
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

private theorem coarseBlockPlaquette2_frobNormSq_le_nine_mul {N : ℕ} {L : Fin 4 → ℕ}
    (U' U : GaugeConfig N L) (x : Site4D L) (μ ν : Fin 4) :
    frobNormSq ((coarseBlockPlaquetteHolonomy μ ν 2 x U').1 - 1) ≤
      9 * frobNormSq ((coarseBlockPlaquetteHolonomy μ ν 2 x U).1 - 1) +
        9 * ∑ r : Fin 8,
          frobNormSq ((U' (block2PerimeterLinks x μ ν r)).1 -
            (U (block2PerimeterLinks x μ ν r)).1) := by
  have hline2 : ∀ (σ : Fin 4) (z : Site4D L) (V : GaugeConfig N L),
      axisLineHolonomy σ z V 2 =
        V (z, σ) * V (Function.update z σ (z σ + ((1 : ℕ) : ZMod (L σ))), σ) := by
    intro σ z V
    change (axisLineHolonomy σ z V 0 *
      V (Function.update z σ (z σ + ((0 : ℕ) : ZMod (L σ))), σ)) *
      V (Function.update z σ (z σ + ((1 : ℕ) : ZMod (L σ))), σ) = _
    have h0 : axisLineHolonomy σ z V 0 = 1 := rfl
    rw [h0, one_mul, Nat.cast_zero, add_zero, Function.update_eq_self]
  let e := block2PerimeterLinks x μ ν
  have hcb : ∀ V : GaugeConfig N L,
      coarseBlockPlaquetteHolonomy μ ν 2 x V =
        (V (e 0) * V (e 1)) * (V (e 2) * V (e 3)) *
          (V (e 4) * V (e 5))⁻¹ * (V (e 6) * V (e 7))⁻¹ := by
    intro V
    unfold coarseBlockPlaquetteHolonomy
    rw [hline2 μ x V, hline2 ν _ V, hline2 μ _ V, hline2 ν x V]
    rfl
  let d : Fin 8 → ℝ := fun r => Real.sqrt (frobNormSq ((U' (e r)).1 - (U (e r)).1))
  have hpair : ∀ (r₁ r₂ : Fin 8),
      Real.sqrt (frobNormSq ((U' (e r₁) * U' (e r₂)).1 - (U (e r₁) * U (e r₂)).1)) ≤
        d r₁ + d r₂ := fun r₁ r₂ =>
    sqrt_frobNormSq_mul_sub_mul_d1 (U' (e r₁)) (U (e r₁)) (U' (e r₂)) (U (e r₂))
  have hdiff :
      Real.sqrt (frobNormSq ((coarseBlockPlaquetteHolonomy μ ν 2 x U').1 -
          (coarseBlockPlaquetteHolonomy μ ν 2 x U).1)) ≤
        ∑ r : Fin 8, d r := by
    rw [hcb U', hcb U]
    have h1 := sqrt_frobNormSq_mul_sub_mul_d1
      ((U' (e 0) * U' (e 1)) * (U' (e 2) * U' (e 3)) * (U' (e 4) * U' (e 5))⁻¹)
      ((U (e 0) * U (e 1)) * (U (e 2) * U (e 3)) * (U (e 4) * U (e 5))⁻¹)
      ((U' (e 6) * U' (e 7))⁻¹) ((U (e 6) * U (e 7))⁻¹)
    have h2 := sqrt_frobNormSq_mul_sub_mul_d1
      ((U' (e 0) * U' (e 1)) * (U' (e 2) * U' (e 3)))
      ((U (e 0) * U (e 1)) * (U (e 2) * U (e 3)))
      ((U' (e 4) * U' (e 5))⁻¹) ((U (e 4) * U (e 5))⁻¹)
    have h3 := sqrt_frobNormSq_mul_sub_mul_d1
      (U' (e 0) * U' (e 1)) (U (e 0) * U (e 1))
      (U' (e 2) * U' (e 3)) (U (e 2) * U (e 3))
    rw [frobNormSq_inv_sub_inv_d1] at h1 h2
    have hp01 := hpair 0 1
    have hp23 := hpair 2 3
    have hp45 := hpair 4 5
    have hp67 := hpair 6 7
    have hsum8 : (∑ r : Fin 8, d r) = d 0 + d 1 + d 2 + d 3 + d 4 + d 5 + d 6 + d 7 := by
      simp [Fin.sum_univ_eight]
    rw [hsum8]
    linarith only [h1, h2, h3, hp01, hp23, hp45, hp67]
  let a0 : ℝ := Real.sqrt (frobNormSq ((coarseBlockPlaquetteHolonomy μ ν 2 x U).1 - 1))
  have htri :
      Real.sqrt (frobNormSq ((coarseBlockPlaquetteHolonomy μ ν 2 x U').1 - 1)) ≤
        a0 + ∑ r : Fin 8, d r := by
    have hsp :
        (coarseBlockPlaquetteHolonomy μ ν 2 x U').1 - 1 =
          ((coarseBlockPlaquetteHolonomy μ ν 2 x U').1 -
            (coarseBlockPlaquetteHolonomy μ ν 2 x U).1) +
          ((coarseBlockPlaquetteHolonomy μ ν 2 x U).1 - 1) := by abel
    rw [hsp]
    have ha := sqrt_frobNormSq_add_le
      ((coarseBlockPlaquetteHolonomy μ ν 2 x U').1 - (coarseBlockPlaquetteHolonomy μ ν 2 x U).1)
      ((coarseBlockPlaquetteHolonomy μ ν 2 x U).1 - 1)
    linarith only [ha, hdiff]
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) htri 2
  rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
  let f9 : Fin 9 → ℝ := Fin.cons a0 d
  have hsum9 : a0 + (∑ r : Fin 8, d r) = ∑ j : Fin 9, f9 j := by
    rw [Fin.sum_univ_succ]
    rfl
  have hcs9 : (∑ j : Fin 9, f9 j) ^ 2 ≤ 9 * ∑ j : Fin 9, (f9 j) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 9)) (fun _ => (1 : ℝ)) f9
    simpa using h
  have hsq9 :
      (∑ j : Fin 9, (f9 j) ^ 2) =
        frobNormSq ((coarseBlockPlaquetteHolonomy μ ν 2 x U).1 - 1) +
          ∑ r : Fin 8, frobNormSq ((U' (e r)).1 - (U (e r)).1) := by
    rw [Fin.sum_univ_succ]
    simp only [f9, Fin.cons_zero, Fin.cons_succ, a0, d]
    rw [Real.sq_sqrt (frobNormSq_nonneg _)]
    congr 1
    exact Finset.sum_congr rfl fun r _ => Real.sq_sqrt (frobNormSq_nonneg _)
  rw [hsum9] at hsq
  have htot := le_trans hsq hcs9
  rw [hsq9, mul_add] at htot
  exact htot

private theorem continuous_plaq_frobNormSq_d1 {N : ℕ} {L : Fin 4 → ℕ} (q : Plaquette4D L) :
    Continuous (fun U : GaugeConfig N L => frobNormSq ((plaquetteHolonomy U q).1 - 1)) := by
  have hsub_cont : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
  unfold frobNormSq
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  have hij : Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U q).1 - 1) i j) := by
    have heq : (fun U : GaugeConfig N L => ((plaquetteHolonomy U q).1 - 1) i j) =
        fun U => (plaquetteHolonomy U q).1 i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j := rfl
    rw [heq]
    exact (((continuous_apply j).comp
      ((continuous_apply i).comp (hsub_cont.comp (continuous_plaquetteHolonomy q)))).sub
      continuous_const)
  exact (hij.norm).pow 2

private theorem measurable_rgCoarse_link_drift_d1 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (e : Link4D L) :
    Measurable (fun U : GaugeConfig N L =>
      frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1)) := by
  have hsub_cont : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
  have hcoarse_meas : Measurable (rgCoarseGaugeConfig (N := N) (L := L)) :=
    ((rgIteratedGaugeConfig_symmetry_fixedPoints_and_action_stability (N := N) (L := L)).1 1).1
  unfold frobNormSq
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  have h1 : Measurable (fun U : GaugeConfig N L => (rgCoarseGaugeConfig U e).1 i j) :=
    (((continuous_apply j).comp ((continuous_apply i).comp hsub_cont)).measurable).comp
      ((measurable_pi_apply e).comp hcoarse_meas)
  have h2 : Measurable (fun U : GaugeConfig N L => (U e).1 i j) :=
    (((continuous_apply j).comp ((continuous_apply i).comp hsub_cont)).measurable).comp
      (measurable_pi_apply e)
  have heq : (fun U : GaugeConfig N L =>
      ‖((rgCoarseGaugeConfig U e).1 - (U e).1) i j‖ ^ 2) =
      fun U => ‖(rgCoarseGaugeConfig U e).1 i j - (U e).1 i j‖ ^ 2 := rfl
  rw [heq]
  exact (((h1.sub h2).norm).pow_const 2)

private theorem measurable_rgDecimated_plaq_frob_d1 {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (p : Plaquette4D M) :
    Measurable (fun U : GaugeConfig N (fun α => 2 * M α) =>
      frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1)) :=
  (continuous_plaq_frobNormSq_d1 p).measurable.comp measurable_rgDecimatedGaugeConfig

private theorem integrable_rgCoarse_link_drift_mul_bw_d1 {N : ℕ} (hN1 : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] (β : ℝ) (e : Link4D L) :
    Integrable (fun U : GaugeConfig N L =>
      frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1) * boltzmannWeight β U)
      (configHaar N L) := by
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := L) β) := continuous_boltzmannWeight β
  have hbw_int : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
    hbw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h4N : Integrable (fun U : GaugeConfig N L => (4 * (N : ℝ)) * boltzmannWeight β U)
      (configHaar N L) := hbw_int.const_mul (4 * (N : ℝ))
  refine h4N.mono' ((measurable_rgCoarse_link_drift_d1 e).mul hbw_cont.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun U => ?_)
  have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
  rw [Real.norm_of_nonneg (mul_nonneg (frobNormSq_nonneg _) hbw_nn)]
  refine mul_le_mul_of_nonneg_right ?_ hbw_nn
  let Wdiff : SUN N := rgCoarseGaugeConfig U e * (U e)⁻¹
  have hu2_inv : ((U e)⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp ((U e)⁻¹).2).1
  have hmul_u : Wdiff.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp Wdiff.2).1
  have hunit_eq :
      frobNormSq ((rgCoarseGaugeConfig U e).1 - (U e).1) = frobNormSq (Wdiff.1 - 1) := by
    rw [← frobNormSq_mul_unitary_right ((rgCoarseGaugeConfig U e).1 - (U e).1) hu2_inv]
    congr 1
    have hinv : (U e).1 * ((U e)⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel (U e))
    rw [Matrix.sub_mul, hinv]
    rfl
  rw [hunit_eq]
  have hd := plaquetteDefect_eq_frobNormSq_div hN1 Wdiff
  have htr_ge : -(N : ℝ) ≤ Wdiff.1.trace.re := by
    have hnorm_tr : ‖Wdiff.1.trace‖ ≤ (N : ℝ) := by
      unfold Matrix.trace Matrix.diag
      calc ‖∑ i : Fin N, Wdiff.1 i i‖
          ≤ ∑ i : Fin N, ‖Wdiff.1 i i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin N, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => entry_norm_le_one_of_mem_unitaryGroup hmul_u i i
        _ = (N : ℝ) := by simp
    have habs : |Wdiff.1.trace.re| ≤ (N : ℝ) := le_trans (Complex.abs_re_le_norm _) hnorm_tr
    linarith [(abs_le.mp habs).1]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hdef_le2 : 1 - Wdiff.1.trace.re / (N : ℝ) ≤ 2 := by
    have hdiv_ge : -1 ≤ Wdiff.1.trace.re / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; linarith
    linarith
  have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
  have hfrob_eq := (div_eq_iff h2N).mp hd.symm
  nlinarith

private theorem rgDecimated_plaquette_tail_le_d1
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {β : ℝ}
    (hN : 2 ≤ N) (hM2 : ∀ α : Fin 4, 2 ≤ M α) (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ))
    (p : Plaquette4D M) {δ : ℝ} (hδ0 : 0 < δ) (hδ36 : δ ≤ 1 / 36) :
    wilsonProb N (fun α => 2 * M α) β
        { U : GaugeConfig N (fun α => 2 * M α) |
          18288 * δ < frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1) } ≤
      52 * Real.exp (stage1CancelRate N - (β * δ) / (2 * (N : ℝ))) := by
  have heven : ∀ α : Fin 4, (fun γ => 2 * M γ) α = 2 * M α := fun _ => rfl
  have hZ_pos : 0 < partitionFunction N (fun α => 2 * M α) β :=
    partitionFunction_pos N (fun α => 2 * M α) β
  have hbw_int : Integrable (boltzmannWeight (N := N) (L := fun α => 2 * M α) β)
      (configHaar N (fun α => 2 * M α)) :=
    (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRG1 := (rgCoarseGaugeConfig_weakCoupling_perimeter_wilsonLoop_renormalization
    (N := N) (L := fun α => 2 * M α) hN heven hM2 hβ hlogLs).1
  have hL2 : ∀ α : Fin 4, 2 ≤ 2 * M α := fun α => by have := hM2 α; omega
  have hL1 : ∀ α : Fin 4, 1 ≤ 2 * M α := fun α => by have := hL2 α; omega
  let Bp : Finset (Plaquette4D (fun α => 2 * M α)) :=
    blockSquarePlaquettes p.1.2.1 p.1.2.2 p.2 2 (embedEvenSite p.1.1)
  let ep : Fin 8 → Link4D (fun α => 2 * M α) :=
    block2PerimeterLinks (embedEvenSite p.1.1) p.1.2.1 p.1.2.2
  let Edec : Set (GaugeConfig N (fun α => 2 * M α)) :=
    { U | 18288 * δ < frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1) }
  let Eq : Plaquette4D (fun α => 2 * M α) → Set (GaugeConfig N (fun α => 2 * M α)) :=
    fun q => { U | δ ≤ frobNormSq ((plaquetteHolonomy U q).1 - 1) }
  let Er : Fin 8 → Set (GaugeConfig N (fun α => 2 * M α)) :=
    fun r => { U | 252 * δ < frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1) }
  have hEdec_meas : MeasurableSet Edec :=
    measurableSet_lt measurable_const (measurable_rgDecimated_plaq_frob_d1 p)
  have hEq_meas : ∀ q, MeasurableSet (Eq q) := fun q =>
    (isClosed_le continuous_const (continuous_plaq_frobNormSq_d1 q)).measurableSet
  have hEr_meas : ∀ r, MeasurableSet (Er r) := fun r =>
    measurableSet_lt measurable_const (measurable_rgCoarse_link_drift_d1 (ep r))
  rcases (coarseBlockPlaquette_stokes_and_peierls_concentration
      (N := N) (L := fun α => 2 * M α) p.2 2 (embedEvenSite p.1.1)).2.2.1
      (hL2 p.1.2.1) (hL2 p.1.2.2) with ⟨hBp_card0, hBp_stokes0⟩
  have hBp_card : Bp.card = 4 := hBp_card0
  have hpt_ind : ∀ U : GaugeConfig N (fun α => 2 * M α),
      Edec.indicator (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) U ≤
        (∑ q ∈ Bp, (Eq q).indicator (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) U) +
          ∑ r : Fin 8, (Er r).indicator (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) U := by
    intro U
    have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
    by_cases hU : U ∈ Edec
    · rw [Set.indicator_of_mem hU]
      by_contra hnot
      have hall_q : ∀ q ∈ Bp, frobNormSq ((plaquetteHolonomy U q).1 - 1) < δ := by
        intro q hq
        by_contra hge
        have hmem : U ∈ Eq q := not_lt.mp hge
        have hle1 : boltzmannWeight β U ≤
            ∑ q' ∈ Bp, (Eq q').indicator (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) U := by
          rw [← Set.indicator_of_mem hmem (boltzmannWeight (N := N) (L := fun α => 2 * M α) β)]
          exact Finset.single_le_sum (fun _ _ => Set.indicator_nonneg (fun V _ => le_of_lt (boltzmannWeight_pos β V)) U) hq
        have hle2 : 0 ≤ ∑ r : Fin 8,
            (Er r).indicator (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) U :=
          Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun V _ => le_of_lt (boltzmannWeight_pos β V)) U
        linarith
      have hall_r : ∀ r : Fin 8,
          frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1) ≤ 252 * δ := by
        intro r
        by_contra hgt
        have hmem : U ∈ Er r := not_le.mp hgt
        have hle2 : boltzmannWeight β U ≤
            ∑ r' : Fin 8, (Er r').indicator (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) U := by
          rw [← Set.indicator_of_mem hmem (boltzmannWeight (N := N) (L := fun α => 2 * M α) β)]
          exact Finset.single_le_sum
            (fun _ _ => Set.indicator_nonneg (fun V _ => le_of_lt (boltzmannWeight_pos β V)) U) (Finset.mem_univ r)
        have hle1 : 0 ≤ ∑ q' ∈ Bp,
            (Eq q').indicator (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) U :=
          Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun V _ => le_of_lt (boltzmannWeight_pos β V)) U
        linarith
      have hsum_q : (∑ q ∈ Bp, frobNormSq ((plaquetteHolonomy U q).1 - 1)) ≤ 4 * δ := by
        calc (∑ q ∈ Bp, frobNormSq ((plaquetteHolonomy U q).1 - 1))
            ≤ ∑ _q ∈ Bp, δ := Finset.sum_le_sum fun q hq => le_of_lt (hall_q q hq)
          _ = (Bp.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = 4 * δ := by rw [hBp_card]; norm_num
      have hsum_r :
          (∑ r : Fin 8, frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1)) ≤
            8 * (252 * δ) := by
        calc (∑ r : Fin 8, frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1))
            ≤ ∑ _r : Fin 8, (252 * δ) := Finset.sum_le_sum fun r _ => hall_r r
          _ = 8 * (252 * δ) := by simp
      have hstU := hBp_stokes0 U
      have h22 : ((2 * 2 : ℕ) : ℝ) = 4 := by norm_num
      rw [h22] at hstU
      have hcb_le : frobNormSq
          ((coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 (embedEvenSite p.1.1) U).1 - 1) ≤
          16 * δ := by linarith only [hstU, hsum_q]
      have hpt9 :
          frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1) ≤
            9 * frobNormSq
              ((coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 (embedEvenSite p.1.1) U).1 - 1) +
            9 * ∑ r : Fin 8, frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1) := by
        rw [plaquetteHolonomy_rgDecimatedGaugeConfig]
        exact coarseBlockPlaquette2_frobNormSq_le_nine_mul
          (rgCoarseGaugeConfig U) U (embedEvenSite p.1.1) p.1.2.1 p.1.2.2
      have hgt_U : 18288 * δ <
          frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1) := hU
      linarith only [hpt9, hcb_le, hsum_r, hgt_U]
    · rw [Set.indicator_of_notMem hU]
      exact add_nonneg
        (Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun V _ => le_of_lt (boltzmannWeight_pos β V)) U)
        (Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun V _ => le_of_lt (boltzmannWeight_pos β V)) U)
  have hprob_sum :
      wilsonProb N (fun α => 2 * M α) β Edec ≤
        (∑ q ∈ Bp, wilsonProb N (fun α => 2 * M α) β (Eq q)) +
          ∑ r : Fin 8, wilsonProb N (fun α => 2 * M α) β (Er r) := by
    unfold wilsonProb
    have hint_dec := hbw_int.indicator hEdec_meas
    have hint_q : ∀ q ∈ Bp,
        Integrable ((Eq q).indicator
          (boltzmannWeight (N := N) (L := fun α => 2 * M α) β))
          (configHaar N (fun α => 2 * M α)) :=
      fun q _ => hbw_int.indicator (hEq_meas q)
    have hint_r : ∀ r : Fin 8,
        Integrable ((Er r).indicator
          (boltzmannWeight (N := N) (L := fun α => 2 * M α) β))
          (configHaar N (fun α => 2 * M α)) :=
      fun r => hbw_int.indicator (hEr_meas r)
    rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    rw [← MeasureTheory.integral_indicator hEdec_meas]
    have hsum_q_eq :
        (∑ q ∈ Bp, ∫ U in Eq q, boltzmannWeight β U ∂configHaar N (fun α => 2 * M α)) =
          ∫ U, (∑ q ∈ Bp, (Eq q).indicator
            (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) U)
            ∂configHaar N (fun α => 2 * M α) := by
      simp_rw [← MeasureTheory.integral_indicator (hEq_meas _)]
      exact (integral_finsetSum Bp hint_q).symm
    have hsum_r_eq :
        (∑ r : Fin 8, ∫ U in Er r, boltzmannWeight β U ∂configHaar N (fun α => 2 * M α)) =
          ∫ U, (∑ r : Fin 8, (Er r).indicator
            (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) U)
            ∂configHaar N (fun α => 2 * M α) := by
      simp_rw [← MeasureTheory.integral_indicator (hEr_meas _)]
      exact (integral_finsetSum Finset.univ fun r _ => hint_r r).symm
    rw [hsum_q_eq, hsum_r_eq,
      ← integral_add (integrable_finsetSum Bp hint_q)
        (integrable_finsetSum Finset.univ fun r _ => hint_r r)]
    exact integral_mono hint_dec
      ((integrable_finsetSum Bp hint_q).add
        (integrable_finsetSum Finset.univ fun r _ => hint_r r))
      hpt_ind
  have hsingle_q : ∀ q : Plaquette4D (fun α => 2 * M α),
      wilsonProb N (fun α => 2 * M α) β (Eq q) ≤
        Real.exp (stage1CancelRate N - (β * δ) / (2 * (N : ℝ))) := by
    intro q
    have h1x1 : ∀ U : GaugeConfig N (fun α => 2 * M α),
        coarseBlockPlaquetteHolonomy q.1.2.1 q.1.2.2 1 q.1.1 U = plaquetteHolonomy U q := by
      intro U
      rcases q with ⟨⟨z, α, γ⟩, _⟩
      unfold coarseBlockPlaquetteHolonomy plaquetteHolonomy shiftSite
      simp only [axisLineHolonomy, Nat.cast_zero, add_zero, Function.update_eq_self,
        one_mul, Nat.cast_one]
    have ht := (coarseBlockPlaquette_stokes_and_peierls_concentration
      (N := N) (L := fun α => 2 * M α) q.2 1 q.1.1).2.2.2
      hN heven hM2 le_rfl (hL1 _) (hL1 _) hβ hlogLs |>.2.2 hδ0
    simp_rw [h1x1] at ht
    simpa only [Nat.cast_one, one_pow, mul_one] using ht
  calc wilsonProb N (fun α => 2 * M α) β Edec
      ≤ (∑ q ∈ Bp, wilsonProb N (fun α => 2 * M α) β (Eq q)) +
          ∑ r : Fin 8, wilsonProb N (fun α => 2 * M α) β (Er r) := hprob_sum
    _ ≤ (∑ _q ∈ Bp, Real.exp (stage1CancelRate N - (β * δ) / (2 * (N : ℝ)))) +
          ∑ _r : Fin 8, (6 * Real.exp (stage1CancelRate N - (β * δ) / (2 * (N : ℝ)))) := by
        refine add_le_add
          (Finset.sum_le_sum fun q _ => hsingle_q q)
          (Finset.sum_le_sum fun r _ => (hRG1 (ep r)).1 hδ0 hδ36)
    _ = ((Bp.card : ℝ) + 8 * 6) *
          Real.exp (stage1CancelRate N - (β * δ) / (2 * (N : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring
    _ = 52 * Real.exp (stage1CancelRate N - (β * δ) / (2 * (N : ℝ))) := by
        rw [hBp_card]
        norm_num

private theorem rgDecimated_plaquette_moment_le_d1
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {β : ℝ}
    (hN : 2 ≤ N) (hM2 : ∀ α : Fin 4, 2 ≤ M α) (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ))
    (p : Plaquette4D M) :
    wilsonExpectation N (fun α => 2 * M α) β
        (fun U => frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1)) ≤
      (218016 * (N : ℝ) ^ 2 * stage1CancelRate N) / β ∧
    wilsonExpectation N (fun α => 2 * M α) β
        (fun U => 1 - (plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1.trace.re / (N : ℝ)) ≤
      (109008 * (N : ℝ) * stage1CancelRate N) / β := by
  have heven : ∀ α : Fin 4, (fun γ => 2 * M γ) α = 2 * M α := fun _ => rfl
  have hN1 : 1 ≤ N := by omega
  have hL2 : ∀ α : Fin 4, 2 ≤ 2 * M α := fun α => by have := hM2 α; omega
  have hZ_pos : 0 < partitionFunction N (fun α => 2 * M α) β :=
    partitionFunction_pos N (fun α => 2 * M α) β
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := fun α => 2 * M α) β) :=
    continuous_boltzmannWeight β
  have hRG1 := (rgCoarseGaugeConfig_weakCoupling_perimeter_wilsonLoop_renormalization
    (N := N) (L := fun α => 2 * M α) hN heven hM2 hβ hlogLs).1
  let x : Site4D (fun α => 2 * M α) := embedEvenSite p.1.1
  let ep : Fin 8 → Link4D (fun α => 2 * M α) := block2PerimeterLinks x p.1.2.1 p.1.2.2
  have hsub_cont : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
  have hcb_cont :
      Continuous (fun U : GaugeConfig N (fun α => 2 * M α) =>
        frobNormSq ((coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 x U).1 - 1)) := by
    have hline_cont : ∀ (σ : Fin 4) (z : Site4D (fun α => 2 * M α)) (m : ℕ),
        Continuous (fun U : GaugeConfig N (fun α => 2 * M α) => axisLineHolonomy σ z U m) := by
      intro σ z m
      induction m with
      | zero => exact continuous_const
      | succ n ih => exact ih.mul (continuous_apply _)
    have hcb_hol_cont :
        Continuous (fun U : GaugeConfig N (fun α => 2 * M α) =>
          coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 x U) := by
      unfold coarseBlockPlaquetteHolonomy
      exact (((hline_cont p.1.2.1 x 2).mul (hline_cont p.1.2.2 _ 2)).mul
        (hline_cont p.1.2.1 _ 2).inv).mul (hline_cont p.1.2.2 x 2).inv
    unfold frobNormSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hij : Continuous (fun U : GaugeConfig N (fun α => 2 * M α) =>
        ((coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 x U).1 - 1) i j) := by
      have heq : (fun U : GaugeConfig N (fun α => 2 * M α) =>
          ((coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 x U).1 - 1) i j) =
          fun U => (coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 x U).1 i j -
            (1 : Matrix (Fin N) (Fin N) ℂ) i j := rfl
      rw [heq]
      exact (((continuous_apply j).comp
        ((continuous_apply i).comp (hsub_cont.comp hcb_hol_cont))).sub continuous_const)
    exact (hij.norm).pow 2
  have hpt9 : ∀ U : GaugeConfig N (fun α => 2 * M α),
      frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1) ≤
        9 * frobNormSq ((coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 x U).1 - 1) +
          9 * ∑ r : Fin 8, frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1) := by
    intro U
    rw [plaquetteHolonomy_rgDecimatedGaugeConfig]
    exact coarseBlockPlaquette2_frobNormSq_le_nine_mul
      (rgCoarseGaugeConfig U) U x p.1.2.1 p.1.2.2
  have h1_int : Integrable
      (fun U : GaugeConfig N (fun α => 2 * M α) =>
        9 * (frobNormSq ((coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 x U).1 - 1) *
          boltzmannWeight β U)) (configHaar N (fun α => 2 * M α)) :=
    ((hcb_cont.mul hbw_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul 9
  have h2_int : Integrable
      (fun U : GaugeConfig N (fun α => 2 * M α) =>
        9 * ∑ r : Fin 8,
          (frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1) *
            boltzmannWeight β U)) (configHaar N (fun α => 2 * M α)) :=
    (integrable_finsetSum Finset.univ fun r _ =>
      integrable_rgCoarse_link_drift_mul_bw_d1 hN1 β (ep r)).const_mul 9
  let rhs9 : GaugeConfig N (fun α => 2 * M α) → ℝ := fun U =>
    9 * frobNormSq ((coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 x U).1 - 1) +
      9 * ∑ r : Fin 8, frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1)
  have hrhs9_eq :
      (fun U => rhs9 U * boltzmannWeight β U) =
      fun U =>
        9 * (frobNormSq ((coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 x U).1 - 1) *
          boltzmannWeight β U) +
        9 * ∑ r : Fin 8,
          (frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1) *
            boltzmannWeight β U) := by
    funext U; dsimp only [rhs9]; rw [add_mul, mul_assoc, mul_assoc, Finset.sum_mul]
  have hrhs9_int : Integrable (fun U => rhs9 U * boltzmannWeight β U)
      (configHaar N (fun α => 2 * M α)) := by
    rw [hrhs9_eq]; exact h1_int.add h2_int
  have hdec_int : Integrable
      (fun U : GaugeConfig N (fun α => 2 * M α) =>
        frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1) *
          boltzmannWeight β U) (configHaar N (fun α => 2 * M α)) := by
    refine hrhs9_int.mono'
      ((measurable_rgDecimated_plaq_frob_d1 p).mul hbw_cont.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ?_)
    have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
    rw [Real.norm_of_nonneg (mul_nonneg (frobNormSq_nonneg _) hbw_nn)]
    exact mul_le_mul_of_nonneg_right (hpt9 U) hbw_nn
  have hexp_frob :
      wilsonExpectation N (fun α => 2 * M α) β
        (fun U => frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1)) ≤
      (218016 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by
    have hmono :
        wilsonExpectation N (fun α => 2 * M α) β
          (fun U => frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1)) ≤
        wilsonExpectation N (fun α => 2 * M α) β rhs9 := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono hdec_int hrhs9_int fun U =>
        mul_le_mul_of_nonneg_right (hpt9 U) (le_of_lt (boltzmannWeight_pos β U))
    have hrhs9_split :
        wilsonExpectation N (fun α => 2 * M α) β rhs9 =
          9 * wilsonExpectation N (fun α => 2 * M α) β
            (fun U => frobNormSq ((coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 x U).1 - 1)) +
          9 * ∑ r : Fin 8, wilsonExpectation N (fun α => 2 * M α) β
            (fun U => frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1)) := by
      unfold wilsonExpectation
      rw [hrhs9_eq, integral_add h1_int h2_int, integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ fun r _ =>
          integrable_rgCoarse_link_drift_mul_bw_d1 hN1 β (ep r)]
      rw [add_div, mul_div_assoc, mul_div_assoc, Finset.sum_div]
    have hcb_exp := ((coarseBlockPlaquette_stokes_and_peierls_concentration
      (N := N) (L := fun α => 2 * M α) p.2 2 x).2.2.2
      hN heven hM2 (by decide) (hL2 p.1.2.1) (hL2 p.1.2.2) hβ hlogLs).1
    have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      nlinarith
    have hβ_pos : 0 < β := by linarith
    have hst_nn : 0 ≤ stage1CancelRate N := le_of_lt (stage1CancelRate_pos hN)
    calc wilsonExpectation N (fun α => 2 * M α) β
          (fun U => frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1))
        ≤ wilsonExpectation N (fun α => 2 * M α) β rhs9 := hmono
      _ = 9 * wilsonExpectation N (fun α => 2 * M α) β
            (fun U => frobNormSq ((coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 2 x U).1 - 1)) +
          9 * ∑ r : Fin 8, wilsonExpectation N (fun α => 2 * M α) β
            (fun U => frobNormSq ((rgCoarseGaugeConfig U (ep r)).1 - (U (ep r)).1)) :=
          hrhs9_split
      _ ≤ 9 * ((2 * (N : ℝ) * stage1CancelRate N * ((2 : ℕ) : ℝ) ^ 4) / β) +
          9 * ∑ _r : Fin 8, ((3024 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hcb_exp (by positivity))
            (mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun r _ => (hRG1 (ep r)).2) (by positivity))
      _ = (288 * (N : ℝ) * stage1CancelRate N +
            217728 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (218016 * (N : ℝ) ^ 2 * stage1CancelRate N) / β := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hβ_pos)
          nlinarith
  refine ⟨hexp_frob, ?_⟩
  have hfn :
      (fun U : GaugeConfig N (fun α => 2 * M α) =>
        1 - (plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1.trace.re / (N : ℝ)) =
      fun U => (1 / (2 * (N : ℝ))) *
        frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1) := by
    funext U
    rw [plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy (rgDecimatedGaugeConfig U) p)]
    ring
  rw [hfn, wilsonExpectation_const_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_ne : β ≠ 0 := by linarith
  calc (1 / (2 * (N : ℝ))) *
        wilsonExpectation N (fun α => 2 * M α) β
          (fun U => frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1))
      ≤ (1 / (2 * (N : ℝ))) * ((218016 * (N : ℝ) ^ 2 * stage1CancelRate N) / β) :=
        mul_le_mul_of_nonneg_left hexp_frob (by positivity)
    _ = (109008 * (N : ℝ) * stage1CancelRate N) / β := by
        field_simp [hN_ne, hβ_ne]
        ring

/-- **Weak-Coupling (`β → ∞`) Coarse-Plaquette Sub-Gaussian Concentration & `O_N(1 / β)` Defect
Scaling, and Rescaled `(R, T)`-to-`(2R, 2T)` Perimeter Wilson-Loop Matching**:
Under the 4D non-Abelian Wilson measure `μ_{β, 2M}` (`2 ≤ N`, `∀ α, 2 ≤ M α`, `1 ≤ β`,
`∀ i : Fin 3, Real.log β ≤ (2 * M i.succ : ℝ)`):
1. **Decimated Coarse `SU(N)` Plaquette Concentration & `O_N(1 / β)` Curvature**: For every coarse
   plaquette `p : Plaquette4D M`:
   - `∀ 0 < δ ≤ 1 / 36`, `μ_{β, 2M}({ 18288 δ < ‖U_dec(p) - I_N‖_F² }) ≤
       52 exp(stage1CancelRate N - β δ / (2 N))`;
   - `𝔼_{β, 2M}[‖U_dec(p) - I_N‖_F²] ≤ (218016 N² · stage1CancelRate N) / β`;
   - `𝔼_{β, 2M}[1 - Re Tr(U_dec(p)) / N] ≤ (109008 N · stage1CancelRate N) / β`
     (uniformly across all coarse 4D torus dimensions `M_0, M_1, M_2, M_3`).
2. **Rescaled `(R, T)` vs. `(2R, 2T)` Perimeter-Only Wilson-Loop Matching**: For every coarse base
   site `y₀ : Site4D M` and loop extents `R, T ∈ ℕ`:
   `‖⟨rectWilsonLoop y₀ R T (rgDecimatedGaugeConfig U)⟩_{β, 2M} -
      ⟨rectWilsonLoop (embedEvenSite y₀) (2 * R) (2 * T) U⟩_{β, 2M}‖ ≤
    𝔼_{β, 2M}[‖rectWilsonLoop y₀ R T (rgDecimatedGaugeConfig U) -
      rectWilsonLoop (embedEvenSite y₀) (2 * R) (2 * T) U‖] ≤
    220 (R + T) √((N · stage1CancelRate N) / β)`.
3. **Coarse-to-Fine Polyakov-Loop Matching**: For every axis `μ : Fin 4` and coarse site `y : Site4D M`:
   `𝔼_{β, 2M}[‖axisPolyakovLoopC μ y (rgDecimatedGaugeConfig U) -
      axisPolyakovLoopC μ (embedEvenSite y) U‖] ≤
    110 M_μ √((N · stage1CancelRate N) / β)`. -/
theorem rgDecimatedGaugeConfig_weakCoupling_plaquette_and_rescaled_wilsonLoop_matching
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {β : ℝ}
    (hN : 2 ≤ N)
    (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    (hβ : 1 ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((2 * M i.succ : ℕ) : ℝ)) :
    (∀ p : Plaquette4D M,
      (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 36 →
        wilsonProb N (fun α => 2 * M α) β
            { U : GaugeConfig N (fun α => 2 * M α) |
              18288 * δ < frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1) } ≤
          52 * Real.exp (stage1CancelRate N - (β * δ) / (2 * (N : ℝ)))) ∧
      wilsonExpectation N (fun α => 2 * M α) β
          (fun U => frobNormSq ((plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1 - 1)) ≤
        (218016 * (N : ℝ) ^ 2 * stage1CancelRate N) / β ∧
      wilsonExpectation N (fun α => 2 * M α) β
          (fun U => 1 - (plaquetteHolonomy (rgDecimatedGaugeConfig U) p).1.trace.re / (N : ℝ)) ≤
        (109008 * (N : ℝ) * stage1CancelRate N) / β) ∧
    (∀ (y₀ : Site4D M) (R T : ℕ),
      ‖wilsonExpectationC N (fun α => 2 * M α) β
            (fun U => rectWilsonLoop y₀ R T (rgDecimatedGaugeConfig U)) -
          wilsonExpectationC N (fun α => 2 * M α) β
            (rectWilsonLoop (embedEvenSite y₀) (2 * R) (2 * T))‖ ≤
        wilsonExpectation N (fun α => 2 * M α) β
          (fun U =>
            ‖rectWilsonLoop y₀ R T (rgDecimatedGaugeConfig U) -
              rectWilsonLoop (embedEvenSite y₀) (2 * R) (2 * T) U‖) ∧
      wilsonExpectation N (fun α => 2 * M α) β
          (fun U =>
            ‖rectWilsonLoop y₀ R T (rgDecimatedGaugeConfig U) -
              rectWilsonLoop (embedEvenSite y₀) (2 * R) (2 * T) U‖) ≤
        220 * ((R + T : ℕ) : ℝ) * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β)) ∧
    (∀ (μ : Fin 4) (y : Site4D M),
      wilsonExpectation N (fun α => 2 * M α) β
          (fun U =>
            ‖axisPolyakovLoopC μ y (rgDecimatedGaugeConfig U) -
              axisPolyakovLoopC μ (embedEvenSite y) U‖) ≤
        110 * (M μ : ℝ) * Real.sqrt (((N : ℝ) * stage1CancelRate N) / β)) := by
  have heven : ∀ α : Fin 4, (fun γ => 2 * M γ) α = 2 * M α := fun _ => rfl
  have hRG := rgCoarseGaugeConfig_weakCoupling_perimeter_wilsonLoop_renormalization
    (N := N) (L := fun α => 2 * M α) hN heven hM2 hβ hlogLs
  refine ⟨fun p => ⟨fun hδ0 hδ36 =>
      rgDecimated_plaquette_tail_le_d1 hN hM2 hβ hlogLs p hδ0 hδ36,
      rgDecimated_plaquette_moment_le_d1 hN hM2 hβ hlogLs p⟩, ?_, ?_⟩
  · intro y₀ R T
    simp_rw [rectWilsonLoop_rgDecimatedGaugeConfig]
    rcases hRG.2.1 (embedEvenSite y₀) (2 * R) (2 * T) with ⟨h1, h2⟩
    refine ⟨h1, le_trans h2 ?_⟩
    have h2RT : ((2 * R + 2 * T : ℕ) : ℝ) = 2 * ((R + T : ℕ) : ℝ) := by
      push_cast; ring
    rw [h2RT]
    linarith [Real.sqrt_nonneg (((N : ℝ) * stage1CancelRate N) / β)]
  · intro μ y
    simp_rw [axisPolyakovLoopC_rgDecimatedGaugeConfig]
    have hpoly := hRG.2.2 μ (embedEvenSite y)
    refine le_trans hpoly ?_
    have h2M : ((2 * M μ : ℕ) : ℝ) = 2 * (M μ : ℝ) := by
      push_cast; ring
    rw [h2M]
    linarith [Real.sqrt_nonneg (((N : ℝ) * stage1CancelRate N) / β)]

private theorem embedDyadicSite_injective (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    Function.Injective (embedDyadicSite k (M := M)) := by
  intro y₁ y₂ h
  ext α
  apply ZMod.val_injective
  have hv := congrArg (fun z : Site4D (dyadicLattice k M) => (z α).val) h
  rw [embedDyadicSite_val, embedDyadicSite_val] at hv
  have hpos : 0 < 2 ^ k := by positivity
  exact Nat.eq_of_mul_eq_mul_left hpos hv

private theorem continuous_reindexConfig_d1 {N : ℕ} {L₁ L₂ : Fin 4 → ℕ} :
    Continuous (reindexConfig_d1 (N := N) (L₁ := L₁) (L₂ := L₂)) :=
  continuous_pi fun e => continuous_apply (reindexSite_d1 e.1, e.2)

private theorem measurable_rgDyadicGaugeConfig {N : ℕ} (k : ℕ) :
    ∀ {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      Measurable (rgDyadicGaugeConfig (N := N) (M := M) k) := by
  induction k with
  | zero =>
      intro M _
      exact (continuous_reindexConfig_d1 (N := N) (L₁ := M) (L₂ := dyadicLattice 0 M)).measurable
  | succ k ih =>
      intro M _
      have hm1 :
          Measurable (reindexConfig_d1 (N := N)
            (L₁ := fun α => 2 * dyadicLattice k M α)
            (L₂ := dyadicLattice (k + 1) M)) :=
        continuous_reindexConfig_d1.measurable
      have hm2 :
          Measurable (rgDecimatedGaugeConfig (N := N) (M := dyadicLattice k M)) :=
        measurable_rgDecimatedGaugeConfig
      have hm3 :
          Measurable (rgDyadicGaugeConfig (N := N) (M := M) k) :=
        ih
      exact (hm3.comp hm2).comp hm1

private theorem reindexConfig_gaugeTransform_d1 {N : ℕ}
    {L₁ L₂ : Fin 4 → ℕ} [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : L₁ = L₂) (γ : Site4D L₂ → SUN N) (U : GaugeConfig N L₂) :
    reindexConfig_d1 (L₁ := L₁) (gaugeTransform γ U) =
      gaugeTransform (fun x => γ (reindexSite_d1 x)) (reindexConfig_d1 (L₁ := L₁) U) := by
  subst hL
  have hγ : (fun x : Site4D L₁ => γ (reindexSite_d1 x)) = γ := by
    funext x; rw [reindexSite_d1_self]
  rw [reindexConfig_d1_self, reindexConfig_d1_self, hγ]

private theorem rgDyadicGaugeConfig_gaugeTransform {N : ℕ} :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
      (γ : Site4D (dyadicLattice k M) → SUN N)
      (U : GaugeConfig N (dyadicLattice k M)),
      rgDyadicGaugeConfig k (gaugeTransform γ U) =
        gaugeTransform (fun y => γ (embedDyadicSite k y)) (rgDyadicGaugeConfig k U)
  | 0, M, _, γ, U => by
      change reindexConfig_d1 (L₁ := M) (gaugeTransform γ U) =
        gaugeTransform (fun y => γ (embedDyadicSite 0 y)) (reindexConfig_d1 (L₁ := M) U)
      rw [reindexConfig_gaugeTransform_d1 (dyadicLattice_zero_eq M).symm γ U]
      have hsite : ∀ y : Site4D M,
          reindexSite_d1 (L₂ := dyadicLattice 0 M) y = embedDyadicSite 0 y := by
        intro y; ext α; apply ZMod.val_injective
        unfold reindexSite_d1 embedDyadicSite
        simp
      simp_rw [hsite]
  | k + 1, M, _, γ, U => by
      change rgDyadicGaugeConfig k
        (rgDecimatedGaugeConfig (M := dyadicLattice k M)
          (reindexConfig_d1 (L₁ := fun α => 2 * dyadicLattice k M α)
            (gaugeTransform γ U))) =
        gaugeTransform (fun y => γ (embedDyadicSite (k + 1) y))
          (rgDyadicGaugeConfig k
            (rgDecimatedGaugeConfig (M := dyadicLattice k M)
              (reindexConfig_d1 (L₁ := fun α => 2 * dyadicLattice k M α) U)))
      rw [reindexConfig_gaugeTransform_d1 (dyadicLattice_succ_eq k M).symm γ U,
        rgDecimatedGaugeConfig_gaugeTransform,
        rgDyadicGaugeConfig_gaugeTransform k]
      have hsite : ∀ y : Site4D M,
          reindexSite_d1 (L₂ := dyadicLattice (k + 1) M)
            (embedEvenSite (embedDyadicSite k y)) = embedDyadicSite (k + 1) y := by
        intro y; ext α; apply ZMod.val_injective
        have hlt : (embedEvenSite (embedDyadicSite k y) α).val < dyadicLattice (k + 1) M α := by
          rw [dyadicLattice_succ_eq]
          exact (embedEvenSite (embedDyadicSite k y) α).val_lt
        unfold reindexSite_d1
        rw [ZMod.val_natCast_of_lt hlt, embedEvenSite_val, embedDyadicSite_val,
          embedDyadicSite_val, pow_succ']
        ring
      simp_rw [hsite]

private theorem reindexConfig_toronFlatConfig_d1 {N : ℕ}
    {L₁ L₂ : Fin 4 → ℕ} [∀ α, NeZero (L₁ α)] [∀ α, NeZero (L₂ α)]
    (hL : L₁ = L₂) (W : Fin 4 → SUN N) :
    reindexConfig_d1 (L₁ := L₁) (toronFlatConfig (L := L₂) W) =
      toronFlatConfig (L := L₁) W := by
  subst hL
  exact reindexConfig_d1_self _

private theorem rgDyadicGaugeConfig_toronFlatConfig {N : ℕ}
    (W : Fin 4 → SUN N)
    (hcomm : ∀ {μ ν : Fin 4}, μ < ν → W μ * W ν = W ν * W μ) :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)],
      rgDyadicGaugeConfig k (toronFlatConfig (L := dyadicLattice k M) W) =
        toronFlatConfig (L := M) W
  | 0, M, _ => reindexConfig_toronFlatConfig_d1 (dyadicLattice_zero_eq M).symm W
  | k + 1, M, _ => by
      change rgDyadicGaugeConfig k
        (rgDecimatedGaugeConfig (M := dyadicLattice k M)
          (reindexConfig_d1 (L₁ := fun α => 2 * dyadicLattice k M α)
            (toronFlatConfig (L := dyadicLattice (k + 1) M) W))) =
        toronFlatConfig (L := M) W
      rw [reindexConfig_toronFlatConfig_d1 (dyadicLattice_succ_eq k M).symm W,
        rgDecimatedGaugeConfig_toronFlatConfig W hcomm,
        rgDyadicGaugeConfig_toronFlatConfig W hcomm k]

private theorem wilsonAction_reindexConfig_d1 {N : ℕ}
    {L₁ L₂ : Fin 4 → ℕ} [h1 : ∀ α, NeZero (L₁ α)] [h2 : ∀ α, NeZero (L₂ α)]
    (hL : L₁ = L₂) (β : ℝ) (U : GaugeConfig N L₂) :
    wilsonAction β (reindexConfig_d1 (L₁ := L₁) U) = wilsonAction β U := by
  subst hL
  have hinst : h1 = h2 := Subsingleton.elim _ _
  subst hinst
  rw [reindexConfig_d1_self]

private theorem wilsonAction_rgDyadicGaugeConfig_le {N : ℕ} (hN1 : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β) :
    ∀ (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] (U : GaugeConfig N (dyadicLattice k M)),
      wilsonAction β (rgDyadicGaugeConfig k U) ≤
        (4 * (5 + 30240 * (N : ℝ))) ^ k * wilsonAction β U
  | 0, M, _, U => by
      change wilsonAction β (reindexConfig_d1 (L₁ := M) U) ≤ _
      rw [wilsonAction_reindexConfig_d1 (dyadicLattice_zero_eq M).symm β U, pow_zero, one_mul]
  | k + 1, M, _, U => by
      change wilsonAction β
        (rgDyadicGaugeConfig k
          (rgDecimatedGaugeConfig (M := dyadicLattice k M)
            (reindexConfig_d1 (L₁ := fun α => 2 * dyadicLattice k M α) U))) ≤ _
      have hk := wilsonAction_rgDyadicGaugeConfig_le hN1 hβ k
        (rgDecimatedGaugeConfig (M := dyadicLattice k M)
          (reindexConfig_d1 (L₁ := fun α => 2 * dyadicLattice k M α) U))
      have h1 := (wilsonAction_rgDecimatedGaugeConfig_le (M := dyadicLattice k M) hN1 hβ
        (reindexConfig_d1 (L₁ := fun α => 2 * dyadicLattice k M α) U)).2
      rw [wilsonAction_reindexConfig_d1 (dyadicLattice_succ_eq k M).symm β U] at h1
      calc wilsonAction β
            (rgDyadicGaugeConfig k
              (rgDecimatedGaugeConfig (M := dyadicLattice k M)
                (reindexConfig_d1 (L₁ := fun α => 2 * dyadicLattice k M α) U)))
          ≤ (4 * (5 + 30240 * (N : ℝ))) ^ k *
              wilsonAction β
                (rgDecimatedGaugeConfig (M := dyadicLattice k M)
                  (reindexConfig_d1 (L₁ := fun α => 2 * dyadicLattice k M α) U)) := hk
        _ ≤ (4 * (5 + 30240 * (N : ℝ))) ^ k *
              ((4 * (5 + 30240 * (N : ℝ))) * wilsonAction β U) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (4 * (5 + 30240 * (N : ℝ))) ^ (k + 1) * wilsonAction β U := by
            rw [pow_succ]
            ring

/-- **All-Scale `k`-Step Dyadic 4D `SU(N)` RG Tower (`2^k • M → M`), Sublattice Gauge & `ℤ_N`
Center Symmetry, Commuting-Toron Holonomy Invariance, and Multi-Scale Action Stability**:
1. **Dyadic Tower Geometry & Measurability**: For every scale `k : ℕ`,
   `dyadicLattice k M α = 2^k * M α`, `(embedDyadicSite k y α).val = 2^k * (y α).val`,
   `embedDyadicSite k` is injective, and `rgDyadicGaugeConfig k : GaugeConfig N (dyadicLattice k M) →
   GaugeConfig N M` is Borel-measurable.
2. **All-Scale `2^k`-Sublattice `SU(N)` Gauge Equivariance**: For every `k : ℕ` and fine gauge
   transformation `γ : Site4D (dyadicLattice k M) → SUN N`,
   `rgDyadicGaugeConfig k (gaugeTransform γ U) =
     gaugeTransform (fun y => γ (embedDyadicSite k y)) (rgDyadicGaugeConfig k U)`.
3. **Unbroken All-Scale `ℤ_N` Center Confinement Symmetry (`2 ≤ N`)**: For every `k : ℕ`,
   `⟨axisPolyakovLoopC μ y (rgDyadicGaugeConfig k U)⟩_{β, 2^k M} = 0` for all `N ≥ 2` (including `SU(2)`).
4. **All-Scale Commuting-Toron Fundamental-Group Holonomy Invariance**: Whenever
   `∀ μ < ν, W μ * W ν = W ν * W μ`,
   `rgDyadicGaugeConfig k (toronFlatConfig (L := dyadicLattice k M) W) = toronFlatConfig (L := M) W`
   for every `k : ℕ`.
5. **All-Scale Non-Abelian Wilson Action Stability & Weak-Coupling Expectation Bound**:
   - Pointwise (`1 ≤ N`, `0 ≤ β`):
     `wilsonAction β (rgDyadicGaugeConfig k U) ≤ (4 (5 + 30240 N))^k wilsonAction β U`;
   - Under `μ_{β, dyadicLattice k M}` (`2 ≤ N`, `1 ≤ k`, `∀ α, 2 ≤ M α`, `1 ≤ β`,
     `∀ i : Fin 3, Real.log β ≤ (dyadicLattice k M i.succ : ℝ)`):
     `0 ≤ 𝔼_{β, 2^k M}[wilsonAction β (rgDyadicGaugeConfig k U)] ≤
       (4 (5 + 30240 N))^k (6 (∏_α dyadicLattice k M α) · stage1CancelRate N)`. -/
theorem rgDyadicGaugeConfig_multiscale_tower_symmetry_and_action_scaling
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    (∀ k : ℕ,
      (∀ α : Fin 4, dyadicLattice k M α = 2 ^ k * M α) ∧
      (∀ (y : Site4D M) (α : Fin 4), (embedDyadicSite k y α).val = 2 ^ k * (y α).val) ∧
      Function.Injective (embedDyadicSite k (M := M)) ∧
      Measurable (rgDyadicGaugeConfig (N := N) (M := M) k) ∧
      ∀ (γ : Site4D (dyadicLattice k M) → SUN N)
        (U : GaugeConfig N (dyadicLattice k M)),
        rgDyadicGaugeConfig k (gaugeTransform γ U) =
          gaugeTransform (fun y => γ (embedDyadicSite k y)) (rgDyadicGaugeConfig k U)) ∧
    (2 ≤ N → ∀ (β : ℝ) (k : ℕ) (μ : Fin 4) (y : Site4D M),
      wilsonExpectationC N (dyadicLattice k M) β
        (fun U => axisPolyakovLoopC μ y (rgDyadicGaugeConfig k U)) = 0) ∧
    (∀ W : Fin 4 → SUN N,
      (∀ {μ ν : Fin 4}, μ < ν → W μ * W ν = W ν * W μ) →
      ∀ k : ℕ,
        rgDyadicGaugeConfig k (toronFlatConfig (L := dyadicLattice k M) W) =
          toronFlatConfig (L := M) W) ∧
    (1 ≤ N → ∀ {β : ℝ}, 0 ≤ β → ∀ (k : ℕ) (U : GaugeConfig N (dyadicLattice k M)),
      wilsonAction β (rgDyadicGaugeConfig k U) ≤
        (4 * (5 + 30240 * (N : ℝ))) ^ k * wilsonAction β U) ∧
    (2 ≤ N → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ {k : ℕ} {β : ℝ}, 1 ≤ k → 1 ≤ β →
        (∀ i : Fin 3, Real.log β ≤ ((dyadicLattice k M i.succ : ℕ) : ℝ)) →
        0 ≤ wilsonExpectation N (dyadicLattice k M) β
            (fun U => wilsonAction β (rgDyadicGaugeConfig k U)) ∧
        wilsonExpectation N (dyadicLattice k M) β
            (fun U => wilsonAction β (rgDyadicGaugeConfig k U)) ≤
          (4 * (5 + 30240 * (N : ℝ))) ^ k *
            (6 * (∏ α : Fin 4, (dyadicLattice k M α : ℝ)) * stage1CancelRate N)) := by
  refine ⟨fun k => ⟨fun α => dyadicLattice_eq_pow_mul k M α,
      fun y α => embedDyadicSite_val k y α,
      embedDyadicSite_injective k,
      measurable_rgDyadicGaugeConfig k,
      fun γ U => rgDyadicGaugeConfig_gaugeTransform k γ U⟩,
    fun hN2 β k μ y => wilsonExpectationC_rgDyadic_axisPolyakovLoopC_eq_zero hN2 k β μ y,
    fun W hcomm k => rgDyadicGaugeConfig_toronFlatConfig W hcomm k,
    fun hN1 _ hβ k U => wilsonAction_rgDyadicGaugeConfig_le hN1 hβ k U,
    fun hN2 hM2 {k} {β} hk1 hβ hlog => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hβ_pos : 0 < β := by linarith
  let Lk := dyadicLattice k M
  let Mprev := dyadicLattice (k - 1) M
  have hk_eq : k = (k - 1) + 1 := by omega
  have heven_k : ∀ α : Fin 4, Lk α = 2 * Mprev α := by
    intro α
    dsimp only [Lk, Mprev]
    conv_lhs => rw [hk_eq]
    exact congrFun (dyadicLattice_succ_eq (k - 1) M) α
  have hMprev2 : ∀ α : Fin 4, 2 ≤ Mprev α := by
    intro α
    dsimp only [Mprev, dyadicLattice]
    have hpow1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ 2 (by decide)
    exact le_trans (by have := hM2 α; omega) (Nat.mul_le_mul_right (M α) hpow1)
  have hZ_pos : 0 < partitionFunction N Lk β := partitionFunction_pos N Lk β
  have hbw_cont : Continuous (boltzmannWeight (N := N) (L := Lk) β) := continuous_boltzmannWeight β
  have hact_fine_cont : Continuous (wilsonAction (N := N) (L := Lk) β) :=
    continuous_wilsonAction β
  have hact_fine_int :
      Integrable (fun U : GaugeConfig N Lk => wilsonAction β U * boltzmannWeight β U)
        (configHaar N Lk) :=
    (hact_fine_cont.mul hbw_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let act_dyad : GaugeConfig N Lk → ℝ := fun U => wilsonAction β (rgDyadicGaugeConfig k U)
  have hact_dyad_nn : ∀ U : GaugeConfig N Lk, 0 ≤ act_dyad U := fun U =>
    mul_nonneg (le_of_lt hβ_pos)
      (Finset.sum_nonneg fun p _ => plaquetteDefect_nonneg hN1 (rgDyadicGaugeConfig k U) p)
  have hact_dyad_meas : Measurable act_dyad :=
    (continuous_wilsonAction (N := N) (L := M) β).measurable.comp
      (measurable_rgDyadicGaugeConfig k)
  let Ck : ℝ := (4 * (5 + 30240 * (N : ℝ))) ^ k
  have hpt : ∀ U : GaugeConfig N Lk, act_dyad U ≤ Ck * wilsonAction β U :=
    fun U => wilsonAction_rgDyadicGaugeConfig_le hN1 (le_of_lt hβ_pos) k U
  have hCk_int :
      Integrable (fun U : GaugeConfig N Lk => (Ck * wilsonAction β U) * boltzmannWeight β U)
        (configHaar N Lk) := by
    have hfn : (fun U : GaugeConfig N Lk => (Ck * wilsonAction β U) * boltzmannWeight β U) =
        fun U => Ck * (wilsonAction β U * boltzmannWeight β U) := by
      funext U; ring
    rw [hfn]
    exact hact_fine_int.const_mul Ck
  have hact_dyad_int :
      Integrable (fun U : GaugeConfig N Lk => act_dyad U * boltzmannWeight β U)
        (configHaar N Lk) := by
    refine hCk_int.mono' (hact_dyad_meas.mul hbw_cont.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ?_)
    have hbw_nn := le_of_lt (boltzmannWeight_pos β U)
    rw [Real.norm_of_nonneg (mul_nonneg (hact_dyad_nn U) hbw_nn)]
    exact mul_le_mul_of_nonneg_right (hpt U) hbw_nn
  have hnn : 0 ≤ wilsonExpectation N Lk β act_dyad := by
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U =>
        mul_nonneg (hact_dyad_nn U) (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt hZ_pos)
  have hfine_exp :
      wilsonExpectation N Lk β (wilsonAction β) ≤
        6 * (∏ α : Fin 4, (Lk α : ℝ)) * stage1CancelRate N := by
    have hl := (weakCoupling_global_toronQuotient_and_rgIterated_action_localization
      (N := N) (L := Lk) hN2 heven_k hMprev2 hβ hlog).2.2.2.2 0
    simpa [rgIteratedGaugeConfig] using hl.2
  have hmono :
      wilsonExpectation N Lk β act_dyad ≤
        Ck * wilsonExpectation N Lk β (wilsonAction β) := by
    have hm0 :
        wilsonExpectation N Lk β act_dyad ≤
          wilsonExpectation N Lk β (fun U => Ck * wilsonAction β U) := by
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono hact_dyad_int hCk_int fun U =>
        mul_le_mul_of_nonneg_right (hpt U) (le_of_lt (boltzmannWeight_pos β U))
    rwa [wilsonExpectation_const_mul] at hm0
  exact ⟨hnn, le_trans hmono (mul_le_mul_of_nonneg_left hfine_exp (by positivity))⟩


/-! ## Section 2: Lüscher's Twisted Background-Field Covariant Exterior Derivative `d_W`,
Zariski Tangent 1st Cohomology, Off-Diagonal Root-Mode Mass Lifting, and Arbitrary-Toron
Plaquette Linearization -/

/-- Lüscher's twisted background-field covariant exterior derivative `(d_W A)_p` around an `SU(N)`
toron background `W : Fin 4 → SUN N`: conjugates the forward-shifted boundary links
`e_1 = (x + e_μ, ν)` and `e_2 = (x + e_ν, μ)` of oriented plaquette `p = (x, μ, ν)` (`μ < ν`) by
the periodic-seam background holonomies `B_μ = toronFlatConfig W e_0` and
`B_ν = toronFlatConfig W e_3`. -/
def twistedToronExteriorDeriv {N : ℕ} {L : Fin 4 → ℕ}
    (W : Fin 4 → SUN N)
    (A : Link4D L → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette4D L) :
    Matrix (Fin N) (Fin N) ℂ :=
  let e0 := plaquetteBoundaryLinks p 0
  let e1 := plaquetteBoundaryLinks p 1
  let e2 := plaquetteBoundaryLinks p 2
  let e3 := plaquetteBoundaryLinks p 3
  let B0 := toronFlatConfig W e0
  let B3 := toronFlatConfig W e3
  A e0 + (B0.1 * A e1 * (B0⁻¹).1) - (B3.1 * A e2 * (B3⁻¹).1) - A e3

private theorem twistedToronExteriorDeriv_one {N : ℕ} {L : Fin 4 → ℕ}
    (A : Link4D L → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette4D L) :
    twistedToronExteriorDeriv (fun _ => (1 : SUN N)) A p = discreteExteriorDeriv A p := by
  have ht1 : ∀ e : Link4D L, toronFlatConfig (fun _ => (1 : SUN N)) e = 1 := by
    intro e; unfold toronFlatConfig; split_ifs <;> rfl
  unfold twistedToronExteriorDeriv discreteExteriorDeriv
  simp [ht1]

private theorem twistedToronExteriorDeriv_eq_discrete_on_combSheet
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (W : Fin 4 → SUN N)
    (A : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (htree : ∀ e : Link4D L, isCombTreeLink e = true → A e = 0)
    (e : Link4D L) {p : Plaquette4D L} (hp : p ∈ combSheetPlaquettes e) :
    twistedToronExteriorDeriv W A p = discreteExteriorDeriv A p := by
  have hstage :
      ∀ (z : Site4D L) {μ ν : Fin 4} (hμν : μ < ν)
        (_hz_gt : ∀ ρ : Fin 4, ν < ρ → (z ρ).val = 0)
        {k : ℕ} (_hk : k < (z ν).val),
        twistedToronExteriorDeriv W A
          ⟨(Function.update z ν (k : ZMod (L ν)), μ, ν), hμν⟩ =
        discreteExteriorDeriv A
          ⟨(Function.update z ν (k : ZMod (L ν)), μ, ν), hμν⟩ := by
    intro z μ ν hμν hz_gt k hk
    have hne : μ ≠ ν := ne_of_lt hμν
    have hk_lt1 : k + 1 < L ν := lt_of_le_of_lt (Nat.succ_le_of_lt hk) (z ν).val_lt
    have hk_lt0 : k < L ν := by omega
    let yk : Site4D L := Function.update z ν (k : ZMod (L ν))
    have hyk_val : (yk ν).val + 1 < L ν := by
      dsimp only [yk]; rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt0]; exact hk_lt1
    have hB3 : toronFlatConfig W (yk, ν) = 1 := by
      unfold toronFlatConfig
      have hneL : (yk ν).val + 1 ≠ L ν := ne_of_lt hyk_val
      simp [hneL]
    have hA1 : A (shiftSite yk μ, ν) = 0 := by
      apply htree
      rw [isCombTreeLink_iff]
      refine ⟨?_, fun ρ hρ => ?_⟩
      · dsimp only [shiftSite]; rw [Function.update_of_ne hne.symm]; exact hyk_val
      · dsimp only [shiftSite, yk]
        rw [Function.update_of_ne (ne_of_gt (lt_trans hμν hρ)),
          Function.update_of_ne (ne_of_gt hρ)]
        exact hz_gt ρ hρ
    unfold twistedToronExteriorDeriv discreteExteriorDeriv plaquetteBoundaryLinks
    dsimp only
    change A (yk, μ) + ((toronFlatConfig W (yk, μ)).1 * A (shiftSite yk μ, ν) *
        ((toronFlatConfig W (yk, μ))⁻¹).1) -
      ((toronFlatConfig W (yk, ν)).1 * A (shiftSite yk ν, μ) *
        ((toronFlatConfig W (yk, ν))⁻¹).1) - A (yk, ν) =
      A (yk, μ) + A (shiftSite yk μ, ν) - A (shiftSite yk ν, μ) - A (yk, ν)
    rw [hA1, hB3]
    simp
  rcases e with ⟨x, μ⟩
  unfold combSheetPlaquettes at hp
  dsimp only at hp
  let x2 : Site4D L := Function.update x 3 0
  let x1 : Site4D L := Function.update x2 2 0
  rcases Finset.mem_union.mp hp with hp32 | hp1
  · rcases Finset.mem_union.mp hp32 with hp3 | hp2
    · split_ifs at hp3 with h3
      · rcases Finset.mem_image.mp hp3 with ⟨k, hk, rfl⟩
        exact hstage x h3 (fun ρ hρ => by omega) (Finset.mem_range.mp hk)
      · exact (Finset.notMem_empty p hp3).elim
    · split_ifs at hp2 with h2
      · rcases Finset.mem_image.mp hp2 with ⟨k, hk, rfl⟩
        have hx2_gt : ∀ ρ : Fin 4, (2 : Fin 4) < ρ → (x2 ρ).val = 0 := by
          intro ρ hρ
          have hρ3 : ρ = 3 := by omega
          subst hρ3; dsimp only [x2]; simp
        have hk_lt : k < (x2 2).val := by
          dsimp only [x2]
          rw [Function.update_of_ne (by decide)]
          exact Finset.mem_range.mp hk
        exact hstage x2 h2 hx2_gt hk_lt
      · exact (Finset.notMem_empty p hp2).elim
  · split_ifs at hp1 with h1
    · rcases Finset.mem_image.mp hp1 with ⟨k, hk, rfl⟩
      have hx1_gt : ∀ ρ : Fin 4, (1 : Fin 4) < ρ → (x1 ρ).val = 0 := by
        intro ρ hρ
        have hcases : ρ = 2 ∨ ρ = 3 := by omega
        rcases hcases with rfl | rfl
        · dsimp only [x1]; simp
        · dsimp only [x1, x2]
          rw [Function.update_of_ne (by decide), Function.update_self]
          exact ZMod.val_zero
      have hk_lt : k < (x1 1).val := by
        dsimp only [x1, x2]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact Finset.mem_range.mp hk
      exact hstage x1 h1 hx1_gt hk_lt
    · exact (Finset.notMem_empty p hp1).elim

private theorem twistedToronExteriorDeriv_eq_discrete_on_toronModuliSheet
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (W : Fin 4 → SUN N)
    (A : Link4D L → Matrix (Fin N) (Fin N) ℂ)
    (htree : ∀ e : Link4D L, isCombTreeLink e = true → A e = 0)
    (e : Link4D L) {p : Plaquette4D L} (hp : p ∈ toronModuliSheetPlaquettes e) :
    twistedToronExteriorDeriv W A p = discreteExteriorDeriv A p := by
  have hcyl_stage :
      ∀ (x : Site4D L) {α μ : Fin 4} (hαμ : α < μ)
        {s k : ℕ} (_hs : s < (x α).val) (_hk : k < L μ),
        let w0 := Function.update (fun ρ : Fin 4 => if ρ < α then x ρ else 0) α (s : ZMod (L α))
        twistedToronExteriorDeriv W A
          ⟨(Function.update w0 μ (k : ZMod (L μ)), α, μ), hαμ⟩ =
        discreteExteriorDeriv A
          ⟨(Function.update w0 μ (k : ZMod (L μ)), α, μ), hαμ⟩ := by
    intro x α μ hαμ s k hs hk w0
    have hne : α ≠ μ := ne_of_lt hαμ
    have hs_lt1 : s + 1 < L α := lt_of_le_of_lt (Nat.succ_le_of_lt hs) (x α).val_lt
    have hs_lt0 : s < L α := by omega
    let uk : Site4D L := Function.update w0 μ (k : ZMod (L μ))
    have huk_α : (uk α).val + 1 < L α := by
      dsimp only [uk, w0]
      rw [Function.update_of_ne hne, Function.update_self, ZMod.val_natCast_of_lt hs_lt0]
      exact hs_lt1
    have hB0 : toronFlatConfig W (uk, α) = 1 := by
      unfold toronFlatConfig
      have hneL : (uk α).val + 1 ≠ L α := ne_of_lt huk_α
      simp [hneL]
    unfold twistedToronExteriorDeriv discreteExteriorDeriv plaquetteBoundaryLinks
    dsimp only
    change A (uk, α) + ((toronFlatConfig W (uk, α)).1 * A (shiftSite uk α, μ) *
        ((toronFlatConfig W (uk, α))⁻¹).1) -
      ((toronFlatConfig W (uk, μ)).1 * A (shiftSite uk μ, α) *
        ((toronFlatConfig W (uk, μ))⁻¹).1) - A (uk, μ) =
      A (uk, α) + A (shiftSite uk α, μ) - A (shiftSite uk μ, α) - A (uk, μ)
    rw [hB0]
    by_cases hk_wrap : k + 1 = L μ
    · have hw0_μ : w0 μ = 0 := by
        dsimp only [w0]
        rw [Function.update_of_ne hne.symm]
        simp [not_lt.mpr (le_of_lt hαμ)]
      have hsh_uk : shiftSite uk μ = w0 := by
        dsimp only [uk, shiftSite]
        rw [Function.update_self, Function.update_idem]
        have hcast0 : ((k : ZMod (L μ)) + 1) = 0 := by
          have hc : ((k : ZMod (L μ)) + 1) = ((k + 1 : ℕ) : ZMod (L μ)) := by push_cast; rfl
          rw [hc, hk_wrap, ZMod.natCast_self]
        rw [hcast0, ← hw0_μ, Function.update_eq_self]
      have hA2 : A (w0, α) = 0 := by
        apply htree
        rw [isCombTreeLink_iff]
        refine ⟨?_, fun ρ hρ => ?_⟩
        · dsimp only [w0]; rw [Function.update_self, ZMod.val_natCast_of_lt hs_lt0]
          exact hs_lt1
        · dsimp only [w0]
          rw [Function.update_of_ne (ne_of_gt hρ)]
          simp [not_lt.mpr (le_of_lt hρ)]
      rw [hsh_uk, hA2]
      simp
    · have huk_μ : (uk μ).val + 1 ≠ L μ := by
        dsimp only [uk]
        rw [Function.update_self, ZMod.val_natCast_of_lt hk]
        exact hk_wrap
      have hB3 : toronFlatConfig W (uk, μ) = 1 := by
        unfold toronFlatConfig; simp [huk_μ]
      rw [hB3]
      simp
  rcases e with ⟨x, μ⟩
  unfold toronModuliSheetPlaquettes at hp
  dsimp only at hp
  by_cases hwrap : (x μ).val + 1 = L μ
  · simp only [hwrap, ↓reduceIte] at hp
    rcases Finset.mem_union.mp hp with hcomb | hcyl
    · exact twistedToronExteriorDeriv_eq_discrete_on_combSheet W A htree (x, μ) hcomb
    · rcases Finset.mem_union.mp hcyl with hc01 | hc2
      · rcases Finset.mem_union.mp hc01 with hc0 | hc1
        · split_ifs at hc0 with h0
          · rcases Finset.mem_image.mp hc0 with ⟨⟨s, k⟩, hsk, rfl⟩
            rcases Finset.mem_product.mp hsk with ⟨hs, hk⟩
            exact hcyl_stage x h0 (Finset.mem_range.mp hs) (Finset.mem_range.mp hk)
          · exact (Finset.notMem_empty p hc0).elim
        · split_ifs at hc1 with h1
          · rcases Finset.mem_image.mp hc1 with ⟨⟨s, k⟩, hsk, rfl⟩
            rcases Finset.mem_product.mp hsk with ⟨hs, hk⟩
            exact hcyl_stage x h1 (Finset.mem_range.mp hs) (Finset.mem_range.mp hk)
          · exact (Finset.notMem_empty p hc1).elim
      · split_ifs at hc2 with h2
        · rcases Finset.mem_image.mp hc2 with ⟨⟨s, k⟩, hsk, rfl⟩
          rcases Finset.mem_product.mp hsk with ⟨hs, hk⟩
          exact hcyl_stage x h2 (Finset.mem_range.mp hs) (Finset.mem_range.mp hk)
        · exact (Finset.notMem_empty p hc2).elim
  · simp only [hwrap, ↓reduceIte] at hp
    exact twistedToronExteriorDeriv_eq_discrete_on_combSheet W A htree (x, μ) hp

private theorem twistedToronExteriorDeriv_linearToron1Form
    {N : ℕ} {L : Fin 4 → ℕ}
    (W : Fin 4 → SUN N)
    (τ : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette4D L) :
    twistedToronExteriorDeriv W (linearToron1Form τ) p =
      if (p.1.1 p.1.2.1).val + 1 = L p.1.2.1 ∧ (p.1.1 p.1.2.2).val + 1 = L p.1.2.2 then
        ((W p.1.2.1).1 * τ p.1.2.2 * ((W p.1.2.1)⁻¹).1 - τ p.1.2.2) -
          ((W p.1.2.2).1 * τ p.1.2.1 * ((W p.1.2.2)⁻¹).1 - τ p.1.2.1)
      else 0 := by
  rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
  dsimp only at hμν ⊢
  have hne : μ ≠ ν := ne_of_lt hμν
  unfold twistedToronExteriorDeriv linearToron1Form toronFlatConfig plaquetteBoundaryLinks
  dsimp only [shiftSite]
  simp only [Function.update_of_ne hne, Function.update_of_ne hne.symm]
  by_cases hμ : (x μ).val + 1 = L μ <;> by_cases hν : (x ν).val + 1 = L ν
  · simp only [hμ, hν, and_self, ↓reduceIte]
    abel
  · simp [hμ, hν]
  · simp [hμ, hν]
  · simp [hμ, hν]

private theorem frobNormSq_conj_SUN_d2 {N : ℕ} (B : SUN N) (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (B.1 * M * (B⁻¹).1) = frobNormSq M := by
  have hB : B.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp B.2).1
  have hBinv : (B⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (B⁻¹).2).1
  rw [frobNormSq_mul_unitary_right _ hBinv, frobNormSq_unitary_mul_left hB]

private theorem sunSkewProj_conj_SUN_d2 {N : ℕ} (B Δ : SUN N) :
    sunSkewProj (B * Δ * B⁻¹) = B.1 * sunSkewProj Δ * (B⁻¹).1 := by
  have hinv_star : ∀ X : SUN N, star X.1 = (X⁻¹).1 := by
    intro X
    have hX : X.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp X.2).1
    have hst : star X.1 * X.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hX
    have hi : X.1 * (X⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel X)
    calc star X.1 = star X.1 * 1 := (Matrix.mul_one _).symm
      _ = star X.1 * (X.1 * (X⁻¹).1) := by rw [hi]
      _ = (star X.1 * X.1) * (X⁻¹).1 := (Matrix.mul_assoc _ _ _).symm
      _ = (X⁻¹).1 := by rw [hst, Matrix.one_mul]
  have hstar_conj : star (B.1 * Δ.1 * (B⁻¹).1) = B.1 * star Δ.1 * (B⁻¹).1 := by
    change star ((B * Δ * B⁻¹).1) = _
    rw [hinv_star (B * Δ * B⁻¹), hinv_star Δ]
    have hgrp : (B * Δ * B⁻¹)⁻¹ = B * Δ⁻¹ * B⁻¹ := by group
    exact congrArg Subtype.val hgrp
  unfold sunSkewProj
  change ((1 / 2 : ℝ) : ℂ) • (B.1 * Δ.1 * (B⁻¹).1 - star (B.1 * Δ.1 * (B⁻¹).1)) =
    B.1 * (((1 / 2 : ℝ) : ℂ) • (Δ.1 - star Δ.1)) * (B⁻¹).1
  rw [hstar_conj, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul]

private theorem four_link_SUN_linearization_d2 {N : ℕ} (G₀ G₁ G₂ G₃ : SUN N) :
    frobNormSq (((G₀ * G₁ * G₂⁻¹ * G₃⁻¹).1 - 1) -
        (sunSkewProj G₀ + sunSkewProj G₁ - sunSkewProj G₂ - sunSkewProj G₃)) ≤
      16 * (frobNormSq (G₀.1 - 1) ^ 2 + frobNormSq (G₁.1 - 1) ^ 2 +
        frobNormSq (G₂.1 - 1) ^ 2 + frobNormSq (G₃.1 - 1) ^ 2) := by
  classical
  let L2 : Fin 4 → ℕ := fun _ => 2
  let p2 : Plaquette4D L2 := ⟨(0, 0, 1), by decide⟩
  let bnd : Fin 4 → Link4D L2 := plaquetteBoundaryLinks p2
  have hL2_ge : ∀ μ : Fin 4, 2 ≤ L2 μ := fun _ => le_rfl
  have hinj : Function.Injective bnd := plaquetteBoundaryLinks_injective hL2_ge p2
  let V2 : GaugeConfig N L2 := fun e =>
    if e = bnd 0 then G₀
    else if e = bnd 1 then G₁
    else if e = bnd 2 then G₂
    else if e = bnd 3 then G₃
    else 1
  have hne01 : bnd 0 ≠ bnd 1 := fun h => absurd (hinj h) (by decide)
  have hne02 : bnd 0 ≠ bnd 2 := fun h => absurd (hinj h) (by decide)
  have hne03 : bnd 0 ≠ bnd 3 := fun h => absurd (hinj h) (by decide)
  have hne12 : bnd 1 ≠ bnd 2 := fun h => absurd (hinj h) (by decide)
  have hne13 : bnd 1 ≠ bnd 3 := fun h => absurd (hinj h) (by decide)
  have hne23 : bnd 2 ≠ bnd 3 := fun h => absurd (hinj h) (by decide)
  have hV0 : V2 (bnd 0) = G₀ := by dsimp only [V2]; simp
  have hV1 : V2 (bnd 1) = G₁ := by dsimp only [V2]; simp [hne01.symm]
  have hV2 : V2 (bnd 2) = G₂ := by dsimp only [V2]; simp [hne02.symm, hne12.symm]
  have hV3 : V2 (bnd 3) = G₃ := by dsimp only [V2]; simp [hne03.symm, hne13.symm, hne23.symm]
  have hplaq : plaquetteHolonomy V2 p2 = G₀ * G₁ * G₂⁻¹ * G₃⁻¹ := by
    change V2 (bnd 0) * V2 (bnd 1) * (V2 (bnd 2))⁻¹ * (V2 (bnd 3))⁻¹ = _
    rw [hV0, hV1, hV2, hV3]
  have hlin : combLinearFieldStrength V2 p2 =
      sunSkewProj G₀ + sunSkewProj G₁ - sunSkewProj G₂ - sunSkewProj G₃ := by
    unfold combLinearFieldStrength
    change sunSkewProj (V2 (bnd 0)) + sunSkewProj (V2 (bnd 1)) -
      sunSkewProj (V2 (bnd 2)) - sunSkewProj (V2 (bnd 3)) = _
    rw [hV0, hV1, hV2, hV3]
  have hmain := unitary_skewHermitian_pythagoras_and_plaquette_linearization.2.2 V2 p2
  rw [hplaq, hlin, Fin.sum_univ_four] at hmain
  change _ ≤ 16 * (frobNormSq ((V2 (bnd 0)).1 - 1) ^ 2 +
    frobNormSq ((V2 (bnd 1)).1 - 1) ^ 2 +
    frobNormSq ((V2 (bnd 2)).1 - 1) ^ 2 +
    frobNormSq ((V2 (bnd 3)).1 - 1) ^ 2) at hmain
  rwa [hV0, hV1, hV2, hV3] at hmain

private theorem cartan_pi_div_two_rootMode_massLifting_d2
    {N : ℕ} (hN : 2 ≤ N) (M : Matrix (Fin N) (Fin N) ℂ) :
    let C := cartanDiagSUN hN (Real.pi / 2)
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    4 * (‖M i0 i1‖ ^ 2 + ‖M i1 i0‖ ^ 2) ≤
      frobNormSq (C.1 * M * (C⁻¹).1 - M) := by
  intro C i0 i1
  have hi01 : i0 ≠ i1 := fun h => by
    have hv := congrArg Fin.val h; dsimp only [i0, i1] at hv; omega
  have hC_inv_star : (C⁻¹).1 = star C.1 := by
    have hCu : C.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp C.2).1
    have hst : star C.1 * C.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp hCu
    have hi : C.1 * (C⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel C)
    calc (C⁻¹).1 = 1 * (C⁻¹).1 := (Matrix.one_mul _).symm
      _ = (star C.1 * C.1) * (C⁻¹).1 := by rw [hst]
      _ = star C.1 * (C.1 * (C⁻¹).1) := Matrix.mul_assoc _ _ _
      _ = star C.1 := by rw [hi, Matrix.mul_one]
  let entry : Fin N → ℂ := fun j =>
    if j.val = 0 then Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))
    else if j.val = 1 then Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)))
    else 1
  have hC_eq : C.1 = Matrix.diagonal entry := rfl
  have hstarC_eq : star C.1 = Matrix.diagonal (fun j => star (entry j)) := by
    rw [hC_eq]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [Matrix.star_apply, Matrix.diagonal]
    · simp [Matrix.star_apply, Matrix.diagonal_apply_ne _ hab,
        Matrix.diagonal_apply_ne _ (Ne.symm hab)]
  have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    have hc : Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I := by
      push_cast; ring
    rw [hc]
    exact Complex.exp_pi_div_two_mul_I
  have hexp_neg : Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))) = -Complex.I := by
    rw [Complex.exp_neg, hexp_pos, Complex.inv_I]
  have he0 : entry i0 = Complex.I := by
    change (if i0.val = 0 then Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))
      else if i0.val = 1 then Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)))
      else 1) = Complex.I
    have hv0 : i0.val = 0 := rfl
    simp only [hv0, ↓reduceIte, hexp_pos]
  have he1 : entry i1 = -Complex.I := by
    change (if i1.val = 0 then Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))
      else if i1.val = 1 then Complex.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)))
      else 1) = -Complex.I
    have hv11 : i1.val = 1 := rfl
    simp only [hv11, Nat.one_ne_zero, ↓reduceIte, hexp_neg]
  let D := C.1 * M * (C⁻¹).1 - M
  have hD_entry : ∀ a b : Fin N, D a b = entry a * M a b * star (entry b) - M a b := by
    intro a b
    have hD_mat : D = Matrix.diagonal entry * M * Matrix.diagonal (fun j => star (entry j)) - M := by
      dsimp only [D]
      rw [hC_inv_star, hstarC_eq, hC_eq]
    rw [hD_mat]
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hD01 : D i0 i1 = (-2 : ℂ) * M i0 i1 := by
    rw [hD_entry i0 i1, he0, he1, Complex.star_def, map_neg, Complex.conj_I, neg_neg]
    calc Complex.I * M i0 i1 * Complex.I - M i0 i1
        = (Complex.I * Complex.I) * M i0 i1 - M i0 i1 := by ring
      _ = (-1 : ℂ) * M i0 i1 - M i0 i1 := by rw [Complex.I_mul_I]
      _ = (-2 : ℂ) * M i0 i1 := by ring
  have hD10 : D i1 i0 = (-2 : ℂ) * M i1 i0 := by
    rw [hD_entry i1 i0, he1, he0, Complex.star_def, Complex.conj_I]
    calc (-Complex.I) * M i1 i0 * (-Complex.I) - M i1 i0
        = (Complex.I * Complex.I) * M i1 i0 - M i1 i0 := by ring
      _ = (-1 : ℂ) * M i1 i0 - M i1 i0 := by rw [Complex.I_mul_I]
      _ = (-2 : ℂ) * M i1 i0 := by ring
  have hnorm01 : ‖D i0 i1‖ ^ 2 = 4 * ‖M i0 i1‖ ^ 2 := by
    rw [hD01, norm_mul, norm_neg, Complex.norm_ofNat]
    ring
  have hnorm10 : ‖D i1 i0‖ ^ 2 = 4 * ‖M i1 i0‖ ^ 2 := by
    rw [hD10, norm_mul, norm_neg, Complex.norm_ofNat]
    ring
  have hrow0 : ‖D i0 i1‖ ^ 2 ≤ ∑ j : Fin N, ‖D i0 j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖D i0 j‖) (Finset.mem_univ i1)
  have hrow1 : ‖D i1 i0‖ ^ 2 ≤ ∑ j : Fin N, ‖D i1 j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖D i1 j‖) (Finset.mem_univ i0)
  have hpair_rows :
      (∑ j : Fin N, ‖D i0 j‖ ^ 2) + (∑ j : Fin N, ‖D i1 j‖ ^ 2) ≤
        ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2 := by
    have hsub : ({i0, i1} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun i : Fin N => ∑ j : Fin N, ‖D i j‖ ^ 2)
      (fun i _ _ => Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hpair_eq :
        (∑ i ∈ ({i0, i1} : Finset (Fin N)), ∑ j : Fin N, ‖D i j‖ ^ 2) =
          (∑ j : Fin N, ‖D i0 j‖ ^ 2) + (∑ j : Fin N, ‖D i1 j‖ ^ 2) := by
      rw [Finset.sum_pair hi01]
    rwa [hpair_eq] at hle
  unfold frobNormSq
  change 4 * (‖M i0 i1‖ ^ 2 + ‖M i1 i0‖ ^ 2) ≤ ∑ i : Fin N, ∑ j : Fin N, ‖D i j‖ ^ 2
  linarith only [hnorm01, hnorm10, hrow0, hrow1, hpair_rows]

/-- **Lüscher's Twisted Background-Field Covariant Exterior Derivative `d_W`, Zariski Tangent 1st
Cohomology, Off-Diagonal Root-Mode Mass Lifting, and Arbitrary-Toron Non-Abelian Plaquette
Linearization**:
1. **Untwisted Reduction**: At trivial background `W = 1`, `twistedToronExteriorDeriv (fun _ => 1) A p =
   discreteExteriorDeriv A p`.
2. **Exact Zariski Tangent 1st Cohomology & `W`-Independent Global `𝕋⁴` Poincaré Inequality**:
   For every background `W : Fin 4 → SUN N` and comb-tree-vanishing 1-form `A`
   (`∀ e, isCombTreeLink e = true → A e = 0`):
   - `(∀ p : Plaquette4D L, twistedToronExteriorDeriv W A p = 0)` **if and only if**
     `A = linearToron1Form (fun μ => A (toronRootLink μ))` **and** the root modes `τ_μ = A (toronRootLink μ)`
     satisfy the Zariski tangent cocycle equation of `(SU(N)⁴)_{comm}` at `W`:
     `∀ μ < ν, (W_μ τ_ν W_μ⁻¹ - τ_ν) = (W_ν τ_μ W_ν⁻¹ - τ_μ)`;
   - Local sheet & global `𝕋⁴` `d_W` Poincaré inequalities hold with constants completely
     independent of `W`:
     `‖A(e) - linearToron1Form τ_A (e)‖_F² ≤ |toronModuliSheetPlaquettes e| ∑_{p ∈ sheet(e)} ‖(d_W A)_p‖_F²`
     and `∑_e ‖A(e) - linearToron1Form τ_A (e)‖_F² ≤ S_tor(L) ∑_p ‖(d_W A)_p‖_F²`.
3. **Explicit Off-Diagonal Root-Mode Mass Lifting (`ker(d_W) ⊊ ker(d)`)**: At the `SU(N)` (`N ≥ 2`)
   Cartan toron background `W_cartan = (cartanDiagSUN hN (π / 2), 1, 1, 1)`, every harmonic 1-form
   candidate `linearToron1Form τ` acquires positive curvature mass on all spatial off-diagonal `(0, 1)`
   and `(1, 0)` root modes at the doubly-wrapping corner plaquettes `p_corner(s)` (`s ∈ {1, 2, 3}`):
   `4 (‖(τ_s)_{0, 1}‖² + ‖(τ_s)_{1, 0}‖²) ≤ ‖(d_{W_cartan} (linearToron1Form τ))_{p_corner(s)}‖_F²`.
4. **Exact Non-Abelian Plaquette Factorization & `W`-Independent Quartic Linearization Around
   Arbitrary Commuting Toron Backgrounds `W ∈ (SU(N)⁴)_{comm}`**: Whenever
   `∀ μ < ν, W μ * W ν = W ν * W μ`, for every configuration `V : GaugeConfig N L` and every
   plaquette `p : Plaquette4D L`, with `A_W(e) := sunSkewProj (V e * (toronFlatConfig W e)⁻¹)`:
   `‖(plaquetteHolonomy V p - I_N) - (d_W A_W)_p‖_F² ≤
     16 ∑_{k : Fin 4} ‖V (plaquetteBoundaryLinks p k) - toronFlatConfig W (plaquetteBoundaryLinks p k)‖_F⁴`
   (holding unconditionally across the entire compact toron moduli space `(SU(N)⁴)_{comm}`, even at
   antipodal / center torons where `‖W_μ - I_N‖_F² = 4 N`). -/
theorem twistedToronExteriorDeriv_cohomology_modeLifting_and_plaquette_linearization
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] :
    (∀ (A : Link4D L → Matrix (Fin N) (Fin N) ℂ) (p : Plaquette4D L),
      twistedToronExteriorDeriv (fun _ => (1 : SUN N)) A p = discreteExteriorDeriv A p) ∧
    (∀ (W : Fin 4 → SUN N) (A : Link4D L → Matrix (Fin N) (Fin N) ℂ),
      (∀ e : Link4D L, isCombTreeLink e = true → A e = 0) →
        ((∀ p : Plaquette4D L, twistedToronExteriorDeriv W A p = 0) ↔
          A = linearToron1Form (fun μ => A (toronRootLink μ)) ∧
          ∀ {μ ν : Fin 4}, μ < ν →
            ((W μ).1 * A (toronRootLink ν) * ((W μ)⁻¹).1 - A (toronRootLink ν)) =
              ((W ν).1 * A (toronRootLink μ) * ((W ν)⁻¹).1 - A (toronRootLink μ))) ∧
        (∀ e : Link4D L,
          frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) ≤
            ((toronModuliSheetPlaquettes e).card : ℝ) *
              ∑ p ∈ toronModuliSheetPlaquettes e,
                frobNormSq (twistedToronExteriorDeriv W A p)) ∧
        (∑ e : Link4D L,
            frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) ≤
          (((4 * ∏ α : Fin 4, L α) *
            ((L 1 + L 2 + L 3) + (L 0 + L 1 + L 2) * (L 0 + L 1 + L 2 + L 3)) : ℕ) : ℝ) *
            ∑ p : Plaquette4D L, frobNormSq (twistedToronExteriorDeriv W A p))) ∧
    (∀ (hN : 2 ≤ N) (τ : Fin 4 → Matrix (Fin N) (Fin N) ℂ) (s : Fin 3),
      let Wc : Fin 4 → SUN N := fun μ => if μ = 0 then cartanDiagSUN hN (Real.pi / 2) else 1
      let xCorner : Site4D L := fun α => ((L α - 1 : ℕ) : ZMod (L α))
      let pCorner : Plaquette4D L := ⟨(xCorner, 0, s.succ), Fin.succ_pos s⟩
      let i0 : Fin N := ⟨0, by omega⟩
      let i1 : Fin N := ⟨1, by omega⟩
      4 * (‖τ s.succ i0 i1‖ ^ 2 + ‖τ s.succ i1 i0‖ ^ 2) ≤
        frobNormSq (twistedToronExteriorDeriv Wc (linearToron1Form τ) pCorner)) ∧
    (∀ (W : Fin 4 → SUN N),
      (∀ {μ ν : Fin 4}, μ < ν → W μ * W ν = W ν * W μ) →
      ∀ (V : GaugeConfig N L) (p : Plaquette4D L),
        frobNormSq
            (((plaquetteHolonomy V p).1 - 1) -
              twistedToronExteriorDeriv W
                (fun e => sunSkewProj (V e * (toronFlatConfig W e)⁻¹)) p) ≤
          16 * ∑ k : Fin 4,
            (frobNormSq
              ((V (plaquetteBoundaryLinks p k)).1 -
                (toronFlatConfig W (plaquetteBoundaryLinks p k)).1)) ^ 2) := by
  refine ⟨fun A p => twistedToronExteriorDeriv_one A p, ?_, ?_, ?_⟩
  · intro W A htree
    have hmaxwell := (discreteMaxwell_hodgeToron_cohomology_and_poincare
      (N := N) (L := L)).2.2 A htree
    have hpt_sheet : ∀ e : Link4D L,
        frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) ≤
          ((toronModuliSheetPlaquettes e).card : ℝ) *
            ∑ p ∈ toronModuliSheetPlaquettes e,
              frobNormSq (twistedToronExteriorDeriv W A p) := by
      intro e
      have heq_sum :
          (∑ p ∈ toronModuliSheetPlaquettes e, frobNormSq (discreteExteriorDeriv A p)) =
            ∑ p ∈ toronModuliSheetPlaquettes e,
              frobNormSq (twistedToronExteriorDeriv W A p) :=
        Finset.sum_congr rfl fun p hp => by
          rw [twistedToronExteriorDeriv_eq_discrete_on_toronModuliSheet W A htree e hp]
      rw [← heq_sum]
      exact hmaxwell.2.1 e
    let Smax : ℕ := (L 1 + L 2 + L 3) + (L 0 + L 1 + L 2) * (L 0 + L 1 + L 2 + L 3)
    have hcard_le_Smax : ∀ e : Link4D L, (toronModuliSheetPlaquettes e).card ≤ Smax := by
      intro e
      rcases e with ⟨x, μ⟩
      have hx0 : (x 0).val ≤ L 0 := le_of_lt (x 0).val_lt
      have hx1 : (x 1).val ≤ L 1 := le_of_lt (x 1).val_lt
      have hx2 : (x 2).val ≤ L 2 := le_of_lt (x 2).val_lt
      have hx3 : (x 3).val ≤ L 3 := le_of_lt (x 3).val_lt
      have hLe : L μ ≤ L 0 + L 1 + L 2 + L 3 := by
        have hcases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
        rcases hcases with rfl | rfl | rfl | rfl <;> omega
      let S_c3 : Finset (Plaquette4D L) :=
        if h3 : μ < 3 then
          (Finset.range (x 3).val).image
            (fun k : ℕ => (⟨(Function.update x 3 (k : ZMod (L 3)), μ, 3), h3⟩ : Plaquette4D L))
        else ∅
      let S_c2 : Finset (Plaquette4D L) :=
        if h2 : μ < 2 then
          (Finset.range (x 2).val).image
            (fun k : ℕ => (⟨(Function.update (Function.update x 3 0) 2 (k : ZMod (L 2)), μ, 2), h2⟩ : Plaquette4D L))
        else ∅
      let S_c1 : Finset (Plaquette4D L) :=
        if h1 : μ < 1 then
          (Finset.range (x 1).val).image
            (fun k : ℕ => (⟨(Function.update (Function.update (Function.update x 3 0) 2 0) 1 (k : ZMod (L 1)), μ, 1), h1⟩ : Plaquette4D L))
        else ∅
      have hc3 : S_c3.card ≤ (x 3).val := by
        dsimp only [S_c3]; split_ifs
        · exact le_trans Finset.card_image_le (by simp)
        · simp
      have hc2 : S_c2.card ≤ (x 2).val := by
        dsimp only [S_c2]; split_ifs
        · exact le_trans Finset.card_image_le (by simp)
        · simp
      have hc1 : S_c1.card ≤ (x 1).val := by
        dsimp only [S_c1]; split_ifs
        · exact le_trans Finset.card_image_le (by simp)
        · simp
      have hcomb_eq : combSheetPlaquettes (x, μ) = (S_c3 ∪ S_c2) ∪ S_c1 := rfl
      have hcomb_card : (combSheetPlaquettes (x, μ)).card ≤ L 1 + L 2 + L 3 := by
        rw [hcomb_eq]
        have hu1 := Finset.card_union_le (S_c3 ∪ S_c2) S_c1
        have hu2 := Finset.card_union_le S_c3 S_c2
        omega
      unfold toronModuliSheetPlaquettes
      dsimp only
      by_cases hwrap : (x μ).val + 1 = L μ
      · simp only [hwrap, ↓reduceIte]
        have hcyl_le : ∀ (α : Fin 4),
            (if hα : α < μ then
              ((Finset.range (x α).val) ×ˢ (Finset.range (L μ))).image
                (fun sk : ℕ × ℕ =>
                  let w0 := Function.update (fun ρ : Fin 4 => if ρ < α then x ρ else 0) α
                    (sk.1 : ZMod (L α))
                  (⟨(Function.update w0 μ (sk.2 : ZMod (L μ)), α, μ), hα⟩ : Plaquette4D L))
             else ∅).card ≤ (x α).val * L μ := by
          intro α; split_ifs
          · exact le_trans Finset.card_image_le (by simp)
          · simp
        have h0 := hcyl_le 0
        have h1 := hcyl_le 1
        have h2 := hcyl_le 2
        have htot_u := le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add hcomb_card
            (le_trans (Finset.card_union_le _ _)
              (Nat.add_le_add (le_trans (Finset.card_union_le _ _) (Nat.add_le_add h0 h1)) h2)))
        dsimp only [Smax]
        calc _ ≤ (L 1 + L 2 + L 3) + ((x 0).val * L μ + (x 1).val * L μ + (x 2).val * L μ) := htot_u
          _ = (L 1 + L 2 + L 3) + ((x 0).val + (x 1).val + (x 2).val) * L μ := by ring
          _ ≤ (L 1 + L 2 + L 3) + (L 0 + L 1 + L 2) * (L 0 + L 1 + L 2 + L 3) :=
              Nat.add_le_add le_rfl (Nat.mul_le_mul (by omega) hLe)
      · simp only [hwrap, ↓reduceIte]
        dsimp only [Smax]
        omega
    have hglob_poincare :
        (∑ e : Link4D L,
          frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e)) ≤
        (((4 * ∏ α : Fin 4, L α) * Smax : ℕ) : ℝ) *
          ∑ p : Plaquette4D L, frobNormSq (twistedToronExteriorDeriv W A p) := by
      have hpt_univ : ∀ e : Link4D L,
          frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) ≤
            (Smax : ℝ) * ∑ p : Plaquette4D L, frobNormSq (twistedToronExteriorDeriv W A p) := by
        intro e
        calc frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e)
            ≤ ((toronModuliSheetPlaquettes e).card : ℝ) *
                ∑ p ∈ toronModuliSheetPlaquettes e,
                  frobNormSq (twistedToronExteriorDeriv W A p) := hpt_sheet e
          _ ≤ (Smax : ℝ) *
                ∑ p : Plaquette4D L, frobNormSq (twistedToronExteriorDeriv W A p) := by
              refine mul_le_mul (by exact_mod_cast hcard_le_Smax e) ?_
                (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) (Nat.cast_nonneg _)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ => frobNormSq_nonneg _
      have hlink_card : Fintype.card (Link4D L) = 4 * ∏ α : Fin 4, L α := by
        simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Fintype.card_fin]
        ring
      calc (∑ e : Link4D L,
              frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e))
          ≤ ∑ _e : Link4D L,
              ((Smax : ℝ) * ∑ p : Plaquette4D L,
                frobNormSq (twistedToronExteriorDeriv W A p)) :=
            Finset.sum_le_sum fun e _ => hpt_univ e
        _ = (((4 * ∏ α : Fin 4, L α) * Smax : ℕ) : ℝ) *
              ∑ p : Plaquette4D L, frobNormSq (twistedToronExteriorDeriv W A p) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hlink_card]
            push_cast; ring
    refine ⟨?_, hpt_sheet, hglob_poincare⟩
    constructor
    · intro hd0
      have hA_eq : A = linearToron1Form (fun μ => A (toronRootLink μ)) := by
        funext e
        have hle := hpt_sheet e
        have hsum0 :
            (∑ p ∈ toronModuliSheetPlaquettes e,
              frobNormSq (twistedToronExteriorDeriv W A p)) = 0 :=
          Finset.sum_eq_zero fun p _ => by
            rw [hd0 p]; simp [frobNormSq]
        rw [hsum0, mul_zero] at hle
        have h0 : frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) = 0 :=
          le_antisymm hle (frobNormSq_nonneg _)
        ext i j
        have hij0 : ‖(A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) i j‖ ^ 2 = 0 := by
          have hle_ij :
              ‖(A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) i j‖ ^ 2 ≤
                frobNormSq (A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) := by
            unfold frobNormSq
            have hcol :
                ‖(A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) i j‖ ^ 2 ≤
                  ∑ b : Fin N,
                    ‖(A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) i b‖ ^ 2 :=
              Finset.single_le_sum
                (f := fun b : Fin N =>
                  ‖(A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) i b‖ ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
            have hrow :
                (∑ b : Fin N,
                  ‖(A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) i b‖ ^ 2) ≤
                ∑ a : Fin N, ∑ b : Fin N,
                  ‖(A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) a b‖ ^ 2 :=
              Finset.single_le_sum
                (f := fun a : Fin N => ∑ b : Fin N,
                  ‖(A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) a b‖ ^ 2)
                (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
            exact le_trans hcol hrow
          rw [h0] at hle_ij
          exact le_antisymm hle_ij (sq_nonneg _)
        have hnorm0 : ‖(A e - linearToron1Form (fun μ => A (toronRootLink μ)) e) i j‖ = 0 :=
          sq_eq_zero_iff.mp hij0
        exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
      refine ⟨hA_eq, fun {μ ν} hμν => ?_⟩
      let xCorner : Site4D L := fun α => ((L α - 1 : ℕ) : ZMod (L α))
      have hxC : ∀ α : Fin 4, (xCorner α).val + 1 = L α := by
        intro α
        have h1 : 1 ≤ L α := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (L α))
        dsimp only [xCorner]
        rw [ZMod.val_natCast_of_lt (by omega)]
        omega
      let pCorner : Plaquette4D L := ⟨(xCorner, μ, ν), hμν⟩
      have hp0 := hd0 pCorner
      rw [hA_eq, twistedToronExteriorDeriv_linearToron1Form] at hp0
      dsimp only [pCorner] at hp0
      simp only [hxC μ, hxC ν, and_self, ↓reduceIte] at hp0
      exact sub_eq_zero.mp hp0
    · rintro ⟨hA_eq, hcocycle⟩ p
      rw [hA_eq, twistedToronExteriorDeriv_linearToron1Form]
      split_ifs with hc
      · rw [hcocycle p.2, sub_self]
      · rfl
  · intro hN τ s Wc xCorner pCorner i0 i1
    have hxC : ∀ α : Fin 4, (xCorner α).val + 1 = L α := by
      intro α
      have h1 : 1 ≤ L α := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (L α))
      dsimp only [xCorner]
      rw [ZMod.val_natCast_of_lt (by omega)]
      omega
    have heval := twistedToronExteriorDeriv_linearToron1Form Wc τ pCorner
    dsimp only [pCorner] at heval
    simp only [hxC 0, hxC s.succ, and_self, ↓reduceIte] at heval
    have hWc0 : Wc 0 = cartanDiagSUN hN (Real.pi / 2) := by dsimp only [Wc]; simp
    have hWcs : Wc s.succ = 1 := by
      dsimp only [Wc]; simp [Fin.succ_ne_zero s]
    rw [heval, hWc0, hWcs]
    simp only [inv_one, OneMemClass.coe_one, Matrix.one_mul, Matrix.mul_one, sub_self, sub_zero]
    exact cartan_pi_div_two_rootMode_massLifting_d2 hN (τ s.succ)
  · intro W hcomm V p
    rcases p with ⟨⟨x, μ, ν⟩, hμν⟩
    have hne : μ ≠ ν := ne_of_lt hμν
    let UW : GaugeConfig N L := toronFlatConfig W
    let Δ : GaugeConfig N L := fun e => V e * (UW e)⁻¹
    let e0 : Link4D L := (x, μ)
    let e1 : Link4D L := (shiftSite x μ, ν)
    let e2 : Link4D L := (shiftSite x ν, μ)
    let e3 : Link4D L := (x, ν)
    let B0 : SUN N := UW e0
    let B3 : SUN N := UW e3
    have hUW1_eq : UW e1 = B3 := by
      simp only [UW, B3, e1, e3, toronFlatConfig, shiftSite, Function.update_of_ne hne.symm]
    have hUW2_eq : UW e2 = B0 := by
      simp only [UW, B0, e2, e0, toronFlatConfig, shiftSite, Function.update_of_ne hne]
    have hB_comm : B0 * B3 = B3 * B0 := by
      dsimp only [B0, B3, UW, e0, e3, toronFlatConfig]
      split_ifs with h1 h2 h2
      · exact hcomm hμν
      · simp
      · simp
      · simp
    let G₀ : SUN N := Δ e0
    let G₁ : SUN N := B0 * Δ e1 * B0⁻¹
    let G₂ : SUN N := B3 * Δ e2 * B3⁻¹
    let G₃ : SUN N := Δ e3
    have hVe0 : V e0 = Δ e0 * B0 := by dsimp only [Δ, B0]; group
    have hVe1 : V e1 = Δ e1 * B3 := by dsimp only [Δ]; rw [hUW1_eq]; group
    have hVe2 : V e2 = Δ e2 * B0 := by dsimp only [Δ]; rw [hUW2_eq]; group
    have hVe3 : V e3 = Δ e3 * B3 := by dsimp only [Δ, B3]; group
    have hplaq_fac : plaquetteHolonomy V ⟨(x, μ, ν), hμν⟩ = G₀ * G₁ * G₂⁻¹ * G₃⁻¹ := by
      change V e0 * V e1 * (V e2)⁻¹ * (V e3)⁻¹ = G₀ * G₁ * G₂⁻¹ * G₃⁻¹
      rw [hVe0, hVe1, hVe2, hVe3]
      dsimp only [G₀, G₁, G₂, G₃]
      have hcomm_conj : B0 * B3 * B0⁻¹ = B3 := by
        rw [hB_comm]; group
      calc (Δ e0 * B0) * (Δ e1 * B3) * (Δ e2 * B0)⁻¹ * (Δ e3 * B3)⁻¹
          = Δ e0 * (B0 * Δ e1 * B0⁻¹) * ((B0 * B3 * B0⁻¹) * (Δ e2)⁻¹ * B3⁻¹) * (Δ e3)⁻¹ := by
              group
        _ = Δ e0 * (B0 * Δ e1 * B0⁻¹) * (B3 * Δ e2 * B3⁻¹)⁻¹ * (Δ e3)⁻¹ := by
              rw [hcomm_conj]; group
    have hskew_eq :
        twistedToronExteriorDeriv W (fun e => sunSkewProj (Δ e)) ⟨(x, μ, ν), hμν⟩ =
          sunSkewProj G₀ + sunSkewProj G₁ - sunSkewProj G₂ - sunSkewProj G₃ := by
      unfold twistedToronExteriorDeriv
      dsimp only [G₀, G₁, G₂, G₃, B0, B3, UW, e0, e1, e2, e3, plaquetteBoundaryLinks]
      rw [sunSkewProj_conj_SUN_d2, sunSkewProj_conj_SUN_d2]
    have hfrob_Δ : ∀ e : Link4D L,
        frobNormSq ((Δ e).1 - 1) = frobNormSq ((V e).1 - (UW e).1) := by
      intro e
      have hu : (UW e).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp (UW e).2).1
      rw [← frobNormSq_mul_unitary_right ((Δ e).1 - 1) hu]
      congr 1
      have hinv : ((UW e)⁻¹).1 * (UW e).1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel (UW e))
      rw [Matrix.sub_mul, Matrix.one_mul]
      change (V e).1 * ((UW e)⁻¹).1 * (UW e).1 - (UW e).1 = _
      rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
    have hfG₀ : frobNormSq (G₀.1 - 1) = frobNormSq ((V e0).1 - (UW e0).1) := hfrob_Δ e0
    have hfG₁ : frobNormSq (G₁.1 - 1) = frobNormSq ((V e1).1 - (UW e1).1) := by
      have hsub : G₁.1 - 1 = B0.1 * ((Δ e1).1 - 1) * (B0⁻¹).1 := by
        have hinv : B0.1 * (B0⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B0)
        change B0.1 * (Δ e1).1 * (B0⁻¹).1 - 1 = _
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hinv]
      rw [hsub, frobNormSq_conj_SUN_d2, hfrob_Δ e1]
    have hfG₂ : frobNormSq (G₂.1 - 1) = frobNormSq ((V e2).1 - (UW e2).1) := by
      have hsub : G₂.1 - 1 = B3.1 * ((Δ e2).1 - 1) * (B3⁻¹).1 := by
        have hinv : B3.1 * (B3⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel B3)
        change B3.1 * (Δ e2).1 * (B3⁻¹).1 - 1 = _
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hinv]
      rw [hsub, frobNormSq_conj_SUN_d2, hfrob_Δ e2]
    have hfG₃ : frobNormSq (G₃.1 - 1) = frobNormSq ((V e3).1 - (UW e3).1) := hfrob_Δ e3
    have h4 := four_link_SUN_linearization_d2 G₀ G₁ G₂ G₃
    rw [← hplaq_fac, ← hskew_eq, hfG₀, hfG₁, hfG₂, hfG₃] at h4
    rw [Fin.sum_univ_four]
    exact h4


/-! ## Section 3: Infinite-Time-Horizon (`L_0`-Uniform) Full Periodic-Time Cylinder and Global
`𝕋⁴` Twisted Toron Balaban Small-Field Quadratic Coercivity -/

/-- Predicate asserting that link `e = (x, μ)` lies inside the full periodic-Euclidean-time
(`x 0 ∈ ZMod (L 0)` completely unrestricted, **including** the periodic temporal wrapping slice
`(x 0).val + 1 = L 0`) spatial-box cylinder `𝕊¹_{L_0} × ∏_{s=1}^3 [0, R_s]`. -/
def isCylinderBoxLink {L : Fin 4 → ℕ} (R : Fin 4 → ℕ) (e : Link4D L) : Prop :=
  (∀ s : Fin 3, (e.1 s.succ).val ≤ R s.succ) ∧
    (∀ s : Fin 3, e.2 = s.succ → (e.1 s.succ).val < R s.succ)

/-- Predicate asserting that all 4 vertices and all 4 boundary links of oriented plaquette
`p = (x, μ, ν)` (`μ < ν`) lie inside the full periodic-Euclidean-time (`x 0 ∈ ZMod (L 0)`
completely unrestricted, **including** temporal-wrapping plaquettes at `(x 0).val + 1 = L 0`)
spatial-box cylinder `𝕊¹_{L_0} × ∏_{s=1}^3 [0, R_s]`. -/
def isCylinderBoxPlaquette {L : Fin 4 → ℕ} (R : Fin 4 → ℕ) (p : Plaquette4D L) : Prop :=
  (∀ s : Fin 3, (p.1.1 s.succ).val ≤ R s.succ) ∧
    (∀ s : Fin 3, p.1.2.1 = s.succ → (p.1.1 s.succ).val < R s.succ) ∧
    (∀ s : Fin 3, p.1.2.2 = s.succ → (p.1.1 s.succ).val < R s.succ)

private theorem toronModuliSheetPlaquettes_eq_combSheet_of_cylinder
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {R : Fin 4 → ℕ} (hRL_sp : ∀ s : Fin 3, R s.succ < L s.succ)
    {e : Link4D L} (he : isCylinderBoxLink R e) :
    toronModuliSheetPlaquettes e = combSheetPlaquettes e := by
  rcases e with ⟨x, μ⟩
  have hcases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
  rcases hcases with rfl | h1 | h2 | h3
  · unfold toronModuliSheetPlaquettes
    dsimp only
    have hn1 : ¬ ((1 : Fin 4) < 0) := by decide
    have hn2 : ¬ ((2 : Fin 4) < 0) := by decide
    by_cases hw : (x 0).val + 1 = L 0
    · simp [hw, hn1, hn2]
    · simp [hw]
  · subst h1
    have hlt_R : (x 1).val < R 1 := he.2 0 rfl
    have hR_L : R 1 < L 1 := hRL_sp 0
    have hnw : (x 1).val + 1 ≠ L 1 := by omega
    unfold toronModuliSheetPlaquettes
    dsimp only
    simp [hnw]
  · subst h2
    have hlt_R : (x 2).val < R 2 := he.2 1 rfl
    have hR_L : R 2 < L 2 := hRL_sp 1
    have hnw : (x 2).val + 1 ≠ L 2 := by omega
    unfold toronModuliSheetPlaquettes
    dsimp only
    simp [hnw]
  · subst h3
    have hlt_R : (x 3).val < R 3 := he.2 2 rfl
    have hR_L : R 3 < L 3 := hRL_sp 2
    have hnw : (x 3).val + 1 ≠ L 3 := by omega
    unfold toronModuliSheetPlaquettes
    dsimp only
    simp [hnw]

private theorem combSheetPlaquettes_card_le_cylinder
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {R : Fin 4 → ℕ} {e : Link4D L} (he : isCylinderBoxLink R e) :
    (combSheetPlaquettes e).card ≤ R 1 + R 2 + R 3 := by
  rcases e with ⟨x, μ⟩
  have hx1 : (x 1).val ≤ R 1 := he.1 0
  have hx2 : (x 2).val ≤ R 2 := he.1 1
  have hx3 : (x 3).val ≤ R 3 := he.1 2
  unfold combSheetPlaquettes
  dsimp only
  let S3 : Finset (Plaquette4D L) :=
    if h3 : μ < 3 then
      (Finset.range (x 3).val).image
        (fun k : ℕ => (⟨(Function.update x 3 (k : ZMod (L 3)), μ, 3), h3⟩ : Plaquette4D L))
    else ∅
  let S2 : Finset (Plaquette4D L) :=
    if h2 : μ < 2 then
      (Finset.range (x 2).val).image
        (fun k : ℕ => (⟨(Function.update (Function.update x 3 0) 2 (k : ZMod (L 2)), μ, 2), h2⟩ : Plaquette4D L))
    else ∅
  let S1 : Finset (Plaquette4D L) :=
    if h1 : μ < 1 then
      (Finset.range (x 1).val).image
        (fun k : ℕ => (⟨(Function.update (Function.update (Function.update x 3 0) 2 0) 1 (k : ZMod (L 1)), μ, 1), h1⟩ : Plaquette4D L))
    else ∅
  have hc3 : S3.card ≤ (x 3).val := by
    dsimp only [S3]; split_ifs
    · exact le_trans Finset.card_image_le (by simp)
    · simp
  have hc2 : S2.card ≤ (x 2).val := by
    dsimp only [S2]; split_ifs
    · exact le_trans Finset.card_image_le (by simp)
    · simp
  have hc1 : S1.card ≤ (x 1).val := by
    dsimp only [S1]; split_ifs
    · exact le_trans Finset.card_image_le (by simp)
    · simp
  have hu1 := Finset.card_union_le (S3 ∪ S2) S1
  have hu2 := Finset.card_union_le S3 S2
  change ((S3 ∪ S2) ∪ S1).card ≤ R 1 + R 2 + R 3
  omega

private theorem combSheetPlaquettes_time_and_first_dir_d3
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (e : Link4D L) {p : Plaquette4D L} (hp : p ∈ combSheetPlaquettes e) :
    p.1.1 0 = e.1 0 ∧ p.1.2.1 = e.2 := by
  rcases e with ⟨x, μ⟩
  unfold combSheetPlaquettes at hp
  dsimp only at hp
  have h03 : (0 : Fin 4) ≠ 3 := by decide
  have h02 : (0 : Fin 4) ≠ 2 := by decide
  have h01 : (0 : Fin 4) ≠ 1 := by decide
  rcases Finset.mem_union.mp hp with hp32 | hp1
  · rcases Finset.mem_union.mp hp32 with hp3 | hp2
    · split_ifs at hp3 with h3
      · rcases Finset.mem_image.mp hp3 with ⟨k, _, rfl⟩
        dsimp only
        exact ⟨Function.update_of_ne h03 _ _, rfl⟩
      · exact (Finset.notMem_empty p hp3).elim
    · split_ifs at hp2 with h2
      · rcases Finset.mem_image.mp hp2 with ⟨k, _, rfl⟩
        dsimp only
        refine ⟨?_, rfl⟩
        rw [Function.update_of_ne h02, Function.update_of_ne h03]
      · exact (Finset.notMem_empty p hp2).elim
  · split_ifs at hp1 with h1
    · rcases Finset.mem_image.mp hp1 with ⟨k, _, rfl⟩
      dsimp only
      refine ⟨?_, rfl⟩
      rw [Function.update_of_ne h01, Function.update_of_ne h02, Function.update_of_ne h03]
    · exact (Finset.notMem_empty p hp1).elim

private theorem combSheetPlaquettes_subset_cylinder
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {R : Fin 4 → ℕ} {e : Link4D L} (he : isCylinderBoxLink R e)
    {p : Plaquette4D L} (hp : p ∈ combSheetPlaquettes e) :
    isCylinderBoxPlaquette R p := by
  have hstage :
      ∀ (z : Site4D L) {μ : Fin 4} (t : Fin 3) (hμ : μ < t.succ)
        (hz_le : ∀ s : Fin 3, (z s.succ).val ≤ R s.succ)
        (hz_μ : ∀ s : Fin 3, μ = s.succ → (z s.succ).val < R s.succ)
        {k : ℕ} (hk : k < (z t.succ).val),
        isCylinderBoxPlaquette R
          ⟨(Function.update z t.succ (k : ZMod (L t.succ)), μ, t.succ), hμ⟩ := by
    intro z μ t hμ hz_le hz_μ k hk
    have hk_lt_L : k < L t.succ := lt_trans hk (z t.succ).val_lt
    have hk_lt_R : k < R t.succ := lt_of_lt_of_le hk (hz_le t)
    refine ⟨fun s => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · dsimp only
      by_cases hst : s = t
      · subst hst
        rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt_L]
        exact le_of_lt hk_lt_R
      · have hne : s.succ ≠ t.succ := fun h => hst (Fin.succ_inj.mp h)
        rw [Function.update_of_ne hne]
        exact hz_le s
    · dsimp only at hs ⊢
      have hne : s.succ ≠ t.succ := by
        rw [← hs]; exact ne_of_lt hμ
      rw [Function.update_of_ne hne]
      exact hz_μ s hs
    · dsimp only at hs ⊢
      have hst : s = t := Fin.succ_inj.mp hs.symm
      subst hst
      rw [Function.update_self, ZMod.val_natCast_of_lt hk_lt_L]
      exact hk_lt_R
  rcases e with ⟨x, μ⟩
  unfold combSheetPlaquettes at hp
  dsimp only at hp
  let x2 : Site4D L := Function.update x 3 0
  let x1 : Site4D L := Function.update x2 2 0
  have hx2_le : ∀ s : Fin 3, (x2 s.succ).val ≤ R s.succ := by
    intro s; dsimp only [x2]
    by_cases hs : s.succ = 3
    · rw [hs, Function.update_self, ZMod.val_zero]; exact Nat.zero_le _
    · rw [Function.update_of_ne hs]; exact he.1 s
  have hx1_le : ∀ s : Fin 3, (x1 s.succ).val ≤ R s.succ := by
    intro s; dsimp only [x1]
    by_cases hs : s.succ = 2
    · rw [hs, Function.update_self, ZMod.val_zero]; exact Nat.zero_le _
    · rw [Function.update_of_ne hs]; exact hx2_le s
  rcases Finset.mem_union.mp hp with hp32 | hp1
  · rcases Finset.mem_union.mp hp32 with hp3 | hp2
    · split_ifs at hp3 with h3
      · rcases Finset.mem_image.mp hp3 with ⟨k, hk, rfl⟩
        exact hstage x 2 h3 he.1 he.2 (Finset.mem_range.mp hk)
      · exact (Finset.notMem_empty p hp3).elim
    · split_ifs at hp2 with h2
      · rcases Finset.mem_image.mp hp2 with ⟨k, hk, rfl⟩
        have hx2_μ : ∀ s : Fin 3, μ = s.succ → (x2 s.succ).val < R s.succ := by
          intro s hs
          have hne3 : s.succ ≠ 3 := by rw [← hs]; exact ne_of_lt (lt_trans h2 (by decide))
          dsimp only [x2]; rw [Function.update_of_ne hne3]; exact he.2 s hs
        have hk_lt : k < (x2 2).val := by
          dsimp only [x2]; rw [Function.update_of_ne (by decide)]
          exact Finset.mem_range.mp hk
        exact hstage x2 1 h2 hx2_le hx2_μ hk_lt
      · exact (Finset.notMem_empty p hp2).elim
  · split_ifs at hp1 with h1
    · rcases Finset.mem_image.mp hp1 with ⟨k, hk, rfl⟩
      have hx1_μ : ∀ s : Fin 3, μ = s.succ → (x1 s.succ).val < R s.succ := by
        intro s hs
        have hfalse : ¬ (s.succ < (1 : Fin 4)) := by fin_cases s <;> decide
        rw [hs] at h1
        exact (hfalse h1).elim
      have hk_lt : k < (x1 1).val := by
        dsimp only [x1, x2]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        exact Finset.mem_range.mp hk
      exact hstage x1 0 h1 hx1_le hx1_μ hk_lt
    · exact (Finset.notMem_empty p hp1).elim

private theorem plaquetteBoundaryLinks_mem_cylinder
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {R : Fin 4 → ℕ} (hRL_sp : ∀ s : Fin 3, R s.succ < L s.succ)
    {p : Plaquette4D L} (hp : isCylinderBoxPlaquette R p) (k : Fin 4) :
    isCylinderBoxLink R (plaquetteBoundaryLinks p k) := by
  rcases p with ⟨⟨y, α, γ⟩, hαγ⟩
  dsimp only at hαγ
  have hne_αγ : α ≠ γ := ne_of_lt hαγ
  have hshift_le :
      ∀ {σ : Fin 4}, (∀ s : Fin 3, σ = s.succ → (y s.succ).val < R s.succ) →
        ∀ s : Fin 3, ((shiftSite y σ) s.succ).val ≤ R s.succ := by
    intro σ hσ s
    unfold shiftSite
    by_cases hs : s.succ = σ
    · rw [hs, Function.update_self]
      have hlt_R : (y s.succ).val < R s.succ := hσ s hs.symm
      have hlt_L : (y s.succ).val + 1 < L s.succ := lt_of_le_of_lt (Nat.succ_le_of_lt hlt_R) (hRL_sp s)
      rw [← hs]
      have hz : y s.succ + 1 = (((y s.succ).val + 1 : ℕ) : ZMod (L s.succ)) := by
        rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
      rw [hz, ZMod.val_natCast_of_lt hlt_L]
      omega
    · rw [Function.update_of_ne hs]
      exact hp.1 s
  fin_cases k
  · exact ⟨hp.1, hp.2.1⟩
  · refine ⟨hshift_le hp.2.1, fun s hs => ?_⟩
    dsimp only [plaquetteBoundaryLinks, shiftSite] at hs ⊢
    rw [← hs, Function.update_of_ne hne_αγ.symm]
    rw [hs]
    exact hp.2.2 s hs
  · refine ⟨hshift_le hp.2.2, fun s hs => ?_⟩
    dsimp only [plaquetteBoundaryLinks, shiftSite] at hs ⊢
    rw [← hs, Function.update_of_ne hne_αγ]
    rw [hs]
    exact hp.2.1 s hs
  · exact ⟨hp.1, hp.2.2⟩

private theorem balaban_quadratic_absorption_d3
    (S_links S_def C N_r ε : ℝ)
    (hS_nn : 0 ≤ S_links) (hCε : 768 * C * ε ≤ 1)
    (hineq : (3 / 4 : ℝ) * S_links ≤ C * (4 * N_r * S_def + 32 * ε * (6 * S_links))) :
    S_links ≤ 8 * N_r * C * S_def := by
  have h192 : (192 * C * ε) * S_links ≤ (1 / 4 : ℝ) * S_links := by
    refine mul_le_mul_of_nonneg_right ?_ hS_nn
    linarith only [hCε]
  linarith

private theorem frobNormSq_le_two_mul_add_sub_d3 {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq X ≤ 2 * frobNormSq Y + 2 * frobNormSq (Y - X) := by
  unfold frobNormSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have heq : X i j = Y i j - (Y - X) i j := by dsimp; ring
  have htri : ‖X i j‖ ≤ ‖Y i j‖ + ‖(Y - X) i j‖ := by
    rw [heq]; exact norm_sub_le (Y i j) ((Y - X) i j)
  have hnn : 0 ≤ ‖X i j‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖Y i j‖ - ‖(Y - X) i j‖)]

private theorem sunSkewProj_one_d3 {N : ℕ} : sunSkewProj (1 : SUN N) = 0 := by
  unfold sunSkewProj
  simp

private theorem periodicCylinder_twistedPoincare_d3
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (R : Fin 4 → ℕ)
    [DecidablePred (isCylinderBoxLink (L := L) R)]
    [DecidablePred (isCylinderBoxPlaquette (L := L) R)]
    (hRL_sp : ∀ s : Fin 3, R s.succ < L s.succ) :
    let cylLinks : Finset (Link4D L) := Finset.univ.filter (isCylinderBoxLink R)
    let cylPlaqs : Finset (Plaquette4D L) := Finset.univ.filter (isCylinderBoxPlaquette R)
    let C_sp : ℝ := (((R 1 + R 2 + R 3) * (R 1 + 1) * (R 2 + 1) * (R 3 + 1) : ℕ) : ℝ)
    ∀ (W : Fin 4 → SUN N) (A : Link4D L → Matrix (Fin N) (Fin N) ℂ),
      (∀ e : Link4D L, isCombTreeLink e = true → A e = 0) →
      A (toronRootLink 0) = 0 →
        (∑ e ∈ cylLinks, frobNormSq (A e) ≤
          C_sp * ∑ p ∈ cylPlaqs, frobNormSq (twistedToronExteriorDeriv W A p)) ∧
        ((∀ p ∈ cylPlaqs, twistedToronExteriorDeriv W A p = 0) →
          ∀ e ∈ cylLinks, A e = 0) := by
    classical
    intro cylLinks cylPlaqs C_sp W A htree hA0
    have hpt_cyl : ∀ e ∈ cylLinks,
        frobNormSq (A e) ≤
          ((R 1 + R 2 + R 3 : ℕ) : ℝ) *
            ∑ p ∈ combSheetPlaquettes e, frobNormSq (twistedToronExteriorDeriv W A p) := by
      intro e he
      have he_cyl : isCylinderBoxLink R e := (Finset.mem_filter.mp he).2
      have hlin0 : linearToron1Form (fun μ => A (toronRootLink μ)) e = 0 := by
        unfold linearToron1Form
        rcases e with ⟨x, μ⟩
        have hcases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
        dsimp only at he_cyl ⊢
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [hA0]; split_ifs <;> rfl
        · have hlt_R : (x 1).val < R 1 := he_cyl.2 0 rfl
          have hR_L : R 1 < L 1 := hRL_sp 0
          have hnw : (x 1).val + 1 ≠ L 1 := by omega
          simp [hnw]
        · have hlt_R : (x 2).val < R 2 := he_cyl.2 1 rfl
          have hR_L : R 2 < L 2 := hRL_sp 1
          have hnw : (x 2).val + 1 ≠ L 2 := by omega
          simp [hnw]
        · have hlt_R : (x 3).val < R 3 := he_cyl.2 2 rfl
          have hR_L : R 3 < L 3 := hRL_sp 2
          have hnw : (x 3).val + 1 ≠ L 3 := by omega
          simp [hnw]
      have hbase := ((twistedToronExteriorDeriv_cohomology_modeLifting_and_plaquette_linearization
        (N := N) (L := L)).2.1 W A htree).2.1 e
      rw [hlin0, sub_zero, toronModuliSheetPlaquettes_eq_combSheet_of_cylinder hRL_sp he_cyl]
        at hbase
      exact le_trans hbase
        (mul_le_mul_of_nonneg_right
          (by exact_mod_cast combSheetPlaquettes_card_le_cylinder he_cyl)
          (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _))
    have hfib_le : ∀ p ∈ cylPlaqs,
        ((cylLinks.filter (fun e => p ∈ combSheetPlaquettes e)).card : ℝ) ≤
          (((R 1 + 1) * (R 2 + 1) * (R 3 + 1) : ℕ) : ℝ) := by
      intro p _
      let fib := cylLinks.filter (fun e => p ∈ combSheetPlaquettes e)
      let grid : Finset (ℕ × ℕ × ℕ) :=
        (Finset.range (R 1 + 1)) ×ˢ ((Finset.range (R 2 + 1)) ×ˢ (Finset.range (R 3 + 1)))
      let φ : Link4D L → ℕ × ℕ × ℕ := fun e => ((e.1 1).val, (e.1 2).val, (e.1 3).val)
      have hmaps : ∀ e ∈ fib, φ e ∈ grid := by
        intro e he
        have he_cyl : isCylinderBoxLink R e :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
        simp only [grid, φ, Finset.mem_product, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le (he_cyl.1 0), Nat.lt_succ_of_le (he_cyl.1 1),
          Nat.lt_succ_of_le (he_cyl.1 2)⟩
      have hinj : Set.InjOn φ ↑fib := by
        intro e₁ he₁ e₂ he₂ hφ
        rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
        rcases combSheetPlaquettes_time_and_first_dir_d3 e₁ he₁.2 with ⟨ht₁, hdir₁⟩
        rcases combSheetPlaquettes_time_and_first_dir_d3 e₂ he₂.2 with ⟨ht₂, hdir₂⟩
        have hv1 : (e₁.1 1).val = (e₂.1 1).val := congrArg Prod.fst hφ
        have hv2 : (e₁.1 2).val = (e₂.1 2).val := congrArg (Prod.fst ∘ Prod.snd) hφ
        have hv3 : (e₁.1 3).val = (e₂.1 3).val := congrArg (Prod.snd ∘ Prod.snd) hφ
        refine Prod.ext ?_ (hdir₁.symm.trans hdir₂)
        ext α
        have hcases : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
        rcases hcases with rfl | rfl | rfl | rfl
        · exact ht₁.symm.trans ht₂
        · exact ZMod.val_injective _ hv1
        · exact ZMod.val_injective _ hv2
        · exact ZMod.val_injective _ hv3
      have hsub : fib.image φ ⊆ grid := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
        exact hmaps e he
      have hcard_nat : fib.card ≤ (R 1 + 1) * (R 2 + 1) * (R 3 + 1) := by
        calc fib.card = (fib.image φ).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ grid.card := Finset.card_le_card hsub
          _ = (R 1 + 1) * (R 2 + 1) * (R 3 + 1) := by
              simp only [grid, Finset.card_product, Finset.card_range]; ring
      exact_mod_cast hcard_nat
    have hdouble :
        (∑ e ∈ cylLinks, ∑ p ∈ combSheetPlaquettes e,
          frobNormSq (twistedToronExteriorDeriv W A p)) ≤
        (((R 1 + 1) * (R 2 + 1) * (R 3 + 1) : ℕ) : ℝ) *
          ∑ p ∈ cylPlaqs, frobNormSq (twistedToronExteriorDeriv W A p) := by
      have hsub_all : ∀ e ∈ cylLinks, combSheetPlaquettes e ⊆ cylPlaqs := by
        intro e he p hp
        have he_cyl : isCylinderBoxLink R e := (Finset.mem_filter.mp he).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ p, combSheetPlaquettes_subset_cylinder he_cyl hp⟩
      have hswap :
          (∑ e ∈ cylLinks, ∑ p ∈ combSheetPlaquettes e,
            frobNormSq (twistedToronExteriorDeriv W A p)) =
          ∑ p ∈ cylPlaqs,
            ((cylLinks.filter (fun e => p ∈ combSheetPlaquettes e)).card : ℝ) *
              frobNormSq (twistedToronExteriorDeriv W A p) := by
        calc (∑ e ∈ cylLinks, ∑ p ∈ combSheetPlaquettes e,
                frobNormSq (twistedToronExteriorDeriv W A p))
            = ∑ e ∈ cylLinks, ∑ p ∈ cylPlaqs,
                (if p ∈ combSheetPlaquettes e then
                  frobNormSq (twistedToronExteriorDeriv W A p)
                 else 0) := by
              refine Finset.sum_congr rfl fun e he => ?_
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hsub_all e he)]
          _ = ∑ p ∈ cylPlaqs, ∑ e ∈ cylLinks,
                (if p ∈ combSheetPlaquettes e then
                  frobNormSq (twistedToronExteriorDeriv W A p)
                 else 0) := Finset.sum_comm
          _ = ∑ p ∈ cylPlaqs,
                ((cylLinks.filter (fun e => p ∈ combSheetPlaquettes e)).card : ℝ) *
                  frobNormSq (twistedToronExteriorDeriv W A p) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap, Finset.mul_sum]
      exact Finset.sum_le_sum fun p hp =>
        mul_le_mul_of_nonneg_right (hfib_le p hp) (frobNormSq_nonneg _)
    have hpoincare :
        (∑ e ∈ cylLinks, frobNormSq (A e)) ≤
          C_sp * ∑ p ∈ cylPlaqs, frobNormSq (twistedToronExteriorDeriv W A p) := by
      calc (∑ e ∈ cylLinks, frobNormSq (A e))
          ≤ ∑ e ∈ cylLinks,
              (((R 1 + R 2 + R 3 : ℕ) : ℝ) *
                ∑ p ∈ combSheetPlaquettes e, frobNormSq (twistedToronExteriorDeriv W A p)) :=
            Finset.sum_le_sum hpt_cyl
        _ = ((R 1 + R 2 + R 3 : ℕ) : ℝ) *
              ∑ e ∈ cylLinks, ∑ p ∈ combSheetPlaquettes e,
                frobNormSq (twistedToronExteriorDeriv W A p) := by
            rw [← Finset.mul_sum]
        _ ≤ ((R 1 + R 2 + R 3 : ℕ) : ℝ) *
              ((((R 1 + 1) * (R 2 + 1) * (R 3 + 1) : ℕ) : ℝ) *
                ∑ p ∈ cylPlaqs, frobNormSq (twistedToronExteriorDeriv W A p)) :=
            mul_le_mul_of_nonneg_left hdouble (Nat.cast_nonneg _)
        _ = C_sp * ∑ p ∈ cylPlaqs, frobNormSq (twistedToronExteriorDeriv W A p) := by
            dsimp only [C_sp]; push_cast; ring
    refine ⟨hpoincare, fun hd0 e he => ?_⟩
    have hs0 : (∑ p ∈ cylPlaqs, frobNormSq (twistedToronExteriorDeriv W A p)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [hd0 p hp]; unfold frobNormSq; simp
    have he_le : frobNormSq (A e) ≤ ∑ e' ∈ cylLinks, frobNormSq (A e') :=
      Finset.single_le_sum (f := fun e' => frobNormSq (A e'))
        (fun e' _ => frobNormSq_nonneg _) he
    have htot := hpoincare
    rw [hs0, mul_zero] at htot
    have h0 : frobNormSq (A e) = 0 := le_antisymm (le_trans he_le htot) (frobNormSq_nonneg _)
    ext i j
    have hij0 : ‖A e i j‖ ^ 2 = 0 := by
      have hle_ij : ‖A e i j‖ ^ 2 ≤ frobNormSq (A e) := by
        unfold frobNormSq
        exact le_trans
          (Finset.single_le_sum (f := fun b : Fin N => ‖A e i b‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
          (Finset.single_le_sum (f := fun a : Fin N => ∑ b : Fin N, ‖A e a b‖ ^ 2)
            (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      rw [h0] at hle_ij
      exact le_antisymm hle_ij (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij0)

private theorem periodicCylinder_nonAbelian_coercivity_d3
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (hL2 : ∀ α : Fin 4, 2 ≤ L α)
    (R : Fin 4 → ℕ)
    [DecidablePred (isCylinderBoxLink (L := L) R)]
    [DecidablePred (isCylinderBoxPlaquette (L := L) R)]
    (hRL_sp : ∀ s : Fin 3, R s.succ < L s.succ) :
    let cylLinks : Finset (Link4D L) := Finset.univ.filter (isCylinderBoxLink R)
    let cylPlaqs : Finset (Plaquette4D L) := Finset.univ.filter (isCylinderBoxPlaquette R)
    let C_sp : ℝ := (((R 1 + R 2 + R 3) * (R 1 + 1) * (R 2 + 1) * (R 3 + 1) : ℕ) : ℝ)
    1 ≤ N → ∀ (U : GaugeConfig N L) {ε : ℝ},
      0 ≤ ε → ε ≤ 1 → 768 * C_sp * ε ≤ 1 →
      (∀ e ∈ cylLinks, frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) ≤ ε) →
        (∑ e ∈ cylLinks, frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1)) ≤
          8 * (N : ℝ) * C_sp *
            ∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) ∧
        (∀ {β : ℝ}, 0 < β →
          (∑ e ∈ cylLinks, frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1)) ≤
            ((8 * (N : ℝ) * C_sp) / β) * wilsonAction β U) := by
    classical
    intro cylLinks cylPlaqs C_sp hN1 U ε hε0 hε1 hCε hsmall
    let V : GaugeConfig N L := combGaugeFix U
    let Wt : Fin 4 → SUN N := fun μ => if μ = 0 then combToronModes U 0 else 1
    have hWt_comm : ∀ {μ ν : Fin 4}, μ < ν → Wt μ * Wt ν = Wt ν * Wt μ := by
      intro μ ν hμν
      have hν_ne : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hμν)
      have hWtν : Wt ν = 1 := by dsimp only [Wt]; simp [hν_ne]
      rw [hWtν, mul_one, one_mul]
    let UWt : GaugeConfig N L := toronFlatConfig Wt
    have hUWt_eq_proj_on_cyl : ∀ e ∈ cylLinks, UWt e = combToronProjection U e := by
      intro e he
      have he_cyl : isCylinderBoxLink R e := (Finset.mem_filter.mp he).2
      rcases e with ⟨x, μ⟩
      have hcases : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
      rcases hcases with rfl | rfl | rfl | rfl
      · dsimp only [UWt, Wt, combToronProjection, toronFlatConfig]
        simp
      · have hlt_R : (x 1).val < R 1 := he_cyl.2 0 rfl
        have hR_L : R 1 < L 1 := hRL_sp 0
        have hnw : (x 1).val + 1 ≠ L 1 := by omega
        dsimp only [UWt, combToronProjection, toronFlatConfig]; simp [hnw]
      · have hlt_R : (x 2).val < R 2 := he_cyl.2 1 rfl
        have hR_L : R 2 < L 2 := hRL_sp 1
        have hnw : (x 2).val + 1 ≠ L 2 := by omega
        dsimp only [UWt, combToronProjection, toronFlatConfig]; simp [hnw]
      · have hlt_R : (x 3).val < R 3 := he_cyl.2 2 rfl
        have hR_L : R 3 < L 3 := hRL_sp 2
        have hnw : (x 3).val + 1 ≠ L 3 := by omega
        dsimp only [UWt, combToronProjection, toronFlatConfig]; simp [hnw]
    let Δ : GaugeConfig N L := fun e => V e * (UWt e)⁻¹
    let A : Link4D L → Matrix (Fin N) (Fin N) ℂ := fun e => sunSkewProj (Δ e)
    have hAtree : ∀ e : Link4D L, isCombTreeLink e = true → A e = 0 := by
      intro e he
      have hV1 : V e = 1 := (combGaugeFix_properties U).2.2.2.1 e he
      have hnw : (e.1 e.2).val + 1 ≠ L e.2 := ne_of_lt ((isCombTreeLink_iff e).mp he).1
      have hUW1 : UWt e = 1 := by dsimp only [UWt, toronFlatConfig]; simp [hnw]
      dsimp only [A, Δ]
      rw [hV1, hUW1, inv_one, mul_one, sunSkewProj_one_d3]
    have hA_root0 : A (toronRootLink 0) = 0 := by
      have hw0 : ((toronRootLink (L := L) 0).1 0).val + 1 = L 0 := by
        have h1 : 1 ≤ L 0 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (L 0))
        unfold toronRootLink; dsimp only
        rw [Function.update_self, ZMod.val_natCast_of_lt (by omega)]; omega
      have hUW_root : UWt (toronRootLink 0) = combToronModes U 0 := by
        dsimp only [UWt, Wt, toronFlatConfig]
        have hd0 : (toronRootLink (L := L) 0).2 = 0 := rfl
        rw [hd0]; simp [hw0]
      have hV_root : V (toronRootLink 0) = combToronModes U 0 := rfl
      dsimp only [A, Δ]
      rw [hV_root, hUW_root, mul_inv_cancel, sunSkewProj_one_d3]
    have hfrob_Δ : ∀ e : Link4D L,
        frobNormSq ((Δ e).1 - 1) = frobNormSq ((V e).1 - (UWt e).1) := by
      intro e
      have hu : (UWt e).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp (UWt e).2).1
      rw [← frobNormSq_mul_unitary_right ((Δ e).1 - 1) hu]
      congr 1
      have hinv : ((UWt e)⁻¹).1 * (UWt e).1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel (UWt e))
      rw [Matrix.sub_mul, Matrix.one_mul]
      change (V e).1 * ((UWt e)⁻¹).1 * (UWt e).1 - (UWt e).1 = _
      rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
    have hpyth := fun W0 : SUN N =>
      unitary_skewHermitian_pythagoras_and_plaquette_linearization.1 W0
    have hlink_lb : ∀ e ∈ cylLinks,
        (3 / 4 : ℝ) * frobNormSq ((V e).1 - (UWt e).1) ≤ frobNormSq (A e) := by
      intro e he
      rcases hpyth (Δ e) with ⟨_, hdecomp, hrem⟩
      rw [hfrob_Δ e] at hdecomp hrem
      have hfe_le1 : frobNormSq ((V e).1 - (UWt e).1) ≤ 1 := by
        rw [hUWt_eq_proj_on_cyl e he]
        exact le_trans (hsmall e he) hε1
      have hsq_le : (frobNormSq ((V e).1 - (UWt e).1)) ^ 2 ≤ frobNormSq ((V e).1 - (UWt e).1) := by
        nlinarith [frobNormSq_nonneg ((V e).1 - (UWt e).1)]
      dsimp only [A]
      linarith
    have hplaq_U : ∀ p : Plaquette4D L,
        frobNormSq ((plaquetteHolonomy V p).1 - 1) =
          frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
      (combGaugeFix_properties U).2.2.1
    have hplin := (twistedToronExteriorDeriv_cohomology_modeLifting_and_plaquette_linearization
      (N := N) (L := L)).2.2.2 Wt hWt_comm V
    have hplaq_ub : ∀ p ∈ cylPlaqs,
        frobNormSq (twistedToronExteriorDeriv Wt A p) ≤
          4 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) +
            32 * ε * ∑ k : Fin 4,
              frobNormSq
                ((V (plaquetteBoundaryLinks p k)).1 -
                  (UWt (plaquetteBoundaryLinks p k)).1) := by
      intro p hp
      have hp_cyl : isCylinderBoxPlaquette R p := (Finset.mem_filter.mp hp).2
      have h2 := frobNormSq_le_two_mul_add_sub_d3
        (twistedToronExteriorDeriv Wt A p) ((plaquetteHolonomy V p).1 - 1)
      rw [hplaq_U p] at h2
      have hdef := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
      have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
      have hfrob_def : frobNormSq ((plaquetteHolonomy U p).1 - 1) =
          2 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        linarith [(div_eq_iff h2N).mp hdef.symm]
      have hrem_p := hplin p
      have hsum_eps :
          (∑ k : Fin 4,
            (frobNormSq
              ((V (plaquetteBoundaryLinks p k)).1 -
                (UWt (plaquetteBoundaryLinks p k)).1)) ^ 2) ≤
          ε * ∑ k : Fin 4,
            frobNormSq
              ((V (plaquetteBoundaryLinks p k)).1 -
                (UWt (plaquetteBoundaryLinks p k)).1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hmem_k : plaquetteBoundaryLinks p k ∈ cylLinks :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, plaquetteBoundaryLinks_mem_cylinder hRL_sp hp_cyl k⟩
        have hk_le :
            frobNormSq
              ((V (plaquetteBoundaryLinks p k)).1 -
                (UWt (plaquetteBoundaryLinks p k)).1) ≤ ε := by
          rw [hUWt_eq_proj_on_cyl _ hmem_k]
          exact hsmall _ hmem_k
        nlinarith [frobNormSq_nonneg
          ((V (plaquetteBoundaryLinks p k)).1 - (UWt (plaquetteBoundaryLinks p k)).1)]
      linarith
    have hinc_sum :
        (∑ p ∈ cylPlaqs, ∑ k : Fin 4,
          frobNormSq
            ((V (plaquetteBoundaryLinks p k)).1 -
              (UWt (plaquetteBoundaryLinks p k)).1)) ≤
        6 * ∑ e ∈ cylLinks, frobNormSq ((V e).1 - (UWt e).1) := by
      let f : Link4D L → ℝ := fun e => frobNormSq ((V e).1 - (UWt e).1)
      have hf_nn : ∀ e : Link4D L, 0 ≤ f e := fun _ => frobNormSq_nonneg _
      have hbnd_eq : ∀ p : Plaquette4D L,
          (∑ k : Fin 4, f (plaquetteBoundaryLinks p k)) = ∑ e ∈ boundaryFinset p, f e := by
        intro p
        unfold boundaryFinset
        rw [Finset.sum_image (fun i _ j _ hij => plaquetteBoundaryLinks_injective hL2 p hij)]
      have hbnd_sub : ∀ p ∈ cylPlaqs, boundaryFinset p ⊆ cylLinks := by
        intro p hp e he
        have hp_cyl : isCylinderBoxPlaquette R p := (Finset.mem_filter.mp hp).2
        unfold boundaryFinset at he
        rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, plaquetteBoundaryLinks_mem_cylinder hRL_sp hp_cyl k⟩
      calc (∑ p ∈ cylPlaqs, ∑ k : Fin 4, f (plaquetteBoundaryLinks p k))
          = ∑ p ∈ cylPlaqs, ∑ e ∈ boundaryFinset p, f e :=
            Finset.sum_congr rfl fun p _ => hbnd_eq p
        _ = ∑ p ∈ cylPlaqs, ∑ e ∈ cylLinks, (if e ∈ boundaryFinset p then f e else 0) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hbnd_sub p hp)]
        _ = ∑ e ∈ cylLinks, ∑ p ∈ cylPlaqs, (if e ∈ boundaryFinset p then f e else 0) :=
            Finset.sum_comm
        _ = ∑ e ∈ cylLinks,
              ((cylPlaqs.filter (fun p => e ∈ boundaryFinset p)).card : ℝ) * f e := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ cylLinks, (6 : ℝ) * f e := by
            refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ?_ (hf_nn e)
            have hsub_inc :
                cylPlaqs.filter (fun p => e ∈ boundaryFinset p) ⊆ incidentPlaquettes e := by
              intro p hp
              rw [Finset.mem_filter] at hp
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.2⟩
            have hc6 : (cylPlaqs.filter (fun p => e ∈ boundaryFinset p)).card ≤ 6 :=
              le_trans (Finset.card_le_card hsub_inc) (card_incidentPlaquettes_le_six e)
            exact_mod_cast hc6
        _ = 6 * ∑ e ∈ cylLinks, f e := by rw [← Finset.mul_sum]
    have h1 :
        (3 / 4 : ℝ) * (∑ e ∈ cylLinks, frobNormSq ((V e).1 - (UWt e).1)) ≤
          ∑ e ∈ cylLinks, frobNormSq (A e) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hlink_lb
    have h2 :
        (∑ e ∈ cylLinks, frobNormSq (A e)) ≤
          C_sp * ∑ p ∈ cylPlaqs, frobNormSq (twistedToronExteriorDeriv Wt A p) :=
      (periodicCylinder_twistedPoincare_d3 R hRL_sp Wt A hAtree hA_root0).1
    have h3 :
        (∑ p ∈ cylPlaqs, frobNormSq (twistedToronExteriorDeriv Wt A p)) ≤
          4 * (N : ℝ) * (∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) +
            32 * ε * (6 * ∑ e ∈ cylLinks, frobNormSq ((V e).1 - (UWt e).1)) := by
      calc (∑ p ∈ cylPlaqs, frobNormSq (twistedToronExteriorDeriv Wt A p))
          ≤ ∑ p ∈ cylPlaqs,
              (4 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) +
                32 * ε * ∑ k : Fin 4,
                  frobNormSq
                    ((V (plaquetteBoundaryLinks p k)).1 -
                      (UWt (plaquetteBoundaryLinks p k)).1)) :=
            Finset.sum_le_sum hplaq_ub
        _ = 4 * (N : ℝ) * (∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) +
              32 * ε * ∑ p ∈ cylPlaqs, ∑ k : Fin 4,
                frobNormSq
                  ((V (plaquetteBoundaryLinks p k)).1 -
                    (UWt (plaquetteBoundaryLinks p k)).1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 4 * (N : ℝ) * (∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) +
              32 * ε * (6 * ∑ e ∈ cylLinks, frobNormSq ((V e).1 - (UWt e).1)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hinc_sum (mul_nonneg (by norm_num) hε0)) _
    have hC_nn : 0 ≤ C_sp := Nat.cast_nonneg _
    have hS_nn : 0 ≤ ∑ e ∈ cylLinks, frobNormSq ((V e).1 - (UWt e).1) :=
      Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _
    have hcoerc_UWt := balaban_quadratic_absorption_d3
      (∑ e ∈ cylLinks, frobNormSq ((V e).1 - (UWt e).1))
      (∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
      C_sp (N : ℝ) ε hS_nn hCε
      (le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h3 hC_nn)))
    have hsum_proj_eq :
        (∑ e ∈ cylLinks, frobNormSq ((V e).1 - (combToronProjection U e).1)) =
          ∑ e ∈ cylLinks, frobNormSq ((V e).1 - (UWt e).1) :=
      Finset.sum_congr rfl fun e he => by rw [hUWt_eq_proj_on_cyl e he]
    rw [← hsum_proj_eq] at hcoerc_UWt
    refine ⟨hcoerc_UWt, fun {β} hβ => ?_⟩
    have hsub_act :
        (∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) ≤
          (wilsonAction β U) / β := by
      have hle_all :
          (∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) ≤
            ∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun p _ _ => plaquetteDefect_nonneg hN1 U p
      have hact_div :
          (wilsonAction β U) / β =
            ∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        unfold wilsonAction
        exact mul_div_cancel_left₀ _ (ne_of_gt hβ)
      rwa [hact_div]
    calc (∑ e ∈ cylLinks, frobNormSq ((V e).1 - (combToronProjection U e).1))
        ≤ 8 * (N : ℝ) * C_sp *
            ∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := hcoerc_UWt
      _ ≤ 8 * (N : ℝ) * C_sp * ((wilsonAction β U) / β) :=
          mul_le_mul_of_nonneg_left hsub_act (by positivity)
      _ = ((8 * (N : ℝ) * C_sp) / β) * wilsonAction β U := by ring

private theorem cylPlaqs_card_le_d3
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (R : Fin 4 → ℕ)
    [DecidablePred (isCylinderBoxPlaquette (L := L) R)] :
    (Finset.univ.filter (isCylinderBoxPlaquette (L := L) R)).card ≤
      6 * L 0 * (R 1 + 1) * (R 2 + 1) * (R 3 + 1) := by
  let cylPlaqs : Finset (Plaquette4D L) := Finset.univ.filter (isCylinderBoxPlaquette R)
  let planeSet : Finset (ℕ × ℕ) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}
  have hcard_planes : planeSet.card = 6 := by decide
  let grid :=
    Finset.range (L 0) ×ˢ
      (Finset.range (R 1 + 1) ×ˢ
        (Finset.range (R 2 + 1) ×ˢ
          (Finset.range (R 3 + 1) ×ˢ planeSet)))
  let ψ : Plaquette4D L → ℕ × ℕ × ℕ × ℕ × (ℕ × ℕ) := fun p =>
    ((p.1.1 0).val, (p.1.1 1).val, (p.1.1 2).val, (p.1.1 3).val,
      (p.1.2.1.val, p.1.2.2.val))
  have hmaps : ∀ p ∈ cylPlaqs, ψ p ∈ grid := by
    intro p hp
    have hp_cyl : isCylinderBoxPlaquette R p := (Finset.mem_filter.mp hp).2
    have hpl_aux : ∀ (μ ν : Fin 4), μ < ν → (μ.val, ν.val) ∈ planeSet := by decide
    have hpl_mem : (p.1.2.1.val, p.1.2.2.val) ∈ planeSet := hpl_aux p.1.2.1 p.1.2.2 p.2
    simp only [grid, ψ, Finset.mem_product, Finset.mem_range]
    exact ⟨(p.1.1 0).val_lt, Nat.lt_succ_of_le (hp_cyl.1 0),
      Nat.lt_succ_of_le (hp_cyl.1 1), Nat.lt_succ_of_le (hp_cyl.1 2), hpl_mem⟩
  have hinj : Set.InjOn ψ ↑cylPlaqs := by
    intro p₁ _ p₂ _ hψ
    have hv0 : (p₁.1.1 0).val = (p₂.1.1 0).val := congrArg Prod.fst hψ
    have hv1 : (p₁.1.1 1).val = (p₂.1.1 1).val := congrArg (Prod.fst ∘ Prod.snd) hψ
    have hv2 : (p₁.1.1 2).val = (p₂.1.1 2).val :=
      congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) hψ
    have hv3 : (p₁.1.1 3).val = (p₂.1.1 3).val :=
      congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hψ
    have hpl : (p₁.1.2.1.val, p₁.1.2.2.val) = (p₂.1.2.1.val, p₂.1.2.2.val) :=
      congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) hψ
    have hdir : p₁.1.2 = p₂.1.2 :=
      Prod.ext (Fin.ext (congrArg Prod.fst hpl)) (Fin.ext (congrArg Prod.snd hpl))
    have hsite : p₁.1.1 = p₂.1.1 := by
      ext α
      have hcases : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> simp
      rcases hcases with rfl | rfl | rfl | rfl
      · exact ZMod.val_injective _ hv0
      · exact ZMod.val_injective _ hv1
      · exact ZMod.val_injective _ hv2
      · exact ZMod.val_injective _ hv3
    apply Subtype.ext
    exact Prod.ext hsite hdir
  have hsub_grid : cylPlaqs.image ψ ⊆ grid := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
    exact hmaps p hp
  calc cylPlaqs.card = (cylPlaqs.image ψ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ grid.card := Finset.card_le_card hsub_grid
    _ = 6 * L 0 * (R 1 + 1) * (R 2 + 1) * (R 3 + 1) := by
        simp only [grid, Finset.card_product, Finset.card_range, hcard_planes]
        ring

private theorem periodicCylinder_peierls_failure_bound_d3
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (hL2 : ∀ α : Fin 4, 2 ≤ L α)
    (R : Fin 4 → ℕ)
    [DecidablePred (isCylinderBoxLink (L := L) R)]
    [DecidablePred (isCylinderBoxPlaquette (L := L) R)]
    (hRL_sp : ∀ s : Fin 3, R s.succ < L s.succ) :
    let cylLinks : Finset (Link4D L) := Finset.univ.filter (isCylinderBoxLink R)
    let cylPlaqs : Finset (Plaquette4D L) := Finset.univ.filter (isCylinderBoxPlaquette R)
    let C_sp : ℝ := (((R 1 + R 2 + R 3) * (R 1 + 1) * (R 2 + 1) * (R 3 + 1) : ℕ) : ℝ)
    2 ≤ N → 1 ≤ R 1 + R 2 + R 3 →
      ∀ {M : Fin 4 → ℕ}, (∀ α : Fin 4, L α = 2 * M α) → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ {β : ℝ}, 1 ≤ β → (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
        wilsonProb N L β
            { U : GaugeConfig N L |
              8 * (N : ℝ) * C_sp *
                  (∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) <
                ∑ e ∈ cylLinks,
                  frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) } ≤
          (6 * (L 0 : ℝ) * ((R 1 + 1 : ℕ) : ℝ) * ((R 2 + 1 : ℕ) : ℝ) * ((R 3 + 1 : ℕ) : ℝ)) *
            Real.exp (stage1CancelRate N -
              β / (1536 * (N : ℝ) * (((R 1 + R 2 + R 3 : ℕ) : ℝ) ^ 2) * C_sp)) := by
    classical
    intro cylLinks cylPlaqs C_sp hN2 hRsp M heven hM2 β hβ hlogLs
    have hN1 : 1 ≤ N := by omega
    have hL1 : ∀ α : Fin 4, 1 ≤ L α := fun α => by have := hL2 α; omega
    have hC_sp_ge1 : (1 : ℝ) ≤ C_sp := by
      have hnat : 1 ≤ (R 1 + R 2 + R 3) * (R 1 + 1) * (R 2 + 1) * (R 3 + 1) :=
        Nat.succ_le_of_lt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hRsp
          (Nat.succ_pos _)) (Nat.succ_pos _)) (Nat.succ_pos _))
      dsimp only [C_sp]
      exact_mod_cast hnat
    let R_sp : ℝ := ((R 1 + R 2 + R 3 : ℕ) : ℝ)
    have hR_sp_ge1 : (1 : ℝ) ≤ R_sp := by dsimp only [R_sp]; exact_mod_cast hRsp
    let εR : ℝ := 1 / (768 * C_sp)
    have hεR_pos : 0 < εR := by dsimp only [εR]; positivity
    have hεR_le1 : εR ≤ 1 := by
      dsimp only [εR]; rw [div_le_one (by linarith)]; linarith
    have h768 : 768 * C_sp * εR ≤ 1 := by
      dsimp only [εR]
      have hCne : C_sp ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hC_sp_ge1)
      rw [mul_one_div_cancel (mul_ne_zero (by norm_num) hCne)]
    let δp : ℝ := εR / (R_sp ^ 2)
    have hδp_pos : 0 < δp := by dsimp only [δp]; positivity
    let E_fail : Set (GaugeConfig N L) :=
      { U : GaugeConfig N L |
        8 * (N : ℝ) * C_sp *
            (∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) <
          ∑ e ∈ cylLinks,
            frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) }
    let Ep : Plaquette4D L → Set (GaugeConfig N L) := fun p =>
      { U : GaugeConfig N L | δp ≤ frobNormSq ((plaquetteHolonomy U p).1 - 1) }
    have hEp_meas : ∀ p : Plaquette4D L, MeasurableSet (Ep p) := fun p =>
      (isClosed_le continuous_const (continuous_plaq_frobNormSq_d1 p)).measurableSet
    have hE_fail_meas : MeasurableSet E_fail := by
      have hsub_cont : Continuous (fun W : SUN N => W.1) := continuous_subtype_val
      have hcomb_cont : ∀ e : Link4D L,
          Continuous (fun U : GaugeConfig N L => combGaugeFix U e) := by
        intro e
        unfold combGaugeFix gaugeTransform combGaugeMap
        have hline_c : ∀ (σ : Fin 4) (z : Site4D L) (m : ℕ),
            Continuous (fun U : GaugeConfig N L => axisLineHolonomy σ z U m) := by
          intro σ z m
          induction m with
          | zero => exact continuous_const
          | succ n ih => exact ih.mul (continuous_apply _)
        exact (((((((hline_c 0 0 _).mul (hline_c 1 _ _)).mul
          (hline_c 2 _ _)).mul (hline_c 3 _ _)).mul (continuous_apply e)).mul
          ((((hline_c 0 0 _).mul (hline_c 1 _ _)).mul
            (hline_c 2 _ _)).mul (hline_c 3 _ _)).inv))
      have hproj_cont : ∀ e : Link4D L,
          Continuous (fun U : GaugeConfig N L => combToronProjection U e) := by
        intro e
        unfold combToronProjection toronFlatConfig combToronModes
        split_ifs
        · exact hcomb_cont (toronRootLink e.2)
        · exact continuous_const
      have hrhs_cont :
          Continuous (fun U : GaugeConfig N L =>
            ∑ e ∈ cylLinks,
              frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1)) := by
        refine continuous_finsetSum cylLinks fun e _ => ?_
        unfold frobNormSq
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
        have hij : Continuous (fun U : GaugeConfig N L =>
            ((combGaugeFix U e).1 - (combToronProjection U e).1) i j) := by
          have heq : (fun U : GaugeConfig N L =>
              ((combGaugeFix U e).1 - (combToronProjection U e).1) i j) =
              fun U => (combGaugeFix U e).1 i j - (combToronProjection U e).1 i j := rfl
          rw [heq]
          exact (((continuous_apply j).comp
            ((continuous_apply i).comp (hsub_cont.comp (hcomb_cont e)))).sub
            ((continuous_apply j).comp
              ((continuous_apply i).comp (hsub_cont.comp (hproj_cont e)))))
        exact (hij.norm).pow 2
      have hlhs_cont :
          Continuous (fun U : GaugeConfig N L =>
            8 * (N : ℝ) * C_sp *
              ∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) := by
        refine continuous_const.mul (continuous_finsetSum cylPlaqs fun p _ => ?_)
        exact continuous_const.sub
          ((Complex.continuous_re.comp
            (((continuous_plaquetteHolonomy p).subtype_val).matrix_trace)).div_const _)
      exact (isOpen_lt hlhs_cont hrhs_cont).measurableSet
    have hluscher := (luscher_toron_commutator_action_and_moduli_classification
      (N := N) (L := L) hL2).2.2.2.1
    have hpt_ind : ∀ U : GaugeConfig N L,
        E_fail.indicator (boltzmannWeight (N := N) (L := L) β) U ≤
          ∑ p ∈ cylPlaqs, (Ep p).indicator (boltzmannWeight (N := N) (L := L) β) U := by
      intro U
      by_cases hU : U ∈ E_fail
      · rw [Set.indicator_of_mem hU]
        by_contra hnot
        have hall_p : ∀ p ∈ cylPlaqs, frobNormSq ((plaquetteHolonomy U p).1 - 1) < δp := by
          intro p hp
          by_contra hge
          have hmem : U ∈ Ep p := not_lt.mp hge
          have hle : boltzmannWeight β U ≤
              ∑ q ∈ cylPlaqs, (Ep q).indicator (boltzmannWeight (N := N) (L := L) β) U := by
            rw [← Set.indicator_of_mem hmem (boltzmannWeight (N := N) (L := L) β)]
            exact Finset.single_le_sum
              (fun _ _ => Set.indicator_nonneg (fun V _ => le_of_lt (boltzmannWeight_pos β V)) U)
              hp
          linarith
        have hsmall_U : ∀ e ∈ cylLinks,
            frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) ≤ εR := by
          intro e he
          have he_cyl : isCylinderBoxLink R e := (Finset.mem_filter.mp he).2
          have hsheet := (hluscher U e).2
          rw [toronModuliSheetPlaquettes_eq_combSheet_of_cylinder hRL_sp he_cyl] at hsheet
          have hcard_e : ((combSheetPlaquettes e).card : ℝ) ≤ R_sp := by
            dsimp only [R_sp]
            exact_mod_cast combSheetPlaquettes_card_le_cylinder he_cyl
          have hsub_e : combSheetPlaquettes e ⊆ cylPlaqs := fun p hp =>
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ p, combSheetPlaquettes_subset_cylinder he_cyl hp⟩
          have hsum_e :
              (∑ p ∈ combSheetPlaquettes e, frobNormSq ((plaquetteHolonomy U p).1 - 1)) ≤
                R_sp * δp := by
            calc (∑ p ∈ combSheetPlaquettes e, frobNormSq ((plaquetteHolonomy U p).1 - 1))
                ≤ ∑ _p ∈ combSheetPlaquettes e, δp :=
                  Finset.sum_le_sum fun p hp => le_of_lt (hall_p p (hsub_e hp))
              _ = ((combSheetPlaquettes e).card : ℝ) * δp := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ R_sp * δp := mul_le_mul_of_nonneg_right hcard_e (le_of_lt hδp_pos)
          calc frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1)
              ≤ ((combSheetPlaquettes e).card : ℝ) *
                  ∑ p ∈ combSheetPlaquettes e, frobNormSq ((plaquetteHolonomy U p).1 - 1) := hsheet
            _ ≤ R_sp * (R_sp * δp) :=
                mul_le_mul hcard_e hsum_e
                  (Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _) (by linarith)
            _ = εR := by
                dsimp only [δp]
                have hR2 : R_sp ^ 2 ≠ 0 :=
                  pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one hR_sp_ge1))
                calc R_sp * (R_sp * (εR / R_sp ^ 2))
                    = εR * (R_sp ^ 2 / R_sp ^ 2) := by ring
                  _ = εR := by rw [div_self hR2, mul_one]
        have hcoerc := (periodicCylinder_nonAbelian_coercivity_d3 hL2 R hRL_sp hN1 U
          (le_of_lt hεR_pos) hεR_le1 h768 hsmall_U).1
        have hU' :
            8 * (N : ℝ) * C_sp *
                (∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) <
              ∑ e ∈ cylLinks,
                frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) := hU
        linarith
      · rw [Set.indicator_of_notMem hU]
        exact Finset.sum_nonneg fun _ _ =>
          Set.indicator_nonneg (fun V _ => le_of_lt (boltzmannWeight_pos β V)) U
    have hbw_int : Integrable (boltzmannWeight (N := N) (L := L) β) (configHaar N L) :=
      (continuous_boltzmannWeight β).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hprob_sum :
        wilsonProb N L β E_fail ≤ ∑ p ∈ cylPlaqs, wilsonProb N L β (Ep p) := by
      unfold wilsonProb
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (partitionFunction_pos N L β))
      rw [← MeasureTheory.integral_indicator hE_fail_meas]
      have hsum_eq :
          (∑ p ∈ cylPlaqs, ∫ U in Ep p, boltzmannWeight β U ∂configHaar N L) =
            ∫ U, (∑ p ∈ cylPlaqs, (Ep p).indicator (boltzmannWeight (N := N) (L := L) β) U)
              ∂configHaar N L := by
        simp_rw [← MeasureTheory.integral_indicator (hEp_meas _)]
        exact (integral_finsetSum cylPlaqs fun p _ => hbw_int.indicator (hEp_meas p)).symm
      rw [hsum_eq]
      exact integral_mono (hbw_int.indicator hE_fail_meas)
        (integrable_finsetSum cylPlaqs fun p _ => hbw_int.indicator (hEp_meas p)) hpt_ind
    have hsingle_p : ∀ p : Plaquette4D L,
        wilsonProb N L β (Ep p) ≤
          Real.exp (stage1CancelRate N - (β * δp) / (2 * (N : ℝ))) := by
      intro p
      have h1x1 : ∀ U : GaugeConfig N L,
          coarseBlockPlaquetteHolonomy p.1.2.1 p.1.2.2 1 p.1.1 U = plaquetteHolonomy U p := by
        intro U
        rcases p with ⟨⟨z, α, γ⟩, _⟩
        unfold coarseBlockPlaquetteHolonomy plaquetteHolonomy shiftSite
        simp only [axisLineHolonomy, Nat.cast_zero, add_zero, Function.update_eq_self,
          one_mul, Nat.cast_one]
      have ht := (coarseBlockPlaquette_stokes_and_peierls_concentration
        (N := N) (L := L) p.2 1 p.1.1).2.2.2
        hN2 heven hM2 le_rfl (hL1 _) (hL1 _) hβ hlogLs |>.2.2 hδp_pos
      simp_rw [h1x1] at ht
      simpa only [Nat.cast_one, one_pow, mul_one] using ht
    have hcylPlaqs_card :
        cylPlaqs.card ≤ 6 * L 0 * (R 1 + 1) * (R 2 + 1) * (R 3 + 1) :=
      cylPlaqs_card_le_d3 R
    have hexp_eq :
        stage1CancelRate N - (β * δp) / (2 * (N : ℝ)) =
          stage1CancelRate N - β / (1536 * (N : ℝ) * (R_sp ^ 2) * C_sp) := by
      congr 1
      dsimp only [δp, εR]
      have hC_pos : 0 < C_sp := lt_of_lt_of_le zero_lt_one hC_sp_ge1
      have hR_pos : 0 < R_sp := lt_of_lt_of_le zero_lt_one hR_sp_ge1
      have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (2 * (N : ℝ)) ≠ 0 := by positivity
      have h2 : (1536 * (N : ℝ) * R_sp ^ 2 * C_sp) ≠ 0 := by positivity
      have h3 : (768 * C_sp) ≠ 0 := by positivity
      have h4 : R_sp ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hR_pos)
      rw [div_eq_div_iff h1 h2]
      calc β * (1 / (768 * C_sp) / R_sp ^ 2) * (1536 * (N : ℝ) * R_sp ^ 2 * C_sp)
          = 2 * (N : ℝ) * β * ((768 * C_sp) * (1 / (768 * C_sp))) *
              (R_sp ^ 2 / R_sp ^ 2) := by ring
        _ = β * (2 * (N : ℝ)) := by
              rw [mul_one_div_cancel h3, div_self h4]; ring
    calc wilsonProb N L β E_fail
        ≤ ∑ p ∈ cylPlaqs, wilsonProb N L β (Ep p) := hprob_sum
      _ ≤ ∑ _p ∈ cylPlaqs, Real.exp (stage1CancelRate N - (β * δp) / (2 * (N : ℝ))) :=
          Finset.sum_le_sum fun p _ => hsingle_p p
      _ = (cylPlaqs.card : ℝ) *
            Real.exp (stage1CancelRate N - β / (1536 * (N : ℝ) * (R_sp ^ 2) * C_sp)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hexp_eq]
      _ ≤ (6 * (L 0 : ℝ) * ((R 1 + 1 : ℕ) : ℝ) * ((R 2 + 1 : ℕ) : ℝ) * ((R 3 + 1 : ℕ) : ℝ)) *
            Real.exp (stage1CancelRate N - β / (1536 * (N : ℝ) * (R_sp ^ 2) * C_sp)) := by
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          have hcast : ((6 * L 0 * (R 1 + 1) * (R 2 + 1) * (R 3 + 1) : ℕ) : ℝ) =
              6 * (L 0 : ℝ) * ((R 1 + 1 : ℕ) : ℝ) * ((R 2 + 1 : ℕ) : ℝ) *
                ((R 3 + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [← hcast]
          exact_mod_cast hcylPlaqs_card

private theorem globalToron_twistedCoercivity_d3
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (hL2 : ∀ α : Fin 4, 2 ≤ L α) :
    let S_tor : ℝ :=
      (((4 * ∏ α : Fin 4, L α) *
        ((L 1 + L 2 + L 3) + (L 0 + L 1 + L 2) * (L 0 + L 1 + L 2 + L 3)) : ℕ) : ℝ)
    1 ≤ N → ∀ (U : GaugeConfig N L),
      (∀ {μ ν : Fin 4}, μ < ν →
        combToronModes U μ * combToronModes U ν = combToronModes U ν * combToronModes U μ) →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → 768 * S_tor * ε ≤ 1 →
      (∀ e : Link4D L, frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) ≤ ε) →
        toronQuotientDefect U ≤
          8 * (N : ℝ) * S_tor *
            ∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) ∧
        (∀ {β : ℝ}, 0 < β →
          toronQuotientDefect U ≤ ((8 * (N : ℝ) * S_tor) / β) * wilsonAction β U) := by
    classical
    intro S_tor hN1 U hcomm ε hε0 hε1 hSε hsmall
    let V : GaugeConfig N L := combGaugeFix U
    let W : Fin 4 → SUN N := combToronModes U
    let UW : GaugeConfig N L := combToronProjection U
    let Δ : GaugeConfig N L := fun e => V e * (UW e)⁻¹
    let A : Link4D L → Matrix (Fin N) (Fin N) ℂ := fun e => sunSkewProj (Δ e)
    have hAtree : ∀ e : Link4D L, isCombTreeLink e = true → A e = 0 := by
      intro e he
      have hV1 : V e = 1 := (combGaugeFix_properties U).2.2.2.1 e he
      have hnw : (e.1 e.2).val + 1 ≠ L e.2 := ne_of_lt ((isCombTreeLink_iff e).mp he).1
      have hUW1 : UW e = 1 := by
        dsimp only [UW, combToronProjection, toronFlatConfig]; simp [hnw]
      dsimp only [A, Δ]
      rw [hV1, hUW1, inv_one, mul_one, sunSkewProj_one_d3]
    have hA_roots : ∀ μ : Fin 4, A (toronRootLink μ) = 0 := by
      intro μ
      have hw : ((toronRootLink (L := L) μ).1 μ).val + 1 = L μ := by
        have h1 : 1 ≤ L μ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (L μ))
        unfold toronRootLink; dsimp only
        rw [Function.update_self, ZMod.val_natCast_of_lt (by omega)]; omega
      have hUW_r : UW (toronRootLink μ) = W μ := by
        dsimp only [UW, W, combToronProjection, toronFlatConfig]
        have hd : (toronRootLink (L := L) μ).2 = μ := rfl
        rw [hd]; simp [hw]
      have hV_r : V (toronRootLink μ) = W μ := rfl
      dsimp only [A, Δ]
      rw [hV_r, hUW_r, mul_inv_cancel, sunSkewProj_one_d3]
    have hlin_zero : ∀ e : Link4D L, linearToron1Form (fun μ => A (toronRootLink μ)) e = 0 := by
      intro e; unfold linearToron1Form; simp [hA_roots]
    have hfrob_Δ : ∀ e : Link4D L,
        frobNormSq ((Δ e).1 - 1) = frobNormSq ((V e).1 - (UW e).1) := by
      intro e
      have hu : (UW e).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp (UW e).2).1
      rw [← frobNormSq_mul_unitary_right ((Δ e).1 - 1) hu]
      congr 1
      have hinv : ((UW e)⁻¹).1 * (UW e).1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel (UW e))
      rw [Matrix.sub_mul, Matrix.one_mul]
      change (V e).1 * ((UW e)⁻¹).1 * (UW e).1 - (UW e).1 = _
      rw [Matrix.mul_assoc, hinv, Matrix.mul_one]
    have hpyth := fun W0 : SUN N =>
      unitary_skewHermitian_pythagoras_and_plaquette_linearization.1 W0
    have hlink_lb : ∀ e : Link4D L,
        (3 / 4 : ℝ) * frobNormSq ((V e).1 - (UW e).1) ≤ frobNormSq (A e) := by
      intro e
      rcases hpyth (Δ e) with ⟨_, hdecomp, hrem⟩
      rw [hfrob_Δ e] at hdecomp hrem
      have hfe_le1 : frobNormSq ((V e).1 - (UW e).1) ≤ 1 := le_trans (hsmall e) hε1
      have hsq_le : (frobNormSq ((V e).1 - (UW e).1)) ^ 2 ≤ frobNormSq ((V e).1 - (UW e).1) := by
        nlinarith [frobNormSq_nonneg ((V e).1 - (UW e).1)]
      dsimp only [A]
      linarith
    have hglob_d_W := ((twistedToronExteriorDeriv_cohomology_modeLifting_and_plaquette_linearization
      (N := N) (L := L)).2.1 W A hAtree).2.2
    simp_rw [hlin_zero, sub_zero] at hglob_d_W
    change (∑ e : Link4D L, frobNormSq (A e)) ≤
      S_tor * ∑ p : Plaquette4D L, frobNormSq (twistedToronExteriorDeriv W A p) at hglob_d_W
    have hplaq_U : ∀ p : Plaquette4D L,
        frobNormSq ((plaquetteHolonomy V p).1 - 1) =
          frobNormSq ((plaquetteHolonomy U p).1 - 1) :=
      (combGaugeFix_properties U).2.2.1
    have hplin := (twistedToronExteriorDeriv_cohomology_modeLifting_and_plaquette_linearization
      (N := N) (L := L)).2.2.2 W hcomm V
    have hplaq_ub : ∀ p : Plaquette4D L,
        frobNormSq (twistedToronExteriorDeriv W A p) ≤
          4 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) +
            32 * ε * ∑ k : Fin 4,
              frobNormSq
                ((V (plaquetteBoundaryLinks p k)).1 -
                  (UW (plaquetteBoundaryLinks p k)).1) := by
      intro p
      have h2 := frobNormSq_le_two_mul_add_sub_d3
        (twistedToronExteriorDeriv W A p) ((plaquetteHolonomy V p).1 - 1)
      rw [hplaq_U p] at h2
      have hdef := plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)
      have h2N : (2 * (N : ℝ)) ≠ 0 := by positivity
      have hfrob_def : frobNormSq ((plaquetteHolonomy U p).1 - 1) =
          2 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
        linarith [(div_eq_iff h2N).mp hdef.symm]
      have hrem_p :
          frobNormSq (((plaquetteHolonomy V p).1 - 1) - twistedToronExteriorDeriv W A p) ≤
            16 * ∑ k : Fin 4,
              (frobNormSq
                ((V (plaquetteBoundaryLinks p k)).1 -
                  (UW (plaquetteBoundaryLinks p k)).1)) ^ 2 := hplin p
      have hsum_eps :
          (∑ k : Fin 4,
            (frobNormSq
              ((V (plaquetteBoundaryLinks p k)).1 -
                (UW (plaquetteBoundaryLinks p k)).1)) ^ 2) ≤
          ε * ∑ k : Fin 4,
            frobNormSq
              ((V (plaquetteBoundaryLinks p k)).1 -
                (UW (plaquetteBoundaryLinks p k)).1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        have hk_le := hsmall (plaquetteBoundaryLinks p k)
        nlinarith [frobNormSq_nonneg
          ((V (plaquetteBoundaryLinks p k)).1 - (UW (plaquetteBoundaryLinks p k)).1)]
      linarith
    have hinc_sum :
        (∑ p : Plaquette4D L, ∑ k : Fin 4,
          frobNormSq
            ((V (plaquetteBoundaryLinks p k)).1 -
              (UW (plaquetteBoundaryLinks p k)).1)) ≤
        6 * ∑ e : Link4D L, frobNormSq ((V e).1 - (UW e).1) := by
      let f : Link4D L → ℝ := fun e => frobNormSq ((V e).1 - (UW e).1)
      have hf_nn : ∀ e : Link4D L, 0 ≤ f e := fun _ => frobNormSq_nonneg _
      have hbnd_eq : ∀ p : Plaquette4D L,
          (∑ k : Fin 4, f (plaquetteBoundaryLinks p k)) = ∑ e ∈ boundaryFinset p, f e := by
        intro p
        unfold boundaryFinset
        rw [Finset.sum_image (fun i _ j _ hij => plaquetteBoundaryLinks_injective hL2 p hij)]
      calc (∑ p : Plaquette4D L, ∑ k : Fin 4, f (plaquetteBoundaryLinks p k))
          = ∑ p : Plaquette4D L, ∑ e ∈ boundaryFinset p, f e :=
            Finset.sum_congr rfl fun p _ => hbnd_eq p
        _ = ∑ p : Plaquette4D L, ∑ e : Link4D L, (if e ∈ boundaryFinset p then f e else 0) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ e : Link4D L, ∑ p : Plaquette4D L, (if e ∈ boundaryFinset p then f e else 0) :=
            Finset.sum_comm
        _ = ∑ e : Link4D L, ((incidentPlaquettes e).card : ℝ) * f e := by
            refine Finset.sum_congr rfl fun e _ => ?_
            unfold incidentPlaquettes
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e : Link4D L, (6 : ℝ) * f e :=
            Finset.sum_le_sum fun e _ =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_incidentPlaquettes_le_six e)
                (hf_nn e)
        _ = 6 * ∑ e : Link4D L, f e := by rw [← Finset.mul_sum]
    have h1 :
        (3 / 4 : ℝ) * (∑ e : Link4D L, frobNormSq ((V e).1 - (UW e).1)) ≤
          ∑ e : Link4D L, frobNormSq (A e) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ => hlink_lb e
    have h3 :
        (∑ p : Plaquette4D L, frobNormSq (twistedToronExteriorDeriv W A p)) ≤
          4 * (N : ℝ) * (∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) +
            32 * ε * (6 * ∑ e : Link4D L, frobNormSq ((V e).1 - (UW e).1)) := by
      calc (∑ p : Plaquette4D L, frobNormSq (twistedToronExteriorDeriv W A p))
          ≤ ∑ p : Plaquette4D L,
              (4 * (N : ℝ) * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) +
                32 * ε * ∑ k : Fin 4,
                  frobNormSq
                    ((V (plaquetteBoundaryLinks p k)).1 -
                      (UW (plaquetteBoundaryLinks p k)).1)) :=
            Finset.sum_le_sum fun p _ => hplaq_ub p
        _ = 4 * (N : ℝ) *
              (∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) +
              32 * ε * ∑ p : Plaquette4D L, ∑ k : Fin 4,
                frobNormSq
                  ((V (plaquetteBoundaryLinks p k)).1 -
                    (UW (plaquetteBoundaryLinks p k)).1) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 4 * (N : ℝ) *
              (∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) +
              32 * ε * (6 * ∑ e : Link4D L, frobNormSq ((V e).1 - (UW e).1)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hinc_sum (mul_nonneg (by norm_num) hε0)) _
    have hS_nn : 0 ≤ S_tor := Nat.cast_nonneg _
    have hQ_nn : 0 ≤ ∑ e : Link4D L, frobNormSq ((V e).1 - (UW e).1) :=
      Finset.sum_nonneg fun _ _ => frobNormSq_nonneg _
    have hcoerc_glob := balaban_quadratic_absorption_d3
      (∑ e : Link4D L, frobNormSq ((V e).1 - (UW e).1))
      (∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
      S_tor (N : ℝ) ε hQ_nn hSε
      (le_trans h1 (le_trans hglob_d_W (mul_le_mul_of_nonneg_left h3 hS_nn)))
    have hQ_eq : toronQuotientDefect U = ∑ e : Link4D L, frobNormSq ((V e).1 - (UW e).1) := rfl
    rw [← hQ_eq] at hcoerc_glob
    refine ⟨hcoerc_glob, fun {β} hβ => ?_⟩
    have hact_div :
        (wilsonAction β U) / β =
          ∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
      unfold wilsonAction
      exact mul_div_cancel_left₀ _ (ne_of_gt hβ)
    calc toronQuotientDefect U
        ≤ 8 * (N : ℝ) * S_tor *
            ∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := hcoerc_glob
      _ = ((8 * (N : ℝ) * S_tor) / β) * wilsonAction β U := by
          rw [← hact_div]; ring

/-- **Infinite-Time-Horizon (`L_0`-Uniform) Full Periodic-Time Cylinder & Global `𝕋⁴` Twisted Toron
Balaban Small-Field Quadratic Coercivity**:
Let `R : Fin 4 → ℕ` satisfy `∀ s : Fin 3, R s.succ < L s.succ` (with **no restriction on `L 0`
beyond `2 ≤ L 0`**, so `cylLinks` and `cylPlaqs` wrap completely around the compact Euclidean time
circle `ZMod (L 0)` including the wrapping temporal seam `(x 0).val + 1 = L 0`), and set
`C_sp := ((R 1 + R 2 + R 3) (R 1 + 1) (R 2 + 1) (R 3 + 1) : ℝ)` (**100% independent of `L 0`**) and
`S_tor := ((4 ∏_α L_α) ((L_1 + L_2 + L_3) + (L_0 + L_1 + L_2)(L_0 + L_1 + L_2 + L_3)) : ℝ)`:
1. **`L_0`-Uniform Twisted `d_W` Periodic-Cylinder Poincaré Inequality**: For every background
   `W : Fin 4 → SUN N` and comb-tree-vanishing 1-form `A` with `A (toronRootLink 0) = 0`:
   `∑_{e ∈ cylLinks} ‖A(e)‖_F² ≤ C_sp ∑_{p ∈ cylPlaqs} ‖(d_W A)_p‖_F²`
   (and `(∀ p ∈ cylPlaqs, (d_W A)_p = 0) → ∀ e ∈ cylLinks, A e = 0`).
2. **Unconditional `L_0`-Uniform Non-Abelian Periodic-Cylinder Coercivity Around the Thermal
   Polyakov / Toron Projection `combToronProjection U`**: For `1 ≤ N`, **every** gauge configuration
   `U : GaugeConfig N L` (with zero toron-commutator hypothesis on `U`), and `0 ≤ ε ≤ 1` with
   `768 C_sp ε ≤ 1`, whenever
   `∀ e ∈ cylLinks, ‖combGaugeFix U e - combToronProjection U e‖_F² ≤ ε`:
   - `∑_{e ∈ cylLinks} ‖combGaugeFix U e - combToronProjection U e‖_F² ≤
       8 N C_sp ∑_{p ∈ cylPlaqs} (1 - Re Tr(U(p)) / N)`,
   - and for `0 < β`, `≤ ((8 N C_sp) / β) wilsonAction β U`.
3. **Weak-Coupling Exponential Peierls Suppression of Periodic-Cylinder Coercivity Failure**: Under
   the full 4D Wilson measure `μ_β` (`2 ≤ N`, `1 ≤ R_1 + R_2 + R_3`, `L_α = 2 M_α`, `2 ≤ M_α`,
   `1 ≤ β`, `∀ i : Fin 3, Real.log β ≤ L_{i+1}`):
   `μ_β({ 8 N C_sp ∑_{p ∈ cylPlaqs} (1 - Re Tr(U(p)) / N) <
            ∑_{e ∈ cylLinks} ‖combGaugeFix U e - combToronProjection U e‖_F² }) ≤
     6 L_0 (R_1 + 1)(R_2 + 1)(R_3 + 1)
       exp(stage1CancelRate N - β / (1536 N (R_1 + R_2 + R_3)² C_sp))`
   (where `L_0` enters **only linearly in the prefactor** and **never inside the exponential rate**).
4. **Global `𝕋⁴` Small-Field Quadratic Coercivity Around Commuting Torons (`S_max¹` Scaling)**:
   For `1 ≤ N`, `0 ≤ ε ≤ 1`, `768 S_tor ε ≤ 1`, and any `U : GaugeConfig N L` with commuting toron
   modes (`∀ μ < ν, [combToronModes U μ, combToronModes U ν] = 0`) satisfying
   `∀ e : Link4D L, ‖combGaugeFix U e - combToronProjection U e‖_F² ≤ ε`:
   `toronQuotientDefect U ≤ 8 N S_tor ∑_{p : Plaquette4D L} (1 - Re Tr(U(p)) / N)`
   (and for `0 < β`, `toronQuotientDefect U ≤ ((8 N S_tor) / β) wilsonAction β U`). -/
theorem periodicCylinder_timeUniform_and_global_twistedToron_balaban_coercivity
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (hL2 : ∀ α : Fin 4, 2 ≤ L α)
    (R : Fin 4 → ℕ)
    [DecidablePred (isCylinderBoxLink (L := L) R)]
    [DecidablePred (isCylinderBoxPlaquette (L := L) R)]
    (hRL_sp : ∀ s : Fin 3, R s.succ < L s.succ) :
    let cylLinks : Finset (Link4D L) := Finset.univ.filter (isCylinderBoxLink R)
    let cylPlaqs : Finset (Plaquette4D L) := Finset.univ.filter (isCylinderBoxPlaquette R)
    let C_sp : ℝ := (((R 1 + R 2 + R 3) * (R 1 + 1) * (R 2 + 1) * (R 3 + 1) : ℕ) : ℝ)
    let S_tor : ℝ :=
      (((4 * ∏ α : Fin 4, L α) *
        ((L 1 + L 2 + L 3) + (L 0 + L 1 + L 2) * (L 0 + L 1 + L 2 + L 3)) : ℕ) : ℝ)
    (∀ (W : Fin 4 → SUN N) (A : Link4D L → Matrix (Fin N) (Fin N) ℂ),
      (∀ e : Link4D L, isCombTreeLink e = true → A e = 0) →
      A (toronRootLink 0) = 0 →
        (∑ e ∈ cylLinks, frobNormSq (A e) ≤
          C_sp * ∑ p ∈ cylPlaqs, frobNormSq (twistedToronExteriorDeriv W A p)) ∧
        ((∀ p ∈ cylPlaqs, twistedToronExteriorDeriv W A p = 0) →
          ∀ e ∈ cylLinks, A e = 0)) ∧
    (1 ≤ N → ∀ (U : GaugeConfig N L) {ε : ℝ},
      0 ≤ ε → ε ≤ 1 → 768 * C_sp * ε ≤ 1 →
      (∀ e ∈ cylLinks, frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) ≤ ε) →
        (∑ e ∈ cylLinks, frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1)) ≤
          8 * (N : ℝ) * C_sp *
            ∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) ∧
        (∀ {β : ℝ}, 0 < β →
          (∑ e ∈ cylLinks, frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1)) ≤
            ((8 * (N : ℝ) * C_sp) / β) * wilsonAction β U)) ∧
    (2 ≤ N → 1 ≤ R 1 + R 2 + R 3 →
      ∀ {M : Fin 4 → ℕ}, (∀ α : Fin 4, L α = 2 * M α) → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ {β : ℝ}, 1 ≤ β → (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
        wilsonProb N L β
            { U : GaugeConfig N L |
              8 * (N : ℝ) * C_sp *
                  (∑ p ∈ cylPlaqs, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) <
                ∑ e ∈ cylLinks,
                  frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) } ≤
          (6 * (L 0 : ℝ) * ((R 1 + 1 : ℕ) : ℝ) * ((R 2 + 1 : ℕ) : ℝ) * ((R 3 + 1 : ℕ) : ℝ)) *
            Real.exp (stage1CancelRate N -
              β / (1536 * (N : ℝ) * (((R 1 + R 2 + R 3 : ℕ) : ℝ) ^ 2) * C_sp))) ∧
    (1 ≤ N → ∀ (U : GaugeConfig N L),
      (∀ {μ ν : Fin 4}, μ < ν →
        combToronModes U μ * combToronModes U ν = combToronModes U ν * combToronModes U μ) →
      ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ 1 → 768 * S_tor * ε ≤ 1 →
      (∀ e : Link4D L, frobNormSq ((combGaugeFix U e).1 - (combToronProjection U e).1) ≤ ε) →
        toronQuotientDefect U ≤
          8 * (N : ℝ) * S_tor *
            ∑ p : Plaquette4D L, (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) ∧
        (∀ {β : ℝ}, 0 < β →
          toronQuotientDefect U ≤ ((8 * (N : ℝ) * S_tor) / β) * wilsonAction β U)) :=
  ⟨periodicCylinder_twistedPoincare_d3 R hRL_sp,
    periodicCylinder_nonAbelian_coercivity_d3 hL2 R hRL_sp,
    periodicCylinder_peierls_failure_bound_d3 hL2 R hRL_sp,
    globalToron_twistedCoercivity_d3 hL2⟩

end TruthMines.YangMills4DMassGap
