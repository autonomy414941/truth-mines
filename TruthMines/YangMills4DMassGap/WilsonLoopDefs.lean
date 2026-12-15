module

public import TruthMines.YangMills4DMassGap.PlaquetteIncidence

/-!
# Planar 4D `SU(N)` Rectangular Wilson Loops and Disjoint Bottom-Leg `ℤ_N^R` Center Twists

Defines multi-step shifts `shiftSiteN`, directed line holonomies `lineHolonomy`, and normalized
`R × T` planar rectangular Wilson loops `rectWilsonLoop x₀ R T`, establishing:
- Exact local `SU(N)` gauge invariance (`rectWilsonLoop_gaugeTransform`), unit modulus bound
  `‖rectWilsonLoop x₀ R T U‖ ≤ 1`, and continuity;
- Pairwise disjointness of the `≤ 6`-plaquette neighborhoods `incidentPlaquettes (bottomLegLink x₀ u)`
  for `1 ≤ R ≤ L 0`, and exact `ℤ_N^R` phase rotation `rectWilsonLoop_bottomLegCenterTwist` when
  `1 ≤ T < L 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix
open scoped BigOperators Matrix

/-! ## Section 1: Multi-Step Lattice Shifts, Line Holonomies, and Rectangular 4D Wilson Loops -/

/-- Forward shift `x + m e_μ` by `m : ℕ` lattice spacings along axis `μ ∈ Fin 4`. -/
def shiftSiteN {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) : ℕ → Site4D L
  | 0 => x
  | m + 1 => shiftSite (shiftSiteN x μ m) μ

theorem shiftSiteN_coord_self {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) (m : ℕ) :
    shiftSiteN x μ m μ = x μ + (m : ZMod (L μ)) := by
  induction m with
  | zero => simp [shiftSiteN]
  | succ n ih =>
    simp only [shiftSiteN, shiftSite, Function.update_self, ih, Nat.cast_add, Nat.cast_one,
      add_assoc]

theorem shiftSiteN_coord_ne {L : Fin 4 → ℕ} (x : Site4D L) {μ ν : Fin 4}
    (h : ν ≠ μ) (m : ℕ) :
    shiftSiteN x μ m ν = x ν := by
  induction m with
  | zero => rfl
  | succ n ih =>
    simp only [shiftSiteN, shiftSite, Function.update_of_ne h, ih]

theorem shiftSiteN_comm {L : Fin 4 → ℕ} (x : Site4D L) (μ ν : Fin 4) (a b : ℕ) :
    shiftSiteN (shiftSiteN x μ a) ν b = shiftSiteN (shiftSiteN x ν b) μ a := by
  ext τ
  by_cases hμ : τ = μ
  · subst hμ
    by_cases hν : τ = ν
    · subst hν
      simp only [shiftSiteN_coord_self, add_assoc]
      rw [add_comm (a : ZMod (L τ)) (b : ZMod (L τ))]
    · rw [shiftSiteN_coord_ne _ hν, shiftSiteN_coord_self,
        shiftSiteN_coord_self, shiftSiteN_coord_ne _ hν]
  · by_cases hν : τ = ν
    · subst hν
      rw [shiftSiteN_coord_self, shiftSiteN_coord_ne _ hμ,
        shiftSiteN_coord_ne _ hμ, shiftSiteN_coord_self]
    · rw [shiftSiteN_coord_ne _ hν, shiftSiteN_coord_ne _ hμ,
        shiftSiteN_coord_ne _ hμ, shiftSiteN_coord_ne _ hν]

/-- Ordered product of `m` links starting at `x` in positive direction `μ ∈ Fin 4`. -/
def lineHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) : ℕ → GaugeConfig N L → SUN N
  | 0, _ => 1
  | m + 1, U => lineHolonomy x μ m U * U (shiftSiteN x μ m, μ)

theorem lineHolonomy_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (x : Site4D L) (μ : Fin 4) (m : ℕ) (U : GaugeConfig N L) :
    lineHolonomy x μ m (gaugeTransform g U) =
      g x * lineHolonomy x μ m U * (g (shiftSiteN x μ m))⁻¹ := by
  induction m with
  | zero =>
    simp [lineHolonomy, shiftSiteN]
  | succ n ih =>
    simp only [lineHolonomy, ih, gaugeTransform, shiftSiteN]
    group

/-- Oriented `R × T` rectangular planar holonomy in the `(0, 1)`-plane based at `x₀`. -/
def rectLoopHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (R T : ℕ) (U : GaugeConfig N L) : SUN N :=
  lineHolonomy x₀ 0 R U *
    lineHolonomy (shiftSiteN x₀ 0 R) 1 T U *
    (lineHolonomy (shiftSiteN x₀ 1 T) 0 R U)⁻¹ *
    (lineHolonomy x₀ 1 T U)⁻¹

/-- Normalized fundamental Wilson loop observable `W_{R×T}(U) = (1 / N) Tr(U_{R×T}) ∈ ℂ`. -/
noncomputable def rectWilsonLoop {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (R T : ℕ) (U : GaugeConfig N L) : ℂ :=
  ((rectLoopHolonomy x₀ R T U).1.trace) / (N : ℂ)

theorem rectLoopHolonomy_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (x₀ : Site4D L) (R T : ℕ) (U : GaugeConfig N L) :
    rectLoopHolonomy x₀ R T (gaugeTransform g U) =
      g x₀ * rectLoopHolonomy x₀ R T U * (g x₀)⁻¹ := by
  unfold rectLoopHolonomy
  rw [lineHolonomy_gaugeTransform, lineHolonomy_gaugeTransform,
    lineHolonomy_gaugeTransform, lineHolonomy_gaugeTransform,
    shiftSiteN_comm x₀ 1 0 T R]
  group

/-- Exact local `SU(N)` gauge invariance of rectangular 4D Wilson loops. -/
theorem rectWilsonLoop_gaugeTransform {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) (x₀ : Site4D L) (R T : ℕ) (U : GaugeConfig N L) :
    rectWilsonLoop x₀ R T (gaugeTransform g U) = rectWilsonLoop x₀ R T U := by
  unfold rectWilsonLoop
  rw [rectLoopHolonomy_gaugeTransform]
  congr 1
  change ((g x₀).1 * (rectLoopHolonomy x₀ R T U).1 * ((g x₀)⁻¹).1).trace = _
  rw [Matrix.trace_mul_cycle]
  have hinv : ((g x₀)⁻¹ * g x₀).1 = (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [inv_mul_cancel]; rfl
  change (((g x₀)⁻¹ * g x₀).1 * (rectLoopHolonomy x₀ R T U).1).trace = _
  rw [hinv, Matrix.one_mul]

/-- Pointwise unit norm bound `‖rectWilsonLoop x₀ R T U‖ ≤ 1` for all `N ≥ 1`. -/
theorem norm_rectWilsonLoop_le_one {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (R T : ℕ) (U : GaugeConfig N L) :
    ‖rectWilsonLoop x₀ R T U‖ ≤ 1 := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold rectWilsonLoop
  rw [norm_div, Complex.norm_natCast, div_le_one hNr]
  have hU : (rectLoopHolonomy x₀ R T U).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    (Matrix.mem_specialUnitaryGroup_iff.mp (rectLoopHolonomy x₀ R T U).2).1
  unfold Matrix.trace Matrix.diag
  calc
    ‖∑ i : Fin N, (rectLoopHolonomy x₀ R T U).1 i i‖
        ≤ ∑ i : Fin N, ‖(rectLoopHolonomy x₀ R T U).1 i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => entry_norm_le_one_of_mem_unitaryGroup hU i i
    _ = (N : ℝ) := by simp

theorem continuous_lineHolonomy {N : ℕ} {L : Fin 4 → ℕ}
    (x : Site4D L) (μ : Fin 4) (m : ℕ) :
    Continuous (fun U : GaugeConfig N L => lineHolonomy x μ m U) := by
  induction m with
  | zero => exact continuous_const
  | succ n ih => exact ih.mul (continuous_apply (shiftSiteN x μ n, μ))

theorem continuous_rectWilsonLoop {N : ℕ} {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (R T : ℕ) :
    Continuous (fun U : GaugeConfig N L => rectWilsonLoop x₀ R T U) := by
  unfold rectWilsonLoop rectLoopHolonomy Matrix.trace Matrix.diag
  have hhol : Continuous (fun U : GaugeConfig N L =>
      (lineHolonomy x₀ 0 R U * lineHolonomy (shiftSiteN x₀ 0 R) 1 T U *
        (lineHolonomy (shiftSiteN x₀ 1 T) 0 R U)⁻¹ *
        (lineHolonomy x₀ 1 T U)⁻¹).1) :=
    continuous_subtype_val.comp
      ((((continuous_lineHolonomy x₀ 0 R).mul
        (continuous_lineHolonomy (shiftSiteN x₀ 0 R) 1 T)).mul
        (continuous_lineHolonomy (shiftSiteN x₀ 1 T) 0 R).inv).mul
        (continuous_lineHolonomy x₀ 1 T).inv)
  refine (continuous_finsetSum _ fun i _ => ?_).div_const _
  have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
    change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
    exact (continuous_apply i).comp (continuous_apply i)
  exact hentry.comp hhol

/-! ## Section 2: Disjoint Plaquette Neighborhoods Along Bottom-Leg `ℤ_N^R` Center Twists -/

/-- The `u`-th directed link `((x₀ + u e_0), 0)` along the bottom leg of `rectLoopHolonomy x₀ R T`. -/
def bottomLegLink {L : Fin 4 → ℕ} (x₀ : Site4D L) {R : ℕ} (u : Fin R) : Link4D L :=
  (shiftSiteN x₀ 0 u.1, 0)

theorem bottomLegLink_coord0_inj {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {R : ℕ} (hR : R ≤ L 0) {u v : Fin R}
    (h : (bottomLegLink x₀ u).1 0 = (bottomLegLink x₀ v).1 0) : u = v := by
  unfold bottomLegLink at h
  dsimp only at h
  rw [shiftSiteN_coord_self, shiftSiteN_coord_self] at h
  have hcast : (u.1 : ZMod (L 0)) = (v.1 : ZMod (L 0)) := add_left_cancel h
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le u.2 hR),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le v.2 hR)] at hval
  exact Fin.ext hval

/-- Every plaquette incident to a direction-`0` link `e = (y, 0)` has base time coordinate
`p.1.1 0 = y 0`; hence distinct time-slice `0`-links have **pairwise disjoint** incident plaquette
neighborhoods in 4D. -/
theorem plaquette_coord0_of_mem_incidentPlaquettes_dir0 {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (y : Site4D L) {p : Plaquette4D L} (hp : p ∈ incidentPlaquettes (y, 0)) :
    p.1.1 0 = y 0 := by
  rw [incidentPlaquettes, Finset.mem_filter] at hp
  rcases Finset.mem_image.mp hp.2 with ⟨k, _, hk⟩
  rcases p with ⟨⟨x, μ, ν⟩, hlt⟩
  dsimp only at hlt ⊢
  have hν_ne0 : ν ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le μ) hlt)
  fin_cases k
  · dsimp only [plaquetteBoundaryLinks] at hk
    exact congrFun (congrArg Prod.fst hk) 0
  · dsimp only [plaquetteBoundaryLinks] at hk
    exact absurd (congrArg Prod.snd hk) hν_ne0
  · dsimp only [plaquetteBoundaryLinks] at hk
    have hx := congrFun (congrArg Prod.fst hk) 0
    dsimp only at hx
    unfold shiftSite at hx
    rwa [Function.update_of_ne hν_ne0.symm] at hx
  · dsimp only [plaquetteBoundaryLinks] at hk
    exact absurd (congrArg Prod.snd hk) hν_ne0

theorem disjoint_incidentPlaquettes_bottomLegLink {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {R : ℕ} (hR : R ≤ L 0) {u v : Fin R} (huv : u ≠ v) :
    Disjoint (incidentPlaquettes (bottomLegLink x₀ u))
      (incidentPlaquettes (bottomLegLink x₀ v)) := by
  rw [Finset.disjoint_left]
  intro p hpu hpv
  have hu := plaquette_coord0_of_mem_incidentPlaquettes_dir0 (shiftSiteN x₀ 0 u.1) hpu
  have hv := plaquette_coord0_of_mem_incidentPlaquettes_dir0 (shiftSiteN x₀ 0 v.1) hpv
  exact huv (bottomLegLink_coord0_inj x₀ hR (hu.symm.trans hv))

/-- Multi-link `ℤ_N^R` center multiplier assigning `ω^{k_u} I_N` to `bottomLegLink x₀ u` for each
`u : Fin R` and `1` to all other 4D links. -/
noncomputable def bottomLegCenterMultiplier (N : ℕ) [NeZero N]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {R : ℕ} (k : Fin R → ZMod N) : GaugeConfig N L :=
  fun e =>
    centerPhase N (∑ u : Fin R, if e = bottomLegLink x₀ u then k u else 0)

theorem centerPhase_zero (N : ℕ) [NeZero N] : centerPhase N 0 = 1 := by
  apply Subtype.ext
  change centerScalar N 0 • (1 : Matrix (Fin N) (Fin N) ℂ) = 1
  rw [centerScalar_zero, one_smul]

theorem centerScalar_finsetSum {N : ℕ} [NeZero N] {ι : Type*}
    (s : Finset ι) (f : ι → ZMod N) :
    centerScalar N (∑ i ∈ s, f i) = ∏ i ∈ s, centerScalar N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [centerScalar_zero]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, centerScalar_add, ih]

theorem bottomLegCenterMultiplier_apply_bottom {N : ℕ} [NeZero N]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {R : ℕ} (hR : R ≤ L 0) (k : Fin R → ZMod N) (u : Fin R) :
    bottomLegCenterMultiplier N x₀ k (bottomLegLink x₀ u) = centerPhase N (k u) := by
  unfold bottomLegCenterMultiplier
  congr 1
  rw [Finset.sum_eq_single u]
  · simp only [↓reduceIte]
  · intro v _ hvu
    have hne : bottomLegLink x₀ u ≠ bottomLegLink x₀ v :=
      fun h => hvu.symm (bottomLegLink_coord0_inj x₀ hR (congrFun (congrArg Prod.fst h) 0))
    simp only [hne, ↓reduceIte]
  · intro hu; exact absurd (Finset.mem_univ u) hu

theorem bottomLegCenterMultiplier_apply_other {N : ℕ} [NeZero N]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {R : ℕ} (k : Fin R → ZMod N) {e : Link4D L}
    (he : ∀ u : Fin R, e ≠ bottomLegLink x₀ u) :
    bottomLegCenterMultiplier N x₀ k e = 1 := by
  unfold bottomLegCenterMultiplier
  have h0 : (∑ u : Fin R, if e = bottomLegLink x₀ u then k u else 0) = 0 :=
    Finset.sum_eq_zero fun u _ => by simp only [he u, ↓reduceIte]
  rw [h0, centerPhase_zero]

theorem rectWilsonLoop_bottomLegCenterTwist {N : ℕ} [NeZero N]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (x₀ : Site4D L) {R T : ℕ} (hR : R ≤ L 0) (_hT1 : 1 ≤ T) (hTL : T < L 1)
    (k : Fin R → ZMod N) (U : GaugeConfig N L) :
    rectWilsonLoop x₀ R T (bottomLegCenterMultiplier N x₀ k * U) =
      (∏ u : Fin R, centerScalar N (k u)) * rectWilsonLoop x₀ R T U := by
  -- 1. Bottom leg picks up `centerPhase N (∑_{u < R} k u)`
  have hbot : ∀ m : ℕ, (hm : m ≤ R) →
      lineHolonomy x₀ 0 m (bottomLegCenterMultiplier N x₀ k * U) =
        centerPhase N (∑ u : Fin m, k ⟨u.1, lt_of_lt_of_le u.2 hm⟩) *
          lineHolonomy x₀ 0 m U := by
    intro m hm
    induction m with
    | zero => simp [lineHolonomy, centerPhase_zero]
    | succ n ih =>
      have hnR : n < R := lt_of_lt_of_le (Nat.lt_succ_self n) hm
      rw [lineHolonomy, lineHolonomy, ih (le_of_lt hnR)]
      have hZ : (bottomLegCenterMultiplier N x₀ k * U) (shiftSiteN x₀ 0 n, 0) =
          centerPhase N (k ⟨n, hnR⟩) * U (shiftSiteN x₀ 0 n, 0) := by
        change bottomLegCenterMultiplier N x₀ k (bottomLegLink x₀ ⟨n, hnR⟩) * _ = _
        rw [bottomLegCenterMultiplier_apply_bottom x₀ hR k ⟨n, hnR⟩]
      rw [hZ, Fin.sum_univ_castSucc, centerPhase_mul]
      have hcomm := centerPhase_comm_matrix (k ⟨n, hnR⟩) (lineHolonomy x₀ 0 n U)
      have hcast_sum :
          (∑ i : Fin n, k ⟨(Fin.castSucc i).1, lt_of_lt_of_le (Fin.castSucc i).2 hm⟩) =
            ∑ i : Fin n, k ⟨i.1, lt_of_lt_of_le i.2 (le_of_lt hnR)⟩ := rfl
      rw [hcast_sum]
      set P := centerPhase N (∑ i : Fin n, k ⟨i.1, lt_of_lt_of_le i.2 (le_of_lt hnR)⟩)
      calc
        (P * lineHolonomy x₀ 0 n U) *
            (centerPhase N (k ⟨n, hnR⟩) * U (shiftSiteN x₀ 0 n, 0))
            = P * (lineHolonomy x₀ 0 n U * centerPhase N (k ⟨n, hnR⟩)) *
                U (shiftSiteN x₀ 0 n, 0) := by group
        _ = (P * centerPhase N (k ⟨n, hnR⟩)) *
              (lineHolonomy x₀ 0 n U * U (shiftSiteN x₀ 0 n, 0)) := by
              rw [← hcomm]; group
  -- 2. Direction-1 vertical legs are untouched (`1 ≠ 0`)
  have hdir1 : ∀ (y : Site4D L) (m : ℕ),
      lineHolonomy y 1 m (bottomLegCenterMultiplier N x₀ k * U) = lineHolonomy y 1 m U := by
    intro y m
    induction m with
    | zero => rfl
    | succ n ih =>
      rw [lineHolonomy, lineHolonomy, ih]
      have hne : ∀ u : Fin R, (shiftSiteN y 1 n, (1 : Fin 4)) ≠ bottomLegLink x₀ u := by
        intro u h
        have hsnd : (1 : Fin 4) = 0 := congrArg Prod.snd h
        exact absurd hsnd (by decide)
      have happ : (bottomLegCenterMultiplier N x₀ k * U) (shiftSiteN y 1 n, 1) =
          U (shiftSiteN y 1 n, 1) := by
        change bottomLegCenterMultiplier N x₀ k (shiftSiteN y 1 n, 1) * _ = _
        rw [bottomLegCenterMultiplier_apply_other x₀ k hne, one_mul]
      rw [happ]
  -- 3. Top return leg at `x₀ + T e_1` is untouched because `(T : ZMod (L 1)) ≠ 0`
  have hT_ne0 : (T : ZMod (L 1)) ≠ 0 := by
    intro hcast
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hTL, ZMod.val_zero] at hval
    omega
  have htop : ∀ m : ℕ,
      lineHolonomy (shiftSiteN x₀ 1 T) 0 m (bottomLegCenterMultiplier N x₀ k * U) =
        lineHolonomy (shiftSiteN x₀ 1 T) 0 m U := by
    intro m
    induction m with
    | zero => rfl
    | succ n ih =>
      rw [lineHolonomy, lineHolonomy, ih]
      have hne : ∀ u : Fin R,
          (shiftSiteN (shiftSiteN x₀ 1 T) 0 n, (0 : Fin 4)) ≠ bottomLegLink x₀ u := by
        intro u h
        have hc1 := congrFun (congrArg Prod.fst h) 1
        unfold bottomLegLink at hc1
        dsimp only at hc1
        rw [shiftSiteN_coord_ne _ (by decide : (1 : Fin 4) ≠ 0),
          shiftSiteN_coord_self,
          shiftSiteN_coord_ne _ (by decide : (1 : Fin 4) ≠ 0)] at hc1
        have h0 : (T : ZMod (L 1)) = 0 := by linear_combination hc1
        exact hT_ne0 h0
      have happ : (bottomLegCenterMultiplier N x₀ k * U)
          (shiftSiteN (shiftSiteN x₀ 1 T) 0 n, 0) =
          U (shiftSiteN (shiftSiteN x₀ 1 T) 0 n, 0) := by
        change bottomLegCenterMultiplier N x₀ k
          (shiftSiteN (shiftSiteN x₀ 1 T) 0 n, 0) * _ = _
        rw [bottomLegCenterMultiplier_apply_other x₀ k hne, one_mul]
      rw [happ]
  unfold rectWilsonLoop rectLoopHolonomy
  rw [hbot R (le_refl R), hdir1 (shiftSiteN x₀ 0 R) T, htop R, hdir1 x₀ T]
  have hsum_eq : (∑ u : Fin R, k ⟨u.1, lt_of_lt_of_le u.2 (le_refl R)⟩) =
      ∑ u : Fin R, k u := rfl
  rw [hsum_eq]
  have hassoc : ((centerPhase N (∑ u : Fin R, k u) * lineHolonomy x₀ 0 R U) *
      lineHolonomy (shiftSiteN x₀ 0 R) 1 T U *
      (lineHolonomy (shiftSiteN x₀ 1 T) 0 R U)⁻¹ *
      (lineHolonomy x₀ 1 T U)⁻¹).1 =
      (centerPhase N (∑ u : Fin R, k u)).1 *
        (lineHolonomy x₀ 0 R U * lineHolonomy (shiftSiteN x₀ 0 R) 1 T U *
          (lineHolonomy (shiftSiteN x₀ 1 T) 0 R U)⁻¹ *
          (lineHolonomy x₀ 1 T U)⁻¹).1 := by
    change ((centerPhase N (∑ u : Fin R, k u)).1 * (lineHolonomy x₀ 0 R U).1) *
        (lineHolonomy (shiftSiteN x₀ 0 R) 1 T U).1 *
        ((lineHolonomy (shiftSiteN x₀ 1 T) 0 R U)⁻¹).1 *
        ((lineHolonomy x₀ 1 T U)⁻¹).1 =
      (centerPhase N (∑ u : Fin R, k u)).1 *
        ((lineHolonomy x₀ 0 R U).1 * (lineHolonomy (shiftSiteN x₀ 0 R) 1 T U).1 *
          ((lineHolonomy (shiftSiteN x₀ 1 T) 0 R U)⁻¹).1 *
          ((lineHolonomy x₀ 1 T U)⁻¹).1)
    simp only [Matrix.mul_assoc]
  have hphase_val : (centerPhase N (∑ u : Fin R, k u)).1 =
      (∏ u : Fin R, centerScalar N (k u)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    change centerScalar N (∑ u : Fin R, k u) • (1 : Matrix (Fin N) (Fin N) ℂ) = _
    rw [centerScalar_finsetSum]
  rw [hassoc, hphase_val, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, mul_div_assoc]


end TruthMines.YangMills4DMassGap
