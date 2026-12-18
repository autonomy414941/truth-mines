module

public import TruthMines.YangMills4DMassGap.HypercubicSymmetryAndRungCoercivity
public import TruthMines.YangMills4DMassGap.QuadraticRGVarianceAndEffectiveOSCorrelator

/-!
# Direct Coarse-Scale Effective-RG Temporal Correlator Lower Bounds, Arbitrary-Size Rectangular Wilson-Loop Sharp Perimeter Bochner Survival, and `Ω_N(2^k / β²)` Coarse Zero-Momentum `0⁺⁺` Glueball Susceptibility

This module directly evaluates **constructive (`∃ β₀`-free), 4D-volume-uniform (`M`-independent)
positive-time lower bounds on the coarse-scale Wilson–Balaban effective-RG connected temporal
correlators** `weightedConnectedCorrelator (iteratedPushWeight k (boltzmannWeight β))` across all
dyadic scale depths `k : ℕ`, and couples them back into the `β²`-cancelled macroscopic-lag
(`2^k · τ`) single-step effective-mass bridge of
`TruthMines.YangMills4DMassGap.QuadraticRGVarianceAndEffectiveOSCorrelator`:

1. **Arbitrary-Size `R × T` Spatial Rectangular Wilson Loop Sharp `2 N² (R + T)`-Degree
   Bochner–Fourier Transfer & All-Time Constructive Survival**
   (`rectLoopRestConst`, `rectLoopSharpPolyConst`,
   `planarRectWilsonLoopRe_sharp_perimeter_bochner_and_allTime_correlator_survival`):
   - Expands any spatial planar rectangular Wilson loop `W_{R × T} = planarRectWilsonLoopRe x₀ 1 2 R T`
     (`x₀ 0 = 0`, `1 ≤ R`, `R + 1 ≤ M_half 1`, `1 ≤ T`, `T + 1 ≤ M_half 2`) along its
     `2 (R + T)` pairwise-distinct `t = 0` spatial perimeter links into distinct-crossing-plaquette
     `SU(N)` matrix-entry monomials, combining `restPair_one_monomial_sq_le_bochner` with 4D
     chessboard Peierls concentration (`plaqWeightExp_chessboard_4D` on box `![2, R + 1, T + 1, 1]`,
     avoiding axis `3` under `Real.log β ≤ L 3`) to eliminate the exponential `e^{2(R+T)β}` UV
     barrier down to the **exact perimeter polynomial degree `2 N² (R + T)`**:
     `(C_{W_{R × T}}(0))² ≤ rectLoopSharpPolyConst N R T * β ^ (2 * N ^ 2 * (R + T)) * C_{W_{R × T}}(1)`;
   - Combines constructive rectangular alignment `1 / 2 ≤ ⟨W_{R × T}⟩_β` (`12 R T exp(c_1(N)/6) ≤ β`)
     with perimeter-disjoint Casimir coercivity to establish constructive, 4D-volume-uniform
     all-time polynomial lower bounds on `C_{W_{R × T}}(1)`, consecutive step ratios
     `C_{W_{R × T}}(τ + 1) / C_{W_{R × T}}(τ)`, logarithmic effective-mass ceilings, and
     `C_{W_{R × T}}(τ)` for all `0 ≤ τ ≤ M_half 0`.

2. **Direct Constructive (`∃ β₀`-Free) 4D-Volume-Uniform Lower Bounds on Coarse-Scale Effective-RG
   Temporal Correlators `weightedConnectedCorrelator wk P_y τ` Across All Scales `k : ℕ` &
   Unconditional Closed-Loop Macroscopic-Lag (`2^k · τ`) Step-Ratio Coupling**
   (`coarsePlaqSharpPolyConst`, `coarsePlaqVarianceConst`,
   `coarseEffectiveRG_correlator_allTime_poly_lower_and_stepRatio_bounds`):
   - Instantiates `R = T = 2^k` via `zeroSliceSpatialPlaquette y ∘ pureRGDecimate k = W_{2^k × 2^k}`
     (`y 0 = 0`, `β ≥ constructiveMultiscaleThreshold N k`, `∀ i : Fin 3, Real.log β ≤ rgScaleLattice k M i.succ`)
     to prove explicit **4D-volume-uniform (`M`-independent!)** polynomial lower bounds directly on
     `C^{w_k}_{P_y}(τ) = weightedConnectedCorrelator (iteratedPushWeight k (boltzmannWeight β)) (zeroSliceSpatialPlaquette y) τ`
     across **all** scale depths `k : ℕ` and **all** coarse Euclidean times `0 ≤ τ ≤ M 0`
     (including strict all-time positivity `0 < C^{w_k}_{P_y}(τ)`, consecutive coarse step-ratio
     sandwiches `r_{N, k}(β)^{2^k} ≤ C^{w_k}_{P_y}(τ + 1) / C^{w_k}_{P_y}(τ) ≤ 1`, and logarithmic
     coarse effective-mass ceilings);
   - Feeds the resulting explicit rescaled coarse correlator floor `0 < c_{\mathrm{IR}, k}(N, β, τ) ≤ β² C^{w_k}_{P_y}(τ)`
     directly into Module #45's `β²`-cancelled step-ratio bridge (`C_{\mathrm{uv}} = 0` for
     `F_P = P_y ∘ pureRGDecimate k`), yielding **unconditional** closed-loop macroscopic-lag
     (`2^k · τ`) single-step & `s`-step lower bounds on `C_{F_P}(2^k τ + 1) / C_{F_P}(2^k τ)`
     with zero unproved `c_{\mathrm{IR}}` hypothesis.

3. **Exact `L²(w_k)` Fine-to-Coarse `iteratedCondExpectation k` Covariance Projection,
   Cauchy–Schwarz Coarse Variance Projection Floor, and Quantitative `O_{N, k}(β⁻²)`-Accurate
   Coarse Temporal Correlator Envelopes**
   (`iteratedCondExpectation_covariance_projection_and_coarseCorrelator_floors`):
   - Proves the exact `k`-scale `L²(w_k)` covariance projection identity
     `weightedExpectation wk (fun V => (Ek V - weightedExpectation wk Ek) * (G V - weightedExpectation wk G)) = wilsonCovariance N (rgScaleLattice k M) β F (G ∘ pureRGDecimate k)`
     for every continuous gauge-invariant fine observable `F` and continuous coarse test observable `G`,
     deducing the Cauchy–Schwarz coarse variance projection floor
     `(wilsonCovariance N (rgScaleLattice k M) β F (G ∘ pureRGDecimate k))² ≤ weightedVariance wk Ek * weightedVariance wk G`
     and the general two-sided coarse temporal correlator envelope
     `sliceConnectedCorrelator N (rgScaleLattice k M) β F (2^k * τ) - iteratedExpectedUVVarianceSum k (boltzmannWeight β) F ≤ weightedConnectedCorrelator wk Ek τ ≤ sliceConnectedCorrelator N (rgScaleLattice k M) β F (2^k * τ) + iteratedExpectedUVVarianceSum k (boltzmannWeight β) F`;
   - Instantiates across all dyadic scale depths `1 ≤ k` under `constructiveMultiscaleThreshold N k ≤ β`
     and `∀ i : Fin 3, Real.log β ≤ (rgScaleLattice k M i.succ : ℝ)` with explicit `O_{N, k}(β⁻²)`
     precision `U2_k = (72 * (1 + 256^k) * exp(c_1(N)/6)) / β²` across arbitrary fine plaquettes and all
     four canonical `0⁺⁺` glueball channels (`zeroSliceSpatialPlaquette`, `zeroSliceCubicScalarPlaquette`,
     `zeroSliceOctahedralScalarPlaquette`, and `sliceZeroMomentumOctahedralClover 0`).
-/

@[expose] public section

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Complex Matrix BigOperators

/-! ## Section 1: Arbitrary-Size `R × T` Spatial Rectangular Wilson Loop Sharp `2 N² (R + T)`-Degree
Bochner–Fourier Transfer & All-Time Constructive Survival -/

/-- `O_{N, R, T}(1)` 4D chessboard Peierls remainder bound on `restPair S β 1 1` for an `R × T`
spatial rectangular Wilson loop in the `(1, 2)` plane under `Real.log β ≤ (L 3 : ℝ)`. -/
noncomputable def rectLoopRestConst (N R T : ℕ) : ℝ :=
  Real.exp (((21 * (4 * (R : ℝ) + 3) * (4 * (T : ℝ) + 3)) / 16) * stage1CancelRate N)

/-- Explicit `(L, β)`-independent polynomial prefactor in the sharp perimeter-degree
`2 N² (R + T)` Bochner–Fourier inequality
`(C_{W_{R × T}}(0))² ≤ rectLoopSharpPolyConst N R T * β ^ (2 * N ^ 2 * (R + T)) * C_{W_{R × T}}(1)`. -/
noncomputable def rectLoopSharpPolyConst (N R T : ℕ) : ℝ :=
  Real.exp (4 * ((R + T : ℕ) : ℝ)) *
    (2 + 2 * ((2 * (N : ℝ)) ^ (3 * (2 * (R + T))) / ((N : ℝ) ^ 2))) *
    rectLoopRestConst N R T

/-- Explicit `(M, β)`-independent polynomial prefactor for the `k`-scale coarse effective-RG
spatial plaquette (`R = T = 2^k`, degree `4 * 2^k * N^2`). -/
noncomputable def coarsePlaqSharpPolyConst (N k : ℕ) : ℝ :=
  rectLoopSharpPolyConst N (2 ^ k) (2 ^ k)

/-- Explicit `(M, β)`-independent `2^k`-perimeter variance prefactor
`((2^k + (2^k - 1)) * (N^2 - 1)) / (2304 * N^2)` for the `k`-scale coarse effective-RG spatial
plaquette `zeroSliceSpatialPlaquette y` (`y 0 = 0`). -/
noncomputable def coarsePlaqVarianceConst (N k : ℕ) : ℝ :=
  ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) * (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2))

private theorem rectLoopRestConst_pos_m46 (N R T : ℕ) : 0 < rectLoopRestConst N R T := by
  unfold rectLoopRestConst
  exact Real.exp_pos _

private theorem rectLoopSharpPolyConst_pos_m46 {N : ℕ} (hN : 1 ≤ N) (R T : ℕ) :
    0 < rectLoopSharpPolyConst N R T := by
  unfold rectLoopSharpPolyConst
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmid : (0 : ℝ) < 2 + 2 * ((2 * (N : ℝ)) ^ (3 * (2 * (R + T))) / ((N : ℝ) ^ 2)) := by
    positivity
  exact mul_pos (mul_pos (Real.exp_pos _) hmid) (rectLoopRestConst_pos_m46 N R T)

private theorem coarsePlaqSharpPolyConst_pos_m46 {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    0 < coarsePlaqSharpPolyConst N k :=
  rectLoopSharpPolyConst_pos_m46 hN (2 ^ k) (2 ^ k)

private theorem coarsePlaqVarianceConst_pos_m46 {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    0 < coarsePlaqVarianceConst N k := by
  unfold coarsePlaqVarianceConst
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hp_pos : (0 : ℝ) < ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN21 : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  exact mul_pos hp_pos (div_pos hN21 (by positivity))

private def signedLinkEval {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (step : Link4D L × Bool) : SUN N :=
  if step.2 then (U step.1)⁻¹ else U step.1

private def signedLinkProd {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) : List (Link4D L × Bool) → SUN N
  | [] => 1
  | step :: rest => signedLinkEval U step * signedLinkProd U rest

private theorem signedLinkProd_append_m46 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (l₁ l₂ : List (Link4D L × Bool)) :
    signedLinkProd U (l₁ ++ l₂) = signedLinkProd U l₁ * signedLinkProd U l₂ := by
  induction l₁ with
  | nil => simp [signedLinkProd]
  | cons s rest ih =>
      simp only [List.cons_append, signedLinkProd, ih, mul_assoc]

private def reverseInvList {L : Fin 4 → ℕ} :
    List (Link4D L × Bool) → List (Link4D L × Bool)
  | [] => []
  | (e, b) :: rest => reverseInvList rest ++ [(e, !b)]

private theorem signedLinkProd_reverseInvList_m46 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (l : List (Link4D L × Bool)) :
    signedLinkProd U (reverseInvList l) = (signedLinkProd U l)⁻¹ := by
  induction l with
  | nil => simp [reverseInvList, signedLinkProd]
  | cons s rest ih =>
      rcases s with ⟨e, b⟩
      simp only [reverseInvList, signedLinkProd_append_m46, ih, signedLinkProd, mul_one,
        _root_.mul_inv_rev]
      congr 1
      cases b <;> simp [signedLinkEval]

private def forwardEdgeList {L : Fin 4 → ℕ} (z : Site4D L) (μ : Fin 4) :
    ℕ → List (Link4D L × Bool)
  | 0 => []
  | m + 1 => forwardEdgeList z μ m ++ [((shiftSiteN z μ m, μ), false)]

private theorem signedLinkProd_forwardEdgeList_m46 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (z : Site4D L) (μ : Fin 4) (m : ℕ) :
    signedLinkProd U (forwardEdgeList z μ m) = lineHolonomy z μ m U := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [forwardEdgeList, signedLinkProd_append_m46, ih, signedLinkProd,
        signedLinkEval, Bool.false_eq_true, ↓reduceIte, mul_one]
      rfl

private theorem length_reverseInvList_m46 {L : Fin 4 → ℕ}
    (l : List (Link4D L × Bool)) :
    (reverseInvList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
      rcases s with ⟨e, b⟩
      simp [reverseInvList, ih]

private theorem map_fst_reverseInvList_m46 {L : Fin 4 → ℕ}
    (l : List (Link4D L × Bool)) :
    (reverseInvList l).map Prod.fst = (l.map Prod.fst).reverse := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
      rcases s with ⟨e, b⟩
      simp [reverseInvList, ih]

private theorem length_forwardEdgeList_m46 {L : Fin 4 → ℕ}
    (z : Site4D L) (μ : Fin 4) (m : ℕ) :
    (forwardEdgeList z μ m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [forwardEdgeList, ih]

private theorem shiftSiteN_coord_self_m46 {L : Fin 4 → ℕ}
    (z : Site4D L) (μ : Fin 4) (m : ℕ) :
    shiftSiteN z μ m μ = z μ + (m : ZMod (L μ)) := by
  induction m with
  | zero => simp [shiftSiteN]
  | succ m ih =>
      change shiftSite (shiftSiteN z μ m) μ μ = z μ + ((m + 1 : ℕ) : ZMod (L μ))
      simp only [shiftSite, Function.update_self, ih, Nat.cast_add, Nat.cast_one, add_assoc]

private theorem shiftSiteN_coord_other_m46 {L : Fin 4 → ℕ}
    (z : Site4D L) (μ ν : Fin 4) (h : ν ≠ μ) (m : ℕ) :
    shiftSiteN z μ m ν = z ν := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change shiftSite (shiftSiteN z μ m) μ ν = z ν
      simp [shiftSite, Function.update_of_ne h, ih]

private theorem mem_map_fst_forwardEdgeList_m46 {L : Fin 4 → ℕ}
    (z : Site4D L) (μ : Fin 4) (m : ℕ) (e : Link4D L) :
    e ∈ (forwardEdgeList z μ m).map Prod.fst ↔
      ∃ i < m, e = (shiftSiteN z μ i, μ) := by
  induction m with
  | zero => simp [forwardEdgeList]
  | succ m ih =>
      simp only [forwardEdgeList, List.map_append, List.mem_append, ih, List.map_cons,
        List.map_nil, List.mem_singleton]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by omega, rfl⟩
        · exact ⟨m, by omega, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact Or.inl ⟨i, hlt, rfl⟩
        · exact Or.inr rfl

private theorem zmod_natCast_inj_of_lt_m46 {K : ℕ} [NeZero K]
    {a b : ℕ} (ha : a < K) (hb : b < K)
    (heq : (a : ZMod K) = (b : ZMod K)) : a = b := by
  have hva := ZMod.val_natCast_of_lt ha
  have hvb := ZMod.val_natCast_of_lt hb
  rw [← hva, ← hvb, heq]

private theorem nodup_map_fst_forwardEdgeList_m46 {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (z : Site4D L) (μ : Fin 4) {m : ℕ} (hm : m ≤ L μ) :
    ((forwardEdgeList z μ m).map Prod.fst).Nodup := by
  induction m with
  | zero => simp [forwardEdgeList]
  | succ m ih =>
      simp only [forwardEdgeList, List.map_append, List.map_cons, List.map_nil,
        List.nodup_append, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_self, true_and]
      refine ⟨ih (by omega), ?_⟩
      intro x hx y hy
      rw [List.mem_singleton] at hy
      subst hy
      rw [mem_map_fst_forwardEdgeList_m46] at hx
      rcases hx with ⟨i, hi, rfl⟩
      intro heq
      have hcoord := congrArg (fun l : Link4D L => l.1 μ) heq
      simp only [shiftSiteN_coord_self_m46, add_right_inj] at hcoord
      have him : i = m := zmod_natCast_inj_of_lt_m46 (by omega) (by omega) hcoord
      omega

private def rectBoundaryList {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) : List (Link4D L × Bool) :=
  (forwardEdgeList x₀ μ R ++ forwardEdgeList (shiftSiteN x₀ μ R) ν T) ++
    (reverseInvList (forwardEdgeList (shiftSiteN x₀ ν T) μ R) ++
      reverseInvList (forwardEdgeList x₀ ν T))

private theorem signedLinkProd_rectBoundaryList_m46 {N : ℕ} {L : Fin 4 → ℕ}
    (U : GaugeConfig N L) (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) :
    signedLinkProd U (rectBoundaryList x₀ μ ν R T) =
      planarRectLoopHolonomy x₀ μ ν R T U := by
  unfold rectBoundaryList planarRectLoopHolonomy
  simp only [signedLinkProd_append_m46, signedLinkProd_forwardEdgeList_m46,
    signedLinkProd_reverseInvList_m46, mul_assoc]

private theorem length_rectBoundaryList_m46 {L : Fin 4 → ℕ}
    (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) :
    (rectBoundaryList x₀ μ ν R T).length = 2 * (R + T) := by
  unfold rectBoundaryList
  simp only [List.length_append, length_reverseInvList_m46, length_forwardEdgeList_m46]
  omega

private theorem nodup_map_fst_rectBoundaryList_m46 {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    (x₀ : Site4D L) {μ ν : Fin 4} (hμν : μ ≠ ν) {R T : ℕ}
    (hR1 : 1 ≤ R) (hRL : R < L μ) (hT1 : 1 ≤ T) (hTL : T < L ν) :
    ((rectBoundaryList x₀ μ ν R T).map Prod.fst).Nodup := by
  unfold rectBoundaryList
  simp only [List.map_append, map_fst_reverseInvList_m46]
  have hnbot := nodup_map_fst_forwardEdgeList_m46 x₀ μ (le_of_lt hRL)
  have hnright := nodup_map_fst_forwardEdgeList_m46 (shiftSiteN x₀ μ R) ν (le_of_lt hTL)
  have hntop : (((forwardEdgeList (shiftSiteN x₀ ν T) μ R).map Prod.fst).reverse).Nodup :=
    List.nodup_reverse.mpr
      (nodup_map_fst_forwardEdgeList_m46 (shiftSiteN x₀ ν T) μ (le_of_lt hRL))
  have hnleft : (((forwardEdgeList x₀ ν T).map Prod.fst).reverse).Nodup :=
    List.nodup_reverse.mpr
      (nodup_map_fst_forwardEdgeList_m46 x₀ ν (le_of_lt hTL))
  have h12 : ((forwardEdgeList x₀ μ R).map Prod.fst ++
      (forwardEdgeList (shiftSiteN x₀ μ R) ν T).map Prod.fst).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnbot, hnright, fun e₁ h1 e₂ h2 heq => ?_⟩
    rcases (mem_map_fst_forwardEdgeList_m46 _ _ _ _).mp h1 with ⟨_, _, rfl⟩
    rcases (mem_map_fst_forwardEdgeList_m46 _ _ _ _).mp h2 with ⟨_, _, rfl⟩
    exact hμν (congrArg Prod.snd heq)
  have h34 : ((((forwardEdgeList (shiftSiteN x₀ ν T) μ R).map Prod.fst).reverse) ++
      (((forwardEdgeList x₀ ν T).map Prod.fst).reverse)).Nodup := by
    rw [List.nodup_append]
    refine ⟨hntop, hnleft, fun e₁ h1 e₂ h2 heq => ?_⟩
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m46] at h1 h2
    rcases h1 with ⟨_, _, rfl⟩
    rcases h2 with ⟨_, _, rfl⟩
    exact hμν (congrArg Prod.snd heq)
  rw [List.nodup_append]
  refine ⟨h12, h34, fun e₁ h12m e₂ h34m heq => ?_⟩
  rw [List.mem_append] at h12m h34m
  rcases h12m with hbot | hright <;> rcases h34m with htop | hleft
  · -- `E_bot` vs `E_top`: differ in coordinate `ν` by `T ≠ 0`
    rw [mem_map_fst_forwardEdgeList_m46] at hbot
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m46] at htop
    rcases hbot with ⟨i₁, _, rfl⟩
    rcases htop with ⟨i₂, _, rfl⟩
    have hcoord := congrArg (fun l : Link4D L => l.1 ν) heq
    simp only [shiftSiteN_coord_other_m46 _ μ ν hμν.symm, shiftSiteN_coord_self_m46] at hcoord
    have hT0 : (0 : ZMod (L ν)) = (T : ZMod (L ν)) := by
      have := congrArg (fun z => z - x₀ ν) hcoord
      simpa using this
    have := zmod_natCast_inj_of_lt_m46 (K := L ν) (a := 0) (b := T) (by omega) hTL
      (by simpa using hT0)
    omega
  · -- `E_bot` vs `E_left`: direction `μ ≠ ν`
    rw [mem_map_fst_forwardEdgeList_m46] at hbot
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m46] at hleft
    rcases hbot with ⟨_, _, rfl⟩
    rcases hleft with ⟨_, _, rfl⟩
    exact hμν (congrArg Prod.snd heq)
  · -- `E_right` vs `E_top`: direction `ν ≠ μ`
    rw [mem_map_fst_forwardEdgeList_m46] at hright
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m46] at htop
    rcases hright with ⟨_, _, rfl⟩
    rcases htop with ⟨_, _, rfl⟩
    exact hμν.symm (congrArg Prod.snd heq)
  · -- `E_right` vs `E_left`: differ in coordinate `μ` by `R ≠ 0`
    rw [mem_map_fst_forwardEdgeList_m46] at hright
    rw [List.mem_reverse, mem_map_fst_forwardEdgeList_m46] at hleft
    rcases hright with ⟨j₁, _, rfl⟩
    rcases hleft with ⟨j₂, _, rfl⟩
    have hcoord := congrArg (fun l : Link4D L => l.1 μ) heq
    simp only [shiftSiteN_coord_other_m46 _ ν μ hμν, shiftSiteN_coord_self_m46] at hcoord
    have hR0 : (R : ZMod (L μ)) = (0 : ZMod (L μ)) := by
      have := congrArg (fun z => z - x₀ μ) hcoord
      simpa using this
    have := zmod_natCast_inj_of_lt_m46 (K := L μ) (a := R) (b := 0) hRL (by omega)
      (by simpa using hR0)
    omega

private theorem sun_inv_entry_eq_star_m46 {N : ℕ} (W : SUN N) (i j : Fin N) :
    ((W⁻¹).1 i j) = star (W.1 j i) := by
  have hu : W.1 * star W.1 = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  have hinv : (W⁻¹).1 * W.1 = 1 := congrArg Subtype.val (inv_mul_cancel W)
  have hmat : (W⁻¹).1 = star W.1 := by
    calc (W⁻¹).1 = (W⁻¹).1 * 1 := (Matrix.mul_one _).symm
      _ = (W⁻¹).1 * (W.1 * star W.1) := by rw [hu]
      _ = ((W⁻¹).1 * W.1) * star W.1 := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * star W.1 := by rw [hinv]
      _ = star W.1 := Matrix.one_mul _
  rw [hmat, Matrix.star_apply]

private theorem pcOfZeroSliceLink_inj_m46 {L : Fin 4 → ℕ} (M : ℕ)
    {y₁ y₂ : Site4D L} {hy1 : y₁ 0 = 0} {hy2 : y₂ 0 = 0}
    {μ₁ μ₂ : Fin 4} {hμ1 : μ₁ ≠ 0} {hμ2 : μ₂ ≠ 0}
    (heq : pcOfZeroSliceLink M y₁ hy1 hμ1 = pcOfZeroSliceLink M y₂ hy2 hμ2) :
    (y₁, μ₁) = (y₂, μ₂) := by
  have h1 : (pcOfZeroSliceLink M y₁ hy1 hμ1).1.1.1 =
      (pcOfZeroSliceLink M y₂ hy2 hμ2).1.1.1 :=
    congrArg (fun pc : CrossingPlaqSub M L => pc.1.1.1) heq
  have h2 : (pcOfZeroSliceLink M y₁ hy1 hμ1).1.1.2.2 =
      (pcOfZeroSliceLink M y₂ hy2 hμ2).1.1.2.2 :=
    congrArg (fun pc : CrossingPlaqSub M L => pc.1.1.2.2) heq
  exact Prod.ext h1 h2

private theorem signedLinkEval_entry_cPart_m46
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    {S : Finset (CrossingPlaqSub M L)} [DecidableEq (SubCrossEntryIdx N M L S)]
    (step : Link4D L × Bool) (he0 : step.1.1 0 = 0) (heμ : step.1.2 ≠ 0)
    (hpc : pcOfZeroSliceLink M step.1.1 he0 heμ ∈ S)
    (i j : Fin N) (p : Fin 2) :
    ∃ (sgn : ℝ) (γ : SubCrossEntryIdx N M L S),
      |sgn| = 1 ∧
      γ.1.1 = pcOfZeroSliceLink M step.1.1 he0 heμ ∧
      ∀ uP : LinkPosSub M L → SUN N,
        cPart p
          ((signedLinkEval
              (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) step).1 i j) =
          sgn * subCrossEntryFn heven hM2 γ uP := by
  rcases step with ⟨⟨y, μ⟩, inv⟩
  dsimp only at he0 heμ hpc ⊢
  let pc := pcOfZeroSliceLink M y he0 heμ
  cases inv
  · refine ⟨1, (⟨pc, hpc⟩, i, j, p), by norm_num, rfl, fun uP => ?_⟩
    unfold signedLinkEval subCrossEntryFn crossEntryFn
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    rw [shifted_pairLinkCfg_zeroSliceLink heven hM2 uP y he0 heμ]
  · by_cases hp0 : p = 0
    · subst hp0
      refine ⟨1, (⟨pc, hpc⟩, j, i, 0), by norm_num, rfl, fun uP => ?_⟩
      unfold signedLinkEval subCrossEntryFn crossEntryFn
      simp only [↓reduceIte, one_mul]
      rw [shifted_pairLinkCfg_zeroSliceLink heven hM2 uP y he0 heμ,
        sun_inv_entry_eq_star_m46]
      dsimp only [pc]
      simp [cPart]
    · have hp1 : p = 1 := by fin_cases p <;> tauto
      subst hp1
      refine ⟨-1, (⟨pc, hpc⟩, j, i, 1), by norm_num, rfl, fun uP => ?_⟩
      unfold signedLinkEval subCrossEntryFn crossEntryFn
      simp only [↓reduceIte]
      rw [shifted_pairLinkCfg_zeroSliceLink heven hM2 uP y he0 heμ,
        sun_inv_entry_eq_star_m46]
      dsimp only [pc]
      simp [cPart]

private theorem signedLinkProd_entry_monomial_expansion_m46
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) [DecidableEq (SubCrossEntryIdx N M L S)] :
    ∀ (l : List (Link4D L × Bool)),
      l ≠ [] →
      (l.map Prod.fst).Nodup →
      (∀ s ∈ l, ∃ (he0 : s.1.1 0 = 0) (heμ : s.1.2 ≠ 0),
        pcOfZeroSliceLink M s.1.1 he0 heμ ∈ S) →
      ∀ (i₀ j₀ : Fin N) (p : Fin 2),
        ∃ terms : List (ℝ × Finset (SubCrossEntryIdx N M L S)),
          terms.length ≤ (2 * N) ^ (l.length - 1) ∧
          (∀ t ∈ terms,
            |t.1| = 1 ∧
            t.2.card = l.length ∧
            ∀ γ ∈ t.2, ∃ s ∈ l, ∃ (he0 : s.1.1 0 = 0) (heμ : s.1.2 ≠ 0),
              γ.1.1 = pcOfZeroSliceLink M s.1.1 he0 heμ) ∧
          ∀ uP : LinkPosSub M L → SUN N,
            cPart p
              ((signedLinkProd
                  (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) l).1 i₀ j₀) =
              (terms.map (fun t =>
                t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hM2 γ uP)).sum := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons s rest ih =>
      intro _ hnd hmemS i₀ j₀ p
      rcases hmemS s List.mem_cons_self with ⟨hs0, hsμ, hspc⟩
      by_cases hrest_nil : rest = []
      · subst hrest_nil
        rcases signedLinkEval_entry_cPart_m46 heven hM2 s hs0 hsμ hspc i₀ j₀ p with
          ⟨sgn, γ₀, hsgn, hγpc, heval⟩
        refine ⟨[(sgn, {γ₀})], ?_, ?_, ?_⟩
        · simp
        · intro t ht
          rw [List.mem_singleton] at ht
          subst ht
          refine ⟨hsgn, Finset.card_singleton γ₀, fun γ hγ => ?_⟩
          rw [Finset.mem_singleton] at hγ
          subst hγ
          exact ⟨s, List.mem_cons_self, hs0, hsμ, hγpc⟩
        · intro uP
          simp only [signedLinkProd, mul_one, List.map_cons, List.map_nil,
            Finset.prod_singleton, List.sum_cons, List.sum_nil, add_zero]
          exact heval uP
      · rw [List.map_cons, List.nodup_cons] at hnd
        rcases hnd with ⟨hs_not_in_rest, hnd_rest⟩
        have hmem_rest : ∀ s' ∈ rest, ∃ (he0 : s'.1.1 0 = 0) (heμ : s'.1.2 ≠ 0),
            pcOfZeroSliceLink M s'.1.1 he0 heμ ∈ S :=
          fun s' hs' => hmemS s' (List.mem_cons_of_mem s hs')
        -- For each intermediate index `k : Fin N` and `q : Fin 2`, grab `ih` on `rest`:
        have hhead0 := fun k : Fin N =>
          signedLinkEval_entry_cPart_m46 heven hM2 s hs0 hsμ hspc i₀ k 0
        have hhead1 := fun k : Fin N =>
          signedLinkEval_entry_cPart_m46 heven hM2 s hs0 hsμ hspc i₀ k 1
        have htail0 := fun k : Fin N =>
          ih hrest_nil hnd_rest hmem_rest k j₀ 0
        have htail1 := fun k : Fin N =>
          ih hrest_nil hnd_rest hmem_rest k j₀ 1
        choose sgnA0 γA0 hsgnA0 hpcA0 hevalA0 using hhead0
        choose sgnA1 γA1 hsgnA1 hpcA1 hevalA1 using hhead1
        choose T0 hlenT0 hpropT0 hevalT0 using htail0
        choose T1 hlenT1 hpropT1 hevalT1 using htail1
        -- Build combined term list across `k ∈ List.finRange N`:
        let mkPairList : Fin N → List (ℝ × Finset (SubCrossEntryIdx N M L S)) := fun k =>
          if p = 0 then
            (T0 k).map (fun t => (sgnA0 k * t.1, insert (γA0 k) t.2)) ++
              (T1 k).map (fun t => (-(sgnA1 k * t.1), insert (γA1 k) t.2))
          else
            (T1 k).map (fun t => (sgnA0 k * t.1, insert (γA0 k) t.2)) ++
              (T0 k).map (fun t => (sgnA1 k * t.1, insert (γA1 k) t.2))
        let allTerms := (List.finRange N).flatMap mkPairList
        have hnot_mem_J : ∀ (γh : SubCrossEntryIdx N M L S),
            γh.1.1 = pcOfZeroSliceLink M s.1.1 hs0 hsμ →
            ∀ {J : Finset (SubCrossEntryIdx N M L S)},
              (∀ γ ∈ J, ∃ s' ∈ rest, ∃ (he0 : s'.1.1 0 = 0) (heμ : s'.1.2 ≠ 0),
                γ.1.1 = pcOfZeroSliceLink M s'.1.1 he0 heμ) →
              γh ∉ J := by
          intro γh hγh J hJ hmem
          rcases hJ γh hmem with ⟨s', hs'_mem, he0', heμ', hpc'⟩
          have hlink_eq : (s.1.1, s.1.2) = (s'.1.1, s'.1.2) :=
            pcOfZeroSliceLink_inj_m46 M (hγh.symm.trans hpc')
          have hfst_eq : s.1 = s'.1 := Prod.ext (congrArg Prod.fst hlink_eq)
            (congrArg Prod.snd hlink_eq)
          exact hs_not_in_rest (hfst_eq ▸ List.mem_map_of_mem (f := Prod.fst) hs'_mem)
        refine ⟨allTerms, ?_, ?_, ?_⟩
        · -- Length bound: `allTerms.length ≤ N * (2 * (2 * N)^(rest.length - 1)) = (2 * N)^rest.length`
          have hrest_pos : 1 ≤ rest.length := List.length_pos_iff.mpr hrest_nil
          have hpair_len : ∀ k : Fin N, (mkPairList k).length ≤ 2 * (2 * N) ^ (rest.length - 1) := by
            intro k
            dsimp only [mkPairList]
            by_cases hp0 : p = 0
            · simp only [hp0, ↓reduceIte, List.length_append, List.length_map]
              have h0 := hlenT0 k; have h1 := hlenT1 k; omega
            · simp only [hp0, ↓reduceIte, List.length_append, List.length_map]
              have h0 := hlenT0 k; have h1 := hlenT1 k; omega
          have hflat_le :
              ∀ ks : List (Fin N),
                (ks.flatMap mkPairList).length ≤ ks.length * (2 * (2 * N) ^ (rest.length - 1)) := by
            intro ks
            induction ks with
            | nil => simp
            | cons k ks' ihk =>
                simp only [List.flatMap_cons, List.length_append, List.length_cons]
                have hk := hpair_len k
                nlinarith
          have htot := hflat_le (List.finRange N)
          rw [List.length_finRange] at htot
          calc allTerms.length
              ≤ N * (2 * (2 * N) ^ (rest.length - 1)) := htot
            _ = (2 * N) * (2 * N) ^ (rest.length - 1) := by ring
            _ = (2 * N) ^ ((rest.length - 1) + 1) := (pow_succ' (2 * N) (rest.length - 1)).symm
            _ = (2 * N) ^ ((s :: rest).length - 1) := by
                congr 1; simp only [List.length_cons]; omega
        · -- Term invariants: `|t.1| = 1`, `t.2.card = (s :: rest).length`, and `γ.1.1` membership
          intro t ht
          dsimp only [allTerms] at ht
          rw [List.mem_flatMap] at ht
          rcases ht with ⟨k, _, htk⟩
          dsimp only [mkPairList] at htk
          by_cases hp0 : p = 0
          · simp only [hp0, ↓reduceIte, List.mem_append, List.mem_map] at htk
            rcases htk with ⟨t₀, ht₀, rfl⟩ | ⟨t₁, ht₁, rfl⟩
            · rcases hpropT0 k t₀ ht₀ with ⟨ha, hcard, hdom⟩
              have hnm := hnot_mem_J (γA0 k) (hpcA0 k) hdom
              refine ⟨by rw [abs_mul, hsgnA0 k, ha, mul_one], ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hnm, hcard]; rfl
              · intro γ hγ
                rcases Finset.mem_insert.mp hγ with rfl | hγ'
                · exact ⟨s, List.mem_cons_self, hs0, hsμ, hpcA0 k⟩
                · rcases hdom γ hγ' with ⟨s', hs', h1, h2, h3⟩
                  exact ⟨s', List.mem_cons_of_mem s hs', h1, h2, h3⟩
            · rcases hpropT1 k t₁ ht₁ with ⟨ha, hcard, hdom⟩
              have hnm := hnot_mem_J (γA1 k) (hpcA1 k) hdom
              refine ⟨by rw [abs_neg, abs_mul, hsgnA1 k, ha, mul_one], ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hnm, hcard]; rfl
              · intro γ hγ
                rcases Finset.mem_insert.mp hγ with rfl | hγ'
                · exact ⟨s, List.mem_cons_self, hs0, hsμ, hpcA1 k⟩
                · rcases hdom γ hγ' with ⟨s', hs', h1, h2, h3⟩
                  exact ⟨s', List.mem_cons_of_mem s hs', h1, h2, h3⟩
          · simp only [hp0, ↓reduceIte, List.mem_append, List.mem_map] at htk
            rcases htk with ⟨t₁, ht₁, rfl⟩ | ⟨t₀, ht₀, rfl⟩
            · rcases hpropT1 k t₁ ht₁ with ⟨ha, hcard, hdom⟩
              have hnm := hnot_mem_J (γA0 k) (hpcA0 k) hdom
              refine ⟨by rw [abs_mul, hsgnA0 k, ha, mul_one], ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hnm, hcard]; rfl
              · intro γ hγ
                rcases Finset.mem_insert.mp hγ with rfl | hγ'
                · exact ⟨s, List.mem_cons_self, hs0, hsμ, hpcA0 k⟩
                · rcases hdom γ hγ' with ⟨s', hs', h1, h2, h3⟩
                  exact ⟨s', List.mem_cons_of_mem s hs', h1, h2, h3⟩
            · rcases hpropT0 k t₀ ht₀ with ⟨ha, hcard, hdom⟩
              have hnm := hnot_mem_J (γA1 k) (hpcA1 k) hdom
              refine ⟨by rw [abs_mul, hsgnA1 k, ha, mul_one], ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hnm, hcard]; rfl
              · intro γ hγ
                rcases Finset.mem_insert.mp hγ with rfl | hγ'
                · exact ⟨s, List.mem_cons_self, hs0, hsμ, hpcA1 k⟩
                · rcases hdom γ hγ' with ⟨s', hs', h1, h2, h3⟩
                  exact ⟨s', List.mem_cons_of_mem s hs', h1, h2, h3⟩
        · -- Pointwise evaluation identity
          intro uP
          let U1 := timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))
          let fEval : ℝ × Finset (SubCrossEntryIdx N M L S) → ℝ := fun t =>
            t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hM2 γ uP
          have hflat_sum :
              ∀ ks : List (Fin N),
                ((ks.flatMap mkPairList).map fEval).sum =
                  (ks.map (fun k => ((mkPairList k).map fEval).sum)).sum := by
            intro ks
            induction ks with
            | nil => simp
            | cons k ks' ihk =>
                simp [List.flatMap_cons, List.map_append, List.sum_append, ihk]
          have hmul_sum :
              ∀ (c : ℝ) (γh : SubCrossEntryIdx N M L S)
                (ts : List (ℝ × Finset (SubCrossEntryIdx N M L S))),
                (∀ t ∈ ts, γh ∉ t.2) →
                ((ts.map (fun t => (c * t.1, insert γh t.2))).map fEval).sum =
                  (c * subCrossEntryFn heven hM2 γh uP) * (ts.map fEval).sum := by
            intro c γh ts hnm_ts
            induction ts with
            | nil => simp
            | cons t₀ ts' iht =>
                have hnm₀ : γh ∉ t₀.2 := hnm_ts t₀ List.mem_cons_self
                have hnm_rest : ∀ t ∈ ts', γh ∉ t.2 :=
                  fun t ht => hnm_ts t (List.mem_cons_of_mem t₀ ht)
                simp only [List.map_cons, List.sum_cons, iht hnm_rest]
                dsimp only [fEval]
                rw [Finset.prod_insert hnm₀]
                ring
          have hpair_eval : ∀ k : Fin N,
              ((mkPairList k).map fEval).sum =
                cPart p (((signedLinkEval U1 s).1 i₀ k) *
                  ((signedLinkProd U1 rest).1 k j₀)) := by
            intro k
            have hnm00 : ∀ t ∈ T0 k, γA0 k ∉ t.2 := fun t ht =>
              hnot_mem_J (γA0 k) (hpcA0 k) (hpropT0 k t ht).2.2
            have hnm11 : ∀ t ∈ T1 k, γA1 k ∉ t.2 := fun t ht =>
              hnot_mem_J (γA1 k) (hpcA1 k) (hpropT1 k t ht).2.2
            have hnm01 : ∀ t ∈ T1 k, γA0 k ∉ t.2 := fun t ht =>
              hnot_mem_J (γA0 k) (hpcA0 k) (hpropT1 k t ht).2.2
            have hnm10 : ∀ t ∈ T0 k, γA1 k ∉ t.2 := fun t ht =>
              hnot_mem_J (γA1 k) (hpcA1 k) (hpropT0 k t ht).2.2
            dsimp only [mkPairList]
            by_cases hp0 : p = 0
            · subst hp0
              simp only [↓reduceIte, List.map_append, List.sum_append]
              have hneg_eq :
                  (T1 k).map (fun t => (-(sgnA1 k * t.1), insert (γA1 k) t.2)) =
                    (T1 k).map (fun t => ((-sgnA1 k) * t.1, insert (γA1 k) t.2)) := by
                refine List.map_congr_left fun t _ => Prod.ext (by ring) rfl
              rw [hneg_eq,
                hmul_sum (sgnA0 k) (γA0 k) (T0 k) hnm00,
                hmul_sum (-sgnA1 k) (γA1 k) (T1 k) hnm11]
              have ha0 := hevalA0 k uP
              have ha1 := hevalA1 k uP
              have hb0 := hevalT0 k uP
              have hb1 := hevalT1 k uP
              dsimp only [U1, fEval] at ha0 ha1 hb0 hb1 ⊢
              rw [← hb0, ← hb1]
              have hneg_mul : (-sgnA1 k) * subCrossEntryFn heven hM2 (γA1 k) uP =
                  -(sgnA1 k * subCrossEntryFn heven hM2 (γA1 k) uP) := by ring
              rw [hneg_mul, ← ha0, ← ha1]
              simp only [cPart, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, Complex.mul_re]
              ring
            · have hp1 : p = 1 := by fin_cases p <;> tauto
              subst hp1
              simp only [show ¬((1 : Fin 2) = 0) by decide, ↓reduceIte,
                List.map_append, List.sum_append,
                hmul_sum (sgnA0 k) (γA0 k) (T1 k) hnm01,
                hmul_sum (sgnA1 k) (γA1 k) (T0 k) hnm10]
              have ha0 := hevalA0 k uP
              have ha1 := hevalA1 k uP
              have hb0 := hevalT0 k uP
              have hb1 := hevalT1 k uP
              dsimp only [U1, fEval] at ha0 ha1 hb0 hb1 ⊢
              rw [← hb0, ← hb1, ← ha0, ← ha1]
              simp only [cPart, ↓reduceIte, show ¬((1 : Fin 2) = 0) by decide, Complex.mul_im]
          dsimp only [allTerms]
          rw [hflat_sum]
          have hmap_congr :
              (List.finRange N).map (fun k => ((mkPairList k).map fEval).sum) =
                (List.finRange N).map (fun k =>
                  cPart p (((signedLinkEval U1 s).1 i₀ k) *
                    ((signedLinkProd U1 rest).1 k j₀))) :=
            List.map_congr_left fun k _ => hpair_eval k
          rw [hmap_congr, ← Fin.sum_univ_def]
          change cPart p (((signedLinkEval U1 s * signedLinkProd U1 rest).1) i₀ j₀) = _
          have hval : (signedLinkEval U1 s * signedLinkProd U1 rest).1 i₀ j₀ =
              ∑ k : Fin N, (signedLinkEval U1 s).1 i₀ k * (signedLinkProd U1 rest).1 k j₀ :=
            Matrix.mul_apply
          rw [hval]
          by_cases hp0 : p = 0
          · subst hp0; simp [cPart, Complex.re_sum]
          · have hp1 : p = 1 := by fin_cases p <;> tauto
            subst hp1; simp [cPart, Complex.im_sum]

private theorem continuous_add_fn_m46
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x + g x) :=
  hf.add hg

private theorem continuous_sub_fn_m46
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x - g x) :=
  hf.sub hg

private theorem continuous_mul_fn_m46
    {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x : X => f x * g x) :=
  hf.mul hg

private theorem continuous_const_mul_fn_m46
    {X : Type*} [TopologicalSpace X] (c : ℝ) {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x : X => c * f x) :=
  continuous_const.mul hf

private theorem continuous_sq_fn_m46
    {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x : X => (f x) ^ 2) :=
  hf.pow 2

private theorem restPair_one_add_m46 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    {g₁ g₂ : (LinkPosSub M L → SUN N) → ℝ} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    restPair heven hM2 S β (fun _ => 1) (fun uP => g₁ uP + g₂ uP) =
      restPair heven hM2 S β (fun _ => 1) g₁ + restPair heven hM2 S β (fun _ => 1) g₂ := by
  let μP : Measure (LinkPosSub M L → SUN N) := Measure.pi fun _ => sunHaar N
  have hker := continuous_restKernel (N := N) heven hM2 S β
  have hi₁ : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
      restKernel heven hM2 S β q.1 q.2 * (1 * g₁ q.1)) (μP.prod μP) :=
    (continuous_mul_fn_m46 hker
      (continuous_const_mul_fn_m46 1 (hg₁.comp continuous_fst))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
      restKernel heven hM2 S β q.1 q.2 * (1 * g₂ q.1)) (μP.prod μP) :=
    (continuous_mul_fn_m46 hker
      (continuous_const_mul_fn_m46 1 (hg₂.comp continuous_fst))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold restPair
  have hpt :
      (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        restKernel heven hM2 S β q.1 q.2 * (1 * (g₁ q.1 + g₂ q.1))) =
      fun q =>
        restKernel heven hM2 S β q.1 q.2 * (1 * g₁ q.1) +
          restKernel heven hM2 S β q.1 q.2 * (1 * g₂ q.1) := by
    funext q; ring
  change (∫ q, restKernel heven hM2 S β q.1 q.2 * (1 * (g₁ q.1 + g₂ q.1)) ∂(μP.prod μP)) /
      partitionFunction N L β =
    (∫ q, restKernel heven hM2 S β q.1 q.2 * (1 * g₁ q.1) ∂(μP.prod μP)) /
      partitionFunction N L β +
    (∫ q, restKernel heven hM2 S β q.1 q.2 * (1 * g₂ q.1) ∂(μP.prod μP)) /
      partitionFunction N L β
  rw [hpt, integral_add hi₁ hi₂, add_div]

private theorem restPair_one_const_mul_m46 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β c : ℝ)
    (g : (LinkPosSub M L → SUN N) → ℝ) :
    restPair heven hM2 S β (fun _ => 1) (fun uP => c * g uP) =
      c * restPair heven hM2 S β (fun _ => 1) g := by
  unfold restPair
  have hpt :
      (fun q : (LinkPosSub M L → SUN N) × (LinkPosSub M L → SUN N) =>
        restKernel heven hM2 S β q.1 q.2 * (1 * (c * g q.1))) =
      fun q => c * (restKernel heven hM2 S β q.1 q.2 * (1 * g q.1)) := by
    funext q; ring
  rw [hpt, integral_const_mul, mul_div_assoc]

private theorem restPair_one_zero_m46 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ) :
    restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 0) = 0 := by
  unfold restPair
  simp only [mul_zero, integral_zero, zero_div]

private theorem abs_restPair_monomial_list_le_m46
    {N : ℕ} (hN : 1 ≤ N) {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) [DecidableEq (SubCrossEntryIdx N M L S)]
    {β : ℝ} (hβ : 2 ≤ β)
    {O : GaugeConfig N L → ℝ} (hO : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O)
    (P : ℕ) :
    let H : (LinkPosSub M L → SUN N) → ℝ := fun uP =>
      O (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) -
        wilsonExpectation N L β O
    let BaseB : ℝ :=
      Real.exp (2 * (S.card : ℝ)) * β ^ (N ^ 2 * S.card) *
        restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 1) *
        sliceConnectedCorrelator N L β O 1
    ∀ terms : List (ℝ × Finset (SubCrossEntryIdx N M L S)),
      (∀ t ∈ terms, |t.1| = 1 ∧ t.2.card = P) →
      Continuous (fun uP =>
        (terms.map (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hM2 γ uP)).sum * H uP) ∧
      |restPair heven hM2 S β (fun _ => 1)
          (fun uP =>
            (terms.map (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hM2 γ uP)).sum * H uP)| ≤
        (terms.length : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
  intro H BaseB terms
  have hH_cont : Continuous H :=
    continuous_sub_fn_m46
      (hO_cont.comp ((continuous_timeShiftConfig 1).comp
        (continuous_pairLinkCfg_one heven hM2)))
      continuous_const
  induction terms with
  | nil =>
      intro _
      simp only [List.map_nil, List.sum_nil, zero_mul, List.length_nil, Nat.cast_zero]
      refine ⟨continuous_const, ?_⟩
      rw [restPair_one_zero_m46, abs_zero]
  | cons t₀ rest ih =>
      intro hprop
      have ht₀ : |t₀.1| = 1 ∧ t₀.2.card = P := hprop t₀ List.mem_cons_self
      rcases ih (fun t ht => hprop t (List.mem_cons_of_mem t₀ ht)) with ⟨hrest_c, hrest_bd⟩
      let m₀ : (LinkPosSub M L → SUN N) → ℝ :=
        fun uP => (∏ γ ∈ t₀.2, subCrossEntryFn heven hM2 γ uP) * H uP
      have hm₀_c : Continuous m₀ :=
        continuous_mul_fn_m46
          (continuous_finsetProd _ fun γ _ => continuous_subCrossEntryFn heven hM2 γ)
          hH_cont
      have hhead_c : Continuous (fun uP => t₀.1 * m₀ uP) :=
        continuous_const_mul_fn_m46 t₀.1 hm₀_c
      have hfn :
          (fun uP =>
            (((t₀ :: rest).map
              (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hM2 γ uP)).sum) * H uP) =
          fun uP => t₀.1 * m₀ uP +
            ((rest.map (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hM2 γ uP)).sum) * H uP := by
        funext uP
        simp only [List.map_cons, List.sum_cons]
        dsimp only [m₀]
        ring
      rw [hfn]
      refine ⟨continuous_add_fn_m46 hhead_c hrest_c, ?_⟩
      rw [restPair_one_add_m46 heven hM2 S β hhead_c hrest_c,
        restPair_one_const_mul_m46 heven hM2 S β t₀.1 m₀]
      have hboch := restPair_one_monomial_sq_le_bochner hN heven hM2 S hβ
        hO hO_gauge hO_cont t₀.2
      dsimp only at hboch
      have hboch_eq :
          Real.exp (2 * (S.card : ℝ)) * (2 * (N : ℝ)) ^ t₀.2.card *
              β ^ (N ^ 2 * S.card) *
              restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 1) *
              sliceConnectedCorrelator N L β O 1 =
            ((2 * (N : ℝ)) ^ P) * BaseB := by
        rw [ht₀.2]; dsimp only [BaseB]; ring
      rw [hboch_eq] at hboch
      have hhead_abs :
          |t₀.1 * restPair heven hM2 S β (fun _ => 1) m₀| ≤
            Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
        rw [abs_mul, ht₀.1, one_mul]
        exact Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hboch)
      calc |t₀.1 * restPair heven hM2 S β (fun _ => 1) m₀ +
              restPair heven hM2 S β (fun _ => 1)
                (fun uP =>
                  ((rest.map
                    (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hM2 γ uP)).sum) * H uP)|
          ≤ |t₀.1 * restPair heven hM2 S β (fun _ => 1) m₀| +
              |restPair heven hM2 S β (fun _ => 1)
                (fun uP =>
                  ((rest.map
                    (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hM2 γ uP)).sum) * H uP)| :=
            abs_add_le _ _
        _ ≤ Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) +
              (rest.length : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) :=
            add_le_add hhead_abs hrest_bd
        _ = ((t₀ :: rest).length : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

private theorem rectBoundaryList_mem_zeroSlice_m46 {L : Fin 4 → ℕ}
    {x₀ : Site4D L} (hx0 : x₀ 0 = 0)
    {μ ν : Fin 4} (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (R T : ℕ) :
    ∀ s ∈ rectBoundaryList x₀ μ ν R T,
      s.1.1 0 = 0 ∧ (s.1.2 = μ ∨ s.1.2 = ν) ∧ s.1.2 ≠ 0 := by
  intro s hs
  have hfst : s.1 ∈ (rectBoundaryList x₀ μ ν R T).map Prod.fst :=
    List.mem_map_of_mem (f := Prod.fst) hs
  unfold rectBoundaryList at hfst
  simp only [List.map_append, map_fst_reverseInvList_m46, List.mem_append,
    List.mem_reverse, mem_map_fst_forwardEdgeList_m46] at hfst
  rcases hfst with (⟨i, _, h1⟩ | ⟨j, _, h2⟩) | (⟨i, _, h3⟩ | ⟨j, _, h4⟩)
  · rw [h1]; dsimp only
    exact ⟨by rw [shiftSiteN_coord_other_m46 _ μ 0 hμ0.symm, hx0], Or.inl rfl, hμ0⟩
  · rw [h2]; dsimp only
    refine ⟨?_, Or.inr rfl, hν0⟩
    rw [shiftSiteN_coord_other_m46 _ ν 0 hν0.symm,
      shiftSiteN_coord_other_m46 _ μ 0 hμ0.symm, hx0]
  · rw [h3]; dsimp only
    refine ⟨?_, Or.inl rfl, hμ0⟩
    rw [shiftSiteN_coord_other_m46 _ μ 0 hμ0.symm,
      shiftSiteN_coord_other_m46 _ ν 0 hν0.symm, hx0]
  · rw [h4]; dsimp only
    exact ⟨by rw [shiftSiteN_coord_other_m46 _ ν 0 hν0.symm, hx0], Or.inr rfl, hν0⟩

private def rectLoopCrossSet_m46 {L : Fin 4 → ℕ} (M : ℕ) [DecidableEq (CrossingPlaqSub M L)]
    (x₀ : Site4D L) (hx0 : x₀ 0 = 0)
    {μ ν : Fin 4} (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (R T : ℕ) :
    Finset (CrossingPlaqSub M L) :=
  ((Finset.range R).image (fun i =>
      pcOfZeroSliceLink M (shiftSiteN x₀ μ i)
        (by rw [shiftSiteN_coord_other_m46 _ μ 0 hμ0.symm, hx0]) hμ0)) ∪
  ((Finset.range T).image (fun j =>
      pcOfZeroSliceLink M (shiftSiteN (shiftSiteN x₀ μ R) ν j)
        (by rw [shiftSiteN_coord_other_m46 _ ν 0 hν0.symm,
              shiftSiteN_coord_other_m46 _ μ 0 hμ0.symm, hx0]) hν0)) ∪
  ((Finset.range R).image (fun i =>
      pcOfZeroSliceLink M (shiftSiteN (shiftSiteN x₀ ν T) μ i)
        (by rw [shiftSiteN_coord_other_m46 _ μ 0 hμ0.symm,
              shiftSiteN_coord_other_m46 _ ν 0 hν0.symm, hx0]) hμ0)) ∪
  ((Finset.range T).image (fun j =>
      pcOfZeroSliceLink M (shiftSiteN x₀ ν j)
        (by rw [shiftSiteN_coord_other_m46 _ ν 0 hν0.symm, hx0]) hν0))

private theorem card_rectLoopCrossSet_le_m46 {L : Fin 4 → ℕ} (M : ℕ)
    [DecidableEq (CrossingPlaqSub M L)]
    (x₀ : Site4D L) (hx0 : x₀ 0 = 0)
    {μ ν : Fin 4} (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (R T : ℕ) :
    (rectLoopCrossSet_m46 M x₀ hx0 hμ0 hν0 R T).card ≤ 2 * (R + T) := by
  let A₁ : Finset (CrossingPlaqSub M L) := (Finset.range R).image (fun i =>
    pcOfZeroSliceLink M (shiftSiteN x₀ μ i)
      (by rw [shiftSiteN_coord_other_m46 _ μ 0 hμ0.symm, hx0]) hμ0)
  let A₂ : Finset (CrossingPlaqSub M L) := (Finset.range T).image (fun j =>
    pcOfZeroSliceLink M (shiftSiteN (shiftSiteN x₀ μ R) ν j)
      (by rw [shiftSiteN_coord_other_m46 _ ν 0 hν0.symm,
            shiftSiteN_coord_other_m46 _ μ 0 hμ0.symm, hx0]) hν0)
  let A₃ : Finset (CrossingPlaqSub M L) := (Finset.range R).image (fun i =>
    pcOfZeroSliceLink M (shiftSiteN (shiftSiteN x₀ ν T) μ i)
      (by rw [shiftSiteN_coord_other_m46 _ μ 0 hμ0.symm,
            shiftSiteN_coord_other_m46 _ ν 0 hν0.symm, hx0]) hμ0)
  let A₄ : Finset (CrossingPlaqSub M L) := (Finset.range T).image (fun j =>
    pcOfZeroSliceLink M (shiftSiteN x₀ ν j)
      (by rw [shiftSiteN_coord_other_m46 _ ν 0 hν0.symm, hx0]) hν0)
  change (A₁ ∪ A₂ ∪ A₃ ∪ A₄).card ≤ 2 * (R + T)
  have h1 : A₁.card ≤ R := le_trans Finset.card_image_le (by simp)
  have h2 : A₂.card ≤ T := le_trans Finset.card_image_le (by simp)
  have h3 : A₃.card ≤ R := le_trans Finset.card_image_le (by simp)
  have h4 : A₄.card ≤ T := le_trans Finset.card_image_le (by simp)
  have u12 : (A₁ ∪ A₂).card ≤ A₁.card + A₂.card := Finset.card_union_le _ _
  have u123 : (A₁ ∪ A₂ ∪ A₃).card ≤ (A₁ ∪ A₂).card + A₃.card := Finset.card_union_le _ _
  have u1234 : (A₁ ∪ A₂ ∪ A₃ ∪ A₄).card ≤ (A₁ ∪ A₂ ∪ A₃).card + A₄.card :=
    Finset.card_union_le _ _
  omega

private theorem rectBoundaryList_pc_mem_rectLoopCrossSet_m46 {L : Fin 4 → ℕ} (M : ℕ)
    [DecidableEq (CrossingPlaqSub M L)]
    (x₀ : Site4D L) (hx0 : x₀ 0 = 0)
    {μ ν : Fin 4} (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (R T : ℕ) :
    ∀ s ∈ rectBoundaryList x₀ μ ν R T,
      ∃ (he0 : s.1.1 0 = 0) (heμ : s.1.2 ≠ 0),
        pcOfZeroSliceLink M s.1.1 he0 heμ ∈ rectLoopCrossSet_m46 M x₀ hx0 hμ0 hν0 R T := by
  intro s hs
  have hfst : s.1 ∈ (rectBoundaryList x₀ μ ν R T).map Prod.fst :=
    List.mem_map_of_mem (f := Prod.fst) hs
  unfold rectBoundaryList at hfst
  simp only [List.map_append, map_fst_reverseInvList_m46, List.mem_append,
    List.mem_reverse, mem_map_fst_forwardEdgeList_m46] at hfst
  rcases hfst with (⟨i, hi, h1⟩ | ⟨j, hj, h2⟩) | (⟨i, hi, h3⟩ | ⟨j, hj, h4⟩)
  · rw [h1]; dsimp only
    refine ⟨by rw [shiftSiteN_coord_other_m46 _ μ 0 hμ0.symm, hx0], hμ0, ?_⟩
    unfold rectLoopCrossSet_m46
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)))
  · rw [h2]; dsimp only
    refine ⟨by rw [shiftSiteN_coord_other_m46 _ ν 0 hν0.symm,
      shiftSiteN_coord_other_m46 _ μ 0 hμ0.symm, hx0], hν0, ?_⟩
    unfold rectLoopCrossSet_m46
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)))
  · rw [h3]; dsimp only
    refine ⟨by rw [shiftSiteN_coord_other_m46 _ μ 0 hμ0.symm,
      shiftSiteN_coord_other_m46 _ ν 0 hν0.symm, hx0], hμ0, ?_⟩
    unfold rectLoopCrossSet_m46
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
  · rw [h4]; dsimp only
    refine ⟨by rw [shiftSiteN_coord_other_m46 _ ν 0 hν0.symm, hx0], hν0, ?_⟩
    unfold rectLoopCrossSet_m46
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)

private theorem restPair_one_finset_sum_m46 {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)]
    {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (S : Finset (CrossingPlaqSub M L)) (β : ℝ)
    {ι : Type*} (s : Finset ι) (g : ι → (LinkPosSub M L → SUN N) → ℝ)
    (hg : ∀ i ∈ s, Continuous (g i)) :
    restPair heven hM2 S β (fun _ => 1) (fun uP => ∑ i ∈ s, g i uP) =
      ∑ i ∈ s, restPair heven hM2 S β (fun _ => 1) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact restPair_one_zero_m46 heven hM2 S β
  | @insert a s ha ih =>
      have ha_c : Continuous (g a) := hg a (Finset.mem_insert_self a s)
      have hs_c : Continuous (fun uP => ∑ i ∈ s, g i uP) :=
        continuous_finsetSum s fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hfn : (fun uP => ∑ i ∈ insert a s, g i uP) =
          fun uP => g a uP + ∑ i ∈ s, g i uP := by
        funext uP; exact Finset.sum_insert ha
      rw [hfn, restPair_one_add_m46 heven hM2 S β ha_c hs_c,
        ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem abs_planarRectWilsonLoopRe_le_one_m46 {N : ℕ} (hN1 : 1 ≤ N)
    {L : Fin 4 → ℕ} (x₀ : Site4D L) (μ ν : Fin 4) (R T : ℕ) (U : GaugeConfig N L) :
    |planarRectWilsonLoopRe x₀ μ ν R T U| ≤ 1 := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold planarRectWilsonLoopRe
  rw [abs_div, abs_of_pos hNr_pos, div_le_one hNr_pos]
  exact abs_re_trace_le_dim_of_mem_unitaryGroup
    ((Matrix.mem_specialUnitaryGroup_iff.mp (planarRectLoopHolonomy x₀ μ ν R T U).2).1)

private theorem planarRectWilsonLoopRe_correlator_zero_sq_le_poly_mul_restPair_one_m46
    {N : ℕ} (hN : 1 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M : ℕ} (heven : L 0 = 2 * M) (hM2 : 2 ≤ M)
    (_hL2 : ∀ α : Fin 4, 2 ≤ L α)
    {β : ℝ} (hβ : 2 ≤ β)
    [DecidableEq (CrossingPlaqSub M L)]
    (x₀ : Site4D L) (hx0 : x₀ 0 = 0)
    {μ ν : Fin 4} (hμ0 : μ ≠ 0) (hν0 : ν ≠ 0) (hμν : μ ≠ ν)
    {R T : ℕ} (hR1 : 1 ≤ R) (hRL : R < L μ) (hT1 : 1 ≤ T) (hTL : T < L ν) :
    let W := planarRectWilsonLoopRe (N := N) x₀ μ ν R T
    let S := rectLoopCrossSet_m46 M x₀ hx0 hμ0 hν0 R T
    (sliceConnectedCorrelator N L β W 0) ^ 2 ≤
      Real.exp (2 * (S.card : ℝ)) *
        (2 + 2 * ((2 * (N : ℝ)) ^ (3 * (2 * (R + T))) / ((N : ℝ) ^ 2))) *
        β ^ (N ^ 2 * S.card) *
        restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 1) *
        sliceConnectedCorrelator N L β W 1 := by
  classical
  intro W S
  have hβ_pos : 0 < β := by linarith
  have hβ_nn : 0 ≤ β := by linarith
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNr_ne : (N : ℝ) ≠ 0 := ne_of_gt hNr_pos
  have hW_cont : Continuous W := continuous_planarRectWilsonLoopRe x₀ μ ν R T
  have hW_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), W (gaugeTransform g U) = W U :=
    fun g U => planarRectWilsonLoopRe_gaugeTransform g x₀ μ ν R T U
  have hW_zs : IsZeroSliceSpatialObservable W := by
    intro U₁ U₂ heq
    dsimp only [W]
    unfold planarRectWilsonLoopRe
    rw [← signedLinkProd_rectBoundaryList_m46 U₁ x₀ μ ν R T,
      ← signedLinkProd_rectBoundaryList_m46 U₂ x₀ μ ν R T]
    have hprod_eq :
        ∀ l : List (Link4D L × Bool),
          (∀ s ∈ l, s.1.1 0 = 0 ∧ s.1.2 ≠ 0) →
          signedLinkProd U₁ l = signedLinkProd U₂ l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons s rest ih =>
          intro hzs
          rcases hzs s List.mem_cons_self with ⟨hs0, hsμ⟩
          have heval : signedLinkEval U₁ s = signedLinkEval U₂ s := by
            unfold signedLinkEval
            rw [heq s.1 hsμ hs0]
          simp only [signedLinkProd, heval,
            ih (fun s' hs' => hzs s' (List.mem_cons_of_mem s hs'))]
    rw [hprod_eq _ (fun s hs =>
      let ⟨h1, _, h3⟩ := rectBoundaryList_mem_zeroSlice_m46 hx0 hμ0 hν0 R T s hs
      ⟨h1, h3⟩)]
  set μW : ℝ := wilsonExpectation N L β W
  have habs_μW : |μW| ≤ 1 := by
    have hZ_pos := partitionFunction_pos N L β
    have hone : wilsonExpectation N L β (fun _ => (1 : ℝ)) = 1 := by
      unfold wilsonExpectation partitionFunction
      simp only [one_mul]; exact div_self (ne_of_gt hZ_pos)
    have hneg1 : wilsonExpectation N L β (fun _ => (-1 : ℝ)) = -1 := by
      have h : (fun _ : GaugeConfig N L => (-1 : ℝ)) = fun _ => (-1 : ℝ) * (1 : ℝ) := by
        funext _; ring
      rw [h, wilsonExpectation_const_mul β (-1) (fun _ => (1 : ℝ)), hone]; ring
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [← hneg1]
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono
        ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((hW_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right
          (abs_le.mp (abs_planarRectWilsonLoopRe_le_one_m46 hN x₀ μ ν R T U)).1
          (le_of_lt (boltzmannWeight_pos β U))
    · rw [← hone]
      unfold wilsonExpectation
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
      exact integral_mono
        ((hW_cont.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul (continuous_boltzmannWeight β)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right
          (abs_le.mp (abs_planarRectWilsonLoopRe_le_one_m46 hN x₀ μ ν R T U)).2
          (le_of_lt (boltzmannWeight_pos β U))
  let W1 : (LinkPosSub M L → SUN N) → ℝ := fun uP =>
    W (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1)))
  have hW1_cont : Continuous W1 :=
    hW_cont.comp ((continuous_timeShiftConfig 1).comp (continuous_pairLinkCfg_one heven hM2))
  let H : (LinkPosSub M L → SUN N) → ℝ := fun uP => W1 uP - μW
  have hH_cont : Continuous H := continuous_sub_fn_m46 hW1_cont continuous_const
  have hloc := correlator_zero_and_one_localized_bounds hN heven hM2 S hβ_nn hW_zs hW_gauge hW_cont
  dsimp only at hloc
  have hH2_split :
      restPair heven hM2 S β (fun _ => 1) (fun uP => (H uP) ^ 2) =
        restPair heven hM2 S β (fun _ => 1) (fun uP => W1 uP * H uP) -
          μW * restPair heven hM2 S β (fun _ => 1) H := by
    have hpt : (fun uP => (H uP) ^ 2) = fun uP => W1 uP * H uP + (-μW) * H uP := by
      funext uP; dsimp only [H]; ring
    rw [hpt,
      restPair_one_add_m46 heven hM2 S β
        (continuous_mul_fn_m46 hW1_cont hH_cont)
        (continuous_const_mul_fn_m46 (-μW) hH_cont),
      restPair_one_const_mul_m46 heven hM2 S β (-μW) H]
    ring
  set BaseB : ℝ :=
    Real.exp (2 * (S.card : ℝ)) * β ^ (N ^ 2 * S.card) *
      restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 1) *
      sliceConnectedCorrelator N L β W 1
  have hBaseB_nn : 0 ≤ BaseB := by
    have hrest_nn : 0 ≤ restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 1) := by
      rw [restPair_one_one_eq_wilsonExpectation_exp hN heven hM2 S β]
      unfold wilsonExpectation
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (le_of_lt (Real.exp_pos _))
          (le_of_lt (boltzmannWeight_pos β U)))
        (le_of_lt (partitionFunction_pos N L β))
    have hC1_nn : 0 ≤ sliceConnectedCorrelator N L β W 1 :=
      sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ_nn hW_zs hW_gauge hW_cont 1
    dsimp only [BaseB]; positivity
  -- `J = ∅` bound on `(restPair S β 1 H)^2`:
  have h1H_sq : (restPair heven hM2 S β (fun _ => 1) H) ^ 2 ≤ BaseB := by
    have h0 := restPair_one_monomial_sq_le_bochner hN heven hM2 S hβ hW_zs hW_gauge hW_cont
      (∅ : Finset (SubCrossEntryIdx N M L S))
    dsimp only at h0
    simpa only [Finset.prod_empty, one_mul, Finset.card_empty, pow_zero, mul_one, BaseB] using h0
  -- Perimeter monomial bound on `(restPair S β 1 (W1 * H))^2`:
  let l := rectBoundaryList x₀ μ ν R T
  let P : ℕ := 2 * (R + T)
  have hlen : l.length = P := length_rectBoundaryList_m46 x₀ μ ν R T
  have hl_ne : l ≠ [] := by
    intro hnil
    have : l.length = 0 := by rw [hnil]; rfl
    omega
  have hl_nd : (l.map Prod.fst).Nodup :=
    nodup_map_fst_rectBoundaryList_m46 x₀ hμν hR1 hRL hT1 hTL
  have hl_S := rectBoundaryList_pc_mem_rectLoopCrossSet_m46 M x₀ hx0 hμ0 hν0 R T
  have hexp_diag : ∀ i : Fin N,
      ∃ terms : List (ℝ × Finset (SubCrossEntryIdx N M L S)),
        terms.length ≤ (2 * N) ^ (P - 1) ∧
        (∀ t ∈ terms, |t.1| = 1 ∧ t.2.card = P) ∧
        ∀ uP : LinkPosSub M L → SUN N,
          cPart 0
            ((signedLinkProd
                (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) l).1 i i) =
            (terms.map (fun t =>
              t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hM2 γ uP)).sum := by
    intro i
    rcases signedLinkProd_entry_monomial_expansion_m46 heven hM2 S l hl_ne hl_nd hl_S i i 0 with
      ⟨terms, hlen_t, hprop_t, heval_t⟩
    rw [hlen] at hlen_t
    exact ⟨terms, hlen_t, fun t ht => ⟨(hprop_t t ht).1, hlen ▸ (hprop_t t ht).2.1⟩, heval_t⟩
  choose diagTerms hdiagLen hdiagProp hdiagEval using hexp_diag
  let diagFn : Fin N → (LinkPosSub M L → SUN N) → ℝ := fun i uP =>
    ((diagTerms i).map (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hM2 γ uP)).sum * H uP
  have hdiag_bd : ∀ i : Fin N,
      Continuous (diagFn i) ∧
      |restPair heven hM2 S β (fun _ => 1) (diagFn i)| ≤
        (((2 * N) ^ (P - 1) : ℕ) : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
    intro i
    rcases abs_restPair_monomial_list_le_m46 hN heven hM2 S hβ hW_zs hW_gauge hW_cont P
      (diagTerms i) (hdiagProp i) with ⟨hc, hbd⟩
    refine ⟨hc, le_trans hbd ?_⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdiagLen i) (Real.sqrt_nonneg _)
  have hW1_eq : (fun uP => W1 uP * H uP) =
      fun uP => (1 / (N : ℝ)) * ∑ i : Fin N, diagFn i uP := by
    funext uP
    dsimp only [W1, W, diagFn]
    unfold planarRectWilsonLoopRe
    rw [← signedLinkProd_rectBoundaryList_m46
      (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) x₀ μ ν R T]
    have htr_re :
        (signedLinkProd
          (timeShiftConfig 1 (pairLinkCfg heven hM2 uP (fun _ => 1))) l).1.trace.re =
        ∑ i : Fin N,
          ((diagTerms i).map (fun t => t.1 * ∏ γ ∈ t.2, subCrossEntryFn heven hM2 γ uP)).sum := by
      unfold Matrix.trace Matrix.diag
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := hdiagEval i uP
      simpa [cPart] using h
    rw [htr_re, div_mul_eq_mul_div, ← Finset.sum_mul]
    ring
  have hW1H_abs :
      |restPair heven hM2 S β (fun _ => 1) (fun uP => W1 uP * H uP)| ≤
        ((2 * (N : ℝ)) ^ P / (N : ℝ)) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
    rw [hW1_eq, restPair_one_const_mul_m46,
      restPair_one_finset_sum_m46 heven hM2 S β Finset.univ diagFn (fun i _ => (hdiag_bd i).1),
      abs_mul, abs_of_pos (one_div_pos.mpr hNr_pos)]
    have hsum_abs :
        |∑ i : Fin N, restPair heven hM2 S β (fun _ => 1) (diagFn i)| ≤
          (N : ℝ) * ((((2 * N) ^ (P - 1) : ℕ) : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB)) := by
      calc |∑ i : Fin N, restPair heven hM2 S β (fun _ => 1) (diagFn i)|
          ≤ ∑ i : Fin N, |restPair heven hM2 S β (fun _ => 1) (diagFn i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N,
              ((((2 * N) ^ (P - 1) : ℕ) : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB)) :=
            Finset.sum_le_sum fun i _ => (hdiag_bd i).2
        _ = (N : ℝ) *
              ((((2 * N) ^ (P - 1) : ℕ) : ℝ) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hpow_le : ((((2 * N) ^ (P - 1) : ℕ) : ℝ)) ≤ (2 * (N : ℝ)) ^ P / (N : ℝ) := by
      have hP1 : 1 ≤ P := by dsimp only [P]; omega
      have hsplit : (2 * (N : ℝ)) ^ P = (2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (P - 1) := by
        conv_lhs => rw [show P = (P - 1) + 1 by omega, pow_succ']
      rw [hsplit]
      push_cast
      have hnn : (0 : ℝ) ≤ (2 * (N : ℝ)) ^ (P - 1) := by positivity
      have hdiv : ((2 * (N : ℝ)) * (2 * (N : ℝ)) ^ (P - 1)) / (N : ℝ) =
          2 * (2 * (N : ℝ)) ^ (P - 1) := by field_simp [hNr_ne]
      rw [hdiv]
      linarith
    calc (1 / (N : ℝ)) * |∑ i : Fin N, restPair heven hM2 S β (fun _ => 1) (diagFn i)|
        ≤ (1 / (N : ℝ)) *
            ((N : ℝ) * ((((2 * N) ^ (P - 1) : ℕ) : ℝ) *
              Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB))) :=
          mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = ((((2 * N) ^ (P - 1) : ℕ) : ℝ)) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) := by
          field_simp [hNr_ne]
      _ ≤ ((2 * (N : ℝ)) ^ P / (N : ℝ)) * Real.sqrt (((2 * (N : ℝ)) ^ P) * BaseB) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.sqrt_nonneg _)
  have hW1H_sq :
      (restPair heven hM2 S β (fun _ => 1) (fun uP => W1 uP * H uP)) ^ 2 ≤
        ((2 * (N : ℝ)) ^ (3 * P) / ((N : ℝ) ^ 2)) * BaseB := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hW1H_abs 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) hBaseB_nn)] at hsq
    have h3 : ((2 * (N : ℝ)) ^ P / (N : ℝ)) ^ 2 * ((2 * (N : ℝ)) ^ P) =
        (2 * (N : ℝ)) ^ (3 * P) / ((N : ℝ) ^ 2) := by
      rw [div_pow, div_mul_eq_mul_div, ← pow_mul, ← pow_add, show P * 2 + P = 3 * P by omega]
    calc (restPair heven hM2 S β (fun _ => 1) (fun uP => W1 uP * H uP)) ^ 2
        ≤ ((2 * (N : ℝ)) ^ P / (N : ℝ)) ^ 2 * (((2 * (N : ℝ)) ^ P) * BaseB) := hsq
      _ = ((2 * (N : ℝ)) ^ (3 * P) / ((N : ℝ) ^ 2)) * BaseB := by
          rw [← mul_assoc, h3]
  -- Combine `C_W(0) ≤ restPair S β 1 (H^2)` with `(a - b)^2 ≤ 2 a^2 + 2 b^2`:
  have hC0_nn : 0 ≤ sliceConnectedCorrelator N L β W 0 :=
    sliceConnectedCorrelator_nonneg_all_times heven hM2 hβ_nn hW_zs hW_gauge hW_cont 0
  have hC0_sq : (sliceConnectedCorrelator N L β W 0) ^ 2 ≤
      (restPair heven hM2 S β (fun _ => 1) (fun uP => (H uP) ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hC0_nn hloc.1 2
  rw [hH2_split] at hC0_sq
  have hμW_sq : μW ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg μW]
  have hquad :
      (restPair heven hM2 S β (fun _ => 1) (fun uP => W1 uP * H uP) -
          μW * restPair heven hM2 S β (fun _ => 1) H) ^ 2 ≤
        2 * (restPair heven hM2 S β (fun _ => 1) (fun uP => W1 uP * H uP)) ^ 2 +
          2 * (restPair heven hM2 S β (fun _ => 1) H) ^ 2 := by
    have h1 : (μW * restPair heven hM2 S β (fun _ => 1) H) ^ 2 ≤
        (restPair heven hM2 S β (fun _ => 1) H) ^ 2 := by
      rw [mul_pow]
      nlinarith [sq_nonneg (restPair heven hM2 S β (fun _ => 1) H)]
    nlinarith [sq_nonneg (restPair heven hM2 S β (fun _ => 1) (fun uP => W1 uP * H uP) +
      μW * restPair heven hM2 S β (fun _ => 1) H)]
  calc (sliceConnectedCorrelator N L β W 0) ^ 2
      ≤ 2 * (((2 * (N : ℝ)) ^ (3 * P) / ((N : ℝ) ^ 2)) * BaseB) + 2 * BaseB :=
        le_trans hC0_sq (le_trans hquad (add_le_add
          (mul_le_mul_of_nonneg_left hW1H_sq (by norm_num))
          (mul_le_mul_of_nonneg_left h1H_sq (by norm_num))))
    _ = Real.exp (2 * (S.card : ℝ)) *
          (2 + 2 * ((2 * (N : ℝ)) ^ (3 * (2 * (R + T))) / ((N : ℝ) ^ 2))) *
          β ^ (N ^ 2 * S.card) *
          restPair (N := N) heven hM2 S β (fun _ => 1) (fun _ => 1) *
          sliceConnectedCorrelator N L β W 1 := by
        dsimp only [BaseB, P]; ring

private theorem restPair_rectLoop_le_const_of_log_le_m46
    {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M : Fin 4 → ℕ}
    (heven : ∀ α : Fin 4, L α = 2 * M α) (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    [DecidableEq (CrossingPlaqSub (M 0) L)]
    {β : ℝ} (hβ : 1 ≤ β) (hlogL3 : Real.log β ≤ (L 3 : ℝ))
    (x₀ : Site4D L) (hx0 : x₀ 0 = 0)
    {R T : ℕ} (hR1 : 1 ≤ R) (hRM : R + 1 ≤ M 1) (hT1 : 1 ≤ T) (hTM : T + 1 ≤ M 2) :
    let h10 : (1 : Fin 4) ≠ 0 := by decide
    let h20 : (2 : Fin 4) ≠ 0 := by decide
    let S := rectLoopCrossSet_m46 (M 0) x₀ hx0 h10 h20 R T
    restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1) ≤
      rectLoopRestConst N R T := by
  classical
  intro h10 h20 S
  have hN1 : 1 ≤ N := by omega
  have hβ_nn : 0 ≤ β := by linarith
  have hL2 : ∀ α : Fin 4, 2 ≤ L α := fun α => by have := heven α; have := hM2 α; omega
  have hRL : R < L 1 := by have := heven 1; omega
  have hTL : T < L 2 := by have := heven 2; omega
  rw [restPair_one_one_eq_wilsonExpectation_exp hN1 (heven 0) (hM2 0) S β]
  let S_img : Finset (Plaquette4D L) := S.image Subtype.val
  have hinj : ∀ a ∈ S, ∀ b ∈ S, (a : Plaquette4D L) = b → a = b :=
    fun _ _ _ _ h => Subtype.ext h
  let w₀ : Plaquette4D L → ℝ := fun q =>
    if plaquetteTranslateEquiv L x₀ q ∈ S_img then β else 0
  have hexp_eq :
      wilsonExpectation N L β
          (fun U => Real.exp (∑ pc ∈ S,
            β * (1 - (plaquetteHolonomy U pc.1).1.trace.re / (N : ℝ)))) =
        wilsonExpectation N L β (plaqWeightExp w₀) := by
    have htr := wilsonExpectation_configTranslate (N := N) x₀ β (plaqWeightExp (N := N) w₀)
    rw [← htr]
    congr 1; funext U
    unfold plaqWeightExp
    congr 1
    simp_rw [plaquetteHolonomy_configTranslate x₀ U]
    rw [← Equiv.sum_comp (plaquetteTranslateEquiv L x₀).symm]
    have hpt_w : ∀ p : Plaquette4D L,
        w₀ ((plaquetteTranslateEquiv L x₀).symm p) *
          (1 - (plaquetteHolonomy U ((plaquetteTranslateEquiv L x₀)
            ((plaquetteTranslateEquiv L x₀).symm p))).1.trace.re / (N : ℝ)) =
        if p ∈ S_img then β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) else 0 := by
      intro p
      change (if plaquetteTranslateEquiv L x₀ ((plaquetteTranslateEquiv L x₀).symm p) ∈ S_img
          then β else 0) * _ = _
      rw [Equiv.apply_symm_apply]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun p _ => hpt_w p,
      Finset.sum_ite_mem Finset.univ S_img
        (fun p => β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))),
      Finset.univ_inter]
    exact (Finset.sum_image
      (f := fun p : Plaquette4D L => β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))
      hinj).symm
  rw [hexp_eq]
  let b : Fin 4 → ℕ := ![2, R + 1, T + 1, 1]
  have hb1 : ∀ α : Fin 4, 1 ≤ b α := fun α => by
    fin_cases α <;> simp [b]
  have hbM : ∀ α : Fin 4, b α ≤ M α := fun α => by
    fin_cases α
    · exact hM2 0
    · exact hRM
    · exact hTM
    · exact le_trans (by decide : 1 ≤ 2) (hM2 3)
  have hw₀_info : ∀ q : Plaquette4D L, w₀ q ≠ 0 →
      q.1.2.2 ≠ 3 ∧ ∀ α : Fin 4, IsAxisBlockPlaquette α (b α) q := by
    intro q hnz
    have hmem : plaquetteTranslateEquiv L x₀ q ∈ S_img :=
      by_contra fun hnot => hnz (by dsimp only [w₀]; simp only [hnot, ↓reduceIte])
    rcases Finset.mem_image.mp hmem with ⟨pc, hpcS, hpc_eq⟩
    have hq_eq : q = (plaquetteTranslateEquiv L x₀).symm pc.1 := by
      rw [hpc_eq, Equiv.symm_apply_apply]
    have hcheck :
        ∀ (z : Site4D L) (hz0 : z 0 = 0) (ρ : Fin 4) (hρ0 : ρ ≠ 0),
          (ρ = 1 ∨ ρ = 2) →
          (z 0 - x₀ 0).val = 0 →
          (z 3 - x₀ 3).val = 0 →
          (if ρ = 1 then (z 1 - x₀ 1).val < R else (z 1 - x₀ 1).val ≤ R) →
          (if ρ = 2 then (z 2 - x₀ 2).val < T else (z 2 - x₀ 2).val ≤ T) →
          let q' := (plaquetteTranslateEquiv L x₀).symm (pcOfZeroSliceLink (M 0) z hz0 hρ0).1
          q'.1.2.2 ≠ 3 ∧ ∀ α : Fin 4, IsAxisBlockPlaquette α (b α) q' := by
      intro z hz0 ρ hρ0 hρ12 hc0 hc3 hc1 hc2 q'
      have hρ3 : ρ ≠ 3 := by rcases hρ12 with rfl | rfl <;> decide
      refine ⟨hρ3, fun α => ?_⟩
      unfold IsAxisBlockPlaquette
      have hq'_site : ∀ γ : Fin 4, (q'.1.1 γ).val = (z γ - x₀ γ).val := fun γ => by
        change (siteTranslate (-x₀) z γ).val = (z γ - x₀ γ).val
        simp [siteTranslate, sub_eq_add_neg]
      have hq'_d1 : q'.1.2.1 = 0 := rfl
      have hq'_d2 : q'.1.2.2 = ρ := rfl
      rw [hq'_site α, hq'_d1, hq'_d2]
      fin_cases α
      · simp [b, hc0]
      · rcases hρ12 with rfl | rfl <;> simp [b] at hc1 ⊢ <;> omega
      · rcases hρ12 with rfl | rfl <;> simp [b] at hc2 ⊢ <;> omega
      · simp [b, hρ3, hc3]
    dsimp only [S] at hpcS
    unfold rectLoopCrossSet_m46 at hpcS
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hpcS
    rcases hpcS with (((⟨i, hi, hpc⟩ | ⟨j, hj, hpc⟩) | ⟨i, hi, hpc⟩) | ⟨j, hj, hpc⟩)
    · rw [hq_eq, ← hpc]
      refine hcheck (shiftSiteN x₀ 1 i) _ 1 h10 (Or.inl rfl) ?_ ?_ ?_ ?_
      · rw [shiftSiteN_coord_other_m46 _ 1 0 (by decide), sub_self, ZMod.val_zero]
      · rw [shiftSiteN_coord_other_m46 _ 1 3 (by decide), sub_self, ZMod.val_zero]
      · simp only [↓reduceIte, shiftSiteN_coord_self_m46, add_sub_cancel_left]
        rw [ZMod.val_natCast_of_lt (lt_trans hi hRL)]; exact hi
      · simp only [show ¬((1 : Fin 4) = 2) by decide, ↓reduceIte,
          shiftSiteN_coord_other_m46 _ 1 2 (by decide), sub_self, ZMod.val_zero]
        omega
    · rw [hq_eq, ← hpc]
      refine hcheck (shiftSiteN (shiftSiteN x₀ 1 R) 2 j) _ 2 h20 (Or.inr rfl) ?_ ?_ ?_ ?_
      · rw [shiftSiteN_coord_other_m46 _ 2 0 (by decide),
          shiftSiteN_coord_other_m46 _ 1 0 (by decide), sub_self, ZMod.val_zero]
      · rw [shiftSiteN_coord_other_m46 _ 2 3 (by decide),
          shiftSiteN_coord_other_m46 _ 1 3 (by decide), sub_self, ZMod.val_zero]
      · simp only [show ¬((2 : Fin 4) = 1) by decide, ↓reduceIte,
          shiftSiteN_coord_other_m46 _ 2 1 (by decide), shiftSiteN_coord_self_m46,
          add_sub_cancel_left, ZMod.val_natCast_of_lt hRL, le_refl]
      · simp only [↓reduceIte, shiftSiteN_coord_self_m46,
          shiftSiteN_coord_other_m46 _ 1 2 (by decide), add_sub_cancel_left,
          ZMod.val_natCast_of_lt (lt_trans hj hTL)]
        exact hj
    · rw [hq_eq, ← hpc]
      refine hcheck (shiftSiteN (shiftSiteN x₀ 2 T) 1 i) _ 1 h10 (Or.inl rfl) ?_ ?_ ?_ ?_
      · rw [shiftSiteN_coord_other_m46 _ 1 0 (by decide),
          shiftSiteN_coord_other_m46 _ 2 0 (by decide), sub_self, ZMod.val_zero]
      · rw [shiftSiteN_coord_other_m46 _ 1 3 (by decide),
          shiftSiteN_coord_other_m46 _ 2 3 (by decide), sub_self, ZMod.val_zero]
      · simp only [↓reduceIte, shiftSiteN_coord_self_m46,
          shiftSiteN_coord_other_m46 _ 2 1 (by decide), add_sub_cancel_left,
          ZMod.val_natCast_of_lt (lt_trans hi hRL)]
        exact hi
      · simp only [show ¬((1 : Fin 4) = 2) by decide, ↓reduceIte,
          shiftSiteN_coord_other_m46 _ 1 2 (by decide), shiftSiteN_coord_self_m46,
          add_sub_cancel_left, ZMod.val_natCast_of_lt hTL, le_refl]
    · rw [hq_eq, ← hpc]
      refine hcheck (shiftSiteN x₀ 2 j) _ 2 h20 (Or.inr rfl) ?_ ?_ ?_ ?_
      · rw [shiftSiteN_coord_other_m46 _ 2 0 (by decide), sub_self, ZMod.val_zero]
      · rw [shiftSiteN_coord_other_m46 _ 2 3 (by decide), sub_self, ZMod.val_zero]
      · simp only [show ¬((2 : Fin 4) = 1) by decide, ↓reduceIte,
          shiftSiteN_coord_other_m46 _ 2 1 (by decide), sub_self, ZMod.val_zero]
        omega
      · simp only [↓reduceIte, shiftSiteN_coord_self_m46, add_sub_cancel_left,
          ZMod.val_natCast_of_lt (lt_trans hj hTL)]
        exact hj
  rcases plaqWeightExp_chessboard_4D (N := N) (γ := β) heven hM2 hb1 hbM hβ_nn w₀
    (fun q => by dsimp only [w₀]; split_ifs <;> linarith)
    (fun q => by dsimp only [w₀]; split_ifs <;> linarith)
    (fun q α hnz => (hw₀_info q hnz).2 α) with
    ⟨Q, w_rep, hQ1, hQ_lb, hpow, hw_rep_nn, hw_rep_le, hw_rep_anc⟩
  let c_b : ℝ := 16 / (21 * (4 * (R : ℝ) + 3) * (4 * (T : ℝ) + 3))
  have hc_b_pos : 0 < c_b := by dsimp only [c_b]; positivity
  have hprod_b : (∏ α : Fin 4, ((2 : ℝ) / (4 * (b α : ℝ) - 1))) = c_b := by
    have hb0 : b 0 = 2 := rfl
    have hb1' : b 1 = R + 1 := rfl
    have hb2 : b 2 = T + 1 := rfl
    have hb3 : b 3 = 1 := rfl
    rw [Fin.prod_univ_four, hb0, hb1', hb2, hb3]
    dsimp only [c_b]
    push_cast
    have hd1 : (4 * ((R : ℝ) + 1) - 1) = 4 * (R : ℝ) + 3 := by ring
    have hd2 : (4 * ((T : ℝ) + 1) - 1) = 4 * (T : ℝ) + 3 := by ring
    rw [hd1, hd2]
    have h1 : (4 * (R : ℝ) + 3) ≠ 0 := by positivity
    have h2 : (4 * (T : ℝ) + 3) ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  rw [hprod_b] at hQ_lb
  have hw_rep_avoid3 : ∀ q, w_rep q ≠ 0 → q.1.2.2 ≠ 3 := by
    intro q hnz
    rcases hw_rep_anc q hnz with ⟨q₀, hq₀_nz, hdir⟩
    rw [congrArg Prod.snd hdir]
    exact (hw₀_info q₀ hq₀_nz).1
  have hstage1 := wilsonExpectation_plaqWeightExp_le_of_avoid_axis3 hN hL2 hβ hlogL3
    w_rep hw_rep_nn hw_rep_le hw_rep_avoid3
  have hres :
      wilsonExpectation N L β (plaqWeightExp w₀) ≤
        Real.exp (stage1CancelRate N / c_b) := by
    set x := wilsonExpectation N L β (plaqWeightExp w₀)
    have hx_pos : 0 < x := wilsonExpectation_plaqWeightExp_pos β w₀
    have hrate_pos : 0 < stage1CancelRate N := stage1CancelRate_pos hN
    by_cases hx1 : x ≤ 1
    · exact le_trans hx1 (Real.one_le_exp (by positivity))
    · have hx1' : 1 < x := lt_of_not_ge hx1
      have hlogx_pos : 0 < Real.log x := Real.log_pos hx1'
      have hV_pos : (0 : ℝ) < (Fintype.card (Site4D L) : ℝ) := by
        have hpos : 0 < Fintype.card (Site4D L) :=
          Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
        exact_mod_cast hpos
      have hpow_tot : x ^ Q ≤ Real.exp (stage1CancelRate N * (Fintype.card (Site4D L) : ℝ)) :=
        le_trans hpow hstage1
      have hlog_tot : (Q : ℝ) * Real.log x ≤
          stage1CancelRate N * (Fintype.card (Site4D L) : ℝ) := by
        have hl := Real.log_le_log (pow_pos hx_pos Q) hpow_tot
        rwa [Real.log_pow, Real.log_exp] at hl
      have hmul_le :
          (c_b * (Fintype.card (Site4D L) : ℝ)) * Real.log x ≤
            stage1CancelRate N * (Fintype.card (Site4D L) : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hQ_lb (le_of_lt hlogx_pos)) hlog_tot
      have hlog_le : Real.log x ≤ stage1CancelRate N / c_b := by
        rw [le_div_iff₀ hc_b_pos]
        have hV_ne : (Fintype.card (Site4D L) : ℝ) ≠ 0 := ne_of_gt hV_pos
        nlinarith
      rw [← Real.exp_log hx_pos]
      exact Real.exp_le_exp.mpr hlog_le
  unfold rectLoopRestConst
  have hdiv_eq :
      stage1CancelRate N / c_b =
        ((21 * (4 * (R : ℝ) + 3) * (4 * (T : ℝ) + 3)) / 16) * stage1CancelRate N := by
    dsimp only [c_b]
    have hd1 : (4 * (R : ℝ) + 3) ≠ 0 := by positivity
    have hd2 : (4 * (T : ℝ) + 3) ≠ 0 := by positivity
    field_simp [hd1, hd2]
  rwa [hdiv_eq] at hres

private theorem planarRectWilsonLoopRe_correlator_zero_sq_le_sharp_poly_one_m46
    {N : ℕ} (hN : 2 ≤ N)
    {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M : Fin 4 → ℕ}
    (heven : ∀ α : Fin 4, L α = 2 * M α) (hM2 : ∀ α : Fin 4, 2 ≤ M α)
    {β : ℝ} (hβ : 2 ≤ β) (hlogL3 : Real.log β ≤ (L 3 : ℝ))
    (x₀ : Site4D L) (hx0 : x₀ 0 = 0)
    {R T : ℕ} (hR1 : 1 ≤ R) (hRM : R + 1 ≤ M 1) (hT1 : 1 ≤ T) (hTM : T + 1 ≤ M 2) :
    let W := planarRectWilsonLoopRe (N := N) x₀ 1 2 R T
    (sliceConnectedCorrelator N L β W 0) ^ 2 ≤
      rectLoopSharpPolyConst N R T * β ^ (2 * N ^ 2 * (R + T)) *
        sliceConnectedCorrelator N L β W 1 := by
  classical
  intro W
  have hN1 : 1 ≤ N := by omega
  have hβ1 : 1 ≤ β := by linarith
  have hβ_nn : 0 ≤ β := by linarith
  have hL2 : ∀ α : Fin 4, 2 ≤ L α := fun α => by have := heven α; have := hM2 α; omega
  have hRL : R < L 1 := by have := heven 1; omega
  have hTL : T < L 2 := by have := heven 2; omega
  have h10 : (1 : Fin 4) ≠ 0 := by decide
  have h20 : (2 : Fin 4) ≠ 0 := by decide
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  let S := rectLoopCrossSet_m46 (M 0) x₀ hx0 h10 h20 R T
  have hboch := planarRectWilsonLoopRe_correlator_zero_sq_le_poly_mul_restPair_one_m46
    hN1 (heven 0) (hM2 0) hL2 hβ x₀ hx0 h10 h20 h12 hR1 hRL hT1 hTL
  dsimp only at hboch
  have hcardS : S.card ≤ 2 * (R + T) := card_rectLoopCrossSet_le_m46 (M 0) x₀ hx0 h10 h20 R T
  have hcardS_r : (S.card : ℝ) ≤ 2 * ((R + T : ℕ) : ℝ) := by
    have : (S.card : ℝ) ≤ ((2 * (R + T) : ℕ) : ℝ) := by exact_mod_cast hcardS
    push_cast at this ⊢; linarith
  have hexp_le : Real.exp (2 * (S.card : ℝ)) ≤ Real.exp (4 * ((R + T : ℕ) : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow_le : β ^ (N ^ 2 * S.card) ≤ β ^ (2 * N ^ 2 * (R + T)) :=
    pow_le_pow_right₀ hβ1 (by nlinarith)
  have hrest_le :
      restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1) ≤
        rectLoopRestConst N R T :=
    restPair_rectLoop_le_const_of_log_le_m46 hN heven hM2 hβ1 hlogL3 x₀ hx0 hR1 hRM hT1 hTM
  have hdrop := spatialPlanarRectWilsonLoopRe_positiveTime_correlator_drop_ge_inv_beta_sq
    hN hL2 (hM2 0) (heven 0) (by linarith : 0 < β) x₀ hx0 h10 h20 h12 hR1 hRL hT1 hTL
  have hC1_nn : 0 ≤ sliceConnectedCorrelator N L β W 1 :=
    sliceConnectedCorrelator_nonneg_all_times (heven 0) (hM2 0) hβ_nn
      hdrop.1
      (fun g U => planarRectWilsonLoopRe_gaugeTransform g x₀ 1 2 R T U)
      (continuous_planarRectWilsonLoopRe x₀ 1 2 R T) 1
  have hrest_nn : 0 ≤ restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1) := by
    rw [restPair_one_one_eq_wilsonExpectation_exp hN1 (heven 0) (hM2 0) S β]
    unfold wilsonExpectation
    exact div_nonneg
      (integral_nonneg fun U => mul_nonneg (le_of_lt (Real.exp_pos _))
        (le_of_lt (boltzmannWeight_pos β U)))
      (le_of_lt (partitionFunction_pos N L β))
  have hmid_pos :
      (0 : ℝ) < 2 + 2 * ((2 * (N : ℝ)) ^ (3 * (2 * (R + T))) / ((N : ℝ) ^ 2)) := by
    positivity
  refine le_trans hboch ?_
  unfold rectLoopSharpPolyConst
  have hprod_le :
      Real.exp (2 * (S.card : ℝ)) *
          (2 + 2 * ((2 * (N : ℝ)) ^ (3 * (2 * (R + T))) / ((N : ℝ) ^ 2))) *
          β ^ (N ^ 2 * S.card) *
          restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1) ≤
        (Real.exp (4 * ((R + T : ℕ) : ℝ)) *
          (2 + 2 * ((2 * (N : ℝ)) ^ (3 * (2 * (R + T))) / ((N : ℝ) ^ 2))) *
          rectLoopRestConst N R T) *
          β ^ (2 * N ^ 2 * (R + T)) := by
    calc Real.exp (2 * (S.card : ℝ)) *
            (2 + 2 * ((2 * (N : ℝ)) ^ (3 * (2 * (R + T))) / ((N : ℝ) ^ 2))) *
            β ^ (N ^ 2 * S.card) *
            restPair (N := N) (heven 0) (hM2 0) S β (fun _ => 1) (fun _ => 1)
        ≤ Real.exp (4 * ((R + T : ℕ) : ℝ)) *
            (2 + 2 * ((2 * (N : ℝ)) ^ (3 * (2 * (R + T))) / ((N : ℝ) ^ 2))) *
            β ^ (2 * N ^ 2 * (R + T)) *
            rectLoopRestConst N R T := by
          refine mul_le_mul ?_ hrest_le hrest_nn (by positivity)
          refine mul_le_mul ?_ hpow_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hexp_le (le_of_lt hmid_pos)
      _ = (Real.exp (4 * ((R + T : ℕ) : ℝ)) *
            (2 + 2 * ((2 * (N : ℝ)) ^ (3 * (2 * (R + T))) / ((N : ℝ) ^ 2))) *
            rectLoopRestConst N R T) *
            β ^ (2 * N ^ 2 * (R + T)) := by ring
  exact mul_le_mul_of_nonneg_right hprod_le hC1_nn

private theorem allTime_poly_survival_and_stepRatio_of_sq_le_and_var_m46
    {N : ℕ} {L : Fin 4 → ℕ} [∀ α, NeZero (L α)] {M₀ : ℕ}
    (heven0 : L 0 = 2 * M₀) (hM₀ : 2 ≤ M₀)
    {β c₀ K : ℝ} {D : ℕ} (hβ1 : 1 ≤ β) (hc₀ : 0 < c₀) (hK : 0 < K)
    {O : GaugeConfig N L → ℝ}
    (hO_zero : IsZeroSliceSpatialObservable O)
    (hO_gauge : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), O (gaugeTransform g U) = O U)
    (hO_cont : Continuous O)
    (hsq : (sliceConnectedCorrelator N L β O 0) ^ 2 ≤
      K * β ^ D * sliceConnectedCorrelator N L β O 1)
    (hvar : c₀ / β ^ 2 ≤ sliceConnectedCorrelator N L β O 0) :
    let C := sliceConnectedCorrelator N L β O
    (c₀ ^ 2 / K) / β ^ (D + 4) ≤ C 1 ∧
    Real.log (C 0 / C 1) ≤ Real.log (K / c₀) + ((D + 2 : ℕ) : ℝ) * Real.log β ∧
    (∀ {τ : ℕ}, τ ≤ M₀ →
      (c₀ / β ^ 2) * ((c₀ / K) / β ^ (D + 2)) ^ τ ≤ C τ ∧
      0 < C τ ∧
      Real.log (C 0 / C τ) ≤
        (τ : ℝ) * (Real.log (K / c₀) + ((D + 2 : ℕ) : ℝ) * Real.log β)) ∧
    (∀ {τ : ℕ}, τ < M₀ →
      (c₀ / K) / β ^ (D + 2) ≤ C (τ + 1) / C τ ∧
      C (τ + 1) / C τ ≤ 1 ∧
      ∀ {s : ℕ}, τ + s ≤ M₀ →
        ((c₀ / K) / β ^ (D + 2)) ^ s ≤ C (τ + s) / C τ) := by
  intro C
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hβ_nn : 0 ≤ β := le_of_lt hβ_pos
  have hC0_pos : 0 < C 0 := lt_of_lt_of_le (div_pos hc₀ (pow_pos hβ_pos 2)) hvar
  have hKD_pos : 0 < K * β ^ D := mul_pos hK (pow_pos hβ_pos D)
  have hsq_lb : (c₀ / β ^ 2) ^ 2 ≤ K * β ^ D * C 1 :=
    le_trans (pow_le_pow_left₀ (by positivity) hvar 2) hsq
  have hC1_lb : (c₀ ^ 2 / K) / β ^ (D + 4) ≤ C 1 := by
    have h1 : (c₀ / β ^ 2) ^ 2 / (K * β ^ D) ≤ C 1 := (div_le_iff₀' hKD_pos).mpr hsq_lb
    have h2 : (c₀ / β ^ 2) ^ 2 / (K * β ^ D) = (c₀ ^ 2 / K) / β ^ (D + 4) := by
      rw [div_pow, pow_add]
      field_simp [ne_of_gt hK, ne_of_gt hβ_pos]
    rwa [h2] at h1
  have hC1_pos : 0 < C 1 := lt_of_lt_of_le (by positivity) hC1_lb
  have hrat_ub : C 0 / C 1 ≤ (K / c₀) * β ^ (D + 2) := by
    rw [div_le_iff₀ hC1_pos]
    have h1 : C 0 * (c₀ / β ^ 2) ≤ K * β ^ D * C 1 := by
      have hm := mul_le_mul_of_nonneg_left hvar (le_of_lt hC0_pos)
      change C 0 * (c₀ / β ^ 2) ≤ C 0 * C 0 at hm
      rw [← sq] at hm
      exact le_trans hm hsq
    have hcb_pos : 0 < c₀ / β ^ 2 := by positivity
    have h2 : C 0 ≤ (K * β ^ D * C 1) / (c₀ / β ^ 2) := (le_div_iff₀ hcb_pos).mpr h1
    have h3 : (K * β ^ D * C 1) / (c₀ / β ^ 2) = (K / c₀) * β ^ (D + 2) * C 1 := by
      rw [pow_add]
      field_simp [ne_of_gt hc₀, ne_of_gt hβ_pos]
    rwa [h3] at h2
  have hlog1 : Real.log (C 0 / C 1) ≤ Real.log (K / c₀) + ((D + 2 : ℕ) : ℝ) * Real.log β := by
    have h := Real.log_le_log (div_pos hC0_pos hC1_pos) hrat_ub
    rwa [Real.log_mul (ne_of_gt (div_pos hK hc₀)) (ne_of_gt (pow_pos hβ_pos _)),
      Real.log_pow] at h
  have hrat_lb : (c₀ / K) / β ^ (D + 2) ≤ C 1 / C 0 := by
    have hinv := inv_anti₀ (div_pos hC0_pos hC1_pos) hrat_ub
    rw [inv_div] at hinv
    have hrew : ((K / c₀) * β ^ (D + 2))⁻¹ = (c₀ / K) / β ^ (D + 2) := by
      field_simp [ne_of_gt hK, ne_of_gt hc₀, ne_of_gt hβ_pos]
    rwa [hrew] at hinv
  have hall : ∀ {τ : ℕ}, τ ≤ M₀ →
      (c₀ / β ^ 2) * ((c₀ / K) / β ^ (D + 2)) ^ τ ≤ C τ ∧
      0 < C τ ∧
      Real.log (C 0 / C τ) ≤
        (τ : ℝ) * (Real.log (K / c₀) + ((D + 2 : ℕ) : ℝ) * Real.log β) := by
    intro τ hτ
    have hpow_tau := sliceConnectedCorrelator_ge_pow_unit_ratio heven0 hM₀ hβ_nn
      hO_zero hO_gauge hO_cont hτ
    change C 0 * (C 1 / C 0) ^ τ ≤ C τ at hpow_tau
    have htau_lb : (c₀ / β ^ 2) * ((c₀ / K) / β ^ (D + 2)) ^ τ ≤ C τ := by
      refine le_trans ?_ hpow_tau
      exact mul_le_mul hvar (pow_le_pow_left₀ (by positivity) hrat_lb τ)
        (by positivity) (le_of_lt hC0_pos)
    have hCτ_pos : 0 < C τ := lt_of_lt_of_le (by positivity) htau_lb
    have hdiv_tau : C 0 / C τ ≤ (C 0 / C 1) ^ τ := by
      have hp_pos : 0 < (C 1 / C 0) ^ τ := pow_pos (div_pos hC1_pos hC0_pos) τ
      have h1 : C 0 / C τ ≤ C 0 / (C 0 * (C 1 / C 0) ^ τ) :=
        div_le_div_of_nonneg_left (le_of_lt hC0_pos) (mul_pos hC0_pos hp_pos) hpow_tau
      have h2 : C 0 / (C 0 * (C 1 / C 0) ^ τ) = (C 0 / C 1) ^ τ := by
        rw [div_mul_eq_div_div, div_self (ne_of_gt hC0_pos), one_div, ← inv_pow, inv_div]
      rwa [h2] at h1
    have hlog_tau :
        Real.log (C 0 / C τ) ≤
          (τ : ℝ) * (Real.log (K / c₀) + ((D + 2 : ℕ) : ℝ) * Real.log β) := by
      have h1 := Real.log_le_log (div_pos hC0_pos hCτ_pos) hdiv_tau
      rw [Real.log_pow] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg τ))
    exact ⟨htau_lb, hCτ_pos, hlog_tau⟩
  refine ⟨hC1_lb, hlog1, hall, fun {τ} hτ_lt => ?_⟩
  have hC_succ_pos : 0 < C (τ + 1) := (hall (by omega : τ + 1 ≤ M₀)).2.1
  have hos := temporalCorrelator_periodicTurnaround_secantRoot_and_weakCoupling_stepRatio_bounds.1
    heven0 hM₀ hβ_nn hO_zero hO_gauge hO_cont
  have hhier := hos.2.2.2.1 (τ₁ := τ) (τ₂ := τ) le_rfl hτ_lt hC_succ_pos
  have hstep_ge : (c₀ / K) / β ^ (D + 2) ≤ C (τ + 1) / C τ :=
    le_trans hrat_lb hhier.2.2.2.2.2.1
  refine ⟨hstep_ge, hhier.2.2.2.2.2.2.2, fun {s} hs => ?_⟩
  induction s with
  | zero =>
      simp only [pow_zero, Nat.add_zero]
      rw [div_self (ne_of_gt (hall (le_of_lt hτ_lt)).2.1)]
  | succ s ihs =>
      have hs_lt : τ + s < M₀ := by omega
      have hnext_pos : 0 < C (τ + s + 1) := (hall (by omega : τ + s + 1 ≤ M₀)).2.1
      have hh_next := hos.2.2.2.1 (τ₁ := 0) (τ₂ := τ + s) (Nat.zero_le _) hs_lt hnext_pos
      have hstep_next : (c₀ / K) / β ^ (D + 2) ≤ C (τ + s + 1) / C (τ + s) :=
        le_trans hrat_lb (by simpa using hh_next.2.2.2.2.2.2.1)
      have hC_τ_pos : 0 < C τ := (hall (le_of_lt hτ_lt)).2.1
      have hC_τs_pos : 0 < C (τ + s) := (hall (le_of_lt hs_lt)).2.1
      calc ((c₀ / K) / β ^ (D + 2)) ^ (s + 1)
          = ((c₀ / K) / β ^ (D + 2)) ^ s * ((c₀ / K) / β ^ (D + 2)) := pow_succ _ _
        _ ≤ (C (τ + s) / C τ) * (C (τ + s + 1) / C (τ + s)) :=
            mul_le_mul (ihs (le_of_lt hs_lt)) hstep_next
              (by positivity) (le_of_lt (div_pos hC_τs_pos hC_τ_pos))
        _ = C (τ + (s + 1)) / C τ := by
            rw [show τ + (s + 1) = τ + s + 1 by omega]
            field_simp [ne_of_gt hC_τ_pos, ne_of_gt hC_τs_pos]

private theorem axisLineHolonomy_eq_lineHolonomy_m46
    {N : ℕ} {L : Fin 4 → ℕ} (μ : Fin 4) (z : Site4D L) (U : GaugeConfig N L) (m : ℕ) :
    axisLineHolonomy μ z U m = lineHolonomy z μ m U := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hsite : Function.update z μ (z μ + (m : ZMod (L μ))) = shiftSiteN z μ m := by
        ext α
        by_cases hα : α = μ
        · subst hα; simp [shiftSiteN_coord_self_m46]
        · simp [Function.update_of_ne hα, shiftSiteN_coord_other_m46 _ μ α hα]
      change axisLineHolonomy μ z U m *
          U (Function.update z μ (z μ + (m : ZMod (L μ))), μ) =
        lineHolonomy z μ m U * U (shiftSiteN z μ m, μ)
      rw [ih, hsite]

private theorem coarseBlockPlaquetteHolonomy_eq_planarRectLoopHolonomy_m46
    {N : ℕ} {L : Fin 4 → ℕ} (μ ν : Fin 4) (b : ℕ) (x : Site4D L) (U : GaugeConfig N L) :
    coarseBlockPlaquetteHolonomy μ ν b x U = planarRectLoopHolonomy x μ ν b b U := by
  unfold coarseBlockPlaquetteHolonomy planarRectLoopHolonomy
  have hs1 : Function.update x μ (x μ + (b : ZMod (L μ))) = shiftSiteN x μ b := by
    ext α
    by_cases hα : α = μ
    · subst hα; simp [shiftSiteN_coord_self_m46]
    · simp [Function.update_of_ne hα, shiftSiteN_coord_other_m46 _ μ α hα]
  have hs2 : Function.update x ν (x ν + (b : ZMod (L ν))) = shiftSiteN x ν b := by
    ext α
    by_cases hα : α = ν
    · subst hα; simp [shiftSiteN_coord_self_m46]
    · simp [Function.update_of_ne hα, shiftSiteN_coord_other_m46 _ ν α hα]
  rw [hs1, hs2,
    axisLineHolonomy_eq_lineHolonomy_m46,
    axisLineHolonomy_eq_lineHolonomy_m46,
    axisLineHolonomy_eq_lineHolonomy_m46,
    axisLineHolonomy_eq_lineHolonomy_m46]

/-- **Flagship Theorem 1 (Arbitrary-Size `R × T` Spatial Rectangular Wilson Loop Sharp
`2 N² (R + T)`-Degree Bochner–Fourier Transfer & Constructive All-Time Survival)**:
1. **Sharp Perimeter-Degree `2 N² (R + T)` Equal-Time-to-Unit-Time Bochner–Fourier Inequality**:
   On every even 4D periodic torus `L α = 2 * M α` (`2 ≤ M α`) at coupling `2 ≤ β` with
   `Real.log β ≤ (L 3 : ℝ)` (`2 ≤ N`), for every zero-slice site `x₀` (`x₀ 0 = 0`) and dimensions
   `1 ≤ R`, `R + 1 ≤ M 1`, `1 ≤ T`, `T + 1 ≤ M 2`, the `(1, 2)`-plane spatial rectangular Wilson
   loop `W_{R × T} = planarRectWilsonLoopRe x₀ 1 2 R T` satisfies
   `(C_{W_{R × T}}(0))² ≤ rectLoopSharpPolyConst N R T * β ^ (2 * N ^ 2 * (R + T)) * C_{W_{R × T}}(1)`,
   where `rectLoopSharpPolyConst N R T > 0` depends ONLY on `(N, R, T)` (completely independent of
   `L 0, L 1, L 2, L 3` and `β`).
2. **General Mean-Aligned `R × T` All-Time Polynomial Correlator Survival**:
   Whenever `0 < c_mean ≤ |⟨W_{R × T}⟩_β|`, setting
   `c_var := ((R + (T - 1) : ℕ) : ℝ) * (((N : ℝ)² - 1) / (576 * (N : ℝ)²)) * c_mean² > 0` and
   `D := 2 * N² * (R + T)` gives `c_var / β² ≤ C_{W_{R × T}}(0)`, unit-time survival
   `(c_var² / rectLoopSharpPolyConst N R T) / β ^ (D + 4) ≤ C_{W_{R × T}}(1)`, consecutive
   step-ratio survival
   `(c_var / rectLoopSharpPolyConst N R T) / β ^ (D + 2) ≤ C_{W_{R × T}}(τ + 1) / C_{W_{R × T}}(τ) ≤ 1`
   (`0 ≤ τ < M 0`), and all-time survival
   `(c_var / β²) * ((c_var / rectLoopSharpPolyConst N R T) / β ^ (D + 2)) ^ τ ≤ C_{W_{R × T}}(τ)`
   for all `0 ≤ τ ≤ M 0`.
3. **Unconditional Constructive (`∃ β₀`-Free) `b × b` Square Spatial Wilson-Loop All-Time Survival**:
   For every `1 ≤ b` (`b + 1 ≤ M 1`, `b + 1 ≤ M 2`) and every
   `β ≥ max 2 (2 * ((b : ℝ) ^ 4) * stage1CancelRate N)` with `∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)`,
   `1 / 2 ≤ ⟨W_{b × b}⟩_β` holds unconditionally and `W_{b × b}` satisfies all-time (`0 ≤ τ ≤ M 0`)
   polynomial survival with `c_var_b := ((b + (b - 1) : ℕ) : ℝ) * (((N : ℝ)² - 1) / (2304 * (N : ℝ)²))`
   and degree `D_b := 4 * b * N²`. -/
theorem planarRectWilsonLoopRe_sharp_perimeter_bochner_and_allTime_correlator_survival
    {N : ℕ} (hN : 2 ≤ N) :
    (∀ {L M : Fin 4 → ℕ} [∀ α, NeZero (L α)],
      (∀ α : Fin 4, L α = 2 * M α) → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ {β : ℝ}, 2 ≤ β → Real.log β ≤ (L 3 : ℝ) →
      ∀ (x₀ : Site4D L), x₀ 0 = 0 →
      ∀ {R T : ℕ}, 1 ≤ R → R + 1 ≤ M 1 → 1 ≤ T → T + 1 ≤ M 2 →
        let W := planarRectWilsonLoopRe (N := N) x₀ 1 2 R T
        0 < rectLoopSharpPolyConst N R T ∧
        (sliceConnectedCorrelator N L β W 0) ^ 2 ≤
          rectLoopSharpPolyConst N R T * β ^ (2 * N ^ 2 * (R + T)) *
            sliceConnectedCorrelator N L β W 1) ∧
    (∀ {L M : Fin 4 → ℕ} [∀ α, NeZero (L α)],
      (∀ α : Fin 4, L α = 2 * M α) → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ {β : ℝ}, 2 ≤ β → Real.log β ≤ (L 3 : ℝ) →
      ∀ (x₀ : Site4D L), x₀ 0 = 0 →
      ∀ {R T : ℕ}, 1 ≤ R → R + 1 ≤ M 1 → 1 ≤ T → T + 1 ≤ M 2 →
      ∀ {c_mean : ℝ}, 0 < c_mean →
        c_mean ≤ |wilsonExpectation N L β (planarRectWilsonLoopRe x₀ 1 2 R T)| →
        let W := planarRectWilsonLoopRe (N := N) x₀ 1 2 R T
        let C := sliceConnectedCorrelator N L β W
        let c_var : ℝ :=
          ((R + (T - 1) : ℕ) : ℝ) * (((N : ℝ) ^ 2 - 1) / (576 * (N : ℝ) ^ 2)) * c_mean ^ 2
        let K : ℝ := rectLoopSharpPolyConst N R T
        let D : ℕ := 2 * N ^ 2 * (R + T)
        c_var / β ^ 2 ≤ C 0 ∧
        (c_var ^ 2 / K) / β ^ (D + 4) ≤ C 1 ∧
        Real.log (C 0 / C 1) ≤ Real.log (K / c_var) + ((D + 2 : ℕ) : ℝ) * Real.log β ∧
        (∀ {τ : ℕ}, τ ≤ M 0 →
          (c_var / β ^ 2) * ((c_var / K) / β ^ (D + 2)) ^ τ ≤ C τ ∧
          0 < C τ ∧
          Real.log (C 0 / C τ) ≤
            (τ : ℝ) * (Real.log (K / c_var) + ((D + 2 : ℕ) : ℝ) * Real.log β)) ∧
        (∀ {τ : ℕ}, τ < M 0 →
          (c_var / K) / β ^ (D + 2) ≤ C (τ + 1) / C τ ∧
          C (τ + 1) / C τ ≤ 1 ∧
          ∀ {s : ℕ}, τ + s ≤ M 0 →
            ((c_var / K) / β ^ (D + 2)) ^ s ≤ C (τ + s) / C τ)) ∧
    (∀ {L M : Fin 4 → ℕ} [∀ α, NeZero (L α)],
      (∀ α : Fin 4, L α = 2 * M α) → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ {b : ℕ}, 1 ≤ b → b + 1 ≤ M 1 → b + 1 ≤ M 2 →
      ∀ {β : ℝ}, max 2 (2 * ((b : ℝ) ^ 4) * stage1CancelRate N) ≤ β →
      (∀ i : Fin 3, Real.log β ≤ (L i.succ : ℝ)) →
      ∀ (x₀ : Site4D L), x₀ 0 = 0 →
        let W := planarRectWilsonLoopRe (N := N) x₀ 1 2 b b
        let C := sliceConnectedCorrelator N L β W
        let c_var : ℝ :=
          ((b + (b - 1) : ℕ) : ℝ) * (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2))
        let K : ℝ := rectLoopSharpPolyConst N b b
        let D : ℕ := 4 * b * N ^ 2
        (1 / 2 : ℝ) ≤ wilsonExpectation N L β W ∧
        c_var / β ^ 2 ≤ C 0 ∧
        (c_var ^ 2 / K) / β ^ (D + 4) ≤ C 1 ∧
        (∀ {τ : ℕ}, τ ≤ M 0 →
          (c_var / β ^ 2) * ((c_var / K) / β ^ (D + 2)) ^ τ ≤ C τ ∧ 0 < C τ) ∧
        (∀ {τ : ℕ}, τ < M 0 →
          (c_var / K) / β ^ (D + 2) ≤ C (τ + 1) / C τ ∧ C (τ + 1) / C τ ≤ 1)) := by
  have hN1 : 1 ≤ N := by omega
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN21_pos : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by nlinarith
  have hpart2 :
      ∀ {L M : Fin 4 → ℕ} [∀ α, NeZero (L α)],
        (∀ α : Fin 4, L α = 2 * M α) → (∀ α : Fin 4, 2 ≤ M α) →
        ∀ {β : ℝ}, 2 ≤ β → Real.log β ≤ (L 3 : ℝ) →
        ∀ (x₀ : Site4D L), x₀ 0 = 0 →
        ∀ {R T : ℕ}, 1 ≤ R → R + 1 ≤ M 1 → 1 ≤ T → T + 1 ≤ M 2 →
        ∀ {c_mean : ℝ}, 0 < c_mean →
          c_mean ≤ |wilsonExpectation N L β (planarRectWilsonLoopRe x₀ 1 2 R T)| →
          let W := planarRectWilsonLoopRe (N := N) x₀ 1 2 R T
          let C := sliceConnectedCorrelator N L β W
          let c_var : ℝ :=
            ((R + (T - 1) : ℕ) : ℝ) * (((N : ℝ) ^ 2 - 1) / (576 * (N : ℝ) ^ 2)) * c_mean ^ 2
          let K : ℝ := rectLoopSharpPolyConst N R T
          let D : ℕ := 2 * N ^ 2 * (R + T)
          c_var / β ^ 2 ≤ C 0 ∧
          (c_var ^ 2 / K) / β ^ (D + 4) ≤ C 1 ∧
          Real.log (C 0 / C 1) ≤ Real.log (K / c_var) + ((D + 2 : ℕ) : ℝ) * Real.log β ∧
          (∀ {τ : ℕ}, τ ≤ M 0 →
            (c_var / β ^ 2) * ((c_var / K) / β ^ (D + 2)) ^ τ ≤ C τ ∧
            0 < C τ ∧
            Real.log (C 0 / C τ) ≤
              (τ : ℝ) * (Real.log (K / c_var) + ((D + 2 : ℕ) : ℝ) * Real.log β)) ∧
          (∀ {τ : ℕ}, τ < M 0 →
            (c_var / K) / β ^ (D + 2) ≤ C (τ + 1) / C τ ∧
            C (τ + 1) / C τ ≤ 1 ∧
            ∀ {s : ℕ}, τ + s ≤ M 0 →
              ((c_var / K) / β ^ (D + 2)) ^ s ≤ C (τ + s) / C τ) := by
    intro L M _ heven hM2 β hβ hlogL3 x₀ hx0 R T hR1 hRM hT1 hTM c_mean hc_mean hmean_le
      W C c_var K D
    have hβ_pos : 0 < β := by linarith
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    have hL2 : ∀ α : Fin 4, 2 ≤ L α := fun α => by have := heven α; have := hM2 α; omega
    have hRL : R < L 1 := by have := heven 1; omega
    have hTL : T < L 2 := by have := heven 2; omega
    have hdrop := spatialPlanarRectWilsonLoopRe_positiveTime_correlator_drop_ge_inv_beta_sq
      hN hL2 (hM2 0) (heven 0) hβ_pos x₀ hx0
      (by decide : (1 : Fin 4) ≠ 0) (by decide : (2 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2)
      hR1 hRL hT1 hTL
    have hC1_nn : 0 ≤ C 1 :=
      sliceConnectedCorrelator_nonneg_all_times (heven 0) (hM2 0) (le_of_lt hβ_pos)
        hdrop.1
        (fun g U => planarRectWilsonLoopRe_gaugeTransform g x₀ 1 2 R T U)
        (continuous_planarRectWilsonLoopRe x₀ 1 2 R T) 1
    have hd1 := hdrop.2.2 1 le_rfl (by have := hM2 0; omega)
    have hsq_mean : c_mean ^ 2 ≤ (wilsonExpectation N L β W) ^ 2 := by
      conv_rhs => rw [← sq_abs]
      exact pow_le_pow_left₀ (le_of_lt hc_mean) hmean_le 2
    have hvar_ge : c_var / β ^ 2 ≤ C 0 := by
      have hcoeff_le :
          c_var / β ^ 2 ≤
            ((R + (T - 1) : ℕ) : ℝ) *
              ((((N : ℝ) ^ 2 - 1) / (576 * (N : ℝ) ^ 2 * β ^ 2)) *
                (wilsonExpectation N L β W) ^ 2) := by
        have hrew :
            c_var / β ^ 2 =
              ((R + (T - 1) : ℕ) : ℝ) *
                ((((N : ℝ) ^ 2 - 1) / (576 * (N : ℝ) ^ 2 * β ^ 2)) * c_mean ^ 2) := by
          dsimp only [c_var]; field_simp [hNr_ne, hβ_ne]
        rw [hrew]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsq_mean (by positivity))
          (Nat.cast_nonneg _)
      dsimp only [C] at hC1_nn ⊢
      linarith
    have hc_var_pos : 0 < c_var := by
      dsimp only [c_var]
      have hRT_pos : (0 : ℝ) < ((R + (T - 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have hsq_boch := planarRectWilsonLoopRe_correlator_zero_sq_le_sharp_poly_one_m46
      hN heven hM2 hβ hlogL3 x₀ hx0 hR1 hRM hT1 hTM
    have hsurv := allTime_poly_survival_and_stepRatio_of_sq_le_and_var_m46
      (heven 0) (hM2 0) (by linarith : (1 : ℝ) ≤ β) hc_var_pos
      (rectLoopSharpPolyConst_pos_m46 hN1 R T)
      hdrop.1
      (fun g U => planarRectWilsonLoopRe_gaugeTransform g x₀ 1 2 R T U)
      (continuous_planarRectWilsonLoopRe x₀ 1 2 R T)
      hsq_boch hvar_ge
    exact ⟨hvar_ge, hsurv.1, hsurv.2.1, hsurv.2.2.1, hsurv.2.2.2⟩
  refine ⟨fun {_L _M} _ heven hM2 {_β} hβ hlogL3 x₀ hx0 {_R _T} hR1 hRM hT1 hTM =>
      ⟨rectLoopSharpPolyConst_pos_m46 hN1 _ _,
       planarRectWilsonLoopRe_correlator_zero_sq_le_sharp_poly_one_m46
         hN heven hM2 hβ hlogL3 x₀ hx0 hR1 hRM hT1 hTM⟩,
    hpart2,
    fun {_L _M} _ heven hM2 {_b} hb1 hbM1 hbM2 {β} hβ hlogLs x₀ hx0 => ?_⟩
  intro W C c_var K D
  have hβ2 : 2 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_st : 2 * ((_b : ℝ) ^ 4) * stage1CancelRate N ≤ β := le_trans (le_max_right _ _) hβ
  have hβ1 : 1 ≤ β := by linarith
  have hβ_pos : 0 < β := by linarith
  have hbL1 : _b ≤ _L 1 := by have := heven 1; omega
  have hbL2 : _b ≤ _L 2 := by have := heven 2; omega
  have hstokes :=
    ((coarseBlockPlaquette_stokes_and_peierls_concentration
      (N := N) (L := _L) (show (1 : Fin 4) < 2 by decide) _b x₀).2.2.2
      hN heven hM2 hb1 hbL1 hbL2 hβ1 hlogLs).1
  have hmean_ge : (1 / 2 : ℝ) ≤ wilsonExpectation N _L β W := by
    have hone : wilsonExpectation N _L β (fun _ => (1 : ℝ)) = 1 := by
      unfold wilsonExpectation partitionFunction
      simp only [one_mul]; exact div_self (ne_of_gt (partitionFunction_pos N _L β))
    have hpt : W = fun U => (1 : ℝ) +
        (-(1 / (2 * (N : ℝ)))) *
          frobNormSq ((coarseBlockPlaquetteHolonomy 1 2 _b x₀ U).1 - 1) := by
      funext U
      dsimp only [W]
      unfold planarRectWilsonLoopRe
      rw [← coarseBlockPlaquetteHolonomy_eq_planarRectLoopHolonomy_m46]
      have hd := plaquetteDefect_eq_frobNormSq_div hN1
        (coarseBlockPlaquetteHolonomy 1 2 _b x₀ U)
      field_simp [hNr_ne] at hd ⊢
      linarith
    have cfrob : Continuous (fun U : GaugeConfig N _L =>
        frobNormSq ((coarseBlockPlaquetteHolonomy 1 2 _b x₀ U).1 - 1)) := by
      have hfn : (fun U : GaugeConfig N _L =>
          frobNormSq ((coarseBlockPlaquetteHolonomy 1 2 _b x₀ U).1 - 1)) =
          fun U => (2 * (N : ℝ)) * (1 - W U) := by
        funext U
        dsimp only [W]
        unfold planarRectWilsonLoopRe
        rw [← coarseBlockPlaquetteHolonomy_eq_planarRectLoopHolonomy_m46]
        have hd := plaquetteDefect_eq_frobNormSq_div hN1
          (coarseBlockPlaquetteHolonomy 1 2 _b x₀ U)
        field_simp [hNr_ne] at hd ⊢
        linarith
      rw [hfn]
      exact continuous_const_mul_fn_m46 _
        (continuous_sub_fn_m46 continuous_const (continuous_planarRectWilsonLoopRe x₀ 1 2 _b _b))
    have hadd := wilsonExpectation_add β (f := fun _ : GaugeConfig N _L => (1 : ℝ))
      (g := fun U => (-(1 / (2 * (N : ℝ)))) *
        frobNormSq ((coarseBlockPlaquetteHolonomy 1 2 _b x₀ U).1 - 1))
      continuous_const (continuous_const_mul_fn_m46 _ cfrob)
    have hcm := wilsonExpectation_const_mul β (-(1 / (2 * (N : ℝ))))
      (fun U : GaugeConfig N _L => frobNormSq ((coarseBlockPlaquetteHolonomy 1 2 _b x₀ U).1 - 1))
    have hW_exp : wilsonExpectation N _L β W =
        1 - (1 / (2 * (N : ℝ))) *
          wilsonExpectation N _L β
            (fun U => frobNormSq ((coarseBlockPlaquetteHolonomy 1 2 _b x₀ U).1 - 1)) := by
      conv_lhs => rw [hpt]
      rw [hadd, hone, hcm]
      ring
    rw [hW_exp]
    have hdef_le :
        (1 / (2 * (N : ℝ))) *
          wilsonExpectation N _L β
            (fun U => frobNormSq ((coarseBlockPlaquetteHolonomy 1 2 _b x₀ U).1 - 1)) ≤
        1 / 2 := by
      calc (1 / (2 * (N : ℝ))) *
              wilsonExpectation N _L β
                (fun U => frobNormSq ((coarseBlockPlaquetteHolonomy 1 2 _b x₀ U).1 - 1))
          ≤ (1 / (2 * (N : ℝ))) *
              ((2 * (N : ℝ) * stage1CancelRate N * ((_b : ℝ) ^ 4)) / β) :=
            mul_le_mul_of_nonneg_left hstokes (by positivity)
        _ = (((_b : ℝ) ^ 4) * stage1CancelRate N) / β := by
            field_simp [hNr_ne, ne_of_gt hβ_pos]
        _ ≤ 1 / 2 := by
            rw [div_le_iff₀ hβ_pos]; linarith
    linarith
  have habs_ge : (1 / 2 : ℝ) ≤ |wilsonExpectation N _L β W| :=
    le_trans hmean_ge (le_abs_self _)
  have hp := hpart2 heven hM2 hβ2 (hlogLs 2) x₀ hx0 hb1 hbM1 hb1 hbM2
    (by norm_num : (0 : ℝ) < 1 / 2) habs_ge
  have hc_eq :
      ((_b + (_b - 1) : ℕ) : ℝ) * (((N : ℝ) ^ 2 - 1) / (576 * (N : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ 2 =
        c_var := by
    dsimp only [c_var]; field_simp [hNr_ne]; ring
  have hD_eq : 2 * N ^ 2 * (_b + _b) = D := by dsimp only [D]; ring
  rw [hc_eq, hD_eq] at hp
  exact ⟨hmean_ge, hp.1, hp.2.1,
    fun {_τ} hτ => ⟨(hp.2.2.2.1 hτ).1, (hp.2.2.2.1 hτ).2.1⟩,
    fun {_τ} hτ => ⟨(hp.2.2.2.2 hτ).1, (hp.2.2.2.2 hτ).2.1⟩⟩

/-! ## Section 2: Direct Constructive 4D-Volume-Uniform Lower Bounds on Coarse-Scale Effective-RG
Temporal Correlators & Unconditional Closed-Loop Macroscopic-Lag (`2^k · τ`) Step-Ratio Coupling -/

private theorem embedEvenSite_zero_coord_m46
    {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {y : Site4D M} (hy0 : y 0 = 0) :
    embedEvenSite y 0 = 0 := by
  unfold embedEvenSite
  rw [hy0, ZMod.val_zero]
  simp

private theorem embedRGScaleSite_zero_coord_m46
    (k : ℕ) {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] {y : Site4D M} (hy0 : y 0 = 0) :
    embedRGScaleSite k y 0 = 0 := by
  induction k with
  | zero => exact hy0
  | succ k ih =>
      dsimp only [embedRGScaleSite]
      exact embedEvenSite_zero_coord_m46 ih

private theorem pow_antitone_of_pos_le_one_m46 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {a b : ℕ} (hab : a ≤ b) : r ^ b ≤ r ^ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  have hd_le : r ^ d ≤ 1 := pow_le_one₀ hr0 hr1
  have ha_nn : 0 ≤ r ^ a := pow_nonneg hr0 a
  calc r ^ a * r ^ d ≤ r ^ a * 1 := mul_le_mul_of_nonneg_left hd_le ha_nn
    _ = r ^ a := mul_one _

/-- **Flagship Theorem 2 (Direct Constructive `∃ β₀`-Free 4D-Volume-Uniform Lower Bounds on
Coarse-Scale Effective-RG Temporal Correlators Across All Scales `k : ℕ` & Unconditional
Closed-Loop Macroscopic-Lag `2^k · τ` Step-Ratio Coupling)**:
For every `2 ≤ N`, RG scale depth `k : ℕ`, even coarse 4D torus `M α = 2 * M_half α`
(`∀ α, 2 ≤ M_half α`), coupling `β ≥ constructiveMultiscaleThreshold N k` satisfying
`∀ i : Fin 3, Real.log β ≤ (rgScaleLattice k M i.succ : ℝ)`, and coarse zero-slice site
`y : Site4D M` (`y 0 = 0`), letting `Lk := rgScaleLattice k M`,
`wk := iteratedPushWeight k (boltzmannWeight β)`, `P_y := zeroSliceSpatialPlaquette y`,
`C_c := weightedConnectedCorrelator wk P_y`, `c_var := coarsePlaqVarianceConst N k`,
`K_k := coarsePlaqSharpPolyConst N k`, `D_k := 4 * (2 ^ k) * N ^ 2`,
`r_fine := (c_var / K_k) / β ^ (D_k + 2)`, and `r_coarse := r_fine ^ (2 ^ k)`:
1. **Direct Coarse Effective-RG All-Time Positivity, Half-Torus & Full-Torus Polynomial Lower
   Bounds, Coarse Step-Ratio Sandwich, and Logarithmic Coarse Effective-Mass Ceiling**:
   - `0 < c_var ∧ 0 < K_k ∧ 0 < r_fine ∧ r_fine ≤ 1 ∧ 0 < r_coarse ∧ r_coarse ≤ 1`,
   - `c_var / β² ≤ weightedVariance wk P_y ≤ (72 * 256^k * exp(c_1(N)/6)) / β²`,
   - `∀ τ : ℕ, 0 < C_c τ` (strict positivity across **all** coarse integer lags `τ : ℕ`),
   - for every `0 ≤ τ ≤ M_half 0`:
     `(c_var / β²) * r_coarse ^ τ ≤ C_c τ` and
     `Real.log (C_c 0 / C_c τ) ≤ (2^k * τ) * (Real.log (K_k / c_var) + (D_k + 2) * Real.log β)`,
   - for every `0 ≤ τ ≤ M 0` (across the entire coarse Euclidean period, via coarse midpoint
     reflection `min τ (M 0 - τ) ≤ M_half 0`):
     `(c_var / β²) * r_coarse ^ (min τ (M 0 - τ)) ≤ C_c τ` and
     `(c_var / β²) * r_coarse ^ τ ≤ C_c τ`,
   - for every `0 ≤ τ < M_half 0`:
     `r_coarse ≤ C_c (τ + 1) / C_c τ ≤ 1` and
     `∀ s, τ + s ≤ M_half 0 → r_coarse ^ s ≤ C_c (τ + s) / C_c τ`,
   with **all constants completely independent of `M 0, M 1, M 2, M 3`**.
2. **Unconditional Closed-Loop Macroscopic-Lag (`2^k · τ`) Single-Step & Multi-Step Fine Ratio
   Bounds (Discharging `c_IR` Directly in Module #45's Step-Ratio Bridge)**:
   For `F_P := P_y ∘ pureRGDecimate k` and `C_F := sliceConnectedCorrelator N Lk β F_P`:
   - `iteratedExpectedUVVarianceSum k (boltzmannWeight β) F_P = 0`, and
   - for every `1 ≤ τ < M_half 0`, `0 < c_var * r_coarse ^ τ ≤ β² * C_c τ` feeds directly into
     `multiscaleSlabCollarVariance_decomposition_and_macroscopicLag_stepRatio_bridge.2.1`
     (`C_uv_ub = 0`), establishing **both** the direct sharp perimeter-Bochner single-step ratio
     `r_fine ≤ C_F (2^k * τ + 1) / C_F (2^k * τ) ≤ 1` and the closed-loop RG-bridge ratio
     `exp(-ln(C_var_ub / (c_var * r_coarse ^ τ)) / (2^k * τ)) ≤ C_F (2^k * τ + 1) / C_F (2^k * τ)`
     (plus `s`-step bounds across `2^k * τ + s ≤ 2^k * M_half 0`) with zero unproved `c_IR`
     assumption. -/
theorem coarseEffectiveRG_correlator_allTime_poly_lower_and_stepRatio_bounds
    {N : ℕ} (hN : 2 ≤ N) (k : ℕ)
    {M M_half : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (heven_M : ∀ α : Fin 4, M α = 2 * M_half α)
    (hMh2 : ∀ α : Fin 4, 2 ≤ M_half α)
    {β : ℝ} (hβ_thr : constructiveMultiscaleThreshold N k ≤ β)
    (hlogLs : ∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ))
    {y : Site4D M} (hy0 : y 0 = 0) :
    let Lk := rgScaleLattice k M
    let wk := iteratedPushWeight k (boltzmannWeight (N := N) (L := Lk) β)
    let P_y := zeroSliceSpatialPlaquette (N := N) y
    let C_c := weightedConnectedCorrelator wk P_y
    let c_var := coarsePlaqVarianceConst N k
    let K_k := coarsePlaqSharpPolyConst N k
    let D_k : ℕ := 4 * (2 ^ k) * N ^ 2
    let r_fine : ℝ := (c_var / K_k) / β ^ (D_k + 2)
    let r_coarse : ℝ := r_fine ^ (2 ^ k)
    let C_var_ub : ℝ := 72 * ((256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)
    let F_P : GaugeConfig N Lk → ℝ := P_y ∘ pureRGDecimate k
    let C_F := sliceConnectedCorrelator N Lk β F_P
    ((0 < c_var ∧ 0 < K_k ∧ 0 < r_fine ∧ r_fine ≤ 1 ∧ 0 < r_coarse ∧ r_coarse ≤ 1) ∧
      (c_var / β ^ 2 ≤ weightedVariance wk P_y ∧
        weightedVariance wk P_y ≤ C_var_ub / β ^ 2) ∧
      (∀ τ : ℕ, 0 < C_c τ) ∧
      (∀ {τ : ℕ}, τ ≤ M_half 0 →
        (c_var / β ^ 2) * r_coarse ^ τ ≤ C_c τ ∧
        Real.log (C_c 0 / C_c τ) ≤
          ((2 ^ k * τ : ℕ) : ℝ) *
            (Real.log (K_k / c_var) + ((D_k + 2 : ℕ) : ℝ) * Real.log β)) ∧
      (∀ {τ : ℕ}, τ ≤ M 0 →
        (c_var / β ^ 2) * r_coarse ^ (min τ (M 0 - τ)) ≤ C_c τ ∧
        (c_var / β ^ 2) * r_coarse ^ τ ≤ C_c τ) ∧
      (∀ {τ : ℕ}, τ < M_half 0 →
        r_coarse ≤ C_c (τ + 1) / C_c τ ∧
        C_c (τ + 1) / C_c τ ≤ 1 ∧
        ∀ {s : ℕ}, τ + s ≤ M_half 0 →
          r_coarse ^ s ≤ C_c (τ + s) / C_c τ)) ∧
    (iteratedExpectedUVVarianceSum k
        (boltzmannWeight (N := N) (L := Lk) β) F_P = 0 ∧
      ∀ {τ : ℕ}, 1 ≤ τ → τ < M_half 0 →
        0 < c_var * r_coarse ^ τ ∧
        c_var * r_coarse ^ τ ≤ β ^ 2 * C_c τ ∧
        r_fine ≤ C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
        Real.exp (-(Real.log (C_var_ub / (c_var * r_coarse ^ τ))) / ((2 ^ k * τ : ℕ) : ℝ)) ≤
          C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ∧
        C_F (2 ^ k * τ + 1) / C_F (2 ^ k * τ) ≤ 1 ∧
        ∀ {s : ℕ}, 2 ^ k * τ + s ≤ 2 ^ k * M_half 0 →
          r_fine ^ s ≤ C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ) ∧
          (Real.exp
            (-(Real.log (C_var_ub / (c_var * r_coarse ^ τ))) / ((2 ^ k * τ : ℕ) : ℝ))) ^ s ≤
            C_F (2 ^ k * τ + s) / C_F (2 ^ k * τ)) := by
  intro Lk wk P_y C_c c_var K_k D_k r_fine r_coarse C_var_ub F_P C_F
  have hN1 : 1 ≤ N := by omega
  have hNr_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ_wc : constructiveWeakCouplingThreshold N ≤ β :=
    le_trans (le_max_left _ _) hβ_thr
  have hβ2 : (2 : ℝ) ≤ β := le_trans (le_max_left _ _) hβ_wc
  have hβ_pos : 0 < β := by linarith
  have hβ_nn : 0 ≤ β := le_of_lt hβ_pos
  have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
  have hc_var_pos : 0 < c_var := coarsePlaqVarianceConst_pos_m46 hN k
  have hK_pos : 0 < K_k := coarsePlaqSharpPolyConst_pos_m46 hN1 k
  have hr_fine_pos : 0 < r_fine := by dsimp only [r_fine]; positivity
  have hr_coarse_pos : 0 < r_coarse := pow_pos hr_fine_pos (2 ^ k)
  have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
    (N := N) k (M := M)
  let Mfine_half : Fin 4 → ℕ := fun α => 2 ^ k * M_half α
  have heven_fine : ∀ α : Fin 4, Lk α = 2 * Mfine_half α := by
    intro α
    dsimp only [Lk, Mfine_half]
    rw [hcas.1.1 α]
    unfold dyadicLattice
    rw [heven_M α]
    ring
  have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  have hMfine_half2 : ∀ α : Fin 4, 2 ≤ Mfine_half α := by
    intro α
    dsimp only [Mfine_half]
    have h2 : 2 ≤ M_half α := hMh2 α
    nlinarith
  have h2k_M1 : 2 ^ k + 1 ≤ Mfine_half 1 := by
    dsimp only [Mfine_half]
    have h2 : 2 ≤ M_half 1 := hMh2 1
    nlinarith
  have h2k_M2 : 2 ^ k + 1 ≤ Mfine_half 2 := by
    dsimp only [Mfine_half]
    have h2 : 2 ≤ M_half 2 := hMh2 2
    nlinarith
  have hm45 := multiscaleEffectiveRG_zeroSlice_osPositivity_logConvexity_and_perimeter_variance_growth
    (N := N) (M := M)
  have hrect_fn : F_P = planarRectWilsonLoopRe (embedRGScaleSite k y) 1 2 (2 ^ k) (2 ^ k) :=
    funext ((hm45.1 k).2.2.2 hy0)
  have hos_c := hm45.2.1 k (heven_M 0) (hMh2 0) hβ_nn
    (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette y)
    (zeroSliceSpatialPlaquette_gaugeTransform y)
    (continuous_zeroSliceSpatialPlaquette y)
  rcases hos_c with ⟨hpull, _, hrefl_c, _, hanti_c, _, _⟩
  have hperim := hm45.2.2 hN k heven_M hMh2 hβ_thr hlogLs hy0
  have hmean_W :
      (1 / 2 : ℝ) ≤
        |wilsonExpectation N Lk β
          (planarRectWilsonLoopRe (embedRGScaleSite k y) 1 2 (2 ^ k) (2 ^ k))| := by
    have hm1 : (1 / 2 : ℝ) ≤
        wilsonExpectation N Lk β
          (planarRectWilsonLoopRe (embedRGScaleSite k y) 1 2 (2 ^ k) (2 ^ k)) := by
      rw [← hrect_fn]
      exact le_trans hperim.1 (le_of_eq hpull.1)
    exact le_trans hm1 (le_abs_self _)
  have hx0 : embedRGScaleSite k y 0 = 0 := embedRGScaleSite_zero_coord_m46 k hy0
  have hsurv_raw :=
    (planarRectWilsonLoopRe_sharp_perimeter_bochner_and_allTime_correlator_survival hN).2.1
      heven_fine hMfine_half2 hβ2 (hlogLs 2) (embedRGScaleSite k y) hx0
      hpow1 h2k_M1 hpow1 h2k_M2 (by norm_num : (0 : ℝ) < 1 / 2) hmean_W
  dsimp only at hsurv_raw
  have hc_eq :
      ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
          (((N : ℝ) ^ 2 - 1) / (576 * (N : ℝ) ^ 2)) * (1 / 2 : ℝ) ^ 2 =
        c_var := by
    dsimp only [c_var, coarsePlaqVarianceConst]
    field_simp [hNr_ne]
    ring
  have hK_eq : rectLoopSharpPolyConst N (2 ^ k) (2 ^ k) = K_k := rfl
  have hD_eq : 2 * N ^ 2 * (2 ^ k + 2 ^ k) = D_k := by dsimp only [D_k]; ring
  rw [hc_eq, hK_eq, hD_eq, ← hrect_fn] at hsurv_raw
  -- `hsurv_raw` is now directly in terms of `C_F`, `c_var`, `K_k`, `D_k`!
  have hr_fine_le1 : r_fine ≤ 1 := by
    have h01 := hsurv_raw.2.2.2.2 (τ := 0) (by have := hMfine_half2 0; omega)
    exact le_trans h01.1 h01.2.1
  have hr_coarse_le1 : r_coarse ≤ 1 :=
    pow_le_one₀ (le_of_lt hr_fine_pos) hr_fine_le1
  have hCc_eq_CF : ∀ τ : ℕ, C_c τ = C_F (2 ^ k * τ) := hpull.2.2
  have hhalf_bounds :
      ∀ {τ : ℕ}, τ ≤ M_half 0 →
        (c_var / β ^ 2) * r_coarse ^ τ ≤ C_c τ ∧
        0 < C_c τ ∧
        Real.log (C_c 0 / C_c τ) ≤
          ((2 ^ k * τ : ℕ) : ℝ) *
            (Real.log (K_k / c_var) + ((D_k + 2 : ℕ) : ℝ) * Real.log β) := by
    intro τ hτ
    have ht_le : 2 ^ k * τ ≤ Mfine_half 0 :=
      Nat.mul_le_mul_left (2 ^ k) hτ
    rcases hsurv_raw.2.2.2.1 ht_le with ⟨hlb, hpos, hlog⟩
    have hpow_eq : r_fine ^ (2 ^ k * τ) = r_coarse ^ τ := by
      dsimp only [r_coarse]
      rw [pow_mul]
    rw [hCc_eq_CF τ, hCc_eq_CF 0, Nat.mul_zero]
    dsimp only [r_fine, C_F] at hlb hpos hlog ⊢
    rw [hpow_eq] at hlb
    exact ⟨hlb, hpos, hlog⟩
  have hfull_bounds :
      ∀ {τ : ℕ}, τ ≤ M 0 →
        (c_var / β ^ 2) * r_coarse ^ (min τ (M 0 - τ)) ≤ C_c τ ∧
        0 < C_c τ ∧
        (c_var / β ^ 2) * r_coarse ^ τ ≤ C_c τ := by
    intro τ hτ
    by_cases hle : τ ≤ M_half 0
    · have hmin : min τ (M 0 - τ) = τ :=
        min_eq_left (by have := heven_M 0; omega)
      rcases hhalf_bounds hle with ⟨hlb, hpos, _⟩
      rw [hmin]
      exact ⟨hlb, hpos, hlb⟩
    · have hsub_le : M 0 - τ ≤ M_half 0 := by have := heven_M 0; omega
      have hmin : min τ (M 0 - τ) = M 0 - τ :=
        min_eq_right (by have := heven_M 0; omega)
      rcases hhalf_bounds hsub_le with ⟨hlb_sub, hpos_sub, _⟩
      have hsym : C_c (M 0 - τ) = C_c τ := hrefl_c hτ
      rw [hsym] at hlb_sub hpos_sub
      rw [hmin]
      have hmon_pow : r_coarse ^ τ ≤ r_coarse ^ (M 0 - τ) :=
        pow_antitone_of_pos_le_one_m46 (le_of_lt hr_coarse_pos) hr_coarse_le1
          (by have := heven_M 0; omega)
      have hlb_raw : (c_var / β ^ 2) * r_coarse ^ τ ≤ C_c τ :=
        le_trans (mul_le_mul_of_nonneg_left hmon_pow (by positivity)) hlb_sub
      exact ⟨hlb_sub, hpos_sub, hlb_raw⟩
  have hall_pos : ∀ τ : ℕ, 0 < C_c τ := by
    intro τ
    have hmod : C_c τ = C_c (τ % M 0) := by
      dsimp only [C_c]
      unfold weightedConnectedCorrelator
      rw [ZMod.natCast_mod τ (M 0)]
    rw [hmod]
    exact (hfull_bounds (le_of_lt (Nat.mod_lt τ (NeZero.pos (M 0))))).2.1
  have hstep_coarse :
      ∀ {τ : ℕ}, τ < M_half 0 →
        r_coarse ≤ C_c (τ + 1) / C_c τ ∧
        C_c (τ + 1) / C_c τ ≤ 1 ∧
        ∀ {s : ℕ}, τ + s ≤ M_half 0 →
          r_coarse ^ s ≤ C_c (τ + s) / C_c τ := by
    intro τ hτ_lt
    have ht_lt : 2 ^ k * τ < Mfine_half 0 :=
      Nat.mul_lt_mul_of_pos_left hτ_lt (by omega)
    have hmult : ∀ {s : ℕ}, τ + s ≤ M_half 0 → r_coarse ^ s ≤ C_c (τ + s) / C_c τ := by
      intro s hs
      have hts_fine : 2 ^ k * τ + 2 ^ k * s ≤ Mfine_half 0 := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left (2 ^ k) hs
      have hfine_s := (hsurv_raw.2.2.2.2 ht_lt).2.2 (s := 2 ^ k * s) hts_fine
      have hpow_s : r_fine ^ (2 ^ k * s) = r_coarse ^ s := by
        dsimp only [r_coarse]
        rw [pow_mul]
      have hadd_eq : 2 ^ k * τ + 2 ^ k * s = 2 ^ k * (τ + s) := (Nat.mul_add _ _ _).symm
      rw [hCc_eq_CF (τ + s), hCc_eq_CF τ, ← hadd_eq]
      dsimp only [r_fine, C_F] at hfine_s ⊢
      rwa [hpow_s] at hfine_s
    have h1 : r_coarse ≤ C_c (τ + 1) / C_c τ := by
      simpa only [pow_one] using hmult (s := 1) (by omega)
    have hle1 : C_c (τ + 1) / C_c τ ≤ 1 := by
      rw [div_le_one (hall_pos τ)]
      exact hanti_c (Nat.le_succ τ) (by omega)
    exact ⟨h1, hle1, hmult⟩
  -- Part 2: `iteratedExpectedUVVarianceSum k w0 F_P = 0` & closed-loop macroscopic-lag bridge
  let w0 := boltzmannWeight (N := N) (L := Lk) β
  have hw0_gauge :
      ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk), w0 (gaugeTransform Γ U) = w0 U := by
    intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
  have hFP_zs : IsZeroSliceSpatialObservable F_P :=
    (hm45.1 k).1 (isZeroSliceSpatialObservable_zeroSliceSpatialPlaquette y)
  have hFP_cont : Continuous F_P :=
    (continuous_zeroSliceSpatialPlaquette y).comp hcas.1.2.1
  have hFP_gauge : ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk),
      F_P (gaugeTransform Γ U) = F_P U := by
    intro Γ U
    rw [hrect_fn]
    exact planarRectWilsonLoopRe_gaugeTransform Γ (embedRGScaleSite k y) 1 2 (2 ^ k) (2 ^ k) U
  rcases hcas.2.1 (continuous_boltzmannWeight β) (boltzmannWeight_pos β) hw0_gauge with
    ⟨_, _, _, _, hk_pull, _⟩
  have hEk_eq : iteratedCondExpectation k w0 F_P = P_y :=
    funext (hk_pull (continuous_zeroSliceSpatialPlaquette y)).2
  have hcorr_cas := hcas.2.2 β hFP_cont hFP_gauge
  have huv_zero : iteratedExpectedUVVarianceSum k w0 F_P = 0 := by
    have hv := hcorr_cas.2.1
    have hFUV0 :
        (fun U : GaugeConfig N Lk =>
          F_P U - iteratedCondExpectation k w0 F_P (pureRGDecimate k U)) =
        fun _ => (0 : ℝ) := by
      funext U
      rw [hEk_eq]
      dsimp only [F_P, Function.comp_apply]
      ring
    rw [hFUV0] at hv
    have hvar0 : wilsonVariance N Lk β (fun _ => (0 : ℝ)) = 0 := by
      unfold wilsonVariance wilsonExpectation
      simp
    linarith
  have hCF0_ub : C_F 0 ≤ C_var_ub / β ^ 2 := by
    have hCF0_eq : C_F 0 = weightedVariance wk P_y := by
      dsimp only [C_F, F_P, wk, P_y, Lk]
      rw [hpull.2.1]
      unfold sliceConnectedCorrelator wilsonVariance
      simp only [Nat.cast_zero, timeShiftConfig_zero, sq]
    rw [hCF0_eq]
    exact hperim.2.2.2
  have hperim_var_lb : c_var / β ^ 2 ≤ weightedVariance wk P_y := by
    have hcv_eq :
        c_var / β ^ 2 =
          ((2 ^ k + (2 ^ k - 1) : ℕ) : ℝ) *
            (((N : ℝ) ^ 2 - 1) / (2304 * (N : ℝ) ^ 2 * β ^ 2)) := by
      dsimp only [c_var, coarsePlaqVarianceConst]
      field_simp [hNr_ne, hβ_ne]
    rw [hcv_eq]
    exact hperim.2.2.1
  have hbridge :=
    (multiscaleSlabCollarVariance_decomposition_and_macroscopicLag_stepRatio_bridge (N := N)).2.1
      k (heven_M 0) (hMh2 0) hβ_pos hFP_zs hFP_gauge hFP_cont
      (C_var_ub := C_var_ub) (C_uv_ub := 0) hCF0_ub
      (by rw [huv_zero]; simp)
  refine ⟨⟨⟨hc_var_pos, hK_pos, hr_fine_pos, hr_fine_le1, hr_coarse_pos, hr_coarse_le1⟩,
      ⟨hperim_var_lb, hperim.2.2.2⟩,
      hall_pos,
      fun {_τ} hτ => ⟨(hhalf_bounds hτ).1, (hhalf_bounds hτ).2.2⟩,
      fun {_τ} hτ => ⟨(hfull_bounds hτ).1, (hfull_bounds hτ).2.2⟩,
      hstep_coarse⟩,
    ⟨huv_zero, fun {_τ} hτ1 hτ_lt => ?_⟩⟩
  set c_IR : ℝ := c_var * r_coarse ^ _τ
  have hc_IR_pos : 0 < c_IR := mul_pos hc_var_pos (pow_pos hr_coarse_pos _τ)
  have hCc_lb : (c_var / β ^ 2) * r_coarse ^ _τ ≤ C_c _τ :=
    (hhalf_bounds (le_of_lt hτ_lt)).1
  have hβ2_Cc : c_IR ≤ β ^ 2 * C_c _τ := by
    have hm := mul_le_mul_of_nonneg_left hCc_lb (sq_nonneg β)
    have hrew : β ^ 2 * ((c_var / β ^ 2) * r_coarse ^ _τ) = c_IR := by
      dsimp only [c_IR]
      field_simp [hβ_ne]
    rwa [hrew] at hm
  have hC_IR_eq :
      weightedConnectedCorrelator wk (iteratedCondExpectation k w0 F_P) _τ = C_c _τ := by
    rw [hEk_eq]
  have hfl : 0 + c_IR ≤
      β ^ 2 * weightedConnectedCorrelator wk (iteratedCondExpectation k w0 F_P) _τ := by
    rw [zero_add, hC_IR_eq]
    exact hβ2_Cc
  have hbr_τ := hbridge.2 hτ1 hτ_lt hc_IR_pos hfl
  have ht_fine_lt : 2 ^ k * _τ < Mfine_half 0 :=
    Nat.mul_lt_mul_of_pos_left hτ_lt (by omega)
  have hdirect_τ := hsurv_raw.2.2.2.2 ht_fine_lt
  refine ⟨hc_IR_pos, hβ2_Cc, hdirect_τ.1, hbr_τ.2.2.2.1, hdirect_τ.2.1, fun {_s} hs => ?_⟩
  have hs_fine : 2 ^ k * _τ + _s ≤ Mfine_half 0 := hs
  exact ⟨hdirect_τ.2.2 hs_fine, hbr_τ.2.2.2.2.2 hs⟩

/-! ## Section 3: Exact `L²(w_k)` Fine-to-Coarse `iteratedCondExpectation k` Covariance Projection,
Cauchy–Schwarz Coarse Variance Projection Floor, and Quantitative `O_{N, k}(β⁻²)`-Accurate
Coarse Temporal Correlator Envelopes -/

private theorem sq_le_mul_of_quad_nonneg_m46 {a b c : ℝ}
    (ha : 0 ≤ a) (hq : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * c + b) :
    c ^ 2 ≤ a * b := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · by_contra hne
    have hc_ne : c ≠ 0 := by
      intro hc0
      subst hc0
      norm_num at hne
    have h1 := hq ((b + 1) / (2 * c))
    have h2 : 2 * ((b + 1) / (2 * c)) * c = b + 1 := by field_simp [hc_ne]
    linarith
  · have h1 := hq (c / a)
    have ha_ne : a ≠ 0 := ne_of_gt ha_pos
    have h2 : (c / a) ^ 2 * a - 2 * (c / a) * c + b = b - c ^ 2 / a := by
      field_simp [ha_ne]
      ring
    rw [h2] at h1
    have h3 : c ^ 2 / a ≤ b := by linarith
    rwa [div_le_iff₀ ha_pos, mul_comm b a] at h3

private theorem weightedExpectation_nonneg_of_pos_int_m46
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ}
    (hw_pos : ∀ V : GaugeConfig N M, 0 < w V)
    (hZ_pos : 0 < ∫ V : GaugeConfig N M, w V ∂(configHaar N M))
    {f : GaugeConfig N M → ℝ} (hf_nn : ∀ V : GaugeConfig N M, 0 ≤ f V) :
    0 ≤ weightedExpectation w f := by
  unfold weightedExpectation
  exact div_nonneg
    (integral_nonneg fun V => mul_nonneg (hf_nn V) (le_of_lt (hw_pos V)))
    (le_of_lt hZ_pos)

private theorem weightedExpectation_add_m46
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    {w : GaugeConfig N M → ℝ} (hw_cont : Continuous w)
    {f g : GaugeConfig N M → ℝ} (hf : Continuous f) (hg : Continuous g) :
    weightedExpectation w (fun V => f V + g V) =
      weightedExpectation w f + weightedExpectation w g := by
  unfold weightedExpectation
  rw [← add_div]
  congr 1
  have hpt : (fun V : GaugeConfig N M => (f V + g V) * w V) =
      fun V => f V * w V + g V * w V := by
    funext V; ring
  rw [hpt]
  exact integral_add
    ((hf.mul hw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hg.mul hw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private theorem weightedExpectation_const_mul_m46
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)]
    (w : GaugeConfig N M → ℝ) (c : ℝ) (f : GaugeConfig N M → ℝ) :
    weightedExpectation w (fun V => c * f V) = c * weightedExpectation w f := by
  unfold weightedExpectation
  have hpt : (fun V : GaugeConfig N M => (c * f V) * w V) =
      fun V => c * (f V * w V) := by
    funext V; ring
  rw [hpt, integral_const_mul, mul_div_assoc]

/-- **Flagship Theorem 3 (Exact `L²(w_k)` Fine-to-Coarse `iteratedCondExpectation k` Covariance
Projection, Cauchy–Schwarz Coarse Variance Projection Floor, and Quantitative `O_{N, k}(β⁻²)`
Coarse Temporal Correlator Envelopes)**:
1. **All-Scale (`∀ k : ℕ`) `L²(w_k)` Covariance Projection, Cauchy–Schwarz Coarse Variance
   Projection Floor, and General Two-Sided Coarse Temporal Correlator Envelope**:
   For every scale depth `k : ℕ`, coarse 4D torus `M`, coupling `β : ℝ`, continuous gauge-invariant
   fine observable `F : GaugeConfig N (rgScaleLattice k M) → ℝ`, and continuous coarse test
   observable `G : GaugeConfig N M → ℝ`, letting `Lk := rgScaleLattice k M`,
   `w0 := boltzmannWeight β`, `wk := iteratedPushWeight k w0`, and
   `Ek := iteratedCondExpectation k w0 F`:
   - `weightedExpectation wk (fun V => (Ek V - weightedExpectation wk Ek) * (G V - weightedExpectation wk G)) = wilsonCovariance N Lk β F (G ∘ pureRGDecimate k)`,
   - `0 ≤ weightedVariance wk Ek ∧ 0 ≤ weightedVariance wk G`,
   - `(wilsonCovariance N Lk β F (G ∘ pureRGDecimate k)) ^ 2 ≤ weightedVariance wk Ek * weightedVariance wk G`
     (so whenever `0 < weightedVariance wk G`,
     `(wilsonCovariance N Lk β F (G ∘ pureRGDecimate k)) ^ 2 / weightedVariance wk G ≤ weightedVariance wk Ek`), and
   - for every coarse integer lag `τ : ℕ`,
     `sliceConnectedCorrelator N Lk β F (2^k * τ) - iteratedExpectedUVVarianceSum k w0 F ≤ weightedConnectedCorrelator wk Ek τ`
     and
     `weightedConnectedCorrelator wk Ek τ ≤ sliceConnectedCorrelator N Lk β F (2^k * τ) + iteratedExpectedUVVarianceSum k w0 F`.
2. **Constructive `O_{N, k}(β⁻²)`-Accurate Coarse Temporal Correlator Lower & Upper Envelopes Across
   Arbitrary Fine Plaquettes and All Four Canonical `0⁺⁺` Glueball Channels**:
   For every `2 ≤ N`, coarse torus `M` (`∀ α, 2 ≤ M α`), scale depth `1 ≤ k`, and coupling
   `β ≥ constructiveMultiscaleThreshold N k` satisfying
   `∀ i : Fin 3, Real.log β ≤ (rgScaleLattice k M i.succ : ℝ)`, setting
   `U2_k := (72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2` and
   `V3_k := ((8 : ℝ) ^ k) * ((M 1 * M 2 * M 3 : ℕ) : ℝ)`:
   - for every fine plaquette `p : Plaquette4D Lk` (`F_p U := Re Tr(U_p) / N`) and every fine anchor
     site `x : Site4D Lk` across `zeroSliceSpatialPlaquette x`, `zeroSliceCubicScalarPlaquette x`,
     and `zeroSliceOctahedralScalarPlaquette x`, and every coarse lag `τ : ℕ`:
     `sliceConnectedCorrelator N Lk β F (2^k * τ) - U2_k ≤ weightedConnectedCorrelator wk (iteratedCondExpectation k w0 F) τ ≤ sliceConnectedCorrelator N Lk β F (2^k * τ) + U2_k`
     (4D-volume-uniform!), and
   - for the momentum-zero `0⁺⁺` glueball channel `F_zm := sliceZeroMomentumOctahedralClover 0`
     and every coarse lag `τ : ℕ`:
     `sliceConnectedCorrelator N Lk β F_zm (2^k * τ) - V3_k * U2_k ≤ weightedConnectedCorrelator wk (iteratedCondExpectation k w0 F_zm) τ ≤ sliceConnectedCorrelator N Lk β F_zm (2^k * τ) + V3_k * U2_k`. -/
theorem iteratedCondExpectation_covariance_projection_and_coarseCorrelator_floors
    {N : ℕ} {M : Fin 4 → ℕ} [∀ α, NeZero (M α)] :
    (∀ (k : ℕ) (β : ℝ)
      {F : GaugeConfig N (rgScaleLattice k M) → ℝ},
      Continuous F →
      (∀ (Γ : Site4D (rgScaleLattice k M) → SUN N)
        (U : GaugeConfig N (rgScaleLattice k M)), F (gaugeTransform Γ U) = F U) →
      let Lk := rgScaleLattice k M
      let w0 := boltzmannWeight (N := N) (L := Lk) β
      let wk := iteratedPushWeight k w0
      let Ek := iteratedCondExpectation k w0 F
      (∀ {G : GaugeConfig N M → ℝ}, Continuous G →
        weightedExpectation wk
            (fun V => (Ek V - weightedExpectation wk Ek) * (G V - weightedExpectation wk G)) =
          wilsonCovariance N Lk β F (G ∘ pureRGDecimate k) ∧
        0 ≤ weightedVariance wk Ek ∧
        0 ≤ weightedVariance wk G ∧
        (wilsonCovariance N Lk β F (G ∘ pureRGDecimate k)) ^ 2 ≤
          weightedVariance wk Ek * weightedVariance wk G ∧
        (0 < weightedVariance wk G →
          (wilsonCovariance N Lk β F (G ∘ pureRGDecimate k)) ^ 2 / weightedVariance wk G ≤
            weightedVariance wk Ek)) ∧
      (∀ τ : ℕ,
        sliceConnectedCorrelator N Lk β F (2 ^ k * τ) -
            iteratedExpectedUVVarianceSum k w0 F ≤
          weightedConnectedCorrelator wk Ek τ ∧
        weightedConnectedCorrelator wk Ek τ ≤
          sliceConnectedCorrelator N Lk β F (2 ^ k * τ) +
            iteratedExpectedUVVarianceSum k w0 F)) ∧
    (2 ≤ N → (∀ α : Fin 4, 2 ≤ M α) →
      ∀ {k : ℕ}, 1 ≤ k →
      ∀ {β : ℝ}, constructiveMultiscaleThreshold N k ≤ β →
      (∀ i : Fin 3, Real.log β ≤ ((rgScaleLattice k M i.succ : ℕ) : ℝ)) →
        let Lk := rgScaleLattice k M
        let w0 := boltzmannWeight (N := N) (L := Lk) β
        let wk := iteratedPushWeight k w0
        let U2_k : ℝ := (72 * (1 + (256 : ℝ) ^ k) * Real.exp (stage1CancelRate N / 6)) / β ^ 2
        let V3_k : ℝ := ((8 : ℝ) ^ k) * ((M 1 * M 2 * M 3 : ℕ) : ℝ)
        (∀ (p : Plaquette4D Lk) (τ : ℕ),
          let F : GaugeConfig N Lk → ℝ := fun U => (plaquetteHolonomy U p).1.trace.re / (N : ℝ)
          sliceConnectedCorrelator N Lk β F (2 ^ k * τ) - U2_k ≤
            weightedConnectedCorrelator wk (iteratedCondExpectation k w0 F) τ ∧
          weightedConnectedCorrelator wk (iteratedCondExpectation k w0 F) τ ≤
            sliceConnectedCorrelator N Lk β F (2 ^ k * τ) + U2_k) ∧
        (∀ (x : Site4D Lk) (τ : ℕ),
          (sliceConnectedCorrelator N Lk β (zeroSliceSpatialPlaquette x) (2 ^ k * τ) - U2_k ≤
              weightedConnectedCorrelator wk
                (iteratedCondExpectation k w0 (zeroSliceSpatialPlaquette x)) τ ∧
            weightedConnectedCorrelator wk
                (iteratedCondExpectation k w0 (zeroSliceSpatialPlaquette x)) τ ≤
              sliceConnectedCorrelator N Lk β (zeroSliceSpatialPlaquette x) (2 ^ k * τ) + U2_k) ∧
          (sliceConnectedCorrelator N Lk β (zeroSliceCubicScalarPlaquette x) (2 ^ k * τ) - U2_k ≤
              weightedConnectedCorrelator wk
                (iteratedCondExpectation k w0 (zeroSliceCubicScalarPlaquette x)) τ ∧
            weightedConnectedCorrelator wk
                (iteratedCondExpectation k w0 (zeroSliceCubicScalarPlaquette x)) τ ≤
              sliceConnectedCorrelator N Lk β (zeroSliceCubicScalarPlaquette x) (2 ^ k * τ) + U2_k) ∧
          (sliceConnectedCorrelator N Lk β
                (zeroSliceOctahedralScalarPlaquette x) (2 ^ k * τ) - U2_k ≤
              weightedConnectedCorrelator wk
                (iteratedCondExpectation k w0 (zeroSliceOctahedralScalarPlaquette x)) τ ∧
            weightedConnectedCorrelator wk
                (iteratedCondExpectation k w0 (zeroSliceOctahedralScalarPlaquette x)) τ ≤
              sliceConnectedCorrelator N Lk β
                (zeroSliceOctahedralScalarPlaquette x) (2 ^ k * τ) + U2_k)) ∧
        (∀ τ : ℕ,
          let F_zm := sliceZeroMomentumOctahedralClover (N := N) (L := Lk) (0 : ZMod (Lk 0))
          sliceConnectedCorrelator N Lk β F_zm (2 ^ k * τ) - V3_k * U2_k ≤
            weightedConnectedCorrelator wk (iteratedCondExpectation k w0 F_zm) τ ∧
          weightedConnectedCorrelator wk (iteratedCondExpectation k w0 F_zm) τ ≤
            sliceConnectedCorrelator N Lk β F_zm (2 ^ k * τ) + V3_k * U2_k)) := by
  refine ⟨?_, ?_⟩
  · intro k β F hF_cont hF_gauge Lk w0 wk Ek
    have hcas := multiscaleEffectiveRG_martingale_variance_and_correlator_cascade
      (N := N) k (M := M)
    have hw0_cont : Continuous w0 := continuous_boltzmannWeight β
    have hw0_pos : ∀ U : GaugeConfig N Lk, 0 < w0 U := boltzmannWeight_pos β
    have hw0_gauge :
        ∀ (Γ : Site4D Lk → SUN N) (U : GaugeConfig N Lk), w0 (gaugeTransform Γ U) = w0 U := by
      intro Γ U; dsimp only [w0]; unfold boltzmannWeight; rw [wilsonAction_gaugeTransform]
    rcases hcas.2.1 hw0_cont hw0_pos hw0_gauge with
      ⟨hwk_cont, hwk_pos, hwk_int, _, hk_pull, hk_F⟩
    rcases hk_F hF_cont hF_gauge with
      ⟨hEk_cont, _, _, hmean_F, horth, _, _⟩
    have hZ_pos : 0 < ∫ V : GaugeConfig N M, wk V ∂(configHaar N M) := by
      rw [hwk_int]
      exact partitionFunction_pos N Lk β
    have hw0_eq_wilson : ∀ g : GaugeConfig N Lk → ℝ,
        weightedExpectation w0 g = wilsonExpectation N Lk β g := fun _ => rfl
    refine ⟨fun {G} hG_cont => ?_, fun τ => ?_⟩
    · let A : GaugeConfig N M → ℝ := fun V => Ek V - weightedExpectation wk Ek
      let B : GaugeConfig N M → ℝ := fun V => G V - weightedExpectation wk G
      have hA_cont : Continuous A := continuous_sub_fn_m46 hEk_cont continuous_const
      have hB_cont : Continuous B := continuous_sub_fn_m46 hG_cont continuous_const
      have hcov_eq :
          weightedExpectation wk (fun V => A V * B V) =
            wilsonCovariance N Lk β F (G ∘ pureRGDecimate k) := by
        have hμF : wilsonExpectation N Lk β F = weightedExpectation wk Ek := by
          rw [← hw0_eq_wilson F]
          exact hmean_F
        have hμG : wilsonExpectation N Lk β (G ∘ pureRGDecimate k) =
            weightedExpectation wk G := by
          rw [← hw0_eq_wilson (G ∘ pureRGDecimate k)]
          exact (hk_pull hG_cont).1
        have horth_B :
            wilsonExpectation N Lk β
              (fun U => (F U - Ek (pureRGDecimate k U)) * B (pureRGDecimate k U)) = 0 := by
          rw [← hw0_eq_wilson]
          exact horth hB_cont
        have hpull_AB :
            wilsonExpectation N Lk β
              (fun U => A (pureRGDecimate k U) * B (pureRGDecimate k U)) =
              weightedExpectation wk (fun V => A V * B V) := by
          rw [← hw0_eq_wilson]
          exact (hk_pull (continuous_mul_fn_m46 hA_cont hB_cont)).1
        unfold wilsonCovariance
        rw [hμF, hμG]
        have hsplit :
            (fun U : GaugeConfig N Lk =>
              (F U - weightedExpectation wk Ek) *
                ((G ∘ pureRGDecimate k) U - weightedExpectation wk G)) =
            fun U =>
              (F U - Ek (pureRGDecimate k U)) * B (pureRGDecimate k U) +
                A (pureRGDecimate k U) * B (pureRGDecimate k U) := by
          funext U
          dsimp only [A, B, Function.comp_apply]
          ring
        have hc1 : Continuous (fun U : GaugeConfig N Lk =>
            (F U - Ek (pureRGDecimate k U)) * B (pureRGDecimate k U)) :=
          continuous_mul_fn_m46
            (continuous_sub_fn_m46 hF_cont (hEk_cont.comp hcas.1.2.1))
            (hB_cont.comp hcas.1.2.1)
        have hc2 : Continuous (fun U : GaugeConfig N Lk =>
            A (pureRGDecimate k U) * B (pureRGDecimate k U)) :=
          continuous_mul_fn_m46 (hA_cont.comp hcas.1.2.1) (hB_cont.comp hcas.1.2.1)
        rw [hsplit, wilsonExpectation_add β hc1 hc2, horth_B, hpull_AB, zero_add]
      have hvarE_nn : 0 ≤ weightedVariance wk Ek :=
        weightedExpectation_nonneg_of_pos_int_m46 hwk_pos hZ_pos fun V => sq_nonneg (A V)
      have hvarG_nn : 0 ≤ weightedVariance wk G :=
        weightedExpectation_nonneg_of_pos_int_m46 hwk_pos hZ_pos fun V => sq_nonneg (B V)
      have hquad : ∀ t : ℝ,
          0 ≤ t ^ 2 * weightedVariance wk Ek -
            2 * t * weightedExpectation wk (fun V => A V * B V) +
            weightedVariance wk G := by
        intro t
        have hnn : 0 ≤ weightedExpectation wk (fun V => (t * A V - B V) ^ 2) :=
          weightedExpectation_nonneg_of_pos_int_m46 hwk_pos hZ_pos fun V => sq_nonneg _
        have hpt : (fun V : GaugeConfig N M => (t * A V - B V) ^ 2) =
            fun V =>
              (t ^ 2 * (A V) ^ 2 + (-(2 * t)) * (A V * B V)) + (B V) ^ 2 := by
          funext V; ring
        have hcA2 : Continuous (fun V : GaugeConfig N M => (A V) ^ 2) :=
          (continuous_pow 2).comp hA_cont
        have hcAB : Continuous (fun V : GaugeConfig N M => A V * B V) :=
          continuous_mul_fn_m46 hA_cont hB_cont
        have hcB2 : Continuous (fun V : GaugeConfig N M => (B V) ^ 2) :=
          (continuous_pow 2).comp hB_cont
        rw [hpt,
          weightedExpectation_add_m46 hwk_cont
            (continuous_add_fn_m46
              (continuous_const_mul_fn_m46 (t ^ 2) hcA2)
              (continuous_const_mul_fn_m46 (-(2 * t)) hcAB))
            hcB2,
          weightedExpectation_add_m46 hwk_cont
            (continuous_const_mul_fn_m46 (t ^ 2) hcA2)
            (continuous_const_mul_fn_m46 (-(2 * t)) hcAB),
          weightedExpectation_const_mul_m46 wk (t ^ 2) (fun V => (A V) ^ 2),
          weightedExpectation_const_mul_m46 wk (-(2 * t)) (fun V => A V * B V)] at hnn
        have hvE : weightedExpectation wk (fun V => (A V) ^ 2) = weightedVariance wk Ek := rfl
        have hvG : weightedExpectation wk (fun V => (B V) ^ 2) = weightedVariance wk G := rfl
        rw [hvE, hvG] at hnn
        linarith
      have hcs := sq_le_mul_of_quad_nonneg_m46 hvarE_nn hquad
      rw [hcov_eq] at hcs
      refine ⟨hcov_eq, hvarE_nn, hvarG_nn, hcs, fun hpos => ?_⟩
      rwa [div_le_iff₀ hpos]
    · have habs := ((hcas.2.2 β hF_cont hF_gauge).2.2 τ).2
      rcases abs_le.mp habs with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  · intro hN hM2 k hk β hβ hlogLs Lk w0 wk U2_k V3_k
    have hq := (quadraticPlaquetteCurvature_and_sharp_inv_beta_sq_multiscale_condRGVariance
      (N := N) (M := M)).2.2 hN hM2 k hk (le_trans (le_max_left _ _) hβ) hlogLs
    dsimp only [Lk, w0, wk, U2_k, V3_k]
    refine ⟨fun p τ => ?_, fun x τ => ⟨?_, ?_, ?_⟩, fun τ => ?_⟩
    · rcases abs_le.mp ((hq.1 p).2 τ) with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rcases abs_le.mp ((hq.2.1 x).1.2.2 τ) with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rcases abs_le.mp ((hq.2.1 x).2.1.2.2 τ) with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rcases abs_le.mp ((hq.2.1 x).2.2.2.2 τ) with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rcases abs_le.mp (hq.2.2.2.2 τ) with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩

end TruthMines.YangMills4DMassGap
