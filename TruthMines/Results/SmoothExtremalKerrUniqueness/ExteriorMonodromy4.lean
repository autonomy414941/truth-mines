
module

public import TruthMines.Results.SmoothExtremalKerrUniqueness.ChartKillingExtension4
public import TruthMines.Results.SmoothExtremalKerrUniqueness.OuterPeriodicFlow4

/-!
# Radial-Fiber Homotopy Monodromy & Global Smooth (`C^∞`) Exterior Axisymmetry

Completes Stage I of smooth (`C^∞`, without real analyticity) 4D extremal Kerr black hole
uniqueness: for every `S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4`, constructs a
complete global smooth effective `2π`-periodic rotational Killing flow `(Z, Φ)` across the entire
exterior domain `E = ℝ × S.toExterior.Q`, proving
`exists_global_smooth_exterior_axisymmetry4 : Nonempty (GlobalSmoothExteriorAxisymmetry4 S)`.

1. **Arbitrary-Subball Closure & Uniform Compact-Set Admissible Radius
   (`AdmissibleBall3`, `admissibleBall3_of_subset`, `exists_uniform_admissible_radius_on_compact4`)**:
   Shows that the local `[T, Z] = 0` arbitrary-subball Killing extension package of
   `exterior_local_killing_ball_extension4` passes to arbitrary non-concentric subballs, yielding
   a uniform admissible extension radius `δ > 0` across any compact continuous family in `S₀.Q`.
2. **1D Refinement & 2D `M × M` Diamond-Grid Homotopy Monodromy
   (`exists_uniform_curve_continuation4`, `uniform_curve_continuation_eq_of_homotopy4`)**:
   Proves existence and homotopy invariance of uniform ball-chain `[T, Z] = 0` Killing
   continuation from `G.W_ext` to any target ball in `S₀.Q`.
3. **Global Radial-Fiber Continuation on `S₀.Q ≃ exteriorBall3 1` & Stage I Completion
   (`exists_global_exterior_killing_field4`, `exists_global_smooth_exterior_axisymmetry4`)**:
   Continues `G.Z` from the inner collar shell `{‖u‖ = R_mid} ⊆ Ψ₃⁻¹(G.W_col' ∩ S₀.Q)` along the
   globally smooth radial fibers `s ↦ Ψ₃(((1 - s) R_mid + s ‖u‖) u / ‖u‖)` across all of
   `S₀.exteriorDomain`, verifies agreement with `G.Z` on `stationaryCylinder4 G.W_ext` and with
   `S₀.Z_col` on `stationaryCylinder4 P.C_plus`, integrates to a global `2π`-periodic isometry
   flow via `exists_outer_periodic_killing_flow4`, and packages `GlobalSmoothExteriorAxisymmetry4 S`
   via `globalSmoothExteriorAxisymmetry_of_global_periodic_flow`.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ContDiff Topology

namespace TruthMines.Results.SmoothExtremalKerrUniqueness.Internal

open TruthMines.DegenerateErgoregionKillingExtension
open RotatingDegenerateVacuumExterior4

set_option backward.isDefEq.respectTransparency false

/-! ### 1. Admissible Killing-extension balls, subball closure & compact uniform radii -/

/-- An open Euclidean ball `euclidBall3 c r ⊆ S₀.Q` (`0 < r`) is an admissible `[T, Z] = 0`
Killing-extension ball if every smooth `T`-commuting Killing field on any nonempty subball cylinder
`stationaryCylinder4 (euclidBall3 q₁ r₁)` (`euclidBall3 q₁ r₁ ⊆ euclidBall3 c r`) extends to a
smooth `T`-commuting Killing field on `stationaryCylinder4 (euclidBall3 c r)`. -/
def AdmissibleBall3
    (S₀ : RotatingDegenerateVacuumExterior4)
    (_G : GlobalErgoregionKillingExtension4 S₀)
    (c : Vec3) (r : ℝ) : Prop :=
  c ∈ S₀.Q ∧ 0 < r ∧ euclidBall3 c r ⊆ S₀.Q ∧
    ∀ (q₁ : Vec3) (r₁ : ℝ), 0 < r₁ →
      euclidBall3 q₁ r₁ ⊆ euclidBall3 c r →
      ∀ Z_in : VecField4,
        IsKillingField4 Z_in S₀.g (stationaryCylinder4 (euclidBall3 q₁ r₁)) →
        (∀ x ∈ stationaryCylinder4 (euclidBall3 q₁ r₁),
          lieBracket4 stationaryVec4 Z_in x = 0) →
        ∃ Z_out : VecField4,
          IsKillingField4 Z_out S₀.g (stationaryCylinder4 (euclidBall3 c r)) ∧
          (∀ x ∈ stationaryCylinder4 (euclidBall3 c r),
            lieBracket4 stationaryVec4 Z_out x = 0) ∧
          (∀ x ∈ stationaryCylinder4 (euclidBall3 q₁ r₁),
            Z_out x = Z_in x)

lemma exists_admissibleBall3
    (S₀ : RotatingDegenerateVacuumExterior4)
    (G : GlobalErgoregionKillingExtension4 S₀)
    {q : Vec3} (hq : q ∈ S₀.Q) :
    ∃ r : ℝ, AdmissibleBall3 S₀ G q r := by
  obtain ⟨r, hr_pos, hsub, hext⟩ := exterior_local_killing_ball_extension4 S₀ G q hq
  exact ⟨r, hq, hr_pos, hsub, hext⟩

/-- Arbitrary-subball closure of `AdmissibleBall3`: any positive-radius ball
`euclidBall3 p δ ⊆ euclidBall3 c R` inside an admissible ball is itself admissible. -/
lemma admissibleBall3_of_subset
    {S₀ : RotatingDegenerateVacuumExterior4}
    {G : GlobalErgoregionKillingExtension4 S₀}
    {c p : Vec3} {R δ : ℝ}
    (hadm : AdmissibleBall3 S₀ G c R)
    (hδ : 0 < δ)
    (hsub : euclidBall3 p δ ⊆ euclidBall3 c R) :
    AdmissibleBall3 S₀ G p δ := by
  have hp_Q : p ∈ S₀.Q := hadm.2.2.1 (hsub (mem_euclidBall3_self p hδ))
  refine ⟨hp_Q, hδ, hsub.trans hadm.2.2.1, ?_⟩
  intro q₁ r₁ hr₁ hsub₁ Z_in hZ_k hZ_c
  obtain ⟨Z_out, hZ_out_k, hZ_out_c, hZ_out_ag⟩ :=
    hadm.2.2.2 q₁ r₁ hr₁ (hsub₁.trans hsub) Z_in hZ_k hZ_c
  have hcyl : stationaryCylinder4 (euclidBall3 p δ) ⊆ stationaryCylinder4 (euclidBall3 c R) :=
    stationaryCylinder4_mono hsub
  exact ⟨Z_out,
    ⟨fun μ => (hZ_out_k.smooth μ).mono hcyl,
     fun x hx u v => hZ_out_k.killing x (hcyl hx) u v⟩,
    fun x hx => hZ_out_c x (hcyl hx),
    hZ_out_ag⟩

/-- Euclidean ball inclusion: if `p ∈ euclidBall3 c (R / 2)` (`0 < R`) and `0 < δ ≤ R / 2`,
then `euclidBall3 p δ ⊆ euclidBall3 c R`. -/
lemma euclidBall3_subset_of_mem_half
    {c p : Vec3} {R δ : ℝ}
    (hR : 0 < R) (hδ_pos : 0 < δ) (hδ_le : δ ≤ R / 2)
    (hp : p ∈ euclidBall3 c (R / 2)) :
    euclidBall3 p δ ⊆ euclidBall3 c R := by
  have hR2 : 0 < R / 2 := half_pos hR
  intro q hq
  rw [← euclidNorm3_sub_lt_iff_mem_euclidBall3 hR]
  rw [← euclidNorm3_sub_lt_iff_mem_euclidBall3 hδ_pos] at hq
  rw [← euclidNorm3_sub_lt_iff_mem_euclidBall3 hR2] at hp
  have hsplit : q - c = (q - p) + (p - c) := by abel
  rw [hsplit]
  calc euclidNorm3 ((q - p) + (p - c))
      ≤ euclidNorm3 (q - p) + euclidNorm3 (p - c) := euclidNorm3_add_le _ _
    _ < δ + R / 2 := add_lt_add hq hp
    _ ≤ R := by linarith

/-- Bound `euclidNormSq3 (v - w) ≤ 3 * dist v w ^ 2` for converting sup-norm distance on `Vec3`
to `euclidNormSq3`. -/
lemma euclidNormSq3_sub_le_three_mul_dist_sq (v w : Vec3) :
    euclidNormSq3 (v - w) ≤ 3 * dist v w ^ 2 := by
  have hcoord : ∀ i : Fin 3, (v i - w i) ^ 2 ≤ dist v w ^ 2 := fun i => by
    have hle : |v i - w i| ≤ dist v w := by
      simpa [Real.dist_eq] using dist_le_pi_dist v w i
    have hnn : 0 ≤ |v i - w i| := abs_nonneg _
    calc (v i - w i) ^ 2 = |v i - w i| ^ 2 := (sq_abs _).symm
      _ ≤ dist v w ^ 2 := by nlinarith [hle, hnn, dist_nonneg (x := v) (y := w)]
  unfold euclidNormSq3
  simp only [Pi.sub_apply, Fin.sum_univ_three]
  linarith [hcoord 0, hcoord 1, hcoord 2]

/-- Single-step overlapping-ball `[T, Z] = 0` Killing continuation: if `AdmissibleBall3 S₀ G c₂ r₂`
meets `euclidBall3 c₁ r₁` (`0 < r₁`, `euclidBall3 c₁ r₁ ⊆ S₀.Q`), any smooth `T`-commuting Killing
vector field `Z₁` on `stationaryCylinder4 (euclidBall3 c₁ r₁)` continues to a smooth `T`-commuting
Killing vector field `Z₂` on `stationaryCylinder4 (euclidBall3 c₂ r₂)` agreeing with `Z₁` across
the entire intersection cylinder `stationaryCylinder4 (euclidBall3 c₁ r₁ ∩ euclidBall3 c₂ r₂)`. -/
lemma admissible_ball_step_extension4
    {S₀ : RotatingDegenerateVacuumExterior4}
    {G : GlobalErgoregionKillingExtension4 S₀}
    {c₁ c₂ : Vec3} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hc₁_Q : euclidBall3 c₁ r₁ ⊆ S₀.Q)
    (hadm₂ : AdmissibleBall3 S₀ G c₂ r₂)
    (hne : (euclidBall3 c₁ r₁ ∩ euclidBall3 c₂ r₂).Nonempty)
    {Z₁ : VecField4}
    (hZ₁_kill : IsKillingField4 Z₁ S₀.g (stationaryCylinder4 (euclidBall3 c₁ r₁)))
    (hZ₁_comm : ∀ x ∈ stationaryCylinder4 (euclidBall3 c₁ r₁),
      lieBracket4 stationaryVec4 Z₁ x = 0) :
    ∃ Z₂ : VecField4,
      IsKillingField4 Z₂ S₀.g (stationaryCylinder4 (euclidBall3 c₂ r₂)) ∧
      (∀ x ∈ stationaryCylinder4 (euclidBall3 c₂ r₂),
        lieBracket4 stationaryVec4 Z₂ x = 0) ∧
      (∀ x ∈ stationaryCylinder4 (euclidBall3 c₁ r₁ ∩ euclidBall3 c₂ r₂),
        Z₂ x = Z₁ x) := by
  obtain ⟨w, hw⟩ := hne
  have hinter_open : IsOpen (euclidBall3 c₁ r₁ ∩ euclidBall3 c₂ r₂) :=
    (isOpen_euclidBall3 c₁ r₁).inter (isOpen_euclidBall3 c₂ r₂)
  obtain ⟨ρ, hρ_pos, hBρ_sub⟩ := exists_euclidBall3_subset_of_isOpen hinter_open hw
  have hBρ_sub₁ : euclidBall3 w ρ ⊆ euclidBall3 c₁ r₁ := fun q hq => (hBρ_sub hq).1
  have hBρ_sub₂ : euclidBall3 w ρ ⊆ euclidBall3 c₂ r₂ := fun q hq => (hBρ_sub hq).2
  have hcyl₁ : stationaryCylinder4 (euclidBall3 w ρ) ⊆
      stationaryCylinder4 (euclidBall3 c₁ r₁) := stationaryCylinder4_mono hBρ_sub₁
  obtain ⟨Z₂, hZ₂_kill, hZ₂_comm, hZ₂_ag_ρ⟩ :=
    hadm₂.2.2.2 w ρ hρ_pos hBρ_sub₂ Z₁
      ⟨fun μ => (hZ₁_kill.smooth μ).mono hcyl₁,
       fun x hx u v => hZ₁_kill.killing x (hcyl₁ hx) u v⟩
      (fun x hx => hZ₁_comm x (hcyl₁ hx))
  have hinter_conn : IsConnected (euclidBall3 c₁ r₁ ∩ euclidBall3 c₂ r₂) :=
    ⟨⟨w, hw⟩, ((convex_euclidBall3 c₁ hr₁).inter (convex_euclidBall3 c₂ hadm₂.2.1)).isPreconnected⟩
  have hinter_Ω : euclidBall3 c₁ r₁ ∩ euclidBall3 c₂ r₂ ⊆ S₀.Ω₃ :=
    Set.inter_subset_left.trans (hc₁_Q.trans S₀.Q_sub_Ω₃)
  have hcyl_i₁ : stationaryCylinder4 (euclidBall3 c₁ r₁ ∩ euclidBall3 c₂ r₂) ⊆
      stationaryCylinder4 (euclidBall3 c₁ r₁) := stationaryCylinder4_mono Set.inter_subset_left
  have hcyl_i₂ : stationaryCylinder4 (euclidBall3 c₁ r₁ ∩ euclidBall3 c₂ r₂) ⊆
      stationaryCylinder4 (euclidBall3 c₂ r₂) := stationaryCylinder4_mono Set.inter_subset_right
  have hag_inter : ∀ x ∈ stationaryCylinder4 (euclidBall3 c₁ r₁ ∩ euclidBall3 c₂ r₂),
      Z₂ x = Z₁ x :=
    killing_eq_on_connected_cyl_of_agree_on_open4 S₀ hinter_open hinter_conn hinter_Ω
      (isOpen_euclidBall3 w ρ) ⟨w, mem_euclidBall3_self w hρ_pos⟩ hBρ_sub
      ⟨fun μ => (hZ₂_kill.smooth μ).mono hcyl_i₂,
       fun x hx u v => hZ₂_kill.killing x (hcyl_i₂ hx) u v⟩
      ⟨fun μ => (hZ₁_kill.smooth μ).mono hcyl_i₁,
       fun x hx u v => hZ₁_kill.killing x (hcyl_i₁ hx) u v⟩
      hZ₂_ag_ρ
  exact ⟨Z₂, hZ₂_kill, hZ₂_comm, hag_inter⟩

/-- Uniform admissible radius across any nonempty compact continuous image in `S₀.Q`. -/
lemma exists_uniform_admissible_radius_on_compact4
    {α : Type*} [TopologicalSpace α]
    (S₀ : RotatingDegenerateVacuumExterior4)
    (G : GlobalErgoregionKillingExtension4 S₀)
    {K : Set α} (hK : IsCompact K) (hK_ne : K.Nonempty)
    {F : α → Vec3} (hF_cont : ContinuousOn F K)
    (hF_maps : MapsTo F K S₀.Q) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, AdmissibleBall3 S₀ G (F z) δ := by
  classical
  have hadm_ex : ∀ z : α, z ∈ K → ∃ R : ℝ, AdmissibleBall3 S₀ G (F z) R :=
    fun z hz => exists_admissibleBall3 S₀ G (hF_maps hz)
  let R_of : α → ℝ := fun z =>
    if hz : z ∈ K then Classical.choose (hadm_ex z hz) else 1
  have hR_adm : ∀ z ∈ K, AdmissibleBall3 S₀ G (F z) (R_of z) := by
    intro z hz; simp only [R_of, hz, ↓reduceDIte]; exact Classical.choose_spec (hadm_ex z hz)
  -- Relative open subcover on `K` via `isOpen_induced` / subtype compactness
  let U_of : α → Set K := fun z =>
    (fun x : K => F x.1) ⁻¹' euclidBall3 (F z) (R_of z / 2)
  have hF_sub_cont : Continuous (fun x : K => F x.1) :=
    hF_cont.comp_continuous continuous_subtype_val fun x => x.2
  have hU_open : ∀ x : K, IsOpen (U_of x.1) := fun x =>
    (isOpen_euclidBall3 (F x.1) (R_of x.1 / 2)).preimage hF_sub_cont
  have hU_mem : ∀ x : K, x ∈ U_of x.1 := fun x =>
    mem_euclidBall3_self (F x.1) (half_pos (hR_adm x.1 x.2).2.1)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨t, ht_cov⟩ := CompactSpace.elim_nhds_subcover (fun x : K => U_of x.1)
    (fun x => (hU_open x).mem_nhds (hU_mem x))
  obtain ⟨z₀, hz₀⟩ := hK_ne
  have ht_ne : t.Nonempty := by
    have hmem : (⟨z₀, hz₀⟩ : K) ∈ ⋃ x ∈ t, U_of x.1 := by rw [ht_cov]; trivial
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨x, hx_t, _⟩ := hmem
    exact ⟨x, hx_t⟩
  let δ : ℝ := t.inf' ht_ne (fun x : K => R_of x.1 / 2)
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff ht_ne).mpr fun x _ => half_pos (hR_adm x.1 x.2).2.1
  refine ⟨δ, hδ_pos, fun z hz => ?_⟩
  have hmem : (⟨z, hz⟩ : K) ∈ ⋃ x ∈ t, U_of x.1 := by rw [ht_cov]; trivial
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨x, hx_t, hz_Ux⟩ := hmem
  have hδ_le : δ ≤ R_of x.1 / 2 := Finset.inf'_le (fun y : K => R_of y.1 / 2) hx_t
  exact admissibleBall3_of_subset (hR_adm x.1 x.2) hδ_pos
    (euclidBall3_subset_of_mem_half (hR_adm x.1 x.2).2.1 hδ_pos hδ_le hz_Ux)

/-- Uniform open-neighborhood radius across any nonempty compact continuous image in an open set
`W ⊆ Vec3`. -/
lemma exists_uniform_open_ball_radius_on_compact4
    {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) (hK_ne : K.Nonempty)
    {W : Set Vec3} (hW : IsOpen W)
    {F : α → Vec3} (hF_cont : ContinuousOn F K)
    (hF_maps : MapsTo F K W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, euclidBall3 (F z) δ ⊆ W := by
  classical
  have hrad_ex : ∀ z : α, z ∈ K → ∃ R : ℝ, 0 < R ∧ euclidBall3 (F z) R ⊆ W :=
    fun z hz => exists_euclidBall3_subset_of_isOpen hW (hF_maps hz)
  let R_of : α → ℝ := fun z =>
    if hz : z ∈ K then Classical.choose (hrad_ex z hz) else 1
  have hR_spec : ∀ z ∈ K, 0 < R_of z ∧ euclidBall3 (F z) (R_of z) ⊆ W := by
    intro z hz; simp only [R_of, hz, ↓reduceDIte]; exact Classical.choose_spec (hrad_ex z hz)
  let U_of : α → Set K := fun z =>
    (fun x : K => F x.1) ⁻¹' euclidBall3 (F z) (R_of z / 2)
  have hF_sub_cont : Continuous (fun x : K => F x.1) :=
    hF_cont.comp_continuous continuous_subtype_val fun x => x.2
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨t, ht_cov⟩ := CompactSpace.elim_nhds_subcover (fun x : K => U_of x.1)
    (fun x => ((isOpen_euclidBall3 _ _).preimage hF_sub_cont).mem_nhds
      (mem_euclidBall3_self (F x.1) (half_pos (hR_spec x.1 x.2).1)))
  obtain ⟨z₀, hz₀⟩ := hK_ne
  have ht_ne : t.Nonempty := by
    have hmem : (⟨z₀, hz₀⟩ : K) ∈ ⋃ x ∈ t, U_of x.1 := by rw [ht_cov]; trivial
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨x, hx_t, _⟩ := hmem
    exact ⟨x, hx_t⟩
  let δ : ℝ := t.inf' ht_ne (fun x : K => R_of x.1 / 2)
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff ht_ne).mpr fun x _ => half_pos (hR_spec x.1 x.2).1
  refine ⟨δ, hδ_pos, fun z hz => ?_⟩
  have hmem : (⟨z, hz⟩ : K) ∈ ⋃ x ∈ t, U_of x.1 := by rw [ht_cov]; trivial
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨x, hx_t, hz_Ux⟩ := hmem
  have hδ_le : δ ≤ R_of x.1 / 2 := Finset.inf'_le (fun y : K => R_of y.1 / 2) hx_t
  exact (euclidBall3_subset_of_mem_half (hR_spec x.1 x.2).1 hδ_pos hδ_le hz_Ux).trans
    (hR_spec x.1 x.2).2

/-! ### 2. Uniform ball-chain continuation, 1D refinement & 2D diamond-grid homotopy monodromy -/

/-- Sequence of smooth `T`-commuting Killing vector fields `Z_seq 0, ..., Z_seq N` along a chain of
Euclidean balls `euclidBall3 (c i) δ` (`0 ≤ i ≤ N`) agreeing on consecutive intersections. -/
def IsChainKillingSeq4
    (S₀ : RotatingDegenerateVacuumExterior4)
    (N : ℕ) (c : ℕ → Vec3) (δ : ℝ) (Z_seq : ℕ → VecField4) : Prop :=
  (∀ i ≤ N,
    IsKillingField4 (Z_seq i) S₀.g (stationaryCylinder4 (euclidBall3 (c i) δ)) ∧
    ∀ x ∈ stationaryCylinder4 (euclidBall3 (c i) δ),
      lieBracket4 stationaryVec4 (Z_seq i) x = 0) ∧
  ∀ i < N, ∀ x ∈ stationaryCylinder4 (euclidBall3 (c i) δ ∩ euclidBall3 (c (i + 1)) δ),
    Z_seq (i + 1) x = Z_seq i x

/-- Inductive construction of a Killing continuation sequence `Z_seq 0, ..., Z_seq N` starting from
`Z_seq 0 = Z₀` along any chain of admissible radius-`δ` balls with overlapping consecutive pairs. -/
lemma exists_chain_killing_seq4
    {S₀ : RotatingDegenerateVacuumExterior4}
    {G : GlobalErgoregionKillingExtension4 S₀}
    (N : ℕ) {c : ℕ → Vec3} {δ : ℝ} (hδ : 0 < δ)
    (hadm : ∀ i ≤ N, AdmissibleBall3 S₀ G (c i) δ)
    (hover : ∀ i < N, (euclidBall3 (c i) δ ∩ euclidBall3 (c (i + 1)) δ).Nonempty)
    {Z₀ : VecField4}
    (hZ₀_kill : IsKillingField4 Z₀ S₀.g (stationaryCylinder4 (euclidBall3 (c 0) δ)))
    (hZ₀_comm : ∀ x ∈ stationaryCylinder4 (euclidBall3 (c 0) δ),
      lieBracket4 stationaryVec4 Z₀ x = 0) :
    ∃ Z_seq : ℕ → VecField4,
      Z_seq 0 = Z₀ ∧ IsChainKillingSeq4 S₀ N c δ Z_seq := by
  induction N with
  | zero =>
    refine ⟨fun _ => Z₀, rfl, ⟨fun i hi => ?_, fun i hi => by omega⟩⟩
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    exact ⟨hZ₀_kill, hZ₀_comm⟩
  | succ N ih =>
    obtain ⟨Z_prev, hZ_prev_0, hprev_kc, hprev_ag⟩ :=
      ih (fun i hi => hadm i (Nat.le_succ_of_le hi))
        (fun i hi => hover i (Nat.lt_succ_of_lt hi))
    have hN_kc := hprev_kc N (le_refl N)
    obtain ⟨Z_next, hZ_next_k, hZ_next_c, hZ_next_ag⟩ :=
      admissible_ball_step_extension4 hδ (hadm N (Nat.le_succ N)).2.2.1
        (hadm (N + 1) (le_refl (N + 1))) (hover N (Nat.lt_succ_self N))
        hN_kc.1 hN_kc.2
    let Z_seq : ℕ → VecField4 := fun i => if i = N + 1 then Z_next else Z_prev i
    have hZ_seq_0 : Z_seq 0 = Z₀ := by
      simp only [Z_seq, Nat.zero_ne_add_one, ↓reduceIte, hZ_prev_0]
    refine ⟨Z_seq, hZ_seq_0, ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · rcases Nat.of_le_succ hi with hle | rfl
      · have hne : i ≠ N + 1 := by omega
        simp only [Z_seq, hne, ↓reduceIte]
        exact hprev_kc i hle
      · simp only [Z_seq, ↓reduceIte]
        exact ⟨hZ_next_k, hZ_next_c⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hi_eq
      · have hne1 : i + 1 ≠ N + 1 := by omega
        have hne0 : i ≠ N + 1 := by omega
        simp only [Z_seq, hne1, hne0, ↓reduceIte]
        exact hprev_ag i hlt
      · rw [hi_eq]
        have hne0 : N ≠ N + 1 := by omega
        simp only [Z_seq, hne0, ↓reduceIte]
        exact hZ_next_ag

/-- Uniform ball-chain `[T, Z] = 0` Killing continuation of `G.Z` along a curve `Γ : ℝ → Vec3` on
`[0, 1]` into an endpoint Euclidean ball `euclidBall3 q_end r_end ⊆ S₀.Q`. -/
def IsUniformCurveContinuation4
    (S₀ : RotatingDegenerateVacuumExterior4)
    (G : GlobalErgoregionKillingExtension4 S₀)
    (Γ : ℝ → Vec3) (Z_end : VecField4) (q_end : Vec3) (r_end : ℝ) : Prop :=
  ∃ (N : ℕ) (δ : ℝ) (Z_seq : ℕ → VecField4),
    0 < N ∧ 0 < δ ∧
    let c : ℕ → Vec3 := fun i => Γ ((i : ℝ) / (N : ℝ))
    euclidBall3 (c 0) δ ⊆ G.W_ext ∧
    (∀ i ≤ N, AdmissibleBall3 S₀ G (c i) δ) ∧
    (∀ i < N, ∀ s ∈ Icc ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ)),
      euclidNormSq3 (Γ s - c i) < (δ / 2) ^ 2) ∧
    IsChainKillingSeq4 S₀ N c δ Z_seq ∧
    (∀ x ∈ stationaryCylinder4 (euclidBall3 (c 0) δ), Z_seq 0 x = G.Z x) ∧
    IsKillingField4 Z_end S₀.g (stationaryCylinder4 (euclidBall3 q_end r_end)) ∧
    (∀ x ∈ stationaryCylinder4 (euclidBall3 q_end r_end),
      lieBracket4 stationaryVec4 Z_end x = 0) ∧
    (∀ x ∈ stationaryCylinder4 (euclidBall3 (c N) δ ∩ euclidBall3 q_end r_end),
      Z_end x = Z_seq N x)

/-- Target-ball restriction for `IsUniformCurveContinuation4`: if `Z_end` continues `G.Z` along `Γ`
into `euclidBall3 q_end r_end` and `euclidBall3 q_end' r_end' ⊆ euclidBall3 q_end r_end`, then
`Z_end` also continues `G.Z` along `Γ` into `euclidBall3 q_end' r_end'`. -/
lemma IsUniformCurveContinuation4.mono_end
    {S₀ : RotatingDegenerateVacuumExterior4}
    {G : GlobalErgoregionKillingExtension4 S₀}
    {Γ : ℝ → Vec3} {Z_end : VecField4} {q_end q_end' : Vec3} {r_end r_end' : ℝ}
    (hcont : IsUniformCurveContinuation4 S₀ G Γ Z_end q_end r_end)
    (hsub : euclidBall3 q_end' r_end' ⊆ euclidBall3 q_end r_end) :
    IsUniformCurveContinuation4 S₀ G Γ Z_end q_end' r_end' := by
  obtain ⟨N, δ, Z_seq, hN, hδ, hB0, hadm, hstep, hseq, hag0, hZk, hZc, hagN⟩ := hcont
  have hcyl : stationaryCylinder4 (euclidBall3 q_end' r_end') ⊆
      stationaryCylinder4 (euclidBall3 q_end r_end) := stationaryCylinder4_mono hsub
  exact ⟨N, δ, Z_seq, hN, hδ, hB0, hadm, hstep, hseq, hag0,
    ⟨fun μ => (hZk.smooth μ).mono hcyl,
     fun x hx u v => hZk.killing x (hcyl hx) u v⟩,
    fun x hx => hZc x (hcyl hx),
    fun x hx => hagN x ⟨hx.1, hsub hx.2⟩⟩

private lemma grid_point_mem_Icc_zero_one {N i : ℕ} (hi : i ≤ N) :
    (i : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp
  · have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hi_le : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi
    exact ⟨div_nonneg (Nat.cast_nonneg i) (le_of_lt hN_r), (div_le_one hN_r).mpr hi_le⟩

/-- Existence of a uniform ball-chain Killing continuation along any continuous curve
`Γ : [0, 1] → S₀.Q` starting in `G.W_ext` and ending inside an admissible ball
`euclidBall3 q_end r_end`. -/
lemma exists_uniform_curve_continuation4
    {S₀ : RotatingDegenerateVacuumExterior4}
    {G : GlobalErgoregionKillingExtension4 S₀}
    {Γ : ℝ → Vec3}
    (hΓ_cont : ContinuousOn Γ (Icc (0 : ℝ) 1))
    (hΓ_maps : MapsTo Γ (Icc (0 : ℝ) 1) S₀.Q)
    (hΓ0 : Γ 0 ∈ G.W_ext)
    {q_end : Vec3} {r_end : ℝ}
    (hadm_end : AdmissibleBall3 S₀ G q_end r_end)
    (hΓ1 : Γ 1 ∈ euclidBall3 q_end r_end) :
    ∃ Z_end : VecField4,
      IsUniformCurveContinuation4 S₀ G Γ Z_end q_end r_end := by
  have hI_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨δ_adm, hδ_adm_pos, hadm_all⟩ :=
    exists_uniform_admissible_radius_on_compact4 S₀ G isCompact_Icc hI_ne hΓ_cont hΓ_maps
  obtain ⟨δ_W, hδ_W_pos, hBW_sub⟩ :=
    exists_euclidBall3_subset_of_isOpen G.W_ext_open hΓ0
  let δ : ℝ := min δ_adm δ_W
  have hδ_pos : 0 < δ := lt_min hδ_adm_pos hδ_W_pos
  have hadm_δ : ∀ s ∈ Icc (0 : ℝ) 1, AdmissibleBall3 S₀ G (Γ s) δ := fun s hs =>
    admissibleBall3_of_subset (hadm_all s hs) hδ_pos
      (euclidBall3_mono (Γ s) (le_of_lt hδ_pos) (min_le_left _ _))
  have hB0_W : euclidBall3 (Γ 0) δ ⊆ G.W_ext :=
    (euclidBall3_mono (Γ 0) (le_of_lt hδ_pos) (min_le_right _ _)).trans hBW_sub
  -- Uniform continuity of `Γ` on `[0, 1]` with `ε_dist = δ / 4` (since `3 * (δ/4)² < (δ/2)²`)
  have huc : UniformContinuousOn Γ (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hΓ_cont
  have hε_pos : 0 < δ / 4 := by positivity
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (δ / 4) hε_pos
  obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (1 / η)
  let N : ℕ := max N₀ 1
  have hN_pos : 0 < N := Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  have hN_r_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hinv_lt_η : 1 / (N : ℝ) < η := by
    have hN₀_pos : (0 : ℝ) < (N : ℝ) := hN_r_pos
    have hgt : 1 / η < (N : ℝ) :=
      lt_of_lt_of_le hN₀_gt (Nat.cast_le.mpr (le_max_left _ _))
    rw [div_lt_iff₀ hN₀_pos]
    have := (div_lt_iff₀ hη_pos).mp hgt
    linarith
  let c : ℕ → Vec3 := fun i => Γ ((i : ℝ) / (N : ℝ))
  have hc0_eq : c 0 = Γ 0 := by simp [c]
  have hcN_eq : c N = Γ 1 := by simp [c, ne_of_gt hN_r_pos]
  have hstep : ∀ i < N, ∀ s ∈ Icc ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ)),
      euclidNormSq3 (Γ s - c i) < (δ / 2) ^ 2 := by
    intro i hi s hs
    have hi_Icc : (i : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      grid_point_mem_Icc_zero_one (le_of_lt hi)
    have hi1_Icc : ((i + 1 : ℕ) : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      grid_point_mem_Icc_zero_one (Nat.succ_le_of_lt hi)
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans hi_Icc.1 hs.1, le_trans hs.2 hi1_Icc.2⟩
    have hdist_s : dist s ((i : ℝ) / (N : ℝ)) < η := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have hle : s - (i : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
        have h2 := hs.2
        push_cast at h2
        linarith [show ((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ) = 1 / (N : ℝ) by ring]
      exact lt_of_le_of_lt hle hinv_lt_η
    have hdΓ : dist (Γ s) (c i) < δ / 4 := hη_uc s hs_Icc _ hi_Icc hdist_s
    have h3 : euclidNormSq3 (Γ s - c i) ≤ 3 * dist (Γ s) (c i) ^ 2 :=
      euclidNormSq3_sub_le_three_mul_dist_sq _ _
    have hdist_nn : 0 ≤ dist (Γ s) (c i) := dist_nonneg
    nlinarith
  have hover : ∀ i < N, (euclidBall3 (c i) δ ∩ euclidBall3 (c (i + 1)) δ).Nonempty := by
    intro i hi
    refine ⟨c (i + 1), ?_, mem_euclidBall3_self (c (i + 1)) hδ_pos⟩
    change euclidNormSq3 (c (i + 1) - c i) < δ ^ 2
    have h1 := hstep i hi (((i + 1 : ℕ) : ℝ) / (N : ℝ))
      ⟨by
        have hle : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ i)
        exact div_le_div_of_nonneg_right hle (le_of_lt hN_r_pos),
       le_refl _⟩
    nlinarith [hδ_pos]
  have hcyl0_W : stationaryCylinder4 (euclidBall3 (c 0) δ) ⊆ stationaryCylinder4 G.W_ext := by
    rw [hc0_eq]; exact stationaryCylinder4_mono hB0_W
  have hGZ0_kill : IsKillingField4 G.Z S₀.g (stationaryCylinder4 (euclidBall3 (c 0) δ)) :=
    ⟨fun μ => (G.periodic_flow.killing.smooth μ).mono hcyl0_W,
     fun x hx u v => G.periodic_flow.killing.killing x (hcyl0_W hx) u v⟩
  have hGZ0_comm : ∀ x ∈ stationaryCylinder4 (euclidBall3 (c 0) δ),
      lieBracket4 stationaryVec4 G.Z x = 0 :=
    fun x hx => G.periodic_flow.commutes_stationary x (hcyl0_W hx)
  obtain ⟨Z_seq, hZ_seq_0, hseq⟩ :=
    exists_chain_killing_seq4 N hδ_pos
      (fun i hi => hadm_δ _ (grid_point_mem_Icc_zero_one hi))
      hover hGZ0_kill hGZ0_comm
  have hne_end : (euclidBall3 (c N) δ ∩ euclidBall3 q_end r_end).Nonempty := by
    refine ⟨c N, mem_euclidBall3_self (c N) hδ_pos, ?_⟩
    rwa [hcN_eq]
  have hN_kc := hseq.1 N (le_refl N)
  obtain ⟨Z_end, hZ_end_k, hZ_end_c, hZ_end_ag⟩ :=
    admissible_ball_step_extension4 hδ_pos
      (hadm_δ _ (grid_point_mem_Icc_zero_one (le_refl N))).2.2.1
      hadm_end hne_end hN_kc.1 hN_kc.2
  refine ⟨Z_end, N, δ, Z_seq, hN_pos, hδ_pos, ?_, ?_, hstep, hseq, ?_,
    hZ_end_k, hZ_end_c, hZ_end_ag⟩
  · simpa using hB0_W
  · exact fun i hi => hadm_δ _ (grid_point_mem_Icc_zero_one hi)
  · intro x _; rw [hZ_seq_0]

/-- For a constant curve `fun _ => q₀` with `euclidBall3 q₀ ρ₀ ⊆ G.W_ext` and
`AdmissibleBall3 S₀ G q₀ ρ₀`, `G.Z` itself is a valid `IsUniformCurveContinuation4`. -/
lemma uniform_curve_continuation_const4
    {S₀ : RotatingDegenerateVacuumExterior4}
    {G : GlobalErgoregionKillingExtension4 S₀}
    {q₀ : Vec3} {ρ₀ : ℝ}
    (hadm₀ : AdmissibleBall3 S₀ G q₀ ρ₀)
    (hB_W : euclidBall3 q₀ ρ₀ ⊆ G.W_ext) :
    IsUniformCurveContinuation4 S₀ G (fun _ => q₀) G.Z q₀ ρ₀ := by
  have hρ_pos : 0 < ρ₀ := hadm₀.2.1
  have hcyl_W : stationaryCylinder4 (euclidBall3 q₀ ρ₀) ⊆ stationaryCylinder4 G.W_ext :=
    stationaryCylinder4_mono hB_W
  have hGZ_k : IsKillingField4 G.Z S₀.g (stationaryCylinder4 (euclidBall3 q₀ ρ₀)) :=
    ⟨fun μ => (G.periodic_flow.killing.smooth μ).mono hcyl_W,
     fun x hx u v => G.periodic_flow.killing.killing x (hcyl_W hx) u v⟩
  have hGZ_c : ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ ρ₀),
      lieBracket4 stationaryVec4 G.Z x = 0 :=
    fun x hx => G.periodic_flow.commutes_stationary x (hcyl_W hx)
  refine ⟨1, ρ₀, fun _ => G.Z, Nat.one_pos, hρ_pos, hB_W, fun _ _ => hadm₀, ?_,
    ⟨fun _ _ => ⟨hGZ_k, hGZ_c⟩, fun _ _ _ _ => rfl⟩,
    fun _ _ => rfl, hGZ_k, hGZ_c, fun _ _ => rfl⟩
  intro _ _ _ _
  have h0 : euclidNormSq3 (q₀ - q₀) = 0 := by unfold euclidNormSq3; simp
  rw [h0]; positivity

/-- 1D subdivision / refinement lemma: if `(N, δ, Z_seq)` witnesses
`IsUniformCurveContinuation4 S₀ G Γ Z_end q_end r_end` and `(k * N, δ', Z_seq')` (`0 < k`,
`0 < δ' ≤ δ`) witnesses `IsUniformCurveContinuation4 S₀ G Γ Z_end' q_end r_end`, then
`Z_end' = Z_end` on `stationaryCylinder4 (euclidBall3 q_end r_end)`. -/
private lemma uniform_curve_continuation_eq_of_subdivision4
    {S₀ : RotatingDegenerateVacuumExterior4}
    {G : GlobalErgoregionKillingExtension4 S₀}
    {Γ : ℝ → Vec3} {q_end : Vec3} {r_end : ℝ}
    (hr_end : 0 < r_end) (hB_end_Q : euclidBall3 q_end r_end ⊆ S₀.Q)
    (hΓ1 : Γ 1 ∈ euclidBall3 q_end r_end)
    {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ') (hδ'_le : δ' ≤ δ)
    {Z_seq Z_seq' : ℕ → VecField4} {Z_end Z_end' : VecField4}
    (hadm : ∀ i ≤ N, AdmissibleBall3 S₀ G (Γ ((i : ℝ) / (N : ℝ))) δ)
    (hstep : ∀ i < N, ∀ s ∈ Icc ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ)),
      euclidNormSq3 (Γ s - Γ ((i : ℝ) / (N : ℝ))) < (δ / 2) ^ 2)
    (hseq : IsChainKillingSeq4 S₀ N (fun i => Γ ((i : ℝ) / (N : ℝ))) δ Z_seq)
    (hag0 : ∀ x ∈ stationaryCylinder4 (euclidBall3 (Γ ((0 : ℕ) / (N : ℝ))) δ),
      Z_seq 0 x = G.Z x)
    (hZk : IsKillingField4 Z_end S₀.g (stationaryCylinder4 (euclidBall3 q_end r_end)))
    (hagN : ∀ x ∈ stationaryCylinder4
        (euclidBall3 (Γ ((N : ℝ) / (N : ℝ))) δ ∩ euclidBall3 q_end r_end),
      Z_end x = Z_seq N x)
    (hstep' : ∀ j < k * N,
      ∀ s ∈ Icc ((j : ℝ) / ((k * N : ℕ) : ℝ)) (((j + 1 : ℕ) : ℝ) / ((k * N : ℕ) : ℝ)),
        euclidNormSq3 (Γ s - Γ ((j : ℝ) / ((k * N : ℕ) : ℝ))) < (δ' / 2) ^ 2)
    (hseq' : IsChainKillingSeq4 S₀ (k * N)
      (fun j => Γ ((j : ℝ) / ((k * N : ℕ) : ℝ))) δ' Z_seq')
    (hag0' : ∀ x ∈ stationaryCylinder4 (euclidBall3 (Γ ((0 : ℕ) / ((k * N : ℕ) : ℝ))) δ'),
      Z_seq' 0 x = G.Z x)
    (hZk' : IsKillingField4 Z_end' S₀.g (stationaryCylinder4 (euclidBall3 q_end r_end)))
    (hagN' : ∀ x ∈ stationaryCylinder4
        (euclidBall3 (Γ (((k * N : ℕ) : ℝ) / ((k * N : ℕ) : ℝ))) δ' ∩ euclidBall3 q_end r_end),
      Z_end' x = Z_seq' (k * N) x) :
    ∀ x ∈ stationaryCylinder4 (euclidBall3 q_end r_end), Z_end' x = Z_end x := by
  let M : ℕ := k * N
  have hM_pos : 0 < M := Nat.mul_pos hk hN
  have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  let c : ℕ → Vec3 := fun i => Γ ((i : ℝ) / (N : ℝ))
  let c' : ℕ → Vec3 := fun j => Γ ((j : ℝ) / (M : ℝ))
  have hc'_mul : ∀ i : ℕ, c' (i * k) = c i := by
    intro i
    dsimp [c', c, M]
    congr 1
    push_cast
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_r
    field_simp [hk_ne]
  -- Prove by induction on `i ≤ N` that `Z_seq' (i * k) = Z_seq i` on `euclidBall3 (c' (i * k)) δ'`
  have hmatch_coarse : ∀ i ≤ N,
      ∀ x ∈ stationaryCylinder4 (euclidBall3 (c' (i * k)) δ'),
        Z_seq' (i * k) x = Z_seq i x := by
    intro i
    induction i with
    | zero =>
      intro _ x hx
      rw [Nat.zero_mul] at hx ⊢
      have hc0 : c' 0 = c 0 := by simpa using hc'_mul 0
      have hx_B0 : x ∈ stationaryCylinder4 (euclidBall3 (c 0) δ) := by
        rw [← hc0]
        exact stationaryCylinder4_mono (euclidBall3_mono (c' 0) (le_of_lt hδ') hδ'_le) hx
      exact (hag0' x hx).trans (hag0 x hx_B0).symm
    | succ i ih =>
      intro hi1
      have hi_lt : i < N := Nat.lt_of_succ_le hi1
      have ih_i := ih (le_of_lt hi_lt)
      -- Inner induction on `r ≤ k`: `Z_seq' (i * k + r) = Z_seq i` on `B' (i * k + r) ∩ B i`
      have hsub_seg : ∀ r ≤ k,
          c' (i * k + r) ∈ euclidBall3 (c i) δ ∧
          ∀ x ∈ stationaryCylinder4 (euclidBall3 (c' (i * k + r)) δ' ∩ euclidBall3 (c i) δ),
            Z_seq' (i * k + r) x = Z_seq i x := by
        intro r
        induction r with
        | zero =>
          intro _
          rw [Nat.add_zero]
          refine ⟨?_, fun x hx => ih_i x hx.1⟩
          rw [hc'_mul i]
          exact mem_euclidBall3_self (c i) hδ
        | succ r ihr =>
          intro hr1
          have hr_lt : r < k := Nat.lt_of_succ_le hr1
          obtain ⟨hc'_in_Bi, hZr_eq⟩ := ihr (le_of_lt hr_lt)
          have h_idx_lt : i * k + r < M := by
            dsimp [M]; nlinarith
          have hs_mem : (((i * k + r + 1 : ℕ) : ℝ) / (M : ℝ)) ∈
              Icc ((i : ℝ) / (N : ℝ)) (((i + 1 : ℕ) : ℝ) / (N : ℝ)) := by
            have hM_eq : (M : ℝ) = (k : ℝ) * (N : ℝ) := by dsimp [M]; push_cast; ring
            rw [hM_eq]
            have h1 : (i : ℝ) / (N : ℝ) = ((i : ℝ) * (k : ℝ)) / ((k : ℝ) * (N : ℝ)) := by
              field_simp [ne_of_gt hk_r, ne_of_gt hN_r]
            have h2 : (((i + 1 : ℕ) : ℝ) / (N : ℝ)) =
                (((i : ℝ) + 1) * (k : ℝ)) / ((k : ℝ) * (N : ℝ)) := by
              push_cast; field_simp [ne_of_gt hk_r, ne_of_gt hN_r]
            rw [h1, h2]
            have hkn_pos : 0 < (k : ℝ) * (N : ℝ) := mul_pos hk_r hN_r
            refine ⟨div_le_div_of_nonneg_right ?_ (le_of_lt hkn_pos),
                    div_le_div_of_nonneg_right ?_ (le_of_lt hkn_pos)⟩
            · push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
            · have hr1_cast : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hr1
              push_cast; linarith
          have hc'1_in_Bi : c' (i * k + (r + 1)) ∈ euclidBall3 (c i) δ := by
            change euclidNormSq3 (c' (i * k + r + 1) - c i) < δ ^ 2
            have hlt := hstep i hi_lt _ hs_mem
            nlinarith [hδ]
          refine ⟨hc'1_in_Bi, ?_⟩
          -- Overlap triple `V = B' (i*k+r) ∩ B' (i*k+r+1) ∩ B_i` contains `c' (i*k+r + 1)`
          let j := i * k + r
          have hj_le : j + 1 ≤ M := Nat.succ_le_of_lt h_idx_lt
          have hcj1_in_Bj : c' (j + 1) ∈ euclidBall3 (c' j) δ' := by
            change euclidNormSq3 (c' (j + 1) - c' j) < δ' ^ 2
            have hlt := hstep' j h_idx_lt (((j + 1 : ℕ) : ℝ) / (M : ℝ))
              ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ j)) (le_of_lt hM_r),
               le_refl _⟩
            nlinarith [hδ']
          let W_int : Set Vec3 := euclidBall3 (c' (j + 1)) δ' ∩ euclidBall3 (c i) δ
          let V_tri : Set Vec3 := euclidBall3 (c' j) δ' ∩ W_int
          have hW_open : IsOpen W_int :=
            (isOpen_euclidBall3 _ _).inter (isOpen_euclidBall3 _ _)
          have hW_conn : IsConnected W_int :=
            ⟨⟨c' (j + 1), mem_euclidBall3_self _ hδ', hc'1_in_Bi⟩,
             ((convex_euclidBall3 _ hδ').inter (convex_euclidBall3 _ hδ)).isPreconnected⟩
          have hW_Ω : W_int ⊆ S₀.Ω₃ :=
            Set.inter_subset_right.trans ((hadm i (le_of_lt hi_lt)).2.2.1.trans S₀.Q_sub_Ω₃)
          have hV_open : IsOpen V_tri := (isOpen_euclidBall3 _ _).inter hW_open
          have hV_ne : V_tri.Nonempty :=
            ⟨c' (j + 1), hcj1_in_Bj, mem_euclidBall3_self _ hδ', hc'1_in_Bi⟩
          have hcyl_W1 : stationaryCylinder4 W_int ⊆
              stationaryCylinder4 (euclidBall3 (c' (j + 1)) δ') :=
            stationaryCylinder4_mono Set.inter_subset_left
          have hcyl_W2 : stationaryCylinder4 W_int ⊆
              stationaryCylinder4 (euclidBall3 (c i) δ) :=
            stationaryCylinder4_mono Set.inter_subset_right
          have hkj1 := (hseq'.1 (j + 1) hj_le).1
          have hki := (hseq.1 i (le_of_lt hi_lt)).1
          exact killing_eq_on_connected_cyl_of_agree_on_open4 S₀ hW_open hW_conn hW_Ω
            hV_open hV_ne Set.inter_subset_right
            ⟨fun μ => (hkj1.smooth μ).mono hcyl_W1,
             fun x hx u v => hkj1.killing x (hcyl_W1 hx) u v⟩
            ⟨fun μ => (hki.smooth μ).mono hcyl_W2,
             fun x hx u v => hki.killing x (hcyl_W2 hx) u v⟩
            (fun x hx =>
              (hseq'.2 j h_idx_lt x ⟨hx.1, hx.2.1⟩).trans (hZr_eq x ⟨hx.1, hx.2.2⟩))
      obtain ⟨hc'k_in_Bi, hZk_eq⟩ := hsub_seg k (le_refl k)
      have hidx_eq : i * k + k = (i + 1) * k := by ring
      rw [hidx_eq] at hc'k_in_Bi hZk_eq
      -- Now on `B' ((i + 1) * k)`, `c' ((i + 1) * k) = c (i + 1) ∈ B_i ∩ B_{i+1}`,
      -- and `B' ((i + 1) * k) ⊆ B_{i+1}` (since `δ' ≤ δ`), so both `Z_seq' ((i+1)*k)` and
      -- `Z_seq (i+1)` equal `Z_seq i` on `B' ((i+1)*k) ∩ B_i`!
      have hc_eq1 : c' ((i + 1) * k) = c (i + 1) := hc'_mul (i + 1)
      have hB'_sub_B1 : euclidBall3 (c' ((i + 1) * k)) δ' ⊆ euclidBall3 (c (i + 1)) δ := by
        rw [hc_eq1]; exact euclidBall3_mono (c (i + 1)) (le_of_lt hδ') hδ'_le
      let B_target := euclidBall3 (c' ((i + 1) * k)) δ'
      let V_ov := B_target ∩ euclidBall3 (c i) δ
      have hBt_open : IsOpen B_target := isOpen_euclidBall3 _ _
      have hBt_conn : IsConnected B_target := isConnected_euclidBall3 _ hδ'
      have hBt_Ω : B_target ⊆ S₀.Ω₃ :=
        hB'_sub_B1.trans ((hadm (i + 1) hi1).2.2.1.trans S₀.Q_sub_Ω₃)
      have hV_open : IsOpen V_ov := hBt_open.inter (isOpen_euclidBall3 _ _)
      have hV_ne : V_ov.Nonempty := ⟨c' ((i + 1) * k), mem_euclidBall3_self _ hδ', hc'k_in_Bi⟩
      have hi1k_le : (i + 1) * k ≤ M := by
        dsimp [M]; rw [Nat.mul_comm]; exact Nat.mul_le_mul_left k hi1
      have hk_fine := (hseq'.1 ((i + 1) * k) hi1k_le).1
      have hk_coarse := (hseq.1 (i + 1) hi1).1
      have hcyl_sub : stationaryCylinder4 B_target ⊆
          stationaryCylinder4 (euclidBall3 (c (i + 1)) δ) :=
        stationaryCylinder4_mono hB'_sub_B1
      exact killing_eq_on_connected_cyl_of_agree_on_open4 S₀ hBt_open hBt_conn hBt_Ω
        hV_open hV_ne Set.inter_subset_left
        hk_fine
        ⟨fun μ => (hk_coarse.smooth μ).mono hcyl_sub,
         fun x hx u v => hk_coarse.killing x (hcyl_sub hx) u v⟩
        (fun x hx =>
          (hZk_eq x hx).trans (hseq.2 i hi_lt x ⟨hx.2, hB'_sub_B1 hx.1⟩).symm)
  -- Match `Z_end'` and `Z_end` on `euclidBall3 q_end r_end` at `i = N`
  have hN_match := hmatch_coarse N (le_refl N)
  have hNk_eq : N * k = M := Nat.mul_comm N k
  rw [hNk_eq] at hN_match
  have hcM_eq : c' M = Γ 1 := by dsimp [c']; simp [ne_of_gt hM_r]
  have hcN_eq : c N = Γ 1 := by dsimp [c]; simp [ne_of_gt hN_r]
  let V_end : Set Vec3 := euclidBall3 (c' M) δ' ∩ euclidBall3 q_end r_end
  have hVend_open : IsOpen V_end :=
    (isOpen_euclidBall3 _ _).inter (isOpen_euclidBall3 _ _)
  have hVend_ne : V_end.Nonempty :=
    ⟨Γ 1, by rw [← hcM_eq]; exact mem_euclidBall3_self _ hδ', hΓ1⟩
  have hBM_sub_BN : euclidBall3 (c' M) δ' ⊆ euclidBall3 (c N) δ := by
    rw [hcM_eq, hcN_eq]; exact euclidBall3_mono (Γ 1) (le_of_lt hδ') hδ'_le
  exact killing_eq_on_connected_cyl_of_agree_on_open4 S₀
    (isOpen_euclidBall3 q_end r_end) (isConnected_euclidBall3 q_end hr_end)
    (hB_end_Q.trans S₀.Q_sub_Ω₃)
    hVend_open hVend_ne Set.inter_subset_right
    hZk' hZk
    (fun x hx =>
      (hagN' x hx).trans ((hN_match x hx.1).trans (hagN x ⟨hBM_sub_BN hx.1, hx.2⟩).symm))

/-- **2D Diamond-Grid Homotopy Monodromy Theorem**:
if `H : ℝ × ℝ → Vec3` is continuous on `[0, 1] × [0, 1]`, maps `[0, 1] × [0, 1]` into `S₀.Q`,
maps `{0} × [0, 1]` into `G.W_ext`, and maps `{1} × [0, 1]` into an admissible target ball
`euclidBall3 q_end r_end`, then any uniform curve continuation `Z_end₀` along `s ↦ H (s, 0)` and
any uniform curve continuation `Z_end₁` along `s ↦ H (s, 1)` into `euclidBall3 q_end r_end`
agree everywhere on `stationaryCylinder4 (euclidBall3 q_end r_end)`. -/
theorem uniform_curve_continuation_eq_of_homotopy4
    {S₀ : RotatingDegenerateVacuumExterior4}
    {G : GlobalErgoregionKillingExtension4 S₀}
    {H : ℝ × ℝ → Vec3}
    (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hH_maps : MapsTo H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) S₀.Q)
    (hH0 : ∀ τ ∈ Icc (0 : ℝ) 1, H (0, τ) ∈ G.W_ext)
    {q_end : Vec3} {r_end : ℝ}
    (hadm_end : AdmissibleBall3 S₀ G q_end r_end)
    (hH1 : ∀ τ ∈ Icc (0 : ℝ) 1, H (1, τ) ∈ euclidBall3 q_end r_end)
    {Z_end₀ Z_end₁ : VecField4}
    (hcont₀ : IsUniformCurveContinuation4 S₀ G (fun s => H (s, 0)) Z_end₀ q_end r_end)
    (hcont₁ : IsUniformCurveContinuation4 S₀ G (fun s => H (s, 1)) Z_end₁ q_end r_end) :
    ∀ x ∈ stationaryCylinder4 (euclidBall3 q_end r_end), Z_end₀ x = Z_end₁ x := by
  classical
  obtain ⟨N₀, δ₀, Z_seq₀, hN₀_pos, hδ₀_pos, hB0₀, hadm₀, hstep₀, hseq₀, hag0₀, hZk₀, _, hagN₀⟩ :=
    hcont₀
  obtain ⟨N₁, δ₁, Z_seq₁, hN₁_pos, hδ₁_pos, hB0₁, hadm₁, hstep₁, hseq₁, hag0₁, hZk₁, _, hagN₁⟩ :=
    hcont₁
  let Sq : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hSq_cpt : IsCompact Sq := isCompact_Icc.prod isCompact_Icc
  have hSq_ne : Sq.Nonempty := ⟨(0, 0), ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨δ_H, hδ_H_pos, hadm_H⟩ :=
    exists_uniform_admissible_radius_on_compact4 S₀ G hSq_cpt hSq_ne hH_cont hH_maps
  have hI_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  have hH0_cont : ContinuousOn (fun τ : ℝ => H (0, τ)) (Icc (0 : ℝ) 1) :=
    hH_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun τ hτ => ⟨by norm_num, hτ⟩)
  obtain ⟨δ_W, hδ_W_pos, hBW_H0⟩ :=
    exists_uniform_open_ball_radius_on_compact4 isCompact_Icc hI_ne G.W_ext_open hH0_cont hH0
  let δ' : ℝ := min (min δ_H δ_W) (min δ₀ δ₁)
  have hδ'_pos : 0 < δ' :=
    lt_min (lt_min hδ_H_pos hδ_W_pos) (lt_min hδ₀_pos hδ₁_pos)
  have hδ'_le_H : δ' ≤ δ_H := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδ'_le_W : δ' ≤ δ_W := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδ'_le_0 : δ' ≤ δ₀ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ'_le_1 : δ' ≤ δ₁ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hadm_grid : ∀ p ∈ Sq, AdmissibleBall3 S₀ G (H p) δ' := fun p hp =>
    admissibleBall3_of_subset (hadm_H p hp) hδ'_pos
      (euclidBall3_mono (H p) (le_of_lt hδ'_pos) hδ'_le_H)
  have hBW_grid : ∀ τ ∈ Icc (0 : ℝ) 1, euclidBall3 (H (0, τ)) δ' ⊆ G.W_ext := fun τ hτ =>
    (euclidBall3_mono (H (0, τ)) (le_of_lt hδ'_pos) hδ'_le_W).trans (hBW_H0 τ hτ)
  -- Uniform continuity of `H` on `[0, 1] × [0, 1]` with `ε = δ' / 4`
  have huc : UniformContinuousOn H Sq := hSq_cpt.uniformContinuousOn_of_continuous hH_cont
  obtain ⟨η, hη_pos, hη_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (δ' / 4) (by positivity)
  obtain ⟨K₀, hK₀_gt⟩ := exists_nat_gt (1 / η)
  let K : ℕ := max K₀ 1
  have hK_pos : 0 < K := Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)
  let M : ℕ := K * N₀ * N₁
  have hM_pos : 0 < M := Nat.mul_pos (Nat.mul_pos hK_pos hN₀_pos) hN₁_pos
  have hM_r_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hinv_M_lt_η : 1 / (M : ℝ) < η := by
    have hK_le_M : K ≤ M := by
      calc K = K * 1 * 1 := by ring
        _ ≤ K * N₀ * N₁ :=
          Nat.mul_le_mul (Nat.mul_le_mul_left K hN₀_pos) hN₁_pos
    have hgt : 1 / η < (M : ℝ) :=
      lt_of_lt_of_le hK₀_gt
        (Nat.cast_le.mpr (le_trans (le_max_left K₀ 1) hK_le_M))
    rw [div_lt_iff₀ hM_r_pos]
    have := (div_lt_iff₀ hη_pos).mp hgt
    linarith
  have hH_close : ∀ p₁ ∈ Sq, ∀ p₂ ∈ Sq,
      |p₁.1 - p₂.1| ≤ 1 / (M : ℝ) → |p₁.2 - p₂.2| ≤ 1 / (M : ℝ) →
      euclidNormSq3 (H p₁ - H p₂) < (δ' / 2) ^ 2 := by
    intro p₁ hp₁ p₂ hp₂ hd1 hd2
    have hdist : dist p₁ p₂ < η := by
      rw [Prod.dist_eq]
      exact max_lt (lt_of_le_of_lt (by rwa [Real.dist_eq]) hinv_M_lt_η)
        (lt_of_le_of_lt (by rwa [Real.dist_eq]) hinv_M_lt_η)
    have hdH : dist (H p₁) (H p₂) < δ' / 4 := hη_uc p₁ hp₁ p₂ hp₂ hdist
    have h3 := euclidNormSq3_sub_le_three_mul_dist_sq (H p₁) (H p₂)
    have hnn : 0 ≤ dist (H p₁) (H p₂) := dist_nonneg
    nlinarith
  -- For each row `j ≤ M`, construct a uniform `(M, δ')` continuation along `s ↦ H (s, j / M)`
  let τ_row : ℕ → ℝ := fun j => (j : ℝ) / (M : ℝ)
  let c_grid : ℕ → ℕ → Vec3 := fun j i => H ((i : ℝ) / (M : ℝ), τ_row j)
  have hrow_ex : ∀ j ≤ M,
      ∃ (Z_row : ℕ → VecField4) (Z_end_r : VecField4),
        IsChainKillingSeq4 S₀ M (c_grid j) δ' Z_row ∧
        (∀ x ∈ stationaryCylinder4 (euclidBall3 (c_grid j 0) δ'), Z_row 0 x = G.Z x) ∧
        IsKillingField4 Z_end_r S₀.g (stationaryCylinder4 (euclidBall3 q_end r_end)) ∧
        (∀ x ∈ stationaryCylinder4
            (euclidBall3 (c_grid j M) δ' ∩ euclidBall3 q_end r_end),
          Z_end_r x = Z_row M x) := by
    intro j hj
    have hτ_Icc : τ_row j ∈ Icc (0 : ℝ) 1 := grid_point_mem_Icc_zero_one hj
    have hadm_j : ∀ i ≤ M, AdmissibleBall3 S₀ G (c_grid j i) δ' := fun i hi =>
      hadm_grid _ ⟨grid_point_mem_Icc_zero_one hi, hτ_Icc⟩
    have hover_j : ∀ i < M,
        (euclidBall3 (c_grid j i) δ' ∩ euclidBall3 (c_grid j (i + 1)) δ').Nonempty := by
      intro i hi
      refine ⟨c_grid j (i + 1), ?_, mem_euclidBall3_self _ hδ'_pos⟩
      change euclidNormSq3 (c_grid j (i + 1) - c_grid j i) < δ' ^ 2
      have h1 := hH_close (((i + 1 : ℕ) : ℝ) / (M : ℝ), τ_row j)
        ⟨grid_point_mem_Icc_zero_one (Nat.succ_le_of_lt hi), hτ_Icc⟩
        ((i : ℝ) / (M : ℝ), τ_row j)
        ⟨grid_point_mem_Icc_zero_one (le_of_lt hi), hτ_Icc⟩
        (by
          have heq : (((i + 1 : ℕ) : ℝ) / (M : ℝ)) - (i : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
            push_cast; ring
          rw [heq, abs_of_pos (by positivity)])
        (by simp)
      nlinarith [hδ'_pos]
    have hc0_eq : c_grid j 0 = H (0, τ_row j) := by dsimp [c_grid]; simp
    have hcyl0 : stationaryCylinder4 (euclidBall3 (c_grid j 0) δ') ⊆
        stationaryCylinder4 G.W_ext := by
      rw [hc0_eq]; exact stationaryCylinder4_mono (hBW_grid _ hτ_Icc)
    have hGZ_k : IsKillingField4 G.Z S₀.g (stationaryCylinder4 (euclidBall3 (c_grid j 0) δ')) :=
      ⟨fun μ => (G.periodic_flow.killing.smooth μ).mono hcyl0,
       fun x hx u v => G.periodic_flow.killing.killing x (hcyl0 hx) u v⟩
    have hGZ_c : ∀ x ∈ stationaryCylinder4 (euclidBall3 (c_grid j 0) δ'),
        lieBracket4 stationaryVec4 G.Z x = 0 :=
      fun x hx => G.periodic_flow.commutes_stationary x (hcyl0 hx)
    obtain ⟨Z_row, hZ_row_0, hseq_j⟩ :=
      exists_chain_killing_seq4 M hδ'_pos hadm_j hover_j hGZ_k hGZ_c
    have hcM_eq : c_grid j M = H (1, τ_row j) := by
      dsimp [c_grid]; simp [ne_of_gt hM_r_pos]
    have hne_end : (euclidBall3 (c_grid j M) δ' ∩ euclidBall3 q_end r_end).Nonempty :=
      ⟨c_grid j M, mem_euclidBall3_self _ hδ'_pos, by rw [hcM_eq]; exact hH1 _ hτ_Icc⟩
    obtain ⟨Z_end_r, hZk_r, _, hag_r⟩ :=
      admissible_ball_step_extension4 hδ'_pos (hadm_j M (le_refl M)).2.2.1
        hadm_end hne_end (hseq_j.1 M (le_refl M)).1 (hseq_j.1 M (le_refl M)).2
    exact ⟨Z_row, Z_end_r, hseq_j, fun x _ => by rw [hZ_row_0], hZk_r, hag_r⟩
  let Z_row_of : ℕ → ℕ → VecField4 := fun j =>
    if hj : j ≤ M then Classical.choose (hrow_ex j hj) else fun _ => 0
  let Z_end_row : ℕ → VecField4 := fun j =>
    if hj : j ≤ M then Classical.choose (Classical.choose_spec (hrow_ex j hj)) else 0
  have hrow_spec : ∀ j ≤ M,
      IsChainKillingSeq4 S₀ M (c_grid j) δ' (Z_row_of j) ∧
      (∀ x ∈ stationaryCylinder4 (euclidBall3 (c_grid j 0) δ'), Z_row_of j 0 x = G.Z x) ∧
      IsKillingField4 (Z_end_row j) S₀.g (stationaryCylinder4 (euclidBall3 q_end r_end)) ∧
      (∀ x ∈ stationaryCylinder4
          (euclidBall3 (c_grid j M) δ' ∩ euclidBall3 q_end r_end),
        Z_end_row j x = Z_row_of j M x) := by
    intro j hj
    simp only [Z_row_of, Z_end_row, hj, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (hrow_ex j hj))
  -- Adjacent rows `j` and `j + 1` (`j < M`) yield identical `Z_end_row` on `euclidBall3 q_end r_end`
  have hadj_rows : ∀ j < M,
      ∀ x ∈ stationaryCylinder4 (euclidBall3 q_end r_end),
        Z_end_row (j + 1) x = Z_end_row j x := by
    intro j hj_lt
    have hj_le : j ≤ M := le_of_lt hj_lt
    have hj1_le : j + 1 ≤ M := Nat.succ_le_of_lt hj_lt
    obtain ⟨hseq_j, hag0_j, hZk_j, hagM_j⟩ := hrow_spec j hj_le
    obtain ⟨hseq_j1, hag0_j1, hZk_j1, hagM_j1⟩ := hrow_spec (j + 1) hj1_le
    have hτ_j : τ_row j ∈ Icc (0 : ℝ) 1 := grid_point_mem_Icc_zero_one hj_le
    have hτ_j1 : τ_row (j + 1) ∈ Icc (0 : ℝ) 1 := grid_point_mem_Icc_zero_one hj1_le
    have hτ_diff : |τ_row (j + 1) - τ_row j| ≤ 1 / (M : ℝ) := by
      have heq : τ_row (j + 1) - τ_row j = 1 / (M : ℝ) := by
        dsimp [τ_row]; push_cast; ring
      rw [heq, abs_of_pos (by positivity)]
    -- Induct across columns `i ≤ M`: `Z_row_of (j+1) i = Z_row_of j i` on `B_{j, i} ∩ B_{j+1, i}`
    have hcol_eq : ∀ i ≤ M,
        ∀ x ∈ stationaryCylinder4
          (euclidBall3 (c_grid j i) δ' ∩ euclidBall3 (c_grid (j + 1) i) δ'),
          Z_row_of (j + 1) i x = Z_row_of j i x := by
      intro i
      induction i with
      | zero =>
        intro _ x hx
        exact (hag0_j1 x hx.2).trans (hag0_j x hx.1).symm
      | succ i ihi =>
        intro hi1_le
        have hi_lt : i < M := Nat.lt_of_succ_le hi1_le
        have hi_le : i ≤ M := le_of_lt hi_lt
        have ih_col := ihi hi_le
        -- 4-ball Diamond Lemma with `c_grid j i ∈ B_{j, i} ∩ B_{j, i+1} ∩ B_{j+1, i} ∩ B_{j+1, i+1}`
        let p00 := c_grid j i
        have hp00_10 : p00 ∈ euclidBall3 (c_grid j (i + 1)) δ' := by
          change euclidNormSq3 (c_grid j i - c_grid j (i + 1)) < δ' ^ 2
          have h1 := hH_close ((i : ℝ) / (M : ℝ), τ_row j)
            ⟨grid_point_mem_Icc_zero_one hi_le, hτ_j⟩
            (((i + 1 : ℕ) : ℝ) / (M : ℝ), τ_row j)
            ⟨grid_point_mem_Icc_zero_one hi1_le, hτ_j⟩
            (by
              have heq : (i : ℝ) / (M : ℝ) - (((i + 1 : ℕ) : ℝ) / (M : ℝ)) =
                  -(1 / (M : ℝ)) := by push_cast; ring
              rw [heq, abs_neg, abs_of_pos (by positivity)])
            (by simp)
          nlinarith [hδ'_pos]
        have hp00_01 : p00 ∈ euclidBall3 (c_grid (j + 1) i) δ' := by
          change euclidNormSq3 (c_grid j i - c_grid (j + 1) i) < δ' ^ 2
          have h1 := hH_close ((i : ℝ) / (M : ℝ), τ_row j)
            ⟨grid_point_mem_Icc_zero_one hi_le, hτ_j⟩
            ((i : ℝ) / (M : ℝ), τ_row (j + 1))
            ⟨grid_point_mem_Icc_zero_one hi_le, hτ_j1⟩
            (by simp)
            (by rwa [abs_sub_comm])
          nlinarith [hδ'_pos]
        have hp00_11 : p00 ∈ euclidBall3 (c_grid (j + 1) (i + 1)) δ' := by
          change euclidNormSq3 (c_grid j i - c_grid (j + 1) (i + 1)) < δ' ^ 2
          have h1 := hH_close ((i : ℝ) / (M : ℝ), τ_row j)
            ⟨grid_point_mem_Icc_zero_one hi_le, hτ_j⟩
            (((i + 1 : ℕ) : ℝ) / (M : ℝ), τ_row (j + 1))
            ⟨grid_point_mem_Icc_zero_one hi1_le, hτ_j1⟩
            (by
              have heq : (i : ℝ) / (M : ℝ) - (((i + 1 : ℕ) : ℝ) / (M : ℝ)) =
                  -(1 / (M : ℝ)) := by push_cast; ring
              rw [heq, abs_neg, abs_of_pos (by positivity)])
            (by rwa [abs_sub_comm])
          nlinarith [hδ'_pos]
        let W1 := euclidBall3 (c_grid j (i + 1)) δ' ∩ euclidBall3 (c_grid (j + 1) (i + 1)) δ'
        let V4 := (euclidBall3 (c_grid j i) δ' ∩ euclidBall3 (c_grid (j + 1) i) δ') ∩ W1
        have hW1_open : IsOpen W1 :=
          (isOpen_euclidBall3 _ _).inter (isOpen_euclidBall3 _ _)
        have hW1_conn : IsConnected W1 :=
          ⟨⟨p00, hp00_10, hp00_11⟩,
           ((convex_euclidBall3 _ hδ'_pos).inter
             (convex_euclidBall3 _ hδ'_pos)).isPreconnected⟩
        have hW1_Ω : W1 ⊆ S₀.Ω₃ :=
          Set.inter_subset_left.trans
            ((hadm_grid _ ⟨grid_point_mem_Icc_zero_one hi1_le, hτ_j⟩).2.2.1.trans S₀.Q_sub_Ω₃)
        have hV4_open : IsOpen V4 :=
          ((isOpen_euclidBall3 _ _).inter (isOpen_euclidBall3 _ _)).inter hW1_open
        have hV4_ne : V4.Nonempty :=
          ⟨p00, ⟨mem_euclidBall3_self p00 hδ'_pos, hp00_01⟩, hp00_10, hp00_11⟩
        have hkj1_i1 := (hseq_j1.1 (i + 1) hi1_le).1
        have hkj_i1 := (hseq_j.1 (i + 1) hi1_le).1
        have hcyl_a : stationaryCylinder4 W1 ⊆
            stationaryCylinder4 (euclidBall3 (c_grid (j + 1) (i + 1)) δ') :=
          stationaryCylinder4_mono Set.inter_subset_right
        have hcyl_b : stationaryCylinder4 W1 ⊆
            stationaryCylinder4 (euclidBall3 (c_grid j (i + 1)) δ') :=
          stationaryCylinder4_mono Set.inter_subset_left
        exact killing_eq_on_connected_cyl_of_agree_on_open4 S₀ hW1_open hW1_conn hW1_Ω
          hV4_open hV4_ne Set.inter_subset_right
          ⟨fun μ => (hkj1_i1.smooth μ).mono hcyl_a,
           fun x hx u v => hkj1_i1.killing x (hcyl_a hx) u v⟩
          ⟨fun μ => (hkj_i1.smooth μ).mono hcyl_b,
           fun x hx u v => hkj_i1.killing x (hcyl_b hx) u v⟩
          (fun x hx =>
            (hseq_j1.2 i hi_lt x ⟨hx.1.2, hx.2.2⟩).trans
              ((ih_col x hx.1).trans (hseq_j.2 i hi_lt x ⟨hx.1.1, hx.2.1⟩).symm))
    -- Match `Z_end_row (j + 1)` and `Z_end_row j` at `i = M`
    have hM_col := hcol_eq M (le_refl M)
    let pM := c_grid j M
    have hpM_eq : pM = H (1, τ_row j) := by dsimp [pM, c_grid]; simp [ne_of_gt hM_r_pos]
    have hpM_j1 : pM ∈ euclidBall3 (c_grid (j + 1) M) δ' := by
      change euclidNormSq3 (c_grid j M - c_grid (j + 1) M) < δ' ^ 2
      have h1 := hH_close ((M : ℝ) / (M : ℝ), τ_row j)
        ⟨grid_point_mem_Icc_zero_one (le_refl M), hτ_j⟩
        ((M : ℝ) / (M : ℝ), τ_row (j + 1))
        ⟨grid_point_mem_Icc_zero_one (le_refl M), hτ_j1⟩
        (by simp)
        (by rwa [abs_sub_comm])
      nlinarith [hδ'_pos]
    let V_endM :=
      (euclidBall3 (c_grid j M) δ' ∩ euclidBall3 (c_grid (j + 1) M) δ') ∩
      euclidBall3 q_end r_end
    have hVendM_open : IsOpen V_endM :=
      ((isOpen_euclidBall3 _ _).inter (isOpen_euclidBall3 _ _)).inter (isOpen_euclidBall3 _ _)
    have hVendM_ne : V_endM.Nonempty :=
      ⟨pM, ⟨mem_euclidBall3_self pM hδ'_pos, hpM_j1⟩, by rw [hpM_eq]; exact hH1 _ hτ_j⟩
    exact killing_eq_on_connected_cyl_of_agree_on_open4 S₀
      (isOpen_euclidBall3 q_end r_end) (isConnected_euclidBall3 q_end hadm_end.2.1)
      (hadm_end.2.2.1.trans S₀.Q_sub_Ω₃)
      hVendM_open hVendM_ne Set.inter_subset_right
      hZk_j1 hZk_j
      (fun x hx =>
        (hagM_j1 x ⟨hx.1.2, hx.2⟩).trans
          ((hM_col x hx.1).trans (hagM_j x ⟨hx.1.1, hx.2⟩).symm))
  -- Induct `j = 0, ..., M` to obtain `Z_end_row M = Z_end_row 0` on `euclidBall3 q_end r_end`
  have hrow_all : ∀ j ≤ M,
      ∀ x ∈ stationaryCylinder4 (euclidBall3 q_end r_end),
        Z_end_row j x = Z_end_row 0 x := by
    intro j
    induction j with
    | zero => intro _ _ _; rfl
    | succ j ih =>
      intro hj1 x hx
      exact (hadj_rows j (Nat.lt_of_succ_le hj1) x hx).trans (ih (le_of_lt (Nat.lt_of_succ_le hj1)) x hx)
  -- Finally, equate `Z_end_row 0` with `Z_end₀` and `Z_end_row M` with `Z_end₁` via 1D subdivision
  have hstep_row : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ i < M, ∀ s ∈ Icc ((i : ℝ) / (M : ℝ)) (((i + 1 : ℕ) : ℝ) / (M : ℝ)),
        euclidNormSq3 (H (s, τ) - H ((i : ℝ) / (M : ℝ), τ)) < (δ' / 2) ^ 2 := by
    intro τ hτ i hi s hs
    have hi_Icc := grid_point_mem_Icc_zero_one (le_of_lt hi)
    have hi1_Icc := grid_point_mem_Icc_zero_one (Nat.succ_le_of_lt hi)
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans hi_Icc.1 hs.1, le_trans hs.2 hi1_Icc.2⟩
    refine hH_close (s, τ) ⟨hs_Icc, hτ⟩ ((i : ℝ) / (M : ℝ), τ) ⟨hi_Icc, hτ⟩ ?_ (by simp)
    rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
    have h2 := hs.2; push_cast at h2
    linarith [show ((i : ℝ) + 1) / (M : ℝ) - (i : ℝ) / (M : ℝ) = 1 / (M : ℝ) by ring]
  -- Row 0 (`M = (K * N₁) * N₀`, `τ_row 0 = 0`)
  obtain ⟨hseq_r0, hag0_r0, hZk_r0, hagM_r0⟩ := hrow_spec 0 (Nat.zero_le M)
  have hτ0 : τ_row 0 = 0 := by simp [τ_row]
  have hM_mul0 : (K * N₁) * N₀ = M := by dsimp [M]; ring
  have heq_0 : ∀ x ∈ stationaryCylinder4 (euclidBall3 q_end r_end),
      Z_end_row 0 x = Z_end₀ x := by
    have hseq_r0' : IsChainKillingSeq4 S₀ ((K * N₁) * N₀)
        (fun j => H ((j : ℝ) / (((K * N₁) * N₀ : ℕ) : ℝ), 0)) δ' (Z_row_of 0) := by
      rw [hM_mul0]; simpa [c_grid, hτ0] using hseq_r0
    exact uniform_curve_continuation_eq_of_subdivision4 hadm_end.2.1 hadm_end.2.2.1
      (hH1 0 (by norm_num)) hN₀_pos (Nat.mul_pos hK_pos hN₁_pos)
      hδ₀_pos hδ'_pos hδ'_le_0 hadm₀ hstep₀ hseq₀ hag0₀ hZk₀ hagN₀
      (by rw [hM_mul0]; exact hstep_row 0 (by norm_num))
      hseq_r0'
      (by rw [hM_mul0]; simpa [c_grid, hτ0] using hag0_r0)
      hZk_r0
      (by rw [hM_mul0]; simpa [c_grid, hτ0] using hagM_r0)
  -- Row M (`M = (K * N₀) * N₁`, `τ_row M = 1`)
  obtain ⟨hseq_rM, hag0_rM, hZk_rM, hagM_rM⟩ := hrow_spec M (le_refl M)
  have hτM : τ_row M = 1 := by simp [τ_row, ne_of_gt hM_r_pos]
  have heq_1 : ∀ x ∈ stationaryCylinder4 (euclidBall3 q_end r_end),
      Z_end_row M x = Z_end₁ x := by
    have hseq_rM' : IsChainKillingSeq4 S₀ ((K * N₀) * N₁)
        (fun j => H ((j : ℝ) / (((K * N₀) * N₁ : ℕ) : ℝ), 1)) δ' (Z_row_of M) := by
      simpa [M, c_grid, hτM] using hseq_rM
    exact uniform_curve_continuation_eq_of_subdivision4 hadm_end.2.1 hadm_end.2.2.1
      (hH1 1 (by norm_num)) hN₁_pos (Nat.mul_pos hK_pos hN₀_pos)
      hδ₁_pos hδ'_pos hδ'_le_1 hadm₁ hstep₁ hseq₁ hag0₁ hZk₁ hagN₁
      (hstep_row 1 (by norm_num))
      hseq_rM'
      (by simpa [M, c_grid, hτM] using hag0_rM)
      hZk_rM
      (by simpa [M, c_grid, hτM] using hagM_rM)
  intro x hx
  calc Z_end₀ x = Z_end_row 0 x := (heq_0 x hx).symm
    _ = Z_end_row M x := (hrow_all M (le_refl M) x hx).symm
    _ = Z_end₁ x := heq_1 x hx

/-! ### 3. Radial-fiber continuation on `S₀.Q ≃ exteriorBall3 1` & global exterior Killing field -/

/-- Radial fiber `s ↦ (((1 - s) R_mid + s ‖u‖) / ‖u‖) • u` in `exteriorBall3 1` connecting the
inner collar sphere `{‖v‖ = R_mid}` (`s = 0`) to `u` (`s = 1`). -/
def radialRay3 (R_mid : ℝ) (u : Vec3) (s : ℝ) : Vec3 :=
  (((1 - s) * R_mid + s * euclidNorm3 u) / euclidNorm3 u) • u

private lemma continuous_euclidNorm3 : Continuous euclidNorm3 :=
  Real.continuous_sqrt.comp continuous_euclidNormSq3

private lemma euclidNorm3_gt_one_of_mem_exteriorBall3_one
    {u : Vec3} (hu : u ∈ exteriorBall3 1) : 1 < euclidNorm3 u := by
  have hsq : (1 : ℝ) ^ 2 < euclidNormSq3 u := hu
  rw [← sq_euclidNorm3] at hsq
  have hnn : 0 ≤ euclidNorm3 u := euclidNorm3_nonneg u
  nlinarith

private lemma radialRay3_zero (R_mid : ℝ) (u : Vec3) :
    radialRay3 R_mid u 0 = (R_mid / euclidNorm3 u) • u := by
  unfold radialRay3; ring_nf

private lemma radialRay3_one (R_mid : ℝ) {u : Vec3} (hu : u ∈ exteriorBall3 1) :
    radialRay3 R_mid u 1 = u := by
  have hpos : 0 < euclidNorm3 u := lt_trans zero_lt_one (euclidNorm3_gt_one_of_mem_exteriorBall3_one hu)
  have hne : euclidNorm3 u ≠ 0 := ne_of_gt hpos
  unfold radialRay3
  have hcoeff : ((1 - (1 : ℝ)) * R_mid + 1 * euclidNorm3 u) / euclidNorm3 u = 1 := by
    field_simp [hne]; ring
  rw [hcoeff, one_smul]

private lemma radialRay3_euclidNormSq3_zero {R_mid : ℝ}
    {u : Vec3} (hu : u ∈ exteriorBall3 1) :
    euclidNormSq3 (radialRay3 R_mid u 0) = R_mid ^ 2 := by
  have hpos : 0 < euclidNorm3 u := lt_trans zero_lt_one (euclidNorm3_gt_one_of_mem_exteriorBall3_one hu)
  have hne : euclidNorm3 u ≠ 0 := ne_of_gt hpos
  rw [radialRay3_zero, euclidNormSq3_smul, ← sq_euclidNorm3]
  field_simp [hne]

private lemma radialRay3_mem_exteriorBall3_one
    {R_mid : ℝ} (hR_gt1 : 1 < R_mid) {u : Vec3} (hu : u ∈ exteriorBall3 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    radialRay3 R_mid u s ∈ exteriorBall3 1 := by
  have hu_gt1 : 1 < euclidNorm3 u := euclidNorm3_gt_one_of_mem_exteriorBall3_one hu
  have hu_ne : euclidNorm3 u ≠ 0 := ne_of_gt (lt_trans zero_lt_one hu_gt1)
  have hρ_gt1 : 1 < (1 - s) * R_mid + s * euclidNorm3 u := by
    have h1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have h2 : 0 ≤ s := hs.1
    rcases eq_or_lt_of_le h2 with rfl | hs_pos
    · simpa using hR_gt1
    · have : (1 - s) * 1 ≤ (1 - s) * R_mid := mul_le_mul_of_nonneg_left (le_of_lt hR_gt1) h1
      have : s * 1 < s * euclidNorm3 u := mul_lt_mul_of_pos_left hu_gt1 hs_pos
      linarith
  change (1 : ℝ) ^ 2 < euclidNormSq3 (radialRay3 R_mid u s)
  unfold radialRay3
  rw [euclidNormSq3_smul, ← sq_euclidNorm3]
  have hsq : (((1 - s) * R_mid + s * euclidNorm3 u) / euclidNorm3 u) ^ 2 * euclidNorm3 u ^ 2 =
      ((1 - s) * R_mid + s * euclidNorm3 u) ^ 2 := by
    field_simp [hu_ne]
  rw [hsq]
  nlinarith

private lemma radialRay3_const_of_norm_eq
    {R_mid : ℝ} (hR_pos : 0 < R_mid) {u₀ : Vec3} (hu₀ : euclidNorm3 u₀ = R_mid) (s : ℝ) :
    radialRay3 R_mid u₀ s = u₀ := by
  unfold radialRay3
  rw [hu₀]
  have hne : R_mid ≠ 0 := ne_of_gt hR_pos
  have hcoeff : ((1 - s) * R_mid + s * R_mid) / R_mid = 1 := by field_simp [hne]; ring
  rw [hcoeff, one_smul]

private lemma continuousOn_radialRay3_prod (R_mid : ℝ) :
    ContinuousOn (fun p : ℝ × Vec3 => radialRay3 R_mid p.2 p.1)
      (Set.univ ×ˢ exteriorBall3 1) := by
  unfold radialRay3
  have hnorm_c : ContinuousOn (fun p : ℝ × Vec3 => euclidNorm3 p.2)
      (Set.univ ×ˢ exteriorBall3 1) :=
    (continuous_euclidNorm3.comp continuous_snd).continuousOn
  have hnum_c : ContinuousOn
      (fun p : ℝ × Vec3 => (1 - p.1) * R_mid + p.1 * euclidNorm3 p.2)
      (Set.univ ×ˢ exteriorBall3 1) :=
    ((continuousOn_const.sub continuous_fst.continuousOn).mul continuousOn_const).add
      (continuous_fst.continuousOn.mul hnorm_c)
  have hdiv_c : ContinuousOn
      (fun p : ℝ × Vec3 => ((1 - p.1) * R_mid + p.1 * euclidNorm3 p.2) / euclidNorm3 p.2)
      (Set.univ ×ˢ exteriorBall3 1) :=
    hnum_c.div hnorm_c fun p hp =>
      ne_of_gt (lt_trans zero_lt_one (euclidNorm3_gt_one_of_mem_exteriorBall3_one hp.2))
  exact hdiv_c.smul continuous_snd.continuousOn

private lemma Ψ₃_inv_mem_exteriorBall3_one
    (S₀ : RotatingDegenerateVacuumExterior4) {q : Vec3} (hq : q ∈ S₀.Q) :
    S₀.Ψ₃_inv q ∈ exteriorBall3 1 := by
  rw [S₀.Q_eq_image] at hq
  rcases hq with ⟨u, hu, rfl⟩
  rwa [S₀.Ψ₃_left_inv u (S₀.exteriorBall3_one_sub_r_in hu)]

private lemma continuousOn_Ψ₃_inv4 (S₀ : RotatingDegenerateVacuumExterior4) :
    ContinuousOn S₀.Ψ₃_inv S₀.Ω₃ :=
  continuousOn_pi.mpr fun i => (S₀.Ψ₃_inv_smooth i).continuousOn

private lemma continuousOn_Ψ₃_radial_homotopy4
    (S₀ : RotatingDegenerateVacuumExterior4) {R_mid : ℝ} (hR_mid_gt1 : 1 < R_mid)
    {u₁ u₂ : Vec3}
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) • u₁ + τ • u₂ ∈ exteriorBall3 1) :
    ContinuousOn
      (fun p : ℝ × ℝ => S₀.Ψ₃ (radialRay3 R_mid ((1 - p.2) • u₁ + p.2 • u₂) p.1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  intro p hp
  have hid_R : Continuous (fun τ : ℝ => τ) := continuous_id
  have huseg_c : Continuous (fun τ : ℝ => (1 - τ) • u₁ + τ • u₂) :=
    ((continuous_const.sub hid_R).smul continuous_const).add (hid_R.smul continuous_const)
  have harg_c : Continuous (fun q : ℝ × ℝ => (q.1, (1 - q.2) • u₁ + q.2 • u₂)) :=
    continuous_fst.prodMk (huseg_c.comp continuous_snd)
  have hu_p : (1 - p.2) • u₁ + p.2 • u₂ ∈ exteriorBall3 1 := hseg p.2 hp.2
  have hray_at : ContinuousAt
      (fun r : ℝ × Vec3 => radialRay3 R_mid r.2 r.1)
      (p.1, (1 - p.2) • u₁ + p.2 • u₂) :=
    (continuousOn_radialRay3_prod R_mid).continuousAt
      ((isOpen_univ.prod (isOpen_exteriorBall3 1)).mem_nhds ⟨trivial, hu_p⟩)
  have hΨ_at : ContinuousAt S₀.Ψ₃
      (radialRay3 R_mid ((1 - p.2) • u₁ + p.2 • u₂) p.1) :=
    S₀.continuousOn_Ψ₃.continuousAt
      ((isOpen_exteriorBall3 S₀.r_in).mem_nhds
        (S₀.exteriorBall3_one_sub_r_in
          (radialRay3_mem_exteriorBall3_one hR_mid_gt1 hu_p hp.1)))
  have hcomp1 : ContinuousAt
      ((fun r : ℝ × Vec3 => radialRay3 R_mid r.2 r.1) ∘
        (fun q : ℝ × ℝ => (q.1, (1 - q.2) • u₁ + q.2 • u₂))) p :=
    ContinuousAt.comp (f := fun q : ℝ × ℝ => (q.1, (1 - q.2) • u₁ + q.2 • u₂))
      hray_at harg_c.continuousAt
  have hcomp2 : ContinuousAt
      (S₀.Ψ₃ ∘ ((fun r : ℝ × Vec3 => radialRay3 R_mid r.2 r.1) ∘
        (fun q : ℝ × ℝ => (q.1, (1 - q.2) • u₁ + q.2 • u₂)))) p :=
    ContinuousAt.comp hΨ_at hcomp1
  exact hcomp2.continuousWithinAt

set_option maxHeartbeats 800000 in
/-- **Global Smooth Exterior `[T, Z] = 0` Killing Continuation (`exists_global_exterior_killing_field4`)**:
for any `S₀ : RotatingDegenerateVacuumExterior4` and `G : GlobalErgoregionKillingExtension4 S₀`,
`G.Z` extends unconditionally to a global smooth `T`-commuting Killing vector field `Z_glob` on the
entire exterior spacetime `S₀.exteriorDomain = stationaryCylinder4 S₀.Q` agreeing with `G.Z` on
`stationaryCylinder4 G.W_ext`. -/
theorem exists_global_exterior_killing_field4
    (S₀ : RotatingDegenerateVacuumExterior4)
    (G : GlobalErgoregionKillingExtension4 S₀) :
    ∃ Z_glob : VecField4,
      IsKillingField4 Z_glob S₀.g S₀.exteriorDomain ∧
      (∀ x ∈ S₀.exteriorDomain, lieBracket4 stationaryVec4 Z_glob x = 0) ∧
      (∀ x ∈ stationaryCylinder4 G.W_ext, Z_glob x = G.Z x) := by
  classical
  obtain ⟨R_init, hR_init_gt1, _, hShell_sub⟩ :=
    exists_inner_annulus_sub_collar4 S₀ G.W_col'_open G.horizon_sub_W_col'
  let R_mid : ℝ := (1 + R_init) / 2
  have hR_mid_gt1 : 1 < R_mid := by dsimp [R_mid]; linarith
  have hR_mid_pos : 0 < R_mid := lt_trans zero_lt_one hR_mid_gt1
  have hR_mid_lt : R_mid < R_init := by dsimp [R_mid]; linarith
  have hR_mid_sq_gt1 : 1 < R_mid ^ 2 := by nlinarith
  have hR_mid_sq_lt : R_mid ^ 2 < R_init ^ 2 := by nlinarith
  -- Choose a canonical admissible radius `r_adm q` at every `q ∈ S₀.Q`
  let r_adm : Vec3 → ℝ := fun q =>
    if hq : q ∈ S₀.Q then Classical.choose (exists_admissibleBall3 S₀ G hq) else 1
  have hr_adm_spec : ∀ q ∈ S₀.Q, AdmissibleBall3 S₀ G q (r_adm q) := by
    intro q hq; simp only [r_adm, hq, ↓reduceDIte]
    exact Classical.choose_spec (exists_admissibleBall3 S₀ G hq)
  -- Radial curve `Γ_of q s = S₀.Ψ₃ (radialRay3 R_mid (S₀.Ψ₃_inv q) s)` for each `q ∈ S₀.Q`
  let Γ_of : Vec3 → ℝ → Vec3 := fun q s =>
    S₀.Ψ₃ (radialRay3 R_mid (S₀.Ψ₃_inv q) s)
  have hΓ_props : ∀ q ∈ S₀.Q,
      ContinuousOn (Γ_of q) (Icc (0 : ℝ) 1) ∧
      MapsTo (Γ_of q) (Icc (0 : ℝ) 1) S₀.Q ∧
      Γ_of q 0 ∈ G.W_ext ∧
      Γ_of q 1 = q := by
    intro q hq
    have hu : S₀.Ψ₃_inv q ∈ exteriorBall3 1 := Ψ₃_inv_mem_exteriorBall3_one S₀ hq
    have hray_cont : ContinuousOn (fun s : ℝ => radialRay3 R_mid (S₀.Ψ₃_inv q) s) (Icc (0 : ℝ) 1) :=
      (continuousOn_radialRay3_prod R_mid).comp
        (continuousOn_id.prodMk continuousOn_const)
        (fun s _ => ⟨trivial, hu⟩)
    have hray_ext1 : ∀ s ∈ Icc (0 : ℝ) 1, radialRay3 R_mid (S₀.Ψ₃_inv q) s ∈ exteriorBall3 1 :=
      fun s hs => radialRay3_mem_exteriorBall3_one hR_mid_gt1 hu hs
    have hcont : ContinuousOn (Γ_of q) (Icc (0 : ℝ) 1) :=
      S₀.continuousOn_Ψ₃.comp hray_cont fun s hs =>
        S₀.exteriorBall3_one_sub_r_in (hray_ext1 s hs)
    have hmaps : MapsTo (Γ_of q) (Icc (0 : ℝ) 1) S₀.Q := fun s hs => by
      rw [S₀.Q_eq_image]; exact ⟨_, hray_ext1 s hs, rfl⟩
    have h0_W : Γ_of q 0 ∈ G.W_ext := by
      apply G.collar_sub_ext
      apply hShell_sub
      · rw [radialRay3_euclidNormSq3_zero hu]; exact hR_mid_sq_gt1
      · rw [radialRay3_euclidNormSq3_zero hu]; exact hR_mid_sq_lt
    have h1_eq : Γ_of q 1 = q := by
      dsimp [Γ_of]
      rw [radialRay3_one R_mid hu, S₀.Ψ₃_right_inv q (S₀.Q_sub_Ω₃ hq)]
    exact ⟨hcont, hmaps, h0_W, h1_eq⟩
  -- For every `q ∈ S₀.Q`, choose a uniform curve continuation `Z_loc q` on `euclidBall3 q (r_adm q)`
  have hZ_loc_ex : ∀ q : Vec3, q ∈ S₀.Q →
      ∃ Z_q : VecField4,
        IsUniformCurveContinuation4 S₀ G (Γ_of q) Z_q q (r_adm q) := by
    intro q hq
    obtain ⟨hcont, hmaps, h0_W, h1_eq⟩ := hΓ_props q hq
    have hadm_q := hr_adm_spec q hq
    exact exists_uniform_curve_continuation4 hcont hmaps h0_W hadm_q
      (by rw [h1_eq]; exact mem_euclidBall3_self q hadm_q.2.1)
  let Z_loc : Vec3 → VecField4 := fun q =>
    if hq : q ∈ S₀.Q then Classical.choose (hZ_loc_ex q hq) else 0
  have hZ_loc_spec : ∀ q ∈ S₀.Q,
      IsUniformCurveContinuation4 S₀ G (Γ_of q) (Z_loc q) q (r_adm q) := by
    intro q hq; simp only [Z_loc, hq, ↓reduceDIte]
    exact Classical.choose_spec (hZ_loc_ex q hq)
  -- Local coherence: around every `q₁ ∈ S₀.Q`, there is an open neighborhood `V₁ ⊆ euclidBall3 q₁ (r_adm q₁)`
  -- on which `Z_loc q₂ x = Z_loc q₁ x` for every `q₂ ∈ V₁` and `x ∈ stationaryCylinder4 (euclidBall3 q₂ ρ₂)`
  have hloc_coherent : ∀ q₁ ∈ S₀.Q,
      ∃ V₁ : Set Vec3, IsOpen V₁ ∧ q₁ ∈ V₁ ∧ V₁ ⊆ euclidBall3 q₁ (r_adm q₁) ∧
        ∀ q₂ ∈ V₁, ∀ t : ℝ,
          Z_loc q₂ (spacetimePoint4 t q₂) = Z_loc q₁ (spacetimePoint4 t q₂) := by
    intro q₁ hq₁
    have hadm₁ := hr_adm_spec q₁ hq₁
    let u₁ : Vec3 := S₀.Ψ₃_inv q₁
    have hu₁_ext1 : u₁ ∈ exteriorBall3 1 := Ψ₃_inv_mem_exteriorBall3_one S₀ hq₁
    have hΨ_u₁ : S₀.Ψ₃ u₁ = q₁ := S₀.Ψ₃_right_inv q₁ (S₀.Q_sub_Ω₃ hq₁)
    -- Open set `U_pre = {u ∈ exteriorBall3 1 | S₀.Ψ₃ u ∈ euclidBall3 q₁ (r_adm q₁)}` around `u₁`
    let U_pre : Set Vec3 :=
      {u ∈ exteriorBall3 1 | S₀.Ψ₃ u ∈ euclidBall3 q₁ (r_adm q₁)}
    have hU_pre_open : IsOpen U_pre :=
      (S₀.continuousOn_Ψ₃.mono S₀.exteriorBall3_one_sub_r_in).isOpen_inter_preimage
        (isOpen_exteriorBall3 1) (isOpen_euclidBall3 q₁ (r_adm q₁))
    have hu₁_Upre : u₁ ∈ U_pre :=
      ⟨hu₁_ext1, by rw [hΨ_u₁]; exact mem_euclidBall3_self q₁ hadm₁.2.1⟩
    obtain ⟨ε_u, hε_u_pos, hBε_Upre⟩ := exists_euclidBall3_subset_of_isOpen hU_pre_open hu₁_Upre
    -- Open neighborhood `V₁ = {q ∈ euclidBall3 q₁ (r_adm q₁) | S₀.Ψ₃_inv q ∈ euclidBall3 u₁ ε_u}`
    let V₁ : Set Vec3 :=
      {q ∈ euclidBall3 q₁ (r_adm q₁) | S₀.Ψ₃_inv q ∈ euclidBall3 u₁ ε_u}
    have hB₁_sub_Ω : euclidBall3 q₁ (r_adm q₁) ⊆ S₀.Ω₃ := hadm₁.2.2.1.trans S₀.Q_sub_Ω₃
    have hV₁_open : IsOpen V₁ :=
      ((continuousOn_Ψ₃_inv4 S₀).mono hB₁_sub_Ω).isOpen_inter_preimage
        (isOpen_euclidBall3 q₁ (r_adm q₁)) (isOpen_euclidBall3 u₁ ε_u)
    have hq₁_V₁ : q₁ ∈ V₁ :=
      ⟨mem_euclidBall3_self q₁ hadm₁.2.1, mem_euclidBall3_self u₁ hε_u_pos⟩
    refine ⟨V₁, hV₁_open, hq₁_V₁, Set.inter_subset_left, ?_⟩
    intro q₂ ⟨hq₂_B₁, hu₂_Bε⟩ t
    have hq₂_Q : q₂ ∈ S₀.Q := hadm₁.2.2.1 hq₂_B₁
    have hadm₂ := hr_adm_spec q₂ hq₂_Q
    let u₂ : Vec3 := S₀.Ψ₃_inv q₂
    -- Straight-line homotopy `u_seg τ = (1 - τ) • u₁ + τ • u₂` in convex `euclidBall3 u₁ ε_u`
    let u_seg : ℝ → Vec3 := fun τ => (1 - τ) • u₁ + τ • u₂
    have hu_seg_Bε : ∀ τ ∈ Icc (0 : ℝ) 1, u_seg τ ∈ euclidBall3 u₁ ε_u := fun τ hτ =>
      convex_euclidBall3 u₁ hε_u_pos (mem_euclidBall3_self u₁ hε_u_pos) hu₂_Bε
        (sub_nonneg.mpr hτ.2) hτ.1 (by ring)
    let H : ℝ × ℝ → Vec3 := fun p => S₀.Ψ₃ (radialRay3 R_mid (u_seg p.2) p.1)
    have hray_H_ext1 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        radialRay3 R_mid (u_seg p.2) p.1 ∈ exteriorBall3 1 :=
      fun p hp => radialRay3_mem_exteriorBall3_one hR_mid_gt1
        (hBε_Upre (hu_seg_Bε p.2 hp.2)).1 hp.1
    have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      continuousOn_Ψ₃_radial_homotopy4 S₀ hR_mid_gt1
        (fun τ hτ => (hBε_Upre (hu_seg_Bε τ hτ)).1)
    have hH_maps : MapsTo H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) S₀.Q := fun p hp => by
      rw [S₀.Q_eq_image]; exact ⟨_, hray_H_ext1 p hp, rfl⟩
    have hH0 : ∀ τ ∈ Icc (0 : ℝ) 1, H (0, τ) ∈ G.W_ext := by
      intro τ hτ
      have huτ : u_seg τ ∈ exteriorBall3 1 := (hBε_Upre (hu_seg_Bε τ hτ)).1
      apply G.collar_sub_ext
      apply hShell_sub
      · rw [radialRay3_euclidNormSq3_zero huτ]; exact hR_mid_sq_gt1
      · rw [radialRay3_euclidNormSq3_zero huτ]; exact hR_mid_sq_lt
    have hH1 : ∀ τ ∈ Icc (0 : ℝ) 1, H (1, τ) ∈ euclidBall3 q₁ (r_adm q₁) := by
      intro τ hτ
      have huτ_Bε : u_seg τ ∈ euclidBall3 u₁ ε_u := hu_seg_Bε τ hτ
      dsimp [H]
      rw [radialRay3_one R_mid (hBε_Upre huτ_Bε).1]
      exact (hBε_Upre huτ_Bε).2
    have hH_τ0 : (fun s => H (s, 0)) = Γ_of q₁ := by
      ext s; dsimp [H, Γ_of, u_seg, u₁]; simp
    have hH_τ1 : (fun s => H (s, 1)) = Γ_of q₂ := by
      ext s; dsimp [H, Γ_of, u_seg, u₂]; simp
    -- Continue `Γ_of q₂` into `euclidBall3 q₁ (r_adm q₁)` and compare with `Z_loc q₁`
    obtain ⟨hΓ2_c, hΓ2_m, hΓ2_0, hΓ2_1⟩ := hΓ_props q₂ hq₂_Q
    obtain ⟨Z_end₁, hcont_end₁⟩ :=
      exists_uniform_curve_continuation4 hΓ2_c hΓ2_m hΓ2_0 hadm₁ (by rw [hΓ2_1]; exact hq₂_B₁)
    have hZ1_eq_end1 : ∀ x ∈ stationaryCylinder4 (euclidBall3 q₁ (r_adm q₁)),
        Z_loc q₁ x = Z_end₁ x :=
      uniform_curve_continuation_eq_of_homotopy4 hH_cont hH_maps hH0 hadm₁ hH1
        (by rw [hH_τ0]; exact hZ_loc_spec q₁ hq₁)
        (by rw [hH_τ1]; exact hcont_end₁)
    -- Compare `Z_end₁` and `Z_loc q₂` on a small subball `euclidBall3 q₂ ρ₂ ⊆ B₁ ∩ B₂`
    obtain ⟨ρ₂, hρ₂_pos, hBρ₂_sub⟩ := exists_euclidBall3_subset_of_isOpen
      ((isOpen_euclidBall3 q₁ (r_adm q₁)).inter (isOpen_euclidBall3 q₂ (r_adm q₂)))
      ⟨hq₂_B₁, mem_euclidBall3_self q₂ hadm₂.2.1⟩
    have hBρ₂_1 : euclidBall3 q₂ ρ₂ ⊆ euclidBall3 q₁ (r_adm q₁) := fun q hq => (hBρ₂_sub hq).1
    have hBρ₂_2 : euclidBall3 q₂ ρ₂ ⊆ euclidBall3 q₂ (r_adm q₂) := fun q hq => (hBρ₂_sub hq).2
    have hadm_ρ₂ : AdmissibleBall3 S₀ G q₂ ρ₂ := admissibleBall3_of_subset hadm₂ hρ₂_pos hBρ₂_2
    let H_const : ℝ × ℝ → Vec3 := fun p => Γ_of q₂ p.1
    have hHc_cont : ContinuousOn H_const (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      hΓ2_c.comp continuous_fst.continuousOn fun _ hp => hp.1
    have hHc_maps : MapsTo H_const (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) S₀.Q :=
      fun _ hp => hΓ2_m hp.1
    have hEnd1_eq_Z2 : ∀ x ∈ stationaryCylinder4 (euclidBall3 q₂ ρ₂),
        Z_end₁ x = Z_loc q₂ x :=
      uniform_curve_continuation_eq_of_homotopy4 hHc_cont hHc_maps
        (fun _ _ => hΓ2_0) hadm_ρ₂
        (fun _ _ => by dsimp [H_const]; rw [hΓ2_1]; exact mem_euclidBall3_self q₂ hρ₂_pos)
        (hcont_end₁.mono_end hBρ₂_1)
        ((hZ_loc_spec q₂ hq₂_Q).mono_end hBρ₂_2)
    have hpt_ρ₂ : spacetimePoint4 t q₂ ∈ stationaryCylinder4 (euclidBall3 q₂ ρ₂) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ t q₂).mpr (mem_euclidBall3_self q₂ hρ₂_pos)
    have hpt_B₁ : spacetimePoint4 t q₂ ∈ stationaryCylinder4 (euclidBall3 q₁ (r_adm q₁)) :=
      (mem_stationaryCylinder4_spacetimePoint4 _ t q₂).mpr hq₂_B₁
    exact (hEnd1_eq_Z2 _ hpt_ρ₂).symm.trans (hZ1_eq_end1 _ hpt_B₁).symm
  -- Assemble the global vector field `Z_glob x := Z_loc (spatialProj4 x) x`
  let Z_glob : VecField4 := fun x => Z_loc (spatialProj4 x) x
  have hZ_glob_local_eq : ∀ q₁ ∈ S₀.Q,
      ∃ V₁ : Set Vec3, IsOpen V₁ ∧ q₁ ∈ V₁ ∧ V₁ ⊆ euclidBall3 q₁ (r_adm q₁) ∧
        ∀ y ∈ stationaryCylinder4 V₁, Z_glob y = Z_loc q₁ y := by
    intro q₁ hq₁
    obtain ⟨V₁, hV₁_open, hq₁_V₁, hV₁_sub, hcoh⟩ := hloc_coherent q₁ hq₁
    refine ⟨V₁, hV₁_open, hq₁_V₁, hV₁_sub, fun y hy => ?_⟩
    let q₂ := spatialProj4 y
    have hq₂_V₁ : q₂ ∈ V₁ := hy
    dsimp [Z_glob]
    conv_lhs => rw [← spacetimePoint4_eta y]
    conv_rhs => rw [← spacetimePoint4_eta y]
    exact hcoh q₂ hq₂_V₁ (y 0)
  have hZ_glob_cd : ∀ μ : Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => Z_glob x μ) S₀.exteriorDomain := by
    intro μ x hx
    let q₁ := spatialProj4 x
    have hq₁ : q₁ ∈ S₀.Q := hx
    obtain ⟨V₁, hV₁_open, hq₁_V₁, hV₁_sub, heq_V₁⟩ := hZ_glob_local_eq q₁ hq₁
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hZ₁_k, _, _⟩ := hZ_loc_spec q₁ hq₁
    have hUV₁_open : IsOpen (stationaryCylinder4 V₁) := isOpen_stationaryCylinder4 hV₁_open
    have hx_UV₁ : x ∈ stationaryCylinder4 V₁ := hq₁_V₁
    have hx_B₁ : x ∈ stationaryCylinder4 (euclidBall3 q₁ (r_adm q₁)) := hV₁_sub hq₁_V₁
    have hca : ContDiffAt ℝ (⊤ : ℕ∞) (fun y => Z_loc q₁ y μ) x :=
      (hZ₁_k.smooth μ).contDiffAt
        ((isOpen_stationaryCylinder4 (isOpen_euclidBall3 q₁ (r_adm q₁))).mem_nhds hx_B₁)
    have hev : (fun y => Z_glob y μ) =ᶠ[𝓝 x] (fun y => Z_loc q₁ y μ) := by
      filter_upwards [hUV₁_open.mem_nhds hx_UV₁] with y hy
      exact congr_fun (heq_V₁ y hy) μ
    exact (hca.congr_of_eventuallyEq hev).contDiffWithinAt
  have hZ_glob_kill : IsKillingField4 Z_glob S₀.g S₀.exteriorDomain := by
    refine ⟨hZ_glob_cd, fun x hx u v => ?_⟩
    let q₁ := spatialProj4 x
    have hq₁ : q₁ ∈ S₀.Q := hx
    obtain ⟨V₁, hV₁_open, hq₁_V₁, hV₁_sub, heq_V₁⟩ := hZ_glob_local_eq q₁ hq₁
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hZ₁_k, _, _⟩ := hZ_loc_spec q₁ hq₁
    have hUV₁_open : IsOpen (stationaryCylinder4 V₁) := isOpen_stationaryCylinder4 hV₁_open
    have hev : Z_glob =ᶠ[𝓝 x] Z_loc q₁ := by
      filter_upwards [hUV₁_open.mem_nhds hq₁_V₁] with y hy
      exact heq_V₁ y hy
    have hlie_eq : lieDerivMetric4 Z_glob S₀.g x u v =
        lieDerivMetric4 (Z_loc q₁) S₀.g x u v := by
      unfold lieDerivMetric4
      have hp : ∀ a ρ : Fin 4,
          pderiv4 a (fun y => Z_glob y ρ) x = pderiv4 a (fun y => Z_loc q₁ y ρ) x :=
        fun a ρ => pderiv4_eq_of_eventuallyEq (hev.mono fun y hy => congr_fun hy ρ) a
      have hZ_e : ∀ ρ : Fin 4, Z_glob x ρ = Z_loc q₁ x ρ :=
        fun ρ => congr_fun hev.self_of_nhds ρ
      have h1 : (∑ ρ : Fin 4, Z_glob x ρ * pderiv4 ρ (fun w => S₀.g w u v) x) =
          ∑ ρ : Fin 4, Z_loc q₁ x ρ * pderiv4 ρ (fun w => S₀.g w u v) x :=
        Finset.sum_congr rfl fun ρ _ => by rw [hZ_e ρ]
      have h2 : (∑ ρ : Fin 4, S₀.g x ρ v * pderiv4 u (fun y => Z_glob y ρ) x) =
          ∑ ρ : Fin 4, S₀.g x ρ v * pderiv4 u (fun y => Z_loc q₁ y ρ) x :=
        Finset.sum_congr rfl fun ρ _ => by rw [hp u ρ]
      have h3 : (∑ ρ : Fin 4, S₀.g x u ρ * pderiv4 v (fun y => Z_glob y ρ) x) =
          ∑ ρ : Fin 4, S₀.g x u ρ * pderiv4 v (fun y => Z_loc q₁ y ρ) x :=
        Finset.sum_congr rfl fun ρ _ => by rw [hp v ρ]
      rw [h1, h2, h3]
    rw [hlie_eq]
    exact hZ₁_k.killing x (hV₁_sub hq₁_V₁) u v
  have hZ_glob_comm : ∀ x ∈ S₀.exteriorDomain, lieBracket4 stationaryVec4 Z_glob x = 0 := by
    intro x hx
    let q₁ := spatialProj4 x
    have hq₁ : q₁ ∈ S₀.Q := hx
    obtain ⟨V₁, hV₁_open, hq₁_V₁, hV₁_sub, heq_V₁⟩ := hZ_glob_local_eq q₁ hq₁
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hZ₁_c, _⟩ := hZ_loc_spec q₁ hq₁
    have hUV₁_open : IsOpen (stationaryCylinder4 V₁) := isOpen_stationaryCylinder4 hV₁_open
    have hev : Z_glob =ᶠ[𝓝 x] Z_loc q₁ := by
      filter_upwards [hUV₁_open.mem_nhds hq₁_V₁] with y hy
      exact heq_V₁ y hy
    ext μ
    rw [lieBracket4_stationaryVec4_eq_pderiv4_zero,
        pderiv4_eq_of_eventuallyEq (hev.mono fun y hy => congr_fun hy μ) 0,
        ← lieBracket4_stationaryVec4_eq_pderiv4_zero,
        congr_fun (hZ₁_c x (hV₁_sub hq₁_V₁)) μ]
  -- Agreement `Z_glob = G.Z` on connected `stationaryCylinder4 G.W_ext`
  let u₀ : Vec3 := ![R_mid, 0, 0]
  have hu₀_sq : euclidNormSq3 u₀ = R_mid ^ 2 := by
    unfold euclidNormSq3
    simp [u₀, Fin.sum_univ_three]
  have hu₀_norm : euclidNorm3 u₀ = R_mid := by
    unfold euclidNorm3; rw [hu₀_sq, Real.sqrt_sq (le_of_lt hR_mid_pos)]
  have hu₀_ext1 : u₀ ∈ exteriorBall3 1 := by
    change (1 : ℝ) ^ 2 < euclidNormSq3 u₀; rw [hu₀_sq]; linarith
  let q₀ : Vec3 := S₀.Ψ₃ u₀
  have hq₀_col : q₀ ∈ G.W_col' ∩ S₀.Q :=
    hShell_sub u₀ (by rw [hu₀_sq]; exact hR_mid_sq_gt1) (by rw [hu₀_sq]; exact hR_mid_sq_lt)
  have hq₀_W : q₀ ∈ G.W_ext := G.collar_sub_ext hq₀_col
  have hq₀_Q : q₀ ∈ S₀.Q := hq₀_col.2
  have hΨinv_q₀ : S₀.Ψ₃_inv q₀ = u₀ :=
    S₀.Ψ₃_left_inv u₀ (S₀.exteriorBall3_one_sub_r_in hu₀_ext1)
  have hΓ_q₀_const : Γ_of q₀ = fun _ => q₀ := by
    ext s; dsimp [Γ_of]; rw [hΨinv_q₀, radialRay3_const_of_norm_eq hR_mid_pos hu₀_norm s]
  obtain ⟨V₀, hV₀_open, hq₀_V₀, hV₀_sub, heq_V₀⟩ := hZ_glob_local_eq q₀ hq₀_Q
  obtain ⟨ρ₀, hρ₀_pos, hBρ₀_sub⟩ := exists_euclidBall3_subset_of_isOpen
    (hV₀_open.inter G.W_ext_open) ⟨hq₀_V₀, hq₀_W⟩
  have hBρ₀_V₀ : euclidBall3 q₀ ρ₀ ⊆ V₀ := fun q hq => (hBρ₀_sub hq).1
  have hBρ₀_W : euclidBall3 q₀ ρ₀ ⊆ G.W_ext := fun q hq => (hBρ₀_sub hq).2
  have hBρ₀_B₀ : euclidBall3 q₀ ρ₀ ⊆ euclidBall3 q₀ (r_adm q₀) := hBρ₀_V₀.trans hV₀_sub
  have hadm_ρ₀ : AdmissibleBall3 S₀ G q₀ ρ₀ :=
    admissibleBall3_of_subset (hr_adm_spec q₀ hq₀_Q) hρ₀_pos hBρ₀_B₀
  have hcont_GZ : IsUniformCurveContinuation4 S₀ G (Γ_of q₀) G.Z q₀ ρ₀ := by
    rw [hΓ_q₀_const]
    exact uniform_curve_continuation_const4 hadm_ρ₀ hBρ₀_W
  have hcont_Z0 : IsUniformCurveContinuation4 S₀ G (Γ_of q₀) (Z_loc q₀) q₀ ρ₀ :=
    (hZ_loc_spec q₀ hq₀_Q).mono_end hBρ₀_B₀
  have hZ0_eq_GZ : ∀ x ∈ stationaryCylinder4 (euclidBall3 q₀ ρ₀),
      Z_loc q₀ x = G.Z x :=
    uniform_curve_continuation_eq_of_homotopy4
      (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ => q₀) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
      (fun _ _ => hq₀_Q)
      (fun _ _ => hq₀_W)
      hadm_ρ₀
      (fun _ _ => mem_euclidBall3_self q₀ hρ₀_pos)
      (by rw [← hΓ_q₀_const]; exact hcont_Z0)
      (by rw [← hΓ_q₀_const]; exact hcont_GZ)
  have hcyl_W_E : stationaryCylinder4 G.W_ext ⊆ S₀.exteriorDomain :=
    stationaryCylinder4_mono G.W_ext_sub_Q
  have hZ_glob_agree_W : ∀ x ∈ stationaryCylinder4 G.W_ext, Z_glob x = G.Z x :=
    killing_eq_on_connected_cyl_of_agree_on_open4 S₀
      G.W_ext_open G.W_ext_connected (G.W_ext_sub_Q.trans S₀.Q_sub_Ω₃)
      (isOpen_euclidBall3 q₀ ρ₀) ⟨q₀, mem_euclidBall3_self q₀ hρ₀_pos⟩ hBρ₀_W
      ⟨fun μ => (hZ_glob_kill.smooth μ).mono hcyl_W_E,
       fun x hx u v => hZ_glob_kill.killing x (hcyl_W_E hx) u v⟩
      G.periodic_flow.killing
      (fun x hx => (heq_V₀ x (hBρ₀_V₀ hx)).trans (hZ0_eq_GZ x hx))
  exact ⟨Z_glob, hZ_glob_kill, hZ_glob_comm, hZ_glob_agree_W⟩

/-! ### 4. Stage I Main Theorem: Global Smooth (`C^∞`) Exterior Axisymmetry -/

/-- **Stage I Main Theorem — Global Smooth (`C^∞`) Exterior Rotational Symmetry
(`exists_global_smooth_exterior_axisymmetry4`)**:
every smooth (`C^∞`, without real analyticity) four-dimensional asymptotically flat rotating
degenerate (`κ = 0`) stationary pure-vacuum black hole exterior
`S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4` admits a global smooth effective
`2π`-periodic rotational Killing flow `(Z, Φ)` across the entire exterior domain
`E = ℝ × S.toExterior.Q`, extending the horizon-collar rotational generator `S.toExterior.Z_col`,
satisfying Papapetrou–Carter circularity globally on `E`, having nonempty symmetry axis
`{Z = 0} ⊆ {g(T, T) < 0}`, and satisfying `g(Z, Z) > 0` and `W[T, Z] > 0` everywhere off the axis. -/
theorem exists_global_smooth_exterior_axisymmetry4
    (S : AsymptoticallyFlatRotatingDegenerateVacuumExterior4) :
    Nonempty (GlobalSmoothExteriorAxisymmetry4 S) := by
  let S₀ := S.toExterior
  obtain ⟨P⟩ := exists_degenerate_collar_convexity_package S₀
  obtain ⟨G⟩ := ergoregion_killing_extension_of_collar_package S₀ P
  obtain ⟨Z_glob, hZ_glob_kill, hZ_glob_comm, hZ_glob_agree_W⟩ :=
    exists_global_exterior_killing_field4 S₀ G
  -- Deduce `Z_glob = S₀.Z_col` across connected `stationaryCylinder4 P.C_plus`
  obtain ⟨R_sh, hR_sh_gt1, _, hShell_both⟩ :=
    exists_inner_annulus_sub_collar4 S₀
      (P.W_col'_open.inter G.W_col'_open)
      (Set.subset_inter P.horizon_sub_W_col' G.horizon_sub_W_col')
  let R_m : ℝ := (1 + R_sh) / 2
  have hR_m_sq_gt1 : 1 < R_m ^ 2 := by
    have : 1 < R_m := by dsimp [R_m]; linarith
    nlinarith
  have hR_m_sq_lt : R_m ^ 2 < R_sh ^ 2 := by
    have h0 : 0 < R_m := by dsimp [R_m]; linarith
    have hlt : R_m < R_sh := by dsimp [R_m]; linarith
    nlinarith
  let u_sh : Vec3 := ![R_m, 0, 0]
  have hu_sh_sq : euclidNormSq3 u_sh = R_m ^ 2 := by
    unfold euclidNormSq3; simp [u_sh, Fin.sum_univ_three]
  have hq_sh_mem : S₀.Ψ₃ u_sh ∈ (P.W_col' ∩ G.W_col') ∩ S₀.Q :=
    hShell_both u_sh (by rw [hu_sh_sq]; exact hR_m_sq_gt1) (by rw [hu_sh_sq]; exact hR_m_sq_lt)
  let V_ov : Set Vec3 := P.C_plus ∩ (G.W_col' ∩ S₀.Q)
  have hV_ov_open : IsOpen V_ov :=
    P.C_plus_open.inter (G.W_col'_open.inter S₀.isOpen_Q)
  have hq_sh_Cp : S₀.Ψ₃ u_sh ∈ P.C_plus := by
    rw [← P.collar_ext_eq]; exact ⟨hq_sh_mem.1.1, hq_sh_mem.2⟩
  have hV_ov_ne : V_ov.Nonempty :=
    ⟨S₀.Ψ₃ u_sh, hq_sh_Cp, hq_sh_mem.1.2, hq_sh_mem.2⟩
  have hcyl_Cp_E : stationaryCylinder4 P.C_plus ⊆ S₀.exteriorDomain :=
    stationaryCylinder4_mono P.C_plus_sub_Q
  have hZ_glob_agree_Cp : ∀ x ∈ stationaryCylinder4 P.C_plus, Z_glob x = S₀.Z_col x :=
    killing_eq_on_connected_cyl_of_agree_on_open4 S₀
      P.C_plus_open P.C_plus_connected (P.C_plus_sub_Q.trans S₀.Q_sub_Ω₃)
      hV_ov_open hV_ov_ne Set.inter_subset_left
      ⟨fun μ => (hZ_glob_kill.smooth μ).mono hcyl_Cp_E,
       fun x hx u v => hZ_glob_kill.killing x (hcyl_Cp_E hx) u v⟩
      P.periodic_C_plus_flow.killing
      (fun x hx =>
        (hZ_glob_agree_W x (G.collar_sub_ext hx.2)).trans (G.agrees_on_collar x hx.2))
  -- Integrate `Z_glob` to a global `2π`-periodic Killing flow `Φ_glob` and package Stage I
  obtain ⟨Φ_glob, hflow_glob, _⟩ :=
    exists_outer_periodic_killing_flow4 S G hZ_glob_kill hZ_glob_comm hZ_glob_agree_W
  exact ⟨globalSmoothExteriorAxisymmetry_of_global_periodic_flow S P hflow_glob hZ_glob_agree_Cp⟩

end TruthMines.Results.SmoothExtremalKerrUniqueness.Internal
