module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.DegenerateHorizonBoundary
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.NondegenerateHorizonBoundary
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Horizon Boundary Package, Disjointness from `S.exterior`, and Boundary Surjectivity

Unifies the degenerate (`S.κ = 0`, `DegenerateHorizonBoundary`) and nondegenerate (`0 < S.κ`,
`NondegenerateHorizonBoundary`) horizon boundary theorems into a single `RawHorizonBoundaryData`
package, proves that the Weyl horizon image `{0} × [x_min, x_max]` is disjoint from
`orbitMapRaw raw '' S.exterior`, proves compactness of `S.slice \ (S.endChart '' endDomain R)`
for every `R > S.R_end`, and deduces surjectivity of `orbitMapRaw raw` onto the entire open
axis complement `{0} × ((-∞, x_min) ∪ (x_max, +∞))`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Matrix Set Topology
open scoped ContDiff Manifold Matrix Real
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## 1. Horizon Disjointness from `S.exterior` -/

theorem projSlice_regular (S : SmoothVacuumBlackHoleExterior) {p : S.M}
    (hp : p ∈ regularExterior S) : projSlice S p ∈ regularExterior S := by
  unfold projSlice
  rw [dite_eq_left_of_eq_true (eq_true hp.1)]
  exact regularExterior_station S _ hp

/-- Any horizon limit point `(0, x_H)` of `S.horizonEmb q` from `S.exterior` cannot equal
`orbitMapRaw raw p` for any exterior point `p ∈ S.exterior`. -/
theorem horizon_disjoint_exterior_of_limit {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (raw : RawGlobalWeylDiffeo S c1)
    {p : S.M} (hp : p ∈ S.exterior) {q : S.H} {x_H : ℝ}
    (hlim : Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, x_H))) :
    orbitMapRaw raw p ≠ (0, x_H) := by
  intro heq
  obtain ⟨U_p, V_H, hUp_open, hVH_open, hp_Up, hq_VH, _, hdisj, hUp_inv⟩ :=
    exists_disjoint_invariant_nhds_horizon S hp q
  obtain ⟨ρ, hρ_pos, hρ⟩ := orbitMapRaw_open_image_pos raw hp hUp_open hp_Up
  have hmem_nhd : orbitMapRaw raw ⁻¹' Metric.ball (0, x_H) (ρ / 2) ∈
      nhdsWithin (S.horizonEmb q) S.exterior :=
    hlim (Metric.ball_mem_nhds (0, x_H) (half_pos hρ_pos))
  rw [mem_nhdsWithin] at hmem_nhd
  obtain ⟨W_H, hWH_open, hq_WH, hWH_sub⟩ := hmem_nhd
  let V' : Set S.M := V_H ∩ W_H
  have hV'_open : IsOpen V' := hVH_open.inter hWH_open
  have hq_V' : S.horizonEmb q ∈ V' := ⟨hq_VH, hq_WH⟩
  have hcol_cont : Continuous (fun t : ℝ => S.sliceCollar.map (t, q)) :=
    S.sliceCollar.embedded.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hcol0 : S.sliceCollar.map ((0 : ℝ), q) = S.horizonEmb q := S.sliceCollar_zero q
  have hcol_nhd : (fun t : ℝ => S.sliceCollar.map (t, q)) ⁻¹' V' ∈ 𝓝 (0 : ℝ) :=
    hcol_cont.continuousAt.preimage_mem_nhds (by rw [hcol0]; exact hV'_open.mem_nhds hq_V')
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hcol_nhd
  let z₀ : S.M := S.sliceCollar.map (δ / 2, q)
  have hz₀_V' : z₀ ∈ V' := hδ_sub (by
    show dist (δ / 2) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos)
  have hz₀_sl : z₀ ∈ S.slice := (S.sliceCollar_mem_slice_iff (δ / 2) q).mpr (half_pos hδ_pos).le
  have hz₀_ext : z₀ ∈ S.exterior := S.sliceCollar_pos_mem_exterior (δ / 2) q (half_pos hδ_pos)
  let V'' : Set S.M := S.exterior ∩ projSlice S ⁻¹' V'
  have hV''_open : IsOpen V'' :=
    (projSlice_continuousOn S).isOpen_inter_preimage (isOpen_exterior S) hV'_open
  have hz₀_V'' : z₀ ∈ V'' := ⟨hz₀_ext, by show projSlice S z₀ ∈ V'; rwa [projSlice_of_mem_slice S hz₀_sl hz₀_ext]⟩
  have hdense : z₀ ∈ closure (regularExterior S) := regularExterior_dense_in_exterior raw hz₀_ext
  obtain ⟨r_reg, hr_V'', hr_reg⟩ := mem_closure_iff.mp hdense V'' hV''_open hz₀_V''
  let r₂ : S.M := projSlice S r_reg
  have hr₂_sl : r₂ ∈ S.slice := (projSlice_mem_slice S hr_reg.1).1
  have hr₂_ext : r₂ ∈ S.exterior := (projSlice_mem_slice S hr_reg.1).2
  have hr₂_V' : r₂ ∈ V' := hr_V''.2
  have hr₂_reg : r₂ ∈ regularExterior S := projSlice_regular S hr_reg
  let w : Plane := orbitMapRaw raw r₂
  have hw_pos : 0 < w.1 := (orbitMapRaw_pos_iff raw hr₂_ext).mpr hr₂_reg
  have hw_dist : dist w (orbitMapRaw raw p) < ρ := by
    rw [heq]
    have hlt : dist w (0, x_H) < ρ / 2 := hWH_sub ⟨hr₂_V'.2, hr₂_ext⟩
    linarith
  obtain ⟨r₁, ⟨hr₁_Up, hr₁_reg⟩, hr₁_eq⟩ := hρ w hw_pos hw_dist
  have hwb₂ : (weylMapB raw.nhc (c1.proj r₂)).1 = w := (orbitMapRaw_eq_on_regular raw hr₂_reg).symm
  have hproj_eq : c1.proj r₁ = c1.proj r₂ := by
    have h1 := raw.weylInv_left (c1.proj r₁)
    have h2 := raw.weylInv_left (c1.proj r₂)
    dsimp only at hr₁_eq
    rw [hr₁_eq] at h1
    rw [hwb₂] at h2
    exact h1.symm.trans h2
  obtain ⟨s, θ₁, θ₂, horb⟩ := (c1.proj_fiber_eq r₁ hr₁_reg r₂ hr₂_reg).mp hproj_eq
  have hr₂_Up : r₂ ∈ U_p := horb ▸ hUp_inv s θ₁ θ₂ r₁ hr₁_Up
  exact Set.disjoint_left.mp hdisj hr₂_Up ⟨hr₂_sl, hr₂_V'.1⟩

/-- If `gramRaw raw` has a `RodFactorization` along the horizon generator `![1, S.Ω₁, S.Ω₂]` at `x`,
then `(0, x)` cannot equal `orbitMapRaw raw p` for any `p ∈ S.exterior` (since any exterior point
at `y = 0` has a nonzero purely angular kernel vector `![0, c₀, c₁]`). -/
theorem rodFactorization_horizon_disjoint_exterior {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (raw : RawGlobalWeylDiffeo S c1) {x : ℝ}
    (hfac : WeylMap.RodFactorization (gramRaw raw) ![1, S.Ω₁, S.Ω₂] x)
    {p : S.M} (hp : p ∈ S.exterior) :
    orbitMapRaw raw p ≠ (0, x) := by
  intro horb
  have hnotreg : p ∉ regularExterior S := by
    intro hreg
    have hpos := (orbitMapRaw_pos_iff raw hp).mpr hreg
    rw [horb] at hpos
    exact lt_irrefl (0 : ℝ) hpos
  have hdep : ¬ (∀ c : Fin 2 → ℝ, c 0 • S.Φ₁ p + c 1 • S.Φ₂ p = 0 → c = 0) :=
    fun h => hnotreg ⟨hp, h⟩
  push Not at hdep
  obtain ⟨c, hc_lin, hc_ne⟩ := hdep
  let v : Vec := ![0, c 0, c 1]
  have hGv : S.killingGram p *ᵥ v = 0 := by
    ext i
    have h1 : (S.killingGram p *ᵥ v) i =
        S.killingGram p i 1 * c 0 + S.killingGram p i 2 * c 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, v]
    have h2 : S.killingGram p i 1 * c 0 + S.killingGram p i 2 * c 1 =
        S.g.form p (killingVec S i p) (c 0 • S.Φ₁ p + c 1 • S.Φ₂ p) := by
      simp [map_add, map_smul, smul_eq_mul, killingGram_apply, killingVec]
      ring
    rw [h1, h2, hc_lin, map_zero]; rfl
  have hraw_v : gramRaw raw (0, x) *ᵥ v = 0 := by
    rw [← horb, gramRaw_eq_killingGram_exterior raw hp]
    exact hGv
  obtain ⟨B, _, hB_det, hB_eq⟩ := hfac.exists_factor
  have hG0 : gramRaw raw (0, x) = B (0, x) * (1 - WeylMap.rodProj ![1, S.Ω₁, S.Ω₂]) := by
    simpa [WeylMap.rodDiag] using hB_eq.self_of_nhds
  rw [hG0, ← Matrix.mulVec_mulVec] at hraw_v
  have hunit : IsUnit (B (0, x)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hB_det)
  have hsub : (1 - WeylMap.rodProj ![1, S.Ω₁, S.Ω₂]) *ᵥ v = 0 :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit (by simpa [Matrix.mulVec_zero] using hraw_v)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
  have hv_eq : v = (dualVector ![1, S.Ω₁, S.Ω₂] ⬝ᵥ v) • ![1, S.Ω₁, S.Ω₂] := by
    simpa only [WeylMap.rodProj, Matrix.vecMulVec_mulVec, op_smul_eq_smul] using hsub
  have ht0 : dualVector ![1, S.Ω₁, S.Ω₂] ⬝ᵥ v = 0 := by
    have h0 := congrFun hv_eq 0
    simpa [v] using h0.symm
  rw [ht0, zero_smul] at hv_eq
  apply hc_ne
  ext a
  fin_cases a
  · exact congrFun hv_eq 1
  · exact congrFun hv_eq 2

/-! ## 2. Unified Raw Horizon Boundary Data -/

/-- Unified raw horizon boundary package covering both degenerate (`S.κ = 0`, `x_min = x_max`)
and nondegenerate (`0 < S.κ`, `x_min < x_max`) black holes. -/
structure RawHorizonBoundaryData {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) where
  x_min : ℝ
  x_max : ℝ
  x_min_le : x_min ≤ x_max
  degenerate_iff : x_min = x_max ↔ S.κ = 0
  horizon_limit : ∀ q : S.H, ∃ x_H ∈ Icc x_min x_max,
    Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, x_H))
  horizon_disjoint_exterior : ∀ p ∈ S.exterior, ∀ x ∈ Icc x_min x_max,
    orbitMapRaw raw p ≠ (0, x)
  open_horizon_rod : ∀ x ∈ Ioo x_min x_max,
    WeylMap.RodFactorization (gramRaw raw) ![1, S.Ω₁, S.Ω₂] x
  poles_branch :
    let hm := c1.horizonMeridian
    ((∀ q : S.H, hm.s q = 0 →
        Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, x_min))) ∧
      (∀ q : S.H, hm.s q = hm.L_H →
        Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, x_max))) ∧
      Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ 0))).2)
        (𝓝[>] 0) (End.left.germ x_min) ∧
      Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ hm.L_H))).2)
        (𝓝[>] 0) (End.right.germ x_max) ∧
      (0 < S.κ → gramRaw raw (0, x_min) = S.killingGram (S.horizonEmb (hm.γ 0))) ∧
      (0 < S.κ → gramRaw raw (0, x_max) = S.killingGram (S.horizonEmb (hm.γ hm.L_H))) ∧
      (∀ η > 0, ∃ pL pR : S.M,
        pL ∈ S.exterior ∧ pR ∈ S.exterior ∧
        (orbitMapRaw raw pL).1 = 0 ∧ (orbitMapRaw raw pL).2 ∈ Ioo (x_min - η) x_min ∧
        (orbitMapRaw raw pR).1 = 0 ∧ (orbitMapRaw raw pR).2 ∈ Ioo x_max (x_max + η) ∧
        pL ∉ regularExterior S ∧ pR ∉ regularExterior S ∧
        ¬(S.Φ₁ pL = 0 ∧ S.Φ₂ pL = 0) ∧ ¬(S.Φ₁ pR = 0 ∧ S.Φ₂ pR = 0) ∧
        (c1.vL_hor.1 : ℝ) • S.Φ₁ pL + (c1.vL_hor.2 : ℝ) • S.Φ₂ pL = 0 ∧
        (c1.vR_hor.1 : ℝ) • S.Φ₁ pR + (c1.vR_hor.2 : ℝ) • S.Φ₂ pR = 0)) ∨
    ((∀ q : S.H, hm.s q = 0 →
        Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, x_max))) ∧
      (∀ q : S.H, hm.s q = hm.L_H →
        Tendsto (orbitMapRaw raw) (nhdsWithin (S.horizonEmb q) S.exterior) (𝓝 (0, x_min))) ∧
      Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ 0))).2)
        (𝓝[>] 0) (End.right.germ x_max) ∧
      Tendsto (fun ρ => (orbitMapRaw raw (S.sliceCollar.map (ρ, hm.γ hm.L_H))).2)
        (𝓝[>] 0) (End.left.germ x_min) ∧
      (0 < S.κ → gramRaw raw (0, x_max) = S.killingGram (S.horizonEmb (hm.γ 0))) ∧
      (0 < S.κ → gramRaw raw (0, x_min) = S.killingGram (S.horizonEmb (hm.γ hm.L_H))) ∧
      (∀ η > 0, ∃ pL pR : S.M,
        pL ∈ S.exterior ∧ pR ∈ S.exterior ∧
        (orbitMapRaw raw pL).1 = 0 ∧ (orbitMapRaw raw pL).2 ∈ Ioo (x_min - η) x_min ∧
        (orbitMapRaw raw pR).1 = 0 ∧ (orbitMapRaw raw pR).2 ∈ Ioo x_max (x_max + η) ∧
        pL ∉ regularExterior S ∧ pR ∉ regularExterior S ∧
        ¬(S.Φ₁ pL = 0 ∧ S.Φ₂ pL = 0) ∧ ¬(S.Φ₁ pR = 0 ∧ S.Φ₂ pR = 0) ∧
        (c1.vR_hor.1 : ℝ) • S.Φ₁ pL + (c1.vR_hor.2 : ℝ) • S.Φ₂ pL = 0 ∧
        (c1.vL_hor.1 : ℝ) • S.Φ₁ pR + (c1.vL_hor.2 : ℝ) • S.Φ₂ pR = 0))

/-- Unconditional existence of `RawHorizonBoundaryData raw` for every smooth vacuum black hole
exterior (`S.κ = 0` via `degenerate_horizon_boundary_data`, `0 < S.κ` via
`nondegenerate_horizon_boundary_data`). -/
theorem exists_rawHorizonBoundaryData {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (raw : RawGlobalWeylDiffeo S c1) :
    Nonempty (RawHorizonBoundaryData raw) := by
  rcases lt_or_eq_of_le S.κ_nonneg with hκ_pos | hκ_zero
  · obtain ⟨x_min, x_max, hlt, hlim, hrod, hbr⟩ := nondegenerate_horizon_boundary_data raw hκ_pos
    refine ⟨{
      x_min := x_min
      x_max := x_max
      x_min_le := hlt.le
      degenerate_iff := ⟨fun heq => absurd heq hlt.ne, fun h0 => absurd h0 hκ_pos.ne'⟩
      horizon_limit := hlim
      horizon_disjoint_exterior := fun p hp x hx => by
        rcases eq_or_lt_of_le hx.1 with rfl | hgt
        · rcases hbr with ⟨hL, _, _, _, _, _, _⟩ | ⟨_, hR, _, _, _, _, _⟩
          · exact horizon_disjoint_exterior_of_limit raw hp
              (hL (c1.horizonMeridian.γ 0)
                (c1.horizonMeridian.s_γ 0 ⟨le_rfl, c1.horizonMeridian.L_H_pos.le⟩))
          · exact horizon_disjoint_exterior_of_limit raw hp
              (hR (c1.horizonMeridian.γ c1.horizonMeridian.L_H)
                (c1.horizonMeridian.s_γ c1.horizonMeridian.L_H ⟨c1.horizonMeridian.L_H_pos.le, le_rfl⟩))
        · rcases eq_or_lt_of_le hx.2 with rfl | hlt'
          · rcases hbr with ⟨_, hR, _, _, _, _, _⟩ | ⟨hL, _, _, _, _, _, _⟩
            · exact horizon_disjoint_exterior_of_limit raw hp
                (hR (c1.horizonMeridian.γ c1.horizonMeridian.L_H)
                  (c1.horizonMeridian.s_γ c1.horizonMeridian.L_H ⟨c1.horizonMeridian.L_H_pos.le, le_rfl⟩))
            · exact horizon_disjoint_exterior_of_limit raw hp
                (hL (c1.horizonMeridian.γ 0)
                  (c1.horizonMeridian.s_γ 0 ⟨le_rfl, c1.horizonMeridian.L_H_pos.le⟩))
          · exact rodFactorization_horizon_disjoint_exterior raw (hrod x ⟨hgt, hlt'⟩) hp
      open_horizon_rod := hrod
      poles_branch := by
        rcases hbr with ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
        · exact Or.inl ⟨h1, h2, h3, h4, fun _ => h5, fun _ => h6, h7⟩
        · exact Or.inr ⟨h1, h2, h3, h4, fun _ => h5, fun _ => h6, h7⟩
    }⟩
  · have hκ : S.κ = 0 := hκ_zero.symm
    obtain ⟨x_H, hlim, hbr⟩ := degenerate_horizon_boundary_data raw hκ
    refine ⟨{
      x_min := x_H
      x_max := x_H
      x_min_le := le_rfl
      degenerate_iff := ⟨fun _ => hκ, fun _ => rfl⟩
      horizon_limit := fun q => ⟨x_H, ⟨le_rfl, le_rfl⟩, hlim q⟩
      horizon_disjoint_exterior := fun p hp x hx => by
        have hx_eq : x = x_H := le_antisymm hx.2 hx.1
        rw [hx_eq]
        exact horizon_disjoint_exterior_of_limit raw hp (hlim (c1.horizonMeridian.γ 0))
      open_horizon_rod := fun x hx => absurd (lt_trans hx.1 hx.2) (lt_irrefl _)
      poles_branch := by
        rcases hbr with ⟨h3, h4, h7⟩ | ⟨h3, h4, h7⟩
        · exact Or.inl ⟨fun q _ => hlim q, fun q _ => hlim q, h3, h4,
            fun hpos => absurd hκ hpos.ne', fun hpos => absurd hκ hpos.ne', h7⟩
        · exact Or.inr ⟨fun q _ => hlim q, fun q _ => hlim q, h3, h4,
            fun hpos => absurd hκ hpos.ne', fun hpos => absurd hκ hpos.ne', h7⟩
    }⟩

/-! ## 3. Compactness of Truncated Slice Core & Boundary Surjectivity onto Axis Rays -/

private lemma isConnected_spatialShell {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hlt : R₁ < R₂) :
    IsConnected {x : Coord5 | x 0 = 0 ∧ R₁ < spatialRadius x ∧ spatialRadius x < R₂} := by
  let D : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (Ioo R₁ R₂ ×ˢ Icc (0 : ℝ) (Real.pi / 2)) ×ˢ (univ ×ˢ univ)
  have hD_conn : IsConnected D :=
    ((isConnected_Ioo hlt).prod (isConnected_Icc (by positivity))).prod
      (isConnected_univ.prod isConnected_univ)
  let Φ : ((ℝ × ℝ) × (ℝ × ℝ)) → Coord5 := fun u =>
    ![0,
      u.1.1 * Real.cos u.1.2 * Real.cos u.2.1,
      u.1.1 * Real.cos u.1.2 * Real.sin u.2.1,
      u.1.1 * Real.sin u.1.2 * Real.cos u.2.2,
      u.1.1 * Real.sin u.1.2 * Real.sin u.2.2]
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> (simp [Φ]; fun_prop)
  have himg : Φ '' D = {x : Coord5 | x 0 = 0 ∧ R₁ < spatialRadius x ∧ spatialRadius x < R₂} := by
    ext x; constructor
    · rintro ⟨⟨⟨r, θ⟩, ⟨φ₁, φ₂⟩⟩, ⟨⟨hr, _⟩, _⟩, rfl⟩
      have hr_pos : 0 < r := lt_trans hR₁ hr.1
      have hsq :
          (r * Real.cos θ * Real.cos φ₁) ^ 2 + (r * Real.cos θ * Real.sin φ₁) ^ 2 +
          (r * Real.sin θ * Real.cos φ₂) ^ 2 + (r * Real.sin θ * Real.sin φ₂) ^ 2 = r ^ 2 := by
        have h1 : Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₁
        have h2 : Real.cos φ₂ ^ 2 + Real.sin φ₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ₂
        have h3 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
        calc (r * Real.cos θ * Real.cos φ₁) ^ 2 + (r * Real.cos θ * Real.sin φ₁) ^ 2 +
              (r * Real.sin θ * Real.cos φ₂) ^ 2 + (r * Real.sin θ * Real.sin φ₂) ^ 2
            = r ^ 2 * (Real.cos θ ^ 2 * (Real.cos φ₁ ^ 2 + Real.sin φ₁ ^ 2) +
                Real.sin θ ^ 2 * (Real.cos φ₂ ^ 2 + Real.sin φ₂ ^ 2)) := by ring
          _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [h1, h2]; ring
          _ = r ^ 2 := by rw [h3, mul_one]
      have hrad : spatialRadius (Φ ((r, θ), (φ₁, φ₂))) = r := by
        unfold spatialRadius
        change Real.sqrt ((r * Real.cos θ * Real.cos φ₁) ^ 2 + (r * Real.cos θ * Real.sin φ₁) ^ 2 +
          (r * Real.sin θ * Real.cos φ₂) ^ 2 + (r * Real.sin θ * Real.sin φ₂) ^ 2) = r
        rw [hsq, Real.sqrt_sq hr_pos.le]
      exact ⟨rfl, by rw [hrad]; exact hr.1, by rw [hrad]; exact hr.2⟩
    · rintro ⟨hx0, hr1, hr2⟩
      let r : ℝ := spatialRadius x
      have hr_pos : 0 < r := lt_trans hR₁ hr1
      let a : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2)
      let b : ℝ := Real.sqrt (x 3 ^ 2 + x 4 ^ 2)
      have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
      have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
      have hab_sq : a ^ 2 + b ^ 2 = r ^ 2 := by
        dsimp only [a, b, r, spatialRadius]
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        ring
      have har_le : a / r ≤ 1 := by
        rw [div_le_one hr_pos]
        have : a ^ 2 ≤ r ^ 2 := by nlinarith [hab_sq, sq_nonneg b]
        nlinarith [ha_nn, hr_pos]
      have har_nn : 0 ≤ a / r := div_nonneg ha_nn hr_pos.le
      let θ : ℝ := Real.arccos (a / r)
      have hθ_mem : θ ∈ Icc (0 : ℝ) (Real.pi / 2) :=
        ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr har_nn⟩
      have hcos_θ : Real.cos θ = a / r := Real.cos_arccos (by linarith) har_le
      have hsin_θ : Real.sin θ = b / r := by
        rw [Real.sin_arccos]
        have h1 : 1 - (a / r) ^ 2 = (b / r) ^ 2 := by
          field_simp [hr_pos.ne']
          linarith [hab_sq]
        rw [h1, Real.sqrt_sq (div_nonneg hb_nn hr_pos.le)]
      let z₁ : ℂ := ⟨x 1, x 2⟩
      let z₂ : ℂ := ⟨x 3, x 4⟩
      have hz₁_norm : ‖z₁‖ = a := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [z₁, a, sq]
      have hz₂_norm : ‖z₂‖ = b := by
        rw [Complex.norm_def, Complex.normSq_apply]; simp [z₂, b, sq]
      let φ₁ : ℝ := Complex.arg z₁
      let φ₂ : ℝ := Complex.arg z₂
      refine ⟨((r, θ), (φ₁, φ₂)), ⟨⟨⟨hr1, hr2⟩, hθ_mem⟩, ⟨trivial, trivial⟩⟩, ?_⟩
      ext i
      fin_cases i
      · exact hx0.symm
      · change r * Real.cos θ * Real.cos φ₁ = x 1
        rw [hcos_θ, mul_div_cancel₀ a hr_pos.ne', ← hz₁_norm]
        exact Complex.norm_mul_cos_arg z₁
      · change r * Real.cos θ * Real.sin φ₁ = x 2
        rw [hcos_θ, mul_div_cancel₀ a hr_pos.ne', ← hz₁_norm]
        exact Complex.norm_mul_sin_arg z₁
      · change r * Real.sin θ * Real.cos φ₂ = x 3
        rw [hsin_θ, mul_div_cancel₀ b hr_pos.ne', ← hz₂_norm]
        exact Complex.norm_mul_cos_arg z₂
      · change r * Real.sin θ * Real.sin φ₂ = x 4
        rw [hsin_θ, mul_div_cancel₀ b hr_pos.ne', ← hz₂_norm]
        exact Complex.norm_mul_sin_arg z₂
  rw [← himg]
  exact hD_conn.image Φ hΦ_cont.continuousOn

/-- For every `R > S.R_end`, the truncated slice core `S.slice \ (S.endChart '' endDomain R)` is
compact in `S.M` (upgrading `S.slice_compact_core` without any `ε ≤ yM` restriction). -/
theorem isCompact_slice_sdiff_endDomain {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (raw : RawGlobalWeylDiffeo S c1)
    (bd : RawHorizonBoundaryData raw) {R : ℝ} (hR : S.R_end < R) :
    IsCompact (S.slice \ (S.endChart '' endDomain R)) := by
  let K : Set S.M := S.slice \ S.endRegion
  have hK_comp : IsCompact K := S.slice_compact_core
  -- Step 1: Cover compact `K` by an open neighborhood `W` with compact closure.
  have hloc : ∀ p ∈ K, ∃ U : Set S.M, IsOpen U ∧ p ∈ U ∧ IsCompact (closure U) := by
    intro p _
    let c := chartAt Coord5 p
    have hp_src : p ∈ c.source := mem_chart_source Coord5 p
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp c.open_target (c p) (c.map_source hp_src)
    have hcb_sub : Metric.closedBall (c p) (r / 2) ⊆ c.target := fun y hy =>
      hr_sub (lt_of_le_of_lt hy (half_lt_self hr_pos))
    let U : Set S.M := c.source ∩ c ⁻¹' Metric.ball (c p) (r / 2)
    have hU_open : IsOpen U := c.continuousOn_toFun.isOpen_inter_preimage c.open_source Metric.isOpen_ball
    have hp_U : p ∈ U := ⟨hp_src, Metric.mem_ball_self (half_pos hr_pos)⟩
    have hC_comp : IsCompact (c.symm '' Metric.closedBall (c p) (r / 2)) :=
      (isCompact_closedBall (c p) (r / 2)).image_of_continuousOn (c.continuousOn_symm.mono hcb_sub)
    have hU_sub : U ⊆ c.symm '' Metric.closedBall (c p) (r / 2) := fun q hq =>
      ⟨c q, Metric.ball_subset_closedBall hq.2, c.left_inv hq.1⟩
    exact ⟨U, hU_open, hp_U, hC_comp.of_isClosed_subset isClosed_closure
      (closure_minimal hU_sub hC_comp.isClosed)⟩
  choose U_p hUp_open hp_Up hUp_cl using hloc
  obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun p : K => U_p p.1 p.2)
    (fun p => hUp_open p.1 p.2) (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hp_Up p hp⟩)
  let W : Set S.M := ⋃ p ∈ t, U_p p.1 p.2
  have hW_open : IsOpen W := isOpen_biUnion fun p _ => hUp_open p.1 p.2
  have hK_sub_W : K ⊆ W := ht
  have hclW_comp : IsCompact (closure W) := by
    have hcl_eq : closure W = ⋃ p ∈ t, closure (U_p p.1 p.2) := by
      simpa [W] using t.closure_biUnion fun p : K => U_p p.1 p.2
    rw [hcl_eq]
    exact t.isCompact_biUnion fun p _ => hUp_cl p.1 p.2
  let C_W : Set S.M := closure W ∩ S.slice
  have hCW_comp : IsCompact C_W := hclW_comp.inter_right S.slice_closed
  -- Step 2: Uniform Weyl radius bound on `C_W ∩ S.exterior`.
  have hrad_loc : ∀ p ∈ C_W, ∃ V : Set S.M, ∃ M : ℝ, IsOpen V ∧ p ∈ V ∧
      ∀ z ∈ V ∩ S.exterior, rad 0 (orbitMapRaw raw z) ≤ M := by
    intro p hp
    have hrad_cont : Continuous (rad 0) := by
      unfold rad
      exact Real.continuous_sqrt.comp ((continuous_fst.pow 2).add ((continuous_snd.sub continuous_const).pow 2))
    by_cases hp_ext : p ∈ S.exterior
    · have hc : ContinuousAt (fun z => rad 0 (orbitMapRaw raw z)) p :=
        hrad_cont.continuousAt.comp ((orbitMapRaw_continuousOn raw).continuousAt
          ((isOpen_exterior S).mem_nhds hp_ext))
      have hev := hc.eventually (Iio_mem_nhds (lt_add_one (rad 0 (orbitMapRaw raw p))))
      obtain ⟨V, hV_sub, hV_open, hp_V⟩ := _root_.mem_nhds_iff.mp hev
      exact ⟨V, rad 0 (orbitMapRaw raw p) + 1, hV_open, hp_V, fun z hz => (hV_sub hz.1).le⟩
    · have hp_hor : p ∈ S.futureHorizon :=
        (S.slice_subset hp.2).resolve_left hp_ext
      have hp_rng : p ∈ Set.range S.horizonEmb := by
        rw [S.horizonEmb_range]; exact ⟨hp.2, hp_hor.1⟩
      obtain ⟨q, rfl⟩ := hp_rng
      obtain ⟨x_H, _, hlim⟩ := bd.horizon_limit q
      have htend := hrad_cont.continuousAt.tendsto.comp hlim
      have hmem : (rad 0 ∘ orbitMapRaw raw) ⁻¹' Iio (rad 0 (0, x_H) + 1) ∈
          nhdsWithin (S.horizonEmb q) S.exterior := htend (Iio_mem_nhds (lt_add_one (rad 0 (0, x_H))))
      rw [mem_nhdsWithin] at hmem
      obtain ⟨V, hV_open, hp_V, hV_sub⟩ := hmem
      exact ⟨V, rad 0 (0, x_H) + 1, hV_open, hp_V, fun z hz => (hV_sub hz).le⟩
  choose V_p M_p hVp_open hp_Vp hVp_bd using hrad_loc
  obtain ⟨s_cov, hs_cov⟩ := hCW_comp.elim_finite_subcover (fun p : C_W => V_p p.1 p.2)
    (fun p => hVp_open p.1 p.2) (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hp_Vp p hp⟩)
  let R_W : ℝ := ∑ p ∈ s_cov, max (M_p p.1 p.2) 0
  have hCW_rad : ∀ z ∈ C_W ∩ S.exterior, rad 0 (orbitMapRaw raw z) ≤ R_W := by
    intro z ⟨hz_CW, hz_ext⟩
    obtain ⟨p, hp_s, hz_Vp⟩ := Set.mem_iUnion₂.mp (hs_cov hz_CW)
    calc rad 0 (orbitMapRaw raw z) ≤ M_p p.1 p.2 := hVp_bd p.1 p.2 z ⟨hz_Vp, hz_ext⟩
      _ ≤ max (M_p p.1 p.2) 0 := le_max_left _ _
      _ ≤ R_W := Finset.single_le_sum (fun q _ => le_max_right (M_p q.1 q.2) 0) hp_s
  obtain ⟨R_e, hRe_ge, hRe_far⟩ := orbitMapRaw_proper_end raw R_W
  have hfar_disj : ∀ x : Coord5, R_e < spatialRadius x → S.endChart x ∉ C_W := by
    intro x hx hmem
    have hgt := hRe_far x hx
    have hx_dom : x ∈ endDomain S.R_end := by
      change S.R_end < spatialRadius x
      linarith [hRe_ge, hx]
    have hle := hCW_rad (S.endChart x) ⟨hmem, endRegion_subset_exterior S ⟨x, hx_dom, rfl⟩⟩
    linarith
  -- Step 3: Compactness of `C_W \ W ⊆ S.slice ∩ S.endRegion` yields `r_min > S.R_end`.
  have hsr_cont : Continuous spatialRadius := Real.continuous_sqrt.comp
    ((((continuous_apply 1).pow 2).add ((continuous_apply 2).pow 2)).add
      ((continuous_apply 3).pow 2) |>.add ((continuous_apply 4).pow 2))
  have hdom_open : ∀ ρ : ℝ, IsOpen (endDomain ρ) := fun ρ => isOpen_lt continuous_const hsr_cont
  have hF_comp : IsCompact (C_W \ W) :=
    hCW_comp.of_isClosed_subset (hCW_comp.isClosed.sdiff hW_open) sdiff_subset
  have hF_sub_end : C_W \ W ⊆ S.endRegion := fun p hp => by
    by_contra hnot
    exact hp.2 (hK_sub_W ⟨hp.1.2, hnot⟩)
  have hF_inv_comp : IsCompact (S.endChartInv '' (C_W \ W)) :=
    hF_comp.image_of_continuousOn (S.endChartInv_smooth.continuousOn.mono hF_sub_end)
  have hr_min_ex : ∃ r_min : ℝ, S.R_end < r_min ∧
      ∀ x : Coord5, x 0 = 0 → S.R_end < spatialRadius x → spatialRadius x < r_min →
        S.endChart x ∉ C_W \ W := by
    by_cases hne : (S.endChartInv '' (C_W \ W)).Nonempty
    · obtain ⟨x_m, hx_m, hmin⟩ := hF_inv_comp.exists_isMinOn hne hsr_cont.continuousOn
      obtain ⟨p_m, hp_m, rfl⟩ := hx_m
      have hp_end : p_m ∈ S.endRegion := hF_sub_end hp_m
      obtain ⟨y_m, hy_m, rfl⟩ := hp_end
      have hrm : S.R_end < spatialRadius (S.endChartInv (S.endChart y_m)) := by
        rw [S.endChart_left_inv y_m hy_m]; exact hy_m
      refine ⟨spatialRadius (S.endChartInv (S.endChart y_m)), hrm, fun x _ hx_gt hx_lt hmem => ?_⟩
      have hle : spatialRadius (S.endChartInv (S.endChart y_m)) ≤ spatialRadius (S.endChartInv (S.endChart x)) :=
        hmin ⟨S.endChart x, hmem, rfl⟩
      rw [S.endChart_left_inv x hx_gt] at hle
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨S.R_end + 1, by linarith, fun x _ _ _ hmem => ?_⟩
      have : S.endChartInv (S.endChart x) ∈ S.endChartInv '' (C_W \ W) := ⟨S.endChart x, hmem, rfl⟩
      rw [hne] at this
      exact this
  obtain ⟨r_min, hr_min_gt, hr_min_spec⟩ := hr_min_ex
  -- Step 4: Connected inner shell `A_inner` must map wholly into `W`.
  let A_inner : Set Coord5 := {x : Coord5 | x 0 = 0 ∧ S.R_end < spatialRadius x ∧ spatialRadius x < r_min}
  have hA_conn : IsConnected A_inner := isConnected_spatialShell S.R_end_pos hr_min_gt
  have hA_sub_dom : A_inner ⊆ endDomain S.R_end := fun x hx => hx.2.1
  have hA_in_slice : ∀ x ∈ A_inner, S.endChart x ∈ S.slice := fun x hx => by
    have hmem : S.endChart x ∈ S.slice ∩ endRegionOf S.endChart S.R_end := by
      rw [S.slice_end_compat]; exact ⟨x, ⟨hx.2.1, hx.1⟩, rfl⟩
    exact hmem.1
  have hA_sub_W : S.endChart '' A_inner ⊆ W := by
    have hA_end_conn : IsConnected (S.endChart '' A_inner) :=
      hA_conn.image S.endChart (S.endChart_smooth.continuousOn.mono hA_sub_dom)
    have hcov : S.endChart '' A_inner ⊆ W ∪ (closure W)ᶜ := by
      rintro _ ⟨x, hx, rfl⟩
      by_cases hcl : S.endChart x ∈ closure W
      · left
        by_contra hnotW
        exact hr_min_spec x hx.1 hx.2.1 hx.2.2 ⟨⟨hcl, hA_in_slice x hx⟩, hnotW⟩
      · exact Or.inr hcl
    by_contra hnot_sub
    have hne_compl : (S.endChart '' A_inner ∩ (closure W)ᶜ).Nonempty := by
      rw [Set.not_subset] at hnot_sub
      obtain ⟨p, hp_img, hp_notW⟩ := hnot_sub
      rcases hcov hp_img with hpW | hpC
      · exact absurd hpW hp_notW
      · exact ⟨p, hp_img, hpC⟩
    have hdisj_W : (S.endChart '' A_inner ∩ W).Nonempty → False := fun hne_W => by
      obtain ⟨p, _, hpW, hpC⟩ :=
        hA_end_conn.isPreconnected W (closure W)ᶜ hW_open isClosed_closure.isOpen_compl hcov hne_W hne_compl
      exact hpC (subset_closure hpW)
    -- Then `S.endChart '' A_inner` is disjoint from `W`; remove the compact shell `[r_min, R_e]` to disconnect `S.slice`!
    let R_top : ℝ := max R_e r_min
    let Shell : Set Coord5 := {x : Coord5 | x 0 = 0 ∧ r_min ≤ spatialRadius x ∧ spatialRadius x ≤ R_top}
    have hShell_comp : IsCompact Shell := by
      have hclosed : IsClosed Shell :=
        (isClosed_eq (continuous_apply 0) continuous_const).inter
          ((isClosed_le continuous_const hsr_cont).inter (isClosed_le hsr_cont continuous_const))
      have hsub_cb : Shell ⊆ Metric.closedBall (0 : Coord5) R_top := fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith [S.R_end_pos, hr_min_gt, le_max_right R_e r_min])]
        intro i
        have hsq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ R_top ^ 2 := by
          have h1 := hx.2.2
          unfold spatialRadius at h1
          have hnn : 0 ≤ R_top := by linarith [S.R_end_pos, hr_min_gt, le_max_right R_e r_min]
          nlinarith [Real.sq_sqrt (show 0 ≤ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 by positivity),
            sq_le_sq' (by linarith [Real.sqrt_nonneg (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)]) h1]
        have hnn : 0 ≤ R_top := by linarith [S.R_end_pos, hr_min_gt, le_max_right R_e r_min]
        rw [Real.norm_eq_abs]
        match i with
        | 0 => simp [hx.1, hnn]
        | 1 => nlinarith [sq_abs (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4), abs_nonneg (x 1)]
        | 2 => nlinarith [sq_abs (x 2), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4), abs_nonneg (x 2)]
        | 3 => nlinarith [sq_abs (x 3), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4), abs_nonneg (x 3)]
        | 4 => nlinarith [sq_abs (x 4), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), abs_nonneg (x 4)]
      exact (isCompact_closedBall (0 : Coord5) R_top).of_isClosed_subset hclosed hsub_cb
    have hShell_dom : Shell ⊆ endDomain S.R_end := fun x hx => lt_of_lt_of_le hr_min_gt hx.2.1
    let F_sh : Set S.M := S.endChart '' Shell
    have hFsh_closed : IsClosed F_sh :=
      (hShell_comp.image_of_continuousOn (S.endChart_smooth.continuousOn.mono hShell_dom)).isClosed
    let W_small : Set S.M := W \ F_sh
    have hWs_open : IsOpen W_small := hW_open.sdiff hFsh_closed
    have hWs_inter : S.slice ∩ W_small = K := by
      ext p; constructor
      · rintro ⟨hp_sl, hp_W, hp_notF⟩
        refine ⟨hp_sl, fun hp_end => ?_⟩
        have hmem : p ∈ S.slice ∩ endRegionOf S.endChart S.R_end := ⟨hp_sl, hp_end⟩
        rw [S.slice_end_compat] at hmem
        obtain ⟨x, ⟨hx_dom, hx0⟩, rfl⟩ := hmem
        rcases lt_or_ge (spatialRadius x) r_min with hlt | hge
        · exact hdisj_W ⟨S.endChart x, ⟨x, ⟨hx0, hx_dom, hlt⟩, rfl⟩, hp_W⟩
        · rcases le_or_gt (spatialRadius x) R_top with hle | hgt
          · exact hp_notF ⟨x, ⟨hx0, hge, hle⟩, rfl⟩
          · exact hfar_disj x (lt_of_le_of_lt (le_max_left R_e r_min) hgt)
              ⟨subset_closure hp_W, hp_sl⟩
      · intro hp_K
        refine ⟨hp_K.1, hK_sub_W hp_K, fun hp_F => ?_⟩
        obtain ⟨x, hx_sh, rfl⟩ := hp_F
        exact hp_K.2 ⟨x, hShell_dom hx_sh, rfl⟩
    have hslice_cov : S.slice ⊆ W_small ∪ S.endRegion := fun p hp => by
      by_cases hend : p ∈ S.endRegion
      · exact Or.inr hend
      · have hp_K : p ∈ K := ⟨hp, hend⟩
        rw [← hWs_inter] at hp_K
        exact Or.inl hp_K.2
    have hne_K : (S.slice ∩ W_small).Nonempty := by
      rw [hWs_inter]
      let q : S.H := c1.horizonMeridian.γ 0
      have hq_mem : S.horizonEmb q ∈ S.slice ∩ frontier (exteriorOf S.timeOrient S.endChart S.R_end) := by
        rw [← S.horizonEmb_range]; exact ⟨q, rfl⟩
      refine ⟨S.horizonEmb q, hq_mem.1, fun hend => ?_⟩
      exact hq_mem.2.2 (by change S.horizonEmb q ∈ interior S.exterior; rw [(isOpen_exterior S).interior_eq]; exact endRegion_subset_exterior S hend)
    have hne_end : (S.slice ∩ S.endRegion).Nonempty := by
      let x₀ : Coord5 := ![0, S.R_end + 1, 0, 0, 0]
      have hx₀_sr : spatialRadius x₀ = S.R_end + 1 := by
        simp [spatialRadius, x₀, Real.sqrt_sq (by linarith [S.R_end_pos] : 0 ≤ S.R_end + 1)]
      have hx₀_dom : x₀ ∈ endDomain S.R_end := by
        change S.R_end < spatialRadius x₀; rw [hx₀_sr]; linarith
      refine ⟨S.endChart x₀, ?_⟩
      change S.endChart x₀ ∈ S.slice ∩ endRegionOf S.endChart S.R_end
      rw [S.slice_end_compat]; exact ⟨x₀, ⟨hx₀_dom, rfl⟩, rfl⟩
    obtain ⟨p, hp_sl, hp_Ws, hp_end⟩ :=
      S.slice_connected.isPreconnected W_small S.endRegion hWs_open S.endChart_open
        hslice_cov hne_K hne_end
    have hp_in : p ∈ S.slice ∩ W_small := ⟨hp_sl, hp_Ws⟩
    rw [hWs_inter] at hp_in
    exact hp_in.2 hp_end
  -- Step 5: Assemble compactness of `S.slice \ (S.endChart '' endDomain R)`.
  let r_lo : ℝ := min r_min R
  have hr_lo_gt : S.R_end < r_lo := lt_min hr_min_gt hR
  let Mid : Set Coord5 := {x : Coord5 | x 0 = 0 ∧ r_lo ≤ spatialRadius x ∧ spatialRadius x ≤ R}
  have hMid_comp : IsCompact Mid := by
    have hclosed : IsClosed Mid :=
      (isClosed_eq (continuous_apply 0) continuous_const).inter
        ((isClosed_le continuous_const hsr_cont).inter (isClosed_le hsr_cont continuous_const))
    have hR_nn : 0 ≤ R := by linarith [S.R_end_pos, hR]
    have hsub_cb : Mid ⊆ Metric.closedBall (0 : Coord5) R := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_nn]
      intro i
      have hsq : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 ≤ R ^ 2 := by
        have h1 := hx.2.2; unfold spatialRadius at h1
        nlinarith [Real.sq_sqrt (show 0 ≤ x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 by positivity),
          sq_le_sq' (by linarith [Real.sqrt_nonneg (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)]) h1]
      rw [Real.norm_eq_abs]
      match i with
      | 0 => simp [hx.1, hR_nn]
      | 1 => nlinarith [sq_abs (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4), abs_nonneg (x 1)]
      | 2 => nlinarith [sq_abs (x 2), sq_nonneg (x 1), sq_nonneg (x 3), sq_nonneg (x 4), abs_nonneg (x 2)]
      | 3 => nlinarith [sq_abs (x 3), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 4), abs_nonneg (x 3)]
      | 4 => nlinarith [sq_abs (x 4), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), abs_nonneg (x 4)]
    exact (isCompact_closedBall (0 : Coord5) R).of_isClosed_subset hclosed hsub_cb
  have hMid_dom : Mid ⊆ endDomain S.R_end := fun x hx => lt_of_lt_of_le hr_lo_gt hx.2.1
  have hMid_img_comp : IsCompact (S.endChart '' Mid) :=
    hMid_comp.image_of_continuousOn (S.endChart_smooth.continuousOn.mono hMid_dom)
  have hendR_open : IsOpen (S.endChart '' endDomain R) := by
    have heq : S.endChart '' endDomain R = S.endRegion ∩ S.endChartInv ⁻¹' endDomain R := by
      ext p; constructor
      · rintro ⟨x, hx, rfl⟩
        have hx_end : x ∈ endDomain S.R_end := lt_trans hR hx
        exact ⟨⟨x, hx_end, rfl⟩, by show S.endChartInv (S.endChart x) ∈ endDomain R; rwa [S.endChart_left_inv x hx_end]⟩
      · rintro ⟨hp_end, hp_R⟩
        exact ⟨S.endChartInv p, hp_R, S.endChart_right_inv p hp_end⟩
    rw [heq]
    exact S.endChartInv_smooth.continuousOn.isOpen_inter_preimage S.endChart_open (hdom_open R)
  have hsub_union : S.slice \ (S.endChart '' endDomain R) ⊆ C_W ∪ (S.endChart '' Mid) := by
    rintro p ⟨hp_sl, hp_notR⟩
    by_cases hp_end : p ∈ S.endRegion
    · have hmem : p ∈ S.slice ∩ endRegionOf S.endChart S.R_end := ⟨hp_sl, hp_end⟩
      rw [S.slice_end_compat] at hmem
      obtain ⟨x, ⟨hx_dom, hx0⟩, rfl⟩ := hmem
      have hx_le_R : spatialRadius x ≤ R := by
        by_contra hgt; push Not at hgt
        exact hp_notR ⟨x, hgt, rfl⟩
      rcases lt_or_ge (spatialRadius x) r_min with hlt | hge
      · exact Or.inl ⟨subset_closure (hA_sub_W ⟨x, ⟨hx0, hx_dom, hlt⟩, rfl⟩), hp_sl⟩
      · exact Or.inr ⟨x, ⟨hx0, (min_le_left r_min R).trans hge, hx_le_R⟩, rfl⟩
    · exact Or.inl ⟨subset_closure (hK_sub_W ⟨hp_sl, hp_end⟩), hp_sl⟩
  exact (hCW_comp.union hMid_img_comp).of_isClosed_subset (S.slice_closed.sdiff hendR_open) hsub_union

/-- **Boundary surjectivity onto both axis rays**: every `x ∉ [bd.x_min, bd.x_max]` is realized
as `orbitMapRaw raw p = (0, x)` for some exterior slice point `p ∈ S.slice ∩ S.exterior`. -/
theorem orbitMapRaw_surj_axis {S : SmoothVacuumBlackHoleExterior}
    {c1 : OrbitManifoldData S} (raw : RawGlobalWeylDiffeo S c1)
    (bd : RawHorizonBoundaryData raw) {x₀ : ℝ} (hx₀ : x₀ ∉ Icc bd.x_min bd.x_max) :
    ∃ p ∈ S.slice ∩ S.exterior, orbitMapRaw raw p = (0, x₀) := by
  have hseq : ∀ n : ℕ, ∃ p ∈ S.slice ∩ S.exterior,
      orbitMapRaw raw p = (1 / ((n : ℝ) + 1), x₀) := fun n => by
    have hy : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨p₀, hp₀_ext, hp₀_eq⟩ := orbitMapRaw_surj_open raw (q := (1 / ((n : ℝ) + 1), x₀)) hy
    refine ⟨projSlice S p₀, projSlice_mem_slice S hp₀_ext, ?_⟩
    unfold projSlice
    rw [dite_eq_left_of_eq_true (eq_true hp₀_ext), orbitMapRaw_station raw _ hp₀_ext]
    exact hp₀_eq
  choose p hp_mem hp_eq using hseq
  let R_W : ℝ := 1 + |x₀|
  obtain ⟨R_e, hRe_ge, hRe_far⟩ := orbitMapRaw_proper_end raw R_W
  let R : ℝ := R_e + 1
  have hR_gt : S.R_end < R := by linarith
  have hK_comp : IsCompact (S.slice \ (S.endChart '' endDomain R)) :=
    isCompact_slice_sdiff_endDomain raw bd hR_gt
  have hp_in_K : ∀ n : ℕ, p n ∈ S.slice \ (S.endChart '' endDomain R) := fun n => by
    refine ⟨(hp_mem n).1, ?_⟩
    rintro ⟨x, hxR, hxeq⟩
    change R < spatialRadius x at hxR
    have hgt : R_W < rad 0 (orbitMapRaw raw (S.endChart x)) := hRe_far x (by linarith [hxR])
    rw [hxeq, hp_eq n] at hgt
    have hrad_le : rad 0 (1 / ((n : ℝ) + 1), x₀) ≤ R_W := by
      unfold rad
      have h1 : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 := by
        have hpos : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hpos (by positivity)
        nlinarith [div_nonneg zero_le_one (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
      have hsq : (1 / ((n : ℝ) + 1)) ^ 2 + (x₀ - 0) ^ 2 ≤ (1 + |x₀|) ^ 2 := by
        rw [sub_zero, ← sq_abs x₀]
        nlinarith [abs_nonneg x₀]
      calc Real.sqrt ((1 / ((n : ℝ) + 1)) ^ 2 + (x₀ - 0) ^ 2)
          ≤ Real.sqrt ((1 + |x₀|) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 + |x₀| := Real.sqrt_sq (by positivity)
    linarith
  obtain ⟨p_star, hp_star_K, φ, hφ_mono, hφ_tend⟩ := hK_comp.tendsto_subseq hp_in_K
  have hval_tend : Tendsto (fun k => orbitMapRaw raw (p (φ k))) atTop (𝓝 (0, x₀)) := by
    have heq : (fun k => orbitMapRaw raw (p (φ k))) = fun k => (1 / ((φ k : ℝ) + 1), x₀) :=
      funext fun k => hp_eq (φ k)
    rw [heq]
    have h0 : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds))
    exact h0.prodMk_nhds tendsto_const_nhds
  by_cases hp_ext : p_star ∈ S.exterior
  · have hcont : Tendsto (fun k => orbitMapRaw raw (p (φ k))) atTop (𝓝 (orbitMapRaw raw p_star)) :=
      ((orbitMapRaw_continuousOn raw).continuousAt ((isOpen_exterior S).mem_nhds hp_ext)).tendsto.comp hφ_tend
    exact ⟨p_star, ⟨hp_star_K.1, hp_ext⟩, tendsto_nhds_unique hcont hval_tend⟩
  · exfalso
    have hp_hor : p_star ∈ S.futureHorizon := (S.slice_subset hp_star_K.1).resolve_left hp_ext
    have hp_rng : p_star ∈ Set.range S.horizonEmb := by
      rw [S.horizonEmb_range]; exact ⟨hp_star_K.1, hp_hor.1⟩
    obtain ⟨q, rfl⟩ := hp_rng
    obtain ⟨x_H, hxH_cc, hlim⟩ := bd.horizon_limit q
    have hwithin : Tendsto (fun k => p (φ k)) atTop (nhdsWithin (S.horizonEmb q) S.exterior) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_tend
        (Eventually.of_forall fun k => (hp_mem (φ k)).2)
    have h1 := hlim.comp hwithin
    have heq := tendsto_nhds_unique hval_tend h1
    have hx_eq : x₀ = x_H := congrArg Prod.snd heq
    exact hx₀ (hx_eq ▸ hxH_cc)

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
