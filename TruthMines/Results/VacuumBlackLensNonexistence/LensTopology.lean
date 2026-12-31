module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Covering.Quotient
public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.WeylReduction
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TruthMines.Results.WeylBlackLens.Solution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cohomogeneity-one `T²` solid-torus gluing and lens-space exclusion (`B3`)

Proves the topological bridge `B3` connecting the merged Weyl rod-diagram exclusion
(`TruthMines.Results.WeylBlackLens.vacuumLens`) to horizon cross-section topology:

1. `simplyConnectedSpace_of_two_open_simplyConnected`: Seifert–van Kampen for simply
   connected spaces covered by two open simply connected subsets with path-connected
   intersection, yielding `SimplyConnectedSpace S2` and `SimplyConnectedSpace S3`.
2. `fundamentalGroup_lensSpace`: for `p ≥ 1` and `Nat.Coprime p q`, the quotient map
   `S³ → L(p, q)` is a `ZMod p` covering map, giving
   `FundamentalGroup (LensSpace p q) x ≃* (Multiplicative (ZMod p))ᵐᵒᵖ`.
3. `fundamentalGroup_S1xS2`: `FundamentalGroup S1xS2 x ≃* Multiplicative ℤ`.
4. `not_homeomorph_S3_lensSpace` and `not_homeomorph_S1xS2_lensSpace`: neither `S³` nor
   `S¹ × S²` is homeomorphic to `L(p, q)` for any `p ≥ 2` with `Nat.Coprime p q`.
5. `torusGluedSpace_homeomorph_S3` and `torusGluedSpace_homeomorph_S1xS2`: explicit
   homeomorphisms of `TorusGluedSpace v_L v_R` with `S³` when `|det(v_L, v_R)| = 1` and
   with `S¹ × S²` when `det(v_L, v_R) = 0` (for primitive `v_L, v_R`).
6. `weylLensExclusion_proof`: combines the above with `WeylBlackLens.vacuumLens` to prove
   horizon topology, slice torus fixed-point counts, and nontrivial lens-space exclusion
   from `WeylReduction` and the correspondence of ordinary sites to slice torus fixed points.
-/

@[expose] public section

set_option autoImplicit false

open Set Topology unitInterval
open scoped Classical

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

/-! ## Section 1: Simply connectedness of `S²` and `S³` -/

section SimplyConnectedSpheres

private def subPath {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y)
    (a b : I) : Path (γ a) (γ b) where
  toFun t := γ ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    have ha0 := a.2.1; have ha1 := a.2.2
    have hb0 := b.2.1; have hb1 := b.2.2
    have ht0 := t.2.1; have ht1 := t.2.2
    constructor <;> nlinarith⟩
  continuous_toFun := by
    refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  source' := by simp
  target' := by simp

private theorem path_homotopic_split {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (a b c : I) :
    (subPath γ a c).Homotopic ((subPath γ a b).trans (subPath γ b c)) := by
  let g₀ : I → I := fun t =>
    ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (c : ℝ), by
      have := a.2.1; have := a.2.2; have := c.2.1; have := c.2.2
      have := t.2.1; have := t.2.2; constructor <;> nlinarith⟩
  let g₁ : I → I := fun t =>
    if h : (t : ℝ) ≤ 1 / 2 then
      ⟨(1 - 2 * (t : ℝ)) * (a : ℝ) + (2 * (t : ℝ)) * (b : ℝ), by
        have := a.2.1; have := a.2.2; have := b.2.1; have := b.2.2
        have := t.2.1; constructor <;> nlinarith⟩
    else
      ⟨(2 - 2 * (t : ℝ)) * (b : ℝ) + (2 * (t : ℝ) - 1) * (c : ℝ), by
        have := b.2.1; have := b.2.2; have := c.2.1; have := c.2.2
        have := t.2.2; push Not at h; constructor <;> nlinarith⟩
  have hg₀ : Continuous g₀ := Continuous.subtype_mk (by fun_prop) _
  have hg₁ : Continuous g₁ := by
    refine Continuous.subtype_mk ?_ _
    have hcont : Continuous (fun t : I =>
        if (t : ℝ) ≤ 1 / 2 then
          (1 - 2 * (t : ℝ)) * (a : ℝ) + (2 * (t : ℝ)) * (b : ℝ)
        else
          (2 - 2 * (t : ℝ)) * (b : ℝ) + (2 * (t : ℝ) - 1) * (c : ℝ)) := by
      refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const ?_
      intro t ht
      rw [ht]
      ring
    convert hcont using 1
    ext t
    change (g₁ t : ℝ) = _
    dsimp only [g₁]
    split_ifs <;> rfl
  refine ⟨{
    toFun := fun p =>
      γ ⟨(1 - (p.1 : ℝ)) * (g₀ p.2 : ℝ) + (p.1 : ℝ) * (g₁ p.2 : ℝ), by
        have := (g₀ p.2).2.1; have := (g₀ p.2).2.2
        have := (g₁ p.2).2.1; have := (g₁ p.2).2.2
        have := p.1.2.1; have := p.1.2.2
        constructor <;> nlinarith⟩
    continuous_toFun := by
      refine γ.continuous.comp (Continuous.subtype_mk ?_ _)
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (hg₀.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (hg₁.comp continuous_snd)))
    map_zero_left := fun t => by
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rfl
    map_one_left := fun t => by
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
      change γ (g₁ t) = ((subPath γ a b).trans (subPath γ b c)) t
      rw [Path.trans_apply]
      by_cases h : (t : ℝ) ≤ 1 / 2
      · simp only [g₁, subPath, Path.coe_mk_mk, h, ↓reduceDIte]
      · simp only [g₁, subPath, Path.coe_mk_mk, h, ↓reduceDIte]
        congr 1; apply Subtype.ext
        change (2 - 2 * (t : ℝ)) * (b : ℝ) + (2 * (t : ℝ) - 1) * (c : ℝ) =
          (1 - (2 * (t : ℝ) - 1)) * (b : ℝ) + (2 * (t : ℝ) - 1) * (c : ℝ)
        ring
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · have h0 : (g₀ 0 : ℝ) = a := by simp [g₀]
        have h1 : (g₁ 0 : ℝ) = a := by
          dsimp only [g₁]
          simp
        change γ ⟨(1 - (s : ℝ)) * (g₀ 0 : ℝ) + (s : ℝ) * (g₁ 0 : ℝ), _⟩ = subPath γ a c 0
        rw [(subPath γ a c).source]
        congr 1; apply Subtype.ext
        change (1 - (s : ℝ)) * (g₀ 0 : ℝ) + (s : ℝ) * (g₁ 0 : ℝ) = a
        rw [h0, h1]; ring
      · have h0 : (g₀ 1 : ℝ) = c := by simp [g₀]
        have h1 : (g₁ 1 : ℝ) = c := by
          dsimp only [g₁]
          split_ifs with h
          · exfalso; norm_num at h
          · norm_num
        change γ ⟨(1 - (s : ℝ)) * (g₀ 1 : ℝ) + (s : ℝ) * (g₁ 1 : ℝ), _⟩ = subPath γ a c 1
        rw [(subPath γ a c).target]
        congr 1; apply Subtype.ext
        change (1 - (s : ℝ)) * (g₀ 1 : ℝ) + (s : ℝ) * (g₁ 1 : ℝ) = c
        rw [h0, h1]; ring
  }⟩

private theorem lift_loop_nullhomotopic {X : Type*} [TopologicalSpace X]
    {S : Set X} [SimplyConnectedSpace S] {x₀ : X} (hx₀ : x₀ ∈ S)
    (γ : Path x₀ x₀) (hγ : ∀ t : I, γ t ∈ S) :
    γ.Homotopic (Path.refl x₀) := by
  let xS : S := ⟨x₀, hx₀⟩
  let γS : Path xS xS :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk hγ
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have hhom : γS.Homotopic (Path.refl xS) :=
    SimplyConnectedSpace.paths_homotopic γS (Path.refl xS)
  have hmap : (γS.map continuous_subtype_val).Homotopic
      ((Path.refl xS).map continuous_subtype_val) :=
    hhom.map ⟨Subtype.val, continuous_subtype_val⟩
  have h1 : γS.map continuous_subtype_val = γ := by ext t; rfl
  have h2 : (Path.refl xS).map continuous_subtype_val = Path.refl x₀ := by ext t; rfl
  rwa [h1, h2] at hmap

/-- Seifert–van Kampen theorem for simply connected spaces: if `X` is covered by two
open simply connected sets `U, V` whose intersection `U ∩ V` is path-connected, then
`X` is simply connected. -/
theorem simplyConnectedSpace_of_two_open_simplyConnected
    {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hU_sc : SimplyConnectedSpace U) (hV_sc : SimplyConnectedSpace V)
    (hUV_pc : IsPathConnected (U ∩ V)) :
    SimplyConnectedSpace X := by
  obtain ⟨x₀, hx₀U, hx₀V⟩ := hUV_pc.nonempty
  have hX_pc : PathConnectedSpace X := by
    refine ⟨⟨x₀⟩, fun a b => ?_⟩
    have join_x₀ : ∀ z : X, Joined x₀ z := by
      intro z
      have hz : z ∈ U ∪ V := hUV ▸ mem_univ z
      rcases hz with hzU | hzV
      · have : PathConnectedSpace U := inferInstance
        obtain ⟨p⟩ := PathConnectedSpace.joined (⟨x₀, hx₀U⟩ : U) ⟨z, hzU⟩
        exact ⟨p.map continuous_subtype_val⟩
      · have : PathConnectedSpace V := inferInstance
        obtain ⟨p⟩ := PathConnectedSpace.joined (⟨x₀, hx₀V⟩ : V) ⟨z, hzV⟩
        exact ⟨p.map continuous_subtype_val⟩
    exact (join_x₀ a).symm.trans (join_x₀ b)
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hX_pc, fun x γ => ?_⟩
  suffices hbase : ∀ η : Path x₀ x₀, η.Homotopic (Path.refl x₀) by
    obtain ⟨α⟩ := PathConnectedSpace.joined x₀ x
    have h1 : (α.trans (γ.trans α.symm)).Homotopic (Path.refl x₀) := hbase _
    have h2 : (α.symm.trans (α.trans (γ.trans α.symm))).Homotopic
        (α.symm.trans (Path.refl x₀)) :=
      (Path.Homotopic.refl α.symm).hcomp h1
    have h3 : (α.symm.trans (α.trans (γ.trans α.symm))).Homotopic (γ.trans α.symm) := by
      have ha := (Path.Homotopic.trans_assoc α.symm α (γ.trans α.symm)).symm
      have hb := (Path.Homotopic.symm_trans α).hcomp (Path.Homotopic.refl (γ.trans α.symm))
      have hc := Path.Homotopic.refl_trans (γ.trans α.symm)
      exact ha.trans (hb.trans hc)
    have h4 : (γ.trans α.symm).Homotopic α.symm :=
      h3.symm.trans (h2.trans (Path.Homotopic.trans_refl α.symm))
    have h5 : ((γ.trans α.symm).trans α).Homotopic (α.symm.trans α) :=
      h4.hcomp (Path.Homotopic.refl α)
    have h6 : ((γ.trans α.symm).trans α).Homotopic γ := by
      have ha := Path.Homotopic.trans_assoc γ α.symm α
      have hb := (Path.Homotopic.refl γ).hcomp (Path.Homotopic.symm_trans α)
      have hc := Path.Homotopic.trans_refl γ
      exact ha.trans (hb.trans hc)
    exact h6.symm.trans (h5.trans (Path.Homotopic.symm_trans α))
  intro η
  let c : Bool → Set I := fun b => if b then η ⁻¹' U else η ⁻¹' V
  have hc_open : ∀ b, IsOpen (c b) := fun b => by
    cases b
    · exact hV.preimage η.continuous
    · exact hU.preimage η.continuous
  have hc_cover : (Set.univ : Set I) ⊆ ⋃ b : Bool, c b := by
    intro t _
    have ht : η t ∈ U ∪ V := hUV ▸ mem_univ (η t)
    rcases ht with htU | htV
    · exact mem_iUnion.mpr ⟨true, htU⟩
    · exact mem_iUnion.mpr ⟨false, htV⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc_open hc_cover
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hstep_lt : (1 : ℝ) / (M : ℝ) < δ := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : 1 < δ * (N : ℝ) := by
      rwa [div_lt_iff₀ hδ_pos, mul_comm] at hN
    have hM_gt : (N : ℝ) < (M : ℝ) := by simp [M]
    nlinarith
  let grid : ℕ → I := fun k =>
    ⟨min 1 ((k : ℝ) / (M : ℝ)), by
      constructor
      · exact le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) hM_pos.le)
      · exact min_le_left _ _⟩
  have hgrid_zero : grid 0 = 0 := by apply Subtype.ext; simp [grid]
  have hgrid_M : grid M = 1 := by
    apply Subtype.ext
    simp [grid]
  have hseg_cover : ∀ k < M,
      (∀ t : I, subPath η (grid k) (grid (k + 1)) t ∈ U) ∨
      (∀ t : I, subPath η (grid k) (grid (k + 1)) t ∈ V) := by
    intro k hk
    obtain ⟨b, hb⟩ := hδ (grid k) (mem_univ _)
    have hmem : ∀ t : I,
        ⟨(1 - (t : ℝ)) * (grid k : ℝ) + (t : ℝ) * (grid (k + 1) : ℝ), by
          have := (grid k).2.1; have := (grid k).2.2
          have := (grid (k + 1)).2.1; have := (grid (k + 1)).2.2
          have := t.2.1; have := t.2.2; constructor <;> nlinarith⟩ ∈ Metric.ball (grid k) δ := by
      intro t
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hk1 : (k + 1 : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hM_pos]
        exact_mod_cast hk
      have hk0 : (k : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hM_pos]
        exact_mod_cast hk.le
      have hgk : (grid k : ℝ) = (k : ℝ) / (M : ℝ) := min_eq_right hk0
      have hgk1 : (grid (k + 1) : ℝ) = (k + 1 : ℝ) / (M : ℝ) := by
        simp only [grid, Nat.cast_add, Nat.cast_one]
        exact min_eq_right hk1
      have hdiff : ((1 - (t : ℝ)) * (grid k : ℝ) + (t : ℝ) * (grid (k + 1) : ℝ)) -
          (grid k : ℝ) = (t : ℝ) * (1 / (M : ℝ)) := by
        rw [hgk, hgk1]; ring
      change |_| < δ
      rw [hdiff, abs_of_nonneg (mul_nonneg t.2.1 (div_nonneg zero_le_one hM_pos.le))]
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      calc (t : ℝ) * (1 / (M : ℝ))
          ≤ 1 * (1 / (M : ℝ)) := mul_le_mul_of_nonneg_right ht1 (div_nonneg zero_le_one hM_pos.le)
        _ = 1 / (M : ℝ) := one_mul _
        _ < δ := hstep_lt
    cases b
    · right; intro t; exact hb (hmem t)
    · left; intro t; exact hb (hmem t)
  have choose_path : ∀ z : X,
      ∃ p : Path x₀ z, (z ∈ U → ∀ t, p t ∈ U) ∧ (z ∈ V → ∀ t, p t ∈ V) := by
    intro z
    by_cases hzU : z ∈ U
    · by_cases hzV : z ∈ V
      · obtain ⟨p, hp⟩ := hUV_pc.joinedIn x₀ ⟨hx₀U, hx₀V⟩ z ⟨hzU, hzV⟩
        exact ⟨p, fun _ t => (hp t).1, fun _ t => (hp t).2⟩
      · have : PathConnectedSpace U := inferInstance
        obtain ⟨p⟩ := PathConnectedSpace.joined (⟨x₀, hx₀U⟩ : U) ⟨z, hzU⟩
        exact ⟨p.map continuous_subtype_val, fun _ t => (p t).2, fun h => (hzV h).elim⟩
    · have hzV : z ∈ V := by
        have := hUV ▸ mem_univ z
        exact this.resolve_left hzU
      have : PathConnectedSpace V := inferInstance
      obtain ⟨p⟩ := PathConnectedSpace.joined (⟨x₀, hx₀V⟩ : V) ⟨z, hzV⟩
      exact ⟨p.map continuous_subtype_val, fun h => (hzU h).elim, fun _ t => (p t).2⟩
  have hind : ∀ k ≤ M, ∀ p : Path x₀ (η (grid k)),
      (η (grid k) ∈ U → ∀ t, p t ∈ U) → (η (grid k) ∈ V → ∀ t, p t ∈ V) →
      ((subPath η (grid 0) (grid k)).cast (by rw [hgrid_zero, η.source]) rfl).Homotopic p := by
    intro k
    induction k with
    | zero =>
      intro _ p hpU hpV
      have h0 : η (grid 0) = x₀ := by rw [hgrid_zero, η.source]
      have hsub : ((subPath η (grid 0) (grid 0)).cast h0.symm h0.symm).Homotopic (Path.refl x₀) := by
        refine lift_loop_nullhomotopic hx₀U _ fun t => ?_
        have : subPath η (grid 0) (grid 0) t = x₀ := by
          calc subPath η (grid 0) (grid 0) t = η 0 := by
                change η _ = η 0
                congr 1
                apply Subtype.ext
                change (1 - (t : ℝ)) * (grid 0 : ℝ) + (t : ℝ) * (grid 0 : ℝ) = 0
                simp [hgrid_zero]
            _ = x₀ := η.source
        simpa [this] using hx₀U
      have h0U : η (grid 0) ∈ U := by rw [h0]; exact hx₀U
      have hp_loop : (p.cast rfl h0.symm).Homotopic (Path.refl x₀) :=
        lift_loop_nullhomotopic hx₀U _ fun t => hpU h0U t
      have hcast := hsub.trans hp_loop.symm
      have helper : ∀ {b : X} (hb : b = x₀) {q₁ q₂ : Path x₀ b},
          (q₁.cast rfl hb.symm).Homotopic (q₂.cast rfl hb.symm) → q₁.Homotopic q₂ := by
        intro b hb q₁ q₂ h; cases hb; exact h
      exact helper h0 hcast
    | succ k ih =>
      intro hk p hpU hpV
      obtain ⟨pk, hpkU, hpkV⟩ := choose_path (η (grid k))
      have hprev := ih (Nat.le_of_succ_le hk) pk hpkU hpkV
      let seg := subPath η (grid k) (grid (k + 1))
      have hloop_null : (pk.trans (seg.trans p.symm)).Homotopic (Path.refl x₀) := by
        rcases hseg_cover k hk with hsegU | hsegV
        · have hkU : η (grid k) ∈ U := by simpa [seg] using hsegU 0
          have hk1U : η (grid (k + 1)) ∈ U := by simpa [seg] using hsegU 1
          refine lift_loop_nullhomotopic hx₀U _ fun t => ?_
          rw [Path.trans_apply]
          split_ifs
          · exact hpkU hkU _
          · rw [Path.trans_apply]
            split_ifs
            · exact hsegU _
            · exact hpU hk1U _
        · have hkV : η (grid k) ∈ V := by simpa [seg] using hsegV 0
          have hk1V : η (grid (k + 1)) ∈ V := by simpa [seg] using hsegV 1
          refine lift_loop_nullhomotopic hx₀V _ fun t => ?_
          rw [Path.trans_apply]
          split_ifs
          · exact hpkV hkV _
          · rw [Path.trans_apply]
            split_ifs
            · exact hsegV _
            · exact hpV hk1V _
      have hstep : (pk.trans seg).Homotopic p := by
        have h1 : ((pk.trans seg).trans p.symm).Homotopic (Path.refl x₀) :=
          (Path.Homotopic.trans_assoc pk seg p.symm).trans hloop_null
        have h2 : (((pk.trans seg).trans p.symm).trans p).Homotopic ((Path.refl x₀).trans p) :=
          h1.hcomp (Path.Homotopic.refl p)
        have h3 : (((pk.trans seg).trans p.symm).trans p).Homotopic (pk.trans seg) :=
          (Path.Homotopic.trans_assoc (pk.trans seg) p.symm p).trans
            (((Path.Homotopic.refl (pk.trans seg)).hcomp (Path.Homotopic.symm_trans p)).trans
              (Path.Homotopic.trans_refl _))
        exact h3.symm.trans (h2.trans (Path.Homotopic.refl_trans p))
      have hsplit : (subPath η (grid 0) (grid (k + 1))).Homotopic
          ((subPath η (grid 0) (grid k)).trans seg) :=
        path_homotopic_split η (grid 0) (grid k) (grid (k + 1))
      have hcast_split :
          ((subPath η (grid 0) (grid (k + 1))).cast (by rw [hgrid_zero, η.source]) rfl).Homotopic
          (((subPath η (grid 0) (grid k)).cast (by rw [hgrid_zero, η.source]) rfl).trans seg) := by
        have helper : ∀ {a a' b c : X} (ha : a' = a) {q₁ : Path a c} {q₂ : Path a b} {r : Path b c},
            q₁.Homotopic (q₂.trans r) → (q₁.cast ha rfl).Homotopic ((q₂.cast ha rfl).trans r) := by
          intro a a' b c ha q₁ q₂ r h; cases ha; exact h
        exact helper (by rw [hgrid_zero, η.source]) hsplit
      exact hcast_split.trans ((hprev.hcomp (Path.Homotopic.refl seg)).trans hstep)
  have hM_eq : η (grid M) = x₀ := by rw [hgrid_M, η.target]
  let pM : Path x₀ (η (grid M)) := (Path.refl x₀).cast rfl hM_eq
  have hfinal := hind M le_rfl pM (fun _ _ => hx₀U) (fun _ _ => hx₀V)
  have hη_eq : ((subPath η (grid 0) (grid M)).cast (by rw [hgrid_zero, η.source]) hM_eq.symm) = η := by
    ext t
    change η ⟨(1 - (t : ℝ)) * (grid 0 : ℝ) + (t : ℝ) * (grid M : ℝ), _⟩ = η t
    congr 1; apply Subtype.ext; simp [hgrid_zero, hgrid_M]
  have hfinal' : ((subPath η (grid 0) (grid M)).cast (by rw [hgrid_zero, η.source]) hM_eq.symm).Homotopic
      (Path.refl x₀) := by
    have helper : ∀ {b : X} (hb : b = x₀) {q : Path x₀ b},
        q.Homotopic ((Path.refl x₀).cast rfl hb) → (q.cast rfl hb.symm).Homotopic (Path.refl x₀) := by
      intro b hb q h; cases hb; exact h
    exact helper hM_eq hfinal
  rwa [hη_eq] at hfinal'

private noncomputable def unitVec0 (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (Pi.single 0 1)

private lemma unitVec0_norm (n : ℕ) : ‖unitVec0 n‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [unitVec0]

private lemma unitVec0_apply_zero (n : ℕ) : unitVec0 n 0 = 1 := by
  simp [unitVec0]

/-- Every unit sphere `S^n ⊂ ℝ^{n+1}` with `n ≥ 2` is simply connected. -/
theorem simplyConnectedSpace_sphere_euclidean {n : ℕ} (hn : 2 ≤ n) :
    SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let v : E := unitVec0 n
  have hv : ‖v‖ = 1 := unitVec0_norm n
  let N : Metric.sphere (0 : E) 1 := ⟨v, by simp [hv]⟩
  let S : Metric.sphere (0 : E) 1 := -N
  have hNS : N ≠ S := by
    intro h
    have h0 := congrArg (fun x : Metric.sphere (0 : E) 1 => x.1 0) h
    have hN0 : N.1 0 = 1 := unitVec0_apply_zero n
    have hS0 : S.1 0 = -1 := by
      change -(N.1 0) = -1
      rw [hN0]
    linarith
  let U : Set (Metric.sphere (0 : E) 1) := {N}ᶜ
  let V : Set (Metric.sphere (0 : E) 1) := {S}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hV : IsOpen V := isOpen_compl_singleton
  have hUV : U ∪ V = Set.univ := by
    ext x
    simp only [U, V, mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    by_cases hx : x = N
    · right; rwa [hx]
    · left; exact hx
  let stN := stereographic hv
  have hstN_src : stN.source = U := stereographic_source hv
  have hstN_tgt : stN.target = Set.univ := stereographic_target hv
  let eU : U ≃ₜ (ℝ ∙ v)ᗮ :=
    (Homeomorph.setCongr hstN_src.symm).trans
      ((stN.toHomeomorphSourceTarget).trans
        ((Homeomorph.setCongr hstN_tgt).trans (Homeomorph.Set.univ _)))
  have hU_contract : ContractibleSpace U := eU.contractibleSpace
  have hU_sc : SimplyConnectedSpace U := SimplyConnectedSpace.ofContractible U
  have hv_neg : ‖-v‖ = 1 := by simp [hv]
  let stS := stereographic hv_neg
  have hstS_src : stS.source = V := by
    have : (⟨-v, by simp [hv_neg]⟩ : Metric.sphere (0 : E) 1) = S := by ext; rfl
    rw [stereographic_source hv_neg, this]
  have hstS_tgt : stS.target = Set.univ := stereographic_target hv_neg
  let eV : V ≃ₜ (ℝ ∙ (-v))ᗮ :=
    (Homeomorph.setCongr hstS_src.symm).trans
      ((stS.toHomeomorphSourceTarget).trans
        ((Homeomorph.setCongr hstS_tgt).trans (Homeomorph.Set.univ _)))
  have hV_contract : ContractibleSpace V := eV.contractibleSpace
  have hV_sc : SimplyConnectedSpace V := SimplyConnectedSpace.ofContractible V
  have hrank : 1 < Module.rank ℝ (ℝ ∙ v)ᗮ := by
    have hfin : Module.finrank ℝ (ℝ ∙ v)ᗮ = n := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
      have h2 : Module.finrank ℝ E = n + 1 := finrank_euclideanSpace_fin
      have h3 : Module.finrank ℝ (ℝ ∙ v) = 1 := by
        rw [finrank_span_singleton]
        intro h0; simp [h0] at hv
      omega
    rw [← Module.finrank_eq_rank, hfin]
    exact_mod_cast (by omega : 1 < n)
  have hpc_compl : IsPathConnected ({0}ᶜ : Set (ℝ ∙ v)ᗮ) :=
    isPathConnected_compl_singleton_of_one_lt_rank hrank 0
  have himg : Subtype.val '' (eU.symm '' ({0}ᶜ : Set (ℝ ∙ v)ᗮ)) = U ∩ V := by
    ext x
    constructor
    · rintro ⟨u, ⟨w, hw, huw⟩, rfl⟩
      refine ⟨u.2, ?_⟩
      intro hxS
      have heU_S : eU ⟨S, hNS.symm⟩ = 0 := by
        change stN S = 0
        exact stereographic_apply_neg N
      have hux : eU.symm w = ⟨S, hNS.symm⟩ := by
        rw [huw]; exact Subtype.ext hxS
      have hw0 : w = 0 := by
        calc w = eU (eU.symm w) := (eU.apply_symm_apply w).symm
          _ = eU ⟨S, hNS.symm⟩ := congrArg eU hux
          _ = 0 := heU_S
      exact hw hw0
    · rintro ⟨hxU, hxV⟩
      refine ⟨⟨x, hxU⟩, ⟨eU ⟨x, hxU⟩, ?_, eU.symm_apply_apply _⟩, rfl⟩
      intro h0
      have heU_S : eU ⟨S, hNS.symm⟩ = 0 := by
        change stN S = 0
        exact stereographic_apply_neg N
      have hEq : (⟨x, hxU⟩ : U) = ⟨S, hNS.symm⟩ := eU.injective (h0.trans heU_S.symm)
      exact hxV (congrArg Subtype.val hEq)
  have hUV_pc : IsPathConnected (U ∩ V) := by
    rw [← himg]
    exact (hpc_compl.image eU.symm.continuous).image continuous_subtype_val
  exact simplyConnectedSpace_of_two_open_simplyConnected hU hV hUV hU_sc hV_sc hUV_pc

theorem simplyConnectedSpace_S2 : SimplyConnectedSpace S2 :=
  simplyConnectedSpace_sphere_euclidean (n := 2) (by decide)

theorem simplyConnectedSpace_S3 : SimplyConnectedSpace S3 :=
  simplyConnectedSpace_sphere_euclidean (n := 3) (by decide)

end SimplyConnectedSpheres

/-! ## Section 2: Fundamental groups of `S³`, `S¹ × S²`, and `L(p, q)` -/

section FundamentalGroups

private theorem rotS3_zero (x : S3) : rotS3 0 0 x = x := by
  apply Subtype.ext; ext i; change rot4 0 0 x.1 i = x.1 i
  fin_cases i <;> simp [rot4]

private theorem rotS3_add (a₁ a₂ b₁ b₂ : ℝ) (x : S3) :
    rotS3 (a₁ + b₁) (a₂ + b₂) x = rotS3 a₁ a₂ (rotS3 b₁ b₂ x) := by
  apply Subtype.ext; ext i
  change rot4 (a₁ + b₁) (a₂ + b₂) x.1 i = rot4 a₁ a₂ (rot4 b₁ b₂ x.1) i
  fin_cases i <;> simp [rot4, Real.cos_add, Real.sin_add] <;> ring

private theorem rotS3_periodic (m₁ m₂ : ℤ) (a₁ a₂ : ℝ) (x : S3) :
    rotS3 (a₁ + m₁ * (2 * Real.pi)) (a₂ + m₂ * (2 * Real.pi)) x = rotS3 a₁ a₂ x := by
  apply Subtype.ext; ext i
  change rot4 (a₁ + m₁ * (2 * Real.pi)) (a₂ + m₂ * (2 * Real.pi)) x.1 i = rot4 a₁ a₂ x.1 i
  fin_cases i <;> simp [rot4, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem lensStep_add (p q : ℕ) [NeZero p] (k₁ k₂ : ZMod p) (x : S3) :
    lensStep p q (k₁ + k₂) x = lensStep p q k₁ (lensStep p q k₂ x) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  unfold lensStep
  rw [← rotS3_add]
  have hdiv : ((k₁ + k₂).val : ℤ) + ((k₁.val + k₂.val) / p : ℕ) * (p : ℤ) =
      (k₁.val : ℤ) + (k₂.val : ℤ) := by
    have h := Nat.mod_add_div (k₁.val + k₂.val) p
    rw [ZMod.val_add]
    exact_mod_cast (by linarith : (k₁.val + k₂.val) % p + (k₁.val + k₂.val) / p * p =
      k₁.val + k₂.val)
  have hdivR : (((k₁ + k₂).val : ℝ) + (((k₁.val + k₂.val) / p : ℕ) : ℝ) * (p : ℝ)) =
      (k₁.val : ℝ) + (k₂.val : ℝ) := by exact_mod_cast hdiv
  let m : ℤ := -(((k₁.val + k₂.val) / p : ℕ) : ℤ)
  have h1 : 2 * Real.pi * ((k₁ + k₂).val : ℝ) / (p : ℝ) =
      (2 * Real.pi * (k₁.val : ℝ) / (p : ℝ) + 2 * Real.pi * (k₂.val : ℝ) / (p : ℝ)) +
        (m : ℝ) * (2 * Real.pi) := by
    simp only [m, Int.cast_neg, Int.cast_natCast]
    field_simp [hp]
    linarith
  have h2 : 2 * Real.pi * ((k₁ + k₂).val : ℝ) * (q : ℝ) / (p : ℝ) =
      (2 * Real.pi * (k₁.val : ℝ) * (q : ℝ) / (p : ℝ) +
        2 * Real.pi * (k₂.val : ℝ) * (q : ℝ) / (p : ℝ)) +
        ((m * (q : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [m, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    field_simp [hp]
    nlinarith
  rw [h1, h2]
  exact rotS3_periodic m (m * (q : ℤ)) _ _ x

/-- Additive `ZMod p` action on `S³` underlying `LensSpace p q`. -/
@[instance_reducible] def lensAddAction (p q : ℕ) [NeZero p] : AddAction (ZMod p) S3 where
  vadd := lensStep p q
  zero_vadd x := by
    change lensStep p q 0 x = x
    simp only [lensStep, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div]
    exact rotS3_zero x
  add_vadd := lensStep_add p q

private theorem cos_two_pi_mul_div_eq_one {p m : ℕ} [NeZero p]
    (h : Real.cos (2 * Real.pi * (m : ℝ) / (p : ℝ)) = 1) : p ∣ m := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  rw [Real.cos_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hm : (m : ℝ) = (k : ℝ) * (p : ℝ) := by
    have h1 : (2 * Real.pi) * ((m : ℝ) / (p : ℝ)) = (2 * Real.pi) * (k : ℝ) := by
      rw [← mul_div_assoc]; linarith
    have h2 : (m : ℝ) / (p : ℝ) = (k : ℝ) := mul_left_cancel₀ h2pi h1
    exact (div_eq_iff hp_pos.ne').mp h2
  have hk_nonneg : 0 ≤ k := by
    by_contra hklt
    push Not at hklt
    have : (k : ℝ) * (p : ℝ) < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hklt) hp_pos
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nonneg
  have hmN : m = p * n := by
    have : (m : ℝ) = ((p * n : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      push_cast at hm
      linarith
    exact_mod_cast this
  exact ⟨n, hmN⟩

/-- For coprime `(p, q)`, the `ZMod p` action on `S³` is free. -/
theorem lensStep_free {p q : ℕ} [NeZero p] (hc : Nat.Coprime p q)
    {k : ZMod p} {x : S3} (h : lensStep p q k x = x) : k = 0 := by
  have hx : ‖x.1‖ = 1 := by simp
  have hsq : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq x.1
    rw [hx, one_pow] at h1
    simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
  have h0 := congrArg (fun y : S3 => y.1 0) h
  have h1 := congrArg (fun y : S3 => y.1 1) h
  have h2 := congrArg (fun y : S3 => y.1 2) h
  have h3 := congrArg (fun y : S3 => y.1 3) h
  change Real.cos (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * x.1 0 -
    Real.sin (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * x.1 1 = x.1 0 at h0
  change Real.sin (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * x.1 0 +
    Real.cos (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * x.1 1 = x.1 1 at h1
  change Real.cos (2 * Real.pi * (k.val : ℝ) * (q : ℝ) / (p : ℝ)) * x.1 2 -
    Real.sin (2 * Real.pi * (k.val : ℝ) * (q : ℝ) / (p : ℝ)) * x.1 3 = x.1 2 at h2
  change Real.sin (2 * Real.pi * (k.val : ℝ) * (q : ℝ) / (p : ℝ)) * x.1 2 +
    Real.cos (2 * Real.pi * (k.val : ℝ) * (q : ℝ) / (p : ℝ)) * x.1 3 = x.1 3 at h3
  have hdvd : p ∣ k.val := by
    by_cases hA : 0 < x.1 0 ^ 2 + x.1 1 ^ 2
    · have hcos : Real.cos (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) = 1 := by
        have hdot : Real.cos (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (x.1 0 ^ 2 + x.1 1 ^ 2) =
            1 * (x.1 0 ^ 2 + x.1 1 ^ 2) := by
          calc Real.cos (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * (x.1 0 ^ 2 + x.1 1 ^ 2)
              = x.1 0 * (Real.cos (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * x.1 0 -
                  Real.sin (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * x.1 1) +
                x.1 1 * (Real.sin (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * x.1 0 +
                  Real.cos (2 * Real.pi * (k.val : ℝ) / (p : ℝ)) * x.1 1) := by ring
            _ = 1 * (x.1 0 ^ 2 + x.1 1 ^ 2) := by rw [h0, h1]; ring
        exact mul_right_cancel₀ hA.ne' hdot
      exact cos_two_pi_mul_div_eq_one hcos
    · have hB : 0 < x.1 2 ^ 2 + x.1 3 ^ 2 := by
        nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
      have hcos : Real.cos (2 * Real.pi * ((k.val * q : ℕ) : ℝ) / (p : ℝ)) = 1 := by
        have hdot : Real.cos (2 * Real.pi * (k.val : ℝ) * (q : ℝ) / (p : ℝ)) *
            (x.1 2 ^ 2 + x.1 3 ^ 2) = 1 * (x.1 2 ^ 2 + x.1 3 ^ 2) := by
          calc Real.cos (2 * Real.pi * (k.val : ℝ) * (q : ℝ) / (p : ℝ)) * (x.1 2 ^ 2 + x.1 3 ^ 2)
              = x.1 2 * (Real.cos (2 * Real.pi * (k.val : ℝ) * (q : ℝ) / (p : ℝ)) * x.1 2 -
                  Real.sin (2 * Real.pi * (k.val : ℝ) * (q : ℝ) / (p : ℝ)) * x.1 3) +
                x.1 3 * (Real.sin (2 * Real.pi * (k.val : ℝ) * (q : ℝ) / (p : ℝ)) * x.1 2 +
                  Real.cos (2 * Real.pi * (k.val : ℝ) * (q : ℝ) / (p : ℝ)) * x.1 3) := by ring
            _ = 1 * (x.1 2 ^ 2 + x.1 3 ^ 2) := by rw [h2, h3]; ring
        have hc1 : Real.cos (2 * Real.pi * (k.val : ℝ) * (q : ℝ) / (p : ℝ)) = 1 :=
          mul_right_cancel₀ hB.ne' hdot
        simpa [Nat.cast_mul, mul_assoc] using hc1
      exact hc.dvd_of_dvd_mul_right (cos_two_pi_mul_div_eq_one hcos)
  have hk_lt : k.val < p := ZMod.val_lt k
  have hk_zero : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hk_lt
  exact (ZMod.val_eq_zero k).mp hk_zero

/-- For coprime `(p, q)`, the quotient map `S³ → L(p, q)` is a `ZMod p` covering map. -/
theorem isAddQuotientCoveringMap_lens (p q : ℕ) [NeZero p] (hc : Nat.Coprime p q) :
    letI : AddAction (ZMod p) S3 := lensAddAction p q
    IsAddQuotientCoveringMap (Quotient.mk (lensSetoid p q)) (ZMod p) := by
  let : AddAction (ZMod p) S3 := lensAddAction p q
  have hcont_step : ∀ k : ZMod p, Continuous (fun x : S3 => k +ᵥ x) := by
    intro k
    refine Continuous.subtype_mk ?_ _
    unfold rot4
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (continuous_const.mul ((continuous_apply 0).comp
        ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp continuous_subtype_val))).sub
        (continuous_const.mul ((continuous_apply 1).comp
          ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp continuous_subtype_val)))
    · exact (continuous_const.mul ((continuous_apply 0).comp
        ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp continuous_subtype_val))).add
        (continuous_const.mul ((continuous_apply 1).comp
          ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp continuous_subtype_val)))
    · exact (continuous_const.mul ((continuous_apply 2).comp
        ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp continuous_subtype_val))).sub
        (continuous_const.mul ((continuous_apply 3).comp
          ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp continuous_subtype_val)))
    · exact (continuous_const.mul ((continuous_apply 2).comp
        ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp continuous_subtype_val))).add
        (continuous_const.mul ((continuous_apply 3).comp
          ((EuclideanSpace.equiv (Fin 4) ℝ).continuous.comp continuous_subtype_val)))
  refine
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      continuous_const_vadd := hcont_step
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => by
        rw [Quotient.eq]
        change (∃ k : ZMod p, lensStep p q k e₁ = e₂) ↔ ∃ k : ZMod p, k +ᵥ e₂ = e₁
        constructor
        · rintro ⟨k, rfl⟩
          refine ⟨-k, ?_⟩
          change lensStep p q (-k) (lensStep p q k e₁) = e₁
          rw [← lensStep_add, neg_add_cancel]
          simp [lensStep, rotS3_zero]
        · rintro ⟨k, rfl⟩
          refine ⟨-k, ?_⟩
          change lensStep p q (-k) (lensStep p q k e₂) = e₂
          rw [← lensStep_add, neg_add_cancel]
          simp [lensStep, rotS3_zero]
      disjoint := fun e => by
        have hsep : ∀ k : ZMod p, k ≠ 0 →
            ∃ U : Set S3, IsOpen U ∧ e ∈ U ∧ Disjoint ((k +ᵥ ·) '' U) U := by
          intro k hk
          have hne : k +ᵥ e ≠ e := fun heq => hk (lensStep_free hc heq)
          obtain ⟨V, U₀, hV, hU₀, hkeV, heU₀, hdisj⟩ := t2_separation hne
          let W := U₀ ∩ (k +ᵥ ·) ⁻¹' V
          refine ⟨W, hU₀.inter (hV.preimage (hcont_step k)), ⟨heU₀, hkeV⟩, ?_⟩
          refine Set.disjoint_left.mpr ?_
          rintro y ⟨x, hxW, rfl⟩ hyW
          exact Set.disjoint_left.mp hdisj hxW.2 hyW.1
        choose U hU_open hU_mem hU_disj using hsep
        let Uall : Set S3 := ⋂ (k : ZMod p) (hk : k ≠ 0), U k hk
        have hUall_open : IsOpen Uall :=
          isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun hk => hU_open k hk
        have hUall_mem : e ∈ Uall :=
          mem_iInter.mpr fun k => mem_iInter.mpr fun hk => hU_mem k hk
        refine ⟨Uall, hUall_open.mem_nhds hUall_mem, fun k hne => ?_⟩
        by_contra hk
        obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := hne
        have hx' : x ∈ U k hk := (mem_iInter.mp (mem_iInter.mp hx k) hk)
        have hy' : k +ᵥ x ∈ U k hk := (mem_iInter.mp (mem_iInter.mp hy k) hk)
        exact Set.disjoint_left.mp (hU_disj k hk) ⟨x, hx', rfl⟩ hy' }

/-- Fundamental group of the lens space `L(p, q)` is isomorphic to `(Multiplicative (ZMod p))ᵐᵒᵖ`
for `p ≥ 1` and `Nat.Coprime p q`. -/
def fundamentalGroup_lensSpace (p q : ℕ) [NeZero p] (hc : Nat.Coprime p q)
    (e : S3) :
    FundamentalGroup (LensSpace p q) (Quotient.mk (lensSetoid p q) e) ≃*
      (Multiplicative (ZMod p))ᵐᵒᵖ :=
  letI : AddAction (ZMod p) S3 := lensAddAction p q
  letI : SimplyConnectedSpace S3 := simplyConnectedSpace_S3
  (isAddQuotientCoveringMap_lens p q hc).fundamentalGroupEquiv ⟨e, rfl⟩

/-- A homeomorphism induces an isomorphism of fundamental groups. -/
def fundamentalGroupEquivOfHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) where
  toFun := FundamentalGroup.map ⟨e, e.continuous⟩ x
  invFun := FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x)
  left_inv γ := by
    rw [FundamentalGroup.mapOfEq_apply]
    ext
    change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map γ.asHom ⟨e, e.continuous⟩)
      ⟨e.symm, e.symm.continuous⟩).cast (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm = γ.asHom
    obtain ⟨p, hp⟩ := Quotient.exists_rep γ.asHom
    rw [← hp]
    apply Quotient.sound
    change Path.Homotopic (((p.map e.continuous).map e.symm.continuous).cast
      (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm) p
    have h : ((p.map e.continuous).map e.symm.continuous).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm = p := by
      ext t; exact e.symm_apply_apply (p t)
    rw [h]
  right_inv γ := by
    rw [FundamentalGroup.mapOfEq_apply]
    ext
    change Path.Homotopic.Quotient.map
      ((Path.Homotopic.Quotient.map γ.asHom ⟨e.symm, e.symm.continuous⟩).cast
        (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm)
      ⟨e, e.continuous⟩ = γ.asHom
    obtain ⟨p, hp⟩ := Quotient.exists_rep γ.asHom
    rw [← hp]
    apply Quotient.sound
    change Path.Homotopic (((p.map e.symm.continuous).cast
      (e.symm_apply_apply x).symm (e.symm_apply_apply x).symm).map e.continuous) p
    have h : ((p.map e.symm.continuous).cast (e.symm_apply_apply x).symm
        (e.symm_apply_apply x).symm).map e.continuous = p := by
      ext t; exact e.apply_symm_apply (p t)
    rw [h]
  map_mul' a b := map_mul (FundamentalGroup.map ⟨e, e.continuous⟩ x) a b

/-- Fundamental group of `S¹ × S²` is isomorphic to `Multiplicative ℤ`. -/
def fundamentalGroup_S1xS2 (x : S1xS2) :
    FundamentalGroup S1xS2 x ≃* Multiplicative ℤ := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  haveI : SimplyConnectedSpace S2 := simplyConnectedSpace_S2
  let proj₁ : FundamentalGroup S1xS2 x →* FundamentalGroup S1 x.1 :=
    FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ x
  let incl₁ : FundamentalGroup S1 x.1 →* FundamentalGroup S1xS2 x :=
    FundamentalGroup.map ⟨fun u => (u, x.2), continuous_id.prodMk continuous_const⟩ x.1
  have hbij : Function.Bijective proj₁ := by
    constructor
    · intro a b hab
      ext
      obtain ⟨pa, hpa⟩ := Quotient.exists_rep a.asHom
      obtain ⟨pb, hpb⟩ := Quotient.exists_rep b.asHom
      have hab' : Path.Homotopic.Quotient.map a.asHom ⟨Prod.fst, continuous_fst⟩ =
          Path.Homotopic.Quotient.map b.asHom ⟨Prod.fst, continuous_fst⟩ :=
        congrArg CategoryTheory.End.asHom hab
      rw [← hpa, ← hpb] at hab' ⊢
      have h1 : (pa.map continuous_fst).Homotopic (pb.map continuous_fst) :=
        Quotient.exact hab'
      have h2 : (pa.map continuous_snd).Homotopic (pb.map continuous_snd) :=
        SimplyConnectedSpace.paths_homotopic _ _
      obtain ⟨F1⟩ := h1
      obtain ⟨F2⟩ := h2
      apply Quotient.sound
      exact ⟨{
        toFun := fun q => (F1 q, F2 q)
        continuous_toFun := F1.continuous.prodMk F2.continuous
        map_zero_left := fun t => Prod.ext (F1.map_zero_left t) (F2.map_zero_left t)
        map_one_left := fun t => Prod.ext (F1.map_one_left t) (F2.map_one_left t)
        prop' := fun s t ht => Prod.ext (F1.prop' s t ht) (F2.prop' s t ht)
      }⟩
    · intro c
      refine ⟨incl₁ c, ?_⟩
      ext
      obtain ⟨pc, hpc⟩ := Quotient.exists_rep c.asHom
      change Path.Homotopic.Quotient.map
        (Path.Homotopic.Quotient.map c.asHom ⟨fun u => (u, x.2), continuous_id.prodMk continuous_const⟩)
        ⟨Prod.fst, continuous_fst⟩ = c.asHom
      rw [← hpc]
      apply Quotient.sound
      change Path.Homotopic
        ((pc.map (continuous_id.prodMk (continuous_const : Continuous fun _ : S1 => x.2))).map continuous_fst) pc
      have : (pc.map (continuous_id.prodMk (continuous_const : Continuous fun _ : S1 => x.2))).map
          continuous_fst = pc := by
        ext t; rfl
      rw [this]
  exact (MulEquiv.ofBijective proj₁ hbij).trans (AddCircle.windingNumberIso x.1)

/-- `S³` is not homeomorphic to any lens space `L(p, q)` with `p ≥ 2` and `gcd(p, q) = 1`. -/
theorem not_homeomorph_S3_lensSpace {p q : ℕ} [NeZero p] (hp : 2 ≤ p) (hc : Nat.Coprime p q) :
    ¬ Nonempty (S3 ≃ₜ LensSpace p q) := by
  rintro ⟨e⟩
  have : SimplyConnectedSpace S3 := simplyConnectedSpace_S3
  let x₀ : S3 := ⟨unitVec0 3, by simp [unitVec0_norm]⟩
  obtain ⟨e₀, he₀⟩ := Quotient.exists_rep (e x₀)
  have hiso : FundamentalGroup S3 x₀ ≃* (Multiplicative (ZMod p))ᵐᵒᵖ :=
    (fundamentalGroupEquivOfHomeomorph e x₀).trans
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl (e x₀))).trans
        (by rw [← he₀]; exact fundamentalGroup_lensSpace p q hc e₀))
  have heq : FundamentalGroup S3 x₀ ≃ ZMod p :=
    hiso.toEquiv.trans (MulOpposite.opEquiv.symm.trans Multiplicative.toAdd)
  have hsub : Subsingleton (ZMod p) := heq.symm.injective.subsingleton
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hle : Fintype.card (ZMod p) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

/-- `S¹ × S²` is not homeomorphic to any lens space `L(p, q)` with `p ≥ 2` and `gcd(p, q) = 1`. -/
theorem not_homeomorph_S1xS2_lensSpace {p q : ℕ} [NeZero p] (_hp : 2 ≤ p) (hc : Nat.Coprime p q) :
    ¬ Nonempty (S1xS2 ≃ₜ LensSpace p q) := by
  rintro ⟨e⟩
  let x₀ : S1xS2 := (0, ⟨unitVec0 2, by simp [unitVec0_norm]⟩)
  obtain ⟨e₀, he₀⟩ := Quotient.exists_rep (e x₀)
  have hiso : Multiplicative ℤ ≃* (Multiplicative (ZMod p))ᵐᵒᵖ :=
    (fundamentalGroup_S1xS2 x₀).symm.trans
      ((fundamentalGroupEquivOfHomeomorph e x₀).trans
        (by rw [← he₀]; exact fundamentalGroup_lensSpace p q hc e₀))
  have heq : ℤ ≃ ZMod p :=
    Multiplicative.ofAdd.trans
      (hiso.toEquiv.trans (MulOpposite.opEquiv.symm.trans Multiplicative.toAdd))
  have hfin : Finite ℤ := Finite.of_equiv (ZMod p) heq.symm
  exact not_finite ℤ

end FundamentalGroups

/-! ## Section 3: Explicit homeomorphisms of `TorusGluedSpace v_L v_R` with `S³` and `S¹ × S²` -/

section TorusGluingHomeomorphisms

def s1Cos (θ : S1) : ℝ :=
  Quotient.liftOn θ Real.cos fun a b h => by
    obtain ⟨n, hn⟩ := QuotientAddGroup.leftRel_apply.mp h
    have hab : b = a + (n : ℝ) * (2 * Real.pi) := by
      have : -a + b = (n : ℝ) * (2 * Real.pi) := by
        simpa [zsmul_eq_mul] using hn.symm
      linarith
    rw [hab, Real.cos_add_int_mul_two_pi]

def s1Sin (θ : S1) : ℝ :=
  Quotient.liftOn θ Real.sin fun a b h => by
    obtain ⟨n, hn⟩ := QuotientAddGroup.leftRel_apply.mp h
    have hab : b = a + (n : ℝ) * (2 * Real.pi) := by
      have : -a + b = (n : ℝ) * (2 * Real.pi) := by
        simpa [zsmul_eq_mul] using hn.symm
      linarith
    rw [hab, Real.sin_add_int_mul_two_pi]

theorem continuous_s1Cos : Continuous s1Cos :=
  continuous_quot_lift _ Real.continuous_cos

theorem continuous_s1Sin : Continuous s1Sin :=
  continuous_quot_lift _ Real.continuous_sin

theorem s1Cos_coe (t : ℝ) : s1Cos (t : S1) = Real.cos t := rfl
theorem s1Sin_coe (t : ℝ) : s1Sin (t : S1) = Real.sin t := rfl

theorem s1Cos_sq_add_s1Sin_sq (θ : S1) : s1Cos θ ^ 2 + s1Sin θ ^ 2 = 1 := by
  induction θ using Quotient.ind with
  | _ t => exact Real.cos_sq_add_sin_sq t

theorem s1_eq_of_cos_sin_eq {a b : S1} (hc : s1Cos a = s1Cos b)
    (hs : s1Sin a = s1Sin b) : a = b := by
  induction a using Quotient.ind with
  | _ x =>
    induction b using Quotient.ind with
    | _ y =>
      have hc' : Real.cos x = Real.cos y := hc
      have hs' : Real.sin x = Real.sin y := hs
      have hcos_sub : Real.cos (y - x) = 1 := by
        rw [Real.cos_sub, hc', hs']
        have := Real.cos_sq_add_sin_sq y
        linarith
      rw [Real.cos_eq_one_iff] at hcos_sub
      obtain ⟨k, hk⟩ := hcos_sub
      rw [QuotientAddGroup.eq]
      exact ⟨k, by simpa [zsmul_eq_mul, sub_eq_add_neg, add_comm] using hk⟩

theorem exists_s1_cos_sin {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : S1, s1Cos θ = x ∧ s1Sin θ = y := by
  let z : ℂ := ⟨x, y⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa [z, sq] using h
    nlinarith [norm_nonneg z]
  refine ⟨(Complex.arg z : S1), ?_, ?_⟩
  · rw [s1Cos_coe, Complex.cos_arg (by intro h0; rw [h0] at hz_norm; norm_num at hz_norm)]
    simp [z, hz_norm]
  · rw [s1Sin_coe, Complex.sin_arg]
    simp [z, hz_norm]

theorem zsmul_coe_s1 (n : ℤ) (t : ℝ) :
    n • (t : S1) = (((n : ℝ) * t : ℝ) : S1) := by
  rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]

theorem eq_zero_of_sqrt_sum_sq_eq_zero {a b : ℝ} (h : Real.sqrt (a ^ 2 + b ^ 2) = 0) :
    a = 0 ∧ b = 0 := by
  have hsum : a ^ 2 + b ^ 2 = 0 := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ a ^ 2 + b ^ 2)
    rw [h] at hsq
    linarith
  exact ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

/-- Explicit homeomorphism `TorusGluedSpace v_L v_R ≃ₜ S³` when `|det(v_L, v_R)| = 1`. -/
def torusGluedSpaceHomeoS3 {v_L v_R : ℤ × ℤ}
    (hdet : (latticeDet v_L v_R).natAbs = 1) :
    TorusGluedSpace v_L v_R ≃ₜ S3 := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let d : ℤ := latticeDet v_L v_R
  have hd_sq : d * d = 1 := by
    rcases Int.natAbs_eq_iff.mp hdet with h1 | h1 <;> simp [d, h1]
  let α : Torus2 → S1 := fun φ => (d * v_R.2) • φ.1 + (-(d * v_R.1)) • φ.2
  let β : Torus2 → S1 := fun φ => (-(d * v_L.2)) • φ.1 + (d * v_L.1) • φ.2
  have hα_cont : Continuous α :=
    (continuous_zsmul (d * v_R.2) |>.comp continuous_fst).add
      (continuous_zsmul (-(d * v_R.1)) |>.comp continuous_snd)
  have hβ_cont : Continuous β :=
    (continuous_zsmul (-(d * v_L.2)) |>.comp continuous_fst).add
      (continuous_zsmul (d * v_L.1) |>.comp continuous_snd)
  have hreconstruct : ∀ φ : Torus2,
      (v_L.1 • α φ + v_R.1 • β φ, v_L.2 • α φ + v_R.2 • β φ) = φ := by
    intro φ
    ext
    · simp only [α, β, smul_add, smul_smul]
      have c1 : v_L.1 * (d * v_R.2) + v_R.1 * (-(d * v_L.2)) = 1 := by
        have : v_L.1 * (d * v_R.2) + v_R.1 * (-(d * v_L.2)) = d * (v_L.1 * v_R.2 - v_L.2 * v_R.1) := by ring
        rw [this]; exact hd_sq
      have c2 : v_L.1 * (-(d * v_R.1)) + v_R.1 * (d * v_L.1) = 0 := by ring
      calc (v_L.1 * (d * v_R.2)) • φ.1 + (v_L.1 * -(d * v_R.1)) • φ.2 +
            ((v_R.1 * -(d * v_L.2)) • φ.1 + (v_R.1 * (d * v_L.1)) • φ.2)
          = (v_L.1 * (d * v_R.2) + v_R.1 * -(d * v_L.2)) • φ.1 +
            (v_L.1 * -(d * v_R.1) + v_R.1 * (d * v_L.1)) • φ.2 := by
              rw [add_smul, add_smul]; abel
        _ = φ.1 := by rw [c1, c2, one_zsmul, zero_zsmul, add_zero]
    · simp only [α, β, smul_add, smul_smul]
      have c1 : v_L.2 * (d * v_R.2) + v_R.2 * (-(d * v_L.2)) = 0 := by ring
      have c2 : v_L.2 * (-(d * v_R.1)) + v_R.2 * (d * v_L.1) = 1 := by
        have : v_L.2 * (-(d * v_R.1)) + v_R.2 * (d * v_L.1) = d * (v_L.1 * v_R.2 - v_L.2 * v_R.1) := by ring
        rw [this]; exact hd_sq
      calc (v_L.2 * (d * v_R.2)) • φ.1 + (v_L.2 * -(d * v_R.1)) • φ.2 +
            ((v_R.2 * -(d * v_L.2)) • φ.1 + (v_R.2 * (d * v_L.1)) • φ.2)
          = (v_L.2 * (d * v_R.2) + v_R.2 * -(d * v_L.2)) • φ.1 +
            (v_L.2 * -(d * v_R.1) + v_R.2 * (d * v_L.1)) • φ.2 := by
              rw [add_smul, add_smul]; abel
        _ = φ.2 := by rw [c1, c2, zero_zsmul, one_zsmul, zero_add]
  let F : Set.Icc (0 : ℝ) 1 × Torus2 → S3 := fun p =>
    let s := p.1.1
    let a := α p.2
    let b := β p.2
    ⟨(WithLp.equiv 2 (Fin 4 → ℝ)).symm
      ![Real.sin (Real.pi * s / 2) * s1Cos a,
        Real.sin (Real.pi * s / 2) * s1Sin a,
        Real.cos (Real.pi * s / 2) * s1Cos b,
        Real.cos (Real.pi * s / 2) * s1Sin b], by
      have hsq : ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm
          ![Real.sin (Real.pi * s / 2) * s1Cos a,
            Real.sin (Real.pi * s / 2) * s1Sin a,
            Real.cos (Real.pi * s / 2) * s1Cos b,
            Real.cos (Real.pi * s / 2) * s1Sin b]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have ha := s1Cos_sq_add_s1Sin_sq a
        have hb := s1Cos_sq_add_s1Sin_sq b
        have hs := Real.sin_sq_add_cos_sq (Real.pi * s / 2)
        nlinarith [sq_nonneg (Real.sin (Real.pi * s / 2)), sq_nonneg (Real.cos (Real.pi * s / 2))]
      have hnorm : ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm
          ![Real.sin (Real.pi * s / 2) * s1Cos a,
            Real.sin (Real.pi * s / 2) * s1Sin a,
            Real.cos (Real.pi * s / 2) * s1Cos b,
            Real.cos (Real.pi * s / 2) * s1Sin b]‖ = 1 := by
        nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin 4 → ℝ)).symm
          ![Real.sin (Real.pi * s / 2) * s1Cos a,
            Real.sin (Real.pi * s / 2) * s1Sin a,
            Real.cos (Real.pi * s / 2) * s1Cos b,
            Real.cos (Real.pi * s / 2) * s1Sin b])]
      rw [Metric.mem_sphere, dist_zero_right]
      exact hnorm⟩
  have hF_cont : Continuous F := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have hsin_s : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Torus2 => Real.sin (Real.pi * p.1.1 / 2)) :=
      Real.continuous_sin.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).div_const 2)
    have hcos_s : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Torus2 => Real.cos (Real.pi * p.1.1 / 2)) :=
      Real.continuous_cos.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).div_const 2)
    fin_cases i
    · exact hsin_s.mul (continuous_s1Cos.comp (hα_cont.comp continuous_snd))
    · exact hsin_s.mul (continuous_s1Sin.comp (hα_cont.comp continuous_snd))
    · exact hcos_s.mul (continuous_s1Cos.comp (hβ_cont.comp continuous_snd))
    · exact hcos_s.mul (continuous_s1Sin.comp (hβ_cont.comp continuous_snd))
  have hF_wd : ∀ p q : Set.Icc (0 : ℝ) 1 × Torus2,
      (torusGluedSetoid v_L v_R).r p q → F p = F q := by
    rintro ⟨s₁, φ₁⟩ ⟨s₂, φ₂⟩ ⟨hs, hrel⟩
    subst hs
    rcases hrel with ⟨hs0, ⟨t, h1, h2⟩⟩ | ⟨hs1, ⟨t, h1, h2⟩⟩ | heq
    · dsimp only at hs0 h1 h2
      have hβ_eq : β φ₂ = β φ₁ := by
        simp only [β, h1, h2, smul_add, zsmul_coe_s1]
        have hzero : (((-(d * v_L.2) : ℤ) : ℝ) * ((v_L.1 : ℝ) * t) +
            ((d * v_L.1 : ℤ) : ℝ) * ((v_L.2 : ℝ) * t)) = 0 := by
          push_cast; ring
        calc (-(d * v_L.2)) • φ₁.1 + ((((-(d * v_L.2) : ℤ) : ℝ) * ((v_L.1 : ℝ) * t) : ℝ) : S1) +
              ((d * v_L.1) • φ₁.2 + ((((d * v_L.1 : ℤ) : ℝ) * ((v_L.2 : ℝ) * t) : ℝ) : S1))
            = (-(d * v_L.2)) • φ₁.1 + (d * v_L.1) • φ₁.2 +
              ((((-(d * v_L.2) : ℤ) : ℝ) * ((v_L.1 : ℝ) * t) +
                ((d * v_L.1 : ℤ) : ℝ) * ((v_L.2 : ℝ) * t) : ℝ) : S1) := by
                rw [QuotientAddGroup.mk_add]; abel
          _ = (-(d * v_L.2)) • φ₁.1 + (d * v_L.1) • φ₁.2 := by
                rw [hzero, QuotientAddGroup.mk_zero, add_zero]
      apply Subtype.ext; ext i
      fin_cases i
      · change Real.sin (Real.pi * s₁.1 / 2) * s1Cos (α φ₁) = Real.sin (Real.pi * s₁.1 / 2) * s1Cos (α φ₂)
        simp [hs0]
      · change Real.sin (Real.pi * s₁.1 / 2) * s1Sin (α φ₁) = Real.sin (Real.pi * s₁.1 / 2) * s1Sin (α φ₂)
        simp [hs0]
      · change Real.cos (Real.pi * s₁.1 / 2) * s1Cos (β φ₁) = Real.cos (Real.pi * s₁.1 / 2) * s1Cos (β φ₂)
        rw [hβ_eq]
      · change Real.cos (Real.pi * s₁.1 / 2) * s1Sin (β φ₁) = Real.cos (Real.pi * s₁.1 / 2) * s1Sin (β φ₂)
        rw [hβ_eq]
    · dsimp only at hs1 h1 h2
      have hα_eq : α φ₂ = α φ₁ := by
        simp only [α, h1, h2, smul_add, zsmul_coe_s1]
        have hzero : (((d * v_R.2 : ℤ) : ℝ) * ((v_R.1 : ℝ) * t) +
            ((-(d * v_R.1) : ℤ) : ℝ) * ((v_R.2 : ℝ) * t)) = 0 := by
          push_cast; ring
        calc (d * v_R.2) • φ₁.1 + ((((d * v_R.2 : ℤ) : ℝ) * ((v_R.1 : ℝ) * t) : ℝ) : S1) +
              ((-(d * v_R.1)) • φ₁.2 + ((((-(d * v_R.1) : ℤ) : ℝ) * ((v_R.2 : ℝ) * t) : ℝ) : S1))
            = (d * v_R.2) • φ₁.1 + (-(d * v_R.1)) • φ₁.2 +
              ((((d * v_R.2 : ℤ) : ℝ) * ((v_R.1 : ℝ) * t) +
                ((-(d * v_R.1) : ℤ) : ℝ) * ((v_R.2 : ℝ) * t) : ℝ) : S1) := by
                rw [QuotientAddGroup.mk_add]; abel
          _ = (d * v_R.2) • φ₁.1 + (-(d * v_R.1)) • φ₁.2 := by
                rw [hzero, QuotientAddGroup.mk_zero, add_zero]
      apply Subtype.ext; ext i
      fin_cases i
      · change Real.sin (Real.pi * s₁.1 / 2) * s1Cos (α φ₁) = Real.sin (Real.pi * s₁.1 / 2) * s1Cos (α φ₂)
        rw [hα_eq]
      · change Real.sin (Real.pi * s₁.1 / 2) * s1Sin (α φ₁) = Real.sin (Real.pi * s₁.1 / 2) * s1Sin (α φ₂)
        rw [hα_eq]
      · change Real.cos (Real.pi * s₁.1 / 2) * s1Cos (β φ₁) = Real.cos (Real.pi * s₁.1 / 2) * s1Cos (β φ₂)
        simp [hs1, Real.cos_pi_div_two]
      · change Real.cos (Real.pi * s₁.1 / 2) * s1Sin (β φ₁) = Real.cos (Real.pi * s₁.1 / 2) * s1Sin (β φ₂)
        simp [hs1, Real.cos_pi_div_two]
    · subst heq; rfl
  let f : TorusGluedSpace v_L v_R → S3 := Quotient.lift F hF_wd
  have hf_cont : Continuous f := continuous_quot_lift _ hF_cont
  have hf_inj : Function.Injective f := by
    intro x y hxy
    induction x using Quotient.ind with
    | _ p =>
      induction y using Quotient.ind with
      | _ q =>
        rcases p with ⟨s₁, φ₁⟩; rcases q with ⟨s₂, φ₂⟩
        have h0 := congrArg (fun z : S3 => z.1 0) hxy
        have h1 := congrArg (fun z : S3 => z.1 1) hxy
        have h2 := congrArg (fun z : S3 => z.1 2) hxy
        have h3 := congrArg (fun z : S3 => z.1 3) hxy
        change Real.sin (Real.pi * s₁.1 / 2) * s1Cos (α φ₁) =
          Real.sin (Real.pi * s₂.1 / 2) * s1Cos (α φ₂) at h0
        change Real.sin (Real.pi * s₁.1 / 2) * s1Sin (α φ₁) =
          Real.sin (Real.pi * s₂.1 / 2) * s1Sin (α φ₂) at h1
        change Real.cos (Real.pi * s₁.1 / 2) * s1Cos (β φ₁) =
          Real.cos (Real.pi * s₂.1 / 2) * s1Cos (β φ₂) at h2
        change Real.cos (Real.pi * s₁.1 / 2) * s1Sin (β φ₁) =
          Real.cos (Real.pi * s₂.1 / 2) * s1Sin (β φ₂) at h3
        have hsin_sq : Real.sin (Real.pi * s₁.1 / 2) ^ 2 = Real.sin (Real.pi * s₂.1 / 2) ^ 2 := by
          have ha1 := s1Cos_sq_add_s1Sin_sq (α φ₁)
          have ha2 := s1Cos_sq_add_s1Sin_sq (α φ₂)
          have hsq0 : (Real.sin (Real.pi * s₁.1 / 2) * s1Cos (α φ₁)) ^ 2 =
              (Real.sin (Real.pi * s₂.1 / 2) * s1Cos (α φ₂)) ^ 2 := by rw [h0]
          have hsq1 : (Real.sin (Real.pi * s₁.1 / 2) * s1Sin (α φ₁)) ^ 2 =
              (Real.sin (Real.pi * s₂.1 / 2) * s1Sin (α φ₂)) ^ 2 := by rw [h1]
          linear_combination hsq0 + hsq1 - Real.sin (Real.pi * s₁.1 / 2) ^ 2 * ha1 +
            Real.sin (Real.pi * s₂.1 / 2) ^ 2 * ha2
        have hsin_nn1 : 0 ≤ Real.sin (Real.pi * s₁.1 / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [s₁.2.1, Real.pi_pos])
            (by nlinarith [s₁.2.2, Real.pi_pos])
        have hsin_nn2 : 0 ≤ Real.sin (Real.pi * s₂.1 / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [s₂.2.1, Real.pi_pos])
            (by nlinarith [s₂.2.2, Real.pi_pos])
        have hsin_eq : Real.sin (Real.pi * s₁.1 / 2) = Real.sin (Real.pi * s₂.1 / 2) := by
          nlinarith
        have hs_eq : s₁ = s₂ := by
          apply Subtype.ext
          have harg := Real.strictMonoOn_sin.injOn
            ⟨by nlinarith [s₁.2.1, Real.pi_pos], by nlinarith [s₁.2.2, Real.pi_pos]⟩
            ⟨by nlinarith [s₂.2.1, Real.pi_pos], by nlinarith [s₂.2.2, Real.pi_pos]⟩
            hsin_eq
          have h2 : Real.pi * s₁.1 = Real.pi * s₂.1 := by linarith
          exact mul_left_cancel₀ Real.pi_ne_zero h2
        subst hs_eq
        apply Quotient.sound
        refine ⟨rfl, ?_⟩
        by_cases hs0 : s₁.1 = 0
        · left
          refine ⟨hs0, ?_⟩
          have hcos1 : Real.cos (Real.pi * s₁.1 / 2) = 1 := by simp [hs0]
          rw [hcos1, one_mul, one_mul] at h2 h3
          have hβ_eq : β φ₁ = β φ₂ := s1_eq_of_cos_sin_eq h2 h3
          obtain ⟨t, ht⟩ := Quotient.exists_rep (α φ₂ - α φ₁)
          have ht' : (t : S1) = α φ₂ - α φ₁ := ht
          refine ⟨t, ?_, ?_⟩
          · have hrec1 : v_L.1 • α φ₁ + v_R.1 • β φ₁ = φ₁.1 := congrArg Prod.fst (hreconstruct φ₁)
            have hrec2 : v_L.1 • α φ₂ + v_R.1 • β φ₂ = φ₂.1 := congrArg Prod.fst (hreconstruct φ₂)
            rw [← hrec1, ← hrec2, hβ_eq, ← zsmul_coe_s1, ht', smul_sub]; abel
          · have hrec1 : v_L.2 • α φ₁ + v_R.2 • β φ₁ = φ₁.2 := congrArg Prod.snd (hreconstruct φ₁)
            have hrec2 : v_L.2 • α φ₂ + v_R.2 • β φ₂ = φ₂.2 := congrArg Prod.snd (hreconstruct φ₂)
            rw [← hrec1, ← hrec2, hβ_eq, ← zsmul_coe_s1, ht', smul_sub]; abel
        · by_cases hs1 : s₁.1 = 1
          · right; left
            refine ⟨hs1, ?_⟩
            have hsin1 : Real.sin (Real.pi * s₁.1 / 2) = 1 := by simp [hs1, Real.sin_pi_div_two]
            rw [hsin1, one_mul, one_mul] at h0 h1
            have hα_eq : α φ₁ = α φ₂ := s1_eq_of_cos_sin_eq h0 h1
            obtain ⟨t, ht⟩ := Quotient.exists_rep (β φ₂ - β φ₁)
            have ht' : (t : S1) = β φ₂ - β φ₁ := ht
            refine ⟨t, ?_, ?_⟩
            · have hrec1 : v_L.1 • α φ₁ + v_R.1 • β φ₁ = φ₁.1 := congrArg Prod.fst (hreconstruct φ₁)
              have hrec2 : v_L.1 • α φ₂ + v_R.1 • β φ₂ = φ₂.1 := congrArg Prod.fst (hreconstruct φ₂)
              rw [← hrec1, ← hrec2, hα_eq, ← zsmul_coe_s1, ht', smul_sub]; abel
            · have hrec1 : v_L.2 • α φ₁ + v_R.2 • β φ₁ = φ₁.2 := congrArg Prod.snd (hreconstruct φ₁)
              have hrec2 : v_L.2 • α φ₂ + v_R.2 • β φ₂ = φ₂.2 := congrArg Prod.snd (hreconstruct φ₂)
              rw [← hrec1, ← hrec2, hα_eq, ← zsmul_coe_s1, ht', smul_sub]; abel
          · right; right
            have hs_gt : 0 < s₁.1 := lt_of_le_of_ne s₁.2.1 (Ne.symm hs0)
            have hs_lt : s₁.1 < 1 := lt_of_le_of_ne s₁.2.2 hs1
            have hsin_pos : 0 < Real.sin (Real.pi * s₁.1 / 2) :=
              Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
            have hcos_pos : 0 < Real.cos (Real.pi * s₁.1 / 2) :=
              Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
            have hα_eq : α φ₁ = α φ₂ :=
              s1_eq_of_cos_sin_eq (mul_left_cancel₀ hsin_pos.ne' h0) (mul_left_cancel₀ hsin_pos.ne' h1)
            have hβ_eq : β φ₁ = β φ₂ :=
              s1_eq_of_cos_sin_eq (mul_left_cancel₀ hcos_pos.ne' h2) (mul_left_cancel₀ hcos_pos.ne' h3)
            rw [← hreconstruct φ₁, ← hreconstruct φ₂, hα_eq, hβ_eq]
  have hf_surj : Function.Surjective f := by
    intro y
    have hy : ‖y.1‖ = 1 := by simp
    have hsq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq y.1
      rw [hy, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
    let r₁ : ℝ := Real.sqrt (y.1 0 ^ 2 + y.1 1 ^ 2)
    let r₂ : ℝ := Real.sqrt (y.1 2 ^ 2 + y.1 3 ^ 2)
    have hr₁_nn : 0 ≤ r₁ := Real.sqrt_nonneg _
    have hr₂_nn : 0 ≤ r₂ := Real.sqrt_nonneg _
    have hr₁_le : r₁ ≤ 1 := by
      rw [Real.sqrt_le_one]; nlinarith [sq_nonneg (y.1 2), sq_nonneg (y.1 3)]
    have hr_sq : r₁ ^ 2 + r₂ ^ 2 = 1 := by
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; linarith
    let sVal : ℝ := 2 * Real.arcsin r₁ / Real.pi
    have hs_mem : sVal ∈ Set.Icc (0 : ℝ) 1 := by
      have h0 : 0 ≤ Real.arcsin r₁ := Real.arcsin_nonneg.mpr hr₁_nn
      have h1 : Real.arcsin r₁ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two r₁
      constructor
      · exact div_nonneg (by linarith) Real.pi_pos.le
      · rw [div_le_one Real.pi_pos]; linarith
    have hsin_s : Real.sin (Real.pi * sVal / 2) = r₁ := by
      have harg : Real.pi * sVal / 2 = Real.arcsin r₁ := by
        simp only [sVal]; field_simp [Real.pi_ne_zero]
      rw [harg, Real.sin_arcsin (by linarith) hr₁_le]
    have hcos_s : Real.cos (Real.pi * sVal / 2) = r₂ := by
      have hcos_nn : 0 ≤ Real.cos (Real.pi * sVal / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hs_mem.1, Real.pi_pos],
          by nlinarith [hs_mem.2, Real.pi_pos]⟩
      have hcs := Real.sin_sq_add_cos_sq (Real.pi * sVal / 2)
      rw [hsin_s] at hcs
      nlinarith
    have ha_ex : ∃ a : S1, r₁ * s1Cos a = y.1 0 ∧ r₁ * s1Sin a = y.1 1 := by
      by_cases hr : r₁ = 0
      · obtain ⟨hy0, hy1⟩ := eq_zero_of_sqrt_sum_sq_eq_zero hr
        exact ⟨0, by simp [hr, hy0], by simp [hr, hy1]⟩
      · obtain ⟨a, ha1, ha2⟩ := exists_s1_cos_sin (x := y.1 0 / r₁) (y := y.1 1 / r₁) (by
          have : r₁ ^ 2 = y.1 0 ^ 2 + y.1 1 ^ 2 := Real.sq_sqrt (by positivity)
          field_simp [hr]; linarith)
        exact ⟨a, by rw [ha1, mul_div_cancel₀ _ hr], by rw [ha2, mul_div_cancel₀ _ hr]⟩
    have hb_ex : ∃ b : S1, r₂ * s1Cos b = y.1 2 ∧ r₂ * s1Sin b = y.1 3 := by
      by_cases hr : r₂ = 0
      · obtain ⟨hy2, hy3⟩ := eq_zero_of_sqrt_sum_sq_eq_zero hr
        exact ⟨0, by simp [hr, hy2], by simp [hr, hy3]⟩
      · obtain ⟨b, hb1, hb2⟩ := exists_s1_cos_sin (x := y.1 2 / r₂) (y := y.1 3 / r₂) (by
          have : r₂ ^ 2 = y.1 2 ^ 2 + y.1 3 ^ 2 := Real.sq_sqrt (by positivity)
          field_simp [hr]; linarith)
        exact ⟨b, by rw [hb1, mul_div_cancel₀ _ hr], by rw [hb2, mul_div_cancel₀ _ hr]⟩
    obtain ⟨a, ha0, ha1⟩ := ha_ex
    obtain ⟨b, hb2, hb3⟩ := hb_ex
    let φ : Torus2 := (v_L.1 • a + v_R.1 • b, v_L.2 • a + v_R.2 • b)
    have hαφ : α φ = a := by
      simp only [α, φ, smul_add, smul_smul]
      have c1 : (d * v_R.2) * v_L.1 + (-(d * v_R.1)) * v_L.2 = 1 := by
        have : (d * v_R.2) * v_L.1 + (-(d * v_R.1)) * v_L.2 = d * (v_L.1 * v_R.2 - v_L.2 * v_R.1) := by ring
        rw [this]; exact hd_sq
      have c2 : (d * v_R.2) * v_R.1 + (-(d * v_R.1)) * v_R.2 = 0 := by ring
      calc (d * v_R.2 * v_L.1) • a + (d * v_R.2 * v_R.1) • b +
            ((-(d * v_R.1) * v_L.2) • a + (-(d * v_R.1) * v_R.2) • b)
          = ((d * v_R.2) * v_L.1 + (-(d * v_R.1)) * v_L.2) • a +
            ((d * v_R.2) * v_R.1 + (-(d * v_R.1)) * v_R.2) • b := by
              rw [add_smul, add_smul]; abel
        _ = a := by rw [c1, c2, one_zsmul, zero_zsmul, add_zero]
    have hβφ : β φ = b := by
      simp only [β, φ, smul_add, smul_smul]
      have c1 : (-(d * v_L.2)) * v_L.1 + (d * v_L.1) * v_L.2 = 0 := by ring
      have c2 : (-(d * v_L.2)) * v_R.1 + (d * v_L.1) * v_R.2 = 1 := by
        have : (-(d * v_L.2)) * v_R.1 + (d * v_L.1) * v_R.2 = d * (v_L.1 * v_R.2 - v_L.2 * v_R.1) := by ring
        rw [this]; exact hd_sq
      calc (-(d * v_L.2) * v_L.1) • a + (-(d * v_L.2) * v_R.1) • b +
            ((d * v_L.1 * v_L.2) • a + (d * v_L.1 * v_R.2) • b)
          = ((-(d * v_L.2)) * v_L.1 + (d * v_L.1) * v_L.2) • a +
            ((-(d * v_L.2)) * v_R.1 + (d * v_L.1) * v_R.2) • b := by
              rw [add_smul, add_smul]; abel
        _ = b := by rw [c1, c2, zero_zsmul, one_zsmul, zero_add]
    refine ⟨Quotient.mk _ (⟨sVal, hs_mem⟩, φ), ?_⟩
    apply Subtype.ext; ext i
    fin_cases i
    · change Real.sin (Real.pi * sVal / 2) * s1Cos (α φ) = y.1 0
      rw [hαφ, hsin_s]; exact ha0
    · change Real.sin (Real.pi * sVal / 2) * s1Sin (α φ) = y.1 1
      rw [hαφ, hsin_s]; exact ha1
    · change Real.cos (Real.pi * sVal / 2) * s1Cos (β φ) = y.1 2
      rw [hβφ, hcos_s]; exact hb2
    · change Real.cos (Real.pi * sVal / 2) * s1Sin (β φ) = y.1 3
      rw [hβφ, hcos_s]; exact hb3
  have : CompactSpace (TorusGluedSpace v_L v_R) := Quotient.compactSpace
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩)

/-- When `|det(v_L, v_R)| = 1`, the glued cohomogeneity-one `T²` space is homeomorphic to `S³`. -/
theorem torusGluedSpace_homeomorph_S3 {v_L v_R : ℤ × ℤ}
    (hdet : (latticeDet v_L v_R).natAbs = 1) :
    Nonempty (TorusGluedSpace v_L v_R ≃ₜ S3) :=
  ⟨torusGluedSpaceHomeoS3 hdet⟩

private lemma s1Cos_add_coe (a : S1) (θ : ℝ) :
    s1Cos (a + (θ : S1)) = Real.cos θ * s1Cos a - Real.sin θ * s1Sin a := by
  induction a using Quotient.ind with
  | _ t =>
    change Real.cos (t + θ) = Real.cos θ * Real.cos t - Real.sin θ * Real.sin t
    rw [Real.cos_add]; ring

private lemma s1Sin_add_coe (a : S1) (θ : ℝ) :
    s1Sin (a + (θ : S1)) = Real.sin θ * s1Cos a + Real.cos θ * s1Sin a := by
  induction a using Quotient.ind with
  | _ t =>
    change Real.sin (t + θ) = Real.sin θ * Real.cos t + Real.cos θ * Real.sin t
    rw [Real.sin_add]; ring

/-- Coordinate-plane swap `(y₀, y₁, y₂, y₃) ↦ (y₂, y₃, y₀, y₁)` on `S³`. -/
def swapS3Fun (y : S3) : S3 :=
  ⟨(WithLp.equiv 2 (Fin 4 → ℝ)).symm ![y.1 2, y.1 3, y.1 0, y.1 1], by
    have hy : ‖y.1‖ = 1 := by simp
    have hsq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq y.1
      rw [hy, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four] using h1.symm
    have hnorm2 : ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm ![y.1 2, y.1 3, y.1 0, y.1 1]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    have hnorm : ‖(WithLp.equiv 2 (Fin 4 → ℝ)).symm ![y.1 2, y.1 3, y.1 0, y.1 1]‖ = 1 := by
      nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![y.1 2, y.1 3, y.1 0, y.1 1])]
    rw [Metric.mem_sphere, dist_zero_right]
    exact hnorm⟩

def swapS3 : S3 ≃ₜ S3 where
  toFun := swapS3Fun
  invFun := swapS3Fun
  left_inv y := by
    apply Subtype.ext; ext i
    fin_cases i <;> rfl
  right_inv y := by
    apply Subtype.ext; ext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i <;>
      exact ((EuclideanSpace.proj _).continuous.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i <;>
      exact ((EuclideanSpace.proj _).continuous.comp continuous_subtype_val)

/-- Explicit `U(1)²`-equivariant homeomorphism `TorusGluedSpace (0, 1) (1, 0) ≃ₜ S³`
intertwining `torusGluedAct (0, 1) (1, 0) θ₁ θ₂` with `rotS3 θ₁ θ₂`. -/
def torusGlued01_10_equiv_S3 : TorusGluedSpace (0, 1) (1, 0) ≃ₜ S3 :=
  (torusGluedSpaceHomeoS3 (v_L := (0, 1)) (v_R := (1, 0)) (by decide)).trans swapS3

/-- Equivariance of `torusGlued01_10_equiv_S3` under the standard `U(1)²` torus action. -/
theorem torusGlued01_10_equiv_S3_act (θ₁ θ₂ : ℝ) (x : TorusGluedSpace (0, 1) (1, 0)) :
    torusGlued01_10_equiv_S3 (torusGluedAct (0, 1) (1, 0) θ₁ θ₂ x) =
      rotS3 θ₁ θ₂ (torusGlued01_10_equiv_S3 x) := by
  induction x using Quotient.ind with
  | _ p =>
    rcases p with ⟨s, φ₁, φ₂⟩
    have hα : ∀ a b : S1,
        (latticeDet (0, 1) (1, 0) * (1, 0).2) • a +
          (-(latticeDet (0, 1) (1, 0) * (1, 0).1)) • b = b := fun a b => by
      have h1 : latticeDet (0, 1) (1, 0) * (1, 0).2 = 0 := by decide
      have h2 : -(latticeDet (0, 1) (1, 0) * (1, 0).1) = 1 := by decide
      rw [h1, h2, zero_zsmul, one_zsmul, zero_add]
    have hβ : ∀ a b : S1,
        (-(latticeDet (0, 1) (1, 0) * (0, 1).2)) • a +
          (latticeDet (0, 1) (1, 0) * (0, 1).1) • b = a := fun a b => by
      have h1 : -(latticeDet (0, 1) (1, 0) * (0, 1).2) = 1 := by decide
      have h2 : latticeDet (0, 1) (1, 0) * (0, 1).1 = 0 := by decide
      rw [h1, h2, one_zsmul, zero_zsmul, add_zero]
    apply Subtype.ext; ext i
    change (swapS3Fun (torusGluedSpaceHomeoS3 (v_L := (0, 1)) (v_R := (1, 0)) (by decide)
      (Quotient.mk (torusGluedSetoid (0, 1) (1, 0))
        (s, (φ₁ + (θ₁ : S1), φ₂ + (θ₂ : S1)))))).1 i =
      (rotS3 θ₁ θ₂ (swapS3Fun (torusGluedSpaceHomeoS3 (v_L := (0, 1)) (v_R := (1, 0)) (by decide)
        (Quotient.mk (torusGluedSetoid (0, 1) (1, 0)) (s, (φ₁, φ₂)))))).1 i
    fin_cases i
    · change Real.cos (Real.pi * s.1 / 2) * s1Cos
          ((-(latticeDet (0, 1) (1, 0) * (0, 1).2)) • (φ₁ + (θ₁ : S1)) +
            (latticeDet (0, 1) (1, 0) * (0, 1).1) • (φ₂ + (θ₂ : S1))) =
        Real.cos θ₁ * (Real.cos (Real.pi * s.1 / 2) * s1Cos
          ((-(latticeDet (0, 1) (1, 0) * (0, 1).2)) • φ₁ +
            (latticeDet (0, 1) (1, 0) * (0, 1).1) • φ₂)) -
        Real.sin θ₁ * (Real.cos (Real.pi * s.1 / 2) * s1Sin
          ((-(latticeDet (0, 1) (1, 0) * (0, 1).2)) • φ₁ +
            (latticeDet (0, 1) (1, 0) * (0, 1).1) • φ₂))
      rw [hβ, hβ, s1Cos_add_coe]; ring
    · change Real.cos (Real.pi * s.1 / 2) * s1Sin
          ((-(latticeDet (0, 1) (1, 0) * (0, 1).2)) • (φ₁ + (θ₁ : S1)) +
            (latticeDet (0, 1) (1, 0) * (0, 1).1) • (φ₂ + (θ₂ : S1))) =
        Real.sin θ₁ * (Real.cos (Real.pi * s.1 / 2) * s1Cos
          ((-(latticeDet (0, 1) (1, 0) * (0, 1).2)) • φ₁ +
            (latticeDet (0, 1) (1, 0) * (0, 1).1) • φ₂)) +
        Real.cos θ₁ * (Real.cos (Real.pi * s.1 / 2) * s1Sin
          ((-(latticeDet (0, 1) (1, 0) * (0, 1).2)) • φ₁ +
            (latticeDet (0, 1) (1, 0) * (0, 1).1) • φ₂))
      rw [hβ, hβ, s1Sin_add_coe]; ring
    · change Real.sin (Real.pi * s.1 / 2) * s1Cos
          ((latticeDet (0, 1) (1, 0) * (1, 0).2) • (φ₁ + (θ₁ : S1)) +
            (-(latticeDet (0, 1) (1, 0) * (1, 0).1)) • (φ₂ + (θ₂ : S1))) =
        Real.cos θ₂ * (Real.sin (Real.pi * s.1 / 2) * s1Cos
          ((latticeDet (0, 1) (1, 0) * (1, 0).2) • φ₁ +
            (-(latticeDet (0, 1) (1, 0) * (1, 0).1)) • φ₂)) -
        Real.sin θ₂ * (Real.sin (Real.pi * s.1 / 2) * s1Sin
          ((latticeDet (0, 1) (1, 0) * (1, 0).2) • φ₁ +
            (-(latticeDet (0, 1) (1, 0) * (1, 0).1)) • φ₂))
      rw [hα, hα, s1Cos_add_coe]; ring
    · change Real.sin (Real.pi * s.1 / 2) * s1Sin
          ((latticeDet (0, 1) (1, 0) * (1, 0).2) • (φ₁ + (θ₁ : S1)) +
            (-(latticeDet (0, 1) (1, 0) * (1, 0).1)) • (φ₂ + (θ₂ : S1))) =
        Real.sin θ₂ * (Real.sin (Real.pi * s.1 / 2) * s1Cos
          ((latticeDet (0, 1) (1, 0) * (1, 0).2) • φ₁ +
            (-(latticeDet (0, 1) (1, 0) * (1, 0).1)) • φ₂)) +
        Real.cos θ₂ * (Real.sin (Real.pi * s.1 / 2) * s1Sin
          ((latticeDet (0, 1) (1, 0) * (1, 0).2) • φ₁ +
            (-(latticeDet (0, 1) (1, 0) * (1, 0).1)) • φ₂))
      rw [hα, hα, s1Sin_add_coe]; ring

private theorem primitive_parallel_eq_or_neg {v_L v_R : ℤ × ℤ}
    (hL : PrimitiveLatticeVec v_L) (hR : PrimitiveLatticeVec v_R)
    (hdet : latticeDet v_L v_R = 0) :
    v_R = v_L ∨ v_R = (-v_L.1, -v_L.2) := by
  have heq : v_L.1 * v_R.2 = v_L.2 * v_R.1 := sub_eq_zero.mp hdet
  have hdvd1 : v_L.1 ∣ v_R.1 := by
    have h1 : v_L.1 ∣ v_L.2 * v_R.1 := ⟨v_R.2, heq.symm⟩
    exact (IsCoprime.dvd_of_dvd_mul_left (Int.isCoprime_iff_gcd_eq_one.mpr hL) h1)
  have hdvd2 : v_R.1 ∣ v_L.1 := by
    have h1 : v_R.1 ∣ v_R.2 * v_L.1 := ⟨v_L.2, by linarith⟩
    exact (IsCoprime.dvd_of_dvd_mul_left (Int.isCoprime_iff_gcd_eq_one.mpr hR) h1)
  have hdvd3 : v_L.2 ∣ v_R.2 := by
    have h1 : v_L.2 ∣ v_L.1 * v_R.2 := ⟨v_R.1, heq⟩
    exact (IsCoprime.dvd_of_dvd_mul_left (Int.isCoprime_iff_gcd_eq_one.mpr hL).symm h1)
  have hdvd4 : v_R.2 ∣ v_L.2 := by
    have h1 : v_R.2 ∣ v_R.1 * v_L.2 := ⟨v_L.1, by linarith⟩
    exact (IsCoprime.dvd_of_dvd_mul_left (Int.isCoprime_iff_gcd_eq_one.mpr hR).symm h1)
  have habs1 : v_R.1 = v_L.1 ∨ v_R.1 = -v_L.1 :=
    Int.natAbs_eq_natAbs_iff.mp (Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdvd2)
      (Int.natAbs_dvd_natAbs.mpr hdvd1))
  have habs2 : v_R.2 = v_L.2 ∨ v_R.2 = -v_L.2 :=
    Int.natAbs_eq_natAbs_iff.mp (Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr hdvd4)
      (Int.natAbs_dvd_natAbs.mpr hdvd3))
  rcases habs1 with h1 | h1 <;> rcases habs2 with h2 | h2
  · left; exact Prod.ext h1 h2
  · by_cases hL1 : v_L.1 = 0
    · right; exact Prod.ext (by omega) h2
    · by_cases hL2 : v_L.2 = 0
      · left; exact Prod.ext h1 (by omega)
      · exfalso
        have hzero : 2 * (v_L.1 * v_L.2) = 0 := by rw [h1, h2] at heq; linarith
        have hprod : v_L.1 * v_L.2 = 0 := by omega
        rcases mul_eq_zero.mp hprod with h | h
        · exact hL1 h
        · exact hL2 h
  · by_cases hL1 : v_L.1 = 0
    · left; exact Prod.ext (by omega) h2
    · by_cases hL2 : v_L.2 = 0
      · right; exact Prod.ext h1 (by omega)
      · exfalso
        have hzero : 2 * (v_L.1 * v_L.2) = 0 := by rw [h1, h2] at heq; linarith
        have hprod : v_L.1 * v_L.2 = 0 := by omega
        rcases mul_eq_zero.mp hprod with h | h
        · exact hL1 h
        · exact hL2 h
  · right; exact Prod.ext h1 h2

/-- When `det(v_L, v_R) = 0` for primitive lattice vectors `(v_L, v_R)`, the glued
cohomogeneity-one `T²` space is homeomorphic to `S¹ × S²`. -/
theorem torusGluedSpace_homeomorph_S1xS2 {v_L v_R : ℤ × ℤ}
    (hL : PrimitiveLatticeVec v_L) (hR : PrimitiveLatticeVec v_R)
    (hdet : latticeDet v_L v_R = 0) :
    Nonempty (TorusGluedSpace v_L v_R ≃ₜ S1xS2) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hpar : v_R = v_L ∨ v_R = (-v_L.1, -v_L.2) := primitive_parallel_eq_or_neg hL hR hdet
  have hcircle_iff : ∀ a b : Torus2, InCircleSubgroup v_R a b ↔ InCircleSubgroup v_L a b := by
    intro a b
    rcases hpar with rfl | hneg
    · exact Iff.rfl
    · constructor
      · rintro ⟨t, h1, h2⟩
        refine ⟨-t, ?_, ?_⟩
        · rw [h1, hneg]; simp [mul_neg]
        · rw [h2, hneg]; simp [mul_neg]
      · rintro ⟨t, h1, h2⟩
        refine ⟨-t, ?_, ?_⟩
        · rw [h1, hneg]; simp [mul_neg]
        · rw [h2, hneg]; simp [mul_neg]
  let u : ℤ × ℤ := (-Int.gcdB v_L.1 v_L.2, Int.gcdA v_L.1 v_L.2)
  have hu_det : latticeDet v_L u = 1 := by
    have hbez : (Int.gcd v_L.1 v_L.2 : ℤ) = v_L.1 * Int.gcdA v_L.1 v_L.2 + v_L.2 * Int.gcdB v_L.1 v_L.2 :=
      Int.gcd_eq_gcd_ab v_L.1 v_L.2
    rw [hL] at hbez
    have hbez' : (1 : ℤ) = v_L.1 * Int.gcdA v_L.1 v_L.2 + v_L.2 * Int.gcdB v_L.1 v_L.2 := by
      simpa using hbez
    simp only [latticeDet, u]
    linarith
  let α : Torus2 → S1 := fun φ => u.2 • φ.1 + (-u.1) • φ.2
  let β : Torus2 → S1 := fun φ => (-v_L.2) • φ.1 + v_L.1 • φ.2
  have hα_cont : Continuous α :=
    (continuous_zsmul u.2 |>.comp continuous_fst).add
      (continuous_zsmul (-u.1) |>.comp continuous_snd)
  have hβ_cont : Continuous β :=
    (continuous_zsmul (-v_L.2) |>.comp continuous_fst).add
      (continuous_zsmul v_L.1 |>.comp continuous_snd)
  have hreconstruct : ∀ φ : Torus2,
      (v_L.1 • α φ + u.1 • β φ, v_L.2 • α φ + u.2 • β φ) = φ := by
    intro φ
    ext
    · simp only [α, β, smul_add, smul_smul]
      have c1 : v_L.1 * u.2 + u.1 * (-v_L.2) = 1 := by
        have : v_L.1 * u.2 + u.1 * (-v_L.2) = latticeDet v_L u := by simp [latticeDet]; ring
        rw [this, hu_det]
      have c2 : v_L.1 * (-u.1) + u.1 * v_L.1 = 0 := by ring
      calc (v_L.1 * u.2) • φ.1 + (v_L.1 * -u.1) • φ.2 +
            ((u.1 * -v_L.2) • φ.1 + (u.1 * v_L.1) • φ.2)
          = (v_L.1 * u.2 + u.1 * -v_L.2) • φ.1 + (v_L.1 * -u.1 + u.1 * v_L.1) • φ.2 := by
              rw [add_smul, add_smul]; abel
        _ = φ.1 := by rw [c1, c2, one_zsmul, zero_zsmul, add_zero]
    · simp only [α, β, smul_add, smul_smul]
      have c1 : v_L.2 * u.2 + u.2 * (-v_L.2) = 0 := by ring
      have c2 : v_L.2 * (-u.1) + u.2 * v_L.1 = 1 := by
        have : v_L.2 * (-u.1) + u.2 * v_L.1 = latticeDet v_L u := by simp [latticeDet]; ring
        rw [this, hu_det]
      calc (v_L.2 * u.2) • φ.1 + (v_L.2 * -u.1) • φ.2 +
            ((u.2 * -v_L.2) • φ.1 + (u.2 * v_L.1) • φ.2)
          = (v_L.2 * u.2 + u.2 * -v_L.2) • φ.1 + (v_L.2 * -u.1 + u.2 * v_L.1) • φ.2 := by
              rw [add_smul, add_smul]; abel
        _ = φ.2 := by rw [c1, c2, zero_zsmul, one_zsmul, zero_add]
  let G : Set.Icc (0 : ℝ) 1 × Torus2 → S1xS2 := fun p =>
    let s := p.1.1
    let a := α p.2
    let b := β p.2
    (b, ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.sin (Real.pi * s) * s1Cos a,
        Real.sin (Real.pi * s) * s1Sin a,
        Real.cos (Real.pi * s)], by
      have hsq : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.sin (Real.pi * s) * s1Cos a,
            Real.sin (Real.pi * s) * s1Sin a,
            Real.cos (Real.pi * s)]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [WithLp.equiv_symm_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have ha := s1Cos_sq_add_s1Sin_sq a
        have hs := Real.sin_sq_add_cos_sq (Real.pi * s)
        nlinarith [sq_nonneg (Real.sin (Real.pi * s))]
      have hnorm : ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.sin (Real.pi * s) * s1Cos a,
            Real.sin (Real.pi * s) * s1Sin a,
            Real.cos (Real.pi * s)]‖ = 1 := by
        nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.sin (Real.pi * s) * s1Cos a,
            Real.sin (Real.pi * s) * s1Sin a,
            Real.cos (Real.pi * s)])]
      rw [Metric.mem_sphere, dist_zero_right]
      exact hnorm⟩)
  have hG_cont : Continuous G := by
    refine (hβ_cont.comp continuous_snd).prodMk (Continuous.subtype_mk ?_ _)
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    have hsin_s : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Torus2 => Real.sin (Real.pi * p.1.1)) :=
      Real.continuous_sin.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    have hcos_s : Continuous (fun p : Set.Icc (0 : ℝ) 1 × Torus2 => Real.cos (Real.pi * p.1.1)) :=
      Real.continuous_cos.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    fin_cases i
    · exact hsin_s.mul (continuous_s1Cos.comp (hα_cont.comp continuous_snd))
    · exact hsin_s.mul (continuous_s1Sin.comp (hα_cont.comp continuous_snd))
    · exact hcos_s
  have hβ_inv : ∀ φ₁ φ₂ : Torus2, InCircleSubgroup v_L φ₁ φ₂ → β φ₂ = β φ₁ := by
    rintro φ₁ φ₂ ⟨t, h1, h2⟩
    simp only [β, h1, h2, smul_add, zsmul_coe_s1]
    have hzero : (((-v_L.2 : ℤ) : ℝ) * ((v_L.1 : ℝ) * t) +
        ((v_L.1 : ℤ) : ℝ) * ((v_L.2 : ℝ) * t)) = 0 := by
      push_cast; ring
    calc (-v_L.2) • φ₁.1 + ((((-v_L.2 : ℤ) : ℝ) * ((v_L.1 : ℝ) * t) : ℝ) : S1) +
          (v_L.1 • φ₁.2 + ((((v_L.1 : ℤ) : ℝ) * ((v_L.2 : ℝ) * t) : ℝ) : S1))
        = (-v_L.2) • φ₁.1 + v_L.1 • φ₁.2 +
          ((((-v_L.2 : ℤ) : ℝ) * ((v_L.1 : ℝ) * t) +
            ((v_L.1 : ℤ) : ℝ) * ((v_L.2 : ℝ) * t) : ℝ) : S1) := by
            rw [QuotientAddGroup.mk_add]; abel
      _ = (-v_L.2) • φ₁.1 + v_L.1 • φ₁.2 := by
            rw [hzero, QuotientAddGroup.mk_zero, add_zero]
  have hG_wd : ∀ p q : Set.Icc (0 : ℝ) 1 × Torus2,
      (torusGluedSetoid v_L v_R).r p q → G p = G q := by
    rintro ⟨s₁, φ₁⟩ ⟨s₂, φ₂⟩ ⟨hs, hrel⟩
    subst hs
    rcases hrel with ⟨hs0, hL12⟩ | ⟨hs1, hR12⟩ | heq
    · dsimp only at hs0 hL12
      have hβ_eq := hβ_inv φ₁ φ₂ hL12
      apply Prod.ext
      · exact hβ_eq.symm
      · apply Subtype.ext; ext i
        fin_cases i
        · change Real.sin (Real.pi * s₁.1) * s1Cos (α φ₁) = Real.sin (Real.pi * s₁.1) * s1Cos (α φ₂)
          simp [hs0]
        · change Real.sin (Real.pi * s₁.1) * s1Sin (α φ₁) = Real.sin (Real.pi * s₁.1) * s1Sin (α φ₂)
          simp [hs0]
        · rfl
    · dsimp only at hs1 hR12
      have hβ_eq := hβ_inv φ₁ φ₂ ((hcircle_iff φ₁ φ₂).mp hR12)
      apply Prod.ext
      · exact hβ_eq.symm
      · apply Subtype.ext; ext i
        fin_cases i
        · change Real.sin (Real.pi * s₁.1) * s1Cos (α φ₁) = Real.sin (Real.pi * s₁.1) * s1Cos (α φ₂)
          simp [hs1, Real.sin_pi]
        · change Real.sin (Real.pi * s₁.1) * s1Sin (α φ₁) = Real.sin (Real.pi * s₁.1) * s1Sin (α φ₂)
          simp [hs1, Real.sin_pi]
        · rfl
    · subst heq; rfl
  let g : TorusGluedSpace v_L v_R → S1xS2 := Quotient.lift G hG_wd
  have hg_cont : Continuous g := continuous_quot_lift _ hG_cont
  have hg_inj : Function.Injective g := by
    intro x y hxy
    induction x using Quotient.ind with
    | _ p =>
      induction y using Quotient.ind with
      | _ q =>
        rcases p with ⟨s₁, φ₁⟩; rcases q with ⟨s₂, φ₂⟩
        have hβ_eq : β φ₁ = β φ₂ := congrArg Prod.fst hxy
        have h0 := congrArg (fun z : S1xS2 => z.2.1 0) hxy
        have h1 := congrArg (fun z : S1xS2 => z.2.1 1) hxy
        have h2 := congrArg (fun z : S1xS2 => z.2.1 2) hxy
        change Real.sin (Real.pi * s₁.1) * s1Cos (α φ₁) =
          Real.sin (Real.pi * s₂.1) * s1Cos (α φ₂) at h0
        change Real.sin (Real.pi * s₁.1) * s1Sin (α φ₁) =
          Real.sin (Real.pi * s₂.1) * s1Sin (α φ₂) at h1
        change Real.cos (Real.pi * s₁.1) = Real.cos (Real.pi * s₂.1) at h2
        have hs_eq : s₁ = s₂ := by
          apply Subtype.ext
          have harg := Real.strictAntiOn_cos.injOn
            ⟨by nlinarith [s₁.2.1, Real.pi_pos], by nlinarith [s₁.2.2, Real.pi_pos]⟩
            ⟨by nlinarith [s₂.2.1, Real.pi_pos], by nlinarith [s₂.2.2, Real.pi_pos]⟩
            h2
          exact mul_left_cancel₀ Real.pi_ne_zero harg
        subst hs_eq
        apply Quotient.sound
        refine ⟨rfl, ?_⟩
        have h_in_vL : InCircleSubgroup v_L φ₁ φ₂ := by
          obtain ⟨t, ht⟩ := Quotient.exists_rep (α φ₂ - α φ₁)
          have ht' : (t : S1) = α φ₂ - α φ₁ := ht
          refine ⟨t, ?_, ?_⟩
          · have hrec1 : v_L.1 • α φ₁ + u.1 • β φ₁ = φ₁.1 := congrArg Prod.fst (hreconstruct φ₁)
            have hrec2 : v_L.1 • α φ₂ + u.1 • β φ₂ = φ₂.1 := congrArg Prod.fst (hreconstruct φ₂)
            rw [← hrec1, ← hrec2, hβ_eq, ← zsmul_coe_s1, ht', smul_sub]; abel
          · have hrec1 : v_L.2 • α φ₁ + u.2 • β φ₁ = φ₁.2 := congrArg Prod.snd (hreconstruct φ₁)
            have hrec2 : v_L.2 • α φ₂ + u.2 • β φ₂ = φ₂.2 := congrArg Prod.snd (hreconstruct φ₂)
            rw [← hrec1, ← hrec2, hβ_eq, ← zsmul_coe_s1, ht', smul_sub]; abel
        by_cases hs0 : s₁.1 = 0
        · exact Or.inl ⟨hs0, h_in_vL⟩
        · by_cases hs1 : s₁.1 = 1
          · exact Or.inr (Or.inl ⟨hs1, (hcircle_iff φ₁ φ₂).mpr h_in_vL⟩)
          · right; right
            have hs_gt : 0 < s₁.1 := lt_of_le_of_ne s₁.2.1 (Ne.symm hs0)
            have hs_lt : s₁.1 < 1 := lt_of_le_of_ne s₁.2.2 hs1
            have hsin_pos : 0 < Real.sin (Real.pi * s₁.1) :=
              Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
            have hα_eq : α φ₁ = α φ₂ :=
              s1_eq_of_cos_sin_eq (mul_left_cancel₀ hsin_pos.ne' h0) (mul_left_cancel₀ hsin_pos.ne' h1)
            rw [← hreconstruct φ₁, ← hreconstruct φ₂, hα_eq, hβ_eq]
  have hg_surj : Function.Surjective g := by
    rintro ⟨b, y⟩
    have hy : ‖y.1‖ = 1 := by simp
    have hsq : y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq y.1
      rw [hy, one_pow] at h1
      simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three] using h1.symm
    have hy2_le : |y.1 2| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
    let sVal : ℝ := Real.arccos (y.1 2) / Real.pi
    have hs_mem : sVal ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le
      · rw [div_le_one Real.pi_pos]; exact Real.arccos_le_pi _
    have hcos_s : Real.cos (Real.pi * sVal) = y.1 2 := by
      have harg : Real.pi * sVal = Real.arccos (y.1 2) := by
        simp only [sVal]; field_simp [Real.pi_ne_zero]
      rw [harg, Real.cos_arccos (abs_le.mp hy2_le).1 (abs_le.mp hy2_le).2]
    let r : ℝ := Real.sin (Real.pi * sVal)
    have hr_nn : 0 ≤ r := Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [hs_mem.1, Real.pi_pos]) (by nlinarith [hs_mem.2, Real.pi_pos])
    have hr_sq : r ^ 2 = y.1 0 ^ 2 + y.1 1 ^ 2 := by
      have := Real.sin_sq_add_cos_sq (Real.pi * sVal)
      rw [hcos_s] at this
      nlinarith
    have ha_ex : ∃ a : S1, r * s1Cos a = y.1 0 ∧ r * s1Sin a = y.1 1 := by
      by_cases hr : r = 0
      · have hy0 : y.1 0 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
        have hy1 : y.1 1 = 0 := by nlinarith [sq_nonneg (y.1 0), sq_nonneg (y.1 1)]
        exact ⟨0, by simp [hr, hy0], by simp [hr, hy1]⟩
      · obtain ⟨a, ha1, ha2⟩ := exists_s1_cos_sin (x := y.1 0 / r) (y := y.1 1 / r) (by
          field_simp [hr]; linarith)
        exact ⟨a, by rw [ha1, mul_div_cancel₀ _ hr], by rw [ha2, mul_div_cancel₀ _ hr]⟩
    obtain ⟨a, ha0, ha1⟩ := ha_ex
    let φ : Torus2 := (v_L.1 • a + u.1 • b, v_L.2 • a + u.2 • b)
    have hαφ : α φ = a := by
      simp only [α, φ, smul_add, smul_smul]
      have c1 : u.2 * v_L.1 + (-u.1) * v_L.2 = 1 := by
        have : u.2 * v_L.1 + (-u.1) * v_L.2 = latticeDet v_L u := by simp [latticeDet]; ring
        rw [this, hu_det]
      have c2 : u.2 * u.1 + (-u.1) * u.2 = 0 := by ring
      calc (u.2 * v_L.1) • a + (u.2 * u.1) • b + (((-u.1) * v_L.2) • a + ((-u.1) * u.2) • b)
          = (u.2 * v_L.1 + (-u.1) * v_L.2) • a + (u.2 * u.1 + (-u.1) * u.2) • b := by
              rw [add_smul, add_smul]; abel
        _ = a := by rw [c1, c2, one_zsmul, zero_zsmul, add_zero]
    have hβφ : β φ = b := by
      simp only [β, φ, smul_add, smul_smul]
      have c1 : (-v_L.2) * v_L.1 + v_L.1 * v_L.2 = 0 := by ring
      have c2 : (-v_L.2) * u.1 + v_L.1 * u.2 = 1 := by
        have : (-v_L.2) * u.1 + v_L.1 * u.2 = latticeDet v_L u := by simp [latticeDet]; ring
        rw [this, hu_det]
      calc ((-v_L.2) * v_L.1) • a + ((-v_L.2) * u.1) • b + ((v_L.1 * v_L.2) • a + (v_L.1 * u.2) • b)
          = ((-v_L.2) * v_L.1 + v_L.1 * v_L.2) • a + ((-v_L.2) * u.1 + v_L.1 * u.2) • b := by
              rw [add_smul, add_smul]; abel
        _ = b := by rw [c1, c2, zero_zsmul, one_zsmul, zero_add]
    refine ⟨Quotient.mk _ (⟨sVal, hs_mem⟩, φ), ?_⟩
    apply Prod.ext
    · exact hβφ
    · apply Subtype.ext; ext i
      fin_cases i
      · change Real.sin (Real.pi * sVal) * s1Cos (α φ) = y.1 0
        rw [hαφ]; exact ha0
      · change Real.sin (Real.pi * sVal) * s1Sin (α φ) = y.1 1
        rw [hαφ]; exact ha1
      · change Real.cos (Real.pi * sVal) = y.1 2
        exact hcos_s
  have : CompactSpace (TorusGluedSpace v_L v_R) := Quotient.compactSpace
  exact ⟨hg_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩)⟩

end TorusGluingHomeomorphisms

/-! ## Section 4: Connection to `WeylBlackLens.vacuumLens` and Horizon Topology Exclusion -/

/-- Connect the full Weyl rod diagram to the horizon topology and ordinary corner count,
and exclude nontrivial lens spaces. -/
theorem weylLensExclusion_proof
    (S : SmoothVacuumBlackHoleExterior)
    (w : WeylBlackLens.Weyl) (e : WeylBlackLens.Pattern)
    (hred : WeylReduction S w e)
    (hcornerCard : Nat.card ({p ∈ S.slice | S.Φ₁ p = 0 ∧ S.Φ₂ p = 0} : Set S.M) =
      (e.left.sites.erase e.h).card + (e.right.sites.erase e.h).card) :
    (let corners : Set S.M := {p ∈ S.slice | S.Φ₁ p = 0 ∧ S.Φ₂ p = 0}
     (Nonempty (S.H ≃ₜ S3) ∧ Nat.card corners = 0) ∨
       (Nonempty (S.H ≃ₜ S1xS2) ∧ Nat.card corners = 1)) ∧
    ∀ (p q : ℕ) [NeZero p], 2 ≤ p → Nat.Coprime p q →
      ¬ Nonempty (S.H ≃ₜ LensSpace p q) := by
  obtain ⟨red⟩ := hred
  have hdiag := (WeylBlackLens.vacuumLens (decide (e.h = 0))).2
    ⟨w, e, red.exterior, by simp, rfl⟩
  have hL_prim : PrimitiveLatticeVec (e.left.rod e.h) :=
    ((red.exterior.ends .left).primitive e.h (red.exterior.ends .left).start).1
  have hR_prim : PrimitiveLatticeVec (e.right.rod e.h) :=
    ((red.exterior.ends .right).primitive e.h (red.exterior.ends .right).start).1
  have hleft_mem : e.h ∈ e.left.sites := (red.exterior.ends .left).start
  have hright_mem : e.h ∈ e.right.sites := (red.exterior.ends .right).start
  rw [Finset.card_erase_of_mem hleft_mem, Finset.card_erase_of_mem hright_mem] at hcornerCard
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdiag
  rcases hdiag with hS3 | hRing
  · have hleft : e.left.sites.card = 1 := by
      simpa only [WeylBlackLens.Pattern.diagram, List.length_map, Finset.length_sort,
        List.length_cons, List.length_nil] using congrArg (fun d => d.1.length) hS3
    have hright : e.right.sites.card = 1 := by
      simpa only [WeylBlackLens.Pattern.diagram, List.length_map, Finset.length_sort,
        List.length_cons, List.length_nil] using congrArg (fun d => d.2.1.length) hS3
    have hdet : (latticeDet (e.left.rod e.h) (e.right.rod e.h)).natAbs = 1 :=
      congrArg (fun d => d.2.2) hS3
    obtain ⟨homeo⟩ := torusGluedSpace_homeomorph_S3 hdet
    let horizon := red.horizonHomeo.trans homeo
    exact ⟨Or.inl ⟨⟨horizon⟩, by simpa [hleft, hright] using hcornerCard⟩,
      fun p q _ hp hc ⟨lens⟩ => not_homeomorph_S3_lensSpace hp hc ⟨horizon.symm.trans lens⟩⟩
  · have hleft : e.left.sites.card = 2 := by
      simpa only [WeylBlackLens.Pattern.diagram, List.length_map, Finset.length_sort,
        List.length_cons, List.length_nil] using congrArg (fun d => d.1.length) hRing
    have hright : e.right.sites.card = 1 := by
      simpa only [WeylBlackLens.Pattern.diagram, List.length_map, Finset.length_sort,
        List.length_cons, List.length_nil] using congrArg (fun d => d.2.1.length) hRing
    have hdet : (latticeDet (e.left.rod e.h) (e.right.rod e.h)).natAbs = 0 :=
      congrArg (fun d => d.2.2) hRing
    obtain ⟨homeo⟩ := torusGluedSpace_homeomorph_S1xS2 hL_prim hR_prim (Int.natAbs_eq_zero.mp hdet)
    let horizon := red.horizonHomeo.trans homeo
    exact ⟨Or.inr ⟨⟨horizon⟩, by simpa [hleft, hright] using hcornerCard⟩,
      fun p q _ hp hc ⟨lens⟩ =>
        not_homeomorph_S1xS2_lensSpace hp hc ⟨horizon.symm.trans lens⟩⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence
