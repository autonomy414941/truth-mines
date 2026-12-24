module

public import TruthMines.Results.AsymptoticallyKasnerInextendibility.LocalBoxDiamond
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TruthMines.Core.Geometry.Lorentzian.SmoothMetricConnection
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Matrix.Basic

/-!
# Anisotropic Sub-Ballistic Horn Separation and Collar Cylinder Confinement

This module proves `exists_collarCylinder_in_underGraph4`, confining a non-empty collar cylinder
`(0, τ_cyl] × closedBall x_center δ_cyl` around a sub-ballistic stem point `x_center` inside the
open under-graph region `{-G.h₀ / 5 < y₀ < G.f(z)}` of the `(1 / 500)`-nearly-Minkowski boundary
chart `G.c_al`, without assuming spatial homogeneity, spatial compactness, future
one-connectedness, global hyperbolicity, or the push-up lemma.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Bundle MeasureTheory
open scoped Manifold ContDiff Matrix BigOperators Classical

namespace TruthMines.Results.AsymptoticallyKasnerInextendibility

open TruthMines.Core.Geometry.Lorentzian

local notation "I₄" => 𝓘(ℝ, Vec4)

/-! ### 1. Upward Gronwall Shift Family in Sub-Ballistic Collar Coordinates -/

lemma atlasChart_field_smul4
    {X : Type*} [TopologicalSpace X] [ChartedSpace Vec4 X] [IsManifold I₄ ∞ X]
    (c : OpenPartialHomeomorph X Vec4) (a : ℝ) (v : Vec4) (p : X) :
    AtlasChart.field c (a • v) p = a • AtlasChart.field c v p := by
  rw [atlasChart_field_eq_sum4 c p (a • v), atlasChart_field_eq_sum4 c p v, Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp [smul_smul]

lemma continuousAt_finset_sum4
    {X : Type*} [TopologicalSpace X] {ι : Type*} (s : Finset ι)
    {f : ι → X → ℝ} {x : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x :=
  tendsto_finsetSum s fun i hi => hf i hi

lemma vec3_eq_sum_basisVec3 (v : Vec3) : v = ∑ i : Fin 3, (v i) • basisVec3 i := by
  ext j
  simp [Fin.sum_univ_three, basisVec3]
  fin_cases j <;> simp

/-- Logarithmic spatial Lipschitz weight `m(τ) = B.C_M * (1 - log τ) = B.C_M * (1 + |log τ|)`
on `(0, 1]`. -/
def collarLogWeight4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) (τ : ℝ) : ℝ :=
  B.C_M * (1 - Real.log τ)

lemma collarLogWeight4_eq_abs
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le1 : τ ≤ 1) :
    collarLogWeight4 B τ = B.C_M * (1 + |Real.log τ|) := by
  unfold collarLogWeight4
  have hlog : Real.log τ ≤ 0 := Real.log_nonpos hτ_pos.le hτ_le1
  rw [abs_of_nonpos hlog]
  ring

lemma collarLogWeight4_pos
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le1 : τ ≤ 1) :
    B.C_M ≤ collarLogWeight4 B τ := by
  rw [collarLogWeight4_eq_abs B hτ_pos hτ_le1]
  have hnn : 0 ≤ |Real.log τ| := abs_nonneg _
  nlinarith [B.hC_M_pos]

lemma collarLogWeight4_antitone
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (h₁₂ : τ₁ ≤ τ₂) :
    collarLogWeight4 B τ₂ ≤ collarLogWeight4 B τ₁ := by
  unfold collarLogWeight4
  have hlog : Real.log τ₁ ≤ Real.log τ₂ := Real.log_le_log hτ₁ h₁₂
  nlinarith [B.hC_M_pos]

/-- Exact Gronwall antiderivative
`Φ(τ) = B.C_M * B.C_speed * (τ^{B.δ₀} / B.δ₀) * (1 + 1 / B.δ₀ - log τ)` on `(0, ∞)`, satisfying
`Φ'(τ) = collarLogWeight4 B τ * B.C_speed * τ^{B.δ₀ - 1}`. -/
def collarGronwallPhi4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) (τ : ℝ) : ℝ :=
  B.C_M * B.C_speed * (Real.rpow τ B.δ₀ / B.δ₀) * (1 + 1 / B.δ₀ - Real.log τ)

lemma collarBox_C_speed_pos
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) : 0 < B.C_speed := by
  have hNb := B.hN_bounds B.T₁ ⟨B.hT₁_pos, le_rfl⟩ x_star
    (Metric.mem_closedBall_self B.hR_pos.le)
  have hN_pos : 0 < B.N_max := lt_of_lt_of_le B.hN_min_pos (hNb.1.trans hNb.2)
  rw [B.hC_speed_def]
  exact div_pos hN_pos (Real.sqrt_pos.mpr B.hlam_min_pos)

lemma hasDerivAt_collarGronwallPhi4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (collarGronwallPhi4 B)
      (collarLogWeight4 B τ * B.C_speed * Real.rpow τ (B.δ₀ - 1)) τ := by
  have hd1 : HasDerivAt (fun x => x ^ B.δ₀ / B.δ₀) (B.δ₀ * τ ^ (B.δ₀ - 1) / B.δ₀) τ :=
    (Real.hasDerivAt_rpow_const (p := B.δ₀) (x := τ) (Or.inl hτ.ne')).div_const B.δ₀
  have hd2 : HasDerivAt (fun x => (1 + 1 / B.δ₀) - Real.log x) (0 - τ⁻¹) τ :=
    (hasDerivAt_const τ (1 + 1 / B.δ₀)).sub (Real.hasDerivAt_log hτ.ne')
  have hprod : HasDerivAt
      (fun u => (B.C_M * B.C_speed) * ((u ^ B.δ₀ / B.δ₀) * ((1 + 1 / B.δ₀) - Real.log u)))
      ((B.C_M * B.C_speed) *
        ((B.δ₀ * τ ^ (B.δ₀ - 1) / B.δ₀) * (1 + 1 / B.δ₀ - Real.log τ) +
          (τ ^ B.δ₀ / B.δ₀) * (0 - τ⁻¹))) τ :=
    (hd1.mul hd2).const_mul (B.C_M * B.C_speed)
  have hfn : collarGronwallPhi4 B =
      fun u => (B.C_M * B.C_speed) * ((u ^ B.δ₀ / B.δ₀) * ((1 + 1 / B.δ₀) - Real.log u)) := by
    ext u; simp [collarGronwallPhi4]; ring
  rw [hfn]
  have hval : (B.C_M * B.C_speed) *
      ((B.δ₀ * τ ^ (B.δ₀ - 1) / B.δ₀) * (1 + 1 / B.δ₀ - Real.log τ) +
        (τ ^ B.δ₀ / B.δ₀) * (0 - τ⁻¹)) =
      collarLogWeight4 B τ * B.C_speed * Real.rpow τ (B.δ₀ - 1) := by
    have hδ_ne : B.δ₀ ≠ 0 := B.hδ₀_pos.ne'
    have hrp : τ ^ B.δ₀ * τ⁻¹ = τ ^ (B.δ₀ - 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hτ, ← sub_eq_add_neg]
    unfold collarLogWeight4
    simp only [real_rpow_eq_pow, zero_sub]
    have h1 : B.δ₀ * τ ^ (B.δ₀ - 1) / B.δ₀ = τ ^ (B.δ₀ - 1) :=
      mul_div_cancel_left₀ _ hδ_ne
    have h2 : (τ ^ B.δ₀ / B.δ₀) * (-τ⁻¹) = -(τ ^ (B.δ₀ - 1) / B.δ₀) := by
      calc (τ ^ B.δ₀ / B.δ₀) * (-τ⁻¹) = -((τ ^ B.δ₀ * τ⁻¹) / B.δ₀) := by ring
        _ = -(τ ^ (B.δ₀ - 1) / B.δ₀) := by rw [hrp]
    rw [h1, h2]
    field_simp [hδ_ne]
    ring
  rwa [hval] at hprod

lemma contDiffOn_collarGronwallPhi4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) :
    ContDiffOn ℝ (⊤ : ℕ∞) (collarGronwallPhi4 B) (Set.Ioi (0 : ℝ)) := by
  intro τ hτ
  have hpos : 0 < τ := hτ
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => Real.rpow u B.δ₀ / B.δ₀) τ := by
    simp only [real_rpow_eq_pow]
    exact (ContDiffAt.rpow contDiffAt_id contDiffAt_const hpos.ne').div_const B.δ₀
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun u : ℝ => 1 + 1 / B.δ₀ - Real.log u) τ :=
    contDiffAt_const.sub (Real.contDiffAt_log.mpr hpos.ne')
  have hfn : collarGronwallPhi4 B =
      fun u => (B.C_M * B.C_speed) * ((Real.rpow u B.δ₀ / B.δ₀) * (1 + 1 / B.δ₀ - Real.log u)) := by
    ext u; unfold collarGronwallPhi4; ring
  rw [hfn]
  exact (contDiffAt_const.mul (h1.mul h2)).contDiffWithinAt

lemma collarGronwallPhi4_bounds
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 B.T₁) :
    0 < collarGronwallPhi4 B τ ∧ collarGronwallPhi4 B τ ≤ collarGronwallPhi4 B B.T₁ := by
  have hC_pos : 0 < B.C_speed := collarBox_C_speed_pos B
  have hτ_le1 : τ ≤ 1 := hτ.2.trans (B.hT₁_le_quarter.trans (by norm_num))
  have hlog : Real.log τ ≤ 0 := Real.log_nonpos hτ.1.le hτ_le1
  have hpos : 0 < collarGronwallPhi4 B τ := by
    unfold collarGronwallPhi4
    refine mul_pos (mul_pos (mul_pos B.hC_M_pos hC_pos)
      (div_pos (Real.rpow_pos_of_pos hτ.1 _) B.hδ₀_pos)) ?_
    have : 0 < 1 / B.δ₀ := one_div_pos.mpr B.hδ₀_pos
    linarith
  have hmono : MonotoneOn (collarGronwallPhi4 B) (Set.Icc τ B.T₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc τ B.T₁) ?_ ?_ ?_
    · intro u hu
      exact (hasDerivAt_collarGronwallPhi4 B (lt_of_lt_of_le hτ.1 hu.1)).continuousAt.continuousWithinAt
    · intro u hu
      exact (hasDerivAt_collarGronwallPhi4 B
        (lt_of_lt_of_le hτ.1 (interior_subset hu).1)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hτ.1 (interior_subset hu).1
      have hu_le1 : u ≤ 1 := (interior_subset hu).2.trans (B.hT₁_le_quarter.trans (by norm_num))
      rw [(hasDerivAt_collarGronwallPhi4 B hu_pos).deriv]
      have hm_pos : 0 < collarLogWeight4 B u :=
        lt_of_lt_of_le B.hC_M_pos (collarLogWeight4_pos B hu_pos hu_le1)
      exact mul_nonneg (mul_nonneg hm_pos.le hC_pos.le) (Real.rpow_pos_of_pos hu_pos _).le
  exact ⟨hpos, hmono ⟨le_rfl, hτ.2⟩ ⟨hτ.2, le_rfl⟩ hτ.2⟩

/-- Smoothness of a 1D antiderivative whose derivative is `C^∞`. -/
lemma contDiff_top_of_hasDerivAt4 {F g_fn : ℝ → ℝ}
    (hd : ∀ s : ℝ, HasDerivAt F (g_fn s) s) (hg : ContDiff ℝ (⊤ : ℕ∞) g_fn) :
    ContDiff ℝ (⊤ : ℕ∞) F := by
  have hdiff : Differentiable ℝ F := fun s => (hd s).differentiableAt
  have hderiv : deriv F = g_fn := funext fun s => (hd s).deriv
  rw [contDiff_infty]
  intro n
  cases n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ m =>
    push_cast
    rw [contDiff_succ_iff_deriv]
    refine ⟨hdiff, by simp, ?_⟩
    rw [hderiv]
    exact hg.of_le (by simp)

/-- Universal shift threshold `η_allow(B) > 0` depending only on `B : LocalCollarBox4 C x_star`
for base curves confined to `closedBall x_star (9 * B.R_star / 16)`. -/
def collarGronwallEtaAllow4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) : ℝ :=
  let E_max : ℝ := Real.exp (2 * collarGronwallPhi4 B B.T₁)
  min (1 / (4 * E_max))
    (min (B.C_M * B.ρ_max / E_max)
      (B.C_M * (B.R_star / 16) / E_max))

lemma collarGronwallEtaAllow4_pos
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star) : 0 < collarGronwallEtaAllow4 B := by
  unfold collarGronwallEtaAllow4
  have hE : 0 < Real.exp (2 * collarGronwallPhi4 B B.T₁) := Real.exp_pos _
  exact lt_min (by positivity)
    (lt_min (div_pos (mul_pos B.hC_M_pos B.hρ_max_pos) hE)
      (div_pos (mul_pos B.hC_M_pos (by linarith [B.hR_pos])) hE))

set_option maxHeartbeats 2000000 in
/-- **1-Parameter Upward Gronwall Shift Family in `B.openBox`:**
Given a smooth `g`-future-timelike base curve `β : ℝ → M` mapping `[0, 1]` into `B.openBox`, a
continuous cutoff time `u_cut : ℝ → ℝ` on `[r_a, r_b]` with `u_cut r ∈ (0, 1]`, and a continuous
target spatial coordinate `x_tgt : ℝ → Vec3` on `[r_a, r_b]` whose logarithmic shift size
`η₀(r) := collarLogWeight4 B (τ(u_cut r)) * ‖x_tgt r - X(u_cut r)‖` is sufficiently small, there
exists a family `Γ : ℝ → ℝ → M` such that:
1. `Γ` is jointly continuous on `[r_a, r_b] × [0, 1]`, and for each `r ∈ [r_a, r_b]`, `v ↦ Γ r v`
   is `C^∞` on `ℝ`, maps `[0, 1]` into `B.openBox`, and is `g`-future-timelike on `[0, 1]`;
2. `C.chart (Γ r 1) = joinTimeSpatial4 (τ(u_cut r)) (x_tgt r)` (matching target `(τ, X)`);
3. If `x_tgt r = X(u_cut r)`, then `∀ v ∈ [0, 1], Γ r v = β (v * u_cut r)`;
4. Uniform `C.chart`-proximity: `∀ r ∈ [r_a, r_b], ∀ v ∈ [0, 1],
   (C.chart (Γ r v)) 0 = (C.chart (β (v * u_cut r))) 0` and
   `‖C.chart (Γ r v) - C.chart (β (v * u_cut r))‖ ≤ δ_tol`. -/
lemma exists_upward_gronwall_shift_family4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star)
    {β : ℝ → M} (hβ_smooth : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β)
    (hβ_box : ∀ u ∈ Set.Icc (0 : ℝ) 1, β u ∈ B.openBox)
    (hβ_rad : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      spatialProj4 (C.chart (β u)) ∈ Metric.closedBall x_star (9 * B.R_star / 16))
    (hβ_causal : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      g.form (β u) (curveVelocity (I := I₄) β u) (curveVelocity (I := I₄) β u) < 0 ∧
      g.form (β u) (T.field (β u)) (curveVelocity (I := I₄) β u) < 0) :
    ∃ G_pt : ℝ → Vec3 → ℝ → M,
      ∀ {r_a r_b δ_tol : ℝ}, r_a ≤ r_b → 0 < δ_tol →
        ∀ {u_cut : ℝ → ℝ}, ContinuousOn u_cut (Set.Icc r_a r_b) →
        (∀ r ∈ Set.Icc r_a r_b, u_cut r ∈ Set.Ioc (0 : ℝ) 1) →
        ∀ {x_tgt : ℝ → Vec3}, ContinuousOn x_tgt (Set.Icc r_a r_b) →
        (∀ r ∈ Set.Icc r_a r_b,
          collarLogWeight4 B ((C.chart (β (u_cut r))) 0) *
            ‖x_tgt r - spatialProj4 (C.chart (β (u_cut r)))‖ ≤
            min (collarGronwallEtaAllow4 B)
              (B.C_M * Real.exp (-2 * collarGronwallPhi4 B B.T₁) * (δ_tol / 2))) →
        ∃ Γ : ℝ → ℝ → M,
          (∀ r ∈ Set.Icc r_a r_b, ∀ v ∈ Set.Icc (0 : ℝ) 1,
            Γ r v = G_pt (u_cut r) (x_tgt r) v) ∧
          ContinuousOn (fun p : ℝ × ℝ => Γ p.1 p.2)
            (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) ∧
          (∀ r ∈ Set.Icc r_a r_b, ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ (Γ r)) ∧
          (∀ r ∈ Set.Icc r_a r_b, ∀ v ∈ Set.Icc (0 : ℝ) 1,
            Γ r v ∈ B.openBox ∧
            g.form (Γ r v) (curveVelocity (I := I₄) (Γ r) v)
              (curveVelocity (I := I₄) (Γ r) v) < 0 ∧
            g.form (Γ r v) (T.field (Γ r v)) (curveVelocity (I := I₄) (Γ r) v) < 0) ∧
          (∀ r ∈ Set.Icc r_a r_b,
            C.chart (Γ r 1) =
              joinTimeSpatial4 ((C.chart (β (u_cut r))) 0) (x_tgt r)) ∧
          (∀ r ∈ Set.Icc r_a r_b,
            x_tgt r = spatialProj4 (C.chart (β (u_cut r))) →
              ∀ v ∈ Set.Icc (0 : ℝ) 1, Γ r v = β (v * u_cut r)) ∧
          (∀ r ∈ Set.Icc r_a r_b, ∀ v ∈ Set.Icc (0 : ℝ) 1,
            (C.chart (Γ r v)) 0 = (C.chart (β (v * u_cut r))) 0 ∧
            ‖C.chart (Γ r v) - C.chart (β (v * u_cut r))‖ < δ_tol) := by
  have hpre_open : IsOpen (β ⁻¹' B.openBox) :=
    B.isOpen_openBox.preimage hβ_smooth.continuous
  obtain ⟨δ_th, hδ_th_pos, hδ_th_sub⟩ :=
    isCompact_Icc.exists_thickening_subset_open hpre_open hβ_box
  let δ_ext : ℝ := min (δ_th / 2) (1 / 4)
  have hδ_ext_pos : 0 < δ_ext := lt_min (half_pos hδ_th_pos) (by norm_num)
  have hIcc_ext_box : ∀ u ∈ Set.Icc (-δ_ext) (1 + δ_ext), β u ∈ B.openBox := by
    intro u hu
    apply hδ_th_sub
    rw [Metric.mem_thickening_iff]
    by_cases hu0 : u < 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg hu0]
      have : δ_ext ≤ δ_th / 2 := min_le_left _ _
      linarith [hu.1]
    · by_cases hu1 : 1 < u
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu1)]
        have : δ_ext ≤ δ_th / 2 := min_le_left _ _
        linarith [hu.2]
      · refine ⟨u, ⟨not_lt.mp hu0, not_lt.mp hu1⟩, ?_⟩
        rw [dist_self]; exact hδ_th_pos
  let cl : ℝ → ℝ := smoothClampInterval4 δ_ext
  let β_cl : ℝ → M := fun u => β (cl u)
  have hβ_cl_smooth : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β_cl :=
    hβ_smooth.comp (contDiff_smoothClampInterval4 δ_ext).contMDiff
  have hβ_cl_box : ∀ u : ℝ, β_cl u ∈ B.openBox := fun u =>
    hIcc_ext_box (cl u) (smoothClampInterval4_mem_Icc hδ_ext_pos u)
  have hcl_id : ∀ u ∈ Set.Icc (0 : ℝ) 1, cl u = u := fun u hu =>
    smoothClampInterval4_eq_self hδ_ext_pos
      ⟨by linarith [hu.1, hδ_ext_pos], by linarith [hu.2, hδ_ext_pos]⟩
  let Y_cl : ℝ → Vec4 := fun u => C.chart (β_cl u)
  have hY_cl_smooth : ContDiff ℝ (⊤ : ℕ∞) Y_cl := by
    rw [← contMDiff_iff_contDiff]
    intro u
    exact (contMDiffAt_of_mem_maximalAtlas C.chart_mem (hβ_cl_box u).1).comp u
      hβ_cl_smooth.contMDiffAt
  let τ_cl : ℝ → ℝ := fun u => (Y_cl u) 0
  let X_cl : ℝ → Vec3 := fun u => spatialProj4 (Y_cl u)
  have hτ_cl_smooth : ContDiff ℝ (⊤ : ℕ∞) τ_cl := (coordCLM4 0).contDiff.comp hY_cl_smooth
  have hX_cl_smooth : ContDiff ℝ (⊤ : ℕ∞) X_cl := spatialProjCLM4.contDiff.comp hY_cl_smooth
  have hτ_cl_Ioo : ∀ u : ℝ, τ_cl u ∈ Set.Ioo 0 B.T₁ := fun u => (hβ_cl_box u).2.1
  let E_max : ℝ := Real.exp (2 * collarGronwallPhi4 B B.T₁)
  have hE_max_pos : 0 < E_max := Real.exp_pos _
  let η_allow : ℝ := collarGronwallEtaAllow4 B
  have hη_allow_pos : 0 < η_allow := collarGronwallEtaAllow4_pos B
  let Φ_u : ℝ → ℝ := fun u => collarGronwallPhi4 B (τ_cl u)
  have hΦ_u_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ_u :=
    (contDiffOn_collarGronwallPhi4 B).comp_contDiff hτ_cl_smooth fun u => (hτ_cl_Ioo u).1
  let exp2Φ : ℝ → ℝ := fun u => Real.exp (2 * Φ_u u)
  have hexp2Φ_smooth : ContDiff ℝ (⊤ : ℕ∞) exp2Φ :=
    Real.contDiff_exp.comp (contDiff_const.mul hΦ_u_smooth)
  let dX_i : Fin 3 → ℝ → ℝ := fun i u => deriv (fun s => (X_cl s) i) u
  have hdX_i_smooth : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (dX_i i) := by
    intro i
    have hXi : ContDiff ℝ (⊤ : ℕ∞) (fun s => (X_cl s) i) :=
      ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff).comp hX_cl_smooth
    exact (contDiff_infty_iff_deriv.mp hXi).2
  let B_int : Fin 3 → ℝ → ℝ := fun i u =>
    ∫ s in (0 : ℝ)..u, exp2Φ s * dX_i i s
  have hB_int_deriv : ∀ (i : Fin 3) (u : ℝ),
      HasDerivAt (B_int i) (exp2Φ u * dX_i i u) u := by
    intro i u
    have hcont : Continuous (fun s => exp2Φ s * dX_i i s) :=
      hexp2Φ_smooth.continuous.mul (hdX_i_smooth i).continuous
    exact intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 u)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 u))
      hcont.continuousAt
  have hB_int_smooth : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (B_int i) := fun i =>
    contDiff_top_of_hasDerivAt4 (hB_int_deriv i) (hexp2Φ_smooth.mul (hdX_i_smooth i))
  let Y_pt : ℝ → Vec3 → ℝ → Vec4 := fun u_val x_val v =>
    let η_pt := collarLogWeight4 B (τ_cl u_val) * ‖x_val - X_cl u_val‖
    joinTimeSpatial4 (τ_cl (v * u_val))
      (WithLp.toLp 2 (fun i : Fin 3 =>
        x_val i - ((X_cl u_val) i - (X_cl (v * u_val)) i) +
          2 * η_pt * (B_int i u_val - B_int i (v * u_val))))
  refine ⟨fun u_val x_val v => C.chart.symm (Y_pt u_val x_val v), ?_⟩
  intro r_a r_b δ_tol _hr_ab hδ_tol u_cut hu_cont hu_mem x_tgt hx_cont hη_small
  let η₀_fn : ℝ → ℝ := fun r =>
    collarLogWeight4 B (τ_cl (u_cut r)) * ‖x_tgt r - X_cl (u_cut r)‖
  let X_tilde : ℝ → ℝ → Vec3 := fun r v =>
    WithLp.toLp 2 (fun i : Fin 3 =>
      (x_tgt r) i - ((X_cl (u_cut r)) i - (X_cl (v * u_cut r)) i) +
        2 * η₀_fn r * (B_int i (u_cut r) - B_int i (v * u_cut r)))
  let Y_tilde : ℝ → ℝ → Vec4 := fun r v =>
    joinTimeSpatial4 (τ_cl (v * u_cut r)) (X_tilde r v)
  have hβ_eq_on : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      β_cl u = β u ∧ Y_cl u = C.chart (β u) ∧
      τ_cl u = (C.chart (β u)) 0 ∧ X_cl u = spatialProj4 (C.chart (β u)) := by
    intro u hu
    have hc := hcl_id u hu
    exact ⟨by dsimp [β_cl]; rw [hc], by dsimp [Y_cl, β_cl]; rw [hc],
      by dsimp [τ_cl, Y_cl, β_cl]; rw [hc], by dsimp [X_cl, Y_cl, β_cl]; rw [hc]⟩
  let w_β : ℝ → Vec4 := fun u => mvfderiv I₄ C.chart (β u) (curveVelocity (I := I₄) β u)
  have hdY_on : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Y_cl (w_β u) u := by
    intro u hu
    have hd_β : HasDerivAt (fun s => C.chart (β s)) (w_β u) u :=
      hasDerivAt_chart_comp_curve4 C.chart C.chart_mem hβ_smooth (hβ_box u hu).1
    have hev : Y_cl =ᶠ[𝓝 u] fun s => C.chart (β s) := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show u ∈ Set.Ioo (-δ_ext / 2) (1 + δ_ext / 2) from
          ⟨by linarith [hu.1, hδ_ext_pos], by linarith [hu.2, hδ_ext_pos]⟩)] with s hs
      dsimp [Y_cl, β_cl, cl]
      rw [smoothClampInterval4_eq_self hδ_ext_pos ⟨hs.1.le, hs.2.le⟩]
    exact hd_β.congr_of_eventuallyEq hev
  have hdτ_on : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt τ_cl ((w_β u) 0) u := fun u hu =>
    (coordCLM4 0).hasFDerivAt.comp_hasDerivAt u (hdY_on u hu)
  have hdX_on : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt X_cl (spatialProj4 (w_β u)) u := fun u hu =>
    spatialProjCLM4.hasFDerivAt.comp_hasDerivAt u (hdY_on u hu)
  have hdXi_eq : ∀ (i : Fin 3) (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 →
      dX_i i u = (spatialProj4 (w_β u)) i := by
    intro i u hu
    have hd := ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u (hdX_on u hu))
    exact hd.deriv
  have hw_β_bds : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (w_β u) 0 < 0 ∧
      collarNormQuad C (τ_cl u) (X_cl u) (spatialProj4 (w_β u)) < ((w_β u) 0) ^ 2 ∧
      ‖spatialProj4 (w_β u)‖ ≤ B.C_speed * Real.rpow (τ_cl u) (B.δ₀ - 1) * (-(w_β u) 0) := by
    intro u hu
    obtain ⟨_, _, hτ_eq, hX_eq⟩ := hβ_eq_on u hu
    rw [hτ_eq, hX_eq]
    exact collarBox_timelike_velocity_bounds4 B (hβ_box u hu).1
      ⟨(hβ_box u hu).2.1.1, (hβ_box u hu).2.1.2.le⟩
      (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [B.hR_pos])
        (hβ_box u hu).2.2))
      (hβ_causal u hu).1 (hβ_causal u hu).2
  have hτ_strict : StrictAntiOn τ_cl (Set.Icc (0 : ℝ) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      hτ_cl_smooth.continuous.continuousOn fun u hu => ?_
    rw [(hdτ_on u (interior_subset hu)).deriv]
    exact (hw_β_bds u (interior_subset hu)).1
  have hX_tilde_bound : ∀ r ∈ Set.Icc r_a r_b, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      collarLogWeight4 B (τ_cl (v * u_cut r)) *
        ‖X_tilde r v - X_cl (v * u_cut r)‖ ≤
          η₀_fn r * exp2Φ (v * u_cut r) ∧
      ‖X_tilde r v - X_cl (v * u_cut r)‖ ≤
        (η₀_fn r * E_max) / B.C_M ∧
      X_tilde r v ∈ Metric.ball x_star (3 * B.R_star / 4) ∧
      Y_tilde r v ∈ C.chart.target := by
    intro r hr v hv
    have hu_r := hu_mem r hr
    have hvu_mem : v * u_cut r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hv.1 hu_r.1.le, (mul_le_of_le_one_left hu_r.1.le hv.2).trans hu_r.2⟩
    have hu_Icc : u_cut r ∈ Set.Icc (0 : ℝ) 1 := ⟨hu_r.1.le, hu_r.2⟩
    have hvu_le_u : v * u_cut r ≤ u_cut r := mul_le_of_le_one_left hu_r.1.le hv.2
    have hη_nn : 0 ≤ η₀_fn r := by
      dsimp [η₀_fn]
      have hτ_le1 : τ_cl (u_cut r) ≤ 1 :=
        (hτ_cl_Ioo (u_cut r)).2.le.trans (B.hT₁_le_quarter.trans (by norm_num))
      exact mul_nonneg (lt_of_lt_of_le B.hC_M_pos
        (collarLogWeight4_pos B (hτ_cl_Ioo (u_cut r)).1 hτ_le1)).le (norm_nonneg _)
    have hdiff_i : ∀ i : Fin 3,
        (X_tilde r v - X_cl (v * u_cut r)) i =
          (x_tgt r - X_cl (u_cut r)) i +
            2 * η₀_fn r * (∫ s in (v * u_cut r)..(u_cut r), exp2Φ s * dX_i i s) := by
      intro i
      have hint_sub : B_int i (u_cut r) - B_int i (v * u_cut r) =
          ∫ s in (v * u_cut r)..(u_cut r), exp2Φ s * dX_i i s := by
        have hc : Continuous (fun s => exp2Φ s * dX_i i s) :=
          hexp2Φ_smooth.continuous.mul (hdX_i_smooth i).continuous
        symm
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => hB_int_deriv i s) (hc.intervalIntegrable _ _)
      change (X_tilde r v) i - (X_cl (v * u_cut r)) i =
        (x_tgt r) i - (X_cl (u_cut r)) i +
          2 * η₀_fn r * (∫ s in (v * u_cut r)..(u_cut r), exp2Φ s * dX_i i s)
      dsimp [X_tilde]
      rw [hint_sub]
      ring
    have hproj_gron : ∀ e : Vec3, ‖e‖ ≤ 1 →
        collarLogWeight4 B (τ_cl (v * u_cut r)) *
          vec3InnerCLM e (X_tilde r v - X_cl (v * u_cut r)) ≤
          η₀_fn r * exp2Φ (v * u_cut r) := by
      intro e he_norm
      have dinner : vec3InnerCLM e (X_tilde r v - X_cl (v * u_cut r)) =
          vec3InnerCLM e (x_tgt r - X_cl (u_cut r)) +
            2 * η₀_fn r *
              (∫ s in (v * u_cut r)..(u_cut r),
                exp2Φ s * (∑ i : Fin 3, e i * dX_i i s)) := by
        rw [vec3InnerCLM_apply, vec3InnerCLM_apply]
        have hsum_int : ∑ i : Fin 3,
            e i * (∫ s in (v * u_cut r)..(u_cut r), exp2Φ s * dX_i i s) =
            ∫ s in (v * u_cut r)..(u_cut r),
              exp2Φ s * (∑ i : Fin 3, e i * dX_i i s) := by
          have h1 : ∀ i : Fin 3,
              e i * (∫ s in (v * u_cut r)..(u_cut r), exp2Φ s * dX_i i s) =
                ∫ s in (v * u_cut r)..(u_cut r), e i * (exp2Φ s * dX_i i s) := fun i =>
            (intervalIntegral.integral_const_mul (e i) _).symm
          simp_rw [h1]
          rw [← intervalIntegral.integral_finsetSum]
          · refine intervalIntegral.integral_congr fun s _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          · intro i _
            exact (continuous_const.mul (hexp2Φ_smooth.continuous.mul
              (hdX_i_smooth i).continuous)).intervalIntegrable _ _
        calc ∑ i : Fin 3, e i * (X_tilde r v - X_cl (v * u_cut r)) i
            = ∑ i : Fin 3, e i * ((x_tgt r - X_cl (u_cut r)) i +
                2 * η₀_fn r * (∫ s in (v * u_cut r)..(u_cut r), exp2Φ s * dX_i i s)) := by
              refine Finset.sum_congr rfl fun i _ => by rw [hdiff_i i]
          _ = (∑ i : Fin 3, e i * (x_tgt r - X_cl (u_cut r)) i) +
                2 * η₀_fn r * (∑ i : Fin 3, e i *
                  (∫ s in (v * u_cut r)..(u_cut r), exp2Φ s * dX_i i s)) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = _ := by rw [hsum_int]
      have hm_le_end : collarLogWeight4 B (τ_cl (v * u_cut r)) ≤
          collarLogWeight4 B (τ_cl (u_cut r)) :=
        collarLogWeight4_antitone B (hτ_cl_Ioo (u_cut r)).1
          (hτ_strict.antitoneOn hvu_mem hu_Icc hvu_le_u)
      have hm_pos_vu : 0 < collarLogWeight4 B (τ_cl (v * u_cut r)) :=
        lt_of_lt_of_le B.hC_M_pos (collarLogWeight4_pos B (hτ_cl_Ioo (v * u_cut r)).1
          ((hτ_cl_Ioo (v * u_cut r)).2.le.trans (B.hT₁_le_quarter.trans (by norm_num))))
      have hterm1 : collarLogWeight4 B (τ_cl (v * u_cut r)) *
          vec3InnerCLM e (x_tgt r - X_cl (u_cut r)) ≤ η₀_fn r := by
        have hinn : vec3InnerCLM e (x_tgt r - X_cl (u_cut r)) ≤
            ‖x_tgt r - X_cl (u_cut r)‖ := by
          calc vec3InnerCLM e (x_tgt r - X_cl (u_cut r))
              ≤ |vec3InnerCLM e (x_tgt r - X_cl (u_cut r))| := le_abs_self _
            _ ≤ ‖e‖ * ‖x_tgt r - X_cl (u_cut r)‖ := abs_vec3InnerCLM_le _ _
            _ ≤ 1 * ‖x_tgt r - X_cl (u_cut r)‖ :=
                mul_le_mul_of_nonneg_right he_norm (norm_nonneg _)
            _ = ‖x_tgt r - X_cl (u_cut r)‖ := one_mul _
        calc collarLogWeight4 B (τ_cl (v * u_cut r)) *
              vec3InnerCLM e (x_tgt r - X_cl (u_cut r))
            ≤ collarLogWeight4 B (τ_cl (v * u_cut r)) * ‖x_tgt r - X_cl (u_cut r)‖ :=
              mul_le_mul_of_nonneg_left hinn hm_pos_vu.le
          _ ≤ collarLogWeight4 B (τ_cl (u_cut r)) * ‖x_tgt r - X_cl (u_cut r)‖ :=
              mul_le_mul_of_nonneg_right hm_le_end (norm_nonneg _)
          _ = η₀_fn r := rfl
      let G_anti : ℝ → ℝ := fun s => -(1 / 2 : ℝ) * exp2Φ s
      have hdG_on : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt G_anti
            (exp2Φ s * (collarLogWeight4 B (τ_cl s) * B.C_speed *
              Real.rpow (τ_cl s) (B.δ₀ - 1) * (-(w_β s) 0))) s := by
        intro s hs
        have hdΦ := (hasDerivAt_collarGronwallPhi4 B (hτ_cl_Ioo s).1).comp s (hdτ_on s hs)
        have hd_exp := ((hdΦ.const_mul (2 : ℝ)).exp).const_mul (-(1 / 2 : ℝ))
        have hfn : G_anti = fun u => -(1 / 2 : ℝ) * Real.exp (2 * (collarGronwallPhi4 B (τ_cl u))) := rfl
        rw [hfn]
        have hval : -(1 / 2 : ℝ) * (Real.exp (2 * collarGronwallPhi4 B (τ_cl s)) *
            (2 * ((collarLogWeight4 B (τ_cl s) * B.C_speed *
              Real.rpow (τ_cl s) (B.δ₀ - 1)) * (w_β s) 0))) =
            exp2Φ s * (collarLogWeight4 B (τ_cl s) * B.C_speed *
              Real.rpow (τ_cl s) (B.δ₀ - 1) * (-(w_β s) 0)) := by
          dsimp [exp2Φ, Φ_u]; ring
        simpa only [Function.comp_apply, hval] using hd_exp
      have hint_bound : collarLogWeight4 B (τ_cl (v * u_cut r)) *
          (∫ s in (v * u_cut r)..(u_cut r),
            exp2Φ s * (∑ i : Fin 3, e i * dX_i i s)) ≤
          (1 / 2 : ℝ) * (exp2Φ (v * u_cut r) - exp2Φ (u_cut r)) := by
        rw [← intervalIntegral.integral_const_mul]
        have hftc : ∫ s in (v * u_cut r)..(u_cut r),
            exp2Φ s * (collarLogWeight4 B (τ_cl s) * B.C_speed *
              Real.rpow (τ_cl s) (B.δ₀ - 1) * (-(w_β s) 0)) =
            (1 / 2 : ℝ) * (exp2Φ (v * u_cut r) - exp2Φ (u_cut r)) := by
          have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s hs => hdG_on s (by
              rw [Set.uIcc_of_le hvu_le_u] at hs
              exact ⟨hvu_mem.1.trans hs.1, hs.2.trans hu_Icc.2⟩))
            (by
              have hcont_g : ContinuousOn
                  (fun s => exp2Φ s * (collarLogWeight4 B (τ_cl s) * B.C_speed *
                    Real.rpow (τ_cl s) (B.δ₀ - 1) * (-(w_β s) 0)))
                  (Set.uIcc (v * u_cut r) (u_cut r)) := by
                have heq_d : Set.EqOn
                    (fun s => deriv G_anti s)
                    (fun s => exp2Φ s * (collarLogWeight4 B (τ_cl s) * B.C_speed *
                      Real.rpow (τ_cl s) (B.δ₀ - 1) * (-(w_β s) 0)))
                    (Set.uIcc (v * u_cut r) (u_cut r)) := by
                  intro s hs
                  rw [Set.uIcc_of_le hvu_le_u] at hs
                  exact (hdG_on s ⟨hvu_mem.1.trans hs.1, hs.2.trans hu_Icc.2⟩).deriv
                have hG_sm : ContDiff ℝ (⊤ : ℕ∞) G_anti := contDiff_const.mul hexp2Φ_smooth
                exact (contDiff_infty_iff_deriv.mp hG_sm).2.continuous.continuousOn.congr heq_d.symm
              exact hcont_g.intervalIntegrable)
          rw [hsub]; dsimp [G_anti]; ring
        rw [← hftc]
        refine intervalIntegral.integral_mono_on hvu_le_u ?_ ?_ ?_
        · exact (continuous_const.mul (hexp2Φ_smooth.continuous.mul
            (continuous_finsetSum _ fun i _ =>
              continuous_const.mul (hdX_i_smooth i).continuous))).intervalIntegrable _ _
        · have heq_d : Set.EqOn (fun s => deriv G_anti s)
              (fun s => exp2Φ s * (collarLogWeight4 B (τ_cl s) * B.C_speed *
                Real.rpow (τ_cl s) (B.δ₀ - 1) * (-(w_β s) 0)))
              (Set.uIcc (v * u_cut r) (u_cut r)) := by
            intro s hs
            rw [Set.uIcc_of_le hvu_le_u] at hs
            exact (hdG_on s ⟨hvu_mem.1.trans hs.1, hs.2.trans hu_Icc.2⟩).deriv
          have hG_sm : ContDiff ℝ (⊤ : ℕ∞) G_anti := contDiff_const.mul hexp2Φ_smooth
          exact ((contDiff_infty_iff_deriv.mp hG_sm).2.continuous.continuousOn.congr heq_d.symm).intervalIntegrable
        · intro s hs
          have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hvu_mem.1.trans hs.1, hs.2.trans hu_Icc.2⟩
          have hm_s : collarLogWeight4 B (τ_cl (v * u_cut r)) ≤ collarLogWeight4 B (τ_cl s) :=
            collarLogWeight4_antitone B (hτ_cl_Ioo s).1
              (hτ_strict.antitoneOn hvu_mem hs_Icc hs.1)
          have hsum_eq : ∑ i : Fin 3, e i * dX_i i s = vec3InnerCLM e (spatialProj4 (w_β s)) := by
            rw [vec3InnerCLM_apply]
            refine Finset.sum_congr rfl fun i _ => by rw [hdXi_eq i s hs_Icc]
          have hsp_le : ∑ i : Fin 3, e i * dX_i i s ≤
              B.C_speed * Real.rpow (τ_cl s) (B.δ₀ - 1) * (-(w_β s) 0) := by
            rw [hsum_eq]
            calc vec3InnerCLM e (spatialProj4 (w_β s))
                ≤ |vec3InnerCLM e (spatialProj4 (w_β s))| := le_abs_self _
              _ ≤ ‖e‖ * ‖spatialProj4 (w_β s)‖ := abs_vec3InnerCLM_le _ _
              _ ≤ 1 * ‖spatialProj4 (w_β s)‖ :=
                  mul_le_mul_of_nonneg_right he_norm (norm_nonneg _)
              _ = ‖spatialProj4 (w_β s)‖ := one_mul _
              _ ≤ B.C_speed * Real.rpow (τ_cl s) (B.δ₀ - 1) * (-(w_β s) 0) :=
                  (hw_β_bds s hs_Icc).2.2
          have hexp_pos : 0 < exp2Φ s := Real.exp_pos _
          have hrhs_nn : 0 ≤ B.C_speed * Real.rpow (τ_cl s) (B.δ₀ - 1) * (-(w_β s) 0) := by
            have hw0 := (hw_β_bds s hs_Icc).1
            exact mul_nonneg (mul_nonneg (collarBox_C_speed_pos B).le
              (Real.rpow_pos_of_pos (hτ_cl_Ioo s).1 _).le) (by linarith)
          calc collarLogWeight4 B (τ_cl (v * u_cut r)) *
                (exp2Φ s * (∑ i : Fin 3, e i * dX_i i s))
              = exp2Φ s * (collarLogWeight4 B (τ_cl (v * u_cut r)) *
                  (∑ i : Fin 3, e i * dX_i i s)) := by ring
            _ ≤ exp2Φ s * (collarLogWeight4 B (τ_cl (v * u_cut r)) *
                  (B.C_speed * Real.rpow (τ_cl s) (B.δ₀ - 1) * (-(w_β s) 0))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hsp_le hm_pos_vu.le) hexp_pos.le
            _ ≤ exp2Φ s * (collarLogWeight4 B (τ_cl s) *
                  (B.C_speed * Real.rpow (τ_cl s) (B.δ₀ - 1) * (-(w_β s) 0))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hm_s hrhs_nn) hexp_pos.le
            _ = _ := by ring
      have hexp_end_ge1 : 1 ≤ exp2Φ (u_cut r) := by
        dsimp [exp2Φ, Φ_u]
        have hΦ_pos := (collarGronwallPhi4_bounds B
          ⟨(hτ_cl_Ioo (u_cut r)).1, (hτ_cl_Ioo (u_cut r)).2.le⟩).1
        exact Real.one_le_exp (by linarith)
      rw [dinner, mul_add]
      have hterm2 : collarLogWeight4 B (τ_cl (v * u_cut r)) *
          (2 * η₀_fn r * (∫ s in (v * u_cut r)..(u_cut r),
            exp2Φ s * (∑ i : Fin 3, e i * dX_i i s))) ≤
          η₀_fn r * (exp2Φ (v * u_cut r) - exp2Φ (u_cut r)) := by
        have hrew : collarLogWeight4 B (τ_cl (v * u_cut r)) *
            (2 * η₀_fn r * (∫ s in (v * u_cut r)..(u_cut r),
              exp2Φ s * (∑ i : Fin 3, e i * dX_i i s))) =
            2 * η₀_fn r * (collarLogWeight4 B (τ_cl (v * u_cut r)) *
              (∫ s in (v * u_cut r)..(u_cut r),
                exp2Φ s * (∑ i : Fin 3, e i * dX_i i s))) := by ring
        rw [hrew]
        have hm := mul_le_mul_of_nonneg_left hint_bound (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hη_nn)
        linarith
      nlinarith [hterm1, hterm2, hexp_end_ge1, hη_nn]
    have hgron_norm : collarLogWeight4 B (τ_cl (v * u_cut r)) *
        ‖X_tilde r v - X_cl (v * u_cut r)‖ ≤
          η₀_fn r * exp2Φ (v * u_cut r) := by
      let d_vec := X_tilde r v - X_cl (v * u_cut r)
      by_cases hd0 : ‖d_vec‖ = 0
      · rw [hd0, mul_zero]
        exact mul_nonneg hη_nn (Real.exp_pos _).le
      · have hd_pos : 0 < ‖d_vec‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
        let e : Vec3 := (1 / ‖d_vec‖) • d_vec
        have he_norm : ‖e‖ ≤ 1 := by
          dsimp [e]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd_pos)]
          rw [one_div_mul_cancel hd0]
        have he_in : vec3InnerCLM e d_vec = ‖d_vec‖ := by
          dsimp [e]
          have hlin : vec3InnerCLM ((1 / ‖d_vec‖) • d_vec) d_vec =
              (1 / ‖d_vec‖) * vec3InnerCLM d_vec d_vec := by
            simp [vec3InnerCLM_apply, Finset.mul_sum, mul_assoc]
          rw [hlin, vec3InnerCLM_self, sq, ← mul_assoc, one_div_mul_cancel hd0, one_mul]
        have hp := hproj_gron e he_norm
        rwa [he_in] at hp
    have hexp_le_E : exp2Φ (v * u_cut r) ≤ E_max := by
      dsimp [exp2Φ, E_max, Φ_u]
      exact Real.exp_le_exp.mpr (by linarith [(collarGronwallPhi4_bounds B
        ⟨(hτ_cl_Ioo (v * u_cut r)).1, (hτ_cl_Ioo (v * u_cut r)).2.le⟩).2])
    have hm_ge_CM : B.C_M ≤ collarLogWeight4 B (τ_cl (v * u_cut r)) :=
      collarLogWeight4_pos B (hτ_cl_Ioo (v * u_cut r)).1
        ((hτ_cl_Ioo (v * u_cut r)).2.le.trans (B.hT₁_le_quarter.trans (by norm_num)))
    have hnorm_le : ‖X_tilde r v - X_cl (v * u_cut r)‖ ≤ (η₀_fn r * E_max) / B.C_M := by
      rw [le_div_iff₀ B.hC_M_pos, mul_comm]
      calc B.C_M * ‖X_tilde r v - X_cl (v * u_cut r)‖
          ≤ collarLogWeight4 B (τ_cl (v * u_cut r)) * ‖X_tilde r v - X_cl (v * u_cut r)‖ :=
            mul_le_mul_of_nonneg_right hm_ge_CM (norm_nonneg _)
        _ ≤ η₀_fn r * exp2Φ (v * u_cut r) := hgron_norm
        _ ≤ η₀_fn r * E_max := mul_le_mul_of_nonneg_left hexp_le_E hη_nn
    have hη_r_le : η₀_fn r ≤ η_allow := by
      have h1 := hη_small r hr
      obtain ⟨_, _, hτ_eq, hX_eq⟩ := hβ_eq_on (u_cut r) hu_Icc
      dsimp [η₀_fn]; rw [hτ_eq, hX_eq]
      exact h1.trans (min_le_left _ _)
    have hη_margin : η_allow ≤ B.C_M * (B.R_star / 16) / E_max :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hshift_margin : ‖X_tilde r v - X_cl (v * u_cut r)‖ ≤ B.R_star / 16 := by
      have h1 : (η₀_fn r * E_max) / B.C_M ≤ (η_allow * E_max) / B.C_M :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hη_r_le hE_max_pos.le) B.hC_M_pos.le
      have h2 : (η_allow * E_max) / B.C_M ≤ B.R_star / 16 := by
        rw [div_le_iff₀ B.hC_M_pos]
        have h3 := (le_div_iff₀ hE_max_pos).mp hη_margin
        linarith
      exact hnorm_le.trans (h1.trans h2)
    have hX_ball : X_tilde r v ∈ Metric.ball x_star (3 * B.R_star / 4) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hbase_cb := hβ_rad (v * u_cut r) hvu_mem
      rw [← (hβ_eq_on (v * u_cut r) hvu_mem).2.2.2, Metric.mem_closedBall, dist_eq_norm] at hbase_cb
      have htri : ‖X_tilde r v - x_star‖ ≤
          ‖X_tilde r v - X_cl (v * u_cut r)‖ + ‖X_cl (v * u_cut r) - x_star‖ := by
        have heq : X_tilde r v - x_star =
            (X_tilde r v - X_cl (v * u_cut r)) + (X_cl (v * u_cut r) - x_star) := by abel
        rw [heq]; exact norm_add_le _ _
      linarith [B.hR_pos]
    have hY_tgt : Y_tilde r v ∈ C.chart.target :=
      B.mem_target ⟨(hτ_cl_Ioo (v * u_cut r)).1, (hτ_cl_Ioo (v * u_cut r)).2.le⟩
        (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by linarith [B.hR_pos]) hX_ball))
    exact ⟨hgron_norm, hnorm_le, hX_ball, hY_tgt⟩
  let U_tbox : Set Vec4 :=
    {y : Vec4 | y 0 ∈ Set.Ioo 0 B.T₁ ∧ spatialProj4 y ∈ Metric.ball x_star (3 * B.R_star / 4)}
  have hUtbox_open : IsOpen U_tbox :=
    (isOpen_Ioo.preimage contDiff_coord0_vec4.continuous).inter
      (Metric.isOpen_ball.preimage continuous_spatialProj4)
  have hY_r_smooth : ∀ r : ℝ, ContDiff ℝ (⊤ : ℕ∞) (Y_tilde r) := by
    intro r
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => τ_cl (v * u_cut r)) :=
      hτ_cl_smooth.comp (contDiff_id.mul contDiff_const)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (X_tilde r) := by
      have heq_sum : X_tilde r = fun v => ∑ i : Fin 3, ((X_tilde r v) i) • basisVec3 i :=
        funext fun v => vec3_eq_sum_basisVec3 (X_tilde r v)
      rw [heq_sum]
      refine ContDiff.sum fun i _ => ?_
      have hX_comp : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (X_cl (v * u_cut r)) i) :=
        ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).contDiff.comp hX_cl_smooth).comp
          (contDiff_id.mul contDiff_const)
      have hB_comp : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => B_int i (v * u_cut r)) :=
        (hB_int_smooth i).comp (contDiff_id.mul contDiff_const)
      have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ => (X_tilde r v) i) :=
        (contDiff_const.sub (contDiff_const.sub hX_comp)).add
          (contDiff_const.mul (contDiff_const.sub hB_comp))
      exact hcoord.smul contDiff_const
    have hfn : Y_tilde r = fun v => joinTimeSpatialCLE4 (τ_cl (v * u_cut r), X_tilde r v) := rfl
    rw [hfn]
    exact joinTimeSpatialCLE4.contDiff.comp (h1.prodMk h2)
  have hex_δr : ∀ r ∈ Set.Icc r_a r_b,
      ∃ δ_r : ℝ, 0 < δ_r ∧ ∀ v : ℝ,
        Y_tilde r (smoothClampInterval4 δ_r v) ∈ U_tbox := by
    intro r hr
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ (Y_tilde r) ⁻¹' U_tbox := by
      intro v hv
      obtain ⟨_, _, hXb, _⟩ := hX_tilde_bound r hr v hv
      refine ⟨?_, ?_⟩
      · exact hτ_cl_Ioo (v * u_cut r)
      · dsimp [Y_tilde]; rw [spatialProj4_joinTimeSpatial4]; exact hXb
    obtain ⟨δ_th_r, hδ_pos_r, hδ_sub_r⟩ :=
      isCompact_Icc.exists_thickening_subset_open
        (hUtbox_open.preimage (hY_r_smooth r).continuous) hsub
    refine ⟨δ_th_r / 2, half_pos hδ_pos_r, fun v => ?_⟩
    apply hδ_sub_r
    have hm := smoothClampInterval4_mem_Icc (half_pos hδ_pos_r) v
    rw [Metric.mem_thickening_iff]
    by_cases hv0 : smoothClampInterval4 (δ_th_r / 2) v < 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg hv0]; linarith [hm.1]
    · by_cases hv1 : 1 < smoothClampInterval4 (δ_th_r / 2) v
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hv1)]; linarith [hm.2]
      · refine ⟨smoothClampInterval4 (δ_th_r / 2) v, ⟨not_lt.mp hv0, not_lt.mp hv1⟩, ?_⟩
        rw [dist_self]; exact hδ_pos_r
  let δ_fn : ℝ → ℝ := fun r =>
    if hr : r ∈ Set.Icc r_a r_b then Classical.choose (hex_δr r hr) else 1
  let Γ : ℝ → ℝ → M := fun r v =>
    if r ∈ Set.Icc r_a r_b then
      C.chart.symm (Y_tilde r (smoothClampInterval4 (δ_fn r) v))
    else β 0
  have hΓ_on_Icc : ∀ r ∈ Set.Icc r_a r_b, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      Γ r v = C.chart.symm (Y_tilde r v) := by
    intro r hr v hv
    have hspec := Classical.choose_spec (hex_δr r hr)
    have hδ_eq : δ_fn r = Classical.choose (hex_δr r hr) := by
      simp only [δ_fn, hr, ↓reduceDIte]
    dsimp [Γ]
    simp only [hr, ↓reduceIte]
    rw [hδ_eq, smoothClampInterval4_eq_self hspec.1
      ⟨by linarith [hv.1, hspec.1], by linarith [hv.2, hspec.1]⟩]
  refine ⟨Γ, fun r hr v hv => hΓ_on_Icc r hr v hv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hY_joint : ContinuousOn (fun p : ℝ × ℝ => Y_tilde p.1 p.2)
        (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) := by
      have hu1 : ContinuousOn (fun p : ℝ × ℝ => u_cut p.1)
          (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) :=
        hu_cont.comp continuous_fst.continuousOn fun p hp => hp.1
      have hvu : ContinuousOn (fun p : ℝ × ℝ => p.2 * u_cut p.1)
          (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) :=
        continuous_snd.continuousOn.mul hu1
      have hτ_vu : ContinuousOn (fun p : ℝ × ℝ => τ_cl (p.2 * u_cut p.1))
          (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) :=
        hτ_cl_smooth.continuous.comp_continuousOn hvu
      have hη_cont : ContinuousOn (fun p : ℝ × ℝ => η₀_fn p.1)
          (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) := by
        have hτ_u : ContinuousOn (fun p : ℝ × ℝ => τ_cl (u_cut p.1))
            (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) :=
          hτ_cl_smooth.continuous.comp_continuousOn hu1
        have hlog_u : ContinuousOn (fun p : ℝ × ℝ => collarLogWeight4 B (τ_cl (u_cut p.1)))
            (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) := by
          unfold collarLogWeight4
          exact continuousOn_const.mul (continuousOn_const.sub
            (Real.continuousOn_log.comp hτ_u fun p _ => (hτ_cl_Ioo _).1.ne'))
        have hnorm_u : ContinuousOn (fun p : ℝ × ℝ => ‖x_tgt p.1 - X_cl (u_cut p.1)‖)
            (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) :=
          continuous_norm.comp_continuousOn
            ((hx_cont.comp continuous_fst.continuousOn fun p hp => hp.1).sub
              (hX_cl_smooth.continuous.comp_continuousOn hu1))
        exact hlog_u.mul hnorm_u
      have hX_joint : ContinuousOn (fun p : ℝ × ℝ => X_tilde p.1 p.2)
          (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) := by
        have heq_sum : (fun p : ℝ × ℝ => X_tilde p.1 p.2) =
            fun p : ℝ × ℝ => ∑ i : Fin 3, ((X_tilde p.1 p.2) i) • basisVec3 i :=
          funext fun p => vec3_eq_sum_basisVec3 (X_tilde p.1 p.2)
        rw [heq_sum]
        refine continuousOn_finsetSum Finset.univ fun i _ => ?_
        have hxt_i : ContinuousOn (fun p : ℝ × ℝ => (x_tgt p.1) i)
            (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) :=
          (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp_continuousOn
            (hx_cont.comp continuous_fst.continuousOn fun p hp => hp.1)
        have hXu_i : ContinuousOn (fun p : ℝ × ℝ => (X_cl (u_cut p.1)) i)
            (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) :=
          ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp
            hX_cl_smooth.continuous).comp_continuousOn hu1
        have hXvu_i : ContinuousOn (fun p : ℝ × ℝ => (X_cl (p.2 * u_cut p.1)) i)
            (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) :=
          ((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).continuous.comp
            hX_cl_smooth.continuous).comp_continuousOn hvu
        have hBu_i : ContinuousOn (fun p : ℝ × ℝ => B_int i (u_cut p.1))
            (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) :=
          (hB_int_smooth i).continuous.comp_continuousOn hu1
        have hBvu_i : ContinuousOn (fun p : ℝ × ℝ => B_int i (p.2 * u_cut p.1))
            (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) :=
          (hB_int_smooth i).continuous.comp_continuousOn hvu
        exact ((hxt_i.sub (hXu_i.sub hXvu_i)).add
          ((continuousOn_const.mul hη_cont).mul (hBu_i.sub hBvu_i))).smul continuousOn_const
      exact continuous_joinTimeSpatial4.comp_continuousOn (hτ_vu.prodMk hX_joint)
    have hcomp : ContinuousOn (fun p : ℝ × ℝ => C.chart.symm (Y_tilde p.1 p.2))
        (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1) :=
      C.chart.continuousOn_symm.comp hY_joint fun p hp => (hX_tilde_bound p.1 hp.1 p.2 hp.2).2.2.2
    refine hcomp.congr fun p hp => ?_
    exact hΓ_on_Icc p.1 hp.1 p.2 hp.2
  · intro r hr
    have hspec := Classical.choose_spec (hex_δr r hr)
    have hδ_eq : δ_fn r = Classical.choose (hex_δr r hr) := by
      simp only [δ_fn, hr, ↓reduceDIte]
    have hfn : Γ r = fun v =>
        C.chart.symm (Y_tilde r (smoothClampInterval4 (Classical.choose (hex_δr r hr)) v)) := by
      ext v; dsimp [Γ]; simp only [hr, ↓reduceIte]; rw [hδ_eq]
    rw [hfn]
    have hα_sm : ContDiff ℝ (⊤ : ℕ∞)
        (fun v => Y_tilde r (smoothClampInterval4 (Classical.choose (hex_δr r hr)) v)) :=
      (hY_r_smooth r).comp (contDiff_smoothClampInterval4 _)
    exact (contMDiff_and_velocity_of_chartCurve4 C.chart C.chart_mem hα_sm fun v => by
      have hm := hspec.2 v
      exact B.mem_target ⟨hm.1.1, hm.1.2.le⟩
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [B.hR_pos]) hm.2))).1
  · intro r hr v hv
    obtain ⟨hgron_v, _, hX_ball, hY_tgt⟩ := hX_tilde_bound r hr v hv
    have hΓ_eq : Γ r v = C.chart.symm (Y_tilde r v) := hΓ_on_Icc r hr v hv
    have hsrc : Γ r v ∈ C.chart.source := by rw [hΓ_eq]; exact C.chart.map_target hY_tgt
    have hchart_Γ : C.chart (Γ r v) = Y_tilde r v := by
      rw [hΓ_eq]; exact C.chart.right_inv hY_tgt
    have hbox_Γ : Γ r v ∈ B.openBox := by
      refine ⟨hsrc, ?_, ?_⟩
      · rw [hchart_Γ]; exact hτ_cl_Ioo (v * u_cut r)
      · rw [hchart_Γ]; dsimp [Y_tilde]; rw [spatialProj4_joinTimeSpatial4]; exact hX_ball
    refine ⟨hbox_Γ, ?_⟩
    have hspec := Classical.choose_spec (hex_δr r hr)
    have hδ_eq : δ_fn r = Classical.choose (hex_δr r hr) := by
      simp only [δ_fn, hr, ↓reduceDIte]
    have hev_chart : (fun s => C.chart (Γ r s)) =ᶠ[𝓝 v] Y_tilde r := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show v ∈ Set.Ioo (-Classical.choose (hex_δr r hr) / 2)
            (1 + Classical.choose (hex_δr r hr) / 2) from
          ⟨by linarith [hv.1, hspec.1], by linarith [hv.2, hspec.1]⟩)] with s hs
      dsimp [Γ]
      simp only [hr, ↓reduceIte]
      rw [hδ_eq, smoothClampInterval4_eq_self hspec.1 ⟨hs.1.le, hs.2.le⟩]
      have hms := hspec.2 s
      rw [smoothClampInterval4_eq_self hspec.1 ⟨hs.1.le, hs.2.le⟩] at hms
      exact C.chart.right_inv (B.mem_target ⟨hms.1.1, hms.1.2.le⟩
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [B.hR_pos]) hms.2)))
    have hΓ_sm_r : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ (Γ r) := by
      have hfn : Γ r = fun s =>
          C.chart.symm (Y_tilde r (smoothClampInterval4 (Classical.choose (hex_δr r hr)) s)) := by
        ext s; dsimp [Γ]; simp only [hr, ↓reduceIte]; rw [hδ_eq]
      rw [hfn]
      exact (contMDiff_and_velocity_of_chartCurve4 C.chart C.chart_mem
        ((hY_r_smooth r).comp (contDiff_smoothClampInterval4 _)) fun s => by
          have hm := hspec.2 s
          exact B.mem_target ⟨hm.1.1, hm.1.2.le⟩
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [B.hR_pos]) hm.2))).1
    have hd_chart_Γ := hasDerivAt_chart_comp_curve4 C.chart C.chart_mem hΓ_sm_r hsrc
    let w_Γ : Vec4 := mvfderiv I₄ C.chart (Γ r v) (curveVelocity (I := I₄) (Γ r) v)
    have hderiv_Ytilde : deriv (Y_tilde r) v = w_Γ := by
      rw [← hev_chart.deriv_eq]
      exact hd_chart_Γ.deriv
    have hu_r := hu_mem r hr
    have hvu_mem : v * u_cut r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hv.1 hu_r.1.le, (mul_le_of_le_one_left hu_r.1.le hv.2).trans hu_r.2⟩
    let ε_vu : ℝ := 2 * η₀_fn r * exp2Φ (v * u_cut r)
    have hw_Γ_0 : w_Γ 0 = u_cut r * (w_β (v * u_cut r)) 0 := by
      have hd0 : HasDerivAt (fun s : ℝ => (Y_tilde r s) 0)
          (u_cut r * (w_β (v * u_cut r)) 0) v := by
        have h1 := (hdτ_on (v * u_cut r) hvu_mem).comp v
          ((hasDerivAt_id v).mul_const (u_cut r))
        have hfn : (fun s : ℝ => (Y_tilde r s) 0) = fun s => τ_cl (id s * u_cut r) := by
          ext s; simp [Y_tilde]
        rw [hfn]
        have hval : (w_β (v * u_cut r)) 0 * (1 * u_cut r) =
            u_cut r * (w_β (v * u_cut r)) 0 := by ring
        rwa [hval] at h1
      have hd0' := (coordCLM4 0).hasFDerivAt.comp_hasDerivAt v
        ((hY_r_smooth r).contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasDerivAt
      rw [← hderiv_Ytilde]
      have h1 : (deriv (Y_tilde r) v) 0 = deriv (fun s => (Y_tilde r s) 0) v :=
        hd0'.deriv.symm
      rw [h1, hd0.deriv]
    have hw_Γ_sp : spatialProj4 w_Γ =
        (u_cut r * (1 - ε_vu)) • spatialProj4 (w_β (v * u_cut r)) := by
      ext i
      have hdi : HasDerivAt (fun s : ℝ => (X_tilde r s) i)
          ((u_cut r * (1 - ε_vu)) * (spatialProj4 (w_β (v * u_cut r))) i) v := by
        have hd_lin : HasDerivAt (fun s : ℝ => s * u_cut r) (u_cut r) v := by
          simpa using (hasDerivAt_id v).mul_const (u_cut r)
        have hd_Xi : HasDerivAt (fun s : ℝ => (X_cl (s * u_cut r)) i)
            ((spatialProj4 (w_β (v * u_cut r))) i * u_cut r) v := by
          change HasDerivAt ((fun u : ℝ => (X_cl u) i) ∘ fun s : ℝ => s * u_cut r) _ v
          exact (((EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt _
            (hdX_on (v * u_cut r) hvu_mem))).comp v hd_lin
        have hd_Bi : HasDerivAt (fun s : ℝ => B_int i (s * u_cut r))
            ((exp2Φ (v * u_cut r) * dX_i i (v * u_cut r)) * u_cut r) v := by
          change HasDerivAt (B_int i ∘ fun s : ℝ => s * u_cut r) _ v
          exact (hB_int_deriv i (v * u_cut r)).comp v hd_lin
        have hd_full := ((hasDerivAt_const v ((x_tgt r) i)).sub
          ((hasDerivAt_const v ((X_cl (u_cut r)) i)).sub hd_Xi)).add
          (((hasDerivAt_const v (B_int i (u_cut r))).sub hd_Bi).const_mul (2 * η₀_fn r))
        have hfn : (fun s : ℝ => (X_tilde r s) i) =
            fun s => (x_tgt r) i - ((X_cl (u_cut r)) i - (X_cl (s * u_cut r)) i) +
              (2 * η₀_fn r) * (B_int i (u_cut r) - B_int i (s * u_cut r)) := rfl
        rw [hfn]
        rw [hdXi_eq i (v * u_cut r) hvu_mem] at hd_full
        have hval : 0 - (0 - (spatialProj4 (w_β (v * u_cut r))) i * u_cut r) +
            2 * η₀_fn r * (0 - exp2Φ (v * u_cut r) *
              (spatialProj4 (w_β (v * u_cut r))) i * u_cut r) =
            (u_cut r * (1 - ε_vu)) * (spatialProj4 (w_β (v * u_cut r))) i := by
          dsimp [ε_vu]; ring
        rwa [hval] at hd_full
      have hproj_d : (spatialProj4 w_Γ) i = deriv (fun s : ℝ => (X_tilde r s) i) v := by
        rw [← hderiv_Ytilde]
        let hclm : Vec4 →L[ℝ] ℝ := coordCLM4 i.succ
        have hd_c := hclm.hasFDerivAt.comp_hasDerivAt v
          ((hY_r_smooth r).contDiffAt.differentiableAt (by simp)).hasDerivAt
        have hfn : (hclm ∘ Y_tilde r) = fun s => (X_tilde r s) i := by
          ext s; dsimp [hclm, coordCLM4, Y_tilde]
        rw [hfn] at hd_c
        exact hd_c.deriv.symm
      rw [hproj_d, hdi.deriv]
      simp
    refine (collar_futureTimelike_iff4 C hsrc (curveVelocity (I := I₄) (Γ r) v)).mpr ?_
    change w_Γ 0 < 0 ∧
      ∑ i : Fin 3, ∑ j : Fin 3,
        Real.rpow ((C.chart (Γ r v)) 0)
          (C.α_exp i (spatialProj4 (C.chart (Γ r v))) +
            C.α_exp j (spatialProj4 (C.chart (Γ r v)))) *
          C.A_sp ((C.chart (Γ r v)) 0) (spatialProj4 (C.chart (Γ r v))) i j *
          w_Γ i.succ * w_Γ j.succ <
        (Real.rpow ((C.chart (Γ r v)) 0) (2 * C.q_exp (spatialProj4 (C.chart (Γ r v)))) *
          (C.N_lapse ((C.chart (Γ r v)) 0) (spatialProj4 (C.chart (Γ r v)))) ^ 2) *
          (w_Γ 0) ^ 2
    have hw0_neg : w_Γ 0 < 0 := by
      rw [hw_Γ_0]; exact mul_neg_of_pos_of_neg hu_r.1 (hw_β_bds _ hvu_mem).1
    refine ⟨hw0_neg, ?_⟩
    have hτ_Γ_eq : (C.chart (Γ r v)) 0 = τ_cl (v * u_cut r) := by
      rw [hchart_Γ]; simp [Y_tilde]
    have hX_Γ_eq : spatialProj4 (C.chart (Γ r v)) = X_tilde r v := by
      rw [hchart_Γ]; simp [Y_tilde]
    rw [hτ_Γ_eq, hX_Γ_eq]
    have hτ_vu_Ioc : τ_cl (v * u_cut r) ∈ Set.Ioc 0 B.T₁ :=
      ⟨(hτ_cl_Ioo _).1, (hτ_cl_Ioo _).2.le⟩
    have hX_tilde_cb : X_tilde r v ∈ Metric.closedBall x_star B.R_star :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [B.hR_pos]) hX_ball)
    have hX_cl_cb : X_cl (v * u_cut r) ∈ Metric.closedBall x_star B.R_star :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [B.hR_pos])
        (hβ_cl_box (v * u_cut r)).2.2)
    have hN_pos : 0 < C.N_lapse (τ_cl (v * u_cut r)) (X_tilde r v) :=
      lt_of_lt_of_le B.hN_min_pos (B.hN_bounds _ hτ_vu_Ioc _ hX_tilde_cb).1
    have hlap_pos : 0 < Real.rpow (τ_cl (v * u_cut r)) (2 * C.q_exp (X_tilde r v)) *
        (C.N_lapse (τ_cl (v * u_cut r)) (X_tilde r v)) ^ 2 :=
      mul_pos (Real.rpow_pos_of_pos hτ_vu_Ioc.1 _) (sq_pos_of_pos hN_pos)
    suffices hquad : collarNormQuad C (τ_cl (v * u_cut r)) (X_tilde r v) (spatialProj4 w_Γ) <
        (w_Γ 0) ^ 2 by
      unfold collarNormQuad at hquad
      have hdiv := (div_lt_iff₀ hlap_pos).mp hquad
      rw [mul_comm _ ((w_Γ 0) ^ 2)]
      exact hdiv
    have hτ_le1 : τ_cl (v * u_cut r) ≤ 1 :=
      hτ_vu_Ioc.2.trans (B.hT₁_le_quarter.trans (by norm_num))
    have hm_abs := collarLogWeight4_eq_abs B hτ_vu_Ioc.1 hτ_le1
    have hη_r_le : η₀_fn r ≤ η_allow := by
      have h1 := hη_small r hr
      obtain ⟨_, _, hτ_eq, hX_eq⟩ := hβ_eq_on (u_cut r) ⟨hu_r.1.le, hu_r.2⟩
      dsimp [η₀_fn]; rw [hτ_eq, hX_eq]
      exact h1.trans (min_le_left _ _)
    have hexp_le_E : exp2Φ (v * u_cut r) ≤ E_max := by
      dsimp [exp2Φ, E_max, Φ_u]
      exact Real.exp_le_exp.mpr (by linarith [(collarGronwallPhi4_bounds B hτ_vu_Ioc).2])
    have hη_nn : 0 ≤ η₀_fn r := by
      have hm_pos := lt_of_lt_of_le B.hC_M_pos
        (collarLogWeight4_pos B (hτ_cl_Ioo (u_cut r)).1
          ((hτ_cl_Ioo (u_cut r)).2.le.trans (B.hT₁_le_quarter.trans (by norm_num))))
      exact mul_nonneg hm_pos.le (norm_nonneg _)
    have hε_nn : 0 ≤ ε_vu := by dsimp [ε_vu]; exact mul_nonneg (mul_nonneg (by norm_num) hη_nn) (Real.exp_pos _).le
    have hε_le_half : ε_vu ≤ 1 / 2 := by
      have h1 : η_allow ≤ 1 / (4 * E_max) := min_le_left _ _
      have h2 : η₀_fn r * exp2Φ (v * u_cut r) ≤ η_allow * E_max :=
        mul_le_mul hη_r_le hexp_le_E (Real.exp_pos _).le (hη_allow_pos.le)
      have h3 : η_allow * E_max ≤ 1 / 4 := by
        have := (le_div_iff₀ (mul_pos (by norm_num) hE_max_pos)).mp h1
        linarith
      dsimp [ε_vu]; linarith
    have hρ_ok : (1 + |Real.log (τ_cl (v * u_cut r))|) *
        ‖X_tilde r v - X_cl (v * u_cut r)‖ ≤ B.ρ_max := by
      have h1 : η_allow ≤ B.C_M * B.ρ_max / E_max := (min_le_right _ _).trans (min_le_left _ _)
      have h2 : B.C_M * ((1 + |Real.log (τ_cl (v * u_cut r))|) *
          ‖X_tilde r v - X_cl (v * u_cut r)‖) ≤ η_allow * E_max := by
        have hrew : B.C_M * ((1 + |Real.log (τ_cl (v * u_cut r))|) *
            ‖X_tilde r v - X_cl (v * u_cut r)‖) =
            collarLogWeight4 B (τ_cl (v * u_cut r)) * ‖X_tilde r v - X_cl (v * u_cut r)‖ := by
          rw [hm_abs]; ring
        rw [hrew]
        exact hgron_v.trans (mul_le_mul hη_r_le hexp_le_E (Real.exp_pos _).le hη_allow_pos.le)
      have h3 : η_allow * E_max ≤ B.C_M * B.ρ_max := (le_div_iff₀ hE_max_pos).mp h1
      exact le_of_mul_le_mul_left (h2.trans h3) B.hC_M_pos
    have hquad_scale : collarNormQuad C (τ_cl (v * u_cut r)) (X_tilde r v) (spatialProj4 w_Γ) =
        (u_cut r * (1 - ε_vu)) ^ 2 *
          collarNormQuad C (τ_cl (v * u_cut r)) (X_tilde r v)
            (spatialProj4 (w_β (v * u_cut r))) := by
      rw [hw_Γ_sp]
      unfold collarNormQuad
      rw [← mul_div_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    have hpert := B.hquad_pert (τ_cl (v * u_cut r)) hτ_vu_Ioc
      (X_cl (v * u_cut r)) hX_cl_cb (X_tilde r v) hX_tilde_cb hρ_ok
      (spatialProj4 (w_β (v * u_cut r)))
    have h1_plus : 1 + B.C_M * (1 + |Real.log (τ_cl (v * u_cut r))|) *
        ‖X_tilde r v - X_cl (v * u_cut r)‖ ≤ 1 + ε_vu / 2 := by
      have hrew : B.C_M * (1 + |Real.log (τ_cl (v * u_cut r))|) *
          ‖X_tilde r v - X_cl (v * u_cut r)‖ =
          collarLogWeight4 B (τ_cl (v * u_cut r)) * ‖X_tilde r v - X_cl (v * u_cut r)‖ := by
        rw [hm_abs]
      rw [hrew]; dsimp [ε_vu]; linarith [hgron_v]
    have hquad_nn : 0 ≤ collarNormQuad C (τ_cl (v * u_cut r)) (X_cl (v * u_cut r))
        (spatialProj4 (w_β (v * u_cut r))) := by
      unfold collarNormQuad
      have hN_cl_pos : 0 < C.N_lapse (τ_cl (v * u_cut r)) (X_cl (v * u_cut r)) :=
        lt_of_lt_of_le B.hN_min_pos (B.hN_bounds _ hτ_vu_Ioc _ hX_cl_cb).1
      refine div_nonneg ?_ (mul_pos (Real.rpow_pos_of_pos hτ_vu_Ioc.1 _) (sq_pos_of_pos hN_cl_pos)).le
      let u_sp : Vec3 := WithLp.toLp 2 (fun i : Fin 3 =>
        Real.rpow (τ_cl (v * u_cut r)) (C.α_exp i (X_cl (v * u_cut r))) *
          (spatialProj4 (w_β (v * u_cut r))) i)
      have hsum_eq : ∑ i : Fin 3, ∑ j : Fin 3,
          Real.rpow (τ_cl (v * u_cut r))
            (C.α_exp i (X_cl (v * u_cut r)) + C.α_exp j (X_cl (v * u_cut r))) *
            C.A_sp (τ_cl (v * u_cut r)) (X_cl (v * u_cut r)) i j *
            (spatialProj4 (w_β (v * u_cut r))) i *
            (spatialProj4 (w_β (v * u_cut r))) j =
          ∑ i : Fin 3, ∑ j : Fin 3,
            C.A_sp (τ_cl (v * u_cut r)) (X_cl (v * u_cut r)) i j * u_sp i * u_sp j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp [u_sp]
        rw [Real.rpow_add hτ_vu_Ioc.1]; ring
      rw [hsum_eq]
      exact (mul_nonneg B.hlam_min_pos.le (sq_nonneg ‖u_sp‖)).trans
        (B.hA_bounds _ hτ_vu_Ioc _ hX_cl_cb u_sp).1
    have hfactor_le1 : (1 - ε_vu) ^ 2 * (1 + ε_vu / 2) ≤ 1 := by
      have hid : 1 - (1 - ε_vu) ^ 2 * (1 + ε_vu / 2) = (ε_vu / 2) * (3 - ε_vu ^ 2) := by
        ring
      have hquad_pos : 0 ≤ 3 - ε_vu ^ 2 := by nlinarith [hε_nn, hε_le_half]
      nlinarith [hε_nn, hquad_pos]
    have hbase_strict := (hw_β_bds (v * u_cut r) hvu_mem).2.1
    rw [hquad_scale, hw_Γ_0]
    calc (u_cut r * (1 - ε_vu)) ^ 2 *
          collarNormQuad C (τ_cl (v * u_cut r)) (X_tilde r v) (spatialProj4 (w_β (v * u_cut r)))
        ≤ (u_cut r * (1 - ε_vu)) ^ 2 *
            ((1 + ε_vu / 2) * collarNormQuad C (τ_cl (v * u_cut r)) (X_cl (v * u_cut r))
              (spatialProj4 (w_β (v * u_cut r)))) :=
          mul_le_mul_of_nonneg_left
            (hpert.trans (mul_le_mul_of_nonneg_right h1_plus hquad_nn)) (sq_nonneg _)
      _ = (u_cut r) ^ 2 * ((1 - ε_vu) ^ 2 * (1 + ε_vu / 2)) *
            collarNormQuad C (τ_cl (v * u_cut r)) (X_cl (v * u_cut r))
              (spatialProj4 (w_β (v * u_cut r))) := by ring
      _ ≤ (u_cut r) ^ 2 * 1 *
            collarNormQuad C (τ_cl (v * u_cut r)) (X_cl (v * u_cut r))
              (spatialProj4 (w_β (v * u_cut r))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfactor_le1 (sq_nonneg _)) hquad_nn
      _ < (u_cut r) ^ 2 * 1 * ((w_β (v * u_cut r)) 0) ^ 2 := by
          rw [mul_one]
          exact mul_lt_mul_of_pos_left hbase_strict (sq_pos_of_pos hu_r.1)
      _ = (u_cut r * (w_β (v * u_cut r)) 0) ^ 2 := by ring
  · intro r hr
    have hu_Icc : u_cut r ∈ Set.Icc (0 : ℝ) 1 := ⟨(hu_mem r hr).1.le, (hu_mem r hr).2⟩
    obtain ⟨_, _, _, hY_tgt1⟩ := hX_tilde_bound r hr 1 ⟨zero_le_one, le_rfl⟩
    rw [hΓ_on_Icc r hr 1 ⟨zero_le_one, le_rfl⟩, C.chart.right_inv hY_tgt1]
    dsimp [Y_tilde, X_tilde]
    rw [one_mul]
    have hX1 : (WithLp.toLp 2 fun i : Fin 3 =>
        (x_tgt r) i - ((X_cl (u_cut r)) i - (X_cl (u_cut r)) i) +
          2 * η₀_fn r * (B_int i (u_cut r) - B_int i (u_cut r))) = x_tgt r := by
      ext i; simp
    rw [hX1, (hβ_eq_on (u_cut r) hu_Icc).2.2.1]
  · intro r hr hx_eq v hv
    have hu_r := hu_mem r hr
    have hu_Icc : u_cut r ∈ Set.Icc (0 : ℝ) 1 := ⟨hu_r.1.le, hu_r.2⟩
    have hvu_mem : v * u_cut r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hv.1 hu_r.1.le, (mul_le_of_le_one_left hu_r.1.le hv.2).trans hu_r.2⟩
    rw [hΓ_on_Icc r hr v hv]
    have hη_zero : η₀_fn r = 0 := by
      dsimp [η₀_fn]
      rw [(hβ_eq_on (u_cut r) hu_Icc).2.2.2, hx_eq, sub_self, norm_zero, mul_zero]
    have hX_eq_v : X_tilde r v = X_cl (v * u_cut r) := by
      dsimp [X_tilde]
      rw [hη_zero, (hβ_eq_on (u_cut r) hu_Icc).2.2.2, hx_eq]
      ext i; simp
    have hY_eq_v : Y_tilde r v = C.chart (β (v * u_cut r)) := by
      dsimp [Y_tilde]
      rw [hX_eq_v, (hβ_eq_on (v * u_cut r) hvu_mem).2.2.1,
        (hβ_eq_on (v * u_cut r) hvu_mem).2.2.2, joinTimeSpatial4_spatialProj4]
    rw [hY_eq_v, C.chart.left_inv (hβ_box (v * u_cut r) hvu_mem).1]
  · intro r hr v hv
    have hu_r := hu_mem r hr
    have hu_Icc : u_cut r ∈ Set.Icc (0 : ℝ) 1 := ⟨hu_r.1.le, hu_r.2⟩
    have hvu_mem : v * u_cut r ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hv.1 hu_r.1.le, (mul_le_of_le_one_left hu_r.1.le hv.2).trans hu_r.2⟩
    obtain ⟨_, hnorm_le, _, hY_tgt⟩ := hX_tilde_bound r hr v hv
    rw [hΓ_on_Icc r hr v hv, C.chart.right_inv hY_tgt]
    have hτ_eq_vu := (hβ_eq_on (v * u_cut r) hvu_mem).2.2.1
    have hX_eq_vu := (hβ_eq_on (v * u_cut r) hvu_mem).2.2.2
    refine ⟨hτ_eq_vu, ?_⟩
    have hdiff_vec4 : ‖Y_tilde r v - C.chart (β (v * u_cut r))‖ =
        ‖X_tilde r v - X_cl (v * u_cut r)‖ := by
      have hsq := norm_sq_vec4_split (Y_tilde r v - C.chart (β (v * u_cut r)))
      have h0 : (Y_tilde r v - C.chart (β (v * u_cut r))) 0 = 0 := by
        simp [Y_tilde, hτ_eq_vu]
      have hsp : spatialProj4 (Y_tilde r v - C.chart (β (v * u_cut r))) =
          X_tilde r v - X_cl (v * u_cut r) := by
        ext i; simp [spatialProj4, Y_tilde, hX_eq_vu]
      rw [h0, hsp] at hsq
      nlinarith [norm_nonneg (Y_tilde r v - C.chart (β (v * u_cut r))),
        norm_nonneg (X_tilde r v - X_cl (v * u_cut r)), hsq]
    rw [hdiff_vec4]
    have hη_tol : η₀_fn r ≤ B.C_M * Real.exp (-2 * collarGronwallPhi4 B B.T₁) * (δ_tol / 2) := by
      have h1 := hη_small r hr
      obtain ⟨_, _, hτ_eq_u, hX_eq_u⟩ := hβ_eq_on (u_cut r) hu_Icc
      dsimp [η₀_fn]; rw [hτ_eq_u, hX_eq_u]
      exact h1.trans (min_le_right _ _)
    have hprod_le : (η₀_fn r * E_max) / B.C_M ≤ δ_tol / 2 := by
      rw [div_le_iff₀ B.hC_M_pos]
      have hexp_cancel : Real.exp (-2 * collarGronwallPhi4 B B.T₁) * E_max = 1 := by
        dsimp [E_max]; rw [← Real.exp_add]; simp
      calc η₀_fn r * E_max
          ≤ (B.C_M * Real.exp (-2 * collarGronwallPhi4 B B.T₁) * (δ_tol / 2)) * E_max :=
            mul_le_mul_of_nonneg_right hη_tol hE_max_pos.le
        _ = (δ_tol / 2) * B.C_M * (Real.exp (-2 * collarGronwallPhi4 B B.T₁) * E_max) := by ring
        _ = (δ_tol / 2) * B.C_M := by rw [hexp_cancel, mul_one]
    linarith [hnorm_le, hprod_le, hδ_tol]


/-! ### 2. Local Chronological Relation, Cone Bounds, Stem Inversion, and Openness of `I⁺` -/

/-- Continuity of `q ↦ g_ext(ι_* T(q), ∂_{y₀}(ι q))` on `ι ⁻¹' c_al.source`. -/
lemma continuousOn_timeOrientation_chartPairing4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    (c : OpenPartialHomeomorph M_ext Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ M_ext)
    (x_def : M) :
    ContinuousOn
      (fun q : M =>
        g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
          (AtlasChart.field c (basisVec4 0) (ι q)))
      {q : M | ι q ∈ c.source} := by
  let cp := pullbackChart4 h_ext c hc x_def
  have hcp : cp ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas h_ext c hc x_def
  intro q hq
  have hq_cp : q ∈ cp.source := hq
  have hsrc_open : IsOpen {q' : M | ι q' ∈ c.source} :=
    c.open_source.preimage h_ext.smooth_emb.continuous
  let secT : M → TangentBundle I₄ M := fun q' => TotalSpace.mk' Vec4 q' (T.field q')
  let v_T : M → Vec4 := fun q' => (tangentMap I₄ I₄ cp (secT q')).2
  have hvT_ca : ContinuousAt v_T q := by
    have htm_ca : ContinuousAt (tangentMap I₄ I₄ cp) (secT q) :=
      ((contMDiffAt_of_mem_maximalAtlas hcp hq_cp).contMDiffAt_tangentMap
        (m := 0) (by simp)).continuousAt
    have hsnd_c : Continuous (fun z : TangentBundle I₄ Vec4 => z.2) :=
      (contMDiff_snd_tangentBundle_modelSpace (n := 1) Vec4 I₄).continuous
    exact hsnd_c.continuousAt.comp (htm_ca.comp T.continuous.continuousAt)
  have hsum_ca : ContinuousAt
      (fun q' : M => ∑ a : Fin 4, cMetricInChart4 g_ext c (c (ι q')) a 0 * v_T q' a) q := by
    refine continuousAt_finset_sum4 Finset.univ fun a _ => ?_
    have hc_ca : ContinuousAt (fun q' : M => c (ι q')) q :=
      (c.continuousOn.continuousAt (c.open_source.mem_nhds hq)).comp
        h_ext.smooth_emb.continuous.continuousAt
    have hM_ca : ContinuousAt (fun q' : M => cMetricInChart4 g_ext c (c (ι q')) a 0) q :=
      ContinuousAt.comp (f := fun q' : M => c (ι q'))
        ((cMetricInChart4_continuousOn g_ext c hc a 0).continuousAt
          (c.open_target.mem_nhds (c.map_source hq))) hc_ca
    exact hM_ca.mul (((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) a).continuousAt).comp hvT_ca)
  have hev_eq :
      (fun q' : M => ∑ a : Fin 4, cMetricInChart4 g_ext c (c (ι q')) a 0 * v_T q' a) =ᶠ[𝓝 q]
      (fun q' : M =>
        g_ext.form (ι q') (mfderiv I₄ I₄ ι q' (T.field q'))
          (AtlasChart.field c (basisVec4 0) (ι q'))) := by
    filter_upwards [hsrc_open.mem_nhds hq] with q' hq'
    have hq'_cp : q' ∈ cp.source := hq'
    have hT_fr : T.field q' = AtlasChart.field cp (v_T q') q' :=
      (AtlasConnection.frame_velocity cp hcp q' hq'_cp (T.field q')).symm
    have hpush_T : mfderiv I₄ I₄ ι q' (T.field q') =
        AtlasChart.field c (v_T q') (ι q') := by
      rw [hT_fr, mfderiv_ι_field_pullbackChart4 h_ext c hc x_def hq'_cp (v_T q')]
    rw [hpush_T]
    have hsymm : c.symm (c (ι q')) = ι q' := c.left_inv hq'
    conv_rhs => rw [← hsymm]
    rw [cMetricInChart4_form_field4 g_ext c (c.map_source hq') (v_T q') (basisVec4 0)]
    refine Finset.sum_congr rfl fun a _ => by simp [basisVec4_apply]
  exact (hsum_ca.congr hev_eq).continuousWithinAt

lemma timeOrientation_chartPairing_ne_zero4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} (T : TimeOrientation g)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {C : AsymptoticallyKasnerCollar4 g T} {p_ext : M_ext}
    (G : FirstExitBoxGraph4 C g_ext ι p_ext)
    {q : M} (hq_src : ι q ∈ G.c_al.source)
    (hq_cyl : G.c_al (ι q) ∈ cylSet4 G.ε₀ G.R₁) :
    g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
      (AtlasChart.field G.c_al (basisVec4 0) (ι q)) ≠ 0 := by
  intro hzero
  have hT_time : g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
      (mfderiv I₄ I₄ ι q (T.field q)) < 0 := by
    rw [h_ext.isometry]; exact T.timelike q
  have hsymm : G.c_al.symm (G.c_al (ι q)) = ι q := G.c_al.left_inv hq_src
  have he0_time : g_ext.form (ι q) (AtlasChart.field G.c_al (basisVec4 0) (ι q))
      (AtlasChart.field G.c_al (basisVec4 0) (ι q)) < 0 := by
    conv_lhs => rw [← hsymm]
    rw [cMetricInChart4_form_field4 g_ext G.c_al (G.hcyl_target hq_cyl) (basisVec4 0) (basisVec4 0)]
    have h0 := (abs_le.mp (G.hM_near _ hq_cyl 0 0)).2
    have hmink : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
    have hM00 : cMetricInChart4 g_ext G.c_al (G.c_al (ι q)) 0 0 < 0 := by linarith
    simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
  have he0_ne : AtlasChart.field G.c_al (basisVec4 0) (ι q) ≠ 0 := fun hz => by
    simp [hz] at he0_time
  linarith [continuousMetric_positive_perpendicular g_ext hT_time he0_ne hzero]

/-- Future-oriented overlap `U_box ⊆ B.openBox` where `ι q ∈ c_al.source`,
`c_al (ι q) ∈ cylSet4 ε₀ R₁`, and `∂_{y₀}` is `T`-future-directed. -/
def boxBoundaryOverlap4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (_h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext) : Set M :=
  {q ∈ G.B.openBox |
    ι q ∈ G.c_al.source ∧
    G.c_al (ι q) ∈ cylSet4 G.ε₀ G.R₁ ∧
    g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
      (AtlasChart.field G.c_al (basisVec4 0) (ι q)) < 0}

lemma isOpen_boxBoundaryOverlap4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext) :
    IsOpen (boxBoundaryOverlap4 C h_ext G) := by
  have h_cyl_open : IsOpen {q : M | ι q ∈ G.c_al.source ∧ G.c_al (ι q) ∈ cylSet4 G.ε₀ G.R₁} :=
    (G.c_al.continuousOn.isOpen_inter_preimage G.c_al.open_source
      (isOpen_cylSet4 G.ε₀ G.R₁)).preimage h_ext.smooth_emb.continuous
  have h_orient_open : IsOpen {q : M | ι q ∈ G.c_al.source ∧
      g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
        (AtlasChart.field G.c_al (basisVec4 0) (ι q)) < 0} :=
    (continuousOn_timeOrientation_chartPairing4 T h_ext G.c_al G.hc_al
      (G.x_stem (-G.h₀))).isOpen_inter_preimage
      (G.c_al.open_source.preimage h_ext.smooth_emb.continuous) isOpen_Iio
  have heq : boxBoundaryOverlap4 C h_ext G =
      G.B.openBox ∩
        ({q : M | ι q ∈ G.c_al.source ∧ G.c_al (ι q) ∈ cylSet4 G.ε₀ G.R₁} ∩
          {q : M | ι q ∈ G.c_al.source ∧
            g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
              (AtlasChart.field G.c_al (basisVec4 0) (ι q)) < 0}) := by
    ext q; simp only [boxBoundaryOverlap4, Set.mem_inter_iff, Set.mem_ofPred]; tauto
  rw [heq]
  exact G.B.isOpen_openBox.inter (h_cyl_open.inter h_orient_open)

/-- Single smooth `g`-future-timelike segment `[0, 1] → U` from `p` to `q`. -/
def SmoothTimelikeSeg4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g) (U : Set M) (p q : M) : Prop :=
  ∃ β : ℝ → M,
    ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β ∧
    β 0 = p ∧
    β 1 = q ∧
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      β s ∈ U ∧
      g.form (β s) (curveVelocity (I := I₄) β s) (curveVelocity (I := I₄) β s) < 0 ∧
      g.form (β s) (T.field (β s)) (curveVelocity (I := I₄) β s) < 0

/-- Piecewise-smooth local chronological relation `p ≪_U q` inside `U ⊆ M`. -/
def localChrono4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g) (U : Set M) (p q : M) : Prop :=
  Relation.TransGen (SmoothTimelikeSeg4 g T U) p q

/-- Local chronological future `I⁺(p, U)`. -/
def localIPlus4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g) (U : Set M) (p : M) : Set M :=
  {q : M | localChrono4 g T U p q}

/-- Local chronological past `I⁻(q, U)`. -/
def localIMinus4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    (g : LorentzianMetric I₄ M) (T : TimeOrientation g) (U : Set M) (q : M) : Set M :=
  {p : M | localChrono4 g T U p q}

lemma localChrono4_mono
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {U₁ U₂ : Set M} (hsub : U₁ ⊆ U₂) {p q : M}
    (h : localChrono4 g T U₁ p q) : localChrono4 g T U₂ p q := by
  induction h with
  | single hseg =>
    rcases hseg with ⟨β, hsm, h0, h1, hprop⟩
    exact Relation.TransGen.single ⟨β, hsm, h0, h1, fun s hs =>
      ⟨hsub (hprop s hs).1, (hprop s hs).2.1, (hprop s hs).2.2⟩⟩
  | tail _ hlast ih =>
    rcases hlast with ⟨β, hsm, h0, h1, hprop⟩
    exact Relation.TransGen.tail ih ⟨β, hsm, h0, h1, fun s hs =>
      ⟨hsub (hprop s hs).1, (hprop s hs).2.1, (hprop s hs).2.2⟩⟩

lemma curveVelocity_affine_reparam4
    {X : Type*} [TopologicalSpace X] [ChartedSpace Vec4 X] [IsManifold I₄ ∞ X]
    {β : ℝ → X} (hβ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β) (a b u : ℝ) :
    curveVelocity (I := I₄) (fun s : ℝ => β (a + s * (b - a))) u =
      (b - a) • curveVelocity (I := I₄) β (a + u * (b - a)) := by
  let φ : ℝ → ℝ := fun s => a + s * (b - a)
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.add (contDiff_id.mul contDiff_const)
  have hφ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ u := hφ_cd.contMDiff.mdifferentiableAt (by simp)
  have hβ_md : MDifferentiableAt 𝓘(ℝ, ℝ) I₄ β (φ u) := hβ.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp u hβ_md hφ_md
  unfold curveVelocity
  let e_u : TangentSpace 𝓘(ℝ, ℝ) u := (1 : ℝ)
  let e_φu : TangentSpace 𝓘(ℝ, ℝ) (φ u) := (1 : ℝ)
  have hcomp_app : mfderiv 𝓘(ℝ, ℝ) I₄ (β ∘ φ) u e_u =
      mfderiv 𝓘(ℝ, ℝ) I₄ β (φ u) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ u e_u) := by
    rw [hcomp]; rfl
  change mfderiv 𝓘(ℝ, ℝ) I₄ (β ∘ φ) u e_u = (b - a) • mfderiv 𝓘(ℝ, ℝ) I₄ β (φ u) e_φu
  rw [hcomp_app]
  have hdφ : HasDerivAt φ (b - a) u := by
    have h1 := ((hasDerivAt_id u).mul_const (b - a)).const_add a
    have hm : (1 : ℝ) * (b - a) = b - a := one_mul _
    rwa [hm] at h1
  have hfφ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ u e_u = (b - a) • e_φu := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ φ u (1 : ℝ) = (b - a) • (1 : ℝ)
    simpa using hdφ.deriv
  rw [hfφ, ContinuousLinearMap.map_smul]

lemma smoothTimelikeSeg4_subsegment
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g} {U : Set M}
    {β : ℝ → M} (hβ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β)
    (hprop : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      β s ∈ U ∧
      g.form (β s) (curveVelocity (I := I₄) β s) (curveVelocity (I := I₄) β s) < 0 ∧
      g.form (β s) (T.field (β s)) (curveVelocity (I := I₄) β s) < 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    SmoothTimelikeSeg4 g T U (β a) (β b) := by
  let γ : ℝ → M := fun u => β (a + u * (b - a))
  have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ :=
    hβ.comp (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff
  refine ⟨γ, hγ_sm, by simp [γ], by dsimp [γ]; ring_nf, fun u hu => ?_⟩
  have hs_mem : a + u * (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hu.1, hab], by nlinarith [hu.2, hab, hb]⟩
  obtain ⟨hU_s, htime_s, hfut_s⟩ := hprop (a + u * (b - a)) hs_mem
  have hvel := curveVelocity_affine_reparam4 hβ a b u
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  refine ⟨hU_s, ?_, ?_⟩
  · dsimp [γ]; rw [hvel, map_smul, g.symmetric, map_smul]
    simp only [smul_eq_mul]
    have hrew : (b - a) * ((b - a) * g.form (β (a + u * (b - a)))
        (curveVelocity (I := I₄) β (a + u * (b - a)))
        (curveVelocity (I := I₄) β (a + u * (b - a)))) =
        (b - a) ^ 2 * g.form (β (a + u * (b - a)))
          (curveVelocity (I := I₄) β (a + u * (b - a)))
          (curveVelocity (I := I₄) β (a + u * (b - a))) := by ring
    rw [hrew]
    exact mul_neg_of_pos_of_neg (sq_pos_of_pos hba_pos) htime_s
  · dsimp [γ]; rw [hvel]
    simp only [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg hba_pos hfut_s

/-- Openness of `localIPlus4 g T U p` for any open `U ⊆ B.openBox`. -/
lemma isOpen_localIPlus4_of_subset_openBox
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star)
    {U : Set M} (hU_open : IsOpen U) (hU_sub : U ⊆ B.openBox) (p : M) :
    IsOpen (localIPlus4 g T U p) := by
  suffices hseg_open : ∀ {r q : M}, SmoothTimelikeSeg4 g T U r q →
      ∃ V : Set M, IsOpen V ∧ q ∈ V ∧ ∀ q' ∈ V, localChrono4 g T U r q' by
    rw [isOpen_iff_forall_mem_open]
    intro q hq
    cases hq with
    | single hs =>
      obtain ⟨V, hVo, hqV, hV_prop⟩ := hseg_open hs
      exact ⟨V, hV_prop, hVo, hqV⟩
    | tail hprev hlast =>
      obtain ⟨V, hVo, hqV, hV_prop⟩ := hseg_open hlast
      exact ⟨V, fun q' hq' => Relation.TransGen.trans hprev (hV_prop q' hq'), hVo, hqV⟩
  intro r q ⟨β, hβ_sm, hβ0, hβ1, hβ_prop⟩
  obtain ⟨δ_th, hδ_th_pos, hδ_th_sub⟩ :=
    isCompact_Icc.exists_thickening_subset_open (hU_open.preimage hβ_sm.continuous)
      (fun s hs => (hβ_prop s hs).1)
  let δ_b : ℝ := min (δ_th / 2) (1 / 4)
  have hδ_b_pos : 0 < δ_b := lt_min (half_pos hδ_th_pos) (by norm_num)
  have hIcc_U : ∀ s ∈ Set.Icc (-δ_b) (1 + δ_b), β s ∈ U := by
    intro s hs
    apply hδ_th_sub
    rw [Metric.mem_thickening_iff]
    by_cases hs0 : s < 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg hs0]
      have : δ_b ≤ δ_th / 2 := min_le_left _ _; linarith [hs.1]
    · by_cases hs1 : 1 < s
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs1)]
        have : δ_b ≤ δ_th / 2 := min_le_left _ _; linarith [hs.2]
      · refine ⟨s, ⟨not_lt.mp hs0, not_lt.mp hs1⟩, ?_⟩
        rw [dist_self]; exact hδ_th_pos
  let β_cl : ℝ → M := fun s => β (smoothClampInterval4 δ_b s)
  have hβ_cl_sm : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β_cl :=
    hβ_sm.comp (contDiff_smoothClampInterval4 δ_b).contMDiff
  have hβ_cl_U : ∀ s : ℝ, β_cl s ∈ U := fun s =>
    hIcc_U _ (smoothClampInterval4_mem_Icc hδ_b_pos s)
  let Y : ℝ → Vec4 := fun s => C.chart (β_cl s)
  have hY_sm : ContDiff ℝ (⊤ : ℕ∞) Y := by
    rw [← contMDiff_iff_contDiff]
    intro s
    exact (contMDiffAt_of_mem_maximalAtlas C.chart_mem (hU_sub (hβ_cl_U s)).1).comp s
      hβ_cl_sm.contMDiffAt
  have hY_eq_on : ∀ s ∈ Set.Icc (0 : ℝ) 1, Y s = C.chart (β s) := by
    intro s hs
    dsimp [Y, β_cl]
    rw [smoothClampInterval4_eq_self hδ_b_pos
      ⟨by linarith [hs.1, hδ_b_pos], by linarith [hs.2, hδ_b_pos]⟩]
  have hdY1 : deriv Y 1 = mvfderiv I₄ C.chart q (curveVelocity (I := I₄) β 1) := by
    have hd := hasDerivAt_chart_comp_curve4 C.chart C.chart_mem hβ_sm
      (hU_sub (hβ_prop 1 ⟨zero_le_one, le_rfl⟩).1).1
    have hev : Y =ᶠ[𝓝 (1 : ℝ)] fun s => C.chart (β s) := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (show (1 : ℝ) ∈ Set.Ioo (-δ_b / 2) (1 + δ_b / 2) from
          ⟨by linarith [hδ_b_pos], by linarith [hδ_b_pos]⟩)] with s hs
      dsimp [Y, β_cl]
      rw [smoothClampInterval4_eq_self hδ_b_pos ⟨hs.1.le, hs.2.le⟩]
    rw [hev.deriv_eq, hd.deriv, hβ1]
  let U_y : Set Vec4 := C.chart.target ∩ (C.chart.symm ⁻¹' U)
  have hUy_open : IsOpen U_y := C.chart.continuousOn_symm.isOpen_inter_preimage C.chart.open_target hU_open
  have hY1_Uy : Y 1 ∈ U_y := by
    rw [hY_eq_on 1 ⟨zero_le_one, le_rfl⟩, hβ1]
    have hqU : q ∈ U := hβ1 ▸ (hβ_prop 1 ⟨zero_le_one, le_rfl⟩).1
    exact ⟨C.chart.map_source (hU_sub hqU).1, by rw [Set.mem_preimage, C.chart.left_inv (hU_sub hqU).1]; exact hqU⟩
  let F_quad : Vec4 × Vec4 → ℝ := fun p =>
    AtlasChart.metricInChart g.toPseudoRiemannianMetric C.chart p.1 p.2 p.2
  have hF_eq : ∀ y ∈ C.chart.target, ∀ w : Vec4,
      F_quad (y, w) =
        (∑ i : Fin 3, ∑ j : Fin 3,
          Real.rpow (y 0) (C.α_exp i (spatialProj4 y) + C.α_exp j (spatialProj4 y)) *
            C.A_sp (y 0) (spatialProj4 y) i j * w i.succ * w j.succ) -
        (Real.rpow (y 0) (2 * C.q_exp (spatialProj4 y)) *
          (C.N_lapse (y 0) (spatialProj4 y)) ^ 2) * (w 0) ^ 2 := by
    intro y hy w
    let p_y := C.chart.symm y
    have hp_src : p_y ∈ C.chart.source := C.chart.map_target hy
    have hch_y : C.chart p_y = y := C.chart.right_inv hy
    obtain ⟨hQ, _⟩ := collar_metric_quad_and_pair4 C hp_src (AtlasChart.field C.chart w p_y)
    have hmv : mvfderiv I₄ C.chart p_y (AtlasChart.field C.chart w p_y) = w :=
      AtlasChart.push_field C.chart C.chart_mem w hp_src
    have hform : F_quad (y, w) =
        g.form p_y (AtlasChart.field C.chart w p_y) (AtlasChart.field C.chart w p_y) := rfl
    rw [hform]
    change g.form p_y (AtlasChart.field C.chart w p_y) (AtlasChart.field C.chart w p_y) = _ at hQ
    rw [hmv, hch_y] at hQ
    linarith [hQ]
  have hF_contAt : ContinuousAt F_quad (Y 1, deriv Y 1) := by
    have hm_ca : ContinuousAt
        (fun p : Vec4 × Vec4 => AtlasChart.metricInChart g.toPseudoRiemannianMetric C.chart p.1)
        (Y 1, deriv Y 1) :=
      ContinuousAt.comp (f := Prod.fst)
        ((AtlasChart.metricInChart_smooth g.toPseudoRiemannianMetric C.chart C.chart_mem).continuousOn.continuousAt
          (C.chart.open_target.mem_nhds hY1_Uy.1)) continuous_fst.continuousAt
    exact (hm_ca.clm_apply continuous_snd.continuousAt).clm_apply continuous_snd.continuousAt
  have hqU : q ∈ U := hβ1 ▸ (hβ_prop 1 ⟨zero_le_one, le_rfl⟩).1
  have h1_iff := (collar_futureTimelike_iff4 C (hU_sub hqU).1
    (curveVelocity (I := I₄) β 1)).mp
    ⟨hβ1 ▸ (hβ_prop 1 ⟨zero_le_one, le_rfl⟩).2.1,
      hβ1 ▸ (hβ_prop 1 ⟨zero_le_one, le_rfl⟩).2.2⟩
  have hw1_neg : (deriv Y 1) 0 < 0 := by rw [hdY1]; exact h1_iff.1
  have hF1_neg : F_quad (Y 1, deriv Y 1) < 0 := by
    rw [hF_eq _ hY1_Uy.1, hY_eq_on 1 ⟨zero_le_one, le_rfl⟩, hβ1, hdY1]
    linarith [h1_iff.2]
  have hopen_good : ∀ᶠ p : Vec4 × Vec4 in 𝓝 (Y 1, deriv Y 1),
      p.1 ∈ U_y ∧ p.2 0 < 0 ∧ F_quad p < 0 := by
    have h1 : ∀ᶠ p : Vec4 × Vec4 in 𝓝 (Y 1, deriv Y 1), p.1 ∈ U_y :=
      continuous_fst.continuousAt.eventually (hUy_open.mem_nhds hY1_Uy)
    have h2 : ∀ᶠ p : Vec4 × Vec4 in 𝓝 (Y 1, deriv Y 1), p.2 0 < 0 :=
      ((coordCLM4 0).continuous.comp continuous_snd).continuousAt.eventually
        (isOpen_Iio.mem_nhds (show (Y 1, deriv Y 1).2 0 < 0 from hw1_neg))
    have h3 : ∀ᶠ p : Vec4 × Vec4 in 𝓝 (Y 1, deriv Y 1), F_quad p < 0 :=
      hF_contAt.eventually (isOpen_Iio.mem_nhds hF1_neg)
    exact h1.and (h2.and h3)
  obtain ⟨r_good, hr_good_pos, hr_good_prop⟩ := Metric.eventually_nhds_iff.mp hopen_good
  have hdY_cont : Continuous (deriv Y) := (contDiff_infty_iff_deriv.mp hY_sm).2.continuous
  have hcurve_ev : ∀ᶠ s : ℝ in 𝓝 (1 : ℝ),
      dist (Y s) (Y 1) < r_good / 2 ∧ dist (deriv Y s) (deriv Y 1) < r_good / 2 :=
    ((hY_sm.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hr_good_pos))).and
      (hdY_cont.continuousAt.eventually (Metric.ball_mem_nhds _ (half_pos hr_good_pos))))
  obtain ⟨δ_s, hδ_s_pos, hδ_s_prop⟩ := Metric.eventually_nhds_iff.mp hcurve_ev
  let δ : ℝ := min (δ_s / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ_s_pos) (by norm_num)
  have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let ρ_y : ℝ := min (r_good / 4) (δ * (r_good / 4))
  have hρ_y_pos : 0 < ρ_y := lt_min (by positivity) (mul_pos hδ_pos (by positivity))
  let V : Set M := {q' ∈ U | ‖C.chart q' - Y 1‖ < ρ_y}
  have hV_open : IsOpen V := by
    have hpre : V = U ∩ C.chart ⁻¹' Metric.ball (Y 1) ρ_y := by
      ext q'; simp [V, Metric.mem_ball, dist_eq_norm]
    rw [hpre]
    exact (C.chart.continuousOn.mono fun x hx => (hU_sub hx).1).isOpen_inter_preimage
      hU_open Metric.isOpen_ball
  have hq_V : q ∈ V := by
    refine ⟨hqU, ?_⟩
    rw [hY_eq_on 1 ⟨zero_le_one, le_rfl⟩, hβ1, sub_self, norm_zero]
    exact hρ_y_pos
  refine ⟨V, hV_open, hq_V, fun q' ⟨hq'U, hq'_dist⟩ => ?_⟩
  have hseg1 : SmoothTimelikeSeg4 g T U r (β (1 - δ)) := by
    rw [← hβ0]
    exact smoothTimelikeSeg4_subsegment hβ_sm hβ_prop le_rfl (by linarith) (by linarith)
  let y' : Vec4 := C.chart q'
  have hqtr_pos : (0 : ℝ) < 1 / 4 := by norm_num
  let cl_u : ℝ → ℝ := smoothClampInterval4 (1 / 4)
  let α_pert : ℝ → Vec4 := fun u =>
    Y ((1 - δ) + δ * cl_u u) + cl_u u • (y' - Y 1)
  have hα_sm : ContDiff ℝ (⊤ : ℕ∞) α_pert :=
    (hY_sm.comp (contDiff_const.add (contDiff_const.mul (contDiff_smoothClampInterval4 _)))).add
      ((contDiff_smoothClampInterval4 _).smul contDiff_const)
  have hα_in_good : ∀ u : ℝ,
      let s_u := (1 - δ) + δ * cl_u u
      dist (α_pert u, deriv Y s_u + (1 / δ) • (y' - Y 1)) (Y 1, deriv Y 1) < r_good := by
    intro u s_u
    have hcl_mem : cl_u u ∈ Set.Icc (-(1 / 4 : ℝ)) (1 + 1 / 4) :=
      smoothClampInterval4_mem_Icc hqtr_pos u
    have hs_dist : dist s_u 1 < δ_s := by
      rw [Real.dist_eq]
      have : s_u - 1 = δ * (cl_u u - 1) := by dsimp [s_u]; ring
      rw [this, abs_mul, abs_of_pos hδ_pos]
      have hcl_abs : |cl_u u - 1| ≤ 5 / 4 := by
        rw [abs_le]; exact ⟨by linarith [hcl_mem.1], by linarith [hcl_mem.2]⟩
      have hδ_le : δ ≤ δ_s / 2 := min_le_left _ _
      nlinarith
    obtain ⟨hd_Y, hd_dY⟩ := hδ_s_prop hs_dist
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_eq_norm] at hd_Y ⊢
      have htri : ‖α_pert u - Y 1‖ ≤ ‖Y s_u - Y 1‖ + |cl_u u| * ‖y' - Y 1‖ := by
        dsimp [α_pert]
        have heq : (Y s_u + cl_u u • (y' - Y 1)) - Y 1 =
            (Y s_u - Y 1) + cl_u u • (y' - Y 1) := by abel
        rw [heq]
        exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
      have hcl_abs : |cl_u u| ≤ 5 / 4 := by
        rw [abs_le]; exact ⟨by linarith [hcl_mem.1], by linarith [hcl_mem.2]⟩
      have hρ1 : ρ_y ≤ r_good / 4 := min_le_left _ _
      have hmul : |cl_u u| * ‖y' - Y 1‖ ≤ (5 / 4) * (r_good / 4) :=
        mul_le_mul hcl_abs (hq'_dist.le.trans hρ1) (norm_nonneg _) (by norm_num)
      linarith
    · rw [dist_eq_norm] at hd_dY ⊢
      have heq : (deriv Y s_u + (1 / δ) • (y' - Y 1)) - deriv Y 1 =
          (deriv Y s_u - deriv Y 1) + (1 / δ) • (y' - Y 1) := by abel
      rw [heq]
      have htri := norm_add_le (deriv Y s_u - deriv Y 1) ((1 / δ) • (y' - Y 1))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hδ_pos)] at htri
      have hρ2 : ρ_y ≤ δ * (r_good / 4) := min_le_right _ _
      have hdiv : (1 / δ) * ‖y' - Y 1‖ ≤ r_good / 4 := by
        rw [one_div, inv_mul_le_iff₀ hδ_pos]
        exact hq'_dist.le.trans hρ2
      linarith
  have hα_Uy : ∀ u : ℝ, α_pert u ∈ U_y := fun u =>
    (hr_good_prop (hα_in_good u)).1
  let γ₂ : ℝ → M := fun u => C.chart.symm (α_pert u)
  obtain ⟨hγ₂_sm, hγ₂_vel⟩ := contMDiff_and_velocity_of_chartCurve4 C.chart C.chart_mem hα_sm
    (fun u => (hα_Uy u).1)
  have hcl0 : cl_u 0 = 0 := by
    dsimp [cl_u]; exact smoothClampInterval4_eq_self hqtr_pos ⟨by norm_num, by norm_num⟩
  have hcl1 : cl_u 1 = 1 := by
    dsimp [cl_u]; exact smoothClampInterval4_eq_self hqtr_pos ⟨by norm_num, by norm_num⟩
  have hγ₂_0 : γ₂ 0 = β (1 - δ) := by
    dsimp [γ₂, α_pert]
    rw [hcl0, mul_zero, add_zero, zero_smul, add_zero,
      hY_eq_on (1 - δ) ⟨by linarith, by linarith⟩]
    exact C.chart.left_inv (hU_sub (hβ_prop (1 - δ) ⟨by linarith, by linarith⟩).1).1
  have hγ₂_1 : γ₂ 1 = q' := by
    dsimp [γ₂, α_pert]
    rw [hcl1, mul_one, one_smul]
    have hsum : Y (1 - δ + δ) + (y' - Y 1) = y' := by
      have : 1 - δ + δ = 1 := by ring
      rw [this]; abel
    rw [hsum]
    exact C.chart.left_inv (hU_sub hq'U).1
  have hseg2 : SmoothTimelikeSeg4 g T U (β (1 - δ)) q' := by
    refine ⟨γ₂, hγ₂_sm, hγ₂_0, hγ₂_1, fun u hu => ?_⟩
    have hUy_u := hα_Uy u
    have hγu_U : γ₂ u ∈ U := hUy_u.2
    refine ⟨hγu_U, ?_⟩
    have hsrc_u : γ₂ u ∈ C.chart.source := (hU_sub hγu_U).1
    refine (collar_futureTimelike_iff4 C hsrc_u (curveVelocity (I := I₄) γ₂ u)).mpr ?_
    have hchart_u : C.chart (γ₂ u) = α_pert u := C.chart.right_inv hUy_u.1
    have hmv_u : mvfderiv I₄ C.chart (γ₂ u) (curveVelocity (I := I₄) γ₂ u) =
        deriv α_pert u := by
      rw [hγ₂_vel u]
      dsimp only [γ₂] at hsrc_u ⊢
      exact AtlasChart.push_field C.chart C.chart_mem _ hsrc_u
    let s_u := (1 - δ) + δ * u
    have hcl_eq_u : cl_u u = u :=
      smoothClampInterval4_eq_self hqtr_pos
        ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hd_α_u : deriv α_pert u = δ • (deriv Y s_u + (1 / δ) • (y' - Y 1)) := by
      have hev : α_pert =ᶠ[𝓝 u] fun s => Y ((1 - δ) + δ * s) + s • (y' - Y 1) := by
        filter_upwards [isOpen_Ioo.mem_nhds
          (show u ∈ Set.Ioo (-1 / 8 : ℝ) (1 + 1 / 8) from
            ⟨by linarith [hu.1], by linarith [hu.2]⟩)] with s hs
        dsimp [α_pert, cl_u]
        rw [smoothClampInterval4_eq_self hqtr_pos ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      rw [hev.deriv_eq]
      have hY_d := (hY_sm.contDiffAt.differentiableAt (by simp)).hasDerivAt (x := s_u)
      have hlin : HasDerivAt (fun s => (1 - δ) + δ * s) δ u := by
        have h := ((hasDerivAt_id u).const_mul δ).const_add (1 - δ)
        rwa [mul_one] at h
      have hd1 := hY_d.scomp u hlin
      have hd2 := (hasDerivAt_id u).smul_const (y' - Y 1)
      rw [one_smul] at hd2
      exact (hd1.add hd2).deriv.trans
        (by rw [smul_add, smul_smul, mul_one_div_cancel hδ_pos.ne', one_smul])
    obtain ⟨_, hw_scaled_neg, hF_scaled_neg⟩ := hr_good_prop (hα_in_good u)
    rw [hcl_eq_u] at hw_scaled_neg hF_scaled_neg
    let w_sc : Vec4 := deriv Y s_u + (1 / δ) • (y' - Y 1)
    change (mvfderiv I₄ C.chart (γ₂ u) (curveVelocity (I := I₄) γ₂ u)) 0 < 0 ∧ _
    rw [hmv_u, hchart_u, hd_α_u]
    refine ⟨by simp only [PiLp.smul_apply, smul_eq_mul]; exact mul_neg_of_pos_of_neg hδ_pos hw_scaled_neg, ?_⟩
    have hF_sc : F_quad (α_pert u, δ • w_sc) = δ ^ 2 * F_quad (α_pert u, w_sc) := by
      dsimp [F_quad]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    have hF_neg_u : F_quad (α_pert u, δ • w_sc) < 0 := by
      rw [hF_sc]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hδ_pos) hF_scaled_neg
    rw [hF_eq _ hUy_u.1] at hF_neg_u
    linarith [hF_neg_u]
  exact Relation.TransGen.tail (Relation.TransGen.single hseg1) hseg2

/-- `(6 / 5)`-cone bound in `G.c_al` along a single smooth `g`-future-timelike segment in `U_box`. -/
lemma seg_cone_bound_in_Ubox4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext)
    {p q : M} (hseg : SmoothTimelikeSeg4 g T (boxBoundaryOverlap4 C h_ext G) p q) :
    (G.c_al (ι p)) 0 < (G.c_al (ι q)) 0 ∧
    ‖spatialProj4 (G.c_al (ι q)) - spatialProj4 (G.c_al (ι p))‖ ≤
      (6 / 5 : ℝ) * ((G.c_al (ι q)) 0 - (G.c_al (ι p)) 0) := by
  rcases hseg with ⟨β, hβ_sm, hβ0, hβ1, hβ_prop⟩
  let γ_ext : ℝ → M_ext := fun s => ι (β s)
  have hγ_ext_sm : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ_ext := h_ext.smooth_emb.comp hβ_sm
  let Y_al : ℝ → Vec4 := fun s => G.c_al (γ_ext s)
  let w_al : ℝ → Vec4 := fun s =>
    mvfderiv I₄ G.c_al (γ_ext s) (curveVelocity (I := I₄) γ_ext s)
  have hdY : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Y_al (w_al s) s := fun s hs =>
    hasDerivAt_chart_comp_curve4 G.c_al G.hc_al hγ_ext_sm (hβ_prop s hs).1.2.1
  have hd0 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun u => (Y_al u) 0) ((w_al s) 0) s :=
    fun s hs => (coordCLM4 0).hasFDerivAt.comp_hasDerivAt s (hdY s hs)
  have hdsp : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun u => spatialProj4 (Y_al u)) (spatialProj4 (w_al s)) s :=
    fun s hs => spatialProjCLM4.hasFDerivAt.comp_hasDerivAt s (hdY s hs)
  have hw_cone : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      0 < (w_al s) 0 ∧ ‖spatialProj4 (w_al s)‖ ≤ (6 / 5 : ℝ) * (w_al s) 0 := by
    intro s hs
    obtain ⟨hU_s, htime_s, hfut_s⟩ := hβ_prop s hs
    obtain ⟨_, hsrc_s, hcyl_s, horient_s⟩ := hU_s
    have hvel_push : curveVelocity (I := I₄) γ_ext s =
        mfderiv I₄ I₄ ι (β s) (curveVelocity (I := I₄) β s) := by
      have hcomp := mfderiv_comp s (h_ext.smooth_emb.contMDiffAt.mdifferentiableAt (by simp))
        (hβ_sm.contMDiffAt.mdifferentiableAt (by simp))
      dsimp [curveVelocity, γ_ext]
      change mfderiv 𝓘(ℝ, ℝ) I₄ (ι ∘ β) s (1 : ℝ) = _
      rw [hcomp]; rfl
    have hvel_fr : curveVelocity (I := I₄) γ_ext s =
        AtlasChart.field G.c_al (w_al s) (γ_ext s) :=
      (AtlasConnection.frame_velocity G.c_al G.hc_al (γ_ext s) hsrc_s
        (curveVelocity (I := I₄) γ_ext s)).symm
    have hsymm : G.c_al.symm (Y_al s) = γ_ext s := G.c_al.left_inv hsrc_s
    have hv_ext_time : g_ext.form (γ_ext s) (curveVelocity (I := I₄) γ_ext s)
        (curveVelocity (I := I₄) γ_ext s) < 0 := by
      dsimp [γ_ext]; rw [hvel_push, h_ext.isometry]; exact htime_s
    have hT_v : g_ext.form (γ_ext s) (mfderiv I₄ I₄ ι (β s) (T.field (β s)))
        (curveVelocity (I := I₄) γ_ext s) < 0 := by
      dsimp [γ_ext]; rw [hvel_push, h_ext.isometry]; exact hfut_s
    have hT_time : g_ext.form (γ_ext s) (mfderiv I₄ I₄ ι (β s) (T.field (β s)))
        (mfderiv I₄ I₄ ι (β s) (T.field (β s))) < 0 := by
      dsimp [γ_ext]; rw [h_ext.isometry]; exact T.timelike (β s)
    have he0_time : g_ext.form (γ_ext s) (AtlasChart.field G.c_al (basisVec4 0) (γ_ext s))
        (AtlasChart.field G.c_al (basisVec4 0) (γ_ext s)) < 0 := by
      conv_lhs => rw [← hsymm]
      rw [cMetricInChart4_form_field4 g_ext G.c_al (G.hcyl_target hcyl_s)]
      have h0 := (abs_le.mp (G.hM_near _ hcyl_s 0 0)).2
      have hmink : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
      have hM00 : cMetricInChart4 g_ext G.c_al (Y_al s) 0 0 < 0 := by linarith
      simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
    have he0_T : g_ext.form (γ_ext s) (AtlasChart.field G.c_al (basisVec4 0) (γ_ext s))
        (mfderiv I₄ I₄ ι (β s) (T.field (β s))) < 0 := by
      rw [g_ext.symmetric]; exact horient_s
    have he0_vel : g_ext.form (γ_ext s) (AtlasChart.field G.c_al (basisVec4 0) (γ_ext s))
        (curveVelocity (I := I₄) γ_ext s) < 0 :=
      continuousMetric_timelike_same_cone g_ext he0_time hT_time hv_ext_time he0_T hT_v
    have hM_quad : ∑ a : Fin 4, ∑ b : Fin 4,
        cMetricInChart4 g_ext G.c_al (Y_al s) a b * (w_al s) a * (w_al s) b < 0 := by
      rw [← cMetricInChart4_form_field4 g_ext G.c_al (G.hcyl_target hcyl_s)]
      rw [hsymm, ← hvel_fr]; exact hv_ext_time
    have hM_pair : ∑ b : Fin 4,
        cMetricInChart4 g_ext G.c_al (Y_al s) 0 b * (w_al s) b < 0 := by
      have h1 : g_ext.form (G.c_al.symm (Y_al s))
          (AtlasChart.field G.c_al (basisVec4 0) (G.c_al.symm (Y_al s)))
          (AtlasChart.field G.c_al (w_al s) (G.c_al.symm (Y_al s))) < 0 := by
        rw [hsymm, ← hvel_fr]; exact he0_vel
      rw [cMetricInChart4_form_field4 g_ext G.c_al (G.hcyl_target hcyl_s)] at h1
      simpa [Fin.sum_univ_four, basisVec4_apply] using h1
    obtain ⟨hsl, hpos_fn⟩ := nearlyMinkowski_causal_slope_le_six_fifths
      (cMetricInChart4 g_ext G.c_al (Y_al s)) (G.hM_near _ hcyl_s) hM_quad.le
    have hw0_pos : 0 < (w_al s) 0 := hpos_fn hM_pair
    rw [abs_of_pos hw0_pos] at hsl
    exact ⟨hw0_pos, hsl⟩
  have h0_strict : StrictMonoOn (fun u => (Y_al u) 0) (Set.Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun s hs => (hd0 s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [(hd0 s (interior_subset hs)).deriv]
    exact (hw_cone s (interior_subset hs)).1
  have hy0_lt : (G.c_al (ι p)) 0 < (G.c_al (ι q)) 0 := by
    have h := h0_strict ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
    simpa [Y_al, γ_ext, hβ0, hβ1] using h
  have hproj : ∀ e : Vec3, ‖e‖ ≤ 1 →
      vec3InnerCLM e (spatialProj4 (Y_al 1) - spatialProj4 (Y_al 0)) ≤
        (6 / 5 : ℝ) * ((Y_al 1) 0 - (Y_al 0) 0) := by
    intro e he_n
    let φ : ℝ → ℝ := fun s =>
      (6 / 5 : ℝ) * ((Y_al s) 0 - (Y_al 0) 0) -
        vec3InnerCLM e (spatialProj4 (Y_al s) - spatialProj4 (Y_al 0))
    have hdφ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ ((6 / 5 : ℝ) * (w_al s) 0 - vec3InnerCLM e (spatialProj4 (w_al s))) s := by
      intro s hs
      have h1 := ((hd0 s hs).sub_const ((Y_al 0) 0)).const_mul (6 / 5 : ℝ)
      have h2 := (vec3InnerCLM e).hasFDerivAt.comp_hasDerivAt s
        ((hdsp s hs).sub_const (spatialProj4 (Y_al 0)))
      exact h1.sub h2
    have hmono : MonotoneOn φ (Set.Icc (0 : ℝ) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun s hs => (hdφ s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hdφ s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      rw [(hdφ s (interior_subset hs)).deriv]
      have hle : vec3InnerCLM e (spatialProj4 (w_al s)) ≤ ‖spatialProj4 (w_al s)‖ := by
        calc vec3InnerCLM e (spatialProj4 (w_al s))
            ≤ |vec3InnerCLM e (spatialProj4 (w_al s))| := le_abs_self _
          _ ≤ ‖e‖ * ‖spatialProj4 (w_al s)‖ := abs_vec3InnerCLM_le _ _
          _ ≤ 1 * ‖spatialProj4 (w_al s)‖ :=
              mul_le_mul_of_nonneg_right he_n (norm_nonneg _)
          _ = ‖spatialProj4 (w_al s)‖ := one_mul _
      linarith [(hw_cone s (interior_subset hs)).2, hle]
    have h01 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0] at h01; dsimp [φ] at h01; linarith
  refine ⟨hy0_lt, ?_⟩
  let d_vec := spatialProj4 (Y_al 1) - spatialProj4 (Y_al 0)
  have hd_le : ‖d_vec‖ ≤ (6 / 5 : ℝ) * ((Y_al 1) 0 - (Y_al 0) 0) := by
    by_cases hd0_z : ‖d_vec‖ = 0
    · rw [hd0_z]
      have : (Y_al 0) 0 < (Y_al 1) 0 := by simpa [Y_al, γ_ext, hβ0, hβ1] using hy0_lt
      linarith
    · have hd_pos : 0 < ‖d_vec‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0_z)
      let e : Vec3 := (1 / ‖d_vec‖) • d_vec
      have he_n : ‖e‖ ≤ 1 := by
        dsimp [e]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hd_pos),
          one_div_mul_cancel hd0_z]
      have he_in : vec3InnerCLM e d_vec = ‖d_vec‖ := by
        dsimp [e]
        have hlin : vec3InnerCLM ((1 / ‖d_vec‖) • d_vec) d_vec =
            (1 / ‖d_vec‖) * vec3InnerCLM d_vec d_vec := by
          simp [vec3InnerCLM_apply, Finset.mul_sum, mul_assoc]
        rw [hlin, vec3InnerCLM_self, sq, ← mul_assoc, one_div_mul_cancel hd0_z, one_mul]
      have hp := hproj e he_n
      rwa [he_in] at hp
  simpa [d_vec, Y_al, γ_ext, hβ0, hβ1] using hd_le

lemma localChrono4_cone_bound_in_Ubox4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext)
    {p q : M} (h : localChrono4 g T (boxBoundaryOverlap4 C h_ext G) p q) :
    (G.c_al (ι p)) 0 < (G.c_al (ι q)) 0 ∧
    ‖spatialProj4 (G.c_al (ι q)) - spatialProj4 (G.c_al (ι p))‖ ≤
      (6 / 5 : ℝ) * ((G.c_al (ι q)) 0 - (G.c_al (ι p)) 0) := by
  induction h with
  | @single q' hs => exact seg_cone_bound_in_Ubox4 C h_ext G hs
  | @tail r q' _ hlast ih =>
    obtain ⟨hlt2, hsl2⟩ := seg_cone_bound_in_Ubox4 C h_ext G hlast
    refine ⟨ih.1.trans hlt2, ?_⟩
    have htri : ‖spatialProj4 (G.c_al (ι q')) - spatialProj4 (G.c_al (ι p))‖ ≤
        ‖spatialProj4 (G.c_al (ι q')) - spatialProj4 (G.c_al (ι r))‖ +
          ‖spatialProj4 (G.c_al (ι r)) - spatialProj4 (G.c_al (ι p))‖ := by
      have heq : spatialProj4 (G.c_al (ι q')) - spatialProj4 (G.c_al (ι p)) =
          (spatialProj4 (G.c_al (ι q')) - spatialProj4 (G.c_al (ι r))) +
            (spatialProj4 (G.c_al (ι r)) - spatialProj4 (G.c_al (ι p))) := by abel
      rw [heq]; exact norm_add_le _ _
    linarith [htri, ih.2, hsl2]

lemma localChrono4_collar_bounds4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    {C : AsymptoticallyKasnerCollar4 g T} {x_star : Vec3}
    (B : LocalCollarBox4 C x_star)
    {p q : M} (h : localChrono4 g T B.openBox p q) :
    p ∈ B.openBox ∧ q ∈ B.openBox ∧
    (C.chart q) 0 < (C.chart p) 0 ∧
    ‖spatialProj4 (C.chart q) - spatialProj4 (C.chart p)‖ ≤
      (B.C_speed / B.δ₀) *
        (Real.rpow ((C.chart p) 0) B.δ₀ - Real.rpow ((C.chart q) 0) B.δ₀) := by
  have hseg_bd : ∀ {a b : M}, SmoothTimelikeSeg4 g T B.openBox a b →
      a ∈ B.openBox ∧ b ∈ B.openBox ∧
      (C.chart b) 0 < (C.chart a) 0 ∧
      ‖spatialProj4 (C.chart b) - spatialProj4 (C.chart a)‖ ≤
        (B.C_speed / B.δ₀) *
          (Real.rpow ((C.chart a) 0) B.δ₀ - Real.rpow ((C.chart b) 0) B.δ₀) := by
    intro a b ⟨β, hβ_sm, h0, h1, hprop⟩
    have hstep := collarBox_curve_step_bounds4 B hβ_sm zero_le_one
      (fun s hs => (hprop s hs).1.1)
      (fun s hs => ⟨(hprop s hs).1.2.1.1, (hprop s hs).1.2.1.2.le⟩)
      (fun s hs => Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [B.hR_pos]) (hprop s hs).1.2.2))
      (fun s hs => ⟨(hprop s hs).2.1, (hprop s hs).2.2⟩)
    rw [h0, h1] at hstep
    exact ⟨h0 ▸ (hprop 0 ⟨le_rfl, zero_le_one⟩).1,
      h1 ▸ (hprop 1 ⟨zero_le_one, le_rfl⟩).1,
      hstep.2.1 zero_lt_one, hstep.2.2⟩
  induction h with
  | @single q' hs => exact hseg_bd hs
  | @tail r q' _ hlast ih =>
    obtain ⟨_, hq'_box, hlt2, hdr2⟩ := hseg_bd hlast
    refine ⟨ih.1, hq'_box, hlt2.trans ih.2.2.1, ?_⟩
    have htri : ‖spatialProj4 (C.chart q') - spatialProj4 (C.chart p)‖ ≤
        ‖spatialProj4 (C.chart q') - spatialProj4 (C.chart r)‖ +
          ‖spatialProj4 (C.chart r) - spatialProj4 (C.chart p)‖ := by
      have heq : spatialProj4 (C.chart q') - spatialProj4 (C.chart p) =
          (spatialProj4 (C.chart q') - spatialProj4 (C.chart r)) +
            (spatialProj4 (C.chart r) - spatialProj4 (C.chart p)) := by abel
      rw [heq]; exact norm_add_le _ _
    linarith [htri, ih.2.2.2, hdr2]

/-- Smoothness and `U_box` future-timelikeness of `G.x_stem` segments on `[-7 * G.h₀ / 2, 0)`. -/
lemma stem_mem_Ubox4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Set.Ico (-4 * G.h₀) 0) :
    G.x_stem y₀ ∈ boxBoundaryOverlap4 C h_ext G := by
  obtain ⟨hin, hsrc, hc_eq, hT_pair⟩ := G.hstem_inner y₀ hy₀
  refine ⟨G.B.innerBox_subset_openBox hin, hsrc, ?_, hT_pair⟩
  rw [hc_eq]
  refine ⟨?_, ?_⟩
  · rw [joinTimeSpatial4_zero, abs_lt]
    exact ⟨by linarith [hy₀.1, G.hh₀_pos, G.hh₀_ε₀], by linarith [hy₀.2, G.hε₀_pos]⟩
  · rw [spatialProj4_joinTimeSpatial4, norm_zero]; exact G.hR₁_pos

lemma exists_stem_curve_on_unit4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext)
    {a b : ℝ} (ha : -7 * G.h₀ / 2 ≤ a) (hab : a < b) (hb : b < 0) :
    ∃ β : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ β ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, β u = G.x_stem (a + u * (b - a))) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        spatialProj4 (C.chart (β u)) ∈ Metric.closedBall G.x_star (9 * G.B.R_star / 16)) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        β u ∈ boxBoundaryOverlap4 C h_ext G ∧
        g.form (β u) (curveVelocity (I := I₄) β u) (curveVelocity (I := I₄) β u) < 0 ∧
        g.form (β u) (T.field (β u)) (curveVelocity (I := I₄) β u) < 0) := by
  let cp₀ := pullbackChart4 h_ext G.c_al G.hc_al (G.x_stem (-G.h₀))
  have hcp₀ : cp₀ ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas h_ext G.c_al G.hc_al (G.x_stem (-G.h₀))
  let δ_cl : ℝ := min (G.h₀ / 8) ((-b) / 2)
  have hδ_cl_pos : 0 < δ_cl := lt_min (by linarith [G.hh₀_pos]) (by linarith)
  let cl_s : ℝ → ℝ := smoothClampInterval4 (δ_cl / (b - a))
  have hδ_div_pos : 0 < δ_cl / (b - a) := div_pos hδ_cl_pos (sub_pos.mpr hab)
  let y_fn : ℝ → ℝ := fun u => a + cl_s u * (b - a)
  have hy_fn_mem : ∀ u : ℝ, y_fn u ∈ Set.Ico (-4 * G.h₀) 0 := by
    intro u
    have hm := smoothClampInterval4_mem_Icc hδ_div_pos u
    have hlo : a - δ_cl ≤ y_fn u := by
      dsimp [y_fn]
      have := mul_le_mul_of_nonneg_right hm.1 (sub_pos.mpr hab).le
      rw [neg_mul, div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at this
      linarith
    have hhi : y_fn u ≤ b + δ_cl := by
      dsimp [y_fn]
      have := mul_le_mul_of_nonneg_right hm.2 (sub_pos.mpr hab).le
      rw [add_mul, one_mul, div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at this
      linarith
    have hδ1 : δ_cl ≤ G.h₀ / 8 := min_le_left _ _
    have hδ2 : δ_cl ≤ (-b) / 2 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  let α_vec : ℝ → Vec4 := fun u => joinTimeSpatial4 (y_fn u) 0
  have hα_sm : ContDiff ℝ (⊤ : ℕ∞) α_vec := by
    have heq : α_vec = fun u => joinTimeSpatialCLE4 (y_fn u, 0) := rfl
    rw [heq]
    have hy_sm : ContDiff ℝ (⊤ : ℕ∞) y_fn :=
      contDiff_const.add ((contDiff_smoothClampInterval4 _).mul contDiff_const)
    exact joinTimeSpatialCLE4.contDiff.comp (hy_sm.prodMk contDiff_const)
  have hα_cp_tgt : ∀ u : ℝ, α_vec u ∈ cp₀.target := by
    intro u
    have hy_u := hy_fn_mem u
    obtain ⟨_, hsrc_u, hc_u, _⟩ := G.hstem_inner (y_fn u) hy_u
    refine ⟨by dsimp [α_vec]; rw [← hc_u]; exact G.c_al.map_source hsrc_u,
      ⟨G.x_stem (y_fn u), by dsimp [α_vec]; rw [← hc_u, G.c_al.left_inv hsrc_u]⟩⟩
  let β : ℝ → M := fun u => cp₀.symm (α_vec u)
  obtain ⟨hβ_sm, hβ_vel⟩ := contMDiff_and_velocity_of_chartCurve4 cp₀ hcp₀ hα_sm hα_cp_tgt
  have hβ_eq_stem : ∀ u : ℝ, β u = G.x_stem (y_fn u) := by
    intro u
    obtain ⟨_, hsrc_u, hc_u, _⟩ := G.hstem_inner (y_fn u) (hy_fn_mem u)
    apply h_ext.injective
    rw [pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) (hα_cp_tgt u)]
    dsimp [α_vec]; rw [← hc_u, G.c_al.left_inv hsrc_u]
  have hy_fn_on : ∀ u ∈ Set.Icc (0 : ℝ) 1, y_fn u = a + u * (b - a) := by
    intro u hu
    dsimp [y_fn, cl_s]
    rw [smoothClampInterval4_eq_self hδ_div_pos
      ⟨by linarith [hu.1, hδ_div_pos], by linarith [hu.2, hδ_div_pos]⟩]
  refine ⟨β, hβ_sm, fun u hu => by rw [hβ_eq_stem u, hy_fn_on u hu], fun u hu => ?_, fun u hu => ?_⟩
  · rw [hβ_eq_stem u]
    have hin := (G.hstem_inner (y_fn u) (hy_fn_mem u)).1
    exact Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [G.B.hR_pos]) hin.2.2)
  · have hU_u : β u ∈ boxBoundaryOverlap4 C h_ext G := by
      rw [hβ_eq_stem u]; exact stem_mem_Ubox4 C h_ext G (hy_fn_mem u)
    refine ⟨hU_u, ?_⟩
    have hd_α_u : deriv α_vec u = (b - a) • basisVec4 0 := by
      have hev : α_vec =ᶠ[𝓝 u] fun s => joinTimeSpatial4 (a + s * (b - a)) 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds
          (show u ∈ Set.Ioo (-(δ_cl / (b - a)) / 2) (1 + (δ_cl / (b - a)) / 2) from
            ⟨by linarith [hu.1, hδ_div_pos], by linarith [hu.2, hδ_div_pos]⟩)] with s hs
        dsimp [α_vec, y_fn, cl_s]
        rw [smoothClampInterval4_eq_self hδ_div_pos ⟨hs.1.le, hs.2.le⟩]
      rw [hev.deriv_eq]
      have hd_y : HasDerivAt (fun s => a + s * (b - a)) (b - a) u := by
        have h1 := ((hasDerivAt_id u).mul_const (b - a)).const_add a
        rwa [one_mul] at h1
      have hp_fd := hd_y.hasFDerivAt.prodMk (hasDerivAt_const u (0 : Vec3)).hasFDerivAt
      have hc := ((joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4).hasFDerivAt.comp u hp_fd).hasDerivAt
      have hfn : (fun s => joinTimeSpatial4 (a + s * (b - a)) 0) =
          (⇑(joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4) ∘ fun s => (a + s * (b - a), (0 : Vec3))) := rfl
      rw [hfn, hc.deriv]
      ext μ; refine Fin.cases ?_ (fun i => ?_) μ <;>
        simp [joinTimeSpatialCLE4, joinTimeSpatial4, basisVec4_apply]
    have hcp_src_u : β u ∈ cp₀.source := cp₀.map_target (hα_cp_tgt u)
    have hpush_vel : mfderiv I₄ I₄ ι (β u) (curveVelocity (I := I₄) β u) =
        (b - a) • AtlasChart.field G.c_al (basisVec4 0) (ι (β u)) := by
      rw [hβ_vel u, mfderiv_ι_field_pullbackChart4 h_ext G.c_al G.hc_al
        (G.x_stem (-G.h₀)) hcp_src_u, hd_α_u, atlasChart_field_smul4]
    obtain ⟨_, hsrc_u, hcyl_u, horient_u⟩ := hU_u
    have hsymm_u : G.c_al.symm (G.c_al (ι (β u))) = ι (β u) := G.c_al.left_inv hsrc_u
    have he0_time : g_ext.form (ι (β u)) (AtlasChart.field G.c_al (basisVec4 0) (ι (β u)))
        (AtlasChart.field G.c_al (basisVec4 0) (ι (β u))) < 0 := by
      conv_lhs => rw [← hsymm_u]
      rw [cMetricInChart4_form_field4 g_ext G.c_al (G.hcyl_target hcyl_u)]
      have h0 := (abs_le.mp (G.hM_near _ hcyl_u 0 0)).2
      have hmink : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
      have hM00 : cMetricInChart4 g_ext G.c_al (G.c_al (ι (β u))) 0 0 < 0 := by linarith
      simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    constructor
    · rw [← h_ext.isometry, hpush_vel]
      simp only [map_smul, smul_apply, smul_eq_mul]
      have hrew : (b - a) * ((b - a) * g_ext.form (ι (β u))
          (AtlasChart.field G.c_al (basisVec4 0) (ι (β u)))
          (AtlasChart.field G.c_al (basisVec4 0) (ι (β u)))) =
          (b - a) ^ 2 * g_ext.form (ι (β u))
            (AtlasChart.field G.c_al (basisVec4 0) (ι (β u)))
            (AtlasChart.field G.c_al (basisVec4 0) (ι (β u))) := by ring
      rw [hrew]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hba_pos) he0_time
    · rw [← h_ext.isometry, hpush_vel]
      simp only [map_smul, smul_eq_mul]
      exact mul_neg_of_pos_of_neg hba_pos horient_u

lemma stem_seg_in_Ubox4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext)
    {a b : ℝ} (ha : -7 * G.h₀ / 2 ≤ a) (hab : a < b) (hb : b < 0) :
    SmoothTimelikeSeg4 g T (boxBoundaryOverlap4 C h_ext G) (G.x_stem a) (G.x_stem b) := by
  obtain ⟨β, hsm, heq, _, hprop⟩ := exists_stem_curve_on_unit4 C h_ext G ha hab hb
  refine ⟨β, hsm, ?_, ?_, hprop⟩
  · rw [heq 0 ⟨le_rfl, zero_le_one⟩]; ring_nf
  · rw [heq 1 ⟨zero_le_one, le_rfl⟩]; ring_nf

/-- Sub-ballistic collar drift bound from `G.x_stem y₀` to `x_star`. -/
lemma stem_collar_drift_to_star4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext)
    {y₀ : ℝ} (hy₀_lo : -7 * G.h₀ / 2 ≤ y₀) (hy₀_hi : y₀ < 0) :
    ‖G.x_star - spatialProj4 (C.chart (G.x_stem y₀))‖ ≤
      (G.B.C_speed / G.B.δ₀) * Real.rpow ((C.chart (G.x_stem y₀)) 0) G.B.δ₀ := by
  let y_seq : ℕ → ℝ := fun n => y₀ / ((n : ℝ) + 2)
  have hy_tend : Tendsto y_seq atTop (nhdsWithin 0 (Set.Iio 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n =>
      div_neg_of_neg_of_pos hy₀_hi (by positivity)⟩
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1 + 1)) atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
        fun n => by simp
    have h2 := h1.const_mul y₀
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    dsimp [y_seq]; ring
  have hchart_tend := G.hstem_tendsto.comp hy_tend
  have hτ_tend : Tendsto (fun n : ℕ => (C.chart (G.x_stem (y_seq n))) 0) atTop (nhds 0) := by
    have h := (coordCLM4 0).continuous.continuousAt.tendsto.comp hchart_tend
    simpa [Function.comp_def, coordCLM4, joinTimeSpatial4] using h
  have hX_tend : Tendsto (fun n : ℕ => spatialProj4 (C.chart (G.x_stem (y_seq n))))
      atTop (nhds G.x_star) := by
    have h := continuous_spatialProj4.continuousAt.tendsto.comp hchart_tend
    simpa [Function.comp_def, spatialProj4_joinTimeSpatial4] using h
  have hnorm_tend : Tendsto
      (fun n : ℕ => ‖spatialProj4 (C.chart (G.x_stem (y_seq n))) -
        spatialProj4 (C.chart (G.x_stem y₀))‖)
      atTop (nhds ‖G.x_star - spatialProj4 (C.chart (G.x_stem y₀))‖) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hX_tend
  have hrhs_tend : Tendsto
      (fun n : ℕ => (G.B.C_speed / G.B.δ₀) *
        (Real.rpow ((C.chart (G.x_stem y₀)) 0) G.B.δ₀ -
          Real.rpow ((C.chart (G.x_stem (y_seq n))) 0) G.B.δ₀))
      atTop (nhds ((G.B.C_speed / G.B.δ₀) * Real.rpow ((C.chart (G.x_stem y₀)) 0) G.B.δ₀)) := by
    have hrp : Tendsto (fun n : ℕ => Real.rpow ((C.chart (G.x_stem (y_seq n))) 0) G.B.δ₀)
        atTop (nhds 0) := by
      have ht := (Real.continuousAt_rpow_const 0 G.B.δ₀ (Or.inr G.B.hδ₀_pos.le)).tendsto.comp hτ_tend
      rw [Real.zero_rpow G.B.hδ₀_pos.ne'] at ht
      exact ht.congr fun _ => rfl
    have hsub := (tendsto_const_nhds (x := Real.rpow ((C.chart (G.x_stem y₀)) 0) G.B.δ₀)).sub hrp
    rw [sub_zero] at hsub
    exact hsub.const_mul (G.B.C_speed / G.B.δ₀)
  refine le_of_tendsto_of_tendsto hnorm_tend hrhs_tend (Filter.Eventually.of_forall fun n => ?_)
  have hy_gt : y₀ < y_seq n := by
    dsimp [y_seq]
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have hy_neg : y_seq n < 0 := div_neg_of_neg_of_pos hy₀_hi (by positivity)
  have hseg := stem_seg_in_Ubox4 C h_ext G hy₀_lo hy_gt hy_neg
  have hch : localChrono4 g T G.B.openBox (G.x_stem y₀) (G.x_stem (y_seq n)) :=
    localChrono4_mono (fun _ hq => hq.1) (Relation.TransGen.single hseg)
  exact (localChrono4_collar_bounds4 G.B hch).2.2.2

/-- Continuous inverse `y_stem(τ) ∈ [y_lo, 0)` of `y ↦ (C.chart (G.x_stem y)) 0` on
`(0, (C.chart (G.x_stem y_lo)) 0]`. -/
lemma exists_stem_inv_of_tau4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext)
    {y_lo : ℝ} (hy_lo : -7 * G.h₀ / 2 ≤ y_lo) (hy_neg : y_lo < 0) :
    let τ_stem : ℝ → ℝ := fun y => (C.chart (G.x_stem y)) 0
    ContinuousOn τ_stem (Set.Ico y_lo 0) ∧
    StrictAntiOn τ_stem (Set.Ico y_lo 0) ∧
    ∃ y_inv : ℝ → ℝ,
      ContinuousOn y_inv (Set.Ioc 0 (τ_stem y_lo)) ∧
      ∀ τ ∈ Set.Ioc 0 (τ_stem y_lo),
        y_inv τ ∈ Set.Ico y_lo 0 ∧
        τ_stem (y_inv τ) = τ ∧
        ∀ y ∈ Set.Ico y_lo 0, τ_stem y = τ → y = y_inv τ := by
  intro τ_stem
  let cp₀ := pullbackChart4 h_ext G.c_al G.hc_al (G.x_stem (-G.h₀))
  have hτ_cont : ContinuousOn τ_stem (Set.Ico y_lo 0) := by
    intro y hy
    have hy4 : y ∈ Set.Ico (-4 * G.h₀) 0 := ⟨by linarith [hy.1, G.hh₀_pos], hy.2⟩
    let I_open : Set ℝ := Set.Ioo (-4 * G.h₀) 0
    have hy_I : y ∈ I_open := ⟨by linarith [hy.1, G.hh₀_pos], hy.2⟩
    have hcp_tgt : joinTimeSpatial4 y 0 ∈ cp₀.target := by
      obtain ⟨_, hsrc, hc, _⟩ := G.hstem_inner y hy4
      exact ⟨by rw [← hc]; exact G.c_al.map_source hsrc,
        ⟨G.x_stem y, by rw [← hc]; exact (G.c_al.left_inv hsrc).symm⟩⟩
    have hca : ContinuousAt (fun u : ℝ => (C.chart (cp₀.symm (joinTimeSpatial4 u 0))) 0) y := by
      have h1 : ContinuousAt (fun u : ℝ => joinTimeSpatial4 u 0) y :=
        (continuous_joinTimeSpatial4.comp (continuous_id.prodMk continuous_const)).continuousAt
      have h2 : ContinuousAt cp₀.symm (joinTimeSpatial4 y 0) :=
        cp₀.continuousOn_symm.continuousAt (cp₀.open_target.mem_nhds hcp_tgt)
      have hsymm_y : cp₀.symm (joinTimeSpatial4 y 0) = G.x_stem y := by
        obtain ⟨_, hsrc, hc, _⟩ := G.hstem_inner y hy4
        apply h_ext.injective
        rw [pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) hcp_tgt,
          ← hc, G.c_al.left_inv hsrc]
      have h3 : ContinuousAt C.chart (cp₀.symm (joinTimeSpatial4 y 0)) := by
        rw [hsymm_y]
        exact C.chart.continuousOn.continuousAt
          (C.chart.open_source.mem_nhds (G.hstem_inner y hy4).1.1)
      have h21 : ContinuousAt (fun u : ℝ => cp₀.symm (joinTimeSpatial4 u 0)) y :=
        ContinuousAt.comp (f := fun u : ℝ => joinTimeSpatial4 u 0) h2 h1
      have h321 : ContinuousAt (fun u : ℝ => C.chart (cp₀.symm (joinTimeSpatial4 u 0))) y :=
        ContinuousAt.comp (f := fun u : ℝ => cp₀.symm (joinTimeSpatial4 u 0)) h3 h21
      exact ContinuousAt.comp (f := fun u : ℝ => C.chart (cp₀.symm (joinTimeSpatial4 u 0)))
        (coordCLM4 0).continuous.continuousAt h321
    have hev : (fun u : ℝ => (C.chart (cp₀.symm (joinTimeSpatial4 u 0))) 0) =ᶠ[𝓝 y] τ_stem := by
      filter_upwards [isOpen_Ioo.mem_nhds hy_I] with u hu
      have hu4 : u ∈ Set.Ico (-4 * G.h₀) 0 := ⟨hu.1.le, hu.2⟩
      obtain ⟨_, hsrc_u, hc_u, _⟩ := G.hstem_inner u hu4
      have hcp_u : joinTimeSpatial4 u 0 ∈ cp₀.target :=
        ⟨by rw [← hc_u]; exact G.c_al.map_source hsrc_u,
          ⟨G.x_stem u, by rw [← hc_u]; exact (G.c_al.left_inv hsrc_u).symm⟩⟩
      have hsymm_u : cp₀.symm (joinTimeSpatial4 u 0) = G.x_stem u := by
        apply h_ext.injective
        rw [pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) hcp_u,
          ← hc_u, G.c_al.left_inv hsrc_u]
      dsimp [τ_stem]; rw [hsymm_u]
    exact (hca.congr hev).continuousWithinAt
  have hτ_strict : StrictAntiOn τ_stem (Set.Ico y_lo 0) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    have hseg := stem_seg_in_Ubox4 C h_ext G (hy_lo.trans hy₁.1) hlt hy₂.2
    have hch := localChrono4_mono (fun _ hq => hq.1) (Relation.TransGen.single hseg)
    exact (localChrono4_collar_bounds4 G.B hch).2.2.1
  have hτ_tend0 : Tendsto τ_stem (nhdsWithin 0 (Set.Iio 0)) (nhds 0) := by
    have h := (coordCLM4 0).continuous.continuousAt.tendsto.comp G.hstem_tendsto
    simpa [Function.comp_def, τ_stem, coordCLM4, joinTimeSpatial4] using h
  have hex_uniq : ∀ τ ∈ Set.Ioc 0 (τ_stem y_lo),
      ∃ y ∈ Set.Ico y_lo 0, τ_stem y = τ ∧ ∀ y' ∈ Set.Ico y_lo 0, τ_stem y' = τ → y' = y := by
    intro τ ⟨hτ_pos, hτ_hi⟩
    have hev_lt : ∀ᶠ y in nhdsWithin 0 (Set.Iio 0), τ_stem y < τ :=
      hτ_tend0.eventually (isOpen_Iio.mem_nhds hτ_pos)
    rw [eventually_nhdsWithin_iff] at hev_lt
    obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.eventually_nhds_iff.mp hev_lt
    let y_r : ℝ := max (y_lo / 2) (-δ / 2)
    have hy_r_neg : y_r < 0 := max_lt (by linarith) (by linarith)
    have hy_lo_lt_r : y_lo < y_r := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hy_r_dist : dist y_r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_neg hy_r_neg]
      have : -δ / 2 ≤ y_r := le_max_right _ _
      linarith
    have hτ_yr : τ_stem y_r < τ := hδ_lt hy_r_dist hy_r_neg
    have hivt : τ ∈ τ_stem '' Set.Icc y_lo y_r :=
      intermediate_value_Icc' hy_lo_lt_r.le
        (hτ_cont.mono fun u hu => ⟨hu.1, hu.2.trans_lt hy_r_neg⟩) ⟨hτ_yr.le, hτ_hi⟩
    rcases hivt with ⟨y, hy_Icc, hy_eq⟩
    have hy_mem : y ∈ Set.Ico y_lo 0 := ⟨hy_Icc.1, hy_Icc.2.trans_lt hy_r_neg⟩
    refine ⟨y, hy_mem, hy_eq, fun y' hy' hy'_eq => ?_⟩
    rcases lt_trichotomy y' y with hlt | rfl | hgt
    · exact absurd (hy'_eq.trans hy_eq.symm) (ne_of_gt (hτ_strict hy' hy_mem hlt))
    · rfl
    · exact absurd (hy_eq.trans hy'_eq.symm) (ne_of_gt (hτ_strict hy_mem hy' hgt))
  let y_inv : ℝ → ℝ := fun τ =>
    if h : τ ∈ Set.Ioc 0 (τ_stem y_lo) then Classical.choose (hex_uniq τ h) else y_lo
  have hy_inv_spec : ∀ τ ∈ Set.Ioc 0 (τ_stem y_lo),
      y_inv τ ∈ Set.Ico y_lo 0 ∧
      τ_stem (y_inv τ) = τ ∧
      ∀ y ∈ Set.Ico y_lo 0, τ_stem y = τ → y = y_inv τ := by
    intro τ hτ
    have hs := Classical.choose_spec (hex_uniq τ hτ)
    have heq : y_inv τ = Classical.choose (hex_uniq τ hτ) := by simp only [y_inv, hτ, ↓reduceDIte]
    rw [heq]; exact ⟨hs.1, hs.2.1, hs.2.2⟩
  refine ⟨hτ_cont, hτ_strict, y_inv, ?_, hy_inv_spec⟩
  intro τ₀ hτ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨hy₀_mem, hy₀_eq, _⟩ := hy_inv_spec τ₀ hτ₀
  let y₀ := y_inv τ₀
  let y₂ : ℝ := min (y₀ / 2) (y₀ + ε / 2)
  have hy₀_lt_y₂ : y₀ < y₂ := lt_min (by linarith [hy₀_mem.2]) (by linarith)
  have hy₂_neg : y₂ < 0 := (min_le_left _ _).trans_lt (by linarith [hy₀_mem.2])
  have hy₂_mem : y₂ ∈ Set.Ico y_lo 0 := ⟨hy₀_mem.1.trans hy₀_lt_y₂.le, hy₂_neg⟩
  have hτ₂_lt : τ_stem y₂ < τ₀ := by
    rw [← hy₀_eq]; exact hτ_strict hy₀_mem hy₂_mem hy₀_lt_y₂
  rcases eq_or_lt_of_le hy₀_mem.1 with hy₀_at_lo | hy_lo_lt_y₀
  · refine ⟨τ₀ - τ_stem y₂, sub_pos.mpr hτ₂_lt, fun τ hτ hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hτ_gt_y₂ : τ_stem y₂ < τ := by linarith [(abs_lt.mp hdist).1]
    obtain ⟨hy_mem, hy_eq, _⟩ := hy_inv_spec τ hτ
    have hy_lt_y₂ : y_inv τ < y₂ := by
      by_contra hge; push Not at hge
      have hle : τ_stem (y_inv τ) ≤ τ_stem y₂ := hτ_strict.antitoneOn hy₂_mem hy_mem hge
      linarith [hy_eq]
    have h1 : y_lo ≤ y_inv τ := hy_mem.1
    have h2 : y₂ ≤ y₀ + ε / 2 := min_le_right _ _
    have h3 : y₀ = y_lo := hy₀_at_lo.symm
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  · let y₁ : ℝ := max y_lo (y₀ - ε / 2)
    have hy₁_lt_y₀ : y₁ < y₀ := max_lt hy_lo_lt_y₀ (by linarith)
    have hy₁_mem : y₁ ∈ Set.Ico y_lo 0 := ⟨le_max_left _ _, hy₁_lt_y₀.trans hy₀_mem.2⟩
    have hτ₀_lt_τ₁ : τ₀ < τ_stem y₁ := by
      rw [← hy₀_eq]; exact hτ_strict hy₁_mem hy₀_mem hy₁_lt_y₀
    let δ_τ : ℝ := min (τ_stem y₁ - τ₀) (τ₀ - τ_stem y₂)
    have hδ_τ_pos : 0 < δ_τ := lt_min (sub_pos.mpr hτ₀_lt_τ₁) (sub_pos.mpr hτ₂_lt)
    refine ⟨δ_τ, hδ_τ_pos, fun τ hτ hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hδ1 : δ_τ ≤ τ_stem y₁ - τ₀ := min_le_left _ _
    have hδ2 : δ_τ ≤ τ₀ - τ_stem y₂ := min_le_right _ _
    have hτ_lt_y₁ : τ < τ_stem y₁ := by linarith [(abs_lt.mp hdist).2]
    have hτ_gt_y₂ : τ_stem y₂ < τ := by linarith [(abs_lt.mp hdist).1]
    obtain ⟨hy_mem, hy_eq, _⟩ := hy_inv_spec τ hτ
    have hy_gt_y₁ : y₁ < y_inv τ := by
      by_contra hle; push Not at hle
      have hge : τ_stem y₁ ≤ τ_stem (y_inv τ) := hτ_strict.antitoneOn hy_mem hy₁_mem hle
      linarith [hy_eq]
    have hy_lt_y₂ : y_inv τ < y₂ := by
      by_contra hge; push Not at hge
      have hle : τ_stem (y_inv τ) ≤ τ_stem y₂ := hτ_strict.antitoneOn hy₂_mem hy_mem hge
      linarith [hy_eq]
    have h1 : y₀ - ε / 2 ≤ y₁ := le_max_right _ _
    have h2 : y₂ ≤ y₀ + ε / 2 := min_le_right _ _
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Any continuous path `[a, b] → U_box` whose spatial `G.c_al`-projection stays in
`closedBall 0 G.r_sp` and hits at least one point strictly below `G.f` stays strictly below `G.f`
everywhere on `[a, b]`. -/
lemma under_graph_of_continuous_path4
    {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext)
    {γ : ℝ → M} {a b : ℝ} (_hab : a ≤ b)
    (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_src : ∀ t ∈ Set.Icc a b, ι (γ t) ∈ G.c_al.source)
    (hγ_rsp : ∀ t ∈ Set.Icc a b,
      spatialProj4 (G.c_al (ι (γ t))) ∈ Metric.closedBall (0 : Vec3) G.r_sp)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    (h_under₀ : (G.c_al (ι (γ t₀))) 0 < G.f (spatialProj4 (G.c_al (ι (γ t₀))))) :
    ∀ t ∈ Set.Icc a b, (G.c_al (ι (γ t))) 0 < G.f (spatialProj4 (G.c_al (ι (γ t)))) := by
  have hf_cont : ContinuousOn G.f (Metric.closedBall (0 : Vec3) G.r_sp) := by
    intro z₁ hz₁
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun z₂ hz₂ hd => ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hd
    have hlip := G.hf_lip z₂ hz₂ z₁ hz₁
    linarith
  have hc_cont : ContinuousOn (fun t : ℝ => G.c_al (ι (γ t))) (Set.Icc a b) :=
    G.c_al.continuousOn.comp (h_ext.smooth_emb.continuous.comp_continuousOn hγ_cont) hγ_src
  let φ : ℝ → ℝ := fun t =>
    (G.c_al (ι (γ t))) 0 - G.f (spatialProj4 (G.c_al (ι (γ t))))
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    ((coordCLM4 0).continuous.comp_continuousOn hc_cont).sub
      (hf_cont.comp (continuous_spatialProj4.comp_continuousOn hc_cont) hγ_rsp)
  have hφ_ne : ∀ t ∈ Set.Icc a b, φ t ≠ 0 := by
    intro t ht hzero
    have hy_eq : (G.c_al (ι (γ t))) 0 = G.f (spatialProj4 (G.c_al (ι (γ t)))) :=
      sub_eq_zero.mp hzero
    let z_t := spatialProj4 (G.c_al (ι (γ t)))
    have hjs : joinTimeSpatial4 (G.f z_t) z_t = G.c_al (ι (γ t)) := by
      rw [← hy_eq]; exact joinTimeSpatial4_spatialProj4 _
    have hmem_range : G.c_al.symm (joinTimeSpatial4 (G.f z_t) z_t) ∈ Set.range ι :=
      ⟨γ t, by rw [hjs, G.c_al.left_inv (hγ_src t ht)]⟩
    exact (G.hgraph_exit z_t (hγ_rsp t ht)).2 hmem_range
  intro t ht
  by_contra hnot; push Not at hnot
  have hφt_pos : 0 < φ t := lt_of_le_of_ne (sub_nonneg.mpr hnot) (hφ_ne t ht).symm
  have hφ0_neg : φ t₀ < 0 := sub_neg.mpr h_under₀
  rcases le_total t₀ t with hle | hge
  · have hivt : (0 : ℝ) ∈ φ '' Set.Icc t₀ t :=
      intermediate_value_Icc hle
        (hφ_cont.mono (Set.Icc_subset_Icc ht₀.1 ht.2)) ⟨hφ0_neg.le, hφt_pos.le⟩
    rcases hivt with ⟨s, hs, hφs⟩
    exact hφ_ne s ⟨ht₀.1.trans hs.1, hs.2.trans ht.2⟩ hφs
  · have hivt : (0 : ℝ) ∈ φ '' Set.Icc t t₀ :=
      intermediate_value_Icc' hge
        (hφ_cont.mono (Set.Icc_subset_Icc ht.1 ht₀.2)) ⟨hφ0_neg.le, hφt_pos.le⟩
    rcases hivt with ⟨s, hs, hφs⟩
    exact hφ_ne s ⟨ht.1.trans hs.1, hs.2.trans ht₀.2⟩ hφs

/-- Uniform upper bound `τ_max < G.B.T₁` on `(C.chart q) 0` for all `q ∈ M` mapping into the
under-graph region `{-G.h₀ / 5 ≤ y₀ < G.f(z), ‖z‖ ≤ G.r_sp}`. -/
lemma exists_underGraph_tau_max4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext) :
    ∃ τ_max : ℝ, 0 < τ_max ∧ τ_max < G.B.T₁ ∧
      ∀ q : M,
        ι q ∈ G.c_al.source →
        spatialProj4 (G.c_al (ι q)) ∈ Metric.closedBall (0 : Vec3) G.r_sp →
        -G.h₀ / 5 ≤ (G.c_al (ι q)) 0 →
        (G.c_al (ι q)) 0 < G.f (spatialProj4 (G.c_al (ι q))) →
        q ∈ G.B.openBox ∧ (C.chart q) 0 ≤ τ_max := by
  let cp₀ := pullbackChart4 h_ext G.c_al G.hc_al (G.x_stem (-G.h₀))
  have hcp₀ : cp₀ ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas h_ext G.c_al G.hc_al (G.x_stem (-G.h₀))
  let y_base : ℝ := -G.h₀ / 5
  have hy_base_under : ∀ z ∈ Metric.closedBall (0 : Vec3) G.r_sp,
      y_base ∈ Set.Ico (-G.h₀ / 4) (G.f z) := by
    intro z hz
    have hz_n : ‖z‖ ≤ G.r_sp := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hfb := (abs_le.mp (G.hf_bound z hz)).1
    have hr_def := G.hr_sp_def
    have hh_pos := G.hh₀_pos
    exact ⟨by dsimp [y_base]; linarith, by dsimp [y_base]; linarith⟩
  have hbase_cp : ∀ z ∈ Metric.closedBall (0 : Vec3) G.r_sp,
      joinTimeSpatial4 y_base z ∈ cp₀.target ∧
      cp₀.symm (joinTimeSpatial4 y_base z) ∈ G.B.openBox := by
    intro z hz
    obtain ⟨hcyl, q, hq_box, hq_eq, _⟩ := G.hunder_openBox z hz y_base (hy_base_under z hz)
    have htgt : joinTimeSpatial4 y_base z ∈ cp₀.target := ⟨G.hcyl_target hcyl, ⟨q, hq_eq⟩⟩
    have hsymm : cp₀.symm (joinTimeSpatial4 y_base z) = q :=
      h_ext.injective ((pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) htgt).trans
        hq_eq.symm)
    exact ⟨htgt, hsymm ▸ hq_box⟩
  let F_base : Vec3 → ℝ := fun z => (C.chart (cp₀.symm (joinTimeSpatial4 y_base z))) 0
  have hF_cont : ContinuousOn F_base (Metric.closedBall (0 : Vec3) G.r_sp) := by
    intro z hz
    obtain ⟨htgt, hbox⟩ := hbase_cp z hz
    have h1 : ContinuousAt (fun z' : Vec3 => joinTimeSpatial4 y_base z') z :=
      (continuous_joinTimeSpatial4.comp (continuous_const.prodMk continuous_id)).continuousAt
    have h2 : ContinuousAt cp₀.symm (joinTimeSpatial4 y_base z) :=
      cp₀.continuousOn_symm.continuousAt (cp₀.open_target.mem_nhds htgt)
    have h3 : ContinuousAt C.chart (cp₀.symm (joinTimeSpatial4 y_base z)) :=
      C.chart.continuousOn.continuousAt (C.chart.open_source.mem_nhds hbox.1)
    exact ((((coordCLM4 0).continuous.continuousAt.comp h3).comp h2).comp h1).continuousWithinAt
  obtain ⟨z_max, hz_max_mem, hz_max_ge⟩ :=
    (isCompact_closedBall (0 : Vec3) G.r_sp).exists_isMaxOn
      ⟨0, Metric.mem_closedBall_self G.hr_sp_pos.le⟩ hF_cont
  let τ_max : ℝ := F_base z_max
  obtain ⟨_, hbox_max⟩ := hbase_cp z_max hz_max_mem
  refine ⟨τ_max, hbox_max.2.1.1, hbox_max.2.1.2, ?_⟩
  intro q hq_src hq_rsp hq_lo hq_hi
  let z_q := spatialProj4 (G.c_al (ι q))
  let y_q := (G.c_al (ι q)) 0
  have hy_q_mem : y_q ∈ Set.Ico (-G.h₀ / 4) (G.f z_q) :=
    ⟨by linarith [hq_lo, G.hh₀_pos], hq_hi⟩
  obtain ⟨_, q', hq'_box, hq'_eq, _⟩ := G.hunder_openBox z_q hq_rsp y_q hy_q_mem
  have hjs_q : joinTimeSpatial4 y_q z_q = G.c_al (ι q) := joinTimeSpatial4_spatialProj4 _
  have hq_eq_q' : q = q' := by
    apply h_ext.injective
    rw [hq'_eq, hjs_q, G.c_al.left_inv hq_src]
  have hq_box : q ∈ G.B.openBox := hq_eq_q' ▸ hq'_box
  refine ⟨hq_box, ?_⟩
  rcases eq_or_lt_of_le hq_lo with hy_eq_base | hy_gt_base
  · have hq_base : q = cp₀.symm (joinTimeSpatial4 y_base z_q) := by
      apply h_ext.injective
      change y_base = y_q at hy_eq_base
      rw [pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) (hbase_cp z_q hq_rsp).1,
        hy_eq_base, hjs_q, G.c_al.left_inv hq_src]
    rw [hq_base]
    exact hz_max_ge hq_rsp
  · -- Vertical segment in G.c_al from y_base to y_q is smooth and g-future-timelike in B.openBox
    let gap_f : ℝ := G.f z_q - y_q
    have hgap_pos : 0 < gap_f := sub_pos.mpr hq_hi
    let δ_cl : ℝ := min (G.h₀ / 40) ((gap_f / 2))
    have hδ_pos : 0 < δ_cl := lt_min (by linarith [G.hh₀_pos]) (half_pos hgap_pos)
    have hdiff_pos : 0 < y_q - y_base := sub_pos.mpr hy_gt_base
    let cl_u : ℝ → ℝ := smoothClampInterval4 (δ_cl / (y_q - y_base))
    have hδ_div_pos : 0 < δ_cl / (y_q - y_base) := div_pos hδ_pos hdiff_pos
    let y_ray : ℝ → ℝ := fun u => y_base + cl_u u * (y_q - y_base)
    have hy_ray_mem : ∀ u : ℝ, y_ray u ∈ Set.Ico (-G.h₀ / 4) (G.f z_q) := by
      intro u
      have hm := smoothClampInterval4_mem_Icc hδ_div_pos u
      have h1 : y_base - δ_cl ≤ y_ray u := by
        dsimp [y_ray]
        have := mul_le_mul_of_nonneg_right hm.1 hdiff_pos.le
        rw [neg_mul, div_mul_cancel₀ _ hdiff_pos.ne'] at this; linarith
      have h2 : y_ray u ≤ y_q + δ_cl := by
        dsimp [y_ray]
        have := mul_le_mul_of_nonneg_right hm.2 hdiff_pos.le
        rw [add_mul, one_mul, div_mul_cancel₀ _ hdiff_pos.ne'] at this; linarith
      have hd1 : δ_cl ≤ G.h₀ / 40 := min_le_left _ _
      have hd2 : δ_cl ≤ gap_f / 2 := min_le_right _ _
      exact ⟨by dsimp [y_base] at h1; linarith, by dsimp [gap_f] at hd2; linarith⟩
    let α_ray : ℝ → Vec4 := fun u => joinTimeSpatial4 (y_ray u) z_q
    have hα_sm : ContDiff ℝ (⊤ : ℕ∞) α_ray := by
      have heq : α_ray = fun u => joinTimeSpatialCLE4 (y_ray u, z_q) := rfl
      rw [heq]
      exact joinTimeSpatialCLE4.contDiff.comp
        ((contDiff_const.add ((contDiff_smoothClampInterval4 _).mul contDiff_const)).prodMk
          contDiff_const)
    have hα_cp : ∀ u : ℝ, α_ray u ∈ cp₀.target := by
      intro u
      obtain ⟨hcyl_u, q_u, _, hqu_eq, _⟩ := G.hunder_openBox z_q hq_rsp (y_ray u) (hy_ray_mem u)
      exact ⟨G.hcyl_target hcyl_u, ⟨q_u, hqu_eq⟩⟩
    let γ_ray : ℝ → M := fun u => cp₀.symm (α_ray u)
    obtain ⟨hγ_sm, hγ_vel⟩ := contMDiff_and_velocity_of_chartCurve4 cp₀ hcp₀ hα_sm hα_cp
    have hγ_box : ∀ u : ℝ, γ_ray u ∈ G.B.openBox ∧
        joinTimeSpatial4 (y_ray u) z_q ∈ cylSet4 G.ε₀ G.R₁ ∧
        g_ext.form (ι (γ_ray u)) (mfderiv I₄ I₄ ι (γ_ray u) (T.field (γ_ray u)))
          (AtlasChart.field G.c_al (basisVec4 0) (ι (γ_ray u))) < 0 := by
      intro u
      obtain ⟨hcyl_u, q_u, hqu_box, hqu_eq, hqu_T⟩ :=
        G.hunder_openBox z_q hq_rsp (y_ray u) (hy_ray_mem u)
      have hsame : γ_ray u = q_u :=
        h_ext.injective ((pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀))
          (hα_cp u)).trans hqu_eq.symm)
      rw [hsame]; exact ⟨hqu_box, hcyl_u, hqu_T⟩
    have hγ_causal : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        g.form (γ_ray u) (curveVelocity (I := I₄) γ_ray u)
          (curveVelocity (I := I₄) γ_ray u) < 0 ∧
        g.form (γ_ray u) (T.field (γ_ray u)) (curveVelocity (I := I₄) γ_ray u) < 0 := by
      intro u hu
      have hd_α : deriv α_ray u = (y_q - y_base) • basisVec4 0 := by
        have hev : α_ray =ᶠ[𝓝 u] fun s => joinTimeSpatial4 (y_base + s * (y_q - y_base)) z_q := by
          filter_upwards [isOpen_Ioo.mem_nhds
            (show u ∈ Set.Ioo (-(δ_cl / (y_q - y_base)) / 2) (1 + (δ_cl / (y_q - y_base)) / 2) from
              ⟨by linarith [hu.1, hδ_div_pos], by linarith [hu.2, hδ_div_pos]⟩)] with s hs
          dsimp [α_ray, y_ray, cl_u]
          rw [smoothClampInterval4_eq_self hδ_div_pos ⟨hs.1.le, hs.2.le⟩]
        rw [hev.deriv_eq]
        have hd_y : HasDerivAt (fun s => y_base + s * (y_q - y_base)) (y_q - y_base) u := by
          have h1 := ((hasDerivAt_id u).mul_const (y_q - y_base)).const_add y_base
          rwa [one_mul] at h1
        have hp_fd := hd_y.hasFDerivAt.prodMk (hasDerivAt_const u z_q).hasFDerivAt
        have hc := ((joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4).hasFDerivAt.comp u hp_fd).hasDerivAt
        have hfn : (fun s => joinTimeSpatial4 (y_base + s * (y_q - y_base)) z_q) =
            (⇑(joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4) ∘
              fun s => (y_base + s * (y_q - y_base), z_q)) := rfl
        rw [hfn, hc.deriv]
        ext μ; refine Fin.cases ?_ (fun i => ?_) μ <;>
          simp [joinTimeSpatialCLE4, joinTimeSpatial4, basisVec4_apply]
      have hpush : mfderiv I₄ I₄ ι (γ_ray u) (curveVelocity (I := I₄) γ_ray u) =
          (y_q - y_base) • AtlasChart.field G.c_al (basisVec4 0) (ι (γ_ray u)) := by
        rw [hγ_vel u, mfderiv_ι_field_pullbackChart4 h_ext G.c_al G.hc_al
          (G.x_stem (-G.h₀)) (cp₀.map_target (hα_cp u)), hd_α, atlasChart_field_smul4]
      obtain ⟨_, hcyl_u, hT_u⟩ := hγ_box u
      have hι_eq : ι (γ_ray u) = G.c_al.symm (α_ray u) :=
        pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) (hα_cp u)
      have he0_time : g_ext.form (ι (γ_ray u)) (AtlasChart.field G.c_al (basisVec4 0) (ι (γ_ray u)))
          (AtlasChart.field G.c_al (basisVec4 0) (ι (γ_ray u))) < 0 := by
        rw [hι_eq, cMetricInChart4_form_field4 g_ext G.c_al (G.hcyl_target hcyl_u)]
        have h0 := (abs_le.mp (G.hM_near _ hcyl_u 0 0)).2
        have hmink : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
        have hM00 : cMetricInChart4 g_ext G.c_al (α_ray u) 0 0 < 0 := by linarith
        simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
      constructor
      · rw [← h_ext.isometry, hpush]
        simp only [map_smul, smul_apply, smul_eq_mul]
        have hrew : (y_q - y_base) * ((y_q - y_base) * g_ext.form (ι (γ_ray u))
            (AtlasChart.field G.c_al (basisVec4 0) (ι (γ_ray u)))
            (AtlasChart.field G.c_al (basisVec4 0) (ι (γ_ray u)))) =
            (y_q - y_base) ^ 2 * g_ext.form (ι (γ_ray u))
              (AtlasChart.field G.c_al (basisVec4 0) (ι (γ_ray u)))
              (AtlasChart.field G.c_al (basisVec4 0) (ι (γ_ray u))) := by ring
        rw [hrew]
        exact mul_neg_of_pos_of_neg (sq_pos_of_pos hdiff_pos) he0_time
      · rw [← h_ext.isometry, hpush]
        simp only [map_smul, smul_eq_mul]
        exact mul_neg_of_pos_of_neg hdiff_pos hT_u
    have hstep := collarBox_curve_step_bounds4 G.B hγ_sm zero_le_one
      (fun u _ => (hγ_box u).1.1)
      (fun u _ => ⟨(hγ_box u).1.2.1.1, (hγ_box u).1.2.1.2.le⟩)
      (fun u _ => Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [G.B.hR_pos]) (hγ_box u).1.2.2))
      hγ_causal
    have hγ0 : γ_ray 0 = cp₀.symm (joinTimeSpatial4 y_base z_q) := by
      dsimp [γ_ray, α_ray, y_ray, cl_u]
      rw [smoothClampInterval4_eq_self hδ_div_pos ⟨by linarith, by linarith⟩, zero_mul, add_zero]
    have hγ1 : γ_ray 1 = q := by
      apply h_ext.injective
      rw [pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) (hα_cp 1)]
      dsimp [α_ray, y_ray, cl_u]
      rw [smoothClampInterval4_eq_self hδ_div_pos ⟨by linarith, by linarith⟩,
        one_mul, add_sub_cancel, hjs_q, G.c_al.left_inv hq_src]
    have hstep1 : (C.chart (γ_ray 1)) 0 ≤ (C.chart (γ_ray 0)) 0 := hstep.1
    rw [hγ0, hγ1] at hstep1
    exact hstep1.trans (hz_max_ge hq_rsp)

/-! ### 3. Clopen `U_box` Lift, Asymmetric Slope-`2` Diamond, and Compact Hybrid Separator `K_sep` -/

/-- Clopen bootstrap principle for 1-parameter smooth `g`-future-timelike families in `B.openBox`. -/
lemma gronwall_family_stays_in_Ubox4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext)
    {r_a r_b : ℝ} (hr_ab : r_a ≤ r_b)
    {Γ : ℝ → ℝ → M}
    (hΓ_cont : ContinuousOn (fun p : ℝ × ℝ => Γ p.1 p.2)
      (Set.Icc r_a r_b ×ˢ Set.Icc (0 : ℝ) 1))
    (hΓ_sm : ∀ r ∈ Set.Icc r_a r_b, ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ (Γ r))
    (hΓ_causal : ∀ r ∈ Set.Icc r_a r_b, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      Γ r v ∈ G.B.openBox ∧
      g.form (Γ r v) (curveVelocity (I := I₄) (Γ r) v)
        (curveVelocity (I := I₄) (Γ r) v) < 0 ∧
      g.form (Γ r v) (T.field (Γ r v)) (curveVelocity (I := I₄) (Γ r) v) < 0)
    (hΓ_rb : ∀ v ∈ Set.Icc (0 : ℝ) 1, Γ r_b v ∈ boxBoundaryOverlap4 C h_ext G)
    (hΓ_v0 : ∀ r ∈ Set.Icc r_a r_b,
      Γ r 0 ∈ boxBoundaryOverlap4 C h_ext G ∧
      -4 * G.h₀ < (G.c_al (ι (Γ r 0))) 0 ∧
      ‖spatialProj4 (G.c_al (ι (Γ r 0)))‖ ≤ G.h₀)
    (hΓ_v1 : ∀ r ∈ Set.Icc r_a r_b,
      Γ r 1 ∈ boxBoundaryOverlap4 C h_ext G ∧
      (G.c_al (ι (Γ r 1))) 0 ≤ G.h₀) :
    ∀ r ∈ Set.Icc r_a r_b, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      Γ r v ∈ boxBoundaryOverlap4 C h_ext G := by
  let U_box := boxBoundaryOverlap4 C h_ext G
  have hU_open : IsOpen U_box := isOpen_boxBoundaryOverlap4 C h_ext G
  let J : Set ℝ := {r ∈ Set.Icc r_a r_b | ∀ v ∈ Set.Icc (0 : ℝ) 1, Γ r v ∈ U_box}
  let C_vec : Set Vec4 := {y : Vec4 | |y 0| ≤ 4 * G.h₀ ∧ ‖spatialProj4 y‖ ≤ 7 * G.h₀}
  have hC_vec_sub_cyl : C_vec ⊆ cylSet4 G.ε₀ G.R₁ := by
    intro y ⟨hy0, hysp⟩
    exact ⟨lt_of_le_of_lt hy0 (by linarith [G.hh₀_pos, G.hh₀_ε₀]),
      lt_of_le_of_lt hysp (by linarith [G.hh₀_pos, G.hh₀_R₁])⟩
  have hC_vec_comp : IsCompact C_vec := by
    have hclosed : IsClosed C_vec :=
      (isClosed_le (continuous_abs.comp contDiff_coord0_vec4.continuous) continuous_const).inter
        (isClosed_le (continuous_norm.comp continuous_spatialProj4) continuous_const)
    refine (isCompact_closedBall (0 : Vec4) (9 * G.h₀)).of_isClosed_subset hclosed ?_
    intro y ⟨hy0, hysp⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq := norm_sq_vec4_split y
    have h0_sq : (y 0) ^ 2 ≤ (4 * G.h₀) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy0 2
    have hsp_sq : ‖spatialProj4 y‖ ^ 2 ≤ (7 * G.h₀) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hysp 2
    have hsum_sq : ‖y‖ ^ 2 ≤ (9 * G.h₀) ^ 2 := by nlinarith [G.hh₀_pos]
    nlinarith [norm_nonneg y, G.hh₀_pos, hsum_sq]
  let K_ext : Set M_ext := G.c_al.symm '' C_vec
  have hK_ext_comp : IsCompact K_ext :=
    hC_vec_comp.image_of_continuousOn
      (G.c_al.continuousOn_symm.mono (hC_vec_sub_cyl.trans G.hcyl_target))
  have hK_ext_closed : IsClosed K_ext := hK_ext_comp.isClosed
  have hJ_trap : ∀ r ∈ J, ∀ v ∈ Set.Icc (0 : ℝ) 1, ι (Γ r v) ∈ K_ext := by
    intro r ⟨hr_mem, hr_U⟩ v hv
    have hv_U : Γ r v ∈ U_box := hr_U v hv
    have hsymm_eq : G.c_al.symm (G.c_al (ι (Γ r v))) = ι (Γ r v) :=
      G.c_al.left_inv hv_U.2.1
    refine ⟨G.c_al (ι (Γ r v)), ?_, hsymm_eq⟩
    obtain ⟨_, hy0_lo, hz0_hi⟩ := hΓ_v0 r hr_mem
    obtain ⟨_, hy1_hi⟩ := hΓ_v1 r hr_mem
    rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
    · have hy0_le1 : (G.c_al (ι (Γ r 0))) 0 ≤ G.h₀ := by
        have hseg : SmoothTimelikeSeg4 g T U_box (Γ r 0) (Γ r 1) :=
          ⟨Γ r, hΓ_sm r hr_mem, rfl, rfl, fun s hs =>
            ⟨hr_U s hs, (hΓ_causal r hr_mem s hs).2.1, (hΓ_causal r hr_mem s hs).2.2⟩⟩
        exact ((seg_cone_bound_in_Ubox4 C h_ext G hseg).1.le).trans hy1_hi
      exact ⟨abs_le.mpr ⟨by linarith [G.hh₀_pos], by linarith [G.hh₀_pos]⟩,
        hz0_hi.trans (by linarith [G.hh₀_pos])⟩
    · rcases eq_or_lt_of_le hv.2 with rfl | hv_lt1
      · have hseg : SmoothTimelikeSeg4 g T U_box (Γ r 0) (Γ r 1) :=
          ⟨Γ r, hΓ_sm r hr_mem, rfl, rfl, fun s hs =>
            ⟨hr_U s hs, (hΓ_causal r hr_mem s hs).2.1, (hΓ_causal r hr_mem s hs).2.2⟩⟩
        obtain ⟨hlt, hsl⟩ := seg_cone_bound_in_Ubox4 C h_ext G hseg
        have htri : ‖spatialProj4 (G.c_al (ι (Γ r 1)))‖ ≤
            ‖spatialProj4 (G.c_al (ι (Γ r 1))) - spatialProj4 (G.c_al (ι (Γ r 0)))‖ +
              ‖spatialProj4 (G.c_al (ι (Γ r 0)))‖ := by
          have heq : spatialProj4 (G.c_al (ι (Γ r 1))) =
              (spatialProj4 (G.c_al (ι (Γ r 1))) - spatialProj4 (G.c_al (ι (Γ r 0)))) +
                spatialProj4 (G.c_al (ι (Γ r 0))) := by abel
          (conv_lhs => rw [heq]); exact norm_add_le _ _
        exact ⟨abs_le.mpr ⟨by linarith [G.hh₀_pos], by linarith [G.hh₀_pos]⟩,
          by linarith [G.hh₀_pos]⟩
      · have hprop_r : ∀ s ∈ Set.Icc (0 : ℝ) 1,
            Γ r s ∈ U_box ∧
            g.form (Γ r s) (curveVelocity (I := I₄) (Γ r) s)
              (curveVelocity (I := I₄) (Γ r) s) < 0 ∧
            g.form (Γ r s) (T.field (Γ r s)) (curveVelocity (I := I₄) (Γ r) s) < 0 :=
          fun s hs => ⟨hr_U s hs, (hΓ_causal r hr_mem s hs).2.1, (hΓ_causal r hr_mem s hs).2.2⟩
        have hseg1 := smoothTimelikeSeg4_subsegment (hΓ_sm r hr_mem) hprop_r le_rfl hv_pos hv.2
        have hseg2 := smoothTimelikeSeg4_subsegment (hΓ_sm r hr_mem) hprop_r hv.1 hv_lt1 le_rfl
        obtain ⟨hlt1, hsl1⟩ := seg_cone_bound_in_Ubox4 C h_ext G hseg1
        obtain ⟨hlt2, _⟩ := seg_cone_bound_in_Ubox4 C h_ext G hseg2
        have htri : ‖spatialProj4 (G.c_al (ι (Γ r v)))‖ ≤
            ‖spatialProj4 (G.c_al (ι (Γ r v))) - spatialProj4 (G.c_al (ι (Γ r 0)))‖ +
              ‖spatialProj4 (G.c_al (ι (Γ r 0)))‖ := by
          have heq : spatialProj4 (G.c_al (ι (Γ r v))) =
              (spatialProj4 (G.c_al (ι (Γ r v))) - spatialProj4 (G.c_al (ι (Γ r 0)))) +
                spatialProj4 (G.c_al (ι (Γ r 0))) := by abel
          (conv_lhs => rw [heq]); exact norm_add_le _ _
        exact ⟨abs_le.mpr ⟨by linarith [G.hh₀_pos], by linarith [G.hh₀_pos]⟩,
          by linarith [G.hh₀_pos]⟩
  have hJ_rel_open : ∃ O_J : Set ℝ, IsOpen O_J ∧ J = Set.Icc r_a r_b ∩ O_J := by
    have hex_ball : ∀ r ∈ J, ∃ δ > 0, ∀ r' ∈ Set.Icc r_a r_b, dist r' r < δ → r' ∈ J := by
      intro r₀ ⟨hr₀_mem, hr₀_U⟩
      have hex_v : ∀ v ∈ Set.Icc (0 : ℝ) 1,
          ∃ δ_v > 0, ∀ r' ∈ Set.Icc r_a r_b, ∀ v' ∈ Set.Icc (0 : ℝ) 1,
            dist (r', v') (r₀, v) < δ_v → Γ r' v' ∈ U_box := by
        intro v hv
        have hev := (hΓ_cont (r₀, v) ⟨hr₀_mem, hv⟩).eventually (hU_open.mem_nhds (hr₀_U v hv))
        rw [eventually_nhdsWithin_iff] at hev
        obtain ⟨δ_v, hδ_v_pos, hδ_v_prop⟩ := Metric.eventually_nhds_iff.mp hev
        exact ⟨δ_v, hδ_v_pos, fun r' hr' v' hv' hd => hδ_v_prop hd ⟨hr', hv'⟩⟩
      let δ_of : ℝ → ℝ := fun v =>
        if hv : v ∈ Set.Icc (0 : ℝ) 1 then (Classical.choose (hex_v v hv)) / 2 else 1
      have hδ_pos : ∀ v ∈ Set.Icc (0 : ℝ) 1, 0 < δ_of v := by
        intro v hv; simp only [δ_of, hv, ↓reduceDIte]
        exact half_pos (Classical.choose_spec (hex_v v hv)).1
      have hcover : Set.Icc (0 : ℝ) 1 ⊆
          ⋃ v ∈ Set.Icc (0 : ℝ) 1, Metric.ball v (δ_of v) := fun v hv =>
        Set.mem_biUnion hv (Metric.mem_ball_self (hδ_pos v hv))
      obtain ⟨F_set, hF_sub, hF_fin, hF_cov⟩ :=
        isCompact_Icc.elim_finite_subcover_image
          (fun v _ => Metric.isOpen_ball (x := v) (ε := δ_of v)) hcover
      let F_cov : Finset ℝ := hF_fin.toFinset
      have hF_ne : F_cov.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have h0 := hF_cov (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
        simp only [Set.mem_iUnion, exists_prop] at h0
        rcases h0 with ⟨v_i, hv_i_mem, _⟩
        have : v_i ∈ F_cov := hF_fin.mem_toFinset.mpr hv_i_mem
        rw [hempty] at this; exact Finset.notMem_empty _ this
      obtain ⟨v_min, hv_min_mem, hv_min_le⟩ := F_cov.exists_min_image δ_of hF_ne
      have hv_min_set : v_min ∈ F_set := hF_fin.mem_toFinset.mp hv_min_mem
      refine ⟨δ_of v_min, hδ_pos v_min (hF_sub hv_min_set), fun r' hr' hdr' => ⟨hr', fun v' hv' => ?_⟩⟩
      have hmem_u := hF_cov hv'
      simp only [Set.mem_iUnion, exists_prop] at hmem_u
      rcases hmem_u with ⟨v_i, hv_i_set, hdist_v⟩
      have hv_i_F : v_i ∈ F_cov := hF_fin.mem_toFinset.mpr hv_i_set
      have hv_i_Icc := hF_sub hv_i_set
      have hspec_i := Classical.choose_spec (hex_v v_i hv_i_Icc)
      apply hspec_i.2 r' hr' v' hv'
      have hδ_le : δ_of v_min ≤ δ_of v_i := hv_min_le v_i hv_i_F
      have hδ_i_eq : δ_of v_i = (Classical.choose (hex_v v_i hv_i_Icc)) / 2 := by simp only [δ_of, hv_i_Icc, ↓reduceDIte]
      rw [Prod.dist_eq, max_lt_iff]
      rw [Metric.mem_ball] at hdist_v
      exact ⟨by linarith [hspec_i.1], by linarith [hspec_i.1]⟩
    refine ⟨⋃ (r : ℝ) (hr : r ∈ J), Metric.ball r (Classical.choose (hex_ball r hr)),
      isOpen_iUnion fun r => isOpen_iUnion fun _ => Metric.isOpen_ball, ?_⟩
    ext r
    simp only [Set.mem_inter_iff, Set.mem_iUnion]
    constructor
    · intro hrJ
      exact ⟨hrJ.1, r, hrJ, Metric.mem_ball_self (Classical.choose_spec (hex_ball r hrJ)).1⟩
    · rintro ⟨hr_Icc, r₀, hr₀_J, hdist⟩
      exact (Classical.choose_spec (hex_ball r₀ hr₀_J)).2 r hr_Icc hdist
  have hJ_closed : IsClosed J := by
    rw [← closure_eq_iff_isClosed]
    refine Set.Subset.antisymm ?_ subset_closure
    intro r_star hr_cl
    have hr_Icc : r_star ∈ Set.Icc r_a r_b :=
      isClosed_Icc.closure_subset_iff.mpr (fun r hr => hr.1) hr_cl
    refine ⟨hr_Icc, fun v hv => ?_⟩
    have hbox_rv : Γ r_star v ∈ G.B.openBox := (hΓ_causal r_star hr_Icc v hv).1
    have hΓv_cont : ContinuousOn (fun r : ℝ => Γ r v) (Set.Icc r_a r_b) :=
      hΓ_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr => ⟨hr, hv⟩
    have hιv_cont : ContinuousOn (fun r : ℝ => ι (Γ r v)) (Set.Icc r_a r_b) :=
      h_ext.smooth_emb.continuous.comp_continuousOn hΓv_cont
    obtain ⟨seq, hseq_J, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hr_cl
    have hseq_Icc : ∀ n : ℕ, seq n ∈ Set.Icc r_a r_b := fun n => (hseq_J n).1
    have hΓ_tend : Tendsto (fun n : ℕ => Γ (seq n) v) atTop (𝓝 (Γ r_star v)) :=
      (hΓv_cont r_star hr_Icc).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hseq_tend, Filter.Eventually.of_forall hseq_Icc⟩)
    have hι_tend : Tendsto (fun n : ℕ => ι (Γ (seq n) v)) atTop (𝓝 (ι (Γ r_star v))) :=
      h_ext.smooth_emb.continuous.continuousAt.tendsto.comp hΓ_tend
    have hι_mem_K : ι (Γ r_star v) ∈ K_ext :=
      hK_ext_closed.mem_of_tendsto hι_tend
        (Filter.Eventually.of_forall fun n => hJ_trap (seq n) (hseq_J n) v hv)
    rcases hι_mem_K with ⟨y_v, hy_v_C, hy_v_eq⟩
    have hy_v_cyl : y_v ∈ cylSet4 G.ε₀ G.R₁ := hC_vec_sub_cyl hy_v_C
    have hy_v_tgt : y_v ∈ G.c_al.target := G.hcyl_target hy_v_cyl
    have hsrc_rv : ι (Γ r_star v) ∈ G.c_al.source := by
      rw [← hy_v_eq]; exact G.c_al.map_target hy_v_tgt
    have hcal_rv : G.c_al (ι (Γ r_star v)) = y_v := by
      rw [← hy_v_eq]; exact G.c_al.right_inv hy_v_tgt
    have hcyl_rv : G.c_al (ι (Γ r_star v)) ∈ cylSet4 G.ε₀ G.R₁ := by
      rw [hcal_rv]; exact hy_v_cyl
    let φ_or : M → ℝ := fun q =>
      g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
        (AtlasChart.field G.c_al (basisVec4 0) (ι q))
    have hφ_ne : φ_or (Γ r_star v) ≠ 0 :=
      timeOrientation_chartPairing_ne_zero4 T h_ext G hsrc_rv hcyl_rv
    have hsrc_open : IsOpen {q : M | ι q ∈ G.c_al.source} :=
      G.c_al.open_source.preimage h_ext.smooth_emb.continuous
    have hφ_ca : ContinuousAt φ_or (Γ r_star v) :=
      (continuousOn_timeOrientation_chartPairing4 T h_ext G.c_al G.hc_al
        (G.x_stem (-G.h₀))).continuousAt (hsrc_open.mem_nhds hsrc_rv)
    have hφ_le0 : φ_or (Γ r_star v) ≤ 0 :=
      le_of_tendsto (hφ_ca.tendsto.comp hΓ_tend)
        (Filter.Eventually.of_forall fun n => ((hseq_J n).2 v hv).2.2.2.le)
    exact ⟨hbox_rv, hsrc_rv, hcyl_rv, lt_of_le_of_ne hφ_le0 hφ_ne⟩
  obtain ⟨O_J, hOJ_open, hJ_eq_O⟩ := hJ_rel_open
  have hrb_J : r_b ∈ J := ⟨⟨hr_ab, le_rfl⟩, hΓ_rb⟩
  by_contra hnot_all; push Not at hnot_all
  rcases hnot_all with ⟨r_bad, hr_bad_Icc, v_bad, hv_bad, hnot_U⟩
  have hr_bad_not_J : r_bad ∉ J := fun hJ => hnot_U (hJ.2 v_bad hv_bad)
  have hcov : Set.Icc r_a r_b ⊆ O_J ∪ Jᶜ := by
    intro r hr
    by_cases hrJ : r ∈ J
    · left; rw [hJ_eq_O] at hrJ; exact hrJ.2
    · right; exact hrJ
  obtain ⟨r_hit, hr_hit_Icc, hr_hit_O, hr_hit_notJ⟩ :=
    isPreconnected_Icc O_J Jᶜ hOJ_open hJ_closed.isOpen_compl hcov
      ⟨r_b, ⟨hr_ab, le_rfl⟩, by rw [hJ_eq_O] at hrb_J; exact hrb_J.2⟩
      ⟨r_bad, hr_bad_Icc, hr_bad_not_J⟩
  apply hr_hit_notJ
  rw [hJ_eq_O]
  exact ⟨hr_hit_Icc, hr_hit_O⟩

/-- Asymmetric slope-`2` diamond `D_*(η) = {-3 η + 2 ‖z‖ < y₀ < η / 6 - 2 ‖z‖}` in `Vec4`. -/
def diamondStar4 (η : ℝ) : Set Vec4 :=
  {y : Vec4 | -3 * η + 2 * ‖spatialProj4 y‖ < y 0 ∧ y 0 < η / 6 - 2 * ‖spatialProj4 y‖}

lemma isOpen_diamondStar4 (η : ℝ) : IsOpen (diamondStar4 η) :=
  (isOpen_lt (continuous_const.add (continuous_const.mul
      (continuous_norm.comp continuous_spatialProj4)))
    contDiff_coord0_vec4.continuous).inter
  (isOpen_lt contDiff_coord0_vec4.continuous
    (continuous_const.sub (continuous_const.mul
      (continuous_norm.comp continuous_spatialProj4))))

lemma closure_diamondStar4_subset (η : ℝ) :
    closure (diamondStar4 η) ⊆
      {y : Vec4 | -3 * η + 2 * ‖spatialProj4 y‖ ≤ y 0 ∧ y 0 ≤ η / 6 - 2 * ‖spatialProj4 y‖} := by
  have hclosed : IsClosed
      {y : Vec4 | -3 * η + 2 * ‖spatialProj4 y‖ ≤ y 0 ∧ y 0 ≤ η / 6 - 2 * ‖spatialProj4 y‖} :=
    (isClosed_le (continuous_const.add (continuous_const.mul
        (continuous_norm.comp continuous_spatialProj4)))
      contDiff_coord0_vec4.continuous).inter
    (isClosed_le contDiff_coord0_vec4.continuous
      (continuous_const.sub (continuous_const.mul
        (continuous_norm.comp continuous_spatialProj4))))
  exact hclosed.closure_subset_iff.mpr fun _ hy => ⟨hy.1.le, hy.2.le⟩

lemma isCompact_closure_diamondStar4 {η : ℝ} (hη : 0 < η) :
    IsCompact (closure (diamondStar4 η)) := by
  refine (isCompact_closedBall (0 : Vec4) (4 * η)).of_isClosed_subset isClosed_closure ?_
  intro y hy
  obtain ⟨hlo, hhi⟩ := closure_diamondStar4_subset η hy
  have hz_le : ‖spatialProj4 y‖ ≤ (19 / 24 : ℝ) * η := by linarith
  have hy0_abs : |y 0| ≤ 3 * η := by
    rw [abs_le]
    exact ⟨by linarith [norm_nonneg (spatialProj4 y)], by linarith [norm_nonneg (spatialProj4 y)]⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq := norm_sq_vec4_split y
  have h1 : (y 0) ^ 2 ≤ (3 * η) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy0_abs 2
  have h2 : ‖spatialProj4 y‖ ^ 2 ≤ η ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hz_le.trans (by linarith)) 2
  have h3 : ‖y‖ ^ 2 ≤ (4 * η) ^ 2 := by nlinarith
  nlinarith [norm_nonneg y, hη, h3]

set_option maxHeartbeats 800000 in
/-- Compact hybrid separator `K_sep ⊆ W = {q ∈ U_box | G.c_al (ι q) ∈ diamondStar4 (0.99 η)}`
that separates every smooth `g`-future-timelike curve in `U_box` starting below
`y₀ = -y_+ + (5 / 6) ‖z‖` and ending at `G.x_stem (-s₀)` (`0 < s₀ < y_-`). -/
lemma exists_compact_hybrid_separator4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext) :
    let η : ℝ := G.r_sp / 4
    let y_plus : ℝ := η / 64
    let y_minus : ℝ := y_plus / 4
    let U_box : Set M := boxBoundaryOverlap4 C h_ext G
    let W : Set M := {q ∈ U_box | G.c_al (ι q) ∈ diamondStar4 ((99 / 100 : ℝ) * η)}
    ∃ K_sep : Set M,
      IsCompact K_sep ∧
      K_sep ⊆ W ∧
      ∀ {σ : ℝ → M} (_hσ_sm : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ σ),
        (∀ u ∈ Set.Icc (0 : ℝ) 1,
          σ u ∈ U_box ∧
          g.form (σ u) (curveVelocity (I := I₄) σ u) (curveVelocity (I := I₄) σ u) < 0 ∧
          g.form (σ u) (T.field (σ u)) (curveVelocity (I := I₄) σ u) < 0) →
        (G.c_al (ι (σ 0))) 0 < -y_plus + (5 / 6 : ℝ) * ‖spatialProj4 (G.c_al (ι (σ 0)))‖ →
        (∃ s₀ ∈ Set.Ioo 0 y_minus, σ 1 = G.x_stem (-s₀)) →
        ∃ u_hit ∈ Set.Icc (0 : ℝ) 1, σ u_hit ∈ K_sep := by
  intro η y_plus y_minus U_box W
  have hη_pos : 0 < η := by dsimp [η]; linarith [G.hr_sp_pos]
  have hyp_pos : 0 < y_plus := by dsimp [y_plus]; positivity
  have hym_pos : 0 < y_minus := by dsimp [y_minus]; positivity
  have hyp_lt_h₀ : y_plus < G.h₀ / 1000 := by
    dsimp [y_plus, η]; rw [G.hr_sp_def]; linarith [G.hh₀_pos]
  let D_hyb : Set M :=
    {q ∈ U_box |
      -y_plus + (5 / 6 : ℝ) * ‖spatialProj4 (G.c_al (ι q))‖ < (G.c_al (ι q)) 0 ∧
      ∃ s ∈ Set.Ioo 0 y_plus, localChrono4 g T U_box q (G.x_stem (-s))}
  let I_plus_ym : Set M := localIPlus4 g T U_box (G.x_stem (-y_minus))
  have hI_open : IsOpen I_plus_ym :=
    isOpen_localIPlus4_of_subset_openBox G.B (isOpen_boxBoundaryOverlap4 C h_ext G)
      (fun _ hq => hq.1) (G.x_stem (-y_minus))
  let A_sep : Set M := D_hyb \ I_plus_ym
  let K_sep : Set M := closure A_sep
  obtain ⟨τ_max, hτ_max_pos, hτ_max_lt, hτ_max_prop⟩ := exists_underGraph_tau_max4 C h_ext G
  have hD_hyb_props : ∀ q ∈ D_hyb,
      -y_plus < (G.c_al (ι q)) 0 ∧
      (G.c_al (ι q)) 0 < -(5 / 6 : ℝ) * ‖spatialProj4 (G.c_al (ι q))‖ ∧
      ‖spatialProj4 (G.c_al (ι q))‖ < (3 / 5 : ℝ) * y_plus ∧
      (G.c_al (ι q)) 0 < G.f (spatialProj4 (G.c_al (ι q))) ∧
      (C.chart q) 0 ≤ τ_max ∧
      ‖spatialProj4 (C.chart q) - G.x_star‖ ≤ 9 * G.B.R_star / 16 := by
    intro q ⟨hq_U, hq_cone_lo, s, hs_mem, hq_ch⟩
    obtain ⟨hy_lt, hsl⟩ := localChrono4_cone_bound_in_Ubox4 C h_ext G hq_ch
    have hstem_c : G.c_al (ι (G.x_stem (-s))) = joinTimeSpatial4 (-s) 0 :=
      (G.hstem_inner (-s) ⟨by linarith [hs_mem.2, hyp_lt_h₀, G.hh₀_pos],
        by linarith [hs_mem.1]⟩).2.2.1
    rw [hstem_c, joinTimeSpatial4_zero] at hy_lt
    rw [hstem_c, joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4, zero_sub, norm_neg] at hsl
    have hy_lo : -y_plus < (G.c_al (ι q)) 0 :=
      lt_of_le_of_lt (by linarith [norm_nonneg (spatialProj4 (G.c_al (ι q)))]) hq_cone_lo
    have hy_hi : (G.c_al (ι q)) 0 < -(5 / 6 : ℝ) * ‖spatialProj4 (G.c_al (ι q))‖ := by
      linarith [hs_mem.1, hsl]
    have hz_hi : ‖spatialProj4 (G.c_al (ι q))‖ < (3 / 5 : ℝ) * y_plus := by
      linarith [hq_cone_lo, hy_hi]
    have h_under_q : (G.c_al (ι q)) 0 < G.f (spatialProj4 (G.c_al (ι q))) := by
      have hchain_under : ∀ {p₁ p₂ : M},
          localChrono4 g T U_box p₁ p₂ →
          -y_plus < (G.c_al (ι p₁)) 0 →
          (G.c_al (ι p₂)) 0 < 0 →
          ‖spatialProj4 (G.c_al (ι p₂))‖ = 0 →
          (G.c_al (ι p₂)) 0 < G.f (spatialProj4 (G.c_al (ι p₂))) →
          (G.c_al (ι p₁)) 0 < G.f (spatialProj4 (G.c_al (ι p₁))) := by
        intro p₁ p₂ hch hp₁_lo _hp₂_neg hp₂_z0 hp₂_under
        refine Relation.TransGen.head_induction_on hch ?_ ?_ hp₁_lo
        · intro a ⟨β, hβ_sm, h0, h1, hprop⟩ ha_lo
          have h_at0 := under_graph_of_continuous_path4 C h_ext G zero_le_one
            hβ_sm.continuous.continuousOn
            (fun t ht => (hprop t ht).1.2.1)
            (fun t ht => ?_)
            ⟨zero_le_one, le_rfl⟩ (by rw [h1]; exact hp₂_under) 0 ⟨le_rfl, zero_le_one⟩
          · rwa [h0] at h_at0
          · rw [Metric.mem_closedBall, dist_zero_right]
            rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
            · rw [h1, hp₂_z0]; exact G.hr_sp_pos.le
            · have hseg_t := smoothTimelikeSeg4_subsegment hβ_sm hprop ht.1 ht_lt1 le_rfl
              obtain ⟨_, hsl_t⟩ := seg_cone_bound_in_Ubox4 C h_ext G hseg_t
              have hy_ge_0 : (G.c_al (ι a)) 0 ≤ (G.c_al (ι (β t))) 0 := by
                rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
                · rw [h0]
                · have hs0 := smoothTimelikeSeg4_subsegment hβ_sm hprop le_rfl ht_pos ht.2
                  rw [← h0]; exact (seg_cone_bound_in_Ubox4 C h_ext G hs0).1.le
              rw [h1] at hsl_t
              have hz_le : ‖spatialProj4 (G.c_al (ι (β t)))‖ ≤
                  ‖spatialProj4 (G.c_al (ι p₂)) - spatialProj4 (G.c_al (ι (β t)))‖ +
                    ‖spatialProj4 (G.c_al (ι p₂))‖ := by
                have heq : spatialProj4 (G.c_al (ι (β t))) =
                    -(spatialProj4 (G.c_al (ι p₂)) - spatialProj4 (G.c_al (ι (β t)))) +
                      spatialProj4 (G.c_al (ι p₂)) := by abel
                (conv_lhs => rw [heq]); rw [← norm_neg (spatialProj4 (G.c_al (ι p₂)) - _)]
                exact norm_add_le _ _
              rw [hp₂_z0, add_zero] at hz_le
              have hp₂_lt0 : (G.c_al (ι p₂)) 0 < 0 := by
                have hfb := (abs_le.mp (G.hf_bound (spatialProj4 (G.c_al (ι p₂)))
                  (by rw [Metric.mem_closedBall, dist_zero_right, hp₂_z0]; exact G.hr_sp_pos.le))).2
                rw [hp₂_z0, mul_zero] at hfb
                linarith [hp₂_under]
              have : (6 / 5 : ℝ) * y_plus ≤ G.r_sp := by dsimp [y_plus, η]; linarith [G.hr_sp_pos]
              linarith
        · intro a b ⟨β, hβ_sm, h0, h1, hprop⟩ hbc ih ha_lo
          have hab_seg : SmoothTimelikeSeg4 g T U_box a b := ⟨β, hβ_sm, h0, h1, hprop⟩
          have hb_lo : -y_plus < (G.c_al (ι b)) 0 :=
            ha_lo.trans (seg_cone_bound_in_Ubox4 C h_ext G hab_seg).1
          have hb_under : (G.c_al (ι b)) 0 < G.f (spatialProj4 (G.c_al (ι b))) := ih hb_lo
          obtain ⟨hbc_lt, hbc_sl⟩ := localChrono4_cone_bound_in_Ubox4 C h_ext G hbc
          have hp₂_lt0 : (G.c_al (ι p₂)) 0 < 0 := by
            have hfb := (abs_le.mp (G.hf_bound (spatialProj4 (G.c_al (ι p₂)))
              (by rw [Metric.mem_closedBall, dist_zero_right, hp₂_z0]; exact G.hr_sp_pos.le))).2
            rw [hp₂_z0, mul_zero] at hfb
            linarith [hp₂_under]
          have h_at0 := under_graph_of_continuous_path4 C h_ext G zero_le_one
            hβ_sm.continuous.continuousOn
            (fun t ht => (hprop t ht).1.2.1)
            (fun t ht => ?_)
            ⟨zero_le_one, le_rfl⟩ (by rw [h1]; exact hb_under) 0 ⟨le_rfl, zero_le_one⟩
          · rwa [h0] at h_at0
          · rw [Metric.mem_closedBall, dist_zero_right]
            have hzb_le : ‖spatialProj4 (G.c_al (ι b))‖ ≤
                (6 / 5 : ℝ) * ((G.c_al (ι p₂)) 0 - (G.c_al (ι b)) 0) := by
              have htri : ‖spatialProj4 (G.c_al (ι b))‖ ≤
                  ‖spatialProj4 (G.c_al (ι p₂)) - spatialProj4 (G.c_al (ι b))‖ +
                    ‖spatialProj4 (G.c_al (ι p₂))‖ := by
                have heq : spatialProj4 (G.c_al (ι b)) =
                    -(spatialProj4 (G.c_al (ι p₂)) - spatialProj4 (G.c_al (ι b))) +
                      spatialProj4 (G.c_al (ι p₂)) := by abel
                (conv_lhs => rw [heq]); rw [← norm_neg (spatialProj4 (G.c_al (ι p₂)) - _)]
                exact norm_add_le _ _
              rw [hp₂_z0, add_zero] at htri
              exact htri.trans hbc_sl
            rcases eq_or_lt_of_le ht.2 with rfl | ht_lt1
            · rw [h1]
              have : (6 / 5 : ℝ) * y_plus ≤ G.r_sp := by dsimp [y_plus, η]; linarith [G.hr_sp_pos]
              linarith
            · have hseg_t := smoothTimelikeSeg4_subsegment hβ_sm hprop ht.1 ht_lt1 le_rfl
              obtain ⟨_, hsl_t⟩ := seg_cone_bound_in_Ubox4 C h_ext G hseg_t
              have hy_ge_a : (G.c_al (ι a)) 0 ≤ (G.c_al (ι (β t))) 0 := by
                rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
                · rw [h0]
                · have hs0 := smoothTimelikeSeg4_subsegment hβ_sm hprop le_rfl ht_pos ht.2
                  rw [← h0]; exact (seg_cone_bound_in_Ubox4 C h_ext G hs0).1.le
              rw [h1] at hsl_t
              have htri_t : ‖spatialProj4 (G.c_al (ι (β t)))‖ ≤
                  ‖spatialProj4 (G.c_al (ι b)) - spatialProj4 (G.c_al (ι (β t)))‖ +
                    ‖spatialProj4 (G.c_al (ι b))‖ := by
                have heq : spatialProj4 (G.c_al (ι (β t))) =
                    -(spatialProj4 (G.c_al (ι b)) - spatialProj4 (G.c_al (ι (β t)))) +
                      spatialProj4 (G.c_al (ι b)) := by abel
                (conv_lhs => rw [heq]); rw [← norm_neg (spatialProj4 (G.c_al (ι b)) - _)]
                exact norm_add_le _ _
              have : (6 / 5 : ℝ) * y_plus ≤ G.r_sp := by dsimp [y_plus, η]; linarith [G.hr_sp_pos]
              linarith
      apply hchain_under hq_ch hy_lo
      · rw [hstem_c, joinTimeSpatial4_zero]; linarith [hs_mem.1]
      · rw [hstem_c, spatialProj4_joinTimeSpatial4, norm_zero]
      · rw [hstem_c, joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4, G.hf_zero]
        linarith [hs_mem.1]
    have hz_rsp : spatialProj4 (G.c_al (ι q)) ∈ Metric.closedBall (0 : Vec3) G.r_sp := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have : (3 / 5 : ℝ) * y_plus ≤ G.r_sp := by dsimp [y_plus, η]; linarith [G.hr_sp_pos]
      linarith
    have hτ_le_max : (C.chart q) 0 ≤ τ_max :=
      (hτ_max_prop q hq_U.2.1 hz_rsp (by linarith [hy_lo, hyp_lt_h₀, G.hh₀_pos]) h_under_q).2
    have hch_box := localChrono4_mono (fun _ hr => hr.1) hq_ch
    obtain ⟨_, _, _, hdr_qs⟩ := localChrono4_collar_bounds4 G.B hch_box
    have hs_in := (G.hstem_inner (-s)
      ⟨by linarith [hs_mem.2, hyp_lt_h₀, G.hh₀_pos], by linarith [hs_mem.1]⟩).1
    have hXs_ball : ‖spatialProj4 (C.chart (G.x_stem (-s))) - G.x_star‖ < G.B.R_star / 2 := by
      have hm := hs_in.2.2
      rwa [Metric.mem_ball, dist_eq_norm] at hm
    have hdr_le16 : ‖spatialProj4 (C.chart (G.x_stem (-s))) - spatialProj4 (C.chart q)‖ ≤
        G.B.R_star / 16 := by
      have hrp_nn : 0 ≤ Real.rpow ((C.chart (G.x_stem (-s))) 0) G.B.δ₀ :=
        Real.rpow_nonneg hs_in.2.1.1.le _
      have hrp_le : Real.rpow ((C.chart q) 0) G.B.δ₀ ≤ Real.rpow G.B.T₁ G.B.δ₀ :=
        Real.rpow_le_rpow hq_U.1.2.1.1.le hq_U.1.2.1.2.le G.B.hδ₀_pos.le
      have hC_pos := div_pos (collarBox_C_speed_pos G.B) G.B.hδ₀_pos
      calc ‖spatialProj4 (C.chart (G.x_stem (-s))) - spatialProj4 (C.chart q)‖
          ≤ (G.B.C_speed / G.B.δ₀) * Real.rpow ((C.chart q) 0) G.B.δ₀ := by
            have := mul_nonneg hC_pos.le hrp_nn; nlinarith [hdr_qs]
        _ ≤ (G.B.C_speed / G.B.δ₀) * Real.rpow G.B.T₁ G.B.δ₀ :=
            mul_le_mul_of_nonneg_left hrp_le hC_pos.le
        _ ≤ G.B.R_star / 16 := G.B.hdrift_small
    have hX_916 : ‖spatialProj4 (C.chart q) - G.x_star‖ ≤ 9 * G.B.R_star / 16 := by
      have htri : ‖spatialProj4 (C.chart q) - G.x_star‖ ≤
          ‖spatialProj4 (C.chart (G.x_stem (-s))) - spatialProj4 (C.chart q)‖ +
            ‖spatialProj4 (C.chart (G.x_stem (-s))) - G.x_star‖ := by
        have heq : spatialProj4 (C.chart q) - G.x_star =
            -(spatialProj4 (C.chart (G.x_stem (-s))) - spatialProj4 (C.chart q)) +
              (spatialProj4 (C.chart (G.x_stem (-s))) - G.x_star) := by abel
        (conv_lhs => rw [heq]); rw [← norm_neg (spatialProj4 (C.chart (G.x_stem (-s))) - _)]
        exact norm_add_le _ _
      linarith
    exact ⟨hy_lo, hy_hi, hz_hi, h_under_q, hτ_le_max, hX_916⟩
  have hym_half_mem : -y_minus / 2 ∈ Set.Ico (-4 * G.h₀) 0 :=
    ⟨by dsimp [y_minus] at *; linarith [hyp_lt_h₀, G.hh₀_pos], by linarith [hym_pos]⟩
  have hseg_ym_half : SmoothTimelikeSeg4 g T U_box
      (G.x_stem (-y_minus)) (G.x_stem (-y_minus / 2)) :=
    stem_seg_in_Ubox4 C h_ext G
      (by dsimp [y_minus] at *; linarith [hyp_lt_h₀, G.hh₀_pos])
      (by linarith [hym_pos]) (by linarith [hym_pos])
  have hym_half_in_I : G.x_stem (-y_minus / 2) ∈ I_plus_ym :=
    Relation.TransGen.single hseg_ym_half
  let V_ym_good : Set M :=
    {q ∈ I_plus_ym ∩ U_box |
      -4 * G.h₀ < (G.c_al (ι q)) 0 ∧ ‖spatialProj4 (G.c_al (ι q))‖ < G.h₀}
  have hV_ym_open : IsOpen V_ym_good := by
    have h1 : IsOpen {q : M | ι q ∈ G.c_al.source ∧ -4 * G.h₀ < (G.c_al (ι q)) 0} :=
      (G.c_al.continuousOn.isOpen_inter_preimage G.c_al.open_source
        (isOpen_Ioi.preimage contDiff_coord0_vec4.continuous)).preimage
        h_ext.smooth_emb.continuous
    have h2 : IsOpen {q : M | ι q ∈ G.c_al.source ∧ ‖spatialProj4 (G.c_al (ι q))‖ < G.h₀} :=
      (G.c_al.continuousOn.isOpen_inter_preimage G.c_al.open_source
        (isOpen_Iio.preimage (continuous_norm.comp continuous_spatialProj4))).preimage
        h_ext.smooth_emb.continuous
    have heq : V_ym_good = (I_plus_ym ∩ U_box) ∩
        ({q : M | ι q ∈ G.c_al.source ∧ -4 * G.h₀ < (G.c_al (ι q)) 0} ∩
          {q : M | ι q ∈ G.c_al.source ∧ ‖spatialProj4 (G.c_al (ι q))‖ < G.h₀}) := by
      ext q; simp only [V_ym_good, Set.mem_inter_iff, Set.mem_ofPred]
      exact ⟨fun ⟨⟨hI, hU⟩, h0, hsp⟩ => ⟨⟨hI, hU⟩, ⟨hU.2.1, h0⟩, ⟨hU.2.1, hsp⟩⟩,
        fun ⟨⟨hI, hU⟩, ⟨_, h0⟩, ⟨_, hsp⟩⟩ => ⟨⟨hI, hU⟩, h0, hsp⟩⟩
    rw [heq]
    exact (hI_open.inter (isOpen_boxBoundaryOverlap4 C h_ext G)).inter (h1.inter h2)
  have hym_half_V : G.x_stem (-y_minus / 2) ∈ V_ym_good := by
    refine ⟨⟨hym_half_in_I, stem_mem_Ubox4 C h_ext G hym_half_mem⟩, ?_, ?_⟩
    · rw [(G.hstem_inner _ hym_half_mem).2.2.1, joinTimeSpatial4_zero]
      dsimp [y_minus] at *; linarith [hyp_lt_h₀, G.hh₀_pos]
    · rw [(G.hstem_inner _ hym_half_mem).2.2.1, spatialProj4_joinTimeSpatial4, norm_zero]
      exact G.hh₀_pos
  have hVy_open : IsOpen (C.chart.target ∩ (C.chart.symm ⁻¹' V_ym_good)) :=
    C.chart.continuousOn_symm.isOpen_inter_preimage C.chart.open_target hV_ym_open
  have hym_y_mem : C.chart (G.x_stem (-y_minus / 2)) ∈
      C.chart.target ∩ (C.chart.symm ⁻¹' V_ym_good) :=
    ⟨C.chart.map_source (G.hstem_inner _ hym_half_mem).1.1,
      by rw [Set.mem_preimage, C.chart.left_inv (G.hstem_inner _ hym_half_mem).1.1]; exact hym_half_V⟩
  obtain ⟨δ_ym, hδ_ym_pos, hδ_ym_ball⟩ := Metric.isOpen_iff.mp hVy_open _ hym_y_mem
  obtain ⟨_hτ_stem_cont, hτ_stem_anti, y_inv, hy_inv_cont, hy_inv_spec⟩ :=
    exists_stem_inv_of_tau4 C h_ext G
      (by dsimp [y_minus] at *; linarith [hyp_lt_h₀, G.hh₀_pos] : -7 * G.h₀ / 2 ≤ -y_minus / 2)
      (by linarith [hym_pos])
  let τ_ym_half : ℝ := (C.chart (G.x_stem (-y_minus / 2))) 0
  have hτ_ym_half_pos : 0 < τ_ym_half := (G.hstem_inner _ hym_half_mem).1.2.1.1
  let η_cap : ℝ :=
    min (collarGronwallEtaAllow4 G.B)
      (G.B.C_M * Real.exp (-2 * collarGronwallPhi4 G.B G.B.T₁) * (δ_ym / 2))
  have hη_cap_pos : 0 < η_cap :=
    lt_min (collarGronwallEtaAllow4_pos G.B)
      (mul_pos (mul_pos G.B.hC_M_pos (Real.exp_pos _)) (half_pos hδ_ym_pos))
  let C_env : ℝ :=
    3 * G.B.C_M * (1 + 2 / G.B.δ₀) * (G.B.C_speed / G.B.δ₀)
  have hC_env_pos : 0 < C_env := by
    dsimp [C_env]
    have hCM := G.B.hC_M_pos
    have hC_sp := collarBox_C_speed_pos G.B
    have hδ_pos := G.B.hδ₀_pos
    positivity
  have h_inv_t : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hrp_t : Tendsto (fun n : ℕ => C_env * Real.rpow (1 / ((n : ℝ) + 1)) (G.B.δ₀ / 2))
      atTop (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 (G.B.δ₀ / 2)
      (Or.inr (half_pos G.B.hδ₀_pos).le)).tendsto.comp h_inv_t
    rw [Real.zero_rpow (half_pos G.B.hδ₀_pos).ne'] at ht
    have h1 : Tendsto (fun n : ℕ => Real.rpow (1 / ((n : ℝ) + 1)) (G.B.δ₀ / 2)) atTop (𝓝 0) :=
      ht.congr fun _ => rfl
    have h2 := h1.const_mul C_env
    rwa [mul_zero] at h2
  have hev_fl : ∀ᶠ n : ℕ in atTop,
      1 / ((n : ℝ) + 1) < min (τ_ym_half / 2) (G.B.T₁ / 2) ∧
      C_env * Real.rpow (1 / ((n : ℝ) + 1)) (G.B.δ₀ / 2) < η_cap :=
    (h_inv_t.eventually (isOpen_Iio.mem_nhds
      (lt_min (half_pos hτ_ym_half_pos) (half_pos G.B.hT₁_pos)))).and
      (hrp_t.eventually (isOpen_Iio.mem_nhds hη_cap_pos))
  obtain ⟨n_fl, hn_fl_lt, hn_fl_cap⟩ := hev_fl.exists
  let τ_floor : ℝ := 1 / ((n_fl : ℝ) + 1)
  have hτ_floor_pos : 0 < τ_floor := by dsimp [τ_floor]; positivity
  have hτ_floor_lt_ym : τ_floor < τ_ym_half / 2 := hn_fl_lt.trans_le (min_le_left _ _)
  have hτ_floor_lt_T1 : τ_floor < G.B.T₁ / 2 := hn_fl_lt.trans_le (min_le_right _ _)
  have hlow_in_I : ∀ q ∈ D_hyb, (C.chart q) 0 ≤ τ_floor → q ∈ I_plus_ym := by
    intro q hq_D hτ_q_le
    rcases hq_D with ⟨hq_U, hq_cone, s, hs_mem, hq_ch⟩
    have hτ_s_lt : (C.chart (G.x_stem (-s))) 0 < (C.chart q) 0 :=
      (localChrono4_collar_bounds4 G.B (localChrono4_mono (fun _ hr => hr.1) hq_ch)).2.2.1
    have h_neg_s_gt : -y_minus / 2 < -s := by
      by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with heq_s | hlt_s
      · rw [heq_s] at hτ_s_lt
        linarith [hτ_q_le, hτ_floor_lt_ym, hτ_ym_half_pos]
      · have hseg_s := stem_seg_in_Ubox4 C h_ext G (a := -s) (b := -y_minus / 2)
          (by linarith [hs_mem.2, hyp_lt_h₀, G.hh₀_pos]) hlt_s (by linarith [hym_pos])
        have hτ_gt := (localChrono4_collar_bounds4 G.B
          (localChrono4_mono (fun _ hr => hr.1) (Relation.TransGen.single hseg_s))).2.2.1
        linarith [hτ_s_lt, hτ_q_le, hτ_floor_lt_ym, hτ_ym_half_pos]
    obtain ⟨β_s, hβ_s_sm, hβ_s_eq, hβ_s_rad, hβ_s_prop⟩ :=
      exists_stem_curve_on_unit4 C h_ext G
        (by dsimp [y_minus] at *; linarith [hyp_lt_h₀, G.hh₀_pos] : -7 * G.h₀ / 2 ≤ -y_minus / 2)
        h_neg_s_gt (by linarith [hs_mem.1])
    obtain ⟨G_pt, hG_pt_fam⟩ := exists_upward_gronwall_shift_family4 G.B hβ_s_sm
      (fun u hu => (hβ_s_prop u hu).1.1) hβ_s_rad
      (fun u hu => ⟨(hβ_s_prop u hu).2.1, (hβ_s_prop u hu).2.2⟩)
    let L_stem : ℝ := -s - (-y_minus / 2)
    have hL_stem_pos : 0 < L_stem := sub_pos.mpr h_neg_s_gt
    let u_of_tau : ℝ → ℝ := fun τ => (y_inv τ - (-y_minus / 2)) / L_stem
    let τ_s : ℝ := (C.chart (G.x_stem (-s))) 0
    have hτ_s_pos : 0 < τ_s :=
      (G.hstem_inner (-s) ⟨by linarith [hs_mem.2, hyp_lt_h₀, G.hh₀_pos],
        by linarith [hs_mem.1]⟩).1.2.1.1
    have hu_of_tau_props : ∀ τ ∈ Set.Icc τ_s τ_floor,
        u_of_tau τ ∈ Set.Ioc (0 : ℝ) 1 ∧
        β_s (u_of_tau τ) = G.x_stem (y_inv τ) ∧
        (C.chart (β_s (u_of_tau τ))) 0 = τ := by
      intro τ ⟨hτ_lo, hτ_hi⟩
      have hτ_Ioc : τ ∈ Set.Ioc 0 τ_ym_half :=
        ⟨lt_of_lt_of_le hτ_s_pos hτ_lo, hτ_hi.trans (by linarith [hτ_floor_lt_ym, hτ_ym_half_pos])⟩
      obtain ⟨hy_mem, hy_eq, hy_uniq⟩ := hy_inv_spec τ hτ_Ioc
      have hy_gt_lo : -y_minus / 2 < y_inv τ := by
        rcases eq_or_lt_of_le hy_mem.1 with heq_lo | hgt
        · exfalso
          have : τ = τ_ym_half := by rw [← hy_eq, ← heq_lo]
          linarith [hτ_hi, hτ_floor_lt_ym, hτ_ym_half_pos]
        · exact hgt
      have hy_le_s : y_inv τ ≤ -s := by
        by_contra hgt; push Not at hgt
        have hlt_τ : (C.chart (G.x_stem (y_inv τ))) 0 < τ_s :=
          hτ_stem_anti ⟨h_neg_s_gt.le, by linarith [hs_mem.1]⟩ hy_mem hgt
        linarith [hy_eq, hτ_lo]
      have hu_pos : 0 < u_of_tau τ := div_pos (sub_pos.mpr hy_gt_lo) hL_stem_pos
      have hu_le1 : u_of_tau τ ≤ 1 :=
        (div_le_one hL_stem_pos).mpr (by dsimp [L_stem]; linarith)
      have hβ_eq : β_s (u_of_tau τ) = G.x_stem (y_inv τ) := by
        rw [hβ_s_eq _ ⟨hu_pos.le, hu_le1⟩]
        congr 1; dsimp [u_of_tau, L_stem]
        rw [div_mul_cancel₀ _ hL_stem_pos.ne']; ring
      exact ⟨⟨hu_pos, hu_le1⟩, hβ_eq, by rw [hβ_eq]; exact hy_eq⟩
    have hind : ∀ {p₁ p₂ : M},
        localChrono4 g T U_box p₁ p₂ →
        p₂ = G.x_stem (-s) →
        (C.chart p₁) 0 ≤ τ_floor →
        -y_plus < (G.c_al (ι p₁)) 0 →
        (∀ v ∈ Set.Icc (0 : ℝ) 1,
          G_pt (u_of_tau ((C.chart p₁) 0)) (spatialProj4 (C.chart p₁)) v ∈ U_box) ∧
        p₁ ∈ I_plus_ym := by
      intro p₁ p₂ hch hp₂_eq
      have hstep_lift : ∀ {a b : M},
          SmoothTimelikeSeg4 g T U_box a b →
          τ_s ≤ (C.chart b) 0 →
          ‖spatialProj4 (C.chart (G.x_stem (-s))) - spatialProj4 (C.chart b)‖ ≤
            (G.B.C_speed / G.B.δ₀) *
              (Real.rpow ((C.chart b) 0) G.B.δ₀ - Real.rpow τ_s G.B.δ₀) →
          (G.c_al (ι b)) 0 ≤ -s →
          (∀ v ∈ Set.Icc (0 : ℝ) 1,
            G_pt (u_of_tau ((C.chart b) 0)) (spatialProj4 (C.chart b)) v ∈ U_box) →
          (C.chart a) 0 ≤ τ_floor →
          -y_plus < (G.c_al (ι a)) 0 →
          (∀ v ∈ Set.Icc (0 : ℝ) 1,
            G_pt (u_of_tau ((C.chart a) 0)) (spatialProj4 (C.chart a)) v ∈ U_box) ∧
          a ∈ I_plus_ym := by
        intro a b ⟨γ_ab, hγ_sm, hγ0, hγ1, hγ_prop⟩ hτ_b_lo hdr_b hy_b_hi hG_b hτ_a_hi hy_a_lo
        let τ_r : ℝ → ℝ := fun r => (C.chart (γ_ab r)) 0
        let X_r : ℝ → Vec3 := fun r => spatialProj4 (C.chart (γ_ab r))
        let u_cut : ℝ → ℝ := fun r => u_of_tau (τ_r r)
        have hγ_collar : ∀ r ∈ Set.Icc (0 : ℝ) 1,
            τ_r r ∈ Set.Icc τ_s τ_floor ∧
            ‖X_r r - spatialProj4 (C.chart (β_s (u_cut r)))‖ ≤
              3 * (G.B.C_speed / G.B.δ₀) * Real.rpow (τ_r r) G.B.δ₀ ∧
            -y_plus < (G.c_al (ι (γ_ab r))) 0 ∧
            (G.c_al (ι (γ_ab r))) 0 ≤ -s := by
          intro r hr
          have hstep0 := collarBox_curve_step_bounds4 G.B hγ_sm hr.1
            (fun t ht => (hγ_prop t ⟨ht.1, ht.2.trans hr.2⟩).1.1.1)
            (fun t ht => ⟨(hγ_prop t ⟨ht.1, ht.2.trans hr.2⟩).1.1.2.1.1,
              (hγ_prop t ⟨ht.1, ht.2.trans hr.2⟩).1.1.2.1.2.le⟩)
            (fun t ht => Metric.ball_subset_closedBall (Metric.ball_subset_ball
              (by linarith [G.B.hR_pos]) (hγ_prop t ⟨ht.1, ht.2.trans hr.2⟩).1.1.2.2))
            (fun t ht => ⟨(hγ_prop t ⟨ht.1, ht.2.trans hr.2⟩).2.1,
              (hγ_prop t ⟨ht.1, ht.2.trans hr.2⟩).2.2⟩)
          have hstep1 := collarBox_curve_step_bounds4 G.B hγ_sm hr.2
            (fun t ht => (hγ_prop t ⟨hr.1.trans ht.1, ht.2⟩).1.1.1)
            (fun t ht => ⟨(hγ_prop t ⟨hr.1.trans ht.1, ht.2⟩).1.1.2.1.1,
              (hγ_prop t ⟨hr.1.trans ht.1, ht.2⟩).1.1.2.1.2.le⟩)
            (fun t ht => Metric.ball_subset_closedBall (Metric.ball_subset_ball
              (by linarith [G.B.hR_pos]) (hγ_prop t ⟨hr.1.trans ht.1, ht.2⟩).1.1.2.2))
            (fun t ht => ⟨(hγ_prop t ⟨hr.1.trans ht.1, ht.2⟩).2.1,
              (hγ_prop t ⟨hr.1.trans ht.1, ht.2⟩).2.2⟩)
          have hτ_mem : τ_r r ∈ Set.Icc τ_s τ_floor :=
            ⟨hτ_b_lo.trans (hγ1 ▸ hstep1.1), (hγ0 ▸ hstep0.1) |> fun _ =>
              hstep0.1.trans (by dsimp [τ_r]; rw [hγ0]; exact hτ_a_hi)⟩
          obtain ⟨_, hβ_eq_r, hτ_β_r⟩ := hu_of_tau_props (τ_r r) hτ_mem
          have hdr_s_star := stem_collar_drift_to_star4 C h_ext G (y₀ := -s)
            (by linarith [hs_mem.2, hyp_lt_h₀, G.hh₀_pos]) (by linarith [hs_mem.1])
          have hy_inv_mem := (hy_inv_spec (τ_r r)
            ⟨lt_of_lt_of_le hτ_s_pos hτ_mem.1,
              hτ_mem.2.trans (by linarith [hτ_floor_lt_ym, hτ_ym_half_pos])⟩).1
          have hdr_yinv_star := stem_collar_drift_to_star4 C h_ext G (y₀ := y_inv (τ_r r))
            (by dsimp [y_minus] at *; linarith [hy_inv_mem.1, hyp_lt_h₀, G.hh₀_pos]) hy_inv_mem.2
          rw [← hβ_eq_r, hτ_β_r] at hdr_yinv_star
          have hdr_r_b : ‖spatialProj4 (C.chart b) - X_r r‖ ≤
              (G.B.C_speed / G.B.δ₀) * (Real.rpow (τ_r r) G.B.δ₀ - Real.rpow ((C.chart b) 0) G.B.δ₀) := by
            simpa [X_r, τ_r, hγ1] using hstep1.2.2
          have htri1 : ‖X_r r - G.x_star‖ ≤
              ‖spatialProj4 (C.chart b) - X_r r‖ +
                ‖spatialProj4 (C.chart (G.x_stem (-s))) - spatialProj4 (C.chart b)‖ +
                ‖G.x_star - spatialProj4 (C.chart (G.x_stem (-s)))‖ := by
            have heq : X_r r - G.x_star =
                -(spatialProj4 (C.chart b) - X_r r) -
                  (spatialProj4 (C.chart (G.x_stem (-s))) - spatialProj4 (C.chart b)) -
                  (G.x_star - spatialProj4 (C.chart (G.x_stem (-s)))) := by abel
            rw [heq, sub_eq_add_neg, sub_eq_add_neg]
            have h1 := norm_add_le (-(spatialProj4 (C.chart b) - X_r r) +
              -(spatialProj4 (C.chart (G.x_stem (-s))) - spatialProj4 (C.chart b)))
              (-(G.x_star - spatialProj4 (C.chart (G.x_stem (-s)))))
            have h2 := norm_add_le (-(spatialProj4 (C.chart b) - X_r r))
              (-(spatialProj4 (C.chart (G.x_stem (-s))) - spatialProj4 (C.chart b)))
            simp only [norm_neg] at h1 h2
            linarith
          have htri2 : ‖X_r r - spatialProj4 (C.chart (β_s (u_cut r)))‖ ≤
              ‖X_r r - G.x_star‖ + ‖G.x_star - spatialProj4 (C.chart (β_s (u_cut r)))‖ := by
            have heq : X_r r - spatialProj4 (C.chart (β_s (u_cut r))) =
                (X_r r - G.x_star) + (G.x_star - spatialProj4 (C.chart (β_s (u_cut r)))) := by abel
            rw [heq]; exact norm_add_le _ _
          have hC_nn : 0 ≤ (G.B.C_speed / G.B.δ₀) * Real.rpow (τ_r r) G.B.δ₀ :=
            mul_nonneg (div_pos (collarBox_C_speed_pos G.B) G.B.hδ₀_pos).le
              (Real.rpow_nonneg (lt_of_lt_of_le hτ_s_pos hτ_mem.1).le _)
          have hX_diff : ‖X_r r - spatialProj4 (C.chart (β_s (u_cut r)))‖ ≤
              3 * (G.B.C_speed / G.B.δ₀) * Real.rpow (τ_r r) G.B.δ₀ := by
            dsimp only [τ_s, u_cut] at *
            simp only [real_rpow_eq_pow] at hdr_r_b hdr_b hdr_s_star hdr_yinv_star hC_nn ⊢
            linarith [htri1, htri2, hdr_r_b, hdr_b, hdr_s_star, hdr_yinv_star, hC_nn]
          have hy_r_lo : -y_plus < (G.c_al (ι (γ_ab r))) 0 := by
            rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
            · rwa [hγ0]
            · have hs0 := smoothTimelikeSeg4_subsegment hγ_sm hγ_prop le_rfl hr_pos hr.2
              have hlt := (seg_cone_bound_in_Ubox4 C h_ext G hs0).1
              rw [hγ0] at hlt; exact hy_a_lo.trans hlt
          have hy_r_hi : (G.c_al (ι (γ_ab r))) 0 ≤ -s := by
            rcases eq_or_lt_of_le hr.2 with rfl | hr_lt1
            · rwa [hγ1]
            · have hs1 := smoothTimelikeSeg4_subsegment hγ_sm hγ_prop hr.1 hr_lt1 le_rfl
              have hlt := (seg_cone_bound_in_Ubox4 C h_ext G hs1).1
              rw [hγ1] at hlt; exact hlt.le.trans hy_b_hi
          exact ⟨hτ_mem, hX_diff, hy_r_lo, hy_r_hi⟩
        have hchart_γ_cont : ContinuousOn (fun r : ℝ => C.chart (γ_ab r)) (Set.Icc (0 : ℝ) 1) :=
          C.chart.continuousOn.comp hγ_sm.continuous.continuousOn
            fun r hr => (hγ_prop r hr).1.1.1
        have hτ_r_cont : ContinuousOn τ_r (Set.Icc (0 : ℝ) 1) :=
          (coordCLM4 0).continuous.comp_continuousOn hchart_γ_cont
        have hX_r_cont : ContinuousOn X_r (Set.Icc (0 : ℝ) 1) :=
          continuous_spatialProj4.comp_continuousOn hchart_γ_cont
        have hu_cut_cont : ContinuousOn u_cut (Set.Icc (0 : ℝ) 1) := by
          have hy_c : ContinuousOn (fun r => y_inv (τ_r r)) (Set.Icc (0 : ℝ) 1) :=
            hy_inv_cont.comp hτ_r_cont fun r hr =>
              ⟨lt_of_lt_of_le hτ_s_pos (hγ_collar r hr).1.1,
                (hγ_collar r hr).1.2.trans (by linarith [hτ_floor_lt_ym, hτ_ym_half_pos])⟩
          exact (hy_c.sub continuousOn_const).div_const L_stem
        have hη_r_small : ∀ r ∈ Set.Icc (0 : ℝ) 1,
            collarLogWeight4 G.B ((C.chart (β_s (u_cut r))) 0) *
              ‖X_r r - spatialProj4 (C.chart (β_s (u_cut r)))‖ ≤ η_cap := by
          intro r hr
          obtain ⟨hτ_mem, hX_diff, _, _⟩ := hγ_collar r hr
          obtain ⟨_, _, hτ_β_eq⟩ := hu_of_tau_props (τ_r r) hτ_mem
          rw [hτ_β_eq]
          have hτ_pos_r : 0 < τ_r r := lt_of_lt_of_le hτ_s_pos hτ_mem.1
          have hτ_le1_r : τ_r r ≤ 1 :=
            (hτ_mem.2.trans hτ_floor_lt_T1.le).trans
              (( by linarith [G.B.hT₁_pos] : G.B.T₁ / 2 ≤ G.B.T₁).trans
                (G.B.hT₁_le_quarter.trans (by norm_num)))
          rw [collarLogWeight4_eq_abs G.B hτ_pos_r hτ_le1_r]
          have hlog_rp := log_rpow_small_bound G.B.hδ₀_pos hτ_pos_r hτ_le1_r
          have hrp_mono : Real.rpow (τ_r r) (G.B.δ₀ / 2) ≤ Real.rpow τ_floor (G.B.δ₀ / 2) :=
            Real.rpow_le_rpow hτ_pos_r.le hτ_mem.2 (half_pos G.B.hδ₀_pos).le
          calc (G.B.C_M * (1 + |Real.log (τ_r r)|)) *
                ‖X_r r - spatialProj4 (C.chart (β_s (u_cut r)))‖
              ≤ (G.B.C_M * (1 + |Real.log (τ_r r)|)) *
                  (3 * (G.B.C_speed / G.B.δ₀) * Real.rpow (τ_r r) G.B.δ₀) :=
                mul_le_mul_of_nonneg_left hX_diff
                  (mul_nonneg G.B.hC_M_pos.le (by positivity))
            _ = 3 * G.B.C_M * (G.B.C_speed / G.B.δ₀) *
                  ((1 + |Real.log (τ_r r)|) * Real.rpow (τ_r r) G.B.δ₀) := by ring
            _ ≤ 3 * G.B.C_M * (G.B.C_speed / G.B.δ₀) *
                  ((1 + 2 / G.B.δ₀) * Real.rpow (τ_r r) (G.B.δ₀ / 2)) :=
                mul_le_mul_of_nonneg_left hlog_rp
                  (mul_nonneg (mul_nonneg (by norm_num) G.B.hC_M_pos.le)
                    (div_pos (collarBox_C_speed_pos G.B) G.B.hδ₀_pos).le)
            _ = C_env * Real.rpow (τ_r r) (G.B.δ₀ / 2) := by dsimp [C_env]; ring
            _ ≤ C_env * Real.rpow τ_floor (G.B.δ₀ / 2) :=
                mul_le_mul_of_nonneg_left hrp_mono hC_env_pos.le
            _ ≤ η_cap := hn_fl_cap.le
        obtain ⟨Γ, hΓ_Gpt, hΓ_cont, hΓ_sm, hΓ_causal, hΓ_top, _, hΓ_prox⟩ :=
          hG_pt_fam zero_le_one hδ_ym_pos hu_cut_cont
            (fun r hr => (hu_of_tau_props (τ_r r) (hγ_collar r hr).1).1)
            hX_r_cont hη_r_small
        have hΓ_in_U : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, Γ r v ∈ U_box := by
          refine gronwall_family_stays_in_Ubox4 C h_ext G zero_le_one
            hΓ_cont hΓ_sm hΓ_causal ?_ ?_ ?_
          · -- At r = 1: Γ 1 v = G_pt (u_of_tau (τ b)) (X b) v ∈ U_box by hG_b
            intro v hv
            rw [hΓ_Gpt 1 ⟨zero_le_one, le_rfl⟩ v hv]
            dsimp [u_cut, τ_r, X_r]; rw [hγ1]
            exact hG_b v hv
          · -- At v = 0: Γ r 0 is within δ_ym of G.x_stem (-y_minus / 2) in C.chart, so in V_ym_good!
            intro r hr
            have hpr0 := hΓ_prox r hr 0 ⟨le_rfl, zero_le_one⟩
            rw [zero_mul, hβ_s_eq 0 ⟨le_rfl, zero_le_one⟩] at hpr0
            simp only [zero_mul, add_zero] at hpr0
            have hmem_ball : C.chart (Γ r 0) ∈
                Metric.ball (C.chart (G.x_stem (-y_minus / 2))) δ_ym := by
              rw [Metric.mem_ball, dist_eq_norm]; exact hpr0.2
            have hV0 := (hδ_ym_ball hmem_ball).2
            rw [Set.mem_preimage, C.chart.left_inv (hΓ_causal r hr 0 ⟨le_rfl, zero_le_one⟩).1.1] at hV0
            exact ⟨hV0.1.2, hV0.2.1, hV0.2.2.le⟩
          · -- At v = 1: Γ r 1 = γ_ab r ∈ U_box with y_0 ≤ -s < G.h₀
            intro r hr
            have htop_r := hΓ_top r hr
            rw [(hu_of_tau_props (τ_r r) (hγ_collar r hr).1).2.2] at htop_r
            have hjs_r : joinTimeSpatial4 (τ_r r) (X_r r) = C.chart (γ_ab r) :=
              joinTimeSpatial4_spatialProj4 _
            rw [hjs_r] at htop_r
            have hΓ1_eq : Γ r 1 = γ_ab r := by
              have h1 := congrArg C.chart.symm htop_r
              rw [C.chart.left_inv (hΓ_causal r hr 1 ⟨zero_le_one, le_rfl⟩).1.1,
                C.chart.left_inv (hγ_prop r hr).1.1.1] at h1
              exact h1
            rw [hΓ1_eq]
            exact ⟨(hγ_prop r hr).1, (hγ_collar r hr).2.2.2.trans (by linarith [hs_mem.1, G.hh₀_pos])⟩
        have hG_a : ∀ v ∈ Set.Icc (0 : ℝ) 1,
            G_pt (u_of_tau ((C.chart a) 0)) (spatialProj4 (C.chart a)) v ∈ U_box := by
          intro v hv
          have h0 := hΓ_in_U 0 ⟨le_rfl, zero_le_one⟩ v hv
          rw [hΓ_Gpt 0 ⟨le_rfl, zero_le_one⟩ v hv] at h0
          simpa [u_cut, τ_r, X_r, hγ0] using h0
        have hpr00 := hΓ_prox 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
        rw [zero_mul, hβ_s_eq 0 ⟨le_rfl, zero_le_one⟩] at hpr00
        simp only [zero_mul, add_zero] at hpr00
        have hΓ00_I : Γ 0 0 ∈ I_plus_ym := by
          have hV00 := (hδ_ym_ball (by rw [Metric.mem_ball, dist_eq_norm]; exact hpr00.2)).2
          rw [Set.mem_preimage, C.chart.left_inv (hΓ_causal 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩).1.1] at hV00
          exact hV00.1.1
        have hΓ01_eq : Γ 0 1 = a := by
          have htop0 := hΓ_top 0 ⟨le_rfl, zero_le_one⟩
          rw [(hu_of_tau_props (τ_r 0) (hγ_collar 0 ⟨le_rfl, zero_le_one⟩).1).2.2,
            joinTimeSpatial4_spatialProj4] at htop0
          have h1 := congrArg C.chart.symm htop0
          rw [C.chart.left_inv (hΓ_causal 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1.1,
            C.chart.left_inv (hγ_prop 0 ⟨le_rfl, zero_le_one⟩).1.1.1, hγ0] at h1
          exact h1
        have hseg_Γ0 : SmoothTimelikeSeg4 g T U_box (Γ 0 0) a :=
          ⟨Γ 0, hΓ_sm 0 ⟨le_rfl, zero_le_one⟩, rfl, hΓ01_eq, fun v hv =>
            ⟨hΓ_in_U 0 ⟨le_rfl, zero_le_one⟩ v hv,
              (hΓ_causal 0 ⟨le_rfl, zero_le_one⟩ v hv).2.1,
              (hΓ_causal 0 ⟨le_rfl, zero_le_one⟩ v hv).2.2⟩⟩
        exact ⟨hG_a, Relation.TransGen.tail hΓ00_I hseg_Γ0⟩
      refine Relation.TransGen.head_induction_on hch ?_ ?_
      · intro a hseg_a hτ_a hy_a
        rw [hp₂_eq] at hseg_a
        have hu_s_1 : u_of_tau τ_s = 1 := by
          have hy_s : y_inv τ_s = -s := by
            symm
            refine (hy_inv_spec τ_s ⟨hτ_s_pos, ?_⟩).2.2 (-s)
              ⟨h_neg_s_gt.le, by linarith [hs_mem.1]⟩ rfl
            have hlt_τ := (localChrono4_collar_bounds4 G.B
              (localChrono4_mono (fun _ hr => hr.1) (Relation.TransGen.single hseg_a))).2.2.1
            dsimp [τ_s]; linarith [hτ_a, hτ_floor_lt_ym, hτ_ym_half_pos]
          dsimp [u_of_tau, L_stem]; rw [hy_s, div_self hL_stem_pos.ne']
        have hG_s : ∀ v ∈ Set.Icc (0 : ℝ) 1,
            G_pt (u_of_tau τ_s) (spatialProj4 (C.chart (G.x_stem (-s)))) v ∈ U_box := by
          obtain ⟨Γ_id, hΓ_id_Gpt, _, _, _, _, hΓ_id_zero, _⟩ :=
            hG_pt_fam (le_refl (0 : ℝ)) zero_lt_one
              (u_cut := fun _ => u_of_tau τ_s) continuousOn_const
              (fun _ _ => by rw [hu_s_1]; exact ⟨zero_lt_one, le_rfl⟩)
              (x_tgt := fun _ => spatialProj4 (C.chart (G.x_stem (-s)))) continuousOn_const
              (fun _ _ => by
                rw [hu_s_1, hβ_s_eq 1 ⟨zero_le_one, le_rfl⟩]
                have hm : -y_minus / 2 + 1 * (-s - (-y_minus / 2)) = -s := by ring
                rw [hm, sub_self, norm_zero, mul_zero]
                have hCM := G.B.hC_M_pos
                exact le_min (collarGronwallEtaAllow4_pos G.B).le
                  (mul_nonneg (mul_nonneg hCM.le (Real.exp_pos _).le) (by norm_num)))
          intro v hv
          rw [← hΓ_id_Gpt 0 ⟨le_rfl, le_rfl⟩ v hv]
          have hβ1_s : β_s (u_of_tau τ_s) = G.x_stem (-s) := by
            rw [hu_s_1, hβ_s_eq 1 ⟨zero_le_one, le_rfl⟩]; congr 1; ring
          rw [hΓ_id_zero 0 ⟨le_rfl, le_rfl⟩ (by rw [hβ1_s]) v hv, hu_s_1, mul_one]
          exact (hβ_s_prop v hv).1
        refine hstep_lift hseg_a le_rfl ?_ ?_ hG_s hτ_a hy_a
        · dsimp [τ_s]; rw [sub_self, norm_zero, sub_self, mul_zero]
        · rw [(G.hstem_inner (-s) ⟨by linarith [hs_mem.2, hyp_lt_h₀, G.hh₀_pos],
            by linarith [hs_mem.1]⟩).2.2.1, joinTimeSpatial4_zero]
      · intro a b hseg_ab hbc ih hτ_a hy_a
        have hτ_b_lt_a := (localChrono4_collar_bounds4 G.B
          (localChrono4_mono (fun _ hr => hr.1) (Relation.TransGen.single hseg_ab))).2.2.1
        have hy_a_lt_b := (seg_cone_bound_in_Ubox4 C h_ext G hseg_ab).1
        obtain ⟨hG_b, _⟩ := ih (hτ_b_lt_a.le.trans hτ_a) (hy_a.trans hy_a_lt_b)
        have hbc_s : localChrono4 g T U_box b (G.x_stem (-s)) := hp₂_eq ▸ hbc
        obtain ⟨_, _, hτ_s_lt_b, hdr_bs⟩ :=
          localChrono4_collar_bounds4 G.B (localChrono4_mono (fun _ hr => hr.1) hbc_s)
        obtain ⟨hy_b_lt_s, _⟩ := localChrono4_cone_bound_in_Ubox4 C h_ext G hbc_s
        rw [(G.hstem_inner (-s) ⟨by linarith [hs_mem.2, hyp_lt_h₀, G.hh₀_pos],
          by linarith [hs_mem.1]⟩).2.2.1, joinTimeSpatial4_zero] at hy_b_lt_s
        exact hstep_lift hseg_ab hτ_s_lt_b.le hdr_bs hy_b_lt_s.le hG_b hτ_a hy_a
    exact (hind hq_ch rfl hτ_q_le
      (lt_of_le_of_lt (by linarith [norm_nonneg (spatialProj4 (G.c_al (ι q)))]) hq_cone)).2
  let τ_hi : ℝ := max τ_floor τ_max
  have hτ_hi_lt : τ_hi < G.B.T₁ :=
    max_lt (hτ_floor_lt_T1.trans (by linarith [G.B.hT₁_pos])) hτ_max_lt
  let Q_collar : Set Vec4 :=
    {w : Vec4 | w 0 ∈ Set.Icc τ_floor τ_hi ∧
      spatialProj4 w ∈ Metric.closedBall G.x_star (9 * G.B.R_star / 16)}
  have hQ_collar_comp : IsCompact Q_collar := by
    have hcl : IsClosed Q_collar :=
      (isClosed_Icc.preimage contDiff_coord0_vec4.continuous).inter
        (Metric.isClosed_closedBall.preimage continuous_spatialProj4)
    refine (isCompact_closedBall (joinTimeSpatial4 0 G.x_star)
      (G.B.T₁ + G.B.R_star)).of_isClosed_subset hcl ?_
    intro w ⟨hw0, hwsp⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    rw [Metric.mem_closedBall, dist_eq_norm] at hwsp
    have hsq := norm_sq_vec4_split (w - joinTimeSpatial4 0 G.x_star)
    have h0 : (w - joinTimeSpatial4 0 G.x_star) 0 = w 0 := by simp [joinTimeSpatial4]
    have hsp : spatialProj4 (w - joinTimeSpatial4 0 G.x_star) =
        spatialProj4 w - G.x_star := by
      ext i; simp [spatialProj4, joinTimeSpatial4]
    rw [h0, hsp] at hsq
    have h0_sq : (w 0) ^ 2 ≤ G.B.T₁ ^ 2 :=
      pow_le_pow_left₀ (hτ_floor_pos.le.trans hw0.1) (hw0.2.trans hτ_hi_lt.le) 2
    have hsp_sq : ‖spatialProj4 w - G.x_star‖ ^ 2 ≤ G.B.R_star ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hwsp.trans (by linarith [G.B.hR_pos])) 2
    have hsum : ‖w - joinTimeSpatial4 0 G.x_star‖ ^ 2 ≤ (G.B.T₁ + G.B.R_star) ^ 2 := by
      nlinarith [G.B.hT₁_pos, G.B.hR_pos]
    nlinarith [norm_nonneg (w - joinTimeSpatial4 0 G.x_star), G.B.hT₁_pos, G.B.hR_pos, hsum]
  have hQ_sub_tgt : Q_collar ⊆ C.chart.target := by
    intro w ⟨hw0, hwsp⟩
    have hw_eq : joinTimeSpatial4 (w 0) (spatialProj4 w) = w := joinTimeSpatial4_spatialProj4 w
    rw [← hw_eq]
    exact G.B.mem_target ⟨lt_of_lt_of_le hτ_floor_pos hw0.1, hw0.2.trans hτ_hi_lt.le⟩
      (Metric.closedBall_subset_closedBall (by linarith [G.B.hR_pos]) hwsp)
  let K_collar : Set M := C.chart.symm '' Q_collar
  have hK_collar_comp : IsCompact K_collar :=
    hQ_collar_comp.image_of_continuousOn (C.chart.continuousOn_symm.mono hQ_sub_tgt)
  have hK_collar_sub_box : K_collar ⊆ G.B.openBox := by
    rintro _ ⟨w, ⟨hw0, hwsp⟩, rfl⟩
    have hsrc : C.chart.symm w ∈ C.chart.source := C.chart.map_target (hQ_sub_tgt ⟨hw0, hwsp⟩)
    have hch : C.chart (C.chart.symm w) = w := C.chart.right_inv (hQ_sub_tgt ⟨hw0, hwsp⟩)
    refine ⟨hsrc, ?_, ?_⟩
    · rw [hch]; exact ⟨lt_of_lt_of_le hτ_floor_pos hw0.1, hw0.2.trans_lt hτ_hi_lt⟩
    · rw [hch, Metric.mem_ball, dist_eq_norm]
      rw [Metric.mem_closedBall, dist_eq_norm] at hwsp
      linarith [G.B.hR_pos]
  have hA_sub_Kcollar : A_sep ⊆ K_collar := by
    intro q ⟨hq_D, hq_not_I⟩
    have hτ_gt_fl : τ_floor < (C.chart q) 0 := by
      by_contra hle; push Not at hle
      exact hq_not_I (hlow_in_I q hq_D hle)
    obtain ⟨_, _, _, _, hτ_le_max, hX_916⟩ := hD_hyb_props q hq_D
    refine ⟨C.chart q, ⟨⟨hτ_gt_fl.le, hτ_le_max.trans (le_max_right _ _)⟩, ?_⟩,
      C.chart.left_inv hq_D.1.1.1⟩
    rwa [Metric.mem_closedBall, dist_eq_norm]
  have hK_sep_sub_Kcollar : K_sep ⊆ K_collar :=
    hK_collar_comp.isClosed.closure_subset_iff.mpr hA_sub_Kcollar
  have hK_sep_comp : IsCompact K_sep :=
    hK_collar_comp.of_isClosed_subset isClosed_closure hK_sep_sub_Kcollar
  let Δ_closed : Set Vec4 :=
    {y : Vec4 | -y_plus ≤ y 0 ∧ y 0 ≤ 0 ∧ ‖spatialProj4 y‖ ≤ (3 / 5 : ℝ) * y_plus}
  have hΔ_sub_W_vec : Δ_closed ⊆ diamondStar4 ((99 / 100 : ℝ) * η) := by
    intro y ⟨hy_lo, hy_hi, hz_hi⟩
    dsimp [diamondStar4, y_plus] at *
    exact ⟨by linarith [hη_pos, norm_nonneg (spatialProj4 y)],
      by linarith [hη_pos, norm_nonneg (spatialProj4 y)]⟩
  have hΔ_sub_cyl : Δ_closed ⊆ cylSet4 G.ε₀ G.R₁ := by
    intro y ⟨hy_lo, hy_hi, hz_hi⟩
    refine ⟨?_, ?_⟩
    · rw [abs_lt]; exact ⟨by linarith [hyp_lt_h₀, G.hh₀_pos, G.hh₀_ε₀],
        by linarith [G.hε₀_pos]⟩
    · linarith [hyp_lt_h₀, G.hh₀_pos, G.hh₀_R₁]
  have hΔ_comp : IsCompact Δ_closed := by
    have hcl : IsClosed Δ_closed :=
      (isClosed_le continuous_const contDiff_coord0_vec4.continuous).inter
        ((isClosed_le contDiff_coord0_vec4.continuous continuous_const).inter
          (isClosed_le (continuous_norm.comp continuous_spatialProj4) continuous_const))
    refine (isCompact_closedBall (0 : Vec4) (2 * y_plus)).of_isClosed_subset hcl ?_
    intro y ⟨hy_lo, hy_hi, hz_hi⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq := norm_sq_vec4_split y
    have h0_sq : (y 0) ^ 2 ≤ y_plus ^ 2 := by nlinarith
    have hsp_sq : ‖spatialProj4 y‖ ^ 2 ≤ y_plus ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hz_hi.trans (by linarith)) 2
    have hsum : ‖y‖ ^ 2 ≤ (2 * y_plus) ^ 2 := by nlinarith
    nlinarith [norm_nonneg y, hyp_pos, hsum]
  let K_Δ_ext : Set M_ext := G.c_al.symm '' Δ_closed
  have hK_Δ_comp : IsCompact K_Δ_ext :=
    hΔ_comp.image_of_continuousOn
      (G.c_al.continuousOn_symm.mono (hΔ_sub_cyl.trans G.hcyl_target))
  have hA_sub_Δ : A_sep ⊆ ι ⁻¹' K_Δ_ext := by
    intro q ⟨hq_D, _⟩
    obtain ⟨hy_lo, hy_hi, hz_hi, _, _, _⟩ := hD_hyb_props q hq_D
    exact ⟨G.c_al (ι q),
      ⟨hy_lo.le, (hy_hi.le.trans (by linarith [norm_nonneg (spatialProj4 (G.c_al (ι q)))] :
        -(5 / 6 : ℝ) * ‖spatialProj4 (G.c_al (ι q))‖ ≤ 0)),
        hz_hi.le⟩,
      G.c_al.left_inv hq_D.1.2.1⟩
  have hK_sep_sub_Δ : K_sep ⊆ ι ⁻¹' K_Δ_ext :=
    (hK_Δ_comp.isClosed.preimage h_ext.smooth_emb.continuous).closure_subset_iff.mpr hA_sub_Δ
  have hK_sep_sub_W : K_sep ⊆ W := by
    intro q hq_K
    have hq_box : q ∈ G.B.openBox := hK_collar_sub_box (hK_sep_sub_Kcollar hq_K)
    rcases hK_sep_sub_Δ hq_K with ⟨y_q, hy_q_Δ, hy_q_eq⟩
    have hy_q_cyl : y_q ∈ cylSet4 G.ε₀ G.R₁ := hΔ_sub_cyl hy_q_Δ
    have hy_q_tgt : y_q ∈ G.c_al.target := G.hcyl_target hy_q_cyl
    have hq_src : ι q ∈ G.c_al.source := by rw [← hy_q_eq]; exact G.c_al.map_target hy_q_tgt
    have hcal_q : G.c_al (ι q) = y_q := by rw [← hy_q_eq]; exact G.c_al.right_inv hy_q_tgt
    have hq_cyl : G.c_al (ι q) ∈ cylSet4 G.ε₀ G.R₁ := by rw [hcal_q]; exact hy_q_cyl
    let φ_or : M → ℝ := fun p =>
      g_ext.form (ι p) (mfderiv I₄ I₄ ι p (T.field p))
        (AtlasChart.field G.c_al (basisVec4 0) (ι p))
    have hsrc_open : IsOpen {p : M | ι p ∈ G.c_al.source} :=
      G.c_al.open_source.preimage h_ext.smooth_emb.continuous
    have hφ_ca : ContinuousAt φ_or q :=
      (continuousOn_timeOrientation_chartPairing4 T h_ext G.c_al G.hc_al
        (G.x_stem (-G.h₀))).continuousAt (hsrc_open.mem_nhds hq_src)
    have hφ_le0 : φ_or q ≤ 0 := by
      by_contra hgt; push Not at hgt
      have hev := hφ_ca.eventually (isOpen_Ioi.mem_nhds hgt)
      obtain ⟨V_q, hVq_sub, hVq_open, hq_Vq⟩ := mem_nhds_iff.mp hev
      obtain ⟨p', hp'_Vq, hp'_A⟩ := mem_closure_iff.mp hq_K V_q hVq_open hq_Vq
      have hp'_pos : 0 < φ_or p' := hVq_sub hp'_Vq
      have hp'_neg : φ_or p' < 0 := hp'_A.1.1.2.2.2
      linarith
    have hφ_lt0 : φ_or q < 0 :=
      lt_of_le_of_ne hφ_le0 (timeOrientation_chartPairing_ne_zero4 T h_ext G hq_src hq_cyl)
    exact ⟨⟨hq_box, hq_src, hq_cyl, hφ_lt0⟩, by rw [hcal_q]; exact hΔ_sub_W_vec hy_q_Δ⟩
  refine ⟨K_sep, hK_sep_comp, hK_sep_sub_W, ?_⟩
  intro σ hσ_sm hσ_prop hσ0_low ⟨s₀, hs₀_mem, hσ1_eq⟩
  let S_hit : Set ℝ := {u ∈ Set.Icc (0 : ℝ) 1 | σ u ∈ I_plus_ym}
  have h1_in_S : (1 : ℝ) ∈ S_hit := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [hσ1_eq]
    exact Relation.TransGen.single (stem_seg_in_Ubox4 C h_ext G (a := -y_minus) (b := -s₀)
      (by dsimp [y_minus] at *; linarith [hyp_lt_h₀, G.hh₀_pos])
      (by linarith [hs₀_mem.2]) (by linarith [hs₀_mem.1]))
  have h0_not_S : (0 : ℝ) ∉ S_hit := by
    rintro ⟨_, h0_I⟩
    obtain ⟨hy_lt, hsl⟩ := localChrono4_cone_bound_in_Ubox4 C h_ext G h0_I
    have hstem_ym : G.c_al (ι (G.x_stem (-y_minus))) = joinTimeSpatial4 (-y_minus) 0 :=
      (G.hstem_inner (-y_minus) ⟨by dsimp [y_minus] at *; linarith [hyp_lt_h₀, G.hh₀_pos],
        by linarith [hym_pos]⟩).2.2.1
    rw [hstem_ym, joinTimeSpatial4_zero] at hy_lt
    rw [hstem_ym, joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4, sub_zero] at hsl
    dsimp [y_minus] at hsl
    linarith [hσ0_low, hsl, hyp_pos]
  have hS_ne : S_hit.Nonempty := ⟨1, h1_in_S⟩
  have hS_bdd : BddBelow S_hit := ⟨0, fun _ hu => hu.1.1⟩
  let u_hit : ℝ := sInf S_hit
  have hu_hit_Icc : u_hit ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csInf hS_ne fun _ hu => hu.1.1, csInf_le hS_bdd h1_in_S⟩
  have hσ_uhit_not_I : σ u_hit ∉ I_plus_ym := by
    intro hmem_I
    rcases eq_or_lt_of_le hu_hit_Icc.1 with heq0 | hpos_u
    · exact h0_not_S ⟨⟨le_rfl, zero_le_one⟩, heq0 ▸ hmem_I⟩
    · have hpre_open : IsOpen (σ ⁻¹' I_plus_ym) := hI_open.preimage hσ_sm.continuous
      obtain ⟨δ_u, hδ_u_pos, hδ_u_sub⟩ := Metric.isOpen_iff.mp hpre_open u_hit hmem_I
      let u_prev : ℝ := max 0 (u_hit - δ_u / 2)
      have hu_prev_lt : u_prev < u_hit := max_lt hpos_u (by linarith)
      have hu_prev_Icc : u_prev ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, hu_prev_lt.le.trans hu_hit_Icc.2⟩
      have hu_prev_dist : u_prev ∈ Metric.ball u_hit δ_u := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hu_prev_lt)]
        have : u_hit - δ_u / 2 ≤ u_prev := le_max_right _ _
        linarith
      have hu_prev_S : u_prev ∈ S_hit := ⟨hu_prev_Icc, hδ_u_sub hu_prev_dist⟩
      exact not_lt_of_ge (csInf_le hS_bdd hu_prev_S) hu_prev_lt
  have hu_hit_lt1 : u_hit < 1 :=
    lt_of_le_of_ne hu_hit_Icc.2 fun heq1 => hσ_uhit_not_I (heq1 ▸ h1_in_S.2)
  have hu_cl : u_hit ∈ closure S_hit := csInf_mem_closure hS_ne hS_bdd
  obtain ⟨u_seq, hu_seq_S, hu_seq_tend⟩ := mem_closure_iff_seq_limit.mp hu_cl
  have hcone_seq : ∀ n : ℕ,
      -y_minus + (5 / 6 : ℝ) * ‖spatialProj4 (G.c_al (ι (σ (u_seq n))))‖ ≤
        (G.c_al (ι (σ (u_seq n)))) 0 := by
    intro n
    obtain ⟨_, hsl_n⟩ := localChrono4_cone_bound_in_Ubox4 C h_ext G (hu_seq_S n).2
    have hstem_ym : G.c_al (ι (G.x_stem (-y_minus))) = joinTimeSpatial4 (-y_minus) 0 :=
      (G.hstem_inner (-y_minus) ⟨by dsimp [y_minus] at *; linarith [hyp_lt_h₀, G.hh₀_pos],
        by linarith [hym_pos]⟩).2.2.1
    rw [hstem_ym, joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4, sub_zero] at hsl_n
    linarith
  have hcal_σ_ca : ContinuousAt (fun u : ℝ => G.c_al (ι (σ u))) u_hit :=
    ((G.c_al.continuousOn.continuousAt
      (G.c_al.open_source.mem_nhds (hσ_prop u_hit hu_hit_Icc).1.2.1)).comp
      h_ext.smooth_emb.continuous.continuousAt).comp hσ_sm.continuous.continuousAt
  have hlhs_tend : Tendsto
      (fun n : ℕ => -y_minus + (5 / 6 : ℝ) * ‖spatialProj4 (G.c_al (ι (σ (u_seq n))))‖)
      atTop (𝓝 (-y_minus + (5 / 6 : ℝ) * ‖spatialProj4 (G.c_al (ι (σ u_hit)))‖)) :=
    ((continuous_const.add (continuous_const.mul
      (continuous_norm.comp continuous_spatialProj4))).continuousAt.tendsto.comp
      (hcal_σ_ca.tendsto.comp hu_seq_tend))
  have hrhs_tend : Tendsto (fun n : ℕ => (G.c_al (ι (σ (u_seq n)))) 0)
      atTop (𝓝 ((G.c_al (ι (σ u_hit))) 0)) :=
    ((coordCLM4 0).continuous.continuousAt.tendsto.comp (hcal_σ_ca.tendsto.comp hu_seq_tend))
  have hcone_uhit : -y_minus + (5 / 6 : ℝ) * ‖spatialProj4 (G.c_al (ι (σ u_hit)))‖ ≤
      (G.c_al (ι (σ u_hit))) 0 :=
    le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Filter.Eventually.of_forall hcone_seq)
  have hcone_strict : -y_plus + (5 / 6 : ℝ) * ‖spatialProj4 (G.c_al (ι (σ u_hit)))‖ <
      (G.c_al (ι (σ u_hit))) 0 := by
    dsimp [y_minus] at hcone_uhit; linarith [hyp_pos]
  have hch_to_s0 : localChrono4 g T U_box (σ u_hit) (G.x_stem (-s₀)) := by
    rw [← hσ1_eq]
    exact Relation.TransGen.single
      (smoothTimelikeSeg4_subsegment hσ_sm hσ_prop hu_hit_Icc.1 hu_hit_lt1 le_rfl)
  have hs₀_yp : s₀ ∈ Set.Ioo 0 y_plus :=
    ⟨hs₀_mem.1, hs₀_mem.2.trans (by dsimp [y_minus]; linarith [hyp_pos])⟩
  have h_in_A : σ u_hit ∈ A_sep :=
    ⟨⟨(hσ_prop u_hit hu_hit_Icc).1, hcone_strict, s₀, hs₀_yp, hch_to_s0⟩, hσ_uhit_not_I⟩
  exact ⟨u_hit, hu_hit_Icc, subset_closure h_in_A⟩

/-! ### 4. Upper-Boundary Escape Curve on `∂ D_*(η)` and `$W$-Separation` Confinement -/

/-- Smooth `g`-future-timelike escape curve `α_esc : [0, 1] → U_box \ W` from `G.x_stem (-3 η)` to
any upper-cone boundary point `q_* ∈ U_box` with `y_* = G.c_al (ι q_*)`,
`y_* 0 = η / 6 - 2 ‖spatialProj4 y_*‖`, `‖spatialProj4 y_*‖ ≤ (19 / 24) η`, and
`y_* 0 < G.f (spatialProj4 y_*)`. -/
lemma exists_diamondStar_upper_escape4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext)
    {q_end : M} (hq_end_U : q_end ∈ boxBoundaryOverlap4 C h_ext G)
    (hy_upper : (G.c_al (ι q_end)) 0 =
      (G.r_sp / 4) / 6 - 2 * ‖spatialProj4 (G.c_al (ι q_end))‖)
    (hz_le : ‖spatialProj4 (G.c_al (ι q_end))‖ ≤ (19 / 24 : ℝ) * (G.r_sp / 4))
    (hy_under : (G.c_al (ι q_end)) 0 < G.f (spatialProj4 (G.c_al (ι q_end)))) :
    let η : ℝ := G.r_sp / 4
    let U_box : Set M := boxBoundaryOverlap4 C h_ext G
    let W : Set M := {q ∈ U_box | G.c_al (ι q) ∈ diamondStar4 ((99 / 100 : ℝ) * η)}
    ∃ α_esc : ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ α_esc ∧
      α_esc 0 = G.x_stem (-3 * η) ∧
      α_esc 1 = q_end ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        α_esc u ∈ U_box ∧
        α_esc u ∉ W ∧
        spatialProj4 (C.chart (α_esc u)) ∈ Metric.closedBall G.x_star (9 * G.B.R_star / 16) ∧
        g.form (α_esc u) (curveVelocity (I := I₄) α_esc u)
          (curveVelocity (I := I₄) α_esc u) < 0 ∧
        g.form (α_esc u) (T.field (α_esc u)) (curveVelocity (I := I₄) α_esc u) < 0) := by
  intro η U_box W
  have hη_pos : 0 < η := by dsimp [η]; linarith [G.hr_sp_pos]
  let y_end : Vec4 := G.c_al (ι q_end)
  let z_end : Vec3 := spatialProj4 y_end
  have hz_le' : ‖z_end‖ ≤ (19 / 24 : ℝ) * (G.r_sp / 4) := hz_le
  have hy_up' : y_end 0 = η / 6 - 2 * ‖z_end‖ := hy_upper
  have hz_rsp : z_end ∈ Metric.closedBall (0 : Vec3) G.r_sp := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [hz_le', G.hr_sp_pos]
  have hz_pos : 0 < ‖z_end‖ := by
    have hfb := (abs_le.mp (G.hf_bound z_end hz_rsp)).2
    have hy_lt_f : y_end 0 < G.f z_end := hy_under
    dsimp [η] at hy_up'
    linarith [hy_up', hy_lt_f, hfb, G.hr_sp_pos]
  let u_dir : Vec3 := (1 / ‖z_end‖) • z_end
  have hu_dir_norm : ‖u_dir‖ = 1 := by
    dsimp [u_dir]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hz_pos),
      one_div_mul_cancel hz_pos.ne']
  have hz_end_eq : ‖z_end‖ • u_dir = z_end := by
    dsimp [u_dir]; rw [smul_smul, mul_one_div_cancel hz_pos.ne', one_smul]
  let t₀ : ℝ := -3 * η
  let t₁ : ℝ := -(3 / 2 : ℝ) * η
  let t₂ : ℝ := y_end 0
  let r_c : ℝ := (5 / 6 : ℝ) * η
  let y'₀ : Vec3 := 0
  let y'₁ : Vec3 := r_c • u_dir
  let y'₂ : Vec3 := z_end
  have ht₀₁ : t₀ < t₁ := by dsimp [t₀, t₁]; linarith
  have ht₁₂ : t₁ < t₂ := by
    dsimp [t₁, t₂, y_end, η] at *; linarith [hz_le]
  have hsl₁ : ‖y'₁ - y'₀‖ ≤ (5 / 8 : ℝ) * (t₁ - t₀) := by
    dsimp [y'₁, y'₀, r_c, t₁, t₀]
    rw [sub_zero, norm_smul, hu_dir_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    linarith
  have hr_c_gt : ‖z_end‖ < r_c := by dsimp [r_c, η] at *; linarith [hz_le]
  have hsl₂ : ‖y'₂ - y'₁‖ ≤ (5 / 8 : ℝ) * (t₂ - t₁) := by
    have hdiff_z : y'₂ - y'₁ = (‖z_end‖ - r_c) • u_dir := by
      dsimp [y'₂, y'₁]; rw [sub_smul, hz_end_eq]
    rw [hdiff_z, norm_smul, hu_dir_norm, mul_one, Real.norm_eq_abs,
      abs_of_neg (sub_neg.mpr hr_c_gt)]
    dsimp [t₂, t₁, r_c, y_end, z_end, η] at *
    linarith
  let brk : ℝ → Vec3 := brokenSpatialLine4 t₀ t₁ t₂ y'₀ y'₁ y'₂
  have hbrk_margins : ∀ t ∈ Set.Icc t₀ t₂,
      ‖brk t‖ ≤ (5 / 6 : ℝ) * η ∧
      t + min (G.f z_end - y_end 0) (η / 24) ≤ G.f (brk t) ∧
      ¬(-3 * ((99 / 100 : ℝ) * η) + 2 * ‖brk t‖ - η / 2000 < t ∧
        t < ((99 / 100 : ℝ) * η) / 6 - 2 * ‖brk t‖ + η / 2000) := by
    intro t ht
    by_cases ht_le1 : t ≤ t₁
    · -- Lower segment t ∈ [t₀, t₁] = [-3 η, -(3 / 2) η]: brk t = ((5 / 9) * (t + 3 η)) • u_dir
      have hbrk_eq : brk t = ((5 / 9 : ℝ) * (t - t₀)) • u_dir := by
        dsimp [brk, brokenSpatialLine4]
        simp only [ht_le1, ↓reduceIte]
        dsimp only [y'₀, y'₁]
        rw [sub_zero, smul_smul ((t - t₁) / (t₁ - t₀)) r_c u_dir, ← add_smul]
        congr 1
        dsimp only [r_c, t₁, t₀]
        have hne : η ≠ 0 := hη_pos.ne'
        field_simp [hne]; ring
      let rad_t : ℝ := (5 / 9 : ℝ) * (t - t₀)
      have hrad_nn : 0 ≤ rad_t := by dsimp [rad_t]; linarith [ht.1]
      have hrad_hi : rad_t ≤ (5 / 6 : ℝ) * η := by dsimp [rad_t, t₀, t₁] at *; linarith
      have hbrk_norm : ‖brk t‖ = rad_t := by
        rw [hbrk_eq, norm_smul, hu_dir_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hrad_nn]
      have hbrk_rsp : brk t ∈ Metric.closedBall (0 : Vec3) G.r_sp := by
        rw [Metric.mem_closedBall, dist_zero_right, hbrk_norm]
        dsimp [η] at hrad_hi; linarith [G.hr_sp_pos]
      have hfb := (abs_le.mp (G.hf_bound (brk t) hbrk_rsp)).1
      rw [hbrk_norm] at hfb
      have hf_gap : t + η / 24 ≤ G.f (brk t) := by
        dsimp [rad_t, t₀, t₁] at *; linarith [ht.1, ht_le1, hfb]
      refine ⟨by rw [hbrk_norm]; exact hrad_hi, ?_, ?_⟩
      · have : min (G.f z_end - y_end 0) (η / 24) ≤ η / 24 := min_le_right _ _
        linarith
      · intro h_in
        rw [hbrk_norm] at h_in
        have ht_lo : -3 * η ≤ t := ht.1
        dsimp [rad_t, t₀] at h_in
        linarith [h_in.1, ht_lo, hη_pos]
    · -- Upper segment t ∈ (t₁, t₂]: brk t = ((η / 6 - t) / 2) • u_dir
      push Not at ht_le1
      let rad_t : ℝ := (η / 6 - t) / 2
      have hbrk_eq : brk t = rad_t • u_dir := by
        dsimp [brk, brokenSpatialLine4]
        have hnot_le1 : ¬(t ≤ t₁) := not_le.mpr ht_le1
        simp only [hnot_le1, ↓reduceIte]
        have hy2_eq : y'₂ = ‖z_end‖ • u_dir := hz_end_eq.symm
        dsimp only [y'₁]
        rw [hy2_eq, ← sub_smul, smul_smul ((t - t₁) / (t₂ - t₁)) (‖z_end‖ - r_c) u_dir, ← add_smul]
        congr 1
        dsimp only [r_c, rad_t]
        have ht2_eq : t₂ = η / 6 - 2 * ‖z_end‖ := hy_upper
        have ht1_eq : t₁ = η / 6 - 2 * ((5 / 6 : ℝ) * η) := by dsimp [t₁]; ring
        have hden : t₂ - t₁ ≠ 0 := (sub_pos.mpr ht₁₂).ne'
        field_simp [hden]
        rw [ht2_eq, ht1_eq]
        ring
      have hrad_lo : ‖z_end‖ ≤ rad_t := by
        dsimp [rad_t]; have := ht.2; dsimp [t₂] at this; linarith [hy_up']
      have hrad_hi : rad_t ≤ (5 / 6 : ℝ) * η := by
        dsimp [rad_t, t₁] at *; linarith
      have hbrk_norm : ‖brk t‖ = rad_t := by
        rw [hbrk_eq, norm_smul, hu_dir_norm, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (hz_pos.le.trans hrad_lo)]
      have hbrk_rsp : brk t ∈ Metric.closedBall (0 : Vec3) G.r_sp := by
        rw [Metric.mem_closedBall, dist_zero_right, hbrk_norm]
        dsimp [η] at hrad_hi; linarith [G.hr_sp_pos]
      have hdiff_z : ‖brk t - z_end‖ = rad_t - ‖z_end‖ := by
        have hsub : brk t - z_end = (rad_t - ‖z_end‖) • u_dir := by
          calc brk t - z_end = rad_t • u_dir - ‖z_end‖ • u_dir := by rw [hbrk_eq, hz_end_eq]
            _ = (rad_t - ‖z_end‖) • u_dir := (sub_smul rad_t ‖z_end‖ u_dir).symm
        rw [hsub, norm_smul, hu_dir_norm, mul_one,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hrad_lo)]
      have hlip := (abs_le.mp (G.hf_lip (brk t) hbrk_rsp z_end hz_rsp)).1
      rw [hdiff_z] at hlip
      have ht_rel : t = y_end 0 - 2 * (rad_t - ‖z_end‖) := by
        dsimp [rad_t]; linarith [hy_up']
      refine ⟨by rw [hbrk_norm]; exact hrad_hi, ?_, ?_⟩
      · have : min (G.f z_end - y_end 0) (η / 24) ≤ G.f z_end - y_end 0 := min_le_left _ _
        linarith [hrad_lo, hlip, ht_rel]
      · intro h_in
        rw [hbrk_norm] at h_in
        have ht_rad : t = η / 6 - 2 * rad_t := by dsimp [rad_t]; ring
        linarith [h_in.2, ht_rad, hη_pos]
  let gap_f : ℝ := min (G.f z_end - y_end 0) (η / 24)
  have hgap_f_pos : 0 < gap_f := lt_min (sub_pos.mpr hy_under) (by positivity)
  let ε_tol : ℝ := min (gap_f / 4) (η / 6000)
  have hε_tol_pos : 0 < ε_tol := lt_min (by positivity) (by positivity)
  obtain ⟨σ_sp, hσ_sp_sm, hσ_t0, hσ_t1, hσ_t2, hσ_slope, hσ_close⟩ :=
    exists_threePoint_spatial_curve4 ht₀₁ ht₁₂ hε_tol_pos hsl₁ hsl₂
  obtain ⟨α_vec, hα_def, hα_sm, hα0, hα1, _, hα_deriv⟩ :=
    reparam_spatial_curve_on_unit4 (ht₀₁.trans ht₁₂) hσ_sp_sm hσ_slope
  let cp₀ := pullbackChart4 h_ext G.c_al G.hc_al (G.x_stem (-G.h₀))
  have hcp₀ : cp₀ ∈ IsManifold.maximalAtlas I₄ ∞ M :=
    pullbackChart4_mem_maximalAtlas h_ext G.c_al G.hc_al (G.x_stem (-G.h₀))
  have hα_on_Icc : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      spatialProj4 (α_vec u) ∈ Metric.closedBall (0 : Vec3) G.r_sp ∧
      (α_vec u) 0 ∈ Set.Ico (-G.h₀ / 4) (G.f (spatialProj4 (α_vec u))) ∧
      α_vec u ∉ diamondStar4 ((99 / 100 : ℝ) * η) := by
    intro u hu
    let t_u := t₀ + u * (t₂ - t₀)
    have ht_u : t_u ∈ Set.Icc t₀ t₂ :=
      ⟨by nlinarith [hu.1, ht₀₁, ht₁₂], by nlinarith [hu.2, ht₀₁, ht₁₂]⟩
    obtain ⟨hbrk_hi, hbrk_f, hbrk_notD⟩ := hbrk_margins t_u ht_u
    have hα_eq_u : α_vec u = joinTimeSpatial4 t_u (σ_sp t_u) := hα_def u
    have h0_u : (α_vec u) 0 = t_u := by rw [hα_eq_u, joinTimeSpatial4_zero]
    have hsp_u : spatialProj4 (α_vec u) = σ_sp t_u := by
      rw [hα_eq_u, spatialProj4_joinTimeSpatial4]
    have hclose_u : ‖σ_sp t_u - brk t_u‖ < ε_tol := hσ_close t_u
    have hε1 : ε_tol ≤ gap_f / 4 := min_le_left _ _
    have hε2 : ε_tol ≤ η / 6000 := min_le_right _ _
    have hnorm_σ : ‖σ_sp t_u‖ ≤ G.r_sp := by
      have htri : ‖σ_sp t_u‖ ≤ ‖σ_sp t_u - brk t_u‖ + ‖brk t_u‖ := by
        have heq : σ_sp t_u = (σ_sp t_u - brk t_u) + brk t_u := by abel
        (conv_lhs => rw [heq]); exact norm_add_le _ _
      dsimp [η] at hbrk_hi hε2
      linarith [G.hr_sp_pos]
    have hσ_rsp : σ_sp t_u ∈ Metric.closedBall (0 : Vec3) G.r_sp := by
      rwa [Metric.mem_closedBall, dist_zero_right]
    have hbrk_rsp : brk t_u ∈ Metric.closedBall (0 : Vec3) G.r_sp := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [η] at hbrk_hi; linarith [G.hr_sp_pos]
    have hlip_f := (abs_le.mp (G.hf_lip (σ_sp t_u) hσ_rsp (brk t_u) hbrk_rsp)).1
    have h_under_u : t_u < G.f (σ_sp t_u) := by
      have : (7 / 4 : ℝ) * ‖σ_sp t_u - brk t_u‖ < (7 / 4 : ℝ) * (gap_f / 4) :=
        mul_lt_mul_of_pos_left (hclose_u.trans_le hε1) (by norm_num)
      dsimp [gap_f] at hbrk_f
      linarith [hlip_f, hgap_f_pos]
    have h_lo_u : -G.h₀ / 4 ≤ t_u := by
      have : -3 * η ≤ t_u := ht_u.1
      dsimp [η] at this; rw [G.hr_sp_def] at this; linarith [G.hh₀_pos]
    refine ⟨by rw [hsp_u]; exact hσ_rsp, ⟨by rw [h0_u]; exact h_lo_u, by rw [h0_u, hsp_u]; exact h_under_u⟩, ?_⟩
    intro hD
    rw [diamondStar4, Set.mem_ofPred, h0_u, hsp_u] at hD
    apply hbrk_notD
    have hnorm_diff : |‖σ_sp t_u‖ - ‖brk t_u‖| ≤ ‖σ_sp t_u - brk t_u‖ :=
      abs_norm_sub_norm_le _ _
    obtain ⟨hn1, hn2⟩ := abs_le.mp hnorm_diff
    exact ⟨by linarith [hD.1, hclose_u, hε2], by linarith [hD.2, hclose_u, hε2]⟩
  have hα_Icc_cp : Set.Icc (0 : ℝ) 1 ⊆ α_vec ⁻¹' cp₀.target := by
    intro u hu
    obtain ⟨hsp_rsp, h0_mem, _⟩ := hα_on_Icc u hu
    obtain ⟨hcyl_u, q_u, _, hqu_eq, _⟩ :=
      G.hunder_openBox (spatialProj4 (α_vec u)) hsp_rsp ((α_vec u) 0) h0_mem
    have hjs : joinTimeSpatial4 ((α_vec u) 0) (spatialProj4 (α_vec u)) = α_vec u :=
      joinTimeSpatial4_spatialProj4 _
    rw [hjs] at hcyl_u hqu_eq
    exact ⟨G.hcyl_target hcyl_u, ⟨q_u, hqu_eq⟩⟩
  obtain ⟨δ_th, hδ_th_pos, hδ_th_sub⟩ :=
    isCompact_Icc.exists_thickening_subset_open (cp₀.open_target.preimage hα_sm.continuous) hα_Icc_cp
  let δ_cl : ℝ := min (δ_th / 2) (1 / 4)
  have hδ_cl_pos : 0 < δ_cl := lt_min (half_pos hδ_th_pos) (by norm_num)
  let α_cl : ℝ → Vec4 := fun u => α_vec (smoothClampInterval4 δ_cl u)
  have hα_cl_sm : ContDiff ℝ (⊤ : ℕ∞) α_cl :=
    hα_sm.comp (contDiff_smoothClampInterval4 δ_cl)
  have hα_cl_cp : ∀ u : ℝ, α_cl u ∈ cp₀.target := by
    intro u
    apply hδ_th_sub
    have hm := smoothClampInterval4_mem_Icc hδ_cl_pos u
    rw [Metric.mem_thickening_iff]
    by_cases hu0 : smoothClampInterval4 δ_cl u < 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg hu0]
      have : δ_cl ≤ δ_th / 2 := min_le_left _ _; linarith [hm.1]
    · by_cases hu1 : 1 < smoothClampInterval4 δ_cl u
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu1)]
        have : δ_cl ≤ δ_th / 2 := min_le_left _ _; linarith [hm.2]
      · refine ⟨smoothClampInterval4 δ_cl u, ⟨not_lt.mp hu0, not_lt.mp hu1⟩, ?_⟩
        rw [dist_self]; exact hδ_th_pos
  let α_esc : ℝ → M := fun u => cp₀.symm (α_cl u)
  obtain ⟨hα_esc_sm, hα_esc_vel⟩ :=
    contMDiff_and_velocity_of_chartCurve4 cp₀ hcp₀ hα_cl_sm hα_cl_cp
  have hα_esc_0 : α_esc 0 = G.x_stem (-3 * η) := by
    have hcl0 : smoothClampInterval4 δ_cl 0 = 0 :=
      smoothClampInterval4_eq_self hδ_cl_pos ⟨by linarith, by linarith⟩
    have h3η_mem : -3 * η ∈ Set.Ico (-4 * G.h₀) 0 := by
      dsimp [η]; rw [G.hr_sp_def]; exact ⟨by linarith [G.hh₀_pos], by linarith [G.hh₀_pos]⟩
    obtain ⟨_, hsrc_0, hc_0, _⟩ := G.hstem_inner (-3 * η) h3η_mem
    apply h_ext.injective
    rw [pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) (hα_cl_cp 0)]
    dsimp [α_cl]; rw [hcl0, hα0, hσ_t0]
    dsimp [t₀, y'₀]; rw [← hc_0, G.c_al.left_inv hsrc_0]
  have hα_esc_1 : α_esc 1 = q_end := by
    have hcl1 : smoothClampInterval4 δ_cl 1 = 1 :=
      smoothClampInterval4_eq_self hδ_cl_pos ⟨by linarith, by linarith⟩
    apply h_ext.injective
    rw [pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) (hα_cl_cp 1)]
    dsimp [α_cl]; rw [hcl1, hα1, hσ_t2]
    dsimp [t₂, y'₂, y_end, z_end]
    rw [joinTimeSpatial4_spatialProj4, G.c_al.left_inv hq_end_U.2.1]
  have h_on_unit : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      α_esc u ∈ U_box ∧
      α_esc u ∉ W ∧
      g.form (α_esc u) (curveVelocity (I := I₄) α_esc u)
        (curveVelocity (I := I₄) α_esc u) < 0 ∧
      g.form (α_esc u) (T.field (α_esc u)) (curveVelocity (I := I₄) α_esc u) < 0 := by
    intro u hu
    have hcl_u : smoothClampInterval4 δ_cl u = u :=
      smoothClampInterval4_eq_self hδ_cl_pos
        ⟨by linarith [hu.1, hδ_cl_pos], by linarith [hu.2, hδ_cl_pos]⟩
    obtain ⟨hsp_rsp, h0_mem, hnot_D⟩ := hα_on_Icc u hu
    obtain ⟨hcyl_u, q_u, hqu_box, hqu_eq, hqu_T⟩ :=
      G.hunder_openBox (spatialProj4 (α_vec u)) hsp_rsp ((α_vec u) 0) h0_mem
    have hjs : joinTimeSpatial4 ((α_vec u) 0) (spatialProj4 (α_vec u)) = α_vec u :=
      joinTimeSpatial4_spatialProj4 _
    rw [hjs] at hcyl_u hqu_eq
    have hι_u : ι (α_esc u) = G.c_al.symm (α_vec u) := by
      have h := pullbackChart4_symm_ι h_ext G.c_al G.hc_al (G.x_stem (-G.h₀)) (hα_cl_cp u)
      change ι (α_esc u) = G.c_al.symm (α_cl u) at h
      dsimp [α_cl] at h; rwa [hcl_u] at h
    have hsame_q : α_esc u = q_u := h_ext.injective (hι_u.trans hqu_eq.symm)
    have hsrc_u : ι (α_esc u) ∈ G.c_al.source := by
      rw [hι_u]; exact G.c_al.map_target (G.hcyl_target hcyl_u)
    have hcal_u : G.c_al (ι (α_esc u)) = α_vec u := by
      rw [hι_u]; exact G.c_al.right_inv (G.hcyl_target hcyl_u)
    have hU_u : α_esc u ∈ U_box :=
      ⟨hsame_q ▸ hqu_box, hsrc_u, by rw [hcal_u]; exact hcyl_u, hsame_q ▸ hqu_T⟩
    have hnot_W_u : α_esc u ∉ W := fun hW => hnot_D (by rw [← hcal_u]; exact hW.2)
    have hd_cl_u : deriv α_cl u = deriv α_vec u := by
      have hev : α_cl =ᶠ[𝓝 u] α_vec := by
        filter_upwards [isOpen_Ioo.mem_nhds
          (show u ∈ Set.Ioo (-δ_cl / 2) (1 + δ_cl / 2) from
            ⟨by linarith [hu.1, hδ_cl_pos], by linarith [hu.2, hδ_cl_pos]⟩)] with s hs
        dsimp [α_cl]; rw [smoothClampInterval4_eq_self hδ_cl_pos ⟨hs.1.le, hs.2.le⟩]
      exact hev.deriv_eq
    obtain ⟨hd0_pos, hd_sl56⟩ := hα_deriv u
    obtain ⟨hM_quad, hM_pair⟩ := nearlyMinkowski_timelike_of_slope_le_five_sixths
      (cMetricInChart4 g_ext G.c_al (α_vec u)) (G.hM_near _ hcyl_u) hd0_pos hd_sl56
    have hcp_src_u : α_esc u ∈ cp₀.source := cp₀.map_target (hα_cl_cp u)
    have hpush_vel : mfderiv I₄ I₄ ι (α_esc u) (curveVelocity (I := I₄) α_esc u) =
        AtlasChart.field G.c_al (deriv α_vec u) (ι (α_esc u)) := by
      rw [hα_esc_vel u, mfderiv_ι_field_pullbackChart4 h_ext G.c_al G.hc_al
        (G.x_stem (-G.h₀)) hcp_src_u, hd_cl_u]
    have hvel_time : g_ext.form (ι (α_esc u))
        (AtlasChart.field G.c_al (deriv α_vec u) (ι (α_esc u)))
        (AtlasChart.field G.c_al (deriv α_vec u) (ι (α_esc u))) < 0 := by
      rw [hι_u, cMetricInChart4_form_field4 g_ext G.c_al (G.hcyl_target hcyl_u)]
      exact hM_quad
    have he0_vel : g_ext.form (ι (α_esc u))
        (AtlasChart.field G.c_al (basisVec4 0) (ι (α_esc u)))
        (AtlasChart.field G.c_al (deriv α_vec u) (ι (α_esc u))) < 0 := by
      rw [hι_u, cMetricInChart4_form_field4 g_ext G.c_al (G.hcyl_target hcyl_u)]
      simpa [Fin.sum_univ_four, basisVec4_apply] using hM_pair
    have he0_time : g_ext.form (ι (α_esc u))
        (AtlasChart.field G.c_al (basisVec4 0) (ι (α_esc u)))
        (AtlasChart.field G.c_al (basisVec4 0) (ι (α_esc u))) < 0 := by
      rw [hι_u, cMetricInChart4_form_field4 g_ext G.c_al (G.hcyl_target hcyl_u)]
      have h0 := (abs_le.mp (G.hM_near _ hcyl_u 0 0)).2
      have hmink : minkowskiMat4 0 0 = -1 := by simp [minkowskiMat4]
      have hM00 : cMetricInChart4 g_ext G.c_al (α_vec u) 0 0 < 0 := by linarith
      simpa [Fin.sum_univ_four, basisVec4_apply] using hM00
    have hT_time : g_ext.form (ι (α_esc u))
        (mfderiv I₄ I₄ ι (α_esc u) (T.field (α_esc u)))
        (mfderiv I₄ I₄ ι (α_esc u) (T.field (α_esc u))) < 0 := by
      rw [h_ext.isometry]; exact T.timelike (α_esc u)
    refine ⟨hU_u, hnot_W_u, by rw [← h_ext.isometry, hpush_vel]; exact hvel_time, ?_⟩
    rw [← h_ext.isometry, hpush_vel]
    exact continuousMetric_timelike_same_cone g_ext hT_time he0_time hvel_time
      hU_u.2.2.2 he0_vel
  have h3η_in : α_esc 0 ∈ G.B.innerBox := by
    rw [hα_esc_0]
    exact (G.hstem_inner (-3 * η) (by
      dsimp [η]; rw [G.hr_sp_def]; exact ⟨by linarith [G.hh₀_pos], by linarith [G.hh₀_pos]⟩)).1
  have hconf := collarBox_future_curve_confined4 G.B hα_esc_sm
    (r₀ := G.B.R_star / 2) (by linarith [G.B.hR_pos]) (by linarith [G.B.hR_pos])
    h3η_in.1 h3η_in.2.1 h3η_in.2.2
    (fun u hu => ⟨(h_on_unit u hu).2.2.1, (h_on_unit u hu).2.2.2⟩)
  refine ⟨α_esc, hα_esc_sm, hα_esc_0, hα_esc_1, fun u hu => ?_⟩
  obtain ⟨hU, hnW, ht_v, hf_v⟩ := h_on_unit u hu
  have hball_916 : spatialProj4 (C.chart (α_esc u)) ∈
      Metric.closedBall G.x_star (9 * G.B.R_star / 16) := by
    have hb := (hconf u hu).2.2.2
    have h9 : G.B.R_star / 2 + G.B.R_star / 16 = 9 * G.B.R_star / 16 := by ring
    rw [← h9]; exact Metric.ball_subset_closedBall hb
  exact ⟨hU, hnW, hball_916, ht_v, hf_v⟩

set_option maxHeartbeats 800000 in
/-- **`$W$-Separation` Confinement Theorem (`exists_mu_diamondStar_confinement4`):**
There exists `μ ∈ (0, y_-)` such that every continuous path `σ : ℝ → M` on `[0, R_end]` (`0 < R_end`)
starting at `σ 0 = G.x_stem (-μ)` and obeying the `(6 / 5)`-cone and sub-ballistic collar bounds
inside `B.openBox` stays inside `W_η = {q ∈ U_box | G.c_al (ι q) ∈ diamondStar4 η}` and strictly
below `G.f` everywhere on `[0, R_end]`. -/
lemma exists_mu_diamondStar_confinement4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext) :
    let η : ℝ := G.r_sp / 4
    let y_plus : ℝ := η / 64
    let y_minus : ℝ := y_plus / 4
    let U_box : Set M := boxBoundaryOverlap4 C h_ext G
    let W_η : Set M := {q ∈ U_box | G.c_al (ι q) ∈ diamondStar4 η}
    ∃ μ ∈ Set.Ioo 0 y_minus,
      ∀ {R_end : ℝ} (_hR_pos : 0 < R_end) {σ : ℝ → M}
        (_hσ_cont : ContinuousOn σ (Set.Icc 0 R_end))
        (_hσ0 : σ 0 = G.x_stem (-μ))
        (_hσ_box : ∀ r ∈ Set.Icc 0 R_end, σ r ∈ G.B.openBox)
        (_hσ_cone : ∀ r ∈ Set.Icc 0 R_end,
          (∀ t ∈ Set.Icc 0 r, σ t ∈ U_box) →
            (G.c_al (ι (σ 0))) 0 ≤ (G.c_al (ι (σ r))) 0 ∧
            ‖spatialProj4 (G.c_al (ι (σ r))) - spatialProj4 (G.c_al (ι (σ 0)))‖ ≤
              (6 / 5 : ℝ) * ((G.c_al (ι (σ r))) 0 - (G.c_al (ι (σ 0))) 0))
        (_hσ_collar : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ R_end →
          (C.chart (σ r₂)) 0 ≤ (C.chart (σ r₁)) 0 ∧
          ‖spatialProj4 (C.chart (σ r₂)) - spatialProj4 (C.chart (σ r₁))‖ ≤
            (G.B.C_speed / G.B.δ₀) *
              (Real.rpow ((C.chart (σ r₁)) 0) G.B.δ₀ -
                Real.rpow ((C.chart (σ r₂)) 0) G.B.δ₀)),
        ∀ r ∈ Set.Icc 0 R_end,
          σ r ∈ W_η ∧
          (G.c_al (ι (σ r))) 0 < G.f (spatialProj4 (G.c_al (ι (σ r)))) := by
  intro η y_plus y_minus U_box W_η
  have hη_pos : 0 < η := by dsimp [η]; linarith [G.hr_sp_pos]
  have hyp_pos : 0 < y_plus := by dsimp [y_plus]; positivity
  have hym_pos : 0 < y_minus := by dsimp [y_minus]; positivity
  have hyp_lt_h₀ : y_plus < G.h₀ / 1000 := by
    dsimp [y_plus, η]; rw [G.hr_sp_def]; linarith [G.hh₀_pos]
  let W_99 : Set M := {q ∈ U_box | G.c_al (ι q) ∈ diamondStar4 ((99 / 100 : ℝ) * η)}
  have hW99_open : IsOpen W_99 := by
    have hD_open : IsOpen {q : M | ι q ∈ G.c_al.source ∧
        G.c_al (ι q) ∈ diamondStar4 ((99 / 100 : ℝ) * η)} :=
      (G.c_al.continuousOn.isOpen_inter_preimage G.c_al.open_source
        (isOpen_diamondStar4 _)).preimage h_ext.smooth_emb.continuous
    have heq : W_99 = U_box ∩ {q : M | ι q ∈ G.c_al.source ∧
        G.c_al (ι q) ∈ diamondStar4 ((99 / 100 : ℝ) * η)} := by
      ext q; simp only [W_99, Set.mem_inter_iff, Set.mem_ofPred]
      exact ⟨fun ⟨hU, hD⟩ => ⟨hU, hU.2.1, hD⟩, fun ⟨hU, _, hD⟩ => ⟨hU, hD⟩⟩
    rw [heq]; exact (isOpen_boxBoundaryOverlap4 C h_ext G).inter hD_open
  obtain ⟨K_sep, hK_comp, hK_sub_W99, hK_sep_curve⟩ :=
    exists_compact_hybrid_separator4 C h_ext G
  let K_chart : Set Vec4 := C.chart '' K_sep
  have hK_chart_comp : IsCompact K_chart :=
    hK_comp.image_of_continuousOn
      (C.chart.continuousOn.mono fun q hq => (hK_sub_W99 hq).1.1.1)
  let W99_chart : Set Vec4 := C.chart.target ∩ (C.chart.symm ⁻¹' W_99)
  have hW99_chart_open : IsOpen W99_chart :=
    C.chart.continuousOn_symm.isOpen_inter_preimage C.chart.open_target hW99_open
  have hK_sub_W99_chart : K_chart ⊆ W99_chart := by
    rintro _ ⟨q, hqK, rfl⟩
    have hqW : q ∈ W_99 := hK_sub_W99 hqK
    exact ⟨C.chart.map_source hqW.1.1.1, by rw [Set.mem_preimage, C.chart.left_inv hqW.1.1.1]; exact hqW⟩
  obtain ⟨δ_K, hδ_K_pos, hδ_K_sub⟩ :=
    hK_chart_comp.exists_thickening_subset_open hW99_chart_open hK_sub_W99_chart
  have h3η_mem : -3 * η ∈ Set.Ico (-4 * G.h₀) 0 := by
    dsimp [η]; rw [G.hr_sp_def]; exact ⟨by linarith [G.hh₀_pos], by linarith [G.hh₀_pos]⟩
  let V_start3 : Set M :=
    {q ∈ U_box |
      (G.c_al (ι q)) 0 < -y_plus + (5 / 6 : ℝ) * ‖spatialProj4 (G.c_al (ι q))‖ ∧
      -4 * G.h₀ < (G.c_al (ι q)) 0 ∧
      ‖spatialProj4 (G.c_al (ι q))‖ < G.h₀}
  have hV_start3_open : IsOpen V_start3 := by
    let S_vec : Set Vec4 :=
      {y : Vec4 | y 0 < -y_plus + (5 / 6 : ℝ) * ‖spatialProj4 y‖ ∧
        -4 * G.h₀ < y 0 ∧ ‖spatialProj4 y‖ < G.h₀}
    have hS_open : IsOpen S_vec :=
      (isOpen_lt contDiff_coord0_vec4.continuous
        (continuous_const.add (continuous_const.mul
          (continuous_norm.comp continuous_spatialProj4)))).inter
      ((isOpen_Ioi.preimage contDiff_coord0_vec4.continuous).inter
        (isOpen_Iio.preimage (continuous_norm.comp continuous_spatialProj4)))
    have hpre : IsOpen {q : M | ι q ∈ G.c_al.source ∧ G.c_al (ι q) ∈ S_vec} :=
      (G.c_al.continuousOn.isOpen_inter_preimage G.c_al.open_source hS_open).preimage
        h_ext.smooth_emb.continuous
    have heq : V_start3 = U_box ∩ {q : M | ι q ∈ G.c_al.source ∧ G.c_al (ι q) ∈ S_vec} := by
      ext q; simp only [V_start3, S_vec, Set.mem_inter_iff, Set.mem_ofPred]
      exact ⟨fun ⟨hU, h1, h2, h3⟩ => ⟨hU, hU.2.1, h1, h2, h3⟩,
        fun ⟨hU, _, h1, h2, h3⟩ => ⟨hU, h1, h2, h3⟩⟩
    rw [heq]; exact (isOpen_boxBoundaryOverlap4 C h_ext G).inter hpre
  have h3η_in_V : G.x_stem (-3 * η) ∈ V_start3 := by
    refine ⟨stem_mem_Ubox4 C h_ext G h3η_mem, ?_, ?_, ?_⟩
    · rw [(G.hstem_inner _ h3η_mem).2.2.1, joinTimeSpatial4_zero, spatialProj4_joinTimeSpatial4,
        norm_zero, mul_zero, add_zero]
      dsimp [y_plus]; linarith
    · rw [(G.hstem_inner _ h3η_mem).2.2.1, joinTimeSpatial4_zero]
      dsimp [η]; rw [G.hr_sp_def]; linarith [G.hh₀_pos]
    · rw [(G.hstem_inner _ h3η_mem).2.2.1, spatialProj4_joinTimeSpatial4, norm_zero]
      exact G.hh₀_pos
  have hV3_chart_open : IsOpen (C.chart.target ∩ (C.chart.symm ⁻¹' V_start3)) :=
    C.chart.continuousOn_symm.isOpen_inter_preimage C.chart.open_target hV_start3_open
  obtain ⟨δ_st3, hδ_st3_pos, hδ_st3_ball⟩ := Metric.isOpen_iff.mp hV3_chart_open
    (C.chart (G.x_stem (-3 * η)))
    ⟨C.chart.map_source (G.hstem_inner _ h3η_mem).1.1,
      by rw [Set.mem_preimage, C.chart.left_inv (G.hstem_inner _ h3η_mem).1.1]; exact h3η_in_V⟩
  let δ_tol : ℝ := min δ_K δ_st3
  have hδ_tol_pos : 0 < δ_tol := lt_min hδ_K_pos hδ_st3_pos
  let η_cap_sep : ℝ :=
    min (collarGronwallEtaAllow4 G.B)
      (G.B.C_M * Real.exp (-2 * collarGronwallPhi4 G.B G.B.T₁) * (δ_tol / 2))
  have hη_cap_pos : 0 < η_cap_sep :=
    lt_min (collarGronwallEtaAllow4_pos G.B)
      (mul_pos (mul_pos G.B.hC_M_pos (Real.exp_pos _)) (half_pos hδ_tol_pos))
  let C_env2 : ℝ := 2 * G.B.C_M * (1 + 2 / G.B.δ₀) * (G.B.C_speed / G.B.δ₀)
  have hC_env2_pos : 0 < C_env2 := by
    dsimp [C_env2]
    have := G.B.hC_M_pos
    have := collarBox_C_speed_pos G.B
    have := G.B.hδ₀_pos
    positivity
  have hμ_seq_tend : Tendsto (fun n : ℕ => -(y_minus / ((n : ℝ) + 2)))
      atTop (nhdsWithin 0 (Set.Iio 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n =>
      neg_neg_of_pos (div_pos hym_pos (by positivity))⟩
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1 + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
        fun n => by simp
    have h2 := (h1.const_mul y_minus).neg
    rw [mul_zero, neg_zero] at h2
    refine h2.congr fun n => ?_
    ring
  have hτ_μ_tend : Tendsto (fun n : ℕ => (C.chart (G.x_stem (-(y_minus / ((n : ℝ) + 2))))) 0)
      atTop (𝓝 0) := by
    have h := (coordCLM4 0).continuous.continuousAt.tendsto.comp
      (G.hstem_tendsto.comp hμ_seq_tend)
    simpa [Function.comp_def, coordCLM4, joinTimeSpatial4] using h
  have hrp_μ_tend : Tendsto
      (fun n : ℕ => C_env2 *
        Real.rpow ((C.chart (G.x_stem (-(y_minus / ((n : ℝ) + 2))))) 0) (G.B.δ₀ / 2))
      atTop (𝓝 0) := by
    have ht := (Real.continuousAt_rpow_const 0 (G.B.δ₀ / 2)
      (Or.inr (half_pos G.B.hδ₀_pos).le)).tendsto.comp hτ_μ_tend
    rw [Real.zero_rpow (half_pos G.B.hδ₀_pos).ne'] at ht
    have h1 : Tendsto
        (fun n : ℕ => Real.rpow ((C.chart (G.x_stem (-(y_minus / ((n : ℝ) + 2))))) 0) (G.B.δ₀ / 2))
        atTop (𝓝 0) :=
      ht.congr fun _ => rfl
    have h2 := h1.const_mul C_env2
    rwa [mul_zero] at h2
  obtain ⟨n_μ, hn_μ_cap⟩ :=
    (hrp_μ_tend.eventually (isOpen_Iio.mem_nhds hη_cap_pos)).exists
  let μ : ℝ := y_minus / ((n_μ : ℝ) + 2)
  have hμ_mem : μ ∈ Set.Ioo 0 y_minus := by
    refine ⟨div_pos hym_pos (by positivity), ?_⟩
    dsimp [μ]
    rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ (n_μ : ℝ) := Nat.cast_nonneg n_μ
    nlinarith
  have hμ_stem_mem : -μ ∈ Set.Ico (-4 * G.h₀) 0 :=
    ⟨by dsimp [y_minus] at hμ_mem; linarith [hμ_mem.2, hyp_lt_h₀, G.hh₀_pos],
      by linarith [hμ_mem.1]⟩
  refine ⟨μ, hμ_mem, ?_⟩
  intro R_end hR_pos σ hσ_cont hσ0 hσ_box hσ_cone hσ_collar
  have hWη_open : IsOpen W_η := by
    have hD_open : IsOpen {q : M | ι q ∈ G.c_al.source ∧ G.c_al (ι q) ∈ diamondStar4 η} :=
      (G.c_al.continuousOn.isOpen_inter_preimage G.c_al.open_source
        (isOpen_diamondStar4 η)).preimage h_ext.smooth_emb.continuous
    have heq : W_η = U_box ∩ {q : M | ι q ∈ G.c_al.source ∧ G.c_al (ι q) ∈ diamondStar4 η} := by
      ext q; simp only [W_η, Set.mem_inter_iff, Set.mem_ofPred]
      exact ⟨fun ⟨hU, hD⟩ => ⟨hU, hU.2.1, hD⟩, fun ⟨hU, _, hD⟩ => ⟨hU, hD⟩⟩
    rw [heq]; exact (isOpen_boxBoundaryOverlap4 C h_ext G).inter hD_open
  have h0_in_Wη : σ 0 ∈ W_η := by
    rw [hσ0]
    refine ⟨stem_mem_Ubox4 C h_ext G hμ_stem_mem, ?_⟩
    rw [(G.hstem_inner (-μ) hμ_stem_mem).2.2.1]
    dsimp [diamondStar4]
    rw [spatialProj4_joinTimeSpatial4, norm_zero, mul_zero, add_zero, sub_zero]
    dsimp [y_minus, y_plus] at hμ_mem
    exact ⟨by linarith [hμ_mem.2, hη_pos], by linarith [hμ_mem.1, hη_pos]⟩
  have h_all_Wη : ∀ r ∈ Set.Icc 0 R_end, σ r ∈ W_η := by
    by_contra hnot_all; push Not at hnot_all
    rcases hnot_all with ⟨r_bad, hr_bad_Icc, hr_bad_notW⟩
    let S_exit : Set ℝ := {r ∈ Set.Icc 0 R_end | σ r ∉ W_η}
    have hS_ne : S_exit.Nonempty := ⟨r_bad, hr_bad_Icc, hr_bad_notW⟩
    have hS_bdd : BddBelow S_exit := ⟨0, fun _ hr => hr.1.1⟩
    let r_star : ℝ := sInf S_exit
    have hr_star_Icc : r_star ∈ Set.Icc 0 R_end :=
      ⟨le_csInf hS_ne fun _ hr => hr.1.1,
        (csInf_le hS_bdd (show r_bad ∈ S_exit from ⟨hr_bad_Icc, hr_bad_notW⟩)).trans hr_bad_Icc.2⟩
    have hσ_rstar_notW : σ r_star ∉ W_η := by
      intro hmem_W
      have hev := (hσ_cont r_star hr_star_Icc).eventually (hWη_open.mem_nhds hmem_W)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨δ_r, hδ_r_pos, hδ_r_prop⟩ := Metric.eventually_nhds_iff.mp hev
      obtain ⟨r', hr'_S, hr'_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp
        (lt_add_of_pos_right r_star (half_pos hδ_r_pos))
      have hr'_ge : r_star ≤ r' := csInf_le hS_bdd hr'_S
      have hr'_dist : dist r' r_star < δ_r := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr'_ge)]
        linarith
      exact hr'_S.2 (hδ_r_prop hr'_dist hr'_S.1)
    have hr_star_pos : 0 < r_star :=
      lt_of_le_of_ne hr_star_Icc.1 fun heq0 => hσ_rstar_notW (heq0 ▸ h0_in_Wη)
    have hbefore_W : ∀ r ∈ Set.Ico 0 r_star, σ r ∈ W_η := by
      intro r hr
      by_contra hnotW
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans hr_star_Icc.2⟩, hnotW⟩) hr.2
    let K_D_ext : Set M_ext := G.c_al.symm '' closure (diamondStar4 η)
    have hcl_D_sub_cyl : closure (diamondStar4 η) ⊆ cylSet4 G.ε₀ G.R₁ := by
      intro y hy
      obtain ⟨hlo, hhi⟩ := closure_diamondStar4_subset η hy
      have hz_le : ‖spatialProj4 y‖ ≤ (19 / 24 : ℝ) * η := by linarith
      dsimp [η] at hlo hhi hz_le; rw [G.hr_sp_def] at hlo hhi hz_le
      refine ⟨?_, by linarith [G.hh₀_pos, G.hh₀_R₁]⟩
      rw [abs_lt]
      exact ⟨by linarith [G.hh₀_pos, G.hh₀_ε₀, norm_nonneg (spatialProj4 y)],
        by linarith [G.hh₀_pos, G.hh₀_ε₀, norm_nonneg (spatialProj4 y)]⟩
    have hKD_comp : IsCompact K_D_ext :=
      (isCompact_closure_diamondStar4 hη_pos).image_of_continuousOn
        (G.c_al.continuousOn_symm.mono (hcl_D_sub_cyl.trans G.hcyl_target))
    let r_seq : ℕ → ℝ := fun n => r_star * (((n : ℝ) + 1) / ((n : ℝ) + 2))
    have hr_seq_Ico : ∀ n : ℕ, r_seq n ∈ Set.Ico 0 r_star := by
      intro n
      refine ⟨by dsimp [r_seq]; positivity, ?_⟩
      dsimp [r_seq]
      have hlt1 : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    have hr_seq_tend : Tendsto r_seq atTop (𝓝 r_star) := by
      have h1_sub : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1 + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
          fun n => by simp
      have h1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1 + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h1_sub
      rw [sub_zero] at h1
      have h2 := h1.const_mul r_star
      rw [mul_one] at h2
      refine h2.congr fun n => ?_
      dsimp [r_seq]
      have hden : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hden]; ring
    have hσ_seq_tend : Tendsto (fun n : ℕ => σ (r_seq n)) atTop (𝓝 (σ r_star)) :=
      (hσ_cont r_star hr_star_Icc).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hr_seq_tend,
          Filter.Eventually.of_forall fun n =>
            ⟨(hr_seq_Ico n).1, (hr_seq_Ico n).2.le.trans hr_star_Icc.2⟩⟩)
    have hι_rstar_KD : ι (σ r_star) ∈ K_D_ext :=
      hKD_comp.isClosed.mem_of_tendsto
        (h_ext.smooth_emb.continuous.continuousAt.tendsto.comp hσ_seq_tend)
        (Filter.Eventually.of_forall fun n => by
          have hWn := hbefore_W (r_seq n) (hr_seq_Ico n)
          exact ⟨G.c_al (ι (σ (r_seq n))), subset_closure hWn.2, G.c_al.left_inv hWn.1.2.1⟩)
    rcases hι_rstar_KD with ⟨y_star, hy_star_cl, hy_star_eq⟩
    have hy_star_cyl : y_star ∈ cylSet4 G.ε₀ G.R₁ := hcl_D_sub_cyl hy_star_cl
    have hsrc_rstar : ι (σ r_star) ∈ G.c_al.source := by
      rw [← hy_star_eq]; exact G.c_al.map_target (G.hcyl_target hy_star_cyl)
    have hcal_rstar : G.c_al (ι (σ r_star)) = y_star := by
      rw [← hy_star_eq]; exact G.c_al.right_inv (G.hcyl_target hy_star_cyl)
    have hcyl_rstar : G.c_al (ι (σ r_star)) ∈ cylSet4 G.ε₀ G.R₁ := by
      rw [hcal_rstar]; exact hy_star_cyl
    let φ_or : M → ℝ := fun q =>
      g_ext.form (ι q) (mfderiv I₄ I₄ ι q (T.field q))
        (AtlasChart.field G.c_al (basisVec4 0) (ι q))
    have hsrc_open : IsOpen {q : M | ι q ∈ G.c_al.source} :=
      G.c_al.open_source.preimage h_ext.smooth_emb.continuous
    have hφ_ca : ContinuousAt φ_or (σ r_star) :=
      (continuousOn_timeOrientation_chartPairing4 T h_ext G.c_al G.hc_al
        (G.x_stem (-G.h₀))).continuousAt (hsrc_open.mem_nhds hsrc_rstar)
    have hφ_le0 : φ_or (σ r_star) ≤ 0 :=
      le_of_tendsto (hφ_ca.tendsto.comp hσ_seq_tend)
        (Filter.Eventually.of_forall fun n => (hbefore_W (r_seq n) (hr_seq_Ico n)).1.2.2.2.le)
    have hU_rstar : σ r_star ∈ U_box :=
      ⟨hσ_box r_star hr_star_Icc, hsrc_rstar, hcyl_rstar,
        lt_of_le_of_ne hφ_le0
          (timeOrientation_chartPairing_ne_zero4 T h_ext G hsrc_rstar hcyl_rstar)⟩
    have hall_U_upto : ∀ t ∈ Set.Icc 0 r_star, σ t ∈ U_box := by
      intro t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hU_rstar
      · exact (hbefore_W t ⟨ht.1, hlt⟩).1
    obtain ⟨hy_lo_cl, hy_hi_cl⟩ := closure_diamondStar4_subset η hy_star_cl
    have hz_star_le : ‖spatialProj4 y_star‖ ≤ (19 / 24 : ℝ) * η := by linarith
    have hy_star_not_D : y_star ∉ diamondStar4 η := fun hD =>
      hσ_rstar_notW ⟨hU_rstar, by rwa [hcal_rstar]⟩
    obtain ⟨hcone0, _⟩ := hσ_cone r_star hr_star_Icc hall_U_upto
    have hc_σ0 : (G.c_al (ι (σ 0))) 0 = -μ := by
      rw [hσ0, (G.hstem_inner (-μ) hμ_stem_mem).2.2.1, joinTimeSpatial4_zero]
    rw [hc_σ0, hcal_rstar] at hcone0
    have hy_lo_strict : -3 * η + 2 * ‖spatialProj4 y_star‖ < y_star 0 := by
      dsimp [y_minus, y_plus] at hμ_mem
      linarith [hz_star_le, hcone0, hμ_mem.2, hη_pos]
    have hy_upper_eq : y_star 0 = η / 6 - 2 * ‖spatialProj4 y_star‖ := by
      by_contra hne
      exact hy_star_not_D ⟨hy_lo_strict, lt_of_le_of_ne hy_hi_cl hne⟩
    have hy_rstar_under : y_star 0 < G.f (spatialProj4 y_star) := by
      rw [← hcal_rstar]
      refine under_graph_of_continuous_path4 C h_ext G hr_star_pos.le
        (hσ_cont.mono (Set.Icc_subset_Icc_right hr_star_Icc.2))
        (fun t ht => (hall_U_upto t ht).2.1)
        (fun t ht => ?_)
        ⟨le_rfl, hr_star_pos.le⟩ ?_ r_star ⟨hr_star_pos.le, le_rfl⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · rw [hcal_rstar]; dsimp [η] at hz_star_le; linarith [G.hr_sp_pos]
        · have hWt := (hbefore_W t ⟨ht.1, hlt⟩).2
          obtain ⟨h1, h2⟩ := hWt
          have : ‖spatialProj4 (G.c_al (ι (σ t)))‖ ≤ (19 / 24 : ℝ) * η := by linarith
          dsimp [η] at this; linarith [G.hr_sp_pos]
      · rw [hσ0, (G.hstem_inner (-μ) hμ_stem_mem).2.2.1, joinTimeSpatial4_zero,
          spatialProj4_joinTimeSpatial4, G.hf_zero]
        linarith [hμ_mem.1]
    obtain ⟨α_esc, hα_sm, hα0, hα1, hα_prop⟩ :=
      exists_diamondStar_upper_escape4 C h_ext G hU_rstar
        (by rw [hcal_rstar]; exact hy_upper_eq)
        (by rw [hcal_rstar]; exact hz_star_le)
        (by rw [hcal_rstar]; exact hy_rstar_under)
    let τ_esc : ℝ → ℝ := fun u => (C.chart (α_esc u)) 0
    have hτ_esc_cont : ContinuousOn τ_esc (Set.Icc (0 : ℝ) 1) :=
      (coordCLM4 0).continuous.comp_continuousOn
        (C.chart.continuousOn.comp hα_sm.continuous.continuousOn
          fun u hu => (hα_prop u hu).1.1.1)
    have hτ_esc_anti : StrictAntiOn τ_esc (Set.Icc (0 : ℝ) 1) := by
      intro u₁ hu₁ u₂ hu₂ hlt
      have hst := collarBox_curve_step_bounds4 G.B hα_sm hlt.le
        (fun s hs => (hα_prop s ⟨hu₁.1.trans hs.1, hs.2.trans hu₂.2⟩).1.1.1)
        (fun s hs => ⟨(hα_prop s ⟨hu₁.1.trans hs.1, hs.2.trans hu₂.2⟩).1.1.2.1.1,
          (hα_prop s ⟨hu₁.1.trans hs.1, hs.2.trans hu₂.2⟩).1.1.2.1.2.le⟩)
        (fun s hs => Metric.closedBall_subset_closedBall (by linarith [G.B.hR_pos])
          (hα_prop s ⟨hu₁.1.trans hs.1, hs.2.trans hu₂.2⟩).2.2.1)
        (fun s hs => ⟨(hα_prop s ⟨hu₁.1.trans hs.1, hs.2.trans hu₂.2⟩).2.2.2.1,
          (hα_prop s ⟨hu₁.1.trans hs.1, hs.2.trans hu₂.2⟩).2.2.2.2⟩)
      exact hst.2.1 hlt
    have hτ_μ_lt_3η : (C.chart (G.x_stem (-μ))) 0 < (C.chart (G.x_stem (-3 * η))) 0 := by
      have hseg := stem_seg_in_Ubox4 C h_ext G (a := -3 * η) (b := -μ)
        (by dsimp [η]; rw [G.hr_sp_def]; linarith [G.hh₀_pos])
        (by dsimp [y_minus, y_plus] at hμ_mem; linarith [hμ_mem.2, hη_pos])
        (by linarith [hμ_mem.1])
      exact (localChrono4_collar_bounds4 G.B
        (localChrono4_mono (fun _ hq => hq.1) (Relation.TransGen.single hseg))).2.2.1
    have hex_u_inv : ∀ τ ∈ Set.Icc (τ_esc 1) (τ_esc 0),
        ∃ u ∈ Set.Icc (0 : ℝ) 1, τ_esc u = τ ∧
          ∀ u' ∈ Set.Icc (0 : ℝ) 1, τ_esc u' = τ → u' = u := by
      intro τ hτ
      obtain ⟨u, hu_Icc, hu_eq⟩ :=
        intermediate_value_Icc' zero_le_one hτ_esc_cont hτ
      refine ⟨u, hu_Icc, hu_eq, fun u' hu' hu'_eq => ?_⟩
      rcases lt_trichotomy u' u with hlt | rfl | hgt
      · exact absurd (hu'_eq.trans hu_eq.symm) (ne_of_gt (hτ_esc_anti hu' hu_Icc hlt))
      · rfl
      · exact absurd (hu_eq.trans hu'_eq.symm) (ne_of_gt (hτ_esc_anti hu_Icc hu' hgt))
    let u_inv_esc : ℝ → ℝ := fun τ =>
      if h : τ ∈ Set.Icc (τ_esc 1) (τ_esc 0) then Classical.choose (hex_u_inv τ h) else 1
    have hu_inv_spec : ∀ τ ∈ Set.Icc (τ_esc 1) (τ_esc 0),
        u_inv_esc τ ∈ Set.Icc (0 : ℝ) 1 ∧ τ_esc (u_inv_esc τ) = τ := by
      intro τ hτ
      have hs := Classical.choose_spec (hex_u_inv τ hτ)
      have heq : u_inv_esc τ = Classical.choose (hex_u_inv τ hτ) := by simp only [u_inv_esc, hτ, ↓reduceDIte]
      rw [heq]; exact ⟨hs.1, hs.2.1⟩
    have hu_inv_cont : ContinuousOn u_inv_esc (Set.Icc (τ_esc 1) ((C.chart (σ 0)) 0)) := by
      intro τ₀ hτ₀
      have hτ₀_lt0 : τ₀ < τ_esc 0 := by
        dsimp [τ_esc]; rw [hσ0] at hτ₀; rw [hα0]; exact hτ₀.2.trans_lt hτ_μ_lt_3η
      have hτ₀_full : τ₀ ∈ Set.Icc (τ_esc 1) (τ_esc 0) := ⟨hτ₀.1, hτ₀_lt0.le⟩
      obtain ⟨hu₀_Icc, hu₀_eq⟩ := hu_inv_spec τ₀ hτ₀_full
      let u₀ := u_inv_esc τ₀
      have hu₀_pos : 0 < u₀ := by
        refine lt_of_le_of_ne hu₀_Icc.1 fun heq0 => ?_
        have : τ₀ = τ_esc 0 := by rw [← hu₀_eq]; dsimp [u₀] at heq0; rw [← heq0]
        linarith
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let u₁ : ℝ := max (u₀ / 2) (u₀ - ε / 2)
      have hu₁_lt : u₁ < u₀ := max_lt (by linarith) (by linarith)
      have hu₁_Icc : u₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hu₁_lt.le.trans hu₀_Icc.2⟩
      have hτ₀_lt_u₁ : τ₀ < τ_esc u₁ := by rw [← hu₀_eq]; exact hτ_esc_anti hu₁_Icc hu₀_Icc hu₁_lt
      rcases eq_or_lt_of_le hu₀_Icc.2 with hu₀_eq1 | hu₀_lt1
      · refine ⟨τ_esc u₁ - τ₀, sub_pos.mpr hτ₀_lt_u₁, fun τ hτ hdist => ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        have hτ_lt_u₁ : τ < τ_esc u₁ := by linarith [(abs_lt.mp hdist).2]
        have hτ_full : τ ∈ Set.Icc (τ_esc 1) (τ_esc 0) :=
          ⟨hτ.1, hτ.2.trans (by dsimp [τ_esc]; rw [hα0, hσ0]; exact hτ_μ_lt_3η.le)⟩
        obtain ⟨hu_Icc, hu_eq⟩ := hu_inv_spec τ hτ_full
        have hu_gt_u₁ : u₁ < u_inv_esc τ := by
          by_contra hle; push Not at hle
          have hge := hτ_esc_anti.antitoneOn hu_Icc hu₁_Icc hle
          linarith [hu_eq]
        have h1 : u₀ - ε / 2 ≤ u₁ := le_max_right _ _
        have h2 : u_inv_esc τ ≤ 1 := hu_Icc.2
        have h3 : u₀ = 1 := hu₀_eq1
        rw [abs_lt]; exact ⟨by linarith, by linarith⟩
      · let u₂ : ℝ := min ((u₀ + 1) / 2) (u₀ + ε / 2)
        have hu₀_lt_u₂ : u₀ < u₂ := lt_min (by linarith) (by linarith)
        have hu₂_Icc : u₂ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hu₀_pos.le.trans hu₀_lt_u₂.le, (min_le_left _ _).trans (by linarith)⟩
        have hτ_u₂_lt : τ_esc u₂ < τ₀ := by rw [← hu₀_eq]; exact hτ_esc_anti hu₀_Icc hu₂_Icc hu₀_lt_u₂
        let δ_τ : ℝ := min (τ_esc u₁ - τ₀) (τ₀ - τ_esc u₂)
        refine ⟨δ_τ, lt_min (sub_pos.mpr hτ₀_lt_u₁) (sub_pos.mpr hτ_u₂_lt), fun τ hτ hdist => ?_⟩
        rw [Real.dist_eq] at hdist ⊢
        have hd1 : δ_τ ≤ τ_esc u₁ - τ₀ := min_le_left _ _
        have hd2 : δ_τ ≤ τ₀ - τ_esc u₂ := min_le_right _ _
        have hτ_lt_u₁ : τ < τ_esc u₁ := by linarith [(abs_lt.mp hdist).2]
        have hτ_gt_u₂ : τ_esc u₂ < τ := by linarith [(abs_lt.mp hdist).1]
        have hτ_full : τ ∈ Set.Icc (τ_esc 1) (τ_esc 0) :=
          ⟨hτ.1, hτ.2.trans (by dsimp [τ_esc]; rw [hα0, hσ0]; exact hτ_μ_lt_3η.le)⟩
        obtain ⟨hu_Icc, hu_eq⟩ := hu_inv_spec τ hτ_full
        have hu_gt_u₁ : u₁ < u_inv_esc τ := by
          by_contra hle; push Not at hle
          have hge := hτ_esc_anti.antitoneOn hu_Icc hu₁_Icc hle
          linarith [hu_eq]
        have hu_lt_u₂ : u_inv_esc τ < u₂ := by
          by_contra hge; push Not at hge
          have hle := hτ_esc_anti.antitoneOn hu₂_Icc hu_Icc hge
          linarith [hu_eq]
        have h1 : u₀ - ε / 2 ≤ u₁ := le_max_right _ _
        have h2 : u₂ ≤ u₀ + ε / 2 := min_le_right _ _
        rw [abs_lt]; exact ⟨by linarith, by linarith⟩
    obtain ⟨G_esc, hG_esc_fam⟩ := exists_upward_gronwall_shift_family4 G.B hα_sm
      (fun u hu => (hα_prop u hu).1.1)
      (fun u hu => (hα_prop u hu).2.2.1)
      (fun u hu => ⟨(hα_prop u hu).2.2.2.1, (hα_prop u hu).2.2.2.2⟩)
    let u_cut : ℝ → ℝ := fun r => u_inv_esc ((C.chart (σ r)) 0)
    let x_tgt : ℝ → Vec3 := fun r => spatialProj4 (C.chart (σ r))
    have hτ_σ_mem : ∀ r ∈ Set.Icc 0 r_star,
        (C.chart (σ r)) 0 ∈ Set.Icc (τ_esc 1) ((C.chart (σ 0)) 0) := by
      intro r hr
      refine ⟨?_, (hσ_collar 0 r le_rfl hr.1 (hr.2.trans hr_star_Icc.2)).1⟩
      dsimp [τ_esc]; rw [hα1]
      exact (hσ_collar r r_star hr.1 hr.2 hr_star_Icc.2).1
    have hu_cut_spec : ∀ r ∈ Set.Icc 0 r_star,
        u_cut r ∈ Set.Ioc (0 : ℝ) 1 ∧ τ_esc (u_cut r) = (C.chart (σ r)) 0 := by
      intro r hr
      have hmem := hτ_σ_mem r hr
      have hfull : (C.chart (σ r)) 0 ∈ Set.Icc (τ_esc 1) (τ_esc 0) :=
        ⟨hmem.1, hmem.2.trans (by dsimp [τ_esc]; rw [hα0, hσ0]; exact hτ_μ_lt_3η.le)⟩
      obtain ⟨hu_Icc, hu_eq⟩ := hu_inv_spec _ hfull
      have hu_pos : 0 < u_cut r := by
        refine lt_of_le_of_ne hu_Icc.1 fun heq0 => ?_
        have : (C.chart (σ r)) 0 = τ_esc 0 := by rw [← hu_eq]; dsimp [u_cut] at heq0; rw [← heq0]
        have hlt : (C.chart (σ 0)) 0 < τ_esc 0 := by dsimp [τ_esc]; rw [hα0, hσ0]; exact hτ_μ_lt_3η
        linarith [hmem.2]
      exact ⟨⟨hu_pos, hu_Icc.2⟩, hu_eq⟩
    have hchart_σ_cont : ContinuousOn (fun r : ℝ => C.chart (σ r)) (Set.Icc 0 r_star) :=
      C.chart.continuousOn.comp (hσ_cont.mono (Set.Icc_subset_Icc_right hr_star_Icc.2))
        fun r hr => (hσ_box r ⟨hr.1, hr.2.trans hr_star_Icc.2⟩).1
    have hu_cut_cont : ContinuousOn u_cut (Set.Icc 0 r_star) :=
      hu_inv_cont.comp ((coordCLM4 0).continuous.comp_continuousOn hchart_σ_cont) hτ_σ_mem
    have hx_tgt_cont : ContinuousOn x_tgt (Set.Icc 0 r_star) :=
      continuous_spatialProj4.comp_continuousOn hchart_σ_cont
    have hη_sep_small : ∀ r ∈ Set.Icc 0 r_star,
        collarLogWeight4 G.B ((C.chart (α_esc (u_cut r))) 0) *
          ‖x_tgt r - spatialProj4 (C.chart (α_esc (u_cut r)))‖ ≤ η_cap_sep := by
      intro r hr
      obtain ⟨hu_Ioc, hτ_eq_r⟩ := hu_cut_spec r hr
      change collarLogWeight4 G.B (τ_esc (u_cut r)) * _ ≤ _
      rw [hτ_eq_r]
      let τ_r := (C.chart (σ r)) 0
      have hτ_r_pos : 0 < τ_r := (hσ_box r ⟨hr.1, hr.2.trans hr_star_Icc.2⟩).2.1.1
      have hτ_r_hi : τ_r ≤ (C.chart (G.x_stem (-μ))) 0 := by
        rw [← hσ0]; exact (hτ_σ_mem r hr).2
      have hτ_r_le1 : τ_r ≤ 1 :=
        (hσ_box r ⟨hr.1, hr.2.trans hr_star_Icc.2⟩).2.1.2.le.trans
          (G.B.hT₁_le_quarter.trans (by norm_num))
      have hdr_σ := (hσ_collar r r_star hr.1 hr.2 hr_star_Icc.2).2
      have hdr_α := (collarBox_curve_step_bounds4 G.B hα_sm hu_Ioc.2
        (fun s hs => (hα_prop s ⟨hu_Ioc.1.le.trans hs.1, hs.2⟩).1.1.1)
        (fun s hs => ⟨(hα_prop s ⟨hu_Ioc.1.le.trans hs.1, hs.2⟩).1.1.2.1.1,
          (hα_prop s ⟨hu_Ioc.1.le.trans hs.1, hs.2⟩).1.1.2.1.2.le⟩)
        (fun s hs => Metric.closedBall_subset_closedBall (by linarith [G.B.hR_pos])
          (hα_prop s ⟨hu_Ioc.1.le.trans hs.1, hs.2⟩).2.2.1)
        (fun s hs => ⟨(hα_prop s ⟨hu_Ioc.1.le.trans hs.1, hs.2⟩).2.2.2.1,
          (hα_prop s ⟨hu_Ioc.1.le.trans hs.1, hs.2⟩).2.2.2.2⟩)).2.2
      rw [hα1] at hdr_α
      change ‖spatialProj4 (C.chart (σ r_star)) - spatialProj4 (C.chart (α_esc (u_cut r)))‖ ≤
        (G.B.C_speed / G.B.δ₀) *
          (Real.rpow (τ_esc (u_cut r)) G.B.δ₀ - Real.rpow ((C.chart (σ r_star)) 0) G.B.δ₀) at hdr_α
      rw [hτ_eq_r] at hdr_α
      have htri : ‖x_tgt r - spatialProj4 (C.chart (α_esc (u_cut r)))‖ ≤
          ‖spatialProj4 (C.chart (σ r_star)) - x_tgt r‖ +
            ‖spatialProj4 (C.chart (σ r_star)) - spatialProj4 (C.chart (α_esc (u_cut r)))‖ := by
        dsimp [x_tgt]
        have heq : spatialProj4 (C.chart (σ r)) - spatialProj4 (C.chart (α_esc (u_cut r))) =
            -(spatialProj4 (C.chart (σ r_star)) - spatialProj4 (C.chart (σ r))) +
              (spatialProj4 (C.chart (σ r_star)) - spatialProj4 (C.chart (α_esc (u_cut r)))) := by
          abel
        rw [heq, ← norm_neg (spatialProj4 (C.chart (σ r_star)) - _)]
        exact norm_add_le _ _
      have hrp_end_nn : 0 ≤ (G.B.C_speed / G.B.δ₀) * Real.rpow ((C.chart (σ r_star)) 0) G.B.δ₀ :=
        mul_nonneg (div_pos (collarBox_C_speed_pos G.B) G.B.hδ₀_pos).le
          (Real.rpow_nonneg (hσ_box r_star hr_star_Icc).2.1.1.le _)
      have hX_le2 : ‖x_tgt r - spatialProj4 (C.chart (α_esc (u_cut r)))‖ ≤
          2 * (G.B.C_speed / G.B.δ₀) * Real.rpow τ_r G.B.δ₀ := by
        dsimp [x_tgt, τ_r] at *; linarith [htri, hdr_σ, hdr_α, hrp_end_nn]
      rw [collarLogWeight4_eq_abs G.B hτ_r_pos hτ_r_le1]
      have hlog_rp := log_rpow_small_bound G.B.hδ₀_pos hτ_r_pos hτ_r_le1
      have hrp_mono : Real.rpow τ_r (G.B.δ₀ / 2) ≤
          Real.rpow ((C.chart (G.x_stem (-μ))) 0) (G.B.δ₀ / 2) :=
        Real.rpow_le_rpow hτ_r_pos.le hτ_r_hi (half_pos G.B.hδ₀_pos).le
      calc (G.B.C_M * (1 + |Real.log τ_r|)) *
            ‖x_tgt r - spatialProj4 (C.chart (α_esc (u_cut r)))‖
          ≤ (G.B.C_M * (1 + |Real.log τ_r|)) *
              (2 * (G.B.C_speed / G.B.δ₀) * Real.rpow τ_r G.B.δ₀) :=
            mul_le_mul_of_nonneg_left hX_le2 (mul_nonneg G.B.hC_M_pos.le (by positivity))
        _ = 2 * G.B.C_M * (G.B.C_speed / G.B.δ₀) *
              ((1 + |Real.log τ_r|) * Real.rpow τ_r G.B.δ₀) := by ring
        _ ≤ 2 * G.B.C_M * (G.B.C_speed / G.B.δ₀) *
              ((1 + 2 / G.B.δ₀) * Real.rpow τ_r (G.B.δ₀ / 2)) :=
            mul_le_mul_of_nonneg_left hlog_rp
              (mul_nonneg (mul_nonneg (by norm_num) G.B.hC_M_pos.le)
                (div_pos (collarBox_C_speed_pos G.B) G.B.hδ₀_pos).le)
        _ = C_env2 * Real.rpow τ_r (G.B.δ₀ / 2) := by dsimp [C_env2]; ring
        _ ≤ C_env2 * Real.rpow ((C.chart (G.x_stem (-μ))) 0) (G.B.δ₀ / 2) :=
            mul_le_mul_of_nonneg_left hrp_mono hC_env2_pos.le
        _ ≤ η_cap_sep := hn_μ_cap.le
    obtain ⟨Γ, _, hΓ_cont, hΓ_sm, hΓ_causal, hΓ_top, hΓ_zero_shift, hΓ_prox⟩ :=
      hG_esc_fam hr_star_pos.le hδ_tol_pos hu_cut_cont
        (fun r hr => (hu_cut_spec r hr).1) hx_tgt_cont hη_sep_small
    have hu_rstar_1 : u_cut r_star = 1 := by
      have hfull : (C.chart (σ r_star)) 0 ∈ Set.Icc (τ_esc 1) (τ_esc 0) :=
        ⟨by dsimp [τ_esc]; rw [hα1],
          (hτ_σ_mem r_star ⟨hr_star_pos.le, le_rfl⟩).2.trans
            (by dsimp [τ_esc]; rw [hα0, hσ0]; exact hτ_μ_lt_3η.le)⟩
      symm
      refine (Classical.choose_spec (hex_u_inv _ hfull)).2.2 1 ⟨zero_le_one, le_rfl⟩
        (by dsimp [τ_esc]; rw [hα1]) |> fun h => ?_
      simp only [u_cut, u_inv_esc, hfull, ↓reduceDIte]; exact h
    have hΓ_in_U : ∀ r ∈ Set.Icc 0 r_star, ∀ v ∈ Set.Icc (0 : ℝ) 1, Γ r v ∈ U_box := by
      refine gronwall_family_stays_in_Ubox4 C h_ext G hr_star_pos.le
        hΓ_cont hΓ_sm hΓ_causal ?_ ?_ ?_
      · -- At r = r_star: u_cut r_star = 1 and x_tgt r_star = X(σ r_star) = X(α_esc 1), so Γ r_star = α_esc!
        intro v hv
        rw [hΓ_zero_shift r_star ⟨hr_star_pos.le, le_rfl⟩
          (by rw [hu_rstar_1, hα1]) v hv, hu_rstar_1, mul_one]
        exact (hα_prop v hv).1
      · -- At v = 0: within δ_tol ≤ δ_st3 of G.x_stem (-3 η), so in V_start3!
        intro r hr
        have hpr0 := hΓ_prox r hr 0 ⟨le_rfl, zero_le_one⟩
        rw [zero_mul, hα0] at hpr0
        have hV0 := (hδ_st3_ball (by
          rw [Metric.mem_ball, dist_eq_norm]
          exact hpr0.2.trans_le (min_le_right _ _))).2
        rw [Set.mem_preimage, C.chart.left_inv (hΓ_causal r hr 0 ⟨le_rfl, zero_le_one⟩).1.1] at hV0
        exact ⟨hV0.1, hV0.2.2.1, hV0.2.2.2.le⟩
      · -- At v = 1: Γ r 1 = σ r ∈ U_box with y_0(σ r) ≤ η / 6 ≤ G.h₀!
        intro r hr
        have htop_r := hΓ_top r hr
        change C.chart (Γ r 1) = joinTimeSpatial4 (τ_esc (u_cut r)) (x_tgt r) at htop_r
        rw [(hu_cut_spec r hr).2] at htop_r
        dsimp [x_tgt] at htop_r
        rw [joinTimeSpatial4_spatialProj4] at htop_r
        have hΓ1_eq : Γ r 1 = σ r := by
          have h1 := congrArg C.chart.symm htop_r
          rw [C.chart.left_inv (hΓ_causal r hr 1 ⟨zero_le_one, le_rfl⟩).1.1,
            C.chart.left_inv (hσ_box r ⟨hr.1, hr.2.trans hr_star_Icc.2⟩).1] at h1
          exact h1
        rw [hΓ1_eq]
        refine ⟨hall_U_upto r hr, ?_⟩
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · rw [hcal_rstar, hy_upper_eq]
          dsimp [η]; rw [G.hr_sp_def]
          linarith [G.hh₀_pos, norm_nonneg (spatialProj4 y_star)]
        · have hWr := (hbefore_W r ⟨hr.1, hlt⟩).2
          dsimp [diamondStar4, η] at hWr; rw [G.hr_sp_def] at hWr
          linarith [hWr.2, G.hh₀_pos, norm_nonneg (spatialProj4 (G.c_al (ι (σ r))))]
    have hΓ0_low : (G.c_al (ι (Γ 0 0))) 0 <
        -y_plus + (5 / 6 : ℝ) * ‖spatialProj4 (G.c_al (ι (Γ 0 0)))‖ := by
      have hpr00 := hΓ_prox 0 ⟨le_rfl, hr_star_pos.le⟩ 0 ⟨le_rfl, zero_le_one⟩
      rw [zero_mul, hα0] at hpr00
      have hV00 := (hδ_st3_ball (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hpr00.2.trans_le (min_le_right _ _))).2
      rw [Set.mem_preimage, C.chart.left_inv (hΓ_causal 0 ⟨le_rfl, hr_star_pos.le⟩ 0 ⟨le_rfl, zero_le_one⟩).1.1] at hV00
      exact hV00.2.1
    have hΓ01_stem : Γ 0 1 = G.x_stem (-μ) := by
      have htop0 := hΓ_top 0 ⟨le_rfl, hr_star_pos.le⟩
      change C.chart (Γ 0 1) = joinTimeSpatial4 (τ_esc (u_cut 0)) (x_tgt 0) at htop0
      rw [(hu_cut_spec 0 ⟨le_rfl, hr_star_pos.le⟩).2] at htop0
      dsimp [x_tgt] at htop0
      rw [joinTimeSpatial4_spatialProj4] at htop0
      have h1 := congrArg C.chart.symm htop0
      rw [C.chart.left_inv (hΓ_causal 0 ⟨le_rfl, hr_star_pos.le⟩ 1 ⟨zero_le_one, le_rfl⟩).1.1,
        C.chart.left_inv (hσ_box 0 ⟨le_rfl, hR_pos.le⟩).1, hσ0] at h1
      exact h1
    obtain ⟨v_hit, hv_hit_Icc, hv_hit_K⟩ :=
      hK_sep_curve (hΓ_sm 0 ⟨le_rfl, hr_star_pos.le⟩)
        (fun v hv => ⟨hΓ_in_U 0 ⟨le_rfl, hr_star_pos.le⟩ v hv,
          (hΓ_causal 0 ⟨le_rfl, hr_star_pos.le⟩ v hv).2.1,
          (hΓ_causal 0 ⟨le_rfl, hr_star_pos.le⟩ v hv).2.2⟩)
        hΓ0_low ⟨μ, hμ_mem, hΓ01_stem⟩
    have hprox_hit := (hΓ_prox 0 ⟨le_rfl, hr_star_pos.le⟩ v_hit hv_hit_Icc).2
    have hu0_Ioc := (hu_cut_spec 0 ⟨le_rfl, hr_star_pos.le⟩).1
    have hvu0_Icc : v_hit * u_cut 0 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hv_hit_Icc.1 hu0_Ioc.1.le, (mul_le_of_le_one_left hu0_Ioc.1.le hv_hit_Icc.2).trans hu0_Ioc.2⟩
    have hmem_th : C.chart (α_esc (v_hit * u_cut 0)) ∈ Metric.thickening δ_K K_chart := by
      rw [Metric.mem_thickening_iff]
      refine ⟨C.chart (Γ 0 v_hit), ⟨Γ 0 v_hit, hv_hit_K, rfl⟩, ?_⟩
      rw [dist_comm, dist_eq_norm]
      exact hprox_hit.trans_le (min_le_left _ _)
    have hW99_hit := (hδ_K_sub hmem_th).2
    rw [Set.mem_preimage, C.chart.left_inv (hα_prop (v_hit * u_cut 0) hvu0_Icc).1.1.1] at hW99_hit
    exact (hα_prop (v_hit * u_cut 0) hvu0_Icc).2.1 hW99_hit
  have h_all_under : ∀ r ∈ Set.Icc 0 R_end,
      (G.c_al (ι (σ r))) 0 < G.f (spatialProj4 (G.c_al (ι (σ r)))) := by
    refine under_graph_of_continuous_path4 C h_ext G hR_pos.le hσ_cont
      (fun r hr => (h_all_Wη r hr).1.2.1)
      (fun r hr => ?_)
      ⟨le_rfl, hR_pos.le⟩ ?_
    · rw [Metric.mem_closedBall, dist_zero_right]
      have hD := (h_all_Wη r hr).2
      have : ‖spatialProj4 (G.c_al (ι (σ r)))‖ ≤ (19 / 24 : ℝ) * η := by
        dsimp [diamondStar4] at hD; linarith [hD.1, hD.2]
      dsimp [η] at this; linarith [G.hr_sp_pos]
    · rw [hσ0, (G.hstem_inner (-μ) hμ_stem_mem).2.2.1, joinTimeSpatial4_zero,
        spatialProj4_joinTimeSpatial4, G.hf_zero]
      linarith [hμ_mem.1]
  exact fun r hr => ⟨h_all_Wη r hr, h_all_under r hr⟩

/-! ### 5. Inductive Path Extraction and Main Cylinder Confinement Theorem -/

/-- Every `localChrono4 g T G.B.openBox p q` chain yields a continuous path `σ : [0, R_end] → M`
satisfying the `(6 / 5)`-cone and sub-ballistic collar hypotheses of
`exists_mu_diamondStar_confinement4`. -/
lemma exists_confined_path_of_localChrono4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext)
    {p q : M} (hch : localChrono4 g T G.B.openBox p q) :
    let U_box : Set M := boxBoundaryOverlap4 C h_ext G
    ∃ (R_end : ℝ) (σ : ℝ → M),
      0 < R_end ∧
      ContinuousOn σ (Set.Icc 0 R_end) ∧
      σ 0 = p ∧
      σ R_end = q ∧
      (∀ r ∈ Set.Icc 0 R_end, σ r ∈ G.B.openBox) ∧
      (∀ r ∈ Set.Icc 0 R_end,
        (∀ t ∈ Set.Icc 0 r, σ t ∈ U_box) →
          (G.c_al (ι (σ 0))) 0 ≤ (G.c_al (ι (σ r))) 0 ∧
          ‖spatialProj4 (G.c_al (ι (σ r))) - spatialProj4 (G.c_al (ι (σ 0)))‖ ≤
            (6 / 5 : ℝ) * ((G.c_al (ι (σ r))) 0 - (G.c_al (ι (σ 0))) 0)) ∧
      (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ ≤ r₂ → r₂ ≤ R_end →
        (C.chart (σ r₂)) 0 ≤ (C.chart (σ r₁)) 0 ∧
        ‖spatialProj4 (C.chart (σ r₂)) - spatialProj4 (C.chart (σ r₁))‖ ≤
          (G.B.C_speed / G.B.δ₀) *
            (Real.rpow ((C.chart (σ r₁)) 0) G.B.δ₀ -
              Real.rpow ((C.chart (σ r₂)) 0) G.B.δ₀)) := by
  intro U_box
  have hseg_to_path : ∀ {a b : M}, SmoothTimelikeSeg4 g T G.B.openBox a b →
      ∃ β : ℝ → M,
        ContinuousOn β (Set.Icc (0 : ℝ) 1) ∧
        β 0 = a ∧ β 1 = b ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, β s ∈ G.B.openBox) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          (∀ t ∈ Set.Icc (0 : ℝ) s, β t ∈ U_box) →
            (G.c_al (ι (β 0))) 0 ≤ (G.c_al (ι (β s))) 0 ∧
            ‖spatialProj4 (G.c_al (ι (β s))) - spatialProj4 (G.c_al (ι (β 0)))‖ ≤
              (6 / 5 : ℝ) * ((G.c_al (ι (β s))) 0 - (G.c_al (ι (β 0))) 0)) ∧
        (∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 →
          (C.chart (β s₂)) 0 ≤ (C.chart (β s₁)) 0 ∧
          ‖spatialProj4 (C.chart (β s₂)) - spatialProj4 (C.chart (β s₁))‖ ≤
            (G.B.C_speed / G.B.δ₀) *
              (Real.rpow ((C.chart (β s₁)) 0) G.B.δ₀ -
                Real.rpow ((C.chart (β s₂)) 0) G.B.δ₀)) := by
    intro a b ⟨β, hβ_sm, h0, h1, hprop⟩
    refine ⟨β, hβ_sm.continuous.continuousOn, h0, h1, fun s hs => (hprop s hs).1, ?_, ?_⟩
    · intro s hs hall_U
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simp
      · -- Reparametrize β on [0, s] to [0, 1] inside U_box
        let γ_s : ℝ → M := fun u => β (0 + u * (s - 0))
        have hγ_sm : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ_s :=
          hβ_sm.comp (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff
        have hseg_s : SmoothTimelikeSeg4 g T U_box (β 0) (β s) := by
          refine ⟨γ_s, hγ_sm, by simp [γ_s], by simp [γ_s], fun u hu => ?_⟩
          have hsu_Icc : 0 + u * (s - 0) ∈ Set.Icc (0 : ℝ) s :=
            ⟨by nlinarith [hu.1, hs_pos], by nlinarith [hu.2, hs_pos]⟩
          have hsu_01 : 0 + u * (s - 0) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨hsu_Icc.1, hsu_Icc.2.trans hs.2⟩
          have hvel := curveVelocity_affine_reparam4 hβ_sm 0 s u
          obtain ⟨_, htime, hfut⟩ := hprop _ hsu_01
          refine ⟨hall_U _ hsu_Icc, ?_, ?_⟩
          · dsimp [γ_s]; rw [hvel]
            simp only [sub_zero]
            rw [map_smul, g.symmetric, map_smul]
            simp only [smul_eq_mul]
            exact mul_neg_of_pos_of_neg hs_pos (mul_neg_of_pos_of_neg hs_pos htime)
          · dsimp [γ_s]; rw [hvel]
            simp only [sub_zero, map_smul, smul_eq_mul]
            exact mul_neg_of_pos_of_neg hs_pos hfut
        obtain ⟨hlt, hsl⟩ := seg_cone_bound_in_Ubox4 C h_ext G hseg_s
        exact ⟨hlt.le, hsl⟩
    · intro s₁ s₂ hs₁ hs₁₂ hs₂
      have hst := collarBox_curve_step_bounds4 G.B hβ_sm hs₁₂
        (fun t ht => (hprop t ⟨hs₁.trans ht.1, ht.2.trans hs₂⟩).1.1)
        (fun t ht => ⟨(hprop t ⟨hs₁.trans ht.1, ht.2.trans hs₂⟩).1.2.1.1,
          (hprop t ⟨hs₁.trans ht.1, ht.2.trans hs₂⟩).1.2.1.2.le⟩)
        (fun t ht => Metric.ball_subset_closedBall (Metric.ball_subset_ball
          (by linarith [G.B.hR_pos]) (hprop t ⟨hs₁.trans ht.1, ht.2.trans hs₂⟩).1.2.2))
        (fun t ht => ⟨(hprop t ⟨hs₁.trans ht.1, ht.2.trans hs₂⟩).2.1,
          (hprop t ⟨hs₁.trans ht.1, ht.2.trans hs₂⟩).2.2⟩)
      exact ⟨hst.1, hst.2.2⟩
  induction hch with
  | @single q_end hs =>
    obtain ⟨β, hc, h0, h1, hbox, hcone, hcol⟩ := hseg_to_path hs
    exact ⟨1, β, zero_lt_one, hc, h0, h1, hbox, hcone, hcol⟩
  | @tail r_mid q_end _ hlast ih =>
    rcases ih with ⟨R, σ₁, hR_pos, hσ₁_cont, hσ₁_0, hσ₁_R, hσ₁_box, hσ₁_cone, hσ₁_col⟩
    obtain ⟨β, hβ_cont, hβ0, hβ1, hβ_box, hβ_cone, hβ_col⟩ := hseg_to_path hlast
    let σ₂ : ℝ → M := fun r => if r ≤ R then σ₁ r else β (r - R)
    have hσ₂_on1 : ∀ r ∈ Set.Icc 0 R, σ₂ r = σ₁ r := fun r hr => by
      simp only [σ₂, hr.2, ↓reduceIte]
    have hσ₂_on2 : ∀ r ∈ Set.Icc R (R + 1), σ₂ r = β (r - R) := by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · simp only [σ₂, le_rfl, ↓reduceIte, sub_self, hσ₁_R, hβ0]
      · have hnot : ¬(r ≤ R) := not_le.mpr hgt
        simp only [σ₂, hnot, ↓reduceIte]
    refine ⟨R + 1, σ₂, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      change Tendsto σ₂ (nhdsWithin t (Set.Icc 0 (R + 1))) (𝓝 (σ₂ t))
      rw [Filter.tendsto_def]
      intro V hV
      change ∀ᶠ y in nhdsWithin t (Set.Icc 0 (R + 1)), σ₂ y ∈ V
      rcases lt_trichotomy t R with ht_lt | ht_eq | ht_gt
      · have h1 : ∀ᶠ y in nhdsWithin t (Set.Icc 0 R), σ₁ y ∈ V :=
          (hσ₁_cont t ⟨ht.1, ht_lt.le⟩).eventually (by rwa [hσ₂_on1 t ⟨ht.1, ht_lt.le⟩] at hV)
        rw [eventually_nhdsWithin_iff] at h1 ⊢
        filter_upwards [h1, isOpen_Iio.mem_nhds ht_lt] with y hy1 hy_lt hy_Icc
        rw [hσ₂_on1 y ⟨hy_Icc.1, hy_lt.le⟩]
        exact hy1 ⟨hy_Icc.1, hy_lt.le⟩
      · rw [ht_eq] at hV ⊢
        have h1 : ∀ᶠ y in nhdsWithin R (Set.Icc 0 R), σ₁ y ∈ V :=
          (hσ₁_cont R ⟨hR_pos.le, le_rfl⟩).eventually (by rwa [hσ₂_on1 R ⟨hR_pos.le, le_rfl⟩] at hV)
        have hβ_sh : ContinuousOn (fun r : ℝ => β (r - R)) (Set.Icc R (R + 1)) :=
          hβ_cont.comp (continuous_id.sub continuous_const).continuousOn
            fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have h2 : ∀ᶠ y in nhdsWithin R (Set.Icc R (R + 1)), β (y - R) ∈ V :=
          (hβ_sh R ⟨le_rfl, by linarith⟩).eventually (by rwa [hσ₂_on2 R ⟨le_rfl, by linarith⟩] at hV)
        rw [eventually_nhdsWithin_iff] at h1 h2 ⊢
        filter_upwards [h1, h2] with y hy1 hy2 hy_Icc
        by_cases hy_le : y ≤ R
        · rw [hσ₂_on1 y ⟨hy_Icc.1, hy_le⟩]; exact hy1 ⟨hy_Icc.1, hy_le⟩
        · push Not at hy_le
          rw [hσ₂_on2 y ⟨hy_le.le, hy_Icc.2⟩]; exact hy2 ⟨hy_le.le, hy_Icc.2⟩
      · have hβ_sh : ContinuousOn (fun r : ℝ => β (r - R)) (Set.Icc R (R + 1)) :=
          hβ_cont.comp (continuous_id.sub continuous_const).continuousOn
            fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have h2 : ∀ᶠ y in nhdsWithin t (Set.Icc R (R + 1)), β (y - R) ∈ V :=
          (hβ_sh t ⟨ht_gt.le, ht.2⟩).eventually (by rwa [hσ₂_on2 t ⟨ht_gt.le, ht.2⟩] at hV)
        rw [eventually_nhdsWithin_iff] at h2 ⊢
        filter_upwards [h2, isOpen_Ioi.mem_nhds ht_gt] with y hy2 hy_gt hy_Icc
        rw [hσ₂_on2 y ⟨hy_gt.le, hy_Icc.2⟩]
        exact hy2 ⟨hy_gt.le, hy_Icc.2⟩
    · rw [hσ₂_on1 0 ⟨le_rfl, hR_pos.le⟩, hσ₁_0]
    · rw [hσ₂_on2 (R + 1) ⟨by linarith, le_rfl⟩, add_sub_cancel_left, hβ1]
    · intro r hr
      by_cases hrR : r ≤ R
      · rw [hσ₂_on1 r ⟨hr.1, hrR⟩]; exact hσ₁_box r ⟨hr.1, hrR⟩
      · push Not at hrR
        rw [hσ₂_on2 r ⟨hrR.le, hr.2⟩]; exact hβ_box (r - R) ⟨by linarith, by linarith [hr.2]⟩
    · intro r hr hall_U
      by_cases hrR : r ≤ R
      · rw [hσ₂_on1 r ⟨hr.1, hrR⟩, hσ₂_on1 0 ⟨le_rfl, hR_pos.le⟩]
        exact hσ₁_cone r ⟨hr.1, hrR⟩ fun t ht => by
          rw [← hσ₂_on1 t ⟨ht.1, ht.2.trans hrR⟩]; exact hall_U t ht
      · push Not at hrR
        obtain ⟨hy1, hsl1⟩ := hσ₁_cone R ⟨hR_pos.le, le_rfl⟩ fun t ht => by
          rw [← hσ₂_on1 t ht]; exact hall_U t ⟨ht.1, ht.2.trans hrR.le⟩
        obtain ⟨hy2, hsl2⟩ := hβ_cone (r - R) ⟨by linarith, by linarith [hr.2]⟩ fun s hs => by
          have hr_mem : R + s ∈ Set.Icc 0 r := ⟨by linarith [hR_pos, hs.1], by linarith [hs.2]⟩
          have h_eq := hσ₂_on2 (R + s) ⟨by linarith [hs.1], by linarith [hs.2, hr.2]⟩
          rw [add_sub_cancel_left] at h_eq
          rw [← h_eq]; exact hall_U (R + s) hr_mem
        rw [hσ₂_on2 r ⟨hrR.le, hr.2⟩, hσ₂_on1 0 ⟨le_rfl, hR_pos.le⟩]
        rw [hσ₁_R, ← hβ0] at hy1 hsl1
        refine ⟨hy1.trans hy2, ?_⟩
        have htri : ‖spatialProj4 (G.c_al (ι (β (r - R)))) - spatialProj4 (G.c_al (ι (σ₁ 0)))‖ ≤
            ‖spatialProj4 (G.c_al (ι (β (r - R)))) - spatialProj4 (G.c_al (ι (β 0)))‖ +
              ‖spatialProj4 (G.c_al (ι (β 0))) - spatialProj4 (G.c_al (ι (σ₁ 0)))‖ := by
          have heq : spatialProj4 (G.c_al (ι (β (r - R)))) - spatialProj4 (G.c_al (ι (σ₁ 0))) =
              (spatialProj4 (G.c_al (ι (β (r - R)))) - spatialProj4 (G.c_al (ι (β 0)))) +
                (spatialProj4 (G.c_al (ι (β 0))) - spatialProj4 (G.c_al (ι (σ₁ 0)))) := by abel
          rw [heq]; exact norm_add_le _ _
        linarith [htri, hsl1, hsl2]
    · intro r₁ r₂ hr₁ hr₁₂ hr₂
      by_cases h2R : r₂ ≤ R
      · rw [hσ₂_on1 r₁ ⟨hr₁, hr₁₂.trans h2R⟩, hσ₂_on1 r₂ ⟨hr₁.trans hr₁₂, h2R⟩]
        exact hσ₁_col r₁ r₂ hr₁ hr₁₂ h2R
      · push Not at h2R
        by_cases h1R : R ≤ r₁
        · rw [hσ₂_on2 r₁ ⟨h1R, hr₁₂.trans hr₂⟩, hσ₂_on2 r₂ ⟨h2R.le, hr₂⟩]
          exact hβ_col (r₁ - R) (r₂ - R) (by linarith) (by linarith) (by linarith)
        · push Not at h1R
          obtain ⟨hτ1, hdr1⟩ := hσ₁_col r₁ R hr₁ h1R.le le_rfl
          obtain ⟨hτ2, hdr2⟩ := hβ_col 0 (r₂ - R) le_rfl (by linarith) (by linarith)
          rw [hσ₂_on1 r₁ ⟨hr₁, h1R.le⟩, hσ₂_on2 r₂ ⟨h2R.le, hr₂⟩]
          rw [hσ₁_R, ← hβ0] at hτ1 hdr1
          refine ⟨hτ2.trans hτ1, ?_⟩
          have htri : ‖spatialProj4 (C.chart (β (r₂ - R))) - spatialProj4 (C.chart (σ₁ r₁))‖ ≤
              ‖spatialProj4 (C.chart (β (r₂ - R))) - spatialProj4 (C.chart (β 0))‖ +
                ‖spatialProj4 (C.chart (β 0)) - spatialProj4 (C.chart (σ₁ r₁))‖ := by
            have heq : spatialProj4 (C.chart (β (r₂ - R))) - spatialProj4 (C.chart (σ₁ r₁)) =
                (spatialProj4 (C.chart (β (r₂ - R))) - spatialProj4 (C.chart (β 0))) +
                  (spatialProj4 (C.chart (β 0)) - spatialProj4 (C.chart (σ₁ r₁))) := by abel
            rw [heq]; exact norm_add_le _ _
          linarith [htri, hdr1, hdr2]

set_option maxHeartbeats 600000 in
/-- **Main Cylinder Confinement Theorem (`exists_collarCylinder_in_underGraph4`):**
Around a sub-ballistic stem point `x_center ∈ closedBall G.x_star (G.B.R_star / 2)`, there exists
a non-empty collar cylinder `(0, τ_cyl] × closedBall x_center δ_cyl` mapped into `B.openBox` and
under `G.c_al ∘ ι` into `{-G.h₀ / 5 < y₀ < G.f(z), ‖z‖ ≤ G.r_sp / 2}`. -/
theorem exists_collarCylinder_in_underGraph4
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
    {g : LorentzianMetric I₄ M} {T : TimeOrientation g}
    (C : AsymptoticallyKasnerCollar4 g T)
    {M_ext : Type*} [TopologicalSpace M_ext] [T2Space M_ext]
    [ChartedSpace Vec4 M_ext] [IsManifold I₄ ∞ M_ext] [ConnectedSpace M_ext]
    {g_ext : ContinuousLorentzianMetric4 M_ext} {ι : M → M_ext}
    (h_ext : IsProperC0Extension4 g g_ext ι)
    {p_ext : M_ext} (G : FirstExitBoxGraph4 C g_ext ι p_ext) :
    ∃ (x_center : Vec3) (τ_cyl δ_cyl : ℝ),
      0 < τ_cyl ∧ τ_cyl ≤ G.B.T₁ / 2 ∧
      0 < δ_cyl ∧
      Metric.closedBall x_center δ_cyl ⊆ Metric.closedBall G.x_star G.B.R_star ∧
      ∀ τ ∈ Set.Ioc 0 τ_cyl, ∀ x ∈ Metric.closedBall x_center δ_cyl,
        joinTimeSpatial4 τ x ∈ C.chart.target ∧
        C.chart.symm (joinTimeSpatial4 τ x) ∈ G.B.openBox ∧
        ι (C.chart.symm (joinTimeSpatial4 τ x)) ∈ G.c_al.source ∧
        ‖spatialProj4 (G.c_al (ι (C.chart.symm (joinTimeSpatial4 τ x))))‖ ≤ G.r_sp / 2 ∧
        -G.h₀ / 5 < (G.c_al (ι (C.chart.symm (joinTimeSpatial4 τ x)))) 0 ∧
        (G.c_al (ι (C.chart.symm (joinTimeSpatial4 τ x)))) 0 <
          G.f (spatialProj4 (G.c_al (ι (C.chart.symm (joinTimeSpatial4 τ x))))) := by
  let η : ℝ := G.r_sp / 4
  let y_plus : ℝ := η / 64
  let y_minus : ℝ := y_plus / 4
  have hη_pos : 0 < η := by dsimp [η]; linarith [G.hr_sp_pos]
  have hyp_lt_h₀ : y_plus < G.h₀ / 1000 := by
    dsimp [y_plus, η]; rw [G.hr_sp_def]; linarith [G.hh₀_pos]
  obtain ⟨μ, hμ_mem, hμ_conf⟩ := exists_mu_diamondStar_confinement4 C h_ext G
  have hμ_half_mem : -μ / 2 ∈ Set.Ico (-4 * G.h₀) 0 :=
    ⟨by dsimp only [y_plus, η] at hyp_lt_h₀; linarith [hμ_mem.2, hyp_lt_h₀, G.hh₀_pos],
      by linarith [hμ_mem.1]⟩
  let p_center : M := G.x_stem (-μ / 2)
  have hp_center_in : p_center ∈ G.B.innerBox := (G.hstem_inner (-μ / 2) hμ_half_mem).1
  let τ_center : ℝ := (C.chart p_center) 0
  let x_center : Vec3 := spatialProj4 (C.chart p_center)
  have hτ_center_Ioo : τ_center ∈ Set.Ioo 0 G.B.T₁ := hp_center_in.2.1
  have hx_center_ball : x_center ∈ Metric.ball G.x_star (G.B.R_star / 2) := hp_center_in.2.2
  have hp_center_I : p_center ∈ localIPlus4 g T G.B.openBox (G.x_stem (-μ)) := by
    have hseg := stem_seg_in_Ubox4 C h_ext G (a := -μ) (b := -μ / 2)
      (by dsimp only [y_plus, η] at hyp_lt_h₀; linarith [hμ_mem.2, hyp_lt_h₀, G.hh₀_pos])
      (by linarith [hμ_mem.1]) (by linarith [hμ_mem.1])
    exact localChrono4_mono (fun _ hq => hq.1) (Relation.TransGen.single hseg)
  have hI_box_open : IsOpen (localIPlus4 g T G.B.openBox (G.x_stem (-μ))) :=
    isOpen_localIPlus4_of_subset_openBox G.B G.B.isOpen_openBox (fun _ hq => hq) (G.x_stem (-μ))
  have hIy_open : IsOpen
      (C.chart.target ∩ (C.chart.symm ⁻¹' localIPlus4 g T G.B.openBox (G.x_stem (-μ)))) :=
    C.chart.continuousOn_symm.isOpen_inter_preimage C.chart.open_target hI_box_open
  have hy_center_mem : joinTimeSpatial4 τ_center x_center ∈
      C.chart.target ∩ (C.chart.symm ⁻¹' localIPlus4 g T G.B.openBox (G.x_stem (-μ))) := by
    have hjs : joinTimeSpatial4 τ_center x_center = C.chart p_center :=
      joinTimeSpatial4_spatialProj4 _
    rw [hjs]
    exact ⟨C.chart.map_source hp_center_in.1,
      by rw [Set.mem_preimage, C.chart.left_inv hp_center_in.1]; exact hp_center_I⟩
  obtain ⟨δ_open, hδ_open_pos, hδ_open_ball⟩ :=
    Metric.isOpen_iff.mp hIy_open _ hy_center_mem
  let δ_cyl : ℝ := min (δ_open / 2) (G.B.R_star / 8)
  have hδ_cyl_pos : 0 < δ_cyl := lt_min (half_pos hδ_open_pos) (by linarith [G.B.hR_pos])
  let τ_cyl : ℝ := min (τ_center / 2) (G.B.T₁ / 2)
  have hτ_cyl_pos : 0 < τ_cyl := lt_min (half_pos hτ_center_Ioo.1) (half_pos G.B.hT₁_pos)
  have hτ_cyl_hi : τ_cyl ≤ G.B.T₁ / 2 := min_le_right _ _
  have hcb_sub_58 : Metric.closedBall x_center δ_cyl ⊆
      Metric.ball G.x_star (5 * G.B.R_star / 8) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    have hxc : ‖x_center - G.x_star‖ < G.B.R_star / 2 := by
      rwa [Metric.mem_ball, dist_eq_norm] at hx_center_ball
    have hδ2 : δ_cyl ≤ G.B.R_star / 8 := min_le_right _ _
    have htri : ‖x - G.x_star‖ ≤ ‖x - x_center‖ + ‖x_center - G.x_star‖ := by
      have heq : x - G.x_star = (x - x_center) + (x_center - G.x_star) := by abel
      rw [heq]; exact norm_add_le _ _
    linarith
  have hcb_sub_R : Metric.closedBall x_center δ_cyl ⊆ Metric.closedBall G.x_star G.B.R_star :=
    fun x hx => Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [G.B.hR_pos]) (hcb_sub_58 hx))
  refine ⟨x_center, τ_cyl, δ_cyl, hτ_cyl_pos, hτ_cyl_hi, hδ_cyl_pos, hcb_sub_R, ?_⟩
  intro τ hτ x hx
  have hx_58 : x ∈ Metric.ball G.x_star (5 * G.B.R_star / 8) := hcb_sub_58 hx
  have hx_34 : x ∈ Metric.ball G.x_star (3 * G.B.R_star / 4) :=
    Metric.ball_subset_ball (by linarith [G.B.hR_pos]) hx_58
  have hτ_lt_center : τ < τ_center :=
    lt_of_le_of_lt (hτ.2.trans (min_le_left _ _)) (by linarith [hτ_center_Ioo.1])
  have hτ_lt_T1 : τ < G.B.T₁ :=
    lt_of_le_of_lt (hτ.2.trans hτ_cyl_hi) (by linarith [G.B.hT₁_pos])
  have h_tgt : joinTimeSpatial4 τ x ∈ C.chart.target :=
    G.B.mem_target ⟨hτ.1, hτ_lt_T1.le⟩ (hcb_sub_R hx)
  let q_τx : M := C.chart.symm (joinTimeSpatial4 τ x)
  let p_x : M := C.chart.symm (joinTimeSpatial4 τ_center x)
  have hp_x_I : p_x ∈ localIPlus4 g T G.B.openBox (G.x_stem (-μ)) := by
    have hdist : joinTimeSpatial4 τ_center x ∈
        Metric.ball (joinTimeSpatial4 τ_center x_center) δ_open := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq := norm_sq_vec4_split (joinTimeSpatial4 τ_center x -
        joinTimeSpatial4 τ_center x_center)
      have h0 : (joinTimeSpatial4 τ_center x - joinTimeSpatial4 τ_center x_center) 0 = 0 := by
        simp [joinTimeSpatial4]
      have hsp : spatialProj4 (joinTimeSpatial4 τ_center x -
          joinTimeSpatial4 τ_center x_center) = x - x_center := by
        ext i; simp [spatialProj4, joinTimeSpatial4]
      rw [h0, hsp] at hsq
      have hnorm_eq : ‖joinTimeSpatial4 τ_center x - joinTimeSpatial4 τ_center x_center‖ =
          ‖x - x_center‖ := by
        nlinarith [norm_nonneg (joinTimeSpatial4 τ_center x - joinTimeSpatial4 τ_center x_center),
          norm_nonneg (x - x_center), hsq]
      rw [hnorm_eq]
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      have : δ_cyl ≤ δ_open / 2 := min_le_left _ _
      linarith [hδ_open_pos]
    exact (hδ_open_ball hdist).2
  have hseg_vert : SmoothTimelikeSeg4 g T G.B.openBox p_x q_τx := by
    let δ_v : ℝ := min (τ / 2) ((G.B.T₁ - τ_center) / 2) / (τ_center - τ)
    have hdiff_τ : 0 < τ_center - τ := sub_pos.mpr hτ_lt_center
    have hδ_v_pos : 0 < δ_v :=
      div_pos (lt_min (half_pos hτ.1) (half_pos (sub_pos.mpr hτ_center_Ioo.2))) hdiff_τ
    let cl_u : ℝ → ℝ := smoothClampInterval4 δ_v
    let τ_ray : ℝ → ℝ := fun u => τ_center - cl_u u * (τ_center - τ)
    have hτ_ray_Ioo : ∀ u : ℝ, τ_ray u ∈ Set.Ioo 0 G.B.T₁ := by
      intro u
      have hm := smoothClampInterval4_mem_Icc hδ_v_pos u
      have h1 : τ_ray u ≤ τ_center + min (τ / 2) ((G.B.T₁ - τ_center) / 2) := by
        dsimp [τ_ray]
        have := mul_le_mul_of_nonneg_right hm.1 hdiff_τ.le
        dsimp [δ_v] at this
        rw [neg_mul, div_mul_cancel₀ _ hdiff_τ.ne'] at this; linarith
      have h2 : τ - min (τ / 2) ((G.B.T₁ - τ_center) / 2) ≤ τ_ray u := by
        dsimp [τ_ray]
        have := mul_le_mul_of_nonneg_right hm.2 hdiff_τ.le
        dsimp [δ_v] at this
        rw [add_mul, one_mul, div_mul_cancel₀ _ hdiff_τ.ne'] at this; linarith
      have hm1 : min (τ / 2) ((G.B.T₁ - τ_center) / 2) ≤ τ / 2 := min_le_left _ _
      have hm2 : min (τ / 2) ((G.B.T₁ - τ_center) / 2) ≤ (G.B.T₁ - τ_center) / 2 :=
        min_le_right _ _
      exact ⟨by linarith [hτ.1], by linarith [hτ_center_Ioo.2]⟩
    let α_vert : ℝ → Vec4 := fun u => joinTimeSpatial4 (τ_ray u) x
    have hα_sm : ContDiff ℝ (⊤ : ℕ∞) α_vert := by
      have heq : α_vert = fun u => joinTimeSpatialCLE4 (τ_ray u, x) := rfl
      rw [heq]
      exact joinTimeSpatialCLE4.contDiff.comp
        ((contDiff_const.sub ((contDiff_smoothClampInterval4 _).mul contDiff_const)).prodMk
          contDiff_const)
    have hα_tgt : ∀ u : ℝ, α_vert u ∈ C.chart.target := fun u =>
      G.B.mem_target ⟨(hτ_ray_Ioo u).1, (hτ_ray_Ioo u).2.le⟩ (hcb_sub_R hx)
    let γ_vert : ℝ → M := fun u => C.chart.symm (α_vert u)
    obtain ⟨hγ_sm, hγ_vel⟩ :=
      contMDiff_and_velocity_of_chartCurve4 C.chart C.chart_mem hα_sm hα_tgt
    refine ⟨γ_vert, hγ_sm, ?_, ?_, fun u hu => ?_⟩
    · dsimp [γ_vert, α_vert, τ_ray, cl_u, p_x]
      rw [smoothClampInterval4_eq_self hδ_v_pos ⟨by linarith, by linarith⟩, zero_mul, sub_zero]
    · dsimp [γ_vert, α_vert, τ_ray, cl_u, q_τx]
      rw [smoothClampInterval4_eq_self hδ_v_pos ⟨by linarith, by linarith⟩, one_mul, sub_sub_cancel]
    · have hsrc_u : γ_vert u ∈ C.chart.source := C.chart.map_target (hα_tgt u)
      have hch_u : C.chart (γ_vert u) = α_vert u := C.chart.right_inv (hα_tgt u)
      have hbox_u : γ_vert u ∈ G.B.openBox := by
        refine ⟨hsrc_u, ?_, ?_⟩
        · rw [hch_u]; dsimp [α_vert]; exact hτ_ray_Ioo u
        · rw [hch_u]; dsimp [α_vert]; rw [spatialProj4_joinTimeSpatial4]; exact hx_34
      refine ⟨hbox_u, ?_⟩
      refine (collar_futureTimelike_iff4 C hsrc_u (curveVelocity (I := I₄) γ_vert u)).mpr ?_
      have hd_α_u : deriv α_vert u = (-(τ_center - τ)) • basisVec4 0 := by
        have hev : α_vert =ᶠ[𝓝 u] fun s => joinTimeSpatial4 (τ_center - s * (τ_center - τ)) x := by
          filter_upwards [isOpen_Ioo.mem_nhds
            (show u ∈ Set.Ioo (-δ_v / 2) (1 + δ_v / 2) from
              ⟨by linarith [hu.1, hδ_v_pos], by linarith [hu.2, hδ_v_pos]⟩)] with s hs
          dsimp [α_vert, τ_ray, cl_u]
          rw [smoothClampInterval4_eq_self hδ_v_pos ⟨hs.1.le, hs.2.le⟩]
        rw [hev.deriv_eq]
        have hd_t : HasDerivAt (fun s => τ_center - s * (τ_center - τ)) (-(τ_center - τ)) u := by
          have h1 := (hasDerivAt_const u τ_center).sub
            ((hasDerivAt_id u).mul_const (τ_center - τ))
          have hval : 0 - 1 * (τ_center - τ) = -(τ_center - τ) := by ring
          rwa [hval] at h1
        have hp_fd := hd_t.hasFDerivAt.prodMk (hasDerivAt_const u x).hasFDerivAt
        have hc := ((joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4).hasFDerivAt.comp u hp_fd).hasDerivAt
        have hfn : (fun s => joinTimeSpatial4 (τ_center - s * (τ_center - τ)) x) =
            (⇑(joinTimeSpatialCLE4 : (ℝ × Vec3) →L[ℝ] Vec4) ∘
              fun s => (τ_center - s * (τ_center - τ), x)) := rfl
        rw [hfn, hc.deriv]
        ext μ_i; refine Fin.cases ?_ (fun i => ?_) μ_i <;>
          simp [joinTimeSpatialCLE4, joinTimeSpatial4, basisVec4_apply]
      have hmv_u : mvfderiv I₄ C.chart (γ_vert u) (curveVelocity (I := I₄) γ_vert u) =
          (-(τ_center - τ)) • basisVec4 0 := by
        rw [hγ_vel u]
        dsimp only [γ_vert] at hsrc_u ⊢
        exact (AtlasChart.push_field C.chart C.chart_mem _ hsrc_u).trans hd_α_u
      change (mvfderiv I₄ C.chart (γ_vert u) (curveVelocity (I := I₄) γ_vert u)) 0 < 0 ∧ _
      rw [hmv_u, hch_u]
      simp only [PiLp.smul_apply, basisVec4_apply, smul_eq_mul, mul_one, Fin.succ_ne_zero,
        ↓reduceIte, mul_zero, Finset.sum_const_zero]
      refine ⟨by linarith [hdiff_τ], ?_⟩
      dsimp [α_vert]; rw [spatialProj4_joinTimeSpatial4]
      have hNx_pos : 0 < C.N_lapse (τ_ray u) x :=
        lt_of_lt_of_le G.B.hN_min_pos
          (G.B.hN_bounds (τ_ray u) ⟨(hτ_ray_Ioo u).1, (hτ_ray_Ioo u).2.le⟩ x (hcb_sub_R hx)).1
      exact mul_pos (mul_pos (Real.rpow_pos_of_pos (hτ_ray_Ioo u).1 _) (sq_pos_of_pos hNx_pos))
        (by nlinarith [hdiff_τ] : 0 < (-(τ_center - τ)) ^ 2)
  have hq_I : localChrono4 g T G.B.openBox (G.x_stem (-μ)) q_τx :=
    Relation.TransGen.tail hp_x_I hseg_vert
  obtain ⟨R_end, σ_path, hR_pos, hσ_cont, hσ0, hσR, hσ_box, hσ_cone, hσ_col⟩ :=
    exists_confined_path_of_localChrono4 C h_ext G hq_I
  obtain ⟨hq_Wη, hq_under⟩ :=
    hμ_conf hR_pos hσ_cont hσ0 hσ_box hσ_cone hσ_col R_end ⟨hR_pos.le, le_rfl⟩
  rw [hσR] at hq_Wη hq_under
  obtain ⟨hq_U, hq_D⟩ := hq_Wη
  dsimp [diamondStar4] at hq_D
  have hz_q_le : ‖spatialProj4 (G.c_al (ι q_τx))‖ ≤ G.r_sp / 2 := by
    have : ‖spatialProj4 (G.c_al (ι q_τx))‖ ≤ (19 / 24 : ℝ) * η := by
      dsimp only [η]; linarith [hq_D.1, hq_D.2]
    dsimp [η] at this; linarith [G.hr_sp_pos]
  have hy_q_lo : -G.h₀ / 5 < (G.c_al (ι q_τx)) 0 := by
    have : -3 * η < (G.c_al (ι q_τx)) 0 :=
      lt_of_le_of_lt (by dsimp only [η]; linarith [norm_nonneg (spatialProj4 (G.c_al (ι q_τx)))]) hq_D.1
    dsimp [η] at this; rw [G.hr_sp_def] at this; linarith [G.hh₀_pos]
  exact ⟨h_tgt, hq_U.1, hq_U.2.1, hz_q_le, hy_q_lo, hq_under⟩

end TruthMines.Results.AsymptoticallyKasnerInextendibility
