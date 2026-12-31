module

public import TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap.HorizonBoundary
public import TruthMines.Results.VacuumBlackLensNonexistence.WeylMap.GlobalBijection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical `Weyl.Chart` via Hestenes `C¹` Extension and Raw Axis Rod Combinatorics

Provides the two structural pillars assembling `GlobalWeylMapData S c1`:

1. **Canonical `Weyl` triple and `Weyl.Chart` (`mkCanonicalWeyl`, `mkCanonicalWeyl_chart`)**:
   Given any interior-smooth symmetric Gram field `G` with `det G = -y²/4` on `{y > 0}` and
   `WeylMap.RodFactorization` at every open boundary point `x ∉ S_end`, constructs canonical
   right logarithmic currents `U, V` by half-plane limit extension followed by Hestenes' `C¹`
   reflection `f(y, x) = 3 f(-y, x) - 2 f(-2 y, x)` (`y < 0`), proving `w.Chart S_end`
   unconditionally.
2. **Primitive lattice sign normalization (`canonPrim`) and `TorusGluedSpace` equivariance**:
   Sign-normalizes primitive lattice vectors to `(0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2))` and wraps
   `Bridges.torusGluedSpace_{neg_left, neg_right, swap, reflect_weyl}` on statement-level
   `TorusGluedSpace` with exact `torusGluedAct` equivariance.
3. **Raw axis rod chains (`RawAxisPattern`)**:
   Extracts the finite axis-corner sets, proves local constancy of the primitive rod stabilizer
   on every open axis interval via `orbitMapRaw_surj_axis` + `openAxis_weyl_extension`, identifies
   the far rods `(0, 1)` / `(1, 0)` via `orbitMapRaw_far_axes`, proves unimodularity `index = 1`
   across every corner via `axisCorner_weyl_extension`, and identifies the horizon-adjacent rods
   from `bd.poles_branch`.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap

open Filter Finset Matrix Metric Set Topology
open scoped ContDiff Manifold Matrix Real
open TruthMines.Core.Analysis.MatrixSmoothness
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumLens
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumBlackLensNonexistence
open TruthMines.Results.VacuumBlackLensNonexistence.Bridges

noncomputable section

/-! ## 1. Canonical `Weyl` Construction via Hestenes `C¹` Reflection -/

/-- Interior right logarithmic `y`-current `y • (∂_y G * G⁻¹)`. -/
def rawCurrentU (G : Plane → Mat) (p : Plane) : Mat :=
  p.1 • (WeylMap.partialMat 0 G p * (G p)⁻¹)

/-- Interior right logarithmic `x`-current `y • (∂_x G * G⁻¹)`. -/
def rawCurrentV (G : Plane → Mat) (p : Plane) : Mat :=
  p.1 • (WeylMap.partialMat 1 G p * (G p)⁻¹)

open Classical in
/-- Closed half-plane limit extension of a matrix field from `{p | 0 < p.1}` to `{p | 0 ≤ p.1}`,
defaulting to `0` at points where no limit exists. -/
def halfPlaneExt (F : Plane → Mat) (p : Plane) : Mat :=
  if 0 < p.1 then F p
  else if ∃ L : Mat, Tendsto F (nhdsWithin p {q : Plane | 0 < q.1}) (𝓝 L) then
    limUnder (nhdsWithin p {q : Plane | 0 < q.1}) F
  else 0

/-- Hestenes `C¹` reflection extension across `{p.1 = 0}`:
`H F (y, x) = F (y, x)` for `y ≥ 0`, and `3 F (-y, x) - 2 F (-2 y, x)` for `y < 0`. -/
def hestenesC1 (F : Plane → Mat) (p : Plane) : Mat :=
  if 0 ≤ p.1 then F p else (3 : ℝ) • F (-p.1, p.2) - (2 : ℝ) • F (-2 * p.1, p.2)

/-- Canonical `Weyl` triple associated to a Gram field `G : Plane → Mat`. -/
def mkCanonicalWeyl (G : Plane → Mat) : Weyl :=
  let U := hestenesC1 (halfPlaneExt (rawCurrentU G))
  let V := hestenesC1 (halfPlaneExt (rawCurrentV G))
  { g := G
    U := U
    V := V
    Uy := WeylMap.partialMat 0 U
    Ux := WeylMap.partialMat 1 U
    Vy := WeylMap.partialMat 0 V
    Vx := WeylMap.partialMat 1 V }

private def refl1CLM : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (-v.1, v.2)
      map_add' := fun u v => Prod.ext (by simp; ring) rfl
      map_smul' := fun c v => Prod.ext (by simp) rfl }

private def refl2CLM : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => (-2 * v.1, v.2)
      map_add' := fun u v => Prod.ext (by simp; ring) rfl
      map_smul' := fun c v => Prod.ext (by simp; ring) rfl }

private lemma hestenes_lin_comb (v : Plane) :
    (3 : ℝ) • refl1CLM v - (2 : ℝ) • refl2CLM v = v := by
  ext <;> simp [refl1CLM, refl2CLM] <;> ring

private lemma norm_refl1_le (v : Plane) : ‖refl1CLM v‖ ≤ ‖v‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  simp [refl1CLM]

private lemma norm_refl2_le (v : Plane) : ‖refl2CLM v‖ ≤ 2 * ‖v‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  simp only [refl2CLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : 2 * |v.1| ≤ 2 * max |v.1| |v.2| := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have h2 : |v.2| ≤ 2 * max |v.1| |v.2| := by linarith [le_max_right |v.1| |v.2|, abs_nonneg v.2]
  exact max_le h1 h2

/-- Scalar Hestenes `C¹` reflection regularity at `(0, x₀)`:
if `f` agrees on `{y ≥ 0} ∩ B((0, x₀), 3 δ)` with a `C¹` function `g` on `B((0, x₀), 3 δ)`,
then `H f` is Fréchet differentiable on `B((0, x₀), δ)` with `HasFDerivAt (H f) (fderiv ℝ g (0, x₀)) (0, x₀)`
and continuous partial derivatives `partialP 0 (H f)`, `partialP 1 (H f)` at `(0, x₀)`. -/
private theorem hestenesC1_scalar_c1 {f g : Plane → ℝ} {x₀ δ : ℝ} (hδ : 0 < δ)
    (hg : ContDiffOn ℝ 1 g (ball ((0 : ℝ), x₀) (3 * δ)))
    (hfg : ∀ p ∈ ball ((0 : ℝ), x₀) (3 * δ), 0 ≤ p.1 → f p = g p) :
    let H : Plane → ℝ := fun p =>
      if 0 ≤ p.1 then f p else 3 * f (-p.1, p.2) - 2 * f (-2 * p.1, p.2)
    HasFDerivAt H (fderiv ℝ g (0, x₀)) (0, x₀) ∧
    ContinuousAt (WeylMap.partialP 0 H) (0, x₀) ∧
    ContinuousAt (WeylMap.partialP 1 H) (0, x₀) := by
  intro H
  have hB3_open : IsOpen (ball ((0 : ℝ), x₀) (3 * δ)) := isOpen_ball
  have hB1_open : IsOpen (ball ((0 : ℝ), x₀) δ) := isOpen_ball
  have hB1_sub_B3 : ball ((0 : ℝ), x₀) δ ⊆ ball ((0 : ℝ), x₀) (3 * δ) :=
    Metric.ball_subset_ball (by linarith)
  have hrefl1_maps : ∀ p ∈ ball ((0 : ℝ), x₀) δ, refl1CLM p ∈ ball ((0 : ℝ), x₀) (3 * δ) := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp ⊢
    exact ⟨by simpa [refl1CLM, Real.dist_eq] using lt_trans hp.1 (by linarith),
      lt_trans hp.2 (by linarith)⟩
  have hrefl2_maps : ∀ p ∈ ball ((0 : ℝ), x₀) δ, refl2CLM p ∈ ball ((0 : ℝ), x₀) (3 * δ) := by
    intro p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp ⊢
    refine ⟨?_, lt_trans hp.2 (by linarith)⟩
    simp only [refl2CLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Real.dist_eq, sub_zero, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hp1 : |p.1| < δ := by simpa [Real.dist_eq] using hp.1
    linarith
  have hH_eq_g : ∀ p ∈ ball ((0 : ℝ), x₀) δ,
      H p = if 0 ≤ p.1 then g p else 3 * g (refl1CLM p) - 2 * g (refl2CLM p) := by
    intro p hp
    dsimp only [H]
    split_ifs with h0
    · exact hfg p (hB1_sub_B3 hp) h0
    · have hneg : p.1 < 0 := not_le.mp h0
      change 3 * f (refl1CLM p) - 2 * f (refl2CLM p) = _
      rw [hfg (refl1CLM p) (hrefl1_maps p hp) (by change 0 ≤ -p.1; linarith),
          hfg (refl2CLM p) (hrefl2_maps p hp) (by change 0 ≤ -2 * p.1; linarith)]
  let L : Plane → Plane →L[ℝ] ℝ := fun p =>
    if 0 ≤ p.1 then fderiv ℝ g p
    else (3 : ℝ) • (fderiv ℝ g (refl1CLM p)).comp refl1CLM -
         (2 : ℝ) • (fderiv ℝ g (refl2CLM p)).comp refl2CLM
  have hH_deriv : ∀ p ∈ ball ((0 : ℝ), x₀) δ, HasFDerivAt H (L p) p := by
    intro p hp
    rcases lt_trichotomy p.1 0 with hneg | hzero | hpos
    · -- `p.1 < 0`: locally `3 * (g ∘ refl1CLM) - 2 * (g ∘ refl2CLM)`
      have hev : H =ᶠ[𝓝 p] fun q => 3 * g (refl1CLM q) - 2 * g (refl2CLM q) := by
        filter_upwards [hB1_open.mem_nhds hp, (isOpen_lt continuous_fst continuous_const).mem_nhds hneg]
          with q hqB hqneg
        rw [hH_eq_g q hqB]; simp only [not_le.mpr hqneg, ↓reduceIte]
      have hd1 : HasFDerivAt (fun q => g (refl1CLM q)) ((fderiv ℝ g (refl1CLM p)).comp refl1CLM) p :=
        ((hg.contDiffAt (hB3_open.mem_nhds (hrefl1_maps p hp))).differentiableAt one_ne_zero).hasFDerivAt.comp p
          refl1CLM.hasFDerivAt
      have hd2 : HasFDerivAt (fun q => g (refl2CLM q)) ((fderiv ℝ g (refl2CLM p)).comp refl2CLM) p :=
        ((hg.contDiffAt (hB3_open.mem_nhds (hrefl2_maps p hp))).differentiableAt one_ne_zero).hasFDerivAt.comp p
          refl2CLM.hasFDerivAt
      have hcomb := (hd1.const_mul 3).sub (hd2.const_mul 2)
      have hLp : L p = (3 : ℝ) • (fderiv ℝ g (refl1CLM p)).comp refl1CLM -
          (2 : ℝ) • (fderiv ℝ g (refl2CLM p)).comp refl2CLM := by
        simp only [L, not_le.mpr hneg, ↓reduceIte]
      rw [hLp]
      exact hcomb.congr_of_eventuallyEq hev
    · -- `p.1 = 0`: direct Fréchet o(‖h‖) bound using `3 • refl1CLM h - 2 • refl2CLM h = h`!
      have hLp : L p = fderiv ℝ g p := by simp only [L, hzero.ge, ↓reduceIte]
      rw [hLp, hasFDerivAt_iff_isLittleO_nhds_zero]
      have hgd : HasFDerivAt g (fderiv ℝ g p) p :=
        ((hg.contDiffAt (hB3_open.mem_nhds (hB1_sub_B3 hp))).differentiableAt one_ne_zero).hasFDerivAt
      have hgo := hasFDerivAt_iff_isLittleO_nhds_zero.mp hgd
      rw [Asymptotics.isLittleO_iff] at hgo ⊢
      intro c hc
      have hc10 : 0 < c / 10 := by positivity
      obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff.mp (hgo hc10)
      obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hB1_open p hp
      let r : ℝ := min (r₁ / 3) (r₂ / 2)
      have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
      rw [Metric.eventually_nhds_iff]
      refine ⟨r, hr_pos, fun h hh => ?_⟩
      rw [dist_zero_right] at hh
      have hh_r2 : dist (p + h) p < r₂ := by
        rw [dist_eq_norm, add_sub_cancel_left]
        exact lt_of_lt_of_le hh ((min_le_right _ _).trans (by linarith))
      have hph_B1 : p + h ∈ ball ((0 : ℝ), x₀) δ := hr₂ hh_r2
      have hHp : H p = g p := by rw [hH_eq_g p hp]; simp only [hzero.ge, ↓reduceIte]
      have hph1 : (p + h).1 = h.1 := by simp [hzero]
      rw [hH_eq_g (p + h) hph_B1, hHp, hph1]
      split_ifs with hh0
      · have hh_r1 : dist h 0 < r₁ := by
          rw [dist_zero_right]
          exact lt_of_lt_of_le hh ((min_le_left _ _).trans (by linarith))
        have h1 := hr₁ hh_r1
        exact le_trans h1 (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h))
      · have hp_r1 : refl1CLM (p + h) = p + refl1CLM h := by
          ext
          · simp [refl1CLM, hzero]
          · simp [refl1CLM]
        have hp_r2 : refl2CLM (p + h) = p + refl2CLM h := by
          ext
          · simp [refl2CLM, hzero]
          · simp [refl2CLM]
        have hlin_h : fderiv ℝ g p h =
            3 * fderiv ℝ g p (refl1CLM h) - 2 * fderiv ℝ g p (refl2CLM h) := by
          conv_lhs => rw [← hestenes_lin_comb h]
          rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have hrem : 3 * g (refl1CLM (p + h)) - 2 * g (refl2CLM (p + h)) - g p - fderiv ℝ g p h =
            3 * (g (p + refl1CLM h) - g p - fderiv ℝ g p (refl1CLM h)) -
            2 * (g (p + refl2CLM h) - g p - fderiv ℝ g p (refl2CLM h)) := by
          rw [hp_r1, hp_r2, hlin_h]; ring
        rw [hrem]
        have hdist1 : dist (refl1CLM h) 0 < r₁ := by
          rw [dist_zero_right]
          exact lt_of_le_of_lt (norm_refl1_le h)
            (lt_of_lt_of_le hh ((min_le_left _ _).trans (by linarith)))
        have hdist2 : dist (refl2CLM h) 0 < r₁ := by
          rw [dist_zero_right]
          have h2 : 2 * ‖h‖ < r₁ := by
            have : ‖h‖ < r₁ / 3 := lt_of_lt_of_le hh (min_le_left _ _)
            linarith
          exact lt_of_le_of_lt (norm_refl2_le h) h2
        have hb1 := hr₁ hdist1
        have hb2 := hr₁ hdist2
        have htri : ‖3 * (g (p + refl1CLM h) - g p - fderiv ℝ g p (refl1CLM h)) -
            2 * (g (p + refl2CLM h) - g p - fderiv ℝ g p (refl2CLM h))‖ ≤
            3 * ‖g (p + refl1CLM h) - g p - fderiv ℝ g p (refl1CLM h)‖ +
            2 * ‖g (p + refl2CLM h) - g p - fderiv ℝ g p (refl2CLM h)‖ := by
          calc ‖3 * (g (p + refl1CLM h) - g p - fderiv ℝ g p (refl1CLM h)) -
                2 * (g (p + refl2CLM h) - g p - fderiv ℝ g p (refl2CLM h))‖
              ≤ ‖3 * (g (p + refl1CLM h) - g p - fderiv ℝ g p (refl1CLM h))‖ +
                ‖2 * (g (p + refl2CLM h) - g p - fderiv ℝ g p (refl2CLM h))‖ := norm_sub_le _ _
            _ = 3 * ‖g (p + refl1CLM h) - g p - fderiv ℝ g p (refl1CLM h)‖ +
                2 * ‖g (p + refl2CLM h) - g p - fderiv ℝ g p (refl2CLM h)‖ := by
              rw [norm_mul, norm_mul, Real.norm_ofNat, Real.norm_ofNat]
        calc ‖3 * (g (p + refl1CLM h) - g p - fderiv ℝ g p (refl1CLM h)) -
              2 * (g (p + refl2CLM h) - g p - fderiv ℝ g p (refl2CLM h))‖
            ≤ 3 * (c / 10 * ‖refl1CLM h‖) + 2 * (c / 10 * ‖refl2CLM h‖) := by linarith [htri, hb1, hb2]
          _ ≤ 3 * (c / 10 * ‖h‖) + 2 * (c / 10 * (2 * ‖h‖)) := by
              nlinarith [norm_refl1_le h, norm_refl2_le h, hc10]
          _ ≤ c * ‖h‖ := by nlinarith [hc, norm_nonneg h]
    · -- `0 < p.1`: locally equals `g`
      have hev : H =ᶠ[𝓝 p] g := by
        filter_upwards [hB1_open.mem_nhds hp, (isOpen_lt continuous_const continuous_fst).mem_nhds hpos]
          with q hqB hqpos
        rw [hH_eq_g q hqB]; simp only [hqpos.le, ↓reduceIte]
      have hLp : L p = fderiv ℝ g p := by simp only [L, hpos.le, ↓reduceIte]
      rw [hLp]
      exact ((hg.contDiffAt (hB3_open.mem_nhds (hB1_sub_B3 hp))).differentiableAt one_ne_zero).hasFDerivAt.congr_of_eventuallyEq hev
  have h0x : ((0 : ℝ), x₀) ∈ ball ((0 : ℝ), x₀) δ := Metric.mem_ball_self hδ
  have hcont_dir : ∀ a : Fin 2, ContinuousAt (WeylMap.partialP a H) (0, x₀) := by
    intro a
    have hfg_cont : ContinuousAt (fun p => fderiv ℝ g p (dir a)) (0, x₀) :=
      (((hg.contDiffAt (hB3_open.mem_nhds (hB1_sub_B3 h0x))).fderiv_right (m := 0) (by norm_num)).clm_apply
        contDiffAt_const).continuousAt
    have hfg1_cont : ContinuousAt (fun p => fderiv ℝ g (refl1CLM p) (refl1CLM (dir a))) (0, x₀) := by
      have h0eq : refl1CLM (0, x₀) = (0, x₀) := by ext <;> simp [refl1CLM]
      have hc : ContinuousAt (fun p => fderiv ℝ g p (refl1CLM (dir a))) (refl1CLM (0, x₀)) := by
        rw [h0eq]
        exact (((hg.contDiffAt (hB3_open.mem_nhds (hB1_sub_B3 h0x))).fderiv_right (m := 0) (by norm_num)).clm_apply
          contDiffAt_const).continuousAt
      exact hc.comp refl1CLM.continuous.continuousAt
    have hfg2_cont : ContinuousAt (fun p => fderiv ℝ g (refl2CLM p) (refl2CLM (dir a))) (0, x₀) := by
      have h0eq : refl2CLM (0, x₀) = (0, x₀) := by ext <;> simp [refl2CLM]
      have hc : ContinuousAt (fun p => fderiv ℝ g p (refl2CLM (dir a))) (refl2CLM (0, x₀)) := by
        rw [h0eq]
        exact (((hg.contDiffAt (hB3_open.mem_nhds (hB1_sub_B3 h0x))).fderiv_right (m := 0) (by norm_num)).clm_apply
          contDiffAt_const).continuousAt
      exact hc.comp refl2CLM.continuous.continuousAt
    let f2 : Plane → ℝ := fun p =>
      3 * fderiv ℝ g (refl1CLM p) (refl1CLM (dir a)) - 2 * fderiv ℝ g (refl2CLM p) (refl2CLM (dir a))
    have hf2_cont : ContinuousAt f2 (0, x₀) :=
      (continuousAt_const.mul hfg1_cont).sub (continuousAt_const.mul hfg2_cont)
    have hf2_at0 : f2 (0, x₀) = fderiv ℝ g (0, x₀) (dir a) := by
      have h01 : refl1CLM (0, x₀) = (0, x₀) := by ext <;> simp [refl1CLM]
      have h02 : refl2CLM (0, x₀) = (0, x₀) := by ext <;> simp [refl2CLM]
      dsimp only [f2]
      rw [h01, h02]
      conv_rhs => rw [← hestenes_lin_comb (dir a)]
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hpiece_cont : ContinuousAt (fun p => if 0 ≤ p.1 then fderiv ℝ g p (dir a) else f2 p) (0, x₀) := by
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.mp hfg_cont ε hε
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuousAt_iff.mp hf2_cont ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp => ?_⟩
      simp only [le_refl, ↓reduceIte]
      split_ifs
      · exact h1 (lt_of_lt_of_le hp (min_le_left _ _))
      · rw [← hf2_at0]; exact h2 (lt_of_lt_of_le hp (min_le_right _ _))
    refine hpiece_cont.congr ?_
    filter_upwards [hB1_open.mem_nhds h0x] with p hp
    have hfd : fderiv ℝ H p = L p := (hH_deriv p hp).fderiv
    unfold WeylMap.partialP
    rw [hfd]
    dsimp only [L, f2]
    split_ifs <;> simp
  exact ⟨by simpa [L] using hH_deriv (0, x₀) h0x, hcont_dir 0, hcont_dir 1⟩

/-- **Canonical `Weyl.Chart` Theorem**:
for any Gram field `G : Plane → Mat` symmetric on `{y ≥ 0}`, smooth on `{y > 0}` with
`det G = -y² / 4`, and admitting `WeylMap.RodFactorization` at every open boundary point
`x ∉ S_end`, the canonical Hestenes-extended triple `mkCanonicalWeyl G` satisfies
`Weyl.Chart S_end`. -/
theorem mkCanonicalWeyl_chart {G : Plane → Mat} {S_end : Finset ℝ}
    (hsym : ∀ q : Plane, 0 ≤ q.1 → (G q)ᵀ = G q)
    (harea : ∀ q : Plane, 0 < q.1 → (G q).det = -q.1 ^ 2 / 4)
    (hG_sm : ∀ i j : Fin 3, ContDiffOn ℝ ∞ (fun q => G q i j) {q : Plane | 0 < q.1})
    (hrod : ∀ x : ℝ, x ∉ S_end → ∃ n : Vec, WeylMap.RodFactorization G n x) :
    (mkCanonicalWeyl G).Chart S_end := by
  let w := mkCanonicalWeyl G
  have hH_open : IsOpen {q : Plane | 0 < q.1} := isOpen_lt continuous_const continuous_fst
  have hG_det_ne : ∀ q : Plane, 0 < q.1 → (G q).det ≠ 0 := fun q hq => by
    rw [harea q hq]
    have hpos : 0 < q.1 ^ 2 / 4 := by positivity
    exact ne_of_lt (by linarith)
  have hU_on_pos : ∀ q : Plane, 0 < q.1 → w.U q = rawCurrentU G q := fun q hq => by
    simp [w, mkCanonicalWeyl, hestenesC1, halfPlaneExt, hq, hq.le]
  have hV_on_pos : ∀ q : Plane, 0 < q.1 → w.V q = rawCurrentV G q := fun q hq => by
    simp [w, mkCanonicalWeyl, hestenesC1, halfPlaneExt, hq, hq.le]
  have hgram : ∀ q : Plane, 0 < q.1 →
      HasFDerivAt w.g (jet (q.1⁻¹ • (w.U q * w.g q)) (q.1⁻¹ • (w.V q * w.g q))) q := by
    intro q hq
    have hG_diff : ∀ i j, DifferentiableAt ℝ (fun p => G p i j) q := fun i j =>
      ((hG_sm i j).contDiffAt (hH_open.mem_nhds hq)).differentiableAt (by simp)
    have hinv : (G q)⁻¹ * G q = 1 :=
      Matrix.nonsing_inv_mul (G q) (isUnit_iff_ne_zero.mpr (hG_det_ne q hq))
    have h1 : q.1⁻¹ • (w.U q * w.g q) = WeylMap.partialMat 0 G q := by
      rw [hU_on_pos q hq]
      change q.1⁻¹ • (q.1 • (WeylMap.partialMat 0 G q * (G q)⁻¹) * G q) = _
      rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hq.ne', one_smul, Matrix.mul_assoc, hinv,
        Matrix.mul_one]
    have h2 : q.1⁻¹ • (w.V q * w.g q) = WeylMap.partialMat 1 G q := by
      rw [hV_on_pos q hq]
      change q.1⁻¹ • (q.1 • (WeylMap.partialMat 1 G q * (G q)⁻¹) * G q) = _
      rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hq.ne', one_smul, Matrix.mul_assoc, hinv,
        Matrix.mul_one]
    rw [h1, h2]
    exact WeylMap.hasFDerivAt_mat_of_entries hG_diff
  have hUV_smooth : ∀ q : Plane, smoothPoint S_end q →
      HasFDerivAt w.U (jet (w.Uy q) (w.Ux q)) q ∧
      HasFDerivAt w.V (jet (w.Vy q) (w.Vx q)) q ∧
      ContinuousAt w.Uy q ∧ ContinuousAt w.Ux q ∧
      ContinuousAt w.Vy q ∧ ContinuousAt w.Vx q := by
    intro q hq
    rcases eq_or_lt_of_le hq.1 with hq0 | hqpos
    · -- Boundary open-rod point `q = (0, x₀)` with `x₀ ∉ S_end`
      have hx₀ : q.2 ∉ S_end := hq.2 hq0.symm
      obtain ⟨n, hfac⟩ := hrod q.2 hx₀
      obtain ⟨B, hB_cd, hB_det, hB_eq⟩ := hfac.exists_factor
      have hB_ev : ∀ᶠ p in 𝓝 ((0 : ℝ), q.2),
          (∀ i j, ContDiffAt ℝ 2 (fun u => B u i j) p) ∧ (B p).det ≠ 0 ∧
          G p = B p * WeylMap.rodDiag n p.1 := by
        have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), q.2), ∀ i j, ContDiffAt ℝ 2 (fun u => B u i j) p := by
          simp only [eventually_all]
          exact fun i j => (hB_cd i j).eventually (by simp)
        have h2 : ∀ᶠ p in 𝓝 ((0 : ℝ), q.2), (B p).det ≠ 0 :=
          (contDiffAt_det hB_cd).continuousAt.eventually (isOpen_ne.mem_nhds hB_det)
        exact h1.and (h2.and hB_eq)
      obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp hB_ev
      let δ : ℝ := r₀ / 4
      have hδ_pos : 0 < δ := by positivity
      have hB3_sub : ball ((0 : ℝ), q.2) (3 * δ) ⊆ ball ((0 : ℝ), q.2) r₀ :=
        Metric.ball_subset_ball (by dsimp only [δ]; linarith)
      let U_loc : Plane → Mat := fun p =>
        p.1 • (WeylMap.partialMat 0 B p * (B p)⁻¹) + (2 : ℝ) • (B p * WeylMap.rodProj n * (B p)⁻¹)
      let V_loc : Plane → Mat := fun p =>
        p.1 • (WeylMap.partialMat 1 B p * (B p)⁻¹)
      -- Smoothness (`C¹`) of `U_loc` and `V_loc` on `ball (0, q.2) (3 * δ)`
      have hUloc_c1 : ∀ i j, ContDiffOn ℝ 1 (fun p => U_loc p i j) (ball ((0 : ℝ), q.2) (3 * δ)) := by
        intro i j p hp
        have ⟨hBp, hBp_det, _⟩ := hr₀ (Metric.mem_ball.mp (hB3_sub hp))
        have hBp1 : ∀ a b, ContDiffAt ℝ 1 (fun u => B u a b) p := fun a b => (hBp a b).of_le (by norm_num)
        have hBinv1 : ∀ a b, ContDiffAt ℝ 1 (fun u => (B u)⁻¹ a b) p :=
          fun a b => contDiffAt_inv_entry hBp1 hBp_det a b
        have hdB1 : ∀ a b, ContDiffAt ℝ 1 (fun u => WeylMap.partialMat 0 B u a b) p := fun a b =>
          ((hBp a b).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
        have hfn : (fun u => U_loc u i j) = fun u =>
            u.1 * (∑ k : Fin 3, WeylMap.partialMat 0 B u i k * (B u)⁻¹ k j) +
            2 * (∑ k : Fin 3, (∑ m : Fin 3, B u i m * WeylMap.rodProj n m k) * (B u)⁻¹ k j) := by
          funext u; simp [U_loc, Matrix.mul_apply]
        rw [hfn]
        exact ((contDiffAt_fst.mul (ContDiffAt.sum fun k _ => (hdB1 i k).mul (hBinv1 k j))).add
          (contDiffAt_const.mul (ContDiffAt.sum fun k _ =>
            (ContDiffAt.sum fun m _ => (hBp1 i m).mul contDiffAt_const).mul (hBinv1 k j)))).contDiffWithinAt
      have hVloc_c1 : ∀ i j, ContDiffOn ℝ 1 (fun p => V_loc p i j) (ball ((0 : ℝ), q.2) (3 * δ)) := by
        intro i j p hp
        have ⟨hBp, hBp_det, _⟩ := hr₀ (Metric.mem_ball.mp (hB3_sub hp))
        have hBp1 : ∀ a b, ContDiffAt ℝ 1 (fun u => B u a b) p := fun a b => (hBp a b).of_le (by norm_num)
        have hBinv1 : ∀ a b, ContDiffAt ℝ 1 (fun u => (B u)⁻¹ a b) p :=
          fun a b => contDiffAt_inv_entry hBp1 hBp_det a b
        have hdB1 : ∀ a b, ContDiffAt ℝ 1 (fun u => WeylMap.partialMat 1 B u a b) p := fun a b =>
          ((hBp a b).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
        have hfn : (fun u => V_loc u i j) = fun u =>
            u.1 * (∑ k : Fin 3, WeylMap.partialMat 1 B u i k * (B u)⁻¹ k j) := by
          funext u; simp [V_loc, Matrix.mul_apply]
        rw [hfn]
        exact (contDiffAt_fst.mul (ContDiffAt.sum fun k _ => (hdB1 i k).mul (hBinv1 k j))).contDiffWithinAt
      -- Exact agreement `rawCurrentU G = U_loc` and `rawCurrentV G = V_loc` on `ball (0, q.2) (3 * δ) ∩ {p.1 > 0}`
      have hraw_eq_loc : ∀ p ∈ ball ((0 : ℝ), q.2) (3 * δ), 0 < p.1 →
          rawCurrentU G p = U_loc p ∧ rawCurrentV G p = V_loc p := by
        intro p hp hp_pos
        have ⟨hBp, hBp_det, hG_p⟩ := hr₀ (Metric.mem_ball.mp (hB3_sub hp))
        have hfac_p : G =ᶠ[𝓝 p] fun u => B u * WeylMap.rodDiag n u.1 := by
          filter_upwards [isOpen_ball.mem_nhds (hB3_sub hp)] with u hu
          exact (hr₀ (Metric.mem_ball.mp hu)).2.2
        have hBp_diff : ∀ i j, DifferentiableAt ℝ (fun u => B u i j) p :=
          fun i j => (hBp i j).differentiableAt (by norm_num)
        have hD_diff : ∀ i j, DifferentiableAt ℝ (fun u : Plane => WeylMap.rodDiag n u.1 i j) p := fun i j => by
          have hfn : (fun u : Plane => WeylMap.rodDiag n u.1 i j) =
              fun u => (1 - WeylMap.rodProj n) i j + u.1 ^ 2 * WeylMap.rodProj n i j := by
            funext u; simp [WeylMap.rodDiag]
          rw [hfn]
          exact (differentiableAt_const _).fun_add ((differentiableAt_fst.pow 2).fun_mul (differentiableAt_const _))
        have hD_p0 : ∀ i j, WeylMap.partialP 0 (fun u : Plane => WeylMap.rodDiag n u.1 i j) p =
            (2 * p.1) * WeylMap.rodProj n i j := fun i j => by
          have hsq : HasFDerivAt (fun u : Plane => u.1 ^ 2)
              ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
            have h1 := (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
            rw [Nat.cast_ofNat, pow_one] at h1; exact h1
          have hfn : (fun u : Plane => WeylMap.rodDiag n u.1 i j) =
              fun u => (1 - WeylMap.rodProj n) i j + u.1 ^ 2 * WeylMap.rodProj n i j := by
            funext u; simp [WeylMap.rodDiag]
          rw [hfn]
          have hfd := (hasFDerivAt_const ((1 - WeylMap.rodProj n) i j) p).fun_add (hsq.mul_const (WeylMap.rodProj n i j))
          unfold WeylMap.partialP; rw [hfd.fderiv]; simp [dir]; ring
        have hD_p1 : ∀ i j, WeylMap.partialP 1 (fun u : Plane => WeylMap.rodDiag n u.1 i j) p = 0 := fun i j => by
          have hsq : HasFDerivAt (fun u : Plane => u.1 ^ 2)
              ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
            have h1 := (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
            rw [Nat.cast_ofNat, pow_one] at h1; exact h1
          have hfn : (fun u : Plane => WeylMap.rodDiag n u.1 i j) =
              fun u => (1 - WeylMap.rodProj n) i j + u.1 ^ 2 * WeylMap.rodProj n i j := by
            funext u; simp [WeylMap.rodDiag]
          rw [hfn]
          have hfd := (hasFDerivAt_const ((1 - WeylMap.rodProj n) i j) p).fun_add (hsq.mul_const (WeylMap.rodProj n i j))
          unfold WeylMap.partialP; rw [hfd.fderiv]; simp [dir]
        have hGp0 : WeylMap.partialMat 0 G p =
            WeylMap.partialMat 0 B p * WeylMap.rodDiag n p.1 + B p * ((2 * p.1) • WeylMap.rodProj n) := by
          ext i j
          unfold WeylMap.partialMat
          rw [WeylMap.partialP_congr (hfac_p.mono fun u hu => congrFun (congrFun hu i) j)]
          have hfn : (fun u : Plane => (B u * WeylMap.rodDiag n u.1) i j) =
              fun u => ∑ k : Fin 3, B u i k * WeylMap.rodDiag n u.1 k j := by
            funext u; simp [Matrix.mul_apply]
          rw [hfn, WeylMap.partialP_sum 0 Finset.univ (fun k _ => (hBp_diff i k).fun_mul (hD_diff k j))]
          simp_rw [WeylMap.partialP_mul 0 (hBp_diff i _) (hD_diff _ j), hD_p0]
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
        have hGp1 : WeylMap.partialMat 1 G p = WeylMap.partialMat 1 B p * WeylMap.rodDiag n p.1 := by
          ext i j
          unfold WeylMap.partialMat
          rw [WeylMap.partialP_congr (hfac_p.mono fun u hu => congrFun (congrFun hu i) j)]
          have hfn : (fun u : Plane => (B u * WeylMap.rodDiag n u.1) i j) =
              fun u => ∑ k : Fin 3, B u i k * WeylMap.rodDiag n u.1 k j := by
            funext u; simp [Matrix.mul_apply]
          rw [hfn, WeylMap.partialP_sum 1 Finset.univ (fun k _ => (hBp_diff i k).fun_mul (hD_diff k j))]
          simp_rw [WeylMap.partialP_mul 1 (hBp_diff i _) (hD_diff _ j), hD_p1, mul_zero, add_zero]
          rfl
        have hGinv : (G p)⁻¹ = WeylMap.rodDiag n p.1⁻¹ * (B p)⁻¹ := by
          rw [hG_p]
          apply Matrix.inv_eq_right_inv
          calc (B p * WeylMap.rodDiag n p.1) * (WeylMap.rodDiag n p.1⁻¹ * (B p)⁻¹)
              = B p * (WeylMap.rodDiag n p.1 * WeylMap.rodDiag n p.1⁻¹) * (B p)⁻¹ := by simp only [Matrix.mul_assoc]
            _ = B p * (B p)⁻¹ := by rw [WeylMap.rodDiag_mul_inv hfac.nonzero hp_pos.ne', Matrix.mul_one]
            _ = 1 := Matrix.mul_nonsing_inv (B p) (isUnit_iff_ne_zero.mpr hBp_det)
        have hE_inv : WeylMap.rodProj n * WeylMap.rodDiag n p.1⁻¹ = (p.1⁻¹ ^ 2) • WeylMap.rodProj n := by
          unfold WeylMap.rodDiag
          rw [mul_add, mul_sub, mul_one, WeylMap.rodProj_mul_self hfac.nonzero, sub_self, zero_add,
            Matrix.mul_smul, WeylMap.rodProj_mul_self hfac.nonzero]
        constructor
        · unfold rawCurrentU U_loc
          rw [hGp0, hGinv, add_mul]
          have h1 : (WeylMap.partialMat 0 B p * WeylMap.rodDiag n p.1) * (WeylMap.rodDiag n p.1⁻¹ * (B p)⁻¹) =
              WeylMap.partialMat 0 B p * (B p)⁻¹ := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (WeylMap.rodDiag n p.1), WeylMap.rodDiag_mul_inv hfac.nonzero hp_pos.ne',
              Matrix.one_mul]
          have h2 : (B p * ((2 * p.1) • WeylMap.rodProj n)) * (WeylMap.rodDiag n p.1⁻¹ * (B p)⁻¹) =
              (2 * p.1⁻¹) • (B p * WeylMap.rodProj n * (B p)⁻¹) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (WeylMap.rodProj n), hE_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
            congr 1; field_simp [hp_pos.ne']
          rw [h1, h2, smul_add, smul_smul, show p.1 * (2 * p.1⁻¹) = 2 by field_simp [hp_pos.ne']]
        · unfold rawCurrentV V_loc
          rw [hGp1, hGinv]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (WeylMap.rodDiag n p.1), WeylMap.rodDiag_mul_inv hfac.nonzero hp_pos.ne',
            Matrix.one_mul]
      -- Agreement of `halfPlaneExt` with `U_loc` / `V_loc` on `ball (0, q.2) (3 * δ) ∩ {p.1 ≥ 0}`
      have hUhp_eq : ∀ p ∈ ball ((0 : ℝ), q.2) (3 * δ), 0 ≤ p.1 →
          halfPlaneExt (rawCurrentU G) p = U_loc p := by
        intro p hp hp_nn
        rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
        · have htend : Tendsto (rawCurrentU G) (nhdsWithin p {u : Plane | 0 < u.1}) (𝓝 (U_loc p)) := by
            have hcont : ContinuousAt U_loc p :=
              continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
                ((hUloc_c1 i j).contDiffAt (isOpen_ball.mem_nhds hp)).continuousAt
            refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
            filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hp), self_mem_nhdsWithin] with u huB hu_pos
            exact (hraw_eq_loc u huB hu_pos).1.symm
          have hneBot : (nhdsWithin p {u : Plane | 0 < u.1}).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
            intro ε hε
            refine ⟨(ε / 2, p.2), half_pos hε, ?_⟩
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨by simp [← hp0, Real.dist_eq, abs_of_pos (half_pos hε), half_lt_self hε], by simpa using hε⟩
          have hex : ∃ L : Mat, Tendsto (rawCurrentU G) (nhdsWithin p {u : Plane | 0 < u.1}) (𝓝 L) :=
            ⟨U_loc p, htend⟩
          simp only [halfPlaneExt, ← hp0, lt_irrefl, hex, ↓reduceIte]
          exact htend.limUnder_eq
        · simp only [halfPlaneExt, hp_pos, ↓reduceIte]
          exact (hraw_eq_loc p hp hp_pos).1
      have hVhp_eq : ∀ p ∈ ball ((0 : ℝ), q.2) (3 * δ), 0 ≤ p.1 →
          halfPlaneExt (rawCurrentV G) p = V_loc p := by
        intro p hp hp_nn
        rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
        · have htend : Tendsto (rawCurrentV G) (nhdsWithin p {u : Plane | 0 < u.1}) (𝓝 (V_loc p)) := by
            have hcont : ContinuousAt V_loc p :=
              continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
                ((hVloc_c1 i j).contDiffAt (isOpen_ball.mem_nhds hp)).continuousAt
            refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
            filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hp), self_mem_nhdsWithin] with u huB hu_pos
            exact (hraw_eq_loc u huB hu_pos).2.symm
          have hneBot : (nhdsWithin p {u : Plane | 0 < u.1}).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
            intro ε hε
            refine ⟨(ε / 2, p.2), half_pos hε, ?_⟩
            rw [Prod.dist_eq, max_lt_iff]
            exact ⟨by simp [← hp0, Real.dist_eq, abs_of_pos (half_pos hε), half_lt_self hε], by simpa using hε⟩
          have hex : ∃ L : Mat, Tendsto (rawCurrentV G) (nhdsWithin p {u : Plane | 0 < u.1}) (𝓝 L) :=
            ⟨V_loc p, htend⟩
          simp only [halfPlaneExt, ← hp0, lt_irrefl, hex, ↓reduceIte]
          exact htend.limUnder_eq
        · simp only [halfPlaneExt, hp_pos, ↓reduceIte]
          exact (hraw_eq_loc p hp hp_pos).2
      have hq_eq : q = (0, q.2) := Prod.ext hq0.symm rfl
      rw [hq_eq]
      have hUc1 : ∀ i j, DifferentiableAt ℝ (fun p => w.U p i j) (0, q.2) ∧
          ContinuousAt (fun p => w.Uy p i j) (0, q.2) ∧
          ContinuousAt (fun p => w.Ux p i j) (0, q.2) := fun i j => by
        have h := hestenesC1_scalar_c1 hδ_pos (hUloc_c1 i j)
          (fun p hp hp_nn => congrFun (congrFun (hUhp_eq p hp hp_nn) i) j)
        have hfn : (fun p => w.U p i j) = fun p =>
            if 0 ≤ p.1 then halfPlaneExt (rawCurrentU G) p i j
            else 3 * halfPlaneExt (rawCurrentU G) (-p.1, p.2) i j -
                 2 * halfPlaneExt (rawCurrentU G) (-2 * p.1, p.2) i j := by
          funext p; dsimp only [w, mkCanonicalWeyl, hestenesC1]; split_ifs <;> simp
        rw [← hfn] at h
        exact ⟨h.1.differentiableAt, h.2.1, h.2.2⟩
      have hVc1 : ∀ i j, DifferentiableAt ℝ (fun p => w.V p i j) (0, q.2) ∧
          ContinuousAt (fun p => w.Vy p i j) (0, q.2) ∧
          ContinuousAt (fun p => w.Vx p i j) (0, q.2) := fun i j => by
        have h := hestenesC1_scalar_c1 hδ_pos (hVloc_c1 i j)
          (fun p hp hp_nn => congrFun (congrFun (hVhp_eq p hp hp_nn) i) j)
        have hfn : (fun p => w.V p i j) = fun p =>
            if 0 ≤ p.1 then halfPlaneExt (rawCurrentV G) p i j
            else 3 * halfPlaneExt (rawCurrentV G) (-p.1, p.2) i j -
                 2 * halfPlaneExt (rawCurrentV G) (-2 * p.1, p.2) i j := by
          funext p; dsimp only [w, mkCanonicalWeyl, hestenesC1]; split_ifs <;> simp
        rw [← hfn] at h
        exact ⟨h.1.differentiableAt, h.2.1, h.2.2⟩
      exact ⟨WeylMap.hasFDerivAt_mat_of_entries (fun i j => (hUc1 i j).1),
        WeylMap.hasFDerivAt_mat_of_entries (fun i j => (hVc1 i j).1),
        continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hUc1 i j).2.1,
        continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hUc1 i j).2.2,
        continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hVc1 i j).2.1,
        continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => (hVc1 i j).2.2⟩
    · -- Interior point `0 < q.1`: `w.U = rawCurrentU G`, `w.V = rawCurrentV G` on `{p | 0 < p.1}` (`C^∞`)
      have hG_at : ∀ i j, ContDiffAt ℝ ∞ (fun p => G p i j) q := fun i j =>
        (hG_sm i j).contDiffAt (hH_open.mem_nhds hqpos)
      have hGinv_at : ∀ i j, ContDiffAt ℝ 1 (fun p => (G p)⁻¹ i j) q := fun i j =>
        contDiffAt_inv_entry (fun a b => (hG_at a b).of_le (by simp)) (hG_det_ne q hqpos) i j
      have hdG_at : ∀ a : Fin 2, ∀ i j, ContDiffAt ℝ 1 (fun p => WeylMap.partialMat a G p i j) q := fun a i j =>
        ((hG_at i j).fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const
      have hUraw_c1 : ∀ i j, ContDiffAt ℝ 1 (fun p => rawCurrentU G p i j) q := fun i j => by
        have hfn : (fun p => rawCurrentU G p i j) =
            fun p => p.1 * ∑ k : Fin 3, WeylMap.partialMat 0 G p i k * (G p)⁻¹ k j := by
          funext p; simp [rawCurrentU, Matrix.mul_apply]
        rw [hfn]
        exact contDiffAt_fst.mul (ContDiffAt.sum fun k _ => (hdG_at 0 i k).mul (hGinv_at k j))
      have hVraw_c1 : ∀ i j, ContDiffAt ℝ 1 (fun p => rawCurrentV G p i j) q := fun i j => by
        have hfn : (fun p => rawCurrentV G p i j) =
            fun p => p.1 * ∑ k : Fin 3, WeylMap.partialMat 1 G p i k * (G p)⁻¹ k j := by
          funext p; simp [rawCurrentV, Matrix.mul_apply]
        rw [hfn]
        exact contDiffAt_fst.mul (ContDiffAt.sum fun k _ => (hdG_at 1 i k).mul (hGinv_at k j))
      have hU_ev : ∀ i j, (fun p => w.U p i j) =ᶠ[𝓝 q] fun p => rawCurrentU G p i j := fun i j =>
        Filter.eventually_of_mem (hH_open.mem_nhds hqpos) fun p hp => congrFun (congrFun (hU_on_pos p hp) i) j
      have hV_ev : ∀ i j, (fun p => w.V p i j) =ᶠ[𝓝 q] fun p => rawCurrentV G p i j := fun i j =>
        Filter.eventually_of_mem (hH_open.mem_nhds hqpos) fun p hp => congrFun (congrFun (hV_on_pos p hp) i) j
      have hU_c1 : ∀ i j, ContDiffAt ℝ 1 (fun p => w.U p i j) q := fun i j =>
        (hUraw_c1 i j).congr_of_eventuallyEq (hU_ev i j)
      have hV_c1 : ∀ i j, ContDiffAt ℝ 1 (fun p => w.V p i j) q := fun i j =>
        (hVraw_c1 i j).congr_of_eventuallyEq (hV_ev i j)
      have hcont_p : ∀ {M : Plane → Mat}, (∀ i j, ContDiffAt ℝ 1 (fun p => M p i j) q) →
          ∀ a : Fin 2, ContinuousAt (WeylMap.partialMat a M) q := fun hM a =>
        continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
          (((hM i j).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
      exact ⟨WeylMap.hasFDerivAt_mat_of_entries (fun i j => (hU_c1 i j).differentiableAt one_ne_zero),
        WeylMap.hasFDerivAt_mat_of_entries (fun i j => (hV_c1 i j).differentiableAt one_ne_zero),
        hcont_p hU_c1 0, hcont_p hU_c1 1, hcont_p hV_c1 0, hcont_p hV_c1 1⟩
  exact ⟨hsym, harea, hgram,
    fun q hq => (hUV_smooth q hq).1,
    fun q hq => (hUV_smooth q hq).2.1,
    fun q hq => (hUV_smooth q hq).2.2⟩

/-! ## 2. Canonical Sign Normalization (`canonPrim`) and `TorusGluedSpace` Helpers -/

/-- Canonical sign normalization for a primitive integer lattice vector:
first nonzero coordinate strictly positive (`0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2)`). -/
def canonPrim (v : ℤ × ℤ) : ℤ × ℤ :=
  if 0 < v.1 ∨ (v.1 = 0 ∧ 0 < v.2) then v else (-v.1, -v.2)

lemma canonPrim_eq_pm (v : ℤ × ℤ) : canonPrim v = v ∨ canonPrim v = (-v.1, -v.2) := by
  unfold canonPrim; split_ifs <;> simp

lemma primitive_of_index_one {u v : ℤ × ℤ} (h : index u v = 1) :
    PrimitiveLatticeVec u ∧ PrimitiveLatticeVec v := by
  have hd : (u.1 * v.2 - u.2 * v.1).natAbs = 1 := h
  constructor
  · unfold PrimitiveLatticeVec
    apply Nat.eq_one_of_dvd_one
    rw [← hd]
    have h1 : (Int.gcd u.1 u.2 : ℤ) ∣ u.1 * v.2 - u.2 * v.1 :=
      dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left u.1 u.2) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right u.1 u.2) _)
    exact_mod_cast (Int.dvd_natAbs.mpr h1)
  · unfold PrimitiveLatticeVec
    apply Nat.eq_one_of_dvd_one
    rw [← hd]
    have h1 : (Int.gcd v.1 v.2 : ℤ) ∣ u.1 * v.2 - u.2 * v.1 :=
      dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right v.1 v.2) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left v.1 v.2) _)
    exact_mod_cast (Int.dvd_natAbs.mpr h1)

lemma canonPrim_spec {v : ℤ × ℤ} (hv : PrimitiveLatticeVec v) :
    Int.gcd (canonPrim v).1 (canonPrim v).2 = 1 ∧
    (0 < (canonPrim v).1 ∨ (canonPrim v).1 = 0 ∧ 0 < (canonPrim v).2) := by
  have hv_ne : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra h; push Not at h
    have : Int.gcd v.1 v.2 = 0 := by simp [h.1, h.2]
    rw [hv] at this; norm_num at this
  unfold canonPrim
  split_ifs with h
  · exact ⟨hv, h⟩
  · refine ⟨by simpa [Int.gcd_neg, PrimitiveLatticeVec] using hv, ?_⟩
    push Not at h
    rcases lt_or_eq_of_le h.1 with hlt | h0
    · exact Or.inl (neg_pos.mpr hlt)
    · have h2ne : v.2 ≠ 0 := hv_ne.resolve_left (not_not.mpr h0)
      have h2lt : v.2 < 0 := lt_of_le_of_ne (h.2 h0) h2ne
      exact Or.inr ⟨by simp [h0], neg_pos.mpr h2lt⟩

lemma canonPrim_eq_of_pm {v₁ v₂ : ℤ × ℤ} (h₁ : PrimitiveLatticeVec v₁) (h₂ : PrimitiveLatticeVec v₂)
    (hpm : v₁ = v₂ ∨ v₁ = (-v₂.1, -v₂.2)) :
    canonPrim v₁ = canonPrim v₂ := by
  have hs1 := (canonPrim_spec h₁).2
  have hs2 := (canonPrim_spec h₂).2
  have hrel : canonPrim v₁ = canonPrim v₂ ∨ canonPrim v₁ = (-(canonPrim v₂).1, -(canonPrim v₂).2) := by
    rcases canonPrim_eq_pm v₁ with h1 | h1 <;> rcases canonPrim_eq_pm v₂ with h2 | h2 <;>
      rcases hpm with hpm | hneg
    · exact Or.inl (by rw [h1, h2, hpm])
    · exact Or.inr (by rw [h1, h2, hneg])
    · exact Or.inr (by rw [h1, h2, hpm]; ext <;> simp)
    · exact Or.inl (by rw [h1, h2, hneg])
    · exact Or.inr (by rw [h1, h2, hpm])
    · exact Or.inl (by rw [h1, h2, hneg]; ext <;> simp)
    · exact Or.inl (by rw [h1, h2, hpm])
    · exact Or.inr (by rw [h1, h2, hneg])
  rcases hrel with heq | hneg
  · exact heq
  · exfalso
    rw [hneg] at hs1
    rcases hs1 with h1 | ⟨h10, h12⟩ <;> rcases hs2 with h2 | ⟨h20, h22⟩ <;> omega

lemma canonPrim_zero_one : canonPrim (0, 1) = (0, 1) := by decide
lemma canonPrim_one_zero : canonPrim (1, 0) = (1, 0) := by decide

lemma index_canonPrim (u v : ℤ × ℤ) : index (canonPrim u) (canonPrim v) = index u v := by
  rcases canonPrim_eq_pm u with hu | hu <;> rcases canonPrim_eq_pm v with hv | hv
  · rw [hu, hv]
  · rw [hu, hv]; unfold index; dsimp only
    rw [show u.1 * -v.2 - u.2 * -v.1 = -(u.1 * v.2 - u.2 * v.1) by ring, Int.natAbs_neg]
  · rw [hu, hv]; unfold index; dsimp only
    rw [show -u.1 * v.2 - -u.2 * v.1 = -(u.1 * v.2 - u.2 * v.1) by ring, Int.natAbs_neg]
  · rw [hu, hv]; unfold index; dsimp only
    rw [show -u.1 * -v.2 - -u.2 * -v.1 = u.1 * v.2 - u.2 * v.1 by ring]

lemma index_symm (u v : ℤ × ℤ) : index u v = index v u := by
  unfold index
  rw [show u.1 * v.2 - u.2 * v.1 = -(v.1 * u.2 - v.2 * u.1) by ring, Int.natAbs_neg]

lemma index_swap (u v : ℤ × ℤ) :
    index (applyMat2Z angularSwapMat u) (applyMat2Z angularSwapMat v) = index u v :=
  latticeDet_applyMat2Z_natAbs angularSwapMat_det_natAbs u v

lemma rotation_canonPrim_eq_smul (v : ℤ × ℤ) :
    ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ rotation (canonPrim v) = c • rotation v := by
  rcases canonPrim_eq_pm v with h | h
  · exact ⟨1, Or.inl rfl, by rw [h, one_smul]⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [h]; ext i; fin_cases i <;> simp [rotation]

def torusGlued_cast {vL₁ vL₂ vR₁ vR₂ : ℤ × ℤ} (hL : vL₁ = vL₂) (hR : vR₁ = vR₂) :
    TorusGluedSpace vL₁ vR₁ ≃ₜ TorusGluedSpace vL₂ vR₂ :=
  hL ▸ hR ▸ Homeomorph.refl _

lemma torusGlued_cast_symm_act {vL₁ vL₂ vR₁ vR₂ : ℤ × ℤ} (hL : vL₁ = vL₂) (hR : vR₁ = vR₂)
    (θ₁ θ₂ : ℝ) (x : TorusGluedSpace vL₁ vR₁) :
    (torusGlued_cast hL hR).symm
      (torusGluedAct vL₂ vR₂ θ₁ θ₂ (torusGlued_cast hL hR x)) =
    torusGluedAct vL₁ vR₁ θ₁ θ₂ x := by
  subst hL; subst hR; rfl

/-- Statement-level equivariant sign-flip homeomorphism on the left polar vector `vL ↦ canonPrim vL`. -/
def torusGlued_canon_left (vL vR : ℤ × ℤ) :
    TorusGluedSpace vL vR ≃ₜ TorusGluedSpace (canonPrim vL) vR :=
  if h : 0 < vL.1 ∨ (vL.1 = 0 ∧ 0 < vL.2) then
    torusGlued_cast (by simp [canonPrim, h]) rfl
  else
    ((bridgesTorusGluedEquiv vL vR).symm.trans (torusGluedSpace_neg_left vL vR)).trans
      ((bridgesTorusGluedEquiv (-vL.1, -vL.2) vR).trans
        (torusGlued_cast (by simp [canonPrim, h]) rfl))

/-- Statement-level equivariant sign-flip homeomorphism on the right polar vector `vR ↦ canonPrim vR`. -/
def torusGlued_canon_right (vL vR : ℤ × ℤ) :
    TorusGluedSpace vL vR ≃ₜ TorusGluedSpace vL (canonPrim vR) :=
  if h : 0 < vR.1 ∨ (vR.1 = 0 ∧ 0 < vR.2) then
    torusGlued_cast rfl (by simp [canonPrim, h])
  else
    ((bridgesTorusGluedEquiv vL vR).symm.trans (torusGluedSpace_neg_right vL vR)).trans
      ((bridgesTorusGluedEquiv vL (-vR.1, -vR.2)).trans
        (torusGlued_cast rfl (by simp [canonPrim, h])))

/-- Statement-level equivariant endpoint-swap homeomorphism `TorusGluedSpace vL vR ≃ₜ TorusGluedSpace vR vL`. -/
def torusGlued_swap (vL vR : ℤ × ℤ) :
    TorusGluedSpace vL vR ≃ₜ TorusGluedSpace vR vL :=
  ((bridgesTorusGluedEquiv vL vR).symm.trans (torusGluedSpace_swap vL vR)).trans
    (bridgesTorusGluedEquiv vR vL)

/-- Statement-level Weyl-reflection equivariant homeomorphism swapping `(vL, vR)` and `(φ₁, φ₂)`. -/
def torusGlued_reflect_weyl (vL vR : ℤ × ℤ) :
    TorusGluedSpace vL vR ≃ₜ
      TorusGluedSpace (applyMat2Z angularSwapMat vR) (applyMat2Z angularSwapMat vL) :=
  ((bridgesTorusGluedEquiv vL vR).symm.trans (torusGluedSpace_reflect_weyl vL vR)).trans
    (bridgesTorusGluedEquiv _ _)

lemma torusGlued_canon_left_symm_act (vL vR : ℤ × ℤ) (θ₁ θ₂ : ℝ) (x : TorusGluedSpace vL vR) :
    (torusGlued_canon_left vL vR).symm
      (torusGluedAct (canonPrim vL) vR θ₁ θ₂ (torusGlued_canon_left vL vR x)) =
    torusGluedAct vL vR θ₁ θ₂ x := by
  unfold torusGlued_canon_left
  split_ifs with h
  · exact torusGlued_cast_symm_act _ rfl θ₁ θ₂ x
  · simp only [Homeomorph.trans_apply, Homeomorph.symm_trans_apply]
    rw [torusGlued_cast_symm_act]
    induction x using Quotient.ind with
    | _ p => rfl

lemma torusGlued_canon_right_symm_act (vL vR : ℤ × ℤ) (θ₁ θ₂ : ℝ) (x : TorusGluedSpace vL vR) :
    (torusGlued_canon_right vL vR).symm
      (torusGluedAct vL (canonPrim vR) θ₁ θ₂ (torusGlued_canon_right vL vR x)) =
    torusGluedAct vL vR θ₁ θ₂ x := by
  unfold torusGlued_canon_right
  split_ifs with h
  · exact torusGlued_cast_symm_act rfl _ θ₁ θ₂ x
  · simp only [Homeomorph.trans_apply, Homeomorph.symm_trans_apply]
    rw [torusGlued_cast_symm_act]
    induction x using Quotient.ind with
    | _ p => rfl

lemma torusGlued_swap_symm_act (vL vR : ℤ × ℤ) (θ₁ θ₂ : ℝ) (x : TorusGluedSpace vL vR) :
    (torusGlued_swap vL vR).symm
      (torusGluedAct vR vL θ₁ θ₂ (torusGlued_swap vL vR x)) =
    torusGluedAct vL vR θ₁ θ₂ x := by
  unfold torusGlued_swap
  induction x using Quotient.ind with
  | _ p =>
    rcases p with ⟨s, φ⟩
    change Quotient.mk _ (⟨1 - (1 - s.1), _⟩, _) = Quotient.mk _ (s, _)
    congr 1
    exact Prod.ext (Subtype.ext (by change 1 - (1 - s.1) = s.1; ring)) rfl

lemma torusGlued_reflect_weyl_symm_act (vL vR : ℤ × ℤ) (ψ₁ ψ₂ : ℝ) (x : TorusGluedSpace vL vR) :
    (torusGlued_reflect_weyl vL vR).symm
      (torusGluedAct (applyMat2Z angularSwapMat vR) (applyMat2Z angularSwapMat vL) ψ₁ ψ₂
        (torusGlued_reflect_weyl vL vR x)) =
    torusGluedAct vL vR ψ₂ ψ₁ x := by
  unfold torusGlued_reflect_weyl
  have hauto : ∀ φ : Bridges.Torus2,
      torusAuto angularSwapMat angularSwapMat_det_natAbs φ = (φ.2, φ.1) := fun φ => by
    ext <;> simp [torusAuto, torusEnd, angularSwapMat]
  have hauto_symm : ∀ φ : Bridges.Torus2,
      (torusAuto angularSwapMat angularSwapMat_det_natAbs).symm φ = (φ.2, φ.1) := fun φ => by
    have hinv : gl2ZInv angularSwapMat = angularSwapMat := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [gl2ZInv, angularSwapMat, Matrix.det_fin_two, Matrix.adjugate_fin_two]
    change torusEnd (gl2ZInv angularSwapMat) φ = (φ.2, φ.1)
    rw [hinv]
    ext <;> simp [torusEnd, angularSwapMat]
  induction x using Quotient.ind with
  | _ p =>
    rcases p with ⟨s, φ⟩
    change Quotient.mk _ (⟨1 - (1 - s.1), _⟩,
      (torusAuto angularSwapMat angularSwapMat_det_natAbs).symm
        ((torusAuto angularSwapMat angularSwapMat_det_natAbs φ).1 + (ψ₁ : S1),
         (torusAuto angularSwapMat angularSwapMat_det_natAbs φ).2 + (ψ₂ : S1))) =
      Quotient.mk _ (s, (φ.1 + (ψ₂ : S1), φ.2 + (ψ₁ : S1)))
    congr 1
    refine Prod.ext (Subtype.ext (by change 1 - (1 - s.1) = s.1; ring)) ?_
    rw [hauto, hauto_symm]

/-! ## 3. Raw Axis Rod Pattern & Combinatorics -/

/-- Every axis-axis corner lies in `S.exterior`, is non-regular, and maps to `y = 0`. -/
lemma axisCorner_mem_exterior {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {p : S.M} (hp : p ∈ axisCorners S) : p ∈ S.exterior := by
  rcases c1.corners_cover p hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · have cc := c1.cornerLeftChart i
    rw [← cc.map_zero]; exact cc.map_mem_exterior 0 (by simp [cc.δ_pos])
  · have cc := c1.cornerRightChart j
    rw [← cc.map_zero]; exact cc.map_mem_exterior 0 (by simp [cc.δ_pos])

lemma axisCorner_not_regular {S : SmoothVacuumBlackHoleExterior} {p : S.M}
    (hp : p ∈ axisCorners S) : p ∉ regularExterior S := fun hreg => by
  have h0 := hreg.2 ![1, 0] (by simp [hp.2.1])
  have := congrFun h0 0; norm_num at this

lemma axisCorner_orbitMapRaw_fst {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {p : S.M} (hp : p ∈ axisCorners S) :
    (orbitMapRaw raw p).1 = 0 := by
  have hp_ext := axisCorner_mem_exterior (c1 := c1) hp
  have hnn := orbitMapRaw_nonneg raw hp_ext
  have hnotpos : ¬ 0 < (orbitMapRaw raw p).1 := fun h =>
    axisCorner_not_regular hp ((orbitMapRaw_pos_iff raw hp_ext).mp h)
  linarith

/-- Finite set of all raw Weyl axis-corner heights `(orbitMapRaw raw p).2` for `p ∈ axisCorners S`. -/
def rawAllCorners {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) : Finset ℝ :=
  (Finset.univ.image fun i : Fin c1.nLeft => (orbitMapRaw raw (c1.cornerLeft i)).2) ∪
  (Finset.univ.image fun j : Fin c1.nRight => (orbitMapRaw raw (c1.cornerRight j)).2)

lemma mem_rawAllCorners_iff {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) (x : ℝ) :
    x ∈ rawAllCorners raw ↔ ∃ p ∈ axisCorners S, orbitMapRaw raw p = (0, x) := by
  constructor
  · intro hx
    rw [rawAllCorners, Finset.mem_union] at hx
    rcases hx with hL | hR
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL
      exact ⟨c1.cornerLeft i, c1.cornerLeft_mem i,
        Prod.ext (axisCorner_orbitMapRaw_fst raw (c1.cornerLeft_mem i)) rfl⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hR
      exact ⟨c1.cornerRight j, c1.cornerRight_mem j,
        Prod.ext (axisCorner_orbitMapRaw_fst raw (c1.cornerRight_mem j)) rfl⟩
  · rintro ⟨p, hp, hpx⟩
    have hx : x = (orbitMapRaw raw p).2 := (congrArg Prod.snd hpx).symm
    rw [rawAllCorners, Finset.mem_union, hx]
    rcases c1.corners_cover p hp with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)

/-- Raw left axis corners (`x < bd.x_min`). -/
def rawLeftCorners {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw) : Finset ℝ :=
  (rawAllCorners raw).filter (· < bd.x_min)

/-- Raw right axis corners (`bd.x_max < x`). -/
def rawRightCorners {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw) : Finset ℝ :=
  (rawAllCorners raw).filter (bd.x_max < ·)

/-- Open subset of `ℝ` consisting of all raw open-axis coordinates (disjoint from `[x_min, x_max]`
and from all axis corners). -/
def rawOpenAxisSet {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw) : Set ℝ :=
  {x : ℝ | x ∉ Icc bd.x_min bd.x_max ∧ x ∉ rawAllCorners raw}

lemma rawAllCorners_disjoint_horizon {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw)
    {x : ℝ} (hx : x ∈ rawAllCorners raw) :
    x < bd.x_min ∨ bd.x_max < x := by
  obtain ⟨p, hp, hpx⟩ := (mem_rawAllCorners_iff raw x).mp hx
  have hnot := fun hcc => bd.horizon_disjoint_exterior p (axisCorner_mem_exterior (c1 := c1) hp) x hcc hpx
  by_contra h
  push Not at h
  exact hnot ⟨h.1, h.2⟩

open Classical in
/-- Canonical sign-normalized primitive axis generator at a raw open-axis height `x`. -/
def rawAxisVec {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) (x : ℝ) : ℤ × ℤ :=
  if h : ∃ v : ℤ × ℤ, PrimitiveLatticeVec v ∧ WeylMap.RodFactorization (gramRaw raw) (rotation v) x
  then canonPrim h.choose
  else (0, 1)

/-- 1D-kernel uniqueness for `WeylMap.RodFactorization` with primitive rotation generators:
any two primitive vectors `v₁, v₂` whose rotations lie in the kernel of `G(0, x)` (where `G` has a
`RodFactorization` along `rotation v₁`) satisfy `canonPrim v₁ = canonPrim v₂`. -/
lemma canonPrim_eq_of_rodFactorization_ker {G : Plane → Mat} {x : ℝ} {v₁ v₂ : ℤ × ℤ}
    (hv₁ : PrimitiveLatticeVec v₁) (hv₂ : PrimitiveLatticeVec v₂)
    (hfac : WeylMap.RodFactorization G (rotation v₁) x)
    (hker₂ : G (0, x) *ᵥ rotation v₂ = 0) :
    canonPrim v₁ = canonPrim v₂ := by
  obtain ⟨B, _, hB_det, hB_eq⟩ := hfac.exists_factor
  have hG0 : G (0, x) = B (0, x) * (1 - WeylMap.rodProj (rotation v₁)) := by
    simpa [WeylMap.rodDiag] using hB_eq.self_of_nhds
  rw [hG0, ← Matrix.mulVec_mulVec] at hker₂
  have hunit : IsUnit (B (0, x)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hB_det)
  have hsub : (1 - WeylMap.rodProj (rotation v₁)) *ᵥ rotation v₂ = 0 :=
    Matrix.mulVec_injective_iff_isUnit.mpr hunit (by simpa [Matrix.mulVec_zero] using hker₂)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
  have hv_eq : rotation v₂ = (dualVector (rotation v₁) ⬝ᵥ rotation v₂) • rotation v₁ := by
    simpa [WeylMap.rodProj, Matrix.vecMulVec_mulVec] using hsub
  set t := dualVector (rotation v₁) ⬝ᵥ rotation v₂
  have h1 : (v₂.1 : ℝ) = t * (v₁.1 : ℝ) := by simpa [rotation] using congrFun hv_eq 1
  have h2 : (v₂.2 : ℝ) = t * (v₁.2 : ℝ) := by simpa [rotation] using congrFun hv_eq 2
  have hdetR : ((v₁.1 * v₂.2 - v₁.2 * v₂.1 : ℤ) : ℝ) = 0 := by
    push_cast; rw [h1, h2]; ring
  have hdet : v₁.1 * v₂.2 = v₁.2 * v₂.1 := sub_eq_zero.mp (Int.cast_eq_zero.mp hdetR)
  have hbez1 : Int.gcdA v₁.1 v₁.2 * v₁.1 + Int.gcdB v₁.1 v₁.2 * v₁.2 = 1 := by
    have h := Int.gcd_eq_gcd_ab v₁.1 v₁.2; rw [hv₁] at h; push_cast at h; linarith
  have hbez2 : Int.gcdA v₂.1 v₂.2 * v₂.1 + Int.gcdB v₂.1 v₂.2 * v₂.2 = 1 := by
    have h := Int.gcd_eq_gcd_ab v₂.1 v₂.2; rw [hv₂] at h; push_cast at h; linarith
  let c : ℤ := Int.gcdA v₁.1 v₁.2 * v₂.1 + Int.gcdB v₁.1 v₁.2 * v₂.2
  have hc1 : v₂.1 = c * v₁.1 := by dsimp only [c]; linear_combination -v₂.1 * hbez1 - Int.gcdB v₁.1 v₁.2 * hdet
  have hc2 : v₂.2 = c * v₁.2 := by dsimp only [c]; linear_combination -v₂.2 * hbez1 + Int.gcdA v₁.1 v₁.2 * hdet
  let c' : ℤ := Int.gcdA v₂.1 v₂.2 * v₁.1 + Int.gcdB v₂.1 v₂.2 * v₁.2
  have hcc' : c * c' = 1 := by
    dsimp only [c']; linear_combination hbez2 - Int.gcdA v₂.1 v₂.2 * hc1 - Int.gcdB v₂.1 v₂.2 * hc2
  have hpm : v₁ = v₂ ∨ v₁ = (-v₂.1, -v₂.2) := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hcc' with hc_eq | hc_eq
    · exact Or.inl (Prod.ext (by rw [hc1, hc_eq, one_mul]) (by rw [hc2, hc_eq, one_mul]))
    · exact Or.inr (Prod.ext (by rw [hc1, hc_eq]; ring) (by rw [hc2, hc_eq]; ring))
  exact canonPrim_eq_of_pm hv₁ hv₂ hpm

lemma rawAxisVec_eq_of_rod {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    (raw : RawGlobalWeylDiffeo S c1) {x : ℝ} {v : ℤ × ℤ}
    (hv : PrimitiveLatticeVec v)
    (hfac : WeylMap.RodFactorization (gramRaw raw) (rotation v) x) :
    rawAxisVec raw x = canonPrim v := by
  have hex : ∃ w : ℤ × ℤ, PrimitiveLatticeVec w ∧ WeylMap.RodFactorization (gramRaw raw) (rotation w) x :=
    ⟨v, hv, hfac⟩
  simp only [rawAxisVec, hex, ↓reduceDIte]
  obtain ⟨hw_prim, hw_fac⟩ := hex.choose_spec
  have hker_v : gramRaw raw (0, x) *ᵥ rotation v = 0 := by
    obtain ⟨B, _, _, hB_eq⟩ := hfac.exists_factor
    have hG0 : gramRaw raw (0, x) = B (0, x) * (1 - WeylMap.rodProj (rotation v)) := by
      simpa [WeylMap.rodDiag] using hB_eq.self_of_nhds
    rw [hG0, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      WeylMap.rodProj_mulVec_self hfac.nonzero, sub_self, Matrix.mulVec_zero]
  exact canonPrim_eq_of_rodFactorization_ker hw_prim hv hw_fac hker_v

lemma rodFactorization_canonPrim {G : Plane → Mat} {x : ℝ} {v : ℤ × ℤ}
    (hfac : WeylMap.RodFactorization G (rotation v) x) :
    WeylMap.RodFactorization G (rotation (canonPrim v)) x := by
  obtain ⟨c, hc, hrot⟩ := rotation_canonPrim_eq_smul v
  have hc_ne : c ≠ 0 := by rcases hc with rfl | rfl <;> norm_num
  have htr := rodFactorization_transform hfac (τ := 1) (x₀ := 0) (c := c) (K := 1)
    (Or.inl rfl) hc_ne (by simp)
  simpa [hrot] using htr

/-- Local existence and local constancy of `rawAxisVec raw` at every raw open-axis point. -/
lemma rawAxisVec_local {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw)
    {x₀ : ℝ} (hx₀ : x₀ ∈ rawOpenAxisSet bd) :
    ∃ b' > 0,
      PrimitiveLatticeVec (rawAxisVec raw x₀) ∧
      (0 < (rawAxisVec raw x₀).1 ∨ (rawAxisVec raw x₀).1 = 0 ∧ 0 < (rawAxisVec raw x₀).2) ∧
      ∀ x ∈ Ioo (x₀ - b') (x₀ + b'),
        rawAxisVec raw x = rawAxisVec raw x₀ ∧
        WeylMap.RodFactorization (gramRaw raw) (rotation (rawAxisVec raw x₀)) x := by
  obtain ⟨p, ⟨hp_sl, hp_ext⟩, hp_orb⟩ := orbitMapRaw_surj_axis raw bd hx₀.1
  have hp_notreg : p ∉ regularExterior S := fun hr => by
    have hpos := (orbitMapRaw_pos_iff raw hp_ext).mpr hr
    rw [hp_orb] at hpos; exact lt_irrefl 0 hpos
  have hp_notcor : p ∉ axisCorners S := fun hc =>
    hx₀.2 ((mem_rawAllCorners_iff raw x₀).mpr ⟨p, hc, hp_orb⟩)
  obtain ⟨v, ⟨oc⟩⟩ := c1.openAxisCharts p ⟨hp_sl, hp_ext⟩ hp_notreg hp_notcor
  have hv_prim : PrimitiveLatticeVec v := (primitive_of_index_one oc.unimodular).1
  obtain ⟨x_c, _, b', _, _, hb'_pos, _, _, _, _, _, _, horb_p, _, hrod_all, _⟩ :=
    openAxis_weyl_extension raw oc hp_sl hp_ext
  have hxc : x_c = x₀ := congrArg Prod.snd (horb_p.symm.trans hp_orb)
  subst x_c
  have hfac0 : WeylMap.RodFactorization (gramRaw raw) (rotation v) x₀ := by
    simpa [rotation] using (hrod_all x₀ ⟨by linarith, by linarith⟩).1
  have hvec0 : rawAxisVec raw x₀ = canonPrim v := rawAxisVec_eq_of_rod raw hv_prim hfac0
  have hsp := canonPrim_spec hv_prim
  refine ⟨b', hb'_pos, hvec0 ▸ hsp.1, hvec0 ▸ hsp.2, fun x hx => ?_⟩
  have hfacx : WeylMap.RodFactorization (gramRaw raw) (rotation v) x := by
    simpa [rotation] using (hrod_all x hx).1
  exact ⟨(rawAxisVec_eq_of_rod raw hv_prim hfacx).trans hvec0.symm,
    hvec0 ▸ rodFactorization_canonPrim hfacx⟩

/-- On any preconnected subset `I ⊆ rawOpenAxisSet bd` (e.g., any open interval), `rawAxisVec raw`
is constant. -/
lemma rawAxisVec_const_on {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw)
    {I : Set ℝ} (hI_conn : IsPreconnected I) (hI_sub : I ⊆ rawOpenAxisSet bd)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I) :
    rawAxisVec raw x₁ = rawAxisVec raw x₂ := by
  let v₀ := rawAxisVec raw x₁
  let U := {x ∈ rawOpenAxisSet bd | rawAxisVec raw x = v₀}
  let V := {x ∈ rawOpenAxisSet bd | rawAxisVec raw x ≠ v₀}
  have hopen_raw : IsOpen (rawOpenAxisSet bd) := by
    have heq : rawOpenAxisSet bd = (Icc bd.x_min bd.x_max)ᶜ ∩ (↑(rawAllCorners raw) : Set ℝ)ᶜ := rfl
    rw [heq]
    exact isClosed_Icc.isOpen_compl.inter (rawAllCorners raw).finite_toSet.isClosed.isOpen_compl
  have hU_open : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨b', hb', _, _, hloc⟩ := rawAxisVec_local bd hx.1
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen_raw x hx.1
    let r := min b' δ
    refine ⟨Ioo (x - r) (x + r), fun y hy => ?_, isOpen_Ioo, ⟨by linarith [lt_min hb' hδ_pos], by linarith [lt_min hb' hδ_pos]⟩⟩
    have hy_open : y ∈ rawOpenAxisSet bd := hδ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1, min_le_right b' δ], by linarith [hy.2, min_le_right b' δ]⟩)
    have hy_eq := (hloc y ⟨by linarith [hy.1, min_le_left b' δ], by linarith [hy.2, min_le_left b' δ]⟩).1
    exact ⟨hy_open, hy_eq.trans hx.2⟩
  have hV_open : IsOpen V := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨b', hb', _, _, hloc⟩ := rawAxisVec_local bd hx.1
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hopen_raw x hx.1
    let r := min b' δ
    refine ⟨Ioo (x - r) (x + r), fun y hy => ?_, isOpen_Ioo, ⟨by linarith [lt_min hb' hδ_pos], by linarith [lt_min hb' hδ_pos]⟩⟩
    have hy_open : y ∈ rawOpenAxisSet bd := hδ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1, min_le_right b' δ], by linarith [hy.2, min_le_right b' δ]⟩)
    have hy_eq := (hloc y ⟨by linarith [hy.1, min_le_left b' δ], by linarith [hy.2, min_le_left b' δ]⟩).1
    exact ⟨hy_open, by rw [hy_eq]; exact hx.2⟩
  by_contra hne
  have hcov : I ⊆ U ∪ V := fun x hx => by
    by_cases h : rawAxisVec raw x = v₀
    · exact Or.inl ⟨hI_sub hx, h⟩
    · exact Or.inr ⟨hI_sub hx, h⟩
  obtain ⟨y, _, hyU, hyV⟩ := hI_conn U V hU_open hV_open hcov
    ⟨x₁, hx₁, hI_sub hx₁, rfl⟩ ⟨x₂, hx₂, hI_sub hx₂, Ne.symm hne⟩
  exact hyV.2 hyU.2

/-- If `p ∈ S.exterior` has `orbitMapRaw raw p = (0, x)` (`x ∈ rawOpenAxisSet bd`) and primitive
stabilizer `v`, then `rawAxisVec raw x = canonPrim v`. -/
lemma rawAxisVec_eq_of_exterior_stab {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw)
    {p : S.M} (hp_ext : p ∈ S.exterior) {x : ℝ} (hx : x ∈ rawOpenAxisSet bd)
    (horb : orbitMapRaw raw p = (0, x))
    {v : ℤ × ℤ} (hv : PrimitiveLatticeVec v)
    (hstab : (v.1 : ℝ) • S.Φ₁ p + (v.2 : ℝ) • S.Φ₂ p = 0) :
    rawAxisVec raw x = canonPrim v := by
  obtain ⟨b', hb', hprim0, _, hloc⟩ := rawAxisVec_local bd hx
  have hfac0 := (hloc x ⟨by linarith, by linarith⟩).2
  have hker : gramRaw raw (0, x) *ᵥ rotation v = 0 := by
    rw [← horb, gramRaw_eq_killingGram_exterior raw hp_ext]
    ext i
    have h1 : (S.killingGram p *ᵥ rotation v) i =
        S.killingGram p i 1 * (v.1 : ℝ) + S.killingGram p i 2 * (v.2 : ℝ) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rotation]
    have h2 : S.killingGram p i 1 * (v.1 : ℝ) + S.killingGram p i 2 * (v.2 : ℝ) =
        S.g.form p (killingVec S i p) ((v.1 : ℝ) • S.Φ₁ p + (v.2 : ℝ) • S.Φ₂ p) := by
      simp [map_add, map_smul, smul_eq_mul, killingGram_apply, killingVec]; ring
    rw [h1, h2, hstab, map_zero]; rfl
  have hcanon := canonPrim_eq_of_rodFactorization_ker hprim0 hv hfac0 hker
  have hself : canonPrim (rawAxisVec raw x) = rawAxisVec raw x := by
    have hs := (rawAxisVec_local bd hx).choose_spec.2.2.1
    simp only [canonPrim, hs, ↓reduceIte]
  rwa [hself] at hcanon

/-- Corner unimodularity at any raw axis corner `x₀ ∈ rawAllCorners raw`:
for any open points `xL ∈ Ioo (x₀ - η) x₀` and `xR ∈ Ioo x₀ (x₀ + η)` with both intervals
contained in `rawOpenAxisSet bd`, `index (rawAxisVec raw xL) (rawAxisVec raw xR) = 1`. -/
lemma rawAxisVec_corner_unimod {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw)
    {x₀ η : ℝ} (hx₀ : x₀ ∈ rawAllCorners raw) (hη : 0 < η)
    (hL_sub : Ioo (x₀ - η) x₀ ⊆ rawOpenAxisSet bd)
    (hR_sub : Ioo x₀ (x₀ + η) ⊆ rawOpenAxisSet bd)
    {xL xR : ℝ} (hxL : xL ∈ Ioo (x₀ - η) x₀) (hxR : xR ∈ Ioo x₀ (x₀ + η)) :
    index (rawAxisVec raw xL) (rawAxisVec raw xR) = 1 := by
  obtain ⟨p₀, hp₀, horb₀⟩ := (mem_rawAllCorners_iff raw x₀).mp hx₀
  have hchart : ∃ v₁ v₂ : ℤ × ℤ, Nonempty (AxisCornerBochnerChart S p₀ v₁ v₂) := by
    rcases c1.corners_cover p₀ hp₀ with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨c1.rodLeft i.castSucc, c1.rodLeft i.succ, ⟨c1.cornerLeftChart i⟩⟩
    · exact ⟨c1.rodRight j.castSucc, c1.rodRight j.succ, ⟨c1.cornerRightChart j⟩⟩
  obtain ⟨v₁, v₂, ⟨cc⟩⟩ := hchart
  obtain ⟨hv₁, hv₂⟩ := primitive_of_index_one cc.unimodular
  obtain ⟨x_c, U_M, _, _, hUM_ext, _, _, _, horb_c, _, _, hgerms⟩ :=
    axisCorner_weyl_extension raw cc
  have hxc : x_c = x₀ := congrArg Prod.snd (horb_c.symm.trans horb₀)
  subst hxc
  obtain ⟨pL, pR, hpL_U, hpR_U, hpL1, hpL2, hpR1, hpR2, _, _, _, _, hstabs⟩ := hgerms η hη
  have heqL : rawAxisVec raw xL = rawAxisVec raw (orbitMapRaw raw pL).2 :=
    rawAxisVec_const_on bd isPreconnected_Ioo hL_sub hxL hpL2
  have heqR : rawAxisVec raw xR = rawAxisVec raw (orbitMapRaw raw pR).2 :=
    rawAxisVec_const_on bd isPreconnected_Ioo hR_sub hxR hpR2
  rw [heqL, heqR]
  rcases hstabs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [rawAxisVec_eq_of_exterior_stab bd (hUM_ext hpL_U) (hL_sub hpL2) (Prod.ext hpL1 rfl) hv₁ h1,
        rawAxisVec_eq_of_exterior_stab bd (hUM_ext hpR_U) (hR_sub hpR2) (Prod.ext hpR1 rfl) hv₂ h2,
        index_canonPrim]
    exact cc.unimodular
  · rw [rawAxisVec_eq_of_exterior_stab bd (hUM_ext hpL_U) (hL_sub hpL2) (Prod.ext hpL1 rfl) hv₂ h1,
        rawAxisVec_eq_of_exterior_stab bd (hUM_ext hpR_U) (hR_sub hpR2) (Prod.ext hpR1 rfl) hv₁ h2,
        index_canonPrim, index_symm]
    exact cc.unimodular

/-- Sample point strictly to the right of `i` and strictly below every site `k ∈ S_sites` with `i < k`. -/
def outwardSample (S_sites : Finset ℝ) (i : ℝ) : ℝ :=
  if hne : (S_sites.filter (i < ·)).Nonempty then
    (i + (S_sites.filter (i < ·)).min' hne) / 2
  else i + 1

lemma lt_outwardSample (S_sites : Finset ℝ) (i : ℝ) : i < outwardSample S_sites i := by
  unfold outwardSample
  split_ifs with hne
  · have hm : i < (S_sites.filter (i < ·)).min' hne :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    linarith
  · linarith

lemma outwardSample_lt_of_gt {S_sites : Finset ℝ} {i k : ℝ} (hk : k ∈ S_sites) (hik : i < k) :
    outwardSample S_sites i < k := by
  have hne : (S_sites.filter (i < ·)).Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk, hik⟩⟩
  unfold outwardSample
  simp only [hne, ↓reduceDIte]
  have hle : (S_sites.filter (i < ·)).min' hne ≤ k :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hk, hik⟩)
  linarith

lemma outwardSample_of_max {S_sites : Finset ℝ} {i : ℝ} (hmax : ∀ k ∈ S_sites, k ≤ i) :
    outwardSample S_sites i = i + 1 := by
  unfold outwardSample
  have hnot : ¬ (S_sites.filter (i < ·)).Nonempty := by
    rintro ⟨k, hk⟩
    have h1 := Finset.mem_filter.mp hk
    linarith [hmax k h1.1, h1.2]
  simp only [hnot, ↓reduceDIte]

/-- Shifted-coordinate right `Chain` (for `τ = 1`, `x_shift = x - bd.x_min`, horizon `[0, h]`). -/
def unreflRightSites {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw) : Finset ℝ :=
  insert (bd.x_max - bd.x_min) ((rawRightCorners bd).image (fun x => x - bd.x_min))

/-- Shifted-coordinate left `Chain` sites (for `τ = 1`, `x_shift = x - bd.x_min`, left height `h - i`). -/
def unreflLeftSites {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw) : Finset ℝ :=
  insert (bd.x_max - bd.x_min) ((rawLeftCorners bd).image (fun x => bd.x_max - x))

/-- Unreflected (`τ = 1`, `basis = 1`) right `Chain`. -/
def unreflRightChain {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw) : Chain :=
  let h := bd.x_max - bd.x_min
  let S_R := unreflRightSites bd
  { sites := S_R
    rod := fun i => rawAxisVec raw (outwardSample S_R i + bd.x_min)
    tip := S_R.max' ⟨h, Finset.mem_insert_self h _⟩ }

/-- Unreflected (`τ = 1`, `basis = 1`) left `Chain`. -/
def unreflLeftChain {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw) : Chain :=
  let h := bd.x_max - bd.x_min
  let S_L := unreflLeftSites bd
  { sites := S_L
    rod := fun i => rawAxisVec raw (bd.x_max - outwardSample S_L i)
    tip := S_L.max' ⟨h, Finset.mem_insert_self h _⟩ }

/-- Unreflected (`τ = 1`, `basis = 1`) `Pattern`. -/
def unreflPattern {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw) : Pattern where
  h := bd.x_max - bd.x_min
  left := unreflLeftChain bd
  right := unreflRightChain bd
  generator := ![1, S.Ω₁, S.Ω₂]
  angles := fun _ => Angles.smooth

/-- Complete combinatorial and analytic verification of `unreflPattern bd` in the unreflected
(`τ = 1, x' = x - bd.x_min, basis = 1`) gauge. -/
theorem unreflPattern_props {S : SmoothVacuumBlackHoleExterior} {c1 : OrbitManifoldData S}
    {raw : RawGlobalWeylDiffeo S c1} (bd : RawHorizonBoundaryData raw) :
    let e := unreflPattern bd
    (∀ d : End, e.h ∈ (e.chain d).sites) ∧
    (∀ d : End, (e.chain d).tip ∈ (e.chain d).sites) ∧
    (∀ d : End, ∀ i ∈ (e.chain d).sites, e.h ≤ i ∧ i ≤ (e.chain d).tip) ∧
    (∀ d : End, (e.chain d).rod (e.chain d).tip = d.standard) ∧
    (∀ d : End, ∀ i ∈ (e.chain d).sites,
      let u := (e.chain d).rod i
      Int.gcd u.1 u.2 = 1 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2)) ∧
    (∀ d : End, ∀ i ∈ (e.chain d).sites, ∀ j ∈ (e.chain d).sites,
      adjacent (e.chain d).sites i j → index ((e.chain d).rod i) ((e.chain d).rod j) = 1) ∧
    (∀ d : End, ∀ i ∈ (e.chain d).sites.erase e.h,
      ∃ p₀ ∈ axisCorners S, orbitMapRaw raw p₀ = (0, d.height e.h i + bd.x_min)) ∧
    (∀ x : ℝ, x ∉ e.endpoints →
      WeylMap.RodFactorization (gramRaw raw) (e.n x) (x + bd.x_min)) ∧
    (∃ hH : S.H ≃ₜ TorusGluedSpace (e.left.rod e.h) (e.right.rod e.h),
      ∀ (θ₁ θ₂ : ℝ) (q : S.H),
        S.horizonEmb (hH.symm (torusGluedAct (e.left.rod e.h) (e.right.rod e.h) θ₁ θ₂ (hH q))) =
          S.axialFlow θ₁ θ₂ (S.horizonEmb q)) := by
  intro e
  set h := bd.x_max - bd.x_min
  set S_R := unreflRightSites bd
  set S_L := unreflLeftSites bd
  have hh_nn : 0 ≤ h := sub_nonneg.mpr bd.x_min_le
  -- Basic membership and order bounds on `S_R` and `S_L`
  have hSR_ge : ∀ i ∈ S_R, h ≤ i := by
    intro i hi
    dsimp only [S_R, unreflRightSites] at hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact le_rfl
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      have hxgt : bd.x_max < x := (Finset.mem_filter.mp hx).2
      linarith
  have hSL_ge : ∀ i ∈ S_L, h ≤ i := by
    intro i hi
    dsimp only [S_L, unreflLeftSites] at hi
    rw [Finset.mem_insert] at hi
    rcases hi with rfl | hi
    · exact le_rfl
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      have hxlt : x < bd.x_min := (Finset.mem_filter.mp hx).2
      linarith
  have h_start : ∀ d : End, e.h ∈ (e.chain d).sites := fun d => by
    cases d <;> exact Finset.mem_insert_self h _
  have h_last : ∀ d : End, (e.chain d).tip ∈ (e.chain d).sites := fun d => by
    cases d
    · exact Finset.max'_mem S_L ⟨h, Finset.mem_insert_self h _⟩
    · exact Finset.max'_mem S_R ⟨h, Finset.mem_insert_self h _⟩
  have h_bounds : ∀ d : End, ∀ i ∈ (e.chain d).sites, e.h ≤ i ∧ i ≤ (e.chain d).tip := fun d i hi => by
    cases d
    · exact ⟨hSL_ge i hi, Finset.le_max' S_L i hi⟩
    · exact ⟨hSR_ge i hi, Finset.le_max' S_R i hi⟩
  -- Open interval containment in `rawOpenAxisSet bd` for intervals avoiding `S_R` / `S_L`
  have hR_open_of_not_mem : ∀ u : ℝ, h < u → u ∉ S_R → u + bd.x_min ∈ rawOpenAxisSet bd := by
    intro u hu hu_not
    refine ⟨fun hcc => by linarith [hcc.2], fun hcor => hu_not ?_⟩
    dsimp only [S_R, unreflRightSites]
    rw [Finset.mem_insert]; right
    refine Finset.mem_image.mpr ⟨u + bd.x_min, Finset.mem_filter.mpr ⟨hcor, by linarith⟩, by ring⟩
  have hL_open_of_not_mem : ∀ u : ℝ, h < u → u ∉ S_L → bd.x_max - u ∈ rawOpenAxisSet bd := by
    intro u hu hu_not
    refine ⟨fun hcc => by linarith [hcc.1], fun hcor => hu_not ?_⟩
    dsimp only [S_L, unreflLeftSites]
    rw [Finset.mem_insert]; right
    refine Finset.mem_image.mpr ⟨bd.x_max - u, Finset.mem_filter.mpr ⟨hcor, by linarith⟩, by ring⟩
  have hR_sample_open : ∀ i ∈ S_R, outwardSample S_R i + bd.x_min ∈ rawOpenAxisSet bd := by
    intro i hi
    refine hR_open_of_not_mem (outwardSample S_R i) (lt_of_le_of_lt (hSR_ge i hi) (lt_outwardSample S_R i)) ?_
    intro hmem
    have hlt := lt_outwardSample S_R i
    exact (lt_irrefl _ (outwardSample_lt_of_gt hmem hlt))
  have hL_sample_open : ∀ i ∈ S_L, bd.x_max - outwardSample S_L i ∈ rawOpenAxisSet bd := by
    intro i hi
    refine hL_open_of_not_mem (outwardSample S_L i) (lt_of_le_of_lt (hSL_ge i hi) (lt_outwardSample S_L i)) ?_
    intro hmem
    have hlt := lt_outwardSample S_L i
    exact (lt_irrefl _ (outwardSample_lt_of_gt hmem hlt))
  -- Primitivity & canonical sign of all chain rods
  have h_prim : ∀ d : End, ∀ i ∈ (e.chain d).sites,
      let u := (e.chain d).rod i
      Int.gcd u.1 u.2 = 1 ∧ (0 < u.1 ∨ u.1 = 0 ∧ 0 < u.2) := by
    intro d i hi
    cases d
    · obtain ⟨_, _, h1, h2, _⟩ := rawAxisVec_local bd (hL_sample_open i hi)
      exact ⟨h1, h2⟩
    · obtain ⟨_, _, h1, h2, _⟩ := rawAxisVec_local bd (hR_sample_open i hi)
      exact ⟨h1, h2⟩
  -- Far rods (`(0, 1)` on left, `(1, 0)` on right)
  have h_far : ∀ d : End, (e.chain d).rod (e.chain d).tip = d.standard := by
    intro d
    cases d
    · -- Left far ray: `Iio (bd.x_max - tip_L)` lies in `rawOpenAxisSet bd`
      let tipL := e.left.tip
      have htipL_max : ∀ k ∈ S_L, k ≤ tipL := fun k hk => Finset.le_max' S_L k hk
      have hsamp : outwardSample S_L tipL = tipL + 1 := outwardSample_of_max htipL_max
      have hray_sub : Iio (bd.x_max - tipL) ⊆ rawOpenAxisSet bd := fun x hx => by
        change x < bd.x_max - tipL at hx
        have hu : h < bd.x_max - x := by
          have hht : h ≤ tipL := hSL_ge tipL (h_last .left)
          linarith
        have hnot : bd.x_max - x ∉ S_L := fun hmem => by linarith [htipL_max _ hmem]
        simpa [sub_sub_cancel] using hL_open_of_not_mem (bd.x_max - x) hu hnot
      let M : ℝ := |bd.x_max - tipL| + 1
      obtain ⟨⟨pL, hpL_sl, hpL_nr, _, hpL_x, hpL_Φ₂, _⟩, _⟩ := orbitMapRaw_far_axes raw M
      have hpL1 : (orbitMapRaw raw pL).1 = 0 := by
        have hnn := orbitMapRaw_nonneg raw hpL_sl.2
        have hnp : ¬ 0 < (orbitMapRaw raw pL).1 := fun h => hpL_nr ((orbitMapRaw_pos_iff raw hpL_sl.2).mp h)
        linarith
      have hpL_in : (orbitMapRaw raw pL).2 ∈ Iio (bd.x_max - tipL) := by
        change (orbitMapRaw raw pL).2 < bd.x_max - tipL
        have := neg_abs_le (bd.x_max - tipL)
        linarith [hpL_x]
      have hsamp_in : bd.x_max - outwardSample S_L tipL ∈ Iio (bd.x_max - tipL) := by
        rw [hsamp]; change bd.x_max - (tipL + 1) < bd.x_max - tipL; linarith
      have hconst := rawAxisVec_const_on bd isPreconnected_Iio hray_sub hsamp_in hpL_in
      have hstab : ((0 : ℤ) : ℝ) • S.Φ₁ pL + ((1 : ℤ) : ℝ) • S.Φ₂ pL = 0 := by simp [hpL_Φ₂]
      have hprim01 : PrimitiveLatticeVec (0, 1) := by show Int.gcd 0 1 = 1; decide
      have hvL := rawAxisVec_eq_of_exterior_stab bd hpL_sl.2 (hray_sub hpL_in)
        (Prod.ext hpL1 rfl) hprim01 hstab
      change rawAxisVec raw (bd.x_max - outwardSample S_L tipL) = (0, 1)
      rw [hconst, hvL, canonPrim_zero_one]
    · -- Right far ray: `Ioi (tip_R + bd.x_min)` lies in `rawOpenAxisSet bd`
      let tipR := e.right.tip
      have htipR_max : ∀ k ∈ S_R, k ≤ tipR := fun k hk => Finset.le_max' S_R k hk
      have hsamp : outwardSample S_R tipR = tipR + 1 := outwardSample_of_max htipR_max
      have hray_sub : Ioi (tipR + bd.x_min) ⊆ rawOpenAxisSet bd := fun x hx => by
        change tipR + bd.x_min < x at hx
        have hu : h < x - bd.x_min := by
          have hht : h ≤ tipR := hSR_ge tipR (h_last .right)
          linarith
        have hnot : x - bd.x_min ∉ S_R := fun hmem => by linarith [htipR_max _ hmem]
        simpa [sub_add_cancel] using hR_open_of_not_mem (x - bd.x_min) hu hnot
      let M : ℝ := |tipR + bd.x_min| + 1
      obtain ⟨_, ⟨pR, hpR_sl, hpR_nr, _, hpR_x, hpR_Φ₁, _⟩⟩ := orbitMapRaw_far_axes raw M
      have hpR1 : (orbitMapRaw raw pR).1 = 0 := by
        have hnn := orbitMapRaw_nonneg raw hpR_sl.2
        have hnp : ¬ 0 < (orbitMapRaw raw pR).1 := fun h => hpR_nr ((orbitMapRaw_pos_iff raw hpR_sl.2).mp h)
        linarith
      have hpR_in : (orbitMapRaw raw pR).2 ∈ Ioi (tipR + bd.x_min) := by
        change tipR + bd.x_min < (orbitMapRaw raw pR).2
        have := le_abs_self (tipR + bd.x_min)
        linarith [hpR_x]
      have hsamp_in : outwardSample S_R tipR + bd.x_min ∈ Ioi (tipR + bd.x_min) := by
        rw [hsamp]; change tipR + bd.x_min < tipR + 1 + bd.x_min; linarith
      have hconst := rawAxisVec_const_on bd isPreconnected_Ioi hray_sub hsamp_in hpR_in
      have hstab : ((1 : ℤ) : ℝ) • S.Φ₁ pR + ((0 : ℤ) : ℝ) • S.Φ₂ pR = 0 := by simp [hpR_Φ₁]
      have hprim10 : PrimitiveLatticeVec (1, 0) := by show Int.gcd 1 0 = 1; decide
      have hvR := rawAxisVec_eq_of_exterior_stab bd hpR_sl.2 (hray_sub hpR_in)
        (Prod.ext hpR1 rfl) hprim10 hstab
      change rawAxisVec raw (outwardSample S_R tipR + bd.x_min) = (1, 0)
      rw [hconst, hvR, canonPrim_one_zero]
  -- Adjacent unimodularity (`ends_basis`)
  have h_basis : ∀ d : End, ∀ i ∈ (e.chain d).sites, ∀ j ∈ (e.chain d).sites,
      adjacent (e.chain d).sites i j → index ((e.chain d).rod i) ((e.chain d).rod j) = 1 := by
    intro d i hi j hj hadj
    cases d
    · -- Left chain: corner at `x₀ = bd.x_max - j ∈ rawLeftCorners bd`
      have hj_gt : h < j := lt_of_le_of_lt (hSL_ge i hi) hadj.1
      have hj_cor : bd.x_max - j ∈ rawAllCorners raw := by
        have hmem : j ∈ insert h ((rawLeftCorners bd).image (fun x => bd.x_max - x)) := hj
        rw [Finset.mem_insert] at hmem
        rcases hmem with rfl | hmem
        · exact absurd hj_gt (lt_irrefl _)
        · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmem
          have hx_eq : x = bd.x_max - j := by linarith
          rw [← hx_eq]; exact (Finset.mem_filter.mp hx).1
      -- `outwardSample S_L i` lies in `(i, j)`, `outwardSample S_L j` lies in `(j, next)`
      have hsi_gt : i < outwardSample S_L i := lt_outwardSample S_L i
      have hsi_lt : outwardSample S_L i < j := outwardSample_lt_of_gt hj hadj.1
      have hsj_gt : j < outwardSample S_L j := lt_outwardSample S_L j
      let η : ℝ := min (j - i) (outwardSample S_L j - j)
      have hη_pos : 0 < η := lt_min (sub_pos.mpr hadj.1) (sub_pos.mpr hsj_gt)
      have hR_sub : Ioo (bd.x_max - j) (bd.x_max - j + η) ⊆ rawOpenAxisSet bd := fun x hx => by
        have hu_gt : i < bd.x_max - x := by linarith [hx.2, min_le_left (j - i) (outwardSample S_L j - j)]
        have hu_lt : bd.x_max - x < j := by linarith [hx.1]
        have hu_not : bd.x_max - x ∉ S_L := fun hmem => by
          rcases hadj.2 _ hmem with hle | hge <;> linarith
        simpa [sub_sub_cancel] using hL_open_of_not_mem (bd.x_max - x) (lt_of_le_of_lt (hSL_ge i hi) hu_gt) hu_not
      have hL_sub : Ioo (bd.x_max - j - η) (bd.x_max - j) ⊆ rawOpenAxisSet bd := fun x hx => by
        have hu_gt : j < bd.x_max - x := by linarith [hx.2]
        have hu_lt : bd.x_max - x < outwardSample S_L j := by
          linarith [hx.1, min_le_right (j - i) (outwardSample S_L j - j)]
        have hu_not : bd.x_max - x ∉ S_L := fun hmem =>
          not_lt.mpr hu_lt.le (outwardSample_lt_of_gt hmem hu_gt)
        simpa [sub_sub_cancel] using hL_open_of_not_mem (bd.x_max - x) (lt_trans hj_gt hu_gt) hu_not
      let xR_s : ℝ := bd.x_max - j + η / 2
      let xL_s : ℝ := bd.x_max - j - η / 2
      have hI_R_sub : Ioo (bd.x_max - j) (bd.x_max - i) ⊆ rawOpenAxisSet bd := fun x hx => by
        have hu_not : bd.x_max - x ∉ S_L := fun hmem => by
          rcases hadj.2 _ hmem with hle | hge <;> linarith [hx.1, hx.2]
        simpa [sub_sub_cancel] using hL_open_of_not_mem (bd.x_max - x) (by linarith [hSL_ge i hi, hx.2]) hu_not
      have hI_L_sub' : Icc (bd.x_max - outwardSample S_L j) (bd.x_max - j - η / 2) ⊆ rawOpenAxisSet bd := fun x hx => by
        have hu_gt : j < bd.x_max - x := by linarith [hx.2, hη_pos]
        have hu_le : bd.x_max - x ≤ outwardSample S_L j := by linarith [hx.1]
        have hu_not : bd.x_max - x ∉ S_L := fun hmem =>
          not_lt.mpr hu_le (outwardSample_lt_of_gt hmem hu_gt)
        simpa [sub_sub_cancel] using hL_open_of_not_mem (bd.x_max - x) (lt_trans hj_gt hu_gt) hu_not
      have hci : rawAxisVec raw (bd.x_max - outwardSample S_L i) = rawAxisVec raw xR_s :=
        rawAxisVec_const_on bd isPreconnected_Ioo hI_R_sub
          ⟨by linarith [hsi_lt], by linarith [hsi_gt]⟩
          ⟨by dsimp only [xR_s]; linarith [hη_pos],
           by dsimp only [xR_s]; linarith [min_le_left (j - i) (outwardSample S_L j - j), hη_pos]⟩
      have hcj : rawAxisVec raw (bd.x_max - outwardSample S_L j) = rawAxisVec raw xL_s :=
        rawAxisVec_const_on bd isPreconnected_Icc hI_L_sub'
          ⟨le_rfl, by linarith [min_le_right (j - i) (outwardSample S_L j - j), hη_pos]⟩
          ⟨by dsimp only [xL_s]; linarith [min_le_right (j - i) (outwardSample S_L j - j), hη_pos], le_rfl⟩
      change index (rawAxisVec raw (bd.x_max - outwardSample S_L i))
        (rawAxisVec raw (bd.x_max - outwardSample S_L j)) = 1
      rw [hci, hcj, index_symm]
      exact rawAxisVec_corner_unimod bd hj_cor hη_pos hL_sub hR_sub
        ⟨by dsimp only [xL_s]; linarith, by dsimp only [xL_s]; linarith⟩
        ⟨by dsimp only [xR_s]; linarith, by dsimp only [xR_s]; linarith⟩
    · -- Right chain: corner at `x₀ = j + bd.x_min ∈ rawRightCorners bd`
      have hj_gt : h < j := lt_of_le_of_lt (hSR_ge i hi) hadj.1
      have hj_cor : j + bd.x_min ∈ rawAllCorners raw := by
        have hmem : j ∈ insert h ((rawRightCorners bd).image (fun x => x - bd.x_min)) := hj
        rw [Finset.mem_insert] at hmem
        rcases hmem with rfl | hmem
        · exact absurd hj_gt (lt_irrefl _)
        · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmem
          have hx_eq : x = j + bd.x_min := by linarith
          rw [← hx_eq]; exact (Finset.mem_filter.mp hx).1
      have hsi_gt : i < outwardSample S_R i := lt_outwardSample S_R i
      have hsi_lt : outwardSample S_R i < j := outwardSample_lt_of_gt hj hadj.1
      have hsj_gt : j < outwardSample S_R j := lt_outwardSample S_R j
      let η : ℝ := min (j - i) (outwardSample S_R j - j)
      have hη_pos : 0 < η := lt_min (sub_pos.mpr hadj.1) (sub_pos.mpr hsj_gt)
      have hL_sub : Ioo (j + bd.x_min - η) (j + bd.x_min) ⊆ rawOpenAxisSet bd := fun x hx => by
        have hu_gt : i < x - bd.x_min := by linarith [hx.1, min_le_left (j - i) (outwardSample S_R j - j)]
        have hu_lt : x - bd.x_min < j := by linarith [hx.2]
        have hu_not : x - bd.x_min ∉ S_R := fun hmem => by
          rcases hadj.2 _ hmem with hle | hge <;> linarith
        simpa [sub_add_cancel] using hR_open_of_not_mem (x - bd.x_min) (lt_of_le_of_lt (hSR_ge i hi) hu_gt) hu_not
      have hR_sub : Ioo (j + bd.x_min) (j + bd.x_min + η) ⊆ rawOpenAxisSet bd := fun x hx => by
        have hu_gt : j < x - bd.x_min := by linarith [hx.1]
        have hu_lt : x - bd.x_min < outwardSample S_R j := by
          linarith [hx.2, min_le_right (j - i) (outwardSample S_R j - j)]
        have hu_not : x - bd.x_min ∉ S_R := fun hmem =>
          not_lt.mpr hu_lt.le (outwardSample_lt_of_gt hmem hu_gt)
        simpa [sub_add_cancel] using hR_open_of_not_mem (x - bd.x_min) (lt_trans hj_gt hu_gt) hu_not
      let xL_s : ℝ := j + bd.x_min - η / 2
      let xR_s : ℝ := j + bd.x_min + η / 2
      have hI_L_sub : Ioo (i + bd.x_min) (j + bd.x_min) ⊆ rawOpenAxisSet bd := fun x hx => by
        have hu_not : x - bd.x_min ∉ S_R := fun hmem => by
          rcases hadj.2 _ hmem with hle | hge <;> linarith [hx.1, hx.2]
        simpa [sub_add_cancel] using hR_open_of_not_mem (x - bd.x_min) (by linarith [hSR_ge i hi, hx.1]) hu_not
      have hI_R_sub : Icc (j + bd.x_min + η / 2) (outwardSample S_R j + bd.x_min) ⊆ rawOpenAxisSet bd := fun x hx => by
        have hu_gt : j < x - bd.x_min := by linarith [hx.1, hη_pos]
        have hu_le : x - bd.x_min ≤ outwardSample S_R j := by linarith [hx.2]
        have hu_not : x - bd.x_min ∉ S_R := fun hmem =>
          not_lt.mpr hu_le (outwardSample_lt_of_gt hmem hu_gt)
        simpa [sub_add_cancel] using hR_open_of_not_mem (x - bd.x_min) (lt_trans hj_gt hu_gt) hu_not
      have hci : rawAxisVec raw (outwardSample S_R i + bd.x_min) = rawAxisVec raw xL_s :=
        rawAxisVec_const_on bd isPreconnected_Ioo hI_L_sub
          ⟨by linarith [hsi_gt], by linarith [hsi_lt]⟩
          ⟨by dsimp only [xL_s]; linarith [min_le_left (j - i) (outwardSample S_R j - j), hη_pos],
           by dsimp only [xL_s]; linarith [hη_pos]⟩
      have hcj : rawAxisVec raw (outwardSample S_R j + bd.x_min) = rawAxisVec raw xR_s :=
        rawAxisVec_const_on bd isPreconnected_Icc hI_R_sub
          ⟨by linarith [min_le_right (j - i) (outwardSample S_R j - j), hη_pos], le_rfl⟩
          ⟨le_rfl, by dsimp only [xR_s]; linarith [min_le_right (j - i) (outwardSample S_R j - j), hη_pos]⟩
      change index (rawAxisVec raw (outwardSample S_R i + bd.x_min))
        (rawAxisVec raw (outwardSample S_R j + bd.x_min)) = 1
      rw [hci, hcj]
      exact rawAxisVec_corner_unimod bd hj_cor hη_pos hL_sub hR_sub
        ⟨by dsimp only [xL_s]; linarith, by dsimp only [xL_s]; linarith⟩
        ⟨by dsimp only [xR_s]; linarith, by dsimp only [xR_s]; linarith⟩
  -- Corner correspondence
  have h_corners : ∀ d : End, ∀ i ∈ (e.chain d).sites.erase e.h,
      ∃ p₀ ∈ axisCorners S, orbitMapRaw raw p₀ = (0, d.height e.h i + bd.x_min) := by
    intro d i hi
    have ⟨hine, himem⟩ := Finset.mem_erase.mp hi
    cases d
    · rw [show e.chain .left = unreflLeftChain bd from rfl] at himem
      change i ∈ insert h ((rawLeftCorners bd).image (fun x => bd.x_max - x)) at himem
      rcases Finset.mem_insert.mp himem with rfl | hmem
      · exact absurd rfl hine
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmem
        have hEq : End.left.height e.h i + bd.x_min = x := by
          change h - i + bd.x_min = x; linarith
        rw [hEq]
        exact (mem_rawAllCorners_iff raw x).mp (Finset.mem_filter.mp hx).1
    · rw [show e.chain .right = unreflRightChain bd from rfl] at himem
      change i ∈ insert h ((rawRightCorners bd).image (fun x => x - bd.x_min)) at himem
      rcases Finset.mem_insert.mp himem with rfl | hmem
      · exact absurd rfl hine
      · obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmem
        have hEq : End.right.height e.h i + bd.x_min = x := by
          change i + bd.x_min = x; linarith
        rw [hEq]
        exact (mem_rawAllCorners_iff raw x).mp (Finset.mem_filter.mp hx).1
  -- Open-rod factorization for every `x ∉ e.endpoints`
  have h_openRods : ∀ x : ℝ, x ∉ e.endpoints →
      WeylMap.RodFactorization (gramRaw raw) (e.n x) (x + bd.x_min) := by
    intro x hx_not
    have hx_notR : x ∉ S_R := fun hR => hx_not (Finset.mem_union_left _ hR)
    have hx_notL : h - x ∉ S_L := fun hL =>
      hx_not (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨h - x, hL, by dsimp only [e, unreflPattern, h]; ring⟩))
    unfold Pattern.n
    split_ifs with hxlt hxgt
    · -- Left axis `x < 0`
      let X : ℝ := h - x
      have hX_gt : h < X := by linarith
      have hX_open : bd.x_max - X ∈ rawOpenAxisSet bd := hL_open_of_not_mem X hX_gt hx_notL
      let i := e.left.previous h X
      have hi_mem : i ∈ S_L := by
        have hm := Finset.max'_mem (insert h (S_L.filter (· < X))) (by simp)
        rcases Finset.mem_insert.mp hm with h_eq | h1
        · change (insert h (S_L.filter (· < X))).max' _ ∈ S_L
          rw [h_eq]; exact h_start .left
        · exact (Finset.mem_filter.mp h1).1
      have hi_lt_X : i < X := by
        have hm := Finset.max'_mem (insert h (S_L.filter (· < X))) (by simp)
        rcases Finset.mem_insert.mp hm with h_eq | h1
        · change (insert h (S_L.filter (· < X))).max' _ < X
          rw [h_eq]; exact hX_gt
        · exact (Finset.mem_filter.mp h1).2
      have hno_between : ∀ k ∈ S_L, k ≤ i ∨ X < k := fun k hk => by
        by_contra hnot; push Not at hnot
        have hltX : k < X := lt_of_le_of_ne hnot.2 (fun heq => hx_notL (by change X ∈ S_L; rwa [← heq]))
        have hle : k ≤ i := Finset.le_max' _ k (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hk, hltX⟩))
        linarith [hnot.1]
      have hJ_sub : Icc (bd.x_max - max X (outwardSample S_L i)) (bd.x_max - min X (outwardSample S_L i)) ⊆
          rawOpenAxisSet bd := fun u hu => by
        have h1 : i < bd.x_max - u := by
          have hmin : i < min X (outwardSample S_L i) := lt_min hi_lt_X (lt_outwardSample S_L i)
          linarith [hu.2]
        have h2 : bd.x_max - u ≤ max X (outwardSample S_L i) := by linarith [hu.1]
        have hnot : bd.x_max - u ∉ S_L := fun hmem => by
          rcases hno_between _ hmem with hle | hgt
          · linarith
          · have hlt_s := outwardSample_lt_of_gt hmem h1
            have : max X (outwardSample S_L i) < bd.x_max - u := max_lt hgt hlt_s
            linarith
        simpa [sub_sub_cancel] using hL_open_of_not_mem (bd.x_max - u) (lt_of_le_of_lt (hSL_ge i hi_mem) h1) hnot
      have hconst : rawAxisVec raw (bd.x_max - X) = rawAxisVec raw (bd.x_max - outwardSample S_L i) :=
        rawAxisVec_const_on bd isPreconnected_Icc hJ_sub
          ⟨by linarith [le_max_left X (outwardSample S_L i)], by linarith [min_le_left X (outwardSample S_L i)]⟩
          ⟨by linarith [le_max_right X (outwardSample S_L i)], by linarith [min_le_right X (outwardSample S_L i)]⟩
      have hX_raw : bd.x_max - X = x + bd.x_min := by dsimp only [X, h]; ring
      obtain ⟨b', hb', _, _, hloc⟩ := rawAxisVec_local bd hX_open
      have hfac := (hloc (bd.x_max - X) ⟨by linarith, by linarith⟩).2
      rw [hconst, hX_raw] at hfac
      exact hfac
    · -- Right axis `h < x`
      have hx_open : x + bd.x_min ∈ rawOpenAxisSet bd := hR_open_of_not_mem x hxgt hx_notR
      let i := e.right.previous h x
      have hi_mem : i ∈ S_R := by
        have hm := Finset.max'_mem (insert h (S_R.filter (· < x))) (by simp)
        rcases Finset.mem_insert.mp hm with h_eq | h1
        · change (insert h (S_R.filter (· < x))).max' _ ∈ S_R
          rw [h_eq]; exact h_start .right
        · exact (Finset.mem_filter.mp h1).1
      have hi_lt_x : i < x := by
        have hm := Finset.max'_mem (insert h (S_R.filter (· < x))) (by simp)
        rcases Finset.mem_insert.mp hm with h_eq | h1
        · change (insert h (S_R.filter (· < x))).max' _ < x
          rw [h_eq]; exact hxgt
        · exact (Finset.mem_filter.mp h1).2
      have hno_between : ∀ k ∈ S_R, k ≤ i ∨ x < k := fun k hk => by
        by_contra hnot; push Not at hnot
        have hltx : k < x := lt_of_le_of_ne hnot.2 (fun heq => hx_notR (heq ▸ hk))
        have hle : k ≤ i := Finset.le_max' _ k (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hk, hltx⟩))
        linarith [hnot.1]
      have hJ_sub : Icc (min x (outwardSample S_R i) + bd.x_min) (max x (outwardSample S_R i) + bd.x_min) ⊆
          rawOpenAxisSet bd := fun u hu => by
        have h1 : i < u - bd.x_min := by
          have hmin : i < min x (outwardSample S_R i) := lt_min hi_lt_x (lt_outwardSample S_R i)
          linarith [hu.1]
        have h2 : u - bd.x_min ≤ max x (outwardSample S_R i) := by linarith [hu.2]
        have hnot : u - bd.x_min ∉ S_R := fun hmem => by
          rcases hno_between _ hmem with hle | hgt
          · linarith
          · have hlt_s := outwardSample_lt_of_gt hmem h1
            have : max x (outwardSample S_R i) < u - bd.x_min := max_lt hgt hlt_s
            linarith
        simpa [sub_add_cancel] using hR_open_of_not_mem (u - bd.x_min) (lt_of_le_of_lt (hSR_ge i hi_mem) h1) hnot
      have hconst : rawAxisVec raw (x + bd.x_min) = rawAxisVec raw (outwardSample S_R i + bd.x_min) :=
        rawAxisVec_const_on bd isPreconnected_Icc hJ_sub
          ⟨by linarith [min_le_left x (outwardSample S_R i)], by linarith [le_max_left x (outwardSample S_R i)]⟩
          ⟨by linarith [min_le_right x (outwardSample S_R i)], by linarith [le_max_right x (outwardSample S_R i)]⟩
      obtain ⟨b', hb', _, _, hloc⟩ := rawAxisVec_local bd hx_open
      have hfac := (hloc (x + bd.x_min) ⟨by linarith, by linarith⟩).2
      rw [hconst] at hfac
      exact hfac
    · -- Open horizon `0 < x < h`
      have hx_ne0 : x ≠ 0 := fun h0 => by
        apply hx_notL; rw [h0, sub_zero]; exact h_start .left
      have hx_neh : x ≠ h := fun hh => hx_notR (hh ▸ h_start .right)
      have hx_pos : 0 < x := lt_of_le_of_ne (not_lt.mp hxlt) hx_ne0.symm
      have hx_lt_h : x < h := lt_of_le_of_ne (not_lt.mp hxgt) hx_neh
      exact bd.open_horizon_rod (x + bd.x_min) ⟨by linarith, by linarith⟩
  -- Horizon-adjacent rods & equivariant horizon homeomorphism in unreflected gauge
  have h_hor : ∃ hH : S.H ≃ₜ TorusGluedSpace (e.left.rod e.h) (e.right.rod e.h),
      ∀ (θ₁ θ₂ : ℝ) (q : S.H),
        S.horizonEmb (hH.symm (torusGluedAct (e.left.rod e.h) (e.right.rod e.h) θ₁ θ₂ (hH q))) =
          S.axialFlow θ₁ θ₂ (S.horizonEmb q) := by
    let ηL : ℝ := outwardSample S_L h - h
    let ηR : ℝ := outwardSample S_R h - h
    let η : ℝ := min ηL ηR
    have hη_pos : 0 < η := lt_min (sub_pos.mpr (lt_outwardSample S_L h)) (sub_pos.mpr (lt_outwardSample S_R h))
    have hL_int : Icc (bd.x_max - outwardSample S_L h) (bd.x_min - 0) \ {bd.x_min} ⊆ rawOpenAxisSet bd := by
      rintro x ⟨⟨hx1, hx2⟩, hne⟩
      have hu_gt : h < bd.x_max - x := by
        have hlt : x < bd.x_min := lt_of_le_of_ne (by linarith) hne
        linarith
      have hu_le : bd.x_max - x ≤ outwardSample S_L h := by linarith
      have hnot : bd.x_max - x ∉ S_L := fun hmem =>
        not_lt.mpr hu_le (outwardSample_lt_of_gt hmem hu_gt)
      simpa [sub_sub_cancel] using hL_open_of_not_mem (bd.x_max - x) hu_gt hnot
    have hL_sub : Ico (bd.x_max - outwardSample S_L h) bd.x_min ⊆ rawOpenAxisSet bd := fun x hx =>
      hL_int ⟨⟨hx.1, by linarith [hx.2]⟩, hx.2.ne⟩
    have hR_sub : Ioc bd.x_max (outwardSample S_R h + bd.x_min) ⊆ rawOpenAxisSet bd := fun x hx => by
      have hu_gt : h < x - bd.x_min := by linarith [hx.1]
      have hu_le : x - bd.x_min ≤ outwardSample S_R h := by linarith [hx.2]
      have hnot : x - bd.x_min ∉ S_R := fun hmem =>
        not_lt.mpr hu_le (outwardSample_lt_of_gt hmem hu_gt)
      simpa [sub_add_cancel] using hR_open_of_not_mem (x - bd.x_min) hu_gt hnot
    rcases bd.poles_branch with ⟨_, _, _, _, _, _, hadj⟩ | ⟨_, _, _, _, _, _, hadj⟩
    · obtain ⟨pL, pR, hpL_ext, hpR_ext, hpL1, hpL2, hpR1, hpR2, _, _, _, _, hstabL, hstabR⟩ := hadj η hη_pos
      have hL_eq : e.left.rod e.h = canonPrim c1.vL_hor := by
        change rawAxisVec raw (bd.x_max - outwardSample S_L h) = canonPrim c1.vL_hor
        have h1 : (orbitMapRaw raw pL).2 ∈ Ico (bd.x_max - outwardSample S_L h) bd.x_min :=
          ⟨by linarith [hpL2.1, min_le_left ηL ηR], hpL2.2⟩
        have h0 : bd.x_max - outwardSample S_L h ∈ Ico (bd.x_max - outwardSample S_L h) bd.x_min :=
          ⟨le_rfl, by linarith [lt_outwardSample S_L h]⟩
        rw [rawAxisVec_const_on bd isPreconnected_Ico hL_sub h0 h1]
        exact rawAxisVec_eq_of_exterior_stab bd hpL_ext (hL_sub h1) (Prod.ext hpL1 rfl) c1.vL_hor_prim hstabL
      have hR_eq : e.right.rod e.h = canonPrim c1.vR_hor := by
        change rawAxisVec raw (outwardSample S_R h + bd.x_min) = canonPrim c1.vR_hor
        have h1 : (orbitMapRaw raw pR).2 ∈ Ioc bd.x_max (outwardSample S_R h + bd.x_min) :=
          ⟨hpR2.1, by linarith [hpR2.2, min_le_right ηL ηR]⟩
        have h0 : outwardSample S_R h + bd.x_min ∈ Ioc bd.x_max (outwardSample S_R h + bd.x_min) :=
          ⟨by linarith [lt_outwardSample S_R h], le_rfl⟩
        rw [rawAxisVec_const_on bd isPreconnected_Ioc hR_sub h0 h1]
        exact rawAxisVec_eq_of_exterior_stab bd hpR_ext (hR_sub h1) (Prod.ext hpR1 rfl) c1.vR_hor_prim hstabR
      rw [hL_eq, hR_eq]
      let hH := (c1.horizonHomeoRaw.trans (torusGlued_canon_left c1.vL_hor c1.vR_hor)).trans
        (torusGlued_canon_right (canonPrim c1.vL_hor) c1.vR_hor)
      refine ⟨hH, fun θ₁ θ₂ q => ?_⟩
      simp only [hH, Homeomorph.trans_apply, Homeomorph.symm_trans_apply]
      rw [torusGlued_canon_right_symm_act, torusGlued_canon_left_symm_act]
      exact c1.horizonHomeoRaw_equiv θ₁ θ₂ q
    · obtain ⟨pL, pR, hpL_ext, hpR_ext, hpL1, hpL2, hpR1, hpR2, _, _, _, _, hstabL, hstabR⟩ := hadj η hη_pos
      have hL_eq : e.left.rod e.h = canonPrim c1.vR_hor := by
        change rawAxisVec raw (bd.x_max - outwardSample S_L h) = canonPrim c1.vR_hor
        have h1 : (orbitMapRaw raw pL).2 ∈ Ico (bd.x_max - outwardSample S_L h) bd.x_min :=
          ⟨by linarith [hpL2.1, min_le_left ηL ηR], hpL2.2⟩
        have h0 : bd.x_max - outwardSample S_L h ∈ Ico (bd.x_max - outwardSample S_L h) bd.x_min :=
          ⟨le_rfl, by linarith [lt_outwardSample S_L h]⟩
        rw [rawAxisVec_const_on bd isPreconnected_Ico hL_sub h0 h1]
        exact rawAxisVec_eq_of_exterior_stab bd hpL_ext (hL_sub h1) (Prod.ext hpL1 rfl) c1.vR_hor_prim hstabL
      have hR_eq : e.right.rod e.h = canonPrim c1.vL_hor := by
        change rawAxisVec raw (outwardSample S_R h + bd.x_min) = canonPrim c1.vL_hor
        have h1 : (orbitMapRaw raw pR).2 ∈ Ioc bd.x_max (outwardSample S_R h + bd.x_min) :=
          ⟨hpR2.1, by linarith [hpR2.2, min_le_right ηL ηR]⟩
        have h0 : outwardSample S_R h + bd.x_min ∈ Ioc bd.x_max (outwardSample S_R h + bd.x_min) :=
          ⟨by linarith [lt_outwardSample S_R h], le_rfl⟩
        rw [rawAxisVec_const_on bd isPreconnected_Ioc hR_sub h0 h1]
        exact rawAxisVec_eq_of_exterior_stab bd hpR_ext (hR_sub h1) (Prod.ext hpR1 rfl) c1.vL_hor_prim hstabR
      rw [hL_eq, hR_eq]
      let hH := ((c1.horizonHomeoRaw.trans (torusGlued_swap c1.vL_hor c1.vR_hor)).trans
        (torusGlued_canon_left c1.vR_hor c1.vL_hor)).trans
        (torusGlued_canon_right (canonPrim c1.vR_hor) c1.vL_hor)
      refine ⟨hH, fun θ₁ θ₂ q => ?_⟩
      simp only [hH, Homeomorph.trans_apply, Homeomorph.symm_trans_apply]
      rw [torusGlued_canon_right_symm_act, torusGlued_canon_left_symm_act, torusGlued_swap_symm_act]
      exact c1.horizonHomeoRaw_equiv θ₁ θ₂ q
  exact ⟨h_start, h_last, h_bounds, h_far, h_prim, h_basis, h_corners, h_openRods, h_hor⟩

end

end TruthMines.Results.VacuumBlackLensNonexistence.Reduction.GlobalWeylMap
