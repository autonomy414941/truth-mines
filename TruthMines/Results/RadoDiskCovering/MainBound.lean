module

public import Mathlib.Analysis.Real.Pi.Bounds
public import TruthMines.Results.RadoDiskCovering.Defs
public import TruthMines.Results.RadoDiskCovering.ConflictGraph
public import TruthMines.Results.RadoDiskCovering.VoronoiShell
public import TruthMines.Results.RadoDiskCovering.LatticeCounting
public import TruthMines.Results.RadoDiskCovering.HexagonalLattice

/-!
# Breaking R. Rado's 1949 Lower Bound on Radó's Covering Problem for Unit Disks

This module assembles the general-dimension Voronoi homothety, Blichfeldt lattice-counting
identity, finite conflict-graph edge deletion, and planar rotated shrunken hexagonal lattice
(`ℓ₀ = 99 / 25`, averaged over `K` discrete rotations and `M` telescoping radial shells,
instantiated at `M = 10^5`, `K = 10^6`) to prove:

* `unitDiskCoveringRatio_571_2500`: `UnitDiskCoveringRatio (571 / 2500)` (`0.2284`).
* `rado_1949_bound_lt_571_2500`: `π / (8 √3) < 571 / 2500`.
* `rado_unit_disks_beats_1949`: `π / (8 √3) < radoUnitDiskConstant`.

This strictly improves R. Rado's 1949 Theorem 10 lower bound `f(B²) ≥ π / (8 √3) ≈ 0.226725`
and directly resolves Open Problem 2 of Dall'Ara and Dumitrescu (`arXiv:2604.17509v3`, §7.2).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace TruthMines.Results.RadoDiskCovering

open MeasureTheory Set Finset Function

/-! ## Explicit lattice parameters and shell functions -/

/-- Shrunken hexagonal lattice spacing `ℓ₀ = 99 / 25 = 3.96`. -/
def spacing : ℝ := 99 / 25

/-- Core radius `r₀ = ℓ₀ - 3 = 24 / 25 = 0.96`. -/
def coreRadius : ℝ := 24 / 25

/-- Shell thickness `ε₀ = 4 - ℓ₀ = 1 / 25 = 0.04` (chosen so `√ε₀ = 1 / 5` is rational). -/
def shellWidth : ℝ := 1 / 25

/-- Cosine Taylor factor `c₀ = 1004 / 1000`. -/
def cosFactor : ℝ := 1004 / 1000

/-- Uniform grid of `M` shell radii `r_j = 24/25 + (j / M) * (1/25)`. -/
def shellRadius (M j : ℕ) : ℝ :=
  coreRadius + (j : ℝ) / (M : ℝ) * shellWidth

/-- Cosine deficit `t(r) = (9 - (ℓ₀ - r)²) / (2 ℓ₀ r)`. -/
def cosDeficit (r : ℝ) : ℝ :=
  (9 - (spacing - r) ^ 2) / (2 * spacing * r)

/-- Elementary angular half-width bound `α_j = c₀ √(2 t(r_j))`. -/
def alphaShell (M j : ℕ) : ℝ :=
  cosFactor * Real.sqrt (2 * cosDeficit (shellRadius M j))

theorem spacing_pos : (0 : ℝ) < spacing := by unfold spacing; norm_num
private theorem spacing_sq_gt : (16 : ℝ) < 3 * spacing ^ 2 := by unfold spacing; norm_num
private theorem coreRadius_pos : (0 : ℝ) < coreRadius := by unfold coreRadius; norm_num
private theorem shellWidth_pos : (0 : ℝ) < shellWidth := by unfold shellWidth; norm_num
private theorem cosFactor_pos : (0 : ℝ) < cosFactor := by unfold cosFactor; norm_num

private theorem shellRadius_zero (M : ℕ) : shellRadius M 0 = coreRadius := by
  simp [shellRadius]

private theorem shellRadius_end {M : ℕ} (hM : 1 ≤ M) : shellRadius M M = 1 := by
  have hMpos : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  unfold shellRadius coreRadius shellWidth
  field_simp [hMpos]
  norm_num

private theorem shellRadius_mono (M : ℕ) {i j : ℕ} (hij : i ≤ j) :
    shellRadius M i ≤ shellRadius M j := by
  unfold shellRadius
  have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hsw : 0 ≤ shellWidth := shellWidth_pos.le
  gcongr

private theorem shellRadius_ge_core (M j : ℕ) : coreRadius ≤ shellRadius M j := by
  simpa [shellRadius_zero M] using shellRadius_mono M (Nat.zero_le j)

private theorem shellRadius_le_one {M : ℕ} (hM : 1 ≤ M) {j : ℕ} (hj : j ≤ M) :
    shellRadius M j ≤ 1 := by
  simpa [shellRadius_end hM] using shellRadius_mono M hj

private theorem cosDeficit_zero : cosDeficit coreRadius = 0 := by
  unfold cosDeficit spacing coreRadius
  norm_num

private theorem alphaShell_zero (M : ℕ) : alphaShell M 0 = 0 := by
  rw [alphaShell, shellRadius_zero, cosDeficit_zero]
  simp

private theorem cosDeficit_mono {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (h12 : r₁ ≤ r₂) (hr₂ : r₂ ≤ 1) :
    cosDeficit r₁ ≤ cosDeficit r₂ := by
  have hsp : 0 < spacing := spacing_pos
  have hr₂_pos : 0 < r₂ := lt_of_lt_of_le hr₁ h12
  have hdiff : cosDeficit r₂ - cosDeficit r₁ =
      (r₂ - r₁) * (spacing ^ 2 - 9 - r₁ * r₂) / (2 * spacing * r₁ * r₂) := by
    unfold cosDeficit
    field_simp [hsp.ne', hr₁.ne', hr₂_pos.ne']
    ring
  have hnum : 0 ≤ (r₂ - r₁) * (spacing ^ 2 - 9 - r₁ * r₂) := by
    have hsp2 : (6 : ℝ) < spacing ^ 2 - 9 := by unfold spacing; norm_num
    have hprod : r₁ * r₂ ≤ 1 := by nlinarith
    exact mul_nonneg (sub_nonneg.mpr h12) (by linarith)
  have hden : 0 < 2 * spacing * r₁ * r₂ := by positivity
  linarith [div_nonneg hnum hden.le]

private theorem cosDeficit_nonneg {r : ℝ} (hr0 : coreRadius ≤ r) (hr1 : r ≤ 1) :
    0 ≤ cosDeficit r := by
  rw [← cosDeficit_zero]
  exact cosDeficit_mono coreRadius_pos hr0 hr1

private theorem cosDeficit_le_bound {r : ℝ} (hr0 : coreRadius ≤ r) (hr1 : r ≤ 1) :
    cosDeficit r ≤ 31 / 1000 := by
  have hr_pos : 0 < r := lt_of_lt_of_le coreRadius_pos hr0
  have hle : cosDeficit r ≤ cosDeficit 1 := cosDeficit_mono hr_pos hr1 le_rfl
  have h1 : cosDeficit 1 ≤ 31 / 1000 := by
    unfold cosDeficit spacing
    norm_num
  exact hle.trans h1

private theorem alphaShell_mono {M : ℕ} (hM : 1 ≤ M) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ M) :
    alphaShell M i ≤ alphaShell M j := by
  unfold alphaShell
  have hcf : 0 ≤ cosFactor := cosFactor_pos.le
  have h1 : 0 < shellRadius M i := lt_of_lt_of_le coreRadius_pos (shellRadius_ge_core M i)
  have hdef : cosDeficit (shellRadius M i) ≤ cosDeficit (shellRadius M j) :=
    cosDeficit_mono h1 (shellRadius_mono M hij) (shellRadius_le_one hM hj)
  gcongr

/-! ## Pointwise discrete-angle collision bound -/

/-- Pointwise upper bound on the number of colliding directions among the `6 K` equally spaced
angles `φ_a = a π / (3 K)`, valid at every point `p ∈ ℝ²` for every `M, K ≥ 1`. -/
theorem pointwise_collision_count_le {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (c : Fin X.card → EuclideanSpace ℝ (Fin 2))
    (hc_eq : ∀ s : ℝ, unionClosedBalls X s = ⋃ i : Fin X.card, Metric.closedBall (c i) s)
    (hc_open : ∀ s : ℝ, unionOpenBalls X s = ⋃ i : Fin X.card, Metric.ball (c i) s)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (∑ a : Fin (6 * K),
        (collisionSet c (spacing • unitVec (Real.pi * (a : ℝ) / (3 * (K : ℝ))))).indicator
          (fun _ => (1 : ENNReal)) p) ≤
      (unionClosedBalls X 1 \ unionOpenBalls X coreRadius).indicator (fun _ => (1 : ENNReal)) p +
      ∑ j ∈ Finset.range M,
        ENNReal.ofReal (6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j)) *
          (unionClosedBalls X 1 \ unionOpenBalls X (shellRadius M j)).indicator
            (fun _ => (1 : ENNReal)) p := by
  by_cases hpU : p ∈ unionClosedBalls X 1
  · have hpV : p ∈ ⋃ i : Fin X.card, voronoiCell c i := by
      rw [iUnion_voronoiCell_eq, ← hc_eq 1]
      exact hpU
    rcases Set.mem_iUnion.mp hpV with ⟨i, hpi⟩
    set r : ℝ := dist p (c i)
    have hr_le_one : r ≤ 1 := ((mem_voronoiCell_iff c i p).mp hpi).1
    by_cases hcore : p ∈ unionOpenBalls X coreRadius
    · -- Case 1: p lies in the open core U_{r₀}°, so r < ℓ₀ - 3 and NO angle can collide.
      have hr_lt : r < coreRadius := by
        rw [hc_open coreRadius] at hcore
        rcases Set.mem_iUnion.mp hcore with ⟨k, hk⟩
        exact lt_of_le_of_lt (dist_le_of_mem_voronoiCell hpi k) (Metric.mem_ball.mp hk)
      have hzero : ∀ a : Fin (6 * K),
          (collisionSet c (spacing • unitVec (Real.pi * (a : ℝ) / (3 * (K : ℝ))))).indicator
            (fun _ => (1 : ENNReal)) p = 0 := by
        intro a
        rw [Set.indicator_of_notMem]
        intro hmem
        rcases (mem_collisionSet_iff c _ p).mp hmem with ⟨i', j, hij, hpi', hqj⟩
        have hii' : i' = i := by
          by_contra hne
          exact Set.disjoint_left.mp (pairwise_disjoint_voronoiCell c hne) hpi' hpi
        subst hii'
        set w := spacing • unitVec (Real.pi * (a : ℝ) / (3 * (K : ℝ)))
        have hnw : dist p (p + w) = spacing := by
          rw [dist_eq_norm]
          have hsub : p - (p + w) = -w := by abel
          rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg spacing_pos.le, norm_unitVec, mul_one]
        have hq1 : dist (p + w) (c j) ≤ 1 := ((mem_voronoiCell_iff c j (p + w)).mp hqj).1
        have htri1 : dist p (p + w) ≤ dist p (c i') + dist (c i') (p + w) :=
          dist_triangle p (c i') (p + w)
        have htri2 : dist (c i') (p + w) ≤ dist (c i') (c j) + dist (c j) (p + w) :=
          dist_triangle (c i') (c j) (p + w)
        have hsym : dist (c j) (p + w) = dist (p + w) (c j) := dist_comm _ _
        have hcore_eq : coreRadius = spacing - 3 := by unfold coreRadius spacing; norm_num
        linarith
      simp only [hzero, Finset.sum_const_zero]
      exact bot_le
    · -- Case 2: p lies in the outer shell U₁ \ U_{r₀}°, so r₀ ≤ r ≤ 1.
      have hr_ge : coreRadius ≤ r := by
        by_contra hlt
        push Not at hlt
        apply hcore
        rw [hc_open coreRadius]
        exact Set.mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr hlt⟩
      have hr_pos : 0 < r := lt_of_lt_of_le coreRadius_pos hr_ge
      let Sset : Finset ℕ := (Finset.Icc 1 M).filter (fun m => r ≤ shellRadius M m)
      have hSne : Sset.Nonempty := by
        refine ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hM, le_rfl⟩, ?_⟩⟩
        rw [shellRadius_end hM]
        exact hr_le_one
      let s : ℕ := Sset.min' hSne
      have hs_mem : s ∈ Sset := Finset.min'_mem Sset hSne
      have hs_leM : s ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs_mem).1).2
      have hr_le_rs : r ≤ shellRadius M s := (Finset.mem_filter.mp hs_mem).2
      let e : EuclideanSpace ℝ (Fin 2) := r⁻¹ • (c i - p)
      have he_norm : ‖e‖ = 1 := by
        simp only [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
        have hnorm_sub : ‖c i - p‖ = r := by rw [← dist_eq_norm, dist_comm]
        rw [hnorm_sub, inv_mul_cancel₀ hr_pos.ne']
      obtain ⟨φ₀, hφ₀⟩ := exists_unitVec_eq he_norm
      let badAngles : Finset (Fin (6 * K)) :=
        Finset.univ.filter fun a : Fin (6 * K) =>
          Real.cos (alphaShell M s) ≤ Real.cos (Real.pi * (a : ℝ) / (3 * (K : ℝ)) - φ₀)
      have hcos_bounds := cos_alpha_le
        (cosDeficit_nonneg (shellRadius_ge_core M s) (shellRadius_le_one hM hs_leM))
        (cosDeficit_le_bound (shellRadius_ge_core M s) (shellRadius_le_one hM hs_leM))
      have hbad_mem : ∀ a : Fin (6 * K),
          p ∈ collisionSet c (spacing • unitVec (Real.pi * (a : ℝ) / (3 * (K : ℝ)))) →
            a ∈ badAngles := by
        intro a hmem
        rcases (mem_collisionSet_iff c _ p).mp hmem with ⟨i', j, hij, hpi', hqj⟩
        have hii' : i' = i := by
          by_contra hne
          exact Set.disjoint_left.mp (pairwise_disjoint_voronoiCell c hne) hpi' hpi
        subst hii'
        set φ : ℝ := Real.pi * (a : ℝ) / (3 * (K : ℝ))
        have hq3 : dist (p + spacing • unitVec φ) (c i') ≤ 3 := by
          have hq1 : dist (p + spacing • unitVec φ) (c j) ≤ 1 :=
            ((mem_voronoiCell_iff c j (p + spacing • unitVec φ)).mp hqj).1
          have htri := dist_triangle (p + spacing • unitVec φ) (c j) (c i')
          have hsym : dist (c j) (c i') = dist (c i') (c j) := dist_comm _ _
          linarith
        have hsub_eq : (p + spacing • unitVec φ) - c i' =
            spacing • unitVec φ - r • unitVec φ₀ := by
          rw [hφ₀]
          simp only [e, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
          abel
        have hnsq : ‖spacing • unitVec φ - r • unitVec φ₀‖ ^ 2 ≤ 9 := by
          rw [← hsub_eq, ← dist_eq_norm]
          nlinarith [dist_nonneg (x := p + spacing • unitVec φ) (y := c i')]
        rw [norm_sub_sq_real] at hnsq
        have hn1 : ‖spacing • unitVec φ‖ = spacing := by
          rw [norm_smul, Real.norm_of_nonneg spacing_pos.le, norm_unitVec, mul_one]
        have hn2 : ‖r • unitVec φ₀‖ = r := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_unitVec, mul_one]
        have hinn : inner ℝ (spacing • unitVec φ) (r • unitVec φ₀) =
            spacing * r * Real.cos (φ - φ₀) := by
          rw [inner_smul_left, inner_smul_right, inner_unitVec]
          simp [mul_assoc]
        rw [hn1, hn2, hinn] at hnsq
        have hcos_ge_r : 1 - cosDeficit r ≤ Real.cos (φ - φ₀) := by
          have hsp := spacing_pos
          have hden : 0 < 2 * spacing * r := by positivity
          have h1 : spacing ^ 2 + r ^ 2 - 9 ≤ 2 * spacing * r * Real.cos (φ - φ₀) := by linarith
          have h2 : (spacing ^ 2 + r ^ 2 - 9) / (2 * spacing * r) ≤ Real.cos (φ - φ₀) :=
            (div_le_iff₀ hden).mpr (by linarith)
          have hid : 1 - cosDeficit r = (spacing ^ 2 + r ^ 2 - 9) / (2 * spacing * r) := by
            unfold cosDeficit
            field_simp [hsp.ne', hr_pos.ne']
            ring
          linarith
        have hdef_le : cosDeficit r ≤ cosDeficit (shellRadius M s) :=
          cosDeficit_mono hr_pos hr_le_rs (shellRadius_le_one hM hs_leM)
        have hcos_alpha : Real.cos (alphaShell M s) ≤ 1 - cosDeficit (shellRadius M s) :=
          hcos_bounds.2.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, by linarith⟩
      have hlhs_le : (∑ a : Fin (6 * K),
          (collisionSet c (spacing • unitVec (Real.pi * (a : ℝ) / (3 * (K : ℝ))))).indicator
            (fun _ => (1 : ENNReal)) p) ≤ (badAngles.card : ENNReal) := by
        calc
          ∑ a : Fin (6 * K),
              (collisionSet c (spacing • unitVec (Real.pi * (a : ℝ) / (3 * (K : ℝ))))).indicator
                (fun _ => (1 : ENNReal)) p
              ≤ ∑ a : Fin (6 * K), if a ∈ badAngles then (1 : ENNReal) else 0 := by
                refine Finset.sum_le_sum fun a _ => ?_
                by_cases hmem : p ∈ collisionSet c
                    (spacing • unitVec (Real.pi * (a : ℝ) / (3 * (K : ℝ))))
                · simp [Set.indicator_of_mem hmem, hbad_mem a hmem]
                · simp [Set.indicator_of_notMem hmem]
          _ = (badAngles.card : ENNReal) := by
                simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hcard_real : (badAngles.card : ℝ) ≤ 6 * (K : ℝ) * alphaShell M s / Real.pi + 1 :=
        card_cos_ge_cos_le K hK hcos_bounds.1 hcos_bounds.2.1 φ₀
      have hcard_enn : (badAngles.card : ENNReal) ≤
          1 + ENNReal.ofReal (6 * (K : ℝ) / Real.pi * alphaShell M s) := by
        have h1 : (badAngles.card : ENNReal) = ENNReal.ofReal (badAngles.card : ℝ) := by
          rw [ENNReal.ofReal_natCast]
        rw [h1]
        have hα_nn : 0 ≤ alphaShell M s := hcos_bounds.1
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        have hadd : (1 : ENNReal) + ENNReal.ofReal (6 * (K : ℝ) / Real.pi * alphaShell M s) =
            ENNReal.ofReal (1 + 6 * (K : ℝ) / Real.pi * alphaShell M s) := by
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_add (by norm_num) (by positivity)]
        rw [hadd]
        refine ENNReal.ofReal_le_ofReal ?_
        have heq : 6 * (K : ℝ) * alphaShell M s / Real.pi =
            6 * (K : ℝ) / Real.pi * alphaShell M s := by ring
        linarith
      have hfirst : (unionClosedBalls X 1 \ unionOpenBalls X coreRadius).indicator
          (fun _ => (1 : ENNReal)) p = 1 :=
        Set.indicator_of_mem (Set.mem_sdiff_of_mem hpU hcore) _
      have hp_not_open : ∀ j ∈ Finset.range s,
          p ∈ unionClosedBalls X 1 \ unionOpenBalls X (shellRadius M j) := by
        intro j hj
        have hjs : j < s := Finset.mem_range.mp hj
        refine ⟨hpU, ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          simpa [shellRadius_zero] using hcore
        · have hnotS : j ∉ Sset := fun hmem =>
            not_le_of_gt hjs (Finset.min'_le Sset j hmem)
          have hr_gt_rj : shellRadius M j < r := by
            by_contra hle
            push Not at hle
            apply hnotS
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, (hjs.trans_le hs_leM).le⟩, hle⟩
          rw [hc_open (shellRadius M j)]
          intro hopen
          rcases Set.mem_iUnion.mp hopen with ⟨k, hk⟩
          have hdk : dist p (c i) ≤ dist p (c k) := dist_le_of_mem_voronoiCell hpi k
          have hklt : dist p (c k) < shellRadius M j := Metric.mem_ball.mp hk
          linarith
      have hsum_ge : ENNReal.ofReal (6 * (K : ℝ) / Real.pi * alphaShell M s) ≤
          ∑ j ∈ Finset.range M,
            ENNReal.ofReal (6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j)) *
              (unionClosedBalls X 1 \ unionOpenBalls X (shellRadius M j)).indicator
                (fun _ => (1 : ENNReal)) p := by
        have hsub_range : Finset.range s ⊆ Finset.range M := Finset.range_mono hs_leM
        have hterm_nn : ∀ j ∈ Finset.range s,
            0 ≤ 6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j) := by
          intro j hj
          have hj1 : j + 1 ≤ M := (Finset.mem_range.mp hj).trans_le hs_leM
          have hmono := alphaShell_mono hM (Nat.le_succ j) hj1
          have hpi := Real.pi_pos
          exact mul_nonneg (by positivity) (sub_nonneg.mpr hmono)
        calc
          ENNReal.ofReal (6 * (K : ℝ) / Real.pi * alphaShell M s)
              = ENNReal.ofReal (∑ j ∈ Finset.range s,
                  6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j)) := by
                congr 1
                rw [← Finset.mul_sum, Finset.sum_range_sub (alphaShell M) s, alphaShell_zero,
                  sub_zero]
          _ = ∑ j ∈ Finset.range s,
                ENNReal.ofReal (6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j)) :=
                ENNReal.ofReal_sum_of_nonneg hterm_nn
          _ = ∑ j ∈ Finset.range s,
                ENNReal.ofReal (6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j)) *
                  (unionClosedBalls X 1 \ unionOpenBalls X (shellRadius M j)).indicator
                    (fun _ => (1 : ENNReal)) p := by
                refine Finset.sum_congr rfl fun j hj => ?_
                rw [Set.indicator_of_mem (hp_not_open j hj), mul_one]
          _ ≤ ∑ j ∈ Finset.range M,
                ENNReal.ofReal (6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j)) *
                  (unionClosedBalls X 1 \ unionOpenBalls X (shellRadius M j)).indicator
                    (fun _ => (1 : ENNReal)) p :=
                Finset.sum_le_sum_of_subset hsub_range
      rw [hfirst]
      exact (hlhs_le.trans hcard_enn).trans (add_le_add le_rfl hsum_ge)
  · -- Case 0: p ∉ U₁, so p belongs to no collisionSet.
    have hzero : ∀ a : Fin (6 * K),
        (collisionSet c (spacing • unitVec (Real.pi * (a : ℝ) / (3 * (K : ℝ))))).indicator
          (fun _ => (1 : ENNReal)) p = 0 := by
      intro a
      rw [Set.indicator_of_notMem]
      intro hmem
      rcases (mem_collisionSet_iff c _ p).mp hmem with ⟨i, _, _, hpi, _⟩
      apply hpU
      rw [hc_eq 1, ← iUnion_voronoiCell_eq c]
      exact Set.mem_iUnion.mpr ⟨i, hpi⟩
    simp only [hzero, Finset.sum_const_zero]
    exact bot_le

/-! ## Closed-form penalty bound for general `(M, K)` and numerical instantiation -/

/-- Closed-form penalty upper bound for general `M, K ≥ 1`. -/
def penaltyFormula (M K : ℕ) : ℝ :=
  (1 - coreRadius ^ 2) / (2 * (K : ℝ)) +
    (4 * cosFactor / (3141592 / 1000000 : ℝ)) * (1231 / 1000 : ℝ) * (1 / 125 : ℝ) *
      ((((M : ℝ) + 1) / (M : ℝ)) * Real.sqrt (((M : ℝ) + 1) / (M : ℝ)))

theorem penaltyFormula_nonneg (M K : ℕ) : 0 ≤ penaltyFormula M K := by
  unfold penaltyFormula
  have h1 : 0 ≤ 1 - coreRadius ^ 2 := by unfold coreRadius; norm_num
  have hcf : 0 ≤ cosFactor := cosFactor_pos.le
  positivity

/-- Closed-form bound on the telescoping `M`-shell sum for all `M, K ≥ 1`. -/
theorem shell_sum_bound {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) :
    (1 - coreRadius ^ 2) +
      6 * (K : ℝ) / Real.pi *
        ∑ j ∈ Finset.range M,
          (alphaShell M (j + 1) - alphaShell M j) * (1 - (shellRadius M j) ^ 2) ≤
      2 * (K : ℝ) * penaltyFormula M K := by
  rw [sum_by_parts_shells M (alphaShell M) (shellRadius M) (alphaShell_zero M) (shellRadius_end hM)]
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6
    linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hsp : 0 < spacing := spacing_pos
  have hcf : 0 < cosFactor := cosFactor_pos
  have hsw : 0 < shellWidth := shellWidth_pos
  have hterm : ∀ j ∈ Finset.range M,
      alphaShell M (j + 1) * ((shellRadius M (j + 1)) ^ 2 - (shellRadius M j) ^ 2) ≤
        2 * cosFactor * Real.sqrt (6 / spacing) *
          (shellWidth / (M : ℝ)) * Real.sqrt (shellWidth / (M : ℝ)) *
          Real.sqrt ((j + 1 : ℕ) : ℝ) := by
    intro j hj
    have hj1 : j + 1 ≤ M := Finset.mem_range.mp hj
    set r₁ := shellRadius M j
    set r₂ := shellRadius M (j + 1)
    set Δ : ℝ := shellWidth / (M : ℝ)
    have hΔ_pos : 0 < Δ := div_pos hsw hMpos
    have hr₂_sub : r₂ - r₁ = Δ := by
      simp only [r₂, r₁, shellRadius, Δ, Nat.cast_add, Nat.cast_one]
      ring
    have hr₂_core : r₂ - coreRadius = ((j + 1 : ℕ) : ℝ) * Δ := by
      simp only [r₂, shellRadius, Δ]
      ring
    have hr₂_pos : 0 < r₂ := lt_of_lt_of_le coreRadius_pos (shellRadius_ge_core M (j + 1))
    have hr₂_le1 : r₂ ≤ 1 := shellRadius_le_one hM hj1
    have hr₁_le_r₂ : r₁ ≤ r₂ := shellRadius_mono M (Nat.le_succ j)
    have hdiff_sq : r₂ ^ 2 - r₁ ^ 2 ≤ 2 * r₂ * Δ := by
      have hfac : r₂ ^ 2 - r₁ ^ 2 = (r₂ + r₁) * (r₂ - r₁) := by ring
      rw [hfac, hr₂_sub]
      nlinarith
    have hdef_eq : 2 * cosDeficit r₂ =
        (r₂ - coreRadius) * (6 - (r₂ - coreRadius)) / (spacing * r₂) := by
      unfold cosDeficit coreRadius spacing
      field_simp [hr₂_pos.ne']
      ring
    have hr2_core_nn : 0 ≤ r₂ - coreRadius := sub_nonneg.mpr (shellRadius_ge_core M (j + 1))
    have hdef_nn : 0 ≤ 2 * cosDeficit r₂ :=
      mul_nonneg (by norm_num) (cosDeficit_nonneg (shellRadius_ge_core M (j + 1)) hr₂_le1)
    have h6_bound : r₂ * (6 - (r₂ - coreRadius)) ≤ 6 := by nlinarith
    have hsqrt_le : r₂ * Real.sqrt (2 * cosDeficit r₂) ≤
        Real.sqrt (6 / spacing) * Real.sqrt (r₂ - coreRadius) := by
      have hlhs_nn : 0 ≤ r₂ * Real.sqrt (2 * cosDeficit r₂) := by positivity
      have hrhs_nn : 0 ≤ Real.sqrt (6 / spacing) * Real.sqrt (r₂ - coreRadius) := by positivity
      have hsq : (r₂ * Real.sqrt (2 * cosDeficit r₂)) ^ 2 ≤
          (Real.sqrt (6 / spacing) * Real.sqrt (r₂ - coreRadius)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hdef_nn, Real.sq_sqrt (by positivity),
          Real.sq_sqrt hr2_core_nn, hdef_eq]
        have hrew : r₂ ^ 2 * ((r₂ - coreRadius) * (6 - (r₂ - coreRadius)) / (spacing * r₂)) =
            (r₂ * (6 - (r₂ - coreRadius))) * (r₂ - coreRadius) / spacing := by
          field_simp [hsp.ne', hr₂_pos.ne']
        rw [hrew]
        have hdiv : (r₂ * (6 - (r₂ - coreRadius))) * (r₂ - coreRadius) / spacing ≤
            6 * (r₂ - coreRadius) / spacing :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h6_bound hr2_core_nn) hsp.le
        linarith [show 6 / spacing * (r₂ - coreRadius) = 6 * (r₂ - coreRadius) / spacing by ring]
      nlinarith
    have halpha_nn : 0 ≤ alphaShell M (j + 1) := by unfold alphaShell; positivity
    calc
      alphaShell M (j + 1) * (r₂ ^ 2 - r₁ ^ 2)
          ≤ alphaShell M (j + 1) * (2 * r₂ * Δ) := by gcongr
      _ = 2 * cosFactor * Δ * (r₂ * Real.sqrt (2 * cosDeficit r₂)) := by
            unfold alphaShell; ring
      _ ≤ 2 * cosFactor * Δ * (Real.sqrt (6 / spacing) * Real.sqrt (r₂ - coreRadius)) := by
            gcongr
      _ = 2 * cosFactor * Real.sqrt (6 / spacing) * Δ *
            Real.sqrt (((j + 1 : ℕ) : ℝ) * Δ) := by
            rw [hr₂_core]; ring
      _ = 2 * cosFactor * Real.sqrt (6 / spacing) * Δ * Real.sqrt Δ *
            Real.sqrt ((j + 1 : ℕ) : ℝ) := by
            rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ))]
            ring
  have hsum_range_eq : ∑ j ∈ Finset.range M, Real.sqrt ((j + 1 : ℕ) : ℝ) =
      ∑ k ∈ Finset.Icc 1 M, Real.sqrt (k : ℝ) := by
    refine Finset.sum_nbij (fun j => j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h
      dsimp only at h
      omega
    · intro k hk
      have hk' := Finset.mem_Icc.mp hk
      refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only
      omega
    · intro j _
      rfl
  have hsum_shells :
      ∑ j ∈ Finset.range M,
          alphaShell M (j + 1) * ((shellRadius M (j + 1)) ^ 2 - (shellRadius M j) ^ 2) ≤
        (4 / 3 : ℝ) * cosFactor * (1231 / 1000 : ℝ) * (1 / 125 : ℝ) *
          ((((M : ℝ) + 1) / (M : ℝ)) * Real.sqrt (((M : ℝ) + 1) / (M : ℝ))) := by
    have h1 : ∑ j ∈ Finset.range M,
          alphaShell M (j + 1) * ((shellRadius M (j + 1)) ^ 2 - (shellRadius M j) ^ 2) ≤
        2 * cosFactor * Real.sqrt (6 / spacing) *
          (shellWidth / (M : ℝ)) * Real.sqrt (shellWidth / (M : ℝ)) *
          ((2 / 3 : ℝ) * ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1)) := by
      calc
        ∑ j ∈ Finset.range M,
            alphaShell M (j + 1) * ((shellRadius M (j + 1)) ^ 2 - (shellRadius M j) ^ 2)
            ≤ ∑ j ∈ Finset.range M,
                2 * cosFactor * Real.sqrt (6 / spacing) *
                  (shellWidth / (M : ℝ)) * Real.sqrt (shellWidth / (M : ℝ)) *
                  Real.sqrt ((j + 1 : ℕ) : ℝ) := Finset.sum_le_sum hterm
        _ = 2 * cosFactor * Real.sqrt (6 / spacing) *
              (shellWidth / (M : ℝ)) * Real.sqrt (shellWidth / (M : ℝ)) *
              ∑ j ∈ Finset.range M, Real.sqrt ((j + 1 : ℕ) : ℝ) := by
              rw [← Finset.mul_sum]
        _ = 2 * cosFactor * Real.sqrt (6 / spacing) *
              (shellWidth / (M : ℝ)) * Real.sqrt (shellWidth / (M : ℝ)) *
              ∑ k ∈ Finset.Icc 1 M, Real.sqrt (k : ℝ) := by
              rw [hsum_range_eq]
        _ ≤ 2 * cosFactor * Real.sqrt (6 / spacing) *
              (shellWidth / (M : ℝ)) * Real.sqrt (shellWidth / (M : ℝ)) *
              ((2 / 3 : ℝ) * ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1)) := by
              gcongr
              exact sum_sqrt_le M
    have hsqrt_6sp : Real.sqrt (6 / spacing) ≤ 1231 / 1000 := by
      have hsq : 6 / spacing ≤ (1231 / 1000 : ℝ) ^ 2 := by unfold spacing; norm_num
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by norm_num)])
    have hsqrt_sw : shellWidth * Real.sqrt shellWidth = 1 / 125 := by
      unfold shellWidth
      have : Real.sqrt (1 / 25 : ℝ) = 1 / 5 := by
        rw [show (1 / 25 : ℝ) = (1 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
      norm_num
    have hrewrite :
        2 * cosFactor * Real.sqrt (6 / spacing) *
          (shellWidth / (M : ℝ)) * Real.sqrt (shellWidth / (M : ℝ)) *
          ((2 / 3 : ℝ) * ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) + 1)) =
        (4 / 3 : ℝ) * cosFactor * Real.sqrt (6 / spacing) * (shellWidth * Real.sqrt shellWidth) *
          ((((M : ℝ) + 1) / (M : ℝ)) * Real.sqrt (((M : ℝ) + 1) / (M : ℝ))) := by
      rw [Real.sqrt_div hsw.le, Real.sqrt_div (by positivity : (0 : ℝ) ≤ (M : ℝ) + 1)]
      field_simp [hMpos.ne', (Real.sqrt_pos.mpr hMpos).ne']
      ring
    rw [hrewrite, hsqrt_sw] at h1
    have hprod :
        (4 / 3 : ℝ) * cosFactor * Real.sqrt (6 / spacing) * (1 / 125 : ℝ) *
          ((((M : ℝ) + 1) / (M : ℝ)) * Real.sqrt (((M : ℝ) + 1) / (M : ℝ))) ≤
        (4 / 3 : ℝ) * cosFactor * (1231 / 1000 : ℝ) * (1 / 125 : ℝ) *
          ((((M : ℝ) + 1) / (M : ℝ)) * Real.sqrt (((M : ℝ) + 1) / (M : ℝ))) := by
      gcongr
    exact h1.trans hprod
  have hpi_inv : (6 * (K : ℝ) / Real.pi) ≤ 6 * (K : ℝ) / (3141592 / 1000000 : ℝ) := by
    gcongr
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range M,
      alphaShell M (j + 1) * ((shellRadius M (j + 1)) ^ 2 - (shellRadius M j) ^ 2) := by
    refine Finset.sum_nonneg fun j _ => ?_
    have halpha_nn : 0 ≤ alphaShell M (j + 1) := by unfold alphaShell; positivity
    have hr1 : 0 ≤ shellRadius M j := le_trans coreRadius_pos.le (shellRadius_ge_core M j)
    have hmono := shellRadius_mono M (Nat.le_succ j)
    exact mul_nonneg halpha_nn (by nlinarith)
  have hmul_le :
      6 * (K : ℝ) / Real.pi *
        ∑ j ∈ Finset.range M,
          alphaShell M (j + 1) * ((shellRadius M (j + 1)) ^ 2 - (shellRadius M j) ^ 2) ≤
      6 * (K : ℝ) / (3141592 / 1000000 : ℝ) *
        ((4 / 3 : ℝ) * cosFactor * (1231 / 1000 : ℝ) * (1 / 125 : ℝ) *
          ((((M : ℝ) + 1) / (M : ℝ)) * Real.sqrt (((M : ℝ) + 1) / (M : ℝ)))) :=
    mul_le_mul hpi_inv hsum_shells hsum_nn (by positivity)
  have hrhs :
      (1 - coreRadius ^ 2) +
        6 * (K : ℝ) / (3141592 / 1000000 : ℝ) *
          ((4 / 3 : ℝ) * cosFactor * (1231 / 1000 : ℝ) * (1 / 125 : ℝ) *
            ((((M : ℝ) + 1) / (M : ℝ)) * Real.sqrt (((M : ℝ) + 1) / (M : ℝ)))) =
      2 * (K : ℝ) * penaltyFormula M K := by
    unfold penaltyFormula
    field_simp [hKpos.ne']
    ring
  linarith

/-- Core numerical inequality at `M = 100000`, `K = 1000000`:
`(571 / 2500 / π) * covolume + penaltyFormula 100000 1000000 ≤ 1`. -/
theorem main_numerical_ineq :
    (571 / 2500 : ℝ) / Real.pi * (Real.sqrt 3 / 2 * spacing ^ 2) +
      penaltyFormula 100000 1000000 ≤ 1 := by
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6
    linarith
  have hsqrt3_hi : Real.sqrt 3 ≤ 1732051 / 1000000 := by
    have hsq : (3 : ℝ) ≤ (1732051 / 1000000 : ℝ) ^ 2 := by norm_num
    exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by norm_num)])
  have hM_fac : (((100000 : ℝ) + 1) / (100000 : ℝ)) *
      Real.sqrt (((100000 : ℝ) + 1) / (100000 : ℝ)) ≤ 10001 / 10000 := by
    have hpos : (0 : ℝ) ≤ (((100000 : ℝ) + 1) / (100000 : ℝ)) *
        Real.sqrt (((100000 : ℝ) + 1) / (100000 : ℝ)) := by positivity
    have hsq : ((((100000 : ℝ) + 1) / (100000 : ℝ)) *
        Real.sqrt (((100000 : ℝ) + 1) / (100000 : ℝ))) ^ 2 ≤ (10001 / 10000 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith
  have hterm_le : (571 / 2500 : ℝ) / Real.pi * (Real.sqrt 3 / 2 * spacing ^ 2) ≤
      (571 / 2500 : ℝ) / (3141592 / 1000000 : ℝ) * ((1732051 / 1000000 : ℝ) / 2 * spacing ^ 2) := by
    have hsp := spacing_pos
    gcongr
  have hpen_le : penaltyFormula 100000 1000000 ≤
      (1 - coreRadius ^ 2) / (2 * (1000000 : ℝ)) +
        (4 * cosFactor / (3141592 / 1000000 : ℝ)) * (1231 / 1000 : ℝ) * (1 / 125 : ℝ) *
          (10001 / 10000 : ℝ) := by
    unfold penaltyFormula
    have hcf := cosFactor_pos
    push_cast
    gcongr
  have hnum :
      (571 / 2500 : ℝ) / (3141592 / 1000000 : ℝ) * ((1732051 / 1000000 : ℝ) / 2 * spacing ^ 2) +
        ((1 - coreRadius ^ 2) / (2 * (1000000 : ℝ)) +
          (4 * cosFactor / (3141592 / 1000000 : ℝ)) * (1231 / 1000 : ℝ) * (1 / 125 : ℝ) *
            (10001 / 10000 : ℝ)) ≤ 1 := by
    unfold spacing coreRadius cosFactor
    norm_num
  linarith

/-! ## Integrating the collision count over all `K` rotations -/

/-- Exact bijection between the `6 K` directions `{±w_k(θ_m)}` and `Fin (6 K)`. -/
private theorem sum_six_directions_eq {K : ℕ} (hK : 1 ≤ K) (f : ℝ → ENNReal)
    (hf_neg : ∀ φ : ℝ, f (φ + Real.pi) = f φ) :
    (2 : ENNReal) *
        ∑ m : Fin K, ∑ k : Fin 3,
          f (Real.pi * (m : ℝ) / (3 * (K : ℝ)) + (k : ℝ) * (Real.pi / 3)) =
      ∑ a : Fin (6 * K),
        f (Real.pi * (a : ℝ) / (3 * (K : ℝ))) := by
  have hKpos : 0 < K := by omega
  have hKreal : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  let half : ENNReal :=
    ∑ m : Fin K, ∑ k : Fin 3,
      f (Real.pi * (m : ℝ) / (3 * (K : ℝ)) + (k : ℝ) * (Real.pi / 3))
  have h2 : (2 : ENNReal) * half = half + half := two_mul half
  rw [h2]
  have hprod : half + half =
      ∑ p : Fin 2 × Fin 3 × Fin K,
        f (Real.pi * (((p.1 : ℕ) * 3 * K + (p.2.1 : ℕ) * K + (p.2.2 : ℕ) : ℕ) : ℝ) /
          (3 * (K : ℝ))) := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    congr 1
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
      congr 1
      simp only [Fin.val_zero, zero_mul, zero_add]
      push_cast
      field_simp [hKreal]
      ring
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← hf_neg]
      congr 1
      simp only [Fin.val_one, one_mul]
      push_cast
      field_simp [hKreal]
      ring
  rw [hprod]
  refine Fintype.sum_bijective
    (fun p : Fin 2 × Fin 3 × Fin K =>
      (⟨(p.1 : ℕ) * 3 * K + (p.2.1 : ℕ) * K + (p.2.2 : ℕ), by
        have h1 : (p.1 : ℕ) < 2 := p.1.2
        have h2 : (p.2.1 : ℕ) < 3 := p.2.1.2
        have h3 : (p.2.2 : ℕ) < K := p.2.2.2
        have hb1 : (p.1 : ℕ) ≤ 1 := by omega
        have hb2 : (p.2.1 : ℕ) ≤ 2 := by omega
        nlinarith⟩ : Fin (6 * K)))
    ⟨?_, ?_⟩ _ _ ?_
  · intro p₁ p₂ h
    have hval : (p₁.1 : ℕ) * 3 * K + (p₁.2.1 : ℕ) * K + (p₁.2.2 : ℕ) =
        (p₂.1 : ℕ) * 3 * K + (p₂.2.1 : ℕ) * K + (p₂.2.2 : ℕ) :=
      congr_arg Fin.val h
    have h1a := p₁.1.2; have h1b := p₂.1.2
    have h2a := p₁.2.1.2; have h2b := p₂.2.1.2
    have h3a := p₁.2.2.2; have h3b := p₂.2.2.2
    have hrem1 : (p₁.2.1 : ℕ) * K + (p₁.2.2 : ℕ) < 3 * K := by nlinarith
    have hrem2 : (p₂.2.1 : ℕ) * K + (p₂.2.2 : ℕ) < 3 * K := by nlinarith
    have heq1_nat : (p₁.1 : ℕ) = (p₂.1 : ℕ) := by nlinarith
    have hval2 : (p₁.2.1 : ℕ) * K + (p₁.2.2 : ℕ) = (p₂.2.1 : ℕ) * K + (p₂.2.2 : ℕ) := by
      nlinarith
    have heq2_nat : (p₁.2.1 : ℕ) = (p₂.2.1 : ℕ) := by nlinarith
    have heq3_nat : (p₁.2.2 : ℕ) = (p₂.2.2 : ℕ) := by nlinarith
    exact Prod.ext (Fin.ext heq1_nat) (Prod.ext (Fin.ext heq2_nat) (Fin.ext heq3_nat))
  · intro a
    let q1 := (a : ℕ) / (3 * K)
    let r1 := (a : ℕ) % (3 * K)
    let q2 := r1 / K
    let r2 := r1 % K
    have ha := a.2
    have hq1 : q1 < 2 := Nat.div_lt_of_lt_mul (by linarith)
    have hr1 : r1 < 3 * K := Nat.mod_lt _ (by omega)
    have hq2 : q2 < 3 := Nat.div_lt_of_lt_mul (by linarith)
    have hr2 : r2 < K := Nat.mod_lt _ hKpos
    refine ⟨(⟨q1, hq1⟩, ⟨q2, hq2⟩, ⟨r2, hr2⟩), Fin.ext ?_⟩
    dsimp only
    have hdiv1 : q1 * (3 * K) + r1 = (a : ℕ) := by
      have := Nat.div_add_mod (a : ℕ) (3 * K)
      rw [mul_comm] at this
      exact this
    have hdiv2 : q2 * K + r2 = r1 := by
      have := Nat.div_add_mod r1 K
      rw [mul_comm] at this
      exact this
    nlinarith
  · intro _
    rfl

/-- Total expected colliding edges summed over all `K` discrete rotations. -/
theorem total_collision_volume_le {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (c : Fin X.card → EuclideanSpace ℝ (Fin 2))
    (hc_eq : ∀ s : ℝ, unionClosedBalls X s = ⋃ i : Fin X.card, Metric.closedBall (c i) s)
    (hc_open : ∀ s : ℝ, unionOpenBalls X s = ⋃ i : Fin X.card, Metric.ball (c i) s) :
    ∑ m : Fin K, ∑ k : Fin 3,
        volume (collisionSet c
          (hexEquiv spacing spacing_pos (Real.pi * (m : ℝ) / (3 * (K : ℝ)))
            (intVec (posStep k)))) ≤
      (K : ENNReal) * ENNReal.ofReal (penaltyFormula M K) * volume (unionClosedBalls X 1) := by
  have hmeas_col : ∀ a : Fin (6 * K),
      Measurable (fun p =>
        (collisionSet c (spacing • unitVec (Real.pi * (a : ℝ) / (3 * (K : ℝ))))).indicator
          (fun _ => (1 : ENNReal)) p) := fun a =>
    measurable_const.indicator (measurableSet_collisionSet c _)
  have hmeas_shell : ∀ j : ℕ,
      Measurable (fun p =>
        (unionClosedBalls X 1 \ unionOpenBalls X (shellRadius M j)).indicator
          (fun _ => (1 : ENNReal)) p) := fun j =>
    measurable_const.indicator
      ((measurableSet_unionClosedBalls X 1).diff (measurableSet_unionOpenBalls X _))
  have h_int :
      ∑ a : Fin (6 * K),
          volume (collisionSet c (spacing • unitVec (Real.pi * (a : ℝ) / (3 * (K : ℝ))))) ≤
        ENNReal.ofReal (2 * (K : ℝ) * penaltyFormula M K) * volume (unionClosedBalls X 1) := by
    have hlhs :
        ∫⁻ p, ∑ a : Fin (6 * K),
            (collisionSet c (spacing • unitVec (Real.pi * (a : ℝ) / (3 * (K : ℝ))))).indicator
              (fun _ => (1 : ENNReal)) p =
          ∑ a : Fin (6 * K),
            volume (collisionSet c (spacing • unitVec (Real.pi * (a : ℝ) / (3 * (K : ℝ))))) := by
      rw [lintegral_finsetSum _ (fun a _ => hmeas_col a)]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [lintegral_indicator (measurableSet_collisionSet c _), lintegral_const, one_mul,
        Measure.restrict_apply_univ]
    have hrhs_eval :
        ∫⁻ p, ((unionClosedBalls X 1 \ unionOpenBalls X coreRadius).indicator (fun _ => (1 : ENNReal)) p +
            ∑ j ∈ Finset.range M,
              ENNReal.ofReal (6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j)) *
                (unionClosedBalls X 1 \ unionOpenBalls X (shellRadius M j)).indicator
                  (fun _ => (1 : ENNReal)) p) ≤
          ENNReal.ofReal (2 * (K : ℝ) * penaltyFormula M K) * volume (unionClosedBalls X 1) := by
      have hm1 : Measurable (fun p =>
          (unionClosedBalls X 1 \ unionOpenBalls X coreRadius).indicator (fun _ => (1 : ENNReal)) p) :=
        measurable_const.indicator
          ((measurableSet_unionClosedBalls X 1).diff (measurableSet_unionOpenBalls X coreRadius))
      have hm_term : ∀ j : ℕ, Measurable (fun p =>
          ENNReal.ofReal (6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j)) *
            (unionClosedBalls X 1 \ unionOpenBalls X (shellRadius M j)).indicator
              (fun _ => (1 : ENNReal)) p) := fun j =>
        measurable_const.mul (hmeas_shell j)
      rw [lintegral_add_left hm1,
        lintegral_indicator ((measurableSet_unionClosedBalls X 1).diff (measurableSet_unionOpenBalls X _)),
        lintegral_const, one_mul, Measure.restrict_apply_univ,
        lintegral_finsetSum _ (fun j _ => hm_term j)]
      have hterm_int : ∀ j ∈ Finset.range M,
          ∫⁻ p, ENNReal.ofReal (6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j)) *
              (unionClosedBalls X 1 \ unionOpenBalls X (shellRadius M j)).indicator
                (fun _ => (1 : ENNReal)) p ≤
            ENNReal.ofReal (6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j) *
                (1 - (shellRadius M j) ^ 2)) * volume (unionClosedBalls X 1) := by
        intro j hj
        have hj_le : j ≤ M := (Finset.mem_range.mp hj).le
        rw [lintegral_const_mul _ (hmeas_shell j),
          lintegral_indicator ((measurableSet_unionClosedBalls X 1).diff (measurableSet_unionOpenBalls X _)),
          lintegral_const, one_mul, Measure.restrict_apply_univ]
        have hvol_j := volume_outerShell_le X
          (le_trans coreRadius_pos.le (shellRadius_ge_core M j))
          (shellRadius_le_one hM hj_le)
        have hcoeff_nn : 0 ≤ 6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j) := by
          have hmono := alphaShell_mono hM (Nat.le_succ j) (Finset.mem_range.mp hj)
          have hpi := Real.pi_pos
          exact mul_nonneg (by positivity) (sub_nonneg.mpr hmono)
        calc
          ENNReal.ofReal (6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j)) *
              volume (unionClosedBalls X 1 \ unionOpenBalls X (shellRadius M j))
              ≤ ENNReal.ofReal (6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j)) *
                  (ENNReal.ofReal (1 - (shellRadius M j) ^ 2) * volume (unionClosedBalls X 1)) := by
                gcongr
          _ = ENNReal.ofReal (6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j) *
                  (1 - (shellRadius M j) ^ 2)) * volume (unionClosedBalls X 1) := by
                rw [← mul_assoc, ENNReal.ofReal_mul hcoeff_nn]
      have hcore_vol := volume_outerShell_le X
        coreRadius_pos.le (by unfold coreRadius; norm_num)
      have hsum_nn : ∀ j ∈ Finset.range M,
          0 ≤ 6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j) *
            (1 - (shellRadius M j) ^ 2) := by
        intro j hj
        have hj_le : j ≤ M := (Finset.mem_range.mp hj).le
        have hmono := alphaShell_mono hM (Nat.le_succ j) (Finset.mem_range.mp hj)
        have hr1 : shellRadius M j ≤ 1 := shellRadius_le_one hM hj_le
        have hr0 : 0 ≤ shellRadius M j := le_trans coreRadius_pos.le (shellRadius_ge_core M j)
        have hpi := Real.pi_pos
        exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hmono)) (by nlinarith)
      calc
        volume (unionClosedBalls X 1 \ unionOpenBalls X coreRadius) +
            ∑ j ∈ Finset.range M,
              ∫⁻ p, ENNReal.ofReal (6 * (K : ℝ) / Real.pi * (alphaShell M (j + 1) - alphaShell M j)) *
                (unionClosedBalls X 1 \ unionOpenBalls X (shellRadius M j)).indicator
                  (fun _ => (1 : ENNReal)) p
            ≤ ENNReal.ofReal (1 - coreRadius ^ 2) * volume (unionClosedBalls X 1) +
                ∑ j ∈ Finset.range M,
                  ENNReal.ofReal (6 * (K : ℝ) / Real.pi *
                      (alphaShell M (j + 1) - alphaShell M j) * (1 - (shellRadius M j) ^ 2)) *
                    volume (unionClosedBalls X 1) :=
              add_le_add hcore_vol (Finset.sum_le_sum hterm_int)
        _ = (ENNReal.ofReal (1 - coreRadius ^ 2) +
              ∑ j ∈ Finset.range M,
                ENNReal.ofReal (6 * (K : ℝ) / Real.pi *
                    (alphaShell M (j + 1) - alphaShell M j) * (1 - (shellRadius M j) ^ 2))) *
              volume (unionClosedBalls X 1) := by
              rw [← Finset.sum_mul, add_mul]
        _ = ENNReal.ofReal ((1 - coreRadius ^ 2) +
              6 * (K : ℝ) / Real.pi *
                ∑ j ∈ Finset.range M,
                  (alphaShell M (j + 1) - alphaShell M j) * (1 - (shellRadius M j) ^ 2)) *
              volume (unionClosedBalls X 1) := by
              rw [← ENNReal.ofReal_sum_of_nonneg hsum_nn,
                ← ENNReal.ofReal_add (by unfold coreRadius; norm_num) (Finset.sum_nonneg hsum_nn)]
              congr 2
              rw [Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ENNReal.ofReal (2 * (K : ℝ) * penaltyFormula M K) *
              volume (unionClosedBalls X 1) := by
              gcongr
              exact shell_sum_bound hM hK
    rw [← hlhs]
    exact (lintegral_mono (pointwise_collision_count_le hM hK X c hc_eq hc_open)).trans hrhs_eval
  have h2mul :
      (2 : ENNReal) *
          ∑ m : Fin K, ∑ k : Fin 3,
            volume (collisionSet c
              (hexEquiv spacing spacing_pos (Real.pi * (m : ℝ) / (3 * (K : ℝ)))
                (intVec (posStep k)))) =
        ∑ a : Fin (6 * K),
          volume (collisionSet c (spacing • unitVec (Real.pi * (a : ℝ) / (3 * (K : ℝ))))) := by
    simp_rw [hexEquiv_posStep]
    exact sum_six_directions_eq hK
      (fun φ => volume (collisionSet c (spacing • unitVec φ)))
      (fun φ => by rw [unitVec_add_pi, smul_neg, ← volume_collisionSet_neg])
  have hrhs_split :
      ENNReal.ofReal (2 * (K : ℝ) * penaltyFormula M K) * volume (unionClosedBalls X 1) =
        (2 : ENNReal) * ((K : ENNReal) * ENNReal.ofReal (penaltyFormula M K) *
          volume (unionClosedBalls X 1)) := by
    have hpen_nn : 0 ≤ penaltyFormula M K := penaltyFormula_nonneg M K
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
    simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    ring
  rw [← h2mul, hrhs_split] at h_int
  have hcancel : ∀ a b : ENNReal, (2 : ENNReal) * a ≤ (2 : ENNReal) * b → a ≤ b := by
    intro a b hab
    have hmul : (2 : ENNReal)⁻¹ * ((2 : ENNReal) * a) ≤ (2 : ENNReal)⁻¹ * ((2 : ENNReal) * b) := by
      gcongr
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      one_mul, one_mul] at hmul
  exact hcancel _ _ h_int

/-! ## General `(M, K)` covering theorem and main instantiation -/

/-- General parametric covering theorem: whenever `M, K ≥ 1` and `c ≥ 0` satisfy
`c / π * (√3 / 2 * spacing²) + penaltyFormula M K ≤ 1`, then `UnitDiskCoveringRatio c` holds. -/
theorem unitDiskCoveringRatio_of_param {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) {ratio : ℝ}
    (hratio_nn : 0 ≤ ratio)
    (hnum : ratio / Real.pi * (Real.sqrt 3 / 2 * spacing ^ 2) + penaltyFormula M K ≤ 1) :
    UnitDiskCoveringRatio ratio := by
  classical
  intro X
  by_cases hXempty : X = ∅
  · subst hXempty
    refine ⟨∅, Finset.Subset.rfl, by simp, ?_⟩
    simp [unionClosedBalls]
  have hXne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hXempty
  let e := X.equivFin
  let c : Fin X.card → EuclideanSpace ℝ (Fin 2) := fun i => (e.symm i).1
  have hc_mem : ∀ i : Fin X.card, c i ∈ X := fun i => (e.symm i).2
  have hc_eq : ∀ s : ℝ, unionClosedBalls X s = ⋃ i : Fin X.card, Metric.closedBall (c i) s := by
    intro s
    ext p
    simp only [unionClosedBalls, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, hpx⟩
      exact ⟨e ⟨x, hx⟩, by simpa [c] using hpx⟩
    · rintro ⟨i, hi⟩
      exact ⟨c i, hc_mem i, hi⟩
  have hc_open : ∀ s : ℝ, unionOpenBalls X s = ⋃ i : Fin X.card, Metric.ball (c i) s := by
    intro s
    ext p
    simp only [unionOpenBalls, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, hpx⟩
      exact ⟨e ⟨x, hx⟩, by simpa [c] using hpx⟩
    · rintro ⟨i, hi⟩
      exact ⟨c i, hc_mem i, hi⟩
  set U := unionClosedBalls X 1
  have hU_meas : MeasurableSet U := measurableSet_unionClosedBalls X 1
  have hU_lt_top : volume U < ⊤ := volume_unionClosedBalls_lt_top X 1
  by_contra hno
  push Not at hno
  set C : ENNReal := ENNReal.ofReal (ratio / Real.pi) * volume U
  have hcard_pos : 0 < X.card := Finset.Nonempty.card_pos hXne
  let idxOf (p : EuclideanSpace ℝ (Fin 2)) : Fin X.card :=
    if h : ∃ i : Fin X.card, p ∈ voronoiCell c i then Classical.choose h else ⟨0, hcard_pos⟩
  have hidx_mem : ∀ p ∈ U, p ∈ voronoiCell c (idxOf p) := by
    intro p hp
    have hex : ∃ i : Fin X.card, p ∈ voronoiCell c i := by
      have : p ∈ ⋃ i : Fin X.card, voronoiCell c i := by
        rw [iUnion_voronoiCell_eq, ← hc_eq 1]; exact hp
      exact Set.mem_iUnion.mp this
    change p ∈ voronoiCell c (if h : ∃ i : Fin X.card, p ∈ voronoiCell c i
      then Classical.choose h else ⟨0, hcard_pos⟩)
    rw [dite_eq_left hex]
    exact Classical.choose_spec hex
  have hrot_strict : ∀ m : Fin K,
      volume U <
        C * ENNReal.ofReal (Real.sqrt 3 / 2 * spacing ^ 2) +
          ∑ k : Fin 3,
            volume (collisionSet c
              (hexEquiv spacing spacing_pos (Real.pi * (m : ℝ) / (3 * (K : ℝ)))
                (intVec (posStep k)))) := by
    intro m
    set θ : ℝ := Real.pi * (m : ℝ) / (3 * (K : ℝ))
    set L := hexEquiv spacing spacing_pos θ
    obtain ⟨B, hB⟩ := exists_finset_box_covering L (isBounded_unionClosedBalls X 1)
    let Vfun (t : EuclideanSpace ℝ (Fin 2)) : ENNReal :=
      ∑ z ∈ B, U.indicator (fun _ => (1 : ENNReal)) (t + L (intVec z))
    let Efun (t : EuclideanSpace ℝ (Fin 2)) : ENNReal :=
      ∑ k : Fin 3, ∑ z ∈ B,
        (collisionSet c (L (intVec (posStep k)))).indicator (fun _ => (1 : ENNReal)) (t + L (intVec z))
    have hV_meas : Measurable Vfun :=
      Finset.measurable_sum _ fun z _ =>
        (measurable_const.indicator hU_meas).comp (measurable_id.add measurable_const)
    have hE_meas : Measurable Efun :=
      Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun z _ =>
        (measurable_const.indicator (measurableSet_collisionSet c _)).comp
          (measurable_id.add measurable_const)
    have hpt_lt : ∀ t ∈ fundCell L, Vfun t < C + Efun t := by
      intro t _
      let Vset : Finset (Fin 2 → ℤ) := B.filter (fun z => t + L (intVec z) ∈ U)
      let Eraw : Finset ((Fin 2 → ℤ) × Fin 3) :=
        (B ×ˢ (Finset.univ : Finset (Fin 3))).filter
          (fun zk => t + L (intVec zk.1) ∈ collisionSet c (L (intVec (posStep zk.2))))
      let Eset : Finset ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
        Eraw.image (fun zk => (zk.1, zk.1 + posStep zk.2))
      have hVcard : Vfun t = (Vset.card : ENNReal) := by
        simp only [Vfun, Vset, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases h : t + L (intVec z) ∈ U <;> simp [Set.indicator, h]
      have hEcard_le : (Eset.card : ENNReal) ≤ Efun t := by
        have h1 : Eset.card ≤ Eraw.card := Finset.card_image_le
        have h2 : (Eraw.card : ENNReal) = Efun t := by
          simp only [Eraw, Efun, Finset.card_filter, Nat.cast_sum, Finset.sum_product_right]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => ?_
          by_cases h : t + L (intVec z) ∈ collisionSet c (L (intVec (posStep k))) <;>
            simp [Set.indicator, h]
        rw [← h2]
        exact_mod_cast h1
      let adj (z₁ z₂ : Fin 2 → ℤ) : Prop :=
        dist (c (idxOf (t + L (intVec z₁)))) (c (idxOf (t + L (intVec z₂)))) ≤ 2
      have hcover : ∀ z₁ ∈ Vset, ∀ z₂ ∈ Vset, z₁ ≠ z₂ → adj z₁ z₂ →
          (z₁, z₂) ∈ Eset ∨ (z₂, z₁) ∈ Eset := by
        intro z₁ hz₁ z₂ hz₂ hne hadj
        have hz₁B : z₁ ∈ B := (Finset.mem_filter.mp hz₁).1
        have hz₂B : z₂ ∈ B := (Finset.mem_filter.mp hz₂).1
        have hp₁ : t + L (intVec z₁) ∈ U := (Finset.mem_filter.mp hz₁).2
        have hp₂ : t + L (intVec z₂) ∈ U := (Finset.mem_filter.mp hz₂).2
        have hv₁ := hidx_mem _ hp₁
        have hv₂ := hidx_mem _ hp₂
        have hd₁ : dist (t + L (intVec z₁)) (c (idxOf (t + L (intVec z₁)))) ≤ 1 :=
          ((mem_voronoiCell_iff c _ _).mp hv₁).1
        have hd₂ : dist (t + L (intVec z₂)) (c (idxOf (t + L (intVec z₂)))) ≤ 1 :=
          ((mem_voronoiCell_iff c _ _).mp hv₂).1
        have hdist4 : ‖L (intVec (z₂ - z₁))‖ ≤ 4 := by
          have hsub : L (intVec (z₂ - z₁)) = (t + L (intVec z₂)) - (t + L (intVec z₁)) := by
            have hint : intVec (z₂ - z₁) = intVec z₂ - intVec z₁ := by
              ext j; simp [intVec]
            rw [hint, map_sub]
            abel
          rw [hsub, ← dist_eq_norm, dist_comm]
          have htri1 := dist_triangle (t + L (intVec z₁)) (c (idxOf (t + L (intVec z₁))))
            (t + L (intVec z₂))
          have htri2 := dist_triangle (c (idxOf (t + L (intVec z₁))))
            (c (idxOf (t + L (intVec z₂)))) (t + L (intVec z₂))
          have hsym : dist (c (idxOf (t + L (intVec z₂)))) (t + L (intVec z₂)) =
              dist (t + L (intVec z₂)) (c (idxOf (t + L (intVec z₂)))) := dist_comm _ _
          linarith
        obtain ⟨k, hk | hk⟩ := hex_close_pair_is_posStep spacing_pos spacing_sq_gt θ hne hdist4
        · left
          refine Finset.mem_image.mpr ⟨(z₁, k), ?_, Prod.ext rfl hk.symm⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₁B, Finset.mem_univ k⟩, ?_⟩
          refine (mem_collisionSet_iff c _ _).mpr ⟨idxOf (t + L (intVec z₁)), idxOf (t + L (intVec z₂)),
            hadj, hv₁, ?_⟩
          have hadd_eq : t + L (intVec z₁) + L (intVec (posStep k)) = t + L (intVec z₂) := by
            rw [hk]
            have hint : intVec (z₁ + posStep k) = intVec z₁ + intVec (posStep k) := by
              ext j; simp [intVec]
            rw [hint, map_add]
            abel
          rw [hadd_eq]
          exact hv₂
        · right
          refine Finset.mem_image.mpr ⟨(z₂, k), ?_, Prod.ext rfl hk.symm⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hz₂B, Finset.mem_univ k⟩, ?_⟩
          refine (mem_collisionSet_iff c _ _).mpr ⟨idxOf (t + L (intVec z₂)), idxOf (t + L (intVec z₁)),
            by rwa [dist_comm], hv₂, ?_⟩
          have hadd_eq : t + L (intVec z₂) + L (intVec (posStep k)) = t + L (intVec z₁) := by
            rw [hk]
            have hint : intVec (z₂ + posStep k) = intVec z₂ + intVec (posStep k) := by
              ext j; simp [intVec]
            rw [hint, map_add]
            abel
          rw [hadd_eq]
          exact hv₁
      obtain ⟨I, _, hindep, hIcard⟩ := exists_indep_card_add_edges_ge adj Vset Eset hcover
      let centerOf (z : Fin 2 → ℤ) : EuclideanSpace ℝ (Fin 2) := c (idxOf (t + L (intVec z)))
      let Y : Finset (EuclideanSpace ℝ (Fin 2)) := I.image centerOf
      have hYX : Y ⊆ X := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
        exact hc_mem _
      have hYdisj : (Y : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
          (fun x => Metric.closedBall x 1) := by
        intro a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨z₁, hz₁, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨z₂, hz₂, rfl⟩
        have hzne : z₁ ≠ z₂ := fun h => hab (congr_arg centerOf h)
        have hgt2 : 2 < dist (centerOf z₁) (centerOf z₂) := by
          have hnot := hindep z₁ hz₁ z₂ hz₂ hzne
          exact lt_of_not_ge hnot
        exact (disjoint_closedBall_one_iff _ _).mpr hgt2
      have hYcard : Y.card = I.card := by
        refine Finset.card_image_of_injOn ?_
        intro z₁ hz₁ z₂ hz₂ heq
        by_contra hzne
        have hnot := hindep z₁ hz₁ z₂ hz₂ hzne
        have hd0 : dist (centerOf z₁) (centerOf z₂) = 0 := by rw [heq, dist_self]
        exact hnot (by change dist (centerOf z₁) (centerOf z₂) ≤ 2; linarith)
      have hYlt : volume (unionClosedBalls Y 1) < ENNReal.ofReal ratio * volume U :=
        hno Y hYX hYdisj
      rw [volume_unionClosedBalls_pairwiseDisjoint Y hYdisj, hYcard] at hYlt
      have hI_lt_C : (I.card : ENNReal) < C := by
        have hC_mul : C * ENNReal.ofReal Real.pi = ENNReal.ofReal ratio * volume U := by
          simp only [C]
          rw [mul_right_comm,
            ← ENNReal.ofReal_mul (div_nonneg hratio_nn Real.pi_pos.le),
            div_mul_cancel₀ _ Real.pi_pos.ne']
        by_contra hge
        push Not at hge
        have hmul_ge : ENNReal.ofReal ratio * volume U ≤ (I.card : ENNReal) * ENNReal.ofReal Real.pi := by
          rw [← hC_mul]
          gcongr
        exact not_le_of_gt hYlt hmul_ge
      have hV_le : (Vset.card : ENNReal) ≤ (I.card : ENNReal) + (Eset.card : ENNReal) := by
        exact_mod_cast hIcard
      calc
        Vfun t = (Vset.card : ENNReal) := hVcard
        _ ≤ (I.card : ENNReal) + (Eset.card : ENNReal) := hV_le
        _ < C + (Eset.card : ENNReal) :=
            ENNReal.add_lt_add_right (ENNReal.natCast_ne_top _) hI_lt_C
        _ ≤ C + Efun t := add_le_add le_rfl hEcard_le
    have hV_int : ∫⁻ t in fundCell L, Vfun t = volume U :=
      lintegral_lattice_count_eq_volume L hU_meas hB
    have hE_int : ∫⁻ t in fundCell L, Efun t =
        ∑ k : Fin 3, volume (collisionSet c (L (intVec (posStep k)))) := by
      have hm_k : ∀ k : Fin 3, Measurable (fun t =>
          ∑ z ∈ B, (collisionSet c (L (intVec (posStep k)))).indicator
            (fun _ => (1 : ENNReal)) (t + L (intVec z))) := fun k =>
        Finset.measurable_sum _ fun z _ =>
          (measurable_const.indicator (measurableSet_collisionSet c _)).comp
            (measurable_id.add measurable_const)
      change ∫⁻ t in fundCell L,
          (∑ k : Fin 3, ∑ z ∈ B,
            (collisionSet c (L (intVec (posStep k)))).indicator (fun _ => (1 : ENNReal))
              (t + L (intVec z))) = _
      rw [lintegral_finsetSum _ (fun k _ => hm_k k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine lintegral_lattice_count_eq_volume L (measurableSet_collisionSet c _) ?_
      intro t ht z hz
      apply hB t ht z
      rcases (mem_collisionSet_iff c _ _).mp hz with ⟨i, _, _, hpi, _⟩
      rw [hc_eq 1, ← iUnion_voronoiCell_eq c]
      exact Set.mem_iUnion.mpr ⟨i, hpi⟩
    have hstrict : (∫⁻ t in fundCell L, Vfun t) < ∫⁻ t in fundCell L, (C + Efun t) := by
      have hdiff_meas : Measurable (fun t => C + Efun t - Vfun t) :=
        (measurable_const.add hE_meas).sub hV_meas
      have hpos_diff : 0 < ∫⁻ t in fundCell L, (C + Efun t - Vfun t) := by
        rw [lintegral_pos_iff_support hdiff_meas]
        have hsub : fundCell L ⊆ Function.support (fun t => C + Efun t - Vfun t) := by
          intro t ht
          simp only [Function.mem_support, ne_eq, tsub_eq_zero_iff_le, not_le]
          exact hpt_lt t ht
        have hsupp_meas : MeasurableSet (Function.support (fun t => C + Efun t - Vfun t)) :=
          (measurableSet_singleton (0 : ENNReal)).compl.preimage hdiff_meas
        have hvol_eq : (volume.restrict (fundCell L))
            (Function.support (fun t => C + Efun t - Vfun t)) = volume (fundCell L) := by
          rw [Measure.restrict_apply hsupp_meas, Set.inter_eq_self_of_subset_right hsub]
        rw [hvol_eq]
        exact volume_fundCell_pos L
      have hsum_eq : (∫⁻ t in fundCell L, Vfun t) + (∫⁻ t in fundCell L, (C + Efun t - Vfun t)) =
          ∫⁻ t in fundCell L, (C + Efun t) := by
        rw [← lintegral_add_left hV_meas]
        refine setLIntegral_congr_fun (measurableSet_fundCell L) (fun t ht => ?_)
        exact add_tsub_cancel_of_le (hpt_lt t ht).le
      rw [← hsum_eq]
      exact ENNReal.lt_add_right (hV_int ▸ hU_lt_top.ne) hpos_diff.ne'
    rw [hV_int, lintegral_add_left measurable_const, lintegral_const,
      Measure.restrict_apply_univ, hE_int] at hstrict
    have hcell_le : volume (fundCell L) ≤ ENNReal.ofReal (Real.sqrt 3 / 2 * spacing ^ 2) :=
      volume_fundCell_hex_le spacing spacing_pos θ
    have hmul_cell : C * volume (fundCell L) ≤ C * ENNReal.ofReal (Real.sqrt 3 / 2 * spacing ^ 2) := by
      gcongr
    exact hstrict.trans_le (add_le_add hmul_cell le_rfl)
  -- Sum the strict inequality over all m : Fin K (split off m₀ = 0 since K ≥ 1 and volume U < ⊤).
  let m₀ : Fin K := ⟨0, by omega⟩
  have hsum_strict :
      (K : ENNReal) * volume U <
        ∑ m : Fin K,
          (C * ENNReal.ofReal (Real.sqrt 3 / 2 * spacing ^ 2) +
            ∑ k : Fin 3,
              volume (collisionSet c
                (hexEquiv spacing spacing_pos (Real.pi * (m : ℝ) / (3 * (K : ℝ)))
                  (intVec (posStep k))))) := by
    have hlhs : (K : ENNReal) * volume U = ∑ _m : Fin K, volume U := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hlhs, ← Finset.add_sum_erase _ _ (Finset.mem_univ m₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ m₀)]
    have h0 : volume U <
        C * ENNReal.ofReal (Real.sqrt 3 / 2 * spacing ^ 2) +
          ∑ k : Fin 3,
            volume (collisionSet c
              (hexEquiv spacing spacing_pos (Real.pi * (m₀ : ℝ) / (3 * (K : ℝ)))
                (intVec (posStep k)))) := hrot_strict m₀
    have hrest : ∑ _m ∈ Finset.univ.erase m₀, volume U ≤
        ∑ m ∈ Finset.univ.erase m₀,
          (C * ENNReal.ofReal (Real.sqrt 3 / 2 * spacing ^ 2) +
            ∑ k : Fin 3,
              volume (collisionSet c
                (hexEquiv spacing spacing_pos (Real.pi * (m : ℝ) / (3 * (K : ℝ)))
                  (intVec (posStep k))))) :=
      Finset.sum_le_sum fun m _ => (hrot_strict m).le
    have hrest_fin : ∑ _m ∈ Finset.univ.erase m₀, volume U ≠ ⊤ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hU_lt_top.ne
    exact ENNReal.add_lt_add_of_lt_of_le hrest_fin h0 hrest
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at hsum_strict
  have htot := total_collision_volume_le hM hK X c hc_eq hc_open
  have hcontra : (K : ENNReal) * volume U < (K : ENNReal) * volume U := by
    calc
      (K : ENNReal) * volume U
          < (K : ENNReal) * (C * ENNReal.ofReal (Real.sqrt 3 / 2 * spacing ^ 2)) +
              (K : ENNReal) * ENNReal.ofReal (penaltyFormula M K) * volume U :=
            hsum_strict.trans_le (add_le_add le_rfl htot)
      _ = (K : ENNReal) *
            ENNReal.ofReal (ratio / Real.pi * (Real.sqrt 3 / 2 * spacing ^ 2) +
              penaltyFormula M K) * volume U := by
            have h1_nn : 0 ≤ ratio / Real.pi := div_nonneg hratio_nn Real.pi_pos.le
            have hsp := spacing_pos
            have h2_nn : 0 ≤ Real.sqrt 3 / 2 * spacing ^ 2 := by positivity
            have h3_nn : 0 ≤ penaltyFormula M K := penaltyFormula_nonneg M K
            rw [ENNReal.ofReal_add (mul_nonneg h1_nn h2_nn) h3_nn, ENNReal.ofReal_mul h1_nn]
            simp only [C]
            ring
      _ ≤ (K : ENNReal) * ENNReal.ofReal 1 * volume U := by
            gcongr
      _ = (K : ENNReal) * volume U := by simp
  exact lt_irrefl _ hcontra

/-- **Main Theorem (`f(B²) ≥ 571 / 2500 = 0.2284`)**:
Every finite collection of closed unit disks in `ℝ²` contains a pairwise-disjoint subcollection
whose union occupies at least `571 / 2500` (`0.2284`) of the total area of the union. -/
theorem unitDiskCoveringRatio_571_2500 : UnitDiskCoveringRatio (571 / 2500) :=
  unitDiskCoveringRatio_of_param (M := 100000) (K := 1000000)
    (by omega) (by omega) (by norm_num) main_numerical_ineq

/-- Explicit comparison: `571 / 2500 = 0.2284` strictly beats R. Rado's 1949 bound `π / (8 √3)`. -/
theorem rado_1949_bound_lt_571_2500 :
    Real.pi / (8 * Real.sqrt 3) < (571 / 2500 : ℝ) := by
  have hpi : Real.pi < 31416 / 10000 := by
    have := Real.pi_lt_d4
    linarith
  have hsqrt3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    have hsq : (1732 / 1000 : ℝ) ^ 2 < 3 := by norm_num
    have h1 := Real.sqrt_lt_sqrt (by norm_num) hsq
    rwa [Real.sqrt_sq (by norm_num)] at h1
  have hden : 0 < 8 * Real.sqrt 3 := by positivity
  rw [div_lt_iff₀ hden]
  nlinarith

/-- Lower bound on the supremum constant `f(B²)`: `571 / 2500 ≤ radoUnitDiskConstant`. -/
theorem le_radoUnitDiskConstant_571_2500 :
    (571 / 2500 : ℝ) ≤ radoUnitDiskConstant :=
  le_csSup bddAbove_unitDiskCoveringRatio unitDiskCoveringRatio_571_2500

/-- **Strict Improvement over R. Rado (1949, Theorem 10)**:
`π / (8 √3) < f(B²)`. -/
theorem rado_unit_disks_beats_1949 :
    Real.pi / (8 * Real.sqrt 3) < radoUnitDiskConstant :=
  lt_of_lt_of_le rado_1949_bound_lt_571_2500 le_radoUnitDiskConstant_571_2500

end TruthMines.Results.RadoDiskCovering
