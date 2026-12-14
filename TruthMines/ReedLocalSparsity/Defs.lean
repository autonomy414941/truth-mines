module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Definitions and Analytic Dominance Bounds for Locally Sparse Graph Coloring

Foundational definitions and exact dominance inequalities for locally sparse graph coloring:

* `IsLocallySparse G σ` and `IsLocallySparseSq G σ`: standard Molloy–Reed (`(1 - σ) * Δ * (Δ - 1) / 2`)
  and Hurley–de Joannis de Verclos–Kang (`(1 - σ) * Δ² / 2`) local `σ`-sparsity predicates on a
  finite simple graph `G`.
* `hjkSaving σ = σ / 2 - σ^(3/2) / 6`: the chromatic saving coefficient of Hurley,
  de Joannis de Verclos, and Kang (`arXiv:2007.07874`, Theorem 1.2).
* `akDensityEnv σ = max (σ^(3/2)) (2 * σ - 1 + (1 - σ)^(3/2))`: the normalized Ahlswede–Katona
  cherry-density envelope on `[0, 1]`.
* `prioSaving σ`: the explicit closed-form local-sparsity chromatic saving function obtained by
  combining exact priority-sampling pair/triple cancellation on `Δ₈` with the Ahlswede–Katona
  cherry envelope and non-edge codegree deficit:
  - `prioSaving_ge_half_sub_431_1512_sq_on_half`:
    `σ / 2 - (431 / 1512) * σ² - (1 / 24) * σ³ ≤ prioSaving σ` for all `σ ∈ [0, 1/2]`,
    improving the small-`σ` second-order error from `O(σ^(3/2))` to `O(σ²)` as `σ → 0⁺` with
    coefficient `431 / 1512 < 2 / 7`;
  - `prioSaving_ge_half_sub_quadratic`: `σ / 2 - (1 / 3) * σ² ≤ prioSaving σ` for all
    `σ ∈ [0, 1]`, giving a global quadratic error bound across `[0, 1]`;
  - `prioSaving_mono` and `prioSaving_lipschitz`: monotonicity and uniform `1`-Lipschitz
    continuity on `[0, 1]`, ensuring a `σ`-uniform maximum-degree threshold `Δ₀(ι)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ReedLocalSparsity

/-- A finite simple graph `G` is locally `σ`-sparse (in the sense of Molloy–Reed 1997 and
Hurley–de Joannis de Verclos–Kang, `arXiv:2007.07874`, Section 1) if for every vertex `v`, the
subgraph induced by the open neighborhood `G.neighborSet v` has at most
`(1 - σ) * (Δ(G) * (Δ(G) - 1) / 2)` edges. -/
def IsLocallySparse {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℝ) : Prop :=
  ∀ v : V,
    (((G.induce (G.neighborSet v)).edgeFinset.card : ℕ) : ℝ) ≤
      (1 - σ) * ((G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / 2)

/-- Monotonicity of `IsLocallySparse`: if `σ₁ ≤ σ₂` and `G` is locally `σ₂`-sparse, then `G` is
locally `σ₁`-sparse. -/
lemma IsLocallySparse.mono {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ₁ σ₂ : ℝ}
    (hσ : σ₁ ≤ σ₂) (hG : IsLocallySparse G σ₂) : IsLocallySparse G σ₁ := by
  intro v
  refine le_trans (hG v) ?_
  have hprod_nn : 0 ≤ (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / 2 := by
    rcases Nat.eq_zero_or_pos G.maxDegree with h0 | hpos
    · simp [h0]
    · have h1 : (1 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.one_le_cast.mpr hpos
      have : 0 ≤ (G.maxDegree : ℝ) - 1 := sub_nonneg.mpr h1
      positivity
  exact mul_le_mul_of_nonneg_right (by linarith) hprod_nn

/-- The chromatic saving function `ε_HJK(σ) = σ / 2 - σ^(3/2) / 6` from Theorem 1.2 of Hurley,
de Joannis de Verclos, and Kang (`arXiv:2007.07874`). -/
noncomputable def hjkSaving (σ : ℝ) : ℝ :=
  σ / 2 - σ ^ ((3 : ℝ) / 2) / 6

/-- A finite simple graph `G` is locally `σ`-sparse under the `(1 - σ) * Δ(G)² / 2` convention
(Hurley–de Joannis de Verclos–Kang, `arXiv:2007.07874`, Theorem 1.2) if for every vertex `v`,
the subgraph induced by `G.neighborSet v` has at most `(1 - σ) * (Δ(G)² / 2)` edges. -/
def IsLocallySparseSq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : ℝ) : Prop :=
  ∀ v : V,
    (((G.induce (G.neighborSet v)).edgeFinset.card : ℕ) : ℝ) ≤
      (1 - σ) * ((G.maxDegree : ℝ) ^ 2 / 2)

/-- Every `IsLocallySparse G σ` graph (`0 ≤ σ ≤ 1`) also satisfies `IsLocallySparseSq G σ`. -/
lemma IsLocallySparse.toIsLocallySparseSq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {σ : ℝ}
    (hσ1 : σ ≤ 1) (hG : IsLocallySparse G σ) : IsLocallySparseSq G σ := by
  intro v
  refine le_trans (hG v) ?_
  have h1m : 0 ≤ 1 - σ := sub_nonneg.mpr hσ1
  have hΔ : (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) / 2 ≤ (G.maxDegree : ℝ) ^ 2 / 2 := by
    have : (0 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_nonneg _
    linarith [show (G.maxDegree : ℝ) ^ 2 - (G.maxDegree : ℝ) * ((G.maxDegree : ℝ) - 1) =
      (G.maxDegree : ℝ) by ring]
  exact mul_le_mul_of_nonneg_left hΔ h1m

/-- Normalized Ahlswede–Katona cherry-density envelope on `[0, 1]`:
`akDensityEnv σ = max (σ^(3/2)) (2 * σ - 1 + (1 - σ)^(3/2))`. -/
noncomputable def akDensityEnv (σ : ℝ) : ℝ :=
  max (σ ^ ((3 : ℝ) / 2)) (2 * σ - 1 + (1 - σ) ^ ((3 : ℝ) / 2))

/-- First branch of `prioSaving`: cancellation of induced cherries via
`F(τ, ℓ) ≥ (1 / 3) * ℓ - (121 / 378) * τ²`, giving `(1 - (1 - σ)^(3/2)) / 3 - (121 / 756) * σ²`
for `σ ≤ 1 / 2` and improving the small-`σ` second-order error to `O(σ²)` as `σ → 0⁺`. -/
noncomputable def cherryCancelBranch (σ : ℝ) : ℝ :=
  (2 * σ - akDensityEnv σ) / 3 - (121 / 756 : ℝ) * σ ^ 2

/-- Second branch of `prioSaving`: closed-form parabolic lower bound from the rational quadratic
`Q_R(τ, ℓ) = (-13 + 138 * τ + 575 * ℓ - 371 * τ²) / 2000` and non-edge codegree deficit on
intermediate values of `σ`. -/
noncomputable def reedBarrierBranch (σ : ℝ) : ℝ :=
  (1281 / 2000 : ℝ) * σ - (371 / 4000 : ℝ) * σ ^ 2 -
    (3311 / 12000 : ℝ) * akDensityEnv σ - (19321 / 53424000 : ℝ) * (1 - σ)

/-- Third branch of `prioSaving`: Cauchy–Schwarz cherry boost over `hjkSaving σ` via
`F(τ, ℓ) ≥ (7 / 18) * ℓ²`, sustaining monotonicity and `σ / 2 - (1 / 3) * σ² ≤ prioSaving σ`
across `[1 / 2, 1]`. -/
noncomputable def hjkPlusBranch (σ : ℝ) : ℝ :=
  hjkSaving σ + (7 / 144 : ℝ) * (max 0 (σ - 2 * akDensityEnv σ + σ ^ ((3 : ℝ) / 2))) ^ 2

/-- Explicit closed-form local-sparsity chromatic saving function `prioSaving σ` achieved by
priority independent-set sampling (`PrioritySampler.lean`). -/
noncomputable def prioSaving (σ : ℝ) : ℝ :=
  max (cherryCancelBranch σ) (max (reedBarrierBranch σ) (hjkPlusBranch σ))

lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  have h32 : ((3 : ℝ) / 2) = (1 : ℝ) / 2 + 1 := by norm_num
  rw [h32, Real.rpow_add_one' hx (by norm_num), Real.sqrt_eq_rpow, mul_comm]

private lemma sq_le_sq_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 2 ≤ y ^ 2 := by
  have hy : 0 ≤ y := le_trans hx hxy
  calc
    x ^ 2 = x * x := by ring
    _ ≤ y * y := mul_le_mul hxy hxy hx hy
    _ = y ^ 2 := by ring

private lemma cube_le_cube_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ 3 ≤ y ^ 3 := by
  have h2 : x ^ 2 ≤ y ^ 2 := sq_le_sq_of_nonneg hx hxy
  calc
    x ^ 3 = x ^ 2 * x := by ring
    _ ≤ y ^ 2 * y := mul_le_mul h2 hxy hx (sq_nonneg y)
    _ = y ^ 3 := by ring

private lemma le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hnot
  have hgt : y < x := lt_of_not_ge hnot
  have hpos : 0 < (x - y) * (x + y) := mul_pos (sub_pos.mpr hgt) (by linarith)
  have heq : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
  linarith

/-- On `[0, 1/2]`, `akDensityEnv σ = 2 * σ - 1 + (1 - σ)^(3/2)`. -/
lemma akDensityEnv_eq_compl_of_le_half {σ : ℝ} (h0 : 0 ≤ σ) (hhalf : σ ≤ 1 / 2) :
    akDensityEnv σ = 2 * σ - 1 + (1 - σ) ^ ((3 : ℝ) / 2) := by
  unfold akDensityEnv
  apply max_eq_right
  have h1m : 0 ≤ 1 - σ := by linarith
  rw [rpow_three_halves_eq_mul_sqrt h0, rpow_three_halves_eq_mul_sqrt h1m]
  set a : ℝ := Real.sqrt (1 - σ)
  set b : ℝ := Real.sqrt σ
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = 1 - σ := Real.sq_sqrt h1m
  have hb2 : b ^ 2 = σ := Real.sq_sqrt h0
  have hab_sum : a ^ 2 + b ^ 2 = 1 := by linarith
  have hba : b ≤ a := le_of_sq_le_sq_nonneg ha0 (by linarith)
  have hprod : a + b ≤ a ^ 2 + a * b + b ^ 2 := by
    by_contra hnot
    have hgt : a ^ 2 + a * b + b ^ 2 < a + b := lt_of_not_ge hnot
    have hnn : 0 ≤ a ^ 2 + a * b + b ^ 2 := by positivity
    have hsq : (a ^ 2 + a * b + b ^ 2) ^ 2 < (a + b) ^ 2 := by nlinarith
    have hid : (a + b) ^ 2 - (a ^ 2 + a * b + b ^ 2) ^ 2 = -(a ^ 2 * b ^ 2) := by
      calc
        (a + b) ^ 2 - (a ^ 2 + a * b + b ^ 2) ^ 2
            = (a ^ 2 + b ^ 2) * (a + b) ^ 2 - (a ^ 2 + a * b + b ^ 2) ^ 2 := by
              rw [hab_sum, one_mul]
        _ = -(a ^ 2 * b ^ 2) := by ring
    have : 0 ≤ a ^ 2 * b ^ 2 := by positivity
    linarith
  have hfac : (2 * σ - 1 + (1 - σ) * a) - σ * b =
      (a - b) * ((a ^ 2 + a * b + b ^ 2) - (a + b)) := by
    have hσb : σ = b ^ 2 := hb2.symm
    have h1ma : 1 - b ^ 2 = a ^ 2 := by linarith
    rw [hσb, h1ma]
    have h1 : 2 * b ^ 2 - 1 = b ^ 2 - a ^ 2 := by linarith
    rw [h1]
    ring
  have hnn : 0 ≤ (a - b) * ((a ^ 2 + a * b + b ^ 2) - (a + b)) :=
    mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr hprod)
  linarith

/-- On `[1/2, 1]`, `akDensityEnv σ = σ^(3/2)`. -/
lemma akDensityEnv_eq_rpow_of_half_le {σ : ℝ} (hhalf : 1 / 2 ≤ σ) (h1 : σ ≤ 1) :
    akDensityEnv σ = σ ^ ((3 : ℝ) / 2) := by
  have hsymm := akDensityEnv_eq_compl_of_le_half (σ := 1 - σ) (by linarith) (by linarith)
  unfold akDensityEnv at hsymm ⊢
  have hsub : 1 - (1 - σ) = σ := by ring
  rw [hsub] at hsymm
  have hle : (1 - σ) ^ ((3 : ℝ) / 2) ≤ 2 * (1 - σ) - 1 + σ ^ ((3 : ℝ) / 2) := by
    have := le_max_left ((1 - σ) ^ ((3 : ℝ) / 2)) (2 * (1 - σ) - 1 + σ ^ ((3 : ℝ) / 2))
    rwa [hsymm] at this
  exact max_eq_left (by linarith)

/-- Difference bound `0 ≤ y^(3/2) - x^(3/2) ≤ (3 / 2) * (y - x)` for `0 ≤ x ≤ y ≤ 1`. -/
private lemma rpow_three_halves_sub_bounds {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    0 ≤ y ^ ((3 : ℝ) / 2) - x ^ ((3 : ℝ) / 2) ∧
    y ^ ((3 : ℝ) / 2) - x ^ ((3 : ℝ) / 2) ≤ (3 / 2 : ℝ) * (y - x) := by
  have hy0 : 0 ≤ y := le_trans hx hxy
  rw [rpow_three_halves_eq_mul_sqrt hx, rpow_three_halves_eq_mul_sqrt hy0]
  set sx : ℝ := Real.sqrt x
  set sy : ℝ := Real.sqrt y
  have hsx0 : 0 ≤ sx := Real.sqrt_nonneg x
  have hsy0 : 0 ≤ sy := Real.sqrt_nonneg y
  have hsxy : sx ≤ sy := Real.sqrt_le_sqrt hxy
  have hsy1 : sy ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hy
  have hsx1 : sx ≤ 1 := le_trans hsxy hsy1
  have hx_eq : x = sx ^ 2 := (Real.sq_sqrt hx).symm
  have hy_eq : y = sy ^ 2 := (Real.sq_sqrt hy0).symm
  rw [hx_eq, hy_eq]
  have hdiff1 : sy ^ 2 * sy - sx ^ 2 * sx = (sy - sx) * (sy ^ 2 + sy * sx + sx ^ 2) := by ring
  have hdiff2 : (3 / 2 : ℝ) * (sy ^ 2 - sx ^ 2) - (sy ^ 2 * sy - sx ^ 2 * sx) =
      (sy - sx) * ((sy * (3 / 2 - sy)) + (sx * (3 / 2 - sx)) - sy * sx + 0) := by ring
  -- Clean factor bound: `sy² + sy * sx + sx² ≤ (3 / 2) * (sy + sx)` since `sy, sx ∈ [0, 1]`:
  have hquad_le : sy ^ 2 + sy * sx + sx ^ 2 ≤ (3 / 2 : ℝ) * (sy + sx) := by
    have h1 : sy * (1 - sy) + sx * (1 - sx) + (sy + sx) * (1 - sy * sx) / 2 ≥ 0 := by
      have : sy * sx ≤ 1 := by nlinarith
      nlinarith
    -- Directly: `sy² ≤ sy`, `sx² ≤ sx`, and `sy * sx ≤ (sy + sx) / 2`!
    have ha : sy ^ 2 ≤ sy := by nlinarith
    have hb : sx ^ 2 ≤ sx := by nlinarith
    have hc : sy * sx ≤ (sy + sx) / 2 := by
      have : sy * sx ≤ sy * 1 := mul_le_mul_of_nonneg_left hsx1 hsy0
      have : sy * sx ≤ 1 * sx := mul_le_mul_of_nonneg_right hsy1 hsx0
      linarith
    linarith
  refine ⟨?_, ?_⟩
  · rw [hdiff1]
    exact mul_nonneg (sub_nonneg.mpr hsxy) (by positivity)
  · have hmul := mul_le_mul_of_nonneg_left hquad_le (sub_nonneg.mpr hsxy)
    have hrhs : (sy - sx) * ((3 / 2 : ℝ) * (sy + sx)) = (3 / 2 : ℝ) * (sy ^ 2 - sx ^ 2) := by
      ring
    linarith

/-- On `[0, 1]`, `akDensityEnv` is monotone non-decreasing and `(3 / 2)`-Lipschitz:
`0 ≤ akDensityEnv σ₂ - akDensityEnv σ₁ ≤ (3 / 2) * (σ₂ - σ₁)` for `0 ≤ σ₁ ≤ σ₂ ≤ 1`. -/
lemma akDensityEnv_sub_bounds {σ₁ σ₂ : ℝ}
    (h0 : 0 ≤ σ₁) (h12 : σ₁ ≤ σ₂) (h1 : σ₂ ≤ 1) :
    0 ≤ akDensityEnv σ₂ - akDensityEnv σ₁ ∧
    akDensityEnv σ₂ - akDensityEnv σ₁ ≤ (3 / 2 : ℝ) * (σ₂ - σ₁) := by
  have h_compl_diff :
      ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
        0 ≤ (2 * b - 1 + (1 - b) ^ ((3 : ℝ) / 2)) - (2 * a - 1 + (1 - a) ^ ((3 : ℝ) / 2)) ∧
        (2 * b - 1 + (1 - b) ^ ((3 : ℝ) / 2)) - (2 * a - 1 + (1 - a) ^ ((3 : ℝ) / 2)) ≤
          2 * (b - a) := by
    intro a b ha hab hb
    have ⟨hd0, hd1⟩ := rpow_three_halves_sub_bounds (x := 1 - b) (y := 1 - a)
      (by linarith) (by linarith) (by linarith)
    exact ⟨by linarith, by linarith⟩
  -- Further, on `[0, 1/2]`, `√(1 - a) ≥ 1/√2 ≥ 1/3`, so `(1 - a)^(3/2) - (1 - b)^(3/2) ≥ (1/2)*(b - a)`,
  -- making the complement branch `(3/2)`-Lipschitz on `[0, 1/2]`!
  have h_compl_lip_half :
      ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 / 2 →
        (2 * b - 1 + (1 - b) ^ ((3 : ℝ) / 2)) - (2 * a - 1 + (1 - a) ^ ((3 : ℝ) / 2)) ≤
          (3 / 2 : ℝ) * (b - a) := by
    intro a b _ha hab hb
    have h1mb : 0 ≤ 1 - b := by linarith
    have h1ma : 0 ≤ 1 - a := by linarith
    rw [rpow_three_halves_eq_mul_sqrt h1mb, rpow_three_halves_eq_mul_sqrt h1ma]
    set sb : ℝ := Real.sqrt (1 - b)
    set sa : ℝ := Real.sqrt (1 - a)
    have hsb_ge : (1 / 2 : ℝ) ≤ sb := by
      have h_quarter : (1 / 2 : ℝ) ^ 2 ≤ 1 - b := by linarith
      exact le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt h1mb])
    have hsa_ge : (1 / 2 : ℝ) ≤ sa := le_trans hsb_ge (Real.sqrt_le_sqrt (by linarith))
    have hba_eq : b - a = sa ^ 2 - sb ^ 2 := by
      rw [Real.sq_sqrt h1ma, Real.sq_sqrt h1mb]; ring
    have hdiff_c : (1 - a) * sa - (1 - b) * sb = (sa - sb) * (sa ^ 2 + sa * sb + sb ^ 2) := by
      have ha_s : 1 - a = sa ^ 2 := (Real.sq_sqrt h1ma).symm
      have hb_s : 1 - b = sb ^ 2 := (Real.sq_sqrt h1mb).symm
      rw [ha_s, hb_s]; ring
    have hquad_ge : (1 / 2 : ℝ) * (sa + sb) ≤ sa ^ 2 + sa * sb + sb ^ 2 := by
      nlinarith
    have hsa_sb : 0 ≤ sa - sb := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hquad_ge hsa_sb
    have hlhs : (sa - sb) * ((1 / 2 : ℝ) * (sa + sb)) = (1 / 2 : ℝ) * (b - a) := by
      rw [hba_eq]; ring
    linarith
  rcases le_total σ₂ (1 / 2) with h2_half | h2_half
  · rw [akDensityEnv_eq_compl_of_le_half h0 (le_trans h12 h2_half),
      akDensityEnv_eq_compl_of_le_half (le_trans h0 h12) h2_half]
    exact ⟨(h_compl_diff h0 h12 (by linarith)).1, h_compl_lip_half h0 h12 h2_half⟩
  · rcases le_total (1 / 2) σ₁ with h1_half | h1_half
    · rw [akDensityEnv_eq_rpow_of_half_le h1_half (le_trans h12 h1),
        akDensityEnv_eq_rpow_of_half_le h2_half h1]
      exact rpow_three_halves_sub_bounds h0 h12 h1
    · -- Split at `1 / 2`: `σ₁ ≤ 1 / 2 ≤ σ₂`:
      have h_at_half : akDensityEnv (1 / 2) = (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) :=
        akDensityEnv_eq_rpow_of_half_le (le_refl _) (by norm_num)
      have h_at_half_c : akDensityEnv (1 / 2) =
          2 * (1 / 2 : ℝ) - 1 + (1 - (1 / 2 : ℝ)) ^ ((3 : ℝ) / 2) :=
        akDensityEnv_eq_compl_of_le_half (by norm_num) (le_refl _)
      have h_left_0 := (h_compl_diff h0 h1_half (by norm_num)).1
      have h_left_1 := h_compl_lip_half h0 h1_half (le_refl _)
      have ⟨h_right_0, h_right_1⟩ :=
        rpow_three_halves_sub_bounds (x := 1 / 2) (y := σ₂) (by norm_num) h2_half h1
      rw [akDensityEnv_eq_compl_of_le_half h0 h1_half, akDensityEnv_eq_rpow_of_half_le h2_half h1]
      rw [← h_at_half_c] at h_left_0 h_left_1
      rw [← h_at_half] at h_right_0 h_right_1
      exact ⟨by linarith, by linarith⟩

/-- For all `σ ∈ [0, 1]`, `0 ≤ prioSaving σ ≤ σ / 2`. -/
theorem prioSaving_bounds {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    0 ≤ prioSaving σ ∧ prioSaving σ ≤ σ / 2 := by
  have h_hjk_nn : 0 ≤ hjkSaving σ := by
    unfold hjkSaving
    rw [rpow_three_halves_eq_mul_sqrt h0]
    have hs1 : Real.sqrt σ ≤ 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt h1
    have : σ * Real.sqrt σ ≤ σ * 1 := mul_le_mul_of_nonneg_left hs1 h0
    linarith
  have h_b3_ge_hjk : hjkSaving σ ≤ hjkPlusBranch σ := by
    unfold hjkPlusBranch
    have : 0 ≤ (7 / 144 : ℝ) * (max 0 (σ - 2 * akDensityEnv σ + σ ^ ((3 : ℝ) / 2))) ^ 2 := by
      positivity
    linarith
  refine ⟨le_trans h_hjk_nn (le_trans h_b3_ge_hjk (le_trans (le_max_right _ _) (le_max_right _ _))), ?_⟩
  have h_ak_compl : 2 * σ - 1 + (1 - σ) ^ ((3 : ℝ) / 2) ≤ akDensityEnv σ := le_max_right _ _
  have h_ak_rpow : σ ^ ((3 : ℝ) / 2) ≤ akDensityEnv σ := le_max_left _ _
  have h1m : 0 ≤ 1 - σ := by linarith
  set u : ℝ := Real.sqrt (1 - σ)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu2 : u ^ 2 = 1 - σ := Real.sq_sqrt h1m
  have h1m_rpow : (1 - σ) ^ ((3 : ℝ) / 2) = u ^ 3 := by
    rw [rpow_three_halves_eq_mul_sqrt h1m]
    calc (1 - σ) * u = u ^ 2 * u := by rw [hu2]
      _ = u ^ 3 := by ring
  apply max_le
  · -- Branch 1 (`cherryCancelBranch σ ≤ σ / 2`):
    unfold cherryCancelBranch
    have h_c1 : (2 * σ - akDensityEnv σ) / 3 ≤ (1 - u ^ 3) / 3 := by
      linarith [h_ak_compl, h1m_rpow]
    have h_u_ident : (1 - u ^ 2) / 2 - (1 - u ^ 3) / 3 = (1 - u) ^ 2 * (2 * u + 1) / 6 := by ring
    have h_u_nn : 0 ≤ (1 - u) ^ 2 * (2 * u + 1) / 6 := by positivity
    have hσ_u : σ = 1 - u ^ 2 := by linarith
    have : 0 ≤ (121 / 756 : ℝ) * σ ^ 2 := by positivity
    linarith
  · apply max_le
    · -- Branch 2 (`reedBarrierBranch σ ≤ σ / 2`):
      unfold reedBarrierBranch
      have hb2_le :
          (1281 / 2000 : ℝ) * σ - (371 / 4000 : ℝ) * σ ^ 2 -
            (3311 / 12000 : ℝ) * akDensityEnv σ - (19321 / 53424000 : ℝ) * (1 - σ) ≤
          (1281 / 2000 : ℝ) * σ - (371 / 4000 : ℝ) * σ ^ 2 -
            (3311 / 12000 : ℝ) * (2 * σ - 1 + u ^ 3) - (19321 / 53424000 : ℝ) * (1 - σ) := by
        linarith [h_ak_compl, h1m_rpow]
      set v : ℝ := 1 - u
      have hv0 : 0 ≤ v := sub_nonneg.mpr hu1
      have hσ_u : σ = 1 - u ^ 2 := by linarith
      have hsos_id :
          (53424000 : ℝ) * (σ / 2 -
            ((1281 / 2000 : ℝ) * σ - (371 / 4000 : ℝ) * σ ^ 2 -
              (3311 / 12000 : ℝ) * (2 * σ - 1 + u ^ 3) - (19321 / 53424000 : ℝ) * (1 - σ))) =
          (2000 * v - 78) ^ 2 + 1786 * v + 13237 +
            v ^ 2 * (4955076 * u ^ 2 + 24650724 * u + 8480469) := by
        rw [hσ_u]
        unfold v
        ring
      have hsos_pos : 0 ≤ (2000 * v - 78) ^ 2 + 1786 * v + 13237 +
          v ^ 2 * (4955076 * u ^ 2 + 24650724 * u + 8480469) := by positivity
      linarith
    · -- Branch 3 (`hjkPlusBranch σ ≤ σ / 2`):
      unfold hjkPlusBranch hjkSaving
      set g : ℝ := max 0 (σ - 2 * akDensityEnv σ + σ ^ ((3 : ℝ) / 2))
      have hg0 : 0 ≤ g := le_max_left _ _
      have hg_le_σ : g ≤ σ := by
        unfold g
        apply max_le h0
        have hrpow_nn : 0 ≤ σ ^ ((3 : ℝ) / 2) := Real.rpow_nonneg h0 _
        linarith [h_ak_rpow]
      have hg_sq : g ^ 2 ≤ σ ^ 2 := sq_le_sq_of_nonneg hg0 hg_le_σ
      have hσ_sq_le_rpow : σ ^ 2 ≤ σ ^ ((3 : ℝ) / 2) := by
        rw [rpow_three_halves_eq_mul_sqrt h0]
        set s : ℝ := Real.sqrt σ
        have hs0 : 0 ≤ s := Real.sqrt_nonneg σ
        have hs1 : s ≤ 1 := by
          rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
          exact Real.sqrt_le_sqrt h1
        have hσs : σ = s ^ 2 := (Real.sq_sqrt h0).symm
        rw [hσs]
        have : s ^ 3 * (1 - s) ≥ 0 := mul_nonneg (pow_nonneg hs0 3) (sub_nonneg.mpr hs1)
        linarith [show (s ^ 2) ^ 2 = s ^ 4 by ring, show s ^ 2 * s = s ^ 3 by ring,
          show s ^ 3 - s ^ 4 = s ^ 3 * (1 - s) by ring]
      have hrpow_nn : 0 ≤ σ ^ ((3 : ℝ) / 2) := Real.rpow_nonneg h0 _
      linarith

/-- Global quadratic lower bound `σ / 2 - (1 / 3) * σ² ≤ prioSaving σ` across `[0, 1]`,
improving the small-`σ` second-order error from `O(σ^(3/2))` in `hjkSaving σ = σ / 2 - σ^(3/2) / 6`
to `O(σ²)`. -/
theorem prioSaving_ge_half_sub_quadratic {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    σ / 2 - (1 / 3 : ℝ) * σ ^ 2 ≤ prioSaving σ := by
  rcases le_total σ (1 / 2) with hhalf | hhalf
  · refine le_trans ?_ (le_max_left _ _)
    unfold cherryCancelBranch
    rw [akDensityEnv_eq_compl_of_le_half h0 hhalf]
    have h1m : 0 ≤ 1 - σ := by linarith
    rw [rpow_three_halves_eq_mul_sqrt h1m]
    set u : ℝ := Real.sqrt (1 - σ)
    have hσ_u : σ = 1 - u ^ 2 := by linarith [Real.sq_sqrt h1m]
    have hfac :
        (2 * σ - (2 * σ - 1 + (1 - σ) * u)) / 3 - (σ / 2 - (1 / 6 : ℝ) * σ ^ 2) =
          u ^ 2 * (1 - u) ^ 2 / 6 := by
      rw [hσ_u]; ring
    have hfac_nn : 0 ≤ u ^ 2 * (1 - u) ^ 2 / 6 := by positivity
    have h_quad : (1 / 6 + 121 / 756 : ℝ) * σ ^ 2 ≤ (1 / 3 : ℝ) * σ ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg σ)
    linarith
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
    unfold hjkPlusBranch hjkSaving
    set P : ℝ := (7 / 144 : ℝ) * (max 0 (σ - 2 * akDensityEnv σ + σ ^ ((3 : ℝ) / 2))) ^ 2
    have hplus : 0 ≤ P := by unfold P; positivity
    rw [rpow_three_halves_eq_mul_sqrt h0]
    have hs_ge : (1 / 2 : ℝ) ≤ Real.sqrt σ := by
      have : (1 / 2 : ℝ) ^ 2 ≤ σ := by linarith
      exact le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt h0])
    have hmul : (1 / 2 : ℝ) * σ ^ 2 ≤ (σ * Real.sqrt σ) * Real.sqrt σ := by
      rw [show (σ * Real.sqrt σ) * Real.sqrt σ = σ * (Real.sqrt σ) ^ 2 by ring, Real.sq_sqrt h0]
      nlinarith
    -- Directly: `1 / 2 ≤ √σ → σ * √σ ≤ 2 * σ² → (σ * √σ) / 6 ≤ (1 / 3) * σ²`!
    have h_rpow_le : σ * Real.sqrt σ ≤ 2 * σ ^ 2 := by
      have h1 : (1 / 2 : ℝ) * (σ * Real.sqrt σ) ≤ Real.sqrt σ * (σ * Real.sqrt σ) :=
        mul_le_mul_of_nonneg_right hs_ge (mul_nonneg h0 (Real.sqrt_nonneg σ))
      have h2 : Real.sqrt σ * (σ * Real.sqrt σ) = σ ^ 2 := by
        calc Real.sqrt σ * (σ * Real.sqrt σ) = σ * (Real.sqrt σ) ^ 2 := by ring
          _ = σ ^ 2 := by rw [Real.sq_sqrt h0]; ring
      linarith
    linarith

/-- Monotonicity of `prioSaving` on `[0, 1]`: for `0 ≤ σ₁ ≤ σ₂ ≤ 1`,
`prioSaving σ₁ ≤ prioSaving σ₂`. -/
theorem prioSaving_mono {σ₁ σ₂ : ℝ}
    (h0 : 0 ≤ σ₁) (h12 : σ₁ ≤ σ₂) (h1 : σ₂ ≤ 1) :
    prioSaving σ₁ ≤ prioSaving σ₂ := by
  have ⟨hak0, hak1⟩ := akDensityEnv_sub_bounds h0 h12 h1
  -- Step 1: `reedBarrierBranch σ₁ ≤ reedBarrierBranch σ₂`:
  have hb2_mono : reedBarrierBranch σ₁ ≤ reedBarrierBranch σ₂ := by
    unfold reedBarrierBranch
    have hsq_diff : σ₂ ^ 2 - σ₁ ^ 2 ≤ 2 * (σ₂ - σ₁) := by
      have hid : σ₂ ^ 2 - σ₁ ^ 2 = (σ₂ - σ₁) * (σ₂ + σ₁) := by ring
      have hsum2 : σ₂ + σ₁ ≤ 2 := by linarith
      have hm := mul_le_mul_of_nonneg_left hsum2 (sub_nonneg.mpr h12)
      linarith
    linarith
  -- Step 2: `hjkPlusBranch σ₁ ≤ hjkPlusBranch σ₂`:
  have hb3_mono : hjkPlusBranch σ₁ ≤ hjkPlusBranch σ₂ := by
    unfold hjkPlusBranch hjkSaving
    have ⟨hr0, hr1⟩ := rpow_three_halves_sub_bounds h0 h12 h1
    have hhjk_inc : (1 / 4 : ℝ) * (σ₂ - σ₁) ≤
        (σ₂ / 2 - σ₂ ^ ((3 : ℝ) / 2) / 6) - (σ₁ / 2 - σ₁ ^ ((3 : ℝ) / 2) / 6) := by
      linarith
    set g₁ : ℝ := max 0 (σ₁ - 2 * akDensityEnv σ₁ + σ₁ ^ ((3 : ℝ) / 2))
    set g₂ : ℝ := max 0 (σ₂ - 2 * akDensityEnv σ₂ + σ₂ ^ ((3 : ℝ) / 2))
    have hg₁_nn : 0 ≤ g₁ := le_max_left _ _
    have hg₂_nn : 0 ≤ g₂ := le_max_left _ _
    have hg_quarter : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
        max 0 (s - 2 * akDensityEnv s + s ^ ((3 : ℝ) / 2)) ≤ 1 / 4 := by
      intro s hs0 hs1
      apply max_le (by norm_num)
      have hak_s : s ^ ((3 : ℝ) / 2) ≤ akDensityEnv s := le_max_left _ _
      rw [rpow_three_halves_eq_mul_sqrt hs0] at hak_s ⊢
      set r : ℝ := Real.sqrt s
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg s
      have hs_r : s = r ^ 2 := (Real.sq_sqrt hs0).symm
      have hr_le1 : r ≤ 1 := by
        rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
        exact Real.sqrt_le_sqrt hs1
      have h_amgm : s - s * r ≤ 1 / 4 := by
        rw [hs_r]
        have h1 : r ^ 2 * (1 - r) ≤ r * (1 - r) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.mpr hr_le1)
        have h2 : r * (1 - r) = 1 / 4 - (r - 1 / 2) ^ 2 := by ring
        linarith [sq_nonneg (r - 1 / 2)]
      have hsr_nn : 0 ≤ s * r := by positivity
      linarith
    have hg₁_le : g₁ ≤ 1 / 4 := hg_quarter h0 (le_trans h12 h1)
    have hg₂_le : g₂ ≤ 1 / 4 := hg_quarter (le_trans h0 h12) h1
    have hg_diff : g₁ - g₂ ≤ 2 * (σ₂ - σ₁) := by
      rw [sub_le_iff_le_add]
      unfold g₁
      apply max_le
      · linarith [hg₂_nn]
      · have h2_ge : σ₂ - 2 * akDensityEnv σ₂ + σ₂ ^ ((3 : ℝ) / 2) ≤ g₂ := le_max_right _ _
        linarith
    have hsq_sub : g₁ ^ 2 - g₂ ^ 2 ≤ (σ₂ - σ₁) := by
      rcases le_or_gt g₁ g₂ with hle | hgt
      · have : g₁ ^ 2 ≤ g₂ ^ 2 := sq_le_sq_of_nonneg hg₁_nn hle
        linarith
      · calc
          g₁ ^ 2 - g₂ ^ 2 = (g₁ - g₂) * (g₁ + g₂) := by ring
          _ ≤ (2 * (σ₂ - σ₁)) * (1 / 2) :=
              mul_le_mul hg_diff (by linarith) (by positivity) (by linarith)
          _ = σ₂ - σ₁ := by ring
    linarith
  -- Step 3: `cherryCancelBranch` monotonicity on `[0, 1/2]` and domination by `hjkPlusBranch` on `[1/2, 1]`:
  have hb1_dom_half : ∀ {s : ℝ}, 1 / 2 ≤ s → s ≤ 1 → cherryCancelBranch s ≤ hjkPlusBranch s := by
    intro s hs_half hs1
    have hs0 : 0 ≤ s := by linarith
    have h_b3_ge : hjkSaving s ≤ hjkPlusBranch s := by
      unfold hjkPlusBranch
      have : 0 ≤ (7 / 144 : ℝ) * (max 0 (s - 2 * akDensityEnv s + s ^ ((3 : ℝ) / 2))) ^ 2 := by
        positivity
      linarith
    refine le_trans ?_ h_b3_ge
    unfold cherryCancelBranch hjkSaving
    rw [akDensityEnv_eq_rpow_of_half_le hs_half hs1, rpow_three_halves_eq_mul_sqrt hs0]
    have hrs_ge : (7 / 10 : ℝ) ≤ Real.sqrt s := by
      have : (7 / 10 : ℝ) ^ 2 ≤ s := by linarith
      exact le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt hs0])
    have hmul : (7 / 10 : ℝ) * s ≤ s * Real.sqrt s := by
      have := mul_le_mul_of_nonneg_left hrs_ge hs0
      linarith
    nlinarith
  have hb1_mono_half : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 / 2 →
      cherryCancelBranch a ≤ cherryCancelBranch b := by
    intro a b ha hab hb
    unfold cherryCancelBranch
    rw [akDensityEnv_eq_compl_of_le_half ha (le_trans hab hb),
      akDensityEnv_eq_compl_of_le_half (le_trans ha hab) hb]
    have h1mb : 0 ≤ 1 - b := by linarith
    have h1ma : 0 ≤ 1 - a := by linarith
    rw [rpow_three_halves_eq_mul_sqrt h1mb, rpow_three_halves_eq_mul_sqrt h1ma]
    set sb : ℝ := Real.sqrt (1 - b)
    set sa : ℝ := Real.sqrt (1 - a)
    have hsb_ge : (7 / 10 : ℝ) ≤ sb := by
      have : (7 / 10 : ℝ) ^ 2 ≤ 1 - b := by linarith
      exact le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt h1mb])
    have hsa_ge : (7 / 10 : ℝ) ≤ sa := le_trans hsb_ge (Real.sqrt_le_sqrt (by linarith))
    have hba_eq : b - a = sa ^ 2 - sb ^ 2 := by
      rw [Real.sq_sqrt h1ma, Real.sq_sqrt h1mb]; ring
    have hdiff_c : (1 - a) * sa - (1 - b) * sb = (sa - sb) * (sa ^ 2 + sa * sb + sb ^ 2) := by
      have ha_s : 1 - a = sa ^ 2 := (Real.sq_sqrt h1ma).symm
      have hb_s : 1 - b = sb ^ 2 := (Real.sq_sqrt h1mb).symm
      rw [ha_s, hb_s]; ring
    have hquad_ge : (21 / 20 : ℝ) * (sa + sb) ≤ sa ^ 2 + sa * sb + sb ^ 2 := by nlinarith
    have hsa_sb : 0 ≤ sa - sb := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hquad_ge hsa_sb
    have hlhs : (sa - sb) * ((21 / 20 : ℝ) * (sa + sb)) = (21 / 20 : ℝ) * (b - a) := by
      rw [hba_eq]; ring
    have hsq_ab : b ^ 2 - a ^ 2 ≤ b - a := by
      have : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
      rw [this]
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith : b + a ≤ 1) (sub_nonneg.mpr hab))
        (by linarith)
    linarith
  -- Combine all three branches:
  unfold prioSaving
  apply max_le
  · rcases le_total (1 / 2) σ₁ with h1_half | h1_half
    · exact le_trans (hb1_dom_half h1_half (le_trans h12 h1))
        (le_trans hb3_mono (le_trans (le_max_right _ _) (le_max_right _ _)))
    · rcases le_total σ₂ (1 / 2) with h2_half | h2_half
      · exact le_trans (hb1_mono_half h0 h12 h2_half) (le_max_left _ _)
      · have hstep1 : cherryCancelBranch σ₁ ≤ cherryCancelBranch (1 / 2) :=
          hb1_mono_half h0 h1_half (le_refl _)
        have hstep2 : cherryCancelBranch (1 / 2) ≤ hjkPlusBranch (1 / 2) :=
          hb1_dom_half (le_refl _) (by norm_num)
        -- Use `hjkPlusBranch (1/2) ≤ hjkPlusBranch σ₂` via `hb3_mono` logic? Let's recurse or note `prioSaving` at `1/2`:
        -- Simpler: check `cherryCancelBranch (1/2) ≤ hjkSaving σ₂ ≤ hjkPlusBranch σ₂` directly!
        have hb1_half_le_hjk : cherryCancelBranch (1 / 2) ≤ hjkSaving σ₂ := by
          have hb1_h := hb1_dom_half (s := 1 / 2) (le_refl _) (by norm_num)
          -- Directly bound `cherryCancelBranch (1/2) ≤ hjkSaving (1/2) ≤ hjkSaving σ₂`:
          unfold cherryCancelBranch hjkSaving
          rw [akDensityEnv_eq_rpow_of_half_le (le_refl (1 / 2 : ℝ)) (by norm_num)]
          have ⟨hr0, hr1⟩ := rpow_three_halves_sub_bounds (x := 1 / 2) (y := σ₂)
            (by norm_num) h2_half h1
          have hhjk_step : (1 / 2 : ℝ) / 2 - (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) / 6 ≤
              σ₂ / 2 - σ₂ ^ ((3 : ℝ) / 2) / 6 := by linarith
          refine le_trans ?_ hhjk_step
          rw [rpow_three_halves_eq_mul_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hrs_ge : (7 / 10 : ℝ) ≤ Real.sqrt (1 / 2) := by
            have : (7 / 10 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) := by norm_num
            exact le_of_sq_le_sq_nonneg (Real.sqrt_nonneg _)
              (by rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)])
          linarith
        have h_hjk_le_b3 : hjkSaving σ₂ ≤ hjkPlusBranch σ₂ := by
          unfold hjkPlusBranch
          have : 0 ≤ (7 / 144 : ℝ) * (max 0 (σ₂ - 2 * akDensityEnv σ₂ + σ₂ ^ ((3 : ℝ) / 2))) ^ 2 := by
            positivity
          linarith
        exact le_trans hstep1
          (le_trans hb1_half_le_hjk (le_trans h_hjk_le_b3
            (le_trans (le_max_right _ _) (le_max_right _ _))))
  · apply max_le
    · exact le_trans hb2_mono (le_trans (le_max_left _ _) (le_max_right _ _))
    · exact le_trans hb3_mono (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Uniform `1`-Lipschitz continuity of `prioSaving` on `[0, 1]`:
for `0 ≤ σ₁ ≤ 1` and `0 ≤ σ₂ ≤ 1`, `|prioSaving σ₁ - prioSaving σ₂| ≤ |σ₁ - σ₂|`. -/
theorem prioSaving_lipschitz {σ₁ σ₂ : ℝ}
    (h1_lo : 0 ≤ σ₁) (h1_hi : σ₁ ≤ 1) (h2_lo : 0 ≤ σ₂) (h2_hi : σ₂ ≤ 1) :
    |prioSaving σ₁ - prioSaving σ₂| ≤ |σ₁ - σ₂| := by
  suffices hord : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      prioSaving b - prioSaving a ≤ b - a by
    rcases le_total σ₁ σ₂ with hle | hge
    · rw [abs_of_nonpos (sub_nonpos.mpr (prioSaving_mono h1_lo hle h2_hi)),
        abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [hord h1_lo hle h2_hi]
    · rw [abs_of_nonneg (sub_nonneg.mpr (prioSaving_mono h2_lo hge h1_hi)),
        abs_of_nonneg (sub_nonneg.mpr hge)]
      exact hord h2_lo hge h1_hi
  intro a b ha hab hb
  have ⟨hak0, hak1⟩ := akDensityEnv_sub_bounds ha hab hb
  have ⟨hr0, hr1⟩ := rpow_three_halves_sub_bounds ha hab hb
  have hsq_nn : 0 ≤ b ^ 2 - a ^ 2 := by
    have : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by ring
    rw [this]; exact mul_nonneg (sub_nonneg.mpr hab) (by linarith)
  -- Check each branch `f b - f a ≤ b - a`:
  have hb1_lip : cherryCancelBranch b - cherryCancelBranch a ≤ b - a := by
    unfold cherryCancelBranch; linarith
  have hb2_lip : reedBarrierBranch b - reedBarrierBranch a ≤ b - a := by
    unfold reedBarrierBranch; linarith
  have hb3_lip : hjkPlusBranch b - hjkPlusBranch a ≤ b - a := by
    unfold hjkPlusBranch hjkSaving
    set g₁ : ℝ := max 0 (a - 2 * akDensityEnv a + a ^ ((3 : ℝ) / 2))
    set g₂ : ℝ := max 0 (b - 2 * akDensityEnv b + b ^ ((3 : ℝ) / 2))
    have hg₁_nn : 0 ≤ g₁ := le_max_left _ _
    have hg₂_nn : 0 ≤ g₂ := le_max_left _ _
    have hg_le1 : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
        max 0 (s - 2 * akDensityEnv s + s ^ ((3 : ℝ) / 2)) ≤ 1 := by
      intro s hs0 hs1
      apply max_le (by norm_num)
      have hak_s : s ^ ((3 : ℝ) / 2) ≤ akDensityEnv s := le_max_left _ _
      have : 0 ≤ s ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hs0 _
      linarith
    have hg₁_1 : g₁ ≤ 1 := hg_le1 ha (le_trans hab hb)
    have hg₂_1 : g₂ ≤ 1 := hg_le1 (le_trans ha hab) hb
    have hg_diff2 : g₂ - g₁ ≤ (5 / 2 : ℝ) * (b - a) := by
      rw [sub_le_iff_le_add]
      unfold g₂
      apply max_le
      · linarith [hg₁_nn]
      · have h1_ge : a - 2 * akDensityEnv a + a ^ ((3 : ℝ) / 2) ≤ g₁ := le_max_right _ _
        linarith
    have hsq_sub2 : g₂ ^ 2 - g₁ ^ 2 ≤ 5 * (b - a) := by
      rcases le_or_gt g₂ g₁ with hle | hgt
      · have : g₂ ^ 2 ≤ g₁ ^ 2 := sq_le_sq_of_nonneg hg₂_nn hle
        linarith
      · calc
          g₂ ^ 2 - g₁ ^ 2 = (g₂ - g₁) * (g₂ + g₁) := by ring
          _ ≤ ((5 / 2 : ℝ) * (b - a)) * 2 :=
              mul_le_mul hg_diff2 (by linarith) (by positivity) (by positivity)
          _ = 5 * (b - a) := by ring
    linarith
  have h1 : cherryCancelBranch b ≤ prioSaving a + (b - a) := by
    have : cherryCancelBranch a ≤ prioSaving a := le_max_left _ _
    linarith
  have h2 : reedBarrierBranch b ≤ prioSaving a + (b - a) := by
    have : reedBarrierBranch a ≤ prioSaving a := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have h3 : hjkPlusBranch b ≤ prioSaving a + (b - a) := by
    have : hjkPlusBranch a ≤ prioSaving a := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  have hmax : prioSaving b ≤ prioSaving a + (b - a) := max_le h1 (max_le h2 h3)
  linarith

/-- `prioSaving 0 = 0`. -/
theorem prioSaving_zero : prioSaving 0 = 0 := by
  have hak0 : akDensityEnv 0 = 0 := by
    rw [akDensityEnv_eq_compl_of_le_half (le_refl 0) (by norm_num),
      rpow_three_halves_eq_mul_sqrt (by norm_num)]
    simp
  unfold prioSaving cherryCancelBranch reedBarrierBranch hjkPlusBranch hjkSaving
  rw [hak0, rpow_three_halves_eq_mul_sqrt (le_refl 0)]
  norm_num

/-- Refined small-`σ` Taylor lower bound on `[0, 1/2]`:
`σ / 2 - (431 / 1512) * σ² - (1 / 24) * σ³ ≤ prioSaving σ`, improving the small-`σ` second-order
error to `O(σ²)` as `σ → 0⁺` with quadratic coefficient `431 / 1512 < 2 / 7`. -/
theorem prioSaving_ge_half_sub_431_1512_sq_on_half {σ : ℝ}
    (h0 : 0 ≤ σ) (hhalf : σ ≤ 1 / 2) :
    σ / 2 - (431 / 1512 : ℝ) * σ ^ 2 - (1 / 24 : ℝ) * σ ^ 3 ≤ prioSaving σ := by
  refine le_trans ?_ (le_max_left _ _)
  unfold cherryCancelBranch
  rw [akDensityEnv_eq_compl_of_le_half h0 hhalf]
  have h1m : 0 ≤ 1 - σ := by linarith
  rw [rpow_three_halves_eq_mul_sqrt h1m]
  set u : ℝ := Real.sqrt (1 - σ)
  have hu2 : u ^ 2 = 1 - σ := Real.sq_sqrt h1m
  have hu1 : u ≤ 1 := le_of_sq_le_sq_nonneg (by norm_num) (by linarith)
  have h1mu : σ / 2 ≤ 1 - u := by
    have hfac : σ = (1 - u) * (1 + u) := by linarith
    have hle2 : (1 - u) * (1 + u) ≤ (1 - u) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hsq_1mu : (σ / 2) ^ 2 ≤ (1 - u) ^ 2 := sq_le_sq_of_nonneg (by linarith) h1mu
  have hmul_u2 : u ^ 2 * (σ / 2) ^ 2 ≤ u ^ 2 * (1 - u) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq_1mu (sq_nonneg u)
  have hid1 :
      (2 * σ - (2 * σ - 1 + (1 - σ) * u)) / 3 - (σ / 2 - (1 / 6 : ℝ) * σ ^ 2) =
        u ^ 2 * (1 - u) ^ 2 / 6 := by
    have hσ_u : σ = 1 - u ^ 2 := by linarith
    rw [hσ_u]; ring
  have hid2 : u ^ 2 * (σ / 2) ^ 2 / 6 = (1 / 24 : ℝ) * σ ^ 2 - (1 / 24 : ℝ) * σ ^ 3 := by
    rw [hu2]; ring
  linarith

end TruthMines.ReedLocalSparsity
