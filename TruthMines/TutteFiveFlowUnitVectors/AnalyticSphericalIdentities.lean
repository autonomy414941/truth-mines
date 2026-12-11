import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.TutteFiveFlowUnitVectors.Defs

/-!
# Analytic Spherical Identities and Universal Sign-Oscillation Laws on `S^2`

Establishes continuous/algebraic conservation laws and sign-oscillation obstructions holding for
*every* abelian-group-valued or integer-valued spherical flow map `q` on `S^2` (with zero
measurability or continuity assumptions):

1. **Orthogonal `45°`-Bisector Pair Rotation Invariance (`orthogonal_bisector_pair_sum_eq`)**:
   for every orthonormal frame `(u, v, w)` in `ℝ^3` and every `A`-valued spherical flow map `q`,
   `q((u + v)/√2) + q((u - v)/√2) = q((u + w)/√2) + q((u - w)/√2)`.
2. **Latitude Doubling Identity (`latitude_doubling_flow_eq`) & Dyadic Binary-Tree Sign-Balance Law
   (`dyadic_latitude_tree_sum_eq`, `dyadic_latitude_sign_balance_bounds`)**:
   decomposes every point at altitude `2t` (`|t| ≤ 1/2`) into two points at altitude `t`,
   telescoping `q(0, 0, 1)` into a `2^m`-point sum on the single latitude circle `z = 1 / 2^m` and
   forcing both positive and negative values to occupy at least `(2^m - (k - 1)) / k` of the `2^m`
   tree points on latitude `1 / 2^m` for *every* (even non-measurable) global integer `k`-flow.
3. **Low-`k` Global Spherical Flow Impossibilities (`not_hasGlobalSphereModFlow_two`,
   `not_hasGlobalSphereIntFlow_two`)**.
-/

set_option autoImplicit false

namespace TruthMines.TutteFiveFlowUnitVectors

open scoped BigOperators

/-- Standard Euclidean inner product on `Fin 3 → ℝ`. -/
def dotVec (x y : Fin 3 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Upper `45°` unit bisector `(x + y) / √2` of orthogonal unit vectors `x, y ∈ S^2`. -/
noncomputable def bisectPlus (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (x i + y i) / Real.sqrt 2

/-- Lower `45°` unit bisector `(x - y) / √2` of orthogonal unit vectors `x, y ∈ S^2`. -/
noncomputable def bisectMinus (x y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => (x i - y i) / Real.sqrt 2

lemma onUnitSphere_bisectPlus {x y : Fin 3 → ℝ}
    (hx : OnUnitSphere x) (hy : OnUnitSphere y) (hxy : dotVec x y = 0) :
    OnUnitSphere (bisectPlus x y) := by
  unfold OnUnitSphere bisectPlus dotVec at *
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, div_pow, div_pow, hs2]
  linarith

lemma onUnitSphere_bisectMinus {x y : Fin 3 → ℝ}
    (hx : OnUnitSphere x) (hy : OnUnitSphere y) (hxy : dotVec x y = 0) :
    OnUnitSphere (bisectMinus x y) := by
  unfold OnUnitSphere bisectMinus dotVec at *
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, div_pow, div_pow, hs2]
  linarith

/-- **Orthogonal `45°`-Bisector Pair Rotation Invariance**:
for every orthonormal frame `(u, v, w)` in `ℝ^3` and every `A`-valued global spherical flow map `q`,
the sum of `q` across the `45°` bisector pair `(u ± v)/√2` equals its sum across `(u ± w)/√2`. -/
theorem orthogonal_bisector_pair_sum_eq {A : Type} [AddCommGroup A]
    {q : (Fin 3 → ℝ) → A} (hq : IsGlobalSphereFlowMap q)
    {u v w : Fin 3 → ℝ}
    (hu : OnUnitSphere u) (hv : OnUnitSphere v) (hw : OnUnitSphere w)
    (huv : dotVec u v = 0) (huw : dotVec u w = 0) (hvw : dotVec v w = 0) :
    q (bisectPlus u v) + q (bisectMinus u v) =
    q (bisectPlus u w) + q (bisectMinus u w) := by
  have hwv : dotVec w v = 0 := by unfold dotVec at hvw ⊢; linarith
  have hs_uv_p := onUnitSphere_bisectPlus hu hv huv
  have hs_uv_m := onUnitSphere_bisectMinus hu hv huv
  have hs_uw_p := onUnitSphere_bisectPlus hu hw huw
  have hs_uw_m := onUnitSphere_bisectMinus hu hw huw
  have hs_wv_m := onUnitSphere_bisectMinus hw hv hwv
  have hsum1 : bisectPlus u v + (-bisectPlus u w) + bisectMinus w v = 0 := by
    funext i; fin_cases i <;> simp [bisectPlus, bisectMinus] <;> ring
  have hsum2 : bisectMinus u v + (-bisectMinus u w) + (-bisectMinus w v) = 0 := by
    funext i; fin_cases i <;> simp [bisectMinus] <;> ring
  have htr1 := hq.map_triple
    (bisectPlus u v) trivial (-bisectPlus u w) trivial (bisectMinus w v) trivial
    hs_uv_p (onUnitSphere_neg hs_uw_p) hs_wv_m hsum1
  have htr2 := hq.map_triple
    (bisectMinus u v) trivial (-bisectMinus u w) trivial (-bisectMinus w v) trivial
    hs_uv_m (onUnitSphere_neg hs_uw_m) (onUnitSphere_neg hs_wv_m) hsum2
  rw [hq.map_neg (bisectPlus u w) trivial hs_uw_p] at htr1
  rw [hq.map_neg (bisectMinus u w) trivial hs_uw_m,
      hq.map_neg (bisectMinus w v) trivial hs_wv_m] at htr2
  have hcomb :
      (q (bisectPlus u v) + -q (bisectPlus u w) + q (bisectMinus w v)) +
      (q (bisectMinus u v) + -q (bisectMinus u w) + -q (bisectMinus w v)) = 0 := by
    rw [htr1, htr2, add_zero]
  have hdiff :
      (q (bisectPlus u v) + q (bisectMinus u v)) -
      (q (bisectPlus u w) + q (bisectMinus u w)) = 0 := by
    rw [← hcomb]; abel
  exact sub_eq_zero.mp hdiff

/-- Spherical coordinates at altitude `t ∈ [-1, 1]` and longitude `φ ∈ ℝ`:
`latPoint t φ = (√(1 - t²) cos φ, √(1 - t²) sin φ, t)`. -/
noncomputable def latPoint (t φ : ℝ) : Fin 3 → ℝ
  | 0 => Real.sqrt (1 - t ^ 2) * Real.cos φ
  | 1 => Real.sqrt (1 - t ^ 2) * Real.sin φ
  | 2 => t

lemma onUnitSphere_latPoint {t : ℝ} (ht : t ^ 2 ≤ 1) (φ : ℝ) :
    OnUnitSphere (latPoint t φ) := by
  unfold OnUnitSphere latPoint
  have h1 : 0 ≤ 1 - t ^ 2 := by linarith
  have hsq : Real.sqrt (1 - t ^ 2) ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1
  have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  calc
    (Real.sqrt (1 - t ^ 2) * Real.cos φ) ^ 2 +
        (Real.sqrt (1 - t ^ 2) * Real.sin φ) ^ 2 + t ^ 2
      = Real.sqrt (1 - t ^ 2) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + t ^ 2 := by ring
    _ = (1 - t ^ 2) * 1 + t ^ 2 := by rw [hsq, hcs]
    _ = 1 := by ring

/-- Angular longitude offset `α(t) = arccos(√(1 - 4t²) / (2√(1 - t²)))` splitting altitude `2t`
into two points at altitude `t`. -/
noncomputable def latSplitAngle (t : ℝ) : ℝ :=
  Real.arccos (Real.sqrt (1 - 4 * t ^ 2) / (2 * Real.sqrt (1 - t ^ 2)))

/-- **Latitude Doubling Identity**: for every `t ∈ [-1/2, 1/2]`, every longitude `φ ∈ ℝ`, and
every `A`-valued global spherical flow map `q`,
`q (latPoint (2 * t) φ) = q (latPoint t (φ + α(t))) + q (latPoint t (φ - α(t)))`. -/
theorem latitude_doubling_flow_eq {A : Type} [AddCommGroup A]
    {q : (Fin 3 → ℝ) → A} (hq : IsGlobalSphereFlowMap q)
    {t : ℝ} (ht : |t| ≤ 1 / 2) (φ : ℝ) :
    q (latPoint (2 * t) φ) =
    q (latPoint t (φ + latSplitAngle t)) + q (latPoint t (φ - latSplitAngle t)) := by
  have ht2 : t ^ 2 ≤ 1 / 4 := by
    have h := abs_le.mp ht
    nlinarith
  have h1t : 0 < 1 - t ^ 2 := by linarith
  have h4t : 0 ≤ 1 - 4 * t ^ 2 := by linarith
  have hsqrt1_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr h1t
  have hsqrt1_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := ne_of_gt hsqrt1_pos
  set c : ℝ := Real.sqrt (1 - 4 * t ^ 2) / (2 * Real.sqrt (1 - t ^ 2))
  have hc_nonneg : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hc_sq : c ^ 2 ≤ 1 := by
    have hnum : Real.sqrt (1 - 4 * t ^ 2) ^ 2 = 1 - 4 * t ^ 2 := Real.sq_sqrt h4t
    have hden : (2 * Real.sqrt (1 - t ^ 2)) ^ 2 = 4 * (1 - t ^ 2) := by
      calc
        (2 * Real.sqrt (1 - t ^ 2)) ^ 2 = 4 * Real.sqrt (1 - t ^ 2) ^ 2 := by ring
        _ = 4 * (1 - t ^ 2) := by rw [Real.sq_sqrt (le_of_lt h1t)]
    rw [div_pow, hnum, hden, div_le_one (by linarith)]
    linarith
  have hc_le_one : c ≤ 1 := by nlinarith
  have hcos_alpha : Real.cos (latSplitAngle t) = c :=
    Real.cos_arccos (by linarith) hc_le_one
  have hvec_sum :
      latPoint t (φ + latSplitAngle t) +
      latPoint t (φ - latSplitAngle t) +
      (-latPoint (2 * t) φ) = 0 := by
    funext i
    fin_cases i
    · simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, latPoint]
      rw [Real.cos_add, Real.cos_sub, hcos_alpha]
      have hmul : 2 * Real.sqrt (1 - t ^ 2) * c = Real.sqrt (1 - 4 * t ^ 2) := by
        dsimp [c]; field_simp [hsqrt1_ne]
      calc
        Real.sqrt (1 - t ^ 2) *
            (Real.cos φ * c - Real.sin φ * Real.sin (latSplitAngle t)) +
          Real.sqrt (1 - t ^ 2) *
            (Real.cos φ * c + Real.sin φ * Real.sin (latSplitAngle t)) +
          -(Real.sqrt (1 - (2 * t) ^ 2) * Real.cos φ)
        = (2 * Real.sqrt (1 - t ^ 2) * c) * Real.cos φ -
            Real.sqrt (1 - 4 * t ^ 2) * Real.cos φ := by
          have h2sq : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
          rw [h2sq]; ring
        _ = 0 := by rw [hmul, sub_self]
    · simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, latPoint]
      rw [Real.sin_add, Real.sin_sub, hcos_alpha]
      have hmul : 2 * Real.sqrt (1 - t ^ 2) * c = Real.sqrt (1 - 4 * t ^ 2) := by
        dsimp [c]; field_simp [hsqrt1_ne]
      calc
        Real.sqrt (1 - t ^ 2) *
            (Real.sin φ * c + Real.cos φ * Real.sin (latSplitAngle t)) +
          Real.sqrt (1 - t ^ 2) *
            (Real.sin φ * c - Real.cos φ * Real.sin (latSplitAngle t)) +
          -(Real.sqrt (1 - (2 * t) ^ 2) * Real.sin φ)
        = (2 * Real.sqrt (1 - t ^ 2) * c) * Real.sin φ -
            Real.sqrt (1 - 4 * t ^ 2) * Real.sin φ := by
          have h2sq : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
          rw [h2sq]; ring
        _ = 0 := by rw [hmul, sub_self]
    · simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, latPoint]; ring
  have hs_p := onUnitSphere_latPoint (by linarith : t ^ 2 ≤ 1) (φ + latSplitAngle t)
  have hs_m := onUnitSphere_latPoint (by linarith : t ^ 2 ≤ 1) (φ - latSplitAngle t)
  have hs_2t := onUnitSphere_latPoint (by nlinarith : (2 * t) ^ 2 ≤ 1) φ
  have htr := hq.map_triple
    (latPoint t (φ + latSplitAngle t)) trivial
    (latPoint t (φ - latSplitAngle t)) trivial
    (-latPoint (2 * t) φ) trivial
    hs_p hs_m (onUnitSphere_neg hs_2t) hvec_sum
  rw [hq.map_neg (latPoint (2 * t) φ) trivial hs_2t] at htr
  have heq :
      (q (latPoint t (φ + latSplitAngle t)) + q (latPoint t (φ - latSplitAngle t))) -
      q (latPoint (2 * t) φ) = 0 := by
    rw [← htr]; abel
  exact (sub_eq_zero.mp heq).symm

/-- Recursive binary-tree longitude schedule splitting altitude `t` into `2^m` points at altitude
`t / 2^m`. -/
noncomputable def dyadicTreeLon : ℕ → ℝ → ℝ → ℕ → ℝ
  | 0, _, φ, _ => φ
  | m + 1, t, φ, r =>
    let α := latSplitAngle (t / 2)
    if r < 2 ^ m then dyadicTreeLon m (t / 2) (φ + α) r
    else dyadicTreeLon m (t / 2) (φ - α) (r - 2 ^ m)

/-- **Dyadic Binary-Tree Conservation Law on `S^2`**:
for every depth `m ∈ ℕ`, every altitude `t ∈ [-1, 1]`, every longitude `φ ∈ ℝ`, and *every*
`A`-valued global spherical flow map `q` (with zero measurability assumptions), `q (latPoint t φ)`
equals the sum of `q` across the `2^m` dyadic tree points on latitude `t / 2^m`. -/
theorem dyadic_latitude_tree_sum_eq {A : Type} [AddCommGroup A]
    {q : (Fin 3 → ℝ) → A} (hq : IsGlobalSphereFlowMap q) :
    ∀ (m : ℕ) {t : ℝ}, |t| ≤ 1 → ∀ (φ : ℝ),
      q (latPoint t φ) =
      ∑ r ∈ Finset.range (2 ^ m), q (latPoint (t / (2 : ℝ) ^ m) (dyadicTreeLon m t φ r))
  | 0, t, _, φ => by
    simp [dyadicTreeLon]
  | m + 1, t, ht, φ => by
    have ht_half_half : |t / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have ht_half_one : |t / 2| ≤ 1 := by linarith
    have hsplit : q (latPoint t φ) =
        q (latPoint (t / 2) (φ + latSplitAngle (t / 2))) +
        q (latPoint (t / 2) (φ - latSplitAngle (t / 2))) := by
      have h2 : 2 * (t / 2) = t := by ring
      simpa [h2] using latitude_doubling_flow_eq hq ht_half_half φ
    rw [hsplit,
        dyadic_latitude_tree_sum_eq hq m ht_half_one (φ + latSplitAngle (t / 2)),
        dyadic_latitude_tree_sum_eq hq m ht_half_one (φ - latSplitAngle (t / 2))]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have hdiv : t / 2 / (2 : ℝ) ^ m = t / (2 : ℝ) ^ (m + 1) := by
      rw [div_div, ← pow_succ']
    rw [hpow, Finset.sum_range_add, hdiv]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      simp [dyadicTreeLon, hr]
    · refine Finset.sum_congr rfl fun r _ => ?_
      have hnot : ¬ (2 ^ m + r < 2 ^ m) := by omega
      simp [dyadicTreeLon, hnot]

/-- **Universal Dyadic Sign-Balance Lower Bounds on `S^2` (Zero Measurability Required)**:
for *every* global nowhere-zero integer `k`-flow `(q, hq, hb)` (`1 ≤ k`), every depth `m ∈ ℕ`, and
every base longitude `φ ∈ ℝ`, among the `2^m` points `r ∈ Finset.range (2^m)` on the single
latitude circle `z = 1 / 2^m`, both the strictly negative subset and the strictly positive subset
satisfy `2^m - (k - 1) ≤ k * card`. -/
theorem dyadic_latitude_sign_balance_bounds
    {q : (Fin 3 → ℝ) → ℤ} (hq : IsGlobalSphereFlowMap q) {k : ℕ}
    (hb : ∀ x : Fin 3 → ℝ, OnUnitSphere x → |q x| < (k : ℤ))
    (m : ℕ) (φ : ℝ) :
    let g : ℕ → ℤ := fun r => q (latPoint (1 / (2 : ℝ) ^ m) (dyadicTreeLon m 1 φ r))
    let S := Finset.range (2 ^ m)
    (2 ^ m : ℤ) - ((k : ℤ) - 1) ≤ (k : ℤ) * ((S.filter (fun r => g r < 0)).card : ℤ) ∧
    (2 ^ m : ℤ) - ((k : ℤ) - 1) ≤ (k : ℤ) * ((S.filter (fun r => 0 < g r)).card : ℤ) := by
  intro g S
  have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have ht_sq : (1 / (2 : ℝ) ^ m) ^ 2 ≤ 1 := by
    have hle : 1 / (2 : ℝ) ^ m ≤ 1 := div_le_one_of_le₀ hpow_ge (by positivity)
    have hnn : 0 ≤ 1 / (2 : ℝ) ^ m := by positivity
    nlinarith
  have hg_nz : ∀ r : ℕ, g r ≠ 0 := fun r =>
    hq.nowhere_zero _ trivial (onUnitSphere_latPoint ht_sq _)
  have hg_bnd : ∀ r : ℕ, -((k : ℤ) - 1) ≤ g r ∧ g r ≤ (k : ℤ) - 1 := fun r => by
    have hlt := hb (latPoint (1 / (2 : ℝ) ^ m) (dyadicTreeLon m 1 φ r))
      (onUnitSphere_latPoint ht_sq (dyadicTreeLon m 1 φ r))
    have habs : -(k : ℤ) < g r ∧ g r < (k : ℤ) := abs_lt.mp hlt
    omega
  have hpole_bnd : -((k : ℤ) - 1) ≤ q (latPoint 1 φ) ∧ q (latPoint 1 φ) ≤ (k : ℤ) - 1 := by
    have hlt := hb (latPoint 1 φ) (onUnitSphere_latPoint (by norm_num : (1 : ℝ) ^ 2 ≤ 1) φ)
    have habs : -(k : ℤ) < q (latPoint 1 φ) ∧ q (latPoint 1 φ) < (k : ℤ) := abs_lt.mp hlt
    omega
  have htree : q (latPoint 1 φ) = ∑ r ∈ S, g r := by
    simpa [g, S] using dyadic_latitude_tree_sum_eq hq m (by norm_num : |(1 : ℝ)| ≤ 1) φ
  have hpart :
      ∑ r ∈ S, g r =
      (∑ r ∈ S.filter (fun r => g r < 0), g r) +
      (∑ r ∈ S.filter (fun r => ¬ (g r < 0)), g r) :=
    (Finset.sum_filter_add_sum_filter_not S (fun r => g r < 0) g).symm
  have hcard_part :
      (S.filter (fun r => g r < 0)).card + (S.filter (fun r => ¬ (g r < 0))).card = 2 ^ m := by
    have hcard := Finset.card_filter_add_card_filter_not (s := S) (p := fun r => g r < 0)
    simpa [S] using hcard
  have hfilter_pos_eq :
      S.filter (fun r => ¬ (g r < 0)) = S.filter (fun r => 0 < g r) := by
    ext r
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hr, hsign⟩
    · have hnz := hg_nz r
      exact ⟨hr, by omega⟩
    · exact ⟨hr, by omega⟩
  constructor
  · -- Lower bound on negative points
    have hneg_lb :
        ((S.filter (fun r => g r < 0)).card : ℤ) * (-((k : ℤ) - 1)) ≤
        ∑ r ∈ S.filter (fun r => g r < 0), g r := by
      simpa using Finset.card_nsmul_le_sum (S.filter (fun r => g r < 0)) g (-((k : ℤ) - 1))
        (fun r _ => (hg_bnd r).1)
    have hpos_lb :
        ((S.filter (fun r => ¬ (g r < 0))).card : ℤ) * 1 ≤
        ∑ r ∈ S.filter (fun r => ¬ (g r < 0)), g r := by
      simpa using Finset.card_nsmul_le_sum (S.filter (fun r => ¬ (g r < 0))) g 1
        (fun r hr => by
          rw [Finset.mem_filter] at hr
          have hnz := hg_nz r
          omega)
    have hcard_int :
        ((S.filter (fun r => g r < 0)).card : ℤ) +
        ((S.filter (fun r => ¬ (g r < 0))).card : ℤ) = (2 ^ m : ℤ) := by
      exact_mod_cast hcard_part
    linarith [hpole_bnd.2, htree, hpart, hneg_lb, hpos_lb, hcard_int]
  · -- Lower bound on positive points
    rw [← hfilter_pos_eq]
    have hneg_ub :
        ∑ r ∈ S.filter (fun r => g r < 0), g r ≤
        ((S.filter (fun r => g r < 0)).card : ℤ) * (-1) := by
      simpa using Finset.sum_le_card_nsmul (S.filter (fun r => g r < 0)) g (-1)
        (fun r hr => by rw [Finset.mem_filter] at hr; omega)
    have hpos_ub :
        ∑ r ∈ S.filter (fun r => ¬ (g r < 0)), g r ≤
        ((S.filter (fun r => ¬ (g r < 0))).card : ℤ) * ((k : ℤ) - 1) := by
      simpa using Finset.sum_le_card_nsmul (S.filter (fun r => ¬ (g r < 0))) g ((k : ℤ) - 1)
        (fun r _ => (hg_bnd r).2)
    have hcard_int :
        ((S.filter (fun r => g r < 0)).card : ℤ) +
        ((S.filter (fun r => ¬ (g r < 0))).card : ℤ) = (2 ^ m : ℤ) := by
      exact_mod_cast hcard_part
    linarith [hpole_bnd.1, htree, hpart, hneg_ub, hpos_ub, hcard_int]

/-- **Impossibility of a Global Nowhere-Zero `ℤ/2ℤ`-Flow on `S^2`**: a single equatorial `120°`
triple forces `1 + 1 + 1 = 0` in `ZMod 2`. -/
private noncomputable def eqTri0 : Fin 3 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 0

private noncomputable def eqTri1 : Fin 3 → ℝ
  | 0 => -1 / 2
  | 1 => Real.sqrt 3 / 2
  | 2 => 0

private noncomputable def eqTri2 : Fin 3 → ℝ
  | 0 => -1 / 2
  | 1 => -Real.sqrt 3 / 2
  | 2 => 0

/-- **Impossibility of a Global Nowhere-Zero `ℤ/2ℤ`-Flow on `S^2`**: a single equatorial `120°`
triple forces `1 + 1 + 1 = 0` in `ZMod 2`. -/
theorem not_hasGlobalSphereModFlow_two : ¬ HasGlobalSphereModFlow 2 := by
  rintro ⟨q, hq⟩
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hw0 : OnUnitSphere eqTri0 := by unfold OnUnitSphere eqTri0; norm_num
  have hw1 : OnUnitSphere eqTri1 := by
    unfold OnUnitSphere eqTri1
    calc
      (-1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 + 0 ^ 2 = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 1 := by rw [hs3]; norm_num
  have hw2 : OnUnitSphere eqTri2 := by
    unfold OnUnitSphere eqTri2
    calc
      (-1 / 2 : ℝ) ^ 2 + (-Real.sqrt 3 / 2) ^ 2 + 0 ^ 2 = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 1 := by rw [hs3]; norm_num
  have hsum : eqTri0 + eqTri1 + eqTri2 = 0 := by
    funext i; fin_cases i <;> simp [eqTri0, eqTri1, eqTri2] <;> ring
  have hnz0 : q eqTri0 ≠ 0 := hq.nowhere_zero eqTri0 trivial hw0
  have hnz1 : q eqTri1 ≠ 0 := hq.nowhere_zero eqTri1 trivial hw1
  have hnz2 : q eqTri2 ≠ 0 := hq.nowhere_zero eqTri2 trivial hw2
  have htr : q eqTri0 + q eqTri1 + q eqTri2 = 0 :=
    hq.map_triple eqTri0 trivial eqTri1 trivial eqTri2 trivial hw0 hw1 hw2 hsum
  have hval : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  rw [hval (q eqTri0) hnz0, hval (q eqTri1) hnz1, hval (q eqTri2) hnz2] at htr
  exact absurd htr (by decide)

theorem not_hasGlobalSphereIntFlow_two : ¬ HasGlobalSphereIntFlow 2 :=
  fun h => not_hasGlobalSphereModFlow_two (hasSubsetSphereModFlow_of_intFlow h)

end TruthMines.TutteFiveFlowUnitVectors
