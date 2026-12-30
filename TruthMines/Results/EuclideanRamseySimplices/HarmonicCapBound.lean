module

public import TruthMines.Core.Analysis.HarmonicTensors
public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.EuclideanRamseySimplices.SpectralDual

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Spherical-Cap `HarmonicTensors` Linear-Programming Bound for Clique-Free Codes

Provides an integration-free recursive Delsarte / Bachoc–Vallentin cap-projection tower on `S^{d-1}`
built directly on `TruthMines.Core.Analysis.HarmonicTensors`:

1. Around any unit-chord `r`-clique `e : Fin r → Fin N` (`⟨W(e_a), W(e_b)⟩ = 1/2`), centering and
   normalizing any cap point `u` (`⟨u, W(e_a)⟩ = 1/2`) produces a unit vector `hatCapVec W e u`
   orthogonal to `W(e_0), ..., W(e_{r-1})` with inner products mapped by
   `capShift r t = (2 * (r + 1) * t - r) / (r + 2)` (sending `1/2 ↦ 1 / (r + 2)`).
2. Applying degree-`≤ 5` spherical harmonic feature kernels (`HarmonicTensors`) either directly in
   ambient `ℝ^d` (`capBoundHolds_step_ambient`) or in the `(d - 1)`-dimensional orthogonal
   hyperplane at `r = 1` via `exists_linearIsometryEquiv_unit_to_unit`
   (`capBoundHolds_step_hyperplane`) bounds `(m + 1)`-clique-free subsets recursively from
   `m`-clique-free bounds on the `(r + 1)`-st cap.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EuclideanRamseySimplices

noncomputable section

open scoped BigOperators Classical
open TruthMines.Core.Analysis
open TruthMines.Core.Geometry.EuclideanPeriodization
open TruthMines.Core.Geometry.SphericalRotationalAverage

/-! ## Section 1: Half-Inner-Product Cliques, Caps, and Degree-5 Harmonic Polynomials -/

/-- A finite spherical code `W : Fin N → Space d` on `S^{d-1}` whose distinct pairwise inner
products lie in `{1 / 2} ∪ T_non`. -/
def IsSphericalHalfCode {d N : ℕ} (W : Fin N → Space d) (T_non : List ℝ) : Prop :=
  (∀ i : Fin N, ‖W i‖ = 1) ∧
  (∀ i j : Fin N, i ≠ j → inner ℝ (W i) (W j) = 1 / 2 ∨ inner ℝ (W i) (W j) ∈ T_non)

/-- An `r`-tuple of vertices with pairwise inner product `1 / 2` (unit Euclidean chord length). -/
def IsHalfClique {d N : ℕ} (W : Fin N → Space d) {r : ℕ} (e : Fin r → Fin N) : Prop :=
  ∀ a b : Fin r, a ≠ b → inner ℝ (W (e a)) (W (e b)) = 1 / 2

/-- Membership in the `r`-fold common unit-chord neighborhood cap around `e`. -/
def InHalfCap {d N : ℕ} (W : Fin N → Space d) {r : ℕ} (e : Fin r → Fin N) (i : Fin N) : Prop :=
  ∀ a : Fin r, inner ℝ (W i) (W (e a)) = 1 / 2

/-- Absence of any `m`-clique of pairwise inner product `1 / 2` inside `S`. -/
def IsHalfCliqueFree {d N : ℕ} (W : Fin N → Space d) (m : ℕ) (S : Finset (Fin N)) : Prop :=
  ∀ g : Fin m → Fin N, (∀ a : Fin m, g a ∈ S) → ¬ IsHalfClique W g

/-- Uniform upper bound `B` on every `m`-clique-free subset of every `r`-cap of `W`. -/
def CapBoundHolds {d N : ℕ} (W : Fin N → Space d) (r m B : ℕ) : Prop :=
  ∀ e : Fin r → Fin N, IsHalfClique W e →
    ∀ S : Finset (Fin N), IsHalfCliqueFree W m S →
      (∀ x ∈ S, InHalfCap W e x) → S.card ≤ B

/-- Affine inner-product transformation on the `r`-th centered normalized spherical cap. -/
def capShift (r : ℕ) (t : ℝ) : ℝ :=
  (2 * ((r : ℝ) + 1) * t - (r : ℝ)) / ((r : ℝ) + 2)

/-- Unnormalized degree-`≤ 5` spherical Gegenbauer combination matching `HarmonicTensors`. -/
def gegenbauerPoly5 (dEff : ℕ) (c1 c2 c3 c4 c5 t : ℝ) : ℝ :=
  1 + c1 * t +
    c2 * (t ^ 2 - 1 / (dEff : ℝ)) +
    c3 * (t ^ 3 - (3 / ((dEff : ℝ) + 2)) * t) +
    c4 * (t ^ 4 - (6 / ((dEff : ℝ) + 4)) * t ^ 2 +
      3 / (((dEff : ℝ) + 2) * ((dEff : ℝ) + 4))) +
    c5 * (t ^ 5 - (10 / ((dEff : ℝ) + 6)) * t ^ 3 +
      (15 / (((dEff : ℝ) + 4) * ((dEff : ℝ) + 6))) * t)

private theorem space_inner_eq_euclidDot {d : ℕ} (u v : Space d) :
    inner ℝ u v = euclidDot (fun k : Fin d => u k) (fun k : Fin d => v k) := by
  rw [PiLp.inner_apply]
  unfold euclidDot
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

private theorem unit_dist_eq_one_iff_inner_half {d : ℕ} {u v : Space d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    dist u v = 1 ↔ inner ℝ u v = 1 / 2 := by
  have hsub : ‖u - v‖ ^ 2 = 2 - 2 * inner ℝ u v := by
    rw [norm_sub_sq_real, hu, hv]; ring
  constructor
  · intro hd
    rw [dist_eq_norm] at hd
    have h1 : ‖u - v‖ ^ 2 = 1 := by rw [hd]; ring
    linarith
  · intro hi
    rw [dist_eq_norm]
    have h1 : ‖u - v‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (u - v)]

/-- Base case `m = 1`: a `1`-clique-free subset is necessarily empty (`B = 0`). -/
theorem capBoundHolds_one {d N : ℕ} (W : Fin N → Space d) (r : ℕ) :
    CapBoundHolds W r 1 0 := by
  intro _ _ S hS _
  have hemp : S = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
    exact hS (fun _ : Fin 1 => x) (fun _ => hx) (fun a b hab => absurd (Subsingleton.elim a b) hab)
  subst hemp
  simp

/-! ## Section 2: Centered Normalized Cap Vector `hatCapVec` and Abstract Feature Bound -/

/-- Centered normalized cap vector around an `r`-clique `e`:
`√(2(r + 1)/(r + 2)) • (u - (1/(r + 1)) • ∑_{a < r} W(e_a))`. -/
def hatCapVec {d N r : ℕ} (W : Fin N → Space d) (e : Fin r → Fin N) (u : Space d) : Space d :=
  Real.sqrt (2 * ((r : ℝ) + 1) / ((r : ℝ) + 2)) •
    (u - (1 / ((r : ℝ) + 1)) • ∑ a : Fin r, W (e a))

private theorem inner_sum_halfClique {d N r : ℕ} {W : Fin N → Space d}
    (hnorm : ∀ i : Fin N, ‖W i‖ = 1) {e : Fin r → Fin N} (he : IsHalfClique W e) (b : Fin r) :
    inner ℝ (∑ a : Fin r, W (e a)) (W (e b)) = ((r : ℝ) + 1) / 2 := by
  rw [sum_inner]
  have hsplit : ∀ a : Fin r,
      inner ℝ (W (e a)) (W (e b)) = if a = b then 1 else (1 / 2 : ℝ) := by
    intro a
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, hnorm (e a), one_pow]
    · simp only [hab, ↓reduceIte, he a b hab]
  simp_rw [hsplit]
  have hsum : (∑ a : Fin r, (if a = b then (1 : ℝ) else 1 / 2)) =
      ∑ a : Fin r, ((1 / 2 : ℝ) + if a = b then (1 / 2 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> norm_num
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

private theorem hatCapVec_inner_and_orth {d N r : ℕ} {W : Fin N → Space d}
    (hnorm : ∀ i : Fin N, ‖W i‖ = 1) {e : Fin r → Fin N} (he : IsHalfClique W e)
    {u v : Space d} (hu_cap : ∀ a : Fin r, inner ℝ u (W (e a)) = 1 / 2)
    (hv_cap : ∀ a : Fin r, inner ℝ v (W (e a)) = 1 / 2) :
    inner ℝ (hatCapVec W e u) (hatCapVec W e v) = capShift r (inner ℝ u v) ∧
    (∀ b : Fin r, inner ℝ (hatCapVec W e u) (W (e b)) = 0) := by
  let M : Space d := ∑ a : Fin r, W (e a)
  have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hr2 : (0 : ℝ) < (r : ℝ) + 2 := by positivity
  have hM_eb : ∀ b : Fin r, inner ℝ M (W (e b)) = ((r : ℝ) + 1) / 2 :=
    inner_sum_halfClique hnorm he
  have hMM : inner ℝ M M = (r : ℝ) * (((r : ℝ) + 1) / 2) := by
    change inner ℝ M (∑ a : Fin r, W (e a)) = _
    rw [inner_sum]
    simp_rw [hM_eb]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have huM : inner ℝ u M = (r : ℝ) / 2 := by
    dsimp [M]
    rw [inner_sum]
    simp_rw [hu_cap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hvM : inner ℝ v M = (r : ℝ) / 2 := by
    dsimp [M]
    rw [inner_sum]
    simp_rw [hv_cap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hMv : inner ℝ M v = (r : ℝ) / 2 := by rw [real_inner_comm]; exact hvM
  let c : ℝ := Real.sqrt (2 * ((r : ℝ) + 1) / ((r : ℝ) + 2))
  have hc2 : c ^ 2 = 2 * ((r : ℝ) + 1) / ((r : ℝ) + 2) :=
    Real.sq_sqrt (div_nonneg (by positivity) hr2.le)
  constructor
  · change inner ℝ (c • (u - (1 / ((r : ℝ) + 1)) • M)) (c • (v - (1 / ((r : ℝ) + 1)) • M)) = _
    rw [inner_smul_left, inner_smul_right, conj_trivial, inner_sub_left, inner_sub_right,
      inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      conj_trivial, huM, hMv, hMM]
    have hmul : c * (c * (inner ℝ u v - 1 / ((r : ℝ) + 1) * ((r : ℝ) / 2) -
        (1 / ((r : ℝ) + 1) * ((r : ℝ) / 2) -
          1 / ((r : ℝ) + 1) * (1 / ((r : ℝ) + 1) * ((r : ℝ) * (((r : ℝ) + 1) / 2)))))) =
        c ^ 2 * (inner ℝ u v - (r : ℝ) / (2 * ((r : ℝ) + 1))) := by
      field_simp [hr1.ne']
      ring
    rw [hmul, hc2]
    unfold capShift
    field_simp [hr1.ne', hr2.ne']
  · intro b
    change inner ℝ (c • (u - (1 / ((r : ℝ) + 1)) • M)) (W (e b)) = 0
    rw [inner_smul_left, conj_trivial, inner_sub_left, inner_smul_left, conj_trivial,
      hu_cap b, hM_eb b]
    field_simp [hr1.ne']
    ring

private theorem gegenbauerPoly5_double_sum_ge_card_sq {dEff : ℕ} (hd : 1 ≤ dEff)
    {ι : Type*} (S : Finset ι) (φ : ι → Fin dEff → ℝ)
    (hφ_unit : ∀ i ∈ S, euclidDot (φ i) (φ i) = 1)
    {c1 c2 c3 c4 c5 : ℝ}
    (hc : 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4 ∧ 0 ≤ c5) :
    (S.card : ℝ) ^ 2 ≤
      ∑ i ∈ S, ∑ j ∈ S, gegenbauerPoly5 dEff c1 c2 c3 c4 c5 (euclidDot (φ i) (φ j)) := by
  rcases hc with ⟨hc1, hc2, hc3, hc4, hc5⟩
  have h1 := weighted_sum_P1_nonneg S (fun _ => (1 : ℝ)) φ
  have h2 := weighted_sum_P2_nonneg hd S (fun _ => (1 : ℝ)) φ hφ_unit
  have h3 := weighted_sum_P3_nonneg S (fun _ => (1 : ℝ)) φ hφ_unit
  have h4 := weighted_sum_P4_nonneg S (fun _ => (1 : ℝ)) φ hφ_unit
  have h5 := weighted_sum_P5_nonneg S (fun _ => (1 : ℝ)) φ hφ_unit
  simp only [one_mul] at h1 h2 h3 h4 h5
  have hsplit :
      (∑ i ∈ S, ∑ j ∈ S, gegenbauerPoly5 dEff c1 c2 c3 c4 c5 (euclidDot (φ i) (φ j))) =
      (S.card : ℝ) ^ 2 +
        c1 * (∑ i ∈ S, ∑ j ∈ S, euclidDot (φ i) (φ j)) +
        c2 * (∑ i ∈ S, ∑ j ∈ S, ((euclidDot (φ i) (φ j)) ^ 2 - 1 / (dEff : ℝ))) +
        c3 * (∑ i ∈ S, ∑ j ∈ S,
          ((euclidDot (φ i) (φ j)) ^ 3 - (3 / ((dEff : ℝ) + 2)) * euclidDot (φ i) (φ j))) +
        c4 * (∑ i ∈ S, ∑ j ∈ S,
          ((euclidDot (φ i) (φ j)) ^ 4 - (6 / ((dEff : ℝ) + 4)) * (euclidDot (φ i) (φ j)) ^ 2 +
            3 / (((dEff : ℝ) + 2) * ((dEff : ℝ) + 4)))) +
        c5 * (∑ i ∈ S, ∑ j ∈ S,
          ((euclidDot (φ i) (φ j)) ^ 5 - (10 / ((dEff : ℝ) + 6)) * (euclidDot (φ i) (φ j)) ^ 3 +
            (15 / (((dEff : ℝ) + 4) * ((dEff : ℝ) + 6))) * euclidDot (φ i) (φ j))) := by
    unfold gegenbauerPoly5
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hconst : (∑ _i ∈ S, ∑ _j ∈ S, (1 : ℝ)) = (S.card : ℝ) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, sq]
    rw [hconst]
  rw [hsplit]
  nlinarith

private theorem capBound_core_from_features {d N dEff : ℕ} (hdEff : 1 ≤ dEff)
    {W : Fin N → Space d} {T_non : List ℝ} (hW : IsSphericalHalfCode W T_non)
    {r m B_next B : ℕ} (hNext : CapBoundHolds W (r + 1) m B_next)
    {e : Fin r → Fin N} (he : IsHalfClique W e)
    {S : Finset (Fin N)} (hS_free : IsHalfCliqueFree W (m + 1) S)
    (hS_cap : ∀ x ∈ S, InHalfCap W e x)
    (φ : Fin N → Fin dEff → ℝ)
    (hφ_dot : ∀ i ∈ S, ∀ j ∈ S, euclidDot (φ i) (φ j) = capShift r (inner ℝ (W i) (W j)))
    {c1 c2 c3 c4 c5 z : ℝ}
    (hc : 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4 ∧ 0 ≤ c5 ∧ 0 ≤ z)
    (hNon : ∀ t ∈ T_non, gegenbauerPoly5 dEff c1 c2 c3 c4 c5 (capShift r t) ≤ 0)
    (hEdge : gegenbauerPoly5 dEff c1 c2 c3 c4 c5 (1 / ((r : ℝ) + 2)) ≤ z)
    (hObj : gegenbauerPoly5 dEff c1 c2 c3 c4 c5 1 + (B_next : ℝ) * z < ((B + 1 : ℕ) : ℝ)) :
    S.card ≤ B := by
  by_cases hemp : S = ∅
  · subst hemp; simp
  · have hpos_nat : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)
    have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos_nat
    have hshift_one : capShift r 1 = 1 := by
      unfold capShift
      have hr2 : ((r : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hr2]; ring
    have hshift_half : capShift r (1 / 2) = 1 / ((r : ℝ) + 2) := by
      unfold capShift
      have hr2 : ((r : ℝ) + 2) ≠ 0 := by positivity
      field_simp [hr2]; ring
    have hφ_unit : ∀ i ∈ S, euclidDot (φ i) (φ i) = 1 := by
      intro i hi
      rw [hφ_dot i hi i hi, real_inner_self_eq_norm_sq, hW.1 i, one_pow, hshift_one]
    have hlow := gegenbauerPoly5_double_sum_ge_card_sq hdEff S φ hφ_unit
      ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩
    let F : ℝ → ℝ := gegenbauerPoly5 dEff c1 c2 c3 c4 c5
    have hrow : ∀ i ∈ S,
        (∑ j ∈ S, F (euclidDot (φ i) (φ j))) ≤ F 1 + (B_next : ℝ) * z := by
      intro i hi
      let Ni : Finset (Fin N) := S.filter (fun j => inner ℝ (W j) (W i) = 1 / 2)
      have hi_not_Ni : i ∉ Ni := by
        simp only [Ni, Finset.mem_filter, not_and]
        intro _
        rw [real_inner_self_eq_norm_sq, hW.1 i]
        norm_num
      have he_next : IsHalfClique W (Fin.cons i e) := by
        intro a b
        refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;>
          intro hab
        · exact absurd rfl hab
        · simp only [Fin.cons_zero, Fin.cons_succ]
          exact hS_cap i hi b'
        · simp only [Fin.cons_zero, Fin.cons_succ]
          rw [real_inner_comm]
          exact hS_cap i hi a'
        · simp only [Fin.cons_succ]
          exact he a' b' (fun h => hab (congr_arg Fin.succ h))
      have hNi_cap : ∀ j ∈ Ni, InHalfCap W (Fin.cons i e) j := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjS, hji⟩
        intro a
        refine Fin.cases ?_ (fun a' => ?_) a
        · simpa using hji
        · simpa using hS_cap j hjS a'
      have hNi_free : IsHalfCliqueFree W m Ni := by
        intro g hg hclq
        refine hS_free (Fin.cons i g) ?_ ?_
        · intro a
          refine Fin.cases hi (fun a' => (Finset.mem_filter.mp (hg a')).1) a
        · intro a b
          refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;>
            intro hab
          · exact absurd rfl hab
          · simp only [Fin.cons_zero, Fin.cons_succ]
            rw [real_inner_comm]
            exact (Finset.mem_filter.mp (hg b')).2
          · simp only [Fin.cons_zero, Fin.cons_succ]
            exact (Finset.mem_filter.mp (hg a')).2
          · simp only [Fin.cons_succ]
            exact hclq a' b' (fun h => hab (congr_arg Fin.succ h))
      have hNi_card : Ni.card ≤ B_next := hNext (Fin.cons i e) he_next Ni hNi_free hNi_cap
      have hterm : ∀ j ∈ S,
          F (euclidDot (φ i) (φ j)) ≤
            (if j = i then F 1 else 0) + (if j ∈ Ni then z else 0) := by
        intro j hj
        by_cases hji : j = i
        · subst hji
          simp [hi_not_Ni, hφ_unit j hj]
        · simp only [hji, ↓reduceIte, zero_add]
          by_cases hmem : j ∈ Ni
          · simp only [hmem, ↓reduceIte]
            have hedg : inner ℝ (W i) (W j) = 1 / 2 := by
              rw [real_inner_comm]
              exact (Finset.mem_filter.mp hmem).2
            rw [hφ_dot i hi j hj, hedg, hshift_half]
            exact hEdge
          · simp only [hmem, ↓reduceIte]
            have hne_half : inner ℝ (W i) (W j) ≠ 1 / 2 := by
              intro hh
              apply hmem
              refine Finset.mem_filter.mpr ⟨hj, ?_⟩
              rwa [real_inner_comm]
            rcases hW.2 i j (Ne.symm hji) with hh | hnon
            · exact absurd hh hne_half
            · rw [hφ_dot i hi j hj]
              exact hNon _ hnon
      calc (∑ j ∈ S, F (euclidDot (φ i) (φ j)))
        _ ≤ ∑ j ∈ S, ((if j = i then F 1 else 0) + (if j ∈ Ni then z else 0)) :=
            Finset.sum_le_sum hterm
        _ = (∑ j ∈ S, if j = i then F 1 else 0) + (∑ j ∈ S, if j ∈ Ni then z else 0) :=
            Finset.sum_add_distrib
        _ = F 1 + (Ni.card : ℝ) * z := by
            have hs1 : (∑ j ∈ S, if j = i then F 1 else 0) = F 1 := by
              simp [hi]
            have hs2 : (∑ j ∈ S, if j ∈ Ni then z else 0) = (Ni.card : ℝ) * z := by
              rw [← Finset.sum_filter]
              have hsub : S.filter (fun j => j ∈ Ni) = Ni := by
                ext j
                simp only [Finset.mem_filter, Ni]
                tauto
              rw [hsub, Finset.sum_const, nsmul_eq_mul]
            rw [hs1, hs2]
        _ ≤ F 1 + (B_next : ℝ) * z := by
            have hcard_r : (Ni.card : ℝ) ≤ (B_next : ℝ) := by exact_mod_cast hNi_card
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard_r hc.2.2.2.2.2)
    have hup : (∑ i ∈ S, ∑ j ∈ S, F (euclidDot (φ i) (φ j))) ≤
        (S.card : ℝ) * (F 1 + (B_next : ℝ) * z) := by
      calc (∑ i ∈ S, ∑ j ∈ S, F (euclidDot (φ i) (φ j)))
        _ ≤ ∑ _i ∈ S, (F 1 + (B_next : ℝ) * z) := Finset.sum_le_sum hrow
        _ = (S.card : ℝ) * (F 1 + (B_next : ℝ) * z) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsq_le : (S.card : ℝ) * (S.card : ℝ) ≤ (S.card : ℝ) * (F 1 + (B_next : ℝ) * z) := by
      linarith [hlow, hup, sq (S.card : ℝ)]
    have hcard_le_obj : (S.card : ℝ) ≤ F 1 + (B_next : ℝ) * z :=
      le_of_mul_le_mul_left hsq_le hpos
    have hcard_lt : (S.card : ℝ) < ((B + 1 : ℕ) : ℝ) := lt_of_le_of_lt hcard_le_obj hObj
    have hnat_lt : S.card < B + 1 := Nat.cast_lt.mp hcard_lt
    exact Nat.le_of_lt_succ hnat_lt

/-! ## Section 3: Ambient Rung, Hyperplane (`r = 1`) Rung, and Code Conversion -/

/-- **Ambient Harmonic Cap Step (`dEff = d`)**: advances `(r + 1, m, B_next) ↦ (r, m + 1, B)`
directly in `ℝ^d` without any basis change. -/
theorem capBoundHolds_step_ambient {d N : ℕ} (hd : 1 ≤ d)
    {W : Fin N → Space d} {T_non : List ℝ} (hW : IsSphericalHalfCode W T_non)
    {r m B_next B : ℕ} (hNext : CapBoundHolds W (r + 1) m B_next)
    (c1 c2 c3 c4 c5 z : ℝ)
    (hc : 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4 ∧ 0 ≤ c5 ∧ 0 ≤ z)
    (hNon : ∀ t ∈ T_non, gegenbauerPoly5 d c1 c2 c3 c4 c5 (capShift r t) ≤ 0)
    (hEdge : gegenbauerPoly5 d c1 c2 c3 c4 c5 (1 / ((r : ℝ) + 2)) ≤ z)
    (hObj : gegenbauerPoly5 d c1 c2 c3 c4 c5 1 + (B_next : ℝ) * z < ((B + 1 : ℕ) : ℝ)) :
    CapBoundHolds W r (m + 1) B := by
  intro e he S hS_free hS_cap
  let φ : Fin N → Fin d → ℝ := fun i k => (hatCapVec W e (W i)) k
  refine capBound_core_from_features hd hW hNext he hS_free hS_cap φ (fun i hi j hj => ?_)
    hc hNon hEdge hObj
  rw [← space_inner_eq_euclidDot]
  exact (hatCapVec_inner_and_orth hW.1 he (hS_cap i hi) (hS_cap j hj)).1

private def stdBasisZero (d' : ℕ) : Space (d' + 1) :=
  WithLp.toLp 2 (fun k : Fin (d' + 1) => if k = 0 then (1 : ℝ) else 0)

private theorem norm_stdBasisZero (d' : ℕ) : ‖stdBasisZero d'‖ = 1 := by
  have hsq : ‖stdBasisZero d'‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    unfold stdBasisZero
    simp [Real.norm_eq_abs]
  nlinarith [norm_nonneg (stdBasisZero d')]

private theorem inner_stdBasisZero {d' : ℕ} (y : Space (d' + 1)) :
    inner ℝ y (stdBasisZero d') = y 0 := by
  rw [space_inner_eq_euclidDot]
  unfold euclidDot stdBasisZero
  simp

/-- **Hyperplane Harmonic Cap Step (`r = 1`, `d = d' + 1`, `dEff = d'`)**: advances
`(2, m, B_next) ↦ (1, m + 1, B)` by isometrically mapping `(W (e 0))⊥` onto `ℝ^{d'}` via a single
Householder reflection (`exists_linearIsometryEquiv_unit_to_unit`). -/
theorem capBoundHolds_step_hyperplane {d' N : ℕ} (hd' : 1 ≤ d')
    {W : Fin N → Space (d' + 1)} {T_non : List ℝ} (hW : IsSphericalHalfCode W T_non)
    {m B_next B : ℕ} (hNext : CapBoundHolds W 2 m B_next)
    (c1 c2 c3 c4 c5 z : ℝ)
    (hc : 0 ≤ c1 ∧ 0 ≤ c2 ∧ 0 ≤ c3 ∧ 0 ≤ c4 ∧ 0 ≤ c5 ∧ 0 ≤ z)
    (hNon : ∀ t ∈ T_non, gegenbauerPoly5 d' c1 c2 c3 c4 c5 (capShift 1 t) ≤ 0)
    (hEdge : gegenbauerPoly5 d' c1 c2 c3 c4 c5 (1 / (3 : ℝ)) ≤ z)
    (hObj : gegenbauerPoly5 d' c1 c2 c3 c4 c5 1 + (B_next : ℝ) * z < ((B + 1 : ℕ) : ℝ)) :
    CapBoundHolds W 1 (m + 1) B := by
  intro e he S hS_free hS_cap
  have hEdge' : gegenbauerPoly5 d' c1 c2 c3 c4 c5 (1 / (((1 : ℕ) : ℝ) + 2)) ≤ z := by
    have h13 : (1 : ℝ) / (((1 : ℕ) : ℝ) + 2) = 1 / 3 := by norm_num
    rwa [h13]
  rcases exists_linearIsometryEquiv_unit_to_unit (hW.1 (e 0)) (norm_stdBasisZero d') with ⟨U, hU0⟩
  let φ : Fin N → Fin d' → ℝ := fun i k => (U (hatCapVec W e (W i))) k.succ
  refine capBound_core_from_features hd' hW hNext he hS_free hS_cap φ (fun i hi j hj => ?_)
    hc hNon hEdge' hObj
  have ⟨hinner_ij, horth_i⟩ := hatCapVec_inner_and_orth hW.1 he (hS_cap i hi) (hS_cap j hj)
  have ⟨_, horth_j⟩ := hatCapVec_inner_and_orth hW.1 he (hS_cap j hj) (hS_cap i hi)
  have hyi0 : (U (hatCapVec W e (W i))) 0 = 0 := by
    rw [← inner_stdBasisZero, ← hU0, LinearIsometryEquiv.inner_map_map]
    exact horth_i 0
  have hyj0 : (U (hatCapVec W e (W j))) 0 = 0 := by
    rw [← inner_stdBasisZero, ← hU0, LinearIsometryEquiv.inner_map_map]
    exact horth_j 0
  have hsum : euclidDot (φ i) (φ j) = inner ℝ (U (hatCapVec W e (W i))) (U (hatCapVec W e (W j))) := by
    rw [space_inner_eq_euclidDot]
    unfold euclidDot
    rw [Fin.sum_univ_succ]
    dsimp only
    rw [hyi0, hyj0, zero_mul, zero_add]
  rw [hsum, LinearIsometryEquiv.inner_map_map, hinner_ij]

/-- Converts a top-level (`r = 0`) half-inner-product cap bound into `IsSphericalCliqueFreeCode`. -/
theorem isSphericalCliqueFreeCode_of_capBoundHolds_zero {d N m A : ℕ}
    {W : Fin N → Space d} {T_non : List ℝ} (hW : IsSphericalHalfCode W T_non)
    (h0 : CapBoundHolds W 0 m A) :
    IsSphericalCliqueFreeCode m N W A := by
  refine ⟨hW.1, fun S hS => ?_⟩
  let e0 : Fin 0 → Fin N := Fin.elim0
  have he0 : IsHalfClique W e0 := fun a => Fin.elim0 a
  have hcap0 : ∀ x ∈ S, InHalfCap W e0 x := fun _ _ a => Fin.elim0 a
  have hfree : IsHalfCliqueFree W m S := by
    intro g hg hhalf
    refine hS g hg fun a b hab => ?_
    exact (unit_dist_eq_one_iff_inner_half (hW.1 (g a)) (hW.1 (g b))).mpr (hhalf a b hab)
  exact h0 e0 he0 S hfree hcap0

end

end TruthMines.Results.EuclideanRamseySimplices

end
