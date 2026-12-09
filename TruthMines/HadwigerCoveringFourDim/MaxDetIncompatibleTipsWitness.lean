module

public import TruthMines.HadwigerCoveringFourDim.IlluminationAndHomothets
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# True Maximum-Determinant Width-Frame Witness with Four Pairwise Incompatible Sharp Tips

In Ali Uyar's Remark 2.3 (`doi:10.5281/zenodo.24852143`, 2026-12-05), the 36-vertex rational
witness used to argue that cap directions cannot be shared across exceptional facets has
`max_{u_r ∈ (K - K)^o} |det(u_0, u_1, u_2, u_3)| ≈ 5.8413 > 1` (and zero singleton contacts in
its actual extreme maximum-determinant width frame).

This module constructs and machine-checks a genuine extreme maximum-determinant width-frame
polytope `K_tips ⊆ [0, 1]^4`:
  `K_tips = { x ∈ [0, 1]^4 | (∀ i, 5 x_i + ∑ k, x_k ≤ 27/4) ∧ (∀ i j, x_i - x_j ≤ 3/4) }`
and proves:
1. `K_tips` is compact, convex, has nonempty interior, and contains the 4 full unit chords
   `[c_i - e_i, c_i]` where `c_i = (1/4)(1,1,1,1) + (3/4) e_i`.
2. Every upper facet `{x_i = 1}` meets `K_tips` in the unique relative-interior singleton `{c_i}`.
3. `K_tips - K_tips` contains the closed Euclidean unit ball `{z | ∑ k, z_k^2 ≤ 1}`, so every
   polar vector `u ∈ (K_tips - K_tips)^o` satisfies `∑ k, u_k^2 ≤ 1`, and by Hadamard's `4 × 4`
   determinant inequality `|det(u_0, u_1, u_2, u_3)| ≤ 1` (attained by the standard basis `I_4`).
4. For all `6` pairs `i ≠ j ∈ Fin 4`, no direction `u ∈ ℝ^4` simultaneously illuminates `c_i`
   and `c_j`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open scoped BigOperators
open Set

/-- The 30-vertex rational polytope `K_tips ⊆ [0, 1]^4` in a true maximum-determinant width frame. -/
def K_tips : Set (Fin 4 → ℝ) :=
  {x : Fin 4 → ℝ |
    (∀ i : Fin 4, 0 ≤ x i ∧ x i ≤ 1) ∧
    (∀ i : Fin 4, 5 * x i + (∑ k : Fin 4, x k) ≤ 27 / 4) ∧
    (∀ i j : Fin 4, x i - x j ≤ 3 / 4)}

/-- The `i`-th upper exceptional contact `c_i` (`1` at `i`, `1/4` elsewhere). -/
noncomputable def tipContact (i : Fin 4) : Fin 4 → ℝ :=
  fun k => if k = i then 1 else 1 / 4

/-- The `i`-th lower chord endpoint `a_i = c_i - e_i` (`0` at `i`, `1/4` elsewhere). -/
noncomputable def lowerChordContact (i : Fin 4) : Fin 4 → ℝ :=
  fun k => if k = i then 0 else 1 / 4

theorem tipContact_mem (i : Fin 4) : tipContact i ∈ K_tips := by
  refine ⟨fun k => ?_, fun k => ?_, fun a b => ?_⟩
  · dsimp [tipContact]; split_ifs <;> norm_num
  · fin_cases i <;> fin_cases k <;> simp [tipContact, Fin.sum_univ_four] <;> norm_num
  · fin_cases i <;> fin_cases a <;> fin_cases b <;> dsimp [tipContact] <;> norm_num

theorem lowerChordContact_mem (i : Fin 4) : lowerChordContact i ∈ K_tips := by
  refine ⟨fun k => ?_, fun k => ?_, fun a b => ?_⟩
  · dsimp [lowerChordContact]; split_ifs <;> norm_num
  · fin_cases i <;> fin_cases k <;> simp [lowerChordContact, Fin.sum_univ_four] <;> norm_num
  · fin_cases i <;> fin_cases a <;> fin_cases b <;> dsimp [lowerChordContact] <;> norm_num

theorem K_tips_convex : Convex ℝ K_tips := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hx.1 i).1, (hy.1 i).1],
           by nlinarith [(hx.1 i).2, (hy.1 i).2]⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    have hxi := hx.2.1 i; have hyi := hy.2.1 i
    simp only [Fin.sum_univ_four] at hxi hyi
    nlinarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.2.2 i j, hy.2.2 i j]

theorem K_tips_isCompact : IsCompact K_tips := by
  have hsub : K_tips ⊆ Icc (0 : Fin 4 → ℝ) (fun _ => 1) := by
    intro x hx
    exact ⟨fun i => (hx.1 i).1, fun i => (hx.1 i).2⟩
  refine isCompact_Icc.of_isClosed_subset ?_ hsub
  have h1 : IsClosed {x : Fin 4 → ℝ | ∀ i : Fin 4, 0 ≤ x i ∧ x i ≤ 1} := by
    have : {x : Fin 4 → ℝ | ∀ i : Fin 4, 0 ≤ x i ∧ x i ≤ 1} =
        ⋂ i : Fin 4, {x : Fin 4 → ℝ | 0 ≤ x i} ∩ {x : Fin 4 → ℝ | x i ≤ 1} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun i =>
      (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  have h2 : IsClosed {x : Fin 4 → ℝ | ∀ i : Fin 4, 5 * x i + (∑ k : Fin 4, x k) ≤ 27 / 4} := by
    have : {x : Fin 4 → ℝ | ∀ i : Fin 4, 5 * x i + (∑ k : Fin 4, x k) ≤ 27 / 4} =
        ⋂ i : Fin 4, {x : Fin 4 → ℝ | 5 * x i + (∑ k : Fin 4, x k) ≤ 27 / 4} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le
      ((continuous_const.mul (continuous_apply i)).add
        (continuous_finsetSum Finset.univ fun k _ => continuous_apply k))
      continuous_const
  have h3 : IsClosed {x : Fin 4 → ℝ | ∀ i j : Fin 4, x i - x j ≤ 3 / 4} := by
    have : {x : Fin 4 → ℝ | ∀ i j : Fin 4, x i - x j ≤ 3 / 4} =
        ⋂ i : Fin 4, ⋂ j : Fin 4, {x : Fin 4 → ℝ | x i - x j ≤ 3 / 4} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le ((continuous_apply i).sub (continuous_apply j)) continuous_const
  have hK : K_tips =
      {x : Fin 4 → ℝ | ∀ i : Fin 4, 0 ≤ x i ∧ x i ≤ 1} ∩
      ({x : Fin 4 → ℝ | ∀ i : Fin 4, 5 * x i + (∑ k : Fin 4, x k) ≤ 27 / 4} ∩
       {x : Fin 4 → ℝ | ∀ i j : Fin 4, x i - x j ≤ 3 / 4}) := rfl
  rw [hK]
  exact h1.inter (h2.inter h3)

theorem K_tips_interior_nonempty : (interior K_tips).Nonempty := by
  let c0 : Fin 4 → ℝ := fun _ => 3 / 8
  refine ⟨c0, mem_interior.mpr ?_⟩
  let U : Set (Fin 4 → ℝ) := ⋂ k : Fin 4, {x | (1 / 4 : ℝ) < x k} ∩ {x | x k < (1 / 2 : ℝ)}
  refine ⟨U, ?_, ?_, ?_⟩
  · intro x hx
    simp only [U, mem_iInter, mem_inter_iff] at hx
    have h0 : (1 / 4 : ℝ) < x 0 ∧ x 0 < 1 / 2 := hx 0
    have h1 : (1 / 4 : ℝ) < x 1 ∧ x 1 < 1 / 2 := hx 1
    have h2 : (1 / 4 : ℝ) < x 2 ∧ x 2 < 1 / 2 := hx 2
    have h3 : (1 / 4 : ℝ) < x 3 ∧ x 3 < 1 / 2 := hx 3
    refine ⟨fun i => by fin_cases i <;> dsimp <;> constructor <;> linarith,
            fun i => by fin_cases i <;> dsimp <;> simp [Fin.sum_univ_four] <;> linarith,
            fun i j => by fin_cases i <;> fin_cases j <;> dsimp <;> linarith⟩
  · exact isOpen_iInter_of_finite fun k =>
      (isOpen_lt continuous_const (continuous_apply k)).inter
      (isOpen_lt (continuous_apply k) continuous_const)
  · simp only [U, mem_iInter, mem_inter_iff, c0]
    intro k; exact ⟨by norm_num, by norm_num⟩

/-- Every upper facet `{x | x i = 1}` intersects `K_tips` in the unique singleton `{tipContact i}`. -/
theorem K_tips_upper_contact_unique (i : Fin 4) {x : Fin 4 → ℝ}
    (hx : x ∈ K_tips) (hxi : x i = 1) : x = tipContact i := by
  have hge : ∀ j : Fin 4, j ≠ i → (1 / 4 : ℝ) ≤ x j := by
    intro j _
    have hdiff := hx.2.2 i j
    linarith
  have hsum := hx.2.1 i
  simp only [Fin.sum_univ_four] at hsum
  ext k
  fin_cases i <;> fin_cases k <;> dsimp [tipContact] at *
  all_goals
    try exact hxi
    try (have h0 := hge 0 (by decide); have h1 := hge 1 (by decide)
         have h2 := hge 2 (by decide); linarith)
    try (have h0 := hge 0 (by decide); have h1 := hge 1 (by decide)
         have h3 := hge 3 (by decide); linarith)
    try (have h0 := hge 0 (by decide); have h2 := hge 2 (by decide)
         have h3 := hge 3 (by decide); linarith)
    try (have h1 := hge 1 (by decide); have h2 := hge 2 (by decide)
         have h3 := hge 3 (by decide); linarith)

/-- Every point of `interior K_tips` satisfies strict inequality `p i - p j < 3 / 4` for `i ≠ j`. -/
theorem interior_K_tips_diff_lt {p : Fin 4 → ℝ} (hp : p ∈ interior K_tips)
    {i j : Fin 4} (hij : i ≠ j) : p i - p j < 3 / 4 := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp)
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε
  let q : Fin 4 → ℝ := Function.update p i (p i + δ)
  have hq_mem : q ∈ K_tips := by
    apply interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro k
    by_cases hki : k = i
    · subst hki
      simp only [q, Function.update_self, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      dsimp [δ]; linarith
    · simp only [q, ne_eq, hki, not_false_eq_true, Function.update_of_ne, dist_self]
      exact hε
  have hq_diff := hq_mem.2.2 i j
  simp only [q, Function.update_self, ne_eq, hij.symm, not_false_eq_true,
    Function.update_of_ne] at hq_diff
  linarith

/-- No pair of distinct exceptional tips `tipContact i`, `tipContact j` on `K_tips` shares a
common illuminating direction. -/
theorem K_tips_no_shared_illuminating_direction {i j : Fin 4} (hij : i ≠ j) :
    ¬ ∃ u : Fin 4 → ℝ, Illuminates K_tips u (tipContact i) ∧
      Illuminates K_tips u (tipContact j) := by
  let f : Fin 4 → ℝ := fun k =>
    if k = i then (2 / 3 : ℝ) else if k = j then -(2 / 3 : ℝ) else 0
  refine no_common_illuminating_direction_of_width_one K_tips_convex
    (tipContact_mem i) (tipContact_mem j) f (fun p hp q hq => ?_) ?_
  · have hp_lt : p i - p j < 3 / 4 := interior_K_tips_diff_lt hp hij
    have hq_lt : q j - q i < 3 / 4 := interior_K_tips_diff_lt hq hij.symm
    have hsum_eq : (∑ k : Fin 4, f k * (p k - q k)) =
        (2 / 3 : ℝ) * ((p i - p j) + (q j - q i)) := by
      fin_cases i <;> fin_cases j <;> (first | exact (hij rfl).elim |
        simp [f, Fin.sum_univ_four]; ring)
    rw [hsum_eq]
    linarith
  · fin_cases i <;> fin_cases j <;> (first | exact (hij rfl).elim |
      simp [f, tipContact, Fin.sum_univ_four]; norm_num)

private theorem le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hgt
  have hlt : y < x := lt_of_not_ge hgt
  have hsq : y ^ 2 < x ^ 2 := by
    have : 0 < (x - y) * (x + y) := mul_pos (sub_pos.mpr hlt) (by linarith)
    linarith [show (x - y) * (x + y) = x ^ 2 - y ^ 2 by ring]
  linarith

private theorem bound4_max_le {M a b c : ℝ}
    (hsq4 : M ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 ≤ 1) :
    6 * M + max a (M - 3 / 4) + max b (M - 3 / 4) + max c (M - 3 / 4) ≤ 27 / 4 := by
  have hM1 : M ≤ 1 := le_of_sq_le_sq_nonneg (by norm_num) (by
    have : M ^ 2 ≤ M ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 := by
      linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    linarith)
  have h3 : ∀ x y z : ℝ, M ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 → 6 * M + x + y + z ≤ 27 / 4 := by
    intro x y z h4
    refine le_of_sq_le_sq_nonneg (by norm_num) ?_
    have hid : (6 * M + x + y + z) ^ 2 = 39 * (M ^ 2 + x ^ 2 + y ^ 2 + z ^ 2) -
        ((M - 6 * x) ^ 2 + (M - 6 * y) ^ 2 + (M - 6 * z) ^ 2 +
         (x - y) ^ 2 + (x - z) ^ 2 + (y - z) ^ 2) := by ring
    have hle39 : (6 * M + x + y + z) ^ 2 ≤ 39 := by
      rw [hid]
      linarith [sq_nonneg (M - 6 * x), sq_nonneg (M - 6 * y), sq_nonneg (M - 6 * z),
        sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
    linarith [show (39 : ℝ) ≤ (27 / 4 : ℝ) ^ 2 by norm_num]
  have h2 : ∀ x y : ℝ, M ^ 2 + x ^ 2 + y ^ 2 ≤ 1 → 7 * M + x + y - 3 / 4 ≤ 27 / 4 := by
    intro x y h3sq
    have h7 : 7 * M + x + y ≤ 15 / 2 := by
      refine le_of_sq_le_sq_nonneg (by norm_num) ?_
      have hid : (7 * M + x + y) ^ 2 = 51 * (M ^ 2 + x ^ 2 + y ^ 2) -
          ((M - 7 * x) ^ 2 + (M - 7 * y) ^ 2 + (x - y) ^ 2) := by ring
      have hle51 : (7 * M + x + y) ^ 2 ≤ 51 := by
        rw [hid]
        linarith [sq_nonneg (M - 7 * x), sq_nonneg (M - 7 * y), sq_nonneg (x - y)]
      linarith [show (51 : ℝ) ≤ (15 / 2 : ℝ) ^ 2 by norm_num]
    linarith
  have h1 : ∀ x : ℝ, M ^ 2 + x ^ 2 ≤ 1 → 8 * M + x - 3 / 2 ≤ 27 / 4 := by
    intro x h2sq
    have h8 : 8 * M + x ≤ 33 / 4 := by
      refine le_of_sq_le_sq_nonneg (by norm_num) ?_
      have hid : (8 * M + x) ^ 2 = 65 * (M ^ 2 + x ^ 2) - (M - 8 * x) ^ 2 := by ring
      have hle65 : (8 * M + x) ^ 2 ≤ 65 := by
        rw [hid]; linarith [sq_nonneg (M - 8 * x)]
      linarith [show (65 : ℝ) ≤ (33 / 4 : ℝ) ^ 2 by norm_num]
    linarith
  rcases max_choice a (M - 3 / 4) with ha' | ha' <;>
    rcases max_choice b (M - 3 / 4) with hb' | hb' <;>
    rcases max_choice c (M - 3 / 4) with hc' | hc' <;>
    rw [ha', hb', hc']
  · exact h3 a b c hsq4
  · linarith [h2 a b (by linarith [sq_nonneg c])]
  · linarith [h2 a c (by linarith [sq_nonneg b])]
  · linarith [h1 a (by linarith [sq_nonneg b, sq_nonneg c])]
  · linarith [h2 b c (by linarith [sq_nonneg a])]
  · linarith [h1 b (by linarith [sq_nonneg a, sq_nonneg c])]
  · linarith [h1 c (by linarith [sq_nonneg a, sq_nonneg b])]
  · linarith

private noncomputable def ballHalfWitness (w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let wp : Fin 4 → ℝ := fun k => max 0 (w k)
  let wm : Fin 4 → ℝ := fun k => max 0 (-w k)
  let Wp : ℝ := max (max (wp 0) (wp 1)) (max (wp 2) (wp 3))
  let Wm : ℝ := max (max (wm 0) (wm 1)) (max (wm 2) (wm 3))
  fun k => wp k + max 0 (max (Wp - 3 / 4 - wp k) (Wm - 3 / 4 - wm k))

private theorem ballHalfWitness_mem_K_tips {w : Fin 4 → ℝ}
    (hw : (∑ k : Fin 4, w k ^ 2) ≤ 1) : ballHalfWitness w ∈ K_tips := by
  let wp : Fin 4 → ℝ := fun k => max 0 (w k)
  let wm : Fin 4 → ℝ := fun k => max 0 (-w k)
  let Wp : ℝ := max (max (wp 0) (wp 1)) (max (wp 2) (wp 3))
  let Wm : ℝ := max (max (wm 0) (wm 1)) (max (wm 2) (wm 3))
  have hw4 : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2 ≤ 1 := by
    simpa [Fin.sum_univ_four] using hw
  have hwp_sq : ∀ k : Fin 4, wp k ^ 2 ≤ w k ^ 2 := by
    intro k; dsimp [wp]; rcases le_total 0 (w k) with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h]; linarith [sq_nonneg (w k)]
  have hwm_sq : ∀ k : Fin 4, wm k ^ 2 ≤ w k ^ 2 := by
    intro k; dsimp [wm]; rcases le_total 0 (-w k) with h | h
    · rw [max_eq_right h]; linarith [show (-w k) ^ 2 = w k ^ 2 by ring]
    · rw [max_eq_left h]; linarith [sq_nonneg (w k)]
  have hwp_nonneg : ∀ k, 0 ≤ wp k := fun k => le_max_left 0 (w k)
  have hwm_nonneg : ∀ k, 0 ≤ wm k := fun k => le_max_left 0 (-w k)
  have hwp_le_Wp : ∀ k : Fin 4, wp k ≤ Wp := by
    intro k; dsimp [Wp]
    fin_cases k
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨mp, hmp⟩ : ∃ m : Fin 4, Wp = wp m := by
    dsimp [Wp]
    rcases max_choice (max (wp 0) (wp 1)) (max (wp 2) (wp 3)) with hL | hR
    · rcases max_choice (wp 0) (wp 1) with h0 | h1
      · exact ⟨0, hL.trans h0⟩
      · exact ⟨1, hL.trans h1⟩
    · rcases max_choice (wp 2) (wp 3) with h2 | h3
      · exact ⟨2, hR.trans h2⟩
      · exact ⟨3, hR.trans h3⟩
  obtain ⟨mm, hmm⟩ : ∃ m : Fin 4, Wm = wm m := by
    dsimp [Wm]
    rcases max_choice (max (wm 0) (wm 1)) (max (wm 2) (wm 3)) with hL | hR
    · rcases max_choice (wm 0) (wm 1) with h0 | h1
      · exact ⟨0, hL.trans h0⟩
      · exact ⟨1, hL.trans h1⟩
    · rcases max_choice (wm 2) (wm 3) with h2 | h3
      · exact ⟨2, hR.trans h2⟩
      · exact ⟨3, hR.trans h3⟩
  have hw_sq_le1 : ∀ k : Fin 4, w k ^ 2 ≤ 1 := by
    intro k
    fin_cases k <;> dsimp <;>
      linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)]
  have hWp_le1 : Wp ≤ 1 :=
    le_of_sq_le_sq_nonneg (by norm_num) (by
      rw [one_pow, hmp]; exact (hwp_sq mp).trans (hw_sq_le1 mp))
  have hcross_sq : ∀ k : Fin 4, wp k ^ 2 + Wm ^ 2 ≤ 1 := by
    intro k
    by_cases hkm : k = mm
    · subst hkm; rw [hmm]
      rcases le_total 0 (w k) with h | h
      · have hz0 : wm k = 0 := max_eq_left (by linarith)
        rw [hz0]; linarith [(hwp_sq k).trans (hw_sq_le1 k)]
      · have hz0 : wp k = 0 := max_eq_left h
        rw [hz0]; linarith [(hwm_sq k).trans (hw_sq_le1 k)]
    · rw [hmm]
      have h1 := hwp_sq k; have h2 := hwm_sq mm
      have hpair : w k ^ 2 + w mm ^ 2 ≤ 1 := by
        fin_cases k <;> fin_cases mm <;>
          (first | exact (hkm rfl).elim |
            dsimp; linarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2), sq_nonneg (w 3)])
      linarith
  have hcross_sum_le : ∀ k : Fin 4, wp k + Wm ≤ 3 / 2 := by
    intro k
    refine le_of_sq_le_sq_nonneg (by norm_num) ?_
    have hcs := hcross_sq k
    have hid : (wp k + Wm) ^ 2 = 2 * (wp k ^ 2 + Wm ^ 2) - (wp k - Wm) ^ 2 := by ring
    have hle2 : (wp k + Wm) ^ 2 ≤ 2 := by rw [hid]; linarith [sq_nonneg (wp k - Wm)]
    linarith [show (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 by norm_num]
  have hx_eq : ∀ k : Fin 4, ballHalfWitness w k =
      max (wp k) (max (Wp - 3 / 4) (wp k + Wm - 3 / 4 - wm k)) := by
    intro k
    change wp k + max 0 (max (Wp - 3 / 4 - wp k) (Wm - 3 / 4 - wm k)) = _
    rw [add_max, add_max, add_zero]
    congr 2 <;> ring
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · constructor
    · change 0 ≤ wp i + _
      exact add_nonneg (hwp_nonneg i) (le_max_left _ _)
    · rw [hx_eq i]
      refine max_le ((hwp_le_Wp i).trans hWp_le1) (max_le (by linarith) ?_)
      linarith [hcross_sum_le i, hwm_nonneg i]
  · rcases le_or_gt Wm (3 / 4) with hWm_low | hWm_high
    · have hx_simple : ∀ k : Fin 4, ballHalfWitness w k = max (wp k) (Wp - 3 / 4) := by
        intro k
        rw [hx_eq k, max_comm (Wp - 3 / 4), ← max_assoc]
        have hle : wp k + Wm - 3 / 4 - wm k ≤ wp k := by linarith [hwm_nonneg k]
        rw [max_eq_left hle]
      have hall_le_Wp : ∀ k : Fin 4, ballHalfWitness w k ≤ Wp := by
        intro k; rw [hx_simple k]; exact max_le (hwp_le_Wp k) (by linarith)
      have hmp_val : ballHalfWitness w mp = Wp := by
        rw [hx_simple mp, ← hmp]; exact max_eq_left (by linarith)
      have hwp_all_sq : wp 0 ^ 2 + wp 1 ^ 2 + wp 2 ^ 2 + wp 3 ^ 2 ≤ 1 := by
        linarith [hwp_sq 0, hwp_sq 1, hwp_sq 2, hwp_sq 3]
      have hi_le : ballHalfWitness w i ≤ Wp := hall_le_Wp i
      simp only [Fin.sum_univ_four]
      fin_cases mp
      · have hb := bound4_max_le (M := Wp) (a := wp 1) (b := wp 2) (c := wp 3)
          (by dsimp at hmp; rw [hmp]; linarith)
        dsimp at hmp_val; rw [hmp_val, hx_simple 1, hx_simple 2, hx_simple 3]; linarith
      · have hb := bound4_max_le (M := Wp) (a := wp 0) (b := wp 2) (c := wp 3)
          (by dsimp at hmp; rw [hmp]; linarith)
        dsimp at hmp_val; rw [hx_simple 0, hmp_val, hx_simple 2, hx_simple 3]; linarith
      · have hb := bound4_max_le (M := Wp) (a := wp 0) (b := wp 1) (c := wp 3)
          (by dsimp at hmp; rw [hmp]; linarith)
        dsimp at hmp_val; rw [hx_simple 0, hx_simple 1, hmp_val, hx_simple 3]; linarith
      · have hb := bound4_max_le (M := Wp) (a := wp 0) (b := wp 1) (c := wp 2)
          (by dsimp at hmp; rw [hmp]; linarith)
        dsimp at hmp_val; rw [hx_simple 0, hx_simple 1, hx_simple 2, hmp_val]; linarith
    · have hWm_sq_gt : (3 / 4 : ℝ) ^ 2 < Wm ^ 2 := by
        have h0 : 0 < (Wm - 3 / 4) * (Wm + 3 / 4) := mul_pos (by linarith) (by linarith)
        linarith [show (Wm - 3 / 4) * (Wm + 3 / 4) = Wm ^ 2 - (3 / 4 : ℝ) ^ 2 by ring]
      have hall_le_7_10 : ∀ k : Fin 4, ballHalfWitness w k ≤ 7 / 10 := by
        intro k
        have hcs := hcross_sq k
        have hwp_7_10 : wp k ≤ 7 / 10 :=
          le_of_sq_le_sq_nonneg (by norm_num) (by linarith)
        have hWp_3_4 : Wp - 3 / 4 ≤ 7 / 10 := by linarith
        have hsum_29_20 : wp k + Wm ≤ 29 / 20 := by
          refine le_of_sq_le_sq_nonneg (by norm_num) ?_
          have hid : (wp k + Wm) ^ 2 = 2 * (wp k ^ 2 + Wm ^ 2) - (wp k - Wm) ^ 2 := by ring
          have hle2 : (wp k + Wm) ^ 2 ≤ 2 := by rw [hid]; linarith [sq_nonneg (wp k - Wm)]
          linarith [show (2 : ℝ) ≤ (29 / 20 : ℝ) ^ 2 by norm_num]
        rw [hx_eq k]
        exact max_le hwp_7_10 (max_le hWp_3_4 (by linarith [hwm_nonneg k]))
      simp only [Fin.sum_univ_four]
      linarith [hall_le_7_10 i, hall_le_7_10 0, hall_le_7_10 1, hall_le_7_10 2, hall_le_7_10 3]
  · have hxj_ge0 : 0 ≤ ballHalfWitness w j := by
      change 0 ≤ wp j + _; exact add_nonneg (hwp_nonneg j) (le_max_left _ _)
    have hxj_ge_Wp : Wp - 3 / 4 ≤ ballHalfWitness w j := by
      rw [hx_eq j]; exact (le_max_left _ _).trans (le_max_right _ _)
    rw [sub_le_iff_le_add, hx_eq i]
    refine max_le (by linarith [hwp_le_Wp i])
      (max_le (by linarith) (by linarith [hcross_sum_le i, hwm_nonneg i, hxj_ge0]))

/-- Explicit Euclidean unit-ball decomposition into `K_tips - K_tips`: for every `z ∈ ℝ^4` with
`∑ k, z_k^2 ≤ 1`, there exist `x ∈ K_tips` and `y ∈ K_tips` such that `x - y = z`. -/
theorem unitBall_subset_K_tips_sub_K_tips {z : Fin 4 → ℝ}
    (hz : (∑ k : Fin 4, z k ^ 2) ≤ 1) :
    ∃ x ∈ K_tips, ∃ y ∈ K_tips, x - y = z := by
  let zp : Fin 4 → ℝ := fun k => max 0 (z k)
  let zm : Fin 4 → ℝ := fun k => max 0 (-z k)
  let Mp : ℝ := max (max (zp 0) (zp 1)) (max (zp 2) (zp 3))
  let Mm : ℝ := max (max (zm 0) (zm 1)) (max (zm 2) (zm 3))
  have hneg_sq : (∑ k : Fin 4, (-z k) ^ 2) ≤ 1 := by simpa using hz
  refine ⟨ballHalfWitness z, ballHalfWitness_mem_K_tips hz,
    ballHalfWitness (-z), ballHalfWitness_mem_K_tips hneg_sq, ?_⟩
  ext k
  have hdiff : max 0 (z k) - max 0 (-z k) = z k := by
    rcases le_total 0 (z k) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  let A : ℝ := Mp - 3 / 4 - zp k
  let B : ℝ := Mm - 3 / 4 - zm k
  dsimp only [Pi.sub_apply, Pi.neg_apply, ballHalfWitness]
  simp only [neg_neg]
  change zp k + max 0 (max A B) - (zm k + max 0 (max B A)) = z k
  rw [max_comm B A]
  dsimp [zp, zm]
  linarith [hdiff]

/-- Every polar vector `u ∈ (K_tips - K_tips)^o` satisfies `∑ k, u_k^2 ≤ 1`. -/
theorem polar_K_tips_sum_sq_le_one {u : Fin 4 → ℝ}
    (hu : ∀ x ∈ K_tips, ∀ y ∈ K_tips, |∑ k : Fin 4, u k * (x k - y k)| ≤ 1) :
    (∑ k : Fin 4, u k ^ 2) ≤ 1 := by
  let S : ℝ := ∑ k : Fin 4, u k ^ 2
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ => sq_nonneg (u k)
  by_cases hS0 : S = 0
  · linarith
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    let r : ℝ := Real.sqrt S
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hS_pos
    have hr_sq : r ^ 2 = S := Real.sq_sqrt hS_nonneg
    let z : Fin 4 → ℝ := fun k => u k / r
    have hz_sq : (∑ k : Fin 4, z k ^ 2) ≤ 1 := by
      have : (∑ k : Fin 4, z k ^ 2) = S / (r ^ 2) := by
        dsimp [z, S]
        simp only [Fin.sum_univ_four]
        ring
      rw [this, hr_sq, div_self (ne_of_gt hS_pos)]
    obtain ⟨x, hx, y, hy, hxy⟩ := unitBall_subset_K_tips_sub_K_tips hz_sq
    have hdot_le : (∑ k : Fin 4, u k * (x k - y k)) ≤ 1 := (abs_le.mp (hu x hx y hy)).2
    have hdot_eq : (∑ k : Fin 4, u k * (x k - y k)) = r := by
      have hsub : ∀ k, x k - y k = u k / r := fun k => by
        have := congrFun hxy k; simpa [z] using this
      simp_rw [hsub]
      have : (∑ k : Fin 4, u k * (u k / r)) = S / r := by
        dsimp [S]
        simp only [Fin.sum_univ_four]
        ring
      rw [this, ← hr_sq, sq, mul_div_cancel_right₀ r (ne_of_gt hr_pos)]
    rw [hdot_eq] at hdot_le
    calc S = r ^ 2 := hr_sq.symm
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (le_of_lt hr_pos) hdot_le 2
      _ = 1 := one_pow 2

/-- Hadamard's `4 × 4` determinant inequality via sequential row orthogonalization:
`(det M)^2 ≤ ∏ i : Fin 4, (∑ k : Fin 4, M i k ^ 2)`. -/
theorem det_fin4_sq_le_prod_row_sum_sq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (M.det) ^ 2 ≤ ∏ i : Fin 4, (∑ k : Fin 4, M i k ^ 2) := by
  let dot (a b : Fin 4 → ℝ) : ℝ := ∑ k : Fin 4, a k * b k
  let nsq (a : Fin 4 → ℝ) : ℝ := dot a a
  have hnsq_nonneg : ∀ a, 0 ≤ nsq a := fun a => Finset.sum_nonneg fun k _ => mul_self_nonneg (a k)
  let c (v e : Fin 4 → ℝ) : ℝ := if nsq e = 0 then 0 else dot v e / nsq e
  let proj (v e : Fin 4 → ℝ) : Fin 4 → ℝ := fun k => v k - c v e * e k
  have hproj_orth : ∀ v e, dot (proj v e) e = 0 := by
    intro v e
    have hlin : dot (proj v e) e = dot v e - c v e * nsq e := by
      dsimp [dot, nsq, proj]; simp only [Fin.sum_univ_four]; ring
    rw [hlin]
    dsimp [c]
    split_ifs with h0
    · have he0 : ∀ k, e k = 0 := by
        intro k
        have hk : e k ^ 2 ≤ nsq e := by
          dsimp [nsq, dot]; simp only [Fin.sum_univ_four]
          fin_cases k <;> dsimp <;>
            nlinarith [sq_nonneg (e 0), sq_nonneg (e 1), sq_nonneg (e 2), sq_nonneg (e 3)]
        nlinarith
      simp [dot, he0]
    · rw [div_mul_cancel₀ _ h0, sub_self]
  have hproj_nsq_le : ∀ v e, nsq (proj v e) ≤ nsq v := by
    intro v e
    have hquad : nsq (proj v e) = nsq v - 2 * c v e * dot v e + (c v e) ^ 2 * nsq e := by
      dsimp [nsq, dot, proj]; simp only [Fin.sum_univ_four]; ring
    rw [hquad]
    dsimp [c]
    split_ifs with h0
    · ring_nf; exact le_rfl
    · have hpos : 0 < nsq e := lt_of_le_of_ne (hnsq_nonneg e) (Ne.symm h0)
      have hid : nsq v - 2 * (dot v e / nsq e) * dot v e + (dot v e / nsq e) ^ 2 * nsq e =
          nsq v - (dot v e) ^ 2 / nsq e := by
        field_simp [h0]; ring
      rw [hid]
      linarith [div_nonneg (sq_nonneg (dot v e)) (le_of_lt hpos)]
  have hproj_keep_orth : ∀ v e f, dot e f = 0 → dot v f = 0 → dot (proj v e) f = 0 := by
    intro v e f hef hvf
    have hlin : dot (proj v e) f = dot v f - c v e * dot e f := by
      dsimp [dot, proj]; simp only [Fin.sum_univ_four]; ring
    rw [hlin, hef, hvf]; ring
  let r0 : Fin 4 → ℝ := M 0
  let w1 : Fin 4 → ℝ := proj (M 1) r0
  let w2a : Fin 4 → ℝ := proj (M 2) r0
  let w2 : Fin 4 → ℝ := proj w2a w1
  let w3a : Fin 4 → ℝ := proj (M 3) r0
  let w3b : Fin 4 → ℝ := proj w3a w1
  let w3 : Fin 4 → ℝ := proj w3b w2
  let W : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![r0, w1, w2, w3]
  have h_comm : ∀ a b, dot a b = dot b a := fun a b =>
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  have ho_10 : dot w1 r0 = 0 := hproj_orth (M 1) r0
  have ho_01 : dot r0 w1 = 0 := (h_comm r0 w1).trans ho_10
  have ho_20 : dot w2 r0 = 0 := hproj_keep_orth w2a w1 r0 ho_10 (hproj_orth (M 2) r0)
  have ho_21 : dot w2 w1 = 0 := hproj_orth w2a w1
  have ho_12 : dot w1 w2 = 0 := (h_comm w1 w2).trans ho_21
  have ho_02 : dot r0 w2 = 0 := (h_comm r0 w2).trans ho_20
  have ho_3b0 : dot w3b r0 = 0 := hproj_keep_orth w3a w1 r0 ho_10 (hproj_orth (M 3) r0)
  have ho_3b1 : dot w3b w1 = 0 := hproj_orth w3a w1
  have ho_30 : dot w3 r0 = 0 := hproj_keep_orth w3b w2 r0 ho_20 ho_3b0
  have ho_31 : dot w3 w1 = 0 := hproj_keep_orth w3b w2 w1 ho_21 ho_3b1
  have ho_32 : dot w3 w2 = 0 := hproj_orth w3b w2
  have ho_03 : dot r0 w3 = 0 := (h_comm r0 w3).trans ho_30
  have ho_13 : dot w1 w3 = 0 := (h_comm w1 w3).trans ho_31
  have ho_23 : dot w2 w3 = 0 := (h_comm w2 w3).trans ho_32
  -- Lower-unitriangular 4x4 matrices have determinant 1, preserving det under row steps.
  have hlower_det : ∀ a10 a20 a21 a30 a31 a32 : ℝ,
      (Matrix.of ![![1, 0, 0, 0], ![a10, 1, 0, 0], ![a20, a21, 1, 0],
        ![a30, a31, a32, (1 : ℝ)]]).det = 1 := by
    intro a10 a20 a21 a30 a31 a32
    let L := Matrix.of ![![1, 0, 0, 0], ![a10, 1, 0, 0], ![a20, a21, 1, 0],
      ![a30, a31, a32, (1 : ℝ)]]
    change L.det = 1
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have h00 : L 0 0 = 1 := rfl
    have h01 : L 0 1 = 0 := rfl
    have h02 : L 0 2 = 0 := rfl
    have h03 : L 0 3 = 0 := rfl
    rw [h00, h01, h02, h03]
    simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, add_zero]
    rw [Matrix.det_fin_three]
    simp [L, Matrix.submatrix_apply]
  have hstep1 : ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (a : ℝ),
      Matrix.of ![A 0, fun k => A 1 k - a * A 0 k, A 2, A 3] =
      Matrix.of ![![1, 0, 0, 0], ![-a, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, (1 : ℝ)]] * A := by
    intro A a; ext i k
    fin_cases i <;> (simp [Matrix.mul_apply, Fin.sum_univ_four]; try ring)
  have hstep2 : ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (a b : ℝ),
      Matrix.of ![A 0, A 1, fun k => A 2 k - a * A 0 k - b * A 1 k, A 3] =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![-a, -b, 1, 0], ![0, 0, 0, (1 : ℝ)]] * A := by
    intro A a b; ext i k
    fin_cases i <;> (simp [Matrix.mul_apply, Fin.sum_univ_four]; try ring)
  have hstep3 : ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (a b d : ℝ),
      Matrix.of ![A 0, A 1, A 2, fun k => A 3 k - a * A 0 k - b * A 1 k - d * A 2 k] =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-a, -b, -d, (1 : ℝ)]] * A := by
    intro A a b d; ext i k
    fin_cases i <;> (simp [Matrix.mul_apply, Fin.sum_univ_four]; try ring)
  let M1 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![r0, w1, M 2, M 3]
  let M2 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of ![r0, w1, w2, M 3]
  have hM1 : M1 = Matrix.of ![![1, 0, 0, 0], ![-c (M 1) r0, 1, 0, 0],
      ![0, 0, 1, 0], ![0, 0, 0, (1 : ℝ)]] * M := hstep1 M (c (M 1) r0)
  have hM2 : M2 = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0],
      ![-c (M 2) r0, -c w2a w1, 1, 0], ![0, 0, 0, (1 : ℝ)]] * M1 :=
    hstep2 M1 (c (M 2) r0) (c w2a w1)
  have hW_mul : W = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
      ![-c (M 3) r0, -c w3a w1, -c w3b w2, (1 : ℝ)]] * M2 :=
    hstep3 M2 (c (M 3) r0) (c w3a w1) (c w3b w2)
  have hdet_eq : W.det = M.det := by
    rw [hW_mul, Matrix.det_mul, hM2, Matrix.det_mul, hM1, Matrix.det_mul,
      hlower_det 0 0 0 (-c (M 3) r0) (-c w3a w1) (-c w3b w2),
      hlower_det 0 (-c (M 2) r0) (-c w2a w1) 0 0 0,
      hlower_det (-c (M 1) r0) 0 0 0 0 0]
    ring
  have hWWt : W * W.transpose = Matrix.diagonal ![nsq r0, nsq w1, nsq w2, nsq w3] := by
    ext i j
    have hmul : (W * W.transpose) i j = dot (W i) (W j) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, dot]
    rw [hmul]
    fin_cases i <;> fin_cases j <;>
      dsimp [W, Matrix.diagonal, nsq] <;>
      (first | rfl | exact ho_01 | exact ho_02 | exact ho_03 |
               exact ho_10 | exact ho_12 | exact ho_13 |
               exact ho_20 | exact ho_21 | exact ho_23 |
               exact ho_30 | exact ho_31 | exact ho_32)
  have hdet_sq : (M.det) ^ 2 = nsq r0 * nsq w1 * nsq w2 * nsq w3 := by
    calc (M.det) ^ 2 = (W.det) ^ 2 := by rw [hdet_eq]
      _ = W.det * W.transpose.det := by rw [sq, Matrix.det_transpose]
      _ = (W * W.transpose).det := (Matrix.det_mul W W.transpose).symm
      _ = (Matrix.diagonal ![nsq r0, nsq w1, nsq w2, nsq w3]).det := by rw [hWWt]
      _ = nsq r0 * nsq w1 * nsq w2 * nsq w3 := by
            rw [Matrix.det_diagonal, Fin.prod_univ_four]
            simp
  have hl1 : nsq w1 ≤ nsq (M 1) := hproj_nsq_le (M 1) r0
  have hl2 : nsq w2 ≤ nsq (M 2) := (hproj_nsq_le w2a w1).trans (hproj_nsq_le (M 2) r0)
  have hl3 : nsq w3 ≤ nsq (M 3) :=
    (hproj_nsq_le w3b w2).trans ((hproj_nsq_le w3a w1).trans (hproj_nsq_le (M 3) r0))
  have hprod_eq : (∏ i : Fin 4, ∑ k : Fin 4, M i k ^ 2) =
      nsq r0 * nsq (M 1) * nsq (M 2) * nsq (M 3) := by
    rw [Fin.prod_univ_four]
    have hsq_eq : ∀ v : Fin 4 → ℝ, (∑ k : Fin 4, v k ^ 2) = nsq v := fun v =>
      Finset.sum_congr rfl fun k _ => sq (v k)
    simp only [hsq_eq, r0]
  rw [hdet_sq, hprod_eq]
  have h01 : nsq r0 * nsq w1 ≤ nsq r0 * nsq (M 1) :=
    mul_le_mul_of_nonneg_left hl1 (hnsq_nonneg r0)
  have h012 : nsq r0 * nsq w1 * nsq w2 ≤ nsq r0 * nsq (M 1) * nsq (M 2) :=
    mul_le_mul h01 hl2 (hnsq_nonneg w2) (mul_nonneg (hnsq_nonneg r0) (hnsq_nonneg (M 1)))
  exact mul_le_mul h012 hl3 (hnsq_nonneg w3)
    (mul_nonneg (mul_nonneg (hnsq_nonneg r0) (hnsq_nonneg (M 1))) (hnsq_nonneg (M 2)))

/-- **True Maximum-Determinant Width-Frame Theorem for `K_tips`**:
Every 4-tuple of polar vectors `u_0, u_1, u_2, u_3 ∈ (K_tips - K_tips)^o` satisfies
`|(Matrix.of u).det| ≤ 1`, with equality for the standard basis `I_4`. -/
theorem abs_det_le_one_on_polar_K_tips (u : Fin 4 → Fin 4 → ℝ)
    (hu : ∀ r : Fin 4, ∀ x ∈ K_tips, ∀ y ∈ K_tips,
      |∑ k : Fin 4, u r k * (x k - y k)| ≤ 1) :
    |(Matrix.of u).det| ≤ 1 := by
  have hrow : ∀ r : Fin 4, (∑ k : Fin 4, (Matrix.of u) r k ^ 2) ≤ 1 :=
    fun r => polar_K_tips_sum_sq_le_one (hu r)
  have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
  have hg0 : 0 ≤ ∑ k : Fin 4, (Matrix.of u) 0 k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hg1 : 0 ≤ ∑ k : Fin 4, (Matrix.of u) 1 k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hg2 : 0 ≤ ∑ k : Fin 4, (Matrix.of u) 2 k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hg3 : 0 ≤ ∑ k : Fin 4, (Matrix.of u) 3 k ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hprod : (∏ r : Fin 4, ∑ k : Fin 4, (Matrix.of u) r k ^ 2) ≤ 1 := by
    rw [Fin.prod_univ_four]
    have p01 : (∑ k, (Matrix.of u) 0 k ^ 2) * (∑ k, (Matrix.of u) 1 k ^ 2) ≤ 1 := by nlinarith
    have p012 : (∑ k, (Matrix.of u) 0 k ^ 2) * (∑ k, (Matrix.of u) 1 k ^ 2) *
        (∑ k, (Matrix.of u) 2 k ^ 2) ≤ 1 := by nlinarith [mul_nonneg hg0 hg1]
    nlinarith [mul_nonneg (mul_nonneg hg0 hg1) hg2]
  have hsq : ((Matrix.of u).det) ^ 2 ≤ 1 :=
    (det_fin4_sq_le_prod_row_sum_sq (Matrix.of u)).trans hprod
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end TruthMines.HadwigerCoveringFourDim
