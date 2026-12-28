module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Constructions
public import TruthMines.Results.LonelyRunnerMixedThresholds.Defs

set_option autoImplicit false

/-!
# Affirmative Resolution of Boundary Convex-Hull Realization for `MLPS_3`

Machine-checked affirmative resolution of Question 3 at `k = 3` of Alathea Jensen, *Mixed
thresholds in the Lonely Runner Conjecture*, `arXiv:2605.27941v1` (May 2026), Section 5, p. 20:

* **Question 3 (Jensen, 2026)**: *"Can the classical LRC point `(1 / (k + 1), …, 1 / (k + 1))` lie
  in the convex hull of other boundary points of `MLPS_k`?"*
* **`classical_lrc_three_in_convexHull_other_boundary`**:
  In dimension `k = 3`, the three pairwise distinct permutations
  `b₁ = (13/36, 7/36, 7/36)`, `b₂ = (7/36, 13/36, 7/36)`, and `b₃ = (7/36, 7/36, 13/36)` all belong
  to `MLPS_3` (proved across every distinct positive speed triple), lie both on the coordinatewise
  upper boundary (`IsCoordUpperBoundary`, so increasing any single coordinate leaves `MLPS_3`) and
  on the topological boundary (`frontier (mixedLonelinessParamSpace 3)`), are distinct from the
  classical diagonal point `c₃ = (1/4, 1/4, 1/4)`, and satisfy
  `(1/3) • b₁ + (1/3) • b₂ + (1/3) • b₃ = c₃`, placing `c₃` in `convexHull ℝ {b₁, b₂, b₃}`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerMixedThresholds

open scoped BigOperators
open MeasureTheory Set TruthMines.LonelyRunnerSpectralGap

/-! ### Single-interval width lemma and periodic-grid Bézout lemma -/

private lemma single_interval_avoids_bad {u v d : ℝ} {s : ℕ}
    (hs : 0 < s) (huv : u ≤ v) (hd_hi : d ≤ 1 / 2) (hw : 2 * d ≤ (s : ℝ) * (v - u)) :
    ∃ t ∈ Set.Icc u v, d ≤ distInt ((s : ℝ) * t) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  let m : ℤ := ⌊(s : ℝ) * u + d⌋
  have hm_le : (m : ℝ) ≤ (s : ℝ) * u + d := Int.floor_le _
  have hm_lt : (s : ℝ) * u + d < (m : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases hleft : (m : ℝ) + d ≤ (s : ℝ) * u
  · exact ⟨u, ⟨le_rfl, huv⟩, distInt_ge_of_Icc m hleft (by linarith)⟩
  · push Not at hleft
    let t : ℝ := ((m : ℝ) + d) / (s : ℝ)
    have hst : (s : ℝ) * t = (m : ℝ) + d := by
      dsimp [t]
      field_simp [hs_pos.ne']
    have htu : u ≤ t := by
      rw [le_div_iff₀ hs_pos, mul_comm]
      linarith
    have htv : t ≤ v := by
      rw [div_le_iff₀ hs_pos, mul_comm]
      linarith
    refine ⟨t, ⟨htu, htv⟩, ?_⟩
    rw [hst]
    exact distInt_ge_of_Icc m le_rfl (by linarith)

private lemma periodic_grid_bezout_witness {a0 b0 g s3 : ℕ} {d1 d2 d3 t0 : ℝ}
    (hg : 2 ≤ g) (hcop : Nat.Coprime s3 g) (hd3_le : d3 ≤ 1 / 4)
    (ht0_1 : d1 ≤ distInt ((a0 : ℝ) * t0))
    (ht0_2 : d2 ≤ distInt ((b0 : ℝ) * t0)) :
    ∃ t : ℝ,
      d1 ≤ distInt (((g * a0 : ℕ) : ℝ) * t) ∧
      d2 ≤ distInt (((g * b0 : ℕ) : ℝ) * t) ∧
      d3 ≤ distInt ((s3 : ℝ) * t) := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have hg_ge2 : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  let r : ℤ := ⌈(g : ℝ) * d3 - (s3 : ℝ) * t0⌉
  have hr_ge : (g : ℝ) * d3 - (s3 : ℝ) * t0 ≤ (r : ℝ) := Int.le_ceil _
  have hr_lt : (r : ℝ) < (g : ℝ) * d3 - (s3 : ℝ) * t0 + 1 := Int.ceil_lt_add_one _
  have hbez : (s3 : ℤ) * Nat.gcdA s3 g + (g : ℤ) * Nat.gcdB s3 g = 1 := by
    have h := Nat.gcd_eq_gcd_ab s3 g
    rw [hcop.gcd_eq_one] at h
    simpa using h.symm
  let k : ℤ := r * Nat.gcdA s3 g
  let m : ℤ := -r * Nat.gcdB s3 g
  have hrel : (s3 : ℤ) * k - (g : ℤ) * m = r := by
    dsimp [k, m]
    calc
      (s3 : ℤ) * (r * Nat.gcdA s3 g) - (g : ℤ) * (-r * Nat.gcdB s3 g)
          = r * ((s3 : ℤ) * Nat.gcdA s3 g + (g : ℤ) * Nat.gcdB s3 g) := by ring
      _ = r * 1 := by rw [hbez]
      _ = r := mul_one r
  let t : ℝ := (t0 + (k : ℝ)) / (g : ℝ)
  have hdist_add_int : ∀ (x : ℝ) (z : ℤ), distInt (x + (z : ℝ)) = distInt x := by
    intro x z
    apply le_antisymm
    · rw [le_distInt_iff_forall_int]
      intro w
      have := distInt_le_abs_sub_int (x + (z : ℝ)) (w + z)
      have hsub : x + (z : ℝ) - ((w + z : ℤ) : ℝ) = x - (w : ℝ) := by push_cast; ring
      rwa [hsub] at this
    · rw [le_distInt_iff_forall_int]
      intro w
      have := distInt_le_abs_sub_int x (w - z)
      have hsub : x - ((w - z : ℤ) : ℝ) = x + (z : ℝ) - (w : ℝ) := by push_cast; ring
      rwa [hsub] at this
  refine ⟨t, ?_, ?_, ?_⟩
  · have hmul : ((g * a0 : ℕ) : ℝ) * t = (a0 : ℝ) * t0 + ((a0 : ℤ) * k : ℤ) := by
      dsimp [t]
      push_cast
      field_simp [hg_pos.ne']
    rw [hmul, hdist_add_int]
    exact ht0_1
  · have hmul : ((g * b0 : ℕ) : ℝ) * t = (b0 : ℝ) * t0 + ((b0 : ℤ) * k : ℤ) := by
      dsimp [t]
      push_cast
      field_simp [hg_pos.ne']
    rw [hmul, hdist_add_int]
    exact ht0_2
  · have hrel_r : (s3 : ℝ) * (k : ℝ) = (g : ℝ) * (m : ℝ) + (r : ℝ) := by
      have : ((s3 : ℤ) * k - (g : ℤ) * m : ℝ) = (r : ℝ) := by exact_mod_cast hrel
      push_cast at this
      linarith
    have hst3 : (s3 : ℝ) * t = (m : ℝ) + ((s3 : ℝ) * t0 + (r : ℝ)) / (g : ℝ) := by
      dsimp [t]
      field_simp [hg_pos.ne']
      linarith
    rw [hst3]
    apply distInt_ge_of_Icc m
    · have : d3 ≤ ((s3 : ℝ) * t0 + (r : ℝ)) / (g : ℝ) := by
        rw [le_div_iff₀ hg_pos, mul_comm]
        linarith
      linarith
    · have hinv : 1 / (g : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hg_ge2
      have hhi : ((s3 : ℝ) * t0 + (r : ℝ)) / (g : ℝ) ≤ d3 + 1 / (g : ℝ) := by
        rw [div_le_iff₀ hg_pos]
        have : (d3 + 1 / (g : ℝ)) * (g : ℝ) = (g : ℝ) * d3 + 1 := by
          field_simp [hg_pos.ne']
        linarith
      linarith

/-! ### 2D periodic-convolution measure identity and unit-telescoping floor lower bound -/

private def safeSeg (s i : ℕ) (d : ℝ) : Set ℝ :=
  Set.Icc (((i : ℝ) + d) / (s : ℝ)) (((i : ℝ) + 1 - d) / (s : ℝ))

private def safePeriodicUnion (s : ℕ) (d : ℝ) : Set ℝ :=
  ⋃ i ∈ Finset.range s, safeSeg s i d

private lemma mem_safePeriodicUnion_imp {s : ℕ} {d t : ℝ}
    (hs : 0 < s) (hd_pos : 0 < d) (ht : t ∈ safePeriodicUnion s d) :
    t ∈ Set.Ico (0 : ℝ) 1 ∧ d ≤ distInt ((s : ℝ) * t) := by
  simp only [safePeriodicUnion, Set.mem_iUnion, Finset.mem_range] at ht
  rcases ht with ⟨i, hi, hti⟩
  rcases hti with ⟨hlo, hhi⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by positivity
  have hi_le : (i : ℝ) + 1 ≤ (s : ℝ) := by
    have : i + 1 ≤ s := hi
    exact_mod_cast this
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have : (0 : ℝ) ≤ ((i : ℝ) + d) / (s : ℝ) := by positivity
    linarith
  · have hlt_num : (i : ℝ) + 1 - d < (s : ℝ) := by linarith
    have : ((i : ℝ) + 1 - d) / (s : ℝ) < 1 := by rwa [div_lt_one hs_pos]
    linarith
  · have hst_lo : ((i : ℤ) : ℝ) + d ≤ (s : ℝ) * t := by
      have := (div_le_iff₀ hs_pos).mp hlo
      push_cast
      linarith
    have hst_hi : (s : ℝ) * t ≤ ((i : ℤ) : ℝ) + 1 - d := by
      have := (le_div_iff₀ hs_pos).mp hhi
      push_cast
      linarith
    exact distInt_ge_of_Icc (i : ℤ) hst_lo hst_hi

private lemma measurableSet_safePeriodicUnion (s : ℕ) (d : ℝ) :
    MeasurableSet (safePeriodicUnion s d) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

private lemma safeSeg_disjoint {s : ℕ} {d : ℝ} (hs : 0 < s) (hd_pos : 0 < d) :
    Set.PairwiseDisjoint (↑(Finset.range s) : Set ℕ) (fun i => safeSeg s i d) := by
  intro i hi j hj hij
  rw [Function.onFun, Set.disjoint_iff]
  intro t ⟨hti, htj⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  wlog hlt : i < j generalizing i j
  · have hgt : j < i := by omega
    exact this hj hi hij.symm htj hti hgt
  have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by
    have : i + 1 ≤ j := hlt
    exact_mod_cast this
  have h1 : t ≤ ((i : ℝ) + 1 - d) / (s : ℝ) := hti.2
  have h2 : ((j : ℝ) + d) / (s : ℝ) ≤ t := htj.1
  have h3 : ((i : ℝ) + 1 - d) / (s : ℝ) < ((j : ℝ) + d) / (s : ℝ) := by
    apply div_lt_div_of_pos_right _ hs_pos
    linarith
  linarith

private lemma volume_safePeriodicUnion {s : ℕ} {d : ℝ}
    (hs : 0 < s) (hd_pos : 0 < d) (hd_hi : d ≤ 1 / 2) :
    volume (safePeriodicUnion s d) = ENNReal.ofReal (1 - 2 * d) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  rw [safePeriodicUnion, measure_biUnion_finset (safeSeg_disjoint hs hd_pos)
    (fun _ _ => measurableSet_Icc)]
  have hterm : ∀ i ∈ Finset.range s,
      volume (safeSeg s i d) = ENNReal.ofReal ((1 - 2 * d) / (s : ℝ)) := by
    intro i _
    dsimp [safeSeg]
    rw [Real.volume_Icc]
    congr 1
    field_simp [hs_pos.ne']
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
  have hnn : 0 ≤ (1 - 2 * d) / (s : ℝ) := div_nonneg (by linarith) hs_pos.le
  rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hs_pos.ne']

private lemma ovLen_add_split {A B C M D : ℝ} (_hAB : A ≤ B) (hCM : C ≤ M) (hMD : M ≤ D) :
    ovLen A B C D = ovLen A B C M + ovLen A B M D := by
  dsimp [ovLen]
  by_cases hMA : M ≤ A
  · have h1 : min B M - max A C ≤ 0 := by
      have : min B M ≤ M := min_le_right B M
      have : A ≤ max A C := le_max_left A C
      linarith
    have h2 : max A M = A := max_eq_left hMA
    have h3 : max A C = A := max_eq_left (le_trans hCM hMA)
    rw [max_eq_left h1, zero_add, h2, h3]
  · push Not at hMA
    by_cases hBM : B ≤ M
    · have h1 : min B D = B := min_eq_left (le_trans hBM hMD)
      have h2 : min B M = B := min_eq_left hBM
      have h3 : min B D - max A M ≤ 0 := by
        rw [h1]
        have : M ≤ max A M := le_max_right A M
        linarith
      rw [max_eq_left h3, add_zero, h1, h2]
    · push Not at hBM
      have hminM : min B M = M := min_eq_right hBM.le
      have hmaxM : max A M = M := max_eq_right hMA.le
      have hmaxAC_le_M : max A C ≤ M := max_le hMA.le hCM
      have hM_le_minBD : M ≤ min B D := le_min hBM.le hMD
      rw [hminM, hmaxM,
        max_eq_right (sub_nonneg.mpr hmaxAC_le_M),
        max_eq_right (sub_nonneg.mpr hM_le_minBD),
        max_eq_right (sub_nonneg.mpr (le_trans hmaxAC_le_M hM_le_minBD))]
      ring

private lemma ovLen_symm_shift (A B C D : ℝ) (k : ℤ) :
    ovLen A B ((k : ℝ) + C) ((k : ℝ) + D) = ovLen C D ((-(k : ℤ) : ℝ) + A) ((-(k : ℤ) : ℝ) + B) := by
  dsimp [ovLen]
  congr 1
  have h1 : min B ((k : ℝ) + D) = (k : ℝ) + min (-(k : ℝ) + B) D := by
    by_cases h : B ≤ (k : ℝ) + D
    · rw [min_eq_left h, min_eq_left (by linarith)]; ring
    · push Not at h; rw [min_eq_right h.le, min_eq_right (by linarith)]
  have h2 : max A ((k : ℝ) + C) = (k : ℝ) + max (-(k : ℝ) + A) C := by
    by_cases h : A ≤ (k : ℝ) + C
    · rw [max_eq_right h, max_eq_right (by linarith)]
    · push Not at h; rw [max_eq_left h.le, max_eq_left (by linarith)]; ring
  rw [h1, h2, min_comm (-(k : ℝ) + B) D, max_comm (-(k : ℝ) + A) C]
  ring

private lemma sum_ovLen_unit_telescopes {A B C : ℝ} {n0 n1 : ℤ}
    (hAB : A ≤ B) (hlo : (n0 : ℝ) + C ≤ A) (hhi : B ≤ (n1 : ℝ) + C) :
    ∑ k ∈ Finset.Ico n0 n1, ovLen A B ((k : ℝ) + C) (((k + 1 : ℤ) : ℝ) + C) = B - A := by
  by_cases hle : n0 ≤ n1
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n1 = n0 + (m : ℤ) := ⟨(n1 - n0).toNat, by omega⟩
    induction m generalizing B with
    | zero =>
        simp only [Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty]
        push_cast at hhi
        linarith
    | succ m ih =>
        have hIco : Finset.Ico n0 (n0 + ((m + 1 : ℕ) : ℤ)) =
            insert (n0 + (m : ℤ)) (Finset.Ico n0 (n0 + (m : ℤ))) := by
          ext k
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnotmem : (n0 + (m : ℤ)) ∉ Finset.Ico n0 (n0 + (m : ℤ)) := by
          simp
        rw [hIco, Finset.sum_insert hnotmem]
        let M : ℝ := ((n0 + (m : ℤ) : ℤ) : ℝ) + C
        by_cases hMB : M ≤ A
        · have hzero_prev : ∑ k ∈ Finset.Ico n0 (n0 + (m : ℤ)),
              ovLen A B ((k : ℝ) + C) (((k + 1 : ℤ) : ℝ) + C) = 0 := by
            apply Finset.sum_eq_zero
            intro k hk
            simp only [Finset.mem_Ico] at hk
            have hk1 : ((k + 1 : ℤ) : ℝ) + C ≤ M := by
              dsimp [M]; push_cast; linarith [show (k : ℝ) + 1 ≤ (n0 : ℝ) + (m : ℝ) by exact_mod_cast hk.2]
            dsimp [ovLen]
            apply max_eq_left
            have : min B (((k + 1 : ℤ) : ℝ) + C) ≤ ((k + 1 : ℤ) : ℝ) + C := min_le_right _ _
            have : A ≤ max A ((k : ℝ) + C) := le_max_left _ _
            linarith
          rw [hzero_prev, add_zero]
          dsimp [ovLen]
          have hmin : min B (((n0 + (m : ℤ) + 1 : ℤ) : ℝ) + C) = B := by
            apply min_eq_left
            push_cast at hhi ⊢
            linarith
          have hmax : max A (((n0 + (m : ℤ) : ℤ) : ℝ) + C) = A := max_eq_left hMB
          rw [hmin, hmax, max_eq_right (sub_nonneg.mpr hAB)]
        · push Not at hMB
          by_cases hBM : B ≤ M
          · have htop0 : ovLen A B (((n0 + (m : ℤ) : ℤ) : ℝ) + C)
                (((n0 + (m : ℤ) + 1 : ℤ) : ℝ) + C) = 0 := by
              dsimp [ovLen]
              apply max_eq_left
              have : min B (((n0 + (m : ℤ) + 1 : ℤ) : ℝ) + C) ≤ B := min_le_left _ _
              have : M ≤ max A M := le_max_right _ _
              dsimp [M] at this hBM
              linarith
            rw [htop0, zero_add]
            exact ih hAB hBM (by omega)
          · push Not at hBM
            have htop : ovLen A B (((n0 + (m : ℤ) : ℤ) : ℝ) + C)
                (((n0 + (m : ℤ) + 1 : ℤ) : ℝ) + C) = B - M := by
              dsimp [ovLen]
              have hmin : min B (((n0 + (m : ℤ) + 1 : ℤ) : ℝ) + C) = B := by
                apply min_eq_left
                push_cast at hhi ⊢
                linarith
              have hmax : max A (((n0 + (m : ℤ) : ℤ) : ℝ) + C) = M := max_eq_right hMB.le
              rw [hmin, hmax, max_eq_right (by linarith)]
            have hprev_eq : ∑ k ∈ Finset.Ico n0 (n0 + (m : ℤ)),
                ovLen A B ((k : ℝ) + C) (((k + 1 : ℤ) : ℝ) + C) =
                ∑ k ∈ Finset.Ico n0 (n0 + (m : ℤ)),
                ovLen A M ((k : ℝ) + C) (((k + 1 : ℤ) : ℝ) + C) := by
              apply Finset.sum_congr rfl
              intro k hk
              simp only [Finset.mem_Ico] at hk
              have hk1 : ((k + 1 : ℤ) : ℝ) + C ≤ M := by
                dsimp [M]; push_cast; linarith [show (k : ℝ) + 1 ≤ (n0 : ℝ) + (m : ℝ) by exact_mod_cast hk.2]
              dsimp [ovLen]
              rw [min_eq_right (le_trans hk1 hBM.le), min_eq_right hk1]
            rw [htop, hprev_eq, ih hMB.le le_rfl (by omega)]
            ring
  · have hEmpty : Finset.Ico n0 n1 = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hEmpty, Finset.sum_empty]
    have hn_lt : (n1 : ℝ) < (n0 : ℝ) := by
      exact_mod_cast (show n1 < n0 by omega)
    linarith

private lemma sum_ovLen_multi_unit_ge {A B C D : ℝ} {klo khi : ℤ} (q : ℕ)
    (hAB : A ≤ B) (hq_le : C + (q : ℝ) ≤ D)
    (hklo : (klo : ℝ) + D ≤ A) (hkhi : B ≤ (khi : ℝ) + C + 1) :
    (q : ℝ) * (B - A) ≤ ∑ k ∈ Finset.Icc klo khi, ovLen A B ((k : ℝ) + C) ((k : ℝ) + D) := by
  have hsplit_q : ∀ k : ℤ,
      ∑ r ∈ Finset.range q, ovLen A B (((k + (r : ℤ) : ℤ) : ℝ) + C) (((k + (r : ℤ) + 1 : ℤ) : ℝ) + C) ≤
        ovLen A B ((k : ℝ) + C) ((k : ℝ) + D) := by
    intro k
    have heq_q : ∑ r ∈ Finset.range q,
        ovLen A B (((k + (r : ℤ) : ℤ) : ℝ) + C) (((k + (r : ℤ) + 1 : ℤ) : ℝ) + C) =
        ovLen A B ((k : ℝ) + C) ((k : ℝ) + C + (q : ℝ)) := by
      induction q with
      | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero]
          dsimp [ovLen]
          apply (max_eq_left ?_).symm
          have : min B ((k : ℝ) + C) ≤ (k : ℝ) + C := min_le_right _ _
          have : (k : ℝ) + C ≤ max A ((k : ℝ) + C) := le_max_right _ _
          linarith
      | succ m ih =>
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
          rw [Finset.sum_range_succ, ih (by push_cast at hq_le; linarith)]
          have h1 : (((k + (m : ℤ) : ℤ) : ℝ) + C) = (k : ℝ) + C + (m : ℝ) := by push_cast; ring
          have h2 : (((k + (m : ℤ) + 1 : ℤ) : ℝ) + C) = (k : ℝ) + C + ((m + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [h1, h2]
          exact (ovLen_add_split hAB (by linarith) (by push_cast; linarith)).symm
    rw [heq_q]
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    have h1 := ovLen_add_split hAB (show (k : ℝ) + C ≤ (k : ℝ) + C + (q : ℝ) by linarith)
      (show (k : ℝ) + C + (q : ℝ) ≤ (k : ℝ) + D by linarith)
    linarith [ovLen_nonneg A B ((k : ℝ) + C + (q : ℝ)) ((k : ℝ) + D)]
  calc
    (q : ℝ) * (B - A)
        = ∑ r ∈ Finset.range q, (B - A) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ∑ r ∈ Finset.range q,
          ∑ k ∈ Finset.Icc klo khi,
            ovLen A B (((k + (r : ℤ) : ℤ) : ℝ) + C) (((k + (r : ℤ) + 1 : ℤ) : ℝ) + C) := by
          apply Finset.sum_congr rfl
          intro r hr
          have hr_lt : r < q := Finset.mem_range.mp hr
          have hbij : ∑ k ∈ Finset.Icc klo khi,
              ovLen A B (((k + (r : ℤ) : ℤ) : ℝ) + C) (((k + (r : ℤ) + 1 : ℤ) : ℝ) + C) =
              ∑ n ∈ Finset.Ico (klo + (r : ℤ)) (khi + (r : ℤ) + 1),
                ovLen A B ((n : ℝ) + C) (((n + 1 : ℤ) : ℝ) + C) := by
            refine Finset.sum_bij (fun k _ => k + (r : ℤ)) ?_ ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_Icc, Finset.mem_Ico] at hk ⊢
              omega
            · intro k1 _ k2 _ h; omega
            · intro n hn
              simp only [Finset.mem_Ico, Finset.mem_Icc] at hn ⊢
              exact ⟨n - (r : ℤ), ⟨by omega, by omega⟩, by omega⟩
            · intro k _; rfl
          rw [hbij, sum_ovLen_unit_telescopes hAB]
          · push_cast
            have hr_le : (r : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_of_lt hr_lt)
            linarith
          · push_cast
            have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by positivity
            linarith
    _ = ∑ k ∈ Finset.Icc klo khi,
          ∑ r ∈ Finset.range q,
            ovLen A B (((k + (r : ℤ) : ℤ) : ℝ) + C) (((k + (r : ℤ) + 1 : ℤ) : ℝ) + C) :=
          Finset.sum_comm
    _ ≤ ∑ k ∈ Finset.Icc klo khi, ovLen A B ((k : ℝ) + C) ((k : ℝ) + D) :=
          Finset.sum_le_sum fun k _ => hsplit_q k

private lemma volume_safePeriodicUnion_inter_coprime {g a b : ℕ} {d1 d2 : ℝ}
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hd1_pos : 0 < d1) (_hd1_hi : d1 ≤ 1 / 2)
    (hd2_pos : 0 < d2) (_hd2_hi : d2 ≤ 1 / 2) :
    volume (safePeriodicUnion (g * a) d1 ∩ safePeriodicUnion (g * b) d2) =
      ENNReal.ofReal ((1 / ((a : ℝ) * (b : ℝ))) *
        ∑ k ∈ Finset.Icc (-(a : ℤ) + 1) ((b : ℤ) - 1),
          ovLen ((b : ℝ) * d1) ((b : ℝ) * (1 - d1))
            ((k : ℝ) + (a : ℝ) * d2) ((k : ℝ) + (a : ℝ) * (1 - d2))) := by
  have hga : 0 < g * a := Nat.mul_pos hg ha
  have hgb : 0 < g * b := Nat.mul_pos hg hb
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  let P : Finset (ℕ × ℕ) := Finset.range (g * a) ×ˢ Finset.range (g * b)
  have hinter_eq : safePeriodicUnion (g * a) d1 ∩ safePeriodicUnion (g * b) d2 =
      ⋃ p ∈ P, (safeSeg (g * a) p.1 d1 ∩ safeSeg (g * b) p.2 d2) := by
    ext t
    simp only [safePeriodicUnion, P, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_product,
      Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨⟨i, hi, hti⟩, ⟨j, hj, htj⟩⟩
      exact ⟨i, j, ⟨hi, hj⟩, hti, htj⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, hti, htj⟩
      exact ⟨⟨i, hi, hti⟩, ⟨j, hj, htj⟩⟩
  have hpdisj : Set.PairwiseDisjoint (↑P : Set (ℕ × ℕ))
      (fun p => safeSeg (g * a) p.1 d1 ∩ safeSeg (g * b) p.2 d2) := by
    intro p1 hp1 p2 hp2 hne
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp1) with ⟨hp1a, hp1b⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp2) with ⟨hp2a, hp2b⟩
    rw [Function.onFun]
    by_cases h1 : p1.1 ≠ p2.1
    · exact ((safeSeg_disjoint hga hd1_pos hp1a hp2a h1).mono_left Set.inter_subset_left).mono_right
        Set.inter_subset_left
    · push Not at h1
      have h2 : p1.2 ≠ p2.2 := fun h => hne (Prod.ext h1 h)
      exact ((safeSeg_disjoint hgb hd2_pos hp1b hp2b h2).mono_left Set.inter_subset_right).mono_right
        Set.inter_subset_right
  rw [hinter_eq, measure_biUnion_finset hpdisj (fun _ _ => measurableSet_Icc.inter measurableSet_Icc)]
  have hgab_pos : (0 : ℝ) < (g : ℝ) * (a : ℝ) * (b : ℝ) := by positivity
  have hinv_nn : (0 : ℝ) ≤ 1 / ((g : ℝ) * (a : ℝ) * (b : ℝ)) := by positivity
  let cellReal (i j : ℕ) : ℝ :=
    (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
      ovLen ((b : ℝ) * d1) ((b : ℝ) * (1 - d1))
        ((((a : ℤ) * (j : ℤ) - (b : ℤ) * (i : ℤ) : ℤ) : ℝ) + (a : ℝ) * d2)
        ((((a : ℤ) * (j : ℤ) - (b : ℤ) * (i : ℤ) : ℤ) : ℝ) + (a : ℝ) * (1 - d2))
  have hcell_nn : ∀ i j : ℕ, 0 ≤ cellReal i j := fun i j =>
    mul_nonneg hinv_nn (ovLen_nonneg _ _ _ _)
  have hcell : ∀ p ∈ P,
      volume (safeSeg (g * a) p.1 d1 ∩ safeSeg (g * b) p.2 d2) = ENNReal.ofReal (cellReal p.1 p.2) := by
    intro p _
    dsimp [safeSeg, cellReal, ovLen]
    rw [Set.Icc_inter_Icc, Real.volume_Icc]
    have hdiff : min (((p.1 : ℝ) + 1 - d1) / (((g * a : ℕ) : ℝ))) (((p.2 : ℝ) + 1 - d2) / (((g * b : ℕ) : ℝ))) -
        max (((p.1 : ℝ) + d1) / (((g * a : ℕ) : ℝ))) (((p.2 : ℝ) + d2) / (((g * b : ℕ) : ℝ))) =
        (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
          (min ((b : ℝ) * (1 - d1))
              ((((a : ℤ) * (p.2 : ℤ) - (b : ℤ) * (p.1 : ℤ) : ℤ) : ℝ) + (a : ℝ) * (1 - d2)) -
           max ((b : ℝ) * d1)
              ((((a : ℤ) * (p.2 : ℤ) - (b : ℤ) * (p.1 : ℤ) : ℤ) : ℝ) + (a : ℝ) * d2)) := by
      push_cast
      have hmin_scale : min (((p.1 : ℝ) + 1 - d1) / ((g : ℝ) * (a : ℝ)))
          (((p.2 : ℝ) + 1 - d2) / ((g : ℝ) * (b : ℝ))) =
          (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
            ((b : ℝ) * (p.1 : ℝ) +
              min ((b : ℝ) * (1 - d1))
                (((a : ℝ) * (p.2 : ℝ) - (b : ℝ) * (p.1 : ℝ)) + (a : ℝ) * (1 - d2))) := by
        have hL : ((p.1 : ℝ) + 1 - d1) / ((g : ℝ) * (a : ℝ)) =
            (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) * ((b : ℝ) * (p.1 : ℝ) + (b : ℝ) * (1 - d1)) := by
          field_simp [hg_r.ne', ha_r.ne', hb_r.ne']
          ring
        have hR : ((p.2 : ℝ) + 1 - d2) / ((g : ℝ) * (b : ℝ)) =
            (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
              ((b : ℝ) * (p.1 : ℝ) + (((a : ℝ) * (p.2 : ℝ) - (b : ℝ) * (p.1 : ℝ)) + (a : ℝ) * (1 - d2))) := by
          field_simp [hg_r.ne', ha_r.ne', hb_r.ne']
          ring
        rw [hL, hR, ← mul_min_of_nonneg _ _ hinv_nn, add_min]
      have hmax_scale : max (((p.1 : ℝ) + d1) / ((g : ℝ) * (a : ℝ)))
          (((p.2 : ℝ) + d2) / ((g : ℝ) * (b : ℝ))) =
          (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
            ((b : ℝ) * (p.1 : ℝ) +
              max ((b : ℝ) * d1)
                (((a : ℝ) * (p.2 : ℝ) - (b : ℝ) * (p.1 : ℝ)) + (a : ℝ) * d2)) := by
        have hL : ((p.1 : ℝ) + d1) / ((g : ℝ) * (a : ℝ)) =
            (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) * ((b : ℝ) * (p.1 : ℝ) + (b : ℝ) * d1) := by
          field_simp [hg_r.ne', ha_r.ne', hb_r.ne']
        have hR : ((p.2 : ℝ) + d2) / ((g : ℝ) * (b : ℝ)) =
            (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
              ((b : ℝ) * (p.1 : ℝ) + (((a : ℝ) * (p.2 : ℝ) - (b : ℝ) * (p.1 : ℝ)) + (a : ℝ) * d2)) := by
          field_simp [hg_r.ne', ha_r.ne', hb_r.ne']
          ring
        rw [hL, hR, ← mul_max_of_nonneg _ _ hinv_nn, add_max]
      rw [hmin_scale, hmax_scale]
      ring
    rw [hdiff]
    set X := min ((b : ℝ) * (1 - d1))
        ((((a : ℤ) * (p.2 : ℤ) - (b : ℤ) * (p.1 : ℤ) : ℤ) : ℝ) + (a : ℝ) * (1 - d2)) -
      max ((b : ℝ) * d1)
        ((((a : ℤ) * (p.2 : ℤ) - (b : ℤ) * (p.1 : ℤ) : ℤ) : ℝ) + (a : ℝ) * d2)
    rcases le_or_gt X 0 with hX0 | hXpos
    · rw [max_eq_left hX0, mul_zero, ENNReal.ofReal_zero]
      exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hinv_nn hX0)
    · rw [max_eq_right hXpos.le]
  rw [Finset.sum_congr rfl hcell, ← ENNReal.ofReal_sum_of_nonneg (fun p _ => hcell_nn p.1 p.2)]
  congr 1
  have hvanish_outside : ∀ k : ℤ, (k ≤ -(a : ℤ) ∨ (b : ℤ) ≤ k) →
      ovLen ((b : ℝ) * d1) ((b : ℝ) * (1 - d1)) ((k : ℝ) + (a : ℝ) * d2) ((k : ℝ) + (a : ℝ) * (1 - d2)) = 0 := by
    intro k hk
    dsimp [ovLen]
    apply max_eq_left
    rcases hk with hle | hge
    · have hk_r : (k : ℝ) ≤ -(a : ℝ) := by exact_mod_cast hle
      have : min ((b : ℝ) * (1 - d1)) ((k : ℝ) + (a : ℝ) * (1 - d2)) ≤ (k : ℝ) + (a : ℝ) * (1 - d2) :=
        min_le_right _ _
      have : (b : ℝ) * d1 ≤ max ((b : ℝ) * d1) ((k : ℝ) + (a : ℝ) * d2) := le_max_left _ _
      nlinarith
    · have hk_r : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      have : min ((b : ℝ) * (1 - d1)) ((k : ℝ) + (a : ℝ) * (1 - d2)) ≤ (b : ℝ) * (1 - d1) :=
        min_le_left _ _
      have : (k : ℝ) + (a : ℝ) * d2 ≤ max ((b : ℝ) * d1) ((k : ℝ) + (a : ℝ) * d2) := le_max_right _ _
      nlinarith
  let Q1 : Finset (ℕ × ℕ) := Finset.range a ×ˢ Finset.range b
  have hsum_blocks : ∑ p ∈ P, cellReal p.1 p.2 =
      (g : ℝ) * ∑ q ∈ Q1, cellReal q.1 q.2 := by
    let G2 : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (Finset.range g ×ˢ Finset.range g) ×ˢ Q1
    have hbijG : ∑ p ∈ P, cellReal p.1 p.2 =
        ∑ x ∈ G2, cellReal (x.1.1 * a + x.2.1) (x.1.2 * b + x.2.2) := by
      refine Finset.sum_bij
        (fun p _ => ((p.1 / a, p.2 / b), (p.1 % a, p.2 % b))) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [P, G2, Q1, Finset.mem_product, Finset.mem_range] at hp ⊢
        refine ⟨⟨Nat.div_lt_of_lt_mul (by linarith [hp.1]), Nat.div_lt_of_lt_mul (by linarith [hp.2])⟩,
          ⟨Nat.mod_lt _ ha, Nat.mod_lt _ hb⟩⟩
      · intro p1 _ p2 _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨hd1, hd2⟩, ⟨hm1, hm2⟩⟩
        apply Prod.ext
        · rw [← Nat.div_add_mod p1.1 a, ← Nat.div_add_mod p2.1 a, hd1, hm1]
        · rw [← Nat.div_add_mod p1.2 b, ← Nat.div_add_mod p2.2 b, hd2, hm2]
      · intro x hx
        simp only [G2, Q1, Finset.mem_product, Finset.mem_range] at hx
        rcases hx with ⟨⟨hr1, hr2⟩, ⟨hi0, hj0⟩⟩
        refine ⟨(x.1.1 * a + x.2.1, x.1.2 * b + x.2.2), ?_, ?_⟩
        · simp only [P, Finset.mem_product, Finset.mem_range]
          exact ⟨by nlinarith, by nlinarith⟩
        · have hd1 : (x.1.1 * a + x.2.1) / a = x.1.1 := by
            rw [Nat.mul_comm x.1.1 a, Nat.mul_add_div ha, Nat.div_eq_zero_iff.mpr (Or.inr hi0), add_zero]
          have hm1 : (x.1.1 * a + x.2.1) % a = x.2.1 := by
            rw [Nat.mul_comm x.1.1 a, Nat.mul_add_mod, Nat.mod_eq_of_lt hi0]
          have hd2 : (x.1.2 * b + x.2.2) / b = x.1.2 := by
            rw [Nat.mul_comm x.1.2 b, Nat.mul_add_div hb, Nat.div_eq_zero_iff.mpr (Or.inr hj0), add_zero]
          have hm2 : (x.1.2 * b + x.2.2) % b = x.2.2 := by
            rw [Nat.mul_comm x.1.2 b, Nat.mul_add_mod, Nat.mod_eq_of_lt hj0]
          simp [hd1, hm1, hd2, hm2]
      · intro p _
        have h1 : (p.1 / a) * a + p.1 % a = p.1 := by
          have := Nat.div_add_mod p.1 a; linarith
        have h2 : (p.2 / b) * b + p.2 % b = p.2 := by
          have := Nat.div_add_mod p.2 b; linarith
        rw [h1, h2]
    rw [hbijG, Finset.sum_product]
    have hdiag : ∀ rpair ∈ Finset.range g ×ˢ Finset.range g,
        ∑ q ∈ Q1, cellReal (rpair.1 * a + q.1) (rpair.2 * b + q.2) =
          if rpair.1 = rpair.2 then ∑ q ∈ Q1, cellReal q.1 q.2 else 0 := by
      intro rpair _
      split_ifs with heq
      · apply Finset.sum_congr rfl
        intro q _
        dsimp [cellReal]
        congr 1
        apply congrArg₂ (ovLen ((b : ℝ) * d1) ((b : ℝ) * (1 - d1)))
        · push_cast; rw [heq]; ring
        · push_cast; rw [heq]; ring
      · apply Finset.sum_eq_zero
        intro q hq
        simp only [Q1, Finset.mem_product, Finset.mem_range] at hq
        have ha_z : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
        have hb_z : (0 : ℤ) < (b : ℤ) := by exact_mod_cast hb
        have hq1_nn : (0 : ℤ) ≤ (q.1 : ℤ) := Int.natCast_nonneg _
        have hq2_nn : (0 : ℤ) ≤ (q.2 : ℤ) := Int.natCast_nonneg _
        have hq1z : (q.1 : ℤ) + 1 ≤ (a : ℤ) := by exact_mod_cast hq.1
        have hq2z : (q.2 : ℤ) + 1 ≤ (b : ℤ) := by exact_mod_cast hq.2
        let k_cur : ℤ :=
          (a : ℤ) * ((rpair.2 : ℤ) * (b : ℤ) + (q.2 : ℤ)) -
            (b : ℤ) * ((rpair.1 : ℤ) * (a : ℤ) + (q.1 : ℤ))
        have hov0 : ovLen ((b : ℝ) * d1) ((b : ℝ) * (1 - d1))
            ((k_cur : ℝ) + (a : ℝ) * d2) ((k_cur : ℝ) + (a : ℝ) * (1 - d2)) = 0 := by
          apply hvanish_outside
          by_cases hlt : rpair.2 < rpair.1
          · left
            have hr_z : (rpair.2 : ℤ) + 1 ≤ (rpair.1 : ℤ) := by
              have : rpair.2 + 1 ≤ rpair.1 := hlt
              exact_mod_cast this
            have hmul1 : (a : ℤ) * (b : ℤ) * 1 ≤
                (a : ℤ) * (b : ℤ) * ((rpair.1 : ℤ) - (rpair.2 : ℤ)) :=
              mul_le_mul_of_nonneg_left (by omega) (by positivity)
            have hmul2 : (a : ℤ) * (q.2 : ℤ) ≤ (a : ℤ) * (b : ℤ) - (a : ℤ) := by
              calc
                (a : ℤ) * (q.2 : ℤ) ≤ (a : ℤ) * ((b : ℤ) - 1) :=
                  mul_le_mul_of_nonneg_left (by omega) ha_z.le
                _ = (a : ℤ) * (b : ℤ) - (a : ℤ) := by ring
            have hmul3 : (0 : ℤ) ≤ (b : ℤ) * (q.1 : ℤ) := mul_nonneg hb_z.le hq1_nn
            have hk_id1 :
                k_cur = ((a : ℤ) * (q.2 : ℤ) - ((a : ℤ) * (b : ℤ) - (a : ℤ))) -
                  (b : ℤ) * (q.1 : ℤ) -
                  ((a : ℤ) * (b : ℤ) * ((rpair.1 : ℤ) - (rpair.2 : ℤ)) - (a : ℤ) * (b : ℤ) * 1) -
                  (a : ℤ) := by
              dsimp [k_cur]; ring
            rw [hk_id1]
            linarith
          · right
            have hr_z : (rpair.1 : ℤ) + 1 ≤ (rpair.2 : ℤ) := by
              have : rpair.1 + 1 ≤ rpair.2 := by omega
              exact_mod_cast this
            have hmul1 : (a : ℤ) * (b : ℤ) * 1 ≤
                (a : ℤ) * (b : ℤ) * ((rpair.2 : ℤ) - (rpair.1 : ℤ)) :=
              mul_le_mul_of_nonneg_left (by omega) (by positivity)
            have hmul2 : (b : ℤ) * (q.1 : ℤ) ≤ (a : ℤ) * (b : ℤ) - (b : ℤ) := by
              calc
                (b : ℤ) * (q.1 : ℤ) ≤ (b : ℤ) * ((a : ℤ) - 1) :=
                  mul_le_mul_of_nonneg_left (by omega) hb_z.le
                _ = (a : ℤ) * (b : ℤ) - (b : ℤ) := by ring
            have hmul3 : (0 : ℤ) ≤ (a : ℤ) * (q.2 : ℤ) := mul_nonneg ha_z.le hq2_nn
            have hk_id2 :
                k_cur = (a : ℤ) * (q.2 : ℤ) +
                  (((a : ℤ) * (b : ℤ) - (b : ℤ)) - (b : ℤ) * (q.1 : ℤ)) +
                  ((a : ℤ) * (b : ℤ) * ((rpair.2 : ℤ) - (rpair.1 : ℤ)) - (a : ℤ) * (b : ℤ) * 1) +
                  (b : ℤ) := by
              dsimp [k_cur]; ring
            rw [hk_id2]
            linarith
        have hcell_eq : cellReal (rpair.1 * a + q.1) (rpair.2 * b + q.2) =
            (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
              ovLen ((b : ℝ) * d1) ((b : ℝ) * (1 - d1))
                ((k_cur : ℝ) + (a : ℝ) * d2) ((k_cur : ℝ) + (a : ℝ) * (1 - d2)) := by
          dsimp [cellReal, k_cur]
        rw [hcell_eq, hov0, mul_zero]
    rw [Finset.sum_congr rfl hdiag]
    rw [Finset.sum_product]
    have hinner : ∀ r1 ∈ Finset.range g,
        ∑ r2 ∈ Finset.range g, (if r1 = r2 then ∑ q ∈ Q1, cellReal q.1 q.2 else 0) =
          ∑ q ∈ Q1, cellReal q.1 q.2 := by
      intro r1 hr1
      simp [hr1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_blocks]
  have hQ1_sum : (g : ℝ) * ∑ q ∈ Q1, cellReal q.1 q.2 =
      (1 / ((a : ℝ) * (b : ℝ))) *
        ∑ q ∈ Q1, ovLen ((b : ℝ) * d1) ((b : ℝ) * (1 - d1))
          ((((a : ℤ) * (q.2 : ℤ) - (b : ℤ) * (q.1 : ℤ) : ℤ) : ℝ) + (a : ℝ) * d2)
          ((((a : ℤ) * (q.2 : ℤ) - (b : ℤ) * (q.1 : ℤ) : ℤ) : ℝ) + (a : ℝ) * (1 - d2)) := by
    dsimp [cellReal]
    rw [← Finset.mul_sum, ← mul_assoc]
    congr 1
    field_simp [hg_r.ne', ha_r.ne', hb_r.ne']
  rw [hQ1_sum]
  congr 1
  let kMap (q : ℕ × ℕ) : ℤ := (a : ℤ) * (q.2 : ℤ) - (b : ℤ) * (q.1 : ℤ)
  let Kset : Finset ℤ := Finset.Icc (-(a : ℤ) + 1) ((b : ℤ) - 1)
  let Qsub : Finset (ℕ × ℕ) := Q1.filter fun q => kMap q ∈ Kset
  have hfilter_eq : ∑ q ∈ Q1, ovLen ((b : ℝ) * d1) ((b : ℝ) * (1 - d1))
      (((kMap q : ℤ) : ℝ) + (a : ℝ) * d2) (((kMap q : ℤ) : ℝ) + (a : ℝ) * (1 - d2)) =
      ∑ q ∈ Qsub, ovLen ((b : ℝ) * d1) ((b : ℝ) * (1 - d1))
      (((kMap q : ℤ) : ℝ) + (a : ℝ) * d2) (((kMap q : ℤ) : ℝ) + (a : ℝ) * (1 - d2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Q1 (fun q => kMap q ∈ Kset)]
    suffices h0 : ∑ q ∈ Q1.filter (fun q => kMap q ∉ Kset),
        ovLen ((b : ℝ) * d1) ((b : ℝ) * (1 - d1))
          (((kMap q : ℤ) : ℝ) + (a : ℝ) * d2) (((kMap q : ℤ) : ℝ) + (a : ℝ) * (1 - d2)) = 0 by
      dsimp [Qsub]; linarith
    apply Finset.sum_eq_zero
    intro q hq
    simp only [Finset.mem_filter, Kset, Finset.mem_Icc] at hq
    apply hvanish_outside
    omega
  rw [hfilter_eq]
  refine Finset.sum_bij (fun q _ => kMap q) ?_ ?_ ?_ ?_
  · intro q hq
    exact (Finset.mem_filter.mp hq).2
  · intro q1 hq1 q2 hq2 heq
    have h1 := (Finset.mem_filter.mp hq1).1
    have h2 := (Finset.mem_filter.mp hq2).1
    simp only [Q1, Finset.mem_product, Finset.mem_range] at h1 h2
    dsimp [kMap] at heq
    have hdvd_z : (a : ℤ) ∣ (b : ℤ) * ((q1.1 : ℤ) - (q2.1 : ℤ)) :=
      ⟨(q1.2 : ℤ) - (q2.2 : ℤ), by linarith⟩
    have hcop_z : IsCoprime (a : ℤ) (b : ℤ) := Nat.Coprime.isCoprime hcop
    have hdvd_diff : (a : ℤ) ∣ ((q1.1 : ℤ) - (q2.1 : ℤ)) := hcop_z.dvd_of_dvd_mul_left hdvd_z
    have hq1_eq : q1.1 = q2.1 := by
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · have hdvd_neg : (a : ℤ) ∣ ((q2.1 : ℤ) - (q1.1 : ℤ)) := by
          rcases hdvd_diff with ⟨c, hc⟩; exact ⟨-c, by linarith⟩
        have hle1 : (a : ℤ) ≤ (q2.1 : ℤ) - (q1.1 : ℤ) := Int.le_of_dvd (by omega) hdvd_neg
        omega
      · have hle1 : (a : ℤ) ≤ (q1.1 : ℤ) - (q2.1 : ℤ) := Int.le_of_dvd (by omega) hdvd_diff
        omega
    have hq2_eq : q1.2 = q2.2 := by
      have : (a : ℤ) * (q1.2 : ℤ) = (a : ℤ) * (q2.2 : ℤ) := by
        rw [hq1_eq] at heq
        linarith
      have hmul := mul_left_cancel₀ (show (a : ℤ) ≠ 0 by omega) this
      exact_mod_cast hmul
    exact Prod.ext hq1_eq hq2_eq
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
      have h := Nat.gcd_eq_gcd_ab a b
      rw [hcop.gcd_eq_one] at h
      simpa using h.symm
    let i_raw : ℤ := (-k * Nat.gcdB a b) % (a : ℤ)
    have hi_nn : 0 ≤ i_raw := Int.emod_nonneg _ (by omega)
    have hi_lt : i_raw < (a : ℤ) := Int.emod_lt_of_pos _ (by omega)
    let i0 : ℕ := i_raw.toNat
    have hi0_eq : (i0 : ℤ) = i_raw := Int.toNat_of_nonneg hi_nn
    have hi0_lt_a : i0 < a := by omega
    have hdvd_kbi : (a : ℤ) ∣ (k + (b : ℤ) * (i0 : ℤ)) := by
      rw [hi0_eq]
      let q_div : ℤ := (-k * Nat.gcdB a b) / (a : ℤ)
      have hmod_eq : (a : ℤ) * q_div + i_raw = -k * Nat.gcdB a b :=
        Int.mul_ediv_add_emod (-k * Nat.gcdB a b) (a : ℤ)
      refine ⟨k * Nat.gcdA a b - (b : ℤ) * q_div, ?_⟩
      calc
        k + (b : ℤ) * i_raw
            = k * ((a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b) + (b : ℤ) * i_raw := by
              rw [hbez, mul_one]
        _ = (a : ℤ) * (k * Nat.gcdA a b - (b : ℤ) * q_div) +
              (b : ℤ) * ((a : ℤ) * q_div + i_raw + k * Nat.gcdB a b) := by ring
        _ = (a : ℤ) * (k * Nat.gcdA a b - (b : ℤ) * q_div) := by
              rw [hmod_eq]; ring
    rcases hdvd_kbi with ⟨j_z, hj_z⟩
    have hj_nn : 0 ≤ j_z := by
      have : -(a : ℤ) < (a : ℤ) * j_z := by nlinarith
      by_contra hneg
      push Not at hneg
      have : (a : ℤ) * j_z ≤ -(a : ℤ) := by nlinarith
      omega
    have hj_lt : j_z < (b : ℤ) := by
      have hi0_le : (i0 : ℤ) ≤ (a : ℤ) - 1 := by omega
      have : (a : ℤ) * j_z < (a : ℤ) * (b : ℤ) := by nlinarith
      by_contra hge
      push Not at hge
      have : (a : ℤ) * (b : ℤ) ≤ (a : ℤ) * j_z := by nlinarith
      omega
    let j0 : ℕ := j_z.toNat
    have hj0_eq : (j0 : ℤ) = j_z := Int.toNat_of_nonneg hj_nn
    have hj0_lt_b : j0 < b := by omega
    have hk_eq : kMap (i0, j0) = k := by
      dsimp [kMap]
      rw [hj0_eq]
      linarith
    refine ⟨(i0, j0), ?_, hk_eq⟩
    simp only [Qsub, Q1, Kset, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    exact ⟨⟨hi0_lt_a, hj0_lt_b⟩, by rw [hk_eq]; exact hk⟩
  · intro _ _; rfl

/-! ### Proof that `(13/36, 7/36, 7/36) ∈ MLPS_3` and boundary / convex-hull properties -/
private def natConv36 (a b : ℕ) : ℕ :=
  ∑ idx ∈ Finset.range (a + b - 1),
    (min (23 * b + 36 * a) (36 * (idx + 1) + 29 * a) -
     max (13 * b + 36 * a) (36 * (idx + 1) + 7 * a))

private lemma natConv36_small_box_gt :
    ∀ a ∈ Finset.Icc 1 9, ∀ b ∈ Finset.Icc 1 19,
      a ≠ b → Nat.Coprime a b →
      ¬ ((a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 5) ∨ (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 1)) →
      5 * a * b < natConv36 a b := by
  decide

private lemma conv36_gt_half_outside_four {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab_ne : a ≠ b) (hcop : Nat.Coprime a b)
    (hnot4 : ¬ ((a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 5) ∨ (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 1))) :
    (5 : ℝ) / 36 <
      (1 / ((a : ℝ) * (b : ℝ))) *
        ∑ k ∈ Finset.Icc (-(a : ℤ) + 1) ((b : ℤ) - 1),
          ovLen ((b : ℝ) * (13 / 36)) ((b : ℝ) * (1 - 13 / 36))
            ((k : ℝ) + (a : ℝ) * (7 / 36)) ((k : ℝ) + (a : ℝ) * (1 - 7 / 36)) := by
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hab_r : (0 : ℝ) < (a : ℝ) * (b : ℝ) := by positivity
  by_cases ha10 : 10 ≤ a
  · have ha10_r : (10 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha10
    let q : ℕ := (11 * a) / 18
    have hq_le : (a : ℝ) * (7 / 36) + (q : ℝ) ≤ (a : ℝ) * (1 - 7 / 36) := by
      have hdiv_nat : 18 * q ≤ 11 * a := Nat.mul_div_le (11 * a) 18
      have hdiv_r : (18 : ℝ) * (q : ℝ) ≤ (11 : ℝ) * (a : ℝ) := by exact_mod_cast hdiv_nat
      linarith
    have hq_gt : (a : ℝ) / 2 < (q : ℝ) := by
      have hmod := Nat.div_add_mod (11 * a) 18
      have hrem : (11 * a) % 18 < 18 := Nat.mod_lt _ (by decide)
      have h9 : 9 * a < 18 * q := by dsimp [q]; omega
      have h9_r : (9 : ℝ) * (a : ℝ) < (18 : ℝ) * (q : ℝ) := by exact_mod_cast h9
      linarith
    have hsum_ge := sum_ovLen_multi_unit_ge
      (A := (b : ℝ) * (13 / 36)) (B := (b : ℝ) * (1 - 13 / 36))
      (C := (a : ℝ) * (7 / 36)) (D := (a : ℝ) * (1 - 7 / 36))
      (klo := -(a : ℤ) + 1) (khi := (b : ℤ) - 1) q
      (by linarith) hq_le (by push_cast; linarith) (by push_cast; linarith)
    have hlow : (5 / 36 : ℝ) * ((a : ℝ) * (b : ℝ)) < (q : ℝ) * ((b : ℝ) * (5 / 18)) := by
      nlinarith
    have hsum_gt : (5 / 36 : ℝ) * ((a : ℝ) * (b : ℝ)) <
        ∑ k ∈ Finset.Icc (-(a : ℤ) + 1) ((b : ℤ) - 1),
          ovLen ((b : ℝ) * (13 / 36)) ((b : ℝ) * (1 - 13 / 36))
            ((k : ℝ) + (a : ℝ) * (7 / 36)) ((k : ℝ) + (a : ℝ) * (1 - 7 / 36)) := by
      linarith
    calc
      (5 : ℝ) / 36 = (1 / ((a : ℝ) * (b : ℝ))) * ((5 / 36 : ℝ) * ((a : ℝ) * (b : ℝ))) := by
        field_simp [ha_r.ne', hb_r.ne']
      _ < (1 / ((a : ℝ) * (b : ℝ))) *
            ∑ k ∈ Finset.Icc (-(a : ℤ) + 1) ((b : ℤ) - 1),
              ovLen ((b : ℝ) * (13 / 36)) ((b : ℝ) * (1 - 13 / 36))
                ((k : ℝ) + (a : ℝ) * (7 / 36)) ((k : ℝ) + (a : ℝ) * (1 - 7 / 36)) :=
        mul_lt_mul_of_pos_left hsum_gt (by positivity)
  · push Not at ha10
    by_cases hb20 : 20 ≤ b
    · have hb20_r : (20 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb20
      let q : ℕ := (5 * b) / 18
      have hq_le : (b : ℝ) * (13 / 36) + (q : ℝ) ≤ (b : ℝ) * (1 - 13 / 36) := by
        have hdiv_nat : 18 * q ≤ 5 * b := Nat.mul_div_le (5 * b) 18
        have hdiv_r : (18 : ℝ) * (q : ℝ) ≤ (5 : ℝ) * (b : ℝ) := by exact_mod_cast hdiv_nat
        linarith
      have hq_gt : (5 : ℝ) * (b : ℝ) < (22 : ℝ) * (q : ℝ) := by
        have hmod := Nat.div_add_mod (5 * b) 18
        have hrem : (5 * b) % 18 < 18 := Nat.mod_lt _ (by decide)
        have h22 : 5 * b < 22 * q := by dsimp [q]; omega
        exact_mod_cast h22
      have hsymm_sum :
          ∑ k ∈ Finset.Icc (-(a : ℤ) + 1) ((b : ℤ) - 1),
            ovLen ((b : ℝ) * (13 / 36)) ((b : ℝ) * (1 - 13 / 36))
              ((k : ℝ) + (a : ℝ) * (7 / 36)) ((k : ℝ) + (a : ℝ) * (1 - 7 / 36)) =
          ∑ m ∈ Finset.Icc (-(b : ℤ) + 1) ((a : ℤ) - 1),
            ovLen ((a : ℝ) * (7 / 36)) ((a : ℝ) * (1 - 7 / 36))
              ((m : ℝ) + (b : ℝ) * (13 / 36)) ((m : ℝ) + (b : ℝ) * (1 - 13 / 36)) := by
        refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k1 _ k2 _ h; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; exact ⟨-m, ⟨by omega, by omega⟩, by omega⟩
        · intro k _; push_cast; exact ovLen_symm_shift _ _ _ _ k
      have hsum_ge := sum_ovLen_multi_unit_ge
        (A := (a : ℝ) * (7 / 36)) (B := (a : ℝ) * (1 - 7 / 36))
        (C := (b : ℝ) * (13 / 36)) (D := (b : ℝ) * (1 - 13 / 36))
        (klo := -(b : ℤ) + 1) (khi := (a : ℤ) - 1) q
        (by linarith) hq_le (by push_cast; linarith) (by push_cast; linarith)
      rw [hsymm_sum]
      have hlow : (5 / 36 : ℝ) * ((a : ℝ) * (b : ℝ)) < (q : ℝ) * ((a : ℝ) * (11 / 18)) := by
        nlinarith
      have hsum_gt : (5 / 36 : ℝ) * ((a : ℝ) * (b : ℝ)) <
          ∑ m ∈ Finset.Icc (-(b : ℤ) + 1) ((a : ℤ) - 1),
            ovLen ((a : ℝ) * (7 / 36)) ((a : ℝ) * (1 - 7 / 36))
              ((m : ℝ) + (b : ℝ) * (13 / 36)) ((m : ℝ) + (b : ℝ) * (1 - 13 / 36)) := by
        linarith
      calc
        (5 : ℝ) / 36 = (1 / ((a : ℝ) * (b : ℝ))) * ((5 / 36 : ℝ) * ((a : ℝ) * (b : ℝ))) := by
          field_simp [ha_r.ne', hb_r.ne']
        _ < (1 / ((a : ℝ) * (b : ℝ))) *
              ∑ m ∈ Finset.Icc (-(b : ℤ) + 1) ((a : ℤ) - 1),
                ovLen ((a : ℝ) * (7 / 36)) ((a : ℝ) * (1 - 7 / 36))
                  ((m : ℝ) + (b : ℝ) * (13 / 36)) ((m : ℝ) + (b : ℝ) * (1 - 13 / 36)) :=
          mul_lt_mul_of_pos_left hsum_gt (by positivity)
    · push Not at hb20
      have ha_mem : a ∈ Finset.Icc 1 9 := Finset.mem_Icc.mpr ⟨ha, by omega⟩
      have hb_mem : b ∈ Finset.Icc 1 19 := Finset.mem_Icc.mpr ⟨hb, by omega⟩
      have hnat_gt : 5 * a * b < natConv36 a b :=
        natConv36_small_box_gt a ha_mem b hb_mem hab_ne hcop hnot4
      have hreal_eq :
          ∑ k ∈ Finset.Icc (-(a : ℤ) + 1) ((b : ℤ) - 1),
            ovLen ((b : ℝ) * (13 / 36)) ((b : ℝ) * (1 - 13 / 36))
              ((k : ℝ) + (a : ℝ) * (7 / 36)) ((k : ℝ) + (a : ℝ) * (1 - 7 / 36)) =
          ((natConv36 a b : ℕ) : ℝ) / 36 := by
        dsimp [natConv36]
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_bij
          (fun k _ => (k + (a : ℤ) - 1).toNat) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢
          omega
        · intro k1 hk1 k2 hk2 heq
          simp only [Finset.mem_Icc] at hk1 hk2
          omega
        · intro idx hidx
          simp only [Finset.mem_range, Finset.mem_Icc] at hidx ⊢
          refine ⟨(idx : ℤ) + 1 - (a : ℤ), ⟨by omega, by omega⟩, by omega⟩
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          set idx : ℕ := (k + (a : ℤ) - 1).toNat
          have hk_idx : (k : ℝ) = (idx : ℝ) + 1 - (a : ℝ) := by
            have h1 : ((idx : ℕ) : ℤ) = k + (a : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
            have h2 : ((idx : ℕ) : ℝ) = (k : ℝ) + (a : ℝ) - 1 := by exact_mod_cast h1
            linarith
          dsimp [ovLen]
          rw [hk_idx]
          set hi_n : ℕ := min (23 * b + 36 * a) (36 * (idx + 1) + 29 * a)
          set lo_n : ℕ := max (13 * b + 36 * a) (36 * (idx + 1) + 7 * a)
          have hhi_r : (hi_n : ℝ) = 36 * (a : ℝ) + 36 *
              min ((b : ℝ) * (1 - 13 / 36)) (((idx : ℝ) + 1 - (a : ℝ)) + (a : ℝ) * (1 - 7 / 36)) := by
            dsimp [hi_n]
            push_cast
            have hL : (23 : ℝ) * (b : ℝ) + 36 * (a : ℝ) =
                36 * (a : ℝ) + 36 * ((b : ℝ) * (1 - 13 / 36)) := by ring
            have hR : 36 * ((idx : ℝ) + 1) + 29 * (a : ℝ) =
                36 * (a : ℝ) + 36 * (((idx : ℝ) + 1 - (a : ℝ)) + (a : ℝ) * (1 - 7 / 36)) := by ring
            rw [hL, hR, ← add_min, ← mul_min_of_nonneg _ _ (by positivity)]
          have hlo_r : (lo_n : ℝ) = 36 * (a : ℝ) + 36 *
              max ((b : ℝ) * (13 / 36)) (((idx : ℝ) + 1 - (a : ℝ)) + (a : ℝ) * (7 / 36)) := by
            dsimp [lo_n]
            push_cast
            have hL : (13 : ℝ) * (b : ℝ) + 36 * (a : ℝ) =
                36 * (a : ℝ) + 36 * ((b : ℝ) * (13 / 36)) := by ring
            have hR : 36 * ((idx : ℝ) + 1) + 7 * (a : ℝ) =
                36 * (a : ℝ) + 36 * (((idx : ℝ) + 1 - (a : ℝ)) + (a : ℝ) * (7 / 36)) := by ring
            rw [hL, hR, ← add_max, ← mul_max_of_nonneg _ _ (by positivity)]
          rcases le_or_gt lo_n hi_n with hle_n | hgt_n
          · have hsub_r : ((hi_n - lo_n : ℕ) : ℝ) = (hi_n : ℝ) - (lo_n : ℝ) := Nat.cast_sub hle_n
            rw [hsub_r, hhi_r, hlo_r]
            have hle_r : (lo_n : ℝ) ≤ (hi_n : ℝ) := by exact_mod_cast hle_n
            rw [hhi_r, hlo_r] at hle_r
            rw [max_eq_right (by linarith)]
            ring
          · have hzero_n : hi_n - lo_n = 0 := Nat.sub_eq_zero_of_le hgt_n.le
            rw [hzero_n, Nat.cast_zero, zero_div]
            have hgt_r : (hi_n : ℝ) < (lo_n : ℝ) := by exact_mod_cast hgt_n
            rw [hhi_r, hlo_r] at hgt_r
            exact max_eq_left (by linarith)
      rw [hreal_eq]
      have hnat_r : (5 : ℝ) * (a : ℝ) * (b : ℝ) < ((natConv36 a b : ℕ) : ℝ) := by
        exact_mod_cast hnat_gt
      calc
        (5 : ℝ) / 36 = (1 / ((a : ℝ) * (b : ℝ))) * ((5 * (a : ℝ) * (b : ℝ)) / 36) := by
          field_simp [ha_r.ne', hb_r.ne']
        _ < (1 / ((a : ℝ) * (b : ℝ))) * (((natConv36 a b : ℕ) : ℝ) / 36) := by
          apply mul_lt_mul_of_pos_left _ (by positivity)
          linarith

private lemma safe_pair_interval_witness {a0 b0 s3 : ℕ}
    (hs3_pos : 0 < s3) (hs3_a : s3 ≠ a0) (hs3_b : s3 ≠ b0)
    (h4 : (a0 = 1 ∧ b0 = 2) ∨ (a0 = 1 ∧ b0 = 5) ∨ (a0 = 3 ∧ b0 = 1) ∨ (a0 = 4 ∧ b0 = 1)) :
    ∃ t : ℝ,
      (13 : ℝ) / 36 ≤ distInt ((a0 : ℝ) * t) ∧
      (7 : ℝ) / 36 ≤ distInt ((b0 : ℝ) * t) ∧
      (7 : ℝ) / 36 ≤ distInt ((s3 : ℝ) * t) := by
  rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · by_cases hs3_ge : 10 ≤ s3
    · have hs3_r : (10 : ℝ) ≤ (s3 : ℝ) := by exact_mod_cast hs3_ge
      have hsafe12 : ∀ t ∈ Set.Icc ((13 : ℝ) / 36) ((29 : ℝ) / 72),
          (13 : ℝ) / 36 ≤ distInt ((1 : ℝ) * t) ∧ (7 : ℝ) / 36 ≤ distInt ((2 : ℝ) * t) := by
        intro t ⟨h1, h2⟩
        exact ⟨distInt_ge_of_Icc 0 (by linarith) (by linarith),
          distInt_ge_of_Icc 0 (by linarith) (by linarith)⟩
      rcases single_interval_avoids_bad hs3_pos (d := 7 / 36) (u := 13 / 36) (v := 29 / 72)
        (by norm_num) (by norm_num) (by linarith) with ⟨t, ht_mem, ht3⟩
      exact ⟨t, by push_cast; exact (hsafe12 t ht_mem).1, by push_cast; exact (hsafe12 t ht_mem).2, ht3⟩
    · have hs3_cases : s3 = 3 ∨ s3 = 4 ∨ s3 = 5 ∨ s3 = 6 ∨ s3 = 7 ∨ s3 = 8 ∨ s3 = 9 := by omega
      rcases hs3_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨173 / 432, distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 1 (by norm_num) (by norm_num)⟩
      · exact ⟨55 / 144, distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 1 (by norm_num) (by norm_num)⟩
      · exact ⟨13 / 36, distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 1 (by norm_num) (by norm_num)⟩
      · exact ⟨83 / 216, distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 2 (by norm_num) (by norm_num)⟩
      · exact ⟨8 / 21, distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 2 (by norm_num) (by norm_num)⟩
      · exact ⟨77 / 192, distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 3 (by norm_num) (by norm_num)⟩
      · exact ⟨55 / 144, distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 3 (by norm_num) (by norm_num)⟩
  · by_cases hs3_ge : 4 ≤ s3
    · have hs3_r : (4 : ℝ) ≤ (s3 : ℝ) := by exact_mod_cast hs3_ge
      have hsafe15 : ∀ t ∈ Set.Icc ((79 : ℝ) / 180) ((101 : ℝ) / 180),
          (13 : ℝ) / 36 ≤ distInt ((1 : ℝ) * t) ∧ (7 : ℝ) / 36 ≤ distInt ((5 : ℝ) * t) := by
        intro t ⟨h1, h2⟩
        exact ⟨distInt_ge_of_Icc 0 (by linarith) (by linarith),
          distInt_ge_of_Icc 2 (by linarith) (by linarith)⟩
      rcases single_interval_avoids_bad hs3_pos (d := 7 / 36) (u := 79 / 180) (v := 101 / 180)
        (by norm_num) (by norm_num) (by linarith) with ⟨t, ht_mem, ht3⟩
      exact ⟨t, by push_cast; exact (hsafe15 t ht_mem).1, by push_cast; exact (hsafe15 t ht_mem).2, ht3⟩
    · have hs3_cases : s3 = 2 ∨ s3 = 3 := by omega
      rcases hs3_cases with rfl | rfl
      · exact ⟨13 / 36, distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 1 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num)⟩
      · exact ⟨1 / 2, distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 2 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 1 (by norm_num) (by norm_num)⟩
  · by_cases hs3_ge : 5 ≤ s3
    · have hs3_r : (5 : ℝ) ≤ (s3 : ℝ) := by exact_mod_cast hs3_ge
      have hsafe31 : ∀ t ∈ Set.Icc ((49 : ℝ) / 108) ((59 : ℝ) / 108),
          (13 : ℝ) / 36 ≤ distInt ((3 : ℝ) * t) ∧ (7 : ℝ) / 36 ≤ distInt ((1 : ℝ) * t) := by
        intro t ⟨h1, h2⟩
        exact ⟨distInt_ge_of_Icc 1 (by linarith) (by linarith),
          distInt_ge_of_Icc 0 (by linarith) (by linarith)⟩
      rcases single_interval_avoids_bad hs3_pos (d := 7 / 36) (u := 49 / 108) (v := 59 / 108)
        (by norm_num) (by norm_num) (by linarith) with ⟨t, ht_mem, ht3⟩
      exact ⟨t, by push_cast; exact (hsafe31 t ht_mem).1, by push_cast; exact (hsafe31 t ht_mem).2, ht3⟩
    · have hs3_cases : s3 = 2 ∨ s3 = 4 := by omega
      rcases hs3_cases with rfl | rfl
      · exact ⟨11 / 54, distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num)⟩
      · exact ⟨19 / 96, distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num)⟩
  · by_cases hs3_ge : 6 ≤ s3
    · have hs3_r : (6 : ℝ) ≤ (s3 : ℝ) := by exact_mod_cast hs3_ge
      have hsafe41 : ∀ t ∈ Set.Icc ((49 : ℝ) / 144) ((59 : ℝ) / 144),
          (13 : ℝ) / 36 ≤ distInt ((4 : ℝ) * t) ∧ (7 : ℝ) / 36 ≤ distInt ((1 : ℝ) * t) := by
        intro t ⟨h1, h2⟩
        exact ⟨distInt_ge_of_Icc 1 (by linarith) (by linarith),
          distInt_ge_of_Icc 0 (by linarith) (by linarith)⟩
      rcases single_interval_avoids_bad hs3_pos (d := 7 / 36) (u := 49 / 144) (v := 59 / 144)
        (by norm_num) (by norm_num) (by linarith) with ⟨t, ht_mem, ht3⟩
      exact ⟨t, by push_cast; exact (hsafe41 t ht_mem).1, by push_cast; exact (hsafe41 t ht_mem).2, ht3⟩
    · have hs3_cases : s3 = 2 ∨ s3 = 3 ∨ s3 = 5 := by omega
      rcases hs3_cases with rfl | rfl | rfl
      · exact ⟨107 / 288, distInt_ge_of_Icc 1 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num)⟩
      · exact ⟨349 / 864, distInt_ge_of_Icc 1 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 1 (by norm_num) (by norm_num)⟩
      · exact ⟨101 / 288, distInt_ge_of_Icc 1 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
          distInt_ge_of_Icc 1 (by norm_num) (by norm_num)⟩

private lemma primitive_triple_witness_13_7_7 {s1 s2 s3 : ℕ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3)
    (h12 : s1 ≠ s2) (h13 : s1 ≠ s3) (h23 : s2 ≠ s3)
    (hprim : Nat.gcd (Nat.gcd s1 s2) s3 = 1) :
    ∃ t : ℝ,
      (13 : ℝ) / 36 ≤ distInt ((s1 : ℝ) * t) ∧
      (7 : ℝ) / 36 ≤ distInt ((s2 : ℝ) * t) ∧
      (7 : ℝ) / 36 ≤ distInt ((s3 : ℝ) * t) := by
  let g12 : ℕ := Nat.gcd s1 s2
  have hg12_pos : 0 < g12 := Nat.gcd_pos_of_pos_left s2 hs1
  let a12 : ℕ := s1 / g12
  let b12 : ℕ := s2 / g12
  have hs1_12 : g12 * a12 = s1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left s1 s2)
  have hs2_12 : g12 * b12 = s2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right s1 s2)
  have ha12_pos : 0 < a12 := by
    rcases Nat.eq_zero_or_pos a12 with h0 | hp
    · exfalso; rw [h0, mul_zero] at hs1_12; omega
    · exact hp
  have hb12_pos : 0 < b12 := by
    rcases Nat.eq_zero_or_pos b12 with h0 | hp
    · exfalso; rw [h0, mul_zero] at hs2_12; omega
    · exact hp
  have hab12_ne : a12 ≠ b12 := fun h => h12 (by rw [← hs1_12, ← hs2_12, h])
  have hcop12 : Nat.Coprime a12 b12 := Nat.coprime_div_gcd_div_gcd hg12_pos

  let g13 : ℕ := Nat.gcd s1 s3
  have hg13_pos : 0 < g13 := Nat.gcd_pos_of_pos_left s3 hs1
  let a13 : ℕ := s1 / g13
  let b13 : ℕ := s3 / g13
  have hs1_13 : g13 * a13 = s1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left s1 s3)
  have hs3_13 : g13 * b13 = s3 := Nat.mul_div_cancel' (Nat.gcd_dvd_right s1 s3)
  have ha13_pos : 0 < a13 := by
    rcases Nat.eq_zero_or_pos a13 with h0 | hp
    · exfalso; rw [h0, mul_zero] at hs1_13; omega
    · exact hp
  have hb13_pos : 0 < b13 := by
    rcases Nat.eq_zero_or_pos b13 with h0 | hp
    · exfalso; rw [h0, mul_zero] at hs3_13; omega
    · exact hp
  have hab13_ne : a13 ≠ b13 := fun h => h13 (by rw [← hs1_13, ← hs3_13, h])
  have hcop13 : Nat.Coprime a13 b13 := Nat.coprime_div_gcd_div_gcd hg13_pos

  have hex_branch : ∀ (u2 u3 : ℕ), 0 < u2 → 0 < u3 → s1 ≠ u2 → s1 ≠ u3 → u2 ≠ u3 →
      Nat.gcd (Nat.gcd s1 u2) u3 = 1 →
      let g := Nat.gcd s1 u2
      let a := s1 / g
      let b := u2 / g
      ((a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 5) ∨ (a = 3 ∧ b = 1) ∨ (a = 4 ∧ b = 1)) →
      ∃ t : ℝ,
        (13 : ℝ) / 36 ≤ distInt ((s1 : ℝ) * t) ∧
        (7 : ℝ) / 36 ≤ distInt ((u2 : ℝ) * t) ∧
        (7 : ℝ) / 36 ≤ distInt ((u3 : ℝ) * t) := by
    intro u2 u3 hu2 hu3 h1u2 h1u3 hu23 hpr g a b h4
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left u2 hs1
    have hs1_g : g * a = s1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left s1 u2)
    have hu2_g : g * b = u2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right s1 u2)
    by_cases hg1 : g = 1
    · have ha_eq : a = s1 := by rw [← hs1_g, hg1, one_mul]
      have hb_eq : b = u2 := by rw [← hu2_g, hg1, one_mul]
      rw [ha_eq, hb_eq] at h4
      exact safe_pair_interval_witness hu3 h1u3.symm hu23.symm h4
    · have hg2 : 2 ≤ g := by omega
      have hcop_u3g : Nat.Coprime u3 g := by
        rw [Nat.Coprime, Nat.gcd_comm]
        exact hpr
      have hex_t0 : ∃ t0 : ℝ,
          (13 : ℝ) / 36 ≤ distInt ((a : ℝ) * t0) ∧ (7 : ℝ) / 36 ≤ distInt ((b : ℝ) * t0) := by
        rcases h4 with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ha, hb]; exact ⟨13 / 36, distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
            distInt_ge_of_Icc 0 (by norm_num) (by norm_num)⟩
        · rw [ha, hb]; exact ⟨1 / 2, distInt_ge_of_Icc 0 (by norm_num) (by norm_num),
            distInt_ge_of_Icc 2 (by norm_num) (by norm_num)⟩
        · rw [ha, hb]; exact ⟨1 / 2, distInt_ge_of_Icc 1 (by norm_num) (by norm_num),
            distInt_ge_of_Icc 0 (by norm_num) (by norm_num)⟩
        · rw [ha, hb]; exact ⟨3 / 8, distInt_ge_of_Icc 1 (by norm_num) (by norm_num),
            distInt_ge_of_Icc 0 (by norm_num) (by norm_num)⟩
      rcases hex_t0 with ⟨t0, ht0_1, ht0_2⟩
      rcases periodic_grid_bezout_witness hg2 hcop_u3g (d3 := 7 / 36) (by norm_num) ht0_1 ht0_2
        with ⟨t, ht1, ht2, ht3⟩
      rw [hs1_g] at ht1
      rw [hu2_g] at ht2
      exact ⟨t, ht1, ht2, ht3⟩

  by_cases h4_12 : (a12 = 1 ∧ b12 = 2) ∨ (a12 = 1 ∧ b12 = 5) ∨ (a12 = 3 ∧ b12 = 1) ∨ (a12 = 4 ∧ b12 = 1)
  · exact hex_branch s2 s3 hs2 hs3 h12 h13 h23 hprim h4_12
  · by_cases h4_13 : (a13 = 1 ∧ b13 = 2) ∨ (a13 = 1 ∧ b13 = 5) ∨ (a13 = 3 ∧ b13 = 1) ∨ (a13 = 4 ∧ b13 = 1)
    · have hprim' : Nat.gcd (Nat.gcd s1 s3) s2 = 1 := by
        rw [Nat.gcd_assoc, Nat.gcd_comm s3 s2, ← Nat.gcd_assoc]
        exact hprim
      rcases hex_branch s3 s2 hs3 hs2 h13 h12 h23.symm hprim' h4_13 with ⟨t, ht1, ht3, ht2⟩
      exact ⟨t, ht1, ht2, ht3⟩
    · let A1 := safePeriodicUnion s1 (13 / 36)
      let A2 := safePeriodicUnion s2 (7 / 36)
      let A3 := safePeriodicUnion s3 (7 / 36)
      have hvol1 : volume A1 = ENNReal.ofReal (5 / 18) := by
        have := volume_safePeriodicUnion hs1 (d := 13 / 36) (by norm_num) (by norm_num)
        convert this using 2; norm_num
      have hvol12 : ENNReal.ofReal (5 / 36) < volume (A1 ∩ A2) := by
        dsimp [A1, A2]
        rw [← hs1_12, ← hs2_12,
          volume_safePeriodicUnion_inter_coprime hg12_pos ha12_pos hb12_pos hcop12
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num) |>.mpr
          (conv36_gt_half_outside_four ha12_pos hb12_pos hab12_ne hcop12 h4_12)
      have hvol13 : ENNReal.ofReal (5 / 36) < volume (A1 ∩ A3) := by
        dsimp [A1, A3]
        rw [← hs1_13, ← hs3_13,
          volume_safePeriodicUnion_inter_coprime hg13_pos ha13_pos hb13_pos hcop13
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num) |>.mpr
          (conv36_gt_half_outside_four ha13_pos hb13_pos hab13_ne hcop13 h4_13)
      have hm13 : MeasurableSet (A1 ∩ A3) :=
        (measurableSet_safePeriodicUnion s1 _).inter (measurableSet_safePeriodicUnion s3 _)
      have hunion_le : volume ((A1 ∩ A2) ∪ (A1 ∩ A3)) ≤ volume A1 :=
        measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
      have hadd := measure_union_add_inter (μ := volume) (A1 ∩ A2) hm13
      have hsum5 : ENNReal.ofReal (5 / 18) = ENNReal.ofReal (5 / 36) + ENNReal.ofReal (5 / 36) := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
      have hpos : 0 < volume ((A1 ∩ A2) ∩ (A1 ∩ A3)) := by
        by_contra h0
        have heq0 : volume ((A1 ∩ A2) ∩ (A1 ∩ A3)) = 0 := le_antisymm (not_lt.mp h0) zero_le
        rw [heq0, add_zero] at hadd
        rw [hadd] at hunion_le
        have hlt_sum : volume A1 < volume (A1 ∩ A2) + volume (A1 ∩ A3) := by
          rw [hvol1, hsum5]
          exact ENNReal.add_lt_add hvol12 hvol13
        exact (not_le_of_gt hlt_sum) hunion_le
      have hne_empty : ((A1 ∩ A2) ∩ (A1 ∩ A3)).Nonempty :=
        nonempty_of_measure_ne_zero hpos.ne'
      rcases hne_empty with ⟨t, ⟨ht1, ht2⟩, ⟨_, ht3⟩⟩
      exact ⟨t, (mem_safePeriodicUnion_imp hs1 (by norm_num) ht1).2,
        (mem_safePeriodicUnion_imp hs2 (by norm_num) ht2).2,
        (mem_safePeriodicUnion_imp hs3 (by norm_num) ht3).2⟩

private noncomputable def b1Vec : Fin 3 → ℝ := ![13 / 36, 7 / 36, 7 / 36]
private noncomputable def b2Vec : Fin 3 → ℝ := ![7 / 36, 13 / 36, 7 / 36]
private noncomputable def b3Vec : Fin 3 → ℝ := ![7 / 36, 7 / 36, 13 / 36]

private lemma b1Vec_mem_mlps3 : b1Vec ∈ mixedLonelinessParamSpace 3 := by
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [b1Vec] <;> norm_num
  · intro s hs
    have hs0 : 0 < s 0 := hs.1 0
    have hs1 : 0 < s 1 := hs.1 1
    have hs2 : 0 < s 2 := hs.1 2
    let g : ℕ := Nat.gcd (Nat.gcd (s 0) (s 1)) (s 2)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hs2
    let u0 : ℕ := s 0 / g
    let u1 : ℕ := s 1 / g
    let u2 : ℕ := s 2 / g
    have hdvd0 : g ∣ s 0 := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hdvd1 : g ∣ s 1 := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hdvd2 : g ∣ s 2 := Nat.gcd_dvd_right _ _
    have hu0_eq : g * u0 = s 0 := Nat.mul_div_cancel' hdvd0
    have hu1_eq : g * u1 = s 1 := Nat.mul_div_cancel' hdvd1
    have hu2_eq : g * u2 = s 2 := Nat.mul_div_cancel' hdvd2
    have hu0_pos : 0 < u0 := by rcases Nat.eq_zero_or_pos u0 with h | h; · rw [h, mul_zero] at hu0_eq; omega
                                · exact h
    have hu1_pos : 0 < u1 := by rcases Nat.eq_zero_or_pos u1 with h | h; · rw [h, mul_zero] at hu1_eq; omega
                                · exact h
    have hu2_pos : 0 < u2 := by rcases Nat.eq_zero_or_pos u2 with h | h; · rw [h, mul_zero] at hu2_eq; omega
                                · exact h
    have hne01 : (0 : Fin 3) ≠ 1 := by decide
    have hne02 : (0 : Fin 3) ≠ 2 := by decide
    have hne12 : (1 : Fin 3) ≠ 2 := by decide
    have h01 : u0 ≠ u1 := fun h => hne01 (hs.2 (by rw [← hu0_eq, ← hu1_eq, h]))
    have h02 : u0 ≠ u2 := fun h => hne02 (hs.2 (by rw [← hu0_eq, ← hu2_eq, h]))
    have h12 : u1 ≠ u2 := fun h => hne12 (hs.2 (by rw [← hu1_eq, ← hu2_eq, h]))
    have hprim : Nat.gcd (Nat.gcd u0 u1) u2 = 1 := by
      have hmul_gcd : g * Nat.gcd (Nat.gcd u0 u1) u2 = g := by
        rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, hu0_eq, hu1_eq, hu2_eq]
      nlinarith
    rcases primitive_triple_witness_13_7_7 hu0_pos hu1_pos hu2_pos h01 h02 h12 hprim
      with ⟨t0, ht0, ht1, ht2⟩
    have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
    refine ⟨t0 / (g : ℝ), fun i => ?_⟩
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi_cases with rfl | rfl | rfl
    · simp only [b1Vec, Matrix.cons_val_zero]
      have : (s 0 : ℝ) * (t0 / (g : ℝ)) = (u0 : ℝ) * t0 := by
        rw [← hu0_eq]; push_cast; field_simp [hg_r.ne']
      rwa [this]
    · simp only [b1Vec, Matrix.cons_val_one]
      have : (s 1 : ℝ) * (t0 / (g : ℝ)) = (u1 : ℝ) * t0 := by
        rw [← hu1_eq]; push_cast; field_simp [hg_r.ne']
      rwa [this]
    · simp only [b1Vec, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.tail_cons, Matrix.head_cons]
      have : (s 2 : ℝ) * (t0 / (g : ℝ)) = (u2 : ℝ) * t0 := by
        rw [← hu2_eq]; push_cast; field_simp [hg_r.ne']
      rwa [this]

private lemma mlps_perm {k : ℕ} {d : Fin k → ℝ} (σ : Equiv.Perm (Fin k))
    (hd : d ∈ mixedLonelinessParamSpace k) :
    (d ∘ σ) ∈ mixedLonelinessParamSpace k := by
  refine ⟨fun i => hd.1 (σ i), fun s hs => ?_⟩
  let s' : Fin k → ℕ := s ∘ σ.symm
  have hs' : IsDistinctPosSpeeds s' :=
    ⟨fun i => hs.1 (σ.symm i), hs.2.comp σ.symm.injective⟩
  rcases hd.2 s' hs' with ⟨t, ht⟩
  refine ⟨t, fun i => ?_⟩
  have h := ht (σ i)
  simpa [s'] using h

private lemma refutation_on_1_2_5 {x y z : ℝ}
    (_hx_hi : x ≤ 1 / 2) (_hy_pos : 0 < y) (_hz_hi : z ≤ 1 / 2)
    (hsum1 : 2 < 5 * x + z) (hsum2 : 1 < 5 * y + 2 * z) :
    ¬ HoldsMixedLRC ![x, y, z] := by
  intro hholds
  let s : Fin 3 → ℕ := ![1, 2, 5]
  have hs : IsDistinctPosSpeeds s := by
    refine ⟨fun i => by fin_cases i <;> decide, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢
  rcases hholds s hs with ⟨t, ht⟩
  have h0 : x ≤ distInt ((1 : ℝ) * t) := by simpa [s] using ht 0
  have h1 : y ≤ distInt ((2 : ℝ) * t) := by simpa [s] using ht 1
  have h2 : z ≤ distInt ((5 : ℝ) * t) := by simpa [s] using ht 2
  rw [one_mul] at h0
  let n : ℤ := ⌊t⌋
  let f : ℝ := Int.fract t
  have htf : t = (n : ℝ) + f := (Int.floor_add_fract t).symm
  have hf_lo : x ≤ f := le_trans h0 (min_le_left _ _)
  have hf_hi : f ≤ 1 - x := by
    have := le_trans h0 (min_le_right _ _)
    linarith
  have h2_mid : y ≤ |(2 : ℝ) * t - ((2 * n + 1 : ℤ) : ℝ)| :=
    (le_distInt_iff_forall_int.mp h1) (2 * n + 1)
  have h2f : |(2 : ℝ) * t - ((2 * n + 1 : ℤ) : ℝ)| = |2 * f - 1| := by
    push_cast; rw [htf]; ring_nf
  rw [h2f] at h2_mid
  rcases le_or_gt (2 * f - 1) 0 with hlower | hupper
  · rw [abs_of_nonpos hlower] at h2_mid
    have h5_2 : z ≤ |(5 : ℝ) * t - ((5 * n + 2 : ℤ) : ℝ)| :=
      (le_distInt_iff_forall_int.mp h2) (5 * n + 2)
    have h5f : |(5 : ℝ) * t - ((5 * n + 2 : ℤ) : ℝ)| = |5 * f - 2| := by
      push_cast; rw [htf]; ring_nf
    rw [h5f] at h5_2
    rcases le_or_gt (5 * f - 2) 0 with hn5 | hp5
    · rw [abs_of_nonpos hn5] at h5_2; linarith
    · rw [abs_of_pos hp5] at h5_2; linarith
  · rw [abs_of_pos hupper] at h2_mid
    have h5_3 : z ≤ |(5 : ℝ) * t - ((5 * n + 3 : ℤ) : ℝ)| :=
      (le_distInt_iff_forall_int.mp h2) (5 * n + 3)
    have h5f : |(5 : ℝ) * t - ((5 * n + 3 : ℤ) : ℝ)| = |5 * f - 3| := by
      push_cast; rw [htf]; ring_nf
    rw [h5f] at h5_3
    rcases le_or_gt (5 * f - 3) 0 with hn5 | hp5
    · rw [abs_of_nonpos hn5] at h5_3; linarith
    · rw [abs_of_pos hp5] at h5_3; linarith

private lemma b1Vec_coordUpperBoundary : IsCoordUpperBoundary b1Vec := by
  refine ⟨b1Vec_mem_mlps3, fun i ε hε hmem => ?_⟩
  rcases hmem with ⟨hval, hholds⟩
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi_cases with rfl | rfl | rfl
  · have hx_hi : 13 / 36 + ε ≤ 1 / 2 := by
      have := (hval 0).2
      simpa [b1Vec] using this
    have heq : Function.update b1Vec 0 (b1Vec 0 + ε) = ![13 / 36 + ε, 7 / 36, 7 / 36] := by
      ext j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      rcases hj with rfl | rfl | rfl <;> simp [b1Vec]
    rw [heq] at hholds
    exact refutation_on_1_2_5 hx_hi (by norm_num) (by norm_num) (by linarith) (by norm_num) hholds
  · have hy_hi : 7 / 36 + ε ≤ 1 / 2 := by
      have := (hval 1).2
      simpa [b1Vec] using this
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hperm := mlps_perm σ ⟨hval, hholds⟩
    have heq : (Function.update b1Vec 1 (b1Vec 1 + ε)) ∘ σ = ![13 / 36, 7 / 36, 7 / 36 + ε] := by
      ext j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      rcases hj with rfl | rfl | rfl
      · have hs0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        simp [b1Vec, hs0]
      · have hs1 : σ 1 = 2 := Equiv.swap_apply_left 1 2
        simp [b1Vec, hs1]
      · have hs2 : σ 2 = 1 := Equiv.swap_apply_right 1 2
        simp [b1Vec, hs2]
    have hholds' : HoldsMixedLRC ![13 / 36, 7 / 36, 7 / 36 + ε] := by
      rw [← heq]; exact hperm.2
    exact refutation_on_1_2_5 (by norm_num) (by norm_num) hy_hi (by linarith) (by linarith) hholds'
  · have hz_hi : 7 / 36 + ε ≤ 1 / 2 := by
      have := (hval 2).2
      simpa [b1Vec] using this
    have heq : Function.update b1Vec 2 (b1Vec 2 + ε) = ![13 / 36, 7 / 36, 7 / 36 + ε] := by
      ext j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      rcases hj with rfl | rfl | rfl <;> simp [b1Vec]
    rw [heq] at hholds
    exact refutation_on_1_2_5 (by norm_num) (by norm_num) hz_hi (by linarith) (by linarith) hholds

private lemma coordUpperBoundary_perm {k : ℕ} {d : Fin k → ℝ} (σ : Equiv.Perm (Fin k))
    (hb : IsCoordUpperBoundary d) :
    IsCoordUpperBoundary (d ∘ σ) := by
  refine ⟨mlps_perm σ hb.1, fun i ε hε hmem => ?_⟩
  have hback := mlps_perm σ.symm hmem
  have heq : (Function.update (d ∘ σ) i ((d ∘ σ) i + ε)) ∘ σ.symm =
      Function.update d (σ i) (d (σ i) + ε) := by
    ext j
    simp only [Function.comp_apply, Function.update_apply]
    split_ifs with h1 h2 h2
    · rw [← h1, Equiv.apply_symm_apply]
    · exfalso; exact h2 (by rw [← h1, Equiv.apply_symm_apply])
    · exfalso; exact h1 (by rw [h2, Equiv.symm_apply_apply])
    · rw [Equiv.apply_symm_apply]
  rw [heq] at hback
  exact hb.2 (σ i) ε hε hback

private lemma mem_frontier_of_coordUpperBoundary {k : ℕ} (hk : 0 < k) {d : Fin k → ℝ}
    (hb : IsCoordUpperBoundary d) :
    d ∈ frontier (mixedLonelinessParamSpace k) := by
  rw [frontier, Set.mem_sdiff]
  refine ⟨subset_closure hb.1, ?_⟩
  intro hint
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hint
  rcases hint with ⟨r, hr, hball⟩
  let i0 : Fin k := ⟨0, hk⟩
  let d' := Function.update d i0 (d i0 + r / 2)
  have hdist : dist d' d < r := by
    rw [dist_pi_lt_iff hr]
    intro j
    by_cases hj : j = i0
    · subst hj
      simp only [d', Function.update_self, Real.dist_eq, add_sub_cancel_left]
      rw [abs_of_pos (by linarith)]
      linarith
    · simp only [d', Function.update_of_ne hj, dist_self]
      exact hr
  exact hb.2 i0 (r / 2) (by linarith) (hball hdist)

/-- **Affirmative Resolution of Boundary Convex-Hull Realization at `k = 3`**
(Alathea Jensen, `arXiv:2605.27941v1`, May 2026, Section 5, Question 3, p. 20):
In dimension `k = 3`, there exist three pairwise distinct threshold vectors `b₁, b₂, b₃ ∈ MLPS_3`
— specifically `(13/36, 7/36, 7/36)` and its coordinate permutations — each distinct from the
classical diagonal Lonely Runner point `c₃ = (1/4, 1/4, 1/4)`, each lying both on the
coordinatewise upper boundary (`IsCoordUpperBoundary`, so increasing any single coordinate leaves
`MLPS_3`) and on the topological boundary (`frontier (mixedLonelinessParamSpace 3)`), whose
equal-weight centroid is `c₃ = (1/3) • b₁ + (1/3) • b₂ + (1/3) • b₃ ∈ convexHull ℝ {b₁, b₂, b₃}`. -/
theorem classical_lrc_three_in_convexHull_other_boundary :
    let c3 : Fin 3 → ℝ := fun _ => 1 / 4
    ∃ b1 b2 b3 : Fin 3 → ℝ,
      b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      b1 ≠ c3 ∧ b2 ≠ c3 ∧ b3 ≠ c3 ∧
      IsCoordUpperBoundary b1 ∧ IsCoordUpperBoundary b2 ∧ IsCoordUpperBoundary b3 ∧
      b1 ∈ frontier (mixedLonelinessParamSpace 3) ∧
      b2 ∈ frontier (mixedLonelinessParamSpace 3) ∧
      b3 ∈ frontier (mixedLonelinessParamSpace 3) ∧
      (1 / 3 : ℝ) • b1 + (1 / 3 : ℝ) • b2 + (1 / 3 : ℝ) • b3 = c3 ∧
      c3 ∈ convexHull ℝ ({b1, b2, b3} : Set (Fin 3 → ℝ)) := by
  dsimp only
  refine ⟨b1Vec, b2Vec, b3Vec, ?_⟩
  have hb2_eq : b2Vec = b1Vec ∘ Equiv.swap 0 1 := by
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · simp [b1Vec, b2Vec]
    · simp [b1Vec, b2Vec]
    · have hs : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      simp [b1Vec, b2Vec, hs]
  have hb3_eq : b3Vec = b1Vec ∘ Equiv.swap 0 2 := by
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · simp [b1Vec, b3Vec]
    · have hs : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      simp [b1Vec, b3Vec, hs]
    · simp [b1Vec, b3Vec]
  have hb1_ub : IsCoordUpperBoundary b1Vec := b1Vec_coordUpperBoundary
  have hb2_ub : IsCoordUpperBoundary b2Vec := by
    rw [hb2_eq]; exact coordUpperBoundary_perm _ hb1_ub
  have hb3_ub : IsCoordUpperBoundary b3Vec := by
    rw [hb3_eq]; exact coordUpperBoundary_perm _ hb1_ub
  have hne12 : b1Vec ≠ b2Vec := fun h => by
    have := congrFun h 0; simp [b1Vec, b2Vec] at this
  have hne13 : b1Vec ≠ b3Vec := fun h => by
    have := congrFun h 0; simp [b1Vec, b3Vec] at this
  have hne23 : b2Vec ≠ b3Vec := fun h => by
    have := congrFun h 1; simp [b2Vec, b3Vec] at this
  have hnec1 : b1Vec ≠ (fun _ : Fin 3 => (1 / 4 : ℝ)) := fun h => by
    have := congrFun h 0; simp [b1Vec] at this; norm_num at this
  have hnec2 : b2Vec ≠ (fun _ : Fin 3 => (1 / 4 : ℝ)) := fun h => by
    have := congrFun h 1; simp [b2Vec] at this; norm_num at this
  have hnec3 : b3Vec ≠ (fun _ : Fin 3 => (1 / 4 : ℝ)) := fun h => by
    have := congrFun h 2; simp [b3Vec] at this; norm_num at this
  have hcent : (1 / 3 : ℝ) • b1Vec + (1 / 3 : ℝ) • b2Vec + (1 / 3 : ℝ) • b3Vec =
      (fun _ : Fin 3 => (1 / 4 : ℝ)) := by
    ext i; fin_cases i <;> simp [b1Vec, b2Vec, b3Vec] <;> norm_num
  have hch : (fun _ : Fin 3 => (1 / 4 : ℝ)) ∈
      convexHull ℝ ({b1Vec, b2Vec, b3Vec} : Set (Fin 3 → ℝ)) := by
    let S : Set (Fin 3 → ℝ) := {b1Vec, b2Vec, b3Vec}
    have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
    have hm1 : b1Vec ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hm2 : b2Vec ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hm3 : b3Vec ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [S])
    have hm12 : (1 / 2 : ℝ) • b1Vec + (1 / 2 : ℝ) • b2Vec ∈ convexHull ℝ S :=
      hconv hm1 hm2 (by norm_num) (by norm_num) (by norm_num)
    have hm123 : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • b1Vec + (1 / 2 : ℝ) • b2Vec) +
        (1 / 3 : ℝ) • b3Vec ∈ convexHull ℝ S :=
      hconv hm12 hm3 (by norm_num) (by norm_num) (by norm_num)
    have hcomb : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • b1Vec + (1 / 2 : ℝ) • b2Vec) +
        (1 / 3 : ℝ) • b3Vec = (fun _ : Fin 3 => (1 / 4 : ℝ)) := by
      rw [smul_add, smul_smul, smul_smul]
      convert hcent using 2; norm_num
    rwa [← hcomb]
  exact ⟨hne12, hne13, hne23, hnec1, hnec2, hnec3,
    hb1_ub, hb2_ub, hb3_ub,
    mem_frontier_of_coordUpperBoundary (by decide) hb1_ub,
    mem_frontier_of_coordUpperBoundary (by decide) hb2_ub,
    mem_frontier_of_coordUpperBoundary (by decide) hb3_ub,
    hcent, hch⟩

end TruthMines.LonelyRunnerMixedThresholds
