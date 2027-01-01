module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

public import TruthMines.Core.Geometry.UnitCircleDistance

public import Mathlib.Analysis.Convex.Basic
public import TruthMines.Results.LonelyRunnerMixedThresholds.Defs

open TruthMines.Core.Geometry.UnitCircleDistance

set_option autoImplicit false

/-!
# Non-Convexity and Failure of Finite Convex Decomposition for `MLPS_k` (`k ≥ 3`)

Machine-checked negative resolution of Question 2 of Alathea Jensen, *Mixed thresholds in the
Lonely Runner Conjecture*, `arXiv:2605.27941v1` (May 2026), Section 5, p. 20:

* **`mlps_not_finite_union_of_convex`**: For every `k ≥ 3` and every finite family `F` of convex
  subsets of `ℝ^k`, `mixedLonelinessParamSpace k ≠ ⋃ C ∈ F, C`.
* **`mlps_not_convex`**: For every `k ≥ 3`, `mixedLonelinessParamSpace k` is not convex.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerMixedThresholds

open scoped BigOperators
open MeasureTheory Set

/-! ### Private distance-to-nearest-integer and periodic subinterval measure helpers -/

private def subSeg (s i : ℕ) (u v : ℝ) : Set ℝ :=
  Set.Icc (((i : ℝ) + u) / (s : ℝ)) (((i : ℝ) + v) / (s : ℝ))

private def subPeriodicUnion (s : ℕ) (u v : ℝ) : Set ℝ :=
  ⋃ i ∈ Finset.range s, subSeg s i u v

private lemma mem_subPeriodicUnion_bounds {s : ℕ} {u v t : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hv : v < 1) (ht : t ∈ subPeriodicUnion s u v) :
    t ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ i : ℕ, i < s ∧ (i : ℝ) + u ≤ (s : ℝ) * t ∧ (s : ℝ) * t ≤ (i : ℝ) + v := by
  simp only [subPeriodicUnion, Set.mem_iUnion, Finset.mem_range] at ht
  rcases ht with ⟨i, hi, hlo, hhi⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by positivity
  have hi_le : (i : ℝ) + 1 ≤ (s : ℝ) := by
    have : i + 1 ≤ s := hi
    exact_mod_cast this
  refine ⟨⟨?_, ?_⟩, ⟨i, hi, ?_, ?_⟩⟩
  · have : (0 : ℝ) ≤ ((i : ℝ) + u) / (s : ℝ) := by positivity
    linarith
  · have hlt_num : (i : ℝ) + v < (s : ℝ) := by linarith
    have : ((i : ℝ) + v) / (s : ℝ) < 1 := by rwa [div_lt_one hs_pos]
    linarith
  · have := (div_le_iff₀ hs_pos).mp hlo
    linarith
  · have := (le_div_iff₀ hs_pos).mp hhi
    linarith

private lemma subPeriodicUnion_subset_Ico {s : ℕ} {u v : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hv : v < 1) :
    subPeriodicUnion s u v ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ ht => (mem_subPeriodicUnion_bounds hs hu hv ht).1

private lemma mem_subPeriodicUnion_safe {s : ℕ} {d t : ℝ}
    (hs : 0 < s) (hd_pos : 0 < d) (ht : t ∈ subPeriodicUnion s d (1 - d)) :
    t ∈ Set.Ico (0 : ℝ) 1 ∧ d ≤ distInt ((s : ℝ) * t) := by
  rcases mem_subPeriodicUnion_bounds hs hd_pos (by linarith) ht with ⟨hIco, i, _, hlo, hhi⟩
  refine ⟨hIco, distInt_ge_of_Icc (i : ℤ) ?_ ?_⟩
  · push_cast; linarith
  · push_cast; linarith

private lemma measurableSet_subPeriodicUnion (s : ℕ) (u v : ℝ) :
    MeasurableSet (subPeriodicUnion s u v) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

private lemma subSeg_disjoint {s : ℕ} {u v : ℝ} (hs : 0 < s) (hu : 0 < u) (hv : v < 1) :
    Set.PairwiseDisjoint (↑(Finset.range s) : Set ℕ) (fun i => subSeg s i u v) := by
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
  have h1 : t ≤ ((i : ℝ) + v) / (s : ℝ) := hti.2
  have h2 : ((j : ℝ) + u) / (s : ℝ) ≤ t := htj.1
  have h3 : ((i : ℝ) + v) / (s : ℝ) < ((j : ℝ) + u) / (s : ℝ) := by
    apply div_lt_div_of_pos_right _ hs_pos
    linarith
  linarith

private lemma volume_subPeriodicUnion {s : ℕ} {u v : ℝ}
    (hs : 0 < s) (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) :
    volume (subPeriodicUnion s u v) = ENNReal.ofReal (v - u) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  rw [subPeriodicUnion, measure_biUnion_finset (subSeg_disjoint hs hu hv)
    (fun _ _ => measurableSet_Icc)]
  have hterm : ∀ i ∈ Finset.range s,
      volume (subSeg s i u v) = ENNReal.ofReal ((v - u) / (s : ℝ)) := by
    intro i _
    dsimp [subSeg]
    rw [Real.volume_Icc]
    congr 1
    field_simp [hs_pos.ne']
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
  have hnn : 0 ≤ (v - u) / (s : ℝ) := div_nonneg (by linarith) hs_pos.le
  rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hs_pos.ne']

/-! ### 1D interval overlap calculus and 2D coprime periodic convolution -/

private lemma ovLen_le_right_width (A B C D : ℝ) (hCD : C ≤ D) :
    ovLen A B C D ≤ D - C := by
  dsimp [ovLen]
  apply max_le (by linarith)
  have h1 : min B D ≤ D := min_le_right B D
  have h2 : C ≤ max A C := le_max_right A C
  linarith

private lemma ovLen_pos_imp {A B C D : ℝ} (h : 0 < ovLen A B C D) :
    A < D ∧ C < B := by
  dsimp [ovLen] at h
  have hsub : 0 < min B D - max A C := by
    by_contra hle
    push Not at hle
    rw [max_eq_left hle] at h
    exact lt_irrefl 0 h
  have hAD : A < D := lt_of_le_of_lt (le_max_left A C) (lt_of_lt_of_le (sub_pos.mp hsub) (min_le_right B D))
  have hCB : C < B := lt_of_le_of_lt (le_max_right A C) (lt_of_lt_of_le (sub_pos.mp hsub) (min_le_left B D))
  exact ⟨hAD, hCB⟩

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
              dsimp [M]; push_cast
              linarith [show (k : ℝ) + 1 ≤ (n0 : ℝ) + (m : ℝ) by exact_mod_cast hk.2]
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
                dsimp [M]; push_cast
                linarith [show (k : ℝ) + 1 ≤ (n0 : ℝ) + (m : ℝ) by exact_mod_cast hk.2]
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
    (hklo : (klo : ℝ) + C + (q : ℝ) - 1 ≤ A) (hkhi : B ≤ (khi : ℝ) + C + 1) :
    (q : ℝ) * (B - A) ≤ ∑ k ∈ Finset.Icc klo khi, ovLen A B ((k : ℝ) + C) ((k : ℝ) + D) := by
  have hsplit_q : ∀ k : ℤ,
      ∑ r ∈ Finset.range q, ovLen A B (((k + (r : ℤ) : ℤ) : ℝ) + C) (((k + (r : ℤ) + 1 : ℤ) : ℝ) + C) ≤
        ovLen A B ((k : ℝ) + C) ((k : ℝ) + D) := by
    intro k
    have heq_q : ∀ m : ℕ,
        ∑ r ∈ Finset.range m,
          ovLen A B (((k + (r : ℤ) : ℤ) : ℝ) + C) (((k + (r : ℤ) + 1 : ℤ) : ℝ) + C) =
        ovLen A B ((k : ℝ) + C) ((k : ℝ) + C + (m : ℝ)) := by
      intro m
      induction m with
      | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero]
          dsimp [ovLen]
          apply (max_eq_left ?_).symm
          have : min B ((k : ℝ) + C) ≤ (k : ℝ) + C := min_le_right _ _
          have : (k : ℝ) + C ≤ max A ((k : ℝ) + C) := le_max_right _ _
          linarith
      | succ m ih =>
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by positivity
          rw [Finset.sum_range_succ, ih]
          have h1 : (((k + (m : ℤ) : ℤ) : ℝ) + C) = (k : ℝ) + C + (m : ℝ) := by push_cast; ring
          have h2 : (((k + (m : ℤ) + 1 : ℤ) : ℝ) + C) = (k : ℝ) + C + ((m + 1 : ℕ) : ℝ) := by
            push_cast; ring
          rw [h1, h2]
          exact (ovLen_add_split hAB (by linarith) (by push_cast; linarith)).symm
    rw [heq_q q]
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
            have hr_le : (r : ℝ) ≤ (q : ℝ) - 1 := by
              have : (r : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show r + 1 ≤ q by omega)
              linarith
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

private lemma volume_subPeriodicUnion_inter_coprime {g a b : ℕ} {u v d : ℝ}
    (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (hu_pos : 0 < u) (_huv : u ≤ v) (hv_lt : v < 1)
    (hd_pos : 0 < d) (_hd_hi : d ≤ 1 / 2) :
    volume (subPeriodicUnion (g * a) u v ∩ subPeriodicUnion (g * b) d (1 - d)) =
      ENNReal.ofReal ((1 / ((a : ℝ) * (b : ℝ))) *
        ∑ k ∈ Finset.Icc (-(a : ℤ) + 1) ((b : ℤ) - 1),
          ovLen ((b : ℝ) * u) ((b : ℝ) * v)
            ((k : ℝ) + (a : ℝ) * d) ((k : ℝ) + (a : ℝ) * (1 - d))) := by
  have hga : 0 < g * a := Nat.mul_pos hg ha
  have hgb : 0 < g * b := Nat.mul_pos hg hb
  have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  let P : Finset (ℕ × ℕ) := Finset.range (g * a) ×ˢ Finset.range (g * b)
  have hinter_eq : subPeriodicUnion (g * a) u v ∩ subPeriodicUnion (g * b) d (1 - d) =
      ⋃ p ∈ P, (subSeg (g * a) p.1 u v ∩ subSeg (g * b) p.2 d (1 - d)) := by
    ext t
    simp only [subPeriodicUnion, P, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_product,
      Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨⟨i, hi, hti⟩, ⟨j, hj, htj⟩⟩
      exact ⟨i, j, ⟨hi, hj⟩, hti, htj⟩
    · rintro ⟨i, j, ⟨hi, hj⟩, hti, htj⟩
      exact ⟨⟨i, hi, hti⟩, ⟨j, hj, htj⟩⟩
  have hpdisj : Set.PairwiseDisjoint (↑P : Set (ℕ × ℕ))
      (fun p => subSeg (g * a) p.1 u v ∩ subSeg (g * b) p.2 d (1 - d)) := by
    intro p1 hp1 p2 hp2 hne
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp1) with ⟨hp1a, hp1b⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hp2) with ⟨hp2a, hp2b⟩
    rw [Function.onFun]
    by_cases h1 : p1.1 ≠ p2.1
    · exact ((subSeg_disjoint hga hu_pos hv_lt hp1a hp2a h1).mono_left
        Set.inter_subset_left).mono_right Set.inter_subset_left
    · push Not at h1
      have h2 : p1.2 ≠ p2.2 := fun h => hne (Prod.ext h1 h)
      exact ((subSeg_disjoint hgb hd_pos (by linarith) hp1b hp2b h2).mono_left
        Set.inter_subset_right).mono_right Set.inter_subset_right
  rw [hinter_eq, measure_biUnion_finset hpdisj (fun _ _ => measurableSet_Icc.inter measurableSet_Icc)]
  have hinv_nn : (0 : ℝ) ≤ 1 / ((g : ℝ) * (a : ℝ) * (b : ℝ)) := by positivity
  let cellReal (i j : ℕ) : ℝ :=
    (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
      ovLen ((b : ℝ) * u) ((b : ℝ) * v)
        ((((a : ℤ) * (j : ℤ) - (b : ℤ) * (i : ℤ) : ℤ) : ℝ) + (a : ℝ) * d)
        ((((a : ℤ) * (j : ℤ) - (b : ℤ) * (i : ℤ) : ℤ) : ℝ) + (a : ℝ) * (1 - d))
  have hcell_nn : ∀ i j : ℕ, 0 ≤ cellReal i j := fun i j =>
    mul_nonneg hinv_nn (ovLen_nonneg _ _ _ _)
  have hcell : ∀ p ∈ P,
      volume (subSeg (g * a) p.1 u v ∩ subSeg (g * b) p.2 d (1 - d)) =
        ENNReal.ofReal (cellReal p.1 p.2) := by
    intro p _
    dsimp [subSeg, cellReal, ovLen]
    rw [Set.Icc_inter_Icc, Real.volume_Icc]
    have hdiff : min (((p.1 : ℝ) + v) / (((g * a : ℕ) : ℝ))) (((p.2 : ℝ) + (1 - d)) / (((g * b : ℕ) : ℝ))) -
        max (((p.1 : ℝ) + u) / (((g * a : ℕ) : ℝ))) (((p.2 : ℝ) + d) / (((g * b : ℕ) : ℝ))) =
        (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
          (min ((b : ℝ) * v)
              ((((a : ℤ) * (p.2 : ℤ) - (b : ℤ) * (p.1 : ℤ) : ℤ) : ℝ) + (a : ℝ) * (1 - d)) -
           max ((b : ℝ) * u)
              ((((a : ℤ) * (p.2 : ℤ) - (b : ℤ) * (p.1 : ℤ) : ℤ) : ℝ) + (a : ℝ) * d)) := by
      push_cast
      have hmin_scale : min (((p.1 : ℝ) + v) / ((g : ℝ) * (a : ℝ)))
          (((p.2 : ℝ) + (1 - d)) / ((g : ℝ) * (b : ℝ))) =
          (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
            ((b : ℝ) * (p.1 : ℝ) +
              min ((b : ℝ) * v)
                (((a : ℝ) * (p.2 : ℝ) - (b : ℝ) * (p.1 : ℝ)) + (a : ℝ) * (1 - d))) := by
        have hL : ((p.1 : ℝ) + v) / ((g : ℝ) * (a : ℝ)) =
            (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) * ((b : ℝ) * (p.1 : ℝ) + (b : ℝ) * v) := by
          field_simp [hg_r.ne', ha_r.ne', hb_r.ne']
        have hR : ((p.2 : ℝ) + (1 - d)) / ((g : ℝ) * (b : ℝ)) =
            (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
              ((b : ℝ) * (p.1 : ℝ) + (((a : ℝ) * (p.2 : ℝ) - (b : ℝ) * (p.1 : ℝ)) + (a : ℝ) * (1 - d))) := by
          field_simp [hg_r.ne', ha_r.ne', hb_r.ne']
          ring
        rw [hL, hR, ← mul_min_of_nonneg _ _ hinv_nn, add_min]
      have hmax_scale : max (((p.1 : ℝ) + u) / ((g : ℝ) * (a : ℝ)))
          (((p.2 : ℝ) + d) / ((g : ℝ) * (b : ℝ))) =
          (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
            ((b : ℝ) * (p.1 : ℝ) +
              max ((b : ℝ) * u)
                (((a : ℝ) * (p.2 : ℝ) - (b : ℝ) * (p.1 : ℝ)) + (a : ℝ) * d)) := by
        have hL : ((p.1 : ℝ) + u) / ((g : ℝ) * (a : ℝ)) =
            (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) * ((b : ℝ) * (p.1 : ℝ) + (b : ℝ) * u) := by
          field_simp [hg_r.ne', ha_r.ne', hb_r.ne']
        have hR : ((p.2 : ℝ) + d) / ((g : ℝ) * (b : ℝ)) =
            (1 / ((g : ℝ) * (a : ℝ) * (b : ℝ))) *
              ((b : ℝ) * (p.1 : ℝ) + (((a : ℝ) * (p.2 : ℝ) - (b : ℝ) * (p.1 : ℝ)) + (a : ℝ) * d)) := by
          field_simp [hg_r.ne', ha_r.ne', hb_r.ne']
          ring
        rw [hL, hR, ← mul_max_of_nonneg _ _ hinv_nn, add_max]
      rw [hmin_scale, hmax_scale]
      ring
    rw [hdiff]
    set X := min ((b : ℝ) * v)
        ((((a : ℤ) * (p.2 : ℤ) - (b : ℤ) * (p.1 : ℤ) : ℤ) : ℝ) + (a : ℝ) * (1 - d)) -
      max ((b : ℝ) * u)
        ((((a : ℤ) * (p.2 : ℤ) - (b : ℤ) * (p.1 : ℤ) : ℤ) : ℝ) + (a : ℝ) * d)
    rcases le_or_gt X 0 with hX0 | hXpos
    · rw [max_eq_left hX0, mul_zero, ENNReal.ofReal_zero]
      exact ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos hinv_nn hX0)
    · rw [max_eq_right hXpos.le]
  rw [Finset.sum_congr rfl hcell, ← ENNReal.ofReal_sum_of_nonneg (fun p _ => hcell_nn p.1 p.2)]
  congr 1
  have hvanish_outside : ∀ k : ℤ, (k ≤ -(a : ℤ) ∨ (b : ℤ) ≤ k) →
      ovLen ((b : ℝ) * u) ((b : ℝ) * v) ((k : ℝ) + (a : ℝ) * d) ((k : ℝ) + (a : ℝ) * (1 - d)) = 0 := by
    intro k hk
    dsimp [ovLen]
    apply max_eq_left
    rcases hk with hle | hge
    · have hk_r : (k : ℝ) ≤ -(a : ℝ) := by exact_mod_cast hle
      have : min ((b : ℝ) * v) ((k : ℝ) + (a : ℝ) * (1 - d)) ≤ (k : ℝ) + (a : ℝ) * (1 - d) :=
        min_le_right _ _
      have : (b : ℝ) * u ≤ max ((b : ℝ) * u) ((k : ℝ) + (a : ℝ) * d) := le_max_left _ _
      nlinarith
    · have hk_r : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      have : min ((b : ℝ) * v) ((k : ℝ) + (a : ℝ) * (1 - d)) ≤ (b : ℝ) * v :=
        min_le_left _ _
      have : (k : ℝ) + (a : ℝ) * d ≤ max ((b : ℝ) * u) ((k : ℝ) + (a : ℝ) * d) := le_max_right _ _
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
        apply congrArg₂ (ovLen ((b : ℝ) * u) ((b : ℝ) * v))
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
        have hov0 : ovLen ((b : ℝ) * u) ((b : ℝ) * v)
            ((k_cur : ℝ) + (a : ℝ) * d) ((k_cur : ℝ) + (a : ℝ) * (1 - d)) = 0 := by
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
              ovLen ((b : ℝ) * u) ((b : ℝ) * v)
                ((k_cur : ℝ) + (a : ℝ) * d) ((k_cur : ℝ) + (a : ℝ) * (1 - d)) := by
          dsimp [cellReal, k_cur]
        rw [hcell_eq, hov0, mul_zero]
    rw [Finset.sum_congr rfl hdiag, Finset.sum_product]
    have hinner : ∀ r1 ∈ Finset.range g,
        ∑ r2 ∈ Finset.range g, (if r1 = r2 then ∑ q ∈ Q1, cellReal q.1 q.2 else 0) =
          ∑ q ∈ Q1, cellReal q.1 q.2 := by
      intro r1 hr1
      simp [hr1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_blocks]
  have hQ1_sum : (g : ℝ) * ∑ q ∈ Q1, cellReal q.1 q.2 =
      (1 / ((a : ℝ) * (b : ℝ))) *
        ∑ q ∈ Q1, ovLen ((b : ℝ) * u) ((b : ℝ) * v)
          ((((a : ℤ) * (q.2 : ℤ) - (b : ℤ) * (q.1 : ℤ) : ℤ) : ℝ) + (a : ℝ) * d)
          ((((a : ℤ) * (q.2 : ℤ) - (b : ℤ) * (q.1 : ℤ) : ℤ) : ℝ) + (a : ℝ) * (1 - d)) := by
    dsimp [cellReal]
    rw [← Finset.mul_sum, ← mul_assoc]
    congr 1
    field_simp [hg_r.ne', ha_r.ne', hb_r.ne']
  rw [hQ1_sum]
  congr 1
  let kMap (q : ℕ × ℕ) : ℤ := (a : ℤ) * (q.2 : ℤ) - (b : ℤ) * (q.1 : ℤ)
  let Kset : Finset ℤ := Finset.Icc (-(a : ℤ) + 1) ((b : ℤ) - 1)
  let Qsub : Finset (ℕ × ℕ) := Q1.filter fun q => kMap q ∈ Kset
  have hfilter_eq : ∑ q ∈ Q1, ovLen ((b : ℝ) * u) ((b : ℝ) * v)
      (((kMap q : ℤ) : ℝ) + (a : ℝ) * d) (((kMap q : ℤ) : ℝ) + (a : ℝ) * (1 - d)) =
      ∑ q ∈ Qsub, ovLen ((b : ℝ) * u) ((b : ℝ) * v)
      (((kMap q : ℤ) : ℝ) + (a : ℝ) * d) (((kMap q : ℤ) : ℝ) + (a : ℝ) * (1 - d)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Q1 (fun q => kMap q ∈ Kset)]
    suffices h0 : ∑ q ∈ Q1.filter (fun q => kMap q ∉ Kset),
        ovLen ((b : ℝ) * u) ((b : ℝ) * v)
          (((kMap q : ℤ) : ℝ) + (a : ℝ) * d) (((kMap q : ℤ) : ℝ) + (a : ℝ) * (1 - d)) = 0 by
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

/-! ### Complement overlap bounds for `a = 1` -/

private lemma sum_ovLen_a1_complement_eq {b : ℕ} {A B d : ℝ}
    (_hb : 0 < b) (hA : 0 < A) (hAB : A ≤ B) (hBb : B < (b : ℝ))
    (hd_pos : 0 < d) (hd_hi : d ≤ 1 / 2) :
    ∑ k ∈ Finset.Icc (0 : ℤ) ((b : ℤ) - 1), ovLen A B ((k : ℝ) + d) ((k : ℝ) + 1 - d) +
      ∑ k ∈ Finset.Ico (-1 : ℤ) (b : ℤ), ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) =
    B - A := by
  have htel := sum_ovLen_unit_telescopes (A := A) (B := B) (C := d)
    (n0 := -1) (n1 := (b : ℤ)) hAB (by push_cast; linarith) (by push_cast; linarith)
  have hsplit : ∀ k ∈ Finset.Ico (-1 : ℤ) (b : ℤ),
      ovLen A B ((k : ℝ) + d) (((k + 1 : ℤ) : ℝ) + d) =
        ovLen A B ((k : ℝ) + d) ((k : ℝ) + 1 - d) +
        ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) := by
    intro k _
    have h1 : (((k + 1 : ℤ) : ℝ) + d) = (k : ℝ) + 1 + d := by push_cast; ring
    rw [h1]
    exact ovLen_add_split hAB (by linarith) (by linarith)
  have hsplit' : ∀ k ∈ Finset.Ico (-1 : ℤ) (b : ℤ),
      ovLen A B ((k : ℝ) + d) (((k + 1 : ℤ) : ℝ) + d) =
        ovLen A B ((k : ℝ) + d) ((k : ℝ) + 1 - d) +
        ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) := by
    intro k hk
    exact hsplit k hk
  rw [Finset.sum_congr rfl hsplit', Finset.sum_add_distrib] at htel
  have hIco_eq : Finset.Ico (-1 : ℤ) (b : ℤ) = insert (-1 : ℤ) (Finset.Icc (0 : ℤ) ((b : ℤ) - 1)) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotmem : (-1 : ℤ) ∉ Finset.Icc (0 : ℤ) ((b : ℤ) - 1) := by simp
  have hneg1_zero : ovLen A B (((-1 : ℤ) : ℝ) + d) (((-1 : ℤ) : ℝ) + 1 - d) = 0 := by
    dsimp [ovLen]
    apply max_eq_left
    have h1 : min B (((-1 : ℤ) : ℝ) + 1 - d) ≤ ((-1 : ℤ) : ℝ) + 1 - d := min_le_right _ _
    have h2 : A ≤ max A (((-1 : ℤ) : ℝ) + d) := le_max_left _ _
    push_cast at h1 h2 ⊢
    linarith
  have hfirst : ∑ k ∈ Finset.Ico (-1 : ℤ) (b : ℤ), ovLen A B ((k : ℝ) + d) ((k : ℝ) + 1 - d) =
      ∑ k ∈ Finset.Icc (0 : ℤ) ((b : ℤ) - 1), ovLen A B ((k : ℝ) + d) ((k : ℝ) + 1 - d) := by
    rw [hIco_eq, Finset.sum_insert hnotmem, hneg1_zero, zero_add]
  linarith

private lemma sum_ovLen_a1_ge_sub_two_d {b : ℕ} {A B d : ℝ}
    (hb : 0 < b) (hA : 0 < A) (hAB : A ≤ B) (hBb : B < (b : ℝ))
    (hd_pos : 0 < d) (hd_hi : d ≤ 1 / 2) (hw : B - A ≤ 1 - 2 * d) :
    (B - A) - 2 * d ≤
      ∑ k ∈ Finset.Icc (0 : ℤ) ((b : ℤ) - 1), ovLen A B ((k : ℝ) + d) ((k : ℝ) + 1 - d) := by
  have hcomp := sum_ovLen_a1_complement_eq hb hA hAB hBb hd_pos hd_hi
  let badPos : Finset ℤ := (Finset.Ico (-1 : ℤ) (b : ℤ)).filter
    (fun k : ℤ => 0 < ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d))
  have hbad_filter : ∑ k ∈ Finset.Ico (-1 : ℤ) (b : ℤ),
      ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) =
      ∑ k ∈ badPos, ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico (-1 : ℤ) (b : ℤ))
      (fun k : ℤ => 0 < ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d))]
    suffices h0 : ∑ k ∈ (Finset.Ico (-1 : ℤ) (b : ℤ)).filter
        (fun k : ℤ => ¬ 0 < ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d)),
        ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) = 0 by
      dsimp [badPos]; linarith
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_filter] at hk
    exact le_antisymm (not_lt.mp hk.2) (ovLen_nonneg _ _ _ _)
  have hcard1 : badPos.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro k1 hk1 k2 hk2
    simp only [badPos, Finset.mem_filter] at hk1 hk2
    rcases ovLen_pos_imp hk1.2 with ⟨hA1, hB1⟩
    rcases ovLen_pos_imp hk2.2 with ⟨hA2, hB2⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk12 : (k1 : ℝ) + 1 ≤ (k2 : ℝ) := by
        have : k1 + 1 ≤ k2 := hlt
        exact_mod_cast this
      linarith
    · have hk21 : (k2 : ℝ) + 1 ≤ (k1 : ℝ) := by
        have : k2 + 1 ≤ k1 := hgt
        exact_mod_cast this
      linarith
  have hbad_le : ∑ k ∈ badPos, ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) ≤ 2 * d := by
    calc
      ∑ k ∈ badPos, ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d)
          ≤ ∑ _k ∈ badPos, (2 * d) := by
            apply Finset.sum_le_sum
            intro k _
            have h := ovLen_le_right_width A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) (by linarith)
            linarith
      _ = (badPos.card : ℝ) * (2 * d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * (2 * d) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            exact_mod_cast hcard1
      _ = 2 * d := one_mul _
  linarith

private lemma sum_ovLen_a1_large_width_ge {b : ℕ} {A B d : ℝ}
    (hb : 0 < b) (hA : 0 < A) (hAB : A ≤ B) (hBb : B < (b : ℝ))
    (hd_pos : 0 < d) (hd_le9 : d ≤ 1 / 9) (hw : 7 / 9 ≤ B - A) :
    (if B - A < 1 then (1 / 3 : ℝ) else (5 / 9 : ℝ) * (B - A)) ≤
      ∑ k ∈ Finset.Icc (0 : ℤ) ((b : ℤ) - 1), ovLen A B ((k : ℝ) + d) ((k : ℝ) + 1 - d) := by
  have hd_hi : d ≤ 1 / 2 := by linarith
  have hcomp := sum_ovLen_a1_complement_eq hb hA hAB hBb hd_pos hd_hi
  let badPos : Finset ℤ := (Finset.Ico (-1 : ℤ) (b : ℤ)).filter
    (fun k : ℤ => 0 < ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d))
  have hbad_filter : ∑ k ∈ Finset.Ico (-1 : ℤ) (b : ℤ),
      ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) =
      ∑ k ∈ badPos, ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico (-1 : ℤ) (b : ℤ))
      (fun k : ℤ => 0 < ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d))]
    suffices h0 : ∑ k ∈ (Finset.Ico (-1 : ℤ) (b : ℤ)).filter
        (fun k : ℤ => ¬ 0 < ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d)),
        ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) = 0 by
      dsimp [badPos]; linarith
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_filter] at hk
    exact le_antisymm (not_lt.mp hk.2) (ovLen_nonneg _ _ _ _)
  by_cases hw16 : B - A < 16 / 9
  · have hcard2 : badPos.card ≤ 2 := by
      by_cases hne : badPos.Nonempty
      · let k0 : ℤ := badPos.min' hne
        have hk0_mem : k0 ∈ badPos := Finset.min'_mem badPos hne
        have hsub : badPos ⊆ ({k0, k0 + 1} : Finset ℤ) := by
          intro k hk
          have hk0_le : k0 ≤ k := Finset.min'_le badPos k hk
          simp only [badPos, Finset.mem_filter] at hk0_mem hk
          rcases ovLen_pos_imp hk0_mem.2 with ⟨hA0, _⟩
          rcases ovLen_pos_imp hk.2 with ⟨_, hBk⟩
          have hnot2 : ¬ (k0 + 2 ≤ k) := by
            intro hge2
            have hge2_r : (k0 : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hge2
            linarith
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        decide
    have hbad_le : ∑ k ∈ badPos, ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) ≤ 4 * d := by
      calc
        ∑ k ∈ badPos, ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d)
            ≤ ∑ _k ∈ badPos, (2 * d) := by
              apply Finset.sum_le_sum
              intro k _
              have h := ovLen_le_right_width A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) (by linarith)
              linarith
        _ = (badPos.card : ℝ) * (2 * d) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (2 * d) := by
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              exact_mod_cast hcard2
        _ = 4 * d := by ring
    split_ifs with hlt1
    · linarith
    · push Not at hlt1
      linarith
  · push Not at hw16
    have hif_eq : (if B - A < 1 then (1 / 3 : ℝ) else (5 / 9 : ℝ) * (B - A)) =
        (5 / 9 : ℝ) * (B - A) := by split_ifs <;> [exfalso; rfl]; linarith
    rw [hif_eq]
    by_cases hne : badPos.Nonempty
    · let klo : ℤ := ⌊A - 1 - d⌋ + 1
      let khi : ℤ := ⌊B - 1 + d⌋
      have hsub : badPos ⊆ Finset.Icc klo khi := by
        intro k hk
        simp only [badPos, Finset.mem_filter] at hk
        rcases ovLen_pos_imp hk.2 with ⟨hAk, hBk⟩
        simp only [Finset.mem_Icc, klo, khi]
        have h1 : ⌊A - 1 - d⌋ < k := Int.floor_lt.mpr (by linarith)
        have h2 : k ≤ ⌊B - 1 + d⌋ := Int.le_floor.mpr (by linarith)
        omega
      rcases hne with ⟨kw, hkw⟩
      have hkw_Icc := Finset.mem_Icc.mp (hsub hkw)
      have hk_le : klo ≤ khi := le_trans hkw_Icc.1 hkw_Icc.2
      have hcard_Icc : ((Finset.Icc klo khi).card : ℝ) ≤ (B - A) + 2 * d + 1 := by
        let N : ℕ := (khi + 1 - klo).toNat
        have hcard_le_N : (Finset.Icc klo khi).card ≤ N := by
          have hcard_range : (Finset.range N).card = N := Finset.card_range N
          rw [← hcard_range]
          refine Finset.card_le_card_of_injOn (fun k => (k - klo).toNat) ?_ ?_
          · intro k hk
            have hk' := Finset.mem_Icc.mp (Finset.mem_coe.mp hk)
            simp only [Finset.coe_range, Set.mem_Iio, N]
            omega
          · intro k1 hk1 k2 hk2 heq
            have hk1' := Finset.mem_Icc.mp (Finset.mem_coe.mp hk1)
            have hk2' := Finset.mem_Icc.mp (Finset.mem_coe.mp hk2)
            have hk1_nn : 0 ≤ k1 - klo := by omega
            have hk2_nn : 0 ≤ k2 - klo := by omega
            have h1z : ((k1 - klo).toNat : ℤ) = k1 - klo := Int.toNat_of_nonneg hk1_nn
            have h2z : ((k2 - klo).toNat : ℤ) = k2 - klo := Int.toNat_of_nonneg hk2_nn
            dsimp only at heq
            rw [← Int.ofNat_inj, h1z, h2z] at heq
            omega
        have hN_z : (N : ℤ) = khi + 1 - klo := Int.toNat_of_nonneg (by omega)
        have hN_r : (N : ℝ) = (khi : ℝ) + 1 - (klo : ℝ) := by
          have : ((N : ℤ) : ℝ) = ((khi + 1 - klo : ℤ) : ℝ) := by exact_mod_cast hN_z
          push_cast at this; linarith
        have hcard_le_r : ((Finset.Icc klo khi).card : ℝ) ≤ (khi : ℝ) + 1 - (klo : ℝ) := by
          rw [← hN_r]; exact_mod_cast hcard_le_N
        refine le_trans hcard_le_r ?_
        have hf1 : (⌊B - 1 + d⌋ : ℝ) ≤ B - 1 + d := Int.floor_le _
        have hf2 : A - 1 - d - 1 < (⌊A - 1 - d⌋ : ℝ) := by
          have := Int.lt_floor_add_one (A - 1 - d)
          linarith
        dsimp [klo, khi]
        push_cast
        linarith
      have hbad_le : ∑ k ∈ badPos, ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) ≤
          (2 / 9 : ℝ) * ((B - A) + 11 / 9) := by
        calc
          ∑ k ∈ badPos, ovLen A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d)
              ≤ ∑ _k ∈ badPos, (2 * d) := by
                apply Finset.sum_le_sum
                intro k _
                have h := ovLen_le_right_width A B ((k : ℝ) + 1 - d) ((k : ℝ) + 1 + d) (by linarith)
                linarith
          _ = (badPos.card : ℝ) * (2 * d) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((Finset.Icc klo khi).card : ℝ) * (2 * d) := by
                apply mul_le_mul_of_nonneg_right _ (by linarith)
                exact_mod_cast Finset.card_le_card hsub
          _ ≤ ((B - A) + 2 * d + 1) * (2 * d) :=
                mul_le_mul_of_nonneg_right hcard_Icc (by linarith)
          _ ≤ ((B - A) + 11 / 9) * (2 / 9) := by
                apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
          _ = (2 / 9 : ℝ) * ((B - A) + 11 / 9) := by ring
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hbad_filter
      linarith

/-! ### All-(`m ≥ 4`), all-(`k ≥ 3`) non-convex staircase parameters and 2D/3D measure estimates -/

private noncomputable def etaM (m : ℕ) : ℝ :=
  1 / (256 * (m : ℝ) ^ 3)

private noncomputable def deltaM (m : ℕ) : ℝ :=
  1 / (4 * (m : ℝ)) + etaM m

private noncomputable def d1M (m : ℕ) : ℝ :=
  1 / 2 - deltaM m

private noncomputable def d2M (m : ℕ) : ℝ :=
  1 / (4 * (m : ℝ))

private noncomputable def d3M (m : ℕ) : ℝ :=
  (16 * (m : ℝ) - 5) / (16 * (m : ℝ) * (2 * (m : ℝ) + 1))

private noncomputable def staircaseVec (k m : ℕ) : Fin k → ℝ := fun i =>
  if i.1 = 0 then d1M m
  else if i.1 = 1 then d2M m
  else if i.1 = 2 then d3M m
  else etaM m / (4 * (k : ℝ))

private lemma staircase_param_bounds {m : ℕ} (hm : 4 ≤ m) :
    0 < etaM m ∧
    etaM m ≤ 1 / 4096 ∧
    0 < deltaM m ∧
    deltaM m < 1 / 8 ∧
    0 < d1M m ∧
    d1M m < 1 / 2 ∧
    0 < d2M m ∧
    d2M m ≤ 1 / (2 * (m : ℝ) + 1) ∧
    0 < d3M m ∧
    d3M m ≤ 1 / (2 * (m : ℝ) + 1) ∧
    1 / (2 * (m : ℝ) + 1) ≤ 1 / 9 := by
  have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
  have heta_pos : 0 < etaM m := by dsimp [etaM]; positivity
  have heta_hi : etaM m ≤ 1 / 4096 := by
    dsimp [etaM]
    apply one_div_le_one_div_of_le (by positivity)
    have hm2 : (16 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hm3 : (64 : ℝ) ≤ (m : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hdelta_pos : 0 < deltaM m := by dsimp [deltaM]; positivity
  have hdelta_hi : deltaM m < 1 / 8 := by
    dsimp [deltaM]
    have : 1 / (4 * (m : ℝ)) ≤ 1 / 16 := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hd2_pos : 0 < d2M m := by dsimp [d2M]; positivity
  have hd2_hi : d2M m ≤ 1 / (2 * (m : ℝ) + 1) := by
    dsimp [d2M]
    exact one_div_le_one_div_of_le h2m1_pos (by linarith)
  have hd3_pos : 0 < d3M m := by
    dsimp [d3M]
    exact div_pos (by linarith) (by positivity)
  have hd3_hi : d3M m ≤ 1 / (2 * (m : ℝ) + 1) := by
    dsimp [d3M]
    rw [div_le_div_iff₀ (by positivity) h2m1_pos]
    nlinarith
  have h19 : 1 / (2 * (m : ℝ) + 1) ≤ 1 / 9 :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  refine ⟨heta_pos, heta_hi, hdelta_pos, hdelta_hi, ?_, ?_, hd2_pos, hd2_hi, hd3_pos, hd3_hi, h19⟩
  · dsimp [d1M]; linarith
  · dsimp [d1M]; linarith

private lemma nat_seven_mul_div_nine_ge {a : ℕ} (ha : 3 ≤ a) :
    3 * a ≤ 5 * ((7 * a) / 9) := by
  have hmod := Nat.div_add_mod (7 * a) 9
  have hrem : (7 * a) % 9 < 9 := Nat.mod_lt _ (by decide)
  rcases (by omega : a = 3 ∨ a = 4 ∨ 5 ≤ a) with rfl | rfl | ha5 <;> omega

private lemma nat_seven_mul_div_nine_ge_half {a : ℕ} (ha : 2 ≤ a) :
    a ≤ 2 * ((7 * a) / 9) := by
  have hmod := Nat.div_add_mod (7 * a) 9
  have hrem : (7 * a) % 9 < 9 := Nat.mod_lt _ (by decide)
  omega

set_option maxHeartbeats 800000 in
private lemma case1_conv_lower_bound {m a b : ℕ} {d : ℝ}
    (hm : 4 ≤ m) (hd_pos : 0 < d) (hd_le : d ≤ 1 / (2 * (m : ℝ) + 1))
    (ha : 0 < a) (hb : 0 < b) (hab_ne : a ≠ b) (hcop : Nat.Coprime a b)
    (hnot12 : ¬ (a = 1 ∧ b = 2)) :
    (if a = 2 ∧ b = 1 then (1 / 2 : ℝ) else (1 / 2 : ℝ) + 1 / (6 * (m : ℝ))) *
        (1 - 2 * d1M m) ≤
      (1 / ((a : ℝ) * (b : ℝ))) *
        ∑ k ∈ Finset.Icc (-(a : ℤ) + 1) ((b : ℤ) - 1),
          ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
            ((k : ℝ) + (a : ℝ) * d) ((k : ℝ) + (a : ℝ) * (1 - d)) := by
  rcases staircase_param_bounds hm with
    ⟨heta_pos, _, _, hdelta_hi, hd1_pos, hd1_hi, _, _, _, _, h19⟩
  have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd_le9 : d ≤ 1 / 9 := le_trans hd_le h19
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hab_r : (0 : ℝ) < (a : ℝ) * (b : ℝ) := by positivity
  have hmargin : 1 / (6 * (m : ℝ)) ≤ 1 / 24 :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h1_sub_2d1 : 1 - 2 * d1M m = 2 * deltaM m := by dsimp [d1M]; ring
  have h1_sub_2d1_pos : 0 < 1 - 2 * d1M m := by linarith
  split_ifs with h21
  ·
    rcases h21 with ⟨rfl, rfl⟩
    have hsum_ge := sum_ovLen_multi_unit_ge
      (A := (1 : ℝ) * d1M m) (B := (1 : ℝ) * (1 - d1M m))
      (C := (2 : ℝ) * d) (D := (2 : ℝ) * (1 - d))
      (klo := -(2 : ℤ) + 1) (khi := (1 : ℤ) - 1) 1
      (by linarith) (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    push_cast at hsum_ge ⊢
    linarith
  · by_cases ha3 : 3 ≤ a
    · let q : ℕ := (7 * a) / 9
      have hq_le : (a : ℝ) * d + (q : ℝ) ≤ (a : ℝ) * (1 - d) := by
        have hdiv : 9 * q ≤ 7 * a := Nat.mul_div_le (7 * a) 9
        have hdiv_r : (9 : ℝ) * (q : ℝ) ≤ (7 : ℝ) * (a : ℝ) := by exact_mod_cast hdiv
        nlinarith
      have hq_ge : (3 : ℝ) * (a : ℝ) ≤ (5 : ℝ) * (q : ℝ) := by
        exact_mod_cast nat_seven_mul_div_nine_ge ha3
      have hsum_ge := sum_ovLen_multi_unit_ge
        (A := (b : ℝ) * d1M m) (B := (b : ℝ) * (1 - d1M m))
        (C := (a : ℝ) * d) (D := (a : ℝ) * (1 - d))
        (klo := -(a : ℤ) + 1) (khi := (b : ℤ) - 1) q
        (by nlinarith) hq_le (by push_cast; nlinarith) (by push_cast; nlinarith)
      have htarget : (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * ((a : ℝ) * (b : ℝ)) ≤
          (q : ℝ) * ((b : ℝ) * (1 - d1M m) - (b : ℝ) * d1M m) := by
        have h35 : 1 / 2 + 1 / (6 * (m : ℝ)) ≤ 3 / 5 := by linarith
        have h1 : (1 / 2 + 1 / (6 * (m : ℝ))) * (a : ℝ) ≤ (q : ℝ) := by nlinarith
        have h2 : (0 : ℝ) ≤ (b : ℝ) * (1 - 2 * d1M m) := by positivity
        calc
          (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * ((a : ℝ) * (b : ℝ))
              = ((1 / 2 + 1 / (6 * (m : ℝ))) * (a : ℝ)) * ((b : ℝ) * (1 - 2 * d1M m)) := by ring
          _ ≤ (q : ℝ) * ((b : ℝ) * (1 - 2 * d1M m)) := mul_le_mul_of_nonneg_right h1 h2
          _ = (q : ℝ) * ((b : ℝ) * (1 - d1M m) - (b : ℝ) * d1M m) := by ring
      calc
        (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m)
            = (1 / ((a : ℝ) * (b : ℝ))) *
                ((1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * ((a : ℝ) * (b : ℝ))) := by
              field_simp [ha_r.ne', hb_r.ne']
        _ ≤ (1 / ((a : ℝ) * (b : ℝ))) *
              ∑ k ∈ Finset.Icc (-(a : ℤ) + 1) ((b : ℤ) - 1),
                ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                  ((k : ℝ) + (a : ℝ) * d) ((k : ℝ) + (a : ℝ) * (1 - d)) :=
              mul_le_mul_of_nonneg_left (le_trans htarget hsum_ge) (by positivity)
    · have ha12 : a = 1 ∨ a = 2 := by omega
      rcases ha12 with rfl | rfl
      · -- a = 1, so b ≥ 3
        have hb3 : 3 ≤ b := by omega
        let L1 : ℝ := (b : ℝ) * (1 - 2 * d1M m)
        have hL1_eq : (b : ℝ) * (1 - d1M m) - (b : ℝ) * d1M m = L1 := by dsimp [L1]; ring
        by_cases hL1_ge1 : 1 ≤ L1
        · have hge := sum_ovLen_a1_large_width_ge (b := b)
            (A := (b : ℝ) * d1M m) (B := (b : ℝ) * (1 - d1M m)) (d := d)
            hb (by positivity) (by nlinarith) (by nlinarith) hd_pos hd_le9 (by linarith)
          rw [hL1_eq] at hge
          have hif_l1 : (if L1 < 1 then (1 / 3 : ℝ) else (5 / 9 : ℝ) * L1) = (5 / 9 : ℝ) * L1 := by
            split_ifs <;> [exfalso; rfl]; linarith
          rw [hif_l1] at hge
          have h1_mul : ∀ k : ℤ, (k : ℝ) + (1 : ℝ) * d = (k : ℝ) + d := fun _ => by ring
          have h2_mul : ∀ k : ℤ, (k : ℝ) + (1 : ℝ) * (1 - d) = (k : ℝ) + 1 - d := fun _ => by ring
          push_cast
          simp_rw [h1_mul, h2_mul]
          calc
            (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m)
                ≤ (5 / 9 : ℝ) * (1 - 2 * d1M m) := by nlinarith
            _ = (1 / (b : ℝ)) * ((5 / 9 : ℝ) * L1) := by
                dsimp [L1]; field_simp [hb_r.ne']
            _ ≤ (1 / (1 * (b : ℝ))) * ∑ k ∈ Finset.Icc (0 : ℤ) ((b : ℤ) - 1),
                  ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                    ((k : ℝ) + d) ((k : ℝ) + 1 - d) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_left hge (by positivity)
        · push Not at hL1_ge1
          by_cases hodd : b % 2 = 1
          · -- a = 1, b = 2 r + 1 odd, L1 < 1: single term k = r gives min(L1, 1 - 2 d) ≥ (3/4) L1
            let r : ℕ := b / 2
            have hb_eq : b = 2 * r + 1 := by omega
            have hr_mem : (r : ℤ) ∈ Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1) := by
              simp only [Finset.mem_Icc]; omega
            have hsingle : ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                (((r : ℤ) : ℝ) + (1 : ℝ) * d) (((r : ℤ) : ℝ) + (1 : ℝ) * (1 - d)) ≥
                (3 / 4 : ℝ) * L1 := by
              have hb_r_eq : (b : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hb_eq
              have hA_eq : (b : ℝ) * d1M m = (r : ℝ) + 1 / 2 - L1 / 2 := by
                dsimp [L1]; rw [hb_r_eq]; ring
              have hB_eq : (b : ℝ) * (1 - d1M m) = (r : ℝ) + 1 / 2 + L1 / 2 := by
                dsimp [L1]; rw [hb_r_eq]; ring
              dsimp [ovLen]
              push_cast
              rw [hA_eq, hB_eq]
              have hL1_pos : 0 < L1 := by dsimp [L1]; positivity
              apply le_trans _ (le_max_right 0 _)
              by_cases hcmp : L1 / 2 ≤ 1 / 2 - d
              · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
                linarith
              · push Not at hcmp
                rw [min_eq_right (by linarith), max_eq_right (by linarith)]
                linarith
            have hsum_ge : (3 / 4 : ℝ) * L1 ≤
                ∑ k ∈ Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1),
                  ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                    ((k : ℝ) + (1 : ℝ) * d) ((k : ℝ) + (1 : ℝ) * (1 - d)) :=
              le_trans hsingle (Finset.single_le_sum (f := fun k : ℤ => ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m)) ((k : ℝ) + (1 : ℝ) * d) ((k : ℝ) + (1 : ℝ) * (1 - d))) (fun _ _ => ovLen_nonneg _ _ _ _) hr_mem)
            have hprod_le : (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * ((1 : ℝ) * (b : ℝ)) ≤
                ∑ k ∈ Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1),
                  ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                    ((k : ℝ) + (1 : ℝ) * d) ((k : ℝ) + (1 : ℝ) * (1 - d)) := by
              calc
                (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * ((1 : ℝ) * (b : ℝ))
                    = (1 / 2 + 1 / (6 * (m : ℝ))) * L1 := by dsimp [L1]; ring
                _ ≤ (3 / 4 : ℝ) * L1 := by
                    have : 0 < L1 := by dsimp [L1]; positivity
                    nlinarith
                _ ≤ _ := hsum_ge
            push_cast
            calc
              (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m)
                  = (1 / (1 * (b : ℝ))) *
                      ((1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * (1 * (b : ℝ))) := by
                    field_simp [hb_r.ne']
              _ ≤ (1 / ((1 : ℝ) * (b : ℝ))) *
                    ∑ k ∈ Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1),
                      ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                        ((k : ℝ) + (1 : ℝ) * d) ((k : ℝ) + (1 : ℝ) * (1 - d)) :=
                mul_le_mul_of_nonneg_left hprod_le
                  (div_nonneg zero_le_one (by positivity) : (0 : ℝ) ≤ 1 / ((1 : ℝ) * (b : ℝ)))
          · -- a = 1, b = 2 r ≥ 4 even, L1 < 1: two terms k = r - 1 and k = r give L1 - 2 d
            let r : ℕ := b / 2
            have hb_eq : b = 2 * r := by omega
            have hr2 : 2 ≤ r := by omega
            have hr1_mem : ((r : ℤ) - 1) ∈ Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1) := by
              simp only [Finset.mem_Icc]; omega
            have hr_mem : (r : ℤ) ∈ Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1) := by
              simp only [Finset.mem_Icc]; omega
            have hpair_sub : ({(r : ℤ) - 1, (r : ℤ)} : Finset ℤ) ⊆
                Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1) := by
              intro k hk
              simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl
              · exact hr1_mem
              · exact hr_mem
            have hb_r_eq : (b : ℝ) = 2 * (r : ℝ) := by exact_mod_cast hb_eq
            have hA_eq : (b : ℝ) * d1M m = (r : ℝ) - L1 / 2 := by
              dsimp [L1]; rw [hb_r_eq]; ring
            have hB_eq : (b : ℝ) * (1 - d1M m) = (r : ℝ) + L1 / 2 := by
              dsimp [L1]; rw [hb_r_eq]; ring
            have hL1_gt_2m : 2 / (m : ℝ) < L1 := by
              have hb4 : (4 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 4 ≤ b by omega)
              dsimp [L1]
              rw [h1_sub_2d1]
              dsimp [deltaM]
              have h1 : 4 * (2 * (1 / (4 * (m : ℝ)))) = 2 / (m : ℝ) := by ring
              have h2 : (4 : ℝ) * (2 * (1 / (4 * (m : ℝ)) + etaM m)) ≤
                  (b : ℝ) * (2 * (1 / (4 * (m : ℝ)) + etaM m)) :=
                mul_le_mul_of_nonneg_right hb4 (by positivity)
              linarith
            have hd_lt_halfL1 : d < L1 / 2 := by
              have : 1 / (2 * (m : ℝ) + 1) < 1 / (m : ℝ) :=
                one_div_lt_one_div_of_lt (by linarith) (by linarith)
              have h2m : 2 / (m : ℝ) = 2 * (1 / (m : ℝ)) := by ring
              linarith
            have hL1_pos : 0 < L1 := by dsimp [L1]; positivity
            have hterm1 : ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                ((((r : ℤ) - 1 : ℤ) : ℝ) + (1 : ℝ) * d)
                ((((r : ℤ) - 1 : ℤ) : ℝ) + (1 : ℝ) * (1 - d)) = L1 / 2 - d := by
              dsimp [ovLen]
              push_cast; simp only [one_mul]
              have hmax1 : max ((r : ℝ) - L1 / 2) ((r : ℝ) - 1 + d) = (r : ℝ) - L1 / 2 :=
                max_eq_left (by linarith only [hL1_ge1, hd_le9])
              rw [hA_eq, hB_eq, min_eq_right (by linarith only [hL1_pos, hd_pos]), hmax1]
              rw [max_eq_right (by linarith only [hd_lt_halfL1])]
              ring
            have hterm2 : ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                (((r : ℤ) : ℝ) + (1 : ℝ) * d) (((r : ℤ) : ℝ) + (1 : ℝ) * (1 - d)) = L1 / 2 - d := by
              dsimp [ovLen]
              push_cast; simp only [one_mul]
              have hmax2 : max ((r : ℝ) - L1 / 2) ((r : ℝ) + d) = (r : ℝ) + d :=
                max_eq_right (by linarith only [hL1_pos, hd_pos])
              rw [hA_eq, hB_eq, min_eq_left (by linarith only [hL1_ge1, hd_le9]), hmax2]
              rw [max_eq_right (by linarith only [hd_lt_halfL1])]
              ring
            have htwo : L1 - 2 * d ≤
                ∑ k ∈ Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1),
                  ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                    ((k : ℝ) + (1 : ℝ) * d) ((k : ℝ) + (1 : ℝ) * (1 - d)) := by
              have hne_pair : ((r : ℤ) - 1) ≠ (r : ℤ) := by omega
              have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg
                (f := fun k : ℤ => ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                  ((k : ℝ) + (1 : ℝ) * d) ((k : ℝ) + (1 : ℝ) * (1 - d)))
                hpair_sub (fun _ _ _ => ovLen_nonneg _ _ _ _)
              rw [Finset.sum_pair hne_pair, hterm1, hterm2] at hsub_sum
              have hsum_eq : L1 - 2 * d = L1 / 2 - d + (L1 / 2 - d) := by ring
              rw [hsum_eq]
              exact hsub_sum
            have hratio : (1 / 2 + 1 / (6 * (m : ℝ))) * L1 ≤ L1 - 2 * d := by
              -- Equivalently 2 d ≤ (1/2 - 1/(6 m)) L1; holds since 2 d ≤ 2/(2 m + 1) and L1 > 2/m!
              have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
              have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
              have hkey : 2 / (2 * (m : ℝ) + 1) ≤ (1 / 2 - 1 / (6 * (m : ℝ))) * (2 / (m : ℝ)) := by
                rw [← sub_nonneg]
                have hrew : (1 / 2 - 1 / (6 * (m : ℝ))) * (2 / (m : ℝ)) - 2 / (2 * (m : ℝ) + 1) =
                    ((m : ℝ) - 1) / (3 * (m : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) := by
                  field_simp [hm_pos.ne', h2m1_pos.ne']
                  ring
                rw [hrew]
                exact div_nonneg (by linarith) (by positivity)
              have hstep : (1 / 2 - 1 / (6 * (m : ℝ))) * (2 / (m : ℝ)) ≤
                  (1 / 2 - 1 / (6 * (m : ℝ))) * L1 :=
                mul_le_mul_of_nonneg_left hL1_gt_2m.le (by linarith)
              have hd2 : 2 * d ≤ 2 / (2 * (m : ℝ) + 1) := by
                rw [show (2 : ℝ) / (2 * (m : ℝ) + 1) = 2 * (1 / (2 * (m : ℝ) + 1)) by ring]
                exact mul_le_mul_of_nonneg_left hd_le (by norm_num : (0 : ℝ) ≤ 2)
              have hrew2 : L1 - (1 / 2 + 1 / (6 * (m : ℝ))) * L1 = (1 / 2 - 1 / (6 * (m : ℝ))) * L1 := by ring
              linarith only [hrew2, hkey, hstep, hd2]
            have hprod_le : (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * ((1 : ℝ) * (b : ℝ)) ≤
                ∑ k ∈ Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1),
                  ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                    ((k : ℝ) + (1 : ℝ) * d) ((k : ℝ) + (1 : ℝ) * (1 - d)) := by
              calc
                (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * ((1 : ℝ) * (b : ℝ))
                    = (1 / 2 + 1 / (6 * (m : ℝ))) * L1 := by dsimp [L1]; ring
                _ ≤ L1 - 2 * d := hratio
                _ ≤ _ := htwo
            push_cast
            calc
              (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m)
                  = (1 / (1 * (b : ℝ))) *
                      ((1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * (1 * (b : ℝ))) := by
                    field_simp [hb_r.ne']
              _ ≤ (1 / ((1 : ℝ) * (b : ℝ))) *
                  ∑ k ∈ Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1),
                    ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                      ((k : ℝ) + (1 : ℝ) * d) ((k : ℝ) + (1 : ℝ) * (1 - d)) :=
              mul_le_mul_of_nonneg_left hprod_le
                (div_nonneg zero_le_one (by positivity) : (0 : ℝ) ≤ 1 / ((1 : ℝ) * (b : ℝ)))
      · -- a = 2, so b ≥ 3 is odd (since Nat.Coprime 2 b and b ≠ 1)
        have hb3 : 3 ≤ b := by omega
        have hb_odd : b % 2 = 1 := by
          have : Nat.gcd 2 b = 1 := hcop
          by_contra hev
          have h2dvd : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
          have h2gcd : 2 ∣ Nat.gcd 2 b := Nat.dvd_gcd (dvd_refl 2) h2dvd
          rw [this] at h2gcd
          omega
        let L1 : ℝ := (b : ℝ) * (1 - 2 * d1M m)
        have hL1_pos : 0 < L1 := by dsimp [L1]; positivity
        by_cases hL1_ge1 : 1 ≤ L1
        · -- Split [k + 2 d, k + 2(1 - d)] at k + 2 d + 1: piece 1 telescopes to L1, piece 2 gives ≥ (5/18) L1
          have hAB1 : (b : ℝ) * d1M m ≤ (b : ℝ) * (1 - d1M m) :=
            mul_le_mul_of_nonneg_left (by linarith only [hd1_hi]) hb_r.le
          have hsplit : ∀ k ∈ Finset.Icc (-(2 : ℤ) + 1) ((b : ℤ) - 1),
              ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                ((k : ℝ) + (2 : ℝ) * d) ((k : ℝ) + (2 : ℝ) * (1 - d)) =
              ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                ((k : ℝ) + (2 : ℝ) * d) ((k : ℝ) + (2 : ℝ) * d + 1) +
              ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                ((k : ℝ) + (2 : ℝ) * d + 1) ((k : ℝ) + (2 : ℝ) * (1 - d)) :=
            fun k _ => ovLen_add_split hAB1 (by linarith only) (by linarith only [hd_le9])
          have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
          have hcast2z : ((2 : ℕ) : ℤ) = (2 : ℤ) := by norm_num
          simp only [hcast2, hcast2z]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
          have hpiece1 : ∑ k ∈ Finset.Icc (-(2 : ℤ) + 1) ((b : ℤ) - 1),
              ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                ((k : ℝ) + (2 : ℝ) * d) ((k : ℝ) + (2 : ℝ) * d + 1) = L1 := by
            have hIcc_Ico : Finset.Icc (-(2 : ℤ) + 1) ((b : ℤ) - 1) = Finset.Ico (-1 : ℤ) (b : ℤ) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            rw [hIcc_Ico]
            have hrew : ∀ k ∈ Finset.Ico (-1 : ℤ) (b : ℤ),
                ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                  ((k : ℝ) + (2 : ℝ) * d) ((k : ℝ) + (2 : ℝ) * d + 1) =
                ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                  ((k : ℝ) + (2 : ℝ) * d) (((k + 1 : ℤ) : ℝ) + (2 : ℝ) * d) := by
              intro k _
              congr 1; push_cast; ring
            have hAB' : (b : ℝ) * d1M m ≤ (b : ℝ) * (1 - d1M m) :=
              mul_le_mul_of_nonneg_left (by linarith only [hd1_hi]) hb_r.le
            have h0' : (((-1 : ℤ) : ℝ) + (2 : ℝ) * d) ≤ (b : ℝ) * d1M m := by
              have h0 : 0 ≤ (b : ℝ) * d1M m := by positivity
              push_cast; linarith only [h0, hd_le9]
            have h1' : (b : ℝ) * (1 - d1M m) ≤ (((b : ℤ) : ℝ) + (2 : ℝ) * d) := by
              have h1 : (b : ℝ) * (1 - d1M m) ≤ (b : ℝ) :=
                mul_le_of_le_one_right hb_r.le (by linarith only [hd1_pos])
              push_cast; linarith only [h1, hd_pos]
            rw [Finset.sum_congr rfl hrew, sum_ovLen_unit_telescopes hAB' h0' h1']
            dsimp [L1]; ring
          let q1 : ℕ := ⌊L1⌋.toNat
          have hq1_eq : (q1 : ℝ) = (⌊L1⌋ : ℝ) := by
            have hnn : 0 ≤ ⌊L1⌋ := Int.floor_nonneg.mpr hL1_pos.le
            have : (q1 : ℤ) = ⌊L1⌋ := Int.toNat_of_nonneg hnn
            exact_mod_cast this
          have hq1_le : (b : ℝ) * d1M m + (q1 : ℝ) ≤ (b : ℝ) * (1 - d1M m) := by
            rw [hq1_eq]
            have := Int.floor_le L1
            dsimp [L1] at this
            linarith
          have hq1_ge_half : L1 / 2 ≤ (q1 : ℝ) := by
            have h1z : (1 : ℤ) ≤ ⌊L1⌋ := Int.le_floor.mpr (by exact_mod_cast hL1_ge1)
            have h1r : (1 : ℝ) ≤ (q1 : ℝ) := by rw [hq1_eq]; exact_mod_cast h1z
            have hlt : L1 < (q1 : ℝ) + 1 := by rw [hq1_eq]; exact Int.lt_floor_add_one L1
            linarith
          have hpiece2_symm : ∑ k ∈ Finset.Icc (-(2 : ℤ) + 1) ((b : ℤ) - 1),
              ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                ((k : ℝ) + ((2 : ℝ) * d + 1)) ((k : ℝ) + (2 : ℝ) * (1 - d)) =
              ∑ j ∈ Finset.Icc (-(b : ℤ) + 1) (1 : ℤ),
                ovLen ((2 : ℝ) * d + 1) ((2 : ℝ) * (1 - d))
                  ((j : ℝ) + (b : ℝ) * d1M m) ((j : ℝ) + (b : ℝ) * (1 - d1M m)) := by
            refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
            · intro k1 _ k2 _ h; omega
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; exact ⟨-j, ⟨by omega, by omega⟩, by omega⟩
            · intro k _; simpa only [Int.cast_neg] using ovLen_symm_shift _ _ _ _ k
          have hpiece2 : (5 / 18 : ℝ) * L1 ≤
              ∑ k ∈ Finset.Icc (-(2 : ℤ) + 1) ((b : ℤ) - 1),
                ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                  ((k : ℝ) + (2 : ℝ) * d + 1) ((k : ℝ) + (2 : ℝ) * (1 - d)) := by
            have hassoc : ∀ k : ℤ, (k : ℝ) + (2 : ℝ) * d + 1 = (k : ℝ) + ((2 : ℝ) * d + 1) :=
              fun _ => by ring
            simp_rw [hassoc]
            rw [hpiece2_symm]
            have hge := sum_ovLen_multi_unit_ge
              (A := (2 : ℝ) * d + 1) (B := (2 : ℝ) * (1 - d))
              (C := (b : ℝ) * d1M m) (D := (b : ℝ) * (1 - d1M m))
              (klo := -(b : ℤ) + 1) (khi := 1) q1
              (by linarith) hq1_le (by push_cast; nlinarith) (by push_cast; nlinarith)
            calc
              (5 / 18 : ℝ) * L1 = (L1 / 2) * (5 / 9 : ℝ) := by ring
              _ ≤ (q1 : ℝ) * ((2 : ℝ) * (1 - d) - ((2 : ℝ) * d + 1)) :=
                  mul_le_mul hq1_ge_half (by linarith) (by norm_num) (by linarith)
              _ ≤ _ := hge
          have hprod_le : (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * ((2 : ℝ) * (b : ℝ)) ≤
              ∑ x ∈ Finset.Icc (-(2 : ℤ) + 1) ((b : ℤ) - 1),
                ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                  ((x : ℝ) + (2 : ℝ) * d) ((x : ℝ) + (2 : ℝ) * d + 1) +
              ∑ x ∈ Finset.Icc (-(2 : ℤ) + 1) ((b : ℤ) - 1),
                ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                  ((x : ℝ) + (2 : ℝ) * d + 1) ((x : ℝ) + (2 : ℝ) * (1 - d)) := by
            calc
              (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * ((2 : ℝ) * (b : ℝ))
                  = (1 + 1 / (3 * (m : ℝ))) * L1 := by dsimp [L1]; ring
              _ ≤ (23 / 18 : ℝ) * L1 := by
                  have h13 : 1 / (3 * (m : ℝ)) ≤ 1 / 12 := one_div_le_one_div_of_le (by positivity) (by linarith only [hm_r])
                  nlinarith only [hL1_pos, h13]
              _ ≤ _ := by rw [hpiece1]; linarith only [hpiece2, hL1_pos]
          calc
            (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m)
                = (1 / (2 * (b : ℝ))) *
                    ((1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * (2 * (b : ℝ))) := by
                  field_simp [hb_r.ne']
            _ ≤ _ :=
              mul_le_mul_of_nonneg_left hprod_le
                (div_nonneg zero_le_one (by positivity) : (0 : ℝ) ≤ 1 / ((2 : ℝ) * (b : ℝ)))
        · -- a = 2, b = 2 r + 1 ≥ 3 odd, L1 < 1: terms k = r - 1 and k = r give L1 + min(L1, 1 - 4 d) ≥ (3/2) L1
          push Not at hL1_ge1
          let r : ℕ := b / 2
          have hb_eq : b = 2 * r + 1 := by omega
          have hr1 : 1 ≤ r := by omega
          have hr1_mem : ((r : ℤ) - 1) ∈ Finset.Icc (-(2 : ℤ) + 1) ((b : ℤ) - 1) := by
            simp only [Finset.mem_Icc]; omega
          have hr_mem : (r : ℤ) ∈ Finset.Icc (-(2 : ℤ) + 1) ((b : ℤ) - 1) := by
            simp only [Finset.mem_Icc]; omega
          have hpair_sub : ({(r : ℤ) - 1, (r : ℤ)} : Finset ℤ) ⊆
              Finset.Icc (-(2 : ℤ) + 1) ((b : ℤ) - 1) := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact hr1_mem
            · exact hr_mem
          have hb_r_eq : (b : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hb_eq
          have hA_eq : (b : ℝ) * d1M m = (r : ℝ) + 1 / 2 - L1 / 2 := by
            dsimp [L1]; rw [hb_r_eq]; ring
          have hB_eq : (b : ℝ) * (1 - d1M m) = (r : ℝ) + 1 / 2 + L1 / 2 := by
            dsimp [L1]; rw [hb_r_eq]; ring
          have hterm1 : ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
              ((((r : ℤ) - 1 : ℤ) : ℝ) + (2 : ℝ) * d)
              ((((r : ℤ) - 1 : ℤ) : ℝ) + (2 : ℝ) * (1 - d)) =
              min (L1 / 2) (1 / 2 - 2 * d) + L1 / 2 := by
            dsimp [ovLen]
            push_cast
            have hmax1 : max ((r : ℝ) + 1 / 2 - L1 / 2) ((r : ℝ) - 1 + 2 * d) =
                (r : ℝ) + 1 / 2 - L1 / 2 := max_eq_left (by linarith only [hL1_ge1, hd_le9])
            rw [hA_eq, hB_eq, hmax1]
            by_cases hcmp : L1 / 2 ≤ 1 / 2 - 2 * d
            · rw [min_eq_left (by linarith only [hL1_pos, hd_le9, hcmp]), min_eq_left hcmp, max_eq_right (by linarith only [hL1_pos, hcmp])]
              ring
            · push Not at hcmp
              rw [min_eq_right (by linarith only [hL1_pos, hd_le9, hcmp]), min_eq_right hcmp.le, max_eq_right (by linarith only [hL1_pos, hd_le9])]
              ring
          have hterm2 : ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
              (((r : ℤ) : ℝ) + (2 : ℝ) * d) (((r : ℤ) : ℝ) + (2 : ℝ) * (1 - d)) =
              L1 / 2 + min (L1 / 2) (1 / 2 - 2 * d) := by
            dsimp [ovLen]
            push_cast
            rw [hA_eq, hB_eq, min_eq_left (by linarith only [hL1_ge1, hd_le9])]
            by_cases hcmp : L1 / 2 ≤ 1 / 2 - 2 * d
            · have hmax2 : max ((r : ℝ) + 1 / 2 - L1 / 2) ((r : ℝ) + 2 * d) =
                  (r : ℝ) + 1 / 2 - L1 / 2 := max_eq_left (by linarith only [hL1_pos, hd_le9, hcmp])
              rw [hmax2, min_eq_left hcmp, max_eq_right (by linarith only [hL1_pos, hcmp])]
              ring
            · push Not at hcmp
              have hmax2 : max ((r : ℝ) + 1 / 2 - L1 / 2) ((r : ℝ) + 2 * d) =
                  (r : ℝ) + 2 * d := max_eq_right (by linarith only [hL1_pos, hd_le9, hcmp])
              rw [hmax2, min_eq_right hcmp.le, max_eq_right (by linarith only [hL1_pos, hd_le9])]
              ring
          have hmin_ge : (1 / 4 : ℝ) * L1 ≤ min (L1 / 2) (1 / 2 - 2 * d) :=
            le_min (by linarith only [hL1_pos]) (by linarith only [hL1_ge1, hd_le9])
          have htwo : (3 / 2 : ℝ) * L1 ≤
              ∑ k ∈ Finset.Icc (-(2 : ℤ) + 1) ((b : ℤ) - 1),
                ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                  ((k : ℝ) + (2 : ℝ) * d) ((k : ℝ) + (2 : ℝ) * (1 - d)) := by
            have hne_pair : ((r : ℤ) - 1) ≠ (r : ℤ) := by omega
            have hsub_sum := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun k : ℤ => ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                ((k : ℝ) + (2 : ℝ) * d) ((k : ℝ) + (2 : ℝ) * (1 - d)))
              hpair_sub (fun _ _ _ => ovLen_nonneg _ _ _ _)
            rw [Finset.sum_pair hne_pair, hterm1, hterm2] at hsub_sum
            linarith
          have hprod_le : (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * ((2 : ℝ) * (b : ℝ)) ≤
              ∑ k ∈ Finset.Icc (-(2 : ℤ) + 1) ((b : ℤ) - 1),
                ovLen ((b : ℝ) * d1M m) ((b : ℝ) * (1 - d1M m))
                  ((k : ℝ) + (2 : ℝ) * d) ((k : ℝ) + (2 : ℝ) * (1 - d)) := by
            calc
              (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * ((2 : ℝ) * (b : ℝ))
                  = (1 + 1 / (3 * (m : ℝ))) * L1 := by dsimp [L1]; ring
              _ ≤ (3 / 2 : ℝ) * L1 := by
                  have h13 : 1 / (3 * (m : ℝ)) ≤ 1 / 12 :=
                    one_div_le_one_div_of_le (by positivity) (by linarith only [hm_r])
                  nlinarith only [hL1_pos, h13]
              _ ≤ _ := htwo
          have hcast2 : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
          have hcast2z : ((2 : ℕ) : ℤ) = (2 : ℤ) := by norm_num
          simp only [hcast2, hcast2z]
          calc
            (1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m)
                = (1 / (2 * (b : ℝ))) *
                    ((1 / 2 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) * (2 * (b : ℝ))) := by
                  field_simp [hb_r.ne']
            _ ≤ _ :=
              mul_le_mul_of_nonneg_left hprod_le
                (div_nonneg zero_le_one (by positivity) : (0 : ℝ) ≤ 1 / ((2 : ℝ) * (b : ℝ)))

set_option maxHeartbeats 800000 in
private lemma subinterval_conv_ge_eta {m a b : ℕ} {d_two d_other : ℝ}
    (hm : 4 ≤ m)
    (hpair : (d_two = d2M m ∧ d_other = d3M m) ∨ (d_two = d3M m ∧ d_other = d2M m))
    (ha : 0 < a) (hb : 0 < b) (hab_ne : a ≠ b) (_hcop : Nat.Coprime a b)
    (hnot12 : ¬ (a = 1 ∧ b = 2)) :
    let u_lo : ℝ := 1 / 2 + d_two / 2
    let u_hi : ℝ := 1 / 2 + deltaM m
    etaM m ≤
      (1 / ((a : ℝ) * (b : ℝ))) *
        ∑ k ∈ Finset.Icc (-(a : ℤ) + 1) ((b : ℤ) - 1),
          ovLen ((b : ℝ) * u_lo) ((b : ℝ) * u_hi)
            ((k : ℝ) + (a : ℝ) * d_other) ((k : ℝ) + (a : ℝ) * (1 - d_other)) := by
  intro u_lo u_hi
  rcases staircase_param_bounds hm with
    ⟨heta_pos, heta_hi, hdelta_pos, hdelta_hi, _, _, hd2_pos, hd2_hi, hd3_pos, hd3_hi, h19⟩
  have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hab_r : (0 : ℝ) < (a : ℝ) * (b : ℝ) := by positivity
  have hdtwo_bounds : 0 < d_two ∧ d_two ≤ 1 / (2 * (m : ℝ) + 1) := by
    rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact ⟨hd2_pos, hd2_hi⟩
    · exact ⟨hd3_pos, hd3_hi⟩
  have hdother_bounds : 0 < d_other ∧ d_other ≤ 1 / (2 * (m : ℝ) + 1) := by
    rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨hd3_pos, hd3_hi⟩
    · exact ⟨hd2_pos, hd2_hi⟩
  have hdother_le9 : d_other ≤ 1 / 9 := le_trans hdother_bounds.2 h19
  let W0 : ℝ := u_hi - u_lo
  have hW0_eq : W0 = 1 / (4 * (m : ℝ)) + etaM m - d_two / 2 := by
    dsimp [W0, u_hi, u_lo, deltaM]; ring
  have hW0_ge : 1 / (9 * (m : ℝ) ^ 2) + etaM m ≤ W0 := by
    rw [hW0_eq]
    have hdiff : 1 / (9 * (m : ℝ) ^ 2) ≤ 1 / (4 * (m : ℝ)) - 1 / (2 * (2 * (m : ℝ) + 1)) := by
      rw [← sub_nonneg]
      have hrew : (1 / (4 * (m : ℝ)) - 1 / (2 * (2 * (m : ℝ) + 1))) - 1 / (9 * (m : ℝ) ^ 2) =
          ((m : ℝ) - 4) / (36 * (m : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) := by
        field_simp [hm_pos.ne', h2m1_pos.ne']
        ring
      rw [hrew]
      exact div_nonneg (by linarith) (by positivity)
    have hdt2 : d_two / 2 ≤ 1 / (2 * (2 * (m : ℝ) + 1)) := by
      rw [show (1 : ℝ) / (2 * (2 * (m : ℝ) + 1)) = (1 / (2 * (m : ℝ) + 1)) / 2 by field_simp]
      linarith [hdtwo_bounds.2]
    linarith only [hW0_eq, hdiff, hdt2]
  have heta_le_W0 : 4 * etaM m ≤ W0 := by
    have : 3 * etaM m ≤ 1 / (9 * (m : ℝ) ^ 2) := by
      dsimp [etaM]
      rw [← sub_nonneg]
      have hrew : 1 / (9 * (m : ℝ) ^ 2) - 3 * (1 / (256 * (m : ℝ) ^ 3)) =
          (256 * (m : ℝ) - 27) / (2304 * (m : ℝ) ^ 3) := by
        field_simp [hm_pos.ne']
        ring
      rw [hrew]
      exact div_nonneg (by linarith) (by positivity)
    linarith
  have hu_lo_pos : 0 < u_lo := by dsimp [u_lo]; linarith [hdtwo_bounds.1]
  have hu_hi_lt1 : u_hi < 1 := by dsimp [u_hi]; linarith
  by_cases ha2 : 2 ≤ a
  · let q : ℕ := (7 * a) / 9
    have hq_le : (a : ℝ) * d_other + (q : ℝ) ≤ (a : ℝ) * (1 - d_other) := by
      have hdiv : 9 * q ≤ 7 * a := Nat.mul_div_le (7 * a) 9
      have hdiv_r : (9 : ℝ) * (q : ℝ) ≤ (7 : ℝ) * (a : ℝ) := by exact_mod_cast hdiv
      nlinarith
    have hq_ge : (a : ℝ) ≤ 2 * (q : ℝ) := by
      exact_mod_cast nat_seven_mul_div_nine_ge_half ha2
    have hsum_ge := sum_ovLen_multi_unit_ge
      (A := (b : ℝ) * u_lo) (B := (b : ℝ) * u_hi)
      (C := (a : ℝ) * d_other) (D := (a : ℝ) * (1 - d_other))
      (klo := -(a : ℤ) + 1) (khi := (b : ℤ) - 1) q
      (by nlinarith) hq_le (by push_cast; nlinarith) (by push_cast; nlinarith)
    have h1 : etaM m * ((a : ℝ) * (b : ℝ)) ≤ (q : ℝ) * ((b : ℝ) * u_hi - (b : ℝ) * u_lo) := by
      have hW_half : etaM m ≤ (1 / 2 : ℝ) * W0 := by linarith
      calc
        etaM m * ((a : ℝ) * (b : ℝ))
            ≤ ((1 / 2 : ℝ) * W0) * ((a : ℝ) * (b : ℝ)) :=
              mul_le_mul_of_nonneg_right hW_half hab_r.le
        _ = ((a : ℝ) / 2) * ((b : ℝ) * W0) := by ring
        _ ≤ (q : ℝ) * ((b : ℝ) * W0) :=
              mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hb_r.le (by linarith))
        _ = (q : ℝ) * ((b : ℝ) * u_hi - (b : ℝ) * u_lo) := by dsimp [W0]; ring
    calc
      etaM m = (1 / ((a : ℝ) * (b : ℝ))) * (etaM m * ((a : ℝ) * (b : ℝ))) := by
        field_simp [ha_r.ne', hb_r.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans h1 hsum_ge) (by positivity)
  · -- a = 1, so b ≥ 3
    have ha1 : a = 1 := by omega
    subst ha1
    have hb3 : 3 ≤ b := by omega
    have hBW_eq : (b : ℝ) * u_hi - (b : ℝ) * u_lo = (b : ℝ) * W0 := by dsimp [W0]; ring
    suffices hsum_b : etaM m * (b : ℝ) ≤
        ∑ k ∈ Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1),
          ovLen ((b : ℝ) * u_lo) ((b : ℝ) * u_hi)
            ((k : ℝ) + ((1 : ℕ) : ℝ) * d_other) ((k : ℝ) + ((1 : ℕ) : ℝ) * (1 - d_other)) by
      push_cast at hsum_b ⊢
      calc
        etaM m = (1 / (1 * (b : ℝ))) * (etaM m * (b : ℝ)) := by field_simp [hb_r.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_b (by positivity)
    by_cases hBW79 : 7 / 9 ≤ (b : ℝ) * W0
    · have hge := sum_ovLen_a1_large_width_ge (b := b)
        (A := (b : ℝ) * u_lo) (B := (b : ℝ) * u_hi) (d := d_other)
        hb (by positivity) (by nlinarith) (by nlinarith) hdother_bounds.1 hdother_le9
        (by linarith)
      rw [hBW_eq] at hge
      have h1_mul : ∀ k : ℤ, (k : ℝ) + (1 : ℝ) * d_other = (k : ℝ) + d_other := fun _ => by ring
      have h2_mul : ∀ k : ℤ, (k : ℝ) + (1 : ℝ) * (1 - d_other) = (k : ℝ) + 1 - d_other :=
        fun _ => by ring
      push_cast; simp_rw [h1_mul, h2_mul]
      split_ifs at hge with hlt1
      · -- (b : ℝ) * W0 < 1 implies b < 9 m^2, so b * etaM m < 9 / (64 m) < 1 / 3
        have hb_lt : (b : ℝ) < 9 * (m : ℝ) ^ 2 := by
          have : (b : ℝ) * (1 / (9 * (m : ℝ) ^ 2)) < 1 := by
            have h1 : (b : ℝ) * (1 / (9 * (m : ℝ) ^ 2)) ≤ (b : ℝ) * W0 :=
              mul_le_mul_of_nonneg_left (by linarith) hb_r.le
            linarith
          have h9pos : (0 : ℝ) < 9 * (m : ℝ) ^ 2 := by positivity
          exact (div_lt_one h9pos).mp (by simpa [div_eq_mul_inv] using this)
        have hbeta : etaM m * (b : ℝ) ≤ 1 / 3 := by
          dsimp [etaM]
          have h1 : (1 / (256 * (m : ℝ) ^ 3)) * (b : ℝ) ≤
              (1 / (256 * (m : ℝ) ^ 3)) * (9 * (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hb_lt.le (by positivity)
          have h2 : (1 / (256 * (m : ℝ) ^ 3)) * (9 * (m : ℝ) ^ 2) = 9 / (256 * (m : ℝ)) := by
            field_simp [hm_pos.ne']
          have h3 : 9 / (256 * (m : ℝ)) ≤ 1 / 3 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          linarith
        exact le_trans hbeta hge
      · have hbeta : etaM m * (b : ℝ) ≤ (5 / 9 : ℝ) * ((b : ℝ) * W0) := by
          have : etaM m ≤ (5 / 9 : ℝ) * W0 := by linarith
          calc
            etaM m * (b : ℝ) ≤ ((5 / 9 : ℝ) * W0) * (b : ℝ) :=
              mul_le_mul_of_nonneg_right this hb_r.le
            _ = (5 / 9 : ℝ) * ((b : ℝ) * W0) := by ring

        exact le_trans hbeta hge
    · push Not at hBW79
      by_cases hmid : 2 * d_other ≤ (b : ℝ) * (W0 - etaM m)
      · have hge := sum_ovLen_a1_ge_sub_two_d (b := b)
          (A := (b : ℝ) * u_lo) (B := (b : ℝ) * u_hi) (d := d_other)
          hb (by positivity) (mul_le_mul_of_nonneg_left (by linarith only [heta_le_W0, heta_pos, hW0_eq]) hb_r.le) (by simpa using mul_lt_mul_of_pos_left hu_hi_lt1 hb_r) hdother_bounds.1 (by linarith only [hdother_le9])
          (by rw [hBW_eq]; linarith only [hBW79, hdother_le9])
        rw [hBW_eq] at hge
        have h0_eq : (-(1 : ℤ) + 1) = 0 := by ring
        rw [h0_eq]
        simp only [Nat.cast_one, one_mul, add_sub_assoc] at hge ⊢
        exact le_trans (by linarith) hge
      · -- Small b: (b : ℝ) * (W0 - etaM m) < 2 * d_other
        push Not at hmid
        -- First establish b < 3 * m (and in Case 2, b < 8 ≤ 2 * m)!
        have hW0_sub_eta : W0 - etaM m = 1 / (4 * (m : ℝ)) - d_two / 2 := by
          rw [hW0_eq]; ring
        have hb_lt_3m : (b : ℝ) < 3 * (m : ℝ) := by
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · -- Case 2: W0 - eta = 1 / (8 m), 2 * d3 ≤ 2 / (2 m + 1) < 1 / m, so b < 8 < 3 m
            have hW2 : W0 - etaM m = 1 / (8 * (m : ℝ)) := by
              rw [hW0_sub_eta]; dsimp [d2M]; ring
            rw [hW2] at hmid
            have h2d3 : 2 * d3M m < 1 / (m : ℝ) := by
              have : 1 / (2 * (m : ℝ) + 1) < 1 / (2 * (m : ℝ)) :=
                one_div_lt_one_div_of_lt (by positivity) (by linarith)
              have h2m : 2 * (1 / (2 * (m : ℝ))) = 1 / (m : ℝ) := by ring
              linarith [hd3_hi, this, h2m]
            have : (b : ℝ) * (1 / (8 * (m : ℝ))) < 1 / (m : ℝ) := lt_trans hmid h2d3
            have hmul := mul_lt_mul_of_pos_right this (show (0 : ℝ) < 8 * (m : ℝ) by positivity)
            have hL : (b : ℝ) * (1 / (8 * (m : ℝ))) * (8 * (m : ℝ)) = (b : ℝ) := by
              field_simp [hm_pos.ne']
            have hR : (1 / (m : ℝ)) * (8 * (m : ℝ)) = 8 := by field_simp [hm_pos.ne']
            rw [hL, hR] at hmul
            linarith
          · -- Case 3: W0 - eta = 13 / (32 m (2 m + 1)), 2 * d2 = 1 / (2 m), so 13 b < 16 (2 m + 1) ≤ 39 m
            have hW3 : W0 - etaM m = 13 / (32 * (m : ℝ) * (2 * (m : ℝ) + 1)) := by
              rw [hW0_sub_eta]; dsimp [d3M]
              field_simp [hm_pos.ne', h2m1_pos.ne']
              ring
            rw [hW3] at hmid
            dsimp [d2M] at hmid
            have hden_pos : (0 : ℝ) < 32 * (m : ℝ) * (2 * (m : ℝ) + 1) := by positivity
            have hmul := mul_lt_mul_of_pos_right hmid hden_pos
            have hL : (b : ℝ) * (13 / (32 * (m : ℝ) * (2 * (m : ℝ) + 1))) *
                (32 * (m : ℝ) * (2 * (m : ℝ) + 1)) = 13 * (b : ℝ) := by
              field_simp [hm_pos.ne', h2m1_pos.ne']
            have hR : (2 * (1 / (4 * (m : ℝ)))) * (32 * (m : ℝ) * (2 * (m : ℝ) + 1)) =
                16 * (2 * (m : ℝ) + 1) := by
              field_simp [hm_pos.ne']
              ring
            rw [hL, hR] at hmul
            linarith
        have hb_eta_small : (b : ℝ) * etaM m < 3 / 1024 := by
          dsimp [etaM]
          have h1 : (b : ℝ) * (1 / (256 * (m : ℝ) ^ 3)) <
              (3 * (m : ℝ)) * (1 / (256 * (m : ℝ) ^ 3)) :=
            mul_lt_mul_of_pos_right hb_lt_3m (by positivity)
          have h2 : (3 * (m : ℝ)) * (1 / (256 * (m : ℝ) ^ 3)) = 3 / (256 * (m : ℝ) ^ 2) := by
            field_simp [hm_pos.ne']
          have h3 : 3 / (256 * (m : ℝ) ^ 2) ≤ 3 / 1024 := by
            have hm4_sq : (16 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_r]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith only [hm4_sq]
          linarith only [h1, h2, h3]
        by_cases hev : b % 2 = 0
        · -- Subcase S1: b = 2 r ≥ 4 even, k = r
          let r : ℕ := b / 2
          have hb_eq : b = 2 * r := by omega
          have hr2 : 2 ≤ r := by omega
          have hr_mem : (r : ℤ) ∈ Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1) := by
            simp only [Finset.mem_Icc]; omega
          have hb_r_eq : (b : ℝ) = 2 * (r : ℝ) := by exact_mod_cast hb_eq
          have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          have hr_lt : (r : ℝ) < (3 / 2 : ℝ) * (m : ℝ) := by linarith only [hb_lt_3m, hb_r_eq]
          have hsingle : etaM m * (b : ℝ) ≤
              ovLen ((b : ℝ) * u_lo) ((b : ℝ) * u_hi)
                (((r : ℤ) : ℝ) + (1 : ℝ) * d_other) (((r : ℤ) : ℝ) + (1 : ℝ) * (1 - d_other)) := by
            dsimp [ovLen]
            apply le_trans _ (le_max_right 0 _)
            push_cast
            have hA_eq : (b : ℝ) * u_lo = (r : ℝ) + (r : ℝ) * d_two := by
              dsimp [u_lo]; rw [hb_r_eq]; ring
            have hB_eq : (b : ℝ) * u_hi = (r : ℝ) + (r : ℝ) / (2 * (m : ℝ)) + (b : ℝ) * etaM m := by
              dsimp [u_hi, deltaM]; rw [hb_r_eq]; field_simp [hm_pos.ne']; ring
            have heta1_le_W0 : etaM m ≤ W0 := by linarith only [heta_le_W0, heta_pos]
            have h_eta_b : etaM m * (b : ℝ) = (b : ℝ) * etaM m := mul_comm _ _
            have h1 : etaM m * (b : ℝ) ≤ (b : ℝ) * u_hi - (b : ℝ) * u_lo := by
              rw [hBW_eq, h_eta_b]
              exact mul_le_mul_of_nonneg_left heta1_le_W0 hb_r.le
            have h2 : etaM m * (b : ℝ) ≤ (b : ℝ) * u_hi - ((r : ℝ) + 1 * d_other) := by
              rw [hB_eq]
              have hr_div : 1 / (m : ℝ) ≤ (r : ℝ) / (2 * (m : ℝ)) := by
                rw [div_le_div_iff₀ hm_pos (by positivity)]
                nlinarith only [hr_ge2, hm_pos]
              have hdo_le : d_other ≤ 1 / (m : ℝ) :=
                le_trans hdother_bounds.2 (one_div_le_one_div_of_le hm_pos (by linarith only [hm_pos]))
              linarith only [hr_div, hdo_le, hb_eta_small, h_eta_b]
            have h3 : etaM m * (b : ℝ) ≤ ((r : ℝ) + 1 * (1 - d_other)) - (b : ℝ) * u_lo := by
              rw [hA_eq]
              have hrd : (r : ℝ) * d_two ≤ 3 / 4 := by
                have hd_half : d_two ≤ 1 / (2 * (m : ℝ)) :=
                  le_trans hdtwo_bounds.2 (one_div_le_one_div_of_le (by positivity) (by linarith only [hm_pos]))
                calc
                  (r : ℝ) * d_two ≤ ((3 / 2 : ℝ) * (m : ℝ)) * (1 / (2 * (m : ℝ))) :=
                    mul_le_mul hr_lt.le hd_half hdtwo_bounds.1.le (by positivity)
                  _ = 3 / 4 := by field_simp [hm_pos.ne']; ring
              linarith only [hrd, hdother_le9, hb_eta_small, h_eta_b]
            have h4 : etaM m * (b : ℝ) ≤
                ((r : ℝ) + 1 * (1 - d_other)) - ((r : ℝ) + 1 * d_other) := by
              linarith only [hdother_le9, hb_eta_small, h_eta_b]
            apply le_sub_iff_add_le.mpr
            apply le_min
            · rw [add_comm, ← le_sub_iff_add_le]
              exact max_le (by linarith only [h1]) (by linarith only [h2])
            · rw [add_comm, ← le_sub_iff_add_le]
              exact max_le (by linarith only [h3]) (by linarith only [h4])
          simpa only [Nat.cast_one] using le_trans hsingle (Finset.single_le_sum (f := fun k : ℤ => ovLen ((b : ℝ) * u_lo) ((b : ℝ) * u_hi) ((k : ℝ) + (1 : ℝ) * d_other) ((k : ℝ) + (1 : ℝ) * (1 - d_other))) (fun _ _ => ovLen_nonneg _ _ _ _) hr_mem)
        · -- b = 2 r + 1 ≥ 3 odd
          let r : ℕ := b / 2
          have hb_eq : b = 2 * r + 1 := by omega
          have hr1 : 1 ≤ r := by omega
          have hb_r_eq : (b : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast hb_eq
          by_cases hble2m : b ≤ 2 * m
          · -- Subcase S2: b ≤ 2 m - 1 odd, k = r
            have hble_odd : b ≤ 2 * m - 1 := by omega
            have hble_r : (b : ℝ) ≤ 2 * (m : ℝ) - 1 := by
              have : (b : ℤ) ≤ 2 * (m : ℤ) - 1 := by omega
              exact_mod_cast this
            have hr_mem : (r : ℤ) ∈ Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1) := by
              simp only [Finset.mem_Icc]; omega
            have hsingle : etaM m * (b : ℝ) ≤
                ovLen ((b : ℝ) * u_lo) ((b : ℝ) * u_hi)
                  (((r : ℤ) : ℝ) + (1 : ℝ) * d_other) (((r : ℤ) : ℝ) + (1 : ℝ) * (1 - d_other)) := by
              dsimp [ovLen]
              apply le_trans _ (le_max_right 0 _)
              push_cast
              have hA_eq : (b : ℝ) * u_lo = (r : ℝ) + 1 / 2 + (b : ℝ) * d_two / 2 := by
                dsimp [u_lo]; rw [hb_r_eq]; ring
              have hB_eq : (b : ℝ) * u_hi = (r : ℝ) + 1 / 2 + (b : ℝ) / (4 * (m : ℝ)) + (b : ℝ) * etaM m := by
                dsimp [u_hi, deltaM]; rw [hb_r_eq]; ring
              have h2 : etaM m * (b : ℝ) ≤ (b : ℝ) * u_hi - ((r : ℝ) + 1 * d_other) := by
                rw [hB_eq]
                have : (0 : ℝ) ≤ (b : ℝ) / (4 * (m : ℝ)) := by positivity
                linarith
              have h3 : etaM m * (b : ℝ) ≤ ((r : ℝ) + 1 * (1 - d_other)) - (b : ℝ) * u_lo := by
                rw [hA_eq]
                -- Need: etaM m * b ≤ 1/2 - d_other - b * d_two / 2!
                rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · -- Case 2: b < 8 so b ≤ 7!
                  have hW2 : W0 - etaM m = 1 / (8 * (m : ℝ)) := by
                    rw [hW0_sub_eta]; dsimp [d2M]; ring
                  rw [hW2] at hmid
                  have h2d3 : 2 * d3M m < 1 / (m : ℝ) := by
                    have : 1 / (2 * (m : ℝ) + 1) < 1 / (2 * (m : ℝ)) :=
                      one_div_lt_one_div_of_lt (by positivity) (by linarith only [hm_pos])
                    have h2m : 2 * (1 / (2 * (m : ℝ))) = 1 / (m : ℝ) := by ring
                    linarith [hd3_hi, this, h2m]
                  have hblt8 : (b : ℝ) < 8 := by
                    have hlt : (b : ℝ) * (1 / (8 * (m : ℝ))) < 1 / (m : ℝ) := lt_trans hmid h2d3
                    have hmul := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < 8 * (m : ℝ) by positivity)
                    have hL : (b : ℝ) * (1 / (8 * (m : ℝ))) * (8 * (m : ℝ)) = (b : ℝ) := by
                      field_simp [hm_pos.ne']
                    have hR : (1 / (m : ℝ)) * (8 * (m : ℝ)) = 8 := by field_simp [hm_pos.ne']
                    rwa [hL, hR] at hmul
                  have hb7 : (b : ℝ) ≤ 7 := by
                    have : b ≤ 7 := by
                      have : b < 8 := by exact_mod_cast hblt8
                      omega
                    exact_mod_cast this
                  have hbd2 : (b : ℝ) * d2M m / 2 ≤ 7 / 32 := by
                    dsimp [d2M]
                    have : 1 / (4 * (m : ℝ)) ≤ 1 / 16 :=
                      one_div_le_one_div_of_le (by positivity) (by linarith)
                    nlinarith
                  linarith
                · -- Case 3: b ≤ 2 m - 1, d_two = d3M m, d_other = d2M m
                  have hstep : (b : ℝ) * d3M m / 2 ≤ (2 * (m : ℝ) - 1) * d3M m / 2 := by
                    nlinarith [hd3_pos]
                  have hexact : 1 / 2 - d2M m - (2 * (m : ℝ) - 1) * d3M m / 2 =
                      (13 * (2 * (m : ℝ) - 1)) / (32 * (m : ℝ) * (2 * (m : ℝ) + 1)) := by
                    dsimp [d2M, d3M]
                    field_simp [hm_pos.ne', h2m1_pos.ne']
                    ring
                  have hlow : etaM m * (2 * (m : ℝ) - 1) ≤
                      (13 * (2 * (m : ℝ) - 1)) / (32 * (m : ℝ) * (2 * (m : ℝ) + 1)) := by
                    dsimp [etaM]
                    rw [← sub_nonneg]
                    have hrew : (13 * (2 * (m : ℝ) - 1)) / (32 * (m : ℝ) * (2 * (m : ℝ) + 1)) -
                        (1 / (256 * (m : ℝ) ^ 3)) * (2 * (m : ℝ) - 1) =
                        ((2 * (m : ℝ) - 1) * (104 * (m : ℝ) ^ 2 - 2 * (m : ℝ) - 1)) /
                          (256 * (m : ℝ) ^ 3 * (2 * (m : ℝ) + 1)) := by
                      field_simp [hm_pos.ne', h2m1_pos.ne']
                      ring
                    rw [hrew]
                    exact div_nonneg (by nlinarith only [hm_r]) (by positivity)
                  have hbeta_le : etaM m * (b : ℝ) ≤ etaM m * (2 * (m : ℝ) - 1) :=
                    mul_le_mul_of_nonneg_left hble_r heta_pos.le
                  linarith
              have h4 : etaM m * (b : ℝ) ≤
                  ((r : ℝ) + 1 * (1 - d_other)) - ((r : ℝ) + 1 * d_other) := by
                linarith
              have h1 : etaM m * (b : ℝ) ≤ (b : ℝ) * u_hi - (b : ℝ) * u_lo := by
                rw [hBW_eq, mul_comm (etaM m) (b : ℝ)]
                exact mul_le_mul_of_nonneg_left (by linarith only [heta_le_W0, heta_pos]) hb_r.le
              apply le_sub_iff_add_le.mpr
              apply le_min
              · rw [add_comm, ← le_sub_iff_add_le]
                exact max_le (by linarith only [h1]) (by linarith only [h2])
              · rw [add_comm, ← le_sub_iff_add_le]
                exact max_le (by linarith only [h3]) (by linarith only [h4])
            simpa only [Nat.cast_one] using le_trans hsingle (Finset.single_le_sum (f := fun k : ℤ => ovLen ((b : ℝ) * u_lo) ((b : ℝ) * u_hi) ((k : ℝ) + (1 : ℝ) * d_other) ((k : ℝ) + (1 : ℝ) * (1 - d_other))) (fun _ _ => ovLen_nonneg _ _ _ _) hr_mem)
          · -- Subcase S3: 2 m + 1 ≤ b < 3 m odd (only reachable in Case 3), k = r + 1
            have hb_ge_2m1 : 2 * m + 1 ≤ b := by omega
            have hb_ge_r : 2 * (m : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hb_ge_2m1
            have hcase3 : d_two = d3M m ∧ d_other = d2M m := by
              rcases hpair with ⟨h1, h2⟩ | h3
              · exfalso
                rw [h2] at hmid
                have hW2 : W0 - etaM m = 1 / (8 * (m : ℝ)) := by
                  rw [hW0_sub_eta, h1]; dsimp [d2M]; ring
                rw [hW2] at hmid
                have h2d3 : 2 * d3M m < 1 / (m : ℝ) := by
                  have : 1 / (2 * (m : ℝ) + 1) < 1 / (2 * (m : ℝ)) :=
                    one_div_lt_one_div_of_lt (by positivity) (by linarith only [hm_pos])
                  have h2m : 2 * (1 / (2 * (m : ℝ))) = 1 / (m : ℝ) := by ring
                  linarith [hd3_hi, this, h2m]
                have hlt : (b : ℝ) * (1 / (8 * (m : ℝ))) < 1 / (m : ℝ) := lt_trans hmid h2d3
                have hmul := mul_lt_mul_of_pos_right hlt (show (0 : ℝ) < 8 * (m : ℝ) by positivity)
                have hL : (b : ℝ) * (1 / (8 * (m : ℝ))) * (8 * (m : ℝ)) = (b : ℝ) := by
                  field_simp [hm_pos.ne']
                have hR : (1 / (m : ℝ)) * (8 * (m : ℝ)) = 8 := by field_simp [hm_pos.ne']
                rw [hL, hR] at hmul
                linarith
              · exact h3
            rcases hcase3 with ⟨rfl, rfl⟩
            have hr1_mem : ((r : ℤ) + 1) ∈ Finset.Icc (-(1 : ℤ) + 1) ((b : ℤ) - 1) := by
              simp only [Finset.mem_Icc]; omega
            have hsingle : etaM m * (b : ℝ) ≤
                ovLen ((b : ℝ) * u_lo) ((b : ℝ) * u_hi)
                  ((((r : ℤ) + 1 : ℤ) : ℝ) + (1 : ℝ) * d2M m)
                  ((((r : ℤ) + 1 : ℤ) : ℝ) + (1 : ℝ) * (1 - d2M m)) := by
              dsimp [ovLen]
              apply le_trans _ (le_max_right 0 _)
              push_cast
              have hA_eq : (b : ℝ) * u_lo = (r : ℝ) + 1 / 2 + (b : ℝ) * d3M m / 2 := by
                dsimp [u_lo]; rw [hb_r_eq]; ring
              have hB_eq : (b : ℝ) * u_hi = (r : ℝ) + 1 / 2 + (b : ℝ) / (4 * (m : ℝ)) + (b : ℝ) * etaM m := by
                dsimp [u_hi, deltaM]; rw [hb_r_eq]; ring
              have h2 : etaM m * (b : ℝ) ≤ (b : ℝ) * u_hi - (((r : ℝ) + 1) + 1 * d2M m) := by
                rw [hB_eq]; dsimp [d2M]
                have : 1 / 2 ≤ ((b : ℝ) - 1) / (4 * (m : ℝ)) := by
                  rw [div_le_div_iff₀ (by positivity) (by positivity)]
                  linarith
                have hrew : (r : ℝ) + 1 / 2 + (b : ℝ) / (4 * (m : ℝ)) + (b : ℝ) * etaM m -
                    (((r : ℝ) + 1) + 1 * (1 / (4 * (m : ℝ)))) =
                    (((b : ℝ) - 1) / (4 * (m : ℝ)) - 1 / 2) + (b : ℝ) * etaM m := by ring
                linarith
              have h3 : etaM m * (b : ℝ) ≤ (((r : ℝ) + 1) + 1 * (1 - d2M m)) - (b : ℝ) * u_lo := by
                rw [hA_eq]
                have hbd3 : (b : ℝ) * d3M m / 2 ≤ 3 / 4 := by
                  have hd3_half : d3M m ≤ 1 / (2 * (m : ℝ)) :=
                    le_trans hd3_hi (one_div_le_one_div_of_le (by positivity) (by linarith))
                  calc
                    (b : ℝ) * d3M m / 2 ≤ ((3 * (m : ℝ)) * (1 / (2 * (m : ℝ)))) / 2 := by
                      nlinarith
                    _ = 3 / 4 := by field_simp [hm_pos.ne']; ring
                have hd2_16 : d2M m ≤ 1 / 16 := by
                  dsimp [d2M]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
                linarith
              have h4 : etaM m * (b : ℝ) ≤
                  (((r : ℝ) + 1) + 1 * (1 - d2M m)) - (((r : ℝ) + 1) + 1 * d2M m) := by
                have hd2_16 : d2M m ≤ 1 / 16 := by
                  dsimp [d2M]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
                linarith
              have h1 : etaM m * (b : ℝ) ≤ (b : ℝ) * u_hi - (b : ℝ) * u_lo := by
                rw [hBW_eq, mul_comm (etaM m) (b : ℝ)]
                exact mul_le_mul_of_nonneg_left (by linarith only [heta_le_W0, heta_pos]) hb_r.le
              apply le_sub_iff_add_le.mpr
              apply le_min
              · rw [add_comm, ← le_sub_iff_add_le]
                exact max_le (by linarith only [h1]) (by linarith only [h2])
              · rw [add_comm, ← le_sub_iff_add_le]
                exact max_le (by linarith only [h3]) (by linarith only [h4])
            simpa only [Nat.cast_one] using le_trans hsingle (Finset.single_le_sum (f := fun k : ℤ => ovLen ((b : ℝ) * u_lo) ((b : ℝ) * u_hi) ((k : ℝ) + (1 : ℝ) * d2M m) ((k : ℝ) + (1 : ℝ) * (1 - d2M m))) (fun _ _ => ovLen_nonneg _ _ _ _) hr1_mem)

/-! ### 3D safe-set measure `≥ η_m` and `k`-runner positive-measure lifting -/

private lemma triple_safe_set_measure_ge_eta {m s0 s1 s2 : ℕ}
    (hm : 4 ≤ m) (hs0 : 0 < s0) (hs1 : 0 < s1) (hs2 : 0 < s2)
    (h01 : s0 ≠ s1) (h02 : s0 ≠ s2) (h12 : s1 ≠ s2) :
    ∃ S3 : Set ℝ, MeasurableSet S3 ∧ S3 ⊆ Set.Ico (0 : ℝ) 1 ∧
      ENNReal.ofReal (etaM m) ≤ volume S3 ∧
      ∀ t ∈ S3,
        d1M m ≤ distInt ((s0 : ℝ) * t) ∧
        d2M m ≤ distInt ((s1 : ℝ) * t) ∧
        d3M m ≤ distInt ((s2 : ℝ) * t) := by
  rcases staircase_param_bounds hm with
    ⟨heta_pos, _, hdelta_pos, hdelta_hi, hd1_pos, hd1_hi, hd2_pos, hd2_hi, hd3_pos, hd3_hi, h19⟩
  have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let g12 : ℕ := Nat.gcd s0 s1
  have hg12_pos : 0 < g12 := Nat.gcd_pos_of_pos_left s1 hs0
  let a12 : ℕ := s0 / g12
  let b12 : ℕ := s1 / g12
  have hs0_12 : g12 * a12 = s0 := Nat.mul_div_cancel' (Nat.gcd_dvd_left s0 s1)
  have hs1_12 : g12 * b12 = s1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right s0 s1)
  have ha12_pos : 0 < a12 := by
    rcases Nat.eq_zero_or_pos a12 with h0 | hp; · rw [h0, mul_zero] at hs0_12; omega
    · exact hp
  have hb12_pos : 0 < b12 := by
    rcases Nat.eq_zero_or_pos b12 with h0 | hp; · rw [h0, mul_zero] at hs1_12; omega
    · exact hp
  have hab12_ne : a12 ≠ b12 := fun h => h01 (by rw [← hs0_12, ← hs1_12, h])
  have hcop12 : Nat.Coprime a12 b12 := Nat.coprime_div_gcd_div_gcd hg12_pos

  let g13 : ℕ := Nat.gcd s0 s2
  have hg13_pos : 0 < g13 := Nat.gcd_pos_of_pos_left s2 hs0
  let a13 : ℕ := s0 / g13
  let b13 : ℕ := s2 / g13
  have hs0_13 : g13 * a13 = s0 := Nat.mul_div_cancel' (Nat.gcd_dvd_left s0 s2)
  have hs2_13 : g13 * b13 = s2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right s0 s2)
  have ha13_pos : 0 < a13 := by
    rcases Nat.eq_zero_or_pos a13 with h0 | hp; · rw [h0, mul_zero] at hs0_13; omega
    · exact hp
  have hb13_pos : 0 < b13 := by
    rcases Nat.eq_zero_or_pos b13 with h0 | hp; · rw [h0, mul_zero] at hs2_13; omega
    · exact hp
  have hab13_ne : a13 ≠ b13 := fun h => h02 (by rw [← hs0_13, ← hs2_13, h])
  have hcop13 : Nat.Coprime a13 b13 := Nat.coprime_div_gcd_div_gcd hg13_pos

  have hdouble_branch : ∀ (u_two u_other : ℕ) (d_two d_other : ℝ),
      0 < u_other → s0 ≠ u_other → u_two ≠ u_other → u_two = 2 * s0 →
      ((d_two = d2M m ∧ d_other = d3M m) ∨ (d_two = d3M m ∧ d_other = d2M m)) →
      ∃ S3 : Set ℝ, MeasurableSet S3 ∧ S3 ⊆ Set.Ico (0 : ℝ) 1 ∧
        ENNReal.ofReal (etaM m) ≤ volume S3 ∧
        ∀ t ∈ S3,
          d1M m ≤ distInt ((s0 : ℝ) * t) ∧
          d_two ≤ distInt ((u_two : ℝ) * t) ∧
          d_other ≤ distInt ((u_other : ℝ) * t) := by
    intro u_two u_other d_two d_other huo hs0_uo hut_uo hut_eq hpair
    have hdt_b : 0 < d_two ∧ d_two ≤ 1 / (2 * (m : ℝ) + 1) := by
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ⟨hd2_pos, hd2_hi⟩
      · exact ⟨hd3_pos, hd3_hi⟩
    have hdo_b : 0 < d_other ∧ d_other ≤ 1 / (2 * (m : ℝ) + 1) := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hd3_pos, hd3_hi⟩
      · exact ⟨hd2_pos, hd2_hi⟩
    have hdt_lt_2del : d_two / 2 ≤ deltaM m := by
      have : d_two / 2 ≤ 1 / (2 * (2 * (m : ℝ) + 1)) := by
        rw [show (1 : ℝ) / (2 * (2 * (m : ℝ) + 1)) = (1 / (2 * (m : ℝ) + 1)) / 2 by field_simp]
        linarith [hdt_b.2]
      have : 1 / (2 * (2 * (m : ℝ) + 1)) ≤ 1 / (4 * (m : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      dsimp [deltaM]; linarith
    let u_lo : ℝ := 1 / 2 + d_two / 2
    let u_hi : ℝ := 1 / 2 + deltaM m
    let g : ℕ := Nat.gcd s0 u_other
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left u_other hs0
    let a : ℕ := s0 / g
    let b : ℕ := u_other / g
    have hs0_g : g * a = s0 := Nat.mul_div_cancel' (Nat.gcd_dvd_left s0 u_other)
    have huo_g : g * b = u_other := Nat.mul_div_cancel' (Nat.gcd_dvd_right s0 u_other)
    have ha_pos : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h0 | hp; · rw [h0, mul_zero] at hs0_g; omega
      · exact hp
    have hb_pos : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h0 | hp; · rw [h0, mul_zero] at huo_g; omega
      · exact hp
    have hab_ne : a ≠ b := fun h => hs0_uo (by rw [← hs0_g, ← huo_g, h])
    have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
    have hnot12 : ¬ (a = 1 ∧ b = 2) := by
      rintro ⟨ha1, hb2⟩
      apply hut_uo
      rw [hut_eq, ← hs0_g, ← huo_g, ha1, hb2]
      ring
    let S3 : Set ℝ := subPeriodicUnion s0 u_lo u_hi ∩ subPeriodicUnion u_other d_other (1 - d_other)
    refine ⟨S3,
      (measurableSet_subPeriodicUnion _ _ _).inter (measurableSet_subPeriodicUnion _ _ _),
      Set.inter_subset_left.trans (subPeriodicUnion_subset_Ico hs0 (by dsimp [u_lo]; linarith) (by dsimp [u_hi]; linarith)),
      ?_, ?_⟩
    · dsimp [S3]
      rw [← hs0_g, ← huo_g,
        volume_subPeriodicUnion_inter_coprime hg_pos ha_pos hb_pos hcop
          (by dsimp [u_lo]; linarith) (by dsimp [u_lo, u_hi]; linarith) (by dsimp [u_hi]; linarith)
          hdo_b.1 (by linarith [hdo_b.2, h19])]
      exact ENNReal.ofReal_le_ofReal
        (subinterval_conv_ge_eta hm hpair ha_pos hb_pos hab_ne hcop hnot12)
    · intro t ⟨ht_sub, ht_oth⟩
      rcases mem_subPeriodicUnion_bounds hs0 (by dsimp [u_lo]; linarith) (by dsimp [u_hi]; linarith) ht_sub
        with ⟨_, i, _, hlo_i, hhi_i⟩
      have ht0 : d1M m ≤ distInt ((s0 : ℝ) * t) := by
        apply distInt_ge_of_Icc (i : ℤ)
        · dsimp [d1M]; dsimp [u_lo] at hlo_i; push_cast; linarith
        · dsimp [d1M]; dsimp [u_hi] at hhi_i; push_cast; linarith
      have ht_two : d_two ≤ distInt ((u_two : ℝ) * t) := by
        rw [hut_eq]
        push_cast
        apply distInt_ge_of_Icc (2 * (i : ℤ) + 1)
        · dsimp [u_lo] at hlo_i; push_cast; linarith
        · dsimp [u_hi] at hhi_i; push_cast
          have hdt_9 : d_two ≤ 1 / 9 := le_trans hdt_b.2 h19
          linarith
      have ht_other : d_other ≤ distInt ((u_other : ℝ) * t) :=
        (mem_subPeriodicUnion_safe huo hdo_b.1 ht_oth).2
      exact ⟨ht0, ht_two, ht_other⟩

  by_cases h12_12 : a12 = 1 ∧ b12 = 2
  · have hs1_2s0 : s1 = 2 * s0 := by
      rw [← hs0_12, ← hs1_12, h12_12.1, h12_12.2]; ring
    exact hdouble_branch s1 s2 (d2M m) (d3M m) hs2 h02 h12 hs1_2s0 (Or.inl ⟨rfl, rfl⟩)
  · by_cases h13_12 : a13 = 1 ∧ b13 = 2
    · have hs2_2s0 : s2 = 2 * s0 := by
        rw [← hs0_13, ← hs2_13, h13_12.1, h13_12.2]; ring
      rcases hdouble_branch s2 s1 (d3M m) (d2M m) hs1 h01 h12.symm hs2_2s0 (Or.inr ⟨rfl, rfl⟩)
        with ⟨S3, hmS, hsubS, hvolS, hsafeS⟩
      exact ⟨S3, hmS, hsubS, hvolS, fun t ht =>
        ⟨(hsafeS t ht).1, (hsafeS t ht).2.2, (hsafeS t ht).2.1⟩⟩
    · let A1 : Set ℝ := subPeriodicUnion s0 (d1M m) (1 - d1M m)
      let A2 : Set ℝ := subPeriodicUnion s1 (d2M m) (1 - d2M m)
      let A3 : Set ℝ := subPeriodicUnion s2 (d3M m) (1 - d3M m)
      let S3 : Set ℝ := (A1 ∩ A2) ∩ (A1 ∩ A3)
      have hm12 : MeasurableSet (A1 ∩ A2) :=
        (measurableSet_subPeriodicUnion _ _ _).inter (measurableSet_subPeriodicUnion _ _ _)
      have hm13 : MeasurableSet (A1 ∩ A3) :=
        (measurableSet_subPeriodicUnion _ _ _).inter (measurableSet_subPeriodicUnion _ _ _)
      refine ⟨S3, hm12.inter hm13,
        Set.inter_subset_left.trans
          (Set.inter_subset_left.trans (subPeriodicUnion_subset_Ico hs0 hd1_pos (by linarith))),
        ?_, ?_⟩
      · have hvol1 : volume A1 = ENNReal.ofReal (1 - 2 * d1M m) := by
          have := volume_subPeriodicUnion hs0 hd1_pos (v := 1 - d1M m) (by linarith) (by linarith)
          convert this using 2; ring
        let r12 : ℝ := if a12 = 2 ∧ b12 = 1 then (1 / 2 : ℝ) else (1 / 2 : ℝ) + 1 / (6 * (m : ℝ))
        let r13 : ℝ := if a13 = 2 ∧ b13 = 1 then (1 / 2 : ℝ) else (1 / 2 : ℝ) + 1 / (6 * (m : ℝ))
        have hvol12 : ENNReal.ofReal (r12 * (1 - 2 * d1M m)) ≤ volume (A1 ∩ A2) := by
          dsimp [A1, A2, r12]
          rw [← hs0_12, ← hs1_12,
            volume_subPeriodicUnion_inter_coprime hg12_pos ha12_pos hb12_pos hcop12
              hd1_pos (by linarith) (by linarith) hd2_pos (by linarith [hd2_hi, h19])]
          exact ENNReal.ofReal_le_ofReal
            (case1_conv_lower_bound hm hd2_pos hd2_hi ha12_pos hb12_pos hab12_ne hcop12 h12_12)
        have hvol13 : ENNReal.ofReal (r13 * (1 - 2 * d1M m)) ≤ volume (A1 ∩ A3) := by
          dsimp [A1, A3, r13]
          rw [← hs0_13, ← hs2_13,
            volume_subPeriodicUnion_inter_coprime hg13_pos ha13_pos hb13_pos hcop13
              hd1_pos (by linarith) (by linarith) hd3_pos (by linarith [hd3_hi, h19])]
          exact ENNReal.ofReal_le_ofReal
            (case1_conv_lower_bound hm hd3_pos hd3_hi ha13_pos hb13_pos hab13_ne hcop13 h13_12)
        have hnot_both_21 : ¬ ((a12 = 2 ∧ b12 = 1) ∧ (a13 = 2 ∧ b13 = 1)) := by
          rintro ⟨⟨ha12_2, hb12_1⟩, ⟨ha13_2, hb13_1⟩⟩
          apply h12
          have h1 : 2 * s1 = s0 := by rw [← hs0_12, ← hs1_12, ha12_2, hb12_1]; ring
          have h2 : 2 * s2 = s0 := by rw [← hs0_13, ← hs2_13, ha13_2, hb13_1]; ring
          omega
        have hr_sum : 1 + 1 / (6 * (m : ℝ)) ≤ r12 + r13 := by
          have hm6_nn : (0 : ℝ) ≤ 1 / (6 * (m : ℝ)) := by positivity
          dsimp [r12, r13]
          split_ifs with h1 h2
          · exfalso; exact hnot_both_21 ⟨h1, h2⟩
          · linarith
          · linarith
          · linarith
        have hmargin_eta : (1 - 2 * d1M m) + etaM m ≤ (r12 + r13) * (1 - 2 * d1M m) := by
          have h1_sub : 1 / (2 * (m : ℝ)) ≤ 1 - 2 * d1M m := by
            dsimp [d1M, deltaM]
            have : 2 * (1 / (4 * (m : ℝ))) = 1 / (2 * (m : ℝ)) := by ring
            linarith
          have hprod : etaM m ≤ (1 / (6 * (m : ℝ))) * (1 / (2 * (m : ℝ))) := by
            dsimp [etaM]
            rw [← sub_nonneg]
            have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
            have hrew : (1 / (6 * (m : ℝ))) * (1 / (2 * (m : ℝ))) - 1 / (256 * (m : ℝ) ^ 3) =
                (64 * (m : ℝ) - 3) / (768 * (m : ℝ) ^ 3) := by
              field_simp [hm_pos.ne']; ring
            rw [hrew]
            exact div_nonneg (by linarith) (by positivity)
          have hstep : (1 / (6 * (m : ℝ))) * (1 / (2 * (m : ℝ))) ≤
              (1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) :=
            mul_le_mul_of_nonneg_left h1_sub (by positivity)
          have hstep2 : (1 + 1 / (6 * (m : ℝ))) * (1 - 2 * d1M m) ≤
              (r12 + r13) * (1 - 2 * d1M m) :=
            mul_le_mul_of_nonneg_right hr_sum (by linarith)
          linarith
        have hunion_le : volume ((A1 ∩ A2) ∪ (A1 ∩ A3)) ≤ volume A1 :=
          measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
        have hadd := measure_union_add_inter (μ := volume) (A1 ∩ A2) hm13
        have hr12_nn : 0 ≤ r12 * (1 - 2 * d1M m) := by
          apply mul_nonneg _ (by linarith); dsimp [r12]; split_ifs <;> positivity
        have hr13_nn : 0 ≤ r13 * (1 - 2 * d1M m) := by
          apply mul_nonneg _ (by linarith); dsimp [r13]; split_ifs <;> positivity
        have hsum_ge : volume A1 + ENNReal.ofReal (etaM m) ≤ volume ((A1 ∩ A2) ∪ (A1 ∩ A3)) + volume S3 := by
          calc
            volume A1 + ENNReal.ofReal (etaM m)
                = ENNReal.ofReal ((1 - 2 * d1M m) + etaM m) := by
                  rw [hvol1, ENNReal.ofReal_add (by linarith) heta_pos.le]
            _ ≤ ENNReal.ofReal ((r12 + r13) * (1 - 2 * d1M m)) :=
                  ENNReal.ofReal_le_ofReal hmargin_eta
            _ = ENNReal.ofReal (r12 * (1 - 2 * d1M m)) + ENNReal.ofReal (r13 * (1 - 2 * d1M m)) := by
                  rw [add_mul, ENNReal.ofReal_add hr12_nn hr13_nn]
            _ ≤ volume (A1 ∩ A2) + volume (A1 ∩ A3) := add_le_add hvol12 hvol13
            _ = volume ((A1 ∩ A2) ∪ (A1 ∩ A3)) + volume S3 := hadd.symm
        have hsum_le : volume ((A1 ∩ A2) ∪ (A1 ∩ A3)) + volume S3 ≤ volume A1 + volume S3 := by
          gcongr
        have hfin : volume A1 ≠ ⊤ := by rw [hvol1]; exact ENNReal.ofReal_ne_top
        exact (ENNReal.add_le_add_iff_left hfin).mp (le_trans hsum_ge hsum_le)
      · intro t ⟨⟨ht1, ht2⟩, ⟨_, ht3⟩⟩
        exact ⟨(mem_subPeriodicUnion_safe hs0 hd1_pos ht1).2,
          (mem_subPeriodicUnion_safe hs1 hd2_pos ht2).2,
          (mem_subPeriodicUnion_safe hs2 hd3_pos ht3).2⟩

private lemma staircaseVec_mem_mlps {k m : ℕ} (hk : 3 ≤ k) (hm : 4 ≤ m) :
    staircaseVec k m ∈ mixedLonelinessParamSpace k := by
  rcases staircase_param_bounds hm with
    ⟨heta_pos, heta_hi, _, _, hd1_pos, hd1_hi, hd2_pos, hd2_hi, hd3_pos, hd3_hi, h19⟩
  have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  let eps : ℝ := etaM m / (4 * (k : ℝ))
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  have heps_hi : eps < 1 / 2 := by
    dsimp [eps]
    have hstep1 : etaM m / (4 * (k : ℝ)) ≤ (1 / 4096) / (4 * (k : ℝ)) :=
      div_le_div_of_nonneg_right heta_hi (by positivity)
    have hstep2 : (1 / 4096 : ℝ) / (4 * (k : ℝ)) ≤ (1 / 4096) / 12 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have : etaM m / (4 * (k : ℝ)) ≤ (1 / 4096) / 12 := le_trans hstep1 hstep2
    linarith
  refine ⟨?_, ?_⟩
  · intro i
    dsimp [staircaseVec]
    split_ifs
    · exact ⟨hd1_pos, hd1_hi.le⟩
    · exact ⟨hd2_pos, by linarith⟩
    · exact ⟨hd3_pos, by linarith⟩
    · exact ⟨heps_pos, heps_hi.le⟩
  · intro s hs
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    let i2 : Fin k := ⟨2, by omega⟩
    have h01 : s i0 ≠ s i1 := fun h => by have := congrArg Fin.val (hs.2 h); simp [i0, i1] at this
    have h02 : s i0 ≠ s i2 := fun h => by have := congrArg Fin.val (hs.2 h); simp [i0, i2] at this
    have h12 : s i1 ≠ s i2 := fun h => by have := congrArg Fin.val (hs.2 h); simp [i1, i2] at this
    rcases triple_safe_set_measure_ge_eta hm (hs.1 i0) (hs.1 i1) (hs.1 i2) h01 h02 h12
      with ⟨S3, hmS3, hsubS3, hvolS3, hsafeS3⟩
    let tailIdx : Finset (Fin k) := Finset.univ.filter fun j : Fin k => 3 ≤ j.1
    let badSet (j : Fin k) : Set ℝ :=
      Set.Ico (0 : ℝ) 1 \ subPeriodicUnion (s j) eps (1 - eps)
    have hbad_vol : ∀ j ∈ tailIdx, volume (badSet j) = ENNReal.ofReal (2 * eps) := by
      intro j _
      dsimp [badSet]
      have hsub := subPeriodicUnion_subset_Ico (hs.1 j) heps_pos (v := 1 - eps) (by linarith only [heps_pos])
      have hm_sub := measurableSet_subPeriodicUnion (s j) eps (1 - eps)
      have hvol_sub := volume_subPeriodicUnion (hs.1 j) heps_pos (v := 1 - eps) (by linarith) (by linarith)
      rw [measure_sdiff hsub hm_sub.nullMeasurableSet (by rw [hvol_sub]; exact ENNReal.ofReal_ne_top),
        Real.volume_Ico, hvol_sub, ← ENNReal.ofReal_sub _ (by linarith)]
      congr 1; ring
    have hunion_bad_lt : volume (⋃ j ∈ tailIdx, badSet j) < ENNReal.ofReal (etaM m) := by
      calc
        volume (⋃ j ∈ tailIdx, badSet j)
            ≤ ∑ j ∈ tailIdx, volume (badSet j) := measure_biUnion_finset_le tailIdx badSet
        _ = ∑ _j ∈ tailIdx, ENNReal.ofReal (2 * eps) := Finset.sum_congr rfl hbad_vol
        _ = tailIdx.card • ENNReal.ofReal (2 * eps) := Finset.sum_const _
        _ ≤ k • ENNReal.ofReal (2 * eps) :=
              nsmul_le_nsmul_left zero_le (le_trans (Finset.card_le_univ _) (by simp))
        _ = ENNReal.ofReal ((k : ℝ) * (2 * eps)) := by
              rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul]
        _ = ENNReal.ofReal (etaM m / 2) := by
              congr 1; dsimp [eps]; field_simp [(show (0 : ℝ) < (k : ℝ) by linarith).ne']; ring
        _ < ENNReal.ofReal (etaM m) :=
              (ENNReal.ofReal_lt_ofReal_iff heta_pos).mpr (by linarith)
    let Sk : Set ℝ := S3 \ (⋃ j ∈ tailIdx, badSet j)
    have hSk_ne : Sk.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hsub_bad : S3 ⊆ ⋃ j ∈ tailIdx, badSet j := Set.sdiff_eq_empty.mp hempty
      have hle := le_trans hvolS3 (measure_mono hsub_bad)
      exact (not_le_of_gt hunion_bad_lt) hle
    rcases hSk_ne with ⟨t, htS3, ht_not_bad⟩
    refine ⟨t, fun i => ?_⟩
    rcases hsafeS3 t htS3 with ⟨ht0, ht1, ht2⟩
    dsimp [staircaseVec]
    split_ifs with h_0 h_1 h_2
    · have hi : i = i0 := Fin.ext h_0
      rwa [hi]
    · have hi : i = i1 := Fin.ext h_1
      rwa [hi]
    · have hi : i = i2 := Fin.ext h_2
      rwa [hi]
    · have hi_tail : i ∈ tailIdx := by
        simp only [tailIdx, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 := hsubS3 htS3
      have ht_not_i : t ∉ badSet i := fun h =>
        ht_not_bad (Set.mem_iUnion₂.mpr ⟨i, hi_tail, h⟩)
      have ht_good : t ∈ subPeriodicUnion (s i) eps (1 - eps) := by
        by_contra hng
        exact ht_not_i ⟨ht_Ico, hng⟩
      exact (mem_subPeriodicUnion_safe (hs.1 i) heps_pos ht_good).2

private lemma staircase_segment_not_mem_mlps {k m n : ℕ}
    (_hk : 3 ≤ k) (hm : 4 ≤ m) (hmn : m < n) :
    let lam : ℝ := 1 / (8 * (m : ℝ))
    0 < lam ∧ lam < 1 ∧
      ((1 - lam) • staircaseVec k m + lam • staircaseVec k n) ∉ mixedLonelinessParamSpace k := by
  intro lam
  have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hn_ge : (m : ℝ) + 1 ≤ (n : ℝ) := by
    have : m + 1 ≤ n := hmn
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlam_lt1 : lam < 1 := by
    dsimp [lam]
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨hlam_pos, hlam_lt1, ?_⟩
  intro hmem
  let q : Fin k → ℝ := (1 - lam) • staircaseVec k m + lam • staircaseVec k n
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let i2 : Fin k := ⟨2, by omega⟩
  have hq0 : q i0 = (1 - lam) * d1M m + lam * d1M n := by
    dsimp [q, staircaseVec, i0]
  have hq1 : q i1 = (1 - lam) * d2M m + lam * d2M n := by
    dsimp [q, staircaseVec, i1]
  have hq2 : q i2 = (1 - lam) * d3M m + lam * d3M n := by
    dsimp [q, staircaseVec, i2]
  have hineq1 : 1 - 2 * q i1 < (2 * (m : ℝ) + 1) * q i2 := by
    rw [hq1, hq2]
    rcases staircase_param_bounds (le_trans hm (le_of_lt hmn)) with
      ⟨_, _, _, _, _, _, hd2n_pos, _, hd3n_pos, _, _⟩
    have hprod_m : (2 * (m : ℝ) + 1) * d3M m = 1 - 5 / (16 * (m : ℝ)) := by
      dsimp [d3M]
      have h2m1_pos : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
      field_simp [hm_pos.ne', h2m1_pos.ne']
    have hbase : 1 - 2 * ((1 - lam) * d2M m) < (1 - lam) * ((2 * (m : ℝ) + 1) * d3M m) := by
      rw [hprod_m]
      dsimp [lam, d2M]
      rw [← sub_pos]
      have hrew : (1 - 1 / (8 * (m : ℝ))) * (1 - 5 / (16 * (m : ℝ))) -
          (1 - 2 * ((1 - 1 / (8 * (m : ℝ))) * (1 / (4 * (m : ℝ))))) =
          (8 * (m : ℝ) - 3) / (128 * (m : ℝ) ^ 2) := by
        field_simp [hm_pos.ne']
        ring
      rw [hrew]
      exact div_pos (by linarith) (by positivity)
    have hpos_n1 : 0 < 2 * (lam * d2M n) := by positivity
    have hpos_n2 : 0 < (2 * (m : ℝ) + 1) * (lam * d3M n) := by positivity
    linarith
  have hineq2 : (2 * (m : ℝ) + 1) * (1 - 2 * q i0) < 1 + 2 * q i1 := by
    rw [hq0, hq1]
    have h1_sub_q0 : 1 - 2 * ((1 - lam) * d1M m + lam * d1M n) =
        2 * (1 - lam) * deltaM m + 2 * lam * deltaM n := by
      dsimp [d1M]
      linarith [show (1 - lam) * (1 / 2 - deltaM m) + lam * (1 / 2 - deltaM n) =
        1 / 2 - ((1 - lam) * deltaM m + lam * deltaM n) by ring]
    rw [h1_sub_q0]
    have hdelta_n_le : deltaM n ≤ 1 / (4 * ((m : ℝ) + 1)) + etaM m := by
      dsimp [deltaM, etaM]
      have h1 : 1 / (4 * (n : ℝ)) ≤ 1 / (4 * ((m : ℝ) + 1)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hm2_n : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
      have h2 : 1 / (256 * (n : ℝ) ^ 3) ≤ 1 / (256 * (m : ℝ) ^ 3) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
    have hd2n_pos : 0 < lam * d2M n := by dsimp [d2M]; positivity
    have hmp1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hcore : (2 * (m : ℝ) + 1) *
        (2 * (1 - lam) * deltaM m + 2 * lam * (1 / (4 * ((m : ℝ) + 1)) + etaM m)) <
        1 + 2 * ((1 - lam) * d2M m) := by
      dsimp [lam, deltaM, d2M, etaM]
      rw [← sub_pos]
      have hrew : (1 + 2 * ((1 - 1 / (8 * (m : ℝ))) * (1 / (4 * (m : ℝ))))) -
          (2 * (m : ℝ) + 1) *
            (2 * (1 - 1 / (8 * (m : ℝ))) * (1 / (4 * (m : ℝ)) + 1 / (256 * (m : ℝ) ^ 3)) +
              2 * (1 / (8 * (m : ℝ))) * (1 / (4 * ((m : ℝ) + 1)) + 1 / (256 * (m : ℝ) ^ 3))) =
          (6 * (m : ℝ) ^ 2 - 3 * (m : ℝ) - 1) / (128 * (m : ℝ) ^ 3 * ((m : ℝ) + 1)) := by
        field_simp [hm_pos.ne', hmp1_pos.ne']
        ring
      rw [hrew]
      exact div_pos (by nlinarith) (by positivity)
    have hmono : (2 * (m : ℝ) + 1) * (2 * (1 - lam) * deltaM m + 2 * lam * deltaM n) ≤
        (2 * (m : ℝ) + 1) *
          (2 * (1 - lam) * deltaM m + 2 * lam * (1 / (4 * ((m : ℝ) + 1)) + etaM m)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    linarith
  let s : Fin k → ℕ := fun i =>
    if i.1 = 0 then 1
    else if i.1 = 1 then 2 * m + 1
    else if i.1 = 2 then 2
    else 2 * m + i.1 - 1
  have hs : IsDistinctPosSpeeds s := by
    refine ⟨?_, ?_⟩
    · intro i; dsimp [s]; split_ifs <;> omega
    · intro i j hij
      apply Fin.ext
      dsimp [s] at hij
      split_ifs at hij <;> omega
  rcases hmem.2 s hs with ⟨t, ht⟩
  have hs0 : s i0 = 1 := by simp [s, i0]
  have hs1 : s i1 = 2 * m + 1 := by simp [s, i1]
  have hs2 : s i2 = 2 := by simp [s, i2]
  have ht0 : q i0 ≤ distInt ((1 : ℝ) * t) := by
    have := ht i0; rw [hs0] at this; push_cast at this; exact this
  have ht1 : q i1 ≤ distInt (((2 * m + 1 : ℕ) : ℝ) * t) := by
    have := ht i1; rw [hs1] at this; exact this
  have ht2 : q i2 ≤ distInt ((2 : ℝ) * t) := by
    have := ht i2; rw [hs2] at this; push_cast at this; exact this
  rw [one_mul] at ht0
  let z : ℤ := ⌊t⌋
  let f : ℝ := Int.fract t
  have htf : t = (z : ℝ) + f := (Int.floor_add_fract t).symm
  have hf_lo : q i0 ≤ f := (distInt_ge_iff t (q i0)).mp ht0 |>.1
  have hf_hi : f ≤ 1 - q i0 := (distInt_ge_iff t (q i0)).mp ht0 |>.2
  have h2_mid : q i2 ≤ |(2 : ℝ) * t - ((2 * z + 1 : ℤ) : ℝ)| :=
    (le_distInt_iff_forall_int.mp ht2) (2 * z + 1)
  have h2f : |(2 : ℝ) * t - ((2 * z + 1 : ℤ) : ℝ)| = |2 * f - 1| := by
    push_cast; rw [htf]; ring_nf
  rw [h2f] at h2_mid
  rcases le_or_gt (2 * f - 1) 0 with hlower | hupper
  · rw [abs_of_nonpos hlower] at h2_mid
    have hm_mid : q i1 ≤ |(((2 * m + 1 : ℕ) : ℝ) * t) - (((2 * (m : ℤ) + 1) * z + (m : ℤ) : ℤ) : ℝ)| :=
      (le_distInt_iff_forall_int.mp ht1) ((2 * (m : ℤ) + 1) * z + (m : ℤ))
    have hmf : |(((2 * m + 1 : ℕ) : ℝ) * t) - (((2 * (m : ℤ) + 1) * z + (m : ℤ) : ℤ) : ℝ)| =
        |(2 * (m : ℝ) + 1) * f - (m : ℝ)| := by
      push_cast; rw [htf]; ring_nf
    rw [hmf] at hm_mid
    rcases le_or_gt ((2 * (m : ℝ) + 1) * f - (m : ℝ)) 0 with hnm | hpm
    · rw [abs_of_nonpos hnm] at hm_mid; nlinarith
    · rw [abs_of_pos hpm] at hm_mid; nlinarith
  · rw [abs_of_pos hupper] at h2_mid
    have hm_mid : q i1 ≤ |(((2 * m + 1 : ℕ) : ℝ) * t) - (((2 * (m : ℤ) + 1) * z + (m : ℤ) + 1 : ℤ) : ℝ)| :=
      (le_distInt_iff_forall_int.mp ht1) ((2 * (m : ℤ) + 1) * z + (m : ℤ) + 1)
    have hmf : |(((2 * m + 1 : ℕ) : ℝ) * t) - (((2 * (m : ℤ) + 1) * z + (m : ℤ) + 1 : ℤ) : ℝ)| =
        |(2 * (m : ℝ) + 1) * f - ((m : ℝ) + 1)| := by
      push_cast; rw [htf]; ring_nf
    rw [hmf] at hm_mid
    rcases le_or_gt ((2 * (m : ℝ) + 1) * f - ((m : ℝ) + 1)) 0 with hnm | hpm
    · rw [abs_of_nonpos hnm] at hm_mid; nlinarith
    · rw [abs_of_pos hpm] at hm_mid; nlinarith

/-! ### Public Headline Theorems (Jensen 2026, Section 5, Question 2) -/

/-- **Failure of Finite Convex Decomposition for `MLPS_k` (`k ≥ 3`)**
(Alathea Jensen, `arXiv:2605.27941v1`, May 2026, Section 5, Question 2, part 2, p. 20):
For every dimension `k ≥ 3` and every finite family `F` of convex subsets of `ℝ^k`,
`mixedLonelinessParamSpace k` is not equal to `⋃ C ∈ F, C`. -/
theorem mlps_not_finite_union_of_convex {k : ℕ} (hk : 3 ≤ k)
    (F : Finset (Set (Fin k → ℝ))) (hconv : ∀ C ∈ F, Convex ℝ C) :
    mixedLonelinessParamSpace k ≠ ⋃ C ∈ F, C := by
  classical
  intro heq
  let seq (idx : ℕ) : Fin k → ℝ := staircaseVec k (idx + 4)
  have hseq_mem : ∀ x : Fin (F.card + 1), ∃ C ∈ F, seq x.1 ∈ C := by
    intro x
    have hm : seq x.1 ∈ mixedLonelinessParamSpace k :=
      staircaseVec_mem_mlps hk (by omega)
    rw [heq, Set.mem_iUnion₂] at hm
    rcases hm with ⟨C, hCF, hxC⟩
    exact ⟨C, hCF, hxC⟩
  let pick (x : Fin (F.card + 1)) : Set (Fin k → ℝ) :=
    Classical.choose (hseq_mem x)
  have hpick_F : ∀ x : Fin (F.card + 1), pick x ∈ F :=
    fun x => (Classical.choose_spec (hseq_mem x)).1
  have hpick_mem : ∀ x : Fin (F.card + 1), seq x.1 ∈ pick x :=
    fun x => (Classical.choose_spec (hseq_mem x)).2
  have hnot_inj : ¬ Function.Injective pick := by
    intro hinj
    have hsub : (Finset.univ.image pick) ⊆ F := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩
      exact hpick_F x
    have hcard_le : (Finset.univ.image pick).card ≤ F.card := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hcard_le
    omega
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨x, y, hsame, hne⟩
  have hne_val : x.1 ≠ y.1 := fun h => hne (Fin.ext h)
  have hrefute : ∀ a b : Fin (F.card + 1), a.1 < b.1 → pick a = pick b → False := by
    intro a b hab hCeq
    let lam : ℝ := 1 / (8 * ((a.1 + 4 : ℕ) : ℝ))
    rcases staircase_segment_not_mem_mlps hk (m := a.1 + 4) (n := b.1 + 4) (by omega) (by omega)
      with ⟨hlam0, hlam1, hnot_mlps⟩
    have haC : seq a.1 ∈ pick a := hpick_mem a
    have hbC : seq b.1 ∈ pick a := by rw [hCeq]; exact hpick_mem b
    have hconvC : Convex ℝ (pick a) := hconv (pick a) (hpick_F a)
    have hsegC : (1 - lam) • seq a.1 + lam • seq b.1 ∈ pick a :=
      hconvC haC hbC (by linarith) (by linarith) (by ring)
    have hseg_union : (1 - lam) • seq a.1 + lam • seq b.1 ∈ ⋃ C ∈ F, C :=
      Set.mem_iUnion₂.mpr ⟨pick a, hpick_F a, hsegC⟩
    rw [← heq] at hseg_union
    exact hnot_mlps hseg_union
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · exact hrefute x y hlt hsame
  · exact hrefute y x hgt hsame.symm

/-- **Non-Convexity of `MLPS_k` (`k ≥ 3`)**
(Alathea Jensen, `arXiv:2605.27941v1`, May 2026, Section 5, Question 2, part 1, p. 20):
For every dimension `k ≥ 3`, `mixedLonelinessParamSpace k` is not a convex set. -/
theorem mlps_not_convex {k : ℕ} (hk : 3 ≤ k) :
    ¬ Convex ℝ (mixedLonelinessParamSpace k) := by
  classical
  intro hconv
  apply mlps_not_finite_union_of_convex hk {mixedLonelinessParamSpace k}
  · intro C hC
    rw [Finset.mem_singleton.mp hC]
    exact hconv
  · simp

end TruthMines.LonelyRunnerMixedThresholds
