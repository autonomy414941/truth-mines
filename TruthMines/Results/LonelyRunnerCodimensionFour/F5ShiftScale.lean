module

public import TruthMines.Results.LonelyRunnerCodimensionFour.F5Masks
public import TruthMines.Results.LonelyRunnerCodimensionFour.FourRunners

set_option autoImplicit false

/-!
# `𝔽_5` Shift-Scale Solvers for `1 ≤ s ≤ 3` `𝔽_5`-Coloops

Algebraic and bitmask-backed mod-`5` shift-scale theorems over `ZMod 5` used in the codimension-`4`
no-free-coordinate collapse (`n ≥ 7`) when the saturated integer kernel `ker_ℤ(C)` has
`s ∈ {1, 2, 3}` columns divisible by `5`:

1. **`exists_f5_shift_s3` (`s = 3`)**: `3 + 3 > 5` pigeonhole solver when `S_rest \ B` has `1` row
   with all `k` entries nonzero in `ZMod 5`.
2. **`exists_f5_shift_s2` (`s = 2`)**: decoupled `4 + 3 > 5` activation + `2 × 3` `25`-bit mask
   solver (`f5_s2_2x3_ok`) when `S_rest \ B` has `2` rows with no zero row and no zero column.
3. **`exists_f5_shift_scale_s1` (`s = 1`)**: `k ≥ 3 → 3 × 3` reduction + decoupled shift-scale
   solvers (`|Z_0| ∈ {1, 2}`, `two_e1`, `two_e2`, `all_prop`) + `125`-bit `3 × 3` cube certificates
   (`f5_s1_caseA_ok_{0,1,2}`, `f5_s1_caseB_ok_{0,1,2}`).
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

open scoped BigOperators
open TruthMines.LonelyRunnerSpectralGap
open TruthMines.LonelyRunnerCodimensionThree

/-! ### Section 1: `ZMod 5` Good-Coset Arithmetic and Bitmask Lifting Lemmas -/

private def listZ5 : List (ZMod 5) := [0, 1, 2, 3, 4]

private lemma mem_listZ5 (z : ZMod 5) : z ∈ listZ5 := by
  dsimp [listZ5]
  fin_cases z
  · exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))
  · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))))))

private lemma mem_list5_val (z : ZMod 5) : z.val ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
  fin_cases z <;> decide

private lemma zmod5_val_eq_zero_iff (z : ZMod 5) : z.val = 0 ↔ z = 0 :=
  ZMod.val_eq_zero z

private lemma one_ne_zero_zmod5 : (1 : ZMod 5) ≠ 0 := by decide
private lemma four_ne_zero_zmod5 : (4 : ZMod 5) ≠ 0 := by decide
private lemma four_ne_one_zmod5 : (4 : ZMod 5) ≠ 1 := by decide
private lemma four_eq_neg_one_zmod5 : (4 : ZMod 5) = -1 := by decide

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private def isGood123 (z : ZMod 5) : Bool :=
  decide (z = 1 ∨ z = 2 ∨ z = 3)

private lemma isGood123_four_sub (z : ZMod 5) : isGood123 (4 - z) = isGood123 z := by
  fin_cases z <;> decide

private lemma isGood123_of_sub_mod (p t : ZMod 5) :
    1 ≤ (p.val + 5 - t.val) % 5 ∧ (p.val + 5 - t.val) % 5 ≤ 3 →
      isGood123 (p - t) = true := by
  fin_cases p <;> fin_cases t <;> decide

private noncomputable def qMod5 (α : ℝ) : ZMod 5 :=
  (⌊5 * Int.fract α⌋ : ZMod 5)

private lemma fifth_le_distInt_of_isGood123 (α : ℝ) (z : ZMod 5)
    (hg : isGood123 (z + qMod5 α) = true) :
    (1 : ℝ) / 5 ≤ distInt (α + (z.val : ℝ) / 5) := by
  let y : ℝ := Int.fract α
  have hy0 : 0 ≤ y := Int.fract_nonneg α
  have hy1 : y < 1 := Int.fract_lt_one α
  let qZ : ℤ := ⌊5 * y⌋
  let θ : ℝ := Int.fract (5 * y)
  have hθ0 : 0 ≤ θ := Int.fract_nonneg (5 * y)
  have hθ1 : θ < 1 := Int.fract_lt_one (5 * y)
  have h5y : (qZ : ℝ) + θ = 5 * y := Int.floor_add_fract (5 * y)
  have hα : (⌊α⌋ : ℝ) + y = α := Int.floor_add_fract α
  let M : ZMod 5 := z + qMod5 α
  have hM_eq : (((z.val : ℤ) + qZ : ℤ) : ZMod 5) = M := by
    dsimp [M, qMod5, qZ, y]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hdvd : (5 : ℤ) ∣ ((z.val : ℤ) + qZ - (M.val : ℤ)) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((z.val : ℤ) + qZ - (M.val : ℤ)) 5).mp
    have hcast : (((z.val : ℤ) + qZ - (M.val : ℤ) : ℤ) : ZMod 5) =
        (((z.val : ℤ) + qZ : ℤ) : ZMod 5) - (M.val : ZMod 5) := by
      push_cast; ring
    rw [hcast, hM_eq, ZMod.natCast_zmod_val, sub_self]
  rcases hdvd with ⟨c, hc⟩
  have hsum_int : (z.val : ℝ) + (qZ : ℝ) = 5 * (c : ℝ) + (M.val : ℝ) := by
    have hZ : (z.val : ℤ) + qZ = 5 * c + (M.val : ℤ) := by linarith
    exact_mod_cast hZ
  have hdecomp : α + (z.val : ℝ) / 5 =
      ((M.val : ℝ) + θ) / 5 + (((⌊α⌋ + c : ℤ)) : ℝ) := by
    push_cast
    have hy_div : y = ((qZ : ℝ) + θ) / 5 := by linarith
    calc
      α + (z.val : ℝ) / 5 = (⌊α⌋ : ℝ) + ((qZ : ℝ) + θ) / 5 + (z.val : ℝ) / 5 := by
        linarith [hα, hy_div]
      _ = (⌊α⌋ : ℝ) + (((z.val : ℝ) + (qZ : ℝ)) + θ) / 5 := by ring
      _ = ((M.val : ℝ) + θ) / 5 + ((⌊α⌋ : ℝ) + (c : ℝ)) := by
        rw [hsum_int]; ring
  rw [hdecomp, distInt_add_int]
  have hM123 : M = 1 ∨ M = 2 ∨ M = 3 := of_decide_eq_true hg
  have h1 : (1 : ZMod 5).val = 1 := rfl
  have h2 : (2 : ZMod 5).val = 2 := rfl
  have h3 : (3 : ZMod 5).val = 3 := rfl
  have hval_bounds : (1 : ℝ) ≤ (M.val : ℝ) ∧ (M.val : ℝ) ≤ 3 := by
    rcases hM123 with hM | hM | hM
    · rw [hM, h1]; norm_num
    · rw [hM, h2]; norm_num
    · rw [hM, h3]; norm_num
  set w : ℝ := ((M.val : ℝ) + θ) / 5
  have hw0 : 0 ≤ w := by dsimp [w]; linarith
  have hw1 : w < 1 := by dsimp [w]; linarith
  have hfl : ⌊w⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hw0, by simpa using hw1⟩
  unfold distInt
  rw [Int.fract, hfl]
  simp only [Int.cast_zero, sub_zero, le_min_iff]
  dsimp [w]
  constructor <;> linarith

private lemma fifth_le_distInt_zmod5_div5 {z : ZMod 5} (hz : z ≠ 0) :
    (1 : ℝ) / 5 ≤ distInt ((z.val : ℝ) / 5) := by
  have h01 : ∀ {x : ℝ}, 0 ≤ x → x < 1 → distInt x = min x (1 - x) := by
    intro x h0 h1
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
    unfold distInt; rw [Int.fract, hfl]; simp
  fin_cases z
  · exact False.elim (hz rfl)
  all_goals
    dsimp [ZMod.val]
    rw [h01 (by norm_num) (by norm_num)]
    norm_num

private lemma distInt_mod5_nat_eq_zmod5 (x : ℝ) (m ℓ : ℕ) (r : ZMod 5) :
    distInt ((m : ℝ) * x + ((ℓ * r.val : ℕ) : ℝ) / 5) =
      distInt ((m : ℝ) * x + ((((ℓ : ZMod 5) * r).val : ℕ) : ℝ) / 5) := by
  let v1 : ℤ := ((ℓ * r.val : ℕ) : ℤ)
  let v2 : ℤ := ((((ℓ : ZMod 5) * r).val : ℕ) : ℤ)
  have hdvd : (5 : ℤ) ∣ (v1 - v2) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (v1 - v2) 5).mp
    dsimp [v1, v2]
    push_cast
    simp
  rcases hdvd with ⟨c, hc⟩
  have hdiff : (m : ℝ) * x + ((ℓ * r.val : ℕ) : ℝ) / 5 =
      ((m : ℝ) * x + ((((ℓ : ZMod 5) * r).val : ℕ) : ℝ) / 5) + (c : ℝ) := by
    have hR : (v1 : ℝ) - (v2 : ℝ) = 5 * (c : ℝ) := by
      have : ((v1 - v2 : ℤ) : ℝ) = ((5 * c : ℤ) : ℝ) := congrArg Int.cast hc
      push_cast at this
      exact this
    have hv1 : (v1 : ℝ) = ((ℓ * r.val : ℕ) : ℝ) := by dsimp [v1]; norm_cast
    have hv2 : (v2 : ℝ) = ((((ℓ : ZMod 5) * r).val : ℕ) : ℝ) := by dsimp [v2]; norm_cast
    rw [hv1, hv2] at hR
    linarith
  rw [hdiff, distInt_add_int]

private lemma zmod5_pigeonhole_pair_bool :
    (listZ5.all fun r0 ↦ listZ5.all fun r1 ↦
      if r0 = 0 ∨ r1 = 0 then true
      else listZ5.all fun q0 ↦ listZ5.all fun q1 ↦ listZ5.all fun t ↦
        listZ5.any fun y0 ↦ listZ5.any fun y1 ↦
          isGood123 (y0 + q0) && isGood123 (y1 + q1) && decide (r0 * y0 + r1 * y1 = t)) = true := by
  decide

private lemma zmod5_pigeonhole_pair (r0 r1 : ZMod 5) (hr0 : r0 ≠ 0) (hr1 : r1 ≠ 0)
    (q0 q1 t : ZMod 5) :
    ∃ y0 y1 : ZMod 5,
      isGood123 (y0 + q0) = true ∧
      isGood123 (y1 + q1) = true ∧
      r0 * y0 + r1 * y1 = t := by
  have h := zmod5_pigeonhole_pair_bool
  rw [List.all_eq_true] at h; have h1 := h r0 (mem_listZ5 r0)
  rw [List.all_eq_true] at h1; have h2 := h1 r1 (mem_listZ5 r1)
  have hcond : ¬ (r0 = 0 ∨ r1 = 0) := by tauto
  simp only [hcond, ↓reduceIte] at h2
  rw [List.all_eq_true] at h2; have h3 := h2 q0 (mem_listZ5 q0)
  rw [List.all_eq_true] at h3; have h4 := h3 q1 (mem_listZ5 q1)
  rw [List.all_eq_true] at h4; have h5 := h4 t (mem_listZ5 t)
  rw [List.any_eq_true] at h5
  rcases h5 with ⟨y0, _, hy0⟩
  rw [List.any_eq_true] at hy0
  rcases hy0 with ⟨y1, _, hy1⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy1
  exact ⟨y0, y1, hy1.1.1, hy1.1.2, hy1.2⟩

private lemma zmod5_exists_good (q : ZMod 5) :
    ∃ y : ZMod 5, isGood123 (y + q) = true := by
  refine ⟨1 - q, ?_⟩
  have : (1 - q) + q = 1 := sub_add_cancel 1 q
  rw [this]; decide

private lemma zmod5_nonzero_hit_good_bool :
    (listZ5.all fun r ↦
      if r = 0 then true
      else listZ5.all fun c ↦ listZ5.all fun q ↦
        listZ5.any fun y ↦ decide (y ≠ 0) && isGood123 (c + r * y + q)) = true := by
  decide

private lemma zmod5_nonzero_hit_good (r : ZMod 5) (hr : r ≠ 0) (c q : ZMod 5) :
    ∃ y : ZMod 5, y ≠ 0 ∧ isGood123 (c + r * y + q) = true := by
  have h := zmod5_nonzero_hit_good_bool
  rw [List.all_eq_true] at h; have h1 := h r (mem_listZ5 r)
  simp only [hr, ↓reduceIte] at h1
  rw [List.all_eq_true] at h1; have h2 := h1 c (mem_listZ5 c)
  rw [List.all_eq_true] at h2; have h3 := h2 q (mem_listZ5 q)
  rw [List.any_eq_true] at h3
  rcases h3 with ⟨y, _, hy⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
  exact ⟨y, hy.1, hy.2⟩

private lemma zmod5_nonzero_pair_sum_bool :
    (listZ5.all fun b ↦ listZ5.all fun c ↦
      if b = 0 ∨ c = 0 then true
      else listZ5.all fun t ↦
        listZ5.any fun y1 ↦ listZ5.any fun y2 ↦
          decide (y1 ≠ 0) && decide (y2 ≠ 0) && decide (b * y1 + c * y2 = t)) = true := by
  decide

private lemma zmod5_nonzero_pair_sum (b c : ZMod 5) (hb : b ≠ 0) (hc : c ≠ 0) (t : ZMod 5) :
    ∃ y1 y2 : ZMod 5, y1 ≠ 0 ∧ y2 ≠ 0 ∧ b * y1 + c * y2 = t := by
  have h := zmod5_nonzero_pair_sum_bool
  rw [List.all_eq_true] at h; have h1 := h b (mem_listZ5 b)
  rw [List.all_eq_true] at h1; have h2 := h1 c (mem_listZ5 c)
  have hcond : ¬ (b = 0 ∨ c = 0) := by tauto
  simp only [hcond, ↓reduceIte] at h2
  rw [List.all_eq_true] at h2; have h3 := h2 t (mem_listZ5 t)
  rw [List.any_eq_true] at h3
  rcases h3 with ⟨y1, _, hy1⟩
  rw [List.any_eq_true] at hy1
  rcases hy1 with ⟨y2, _, hy2⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hy2
  exact ⟨y1, y2, hy2.1.1, hy2.1.2, hy2.2⟩

private def vec3ToNat (r : Fin 3 → ZMod 5) : Vec3Nat :=
  ((r 0).val, (r 1).val, (r 2).val)

private lemma sign_norm_vec3_bool :
    (listZ5.all fun a ↦ listZ5.all fun b ↦ listZ5.all fun c ↦
      if a = 0 ∧ b = 0 ∧ c = 0 then true
      else ([1, 4] : List (ZMod 5)).any fun ε ↦
        decide (((ε * a).val, (ε * b).val, (ε * c).val) ∈ sign62Nat)) = true := by
  decide

private lemma sign_norm_vec3_exists (a b c : ZMod 5) (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) :
    ∃ ε : ZMod 5, (ε = 1 ∨ ε = 4) ∧
      ((ε * a).val, (ε * b).val, (ε * c).val) ∈ sign62Nat := by
  have hall := sign_norm_vec3_bool
  rw [List.all_eq_true] at hall; have h1 := hall a (mem_listZ5 a)
  rw [List.all_eq_true] at h1; have h2 := h1 b (mem_listZ5 b)
  rw [List.all_eq_true] at h2; have h3 := h2 c (mem_listZ5 c)
  simp only [h, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at h3
  rcases h3 with ⟨ε, hε_mem, hmem⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hε_mem
  exact ⟨ε, hε_mem, hmem⟩

private lemma sign_norm_vec3_sign60_bool :
    (listZ5.all fun a ↦ listZ5.all fun b ↦ listZ5.all fun c ↦
      if b = 0 ∧ c = 0 then true
      else ([1, 4] : List (ZMod 5)).any fun ε ↦
        decide (((ε * a).val, (ε * b).val, (ε * c).val) ∈ sign60Nat)) = true := by
  decide

private lemma sign_norm_vec3_sign60_exists (a b c : ZMod 5) (h : ¬ (b = 0 ∧ c = 0)) :
    ∃ ε : ZMod 5, (ε = 1 ∨ ε = 4) ∧
      ((ε * a).val, (ε * b).val, (ε * c).val) ∈ sign60Nat := by
  have hall := sign_norm_vec3_sign60_bool
  rw [List.all_eq_true] at hall; have h1 := hall a (mem_listZ5 a)
  rw [List.all_eq_true] at h1; have h2 := h1 b (mem_listZ5 b)
  rw [List.all_eq_true] at h2; have h3 := h2 c (mem_listZ5 c)
  simp only [h, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at h3
  rcases h3 with ⟨ε, hε_mem, hmem⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hε_mem
  exact ⟨ε, hε_mem, hmem⟩

private lemma zmod5_col0_sign_exists (a : ZMod 5) :
    ∃ s0 : ZMod 5, (s0 = 1 ∨ s0 = 4) ∧
      ((s0 * a).val = 0 ∨ (s0 * a).val = 1 ∨ (s0 * a).val = 2) := by
  fin_cases a
  · exact ⟨1, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨1, Or.inl rfl, Or.inr (Or.inl rfl)⟩
  · exact ⟨1, Or.inl rfl, Or.inr (Or.inr rfl)⟩
  · exact ⟨4, Or.inr rfl, Or.inr (Or.inr rfl)⟩
  · exact ⟨4, Or.inr rfl, Or.inr (Or.inl rfl)⟩

private lemma projLine3_scalar_bool :
    (listZ5.all fun a ↦ listZ5.all fun b ↦ listZ5.all fun c ↦
      if a = 0 ∧ b = 0 ∧ c = 0 then true
      else listZ5.any fun s ↦
        decide (s ≠ 0) &&
          decide (projLine3 (a.val, b.val, c.val) = ((s * a).val, (s * b).val, (s * c).val))) =
      true := by
  decide

private lemma projLine3_vec3ToNat_eq_imp (u v : Fin 3 → ZMod 5)
    (hu : ∃ c : Fin 3, u c ≠ 0) (hv : ∃ c : Fin 3, v c ≠ 0)
    (heq : projLine3 (vec3ToNat v) = projLine3 (vec3ToNat u)) :
    ∃ lam : ZMod 5, lam ≠ 0 ∧ ∀ c : Fin 3, v c = lam * u c := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hu_not0 : ¬ (u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0) := by
    rintro ⟨h0, h1, h2⟩; rcases hu with ⟨c, hc⟩
    rcases fin3_cases c with rfl | rfl | rfl
    · exact hc h0
    · exact hc h1
    · exact hc h2
  have hv_not0 : ¬ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) := by
    rintro ⟨h0, h1, h2⟩; rcases hv with ⟨c, hc⟩
    rcases fin3_cases c with rfl | rfl | rfl
    · exact hc h0
    · exact hc h1
    · exact hc h2
  have hget : ∀ w : Fin 3 → ZMod 5, ¬ (w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0) →
      ∃ s : ZMod 5, s ≠ 0 ∧
        projLine3 (vec3ToNat w) = ((s * w 0).val, (s * w 1).val, (s * w 2).val) := by
    intro w hw
    have hall := projLine3_scalar_bool
    rw [List.all_eq_true] at hall; have h1 := hall (w 0) (mem_listZ5 _)
    rw [List.all_eq_true] at h1; have h2 := h1 (w 1) (mem_listZ5 _)
    rw [List.all_eq_true] at h2; have h3 := h2 (w 2) (mem_listZ5 _)
    simp only [hw, ↓reduceIte, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h3
    rcases h3 with ⟨s, _, hs_nz, hproj⟩
    exact ⟨s, hs_nz, hproj⟩
  rcases hget u hu_not0 with ⟨su, hsu_nz, hpu⟩
  rcases hget v hv_not0 with ⟨sv, hsv_nz, hpv⟩
  rw [hpu, hpv] at heq
  have hval_inj : ∀ x y : ZMod 5, x.val = y.val → x = y := fun x y h ↦
    ZMod.val_injective 5 h
  have h0 : sv * v 0 = su * u 0 := hval_inj _ _ (congrArg Prod.fst heq)
  have h1 : sv * v 1 = su * u 1 := hval_inj _ _ (congrArg (fun p ↦ p.2.1) heq)
  have h2 : sv * v 2 = su * u 2 := hval_inj _ _ (congrArg (fun p ↦ p.2.2) heq)
  refine ⟨sv⁻¹ * su, mul_ne_zero (inv_ne_zero hsv_nz) hsu_nz, fun c ↦ ?_⟩
  have hsc : sv * v c = su * u c := by
    rcases fin3_cases c with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
  calc
    v c = sv⁻¹ * (sv * v c) := by rw [← mul_assoc, inv_mul_cancel₀ hsv_nz, one_mul]
    _ = (sv⁻¹ * su) * u c := by rw [hsc, mul_assoc]

private lemma isGood123_of_mem_123 {u : ℕ} (hu : u ∈ ([1, 2, 3] : List ℕ)) :
    isGood123 (u : ZMod 5) = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> decide

private lemma nz_zmod5_of_mem_1234 {u : ℕ} (hu : u ∈ ([1, 2, 3, 4] : List ℕ)) :
    (u : ZMod 5) ≠ 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> decide

private lemma zmod5_2x2_box_hit (a b c d : ZMod 5)
    (hr0 : ¬ (a = 0 ∧ b = 0)) (hr1 : ¬ (c = 0 ∧ d = 0))
    (hc0 : ¬ (a = 0 ∧ c = 0)) (hc1 : ¬ (b = 0 ∧ d = 0))
    (q0 q1 : ZMod 5) :
    ∃ y1 y2 : ZMod 5, y1 ≠ 0 ∧ y2 ≠ 0 ∧
      isGood123 (a * y1 + b * y2 + q0) = true ∧
      isGood123 (c * y1 + d * y2 + q1) = true := by
  have hall := f5_2x2_box_ok
  rw [List.all_eq_true] at hall; have h1 := hall a.val (mem_list5_val a)
  rw [List.all_eq_true] at h1; have h2 := h1 b.val (mem_list5_val b)
  rw [List.all_eq_true] at h2; have h3 := h2 c.val (mem_list5_val c)
  rw [List.all_eq_true] at h3; have h4 := h3 d.val (mem_list5_val d)
  have hcond : ¬ ((a.val = 0 ∧ b.val = 0) ∨ (c.val = 0 ∧ d.val = 0) ∨
      (a.val = 0 ∧ c.val = 0) ∨ (b.val = 0 ∧ d.val = 0)) := by
    simp only [zmod5_val_eq_zero_iff]; tauto
  simp only [hcond, ↓reduceIte] at h4
  have hacc := of_decide_eq_true h4
  let t0 : ZMod 5 := -q0
  let t1 : ZMod 5 := -q1
  have hbit : full25Mask.testBit (5 * t0.val + t1.val) = true :=
    full25Mask_bit_ok t0.val t0.val_lt t1.val t1.val_lt
  rw [← hacc] at hbit
  rcases testBit_foldl2_or [1, 2, 3, 4] [1, 2, 3, 4] _ _ hbit with
    ⟨y1n, hy1_mem, y2n, hy2_mem, hy2_bit⟩
  let p0 : ZMod 5 := a * (y1n : ZMod 5) + b * (y2n : ZMod 5)
  let p1 : ZMod 5 := c * (y1n : ZMod 5) + d * (y2n : ZMod 5)
  have hp0_val : (a.val * y1n + b.val * y2n) % 5 = p0.val := by
    dsimp [p0]
    have h : ((a.val * y1n + b.val * y2n : ℕ) : ZMod 5) =
        a * (y1n : ZMod 5) + b * (y2n : ZMod 5) := by push_cast; simp
    rw [← h, ZMod.val_natCast]
  have hp1_val : (c.val * y1n + d.val * y2n) % 5 = p1.val := by
    dsimp [p1]
    have h : ((c.val * y1n + d.val * y2n : ℕ) : ZMod 5) =
        c * (y1n : ZMod 5) + d * (y2n : ZMod 5) := by push_cast; simp
    rw [← h, ZMod.val_natCast]
  rw [hp0_val, hp1_val,
    mask2D_bit_iff p0.val p0.val_lt p1.val p1.val_lt t0.val t0.val_lt t1.val t1.val_lt]
    at hy2_bit
  rcases of_decide_eq_true hy2_bit with ⟨hb0a, hb0b, hb1a, hb1b⟩
  have hg0 := isGood123_of_sub_mod p0 t0 ⟨hb0a, hb0b⟩
  have hg1 := isGood123_of_sub_mod p1 t1 ⟨hb1a, hb1b⟩
  have hsub0 : p0 - t0 = a * (y1n : ZMod 5) + b * (y2n : ZMod 5) + q0 := by
    dsimp [p0, t0]; ring
  have hsub1 : p1 - t1 = c * (y1n : ZMod 5) + d * (y2n : ZMod 5) + q1 := by
    dsimp [p1, t1]; ring
  rw [hsub0] at hg0; rw [hsub1] at hg1
  exact ⟨(y1n : ZMod 5), (y2n : ZMod 5),
    nz_zmod5_of_mem_1234 hy1_mem, nz_zmod5_of_mem_1234 hy2_mem, hg0, hg1⟩

private lemma zmod5_2x3_norm_hit (a0 b0 r10 r11 r12 : ZMod 5)
    (hr1_mem : (r10.val, r11.val, r12.val) ∈ sign62Nat)
    (hc0 : ¬ (a0 = 0 ∧ r10 = 0)) (hc1 : ¬ (b0 = 0 ∧ r11 = 0))
    (c0 c1 : ZMod 5) :
    ∃ (u0 u1 y2 : ZMod 5),
      isGood123 u0 = true ∧ isGood123 u1 = true ∧ y2 ≠ 0 ∧
      isGood123 (a0 * u0 + b0 * u1 + y2 + c0) = true ∧
      isGood123 (r10 * u0 + r11 * u1 + r12 * y2 + c1) = true := by
  have hall := f5_s2_2x3_ok
  rw [List.all_eq_true] at hall; have h1 := hall a0.val (mem_list5_val a0)
  rw [List.all_eq_true] at h1; have h2 := h1 b0.val (mem_list5_val b0)
  rw [List.all_eq_true] at h2; have h3 := h2 (r10.val, r11.val, r12.val) hr1_mem
  have hcond : ¬ ((a0.val = 0 ∧ r10.val = 0) ∨ (b0.val = 0 ∧ r11.val = 0)) := by
    simp only [zmod5_val_eq_zero_iff]; tauto
  simp only [hcond, ↓reduceIte] at h3
  have hacc := of_decide_eq_true h3
  let t0 : ZMod 5 := -c0
  let t1 : ZMod 5 := -c1
  have hbit : full25Mask.testBit (5 * t0.val + t1.val) = true :=
    full25Mask_bit_ok t0.val t0.val_lt t1.val t1.val_lt
  rw [← hacc] at hbit
  rcases testBit_foldl3_or [1, 2, 3] [1, 2, 3] [1, 2, 3, 4] _ _ hbit with
    ⟨u0n, hu0, u1n, hu1, y2n, hy2, hgb⟩
  let p0 : ZMod 5 := a0 * (u0n : ZMod 5) + b0 * (u1n : ZMod 5) + (y2n : ZMod 5)
  let p1 : ZMod 5 := r10 * (u0n : ZMod 5) + r11 * (u1n : ZMod 5) + r12 * (y2n : ZMod 5)
  have hp0_val : (a0.val * u0n + b0.val * u1n + 1 * y2n) % 5 = p0.val := by
    dsimp [p0]
    have h : ((a0.val * u0n + b0.val * u1n + 1 * y2n : ℕ) : ZMod 5) =
        a0 * (u0n : ZMod 5) + b0 * (u1n : ZMod 5) + (y2n : ZMod 5) := by push_cast; simp
    rw [← h, ZMod.val_natCast]
  have hp1_val : (r10.val * u0n + r11.val * u1n + r12.val * y2n) % 5 = p1.val := by
    dsimp [p1]
    have h : ((r10.val * u0n + r11.val * u1n + r12.val * y2n : ℕ) : ZMod 5) =
        r10 * (u0n : ZMod 5) + r11 * (u1n : ZMod 5) + r12 * (y2n : ZMod 5) := by push_cast; simp
    rw [← h, ZMod.val_natCast]
  dsimp only at hgb
  rw [hp0_val, hp1_val,
    mask2D_bit_iff p0.val p0.val_lt p1.val p1.val_lt t0.val t0.val_lt t1.val t1.val_lt] at hgb
  rcases of_decide_eq_true hgb with ⟨hb0a, hb0b, hb1a, hb1b⟩
  have hg0 := isGood123_of_sub_mod p0 t0 ⟨hb0a, hb0b⟩
  have hg1 := isGood123_of_sub_mod p1 t1 ⟨hb1a, hb1b⟩
  have hsub0 : p0 - t0 = a0 * (u0n : ZMod 5) + b0 * (u1n : ZMod 5) + (y2n : ZMod 5) + c0 := by
    dsimp [p0, t0]; ring
  have hsub1 : p1 - t1 =
      r10 * (u0n : ZMod 5) + r11 * (u1n : ZMod 5) + r12 * (y2n : ZMod 5) + c1 := by
    dsimp [p1, t1]; ring
  rw [hsub0] at hg0; rw [hsub1] at hg1
  exact ⟨(u0n : ZMod 5), (u1n : ZMod 5), (y2n : ZMod 5),
    isGood123_of_mem_123 hu0, isGood123_of_mem_123 hu1, nz_zmod5_of_mem_1234 hy2, hg0, hg1⟩

private lemma zmod5_2x3_box_hit (R : Fin 2 → Fin 3 → ZMod 5)
    (hrow : ∀ i : Fin 2, ∃ c : Fin 3, R i c ≠ 0)
    (hcol : ∀ c : Fin 3, ∃ i : Fin 2, R i c ≠ 0)
    (q0 q1 b0 b1 : ZMod 5) :
    ∃ y0 y1 y2 : ZMod 5,
      isGood123 (y0 + q0) = true ∧ isGood123 (y1 + q1) = true ∧ y2 ≠ 0 ∧
      isGood123 (R 0 0 * y0 + R 0 1 * y1 + R 0 2 * y2 + b0) = true ∧
      isGood123 (R 1 0 * y0 + R 1 1 * y1 + R 1 2 * y2 + b1) = true := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcore : ∀ (R' : Fin 2 → Fin 3 → ZMod 5) (b0' b1' : ZMod 5),
      R' 0 2 ≠ 0 → (∃ c : Fin 3, R' 1 c ≠ 0) →
      (∀ c : Fin 3, ∃ i : Fin 2, R' i c ≠ 0) →
      ∃ y0 y1 y2 : ZMod 5,
        isGood123 (y0 + q0) = true ∧ isGood123 (y1 + q1) = true ∧ y2 ≠ 0 ∧
        isGood123 (R' 0 0 * y0 + R' 0 1 * y1 + R' 0 2 * y2 + b0') = true ∧
        isGood123 (R' 1 0 * y0 + R' 1 1 * y1 + R' 1 2 * y2 + b1') = true := by
    intro R' b0' b1' h02 hr1_nz hcol'
    let s2 : ZMod 5 := (R' 0 2)⁻¹
    have hs2_nz : s2 ≠ 0 := inv_ne_zero h02
    have hr1_not0 : ¬ (R' 1 0 = 0 ∧ R' 1 1 = 0 ∧ R' 1 2 * s2 = 0) := by
      rintro ⟨h10, h11, h12s⟩
      rcases hr1_nz with ⟨c, hc⟩
      rcases fin3_cases c with rfl | rfl | rfl
      · exact hc h10
      · exact hc h11
      · exact hc ((mul_eq_zero.mp h12s).resolve_right hs2_nz)
    rcases sign_norm_vec3_exists (R' 1 0) (R' 1 1) (R' 1 2 * s2) hr1_not0 with
      ⟨ε, hε_14, hmem62⟩
    have hε_nz : ε ≠ 0 := by
      rcases hε_14 with rfl | rfl
      · exact one_ne_zero_zmod5
      · exact four_ne_zero_zmod5
    have hc0' : ¬ (R' 0 0 = 0 ∧ ε * R' 1 0 = 0) := by
      rintro ⟨h00, h10⟩
      rcases hcol' 0 with ⟨i, hi⟩
      rcases fin2_cases i with rfl | rfl
      · exact hi h00
      · exact hi ((mul_eq_zero.mp h10).resolve_left hε_nz)
    have hc1' : ¬ (R' 0 1 = 0 ∧ ε * R' 1 1 = 0) := by
      rintro ⟨h01, h11⟩
      rcases hcol' 1 with ⟨i, hi⟩
      rcases fin2_cases i with rfl | rfl
      · exact hi h01
      · exact hi ((mul_eq_zero.mp h11).resolve_left hε_nz)
    let c0_sh : ZMod 5 := b0' - R' 0 0 * q0 - R' 0 1 * q1
    let c1_raw : ZMod 5 := b1' - R' 1 0 * q0 - R' 1 1 * q1
    let c1_sh : ZMod 5 := if ε = 1 then c1_raw else 4 - c1_raw
    rcases zmod5_2x3_norm_hit (R' 0 0) (R' 0 1)
        (ε * R' 1 0) (ε * R' 1 1) (ε * (R' 1 2 * s2)) hmem62 hc0' hc1' c0_sh c1_sh with
      ⟨u0, u1, w2, hu0, hu1, hw2_nz, hg0, hg1⟩
    refine ⟨u0 - q0, u1 - q1, s2 * w2, ?_, ?_, mul_ne_zero hs2_nz hw2_nz, ?_, ?_⟩
    · simpa [sub_add_cancel] using hu0
    · simpa [sub_add_cancel] using hu1
    · have heq : R' 0 0 * (u0 - q0) + R' 0 1 * (u1 - q1) + R' 0 2 * (s2 * w2) + b0' =
          R' 0 0 * u0 + R' 0 1 * u1 + w2 + c0_sh := by
        dsimp [c0_sh, s2]
        have hmul : R' 0 2 * ((R' 0 2)⁻¹ * w2) = w2 := by
          rw [← mul_assoc, mul_inv_cancel₀ h02, one_mul]
        rw [hmul]; ring
      rwa [heq]
    · rcases hε_14 with hε | hε
      · dsimp [c1_sh] at hg1
        rw [hε] at hg1
        simp only [↓reduceIte, one_mul] at hg1
        have heq : R' 1 0 * (u0 - q0) + R' 1 1 * (u1 - q1) + R' 1 2 * (s2 * w2) + b1' =
            R' 1 0 * u0 + R' 1 1 * u1 + (R' 1 2 * s2) * w2 + c1_raw := by
          dsimp [c1_raw]; ring
        rwa [heq]
      · dsimp [c1_sh] at hg1
        rw [hε] at hg1
        simp only [four_ne_one_zmod5, ↓reduceIte] at hg1
        have heq : (4 : ZMod 5) * R' 1 0 * u0 + 4 * R' 1 1 * u1 +
            4 * (R' 1 2 * s2) * w2 + (4 - c1_raw) =
            4 - (R' 1 0 * (u0 - q0) + R' 1 1 * (u1 - q1) + R' 1 2 * (s2 * w2) + b1') := by
          dsimp [c1_raw]
          rw [four_eq_neg_one_zmod5]
          ring
        rw [heq, isGood123_four_sub] at hg1
        exact hg1
  by_cases h02 : R 0 2 ≠ 0
  · exact hcore R b0 b1 h02 (hrow 1) hcol
  · have h02' : R 0 2 = 0 := Classical.not_not.mp h02
    have h12 : R 1 2 ≠ 0 := by
      rcases hcol 2 with ⟨i, hi⟩
      rcases fin2_cases i with rfl | rfl
      · exact False.elim (hi h02')
      · exact hi
    let Rswap : Fin 2 → Fin 3 → ZMod 5 := fun i c ↦ if i = 0 then R 1 c else R 0 c
    have hcol_sw : ∀ c : Fin 3, ∃ i : Fin 2, Rswap i c ≠ 0 := by
      intro c; rcases hcol c with ⟨i, hi⟩
      rcases fin2_cases i with rfl | rfl
      · exact ⟨1, by simpa [Rswap] using hi⟩
      · exact ⟨0, by simpa [Rswap] using hi⟩
    rcases hcore Rswap b1 b0 (by simpa [Rswap] using h12) (by simpa [Rswap] using hrow 0)
        hcol_sw with ⟨y0, y1, y2, hy0, hy1, hy2, hg1, hg0⟩
    exact ⟨y0, y1, y2, hy0, hy1, hy2, by simpa [Rswap] using hg0, by simpa [Rswap] using hg1⟩

private lemma isE1Row_vec3ToNat_iff (v : Fin 3 → ZMod 5) :
    isE1Row (vec3ToNat v) = true ↔ (v 0 = 0 ∧ v 2 = 0) := by
  dsimp [isE1Row, vec3ToNat]
  simp

private lemma isE2Row_vec3ToNat_iff (v : Fin 3 → ZMod 5) :
    isE2Row (vec3ToNat v) = true ↔ (v 0 = 0 ∧ v 1 = 0) := by
  dsimp [isE2Row, vec3ToNat]
  simp

private lemma zmod5_of_check3x3CubeNat (R' : Fin 3 → Fin 3 → ZMod 5)
    (hchk : check3x3CubeNat (vec3ToNat (R' 0)) (vec3ToNat (R' 1)) (vec3ToNat (R' 2)) = true)
    (c : Fin 3 → ZMod 5) :
    ∃ (u0 w1 w2 : ZMod 5),
      isGood123 u0 = true ∧ w1 ≠ 0 ∧ w2 ≠ 0 ∧
      ∀ i : Fin 3, isGood123 (R' i 0 * u0 + R' i 1 * w1 + R' i 2 * w2 + c i) = true := by
  have hacc := of_decide_eq_true hchk
  let t : Fin 3 → ZMod 5 := fun i ↦ -c i
  have hbit : full125Mask.testBit (25 * (t 0).val + 5 * (t 1).val + (t 2).val) = true :=
    full125Mask_bit_ok (t 0).val (t 0).val_lt (t 1).val (t 1).val_lt (t 2).val (t 2).val_lt
  rw [← hacc] at hbit
  rcases testBit_foldl3_or [1, 2, 3] [1, 2, 3, 4] [1, 2, 3, 4] _ _ hbit with
    ⟨u0n, hu0, w1n, hw1, w2n, hw2, hgb⟩
  let p : Fin 3 → ZMod 5 := fun i ↦
    R' i 0 * (u0n : ZMod 5) + R' i 1 * (w1n : ZMod 5) + R' i 2 * (w2n : ZMod 5)
  have hp_val : ∀ i : Fin 3,
      ((R' i 0).val * u0n + (R' i 1).val * w1n + (R' i 2).val * w2n) % 5 = (p i).val := by
    intro i
    dsimp [p]
    have h : (((R' i 0).val * u0n + (R' i 1).val * w1n + (R' i 2).val * w2n : ℕ) : ZMod 5) =
        R' i 0 * (u0n : ZMod 5) + R' i 1 * (w1n : ZMod 5) + R' i 2 * (w2n : ZMod 5) := by
      push_cast; simp
    rw [← h, ZMod.val_natCast]
  dsimp [vec3ToNat] at hgb
  rw [hp_val 0, hp_val 1, hp_val 2,
    mask3D_bit_iff (p 0).val (p 0).val_lt (p 1).val (p 1).val_lt (p 2).val (p 2).val_lt
      (t 0).val (t 0).val_lt (t 1).val (t 1).val_lt (t 2).val (t 2).val_lt] at hgb
  rcases of_decide_eq_true hgb with ⟨h0a, h0b, h1a, h1b, h2a, h2b⟩
  refine ⟨(u0n : ZMod 5), (w1n : ZMod 5), (w2n : ZMod 5),
    isGood123_of_mem_123 hu0, nz_zmod5_of_mem_1234 hw1, nz_zmod5_of_mem_1234 hw2, ?_⟩
  intro i
  have hgi : isGood123 (p i - t i) = true := by
    rcases fin3_cases i with rfl | rfl | rfl
    · exact isGood123_of_sub_mod (p 0) (t 0) ⟨h0a, h0b⟩
    · exact isGood123_of_sub_mod (p 1) (t 1) ⟨h1a, h1b⟩
    · exact isGood123_of_sub_mod (p 2) (t 2) ⟨h2a, h2b⟩
  have hsub : p i - t i =
      R' i 0 * (u0n : ZMod 5) + R' i 1 * (w1n : ZMod 5) + R' i 2 * (w2n : ZMod 5) + c i := by
    dsimp [p, t]; ring
  rwa [hsub] at hgi

private lemma bool_three_count_ge_two {b0 b1 b2 : Bool}
    (h : 2 ≤ (if b0 = true then 1 else 0) + (if b1 = true then 1 else 0) +
      (if b2 = true then 1 else 0)) :
    (b0 = true ∧ b1 = true) ∨ (b0 = true ∧ b2 = true) ∨ (b1 = true ∧ b2 = true) := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp at h ⊢

private lemma isExc3x3_false_of_transformed (R : Fin 3 → Fin 3 → ZMod 5)
    (hrow : ∀ i : Fin 3, ∃ c : Fin 3, R i c ≠ 0)
    (hcol : ∀ c : Fin 3, ∃ i : Fin 3, R i c ≠ 0)
    (hnot_two_e1 : ∀ i1 i2 : Fin 3, i1 ≠ i2 →
      ¬ ((R i1 0 = 0 ∧ R i1 2 = 0) ∧ (R i2 0 = 0 ∧ R i2 2 = 0)))
    (hnot_two_e2 : ∀ i1 i2 : Fin 3, i1 ≠ i2 →
      ¬ ((R i1 0 = 0 ∧ R i1 1 = 0) ∧ (R i2 0 = 0 ∧ R i2 1 = 0)))
    (hnot_all_prop : ¬ ∃ (lam1 lam2 : ZMod 5), lam1 ≠ 0 ∧ lam2 ≠ 0 ∧
      (∀ c : Fin 3, R 1 c = lam1 * R 0 c) ∧ (∀ c : Fin 3, R 2 c = lam2 * R 0 c))
    (π : Equiv.Perm (Fin 3))
    (ε s : Fin 3 → ZMod 5)
    (hε_nz : ∀ i : Fin 3, ε i ≠ 0) (hs_nz : ∀ c : Fin 3, s c ≠ 0) :
    let R' : Fin 3 → Fin 3 → ZMod 5 := fun i c ↦ ε i * s c * R (π i) c
    isExc3x3 (vec3ToNat (R' 0)) (vec3ToNat (R' 1)) (vec3ToNat (R' 2)) = false := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro R'
  have hzero_iff : ∀ i c : Fin 3, R' i c = 0 ↔ R (π i) c = 0 := by
    intro i c
    dsimp [R']
    rw [mul_assoc, mul_eq_zero, mul_eq_zero]
    simp [hε_nz i, hs_nz c]
  by_contra htrue
  have hex : isExc3x3 (vec3ToNat (R' 0)) (vec3ToNat (R' 1)) (vec3ToNat (R' 2)) = true :=
    Bool.eq_true_of_not_eq_false htrue
  unfold isExc3x3 at hex
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hex
  rcases hex with (((((hzc0 | hzc1) | hzc2) | he1) | he2) | hallp)
  · rcases hcol 0 with ⟨i, hi⟩
    have hj : R' (π.symm i) 0 = 0 := by
      rcases fin3_cases (π.symm i) with h | h | h <;> rw [h]
      · exact (zmod5_val_eq_zero_iff _).mp hzc0.1
      · exact (zmod5_val_eq_zero_iff _).mp hzc0.2.1
      · exact (zmod5_val_eq_zero_iff _).mp hzc0.2.2
    exact hi (by simpa using (hzero_iff (π.symm i) 0).mp hj)
  · rcases hcol 1 with ⟨i, hi⟩
    have hj : R' (π.symm i) 1 = 0 := by
      rcases fin3_cases (π.symm i) with h | h | h <;> rw [h]
      · exact (zmod5_val_eq_zero_iff _).mp hzc1.1
      · exact (zmod5_val_eq_zero_iff _).mp hzc1.2.1
      · exact (zmod5_val_eq_zero_iff _).mp hzc1.2.2
    exact hi (by simpa using (hzero_iff (π.symm i) 1).mp hj)
  · rcases hcol 2 with ⟨i, hi⟩
    have hj : R' (π.symm i) 2 = 0 := by
      rcases fin3_cases (π.symm i) with h | h | h <;> rw [h]
      · exact (zmod5_val_eq_zero_iff _).mp hzc2.1
      · exact (zmod5_val_eq_zero_iff _).mp hzc2.2.1
      · exact (zmod5_val_eq_zero_iff _).mp hzc2.2.2
    exact hi (by simpa using (hzero_iff (π.symm i) 2).mp hj)
  · have hpair : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧
        isE1Row (vec3ToNat (R' j1)) = true ∧ isE1Row (vec3ToNat (R' j2)) = true := by
      rcases bool_three_count_ge_two he1 with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
      · exact ⟨0, 1, by decide, h0, h1⟩
      · exact ⟨0, 2, by decide, h0, h2⟩
      · exact ⟨1, 2, by decide, h1, h2⟩
    rcases hpair with ⟨j1, j2, hj_ne, hj1, hj2⟩
    rw [isE1Row_vec3ToNat_iff] at hj1 hj2
    rw [hzero_iff, hzero_iff] at hj1 hj2
    exact hnot_two_e1 (π j1) (π j2) (π.injective.ne hj_ne) ⟨hj1, hj2⟩
  · have hpair : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧
        isE2Row (vec3ToNat (R' j1)) = true ∧ isE2Row (vec3ToNat (R' j2)) = true := by
      rcases bool_three_count_ge_two he2 with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
      · exact ⟨0, 1, by decide, h0, h1⟩
      · exact ⟨0, 2, by decide, h0, h2⟩
      · exact ⟨1, 2, by decide, h1, h2⟩
    rcases hpair with ⟨j1, j2, hj_ne, hj1, hj2⟩
    rw [isE2Row_vec3ToNat_iff] at hj1 hj2
    rw [hzero_iff, hzero_iff] at hj1 hj2
    exact hnot_two_e2 (π j1) (π j2) (π.injective.ne hj_ne) ⟨hj1, hj2⟩
  · have hr'_nz : ∀ j : Fin 3, ∃ c : Fin 3, R' j c ≠ 0 := by
      intro j; rcases hrow (π j) with ⟨c, hc⟩
      exact ⟨c, fun h0 ↦ hc ((hzero_iff j c).mp h0)⟩
    rcases hallp with ⟨hp1, hp2⟩
    rcases projLine3_vec3ToNat_eq_imp (R' 0) (R' 1) (hr'_nz 0) (hr'_nz 1) hp1 with
      ⟨μ1, hμ1_nz, hμ1⟩
    rcases projLine3_vec3ToNat_eq_imp (R' 0) (R' 2) (hr'_nz 0) (hr'_nz 2) hp2 with
      ⟨μ2, hμ2_nz, hμ2⟩
    let ν : Fin 3 → ZMod 5 := ![1, μ1, μ2]
    have hν_nz : ∀ j : Fin 3, ν j ≠ 0 := by
      intro j
      rcases fin3_cases j with rfl | rfl | rfl
      · exact one_ne_zero_zmod5
      · exact hμ1_nz
      · exact hμ2_nz
    have hR'_prop : ∀ j c : Fin 3, R' j c = ν j * R' 0 c := by
      intro j c
      rcases fin3_cases j with rfl | rfl | rfl
      · simp [ν]
      · exact hμ1 c
      · exact hμ2 c
    let τ : Fin 3 → ZMod 5 := fun i ↦ ν (π.symm i) * ε 0 * (ε (π.symm i))⁻¹
    have hτ_nz : ∀ i : Fin 3, τ i ≠ 0 := fun i ↦
      mul_ne_zero (mul_ne_zero (hν_nz _) (hε_nz 0)) (inv_ne_zero (hε_nz _))
    have hR_prop : ∀ i c : Fin 3, R i c = τ i * R (π 0) c := by
      intro i c
      have hj := hR'_prop (π.symm i) c
      dsimp [R'] at hj
      rw [Equiv.apply_symm_apply] at hj
      have hsc : ε (π.symm i) * R i c = ν (π.symm i) * ε 0 * R (π 0) c := by
        apply mul_right_cancel₀ (hs_nz c)
        calc
          (ε (π.symm i) * R i c) * s c = ε (π.symm i) * s c * R i c := by ring
          _ = ν (π.symm i) * (ε 0 * s c * R (π 0) c) := hj
          _ = (ν (π.symm i) * ε 0 * R (π 0) c) * s c := by ring
      calc
        R i c = (ε (π.symm i))⁻¹ * (ε (π.symm i) * R i c) := by
          rw [← mul_assoc, inv_mul_cancel₀ (hε_nz _), one_mul]
        _ = τ i * R (π 0) c := by rw [hsc]; dsimp [τ]; ring
    apply hnot_all_prop
    refine ⟨τ 1 * (τ 0)⁻¹, τ 2 * (τ 0)⁻¹,
      mul_ne_zero (hτ_nz 1) (inv_ne_zero (hτ_nz 0)),
      mul_ne_zero (hτ_nz 2) (inv_ne_zero (hτ_nz 0)), ?_, ?_⟩
    · intro c
      rw [hR_prop 1 c, hR_prop 0 c]
      calc
        τ 1 * R (π 0) c = (τ 1 * ((τ 0)⁻¹ * τ 0)) * R (π 0) c := by
          rw [inv_mul_cancel₀ (hτ_nz 0), mul_one]
        _ = (τ 1 * (τ 0)⁻¹) * (τ 0 * R (π 0) c) := by ring
    · intro c
      rw [hR_prop 2 c, hR_prop 0 c]
      calc
        τ 2 * R (π 0) c = (τ 2 * ((τ 0)⁻¹ * τ 0)) * R (π 0) c := by
          rw [inv_mul_cancel₀ (hτ_nz 0), mul_one]
        _ = (τ 2 * (τ 0)⁻¹) * (τ 0 * R (π 0) c) := by ring

private lemma lift_3x3_equiv (R : Fin 3 → Fin 3 → ZMod 5)
    (π : Equiv.Perm (Fin 3)) (ε s : Fin 3 → ZMod 5)
    (hε14 : ∀ i : Fin 3, ε i = 1 ∨ ε i = 4)
    (hs0_14 : s 0 = 1 ∨ s 0 = 4) (hs1_nz : s 1 ≠ 0) (hs2_nz : s 2 ≠ 0)
    (hchk : check3x3CubeNat
      (vec3ToNat (fun c ↦ ε 0 * s c * R (π 0) c))
      (vec3ToNat (fun c ↦ ε 1 * s c * R (π 1) c))
      (vec3ToNat (fun c ↦ ε 2 * s c * R (π 2) c)) = true)
    (q0 : ZMod 5) (b : Fin 3 → ZMod 5) :
    ∃ (y0 y1 y2 : ZMod 5),
      isGood123 (y0 + q0) = true ∧ y1 ≠ 0 ∧ y2 ≠ 0 ∧
      ∀ i : Fin 3, isGood123 (R i 0 * y0 + R i 1 * y1 + R i 2 * y2 + b i) = true := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let R' : Fin 3 → Fin 3 → ZMod 5 := fun i c ↦ ε i * s c * R (π i) c
  let sh0 : ZMod 5 := if s 0 = 1 then -q0 else 4 - q0
  let c_raw : Fin 3 → ZMod 5 := fun j ↦ b (π j) + R (π j) 0 * sh0
  let c : Fin 3 → ZMod 5 := fun j ↦ if ε j = 1 then c_raw j else 4 - c_raw j
  rcases zmod5_of_check3x3CubeNat R' hchk c with ⟨u0, w1, w2, hu0, hw1_nz, hw2_nz, hg⟩
  let u0_sh : ZMod 5 := if s 0 = 1 then u0 else 4 - u0
  let y0 : ZMod 5 := u0_sh - q0
  let y1 : ZMod 5 := s 1 * w1
  let y2 : ZMod 5 := s 2 * w2
  refine ⟨y0, y1, y2, ?_, mul_ne_zero hs1_nz hw1_nz, mul_ne_zero hs2_nz hw2_nz, ?_⟩
  · have hadd : y0 + q0 = u0_sh := sub_add_cancel u0_sh q0
    rw [hadd]
    rcases hs0_14 with hs0 | hs0
    · dsimp [u0_sh]; simp only [hs0, ↓reduceIte]; exact hu0
    · dsimp [u0_sh]; rw [hs0]; simp only [four_ne_one_zmod5, ↓reduceIte]
      rw [isGood123_four_sub]; exact hu0
  · intro i
    let j := π.symm i
    have hgj := hg j
    have hy0_term : ∀ a : ZMod 5, a * y0 = (s 0 * a) * u0 + a * sh0 := by
      intro a
      rcases hs0_14 with hs0 | hs0
      · dsimp [y0, u0_sh, sh0]; rw [hs0]; simp only [↓reduceIte]; ring
      · dsimp [y0, u0_sh, sh0]; rw [hs0]; simp only [four_ne_one_zmod5, ↓reduceIte]
        rw [four_eq_neg_one_zmod5]; ring
    have hsum_raw : R (π j) 0 * y0 + R (π j) 1 * y1 + R (π j) 2 * y2 + b (π j) =
        (s 0 * R (π j) 0) * u0 + (s 1 * R (π j) 1) * w1 + (s 2 * R (π j) 2) * w2 + c_raw j := by
      rw [hy0_term (R (π j) 0)]
      dsimp [y1, y2, c_raw]
      ring
    have hgood_pj : isGood123 (R (π j) 0 * y0 + R (π j) 1 * y1 + R (π j) 2 * y2 + b (π j)) =
        true := by
      rcases hε14 j with hε | hε
      · dsimp [R', c] at hgj
        rw [hε] at hgj
        simp only [↓reduceIte, one_mul] at hgj
        rw [hsum_raw]; exact hgj
      · dsimp [R', c] at hgj
        rw [hε] at hgj
        simp only [four_ne_one_zmod5, ↓reduceIte] at hgj
        have h4_eq : (4 : ZMod 5) * s 0 * R (π j) 0 * u0 +
            4 * s 1 * R (π j) 1 * w1 + 4 * s 2 * R (π j) 2 * w2 + (4 - c_raw j) =
            4 - ((s 0 * R (π j) 0) * u0 + (s 1 * R (π j) 1) * w1 +
              (s 2 * R (π j) 2) * w2 + c_raw j) := by
          rw [four_eq_neg_one_zmod5]; ring
        rw [h4_eq, isGood123_four_sub, ← hsum_raw] at hgj
        exact hgj
    simpa [j] using hgood_pj

private lemma caseA_lookup (a0 : ℕ) (ha0 : a0 = 0 ∨ a0 = 1 ∨ a0 = 2)
    {r1 r2 : Vec3Nat} (hr1 : r1 ∈ sign60Nat) (hr2 : r2 ∈ sign60Nat) :
    (isExc3x3 (a0, 1, 1) r1 r2 = false → check3x3CubeNat (a0, 1, 1) r1 r2 = true) ∨
    (isExc3x3 (a0, 1, 1) r2 r1 = false → check3x3CubeNat (a0, 1, 1) r2 r1 = true) := by
  have hstep : ∀ c : ℕ,
      allUnorderedPairsVec
        (fun u v ↦ if isExc3x3 (c, 1, 1) u v then true else check3x3CubeNat (c, 1, 1) u v)
        sign60Nat = true →
      (isExc3x3 (c, 1, 1) r1 r2 = false → check3x3CubeNat (c, 1, 1) r1 r2 = true) ∨
      (isExc3x3 (c, 1, 1) r2 r1 = false → check3x3CubeNat (c, 1, 1) r2 r1 = true) := by
    intro c hall
    rcases of_allUnorderedPairsVec hall hr1 hr2 with h12 | h21
    · left; intro hf; rw [hf] at h12; simpa using h12
    · right; intro hf; rw [hf] at h21; simpa using h21
  rcases ha0 with rfl | rfl | rfl
  · exact hstep 0 f5_s1_caseA_ok_0
  · exact hstep 1 f5_s1_caseA_ok_1
  · exact hstep 2 f5_s1_caseA_ok_2

private lemma caseB_lookup (a0 : ℕ) (ha0 : a0 = 0 ∨ a0 = 1 ∨ a0 = 2)
    {a1 b1 : ℕ} (ha1 : a1 ∈ ([0, 1, 2, 3, 4] : List ℕ))
    (hb1 : b1 ∈ ([0, 1, 2, 3, 4] : List ℕ))
    {r2 : Vec3Nat} (hr2 : r2 ∈ sign60Nat)
    (hexc : isExc3x3 (a0, 1, 0) (a1, b1, 1) r2 = false) :
    check3x3CubeNat (a0, 1, 0) (a1, b1, 1) r2 = true := by
  have hstep : ∀ c : ℕ,
      (([0, 1, 2, 3, 4] : List ℕ).all fun u ↦
        ([0, 1, 2, 3, 4] : List ℕ).all fun v ↦
          sign60Nat.all fun w ↦
            if isExc3x3 (c, 1, 0) (u, v, 1) w then true
            else check3x3CubeNat (c, 1, 0) (u, v, 1) w) = true →
      isExc3x3 (c, 1, 0) (a1, b1, 1) r2 = false →
      check3x3CubeNat (c, 1, 0) (a1, b1, 1) r2 = true := by
    intro c hall hf
    rw [List.all_eq_true] at hall; have h1 := hall a1 ha1
    rw [List.all_eq_true] at h1; have h2 := h1 b1 hb1
    rw [List.all_eq_true] at h2; have h3 := h2 r2 hr2
    rw [hf] at h3; simpa using h3
  rcases ha0 with rfl | rfl | rfl
  · exact hstep 0 f5_s1_caseB_ok_0 hexc
  · exact hstep 1 f5_s1_caseB_ok_1 hexc
  · exact hstep 2 f5_s1_caseB_ok_2 hexc

private lemma zmod5_3x3_cube_hit (R : Fin 3 → Fin 3 → ZMod 5)
    (hno_z0 : ∀ i : Fin 3, ¬ (R i 1 = 0 ∧ R i 2 = 0))
    (hcol : ∀ c : Fin 3, ∃ i : Fin 3, R i c ≠ 0)
    (hnot_two_e1 : ∀ i1 i2 : Fin 3, i1 ≠ i2 →
      ¬ ((R i1 0 = 0 ∧ R i1 2 = 0) ∧ (R i2 0 = 0 ∧ R i2 2 = 0)))
    (hnot_two_e2 : ∀ i1 i2 : Fin 3, i1 ≠ i2 →
      ¬ ((R i1 0 = 0 ∧ R i1 1 = 0) ∧ (R i2 0 = 0 ∧ R i2 1 = 0)))
    (hnot_all_prop : ¬ ∃ (lam1 lam2 : ZMod 5), lam1 ≠ 0 ∧ lam2 ≠ 0 ∧
      (∀ c : Fin 3, R 1 c = lam1 * R 0 c) ∧ (∀ c : Fin 3, R 2 c = lam2 * R 0 c))
    (q0 : ZMod 5) (b : Fin 3 → ZMod 5) :
    ∃ (y0 y1 y2 : ZMod 5),
      isGood123 (y0 + q0) = true ∧ y1 ≠ 0 ∧ y2 ≠ 0 ∧
      ∀ i : Fin 3, isGood123 (R i 0 * y0 + R i 1 * y1 + R i 2 * y2 + b i) = true := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hrow : ∀ i : Fin 3, ∃ c : Fin 3, R i c ≠ 0 := by
    intro i
    by_cases h1 : R i 1 ≠ 0
    · exact ⟨1, h1⟩
    · have h1' : R i 1 = 0 := Classical.not_not.mp h1
      exact ⟨2, fun h2 ↦ hno_z0 i ⟨h1', h2⟩⟩
  have hnz14 : ∀ x : ZMod 5, x = 1 ∨ x = 4 → x ≠ 0 := by
    rintro x (rfl | rfl)
    · exact one_ne_zero_zmod5
    · exact four_ne_zero_zmod5
  rcases hcol 1 with ⟨i₀, hi₀1⟩
  let π₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
  have hπ₀_01 : R (π₀ 0) 1 ≠ 0 := by simpa [π₀] using hi₀1
  by_cases hπ₀_02 : R (π₀ 0) 2 ≠ 0
  · let s1 : ZMod 5 := (R (π₀ 0) 1)⁻¹
    let s2 : ZMod 5 := (R (π₀ 0) 2)⁻¹
    have hs1_nz : s1 ≠ 0 := inv_ne_zero hπ₀_01
    have hs2_nz : s2 ≠ 0 := inv_ne_zero hπ₀_02
    rcases zmod5_col0_sign_exists (R (π₀ 0) 0) with ⟨s0, hs0_14, ha0_cases⟩
    let s : Fin 3 → ZMod 5 := ![s0, s1, s2]
    have hs_nz : ∀ c : Fin 3, s c ≠ 0 := by
      intro c
      rcases fin3_cases c with rfl | rfl | rfl
      · exact hnz14 s0 hs0_14
      · exact hs1_nz
      · exact hs2_nz
    have hnz_1 : ¬ (s 1 * R (π₀ 1) 1 = 0 ∧ s 2 * R (π₀ 1) 2 = 0) := by
      rintro ⟨h1, h2⟩
      exact hno_z0 (π₀ 1) ⟨(mul_eq_zero.mp h1).resolve_left hs1_nz,
        (mul_eq_zero.mp h2).resolve_left hs2_nz⟩
    have hnz_2 : ¬ (s 1 * R (π₀ 2) 1 = 0 ∧ s 2 * R (π₀ 2) 2 = 0) := by
      rintro ⟨h1, h2⟩
      exact hno_z0 (π₀ 2) ⟨(mul_eq_zero.mp h1).resolve_left hs1_nz,
        (mul_eq_zero.mp h2).resolve_left hs2_nz⟩
    rcases sign_norm_vec3_sign60_exists (s 0 * R (π₀ 1) 0) (s 1 * R (π₀ 1) 1) (s 2 * R (π₀ 1) 2)
        hnz_1 with ⟨ε1, hε1_14, hr1_mem⟩
    rcases sign_norm_vec3_sign60_exists (s 0 * R (π₀ 2) 0) (s 1 * R (π₀ 2) 1) (s 2 * R (π₀ 2) 2)
        hnz_2 with ⟨ε2, hε2_14, hr2_mem⟩
    let a0 : ℕ := (s0 * R (π₀ 0) 0).val
    let r1N : Vec3Nat :=
      ((ε1 * (s 0 * R (π₀ 1) 0)).val, (ε1 * (s 1 * R (π₀ 1) 1)).val,
       (ε1 * (s 2 * R (π₀ 1) 2)).val)
    let r2N : Vec3Nat :=
      ((ε2 * (s 0 * R (π₀ 2) 0)).val, (ε2 * (s 1 * R (π₀ 2) 1)).val,
       (ε2 * (s 2 * R (π₀ 2) 2)).val)
    have hvec0 : vec3ToNat (fun c ↦ (1 : ZMod 5) * s c * R (π₀ 0) c) = (a0, 1, 1) := by
      dsimp [vec3ToNat, a0, s, s1, s2]
      have h1 : ((R (π₀ 0) 1)⁻¹ * R (π₀ 0) 1).val = 1 := by
        rw [inv_mul_cancel₀ hπ₀_01]; rfl
      have h2 : ((R (π₀ 0) 2)⁻¹ * R (π₀ 0) 2).val = 1 := by
        rw [inv_mul_cancel₀ hπ₀_02]; rfl
      simp [one_mul, h1, h2]
    rcases caseA_lookup a0 ha0_cases hr1_mem hr2_mem with h12 | h21
    · let ε : Fin 3 → ZMod 5 := ![1, ε1, ε2]
      have hε14 : ∀ i : Fin 3, ε i = 1 ∨ ε i = 4 := by
        intro i; rcases fin3_cases i with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact hε1_14
        · exact hε2_14
      have hε_nz : ∀ i : Fin 3, ε i ≠ 0 := fun i ↦ hnz14 _ (hε14 i)
      have hexc := isExc3x3_false_of_transformed R hrow hcol hnot_two_e1 hnot_two_e2
        hnot_all_prop π₀ ε s hε_nz hs_nz
      have hvec0' : vec3ToNat (fun c ↦ ε 0 * s c * R (π₀ 0) c) = (a0, 1, 1) := by
        simpa [ε] using hvec0
      have hvec1 : vec3ToNat (fun c ↦ ε 1 * s c * R (π₀ 1) c) = r1N := by
        dsimp [vec3ToNat, ε, r1N]; simp [mul_assoc]
      have hvec2 : vec3ToNat (fun c ↦ ε 2 * s c * R (π₀ 2) c) = r2N := by
        dsimp [vec3ToNat, ε, r2N]; simp [mul_assoc]
      dsimp only at hexc
      rw [hvec0', hvec1, hvec2] at hexc
      apply lift_3x3_equiv R π₀ ε s hε14 hs0_14 hs1_nz hs2_nz _ q0 b
      rw [hvec0', hvec1, hvec2]
      exact h12 hexc
    · let π : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans π₀
      let ε : Fin 3 → ZMod 5 := ![1, ε2, ε1]
      have hε14 : ∀ i : Fin 3, ε i = 1 ∨ ε i = 4 := by
        intro i; rcases fin3_cases i with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact hε2_14
        · exact hε1_14
      have hε_nz : ∀ i : Fin 3, ε i ≠ 0 := fun i ↦ hnz14 _ (hε14 i)
      have hexc := isExc3x3_false_of_transformed R hrow hcol hnot_two_e1 hnot_two_e2
        hnot_all_prop π ε s hε_nz hs_nz
      have hπ0 : π 0 = π₀ 0 := by dsimp [π]; rfl
      have hπ1 : π 1 = π₀ 2 := by dsimp [π]; rfl
      have hπ2 : π 2 = π₀ 1 := by dsimp [π]; rfl
      have hvec0' : vec3ToNat (fun c ↦ ε 0 * s c * R (π 0) c) = (a0, 1, 1) := by
        rw [hπ0]; simpa [ε] using hvec0
      have hvec1 : vec3ToNat (fun c ↦ ε 1 * s c * R (π 1) c) = r2N := by
        rw [hπ1]; dsimp [vec3ToNat, ε, r2N]; simp [mul_assoc]
      have hvec2 : vec3ToNat (fun c ↦ ε 2 * s c * R (π 2) c) = r1N := by
        rw [hπ2]; dsimp [vec3ToNat, ε, r1N]; simp [mul_assoc]
      dsimp only at hexc
      rw [hvec0', hvec1, hvec2] at hexc
      apply lift_3x3_equiv R π ε s hε14 hs0_14 hs1_nz hs2_nz _ q0 b
      rw [hvec0', hvec1, hvec2]
      exact h21 hexc
  · have hπ₀_02_eq : R (π₀ 0) 2 = 0 := Classical.not_not.mp hπ₀_02
    let π : Equiv.Perm (Fin 3) :=
      if R (π₀ 1) 2 = 0 then (Equiv.swap 1 2).trans π₀ else π₀
    have hπ0_eq : π 0 = π₀ 0 := by dsimp [π]; split_ifs <;> rfl
    have hπ_01 : R (π 0) 1 ≠ 0 := by rw [hπ0_eq]; exact hπ₀_01
    have hπ_02 : R (π 0) 2 = 0 := by rw [hπ0_eq]; exact hπ₀_02_eq
    have hπ_12 : R (π 1) 2 ≠ 0 := by
      dsimp [π]
      split_ifs with h12_eq
      · rcases hcol 2 with ⟨i₂, hi₂⟩
        have hj : R (π₀ (π₀.symm i₂)) 2 ≠ 0 := by simpa using hi₂
        rcases fin3_cases (π₀.symm i₂) with h | h | h
        · rw [h] at hj; exact False.elim (hj hπ₀_02_eq)
        · rw [h] at hj; exact False.elim (hj h12_eq)
        · rw [h] at hj; simpa using hj
      · exact h12_eq
    let s1 : ZMod 5 := (R (π 0) 1)⁻¹
    let s2 : ZMod 5 := (R (π 1) 2)⁻¹
    have hs1_nz : s1 ≠ 0 := inv_ne_zero hπ_01
    have hs2_nz : s2 ≠ 0 := inv_ne_zero hπ_12
    rcases zmod5_col0_sign_exists (R (π 0) 0) with ⟨s0, hs0_14, ha0_cases⟩
    let s : Fin 3 → ZMod 5 := ![s0, s1, s2]
    have hs_nz : ∀ c : Fin 3, s c ≠ 0 := by
      intro c; rcases fin3_cases c with rfl | rfl | rfl
      · exact hnz14 s0 hs0_14
      · exact hs1_nz
      · exact hs2_nz
    have hnz_2 : ¬ (s 1 * R (π 2) 1 = 0 ∧ s 2 * R (π 2) 2 = 0) := by
      rintro ⟨h1, h2⟩
      exact hno_z0 (π 2) ⟨(mul_eq_zero.mp h1).resolve_left hs1_nz,
        (mul_eq_zero.mp h2).resolve_left hs2_nz⟩
    rcases sign_norm_vec3_sign60_exists (s 0 * R (π 2) 0) (s 1 * R (π 2) 1) (s 2 * R (π 2) 2)
        hnz_2 with ⟨ε2, hε2_14, hr2_mem⟩
    let ε : Fin 3 → ZMod 5 := ![1, 1, ε2]
    have hε14 : ∀ i : Fin 3, ε i = 1 ∨ ε i = 4 := by
      intro i; rcases fin3_cases i with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact hε2_14
    have hε_nz : ∀ i : Fin 3, ε i ≠ 0 := fun i ↦ hnz14 _ (hε14 i)
    let a0 : ℕ := (s0 * R (π 0) 0).val
    let a1 : ℕ := (s0 * R (π 1) 0).val
    let b1 : ℕ := (s1 * R (π 1) 1).val
    let r2N : Vec3Nat :=
      ((ε2 * (s 0 * R (π 2) 0)).val, (ε2 * (s 1 * R (π 2) 1)).val,
       (ε2 * (s 2 * R (π 2) 2)).val)
    have hvec0 : vec3ToNat (fun c ↦ ε 0 * s c * R (π 0) c) = (a0, 1, 0) := by
      dsimp [vec3ToNat, ε, s, a0, s1, s2]
      have h1 : ((R (π 0) 1)⁻¹ * R (π 0) 1).val = 1 := by
        rw [inv_mul_cancel₀ hπ_01]; rfl
      simp [one_mul, h1, hπ_02]
    have hvec1 : vec3ToNat (fun c ↦ ε 1 * s c * R (π 1) c) = (a1, b1, 1) := by
      dsimp [vec3ToNat, ε, s, a1, b1, s2]
      have h2 : ((R (π 1) 2)⁻¹ * R (π 1) 2).val = 1 := by
        rw [inv_mul_cancel₀ hπ_12]; rfl
      simp [one_mul, h2]
    have hvec2 : vec3ToNat (fun c ↦ ε 2 * s c * R (π 2) c) = r2N := by
      dsimp [vec3ToNat, ε, r2N]; simp [mul_assoc]
    have hexc := isExc3x3_false_of_transformed R hrow hcol hnot_two_e1 hnot_two_e2
      hnot_all_prop π ε s hε_nz hs_nz
    dsimp only at hexc
    rw [hvec0, hvec1, hvec2] at hexc
    apply lift_3x3_equiv R π ε s hε14 hs0_14 hs1_nz hs2_nz _ q0 b
    rw [hvec0, hvec1, hvec2]
    exact caseB_lookup a0 ha0_cases
      (mem_list5_val (s0 * R (π 1) 0)) (mem_list5_val (s1 * R (π 1) 1)) hr2_mem hexc

/-! ### Section 2: Exported Shift-Scale Solvers for `s = 3`, `s = 2`, and `s = 1` -/

/-- **`s = 3` Mod-`5` Shift Solver (`m = 1`, `1` Remaining Row with All Nonzero Entries)** -/
theorem exists_f5_shift_s3 {k : ℕ} (σ₀ σ₁ σ₂ : Fin k) (h01 : σ₀ ≠ σ₁)
    (ψ : Fin k → ℝ)
    (hψ_zero : ∀ a : Fin k, a ≠ σ₀ → a ≠ σ₁ → a ≠ σ₂ → ψ a = 0)
    (β₀ : ℝ) (R₀ : Fin k → ZMod 5) (hR₀_nz : ∀ a : Fin k, R₀ a ≠ 0) :
    ∃ y : Fin k → ZMod 5,
      (∀ a : Fin k, (1 : ℝ) / 5 ≤ distInt (ψ a + ((y a).val : ℝ) / 5)) ∧
      (1 : ℝ) / 5 ≤ distInt (β₀ + ((∑ a : Fin k, R₀ a * y a).val : ℝ) / 5) := by
  rcases zmod5_exists_good (qMod5 (ψ σ₂)) with ⟨y2_val, hy2_good⟩
  rcases zmod5_exists_good (qMod5 β₀) with ⟨z_star, hz_good⟩
  let y_base : Fin k → ZMod 5 := fun a ↦ if a = σ₂ then y2_val else 1
  let rest_sum : ZMod 5 :=
    ∑ a ∈ (Finset.univ.erase σ₀).erase σ₁, R₀ a * y_base a
  rcases zmod5_pigeonhole_pair (R₀ σ₀) (R₀ σ₁) (hR₀_nz σ₀) (hR₀_nz σ₁)
      (qMod5 (ψ σ₀)) (qMod5 (ψ σ₁)) (z_star - rest_sum) with
    ⟨y0, y1, hy0_good, hy1_good, hpair_sum⟩
  let y : Fin k → ZMod 5 := fun a ↦
    if a = σ₀ then y0 else if a = σ₁ then y1 else y_base a
  refine ⟨y, ?_, ?_⟩
  · intro a
    by_cases ha0 : a = σ₀
    · subst ha0
      dsimp [y]; simp only [↓reduceIte]
      exact fifth_le_distInt_of_isGood123 _ _ hy0_good
    · by_cases ha1 : a = σ₁
      · subst ha1
        dsimp [y]; simp only [h01.symm, ↓reduceIte]
        exact fifth_le_distInt_of_isGood123 _ _ hy1_good
      · by_cases ha2 : a = σ₂
        · subst ha2
          have hy_eq : y a = y2_val := by
            dsimp [y, y_base]; simp only [ha0, ha1, ↓reduceIte]
          rw [hy_eq]
          exact fifth_le_distInt_of_isGood123 _ _ hy2_good
        · have hy_eq : y a = 1 := by
            dsimp [y, y_base]; simp only [ha0, ha1, ha2, ↓reduceIte]
          rw [hy_eq, hψ_zero a ha0 ha1 ha2, zero_add]
          exact fifth_le_distInt_zmod5_div5 one_ne_zero_zmod5
  · have hsum_eq : (∑ a : Fin k, R₀ a * y a) = z_star := by
      have h0_mem : σ₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ σ₀
      have h1_mem : σ₁ ∈ (Finset.univ : Finset (Fin k)).erase σ₀ :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ σ₁⟩
      rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h1_mem]
      have hy0_eq : y σ₀ = y0 := by dsimp [y]; simp
      have hy1_eq : y σ₁ = y1 := by dsimp [y]; simp [h01.symm]
      have hrest_eq :
          (∑ a ∈ (Finset.univ.erase σ₀).erase σ₁, R₀ a * y a) = rest_sum := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hne1 : a ≠ σ₁ := (Finset.mem_erase.mp ha).1
        have hne0 : a ≠ σ₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        dsimp [y]; simp only [hne0, hne1, ↓reduceIte]
      rw [hy0_eq, hy1_eq, hrest_eq, ← add_assoc, hpair_sum]
      ring
    rw [hsum_eq]
    exact fifth_le_distInt_of_isGood123 β₀ z_star hz_good

/-- **`s = 2` Mod-`5` Shift Solver (`m = 1`, `2` Remaining Rows with No Zero Row or Column)** -/
theorem exists_f5_shift_s2 {k : ℕ} (hk3 : 3 ≤ k) (σ₀ σ₁ : Fin k) (h01 : σ₀ ≠ σ₁)
    (ψ : Fin k → ℝ)
    (hψ_zero : ∀ a : Fin k, a ≠ σ₀ → a ≠ σ₁ → ψ a = 0)
    (β : Fin 2 → ℝ) (R : Fin 2 → Fin k → ZMod 5)
    (hR_row : ∀ i : Fin 2, ∃ a : Fin k, R i a ≠ 0)
    (hR_col : ∀ a : Fin k, ∃ i : Fin 2, R i a ≠ 0) :
    ∃ y : Fin k → ZMod 5,
      (∀ a : Fin k, (1 : ℝ) / 5 ≤ distInt (ψ a + ((y a).val : ℝ) / 5)) ∧
      (∀ i : Fin 2, (1 : ℝ) / 5 ≤ distInt (β i + ((∑ a : Fin k, R i a * y a).val : ℝ) / 5)) := by
  let rem2 : Finset (Fin k) := (Finset.univ.erase σ₀).erase σ₁
  have hrem2_pos : 0 < rem2.card := by
    dsimp [rem2]
    have h1 : σ₁ ∈ (Finset.univ : Finset (Fin k)).erase σ₀ :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ σ₁⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem (Finset.mem_univ σ₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.card_pos.mp hrem2_pos with ⟨σ₂, hσ₂_mem⟩
  have h21 : σ₂ ≠ σ₁ := (Finset.mem_erase.mp hσ₂_mem).1
  have h20 : σ₂ ≠ σ₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hσ₂_mem).2).1
  have hdecoupled_row : ∀ (i_z i_o : Fin 2), i_z ≠ i_o →
      (R i_z σ₀ = 0 ∧ R i_z σ₁ = 0 ∧ R i_z σ₂ = 0) →
      ∃ y : Fin k → ZMod 5,
        (∀ a : Fin k, (1 : ℝ) / 5 ≤ distInt (ψ a + ((y a).val : ℝ) / 5)) ∧
        (∀ i : Fin 2, (1 : ℝ) / 5 ≤ distInt (β i + ((∑ a : Fin k, R i a * y a).val : ℝ) / 5)) := by
    intro i_z i_o hne ⟨hz0, hz1, hz2⟩
    have ho2 : R i_o σ₂ ≠ 0 := by
      rcases hR_col σ₂ with ⟨i, hi⟩
      by_cases hiz : i = i_z
      · subst hiz; exact False.elim (hi hz2)
      · have hio : i = i_o := by
          rcases fin2_cases i with rfl | rfl <;>
            rcases fin2_cases i_z with rfl | rfl <;>
            rcases fin2_cases i_o with rfl | rfl <;> trivial
        rwa [← hio]
    rcases hR_row i_z with ⟨σ₃, hσ₃_nz⟩
    have h30 : σ₃ ≠ σ₀ := fun h ↦ hσ₃_nz (by rwa [h])
    have h31 : σ₃ ≠ σ₁ := fun h ↦ hσ₃_nz (by rwa [h])
    have h32 : σ₃ ≠ σ₂ := fun h ↦ hσ₃_nz (by rwa [h])
    rcases zmod5_exists_good (qMod5 (ψ σ₀)) with ⟨y0, hy0⟩
    rcases zmod5_exists_good (qMod5 (ψ σ₁)) with ⟨y1, hy1⟩
    let tail4 : Finset (Fin k) := (((Finset.univ.erase σ₀).erase σ₁).erase σ₂).erase σ₃
    let cz : ZMod 5 := ∑ a ∈ tail4, R i_z a
    rcases zmod5_nonzero_hit_good (R i_z σ₃) hσ₃_nz cz (qMod5 (β i_z)) with ⟨y3, hy3_nz, hy3_g⟩
    let co : ZMod 5 :=
      R i_o σ₀ * y0 + R i_o σ₁ * y1 + R i_o σ₃ * y3 + ∑ a ∈ tail4, R i_o a
    rcases zmod5_nonzero_hit_good (R i_o σ₂) ho2 co (qMod5 (β i_o)) with ⟨y2, hy2_nz, hy2_g⟩
    let y : Fin k → ZMod 5 := fun a ↦
      if a = σ₀ then y0
      else if a = σ₁ then y1
      else if a = σ₂ then y2
      else if a = σ₃ then y3
      else 1
    have hsum4 : ∀ i : Fin 2,
        (∑ a : Fin k, R i a * y a) =
          R i σ₀ * y0 + R i σ₁ * y1 + R i σ₂ * y2 + R i σ₃ * y3 + ∑ a ∈ tail4, R i a := by
      intro i
      have hm0 : σ₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ σ₀
      have hm1 : σ₁ ∈ (Finset.univ : Finset (Fin k)).erase σ₀ :=
        Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ σ₁⟩
      have hm2 : σ₂ ∈ ((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁ := hσ₂_mem
      have hm3 : σ₃ ∈ (((Finset.univ : Finset (Fin k)).erase σ₀).erase σ₁).erase σ₂ :=
        Finset.mem_erase.mpr ⟨h32, Finset.mem_erase.mpr ⟨h31,
          Finset.mem_erase.mpr ⟨h30, Finset.mem_univ σ₃⟩⟩⟩
      rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hm1,
        ← Finset.add_sum_erase _ _ hm2, ← Finset.add_sum_erase _ _ hm3]
      have hy0_eq : y σ₀ = y0 := by dsimp [y]; simp
      have hy1_eq : y σ₁ = y1 := by dsimp [y]; simp [h01.symm]
      have hy2_eq : y σ₂ = y2 := by dsimp [y]; simp [h20, h21]
      have hy3_eq : y σ₃ = y3 := by dsimp [y]; simp [h30, h31, h32]
      have htail_eq : (∑ a ∈ tail4, R i a * y a) = ∑ a ∈ tail4, R i a := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha3 : a ≠ σ₃ := (Finset.mem_erase.mp ha).1
        have ha2 : a ≠ σ₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        have ha1 : a ≠ σ₁ :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).1
        have ha0 : a ≠ σ₀ :=
          (Finset.mem_erase.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).2).1
        dsimp [y]; simp [ha0, ha1, ha2, ha3]
      rw [hy0_eq, hy1_eq, hy2_eq, hy3_eq, htail_eq]
      ring
    refine ⟨y, ?_, ?_⟩
    · intro a
      by_cases ha0 : a = σ₀
      · subst ha0; dsimp [y]; simp only [↓reduceIte]
        exact fifth_le_distInt_of_isGood123 _ _ hy0
      · by_cases ha1 : a = σ₁
        · subst ha1; dsimp [y]; simp only [ha0, ↓reduceIte]
          exact fifth_le_distInt_of_isGood123 _ _ hy1
        · rw [hψ_zero a ha0 ha1, zero_add]
          apply fifth_le_distInt_zmod5_div5
          dsimp [y]; simp only [ha0, ha1, ↓reduceIte]
          split_ifs
          · exact hy2_nz
          · exact hy3_nz
          · exact one_ne_zero_zmod5
    · intro i
      by_cases hiz : i = i_z
      · subst hiz
        rw [hsum4]
        have heq : R i σ₀ * y0 + R i σ₁ * y1 + R i σ₂ * y2 + R i σ₃ * y3 +
            ∑ a ∈ tail4, R i a = cz + R i σ₃ * y3 := by
          rw [hz0, hz1, hz2]; dsimp [cz]; ring
        rw [heq]
        exact fifth_le_distInt_of_isGood123 _ _ hy3_g
      · have hio : i = i_o := by
          rcases fin2_cases i with rfl | rfl <;>
            rcases fin2_cases i_z with rfl | rfl <;>
            rcases fin2_cases i_o with rfl | rfl <;> trivial
        subst hio
        rw [hsum4]
        have heq : R i σ₀ * y0 + R i σ₁ * y1 + R i σ₂ * y2 + R i σ₃ * y3 +
            ∑ a ∈ tail4, R i a = co + R i σ₂ * y2 := by
          dsimp [co]; ring
        rw [heq]
        exact fifth_le_distInt_of_isGood123 _ _ hy2_g
  by_cases hr0_z : R 0 σ₀ = 0 ∧ R 0 σ₁ = 0 ∧ R 0 σ₂ = 0
  · exact hdecoupled_row 0 1 (by decide) hr0_z
  · by_cases hr1_z : R 1 σ₀ = 0 ∧ R 1 σ₁ = 0 ∧ R 1 σ₂ = 0
    · exact hdecoupled_row 1 0 (by decide) hr1_z
    · let σ : Fin 3 → Fin k := ![σ₀, σ₁, σ₂]
      let R3 : Fin 2 → Fin 3 → ZMod 5 := fun i c ↦ R i (σ c)
      have hR3_row : ∀ i : Fin 2, ∃ c : Fin 3, R3 i c ≠ 0 := by
        intro i
        rcases fin2_cases i with rfl | rfl
        · by_contra hall
          apply hr0_z
          exact ⟨Classical.not_not.mp fun h ↦ hall ⟨0, h⟩,
            Classical.not_not.mp fun h ↦ hall ⟨1, h⟩,
            Classical.not_not.mp fun h ↦ hall ⟨2, h⟩⟩
        · by_contra hall
          apply hr1_z
          exact ⟨Classical.not_not.mp fun h ↦ hall ⟨0, h⟩,
            Classical.not_not.mp fun h ↦ hall ⟨1, h⟩,
            Classical.not_not.mp fun h ↦ hall ⟨2, h⟩⟩
      have hR3_col : ∀ c : Fin 3, ∃ i : Fin 2, R3 i c ≠ 0 := fun c ↦ hR_col (σ c)
      let tail3 : Finset (Fin k) := ((Finset.univ.erase σ₀).erase σ₁).erase σ₂
      let b0 : ZMod 5 := (∑ a ∈ tail3, R 0 a) + qMod5 (β 0)
      let b1 : ZMod 5 := (∑ a ∈ tail3, R 1 a) + qMod5 (β 1)
      rcases zmod5_2x3_box_hit R3 hR3_row hR3_col (qMod5 (ψ σ₀)) (qMod5 (ψ σ₁)) b0 b1 with
        ⟨y0, y1, y2, hy0, hy1, hy2_nz, hg0, hg1⟩
      let y : Fin k → ZMod 5 := fun a ↦
        if a = σ₀ then y0 else if a = σ₁ then y1 else if a = σ₂ then y2 else 1
      have hsum3 : ∀ i : Fin 2,
          (∑ a : Fin k, R i a * y a) =
            R3 i 0 * y0 + R3 i 1 * y1 + R3 i 2 * y2 + ∑ a ∈ tail3, R i a := by
        intro i
        have hm0 : σ₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ σ₀
        have hm1 : σ₁ ∈ (Finset.univ : Finset (Fin k)).erase σ₀ :=
          Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ σ₁⟩
        rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hm1,
          ← Finset.add_sum_erase _ _ hσ₂_mem]
        have hy0_eq : y σ₀ = y0 := by dsimp [y]; simp
        have hy1_eq : y σ₁ = y1 := by dsimp [y]; simp [h01.symm]
        have hy2_eq : y σ₂ = y2 := by dsimp [y]; simp [h20, h21]
        have htail_eq : (∑ a ∈ tail3, R i a * y a) = ∑ a ∈ tail3, R i a := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha2 : a ≠ σ₂ := (Finset.mem_erase.mp ha).1
          have ha1 : a ≠ σ₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          have ha0 : a ≠ σ₀ :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).1
          dsimp [y]; simp [ha0, ha1, ha2]
        rw [hy0_eq, hy1_eq, hy2_eq, htail_eq]
        dsimp [R3, σ]; ring
      refine ⟨y, ?_, ?_⟩
      · intro a
        by_cases ha0 : a = σ₀
        · subst ha0; dsimp [y]; simp only [↓reduceIte]
          exact fifth_le_distInt_of_isGood123 _ _ hy0
        · by_cases ha1 : a = σ₁
          · subst ha1; dsimp [y]; simp only [ha0, ↓reduceIte]
            exact fifth_le_distInt_of_isGood123 _ _ hy1
          · rw [hψ_zero a ha0 ha1, zero_add]
            apply fifth_le_distInt_zmod5_div5
            dsimp [y]; simp only [ha0, ha1, ↓reduceIte]
            split_ifs
            · exact hy2_nz
            · exact one_ne_zero_zmod5
      · intro i
        rw [hsum3 i]
        rcases fin2_cases i with rfl | rfl
        · apply fifth_le_distInt_of_isGood123
          have heq : R3 0 0 * y0 + R3 0 1 * y1 + R3 0 2 * y2 + (∑ a ∈ tail3, R 0 a) +
              qMod5 (β 0) = R3 0 0 * y0 + R3 0 1 * y1 + R3 0 2 * y2 + b0 := by
            dsimp [b0]; ring
          rwa [heq]
        · apply fifth_le_distInt_of_isGood123
          have heq : R3 1 0 * y0 + R3 1 1 * y1 + R3 1 2 * y2 + (∑ a ∈ tail3, R 1 a) +
              qMod5 (β 1) = R3 1 0 * y0 + R3 1 1 * y1 + R3 1 2 * y2 + b1 := by
            dsimp [b1]; ring
          rwa [heq]

private lemma not_dvd_five_val_of_ne_zero {z : ZMod 5} (hz : z ≠ 0) : ¬ 5 ∣ z.val := by
  fin_cases z
  · exact False.elim (hz rfl)
  all_goals decide

private lemma third_fin3_of_ne {i1 i2 : Fin 3} (h : i1 ≠ i2) :
    ∃ i3 : Fin 3, i3 ≠ i1 ∧ i3 ≠ i2 ∧ ∀ i : Fin 3, i = i1 ∨ i = i2 ∨ i = i3 := by
  fin_cases i1 <;> fin_cases i2
  · exact False.elim (h rfl)
  · exact ⟨2, by decide, by decide, fun i ↦ by fin_cases i <;> simp⟩
  · exact ⟨1, by decide, by decide, fun i ↦ by fin_cases i <;> simp⟩
  · exact ⟨2, by decide, by decide, fun i ↦ by fin_cases i <;> simp⟩
  · exact False.elim (h rfl)
  · exact ⟨0, by decide, by decide, fun i ↦ by fin_cases i <;> simp⟩
  · exact ⟨1, by decide, by decide, fun i ↦ by fin_cases i <;> simp⟩
  · exact ⟨0, by decide, by decide, fun i ↦ by fin_cases i <;> simp⟩
  · exact False.elim (h rfl)

private lemma solve_two_e1_three (γ₀ : ℝ) (β : Fin 3 → ℝ) (R : Fin 3 → Fin 3 → ZMod 5)
    (hrow : ∀ i : Fin 3, ∃ c : Fin 3, R i c ≠ 0)
    (hcol : ∀ c : Fin 3, ∃ i : Fin 3, R i c ≠ 0)
    {i1 i2 : Fin 3} (hne : i1 ≠ i2)
    (he1 : (R i1 0 = 0 ∧ R i1 2 = 0) ∧ (R i2 0 = 0 ∧ R i2 2 = 0)) :
    ∃ (m : ℕ) (y : Fin 3 → ZMod 5),
      1 ≤ m ∧ m ≤ 4 ∧
      (1 : ℝ) / 5 ≤ distInt ((m : ℝ) * γ₀ + ((y 0).val : ℝ) / 5) ∧
      y 1 ≠ 0 ∧ y 2 ≠ 0 ∧
      ∀ i : Fin 3,
        (1 : ℝ) / 5 ≤
          distInt ((m : ℝ) * β i + ((∑ c : Fin 3, R i c * y c).val : ℝ) / 5) := by
  rcases third_fin3_of_ne hne with ⟨i3, _, _, hcover⟩
  have hr1_1 : R i1 1 ≠ 0 := by
    rcases hrow i1 with ⟨c, hc⟩
    rcases fin3_cases c with rfl | rfl | rfl
    · exact False.elim (hc he1.1.1)
    · exact hc
    · exact False.elim (hc he1.1.2)
  have hr2_1 : R i2 1 ≠ 0 := by
    rcases hrow i2 with ⟨c, hc⟩
    rcases fin3_cases c with rfl | rfl | rfl
    · exact False.elim (hc he1.2.1)
    · exact hc
    · exact False.elim (hc he1.2.2)
  have hr3_2 : R i3 2 ≠ 0 := by
    rcases hcol 2 with ⟨i, hi⟩
    rcases hcover i with hi_eq | hi_eq | hi_eq
    · rw [hi_eq] at hi; exact False.elim (hi he1.1.2)
    · rw [hi_eq] at hi; exact False.elim (hi he1.2.2)
    · rwa [← hi_eq]
  rcases exists_mod5_shift_scale_three_reals (β i1) (β i2) 0
      (not_dvd_five_val_of_ne_zero hr1_1) (not_dvd_five_val_of_ne_zero hr2_1)
      (by omega : ¬ 5 ∣ 1) with ⟨m, ℓ, hm1, hm4, hℓ5, hd1, hd2, hd0⟩
  have hℓ_ne0 : ℓ ≠ 0 := by
    intro h0
    rw [h0] at hd0
    have hz : (m : ℝ) * 0 + (((0 * 1 : ℕ) : ℝ) / 5) = 0 := by push_cast; ring
    rw [hz] at hd0
    have hd0_val : distInt 0 = 0 := by unfold distInt; simp
    rw [hd0_val] at hd0
    linarith
  let y1 : ZMod 5 := (ℓ : ZMod 5)
  have hy1_nz : y1 ≠ 0 := by
    dsimp [y1]
    intro h0
    have hdvd : 5 ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ 5).mp h0
    omega
  rcases zmod5_exists_good (qMod5 ((m : ℝ) * γ₀)) with ⟨y0, hy0_g⟩
  rcases zmod5_nonzero_hit_good (R i3 2) hr3_2 (R i3 0 * y0 + R i3 1 * y1)
      (qMod5 ((m : ℝ) * β i3)) with ⟨y2, hy2_nz, hy2_g⟩
  let y : Fin 3 → ZMod 5 := ![y0, y1, y2]
  refine ⟨m, y, hm1, hm4, fifth_le_distInt_of_isGood123 _ _ hy0_g, hy1_nz, hy2_nz, ?_⟩
  intro i
  rcases hcover i with hi_eq | hi_eq | hi_eq
  · rw [hi_eq]
    have hsum : (∑ c : Fin 3, R i1 c * y c) = (ℓ : ZMod 5) * R i1 1 := by
      rw [Fin.sum_univ_three]
      dsimp [y, y1]
      rw [he1.1.1, he1.1.2]
      ring
    rw [hsum, ← distInt_mod5_nat_eq_zmod5 (β i1) m ℓ (R i1 1)]
    exact hd1
  · rw [hi_eq]
    have hsum : (∑ c : Fin 3, R i2 c * y c) = (ℓ : ZMod 5) * R i2 1 := by
      rw [Fin.sum_univ_three]
      dsimp [y, y1]
      rw [he1.2.1, he1.2.2]
      ring
    rw [hsum, ← distInt_mod5_nat_eq_zmod5 (β i2) m ℓ (R i2 1)]
    exact hd2
  · rw [hi_eq]
    have hsum : (∑ c : Fin 3, R i3 c * y c) =
        (R i3 0 * y0 + R i3 1 * y1) + R i3 2 * y2 := by
      rw [Fin.sum_univ_three]
      dsimp [y]
    rw [hsum]
    exact fifth_le_distInt_of_isGood123 _ _ hy2_g

private lemma exists_f5_shift_scale_s1_three (γ₀ : ℝ) (β : Fin 3 → ℝ)
    (R : Fin 3 → Fin 3 → ZMod 5)
    (hR_row : ∀ i : Fin 3, ∃ c : Fin 3, R i c ≠ 0)
    (hR_col : ∀ c : Fin 3, ∃ i : Fin 3, R i c ≠ 0) :
    ∃ (m : ℕ) (y : Fin 3 → ZMod 5),
      1 ≤ m ∧ m ≤ 4 ∧
      (1 : ℝ) / 5 ≤ distInt ((m : ℝ) * γ₀ + ((y 0).val : ℝ) / 5) ∧
      y 1 ≠ 0 ∧ y 2 ≠ 0 ∧
      ∀ i : Fin 3,
        (1 : ℝ) / 5 ≤
          distInt ((m : ℝ) * β i + ((∑ c : Fin 3, R i c * y c).val : ℝ) / 5) := by
  by_cases hz0 : ∃ i₀ : Fin 3, R i₀ 1 = 0 ∧ R i₀ 2 = 0
  · rcases hz0 with ⟨i₀, hi₀_1, hi₀_2⟩
    let π₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 i₀
    let R' : Fin 3 → Fin 3 → ZMod 5 := fun i c ↦ R (π₀ i) c
    let β' : Fin 3 → ℝ := fun i ↦ β (π₀ i)
    have hR'01 : R' 0 1 = 0 := by simpa [R', π₀] using hi₀_1
    have hR'02 : R' 0 2 = 0 := by simpa [R', π₀] using hi₀_2
    have hR'00 : R' 0 0 ≠ 0 := by
      rcases hR_row (π₀ 0) with ⟨c, hc⟩
      rcases fin3_cases c with rfl | rfl | rfl
      · exact hc
      · exact False.elim (hc hR'01)
      · exact False.elim (hc hR'02)
    have hR'_row : ∀ i : Fin 3, ∃ c : Fin 3, R' i c ≠ 0 := fun i ↦ hR_row (π₀ i)
    have hR'_col : ∀ c : Fin 3, ∃ i : Fin 3, R' i c ≠ 0 := by
      intro c; rcases hR_col c with ⟨i, hi⟩
      exact ⟨π₀.symm i, by simpa [R'] using hi⟩
    by_cases hz_more : (R' 1 1 = 0 ∧ R' 1 2 = 0) ∨ (R' 2 1 = 0 ∧ R' 2 2 = 0)
    · let π₁ : Equiv.Perm (Fin 3) :=
        if R' 1 1 = 0 ∧ R' 1 2 = 0 then Equiv.refl _ else Equiv.swap 1 2
      let R'' : Fin 3 → Fin 3 → ZMod 5 := fun i c ↦ R' (π₁ i) c
      let β'' : Fin 3 → ℝ := fun i ↦ β' (π₁ i)
      have hπ₁0 : π₁ 0 = 0 := by dsimp [π₁]; split_ifs <;> rfl
      have h00 : R'' 0 0 ≠ 0 := by dsimp [R'']; rw [hπ₁0]; exact hR'00
      have h01 : R'' 0 1 = 0 := by dsimp [R'']; rw [hπ₁0]; exact hR'01
      have h02 : R'' 0 2 = 0 := by dsimp [R'']; rw [hπ₁0]; exact hR'02
      have h1_z : R'' 1 1 = 0 ∧ R'' 1 2 = 0 := by
        dsimp [R'', π₁]
        split_ifs with h1
        · exact h1
        · rcases hz_more with h1' | h2'
          · exact False.elim (h1 h1')
          · simpa using h2'
      have h10 : R'' 1 0 ≠ 0 := by
        rcases hR'_row (π₁ 1) with ⟨c, hc⟩
        rcases fin3_cases c with rfl | rfl | rfl
        · exact hc
        · exact False.elim (hc h1_z.1)
        · exact False.elim (hc h1_z.2)
      have h21 : R'' 2 1 ≠ 0 := by
        rcases hR'_col 1 with ⟨j, hj⟩
        have hj' : R'' (π₁.symm j) 1 ≠ 0 := by simpa [R''] using hj
        rcases fin3_cases (π₁.symm j) with h | h | h
        · rw [h] at hj'; exact False.elim (hj' h01)
        · rw [h] at hj'; exact False.elim (hj' h1_z.1)
        · rw [h] at hj'; exact hj'
      rcases exists_mod5_shift_scale_three_reals γ₀ (β'' 0) (β'' 1)
          (by omega : ¬ 5 ∣ 1) (not_dvd_five_val_of_ne_zero h00)
          (not_dvd_five_val_of_ne_zero h10) with
        ⟨m, ℓ, hm1, hm4, hℓ5, hdγ, hd0, hd1⟩
      let y0 : ZMod 5 := (ℓ : ZMod 5)
      rcases zmod5_nonzero_hit_good (R'' 2 1) h21 (R'' 2 0 * y0 + R'' 2 2 * 1)
          (qMod5 ((m : ℝ) * β'' 2)) with ⟨y1, hy1_nz, hy1_g⟩
      let y : Fin 3 → ZMod 5 := ![y0, y1, 1]
      have hy0_val : (y 0).val = ℓ * 1 := by
        dsimp [y, y0]; rw [Nat.mul_one]; exact ZMod.val_natCast_of_lt hℓ5
      refine ⟨m, y, hm1, hm4, ?_, hy1_nz, one_ne_zero_zmod5, ?_⟩
      · rw [hy0_val]; exact hdγ
      · intro i
        have hij : R i = R'' (π₁.symm (π₀.symm i)) ∧ β i = β'' (π₁.symm (π₀.symm i)) := by
          dsimp [R'', R', β'', β']; simp
        rw [hij.1, hij.2]
        rcases fin3_cases (π₁.symm (π₀.symm i)) with h | h | h <;> rw [h]
        · have hsum : (∑ c : Fin 3, R'' 0 c * y c) = (ℓ : ZMod 5) * R'' 0 0 := by
            rw [Fin.sum_univ_three]; dsimp [y, y0]; rw [h01, h02]; ring
          rw [hsum, ← distInt_mod5_nat_eq_zmod5 (β'' 0) m ℓ (R'' 0 0)]
          exact hd0
        · have hsum : (∑ c : Fin 3, R'' 1 c * y c) = (ℓ : ZMod 5) * R'' 1 0 := by
            rw [Fin.sum_univ_three]; dsimp [y, y0]; rw [h1_z.1, h1_z.2]; ring
          rw [hsum, ← distInt_mod5_nat_eq_zmod5 (β'' 1) m ℓ (R'' 1 0)]
          exact hd1
        · have hsum : (∑ c : Fin 3, R'' 2 c * y c) =
              (R'' 2 0 * y0 + R'' 2 2 * 1) + R'' 2 1 * y1 := by
            rw [Fin.sum_univ_three]; dsimp [y]; ring
          rw [hsum]
          exact fifth_le_distInt_of_isGood123 _ _ hy1_g
    · have hr1_nz : ¬ (R' 1 1 = 0 ∧ R' 1 2 = 0) := fun h ↦ hz_more (Or.inl h)
      have hr2_nz : ¬ (R' 2 1 = 0 ∧ R' 2 2 = 0) := fun h ↦ hz_more (Or.inr h)
      have hc1_nz : ¬ (R' 1 1 = 0 ∧ R' 2 1 = 0) := by
        rintro ⟨h11, h21⟩
        rcases hR'_col 1 with ⟨j, hj⟩
        rcases fin3_cases j with rfl | rfl | rfl
        · exact hj hR'01
        · exact hj h11
        · exact hj h21
      have hc2_nz : ¬ (R' 1 2 = 0 ∧ R' 2 2 = 0) := by
        rintro ⟨h12, h22⟩
        rcases hR'_col 2 with ⟨j, hj⟩
        rcases fin3_cases j with rfl | rfl | rfl
        · exact hj hR'02
        · exact hj h12
        · exact hj h22
      rcases exists_two_cosets_mod5 γ₀ (β' 0) (by omega : ¬ 5 ∣ 1)
          (not_dvd_five_val_of_ne_zero hR'00) with ⟨ℓ, hdγ, hd0⟩
      let y0 : ZMod 5 := (ℓ.val : ZMod 5)
      rcases zmod5_2x2_box_hit (R' 1 1) (R' 1 2) (R' 2 1) (R' 2 2)
          hr1_nz hr2_nz hc1_nz hc2_nz
          (R' 1 0 * y0 + qMod5 (β' 1)) (R' 2 0 * y0 + qMod5 (β' 2)) with
        ⟨y1, y2, hy1_nz, hy2_nz, hg1, hg2⟩
      let y : Fin 3 → ZMod 5 := ![y0, y1, y2]
      refine ⟨1, y, le_rfl, by omega, ?_, hy1_nz, hy2_nz, ?_⟩
      · have hy0_val : (y 0).val = ℓ.val * 1 := by
          dsimp [y, y0]; rw [Nat.mul_one]; exact ZMod.val_natCast_of_lt ℓ.2
        rw [hy0_val]; simpa using hdγ
      · intro i
        have hij : R i = R' (π₀.symm i) ∧ β i = β' (π₀.symm i) := by dsimp [R', β']; simp
        rw [hij.1, hij.2]
        rcases fin3_cases (π₀.symm i) with h | h | h <;> rw [h]
        · have hsum : (∑ c : Fin 3, R' 0 c * y c) = (ℓ.val : ZMod 5) * R' 0 0 := by
            rw [Fin.sum_univ_three]; dsimp [y, y0]; rw [hR'01, hR'02]; ring
          rw [hsum]
          have hdec := distInt_mod5_nat_eq_zmod5 (β' 0) 1 ℓ.val (R' 0 0)
          have h1mul : ((1 : ℕ) : ℝ) * β' 0 = β' 0 := by push_cast; ring
          rw [h1mul] at hdec ⊢
          rw [← hdec]
          exact hd0
        · have h1mul : ((1 : ℕ) : ℝ) * β' 1 = β' 1 := by push_cast; ring
          rw [h1mul]
          apply fifth_le_distInt_of_isGood123
          have heq : (∑ c : Fin 3, R' 1 c * y c) + qMod5 (β' 1) =
              R' 1 1 * y1 + R' 1 2 * y2 + (R' 1 0 * y0 + qMod5 (β' 1)) := by
            rw [Fin.sum_univ_three]; dsimp [y]; ring
          rwa [heq]
        · have h1mul : ((1 : ℕ) : ℝ) * β' 2 = β' 2 := by push_cast; ring
          rw [h1mul]
          apply fifth_le_distInt_of_isGood123
          have heq : (∑ c : Fin 3, R' 2 c * y c) + qMod5 (β' 2) =
              R' 2 1 * y1 + R' 2 2 * y2 + (R' 2 0 * y0 + qMod5 (β' 2)) := by
            rw [Fin.sum_univ_three]; dsimp [y]; ring
          rwa [heq]
  · have hno_z0 : ∀ i : Fin 3, ¬ (R i 1 = 0 ∧ R i 2 = 0) := fun i h ↦ hz0 ⟨i, h⟩
    by_cases htwo_e1 : ∃ i1 i2 : Fin 3, i1 ≠ i2 ∧
        (R i1 0 = 0 ∧ R i1 2 = 0) ∧ (R i2 0 = 0 ∧ R i2 2 = 0)
    · rcases htwo_e1 with ⟨i1, i2, hne, he1⟩
      exact solve_two_e1_three γ₀ β R hR_row hR_col hne he1
    · by_cases htwo_e2 : ∃ i1 i2 : Fin 3, i1 ≠ i2 ∧
          (R i1 0 = 0 ∧ R i1 1 = 0) ∧ (R i2 0 = 0 ∧ R i2 1 = 0)
      · rcases htwo_e2 with ⟨i1, i2, hne, he2⟩
        let Rsw : Fin 3 → Fin 3 → ZMod 5 := fun i ↦ ![R i 0, R i 2, R i 1]
        have hRsw_row : ∀ i : Fin 3, ∃ c : Fin 3, Rsw i c ≠ 0 := by
          intro i; rcases hR_row i with ⟨c, hc⟩
          rcases fin3_cases c with rfl | rfl | rfl
          · exact ⟨0, hc⟩
          · exact ⟨2, hc⟩
          · exact ⟨1, hc⟩
        have hRsw_col : ∀ c : Fin 3, ∃ i : Fin 3, Rsw i c ≠ 0 := by
          intro c; rcases fin3_cases c with rfl | rfl | rfl
          · exact hR_col 0
          · exact hR_col 2
          · exact hR_col 1
        rcases solve_two_e1_three γ₀ β Rsw hRsw_row hRsw_col hne
            ⟨⟨he2.1.1, he2.1.2⟩, ⟨he2.2.1, he2.2.2⟩⟩ with
          ⟨m, ysw, hm1, hm4, hdγ, hy1, hy2, hrows⟩
        let y : Fin 3 → ZMod 5 := ![ysw 0, ysw 2, ysw 1]
        refine ⟨m, y, hm1, hm4, hdγ, hy2, hy1, fun i ↦ ?_⟩
        have hsum : (∑ c : Fin 3, R i c * y c) = ∑ c : Fin 3, Rsw i c * ysw c := by
          simp [Fin.sum_univ_three, Rsw, y]; ring
        rw [hsum]; exact hrows i
      · by_cases hall_prop : ∃ (lam1 lam2 : ZMod 5), lam1 ≠ 0 ∧ lam2 ≠ 0 ∧
            (∀ c : Fin 3, R 1 c = lam1 * R 0 c) ∧ (∀ c : Fin 3, R 2 c = lam2 * R 0 c)
        · rcases hall_prop with ⟨lam1, lam2, hlam1, hlam2, hp1, hp2⟩
          have hr0c : ∀ c : Fin 3, R 0 c ≠ 0 := by
            intro c h0
            rcases hR_col c with ⟨i, hi⟩
            rcases fin3_cases i with rfl | rfl | rfl
            · exact hi h0
            · rw [hp1 c, h0, mul_zero] at hi; exact hi rfl
            · rw [hp2 c, h0, mul_zero] at hi; exact hi rfl
          rcases exists_mod5_shift_scale_three_reals (β 0) (β 1) (β 2)
              (by omega : ¬ 5 ∣ 1) (not_dvd_five_val_of_ne_zero hlam1)
              (not_dvd_five_val_of_ne_zero hlam2) with
            ⟨m, ℓ, hm1, hm4, hℓ5, hd0, hd1, hd2⟩
          let S : ZMod 5 := (ℓ : ZMod 5)
          rcases zmod5_exists_good (qMod5 ((m : ℝ) * γ₀)) with ⟨y0, hy0_g⟩
          rcases zmod5_nonzero_pair_sum (R 0 1) (R 0 2) (hr0c 1) (hr0c 2)
              (S - R 0 0 * y0) with ⟨y1, y2, hy1_nz, hy2_nz, hpair⟩
          let y : Fin 3 → ZMod 5 := ![y0, y1, y2]
          have hsum0 : (∑ c : Fin 3, R 0 c * y c) = S := by
            rw [Fin.sum_univ_three]; dsimp [y]; rw [add_assoc, hpair]; ring
          refine ⟨m, y, hm1, hm4, fifth_le_distInt_of_isGood123 _ _ hy0_g,
            hy1_nz, hy2_nz, fun i ↦ ?_⟩
          rcases fin3_cases i with rfl | rfl | rfl
          · rw [hsum0]
            have hS : S.val = ℓ * 1 := by
              dsimp [S]; rw [Nat.mul_one]; exact ZMod.val_natCast_of_lt hℓ5
            rw [hS]; exact hd0
          · have hsum1 : (∑ c : Fin 3, R 1 c * y c) = (ℓ : ZMod 5) * lam1 := by
              calc
                ∑ c : Fin 3, R 1 c * y c = lam1 * ∑ c : Fin 3, R 0 c * y c := by
                  simp_rw [hp1, mul_assoc, ← Finset.mul_sum]
                _ = (ℓ : ZMod 5) * lam1 := by rw [hsum0]; dsimp [S]; ring
            rw [hsum1, ← distInt_mod5_nat_eq_zmod5 (β 1) m ℓ lam1]
            exact hd1
          · have hsum2 : (∑ c : Fin 3, R 2 c * y c) = (ℓ : ZMod 5) * lam2 := by
              calc
                ∑ c : Fin 3, R 2 c * y c = lam2 * ∑ c : Fin 3, R 0 c * y c := by
                  simp_rw [hp2, mul_assoc, ← Finset.mul_sum]
                _ = (ℓ : ZMod 5) * lam2 := by rw [hsum0]; dsimp [S]; ring
            rw [hsum2, ← distInt_mod5_nat_eq_zmod5 (β 2) m ℓ lam2]
            exact hd2
        · have hnot_e1 : ∀ i1 i2 : Fin 3, i1 ≠ i2 →
              ¬ ((R i1 0 = 0 ∧ R i1 2 = 0) ∧ (R i2 0 = 0 ∧ R i2 2 = 0)) :=
            fun i1 i2 hne h ↦ htwo_e1 ⟨i1, i2, hne, h⟩
          have hnot_e2 : ∀ i1 i2 : Fin 3, i1 ≠ i2 →
              ¬ ((R i1 0 = 0 ∧ R i1 1 = 0) ∧ (R i2 0 = 0 ∧ R i2 1 = 0)) :=
            fun i1 i2 hne h ↦ htwo_e2 ⟨i1, i2, hne, h⟩
          rcases zmod5_3x3_cube_hit R hno_z0 hR_col hnot_e1 hnot_e2 hall_prop
              (qMod5 γ₀) (fun i ↦ qMod5 (β i)) with
            ⟨y0, y1, y2, hy0_g, hy1_nz, hy2_nz, hg⟩
          let y : Fin 3 → ZMod 5 := ![y0, y1, y2]
          refine ⟨1, y, le_rfl, by omega, ?_, hy1_nz, hy2_nz, fun i ↦ ?_⟩
          · have h1mul : ((1 : ℕ) : ℝ) * γ₀ = γ₀ := by push_cast; ring
            rw [h1mul]; exact fifth_le_distInt_of_isGood123 _ _ hy0_g
          · have h1mul : ((1 : ℕ) : ℝ) * β i = β i := by push_cast; ring
            rw [h1mul]
            apply fifth_le_distInt_of_isGood123
            simpa [Fin.sum_univ_three, y] using hg i

/-- **`s = 1` Mod-`5` Shift-Scale Solver (`3` Remaining Rows with No Zero Row or Column)** -/
theorem exists_f5_shift_scale_s1 {k : ℕ} (hk3 : 3 ≤ k) (σ₀ : Fin k)
    (γ₀ : ℝ) (β : Fin 3 → ℝ) (R : Fin 3 → Fin k → ZMod 5)
    (hR_row : ∀ i : Fin 3, ∃ a : Fin k, R i a ≠ 0)
    (hR_col : ∀ a : Fin k, ∃ i : Fin 3, R i a ≠ 0) :
    ∃ (m : ℕ) (y : Fin k → ZMod 5),
      1 ≤ m ∧ m ≤ 4 ∧
      (1 : ℝ) / 5 ≤ distInt ((m : ℝ) * γ₀ + ((y σ₀).val : ℝ) / 5) ∧
      (∀ a : Fin k, a ≠ σ₀ → y a ≠ 0) ∧
      (∀ i : Fin 3,
        (1 : ℝ) / 5 ≤
          distInt ((m : ℝ) * β i + ((∑ a : Fin k, R i a * y a).val : ℝ) / 5)) := by
  rcases hR_col σ₀ with ⟨i_star, hi_star⟩
  let i1 : Fin 3 := i_star.succAbove 0
  let i2 : Fin 3 := i_star.succAbove 1
  let rem1 : Finset (Fin k) := Finset.univ.erase σ₀
  have hrem1_pos : 0 < rem1.card := by
    dsimp [rem1]
    rw [Finset.card_erase_of_mem (Finset.mem_univ σ₀), Finset.card_univ, Fintype.card_fin]
    omega
  have hex_σ₁ : ∃ σ₁ ∈ rem1, R i1 σ₀ ≠ 0 ∨ R i1 σ₁ ≠ 0 := by
    by_cases h0 : R i1 σ₀ ≠ 0
    · rcases Finset.card_pos.mp hrem1_pos with ⟨σ₁, hσ₁⟩
      exact ⟨σ₁, hσ₁, Or.inl h0⟩
    · have h0' : R i1 σ₀ = 0 := Classical.not_not.mp h0
      rcases hR_row i1 with ⟨a, ha⟩
      have ha_ne : a ≠ σ₀ := fun h ↦ ha (by rwa [h])
      exact ⟨a, Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩, Or.inr ha⟩
  rcases hex_σ₁ with ⟨σ₁, hσ₁_mem, hi1_ok⟩
  have h10 : σ₁ ≠ σ₀ := (Finset.mem_erase.mp hσ₁_mem).1
  let rem2 : Finset (Fin k) := rem1.erase σ₁
  have hrem2_pos : 0 < rem2.card := by
    dsimp [rem2, rem1]
    rw [Finset.card_erase_of_mem hσ₁_mem, Finset.card_erase_of_mem (Finset.mem_univ σ₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hex_σ₂ : ∃ σ₂ ∈ rem2, R i2 σ₀ ≠ 0 ∨ R i2 σ₁ ≠ 0 ∨ R i2 σ₂ ≠ 0 := by
    by_cases h01 : R i2 σ₀ ≠ 0 ∨ R i2 σ₁ ≠ 0
    · rcases Finset.card_pos.mp hrem2_pos with ⟨σ₂, hσ₂⟩
      exact ⟨σ₂, hσ₂, h01.elim Or.inl (fun h1 ↦ Or.inr (Or.inl h1))⟩
    · rcases hR_row i2 with ⟨a, ha⟩
      have ha0 : a ≠ σ₀ := fun h ↦ h01 (Or.inl (by rwa [← h]))
      have ha1 : a ≠ σ₁ := fun h ↦ h01 (Or.inr (by rwa [← h]))
      have ha_mem : a ∈ rem2 :=
        Finset.mem_erase.mpr ⟨ha1, Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩⟩
      exact ⟨a, ha_mem, Or.inr (Or.inr ha)⟩
  rcases hex_σ₂ with ⟨σ₂, hσ₂_mem, hi2_ok⟩
  have h21 : σ₂ ≠ σ₁ := (Finset.mem_erase.mp hσ₂_mem).1
  have h20 : σ₂ ≠ σ₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hσ₂_mem).2).1
  let σ : Fin 3 → Fin k := ![σ₀, σ₁, σ₂]
  let R3 : Fin 3 → Fin 3 → ZMod 5 := fun i c ↦ R i (σ c)
  have hR3_row : ∀ i : Fin 3, ∃ c : Fin 3, R3 i c ≠ 0 := by
    intro i
    by_cases his : i = i_star
    · subst his; exact ⟨0, hi_star⟩
    · rcases Fin.exists_succAbove_eq his with ⟨j, rfl⟩
      rcases fin2_cases j with rfl | rfl
      · rcases hi1_ok with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      · rcases hi2_ok with h | h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
        · exact ⟨2, h⟩
  have hR3_col : ∀ c : Fin 3, ∃ i : Fin 3, R3 i c ≠ 0 := fun c ↦ hR_col (σ c)
  let tail3 : Finset (Fin k) := rem2.erase σ₂
  let c_tail : Fin 3 → ZMod 5 := fun i ↦ ∑ a ∈ tail3, R i a
  let β' : Fin 3 → ℝ := fun i ↦ β i + ((c_tail i).val : ℝ) / 5
  rcases exists_f5_shift_scale_s1_three γ₀ β' R3 hR3_row hR3_col with
    ⟨m, y3, hm1, hm4, hdγ, hy1_nz, hy2_nz, hrows⟩
  have hm_zmod_nz : (m : ZMod 5) ≠ 0 := by
    intro h0
    have hdvd : 5 ∣ m := (ZMod.natCast_eq_zero_iff m 5).mp h0
    omega
  let y : Fin k → ZMod 5 := fun a ↦
    if a = σ₀ then y3 0
    else if a = σ₁ then y3 1
    else if a = σ₂ then y3 2
    else (m : ZMod 5)
  refine ⟨m, y, hm1, hm4, ?_, ?_, ?_⟩
  · have hy0 : y σ₀ = y3 0 := by dsimp [y]; simp
    rw [hy0]; exact hdγ
  · intro a ha0
    dsimp [y]
    simp only [ha0, ↓reduceIte]
    split_ifs
    · exact hy1_nz
    · exact hy2_nz
    · exact hm_zmod_nz
  · intro i
    have hsum_eq : (∑ a : Fin k, R i a * y a) =
        (∑ c : Fin 3, R3 i c * y3 c) + (m : ZMod 5) * c_tail i := by
      have hm0 : σ₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ σ₀
      rw [← Finset.add_sum_erase _ _ hm0, ← Finset.add_sum_erase _ _ hσ₁_mem,
        ← Finset.add_sum_erase _ _ hσ₂_mem]
      have hy0_eq : y σ₀ = y3 0 := by dsimp [y]; simp
      have hy1_eq : y σ₁ = y3 1 := by dsimp [y]; simp [h10]
      have hy2_eq : y σ₂ = y3 2 := by dsimp [y]; simp [h20, h21]
      have htail_eq : (∑ a ∈ tail3, R i a * y a) = (m : ZMod 5) * c_tail i := by
        dsimp [c_tail]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha2 : a ≠ σ₂ := (Finset.mem_erase.mp ha).1
        have ha1 : a ≠ σ₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        have ha0 : a ≠ σ₀ :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).2).1
        dsimp [y]; simp [ha0, ha1, ha2, mul_comm]
      rw [hy0_eq, hy1_eq, hy2_eq, htail_eq]
      dsimp [R3, σ]
      rw [Fin.sum_univ_three]
      dsimp
      ring
    let S3_val : ℤ := ((∑ c : Fin 3, R3 i c * y3 c).val : ℤ)
    let Stot_val : ℤ := ((∑ a : Fin k, R i a * y a).val : ℤ)
    let mZ : ℤ := (m : ℤ)
    let cZ : ℤ := ((c_tail i).val : ℤ)
    have hdvd : (5 : ℤ) ∣ (mZ * cZ + S3_val - Stot_val) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (mZ * cZ + S3_val - Stot_val) 5).mp
      dsimp [mZ, cZ, S3_val, Stot_val]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hsum_eq]
      ring
    rcases hdvd with ⟨q_int, hq_int⟩
    have hdiff : (m : ℝ) * β' i + ((∑ c : Fin 3, R3 i c * y3 c).val : ℝ) / 5 =
        ((m : ℝ) * β i + ((∑ a : Fin k, R i a * y a).val : ℝ) / 5) + (q_int : ℝ) := by
      have hR : (mZ : ℝ) * (cZ : ℝ) + (S3_val : ℝ) - (Stot_val : ℝ) = 5 * (q_int : ℝ) := by
        exact_mod_cast hq_int
      dsimp [mZ, cZ, S3_val, Stot_val] at hR
      push_cast at hR
      dsimp [β']
      linarith
    have hri := hrows i
    rwa [hdiff, distInt_add_int] at hri

end TruthMines.LonelyRunnerCodimensionFour
