import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false

/-!
# Pure Algebraic `𝔽_5` Five-Hyperplane Non-Covering Theorem (`s = 0`, All `k ≥ 3`)

Proves that for every `k ≥ 3` and every `5 × k` matrix `R : Fin 5 → Fin k → ZMod 5` with:
1. no zero row (`∀ i : Fin 5, ∃ a : Fin k, R i a ≠ 0`),
2. every column of Hamming weight at least `2` (`∀ a : Fin k, 2 ≤ #{i | R i a ≠ 0}`), and
3. no two distinct columns proportional over `ZMod 5`,

there exists a nowhere-zero vector `y : Fin k → ZMod 5` (`∀ a, y a ≠ 0`) on which all five row
sums `∑ a, R i a * y a` (`i : Fin 5`) are nonzero in `ZMod 5`.

This supplies the `s = 0` (`Sdiv5 = ∅`, pure `5`-torsion point `x ∈ (1/5 ℤ)^n ∩ charSubtorus C`)
branch of the codimension-`5` no-free-coordinate Lonely Runner collapse for all `n = k + 5 ≥ 8`.
-/

namespace TruthMines.LonelyRunnerCodimensionFive

open scoped BigOperators

private def nzFinset5 : Finset (ZMod 5) := Finset.univ.erase 0

private lemma mem_nzFinset5 {x : ZMod 5} : x ∈ nzFinset5 ↔ x ≠ 0 := by
  simp [nzFinset5]

private lemma nzFinset5_card : nzFinset5.card = 4 := by decide

private def cubeNz (m : ℕ) : Finset (Fin m → ZMod 5) :=
  Fintype.piFinset (fun _ : Fin m ↦ nzFinset5)

private lemma mem_cubeNz {m : ℕ} {y : Fin m → ZMod 5} :
    y ∈ cubeNz m ↔ ∀ b : Fin m, y b ≠ 0 := by
  simp [cubeNz, Fintype.mem_piFinset, mem_nzFinset5]

private lemma cubeNz_card (m : ℕ) : (cubeNz m).card = 4 ^ m := by
  simp [cubeNz, Fintype.card_piFinset, nzFinset5_card]

private lemma one_ne_zero_z5 : (1 : ZMod 5) ≠ 0 := by decide
private lemma two_ne_zero_z5 : (2 : ZMod 5) ≠ 0 := by decide
private lemma one_sub_two_ne_zero_z5 : (1 : ZMod 5) - 2 ≠ 0 := by decide

/-! ### Section 1: Column Weight `2` or `3` via `≤ 3`-Hyperplane Avoidance -/

private lemma exists_nz_vec_avoiding_le_three
    (m : ℕ) (Z : Finset (Fin 5)) (hZ : Z.card ≤ 3)
    (T : Fin 5 → Fin m → ZMod 5) :
    ∃ v : Fin m → ZMod 5, (∀ b : Fin m, v b ≠ 0) ∧
      (∀ i ∈ Z, (∃ b : Fin m, T i b ≠ 0) → (∑ b : Fin m, T i b * v b) ≠ 0) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction m with
  | zero =>
    refine ⟨fun b ↦ Fin.elim0 b, fun b ↦ Fin.elim0 b, ?_⟩
    rintro i _ ⟨b, _⟩
    exact Fin.elim0 b
  | succ m ih =>
    rcases ih (fun i b ↦ T i b.castSucc) with ⟨v0, hv0_nz, hv0_ok⟩
    let s : Fin 5 → ZMod 5 := fun i ↦ ∑ b : Fin m, T i b.castSucc * v0 b
    let badX : Fin 5 → ZMod 5 := fun i ↦
      if T i (Fin.last m) = 0 then 0 else -(s i) * (T i (Fin.last m))⁻¹
    have hlt : (Z.image badX).card < nzFinset5.card := by
      calc (Z.image badX).card ≤ Z.card := Finset.card_image_le
        _ ≤ 3 := hZ
        _ < 4 := by norm_num
        _ = nzFinset5.card := nzFinset5_card.symm
    have hnot_sub : ¬ (nzFinset5 ⊆ Z.image badX) := fun hsub ↦
      not_le.mpr hlt (Finset.card_le_card hsub)
    rcases Finset.not_subset.mp hnot_sub with ⟨x, hxU, hx_not⟩
    let v : Fin (m + 1) → ZMod 5 := Fin.snoc v0 x
    refine ⟨v, ?_, ?_⟩
    · intro b
      refine Fin.lastCases ?_ ?_ b
      · simpa [v] using mem_nzFinset5.mp hxU
      · intro c; simpa [v] using hv0_nz c
    · intro i hiZ hex
      rw [Fin.sum_univ_castSucc]
      have hhead : (∑ c : Fin m, T i c.castSucc * v c.castSucc) = s i := by
        dsimp [s, v]; simp
      have hlast : T i (Fin.last m) * v (Fin.last m) = T i (Fin.last m) * x := by
        dsimp [v]; simp
      rw [hhead, hlast]
      by_cases hlast0 : T i (Fin.last m) = 0
      · rw [hlast0, zero_mul, add_zero]
        apply hv0_ok i hiZ
        rcases hex with ⟨b, hb⟩
        revert hb
        refine Fin.lastCases ?_ ?_ b
        · intro hb; exact False.elim (hb hlast0)
        · intro c hc; exact ⟨c, hc⟩
      · intro hsum0
        apply hx_not
        refine Finset.mem_image.mpr ⟨i, hiZ, ?_⟩
        dsimp [badX]
        split_ifs
        have hx_eq : T i (Fin.last m) * x = -(s i) := eq_neg_of_add_eq_zero_right hsum0
        calc -(s i) * (T i (Fin.last m))⁻¹
            = (T i (Fin.last m) * x) * (T i (Fin.last m))⁻¹ := by rw [hx_eq]
          _ = x * (T i (Fin.last m) * (T i (Fin.last m))⁻¹) := by ring
          _ = x := by rw [mul_inv_cancel₀ hlast0, mul_one]

private lemma f5_s0_case_le_three {m : ℕ}
    (R : Fin 5 → Fin (m + 1) → ZMod 5)
    (hnz_row : ∀ i : Fin 5, ∃ a : Fin (m + 1), R i a ≠ 0)
    (a₀ : Fin (m + 1))
    (hge2 : 2 ≤ ((Finset.univ : Finset (Fin 5)).filter (fun i ↦ R i a₀ ≠ 0)).card)
    (hle3 : ((Finset.univ : Finset (Fin 5)).filter (fun i ↦ R i a₀ ≠ 0)).card ≤ 3) :
    ∃ y : Fin (m + 1) → ZMod 5, (∀ a : Fin (m + 1), y a ≠ 0) ∧
      (∀ i : Fin 5, (∑ a : Fin (m + 1), R i a * y a) ≠ 0) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let NZ : Finset (Fin 5) := Finset.univ.filter (fun i ↦ R i a₀ ≠ 0)
  let Z : Finset (Fin 5) := Finset.univ.filter (fun i ↦ R i a₀ = 0)
  have hpart : NZ.card + Z.card = 5 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 5))) (p := fun i ↦ R i a₀ ≠ 0)
    simpa [NZ, Z] using h
  have hZ_le3 : Z.card ≤ 3 := by dsimp [NZ] at hge2; omega
  let ι : Fin m → Fin (m + 1) := a₀.succAbove
  let T : Fin 5 → Fin m → ZMod 5 := fun i b ↦ R i (ι b)
  rcases exists_nz_vec_avoiding_le_three m Z hZ_le3 T with ⟨y', hy'_nz, hy'_Z⟩
  let s : Fin 5 → ZMod 5 := fun i ↦ ∑ b : Fin m, R i (ι b) * y' b
  let badY0 : Fin 5 → ZMod 5 := fun i ↦ -(R i a₀)⁻¹ * s i
  have hlt : (NZ.image badY0).card < nzFinset5.card := by
    calc (NZ.image badY0).card ≤ NZ.card := Finset.card_image_le
      _ ≤ 3 := hle3
      _ < 4 := by norm_num
      _ = nzFinset5.card := nzFinset5_card.symm
  have hnot_sub : ¬ (nzFinset5 ⊆ NZ.image badY0) := fun hsub ↦
    not_le.mpr hlt (Finset.card_le_card hsub)
  rcases Finset.not_subset.mp hnot_sub with ⟨y₀, hy₀_mem, hy₀_not⟩
  let y : Fin (m + 1) → ZMod 5 := a₀.insertNth y₀ y'
  refine ⟨y, ?_, ?_⟩
  · intro a
    by_cases ha : a = a₀
    · subst ha
      simpa [y] using mem_nzFinset5.mp hy₀_mem
    · rcases Fin.exists_succAbove_eq ha with ⟨b, rfl⟩
      simpa [y] using hy'_nz b
  · intro i
    rw [Fin.sum_univ_succAbove _ a₀]
    have hy0 : y a₀ = y₀ := Fin.insertNth_apply_same (α := fun _ ↦ ZMod 5) a₀ y₀ y'
    have hyb : ∀ b : Fin m, y (a₀.succAbove b) = y' b :=
      Fin.insertNth_apply_succAbove (α := fun _ ↦ ZMod 5) a₀ y₀ y'
    simp_rw [hy0, hyb]
    change R i a₀ * y₀ + s i ≠ 0
    by_cases hi0 : R i a₀ = 0
    · rw [hi0, zero_mul, zero_add]
      apply hy'_Z i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩)
      rcases hnz_row i with ⟨a, ha⟩
      have hne : a ≠ a₀ := fun h ↦ ha (h ▸ hi0)
      rcases Fin.exists_succAbove_eq hne with ⟨b, rfl⟩
      exact ⟨b, ha⟩
    · intro hsum0
      apply hy₀_not
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩, ?_⟩
      dsimp [badY0]
      have heq : R i a₀ * y₀ = -(s i) := eq_neg_of_add_eq_zero_right hsum0
      calc -(R i a₀)⁻¹ * s i = (R i a₀)⁻¹ * (R i a₀ * y₀) := by rw [heq]; ring
        _ = ((R i a₀)⁻¹ * R i a₀) * y₀ := by ring
        _ = y₀ := by rw [inv_mul_cancel₀ hi0, one_mul]

/-! ### Section 2: Column Weight `4` via `f5_hyperplane_subset_nz` -/

private lemma f5_hyperplane_subset_nz {m : ℕ}
    (F L₀ : Fin m → ZMod 5)
    (hL₀ : ∃ b : Fin m, L₀ b ≠ 0)
    (hF : ∃ b : Fin m, F b ≠ 0)
    (hsub : ∀ v : Fin m → ZMod 5, (∀ b : Fin m, v b ≠ 0) →
      (∑ b : Fin m, F b * v b) = 0 → (∑ b : Fin m, L₀ b * v b) = 0) :
    ((Finset.univ : Finset (Fin m)).filter (fun b ↦ F b ≠ 0)).card = 1 ∨
      ∃ μ : ZMod 5, μ ≠ 0 ∧ ∀ b : Fin m, F b = μ * L₀ b := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let suppF : Finset (Fin m) := Finset.univ.filter (fun b ↦ F b ≠ 0)
  by_cases hcard1 : suppF.card = 1
  · exact Or.inl hcard1
  · right
    rcases hF with ⟨b₁, hb₁_nz⟩
    have hb₁_mem : b₁ ∈ suppF := Finset.mem_filter.mpr ⟨Finset.mem_univ b₁, hb₁_nz⟩
    have hgt1 : 1 < suppF.card := by
      have hpos : 0 < suppF.card := Finset.card_pos.mpr ⟨b₁, hb₁_mem⟩
      omega
    rcases Finset.exists_ne_of_one_lt_card hgt1 b₁ with ⟨b₂, hb₂_mem, hb₂_ne⟩
    have hb₂_nz : F b₂ ≠ 0 := (Finset.mem_filter.mp hb₂_mem).2
    -- Prove `L₀ b * F b₁ = L₀ b₁ * F b` for every `b : Fin m`:
    have hprop : ∀ b : Fin m, L₀ b * F b₁ = L₀ b₁ * F b := by
      intro b
      by_cases hbb₁ : b = b₁
      · subst hbb₁; ring
      · by_cases hFb : F b ≠ 0
        · -- `b ≠ b₁` and `F b ≠ 0`: vary `v b ∈ nzFinset5` (`≥ 3 ≥ 2` values make `v b₁ ≠ 0`):
          let Rset : Finset (Fin m) := (Finset.univ.erase b₁).erase b
          let C₀ : ZMod 5 := ∑ c ∈ Rset, F c
          let badT : ZMod 5 := -(F b)⁻¹ * C₀
          let goodT : Finset (ZMod 5) := nzFinset5.erase badT
          have hgood_card : 3 ≤ goodT.card := by
            have hle := Finset.card_erase_le (s := nzFinset5) (a := badT)
            by_cases hmem : badT ∈ nzFinset5
            · rw [Finset.card_erase_of_mem hmem, nzFinset5_card]; omega
            · rw [Finset.erase_eq_of_notMem hmem, nzFinset5_card]; omega
          have hgt1_T : 1 < goodT.card := by omega
          rcases Finset.card_pos.mp (by omega : 0 < goodT.card) with ⟨t₁, ht₁_mem⟩
          rcases Finset.exists_ne_of_one_lt_card hgt1_T t₁ with ⟨t₂, ht₂_mem, ht₂₁_ne⟩
          let mkV (t : ZMod 5) : Fin m → ZMod 5 := fun c ↦
            if c = b₁ then -(F b₁)⁻¹ * (F b * t + C₀)
            else if c = b then t else 1
          have hmkV_ok : ∀ t ∈ goodT,
              (∀ c : Fin m, mkV t c ≠ 0) ∧ (∑ c : Fin m, F c * mkV t c) = 0 := by
            intro t ht
            rcases Finset.mem_erase.mp ht with ⟨ht_ne_bad, ht_nz5⟩
            have ht_nz : t ≠ 0 := mem_nzFinset5.mp ht_nz5
            have hlin_nz : F b * t + C₀ ≠ 0 := by
              intro h0
              apply ht_ne_bad
              have h1 : F b * t = -C₀ := eq_neg_of_add_eq_zero_right h0
              calc t = ((F b)⁻¹ * F b) * t := by rw [inv_mul_cancel₀ hFb, one_mul]
                _ = (F b)⁻¹ * (F b * t) := by ring
                _ = -(F b)⁻¹ * C₀ := by rw [h1]; ring
            refine ⟨?_, ?_⟩
            · intro c; dsimp [mkV]
              split_ifs with hc1 hcb
              · exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb₁_nz)) hlin_nz
              · exact ht_nz
              · exact one_ne_zero_z5
            · have hm1 : b₁ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ b₁
              have hmb : b ∈ (Finset.univ : Finset (Fin m)).erase b₁ :=
                Finset.mem_erase.mpr ⟨hbb₁, Finset.mem_univ b⟩
              rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hmb]
              have hv1 : mkV t b₁ = -(F b₁)⁻¹ * (F b * t + C₀) := by dsimp [mkV]; simp
              have hvb : mkV t b = t := by dsimp [mkV]; simp [hbb₁]
              have hrest : (∑ c ∈ Rset, F c * mkV t c) = C₀ := by
                dsimp [C₀]
                refine Finset.sum_congr rfl fun c hc ↦ ?_
                have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
                have hc1 : c ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
                dsimp [mkV]; simp [hc1, hcb]
              change F b₁ * mkV t b₁ + (F b * mkV t b + ∑ c ∈ Rset, F c * mkV t c) = 0
              rw [hv1, hvb, hrest]
              calc F b₁ * (-(F b₁)⁻¹ * (F b * t + C₀)) + (F b * t + C₀)
                  = (-(F b₁ * (F b₁)⁻¹) + 1) * (F b * t + C₀) := by ring
                _ = 0 := by rw [mul_inv_cancel₀ hb₁_nz]; ring
          have hL1 := hsub (mkV t₁) (hmkV_ok t₁ ht₁_mem).1 (hmkV_ok t₁ ht₁_mem).2
          have hL2 := hsub (mkV t₂) (hmkV_ok t₂ ht₂_mem).1 (hmkV_ok t₂ ht₂_mem).2
          have hdiff : (∑ c : Fin m, L₀ c * (mkV t₁ c - mkV t₂ c)) = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, hL1, hL2, sub_self]
          have hm1 : b₁ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ b₁
          have hmb : b ∈ (Finset.univ : Finset (Fin m)).erase b₁ :=
            Finset.mem_erase.mpr ⟨hbb₁, Finset.mem_univ b⟩
          rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hmb] at hdiff
          have hrest0 : (∑ c ∈ Rset, L₀ c * (mkV t₁ c - mkV t₂ c)) = 0 := by
            refine Finset.sum_eq_zero fun c hc ↦ ?_
            have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
            have hc1 : c ≠ b₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            dsimp [mkV]; simp [hc1, hcb]
          change L₀ b₁ * (mkV t₁ b₁ - mkV t₂ b₁) +
            (L₀ b * (mkV t₁ b - mkV t₂ b) + ∑ c ∈ Rset, L₀ c * (mkV t₁ c - mkV t₂ c)) = 0 at hdiff
          rw [hrest0, add_zero] at hdiff
          have hd1 : mkV t₁ b₁ - mkV t₂ b₁ = -(F b₁)⁻¹ * F b * (t₁ - t₂) := by
            dsimp [mkV]; simp; ring
          have hdb : mkV t₁ b - mkV t₂ b = t₁ - t₂ := by
            dsimp [mkV]; simp [hbb₁]
          rw [hd1, hdb] at hdiff
          have hmul : (L₀ b * F b₁ - L₀ b₁ * F b) * (F b₁)⁻¹ * (t₁ - t₂) = 0 := by
            calc (L₀ b * F b₁ - L₀ b₁ * F b) * (F b₁)⁻¹ * (t₁ - t₂)
                = L₀ b * (F b₁ * (F b₁)⁻¹) * (t₁ - t₂) +
                  L₀ b₁ * (-(F b₁)⁻¹ * F b * (t₁ - t₂)) := by ring
              _ = L₀ b₁ * (-(F b₁)⁻¹ * F b * (t₁ - t₂)) + L₀ b * (t₁ - t₂) := by
                  rw [mul_inv_cancel₀ hb₁_nz]; ring
              _ = 0 := hdiff
          have hdt_nz : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr ht₂₁_ne.symm
          have h1 := (mul_eq_zero.mp hmul).resolve_right hdt_nz
          have h2 := (mul_eq_zero.mp h1).resolve_right (inv_ne_zero hb₁_nz)
          exact sub_eq_zero.mp h2
        · -- `F b = 0`: `b ≠ b₁` and `b ≠ b₂` (since `F b₂ ≠ 0`); vary `v b ∈ {1, 2}`:
          have hFb0 : F b = 0 := Classical.not_not.mp hFb
          have hbb₂ : b ≠ b₂ := fun h ↦ hb₂_nz (h ▸ hFb0)
          let Rset : Finset (Fin m) := ((Finset.univ.erase b₁).erase b₂).erase b
          let C₁ : ZMod 5 := ∑ c ∈ Rset, F c
          have hex_x₂ : ∃ x₂ : ZMod 5, x₂ ≠ 0 ∧ F b₂ * x₂ + C₁ ≠ 0 := by
            by_cases h1 : F b₂ * 1 + C₁ = 0
            · refine ⟨2, two_ne_zero_z5, fun h2 ↦ hb₂_nz ?_⟩
              calc F b₂ = (F b₂ * 2 + C₁) - (F b₂ * 1 + C₁) := by ring
                _ = 0 := by rw [h2, h1, sub_self]
            · exact ⟨1, one_ne_zero_z5, h1⟩
          rcases hex_x₂ with ⟨x₂, hx₂_nz, hlin_nz⟩
          let x₁ : ZMod 5 := -(F b₁)⁻¹ * (F b₂ * x₂ + C₁)
          have hx₁_nz : x₁ ≠ 0 :=
            mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hb₁_nz)) hlin_nz
          let mkW (t : ZMod 5) : Fin m → ZMod 5 := fun c ↦
            if c = b₁ then x₁ else if c = b₂ then x₂ else if c = b then t else 1
          have hmkW_ok : ∀ t : ZMod 5, t ≠ 0 →
              (∀ c : Fin m, mkW t c ≠ 0) ∧ (∑ c : Fin m, F c * mkW t c) = 0 := by
            intro t ht_nz
            refine ⟨?_, ?_⟩
            · intro c; dsimp [mkW]
              split_ifs
              · exact hx₁_nz
              · exact hx₂_nz
              · exact ht_nz
              · exact one_ne_zero_z5
            · have hm1 : b₁ ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ b₁
              have hm2 : b₂ ∈ (Finset.univ : Finset (Fin m)).erase b₁ :=
                Finset.mem_erase.mpr ⟨hb₂_ne, Finset.mem_univ b₂⟩
              have hmb : b ∈ ((Finset.univ : Finset (Fin m)).erase b₁).erase b₂ :=
                Finset.mem_erase.mpr ⟨hbb₂, Finset.mem_erase.mpr ⟨hbb₁, Finset.mem_univ b⟩⟩
              rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2,
                ← Finset.add_sum_erase _ _ hmb]
              have hw1 : mkW t b₁ = x₁ := by dsimp [mkW]; simp
              have hw2 : mkW t b₂ = x₂ := by dsimp [mkW]; simp [hb₂_ne]
              have hrest : (∑ c ∈ Rset, F c * mkW t c) = C₁ := by
                dsimp [C₁]
                refine Finset.sum_congr rfl fun c hc ↦ ?_
                have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
                have hc2 : c ≠ b₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
                have hc1 : c ≠ b₁ :=
                  (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2).1
                dsimp [mkW]; simp [hc1, hc2, hcb]
              change F b₁ * mkW t b₁ +
                (F b₂ * mkW t b₂ + (F b * mkW t b + ∑ c ∈ Rset, F c * mkW t c)) = 0
              rw [hw1, hw2, hFb0, zero_mul, zero_add, hrest]
              dsimp [x₁]
              calc F b₁ * (-(F b₁)⁻¹ * (F b₂ * x₂ + C₁)) + (F b₂ * x₂ + C₁)
                  = (-(F b₁ * (F b₁)⁻¹) + 1) * (F b₂ * x₂ + C₁) := by ring
                _ = 0 := by rw [mul_inv_cancel₀ hb₁_nz]; ring
          have hL1 := hsub (mkW 1) (hmkW_ok 1 one_ne_zero_z5).1 (hmkW_ok 1 one_ne_zero_z5).2
          have hL2 := hsub (mkW 2) (hmkW_ok 2 two_ne_zero_z5).1 (hmkW_ok 2 two_ne_zero_z5).2
          have hdiff : (∑ c : Fin m, L₀ c * (mkW 1 c - mkW 2 c)) = 0 := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, hL1, hL2, sub_self]
          rw [Finset.sum_eq_single b] at hdiff
          · have hwb : mkW 1 b - mkW 2 b = 1 - 2 := by
              dsimp [mkW]; simp [hbb₁, hbb₂]
            rw [hwb] at hdiff
            have hL0b : L₀ b = 0 := (mul_eq_zero.mp hdiff).resolve_right one_sub_two_ne_zero_z5
            rw [hL0b, hFb0, zero_mul, mul_zero]
          · intro c _ hcb
            have hwc : mkW 1 c - mkW 2 c = 0 := by
              dsimp [mkW]; by_cases hc1 : c = b₁ <;> by_cases hc2 : c = b₂ <;> simp [hc1, hc2, hcb]
            rw [hwc, mul_zero]
          · intro hnot; exact (hnot (Finset.mem_univ b)).elim
    have hL₀b₁_nz : L₀ b₁ ≠ 0 := by
      intro h0
      rcases hL₀ with ⟨b, hb⟩
      have h := hprop b
      rw [h0, zero_mul] at h
      exact hb ((mul_eq_zero.mp h).resolve_right hb₁_nz)
    refine ⟨F b₁ * (L₀ b₁)⁻¹, mul_ne_zero hb₁_nz (inv_ne_zero hL₀b₁_nz), fun b ↦ ?_⟩
    have h := hprop b
    calc F b = (L₀ b₁)⁻¹ * (L₀ b₁ * F b) := by
          rw [← mul_assoc, inv_mul_cancel₀ hL₀b₁_nz, one_mul]
      _ = (L₀ b₁)⁻¹ * (L₀ b * F b₁) := by rw [← h]
      _ = (F b₁ * (L₀ b₁)⁻¹) * L₀ b := by ring

private lemma f5_s0_case_eq_four {m : ℕ} (hm2 : 2 ≤ m)
    (R : Fin 5 → Fin (m + 1) → ZMod 5)
    (hnz_row : ∀ i : Fin 5, ∃ a : Fin (m + 1), R i a ≠ 0)
    (hcol_ge4 : ∀ a : Fin (m + 1),
      4 ≤ ((Finset.univ : Finset (Fin 5)).filter (fun i ↦ R i a ≠ 0)).card)
    (hcol_nonprop : ∀ a b : Fin (m + 1), a ≠ b →
      ¬ ∃ μ : ZMod 5, ∀ i : Fin 5, R i b = μ * R i a)
    (a₀ : Fin (m + 1))
    (ha₀4 : ((Finset.univ : Finset (Fin 5)).filter (fun i ↦ R i a₀ ≠ 0)).card = 4) :
    ∃ y : Fin (m + 1) → ZMod 5, (∀ a : Fin (m + 1), y a ≠ 0) ∧
      (∀ i : Fin 5, (∑ a : Fin (m + 1), R i a * y a) ≠ 0) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_contra hno
  let NZ : Finset (Fin 5) := Finset.univ.filter (fun i ↦ R i a₀ ≠ 0)
  let Z : Finset (Fin 5) := Finset.univ.filter (fun i ↦ R i a₀ = 0)
  have hpart : NZ.card + Z.card = 5 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 5))) (p := fun i ↦ R i a₀ ≠ 0)
    simpa [NZ, Z] using h
  have hZ1 : Z.card = 1 := by dsimp [NZ] at ha₀4; omega
  rcases Finset.card_eq_one.mp hZ1 with ⟨i₀, hi₀_eq⟩
  have hi₀_mem : i₀ ∈ Z := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
  have hRi₀_a₀ : R i₀ a₀ = 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hNZ_eq : NZ = Finset.univ.erase i₀ := by
    ext i
    simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · intro hnz hi
      subst hi; exact hnz hRi₀_a₀
    · intro hne h0
      have hm : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩
      rw [hi₀_eq, Finset.mem_singleton] at hm
      exact hne hm
  let ι : Fin m → Fin (m + 1) := a₀.succAbove
  let L₀ : Fin m → ZMod 5 := fun b ↦ R i₀ (ι b)
  have hL₀_nz : ∃ b : Fin m, L₀ b ≠ 0 := by
    rcases hnz_row i₀ with ⟨a, ha⟩
    have hne : a ≠ a₀ := fun h ↦ ha (h ▸ hRi₀_a₀)
    rcases Fin.exists_succAbove_eq hne with ⟨b, rfl⟩
    exact ⟨b, ha⟩
  let S : Fin 5 → Fin m → ZMod 5 := fun i b ↦ -(R i a₀)⁻¹ * R i (ι b)
  -- For any `v ∈ (𝔽_5^*)^m` with `L₀ · v ≠ 0`, `{S i · v : i ∈ NZ}` must be `{1, 2, 3, 4}`:
  have hbij : ∀ v : Fin m → ZMod 5, (∀ b : Fin m, v b ≠ 0) →
      (∑ b : Fin m, L₀ b * v b) ≠ 0 →
      (∀ i ∈ NZ, (∑ b : Fin m, S i b * v b) ≠ 0) ∧
      (∀ i₁ ∈ NZ, ∀ i₂ ∈ NZ, i₁ ≠ i₂ →
        (∑ b : Fin m, S i₁ b * v b) ≠ (∑ b : Fin m, S i₂ b * v b)) := by
    intro v hv_nz hL₀v
    let badVal : Fin 5 → ZMod 5 := fun i ↦ ∑ b : Fin m, S i b * v b
    have hsub_nz5 : nzFinset5 ⊆ NZ.image badVal := by
      by_contra hnot_sub
      rcases Finset.not_subset.mp hnot_sub with ⟨y₀, hy₀_mem, hy₀_not⟩
      apply hno
      let y : Fin (m + 1) → ZMod 5 := a₀.insertNth y₀ v
      refine ⟨y, ?_, ?_⟩
      · intro a
        by_cases ha : a = a₀
        · subst ha; simpa [y] using mem_nzFinset5.mp hy₀_mem
        · rcases Fin.exists_succAbove_eq ha with ⟨b, rfl⟩
          simpa [y] using hv_nz b
      · intro i
        rw [Fin.sum_univ_succAbove _ a₀]
        have hy0 : y a₀ = y₀ := Fin.insertNth_apply_same (α := fun _ ↦ ZMod 5) a₀ y₀ v
        have hyb : ∀ b : Fin m, y (a₀.succAbove b) = v b :=
          Fin.insertNth_apply_succAbove (α := fun _ ↦ ZMod 5) a₀ y₀ v
        simp_rw [hy0, hyb]
        by_cases hi : i = i₀
        · subst hi
          rw [hRi₀_a₀, zero_mul, zero_add]
          exact hL₀v
        · have hiNZ : i ∈ NZ := by
            rw [hNZ_eq]; exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
          have hRa₀_nz : R i a₀ ≠ 0 := (Finset.mem_filter.mp hiNZ).2
          intro hsum0
          apply hy₀_not
          refine Finset.mem_image.mpr ⟨i, hiNZ, ?_⟩
          have heq : R i a₀ * y₀ = -(∑ b : Fin m, R i (ι b) * v b) :=
            eq_neg_of_add_eq_zero_right hsum0
          dsimp [badVal, S]
          calc ∑ b : Fin m, -(R i a₀)⁻¹ * R i (ι b) * v b
              = -(R i a₀)⁻¹ * (∑ b : Fin m, R i (ι b) * v b) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
            _ = (R i a₀)⁻¹ * (R i a₀ * y₀) := by rw [heq]; ring
            _ = y₀ := by rw [← mul_assoc, inv_mul_cancel₀ hRa₀_nz, one_mul]
    have h4_le : 4 ≤ (NZ.image badVal).card := by
      rw [← nzFinset5_card]; exact Finset.card_le_card hsub_nz5
    have hle_4 : (NZ.image badVal).card ≤ 4 :=
      le_trans Finset.card_image_le (by exact le_of_eq ha₀4)
    have himg_card4 : (NZ.image badVal).card = 4 := by omega
    have himg_eq : NZ.image badVal = nzFinset5 :=
      Finset.eq_of_subset_of_card_le hsub_nz5 (by rw [nzFinset5_card, himg_card4])
    refine ⟨?_, ?_⟩
    · intro i hiNZ h0
      have hmem : badVal i ∈ nzFinset5 := by
        rw [← himg_eq]; exact Finset.mem_image_of_mem badVal hiNZ
      exact (mem_nzFinset5.mp hmem) h0
    · intro i₁ hi₁ i₂ hi₂ hne heq
      have hinj : Set.InjOn badVal NZ :=
        Finset.injOn_of_card_image_eq (by rw [himg_card4]; exact ha₀4.symm)
      exact hne (hinj hi₁ hi₂ heq)
  -- Pick one `v₀ ∈ (𝔽_5^*)^m` with `L₀ · v₀ ≠ 0` (`1 ≤ 3` hyperplanes!):
  rcases exists_nz_vec_avoiding_le_three m ({i₀} : Finset (Fin 5)) (by simp)
      (fun i b ↦ R i (ι b)) with ⟨v₀, hv₀_nz, hv₀_ok⟩
  have hL₀_v₀ : (∑ b : Fin m, L₀ b * v₀ b) ≠ 0 :=
    hv₀_ok i₀ (Finset.mem_singleton_self i₀) hL₀_nz
  have hS_nz : ∀ i ∈ NZ, ∃ b : Fin m, S i b ≠ 0 := by
    intro i hiNZ
    by_contra hall0
    have hall0' : ∀ b : Fin m, S i b = 0 := fun b ↦
      Classical.not_not.mp fun h ↦ hall0 ⟨b, h⟩
    exact (hbij v₀ hv₀_nz hL₀_v₀).1 i hiNZ (by simp [hall0'])
  have hS_diff_nz : ∀ i₁ ∈ NZ, ∀ i₂ ∈ NZ, i₁ ≠ i₂ →
      ∃ b : Fin m, S i₁ b - S i₂ b ≠ 0 := by
    intro i₁ hi₁ i₂ hi₂ hne
    by_contra hall0
    have hall0' : ∀ b : Fin m, S i₁ b = S i₂ b := fun b ↦
      sub_eq_zero.mp (Classical.not_not.mp fun h ↦ hall0 ⟨b, h⟩)
    exact (hbij v₀ hv₀_nz hL₀_v₀).2 i₁ hi₁ i₂ hi₂ hne (by simp [hall0'])
  -- Every `S i` (`i ∈ NZ`) and every `S i₁ - S i₂` (`i₁ ≠ i₂ ∈ NZ`) satisfies `f5_hyperplane_subset_nz`:
  have hS_dich : ∀ i ∈ NZ,
      ((Finset.univ : Finset (Fin m)).filter (fun b ↦ S i b ≠ 0)).card = 1 ∨
      ∃ μ : ZMod 5, μ ≠ 0 ∧ ∀ b : Fin m, S i b = μ * L₀ b := by
    intro i hiNZ
    apply f5_hyperplane_subset_nz (S i) L₀ hL₀_nz (hS_nz i hiNZ)
    intro v hv_nz hSv0
    by_contra hLv_nz
    exact (hbij v hv_nz hLv_nz).1 i hiNZ hSv0
  have hD_dich : ∀ i₁ ∈ NZ, ∀ i₂ ∈ NZ, i₁ ≠ i₂ →
      ((Finset.univ : Finset (Fin m)).filter (fun b ↦ S i₁ b - S i₂ b ≠ 0)).card = 1 ∨
      ∃ μ : ZMod 5, μ ≠ 0 ∧ ∀ b : Fin m, S i₁ b - S i₂ b = μ * L₀ b := by
    intro i₁ hi₁ i₂ hi₂ hne
    apply f5_hyperplane_subset_nz (fun b ↦ S i₁ b - S i₂ b) L₀ hL₀_nz
      (hS_diff_nz i₁ hi₁ i₂ hi₂ hne)
    intro v hv_nz hDv0
    by_contra hLv_nz
    apply (hbij v hv_nz hLv_nz).2 i₁ hi₁ i₂ hi₂ hne
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    exact hDv0
  -- Not all `i ∈ NZ` can satisfy `S i = μ_i • L₀`:
  have hex_wt1 : ∃ i₁ ∈ NZ,
      ((Finset.univ : Finset (Fin m)).filter (fun b ↦ S i₁ b ≠ 0)).card = 1 := by
    by_contra hnone
    have hall_prop : ∀ i ∈ NZ, ∃ μ : ZMod 5, μ ≠ 0 ∧ ∀ b : Fin m, S i b = μ * L₀ b := by
      intro i hiNZ
      exact (hS_dich i hiNZ).resolve_left fun h1 ↦ hnone ⟨i, hiNZ, h1⟩
    choose μ hμ using fun i : NZ ↦ hall_prop i.1 i.2
    -- Every `b : Fin m` must have `L₀ b ≠ 0` (else column `ι b` of `R` is identically `0`!):
    have hL₀_all_nz : ∀ b : Fin m, L₀ b ≠ 0 := by
      intro b hb0
      have hcol0 : ∀ i : Fin 5, R i (ι b) = 0 := by
        intro i
        by_cases hi : i = i₀
        · subst hi; exact hb0
        · have hiNZ : i ∈ NZ := by
            rw [hNZ_eq]; exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
          have hRa₀_nz : R i a₀ ≠ 0 := (Finset.mem_filter.mp hiNZ).2
          have hSb := (hμ ⟨i, hiNZ⟩).2 b
          rw [hb0, mul_zero] at hSb
          dsimp [S] at hSb
          exact (mul_eq_zero.mp hSb).resolve_left (neg_ne_zero.mpr (inv_ne_zero hRa₀_nz))
      have hge4 := hcol_ge4 (ι b)
      simp [hcol0] at hge4
    let b₁ : Fin m := ⟨0, by omega⟩
    let b₂ : Fin m := ⟨1, by omega⟩
    have hb₁₂ : b₁ ≠ b₂ := by intro h; have := congrArg Fin.val h; norm_num at this
    have hι₁₂ : ι b₁ ≠ ι b₂ := fun h ↦ hb₁₂ (Fin.succAbove_right_injective h)
    apply hcol_nonprop (ι b₁) (ι b₂) hι₁₂
    refine ⟨L₀ b₂ * (L₀ b₁)⁻¹, fun i ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi
      change L₀ b₂ = L₀ b₂ * (L₀ b₁)⁻¹ * L₀ b₁
      rw [mul_assoc, inv_mul_cancel₀ (hL₀_all_nz b₁), mul_one]
    · have hiNZ : i ∈ NZ := by
        rw [hNZ_eq]; exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      have hRa₀_nz : R i a₀ ≠ 0 := (Finset.mem_filter.mp hiNZ).2
      have hS1 := (hμ ⟨i, hiNZ⟩).2 b₁
      have hS2 := (hμ ⟨i, hiNZ⟩).2 b₂
      have hR_eq : ∀ b : Fin m, R i (ι b) = -(R i a₀) * S i b := fun b ↦ by
        dsimp [S]
        calc R i (ι b) = ((R i a₀) * (R i a₀)⁻¹) * R i (ι b) := by
              rw [mul_inv_cancel₀ hRa₀_nz, one_mul]
          _ = -(R i a₀) * (-(R i a₀)⁻¹ * R i (ι b)) := by ring
      rw [hR_eq b₁, hR_eq b₂, hS1, hS2]
      calc -(R i a₀) * (μ ⟨i, hiNZ⟩ * L₀ b₂)
          = -(R i a₀) * (μ ⟨i, hiNZ⟩ * (L₀ b₂ * ((L₀ b₁)⁻¹ * L₀ b₁))) := by
              rw [inv_mul_cancel₀ (hL₀_all_nz b₁), mul_one]
        _ = L₀ b₂ * (L₀ b₁)⁻¹ * (-(R i a₀) * (μ ⟨i, hiNZ⟩ * L₀ b₁)) := by ring
  rcases hex_wt1 with ⟨i₁, hi₁NZ, hwt1⟩
  rcases Finset.card_eq_one.mp hwt1 with ⟨b₁, hb₁_eq⟩
  have hb₁_mem : b₁ ∈ Finset.univ.filter (fun b : Fin m ↦ S i₁ b ≠ 0) := by
    rw [hb₁_eq]; exact Finset.mem_singleton_self b₁
  have hSi₁_b₁ : S i₁ b₁ ≠ 0 := (Finset.mem_filter.mp hb₁_mem).2
  have hSi₁_other : ∀ b : Fin m, b ≠ b₁ → S i₁ b = 0 := by
    intro b hne
    by_contra hnz
    have hm : b ∈ Finset.univ.filter (fun c : Fin m ↦ S i₁ c ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hnz⟩
    rw [hb₁_eq, Finset.mem_singleton] at hm
    exact hne hm
  -- Pick `b₂ ≠ b₁` in `Fin m` (`m ≥ 2`):
  have hm_card : 1 < (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  rcases Finset.exists_ne_of_one_lt_card hm_card b₁ with ⟨b₂, _, hb₂₁_ne⟩
  have hRi₁_b₂ : R i₁ (ι b₂) = 0 := by
    have h0 := hSi₁_other b₂ hb₂₁_ne
    dsimp [S] at h0
    have hRa₀_nz : R i₁ a₀ ≠ 0 := (Finset.mem_filter.mp hi₁NZ).2
    exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (inv_ne_zero hRa₀_nz))
  -- Since `hcol_ge4 (ι b₂)` and `R i₁ (ι b₂) = 0`, all other `4` rows of column `ι b₂` are nonzero!
  have hcol_b₂_other : ∀ i : Fin 5, i ≠ i₁ → R i (ι b₂) ≠ 0 := by
    intro i hne h0
    have hsub : Finset.univ.filter (fun r : Fin 5 ↦ R r (ι b₂) ≠ 0) ⊆
        (Finset.univ.erase i₁).erase i := by
      intro r hr
      have hrnz : R r (ι b₂) ≠ 0 := (Finset.mem_filter.mp hr).2
      refine Finset.mem_erase.mpr ⟨fun hri ↦ hrnz (hri ▸ h0),
        Finset.mem_erase.mpr ⟨fun hr1 ↦ hrnz (hr1 ▸ hRi₁_b₂), Finset.mem_univ r⟩⟩
    have hle := Finset.card_le_card hsub
    have hcard_er : ((Finset.univ.erase i₁).erase i).card = 3 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
    have hge4 := hcol_ge4 (ι b₂)
    omega
  have hL₀_b₂ : L₀ b₂ ≠ 0 := by
    have hi₀_ne_i₁ : i₀ ≠ i₁ := fun h ↦ by
      rw [← h] at hi₁NZ
      exact (Finset.mem_filter.mp hi₁NZ).2 hRi₀_a₀
    exact hcol_b₂_other i₀ hi₀_ne_i₁
  let NZ_rem : Finset (Fin 5) := NZ.erase i₁
  have hNZ_rem_card : NZ_rem.card = 3 := by
    dsimp [NZ_rem]; rw [Finset.card_erase_of_mem hi₁NZ, ha₀4]
  have hS_b₂_nz : ∀ i ∈ NZ_rem, S i b₂ ≠ 0 := by
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hne, hiNZ⟩
    have hRa₀_nz : R i a₀ ≠ 0 := (Finset.mem_filter.mp hiNZ).2
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hRa₀_nz)) (hcol_b₂_other i hne)
  -- On `NZ_rem` (`3` rows), at most `1` row has `S i b₁ = 0` (since `hcol_ge4 (ι b₁)`):
  let NZ_b₁ : Finset (Fin 5) := NZ_rem.filter (fun i ↦ S i b₁ ≠ 0)
  have hNZ_b₁_ge2 : 2 ≤ NZ_b₁.card := by
    let Z_b₁ : Finset (Fin 5) := NZ_rem.filter (fun i ↦ S i b₁ = 0)
    have hsum : NZ_b₁.card + Z_b₁.card = 3 := by
      have h := Finset.card_filter_add_card_filter_not (s := NZ_rem) (p := fun i ↦ S i b₁ ≠ 0)
      simpa [NZ_b₁, Z_b₁, hNZ_rem_card] using h
    have hZ_le1 : Z_b₁.card ≤ 1 := by
      have hsub : Z_b₁ ⊆ Finset.univ.filter (fun i : Fin 5 ↦ R i (ι b₁) = 0) := by
        intro i hi
        rcases Finset.mem_filter.mp hi with ⟨hi_rem, hSb0⟩
        have hiNZ : i ∈ NZ := (Finset.mem_erase.mp hi_rem).2
        have hRa₀_nz : R i a₀ ≠ 0 := (Finset.mem_filter.mp hiNZ).2
        have hRb0 : R i (ι b₁) = 0 :=
          (mul_eq_zero.mp hSb0).resolve_left (neg_ne_zero.mpr (inv_ne_zero hRa₀_nz))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hRb0⟩
      have h5 : ((Finset.univ : Finset (Fin 5)).filter (fun i ↦ R i (ι b₁) ≠ 0)).card +
          ((Finset.univ : Finset (Fin 5)).filter (fun i ↦ R i (ι b₁) = 0)).card = 5 := by
        simpa using Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin 5))) (p := fun i ↦ R i (ι b₁) ≠ 0)
      have hge4 := hcol_ge4 (ι b₁)
      have hle := Finset.card_le_card hsub
      omega
    omega
  rcases Finset.card_pos.mp (by omega : 0 < NZ_b₁.card) with ⟨i₃, hi₃_mem⟩
  rcases Finset.exists_ne_of_one_lt_card (by omega : 1 < NZ_b₁.card) i₃ with
    ⟨i₄, hi₄_mem, hi₄₃_ne⟩
  -- Both `S i₃` and `S i₄` are nonzero at BOTH `b₁` and `b₂`, hence `S i₃ = μ₃ • L₀` and `S i₄ = μ₄ • L₀`:
  have hget_mu : ∀ i ∈ NZ_b₁, ∃ μ : ZMod 5, μ ≠ 0 ∧ ∀ b : Fin m, S i b = μ * L₀ b := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨hi_rem, hSb₁⟩
    have hSb₂ : S i b₂ ≠ 0 := hS_b₂_nz i hi_rem
    have hiNZ : i ∈ NZ := (Finset.mem_erase.mp hi_rem).2
    refine (hS_dich i hiNZ).resolve_left fun h1 ↦ ?_
    have hpair : ({b₁, b₂} : Finset (Fin m)) ⊆
        Finset.univ.filter (fun b : Fin m ↦ S i b ≠ 0) := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ b₁, hSb₁⟩
      · rw [Finset.mem_singleton.mp hb']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b₂, hSb₂⟩
    have h2 : 2 ≤ ((Finset.univ : Finset (Fin m)).filter (fun b ↦ S i b ≠ 0)).card := by
      rw [← Finset.card_pair hb₂₁_ne.symm]
      exact Finset.card_le_card hpair
    omega
  rcases hget_mu i₃ hi₃_mem with ⟨μ₃, hμ₃_nz, hSi₃⟩
  rcases hget_mu i₄ hi₄_mem with ⟨μ₄, hμ₄_nz, hSi₄⟩
  have hL₀_b₁ : L₀ b₁ ≠ 0 := by
    intro h0
    have hSb₁ := (Finset.mem_filter.mp hi₃_mem).2
    rw [hSi₃ b₁, h0, mul_zero] at hSb₁
    exact hSb₁ rfl
  -- For `i ∈ {i₃, i₄}`, `S i - S i₁` forces `μ * L₀ b₁ = S i₁ b₁`:
  have hforce_mu : ∀ (i : Fin 5) (μ : ZMod 5),
      i ∈ NZ_rem → μ ≠ 0 → (∀ b : Fin m, S i b = μ * L₀ b) → μ * L₀ b₁ = S i₁ b₁ := by
    intro i μ hi_rem hμ_nz hSi
    rcases Finset.mem_erase.mp hi_rem with ⟨hi_ne1, hiNZ⟩
    rcases hD_dich i hiNZ i₁ hi₁NZ hi_ne1 with hwtD1 | ⟨ν, _, hD_prop⟩
    · have hDb₂_nz : S i b₂ - S i₁ b₂ ≠ 0 := by
        rw [hSi b₂, hSi₁_other b₂ hb₂₁_ne, sub_zero]
        exact mul_ne_zero hμ_nz hL₀_b₂
      have hb₂_in : b₂ ∈ Finset.univ.filter (fun b : Fin m ↦ S i b - S i₁ b ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b₂, hDb₂_nz⟩
      by_contra hne_b₁
      have hb₁_in : b₁ ∈ Finset.univ.filter (fun b : Fin m ↦ S i b - S i₁ b ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b₁, by rw [hSi b₁]; exact sub_ne_zero.mpr hne_b₁⟩
      have hpair : ({b₁, b₂} : Finset (Fin m)) ⊆
          Finset.univ.filter (fun b : Fin m ↦ S i b - S i₁ b ≠ 0) := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact hb₁_in
        · rw [Finset.mem_singleton.mp hb']; exact hb₂_in
      have h2 : 2 ≤ ((Finset.univ : Finset (Fin m)).filter (fun b ↦ S i b - S i₁ b ≠ 0)).card := by
        rw [← Finset.card_pair hb₂₁_ne.symm]
        exact Finset.card_le_card hpair
      omega
    · exfalso
      have hb₂_eq := hD_prop b₂
      rw [hSi b₂, hSi₁_other b₂ hb₂₁_ne, sub_zero] at hb₂_eq
      have hμν : μ = ν := mul_right_cancel₀ hL₀_b₂ hb₂_eq
      have hb₁_eq := hD_prop b₁
      rw [hSi b₁, ← hμν] at hb₁_eq
      have h0 : S i₁ b₁ = 0 := by
        have : μ * L₀ b₁ - (μ * L₀ b₁ - S i₁ b₁) = μ * L₀ b₁ - μ * L₀ b₁ := by rw [hb₁_eq]
        simpa using this
      exact hSi₁_b₁ h0
  have h3_eq := hforce_mu i₃ μ₃ (Finset.mem_filter.mp hi₃_mem).1 hμ₃_nz hSi₃
  have h4_eq := hforce_mu i₄ μ₄ (Finset.mem_filter.mp hi₄_mem).1 hμ₄_nz hSi₄
  have hμ_eq : μ₃ = μ₄ := mul_right_cancel₀ hL₀_b₁ (h3_eq.trans h4_eq.symm)
  rcases hS_diff_nz i₃ ((Finset.mem_erase.mp (Finset.mem_filter.mp hi₃_mem).1).2)
      i₄ ((Finset.mem_erase.mp (Finset.mem_filter.mp hi₄_mem).1).2) hi₄₃_ne.symm with ⟨b, hb⟩
  apply hb
  rw [hSi₃ b, hSi₄ b, hμ_eq, sub_self]
