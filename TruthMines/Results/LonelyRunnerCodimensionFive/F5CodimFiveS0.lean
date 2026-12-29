module

public import TruthMines.Results.LonelyRunnerCodimensionFour.F5KernelAndG2
public import Mathlib.Data.Fintype.Pi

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

@[expose] public section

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
    simpa only [NZ, Z, not_not, Finset.card_univ, Fintype.card_fin] using h
  have hZ_le3 : Z.card ≤ 3 := by
    have : 2 ≤ NZ.card := hge2
    omega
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
      have heq : R i a₀ * y₀ = -(s i) := eq_neg_of_add_eq_zero_left hsum0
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
    rcases Finset.exists_mem_ne hgt1 b₁ with ⟨b₂, hb₂_mem, hb₂_ne⟩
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
            dsimp [goodT]
            by_cases hmem : badT ∈ nzFinset5
            · rw [Finset.card_erase_of_mem hmem, nzFinset5_card]
            · rw [Finset.erase_eq_of_notMem hmem, nzFinset5_card]; norm_num
          have hgt1_T : 1 < goodT.card := by omega
          rcases Finset.card_pos.mp (by omega : 0 < goodT.card) with ⟨t₁, ht₁_mem⟩
          rcases Finset.exists_mem_ne hgt1_T t₁ with ⟨t₂, ht₂_mem, ht₂₁_ne⟩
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
              have h1 : F b * t = -C₀ := eq_neg_of_add_eq_zero_left h0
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
    simpa only [NZ, Z, not_not, Finset.card_univ, Fintype.card_fin] using h
  have hZ1 : Z.card = 1 := by
    have : NZ.card = 4 := ha₀4
    omega
  rcases Finset.card_eq_one.mp hZ1 with ⟨i₀, hi₀_eq⟩
  have hi₀_mem : i₀ ∈ Z := by rw [hi₀_eq]; exact Finset.mem_singleton_self i₀
  have hRi₀_a₀ : R i₀ a₀ = 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hNZ_eq : NZ = Finset.univ.erase i₀ := by
    ext i
    simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · intro hnz
      exact ⟨fun hi ↦ hnz (hi ▸ hRi₀_a₀), trivial⟩
    · rintro ⟨hne, _⟩ h0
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
            eq_neg_of_add_eq_zero_left hsum0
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
      (Finset.eq_of_subset_of_card_le hsub_nz5 (by rw [himg_card4, nzFinset5_card])).symm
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
  rcases Finset.exists_mem_ne hm_card b₁ with ⟨b₂, _, hb₂₁_ne⟩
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
      simpa only [NZ_b₁, Z_b₁, not_not, hNZ_rem_card] using h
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
        simpa only [not_not, Finset.card_univ, Fintype.card_fin] using
          Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin 5))) (p := fun i ↦ R i (ι b₁) ≠ 0)
      have hge4 := hcol_ge4 (ι b₁)
      have hle := Finset.card_le_card hsub
      omega
    omega
  rcases Finset.card_pos.mp (by omega : 0 < NZ_b₁.card) with ⟨i₃, hi₃_mem⟩
  rcases Finset.exists_mem_ne (by omega : 1 < NZ_b₁.card) i₃ with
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
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hSb₁⟩
      · rw [Finset.mem_singleton.mp hb']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b₂, hSb₂⟩
    have h2 : 2 ≤ ((Finset.univ : Finset (Fin m)).filter (fun b ↦ S i b ≠ 0)).card := by
      have hpc : ({b₁, b₂} : Finset (Fin m)).card = 2 := Finset.card_pair hb₂₁_ne.symm
      rw [← hpc]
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
        have hpc : ({b₁, b₂} : Finset (Fin m)).card = 2 := Finset.card_pair hb₂₁_ne.symm
        rw [← hpc]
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

/-! ### Section 3: Column Weight `5` (`∀ i a, R i a ≠ 0`) and Full `s = 0` Assembly -/

private def zeroSlice (m : ℕ) (v : Fin m → ZMod 5) : Finset (Fin m → ZMod 5) :=
  (cubeNz m).filter (fun y ↦ (∑ b : Fin m, v b * y b) = 0)

private lemma mem_zeroSlice {m : ℕ} {v y : Fin m → ZMod 5} :
    y ∈ zeroSlice m v ↔ (∀ b : Fin m, y b ≠ 0) ∧ (∑ b : Fin m, v b * y b) = 0 := by
  simp [zeroSlice, mem_cubeNz]

private lemma zeroSlice_card_all_nz :
    ∀ (m : ℕ), 1 ≤ m → ∀ (v : Fin m → ZMod 5), (∀ b : Fin m, v b ≠ 0) →
      if m % 2 = 1 then 5 * (zeroSlice m v).card + 4 = 4 ^ m
      else 5 * (zeroSlice m v).card = 4 ^ m + 4
  | 0, hm, _, _ => by omega
  | 1, _, v, hv => by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      have hemp : zeroSlice 1 v = ∅ := by
        ext y
        simp only [mem_zeroSlice, Finset.notMem_empty, iff_false, not_and, Fin.sum_univ_one]
        intro hy
        exact mul_ne_zero (hv 0) (hy 0)
      rw [hemp]; simp
  | d + 2, _, v, hv => by
      have : Fact (Nat.Prime 5) := ⟨by decide⟩
      let m : ℕ := d + 1
      have hm1 : 1 ≤ m := by omega
      let v' : Fin m → ZMod 5 := fun b ↦ v b.castSucc
      have hv' : ∀ b : Fin m, v' b ≠ 0 := fun b ↦ hv b.castSucc
      have ih := zeroSlice_card_all_nz m hm1 v' hv'
      have hsub : zeroSlice m v' ⊆ cubeNz m := Finset.filter_subset _ _
      let compl : Finset (Fin m → ZMod 5) := cubeNz m \ zeroSlice m v'
      have hcompl_add : compl.card + (zeroSlice m v').card = 4 ^ m := by
        rw [Finset.card_sdiff_add_card_eq_card hsub, cubeNz_card]
      let vL : ZMod 5 := v (Fin.last m)
      have hvL_nz : vL ≠ 0 := hv (Fin.last m)
      let extFn (w : Fin m → ZMod 5) : Fin (m + 1) → ZMod 5 :=
        Fin.snoc w (-vL⁻¹ * ∑ b : Fin m, v' b * w b)
      have hext_inj : Function.Injective extFn := by
        intro w₁ w₂ h
        ext b
        have hb := congrArg (fun f ↦ f b.castSucc) h
        simpa [extFn] using hb
      have himg_eq : zeroSlice (m + 1) v = compl.image extFn := by
        ext y
        simp only [Finset.mem_image, compl, Finset.mem_sdiff, mem_cubeNz, mem_zeroSlice]
        constructor
        · rintro ⟨hy_nz, hy_sum⟩
          let w : Fin m → ZMod 5 := fun b ↦ y b.castSucc
          have hw_nz : ∀ b : Fin m, w b ≠ 0 := fun b ↦ hy_nz b.castSucc
          rw [Fin.sum_univ_castSucc] at hy_sum
          have hw_sum_nz : (∑ b : Fin m, v' b * w b) ≠ 0 := by
            intro h0
            change (∑ b : Fin m, v' b * w b) + vL * y (Fin.last m) = 0 at hy_sum
            rw [h0, zero_add] at hy_sum
            exact mul_ne_zero hvL_nz (hy_nz (Fin.last m)) hy_sum
          refine ⟨w, ⟨hw_nz, fun h ↦ hw_sum_nz h.2⟩, ?_⟩
          have hyL : y (Fin.last m) = -vL⁻¹ * ∑ b : Fin m, v' b * w b := by
            change (∑ b : Fin m, v' b * w b) + vL * y (Fin.last m) = 0 at hy_sum
            have heq : vL * y (Fin.last m) = -(∑ b : Fin m, v' b * w b) :=
              eq_neg_of_add_eq_zero_right hy_sum
            calc y (Fin.last m) = vL⁻¹ * (vL * y (Fin.last m)) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hvL_nz, one_mul]
              _ = -vL⁻¹ * ∑ b : Fin m, v' b * w b := by rw [heq]; ring
          ext c
          refine Fin.lastCases ?_ ?_ c
          · simpa [extFn] using hyL.symm
          · intro b; simp [extFn, w]
        · rintro ⟨w, ⟨hw_nz, hw_not⟩, rfl⟩
          have hw_sum_nz : (∑ b : Fin m, v' b * w b) ≠ 0 := fun h0 ↦ hw_not ⟨hw_nz, h0⟩
          refine ⟨?_, ?_⟩
          · intro c
            refine Fin.lastCases ?_ ?_ c
            · simpa [extFn] using mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hvL_nz)) hw_sum_nz
            · intro b; simpa [extFn] using hw_nz b
          · rw [Fin.sum_univ_castSucc]
            have hhead : (∑ b : Fin m, v b.castSucc * extFn w b.castSucc) =
                ∑ b : Fin m, v' b * w b := by
              refine Finset.sum_congr rfl fun b _ ↦ by simp [extFn, v']
            have hlast : v (Fin.last m) * extFn w (Fin.last m) =
                vL * (-vL⁻¹ * ∑ b : Fin m, v' b * w b) := by
              simp [extFn, vL]
            rw [hhead, hlast]
            calc (∑ b : Fin m, v' b * w b) + vL * (-vL⁻¹ * ∑ b : Fin m, v' b * w b)
                = (1 - vL * vL⁻¹) * (∑ b : Fin m, v' b * w b) := by ring
              _ = 0 := by rw [mul_inv_cancel₀ hvL_nz]; ring
      have hcard_next : (zeroSlice (m + 1) v).card = compl.card := by
        change (zeroSlice (d + 2) v).card = _ at *
        rw [himg_eq, Finset.card_image_of_injective _ hext_inj]
      have hpow : 4 ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ, mul_comm]
      change if (m + 1) % 2 = 1 then 5 * (zeroSlice (m + 1) v).card + 4 = 4 ^ (m + 1)
        else 5 * (zeroSlice (m + 1) v).card = 4 ^ (m + 1) + 4
      split_ifs at ih with hmod
      · have hmod1 : ¬ (m + 1) % 2 = 1 := by omega
        simp only [hmod1, ↓reduceIte, hcard_next, hpow]
        omega
      · have hmod1 : (m + 1) % 2 = 1 := by omega
        simp only [hmod1, ↓reduceIte, hcard_next, hpow]
        omega

private lemma zeroSlice_card_le_quarter {m : ℕ}
    (H : Fin (m + 1) → ZMod 5) (hH : ∃ b₀ : Fin (m + 1), H b₀ ≠ 0) :
    (zeroSlice (m + 1) H).card ≤ 4 ^ m := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases hH with ⟨b₀, hb₀_nz⟩
  let π : (Fin (m + 1) → ZMod 5) → (Fin m → ZMod 5) := fun y c ↦ y (b₀.succAbove c)
  have hmaps : ∀ y ∈ zeroSlice (m + 1) H, π y ∈ cubeNz m := by
    intro y hy
    rw [mem_cubeNz]
    exact fun c ↦ (mem_zeroSlice.mp hy).1 (b₀.succAbove c)
  have hinj : Set.InjOn π (zeroSlice (m + 1) H) := by
    intro y₁ hy₁ y₂ hy₂ hπ
    have hs₁ := (mem_zeroSlice.mp hy₁).2
    have hs₂ := (mem_zeroSlice.mp hy₂).2
    rw [Fin.sum_univ_succAbove _ b₀] at hs₁ hs₂
    have hrest_eq : (∑ c : Fin m, H (b₀.succAbove c) * y₁ (b₀.succAbove c)) =
        ∑ c : Fin m, H (b₀.succAbove c) * y₂ (b₀.succAbove c) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc := congrArg (fun f ↦ f c) hπ
      dsimp [π] at hc
      rw [hc]
    have hmul : H b₀ * y₁ b₀ = H b₀ * y₂ b₀ := by
      have h1 : H b₀ * y₁ b₀ = -(∑ c : Fin m, H (b₀.succAbove c) * y₁ (b₀.succAbove c)) :=
        eq_neg_of_add_eq_zero_left hs₁
      have h2 : H b₀ * y₂ b₀ = -(∑ c : Fin m, H (b₀.succAbove c) * y₂ (b₀.succAbove c)) :=
        eq_neg_of_add_eq_zero_left hs₂
      rw [h1, h2, hrest_eq]
    have hyb₀ : y₁ b₀ = y₂ b₀ := mul_left_cancel₀ hb₀_nz hmul
    ext a
    by_cases ha : a = b₀
    · subst ha; exact hyb₀
    · rcases Fin.exists_succAbove_eq ha with ⟨c, rfl⟩
      exact congrArg (fun f ↦ f c) hπ
  rw [← cubeNz_card m]
  exact Finset.card_le_card_of_injOn π hmaps hinj

private def IsProperOneSplit {k : ℕ} (u v : Fin k → ZMod 5) : Prop :=
  ∃ (a_star : Fin k) (lam : ZMod 5),
    lam ≠ 0 ∧ v a_star ≠ lam * u a_star ∧ ∀ b : Fin k, b ≠ a_star → v b = lam * u b

private lemma pow4_ge_four_of_pos : ∀ n : ℕ, 1 ≤ n → 4 ≤ 4 ^ n
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 2, _ => by
      have h := pow4_ge_four_of_pos (n + 1) (by omega)
      rw [pow_succ]; omega

private lemma zeroSlice_inter_ge_eight_of_not_one_split {d : ℕ} (hd1 : 1 ≤ d)
    (u v : Fin (d + 3) → ZMod 5)
    (hu : ∀ a : Fin (d + 3), u a ≠ 0)
    (hv : ∀ a : Fin (d + 3), v a ≠ 0)
    (hnot_split : ¬ IsProperOneSplit u v) :
    8 ≤ (zeroSlice (d + 3) u ∩ zeroSlice (d + 3) v).card := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_cases hprop : ∃ lam : ZMod 5, ∀ a : Fin (d + 3), v a = lam * u a
  · rcases hprop with ⟨lam, hlam⟩
    have hlam_nz : lam ≠ 0 := by
      intro h0; have := hlam 0; rw [h0, zero_mul] at this; exact hv 0 this
    have heq : zeroSlice (d + 3) v = zeroSlice (d + 3) u := by
      ext y
      simp only [mem_zeroSlice, hlam]
      have hmul : (∑ b : Fin (d + 3), lam * u b * y b) =
          lam * ∑ b : Fin (d + 3), u b * y b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hmul, mul_eq_zero]
      simp [hlam_nz]
    rw [heq, Finset.inter_self]
    have hcard := zeroSlice_card_all_nz (d + 3) (by omega) u hu
    have hpow4 : 256 ≤ 4 ^ (d + 3) := by
      have h1 : 4 ≤ 4 ^ d := pow4_ge_four_of_pos d hd1
      calc 256 = 4 * 64 := by norm_num
        _ ≤ 4 ^ d * 4 ^ 3 := Nat.mul_le_mul_right 64 h1
        _ = 4 ^ (d + 3) := by rw [← pow_add]
    split_ifs at hcard <;> omega
  · let b₀ : Fin (d + 3) := 0
    let lam₀ : ZMod 5 := v b₀ * (u b₀)⁻¹
    have hlam₀_nz : lam₀ ≠ 0 := mul_ne_zero (hv b₀) (inv_ne_zero (hu b₀))
    have hvb₀ : v b₀ = lam₀ * u b₀ := by
      dsimp [lam₀]; rw [mul_assoc, inv_mul_cancel₀ (hu b₀), mul_one]
    have hex_b₁ : ∃ b₁ : Fin (d + 3), v b₁ ≠ lam₀ * u b₁ := by
      by_contra hall
      exact hprop ⟨lam₀, fun a ↦ Classical.not_not.mp fun h ↦ hall ⟨a, h⟩⟩
    rcases hex_b₁ with ⟨b₁, hvb₁_ne⟩
    have hb₁_ne0 : b₁ ≠ b₀ := fun h ↦ hvb₁_ne (h ▸ hvb₀)
    let lam₁ : ZMod 5 := v b₁ * (u b₁)⁻¹
    have hlam₁_nz : lam₁ ≠ 0 := mul_ne_zero (hv b₁) (inv_ne_zero (hu b₁))
    have hvb₁ : v b₁ = lam₁ * u b₁ := by
      dsimp [lam₁]; rw [mul_assoc, inv_mul_cancel₀ (hu b₁), mul_one]
    have hlam_ne : lam₀ ≠ lam₁ := fun h ↦ hvb₁_ne (h ▸ hvb₁)
    rcases Fin.exists_succAbove_eq hb₁_ne0 with ⟨c₁, hb₁_eq⟩
    let ι : Fin (d + 1) → Fin (d + 3) := fun r ↦ b₀.succAbove (c₁.succAbove r)
    let H₁ : Fin (d + 1) → ZMod 5 := fun r ↦ v (ι r) - lam₁ * u (ι r)
    let H₂ : Fin (d + 1) → ZMod 5 := fun r ↦ v (ι r) - lam₀ * u (ι r)
    have hH₁_nz : ∃ r : Fin (d + 1), H₁ r ≠ 0 := by
      by_contra hall0
      apply hnot_split
      refine ⟨b₀, lam₁, hlam₁_nz, fun h0 ↦ hlam_ne (mul_right_cancel₀ (hu b₀) (hvb₀.symm.trans h0)), ?_⟩
      intro a ha
      rcases Fin.exists_succAbove_eq ha with ⟨c, rfl⟩
      by_cases hc : c = c₁
      · subst hc; rw [hb₁_eq]; exact hvb₁
      · rcases Fin.exists_succAbove_eq hc with ⟨r, rfl⟩
        exact sub_eq_zero.mp (Classical.not_not.mp fun hr ↦ hall0 ⟨r, hr⟩)
    have hH₂_nz : ∃ r : Fin (d + 1), H₂ r ≠ 0 := by
      by_contra hall0
      apply hnot_split
      refine ⟨b₁, lam₀, hlam₀_nz, hvb₁_ne, ?_⟩
      intro a ha
      by_cases ha0 : a = b₀
      · subst ha0; exact hvb₀
      · rcases Fin.exists_succAbove_eq ha0 with ⟨c, rfl⟩
        have hc : c ≠ c₁ := fun h ↦ ha (by rw [h, hb₁_eq])
        rcases Fin.exists_succAbove_eq hc with ⟨r, rfl⟩
        exact sub_eq_zero.mp (Classical.not_not.mp fun hr ↦ hall0 ⟨r, hr⟩)
    have hZ1_le : (zeroSlice (d + 1) H₁).card ≤ 4 ^ d := zeroSlice_card_le_quarter H₁ hH₁_nz
    have hZ2_le : (zeroSlice (d + 1) H₂).card ≤ 4 ^ d := zeroSlice_card_le_quarter H₂ hH₂_nz
    let G : Finset (Fin (d + 1) → ZMod 5) :=
      (cubeNz (d + 1) \ zeroSlice (d + 1) H₁) \ zeroSlice (d + 1) H₂
    have hG_ge8 : 8 ≤ G.card := by
      have hsub_u : cubeNz (d + 1) ⊆ G ∪ (zeroSlice (d + 1) H₁ ∪ zeroSlice (d + 1) H₂) := by
        intro w hw
        by_cases hA : w ∈ zeroSlice (d + 1) H₁
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ hA)
        · by_cases hB : w ∈ zeroSlice (d + 1) H₂
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ hB)
          · exact Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hw, hA⟩, hB⟩)
      have hleA := Finset.card_le_card hsub_u
      have hleB := Finset.card_union_le G (zeroSlice (d + 1) H₁ ∪ zeroSlice (d + 1) H₂)
      have hleC := Finset.card_union_le (zeroSlice (d + 1) H₁) (zeroSlice (d + 1) H₂)
      rw [cubeNz_card (d + 1), pow_succ] at hleA
      have hd4 : 4 ≤ 4 ^ d := pow4_ge_four_of_pos d hd1
      omega
    let d01 : ZMod 5 := (lam₀ - lam₁) * u b₀
    let d10 : ZMod 5 := (lam₁ - lam₀) * u b₁
    have hd01_nz : d01 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hlam_ne) (hu b₀)
    have hd10_nz : d10 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hlam_ne.symm) (hu b₁)
    let mkY (w : Fin (d + 1) → ZMod 5) : Fin (d + 3) → ZMod 5 :=
      b₀.insertNth (α := fun _ ↦ ZMod 5) (-d01⁻¹ * ∑ r : Fin (d + 1), H₁ r * w r)
        (c₁.insertNth (α := fun _ ↦ ZMod 5) (-d10⁻¹ * ∑ r : Fin (d + 1), H₂ r * w r) w)
    have hmkY_inj : Set.InjOn mkY G := by
      intro w₁ _ w₂ _ heq
      ext r
      have hr := congrArg (fun f ↦ f (ι r)) heq
      dsimp [mkY, ι] at hr
      simpa using hr
    have hmkY_maps : ∀ w ∈ G, mkY w ∈ zeroSlice (d + 3) u ∩ zeroSlice (d + 3) v := by
      intro w hw
      have hw_s1 := Finset.mem_sdiff.mp hw
      have hw_s0 := Finset.mem_sdiff.mp hw_s1.1
      have hw_nz : ∀ r : Fin (d + 1), w r ≠ 0 := mem_cubeNz.mp hw_s0.1
      have hH₁w_nz : (∑ r : Fin (d + 1), H₁ r * w r) ≠ 0 := fun h0 ↦
        hw_s0.2 (mem_zeroSlice.mpr ⟨hw_nz, h0⟩)
      have hH₂w_nz : (∑ r : Fin (d + 1), H₂ r * w r) ≠ 0 := fun h0 ↦
        hw_s1.2 (mem_zeroSlice.mpr ⟨hw_nz, h0⟩)
      let y₀ : ZMod 5 := -d01⁻¹ * ∑ r : Fin (d + 1), H₁ r * w r
      let y₁ : ZMod 5 := -d10⁻¹ * ∑ r : Fin (d + 1), H₂ r * w r
      have hy₀_nz : y₀ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hd01_nz)) hH₁w_nz
      have hy₁_nz : y₁ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hd10_nz)) hH₂w_nz
      let innerW : Fin (d + 2) → ZMod 5 := c₁.insertNth (α := fun _ ↦ ZMod 5) y₁ w
      have hmk_def : mkY w = b₀.insertNth (α := fun _ ↦ ZMod 5) y₀ innerW := rfl
      have hmk_nz : ∀ a : Fin (d + 3), mkY w a ≠ 0 := by
        intro a
        rw [hmk_def]
        by_cases ha0 : a = b₀
        · subst ha0
          rw [Fin.insertNth_apply_same]; exact hy₀_nz
        · rcases Fin.exists_succAbove_eq ha0 with ⟨c, rfl⟩
          rw [Fin.insertNth_apply_succAbove]
          dsimp [innerW]
          by_cases hc : c = c₁
          · subst hc; rw [Fin.insertNth_apply_same]; exact hy₁_nz
          · rcases Fin.exists_succAbove_eq hc with ⟨r, rfl⟩
            rw [Fin.insertNth_apply_succAbove]; exact hw_nz r
      have hsum_split : ∀ f : Fin (d + 3) → ZMod 5,
          (∑ a : Fin (d + 3), f a * mkY w a) =
            f b₀ * y₀ + f b₁ * y₁ + ∑ r : Fin (d + 1), f (ι r) * w r := by
        intro f
        rw [Fin.sum_univ_succAbove _ b₀]
        have h0 : mkY w b₀ = y₀ := by
          rw [hmk_def]; exact Fin.insertNth_apply_same (α := fun _ ↦ ZMod 5) b₀ y₀ innerW
        have hsucc0 : ∀ c : Fin (d + 2), mkY w (b₀.succAbove c) = innerW c := by
          intro c; rw [hmk_def]
          exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ZMod 5) b₀ y₀ innerW c
        rw [h0]
        simp_rw [hsucc0]
        rw [Fin.sum_univ_succAbove _ c₁, ← hb₁_eq]
        have hc1 : innerW c₁ = y₁ :=
          Fin.insertNth_apply_same (α := fun _ ↦ ZMod 5) c₁ y₁ w
        have hsucc1 : ∀ r : Fin (d + 1), innerW (c₁.succAbove r) = w r :=
          Fin.insertNth_apply_succAbove (α := fun _ ↦ ZMod 5) c₁ y₁ w
        rw [hc1]
        simp_rw [hsucc1]
        dsimp [ι]; ring
      have hd01_mul : d01 * y₀ = -(∑ r : Fin (d + 1), H₁ r * w r) := by
        dsimp [y₀]
        calc d01 * (-d01⁻¹ * ∑ r : Fin (d + 1), H₁ r * w r)
            = -(d01 * d01⁻¹) * ∑ r : Fin (d + 1), H₁ r * w r := by ring
          _ = -(∑ r : Fin (d + 1), H₁ r * w r) := by rw [mul_inv_cancel₀ hd01_nz]; ring
      have hd10_mul : d10 * y₁ = -(∑ r : Fin (d + 1), H₂ r * w r) := by
        dsimp [y₁]
        calc d10 * (-d10⁻¹ * ∑ r : Fin (d + 1), H₂ r * w r)
            = -(d10 * d10⁻¹) * ∑ r : Fin (d + 1), H₂ r * w r := by ring
          _ = -(∑ r : Fin (d + 1), H₂ r * w r) := by rw [mul_inv_cancel₀ hd10_nz]; ring
      have hu_sum0 : (∑ a : Fin (d + 3), u a * mkY w a) = 0 := by
        have hmul0 : (lam₀ - lam₁) * (∑ a : Fin (d + 3), u a * mkY w a) = 0 := by
          rw [hsum_split u]
          calc (lam₀ - lam₁) * (u b₀ * y₀ + u b₁ * y₁ + ∑ r : Fin (d + 1), u (ι r) * w r)
              = d01 * y₀ - d10 * y₁ + ∑ r : Fin (d + 1), (lam₀ - lam₁) * u (ι r) * w r := by
                dsimp [d01, d10]
                rw [mul_add, mul_add, Finset.mul_sum]
                congr 1
                · ring
                · refine Finset.sum_congr rfl fun r _ ↦ by ring
            _ = -(∑ r : Fin (d + 1), H₁ r * w r) - (-(∑ r : Fin (d + 1), H₂ r * w r)) +
                ∑ r : Fin (d + 1), (lam₀ - lam₁) * u (ι r) * w r := by
                rw [hd01_mul, hd10_mul]
            _ = ∑ r : Fin (d + 1), (-H₁ r * w r + H₂ r * w r + (lam₀ - lam₁) * u (ι r) * w r) := by
                have hneg1 : -(∑ r : Fin (d + 1), H₁ r * w r) =
                    ∑ r : Fin (d + 1), (-H₁ r * w r) := by
                  rw [← Finset.sum_neg_distrib]
                  refine Finset.sum_congr rfl fun r _ ↦ by ring
                rw [sub_neg_eq_add, hneg1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            _ = 0 := by
                refine Finset.sum_eq_zero fun r _ ↦ ?_
                dsimp [H₁, H₂]; ring
        exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hlam_ne)
      have hv_sum0 : (∑ a : Fin (d + 3), v a * mkY w a) = 0 := by
        have hdiff0 : (∑ a : Fin (d + 3), v a * mkY w a) -
            lam₀ * (∑ a : Fin (d + 3), u a * mkY w a) = 0 := by
          rw [hsum_split v, hsum_split u, hvb₀, hvb₁]
          calc (lam₀ * u b₀ * y₀ + lam₁ * u b₁ * y₁ + ∑ r : Fin (d + 1), v (ι r) * w r) -
              lam₀ * (u b₀ * y₀ + u b₁ * y₁ + ∑ r : Fin (d + 1), u (ι r) * w r)
              = d10 * y₁ + (∑ r : Fin (d + 1), v (ι r) * w r -
                lam₀ * ∑ r : Fin (d + 1), u (ι r) * w r) := by dsimp [d10]; ring
            _ = -(∑ r : Fin (d + 1), H₂ r * w r) + ∑ r : Fin (d + 1), H₂ r * w r := by
                rw [hd10_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
                congr 1; refine Finset.sum_congr rfl fun r _ ↦ by dsimp [H₂]; ring
            _ = 0 := neg_add_cancel _
        rw [hu_sum0, mul_zero, sub_zero] at hdiff0
        exact hdiff0
      exact Finset.mem_inter.mpr
        ⟨mem_zeroSlice.mpr ⟨hmk_nz, hu_sum0⟩, mem_zeroSlice.mpr ⟨hmk_nz, hv_sum0⟩⟩
    exact le_trans hG_ge8 (Finset.card_le_card_of_injOn mkY hmkY_maps hmkY_inj)

private lemma f5_s0_case_eq_five {k : ℕ} (hk3 : 3 ≤ k)
    (R : Fin 5 → Fin k → ZMod 5)
    (hall_nz : ∀ (i : Fin 5) (a : Fin k), R i a ≠ 0)
    (hcol_nonprop : ∀ a b : Fin k, a ≠ b →
      ¬ ∃ μ : ZMod 5, ∀ i : Fin 5, R i b = μ * R i a) :
    ∃ y : Fin k → ZMod 5, (∀ a : Fin k, y a ≠ 0) ∧
      (∀ i : Fin 5, (∑ a : Fin k, R i a * y a) ≠ 0) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  by_contra hno
  let B : Fin 5 → Finset (Fin k → ZMod 5) := fun i ↦ zeroSlice k (R i)
  have hcover : cubeNz k ⊆ Finset.univ.biUnion B := by
    intro y hy
    have hy_nz : ∀ a : Fin k, y a ≠ 0 := mem_cubeNz.mp hy
    have hnot : ¬ ∀ i : Fin 5, (∑ a : Fin k, R i a * y a) ≠ 0 := fun hall ↦ hno ⟨y, hy_nz, hall⟩
    rcases Classical.not_forall.mp hnot with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, mem_zeroSlice.mpr ⟨hy_nz, Classical.not_not.mp hi⟩⟩
  have hcard_le_bi : 4 ^ k ≤ (Finset.univ.biUnion B).card := by
    rw [← cubeNz_card k]; exact Finset.card_le_card hcover
  by_cases hodd : k % 2 = 1
  · have hBi : ∀ i : Fin 5, 5 * (B i).card + 4 = 4 ^ k := by
      intro i
      have h := zeroSlice_card_all_nz k (by omega) (R i) (hall_nz i)
      simpa only [hodd, ↓reduceIte] using h
    have hsum_le : 4 ^ k ≤ ∑ i : Fin 5, (B i).card :=
      le_trans hcard_le_bi Finset.card_biUnion_le
    have h5sum : (∑ i : Fin 5, (B i).card) =
        (B 0).card + (B 1).card + (B 2).card + (B 3).card + (B 4).card := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_four]
      rfl
    rw [h5sum] at hsum_le
    have h0 := hBi 0; have h1 := hBi 1; have h2 := hBi 2; have h3 := hBi 3; have h4 := hBi 4
    omega
  · -- `k` is even and `k ≥ 3`, hence `k ≥ 4` (`k = d + 3` with `d ≥ 1`):
    have hk4 : 4 ≤ k := by omega
    have hBi : ∀ i : Fin 5, 5 * (B i).card = 4 ^ k + 4 := by
      intro i
      have h := zeroSlice_card_all_nz k (by omega) (R i) (hall_nz i)
      simpa only [hodd, ↓reduceIte] using h
    -- Show not every pair `(i₁, i₂)` (`i₁ ≠ i₂`) can satisfy `IsProperOneSplit (R i₁) (R i₂)`:
    have hex_not_split : ∃ i₁ i₂ : Fin 5, i₁ ≠ i₂ ∧ ¬ IsProperOneSplit (R i₁) (R i₂) := by
      by_contra hall_split
      have hget : ∀ m : Fin 4, IsProperOneSplit (R 0) (R m.succ) := fun m ↦
        Classical.not_not.mp fun hns ↦
          hall_split ⟨0, m.succ, (Fin.succ_ne_zero m).symm, hns⟩
      choose a_m lam_m hlam_m_nz hneq_m heq_m using hget
      by_cases hsame_a : ∀ m : Fin 4, a_m m = a_m 0
      · -- All `4` rows `R 1..R 4` differ from `lam_m • R 0` only at `a_m 0`:
        let Scols : Finset (Fin k) := Finset.univ.erase (a_m 0)
        have hScols_card : 3 ≤ Scols.card := by
          dsimp [Scols]
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        rcases Finset.card_pos.mp (by omega : 0 < Scols.card) with ⟨b₁, hb₁_mem⟩
        rcases Finset.exists_mem_ne (by omega : 1 < Scols.card) b₁ with
          ⟨b₂, hb₂_mem, hb₂₁_ne⟩
        have hb₁_ne_a : b₁ ≠ a_m 0 := (Finset.mem_erase.mp hb₁_mem).1
        have hb₂_ne_a : b₂ ≠ a_m 0 := (Finset.mem_erase.mp hb₂_mem).1
        apply hcol_nonprop b₁ b₂ hb₂₁_ne.symm
        refine ⟨R 0 b₂ * (R 0 b₁)⁻¹, fun i ↦ ?_⟩
        refine Fin.cases ?_ ?_ i
        · rw [mul_assoc, inv_mul_cancel₀ (hall_nz 0 b₁), mul_one]
        · intro m
          have hb₁_ne_m : b₁ ≠ a_m m := by rwa [hsame_a m]
          have hb₂_ne_m : b₂ ≠ a_m m := by rwa [hsame_a m]
          rw [heq_m m b₁ hb₁_ne_m, heq_m m b₂ hb₂_ne_m]
          calc lam_m m * R 0 b₂
              = lam_m m * (R 0 b₂ * ((R 0 b₁)⁻¹ * R 0 b₁)) := by
                  rw [inv_mul_cancel₀ (hall_nz 0 b₁), mul_one]
            _ = R 0 b₂ * (R 0 b₁)⁻¹ * (lam_m m * R 0 b₁) := by ring
      · -- Some `m₁ : Fin 4` has `a_m m₁ ≠ a_m 0`; then `(R (0.succ), R (m₁.succ))` cannot be a `(1, k - 1)`-split!
        rcases Classical.not_forall.mp hsame_a with ⟨m₁, hm₁_ne_a⟩
        have hm₁_ne0 : (0 : Fin 4).succ ≠ m₁.succ := fun h ↦
          hm₁_ne_a (congrArg a_m (Fin.succ_inj.mp h).symm)
        have hsplit12 : IsProperOneSplit (R (0 : Fin 4).succ) (R m₁.succ) :=
          Classical.not_not.mp fun hns ↦ hall_split ⟨(0 : Fin 4).succ, m₁.succ, hm₁_ne0, hns⟩
        rcases hsplit12 with ⟨a_star, μ, hμ_nz, _, heq_star⟩
        -- Pick `b₀ ∈ Fin k \ {a_m 0, a_m m₁, a_star}` (`k ≥ 4`!):
        let Fbad : Finset (Fin k) := insert (a_m 0) (insert (a_m m₁) {a_star})
        have hFbad_le3 : Fbad.card ≤ 3 := by
          dsimp [Fbad]
          have h1 := Finset.card_insert_le (a_m 0) (insert (a_m m₁) {a_star})
          have h2 := Finset.card_insert_le (a_m m₁) ({a_star} : Finset (Fin k))
          rw [Finset.card_singleton] at h2
          omega
        have hpos_rem : 0 < ((Finset.univ : Finset (Fin k)) \ Fbad).card := by
          have hsub : (Finset.univ : Finset (Fin k)) ⊆
              ((Finset.univ : Finset (Fin k)) \ Fbad) ∪ Fbad := by
            intro x hx
            by_cases hxf : x ∈ Fbad
            · exact Finset.mem_union_right _ hxf
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxf⟩)
          have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
          rw [Finset.card_univ, Fintype.card_fin] at hle
          omega
        rcases Finset.card_pos.mp hpos_rem with ⟨b₀, hb₀_mem⟩
        have hb₀_not : b₀ ∉ Fbad := (Finset.mem_sdiff.mp hb₀_mem).2
        have hb₀_0 : b₀ ≠ a_m 0 := fun h ↦ hb₀_not (by simp [Fbad, h])
        have hb₀_1 : b₀ ≠ a_m m₁ := fun h ↦ hb₀_not (by simp [Fbad, h])
        have hb₀_s : b₀ ≠ a_star := fun h ↦ hb₀_not (by simp [Fbad, h])
        -- At `b₀`, determine `μ = lam_m m₁ * (lam_m 0)⁻¹`:
        have hμ_eq : μ = lam_m m₁ * (lam_m 0)⁻¹ := by
          have hs := heq_star b₀ hb₀_s
          rw [heq_m 0 b₀ hb₀_0, heq_m m₁ b₀ hb₀_1, ← mul_assoc] at hs
          have h1 : lam_m m₁ = μ * lam_m 0 := mul_right_cancel₀ (hall_nz 0 b₀) hs
          calc μ = (μ * lam_m 0) * (lam_m 0)⁻¹ := by
                rw [mul_assoc, mul_inv_cancel₀ (hlam_m_nz 0), mul_one]
            _ = lam_m m₁ * (lam_m 0)⁻¹ := by rw [← h1]
        -- Check `a_m 0 ≠ a_star` gives contradiction, and `a_m m₁ ≠ a_star` gives contradiction:
        have ha0_eq_star : a_m 0 = a_star := by
          by_contra hne0
          have hs := heq_star (a_m 0) hne0
          rw [heq_m m₁ (a_m 0) (Ne.symm hm₁_ne_a), hμ_eq] at hs
          apply hneq_m 0
          have hmul : lam_m m₁ * R 0 (a_m 0) =
              lam_m m₁ * ((lam_m 0)⁻¹ * R (0 : Fin 4).succ (a_m 0)) := by
            calc lam_m m₁ * R 0 (a_m 0)
                = lam_m m₁ * (lam_m 0)⁻¹ * R (0 : Fin 4).succ (a_m 0) := hs
              _ = lam_m m₁ * ((lam_m 0)⁻¹ * R (0 : Fin 4).succ (a_m 0)) := by ring
          have h2 := mul_left_cancel₀ (hlam_m_nz m₁) hmul
          calc R (0 : Fin 4).succ (a_m 0)
              = lam_m 0 * ((lam_m 0)⁻¹ * R (0 : Fin 4).succ (a_m 0)) := by
                  rw [← mul_assoc, mul_inv_cancel₀ (hlam_m_nz 0), one_mul]
            _ = lam_m 0 * R 0 (a_m 0) := by rw [← h2]
        have ha1_eq_star : a_m m₁ = a_star := by
          by_contra hne1
          have hs := heq_star (a_m m₁) hne1
          rw [heq_m 0 (a_m m₁) hm₁_ne_a, hμ_eq] at hs
          apply hneq_m m₁
          rw [hs]
          calc lam_m m₁ * (lam_m 0)⁻¹ * (lam_m 0 * R 0 (a_m m₁))
              = lam_m m₁ * ((lam_m 0)⁻¹ * lam_m 0) * R 0 (a_m m₁) := by ring
            _ = lam_m m₁ * R 0 (a_m m₁) := by rw [inv_mul_cancel₀ (hlam_m_nz 0), mul_one]
        exact hm₁_ne_a (ha1_eq_star.trans ha0_eq_star.symm)
    rcases hex_not_split with ⟨i₁, i₂, hi₁₂, hnot_sp⟩
    -- Cast `k` to `(k - 3) + 3` (`1 ≤ k - 3`) and apply `zeroSlice_inter_ge_eight_of_not_one_split`:
    have hk_eq : (k - 3) + 3 = k := by omega
    let eK : Fin ((k - 3) + 3) ≃ Fin k := finCongr hk_eq
    let u' : Fin ((k - 3) + 3) → ZMod 5 := fun a ↦ R i₁ (eK a)
    let v' : Fin ((k - 3) + 3) → ZMod 5 := fun a ↦ R i₂ (eK a)
    have hnot_sp' : ¬ IsProperOneSplit u' v' := by
      rintro ⟨a_s, lam, hlam, hne, hall⟩
      apply hnot_sp
      refine ⟨eK a_s, lam, hlam, hne, fun b hb ↦ ?_⟩
      have ha : eK.symm b ≠ a_s := fun h ↦ hb (by rw [← h, eK.apply_symm_apply])
      have h := hall (eK.symm b) ha
      dsimp [u', v'] at h
      rwa [eK.apply_symm_apply] at h
    have h8' := zeroSlice_inter_ge_eight_of_not_one_split (by omega : 1 ≤ k - 3) u' v'
      (fun a ↦ hall_nz i₁ (eK a)) (fun a ↦ hall_nz i₂ (eK a)) hnot_sp'
    -- Map `zeroSlice ((k - 3) + 3) u' ∩ zeroSlice ((k - 3) + 3) v'` injectively into `B i₁ ∩ B i₂`:
    let tr (w : Fin ((k - 3) + 3) → ZMod 5) : Fin k → ZMod 5 := fun a ↦ w (eK.symm a)
    have htr_inj : Function.Injective tr := by
      intro w₁ w₂ h; ext a
      have ha := congrArg (fun f ↦ f (eK a)) h
      dsimp [tr] at ha; simpa using ha
    have htr_maps : ∀ w ∈ zeroSlice ((k - 3) + 3) u' ∩ zeroSlice ((k - 3) + 3) v',
        tr w ∈ B i₁ ∩ B i₂ := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hw1, hw2⟩
      rcases mem_zeroSlice.mp hw1 with ⟨hw_nz, hs1⟩
      rcases mem_zeroSlice.mp hw2 with ⟨_, hs2⟩
      have hnz_k : ∀ a : Fin k, tr w a ≠ 0 := fun a ↦ hw_nz (eK.symm a)
      have hsum_eq : ∀ i : Fin 5,
          (∑ a : Fin k, R i a * tr w a) =
            ∑ a : Fin ((k - 3) + 3), R i (eK a) * w a := by
        intro i; symm
        refine Fintype.sum_equiv eK _ _ fun a ↦ ?_
        dsimp [tr]; rw [eK.symm_apply_apply]
      refine Finset.mem_inter.mpr
        ⟨mem_zeroSlice.mpr ⟨hnz_k, by rw [hsum_eq i₁]; exact hs1⟩,
         mem_zeroSlice.mpr ⟨hnz_k, by rw [hsum_eq i₂]; exact hs2⟩⟩
    have h8 : 8 ≤ (B i₁ ∩ B i₂).card :=
      le_trans h8' (Finset.card_le_card_of_injOn tr htr_maps (fun _ _ _ _ h ↦ htr_inj h))
    -- Inclusion-exclusion on `{i₁, i₂}` and `Finset.univ \ {i₁, i₂}`:
    let Rest : Finset (Fin 5) := (Finset.univ.erase i₁).erase i₂
    have hsub_split : Finset.univ.biUnion B ⊆ (B i₁ ∪ B i₂) ∪ Rest.biUnion B := by
      intro y hy
      rcases Finset.mem_biUnion.mp hy with ⟨i, _, hyi⟩
      by_cases hi1 : i = i₁
      · subst hi1; exact Finset.mem_union_left _ (Finset.mem_union_left _ hyi)
      · by_cases hi2 : i = i₂
        · subst hi2; exact Finset.mem_union_left _ (Finset.mem_union_right _ hyi)
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ i⟩⟩, hyi⟩)
    have hle1 := Finset.card_le_card hsub_split
    have hle2 := Finset.card_union_le (B i₁ ∪ B i₂) (Rest.biUnion B)
    have hle3 : (Rest.biUnion B).card ≤ ∑ i ∈ Rest, (B i).card := Finset.card_biUnion_le
    have hinc := Finset.card_union_add_card_inter (B i₁) (B i₂)
    have hsum_all : (B i₁).card + (B i₂).card + (∑ i ∈ Rest, (B i).card) =
        ∑ i : Fin 5, (B i).card := by
      have hm1 : i₁ ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ i₁
      have hm2 : i₂ ∈ (Finset.univ : Finset (Fin 5)).erase i₁ :=
        Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ i₂⟩
      rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin 5)) (fun i ↦ (B i).card) hm1,
        ← Finset.add_sum_erase _ _ hm2]
      dsimp [Rest]; omega
    have h5sum : 5 * (∑ i : Fin 5, (B i).card) = 5 * (4 ^ k + 4) := by
      have h5 : (∑ i : Fin 5, (B i).card) =
          (B 0).card + (B 1).card + (B 2).card + (B 3).card + (B 4).card := by
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_four]
        rfl
      rw [h5]
      have c0 := hBi 0; have c1 := hBi 1; have c2 := hBi 2; have c3 := hBi 3; have c4 := hBi 4
      omega
    omega

/-- **Main `s = 0` Five-Hyperplane Non-Covering Theorem over `ZMod 5` (All `k ≥ 3`)**:
for every `k ≥ 3` and every `5 × k` matrix `R : Fin 5 → Fin k → ZMod 5` with no zero row, every
column of Hamming weight at least `2`, and no two distinct columns proportional over `ZMod 5`,
there exists a nowhere-zero vector `y : Fin k → ZMod 5` (`∀ a, y a ≠ 0`) such that
`∑ a, R i a * y a ≠ 0` for all `i : Fin 5`. -/
theorem f5_s0_codim5_all_k {k : ℕ} (hk3 : 3 ≤ k)
    (R : Fin 5 → Fin k → ZMod 5)
    (hnz_row : ∀ i : Fin 5, ∃ a : Fin k, R i a ≠ 0)
    (hcol_wt : ∀ a : Fin k,
      2 ≤ ((Finset.univ : Finset (Fin 5)).filter (fun i ↦ R i a ≠ 0)).card)
    (hcol_nonprop : ∀ a b : Fin k, a ≠ b →
      ¬ ∃ μ : ZMod 5, ∀ i : Fin 5, R i b = μ * R i a) :
    ∃ y : Fin k → ZMod 5, (∀ a : Fin k, y a ≠ 0) ∧
      (∀ i : Fin 5, (∑ a : Fin k, R i a * y a) ≠ 0) := by
  let colWt (a : Fin k) : ℕ :=
    ((Finset.univ : Finset (Fin 5)).filter (fun i ↦ R i a ≠ 0)).card
  have hk_eq : (k - 1) + 1 = k := by omega
  let eK : Fin ((k - 1) + 1) ≃ Fin k := finCongr hk_eq
  let R' : Fin 5 → Fin ((k - 1) + 1) → ZMod 5 := fun i a ↦ R i (eK a)
  have hlift : (∃ y' : Fin ((k - 1) + 1) → ZMod 5,
      (∀ a, y' a ≠ 0) ∧ (∀ i : Fin 5, (∑ a, R' i a * y' a) ≠ 0)) →
      ∃ y : Fin k → ZMod 5, (∀ a, y a ≠ 0) ∧ (∀ i : Fin 5, (∑ a, R i a * y a) ≠ 0) := by
    rintro ⟨y', hy'_nz, hy'_ok⟩
    refine ⟨fun a ↦ y' (eK.symm a), fun a ↦ hy'_nz (eK.symm a), fun i ↦ ?_⟩
    have hsum : (∑ a : Fin k, R i a * y' (eK.symm a)) =
        ∑ a : Fin ((k - 1) + 1), R' i a * y' a := by
      symm
      refine Fintype.sum_equiv eK _ _ fun a ↦ ?_
      dsimp [R']; rw [eK.symm_apply_apply]
    rw [hsum]; exact hy'_ok i
  have hnz_row' : ∀ i : Fin 5, ∃ a : Fin ((k - 1) + 1), R' i a ≠ 0 := by
    intro i; rcases hnz_row i with ⟨a, ha⟩
    exact ⟨eK.symm a, by dsimp [R']; rwa [eK.apply_symm_apply]⟩
  by_cases hex_le3 : ∃ a₀ : Fin k, colWt a₀ ≤ 3
  · rcases hex_le3 with ⟨a₀, hle3⟩
    apply hlift
    refine f5_s0_case_le_three R' hnz_row' (eK.symm a₀) ?_ ?_
    · simpa [R', colWt] using hcol_wt a₀
    · simpa [R', colWt] using hle3
  · have hge4 : ∀ a : Fin k, 4 ≤ colWt a := fun a ↦
      Nat.le_of_not_lt fun hlt ↦ hex_le3 ⟨a, by omega⟩
    by_cases hex_eq4 : ∃ a₀ : Fin k, colWt a₀ = 4
    · rcases hex_eq4 with ⟨a₀, heq4⟩
      apply hlift
      refine f5_s0_case_eq_four (by omega : 2 ≤ k - 1) R' hnz_row'
        (fun a ↦ by simpa [R', colWt] using hge4 (eK a))
        (fun a b hab ⟨μ, hμ⟩ ↦ hcol_nonprop (eK a) (eK b) (fun h ↦ hab (eK.injective h)) ⟨μ, hμ⟩)
        (eK.symm a₀) ?_
      simpa [R', colWt] using heq4
    · have hall5 : ∀ (i : Fin 5) (a : Fin k), R i a ≠ 0 := by
        intro i a
        have hle5 : colWt a ≤ 5 :=
          le_trans (Finset.card_le_card (Finset.subset_univ _)) (by simp)
        have hne4 : colWt a ≠ 4 := fun h4 ↦ hex_eq4 ⟨a, h4⟩
        have hga := hge4 a
        have hc5 : colWt a = 5 := by omega
        have heq_univ : Finset.univ.filter (fun r : Fin 5 ↦ R r a ≠ 0) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [colWt] at hc5; simp [hc5])
        have hmem : i ∈ Finset.univ.filter (fun r : Fin 5 ↦ R r a ≠ 0) := by
          rw [heq_univ]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hmem).2
      exact f5_s0_case_eq_five hk3 R hall5 hcol_nonprop

end TruthMines.LonelyRunnerCodimensionFive
