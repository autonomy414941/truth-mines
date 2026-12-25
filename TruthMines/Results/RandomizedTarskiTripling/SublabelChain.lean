module

public import TruthMines.Results.RandomizedTarskiTripling.HitBound

/-!
# One-Dimensional Random-Jump Sublabel Chain

This module constructs the `1`-dimensional random-jump sublabel family
`sublabelVal w L ω j : Fin (subBlockCount w L) → Fin (subLabelCount w L)` over the flat seed space
`SublabelSeed w L = Fin (2 * L + 1) → Fin w`, replacing 2D diagonal herringbone staircases by
piecewise-constant heights `V_i = i * w + u_i + 1` with randomized jump rows `(2 * i + 1) * w + v_i`:

1. `sublabelVal_sum_ge_iff`: for any `w ≥ 2`, `L`, seed `ω`, and top label `j : Fin L`, consecutive
   sublabel sums satisfy the exact threshold switching equivalence
   `λ_m + λ_{m + 1} ≥ (L + 1) * w + 1 ↔ m ≤ 4 * j * w + 1` for all `m + 1 < subBlockCount w L`.
2. `sublabelStep`, `sublabelStep_eval`, and `sublabelStep_depthLe`: every sublabel threshold
   comparison query `(m, t) ↦ decide (λ_m ≤ t)` is computed by a hit-gated `StepProg` of comparison
   depth at most `2` and per-coordinate threshold list length `2` (compiled across multiplexed
   sub-instances in `Tripling.lean` with factor `8 / b`).
-/

@[expose] public section

namespace TruthMines.Results.RandomizedTarskiTripling

/-- Flat seed vector `(u_0, ..., u_L, v_0, ..., v_{L - 1}) : Fin (2 * L + 1) → Fin w` for the
random-jump sublabel chain. -/
abbrev SublabelSeed (w L : ℕ) : Type :=
  Fin (2 * L + 1) → Fin w

/-- Index of height offset `u_i` (`0 ≤ i ≤ L`) inside `SublabelSeed w L`. -/
def uCoord (L : ℕ) (i : Fin (L + 1)) : Fin (2 * L + 1) :=
  ⟨i.1, by omega⟩

/-- Index of jump-row offset `v_i` (`0 ≤ i < L`) inside `SublabelSeed w L`. -/
def vCoord (L : ℕ) (i : Fin L) : Fin (2 * L + 1) :=
  ⟨(L + 1) + i.1, by omega⟩

/-- Random height `V_i = i * w + u_i + 1 ∈ [i * w + 1, (i + 1) * w]` in block `i`. -/
def heightV (w L : ℕ) (ω : SublabelSeed w L) (i : Fin (L + 1)) : ℕ :=
  i.1 * w + (ω (uCoord L i)).1 + 1

lemma heightV_bounds {w L : ℕ} (ω : SublabelSeed w L) (i : Fin (L + 1)) :
    1 ≤ heightV w L ω i ∧
      i.1 * w + 1 ≤ heightV w L ω i ∧
      heightV w L ω i ≤ (i.1 + 1) * w ∧
      heightV w L ω i ≤ (L + 1) * w := by
  have hu : (ω (uCoord L i)).1 < w := (ω (uCoord L i)).2
  have hi : i.1 + 1 ≤ L + 1 := Nat.succ_le_of_lt i.2
  have h1 : (i.1 + 1) * w = i.1 * w + w := by ring
  have h2 : (i.1 + 1) * w ≤ (L + 1) * w := Nat.mul_le_mul_right w hi
  dsimp only [heightV]
  omega

lemma heightV_le_succ {w L : ℕ} (ω : SublabelSeed w L) {i : ℕ} (hi : i < L) :
    heightV w L ω ⟨i, by omega⟩ ≤ heightV w L ω ⟨i + 1, by omega⟩ := by
  have hb₁ := (heightV_bounds ω ⟨i, by omega⟩).2.2.1
  have hb₂ := (heightV_bounds ω ⟨i + 1, by omega⟩).2.1
  dsimp only at hb₁ hb₂
  omega

/-- Piecewise-constant random-jump height sequence `stepA w L ω y ∈ [1, (L + 1) * w]`. -/
def stepA (w L : ℕ) (ω : SublabelSeed w L) (y : ℕ) : ℕ :=
  if hblk : 2 * L ≤ y / w then
    heightV w L ω ⟨L, by omega⟩
  else if (y / w) % 2 = 0 then
    heightV w L ω ⟨(y / w) / 2, by omega⟩
  else if y % w ≤ (ω (vCoord L ⟨(y / w) / 2, by omega⟩)).1 then
    heightV w L ω ⟨(y / w) / 2, by omega⟩
  else
    heightV w L ω ⟨(y / w) / 2 + 1, by omega⟩

lemma stepA_of_ge {w L : ℕ} (ω : SublabelSeed w L) {y : ℕ} (h : 2 * L ≤ y / w) :
    stepA w L ω y = heightV w L ω ⟨L, by omega⟩ := by
  unfold stepA
  exact dite_eq_left h

lemma stepA_of_even {w L : ℕ} (ω : SublabelSeed w L) {y : ℕ}
    (h : ¬ 2 * L ≤ y / w) (hev : (y / w) % 2 = 0) :
    stepA w L ω y = heightV w L ω ⟨(y / w) / 2, by omega⟩ := by
  unfold stepA
  rw [dite_eq_right h, ite_eq_left_iff.mpr (fun hc => absurd hev hc)]

lemma stepA_of_odd {w L : ℕ} (ω : SublabelSeed w L) {y : ℕ}
    (h : ¬ 2 * L ≤ y / w) (hodd : ¬ (y / w) % 2 = 0) :
    stepA w L ω y =
      if y % w ≤ (ω (vCoord L ⟨(y / w) / 2, by omega⟩)).1 then
        heightV w L ω ⟨(y / w) / 2, by omega⟩
      else
        heightV w L ω ⟨(y / w) / 2 + 1, by omega⟩ := by
  unfold stepA
  rw [dite_eq_right h, ite_eq_right_iff.mpr (fun hc => absurd hc hodd)]

lemma stepA_bounds {w L : ℕ} (ω : SublabelSeed w L) (y : ℕ) :
    1 ≤ stepA w L ω y ∧ stepA w L ω y ≤ (L + 1) * w := by
  unfold stepA
  split_ifs
  · exact ⟨(heightV_bounds ω _).1, (heightV_bounds ω _).2.2.2⟩
  · exact ⟨(heightV_bounds ω _).1, (heightV_bounds ω _).2.2.2⟩
  · exact ⟨(heightV_bounds ω _).1, (heightV_bounds ω _).2.2.2⟩
  · exact ⟨(heightV_bounds ω _).1, (heightV_bounds ω _).2.2.2⟩

lemma div_mod_succ_of_mod_lt {y w : ℕ} (hw : 1 ≤ w) (h : y % w + 1 < w) :
    (y + 1) / w = y / w ∧ (y + 1) % w = y % w + 1 := by
  have hdecomp : y + 1 = w * (y / w) + (y % w + 1) := by
    have h1 := Nat.div_add_mod y w
    omega
  constructor
  · rw [hdecomp, Nat.mul_add_div hw, Nat.div_eq_zero_iff.mpr (Or.inr h), add_zero]
  · rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

lemma div_mod_succ_of_mod_eq {y w : ℕ} (hw : 1 ≤ w) (h : y % w + 1 = w) :
    (y + 1) / w = y / w + 1 ∧ (y + 1) % w = 0 := by
  have hdecomp : y + 1 = (y / w + 1) * w := by
    have h1 := Nat.div_add_mod y w
    have h2 : (y / w + 1) * w = w * (y / w) + w := by ring
    omega
  constructor
  · rw [hdecomp, Nat.mul_div_cancel _ hw]
  · rw [hdecomp, Nat.mul_mod_left]

lemma stepA_even_succ_eq {w L : ℕ} (hw : 1 ≤ w) (ω : SublabelSeed w L)
    {y : ℕ} (hblk : y / w < 2 * L) (heven : (y / w) % 2 = 0) :
    stepA w L ω y = heightV w L ω ⟨(y / w) / 2, by omega⟩ ∧
      stepA w L ω (y + 1) = heightV w L ω ⟨(y / w) / 2, by omega⟩ := by
  have hrem : y % w < w := Nat.mod_lt y hw
  have hnot0 : ¬ 2 * L ≤ y / w := by omega
  refine ⟨stepA_of_even ω hnot0 heven, ?_⟩
  by_cases hlt : y % w + 1 < w
  · obtain ⟨hd, _⟩ := div_mod_succ_of_mod_lt hw hlt
    have hnot1 : ¬ 2 * L ≤ (y + 1) / w := by omega
    have hev1 : ((y + 1) / w) % 2 = 0 := by rw [hd]; exact heven
    rw [stepA_of_even ω hnot1 hev1]
    congr 1; apply Fin.ext; dsimp only; rw [hd]
  · have heq : y % w + 1 = w := by omega
    obtain ⟨hd, hm⟩ := div_mod_succ_of_mod_eq hw heq
    have hnot1 : ¬ 2 * L ≤ (y + 1) / w := by omega
    have hodd1 : ¬ ((y + 1) / w) % 2 = 0 := by omega
    rw [stepA_of_odd ω hnot1 hodd1]
    have hcond : (y + 1) % w ≤ (ω (vCoord L ⟨((y + 1) / w) / 2, by omega⟩)).1 := by
      rw [hm]; exact Nat.zero_le _
    rw [ite_eq_left_iff.mpr (fun hc => absurd hcond hc)]
    congr 1; apply Fin.ext; dsimp only; omega

lemma stepA_odd_succ_of_gt_jump {w L : ℕ} (hw : 1 ≤ w) (ω : SublabelSeed w L)
    {y : ℕ} (hblk : ¬ 2 * L ≤ y / w) (hodd : ¬ (y / w) % 2 = 0)
    (hgt : (ω (vCoord L ⟨(y / w) / 2, by omega⟩)).1 ≤ y % w) :
    stepA w L ω (y + 1) = heightV w L ω ⟨(y / w) / 2 + 1, by omega⟩ := by
  have hrem : y % w < w := Nat.mod_lt y hw
  by_cases hlt_w : y % w + 1 < w
  · obtain ⟨hd, hm⟩ := div_mod_succ_of_mod_lt hw hlt_w
    have hnot1 : ¬ 2 * L ≤ (y + 1) / w := by omega
    have hodd1 : ¬ ((y + 1) / w) % 2 = 0 := by rw [hd]; exact hodd
    rw [stepA_of_odd ω hnot1 hodd1]
    have hfin : (⟨((y + 1) / w) / 2, by omega⟩ : Fin L) = ⟨(y / w) / 2, by omega⟩ := by
      apply Fin.ext; dsimp only; rw [hd]
    have hnot_le : ¬ ((y + 1) % w ≤ (ω (vCoord L ⟨((y + 1) / w) / 2, by omega⟩)).1) := by
      rw [hfin, hm]; omega
    rw [ite_eq_right_iff.mpr (fun hc => absurd hc hnot_le)]
    congr 1; apply Fin.ext; dsimp only; rw [hd]
  · have heq_w : y % w + 1 = w := by omega
    obtain ⟨hd, _⟩ := div_mod_succ_of_mod_eq hw heq_w
    by_cases htop : 2 * L ≤ (y + 1) / w
    · rw [stepA_of_ge ω htop]
      congr 1; apply Fin.ext; dsimp only; omega
    · have hev1 : ((y + 1) / w) % 2 = 0 := by omega
      rw [stepA_of_even ω htop hev1]
      congr 1; apply Fin.ext; dsimp only; omega

lemma stepA_le_succ {w L : ℕ} (hw : 1 ≤ w) (ω : SublabelSeed w L) (y : ℕ) :
    stepA w L ω y ≤ stepA w L ω (y + 1) := by
  have hrem : y % w < w := Nat.mod_lt y hw
  by_cases hge : 2 * L ≤ y / w
  · have hge' : 2 * L ≤ (y + 1) / w :=
      le_trans hge (Nat.div_le_div_right (Nat.le_succ y))
    rw [stepA_of_ge ω hge, stepA_of_ge ω hge']
  · by_cases heven : (y / w) % 2 = 0
    · obtain ⟨h1, h2⟩ := stepA_even_succ_eq hw ω (by omega) heven
      rw [h1, h2]
    · rw [stepA_of_odd ω hge heven]
      let vi := (ω (vCoord L ⟨(y / w) / 2, by omega⟩)).1
      by_cases hle_v : y % w ≤ vi
      · rw [ite_eq_left_iff.mpr (fun hc => absurd hle_v hc)]
        by_cases heq_v : vi = y % w
        · rw [stepA_odd_succ_of_gt_jump hw ω hge heven (by omega)]
          exact heightV_le_succ ω (by omega)
        · have hlt_w : y % w + 1 < w := by
            have : vi < w := (ω (vCoord L ⟨(y / w) / 2, by omega⟩)).2
            omega
          obtain ⟨hd, hm⟩ := div_mod_succ_of_mod_lt hw hlt_w
          have hnot1 : ¬ 2 * L ≤ (y + 1) / w := by omega
          have hodd1 : ¬ ((y + 1) / w) % 2 = 0 := by rw [hd]; exact heven
          rw [stepA_of_odd ω hnot1 hodd1]
          have hfin : (⟨((y + 1) / w) / 2, by omega⟩ : Fin L) = ⟨(y / w) / 2, by omega⟩ := by
            apply Fin.ext; dsimp only; rw [hd]
          have hle1 : (y + 1) % w ≤ (ω (vCoord L ⟨((y + 1) / w) / 2, by omega⟩)).1 := by
            rw [hfin, hm]; change y % w + 1 ≤ vi; omega
          rw [ite_eq_left_iff.mpr (fun hc => absurd hle1 hc)]
          have hfin2 : (⟨((y + 1) / w) / 2, by omega⟩ : Fin (L + 1)) =
              ⟨(y / w) / 2, by omega⟩ := by
            apply Fin.ext; dsimp only; rw [hd]
          rw [hfin2]
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hle_v)]
        rw [stepA_odd_succ_of_gt_jump hw ω hge heven (by omega)]

/-- Sublabel value `sublabelVal w L ω j m ∈ Fin (subLabelCount w L)` for `m : Fin (subBlockCount w L)`. -/
def sublabelVal (w L : ℕ) (ω : SublabelSeed w L) (j : Fin L)
    (m : Fin (subBlockCount w L)) : Fin (subLabelCount w L) :=
  let M := (L + 1) * w
  let Y := (2 * L + 1) * w
  let ystar := 2 * j.1 * w + 1
  let raw : ℕ :=
    if m.1 = 0 then M + 1
    else if m.1 = 2 * Y then 0
    else if m.1 % 2 = 0 then M + 1 - stepA w L ω (m.1 / 2)
    else if m.1 / 2 < ystar then stepA w L ω (m.1 / 2 + 1)
    else stepA w L ω (m.1 / 2) - 1
  ⟨raw, by
    have hb1 := stepA_bounds ω (m.1 / 2)
    have hb2 := stepA_bounds ω (m.1 / 2 + 1)
    dsimp only [raw, subLabelCount, M]
    split_ifs <;> omega⟩

/-- Exact threshold switching equivalence for consecutive sublabels: for `w ≥ 2`, `j : Fin L`, and
every `m` with `m + 1 < subBlockCount w L`,
`λ_m + λ_{m + 1} ≥ (L + 1) * w + 1 ↔ m ≤ 4 * j * w + 1`. -/
theorem sublabelVal_sum_ge_iff (w L : ℕ) (hw : 2 ≤ w) (ω : SublabelSeed w L) (j : Fin L)
    {m : ℕ} (hm : m + 1 < subBlockCount w L) :
    (L + 1) * w + 1 ≤
      (sublabelVal w L ω j ⟨m, by omega⟩).1 + (sublabelVal w L ω j ⟨m + 1, hm⟩).1 ↔
      m ≤ 4 * j.1 * w + 1 := by
  have hw1 : 1 ≤ w := by omega
  have hjL : j.1 + 1 ≤ L := Nat.succ_le_of_lt j.2
  have hY : subBlockCount w L = 2 * ((2 * L + 1) * w) + 1 := by
    dsimp only [subBlockCount]; ring
  have h4j : 4 * j.1 * w = 2 * (2 * j.1 * w) := by ring
  rw [h4j]
  have hystar_lt : 2 * j.1 * w + 1 < (2 * L + 1) * w := by
    have hmul : (2 * j.1 + 2) * w ≤ (2 * L + 1) * w :=
      Nat.mul_le_mul_right w (by omega)
    have hexp : (2 * j.1 + 2) * w = 2 * j.1 * w + 2 * w := by ring
    omega
  set y := m / 2
  set a0 := stepA w L ω y
  set a1 := stepA w L ω (y + 1)
  have hb0 : 1 ≤ a0 ∧ a0 ≤ (L + 1) * w := stepA_bounds ω y
  have hb1 : 1 ≤ a1 ∧ a1 ≤ (L + 1) * w := stepA_bounds ω (y + 1)
  have hmono : a0 ≤ a1 := stepA_le_succ hw1 ω y
  have h2Y_pos : 1 ≤ (2 * L + 1) * w := Nat.mul_pos (by omega) hw1
  dsimp only [sublabelVal]
  by_cases hm0 : m = 0
  · subst hm0
    have hne : 1 ≠ 2 * ((2 * L + 1) * w) := by omega
    simp only [↓reduceIte, hne]
    omega
  · have hm1_ne0 : m + 1 ≠ 0 := by omega
    by_cases htop : m + 1 = 2 * ((2 * L + 1) * w)
    · have hm_ne : m ≠ 2 * ((2 * L + 1) * w) := by omega
      have hmod1 : ¬ (m % 2 = 0) := by omega
      have hy_val : y = (2 * L + 1) * w - 1 := by omega
      have hnot_lt : ¬ (y < 2 * j.1 * w + 1) := by omega
      have hne_2Y_0 : 2 * ((2 * L + 1) * w) ≠ 0 := by omega
      change (L + 1) * w + 1 ≤
        (if m = 0 then (L + 1) * w + 1
         else if m = 2 * ((2 * L + 1) * w) then 0
         else if m % 2 = 0 then (L + 1) * w + 1 - a0
         else if y < 2 * j.1 * w + 1 then a1 else a0 - 1) +
        (if m + 1 = 0 then (L + 1) * w + 1
         else if m + 1 = 2 * ((2 * L + 1) * w) then 0 else _) ↔ _
      simp only [hm0, hm_ne, hmod1, hnot_lt, htop, hne_2Y_0, ↓reduceIte]
      have hm_val : m = 2 * y + 1 := by omega
      omega
    · have hm_lt : m < 2 * ((2 * L + 1) * w) := by omega
      have hm_ne : m ≠ 2 * ((2 * L + 1) * w) := by omega
      by_cases heven : m % 2 = 0
      · have hodd1 : ¬ ((m + 1) % 2 = 0) := by omega
        have hdiv_eq : (m + 1) / 2 = y := by omega
        have hm_val : m = 2 * y := by omega
        change (L + 1) * w + 1 ≤
          (if m = 0 then (L + 1) * w + 1
           else if m = 2 * ((2 * L + 1) * w) then 0
           else if m % 2 = 0 then (L + 1) * w + 1 - a0 else _) +
          (if m + 1 = 0 then (L + 1) * w + 1
           else if m + 1 = 2 * ((2 * L + 1) * w) then 0
           else if (m + 1) % 2 = 0 then _
           else if (m + 1) / 2 < 2 * j.1 * w + 1 then
             stepA w L ω ((m + 1) / 2 + 1)
           else stepA w L ω ((m + 1) / 2) - 1) ↔ _
        simp only [hm0, hm_ne, heven, hm1_ne0, htop, hodd1, hdiv_eq, ↓reduceIte]
        change (L + 1) * w + 1 ≤ ((L + 1) * w + 1 - a0) +
          (if y < 2 * j.1 * w + 1 then a1 else a0 - 1) ↔ m ≤ 2 * (2 * j.1 * w) + 1
        split_ifs with hlt <;> omega
      · have heven1 : (m + 1) % 2 = 0 := by omega
        have hdiv_eq : (m + 1) / 2 = y + 1 := by omega
        have hm_val : m = 2 * y + 1 := by omega
        change (L + 1) * w + 1 ≤
          (if m = 0 then (L + 1) * w + 1
           else if m = 2 * ((2 * L + 1) * w) then 0
           else if m % 2 = 0 then _
           else if y < 2 * j.1 * w + 1 then a1 else a0 - 1) +
          (if m + 1 = 0 then (L + 1) * w + 1
           else if m + 1 = 2 * ((2 * L + 1) * w) then 0
           else if (m + 1) % 2 = 0 then (L + 1) * w + 1 - stepA w L ω ((m + 1) / 2)
           else _) ↔ _
        simp only [hm0, hm_ne, heven, hm1_ne0, htop, heven1, hdiv_eq, ↓reduceIte]
        change (L + 1) * w + 1 ≤
          (if y < 2 * j.1 * w + 1 then a1 else a0 - 1) + ((L + 1) * w + 1 - a1) ↔
          m ≤ 2 * (2 * j.1 * w) + 1
        split_ifs with hlt <;> omega

/-! ## Hit-Gated `StepProg` Simulation of Sublabel Threshold Queries -/

/-- Per-coordinate threshold list of length `2` for `SublabelSeed w L`. -/
def sublabelThresholds (L : ℕ) (idx : Fin (2 * L + 1)) : List ℕ :=
  if idx.1 < L + 1 then [idx.1, idx.1 + 1] else [idx.1 - L, idx.1 - L]

lemma sublabelThresholds_length (L : ℕ) (idx : Fin (2 * L + 1)) :
    (sublabelThresholds L idx).length = 2 := by
  unfold sublabelThresholds
  split_ifs <;> rfl

lemma sublabelThresholds_length_le (L : ℕ) (idx : Fin (2 * L + 1)) :
    (sublabelThresholds L idx).length ≤ 2 := by
  rw [sublabelThresholds_length]

private lemma stepProg_depthLe_mono {m W : ℕ} {thresholds : Fin m → List ℕ} {R : Type}
    (s : StepProg m W thresholds R) :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → s.DepthLe d₁ → s.DepthLe d₂ := by
  induction s with
  | ret _ => intro _ _ _ _; trivial
  | cmp _ _ ltB eqB gtB ihLt ihEq ihGt =>
      intro d₁ d₂ hle hd
      cases d₁ with
      | zero => cases hd
      | succ d₁' =>
          cases d₂ with
          | zero => omega
          | succ d₂' =>
              have hle' : d₁' ≤ d₂' := by omega
              exact ⟨ihLt hle' hd.1, fun f => ihEq f hle' (hd.2.1 f), ihGt hle' hd.2.2⟩

/-- Depth-`≤ 1` step machine testing `s ≤ heightV w L ω i` (`0` label reads). -/
def cmpHeightGeStep {w L : ℕ} (i : Fin (L + 1)) (s : ℕ) :
    StepProg (2 * L + 1) w (sublabelThresholds L) Bool :=
  if h1 : s ≤ i.1 * w + 1 then .ret true
  else if h2 : (i.1 + 1) * w < s then .ret false
  else
    let piv : Fin w := ⟨s - i.1 * w - 1, by
      have : (i.1 + 1) * w = i.1 * w + w := by ring
      omega⟩
    .cmp (uCoord L i) piv (.ret false) (fun _ => .ret true) (.ret true)

/-- Depth-`≤ 1` step machine testing `i * w + u_i + delta ≤ thresh` (`0` label reads). -/
def cmpHeightLeConstStep {w L : ℕ} (hw : 1 ≤ w) (i : Fin (L + 1)) (delta thresh : ℕ) :
    StepProg (2 * L + 1) w (sublabelThresholds L) Bool :=
  if h1 : thresh < i.1 * w + delta then .ret false
  else if h2 : w - 1 ≤ thresh - i.1 * w - delta then .ret true
  else
    let piv : Fin w := ⟨thresh - i.1 * w - delta, by omega⟩
    .cmp (uCoord L i) piv (.ret true) (fun _ => .ret true) (.ret false)

/-- Depth-`≤ 1` step machine testing
`(if cond then heightV w L ω i else heightV w L ω i - 1) ≤ thresh`. -/
def cmpHeightShiftedStep {w L : ℕ} (i : Fin (L + 1)) (useIdx1 : Bool) (thresh : ℕ) :
    StepProg (2 * L + 1) w (sublabelThresholds L) Bool :=
  if hlo : thresh < i.1 * w then .ret false
  else if hhi : (i.1 + 1) * w ≤ thresh then .ret true
  else
    let piv : Fin w := ⟨thresh - i.1 * w, by
      have : (i.1 + 1) * w = i.1 * w + w := by ring
      omega⟩
    .cmp (uCoord L i) piv
      (.ret true)
      (fun vals =>
        let k : Fin (sublabelThresholds L (uCoord L i)).length :=
          if useIdx1 then ⟨1, by rw [sublabelThresholds_length]; decide⟩
          else ⟨0, by rw [sublabelThresholds_length]; decide⟩
        .ret (!vals k))
      (.ret false)

lemma cmpHeightGeStep_depthLe {w L : ℕ} (i : Fin (L + 1)) (s : ℕ) :
    (cmpHeightGeStep (w := w) i s).DepthLe 1 := by
  unfold cmpHeightGeStep
  split_ifs
  · trivial
  · trivial
  · exact ⟨trivial, fun _ => trivial, trivial⟩

lemma cmpHeightLeConstStep_depthLe {w L : ℕ} (hw : 1 ≤ w) (i : Fin (L + 1)) (delta thresh : ℕ) :
    (cmpHeightLeConstStep hw i delta thresh).DepthLe 1 := by
  unfold cmpHeightLeConstStep
  split_ifs
  · trivial
  · trivial
  · exact ⟨trivial, fun _ => trivial, trivial⟩

lemma cmpHeightShiftedStep_depthLe {w L : ℕ} (i : Fin (L + 1)) (useIdx1 : Bool) (thresh : ℕ) :
    (cmpHeightShiftedStep (w := w) i useIdx1 thresh).DepthLe 1 := by
  unfold cmpHeightShiftedStep
  by_cases h1 : thresh < i.1 * w
  · simp only [h1, ↓reduceDIte]
    trivial
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : (i.1 + 1) * w ≤ thresh
    · simp only [h2, ↓reduceDIte]
      trivial
    · simp only [h2, ↓reduceDIte]
      exact ⟨trivial, fun _ => trivial, trivial⟩

lemma cmpHeightGeStep_eval {w L : ℕ} (ω : SublabelSeed w L) (lbl : ℕ → Bool)
    (i : Fin (L + 1)) (s : ℕ) :
    (cmpHeightGeStep i s).eval ω lbl = decide (s ≤ heightV w L ω i) := by
  have hu : (ω (uCoord L i)).1 < w := (ω (uCoord L i)).2
  have hexp : (i.1 + 1) * w = i.1 * w + w := by ring
  have hv_def : heightV w L ω i = i.1 * w + (ω (uCoord L i)).1 + 1 := rfl
  unfold cmpHeightGeStep
  by_cases h1 : s ≤ i.1 * w + 1
  · rw [dite_eq_left h1, StepProg.eval]
    exact (decide_eq_true (by omega)).symm
  · rw [dite_eq_right h1]
    by_cases h2 : (i.1 + 1) * w < s
    · rw [dite_eq_left h2, StepProg.eval]
      exact (decide_eq_false (by omega)).symm
    · rw [dite_eq_right h2]
      dsimp only [StepProg.eval]
      let piv : Fin w := ⟨s - i.1 * w - 1, by omega⟩
      by_cases hlt : ω (uCoord L i) < piv
      · have hlt' : (ω (uCoord L i)).1 < s - i.1 * w - 1 := hlt
        rw [ite_eq_left_iff.mpr (fun hc => absurd hlt hc)]
        exact (decide_eq_false (by omega)).symm
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hlt)]
        have hge' : s - i.1 * w - 1 ≤ (ω (uCoord L i)).1 := Nat.not_lt.mp hlt
        by_cases heq : ω (uCoord L i) = piv
        · rw [ite_eq_left_iff.mpr (fun hc => absurd heq hc)]
          exact (decide_eq_true (by omega)).symm
        · rw [ite_eq_right_iff.mpr (fun hc => absurd hc heq)]
          exact (decide_eq_true (by omega)).symm

lemma cmpHeightLeConstStep_eval {w L : ℕ} (hw : 1 ≤ w) (ω : SublabelSeed w L) (lbl : ℕ → Bool)
    (i : Fin (L + 1)) (delta thresh : ℕ) :
    (cmpHeightLeConstStep hw i delta thresh).eval ω lbl =
      decide (i.1 * w + (ω (uCoord L i)).1 + delta ≤ thresh) := by
  have hu : (ω (uCoord L i)).1 < w := (ω (uCoord L i)).2
  unfold cmpHeightLeConstStep
  by_cases h1 : thresh < i.1 * w + delta
  · rw [dite_eq_left h1, StepProg.eval]
    exact (decide_eq_false (by omega)).symm
  · rw [dite_eq_right h1]
    by_cases h2 : w - 1 ≤ thresh - i.1 * w - delta
    · rw [dite_eq_left h2, StepProg.eval]
      exact (decide_eq_true (by omega)).symm
    · rw [dite_eq_right h2]
      dsimp only [StepProg.eval]
      let piv : Fin w := ⟨thresh - i.1 * w - delta, by omega⟩
      by_cases hlt : ω (uCoord L i) < piv
      · have hlt' : (ω (uCoord L i)).1 < thresh - i.1 * w - delta := hlt
        rw [ite_eq_left_iff.mpr (fun hc => absurd hlt hc)]
        exact (decide_eq_true (by omega)).symm
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hlt)]
        have hge' : thresh - i.1 * w - delta ≤ (ω (uCoord L i)).1 := Nat.not_lt.mp hlt
        by_cases heq : ω (uCoord L i) = piv
        · have heq' : (ω (uCoord L i)).1 = thresh - i.1 * w - delta := congrArg Fin.val heq
          rw [ite_eq_left_iff.mpr (fun hc => absurd heq hc)]
          exact (decide_eq_true (by omega)).symm
        · have hne' : (ω (uCoord L i)).1 ≠ thresh - i.1 * w - delta := fun h => heq (Fin.ext h)
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc heq)]
          exact (decide_eq_false (by omega)).symm

lemma cmpHeightShiftedStep_eval {w L : ℕ} (ω : SublabelSeed w L) (j : ℕ)
    (i : Fin (L + 1)) (useIdx1 : Bool) (thresh : ℕ) :
    (cmpHeightShiftedStep i useIdx1 thresh).eval ω (labelOracle j) =
      decide
        ((if (if useIdx1 then i.1 + 1 ≤ j else i.1 ≤ j) then heightV w L ω i
          else heightV w L ω i - 1) ≤ thresh) := by
  have hu : (ω (uCoord L i)).1 < w := (ω (uCoord L i)).2
  have hexp : (i.1 + 1) * w = i.1 * w + w := by ring
  have hv_def : heightV w L ω i = i.1 * w + (ω (uCoord L i)).1 + 1 := rfl
  unfold cmpHeightShiftedStep
  by_cases h1 : thresh < i.1 * w
  · rw [dite_eq_left h1, StepProg.eval]
    split_ifs <;> exact (decide_eq_false (by omega)).symm
  · rw [dite_eq_right h1]
    by_cases h2 : (i.1 + 1) * w ≤ thresh
    · rw [dite_eq_left h2, StepProg.eval]
      split_ifs <;> exact (decide_eq_true (by omega)).symm
    · rw [dite_eq_right h2]
      dsimp only [StepProg.eval]
      let piv : Fin w := ⟨thresh - i.1 * w, by omega⟩
      by_cases hlt : ω (uCoord L i) < piv
      · have hlt' : (ω (uCoord L i)).1 < thresh - i.1 * w := hlt
        rw [ite_eq_left_iff.mpr (fun hc => absurd hlt hc)]
        split_ifs <;> exact (decide_eq_true (by omega)).symm
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hlt)]
        have hge' : thresh - i.1 * w ≤ (ω (uCoord L i)).1 := Nat.not_lt.mp hlt
        by_cases heq : ω (uCoord L i) = piv
        · have heq' : (ω (uCoord L i)).1 = thresh - i.1 * w := congrArg Fin.val heq
          rw [ite_eq_left_iff.mpr (fun hc => absurd heq hc)]
          have hi_lt : (uCoord L i).1 < L + 1 := i.2
          cases useIdx1
          · have hget : (sublabelThresholds L (uCoord L i)).get
                ⟨0, by rw [sublabelThresholds_length]; decide⟩ = i.1 := by
              simp [sublabelThresholds, uCoord, Nat.le_of_lt_succ i.2]
            change (!labelOracle j ((sublabelThresholds L (uCoord L i)).get ⟨0, _⟩)) = _
            rw [hget]
            dsimp only [labelOracle]
            by_cases hle : i.1 ≤ j
            · simp only [Bool.false_eq_true, ↓reduceIte, hle, decide_true, Bool.not_true]
              exact (decide_eq_false (by omega)).symm
            · simp only [Bool.false_eq_true, ↓reduceIte, hle, decide_false, Bool.not_false]
              exact (decide_eq_true (by omega)).symm
          · have hget : (sublabelThresholds L (uCoord L i)).get
                ⟨1, by rw [sublabelThresholds_length]; decide⟩ = i.1 + 1 := by
              simp [sublabelThresholds, uCoord, Nat.le_of_lt_succ i.2]
            change (!labelOracle j ((sublabelThresholds L (uCoord L i)).get ⟨1, _⟩)) = _
            rw [hget]
            dsimp only [labelOracle]
            by_cases hle : i.1 + 1 ≤ j
            · simp only [↓reduceIte, hle, decide_true, Bool.not_true]
              exact (decide_eq_false (by omega)).symm
            · simp only [↓reduceIte, hle, decide_false, Bool.not_false]
              exact (decide_eq_true (by omega)).symm
        · have hne' : (ω (uCoord L i)).1 ≠ thresh - i.1 * w := fun h => heq (Fin.ext h)
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc heq)]
          split_ifs <;> exact (decide_eq_false (by omega)).symm

/-- Hit-gated step machine of comparison depth at most `2` computing
`decide ((sublabelVal w L ω j m).1 ≤ t)`. -/
def sublabelStep (w L : ℕ) (hw : 1 ≤ w) (q : Fin (subBlockCount w L) × ℕ) :
    StepProg (2 * L + 1) w (sublabelThresholds L) Bool :=
  let m := q.1.1
  let t := q.2
  let M := (L + 1) * w
  let Y := (2 * L + 1) * w
  if m = 0 then .ret (decide (M + 1 ≤ t))
  else if m = 2 * Y then .ret true
  else
    let y := m / 2
    let blk := y / w
    let rem : Fin w := ⟨y % w, Nat.mod_lt y hw⟩
    if m % 2 = 0 then
      if M + 1 ≤ t then .ret true
      else
        let s := M + 1 - t
        if hblk : 2 * L ≤ blk then
          cmpHeightGeStep ⟨L, by omega⟩ s
        else
          let i := blk / 2
          if blk % 2 = 0 then
            cmpHeightGeStep ⟨i, by omega⟩ s
          else
            .cmp (vCoord L ⟨i, by omega⟩) rem
              (cmpHeightGeStep ⟨i + 1, by omega⟩ s)
              (fun _ => cmpHeightGeStep ⟨i, by omega⟩ s)
              (cmpHeightGeStep ⟨i, by omega⟩ s)
    else
      if hblk : 2 * L ≤ blk then
        cmpHeightLeConstStep hw ⟨L, by omega⟩ 0 t
      else
        let i := blk / 2
        if blk % 2 = 0 then
          cmpHeightShiftedStep ⟨i, by omega⟩ (decide (1 ≤ y % w)) t
        else
          .cmp (vCoord L ⟨i, by omega⟩) rem
            (cmpHeightShiftedStep ⟨i + 1, by omega⟩ false t)
            (fun vals =>
              let k : Fin (sublabelThresholds L (vCoord L ⟨i, by omega⟩)).length :=
                ⟨0, by rw [sublabelThresholds_length]; decide⟩
              if vals k then
                cmpHeightLeConstStep hw ⟨i + 1, by omega⟩ 1 t
              else
                cmpHeightLeConstStep hw ⟨i, by omega⟩ 0 t)
            (cmpHeightShiftedStep ⟨i, by omega⟩ true t)

lemma sublabelStep_depthLe (w L : ℕ) (hw : 1 ≤ w) (q : Fin (subBlockCount w L) × ℕ) :
    (sublabelStep w L hw q).DepthLe 2 := by
  have d1_2 : ∀ {s : StepProg (2 * L + 1) w (sublabelThresholds L) Bool},
      s.DepthLe 1 → s.DepthLe 2 :=
    fun h => stepProg_depthLe_mono _ (by decide : 1 ≤ 2) h
  unfold sublabelStep
  dsimp only
  split_ifs
  · trivial
  · trivial
  · trivial
  · exact d1_2 (cmpHeightGeStep_depthLe _ _)
  · exact d1_2 (cmpHeightGeStep_depthLe _ _)
  · exact ⟨cmpHeightGeStep_depthLe _ _, fun _ => cmpHeightGeStep_depthLe _ _,
           cmpHeightGeStep_depthLe _ _⟩
  · exact d1_2 (cmpHeightLeConstStep_depthLe hw _ _ _)
  · exact d1_2 (cmpHeightShiftedStep_depthLe _ _ _)
  · refine ⟨cmpHeightShiftedStep_depthLe _ _ _, fun vals => ?_,
            cmpHeightShiftedStep_depthLe _ _ _⟩
    dsimp only
    split_ifs <;> exact cmpHeightLeConstStep_depthLe hw _ _ _

lemma sublabelStep_eval (w L : ℕ) (hw : 2 ≤ w) (ω : SublabelSeed w L) (j : Fin L)
    (q : Fin (subBlockCount w L) × ℕ) :
    (sublabelStep w L (by omega) q).eval ω (labelOracle j.1) =
      decide ((sublabelVal w L ω j q.1).1 ≤ q.2) := by
  have hw1 : 1 ≤ w := by omega
  rcases q with ⟨⟨m, hm_lt⟩, t⟩
  unfold sublabelStep sublabelVal
  dsimp only
  by_cases hm0 : m = 0
  · simp only [hm0, ↓reduceIte, StepProg.eval]
  · simp only [hm0, ↓reduceIte]
    by_cases hm2Y : m = 2 * ((2 * L + 1) * w)
    · simp only [hm2Y, ↓reduceIte, StepProg.eval, Nat.zero_le, decide_true]
    · simp only [hm2Y, ↓reduceIte]
      have hrem_lt : (m / 2) % w < w := Nat.mod_lt (m / 2) hw1
      have hy_decomp : m / 2 = ((m / 2) / w) * w + (m / 2) % w := by
        have h1 := Nat.div_add_mod (m / 2) w
        rw [Nat.mul_comm w ((m / 2) / w)] at h1
        omega
      by_cases hm_even : m % 2 = 0
      · simp only [hm_even, ↓reduceIte]
        have hb := stepA_bounds ω (m / 2)
        by_cases htM : (L + 1) * w + 1 ≤ t
        · simp only [htM, ↓reduceIte, StepProg.eval]
          exact (decide_eq_true (by omega)).symm
        · simp only [htM, ↓reduceIte]
          have hiff : decide ((L + 1) * w + 1 - t ≤ stepA w L ω (m / 2)) =
              decide ((L + 1) * w + 1 - stepA w L ω (m / 2) ≤ t) := by
            by_cases hle : (L + 1) * w + 1 - t ≤ stepA w L ω (m / 2)
            · rw [decide_eq_true hle, decide_eq_true (by omega)]
            · rw [decide_eq_false hle, decide_eq_false (by omega)]
          rw [← hiff]
          by_cases hblk : 2 * L ≤ (m / 2) / w
          · rw [dite_eq_left hblk, cmpHeightGeStep_eval, stepA_of_ge ω hblk]
          · rw [dite_eq_right hblk]
            by_cases hev_blk : ((m / 2) / w) % 2 = 0
            · rw [ite_eq_left_iff.mpr (fun hc => absurd hev_blk hc),
                  cmpHeightGeStep_eval, stepA_of_even ω hblk hev_blk]
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hev_blk),
                  stepA_of_odd ω hblk hev_blk]
              dsimp only [StepProg.eval]
              let vi := ω (vCoord L ⟨((m / 2) / w) / 2, by omega⟩)
              let rem : Fin w := ⟨(m / 2) % w, hrem_lt⟩
              by_cases hlt_v : vi < rem
              · have hnot_le : ¬ ((m / 2) % w ≤ vi.1) := by
                  have : vi.1 < (m / 2) % w := hlt_v
                  omega
                rw [ite_eq_left_iff.mpr (fun hc => absurd hlt_v hc),
                    ite_eq_right_iff.mpr (fun hc => absurd hc hnot_le),
                    cmpHeightGeStep_eval]
              · have hle_v : (m / 2) % w ≤ vi.1 := Nat.not_lt.mp hlt_v
                rw [ite_eq_right_iff.mpr (fun hc => absurd hc hlt_v),
                    ite_eq_left_iff.mpr (fun hc => absurd hle_v hc)]
                by_cases heq_v : vi = rem
                · rw [ite_eq_left_iff.mpr (fun hc => absurd heq_v hc), cmpHeightGeStep_eval]
                · rw [ite_eq_right_iff.mpr (fun hc => absurd hc heq_v), cmpHeightGeStep_eval]
      · simp only [hm_even, ↓reduceIte]
        by_cases hblk : 2 * L ≤ (m / 2) / w
        · simp only [hblk, ↓reduceDIte]
          rw [cmpHeightLeConstStep_eval, stepA_of_ge ω hblk]
          have hy_ge : 2 * L * w ≤ m / 2 := by
            have := Nat.mul_le_mul_right w hblk
            omega
          have hystar_lt : 2 * j.1 * w + 1 < 2 * L * w := by
            have hjL : j.1 + 1 ≤ L := Nat.succ_le_of_lt j.2
            have hmul : (2 * j.1 + 2) * w ≤ 2 * L * w :=
              Nat.mul_le_mul_right w (by omega)
            have hexp : (2 * j.1 + 2) * w = 2 * j.1 * w + 2 * w := by ring
            omega
          have hnot_lt : ¬ (m / 2 < 2 * j.1 * w + 1) := by omega
          rw [ite_eq_right_iff.mpr (fun hc => absurd hc hnot_lt)]
          dsimp only [heightV]
          rfl
        · simp only [hblk, ↓reduceDIte]
          have hlt_blk : (m / 2) / w < 2 * L := by omega
          by_cases hev_blk : ((m / 2) / w) % 2 = 0
          · rw [ite_eq_left_iff.mpr (fun hc => absurd hev_blk hc), cmpHeightShiftedStep_eval]
            obtain ⟨hA0, hA1⟩ := stepA_even_succ_eq hw1 ω hlt_blk hev_blk
            rw [hA0, hA1]
            have hi2 : (m / 2) / w = 2 * (((m / 2) / w) / 2) := by omega
            by_cases hrem1 : 1 ≤ (m / 2) % w
            · simp only [hrem1, decide_true, ↓reduceIte]
              have hcond : ((((m / 2) / w) / 2 + 1 ≤ j.1) ↔ (m / 2 < 2 * j.1 * w + 1)) := by
                constructor <;> intro hc
                · have hmul : ((m / 2) / w + 2) * w ≤ 2 * j.1 * w :=
                    Nat.mul_le_mul_right w (by omega)
                  have hexp : ((m / 2) / w + 2) * w = ((m / 2) / w) * w + 2 * w := by ring
                  omega
                · by_contra hgt
                  have hmul : 2 * j.1 * w ≤ 2 * (((m / 2) / w) / 2) * w :=
                    Nat.mul_le_mul_right w (by omega)
                  rw [← hi2] at hmul
                  omega
              by_cases hlt_y : m / 2 < 2 * j.1 * w + 1
              · simp [hlt_y, hcond.mpr hlt_y]
              · have hnot : ¬ (((m / 2) / w) / 2 + 1 ≤ j.1) := fun h => hlt_y (hcond.mp h)
                simp [hlt_y, hnot]
            · simp only [hrem1, decide_false, Bool.false_eq_true, ↓reduceIte]
              have hcond : ((((m / 2) / w) / 2 ≤ j.1) ↔ (m / 2 < 2 * j.1 * w + 1)) := by
                constructor <;> intro hc
                · have hmul : 2 * (((m / 2) / w) / 2) * w ≤ 2 * j.1 * w :=
                    Nat.mul_le_mul_right w (by omega)
                  rw [← hi2] at hmul
                  omega
                · by_contra hgt
                  have hmul : (2 * j.1 + 2) * w ≤ 2 * (((m / 2) / w) / 2) * w :=
                    Nat.mul_le_mul_right w (by omega)
                  rw [← hi2] at hmul
                  have hexp : (2 * j.1 + 2) * w = 2 * j.1 * w + 2 * w := by ring
                  omega
              by_cases hlt_y : m / 2 < 2 * j.1 * w + 1
              · simp [hlt_y, hcond.mpr hlt_y]
              · have hnot : ¬ (((m / 2) / w) / 2 ≤ j.1) := fun h => hlt_y (hcond.mp h)
                simp [hlt_y, hnot]
          · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hev_blk)]
            dsimp only [StepProg.eval]
            have hi2 : (m / 2) / w = 2 * (((m / 2) / w) / 2) + 1 := by omega
            have hcond : ((((m / 2) / w) / 2 + 1 ≤ j.1) ↔ (m / 2 < 2 * j.1 * w + 1)) := by
              constructor <;> intro hc
              · have hmul : (2 * (((m / 2) / w) / 2) + 2) * w ≤ 2 * j.1 * w :=
                  Nat.mul_le_mul_right w (by omega)
                have hexp : (2 * (((m / 2) / w) / 2) + 2) * w =
                    (2 * (((m / 2) / w) / 2) + 1) * w + w := by ring
                rw [← hi2] at hexp
                omega
              · by_contra hgt
                have hmul : (2 * j.1 + 1) * w ≤ (2 * (((m / 2) / w) / 2) + 1) * w :=
                  Nat.mul_le_mul_right w (by omega)
                rw [← hi2] at hmul
                have hexp : (2 * j.1 + 1) * w = 2 * j.1 * w + w := by ring
                omega
            let vi := ω (vCoord L ⟨((m / 2) / w) / 2, by omega⟩)
            let rem : Fin w := ⟨(m / 2) % w, hrem_lt⟩
            by_cases hlt_v : vi < rem
            · have hlt_v' : vi.1 < (m / 2) % w := hlt_v
              rw [ite_eq_left_iff.mpr (fun hc => absurd hlt_v hc), cmpHeightShiftedStep_eval]
              have hnot_le : ¬ ((m / 2) % w ≤ vi.1) := by omega
              have hA0 : stepA w L ω (m / 2) = heightV w L ω ⟨((m / 2) / w) / 2 + 1, by omega⟩ := by
                rw [stepA_of_odd ω hblk hev_blk, ite_eq_right_iff.mpr (fun hc => absurd hc hnot_le)]
              have hA1 := stepA_odd_succ_of_gt_jump hw1 ω hblk hev_blk (by omega)
              rw [hA0, hA1]
              by_cases hlt_y : m / 2 < 2 * j.1 * w + 1
              · simp [hlt_y, hcond.mpr hlt_y]
              · have hnot : ¬ (((m / 2) / w) / 2 + 1 ≤ j.1) := fun h => hlt_y (hcond.mp h)
                simp [hlt_y, hnot]
            · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hlt_v)]
              have hle_v : (m / 2) % w ≤ vi.1 := Nat.not_lt.mp hlt_v
              have hA0 : stepA w L ω (m / 2) = heightV w L ω ⟨((m / 2) / w) / 2, by omega⟩ := by
                rw [stepA_of_odd ω hblk hev_blk, ite_eq_left_iff.mpr (fun hc => absurd hle_v hc)]
              by_cases heq_v : vi = rem
              · have heq_v' : vi.1 = (m / 2) % w := congrArg Fin.val heq_v
                rw [ite_eq_left_iff.mpr (fun hc => absurd heq_v hc)]
                have hA1 := stepA_odd_succ_of_gt_jump hw1 ω hblk hev_blk (by omega)
                rw [hA0, hA1]
                have hget : (sublabelThresholds L (vCoord L ⟨((m / 2) / w) / 2, by omega⟩)).get
                    ⟨0, by rw [sublabelThresholds_length]; decide⟩ = ((m / 2) / w) / 2 + 1 := by
                  have hnot_le : ¬ (L + 1 + ((m / 2) / w) / 2 ≤ L) := by omega
                  simp [sublabelThresholds, vCoord, hnot_le]
                  omega
                change (if labelOracle j.1
                    ((sublabelThresholds L (vCoord L ⟨((m / 2) / w) / 2, _⟩)).get ⟨0, _⟩) then
                    cmpHeightLeConstStep hw1 ⟨((m / 2) / w) / 2 + 1, _⟩ 1 t
                  else
                    cmpHeightLeConstStep hw1 ⟨((m / 2) / w) / 2, _⟩ 0 t).eval ω (labelOracle j.1) = _
                rw [hget]
                dsimp only [labelOracle]
                by_cases hlt_y : m / 2 < 2 * j.1 * w + 1
                · have hle_j : ((m / 2) / w) / 2 + 1 ≤ j.1 := hcond.mpr hlt_y
                  simp only [hlt_y, hle_j, decide_true, ↓reduceIte,
                    cmpHeightLeConstStep_eval, heightV]
                · have hnot : ¬ (((m / 2) / w) / 2 + 1 ≤ j.1) := fun h => hlt_y (hcond.mp h)
                  simp only [hlt_y, hnot, decide_false, Bool.false_eq_true, ↓reduceIte,
                    cmpHeightLeConstStep_eval, heightV]
                  rfl
              · have hne_v' : vi.1 ≠ (m / 2) % w := fun h => heq_v (Fin.ext h)
                have hlt_w : (m / 2) % w + 1 < w := by
                  have := vi.2; omega
                obtain ⟨hd, hm'⟩ := div_mod_succ_of_mod_lt hw1 hlt_w
                have hA1 : stepA w L ω (m / 2 + 1) =
                    heightV w L ω ⟨((m / 2) / w) / 2, by omega⟩ := by
                  have hnot1 : ¬ 2 * L ≤ (m / 2 + 1) / w := by omega
                  have hodd1 : ¬ ((m / 2 + 1) / w) % 2 = 0 := by rw [hd]; exact hev_blk
                  rw [stepA_of_odd ω hnot1 hodd1]
                  have hfin : (⟨((m / 2 + 1) / w) / 2, by omega⟩ : Fin L) =
                      ⟨((m / 2) / w) / 2, by omega⟩ := by
                    apply Fin.ext; dsimp only; rw [hd]
                  have hle1 : (m / 2 + 1) % w ≤
                      (ω (vCoord L ⟨((m / 2 + 1) / w) / 2, by omega⟩)).1 := by
                    rw [hfin, hm']; change (m / 2) % w + 1 ≤ vi.1; omega
                  rw [ite_eq_left_iff.mpr (fun hc => absurd hle1 hc)]
                  congr 1; apply Fin.ext; dsimp only; rw [hd]
                rw [ite_eq_right_iff.mpr (fun hc => absurd hc heq_v),
                    cmpHeightShiftedStep_eval, hA0, hA1]
                by_cases hlt_y : m / 2 < 2 * j.1 * w + 1
                · simp [hlt_y, hcond.mpr hlt_y]
                · have hnot : ¬ (((m / 2) / w) / 2 + 1 ≤ j.1) := fun h => hlt_y (hcond.mp h)
                  simp [hlt_y, hnot]

end TruthMines.Results.RandomizedTarskiTripling
