module

public import TruthMines.Results.RandomizedTarskiTripling.HitBound

/-!
# Decoupled Two-Dimensional Base Hard Family (`r = 0`)

This module constructs the `0`-indexed decoupled two-dimensional Tarski family
`base2DMap w L hw P j : Grid (gridWidth w 0 L) 2 → Grid (gridWidth w 0 L) 2` parameterized by any
stripe width `w ≥ 1`, any label count `L`, seed `P : Fin (L + 1) → Fin w`, and hidden label
`j : Fin L`:

1. `base2DMap_monotone` and `base2DMap_fixed_iff`: every instance is coordinatewise monotone and
   has the unique fixed point `base2DFixedPoint w L P j = (j * w + P j, (j + 1) * w + P (j + 1))`.
2. `base2DStep`, `base2DStep_eval`, and `base2DStep_depthLe`: every evaluation query is computed by
   a hit-gated `StepProg` of comparison depth at most `4` and threshold list length `1` (compiled
   across multiplexed sub-instances in `Tripling.lean` with factor `8 / b`).
-/

@[expose] public section

namespace TruthMines.Results.RandomizedTarskiTripling

/-- `1`-dimensional attraction map toward `i * w + P i` clamped to stripe `[i * w, i * w + w - 1]`. -/
def base1DH (w : ℕ) {L : ℕ} (P : Fin (L + 1) → Fin w) (i : Fin (L + 1)) (x : ℕ) : ℕ :=
  let lo := i.1 * w
  let hi := lo + w - 1
  let pi := lo + (P i).1
  if x < lo then lo
  else if x < pi then x + 1
  else if x = pi then x
  else if x ≤ hi then x - 1
  else hi

/-- `1`-dimensional direction/label bit inside stripe `i`, reading `i ≤ j` only at `x = i * w + P i`. -/
def base1DE (w : ℕ) {L : ℕ} (P : Fin (L + 1) → Fin w) (j : ℕ) (i : Fin (L + 1)) (x : ℕ) : ℕ :=
  let pi := i.1 * w + (P i).1
  if x < pi then 0
  else if x = pi then (if i.1 ≤ j then 1 else 0)
  else 1

lemma base1DH_bounds {w L : ℕ} (hw : 1 ≤ w) (P : Fin (L + 1) → Fin w)
    (i : Fin (L + 1)) (x : ℕ) :
    i.1 * w ≤ base1DH w P i x ∧ base1DH w P i x ≤ i.1 * w + w - 1 := by
  have hpi : (P i).1 < w := (P i).2
  dsimp only [base1DH]
  split_ifs <;> omega

lemma base1DH_lt_gridWidth {w L : ℕ} (hw : 1 ≤ w) (P : Fin (L + 1) → Fin w)
    (i : Fin (L + 1)) (x : ℕ) :
    base1DH w P i x < gridWidth w 0 L := by
  have hb := (base1DH_bounds hw P i x).2
  have hi : i.1 + 1 ≤ L + 1 := Nat.succ_le_of_lt i.2
  have hmul : (i.1 + 1) * w ≤ (L + 1) * w := Nat.mul_le_mul_right w hi
  dsimp only [gridWidth]
  have hcomm : (L + 1) * w = w * (L + 1) := Nat.mul_comm _ _
  have h1 : i.1 * w + w = (i.1 + 1) * w := by ring
  omega

lemma base1DH_mono {w L : ℕ} (hw : 1 ≤ w) (P : Fin (L + 1) → Fin w)
    {i₁ i₂ : Fin (L + 1)} {x₁ x₂ : ℕ} (hi : i₁ ≤ i₂) (hx : x₁ ≤ x₂) :
    base1DH w P i₁ x₁ ≤ base1DH w P i₂ x₂ := by
  by_cases heq : i₁ = i₂
  · subst heq
    have hpi : (P i₁).1 < w := (P i₁).2
    dsimp only [base1DH]
    split_ifs <;> omega
  · have hval_ne : i₁.1 ≠ i₂.1 := fun h => heq (Fin.ext h)
    have hlt : i₁.1 + 1 ≤ i₂.1 := Nat.succ_le_of_lt (lt_of_le_of_ne hi hval_ne)
    have hmul : (i₁.1 + 1) * w ≤ i₂.1 * w := Nat.mul_le_mul_right w hlt
    have hb₁ := (base1DH_bounds hw P i₁ x₁).2
    have hb₂ := (base1DH_bounds hw P i₂ x₂).1
    have h1 : i₁.1 * w + w = (i₁.1 + 1) * w := by ring
    omega

lemma base1DH_eq_self_iff {w L : ℕ} (hw : 1 ≤ w) (P : Fin (L + 1) → Fin w)
    (i : Fin (L + 1)) (x : ℕ) :
    base1DH w P i x = x ↔ x = i.1 * w + (P i).1 := by
  have hpi : (P i).1 < w := (P i).2
  dsimp only [base1DH]
  split_ifs <;> omega

lemma base1DE_le_one {w L : ℕ} (P : Fin (L + 1) → Fin w) (j : ℕ) (i : Fin (L + 1)) (x : ℕ) :
    base1DE w P j i x ≤ 1 := by
  dsimp only [base1DE]
  split_ifs <;> omega

lemma stripe_of_lt_gridWidth {w L x : ℕ} (hx : x < gridWidth w 0 L) :
    x / w < L + 1 := by
  dsimp only [gridWidth] at hx
  by_cases hw : w = 0
  · subst hw
    simp at hx
  · exact Nat.div_lt_of_lt_mul hx

lemma div_add_base1DE_mono {w L : ℕ} (P : Fin (L + 1) → Fin w) (j : ℕ)
    {x₁ x₂ : ℕ} (hx₁ : x₁ < gridWidth w 0 L) (hx₂ : x₂ < gridWidth w 0 L) (hle : x₁ ≤ x₂) :
    x₁ / w + base1DE w P j ⟨x₁ / w, stripe_of_lt_gridWidth hx₁⟩ x₁ ≤
      x₂ / w + base1DE w P j ⟨x₂ / w, stripe_of_lt_gridWidth hx₂⟩ x₂ := by
  have hdiv : x₁ / w ≤ x₂ / w := Nat.div_le_div_right hle
  by_cases heq : x₁ / w = x₂ / w
  · have hfin : (⟨x₁ / w, stripe_of_lt_gridWidth hx₁⟩ : Fin (L + 1)) =
        ⟨x₂ / w, stripe_of_lt_gridWidth hx₂⟩ := by
      ext
      exact heq
    rw [hfin]
    dsimp only [base1DE]
    split_ifs <;> omega
  · have he₁ := base1DE_le_one P j ⟨x₁ / w, stripe_of_lt_gridWidth hx₁⟩ x₁
    omega

/-- The `0`-indexed decoupled two-dimensional Tarski map on `Grid (gridWidth w 0 L) 2`. -/
def base2DMap (w L : ℕ) (hw : 1 ≤ w) (P : Fin (L + 1) → Fin w) (j : Fin L)
    (pt : Grid (gridWidth w 0 L) 2) : Grid (gridWidth w 0 L) 2 :=
  let x := (pt 0).1
  let y := (pt 1).1
  let ix : Fin (L + 1) := ⟨x / w, stripe_of_lt_gridWidth (pt 0).2⟩
  let iy : Fin (L + 1) := ⟨y / w, stripe_of_lt_gridWidth (pt 1).2⟩
  let ex := base1DE w P j.1 ix x
  let ey := base1DE w P j.1 iy y
  let tx : Fin (L + 1) := ⟨(iy.1 + ey) - 1, by
    have := iy.2
    have := base1DE_le_one P j.1 iy y
    omega⟩
  let ty : Fin (L + 1) := ⟨min L (ix.1 + ex), by omega⟩
  fun c =>
    if c = 0 then ⟨base1DH w P tx x, base1DH_lt_gridWidth hw P tx x⟩
    else ⟨base1DH w P ty y, base1DH_lt_gridWidth hw P ty y⟩

/-- Unique fixed point `(j * w + P j, (j + 1) * w + P (j + 1))` of `base2DMap w L hw P j`. -/
def base2DFixedPoint (w L : ℕ) (P : Fin (L + 1) → Fin w) (j : Fin L) :
    Grid (gridWidth w 0 L) 2 :=
  let j0 : Fin (L + 1) := ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  let j1 : Fin (L + 1) := ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
  have hlt : ∀ i : Fin (L + 1), i.1 * w + (P i).1 < gridWidth w 0 L := by
    intro i
    have hpi := (P i).2
    have hi : i.1 + 1 ≤ L + 1 := Nat.succ_le_of_lt i.2
    have hmul : (i.1 + 1) * w ≤ (L + 1) * w := Nat.mul_le_mul_right w hi
    dsimp only [gridWidth]
    have hcomm : (L + 1) * w = w * (L + 1) := Nat.mul_comm _ _
    have h1 : i.1 * w + w = (i.1 + 1) * w := by ring
    omega
  fun c =>
    if c = 0 then ⟨j0.1 * w + (P j0).1, hlt j0⟩
    else ⟨j1.1 * w + (P j1).1, hlt j1⟩

lemma mul_add_div_stripe {w a r : ℕ} (hw : 1 ≤ w) (hr : r < w) :
    (a * w + r) / w = a := by
  have hpos : 0 < w := hw
  rw [Nat.mul_comm a w, Nat.mul_add_div hpos, Nat.div_eq_zero_iff.mpr (Or.inr hr), add_zero]

theorem base2DMap_monotone (w L : ℕ) (hw : 1 ≤ w) (P : Fin (L + 1) → Fin w) (j : Fin L) :
    Monotone (base2DMap w L hw P j) := by
  intro pt₁ pt₂ hle c
  have hx : (pt₁ 0).1 ≤ (pt₂ 0).1 := hle 0
  have hy : (pt₁ 1).1 ≤ (pt₂ 1).1 := hle 1
  have hsum_x := div_add_base1DE_mono P j.1 (pt₁ 0).2 (pt₂ 0).2 hx
  have hsum_y := div_add_base1DE_mono P j.1 (pt₁ 1).2 (pt₂ 1).2 hy
  dsimp only [base2DMap]
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte, Fin.le_iff_val_le_val]
    refine base1DH_mono hw P ?_ hx
    rw [Fin.le_iff_val_le_val]
    dsimp only
    omega
  · simp only [hc, ↓reduceIte, Fin.le_iff_val_le_val]
    refine base1DH_mono hw P ?_ hy
    rw [Fin.le_iff_val_le_val]
    dsimp only
    omega

theorem base2DMap_fixed_iff (w L : ℕ) (hw : 1 ≤ w) (P : Fin (L + 1) → Fin w) (j : Fin L)
    (pt : Grid (gridWidth w 0 L) 2) :
    base2DMap w L hw P j pt = pt ↔ pt = base2DFixedPoint w L P j := by
  have h1' : ¬ (1 : Fin 2) = 0 := by decide
  constructor
  · intro hfix
    have h0 : (base2DMap w L hw P j pt 0).1 = (pt 0).1 := congrArg Fin.val (congrFun hfix 0)
    have h1 : (base2DMap w L hw P j pt 1).1 = (pt 1).1 := congrArg Fin.val (congrFun hfix 1)
    dsimp only [base2DMap] at h0 h1
    simp only [↓reduceIte] at h0
    simp only [h1', ↓reduceIte] at h1
    let ix : Fin (L + 1) := ⟨(pt 0).1 / w, stripe_of_lt_gridWidth (pt 0).2⟩
    let iy : Fin (L + 1) := ⟨(pt 1).1 / w, stripe_of_lt_gridWidth (pt 1).2⟩
    let ex := base1DE w P j.1 ix (pt 0).1
    let ey := base1DE w P j.1 iy (pt 1).1
    let tx : Fin (L + 1) := ⟨(iy.1 + ey) - 1, by
      have := iy.2; have := base1DE_le_one P j.1 iy (pt 1).1; omega⟩
    let ty : Fin (L + 1) := ⟨min L (ix.1 + ex), by omega⟩
    change base1DH w P tx (pt 0).1 = (pt 0).1 at h0
    change base1DH w P ty (pt 1).1 = (pt 1).1 at h1
    rw [base1DH_eq_self_iff hw] at h0 h1
    have hx_div : ix.1 = tx.1 := by
      change (pt 0).1 / w = tx.1
      rw [h0, mul_add_div_stripe hw (P tx).2]
    have hy_div : iy.1 = ty.1 := by
      change (pt 1).1 / w = ty.1
      rw [h1, mul_add_div_stripe hw (P ty).2]
    have hix_eq : ix = tx := Fin.ext hx_div
    have hiy_eq : iy = ty := Fin.ext hy_div
    have hex_val : ex = if ix.1 ≤ j.1 then 1 else 0 := by
      change base1DE w P j.1 ix (pt 0).1 = _
      dsimp only [base1DE]
      rw [hix_eq, h0]
      simp [← hix_eq]
    have hey_val : ey = if iy.1 ≤ j.1 then 1 else 0 := by
      change base1DE w P j.1 iy (pt 1).1 = _
      dsimp only [base1DE]
      rw [hiy_eq, h1]
      simp [← hiy_eq]
    have hjL : j.1 < L := j.2
    have htx_eq : ix.1 = (iy.1 + (if iy.1 ≤ j.1 then 1 else 0)) - 1 := by
      rw [hx_div]
      change (iy.1 + ey) - 1 = _
      rw [hey_val]
    have hty_eq : iy.1 = min L (ix.1 + (if ix.1 ≤ j.1 then 1 else 0)) := by
      rw [hy_div]
      change min L (ix.1 + ex) = _
      rw [hex_val]
    have hij : ix.1 = j.1 ∧ iy.1 = j.1 + 1 := by
      split_ifs at htx_eq hty_eq <;> omega
    have htx_j : tx = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ :=
      Fin.ext (by rw [← hx_div, hij.1])
    have hty_j : ty = ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ :=
      Fin.ext (by rw [← hy_div, hij.2])
    funext c
    by_cases hc : c = 0
    · subst hc
      apply Fin.ext
      dsimp only [base2DFixedPoint]
      simp only [↓reduceIte]
      rw [h0, htx_j]
    · have hc1 : c = 1 := by
        ext
        have := c.2
        have hne : c.1 ≠ 0 := fun h => hc (Fin.ext h)
        omega
      subst hc1
      apply Fin.ext
      dsimp only [base2DFixedPoint]
      simp only [h1', ↓reduceIte]
      rw [h1, hty_j]
  · rintro rfl
    let j0 : Fin (L + 1) := ⟨j.1, Nat.lt_succ_of_lt j.2⟩
    let j1 : Fin (L + 1) := ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    have hfp0 : (base2DFixedPoint w L P j 0).1 = j0.1 * w + (P j0).1 := rfl
    have hfp1 : (base2DFixedPoint w L P j 1).1 = j1.1 * w + (P j1).1 := by
      dsimp only [base2DFixedPoint, j1]
      simp only [h1', ↓reduceIte]
    have hdiv0 : (base2DFixedPoint w L P j 0).1 / w = j.1 := by
      rw [hfp0, mul_add_div_stripe hw (P j0).2]
    have hdiv1 : (base2DFixedPoint w L P j 1).1 / w = j.1 + 1 := by
      rw [hfp1, mul_add_div_stripe hw (P j1).2]
    have hex :
        base1DE w P j.1
          ⟨(base2DFixedPoint w L P j 0).1 / w,
            stripe_of_lt_gridWidth (base2DFixedPoint w L P j 0).2⟩
          (base2DFixedPoint w L P j 0).1 = 1 := by
      have hix :
          (⟨(base2DFixedPoint w L P j 0).1 / w,
            stripe_of_lt_gridWidth (base2DFixedPoint w L P j 0).2⟩ : Fin (L + 1)) = j0 :=
        Fin.ext hdiv0
      rw [hix, hfp0]
      dsimp only [base1DE, j0]
      simp
    have hey :
        base1DE w P j.1
          ⟨(base2DFixedPoint w L P j 1).1 / w,
            stripe_of_lt_gridWidth (base2DFixedPoint w L P j 1).2⟩
          (base2DFixedPoint w L P j 1).1 = 0 := by
      have hiy :
          (⟨(base2DFixedPoint w L P j 1).1 / w,
            stripe_of_lt_gridWidth (base2DFixedPoint w L P j 1).2⟩ : Fin (L + 1)) = j1 :=
        Fin.ext hdiv1
      rw [hiy, hfp1]
      dsimp only [base1DE, j1]
      have hnot : ¬ j.1 + 1 ≤ j.1 := by omega
      simp [hnot]
    funext c
    by_cases hc : c = 0
    · subst hc
      apply Fin.ext
      dsimp only [base2DMap]
      simp only [↓reduceIte]
      refine (base1DH_eq_self_iff hw P _ _).mpr ?_
      have htx :
          (⟨(base2DFixedPoint w L P j 1).1 / w +
              base1DE w P j.1
                ⟨(base2DFixedPoint w L P j 1).1 / w,
                  stripe_of_lt_gridWidth (base2DFixedPoint w L P j 1).2⟩
                (base2DFixedPoint w L P j 1).1 - 1,
            by
              have := stripe_of_lt_gridWidth (base2DFixedPoint w L P j 1).2
              have := base1DE_le_one P j.1
                ⟨(base2DFixedPoint w L P j 1).1 / w,
                  stripe_of_lt_gridWidth (base2DFixedPoint w L P j 1).2⟩
                (base2DFixedPoint w L P j 1).1
              omega⟩ : Fin (L + 1)) = j0 := by
        ext
        dsimp only [j0]
        rw [hey, hdiv1]
        omega
      rw [htx, hfp0]
    · have hc1 : c = 1 := by
        ext
        have := c.2
        have hne : c.1 ≠ 0 := fun h => hc (Fin.ext h)
        omega
      subst hc1
      apply Fin.ext
      dsimp only [base2DMap]
      simp only [h1', ↓reduceIte]
      refine (base1DH_eq_self_iff hw P _ _).mpr ?_
      have hty :
          (⟨min L
              ((base2DFixedPoint w L P j 0).1 / w +
                base1DE w P j.1
                  ⟨(base2DFixedPoint w L P j 0).1 / w,
                    stripe_of_lt_gridWidth (base2DFixedPoint w L P j 0).2⟩
                  (base2DFixedPoint w L P j 0).1),
            by omega⟩ : Fin (L + 1)) = j1 := by
        ext
        dsimp only [j1]
        rw [hex, hdiv0]
        have := j.2
        omega
      rw [hty, hfp1]

/-! ## Hit-Gated `StepProg` Simulation for `base2DMap` -/

/-- Per-stripe threshold list `[i]` for `base2DMap`. -/
def base2DThresholds (L : ℕ) (i : Fin (L + 1)) : List ℕ :=
  [i.1]

/-- Hit-gated step subprogram computing `base1DE w P j ix x` when `ix = x / w`. -/
def base1DEStep {w L : ℕ} (hw : 1 ≤ w) {R : Type}
    (ix : Fin (L + 1)) (x : ℕ)
    (cont : ℕ → StepProg (L + 1) w (base2DThresholds L) R) :
    StepProg (L + 1) w (base2DThresholds L) R :=
  let off : Fin w := ⟨x % w, Nat.mod_lt x hw⟩
  .cmp ix off
    (cont 1)
    (fun vals => cont (if vals ⟨0, by simp [base2DThresholds]⟩ then 1 else 0))
    (cont 0)

/-- Hit-gated step subprogram computing `base1DH w P i x`. -/
def base1DHStep {w L : ℕ} (hw : 1 ≤ w) {R : Type}
    (i : Fin (L + 1)) (x : ℕ)
    (cont : ℕ → StepProg (L + 1) w (base2DThresholds L) R) :
    StepProg (L + 1) w (base2DThresholds L) R :=
  let lo := i.1 * w
  let hi := lo + w - 1
  if x < lo then cont lo
  else if hi < x then cont hi
  else
    let off : Fin w := ⟨x % w, Nat.mod_lt x hw⟩
    .cmp i off
      (cont (x - 1))
      (fun _ => cont x)
      (cont (x + 1))

lemma base1DEStep_eval {w L : ℕ} (hw : 1 ≤ w) {R : Type}
    (P : Fin (L + 1) → Fin w) (j : ℕ)
    (ix : Fin (L + 1)) (x : ℕ) (hdiv : x / w = ix.1)
    (cont : ℕ → StepProg (L + 1) w (base2DThresholds L) R) :
    (base1DEStep hw ix x cont).eval P (labelOracle j) =
      (cont (base1DE w P j ix x)).eval P (labelOracle j) := by
  have hx_decomp : x = ix.1 * w + x % w := by
    have h1 := Nat.div_add_mod x w
    rw [hdiv, Nat.mul_comm w ix.1] at h1
    omega
  dsimp only [base1DEStep, StepProg.eval, base1DE]
  by_cases hlt : P ix < ⟨x % w, Nat.mod_lt x hw⟩
  · have hlt' : (P ix).1 < x % w := hlt
    have h1 : ¬ x < ix.1 * w + (P ix).1 := by omega
    have h2 : ¬ x = ix.1 * w + (P ix).1 := by omega
    simp only [hlt, h1, h2, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    have hge : x % w ≤ (P ix).1 := Nat.not_lt.mp hlt
    by_cases heq : P ix = ⟨x % w, Nat.mod_lt x hw⟩
    · have heq' : (P ix).1 = x % w := congrArg Fin.val heq
      have h1 : ¬ x < ix.1 * w + (P ix).1 := by omega
      have h2 : x = ix.1 * w + (P ix).1 := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd heq h),
          ite_eq_right_iff.mpr (fun h => absurd h h1),
          ite_eq_left_iff.mpr (fun h => absurd h2 h)]
      congr 2
      change (if decide (ix.1 ≤ j) = true then 1 else 0) = if ix.1 ≤ j then 1 else 0
      by_cases hle : ix.1 ≤ j <;> simp [hle]
    · have hne' : (P ix).1 ≠ x % w := fun h => heq (Fin.ext h)
      have h1 : x < ix.1 * w + (P ix).1 := by omega
      simp only [heq, h1, ↓reduceIte]

lemma base1DHStep_eval {w L : ℕ} (hw : 1 ≤ w) {R : Type}
    (P : Fin (L + 1) → Fin w) (lbl : ℕ → Bool)
    (i : Fin (L + 1)) (x : ℕ)
    (cont : ℕ → StepProg (L + 1) w (base2DThresholds L) R) :
    (base1DHStep hw i x cont).eval P lbl =
      (cont (base1DH w P i x)).eval P lbl := by
  have hpi : (P i).1 < w := (P i).2
  dsimp only [base1DHStep, base1DH]
  by_cases hlo : x < i.1 * w
  · simp only [hlo, ↓reduceIte]
  · simp only [hlo, ↓reduceIte]
    by_cases hhi : i.1 * w + w - 1 < x
    · have hle : ¬ x ≤ i.1 * w + w - 1 := by omega
      have hlt_pi : ¬ x < i.1 * w + (P i).1 := by omega
      have heq_pi : ¬ x = i.1 * w + (P i).1 := by omega
      simp only [hhi, hle, hlt_pi, heq_pi, ↓reduceIte]
    · simp only [hhi, ↓reduceIte, StepProg.eval]
      have hdiv : x / w = i.1 := by
        have h1 : i.1 * w ≤ x := by omega
        have h2 : x < (i.1 + 1) * w := by
          have : i.1 * w + w = (i.1 + 1) * w := by ring
          omega
        exact Nat.div_eq_of_lt_le h1 h2
      have hx_decomp : x = i.1 * w + x % w := by
        have h1 := Nat.div_add_mod x w
        rw [hdiv, Nat.mul_comm w i.1] at h1
        omega
      have hle_hi : x ≤ i.1 * w + w - 1 := by omega
      by_cases hlt : P i < ⟨x % w, Nat.mod_lt x hw⟩
      · have hlt' : (P i).1 < x % w := hlt
        have h1 : ¬ x < i.1 * w + (P i).1 := by omega
        have h2 : ¬ x = i.1 * w + (P i).1 := by omega
        simp only [hlt, h1, h2, hle_hi, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        have hge : x % w ≤ (P i).1 := Nat.not_lt.mp hlt
        by_cases heq : P i = ⟨x % w, Nat.mod_lt x hw⟩
        · have heq' : (P i).1 = x % w := congrArg Fin.val heq
          have h1 : ¬ x < i.1 * w + (P i).1 := by omega
          have h2 : x = i.1 * w + (P i).1 := by omega
          rw [ite_eq_left_iff.mpr (fun h => absurd heq h),
              ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_left_iff.mpr (fun h => absurd h2 h)]
        · have hne' : (P i).1 ≠ x % w := fun h => heq (Fin.ext h)
          have h1 : x < i.1 * w + (P i).1 := by omega
          simp only [heq, h1, ↓reduceIte]

lemma StepProg.depthLe_mono {m W : ℕ} {thresholds : Fin m → List ℕ} {R : Type}
    (s : StepProg m W thresholds R) :
    ∀ {d₁ d₂ : ℕ}, d₁ ≤ d₂ → s.DepthLe d₁ → s.DepthLe d₂ := by
  induction s with
  | ret _ =>
      intro _ _ _ _
      trivial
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

/-- Hit-gated step machine of comparison depth at most `4` computing `base2DMap w L hw P j pt`. -/
def base2DStep (w L : ℕ) (hw : 1 ≤ w) (pt : Grid (gridWidth w 0 L) 2) :
    StepProg (L + 1) w (base2DThresholds L) (Grid (gridWidth w 0 L) 2) :=
  let x := (pt 0).1
  let y := (pt 1).1
  let ix : Fin (L + 1) := ⟨x / w, stripe_of_lt_gridWidth (pt 0).2⟩
  let iy : Fin (L + 1) := ⟨y / w, stripe_of_lt_gridWidth (pt 1).2⟩
  have hgw : 0 < gridWidth w 0 L := Nat.mul_pos hw (Nat.succ_pos L)
  base1DEStep hw ix x fun ex =>
    base1DEStep hw iy y fun ey =>
      let tx : Fin (L + 1) := ⟨min L ((iy.1 + ey) - 1), by omega⟩
      let ty : Fin (L + 1) := ⟨min L (ix.1 + ex), by omega⟩
      base1DHStep hw tx x fun hx =>
        base1DHStep hw ty y fun hy =>
          .ret fun c =>
            if c = 0 then ⟨min (gridWidth w 0 L - 1) hx, by omega⟩
            else ⟨min (gridWidth w 0 L - 1) hy, by omega⟩

lemma base1DHStep_depthLe {w L : ℕ} (hw : 1 ≤ w) {R : Type}
    (i : Fin (L + 1)) (x : ℕ) (d : ℕ)
    (cont : ℕ → StepProg (L + 1) w (base2DThresholds L) R)
    (hcont : ∀ v, (cont v).DepthLe d) :
    (base1DHStep hw i x cont).DepthLe (d + 1) := by
  dsimp only [base1DHStep]
  split_ifs
  · exact StepProg.depthLe_mono _ (Nat.le_succ d) (hcont _)
  · exact StepProg.depthLe_mono _ (Nat.le_succ d) (hcont _)
  · exact ⟨hcont _, fun _ => hcont _, hcont _⟩

lemma base2DStep_depthLe (w L : ℕ) (hw : 1 ≤ w) (pt : Grid (gridWidth w 0 L) 2) :
    (base2DStep w L hw pt).DepthLe 4 := by
  dsimp only [base2DStep, base1DEStep]
  refine ⟨?_, fun _ => ?_, ?_⟩ <;>
    refine ⟨?_, fun _ => ?_, ?_⟩ <;>
    refine base1DHStep_depthLe hw _ _ 1 _ fun _ =>
      base1DHStep_depthLe hw _ _ 0 _ fun _ => trivial

lemma base2DStep_eval (w L : ℕ) (hw : 1 ≤ w) (P : Fin (L + 1) → Fin w) (j : Fin L)
    (pt : Grid (gridWidth w 0 L) 2) :
    (base2DStep w L hw pt).eval P (labelOracle j.1) = base2DMap w L hw P j pt := by
  dsimp only [base2DStep]
  rw [base1DEStep_eval hw P j.1 _ _ rfl, base1DEStep_eval hw P j.1 _ _ rfl,
      base1DHStep_eval hw P, base1DHStep_eval hw P]
  dsimp only [StepProg.eval, base2DMap]
  let ix : Fin (L + 1) := ⟨(pt 0).1 / w, stripe_of_lt_gridWidth (pt 0).2⟩
  let iy : Fin (L + 1) := ⟨(pt 1).1 / w, stripe_of_lt_gridWidth (pt 1).2⟩
  let ex := base1DE w P j.1 ix (pt 0).1
  let ey := base1DE w P j.1 iy (pt 1).1
  have htx_min : min L ((iy.1 + ey) - 1) = (iy.1 + ey) - 1 := by
    have := iy.2
    have := base1DE_le_one P j.1 iy (pt 1).1
    omega
  have htx_eq : (⟨min L ((iy.1 + ey) - 1), by omega⟩ : Fin (L + 1)) =
      ⟨(iy.1 + ey) - 1, by
        have := iy.2; have := base1DE_le_one P j.1 iy (pt 1).1; omega⟩ :=
    Fin.ext htx_min
  funext c
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte]
    apply Fin.ext
    dsimp only
    rw [Nat.min_eq_right (Nat.le_sub_one_of_lt (base1DH_lt_gridWidth hw P _ _))]
    congr 1
  · simp only [hc, ↓reduceIte]
    apply Fin.ext
    dsimp only
    exact Nat.min_eq_right (Nat.le_sub_one_of_lt (base1DH_lt_gridWidth hw P _ _))

end TruthMines.Results.RandomizedTarskiTripling
