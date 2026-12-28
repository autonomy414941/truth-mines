module

public import TruthMines.Results.TuranPowerSum.DiskSeparation
public import TruthMines.Results.TuranPowerSum.CertCore

/-!
# Soundness of the Fixed-Point Interval Evaluator and 8D Certificate Checker

Bridges the pure-kernel integer interval evaluator (`CertCore.lean`) to the real and complex
analytic bounds of `EscapeAndGrowth.lean`, `MomentsAndGronwall.lean`, and `DiskSeparation.lean`:

1. Soundness of `fdiv`, `cdiv`, `Iv` interval arithmetic, and `cmul`.
2. Soundness of self-certifying integer square roots (`clampSqrtLo`, `certSqrtHi`, `ivSqrtNN`)
   independent of Newton guess heuristics.
3. Soundness of `arcDotHi` via the zero-calculus unit-circle arc lemmas (`unit_arc_dot_le_*`).
4. Soundness of `evalInnerYEmpty`, `evalInnerCs3`, and `checkInnerFuel` via `cs3_projection_le`
   applied to `disk1s_bound`, `disk2_bound`, and `disk1u_bound`.
5. Soundness of `evalOuter`, `checkOuterFuel`, and `checkShard`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.TuranPowerSum

/-! ### Fixed-Point Scale and Floor/Ceiling Division Soundness -/

theorem SC_pos_int : (0 : Int) < SC := by decide

theorem SC_pos : (0 : ℝ) < (SC : ℝ) := by
  unfold SC; norm_num

theorem SC_nonneg : (0 : ℝ) ≤ (SC : ℝ) := SC_pos.le

theorem SC_ne_zero : (SC : ℝ) ≠ 0 := SC_pos.ne'

theorem fdiv_mul_le (a : Int) {b : Int} (hb : 0 < b) :
    (fdiv a b : ℝ) * (b : ℝ) ≤ (a : ℝ) := by
  unfold fdiv
  have h : (a / b) * b ≤ a := Int.ediv_mul_le a (Int.ne_of_gt hb)
  exact_mod_cast h

theorem fdiv_le_div (a : Int) {b : Int} (hb : 0 < b) :
    (fdiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact fdiv_mul_le a hb

theorem le_cdiv_mul (a : Int) {b : Int} (hb : 0 < b) :
    (a : ℝ) ≤ (cdiv a b : ℝ) * (b : ℝ) := by
  unfold cdiv
  have h : ((-a) / b) * b ≤ -a := Int.ediv_mul_le (-a) (Int.ne_of_gt hb)
  have h2 : a ≤ -(((-a) / b) * b) := by omega
  have h3 : a ≤ (-((-a) / b)) * b := by
    have : -(((-a) / b) * b) = (-((-a) / b)) * b := by ring
    omega
  exact_mod_cast h3

theorem div_le_cdiv (a : Int) {b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  exact le_cdiv_mul a hb

theorem fdiv_le_cdiv (a : Int) {b : Int} (hb : 0 < b) :
    fdiv a b ≤ cdiv a b := by
  have h := (fdiv_le_div a hb).trans (div_le_cdiv a hb)
  exact_mod_cast h

/-! ### Interval Containment (`inIv`) and Arithmetic Soundness -/

/-- Real value `x` lies in the scaled fixed-point interval `[a.lo / SC, a.hi / SC]`. -/
def inIv (a : Iv) (x : ℝ) : Prop :=
  (a.lo : ℝ) / (SC : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ) / (SC : ℝ)

namespace Iv

theorem lo_le_hi_of_inIv {a : Iv} {x : ℝ} (h : inIv a x) : a.lo ≤ a.hi := by
  have hle : (a.lo : ℝ) / (SC : ℝ) ≤ (a.hi : ℝ) / (SC : ℝ) := h.1.trans h.2
  rw [div_le_div_iff_of_pos_right SC_pos] at hle
  exact_mod_cast hle

theorem const_sound (num : Int) {den : Int} (hden : 0 < den) :
    inIv (Iv.const num den) ((num : ℝ) / (den : ℝ)) := by
  unfold inIv Iv.const
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  constructor
  · rw [div_le_iff₀ SC_pos]
    have h1 := fdiv_le_div (num * SC) hden
    have h2 : ((num * SC : Int) : ℝ) / (den : ℝ) = ((num : ℝ) / (den : ℝ)) * (SC : ℝ) := by
      push_cast; ring
    linarith
  · rw [le_div_iff₀ SC_pos]
    have h1 := div_le_cdiv (num * SC) hden
    have h2 : ((num * SC : Int) : ℝ) / (den : ℝ) = ((num : ℝ) / (den : ℝ)) * (SC : ℝ) := by
      push_cast; ring
    linarith

theorem pt_sound (v : Int) : inIv (Iv.pt v) ((v : ℝ) / (SC : ℝ)) :=
  ⟨le_rfl, le_rfl⟩

theorem pt_SC_sound : inIv (Iv.pt SC) 1 := by
  unfold inIv Iv.pt
  rw [div_self SC_ne_zero]
  exact ⟨le_rfl, le_rfl⟩

theorem add_sound {a b : Iv} {x y : ℝ} (hx : inIv a x) (hy : inIv b y) :
    inIv (Iv.add a b) (x + y) := by
  unfold inIv Iv.add at *
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem sub_sound {a b : Iv} {x y : ℝ} (hx : inIv a x) (hy : inIv b y) :
    inIv (Iv.sub a b) (x - y) := by
  unfold inIv Iv.sub at *
  push_cast
  rw [sub_div, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

theorem neg_sound {a : Iv} {x : ℝ} (hx : inIv a x) :
    inIv (Iv.neg a) (-x) := by
  unfold inIv Iv.neg at *
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

theorem scaleInt_sound {a : Iv} {x : ℝ} (hx : inIv a x) (k : Int) :
    inIv (Iv.scaleInt a k) ((k : ℝ) * x) := by
  unfold inIv Iv.scaleInt at *
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceIte]
    have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    push_cast
    constructor
    · calc ((a.lo : ℝ) * (k : ℝ)) / (SC : ℝ)
          = (k : ℝ) * ((a.lo : ℝ) / (SC : ℝ)) := by ring
        _ ≤ (k : ℝ) * x := mul_le_mul_of_nonneg_left hx.1 hkR
    · calc (k : ℝ) * x
          ≤ (k : ℝ) * ((a.hi : ℝ) / (SC : ℝ)) := mul_le_mul_of_nonneg_left hx.2 hkR
        _ = ((a.hi : ℝ) * (k : ℝ)) / (SC : ℝ) := by ring
  · simp only [hk, ↓reduceIte]
    have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge hk))
    push_cast
    constructor
    · calc ((a.hi : ℝ) * (k : ℝ)) / (SC : ℝ)
          = (k : ℝ) * ((a.hi : ℝ) / (SC : ℝ)) := by ring
        _ ≤ (k : ℝ) * x := mul_le_mul_of_nonpos_left hx.2 hkR
    · calc (k : ℝ) * x
          ≤ (k : ℝ) * ((a.lo : ℝ) / (SC : ℝ)) := mul_le_mul_of_nonpos_left hx.1 hkR
        _ = ((a.lo : ℝ) * (k : ℝ)) / (SC : ℝ) := by ring

private theorem rect_mul_bounds {x0 x1 y0 y1 x y : ℝ}
    (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1) :
    min (min (x0 * y0) (x0 * y1)) (min (x1 * y0) (x1 * y1)) ≤ x * y ∧
      x * y ≤ max (max (x0 * y0) (x0 * y1)) (max (x1 * y0) (x1 * y1)) := by
  by_cases hxp : 0 ≤ x
  · have h1 : min (x0 * y0) (x0 * y1) ≤ x0 * y := by
      by_cases hy : 0 ≤ x0
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy0 hy)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hy))
    have h2 : min (x1 * y0) (x1 * y1) ≤ x1 * y := by
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy0 (hxp.trans hx1))
    have h3 : x0 * y ≤ max (x0 * y0) (x0 * y1) := by
      by_cases hy : 0 ≤ x0
      · exact (mul_le_mul_of_nonneg_left hy1 hy).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left hy0 (le_of_not_ge hy)).trans (le_max_left _ _)
    have h4 : x1 * y ≤ max (x1 * y0) (x1 * y1) :=
      (mul_le_mul_of_nonneg_left hy1 (hxp.trans hx1)).trans (le_max_right _ _)
    by_cases hyp : 0 ≤ y
    · exact ⟨(min_le_left _ _).trans (h1.trans (mul_le_mul_of_nonneg_right hx0 hyp)),
             (mul_le_mul_of_nonneg_right hx1 hyp).trans (h4.trans (le_max_right _ _))⟩
    · have hyn : y ≤ 0 := le_of_not_ge hyp
      exact ⟨(min_le_right _ _).trans (h2.trans (mul_le_mul_of_nonpos_right hx1 hyn)),
             (mul_le_mul_of_nonpos_right hx0 hyn).trans (h3.trans (le_max_left _ _))⟩
  · have hxn : x ≤ 0 := le_of_not_ge hxp
    have h1 : min (x0 * y0) (x0 * y1) ≤ x0 * y :=
      (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy1 (hx0.trans hxn))
    have h2 : min (x1 * y0) (x1 * y1) ≤ x1 * y := by
      by_cases hy : 0 ≤ x1
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy0 hy)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hy))
    have h3 : x0 * y ≤ max (x0 * y0) (x0 * y1) :=
      (mul_le_mul_of_nonpos_left hy0 (hx0.trans hxn)).trans (le_max_left _ _)
    have h4 : x1 * y ≤ max (x1 * y0) (x1 * y1) := by
      by_cases hy : 0 ≤ x1
      · exact (mul_le_mul_of_nonneg_left hy1 hy).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left hy0 (le_of_not_ge hy)).trans (le_max_left _ _)
    by_cases hyp : 0 ≤ y
    · exact ⟨(min_le_left _ _).trans (h1.trans (mul_le_mul_of_nonneg_right hx0 hyp)),
             (mul_le_mul_of_nonneg_right hx1 hyp).trans (h4.trans (le_max_right _ _))⟩
    · have hyn : y ≤ 0 := le_of_not_ge hyp
      exact ⟨(min_le_right _ _).trans (h2.trans (mul_le_mul_of_nonpos_right hx1 hyn)),
             (mul_le_mul_of_nonpos_right hx0 hyn).trans (h3.trans (le_max_left _ _))⟩

theorem mul_sound {a b : Iv} {x y : ℝ} (hx : inIv a x) (hy : inIv b y) :
    inIv (Iv.mul a b) (x * y) := by
  unfold inIv Iv.mul min4 max4
  have hax0 : (a.lo : ℝ) ≤ x * (SC : ℝ) := (div_le_iff₀ SC_pos).1 hx.1
  have hax1 : x * (SC : ℝ) ≤ (a.hi : ℝ) := (le_div_iff₀ SC_pos).1 hx.2
  have hby0 : (b.lo : ℝ) ≤ y * (SC : ℝ) := (div_le_iff₀ SC_pos).1 hy.1
  have hby1 : y * (SC : ℝ) ≤ (b.hi : ℝ) := (le_div_iff₀ SC_pos).1 hy.2
  obtain ⟨hmin, hmax⟩ := rect_mul_bounds hax0 hax1 hby0 hby1
  have hxy : (x * (SC : ℝ)) * (y * (SC : ℝ)) = (x * y) * ((SC : ℝ) * (SC : ℝ)) := by ring
  rw [hxy] at hmin hmax
  constructor
  · dsimp only
    rw [div_le_iff₀ SC_pos]
    have hf := fdiv_mul_le
      (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) SC_pos_int
    have hcast : ((min (min (a.lo * b.lo) (a.lo * b.hi))
        (min (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) =
        min (min ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
          (min ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) := by
      push_cast; rfl
    rw [hcast] at hf
    exact le_of_mul_le_mul_right (by nlinarith [SC_pos]) SC_pos
  · dsimp only
    rw [le_div_iff₀ SC_pos]
    have hc := le_cdiv_mul
      (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) SC_pos_int
    have hcast : ((max (max (a.lo * b.lo) (a.lo * b.hi))
        (max (a.hi * b.lo) (a.hi * b.hi)) : Int) : ℝ) =
        max (max ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
          (max ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) := by
      push_cast; rfl
    rw [hcast] at hc
    exact le_of_mul_le_mul_right (by nlinarith [SC_pos]) SC_pos

end Iv

namespace Iv

theorem sq_sound {a : Iv} {x : ℝ} (hx : inIv a x) :
    inIv (Iv.sq a) (x ^ 2) := by
  unfold inIv Iv.sq
  have hax0 : (a.lo : ℝ) ≤ x * (SC : ℝ) := (div_le_iff₀ SC_pos).1 hx.1
  have hax1 : x * (SC : ℝ) ≤ (a.hi : ℝ) := (le_div_iff₀ SC_pos).1 hx.2
  by_cases hlo : 0 ≤ a.lo
  · simp only [hlo, ↓reduceIte]
    have hloR : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast hlo
    have hxSC_nn : 0 ≤ x * (SC : ℝ) := hloR.trans hax0
    have hsq0 : (a.lo : ℝ) * (a.lo : ℝ) ≤ (x * (SC : ℝ)) ^ 2 := by nlinarith
    have hsq1 : (x * (SC : ℝ)) ^ 2 ≤ (a.hi : ℝ) * (a.hi : ℝ) := by nlinarith
    constructor
    · rw [div_le_iff₀ SC_pos]
      have hf := fdiv_mul_le (a.lo * a.lo) SC_pos_int
      push_cast at hf
      exact le_of_mul_le_mul_right (by nlinarith [SC_pos]) SC_pos
    · rw [le_div_iff₀ SC_pos]
      have hc := le_cdiv_mul (a.hi * a.hi) SC_pos_int
      push_cast at hc
      exact le_of_mul_le_mul_right (by nlinarith [SC_pos]) SC_pos
  · simp only [hlo, ↓reduceIte]
    by_cases hhi : a.hi ≤ 0
    · simp only [hhi, ↓reduceIte]
      have hhiR : (a.hi : ℝ) ≤ 0 := by exact_mod_cast hhi
      have hsq0 : (a.hi : ℝ) * (a.hi : ℝ) ≤ (x * (SC : ℝ)) ^ 2 := by nlinarith
      have hsq1 : (x * (SC : ℝ)) ^ 2 ≤ (a.lo : ℝ) * (a.lo : ℝ) := by nlinarith
      constructor
      · rw [div_le_iff₀ SC_pos]
        have hf := fdiv_mul_le (a.hi * a.hi) SC_pos_int
        push_cast at hf
        exact le_of_mul_le_mul_right (by nlinarith [SC_pos]) SC_pos
      · rw [le_div_iff₀ SC_pos]
        have hc := le_cdiv_mul (a.lo * a.lo) SC_pos_int
        push_cast at hc
        exact le_of_mul_le_mul_right (by nlinarith [SC_pos]) SC_pos
    · simp only [hhi, ↓reduceIte]
      constructor
      · simpa using sq_nonneg x
      · rw [le_div_iff₀ SC_pos]
        set m := max (-a.lo) a.hi
        have hm1 : -(m : ℝ) ≤ x * (SC : ℝ) := by
          have : (-a.lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left (-a.lo) a.hi
          linarith
        have hm2 : x * (SC : ℝ) ≤ (m : ℝ) := by
          have : (a.hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right (-a.lo) a.hi
          linarith
        have hsq1 : (x * (SC : ℝ)) ^ 2 ≤ (m : ℝ) * (m : ℝ) := by nlinarith
        have hc := le_cdiv_mul (m * m) SC_pos_int
        push_cast at hc
        exact le_of_mul_le_mul_right (by nlinarith [SC_pos]) SC_pos

theorem divPos_sound {a b : Iv} {x y : ℝ} (hx : inIv a x) (hy : inIv b y)
    (hb : 0 < b.lo) :
    inIv (Iv.divPos a b) (x / y) := by
  unfold inIv Iv.divPos
  have hblo_pos : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hb
  have hbhi_pos : (0 : ℝ) < (b.hi : ℝ) :=
    lt_of_lt_of_le hblo_pos (by exact_mod_cast lo_le_hi_of_inIv hy)
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hblo_pos SC_pos) hy.1
  have hax0 : (a.lo : ℝ) ≤ x * (SC : ℝ) := (div_le_iff₀ SC_pos).1 hx.1
  have hax1 : x * (SC : ℝ) ≤ (a.hi : ℝ) := (le_div_iff₀ SC_pos).1 hx.2
  have hby0 : (b.lo : ℝ) ≤ y * (SC : ℝ) := (div_le_iff₀ SC_pos).1 hy.1
  have hby1 : y * (SC : ℝ) ≤ (b.hi : ℝ) := (le_div_iff₀ SC_pos).1 hy.2
  constructor
  · by_cases halo : 0 ≤ a.lo
    · simp only [halo, ↓reduceIte]
      rw [div_le_iff₀ SC_pos]
      have hbhi_int : 0 < b.hi := lt_of_lt_of_le hb (lo_le_hi_of_inIv hy)
      have hf := fdiv_le_div (a.lo * SC) hbhi_int
      push_cast at hf
      have haloR : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast halo
      have hdiv : ((a.lo : ℝ) * (SC : ℝ)) / (b.hi : ℝ) ≤ (x / y) * (SC : ℝ) := by
        rw [div_le_iff₀ hbhi_pos]
        have h1 : (a.lo : ℝ) ≤ (x / y) * (y * (SC : ℝ)) := by
          have : (x / y) * (y * (SC : ℝ)) = x * (SC : ℝ) := by field_simp [hy_pos.ne']
          rwa [this]
        have h2 : (x / y) * (y * (SC : ℝ)) ≤ (x / y) * (b.hi : ℝ) := by
          have hx_nn : 0 ≤ x := (div_nonneg haloR SC_nonneg).trans hx.1
          exact mul_le_mul_of_nonneg_left hby1 (div_nonneg hx_nn hy_pos.le)
        nlinarith [SC_pos]
      exact hf.trans hdiv
    · simp only [halo, ↓reduceIte]
      rw [div_le_iff₀ SC_pos]
      have hf := fdiv_le_div (a.lo * SC) hb
      push_cast at hf
      have haloR : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge halo))
      have hdiv : ((a.lo : ℝ) * (SC : ℝ)) / (b.lo : ℝ) ≤ (x / y) * (SC : ℝ) := by
        rw [div_le_iff₀ hblo_pos]
        have h3 : (x / y) * (SC : ℝ) * (b.lo : ℝ) ≥ ((a.lo : ℝ) * (SC : ℝ)) := by
          by_cases hx_nn : 0 ≤ x
          · have hnn : 0 ≤ (x / y) * (SC : ℝ) * (b.lo : ℝ) :=
              mul_nonneg (mul_nonneg (div_nonneg hx_nn hy_pos.le) SC_nonneg) hblo_pos.le
            nlinarith [SC_pos]
          · have hx_np : x ≤ 0 := le_of_not_ge hx_nn
            have hm : (x / y) * (b.lo : ℝ) ≥ (x / y) * (y * (SC : ℝ)) :=
              mul_le_mul_of_nonpos_left hby0 (div_nonpos_of_nonpos_of_nonneg hx_np hy_pos.le)
            have heq : (x / y) * (y * (SC : ℝ)) = x * (SC : ℝ) := by
              field_simp [hy_pos.ne']
            rw [heq] at hm
            nlinarith [SC_pos]
        linarith
      exact hf.trans hdiv
  · by_cases hahi : 0 ≤ a.hi
    · simp only [hahi, ↓reduceIte]
      rw [le_div_iff₀ SC_pos]
      have hc := div_le_cdiv (a.hi * SC) hb
      push_cast at hc
      have hahiR : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast hahi
      have hdiv : (x / y) * (SC : ℝ) ≤ ((a.hi : ℝ) * (SC : ℝ)) / (b.lo : ℝ) := by
        rw [le_div_iff₀ hblo_pos]
        by_cases hx_nn : 0 ≤ x
        · have hm : (x / y) * (b.lo : ℝ) ≤ (x / y) * (y * (SC : ℝ)) :=
            mul_le_mul_of_nonneg_left hby0 (div_nonneg hx_nn hy_pos.le)
          have heq : (x / y) * (y * (SC : ℝ)) = x * (SC : ℝ) := by field_simp [hy_pos.ne']
          rw [heq] at hm
          nlinarith [SC_pos]
        · have hx_np : x < 0 := lt_of_not_ge hx_nn
          have : (x / y) * (SC : ℝ) * (b.lo : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hx_np.le hy_pos.le) SC_nonneg)
              hblo_pos.le
          nlinarith [SC_pos]
      exact hdiv.trans hc
    · simp only [hahi, ↓reduceIte]
      rw [le_div_iff₀ SC_pos]
      have hbhi_int : 0 < b.hi := lt_of_lt_of_le hb (lo_le_hi_of_inIv hy)
      have hc := div_le_cdiv (a.hi * SC) hbhi_int
      push_cast at hc
      have hahiR : (a.hi : ℝ) ≤ 0 := by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge hahi))
      have hx_np : x ≤ 0 := hx.2.trans (div_nonpos_of_nonpos_of_nonneg hahiR SC_nonneg)
      have hdiv : (x / y) * (SC : ℝ) ≤ ((a.hi : ℝ) * (SC : ℝ)) / (b.hi : ℝ) := by
        rw [le_div_iff₀ hbhi_pos]
        have hm : (x / y) * (b.hi : ℝ) ≤ (x / y) * (y * (SC : ℝ)) :=
          mul_le_mul_of_nonpos_left hby1 (div_nonpos_of_nonpos_of_nonneg hx_np hy_pos.le)
        have heq : (x / y) * (y * (SC : ℝ)) = x * (SC : ℝ) := by field_simp [hy_pos.ne']
        rw [heq] at hm
        nlinarith [SC_pos]
      exact hdiv.trans hc

theorem clampNN_sound {a : Iv} {x : ℝ} (hx_nn : 0 ≤ x) (hx : inIv a x) :
    inIv (Iv.clampNN a) x := by
  unfold inIv Iv.clampNN at *
  push_cast
  constructor
  · rw [div_le_iff₀ SC_pos]
    exact max_le (by positivity [SC_pos]) ((div_le_iff₀ SC_pos).1 hx.1)
  · rw [le_div_iff₀ SC_pos]
    exact ((le_div_iff₀ SC_pos).1 hx.2).trans (le_max_right _ _)

theorem splitMid_sound {a : Iv} {x : ℝ} (hx : inIv a x) :
    inIv (Iv.splitMid a).1 x ∨ inIv (Iv.splitMid a).2 x := by
  unfold Iv.splitMid inIv at *
  set m := fdiv (a.lo + a.hi) 2
  by_cases hm : x ≤ (m : ℝ) / (SC : ℝ)
  · exact Or.inl ⟨hx.1, hm⟩
  · exact Or.inr ⟨le_of_not_ge hm, hx.2⟩

end Iv

theorem cmul_sound {aRe aIm bRe bIm : Iv} {z w : ℂ}
    (hzRe : inIv aRe z.re) (hzIm : inIv aIm z.im)
    (hwRe : inIv bRe w.re) (hwIm : inIv bIm w.im) :
    inIv (cmul aRe aIm bRe bIm).1 (z * w).re ∧
      inIv (cmul aRe aIm bRe bIm).2 (z * w).im := by
  unfold cmul
  rw [Complex.mul_re, Complex.mul_im]
  exact ⟨Iv.sub_sound (Iv.mul_sound hzRe hwRe) (Iv.mul_sound hzIm hwIm),
         Iv.add_sound (Iv.mul_sound hzRe hwIm) (Iv.mul_sound hzIm hwRe)⟩

/-! ### Soundness of Self-Certifying Integer Square Roots -/

theorem clampSqrtLo_sound (n g : Int) :
    0 ≤ clampSqrtLo n g ∧ (0 ≤ n → (clampSqrtLo n g : ℝ) ≤ Real.sqrt (n : ℝ)) := by
  unfold clampSqrtLo
  split_ifs with hn0 hc1 hc2
  · exact ⟨le_rfl, fun _ => by simp⟩
  · refine ⟨hc1.1, fun _ => ?_⟩
    have hsq : (g : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : ((g * g : Int) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hc1.2
      simpa [sq] using this
    exact Real.le_sqrt_of_sq_le hsq
  · refine ⟨by omega, fun _ => ?_⟩
    have hsq : ((g - 1 : Int) : ℝ) ^ 2 ≤ (n : ℝ) := by
      have : (((g - 1) * (g - 1) : Int) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hc2.2
      simpa [sq] using this
    exact Real.le_sqrt_of_sq_le hsq
  · exact ⟨le_rfl, fun _ => by simp⟩

theorem certSqrtHi_sound (n g : Int) :
    0 ≤ certSqrtHi n g ∧ Real.sqrt (n : ℝ) ≤ (certSqrtHi n g : ℝ) := by
  unfold certSqrtHi
  split_ifs with hn0 hc1 hc2 hc3
  · have hnR : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
    rw [Real.sqrt_eq_zero_of_nonpos hnR]
    exact ⟨le_rfl, by norm_num⟩
  · refine ⟨hc1.1, ?_⟩
    have hr_nn : (0 : ℝ) ≤ ((g - 1 : Int) : ℝ) := by exact_mod_cast hc1.1
    have hsq : (n : ℝ) ≤ ((g - 1 : Int) : ℝ) ^ 2 := by
      have : (n : ℝ) ≤ (((g - 1) * (g - 1) : Int) : ℝ) := by exact_mod_cast hc1.2
      simpa [sq] using this
    exact Real.sqrt_le_iff.2 ⟨hr_nn, hsq⟩
  · refine ⟨hc2.1, ?_⟩
    have hr_nn : (0 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hc2.1
    have hsq : (n : ℝ) ≤ (g : ℝ) ^ 2 := by
      have : (n : ℝ) ≤ ((g * g : Int) : ℝ) := by exact_mod_cast hc2.2
      simpa [sq] using this
    exact Real.sqrt_le_iff.2 ⟨hr_nn, hsq⟩
  · refine ⟨hc3.1, ?_⟩
    have hr_nn : (0 : ℝ) ≤ ((g + 1 : Int) : ℝ) := by exact_mod_cast hc3.1
    have hsq : (n : ℝ) ≤ ((g + 1 : Int) : ℝ) ^ 2 := by
      have : (n : ℝ) ≤ (((g + 1) * (g + 1) : Int) : ℝ) := by exact_mod_cast hc3.2
      simpa [sq] using this
    exact Real.sqrt_le_iff.2 ⟨hr_nn, hsq⟩
  · have hn_ge1 : 1 ≤ n := by omega
    have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
    exact ⟨by omega, Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩⟩

theorem isqrtLo_sound (n : Int) :
    0 ≤ isqrtLo n ∧ (0 ≤ n → (isqrtLo n : ℝ) ≤ Real.sqrt (n : ℝ)) :=
  clampSqrtLo_sound n (approxSqrt n)

theorem isqrtHi_sound (n : Int) :
    0 ≤ isqrtHi n ∧ Real.sqrt (n : ℝ) ≤ (isqrtHi n : ℝ) :=
  certSqrtHi_sound n (approxSqrt n)

theorem ivSqrtNN_sound {a : Iv} {x : ℝ} (hx_nn : 0 ≤ x) (hx : inIv a x) :
    inIv (ivSqrtNN a) (Real.sqrt x) := by
  unfold inIv ivSqrtNN
  have hax0 : (a.lo : ℝ) ≤ x * (SC : ℝ) := (div_le_iff₀ SC_pos).1 hx.1
  have hax1 : x * (SC : ℝ) ≤ (a.hi : ℝ) := (le_div_iff₀ SC_pos).1 hx.2
  have hsqrt_scale : Real.sqrt x * (SC : ℝ) = Real.sqrt (x * ((SC : ℝ) * (SC : ℝ))) := by
    rw [Real.sqrt_mul hx_nn, Real.sqrt_mul_self SC_nonneg]
  constructor
  · by_cases hlo : 0 < a.lo
    · simp only [hlo, ↓reduceIte]
      rw [div_le_iff₀ SC_pos, hsqrt_scale]
      have hprod_nn : 0 ≤ a.lo * SC := mul_nonneg hlo.le SC_pos_int.le
      have h1 := (isqrtLo_sound (a.lo * SC)).2 hprod_nn
      have h2 : ((a.lo * SC : Int) : ℝ) ≤ x * ((SC : ℝ) * (SC : ℝ)) := by
        push_cast; nlinarith [SC_pos]
      exact h1.trans (Real.sqrt_le_sqrt h2)
    · simp only [hlo, ↓reduceIte]
      simp
  · by_cases hhi : 0 < a.hi
    · simp only [hhi, ↓reduceIte]
      rw [le_div_iff₀ SC_pos, hsqrt_scale]
      have h1 := (isqrtHi_sound (a.hi * SC)).2
      have h2 : x * ((SC : ℝ) * (SC : ℝ)) ≤ ((a.hi * SC : Int) : ℝ) := by
        push_cast; nlinarith [SC_pos]
      exact (Real.sqrt_le_sqrt h2).trans h1
    · simp only [hhi, ↓reduceIte]
      have hhiR : (a.hi : ℝ) ≤ 0 := by exact_mod_cast (Int.le_of_not_gt hhi)
      have hx0 : x = 0 := le_antisymm (hx.2.trans (div_nonpos_of_nonpos_of_nonneg hhiR SC_nonneg)) hx_nn
      simp [hx0]

/-! ### Soundness of Circle-Arc Linear Upper Bound (`arcDotHi`) -/

theorem arcOneSideHi_sound (br t0 t1 bi : Int) {x t : ℝ}
    (hx : 0 ≤ x) (hu : x ^ 2 + t ^ 2 = 1)
    (ht0_min : -SC ≤ t0) (ht1_max : t1 ≤ SC)
    (ht0 : (t0 : ℝ) / (SC : ℝ) ≤ t) (ht1 : t ≤ (t1 : ℝ) / (SC : ℝ)) :
    ((br : ℝ) / (SC : ℝ)) * x - ((bi : ℝ) / (SC : ℝ)) * t ≤
      (arcOneSideHi br t0 t1 bi : ℝ) / (SC : ℝ) := by
  unfold arcOneSideHi
  have ht0_le_t1_R : (t0 : ℝ) / (SC : ℝ) ≤ (t1 : ℝ) / (SC : ℝ) := ht0.trans ht1
  have ht0_le_t1 : t0 ≤ t1 := by
    rw [div_le_div_iff_of_pos_right SC_pos] at ht0_le_t1_R
    exact_mod_cast ht0_le_t1_R
  have ht0_abs : t0 * t0 ≤ SC * SC := by nlinarith
  have ht1_abs : t1 * t1 ≤ SC * SC := by nlinarith
  have hmax0 : max 0 (SC * SC - t0 * t0) = SC * SC - t0 * t0 :=
    max_eq_right (by omega)
  have hmax1 : max 0 (SC * SC - t1 * t1) = SC * SC - t1 * t1 :=
    max_eq_right (by omega)
  set t0R : ℝ := (t0 : ℝ) / (SC : ℝ)
  set t1R : ℝ := (t1 : ℝ) / (SC : ℝ)
  set x0R : ℝ := Real.sqrt (1 - t0R ^ 2)
  set x1R : ℝ := Real.sqrt (1 - t1R ^ 2)
  have ht0R_sq : t0R ^ 2 ≤ 1 := by
    dsimp [t0R]; rw [div_pow, div_le_one (sq_pos_of_pos SC_pos)]
    have : ((t0 * t0 : Int) : ℝ) ≤ ((SC * SC : Int) : ℝ) := by exact_mod_cast ht0_abs
    simpa [sq] using this
  have ht1R_sq : t1R ^ 2 ≤ 1 := by
    dsimp [t1R]; rw [div_pow, div_le_one (sq_pos_of_pos SC_pos)]
    have : ((t1 * t1 : Int) : ℝ) ≤ ((SC * SC : Int) : ℝ) := by exact_mod_cast ht1_abs
    simpa [sq] using this
  have hx0R_nn : 0 ≤ x0R := Real.sqrt_nonneg _
  have hx1R_nn : 0 ≤ x1R := Real.sqrt_nonneg _
  have hu0 : x0R ^ 2 + t0R ^ 2 = 1 := by
    dsimp [x0R]; rw [Real.sq_sqrt (sub_nonneg.2 ht0R_sq)]; ring
  have hu1 : x1R ^ 2 + t1R ^ 2 = 1 := by
    dsimp [x1R]; rw [Real.sq_sqrt (sub_nonneg.2 ht1R_sq)]; ring
  have hrad0 : Real.sqrt ((max 0 (SC * SC - t0 * t0) : Int) : ℝ) = (SC : ℝ) * x0R := by
    rw [hmax0]; dsimp [x0R, t0R]
    have h1 : ((SC * SC - t0 * t0 : Int) : ℝ) = (SC : ℝ) ^ 2 * (1 - ((t0 : ℝ) / (SC : ℝ)) ^ 2) := by
      push_cast; have _ := SC_ne_zero; field_simp
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq SC_nonneg]
  have hrad1 : Real.sqrt ((max 0 (SC * SC - t1 * t1) : Int) : ℝ) = (SC : ℝ) * x1R := by
    rw [hmax1]; dsimp [x1R, t1R]
    have h1 : ((SC * SC - t1 * t1 : Int) : ℝ) = (SC : ℝ) ^ 2 * (1 - ((t1 : ℝ) / (SC : ℝ)) ^ 2) := by
      push_cast; have _ := SC_ne_zero; field_simp
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq SC_nonneg]
  set x0Lo := isqrtLo (max 0 (SC * SC - t0 * t0))
  set x0Hi := isqrtHi (max 0 (SC * SC - t0 * t0))
  set x1Lo := isqrtLo (max 0 (SC * SC - t1 * t1))
  set x1Hi := isqrtHi (max 0 (SC * SC - t1 * t1))
  have hx0Lo_le : (x0Lo : ℝ) ≤ (SC : ℝ) * x0R := by
    rw [← hrad0]; exact (isqrtLo_sound _).2 (le_max_left _ _)
  have hx0Hi_ge : (SC : ℝ) * x0R ≤ (x0Hi : ℝ) := by
    rw [← hrad0]; exact (isqrtHi_sound _).2
  have hx1Lo_le : (x1Lo : ℝ) ≤ (SC : ℝ) * x1R := by
    rw [← hrad1]; exact (isqrtLo_sound _).2 (le_max_left _ _)
  have hx1Hi_ge : (SC : ℝ) * x1R ≤ (x1Hi : ℝ) := by
    rw [← hrad1]; exact (isqrtHi_sound _).2
  set brR : ℝ := (br : ℝ) / (SC : ℝ)
  set biR : ℝ := (bi : ℝ) / (SC : ℝ)
  have hf_bound : ∀ (xE : ℝ) (xL xH tI : Int),
      (xL : ℝ) ≤ (SC : ℝ) * xE → (SC : ℝ) * xE ≤ (xH : ℝ) →
      brR * xE - biR * ((tI : ℝ) / (SC : ℝ)) ≤
        (((if 0 ≤ br then cdiv (br * xH) SC else cdiv (br * xL) SC) +
          cdiv (-bi * tI) SC : Int) : ℝ) / (SC : ℝ) := by
    intro xE xL xH tI hL hH
    have ht_term : -biR * ((tI : ℝ) / (SC : ℝ)) ≤ (cdiv (-bi * tI) SC : ℝ) / (SC : ℝ) := by
      dsimp [biR]
      rw [show -((bi : ℝ) / (SC : ℝ)) * ((tI : ℝ) / (SC : ℝ)) =
        (((-bi * tI : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ) by push_cast; ring]
      exact div_le_div_of_nonneg_right (div_le_cdiv (-bi * tI) SC_pos_int) SC_nonneg
    have hx_term : brR * xE ≤
        ((if 0 ≤ br then cdiv (br * xH) SC else cdiv (br * xL) SC : Int) : ℝ) / (SC : ℝ) := by
      by_cases hbr0 : 0 ≤ br
      · simp only [hbr0, ↓reduceIte]
        have hbrR : (0 : ℝ) ≤ (br : ℝ) := by exact_mod_cast hbr0
        have hm : (br : ℝ) * ((SC : ℝ) * xE) ≤ (br : ℝ) * (xH : ℝ) :=
          mul_le_mul_of_nonneg_left hH hbrR
        have hc := div_le_cdiv (br * xH) SC_pos_int
        rw [le_div_iff₀ SC_pos]
        calc brR * xE * (SC : ℝ) = ((br : ℝ) * ((SC : ℝ) * xE)) / (SC : ℝ) := by
              dsimp [brR]; field_simp [SC_ne_zero]
          _ ≤ ((br * xH : Int) : ℝ) / (SC : ℝ) := by
              push_cast; exact div_le_div_of_nonneg_right hm SC_nonneg
          _ ≤ (cdiv (br * xH) SC : ℝ) := hc
      · simp only [hbr0, ↓reduceIte]
        have hbrR : (br : ℝ) ≤ 0 := by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge hbr0))
        have hm : (br : ℝ) * ((SC : ℝ) * xE) ≤ (br : ℝ) * (xL : ℝ) :=
          mul_le_mul_of_nonpos_left hL hbrR
        have hc := div_le_cdiv (br * xL) SC_pos_int
        rw [le_div_iff₀ SC_pos]
        calc brR * xE * (SC : ℝ) = ((br : ℝ) * ((SC : ℝ) * xE)) / (SC : ℝ) := by
              dsimp [brR]; field_simp [SC_ne_zero]
          _ ≤ ((br * xL : Int) : ℝ) / (SC : ℝ) := by
              push_cast; exact div_le_div_of_nonneg_right hm SC_nonneg
          _ ≤ (cdiv (br * xL) SC : ℝ) := hc
    have hsum := add_le_add hx_term ht_term
    rw [← add_div, ← Int.cast_add] at hsum
    linarith
  have hf0 := hf_bound x0R x0Lo x0Hi t0 hx0Lo_le hx0Hi_ge
  have hf1 := hf_bound x1R x1Lo x1Hi t1 hx1Lo_le hx1Hi_ge
  by_cases hbr_np : br ≤ 0
  · simp only [hbr_np, ↓reduceIte]
    have hbrR_np : brR ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hbr_np) SC_nonneg
    have hconv := unit_arc_dot_le_convex (bi := biR) hbrR_np hx hx0R_nn hx1R_nn hu hu0 hu1 ht0 ht1
    rcases le_total (brR * x0R - biR * t0R) (brR * x1R - biR * t1R) with hle | hle
    · rw [max_eq_right hle] at hconv
      exact hconv.trans (hf1.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast le_max_right _ _) SC_nonneg))
    · rw [max_eq_left hle] at hconv
      exact hconv.trans (hf0.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast le_max_left _ _) SC_nonneg))
  · simp only [hbr_np, ↓reduceIte]
    have hbr_pos : 0 < br := Int.lt_of_not_ge hbr_np
    have hbrR_pos : 0 < brR := div_pos (by exact_mod_cast hbr_pos) SC_pos
    set g0Lo := br * t0 + (if 0 ≤ bi then bi * x0Lo else bi * x0Hi)
    by_cases hg0 : 0 ≤ g0Lo ∧ 0 < x0Lo
    · simp only [hg0, and_self, ↓reduceIte]
      have hx0_pos : 0 < x0R := by
        have hpos : (0 : ℝ) < (x0Lo : ℝ) := by exact_mod_cast hg0.2
        exact pos_of_mul_pos_right (lt_of_lt_of_le hpos hx0Lo_le) SC_nonneg
      have hg0R : 0 ≤ brR * t0R + biR * x0R := by
        have h1 : (0 : ℝ) ≤ (g0Lo : ℝ) := by exact_mod_cast hg0.1
        have h2 : (g0Lo : ℝ) ≤ (SC : ℝ) ^ 2 * (brR * t0R + biR * x0R) := by
          dsimp [g0Lo, brR, biR, t0R]
          by_cases hbi : 0 ≤ bi
          · simp only [hbi, ↓reduceIte]; push_cast
            have hbiR : (0 : ℝ) ≤ (bi : ℝ) := by exact_mod_cast hbi
            have hm := mul_le_mul_of_nonneg_left hx0Lo_le hbiR
            have heq : (SC : ℝ) ^ 2 * ((br : ℝ) / (SC : ℝ) * ((t0 : ℝ) / (SC : ℝ)) +
                (bi : ℝ) / (SC : ℝ) * x0R) =
                (br : ℝ) * (t0 : ℝ) + (bi : ℝ) * ((SC : ℝ) * x0R) := by
              have _ := SC_ne_zero; field_simp
            linarith
          · simp only [hbi, ↓reduceIte]; push_cast
            have hbiR : (bi : ℝ) ≤ 0 := by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge hbi))
            have hm := mul_le_mul_of_nonpos_left hx0Hi_ge hbiR
            have heq : (SC : ℝ) ^ 2 * ((br : ℝ) / (SC : ℝ) * ((t0 : ℝ) / (SC : ℝ)) +
                (bi : ℝ) / (SC : ℝ) * x0R) =
                (br : ℝ) * (t0 : ℝ) + (bi : ℝ) * ((SC : ℝ) * x0R) := by
              have _ := SC_ne_zero; field_simp
            linarith
        exact nonneg_of_mul_nonneg_right (h1.trans h2) (sq_pos_of_pos SC_pos)
      exact (unit_arc_dot_le_left hbrR_pos hx0_pos hu hu0 ht0 hg0R).trans hf0
    · simp only [hg0, ↓reduceIte]
      set g1Hi := br * t1 + (if 0 ≤ bi then bi * x1Hi else bi * x1Lo)
      by_cases hg1 : g1Hi ≤ 0 ∧ 0 < x1Lo
      · simp only [hg1, and_self, ↓reduceIte]
        have hx1_pos : 0 < x1R := by
          have hpos : (0 : ℝ) < (x1Lo : ℝ) := by exact_mod_cast hg1.2
          exact pos_of_mul_pos_right (lt_of_lt_of_le hpos hx1Lo_le) SC_nonneg
        have hg1R : brR * t1R + biR * x1R ≤ 0 := by
          have h1 : (g1Hi : ℝ) ≤ 0 := by exact_mod_cast hg1.1
          have h2 : (SC : ℝ) ^ 2 * (brR * t1R + biR * x1R) ≤ (g1Hi : ℝ) := by
            dsimp [g1Hi, brR, biR, t1R]
            by_cases hbi : 0 ≤ bi
            · simp only [hbi, ↓reduceIte]; push_cast
              have hbiR : (0 : ℝ) ≤ (bi : ℝ) := by exact_mod_cast hbi
              have hm := mul_le_mul_of_nonneg_left hx1Hi_ge hbiR
              have heq : (SC : ℝ) ^ 2 * ((br : ℝ) / (SC : ℝ) * ((t1 : ℝ) / (SC : ℝ)) +
                  (bi : ℝ) / (SC : ℝ) * x1R) =
                  (br : ℝ) * (t1 : ℝ) + (bi : ℝ) * ((SC : ℝ) * x1R) := by
                have _ := SC_ne_zero; field_simp
              linarith
            · simp only [hbi, ↓reduceIte]; push_cast
              have hbiR : (bi : ℝ) ≤ 0 := by exact_mod_cast (Int.le_of_lt (Int.lt_of_not_ge hbi))
              have hm := mul_le_mul_of_nonpos_left hx1Lo_le hbiR
              have heq : (SC : ℝ) ^ 2 * ((br : ℝ) / (SC : ℝ) * ((t1 : ℝ) / (SC : ℝ)) +
                  (bi : ℝ) / (SC : ℝ) * x1R) =
                  (br : ℝ) * (t1 : ℝ) + (bi : ℝ) * ((SC : ℝ) * x1R) := by
                have _ := SC_ne_zero; field_simp
              linarith
          exact nonpos_of_mul_nonpos_right (h2.trans h1) (sq_pos_of_pos SC_pos)
        exact (unit_arc_dot_le_right hbrR_pos hx1_pos hu hu1 ht1 hg1R).trans hf1
      · simp only [hg1, ↓reduceIte]
        have hhyp := unit_arc_dot_le_hypot (br := brR) (bi := biR) hu
        have hsc : Real.sqrt (brR ^ 2 + biR ^ 2) =
            Real.sqrt ((br * br + bi * bi : Int) : ℝ) / (SC : ℝ) := by
          dsimp [brR, biR]
          have h1 : ((br : ℝ) / (SC : ℝ)) ^ 2 + ((bi : ℝ) / (SC : ℝ)) ^ 2 =
              ((br * br + bi * bi : Int) : ℝ) / ((SC : ℝ) ^ 2) := by
            push_cast; field_simp [SC_ne_zero]
          rw [h1, Real.sqrt_div (by push_cast; nlinarith), Real.sqrt_sq SC_nonneg]
        rw [hsc] at hhyp
        exact hhyp.trans (div_le_div_of_nonneg_right (isqrtHi_sound _).2 SC_nonneg)

theorem arcDotHi_sound {ByRe ByIm tIv : Iv} {B y : ℂ}
    (hRe : inIv ByRe B.re) (hIm : inIv ByIm B.im) (ht : inIv tIv y.im)
    (hy_re : 0 ≤ y.re) (hy_unit : y.re ^ 2 + y.im ^ 2 = 1) :
    (B * y).re ≤ (arcDotHi ByRe ByIm tIv : ℝ) / (SC : ℝ) := by
  rw [Complex.mul_re]
  unfold arcDotHi
  set tLo := max (-SC) tIv.lo
  set tHi := min SC tIv.hi
  have ht_ge_m1 : -1 ≤ y.im := by
    by_contra hlt; push Not at hlt
    have : 1 < y.im ^ 2 := by nlinarith
    nlinarith [sq_nonneg y.re]
  have ht_le_1 : y.im ≤ 1 := by
    by_contra hgt; push Not at hgt
    have : 1 < y.im ^ 2 := by nlinarith
    nlinarith [sq_nonneg y.re]
  have htLo_min : -SC ≤ tLo := le_max_left _ _
  have htHi_max : tHi ≤ SC := min_le_left _ _
  have htLo_le : (tLo : ℝ) / (SC : ℝ) ≤ y.im := by
    dsimp [tLo]; rw [div_le_iff₀ SC_pos]; push_cast
    exact max_le (by nlinarith [SC_pos]) ((div_le_iff₀ SC_pos).1 ht.1)
  have htHi_ge : y.im ≤ (tHi : ℝ) / (SC : ℝ) := by
    dsimp [tHi]; rw [le_div_iff₀ SC_pos]; push_cast
    exact le_min (by nlinarith [SC_pos]) ((le_div_iff₀ SC_pos).1 ht.2)
  have hbr_mul : B.re * y.re ≤ ((ByRe.hi : ℝ) / (SC : ℝ)) * y.re :=
    mul_le_mul_of_nonneg_right hRe.2 hy_re
  by_cases hhi0 : tHi ≤ 0
  · simp only [hhi0, ↓reduceIte]
    have hy_np : y.im ≤ 0 :=
      htHi_ge.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hhi0) SC_nonneg)
    by_cases hlo0 : tLo < 0
    · simp only [hlo0, ↓reduceIte]
      have hstep : B.re * y.re - B.im * y.im ≤
          ((ByRe.hi : ℝ) / (SC : ℝ)) * y.re - ((ByIm.hi : ℝ) / (SC : ℝ)) * y.im := by
        nlinarith [hIm.2]
      exact hstep.trans (arcOneSideHi_sound ByRe.hi tLo tHi ByIm.hi hy_re hy_unit
        htLo_min htHi_max htLo_le htHi_ge)
    · simp only [hlo0, ↓reduceIte]
      have htLo_nn : 0 ≤ tLo := by omega
      have hy_nn : 0 ≤ y.im :=
        (div_nonneg (by exact_mod_cast htLo_nn) SC_nonneg).trans htLo_le
      have hy_im0 : y.im = 0 := le_antisymm hy_np hy_nn
      have hy_re1 : y.re ≤ 1 := by
        by_contra hgt; push Not at hgt
        nlinarith [hy_unit]
      rw [hy_im0, mul_zero, sub_zero]
      by_cases hbr_nn : (0 : ℝ) ≤ (ByRe.hi : ℝ) / (SC : ℝ)
      · nlinarith
      · have hy_re_eq1 : y.re = 1 := by
          rw [hy_im0] at hy_unit
          nlinarith
        rw [hy_re_eq1, mul_one]; exact hRe.2
  · simp only [hhi0, ↓reduceIte]
    by_cases hlo0 : tLo < 0
    · simp only [hlo0, ↓reduceIte]
      push_cast
      by_cases hy0 : y.im ≤ 0
      · have hy0R : y.im ≤ ((0 : Int) : ℝ) / (SC : ℝ) := by simpa using hy0
        have hstep : B.re * y.re - B.im * y.im ≤
            ((ByRe.hi : ℝ) / (SC : ℝ)) * y.re - ((ByIm.hi : ℝ) / (SC : ℝ)) * y.im := by
          nlinarith [hIm.2]
        exact (hstep.trans (arcOneSideHi_sound ByRe.hi tLo 0 ByIm.hi hy_re hy_unit
          htLo_min SC_pos_int.le htLo_le hy0R)).trans
          (div_le_div_of_nonneg_right (le_max_left _ _) SC_nonneg)
      · have hy0_nn : 0 ≤ y.im := le_of_not_ge hy0
        have hy0R : ((0 : Int) : ℝ) / (SC : ℝ) ≤ y.im := by simpa using hy0_nn
        have hstep : B.re * y.re - B.im * y.im ≤
            ((ByRe.hi : ℝ) / (SC : ℝ)) * y.re - ((ByIm.lo : ℝ) / (SC : ℝ)) * y.im := by
          nlinarith [hIm.1]
        exact (hstep.trans (arcOneSideHi_sound ByRe.hi 0 tHi ByIm.lo hy_re hy_unit
          (by linarith [SC_pos_int]) htHi_max hy0R htHi_ge)).trans
          (div_le_div_of_nonneg_right (le_max_right _ _) SC_nonneg)
    · simp only [hlo0, ↓reduceIte]
      have htLo_nn : 0 ≤ tLo := by omega
      have hy_nn : 0 ≤ y.im :=
        (div_nonneg (by exact_mod_cast htLo_nn) SC_nonneg).trans htLo_le
      have hstep : B.re * y.re - B.im * y.im ≤
          ((ByRe.hi : ℝ) / (SC : ℝ)) * y.re - ((ByIm.lo : ℝ) / (SC : ℝ)) * y.im := by
        nlinarith [hIm.1]
      exact hstep.trans (arcOneSideHi_sound ByRe.hi tLo tHi ByIm.lo hy_re hy_unit
        htLo_min htHi_max htLo_le htHi_ge)

/-! ### Interval Clamping and `mkEvalCtx` Constant Soundness -/

theorem Iv.clamp_sound {a : Iv} {lo0 hi0 : Int} {x : ℝ}
    (hx : inIv a x) (hlo : (lo0 : ℝ) / (SC : ℝ) ≤ x) (hhi : x ≤ (hi0 : ℝ) / (SC : ℝ)) :
    max a.lo lo0 ≤ min a.hi hi0 ∧ inIv ⟨max a.lo lo0, min a.hi hi0⟩ x := by
  have h1 : ((max a.lo lo0 : Int) : ℝ) / (SC : ℝ) ≤ x := by
    rw [div_le_iff₀ SC_pos]; push_cast
    exact max_le ((div_le_iff₀ SC_pos).1 hx.1) ((div_le_iff₀ SC_pos).1 hlo)
  have h2 : x ≤ ((min a.hi hi0 : Int) : ℝ) / (SC : ℝ) := by
    rw [le_div_iff₀ SC_pos]; push_cast
    exact le_min ((le_div_iff₀ SC_pos).1 hx.2) ((le_div_iff₀ SC_pos).1 hhi)
  have hle : ((max a.lo lo0 : Int) : ℝ) / (SC : ℝ) ≤ ((min a.hi hi0 : Int) : ℝ) / (SC : ℝ) :=
    h1.trans h2
  rw [div_le_div_iff_of_pos_right SC_pos] at hle
  exact ⟨by exact_mod_cast hle, ⟨h1, h2⟩⟩

/-! ### `mkEvalCtx` Ground Constant Soundness -/

theorem ctx_qIv_sound : inIv mkEvalCtx.qIv qVal := by
  change inIv (Iv.const 101 200) (101 / 200 : ℝ)
  simpa using Iv.const_sound 101 (by decide : (0 : Int) < 200)

theorem ctx_q2Iv_sound : inIv mkEvalCtx.q2Iv (qVal ^ 2) := by
  have h : (qVal ^ 2 : ℝ) = ((101 * 101 : Int) : ℝ) / ((200 * 200 : Int) : ℝ) := by
    unfold qVal; norm_num
  rw [h]; exact Iv.const_sound (101 * 101) (by decide)

theorem ctx_omqIv_sound : inIv mkEvalCtx.omqIv (1 - qVal) := by
  have h : (1 - qVal : ℝ) = ((99 : Int) : ℝ) / ((200 : Int) : ℝ) := by
    unfold qVal; norm_num
  rw [h]; exact Iv.const_sound 99 (by decide)

theorem ctx_rIv_sound : inIv mkEvalCtx.rIv rVal := by
  change inIv (Iv.const 139 200) (139 / 200 : ℝ)
  simpa using Iv.const_sound 139 (by decide : (0 : Int) < 200)

theorem ctx_rIv_lo_pos : 0 < mkEvalCtx.rIv.lo := by decide

theorem ctx_r2Iv_sound : inIv mkEvalCtx.r2Iv (rVal ^ 2) := by
  have h : (rVal ^ 2 : ℝ) = ((139 * 139 : Int) : ℝ) / ((200 * 200 : Int) : ℝ) := by
    unfold rVal; norm_num
  rw [h]; exact Iv.const_sound (139 * 139) (by decide)

theorem ctx_omrIv_sound : inIv mkEvalCtx.omrIv (1 - rVal) := by
  have h : (1 - rVal : ℝ) = ((61 : Int) : ℝ) / ((200 : Int) : ℝ) := by
    unfold rVal; norm_num
  rw [h]; exact Iv.const_sound 61 (by decide)

theorem ctx_omrIv_lo_pos : 0 < mkEvalCtx.omrIv.lo := by decide

theorem ctx_omr2Iv_sound : inIv mkEvalCtx.omr2Iv (1 - rVal ^ 2) := by
  have h : (1 - rVal ^ 2 : ℝ) = ((200 * 200 - 139 * 139 : Int) : ℝ) / ((200 * 200 : Int) : ℝ) := by
    unfold rVal; norm_num
  rw [h]; exact Iv.const_sound (200 * 200 - 139 * 139) (by decide)

theorem ctx_rPlusInvr_sound : inIv mkEvalCtx.rPlusInvr (rVal + 1 / rVal) := by
  have h : (rVal + 1 / rVal : ℝ) =
      ((139 * 139 + 200 * 200 : Int) : ℝ) / ((139 * 200 : Int) : ℝ) := by
    unfold rVal; norm_num
  rw [h]; exact Iv.const_sound (139 * 139 + 200 * 200) (by decide)

theorem ctx_rPlusInvr_lo_pos : 0 < mkEvalCtx.rPlusInvr.lo := by decide

theorem ctx_invRIv_sound : inIv mkEvalCtx.invRIv (1 / rVal) := by
  have h : (1 / rVal : ℝ) = ((200 : Int) : ℝ) / ((139 : Int) : ℝ) := by
    unfold rVal; norm_num
  rw [h]; exact Iv.const_sound 200 (by decide)

theorem ctx_xiIv_sound : inIv mkEvalCtx.xiIv xiVal := by
  have h : (xiVal : ℝ) =
      ((101 * 101 * (200 * 200 * (200 * 200)) -
        200 * 200 * (139 * 139) * (200 * 200 - 139 * 139) : Int) : ℝ) /
      ((2 * (200 * 200) * (139 * 139) * (200 * 200) : Int) : ℝ) := by
    unfold xiVal qVal rVal; norm_num
  rw [h]; exact Iv.const_sound _ (by decide)

theorem ctx_kapIv_sound : inIv mkEvalCtx.kapIv kapVal := by
  have h : (kapVal : ℝ) =
      ((101 * 101 * 200 * (200 + 139) : Int) : ℝ) / ((200 * 200 * (139 * 139) : Int) : ℝ) := by
    unfold kapVal qVal rVal; norm_num
  rw [h]; exact Iv.const_sound _ (by decide)

theorem ctx_cIv_sound : inIv mkEvalCtx.cIv cVal := by
  change inIv (Iv.const 193 200) (193 / 200 : ℝ)
  simpa using Iv.const_sound 193 (by decide : (0 : Int) < 200)

theorem ctx_cIv_lo_pos : 0 < mkEvalCtx.cIv.lo := by decide

theorem ctx_tMaxIv_sound : inIv mkEvalCtx.tMaxIv tMaxVal := by
  change inIv (Iv.const 1839 250000) (1839 / 250000 : ℝ)
  simpa using Iv.const_sound 1839 (by decide : (0 : Int) < 250000)

/-! ### `ODataValid` Invariant and Inner Evaluator Soundness -/

/-- Soundness invariant connecting an `OData` record produced by `evalOuter` to an `EscapeData`. -/
structure ODataValid {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E : EscapeData hn z) (odata : OData) : Prop where
  hs : inIv odata.sIv E.s
  hrs : inIv odata.rsIv (rVal * E.s)
  hp : inIv odata.pIv E.P
  hsqrtP : inIv odata.sqrtPIv (Real.sqrt E.P)
  homr2S : inIv odata.omr2S ((1 - rVal ^ 2) * E.s)
  hrBig : inIv odata.rBigIv E.R
  hrBig_pos : 0 < odata.rBigIv.lo
  hhRoot : (odata.hRootLo : ℝ) / (SC : ℝ) ≤ E.h
  hhRoot_pos : 0 < odata.hRootLo
  hhRoot_le : odata.hRootLo ≤ SC
  hrhsY : qVal + (1 - qVal) * E.R / (E.k : ℝ) ≤ (odata.rhsYHi : ℝ) / (SC : ℝ)
  hm2 : E.m2 ≤ (odata.m2Hi : ℝ) / (SC : ℝ)
  hvSq : (odata.vSqLo : ℝ) / (SC : ℝ) ≤ E.v ^ 2
  hvSq_nn : 0 ≤ odata.vSqLo
  hrgRatio : rVal / E.gamM ≤ (odata.rgRatioHi : ℝ) / (SC : ℝ)
  hrgRatio_nn : 0 ≤ odata.rgRatioHi
  hepsVm : E.s / ((E.k : ℝ) * E.v) ≤ (odata.epsVmHi : ℝ) / (SC : ℝ)
  hepsVm_nn : 0 ≤ odata.epsVmHi
  hrv : (odata.rvLo : ℝ) / (SC : ℝ) ≤ rVal * E.v
  hrv_pos : 0 < odata.rvLo
  hl : ((rVal * E.s + Real.sqrt E.P) / (E.k : ℝ)) / E.v ≤ (odata.lHi : ℝ) / (SC : ℝ)
  hl_nn : 0 ≤ odata.lHi
  hk1s : Real.sqrt (max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v) / E.gamM ≤
    (odata.k1sHi : ℝ) / (SC : ℝ)
  hb1uBase : qVal * (rVal / (E.k : ℝ) + E.L1) / (rVal * E.v) ≤ (odata.b1uBaseHi : ℝ) / (SC : ℝ)
  hb1sBase : (E.s / ((E.k : ℝ) * E.v)) * qVal ≤ (odata.b1sBaseHi : ℝ) / (SC : ℝ)
  hr2SD : inIv odata.r2SD ((rVal / E.gam) * E.R)
  hr2VD : inIv odata.r2VD (rVal / E.gam)

/-- Shared outer-arc `Re y` and `Im y` bounds extracted from `ODataValid` and `inIv hIv E.h`. -/
theorem inner_rey_bounds {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    {E : EscapeData hn z} {odata : OData} {hIv : Iv}
    (hod : ODataValid E odata) (hhIv : inIv hIv E.h) (hhIv_pos : 0 < hIv.lo)
    (hnum_pos : 0 < 4 * (Iv.sq hIv).lo + (Iv.sq odata.rBigIv).lo -
      cdiv (odata.rhsYHi * odata.rhsYHi) SC) :
    let hSqLo := (Iv.sq hIv).lo
    let rSqLo := (Iv.sq odata.rBigIv).lo
    let numReyLo := 4 * hSqLo + rSqLo - cdiv (odata.rhsYHi * odata.rhsYHi) SC
    let denReyHi := 4 * (Iv.mul hIv odata.rBigIv).hi
    let reyMinLo := fdiv (numReyLo * SC) denReyHi
    0 < E.yUnit.re ∧ 0 < denReyHi ∧ 0 ≤ reyMinLo ∧ (reyMinLo : ℝ) / (SC : ℝ) ≤ E.yUnit.re := by
  set hSqLo := (Iv.sq hIv).lo
  set rSqLo := (Iv.sq odata.rBigIv).lo
  set numReyLo := 4 * hSqLo + rSqLo - cdiv (odata.rhsYHi * odata.rhsYHi) SC
  set denReyHi := 4 * (Iv.mul hIv odata.rBigIv).hi
  set reyMinLo := fdiv (numReyLo * SC) denReyHi
  have hhR_pos : 0 < E.h := lt_of_lt_of_le (div_pos (by exact_mod_cast hhIv_pos) SC_pos) hhIv.1
  have hRR_pos : 0 < E.R := lt_of_lt_of_le (div_pos (by exact_mod_cast hod.hrBig_pos) SC_pos) hod.hrBig.1
  have hmul_hR : inIv (Iv.mul hIv odata.rBigIv) (E.h * E.R) := Iv.mul_sound hhIv hod.hrBig
  have hmul_hi_pos : 0 < (Iv.mul hIv odata.rBigIv).hi := by
    have h1 : 0 < (E.h * E.R) * (SC : ℝ) := mul_pos (mul_pos hhR_pos hRR_pos) SC_pos
    have h2 := (le_div_iff₀ SC_pos).1 hmul_hR.2
    have h3 : (0 : ℝ) < ((Iv.mul hIv odata.rBigIv).hi : ℝ) := lt_of_lt_of_le h1 h2
    exact_mod_cast h3
  have hden_pos : 0 < denReyHi := by dsimp [denReyHi]; omega
  have hrey_nn : 0 ≤ reyMinLo := by
    dsimp [reyMinLo]; unfold fdiv
    exact Int.ediv_nonneg (mul_nonneg hnum_pos.le SC_pos_int.le) hden_pos.le
  have hhSq_le : (hSqLo : ℝ) / (SC : ℝ) ≤ E.h ^ 2 := (Iv.sq_sound hhIv).1
  have hrSq_le : (rSqLo : ℝ) / (SC : ℝ) ≤ E.R ^ 2 := (Iv.sq_sound hod.hrBig).1
  have hrhs_nn : 0 ≤ qVal + (1 - qVal) * E.R / (E.k : ℝ) := by
    have : 0 ≤ 1 - qVal := by unfold qVal; norm_num
    positivity [qVal_pos, hRR_pos, E.kR_pos]
  have hrhs_sq : (qVal + (1 - qVal) * E.R / (E.k : ℝ)) ^ 2 ≤
      (cdiv (odata.rhsYHi * odata.rhsYHi) SC : ℝ) / (SC : ℝ) := by
    have h1 : (qVal + (1 - qVal) * E.R / (E.k : ℝ)) ^ 2 ≤
        ((odata.rhsYHi : ℝ) / (SC : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hrhs_nn hod.hrhsY 2
    have h2 : ((odata.rhsYHi : ℝ) / (SC : ℝ)) ^ 2 =
        (((odata.rhsYHi * odata.rhsYHi : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ) := by
      push_cast; have _ := SC_ne_zero; field_simp
    have h3 := div_le_div_of_nonneg_right
      (div_le_cdiv (odata.rhsYHi * odata.rhsYHi) SC_pos_int) SC_nonneg
    linarith
  have hnum_le : (numReyLo : ℝ) / (SC : ℝ) ≤ 4 * E.h * E.R * E.yUnit.re := by
    have h4 := E.four_h_R_re_yUnit_ge
    have hexp : (numReyLo : ℝ) / (SC : ℝ) =
        4 * ((hSqLo : ℝ) / (SC : ℝ)) + (rSqLo : ℝ) / (SC : ℝ) -
          (cdiv (odata.rhsYHi * odata.rhsYHi) SC : ℝ) / (SC : ℝ) := by
      dsimp [numReyLo]; push_cast; ring
    linarith
  have hyRe_pos : 0 < E.yUnit.re := by
    have hpos : 0 < (numReyLo : ℝ) / (SC : ℝ) := div_pos (by exact_mod_cast hnum_pos) SC_pos
    have hprod_pos : 0 < (4 * E.h * E.R) * E.yUnit.re := lt_of_lt_of_le hpos hnum_le
    exact pos_of_mul_pos_right hprod_pos (by positivity)
  have hden_ge : 4 * E.h * E.R ≤ (denReyHi : ℝ) / (SC : ℝ) := by
    dsimp [denReyHi]; push_cast
    rw [mul_div_assoc]
    have := hmul_hR.2; linarith
  have hrey_le : (reyMinLo : ℝ) / (SC : ℝ) ≤ E.yUnit.re := by
    rw [div_le_iff₀ SC_pos]
    have hf := fdiv_le_div (numReyLo * SC) hden_pos
    push_cast at hf
    refine hf.trans ?_
    rw [div_le_iff₀ (by exact_mod_cast hden_pos : (0 : ℝ) < (denReyHi : ℝ))]
    have hden_mul : 4 * E.h * E.R * (SC : ℝ) ≤ (denReyHi : ℝ) := (le_div_iff₀ SC_pos).1 hden_ge
    have hnum_mul : (numReyLo : ℝ) ≤ 4 * E.h * E.R * E.yUnit.re * (SC : ℝ) :=
      (div_le_iff₀ SC_pos).1 hnum_le
    calc (numReyLo : ℝ) * (SC : ℝ)
        ≤ (4 * E.h * E.R * E.yUnit.re * (SC : ℝ)) * (SC : ℝ) :=
          mul_le_mul_of_nonneg_right hnum_mul SC_nonneg
      _ = (E.yUnit.re * (SC : ℝ)) * (4 * E.h * E.R * (SC : ℝ)) := by ring
      _ ≤ (E.yUnit.re * (SC : ℝ)) * (denReyHi : ℝ) :=
          mul_le_mul_of_nonneg_left hden_mul (mul_pos hyRe_pos SC_pos).le
  exact ⟨hyRe_pos, hden_pos, hrey_nn, hrey_le⟩

theorem yUnit_im_in_yimMaxHi {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E : EscapeData hn z) {reyMinLo : Int}
    (hrey_nn : 0 ≤ reyMinLo) (hrey_le : (reyMinLo : ℝ) / (SC : ℝ) ≤ E.yUnit.re) :
    let yimMaxHi := isqrtHi (max 0 (SC - fdiv (reyMinLo * reyMinLo) SC) * SC)
    ((-yimMaxHi : Int) : ℝ) / (SC : ℝ) ≤ E.yUnit.im ∧
      E.yUnit.im ≤ (yimMaxHi : ℝ) / (SC : ℝ) := by
  set yimMaxHi := isqrtHi (max 0 (SC - fdiv (reyMinLo * reyMinLo) SC) * SC)
  have hreyR_nn : 0 ≤ (reyMinLo : ℝ) / (SC : ℝ) :=
    div_nonneg (by exact_mod_cast hrey_nn) SC_nonneg
  have hsq_le : ((reyMinLo : ℝ) / (SC : ℝ)) ^ 2 ≤ E.yUnit.re ^ 2 :=
    pow_le_pow_left₀ hreyR_nn hrey_le 2
  have hfdiv_le : (fdiv (reyMinLo * reyMinLo) SC : ℝ) / (SC : ℝ) ≤
      ((reyMinLo : ℝ) / (SC : ℝ)) ^ 2 := by
    have h1 := div_le_div_of_nonneg_right
      (fdiv_le_div (reyMinLo * reyMinLo) SC_pos_int) SC_nonneg
    have h2 : (((reyMinLo * reyMinLo : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ) =
        ((reyMinLo : ℝ) / (SC : ℝ)) ^ 2 := by
      push_cast; have _ := SC_ne_zero; field_simp
    rwa [h2] at h1
  have him_sq : E.yUnit.im ^ 2 ≤
      ((max 0 (SC - fdiv (reyMinLo * reyMinLo) SC) : Int) : ℝ) / (SC : ℝ) := by
    have hu := E.yUnit_re_sq_add_im_sq
    have h1 : E.yUnit.im ^ 2 ≤ 1 - (fdiv (reyMinLo * reyMinLo) SC : ℝ) / (SC : ℝ) := by
      linarith
    have h2 : 1 - (fdiv (reyMinLo * reyMinLo) SC : ℝ) / (SC : ℝ) =
        ((SC - fdiv (reyMinLo * reyMinLo) SC : Int) : ℝ) / (SC : ℝ) := by
      push_cast; have _ := SC_ne_zero; field_simp
    have h3 : ((SC - fdiv (reyMinLo * reyMinLo) SC : Int) : ℝ) / (SC : ℝ) ≤
        ((max 0 (SC - fdiv (reyMinLo * reyMinLo) SC) : Int) : ℝ) / (SC : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) SC_nonneg
    exact h1.trans (h2.le.trans h3)
  have habs_mul : |E.yUnit.im| * (SC : ℝ) ≤ (yimMaxHi : ℝ) := by
    have hprod : (|E.yUnit.im| * (SC : ℝ)) ^ 2 ≤
        ((max 0 (SC - fdiv (reyMinLo * reyMinLo) SC) * SC : Int) : ℝ) := by
      rw [mul_pow, sq_abs, Int.cast_mul]
      have hm := (le_div_iff₀ SC_pos).1 him_sq
      nlinarith [SC_pos]
    exact (Real.le_sqrt_of_sq_le hprod).trans (isqrtHi_sound _).2
  have habs : |E.yUnit.im| ≤ (yimMaxHi : ℝ) / (SC : ℝ) :=
    (le_div_iff₀ SC_pos).2 habs_mul
  obtain ⟨hl, hr⟩ := abs_le.1 habs
  push_cast
  rw [neg_div]
  exact ⟨hl, hr⟩

theorem evalInnerYEmpty_sound {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    {E : EscapeData hn z} {odata : OData} {hRawIv yRawIv : Iv}
    (hod : ODataValid E odata) (hhRaw : inIv hRawIv E.h) (hyRaw : inIv yRawIv E.yUnit.im)
    (hok : evalInnerYEmpty odata hRawIv yRawIv = true) :
    False := by
  have hh_le_SC : E.h ≤ (SC : ℝ) / (SC : ℝ) := by
    rw [div_self SC_ne_zero]; exact E.h_bounds.2.1
  obtain ⟨hh_le, hhIv⟩ := Iv.clamp_sound hhRaw hod.hhRoot hh_le_SC
  unfold evalInnerYEmpty at hok
  dsimp only at hok
  split_ifs at hok with hh_emp hnum_np hrey_gt
  · omega
  · have hIv_pos : 0 < (⟨max hRawIv.lo odata.hRootLo, min hRawIv.hi SC⟩ : Iv).lo :=
      lt_of_lt_of_le hod.hhRoot_pos (le_max_right _ _)
    obtain ⟨_, _, _, hrey_le⟩ := inner_rey_bounds hod hhIv hIv_pos (Int.lt_of_not_ge hnum_np)
    have h1 : (SC : ℝ) < ((fdiv ((4 * (Iv.sq ⟨max hRawIv.lo odata.hRootLo, min hRawIv.hi SC⟩).lo +
        (Iv.sq odata.rBigIv).lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC) * SC)
        (4 * (Iv.mul ⟨max hRawIv.lo odata.hRootLo, min hRawIv.hi SC⟩ odata.rBigIv).hi)) : ℝ) := by
      exact_mod_cast hrey_gt
    have h2 := (div_lt_div_iff_of_pos_right SC_pos).2 h1
    rw [div_self SC_ne_zero] at h2
    have hgt1 : (1 : ℝ) < E.yUnit.re := lt_of_lt_of_le h2 hrey_le
    have hu := E.yUnit_re_sq_add_im_sq
    nlinarith [sq_nonneg E.yUnit.im]
  · have hIv_pos : 0 < (⟨max hRawIv.lo odata.hRootLo, min hRawIv.hi SC⟩ : Iv).lo :=
      lt_of_lt_of_le hod.hhRoot_pos (le_max_right _ _)
    obtain ⟨_, _, hrey_nn, hrey_le⟩ := inner_rey_bounds hod hhIv hIv_pos (Int.lt_of_not_ge hnum_np)
    obtain ⟨hy_lo, hy_hi⟩ := yUnit_im_in_yimMaxHi E hrey_nn hrey_le
    obtain ⟨hy_le, _⟩ := Iv.clamp_sound hyRaw hy_lo hy_hi
    have hy_gt := of_decide_eq_true hok
    omega

/-! ### Complex Integer Witness Helpers and `evalInnerCs3` / `checkInnerFuel` Soundness -/

def mkIntC (wr wi : Int) : ℂ := ⟨(wr : ℝ), (wi : ℝ)⟩

theorem star_mkIntC_re (wr wi : Int) : (star (mkIntC wr wi)).re = (wr : ℝ) := by
  simp [mkIntC]

theorem star_mkIntC_im (wr wi : Int) : (star (mkIntC wr wi)).im = ((-wi : Int) : ℝ) := by
  simp [mkIntC]

theorem norm_mkIntC_le (wr wi : Int) :
    ‖mkIntC wr wi‖ ≤ (isqrtHi (wr * wr + wi * wi) : ℝ) := by
  have hsq : ‖mkIntC wr wi‖ ^ 2 = ((wr * wr + wi * wi : Int) : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    simp only [mkIntC, Complex.normSq_apply]
    push_cast; ring
  calc ‖mkIntC wr wi‖ = Real.sqrt (‖mkIntC wr wi‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt ((wr * wr + wi * wi : Int) : ℝ) := by rw [hsq]
    _ ≤ (isqrtHi (wr * wr + wi * wi) : ℝ) := (isqrtHi_sound _).2

theorem norm_sq_add3_mkIntC (w1r w1i w2r w2i w3r w3i : Int) :
    ‖mkIntC w1r w1i + mkIntC w2r w2i + mkIntC w3r w3i‖ ^ 2 =
      (((w1r + w2r + w3r) * (w1r + w2r + w3r) +
        (w1i + w2i + w3i) * (w1i + w2i + w3i) : Int) : ℝ) := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [mkIntC, Complex.normSq_apply, Complex.add_re, Complex.add_im]
  push_cast; ring

private theorem cs3_int_contradiction {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E : EscapeData hn z)
    (hhR_pos : 0 < E.h)
    (w1r w1i w2r w2i w3r w3i : Int)
    (b1sHi b2Hi b1uHi k1sHi k2Hi qHi lhsLo : Int)
    (hqHi : qVal ≤ (qHi : ℝ) / (SC : ℝ))
    (hB1s_le : (rVal / E.gamM) *
        (Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
          max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) / (rVal * E.v)) +
        (E.s / ((E.k : ℝ) * E.v)) * qVal ≤ (b1sHi : ℝ) / (SC : ℝ))
    (hB2_le : ((rVal * E.s + Real.sqrt E.P) / (E.k : ℝ)) / (E.v * E.h) ≤
        (b2Hi : ℝ) / (SC : ℝ))
    (hB1u_le : Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
          max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) / (rVal * E.v) +
        qVal * (rVal / (E.k : ℝ) + E.L1) / (rVal * E.v) ≤ (b1uHi : ℝ) / (SC : ℝ))
    (hk1s_le : Real.sqrt (max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v) / E.gamM ≤
        (k1sHi : ℝ) / (SC : ℝ))
    (hK2_le : Real.sqrt (1 - E.h ^ 2) / E.h ≤ (k2Hi : ℝ) / (SC : ℝ))
    (hlhs_le : (lhsLo : ℝ) / (SC : ℝ) ≤
        (((rVal / E.gamM : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)) *
            star (mkIntC w1r w1i) +
          ((2 : ℂ) - ((E.R / E.h : ℝ) : ℂ) * E.yUnit) * star (mkIntC w2r w2i) +
          (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)) * star (mkIntC w3r w3i)).re)
    (hgt : isqrtHi (w1r * w1r + w1i * w1i) * b1sHi +
        isqrtHi (w2r * w2r + w2i * w2i) * b2Hi +
        isqrtHi (w3r * w3r + w3i * w3i) * b1uHi +
        cdiv (qHi * isqrtHi (((w1r + w2r + w3r) * (w1r + w2r + w3r) +
            (w1i + w2i + w3i) * (w1i + w2i + w3i)) * (SC * SC) +
          (isqrtHi (w1r * w1r + w1i * w1i) * k1sHi +
            isqrtHi (w2r * w2r + w2i * w2i) * k2Hi) *
          (isqrtHi (w1r * w1r + w1i * w1i) * k1sHi +
            isqrtHi (w2r * w2r + w2i * w2i) * k2Hi))) SC < lhsLo) :
    False := by
  let w1 := mkIntC w1r w1i
  let w2 := mkIntC w2r w2i
  let w3 := mkIntC w3r w3i
  let T2uReal : ℝ := Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
    max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) / (rVal * E.v)
  have hcs3 := cs3_projection_le (w1 := w1) (w2 := w2) (w3 := w3)
    qVal_pos.le E.norm_mMean_le E.disk1s_bound E.disk2_bound E.disk1u_bound
  let n1Hi := isqrtHi (w1r * w1r + w1i * w1i)
  let n2Hi := isqrtHi (w2r * w2r + w2i * w2i)
  let n3Hi := isqrtHi (w3r * w3r + w3i * w3i)
  have hn1 : ‖w1‖ ≤ (n1Hi : ℝ) := norm_mkIntC_le w1r w1i
  have hn2 : ‖w2‖ ≤ (n2Hi : ℝ) := norm_mkIntC_le w2r w2i
  have hn3 : ‖w3‖ ≤ (n3Hi : ℝ) := norm_mkIntC_le w3r w3i
  have hn1_nn : (0 : ℝ) ≤ (n1Hi : ℝ) := by exact_mod_cast (isqrtHi_sound _).1
  have hn2_nn : (0 : ℝ) ≤ (n2Hi : ℝ) := by exact_mod_cast (isqrtHi_sound _).1
  have hn3_nn : (0 : ℝ) ≤ (n3Hi : ℝ) := by exact_mod_cast (isqrtHi_sound _).1
  have hT2u_nn : 0 ≤ T2uReal := div_nonneg (Real.sqrt_nonneg _) (mul_pos rVal_pos E.v_pos).le
  have hterm1 : ‖w1‖ * ((rVal / E.gamM) * T2uReal + (E.s / ((E.k : ℝ) * E.v)) * qVal) ≤
      ((n1Hi : ℝ) * (b1sHi : ℝ)) / (SC : ℝ) := by
    have hB_nn : 0 ≤ (rVal / E.gamM) * T2uReal + (E.s / ((E.k : ℝ) * E.v)) * qVal :=
      add_nonneg (mul_nonneg (div_nonneg rVal_pos.le E.gamM_pos.le) hT2u_nn)
        (mul_nonneg (div_nonneg E.s_pos.le (mul_pos E.kR_pos E.v_pos).le) qVal_pos.le)
    have h1 := mul_le_mul hn1 hB1s_le hB_nn hn1_nn
    have hrew : (n1Hi : ℝ) * ((b1sHi : ℝ) / (SC : ℝ)) = ((n1Hi : ℝ) * (b1sHi : ℝ)) / (SC : ℝ) := by
      ring
    exact h1.trans_eq hrew
  have hterm2 : ‖w2‖ * (((rVal * E.s + Real.sqrt E.P) / (E.k : ℝ)) / (E.v * E.h)) ≤
      ((n2Hi : ℝ) * (b2Hi : ℝ)) / (SC : ℝ) := by
    have hB_nn : 0 ≤ ((rVal * E.s + Real.sqrt E.P) / (E.k : ℝ)) / (E.v * E.h) :=
      div_nonneg (div_nonneg (add_nonneg (mul_nonneg rVal_pos.le E.s_pos.le)
        (Real.sqrt_nonneg _)) E.kR_pos.le) (mul_pos E.v_pos hhR_pos).le
    have h1 := mul_le_mul hn2 hB2_le hB_nn hn2_nn
    have hrew : (n2Hi : ℝ) * ((b2Hi : ℝ) / (SC : ℝ)) = ((n2Hi : ℝ) * (b2Hi : ℝ)) / (SC : ℝ) := by
      ring
    exact h1.trans_eq hrew
  have hterm3 : ‖w3‖ * (T2uReal + qVal * (rVal / (E.k : ℝ) + E.L1) / (rVal * E.v)) ≤
      ((n3Hi : ℝ) * (b1uHi : ℝ)) / (SC : ℝ) := by
    have hL1_nn : 0 ≤ E.L1 := by
      unfold EscapeData.L1
      exact mul_nonneg (div_nonneg zero_le_one E.kA_pos.le)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have hB_nn : 0 ≤ T2uReal + qVal * (rVal / (E.k : ℝ) + E.L1) / (rVal * E.v) :=
      add_nonneg hT2u_nn (div_nonneg (mul_nonneg qVal_pos.le
        (add_nonneg (div_nonneg rVal_pos.le E.kR_pos.le) hL1_nn)) (mul_pos rVal_pos E.v_pos).le)
    have h1 := mul_le_mul hn3 hB1u_le hB_nn hn3_nn
    have hrew : (n3Hi : ℝ) * ((b1uHi : ℝ) / (SC : ℝ)) = ((n3Hi : ℝ) * (b1uHi : ℝ)) / (SC : ℝ) := by
      ring
    exact h1.trans_eq hrew
  let kwHi := n1Hi * k1sHi + n2Hi * k2Hi
  let KwReal := ‖w1‖ * (Real.sqrt (max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v) / E.gamM) +
    ‖w2‖ * (Real.sqrt (1 - E.h ^ 2) / E.h)
  have hkw_le : KwReal ≤ (kwHi : ℝ) / (SC : ℝ) := by
    have hk1_nn : 0 ≤ Real.sqrt (max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v) / E.gamM :=
      div_nonneg (Real.sqrt_nonneg _) E.gamM_pos.le
    have hk2_nn : 0 ≤ Real.sqrt (1 - E.h ^ 2) / E.h :=
      div_nonneg (Real.sqrt_nonneg _) hhR_pos.le
    have h1 := mul_le_mul hn1 hk1s_le hk1_nn hn1_nn
    have h2 := mul_le_mul hn2 hK2_le hk2_nn hn2_nn
    have hrew : (n1Hi : ℝ) * ((k1sHi : ℝ) / (SC : ℝ)) +
        (n2Hi : ℝ) * ((k2Hi : ℝ) / (SC : ℝ)) = (kwHi : ℝ) / (SC : ℝ) := by
      dsimp [kwHi]; push_cast; ring
    exact (add_le_add h1 h2).trans hrew.le
  let wsr := w1r + w2r + w3r
  let wsi := w1i + w2i + w3i
  let radHi := isqrtHi ((wsr * wsr + wsi * wsi) * (SC * SC) + kwHi * kwHi)
  have hrad_le : Real.sqrt (‖w1 + w2 + w3‖ ^ 2 + KwReal ^ 2) ≤ (radHi : ℝ) / (SC : ℝ) := by
    rw [le_div_iff₀ SC_pos]
    have hKw_nn : 0 ≤ KwReal :=
      add_nonneg (mul_nonneg (norm_nonneg w1) (div_nonneg (Real.sqrt_nonneg _) E.gamM_pos.le))
        (mul_nonneg (norm_nonneg w2) (div_nonneg (Real.sqrt_nonneg _) hhR_pos.le))
    have hKw_sc : KwReal * (SC : ℝ) ≤ (kwHi : ℝ) := (le_div_iff₀ SC_pos).1 hkw_le
    have hKw_sq : (KwReal * (SC : ℝ)) ^ 2 ≤ (kwHi : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hKw_nn SC_nonneg) hKw_sc 2
    have hsq_sc : (Real.sqrt (‖w1 + w2 + w3‖ ^ 2 + KwReal ^ 2) * (SC : ℝ)) ^ 2 ≤
        (((wsr * wsr + wsi * wsi) * (SC * SC) + kwHi * kwHi : Int) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
      dsimp [w1, w2, w3, wsr, wsi]
      rw [norm_sq_add3_mkIntC]
      push_cast; nlinarith
    exact (Real.le_sqrt_of_sq_le hsq_sc).trans (isqrtHi_sound _).2
  have hq_rad_le : qVal * Real.sqrt (‖w1 + w2 + w3‖ ^ 2 + KwReal ^ 2) ≤
      (cdiv (qHi * radHi) SC : ℝ) / (SC : ℝ) := by
    have h1 := mul_le_mul hqHi hrad_le (Real.sqrt_nonneg _) (qVal_pos.le.trans hqHi)
    have h2 : ((qHi : ℝ) / (SC : ℝ)) * ((radHi : ℝ) / (SC : ℝ)) =
        (((qHi * radHi : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ) := by
      push_cast; have _ := SC_ne_zero; field_simp
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_right (div_le_cdiv _ SC_pos_int) SC_nonneg)
  let rhsHi := n1Hi * b1sHi + n2Hi * b2Hi + n3Hi * b1uHi + cdiv (qHi * radHi) SC
  have hexp : (rhsHi : ℝ) / (SC : ℝ) =
      ((n1Hi : ℝ) * (b1sHi : ℝ)) / (SC : ℝ) + ((n2Hi : ℝ) * (b2Hi : ℝ)) / (SC : ℝ) +
        ((n3Hi : ℝ) * (b1uHi : ℝ)) / (SC : ℝ) +
        (cdiv (qHi * radHi) SC : ℝ) / (SC : ℝ) := by
    dsimp [rhsHi]; push_cast; ring
  have hgtR : (rhsHi : ℝ) / (SC : ℝ) < (lhsLo : ℝ) / (SC : ℝ) :=
    (div_lt_div_iff_of_pos_right SC_pos).2 (by exact_mod_cast hgt)
  dsimp only [w1, w2, w3, T2uReal, KwReal] at hlhs_le hcs3 hterm1 hterm2 hterm3 hq_rad_le
  linarith [hlhs_le, hcs3, hterm1, hterm2, hterm3, hq_rad_le, hexp, hgtR]

set_option maxHeartbeats 600000 in
theorem evalInnerCs3_sound {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    {E : EscapeData hn z} {ctx : EvalCtx} {odata : OData}
    {zetaIv uReIv hRawIv yRawIv : Iv} {zeta uRe : ℝ}
    {w1r w1i w2r w2i w3r w3i : Int}
    (hqIv : inIv ctx.qIv qVal) (hrIv : inIv ctx.rIv rVal) (hrIv_pos : 0 < ctx.rIv.lo)
    (homr2Iv : inIv ctx.omr2Iv (1 - rVal ^ 2))
    (hod : ODataValid E odata)
    (_hzeta0 : 0 ≤ zeta) (_hzeta1 : zeta ≤ 1)
    (huRe0 : -1 ≤ uRe) (huRe1 : uRe ≤ 1)
    (hnorm_del : qVal ^ 2 - ‖E.escDelta‖ ^ 2 = (1 - zeta ^ 2) * E.P)
    (hre_del : E.escDelta.re = (1 - rVal ^ 2) * E.s + uRe * rVal * zeta * Real.sqrt E.P)
    (him_del : E.escDelta.im =
      Real.sqrt ((1 - rVal ^ 2) * (rVal * E.s - uRe * zeta * Real.sqrt E.P) ^ 2 +
        (1 - uRe ^ 2) * zeta ^ 2 * E.P))
    (hzetaIv : inIv zetaIv zeta) (huReIv : inIv uReIv uRe)
    (hhRaw : inIv hRawIv E.h) (hyRaw : inIv yRawIv E.yUnit.im)
    (hok : evalInnerCs3 ctx odata zetaIv uReIv hRawIv yRawIv
      w1r w1i w2r w2i w3r w3i = true) :
    False := by
  have hh_le_SC : E.h ≤ (SC : ℝ) / (SC : ℝ) := by
    rw [div_self SC_ne_zero]; exact E.h_bounds.2.1
  obtain ⟨hh_le, hhIv⟩ := Iv.clamp_sound hhRaw hod.hhRoot hh_le_SC
  unfold evalInnerCs3 at hok
  dsimp only at hok
  split_ifs at hok with hh_emp hnum_np hrey_gt hy_emp hlhs_np
  · omega
  · have hIv_pos : 0 < (⟨max hRawIv.lo odata.hRootLo, min hRawIv.hi SC⟩ : Iv).lo :=
      lt_of_lt_of_le hod.hhRoot_pos (le_max_right _ _)
    obtain ⟨_, _, _, hrey_le⟩ := inner_rey_bounds hod hhIv hIv_pos (Int.lt_of_not_ge hnum_np)
    have h1 : (SC : ℝ) < ((fdiv ((4 * (Iv.sq ⟨max hRawIv.lo odata.hRootLo, min hRawIv.hi SC⟩).lo +
        (Iv.sq odata.rBigIv).lo - cdiv (odata.rhsYHi * odata.rhsYHi) SC) * SC)
        (4 * (Iv.mul ⟨max hRawIv.lo odata.hRootLo, min hRawIv.hi SC⟩ odata.rBigIv).hi)) : ℝ) := by
      exact_mod_cast hrey_gt
    have h2 := (div_lt_div_iff_of_pos_right SC_pos).2 h1
    rw [div_self SC_ne_zero] at h2
    have hgt1 : (1 : ℝ) < E.yUnit.re := lt_of_lt_of_le h2 hrey_le
    have hu := E.yUnit_re_sq_add_im_sq
    nlinarith [sq_nonneg E.yUnit.im]
  · have hIv_pos : 0 < (⟨max hRawIv.lo odata.hRootLo, min hRawIv.hi SC⟩ : Iv).lo :=
      lt_of_lt_of_le hod.hhRoot_pos (le_max_right _ _)
    obtain ⟨_, _, hrey_nn, hrey_le⟩ := inner_rey_bounds hod hhIv hIv_pos (Int.lt_of_not_ge hnum_np)
    obtain ⟨hy_lo, hy_hi⟩ := yUnit_im_in_yimMaxHi E hrey_nn hrey_le
    obtain ⟨hy_le, _⟩ := Iv.clamp_sound hyRaw hy_lo hy_hi
    omega
  · -- Main 3-Disk Cauchy–Schwarz separation branch
    have hnum_pos := Int.lt_of_not_ge hnum_np
    have hgt_raw := of_decide_eq_true hok
    clear hok hlhs_np hy_emp hrey_gt hh_emp hnum_np
    let hIv : Iv := ⟨max hRawIv.lo odata.hRootLo, min hRawIv.hi SC⟩
    have hhIv_pos : 0 < hIv.lo := lt_of_lt_of_le hod.hhRoot_pos (le_max_right _ _)
    have hhR_pos : 0 < E.h := lt_of_lt_of_le (div_pos (by exact_mod_cast hhIv_pos) SC_pos) hhIv.1
    obtain ⟨hyRe_pos, _, hrey_nn, hrey_le⟩ :=
      inner_rey_bounds hod hhIv hhIv_pos hnum_pos
    obtain ⟨hy_lo, hy_hi⟩ := yUnit_im_in_yimMaxHi E hrey_nn hrey_le
    obtain ⟨_, hyImIv⟩ := Iv.clamp_sound hyRaw hy_lo hy_hi
    let hSqLo := (Iv.sq hIv).lo
    let rSqLo := (Iv.sq odata.rBigIv).lo
    let numReyLo := 4 * hSqLo + rSqLo - cdiv (odata.rhsYHi * odata.rhsYHi) SC
    let denReyHi := 4 * (Iv.mul hIv odata.rBigIv).hi
    let reyMinLo := fdiv (numReyLo * SC) denReyHi
    let yimMaxHi := isqrtHi (max 0 (SC - fdiv (reyMinLo * reyMinLo) SC) * SC)
    let yImIv : Iv := ⟨max yRawIv.lo (-yimMaxHi), min yRawIv.hi yimMaxHi⟩
    have hyRe_eq : E.yUnit.re = Real.sqrt (1 - E.yUnit.im ^ 2) := by
      have h1 : 1 - E.yUnit.im ^ 2 = E.yUnit.re ^ 2 := by linarith [E.yUnit_re_sq_add_im_sq]
      rw [h1, Real.sqrt_sq hyRe_pos.le]
    have hyReIv : inIv (ivSqrtNN (Iv.clampNN (Iv.sub (Iv.pt SC) (Iv.sq yImIv)))) E.yUnit.re := by
      rw [hyRe_eq]
      have h1m_nn : 0 ≤ 1 - E.yUnit.im ^ 2 := by linarith [E.yUnit_re_sq_add_im_sq, sq_nonneg E.yUnit.re]
      exact ivSqrtNN_sound h1m_nn
        (Iv.clampNN_sound h1m_nn (Iv.sub_sound Iv.pt_SC_sound (Iv.sq_sound hyImIv)))
    let yReIv := ivSqrtNN (Iv.clampNN (Iv.sub (Iv.pt SC) (Iv.sq yImIv)))
    -- Apollonius parameters & escMu containment
    have hzetaSqIv : inIv (Iv.sq zetaIv) (zeta ^ 2) := Iv.sq_sound hzetaIv
    have hsig2Iv : inIv (Iv.mul (Iv.sub (Iv.pt SC) (Iv.sq zetaIv)) odata.pIv)
        (qVal ^ 2 - ‖E.escDelta‖ ^ 2) := by
      rw [hnorm_del]
      exact Iv.mul_sound (Iv.sub_sound Iv.pt_SC_sound hzetaSqIv) hod.hp
    let sig2Hi := (Iv.mul (Iv.sub (Iv.pt SC) (Iv.sq zetaIv)) odata.pIv).hi
    have hsig2_nn : 0 ≤ qVal ^ 2 - ‖E.escDelta‖ ^ 2 :=
      sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) E.norm_escDelta_le 2)
    have hzetaSqrtP : inIv (Iv.mul zetaIv odata.sqrtPIv) (zeta * Real.sqrt E.P) :=
      Iv.mul_sound hzetaIv hod.hsqrtP
    let zetaSqrtPIv := Iv.mul zetaIv odata.sqrtPIv
    have hreDIv : inIv (Iv.add odata.omr2S (Iv.mul uReIv (Iv.mul ctx.rIv zetaSqrtPIv)))
        E.escDelta.re := by
      have hrew : E.escDelta.re =
          (1 - rVal ^ 2) * E.s + uRe * (rVal * (zeta * Real.sqrt E.P)) := by
        rw [hre_del]; ring
      rw [hrew]
      exact Iv.add_sound hod.homr2S (Iv.mul_sound huReIv (Iv.mul_sound hrIv hzetaSqrtP))
    let reDIv := Iv.add odata.omr2S (Iv.mul uReIv (Iv.mul ctx.rIv zetaSqrtPIv))
    have htermA : inIv (Iv.mul ctx.omr2Iv
        (Iv.sq (Iv.sub odata.rsIv (Iv.mul uReIv zetaSqrtPIv))))
        ((1 - rVal ^ 2) * (rVal * E.s - uRe * (zeta * Real.sqrt E.P)) ^ 2) :=
      Iv.mul_sound homr2Iv
        (Iv.sq_sound (Iv.sub_sound hod.hrs (Iv.mul_sound huReIv hzetaSqrtP)))
    let termA := Iv.mul ctx.omr2Iv (Iv.sq (Iv.sub odata.rsIv (Iv.mul uReIv zetaSqrtPIv)))
    have homURe_nn : 0 ≤ 1 - uRe ^ 2 := by nlinarith
    have homUReSq : inIv (Iv.clampNN (Iv.sub (Iv.pt SC) (Iv.sq uReIv))) (1 - uRe ^ 2) :=
      Iv.clampNN_sound homURe_nn (Iv.sub_sound Iv.pt_SC_sound (Iv.sq_sound huReIv))
    let omUReSq := Iv.clampNN (Iv.sub (Iv.pt SC) (Iv.sq uReIv))
    have htermB : inIv (Iv.mul omUReSq (Iv.mul (Iv.sq zetaIv) odata.pIv))
        ((1 - uRe ^ 2) * (zeta ^ 2 * E.P)) :=
      Iv.mul_sound homUReSq (Iv.mul_sound hzetaSqIv hod.hp)
    let termB := Iv.mul omUReSq (Iv.mul (Iv.sq zetaIv) odata.pIv)
    have himDIv : inIv (ivSqrtNN (Iv.add termA termB)) E.escDelta.im := by
      have hrew : E.escDelta.im = Real.sqrt
          ((1 - rVal ^ 2) * (rVal * E.s - uRe * (zeta * Real.sqrt E.P)) ^ 2 +
            (1 - uRe ^ 2) * (zeta ^ 2 * E.P)) := by
        rw [him_del]
        congr 1; ring
      rw [hrew]
      have harg_nn : 0 ≤ (1 - rVal ^ 2) * (rVal * E.s - uRe * (zeta * Real.sqrt E.P)) ^ 2 +
          (1 - uRe ^ 2) * (zeta ^ 2 * E.P) := by
        have : 0 ≤ 1 - rVal ^ 2 := by unfold rVal; norm_num
        positivity [E.P_pos]
      exact ivSqrtNN_sound harg_nn (Iv.add_sound htermA htermB)
    let imDIv := ivSqrtNN (Iv.add termA termB)
    have hmuRe_eq : E.escMu.re = E.escDelta.re / rVal := by
      unfold EscapeData.escMu
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
    have hmuIm_eq : E.escMu.im = E.escDelta.im / rVal := by
      unfold EscapeData.escMu
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
    have hmuReIv : inIv (Iv.divPos reDIv ctx.rIv) E.escMu.re := by
      rw [hmuRe_eq]; exact Iv.divPos_sound hreDIv hrIv hrIv_pos
    have hmuImIv : inIv (Iv.divPos imDIv ctx.rIv) E.escMu.im := by
      rw [hmuIm_eq]; exact Iv.divPos_sound himDIv hrIv hrIv_pos
    let muReIv := Iv.divPos reDIv ctx.rIv
    let muImIv := Iv.divPos imDIv ctx.rIv
    -- Disk radii upper bounds
    let rhYRe := Iv.mul (Iv.mul odata.rBigIv hIv) yReIv
    have hrhYRe : inIv rhYRe ((E.R * E.h) * E.yUnit.re) :=
      Iv.mul_sound (Iv.mul_sound hod.hrBig hhIv) hyReIv
    let zSqLo := max 0 (rSqLo + hSqLo - 2 * rhYRe.hi)
    have hzSq_eq : ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2 =
        E.R ^ 2 + E.h ^ 2 - 2 * ((E.R * E.h) * E.yUnit.re) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      linear_combination E.h ^ 2 * E.yUnit_re_sq_add_im_sq
    have hzSq_le : (zSqLo : ℝ) / (SC : ℝ) ≤ ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2 := by
      dsimp [zSqLo]; rw [div_le_iff₀ SC_pos]; push_cast
      refine max_le (by positivity [SC_pos]) ?_
      have hrSq_le := (div_le_iff₀ SC_pos).1 (Iv.sq_sound hod.hrBig).1
      have hhSq_le := (div_le_iff₀ SC_pos).1 (Iv.sq_sound hhIv).1
      have hrh_hi := (le_div_iff₀ SC_pos).1 hrhYRe.2
      rw [hzSq_eq]; linarith
    have hzSq_nn : 0 ≤ (zSqLo : ℝ) / (SC : ℝ) :=
      div_nonneg (by dsimp [zSqLo]; exact_mod_cast le_max_left 0 _) SC_nonneg
    let rhIv := Iv.divPos odata.rBigIv hIv
    have hrhIv : inIv rhIv (E.R / E.h) := Iv.divPos_sound hod.hrBig hhIv hhIv_pos
    let t2uNumHi := isqrtHi (cdiv (sig2Hi *
      max 0 (odata.m2Hi - fdiv (odata.vSqLo * zSqLo) SC)) SC * SC)
    have ht2uNum_ge : Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
        max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) ≤
        (t2uNumHi : ℝ) / (SC : ℝ) := by
      have hvz : (fdiv (odata.vSqLo * zSqLo) SC : ℝ) / (SC : ℝ) ≤
          E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2 := by
        have h1 := div_le_div_of_nonneg_right
          (fdiv_le_div (odata.vSqLo * zSqLo) SC_pos_int) SC_nonneg
        have h2 : (((odata.vSqLo * zSqLo : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ) =
            ((odata.vSqLo : ℝ) / (SC : ℝ)) * ((zSqLo : ℝ) / (SC : ℝ)) := by
          push_cast; have _ := SC_ne_zero; field_simp
        rw [h2] at h1
        exact h1.trans (mul_le_mul hod.hvSq hzSq_le hzSq_nn (sq_nonneg _))
      have hm2_rem : max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2) ≤
          ((max 0 (odata.m2Hi - fdiv (odata.vSqLo * zSqLo) SC) : Int) : ℝ) / (SC : ℝ) := by
        refine max_le ?_ ?_
        · have h0 : (0 : Int) ≤ max (0 : Int) (odata.m2Hi - fdiv (odata.vSqLo * zSqLo) SC) :=
            le_max_left _ _
          exact div_nonneg (by exact_mod_cast h0) SC_nonneg
        · rw [le_div_iff₀ SC_pos]
          have hm2_hi := (le_div_iff₀ SC_pos).1 hod.hm2
          have hvz_lo := (div_le_iff₀ SC_pos).1 hvz
          have hsub_le : (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2) * (SC : ℝ) ≤
              ((odata.m2Hi - fdiv (odata.vSqLo * zSqLo) SC : Int) : ℝ) := by
            push_cast; linarith
          have h1 : odata.m2Hi - fdiv (odata.vSqLo * zSqLo) SC ≤
              max (0 : Int) (odata.m2Hi - fdiv (odata.vSqLo * zSqLo) SC) := le_max_right _ _
          exact hsub_le.trans (by exact_mod_cast h1)
      have hprod : (qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
          max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2) ≤
          ((cdiv (sig2Hi * max 0 (odata.m2Hi - fdiv (odata.vSqLo * zSqLo) SC)) SC : Int) : ℝ) /
            (SC : ℝ) := by
        have h1 := mul_le_mul hsig2Iv.2 hm2_rem (le_max_left _ _)
          (hsig2_nn.trans hsig2Iv.2)
        have h2 : ((sig2Hi : ℝ) / (SC : ℝ)) *
            (((max 0 (odata.m2Hi - fdiv (odata.vSqLo * zSqLo) SC) : Int) : ℝ) / (SC : ℝ)) =
            (((sig2Hi * max 0 (odata.m2Hi - fdiv (odata.vSqLo * zSqLo) SC) : Int) : ℝ) /
              (SC : ℝ)) / (SC : ℝ) := by
          push_cast; have _ := SC_ne_zero; field_simp
        rw [h2] at h1
        exact h1.trans (div_le_div_of_nonneg_right (div_le_cdiv _ SC_pos_int) SC_nonneg)
      rw [le_div_iff₀ SC_pos]
      have hsq_sc : (Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
          max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) * (SC : ℝ)) ^ 2 ≤
          ((cdiv (sig2Hi * max 0 (odata.m2Hi - fdiv (odata.vSqLo * zSqLo) SC)) SC * SC : Int) : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hsig2_nn (le_max_left _ _)), Int.cast_mul]
        have hm := (le_div_iff₀ SC_pos).1 hprod
        nlinarith [SC_pos]
      exact (Real.le_sqrt_of_sq_le hsq_sc).trans (isqrtHi_sound _).2
    let t2uHi := cdiv (t2uNumHi * SC) odata.rvLo
    have ht2uHi_nn : 0 ≤ t2uHi := by
      have ht2uN_nn : 0 ≤ t2uNumHi := (isqrtHi_sound _).1
      have : (0 : ℝ) ≤ ((t2uNumHi * SC : Int) : ℝ) / (odata.rvLo : ℝ) :=
        div_nonneg (by exact_mod_cast mul_nonneg ht2uN_nn SC_pos_int.le)
          (by exact_mod_cast hod.hrv_pos.le)
      have hc := this.trans (div_le_cdiv (t2uNumHi * SC) hod.hrv_pos)
      exact_mod_cast hc
    let T2uReal : ℝ := Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
      max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) / (rVal * E.v)
    have hT2u_le : T2uReal ≤ (t2uHi : ℝ) / (SC : ℝ) := by
      dsimp [T2uReal, t2uHi]
      have hrvR_pos : 0 < (odata.rvLo : ℝ) / (SC : ℝ) :=
        div_pos (by exact_mod_cast hod.hrv_pos) SC_pos
      have h1 : Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
          max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) / (rVal * E.v) ≤
          ((t2uNumHi : ℝ) / (SC : ℝ)) / ((odata.rvLo : ℝ) / (SC : ℝ)) := by
        calc _ ≤ Real.sqrt ((qVal ^ 2 - ‖E.escDelta‖ ^ 2) *
              max 0 (E.m2 - E.v ^ 2 * ‖(E.R : ℂ) - (E.h : ℂ) * E.yUnit‖ ^ 2)) /
              ((odata.rvLo : ℝ) / (SC : ℝ)) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hrvR_pos hod.hrv
          _ ≤ _ := div_le_div_of_nonneg_right ht2uNum_ge hrvR_pos.le
      have h2 : ((t2uNumHi : ℝ) / (SC : ℝ)) / ((odata.rvLo : ℝ) / (SC : ℝ)) =
          (((t2uNumHi * SC : Int) : ℝ) / (odata.rvLo : ℝ)) / (SC : ℝ) := by
        push_cast; have _ := SC_ne_zero; have _ : (odata.rvLo : ℝ) ≠ 0 := by
          exact_mod_cast hod.hrv_pos.ne'
        field_simp
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right (div_le_cdiv _ hod.hrv_pos) SC_nonneg)
    let b1uHi := t2uHi + odata.b1uBaseHi
    let b1sHi := cdiv (odata.rgRatioHi * t2uHi) SC + odata.b1sBaseHi
    let b2Hi := cdiv (odata.lHi * SC) hIv.lo
    let k2Hi := cdiv (isqrtHi (max 0 (SC - hSqLo) * SC) * SC) hIv.lo
    have hB1u_le : T2uReal + qVal * (rVal / (E.k : ℝ) + E.L1) / (rVal * E.v) ≤
        (b1uHi : ℝ) / (SC : ℝ) := by
      dsimp [b1uHi]; push_cast; rw [add_div]
      exact add_le_add hT2u_le hod.hb1uBase
    have hB1s_le : (rVal / E.gamM) * T2uReal + (E.s / ((E.k : ℝ) * E.v)) * qVal ≤
        (b1sHi : ℝ) / (SC : ℝ) := by
      dsimp [b1sHi]; push_cast; rw [add_div]
      refine add_le_add ?_ hod.hb1sBase
      have hT2u_nn : 0 ≤ T2uReal := div_nonneg (Real.sqrt_nonneg _) (mul_pos rVal_pos E.v_pos).le
      have h1 := mul_le_mul hod.hrgRatio hT2u_le hT2u_nn
        (div_nonneg (by exact_mod_cast hod.hrgRatio_nn) SC_nonneg)
      have h2 : ((odata.rgRatioHi : ℝ) / (SC : ℝ)) * ((t2uHi : ℝ) / (SC : ℝ)) =
          (((odata.rgRatioHi * t2uHi : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ) := by
        push_cast; have _ := SC_ne_zero; field_simp
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right (div_le_cdiv _ SC_pos_int) SC_nonneg)
    have hB2_le : ((rVal * E.s + Real.sqrt E.P) / (E.k : ℝ)) / (E.v * E.h) ≤
        (b2Hi : ℝ) / (SC : ℝ) := by
      dsimp [b2Hi]
      have hhLo_pos : 0 < (hIv.lo : ℝ) / (SC : ℝ) :=
        div_pos (by exact_mod_cast hhIv_pos) SC_pos
      have hrew : ((rVal * E.s + Real.sqrt E.P) / (E.k : ℝ)) / (E.v * E.h) =
          (((rVal * E.s + Real.sqrt E.P) / (E.k : ℝ)) / E.v) / E.h := by ring
      rw [hrew]
      have h1 : (((rVal * E.s + Real.sqrt E.P) / (E.k : ℝ)) / E.v) / E.h ≤
          ((odata.lHi : ℝ) / (SC : ℝ)) / ((hIv.lo : ℝ) / (SC : ℝ)) := by
        have hl_nnR : 0 ≤ ((rVal * E.s + Real.sqrt E.P) / (E.k : ℝ)) / E.v :=
          div_nonneg (div_nonneg (add_nonneg (mul_nonneg rVal_pos.le E.s_pos.le)
            (Real.sqrt_nonneg _)) E.kR_pos.le) E.v_pos.le
        exact (div_le_div_of_nonneg_left hl_nnR hhLo_pos hhIv.1).trans
          (div_le_div_of_nonneg_right hod.hl hhLo_pos.le)
      have h2 : ((odata.lHi : ℝ) / (SC : ℝ)) / ((hIv.lo : ℝ) / (SC : ℝ)) =
          (((odata.lHi * SC : Int) : ℝ) / (hIv.lo : ℝ)) / (SC : ℝ) := by
        push_cast; have _ := SC_ne_zero
        have _ : (hIv.lo : ℝ) ≠ 0 := by exact_mod_cast hhIv_pos.ne'
        field_simp
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right (div_le_cdiv _ hhIv_pos) SC_nonneg)
    have hK2_le : Real.sqrt (1 - E.h ^ 2) / E.h ≤ (k2Hi : ℝ) / (SC : ℝ) := by
      dsimp [k2Hi]
      have hhLo_pos : 0 < (hIv.lo : ℝ) / (SC : ℝ) :=
        div_pos (by exact_mod_cast hhIv_pos) SC_pos
      have h1mh_le : 1 - E.h ^ 2 ≤ ((max 0 (SC - hSqLo) : Int) : ℝ) / (SC : ℝ) := by
        have hhSq := (Iv.sq_sound hhIv).1
        have h1 : 1 - E.h ^ 2 ≤ 1 - (hSqLo : ℝ) / (SC : ℝ) := by linarith
        have h2 : 1 - (hSqLo : ℝ) / (SC : ℝ) = ((SC - hSqLo : Int) : ℝ) / (SC : ℝ) := by
          push_cast; have _ := SC_ne_zero; field_simp
        exact h1.trans (h2.le.trans (div_le_div_of_nonneg_right
          (by exact_mod_cast le_max_right (0 : Int) (SC - hSqLo)) SC_nonneg))
      have h1mh_nn : 0 ≤ 1 - E.h ^ 2 :=
        sub_nonneg.2 (by have hle1 := E.h_bounds.2.1; nlinarith [hhR_pos])
      have hnum : Real.sqrt (1 - E.h ^ 2) ≤
          (isqrtHi (max 0 (SC - hSqLo) * SC) : ℝ) / (SC : ℝ) := by
        rw [le_div_iff₀ SC_pos]
        have hsq_sc : (Real.sqrt (1 - E.h ^ 2) * (SC : ℝ)) ^ 2 ≤
            ((max 0 (SC - hSqLo) * SC : Int) : ℝ) := by
          rw [mul_pow, Real.sq_sqrt h1mh_nn, Int.cast_mul]
          have hm := (le_div_iff₀ SC_pos).1 h1mh_le
          nlinarith [SC_pos]
        exact (Real.le_sqrt_of_sq_le hsq_sc).trans (isqrtHi_sound _).2
      have h1 : Real.sqrt (1 - E.h ^ 2) / E.h ≤
          ((isqrtHi (max 0 (SC - hSqLo) * SC) : ℝ) / (SC : ℝ)) / ((hIv.lo : ℝ) / (SC : ℝ)) :=
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hhLo_pos hhIv.1).trans
          (div_le_div_of_nonneg_right hnum hhLo_pos.le)
      have h2 : ((isqrtHi (max 0 (SC - hSqLo) * SC) : ℝ) / (SC : ℝ)) /
          ((hIv.lo : ℝ) / (SC : ℝ)) =
          (((isqrtHi (max 0 (SC - hSqLo) * SC) * SC : Int) : ℝ) / (hIv.lo : ℝ)) / (SC : ℝ) := by
        push_cast; have _ := SC_ne_zero
        have _ : (hIv.lo : ℝ) ≠ 0 := by exact_mod_cast hhIv_pos.ne'
        field_simp
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right (div_le_cdiv _ hhIv_pos) SC_nonneg)
    -- Witness projection bounds
    let w1 := mkIntC w1r w1i
    let w2 := mkIntC w2r w2i
    let w3 := mkIntC w3r w3i
    let cG : ℂ := ((rVal / E.gam : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit))
    let cM : ℂ := ((rVal / E.gamM : ℝ) : ℂ) * (E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit))
    let c2 : ℂ := (2 : ℂ) - ((E.R / E.h : ℝ) : ℂ) * E.yUnit
    let c1u : ℂ := E.escMu * ((E.R : ℂ) - (E.h : ℂ) * E.yUnit)
    let Q1 : ℂ := (((rVal / E.gam) * E.R : ℝ) : ℂ) * star w1
    let P1 : ℂ := Q1 + (E.R : ℂ) * star w3
    let Q2 : ℂ := ((rVal / E.gam : ℝ) : ℂ) * star w1
    let P2 : ℂ := Q2 + star w3
    let mu0 : ℂ := (((fdiv (muReIv.lo + muReIv.hi) 2 : Int) : ℝ) / (SC : ℝ) : ℂ) +
      (((fdiv (muImIv.lo + muImIv.hi) 2 : Int) : ℝ) / (SC : ℝ) : ℂ) * Complex.I
    let mu0Re := Iv.pt (fdiv (muReIv.lo + muReIv.hi) 2)
    let mu0Im := Iv.pt (fdiv (muImIv.lo + muImIv.hi) 2)
    have hmu0Re : inIv mu0Re mu0.re := by
      have : mu0.re = ((fdiv (muReIv.lo + muReIv.hi) 2 : Int) : ℝ) / (SC : ℝ) := by
        dsimp [mu0]; simp
      rw [this]; exact Iv.pt_sound _
    have hmu0Im : inIv mu0Im mu0.im := by
      have : mu0.im = ((fdiv (muImIv.lo + muImIv.hi) 2 : Int) : ℝ) / (SC : ℝ) := by
        dsimp [mu0]; simp
      rw [this]; exact Iv.pt_sound _
    let dMuRe := Iv.sub muReIv mu0Re
    let dMuIm := Iv.sub muImIv mu0Im
    have hdMuRe : inIv dMuRe (E.escMu - mu0).re := by
      rw [Complex.sub_re]; exact Iv.sub_sound hmuReIv hmu0Re
    have hdMuIm : inIv dMuIm (E.escMu - mu0).im := by
      rw [Complex.sub_im]; exact Iv.sub_sound hmuImIv hmu0Im
    let hyC : ℂ := (E.h : ℂ) * E.yUnit
    let hyRe := Iv.mul hIv yReIv
    let hyIm := Iv.mul hIv yImIv
    have hhyRe : inIv hyRe hyC.re := by
      have : hyC.re = E.h * E.yUnit.re := by
        dsimp [hyC]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [this]; exact Iv.mul_sound hhIv hyReIv
    have hhyIm : inIv hyIm hyC.im := by
      have : hyC.im = E.h * E.yUnit.im := by
        dsimp [hyC]; rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [this]; exact Iv.mul_sound hhIv hyImIv
    let By0 : ℂ := ((E.h : ℂ) * mu0) * P2 + ((E.R / E.h : ℝ) : ℂ) * star w2
    let hm0Q2 : ℂ := ((E.h : ℂ) * mu0) * Q2
    let q1Re := Iv.scaleInt odata.r2SD w1r
    let q1Im := Iv.scaleInt odata.r2SD (-w1i)
    let p1Re := Iv.add q1Re (Iv.scaleInt odata.rBigIv w3r)
    let p1Im := Iv.add q1Im (Iv.scaleInt odata.rBigIv (-w3i))
    let q2Re := Iv.scaleInt odata.r2VD w1r
    let q2Im := Iv.scaleInt odata.r2VD (-w1i)
    let p2Re := Iv.add q2Re (Iv.pt (w3r * SC))
    let p2Im := Iv.add q2Im (Iv.pt (-w3i * SC))
    have hQ1Re : inIv q1Re Q1.re := by
      have : Q1.re = (w1r : ℝ) * ((rVal / E.gam) * E.R) := by
        dsimp [Q1, w1]; simp [mkIntC]; try ring
      rw [this]; exact Iv.scaleInt_sound hod.hr2SD w1r
    have hQ1Im : inIv q1Im Q1.im := by
      have : Q1.im = ((-w1i : Int) : ℝ) * ((rVal / E.gam) * E.R) := by
        dsimp [Q1, w1]; simp [mkIntC]; try ring
      rw [this]; exact Iv.scaleInt_sound hod.hr2SD (-w1i)
    have hP1Re : inIv p1Re P1.re := by
      have : P1.re = Q1.re + (w3r : ℝ) * E.R := by
        dsimp [P1, w3]; simp [mkIntC]; try ring
      rw [this]; exact Iv.add_sound hQ1Re (Iv.scaleInt_sound hod.hrBig w3r)
    have hP1Im : inIv p1Im P1.im := by
      have : P1.im = Q1.im + ((-w3i : Int) : ℝ) * E.R := by
        dsimp [P1, w3]; simp [mkIntC]; try ring
      rw [this]; exact Iv.add_sound hQ1Im (Iv.scaleInt_sound hod.hrBig (-w3i))
    have hQ2Re : inIv q2Re Q2.re := by
      have : Q2.re = (w1r : ℝ) * (rVal / E.gam) := by
        dsimp [Q2, w1]; simp [mkIntC]; try ring
      rw [this]; exact Iv.scaleInt_sound hod.hr2VD w1r
    have hQ2Im : inIv q2Im Q2.im := by
      have : Q2.im = ((-w1i : Int) : ℝ) * (rVal / E.gam) := by
        dsimp [Q2, w1]; simp [mkIntC]; try ring
      rw [this]; exact Iv.scaleInt_sound hod.hr2VD (-w1i)
    have hw3r_pt : inIv (Iv.pt (w3r * SC)) (w3r : ℝ) := by
      have : (w3r : ℝ) = ((w3r * SC : Int) : ℝ) / (SC : ℝ) := by
        push_cast; have _ := SC_ne_zero; field_simp
      rw [this]; exact Iv.pt_sound _
    have hw3i_pt : inIv (Iv.pt (-w3i * SC)) ((-w3i : Int) : ℝ) := by
      have : ((-w3i : Int) : ℝ) = ((-w3i * SC : Int) : ℝ) / (SC : ℝ) := by
        push_cast; have _ := SC_ne_zero; field_simp
      rw [this]; exact Iv.pt_sound _
    have hP2Re : inIv p2Re P2.re := by
      have : P2.re = Q2.re + (w3r : ℝ) := by
        dsimp [P2, w3]; simp [mkIntC]
      rw [this]; exact Iv.add_sound hQ2Re hw3r_pt
    have hP2Im : inIv p2Im P2.im := by
      have : P2.im = Q2.im + ((-w3i : Int) : ℝ) := by
        dsimp [P2, w3]; simp [mkIntC]
      rw [this]; exact Iv.add_sound hQ2Im hw3i_pt
    have hhyP2 := cmul_sound hhyRe hhyIm hP2Re hP2Im
    have hdiffPRe : inIv (Iv.sub p1Re (cmul hyRe hyIm p2Re p2Im).1) (P1 - hyC * P2).re := by
      rw [Complex.sub_re]; exact Iv.sub_sound hP1Re hhyP2.1
    have hdiffPIm : inIv (Iv.sub p1Im (cmul hyRe hyIm p2Re p2Im).2) (P1 - hyC * P2).im := by
      rw [Complex.sub_im]; exact Iv.sub_sound hP1Im hhyP2.2
    have hdmDiffP := cmul_sound hdMuRe hdMuIm hdiffPRe hdiffPIm
    have hm0P1 := cmul_sound hmu0Re hmu0Im hP1Re hP1Im
    let hm0Re := Iv.mul hIv mu0Re
    let hm0Im := Iv.mul hIv mu0Im
    have hhm0Re : inIv hm0Re ((E.h : ℂ) * mu0).re := by
      have : ((E.h : ℂ) * mu0).re = E.h * mu0.re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [this]; exact Iv.mul_sound hhIv hmu0Re
    have hhm0Im : inIv hm0Im ((E.h : ℂ) * mu0).im := by
      have : ((E.h : ℂ) * mu0).im = E.h * mu0.im := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [this]; exact Iv.mul_sound hhIv hmu0Im
    have hhm0P2 := cmul_sound hhm0Re hhm0Im hP2Re hP2Im
    let byRe := Iv.add (cmul hm0Re hm0Im p2Re p2Im).1 (Iv.scaleInt rhIv w2r)
    let byIm := Iv.add (cmul hm0Re hm0Im p2Re p2Im).2 (Iv.scaleInt rhIv (-w2i))
    have hByRe : inIv byRe By0.re := by
      have : By0.re = (((E.h : ℂ) * mu0) * P2).re + (w2r : ℝ) * (E.R / E.h) := by
        dsimp [By0, w2]; simp [mkIntC]; try ring
      rw [this]; exact Iv.add_sound hhm0P2.1 (Iv.scaleInt_sound hrhIv w2r)
    have hByIm : inIv byIm By0.im := by
      have : By0.im = (((E.h : ℂ) * mu0) * P2).im + ((-w2i : Int) : ℝ) * (E.R / E.h) := by
        dsimp [By0, w2]; simp [mkIntC]; try ring
      rw [this]; exact Iv.add_sound hhm0P2.2 (Iv.scaleInt_sound hrhIv (-w2i))
    have hhyQ2 := cmul_sound hhyRe hhyIm hQ2Re hQ2Im
    have hdiffQRe : inIv (Iv.sub q1Re (cmul hyRe hyIm q2Re q2Im).1) (Q1 - hyC * Q2).re := by
      rw [Complex.sub_re]; exact Iv.sub_sound hQ1Re hhyQ2.1
    have hdiffQIm : inIv (Iv.sub q1Im (cmul hyRe hyIm q2Re q2Im).2) (Q1 - hyC * Q2).im := by
      rw [Complex.sub_im]; exact Iv.sub_sound hQ1Im hhyQ2.2
    have hdmDiffQ := cmul_sound hdMuRe hdMuIm hdiffQRe hdiffQIm
    have hm0Q1 := cmul_sound hmu0Re hmu0Im hQ1Re hQ1Im
    have hhm0Q2 := cmul_sound hhm0Re hhm0Im hQ2Re hQ2Im
    have hneg_hm0Q2Re : inIv (Iv.neg (cmul hm0Re hm0Im q2Re q2Im).1) (-hm0Q2).re := by
      rw [Complex.neg_re]; exact Iv.neg_sound hhm0Q2.1
    have hneg_hm0Q2Im : inIv (Iv.neg (cmul hm0Re hm0Im q2Re q2Im).2) (-hm0Q2).im := by
      rw [Complex.neg_im]; exact Iv.neg_sound hhm0Q2.2
    have harcBy := arcDotHi_sound hByRe hByIm hyImIv hyRe_pos.le E.yUnit_re_sq_add_im_sq
    have harcQ2 := arcDotHi_sound hneg_hm0Q2Re hneg_hm0Q2Im hyImIv hyRe_pos.le E.yUnit_re_sq_add_im_sq
    -- Exact complex identities for cG and cM
    have hid_cG : cG * star w1 + c2 * star w2 + c1u * star w3 =
        (2 * star w2 + mu0 * P1 + (E.escMu - mu0) * (P1 - hyC * P2)) - By0 * E.yUnit := by
      dsimp [cG, c2, c1u, P1, Q1, By0, P2, Q2, hyC]; push_cast; ring
    have hid_c1s : cG * star w1 =
        mu0 * Q1 + (E.escMu - mu0) * (Q1 - hyC * Q2) + (-hm0Q2) * E.yUnit := by
      dsimp [cG, Q1, hm0Q2, Q2, hyC]; push_cast; ring
    have hshift_coef : rVal / E.gamM = (1 - E.s / ((E.k : ℝ) * E.v)) * (rVal / E.gam) := by
      unfold EscapeData.gam EscapeData.gamM
      have hvm := E.vm_eq
      have hm1_ne := E.m1_pos.ne'
      have hv_ne := E.v_pos.ne'
      have hvm_ne := E.vm_pos.ne'
      have hk_ne := E.kR_pos.ne'
      rw [hvm] at hvm_ne ⊢
      field_simp [hm1_ne, hv_ne, hvm_ne, hk_ne]
    have hid_cM : (cM * star w1 + c2 * star w2 + c1u * star w3).re =
        (cG * star w1 + c2 * star w2 + c1u * star w3).re -
          (E.s / ((E.k : ℝ) * E.v)) * (cG * star w1).re := by
      have hcM_eq : cM = ((1 - E.s / ((E.k : ℝ) * E.v) : ℝ) : ℂ) * cG := by
        dsimp [cM, cG]; rw [hshift_coef]; push_cast; ring
      have hcomb : cM * star w1 + c2 * star w2 + c1u * star w3 =
          (cG * star w1 + c2 * star w2 + c1u * star w3) -
            ((E.s / ((E.k : ℝ) * E.v) : ℝ) : ℂ) * (cG * star w1) := by
        rw [hcM_eq]; push_cast; ring
      rw [hcomb, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    let c1sDotHi := (cmul mu0Re mu0Im q1Re q1Im).1.hi +
      (cmul dMuRe dMuIm (Iv.sub q1Re (cmul hyRe hyIm q2Re q2Im).1)
        (Iv.sub q1Im (cmul hyRe hyIm q2Re q2Im).2)).1.hi +
      arcDotHi (Iv.neg (cmul hm0Re hm0Im q2Re q2Im).1)
        (Iv.neg (cmul hm0Re hm0Im q2Re q2Im).2) yImIv
    have hc1s_dot_le : (cG * star w1).re ≤ ((max 0 c1sDotHi : Int) : ℝ) / (SC : ℝ) := by
      rw [hid_c1s, Complex.add_re, Complex.add_re]
      have h1 : (mu0 * Q1).re + ((E.escMu - mu0) * (Q1 - hyC * Q2)).re +
          ((-hm0Q2) * E.yUnit).re ≤ (c1sDotHi : ℝ) / (SC : ℝ) := by
        dsimp [c1sDotHi]; push_cast; rw [add_div, add_div]
        exact add_le_add (add_le_add hm0Q1.1.2 hdmDiffQ.1.2) harcQ2
      exact h1.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast le_max_right (0 : Int) c1sDotHi) SC_nonneg)
    let shiftLossHi := cdiv (odata.epsVmHi * max 0 c1sDotHi) SC
    have hshift_le : (E.s / ((E.k : ℝ) * E.v)) * (cG * star w1).re ≤
        (shiftLossHi : ℝ) / (SC : ℝ) := by
      have heps_nn : 0 ≤ E.s / ((E.k : ℝ) * E.v) :=
        div_nonneg E.s_pos.le (mul_pos E.kR_pos E.v_pos).le
      have hmax_nn : 0 ≤ ((max 0 c1sDotHi : Int) : ℝ) / (SC : ℝ) :=
        div_nonneg (by exact_mod_cast le_max_left (0 : Int) c1sDotHi) SC_nonneg
      have h1 : (E.s / ((E.k : ℝ) * E.v)) * (cG * star w1).re ≤
          ((odata.epsVmHi : ℝ) / (SC : ℝ)) * (((max 0 c1sDotHi : Int) : ℝ) / (SC : ℝ)) :=
        (mul_le_mul_of_nonneg_left hc1s_dot_le heps_nn).trans
          (mul_le_mul_of_nonneg_right hod.hepsVm hmax_nn)
      have h2 : ((odata.epsVmHi : ℝ) / (SC : ℝ)) * (((max 0 c1sDotHi : Int) : ℝ) / (SC : ℝ)) =
          (((odata.epsVmHi * max 0 c1sDotHi : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ) := by
        push_cast; have _ := SC_ne_zero; field_simp
      rw [h2] at h1
      exact h1.trans (div_le_div_of_nonneg_right (div_le_cdiv _ SC_pos_int) SC_nonneg)
    let aReLo := 2 * w2r * SC + (cmul mu0Re mu0Im p1Re p1Im).1.lo +
      (cmul dMuRe dMuIm (Iv.sub p1Re (cmul hyRe hyIm p2Re p2Im).1)
        (Iv.sub p1Im (cmul hyRe hyIm p2Re p2Im).2)).1.lo
    have haRe_le : (aReLo : ℝ) / (SC : ℝ) ≤
        (2 * star w2 + mu0 * P1 + (E.escMu - mu0) * (P1 - hyC * P2)).re := by
      rw [Complex.add_re, Complex.add_re]
      have h2w : (2 * star w2).re = 2 * (w2r : ℝ) := by
        dsimp [w2]; simp [mkIntC]
      rw [h2w]
      have hrew : (aReLo : ℝ) / (SC : ℝ) =
          2 * (w2r : ℝ) + ((cmul mu0Re mu0Im p1Re p1Im).1.lo : ℝ) / (SC : ℝ) +
            ((cmul dMuRe dMuIm (Iv.sub p1Re (cmul hyRe hyIm p2Re p2Im).1)
              (Iv.sub p1Im (cmul hyRe hyIm p2Re p2Im).2)).1.lo : ℝ) / (SC : ℝ) := by
        dsimp [aReLo]; push_cast
        have _ := SC_ne_zero; field_simp
      rw [hrew]; linarith [hm0P1.1.1, hdmDiffP.1.1]
    let lhsLo := aReLo - arcDotHi byRe byIm yImIv - shiftLossHi
    have hlhs_le : (lhsLo : ℝ) / (SC : ℝ) ≤
        (cM * star w1 + c2 * star w2 + c1u * star w3).re := by
      rw [hid_cM, hid_cG, Complex.sub_re]
      have hexp : (lhsLo : ℝ) / (SC : ℝ) =
          (aReLo : ℝ) / (SC : ℝ) - (arcDotHi byRe byIm yImIv : ℝ) / (SC : ℝ) -
            (shiftLossHi : ℝ) / (SC : ℝ) := by
        dsimp [lhsLo]; push_cast; ring
      linarith [haRe_le, harcBy, hshift_le]
    exact cs3_int_contradiction E hhR_pos w1r w1i w2r w2i w3r w3i
      b1sHi b2Hi b1uHi odata.k1sHi k2Hi ctx.qIv.hi lhsLo
      hqIv.2 hB1s_le hB2_le hB1u_le hod.hk1s hK2_le hlhs_le hgt_raw

theorem checkInnerFuel_sound {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    {E : EscapeData hn z} {ctx : EvalCtx} {odata : OData}
    (hqIv : inIv ctx.qIv qVal) (hrIv : inIv ctx.rIv rVal) (hrIv_pos : 0 < ctx.rIv.lo)
    (homr2Iv : inIv ctx.omr2Iv (1 - rVal ^ 2))
    (hod : ODataValid E odata)
    {zeta uRe : ℝ}
    (hzeta0 : 0 ≤ zeta) (hzeta1 : zeta ≤ 1)
    (huRe0 : -1 ≤ uRe) (huRe1 : uRe ≤ 1)
    (hnorm_del : qVal ^ 2 - ‖E.escDelta‖ ^ 2 = (1 - zeta ^ 2) * E.P)
    (hre_del : E.escDelta.re = (1 - rVal ^ 2) * E.s + uRe * rVal * zeta * Real.sqrt E.P)
    (him_del : E.escDelta.im =
      Real.sqrt ((1 - rVal ^ 2) * (rVal * E.s - uRe * zeta * Real.sqrt E.P) ^ 2 +
        (1 - uRe ^ 2) * zeta ^ 2 * E.P)) :
    ∀ (fuel : Nat) (curW : Int × Int × Int × Int × Int × Int)
      (zIv uIv hIv yIv : Iv) (bs bs' : ByteStream),
      inIv zIv zeta → inIv uIv uRe → inIv hIv E.h → inIv yIv E.yUnit.im →
      checkInnerFuel ctx odata curW fuel zIv uIv hIv yIv bs = some bs' →
      False := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ _ _ h
      simp [checkInnerFuel] at h
  | succ fuel ih =>
      intro curW zIv uIv hIv yIv bs bs' hz hu hh hy hchk
      unfold checkInnerFuel at hchk
      cases hrb : bs.readByte with
      | none => rw [hrb] at hchk; simp at hchk
      | some p =>
          rcases p with ⟨tag, bs1⟩
          rw [hrb] at hchk
          dsimp only at hchk
          by_cases ht0 : tag == 0
          · simp only [ht0, ↓reduceIte] at hchk
            split_ifs at hchk with he
            · exact evalInnerYEmpty_sound hod hh hy he
          · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases ht1 : tag == 1
            · simp only [ht1, ↓reduceIte] at hchk
              cases hL : checkInnerFuel ctx odata curW fuel zIv.splitMid.1 uIv hIv yIv bs1 with
              | none => rw [hL] at hchk; simp at hchk
              | some bs2 =>
                  rw [hL] at hchk
                  rcases Iv.splitMid_sound hz with hzL | hzR
                  · exact ih _ _ _ _ _ _ _ hzL hu hh hy hL
                  · exact ih _ _ _ _ _ _ _ hzR hu hh hy hchk
            · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hchk
              by_cases ht2 : tag == 2
              · simp only [ht2, ↓reduceIte] at hchk
                cases hL : checkInnerFuel ctx odata curW fuel zIv uIv.splitMid.1 hIv yIv bs1 with
                | none => rw [hL] at hchk; simp at hchk
                | some bs2 =>
                    rw [hL] at hchk
                    rcases Iv.splitMid_sound hu with huL | huR
                    · exact ih _ _ _ _ _ _ _ hz huL hh hy hL
                    · exact ih _ _ _ _ _ _ _ hz huR hh hy hchk
              · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hchk
                by_cases ht3 : tag == 3
                · simp only [ht3, ↓reduceIte] at hchk
                  cases hL : checkInnerFuel ctx odata curW fuel zIv uIv hIv.splitMid.1 yIv bs1 with
                  | none => rw [hL] at hchk; simp at hchk
                  | some bs2 =>
                      rw [hL] at hchk
                      rcases Iv.splitMid_sound hh with hhL | hhR
                      · exact ih _ _ _ _ _ _ _ hz hu hhL hy hL
                      · exact ih _ _ _ _ _ _ _ hz hu hhR hy hchk
                · simp only [ht3, Bool.false_eq_true, ↓reduceIte] at hchk
                  by_cases ht4 : tag == 4
                  · simp only [ht4, ↓reduceIte] at hchk
                    cases hL : checkInnerFuel ctx odata curW fuel zIv uIv hIv yIv.splitMid.1 bs1 with
                    | none => rw [hL] at hchk; simp at hchk
                    | some bs2 =>
                        rw [hL] at hchk
                        rcases Iv.splitMid_sound hy with hyL | hyR
                        · exact ih _ _ _ _ _ _ _ hz hu hh hyL hL
                        · exact ih _ _ _ _ _ _ _ hz hu hh hyR hchk
                  · simp only [ht4, Bool.false_eq_true, ↓reduceIte] at hchk
                    by_cases ht5 : tag == 5
                    · simp only [ht5, ↓reduceIte] at hchk
                      cases hw : bs1.readWitness6 with
                      | none => rw [hw] at hchk; simp at hchk
                      | some wp =>
                          rcases wp with ⟨⟨w1r, w1i, w2r, w2i, w3r, w3i⟩, bs2⟩
                          rw [hw] at hchk
                          dsimp only at hchk
                          split_ifs at hchk with he
                          · exact evalInnerCs3_sound hqIv hrIv hrIv_pos homr2Iv
                              hod hzeta0 hzeta1 huRe0 huRe1
                              hnorm_del hre_del him_del hz hu hh hy he
                    · simp only [ht5, Bool.false_eq_true, ↓reduceIte] at hchk
                      by_cases ht6 : tag == 6
                      · simp only [ht6, ↓reduceIte] at hchk
                        cases hw : bs1.readWitness6 with
                        | none => rw [hw] at hchk; simp at hchk
                        | some wp =>
                            rcases wp with ⟨newW, bs2⟩
                            rw [hw] at hchk
                            exact ih newW _ _ _ _ _ _ hz hu hh hy hchk
                      · simp only [ht6, Bool.false_eq_true, ↓reduceIte] at hchk
                        by_cases ht7 : tag == 7
                        · simp only [ht7, ↓reduceIte] at hchk
                          rcases curW with ⟨w1r, w1i, w2r, w2i, w3r, w3i⟩
                          dsimp only at hchk
                          split_ifs at hchk with he
                          · exact evalInnerCs3_sound hqIv hrIv hrIv_pos homr2Iv
                              hod hzeta0 hzeta1 huRe0 huRe1
                              hnorm_del hre_del him_del hz hu hh hy he
                        · simp only [ht7, Bool.false_eq_true, ↓reduceIte] at hchk
                          simp at hchk


/-! ### Part 5: Outer 4D Evaluator (`evalOuter`), `checkOuterFuel`, and `checkShard` Soundness -/

theorem ctx_c100_61_sound : inIv mkEvalCtx.c100_61 (100 / 61 : ℝ) := by
  change inIv (Iv.const 100 61) (100 / 61 : ℝ)
  simpa using Iv.const_sound 100 (by decide : (0 : Int) < 61)

theorem ctx_c397_65_sound : inIv mkEvalCtx.c397_65 (397 / 65 : ℝ) := by
  change inIv (Iv.const 397 65) (397 / 65 : ℝ)
  simpa using Iv.const_sound 397 (by decide : (0 : Int) < 65)

theorem ctx_c3_2_sound : inIv mkEvalCtx.c3_2 (3 / 2 : ℝ) := by
  change inIv (Iv.const 3 2) (3 / 2 : ℝ)
  simpa using Iv.const_sound 3 (by decide : (0 : Int) < 2)

theorem ctx_c60_13_sound : inIv mkEvalCtx.c60_13 (60 / 13 : ℝ) := by
  change inIv (Iv.const 60 13) (60 / 13 : ℝ)
  simpa using Iv.const_sound 60 (by decide : (0 : Int) < 13)

theorem ctx_omTh1Hi0_sound : (2 / 5 : ℝ) ≤ (mkEvalCtx.omTh1Hi0 : ℝ) / (SC : ℝ) :=
  (show inIv (Iv.const 2 5) (2 / 5 : ℝ) by
    simpa using Iv.const_sound 2 (by decide : (0 : Int) < 5)).2

theorem ctx_omTh1Hi1_sound : (3 / 20 : ℝ) ≤ (mkEvalCtx.omTh1Hi1 : ℝ) / (SC : ℝ) :=
  (show inIv (Iv.const 3 20) (3 / 20 : ℝ) by
    simpa using Iv.const_sound 3 (by decide : (0 : Int) < 20)).2

theorem ctx_omTh1Hi2_sound : (1 / 20 : ℝ) ≤ (mkEvalCtx.omTh1Hi2 : ℝ) / (SC : ℝ) :=
  (show inIv (Iv.const 1 20) (1 / 20 : ℝ) by
    simpa using Iv.const_sound 1 (by decide : (0 : Int) < 20)).2

theorem ctx_omTh2Hi0_sound : (7 / 20 : ℝ) ≤ (mkEvalCtx.omTh2Hi0 : ℝ) / (SC : ℝ) :=
  (show inIv (Iv.const 7 20) (7 / 20 : ℝ) by
    simpa using Iv.const_sound 7 (by decide : (0 : Int) < 20)).2

theorem ctx_omTh2Hi1_sound : (3 / 25 : ℝ) ≤ (mkEvalCtx.omTh2Hi1 : ℝ) / (SC : ℝ) :=
  (show inIv (Iv.const 3 25) (3 / 25 : ℝ) by
    simpa using Iv.const_sound 3 (by decide : (0 : Int) < 25)).2

theorem ctx_cm2Iv_sound : inIv mkEvalCtx.cm2Iv (2 / (2 + rVal ^ 2)) := by
  have h : (2 / (2 + rVal ^ 2) : ℝ) =
      ((2 * (200 * 200) : Int) : ℝ) / ((2 * (200 * 200) + 139 * 139 : Int) : ℝ) := by
    unfold rVal; norm_num
  rw [h]; exact Iv.const_sound (2 * (200 * 200)) (by decide)

theorem ctx_bm2Iv_sound : inIv mkEvalCtx.bm2Iv (rVal ^ 2 / (2 + rVal ^ 2)) := by
  have h : (rVal ^ 2 / (2 + rVal ^ 2) : ℝ) =
      ((139 * 139 : Int) : ℝ) / ((2 * (200 * 200) + 139 * 139 : Int) : ℝ) := by
    unfold rVal; norm_num
  rw [h]; exact Iv.const_sound (139 * 139) (by decide)

theorem ctx_termX_and_coefSB_sound :
    (5 / 3 : ℝ) * coefXVal ≤ (mkEvalCtx.termXHi : ℝ) / (SC : ℝ) ∧
      coefSBVal ≤ (mkEvalCtx.coefSBHi : ℝ) / (SC : ℝ) := by
  let RbaseIv := Iv.const (200 * 200 + 139 * 139) (200 * 200)
  let c1gIv := Iv.const 1 6
  let c0gIv := Iv.add (Iv.add (Iv.sub (Iv.mul RbaseIv c1gIv) (Iv.pt SC)) (Iv.const 25 36))
    (Iv.const (101 * 101) (4 * (200 * 200)))
  let coefXIv := Iv.divPos c0gIv RbaseIv
  let coefSBIv := Iv.sub c1gIv coefXIv
  have hRb : inIv RbaseIv (1 + rVal ^ 2) := by
    have h : (1 + rVal ^ 2 : ℝ) =
        ((200 * 200 + 139 * 139 : Int) : ℝ) / ((200 * 200 : Int) : ℝ) := by
      unfold rVal; norm_num
    rw [h]; exact Iv.const_sound _ (by decide)
  have hRb_pos : 0 < RbaseIv.lo := by decide
  have hc1g : inIv c1gIv ((1 : ℝ) / 6) := by
    simpa using Iv.const_sound 1 (by decide : (0 : Int) < 6)
  have hc25 : inIv (Iv.const 25 36) ((25 : ℝ) / 36) := by
    simpa using Iv.const_sound 25 (by decide : (0 : Int) < 36)
  have hq4 : inIv (Iv.const (101 * 101) (4 * (200 * 200))) (qVal ^ 2 / 4) := by
    have h : (qVal ^ 2 / 4 : ℝ) =
        ((101 * 101 : Int) : ℝ) / ((4 * (200 * 200) : Int) : ℝ) := by
      unfold qVal; norm_num
    rw [h]; exact Iv.const_sound _ (by decide)
  have hc0g : inIv c0gIv
      ((((1 + rVal ^ 2) * ((1 : ℝ) / 6) - 1) + (25 : ℝ) / 36) + qVal ^ 2 / 4) :=
    Iv.add_sound (Iv.add_sound (Iv.sub_sound (Iv.mul_sound hRb hc1g) Iv.pt_SC_sound) hc25) hq4
  have hcoefX : inIv coefXIv coefXVal := by
    have heq : ((((1 + rVal ^ 2) * ((1 : ℝ) / 6) - 1) + (25 : ℝ) / 36) + qVal ^ 2 / 4) /
        (1 + rVal ^ 2) = coefXVal := by
      unfold coefXVal qVal rVal; norm_num
    rw [← heq]; exact Iv.divPos_sound hc0g hRb hRb_pos
  have hcoefSB : inIv coefSBIv coefSBVal := Iv.sub_sound hc1g hcoefX
  refine ⟨?_, hcoefSB.2⟩
  change (5 / 3 : ℝ) * coefXVal ≤ (cdiv (5 * coefXIv.hi) 3 : ℝ) / (SC : ℝ)
  calc (5 / 3 : ℝ) * coefXVal
      ≤ (5 / 3 : ℝ) * ((coefXIv.hi : ℝ) / (SC : ℝ)) :=
        mul_le_mul_of_nonneg_left hcoefX.2 (by norm_num)
    _ = (((5 * coefXIv.hi : Int) : ℝ) / ((3 : Int) : ℝ)) / (SC : ℝ) := by push_cast; ring
    _ ≤ (cdiv (5 * coefXIv.hi) 3 : ℝ) / (SC : ℝ) :=
        div_le_div_of_nonneg_right (div_le_cdiv (5 * coefXIv.hi) (by decide)) SC_nonneg

/-! ### Fixed-Point Scaling and `[0, SC]` Sub-Interval Helpers -/

theorem cdiv_mul_SC_sound {x y : ℝ} {a b : Int}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ (a : ℝ) / (SC : ℝ)) (hy : y ≤ (b : ℝ) / (SC : ℝ)) :
    x * y ≤ (cdiv (a * b) SC : ℝ) / (SC : ℝ) := by
  have h1 : x * y ≤ ((a : ℝ) / (SC : ℝ)) * ((b : ℝ) / (SC : ℝ)) :=
    mul_le_mul hx hy hy0 (hx0.trans hx)
  have h2 : ((a : ℝ) / (SC : ℝ)) * ((b : ℝ) / (SC : ℝ)) =
      (((a * b : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ) := by
    push_cast; have _ := SC_ne_zero; field_simp
  rw [h2] at h1
  exact h1.trans (div_le_div_of_nonneg_right (div_le_cdiv (a * b) SC_pos_int) SC_nonneg)

theorem fdiv_mul_SC_sound {x y : ℝ} {a b : Int}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hx : (a : ℝ) / (SC : ℝ) ≤ x) (hy : (b : ℝ) / (SC : ℝ) ≤ y) :
    (fdiv (a * b) SC : ℝ) / (SC : ℝ) ≤ x * y := by
  have haR : 0 ≤ (a : ℝ) / (SC : ℝ) := div_nonneg (by exact_mod_cast ha0) SC_nonneg
  have hbR : 0 ≤ (b : ℝ) / (SC : ℝ) := div_nonneg (by exact_mod_cast hb0) SC_nonneg
  have h1 : (fdiv (a * b) SC : ℝ) / (SC : ℝ) ≤ (((a * b : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ) :=
    div_le_div_of_nonneg_right (fdiv_le_div (a * b) SC_pos_int) SC_nonneg
  have h2 : (((a * b : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ) =
      ((a : ℝ) / (SC : ℝ)) * ((b : ℝ) / (SC : ℝ)) := by
    push_cast; have _ := SC_ne_zero; field_simp
  rw [h2] at h1
  exact h1.trans (mul_le_mul hx hy hbR (haR.trans hx))

theorem cdiv_div_SC_sound {x y : ℝ} {a b : Int}
    (hx0 : 0 ≤ x) (hb0 : 0 < b)
    (hx : x ≤ (a : ℝ) / (SC : ℝ)) (hy : (b : ℝ) / (SC : ℝ) ≤ y) :
    x / y ≤ (cdiv (a * SC) b : ℝ) / (SC : ℝ) := by
  have hbR : 0 < (b : ℝ) / (SC : ℝ) := div_pos (by exact_mod_cast hb0) SC_pos
  have hy_pos : 0 < y := lt_of_lt_of_le hbR hy
  have h1 : x / y ≤ ((a : ℝ) / (SC : ℝ)) / ((b : ℝ) / (SC : ℝ)) := by
    calc x / y ≤ ((a : ℝ) / (SC : ℝ)) / y := div_le_div_of_nonneg_right hx hy_pos.le
      _ ≤ ((a : ℝ) / (SC : ℝ)) / ((b : ℝ) / (SC : ℝ)) :=
        div_le_div_of_nonneg_left (hx0.trans hx) hbR hy
  have h2 : ((a : ℝ) / (SC : ℝ)) / ((b : ℝ) / (SC : ℝ)) =
      (((a * SC : Int) : ℝ) / (b : ℝ)) / (SC : ℝ) := by
    push_cast; have _ := SC_ne_zero; have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb0.ne'
    field_simp [hb_ne]
  rw [h2] at h1
  exact h1.trans (div_le_div_of_nonneg_right (div_le_cdiv (a * SC) hb0) SC_nonneg)

theorem fdiv_div_SC_sound {x y : ℝ} {a b : Int}
    (ha0 : 0 ≤ a) (hy0 : 0 < y)
    (hx : (a : ℝ) / (SC : ℝ) ≤ x) (hy : y ≤ (b : ℝ) / (SC : ℝ)) :
    (fdiv (a * SC) b : ℝ) / (SC : ℝ) ≤ x / y := by
  have hbR : 0 < (b : ℝ) / (SC : ℝ) := lt_of_lt_of_le hy0 hy
  have hb0 : 0 < b := by
    have : (0 : ℝ) < (b : ℝ) := (div_pos_iff_of_pos_right SC_pos).1 hbR
    exact_mod_cast this
  have haR : 0 ≤ (a : ℝ) / (SC : ℝ) := div_nonneg (by exact_mod_cast ha0) SC_nonneg
  have h1 : (fdiv (a * SC) b : ℝ) / (SC : ℝ) ≤ (((a * SC : Int) : ℝ) / (b : ℝ)) / (SC : ℝ) :=
    div_le_div_of_nonneg_right (fdiv_le_div (a * SC) hb0) SC_nonneg
  have h2 : (((a * SC : Int) : ℝ) / (b : ℝ)) / (SC : ℝ) =
      ((a : ℝ) / (SC : ℝ)) / ((b : ℝ) / (SC : ℝ)) := by
    push_cast; have _ := SC_ne_zero; have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast hb0.ne'
    field_simp [hb_ne]
  rw [h2] at h1
  refine h1.trans ?_
  calc ((a : ℝ) / (SC : ℝ)) / ((b : ℝ) / (SC : ℝ))
      ≤ ((a : ℝ) / (SC : ℝ)) / y := div_le_div_of_nonneg_left haR hy0 hy
    _ ≤ x / y := div_le_div_of_nonneg_right hx hy0.le

theorem isqrtHi_SC_sound {x : ℝ} {a : Int}
    (hx : x ≤ (a : ℝ) / (SC : ℝ)) :
    Real.sqrt x ≤ (isqrtHi (a * SC) : ℝ) / (SC : ℝ) := by
  by_cases hx0 : x ≤ 0
  · rw [Real.sqrt_eq_zero_of_nonpos hx0]
    exact div_nonneg (by exact_mod_cast (isqrtHi_sound _).1) SC_nonneg
  · have hx_pos : 0 < x := lt_of_not_ge hx0
    rw [le_div_iff₀ SC_pos]
    have hprod : (Real.sqrt x * (SC : ℝ)) ^ 2 ≤ ((a * SC : Int) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hx_pos.le, Int.cast_mul]
      have hm := (le_div_iff₀ SC_pos).1 hx
      nlinarith [SC_pos]
    exact (Real.le_sqrt_of_sq_le hprod).trans (isqrtHi_sound _).2

theorem nonneg_of_div_SC_ge {x : ℝ} {a : Int} (hx0 : 0 ≤ x) (hx : x ≤ (a : ℝ) / (SC : ℝ)) :
    0 ≤ a := by
  have h : (0 : ℝ) ≤ (a : ℝ) := (le_div_iff₀ SC_pos).1 (hx0.trans hx) |> fun h => by linarith
  exact_mod_cast h

def Iv.in01 (a : Iv) : Prop :=
  0 ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.hi ≤ SC

theorem Iv.in01_splitMid {a : Iv} (ha : Iv.in01 a) :
    Iv.in01 (a.splitMid).1 ∧ Iv.in01 (a.splitMid).2 := by
  obtain ⟨h0, hle, h1⟩ := ha
  unfold Iv.splitMid Iv.in01 fdiv
  dsimp only
  refine ⟨⟨h0, by omega, by omega⟩, ⟨by omega, by omega, h1⟩⟩

theorem Iv.lo_le_splitMid {a : Iv} (hle : a.lo ≤ a.hi) :
    a.lo ≤ (a.splitMid).1.lo ∧ a.lo ≤ (a.splitMid).2.lo := by
  unfold Iv.splitMid fdiv
  dsimp only
  exact ⟨le_rfl, by omega⟩

theorem Iv.mul_in01_bounds {a b : Iv} (ha : Iv.in01 a) (hb0 : 0 ≤ b.lo) (hble : b.lo ≤ b.hi) :
    0 ≤ (Iv.mul a b).lo ∧ (Iv.mul a b).hi ≤ b.hi := by
  obtain ⟨ha0, hale, ha1⟩ := ha
  unfold Iv.mul min4 max4
  dsimp only
  have hp1 : 0 ≤ a.lo * b.lo := mul_nonneg ha0 hb0
  have hp2 : a.lo * b.lo ≤ a.lo * b.hi := mul_le_mul_of_nonneg_left hble ha0
  have hp3 : a.lo * b.lo ≤ a.hi * b.lo := mul_le_mul_of_nonneg_right hale hb0
  have hp4 : a.hi * b.lo ≤ a.hi * b.hi := mul_le_mul_of_nonneg_left hble (ha0.trans hale)
  have hp24 : a.lo * b.hi ≤ a.hi * b.hi := mul_le_mul_of_nonneg_right hale (hb0.trans hble)
  have hmin : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) =
      a.lo * b.lo := by omega
  have hmax : max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) =
      a.hi * b.hi := by omega
  rw [hmin, hmax]
  refine ⟨?_, ?_⟩
  · unfold fdiv; exact Int.ediv_nonneg hp1 SC_pos_int.le
  · have hle_sc : a.hi * b.hi ≤ b.hi * SC := by
      have := mul_le_mul_of_nonneg_right ha1 (hb0.trans hble)
      linarith
    have hc : cdiv (a.hi * b.hi) SC ≤ b.hi := by
      unfold cdiv
      have : -(b.hi * SC) ≤ -(a.hi * b.hi) := by omega
      have hd : (-(b.hi * SC)) / SC ≤ (-(a.hi * b.hi)) / SC :=
        Int.ediv_le_ediv SC_pos_int this
      have hex : (-(b.hi * SC)) / SC = -b.hi := by
        rw [show -(b.hi * SC) = (-b.hi) * SC by ring, Int.mul_ediv_cancel _ SC_pos_int.ne']
      omega
    exact hc

/-! ### Soundness of Multi-Band AM–GM Tables (`getBstarHi`, `refineVRoot`, `getB2Hi`) -/

private theorem amgm_phi_le {xiHi m p : Int}
    (hxi : xiVal ≤ (xiHi : ℝ) / (SC : ℝ)) (hm : 0 < m)
    (hp : cdiv (xiHi * SC) m + cdiv m 2 ≤ p) :
    xiVal / ((m : ℝ) / (SC : ℝ)) + ((m : ℝ) / (SC : ℝ)) / 2 ≤ (p : ℝ) / (SC : ℝ) ∧ 0 ≤ p := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hM_pos : 0 < (m : ℝ) / (SC : ℝ) := div_pos hmR SC_pos
  have h1 : xiVal / ((m : ℝ) / (SC : ℝ)) ≤ (cdiv (xiHi * SC) m : ℝ) / (SC : ℝ) := by
    calc xiVal / ((m : ℝ) / (SC : ℝ))
        ≤ ((xiHi : ℝ) / (SC : ℝ)) / ((m : ℝ) / (SC : ℝ)) :=
          div_le_div_of_nonneg_right hxi hM_pos.le
      _ = (((xiHi * SC : Int) : ℝ) / (m : ℝ)) / (SC : ℝ) := by
          push_cast; have _ := SC_ne_zero; field_simp [hmR.ne']
      _ ≤ (cdiv (xiHi * SC) m : ℝ) / (SC : ℝ) :=
          div_le_div_of_nonneg_right (div_le_cdiv (xiHi * SC) hm) SC_nonneg
  have h2 : ((m : ℝ) / (SC : ℝ)) / 2 ≤ (cdiv m 2 : ℝ) / (SC : ℝ) := by
    calc ((m : ℝ) / (SC : ℝ)) / 2
        = ((m : ℝ) / ((2 : Int) : ℝ)) / (SC : ℝ) := by push_cast; ring
      _ ≤ (cdiv m 2 : ℝ) / (SC : ℝ) :=
          div_le_div_of_nonneg_right (div_le_cdiv m (by decide)) SC_nonneg
  have hsum : xiVal / ((m : ℝ) / (SC : ℝ)) + ((m : ℝ) / (SC : ℝ)) / 2 ≤ (p : ℝ) / (SC : ℝ) := by
    calc xiVal / ((m : ℝ) / (SC : ℝ)) + ((m : ℝ) / (SC : ℝ)) / 2
        ≤ (cdiv (xiHi * SC) m : ℝ) / (SC : ℝ) + (cdiv m 2 : ℝ) / (SC : ℝ) := add_le_add h1 h2
      _ = ((cdiv (xiHi * SC) m + cdiv m 2 : Int) : ℝ) / (SC : ℝ) := by push_cast; ring
      _ ≤ (p : ℝ) / (SC : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hp) SC_nonneg
  have hnn : 0 ≤ xiVal / ((m : ℝ) / (SC : ℝ)) + ((m : ℝ) / (SC : ℝ)) / 2 := by
    positivity [xiVal_pos, hM_pos]
  exact ⟨hsum, nonneg_of_div_SC_ge hnn hsum⟩

private theorem amgm_band_le {num denCoef a b mug nug m : Int}
    (hden : 0 < denCoef * (mug * a + nug * b))
    (hm : cdiv (num * SC) (denCoef * (mug * a + nug * b)) ≤ m) :
    (num : ℝ) ≤ (denCoef : ℝ) * ((m : ℝ) / (SC : ℝ)) *
      ((a : ℝ) * (mug : ℝ) + (b : ℝ) * (nug : ℝ)) := by
  let D := denCoef * (mug * a + nug * b)
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hden
  have hc := le_cdiv_mul (num * SC) hden
  have hmR : (cdiv (num * SC) D : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmul : ((num * SC : Int) : ℝ) ≤ (m : ℝ) * (D : ℝ) :=
    hc.trans (mul_le_mul_of_nonneg_right hmR hDR.le)
  have hrew : (denCoef : ℝ) * ((m : ℝ) / (SC : ℝ)) *
      ((a : ℝ) * (mug : ℝ) + (b : ℝ) * (nug : ℝ)) * (SC : ℝ) = (m : ℝ) * (D : ℝ) := by
    dsimp [D]; push_cast; have _ := SC_ne_zero; field_simp
  have hmul2 : (num : ℝ) * (SC : ℝ) ≤
      ((denCoef : ℝ) * ((m : ℝ) / (SC : ℝ)) *
        ((a : ℝ) * (mug : ℝ) + (b : ℝ) * (nug : ℝ))) * (SC : ℝ) := by
    push_cast at hmul; linarith
  exact le_of_mul_le_mul_right hmul2 SC_pos

theorem mkAmgm1Entry_sound {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E : EscapeData hn z)
    {minM xiHi kapLo mug nug : Int}
    (hminM : 0 < minM) (hxi : xiVal ≤ (xiHi : ℝ) / (SC : ℝ))
    (hkap0 : 0 ≤ kapLo) (hkap : (kapLo : ℝ) / (SC : ℝ) ≤ kapVal)
    (hmug : 0 ≤ mug) (hnug : 0 < nug)
    {base dVeffHi emDvHi vh mVs1 mVs2 mVs3 dVshLo : Int}
    (hbase : rVal / (E.k : ℝ) ≤ (base : ℝ) / (SC : ℝ))
    (hdVeff : E.dVeff ≤ (dVeffHi : ℝ) / (SC : ℝ))
    (hemDv : (1 - E.rho) * E.e ≤ (emDvHi : ℝ) / (SC : ℝ))
    (hvh : E.v ≤ (vh : ℝ) / (SC : ℝ))
    (hm1 : min E.v ((2 / 5 : ℝ) * E.s) ≤ (mVs1 : ℝ) / (SC : ℝ))
    (hm2 : min E.v ((3 / 20 : ℝ) * E.s) ≤ (mVs2 : ℝ) / (SC : ℝ))
    (hm3 : min E.v ((1 / 20 : ℝ) * E.s) ≤ (mVs3 : ℝ) / (SC : ℝ))
    (hdVsh0 : 0 ≤ dVshLo)
    (hdVsh : (dVshLo : ℝ) / (SC : ℝ) ≤ max 0 (E.dV - E.t / (E.k : ℝ))) :
    let e := mkAmgm1Entry minM xiHi kapLo mug nug
    rVal / (E.k : ℝ) + E.L1 ≤
      ((base + e.mug * dVeffHi + e.nug * emDvHi + cdiv (e.phi0 * vh) SC +
        cdiv (e.dphi1 * mVs1) SC + cdiv (e.dphi2 * mVs2) SC + cdiv (e.dphi3 * mVs3) SC -
        fdiv (e.kapDiv2M3 * dVshLo) SC : Int) : ℝ) / (SC : ℝ) := by
  unfold mkAmgm1Entry
  dsimp only
  set m0 := max minM (cdiv (3 * SC) (mug * 2 + nug * 3))
  set p0 := cdiv (xiHi * SC) m0 + cdiv m0 2
  set m1 := max m0 (cdiv (17 * SC) (mug * 3 + nug * 17))
  set p1 := max p0 (cdiv (xiHi * SC) m1 + cdiv m1 2)
  set m2 := max m1 (cdiv (19 * SC) (mug * 1 + nug * 19))
  set p2 := max p1 (cdiv (xiHi * SC) m2 + cdiv m2 2)
  set m3 := max m2 (cdiv (1 * SC) (mug * 0 + nug * 1))
  set p3 := max p2 (cdiv (xiHi * SC) m3 + cdiv m3 2)
  have hm0_pos : 0 < m0 := lt_of_lt_of_le hminM (le_max_left _ _)
  have hm01 : m0 ≤ m1 := le_max_left _ _
  have hm12 : m1 ≤ m2 := le_max_left _ _
  have hm23 : m2 ≤ m3 := le_max_left _ _
  have hm1_pos : 0 < m1 := lt_of_lt_of_le hm0_pos hm01
  have hm2_pos : 0 < m2 := lt_of_lt_of_le hm1_pos hm12
  have hm3_pos : 0 < m3 := lt_of_lt_of_le hm2_pos hm23
  have hp01 : p0 ≤ p1 := le_max_left _ _
  have hp12 : p1 ≤ p2 := le_max_left _ _
  have hp23 : p2 ≤ p3 := le_max_left _ _
  obtain ⟨hphi0, hp0_nn⟩ := amgm_phi_le hxi hm0_pos (le_refl p0)
  obtain ⟨hphi1, _⟩ := amgm_phi_le hxi hm1_pos (le_max_right p0 _)
  obtain ⟨hphi2, _⟩ := amgm_phi_le hxi hm2_pos (le_max_right p1 _)
  obtain ⟨hphi3, _⟩ := amgm_phi_le hxi hm3_pos (le_max_right p2 _)
  have hb0 : (3 : ℝ) ≤ ((m0 : ℝ) / (SC : ℝ)) * (2 * (mug : ℝ) + 3 * (nug : ℝ)) := by
    have hle : cdiv (3 * SC) (1 * (mug * 2 + nug * 3)) ≤ m0 := by
      rw [one_mul]; exact le_max_right _ _
    simpa [one_mul] using amgm_band_le (num := 3) (denCoef := 1) (a := 2) (b := 3) (by omega) hle
  have hb1 : (17 : ℝ) ≤ ((m1 : ℝ) / (SC : ℝ)) * (3 * (mug : ℝ) + 17 * (nug : ℝ)) := by
    have hle : cdiv (17 * SC) (1 * (mug * 3 + nug * 17)) ≤ m1 := by
      rw [one_mul]; exact le_max_right _ _
    simpa [one_mul] using amgm_band_le (num := 17) (denCoef := 1) (a := 3) (b := 17) (by omega) hle
  have hb2 : (19 : ℝ) ≤ ((m2 : ℝ) / (SC : ℝ)) * ((mug : ℝ) + 19 * (nug : ℝ)) := by
    have hle : cdiv (19 * SC) (1 * (mug * 1 + nug * 19)) ≤ m2 := by
      rw [one_mul]; exact le_max_right _ _
    simpa [one_mul] using amgm_band_le (num := 19) (denCoef := 1) (a := 1) (b := 19) (by omega) hle
  have hb3 : (1 : ℝ) ≤ ((m3 : ℝ) / (SC : ℝ)) * (nug : ℝ) := by
    have hle : cdiv (1 * SC) (1 * (mug * 0 + nug * 1)) ≤ m3 := by
      rw [Int.one_mul (mug * 0 + nug * 1)]; exact le_max_right _ _
    simpa [one_mul] using amgm_band_le (num := 1) (denCoef := 1) (a := 0) (b := 1) (by omega) hle
  have hamgm := E.L1_le_amgm4
    (mug := (mug : ℝ)) (nug := (nug : ℝ))
    (M0 := (m0 : ℝ) / (SC : ℝ)) (M1 := (m1 : ℝ) / (SC : ℝ))
    (M2 := (m2 : ℝ) / (SC : ℝ)) (M3 := (m3 : ℝ) / (SC : ℝ))
    (phi0 := (p0 : ℝ) / (SC : ℝ)) (phi1 := (p1 : ℝ) / (SC : ℝ))
    (phi2 := (p2 : ℝ) / (SC : ℝ)) (phi3 := (p3 : ℝ) / (SC : ℝ))
    (by exact_mod_cast hmug) (by exact_mod_cast hnug)
    (div_pos (by exact_mod_cast hm0_pos) SC_pos)
    (div_le_div_of_nonneg_right (by exact_mod_cast hm01) SC_nonneg)
    (div_le_div_of_nonneg_right (by exact_mod_cast hm12) SC_nonneg)
    (div_le_div_of_nonneg_right (by exact_mod_cast hm23) SC_nonneg)
    (div_le_div_of_nonneg_right (by exact_mod_cast hp01) SC_nonneg)
    (div_le_div_of_nonneg_right (by exact_mod_cast hp12) SC_nonneg)
    (div_le_div_of_nonneg_right (by exact_mod_cast hp23) SC_nonneg)
    hphi0 hphi1 hphi2 hphi3 hb0 hb1 hb2 hb3
  have ht_mug : (mug : ℝ) * E.dVeff ≤ ((mug * dVeffHi : Int) : ℝ) / (SC : ℝ) := by
    have := mul_le_mul_of_nonneg_left hdVeff (by exact_mod_cast hmug : (0 : ℝ) ≤ (mug : ℝ))
    push_cast; linarith [show (mug : ℝ) * ((dVeffHi : ℝ) / (SC : ℝ)) = ((mug : ℝ) * (dVeffHi : ℝ)) / (SC : ℝ) by ring]
  have ht_nug : (nug : ℝ) * ((1 - E.rho) * E.e) ≤ ((nug * emDvHi : Int) : ℝ) / (SC : ℝ) := by
    have := mul_le_mul_of_nonneg_left hemDv (by exact_mod_cast hnug.le : (0 : ℝ) ≤ (nug : ℝ))
    push_cast; linarith [show (nug : ℝ) * ((emDvHi : ℝ) / (SC : ℝ)) = ((nug : ℝ) * (emDvHi : ℝ)) / (SC : ℝ) by ring]
  have ht_p0 : ((p0 : ℝ) / (SC : ℝ)) * E.v ≤ (cdiv (p0 * vh) SC : ℝ) / (SC : ℝ) :=
    cdiv_mul_SC_sound (div_nonneg (by exact_mod_cast hp0_nn) SC_nonneg) E.v_pos.le le_rfl hvh
  have hmin1_nn : 0 ≤ min E.v ((2 / 5 : ℝ) * E.s) := le_min E.v_pos.le (by positivity [E.s_pos])
  have hmin2_nn : 0 ≤ min E.v ((3 / 20 : ℝ) * E.s) := le_min E.v_pos.le (by positivity [E.s_pos])
  have hmin3_nn : 0 ≤ min E.v ((1 / 20 : ℝ) * E.s) := le_min E.v_pos.le (by positivity [E.s_pos])
  have ht_p1 : ((p1 : ℝ) / (SC : ℝ) - (p0 : ℝ) / (SC : ℝ)) * min E.v ((2 / 5 : ℝ) * E.s) ≤
      (cdiv ((p1 - p0) * mVs1) SC : ℝ) / (SC : ℝ) := by
    have hd : (p1 : ℝ) / (SC : ℝ) - (p0 : ℝ) / (SC : ℝ) = ((p1 - p0 : Int) : ℝ) / (SC : ℝ) := by
      push_cast; ring
    rw [hd]
    exact cdiv_mul_SC_sound (div_nonneg (by exact_mod_cast sub_nonneg.2 hp01) SC_nonneg)
      hmin1_nn le_rfl hm1
  have ht_p2 : ((p2 : ℝ) / (SC : ℝ) - (p1 : ℝ) / (SC : ℝ)) * min E.v ((3 / 20 : ℝ) * E.s) ≤
      (cdiv ((p2 - p1) * mVs2) SC : ℝ) / (SC : ℝ) := by
    have hd : (p2 : ℝ) / (SC : ℝ) - (p1 : ℝ) / (SC : ℝ) = ((p2 - p1 : Int) : ℝ) / (SC : ℝ) := by
      push_cast; ring
    rw [hd]
    exact cdiv_mul_SC_sound (div_nonneg (by exact_mod_cast sub_nonneg.2 hp12) SC_nonneg)
      hmin2_nn le_rfl hm2
  have ht_p3 : ((p3 : ℝ) / (SC : ℝ) - (p2 : ℝ) / (SC : ℝ)) * min E.v ((1 / 20 : ℝ) * E.s) ≤
      (cdiv ((p3 - p2) * mVs3) SC : ℝ) / (SC : ℝ) := by
    have hd : (p3 : ℝ) / (SC : ℝ) - (p2 : ℝ) / (SC : ℝ) = ((p3 - p2 : Int) : ℝ) / (SC : ℝ) := by
      push_cast; ring
    rw [hd]
    exact cdiv_mul_SC_sound (div_nonneg (by exact_mod_cast sub_nonneg.2 hp23) SC_nonneg)
      hmin3_nn le_rfl hm3
  set kd := fdiv (kapLo * SC) (2 * m3)
  have hkd_nn : 0 ≤ kd := by
    dsimp [kd]; unfold fdiv
    exact Int.ediv_nonneg (mul_nonneg hkap0 SC_pos_int.le) (by omega)
  have hkd_le : (kd : ℝ) / (SC : ℝ) ≤ kapVal / (2 * ((m3 : ℝ) / (SC : ℝ))) := by
    have h2m3_pos : 0 < 2 * m3 := by omega
    have h2m3R_pos : (0 : ℝ) < ((2 * m3 : Int) : ℝ) := by exact_mod_cast h2m3_pos
    calc (kd : ℝ) / (SC : ℝ)
        ≤ (((kapLo * SC : Int) : ℝ) / ((2 * m3 : Int) : ℝ)) / (SC : ℝ) :=
          div_le_div_of_nonneg_right (fdiv_le_div (kapLo * SC) h2m3_pos) SC_nonneg
      _ = ((kapLo : ℝ) / (SC : ℝ)) / (2 * ((m3 : ℝ) / (SC : ℝ))) := by
          push_cast; have _ := SC_ne_zero; field_simp [h2m3R_pos.ne']
      _ ≤ kapVal / (2 * ((m3 : ℝ) / (SC : ℝ))) :=
          div_le_div_of_nonneg_right hkap (by positivity [hm3_pos, SC_pos])
  have ht_kap : (fdiv (kd * dVshLo) SC : ℝ) / (SC : ℝ) ≤
      (kapVal / (2 * ((m3 : ℝ) / (SC : ℝ)))) * max 0 (E.dV - E.t / (E.k : ℝ)) :=
    fdiv_mul_SC_sound hkd_nn hdVsh0 hkd_le hdVsh
  push_cast
  have hexp : ((base : ℝ) + (mug : ℝ) * (dVeffHi : ℝ) + (nug : ℝ) * (emDvHi : ℝ) +
      (cdiv (p0 * vh) SC : ℝ) + (cdiv ((p1 - p0) * mVs1) SC : ℝ) +
      (cdiv ((p2 - p1) * mVs2) SC : ℝ) + (cdiv ((p3 - p2) * mVs3) SC : ℝ) -
      (fdiv (kd * dVshLo) SC : ℝ)) / (SC : ℝ) =
      (base : ℝ) / (SC : ℝ) + ((mug * dVeffHi : Int) : ℝ) / (SC : ℝ) +
      ((nug * emDvHi : Int) : ℝ) / (SC : ℝ) + (cdiv (p0 * vh) SC : ℝ) / (SC : ℝ) +
      (cdiv ((p1 - p0) * mVs1) SC : ℝ) / (SC : ℝ) +
      (cdiv ((p2 - p1) * mVs2) SC : ℝ) / (SC : ℝ) +
      (cdiv ((p3 - p2) * mVs3) SC : ℝ) / (SC : ℝ) -
      (fdiv (kd * dVshLo) SC : ℝ) / (SC : ℝ) := by
    push_cast; ring
  linarith

theorem getBstarHi_sound {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E : EscapeData hn z)
    {tIv sIv dVIv dVeffIv emDvIv : Iv} {invkHi vh : Int}
    (ht : inIv tIv E.t) (hs : inIv sIv E.s) (hdV : inIv dVIv E.dV)
    (hdVeff : inIv dVeffIv E.dVeff) (hemDv : inIv emDvIv ((1 - E.rho) * E.e))
    (hinvk : 1 / (E.k : ℝ) ≤ (invkHi : ℝ) / (SC : ℝ))
    (hvh : E.v ≤ (vh : ℝ) / (SC : ℝ)) :
    rVal / (E.k : ℝ) + E.L1 ≤
        (((getBstarHi mkEvalCtx tIv sIv dVIv dVeffIv emDvIv invkHi vh).1 : Int) : ℝ) / (SC : ℝ) ∧
      E.R1Sum ≤
        (((getBstarHi mkEvalCtx tIv sIv dVIv dVeffIv emDvIv invkHi vh).2 : Int) : ℝ) / (SC : ℝ) ∧
      0 ≤ (getBstarHi mkEvalCtx tIv sIv dVIv dVeffIv emDvIv invkHi vh).2 := by
  unfold getBstarHi
  dsimp only
  set dVshLo := max 0 (dVIv.lo - cdiv (tIv.hi * invkHi) SC)
  have hdVsh0 : 0 ≤ dVshLo := le_max_left _ _
  have hinvk_pos : 0 < 1 / (E.k : ℝ) := one_div_pos.2 E.kR_pos
  have hdVsh : (dVshLo : ℝ) / (SC : ℝ) ≤ max 0 (E.dV - E.t / (E.k : ℝ)) := by
    rw [div_le_iff₀ SC_pos]
    have ht_invk : E.t / (E.k : ℝ) ≤ (cdiv (tIv.hi * invkHi) SC : ℝ) / (SC : ℝ) := by
      rw [div_eq_mul_one_div]
      exact cdiv_mul_SC_sound E.t_pos.le hinvk_pos.le ht.2 hinvk
    have hsub : (dVIv.lo : ℝ) / (SC : ℝ) - (cdiv (tIv.hi * invkHi) SC : ℝ) / (SC : ℝ) ≤
        max 0 (E.dV - E.t / (E.k : ℝ)) :=
      (sub_le_sub hdV.1 ht_invk).trans (le_max_right _ _)
    have hsub_sc : ((dVIv.lo - cdiv (tIv.hi * invkHi) SC : Int) : ℝ) ≤
        max 0 (E.dV - E.t / (E.k : ℝ)) * (SC : ℝ) := by
      have h1 : ((dVIv.lo - cdiv (tIv.hi * invkHi) SC : Int) : ℝ) / (SC : ℝ) ≤
          max 0 (E.dV - E.t / (E.k : ℝ)) := by
        push_cast; rwa [sub_div]
      exact (div_le_iff₀ SC_pos).1 h1
    dsimp only [dVshLo]; push_cast at hsub_sc ⊢
    exact max_le (mul_nonneg (le_max_left _ _) SC_nonneg) hsub_sc
  set remNHi := max 0 (cdiv (2 * mkEvalCtx.xiIv.hi * vh) SC + 2 * emDvIv.hi -
    fdiv (mkEvalCtx.kapIv.lo * dVshLo) SC)
  have hrem0 : 0 ≤ remNHi := le_max_left _ _
  have hrem : E.R1Sum ≤ (remNHi : ℝ) / (SC : ℝ) := by
    have h2xi_v : 2 * xiVal * E.v ≤ (cdiv (2 * mkEvalCtx.xiIv.hi * vh) SC : ℝ) / (SC : ℝ) := by
      have h2xi : 2 * xiVal ≤ ((2 * mkEvalCtx.xiIv.hi : Int) : ℝ) / (SC : ℝ) := by
        push_cast; rw [mul_div_assoc]; linarith [ctx_xiIv_sound.2]
      exact cdiv_mul_SC_sound (by positivity [xiVal_pos]) E.v_pos.le h2xi hvh
    have hkap_lo0 : 0 ≤ mkEvalCtx.kapIv.lo := by decide
    have hkap_dV : (fdiv (mkEvalCtx.kapIv.lo * dVshLo) SC : ℝ) / (SC : ℝ) ≤
        kapVal * max 0 (E.dV - E.t / (E.k : ℝ)) :=
      fdiv_mul_SC_sound hkap_lo0 hdVsh0 ctx_kapIv_sound.1 hdVsh
    have h1 : E.R1Sum ≤ ((cdiv (2 * mkEvalCtx.xiIv.hi * vh) SC + 2 * emDvIv.hi -
        fdiv (mkEvalCtx.kapIv.lo * dVshLo) SC : Int) : ℝ) / (SC : ℝ) := by
      have hexp : ((cdiv (2 * mkEvalCtx.xiIv.hi * vh) SC + 2 * emDvIv.hi -
          fdiv (mkEvalCtx.kapIv.lo * dVshLo) SC : Int) : ℝ) / (SC : ℝ) =
          (cdiv (2 * mkEvalCtx.xiIv.hi * vh) SC : ℝ) / (SC : ℝ) +
          2 * ((emDvIv.hi : ℝ) / (SC : ℝ)) -
          (fdiv (mkEvalCtx.kapIv.lo * dVshLo) SC : ℝ) / (SC : ℝ) := by
        push_cast; ring
      linarith [E.R1Sum_le, h2xi_v, hemDv.2, hkap_dV]
    exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 _) SC_nonneg)
  set base := cdiv (mkEvalCtx.rIv.hi * invkHi) SC
  have hbase : rVal / (E.k : ℝ) ≤ (base : ℝ) / (SC : ℝ) := by
    rw [div_eq_mul_one_div]
    exact cdiv_mul_SC_sound rVal_pos.le hinvk_pos.le ctx_rIv_sound.2 hinvk
  set csHi := base + isqrtHi (cdiv (vh * remNHi) SC * SC)
  have hR1_nn : 0 ≤ E.R1Sum :=
    mul_nonneg (one_div_nonneg.2 E.kA_pos.le)
      (Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _)
        (E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega)).le)
  have hcs : rVal / (E.k : ℝ) + E.L1 ≤ (csHi : ℝ) / (SC : ℝ) := by
    have hvR1 : E.v * E.R1Sum ≤ (cdiv (vh * remNHi) SC : ℝ) / (SC : ℝ) :=
      cdiv_mul_SC_sound E.v_pos.le hR1_nn hvh hrem
    have hL1 := E.L1_le_cs.trans (isqrtHi_SC_sound hvR1)
    dsimp [csHi]; push_cast; rw [add_div]
    exact add_le_add hbase hL1
  set mVs1 := min vh (cdiv (mkEvalCtx.omTh1Hi0 * sIv.hi) SC)
  set mVs2 := min vh (cdiv (mkEvalCtx.omTh1Hi1 * sIv.hi) SC)
  set mVs3 := min vh (cdiv (mkEvalCtx.omTh1Hi2 * sIv.hi) SC)
  have hm1 : min E.v ((2 / 5 : ℝ) * E.s) ≤ (mVs1 : ℝ) / (SC : ℝ) := by
    rw [le_div_iff₀ SC_pos]; dsimp only [mVs1]; push_cast
    exact le_min ((le_div_iff₀ SC_pos).1 ((min_le_left _ _).trans hvh))
      ((le_div_iff₀ SC_pos).1 ((min_le_right _ _).trans
        (cdiv_mul_SC_sound (by norm_num) E.s_pos.le ctx_omTh1Hi0_sound hs.2)))
  have hm2 : min E.v ((3 / 20 : ℝ) * E.s) ≤ (mVs2 : ℝ) / (SC : ℝ) := by
    rw [le_div_iff₀ SC_pos]; dsimp only [mVs2]; push_cast
    exact le_min ((le_div_iff₀ SC_pos).1 ((min_le_left _ _).trans hvh))
      ((le_div_iff₀ SC_pos).1 ((min_le_right _ _).trans
        (cdiv_mul_SC_sound (by norm_num) E.s_pos.le ctx_omTh1Hi1_sound hs.2)))
  have hm3 : min E.v ((1 / 20 : ℝ) * E.s) ≤ (mVs3 : ℝ) / (SC : ℝ) := by
    rw [le_div_iff₀ SC_pos]; dsimp only [mVs3]; push_cast
    exact le_min ((le_div_iff₀ SC_pos).1 ((min_le_left _ _).trans hvh))
      ((le_div_iff₀ SC_pos).1 ((min_le_right _ _).trans
        (cdiv_mul_SC_sound (by norm_num) E.s_pos.le ctx_omTh1Hi2_sound hs.2)))
  have hent_sound : ∀ e ∈ mkEvalCtx.amgm1,
      rVal / (E.k : ℝ) + E.L1 ≤
        ((base + e.mug * dVeffIv.hi + e.nug * emDvIv.hi + cdiv (e.phi0 * vh) SC +
          cdiv (e.dphi1 * mVs1) SC + cdiv (e.dphi2 * mVs2) SC + cdiv (e.dphi3 * mVs3) SC -
          fdiv (e.kapDiv2M3 * dVshLo) SC : Int) : ℝ) / (SC : ℝ) := by
    intro e he
    change e ∈ ([0, 2, 6, 16, 36] : List Int).flatMap (fun mug =>
      ([1, 3, 8, 18] : List Int).map (fun nug =>
        mkAmgm1Entry (ivSqrtNN (Iv.mul (Iv.pt (2 * SC)) mkEvalCtx.xiIv)).hi
          mkEvalCtx.xiIv.hi mkEvalCtx.kapIv.lo mug nug)) at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨mug, hmug_mem, he_map⟩
    rw [List.mem_map] at he_map
    rcases he_map with ⟨nug, hnug_mem, rfl⟩
    have hmug0 : 0 ≤ mug := by simp at hmug_mem; omega
    have hnug0 : 0 < nug := by simp at hnug_mem; omega
    have hminM_pos : 0 < (ivSqrtNN (Iv.mul (Iv.pt (2 * SC)) mkEvalCtx.xiIv)).hi := by decide
    have hkap_lo0 : 0 ≤ mkEvalCtx.kapIv.lo := by decide
    exact mkAmgm1Entry_sound E hminM_pos ctx_xiIv_sound.2 hkap_lo0 ctx_kapIv_sound.1
      hmug0 hnug0 hbase hdVeff.2 hemDv.2 hvh hm1 hm2 hm3 hdVsh0 hdVsh
  have hfold : ∀ (es : List Amgm1Entry) (best : Int),
      (∀ e ∈ es, rVal / (E.k : ℝ) + E.L1 ≤
        ((base + e.mug * dVeffIv.hi + e.nug * emDvIv.hi + cdiv (e.phi0 * vh) SC +
          cdiv (e.dphi1 * mVs1) SC + cdiv (e.dphi2 * mVs2) SC + cdiv (e.dphi3 * mVs3) SC -
          fdiv (e.kapDiv2M3 * dVshLo) SC : Int) : ℝ) / (SC : ℝ)) →
      rVal / (E.k : ℝ) + E.L1 ≤ (best : ℝ) / (SC : ℝ) →
      rVal / (E.k : ℝ) + E.L1 ≤
        (foldAmgm1 base dVeffIv.hi emDvIv.hi vh mVs1 mVs2 mVs3 dVshLo es best : ℝ) / (SC : ℝ) := by
    intro es
    induction es with
    | nil => intro best _ hb; simpa [foldAmgm1] using hb
    | cons e rest ih =>
        intro best hall hb
        unfold foldAmgm1
        refine ih _ (fun x hx => hall x (List.mem_cons_of_mem e hx)) ?_
        split_ifs
        · exact hall e List.mem_cons_self
        · exact hb
  exact ⟨hfold mkEvalCtx.amgm1 csHi hent_sound hcs, hrem, hrem0⟩

theorem refineVRoot_sound {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E : EscapeData hn z)
    {tIv sIv dVIv dVeffIv emDvIv : Iv} {invkHi : Int}
    (hdV_lo0 : 0 ≤ dVIv.lo)
    (ht : inIv tIv E.t) (hs : inIv sIv E.s) (hdV : inIv dVIv E.dV)
    (hdVeff : inIv dVeffIv E.dVeff) (hemDv : inIv emDvIv ((1 - E.rho) * E.e))
    (hinvk : 1 / (E.k : ℝ) ≤ (invkHi : ℝ) / (SC : ℝ)) :
    ∀ (steps : Nat) (vlo vhi : Int),
      0 ≤ vlo → (vlo : ℝ) / (SC : ℝ) ≤ E.v → E.v ≤ (vhi : ℝ) / (SC : ℝ) →
      let (rlo, rhi) := refineVRoot mkEvalCtx tIv sIv dVIv dVeffIv emDvIv invkHi steps vlo vhi
      0 ≤ rlo ∧ (rlo : ℝ) / (SC : ℝ) ≤ E.v ∧ E.v ≤ (rhi : ℝ) / (SC : ℝ) := by
  have htau_id : (rVal + 1 / rVal) * E.v = 1 + E.dV / rVal - E.tau := by
    rw [E.tau_eq_m1_sub_rv, E.m1_eq]
    have hr_ne := rVal_pos.ne'
    field_simp [hr_ne]; ring
  intro steps
  induction steps with
  | zero =>
      intro vlo vhi hv0 hlo hhi
      simpa [refineVRoot] using ⟨hv0, hlo, hhi⟩
  | succ k ih =>
      intro vlo vhi hv0 hlo hhi
      unfold refineVRoot
      dsimp only
      obtain ⟨hbh, _, _⟩ := getBstarHi_sound E ht hs hdV hdVeff hemDv hinvk hhi
      set bh := (getBstarHi mkEvalCtx tIv sIv dVIv dVeffIv emDvIv invkHi vhi).1
      have htau_abs : |E.tau| ≤ (bh : ℝ) / (SC : ℝ) := E.abs_tau_le_invk.trans hbh
      obtain ⟨htau_ge, htau_le⟩ := abs_le.1 htau_abs
      have hdV_div_lo : (fdiv (dVIv.lo * SC) mkEvalCtx.rIv.hi : ℝ) / (SC : ℝ) ≤ E.dV / rVal :=
        fdiv_div_SC_sound hdV_lo0 rVal_pos hdV.1 ctx_rIv_sound.2
      have hdV_nn : 0 ≤ E.dV :=
        (div_nonneg (by unfold rVal; norm_num) E.A_pos.le).trans E.dV_bounds.1
      have hdV_div_hi : E.dV / rVal ≤ (cdiv (dVIv.hi * SC) mkEvalCtx.rIv.lo : ℝ) / (SC : ℝ) :=
        cdiv_div_SC_sound hdV_nn ctx_rIv_lo_pos hdV.2 ctx_rIv_sound.1
      set numLo := SC + fdiv (dVIv.lo * SC) mkEvalCtx.rIv.hi - bh
      set numHi := SC + cdiv (dVIv.hi * SC) mkEvalCtx.rIv.lo + bh
      have hnumLo_le : (numLo : ℝ) / (SC : ℝ) ≤ (rVal + 1 / rVal) * E.v := by
        have hexp : (numLo : ℝ) / (SC : ℝ) =
            1 + (fdiv (dVIv.lo * SC) mkEvalCtx.rIv.hi : ℝ) / (SC : ℝ) - (bh : ℝ) / (SC : ℝ) := by
          dsimp [numLo]; push_cast; have _ := SC_ne_zero; field_simp
        linarith
      have hnumHi_ge : (rVal + 1 / rVal) * E.v ≤ (numHi : ℝ) / (SC : ℝ) := by
        have hexp : (numHi : ℝ) / (SC : ℝ) =
            1 + (cdiv (dVIv.hi * SC) mkEvalCtx.rIv.lo : ℝ) / (SC : ℝ) + (bh : ℝ) / (SC : ℝ) := by
          dsimp [numHi]; push_cast; have _ := SC_ne_zero; field_simp
        linarith
      have hrP_pos : 0 < rVal + 1 / rVal := by positivity [rVal_pos]
      set vlo' := max vlo (fdiv (numLo * SC) mkEvalCtx.rPlusInvr.hi)
      set vhi' := min vhi (cdiv (numHi * SC) mkEvalCtx.rPlusInvr.lo)
      have hvlo'_nn : 0 ≤ vlo' := hv0.trans (le_max_left _ _)
      have hvlo'_le : (vlo' : ℝ) / (SC : ℝ) ≤ E.v := by
        by_cases hnl : 0 ≤ numLo
        · have hf : (fdiv (numLo * SC) mkEvalCtx.rPlusInvr.hi : ℝ) / (SC : ℝ) ≤ E.v := by
            have h1 := fdiv_div_SC_sound hnl hrP_pos hnumLo_le ctx_rPlusInvr_sound.2
            have h2 : ((rVal + 1 / rVal) * E.v) / (rVal + 1 / rVal) = E.v :=
              mul_div_cancel_left₀ E.v hrP_pos.ne'
            rwa [h2] at h1
          rw [div_le_iff₀ SC_pos]; dsimp only [vlo']; push_cast
          exact max_le ((div_le_iff₀ SC_pos).1 hlo) ((div_le_iff₀ SC_pos).1 hf)
        · have hnl_neg : numLo ≤ 0 := by omega
          have hrP_hi_pos : 0 < mkEvalCtx.rPlusInvr.hi := by decide
          have hf_np : fdiv (numLo * SC) mkEvalCtx.rPlusInvr.hi ≤ 0 := by
            have hm := fdiv_mul_le (numLo * SC) hrP_hi_pos
            have hprod_np : ((numLo * SC : Int) : ℝ) ≤ 0 := by
              push_cast; exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hnl_neg) SC_nonneg
            have hrP_hiR : (0 : ℝ) < (mkEvalCtx.rPlusInvr.hi : ℝ) := by exact_mod_cast hrP_hi_pos
            have hleR : (fdiv (numLo * SC) mkEvalCtx.rPlusInvr.hi : ℝ) ≤ 0 :=
              nonpos_of_mul_nonpos_left (hm.trans hprod_np) hrP_hiR
            exact_mod_cast hleR
          have heq : vlo' = vlo := max_eq_left (hf_np.trans hv0)
          rwa [heq]
      have hvhi'_ge : E.v ≤ (vhi' : ℝ) / (SC : ℝ) := by
        have hc : E.v ≤ (cdiv (numHi * SC) mkEvalCtx.rPlusInvr.lo : ℝ) / (SC : ℝ) := by
          have h1 := cdiv_div_SC_sound (mul_pos hrP_pos E.v_pos).le ctx_rPlusInvr_lo_pos
            hnumHi_ge ctx_rPlusInvr_sound.1
          have h2 : ((rVal + 1 / rVal) * E.v) / (rVal + 1 / rVal) = E.v :=
            mul_div_cancel_left₀ E.v hrP_pos.ne'
          rwa [h2] at h1
        rw [le_div_iff₀ SC_pos]; dsimp only [vhi']; push_cast
        exact le_min ((le_div_iff₀ SC_pos).1 hhi) ((le_div_iff₀ SC_pos).1 hc)
      exact ih vlo' vhi' hvlo'_nn hvlo'_le hvhi'_ge

theorem mkAmgm2Entry_sound {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E : EscapeData hn z)
    {minM xiHi mug nug : Int}
    (hminM : 0 < minM) (hxi : xiVal ≤ (xiHi : ℝ) / (SC : ℝ))
    (hmug : 0 ≤ mug) (hnug : 0 < nug)
    {base dVeffHi emDvHi v1Hi mVs1 mVs2 : Int}
    (hbase : rVal * (E.s - E.v) / (E.k : ℝ) ≤ (base : ℝ) / (SC : ℝ))
    (hdVeff : E.dVeff ≤ (dVeffHi : ℝ) / (SC : ℝ))
    (hemDv : (1 - E.rho) * E.e ≤ (emDvHi : ℝ) / (SC : ℝ))
    (hv1 : E.v1 ≤ (v1Hi : ℝ) / (SC : ℝ))
    (hm1 : min E.v1 ((7 / 20 : ℝ) * E.s) ≤ (mVs1 : ℝ) / (SC : ℝ))
    (hm2 : min E.v1 ((3 / 25 : ℝ) * E.s) ≤ (mVs2 : ℝ) / (SC : ℝ)) :
    let e := mkAmgm2Entry minM xiHi mug nug
    rVal * (E.s - E.v) / (E.k : ℝ) + E.L2 ≤
      ((base + e.mug * dVeffHi + e.nug * emDvHi + cdiv (e.phi0 * v1Hi) SC +
        cdiv (e.dphi1 * mVs1) SC + cdiv (e.dphi2 * mVs2) SC : Int) : ℝ) / (SC : ℝ) := by
  unfold mkAmgm2Entry
  dsimp only
  set m0 := max minM (cdiv (13 * 13 * SC) (20 * (mug * 7 + nug * 13)))
  set p0 := cdiv (xiHi * SC) m0 + cdiv m0 2
  set m1 := max m0 (cdiv (22 * 22 * SC) (25 * (mug * 3 + nug * 22)))
  set p1 := max p0 (cdiv (xiHi * SC) m1 + cdiv m1 2)
  set m2 := max m1 (cdiv (1 * 1 * SC) (1 * (mug * 0 + nug * 1)))
  set p2 := max p1 (cdiv (xiHi * SC) m2 + cdiv m2 2)
  have hm0_pos : 0 < m0 := lt_of_lt_of_le hminM (le_max_left _ _)
  have hm01 : m0 ≤ m1 := le_max_left _ _
  have hm12 : m1 ≤ m2 := le_max_left _ _
  have hm1_pos : 0 < m1 := lt_of_lt_of_le hm0_pos hm01
  have hm2_pos : 0 < m2 := lt_of_lt_of_le hm1_pos hm12
  have hp01 : p0 ≤ p1 := le_max_left _ _
  have hp12 : p1 ≤ p2 := le_max_left _ _
  obtain ⟨hphi0, hp0_nn⟩ := amgm_phi_le hxi hm0_pos (le_refl p0)
  obtain ⟨hphi1, _⟩ := amgm_phi_le hxi hm1_pos (le_max_right p0 _)
  obtain ⟨hphi2, _⟩ := amgm_phi_le hxi hm2_pos (le_max_right p1 _)
  have hb0 : (169 : ℝ) ≤ 20 * ((m0 : ℝ) / (SC : ℝ)) * (7 * (mug : ℝ) + 13 * (nug : ℝ)) := by
    have hle : cdiv (169 * SC) (20 * (mug * 7 + nug * 13)) ≤ m0 := le_max_right _ _
    simpa using amgm_band_le (num := 169) (denCoef := 20) (a := 7) (b := 13) (by omega) hle
  have hb1 : (484 : ℝ) ≤ 25 * ((m1 : ℝ) / (SC : ℝ)) * (3 * (mug : ℝ) + 22 * (nug : ℝ)) := by
    have hle : cdiv (484 * SC) (25 * (mug * 3 + nug * 22)) ≤ m1 := le_max_right _ _
    simpa using amgm_band_le (num := 484) (denCoef := 25) (a := 3) (b := 22) (by omega) hle
  have hb2 : (1 : ℝ) ≤ ((m2 : ℝ) / (SC : ℝ)) * (nug : ℝ) := by
    have hle : cdiv (1 * SC) (1 * (mug * 0 + nug * 1)) ≤ m2 := le_max_right _ _
    simpa [one_mul] using amgm_band_le (num := 1) (denCoef := 1) (a := 0) (b := 1) (by omega) hle
  have hamgm := E.L2_le_amgm3
    (mug := (mug : ℝ)) (nug := (nug : ℝ))
    (M0 := (m0 : ℝ) / (SC : ℝ)) (M1 := (m1 : ℝ) / (SC : ℝ)) (M2 := (m2 : ℝ) / (SC : ℝ))
    (phi0 := (p0 : ℝ) / (SC : ℝ)) (phi1 := (p1 : ℝ) / (SC : ℝ)) (phi2 := (p2 : ℝ) / (SC : ℝ))
    (by exact_mod_cast hmug) (by exact_mod_cast hnug)
    (div_pos (by exact_mod_cast hm0_pos) SC_pos)
    (div_le_div_of_nonneg_right (by exact_mod_cast hm01) SC_nonneg)
    (div_le_div_of_nonneg_right (by exact_mod_cast hm12) SC_nonneg)
    (div_le_div_of_nonneg_right (by exact_mod_cast hp01) SC_nonneg)
    (div_le_div_of_nonneg_right (by exact_mod_cast hp12) SC_nonneg)
    hphi0 hphi1 hphi2 hb0 hb1 hb2
  have ht_mug : (mug : ℝ) * E.dVeff ≤ ((mug * dVeffHi : Int) : ℝ) / (SC : ℝ) := by
    have := mul_le_mul_of_nonneg_left hdVeff (by exact_mod_cast hmug : (0 : ℝ) ≤ (mug : ℝ))
    push_cast; linarith [show (mug : ℝ) * ((dVeffHi : ℝ) / (SC : ℝ)) = ((mug : ℝ) * (dVeffHi : ℝ)) / (SC : ℝ) by ring]
  have ht_nug : (nug : ℝ) * ((1 - E.rho) * E.e) ≤ ((nug * emDvHi : Int) : ℝ) / (SC : ℝ) := by
    have := mul_le_mul_of_nonneg_left hemDv (by exact_mod_cast hnug.le : (0 : ℝ) ≤ (nug : ℝ))
    push_cast; linarith [show (nug : ℝ) * ((emDvHi : ℝ) / (SC : ℝ)) = ((nug : ℝ) * (emDvHi : ℝ)) / (SC : ℝ) by ring]
  have ht_p0 : ((p0 : ℝ) / (SC : ℝ)) * E.v1 ≤ (cdiv (p0 * v1Hi) SC : ℝ) / (SC : ℝ) :=
    cdiv_mul_SC_sound (div_nonneg (by exact_mod_cast hp0_nn) SC_nonneg) E.v1_nonneg le_rfl hv1
  have hmin1_nn : 0 ≤ min E.v1 ((7 / 20 : ℝ) * E.s) := le_min E.v1_nonneg (by positivity [E.s_pos])
  have hmin2_nn : 0 ≤ min E.v1 ((3 / 25 : ℝ) * E.s) := le_min E.v1_nonneg (by positivity [E.s_pos])
  have ht_p1 : ((p1 : ℝ) / (SC : ℝ) - (p0 : ℝ) / (SC : ℝ)) * min E.v1 ((7 / 20 : ℝ) * E.s) ≤
      (cdiv ((p1 - p0) * mVs1) SC : ℝ) / (SC : ℝ) := by
    have hd : (p1 : ℝ) / (SC : ℝ) - (p0 : ℝ) / (SC : ℝ) = ((p1 - p0 : Int) : ℝ) / (SC : ℝ) := by
      push_cast; ring
    rw [hd]
    exact cdiv_mul_SC_sound (div_nonneg (by exact_mod_cast sub_nonneg.2 hp01) SC_nonneg)
      hmin1_nn le_rfl hm1
  have ht_p2 : ((p2 : ℝ) / (SC : ℝ) - (p1 : ℝ) / (SC : ℝ)) * min E.v1 ((3 / 25 : ℝ) * E.s) ≤
      (cdiv ((p2 - p1) * mVs2) SC : ℝ) / (SC : ℝ) := by
    have hd : (p2 : ℝ) / (SC : ℝ) - (p1 : ℝ) / (SC : ℝ) = ((p2 - p1 : Int) : ℝ) / (SC : ℝ) := by
      push_cast; ring
    rw [hd]
    exact cdiv_mul_SC_sound (div_nonneg (by exact_mod_cast sub_nonneg.2 hp12) SC_nonneg)
      hmin2_nn le_rfl hm2
  push_cast
  have hexp : ((base : ℝ) + (mug : ℝ) * (dVeffHi : ℝ) + (nug : ℝ) * (emDvHi : ℝ) +
      (cdiv (p0 * v1Hi) SC : ℝ) + (cdiv ((p1 - p0) * mVs1) SC : ℝ) +
      (cdiv ((p2 - p1) * mVs2) SC : ℝ)) / (SC : ℝ) =
      (base : ℝ) / (SC : ℝ) + ((mug * dVeffHi : Int) : ℝ) / (SC : ℝ) +
      ((nug * emDvHi : Int) : ℝ) / (SC : ℝ) + (cdiv (p0 * v1Hi) SC : ℝ) / (SC : ℝ) +
      (cdiv ((p1 - p0) * mVs1) SC : ℝ) / (SC : ℝ) +
      (cdiv ((p2 - p1) * mVs2) SC : ℝ) / (SC : ℝ) := by
    push_cast; ring
  linarith

theorem getB2Hi_sound {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E : EscapeData hn z)
    {sIv dVeffIv emDvIv : Iv} {svHi invkHi v1Hi : Int}
    (hs : inIv sIv E.s) (hdVeff : inIv dVeffIv E.dVeff)
    (hemDv : inIv emDvIv ((1 - E.rho) * E.e))
    (hsv : E.s - E.v ≤ (svHi : ℝ) / (SC : ℝ))
    (hinvk : 1 / (E.k : ℝ) ≤ (invkHi : ℝ) / (SC : ℝ))
    (hv1 : E.v1 ≤ (v1Hi : ℝ) / (SC : ℝ)) :
    |E.m2 - rVal * E.v1| ≤ (getB2Hi mkEvalCtx sIv dVeffIv emDvIv svHi invkHi v1Hi : ℝ) / (SC : ℝ) := by
  unfold getB2Hi
  dsimp only
  have hsv_nn : 0 ≤ E.s - E.v := sub_nonneg.2 E.v_le_s
  have hinvk_pos : 0 < 1 / (E.k : ℝ) := one_div_pos.2 E.kR_pos
  set base := cdiv (cdiv (mkEvalCtx.rIv.hi * svHi) SC * invkHi) SC
  have hbase : rVal * (E.s - E.v) / (E.k : ℝ) ≤ (base : ℝ) / (SC : ℝ) := by
    rw [div_eq_mul_one_div]
    have hrsv : rVal * (E.s - E.v) ≤ (cdiv (mkEvalCtx.rIv.hi * svHi) SC : ℝ) / (SC : ℝ) :=
      cdiv_mul_SC_sound rVal_pos.le hsv_nn ctx_rIv_sound.2 hsv
    exact cdiv_mul_SC_sound (mul_nonneg rVal_pos.le hsv_nn) hinvk_pos.le hrsv hinvk
  set csHi := base + isqrtHi (cdiv (v1Hi * (cdiv (2 * mkEvalCtx.xiIv.hi * v1Hi) SC + 2 * emDvIv.hi)) SC * SC)
  have hcs : rVal * (E.s - E.v) / (E.k : ℝ) + E.L2 ≤ (csHi : ℝ) / (SC : ℝ) := by
    have h2xi_v1 : 2 * xiVal * E.v1 ≤ (cdiv (2 * mkEvalCtx.xiIv.hi * v1Hi) SC : ℝ) / (SC : ℝ) := by
      have h2xi : 2 * xiVal ≤ ((2 * mkEvalCtx.xiIv.hi : Int) : ℝ) / (SC : ℝ) := by
        push_cast; rw [mul_div_assoc]; linarith [ctx_xiIv_sound.2]
      exact cdiv_mul_SC_sound (by positivity [xiVal_pos]) E.v1_nonneg h2xi hv1
    have hinner_nn : 0 ≤ 2 * xiVal * E.v1 + 2 * (1 - E.rho) * E.e :=
      add_nonneg (mul_nonneg (by positivity [xiVal_pos]) E.v1_nonneg)
        (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 E.rho_mem.2)) E.e_bounds.1)
    have hinner : 2 * xiVal * E.v1 + 2 * (1 - E.rho) * E.e ≤
        ((cdiv (2 * mkEvalCtx.xiIv.hi * v1Hi) SC + 2 * emDvIv.hi : Int) : ℝ) / (SC : ℝ) := by
      push_cast; rw [add_div, mul_div_assoc]; linarith [h2xi_v1, hemDv.2]
    have hprod : E.v1 * (2 * xiVal * E.v1 + 2 * (1 - E.rho) * E.e) ≤
        (cdiv (v1Hi * (cdiv (2 * mkEvalCtx.xiIv.hi * v1Hi) SC + 2 * emDvIv.hi)) SC : ℝ) / (SC : ℝ) :=
      cdiv_mul_SC_sound E.v1_nonneg hinner_nn hv1 hinner
    have hL2 := E.L2_le_cs.trans (isqrtHi_SC_sound hprod)
    dsimp [csHi]; push_cast; rw [add_div]
    exact add_le_add hbase hL2
  set mVs1 := min v1Hi (cdiv (mkEvalCtx.omTh2Hi0 * sIv.hi) SC)
  set mVs2 := min v1Hi (cdiv (mkEvalCtx.omTh2Hi1 * sIv.hi) SC)
  have hm1 : min E.v1 ((7 / 20 : ℝ) * E.s) ≤ (mVs1 : ℝ) / (SC : ℝ) := by
    rw [le_div_iff₀ SC_pos]; dsimp only [mVs1]; push_cast
    exact le_min ((le_div_iff₀ SC_pos).1 ((min_le_left _ _).trans hv1))
      ((le_div_iff₀ SC_pos).1 ((min_le_right _ _).trans
        (cdiv_mul_SC_sound (by norm_num) E.s_pos.le ctx_omTh2Hi0_sound hs.2)))
  have hm2 : min E.v1 ((3 / 25 : ℝ) * E.s) ≤ (mVs2 : ℝ) / (SC : ℝ) := by
    rw [le_div_iff₀ SC_pos]; dsimp only [mVs2]; push_cast
    exact le_min ((le_div_iff₀ SC_pos).1 ((min_le_left _ _).trans hv1))
      ((le_div_iff₀ SC_pos).1 ((min_le_right _ _).trans
        (cdiv_mul_SC_sound (by norm_num) E.s_pos.le ctx_omTh2Hi1_sound hs.2)))
  have hent_sound : ∀ e ∈ mkEvalCtx.amgm2,
      rVal * (E.s - E.v) / (E.k : ℝ) + E.L2 ≤
        ((base + e.mug * dVeffIv.hi + e.nug * emDvIv.hi + cdiv (e.phi0 * v1Hi) SC +
          cdiv (e.dphi1 * mVs1) SC + cdiv (e.dphi2 * mVs2) SC : Int) : ℝ) / (SC : ℝ) := by
    intro e he
    change e ∈ ([0, 2, 8, 20] : List Int).flatMap (fun mug =>
      ([1, 4, 10] : List Int).map (fun nug =>
        mkAmgm2Entry (ivSqrtNN (Iv.mul (Iv.pt (2 * SC)) mkEvalCtx.xiIv)).hi
          mkEvalCtx.xiIv.hi mug nug)) at he
    rw [List.mem_flatMap] at he
    rcases he with ⟨mug, hmug_mem, he_map⟩
    rw [List.mem_map] at he_map
    rcases he_map with ⟨nug, hnug_mem, rfl⟩
    have hmug0 : 0 ≤ mug := by simp at hmug_mem; omega
    have hnug0 : 0 < nug := by simp at hnug_mem; omega
    have hminM_pos : 0 < (ivSqrtNN (Iv.mul (Iv.pt (2 * SC)) mkEvalCtx.xiIv)).hi := by decide
    exact mkAmgm2Entry_sound E hminM_pos ctx_xiIv_sound.2 hmug0 hnug0
      hbase hdVeff.2 hemDv.2 hv1 hm1 hm2
  have hfold : ∀ (es : List Amgm2Entry) (best : Int),
      (∀ e ∈ es, rVal * (E.s - E.v) / (E.k : ℝ) + E.L2 ≤
        ((base + e.mug * dVeffIv.hi + e.nug * emDvIv.hi + cdiv (e.phi0 * v1Hi) SC +
          cdiv (e.dphi1 * mVs1) SC + cdiv (e.dphi2 * mVs2) SC : Int) : ℝ) / (SC : ℝ)) →
      rVal * (E.s - E.v) / (E.k : ℝ) + E.L2 ≤ (best : ℝ) / (SC : ℝ) →
      rVal * (E.s - E.v) / (E.k : ℝ) + E.L2 ≤
        (foldAmgm2 base dVeffIv.hi emDvIv.hi v1Hi mVs1 mVs2 es best : ℝ) / (SC : ℝ) := by
    intro es
    induction es with
    | nil => intro best _ hb; simpa [foldAmgm2] using hb
    | cons e rest ih =>
        intro best hall hb
        unfold foldAmgm2
        refine ih _ (fun x hx => hall x (List.mem_cons_of_mem e hx)) ?_
        split_ifs
        · exact hall e List.mem_cons_self
        · exact hb
  exact E.abs_m2_sub_rv1_le.trans (hfold mkEvalCtx.amgm2 csHi hent_sound hcs)


/-! ### `evalOuter_sound`, `checkOuterFuel_sound`, and `checkShard_sound` -/

theorem refineVRoot_hi_le (ctx : EvalCtx) (tIv sIv dVIv dVeffIv emDvIv : Iv) (invkHi : Int) :
    ∀ (steps : Nat) (a b : Int),
      (refineVRoot ctx tIv sIv dVIv dVeffIv emDvIv invkHi steps a b).2 ≤ b := by
  intro st
  induction st with
  | zero => intro a b; simp [refineVRoot]
  | succ k ih =>
      intro a b; unfold refineVRoot; dsimp only
      exact (ih _ _).trans (min_le_left _ _)

theorem Iv.sq_lo_nonneg (a : Iv) : 0 ≤ (Iv.sq a).lo := by
  unfold Iv.sq
  split_ifs with h1 h2
  · unfold fdiv; exact Int.ediv_nonneg (mul_nonneg h1 h1) SC_pos_int.le
  · unfold fdiv
    have : 0 ≤ a.hi * a.hi := mul_nonneg_of_nonpos_of_nonpos h2 h2
    exact Int.ediv_nonneg this SC_pos_int.le
  · exact le_rfl

theorem Iv.mul_nonneg_exact {a b : Iv}
    (ha0 : 0 ≤ a.lo) (hale : a.lo ≤ a.hi) (hb0 : 0 ≤ b.lo) (hble : b.lo ≤ b.hi) :
    (Iv.mul a b).lo = fdiv (a.lo * b.lo) SC ∧ (Iv.mul a b).hi = cdiv (a.hi * b.hi) SC ∧
      0 ≤ (Iv.mul a b).lo := by
  unfold Iv.mul min4 max4
  dsimp only
  have hp1 : 0 ≤ a.lo * b.lo := mul_nonneg ha0 hb0
  have hp2 : a.lo * b.lo ≤ a.lo * b.hi := mul_le_mul_of_nonneg_left hble ha0
  have hp3 : a.lo * b.lo ≤ a.hi * b.lo := mul_le_mul_of_nonneg_right hale hb0
  have hp4 : a.hi * b.lo ≤ a.hi * b.hi := mul_le_mul_of_nonneg_left hble (ha0.trans hale)
  have hp24 : a.lo * b.hi ≤ a.hi * b.hi := mul_le_mul_of_nonneg_right hale (hb0.trans hble)
  have hmin : min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) =
      a.lo * b.lo := by omega
  have hmax : max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) =
      a.hi * b.hi := by omega
  rw [hmin, hmax]
  refine ⟨rfl, rfl, ?_⟩
  unfold fdiv; exact Int.ediv_nonneg hp1 SC_pos_int.le

theorem cdiv_mono_num {a1 a2 b : Int} (ha : a1 ≤ a2) (hb : 0 < b) :
    cdiv a1 b ≤ cdiv a2 b := by
  unfold cdiv
  have : -a2 ≤ -a1 := by omega
  have hd := Int.ediv_le_ediv hb this
  omega

private theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] {a b : α} (hc : c) :
    (if c then a else b) = a := by
  split_ifs; rfl

private theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] {a b : α} (hc : ¬ c) :
    (if c then a else b) = b := by
  split_ifs; rfl

set_option maxHeartbeats 800000 in
theorem evalOuter_sound {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E : EscapeData hn z)
    {uIv wIv rhoIv vRawIv : Iv}
    (hu01 : Iv.in01 uIv) (hw01 : Iv.in01 wIv) (hrho01 : Iv.in01 rhoIv)
    (hu : inIv uIv (E.t / tMaxVal))
    (hw : inIv wIv E.w)
    (hrho : inIv rhoIv E.rho)
    (hvRaw : inIv vRawIv E.v) :
    (evalOuter mkEvalCtx uIv wIv rhoIv vRawIv = .pruned → False) ∧
      (1000000000 ≤ vRawIv.lo →
        ∀ odata, evalOuter mkEvalCtx uIv wIv rhoIv vRawIv = .ok odata →
          ODataValid E odata) := by
  unfold evalOuter
  generalize (5 : Nat) = steps5
  dsimp only
  set tIv := Iv.mul uIv mkEvalCtx.tMaxIv
  have ht : inIv tIv E.t := by
    have heq : E.t = (E.t / tMaxVal) * tMaxVal := by
      have htMax_ne : (tMaxVal : ℝ) ≠ 0 := by unfold tMaxVal; norm_num
      exact (div_mul_cancel₀ E.t htMax_ne).symm
    rw [heq]; exact Iv.mul_sound hu ctx_tMaxIv_sound
  have ht_bounds : 0 ≤ tIv.lo ∧ tIv.hi ≤ mkEvalCtx.tMaxIv.hi :=
    Iv.mul_in01_bounds hu01 (by decide) (by decide)
  have ht_le : tIv.lo ≤ tIv.hi := Iv.lo_le_hi_of_inIv ht
  set sIv := Iv.add mkEvalCtx.rIv tIv
  have hs : inIv sIv E.s := by
    rw [E.s_eq]; exact Iv.add_sound ctx_rIv_sound ht
  set rsIv := Iv.mul mkEvalCtx.rIv sIv
  have hrs : inIv rsIv (rVal * E.s) := Iv.mul_sound ctx_rIv_sound hs
  set omr2S2 := Iv.mul mkEvalCtx.omr2Iv (Iv.sq sIv)
  have homr2S2 : inIv omr2S2 ((1 - rVal ^ 2) * E.s ^ 2) :=
    Iv.mul_sound ctx_omr2Iv_sound (Iv.sq_sound hs)
  by_cases hprune1 : mkEvalCtx.q2Iv.hi < omr2S2.lo
  · rw [ite_pos' hprune1]
    refine ⟨fun _ => ?_, fun _ _ h => by cases h⟩
    have hlt : (mkEvalCtx.q2Iv.hi : ℝ) / (SC : ℝ) < (omr2S2.lo : ℝ) / (SC : ℝ) :=
      (div_lt_div_iff_of_pos_right SC_pos).2 (by exact_mod_cast hprune1)
    have hbad : qVal ^ 2 < (1 - rVal ^ 2) * E.s ^ 2 :=
      (ctx_q2Iv_sound.2.trans_lt hlt).trans_le homr2S2.1
    have hP : 0 < qVal ^ 2 - (1 - rVal ^ 2) * E.s ^ 2 := E.P_pos
    linarith
  · rw [ite_neg' hprune1]
    set pIv := Iv.clampNN (Iv.sub mkEvalCtx.q2Iv omr2S2)
    have hp : inIv pIv E.P := by
      have hP_eq : E.P = qVal ^ 2 - (1 - rVal ^ 2) * E.s ^ 2 := rfl
      rw [hP_eq]
      exact Iv.clampNN_sound E.P_pos.le (Iv.sub_sound ctx_q2Iv_sound homr2S2)
    set sqrtPIv := ivSqrtNN pIv
    have hsqrtP : inIv sqrtPIv (Real.sqrt E.P) := ivSqrtNN_sound E.P_pos.le hp
    set eIv := Iv.mul wIv tIv
    have he : inIv eIv E.e := by
      rw [E.e_eq_w_mul_t]; exact Iv.mul_sound hw ht
    have he_bounds : 0 ≤ eIv.lo ∧ eIv.hi ≤ tIv.hi :=
      Iv.mul_in01_bounds hw01 ht_bounds.1 ht_le
    have he_le : eIv.lo ≤ eIv.hi := Iv.lo_le_hi_of_inIv he
    set dVeffIv := Iv.mul rhoIv eIv
    have hdVeff : inIv dVeffIv E.dVeff := by
      rw [E.dVeff_eq_rho_mul_e]; exact Iv.mul_sound hrho he
    set omRhoIv := Iv.sub (Iv.pt SC) rhoIv
    have homRho : inIv omRhoIv (1 - E.rho) := Iv.sub_sound Iv.pt_SC_sound hrho
    have homRho01 : Iv.in01 omRhoIv := by
      obtain ⟨h0, hle, h1⟩ := hrho01
      dsimp only [omRhoIv, Iv.in01, Iv.sub, Iv.pt]; omega
    set emDvIv := Iv.mul omRhoIv eIv
    have hemDv : inIv emDvIv ((1 - E.rho) * E.e) := Iv.mul_sound homRho he
    set dVIv := Iv.mul (Iv.sub (Iv.pt SC) (Iv.mul wIv omRhoIv)) tIv
    have hdV : inIv dVIv E.dV := by
      rw [E.dV_eq_w_rho]
      exact Iv.mul_sound (Iv.sub_sound Iv.pt_SC_sound (Iv.mul_sound hw homRho)) ht
    have hdV_lo0 : 0 ≤ dVIv.lo := by
      have hwom := Iv.mul_in01_bounds hw01 homRho01.1 homRho01.2.1
      have hsub0 : 0 ≤ (Iv.sub (Iv.pt SC) (Iv.mul wIv omRhoIv)).lo := by
        unfold Iv.sub Iv.pt; linarith [hwom.2, homRho01.2.2]
      have hsub_le : (Iv.sub (Iv.pt SC) (Iv.mul wIv omRhoIv)).lo ≤
          (Iv.sub (Iv.pt SC) (Iv.mul wIv omRhoIv)).hi :=
        Iv.lo_le_hi_of_inIv (Iv.sub_sound Iv.pt_SC_sound (Iv.mul_sound hw homRho))
      exact (Iv.mul_nonneg_exact hsub0 hsub_le ht_bounds.1 ht_le).2.2
    set omWIv := Iv.sub (Iv.pt SC) wIv
    have homW : inIv omWIv (1 - E.w) := Iv.sub_sound Iv.pt_SC_sound hw
    have homW01 : Iv.in01 omWIv := by
      obtain ⟨h0, hle, h1⟩ := hw01
      dsimp only [omWIv, Iv.in01, Iv.sub, Iv.pt]; omega
    set invkCHi := (Iv.add (Iv.divPos (Iv.mul omWIv tIv) mkEvalCtx.omrIv)
      (Iv.mul mkEvalCtx.c100_61 eIv)).hi
    have hinvkC : 1 / (E.k : ℝ) ≤ (invkCHi : ℝ) / (SC : ℝ) :=
      E.inv_k_le_coarse_w.trans
        (Iv.add_sound (Iv.divPos_sound (Iv.mul_sound homW ht) ctx_omrIv_sound ctx_omrIv_lo_pos)
          (Iv.mul_sound ctx_c100_61_sound he)).2
    have hinvkC_le_SC : invkCHi ≤ SC := by
      have hm1 := Iv.mul_in01_bounds homW01 ht_bounds.1 ht_le
      have hm1_hi_nn : 0 ≤ (Iv.mul omWIv tIv).hi :=
        hm1.1.trans (Iv.lo_le_hi_of_inIv (Iv.mul_sound homW ht))
      have hd1 : (Iv.divPos (Iv.mul omWIv tIv) mkEvalCtx.omrIv).hi ≤
          cdiv (mkEvalCtx.tMaxIv.hi * SC) mkEvalCtx.omrIv.lo := by
        unfold Iv.divPos
        simp only [hm1_hi_nn, ↓reduceIte]
        exact cdiv_mono_num (mul_le_mul_of_nonneg_right (hm1.2.trans ht_bounds.2) SC_pos_int.le)
          ctx_omrIv_lo_pos
      have hm2_eq := Iv.mul_nonneg_exact (a := mkEvalCtx.c100_61) (b := eIv)
        (by decide) (by decide) he_bounds.1 he_le
      have hm2 : (Iv.mul mkEvalCtx.c100_61 eIv).hi ≤
          cdiv (mkEvalCtx.c100_61.hi * mkEvalCtx.tMaxIv.hi) SC := by
        rw [hm2_eq.2.1]
        exact cdiv_mono_num
          (mul_le_mul_of_nonneg_left (he_bounds.2.trans ht_bounds.2) (by decide))
          SC_pos_int
      have hcap : cdiv (mkEvalCtx.tMaxIv.hi * SC) mkEvalCtx.omrIv.lo +
          cdiv (mkEvalCtx.c100_61.hi * mkEvalCtx.tMaxIv.hi) SC ≤ SC := by decide
      dsimp [invkCHi, Iv.add]
      omega
    set denomSubLo := SC - (Iv.mul mkEvalCtx.c397_65 eIv).hi
    set numSubHi := (Iv.add (Iv.add (Iv.divPos (Iv.mul omWIv tIv) mkEvalCtx.omrIv)
      (Iv.mul (Iv.mul mkEvalCtx.c3_2 mkEvalCtx.rIv) tIv))
      (Iv.mul mkEvalCtx.c60_13 dVeffIv)).hi
    set qUpHi := cdiv (numSubHi * SC) denomSubLo
    set x43Hi := cdiv (4 * qUpHi) 3
    set invkSubHi := cdiv (x43Hi * isqrtHi (x43Hi * SC)) SC
    set invkHi : Int := if 0 < denomSubLo then min invkCHi invkSubHi else invkCHi
    have hinvk : 1 / (E.k : ℝ) ≤ (invkHi : ℝ) / (SC : ℝ) ∧ invkHi ≤ SC := by
      dsimp only [invkHi]
      split_ifs with hden0
      · refine ⟨?_, (min_le_left _ _).trans hinvkC_le_SC⟩
        have h397 := (Iv.mul_sound ctx_c397_65_sound he).2
        have hdenR : (denomSubLo : ℝ) / (SC : ℝ) ≤ 1 - (397 / 65 : ℝ) * E.e := by
          dsimp [denomSubLo]; push_cast
          rw [sub_div, div_self SC_ne_zero]; linarith
        have hden_pos : 0 < 1 - (397 / 65 : ℝ) * E.e :=
          lt_of_lt_of_le (div_pos (by exact_mod_cast hden0) SC_pos) hdenR
        have hsub_w := E.inv_k_le_sublinear_w hden_pos
        dsimp only at hsub_w
        set Q := (((1 - E.w) * E.t) / (1 - rVal) + (3 / 2 : ℝ) * rVal * E.t +
          (60 / 13 : ℝ) * E.dVeff) / (1 - (397 / 65 : ℝ) * E.e)
        have hnum_in : inIv (Iv.add (Iv.add (Iv.divPos (Iv.mul omWIv tIv) mkEvalCtx.omrIv)
            (Iv.mul (Iv.mul mkEvalCtx.c3_2 mkEvalCtx.rIv) tIv))
            (Iv.mul mkEvalCtx.c60_13 dVeffIv))
            (((1 - E.w) * E.t) / (1 - rVal) + ((3 / 2 : ℝ) * rVal) * E.t +
              (60 / 13 : ℝ) * E.dVeff) :=
          Iv.add_sound
            (Iv.add_sound
              (Iv.divPos_sound (Iv.mul_sound homW ht) ctx_omrIv_sound ctx_omrIv_lo_pos)
              (Iv.mul_sound (Iv.mul_sound ctx_c3_2_sound ctx_rIv_sound) ht))
            (Iv.mul_sound ctx_c60_13_sound hdVeff)
        have hnum_nn : 0 ≤ ((1 - E.w) * E.t) / (1 - rVal) + (3 / 2 : ℝ) * rVal * E.t +
            (60 / 13 : ℝ) * E.dVeff := by
          have : 0 < 1 - rVal := by unfold rVal; norm_num
          have hw1 : 0 ≤ 1 - E.w := sub_nonneg.2 E.w_mem.2
          positivity [E.t_pos, rVal_pos, E.dVeff_bounds.1]
        have hQ_nn : 0 ≤ Q := div_nonneg hnum_nn hden_pos.le
        have hQ_le : Q ≤ (qUpHi : ℝ) / (SC : ℝ) :=
          cdiv_div_SC_sound hnum_nn hden0
            (by simpa [mul_assoc] using hnum_in.2) hdenR
        have hx43_le : (4 / 3 : ℝ) * Q ≤ (x43Hi : ℝ) / (SC : ℝ) := by
          calc (4 / 3 : ℝ) * Q ≤ (4 / 3 : ℝ) * ((qUpHi : ℝ) / (SC : ℝ)) :=
                mul_le_mul_of_nonneg_left hQ_le (by norm_num)
            _ = (((4 * qUpHi : Int) : ℝ) / ((3 : Int) : ℝ)) / (SC : ℝ) := by push_cast; ring
            _ ≤ (x43Hi : ℝ) / (SC : ℝ) :=
                div_le_div_of_nonneg_right (div_le_cdiv (4 * qUpHi) (by decide)) SC_nonneg
        have hsub_hi : ((4 / 3 : ℝ) * Q) * Real.sqrt ((4 / 3 : ℝ) * Q) ≤
            (invkSubHi : ℝ) / (SC : ℝ) :=
          cdiv_mul_SC_sound (by positivity) (Real.sqrt_nonneg _) hx43_le (isqrtHi_SC_sound hx43_le)
        have hinvkSub : 1 / (E.k : ℝ) ≤ (invkSubHi : ℝ) / (SC : ℝ) :=
          hsub_w.trans hsub_hi
        rw [le_div_iff₀ SC_pos]; push_cast
        exact le_min ((le_div_iff₀ SC_pos).1 hinvkC) ((le_div_iff₀ SC_pos).1 hinvkSub)
      · exact ⟨hinvkC, hinvkC_le_SC⟩
    have hvR_all := refineVRoot_sound E hdV_lo0 ht hs hdV hdVeff hemDv hinvk.1
      steps5 0 sIv.hi le_rfl (by simpa using E.v_pos.le) (E.v_le_s.trans hs.2)
    have hvRootHi_le_s := refineVRoot_hi_le mkEvalCtx tIv sIv dVIv dVeffIv emDvIv invkHi steps5 0 sIv.hi
    rcases hrV : refineVRoot mkEvalCtx tIv sIv dVIv dVeffIv emDvIv invkHi steps5 0 sIv.hi with
      ⟨vRootLo, vRootHi⟩
    rw [hrV] at hvR_all hvRootHi_le_s
    dsimp only at hvR_all hvRootHi_le_s ⊢
    obtain ⟨hvR_nn, hvR_lo, hvR_hi⟩ := hvR_all
    set vLo := max vRawIv.lo vRootLo
    set vHi := min vRawIv.hi vRootHi
    obtain ⟨hv_clamp_le, hvIv⟩ := Iv.clamp_sound hvRaw hvR_lo hvR_hi
    by_cases hprune2 : vLo > vHi
    · rw [ite_pos' hprune2]
      exact ⟨fun _ => absurd hv_clamp_le (not_le.2 hprune2), fun _ _ h => by cases h⟩
    · rw [ite_neg' hprune2]
      by_cases hv_np : vLo ≤ 0
      · rw [ite_pos' hv_np]
        exact And.intro (fun h => nomatch h) (fun _ _ h => nomatch h)
      · rw [ite_neg' hv_np]
        let vIv : Iv := ⟨vLo, vHi⟩
        have hvIv_pos : 0 < vIv.lo := Int.lt_of_not_ge hv_np
        have hvHi_ge : E.v ≤ (vHi : ℝ) / (SC : ℝ) := hvIv.2
        obtain ⟨hbst, hremN, hremN0⟩ := getBstarHi_sound E ht hs hdV hdVeff hemDv hinvk.1 hvHi_ge
        set bstHi := (getBstarHi mkEvalCtx tIv sIv dVIv dVeffIv emDvIv invkHi vHi).1
        set remNHi := (getBstarHi mkEvalCtx tIv sIv dVIv dVeffIv emDvIv invkHi vHi).2
        set tauIv := Iv.sub (Iv.add (Iv.pt SC) (Iv.divPos dVIv mkEvalCtx.rIv))
          (Iv.mul mkEvalCtx.rPlusInvr vIv)
        have htauIv : inIv tauIv E.tau := by
          have htau_eq : E.tau = (1 + E.dV / rVal) - (rVal + 1 / rVal) * E.v := by
            rw [E.tau_eq_m1_sub_rv, E.m1_eq]
            have hr_ne := rVal_pos.ne'
            field_simp [hr_ne]; ring
          rw [htau_eq]
          exact Iv.sub_sound
            (Iv.add_sound Iv.pt_SC_sound (Iv.divPos_sound hdV ctx_rIv_sound ctx_rIv_lo_pos))
            (Iv.mul_sound ctx_rPlusInvr_sound hvIv)
        have htau_abs : |E.tau| ≤ (bstHi : ℝ) / (SC : ℝ) := E.abs_tau_le_invk.trans hbst
        by_cases hprune3 : tauIv.lo > bstHi ∨ tauIv.hi < -bstHi
        · rw [ite_pos' hprune3]
          refine ⟨fun _ => ?_, fun _ _ h => by cases h⟩
          obtain ⟨htau_ge, htau_le⟩ := abs_le.1 htau_abs
          rcases hprune3 with hgt | hlt
          · have : (bstHi : ℝ) / (SC : ℝ) < (tauIv.lo : ℝ) / (SC : ℝ) :=
              (div_lt_div_iff_of_pos_right SC_pos).2 (by exact_mod_cast hgt)
            linarith [htauIv.1]
          · have h1 : (tauIv.hi : ℝ) / (SC : ℝ) < ((-bstHi : Int) : ℝ) / (SC : ℝ) :=
              (div_lt_div_iff_of_pos_right SC_pos).2 (by exact_mod_cast hlt)
            rw [Int.cast_neg, neg_div] at h1
            linarith [htauIv.2]
        · rw [ite_neg' hprune3]
          set sInvkHi := cdiv (sIv.hi * invkHi) SC
          set vmLo := vLo - sInvkHi
          set denomC1s := Iv.sub (Iv.add mkEvalCtx.rIv dVIv) vIv
          set gamIv := Iv.sub
            (Iv.divPos (Iv.add (Iv.pt SC) (Iv.divPos dVIv mkEvalCtx.rIv)) vIv)
            mkEvalCtx.invRIv
          by_cases hfail2 : denomC1s.lo ≤ 0 ∨ vmLo ≤ 0 ∨ gamIv.lo ≤ 0
          · rw [ite_pos' hfail2]
            exact And.intro (fun h => nomatch h) (fun _ _ h => nomatch h)
          · rw [ite_neg' hfail2]
            push Not at hfail2
            obtain ⟨hdenC1s_pos, hvmLo_pos, hgamLo_pos⟩ := hfail2
            set rBigIv := Iv.divPos sIv vIv
            have hrBig : inIv rBigIv E.R := Iv.divPos_sound hs hvIv hvIv_pos
            set m1ExactIv := Iv.divPos denomC1s mkEvalCtx.rIv
            have hdenC1s : inIv denomC1s (rVal + E.dV - E.v) :=
              Iv.sub_sound (Iv.add_sound ctx_rIv_sound hdV) hvIv
            have hm1Exact : inIv m1ExactIv E.m1 := by
              rw [E.m1_eq]; exact Iv.divPos_sound hdenC1s ctx_rIv_sound ctx_rIv_lo_pos
            set m1Lo := max 0 (max m1ExactIv.lo (fdiv (mkEvalCtx.rIv.lo * vIv.lo) SC - bstHi))
            set m1Hi := min m1ExactIv.hi (cdiv (mkEvalCtx.rIv.hi * vIv.hi) SC + bstHi)
            have hm1Hi : E.m1 ≤ (m1Hi : ℝ) / (SC : ℝ) := by
              obtain ⟨_, htau_le⟩ := abs_le.1 htau_abs
              have hrv_hi : rVal * E.v ≤ (cdiv (mkEvalCtx.rIv.hi * vIv.hi) SC : ℝ) / (SC : ℝ) :=
                cdiv_mul_SC_sound rVal_pos.le E.v_pos.le ctx_rIv_sound.2 hvIv.2
              have hm1_alt : E.m1 ≤ ((cdiv (mkEvalCtx.rIv.hi * vIv.hi) SC + bstHi : Int) : ℝ) / (SC : ℝ) := by
                rw [Int.cast_add, add_div]
                have h1 : E.m1 = rVal * E.v + E.tau := by rw [E.tau_eq_m1_sub_rv]; ring
                rw [h1]
                exact add_le_add hrv_hi htau_le
              rw [le_div_iff₀ SC_pos]; dsimp only [m1Hi]; rw [Int.cast_min]
              exact le_min ((le_div_iff₀ SC_pos).1 hm1Exact.2) ((le_div_iff₀ SC_pos).1 hm1_alt)
            have hm1Lo : 0 ≤ m1Lo ∧ (m1Lo : ℝ) / (SC : ℝ) ≤ E.m1 := by
              refine ⟨le_max_left _ _, ?_⟩
              obtain ⟨htau_ge, _⟩ := abs_le.1 htau_abs
              have hrv_lo : (fdiv (mkEvalCtx.rIv.lo * vIv.lo) SC : ℝ) / (SC : ℝ) ≤ rVal * E.v :=
                fdiv_mul_SC_sound ctx_rIv_lo_pos.le hvIv_pos.le ctx_rIv_sound.1 hvIv.1
              have hm1_alt : ((fdiv (mkEvalCtx.rIv.lo * vIv.lo) SC - bstHi : Int) : ℝ) / (SC : ℝ) ≤ E.m1 := by
                rw [Int.cast_sub, sub_div, sub_eq_add_neg]
                have h1 : E.m1 = rVal * E.v + E.tau := by rw [E.tau_eq_m1_sub_rv]; ring
                rw [h1]
                exact add_le_add hrv_lo htau_ge
              rw [div_le_iff₀ SC_pos]; dsimp only [m1Lo]; rw [Int.cast_max, Int.cast_zero, Int.cast_max]
              exact max_le (mul_nonneg E.m1_pos.le SC_nonneg)
                (max_le ((div_le_iff₀ SC_pos).1 hm1Exact.1) ((div_le_iff₀ SC_pos).1 hm1_alt))
            set dV1Hi := min (cdiv tIv.hi 2) dVIv.hi
            have hdV1 : E.dV1 ≤ (dV1Hi : ℝ) / (SC : ℝ) := by
              have ht2 : E.t / 2 ≤ (cdiv tIv.hi 2 : ℝ) / (SC : ℝ) := by
                calc E.t / 2 ≤ ((tIv.hi : ℝ) / (SC : ℝ)) / 2 :=
                      div_le_div_of_nonneg_right ht.2 (by norm_num)
                  _ = ((tIv.hi : ℝ) / ((2 : Int) : ℝ)) / (SC : ℝ) := by push_cast; ring
                  _ ≤ (cdiv tIv.hi 2 : ℝ) / (SC : ℝ) :=
                      div_le_div_of_nonneg_right (div_le_cdiv tIv.hi (by decide)) SC_nonneg
              rw [le_div_iff₀ SC_pos]; dsimp only [dV1Hi]; rw [Int.cast_min]
              exact le_min
                ((le_div_iff₀ SC_pos).1 (E.dV1_bounds.2.trans ((min_le_left _ _).trans ht2)))
                ((le_div_iff₀ SC_pos).1 (E.dV1_bounds.2.trans ((min_le_right _ _).trans hdV.2)))
            set m2Lo0 := fdiv (m1Lo * m1Lo) SC
            have hm2Lo0 : 0 ≤ m2Lo0 ∧ (m2Lo0 : ℝ) / (SC : ℝ) ≤ E.m2 := by
              refine ⟨by dsimp [m2Lo0]; unfold fdiv; exact Int.ediv_nonneg (mul_nonneg hm1Lo.1 hm1Lo.1) SC_pos_int.le, ?_⟩
              have hsq := fdiv_mul_SC_sound hm1Lo.1 hm1Lo.1 hm1Lo.2 hm1Lo.2
              exact (hsq.trans_eq (sq E.m1).symm).trans E.m1_sq_le_m2
            set svHi := max 0 (sIv.hi - vIv.lo)
            have hsv : E.s - E.v ≤ (svHi : ℝ) / (SC : ℝ) := by
              have h1 : E.s - E.v ≤ ((sIv.hi - vIv.lo : Int) : ℝ) / (SC : ℝ) := by
                push_cast; rw [sub_div]; exact sub_le_sub hs.2 hvIv.1
              exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right 0 _) SC_nonneg)
            have hv1_step : ∀ {mL : Int}, (mL : ℝ) / (SC : ℝ) ≤ E.m2 →
                E.v1 ≤ ((cdiv (mkEvalCtx.rIv.hi * (SC - mL)) (2 * SC) + dV1Hi : Int) : ℝ) / (SC : ℝ) := by
              intro mL hmL
              have hm2_le1 : E.m2 ≤ 1 := E.m2_le_m1.trans E.m1_le_one
              have hom_m2_nn : 0 ≤ 1 - E.m2 := sub_nonneg.2 hm2_le1
              have hom_m2_le : 1 - E.m2 ≤ ((SC - mL : Int) : ℝ) / (SC : ℝ) := by
                push_cast; rw [sub_div, div_self SC_ne_zero]; linarith
              have hr_om : rVal * (1 - E.m2) / 2 ≤
                  (cdiv (mkEvalCtx.rIv.hi * (SC - mL)) (2 * SC) : ℝ) / (SC : ℝ) := by
                have h1 : rVal * (1 - E.m2) ≤ ((mkEvalCtx.rIv.hi : ℝ) / (SC : ℝ)) * (((SC - mL : Int) : ℝ) / (SC : ℝ)) :=
                  mul_le_mul ctx_rIv_sound.2 hom_m2_le hom_m2_nn (rVal_pos.le.trans ctx_rIv_sound.2)
                calc rVal * (1 - E.m2) / 2
                    ≤ (((mkEvalCtx.rIv.hi : ℝ) / (SC : ℝ)) * (((SC - mL : Int) : ℝ) / (SC : ℝ))) / 2 :=
                      div_le_div_of_nonneg_right h1 (by norm_num)
                  _ = (((mkEvalCtx.rIv.hi * (SC - mL) : Int) : ℝ) / ((2 * SC : Int) : ℝ)) / (SC : ℝ) := by
                      push_cast; have _ := SC_ne_zero; field_simp
                  _ ≤ (cdiv (mkEvalCtx.rIv.hi * (SC - mL)) (2 * SC) : ℝ) / (SC : ℝ) :=
                      div_le_div_of_nonneg_right (div_le_cdiv _ (by decide)) SC_nonneg
              push_cast; rw [add_div]
              exact E.v1_le.trans (add_le_add hr_om hdV1)
            set v1Hi1 := cdiv (mkEvalCtx.rIv.hi * (SC - m2Lo0)) (2 * SC) + dV1Hi
            set b2Hi1 := getB2Hi mkEvalCtx sIv dVeffIv emDvIv svHi invkHi v1Hi1
            have hv1_1 : E.v1 ≤ (v1Hi1 : ℝ) / (SC : ℝ) := hv1_step hm2Lo0.2
            have hb2_1 : |E.m2 - rVal * E.v1| ≤ (b2Hi1 : ℝ) / (SC : ℝ) :=
              getB2Hi_sound E hs hdVeff hemDv hsv hinvk.1 hv1_1
            set m2Lo1 := max m2Lo0 (fdiv (mkEvalCtx.bm2Iv.lo * (SC - invkHi)) SC -
              cdiv (mkEvalCtx.cm2Iv.hi * b2Hi1) SC)
            have hm2Lo1 : (m2Lo1 : ℝ) / (SC : ℝ) ≤ E.m2 := by
              have hbm_lo0 : 0 ≤ mkEvalCtx.bm2Iv.lo := by decide
              have hom_invk0 : 0 ≤ SC - invkHi := by omega
              have hom_invk : ((SC - invkHi : Int) : ℝ) / (SC : ℝ) ≤ 1 - 1 / (E.k : ℝ) := by
                push_cast; rw [sub_div, div_self SC_ne_zero]; linarith [hinvk.1]
              have ht1 : (fdiv (mkEvalCtx.bm2Iv.lo * (SC - invkHi)) SC : ℝ) / (SC : ℝ) ≤
                  (rVal ^ 2 / (2 + rVal ^ 2)) * (1 - 1 / (E.k : ℝ)) :=
                fdiv_mul_SC_sound hbm_lo0 hom_invk0 ctx_bm2Iv_sound.1 hom_invk
              have ht2 : (2 / (2 + rVal ^ 2)) * ((b2Hi1 : ℝ) / (SC : ℝ)) ≤
                  (cdiv (mkEvalCtx.cm2Iv.hi * b2Hi1) SC : ℝ) / (SC : ℝ) :=
                cdiv_mul_SC_sound (by positivity) ((abs_nonneg _).trans hb2_1) ctx_cm2Iv_sound.2 le_rfl
              have hmb1 := (E.m2_bounds_of_b2 hb2_1).1
              have halt : ((fdiv (mkEvalCtx.bm2Iv.lo * (SC - invkHi)) SC -
                  cdiv (mkEvalCtx.cm2Iv.hi * b2Hi1) SC : Int) : ℝ) / (SC : ℝ) ≤ E.m2 := by
                push_cast; rw [sub_div]; linarith
              rw [div_le_iff₀ SC_pos]; dsimp only [m2Lo1]; rw [Int.cast_max]
              exact max_le ((div_le_iff₀ SC_pos).1 hm2Lo0.2) ((div_le_iff₀ SC_pos).1 halt)
            set v1Hi2 := cdiv (mkEvalCtx.rIv.hi * (SC - m2Lo1)) (2 * SC) + dV1Hi
            set b2Hi2 := getB2Hi mkEvalCtx sIv dVeffIv emDvIv svHi invkHi v1Hi2
            have hv1_2 : E.v1 ≤ (v1Hi2 : ℝ) / (SC : ℝ) := hv1_step hm2Lo1
            have hb2_2 : |E.m2 - rVal * E.v1| ≤ (b2Hi2 : ℝ) / (SC : ℝ) :=
              getB2Hi_sound E hs hdVeff hemDv hsv hinvk.1 hv1_2
            set m2Hi := min m1Hi (mkEvalCtx.bm2Iv.hi +
              cdiv (mkEvalCtx.cm2Iv.hi * (cdiv (mkEvalCtx.rIv.hi * dV1Hi) SC + b2Hi2)) SC)
            have hm2Hi : E.m2 ≤ (m2Hi : ℝ) / (SC : ℝ) := by
              have hrdV1 : rVal * E.dV1 ≤ (cdiv (mkEvalCtx.rIv.hi * dV1Hi) SC : ℝ) / (SC : ℝ) :=
                cdiv_mul_SC_sound rVal_pos.le E.dV1_bounds.1 ctx_rIv_sound.2 hdV1
              have hsum_nn : 0 ≤ rVal * E.dV1 + (b2Hi2 : ℝ) / (SC : ℝ) :=
                add_nonneg (mul_nonneg rVal_pos.le E.dV1_bounds.1) ((abs_nonneg _).trans hb2_2)
              have hsum_le : rVal * E.dV1 + (b2Hi2 : ℝ) / (SC : ℝ) ≤
                  ((cdiv (mkEvalCtx.rIv.hi * dV1Hi) SC + b2Hi2 : Int) : ℝ) / (SC : ℝ) := by
                push_cast; rw [add_div]; exact add_le_add hrdV1 le_rfl
              have hcm := cdiv_mul_SC_sound (by positivity) hsum_nn ctx_cm2Iv_sound.2 hsum_le
              have hmb2 := (E.m2_bounds_of_b2 hb2_2).2
              have halt : E.m2 ≤ ((mkEvalCtx.bm2Iv.hi +
                  cdiv (mkEvalCtx.cm2Iv.hi * (cdiv (mkEvalCtx.rIv.hi * dV1Hi) SC + b2Hi2)) SC : Int) : ℝ) / (SC : ℝ) := by
                push_cast; rw [add_div]; linarith [ctx_bm2Iv_sound.2]
              rw [le_div_iff₀ SC_pos]; dsimp only [m2Hi]; rw [Int.cast_min]
              exact le_min ((le_div_iff₀ SC_pos).1 (E.m2_le_m1.trans hm1Hi))
                ((le_div_iff₀ SC_pos).1 halt)
            set vEffHi := cdiv (5 * vHi) 3
            have hvEff : (5 / 3 : ℝ) * E.v ≤ (vEffHi : ℝ) / (SC : ℝ) := by
              calc (5 / 3 : ℝ) * E.v ≤ (5 / 3 : ℝ) * ((vHi : ℝ) / (SC : ℝ)) :=
                    mul_le_mul_of_nonneg_left hvIv.2 (by norm_num)
                _ = (((5 * vHi : Int) : ℝ) / ((3 : Int) : ℝ)) / (SC : ℝ) := by push_cast; ring
                _ ≤ (vEffHi : ℝ) / (SC : ℝ) :=
                    div_le_div_of_nonneg_right (div_le_cdiv (5 * vHi) (by decide)) SC_nonneg
            set bWHi := isqrtHi (cdiv (2 * vEffHi *
              (cdiv (mkEvalCtx.xiIv.hi * vEffHi) SC + dVeffIv.hi)) SC * SC)
            set Veff : ℝ := (5 / 3 : ℝ) * E.v
            have hbW : Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff)) ≤ (bWHi : ℝ) / (SC : ℝ) := by
              have hxiV : xiVal * Veff ≤ (cdiv (mkEvalCtx.xiIv.hi * vEffHi) SC : ℝ) / (SC : ℝ) :=
                cdiv_mul_SC_sound xiVal_pos.le (by positivity [E.v_pos]) ctx_xiIv_sound.2 hvEff
              have hsum_le : xiVal * Veff + E.dVeff ≤
                  ((cdiv (mkEvalCtx.xiIv.hi * vEffHi) SC + dVeffIv.hi : Int) : ℝ) / (SC : ℝ) := by
                push_cast; rw [add_div]; exact add_le_add hxiV hdVeff.2
              have h2V : 2 * Veff ≤ ((2 * vEffHi : Int) : ℝ) / (SC : ℝ) := by
                push_cast; rw [mul_div_assoc]; linarith
              have hprod : 2 * Veff * (xiVal * Veff + E.dVeff) ≤
                  (cdiv (2 * vEffHi * (cdiv (mkEvalCtx.xiIv.hi * vEffHi) SC + dVeffIv.hi)) SC : ℝ) / (SC : ℝ) :=
                cdiv_mul_SC_sound (by positivity [E.v_pos])
                  (by positivity [xiVal_pos, E.v_pos, E.dVeff_bounds.1]) h2V hsum_le
              exact isqrtHi_SC_sound hprod
            set termEHi := cdiv (mkEvalCtx.coefSBHi *
              (dVeffIv.hi + cdiv (mkEvalCtx.rIv.hi * bWHi) SC)) vLo
            obtain ⟨htermX_le, hcoefSB_le⟩ := ctx_termX_and_coefSB_sound
            have htermE : (coefSBVal / E.v) *
                (E.dVeff + rVal * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff))) ≤
                (termEHi : ℝ) / (SC : ℝ) := by
              have hrbW : rVal * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff)) ≤
                  (cdiv (mkEvalCtx.rIv.hi * bWHi) SC : ℝ) / (SC : ℝ) :=
                cdiv_mul_SC_sound rVal_pos.le (Real.sqrt_nonneg _) ctx_rIv_sound.2 hbW
              have hsum_nn : 0 ≤ E.dVeff + rVal * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff)) :=
                add_nonneg E.dVeff_bounds.1 (mul_nonneg rVal_pos.le (Real.sqrt_nonneg _))
              have hsum_le : E.dVeff + rVal * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff)) ≤
                  ((dVeffIv.hi + cdiv (mkEvalCtx.rIv.hi * bWHi) SC : Int) : ℝ) / (SC : ℝ) := by
                push_cast; rw [add_div]; exact add_le_add hdVeff.2 hrbW
              have hnum_nn : 0 ≤ coefSBVal *
                  (E.dVeff + rVal * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff))) :=
                mul_nonneg coefSBVal_pos.le hsum_nn
              have hnum_le : coefSBVal *
                  (E.dVeff + rVal * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff))) ≤
                  (((mkEvalCtx.coefSBHi * (dVeffIv.hi + cdiv (mkEvalCtx.rIv.hi * bWHi) SC) : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ) := by
                have h1 := mul_le_mul hcoefSB_le hsum_le hsum_nn (coefSBVal_pos.le.trans hcoefSB_le)
                have h2 : ((mkEvalCtx.coefSBHi : ℝ) / (SC : ℝ)) *
                    (((dVeffIv.hi + cdiv (mkEvalCtx.rIv.hi * bWHi) SC : Int) : ℝ) / (SC : ℝ)) =
                    (((mkEvalCtx.coefSBHi * (dVeffIv.hi + cdiv (mkEvalCtx.rIv.hi * bWHi) SC) : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ) := by
                  push_cast; have _ := SC_ne_zero; field_simp
                rwa [h2] at h1
              have hdiv_v : (coefSBVal *
                  (E.dVeff + rVal * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff)))) / E.v ≤
                  (termEHi : ℝ) / (SC : ℝ) := by
                have hvLo_pos : 0 < (vLo : ℝ) / (SC : ℝ) :=
                  div_pos (by exact_mod_cast hvIv_pos) SC_pos
                have h1 : (coefSBVal *
                    (E.dVeff + rVal * Real.sqrt (2 * Veff * (xiVal * Veff + E.dVeff)))) / E.v ≤
                    ((((mkEvalCtx.coefSBHi * (dVeffIv.hi + cdiv (mkEvalCtx.rIv.hi * bWHi) SC) : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ)) /
                      ((vLo : ℝ) / (SC : ℝ)) := by
                  calc _ ≤ _ / E.v := div_le_div_of_nonneg_right hnum_le E.v_pos.le
                    _ ≤ _ := div_le_div_of_nonneg_left (hnum_nn.trans hnum_le) hvLo_pos hvIv.1
                have h2 : ((((mkEvalCtx.coefSBHi * (dVeffIv.hi + cdiv (mkEvalCtx.rIv.hi * bWHi) SC) : Int) : ℝ) / (SC : ℝ)) / (SC : ℝ)) /
                    ((vLo : ℝ) / (SC : ℝ)) =
                    (((mkEvalCtx.coefSBHi * (dVeffIv.hi + cdiv (mkEvalCtx.rIv.hi * bWHi) SC) : Int) : ℝ) / (vLo : ℝ)) / (SC : ℝ) := by
                  have _ := SC_ne_zero
                  have hv_ne : (vLo : ℝ) ≠ 0 := by exact_mod_cast hvIv_pos.ne'
                  field_simp [hv_ne]
                rw [h2] at h1
                exact h1.trans (div_le_div_of_nonneg_right (div_le_cdiv _ hvIv_pos) SC_nonneg)
              simpa [div_mul_eq_mul_div] using hdiv_v
            set hRootLo := max mkEvalCtx.cIv.lo (SC - (mkEvalCtx.termXHi + termEHi))
            have hhRoot : (hRootLo : ℝ) / (SC : ℝ) ≤ E.h := by
              have hgr := E.one_sub_h_le_gronwall
              dsimp only at hgr
              have halt : ((SC - (mkEvalCtx.termXHi + termEHi) : Int) : ℝ) / (SC : ℝ) ≤ E.h := by
                have hexp : ((SC - (mkEvalCtx.termXHi + termEHi) : Int) : ℝ) / (SC : ℝ) =
                    1 - ((mkEvalCtx.termXHi : ℝ) / (SC : ℝ) + (termEHi : ℝ) / (SC : ℝ)) := by
                  rw [Int.cast_sub, Int.cast_add, sub_div, add_div, div_self SC_ne_zero]
                rw [hexp]
                dsimp [Veff] at htermE
                linarith
              rw [div_le_iff₀ SC_pos]; dsimp only [hRootLo]; rw [Int.cast_max]
              exact max_le
                ((div_le_iff₀ SC_pos).1 (ctx_cIv_sound.1.trans E.h_bounds.1))
                ((div_le_iff₀ SC_pos).1 halt)
            have hhRoot_pos : 0 < hRootLo := lt_of_lt_of_le ctx_cIv_lo_pos (le_max_left _ _)
            by_cases hprune4 : hRootLo > SC
            · rw [ite_pos' hprune4]
              refine ⟨fun _ => ?_, fun _ _ h => by cases h⟩
              have hgt1 : (1 : ℝ) < (hRootLo : ℝ) / (SC : ℝ) := by
                rw [lt_div_iff₀ SC_pos, one_mul]
                exact_mod_cast hprune4
              linarith [E.h_bounds.2.1]
            · rw [ite_neg' hprune4]
              refine And.intro (fun h => nomatch h) (fun hv_min odata hok => ?_)
              injection hok with hok_eq
              subst hok_eq
              have hhRoot_le : hRootLo ≤ SC := Int.le_of_not_gt hprune4
              have hrBig_pos : 0 < rBigIv.lo := by
                have hs_lo_ge : mkEvalCtx.rIv.lo ≤ sIv.lo := by
                  dsimp [sIv, Iv.add]; linarith [ht_bounds.1]
                have hs_lo_nn : 0 ≤ sIv.lo := ctx_rIv_lo_pos.le.trans hs_lo_ge
                have hv_hi_pos : 0 < vIv.hi := lt_of_lt_of_le hvIv_pos (Iv.lo_le_hi_of_inIv hvIv)
                have hv_hi_le : vIv.hi ≤ mkEvalCtx.rIv.hi + mkEvalCtx.tMaxIv.hi := by
                  have : sIv.hi ≤ mkEvalCtx.rIv.hi + mkEvalCtx.tMaxIv.hi := by
                    dsimp [sIv, Iv.add]; linarith [ht_bounds.2]
                  exact ((min_le_right _ _).trans hvRootHi_le_s).trans this
                have hcap_r : mkEvalCtx.rIv.hi + mkEvalCtx.tMaxIv.hi ≤ mkEvalCtx.rIv.lo * SC := by
                  decide
                have hle_num : 1 * vIv.hi ≤ sIv.lo * SC := by
                  have : mkEvalCtx.rIv.lo * SC ≤ sIv.lo * SC :=
                    mul_le_mul_of_nonneg_right hs_lo_ge SC_pos_int.le
                  linarith
                dsimp [rBigIv]; unfold Iv.divPos
                simp only [hs_lo_nn, ↓reduceIte]
                unfold fdiv
                have := Int.ediv_le_ediv hv_hi_pos hle_num
                rw [Int.mul_ediv_cancel 1 hv_hi_pos.ne'] at this
                omega
              have hgam : inIv gamIv E.gam := by
                rw [E.gam_eq_zero_dep]
                exact Iv.sub_sound
                  (Iv.divPos_sound
                    (Iv.add_sound Iv.pt_SC_sound (Iv.divPos_sound hdV ctx_rIv_sound ctx_rIv_lo_pos))
                    hvIv hvIv_pos)
                  ctx_invRIv_sound
              set rgRatioHi := (Iv.divPos mkEvalCtx.rIv gamIv).hi
              have hrgRatio : rVal / E.gamM ≤ (rgRatioHi : ℝ) / (SC : ℝ) := by
                have h1 : rVal / E.gamM ≤ rVal / E.gam :=
                  div_le_div_of_nonneg_left rVal_pos.le E.gam_pos E.gam_le_gamM
                exact h1.trans (Iv.divPos_sound ctx_rIv_sound hgam hgamLo_pos).2
              have hrgRatio_nn : 0 ≤ rgRatioHi :=
                nonneg_of_div_SC_ge (div_nonneg rVal_pos.le E.gamM_pos.le) hrgRatio
              have hinvk_pos : 0 < 1 / (E.k : ℝ) := one_div_pos.2 E.kR_pos
              set lHi := cdiv (cdiv ((rsIv.hi + sqrtPIv.hi) * invkHi) SC * SC) vIv.lo
              have hl : ((rVal * E.s + Real.sqrt E.P) / (E.k : ℝ)) / E.v ≤ (lHi : ℝ) / (SC : ℝ) := by
                have hsum_nn : 0 ≤ rVal * E.s + Real.sqrt E.P :=
                  add_nonneg (mul_nonneg rVal_pos.le E.s_pos.le) (Real.sqrt_nonneg _)
                have hsum_le : rVal * E.s + Real.sqrt E.P ≤
                    ((rsIv.hi + sqrtPIv.hi : Int) : ℝ) / (SC : ℝ) := by
                  push_cast; rw [add_div]; exact add_le_add hrs.2 hsqrtP.2
                have hdiv_k : (rVal * E.s + Real.sqrt E.P) / (E.k : ℝ) ≤
                    (cdiv ((rsIv.hi + sqrtPIv.hi) * invkHi) SC : ℝ) / (SC : ℝ) := by
                  rw [div_eq_mul_one_div]
                  exact cdiv_mul_SC_sound hsum_nn hinvk_pos.le hsum_le hinvk.1
                exact cdiv_div_SC_sound (div_nonneg hsum_nn E.kR_pos.le) hvIv_pos hdiv_k hvIv.1
              have hl_nn : 0 ≤ lHi :=
                nonneg_of_div_SC_ge
                  (div_nonneg (div_nonneg (by positivity [rVal_pos, E.s_pos]) E.kR_pos.le) E.v_pos.le) hl
              let rsInvkIv : Iv := ⟨0, cdiv (rsIv.hi * invkHi) SC⟩
              have hrsInvk : inIv rsInvkIv (rVal * E.s / (E.k : ℝ)) := by
                refine ⟨?_, ?_⟩
                · change ((0 : Int) : ℝ) / (SC : ℝ) ≤ _
                  simp only [Int.cast_zero, zero_div]
                  exact div_nonneg (mul_nonneg rVal_pos.le E.s_pos.le) E.kR_pos.le
                · rw [div_eq_mul_one_div]
                  exact cdiv_mul_SC_sound (mul_nonneg rVal_pos.le E.s_pos.le) hinvk_pos.le hrs.2 hinvk.1
              set pythSubLo := fdiv ((Iv.sq (Iv.add tauIv rsInvkIv)).lo * SC) vIv.hi
              have hpyth : (pythSubLo : ℝ) / (SC : ℝ) ≤ (E.gamM - rVal) ^ 2 * E.vm := by
                have hsq_tau := Iv.sq_sound (Iv.add_sound htauIv hrsInvk)
                have hdiv_v := fdiv_div_SC_sound
                  (Iv.sq_lo_nonneg (Iv.add tauIv rsInvkIv)) E.v_pos hsq_tau.1 hvIv.2
                exact hdiv_v.trans E.pyth_tau_div_v_le
              set remNumHi := max 0 (remNHi - pythSubLo)
              have hremNum : max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) ≤
                  (remNumHi : ℝ) / (SC : ℝ) := by
                have hsub : E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm ≤ (remNumHi : ℝ) / (SC : ℝ) := by
                  calc E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm
                      ≤ ((remNHi - pythSubLo : Int) : ℝ) / (SC : ℝ) := by
                        rw [Int.cast_sub, sub_div]; exact sub_le_sub hremN hpyth
                    _ ≤ (remNumHi : ℝ) / (SC : ℝ) :=
                        div_le_div_of_nonneg_right (by dsimp [remNumHi]; exact_mod_cast le_max_right 0 _) SC_nonneg
                have h0 : (0 : ℝ) ≤ (remNumHi : ℝ) / (SC : ℝ) :=
                  div_nonneg (by dsimp [remNumHi]; exact_mod_cast le_max_left 0 _) SC_nonneg
                exact max_le h0 hsub
              set remVarHi := cdiv (remNumHi * SC) vIv.lo
              have hremVar : max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v ≤
                  (remVarHi : ℝ) / (SC : ℝ) :=
                cdiv_div_SC_sound (le_max_left _ _) hvIv_pos hremNum hvIv.1
              set k1sHi := cdiv (isqrtHi (remVarHi * SC) * SC) gamIv.lo
              have hk1s : Real.sqrt (max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v) / E.gamM ≤
                  (k1sHi : ℝ) / (SC : ℝ) := by
                have h1 : Real.sqrt (max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v) / E.gamM ≤
                    Real.sqrt (max 0 (E.R1Sum - (E.gamM - rVal) ^ 2 * E.vm) / E.v) / E.gam :=
                  div_le_div_of_nonneg_left (Real.sqrt_nonneg _) E.gam_pos E.gam_le_gamM
                exact h1.trans (cdiv_div_SC_sound (Real.sqrt_nonneg _) hgamLo_pos
                  (isqrtHi_SC_sound hremVar) hgam.1)
              set rvLo := (Iv.mul mkEvalCtx.rIv vIv).lo
              have hrv : (rvLo : ℝ) / (SC : ℝ) ≤ rVal * E.v :=
                (Iv.mul_sound ctx_rIv_sound hvIv).1
              have hrv_pos : 0 < rvLo := by
                have hv_ge : 1000000000 ≤ vIv.lo := hv_min.trans (le_max_left _ _)
                have hm_eq := Iv.mul_nonneg_exact (a := mkEvalCtx.rIv) (b := vIv)
                  ctx_rIv_lo_pos.le (by decide) hvIv_pos.le (Iv.lo_le_hi_of_inIv hvIv)
                dsimp [rvLo]; rw [hm_eq.1]
                have hsc_le : 1 * SC ≤ mkEvalCtx.rIv.lo * 1000000000 := by decide
                have hmul_le : 1 * SC ≤ mkEvalCtx.rIv.lo * vIv.lo :=
                  hsc_le.trans (mul_le_mul_of_nonneg_left hv_ge ctx_rIv_lo_pos.le)
                unfold fdiv
                have := Int.ediv_le_ediv SC_pos_int hmul_le
                rw [Int.mul_ediv_cancel 1 SC_pos_int.ne'] at this
                omega
              set b1uBaseHi := cdiv (cdiv (mkEvalCtx.qIv.hi * bstHi) SC * SC) rvLo
              have hb1uBase : qVal * (rVal / (E.k : ℝ) + E.L1) / (rVal * E.v) ≤
                  (b1uBaseHi : ℝ) / (SC : ℝ) := by
                have hL1_nn : 0 ≤ E.L1 :=
                  mul_nonneg (one_div_nonneg.2 E.kA_pos.le)
                    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                have hbst_nn : 0 ≤ rVal / (E.k : ℝ) + E.L1 :=
                  add_nonneg (div_nonneg rVal_pos.le E.kR_pos.le) hL1_nn
                have hq_bst : qVal * (rVal / (E.k : ℝ) + E.L1) ≤
                    (cdiv (mkEvalCtx.qIv.hi * bstHi) SC : ℝ) / (SC : ℝ) :=
                  cdiv_mul_SC_sound qVal_pos.le hbst_nn ctx_qIv_sound.2 hbst
                exact cdiv_div_SC_sound (mul_nonneg qVal_pos.le hbst_nn) hrv_pos hq_bst hrv
              set epsVmHi := cdiv (sInvkHi * SC) vIv.lo
              have hsInvk : E.s / (E.k : ℝ) ≤ (sInvkHi : ℝ) / (SC : ℝ) := by
                rw [div_eq_mul_one_div]
                exact cdiv_mul_SC_sound E.s_pos.le hinvk_pos.le hs.2 hinvk.1
              have hepsVm : E.s / ((E.k : ℝ) * E.v) ≤ (epsVmHi : ℝ) / (SC : ℝ) := by
                rw [← div_div]
                exact cdiv_div_SC_sound (div_nonneg E.s_pos.le E.kR_pos.le) hvIv_pos hsInvk hvIv.1
              have hepsVm_nn : 0 ≤ epsVmHi :=
                nonneg_of_div_SC_ge (div_nonneg E.s_pos.le (mul_pos E.kR_pos E.v_pos).le) hepsVm
              set b1sBaseHi := cdiv (epsVmHi * mkEvalCtx.qIv.hi) SC
              have hb1sBase : (E.s / ((E.k : ℝ) * E.v)) * qVal ≤ (b1sBaseHi : ℝ) / (SC : ℝ) :=
                cdiv_mul_SC_sound (div_nonneg E.s_pos.le (mul_pos E.kR_pos E.v_pos).le)
                  qVal_pos.le hepsVm ctx_qIv_sound.2
              set rhsYHi := mkEvalCtx.qIv.hi +
                cdiv (cdiv (mkEvalCtx.omqIv.hi * rBigIv.hi) SC * invkHi) SC
              have hrhsY : qVal + (1 - qVal) * E.R / (E.k : ℝ) ≤ (rhsYHi : ℝ) / (SC : ℝ) := by
                have homq_nn : 0 ≤ 1 - qVal := by unfold qVal; norm_num
                have homqR : (1 - qVal) * E.R ≤
                    (cdiv (mkEvalCtx.omqIv.hi * rBigIv.hi) SC : ℝ) / (SC : ℝ) :=
                  cdiv_mul_SC_sound homq_nn E.R_pos.le ctx_omqIv_sound.2 hrBig.2
                have hdiv_k : (1 - qVal) * E.R / (E.k : ℝ) ≤
                    (cdiv (cdiv (mkEvalCtx.omqIv.hi * rBigIv.hi) SC * invkHi) SC : ℝ) / (SC : ℝ) := by
                  rw [div_eq_mul_one_div]
                  exact cdiv_mul_SC_sound (mul_nonneg homq_nn E.R_pos.le) hinvk_pos.le homqR hinvk.1
                dsimp [rhsYHi]; push_cast; rw [add_div]
                exact add_le_add ctx_qIv_sound.2 hdiv_k
              have hr2SD : inIv (Iv.mul mkEvalCtx.r2Iv (Iv.divPos sIv denomC1s))
                  ((rVal / E.gam) * E.R) := by
                have hid : (rVal / E.gam) * E.R = rVal ^ 2 * (E.s / (rVal + E.dV - E.v)) := by
                  unfold EscapeData.gam EscapeData.R
                  have hm1_eq := E.m1_eq
                  have hr_ne := rVal_pos.ne'
                  have hv_ne := E.v_pos.ne'
                  have hm1_ne := E.m1_pos.ne'
                  have hden_eq : rVal + E.dV - E.v = rVal * E.m1 := by
                    rw [hm1_eq]; field_simp [hr_ne]
                  rw [hden_eq]; field_simp [hr_ne, hv_ne, hm1_ne]
                rw [hid]
                exact Iv.mul_sound ctx_r2Iv_sound (Iv.divPos_sound hs hdenC1s hdenC1s_pos)
              have hr2VD : inIv (Iv.mul mkEvalCtx.r2Iv (Iv.divPos vIv denomC1s))
                  (rVal / E.gam) := by
                have hid : rVal / E.gam = rVal ^ 2 * (E.v / (rVal + E.dV - E.v)) := by
                  unfold EscapeData.gam
                  have hm1_eq := E.m1_eq
                  have hr_ne := rVal_pos.ne'
                  have hv_ne := E.v_pos.ne'
                  have hm1_ne := E.m1_pos.ne'
                  have hden_eq : rVal + E.dV - E.v = rVal * E.m1 := by
                    rw [hm1_eq]; field_simp [hr_ne]
                  rw [hden_eq]; field_simp [hr_ne, hv_ne, hm1_ne]
                rw [hid]
                exact Iv.mul_sound ctx_r2Iv_sound (Iv.divPos_sound hvIv hdenC1s hdenC1s_pos)
              exact {
                hs := hs
                hrs := hrs
                hp := hp
                hsqrtP := hsqrtP
                homr2S := Iv.mul_sound ctx_omr2Iv_sound hs
                hrBig := hrBig
                hrBig_pos := hrBig_pos
                hhRoot := hhRoot
                hhRoot_pos := hhRoot_pos
                hhRoot_le := hhRoot_le
                hrhsY := hrhsY
                hm2 := hm2Hi
                hvSq := (Iv.sq_sound hvIv).1
                hvSq_nn := Iv.sq_lo_nonneg vIv
                hrgRatio := hrgRatio
                hrgRatio_nn := hrgRatio_nn
                hepsVm := hepsVm
                hepsVm_nn := hepsVm_nn
                hrv := hrv
                hrv_pos := hrv_pos
                hl := hl
                hl_nn := hl_nn
                hk1s := hk1s
                hb1uBase := hb1uBase
                hb1sBase := hb1sBase
                hr2SD := hr2SD
                hr2VD := hr2VD }

theorem checkOuterFuel_sound {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E : EscapeData hn z) (him : 0 ≤ E.escDelta.im) (ifuel : Nat) :
    ∀ (ofuel : Nat) (uIv wIv rhoIv vF : Iv) (bs bs' : ByteStream),
      Iv.in01 uIv → Iv.in01 wIv → Iv.in01 rhoIv → 1000000000 ≤ vF.lo →
      inIv uIv (E.t / tMaxVal) → inIv wIv E.w → inIv rhoIv E.rho → inIv vF E.v →
      checkOuterFuel mkEvalCtx ifuel ofuel uIv wIv rhoIv vF bs = some bs' →
      False := by
  obtain ⟨zeta, hzeta0, hzeta1, uRe, huRe0, huRe1, hnorm_del, hre_del, him_del⟩ :=
    E.apollonius_param him
  have hz_unit : inIv ⟨0, SC⟩ zeta := by
    unfold inIv; simp only [Int.cast_zero, zero_div, div_self SC_ne_zero]
    exact ⟨hzeta0, hzeta1⟩
  have hu_sym : inIv ⟨-SC, SC⟩ uRe := by
    unfold inIv; push_cast; rw [neg_div, div_self SC_ne_zero]
    exact ⟨huRe0, huRe1⟩
  intro ofuel
  induction ofuel with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
      simp [checkOuterFuel] at h
  | succ fuel ih =>
      intro uIv wIv rhoIv vF bs bs' hu01 hw01 hrho01 hv_min hu hw hrho hv hchk
      unfold checkOuterFuel at hchk
      cases hrb : bs.readByte with
      | none => rw [hrb] at hchk; simp at hchk
      | some p =>
          rcases p with ⟨tag, bs1⟩
          rw [hrb] at hchk
          dsimp only at hchk
          by_cases ht0 : tag == 0
          · simp only [ht0, ↓reduceIte] at hchk
            cases hev : evalOuter mkEvalCtx uIv wIv rhoIv vF with
            | pruned =>
                exact (evalOuter_sound E hu01 hw01 hrho01 hu hw hrho hv).1 hev
            | failed => rw [hev] at hchk; simp at hchk
            | ok _ => rw [hev] at hchk; simp at hchk
          · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases ht1 : tag == 1
            · simp only [ht1, ↓reduceIte] at hchk
              cases hL : checkOuterFuel mkEvalCtx ifuel fuel uIv.splitMid.1 wIv rhoIv vF bs1 with
              | none => rw [hL] at hchk; simp at hchk
              | some bs2 =>
                  rw [hL] at hchk
                  obtain ⟨hu01L, hu01R⟩ := Iv.in01_splitMid hu01
                  rcases Iv.splitMid_sound hu with huL | huR
                  · exact ih _ _ _ _ _ _ hu01L hw01 hrho01 hv_min huL hw hrho hv hL
                  · exact ih _ _ _ _ _ _ hu01R hw01 hrho01 hv_min huR hw hrho hv hchk
            · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hchk
              by_cases ht2 : tag == 2
              · simp only [ht2, ↓reduceIte] at hchk
                cases hL : checkOuterFuel mkEvalCtx ifuel fuel uIv wIv.splitMid.1 rhoIv vF bs1 with
                | none => rw [hL] at hchk; simp at hchk
                | some bs2 =>
                    rw [hL] at hchk
                    obtain ⟨hw01L, hw01R⟩ := Iv.in01_splitMid hw01
                    rcases Iv.splitMid_sound hw with hwL | hwR
                    · exact ih _ _ _ _ _ _ hu01 hw01L hrho01 hv_min hu hwL hrho hv hL
                    · exact ih _ _ _ _ _ _ hu01 hw01R hrho01 hv_min hu hwR hrho hv hchk
              · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hchk
                by_cases ht3 : tag == 3
                · simp only [ht3, ↓reduceIte] at hchk
                  cases hL : checkOuterFuel mkEvalCtx ifuel fuel uIv wIv rhoIv.splitMid.1 vF bs1 with
                  | none => rw [hL] at hchk; simp at hchk
                  | some bs2 =>
                      rw [hL] at hchk
                      obtain ⟨hr01L, hr01R⟩ := Iv.in01_splitMid hrho01
                      rcases Iv.splitMid_sound hrho with hrL | hrR
                      · exact ih _ _ _ _ _ _ hu01 hw01 hr01L hv_min hu hw hrL hv hL
                      · exact ih _ _ _ _ _ _ hu01 hw01 hr01R hv_min hu hw hrR hv hchk
                · simp only [ht3, Bool.false_eq_true, ↓reduceIte] at hchk
                  by_cases ht4 : tag == 4
                  · simp only [ht4, ↓reduceIte] at hchk
                    cases hL : checkOuterFuel mkEvalCtx ifuel fuel uIv wIv rhoIv vF.splitMid.1 bs1 with
                    | none => rw [hL] at hchk; simp at hchk
                    | some bs2 =>
                        rw [hL] at hchk
                        obtain ⟨hvL_lo, hvR_lo⟩ := Iv.lo_le_splitMid (Iv.lo_le_hi_of_inIv hv)
                        rcases Iv.splitMid_sound hv with hvL | hvR
                        · exact ih _ _ _ _ _ _ hu01 hw01 hrho01 (hv_min.trans hvL_lo) hu hw hrho hvL hL
                        · exact ih _ _ _ _ _ _ hu01 hw01 hrho01 (hv_min.trans hvR_lo) hu hw hrho hvR hchk
                  · simp only [ht4, Bool.false_eq_true, ↓reduceIte] at hchk
                    by_cases ht5 : tag == 5
                    · simp only [ht5, ↓reduceIte] at hchk
                      cases hev : evalOuter mkEvalCtx uIv wIv rhoIv vF with
                      | pruned => rw [hev] at hchk; simp at hchk
                      | failed => rw [hev] at hchk; simp at hchk
                      | ok odata =>
                          rw [hev] at hchk
                          dsimp only at hchk
                          have hod := (evalOuter_sound E hu01 hw01 hrho01 hu hw hrho hv).2 hv_min odata hev
                          let hInitIv : Iv := ⟨odata.hRootLo, SC⟩
                          have hhInit : inIv hInitIv E.h :=
                            ⟨hod.hhRoot, by rw [div_self SC_ne_zero]; exact E.h_bounds.2.1⟩
                          have hy_sq1 : E.yUnit.im ^ 2 ≤ 1 ^ 2 := by
                            have hu_y := E.yUnit_re_sq_add_im_sq
                            nlinarith [sq_nonneg E.yUnit.re]
                          obtain ⟨hy_ge_m1, hy_le_p1⟩ := abs_le_of_sq_le_sq' hy_sq1 zero_le_one
                          let numRey0 := 4 * (Iv.sq hInitIv).lo + (Iv.sq odata.rBigIv).lo -
                            cdiv (odata.rhsYHi * odata.rhsYHi) SC
                          let yInitHi : Int :=
                            if numRey0 ≤ 0 then SC
                            else
                              let den0 := 4 * (Iv.mul hInitIv odata.rBigIv).hi
                              let rey0 := fdiv (numRey0 * SC) den0
                              if rey0 > SC then 0
                              else min SC (isqrtHi (max 0 (SC - fdiv (rey0 * rey0) SC) * SC))
                          have hyInit : inIv ⟨-yInitHi, yInitHi⟩ E.yUnit.im := by
                            dsimp only [yInitHi]
                            split_ifs with hnum0 hrey0
                            · unfold inIv; push_cast; rw [neg_div, div_self SC_ne_zero]
                              exact ⟨hy_ge_m1, hy_le_p1⟩
                            · obtain ⟨_, _, _, hrey_le⟩ :=
                                inner_rey_bounds hod hhInit hod.hhRoot_pos (Int.lt_of_not_ge hnum0)
                              have hgt1 : (1 : ℝ) < E.yUnit.re := by
                                have : (1 : ℝ) < (fdiv (numRey0 * SC) (4 * (Iv.mul hInitIv odata.rBigIv).hi) : ℝ) / (SC : ℝ) := by
                                  rw [lt_div_iff₀ SC_pos, one_mul]; exact_mod_cast hrey0
                                exact lt_of_lt_of_le this hrey_le
                              have hu_y := E.yUnit_re_sq_add_im_sq
                              exfalso; nlinarith [sq_nonneg E.yUnit.im]
                            · obtain ⟨_, _, hrey_nn, hrey_le⟩ :=
                                inner_rey_bounds hod hhInit hod.hhRoot_pos (Int.lt_of_not_ge hnum0)
                              obtain ⟨hy_lo, hy_hi⟩ := yUnit_im_in_yimMaxHi E hrey_nn hrey_le
                              set ym : Int := min SC (isqrtHi (max 0 (SC -
                                fdiv (fdiv (numRey0 * SC) (4 * (Iv.mul hInitIv odata.rBigIv).hi) *
                                  fdiv (numRey0 * SC) (4 * (Iv.mul hInitIv odata.rBigIv).hi)) SC) * SC))
                              have hhi : E.yUnit.im ≤ (ym : ℝ) / (SC : ℝ) := by
                                rw [le_div_iff₀ SC_pos]; dsimp only [ym]; push_cast
                                exact le_min (by linarith [SC_pos, mul_le_mul_of_nonneg_right hy_le_p1 SC_nonneg])
                                  ((le_div_iff₀ SC_pos).1 hy_hi)
                              have hlo : ((-ym : Int) : ℝ) / (SC : ℝ) ≤ E.yUnit.im := by
                                rw [Int.cast_neg, neg_div, neg_le]
                                rw [le_div_iff₀ SC_pos]; dsimp only [ym]; push_cast
                                have h1 : -E.yUnit.im ≤ 1 := by linarith
                                have h2 : -E.yUnit.im ≤ (isqrtHi (max 0 (SC -
                                    fdiv (fdiv (numRey0 * SC) (4 * (Iv.mul hInitIv odata.rBigIv).hi) *
                                      fdiv (numRey0 * SC) (4 * (Iv.mul hInitIv odata.rBigIv).hi)) SC) * SC) : ℝ) / (SC : ℝ) := by
                                  rw [Int.cast_neg, neg_div] at hy_lo; linarith
                                exact le_min (by linarith [SC_pos, mul_le_mul_of_nonneg_right h1 SC_nonneg])
                                  ((le_div_iff₀ SC_pos).1 h2)
                              exact ⟨hlo, hhi⟩
                          exact checkInnerFuel_sound ctx_qIv_sound ctx_rIv_sound ctx_rIv_lo_pos
                            ctx_omr2Iv_sound hod hzeta0 hzeta1 huRe0 huRe1
                            hnorm_del hre_del him_del
                            ifuel (0, 0, 0, 0, 0, 0) ⟨0, SC⟩ ⟨-SC, SC⟩ hInitIv ⟨-yInitHi, yInitHi⟩
                            bs1 bs' hz_unit hu_sym hhInit hyInit hchk
                    · simp only [ht5, Bool.false_eq_true, ↓reduceIte] at hchk
                      simp at hchk

theorem checkShard_sound {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E : EscapeData hn z) (him : 0 ≤ E.escDelta.im)
    {ofuel ifuel : Nat} {uIv wIv rhoIv vF : Iv} {words : List Nat}
    (hu01 : Iv.in01 uIv) (hw01 : Iv.in01 wIv) (hrho01 : Iv.in01 rhoIv)
    (hv_min : 1000000000 ≤ vF.lo)
    (hu : inIv uIv (E.t / tMaxVal)) (hw : inIv wIv E.w)
    (hrho : inIv rhoIv E.rho) (hv : inIv vF E.v)
    (hok : checkShard ofuel ifuel uIv wIv rhoIv vF words = true) :
    False := by
  unfold checkShard at hok
  dsimp only at hok
  cases hchk : checkOuterFuel mkEvalCtx ifuel ofuel uIv wIv rhoIv vF (ByteStream.ofWords words) with
  | none => rw [hchk] at hok; simp at hok
  | some bs' =>
      exact checkOuterFuel_sound E him ifuel ofuel uIv wIv rhoIv vF
        (ByteStream.ofWords words) bs' hu01 hw01 hrho01 hv_min hu hw hrho hv hchk

end TruthMines.TuranPowerSum
