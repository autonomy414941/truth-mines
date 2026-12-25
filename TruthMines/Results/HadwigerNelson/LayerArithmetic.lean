module

public import TruthMines.Results.HadwigerNelson.SweepSector

/-!
# Exact moments for the height sweep

These calculations keep all the powers of the grid denominator through
the computation of area and first moment. Each contribution is rounded
only once, down for the gain and up for the overlap expenditure.
-/

@[expose] public noncomputable section

open Set Real

namespace TruthMines.Results.HadwigerNelson.Grid

theorem product_le {a b d e : ℕ} (h : a * b ≤ d * e) : val a * val b ≤ val d * val e := by
  unfold val
  have hh : (a : ℝ) * b ≤ d * (e : ℝ) := by exact_mod_cast h
  have h₀ := scale_real_pos
  field_simp
  exact hh

structure Level where
  margin : ℕ
  rate : ℕ

namespace Level

def ramp (p : Level) : Ramp := ⟨val p.margin, val p.rate⟩

def empty : Level := ⟨0, 0⟩

def next (p q : Level) : Prop :=
  p.margin ≤ q.margin ∧ p.margin * p.rate ≤ q.margin * q.rate ∧ q.margin ≤ 15625000000

instance (p q : Level) : Decidable (p.next q) := by unfold next; infer_instance

def mass (p : Level) := p.margin ^ 2 * p.rate

def first (p : Level) := p.margin ^ 3 * p.rate

variable {p q : Level}

theorem nest (h : p.next q) : p.ramp.Nested q.ramp :=
  ⟨val_mono h.1, product_le h.2.1, val_nonneg _⟩

theorem valid (h : p.next q) : q.ramp.Valid :=
  ⟨val_nonneg _, (val_mono h.2.2).trans_eq (by norm_num [val, scale, sweepDepth]), val_nonneg _⟩

theorem area_difference (h : p.next q) :
    q.ramp.area - p.ramp.area = ((q.mass - p.mass : ℕ) : ℝ) / (2 * (scale : ℝ)^3) := by
  have hh : p.mass ≤ q.mass :=
    by simpa only [mass, sq, mul_assoc] using Nat.mul_le_mul h.1 h.2.1
  rw [Nat.cast_sub hh]
  simp only [Ramp.area, ramp, mass, val, Nat.cast_mul, Nat.cast_pow]
  have hs := scale_real_pos
  field_simp

theorem moment_difference (h : p.next q) :
    q.ramp.moment - p.ramp.moment = ((q.first - p.first : ℕ) : ℝ) / (6 * (scale : ℝ)^4) := by
  have hh : p.first ≤ q.first :=
    by simpa only [first, pow_succ, mul_assoc] using
      Nat.mul_le_mul (Nat.pow_le_pow_left h.1 2) h.2.1
  rw [Nat.cast_sub hh]
  simp only [Ramp.moment, ramp, first, val, Nat.cast_mul, Nat.cast_pow]
  have hs := scale_real_pos
  field_simp

end Level

/-- Node indices in the sector, followed by intercept and slope of a
bound on the angular width of the alternate obstruction. The final
field counts interior division points of the common interval. -/
structure Patch where
  left : ℕ
  right : ℕ
  head : ℕ
  rise : ℕ
  cuts : ℕ

namespace Patch

def forecast (b : Patch) : Forecast := ⟨val b.head, val b.rise⟩

def angle (b : Patch) (z : Mesh) (L : ℕ) :=
  min L (down 2157000000000 (z.node b.right - z.node b.left))

def top (b : Patch) (q : Level) := b.head + up b.rise q.margin

def piece (b : Patch) (q : Level) (h : ℕ) := (h - b.top q) / (b.cuts + 1)

def gross (b : Patch) (p q : Level) (h : ℕ) :=
  3 * (q.mass - p.mass) * (h - b.head) * scale

def loss (b : Patch) (p q : Level) := (q.first - p.first) * b.rise

def gain (b : Patch) (p q : Level) (h : ℕ) :=
  (b.gross p q h - b.loss p q) * 1000 / (6 * 2188 * scale ^ 4)

def credit (p q : Level) := (q.mass - p.mass) * 1000 / (2 * 2188 * scale ^ 2)

def tailCredit (p q : Level) :=
  (q.first - p.first) * 1000 / (6 * q.margin * 2188 * scale ^ 2)

def mean (b : Patch) (p q : Level) :=
  b.head + b.loss p q / (3 * (q.mass - p.mass) * scale)

variable {p q : Level} {h : ℕ} {b : Patch}

theorem forecast_valid (b : Patch) : b.forecast.Valid :=
  ⟨val_nonneg _, val_nonneg _⟩

theorem top_le (b : Patch) (q : Level) :
    b.forecast.upper q.ramp.margin ≤ val (b.top q) := by
  rw [top, val_add]
  exact add_le_add_right (val_up ..) _

theorem piece_le (hb : b.cuts = 0 ∨ b.top q ≤ h) :
    b.cuts = 0 ∨ val (b.top q) + (b.cuts+1:ℝ) * val (b.piece q h) ≤ val h := by
  refine hb.imp_right (fun ht => ?_)
  have he := val_mono (Nat.mul_div_le (h - b.top q) (b.cuts+1))
  rw [val_mul, val_sub ht, Nat.cast_add, Nat.cast_one] at he
  exact le_sub_iff_add_le'.mp he

theorem gain_le (hn : p.next q) (hb : b.head ≤ h) (hl : b.loss p q ≤ b.gross p q h) :
    val (b.gain p q h) ≤ layerGain p.ramp q.ramp b.forecast (val h) := by
  have he : (b.gain p q h : ℝ) * (6 * 2188 * (scale : ℝ)^4) ≤
      ((b.gross p q h - b.loss p q : ℕ) : ℝ) * 1000 := by
    exact_mod_cast Nat.div_mul_le_self ((b.gross p q h - b.loss p q) * 1000) (6 * 2188 * scale ^ 4)
  rw [Nat.cast_sub hl, gross, loss] at he
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hb] at he
  rw [layerGain, Level.area_difference hn, Level.moment_difference hn]
  simp only [val, forecast]
  have hs := scale_real_pos
  field_simp
  linarith

theorem credit_bounds (hn : p.next q) :
    val (credit p q) ≤ layerWeight p.ramp q.ramp ∧
      layerWeight p.ramp q.ramp ≤ val (credit p q + 1) := by
  let m := q.mass - p.mass
  let d := 2 * 2188 * scale ^ 2
  have hh : 0 < d := by unfold d; have := scale_pos; positivity
  have h₁ : (credit p q : ℝ) * (2 * 2188 * (scale : ℝ)^2) ≤ (m : ℝ) * 1000 := by
    exact_mod_cast Nat.div_mul_le_self (m * 1000) d
  have h₂ : (m : ℝ) * 1000 < 2 * 2188 * (scale : ℝ)^2 * ((credit p q + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ (m * 1000) hh
  rw [layerWeight, Level.area_difference hn]
  have hs := scale_real_pos
  unfold val
  dsimp only [m] at h₁ h₂
  constructor <;> field_simp <;> linarith

theorem tail_bounds (hn : p.next q) :
    val (tailCredit p q) ≤ endWeight p.ramp q.ramp ∧
      endWeight p.ramp q.ramp ≤ val (tailCredit p q + 1) := by
  rw [endWeight, Level.moment_difference hn]
  by_cases hq : q.margin = 0
  · simpa [tailCredit, Level.ramp, hq] using val_nonneg 1
  let m := q.first - p.first
  let d := 6 * q.margin * 2188 * scale ^ 2
  have hh : 0 < d := by unfold d; have := scale_pos; positivity
  have h₁ : (tailCredit p q : ℝ) * (6 * q.margin * 2188 * (scale : ℝ)^2) ≤ (m : ℝ) * 1000 := by
    exact_mod_cast Nat.div_mul_le_self (m * 1000) d
  have h₂ : (m : ℝ) * 1000 <
      6 * q.margin * 2188 * (scale : ℝ)^2 * ((tailCredit p q + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ (m * 1000) hh
  have hs := scale_real_pos
  simp only [Level.ramp, val]
  dsimp only [m] at h₁ h₂
  constructor <;> field_simp <;> linarith

theorem half_bounds (hn : p.next q) :
    val (credit p q / 2) ≤ layerWeight p.ramp q.ramp / 2 ∧
      layerWeight p.ramp q.ramp / 2 ≤ val (credit p q / 2 + 1) ∧
      (layerWeight p.ramp q.ramp - endWeight p.ramp q.ramp) / 2 ≤
        val ((credit p q + 1 - tailCredit p q) / 2 + 1) ∧
      endWeight p.ramp q.ramp / 2 ≤ val (tailCredit p q / 2 + 1) := by
  obtain ⟨hl, hh⟩ := credit_bounds hn
  obtain ⟨ht, ht'⟩ := tail_bounds hn
  have h₀ := val_mono (Nat.mul_div_le (credit p q) 2)
  rw [val_mul, Nat.cast_ofNat] at h₀
  have half (k : ℕ) := val_mono (show k + 1 ≤ 2 * (k / 2 + 1) by omega)
  simp only [val_mul, Nat.cast_ofNat] at half
  have h₁ := half (credit p q)
  have h₂ := half (tailCredit p q)
  have h₃ := (val_sub_le (credit p q + 1) (tailCredit p q)).trans
    ((val_mono (Nat.le_succ _)).trans (half _))
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem mean_bound (b : Patch) (hn : p.next q) :
    MeanBound p.ramp q.ramp b.forecast (val (b.mean p q)) := by
  let k := 3 * (q.mass - p.mass) * scale
  have hh : ((b.loss p q / k : ℕ) : ℝ) * (3 * ((q.mass - p.mass : ℕ) : ℝ) * scale) ≤
      (b.loss p q : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (b.loss p q) k
  have hi : ((b.loss p q / k : ℕ) : ℝ) * (3 * ((q.mass - p.mass : ℕ) : ℝ) * scale) ≤
      ((q.first - p.first : ℕ) : ℝ) * b.rise := hh.trans_eq (Nat.cast_mul _ _)
  rw [MeanBound, Level.area_difference hn, Level.moment_difference hn, mean, val_add]
  simp only [forecast, add_sub_cancel_left, val]
  have hs := scale_real_pos
  change ((q.mass - p.mass : ℕ) : ℝ) / (2 * (scale : ℝ)^3) *
    (((b.loss p q / k : ℕ) : ℝ) / scale) ≤ _
  generalize ((b.loss p q / k : ℕ) : ℝ) = t at hi ⊢
  field_simp
  linarith only [hi]

theorem angle_le (b : Patch) (z : Mesh) (L : ℕ) (hb : b.left ≤ b.right) :
    val (b.angle z L) ≤ 2157/1000 * (val (z.node b.right) - val (z.node b.left)) := by
  have hn : z.node b.left ≤ z.node b.right :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
  refine (val_mono (min_le_right ..)).trans ((val_down ..).trans_eq ?_)
  rw [val_sub hn, show val 2157000000000 = 2157/1000 by norm_num [val, scale]]

end Patch
end TruthMines.Results.HadwigerNelson.Grid
