import TruthMines.HadwigerNelson.SweepSector

/-!
# Exact moments for the height sweep

These calculations keep all the powers of the grid denominator through
the computation of area and first moment. Each contribution is rounded
only once, down for the gain and up for the overlap expenditure.
-/

noncomputable section

open Set Real

namespace TruthMines.HadwigerNelson.Grid

structure Level where
  margin : ℕ
  rate : ℕ

namespace Level

def ramp (p : Level) : Ramp := ⟨val p.margin, val p.rate⟩

def empty : Level := ⟨0, 0⟩

def next (p q : Level) : Prop :=
  p.margin ≤ q.margin ∧ p.rate ≤ q.rate ∧ q.margin ≤ 15625000000

instance (p q : Level) : Decidable (p.next q) := by unfold next; infer_instance

def mass (p : Level) := p.margin ^ 2 * p.rate

def first (p : Level) := p.margin ^ 3 * p.rate

variable {p q : Level}

theorem nest (h : p.next q) : p.ramp.Nested q.ramp :=
  ⟨val_mono h.1, val_mono h.2.1⟩

theorem valid (h : p.next q) : q.ramp.Valid :=
  ⟨val_nonneg _, (val_mono h.2.2).trans_eq (by norm_num [val, scale, sweepDepth]), val_nonneg _⟩

theorem area_difference (h : p.next q) :
    q.ramp.area - p.ramp.area = ((q.mass - p.mass : ℕ) : ℝ) / (2 * (scale : ℝ)^3) := by
  have hh : p.mass ≤ q.mass :=
    Nat.mul_le_mul (Nat.pow_le_pow_left h.1 2) h.2.1
  rw [Nat.cast_sub hh]
  simp only [Ramp.area, ramp, mass, val, Nat.cast_mul, Nat.cast_pow]
  have hs := scale_real_pos
  field_simp

theorem moment_difference (h : p.next q) :
    q.ramp.moment - p.ramp.moment = ((q.first - p.first : ℕ) : ℝ) / (6 * (scale : ℝ)^4) := by
  have hh : p.first ≤ q.first :=
    Nat.mul_le_mul (Nat.pow_le_pow_left h.1 3) h.2.1
  rw [Nat.cast_sub hh]
  simp only [Ramp.moment, ramp, first, val, Nat.cast_mul, Nat.cast_pow]
  have hs := scale_real_pos
  field_simp

end Level

/-- Node indices in the sector, followed by intercept and slope of a
bound on the angular width of the alternate obstruction. -/
structure Patch where
  left : ℕ
  right : ℕ
  head : ℕ
  rise : ℕ

namespace Patch

def forecast (b : Patch) : Forecast := ⟨val b.head, val b.rise⟩

def angle (b : Patch) (z : Mesh) (L : ℕ) :=
  min L (down 2157000000000 (z.node b.right - z.node b.left))

def gross (b : Patch) (p q : Level) (h : ℕ) :=
  3 * (q.mass - p.mass) * (h - b.head) * scale

def loss (b : Patch) (p q : Level) := (q.first - p.first) * b.rise

def gain (b : Patch) (p q : Level) (h : ℕ) :=
  (b.gross p q h - b.loss p q) * 1000 / (6 * 2188 * scale ^ 4)

def debt (p q : Level) (h L : ℕ) :=
  (q.mass - p.mass) * h * 1000 / (2 * 2188 * L * scale ^ 2) + 1

variable {p q : Level} {h L : ℕ} {b : Patch}

theorem forecast_valid (b : Patch) : b.forecast.Valid :=
  ⟨val_nonneg _, val_nonneg _⟩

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

theorem le_debt (hn : p.next q) (hl : 0 < L) :
    layerDebt p.ramp q.ramp (val h) (val L) ≤ val (debt p q h L) := by
  have he : ((q.mass - p.mass : ℕ) : ℝ) * h * 1000 <
      2 * 2188 * (L : ℝ) * (scale : ℝ)^2 * (debt p q h L : ℝ) := by
    unfold debt
    have hh : 0 < 2 * 2188 * L * scale ^ 2 := by have := scale_pos; positivity
    exact_mod_cast Nat.lt_mul_div_succ ((q.mass - p.mass) * h * 1000) hh
  rw [layerDebt, Level.area_difference hn]
  have hs := scale_real_pos
  have hl' : 0 < (L : ℝ) := by exact_mod_cast hl
  unfold val
  field_simp
  linarith

theorem angle_le (b : Patch) (z : Mesh) (L : ℕ) (hb : b.left ≤ b.right) :
    val (b.angle z L) ≤ 2157/1000 * (val (z.node b.right) - val (z.node b.left)) := by
  have hn : z.node b.left ≤ z.node b.right :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _
  refine (val_mono (min_le_right ..)).trans ((val_down ..).trans_eq ?_)
  rw [val_sub hn, show val 2157000000000 = 2157/1000 by norm_num [val, scale]]

end Patch
end TruthMines.HadwigerNelson.Grid
