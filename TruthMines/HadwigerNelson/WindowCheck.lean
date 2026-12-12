import TruthMines.HadwigerNelson.MeshWindows

/-!
# An arithmetic checker for the anchor triangles

Only the two node indices are chosen. The clearance, the angular length,
the allowable motion in the vertical direction and a lower bound for
the resulting triangle area are calculated from the mesh.
-/

noncomputable section

open Set Real

namespace TruthMines.HadwigerNelson.Grid

def reach : ℕ := 25000000000

@[simp] theorem val_reach : val reach = 1 / 40 := by norm_num [val, reach, scale]

structure Span where
  left : ℕ
  right : ℕ

namespace Span

def a (p : Span) (z : Mesh) := z.level p.left
def b (p : Span) (z : Mesh) := z.level p.right

def inside (p : Span) (z : Mesh) (Z : Zone) : Bool :=
  match Z with
  | .low => decide (200000000000 ≤ p.a z ∧ p.b z ≤ 350000000000)
  | .high => decide (400000000000 ≤ p.a z ∧ p.b z < half)
  | .across => decide (280000000000 ≤ p.a z ∧ p.b z ≤ 475000000000)

def base (p : Span) (z : Mesh) (Z : Zone) :=
  if Z = .across then p.a z else p.a z - reach

def top (p : Span) (z : Mesh) (Z : Zone) :=
  if Z = .across then p.b z + reach else p.b z

def slope (p : Span) (z : Mesh) (Z : Zone) := ceiling (p.top z Z) (chord (p.top z Z))

def length (p : Span) (z : Mesh) (Z : Zone) :=
  quotient (p.b z - p.a z) (chordHi (p.base z Z))

def margin (p : Span) (z : Mesh) (Z : Zone) := z.minimum Z p.left p.right

def weight (p : Span) (z : Mesh) (Z : Zone) :=
  let m := p.margin z Z
  quotient (down m m) (2 * p.slope z Z)

def window (p : Span) (z : Mesh) (Z : Zone) : Window :=
  ⟨val (p.a z), val (p.b z), val (p.margin z Z), val (p.slope z Z), val (p.length z Z)⟩

def check (p : Span) (z : Mesh) (Z : Zone) : Bool :=
  p.inside z Z && decide (z.n ≤ p.left ∧ p.left < p.right ∧ p.right ≤ 4 * z.n ∧
    reach ≤ p.a z ∧ 0 < chord (p.top z Z) ∧ 0 < p.margin z Z ∧
    p.margin z Z ≤ reach ∧ 40 * p.margin z Z ≤ p.slope z Z)

variable {z : Mesh} {Z : Zone} {p : Span}

theorem inside_range (h : p.inside z Z = true) {t : ℝ} (ht : t ∈ Icc (val (p.a z)) (val (p.b z))) :
    Z.range t := by
  cases Z
  · obtain ⟨hl, hh⟩ := of_decide_eq_true h
    exact ⟨le_trans (by norm_num [val, scale] : (1/5 : ℝ) ≤ val 200000000000)
      ((val_mono hl).trans ht.1), (ht.2.trans (val_mono hh)).trans (by norm_num [val, scale])⟩
  · obtain ⟨hl, hh⟩ := of_decide_eq_true h
    exact ⟨le_trans (by norm_num [val, scale] : (2/5 : ℝ) ≤ val 400000000000)
      ((val_mono hl).trans ht.1), (ht.2.trans_lt (val_strict hh)).trans_eq val_half⟩
  · obtain ⟨hl, hh⟩ := of_decide_eq_true h
    exact ⟨le_trans (by norm_num [val, scale] : (7/25 : ℝ) ≤ val 280000000000)
      ((val_mono hl).trans ht.1), (ht.2.trans (val_mono hh)).trans (by norm_num [val, scale])⟩

theorem top_eq (p : Span) (z : Mesh) (Z : Zone) :
    (p.window z Z).top Z = val (p.top z Z) := by
  unfold Window.top window top
  split <;> simp only [val_add, val_reach]

theorem base_eq (h : reach ≤ p.a z) : (p.window z Z).base Z = val (p.base z Z) := by
  unfold Window.base window base
  split <;> simp only [val_sub h, val_reach]

theorem slope_pos (p : Span) (z : Mesh) (Z : Zone) : 0 < p.slope z Z :=
  Nat.succ_pos _

theorem good (hz : z.Valid) (h : p.check z Z = true) : (p.window z Z).Good hz.wave Z := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hi, ha, hab, hb, hr, hc, hm, hx, hv⟩ := h
  have ho : p.a z ≤ p.b z := Nat.mul_le_mul_right _ hab.le
  refine ⟨⟨val_mono ho, val_nonneg _, val_pos (slope_pos ..), ?_, ?_,
    fun _ ht => inside_range hi ht, fun _ ht => hz.minimum_le ha hb hab hm ht⟩,
    val_nonneg _, (val_mono hx).trans_eq val_reach, ?_⟩
  · rw [top_eq]
    exact (val_ceiling _ hc).trans (mul_le_mul_of_nonneg_left (chord_lo _) (val_nonneg _))
  · rw [base_eq hr]
    exact (mul_le_mul_of_nonneg_left (chord_hi _) (val_nonneg (p.length z Z))).trans
      ((val_quotient _ _).trans_eq (val_sub ho))
  · have hh := val_mono hv
    rw [val_mul] at hh
    push_cast at hh
    change val (p.margin z Z) ≤ val (p.slope z Z) / 40
    linarith

theorem weight_le (p : Span) (z : Mesh) (Z : Zone) :
    val (p.weight z Z) ≤ (p.window z Z).area := by
  have he := val_quotient_le (down (p.margin z Z) (p.margin z Z))
    (show 0 < 2 * p.slope z Z from Nat.mul_pos (by decide) (p.slope_pos _ _))
  rw [val_mul] at he
  push_cast at he
  exact he.trans (div_le_div_of_nonneg_right ((val_down _ _).trans_eq (sq _).symm)
    (mul_nonneg (by norm_num) (val_nonneg _)))

end Span
end TruthMines.HadwigerNelson.Grid
