module

public import TruthMines.Results.HadwigerNelson.MeshWindows

/-!
# An arithmetic checker for the anchor triangles

Only the two node indices are chosen. The clearance, the angular length,
the allowable motion in the vertical direction and a lower bound for
the resulting triangle area are calculated from the mesh.
-/

@[expose] public noncomputable section

open Set Real

namespace TruthMines.Results.HadwigerNelson.Grid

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
  | .high => decide (400000000000 ≤ p.a z ∧ p.b z < half)
  | .across => decide (280000000000 ≤ p.a z ∧ p.b z ≤ 475000000000)

def base (p : Span) (z : Mesh) (Z : Zone) :=
  (p.a z + p.b z) / 2 - if Z = .across then 0 else reach

def margin (p : Span) (z : Mesh) (Z : Zone) := z.minimum Z p.left p.right

def slope (p : Span) (z : Mesh) (Z : Zone) :=
  if Z = .across then Mesh.tilt else ceiling (p.margin z Z) (z.rise Z p.left p.right)

def length (p : Span) (z : Mesh) (Z : Zone) :=
  quotient (p.b z - p.a z) (chordHi (p.base z Z))

def share (Z : Zone) := if Z = .across then 400000000000 else scale

theorem share_pos (Z : Zone) : 0 < val (share Z) := by
  apply val_pos
  cases Z <;> decide

theorem share_le (Z : Zone) : val (share Z) ≤ 1 := by
  cases Z <;> norm_num [share, val, scale]

def weight (p : Span) (z : Mesh) (Z : Zone) :=
  let m := p.margin z Z
  down (share Z) (quotient (down m m) (2 * p.slope z Z))

def window (p : Span) (z : Mesh) (Z : Zone) : Window :=
  ⟨val (p.a z), val (p.b z), val (share Z) * val (p.margin z Z),
    val (share Z) * val (p.slope z Z), val (p.length z Z)⟩

def check (p : Span) (z : Mesh) (Z : Zone) : Bool :=
  p.inside z Z && decide (z.n ≤ p.left ∧ p.left < p.right ∧ p.right ≤ 4 * z.n ∧
    reach ≤ (p.a z + p.b z) / 2 ∧ (Z = .across ∨ 0 < z.rise Z p.left p.right) ∧
    0 < p.margin z Z ∧
    p.margin z Z ≤ reach ∧ 40 * p.margin z Z ≤ p.slope z Z)

variable {z : Mesh} {Z : Zone} {p : Span}

theorem inside_range (h : p.inside z Z = true) {t : ℝ} (ht : t ∈ Icc (val (p.a z)) (val (p.b z))) :
    Z.range t := by
  cases Z
  · obtain ⟨hl, hh⟩ := of_decide_eq_true h
    exact ⟨le_trans (by norm_num [val, scale] : (2/5 : ℝ) ≤ val 400000000000)
      ((val_mono hl).trans ht.1), (ht.2.trans_lt (val_strict hh)).trans_eq val_half⟩
  · obtain ⟨hl, hh⟩ := of_decide_eq_true h
    exact ⟨le_trans (by norm_num [val, scale] : (7/25 : ℝ) ≤ val 280000000000)
      ((val_mono hl).trans ht.1), (ht.2.trans (val_mono hh)).trans (by norm_num [val, scale])⟩

theorem base_le (h : reach ≤ (p.a z + p.b z) / 2) :
    val (p.base z Z) ≤ (p.window z Z).base Z := by
  have hh := val_mono (Nat.mul_div_le (p.a z + p.b z) 2)
  rw [val_mul, val_add] at hh
  push_cast at hh
  unfold base Window.base window
  split
  · rw [Nat.sub_zero]; linarith
  · rw [val_sub h, val_reach]; linarith

theorem slope_pos (p : Span) (z : Mesh) (Z : Zone) : 0 < p.slope z Z := by
  unfold slope
  split
  · decide
  · exact Nat.succ_pos _

theorem good (hz : z.Valid) (hs : z.gentle z.n = true) (h : p.check z Z = true) :
    (p.window z Z).Good hz.wave Z := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hi, ha, hab, hb, hr, hc, hm, hx, hv⟩ := h
  have ho : p.a z ≤ p.b z := Nat.mul_le_mul_right _ hab.le
  refine ⟨⟨val_mono ho, val_nonneg _, mul_pos (share_pos _) (val_pos (slope_pos ..)), ?_,
    fun _ ht => inside_range hi ht, ?_⟩,
    mul_nonneg (share_pos _).le (val_nonneg _), ?_, ?_⟩
  · have hh := (run_antitone (val_nonneg _) (base_le (Z := Z) hr)).trans (chord_hi _)
    exact (mul_le_mul_of_nonneg_left hh (val_nonneg (p.length z Z))).trans
      ((val_quotient _ _).trans_eq (val_sub ho))
  · intro t ht x v hx₀ hv₀ htri
    change x + val (share Z) * val (p.slope z Z) * v ≤ val (share Z) * val (p.margin z Z) at htri
    have hh := inside_range hi ht
    split
    next h =>
      subst Z
      have hd := hz.minimum_le ha hb hab hm ht
      change val (p.margin z .across) ≤ run t - hz.wave.r t at hd
      rw [slope, ite_eq_left rfl, show val (share .across) = 2/5 by norm_num [val, share, scale]] at htri
      have htg := hz.shift hs (by linarith [hh.1, hv₀.2] : 1/4 ≤ t - v)
        (by linarith [hv₀.1] : t - v ≤ t) (by linarith [hh.2])
      linarith
    next h =>
      rw [share, ite_eq_right h, val_scale, one_mul, one_mul] at htri
      refine hz.forward h ha hb hab hm ht hh hx₀ hv₀ (val_pos (slope_pos ..)) htri ?_
      rw [slope, ite_eq_right h]
      exact val_ceiling _ (hc.resolve_left h)
  · exact (mul_le_of_le_one_left (val_nonneg _) (share_le _)).trans ((val_mono hx).trans_eq val_reach)
  · have hh := val_mono hv
    rw [val_mul] at hh
    push_cast at hh
    change val (share Z) * val (p.margin z Z) ≤ val (share Z) * val (p.slope z Z) / 40
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (share_pos _).le

theorem weight_le (p : Span) (z : Mesh) (Z : Zone) :
    val (p.weight z Z) ≤ (p.window z Z).area := by
  have he := val_quotient_le (down (p.margin z Z) (p.margin z Z))
    (show 0 < 2 * p.slope z Z from Nat.mul_pos (by decide) (p.slope_pos _ _))
  rw [val_mul] at he
  push_cast at he
  have hh := he.trans (div_le_div_of_nonneg_right ((val_down _ _).trans_eq (sq _).symm)
    (mul_nonneg (by norm_num) (val_nonneg _)))
  refine (val_down _ _).trans ((mul_le_mul_of_nonneg_left hh (share_pos Z).le).trans_eq ?_)
  unfold Window.area window
  have hs := share_pos Z
  have hp := val_pos (p.slope_pos z Z)
  dsimp only
  field_simp

end Span
end TruthMines.Results.HadwigerNelson.Grid
