import TruthMines.HadwigerNelson.WindowCheck
import TruthMines.HadwigerNelson.OverlapOrder

/-!
# Certifying the reduction in the anchor count

The windows in each family have increasing lengths and decreasing
lower bounds on their areas. Summation by parts assigns the drop in
area to each length. These nonnegative weights can then be compared
with the terms from the angular sweep.
-/

noncomputable section

open Set Real

namespace TruthMines.HadwigerNelson.Grid

namespace Mesh

def windows (z : Mesh) (Z : Zone) (ps : List Span) := ps.map (fun p => p.window z Z)

def weight (z : Mesh) (Z : Zone) : List Span → ℕ
  | [] => 0
  | p :: _ => p.weight z Z

def credits (z : Mesh) (Z : Zone) : List Span → List ArcWeight
  | [] => []
  | p :: ps => ⟨p.length z Z, p.weight z Z - z.weight Z ps⟩ :: z.credits Z ps

def ordered (z : Mesh) (Z : Zone) : ℕ → List Span → Bool
  | _, [] => true
  | l, p :: ps => p.check z Z && decide (l ≤ p.length z Z ∧ z.weight Z ps ≤ p.weight z Z) &&
      z.ordered Z (p.length z Z) ps

variable {z : Mesh} {Z : Zone} {l : ℕ} {ps : List Span}

theorem chain (hz : z.Valid) (hs : z.gentle z.n = true) (hc : z.ordered Z l ps = true) :
    Window.Chain hz.wave Z (val l) (z.windows Z ps) := by
  induction ps generalizing l with
  | nil => trivial
  | cons p ps ih =>
    rw [ordered, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨Span.good hz hs hc.1.1, val_mono hc.1.2.1, ih hc.2⟩

theorem revenue_le (S : Finset ℝ) (hc : z.ordered Z l ps = true) :
    ArcWeight.value (overlap S) (z.credits Z ps) - val (z.weight Z ps) * overlap S (val l) ≤
      Window.revenue S (val l) (z.windows Z ps) := by
  induction ps generalizing l with
  | nil => simp [windows, weight, credits, Window.revenue]
  | cons p ps ih =>
    rw [ordered, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨_, hl, hw⟩, hr⟩ := hc
    have hi := ih hr
    have ha := mul_le_mul_of_nonneg_right (p.weight_le z Z)
      (sub_nonneg.mpr (overlap_mono S (val_mono hl)))
    rw [weight, credits, ArcWeight.value_cons, val_sub hw, windows, List.map_cons, Window.revenue]
    change _ ≤ (p.window z Z).area * (overlap S (val (p.length z Z)) - overlap S (val l)) +
      Window.revenue S (val (p.length z Z)) (z.windows Z ps)
    linarith

end Mesh

structure Portfolio where
  low : List Span
  high : List Span
  across : List Span

namespace Portfolio

def credits (p : Portfolio) (z : Mesh) :=
  z.credits .low p.low ++ z.credits .high p.high ++ z.credits .across p.across

def check (p : Portfolio) (z : Mesh) : Bool :=
  z.gentle z.n && z.ordered .low 0 p.low && z.ordered .high 0 p.high && z.ordered .across 0 p.across

theorem anchor_bound {p : Portfolio} {z : Mesh} (S : Finset ℝ)
    (hz : z.Valid) (hp : p.check z = true) :
    hz.wave.anchor S ≤
      2 * (S.card * z.estimate - ArcWeight.value (overlap S) (p.credits z)) := by
  simp only [check, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨hg, ha⟩, hb⟩, hc⟩ := hp
  have h (Z : Zone) (ps : List Span) (hs : z.ordered Z 0 ps = true) :
      Window.Chain hz.wave Z 0 (z.windows Z ps) := by simpa using Mesh.chain hz hg hs
  have hh := hz.wave.anchor_le S (h _ _ ha) (h _ _ hb) (h _ _ hc)
  have ht := add_le_add (add_le_add (Mesh.revenue_le S ha) (Mesh.revenue_le S hb))
    (Mesh.revenue_le S hc)
  simp only [val_zero, overlap_zero, mul_zero, sub_zero] at ht
  rw [credits, ArcWeight.value_append, ArcWeight.value_append]
  exact hh.trans (mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_left hz.principal (Nat.cast_nonneg _)) ht) (by norm_num))

def certifies (p : Portfolio) (z : Mesh) (budget : ℕ) : Bool :=
  z.check && p.check z && decide (z.total z.n ≤ budget)

/-- The output is one wave that works uniformly for every finite set of directions. -/
theorem sound {p : Portfolio} {z : Mesh} {budget : ℕ} (hc : p.certifies z budget = true) :
    ∃ W : Wave, W.w = val z.w ∧ ∀ S : Finset ℝ, W.anchor S ≤
      2 * (S.card * (val z.step * val budget / 2) - ArcWeight.value (overlap S) (p.credits z)) := by
  simp only [certifies, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hz, hp⟩, hb⟩ := hc
  refine ⟨(Mesh.of_check hz).wave, rfl, fun S => (anchor_bound S (Mesh.of_check hz) hp).trans ?_⟩
  have he : z.estimate ≤ val z.step * val budget / 2 := by
    unfold Mesh.estimate
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (val_mono hb) (by norm_num)) (val_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)) le_rfl) (by norm_num)

end Portfolio
end TruthMines.HadwigerNelson.Grid
