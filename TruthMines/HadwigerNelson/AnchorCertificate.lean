import TruthMines.HadwigerNelson.WindowCheck
import TruthMines.HadwigerNelson.OverlapSupport

/-!
# Certifying the reduction in the anchor count

List windows in increasing length and decreasing (rounded) area. The
first moment of the areas, taken against length increments, determines
which single angular overlap they can pay for. A supporting line is used
only after summing, so short windows also contribute.
-/

noncomputable section

open Set Real

namespace TruthMines.HadwigerNelson.Grid

namespace Mesh

def windows (z : Mesh) (Z : Zone) (ps : List Span) := ps.map (fun p => p.window z Z)

def weight (z : Mesh) (Z : Zone) : List Span → ℕ
  | [] => 0
  | p :: _ => p.weight z Z

def moment (z : Mesh) (Z : Zone) : ℕ → List Span → ℕ
  | _, [] => 0
  | l, p :: ps => down (p.weight z Z) (p.length z Z - l) + z.moment Z (p.length z Z) ps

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

theorem revenue_le (S : Finset ℝ) {L γ : ℝ} (hg : 0 ≤ γ)
    (ht : ∀ x : ℝ, 0 ≤ x → overlap S L + γ * (x - L) ≤ overlap S x)
    (hc : z.ordered Z l ps = true) :
    val (z.weight Z ps) * (overlap S L + γ * (val l - L) - overlap S (val l)) +
      γ * val (z.moment Z l ps) ≤ Window.revenue S (val l) (z.windows Z ps) := by
  induction ps generalizing l with
  | nil => simp [windows, weight, moment, Window.revenue]
  | cons p ps ih =>
    rw [ordered, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨_, hl, hw⟩, hr⟩ := hc
    have hi := ih hr
    have hh := mul_le_mul_of_nonneg_left (ht (val (p.length z Z)) (val_nonneg _))
      (sub_nonneg.mpr (val_mono hw))
    have ha := mul_le_mul_of_nonneg_right (p.weight_le z Z)
      (sub_nonneg.mpr (overlap_mono S (val_mono hl)))
    have hd := val_down (p.weight z Z) (p.length z Z - l)
    rw [val_sub hl] at hd
    rw [weight, moment, val_add, windows, List.map_cons, Window.revenue]
    change _ ≤ (p.window z Z).area * (overlap S (val (p.length z Z)) - overlap S (val l)) +
      Window.revenue S (val (p.length z Z)) (z.windows Z ps)
    linarith [mul_le_mul_of_nonneg_left hd hg]

end Mesh

structure Portfolio where
  low : List Span
  high : List Span
  across : List Span

namespace Portfolio

def weight (p : Portfolio) (z : Mesh) :=
  z.weight .low p.low + z.weight .high p.high + z.weight .across p.across

def moment (p : Portfolio) (z : Mesh) :=
  z.moment .low 0 p.low + z.moment .high 0 p.high + z.moment .across 0 p.across

def check (p : Portfolio) (z : Mesh) (L : ℕ) : Bool :=
  z.gentle z.n && z.ordered .low 0 p.low && z.ordered .high 0 p.high && z.ordered .across 0 p.across &&
    decide (up (p.weight z) L ≤ p.moment z)

theorem anchor_bound {p : Portfolio} {z : Mesh} {L : ℕ} (S : Finset ℝ)
    (hz : z.Valid) (hp : p.check z L = true) :
    hz.wave.anchor S ≤ 2 * (S.card * z.estimate - val (p.weight z) * overlap S (val L)) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨hg', ha⟩, hb⟩, hc⟩, hm⟩ := hp
  have h (Z : Zone) (ps : List Span) (hs : z.ordered Z 0 ps = true) :
      Window.Chain hz.wave Z 0 (z.windows Z ps) := by simpa using Mesh.chain hz hg' hs
  have hh := hz.wave.anchor_le S (h _ _ ha) (h _ _ hb) (h _ _ hc)
  obtain ⟨γ, hg, _, ht⟩ := overlap_support S (val L)
  have he := (val_up (p.weight z) L).trans (val_mono hm)
  have ht' := add_le_add (add_le_add (Mesh.revenue_le S hg ht ha) (Mesh.revenue_le S hg ht hb))
    (Mesh.revenue_le S hg ht hc)
  simp only [val_zero, overlap_zero] at ht'
  have hl := mul_le_mul_of_nonneg_left he hg
  unfold weight moment at hl
  simp only [val_add] at hl
  rw [weight, val_add, val_add]
  linarith [mul_le_mul_of_nonneg_left hz.principal (Nat.cast_nonneg (α := ℝ) S.card)]

end Portfolio
end TruthMines.HadwigerNelson.Grid

namespace TruthMines.HadwigerNelson.Grid

def Portfolio.certifies (p : Portfolio) (z : Mesh) (L budget credit : ℕ) : Bool :=
  z.check && p.check z L && decide (z.total z.n ≤ budget ∧ credit ≤ p.weight z)

/-- The output of the certificate is one wave that works uniformly
for every finite set of edge directions. -/
theorem Portfolio.sound {p : Portfolio} {z : Mesh} {L budget credit : ℕ}
    (hc : p.certifies z L budget credit = true) :
    ∃ W : Wave, W.w = val z.w ∧ ∀ S : Finset ℝ, W.anchor S ≤
      2 * (S.card * (val z.step * val budget / 2) - val credit * overlap S (val L)) := by
  simp only [certifies, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hz, hp⟩, hb, hw⟩ := hc
  refine ⟨(Mesh.of_check hz).wave, rfl, fun S => (anchor_bound S (Mesh.of_check hz) hp).trans ?_⟩
  have he : z.estimate ≤ val z.step * val budget / 2 := by
    unfold Mesh.estimate
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (val_mono hb) (by norm_num)) (val_nonneg _)
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) S.card))
    (mul_le_mul_of_nonneg_right (val_mono hw) (overlap_nonneg _ (val_nonneg _)))) (by norm_num)

end TruthMines.HadwigerNelson.Grid
