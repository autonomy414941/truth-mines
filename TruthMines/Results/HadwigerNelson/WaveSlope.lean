module

public import TruthMines.Results.HadwigerNelson.WaveMesh

/-!
# Translating a backward sight line

An anchor at height `v` looking back at a fixed angle of sine `-z`
meets the reflected part of the wave at height `z - v`. We bound
the motion of that cut by comparing successive knots.
-/

@[expose] public noncomputable section

open Set Real

namespace TruthMines.Results.HadwigerNelson.Grid.Mesh

/-- Upper bound on the decrease in radius per unit of height. -/
def tilt : ℕ := 418000000000

def gentle (z : Mesh) : ℕ → Bool
  | 0 => true
  | i+1 => z.gentle i &&
      decide (z.cut (z.node i) ≤ z.cut (z.node (i+1)) + down tilt z.step)

variable {z : Mesh}

private theorem glue {a b c : ℝ} {f : ℝ → ℝ} (h : MonotoneOn f (Icc a b))
    (h' : MonotoneOn f (Icc b c)) : MonotoneOn f (Icc a c) := by
  intro x hx y hy hxy
  rcases le_total y b with hb | hb
  · exact h ⟨hx.1, hxy.trans hb⟩ ⟨hy.1, hb⟩ hxy
  rcases le_total b x with ha | ha
  · exact h' ⟨ha, hx.2⟩ ⟨hb, hy.2⟩ hxy
  exact (h ⟨hx.1, ha⟩ ⟨hx.1.trans ha, le_rfl⟩ ha).trans
    (h' ⟨le_rfl, hb.trans hy.2⟩ ⟨hb, hy.2⟩ hb)

namespace Valid

variable (h : z.Valid)
include h

theorem monotone_part {i : ℕ} (hi : i < z.n)
    (hs : z.cut (z.node i) ≤ z.cut (z.node (i+1)) + down tilt z.step) :
    MonotoneOn (fun x => h.wave.r x + val tilt * x)
      (Icc (val (z.node i)) (val (z.node (i+1)))) := by
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := in_part h.positive hx
  obtain ⟨v, hv, rfl⟩ := in_part h.positive hy
  dsimp only
  rw [h.radius hi hu, h.radius hi hv, val_part, val_part]
  rw [val_part, val_part, add_le_add_iff_left,
    mul_le_mul_iff_left₀ (val_pos h.positive), add_le_add_iff_left] at hxy
  have hh := val_mono hs
  rw [val_add] at hh
  have he : 0 ≤ val (z.cut (z.node (i+1))) - val (z.cut (z.node i)) +
      val tilt * val z.step := by linarith [val_down tilt z.step]
  simp only [Profile.r, mix, part]
  linarith [mul_nonneg he (sub_nonneg.mpr hxy)]

theorem monotone_to {i : ℕ} (hi : i ≤ z.n) (hs : z.gentle i = true) :
    MonotoneOn (fun x => h.wave.r x + val tilt * x) (Icc (1/4) (val (z.node i))) := by
  induction i with
  | zero =>
    simp only [val_node, Nat.cast_zero, zero_mul, add_zero, Icc_self]
    exact monotoneOn_singleton _
  | succ i ih =>
    rw [gentle, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact glue (ih (by omega) hs.1) (h.monotone_part hi hs.2)

theorem shift (hs : z.gentle z.n = true) {x y : ℝ} (hx : 1/4 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1/2) : h.wave.r x ≤ h.wave.r y + val tilt * (y - x) := by
  have ha := h.monotone_to le_rfl hs
  rw [h.stop, val_threeEighths] at ha
  have hb : MonotoneOn (fun x => h.wave.r x + val tilt * x) (Icc (3/8) (1/2)) := by
    intro t ht u hu htu
    have hh := ha (show 3/4 - u ∈ Icc (1/4 : ℝ) (3/8) from
      ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      (show 3/4 - t ∈ Icc (1/4 : ℝ) (3/8) from
        ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by linarith)
    dsimp only at hh ⊢
    rw [h.wave.other (by linarith [hu.1]) hu.2, h.wave.other (by linarith [ht.1]) ht.2] at hh
    linarith
  have hm := glue ha hb (show x ∈ Icc (1/4 : ℝ) (1/2) from ⟨hx, hxy.trans hy⟩)
    ⟨hx.trans hxy, hy⟩ hxy
  dsimp only at hm
  linarith

end Valid
end TruthMines.Results.HadwigerNelson.Grid.Mesh
