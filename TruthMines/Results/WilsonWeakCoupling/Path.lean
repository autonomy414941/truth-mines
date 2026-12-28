module

public import TruthMines.Results.WilsonWeakCoupling.Initial

/-!
# Uniform-cost access to paths in the flat set
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory SU2WilsonBessel

variable {L : ℕ} [NeZero L]

private theorem linear_speed (e : Pole) {s t : ℝ} {p : ℕ} (hs : 1 ≤ s)
    (hp : s ≤ p) (ht : |t| ≤ 4) (n : ℕ) :
    chord (e.atAngle (((p:ℝ)-n)/p*t)) (e.atAngle (((p:ℝ)-(n+1:ℕ))/p*t)) ≤ 4/s := by
  have hp' : 0 < (p:ℝ) := by linarith
  have hs' : 0 < s := by linarith
  apply (e.lip _ _).trans
  rw [show ((p:ℝ)-n)/p*t - ((p:ℝ)-(n+1:ℕ))/p*t = t/p by push_cast; ring,
    abs_div, abs_of_pos hp']
  exact div_le_div₀ (by norm_num) ht hs' hp

/-- The first jump goes to a ball about a flat connection. The centers
of all subsequent balls are exactly flat and move at bounded speed.
All estimates hold for the original periodic representative. -/
theorem flat_path {U : Field L} {s : ℝ} (hs : 1 ≤ s)
    (hu : ∀ i j, ∑ x, bend U i j x ^ 2 ≤ 1000000 * L^3 / s^2) :
    ∃ u : ℕ → Field L, u ⌈s⌉₊ = 1 ∧
      (∀ i, ∑ x, chord (U i x) (u 0 i x)^2 ≤ 10^35 * L^3 / s) ∧
      (∀ n i j x, bend (u n) i j x = 0) ∧
      (∀ n i x, chord (u n i x) (u (n+1) i x) ≤ 12 / s) := by
  obtain ⟨e,t,F,ht,hF⟩ := near_flat hs hu
  choose a θ hθ h₁ using fun x => circle_through (F x)
  let p := ⌈s⌉₊
  have hp : s ≤ (p:ℝ) := Nat.le_ceil s
  have hp' : (p:ℝ) ≠ 0 := by linarith
  let w (n : ℕ) := ((p:ℝ) - n) / p
  let H (n : ℕ) (x : Site L) := (a x).atAngle (w n * θ x)
  let T (n : ℕ) (i : Fin 3) := w n * t i
  refine ⟨fun n => flat e (T n) (H n), ?_, ?_,fun n => flat_bend e _ _, ?_⟩
  · funext i x
    change flat e (T p) (H p) i x = 1
    simp [flat,H,T,w]
  · have hw : w 0 = 1 := by simp [w, hp']
    have hH : H 0 = F := by funext x; simp [H, hw, h₁]
    have hT : T 0 = t := by funext i; simp [T, hw]
    simpa only [hH,hT] using hF
  · intro n i x
    have hH (y : Site L) : chord (H n y) (H (n+1) y) ≤ 4/s :=
      linear_speed (a y) hs hp (hθ y) n
    have hT : chord (e.atAngle (T n i)) (e.atAngle (T (n+1) i)) ≤ 4/s :=
      linear_speed e hs hp (ht i) n
    unfold flat
    apply (chord_mul _ _ _ _).trans
    rw [chord_inverse]
    refine (add_le_add (hH x) ((chord_mul _ _ _ _).trans (add_le_add hT (hH _)))).trans_eq ?_
    ring

omit [NeZero L] in
/-- A pointwise box about a flat center has quadratically small
spatial action, independent of the chosen gauge. -/
theorem nearby_bend {A B : Field L} (ha : ∀ i j x, bend A i j x = 0)
    {b : ℝ} (hb : ∀ i x, chord (A i x) (B i x) ≤ b) (i j : Fin 3) (x : Site L) :
    bend B i j x ≤ 4*b := by
  let p (F : Field L) (u v : Fin 3) := F u x * F v (x+axis L u)
  have h (u v : Fin 3) : chord (p A u v) (p B u v) ≤ b+b :=
    (chord_mul _ _ _ _).trans (add_le_add (hb _ _) (hb _ _))
  have h₀ : chord (p A i j) (p A j i) = 0 := ha i j x
  have hi := chord_tri (p B i j) (p A i j) (p B j i)
  rw [chord_comm (p B i j) (p A i j)] at hi
  change chord (p B i j) (p B j i) ≤ _
  linarith only [h₀, hi, chord_tri (p A i j) (p A j i) (p B j i), h i j, h j i]

end TruthMines.WilsonWeakCoupling
