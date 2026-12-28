module

public import TruthMines.Results.RadoBoundedness.PositiveTransfer

/-!
# Transferring a geometric covering condition to augmented solutions

Colour a positive integer by an index of a red element in its five-term
geometric progression. Each colour class avoids the equation if red does.
Giving priority to the first index allows us to recover the red predicate
after passing to a limit of dilations.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.Lower14.Window

def weight : Fin 5 → ℕ := ![16, 56, 196, 686, 2401]

structure Model where
  red : ℕ → Prop
  avoid : ∀ x y z : ℕ, 0 < z → x+14*y=2*z →
    (0 < x → red x) → (0 < y → red y) → red z → False
  cover : ∀ n : ℕ, 0 < n → ∃ i : Fin 5, red (weight i*n)

theorem Model.edge (m : Model) (x y z : ℕ)
    (he : decide (0<z ∧ x+14*y=2*z) = true)
    (hx : m.red (if x=0 then z else x)) (hy : m.red (if y=0 then z else y))
    (hz : m.red z) : False := by
  obtain ⟨pos, eqn⟩ := of_decide_eq_true he
  exact m.avoid x y z pos eqn (fun h => by simpa [h.ne'] using hx)
    (fun h => by simpa [h.ne'] using hy) hz

theorem Model.window (m : Model) (n : ℕ) (hn : decide (0<n) = true)
    (a : ¬m.red (16*n)) (b : ¬m.red (56*n)) (c : ¬m.red (196*n))
    (d : ¬m.red (686*n)) (e : ¬m.red (2401*n)) : False := by
  obtain ⟨i, h⟩ := m.cover n (of_decide_eq_true hn)
  fin_cases i
  exacts [a h, b h, c h, d h, e h]

/-- Positive avoidance and a covering by five consecutive dilations imply an
augmented model with the same covering condition. -/
theorem model_of_cover (red : ℕ → Prop)
    (avoid : ∀ x y z : ℕ, 0<x → 0<y → 0<z → x+14*y=2*z →
      red x → red y → red z → False)
    (hit : ∀ n : ℕ, 0<n → ∃ i : Fin 5, red (weight i*n)) : Nonempty Model := by
  classical
  let f (n : ℕ) : Fin 5 :=
    if red (16*n) then 0 else if hn : 0<n then (hit n hn).choose else 0
  have select (n : ℕ) (hn : 0<n) : red (weight (f n)*n) := by
    by_cases h : red (16*n)
    · simp [f, h, weight]
    · simpa [f, h, hn] using (hit n hn).choose_spec
  have first (n : ℕ) (h : red (16*n)) : f n=0 := by simp [f,h]
  have pos (i : Fin 5) : 0 < weight i := by fin_cases i <;> decide
  obtain ⟨g, safe, agree⟩ := PositiveTransfer.exists_augmented_avoiding_limit
    (a := 1) (b := 14) (c := 2) (by decide) (by decide) (by decide) f (by
      intro x y z hx hy hz eqn cx cy
      let w := weight (f z)
      have redX := select x hx
      have redY := select y hy
      rw [cx] at redX
      rw [cy] at redY
      apply avoid (w*x) (w*y) (w*z) (Nat.mul_pos (pos _) hx)
        (Nat.mul_pos (pos _) hy) (Nat.mul_pos (pos _) hz) _ redX redY (select z hz)
      simp only [one_mul] at eqn
      dsimp [w]
      linear_combination weight (f z) * eqn)
  refine ⟨⟨fun n => g n=0, ?_, ?_⟩⟩
  · intro x y z hz eqn hx hy h
    apply safe (x+y+z)
    exact ⟨x,y,z,hz,by omega,by omega,by omega,by simpa using eqn,
      fun t => (hx t).trans h.symm, fun t => (hy t).trans h.symm⟩
  · intro n hn
    obtain ⟨D, hD, same⟩ := agree (2401*n)
    obtain ⟨i, hi⟩ := hit (16*D*n) (by positivity)
    have bound (j : Fin 5) : weight j ≤ 2401 := by fin_cases j <;> decide
    refine ⟨i, (same _ (Nat.mul_le_mul_right n (bound i))).symm.trans (first _ ?_)⟩
    convert hi using 1
    ring

end TruthMines.RadoBoundedness.Lower14.Window
