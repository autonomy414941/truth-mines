module

public import TruthMines.RamseyMultiplicity.Quadratic

/-!
# Monochromatic counts on binary quadratic spaces

Each prescribed edge contributes twice its indicator. The normalized red
count removes a single pivot, distinguishing radical and nonradical pivots.
For blue, the two selected vectors pair nontrivially. Translating by their
sum puts the common constraints on their orthogonal complement and flips
the sign required at each remaining vertex.
-/

@[expose] public section

namespace TruthMines.RamseyMultiplicity

open Finset
variable {V : Type} [AddCommGroup V] [Fintype V]

def red : ℕ → ℚ → ℚ
  | 0, _ => 1
  | n+1, g => 2^(n+1)*g*g * red n g + (1+g-2*g*g) * red n (2*g)

def pairs (h g : ℚ) : ℚ := (1+h*g)*(1+(h-1)*g) - (1+h)*g*g

def blue : ℕ → ℚ → ℚ → ℚ
  | 0, _, _ => 1
  | 1, h, g => 1+h*g
  | n+2, h, g => pairs h g * blue n (-h) (2*h*g)

def marked (Q : Quadratic V) (w : V → ℚ) (h : ℚ) (x : V) := w x * (1+h*Q.q x)
def link (Q : Quadratic V) (c : ℚ) (w : V → ℚ) (a x : V) := w x * (1+c*Q.q (a+x))

def count (Q : Quadratic V) (c : ℚ) : ℕ → (V → ℚ) → ℚ
  | 0, _ => 1
  | n+1, w => ∑ a, w a * count Q c n (link Q c w a)

theorem count_scale (Q : Quadratic V) (c r : ℚ) (n : ℕ) (w : V → ℚ) :
    count Q c n (fun x => r * w x) = r^n * count Q c n w := by
  induction n generalizing w with
  | zero => simp [count]
  | succ n ih =>
    rw [count, count, mul_sum, pow_succ]
    apply sum_congr rfl
    intro a _
    have he : link Q c (fun x => r * w x) a = fun x => r * link Q c w a x := by
      funext x; simp [link, mul_assoc]
    rw [he, ih]; ring

theorem count_translate (Q : Quadratic V) (c : ℚ) (n : ℕ) (w : V → ℚ) (a : V) :
    count Q c n (fun x => w (a+x)) = count Q c n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [count, count]
    apply Fintype.sum_equiv (Equiv.addLeft a)
    intro x
    change w (a+x) * _ = w (a+x) * count Q c n (link Q c w (a+x))
    have he : link Q c (fun z => w (a+z)) x = fun z => link Q c w (a+x) (a+z) := by
      funext z; simp only [link, Q.cancel]
    rw [he, ih]

namespace Law
variable {Q : Quadratic V} {w : V → ℚ} {g : ℚ} (H : Law Q w g)
include H

theorem marked_mass (h : ℚ) : ∑ a, marked Q w h a = 1+h*g := by
  simp only [marked, mul_add, mul_one, mul_left_comm (w _) h, sum_add_distrib,
    ← mul_sum, H.mass, H.bias]

theorem red_count (n : ℕ) (hg : g ≠ 0) :
    count Q 1 n (marked Q w 1) = red n g := by
  induction n generalizing w g with
  | zero => rfl
  | succ n ih =>
    rw [count, red]
    calc
      _ = ∑ a, (2^(n+1) * (w a * Q.coeff w a) * red n g +
          (marked Q w 1 a - 2 * (w a * Q.coeff w a)) * red n (2*g)) := by
        apply sum_congr rfl
        intro a _
        by_cases ha : w a = 0
        · simp [marked, ha]
        by_cases hr : Q.rad w a
        · have hs := H.rad_sign hg ha hr
          have he : link Q 1 (marked Q w 1) a = fun x => 2 * marked Q w 1 x := by
            funext x
            unfold link marked
            by_cases hx : w x = 0
            · simp [hx]
            rw [Q.polar, hs, hr x hx]
            rcases Q.sign x with h|h <;> rw [h] <;> ring
          rw [he, count_scale, ih H hg, H.coeff_rad hr]
          unfold marked
          rw [hs, pow_succ]; ring
        rw [H.coeff_zero hr]
        rcases Q.sign a with hs|hs
        · have he : link Q 1 (marked Q w 1) a = marked Q (Q.cut w a) 1 := by
            funext x
            unfold link marked Quadratic.cut
            rw [Q.polar, hs]
            rcases Q.sign x with h|h <;> rw [h] <;> ring
          have hl := H.cut_law ha hr
          rw [hs, show g * (1 + 1) = 2*g by ring] at hl
          rw [he, ih hl (mul_ne_zero (by norm_num) hg)]; ring
        · simp [marked, hs]
      _ = _ := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, sum_sub_distrib,
          ← mul_sum, H.marked_mass, H.radical_mass hg]
        ring

theorem pair_mass_general {h : ℚ} (hh : h = 1 ∨ h = -1) :
    ∑ a, marked Q w h a * (∑ b, link Q (-1) (marked Q w h) a b) =
      (1+h*g)*(1+(h-1)*g) - ((∑ a, w a * Q.coeff w a) + h*(g*g)) := by
  calc
    _ = ∑ a, (marked Q w h a * (1+(h-1)*g) - (w a * Q.coeff w a +
        h * (w a * Q.q a * Q.coeff w a))) := by
      apply sum_congr rfl
      intro a _
      by_cases ha : w a = 0
      · simp [marked, ha]
      have he : ∑ b, link Q (-1) (marked Q w h) a b =
          1+h*g - g - h * Q.q a * Q.coeff w a := by
        calc
          _ = ∑ b, (marked Q w h b - w b * Q.q (a+b) -
              h * Q.q a * (w b * Q.b a b)) := by
            apply sum_congr rfl
            intro b _
            unfold link marked
            rw [Q.polar]
            rcases Q.sign b with hb|hb <;> rw [hb] <;> ring
          _ = _ := by
            rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, H.marked_mass,
              H.translate ha Q.q, H.bias]; rfl
      rw [he]
      unfold marked
      rcases hh with rfl|rfl <;> rcases Q.sign a with hs|hs <;> rw [hs] <;> ring
    _ = _ := by
      rw [sum_sub_distrib, ← sum_mul, sum_add_distrib, ← mul_sum, H.marked_mass,
        H.signed_radical_mass]

theorem pair_mass {h : ℚ} (hh : h = 1 ∨ h = -1) (hg : g ≠ 0) :
    ∑ a, marked Q w h a * (∑ b, link Q (-1) (marked Q w h) a b) = pairs h g := by
  rw [H.pair_mass_general hh, H.radical_mass hg]
  unfold pairs
  ring

theorem shift_pair {a b : V} (ha : w a ≠ 0) (hb : w b ≠ 0)
    (hab : Q.b a b = -1) (he : Q.q a = Q.q b) :
    (fun x => link Q (-1) (link Q (-1) (marked Q w (Q.q a)) a) b (a+b+x)) =
      marked Q (Q.cut (Q.cut w a) b) (-Q.q a) := by
  funext x
  have ht : w (a+b) ≠ 0 := by rwa [H.shift a ha]
  have hax : a+(a+b+x) = b+x := by
    rw [← add_assoc, ← add_assoc, Q.double, zero_add]
  have hbx : b+(a+b+x) = a+x := by
    rw [add_comm a b, ← add_assoc, ← add_assoc, Q.double, zero_add]
  unfold link marked Quadratic.cut
  rw [hax, hbx, H.shift _ ht, Q.polar (a+b), Q.add_left, Q.polar a b, hab, Q.polar b x,
    Q.polar a x, ← he, Q.sq]
  rcases Q.sign a with h|h <;> rcases Q.sign x with k|k <;>
    rcases Q.bsign a x with u|u <;> rcases Q.bsign b x with v|v <;>
      simp [h,k,u,v]

theorem blue_pivot (n : ℕ) {h : ℚ} (hh : h = 1 ∨ h = -1) {a b : V}
    (hz : marked Q w h a ≠ 0) (hz' : link Q (-1) (marked Q w h) a b ≠ 0) :
    w a ≠ 0 ∧ w b ≠ 0 ∧ Q.b a b = -1 ∧
    Law Q (Q.cut (Q.cut w a) b) (2*h*g) ∧
    count Q (-1) n (link Q (-1) (link Q (-1) (marked Q w h) a) b) =
      count Q (-1) n (marked Q (Q.cut (Q.cut w a) b) (-h)) := by
  unfold link marked at hz'
  unfold marked at hz
  obtain ⟨ha, he⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨hw, hk⟩ := mul_ne_zero_iff.mp hz'
  obtain ⟨hb, hf⟩ := mul_ne_zero_iff.mp hw
  have ha' : Q.q a = h := by
    rcases hh with hh|hh <;> rcases Q.sign a with s|s <;> simp_all only <;>
      norm_num at *
  have hb' : Q.q b = h := by
    rcases hh with hh|hh <;> rcases Q.sign b with s|s <;> simp_all only <;>
      norm_num at *
  have heq := ha'.trans hb'.symm
  rw [Q.polar, ← heq, Q.sq] at hk
  have hab := (Q.bsign a b).resolve_left (by intro h'; apply hk; rw [h']; norm_num)
  have hl := H.pair_law ha hb hab heq
  have hs := H.shift_pair ha hb hab heq
  rw [ha'] at hl hs
  refine ⟨ha, hb, hab, hl, ?_⟩
  rw [← count_translate _ _ _ _ (a+b), hs]

theorem blue_count (n : ℕ) {h : ℚ} (hh : h = 1 ∨ h = -1) (hg : g ≠ 0) :
    count Q (-1) n (marked Q w h) = blue n h g := by
  induction n using Nat.twoStepInduction generalizing h w g with
  | zero => rfl
  | one => simpa [count, blue] using H.marked_mass h
  | more n ih _ =>
    rw [blue, ← H.pair_mass hh hg, sum_mul, count]
    apply sum_congr rfl
    intro a _
    rw [mul_assoc]
    by_cases hz : marked Q w h a = 0
    · simp [hz]
    apply congrArg (marked Q w h a * ·)
    rw [count, sum_mul]
    apply sum_congr rfl
    intro b _
    by_cases hz' : link Q (-1) (marked Q w h) a b = 0
    · simp [hz']
    apply congrArg (link Q (-1) (marked Q w h) a b * ·)
    obtain ⟨_, _, _, hl, he⟩ := H.blue_pivot n hh hz hz'
    rw [he]
    exact ih hl (by rcases hh with h|h <;> simp [h])
      (by rcases hh with h|h <;> simp [h,hg])

/-- Translation removes the choice of the first vertex. -/
theorem root_count (n : ℕ) (c : ℚ) :
    count Q c (n+1) w = count Q c n (marked Q w c) := by
  rw [count]
  calc
    _ = ∑ a, w a * count Q c n (marked Q w c) := by
      apply sum_congr rfl
      intro a _
      by_cases ha : w a = 0
      · simp [ha]
      have he : link Q c w a = fun x => marked Q w c (a+x) := by
        funext x; simp [link, marked, H.shift _ ha]
      rw [he, count_translate]
    _ = _ := by rw [← sum_mul, H.mass, one_mul]

end Law
end TruthMines.RamseyMultiplicity
