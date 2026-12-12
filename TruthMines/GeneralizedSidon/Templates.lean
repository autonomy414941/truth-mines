module

public import TruthMines.GeneralizedSidon.FourBlocks
import Mathlib.Tactic.Ring

/-!
# Shorter generalized Sidon templates

For a fixed budget `g` on ordered representations, the quantity to maximize
in the interleaving construction is the square of the cardinality divided
by the interval length. The four blocks here shorten the interval in five
classes modulo six, and also gain a point for the class five.
-/

@[expose] public section

set_option autoImplicit false
namespace TruthMines.GeneralizedSidon
open Finset

def size (g : ℕ) : ℕ := g + 2 * (g / 3) + (g + 1) / 6

def width (g : ℕ) : ℕ :=
  16 * (g / 6) + if g % 6 = 0 then 1 else if g % 6 ≤ 2 then 2 else
    if g % 6 ≤ 4 then 8 else 12

/-- The alternating block has length `⌊(g+1)/6⌋`. A one-place extension
of the next interval takes up the slack when `g ≡ 2,4` modulo six. -/
theorem template (g : ℕ) (hg : 6 ≤ g) :
    ∃ A : Finset ℕ, A.card = size g ∧ (∀ x ∈ A, x < width g) ∧
      ∀ s, reps A A s ≤ g := by
  let a := g / 3
  let b := 2*a + g % 2
  let h := (g + 1) / 6
  let c := b + 2*h
  let δ := (g - c) / 2
  let d := a + δ
  let t := c + d + a + (if g % 6 = 0 then 1 else 0)
  let l := c + δ
  have hab : a ≤ b := by omega
  have hbc : b + 2*h = c := rfl
  have hct : c + d + a ≤ t := by omega
  have hc : g = c + 2*δ ∧ δ ≤ 1 ∧ a ≤ 2*h + g%2 + δ := by
    dsimp [c, b, a, h, δ]
    omega
  have hsum : t + l = width g := by
    dsimp [width, t, l, d, δ, c, b, h, a]
    split_ifs <;> omega
  obtain ⟨hcard, hsub⟩ := fourBlocks_size (l := l) hab hbc.le (by omega : c + d ≤ t)
  refine ⟨fourBlocks a b h c d t l, hcard.trans ?_, hsum ▸ hsub, ?_⟩
  · unfold size
    omega
  · apply fourBlocks_bound hab hbc hct
    all_goals dsimp [t, l, d, δ, c, b, h, a]
    all_goals try split_ifs
    all_goals omega

/-- Martin and O'Bryant, *Constructions of generalized Sidon sets*,
Theorem 2(vi), the template used in their Theorem 4. -/
def previousSize (g : ℕ) : ℕ := g + 2 * (g / 3) + g / 6

def previousWidth (g : ℕ) : ℕ := 3 * g - g / 3 + 1

/-- A direct comparison at equal budget, before any asymptotic transfer. -/
theorem template_improvement {g : ℕ} (hg : 6 ≤ g) (hr : g % 6 ≠ 0) :
    previousSize g ≤ size g ∧ width g < previousWidth g ∧
    (previousSize g)^2 * width g < (size g)^2 * previousWidth g := by
  have hk : previousSize g ≤ size g := by unfold previousSize size; omega
  have hw : width g < previousWidth g := by
    unfold width previousWidth
    split_ifs <;> omega
  have hp : 0 < previousSize g := by unfold previousSize; omega
  exact ⟨hk, hw, (Nat.mul_lt_mul_of_pos_left hw (pow_pos hp 2)).trans_le
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 2))⟩

private theorem ratio_strict {x y m n : ℕ} (hp : 0 < x) (hm : x ≤ m)
    (hxy : x ≤ y) (hn : n + 2*x < m + 2*y) : x^2 * n < y^2 * m := by
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le hxy
  calc
    _ < x^2 * (m + 2*z) := Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos hp 2)
    _ = x^2*m + 2*x*z*x := by ring
    _ ≤ x^2*m + 2*x*z*m := Nat.add_le_add_left (Nat.mul_le_mul_left _ hm) _
    _ ≤ x^2*m + 2*x*z*m + z^2*m := Nat.le_add_right _ _
    _ = _ := by ring

/-- Even allowing any smaller budget and stretching each old point into
a block of `d` consecutive points, the old squared coefficient is smaller.
Stretching multiplies the cardinality, width and representation budget
by `d`, hence multiplies the squared coefficient by `d`. -/
theorem template_improvement_scaled {g h d : ℕ} (hg : 6 ≤ g) (hr : g % 6 ≠ 0)
    (hh : 0 < h) (hd : 0 < d) (hle : d*h ≤ g) :
    d * (previousSize h)^2 * width g < (size g)^2 * previousWidth h := by
  by_cases he : d = 1 ∧ h = g
  · rcases he with ⟨rfl,rfl⟩
    rw [one_mul]
    exact (template_improvement hg hr).2.2
  have hm : previousSize h ≤ previousWidth h := by unfold previousSize previousWidth; omega
  have hp : 0 < previousSize h := by unfold previousSize; omega
  have hxy : d * previousSize h ≤ size g := by
    have mul (k : ℕ) : k * (d * (h / k)) ≤ g := by
      rw [Nat.mul_left_comm]
      exact (Nat.mul_le_mul_left d (Nat.mul_div_le h k)).trans hle
    have := mul 3
    have := mul 6
    unfold previousSize size
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm d 2]
    omega
  have hn : width g + 2 * (d * previousSize h) < d * previousWidth h + 2 * size g := by
    have h₁ : 2 * previousSize h + 1 ≤ previousWidth h + h := by
      unfold previousSize previousWidth
      omega
    have h₂ : width g + g ≤ 2 * size g + 1 := by
      unfold width size
      split_ifs <;> omega
    have h₃ := Nat.mul_le_mul_left d h₁
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm d 2, Nat.mul_add] at h₃
    by_cases h₄ : d = 1
    · subst d
      have hne : h ≠ g := fun eq => he ⟨rfl,eq⟩
      simp only [one_mul] at *
      omega
    · omega
  have hcomp := ratio_strict (Nat.mul_pos hd hp) (Nat.mul_le_mul_left d hm) hxy hn
  apply Nat.lt_of_mul_lt_mul_left (a := d)
  convert hcomp using 1 <;> ring

/-- Uniform lower bounds for the squared coefficient. The two constants
are attained by the formula at 19 and 20, respectively. -/
theorem uniform_ratio {g : ℕ} (hg : 18 ≤ g) :
    578 * g * width g ≤ 475 * (size g)^2 ∧
    (g % 2 = 0 → 49 * g * width g ≤ 40 * (size g)^2) := by
  let q := g / 6
  have hq : 3 ≤ q := by omega
  have hs : (g = 6*q     ∧ width g = 16*q + 1  ∧ size g = 11*q) ∨
            (g = 6*q + 1 ∧ width g = 16*q + 2  ∧ size g = 11*q + 1) ∨
            (g = 6*q + 2 ∧ width g = 16*q + 2  ∧ size g = 11*q + 2) ∨
            (g = 6*q + 3 ∧ width g = 16*q + 8  ∧ size g = 11*q + 5) ∨
            (g = 6*q + 4 ∧ width g = 16*q + 8  ∧ size g = 11*q + 6) ∨
            (g = 6*q + 5 ∧ width g = 16*q + 12 ∧ size g = 11*q + 8) := by
    unfold width size
    split_ifs <;> omega
  have hqq := Nat.mul_le_mul_right q hq
  rcases hs with h | h | h | h | h | h <;>
    rw [h.2.1, h.2.2, h.1] <;> constructor
  all_goals first | (intro hpar; first | omega | nlinarith) | nlinarith

end TruthMines.GeneralizedSidon
