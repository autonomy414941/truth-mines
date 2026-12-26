module

public import TruthMines.Results.LexicographicSpectrum.Maximal
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.Results.LexicographicSpectrum.Separation

/-!
## Real evaluation of a total extension

Evaluate an element by its lower rational cut. At denominator n,
totality gives adjacent integer bounds on n times that element.
They control the errors in addition and multiplication.
-/

variable {S : Type*} [CommSemiring S] {r : S → S → Prop} {x y : S}

structure Scale (r : S → S → Prop) : Prop extends Compatible r where
  positive : ∀ a, r 0 a
  bounded : ∀ a, ∃ n : ℕ, r a n
  reflects : ∀ a b : ℕ, r a b → a ≤ b
  total : ∀ a b, r a b ∨ r b a

theorem scale_of_avoid [Nontrivial S]
    (h : Compatible r) (hx : Avoids x y r) (pos : ∀ a, r 0 a)
    (bound : ∀ a, ∃ n : ℕ, r a n) (tot : ∀ a b, r a b ∨ r b a) : Scale r := by
  refine ⟨h, pos, bound, ?_, tot⟩
  intro a b hab
  by_contra! hba
  obtain ⟨n, hn⟩ := bound x
  have asc (p q : ℕ) (hp : p ≤ q) : r p q := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
    simpa [add_comm] using h.add (pos (j : S)) (p : S)
  have e := h.trans (asc (b+1) a hba) hab
  apply hx 1 one_ne_zero ((b : S)*n)
  simp only [one_mul]
  apply h.trans (h.add hn _)
  apply h.trans _ (show r ((b : S)*n) (y+b*n) by simpa using h.add (pos y) (b*n))
  convert h.mul e (n : S) using 1
  push_cast
  ring

namespace Scale

def cut (r : S → S → Prop) (x : S) : Set ℝ :=
  {u | ∃ a b : ℕ, 0 < b ∧ r (a : S) (b*x) ∧ u = (a : ℝ) / b}

def eval (r : S → S → Prop) (x : S) := sSup (cut r x)

variable (s : Scale r)
include s

theorem nonempty (x : S) : (cut r x).Nonempty :=
  ⟨0, 0, 1, by decide, by simpa using s.positive x, by simp⟩

private theorem upper_bound {a b : ℕ} (hb : 0 < b) (h : r (b*x) a) :
    ∀ z ∈ cut r x, z ≤ (a : ℝ) / b := by
  rintro _ ⟨i, j, hj, hij, rfl⟩
  have p := s.trans (s.mul hij (b : S)) (show r (j*x*b) (a*j) from by
    rw [show (j : S)*x*b = b*x*j by ring]
    exact s.mul h j)
  have e : i*b ≤ a*j := s.reflects _ _ (by simpa only [Nat.cast_mul] using p)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast e

theorem boundedAbove (x : S) : BddAbove (cut r x) := by
  obtain ⟨a, ha⟩ := s.bounded x
  exact ⟨_, fun z hz => s.upper_bound (a := a) (b := 1) (by decide)
    (by simpa using ha) z hz⟩

theorem nonneg (x : S) : 0 ≤ eval r x :=
  le_csSup (s.boundedAbove x) ⟨0, 1, by decide, by simpa using s.positive x, by simp⟩

theorem mono (h : r x y) : eval r x ≤ eval r y := by
  apply csSup_le (s.nonempty x)
  rintro z ⟨a, b, hb, ha, e⟩
  exact le_csSup (s.boundedAbove y)
    ⟨a, b, hb, s.trans ha (by rw [mul_comm (b : S), mul_comm (b : S)]; exact s.mul h _), e⟩

theorem lower {a b : ℕ} (hb : 0 < b) (h : r a (b*x)) :
    (a : ℝ) ≤ eval r x * b :=
  (div_le_iff₀ (by positivity : 0 < (b : ℝ))).mp
    (le_csSup (s.boundedAbove x) ⟨a, b, hb, h, rfl⟩)

theorem upper {a b : ℕ} (hb : 0 < b) (h : r (b*x) a) :
    eval r x * b ≤ (a : ℝ) :=
  (le_div_iff₀ (by positivity : 0 < (b : ℝ))).mp
    (csSup_le (s.nonempty x) (s.upper_bound hb h))

theorem nat (a : ℕ) : eval r (a : S) = a := by
  have e : (1 : ℕ) > 0 := by decide
  apply le_antisymm
  · simpa using s.upper (x := (a : S)) (a := a) e (by simpa using s.refl (a : S))
  · simpa using s.lower (x := (a : S)) (a := a) e (by simpa using s.refl (a : S))

theorem bracket (x : S) (n : ℕ) : ∃ k : ℕ, r k (n*x) ∧ r (n*x) ((k+1 : ℕ) : S) := by
  have e : ∃ k : ℕ, r (n*x) (k : S) := s.bounded _
  let k := Nat.find e
  have h : r (n*x) (k : S) := Nat.find_spec e
  by_cases hk : k = 0
  · refine ⟨0, by simpa using s.positive (n*x), ?_⟩
    rw [hk, Nat.cast_zero] at h
    exact s.trans h (s.positive _)
  · refine ⟨k-1, ?_, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩
    exact (s.total _ _).resolve_right (fun g => (Nat.find_min e (show k-1 < k by omega)) g)

end Scale
end TruthMines.Results.LexicographicSpectrum.Separation
