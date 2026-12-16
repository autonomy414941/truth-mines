module

public import TruthMines.StanleyPowers.Powers
public import TruthMines.AnalyticSpread.Spaces

/-!
# An ordinary power with two boundary parities

Two anchor variables control a pair of two-variable blocks. The last
three variables remove the parity conditions as soon as any of them
occurs. Membership in the first power defines the example.
-/

@[expose] public section

namespace TruthMines.StanleyOscillation

open StanleyPowers

inductive V
  | u | v | a₁ | a₂ | b₁ | b₂ | p | q | r
  deriving DecidableEq

open V

instance : Fintype V :=
  ⟨{u,v,a₁,a₂,b₁,b₂,p,q,r}, fun i => by cases i <;> decide⟩

abbrev Exp := V → ℕ

def vec (i j a a' b b' c d e : ℕ) : Exp
  | u => i
  | v => j
  | a₁ => a
  | a₂ => a'
  | b₁ => b
  | b₂ => b'
  | p => c
  | q => d
  | r => e

def A (x : Exp) := x a₁ + x a₂
def B (x : Exp) := x b₁ + x b₂
def C (x : Exp) := x p + x q + x r

/-- Linear constraints away from the exceptional planes. -/
def Quota (k : ℕ) (x : Exp) :=
  4*k ≤ x u + x v ∧ 2*k ≤ A x + B x ∧ k ≤ x u + A x ∧ k ≤ x v + A x

/-- The extra constraints at minimum anchor degree. -/
def Row (k : ℕ) (x : Exp) :=
  Quota k x ∧ (x u + x v = 4*k → C x = 0 →
    (B x = 0 → x u % 2 = 0) ∧ (A x = 0 → x u % 2 = k % 2))

def ideal : Set Exp := {x | Row 1 x}

theorem row_zero (x : Exp) : Row 0 x := by
  simp only [Row, Quota]
  omega

theorem row_add {m k : ℕ} {x y : Exp} (h : Row m x) (g : Row k y) :
    Row (m+k) (x+y) := by
  have ha : A (x+y) = A x + A y := by simp only [A, Pi.add_apply]; omega
  have hb : B (x+y) = B x + B y := by simp only [B, Pi.add_apply]; omega
  have hc : C (x+y) = C x + C y := by simp only [C, Pi.add_apply]; omega
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,hp⟩ := h
  obtain ⟨⟨g₁,g₂,g₃,g₄⟩,gp⟩ := g
  simp only [Row, Quota, ha, hb, hc, Pi.add_apply]
  refine ⟨by omega, fun he hz => ?_⟩
  have hx := hp (by omega) (by omega)
  have hy := gp (by omega) (by omega)
  omega

theorem example_ideal : ideal.Nonempty ∧ 0 ∉ ideal ∧ Upper ideal := by
  refine ⟨⟨vec 4 0 2 0 0 0 0 0 0, ?_⟩, ?_, fun x hx y hle => ?_⟩
  · simp [ideal, Row, Quota, A, B, C, vec]
  · simp [ideal, Row, Quota]
  have h : Row (1+0) (x+(y-x)) := row_add hx (row_zero _)
  have he : x + (y-x) = y := funext fun i => Nat.add_sub_of_le (hle i)
  rw [he] at h
  exact h

end TruthMines.StanleyOscillation
