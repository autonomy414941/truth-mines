module

public import TruthMines.Results.PositiveTwists.Cleared

/-! # Root numbers, initial factors and the final analytic function -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Native

open scoped Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ} {ℓ : Nat.Primes}

open Infinity

variable (Q : Quadratic ℓ) (i : Idx ℓ) (b : ℕ)

theorem value_eq (hs : 0 < s.re) (h1 : s ≠ 1) :
    value Q i s = i.1.clear i.2 s * sourceArch Q i s * Local.sourceL Q i s := by
  have h0 : s ≠ 0 := by intro he; rw [he, zero_re] at hs; exact lt_irrefl _ hs
  rcases i with ⟨v,w⟩
  cases v <;> simp only [value, Test.clear, sourceArch, Local.sourceL, completed_eq _ h0 h1,
    normalizedCompletion_eq _ hs, ite_eq_right (joint_mod w), reduceCtorEq, false_and,
    true_and, ↓reduceIte, one_mul, mul_assoc]

def target (b : ℕ) (i : Idx ℓ) := i.2.η.rootNumber ^ i.1.degree b

theorem target_unit : ‖target b i‖ = 1 := by
  rw [target, norm_pow, norm_rootNumber _ i.2.prim, one_pow]

theorem target_conj : target b (turn i) = conj (target b i) := by
  rw [target, target, map_pow, ← root_sym i.2.prim]
  rfl

def signs (Q : Quadratic ℓ) (b : ℕ) : Signs ℓ where
  ε i := target b i / root Q i
  unit i := by rw [norm_div, target_unit, root_unit, div_one]
  sym i := by rw [map_div₀, target_conj, root_conj]

theorem signs_mul : root Q i * (signs Q b).rows.sign i = target b i := by
  have hn : root Q i ≠ 0 := norm_pos_iff.mp (by rw [root_unit]; norm_num)
  exact mul_div_cancel₀ _ hn

def result (Q : Quadratic ℓ) (Y : Idx ℓ → ℂ → ℂ) (i : Idx ℓ) (s : ℂ) :=
  value Q i s * Y i (s - 1/2)

variable {Q : Quadratic ℓ} {b : ℕ} {U a : ℝ} {move : Bool}
variable {V : Nat.Primes → Multiset ℂ} {Y : Idx ℓ → ℂ → ℂ}

abbrev Model (Q : Quadratic ℓ) (b : ℕ) (U a : ℝ) (move : Bool)
    (V : Nat.Primes → Multiset ℂ) (Y : Idx ℓ → ℂ → ℂ) :=
  Local.System Q (signs Q b) (ratioLog Q b U) move a V Y

variable (h : Model Q b U a move V Y)
include h

theorem initial (hs : 1 < s.re) :
    Local.Absolute (i.1.term V i.2 s) ∧
      result Q Y i s = i.1.clear i.2 s * i.1.arch b U i.2 s *
        exp (∑' p, ∑' n, i.1.term V i.2 s p n) := by
  obtain ⟨ha,he⟩ := h.initial i s hs
  have hp := zero_lt_one.trans hs
  have h1 : s ≠ 1 := by intro he; rw [he, one_re] at hs; exact lt_irrefl _ hs
  refine ⟨ha,?_⟩
  rw [result, value_eq Q i hp h1, mul_assoc, he, ← mul_assoc,
    mul_assoc (i.1.clear _ _), ratio_exp Q i b U hp]

theorem functional (s : ℂ) :
    result Q Y i s = target b i * result Q Y (turn i) (1-s) := by
  have hy := h.divisor.2.1 i (s-1/2)
  change Y i (s-1/2) = _ * Y (turn i) (-(s-1/2)) at hy
  rw [result, result, value_fe, hy, show -(s-1/2) = 1-s-1/2 by ring,
    ← signs_mul Q i b]
  ring

end Native

end TruthMines.Results.PositiveTwists
