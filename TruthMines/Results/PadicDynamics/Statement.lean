module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import TruthMines.Core.Combinatorics.Words.SubwordComplexity
public import TruthMines.Core.NumberTheory.Arith.Adelic.Defs
public import TruthMines.Results.BetaExpansions.Statement
public import TruthMines.Results.Cobham.Statement

/-!
# Statement: Symbolic complexity and morphic transcendence for p-adic affine dynamics

Specification for `Coding`, `AffineOrbit`, `ResidueMap`, `shortcut`, `collatz`,
superlinear complexity of algebraic orbits, transcendence of nonperiodic automatic
and morphic itineraries (including the 2-adic shortcut Collatz map).
-/

@[expose] public section
noncomputable section

namespace TruthMines.PadicDynamics

open Core.NumberTheory Arith BetaExpansions Real Finset PadicInt
open scoped Classical

structure Coding (b : Option Nat.Primes) {E : Type} [Field E] [Algebra E (closureAt b)]
    (r t : ℤ → E) (d : ℕ → ℤ) (z : ℕ → closureAt b) : Prop where
  finite : (Set.range d).Finite
  step : ∀ i, z i = algebraMap E _ (t (d i)) + algebraMap E _ (r (d i)) * z (i + 1)
  unit : ∀ i, ‖z i‖ ≤ 1
  nonzero : ∀ i, r (d i) ≠ 0
  contracts : ∃ c : ℝ, 0 < c ∧ ∀ i, ‖algebraMap E (closureAt b) (r (d i))‖ ≤ exp (-c)

/-- An orbit staying in the p-adic unit ball. The symbol is a
function of the current state along this orbit. -/
structure AffineOrbit (p : ℕ) [Fact p.Prime] (a b : ℤ → ℤ)
    (d : ℕ → ℤ) (z : ℕ → ℚ_[p]) : Prop where
  finite : (Set.range d).Finite
  step : ∀ i, (p : ℚ_[p]) * z (i + 1) = a (d i) * z i + b (d i)
  unit : ∀ i, ‖z i‖ ≤ 1
  coprime : ∀ i, IsCoprime (a (d i)) (p : ℤ)
  det : ∀ i j, z i = z j → d i = d j

structure ResidueMap (p : ℕ) [Fact p.Prime] where
  a : ZMod p → ℤ
  b : ZMod p → ℤ
  unit : ∀ j, IsCoprime (a j) (p : ℤ)
  zero : ∀ j, (a j : ZMod p) * j + b j = 0

namespace ResidueMap

variable {p : ℕ} [hp : Fact p.Prime] (T : ResidueMap p)

theorem divides (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ T.a (toZMod x) * x + T.b (toZMod x) := by
  rw [← Ideal.mem_span_singleton, ← maximalIdeal_eq_span_p, ← ker_toZMod, RingHom.mem_ker]
  rw [map_add, map_mul, map_intCast, map_intCast]
  exact T.zero _

/-- The forward map, by exact division in the p-adic integers. -/
def step (x : ℤ_[p]) : ℤ_[p] := (T.divides x).choose

def symbols (x : ℤ_[p]) (i : ℕ) : ℤ := (toZMod (T.step^[i] x)).val

/-- The m-th term of the inverse series for the suffix at i. -/
def term (e : ℕ → ZMod p) (i m : ℕ) : ℚ_[p] :=
  (∏ j ∈ range m, (p : ℚ_[p]) / T.a (e (i + j))) *
    (-(T.b (e (i + m)) : ℚ_[p]) / T.a (e (i + m)))

theorem term_succ (e : ℕ → ZMod p) (i m : ℕ) :
    T.term e i (m + 1) = ((p : ℚ_[p]) / T.a (e i)) * T.term e (i + 1) m := by
  have hl : (fun j => (p : ℚ_[p]) / T.a (e (i + (j + 1)))) =
      (fun j => (p : ℚ_[p]) / T.a (e (i + 1 + j))) := by
    funext j; rw [show i + (j + 1) = i + 1 + j by omega]
  unfold term
  rw [prod_range_succ', add_zero, hl, show i + (m + 1) = i + 1 + m by omega]
  ring

theorem term_bound (e : ℕ → ZMod p) (i m : ℕ) : ‖T.term e i m‖ ≤ ‖(p : ℚ_[p])‖ ^ m := by
  have ha (j : ZMod p) : ‖(T.a j : ℚ_[p])‖ = 1 :=
    Padic.norm_intCast_eq_one_iff.mpr (T.unit j)
  induction m generalizing i with
  | zero =>
    simp only [term, range_zero, prod_empty, one_mul, add_zero, norm_div, norm_neg, ha, div_one, pow_zero]
    exact Padic.norm_int_le_one _
  | succ m ih =>
    rw [term_succ, norm_mul, norm_div, ha, div_one, pow_succ']
    exact mul_le_mul_of_nonneg_left (ih _) (norm_nonneg _)

/-- The p-adic integer whose prescribed itinerary starts at position i. -/
def inverse (e : ℕ → ZMod p) (i : ℕ) : ℤ_[p] :=
  ⟨∑' m, T.term e i m, IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    zero_le_one fun m => (T.term_bound e i m).trans
      (pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le)⟩

def digits (e : ℕ → ZMod p) (i : ℕ) : ℤ := (e i).val

end ResidueMap

/-- The mx+1 map with one division by 2 at every step. -/
def shortcut (m : ℤ) (hm : Odd m) : ResidueMap 2 where
  a j := if j = 0 then 1 else m
  b j := if j = 0 then 0 else 1
  unit j := by
    rw [show (↑(2 : ℕ) : ℤ) = 2 by norm_num, Int.isCoprime_two_right]
    split
    · exact odd_one
    · exact hm
  zero j := by
    have hu : (m : ZMod 2) = 1 := by
      obtain ⟨k, hk⟩ := hm
      rw [hk, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
        show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    have hj : j = 0 ∨ j = 1 := by revert j; decide
    rcases hj with rfl | rfl
    · simp
    · simp only [one_ne_zero, ↓reduceIte, hu, Int.cast_one, one_mul]
      decide

def collatz : ResidueMap 2 := shortcut 3 (by decide)

end TruthMines.PadicDynamics

namespace TruthMines.Results.PadicDynamics

open Filter PadicInt
open TruthMines.Core.Combinatorics.Words
open TruthMines.Core.NumberTheory.Arith
open TruthMines.BetaExpansions
open TruthMines.Cobham.Morphism
open TruthMines.PadicDynamics

def Claim.coding_complexity : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {r t : ℤ → K} {d : ℕ → ℤ}
    {b : Option Nat.Primes} [Algebra K (closureAt b)] {z : ℕ → closureAt b},
    Coding b r t d z → IsAlgebraic K (z 0) →
    z 0 ∉ Set.range (algebraMap K (closureAt b)) →
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop

def Claim.affineOrbit_complexity : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {d : ℕ → ℤ} {a b : ℤ → ℤ} {z : ℕ → ℚ_[p]},
    AffineOrbit p a b d z → IsAlgebraic ℚ (z 0) → ¬ HasPeriodicTail d →
    Tendsto (fun n : ℕ => (words d n : ℝ) / n) atTop atTop

def Claim.collatz_complexity : Prop :=
  ∀ {x : ℤ_[2]}, IsAlgebraic ℚ (x : ℚ_[2]) → ¬ HasPeriodicTail (collatz.symbols x) →
    Tendsto (fun n : ℕ => (words (collatz.symbols x) n : ℝ) / n) atTop atTop

def Claim.collatz_automatic : Prop :=
  ∀ {e : ℕ → ZMod 2} {q : ℕ}, 1 < q →
    IsAutomatic q (ResidueMap.digits e) → ¬ HasPeriodicTail (ResidueMap.digits e) →
    Transcendental ℚ (collatz.inverse e 0 : ℚ_[2])

def Claim.coding_morphic : Prop :=
  ∀ {K A : Type} [Field K] [NumberField K] [Fintype A]
    {r t : ℤ → K} {d : ℕ → ℤ} {σ : A → List A} {a : A} {code : A → ℤ}
    {c : Option Nat.Primes} [Algebra K (closureAt c)] {x : ℕ → closureAt c},
    Coding c r t d x → Generates σ a code d → Exponential σ a →
    x 0 ∈ Set.range (algebraMap K (closureAt c)) ∨ Transcendental K (x 0)

def Claim.affineOrbit_morphic : Prop :=
  ∀ {A : Type} [Fintype A] {d : ℕ → ℤ} {σ : A → List A} {a : A} {code : A → ℤ}
    {p : ℕ} [Fact p.Prime] {a₁ b₁ : ℤ → ℤ} {z : ℕ → ℚ_[p]},
    AffineOrbit p a₁ b₁ d z → Generates σ a code d → Exponential σ a →
    ¬ HasPeriodicTail d → Transcendental ℚ (z 0)

def Claim.residueMap_morphic : Prop :=
  ∀ {A : Type} [Fintype A] {σ : A → List A} {a : A} {code : A → ℤ}
    {p : ℕ} [Fact p.Prime] (T : ResidueMap p) {e : ℕ → ZMod p},
    Generates σ a code (ResidueMap.digits e) → Exponential σ a →
    ¬ HasPeriodicTail (ResidueMap.digits e) →
    Transcendental ℚ (T.inverse e 0 : ℚ_[p])

def Claim.collatz_morphic : Prop :=
  ∀ {A : Type} [Fintype A] {σ : A → List A} {a : A} {code : A → ℤ}
    {e : ℕ → ZMod 2},
    Generates σ a code (ResidueMap.digits e) → Exponential σ a →
    ¬ HasPeriodicTail (ResidueMap.digits e) →
    Transcendental ℚ (collatz.inverse e 0 : ℚ_[2])

def Claim.residueMap_realizes : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (T : ResidueMap p) (e : ℕ → ZMod p),
    T.symbols (T.inverse e 0) = ResidueMap.digits e

def Claim.shortcut_apply : Prop :=
  ∀ {m : ℤ} (hm : Odd m) (x : ℤ_[2]),
    ((shortcut m hm).step x : ℚ_[2]) =
      if toZMod x = 0 then (x : ℚ_[2]) / 2 else (m * (x : ℚ_[2]) + 1) / 2

end TruthMines.Results.PadicDynamics
