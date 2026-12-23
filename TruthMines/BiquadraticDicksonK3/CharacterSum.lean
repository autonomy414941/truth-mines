module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Ring

/-!
# Exact character sums on the four-point cover

Let p be one of the two primes congruent to 1 modulo 40. Raising
a nonzero base coordinate s to the fifth power and the Kummer
function (s-1)(s-t)/s to the twelfth power gives the character
(1,3). The exponent of s is 5-12 ≡ 33 modulo 40. Raising the
result to (p-1)/40 in the prime field and locating it among the
fortieth roots computes the index of the complex root of unity.

The multiplicities below are computed before evaluating in a field.
The evaluation lemma checks the reduction from the actual sum.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

def labels (p g : ℕ) : List ℕ :=
  (List.range 40).map fun i => g ^ (((p-1)/40)*i) % p

def residue (p t i : ℕ) : ℕ :=
  (((i^33 * (i+p-1)^12 * (i+p-t)^12) % p) ^ ((p-1)/40)) % p

def indices (p g t : ℕ) : List ℕ :=
  (List.range p).filterMap fun i =>
    let a := residue p t i
    if a = 0 then none else some ((labels p g).idxOf a)

def bump : ℕ → List ℕ → List ℕ
  | 0, [] => [1]
  | 0, n::ns => (n+1)::ns
  | i+1, [] => 0::bump i []
  | i+1, n::ns => n::bump i ns

def tally (l : List ℕ) := l.foldr bump (List.replicate 40 0)

variable {K : Type*} [CommRing K]

/-- Negative character sum, with all three zero terms omitted. -/
def charSum (p g t : ℕ) (z : K) : K :=
  -((indices p g t).map (fun j => z ^ j)).sum

def horner (z : K) : List ℕ → K
  | [] => 0
  | n::ns => n + z * horner z ns

theorem horner_bump (z : K) (i : ℕ) (ns : List ℕ) :
    horner z (bump i ns) = z^i + horner z ns := by
  induction i generalizing ns with
  | zero => cases ns <;> simp [bump, horner]; ring
  | succ i ih =>
    cases ns <;> simp only [bump, horner, ih, Nat.cast_zero, pow_succ] <;> ring

theorem horner_zeros (z : K) (n : ℕ) : horner z (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, horner, ih]

theorem horner_tally (z : K) (ns : List ℕ) :
    horner z (tally ns) = (ns.map (fun j => z ^ j)).sum := by
  induction ns with
  | nil => exact horner_zeros z _
  | cons i ns ih =>
    change horner z (bump i (tally ns)) = _
    rw [horner_bump, ih, List.map_cons, List.sum_cons]

theorem eval_sum (z : K) (p g t : ℕ) :
    charSum p g t z = -horner z (tally (indices p g t)) := by
  rw [horner_tally, charSum]

end Sample


end TruthMines.BiquadraticDicksonK3
