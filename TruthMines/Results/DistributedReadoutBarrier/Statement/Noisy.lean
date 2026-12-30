module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Readout

/-!
# Noisy public measurements with erasure-protected private output

The true trajectory can be an arbitrary coherent superposition. Its index
may include a basis expansion of the unmeasured residual witness. The
public bit string is obtained by independent flips. The hidden encoding
stores the trajectory and the actual public string, equivalently the
trajectory and the coin word.

A single honest history suffices for a whole subspace bound. There is
no hypothesis of small-set satisfiability or of commuting measurements.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {ι : Type} [Fintype ι] {b d c q : ℕ}

structure Run (ι : Type) (b d c q : ℕ) where
  word : ι → Data c
  amp : ι → ℂ
  code : ι × Data c → Data q → ℂ
  noise : ℝ
  coeff : Labels b d → ℂ
  branch : Labels b d → Data c × Data q → ℂ

def Run.read (R : Run ι b d c q) (i : ι) (y : Data c) : ℂ :=
  ∏ j, (Real.sqrt (if y j = R.word i j then 1 - R.noise else R.noise) : ℂ)

/-- Exact orthonormality, in coordinates with conjugation in the first argument. -/
def Run.valid (R : Run ι b d c q) : Prop :=
  0 < R.noise ∧ R.noise < 1 ∧ R.coeff 0 = 1 ∧ vectorNormSq R.amp = 1 ∧
  (∀ f, vectorNormSq (R.branch f) = 1) ∧
  (∀ x, vectorNormSq (R.code x) = 1) ∧
  (∀ x y, x ≠ y → overlap (R.code x) (R.code y) = 0) ∧
  ∀ y z, R.branch 0 (y,z) = ∑ i, R.amp i * R.read i y * R.code (i,y) z

/-- Scalar compression for every operator on the inspected private qubits. -/
def Run.corrects (R : Run ι b d c q) (S : Finset (Fin q)) : Prop :=
  ∀ P : Op (On S), ∃ a : ℂ,
    (∀ i, overlap (R.code i) (lift S P *ᵥ R.code i) = a) ∧
    ∀ i j, i ≠ j → overlap (R.code i) (lift S P *ᵥ R.code j) = 0

def Run.history (R : Run ι b d c q) (a : Bias c) : Space b d c q → ℂ :=
  fun p => R.coeff p.1 * tilt a Finset.univ p.2.1 * R.branch p.1 p.2

def Run.tail (R : Run ι b d c q) (J : Finset (Fin b)) : ℝ := by
  classical
  exact ∑ f : Labels b d, if sameOff J f 0 ∧ f ≠ 0 then ‖R.coeff f‖^2 else 0

def Run.price (R : Run ι b d c q) (V : View b c q) (a : Bias c) : ℝ :=
  (∏ j ∈ V.reads, max 1 (‖a j‖^2)) * R.tail V.groups /
    (min R.noise (1-R.noise))^V.reads.card

def Run.test (R : Run ι b d c q) (H : Op (Space b d c q)) (ε : ℝ) : Prop :=
  effect H ∧ 0 ≤ ε ∧
    ((∃ (V : View b c q) (a : Bias c), V.supports H ∧ R.corrects V.qubits ∧
      (∀ j, a j ≠ 0) ∧ H *ᵥ R.history a = 0 ∧ R.price V a ≤ ε) ∨
    (∀ v : Space b d c q → ℂ, (∀ p, p.2.1 ≠ 0 → v p = 0) → H *ᵥ v = 0))

/-- The entire logical space, with every fault and public register set to zero. -/
def Run.embed (R : Run ι b d c q) (u : ι × Data c → ℂ) : Space b d c q → ℂ :=
  fun p => if p.1 = 0 ∧ p.2.1 = 0 then ∑ i, u i * R.code i p.2.2 else 0

/-- On a subspace of dimension |ι| 2^c the compression is scalar. Its
value is small whenever the total local fault tails are sufficiently
small relative to the visible noise and the readout filters. -/
def Claim.noisy_subspace : Prop :=
  ∀ (ι : Type) [Fintype ι] (b d c q : ℕ) (R : Run ι b d c q), R.valid →
    (∀ u, vectorNormSq (R.embed u) = vectorNormSq u) ∧
    ∀ (m : ℕ) (H : Fin m → Op (Space b d c q)) (w ε : Fin m → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, R.test (H i) (ε i)) →
      ∃ e : ℝ, 0 ≤ e ∧ e ≤ ∑ i, w i * (ε i / (1 + ε i)) ∧
        ∀ u, energy (∑ i, (w i : ℂ) • H i) (R.embed u) = e * vectorNormSq u

end
end TruthMines.Results.DistributedReadoutBarrier
