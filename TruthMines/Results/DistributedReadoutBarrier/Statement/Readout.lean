module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Parity
public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.Endpoint
public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.SupportedOperators
public import Mathlib.Analysis.Real.Sqrt

/-!
# Spectral soundness obstruction for distributed parity readout

The source Hamiltonian is the uniform list of four-site parity reject projectors.
The target model keeps the Bell labels, noisy classical readout, encoded blocks
and work registers. A propagation check must accept the history of every basis
input. Its support can include arbitrary joint operations on the indicated
registers. Unseen Bell groups and unseen record bits are spectators.

In the terminology of Bafna, Nguyen and Zhang (arXiv:2610.04952v1), the
application uses the honest-history form of Claims 8.1 and 8.5, with noiseless
computation as in Protocols 10, 12 and 13. The theorem is about energy, not
the violated weight in Definition 9.2. It does not assert these forms for
an unspecified tensor network or formalize their compiler.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

/-- Full normalized input Hamiltonian in the computational basis. -/
def source {n : ℕ} (A : Instance n) : Op (Input n) :=
  Matrix.diagonal fun x => (A.violations x : ℂ) / (16*n : ℂ)

abbrev Labels (b d : ℕ) := Fin b → Fin (d+1)
abbrev Space (b d c q : ℕ) := Labels b d × Data c × Data q

variable {n b d c q : ℕ}

/-- Full-register preparation amplitudes. Group labels may be padded with zeros.
The branch at each label includes every discarded register. -/
structure Network (n b d c q : ℕ) where
  row : Fin c → Row n
  active : Finset (Fin c)
  noise : ℝ
  coeff : Labels b d → ℂ
  branch : Input n → Labels b d → Data c × Data q → ℂ
  hidden : Input n → Data c → Data q → ℂ

/-- Inactive (padding) records always start at zero. Their row field is ignored. -/
def Network.sent (W : Network n b d c q) (A : Instance n) (x : Input n) (i : Fin c) : Fin 2 :=
  if i ∈ W.active then A.bit x (W.row i) else 0

/-- Independent flips of copies of the measured parity outcomes. -/
def Network.readAmp (W : Network n b d c q) (A : Instance n) (x : Input n)
    (y : Data c) : ℂ :=
  ∏ i, (Real.sqrt (if y i = W.sent A x i then 1 - W.noise else W.noise) : ℂ)

/-- Unitary branches and the fault-free action, prior to any output filter. -/
def Network.realizes (W : Network n b d c q) (A : Instance n) : Prop :=
  0 ≤ W.noise ∧ W.noise < 1 ∧ W.coeff 0 = 1 ∧
  (∀ x f, vectorNormSq (W.branch x f) = 1) ∧
  (∀ x y, vectorNormSq (W.hidden x y) = 1) ∧
  ∀ x y z, W.branch x 0 (y,z) = W.readAmp A x y * W.hidden x y z

/-- One large site may contain many readout bits and many private qubits. -/
structure View (b c q : ℕ) where
  groups : Finset (Fin b)
  reads : Finset (Fin c)
  qubits : Finset (Fin q)

/-- Equality of private marginals and local decoherence of distinct readout
records. These are compressions of arbitrary operators on the indicated qubits.
With deterministic readout, there are no distinct branches to decohere. -/
def Network.privateOn (W : Network n b d c q) (R : Finset (Fin q)) : Prop :=
  ∀ P : Op (On R),
    (∀ x y, overlap (W.hidden x y) (lift R P *ᵥ W.hidden x y) =
      overlap (W.hidden 0 0) (lift R P *ᵥ W.hidden 0 0)) ∧
    (0 < W.noise → ∀ x y z, y ≠ z →
      overlap (W.hidden x y) (lift R P *ᵥ W.hidden x z) = 0)

def sameOff {ι α : Type} (s : Finset ι) (x y : ι → α) : Prop :=
  ∀ i, i ∉ s → x i = y i

def part {ι α : Type} (s : Finset ι) (x : ι → α) : ↥s → α := fun i => x i

/-- A matrix on the designated sites tensored with identity on all spectators. -/
def View.supports (V : View b c q) (H : Op (Space b d c q)) : Prop := by
  classical
  exact ∃ M : (↥V.groups → Fin (d+1)) → On V.reads →
        (↥V.groups → Fin (d+1)) → On V.reads → Op (On V.qubits),
    ∀ f y z g w u, H (f,y,z) (g,w,u) =
      if sameOff V.groups f g ∧ sameOff V.reads y w
      then lift V.qubits (M (part V.groups f) (part V.reads y)
          (part V.groups g) (part V.reads w)) z u else 0

/-- A relative amplitude for seeing 1 instead of 0 at each readout.
The identity uses all ones. Friendly postselection uses √((1-η)/η). -/
abbrev Bias (c : ℕ) := Fin c → ℂ

def tilt (a : Bias c) (s : Finset (Fin c)) (y : Data c) : ℂ :=
  ∏ i ∈ s, if y i = 0 then 1 else a i

/-- The zero equation does not need a normalization factor. -/
def Network.history (W : Network n b d c q) (a : Bias c) (x : Input n) :
    Space b d c q → ℂ :=
  fun p => W.coeff p.1 * tilt a Finset.univ p.2.1 * W.branch x p.1 p.2

/-- Squared weight relative to the identity label, with all exterior labels fixed
to identity. In the independent grouped model it is ∏ (1+δ_j²) - 1. -/
def Network.tail (W : Network n b d c q) (J : Finset (Fin b)) : ℝ := by
  classical
  exact ∑ f : Labels b d, if sameOff J f 0 ∧ f ≠ 0 then ‖W.coeff f‖^2 else 0

/-- A finite upper bound depending only on filters and groups seen by one term. -/
def Network.price (W : Network n b d c q) (V : View b c q) (a : Bias c) : ℝ :=
  (∏ i ∈ V.reads, max 1 (‖a i‖^2)) * W.tail V.groups /
    (1 - W.noise)^V.reads.card

def effect {ι : Type} [Fintype ι] (H : Op ι) : Prop :=
  H.IsHermitian ∧ ∀ v, 0 ≤ energy H v ∧ energy H v ≤ vectorNormSq v

/-- A propagation test may use a term-dependent filter. An output test may
act arbitrarily provided it accepts every vector reporting only zeros. -/
def Network.test (W : Network n b d c q) (H : Op (Space b d c q)) (ε : ℝ) : Prop :=
  effect H ∧ 0 ≤ ε ∧
  ((∃ (V : View b c q) (a : Bias c),
    V.supports H ∧ W.privateOn V.qubits ∧
    8192 * ((V.reads ∩ W.active).image W.row).card ≤ n ∧ (∀ i, a i ≠ 0) ∧
    (∀ x, H *ᵥ W.history a x = 0) ∧ W.price V a ≤ ε) ∨
   (∀ v : Space b d c q → ℂ, (∀ p, p.2.1 ≠ 0 → v p = 0) → H *ᵥ v = 0))

/-- The same candidate is used for every check, set of spectators and choice of weights. -/
def Network.candidate (W : Network n b d c q) : Space b d c q → ℂ :=
  fun p => if p.1 = 0 ∧ p.2.1 = 0 then W.hidden 0 0 p.2.2 else 0

/-- For each input size choose a single sparse NO instance before any grouping,
circuit, check, filter or readout placement. The inequality holds for the
normalized physical Hamiltonian, with all terms included. -/
def Claim.distributed_readout_barrier : Prop :=
  ∀ n : ℕ, 0 < n → ∃ A : Instance n, A.sparse ∧
    (∀ ψ : Input n → ℂ, vectorNormSq ψ / 16 ≤ energy (source A) ψ) ∧
    (∀ s : Finset (Row n), 8192*s.card ≤ n →
      ∃ x : Input n, ∀ r ∈ s, A.bit x r = 0) ∧
    ∀ (b d c q : ℕ) (W : Network n b d c q), W.realizes A →
      vectorNormSq W.candidate = 1 ∧
      ∀ (m : ℕ) (H : Fin m → Op (Space b d c q)) (w ε : Fin m → ℝ),
        (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 → (∀ i, W.test (H i) (ε i)) →
        energy (∑ i, (w i : ℂ) • H i) W.candidate ≤ ∑ i, w i * ε i

end
end TruthMines.Results.DistributedReadoutBarrier
