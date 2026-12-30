module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Readout

/-!
# Redundant transmissions in the grouped history architecture

A port uses a change of basis on the Bell labels of one player. In these
coordinates one can read the input half of a transmission Choi tensor.
The cell is that half's basis index, in a basis adapted to the transmitted code.
The terms may test all computations at the player. They must leave this
outgoing bundle unchecked in raw coordinates.

The uniformity and support conditions concern an open unitary circuit,
before any injection or postselection. Neither contains a bound on energy.
-/

@[expose] public section

open scoped Matrix
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

abbrev Letter (d : ℕ) := Fin (d+1)
abbrev Vec (b d c q : ℕ) := Space b d c q → ℂ

variable {n b d c q : ℕ}

/-- The chosen packet has k+1 possible input symbols, of which the code uses
only those in kept. The label change is on the entire group, including
the selected Bell pairs. -/
structure Port (d : ℕ) where
  k : ℕ
  cell : Letter d → Fin (k+1)
  kept : Finset (Fin (k+1))
  U : Op (Letter d)
  left : Uᴴ * U = 1
  right : U * Uᴴ = 1

def slice (i : Fin b) (f : Labels b d) (v : Vec b d c q) (z : Data c × Data q) :
    Letter d → ℂ := fun j => v (Function.update f i j,z)

def Port.mask (P : Port d) : Op (Letter d) :=
  P.Uᴴ * (Matrix.diagonal (fun j => if P.cell j ∈ P.kept then (1 : ℂ) else 0) * P.U)

def Port.retain (P : Port d) (i : Fin b) (v : Vec b d c q) : Vec b d c q :=
  fun p => (P.mask *ᵥ slice i p.1 v p.2) (p.1 i)

def Port.cellMass (P : Port d) (i : Fin b) (f : Labels b d) (v : Vec b d c q)
    (a : Fin (P.k+1)) : ℝ :=
  ∑ z : Data c × Data q, ∑ j : Letter d, if P.cell j = a then
    ‖(P.U *ᵥ slice i f v z) j‖^2 else 0

/-- With other labels fixed, the receiver's open input is uniform. When
the other local bonds are clean and the incoming half matches the outgoing
one, the transmitter has support only on valid encoded symbols. -/
def Port.encoded (P : Port d) (i : Fin b) (v : Vec b d c q) : Prop :=
  (∀ f a a', P.cellMass i f v a = P.cellMass i f v a') ∧
  ∀ f z j, P.U j 0 ≠ 0 → P.cell j ∉ P.kept →
    (P.U *ᵥ slice i f v z) j = 0

def Network.raw (W : Network n b d c q) (x : Input n) : Vec b d c q :=
  fun p => W.branch x p.1 p.2

def Network.decorate (W : Network n b d c q) (a : Bias c) (v : Vec b d c q) :
    Vec b d c q :=
  fun p => W.coeff p.1 * tilt a Finset.univ p.2.1 * v p

/-- Equal squared weight per nonidentity label of one group. B bounds the
total nonidentity odds of a group. No convergence to zero is required. -/
def Network.grouped (W : Network n b d c q) (J : Finset (Fin b))
    (ρ : Fin b → ℝ) (B : ℝ) : Prop :=
  ∀ i ∈ J, (d : ℝ) * (ρ i)^2 ≤ B ∧ ∀ f : Labels b d, f i ≠ 0 →
    ‖W.coeff f‖^2 = (ρ i)^2 * ‖W.coeff (Function.update f i 0)‖^2

/-- Raw local projector G, with the usual invertible change of kernel.
Each selected transmission is untouched by this raw test. -/
def Network.openPorts (W : Network n b d c q) (H : Op (Space b d c q))
    (J : Finset (Fin b)) (a : Bias c) (τ : ℝ) : Prop :=
  ∃ G : Op (Space b d c q), G.IsHermitian ∧ G * G = G ∧
    (∀ x, G *ᵥ W.raw x = 0) ∧
    (∀ v, H *ᵥ W.decorate a v = 0 ↔ G *ᵥ v = 0) ∧
    ∀ i ∈ J, ∃ P : Port d, (P.kept.card : ℝ) ≤ τ * (P.k+1 : ℝ) ∧
      (∀ v, G *ᵥ P.retain i v = P.retain i (G *ᵥ v)) ∧
      ∀ x, P.encoded i (W.raw x)

/-- Even for two groups of total nonidentity odds B=1 the bound is at most
16 times the occupied port fraction, times the visible readout cost. -/
def Network.portPrice (W : Network n b d c q) (V : View b c q) (a : Bias c)
    (B τ : ℝ) : ℝ :=
  (∏ i ∈ V.reads, max 1 (‖a i‖^2)) * (4 * B * (1+B)^2 * τ) /
    (1-W.noise)^V.reads.card

def Network.portTest (W : Network n b d c q) (H : Op (Space b d c q)) (ε : ℝ) : Prop :=
  effect H ∧ ∃ (V : View b c q) (a : Bias c) (ρ : Fin b → ℝ) (B τ : ℝ),
    0 < d ∧ 0 ≤ B ∧ 0 ≤ τ ∧ V.groups.card ≤ 2 ∧ V.supports H ∧
    W.privateOn V.qubits ∧ 8192 * ((V.reads ∩ W.active).image W.row).card ≤ n ∧
    (∀ i, a i ≠ 0) ∧ W.grouped V.groups ρ B ∧ W.openPorts H V.groups a τ ∧
    W.portPrice V a B τ ≤ ε

/-- The single physical candidate works simultaneously for ordinary and
open-port tests, including arbitrary mixtures of the two. -/
def Claim.open_port_barrier : Prop :=
  ∀ n : ℕ, 0 < n → ∃ A : Instance n, A.sparse ∧
    (∀ ψ : Input n → ℂ, vectorNormSq ψ / 16 ≤ energy (source A) ψ) ∧
    (∀ s : Finset (Row n), 8192*s.card ≤ n →
      ∃ x : Input n, ∀ r ∈ s, A.bit x r = 0) ∧
    ∀ (b d c q : ℕ) (W : Network n b d c q), W.realizes A →
      vectorNormSq W.candidate = 1 ∧
      ∀ (m : ℕ) (H : Fin m → Op (Space b d c q)) (w ε : Fin m → ℝ),
        (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        (∀ i, W.test (H i) (ε i) ∨ W.portTest (H i) (ε i)) →
        energy (∑ i, (w i : ℂ) • H i) W.candidate ≤ ∑ i, w i * ε i

end
end TruthMines.Results.DistributedReadoutBarrier
