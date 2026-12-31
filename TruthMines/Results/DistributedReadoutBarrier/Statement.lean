module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Widths
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Odds
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Choi
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Trade
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Physical

/-!
# Distributed readout barriers

Closed finite statements for coherent and deterministic readout, encoded
messages, open terminal decoders and the spectral effect of sign changes at
arbitrary positive filter scales. Coded returns are compared by distance.
Encoded outgoing programs are covered without a return trip, even when
each receiver retains all output registers. Opposite phase choices give
a quadratic energy estimate for any finite list of vectors. A folded clock
shows sharp order for the protected-state obstruction. Vanishing mixed moments
also give a finite bound for a sign change across a propagation path. The optimal
strength tradeoff is attained by explicit finite quadratic forms.
A contraction between two lists of branches transfers spectral lower bounds.
The comparison covers complementary qubit measurements, with a physical
witness for at least one mixed instance from a bound on the site weights.
-/

@[expose] public section

open scoped Matrix InnerProductSpace
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

/-! ## Corner -/

section
open scoped Matrix Fin.NatCast
open Corner

def Claim.corner : Prop :=
  ∀ d : ℕ, ∀ A B x θ φ ψ : ℝ, angles d A B x θ φ ψ →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (S : ℕ → ColSpace α),
      Monotone S → ∃ U : Op α, ∀ C D X : Op α,
        width C A → advances S d C → fixed S d D → bridge S d X →
        (ψ = 0 ∨ bounded (X+Xᴴ) B) →
        pair U (C+D+(X+Xᴴ)) (C+D-(X+Xᴴ)) (A*(1-Real.cos θ))

def Claim.moment_corner : Prop :=
  ∀ d : ℕ, ∀ A B x θ φ ψ : ℝ, angles d A B x θ φ ψ →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (C X : Op α),
      width C A → (∀ j < d, X * C^j * X = 0) →
      (ψ = 0 ∨ bounded (X+Xᴴ) B) →
      ∃ U : Op α, pair U (C+(X+Xᴴ)) (C-(X+Xᴴ)) (A*(1-Real.cos θ))

def Claim.distant_sign : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (α : Type) [Fintype α] [DecidableEq α] (C X : Op α) (w : ℝ),
    0 ≤ w → width C (w/2) → (∀ j < d, X * C^j * X = 0) →
      ∃ U : Op α, pair U (C+(X+Xᴴ)) (C-(X+Xᴴ)) (w * Band.gap d)

end

/-! ## Optimal -/

section
open scoped Matrix Fin.NatCast

def Claim.optimal_corner : Prop :=
  ∀ n : ℕ, ∀ A B x θ φ ψ G : ℝ, Corner.Balanced n A B x θ φ ψ G →
    Corner.angles (n+2) A B x θ φ ψ ∧ Corner.realizes n A B x θ G ∧
    (A*(1-x^2) ≤ 2*B*x → Corner.normalized n A B x G)

end

/-! ## Trade -/

section
open scoped Matrix Fin.NatCast
open Corner

def Claim.angles_exist : Prop :=
  ∀ (n : ℕ) (A B : ℝ), 0 < A → 0 < B →
    ∃ x θ φ ψ G : ℝ, Balanced n A B x θ φ ψ G ∧
      (A ≤ 2*B → A*(1-x^2) ≤ 2*B*x)

def Claim.trade : Prop :=
  ∀ (n : ℕ) (A B : ℝ), 0 < A → 0 < B →
    ∃ x θ φ ψ G : ℝ, Balanced n A B x θ φ ψ G ∧ realizes n A B x θ G ∧
      (A ≤ 2*B → normalized n A B x G) ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : ℕ → ColSpace α),
        Monotone S → ∃ U : Op α, ∀ C D X : Op α,
          width C A → advances S (n+2) C → fixed S (n+2) D → bridge S (n+2) X →
          bounded (X+Xᴴ) B →
          pair U (C+D+(X+Xᴴ)) (C+D-(X+Xᴴ)) (A*(1-Real.cos θ))

end

/-! ## Clock -/

section
open scoped Matrix Fin.NatCast
open Clock

def Claim.clock_weights : Prop :=
  ∀ (d : ℕ), (∑ i ∈ range (d+1), arcsine d i) = 1 ∧
    (∀ i, 0 < arcsine d i) ∧
    ∀ (z : ℝ) (p : ℕ → ℝ), 0 < d → weights d z p →
      4 / p 0 + ∑ t ∈ range d, resistance d p t ≤ 24 * z * (d:ℝ)^2

def Claim.clock : Prop :=
  ∀ (d : ℕ) (z : ℝ) (p : ℕ → ℝ), 0 < d → weights d z p →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (B J : Op α),
      Jᴴ * J = 1 → (1+J)*B = 1+J →
      ∀ x : ℕ → α → ℂ, x d = J *ᵥ x 0 →
        mass d p x ≤ 18 * z * (d:ℝ)^2 * cost d p B x

end

/-! ## Boundary -/

section
open scoped Matrix Fin.NatCast

def Claim.boundary : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (m : ℕ) (C : Hidden α)
    (Y N : Fin m → Op α) (checks : Finset (Fin m)),
    C.valid → C.verifier Y N checks →
    ∀ p : Fin m → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      let e := (∑ i ∈ checks, p i) * chord C.q ^ 2
      e ≤ (Real.pi/(2*C.q))^2 ∧
      transfer (program Y p) (program N p) e ∧ transfer (program N p) (program Y p) e

end

/-! ## Fold -/

section
open scoped Matrix Fin.NatCast
open Clock

def Claim.folded : Prop :=
  ∀ (d : ℕ) (z : ℝ) (s : ℕ → ℝ), 2 ≤ d → profile d z s →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (B J : Op α),
      Jᴴ * J = 1 → (1+J)*B = 1+J →
      ∀ v : Subsets d → α → ℂ, v univ = J *ᵥ v ∅ →
        dataNorm d v ≤ 18 * z * (d:ℝ)^2 * Clock.folded d s B v

def Claim.folded_zero : Prop :=
  ∀ (d : ℕ) (z : ℝ) (s : ℕ → ℝ), 2 ≤ d → profile d z s →
    ∀ (α : Type) [Fintype α] (B J : Op α) (u : α → ℂ),
      0 < vectorNormSq u → J *ᵥ u = u → B *ᵥ u = 0 →
      ∃ v : Subsets d → α → ℂ, v univ = J *ᵥ v ∅ ∧
        0 < dataNorm d v ∧ Clock.folded d s B v = 0

end

/-! ## Twist -/

section
open scoped Matrix Fin.NatCast

def Claim.twist : Prop :=
  ∀ d t : ℕ, 0 < d → 0 < t → ∀ (α : Type) [Fintype α] (x : ℕ → α → ℂ),
    Band.gap (d+t) * Band.mass d x ≤ Band.grad d x +
      vectorNormSq (x 0 + x d) / (4*(t:ℝ))

end

/-! ## Precise -/

section
open scoped Matrix Fin.NatCast

def Claim.precise_boundary : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (m : ℕ) (C : Hidden α)
    (Y N : Fin m → Op α) (checks : Finset (Fin m)),
    C.valid → C.verifier Y N checks →
    ∀ p : Fin m → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
      let e := (∑ i ∈ checks, p i) * Band.gap (C.q + 1)
      e ≤ (Real.pi/(2*((C.q:ℝ)+1)))^2 ∧
      transfer (program Y p) (program N p) e ∧ transfer (program N p) (program Y p) e

end

/-! ## Bands -/

section
open scoped Matrix Fin.NatCast

def Claim.selected_bands : Prop :=
  ∀ d t : ℕ, 0 < d → 0 < t → ∀ (α : Type) [Fintype α] (u a b : α → ℝ) (h e r : ℝ),
    Band.central d u h e → Band.paired a b r →
    (∀ (x : α → ℕ → ℝ) (c : ℝ),
      (Band.gap (d+t) - 2*e - r/t) * ∑ j, Band.size d (x j) ≤
        Band.selected d t u h a b x c) ∧
    (∃ x : α → ℕ → ℝ, 0 < ∑ j, Band.size d (x j) ∧
      Band.selected d t u h a (-b) x 1 ≤
        (2*e + 2*r/(t*((d:ℝ)+1))) * ∑ j, Band.size d (x j))

def Claim.other_bands : Prop :=
  ∀ d t : ℕ, 0 < d → 0 < t → ∀ (u h : ℝ), 0 ≤ h →
    d*h ≤ 1/(t:ℝ) → 4*h ≤ (1/(t:ℝ))^2 → -((d:ℝ)*h) ≤ u → u ≤ 1 →
    ∀ x : ℕ → ℝ,
      min (Band.gap (d+t) - h/2) ((1/(t:ℝ))^3 / 2) * Band.size d x ≤
        Band.chain d u h x + 2*Band.border d x / t

end

/-! ## Sign -/

/-- Exact interpolation of both signs with at most πt/d variation when
t ports are excluded. There is a single phase before choosing the test. -/
def Claim.port_phase : Prop :=
  ∀ (β : Type) (A : SignedPorts β), A.valid →
    ∃ f : β → ℂ, A.fits f ∧ A.ignores ∅ f ∧
      ∀ F : Finset (Fin A.count), F.card < A.d →
        ∃ g : β → ℂ, A.fits g ∧ A.ignores F g ∧
          ∀ x, ‖f x - g x‖ ≤ Real.pi * F.card / A.d

/-! ## Meter -/

/-- One unitary works for all tests and all report and Bell weights. -/
def Claim.meter_change : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Meter α β), M.valid →
    ∃ (U : Op α) (f : β → ℂ), U.IsHermitian ∧ U * U = 1 ∧
      U * M.P = M.P ∧ M.ports.fits f ∧ M.ports.ignores ∅ f ∧
      (∀ y, U * M.B false y = M.B true y * Matrix.diagonal f) ∧
      ∀ (G H : Op α) (δ : ℝ), M.relates G H δ →
        ∀ v, |energy H (U *ᵥ v) - energy G v| ≤ δ * vectorNormSq v

/-- A whole distributed program. For two-ended tests touching at most
one port at each endpoint, take ε = 2√2π/d, regardless of the number of
changes or the number of reports. -/
def Claim.meter_spectrum : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (r m : ℕ) (H : ℕ → Fin m → Op α)
    (cost : ℕ → Fin m → ℝ) (ε : ℝ),
    (∀ j < r, meterStep (H j) (H (j+1)) (cost j)) →
    (∀ i, ∑ j ∈ Finset.range r, cost j i ≤ ε) →
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i v, |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤ ε * vectorNormSq v) ∧
      ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∀ v, |energy (program (H r) p) (U *ᵥ v) - energy (program (H 0) p) v| ≤
          ε * vectorNormSq v

/-! ## Source -/

section
open scoped Matrix Fin.NatCast

def Claim.private_change : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (q : ℕ) (M : Frame α β) (E : PortTests β), 0 < q → M.privateOn E q →
    ∃ U : Op α, U.IsHermitian ∧ U * U = 1 ∧ U * M.P = M.P ∧
      (∀ G, M.passive E G → G * U = U * G) ∧
      ∀ G H, M.parent E G H → ∀ v,
        |energy H (U *ᵥ v) - energy G v| ≤ localError q * vectorNormSq v

def Claim.private_programs : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (q r m : ℕ) (H : ℕ → Fin m → Op α)
    (ends : Fin m → Finset ℕ), 0 < q → privateGraph q r H ends →
    2 * localError q ≤ Real.sqrt 2 * Real.pi / q ∧
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i v, |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤
        (ends i).card * localError q * vectorNormSq v) ∧
      ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∀ v, |energy (program (H r) p) (U *ᵥ v) - energy (program (H 0) p) v| ≤
          2 * localError q * vectorNormSq v

end

/-! ## Interlace -/

section
open scoped Matrix Fin.NatCast

def Claim.interlace : Prop :=
  ∀ (β : Type) [Fintype β] [DecidableEq β] (C : Hidden β), C.valid →
    chord C.q ≤ Real.pi / (2 * C.q) ∧
    ∃ U : Op β, C.solution ∅ U ∧
      ∀ F : Finset (Fin C.ports), F.card ≤ 1 → ∃ V : Op β,
        C.solution F V ∧ ∀ x, vectorNormSq (U *ᵥ x - V *ᵥ x) ≤
          chord C.q ^ 2 * vectorNormSq x

end

/-! ## Quadratic -/

section
open scoped Matrix Fin.NatCast
open ParityCycle

def Claim.paired_change : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (q : ℕ) (M : Frame α β) (E : PortTests β), 0 < q → M.privateOn E q →
    ∃ U V : Op α, U.IsHermitian ∧ U*U = 1 ∧ V.IsHermitian ∧ V*V = 1 ∧
      (∀ G, M.passive E G → G*U = U*G ∧ G*V = V*G) ∧
      ∀ G H, M.parent E G H →
        twoPhases U V G H (chord q ^ 2) ∧ twoPhases U V H G (chord q ^ 2)

def Claim.quadratic_programs : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (q r m : ℕ) (H : ℕ → Fin m → Op α)
    (ends : Fin m → Finset ℕ), 0 < q → privateGraph q r H ends →
    quadratic q (H 0) (H r) ends

def Claim.quadratic_outgoing : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (q r m : ℕ) (H : ℕ → Fin m → Op α)
    (ends : Fin m → Finset ℕ), 0 < q → (∀ i, (ends i).card ≤ 2) →
    (∀ j < r, outgoing q j (H j) (H (j+1)) ends) →
    quadratic q (H 0) (H r) ends

def Claim.quadratic_paths : Prop :=
  ∀ (n l m q : ℕ) [NeZero n], n = 2*l+1 → 0 < q →
    ∀ (α : Type) [Fintype α] [DecidableEq α] (F : Word n → Fin m → Op α)
      (ends : Fin m → Finset ℕ), outgoingPaths q F ends →
      ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        let Y := program (F (paths l (0 : Bits n))) p
        let N := program (F (paths l (oneSign n))) p
        price q ends p ≤ (Real.pi / (2*q))^2 ∧
        transfer Y N (price q ends p) ∧ transfer N Y (price q ends p)

end

/-! ## Outgoing -/

section
open scoped Matrix Fin.NatCast
open ParityCycle

def Claim.outgoing_programs : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (q r m : ℕ) (H : ℕ → Fin m → Op α)
    (ends : Fin m → Finset ℕ), 0 < q → (∀ i, (ends i).card ≤ 2) →
    (∀ j < r, outgoing q j (H j) (H (j+1)) ends) →
    spectrumMatch q (H 0) (H r) ends

def Claim.relay_amplifier : Prop :=
  ∀ (n l m D : ℕ) [NeZero n], n = 2*l+1 → m < l → 1 < D → D ≤ m → m ≤ 16*D →
    (∀ (r x : Bits n), reports l (paths l r) x = paths l (residual r x)) ∧
    (∃ u, vectorNormSq u = 1 ∧ energy (input (0 : Bits n)) u = 0 ∧
      energy (input (oneSign n)) u = 1/(n:ℝ) ∧ energy (ideal l (0 : Bits n)) u = 0) ∧
    (∀ v, 0 ≤ energy (input (0 : Bits n)) v ∧ 0 ≤ energy (ideal l (0 : Bits n)) v ∧
      (1/(n:ℝ))*vectorNormSq v ≤ energy (input (oneSign n)) v ∧
      energy (ideal l (oneSign n)) v = vectorNormSq v / 2) ∧
    (∀ (F : FaultSet n m) (r x : Bits n) (z : Word n), (∑ i, r i) = 1 →
      (∀ i ∉ F.affected l D, ∀ b, z (i,b) = reports l (paths l r) x (i,b)) →
      m*n ≤ m*(rejects z + 66*(F.hosts.card+F.rows.card)) + 32*F.links) ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] (k : ℕ)
      (F : Word n → Fin k → Op α) (ends : Fin k → Finset ℕ),
      outgoingPaths (D-1) F ends →
      spectrumMatch (D-1) (F (paths l (0 : Bits n))) (F (paths l (oneSign n))) ends

end

/-! ## Cycle -/

section
open scoped Matrix Fin.NatCast
open ParityCycle

/-- Input minima 0 and 1/n. The ideal powered NO check equals I/2 even
on arbitrary entangled inputs. After compilation, one unitary matches
all vectors on all terms. -/
def Claim.cycle_barrier : Prop :=
  ∀ (n d : ℕ) [NeZero n], 0 < d → n = 2*d+1 →
    (∀ (r x : Bits n), reports d (paths d r) x = paths d (residual r x)) ∧
    (∃ u, vectorNormSq u = 1 ∧ energy (input (0 : Bits n)) u = 0 ∧
      energy (input (oneSign n)) u = 1/(n:ℝ) ∧ energy (ideal d (0 : Bits n)) u = 0) ∧
    (∀ v, 0 ≤ energy (input (0 : Bits n)) v ∧ 0 ≤ energy (ideal d (0 : Bits n)) v ∧
      (1/(n:ℝ))*vectorNormSq v ≤ energy (input (oneSign n)) v ∧
      energy (ideal d (oneSign n)) v = vectorNormSq v / 2) ∧
    robust n d ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] (k m : ℕ)
      (F : Word n → Fin m → Op α) (owner : Fin m → ℕ),
      localSigns F k owner →
      ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        (∀ i v, |energy (F (paths d (oneSign n)) i) (U *ᵥ v) -
          energy (F (paths d (0 : Bits n)) i) v| ≤ (1/(2:ℝ)^k) * vectorNormSq v) ∧
        ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
          ∀ v, |energy (program (F (paths d (oneSign n))) p) (U *ᵥ v) -
            energy (program (F (paths d (0 : Bits n))) p) v| ≤ (1/(2:ℝ)^k) * vectorNormSq v

end

/-! ## Relay -/

section
open scoped Matrix Fin.NatCast
open ParityCycle

def Claim.relay_faults : Prop :=
  ∀ (n l m D : ℕ) [NeZero n], n = 2*l+1 → m < l → 0 < D → D ≤ m → m ≤ 16*D →
    ∀ (F : FaultSet n m),
      (∑ p, F.seats p) = 2*m*F.hosts.card ∧
      (∀ i : Fin n, Function.Injective (relayHost (m := m) i) ∧
        ∀ j : Fin m, relayHost i j ≠ i ∧ relayHost i j ≠ i + (l : Fin n)) ∧
      ∀ (r x : Bits n) (z : Word n), (∑ i, r i) = 1 →
        (∀ i ∉ F.affected l D, ∀ b, z (i,b) = reports l (paths l r) x (i,b)) →
        D*n ≤ D*(rejects z + 2*F.hosts.card + F.rows.card) +
          2*(F.links + 2*m*F.hosts.card) ∧
        m*n ≤ m*(rejects z + 66*(F.hosts.card+F.rows.card)) + 32*F.links

end

/-! ## Distance -/

section
open ParityCycle

def Claim.distance_barrier : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (d r m : ℕ) (H : ℕ → Fin m → Op α)
    (ends : Fin m → Finset ℕ), 1 < d → codedGraph d r H ends →
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i v, |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤ decay d * vectorNormSq v) ∧
      ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∀ v, |energy (program (H r) p) (U *ᵥ v) - energy (program (H 0) p) v| ≤
          decay d * vectorNormSq v

/-- Ideal amplification from 1/n to 1/2, with a physical loss tending
to zero in the distance, at arbitrary matched positive amplitudes. -/
def Claim.coded_cycle : Prop :=
  ∀ (n l : ℕ) [NeZero n], 0 < l → n = 2*l+1 →
    (∀ (r x : Bits n), reports l (paths l r) x = paths l (residual r x)) ∧
    (∃ u, vectorNormSq u = 1 ∧ energy (input (0 : Bits n)) u = 0 ∧
      energy (input (oneSign n)) u = 1/(n:ℝ) ∧ energy (ideal l (0 : Bits n)) u = 0) ∧
    (∀ v, 0 ≤ energy (input (0 : Bits n)) v ∧ 0 ≤ energy (ideal l (0 : Bits n)) v ∧
      (1/(n:ℝ))*vectorNormSq v ≤ energy (input (oneSign n)) v ∧
      energy (ideal l (oneSign n)) v = vectorNormSq v / 2) ∧
    ∀ (α : Type) [Fintype α] [DecidableEq α] (d m : ℕ)
      (F : Word n → Fin m → Op α) (ends : Fin m → Finset ℕ),
      1 < d → codedPaths d F ends →
      ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
        (∀ i v, |energy (F (paths l (oneSign n)) i) (U *ᵥ v) -
          energy (F (paths l (0 : Bits n)) i) v| ≤ decay d * vectorNormSq v) ∧
        ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
          ∀ v, |energy (program (F (paths l (oneSign n))) p) (U *ᵥ v) -
            energy (program (F (paths l (0 : Bits n))) p) v| ≤ decay d * vectorNormSq v

end

/-! ## Readout -/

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

/-! ## Ports -/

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

/-! ## Scales -/

/-- The NO upper bound and the simultaneous tradeoff hold at every scale.
If (d+1)τμ stays bounded and completeness energy tends to zero, NO energy
tends to zero whatever the scaling of ρ, including per-label rescaling. -/
def Claim.all_scales_barrier : Prop :=
  ∀ n : ℕ, 0 < n → ∃ A : Instance n, A.sparse ∧
    (∀ ψ : Input n → ℂ, vectorNormSq ψ / 16 ≤ energy (source A) ψ) ∧
    (∀ s : Finset (Row n), 8192*s.card ≤ n →
      ∃ x : Input n, ∀ r ∈ s, A.bit x r = 0) ∧
    ∀ (b d c q : ℕ) (W : Network n b d c q), W.realizes A → W.noise = 0 →
      vectorNormSq W.candidate = 1 ∧
      ∀ (m : ℕ) (H : Fin m → Op (Space b d c q)) (w : Fin m → ℝ) (ρ τ : ℝ),
        0 < ρ → 0 ≤ τ → (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        (∀ i, W.scaleTest (H i) ρ τ) →
        let e := energy (∑ i, (w i : ℂ) • H i) W.candidate
        e ≤ 3 * (d+1 : ℝ) * τ * ρ^2 ∧
        ∀ (μ : ℝ), 0 ≤ μ → μ ≤ 1/8 →
          ∀ (l t : ℕ) (Y : Fin t → EdgeRead l) (p : Fin t → ℝ),
            (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ i, (Y i).valid ρ μ) →
            ∀ v : Fin l → ℂ, vectorNormSq v = 1 →
              e^2 ≤ 36 * (1 + 3 * (d+1 : ℝ) * τ * μ)^2 * ∑ i, p i * (Y i).cost v

/-! ## Noisy -/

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

/-! ## Odds -/

/-- Terms of zero mass contribute zero. On every term of positive mass
the strict upper bound ensures an ordinary finite denominator. -/
def Claim.noisy_odds : Prop :=
  ∀ (ι : Type) [Fintype ι] (b d c q : ℕ) (R : Run ι b d c q), R.valid →
    ∀ (V : View b c q) (a : Bias c) (H : Op (Space b d c q)),
    effect H → V.supports H → R.corrects V.qubits →
    (∀ j, a j ≠ 0) → H *ᵥ R.history a = 0 →
    (∀ i, 0 < R.mass V a i → R.charge H i < 1) ∧
    (∑ i, R.mass V a i * (R.charge H i / (1 - R.charge H i))) ≤ R.budget V a ∧
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ R.price V a / (1 + R.price V a) ∧
      ∀ u, energy H (R.embed u) = e * vectorNormSq u

/-! ## Widths -/

/-- For every physical YES vector there is a physical NO vector on the
full tensor product. The finite loss is independent of the common scale.
For ε=1/(24r) it is at most 2/r, even at positive completeness thresholds. -/
def Claim.width_barrier : Prop :=
  ∀ n : ℕ, 0 < n → ∃ A : Instance n, A.sparse ∧
    (∀ ψ : Input n → ℂ, vectorNormSq ψ / 16 ≤ energy (source A) ψ) ∧
    (∀ s : Finset (Row n), 8192*s.card ≤ n →
      ∃ x : Input n, ∀ u ∈ s, A.bit x u = 0) ∧
    ∀ (b d c q r m : ℕ), 0 < r →
    ∀ (W : Fin r → Network n b d c q) (N Y : Fin r → Fin m → Dressed (Space b d c q))
      (w : Fin r → Fin m → ℝ) (τ μ : Fin r → ℝ) (ε ρ : ℝ),
      separated d τ μ ε → 0 < ρ →
      (∀ i, (W i).realizes A ∧ (W i).noise = 0 ∧ rawMatch (N i) (Y i) ∧
        (∀ a, 0 ≤ w i a) ∧ (∑ a, w i a) = 1 ∧
        ∀ a, (N i a).valid ρ (μ i) ∧ (Y i a).valid ρ (μ i) ∧
          (W i).scaleTest (N i a).phys ρ (τ i)) →
      ∀ ψ : (Fin r → Space b d c q) → ℂ, vectorNormSq ψ = 1 →
        ∃ φ : (Fin r → Space b d c q) → ℂ, vectorNormSq φ = 1 ∧
          energy (assembled fun i => physical (N i) (w i)) φ ≤
            energy (assembled fun i => physical (Y i) (w i)) ψ + 24*ε + (r : ℝ)⁻¹

/-- A single schedule of integer widths tested against *all* common
per-label weights. L is the number of external logical outgoing wires for
an edge test, with at most 2L for a vertex. There is a concrete gap on the
input tensor product and an explicit vanishing upper bound on the difference
of the output energies, even when the completeness threshold is positive. -/
def Claim.packet_family : Prop :=
  ∀ n : ℕ, 0 < n → ∃ A : Instance n, A.sparse ∧
    (∀ s : Finset (Row n), 8192*s.card ≤ n →
      ∃ x : Input n, ∀ u ∈ s, A.bit x u = 0) ∧
    ∀ r : ℕ, 0 < r →
      (∀ v : (Fin r → Input n) → ℂ, vectorNormSq v = 1 →
        1/16 ≤ energy (assembled fun _ : Fin r => source A) v) ∧
      ∀ (L b d c q m : ℕ), 0 < L →
        (∀ i : Fin r, 2^(4 * widthAt r i * L) ≤ d+1) →
        ∀ (W : Fin r → Network n b d c q) (N Y : Fin r → Fin m → Dressed (Space b d c q))
          (w : Fin r → Fin m → ℝ) (ρ : ℝ), 0 < ρ →
          (∀ i, (W i).realizes A ∧ (W i).noise = 0 ∧ rawMatch (N i) (Y i) ∧
            (∀ a, 0 ≤ w i a) ∧ (∑ a, w i a) = 1 ∧
            ∀ a, (N i a).valid ρ (chartRatio d r L i) ∧
              (Y i a).valid ρ (chartRatio d r L i) ∧
              (W i).scaleTest (N i a).phys ρ (occupied r L i)) →
          ∀ ψ : (Fin r → Space b d c q) → ℂ, vectorNormSq ψ = 1 →
            ∃ φ : (Fin r → Space b d c q) → ℂ, vectorNormSq φ = 1 ∧
              energy (assembled fun i => physical (N i) (w i)) φ ≤
                energy (assembled fun i => physical (Y i) (w i)) ψ + 2/(r : ℝ)

/-! ## Gauge -/

/-- The explicit reflection approximately intertwines every term, even
for programs that change the weights from term to term. -/
def Claim.packet_gauge : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (R : ChangeRow α β), R.valid →
    let U := R.unitary
    U.IsHermitian ∧ U * U = 1 ∧ U * R.P = R.P ∧ U * R.Z = R.Z * U ∧
    U * R.W false = R.W true * R.route none ∧
    ∀ (L M : Op α) (δ : ℝ), R.relates L M δ → ∀ v,
      |energy M (U *ᵥ v) - energy L v| ≤ δ * vectorNormSq v

/-! ## Transmission -/

/-- A single physical unitary works for every state and every weighting
simultaneously, with no growth of the error in the size of the graph.
For any two fixed thresholds a < b, choose k so that 2^(-k) < b-a. -/
def Claim.return_packets : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (r k m : ℕ)
    (H : ℕ → Fin m → Op α) (owner : Fin m → ℕ),
    (∀ j < r, signStep (H j) (H (j+1)) k j owner) →
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i v, |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤
        (1/(2:ℝ)^k) * vectorNormSq v) ∧
      ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∀ v, |energy (program (H r) p) (U *ᵥ v) - energy (program (H 0) p) v| ≤
          (1/(2:ℝ)^k) * vectorNormSq v

/-! ## Decoder -/

/-- A completeness obstruction, including arbitrary nonnegative output
tilts favoring rejection and arbitrary positive vertex scales. -/
def Claim.open_decoder : Prop :=
  ∀ (α : Type) [Fintype α] (m : ℕ) (D : Fin m → Decoder α) (p : Fin m → ℝ) (E : Op α),
    (∀ i, (D i).valid) → (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → effect E →
    ∀ v, vectorNormSq v = 1 → (1:ℝ)/16 ≤ energy (decoderHamiltonian D p E) v

/-! ## Encoded -/

/-- All nonconstant low-weight product coefficients of either report
projector vanish. At nonzero weights the two coefficients are negatives. -/
def Claim.decoder_modes : Prop :=
  ∀ (p d : ℕ) (C : ShareCode p), C.corrects d →
    ∀ (A : Op (Fin C.held)) (E : C.Legs), C.traceless E →
    ∀ b, ((C.whereActive E).card < d → C.response A E (!b) = C.response A E b) ∧
      (0 < (C.whereActive E).card → C.response A E (!b) = - C.response A E b) ∧
      (0 < (C.whereActive E).card → (C.whereActive E).card < d → C.response A E b = 0)

/-- A single change of basis compares every physical spectrum. The proof
derives sign separation from the code, including arbitrary simultaneous
reports with the same sender and arbitrary nonzero filter scales. -/
def Claim.coded_returns : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (r m : ℕ) (H : ℕ → Fin m → Op α)
    (cost : ℕ → Fin m → ℝ) (ε : ℝ),
    (∀ j < r, codedStep (H j) (H (j+1)) (cost j)) →
    (∀ i, ∑ j ∈ Finset.range r, cost j i ≤ ε) →
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i v, |energy (H r i) (U *ᵥ v) - energy (H 0 i) v| ≤ ε * vectorNormSq v) ∧
      ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∀ v, |energy (program (H r) p) (U *ᵥ v) - energy (program (H 0) p) v| ≤
          ε * vectorNormSq v

/-! ## Collapse -/

/-- Every physical energy is at least (1-ε)/2. One computational vector
costs at most 1/2. The two bounds hold on every instance separately. -/
def Claim.report_collapse : Prop :=
  ∀ (α : Type) [Fintype α] (m : ℕ) (C : Fin m → Contact α) (p : Fin m → ℝ) (ε : ℝ),
    0 < ε → (∀ i, (C i).valid ∧ (C i).small ε) →
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∃ x, ∀ i, (C i).accepts x) →
    (∀ v, (1-ε)/2 * vectorNormSq v ≤ energy (paired C p) v) ∧
      ∃ u, vectorNormSq u = 1 ∧ energy (paired C p) u ≤ 1/2

/-- Arbitrary two physical spaces, terms, filter weights and program
sizes. No common choice of parameters on the two promise sides is needed. -/
def Claim.or_collapse : Prop :=
  ∀ (α β : Type) [Fintype α] [Fintype β] (m n k : ℕ)
    (Y : Fin m → Contact α) (N : Fin n → Contact β) (p : Fin m → ℝ) (q : Fin n → ℝ),
    (∀ i, (Y i).valid ∧ (Y i).many k) →
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∀ i, (N i).prop.IsHermitian ∧ (N i).prop * (N i).prop = (N i).prop) →
    (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 → (∃ x, ∀ i, (N i).accepts x) →
    ∀ v, vectorNormSq v = 1 → ∃ u, vectorNormSq u = 1 ∧
      energy (paired N q) u ≤ energy (paired Y p) v + 1 / (2:ℝ)^(k+1)

/-! ## Choi -/

section
open TruthMines.Core.OperatorTheory.ManyBody.Detectability.Internal.WindowKernels

/-- Exact inverse sandwich, spectral support and physical energy bound.
The final average is the half-and-half propagation and readout average. -/
def Claim.choi_barrier : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (m : ℕ) (D : Fin m → ChoiTest α)
    (p : Fin m → ℝ) (ε : ℝ), 0 < ε →
    (∀ i, (D i).valid ∧ (D i).light ε) →
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
    (∃ x, ∀ i, (D i).word x ∈ (D i).pass) →
    (∀ i, (D i).raw.IsHermitian ∧ (D i).raw * (D i).raw = (D i).raw ∧
      ((D i).pre * (D i).removeTilt)ᴴ * ((D i).pre * (D i).removeTilt) =
        (D i).filteredᴴ * (1 - (D i).raw) * (D i).filtered ∧
      (D i).parent.IsHermitian ∧ (D i).parent * (D i).parent = (D i).parent) ∧
    (∀ v, (1-ε)/2 * vectorNormSq v ≤ energy (choiHamiltonian D p) v) ∧
    ∃ u, vectorNormSq u = 1 ∧ energy (choiHamiltonian D p) u ≤ 1/2

end

/-! ## Coherent -/

section
open Layer

def Claim.coherent : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ι κ : Type) [Fintype ι] [Fintype κ]
    (T : ι → κ → E →L[ℂ] E) (x : ι → E) (y : κ → E) (m : ℝ),
    Transition T x y m →
    ∀ (A : ι → E →L[ℂ] E) (B : κ → E →L[ℂ] E) (β a : ℝ) (d : ι → κ → ℝ),
      (∀ i v, (⟪v, A i v⟫_ℂ).im = 0) → (∀ j v, (⟪v, B j v⟫_ℂ).im = 0) →
      (∀ i j, Commute (T i j) (B j)) →
      (∀ i j v, β * ‖v‖^2 ≤ (⟪v, (A i + B j) v⟫_ℂ).re) →
      (∀ i j, ‖A i * B j - B j * A i‖ ≤ d i j) →
      0 ≤ a → weight T x y d ≤ 2 * a^2 * m →
      (β - 2*a) * m ≤ total A x + total B y

end

/-! ## Cross -/

section
open scoped Matrix Fin.NatCast

def Claim.cross_layer : Prop :=
  ∀ (α : Type) [Fintype α] (A B : Fin 2 → Op α) (β δ : ℝ),
    0 ≤ δ → (∀ b, (A b).IsHermitian) → (∀ c, (B c).IsHermitian) →
    (∀ b c w, β * vectorNormSq w ≤ energy (A b + B c) w) →
    (∀ b c w, vectorNormSq ((A b * B c - B c * A b) *ᵥ w) ≤
      δ^2 * vectorNormSq w) →
    ∀ u v : α → ℂ,
      (β - 2 * Real.sqrt (δ / Real.sqrt 2)) * (vectorNormSq u + vectorNormSq v) ≤
        energy (A 0) u + energy (A 1) v +
        (energy (B 0) (u + v) + energy (B 1) (u - v)) / 2

end

/-! ## Physical -/

section
open Layer

def Claim.mixed_witness : Prop :=
  ∀ (α : Type) [Fintype α] [Nonempty α] (A B : Fin 2 → Op α)
    (L : Fin 2 → Fin 2 → Op α) (a ε δ : ℝ),
    (∀ b, (A b).IsHermitian) → (∀ c, (B c).IsHermitian) → witnesses A B a →
    mixed A B L ε → 0 ≤ δ →
    (∀ b c w, vectorNormSq ((A b * B c - B c * A b) *ᵥ w) ≤ δ^2 * vectorNormSq w) →
    low L (a + ε + 2 * Real.sqrt (δ / Real.sqrt 2))

def Claim.site_load : Prop :=
  ∀ (α σ : Type) [Fintype α] [Nonempty α] [DecidableEq σ]
    (G F : Fin 2 → Tests α σ) (L : Fin 2 → Fin 2 → Op α) (a ε η : ℝ) (k : ℕ),
    0 ≤ η → (∀ b s, (G b).load s ≤ η) → (∀ c j, ((F c).sites j).card ≤ k) →
    (∀ b c i j, Disjoint ((G b).sites i) ((F c).sites j) →
      Commute ((G b).g i) ((F c).g j)) →
    witnesses (fun b => (G b).half) (fun c => (F c).half) a →
    mixed (fun b => (G b).half) (fun c => (F c).half) L ε →
    low L (a + ε + Real.sqrt (k * η / (2 * Real.sqrt 2)))

end

/-! ## Roots -/

section
open scoped Matrix Fin.NatCast

def Claim.root_distance : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (d r m : ℕ) (H : ℕ → Fin m → Op α)
    (ends : Fin m → Finset ℕ), 1 < d → codedGraph d r H ends →
    projective (H 0) → projective (H r) →
    ∃ U : Op α, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ i v, vectorNormSq (Uᴴ *ᵥ (H r i *ᵥ (U *ᵥ v)) - H 0 i *ᵥ v) ≤
        decay d ^ 2 * vectorNormSq v) ∧
      ∀ (p : Fin m → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        ∀ v, vectorNormSq v = 1 →
          |Real.sqrt (energy (program (H r) p) (U *ᵥ v)) -
            Real.sqrt (energy (program (H 0) p) v)| ≤ decay d

end

end
end TruthMines.Results.DistributedReadoutBarrier
