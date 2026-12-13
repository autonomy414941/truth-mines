-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions.
-- Includes definitions from FiniteObstruction.TwoStageTransport.
module

public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Curves
public import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.RowCost
public import TruthMines.Core.NumberTheory.ABC.Scale
public import TruthMines.Core.NumberTheory.ABC.Cost.Data
import TruthMines.Core.NumberTheory.Transcendence.MatrixApprox.Basic
import TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Composition

/-!
# Network of two-stage transports

`Network` stores the transports and estimates needed to make
`TransportPrice.Data` for given probes. The first transport expands from
initial to hub mask law. Each second transport realizes one central
shift on the hub mask law. Importantly the first transport is shared
exactly between all labels (and also between all channels).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open TruthMines.Core.NumberTheory.ABC TruthMines.Core.NumberTheory.ABC.Decoder NumberField HorizontalPacket AlgebraicTransport Real Filter
open TruthMines.Core.NumberTheory.ABC.Transport (EvenFibers)

variable {d s : ℕ} [NeZero d] [NeZero s] {K : Type} [Field K]

/-- Two-stage transport data at the given sizes and target shifts.
`q` is the interpolation parameter. -/
structure Network (σ : Scale) (H : Fin σ.N → ℝ)
    (y : Fin σ.N → Fin σ.n → 𝓞 K) (P : Families d s) (q : ℕ) where
  D : Type
  [fin : Fintype D]
  [side : Nonempty D]
  Minus : Type
  Plus : Type
  [finMinus : Fintype Minus]
  [finPlus : Fintype Plus]
  [sideMinus : Nonempty Minus]
  [sidePlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  minus_log : log (Fintype.card Minus) ≤ σ.B
  plus_log : log (Fintype.card Plus) ≤ σ.cmask * σ.B
  start : Minus → G d (𝓞 K)
  hub : Plus → G d (𝓞 K)
  via : Matrix D D (𝓞 K)
  leg : Fin σ.N → Fin σ.n → Matrix D D (𝓞 K)
  feeStart : ℝ
  feeHub : Fin σ.N → ℝ
  via_good : Good K P (start ∘ minus) (hub ∘ plus) via feeStart (exp (-σ.lam * σ.B))
  leg_good (i j) : Good K P (hub ∘ plus) (fun x => hub (plus x) * central d (y i j))
    (leg i j) (feeHub i) (exp (-σ.kappa * σ.B))
  cheap (i) : feeHub i + feeStart ≤ σ.zeta * σ.gamma / 4 * q * H i

attribute [instance] Network.fin Network.side Network.finMinus Network.finPlus
  Network.sideMinus Network.sidePlus

/-- Networks of polynomial size at all large `q`, for all strong packets. -/
def Connected (σ : Scale) (H : Fin σ.N → ℝ)
    (y : Fin σ.N → Fin σ.n → 𝓞 K) (shape : Shape d s) : Prop :=
  ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong shape σ.a q →
    ∃ n : Network σ H y P q, Fintype.card n.D ≤ q ^ e

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
end

/-!
# Network: splitting the error

The discrepancy composition law separates two rank estimates.
Errors propagated from the shared first transport have low rank even
stacking vertically over labels. Errors from the second transports have
the much sharper rank estimate, one label at a time.
-/

public section

namespace TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open TruthMines.Core.NumberTheory.ABC TruthMines.Core.NumberTheory.ABC.Decoder TruthMines.Core.NumberTheory.ABC.Witt
open TruthMines.Core.NumberTheory.ABC.Cost NumberField HorizontalPacket AlgebraicTransport Filter
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.NumberTheory.ABC.Transport (discrepancy discrepancy_mul)
open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox (LowRank)
open scoped Kronecker

/-- Split the discrepancy of composed transport maps in the residue field. -/
theorem split_of_leaks {ι I G' : Type} [Fintype ι] {p n : ℕ} [Fact p.Prime]
    {lam κ B : ℝ} {P : Packet G' p}
    {x y : ι → G'} {z : I → Fin n → ι → G'}
    {R : Matrix ι ι (ZMod p)} {S : I → Fin n → Matrix ι ι (ZMod p)}
    (h : Leaks P x y R (Real.exp (-lam * B)))
    (k : ∀ i j, Leaks P y (z i j) (S i j) (Real.exp (-κ * B))) :
    HasSplit lam κ B (fun i j => discrepancy (P.F ∘ x) (P.F ∘ z i j) (S i j * R)) := by
  intro j
  let δ := discrepancy (P.F ∘ x) (P.F ∘ y) R
  let δ' (i : I) := discrepancy (P.F ∘ y) (P.F ∘ z i j) (S i j)
  let L (i : I) := S i j ⊗ₖ (1 : Matrix P.V P.V (ZMod p))
  refine ⟨(fun i => L i * δ),
    (fun i => δ' i * (R ⊗ₖ (1 : Matrix P.B P.B (ZMod p)))),
    fun i => discrepancy_mul _ (P.F ∘ y) _ _ _, ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    change LowRank _ (vcat L * δ)
    exact LowRank.mul_left h _
  · intro i
    rw [Fintype.card_prod, Nat.cast_mul, ← mul_assoc]
    exact LowRank.mul_right (k i j) _

variable {d s q : ℕ} [NeZero d] [NeZero s] {K : Type} [Field K] {σ : Scale}
    {H : Fin σ.N → ℝ} {y : Fin σ.N → Fin σ.n → 𝓞 K} {P : Families d s}

/-- Splitting the discrepancy at all sufficiently large primes.
Use first-slot reduction for transport entries and full reduction for masks. -/
theorem Network.split (net : Network σ H y P q) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime] (red : 𝓞 K →+* W p s (ZMod p)),
      HasSplit σ.lam σ.kappa σ.B
        (fun i j => discrepancy
          ((P p).F ∘ (fun x => Unitriangular.map red (net.start (net.minus x))))
          ((P p).F ∘ (fun x => Unitriangular.map red (net.hub (net.plus x) * central d (y i j))))
          ((net.leg i j * net.via).map (W.base.comp red))) := by
  filter_upwards [net.via_good.eventually_leaks, eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (net.leg_good i j).eventually_leaks] with p hv hl
  intro inst red
  have h := hv red
  have k := fun i j => hl i j red
  simp only [Matrix.map_mul]
  exact split_of_leaks h k

end TruthMines.Core.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
