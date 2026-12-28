module

public import TruthMines.Results.PowerMoment.Generated
public import TruthMines.Core.NumberTheory.SurfaceSieve.ShearedJacobian

/-! # Finite configurations and the simultaneous rational Jacobian inequality -/

@[expose] public section

open Finset Filter Real TruthMines.Core.NumberTheory.Vojta.Geometry
  TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.SurfaceSieve Module KaehlerDifferential
  TruthMines.Core.NumberTheory.Transcendence.Fields
  TruthMines.Core.NumberTheory.Vojta.Unbounded
open scoped Classical
noncomputable section
namespace PowerMoment

variable {ℓ K j m d : ℕ} {β : Type}

structure Packet (ℓ K j : ℕ) (β : Type) (m : ℕ) where
  group : Cluster ℓ K j
  b : β → ℕ
  x : Fin m → Triple
  a : Triple
  w : Fin m → J → ℚ
  base : ∀ t, 0 < b t ∧ b t ≤ group.X^K
  mem : ∀ i, x i ∈ group.pts
  anchor : a ∈ group.pts

namespace Packet

variable (P : Packet ℓ K j β m)

def fn (d : ℕ) (c : Chart m) : Idx β m d → ℚ :=
  chartFn d (fun i => (P.b i : ℚ)) (fun i k => (P.x i k : ℚ))
    (fun k => (P.a k : ℚ)) c

def Correct (d : ℕ) : Prop :=
  (∀ i k, P.w i k ≠ 0) ∧
  ((d = 1 ∧ ∀ i, P.w i 0 = 1 ∧ ∑ k, P.w i k * (P.x i k : ℚ)^(ℓ - 1) = 0) ∨
    (d = 2 ∧ ∀ i k, P.w i k = (P.x i k : ℚ)^(ℓ - 1) / (P.x i 2 : ℚ)^(ℓ - 1)))

lemma rep (i) : Rep ℓ (P.group.X^K) (P.group.X^j) P.group.n (P.x i) :=
  P.group.rep _ (P.mem i)

variable [Fintype β]

def value (d : ℕ) (c : Chart m) := jacVal (P.fn d c) P.w c

def gain (d : ℕ) (v : Place ℚ) (c : Chart m) :=
  v.weight * (Real.log (v.abv (P.value d c)) - ArithmeticJacobian.penalty v (P.fn d c))

def Bound (d : ℕ) : Prop :=
  ∀ c : Place ℚ → Chart m, (∑ᶠ v, P.gain d v (c v)) ≤ Real.log P.group.X

structure Good (d : ℕ) : Prop where
  many : K*(Fintype.card β + 1)+3 ≤ m
  weights : P.Correct d
  avail : ∀ c i, P.fn d c i ≠ 0
  upper : P.Bound d

end Packet

variable {E : Type} [Field E] [CharZero E]
  {b : β → E} {x : Fin m → J → E} {a : J → E}

structure Represents (s : System ℓ d b x a) (P : ℕ → Packet ℓ K j β m) (φ : E →+* L) : Prop where
  base : ∀ t, up Ulim (fun i => ((P i).b t : ℚ)) = φ (b t)
  pts : ∀ i k, up Ulim (fun u => ((P u).x i k : ℚ)) = φ (x i k)
  refPt : ∀ k, up Ulim (fun u => ((P u).a k : ℚ)) = φ (a k)
  w : ∀ i k, up Ulim (fun u => (P u).w i k) = φ (s.w i k)

end PowerMoment
