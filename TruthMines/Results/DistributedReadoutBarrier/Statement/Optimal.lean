module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Precise

/-!
# Extremal matrices for a sign change

There are n+2 propagation steps. The endpoints have coordinates a,b
and the n+1 interior coordinates are y 0 through y n. The mass is a
strictly positive diagonal change of metric. In this metric the common
path has radius A and the changed coupling has radius B. The two edge
weights are A*x and G, with G on each interior edge.
-/

@[expose] public section

open scoped Matrix Fin.NatCast
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section



namespace Corner

open Real

structure Balanced (n : ℕ) (A B x θ φ ψ G : ℝ) : Prop where
  Apos : 0 < A
  Bpos : 0 < B
  xpos : 0 < x
  xlt : x < 1
  theta : 0 < θ ∧ θ < π
  phi : 0 < φ ∧ φ < π
  psi : 0 < ψ ∧ ψ < π
  total : n*θ + 2*φ + ψ = π
  outer : 1-cos φ = x*(1-cos θ)
  closing : B*(1-cos ψ) = A*(1-x^2)*(1-cos θ)
  current : B*sin ψ = A*x*sin φ
  inner : G*sin θ = A*x*sin φ

def sums (n : ℕ) (y : ℕ → ℝ) := ∑ i ∈ range n, ((y i)^2 + (y (i+1))^2)

def mass (n : ℕ) (A x G a b : ℝ) (y : ℕ → ℝ) : ℝ :=
  a^2 + b^2 + x^2*(y 0 ^ 2 + y n ^ 2) + (G/A)*sums n y

def hops (n : ℕ) (A x G a b : ℝ) (y : ℕ → ℝ) : ℝ :=
  2*A*x*(a*y 0 + y n*b) + 2*G*∑ i ∈ range n, y i * y (i+1)

def pathCost (n : ℕ) (A x G a b : ℝ) (y : ℕ → ℝ) : ℝ :=
  A*x*((a-y 0)^2 + (y n-b)^2) + G*∑ i ∈ range n, (y (i+1)-y i)^2

def yes (n : ℕ) (A B x G a b : ℝ) (y : ℕ → ℝ) :=
  pathCost n A x G a b y + B*(a-b)^2

def no (n : ℕ) (A B x G a b : ℝ) (y : ℕ → ℝ) :=
  pathCost n A x G a b y + B*(a+b)^2

def realizes (n : ℕ) (A B x θ G : ℝ) : Prop :=
  (∀ (a b : ℝ) (y : ℕ → ℝ),
    let m := mass n A x G a b y
    (m = 0 ↔ a = 0 ∧ b = 0 ∧ ∀ i ≤ n, y i = 0) ∧
    |hops n A x G a b y| ≤ A*m ∧ |2*B*a*b| ≤ B*m ∧
    0 ≤ yes n A B x G a b y ∧ A*(1-Real.cos θ)*m ≤ no n A B x G a b y) ∧
  (∃ (a b : ℝ) (y : ℕ → ℝ),
    0 < mass n A x G a b y ∧ yes n A B x G a b y = 0) ∧
  (∃ (a b : ℝ) (y : ℕ → ℝ),
    0 < mass n A x G a b y ∧
    no n A B x G a b y = A*(1-Real.cos θ)*mass n A x G a b y)

def normalized (n : ℕ) (A B x G : ℝ) : Prop :=
  ∀ (a b : ℝ) (y : ℕ → ℝ),
    let m := mass n A x G a b y
    let c := A*m - hops n A x G a b y
    let k := A*(1-x)*m
    0 ≤ c ∧ c ≤ 2*A*m ∧
    c ≤ yes n A B x G a b y + k ∧ yes n A B x G a b y + k ≤ c + 2*B*m ∧
    c ≤ no n A B x G a b y + k ∧ no n A B x G a b y + k ≤ c + 2*B*m

end Corner

def Claim.optimal_corner : Prop :=
  ∀ n : ℕ, ∀ A B x θ φ ψ G : ℝ, Corner.Balanced n A B x θ φ ψ G →
    Corner.angles (n+2) A B x θ φ ψ ∧ Corner.realizes n A B x θ G ∧
    (A*(1-x^2) ≤ 2*B*x → Corner.normalized n A B x G)

end
end TruthMines.Results.DistributedReadoutBarrier
