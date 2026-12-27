module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Compact

/-! # The largest obstruction to strict conditional contact on a Kerr–de Sitter shell

Use the azimuthal cover in the chart (r, x, y, τ), where x = cos θ, y = φ − ωτ
and the Killing coordinates φ, τ absorb the common factor Ξ. T = ∂τ in this chart.
The axis is omitted. The parameters also allow Kerr–Newman–de Sitter.
See Petersen–Vasy (arXiv:2306.09213), §2, for the Hamiltonian and the special
choices of T corotating at a radius between the horizons.
-/
@[expose] public noncomputable section

open Set Filter Topology
namespace TruthMines.Results.KerrDeSitterContact

structure Model where
  a : ℝ
  m : ℝ
  charge : ℝ
  ℓ : ℝ
  ω : ℝ
  b : ℝ
  c : ℝ

abbrev Event := ℝ × ℝ × ℝ × ℝ
abbrev Momentum := ℝ × ℝ × ℝ

namespace Model

variable (k : Model)

def D (r : ℝ) := (r^2 + k.a^2) * (1 - k.ℓ*r^2) - 2*k.m*r + k.charge^2
def J (x : ℝ) := (1 - x^2) * (1 + k.ℓ*k.a^2*x^2)
def U (r : ℝ) := k.a - k.ω * (r^2 + k.a^2)
def W (x : ℝ) := 1 - k.a*k.ω*(1 - x^2)
def R (r : ℝ) := k.U r ^ 2 / k.D r
def B (r x : ℝ) := k.J x * k.R r - k.W x ^ 2

/-- Two simple positive horizons. Here ℓ = Λ / 3. -/
structure Shell : Prop where
  cosmological : 0 < k.ℓ
  left : 0 < k.b
  order : k.b < k.c
  inner : k.D k.b = 0
  outer : k.D k.c = 0
  simpleInner : deriv k.D k.b ≠ 0
  simpleOuter : deriv k.D k.c ≠ 0
  positive : ∀ r ∈ Ioo k.b k.c, 0 < k.D r

def domain : Set Event := {q | q.1 ∈ Ioo k.b k.c ∧ q.2.1 ∈ Ioo (-1) 1}

/-- The norm g(T,T). -/
def norm (r x : ℝ) :=
  (k.J x * k.U r ^ 2 - k.D r * k.W x ^ 2) / (r^2 + k.a^2*x^2)

/-- The inverse-metric Hamiltonian multiplied by Σ, restricted to p(T) = 0.
The three remaining momenta are conjugate to r, x and y. -/
def H (r x : ℝ) (p : Momentum) :=
  (k.D r * p.1^2 + k.J x * p.2.1^2 - k.B r x / k.J x * p.2.2^2) / 2

/-- Cyclic velocities. The last entry uses the derivative in p(T) before restriction. -/
def cyclic (r x L : ℝ) : ℝ × ℝ :=
  (-k.B r x / k.J x * L,
   (k.a * (1 - x^2) * k.W x / k.J x - (r^2 + k.a^2) * k.U r / k.D r) * L)

/-- Hamilton's equations through second order in the base. Both cyclic momenta
are conserved. A positive rescaling of the symbol preserves the sign test at
null tangencies. -/
def jet (q : Event) (p : Momentum) (s : ℝ) : Event :=
  let r := q.1
  let x := q.2.1
  let v := k.D r * p.1
  let u := k.J x * p.2.1
  let ar := deriv k.D r * v * p.1 - k.D r * deriv (fun z => k.H z x p) r
  let ax := deriv k.J x * u * p.2.1 - k.J x * deriv (fun z => k.H r z p) x
  let ac := deriv (fun t => k.cyclic (r + t*v) (x + t*u) p.2.2) 0
  (r + s*v + s^2/2*ar, x + s*u + s^2/2*ax,
    q.2.2 + s • k.cyclic r x p.2.2 + (s^2/2) • ac)

/-- A regular inner support from the complement, strictly T-pseudoconvex.
The support may depend on both Killing coordinates. -/
def contact (S : Set Event) (q : Event) : Prop :=
  ∃ F : Event → ℝ, ContDiffAt ℝ 2 F q ∧ fderiv ℝ F q ≠ 0 ∧ F q = 0 ∧
    (∀ᶠ z in 𝓝 q, z ∈ S → 0 ≤ F z) ∧
    ∀ p : Momentum, p ≠ 0 → k.H q.1 q.2.1 p = 0 →
      deriv (F ∘ k.jet q p) 0 = 0 → deriv (deriv (F ∘ k.jet q p)) 0 < 0

/-- Only the radial projection has to be compact. No regularity or
invariance of the set is required. -/
def blocked (S : Set Event) : Prop :=
  S.Nonempty ∧ S ⊆ k.domain ∧ IsCompact (Prod.fst '' S) ∧ ∀ q ∈ S, ¬ k.contact S q

def wall (r : ℝ) : Set Event :=
  {q ∈ k.domain | q.1 = r ∧ 0 ≤ k.norm r q.2.1}

end Model

/-- Either there is a sphere timelike for T and no obstruction, or there is a
single radius whose non-timelike part is itself blocked and contains every
blocked set. In particular a stationary trapping obstruction has no thickness. -/
def Claim.classification : Prop :=
  ∀ k : Model, k.Shell →
    ((∃ r ∈ Ioo k.b k.c, ∀ x ∈ Ioo (-1) 1, k.norm r x < 0) ∧
      ∀ S, ¬ k.blocked S) ∨
    (∃ r ∈ Ioo k.b k.c, k.blocked (k.wall r) ∧ ∀ S, k.blocked S → S ⊆ k.wall r)

end TruthMines.Results.KerrDeSitterContact
