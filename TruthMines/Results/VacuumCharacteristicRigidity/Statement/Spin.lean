module
public import TruthMines.Results.VacuumSimilarityRigidity.Statement

/-! # The connection of a scaled affine null frame -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity

/-- Frame order U = rR, V = rL, r e₁, r e₂. In a screen orthonormal
frame the optical matrices rχ_R and rχ_L are
  [ a/2 + x, y       ]     [ l/2 + h, k       ]
  [ y,       a/2 - x ] and [ k,       l/2 - h ].
The other coefficients are the scaled nonaffinity κ, torsion (p,q),
screen derivatives (f,g) of F and four rotation coefficients.
The letters p,q in this record are components of a one-form. -/
structure Spin (α : Type*) where
  a : α
  x : α
  y : α
  l : α
  h : α
  k : α
  κ : α
  p : α
  q : α
  f : α
  g : α
  w₀ : α
  w₁ : α
  w₂ : α
  w₃ : α

namespace Spin

def map {α β : Type*} (s : Spin α) (F : α → β) : Spin β :=
  ⟨F s.a, F s.x, F s.y, F s.l, F s.h, F s.k, F s.κ, F s.p, F s.q,
    F s.f, F s.g, F s.w₀, F s.w₁, F s.w₂, F s.w₃⟩

def every {α : Type*} (s : Spin α) (P : α → Prop) : Prop :=
  P s.a ∧ P s.x ∧ P s.y ∧ P s.l ∧ P s.h ∧ P s.k ∧ P s.κ ∧ P s.p ∧ P s.q ∧
  P s.f ∧ P s.g ∧ P s.w₀ ∧ P s.w₁ ∧ P s.w₂ ∧ P s.w₃

/-- The full frame expansion Γᵇᵢⱼ (index order i,j,b) for D_{Eᵢ} Eⱼ.
Use z = 1 for the connection. The terms -z along V account for
V(log r) = -1. The table is linear, so its differential has z = 0. -/
def Γ (s : Spin ℝ) (z : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, 0], ![0, 0, 2*s.p, 2*s.q],
       ![s.p, 0, 0, s.w₀], ![s.q, 0, -s.w₀, 0]],
    ![![-s.κ-z, 0, -2*s.p, -2*s.q], ![0, s.κ-z, -2*s.f, -2*s.g],
       ![-s.f, -s.p, -z, s.w₁], ![-s.g, -s.q, -s.w₁, -z]],
    ![![s.p, 0, s.a/2+s.x, s.y], ![0, -s.p, s.l/2+s.h, s.k],
       ![(s.l/2+s.h)/2, (s.a/2+s.x)/2, 0, s.w₂], ![s.k/2, s.y/2, -s.w₂, 0]],
    ![![s.q, 0, s.y, s.a/2-s.x], ![0, -s.q, s.k, s.l/2-s.h],
       ![s.k/2, s.y/2, 0, s.w₃], ![(s.l/2-s.h)/2, (s.a/2-s.x)/2, -s.w₃, 0]]]

/-- Squared Frobenius norms of the exterior optical matrix and of
the trace-free interior one, in units of the radius. -/
def square (s : Spin ℝ) : ℝ := s.a^2/2 + 2*(s.x^2+s.y^2)
def shear (s : Spin ℝ) : ℝ := 2*(s.h^2+s.k^2)

def torsionSq (s : Spin ℝ) : ℝ := s.p^2+s.q^2

/-- r² times the intrinsic Gaussian curvature of the cuts, in the
oriented frame with ∇_{Eᵢ} e₁ = wᵢ e₂ on the screen. -/
def gauss (s : Spin ℝ) (d : Fin 4 → Spin ℝ) : ℝ :=
  (d 3).w₂ - (d 2).w₃ - s.w₂^2 - s.w₃^2

/-- r² times the entries of the angular covariant derivative of torsion. -/
def t₁₁ (s : Spin ℝ) (d : Fin 4 → Spin ℝ) : ℝ := (d 2).p - s.w₂*s.q
def t₁₂ (s : Spin ℝ) (d : Fin 4 → Spin ℝ) : ℝ := (d 2).q + s.w₂*s.p
def t₂₁ (s : Spin ℝ) (d : Fin 4 → Spin ℝ) : ℝ := (d 3).p - s.w₃*s.q
def t₂₂ (s : Spin ℝ) (d : Fin 4 → Spin ℝ) : ℝ := (d 3).q + s.w₃*s.p

end Spin

end TruthMines.Results.VacuumCharacteristicRigidity
