module
public import TruthMines.Results.VacuumCharacteristicRigidity.Statement.Spin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise null equations from the frame curvature -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Results.VacuumSimilarityRigidity
namespace TruthMines.Results.VacuumCharacteristicRigidity

namespace Spin
variable (s : Spin ℝ) (d : Fin 4 → Spin ℝ)

/-- Coefficient t of R(Eᵢ,Eⱼ)Eₖ in a moving frame. -/
def component (i j k t : Fin 4) : ℝ :=
  (d i).Γ 0 j k t - (d j).Γ 0 i k t +
  ∑ b, (s.Γ 1 j k b * s.Γ 1 i b t - s.Γ 1 i k b * s.Γ 1 j b t -
    (s.Γ 1 i j b - s.Γ 1 j i b) * s.Γ 1 b k t)

def contraction (i j : Fin 4) : ℝ := ∑ b, s.component d b i j b

/-- Either of the two null contributions can be recovered from the
other by pair exchange on angular slots. -/
def screenRic (b i j : Fin 4) : ℝ :=
  s.component d b i j b + s.component d b j i b +
    s.component d 2 i j 2 + s.component d 3 i j 3

def trSource (σ : ℝ) : ℝ :=
  -2*s.gauss d + 2*s.torsionSq + 2*σ*(s.t₁₁ d + s.t₂₂ d)

def diagSource (σ : ℝ) : ℝ := s.p^2 - s.q^2 + σ*(s.t₁₁ d - s.t₂₂ d)

def mixSource (σ : ℝ) : ℝ := 2*s.p*s.q + σ*(s.t₁₂ d + s.t₂₁ d)

def lapseSource : ℝ := 2*s.gauss d - 6*s.torsionSq

theorem ray : s.contraction d 0 0 = - (d 0).a - s.square := by
  simp [contraction, component, Γ, Fin.sum_univ_four, square]
  ring

theorem trace_out : s.screenRic d 0 2 2 + s.screenRic d 0 3 3 =
    (d 0).l + s.a*s.l - s.trSource d 1 := by
  simp [screenRic, component, Γ, Fin.sum_univ_four, trSource, gauss, torsionSq, t₁₁, t₂₂]
  ring

theorem trace_inn : s.screenRic d 1 2 2 + s.screenRic d 1 3 3 =
    (d 1).a + (1+s.κ+s.l)*s.a - s.trSource d (-1) := by
  simp [screenRic, component, Γ, Fin.sum_univ_four, trSource, gauss, torsionSq, t₁₁, t₂₂]
  ring

theorem diag_out : (s.screenRic d 0 2 2 - s.screenRic d 0 3 3)/2 =
    (d 0).h - 2*s.w₀*s.k + (s.a*s.h + s.l*s.x)/2 - s.diagSource d 1 := by
  simp [screenRic, component, Γ, Fin.sum_univ_four, diagSource, t₁₁, t₂₂]
  ring

theorem diag_inn : (s.screenRic d 1 2 2 - s.screenRic d 1 3 3)/2 =
    (d 1).x - 2*s.w₁*s.y + (1+s.κ)*s.x + (s.a*s.h + s.l*s.x)/2 -
      s.diagSource d (-1) := by
  simp [screenRic, component, Γ, Fin.sum_univ_four, diagSource, t₁₁, t₂₂]
  ring

theorem mix_out : s.screenRic d 0 2 3 =
    (d 0).k + 2*s.w₀*s.h + (s.a*s.k + s.l*s.y)/2 - s.mixSource d 1 := by
  simp [screenRic, component, Γ, Fin.sum_univ_four, mixSource, t₁₂, t₂₁]
  ring

theorem mix_inn : s.screenRic d 1 2 3 =
    (d 1).y + 2*s.w₁*s.x + (1+s.κ)*s.y + (s.a*s.k + s.l*s.y)/2 -
      s.mixSource d (-1) := by
  simp [screenRic, component, Γ, Fin.sum_univ_four, mixSource, t₁₂, t₂₁]
  ring

theorem lapse : s.contraction d 0 1 + ((d 0).l + s.a*s.l - s.trSource d 1) =
    -(d 0).κ + s.a*s.l/2 - 2*(s.h*s.x+s.k*s.y) + s.lapseSource d := by
  simp [contraction, component, Γ, Fin.sum_univ_four, trSource, lapseSource, torsionSq,
    t₁₁, t₂₂]
  ring

end Spin

end TruthMines.Results.VacuumCharacteristicRigidity
