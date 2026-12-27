module

public import TruthMines.Results.RingSpinMoments.Statement.Spin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A pure spinor functional on each chiral block. -/
@[expose] public noncomputable section
open Complex Matrix
namespace TruthMines.Results.RingSpinMoments


namespace Kelvin


def sign (τ : Bool) : ℂ := if τ then 1 else -1

lemma sign_sq (τ : Bool) : sign τ ^ 2 = 1 := by cases τ <;> simp [sign]

def project (τ : Bool) (a b : ℂ) : Mat →ₗ[ℂ] ℂ where
  toFun M := a ^ 2 * M (sndSpin τ) (fstSpin τ) -
    b ^ 2 * M (fstSpin τ) (sndSpin τ) +
    a*b*(M (sndSpin τ) (sndSpin τ) - M (fstSpin τ) (fstSpin τ))
  map_add' M N := by simp only [Matrix.add_apply]; ring
  map_smul' c M := by simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

lemma ScalarBlocks.project_zero {M : Mat} (h : ScalarBlocks M) (τ : Bool) (a b : ℂ) :
    project τ a b M = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := h τ
  simp [project,h₁,h₂,h₃]

def planeOne (τ : Bool) (a b : ℂ) : Vec := ![a,I*a,-b,sign τ*I*b]

def planeTwo (τ : Bool) (a b : ℂ) : Vec := ![b,-I*b,a,sign τ*I*a]

def alternating (u z : Vec) (j k : Axis) : ℂ := u j*z k-z j*u k

lemma project_bivector (τ : Bool) (a b : ℂ) (j k : Axis) :
    project τ a b (bivector j k) =
      alternating (planeOne τ a b) (planeTwo τ a b) j k := by
  cases τ <;> fin_cases j <;> fin_cases k <;>
    simp [alternating, planeOne, planeTwo, sign, project, fstSpin, sndSpin, bivector,
      gamma, Complex.I_mul_I] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

end Kelvin

end TruthMines.Results.RingSpinMoments
