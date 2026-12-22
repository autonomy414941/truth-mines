module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TruthMines.Core.NumberTheory.Automorphic.HeckeConverse.Theorem

/-! # Weil's primitive-twist converse theorem: coefficients and exact target

The modular and cuspidal conclusions are deliberately distinct at composite
level. The extra absolute-convergence condition for cuspidality is Weil's
Satz 2, not a disguised modular transformation law.
-/

@[expose] public section
noncomputable section
open Complex Filter UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Topology Real

namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse

open HeckeConverse

/-- Determinant-one representative of the Fricke involution. This normalization avoids
confusing Mathlib's general GL weight convention with the classical determinant-half weight. -/
def fricke (N : ℕ) [NeZero N] : SL(2, ℝ) :=
  ⟨!![0, -(Real.sqrt N)⁻¹; Real.sqrt N, 0], by
    rw [Matrix.det_fin_two_of]
    have h : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    simp [h.ne']⟩

/-- The primitive Dirichlet twist, with non-unit residue classes set to zero by Mathlib. -/
def twist {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ψ (n : ZMod q) * a n

/-- Standard root factor in the paired primitive-twist functional equation. -/
def twistRoot {N q : ℕ} [NeZero q] (k : ℕ) (χ : DirichletCharacter ℂ N)
    (ψ : DirichletCharacter ℂ q) : ℂ :=
  Complex.I ^ k * χ (q : ZMod N) * ψ (N : ZMod q) * gaussSum ψ ZMod.stdAddChar ^ 2 / q

/-- Analytic input only. There is no transformation at Fricke, no invariance under a
congruence subgroup and no condition on the value at another cusp in these hypotheses. -/
def PairedTwists (M N k : ℕ) (χ : DirichletCharacter ℂ N) (a b : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), q.Coprime (M * N) → ψ.IsPrimitive →
    ∃ L V : ℂ → ℂ, Differentiable ℂ L ∧ Differentiable ℂ V ∧
      BoundedVerticalStrips L ∧ BoundedVerticalStrips V ∧
      (∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
        L s = dirichletCompletion (twist ψ a) s ∧
        V s = dirichletCompletion (twist ψ⁻¹ b) s) ∧
      ∀ s : ℂ, L s = twistRoot k χ ψ * (((N * q ^ 2 : ℕ) : ℂ) ^ ((k : ℂ) / 2 - s)) *
        V ((k : ℂ) - s)

/-- A nebentypus law uses Mathlib's genuine matrix action and reduction modulo the level. -/
def HasNebentypus {N : ℕ} (χ : DirichletCharacter ℂ N) (k : ℤ) (f : ℍ → ℂ) : Prop :=
  ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N →
    f ∣[k] γ = χ (γ 1 1 : ZMod N) • f

/-- Weil's arbitrary-level holomorphic converse, proved in `Theorem.lean`, with the full
family of primitive multiplicative twists coprime to the level and a fixed excluded integer.
The concluding conditional is the additional cuspidality assertion of Satz 2. -/
def WeilPrimitiveTwistConverse : Prop :=
  ∀ (M N k : ℕ) [NeZero N], 0 < M → 0 < k → ∀ χ : DirichletCharacter ℂ N,
    χ (-1) = (-1 : ℂ) ^ k → ∀ a b : ℕ → ℂ, a 0 = 0 → b 0 = 0 →
    PolynomialGrowth a → PolynomialGrowth b → PairedTwists M N k χ a b →
    ∃ f g : ModularForm (Gamma1 N) (k : ℤ),
      (∀ τ : ℍ, HasSum (fourierTerm a τ) (f τ)) ∧
      (∀ τ : ℍ, HasSum (fourierTerm b τ) (g τ)) ∧
      HasNebentypus χ k f ∧ HasNebentypus χ⁻¹ k g ∧
      ((f : ℍ → ℂ) ∣[(k : ℤ)] (fricke N).toGL = (g : ℍ → ℂ)) ∧
      ((∃ δ : ℝ, 0 < δ ∧ LSeriesSummable a ((k : ℂ) - δ)) →
        ∃ F G : CuspForm (Gamma1 N) (k : ℤ),
          (F : ℍ → ℂ) = (f : ℍ → ℂ) ∧ (G : ℍ → ℂ) = (g : ℍ → ℂ))

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
