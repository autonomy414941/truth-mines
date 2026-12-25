module

public import TruthMines.Results.SelfDualConverseSharpness.Statement.AdmissiblePairs

/-!
# Refutation of Adrian–Stevens Conjecture 1.4 (= Conjecture 3.10) and Exact Twist-Level Sharpness

Formal statements of:
1. `Claim.adrian_stevens_conjecture_3_10_refuted_and_sharp`: Unconditional refutation of
   Adrian–Stevens Conjecture 1.4 (= Conjecture 3.10) and exact twist-level `N - 1` sharpness (with
   level-`N` separation) for self-dual tame supercuspidal admissible pairs of `GL_{2N}(F)` for
   every odd `N ≥ 3`, every characteristic-`0` local field `F / ℚ_[p]` with `p > N`, and both
   parities (`orthogonal` and `symplectic`).
2. `Claim.adrian_stevens_counterexample_Qp5_GL6`: Hypothesis-free non-vacuity witness at
   `p = 5`, `F = ℚ_5`, `N = 3` (`GL_6(ℚ_5)`).
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SelfDualConverseSharpness

open TruthMines.Core.NumberTheory.Arith.Local
open IntermediateField

namespace Claim

/-- **Unconditional refutation of Adrian–Stevens Conjecture 1.4 (= Conjecture 3.10)** and exact
twist-level `N - 1` sharpness (with level-`N` separation) for self-dual tame supercuspidal
admissible pairs of `GL_{2N}(F)` of every odd half-rank `N ≥ 3`, every characteristic-`0` local
field `F / ℚ_[p]` with `p > N`, and both parities (`orthogonal` and `symplectic`). -/
def adrian_stevens_conjecture_3_10_refuted_and_sharp : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {N : ℕ}, 3 ≤ N → Odd N → N < p →
    ∀ (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F]
      {ψF : AddChar F ℂ}, IsLevelOneChar F ψF →
    ∀ (par : SelfDualParity),
      ∃ P₁ P₂ : AdmissiblePair F (2 * N),
        P₁.E = P₂.E ∧
        ramIdxRel P₁.hFE = N ∧
        resDegRel P₁.hFE = 2 ∧
        (∃ β : P₁.Eˣ, RepresentsAtIntDepth P₁.E (traceAddChar P₁.hFE ψF) P₁.χ 1 β) ∧
        (∃ β : P₂.Eˣ, RepresentsAtIntDepth P₂.E (traceAddChar P₂.hFE ψF) P₂.χ 1 β) ∧
        P₁.IsSelfDualOfParity par ∧
        P₂.IsSelfDualOfParity par ∧
        ¬ IsConjugatePair P₁ P₂ ∧
        (∀ u : Fˣ,
          P₁.χ.toHom (Units.map (IntermediateField.inclusion P₁.hFE).toRingHom.toMonoidHom u) =
            P₂.χ.toHom (Units.map (IntermediateField.inclusion P₂.hFE).toRingHom.toMonoidHom u)) ∧
        (∀ (K : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] K] (hFK : F ≤ K),
          1 ≤ (let _ := inclusionAlgebra hFK; Module.finrank F K) →
          (let _ := inclusionAlgebra hFK; Module.finrank F K) ≤ N - 1 →
          ∀ (η : SmoothChar K) (s : ℂ),
            twistedGammaFactor P₁.hFE P₁.χ hFK η ψF s =
              twistedGammaFactor P₂.hFE P₂.χ hFK η ψF s) ∧
        (∃ Q : AdmissiblePair F N,
          ramIdxRel Q.hFE = N ∧
          resDegRel Q.hFE = 1 ∧
          (∃ α : Q.Eˣ, RepresentsAtIntDepth Q.E (traceAddChar Q.hFE ψF) Q.χ 1 α) ∧
          ∀ s : ℂ,
            twistedGammaFactor P₁.hFE P₁.χ Q.hFE Q.χ ψF s ≠
              twistedGammaFactor P₂.hFE P₂.χ Q.hFE Q.χ ψF s)

/-- Hypothesis-free non-vacuity witness at `p = 5`, `F = ℚ_5`, `N = 3` (`GL_6(ℚ_5)`): for both
orthogonal and symplectic parity, there exist a level-one additive character `ψ_F` on `ℚ_5` and
non-conjugate self-dual degree-`6` Howe admissible pairs over `ℚ_5` that are `γ`-equivalent up to
twist level `2` (`= N - 1`) and separated at twist level `3` (`= N`). -/
def adrian_stevens_counterexample_Qp5_GL6 : Prop :=
  ∀ par : SelfDualParity,
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    let F : IntermediateField ℚ_[5] (Qpbar 5) := ⊥
    ∃ (ψF : AddChar F ℂ), IsLevelOneChar F ψF ∧
      ∃ P₁ P₂ : AdmissiblePair F 6,
        P₁.IsSelfDualOfParity par ∧
        P₂.IsSelfDualOfParity par ∧
        ¬ IsConjugatePair P₁ P₂ ∧
        (∀ (K : IntermediateField ℚ_[5] (Qpbar 5)) [FiniteDimensional ℚ_[5] K] (hFK : F ≤ K),
          1 ≤ (let _ := inclusionAlgebra hFK; Module.finrank F K) →
          (let _ := inclusionAlgebra hFK; Module.finrank F K) ≤ 2 →
          ∀ (η : SmoothChar K) (s : ℂ),
            twistedGammaFactor P₁.hFE P₁.χ hFK η ψF s =
              twistedGammaFactor P₂.hFE P₂.χ hFK η ψF s) ∧
        (∃ Q : AdmissiblePair F 3,
          ∀ s : ℂ,
            twistedGammaFactor P₁.hFE P₁.χ Q.hFE Q.χ ψF s ≠
              twistedGammaFactor P₂.hFE P₂.χ Q.hFE Q.χ ψF s)

end Claim

end TruthMines.Results.SelfDualConverseSharpness
