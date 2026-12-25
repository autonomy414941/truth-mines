module

public import TruthMines.Results.SelfDualConverseSharpness.MiddleSelfDualFamily

/-!
# Refutation of Adrian–Stevens Conjecture 1.4 (= Conjecture 3.10) and Exact Twist-Level Sharpness

Moshe Adrian and Shaun Stevens (*On sharpness in Local Converse Theorems for classical groups and
$G_2$*, *Advances in Mathematics* **502** (2026), Paper No. 111160) proved that for a
non-archimedean local field `F` of characteristic `0` and residual characteristic `p > N` (`N ≥ 2`),
there exist inequivalent self-dual supercuspidal representations of `GL_{2N}(F)` of either parity
that are `γ`-equivalent up to twist level `M - 2 = 2⌊N/2⌋ - 2` (`= N - 3` when `N` is odd;
`Theorem 1.5 = Theorem 3.12`), and formulated:

> **Conjecture 1.4 (= Conjecture 3.10, pp. 5, 21).** *Suppose `p > N` and suppose that `N ≥ 3` is
> odd. Let `π, π'` be self-dual supercuspidal representations of `GL_{2N}(F)` of the same parity
> which are `γ`-equivalent to level `N - 1`. Then `π ≅ π'`.*

Via Moy's tame Langlands-parameter bijection (`[Moy86, Theorem 2.2.2]`, `[AS26, Theorem 2.2]`),
Moy's self-duality and parity criterion (`[Moy84, Theorem 1]`, `[AS26, Proposition 2.11]`), and the
Mackey–Langlands double-coset twisted `γ`-factor decomposition (`[ALST18, Lemmas 2.4–2.5]`,
`[AS26, Lemma 2.6]`), `[AS26]` formulates and reduces `Conjecture 1.4 / 3.10` on the Galois side:
any two self-dual degree-`2N` Howe admissible pairs `(E₁ / F, χ₁)` and `(E₂ / F, χ₂)` of the same
parity whose Mackey–Langlands twisted `γ`-factors agree against all tame admissible twists of degree
`1 ≤ r ≤ N - 1` must be `F`-conjugate. (The formal theorems below are proved directly on these
Galois-side admissible pairs and `twistedGammaFactor`; translating to supercuspidal representations
of `GL_{2N}(F)` uses the external tame LLC dictionary above.)

This module establishes:
1. `adrian_stevens_conjecture_3_10_refuted_and_sharp`: **Conjecture 1.4 (= Conjecture 3.10) is
   false for every odd `N ≥ 3`, every characteristic-`0` non-archimedean local field `F` of
   residual characteristic `p > N`, and both parities (orthogonal and symplectic).** Moreover, the
   counterexample pairs share the same restriction to `Fˣ` (hence equal central and determinant
   characters `ω_{χ₁} = ω_{χ₂}`), have equal twisted `γ`-factors against **all** smooth characters
   of **all** extensions `K / F` of degree `1 ≤ [K : F] ≤ N - 1`, and are separated at twist level
   `r = N` for all `s ∈ ℂ`, proving that the Jacquet–Liu / Chai local converse bound `N` is
   **exact** even within a fixed self-dual parity class.
2. `adrian_stevens_counterexample_Qp5_GL6`: Unconditional, hypothesis-free instantiation at
   `p = 5`, `F = ℚ_5`, `N = 3` (`GL_6(ℚ_5)`), witnessing concrete non-vacuity for both parities.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.SelfDualConverseSharpness

open TruthMines.Core.NumberTheory.Arith.Local
open IntermediateField

/-- **Unconditional refutation of Adrian–Stevens Conjecture 1.4 (= Conjecture 3.10)** and exact
twist-level `N - 1` sharpness (with level-`N` separation) for self-dual tame supercuspidal
admissible pairs of `GL_{2N}(F)` of every odd half-rank `N ≥ 3`, every characteristic-`0` local
field `F / ℚ_[p]` with `p > N`, and both parities (`orthogonal` and `symplectic`). -/
theorem adrian_stevens_conjecture_3_10_refuted_and_sharp_aux
    {p : ℕ} [Fact p.Prime] {N : ℕ} (hN3 : 3 ≤ N) (hNodd : Odd N) (hpN : N < p)
    (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F]
    {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF)
    (par : SelfDualParity) :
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
            twistedGammaFactor P₂.hFE P₂.χ Q.hFE Q.χ ψF s) :=
  exists_middle_self_dual_counterexamples hN3 hNodd hpN F hψF par

/-- Hypothesis-free non-vacuity witness at `p = 5`, `F = ℚ_5`, `N = 3` (`GL_6(ℚ_5)`): for both
orthogonal and symplectic parity, there exist a level-one additive character `ψ_F` on `ℚ_5` and
non-conjugate self-dual degree-`6` Howe admissible pairs over `ℚ_5` that are `γ`-equivalent up to
twist level `2` (`= N - 1`) and separated at twist level `3` (`= N`). -/
theorem adrian_stevens_counterexample_Qp5_GL6_aux (par : SelfDualParity) :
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
              twistedGammaFactor P₂.hFE P₂.χ Q.hFE Q.χ ψF s) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F : IntermediateField ℚ_[5] (Qpbar 5) := ⊥
  obtain ⟨ψF, hψF⟩ := exists_levelOneChar F
  obtain ⟨P₁, P₂, _, _, _, _, _, hsd₁, hsd₂, hnc, _, hγ, ⟨Q, _, _, _, hsep⟩⟩ :=
    adrian_stevens_conjecture_3_10_refuted_and_sharp_aux
      (p := 5) (N := 3) le_rfl ⟨1, rfl⟩ (by omega) F hψF par
  exact ⟨ψF, hψF, P₁, P₂, hsd₁, hsd₂, hnc, hγ, ⟨Q, hsep⟩⟩

end TruthMines.Results.SelfDualConverseSharpness
