# AllRationalCmBsdRegulator

Multi-place period–`π`–BSD-regulator algebraic independence and J. H. Silverman's canonical-height and BSD-regulator transcendence across all 13 Baker–Heegner–Stark rational CM `j`-invariants over arbitrary algebraic number fields `K`.

## Main Theorems

Exported in `Statement.lean` and proved in `Solution.lean`:

1. **`Claim.rationalCmPeriodPiRegulatorAlgebraicIndependence` / `rationalCmPeriodPiRegulatorAlgebraicIndependence`**:
   For every rational elliptic curve `W : WeierstrassCurve ℚ` (`[W.IsElliptic]`) with `W.j ∈ rationalCmJFinset`, every algebraic number field `K` (`[Field K] [NumberField K]`), every `K`-rational coordinate change `C : VariableChange K`, and every nonempty `ℤ`-linearly independent `r`-tuple `P : Fin r → (C • (W.baseChange K)).toAffine.Point` (`0 < r`), the real invariant-differential period `(realGaugeMeasure (W.map (algebraMap ℚ ℝ)) Set.univ).toReal` (matching the real Néron period when `W` is a global minimal model over `ℚ`), `Real.pi`, and the multi-place subgroup Néron–Tate BSD regulator `numberFieldBsdRegulator (C • (W.baseChange K)) P` are algebraically independent over `ℚ`.

2. **`Claim.rationalCmCanonicalHeightAndRegulatorTranscendence` / `rationalCmCanonicalHeightAndRegulatorTranscendence`**:
   For every algebraic number field `K` (`[Field K] [NumberField K]`) and every elliptic curve `E : WeierstrassCurve K` (`[E.IsElliptic]`) with `∃ j₀ ∈ rationalCmJFinset, E.j = algebraMap ℚ K j₀` (including arbitrary `K`-twists that do not descend to `ℚ`):
   - `numberFieldNeronTateHeight E P` is transcendental over `ℚ` for every non-torsion point `P : E.toAffine.Point` (`¬ IsOfFinAddOrder P`);
   - the subgroup Néron–Tate BSD regulator `numberFieldBsdRegulator E P` is transcendental over `ℚ` for every nonempty `ℤ`-linearly independent tuple `P : Fin r → E.toAffine.Point` (`0 < r`);
   - the full Mordell–Weil BSD regulator `mordellWeilRegulator E` is transcendental over `ℚ` whenever `0 < Module.finrank ℤ E.toAffine.Point`.

## Mathematical Advance and Scope

- **7 additional imaginary quadratic CM fields (`Aut_{K̄}(E) = {±1}`)**: Settles all 7 imaginary quadratic CM fields `ℚ(√Δ)` (`Δ ∈ {-7, -8, -11, -19, -43, -67, -163}`, comprising 8 non-`ℚ`-isogenous `Aut_{K̄}(E) = {±1}` rational CM classes including the non-fundamental order `Δ = -28` `ℚ`-isogenous to `Δ = -7`) over arbitrary number fields `K`, where every curve has potentially good reduction everywhere (`j ∈ ℤ`) and admits no extra `VariableChange` curve automorphism (`Aut_{K̄}(E) = {±1}`). Together with `j ∈ {0, 1728}` (`TruthMines/Results/CmNumberFieldBsdRegulator`) and the 3 non-fundamental orders `Δ ∈ {-12, -16, -27}` (`ℚ`-isogenous to `{0, 1728}`), this completes all 11 `Aut_{K̄}(E) = {±1}` invariants (`nonAutRationalCmJFinset`) and all 13 Baker–Heegner–Stark rational CM `j`-invariants (`rationalCmJFinset`; cf. `TruthMines/Results/UniversalBsdRegulatorAndPeriods` for `K = ℚ` and `TruthMines/Results/NumberFieldBsdRegulatorAndPeriods` for `j ∈ ℚ \ ℤ`).
- **Transcendence engine dependency**: As in `TruthMines/Results/UniversalBsdRegulatorAndPeriods`, `TruthMines/Results/NumberFieldBsdRegulatorAndPeriods`, and `TruthMines/Results/CmNumberFieldBsdRegulator`, the final 1-motive period-matrix transcendence step invokes `TruthMines.Core.NumberTheory.Transcendence.Drive.Closure.LoopD.DQual.assembled`.

## Module Structure

- `Statement.lean`: Formal definitions of `nonAutRationalCmJFinset`, `rationalCmJFinset`, `Claim.rationalCmPeriodPiRegulatorAlgebraicIndependence`, and `Claim.rationalCmCanonicalHeightAndRegulatorTranscendence`.
- `HeegnerKernelCertificates.lean`, `HeegnerKernelCert67.lean`, `HeegnerKernelCert163.lean`: Certified odd-prime-degree cyclic kernel polynomials and `q_norm`-torsion orbit certificates across all 11 invariants in `nonAutRationalCmJFinset`.
- `VeluCmEndomorphism.lean`: Algebraic Kohel–Vélu rational-function identities, using the shared [odd-order Vélu coordinate calculus](../../Core/NumberTheory/EllipticArithmetic/OddVeluCoordinates.lean), turning each certified cyclic kernel into a short-Weierstrass CM endomorphism of trace `t_tr` and odd prime norm `q_norm`.
- `VeluAnalyticIdentification.lean`: Complex Weierstrass second-order ODE uniqueness identifying the Kohel–Vélu endomorphism analytically with `z ↦ α z` on `ℂ / Λ`, additive-homomorphism and quadratic-equation transport (`φ² - t_tr φ + q_norm = 0`), and quadratic-twist conjugation onto arbitrary rational integral models over a Galois closure `L ⊇ K`.
- `CmOrbitBasisAndBashmakovSah.lean`: General-norm `(t_tr, q_norm)` Galois-orbit `ℤ[φ]`-free basis extraction and inert-prime (`(Δ / ℓ) = -1`) non-split Cartan Bashmakov–Sah Kummer–Heisenberg isolation.
- `Solution.lean`: Multi-embedding Hermitian outer-product polarization proof of both exported theorems, plus a `private` machine-checked non-vacuity witness on `y² = x³ - 140 x + 784` (`j = -3375 ∈ nonAutRationalCmJFinset`, `Δ = -7`, `Aut_{K̄}(E) = {±1}`) over `ℚ(∛2)`.
