# Inverse Galois Problem over Q — SL_2(F_17)

Status: open

## Target
Construct an explicit degree-4896 Galois extension M / Q and formalize unconditionally in Lean 4 (v4.35.0, Mathlib v4.35.0) that `IsGalois ℚ M` and `Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`.

## Verified Progress
- [Lean] Compiled, axiom-verified, and backed up 9 modules on branch `inverse-galois-over-q` (`02bac0349b`, 0 sorry, 0 native_decide, standard axioms `[propext, Classical.choice, Quot.sound]` only):
  1. `SL2F17.lean`: cardinality 4896, central-involution injectivity (`injective_of_map_neg_one_ne_one`), and Galois group isomorphism criterion (`isGalois_and_aut_mulEquiv_sl2f17`).
  2. `SteinbergPresentation.lean`: 3-generator 7-relation Steinberg group homomorphism constructor `mkHom : SL2F17 →* G` with `mkHom_neg_one : P.mkHom (-1) = P.δ ^ 8`.
  3. `ModPIrreducibility.lean`: computable list-polynomial arithmetic, Rabin prime-power irreducibility criterion over `ZMod p`, and coprime-degree irreducibility preservation.
  4. `UniformizerValuation.lean`: discrete uniformizer-`p` valuation subrings across simple mod-`p` roots in `AdjoinRoot` towers, Gauss monic descent, two-prime degree-18 irreducibility, and Euler quadratic non-residue irreducibility.
  5. `BasePolyF18.lean`: irreducibility of `f18` over `ℚ` (`K18`), degree-17 quotient `g17` over `K18[Y]`, degree-8 coprime irreducibility lift, and swap identity `eval_map_g17_swap_eq_zero`.
  6. `Ok18Ring.lean`: certified 18-element integral basis of `𝒪_{K18}`, 19-digit multiplication table `mtOk18`, `evalOk18_ok18Mul`, `algHom_evalOk18`, and uniformizer valuation evaluation `evalOk18Val`.
  7. `Tower4896.lean`: full field tower `ℚ ⊂ K18 ⊂ E144 ⊂ L2448 ⊂ M4896` with `Module.finrank ℚ M4896 = 4896`, irreducibility of `h8` (via `p = 59`), `g17E`, and `X^2 - C γ` over `E144` and `L2448` (via `p = 19421`).
  8. `TowerPolyRing.lean`: simple-root uniqueness `eq_of_eval_eq_zero_of_φ_eq` and `eq_of_sq_eq_of_φ_eq`, plus the 4-level valuation tower `val171713_{K18,E144,L2448,M4896}` at totally split prime `p = 171713`.
  9. `Kronecker3D.lean`: certified 1D/3D Kronecker substitution (`kroneckerMul1D`, `kroneckerMul3D`) via `ℤ[X]` strided ring homomorphisms and modular reduction `rlMul3D` in `L2448`.
- [computation] Extracted and cross-checked all 5 exact `𝒪_{K18}` polynomial certificates for the 3 Steinberg automorphisms (`autDelta` via `E1` and `E2` in `E144`; `autTau` via `L1`, `sigmaL2448` via `L2`, and `autSigma` via `L3` in `L2448`) and verified all 7 Steinberg relations plus `(autDelta ^ 8)(y) = -y ≠ y` modulo the totally split prime `171713`.
- [Lean] Profiled Lean 4.35 elaborator vs. C++ kernel reduction on chained `𝒪_{K18}` multiplications (`type checking 0.16ms` vs. `elaboration 28.6s`): MetaM `isDefEq` unfolds chained `let` bindings without sharing and hits `maxHeartbeats`, whereas either (a) explicit quotient-and-intermediate `𝒪_{K18}` witness definitions checked step-by-step (as proven in `Ok18Ring.lean` in `< 4s`) or (b) single-step polynomial division identity `LHS = Q_h * h8` / `LHS = Q_h * h8 + Q_g * g17` reduces each identity to 1–2 flat homomorphic `ok18Kron` multiplications with zero chaining and zero 908-digit `dZk18` divisions.

## Remaining Steps
- Certify `E1`, `E2`, `L1`, `L2`, `L3` via flat single-step quotient witnesses over `𝒪_{K18}` (`ok18Kron1D` / `ok18Kron2D`, zero `let`-chaining, zero `dZk18` divisions) and compile/verify `AutDelta.lean`, `AutTau.lean`, `AutSigmaBeta.lean`, and `AutSigma.lean`.
- Formalize `SteinbergVerify.lean` (tracking `(a18M, betaM, bM, yM)` via `val171713_M4896.φ` and proving the 7 Steinberg relations + central involution non-triviality) and root module `TruthMines/InverseGaloisOverQ.lean`.
- Pass all Ready submission, axiom, compilation, and prior-art verification gates and open the Ready PR.
