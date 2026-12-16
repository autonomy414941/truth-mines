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
  6. `Ok18Ring.lean`: certified 18-element integral basis of `𝒪_{K18}`, 19-digit multiplication table `mtOk18` (`max |mtOk18| = 2742948036069834781 < 2^62`), `evalOk18_ok18Mul`, `algHom_evalOk18`, and uniformizer valuation evaluation `evalOk18Val`.
  7. `Tower4896.lean`: explicit tower `K18 ⊂ E144 ⊂ L2448 ⊂ M4896` of degree 4896 over `ℚ`, with `h8` certified irreducible at `p₃ = 59` and `X^2 - γ` certified irreducible over `L2448` at `p₄ = 19421`.
  8. `TowerPolyRing.lean`: simple-root uniqueness (`eq_of_eval_eq_zero_of_φ_eq`, `eq_of_sq_eq_of_φ_eq`) and 4-level `UniformizerValuation` chain at totally split prime `p₅ = 171713` with `(a18, β, b, y) ≡ (16407, 28137, 17867, 42829)`.
  9. `Kronecker3D.lean`: 1D/2D/3D binary-tree Kronecker polynomial packing, `strideHom`, `toZPoly_flatStride`, `toZPoly2D_unflatStride_eq`, and `unpackPrunedNat_evalBaseNat`.
- [Lean] Benchmarked strict `Nat.casesOn`-forced `𝒪_{K18}` Kronecker multiplication in MetaM `rfl`:
  - `ok18Kron1DFast` = `2.03s`, `e144Mul` = `2.97s` (with precomputed transposed `18×18` multiplication matrices `mC0T..mC6T`).
  - `ok18Kron2DFast` = `12.63s` (with `unpackSubAcc` and `splitHeadsTailsGo`).
- [computation] Verified Dedekind relative-different single-denominator witnesses (`D_L = deriv(g17)(a18, b) * deriv(h8)(β)`) in `𝒪_{K18}[β, b]` (denominator 1 on `𝒪_{K18}`):
  - `L1` (`AutTau.lean`): `tau(b)^2, tau(b)^3, tau(b)^4` and Paterson-Stockmeyer accumulators `H3, H2, H1` all lie in `D_L⁻¹ · 𝒪_{K18}[β, b]` (213–318 digit coordinates), reducing `L1` from 20 chained 1,800-digit 2D multiplications to 7 independent 2-multiplication checkpoint lemmas (`A * B = C * D_L`).
  - `L2` & `L3` (`AutSigmaBeta.lean`, `AutSigma.lean`): `sigma(beta)^2 .. sigma(beta)^8` all lie in `D_L⁻¹ · 𝒪_{K18}[β, b]` (half-sparse 68/136 nonzero entries, 217–284 digit coordinates), reducing `L2` to 4 independent 2-multiplication checkpoints + 1 linear identity, and `L3` to 3 checkpoints + `t_mu^2` identity.

## Dead Ends & Ruled-Out Paths
- [Lean] Using `Nat.log2` in MetaM `whnf`: `Nat.log2` lacks a native `reduceNat` hook in MetaM `whnf` and unfolds accessibility recursion on 1600-bit integers; binary bit-search `findHalfBits` using `<` and `<<<` avoids `Nat.log2` with a 4-line bound proof (`if bnd < 1 <<< cand then cand else bnd`).
- [Lean] Calling `ok18Kron1D` 28 times inside `redH8` on 2D slices unfolds `mtOk18` 28 times per multiplication; single-pass `ok18Kron2DFast` (`12.6s`, 1 `mtOk18` contraction) or precomputed transposed `18×18` matrices (`0` `mtOk18` unfoldings at runtime) avoids repeated table unfolding.

## Next Concrete Steps
1. Compile and verify `Ok18Poly.lean` (`ok18Kron1DFast`, `ok18Kron2DFast`, `e144Mul`, `l2448Mul`, `l2448MulKb`, and soundness proofs via `unpackPrunedNat_evalBaseNat` and `strideHom 15`) and `AutDelta.lean` (`E1`, `E2`, `autDelta`).
2. Compile and verify `AutSigmaBeta.lean` (`L2`), `AutTau.lean` (`L1`), and `AutSigma.lean` (`L3`) using the exported Dedekind single-denominator checkpoints (`C_tb2..C_tb4, C_H3..C_H1, C_sb2..C_sb8`).
3. Compile and verify `SteinbergVerify.lean` (7 Steinberg relations + `(autDelta ^ 8) yM ≠ yM` mod `171713` via `val171713_M4896.φ`) and root module `TruthMines/InverseGaloisOverQ.lean`, run all Ready verification gates, and open the Ready PR.
