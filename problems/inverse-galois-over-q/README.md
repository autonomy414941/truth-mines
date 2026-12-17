# Inverse Galois Problem over Q — SL_2(F_17)

Status: open

## Target
Construct an explicit degree-4896 Galois extension M / Q and formalize unconditionally in Lean 4 (v4.35.0, Mathlib v4.35.0) that `IsGalois ℚ M` and `Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`.

## Verified Progress
- [Lean] Compiled, axiom-verified, and backed up 11 modules on branch `inverse-galois-over-q` (`3aff6cd4e7`, 0 sorry, 0 native_decide, standard axioms `[propext, Classical.choice, Quot.sound]` only):
  1. `SL2F17.lean`: cardinality 4896, central-involution injectivity (`injective_of_map_neg_one_ne_one`), and Galois group isomorphism criterion (`isGalois_and_aut_mulEquiv_sl2f17`).
  2. `SteinbergPresentation.lean`: 3-generator 7-relation Steinberg group homomorphism constructor `mkHom : SL2F17 →* G` with `mkHom_neg_one : P.mkHom (-1) = P.δ ^ 8`.
  3. `ModPIrreducibility.lean`: computable list-polynomial arithmetic, Rabin prime-power irreducibility criterion over `ZMod p`, and coprime-degree irreducibility preservation.
  4. `UniformizerValuation.lean`: discrete uniformizer-`p` valuation subrings across simple mod-`p` roots in `AdjoinRoot` towers, Gauss monic descent, two-prime degree-18 irreducibility, and Euler quadratic non-residue irreducibility.
  5. `BasePolyF18.lean`: irreducibility of `f18` over `ℚ` (`K18`), degree-17 quotient `g17` over `K18[Y]`, degree-8 coprime irreducibility lift, and swap identity `eval_map_g17_swap_eq_zero`.
  6. `Ok18Ring.lean`: certified 18-element integral basis of `𝒪_{K18}`, 19-digit multiplication table `mtOk18`, `evalOk18_ok18Mul`, `algHom_evalOk18`, and uniformizer valuation evaluation `evalOk18Val`.
  7. `Tower4896.lean`: explicit tower `K18 ⊂ E144 ⊂ L2448 ⊂ M4896` of degree 4896 over `ℚ`, with `h8` certified irreducible at `p₃ = 59` and `X^2 - γ` certified irreducible over `L2448` at `p₄ = 19421`.
  8. `TowerPolyRing.lean`: simple-root uniqueness (`eq_of_eval_eq_zero_of_φ_eq`, `eq_of_sq_eq_of_φ_eq`) and 4-level `UniformizerValuation` chain at totally split prime `p₅ = 171713` with `(a18, β, b, y) ≡ (16407, 28137, 17867, 42829)`.
  9. `Kronecker3D.lean`: 1D/2D/3D binary-tree Kronecker polynomial packing, `strideHom`, `toZPoly_flatStride`, `toZPoly2D_unflatStride_eq`, and `unpackPrunedNat_evalBaseNat`.
  10. `Ok18Poly.lean`: strict `Nat.casesOn`-forced 1D/2D `𝒪_{K18}` Kronecker multiplication (`ok18Kron1DFast`, `ok18Kron2DFast`), `e144Red`/`e144Mul`, `l2448Red`, generic ring evaluation (`eval1DOkInRing`, `eval2DOkInRing`, `algHom_evalE144`, `algHom_evalL2448`), and `evalL2448_dlOk18_ne_zero`.
  11. `AutDelta.lean`: diamond-free `AdjoinRoot.lift` (`RingHom` + `ratAlgHomOfRingHom` + `algEquivOfRingHomM`), 4-generator tower extensionality `autM4896_eq_of_generators`, kernel-verified `E1` and `E2` certificates, and torus Steinberg generator `autDelta : M4896 ≃ₐ[ℚ] M4896`.
- [Lean] Verified full degree-2448 `L2448` certificate `test_cert_sb2` via `decide +kernel` using direct `.ofNat`/`.negSucc` constructors and power-of-two bit-shift Kronecker packing/unpacking (`packTreeShift`, `unpackShiftAcc` via `Nat.shiftRight`/`Nat.shiftLeft`, depending only on `[propext]`): unpacking time dropped 73x (`47.7s` to `0.65s`), 2D Kronecker multiplication dropped from `72.1s` to `38.3s` (`3.8 GiB` RSS), and total certificate check dropped from `396.6s` to `196.7s`.
- [computation] Pre-verified all 16 Dedekind single-denominator `L2448` checkpoints (`AutTau`, `AutSigmaBeta`, `AutSigma`, split into a 13-module linear import chain) and mod-`171713` Steinberg relations confirming unique sign choice `(+1, +1, +1)`.

## Dead Ends & Ruled-Out Paths
- [Lean] `AdjoinRoot` `Algebra ℚ` diamond (`DivisionRing.toRatAlgebra` vs `AdjoinRoot.instAlgebra`) prevents `AdjoinRoot.liftAlgHom_of` rewrites across field towers; lifting via `AdjoinRoot.lift` (`CommRing`-only `RingHom`) and promoting via `ratAlgHomOfRingHom` avoids the diamond.
- [Lean] Proving 2,448-entry polynomial certificates with `rfl` runs both `Meta.isDefEq` and kernel `is_def_eq`, whereas `by decide +kernel` runs C++ kernel `reduce_bool` once with standard axioms (`[propext]`).
- [Lean] Within a single kernel `is_def_eq` call, Lean's `m_whnf_cache` retains all intermediate WHNF expressions until the declaration completes: running `236,844` interpreted `dotVec` steps in `redB17` and `e144Red` pins ~10 GiB of 450-digit expression trees (`14.8 GiB` peak RSS), whereas replacing `redB17` and `e144Red` matrix-polynomial products with `ok18Kron1DShift` (or packed bit-shift matrix contraction) avoids per-entry WHNF cache growth and keeps peak RSS comfortably under 6 GiB for 16 GB CI.

## Next Concrete Steps
1. Replace `redB17` and `e144Red` inner loops in `L2448Fast.lean` with packed bit-shift `ok18Kron1DShift 4` polynomial multiplications (eliminating the 236,844 `dotVec` WHNF cache entries so each certificate builds in ~85s and < 6 GiB RSS), and prove equivalence to `ok18Kron2DFast` and `l2448Red` via `Nat.shiftRight_eq_div_pow` and `Nat.mod_def`.
2. Regenerate the 13 linear-chain automorphism modules (`AutSigmaBeta1..AutTau`) with `.ofNat`/`.negSucc` constructors and `by decide +kernel`, build and axiom-verify through `AutTau`, and back up to `fork`.
3. Build and axiom-verify `SteinbergVerify.lean` (mod-`171713` Steinberg relation verification and `aut_eq_of_tracks_eq`) and root `TruthMines/InverseGaloisOverQ.lean` (`exists_galois_extension_rat_sl2f17`), pass all submission and prior-art gates against `upstream/main`, and open the Ready PR.
