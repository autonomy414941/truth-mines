# Inverse Galois Problem over Q — SL_2(F_17)

Status: open

## Target
Construct an explicit degree-4896 Galois extension M / Q and formalize unconditionally in Lean 4 (v4.35.0, Mathlib v4.35.0) that `IsGalois ℚ M` and `Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`.

## Verified Progress
- [Lean] Compiled and backed up `SL2F17.lean` (405 lines) and `SteinbergPresentation.lean` (749 lines) on branch `inverse-galois-over-q` (`d798f8386b`, 0 errors, 0 warnings, 0 sorry, 0 native_decide, standard axioms only): proved `Fintype.card SL2F17 = 4896` via 2-cell Bruhat bijection, central-involution injectivity (`ρ (-1) ≠ 1 → Function.Injective ρ`), Galois isomorphism criterion `isGalois_and_aut_mulEquiv_sl2f17`, and the 3-generator 7-relation Steinberg homomorphism constructor `SL2F17Generators.mkHom : SL2F17 ->* G` with `mkHom (-1) = δ ^ 8`.
- [computation] Extracted and `nfcertify`-verified a totally real degree-18 `PSL_2(F_17)` polynomial `f_18(x)` over Q from genus-2 Humbert `Y_-(17)` at `(2/5, -66/229)` (`polsturm = 18`) with zero local and global `SL_2(F_17)` lifting obstructions across all 10 ramified primes (`2, 11, 17, 19, 53, 421, 433, 10391, 72949, 134023342983857`).
- [computation] Split the certified maximal order `Lambda_max` of the 256-dimensional central simple algebra over `k_4 = Q(sqrt(17), sqrt(-3))`: isolated a rank-7 zero divisor (`matrank = 224 = 7 * 32`) and extracted an exact primitive rank-1 idempotent `e` (`e^2 = e`, `Tr(u^a * e) = [4, 0, 14, 0]`, `max|coords_e| = 32626841263571565`) generating a minimal right ideal of dimension 32 over `k_4`.
- [computation] Extracted and certified an exact totally real Kummer generator `gamma` in `O_{E_144}` (166-digit integer coordinates on the saturated `O_{E_144}` basis, strictly positive at all 144 real embeddings) via two-step division-free Hilbert-90 / norm descent `k_4 -> Q(sqrt(17)) -> Q`, together with an exact integral Albert `C_8 -> C_16` cyclic-lift witness `tilde_delta_sigma = gamma * delta_sigma` in `O_{E_144}` satisfying `tilde_delta_sigma^2 = gamma * sigma(gamma)` in `O_{E_144}` and `N_{E_144 / K_18}(delta_sigma) = -1` across all 18 fibers.

## Remaining Steps
- Reduce square factors of `gamma` in `E_144^* / (E_144^*)^2`, verify mod-`p` Frobenius quadratic non-residue splitting at `L_2448`-split primes, and extract minimal-height polynomial representations of the 4-step field tower `Q -> K_18 -> K_306 -> L_2448 -> M_4896` and the 3 Steinberg automorphism generators `(tau, sigma, delta)`.
- Formalize and compile the degree-4896 field tower, modular irreducibility proofs, 7 Steinberg automorphism relations, and final `IsGalois ℚ M` + `SL_2(F_17)` isomorphism theorem in Lean 4.
