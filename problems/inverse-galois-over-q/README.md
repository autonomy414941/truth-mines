# Inverse Galois Problem over Q — SL_2(F_17)

Status: open

## Target
Construct an explicit degree-4896 Galois extension M / Q and formalize unconditionally in Lean 4 (v4.35.0, Mathlib v4.35.0) that `IsGalois ℚ M` and `Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`.

## Verified Progress
- [Lean] Compiled and backed up `SL2F17.lean` (405 lines) and `SteinbergPresentation.lean` (749 lines) on branch `inverse-galois-over-q` (`d798f8386b`, 0 errors, 0 warnings, 0 sorry, 0 native_decide, standard axioms only): proved `Fintype.card SL2F17 = 4896` via 2-cell Bruhat bijection, central-involution injectivity (`ρ (-1) ≠ 1 → Function.Injective ρ`), Galois isomorphism criterion `isGalois_and_aut_mulEquiv_sl2f17`, and the 3-generator 7-relation Steinberg homomorphism constructor `SL2F17Generators.mkHom : SL2F17 ->* G` with `mkHom (-1) = δ ^ 8`.
- [computation] Extracted and `nfcertify`-verified a totally real degree-18 `PSL_2(F_17)` polynomial `f_18(x)` over Q from genus-2 Humbert `Y_-(17)` at `(2/5, -66/229)` (`polsturm = 18`) with zero local and global `SL_2(F_17)` lifting obstructions across all 10 ramified primes (`2, 11, 17, 19, 53, 421, 433, 10391, 72949, 134023342983857`).
- [computation] Constructed the explicit degree-8 integral odd Weil representation `W_8 : SL_2(F_17) -> GL_8(O_{k_4})` over the PID `k_4 = Q(sqrt(17), sqrt(-3))` (`u^4 - 7 u^2 + 25`, class number 1, discriminant 2601), saturated the integer basis of `O_{E_144}`, built the `256 x 256 x 256` integer multiplication table of the central simple algebra, and computed a certified maximal order `Lambda_max` reduced to exact unimodular `Herm_8(O_{k_4})` covolume (`log10(det G_128) = 105.4675 = log10(17^8 * 2601^28)`).
- [computation] Certified the `Q(sqrt(17))`-regulator alignment `lr0 = -0.0245005633544501` across four independent reduced lattice columns (`|N| = 19, 149, 2474, 3434`), isolated an exact unimodular unit (`|N| = 1`), and proved right-sided Hermitian scaling `Phi(W_j) = T_j H_1` via exact cancellation `denom(W_7 * W_2^{-1}) = 19`.
- [computation] Controlled synthetic `Herm_8(O_{k_4})` ground-truth benchmark confirmed that congruence Sinkhorn whitening stalls once LLL isotropizes the basis (`min ||V||^2 = 130.5`), placing rank-1 idempotent norms in `[26.7, 80.1]` (explaining why searches capped at `R^2 <= 24.0` returned empty) while rank-7 zero divisors populate `[30, 145]`.
- [argument] Theorem 7 and Lemma 8 of Ivanyos-Ronyai-Schicho (`arXiv:1106.6191`) guarantee that any vector in the unimodular Hermitian slice with squared norm `< 32` is automatically a zero divisor, and that any `SL_8(C)`-normalized embedding of `Lambda_max` contains a rank-1 element with all matrix entries bounded in magnitude by `b = (2/pi) * sqrt(51) = 4.5469`.

## Remaining Steps
- Run deeper BKZ reduction and Schnorr random-sampling / pruned enumeration across `[25, 155]` with hardware-double mod-2 determinant screening (plus reducible characteristic polynomial checks) to extract an explicit zero divisor in `Lambda_max`.
- Split `Lambda_max` to a rank-1 idempotent `e`, descend and square-reduce the Kummer generator `gamma` in `E_144^*` with certified `C_8`-norm `-1`, and compile the remaining Lean 4 degree-4896 field-tower and 7-relation automorphism modules.
