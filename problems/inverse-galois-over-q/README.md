# Inverse Galois Problem over Q — SL_2(F_17)

Status: open

## Target
Construct an explicit degree-4896 Galois extension M / Q and formalize unconditionally in Lean 4 (v4.35.0, Mathlib v4.35.0) that `IsGalois ℚ M` and `Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`.

## Verified Progress
- [Lean] Compiled and backed up `SL2F17.lean` (405 lines) and `SteinbergPresentation.lean` (749 lines) on branch `inverse-galois-over-q` (`d798f8386b`, 0 errors, 0 warnings, 0 sorry, 0 native_decide, standard axioms only): proved `Fintype.card SL2F17 = 4896` via 2-cell Bruhat bijection, central-involution injectivity (`ρ (-1) ≠ 1 → Function.Injective ρ`), Galois isomorphism criterion `isGalois_and_aut_mulEquiv_sl2f17`, and the 3-generator 7-relation Steinberg homomorphism constructor `SL2F17Generators.mkHom : SL2F17 ->* G` with `mkHom (-1) = δ ^ 8`.
- [computation] Extracted and `nfcertify`-verified a totally real degree-18 `PSL_2(F_17)` polynomial `f_18(x)` over Q from genus-2 Humbert `Y_-(17)` at `(2/5, -66/229)` (`polsturm = 18`) with zero local and global `SL_2(F_17)` lifting obstructions across all 10 ramified primes (`2, 11, 17, 19, 53, 421, 433, 10391, 72949, 134023342983857`).
- [computation] Split the certified maximal order `Lambda_max` of the 256-dimensional central simple algebra over `k_4 = Q(sqrt(17), sqrt(-3))` via a rank-7 zero divisor (`matrank = 224`) to an exact primitive rank-1 idempotent `e` (`e^2 = e`, `Tr(u^a * e) = [4, 0, 14, 0]`, `max|coords_e| = 32626841263571565`).
- [computation] Extracted and certified an exact totally real Kummer generator `gamma` in `O_{E_144}` (166 digits, strictly positive at all 144 real places) and integral Albert `C_8 -> C_16` cyclic-lift witness `tilde_delta_sigma = gamma * delta_sigma` in `O_{E_144}` satisfying `tilde_delta_sigma^2 = gamma * sigma(gamma)` and `N_{E_144 / K_18}(delta_sigma) = -1` across all 18 fibers.
- [computation] Extracted an explicit even degree-8 relative defining polynomial `h_8(X) = X^8 + c_6 X^6 + c_4 X^4 + c_2 X^2 + c_0` in `O_{K_18}[X]` for `E_144 / K_18` (`sig^4(beta) = -beta`), certified that `N_{E_144 / K_18}(gamma)` has zero auxiliary ramification outside `P_ram U {3}` (its primitive norm in `K_18` is an exact square with `gcd(C_big, e_17) = 1`, enabling factorization-free `mathnfmodid` + `qflllgram` square removal), and verified across 10 `L_2448`-split primes that all 144 mod-`p` Legendre symbols of `gamma` are identical (`-1` across all 144 places at `p = 19421, 104683, 136693, 171713, 214607, 308809`; `+1` across all 144 places at `p = 192737, 305369, 326983, 354163`), independently certifying normal central `SL_2(F_17)` Galois closure over Q and modular irreducibility of `Y^2 - gamma` at `p_4 = 19421`.

## Remaining Steps
- Run factorization-free `mathnfmodid(M_gamma, C_big)` + weighted `qflllgram` to strip the 10675-digit square ideal factor from `gamma` down to minimal Minkowski height in `O_{E_144}`, and extract explicit polynomial expressions for the 3 Steinberg automorphisms `(tau, sigma, delta)` on the tensor-product presentation `M_4896 = Q[a, b, beta, y] / (f_18(a), g_17(a, b), h_8(a, beta), y^2 - gamma(a, beta))`.
- Formalize and compile the degree-4896 field tower, 4 modular irreducibility proofs, 7 Steinberg automorphism relations, and final `IsGalois ℚ M` + `SL_2(F_17)` isomorphism theorem in Lean 4.
