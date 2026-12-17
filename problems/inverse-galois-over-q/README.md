# Inverse Galois Problem over Q — SL_2(F_17)

Status: solved

## Result Summary
- [Lean] Unconditionally formalized the realization of the finite quasisimple group `SL_2(F_17)` (order `4896`) as a Galois group over `Q` in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`), submitted as Ready PR #776 on branch `inverse-galois-over-q`:
  - `TruthMines.InverseGaloisOverQ.m4896_isGalois : IsGalois ℚ M4896`
  - `TruthMines.InverseGaloisOverQ.m4896_galoisGroup_mulEquiv_sl2f17 : Nonempty ((M4896 ≃ₐ[ℚ] M4896) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`
  - `TruthMines.InverseGaloisOverQ.exists_galois_extension_rat_sl2f17 : ∃ (M : Type) (_ : Field M) (_ : Algebra ℚ M) (_ : FiniteDimensional ℚ M), IsGalois ℚ M ∧ Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))` (stated purely in standard Mathlib types).

## Literature & Significance
- [argument] While `PSL_2(F_l)` is realized over `Q` for all primes `l >= 5` (Zywina, Duke Math. J. 2015), `SL_2(F_l)` was previously realized over `Q` only for `l in {2, 3, 5, 7, 11, 13, 19}` (Sonn 1980, Mestre 1990/1994, Plans 2007, Klueners 2000, and Karabiyik `arXiv:2609.03946v1`, September 2026 for `l = 13, 19`). Both Klueners (`l = 11`) and Karabiyik (`l = 13, 19`) rely on Boege's trace-form criterion (`l === 3, 5 (mod 8)`), whereas for `l === +-1 (mod 8)` the pullback of the Schur double cover of `A_{l+1}` to `PSL_2(F_l)` splits as `{+-I} x PSL_2(F_l)` (`arXiv:2609.03946v1`, Section 2.1). Thus `l = 17` (`17 === 1 (mod 8)`, order `4896`) was the smallest prime for which `SL_2(F_l)` over `Q` remained open.

## Proof & Verification Summary
- [Lean] Constructed an explicit four-step field tower `Q < K_18 < E_144 < L_2448 < M_4896` (`18 * 8 * 17 * 2 = 4896`) with kernel-checked Rabin/modular irreducibility certificates at primes `p = 13, 5, 59, 19421`, three explicit `Q`-automorphisms `(autTau, autSigma, autDelta)` certified via `decide +kernel` over proved 2D Kronecker substitution (`L2448Fast`) and zero-CPS three-stage bit-packed modular reduction (`L2448Packed`), a purely algebraic 7-relation Steinberg-Bruhat group homomorphism and central-involution injectivity proof (`SteinbergPresentation`, `SL2F17`), and split-prime `p_5 = 171713` valuation-subring uniqueness (`UniformizerValuation`, `SteinbergVerify`).
- [Lean] All 28 Lean modules compiled cleanly (`0` `sorry`, `0` `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) and passed compiled axiom audit, static submission checks, and external prior-art verification. All heavy certificate modules form a strict linear import chain with peak single-process RSS `12.23 GiB` and total cold build + verification time `~80 min`.
