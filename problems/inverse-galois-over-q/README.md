# Inverse Galois Problem over Q — SL_2(F_17)

Status: open

## Target
Construct an explicit degree-4896 Galois extension M / Q and formalize unconditionally in Lean 4 (v4.35.0, Mathlib v4.35.0) that `IsGalois ℚ M` and `Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`, together with the root existential theorem `exists_galois_extension_rat_sl2f17` stated purely in standard Mathlib types.

## Verified Progress
- [Lean] All 27 Lean modules (`SL2F17` through `SteinbergVerify` and root `TruthMines/InverseGaloisOverQ.lean`) are authored and backed up on branch `inverse-galois-over-q` (`dce7a3c72b`, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only), with 20 of 27 modules compiled to `.olean`:
  - 11 base & tower modules (`SL2F17`, `SteinbergPresentation`, `ModPIrreducibility`, `UniformizerValuation`, `BasePolyF18`, `Ok18Ring`, `Tower4896`, `TowerPolyRing`, `Kronecker3D`, `Ok18Poly`, `AutDelta`).
  - `L2448Fast.lean`: 100% single-argument structural-recursion, strict tail-reversed power-of-two bit-shift 1D/2D Kronecker multiplication (`ok18Kron1DShiftMt`, `ok18Kron2DShiftMt`, single-unpack pair difference/sum `ok18Kron2DPairShiftCps`) and fused modular reduction (`l2448RedFused`, `cert2DSubCheckV8`, `cert2DAddCheckV8`, `poly3DEqFast`), compiled and axiom-verified (`9.8s`).
  - 8 Weyl automorphism checkpoint modules compiled to `.olean`: `AutSigmaBeta1` (`460s`, `11.07 GiB` RSS), `AutSigmaBeta2` (`450s`), `AutSigmaBeta` (`568s`, `7.33 GiB` RSS), `AutSigmaPow1` (`489s`), `AutSigmaPow2` (`283s`), `AutSigmaW2` (`858s`), `AutSigmaMid1` (`236s`), `AutSigmaMid2` (`118s`).
- [Lean] Authored and dry-run verified `SteinbergVerify.lean` and root `TruthMines/InverseGaloisOverQ.lean`:
  - CPS-forced pure-`ℕ` mod-`171713` table reduction (`withTablesModS`), 18-step structural inverse witness (`checkedInvP5`), inductive valuation-subring tracking (`TracksNat`), cascading simple-root uniqueness at `(16407, 28137, 17867, 42829)` (`eq_one_of_tracksNat_pt0`), and single combined kernel certificate `cert_allSteinbergMod` (`by decide +kernel`) all succeeded in Lean's kernel for all 7 Steinberg relations and `autDelta ^ 8 ≠ 1`.
  - Fixed the final `eval_f18_a18M` rewrite (`rw [← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]`) so `f18` is never unfolded by `simpa`.

## Dead Ends & Ruled-Out Paths
- [Lean] `wGamSigmaOk18_cert` in `AutSigmaW2.lean` currently evaluates 8 separate 2D Kronecker products (`s0..s7`) inside a single `decide +kernel` declaration, causing `m_whnf_cache` to retain all 8 unreduced 1,800-digit 3D tensors simultaneously (`16.54 GiB` peak RSS, which exceeds the 16 GB RAM budget of standard CI runners). By contrast, `cert_L2` in `AutSigmaBeta.lean` evaluates 4 Kronecker products in one `decide +kernel` call and peaks at `7.33 GiB` RSS.
- [argument] On 4-vCPU 16 GB RAM CI runners, independent heavy `decide +kernel` modules would be scheduled in parallel and sum their peak memory; keeping all heavy `AutSigma*` and `AutTau*` certificate modules in a single strict linear import chain guarantees at most one heavy module compiles at any moment.

## Next Concrete Steps
1. Split `wGamSigmaOk18` in `AutSigmaW2.lean` into two 4-product reduced halves (`wGamLoOk18` for indices `0..3` and `wGamHiOk18` for indices `4..7`, each certified in its own `decide +kernel` lemma or companion module `AutSigmaW2a.lean` at `~8.2 GiB` peak RSS) with `wGamSigmaOk18 = poly3DAdd wGamLoOk18 wGamHiOk18`, keeping every module strictly `<= 12.5 GiB` peak RSS for 16 GB CI.
2. Compile the remaining modules in the linear chain (`AutSigmaW2a`/`AutSigmaW2` rebuild -> `AutSigmaMid1` -> `AutSigmaMid2` -> `AutSigma` -> `AutTau1` -> `AutTau2` -> `AutTau3` -> `AutTau` -> `SteinbergVerify` -> `TruthMines/InverseGaloisOverQ.lean`), monitoring standalone peak RSS of `AutSigma` as well (splitting `cert_L3` if needed).
3. Merge `upstream/main`, run target build, compiled axiom/hygiene verification, submission diff check, and prior-art check, push to `fork`, open the Ready PR, and mark `Status: solved`.
