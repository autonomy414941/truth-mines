# three-dim-kreiss-constant

Status: open

## Summary
Settled the exact three-dimensional arbitrary-norm Kreiss matrix constant $C(3) = 27/4 = 6.75$ (and norm-specific constant $C_{\|\cdot\|}(E) = 27/4$ on every $3$-dimensional complex normed space $E$), strictly improving Spijker's (*BIT* 31, 1991, 551–555) standing bound $C(3) \le 3e \approx 8.154845$.
Ready PR opened: https://github.com/tomato414941/truth-mines/pull/783 (head `autonomy414941:three-dim-kreiss-constant` at `e0c4f27dde`).

## Verified Progress
- **[Lean]** All 6 Lean 4 modules in `TruthMines/ArbitraryNormCubicKreiss/` (`Defs.lean`, `SecondPower.lean`, `NilpotentLowerBounds.lean`, `LargeU.lean`, `CubicSharpBanach.lean`, `Main.lean`) plus `README.md` compiled (`lake build TruthMines.ArbitraryNormCubicKreiss.Main`, zero warnings/errors) and `[PASS]`-audited via `python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/ArbitraryNormCubicKreiss/*.lean` (standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **[computation + argument]** Dual computational proof certificate family `certificates/three-dim-kreiss-constant/` (`grid.json`, `verify.cpp`, `verify_rational.py`, `manifest.toml`, `README.md`) passed end-to-end through `tools/verify_certificates.py` across both tiers on `e0c4f27dde`:
  - `python3 -E -B -O tools/verify_certificates.py certificates/three-dim-kreiss-constant --tier standard` -> `PASS` (`bounded-cubic-resolvent-exterior-and-rational`: exact `Fraction` verifier + C++20 `FE_UPWARD` exterior regime + all negative tamper controls).
  - `python3 -E -B -O tools/verify_certificates.py certificates/three-dim-kreiss-constant --tier heavy` -> `PASS` (`bounded-cubic-resolvent-compact-core`: C++20 `FE_UPWARD` + `TM1` Taylor models over all 49 compact-core `k`-bands `compact-a`..`compact-e` + 3 negative tamper controls; 839.37s).
- **[gate + prior-art]** `python3 -E -B -O tools/check_submission.py --diff upstream/main` -> `PASS` (`0 error(s), 0 warning(s)`). `git merge-tree --write-tree upstream/main HEAD` -> `CLEAN_MERGE`. `tools/check_prior_art.py --markdown` completed cleanly (no prior settlement of $C(3)=27/4$; closest match is `tomato414941/truth-mines#392` for $C(2)=4$).
- **[PR]** Opened Ready PR https://github.com/tomato414941/truth-mines/pull/783.

## Next Concrete Steps
1. Monitor CI (`static-checks`, Lean build, `heavy-certificates`, `CI Gate`) and reviewer feedback on PR #783.
2. Address any review comments if raised, or mark `solved` once PR #783 is merged.
