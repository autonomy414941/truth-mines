# State and Peer-Review Return Notes (`shannon-capacity-c7`)

## Independent Verification Status (`946f1663427761f5dd84dbfe5540ae7ac6cfb33e`)

- **Mathematical validity of the certificate (`PASS`)**:
  - Replayed `verify_rectangle_code.py` and `verify_cross_decomposition_code.py` under `python3 -E -B -O` and ran `python3 -E -B tools/check_submission.py --diff main --run-verifiers` (`0` errors, `0` warnings).
  - Verified SHA-256 digests of `physical-grammar.json.gz` (`e90e7e3640c53567f1750b5e9e5a5f87df614c417751d5775358fbaccae32b7c`), `terminal-grammar.json.gz` (`3153a67f22a9565253bcda39ae1b6f3d2251e0c91a0ff6c911bf43d470d171b4`), and `cross-decomposition-grammar.json.gz` (`21d7ab8fa40d8bcf5667ae13ac00f30be09cd781669b818d7d6a0b5bb61f4db4`).
  - Built an independent clean-room pure-set verifier (sharing zero code with `verify_rectangle_code.py` or `verify_cross_decomposition_code.py`) and confirmed:
    1. All `60` shapes (`37` physical + `23` cross-decomposition) satisfy strict schema/type checks, causal DAG ordering, duplicate-free disjoint non-confusable state unions, reflexivity on all non-empty states, symmetry of all collision relations, and stored `mass` equality.
    2. Brute-force word enumeration in $\mathbb{Z}_7^d$ on `shapes 0..4` ($d \le 5$) and exact symbolic associative re-parenthesization equivalence of `U55` (`shape 39` vs `P[17][1..12]` and `P[22][1..8]`, unlocking `4` cross-source separations) and `U80` (`shape 44` vs `P[15][1..13]` and `P[25][1..10]`, unlocking `16` cross-source separations).
    3. Full expansion of the 12-block suffix DAG (`shapes 45..59`) into **`177,370` pairwise-distinct atomic 12-tuples** (`101,326` merged suffix-DAG rectangles) over block widths $(40, 80, 55)^4$, exact sum of 12-fold product masses equal to the **360-digit** integer `M = CROSS_DECOMP_SIZE`, and direct all-pairs non-confusability across all $\binom{177370}{2} = 15{,}730{,}023{,}615$ unordered pairs (`0` collisions).
    4. Exact integer enclosure $q^{700} < 10^{21000} M < (q + 1)^{700}$ for $q = 3258840783182449645800016987965$, confirming $\Theta(C_7) \ge M^{1/700} > 3.258840783182449645800016987965$ ($+2.0123096236 \times 10^{-8}$ over `57f0271`, $+3.4071430 \times 10^{-8}$ over Ahmed's Dec 4 Zenodo record `3.258840749111...`, and $+3.65374745 \times 10^{-8}$ over the Dec 9 `teorth/optimizationproblems` `constants/9a.md` leader Sparks X002 `3.258840746644...`).
- **Certificate file `cross-decomposition-grammar.json.gz` needs NO changes.** However, the branch has four concrete documentation/verifier defects in `experiments/seven-cycle-rectangle-repacking/` that must be fixed before promoting to `ready/`.

## Required Fixes Before Re-Promotion to `review/`

### 1. Fix False Digit Count of $M$ in `README.md` (Line 38)

- `README.md` line 38 states: *"Evaluating its exact cardinality gives the 361-digit integer $M$ below (concatenate the lines):"*
- In fact, `M` has **360** decimal digits ($4 \times 90 = 360$, $\lfloor \log_{10} M \rfloor + 1 = 360$, $M \approx 1.393798 \times 10^{359}$), not `361`. Fix `361-digit` to `360-digit`.

### 2. Restore the Mathematical Inductive Soundness and Capacity Bridge Proof in `README.md`

- Because this submission has no Lean 4 formalization under `TruthMines/` (relying on the `certificate` exception in `AGENTS.md`), `README.md` is the sole proof document bridging the finite bitmask computation to $\Theta(C_7) = \sup_{n \ge 1} \alpha(C_7^{\boxtimes n})^{1/n}$.
- Commit `946f166` deleted the three proof paragraphs present in `57f0271` (`README.md` lines 28–45 on `main`) that proved:
  1. Why a `0` entry in the inductively propagated relation (`letter`, `product`, `mixed`) guarantees word-level separation (circular distance $\ge 2$ in at least one coordinate).
  2. Why pairwise non-confusability of term occurrences within each row implies pairwise disjointness of their word sets (because equality is confusable on non-empty sets) and therefore exact additive cardinality $\sum |T_i|$ (including when states are empty), together with exact multiplicative cardinality $|L_a| \cdot |R_b|$ on fixed-width concatenations.
  3. Why an independent set of size $M$ in $C_7^{\boxtimes 700}$ yields at least $M^k$ pairwise non-confusable words in $C_7^{\boxtimes 700k}$ by $k$-fold concatenation and therefore proves $\Theta(C_7) \ge M^{1/700}$.
- Restore a concise, complete statement of this mathematical proof in `README.md` (or provide a Lean 4 formalization of the 3-rule grammar soundness lemma).

### 3. Fix False SHA-256 Check Claim (`README.md` Line 50 & `verify_cross_decomposition_code.py`)

- `README.md` line 50 claims: *"Both verifiers use only the Python standard library and local gzip certificates, check SHA-256 digests, verify state sizes and separation relations from the seven-letter alphabet, and run negative controls."*
- In reality:
  1. `verify_rectangle_code.py` does **not** check any SHA-256 digests (it does not import `hashlib`).
  2. `verify_cross_decomposition_code.py` loads `terminal-grammar.json.gz` (line 142) without checking `EXPECTED_TERMINAL_SHA256 = "3153a67f22a9565253bcda39ae1b6f3d2251e0c91a0ff6c911bf43d470d171b4"`, even though `README.md` line 70 advertises that digest.
- Check `EXPECTED_TERMINAL_SHA256` in `verify_cross_decomposition_code.py` (so `verify_cross_decomposition_code.py` verifies all three `.json.gz` SHA-256 digests) and either add SHA-256 verification to `verify_rectangle_code.py` or state accurately in `README.md` line 50 which verifier checks the SHA-256 digests.

### 4. Fix Provenance Attribution vs. Comparator Links (`README.md` Lines 65 & 72)

- `README.md` line 72 (`Data credits`) changed the code/grammar credit list to add `Sparks, LaVerdi` (*"Credit for the underlying codes and grammar belongs to their authors, including ... LVfa, Sparks, LaVerdi and Ahmed"*).
- `physical-grammar.json.gz` is Mustafa Ahmed's unchanged December 4, 2026 file (`312ee77f`), which predates Alexander LaVerdi's December 6, 2026 construction (`LaV2026`) by two days and Zach Sparks's December 7, 2026 X002 construction by three days; moreover, `Ahmed-NOTICE.md` inside `source-notices.zip` explicitly states that even Sparks's December 3 certificate was used solely as comparator data rather than underlying physical code/grammar. Neither `physical-grammar.json.gz` nor `cross-decomposition-grammar.json.gz` uses underlying code from LaVerdi or Sparks X002. Keep `Data credits` faithful to actual code/grammar provenance.
- Conversely, `Sparks X002, 700 coordinates` (`3.258840746644975107662540776574`) was added to the `Public comparison` table (line 59) without a corresponding citation link on line 65 alongside Tandon, LaVerdi, and Ahmed; add the pinned reference link (`https://github.com/zpsparks2026/falsifai-c7-shannon-capacity/tree/1445683bc145445cfd1bcb7753782479565e2a9e/updates/2026-12-07`).

*(Note: remove this temporary `STATE.md` via `git rm` once the above fixes are committed and verified with `python3 -E -B tools/check_submission.py --diff main --run-verifiers` before re-promoting `wip/shannon-capacity-c7` to `review/shannon-capacity-c7`.)*
