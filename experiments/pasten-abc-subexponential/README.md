# Audit and explicit forms of Pasten's subexponential abc bound

For coprime positive integers `a < b` with `a + b = c` let `R = rad(abc)`. On 1 December 2026
H. Pasten posted arXiv:2612.02284v1, which states `log log c ≪ log R / log log R`. The
best bound published before it is that of Stewart and Yu, `log c ≪_ε R^{1/3+ε}`, as the
paper itself says. This folder audits the proof and then makes the argument explicit.

## Results

**The audit (`audit.md`).** The proof is correct after seven local repairs, given the
bound for the product of valuations that it cites from Pasten's paper on Shimura curves.
We found no gap beyond those repairs. Three of them matter for the logic: Lemma 3.1 is
stated for `t > 0` and applied with `t ≥ 0`; `Q ≥ 2` is not said; and the sentence on the
convex combination before the height bound is false as written and has a one-line fix.
The proof uses no statement from Zhang's preprint and no linear form in logarithms.

**Explicit forms (`statement.md`, proofs in `proof.md`).**

- *Theorem 1* is the paper's Section 5 as one inequality with free parameters and
  explicit constants. It replaces the Erdős–Turán inequality and the prime number theorem
  by two elementary lemmas that are proved in `proof.md`.
- *Theorem 2 and Corollary 3* drop the Shimura curve input. For every triple with
  `log log R ≥ 47`,

  ```
  log log c ≤ (2 log log log R + 26) (log R)/(log log R).
  ```

  This is weaker than Pasten's theorem by the factor `log log log R`. It needs nothing
  beyond the two lemmas of the paper that we audited and elementary arguments, and every
  constant is explicit.
- *Theorem 4 and Corollary 5* keep the Shimura curve input and give a value for the
  constant of Pasten's theorem:

  ```
  limsup (log log c)(log log R)/(log R) ≤ 22 log 2 · limsup min{log rad(b), log rad(c)}/log R ≤ 11 log 2 < 7.63.
  ```

  The paper states no value. Our reading of the main terms of its argument with its own
  parameters gives `280`; that number is not proved here.

**No better denominator.** We did not improve `log log R`. `proof.md`, Section 9 shows
where the bookkeeping loses it (a factor `2^m` from Hadamard's inequality against a gain
`1/m`) and names three open points. It is not a proof that the method stops there.

## How new is this

- The audit and the explicit constants are new as far as `prior-work.md` and
  `literature-notes.md` show: the search found no audit and no explicit version.
- Corollary 3 has the shape of two earlier bounds: one of Pasten under the side condition
  `a ≤ c^{1−η}`, and one of Stewart and Yu with an extra factor equal to the least of the
  largest prime factors of `a, b, c`; see `literature-notes.md`. Corollary 3 has neither. An expert
  reader of the paper can see that the Shimura curve input only counts large exponents,
  so the qualitative statement is close to the surface of the paper. What we add is the
  proof with constants.
- Everything here follows Pasten's argument. There is no new method.

## Files

| file | content |
| --- | --- |
| `audit.md` | verdict, dependencies, line-by-line ledger, the seven repairs |
| `statement.md` | the statements, and what is not claimed |
| `proof.md` | proofs of Lemma H, Lemma F, Lemma P, Theorems 1, 2, 4, Corollaries 3, 5 |
| `literature-notes.md` | quotations from the sources that we read |
| `prior-work.md` | unedited report of `tools/check_prior_art.py` |
| `lattice_points.py` | point sets, rows and exact linear algebra shared by the checkers |
| `verify_injectivity.py` | Lemma 2.1 by exact rank for 12 parameter sets; two controls; exact witnesses below the least `K` |
| `verify_height_determinant.py` | the minor of Lemma 3.1 for 6 data sets, one with `t = 0`; three controls |
| `verify_explicit_bounds.py` | the numerical constants of `proof.md`; four controls |
| `test_verifiers.py` | unit tests |

## Reproduce

Python 3 with the standard library only. Run from this folder.

```
python3 -E -B -O verify_injectivity.py          # about 40 s
python3 -E -B -O verify_height_determinant.py   # about 1 s
python3 -E -B -O verify_explicit_bounds.py      # about 5 s
python3 -B -m unittest test_verifiers           # 24 tests
```

Each verifier prints one line per check and ends with `RESULT: PASS`, exit code 0.
`verify_injectivity.py --large` adds two parameter sets with `(m, q) = (3, 3)` and takes
about 40 s more.

What the programs prove and what they only test:

- `verify_injectivity.py` proves Lemma 2.1 for the listed `(m, q, v)`: full rank modulo
  a prime implies full rank over the rationals. Where it says that the map is not
  injective, it produces an exact rational polynomial that vanishes on `V`. It says
  nothing about other parameters.
- `verify_height_determinant.py` confirms, on six data sets with `m = 2`, the three
  facts that the proof of Lemma 3.1 uses, in exact integer arithmetic. It does not test
  the final inequality of the lemma, which is trivially true on data this small. The
  general statement rests on the proof.
- `verify_explicit_bounds.py` recomputes constants on samples: eleven primes `q` and
  `m ≤ 12` for the row counts, and `m = 47, …, 600` for Corollary 3 (a sampling cutoff;
  the formula leaves the floating point range at `m = 660`). The proofs in `proof.md`
  cover all parameters. The arcs lemma is tested on five explicit sets: the second
  moments exactly, the set of bad multipliers against a closed formula where one is
  known, and the count, which is far from sharp. The table for Theorem 4 is an
  illustration of leading terms at six sample values.

## Review

The mathematics was read by models of other vendors, each in a folder that held only the
files named. Model names and efforts are the settings of the command line tools, or the
model's own report where marked.

| what | reader | given | outcome |
| --- | --- | --- | --- |
| the paper | GPT-6.2 Sol, reasoning effort high | the paper's TeX | "proved after the listed repairs" |
| the paper | Gemini 4 Neon, self-reported effort XHigh | the paper's TeX | "proved after listed repairs" |
| `proof.md`, first version | GPT-6.2 Sol, reasoning effort high | the paper's TeX and `proof.md` | Lemmas H, F, P, Theorems 1, 2, 4 and Corollary 3: no error. One gap: with a fixed rounding factor the limit constant of Corollary 5 was `22 (8192/8191) log 2`, not `22 log 2`; repaired by the parameter `D_0`. One wrong sentence in Section 9 (the constant for a fixed short interval of primes) and wording slips; all corrected |
| `proof.md`, first version | Gemini 4 Neon, self-reported effort XHigh | the same two files, inline | the same verdicts and the same gap in Corollary 5, with the same repair. In addition: Corollary 5 must say `a < b`, because its bound is not symmetric; corrected |
| `proof.md`, revised with `D_0` | GPT-6.2 Sol, reasoning effort high | the paper's TeX and `proof.md` | Lemmas H, F, P, Theorems 1, 2, 4 and Corollaries 3, 5: no error. Findings only in the commentary of Sections 8 and 9: a wrong denominator in one sentence, `280` presented without its lower order terms, and missing qualifications; corrected. The referees did not have the programs |
| the whole folder at an earlier commit | GPT-6.2 Sol, reasoning effort high | all files of this folder and the paper's TeX | No error in the stated inequalities of Theorems 1, 2, 4 and Corollaries 3, 5. Sixteen findings elsewhere, all acted on: two errors in the audit ledger (a slip wrongly attributed to the abstract; the finiteness step at line 281 was missing), one wrong sentence in Section 9, and checks in the programs that could not fail or used floating point where exactness was claimed |

The referee reports themselves are not part of this folder. The corrections made after
the last read were not read again by another model.

No human has checked this folder.
