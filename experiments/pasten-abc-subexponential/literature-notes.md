# Literature notes

Every statement below was read in the named source during this work. Sources that we did
not open are listed at the end.

## The target

H. Pasten, "A bound related to the abc conjecture", arXiv:2612.02284v1, 1 December 2026.
We read the TeX source of the arXiv e-print.

- Theorem 1.1: "As `a, b, c` vary over coprime positive integers with `a + b = c`, we
  have `log log c ≪ log R / log log R`. That is, there is a constant `κ > 0` such that
  for all but finitely many such triples we have `log c ≤ R^{κ/log log R}`."
- On earlier bounds: "the strongest one of these is due to Stewart–Yu:
  `log c ≪_ε R^{1/3+ε}`" and "Recently, Zhang has proposed a proof of a subexponential
  bound: `log c ≪_ε R^ε`".
- On the method: "While the underlying ideas are close to those of [Zhang], our argument
  is not just bookkeeping and, in fact, it departs from Zhang's approach at a technical
  level in several crucial points."
- On the use of AI: "AI was used to study [Zhang], to explore possible directions, and to
  test the author's ideas".

## The cited bound for the product of valuations

H. Pasten, "Shimura curves and the abc conjecture", arXiv:1705.09251v4 (published in
J. Number Theory 254 (2024), 214–335, according to the bibliography of the target). We
read the statement in the arXiv TeX source and no part of its proof.

- "Let `ε > 0`. There is a number `K_ε > 0` depending only on `ε` such that for all
  coprime positive integers `a, b, c` with `a + b = c` we have
  `∏_{p ∣ abc} v_p(abc) < K_ε · rad(abc)^{8/3+ε}`."
- The same theorem in the body gives the stronger `d(abc) < K_ε · rad(abc)^{8/3+ε}` for
  the number of divisors.
- The statement gives no explicit value of `K_ε`.

## Earlier subexponential bounds under side conditions

H. Pasten, "The largest prime factor of n²+1 and improvements on subexponential ABC",
arXiv:2312.03566. We read the introduction.

- It quotes Stewart–Yu as `log c ≤ κ · R^{1/3} (log R)³` with an absolute constant.
- It quotes two earlier bounds of the shape of our Corollary 3. One has a side condition
  and the other an extra factor: if `a ≤ c^{1−η}` then
  `log c ≤ η^{-1} κ_ε exp((1 + ε)(log_3 R / log_2 R) log R)` (Pasten); and with
  `q = min{P(a), P(b), P(c)}`, `P` the largest prime factor,
  `log c ≤ q · exp(κ (log_3 R / log_2 R) log R)` (Stewart–Yu).
- Its Theorem 3 improves both, with the Shimura curve input: if `a ≤ c^{1−η}` then
  `log c ≤ η^{-1} exp(κ sqrt((log R) log_2 R))`, and
  `log c ≤ q · exp(κ sqrt((log R) log_2 R))`.
- It says: "with some bookkeeping one can get explicit values for `κ` … We leave this
  task to the interested reader."

Consequence for this folder: Corollary 3 has the shape of the two quoted earlier bounds,
with no side condition and no factor `q`. When `rad(b)` or `rad(c)` is small, Theorem 4
with `μ` of size `log R` gives a bound of the shape
`log log c ≪ min{log rad(b), log rad(c)} + sqrt(log R · log log R)`. This is weaker than
item (2) of that Theorem 3, because `log P(n) ≤ log rad(n)`. We do not claim it.

## Zhang's preprint

R. Zhang, "A subexponential upper bound for log c in the abc conjecture", 20 November
2026, Zenodo DOI 10.5281/zenodo.24407806, GitHub repository
`ryzfsu/abc-log-bound-subexponential`, Palomar entry `PALOMAR-2026-11-20-000026`. Not on
arXiv. We read the README, the Lean statement file and, in part, the section files of
the TeX source.

- Claim: for every `ε > 0` there is `C_ε` with `log c ≤ C_ε rad(abc)^ε`.
- The repository contains a Lean 4 formalization with main declaration
  `AbcSubexp.subexp`. We did not build it and did not audit it.
- Its proof is a different and longer argument than Pasten's. The target does not use
  any statement from it.

## Prior-art search

`prior-work.md` is the unedited report of `tools/check_prior_art.py` with seven queries.
The tool was first run after a first reading of the target and before anything in this
folder was written, with ten venues. It was run again with the same queries on
6 December 2026 after it gained two venues; the file is the second report. Both reports
find the target, Zhang's preprint and Pasten's earlier papers. Neither finds an audit of
the target or an explicit version of its bound. The search is not exhaustive: the tool
keeps five results per query and venue.

The two index pull requests in the report were opened on 6 December 2026 through the
GitHub API. `zsophiaaa/conjecturehub#221` ("Sweep: 21 unverified claim(s), 2026-12-03")
lists the target among unverified claims, matched on `abc-conjecture`.
`charlie-wang-03/ai4math-radar#188` lists the Palomar registration of Zhang's Lean
theorem and says that the index did not run Lean. Neither contains an audit of the
target or an explicit version of its bound.

## Not opened

- C. L. Stewart and K. Yu, "On the abc conjecture, II", Duke Math. J. 108 (2001). Its
  bound is quoted above from Pasten's two papers.
- P. Erdős and P. Turán, "On a problem in the theory of uniform distribution", 1948. The
  target uses its inequality in Lemma 4.1. `proof.md` avoids it.
- The proof of the cited product bound in Pasten, "Shimura curves and the abc
  conjecture". Only its statement was read.
- Zhang's Lean development was not built or audited.
