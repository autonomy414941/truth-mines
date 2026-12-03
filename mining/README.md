# Choose the next investigation

From the repository root, use Python 3.10 or later and a built Lake project.

```sh
lake build
python3 -B -m mining
python3 -B -m unittest discover -s mining
```

The command reads the current Lean environment. Each registered `@[open_question]`
appears with its fully qualified name and one of three outcomes. A theorem of
the named proposition proves it. A theorem of its negation refutes it. An
open question has neither. The same axiom audit serves `#frontier` in Lean and
the Python command. Proofs that depend on `sorry` leave the question open.

## Rank the proposed investigations

Pass `--plan path/to/plan.json` with an `investigations` list. Each entry has a
unique `name`, a `seeks` claim, an estimated `effort` as a positive integer,
and an optional `requires` list of prerequisite claims. Use the exact Lean
names printed by the command. Prefix a claim with `!` to seek or require
its negation. The optional `attempted` list contains investigation names
already tried under the plan's scope.

The ranker uses checked theorems to discharge prerequisites. It favors
investigations that could decide the most open questions, then ones that could
advance the most. Estimated effort and name break ties. An exhausted method
can be recorded as attempted while other methods for the same claim remain
available.

## Check for earlier work

The frontier list shows recorded matches for open questions when
`frontier-map/data/mentions.csv` contains one of their search keys. Each match
points to an external search result. The count uses distinct links, and the
summary lists the locations where they were found.

Before spending substantial effort on a shortlisted question, ask someone who
did not work on its proof to check its original statement and look for results
with the same hypotheses and conclusion. For a registered question, run

```sh
python3 -B -m mining \
  --prior-art TruthMines.AdjacentDivisors.LeastPreimageEightPrimorialQuotient \
  --query A251758 --decl OeisA251758.conjecture --constant 35336848261
```

The checker searches for the selected question's `@[search_keys "..."]`
terms and any additional `--query` terms. `--prior-art` prints the report and
exits with code `2` if any venue reports an error or is skipped.

For a question still being considered for registration, use
`python3 tools/check_prior_art.py --markdown` with the original problem name,
distinctive terms, and any upstream repository. The checker reports its date,
hits, and the status of each search venue. Read matching PR and issue
comments as well as their titles. Use the subject's own catalogs, papers,
and discussion sites to check what the search missed.

Record the date, exact claim, sources inspected, matching result scopes, and
coverage gaps beside the question. See the [Robertson graph check](prior-work/robertson-graph.md)
and the [orthoplex soft-packing check](prior-work/orthoplex-soft-packing.md)
for examples. When an exploratory attempt stops without a new record, drop the
temporary branch and record only durable primary-source findings and verified
obstructions in `mining/prior-work/<problem-slug>.md` (matching the
`frontier-map/curated.csv` id when present), keeping future retries free of
broken code while avoiding repeated dead ends. Repeat the search before announcing a
result. Zero matching hits establish only what was found in the checked
sources. An external result can change where to spend effort, while the local
proof status comes from Lean.
