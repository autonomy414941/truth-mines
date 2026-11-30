# Choose the next investigation

Run the replay from the repository root with Python 3.10 or later.

```sh
python3 -B -m mining.replay
python3 -B -m unittest discover -s mining
```

The replay starts with the checked quadratic circuits for the four-dimensional output projections of Obuchi's map. Every such projection has a certificate with at most six AND gates. That evidence closes the route that requires at least seven gates. [Archived Lean certificate](https://github.com/tomato414941/truth-mines/blob/678b9f2880a90d33f391ec5ce6f350c5b2144f49/experiments/output-projections/ProjectionCertificate.lean#L78)

The remaining steps use two hypothetical quadratic maps on seven inputs. The [few-gate search](../experiments/few-gate-separations/README.md) covers circuits on six inputs with five gates and four independent quadratic outputs. A simulated bounded search ends without a witness. That investigation drops out of the ranking, and another method can still look for a circuit. When the replay supplies a five-gate witness for the first map, the corresponding quadratic lower bound moves ahead of a cheaper search for the second map. Once the replay supplies both bounds, it adds a follow-up question about the second map and ranks the next investigation.

## How the ranking works

A question has a unique name and lists known routes. A viable route states at least one required fact and is consistent with the verified facts. Any supported route is enough to meet the question's current criteria. Give verified facts their exact scope and a source. A question with no remaining route can still receive new routes.

An investigation names the result it seeks, any facts needed to run it, and an estimated effort as a positive integer. Use a distinct name for a change of method or search bounds. A completed attempt removes that investigation from consideration. Add an evidence record when a result has been independently checked.

The ranker first counts how many questions the result could complete, then how many it could advance. It ignores a route for ranking when another route for that question needs a strict subset of its remaining facts. It breaks ties by estimated effort and name. The replay compares this rule with least estimated effort on the same available investigations. The estimates are illustrative.

When a method needs unproved facts, the ranker can prioritize proving those facts first. It follows each method's prerequisites within a route and stops where a prerequisite contradicts a fact already required along that chain. The ranking includes only investigations whose prerequisites are verified.

The caller supplies questions, investigations, verified evidence, and attempt records on each call. The ranker returns the evidence behind each viable route and the investigations it would prioritize.

The route structure draws on [HyperTree Proof Search](https://arxiv.org/abs/2205.11491), where one proof step can require several subgoals. The replay uses routes across research questions to choose where to spend an investigation.
