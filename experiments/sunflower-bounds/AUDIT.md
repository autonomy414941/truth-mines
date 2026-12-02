# Verification and proof audit

Three Claude Opus 5.5 sessions received the mathematical specifications and wrote independent Python programs. For the five-petal construction the input included the 46 triples. A fourth session reviewed the manuscript, the author's verifier and the cited results. The published upper bounds follow from the exchange proof for a maximum matching on an arbitrary finite ground set. The programs check the arithmetic, the explicit constructions and finite instances of the hypotheses.

Run the following commands in this directory with Python 3 and its standard library.

```sh
python3 -I verify.py
python3 -I audit_bounds.py
python3 -I pivot_check.py
python3 -I audit_five.py --selftest
```

## The design construction

The first independent implementation reconstructed the signed design from the specification. It checked all even parameters from two through twelve, the pair degrees, matching restrictions and family sizes. Through six it also tested the sunflower condition directly. All 89 checks passed, including eight negative controls. Among the rejected alterations were an irregular tournament, all eight sign assignments, an extra apex component and an oversized clique. The verifier also evaluates two preliminary versions of the neighborhood upper bound. The auditor identified the stronger prior recursive lower comparison for even parameters, now evaluated in the proof.

## The five-petal certificate

The independent implementation expanded the certificate into 86 distinct triples. It searched directly for five triples with identical pairwise intersections and computed the three matching and degree maxima separately. Those maxima are all four. It also reproduced the degree of every pair on the eleven-point block. Six corrupted families and three malformed inputs were rejected. Removing one triple gave a passing positive control.

## The exchange proof

The independent checker implements the neighborhood and case calculations, enumerates small graphs, and constructs sunflower-free families with planted stars to exercise the exchange. All 39 checks passed. With the default seed there were 213 single-center removals and 129 double-center removals across the five- and six-petal tests, with zero violations. Dropping the size threshold produced 108 failed instances. The checker also includes an explicit obstruction at the boundary of the strict inequality. For each of the three parameter values, a private star of exactly four times the degree cap can have a center whose deletion leaves two disjoint private triples at another anchor. Using a maximal matching in place of a maximum matching also fails on a three-triple example.

## Manuscript and sources

The manuscript reviewer checked the hitting-set argument, both exchanges, the finite table and the design algebra, including the case where all anchors are removed. The final manuscript verdict was ACCEPT. The reviewer also counted the five-petal certificate and checked its bounds for each core size by hand. This session reviewed the author’s verifier by reading it. The four commands above were run separately on the published files. The review led to explicit attribution of the neighborhood and incidence counts and of each step in the prior recursion. The [proof](README.md) links the primary sources and the [prior-work search](prior-work.md). The supplemental literature search was performed separately from the mathematical review.
