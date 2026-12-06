# Verification record

## Mathematical review

Two separate Claude Opus 5.5 sessions ran with tools disabled. The first received the theorem statements alone. It reconstructed the bipartite multigraph, the list coloring and detachment, the imbalance orientation for odd multiplicities, the half-integral Euler correction and the two-lobe obstruction. The second received the manuscript and both verifiers. It accepted both theorems and the irregular-base extension. Its checks included parallel-edge preferences, bin sizes throughout detachment, the zero-slot boundary and the explicit perfect matching inside the obstruction. It distinguished a threshold uniform over bases from an edge-colorability criterion for an individual graph.

The reviewer noticed an undercount of the constructive controls. The final run counts the four-cycle used as the corruption control and the Petersen example separately. Other changes following review check the palette, connectivity of the obstruction bases and a positive odd-multiplicity example directly.

## Exact finite checks

* `verify.py` constructs 280 complete edge colorings and checks each edge on the actual pair of copies. It includes all labeled graphs on four vertices with two even multiplicity vectors, odd uniform examples covering the equality and rounding cases, the triple Petersen blowup, and a cubic base with three odd lobes attached to a common vertex by bridges. The last base lacks a perfect matching, but its triple blowup decomposes into nine perfect matchings on 48 vertices. Four corruptions test deletion, duplication, an unavailable color and a collision.
* `independent.py` solves the constraints on the literal blown-up graph by exhaustive backtracking. It covers all 125 choices of three four-element block lists in a five-color universe on the doubled triangle, all 120 injective base precolorings from six colors, and a nine-element block-list assignment on the triple Petersen blowup. It runs four palette controls. In 63 regular instances it independently finds a base perfect matching, lifts it, verifies every degree, enumerates an odd-shore cut when applicable and checks the numerical boundary. These give 21 strict obstructions and 42 parity or boundary controls. In particular the 42-vertex counterexample has 15 required perfect matchings and nine edges leaving its 21-vertex shore.
* The all-orders conclusions follow from the proofs in the manuscript. Both finite verifiers use only Python's standard library and retain their checks with optimization enabled.

## Separate audit of the degree-six frontier

During the investigation Wu and Peng released a second version of their general maximum-degree-six result. The release contains a standalone Lean proof export of ordinary total eight-colorability. We used their source-rebuild export. This result belongs to Wu and Peng and is independent of the blowup theorems. [Wu–Peng v2](https://doi.org/10.5281/zenodo.24879538), [release assets](https://github.com/zxcipo753/total-coloring-d6/releases/tag/v2.0.0)

The file `general-eight-final.ndjson.gz` decompresses to 801,458,924 bytes. Both SHA-256 digests matched the release. The compressed digest is `d1eae368ee06d4d462436c88816d9850d58b3c798e963bd94014c06b3a9f25f3` and the raw digest is `1b0e34136a478ee854a459a81a2123072f6f8789c24b0315666e6c06520bc885`.

We decoded the exported type of `DegreeSixIndependentGate.ordinary` directly from its name and expression tables. It quantifies over a finite vertex type and a simple graph with at most six neighbors at every vertex. The two color functions take values in `Fin 8` on actual vertices and edges. Their three separation conditions cover adjacent vertices, a vertex and an incident edge, and distinct edges sharing a vertex. The target has a proof body. The only axiom declarations in the stream are `propext`, `Classical.choice` and `Quot.sound`. [Ordinary statement at the release commit](https://github.com/zxcipo753/total-coloring-d6/blob/8bfcf1337b0e9da4af35e5bff3f9dca2606961b9/clique-reductions/audit/kernel/ordinary-type/OrdinarySixStatement.lean)

Wu and Peng record successful replays of this raw digest with the Lean 4.35.0 kernel and with Nanoda. Both logs identify the export by its byte length and digest. [Authors’ Lean replay](https://github.com/zxcipo753/total-coloring-d6/blob/8bfcf1337b0e9da4af35e5bff3f9dca2606961b9/clique-reductions/audit/kernel/general-eight-portable-lean.log), [authors’ Nanoda replay](https://github.com/zxcipo753/total-coloring-d6/blob/8bfcf1337b0e9da4af35e5bff3f9dca2606961b9/clique-reductions/audit/kernel/updated-source-nanoda.log)

The Lean 4.35.0 replay uses the decompressed asset.

```sh
gzip -dc general-eight-final.ndjson.gz > proof.ndjson
leanchecker --from-export proof.ndjson
```

As a checker control, we separately exported a proof of `True` and changed its target type to `False` while preserving its proof body. The same kernel accepted the original and rejected the mutation with a declaration type mismatch.

Our independent full-archive replay remained inconclusive. System-wide memory exhaustion interrupted the first run after about 140 minutes. We stopped a second run after 24 minutes once verification of the blowup theorems was complete. Neither run produced a kernel verdict. Our independent checks of this archive cover its digests, the decoded theorem statement, its declared axioms and the checker control.
