---
status: obstructed
---

# Planar hypohamiltonian graphs of orders 33 and 35

**Hold.** The verified minimum-order interval is still `[23,34]`. Existence at order 35 is unresolved. The following finite obstruction rules out completing several promising seeds by adding edges on the same vertices.

## An independently replayable obstruction

The five input graphs in `planar-hypohamiltonian-augmentation-evidence/almost.dat` have orders 31, 33, 35, 35 and 35. The first is Wiener's almost hypohamiltonian graph ([House of Graphs 51072](https://houseofgraphs.org/graphs/51072)). We obtained the second by the plus-two replacement of Durias et al. The three order-35 inputs were obtained by testing the plus-four modification of a quadrangular face of the 31-vertex graph and a further plus-two replacement on the 33-vertex graph, and deduplicating. The certificate uses the full edge and face lists as input.

Each graph is 3-connected and planar. Each has no Hamiltonian cycle and has exactly one exceptional vertex `z` such that deleting `z` still leaves a non-Hamiltonian graph. The table uses the supplied vertex labels, starting with zero.

| Vertices | Exceptional vertex | Cofacial nonedges | Individually addable without a Hamiltonian cycle | Hamiltonian after deleting the exceptional vertex from the union of all addable edges? |
| ---: | ---: | ---: | ---: | :--- |
| 31 | 24 | 90 | 0 | No |
| 33 | 24 | 94 | 0 | No |
| 35 | 28 | 108 | 6 | No |
| 35 | 29 | 110 | 5 | No |
| 35 | 28 | 110 | 5 | No |

Here is why this excludes every planar spanning supergraph for these five inputs. Whitney's uniqueness theorem for a 3-connected planar graph forces each new edge to join two vertices of a common face of the specified embedding. For each individually forbidden edge, the certificate supplies a Hamiltonian path between its endpoints in the original graph. Adding that edge closes the path. For the remaining edges, take their union with the input graph, even allowing mutually crossing chords. After deleting the exceptional vertex, exhaustive path extension finds no Hamiltonian cycle in this union. Every candidate retaining non-Hamiltonicity is a subgraph of that union.

Run the following from this note's directory.

```sh
python3 -E -B -O planar-hypohamiltonian-augmentation-evidence/verify.py
```

The standard-library verifier checks Euler characteristic, the vertex links and darts of the embedding, connectivity after every pair deletion, every positive cycle and path witness, and negative cycle claims by independent exhaustive search. The control [Tsai graph 51071](https://houseofgraphs.org/graphs/51071) is planar and non-Hamiltonian and passes all 34 single-vertex deletions. Removing a triangle edge tests rejection of a false cycle witness. The opening and closing uncached prior-art reports are in the same directory.

## Other searches and their limits

- We held Tsai's 30-vertex exterior [graph 51085](https://houseofgraphs.org/graphs/51085) fixed and filled its distinguished face. For four prescribed attachment vertices, we tested 144 framed triangulated disks with three interior vertices and 3,912 with five. Allowing one additional attachment vertex at any of eight positions gave another 5,520 and 200,240 framed disks. We tested edge subsets within the disks by enumerating disjoint paths and matching their endpoints to the exterior. No order-33 or order-35 witness was returned. A six-attachment control recovered a 34-vertex hypohamiltonian graph. The counts are labeled disk tests, not counts of nonisomorphic graphs.
- We also tested connected fillings with five interior vertices allowing connections to any of the twelve original rim vertices, while keeping the old edges fixed and adding no edges between old vertices. We enumerated cyclic orders of attachments on the outer face of the interior graph, tested minimal incidence sets consistent with degree at least three, and extended these by planarity and Hamiltonian-path pruning. This search returned no witness. Disconnected fillings and changes across different faces remain possible.
- Starting from the order-33 and order-35 almost hypohamiltonian inputs, an additional search tested 7,925 distinct hosts obtained by removing a vertex and reconnecting it to three through six vertices of a remaining face. Edge exchanges and patches in the 34- and 37-vertex graphs were also explored. A separate breadth-first search allowed a two-edge switch or relocation of one edge endpoint, preserving edge count. At order 35, starting from the three seeds and allowing at most two exceptional vertices in a non-Hamiltonian intermediate, it reached 45 retained graphs and emptied its queue. Allowing edge insertions, erasures and three exceptional vertices produced additional states. We stopped that larger run after 400 expansions, with 410 states still pending. These were local searches. In particular, none exhausts planar graphs at order 23 or 35.

The four- and five-attachment disk search code and logs are retained in `planar-hypohamiltonian-augmentation-evidence/disk-search/`. Its inputs can be regenerated with plantri 5.5 and NetworkX. For example, compile `glue.cpp` with C++17, generate the single host with `python3 seams.py hosts 4`, and feed `python3 seams.py patches 4 5` to the executable with the host filename and interior size `5` as arguments. The stand-alone obstruction verifier above needs only the Python standard library.

## Primary references

- Goedgebeur and Zamfirescu, *Improved bounds for hypohamiltonian graphs*. Their planar enumeration gives minimum order at least 23, and at least 27 at girth four. The paper's arXiv identifier is **1602.07171**. [Preprint](https://arxiv.org/abs/1602.07171)
- Tsai, *Small planar hypohamiltonian graphs*. Two order-34 examples and the shared exterior are given in the construction section. [Preprint](https://arxiv.org/abs/2403.18384v2)
- Durias et al., *Local modifications in planar hypohamiltonian graphs*. The order spectrum theorem gives existence at every order from 36 on. Its companion almost-hypohamiltonian result gives examples from 33 on. [Preprint](https://arxiv.org/html/2610.21210v1)
