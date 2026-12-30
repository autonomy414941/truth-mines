# Which graph polynomials stay hard when the output may be wrong?

2026-12-30 · [Proof by network comparison](comparison.md) · [Regrouping a read-once formula](regrouping.md) · [Finite Lean proofs](../../TruthMines/Results/RobustCarving/README.md) · [Tests](check.py)

Graph state sums are an example where the shape of a graph controls the arithmetic cost of a polynomial. This note asks for the corresponding classification if a circuit may drop most of the valid words, add many invalid ones, change all the weights, and produce arbitrary other terms outside the selected coefficient table.

**The answer in a growing-alphabet regime is the width of the graph after deleting a vanishing fraction of its edges.** The notion of width depends on whether the computation uses circuits, branching programs or formulas. For the last model the relevant parameter is the largest connected component. The same classification holds for recognition on one-hot inputs with near-minimal output degree.

## 1. Statement

For each n take a hypergraph with n vertices and m hyperedges. Parallel hyperedges are allowed, and each hyperedge is a set of between two and L distinct vertices. Each vertex belongs to between one and D hyperedges. Both D and L are fixed. Write $q\ge2$ for an integer, $w=\log_2 q$ and assume

$$
(\log n)^{3/2}=o(w).
$$

All other unmarked logs have base two. One input block at v consists of variables $X_{v,a}$ indexed by assignments a of letters in $[q]$ to the incident hyperedges. An assignment $\ell$ of a letter to every hyperedge gives a word $x=(\ell|_{E(v)})_v$. Write C for the set of these $q^m$ words. The state sum is the set-multilinear polynomial

$$
Z(X)=\sum_{x\in C}\prod_v X_{v,x_v}.
$$

The computation field is arbitrary, independently of the alphabet. We count binary arithmetic operations with free affine inputs in circuits and formulas. Branching programs have affine edge labels, with size measured by the number of edges. Any polynomial in $n+q$ is an admissible size bound, equivalently a polynomial in the number of variables under these hypotheses.

For a table Y let $M=|\operatorname{supp}Y\cap C|$ and $R=|\operatorname{supp}Y|/M$. **Support approximation** means

$$
M\ge q^{m-o(n)},\qquad R\le q^{o(n)} .                            \tag{1}
$$

This is a support condition. Neither relative coefficient error nor agreement with a uniformly sampled ambient word is assumed. Our lower bounds count any nonzero weight as a hit on C and as an error outside C.

**Theorem.** For any of the three computational models in the table, a polynomial-size support approximation exists if and only if the stated graph condition holds. A bound on width or component size is a single constant along the sequence.

| Model | Condition after deleting $o(n)$ hyperedges |
|---|---|
| General arithmetic circuits | Bounded carving width |
| Algebraic branching programs | Bounded cutwidth |
| Arithmetic formulas | Bounded maximum component order |

Here are the definitions. A hyperedge crosses a set if it meets that set and its complement. A carving layout is a rooted binary tree with the vertices as distinct leaves. Its width is the maximum number of hyperedges crossing the set of leaves below any tree node. Suppressing a root of degree two gives the equivalent edge-cut convention. Cutwidth uses prefixes of a linear order instead. Connected components are taken in the ordinary graph joining vertices of a common hyperedge. Isolated vertices created by deletion count as components of order one.

The theorem holds **separately** for each of these output models.

1. Take Y to be the ordinary coefficients of the displayed monomials, with *no degree restriction whatsoever* on the computed polynomial P.
2. For any prescribed nonnegative integer $h=o(n)$ take
   $$
   Y_h(P)(x)=\sum_{a_v\ge1,\;\sum a_v\le n+h}
       \left[\prod_v X_{v,x_v}^{a_v}\right]P.
   $$
   In particular this measures mixed Boolean differences when P has degree at most $n+h$. Ordinary coefficients are the case $h=0$.
3. At each block choose exactly one input bit to be one, in position $x_v$, with all other bits zero. Measure support on the values of P at just these inputs. The actual degree of P is at most $n+h$, with $h=o(n)$. Intermediate degrees are unrestricted.

One can replace each set of attainable tables by its Zariski closure over the algebraic closure of the computation field. Only the third case restricts the polynomials before taking the closure. The upper bounds use exact formal computations, with no border construction.

Equivalently, for a fixed polynomial exponent, the proof finds an absolute width cap depending on that exponent and the fixed incidence bounds. If even reaching this cap requires deletion of $\epsilon n$ hyperedges along a subsequence for a fixed $\epsilon>0$, then a constant $\delta>0$ exists there. Eventually no such circuit can have $h\le\delta n$, $M\ge q^{m-\delta n}$ and $R\le q^{\delta n}$ simultaneously. Here and below the polynomial exponent can be increased by a fixed constant for reductions.

[Section 7 of the proof](comparison.md#7-no-initial-vertex-degree-bound) also allows arbitrary initial vertex degrees if size is measured in $n+q$. Then the surviving degrees must be bounded. This additional condition matters for the component test when there are parallel hyperedges.

### Examples

* A large hard component on $o(n)$ vertices can be discarded. Even an expander on those vertices does not on its own give a lower bound in (1).
* On a single path, removing $o(n)$ edges gives $o(n)+1$ components, so bounded component size is impossible. This separates formulas from branching programs even under (1).
* On square grids with side tending to infinity, for each fixed width cap K choose a sufficiently large **fixed** smaller square whose carving width exceeds K. Tile almost all the large grid by disjoint copies. A deletion must touch each copy, which takes linearly many edges. To check the width assertion, any binary layout on an $a\times a$ square has a descendant set with between a third and two thirds of the vertices. If at least $a/6$ rows are mixed there are that many crossing edges. Otherwise both an entirely included and an entirely excluded row exist, forcing an edge in every column. Restricting a layout to a subgraph never increases width.

## 2. Easy direction and the meaning of deletion

Let F be a deletion set. Pin its letters to a single fixed value in every incident variable. On the remaining graph use the usual dynamic program. A node of a carving layout stores one table for assignments of its crossing hyperedges. When combining two children, check agreement on labels they have in common, multiply the two entries and sum over labels that disappear. An edge meeting both children and their exterior has the same label at all three interfaces. A constant width K uses at most $O(n q^{3K+D})$ gates. At a leaf, internal or isolated choices are handled directly. A cutwidth layout gives a branching program by storing each prefix's crossing labels and using the next variable on a transition, with polynomially many transitions. For a formula enumerate all assignments inside each bounded component and multiply these component sums. These procedures compute the polynomial with exactly $q^{m-|F|}$ hits and no errors, including for the value model.

Alternatively leave all incidences of deleted hyperedges independent. Sum the variables over those local choices at each vertex. This gives **all** hits and support ratio $q^{\sum_{e\in F}(|e|-1)}$, still within (1). The two forms of approximation need not be used together.

## 3. Why the converse is more demanding

For exact computation, one hard minor can suffice. A circuit allowed (1) can ignore individual small pieces of the graph. The proof in [the comparison](comparison.md) uses many independent places to test the width.

* Split each hyperedge symbol into registers carried by pairs of vertices. Keep hits under local projections even if their weights might cancel.
* Expand an arbitrary circuit as a sum of tree networks on the block letters. For a program use paths. The address description of a formula instead supplies labels shared by nested sets. Extra powers at the output cost only $O(h)$ additional alphabet transmissions across each network.
* Random local equality tests remove entries that disagree on many graph edges. For the remaining support, read one end of every edge before its other end. The mean information at this cut lower-bounds price without a loss growing as the largest Gaussian coordinate.
* Split a computation tree into clusters of bounded size and boundary. Each cluster containing a wide cut saves a fixed positive amount in a putative cheap network. A graph far from bounded width forces linearly many such clusters in every network. For formulas, displacements at multiple scales give a saving on every large connected component.

These savings contradict the support estimate. The argument uses the decomposition of an ordinary arithmetic circuit, with no restriction on how often its gates can be reused.

## 4. Relation to prior work and scope

The exact classification for graph state sums is due to *Paths, trees and grids separate Valiant's hierarchy*, Theorem 7.1, also presented in [Chapter II of this manuscript, v3](https://hexagonmath.org/abs/2612.02958v3), especially Sections II.3, II.5 and II.6. This is the source for the orthogonal terminal sites and the nested-address method for formulas. The exact result has a wider alphabet range. [Wang](https://doi.org/10.5281/zenodo.25308057) considers the related setup with independent edge tables. We use the Euclidean price, prime-field transfer and support results of [Zhu and Ren, v2](https://arxiv.org/abs/2612.29936v2). These mathematical preprints and their dependencies have not been formally rebuilt here. The present contribution is the robust criterion with deletions, including the projection and functional variants. No general priority guarantee is intended.

The formal work covers four finite lemmas here and finite steps in the [earlier](../../TruthMines/Results/SparseTableScreening/README.md) [companions](../../TruthMines/Results/FunctionalScreening/README.md). The full classification and its consequences are paper proofs. An arithmetic expression of arbitrary degree can exploit repeated variables on one-hot inputs. Indeed, with binary labels the consistency checks on one-hot inputs have a small Boolean implementation. This result does not imply a general Boolean circuit lower bound.
