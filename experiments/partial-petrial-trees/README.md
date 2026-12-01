# A three-path family of subcubic partial Petrial counterexamples

Delete leaves 26, 27, and 33 from the [AFTD tree on 36 vertices][aftd] to obtain
the tree $T$. Attach paths of any lengths at leaves 19, 30, and 32 of
$T$, choosing the three lengths independently. Every resulting tree has
maximum degree three. Its partial Petrial polynomial is strictly unimodal
and fails log-concavity.

AFTD [formalized a 31-vertex counterexample][aftd-small] to the
degree-three case of [Feng and Yan's Problem 16][feng-yan] on 2026-11-22.
[TrureTuring issue #27651][trureturing] gives a single-leaf path extension
method for its own 47-vertex example. [Applying that method to AFTD's
31-vertex tree](MINIMUM.md#arbitrarily-long-single-path-extensions)
gives counterexamples of every order from 31.

[The edge-subdivision certificate](SUBDIVISIONS.md) proves log-concavity
for all subcubic trees with at most nine degree-three vertices and arbitrary
lengths on the paths between degree-three vertices or leading to leaves.
The minimum number of degree-three vertices in a counterexample is ten,
attained by AFTD's 31-vertex tree.

## Proof

For a forest $F$, let $C_F(t)$ count all diagonal perturbations of its
adjacency matrix over $\mathbb F_2$ by corank. Reversing the coefficients
gives the rank counts of the partial Petrial polynomial, so a failure of
log-concavity in one sequence is a failure in the other.

Let $L=\{19,30,32\}$. For each $S\subseteq L$, the coefficients of
$C_{T-S}$ at coranks 6, 7, and 8 are as follows.

| Deleted leaves $S$ | Corank 6 | Corank 7 | Corank 8 |
| --- | ---: | ---: | ---: |
| None | 1,844,736 | 15,104 | 128 |
| 19 or 30 | 346,176 | 704 | 0 |
| 32 | 692,736 | 1,472 | 0 |
| 19 and 30 | 331,904 | 576 | 0 |
| 19 and 32, or 30 and 32 | 158,624 | 192 | 0 |
| 19, 30, and 32 | 157,344 | 192 | 0 |

To compute the table, apply [Feng and Yan's Lemma 1][feng-yan] in
corank form. For a leaf $u$ with neighbor $v$,
$C_F=C_{F-u}+2C_{F-\{u,v\}}$. For an isolated vertex $u$ the factor is
$1+t$, and the empty forest contributes 1. The Python script evaluates
these identities on the given edge list.

For one leaf $v$, write $T_r$ for the tree after attaching a path with
$r$ new vertices. The leaf identity gives $C_{T_0}=C_T$,
$C_{T_1}=C_T+2C_{T-v}$, and $C_{T_{r+2}}=C_{T_{r+1}}+2C_{T_r}$.
Set $(p_0,q_0)=(1,0)$ and $(p_{r+1},q_{r+1})=(p_r+q_r,2p_r)$.
The pair recurrence has the same initial values and satisfies the same
second-order recurrence. Hence $C_{T_r}=p_r C_T+q_r C_{T-v}$, with
$p_r>0$ and $0\le q_r\le 2p_r$.

Choose a length $r_v$ at each $v\in L$ and write $x_v=q_{r_v}/p_{r_v}$.
Each unextended leaf remains a leaf when another is extended or
deleted. Applying the one-leaf formula at all three leaves and dividing
by the common positive factor $\prod_{v\in L}p_{r_v}$ gives the
normalized corank polynomial

$$
  \sum_{S\subseteq L} C_{T-S}(t)\prod_{v\in S}x_v.
$$

Write $c_i$ for its coefficient of corank $i$. The table gives
$c_8=128$ throughout the cube $[0,2]^3$. The coefficients $c_6,c_7$
are affine in each variable when the other two are fixed. The function
$c_6c_8-c_7^2$ is therefore concave in each variable separately.
Successively taking a minimum along each coordinate reduces its lower
bound on the cube to the minimum over the eight corners.

The exact minimum over the corners is $7{,}995{,}392$, attained when
all weights are zero. Both neighboring coefficients are positive, so the
inequality fails inside the support for all choices of the three lengths.
In rank order the failure is at $26+\sum_{v\in L}r_v$.

## The coefficient sequence is strictly unimodal

Each polynomial in the normalized sum has degree at most eight.
The script checks that at every corner the coefficients strictly
increase from corank 0 to 1 and strictly decrease from corank 1 to 8.
Each signed adjacent difference is affine in each variable separately.
Its minimum on the cube therefore occurs at a corner, so every
difference keeps its strict sign for every choice of path lengths.
The unique mode in rank order is $|V|-1$.

## Lean verification for one path

The [Lean module](../../TruthMines/PartialPetrial/PathExtension.lean)
computes the coefficients at coranks 6, 7, and 8 for $T$ and
$T-\{19\}$ through the two-state recurrence below. It proves the strict
log-concavity violation for every path length at leaf 19. The full
three-path and strict unimodality proofs use the Python certificate
and the corner argument above.

For each rooted subtree, let $N$ count the perturbations whose kernel
vanishes at the root, and let $tH$ count the rest. Both counts are by
corank. Over the child subtrees set $P=\prod_i(N_i+tH_i)$ and
$Q=\prod_i N_i$. Then

$$
N=Q+2(P-Q)/t,\qquad H=Q.
$$

For fixed child diagonals, split each child matrix into a nonsingular
block and its radical. Eliminating the nonsingular blocks may toggle the
root diagonal. If all child kernels vanish at their roots, the new root
has zero coupling to the child radicals. Its two diagonal choices
therefore contribute the child corank and the child corank plus one.
If some child kernel is nonzero at its root, the new root pairs with one
direction in the child radical. This is an invertible two-dimensional
block for either root diagonal. The other radical directions remain,
giving the factor $2/t$ and forcing every kernel vector to vanish at
the new root. This proves the recurrence, including the leaf state
$(N,H)=(1,1)$. The full corank polynomial is $N+tH$.

The connection between this recurrence and the matrix definition is the
argument above. The Lean theorem states the inequality for the recurrence
on the explicit rooted tree and its extensions.

## Reproduce

Run from the repository root.

```sh
python3 -B experiments/partial-petrial-trees/certificate.py --prune
lake build TruthMines.PartialPetrial.PathExtension
python3 tools/verify_lean.py --json TruthMines/PartialPetrial/PathExtension.lean
```

The Python script also reproduces the AFTD coefficients at coranks 7, 8,
and 9. The optional pruning step checks every tree obtained by deleting
up to three leaves in succession. Four deletion sets preserve a failure,
giving two 33-vertex trees up to isomorphism among these prunings.
The script also prints the deficit and mode at each of the eight corners.

## Prior-work search

On 2026-11-30, searches for the arXiv identifier, the polynomial name, and
the AFTD theorem found the paper, the AFTD code, and the TrureTuring
filing. The project checker also queried the Formal Conjectures issue
and pull request index, Palomar, and Left to Solve. The [Problem 15
search report][unimodality] concerns unimodality and does not settle the
minimum order for a failure of log-concavity. The initial search missed
[AFTD's earlier 31-vertex example][aftd-small]. A follow-up search added
its exact declaration name and used the default result limit. GitHub code
search returned both the theorem and its candidate graph. Left to Solve
rate-limited the follow-up search.

```sh
python3 tools/check_prior_art.py --query 2611.07503 \
  --query 'partial Petrial polynomial' \
  --decl op_1239_subcubic_tree_counterexample \
  --decl op_1239_subcubic_tree_counterexample31 --markdown
```

The Lean frontier tracks `TruthMines.PartialPetrial.SubcubicLogConcavityBelowThirtyOne`
as a proof target. Its statement uses the matrix-rank coefficients.

[feng-yan]: https://arxiv.org/html/2611.07503v1
[aftd]: https://rainwangphy.github.io/aftd-platform/blog/2026-11-17-op-1239/
[aftd-small]: https://github.com/rainwangphy/aftd-platform/blob/cbd5dd269d091796112d499b01ed55040eee6fae/lean/AFTD/Kb/Tcs/Op1239SubcubicTreeCounterexample31.lean
[trureturing]: https://github.com/the-omega-institute/trureturing/issues/27651
[unimodality]: https://github.com/the-omega-institute/trureturing/issues/34406#issuecomment-7184850652
