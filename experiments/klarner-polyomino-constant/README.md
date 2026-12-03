# An upper bound for the growth constant of square-lattice polyominoes

Let $a_n$ count edge-connected sets of $n$ square-lattice cells up to translation, with rotations and reflections counted separately when they give different translation classes. Write $\lambda_2=\lim_{n\to\infty}a_n^{1/n}$. The certificate proves

$$
                         \lambda_2 < \frac{2129}{500}=4.258.
$$

This lowers the November 30 public claim of 4.29434 by 0.03634. [November 30 research preview](https://github.com/lefttosolve2/open-math-agents/pull/147584#issuecomment-7279191479)

The main refinement concerns which cells a component may use after a cut. Before separating the components, the construction tests additional cells next to their occupied seeds. An occupied test point enlarges a seed and allows more of its neighbours to be reserved for that component. Each recursive factor also retains a finite subset of the cells its ancestors proved empty or assigned elsewhere. The two restrictions survive at arbitrary area.

## Proof

For disjoint finite sets $O,F\subset\mathbb Z^2$ with $O\ne\varnothing$, let $A(O,F)$ be the finite connected sets containing $O$ and avoiding $F$, in these fixed coordinates. Give each set $X$ weight $z^{|X|}$. The required occupied set in an intermediate test can be disconnected. Translations and square-lattice isometries preserve this weighted count.

**Cell decisions and closed leaves.** At an undecided cell $u$, partition the class by whether $u\in X$. A refinement that already forbids $u$ uses only the empty branch. If every exterior neighbour of $O$ is forbidden, a connected completion must equal $O$, so its generating function is bounded by $z^{|O|}$.

**Cut lemma.** Choose a block $B\subset O$ and partition $O\setminus B$ into nonempty connected groups $G_i$. Optionally assign distinct sites outside $O\cup F$ to groups. Each assigned site must be adjacent to its group. Require every neighbour of $B$ outside $O\cup F$ to be adjacent to at least one $G_i$. For group $i$, set

$$
 F_i=F\cup(O\setminus G_i)\cup\{u:u\text{ is assigned to a group other than }i\}.
$$

For a completion $X$, start group $i$ with $G_i$ and all its assigned sites present in $X$. These seeds are pairwise disjoint and individually connected. Every component of $X\setminus B$ contains a seed. Indeed, when $B$ is empty this follows from connectivity of $X$. Otherwise each component meets a neighbour of $B$. Such a neighbour in $X\setminus B$ either belongs to a group or is adjacent to a group, placing the group in the same component. Grow the seeds in $X\setminus B$ to exhaustion, adding one adjacent unclaimed cell at a time with any fixed tie order. The resulting ordered parts $X_i$ belong to $A(G_i,F_i)$. Union with $B$ recovers $X$, proving the coefficientwise bound by $z^{|B|}\prod_i A(G_i,F_i;z)$, where the last notation denotes the area generating function. This product counts tuples and permits overlaps between arbitrary tuples in its range. A peel is the one-group case. Its remainder belongs to $A(O\setminus B,F\cup B)$ and is then processed by its own decision tree.

**Relaxation and inheritance.** A factor with occupied set $G$ and known empty set $H$ may use the weight of any catalogue state whose occupied set maps exactly to $G$ and whose forbidden set maps into $H$, by one fixed square-lattice isometry. This inverse isometry gives an injection for that factor. For a state with additional forbidden set $E$, every descendant inherits $E$ in the parent's coordinates. Each split requiring a site of $E$ to be occupied is impossible. For a surviving leaf the true child avoids the union of $H$ and $E$. The primary checker fixes a placement using the base forbidden set in $H$, then tests extra forbidden cells against that union. The independent checker can choose any placement satisfying the occupied and forbidden tests for the actual child. Each permitted choice gives an area-preserving injection, including after truncating to area at most $N$. Forgetting some of the available bans at this step preserves the upper bound.

**Majorization for every area.** Let $w_i>0$ be the catalogue weights. Each verified row has the form

$$
    w_i > \sum_{t} z^{d_t}\prod_{j\in J_t}w_j ,
$$

where the product uses a list and may repeat a state. A child of a term with $d_t>0$, or with at least two factors, has strictly smaller area than the parent in every actual image. Every term with one factor and $d_t=0$ satisfies $w_j<w_i$ because the row is strict and its other terms are nonnegative. Use strong induction on the area cutoff $N$, and within each cutoff on the finitely many distinct values of $w_i$ in increasing order, to bound the sum of the weights of completions of area at most $N$ by $w_i$. In a product term, discarding the constraint on the total child area only increases its upper bound. Passing to the limit proves convergence for every catalogue state.

**Root and strictness.** Translate the lexicographically least cell of each fixed polyomino to the origin. The root requires only this cell and forbids sites lexicographically smaller than it. This injects the translation classes into the root class, giving $\sum_n a_n z^n\le w_{\rm root}$. There are finitely many strict polynomial inequalities. With the same chosen child placements and weights, they persist at some $z'>z$ by continuity. Hence $\lambda_2\le 1/z'<1/z$.

## Certificate and replay

Run both checks from this directory with Python 3.12 or later.

```sh
python3 verify.py --bound 2129 500
python3 independent.py grammar.json.gz --witnesses weights.tsv.gz --bound 2129 500
python3 checks.py --full
```

The catalogue contains 4,836 base patterns and 220,000 refined states, including the bases. At $z=500/2129$ the integer replay checks 3,828,848 monomials. All rows have positive slack and the unrefined root weight is $1610915380874/10^{12}$. Setting the bound to $4$ makes the first unrefined row `A001` fail. With the stated bound, `--corrupt-root` makes the unrefined root row `T032` fail. The `--full` check exercises both numerical mutations with each implementation. The smaller replay in `checks.py` reproduces all 17 rows of Bui’s bound, checks the cut and placement hypotheses on explicit configurations, and enumerates fixed polyominoes through area eight.

The compressed grammar gives the occupied and forbidden coordinates, the complete split, peel and cut trees, and the target names. The weights file contains one state per line, its base name, a positive integer weight in units of $10^{-12}$, and the coordinates of the additional forbidden cells. The grammar stores $z=500/2129$ as an exact fraction string. Its `cert` field repeats only the weights of the states with no extra bans. Both replay commands use the entire weights file and specify the rate explicitly.

The primary verifier compiles the geometric decisions into monomials. For one checked placement of each factor it selects the least eligible weight, clears all denominators and checks strict integer inequalities. The independently written checker traverses the trees afresh, searches all eight isometries, evaluates with exact fractions and checks the dependency graph. It imposes a stronger local cut condition: every unknown exit from a deleted block must be explicitly assigned to a group. It also allows more placements when choosing weights, so the minimum slacks can differ. The independent replay gave zero tight rows. Its smallest exact slack was $2396537538345758374484694924001974231/2412498172250000000000000000000000000000000000$, about $9.934\times10^{-10}$. All 172,091 occurrences of a zero-shift unary dependency led to a strictly lower weight. Claude Opus 5.5 wrote the independent checker from the rule definitions and the published starting certificate, before seeing the primary verifier. A separate manuscript review by Claude Opus 5.5 accepted the cut lemma, all-area induction, continuity argument and integer verifier. The witnesses fix the precision of the weights. Neither verifier requires an optimizer, third-party packages or a network connection.

## Construction and prior bounds

The starting trees and cell masks come from Épi's publicly released square-lattice certificate. For a cut, the construction maps the first undecided cell of a child's tree into parent coordinates. When this point can be assigned to that child's seed, the parent may reveal it before making the cut. A present point joins the seed and an absent point joins the forbidden set. The enlarged seeds can reserve further adjacent sites for their own parts. The construction tried up to three such decisions per cut and two levels per individual child. The resulting auxiliary base names record which branch of the original tree was used. The certificate includes every resulting decision, group and assignment. [Épi paper](https://arxiv.org/abs/2610.24944) · [Original geometry and certificate](https://github.com/BakeLab/Epi-results/tree/97fa6a420f417458e11723c8bceb70f1529e447a/mathematics/klarner)

To build the refined catalogue, the search ordered possible extra bans for each base by their lattice distance from the occupied seed while avoiding the base's forbidden cells. It considered up to 65 sites per base within six steps. It added reachable states in three rounds, first retaining one extra ban, then two, then up to nine. The respective caps on the accumulated number of states were 40,000, 70,000 and 220,000. At capacity, a factor could forget bans and use an already available state. The declared sets of bans in the weights file suffice to replay every relaxation.

With placements and child choices fixed, setting $y_i=\log w_i$ turns each row into a convex log-sum-exp inequality. The search fixes one such choice per factor, uses damped Newton steps on the log-sum-exp rows with positive headroom, and rounds the resulting weights upward to the rational grid. The optional `search.py` repeats this procedure with the distributed catalogue as a starting point. It requires NumPy and SciPy. The theorem uses the integer replay above.

Barequet and Shalah obtained 4.5252. Bui's 17-type convolutional system gives 4.5238. Reyes Garcia's August 2026 deposit advertises 4.5236, but its archived ZIP contains only a directory and a Git attributes file. A separate formalization gives 4.5235 and its authors also document a finite-prefix construction at 4.498. Épi's certificate gives 4.29569. A November 30 research preview claims 4.29434 using alternative placements and finite-area overcount subtraction. This last figure is the strongest public claim found in the December 3 search. [Barequet–Shalah](https://arxiv.org/abs/1906.11447) · [Bui, version 2](https://arxiv.org/abs/2511.00461v2) · [Zenodo record](https://doi.org/10.5281/zenodo.22102491) · [Bui-system refinements](https://github.com/VladimirReshetnikov/ProveIt/blob/eef84ff5f0e1a8559870033ceac4d320ea53e57c/Combinatorics/Polyominoes/KlarnerConstant/README.md) · [November 30 claim and artifact](https://github.com/lefttosolve2/open-math-agents/pull/147584#issuecomment-7279191479)

The venue search is recorded in [prior-work.md](prior-work.md). Direct checks also covered the two arXiv papers and their public artifacts, DataCite, Zenodo and Hexagon.
