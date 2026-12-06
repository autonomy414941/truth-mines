# Four colours force a positive solution to x + 14y = 2z

The signed coefficients $(1,14,-2)$ have no nonempty zero-sum subset.
Nevertheless, every four-colouring of the positive integers contains a
monochromatic solution to $x+14y=2z$.

## The finite certificate

Let $V$ consist of the 145 numbers $2^i3^j5^k7^l\le 2000$ with
$0\le i,j,k,l\le4$. For each solution $x+14y=2z$ with
$x,y\in V\cup\{0\}$ and $z\in V$, take its distinct positive coordinates
as an edge. A proper colouring assigns at least two colours to every edge.

The four-colour CNF has 580 variables and 5,192 clauses. Each vertex gets at
least one colour, and each edge forbids every colour from occurring at all its
vertices. A binary clause subsumes the clauses for triples containing its pair.
The pairs $\{1,2\},\{2,14\},\{1,14\}$ are edges, so we can name their
three colours in that order. If the CNF had a model, choosing one of the
assigned colours per vertex would give a proper colouring.

From this directory, run the following with Python 3 and the same
[`lrat-check` from drat-trim](https://github.com/marijnheule/drat-trim)
used for the other four-colour lower bound.

```sh
python3 augmented_cnf.py > four-colour.cnf
lrat-check four-colour.cnf four-colour-refutation.lrat
python3 augmented_cnf.py --check-five-colours five-colour-model.txt
```

The LRAT checker prints `c VERIFIED`. The SHA-256 digest of the generated
CNF is `c0a746821aee10de4233b83924d0a410eec90ae1db3f2e4cc77d07ba7e72cd43`.
The checked five-colour model gives the matching upper bound for this finite
hypergraph. Its digits are in order of increasing vertex value.

## Transfer to positive integers

Let $\mathcal S$ be the family of sets of distinct positive coordinates
of all solutions $x+14y=2z$ with $x,y\ge0$ and $z>0$. This family is
closed under multiplication by a positive integer. The finite certificate
shows that every four-colouring of the positive integers contains a
monochromatic member of $\mathcal S$.

Apply Golowich’s Corollary 2.3 with $q=2$ and $M=14$. It gives
$B\in\mathcal S$ and $d>0$ such that $2d$ and all the shifts
$b+jd$ for $b\in B$ and $0\le j\le14$ have the same colour.
Choose a solution whose positive coordinates form $B$.
[Golowich, Corollary 2.3](https://arxiv.org/pdf/1404.3384)

- If $x,y>0$, the solution already has the required colour.
- If $x=0$, then $14y=2z$. The positive triple $(2d,y,z+d)$ has that colour
  and satisfies the equation.
- If $y=0$, then $x=2z$. The positive triple $(x,2d,z+14d)$ has that colour
  and satisfies the equation.

Thus the equation is 4-regular. The finite five-colour model leaves open
whether it is 5-regular. In particular, the maximum element 2000 of $V$ bounds
the support of the augmented certificate. The transfer uses positive integers
outside that support and gives no numerical four-colour Rado number here.

The Lean formalization reconstructs every used clause as an ordinary proof and
checks the positive-integer transfer. The final theorem states
`5 ≤ minColours ![1, 14, -2]`.
[FourteenLower/Bound.lean](../../../TruthMines/RadoBoundedness/FourteenLower/Bound.lean)

## Five consecutive blue terms

Suppose a red set avoids positive solutions and meets every dilation of the
five weights $(16,56,196,686,2401)$. Colour $n$ by an index $i$ for which
the $i$th weight times $n$ is red, giving priority to the first index.
A monochromatic solution would scale by one weight to a red solution.
The dilation-limit theorem therefore supplies a colouring avoiding augmented
solutions, and its first colour still meets every five-term progression.
[Transfer of the covering condition](../../../TruthMines/RadoBoundedness/FourteenLower/WindowModel.lean)

The certificate `five-window.rup` rules out this augmented red set. Its
16,154 negative clauses are genuine equation instances. Its 432 positive
clauses require at least one red vertex in a five-term progression. The
34,696 derived clauses end with the empty clause. Lean verifies the arithmetic
of each input and reconstructs every propagation step. The SHA-256 digest is
`7599b15e1957a591517bd1663543d86952d8f999309b601bfb2c5d7d1e2de752`.
Rebuild the proof with `lake build TruthMines.RadoBoundedness.FourteenLower.Window`.
[Certificate reader](../../../TruthMines/RadoBoundedness/FourteenLower/WindowReplay.lean) ·
[Theorem and six-term example](../../../TruthMines/RadoBoundedness/FourteenLower/Window.lean)
