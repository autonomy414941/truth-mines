# Latin tableaux of shapes with two part sizes

A Latin tableau of a Young diagram colours its boxes so that no colour repeats in a row or a
column. Its type is the partition formed by the sizes of the colour classes. Let $\alpha_r$ be
the largest number of boxes that $r$ colours can fill under this rule, and let
$\delta_r=\alpha_r-\alpha_{r-1}$. The Latin Tableau Conjecture of Chow, Fan, Goemans and
Vondrák says that a tableau of type $\mu$ exists exactly when $\delta$ dominates $\mu$.

`theoremA_at_most_two_part_sizes` proves the conjecture for every Young diagram whose rows
take at most two distinct lengths: the empty diagram, every rectangle $(a^p)$, and every shape
$(a^p,b^q)$. `theoremB_twoPart_iff` characterizes the types of Latin tableaux of shape
$(a^p,b^q)$ by the explicit conditions (C0)–(C5), and `twoPartConditions_iff_cdsDominates`
shows that these conditions are equivalent to $\delta\succeq\mu$. The closed form
`alpha_twoPart_eq` gives
$\alpha_k(a^p,b^q)=\min(pa+qb,\ p(a-b)+kb,\ ka,\ kp+qb,\ k(p+b),\ k(p+q))$.

## Proof

`cdsDominates_of_hasLatinTableau` proves necessity for every Young diagram. For sufficiency,
`block_lemma` reduces a tableau of a shape cut into rectangular blocks to per-colour block
counts with row and column budgets, and `koenig_matrix_decomp` (König's edge-colouring theorem
for bipartite multigraphs, proved from Hall's theorem) realizes the counts.
[Experiment and analytic proof](../../experiments/latin-tableau-conjecture/README.md)

## Verification

`Questions.lean` registers the general conjecture as open and Theorems A and B as proved for
`#frontier`. From the repository root, build and audit the package with

```sh
lake build TruthMines.LatinTableauConjecture.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json \
  TruthMines/LatinTableauConjecture/*.lean
```
