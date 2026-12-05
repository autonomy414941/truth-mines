# Finite certificates for ordinary permanental dominance

Let $A$ be a complex Hermitian positive semidefinite matrix of order $n$.
The target inequality is $I_\lambda(A)=d_\lambda(A)/f^\lambda \le
\operatorname{per}(A)$ for a partition $\lambda$ of $n$.

The certificates and the families of Pate and Li prove the inequality
for all 231 partitions at order 16 and for 384 of the 385 partitions at
order 18. The order-18 exception to this proof is $(3,3,3,3,3,3)$.
The results concern ordinary immanants of $S_n$.

[Yinjie Li's preprint](https://arxiv.org/abs/2609.13412v1) establishes the
ordinary result through order 15. [Yair Lavi's status page](https://yair-lavi.com/mincs-list/conjecture-42/)
reports the result through order 17 and reports low-rank results at higher
orders, including $(4,4,4,3,3)$ at order 18. The order-16 certificate is
an independent reproduction of a publicly reported case. The order-18
proofs here hold for every Gram rank. [McBee's order-6 preprint](https://hexagonmath.org/pdf/2611.01309v1)
treats the subgroup version, which asks for a different set of inequalities.

## Certificate coverage

The verifier seeds the literature closure with Pate's partitions having
at most three parts greater than two, or four such parts with the second
and third equal. It also seeds the three families in Li, Theorems
1.2–1.4. It closes under Pate's node move from row $i$ when
$\lambda_i>\max(1,\lambda_{i+1})$, taking $\lambda_{i+1}=0$ at the end.
Each move increases the number of singleton rows by one or two.
The sources are [Pate's family theorem](https://doi.org/10.1016/S0024-3795(99)00035-X),
[Pate's node move theorem](https://doi.org/10.1112/jlms/s2-46.1.65),
and [Li, §2.2](https://arxiv.org/html/2609.13412v1#S2.SS2).

The closure leaves four partitions at order 16 and eighteen at order 18. The files
`certificate.json` and `order-eighteen.json` give inequalities for all four
remaining order-16 partitions and seventeen of the remaining order-18
partitions.

Each identity expresses $I_{(n)}-I_\lambda$ as a nonnegative rational
combination of rows from the following list. A row is the coefficient
vector of an inequality in the normalized immanants.

- `PDC` uses one of the partitions in the literature closure. `Pate` uses
  an outer box move to a new singleton row. `Schur` uses the determinant
  lower bound, and `nonneg` uses the nonnegative determinant.
- `Branch` uses Li, Theorem 1.6. Given the partition $\beta$ and the
  content $c$ of the removed box, its coefficient at an addable child
  $\nu$ is $f^\nu/(c(\nu/\beta)-c)$.
- `central` uses Li, Proposition 4.1 and equation (10). For two block
  characters and $k$ paired swaps, it sums the product of the two
  block characters and the character of the swapped product over the two
  block permutations. This drops a common positive factor. At $k=1$
  the trace vector is divided by its positive integer gcd as well.
  Multiplication by $f^\nu$ converts the row to normalized coordinates.
  For nonnegativity, project the two blocks of the Gram tensor before
  taking the partial-swap expectation. This expectation is the trace of
  the product of the two reduced positive semidefinite operators.
  Averaging over permutations of the tensor positions preserves the
  inequality and gives the character coefficients.

The verifier reconstructs the character sums using Murnaghan–Nakayama.
To count the swapped products, it records the successor of every marked
label, the lengths of the runs between marks, and the unmarked cycle type
$r$. Once those records are prescribed for a block of size $p$, there
are $(p-k)!/z_r$ choices, where $z_r$ is the centralizer size for the
unmarked cycle type. The swap interchanges the starting marks of the two
blocks, so their successor records and run lengths determine the mixed
cycle lengths. This avoids expanding a factorial number of permutations.

## Replay

```sh
python3 -E -B -O experiments/lieb-permanental-dominance/verify.py
```

The verifier uses only the Python standard library. It recomputes the
literature closure, each witness, and every coefficient of each identity
with exact integers and rationals. The witness theorems above are the
mathematical inputs. The default replay also checks that a missing
target, a negative multiplier, an altered multiplier, an invalid
literature witness, and booleans in integer fields are rejected for each
order. Use `--order 16` or
`--order 18` to check one order.
