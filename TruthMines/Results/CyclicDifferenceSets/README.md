# Cyclic difference sets excluded by quotient moments

[Statement.lean](Statement.lean) (claims and [Statement/Certificates.lean](Statement/Certificates.lean) witnesses) and [Solution.lean](Solution.lean) (via [Exclusions.lean](Exclusions.lean)) prove nonexistence in the cyclic group for **2,225 distinct parameter triples**. The first six are
$(3991,1330,443)$, $(5317,1329,332)$, $(6231,1246,249)$,
$(6245,1561,390)$, $(6559,1093,182)$ and $(6799,2266,755)$.

For every $(v,k,\lambda)$ in `parameters`, `no_cyclic_difference_set` rules out
a $k$-element subset of $\mathbb Z/v\mathbb Z$ in which each nonzero element
occurs exactly $\lambda$ times as an ordered difference. Lean checks the list
length, absence of duplicates and the parameter identity
$k(k-1)=\lambda(v-1)$. The proof includes the multiplier step.

## External scope

Each row is marked **Open** for the cyclic group in the
[La Jolla repository at e936aab](https://github.com/dmgordo/difference-sets/tree/e936aaba9374a96feb02fb2c1e8e5b68b135c421)
and **undecided** in the [GSI-R-0024 survey](https://generalised.si/research/difference-set-table).
Removing these triples from that survey's 22,359 undecided cyclic rows leaves
20,134 rows outside this result. The comparison is with these fixed data sets.
Table status alone cannot establish priority for individual rows.

Of the exclusions, **1,015** have the Hadamard parameters
$(4n-1,2n-1,n-1)$ relevant to the Song–Golomb conjecture. The **154** with
$v<100000$ also occur as open in the [GSI-R-0019 ledger](https://generalised.si/research/cyclic-hadamard-difference-sets).
The first is $(10587,5293,2646)$. The conjecture in general remains open.
The conclusions here concern cyclic groups only.

## Argument

Write $n=k-\lambda$ and assume $n$ is prime and $\lambda<n$.
[PrimeMultiplier.lean](PrimeMultiplier.lean) computes the coefficients of
$D^{n}D^{(-1)}$ in the group algebra over $\mathbb F_n$, with $D^{(-1)}$
denoting reflection. Frobenius gives the mixed counts of $nx-y$.
They are all congruent to $\lambda$ modulo $n$. Their sum is $k^2$,
so some count exceeds $\lambda$ and must equal $k$. Thus $x\mapsto nx-u$
preserves the set for some $u$.

Take $v=sq$ with $q$ prime, $\gcd(s,q)=\gcd(s,k)=1$, and let $n^e$ be
$1$ modulo $s$ and have multiplicative order $h>1$ modulo $q$.
[Quotient.lean](Quotient.lean) applies the Chinese remainder theorem.
Summing first coordinates shows the translation on $\mathbb Z/s\mathbb Z$
in the iterated affine map is zero. On each fiber the map has one fixed
point. The product of nonzero displacements from that point is unchanged
by multiplication of every displacement by $n^e$. Hence the fiber sizes satisfy

$$
x_i=h j_i+\epsilon_i,\qquad \epsilon_i\in\{0,1\},\qquad
\sum_i x_i=k,\qquad \sum_i x_i^2=n+q\lambda.
$$

The last identity counts differences in the kernel of the projection.
[MomentGap.lean](MomentGap.lean) retains the integrality of a second
moment of the orbit counts. For $r=ht$, put $d_i=j_i-t$ and $A=\sum_i d_i^2$.
Then

$$
E=n+q\lambda+sr(r+1)-(2r+1)k
=\sum_i(x_i-r)(x_i-r-1)
=h^2 A+h\sum_i(2\epsilon_i-1)d_i.
$$

Since $|d_i|\le d_i^2$ and $d_i^2\equiv d_i\pmod 2$, we need

$$
h(h-1)A\le E\le h(h+1)A,\qquad
(k+sr+hA)\bmod 2h\le s.
$$

The remainder is congruent to $\sum_i\epsilon_i$. Also,
$(x_i-r-1)(x_i-r-h)\ge0$ because no allowed size is strictly between
$r+1$ and $r+h$. Summing gives $E\ge h(k-s(r+1))$.

| First failed condition for the supplied witness | Triples |
| --- | ---: |
| No integer $A$ fits the interval bounds | 1,999 |
| Only one $A$ could fit and its remainder exceeds $s$ | 24 |
| The spacing bound fails | 202 |

For $(3991,1330,443)$ take $(s,q,e,h,t)=(13,307,3,17,6)$.
Then $E=816$ and $272A\le816\le306A$ forces $A=3$.
The remainder is $21>13$. For $(6799,2266,755)$ take
$(s,q,e,h,t)=(13,523,3,29,6)$. Now $870<1392<1624$, so $E=1392$
falls strictly between the intervals for $A=1$ and $A=2$.
In 543 of the 1,999 interval exclusions the gap index is positive.

## Relation to previous work

The multiplier and quotient methods are classical. See
[Baumert and Gordon](https://arxiv.org/abs/math/0304502) for cyclic difference
sets and [Gordon, Theorem 3](https://arxiv.org/pdf/2007.07292#page=3)
for an orbit-count obstruction. Gordon counts $a$ orbits of size $h$ and
$f$ singletons and requires

$$
k=ah+f,\qquad f(f-1)\le\lambda(s-1),\qquad ah(h-1)\le\lambda(q-1).
$$

`orbit_count_comparison` verifies explicit positive solutions with
$f\le s$ and $ah\le s(q-1)$ for **every** recorded split. In selecting
rows, the reproduction script also checks these inequalities at every
coprime prime split with nontrivial action, using $e=\operatorname{ord}_s(n)$.
This additional screening is independent of the Lean proof of nonexistence.

[Kumar, GSI-R-0019, case 9423](https://generalised.si/research/cyclic-hadamard-difference-sets)
already combines the same fiber residues with a quadratic centered at
174 and 175, listing possible small summands for that case.
Here the interval and parity constraints apply uniformly, including gaps
above the first positive interval. They rule out parameters left undecided
by the subsequent survey without enumerating quotient images.

## Verification and reproduction

From the repository root run

```sh
lake build TruthMines.Results.CyclicDifferenceSets.Solution
python3 -B tools/verify_lean.py --compiled TruthMines/Results/CyclicDifferenceSets/*.lean TruthMines/Results/CyclicDifferenceSets/Statement/Certificates.lean
```

[Certificate.lean](Certificate.lean) checks primality, coprimality,
the multiplier power, the exact order using its supplied prime factors,
and the failed inequalities. `Certificate.sound` turns each successful
check into nonexistence. All witness reductions use `decide +kernel`.

To reproduce the search separately, save
[ds.json](https://raw.githubusercontent.com/dmgordo/difference-sets/e936aaba9374a96feb02fb2c1e8e5b68b135c421/ds.json),
[cyclic_open.csv](https://generalised.si/files/difference-set-table/data/cyclic_open.csv) and
[ledger.csv](https://generalised.si/files/cyclic-hadamard-difference-sets/data/ledger.csv)
in the same directory and pass that directory to

```sh
python3 -E -B -O TruthMines/Results/CyclicDifferenceSets/reproduce.py DATA_DIRECTORY
```

The script checks SHA-256 digests, searches the undecided rows, checks the
source statuses and compares the complete ordered witness list with the Lean
source. It tries the two adjacent multiples of $h$ around the mean fiber
size. The search makes no completeness claim about other choices of parameters
or methods. Lean requires neither Python nor the external data files.
