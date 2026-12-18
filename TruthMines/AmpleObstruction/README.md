# An ample class without a representation map

Chalopin, Chepoi, Moran and Warmuth ask whether every ample class admits a representation map in [Section 1.1.3](https://arxiv.org/pdf/1812.02099#page=2) of [*Unlabeled sample compression schemes and corner peelings for ample and maximum classes*](https://doi.org/10.1016/j.jcss.2022.01.003), JCSS 127 (2022), 1–28.

**The answer is no.** In [Counterexample.lean](Counterexample.lean),
`TruthMines.AmpleObstruction.exists_ample_without_representation` gives a nonempty finite binary class $C\subseteq 2^X$ with
$|C|=|\operatorname{Sh}(C)|$ for which every bijection $r:C\to\operatorname{Sh}(C)$ has two distinct rows $x,y$ agreeing on $r(x)\cup r(y)$.

Here $\operatorname{Sh}$ is mathlib's `Finset.shatterer`. The definition `Represents` in [Recovery.lean](Recovery.lean) uses exactly the union condition (R1) in Theorem 6.1 of the paper. Values of $r$ outside $C$ are immaterial. The theorem leaves open whether every ample class has an unlabeled compression scheme of size VC. In general such a scheme can send unshattered sets and its predictions need not belong to $C$.

## How to force a relative obstruction

Call a set of coordinates a *mask*. A cube through $x$ with mask $S$ consists of all rows agreeing with $x$ outside $S$. We prove ampleness by showing that for each mask there is either such a cube in the class or a missing trace on the mask. This condition is preserved by complementation, exchanging the two alternatives and complementing the mask. Applying Pajor's inequality to both classes gives the required cardinal equality.

The inverse $S\mapsto x_S$ of a representation map on $C$ satisfies two useful properties.

1. The cube through $x_S$ with mask $S$ lies in $C$.
2. For $S\ne T$, the rows $x_S,x_T$ differ somewhere on $S\mathbin{\triangle}T$.

[Recovery.lean](Recovery.lean), [Faces.lean](Faces.lean) and [Inverse.lean](Inverse.lean) derive these consequences of Theorem 6.1 from (R1). For each observation domain, the rows whose codes lie in the domain give distinct traces by (R1). Pajor's inequality on the projection shows they exhaust its traces. Now fix all coordinates outside $U$ to obtain a face. For any $S$ shattered within the face, exactly $2^{|S|}$ rows there have $r(x)\cap U\subseteq S$, by recovery on $S\cup U^c$. Subtracting the counts for proper subsets gives multiplicity one for $r(x)\cap U=S$. Pajor's inequality on the face leaves no further rows. Take $U=r(x)$ in the face through $x$ to get property 1, and take the smallest face containing two rows for property 2.

For ample $D\subseteq A$, consider just the masks in
$\operatorname{Sh}(A)\setminus\operatorname{Sh}(D)$. A *relative table* assigns a row $p_S$ to each of these masks, subject to three requirements.

* The cube through $p_S$ with mask $S$ lies in $A$.
* No row of $D$ agrees with $p_S$ on $S$.
* If two masks differ at just one coordinate, their assigned rows disagree there.

If a table satisfying properties 1 and 2 on $A$ sends all masks of $\operatorname{Sh}(D)$ into $D$, restricting it to the remaining masks gives a relative table. Indeed, on domain $S$ the entries for masks of $\operatorname{Sh}(D)$ contained in $S$ already cover the projection of $D$, again by separation and Pajor's inequality. See [Inside.lean](Inside.lean).

A failure of this extension property alone would leave room for a different representation map. To force the property, put $m=|\operatorname{Sh}(D)|>0$, take $|I|=m+1$, and form

$$C=\{x\in A^I : |\{i : x_i\notin D\}|\le 1\}.$$

Its shattered masks are given by the same construction applied to $\operatorname{Sh}(A)$ and $\operatorname{Sh}(D)$. Two exceptional components would allow two missing traces to be prescribed at once. In the other direction, take a product of cubes, which also proves ampleness.

Suppose $C$ has a representation map. At any point of the grid $\operatorname{Sh}(D)^I$ its inverse can have at most one component outside $D$. Mark the coordinate line in that direction if such a component exists. There are $(m+1)m^m$ lines counted with their directions and only $m^{m+1}$ points. Pick an unmarked line. Vary that component over **all** of $\operatorname{Sh}(A)$ and read the output in the same component. Properties 1 and 2 descend to this table, since the varying masks have symmetric difference confined to that component. On the original line every output there belongs to $D$. Thus a representation of $C$ would give a relative table for $(A,D)$. See [Fibers.lean](Fibers.lean), [Line.lean](Line.lean) and [Transfer.lean](Transfer.lean).

## Two copies of a forced bit

The seven coordinates are $L=\{0,1,2\}$, a central coordinate $3$, and $R=\{4,5,6\}$. As usual bit $i$ has weight $2^i$. Use the following disjoint classes.

~~~text
D₀ = {1,5,17,33,49,51,58,59,65,68,69,71,76,81,84,85,87,92,113,114,
      115,116,117,118,119,122,123,124,126}
F₀ = {18,22,26,28,29,30,31,34,35,38,39,46,47,50,54,62,63,77,79,93,
      94,95,97,99,101,103,109,111,127}
~~~

[Gadget.lean](Gadget.lean) checks a cube or a missing trace at each mask. Each row of $D_0$ is nonzero on $L$, and each row of $F_0$ is nonzero on $R$.

In any relative table for $(F_0^c,D_0)$ the row at mask $7$ must have central bit zero. Here is the full implication chain. At mask $S$, a candidate $v$ must have its trace on $S$ missing in $D_0$, and its trace outside $S$ missing in $F_0$. The witness column gives one candidate, establishing membership of the mask in the required difference. The implication holds for **every** candidate.

| Mask | Witness | Input bit | Forced bit |
| ---: | ---: | :---: | :---: |
| 7 | 0 | 3 = 1 | 6 = 0 |
| 71 | 0 | 6 = 1 | 2 = 0 |
| 67 | 0 | 2 = 1 | 4 = 0 |
| 83 | 40 | 4 = 1 | 1 = 0 |
| 81 | 0 | 1 = 1 | 5 = 1 |
| 113 | 8 | 5 = 0 | 0 = 0 |
| 112 | 96 | 0 = 1 | 3 = 1 |
| 120 | 8 | 3 = 0 | 6 = 1 |
| 56 | 40 | 6 = 0 | 2 = 0 |
| 60 | 72 | 2 = 1 | 4 = 0 |
| 44 | 8 | 4 = 1 | 1 = 0 |
| 46 | 66 | 1 = 1 | 5 = 0 |
| 14 | 8 | 5 = 1 | 0 = 0 |
| 15 | 0 | 0 = 1 | 3 = 1 |

Each next mask toggles the forced coordinate, so its input bit must be the opposite value. The last step returns to mask $7$ with bit $3$ equal to zero, contradicting the starting value one. [Constraints.lean](Constraints.lean) and [Forcing.lean](Forcing.lean) check this with kernel reduction over seven-bit words.

Now identify the two central coordinates of two copies, reversing the central **label** in the second copy. Mask membership is never reversed. On these thirteen coordinates form $D$ as the union of the following sets.

* Both $L$ triples are nonzero and at least one $R$ triple is zero.
* One copy reads as a row in $D_0$ and all six private bits of the other copy are zero, in either order.

Form $F$ by interchanging $L$ and $R$ and using $F_0$ in place of $D_0$. Membership in both would force a row in both base classes. Set $A=F^c$.

To check ampleness of $D$, suppose a shattered mask contains an entire $L$ triple. Setting this triple to zero forces the corresponding $R$ triple to zero, so the mask misses that $R$ entirely. The remaining mask on the other copy is shattered by $D_0$. Lift a cube there by leaving the first $L$ free and keeping its $R$ zero. If neither $L$ is fully observed, fix an unobserved bit in each to one. Some $R$ must be entirely unobserved, since otherwise the all-ones trace is impossible. Fix that $R$ to zero to get a cube. The same proof applies to $F$.

Finally lift masks in either copy by adding the whole $L$ of the other copy and none of its $R$. A missing trace in $D_0$ lifts by prescribing zero on that other $L$. A missing trace in $F_0$ on the complement lifts by prescribing zero on the other $R$. Conversely, if the projected candidate matches a row of $D_0$ on the original mask, keep the other $L$ as in the candidate and set the other $R$ to zero to obtain a forbidden match in $D$. Interchange the triples for $F$. Thus a relative table for $(A,D)$ would induce one for each base copy. Both lifts of mask $7$ are exactly the union of the two $L$ triples. Its assigned central label would have to read as zero in both copies, which is impossible. See [Gluing.lean](Gluing.lean), [JointAmple.lean](JointAmple.lean) and [Conflict.lean](Conflict.lean).

## Related work

Chalopin et al. prove the positive result for maximum classes and discuss extending representation maps across nested ample classes in Section 6.4. [Rubinstein and Rubinstein](https://arxiv.org/abs/2210.05455) give a sufficient cubical colour condition. [Zhou Xinyi](https://doi.org/10.5281/zenodo.25267382) obtains optimal compression for VC dimension at most three and studies Boolean constraints given fixed choices of lower-dimensional backgrounds. The bit implications here are inspired by that approach. The conflicting copies exclude **all** relative tables, and the product with at most one exceptional component removes the need to prescribe any part of a putative representation.
