# A uniform bound for book Ramsey numbers at gap four

A book $B_a$ consists of $a$ triangles sharing an edge. On a given red
edge the number of available pages is the number of common red neighbours
of its endpoints. The same definition applies in blue.

[Solution.lean](Solution.lean) (claims in [Statement.lean](Statement.lean)) proves two results in `TruthMines.Results.BookRamsey`.

* `gap_four` gives $R(B_a,B_{a+4})\le 4a+9$ for every positive integer
  $a\ne 66$. For example, $R(B_9,B_{13})\le 45$.
* `gap_four_iff` characterizes all counterexamples on $4a+9$ vertices.
  Colouring the edges of a simple graph $G$ red and its nonedges blue
  avoids both books if and only if $a=66$ and
  `G.IsSRGWith 273 136 65 70`. Thus the bound at $a=66$ is equivalent
  to nonexistence of this strongly regular graph. Its existence is marked
  unknown in [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab251-300.html)
  and is left open here.

## Comparison

The classical Rousseau–Sheehan bound gives $4a+10$ at this gap
([Chen, Lin and You, Theorem 1](https://arxiv.org/pdf/2103.05814#page=1)).
The [Leaps in Bounds gap-three and gap-four proof](https://github.com/daniel-munro/leaps-in-bounds/blob/23affb42e8931919f3fd8fb55c8f5c6eae10157e/formal/LeapsInBounds/Proofs/BookRamseyGap34.lean)
obtains $4a+9$ at gap four for even $a\ge 2$ when $4a+25$ has an odd
prime divisor other than 17. Separate proofs cover, for example,
[$a=5$](https://github.com/daniel-munro/leaps-in-bounds/blob/23affb42e8931919f3fd8fb55c8f5c6eae10157e/certificates/book-ramsey/book-ramsey-5-9-upper-29.yml)
and [$a=7$](https://github.com/daniel-munro/leaps-in-bounds/blob/23affb42e8931919f3fd8fb55c8f5c6eae10157e/certificates/book-ramsey/book-ramsey-7-11-upper-37.yml).
The advance here is the uniform treatment of all odd $a$ and the reduction
of the even exceptions to the single graph problem above. Related work
at gap two includes [Kalfus and Lidický](https://arxiv.org/abs/2606.05629)
and [Dai and Lin](https://arxiv.org/abs/2606.07214).

## Proof guide

Suppose an avoiding colouring exists on $N=4a+9$ vertices.
[Books.lean](Books.lean) assigns each vertex a deviation
$y_i=\deg_{\rm red}(i)-(2a+3)$. Let $M$ have signs $+1$ for red and
$-1$ for blue, with diagonal $2+2y_i$. Let $D_{ij}$ count the unused
pages up to the cap of $a-1$ in red and $a+3$ in blue, with $D_{ii}=0$.
Writing $J$ for the all-ones matrix, direct counting gives

$$
M\mathbf 1=4y,\qquad
M^2=NI+4\operatorname{diag}((1+y_i)^2)-J-4D.
$$

### Rigidity without enumerating degree sequences

Set $d=D\mathbf 1$, $T=\sum_i|y_i|$, $Y=\sum_i y_i$ and $Q=\sum_i y_i^2$.
[Defects.lean](Defects.lean) computes $\|My\|^2$ in two ways, using
$(My)_i=(1+y_i)^2-d_i$ and the displayed square. The lemma
`conservation` rearranges the difference into

$$
\sum_i \operatorname{loss}(T,y_i,d_i)
+2\sum_{i,j}D_{ij}(y_i-y_j)^2
=-(N+2T-3)(Q-T)-(T-Y)(T+Y).
$$

The row bound $d_i+y_i^2\le T+1-|y_i|$ makes every loss nonnegative.
The right side is nonpositive by integrality. Equality forces all
nonzero deviations to have magnitude one and the same sign, and
$D_{ij}=0$ across distinct degree classes.

[Profiles.lean](Profiles.lean) uses $M M^2=M^2 M$ to show that either
all $y_i=1$ and $D=0$, or all $y_i\in\{0,-1\}$. In the second case
put $q=T+1$ and $B=\{i:d_i=q\}$. The size identity becomes
$N+4=|B|q+(q+1)^2$.

### Why the exceptional block is empty

Restrict $M,D,J$ to $B$ and write $b=|B|$, $L=N+4$.
Now $M\mathbf 1=(1-q)\mathbf 1$, $D\mathbf 1=q\mathbf 1$, and
$(M^2+4D+qJ)D=LD$. Choose $r$ independent columns of $D$ spanning its
column space and collect them in $X$. [Projection.lean](Projection.lean)
and [Block.lean](Block.lean) use the orthogonal projection $P$ onto
this space to get

$$
Lr-qb=\operatorname{tr}(M^2P)\le \operatorname{tr}(M^2)=b(b+3).
$$

Every row of $X$ is nonzero, so $qr\ge b$. The trace bound excludes
$qr\ge b+1$. Thus every row of $X$ has exactly one entry equal to one,
and all other entries vanish. The principal submatrix of $D$ on the
chosen indices is symmetric with zero diagonal and row sums one, so
$r$ is even.

Since $XX^\top=qP$, the sum of squares of $MX$ equals $q(Lr-qb)$.
This attains the sum of the entrywise bounds $(q+X_{ij})^2$.
Consequently every entry of $MX-X$ is $\pm q$. Its row sums are $-q$,
so any row forces $r$ odd. This proves $B$ empty.

### The two trace obstructions

[Regular.lean](Regular.lean) gives a common multiplicity test for symmetric
integer matrices $S$ with $S^2=(N+w^2)I-vv^\top$, $Sv=wv$ and
$v_i\in\{1,-1\}$. Replace the eigenvalue on $v$ by $-\sqrt{N+w^2}$ and
take the trace of the projection onto the positive eigenspace. It follows
that $\operatorname{tr}(S)-w$ is an integer multiple of $\sqrt{N+w^2}$.

* In the regular case use $S=M$, $v=\mathbf 1$, $w=4$. Then
  $\sqrt{N+16}$ is an odd integer dividing $4(N-1)$, hence divides 17.
  This forces $N=273$.
* In the other case [Irregular.lean](Irregular.lean) shows that the
  vertices with deviation $-1$ form a red clique with exactly one unused
  page on each internal pair. All other pairs have zero unused pages.
  Taking $S=M-2yy^\top$, $v=\mathbf 1+2y$ and $w=2$ gives the test
  above. Now $\sqrt{N+4}=T+2$ divides $2N-4T-2$ and hence divides 2,
  which is impossible.

Finally, in the regular case the red degree is 136, with 65 red pages
on every red edge and 69 blue pages on every blue edge. Counting the
union of two red neighbourhoods converts the latter to 70 common red
neighbours on nonedges. The complement count also proves the converse.

## Verification

```sh
lake build TruthMines.Results.BookRamsey.Solution
python3 -B tools/verify_lean.py --compiled TruthMines/Results/BookRamsey/*.lean
```
