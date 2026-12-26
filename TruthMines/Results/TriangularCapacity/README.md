# Shannon capacity of triangular graphs within an inverse-linear error

For every $n\ge 1$, the triangular graph $T_n$, the line graph of
$K_n$, satisfies

$$\frac n2-\frac{128}{n}\ \le\ \Theta(T_n)\ \le\ \frac n2.$$

The theorem [triangular_capacity](Solution.lean) (stated in [Statement.lean](Statement.lean)) uses the existing
[strong-power definition of Shannon capacity](../../Core/Combinatorics/StrongProductCapacity.lean).
Its vertices are the two-element subsets of an $n$-set. Two distinct
pairs are adjacent precisely when they intersect. The volume bound is
exact for even $n$. The new estimate concerns the additive gap for
large odd $n$. The constant 128 is chosen for a uniform induction.

## Context and comparison

[Mathew, Östergård and Popa](https://doi.org/10.37236/3214) study this
problem as packing products of two-element sets. They give a slicing
bound, a width extension and lower bounds from small powers. No fixed
power can give a vanishing additive error for odd widths. Every line
must miss a point, so the rate at length $k$ is at most
$(n/2)(1-1/n)^{1/k}$.

Since $C_n$ is induced in $T_n$, the limit theorem of Bohman for odd
cycles also implies $n/2-\Theta(T_n)\to 0$. See
[Buys, Polak and Zuiddam, Theorems 1.1–1.2](https://arxiv.org/abs/2506.14654)
for the limit and its extension to fraction graphs. For a quantitative
benchmark the elementary cyclic-sum construction and adjoining pairs
give an $O(1/\log n)$ error. Indeed take $k=\lfloor\log_2(n/2)\rfloor$
and $v\le n$ largest with $v=1\bmod 2^k$. Use starting points in
$(\mathbb Z/v)^k$ whose sum is a multiple of $2^k$ in $[0,v-2]$.
Allow the shifts $1,2,4,\ldots,2^{k-1}$ on successive axes. The sum
decodes the starting level and every shift bit. The rate is at least
$(v/2)(1-1/v)^{1/k}\ge v/2-1/k$, and the extra $(n-v)/2$ pairs
can be used in disjoint regions.

The estimate here improves the order to $O(1/n)$. It advances the
two-subset case of the Kneser normalization question in
[Luchnikov, Wittebol and Zuiddam, §10, problem (2)](https://arxiv.org/abs/2512.05357).
Indeed $T_n$ is the complement of the Kneser graph on pairs. In their
confusability convention all spectral values lie between Shannon
capacity and the fractional clique cover bound $n/2$ for $n\ge4$.
The precise capacity at odd widths and exact Kneser normalization
remain open. The construction uses arbitrary pairs and gives no such
inverse-linear bound for the cycle itself.

## A recursion on layers

Write the alphabet as $2q+1$ letters, where $q$ is a power of two.
An ordinary letter consists of a vector in a binary vector space $V$
of size $q$ and an extra bit. There is also one exceptional letter.
Take $d=16$ coordinates in a block and choose distinct $c_1,\ldots,c_d$
in $V$.

1. For each position $i$ and every choice of vectors in the other
   positions, allow both bits in those other positions. In position
   $i$ pair the exceptional letter with the unique bit-zero letter
   making the vector sum $c_i$. This gives $dq^{d-1}$ disjoint boxes.
   It covers every word with exactly one exceptional letter.
2. Fix a bit pattern $b$ in the ordinary part. A sum is available
   unless it is $c_i$ for some zero bit of $b$. There are
   $m_b=q-\#\{i:b_i=0\}$ available labels.
3. **Any two distinct available sum layers tile jointly.** If the
   difference of their labels is $h$, toggle $h$ independently at
   each position. The sum changes by either zero or $h$. Each orbit
   is a full box, and there are $(q/2)^{d-1}$ orbits. This flexibility
   lets us use a code on the pairs of available labels. Different
   codewords have disjoint layers somewhere. For a fixed codeword,
   choose one orbit independently in each block. This multiplies
   the rate for $T_{m_b}$ by $(q/2)^{d-1}$.
4. Add the rates of all disjoint regions. This operation is justified
   in [Mixing.lean](Mixing.lean) for codes with at least $c r^k$ words
   at every length $k$, for a fixed $c>0$. Assign positions arbitrarily
   to regions, use one code per region on its assigned positions and
   sum over the assignments. The product of the finitely many constants
   is independent of the length. [Blocks.lean](Blocks.lean) handles
   incomplete blocks. [Capacity.lean](Capacity.lean) proves directly
   that each such rate is at most Shannon capacity.

If the smaller alphabets admit rates $m_b/2-e$, complementary bit
patterns give the following total block rate:

$$dq^{d-1}+(q/2)^{d-1}\sum_b (m_b/2-e)
  =q^{d-1}(q+d/2-2e).$$

For odd $n>256$ choose $q$ largest with $2q+1\le n$. Then
$64\le q$, $n\le4q$, and $m_b\ge q-16$. Strong induction gives
$e=192/q$ as a common admissible error. The elementary estimate

$$(q+1/2-32/q)^{16}\le q^{15}(q+8-384/q)$$

now gives the desired rate, after adjoining the remaining letters
in disjoint pairs. Smaller widths and even widths use a matching.
