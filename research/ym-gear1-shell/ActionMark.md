# The square-root test LXXXIV. Changing the marked face in a stationary action average

We prove an integrated restriction using stationarity about **all** faces. On \(\mathbb Z^4\) consider SU(2) Wilson stationary links with \(0<S=\sum s_p\le12\pi^2/11,\ s_p=1-\Re P_p\) with half trace. At every vertex or four-cube center x put \(H_x=\frac12\sum_{p\sim x}s_p\). Thus \(H=U^2\) in LXXXIII. We have
\[
  \boxed{\quad
    \frac{\sum H_x^2}{\sum H_x} <
       \begin{cases}1.205218&\text{vertices},\\
                     1.318976&\text{four-cubes}.\end{cases}\quad}               \tag{1}
\]
Compare the .25 multiples of the four-corner bounds there, 1.2958355 and 1.4348315. The patch sizes are the same. Taking a single worst patch allows every occurrence of a given observable to be extremal with that choice of marked square. The extra restrictions below use the fact that all of these patches come from one field.

## 1. Two linear functionals

Write o for the reference square. Let \(\mathcal I(f)\) be \(6/S\) times the sum over translations, averaged over the 384 signed permutations, of the observable f of a transformed field. The group acts on the unit lattice by isometries, including the transport and orientation changes of faces. Use this functional **only on absolutely summable data**. In particular \(\mathcal I(s_i)=1\) for every face i, since each fixed plane is sent to each of the six planes with equal frequency. Define a probability average by
\[
                    {\cal P}(f)={\cal I}(s_o f).
\]
This is available even for bounded f. It samples each square in proportion to its action, using all frames about it. The unweighted sum \(\mathcal I(1)\) is never needed.

For a change of marked face taking i to o, first order the axes of i increasingly and follow by the complementary axes also increasingly. Use these as the new axes and shift its center to the reference center. Write \(j'\) for the new position of j. For a face j oriented at a given corner with smaller axis first let \(\epsilon_j\) be minus one if the change reverses this order, one otherwise. Thus for instance, writing \(v_j=\Im P_j\) in this convention at a common vertex,
\[
 \begin{split}
  {\cal P}(s_i s_j)&={\cal P}(s_{o'}s_{j'}),\\
  {\cal I}(s_i\,v_j\cdot v_k)
       &=\epsilon_j\epsilon_k{\cal P}(v_{j'}\cdot v_{k'}),\\
  {\cal P}(s_i\,v_j\cdot v_k)
       &=\epsilon_j\epsilon_k{\cal P}(s_{o'}\,v_{j'}\cdot v_{k'}).
 \end{split}                                                                 \tag{2}
\]
For pairs sharing a link, the common frame may use either endpoint by simultaneous conjugation. The signs in (2) are essential also when reducing a translated, unweighted pair modulo the stabilizer of the reference square. For scalar monomials with three or four factors use the least orbit representative over **all** choices of which factor to mark. This includes repeated factors. For the deficit on a three-face, six-step loop, changing which side of the cube is used to span it leaves the observable unchanged, as usual.

## 2. Integrating path matrices

Use the constraints on one marked square of LXXXIII with the same cutoffs, now under \({\cal P}\) and with (2). To couple these moments to unweighted stationarity, also generate the ordinary local comparison, at depths 1 throughout, with the same caps .50, 1.50, 5.24. There is no requirement that the central square be maximal in either system.

Write each unweighted entry as its vacuum value plus a centered contribution and apply \({\cal I}\) to the latter. Scalar products of s variables are reduced by marking one factor. For \(s_iD_e^2\), expand the square before this reduction. Here \(D_e=\sum_{j\supset e}s_j\). For \(s_i d_3\) with \(d_3\) the six-step trace deficit at a trihedral corner, use the corresponding marked deficit. The bare integrated deficit is bounded by 9, by the triangle inequality and Cauchy on three squares. The bare integrated \(v_j\cdot v_k\) is in \([-2,2]\) by \(|v_j|^2\le2s_j\). The code uses both choices of the first square in these pairs and identifies the results up to orientation. For the real part of a closed path of length n use vacuum value 1 and negative integrated deficit, identified under translation, signed axes, inversion and cyclic shift. Its magnitude is at most \(n^4\). Indeed commute steps of different axes to sort by axis and cancel on each line. Each swap costs the chord of a translated face and there are at most \(n^2\) swaps, so the bound follows by Cauchy. These arguments also prove absolute convergence. Products with a factor s are summable directly.

Keep all scalar equalities and only inequalities vanishing at the vacuum. For each positive matrix let A be its vacuum value and F its matrix of centered integrated entries. For \(A=0\) keep \(F\succeq0\). Otherwise the code checks \(b A_{ij}=A_{ir}A_{rj}\) with \(b=A_{rr}>0\). Project onto the kernel of A before integrating. The compressed matrix
\[
  \big[b F_{ij}-A_{ir}F_{rj}-A_{rj}F_{ir}+A_{ij}F_{rr}\big]_{i,j\ne r}
       \succeq0
\]
uses the columns \(\sqrt b(e_i-A_{ir}e_r/b)\). This proves positivity without taking the difference of two infinite volume terms.

## 3. Objective and proof

For either placement write \(A(i)\) for the four sites at face i. Interchanging the two incidence sums gives
\[
   {\cal P}\Big(\sum_{x\in A(o)}\sum_{j\sim x} s_j\Big)
    =\frac1S\sum_x(2H_x)^2
    =8\,\frac{\sum H_x^2}{\sum H_x}.
\]
The retained systems have 6,583 nonconstant columns, 1,022 equalities, 9,949 scalar inequalities and 3,082 positive matrices each. Integer dual replay as in LXX gives respectively the upper bounds
\[
 \frac{12052173650427583}{1250000000000000},\qquad
 \frac{52759022344465133}{5000000000000000}.
\]
Dividing by eight proves (1). The example in palmaudit checks the new reductions against the noncommuting stationary tetrahedron with its own constant action normalization and the action caps removed. It is an algebraic test only.

For instance with \(G=(8-\mathrm{Adj}_4)^{-1}\) the affine bound of LXXXIII (2) now gives
\[
    \frac{\langle H,G H\rangle}{\sum H}
      \le .063103\, (10.76685/2)+.164418\,\frac{\sum H^2}{\sum H}
      < \begin{cases}.53787,\\ .55658.\end{cases}
\]
Consequently \(|\sum H f|^2\le c\,\sum H\, E(f)\) for either stated constant c and finite-energy tests in the homogeneous Dirichlet completion. This concerns a fixed linear functional on tests. It cannot replace a uniform quadratic form estimate on all tests.

## 4. Reproduction

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `ActionMark.md` run

    python3 -E -B -O -W error marks.py

Use the argument `tail` to start from LXXIX. The two compressed integer files are markV.xz and markC.xz. No numerical optimization is used in verification.
