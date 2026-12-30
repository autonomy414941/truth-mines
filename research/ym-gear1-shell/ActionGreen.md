# The square-root test LXXXV. The Green energy of the action is below a half

In the situation of LXXXIV use
\[
 G=(8-\mathrm{Adj}_4)^{-1},\quad H_x=\tfrac12\sum_{p\sim x}s_p,\qquad
          s_p=1-\Re P_p
\]
on vertices or on four-cubes. For SU(2) stationary Wilson links on the full lattice with \(0<S=\sum s_p\le12\pi^2/11\), half trace, we get
\[
 \boxed{\qquad \frac{\langle H,G H\rangle}{\sum H}
    <\begin{cases}.477719&\text{vertices},\\ .490695&\text{four-cubes}.\end{cases}\qquad}       \tag{1}
\]
This improves the bounds .53787 and .55658 of LXXXIV. Equivalently the squared norm of the mass-normalized linear functional \(f\mapsto(\sum H f)/\sqrt{\sum H}\) on the homogeneous energy space satisfies (1). Equality of the two norms follows by using \(G H\) for the test, first by exhaustion. In particular the capacity of any finite set carrying a fraction q of the action density H is at least \(q^2\sum H\) divided by the corresponding constant in (1), using unit lower obstacles in the energy infimum.

## 1. Summing before applying the exterior maximum principle

Let \(A(p)\) be the four sites touching a square p. Put
\[
        B(p)=\sum_{x\in A(o),\, y\in A(p)}G(x-y)
\]
for a fixed reference square o. The change of marked face gives
\[
          8\,\frac{\langle H,G H\rangle}{\sum H}
                      ={\cal P}\left(\sum_p B(p)s_p\right) .                   \tag{2}
\]
Indeed \(\sum H=2S\), and expanding the energy gives \(1/4\) times the double sum over the two faces, weighted with both actions. The sum is absolutely convergent by boundedness of G. The averaging includes the axes and all signs.

Let \(P_j\) be the ball of radius j about o on the face graph, taking one step to any face on a common link or elementary three-cube. At a fixed orientation of p, use its four-dimensional translation lattice. A unit translation is a face graph step, through a common link in the plane and a common cube in a transverse direction. Every intersection \(A(p)\cap A(o)\ne\emptyset\) occurs in \(P_2\). This follows by going via two common signed rays, using a third axis where necessary, or by the incidence check in the program. Consequently B is harmonic in the translation variable outside \(P_2\), and tends to zero at infinity. Outside \(P_4\) the maximum is bounded by the largest value on \(P_5\setminus P_4\). Indeed all exterior neighbors of \(P_4\) belong to this shell. Apply this comparison to the **sum of all sixteen entries**, separately at each of the six orientations.

Each graph step changes the four corners by Hausdorff distance at most one. Thus even at depth five all distances used in B have lattice length at most seven. With the LXXXIII integer table of Green upper bounds in millionths, let \(b_p\) be the sum of these sixteen integers. On both lattices the maximum on the outer shell is 58974. Put \(d_p=\lceil b_p/250\rceil\) in the inner ball and t=236. Then
\[
 \frac{\langle H,G H\rangle}{\sum H}
   \le \frac{t\cdot 10.76685 - {\cal P}\big[\sum_{p\in P_4}(t-d_p)s_p\big]}{32000}.
\]
The tail charge is uniform. The inner coefficients can have either sign.

## 2. Integer bounds

Use the two marked systems of LXXXIV, changing only the objective. There are 73 orbits of inner faces per placement. The lower bounds on the bracket by integer sums of squares with boxed residuals are
\[
    -\frac{25492050714520191509}{2000000000000000},\qquad
    -\frac{131612475681694130649}{10000000000000000}.
\]
This proves (1). Positivity of \(G\) gives a bound on the energy of any source between zero and H with the same right-hand side before normalization. The proof uses the action average at the first face. It does not give \(H\le .5(8-\mathrm{Adj}_4)\) in form sense. The distinction matters for the non-Abelian remainder test.

In `research/ym-gear1-shell` on `fork/ym-gear1-shell-7d21` with `ActionGreen.md` run

    python3 -E -B -O -W error palgreen.py

Use the argument `tail` to start from LXXXIV. The new files markedGv.xz and markedGc.xz have integer witnesses for the two objectives. The Green table is rechecked in either mode.
