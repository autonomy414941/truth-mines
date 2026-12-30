# An absolute dilogarithm formula and its integral regulator at both odd group primes

Let
\[
 f(X)=X^5-2X^3-X^2+1,\qquad F=\mathbf Q(t),\quad f(t)=0,\quad \Im(t)>0 .
\]
Write \(V\) for the trace-zero part of \(h^0(\operatorname{Spec}F)\) over \(\mathbf Q\). This is the absolutely irreducible nonmonomial four-dimensional representation of \(S_5\). Complex conjugation is a transposition. In particular its \(L\)-function \(L(s,V)=\zeta_F(s)/\zeta(s)\) has a simple zero at \(-1\).

## Theorem

There is an explicit cycle \(\beta\) of 49 weighted cross-ratios in \(F(i)\), defined below, with
\[
 \boxed{\displaystyle
   L'(-1,V)=\frac{4}{31\pi}D(\beta),\qquad
   L(2,V)=-\frac{128\pi^6}{31\cdot4511^{3/2}}D(\beta).}                 \tag{1}
\]
Here \(D\) is the Bloch–Wigner dilogarithm, with the standard volume convention and \(\Im i>0\). The sign of \(D(\beta)\) is negative. In particular
\(\zeta'_F(-1)=-D(\beta)/(93\pi)\).

Via the Suslin map the cycle descends modulo torsion and powers of two to an element
\[
        B_F\in (K_3(\mathcal O_F)/{\rm tors})\otimes\mathbf Z[1/2].
\]
It is a **basis after completion at 3 and at 5**. These are the two odd primes dividing the order of \(S_5\). The 3- and 5-primary parts of \(K_2(\mathcal O_F)\) both vanish. With \(R_2\) the Beilinson regulator covolume normalized by the integral Betti lattice as in [Burns–de Jeu–Gangl–Rahm–Yasaki, §2](https://arxiv.org/abs/1909.09091), the rational quotient has
\[
        v_3\!\left(\frac{\zeta'_F(-1)}{R_2(F)}\right)=-1,\qquad
        v_5\!\left(\frac{\zeta'_F(-1)}{R_2(F)}\right)=0 .             \tag{2}
\]
These are precisely the odd-prime Bloch–Kato equalities at 3 and 5 for \(h^0(F)(-1)\). Equivalently, after removing the rational Tate summand, the absolutely normalized leading coefficient for \(V(-1)\) has **unit** ratio to the corresponding integral determinant at each of those primes. The weight-two regulator input is the actual \(K_3\) lattice. We use the integral trace sequence at 5, where the rational idempotent subtracting the mean need not act integrally.

The result concerns the absolute leading coefficient of a pure Artin motive at two primes. Formula (1) fixes the scale, including the integer 31. It does not imply integral ETNC over the entire noncommutative group ring of the splitting field. Other primes, the general pure-motive conjecture and the higher-weight analogues of (1) remain outside the result.

## Explicit element

The [data file](checks/cycle.py) gives 37 labeled quaternions and 49 quadruples \((w,a,b,c)\) of integers. Each label consists of four length-five coefficient lists, giving \(A,B,C,D_0\in\mathbf Z[t]\) in ascending powers. Put
\[
    M_g=\tfrac12\begin{pmatrix}
           A+iB&C+iD_0\\-C+iD_0&A-iB
         \end{pmatrix},\qquad P_g=M_g(2,1)^{\mathsf T}.
\]
Label zero is the identity. Write \([jk]=\det(P_j,P_k)\). The cycle and real value in (1) are defined by
\[
   z_{abc}=\frac{[0b][ac]}{[0c][ab]},\qquad
   \beta=\sum_{(w,a,b,c)} w [z_{abc}],\qquad
   D(\beta)=\sum_{(w,a,b,c)} w D(z_{abc}).
\]
All arguments are finite and distinct from zero and one. The map to the integral Bloch group is made precise [in the descent proof](regulator.md). The single complex place fixes the real coordinate. The ambiguity in the splitting-field choice of \(i\) does not change the regulator.

## Proof and reproduction

1. [Volume and the leading coefficient](volume.md). A signed face cancellation and transfer give discreteness. Integer bounds on the Clausen series and Euler product isolate a single integer. There is no numerical recognition assumption.
2. [Integral descent, reductions and regulator conventions](regulator.md). The specializations at norms 17 and 89 are finite five-term tests. The comparison between the Suslin coordinate and the Beilinson regulator is calibrated in \(\mathbf Q(i)\) at the two primes.
3. [The two tame kernels and the determinant](arithmetic.md). A local unit calculation handles 3. At 5 a reflection argument reduces the class group calculation to degree ten. The proof specifies the integral lattice even at the quintic degree prime.
4. [Literature and limits of the result](prior-art.md) · [Closed statement targets](Statement.lean)

The three checks use the Python standard library with assertions enabled. The [algebraic checks](checks/algebra.py), [volume bounds](checks/volume.py) and [degree-ten arithmetic](checks/five.py) share the same data and field conventions.

The scripts verify explicit integer calculations used by the proofs. The Lean targets are unproved statements. The classical theorems cited in the arguments are mathematical inputs, and the aggregate result has not been kernel-verified.
