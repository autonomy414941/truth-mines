# Unequal real scales: finite nonbinary two-heavy four-body limit

This note goes beyond the bounded-comparison extension only for
the indicated honest four-body block. It does not handle all real
light scales in the six-body theorem. Let the fixed masses \(a,b\)
be \(1,1/4\); the two other masses have orders \(d_3,d_4>0\),
possibly unequal, with positive leading coefficients. Assume the
limiting heavy distance \(r\) is finite, nonzero, nonbinary, and the
total physical component is as in the main draft. Its opposite
binary contributes zero, so \(U_{4,0}>0\) and
\(U_{4,0}^3\ge3/2\). Work in the unit heavy gauge \(z_1=w_1=0\),
\(z_2\to Z,w_2\to W\), \(ZW=r^2\).

Use the same rank-one stress \(r_{ij}^{-3}=M^{-1}+\alpha_i\alpha_j\)
with heavy exponents \(h,-h\), \(h\ge0\), and
\(c_i=m_i\alpha_i\). In the bounded subcase write
\(D=\max(A_3-d_3,A_4-d_4)\), the largest light stress exponent.
If \(h=0,D<0\) then affine stress for the two distinct heavy
positions is impossible; if \(h>0\) the stress centre forces
\(D\ge h\). At \(D=h\), any top light tends to one of the two
cross corners (both heavy-light distances vanish because
\(A_i=h+d_i\)). The relevant heavy position and the occupied
corners are affinely independent when \(h>0\); when \(h=0\),
two opposite occupied corners would give a nonzero mutual
distance contrary to \(A_3+A_4>0\). Thus \(D>h\), both lights
have exponent \(A_i=D+d_i\), and both tend to the same corner.
Their approaches in the two columns have orders
\(2(D+d_i+h)/3,2(D+d_i-h)/3\). If \(d_3<d_4\), each difference
of light coordinates is controlled by the corresponding
approach of light 3, so \(r_{34}^2\) has order \(4(D+d_3)/3\).
But the stress metric gives \(2(2D+d_3+d_4)/3\), strictly greater.
Hence the bounded corner forces \(d_3=d_4\) and is covered by the
comparable proof.

For the unbounded subcase, if \(h=0,D<0\), every light potential
term tends to zero: \(d_i-A_i/3>2d_i/3\) for shrinking
heavy-light distances and the analogous light-light inequality.
The old low-light proof in quarter-four-side-unbounded.md uses
only that both \(c_i\) have positive order. Its two opposite
unbounded directions then give the same small bound
\(|U_{4,0}|\le(1/4)^{2/3}\). Otherwise label the top light 3.
A coordinate pole of light 4 requires \(A_4=\pm h\), with
\(c_4\) later than the leading heavy stress, so \(A_3=h+d_3\)
and light 3 tends to a cross corner. The old \(h=0\) argument
uses only the fact that \(c_4\) is later (its order \(d_4>0\)).
For \(h>0\) and light 4 unbounded in z, the w-stress has
one earliest term, just as before. The remaining case is a
w-pole with \(A_4=h\), light 3 at corner \((0,W)\) and \(r_{24}\)
the only pole.

Write \(x=\nu w_4<0\). The orders of \(z_3,z_4,z_4-z_3\)
are \((4h+2d_3)/3,4h/3-x,(4h+2d_3)/3-x\). The last is
greater than the first, so \(x=-2d_3/3\) and \(z_4/z_3\to1\).
The only possible cancellation in the w-stress forces
\(d_4=2d_3/3\) and
\(m_4\alpha_4w_4\sim a\alpha_1 W\), since
\(c_3\sim-a\alpha_1\) by centring. The leading z-stress now
requires \(h=(h+2d_3)/3\): its other coalescing light term is
later by \(d_4>0\). Hence \(h=d_3\). This \(3{:}2\) exponent
profile is a real new branch of the order comparison, not a
branch one can discard by applying the old equal-order note.

Let \(u,v>0\) be the leading coefficients of \(m_3,m_4\),
\(A,B,Q\) those of \(\alpha_1,\alpha_2,\alpha_4\), and
\(M=a+b,\ R=r^3/M\). The \(24\) pole gives \(BQ=-1/M\)
whereas \(AB=r^{-3}-1/M\), so \(A/Q=1-1/R\).
All light-weighted squares vanish except perhaps \(24\);
\[
  \lim m_4r_{24}^2
    =-a r^2(A/Q),\qquad
  I_0=\frac{ab}{M}r^2(1-A/Q)=ab/r .
\]
The first equality is the just-derived w-stress multiplied
by the unit horizontal separation; its sign follows from
\(r_{24}^2=(z_2-z_4)(w_2-w_4)\sim-Zw_4\).

The only light terms of potential of order zero are \(13,14\).
Their sum must vanish at leading order because \(U=I\) and
the surviving heavy term is \(ab/r=I_0\). Write \(P\) for
the leading multiplier of light 3, so \(P=-a A/u\).
The said potential cancellation gives
\(r_{14,\mathrm{lead}}/r_{13,\mathrm{lead}}=-v/u\).
Its cube is \(P/Q\) by Dziobek, hence
\[
  A/Q=v^3/(a u^2)>0.
\]
But \(I_0>0\) implies \(r>0\) and \(R>0\). Thus \(R>1\),
giving \(I_0<ab/M^{1/3}\), too small for the physical lower
bound. This excludes this new \(3{:}2\) branch as well.

This test covers only finite nonzero nonbinary heavy separation.
In the genuinely unbalanced real regime, the heavy pole, zero
and binary branches, one-heavy four-side and partial four-side
would all need a separate order check. They are not inferred
from this argument.
