# Completion of the honest four-body energy test

This supplements quarter-four-side-bounded.md and
quarter-four-side-unbounded.md. Throughout, \(\epsilon\) denotes
the real light-mass scale and we use the same signed normalized
four-body stress equations
\(r_{ij}^{-3}=M^{-1}+\alpha_i\alpha_j\),
\(c_i=m_i\alpha_i\), \(A_i=-\nu(\alpha_i)\), and constant row
quantity \(T_j=\sum_i c_i r_{ij}^2\). The sign of a coordinate on
a complex pole is not constrained by its real sign. The only
energy assumption here is \(U=I\) finite. Heavy and light masses
have orders zero and one, respectively. Leading masses are
positive real, and different lights have distinct ratio limits
in the original boxes when that fact is needed.

## 1. Two fixed heavy masses, binary limiting separation

It remains from the previous note to bound limiting energy
when \(r_{12,0}^3=a+b\). We prove that the limit is just the
binary energy (with its signed cube root). Set heavy 1 at the
origin and use the \(12\) separation to get unit coordinates
for heavy 2 in both columns. The affine stress relations are
translation invariant. Put \(A_1=H\ge A_2\). In this case
\(A_1+A_2<0\) (with identically zero multipliers allowed).
If the other positions stay bounded, the inertia limit gives
the conclusion immediately. Assume some light is unbounded.
Any such light has a pole to at least one heavy, since the
two heavy coordinate differences are units.

**Case \(H\le0\).** If any light potential term can have
nonpositive order, the largest light exponent \(L\) is at
least 3. The stress centre then forces both lights to have
exponent \(L\) with opposite leading mass-weighted multipliers.
A pole to a heavy needs heavy exponent \(-L\). If only one
light has a pole or an unbounded coordinate, the affine
stress relation in that coordinate has a unique earliest
term. Thus both lights are unbounded in the same column,
with the same leading position (their c-coefficients are
opposite). They cannot pole to the same heavy, since this
requires equal leading multipliers instead of opposite
mass-weighted ones. Therefore \(A_1=A_2=-L\), and, after
labelling, the pole edges are \(13,24\), of equal square
order \(x<0\). The cross-heavy light distances are finite,
and \(r_{34}\) tends to zero. Now \(T_1\) has unique least
order \(1-L+x\), from \(c_3r_{13}^2\). In \(T_3\) the orders
are \(L+x,L,1+L/3\), all strictly later. This is impossible.
If every light potential term has positive order, the desired
binary energy follows without any coordinate bound.

**Case \(H=h>0,\ A_2=-k<-h\).** If light 4 is unbounded,
its exponent is either \(-h\) (a pole to 1) or \(k\) (a
pole to 2); we analyze both. We can speak of its diverging
column because it cannot have both signed distances to the
two heavies poles in these exponent ranges.
* If \(A_4=-h\) then \(A_3=h+1\) by the stress centre.
  Its distances \(13,34\) shrink; \(24\) is finite.
  If \(23\) is not a pole, \(14\) is the only pole and
  its square order \(x\) is at least \(-1\) by bounded inertia.
  Light 3 is bounded. The affine stress equations then
  force light 3 to approach heavy 1: the weight \(c_3\)
  cancels \(c_1\), and even the diverging coordinate of
  light 4 contributes only at order \(1+h+x\ge h\),
  later than \(-h\). But \(r_{34}\to0\) requires light 3
  to match light 4's bounded coordinate, which is that of
  heavy 2, a contradiction. If \(23\) has a pole, the two
  light poles must be in the same column (else \(r_{34}\)
  would pole); their bounded coordinates tend to different
  heavy values. Since \(r_{34}\) vanishes, their diverging
  coordinates have the same order and leading value.
  The stress in that column now has a unique earliest
  light-3 term, also impossible.
* If \(A_4=k>h+1\), the stress centre requires \(A_3=k\)
  and opposite leading light c-coefficients. An unbounded
  light 4 then forces light 3 to diverge in the same column
  by affine stress. Both pole to heavy 2 (their distances
  to 1 shrink), forcing equal leading light multipliers,
  incompatible with opposite mass-weighted coefficients.
* If \(A_4=k<h+1\), then \(A_3=h+1\) and both its heavy
  distances tend to zero. Suppose light 4's z-coordinate
  diverges, and let its order be \(x<0\). Its w-coordinate
  tends to that of heavy 1. Since \(r_{34}\) shrinks,
  light 3's limiting corner is \((z_2,w_1)\).
  The affine z-stress relation requires \(1-k+x=-h\)
  in order to cancel the light-3 term. On the other hand,
  the orders of \(w_3-w_1,w_4-w_1,w_4-w_3\) are respectively
  \(2(2h+1)/3,\ 2(h+k)/3-x,\ 2(h+1+k)/3-x\).
  The latter is strictly later than the second, forcing
  equality of the first two. This gives
  \(x=(2/3)(k-h-1)\), inconsistent with \(x=k-h-1<0\).
  Swapping coordinate columns gives the same proof.
* If \(A_4=k=h+1\), then a bounded light 3 could not cancel
  the divergent affine contribution of 4 (with coefficient
  order \(-h\)). If light 3 poles to heavy 1 then \(A_3=-h\),
  and \(r_{34}\to0\) forces both large coordinates to have
  exactly the same order (their bounded coordinates match
  the two different heavies), so \(c_3\) is too late to
  cancel \(c_4\). Hence both lights pole to heavy 2, with
  \(A_3=A_4=k\) and equal leading multipliers. They diverge
  in one column to the same order \(x<0\); their leading
  positions there have mass-weighted sum zero by affine
  stress. In particular the two positions have distinct
  leading coefficients. Take the diverging column as z.
  The bounded w offsets relative to heavy 1 have order
  \((4h+2)/3-x\). The \(34\) distance has square order
  \((4h+4)/3\), so those offsets have **the same** leading
  coefficient in w. Their w-stress contributions add,
  rather than cancel, since the two multipliers agree
  and the leading light masses are positive. Balancing
  with heavy 2 in that equation gives
  \((h+2)/3-x=h+1\), hence \(x=-(2h+1)/3\).
  If \(h<1\), both pole contributions to inertia vanish.
  If \(h=1\), they cancel to leading order by the previously
  obtained weighted z equation and the common w endpoint.
  If \(h>1\), the two heavy-1/light potential terms alone
  dominate with negative order \((2-2h)/3\) (the light-light
  term is later by \(2/3\)). Their distance cubes lead
  with the same value, so positive leading masses prevent
  cancellation. This violates bounded potential.

Thus in every binary-separation case the contribution to
limiting inertia from the lights is zero, giving the binary
energy assertion.

## 2. One fixed heavy, two tied largest light exponents

Write the light exponents as \(A_2=A_3=L>A_4=X\), with heavy
exponent \(A_1=H\le L-1\) by the stress centre. We consider
a bounded nonzero limiting \(U=I\); hence \(L>0\) and some
distance must pole. The only types of pole are heavy to a top
light if \(H=-L\), tail to a top light if \(X=-L\), or heavy
to tail if \(X=-H\). The last cannot coexist with either
of the others, since \(X<L\) and \(H\le L-1\).

* **Heavy to top.** Here the light-light top pair is the
  unique earliest potential term whenever its order is
  nonpositive, so bounded nonzero energy forces \(L=3,H=-3\).
  The two top light multipliers have different leading
  coefficients by the stress centre, since they dominate
  the heavy and tail. Thus only one pole to the heavy is
  possible; call it \(12\), square order \(x<0\).
  \(T_1\) has order \(-2+x<-2\). If \(X\ne-3\), then
  \(T_3\) only has later orders (at least 2), impossible.
  If \(X=-3\), a pole to the tail (at most one) must have
  the same order \(x\) by equality of \(T_4,T_1\).
  Bounded inertia requires \(x\ge-1\) (the heavy pole is
  weighted one order earlier than any light pole).
  Then the \(T_3\) orders are still at least 2, contradiction.
* **Tail to top but not heavy to top.** Now \(X=-L\);
  the heavy-tail distance is finite. If \(H<L-1\), top
  multipliers differ, so at most one pole, say \(24\).
  To give finite nonzero inertia it has square order \(-2\).
  \(T_4\) has unique order \(-1-L\), whereas all terms of
  \(T_3\) are positive, contradiction.
  If \(H=L-1\), energy requires \(L\ge2\). Then \(T_1\)
  has only positive orders, and a single pole at the tail
  would force \(T_4\) negative. With two poles their
  multipliers \(\alpha_2,\alpha_3\) have equal leading
  coefficients, and \(T_4\) requires equal pole order \(x\)
  and leading cancellation of the two weighted squared
  distances. Inertia is zero in the limit if \(x\ge-2\).
  If \(x<-2\), the leading terms of \(T_1\) from the top
  lights do not cancel: their heavy distances have leading
  squared ratio a cube root of unity and the mass weights
  are positive with the same multiplier. Thus
  \(\operatorname{ord}T_1=(L+1)/3\), and \(T_2\) requires
  \(1+L+x\ge(L+1)/3\), so \(L>2\). The only dominant
  potential terms are now the two heavy-top terms of
  negative order \((4-2L)/3\). Their distance cubes lead
  equally, and positive leading masses again forbid
  cancellation, impossible.
* **Heavy to tail only.** Put \(\delta=L-H\ge1\).
  The unique pole must have square order \(-1\).
  \(T_4\) has exact pole order \(-H-1\) when \(\delta\le3\):
  the other terms have order \(1-H-\delta/3\), strictly
  later. If \(\delta<3\), nonzero \(U_0\) requires
  \(H+L\ge3\) (the heavy-top pair is earliest), hence
  \(H>0\). Then \(T_2\) has unique positive least order
  \((2L-H)/3\), contrary to \(T_4\).
  If \(\delta=3\), \(U_0\ne0\) requires \(H\ge0\);
  \(T_2\) is bounded below by the positive order
  \(2+H/3\), again contrary to \(T_4\).
  If \(\delta>3\), the top-top potential dominates and
  fixes \(L=3,H<0\). In addition \(X=-H<L=3\), so \(H>-3\).
  \(T_2\) then has unique order 2;
  \(T_1\) has unique pole term of order \(H\), since
  its top terms have order \(2H/3\). This also fails.

## 3. One fixed heavy, all three light exponents tied

The last one-heavy case has \(A_2=A_3=A_4=L\).
Nonzero limiting inertia forces a pole, necessarily a
heavy-light pole, so \(H=-L\). Nonzero potential requires
\(L\ge3\), since all heavy-light inverse distances are
bounded and the light-light terms have order \(2-2L/3\).
Not all three heavy-light distances pole: that would make
all three light multipliers have the same leading
coefficient, contradicting the stress centre with positive
leading light masses and their dominant weights.
At a light with finite distance to the heavy, its \(T_j\)
has positive order (heavy term of order \(L\), light terms
of order \(1+L/3\)). Hence \(T_1\) has positive order.
Use the exact identity
\[
 \alpha_1 T_1=\sum_{j\ne1}m_j/r_{1j}
                   -M^{-1}\sum_{j\ne1}m_jr_{1j}^2 .
\]
Its left side and first right sum tend to zero. Thus the
weighted heavy-light squares have zero limit, and the
light-light squares vanish, forcing \(I_0=0\), contradiction.
Together with the unique-top proof in the previous note,
this completes the one-heavy case.

## 4. Scope for the six-body pole

With two fixed heavy masses on a four-extreme side,
pole and zero limiting heavy distances are excluded by the
previous note. A finite nonbinary distance either gives
the explicit small potential in its low-light case, or
reduces to the bounded corner calculation; a binary
distance is dealt with here. With one fixed heavy the
potential must tend to zero. This excludes the honest
2+4 extreme escape in the original small comparable
distinct light boxes. It also applies to any **honest**
augmented four-label side of a 2+3+1 escape, alongside
the other side's binary or two-plus-tail energy.
The still unresolved case is a noncollinear partially
forced four-label side with a middle attachment: at the
single-side critical slope or with double attachment.
