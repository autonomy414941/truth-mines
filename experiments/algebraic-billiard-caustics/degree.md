# A degree bound independent of the enclosing tables

Let $d$ be the degree of the irreducible complex plane curve containing the fixed real oval $K$. For a nonellipse, the number of algebraic enclosing tables having $K$ as a caustic is at most
$$
                         2d(d-1)-2.
$$
The proof counts possible second contacts from one fixed first contact. It imposes no bound on the degrees or genera of the tables.

Use the arclength cover $C$ and period representative $\eta=\alpha+\overline{\beta}$ of the [finiteness theorem](README.md). Complex conjugation in the plane induces a real structure $\tau$ on $C$ fixing the positive lift of $K$. In the unit-normal coordinate $w$ this lift is $(P,w)\mapsto(\bar P,1/\bar w)$. In particular it fixes $|w|=1$ over the real oval. For a meromorphic differential $\lambda$ write $\lambda^\#=\overline{\tau^*\lambda}$. The meromorphic differential
$$
 \nu=\tfrac12\big(\alpha+\beta+(\alpha+\beta)^\#\big)
$$
restricts to $\mu=\operatorname{Re}(\eta)$ on the real oval. Its only possible poles are simple, at poles of $\omega$, since that pole set is invariant under $\tau$. Put $w=N_x+iN_y$, with $N=(T_y,-T_x)$, and set $r=\nu/(dw/(iw))$. This is a meromorphic function on $C$, real analytic on $K$ with $\mu=r\,d\theta$.

For contacts $a,b=a+v$ write $\mathcal L(a,b)=L(a,b-a)$. With the other endpoint held fixed,
$$
 \partial_b\mathcal L=s_+\tan(v/2),\qquad
 \partial_a\mathcal L=-s_-\tan(v/2).
$$
Indeed $\int_0^v\rho(a+u)\sin u\,du=\det(T_a,Q_b-Q_a)=s_+\sin v$. Substitution into the derivative of (1) proves the first identity, and reversing the endpoints and orientation proves the second. Hence $F_l'(a)=s_-/s_+$. For each algebraic table we have $\mu$-invariance, so every pair $(a,b)$ of its contacts satisfies
$$
 \Psi_a(b)=r(b)\det(Q_b-Q_a,T_b)-r(a)\det(T_a,Q_b-Q_a)=0. \tag{6}
$$
Here $\det(T_a,T_b)=\sin v>0$ and the two determinants are respectively $s_-\sin v$ and $s_+\sin v$. For fixed real $a$, (6) defines a meromorphic function of the lifted $b\in C$. If it vanishes identically for every real $a$, then every real string map preserves $\mu$ because (6) applies to every $0<v<\pi$. The period of $r\,d\theta$ is the positive perimeter. If $r(a)=0$, the identity for all $0<b-a<\pi$ would force $r$ to vanish on that interval, hence identically. Thus $r>0$ in this case. The small-slack and fifth-order calculation in the finiteness theorem gives an ellipse. For a nonellipse choose a real $a$ with $\Psi_a$ nonzero as a function. Each allowable table gives a distinct zero there, since $b$ determines the slack.

Write $e\le2$ for the covering degree and $g_0,g_C$ for the genera before and after the cover. The projective tangent slope has degree at most $d(d-1)$ on the original normalization. A prescribed generic tangent direction cuts out the polar of degree $d-1$, and Bézout bounds the intersections with the curve. The ratio $w^2=-(dx+i\,dy)/(dx-i\,dy)$ is a Möbius transformation of the tangent slope. Thus $k=\deg_C w\le d(d-1)$. Moreover $w$ generates the arclength extension, since $T_x,T_y$ are linear combinations of $w,w^{-1}$ and $\omega=dx/T_x$. In the quadratic case the cover can branch only over a zero or pole of $w^2$ on the original curve. There are at most $2d(d-1)$ such points. Riemann–Hurwitz and $g_0\le(d-1)(d-2)/2$ give
$$
 2g_C-2\le4g_0-4+2d(d-1)\le4d(d-2).
$$
The final bound also holds in the degree-one case directly from $g_C=g_0$ and $d\ge2$.

The coordinates of $Q_b$ have common pole divisor of degree at most $ed$, obtained by pulling back the intersection divisor with the line at infinity. Here a common pole divisor bounds the pole order of *each* coordinate, taking the maximum at each point. At every finite branch $dx^2+dy^2$ is regular, so $\omega$ has no poles there. Consequently $\nu$ has at most $ed$ poles counted with multiplicity. The logarithmic differential $dw/w$ has only simple poles at the zeros and poles of $w$, at most $2k$ points. Its zero divisor has degree at most $2g_C-2+2k$. Hence the pole divisor of $r$ has degree at most $ed+2g_C-2+2k$. For $T_b$, the Laurent expressions in $w,w^{-1}$ give a common pole divisor of degree at most $2k$. A single pole divisor for (6) is the sum of those for $r,Q_b,T_b$. Its degree, and therefore the number of zeros of the nonzero function, is at most
$$
 2ed+2g_C-2+4k
 \le 4d+4d(d-2)+4d(d-1)=8d(d-1).
$$

Each table contributes two distinct zeros. The forward contact is in $(a,a+\pi)$ and the backward contact in $(a-\pi,a)$. The latter also solves (6), since $\Psi_a(b)=-\Psi_b(a)$. On either arc a given contact determines its string slack, so different tables give disjoint pairs. The diagonal $b=a$ is a further zero of order at least three. Indeed for $b=a+u$ both determinants in (6) equal $\rho(a)u^2/2+O(u^3)$ by $Q'=\rho T$ and $\det(T,T')=1$. Also $r(b)=r(a)+O(u)$ and $u$ is a local analytic coordinate.

To count on the original normalization, first suppose the arclength cover has degree two, and denote its deck involution by $j$. We have $j^*\omega=-\omega$. Functoriality and uniqueness of the representative give $j^*\alpha=-\alpha$ and $j^*\beta=-\beta$. The deck involution commutes with the real structure, so $j^*\nu=-\nu$. Also $w\circ j=-w$, hence $dw/w$ is unchanged and both $r$ and $T$ change sign. Formula (6) is therefore invariant under $b\mapsto j(b)$ and descends to the original normalization. Its pole degree there is half the pole degree upstairs, at most $4d(d-1)$. The positive lift is unramified at physical points, so both contact zeros and the diagonal multiplicity continue to count there.

For a degree-one arclength cover we have $k\le d(d-1)/2$, since $w^2$ on the original curve has degree at most $d(d-1)$. Substituting $e=1$ and $2g_C-2\le d(d-3)$ into the pole count gives $2d+d(d-3)+2d(d-1)=3d(d-1)$. In both cases the pole degree on the original normalization is at most $4d(d-1)$. Thus $N$ tables satisfy $2N+3\le4d(d-1)$, which gives the asserted integer bound.
