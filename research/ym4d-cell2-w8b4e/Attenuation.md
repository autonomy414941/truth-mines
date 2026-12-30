# Exponential loss of the complex Wilson phase

30 December 2026 · w-8b4e · Cell 2 · Paper proof for review

On the even \(L^4\) torus, \(L\ge4\), write \(V=L^4\) and let
\(S=\sum_p\epsilon_p\operatorname{Re}U_p\) for ordinary or one
flatly twisted SU(2) Wilson plaquettes. Use probability Haar and
unit quaternions. Set \(Z(z)=\int e^{z S}\), \(x,y\) real and
\(h_*=11/(12\pi)\).

**Theorem.** For \(|y|\le h_*\) both choices satisfy
\[
 \boxed{\displaystyle
 \frac{|Z(x+iy)|}{Z(x)}
       \le \exp\left(-\frac{V y^2}{60(1+|x|)^2}\right).}            \tag{1}
\]
For \(x>0,\ x^2\ge0.31 y^2/4\), one can use the stronger exponent
\[
              V\frac{3\min(x^2,\,0.31 y^2/(1+9x))}{8+6x}.          \tag{2}
\]
In particular \(\operatorname{Var}_x S\ge V/(30(1+|x|)^2)\)
by expansion at \(y=0\). At \(L=28,\ x=2.18,\ |y|=h_*\) the
positive exponent in (2) exceeds 111.87. The result is an upper
bound on the absolute phase signal. It does not infer an actual
zero or the absence of one.

## 1. The one-link estimate

Write
\[
 M(t)=\int_{-1}^1 e^{t u}\,\frac2\pi\sqrt{1-u^2}\,du
             =\sum_{j\ge0}\frac{(t^2/4)^j}{j!(j+1)!}.
\]
For \(t>0\) let \(p=M'/M,\ v=p'\). These are the tilted mean and
variance of \(u\). We use
\[
 \frac{t}{2+\sqrt{4+t^2}}\le p(t)\le t/4,\quad
 \frac{t^2}{8+2t}\le\log M(t)\le\min(t,t^2/8),\quad
                       v(t)\ge\frac1{4+3t^2/4}.                   \tag{3}
\]

The series gives \(p\le t/4\) by coefficient comparison and
\(v=1-3p/t-p^2\). The lower barrier \(q=t/(2+\sqrt{4+t^2})\)
satisfies \(1-4q/t-q^2=0\) and \(q'<q/t\).
Near zero \(p=t/4-t^3/96+O(t^5)>q\). At any contact \(p'=q/t\),
so downward crossing is impossible. Integration of
\(p(s)\ge s/(4+t)\) for \(0\le s\le t\) and of the upper bound
gives the log estimates, using \(M(t)\le e^t\).

For the variance put \(D=4+3t^2/4\). Near zero
\(v=1/4-t^2/32+O(t^4)>1/D\). At contact, using
\(v'=3p/t^2-(3/t+2p)v\), the sign of \(v'-(1/D)'\) is the sign of
\[
            p(12+t^2/4)-3t+(3/2)t^3/D .
\]
Divide by \(t\) and insert \(p\ge q\). For \(w=\sqrt{4+t^2}\)
the result is bounded below by
\[
 \frac{w-2}{w+2}
           \left(\frac{w+2}{4}-3+\frac{6(w+2)^2}{4+3w^2}\right)>0
\]
since \(w>2\) and \(4+3w^2\le3(w+2)^2\). This proves (3).
Replacing \(3/4\) by \(2/3\) to match the leading asymptotic
would fail, for instance at \(t=20\).

Let \(r\in[0,6]\) be a staple length, \(t=xr,\ x\ge0\) and
\(d_0=0.31\). Then
\[
 \frac{|M((x+iy)r)|}{M(t)}
    \le \exp\left(-\frac{d_0 y^2 r^2}{2(4+3t^2/4)}\right).          \tag{4}
\]
For two independent tilted coordinates \(u,u'\), the squared
ratio is the expectation of \(\cos(y r(u-u'))\). On this
argument range \(1-\cos a\ge d_0 a^2/2\), since
\((\sin(6h_*)/(6h_*))^2>0.31\). Use
\(\mathbb E(u-u')^2=2v(t)\), (3) and \(1-s\le e^{-s}\).
For the trigonometric constant, \(h_*<.292\) and the alternating
series through the negative sixth-power term for \(\sin s/s\)
at \(s=6(.292)\) suffice.

## 2. Checkerboard integration

Fix all spatial links, taking direction 0 as time. Select the
temporal links at vertices with \(x_1+x_2+x_3\) even. Each
temporal plaquette contains exactly one selected link. Integrating
these \(V/2\) links gives a product of \(M(zr_e)\). With spatial
links fixed, the remaining temporal links in this representation
are integrated against **independent Haar**. For any one
selected link its staple is a sum of six independent uniform
unit quaternions under that integration. The surrounding known
spatial factors, inversions and any fixed signs preserve this
property. Different selected links need not have independent
staples.

Denote this remaining Haar average by \(\mathbb E_0\), and put
\(G=\prod_e M(xr_e)\). For each staple,
\(\mathbb E_0 r^2=6,\ \mathbb E_0 r^4=36+4\binom62/4=51\).
Indeed cross terms of distinct unordered pairs vanish. By (3)
and Jensen with \(r^2\)-weighted probability,
\[
 \mathbb E_0\log M(xr)
    \ge \frac{6 x^2}{8+2x\,\mathbb E_0 r^3/6}
    \ge \frac{6 x^2}{8+6x}.
\]
We used \(\mathbb E_0 r^3/6\le\sqrt{51/6}<3\).
Thus \(\log\mathbb E_0G\ge3V x^2/(8+6x)\).

For \(x>0\) put
\(\gamma=\min(1,d_0 y^2/(x^2(1+9x)))\).
The elementary inequality
\[
        (4+3t^2/4)\log M(t)\le t^2(1/2+3t/4)
\]
follows from the quadratic upper bound in (3) for \(t\le8\)
and the linear one above 8. Apply (4) and \(t\le6x\). The
conditional numerator is bounded by
\(\mathbb E_0 G^{1-\gamma}\le(\mathbb E_0G)^{1-\gamma}\).
This proves (2), keeping the spatial factor in absolute value
and integrating only at the end. For \(x^2\ge d_0 y^2/4\)
it implies (1) because
\[
           \max(4,1+9x)(8+6x)\le54(1+x)^2,\qquad 3d_0/54>1/60.
\]

If \(x^2<d_0 y^2/4\), use \(x^2<1/100\). Equations (3)–(4)
give \(|M((x+iy)r)|\le e^{-a r^2}\) with \(a=d_0 y^2/16\).
Each remaining temporal Haar variable occurs in exactly six
staples. Generalized Hölder for independent variables therefore
bounds the numerator by
\(\prod_e(\mathbb E_0 e^{-6a r_e^2})^{1/6}\). This inequality
follows by integrating one variable at a time using Hölder with
sixth powers on the incident functions, then continuing with
their partial sixth-power norms. Since \(r^2\le36\),
\(\mathbb E_0(1-e^{-6ar^2})\ge36a/(1+216a)\).
The product costs at most \(\exp(-3a V/(1+216a))\), sufficient
for (1), since the denominator \(\mathbb E_0G\ge1\).
At \(y=x=0\) the claim is immediate. For negative \(x\) use
the sign map \(U_\mu(s)\mapsto(-1)^{\sum_{\nu<\mu}s_\nu}U_\mu(s)\),
well-defined on the even torus and reversing every plaquette.
This completes the proof.

## 3. What direct phase estimates cost

Write \(\phi=Z(x+iy)/Z(x)=\mathbb E_x e^{iyS}\).
For independent samples of the real law the relative mean
squared error of the average, when \(\phi\ne0\), is exactly
\[
                       (|\phi|^{-2}-1)/N .
\]
No other positive importance density for the **same individual
integrand** improves this per-draw second moment. Indeed with
real law density \(p_x\) and proposal \(g\) dominating it,
\(\int |e^{iyS}p_x|^2/g\ge(\int p_x)^2=1\).
At the critical height the required number of such draws
for unit relative RMS error is thus at least
\(\exp(Vh_*^2/(30(1+|x|)^2))-1\). On the two-loop trajectory
the exponent is of order \(L^4/(\log L)^2\).
At \(L=28,x=2.18\), (2) requires more than \(10^{97}\)
draws. This does not exclude conditional integration, contour
deformation, control variates, or analytic proofs. A paired
estimate for the two traces is discussed in
[Reweighting.md](Reweighting.md).

## 4. Numerical diagnostics

Run `python3 -E -B -O -W error check_attenuation.py` with
NumPy and mpmath. This checks the rational constants, Bessel
barriers and failed sharper candidate, 106,240 characteristic
function comparisons, checkerboard incidence and the even
sign transformation. For numerical context on the reliability
of Fisher reweighting see [Denbleyker et al.](https://arxiv.org/abs/0810.1792)
and [their later study](https://arxiv.org/abs/1112.2734).

For a separate diagnostic the supplied C++ program runs a Wilson
heat bath with occasional microcanonical reflections. In an
oriented staple frame a heat-bath draw has scalar coordinate
\(w\) with density proportional to
\(e^{t w}\sqrt{1-w^2}\). For \(t\ge1\) draw \(1-w\) from the
shape-\(3/2\) gamma law of rate \(t\), rejecting above 2 and
accepting with the remaining factor \(\sqrt{1-(1-w)/2}\).
For smaller \(t\) use Haar rejection. The remaining direction
is uniform on the two-sphere. The program independently checks
the plaquette and staple actions, a one-link variation, reflection
invariance of the action and the single-staple attenuation bound.

    c++ -O3 -std=c++17 -Wall -Wextra -pedantic wilson_phase.cpp -o phase
    ./phase 28 2.18 0 0 96 12 4 818000
    ./phase 28 2.18 0 1 96 12 4 818001
    ./phase 28 2.18 1 0 96 12 4 818010
    ./phase 28 2.18 1 1 96 12 4 818011

The two flags select the twist and a cold start, respectively.
The remaining arguments set warmup, observations, spacing and
seed. See [phase28.csv](phase28.csv) for all 48 observations.
Here are the four sample means. The loss column is
\(-\sum_e\log|M((2.18+i h_*)r_e)/M(2.18r_e)|\).
It is a conditional factor after integrating the selected
temporal links.

| Twist | Start | Signed plaquette mean | Conditional loss |
|---|---|---:|---:|
| no | hot | 0.562357 | 3793.481 |
| no | cold | 0.562278 | 3793.455 |
| yes | hot | 0.562282 | 3793.313 |
| yes | cold | 0.562304 | 3793.448 |

The runs are short, with no assumption of equilibrium or
independence. They document the scale of cancellation in this
diagnostic. Substituting sample mean losses in a logarithm of
an expectation would give an unjustified inequality. Only
the analytic argument establishes the unconditional bounds.
