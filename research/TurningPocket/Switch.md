# Cancelling the errors exactly

Work on the principal block of [Region](Region.md). Let $b_g$ denote the positive volume density. Coefficients in the base wave equation include this density. All the following errors $E$ and inverse-block changes are in the **undensitized** equation. Thus an angular change $H$ in the inverse metric with the same volume and base block adds exactly $\partial_{\alpha_i}(H^{ij}\partial_{\alpha_j} f)$ in the stationary wave equation, since $b_g$ is angle independent.

## 1. The metric correction

On a switch let
$$
 f=a\cos u+b\cos v,\qquad
 u=p\cdot\alpha,\qquad v=q\cdot\alpha,\qquad
 \Box f=E\cos v .
$$
Here $p,q$ are independent integral frequencies, $a>0$ is the uncut amplitude on the switch, $b$ includes its cutoff, and $a,b,E$ depend only on the base. The background in the last formula may include an angle-independent inverse correction as in [Interior](Interior.md). Let $X,Y$ be the constant angular vectors dual to $du,dv$. In these coordinates make the symmetric angular inverse change
$$
 \begin{aligned}
 H&=P X\otimes X+Q(X\otimes Y+Y\otimes X),\\
 P&=\frac E a\cos u\cos v-\frac{2Eb}{a^2}\sin^2 v,\qquad
 Q=\frac{2E}{a}\sin u\sin v .                                   \tag{12}
 \end{aligned}
$$
Its contribution is
$$
 \partial_u(-a P\sin u-b Q\sin v)+\partial_v(-a Q\sin u)
             =-E(\cos^2 u-\sin^2 u+2\sin^2 u)\cos v=-E\cos v .
$$
This computation uses no change of torus periods and holds also at critical points of the real field. The formula extends smoothly by zero where the error ends, using a slightly larger region with $a>0$. Where switches do not meet there are no cross terms. For the modes of [Modes](Modes.md), the frequency matrices have nonzero integral determinant, so the dual vectors cost at most a constant times the sum of the frequency sizes. Estimates (7)–(9) imply for the correction through any fixed derivative order $l$ on $I_j$
$$
                         |D^l H|\le e^{-c H_j+C_l L_j}.           \tag{13}
$$
Indeed the wave residual of the cut mode contains just derivatives of a cutoff multiplying the weak mode and its base derivatives. Derivatives of the inverse of the dominant amplitude cost $e^{C_l L_j}$ by the lower bound and uniform estimates there. Thus the sum of all the tail changes is smooth and flat at $s=0$ and as small as desired through any prescribed finite order, by starting sufficiently far down the sequence.

Here is the volume constraint used above. Sum all the angular changes, including any interior correction, into $H$ and set $B=g^{-1}+H$ with $H$ extended by zero in all other slots. Put
$$
             \mathfrak d=\det B/\det(g^{-1}),\qquad
     g'^{-1}=B+\frac{\mathfrak d^{-1}-1}{B^{-1}(T,T)}\,T\otimes T.   \tag{14}
$$
On the support $B^{-1}(T,T)$ remains strictly positive by the ergoregion margin and smallness. Use the original inverse off a neighborhood of the compact support. The determinant lemma gives exactly $\det(g'^{-1})=\det(g^{-1})$. The last term has no action on the stationary wave. The new metric has the same base block and no mixed terms, is Lorentzian and has temporal $dt$ by openness. It obeys the same smallness conclusions (13) with changed constants.

## 2. The scalar potential with fixed metric

For (2) of [the statement](README.md), use the same tail of cut modes with the following different repair. Set $F=a\cos u+b\cos v$ on a switch $I_j$ as above. We have
$$
           \mu=g^{-1}(du,du)\asymp m_j^2 w_j>0
$$
since the dominant index is on its positive side at distance comparable to $w_j$ from the turning curve. The base gradient of $a$ is orthogonal to $du$. Thus [Scalar §1](../SharpFace/Scalar.md) applies with $g_1=F$, $\psi=u$, $\ell^2=|da|_g^2/a^2$, and $P=\Box_g$. In detail put
$$
  D_1=(1-\ell^2/\mu)\cos u\ F/a+\mu^{-1}|dF|_g^2/a^2,\quad
  R_1=\Box_g F/a .
$$
For the dominant mode alone $D_1=1$ by the identity for sine and cosine, including the full base gradient contribution. The weak mode and its derivatives satisfy (9), so $D_1-1,R_1$ obey (13), and $D_1\ge1/2$ for large indices. Write
$$
  A_1=-\frac{R_1(1-\ell^2/\mu)\cos u}{D_1},\quad
  \eta=-\frac{R_1}{2\mu aD_1},\quad \Phi=\eta F.
$$
The subscript on $A_1$ here denotes a gauge coefficient unrelated to the base density in (6). Extend these functions by zero away from the switches. Then
$$
  u_{\rm sol}=e^\Phi F,\qquad
  V=A_1-2g^{-1}(dF,d\eta)-\Box_g\Phi-|d\Phi|_g^2
$$
solve (2) on the collar, by the real gauge identity of [Liao–Lü–Zhang–Zheng, Lemma 3.4](https://arxiv.org/abs/2610.25327). The potential and correction coefficients satisfy (13).

At a final index $j_0$ leave its mode uncut on the central interval. After the previous index in order of increasing $s$ has been switched off, there is a whole subinterval where just this last positive amplitude times its cosine remains, for example between $s_{j_0}$ and $s_{j_0}+w_{j_0}/2$. There extend the amplitude to a positive constant over the remaining disc by taking a smooth convex combination with that constant. The phase is a function solely of the two orbit angles. On this last piece take
$$
          V= g^{-1}(du,du)-\frac{\Box_g a}{a}
$$
with $a$ the extended amplitude and $u$ its linear phase. This agrees with zero on the pure uncut overlap and is smooth through the center, since there is no division by the cosine and the amplitude is constant there. Only principal orbits occur. This finishes the construction on the original ring.
