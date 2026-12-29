# Angular cost confined to the indicated characters

We prove the quantitative assertions by a variant of the [cylindrical variance estimate](../LogarithmicContinuation/Cylinder.md). Here the unknown is the angular metric difference and only a moving one-sided range of characters occurs on the right. The term that would give a fixed multiple of $\tau$ in the upper bound for the normalized radial derivative is absent in (22) of [Estimate](Estimate.md). This matters for the angular-only assertion.

Use $z=\eta y$, $v=e^{\tau\varphi}z$ as there. Suppose the support of $y$ is unbounded above. Otherwise the conclusion was proved in Estimate §3. Define
$$
      F(\tau)=\log\|v\|,\qquad u_\tau=e^{-F}v,\qquad
      J=\int \sum_{j\in\mathcal B(\sigma)}
                            |n_j|^2 \|(u_\tau)_j\|_M^2\,d\sigma .
$$
Then $F(\tau)/\tau\to\infty$ by lower bounds on fixed intervals arbitrarily far out. In (22), $|\chi_j n_j|\le D_0 n_j^2$ on the tested band. Thus for every fixed $C_5>0$,
$$
              \|R u_\tau\|^2\le C J/\tau+O(e^{-C_5\tau}).           \tag{23}
$$
With probability $|u_\tau|^2$ times the cylinder density, use
$$
 m=F'=\mathbb E\varphi,\qquad V_\tau=F''/2=\operatorname{Var}\varphi,\qquad
 G=\tau F'-F+F(0),\qquad G'=2\tau V_\tau .
$$
The letter $m$ here denotes a mean only. Since $[R,\varphi]=1-w\ge1/2$ on the support, integration by parts with $\varphi-m$ and (23) give
$$
                 1\le C V_\tau(J/\tau+e^{-\tau}) .                \tag{24}
$$
All these operations use the full field. There is no commutation with a discontinuous projection.

## 1. Upper bounds on growth

Under condition 2 of the statement, the angular norm of $N b_{\rm test}$, $N=\mathcal L_B$, decays as $C\exp[-c_2\exp(c_0e^{\delta\sigma})]$ by interpolation with the bounded second derivative. Under the angular-only hypothesis (2), $|n_j|\ge c_2 e^{\sigma/(1+p)}$ on the tested band for large $\sigma$. Indeed $e^\sigma |m_j|\le C|n_j|$ and $m_j\ne0$. For a periodic projection use $p=0$ and the common gap. Consequently in this case
$$
     \|N b_{\rm test}\|_M\le C_A e^{-c_A e^{\delta\sigma}},
                      \qquad \delta=1/(1+p).
$$
Also,
$$
               \|N^k b_{\rm test}\|_M\le C_A k! A^{-k},             \tag{25}
$$
by bounding $|n|^k e^{-A|n|}$.

The mass term in (22) controls $\tau^3\|e^{(\tau-1/2)\varphi}z\|^2$ because $e^{-\varphi}\le w$. Its right side is bounded by $C e^{C_3\tau}+C\tau\|e^{\tau\varphi}\eta N b_{\rm test}\|^2$. Thus
$$
 \begin{array}{ll}
 F(\tau)/\tau=O(\log\log\tau) & \text{in condition 2},\\[2mm]
 F(\tau)/\tau\le\delta^{-1}\log\tau+O_A(1) & \text{under (2)}.
 \end{array}                                                       \tag{26}
$$
For the first split the right side at $\sigma=C_6\log\log\tau$ with $\delta C_6>1$. The decay in the tail dominates $e^{-2\tau\sigma}$ there for large $\tau$, and on the rest $\varphi\le C_6\log\log\tau+1$. For the second use $\varphi\le\sigma+1$ and integrate by the substitution $u=e^{\delta\sigma}$. Stirling's bound on the Gamma integral gives the indicated leading coefficient. The shift by $1/2$ in the left exponent does not change either estimate. In both cases $F'=O(\log\tau)$ and $G=O(\tau\log\tau)$ for large $\tau$ by convexity and the bound at $2\tau$.

## 2. Residual cost

For condition 2,
$$
    J\le C(\log\tau)^{2\beta}(1+G^2+\tau^2 V_\tau).                \tag{27}
$$
Under (2) the corresponding bound is
$$
    J\le C A^{-2}(G^2+\tau^2 V_\tau)+O_A(1),                      \tag{28}
$$
where the leading constant is independent of $A\ge1$. To prove both, at fixed $\sigma$ write $b_0=\tau\varphi(\sigma)-F$ and choose $k=\max(2,\lceil |b_0|\rceil)$. For the projection $u_{\rm test}$ of $u_\tau$ use on that cut
$$
  \|N u_{\rm test}\|_M \le
   \|N^k u_{\rm test}\|_M^{1/k}\|u_{\rm test}\|_M^{1-1/k}
$$
by Hölder on the character series. In the first case the result is bounded by
$$
      C k\log(e+k)^\beta\big(\|u_\tau\|_M+e^{-k}\big)
$$
using $e^{b_0/k}\le e$ and splitting at $\|u_{\rm test}\|_M=e^{-k}$. In the second case (25) gives the same expression with $C k/A$ in place of the coefficient for $k\ge\log_+ C_A+2$. The bounded remaining $k$ cost an additive term with constant depending on $A$ in (28). On $\sigma\le\tau$ we have $k=O(\tau^2)$ by (26). Use $db_0/d\sigma\ge\tau/2$ for the squared remainder with $e^{-k}$, and
$$
                  \mathbb E b_0^2=(G-F(0))^2+\tau^2 V_\tau .
$$
Above $\sigma=\tau$ the original decay of $N b_{\rm test}$ from §1 makes the integral exponentially small. This proves (27)–(28).

## 3. Contradictions

In the first case (24) and (27) give
$$
       G'\left(1+(\log\tau)^{2\beta}(1+G)^2/\tau^2\right)\ge c_7>0 .
$$
Indeed for $V_\tau>1/\tau$ this follows directly. Otherwise the term $C(\log\tau)^{2\beta}\tau V_\tau^2$ on the right of (24) tends to zero and can be absorbed. Integrate over $[t/2,t]$ and use monotonicity of $G$ to get
$$
        h+C(\log t)^{2\beta} h^3\ge c_8,\qquad h=(1+G(t))/t .
$$
Thus $G(t)/t\ge c_9(\log t)^{-2\beta/3}$ eventually. Integration of
$$
       \left((F(\tau)-F(0))/\tau\right)'=G(\tau)/\tau^2
$$
contradicts the first part of (26) since $\beta<3/2$.

In the second case, substituting (28) into (24) and using $G'=2\tau V_\tau$ gives
$$
  1\le C A^{-2}\left(G' G^2/\tau^2+(G')^2/\tau\right)
                                  + C_A G'/\tau^2
$$
for large $\tau$. When $G'\le A^{2/3}$ the second and last terms can be absorbed for all sufficiently large $\tau$ at this fixed $A$. Otherwise $G'/A^{2/3}>1$. Hence with an absolute positive lower bound relative to the fixed estimate constants,
$$
           G'\left(A^{-2/3}+A^{-2}G^2/\tau^2\right)\ge c_{10}.
$$
Integrating again over $[t/2,t]$ yields $G(t)/t\ge c_{11} A^{2/3}$, with $c_{11}>0$ independent of $A$. This forces $F(\tau)/\tau\ge c_{11} A^{2/3}\log\tau-O_A(1)$, contradicting (26) for $c_{11}A^{2/3}>\delta^{-1}$. This completes the proof. In particular the size requirement on the exponential rate in (2) is genuine in the argument.
