# Holding a prescribed two-loop bare trajectory through every UV step

30 December 2026, w-9c5a. This is a fixed-demand addition to [the physical-period comparison](period_descent.md). I use C for the [November 15 manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf). I separate the real recursion, the inputs to it, and the numerical value of the formal quintic. In particular neither C's leading asymptotic nor its public existence and matching targets imply the estimate below by themselves.

## 1. A real comparison lemma

Fix \(c>0,\ell>1\), and let \(h=c\log\ell\). Let \(z_i\) be inverse couplings computed from \(z_N=\beta_N\) down to \(i=0\), subject at each step to the test \(b_i/2\le z_i\le 2b_i\), where \(b_i=B+hi\). Suppose every step whose entire input history passes the test can be performed, with
\[
                     |z_{i-1}-z_i+h|\le C .                             \tag{1}
\]
Assume in addition, for \(i>m_B=\lceil C_0\log B\rceil\), that
\[
 \left|z_{i-1}-z_i+h+\frac{h d}{z_i}\right|
       \le C\left(e^{-\delta(N-i)}+ b_i^{-1-\delta}\right)              \tag{2}
\]
for a fixed real \(d\) and fixed \(\delta>0\). All constants in the hypotheses are independent of \(B,N\) and of the admissible periods. They may depend on the fixed scheme. No sensitivity bound on an iterated map is assumed.

**Lemma.** For sufficiently large \(B\), uniformly over all \(N\), any start satisfying
\[
                 |\beta_N-b_N-d\log(b_N/B)|\le C_1                    \tag{3}
\]
with \(C_1\) fixed passes through every step, and satisfies
\[
          z_i=b_i+d\log(b_i/B)+
            \begin{cases}
               O(1),&i\ge m_B,\\
               O(1+\log B),&i<m_B .
            \end{cases}                                                 \tag{4}
\]
In particular \(3 b_i/4\le z_i\le5 b_i/4\) even at zero. More generally one can replace \(C_1\) by \(o(B)\) at cost \(O(C_1)\) in (4).

Put \(y_i=b_i+d\log(b_i/B)\). Since \(\log x/x\le1/e\) on \(x\ge1\), we have \(|y_i-b_i|\le |d| b_i/(eB)\). For \(B>2h\) and \(B\) large relative to \(|d|\),
\[
 \left|y_{i-1}-y_i+h+\frac{h d}{y_i}\right|
 \le |d|\,\frac{h^2+2h|d|\log(b_i/B)}{b_i^2}.
\]
This follows from \(-\log(1-u)-u\le u^2\) for \(0\le u\le1/2\). While admitted, distance to \(y_i\) grows under the principal map \(z\mapsto z-h-hd/z\) by a factor at most \(1+4h|d|/b_i^2\). Its product is at most \(\exp(4|d|/B)\). The errors just displayed have sum \(O(1/B)\) by the integral test, the power errors in (2) sum to \(O(B^{-\delta})\), and the top transient to \(O(1)\). Below the cutoff use (1) and \(|y_{i-1}-y_i+h|\le 2|d|h/B\) directly over at most \(m_B\) steps. All estimates apply **through the output** of the first step that would violate the narrower band. Their upper bounds rule out this violation. This proves the lemma.

For fixed \(B\) condition (3) applies, eventually in \(N\), to the exact formula
\[
 a_N=\kappa^{-1}\ell^{-N},\qquad
 \beta_N=c\log(1/a_N)+d\log\log(1/a_N)-C_* ,
 \qquad \log\kappa=(B-d\log(B/c)+C_*)/c.                                \tag{5}
\]
Indeed the difference from \(y_N\) is \(d\log[(hN+c\log\kappa)/(hN+B)]\to0\). Any fixed \(C_*\) is allowed. One can round \(\kappa\) to the nearest power of two times \(2q\) if a dyadic embedding in a reference length is wanted. This costs a bounded additional start error. On a box of side \(p\ell^N\), \(p\ge q\) fixed, the physical side is exactly \(p/\kappa>0\), independent of \(N\). No lower bound uniform as \(B\to\infty\) on that physical side is claimed. Fix the scheme, then \(B\), then send \(N\) to infinity.

**Why a wrong logarithm matters.** Even the exact recursion \(z_{i-1}=z_i-h-hd/z_i\) with \(d\ge0\) fails to keep all admissible starts in band if one replaces \(d\) in (3) by \(d'\ne d\). Indeed compare with its solution from \(y_N\), which stays in band. While both solutions stay positive and admitted their signed difference is multiplied at each step by \(1+hd/(z_i z'_i)\ge1\). At zero its magnitude would be at least \(|d-d'|\log(b_N/B)-O(1)\), exceeding the band width. The two starts have identical leading slopes. Also an allowed one-step error \(e_i=1/b_i\) alone can produce a \(\log N\) displacement, even when \(d=0\).

## 2. The formal number which must be used in (2)

Use the conventions of C Sections 59, 60 and 79. The position-coordinate generator for increasing inverse length is
\[
           \beta_X(v)=-b_0 v^3-b_1 v^5+O(v^7),\qquad
                       2 b_0=c=\frac{11 C_A}{24\pi^2}.
\]
Here \(b_1\) denotes the coefficient actually defined by the formal construction. The assumption that it has the standard numerical value is isolated below. Fix a sufficiently large smoothing index \(J\) and one sufficiently large odd power-of-three ratio \(\ell\), repeated at every step. Use only finitely many orders. A step from \(i\) to \(i-1\) has age \(j=N-i\) from Wilson startup.

Lemma 59.1, (59.4), and the first step of the proof of Proposition 79.1 give exponential convergence of the local odd formal resets in their **own** coupling, coefficientwise at every requested order, on this constant-ratio chain. The position conversion \(f_\ell\) is odd with derivative one. The neighboring identity used at (79.6) reads \(\psi_\ell(f_\ell(v'))=f_\ell(v)\) at stationarity. Conjugation by an odd tangent-one map preserves both coefficients, by the chain rule. Going to the coarser grid thus gives the flow for time \(-\log\ell\). With \(u=\log\ell\) the limiting reset is
\[
 v'=v+b_0 u v^3+(b_1u+\tfrac32 b_0^2 u^2)v^5+O(v^7).
\]
Consequently
\[
 (v')^{-2}=v^{-2}-2 b_0 u-2 b_1u\,v^2+O(v^4).
\]
The square logarithm cancels. At any age the two displayed increments differ from their limiting coefficients by \(O(e^{-\delta j})\). Here we take the inverse-square **series** to the indicated order. The bare-to-current series in the common bare variable does not have bounded coefficients.

Thus the needed drift parameter is
\[
                    d=\frac{b_1}{b_0}.                                   \tag{6}
\]
In particular the pure-gauge value \(b_1=(34/3)C_A^2/(16\pi^2)^2\) would give \(d=(51/121)c\), including the SU(2) normalization \(C_A=8\) and \(c=11/(3\pi^2)\). This evaluation needs a calculation or an identification of the unmarked coupling through order five. C explicitly does not evaluate it in Section 79. The one-loop number alone cannot be substituted here.

## 3. Which real estimates suffice?

Here are the precise dependencies on the nonperturbative input. As in [the period comparison](period_descent.md), these are manuscript estimates used as mathematical inputs. I am not asserting a formal verification of this application.

* Use the initialization and real band step of C Lemma 16.1 and Theorem 7.1, with \(B\) and thresholds fixed, the admissibility checks of Section 16.1 and the finite extra reserves for the period comparison. At fixed \(J,\ell\) these are finitely many choices, with the uniform one-step bound (16.8) giving (1). The loop coefficient bound in (9.4) at fixed \(\ell\) is a strict contraction with fixed additive constant starting from zero. The allowed envelope \(\Upsilon_i\) can therefore be used as in Section 16.1. At a fixed index its finite powers are subpolynomial in \(b_i\). We do not need the Cesàro argument with \(J\to\infty\). A constant chain here just means applying the fixed-index estimates on arbitrarily long **finite** initial plateaus with the same choices.
* Use C Lemma 63.1 and the **unmarked** re-expression in Section 63.4 with \(p_{\rm ord}=4,\eta=1/4\), including the stated \(O(g_i^{p_{\rm ord}-1-\eta})\) numerical accuracy **in inverse coupling**. Here \(g_i=z_i^{-1/2}\). These are finitely many demands before and after choosing the block ratio. Include also the finite formal demands used to identify the reset through the quintic in Section 2. The top re-expression and the induction in Section 63.4 use the actual Wilson kernels. To see exactly which uniformity is needed, start at the top on any real admitted prefix. The re-expression starts from the Wilson germ. The single-step contraction for the regular error there is \(\ell^{-\gamma}\) with forcing \(C g_i^{5-\eta/2}\). On the prefix, \(g_k\le2g_i\) for \(k\ge i\), so the same geometric summation applies through the last input. The kinetic extraction loses two orders, as displayed in that section. A last step landing outside the band, provisionally, still has \(z_{i-1}\asymp b_{i-1}\) by (1). For a first exit from the narrower band it even lands in the original band. No use of a prescribed value of \(z_0\), a terminal observable, or a continuation below the last computed output is involved in this induction.
* The finite-period calibration of Section 63.4 has cost at most \(C t_i^{-C}(n_i^{-1}+\exp(-c' n_i/M_i))\), with \(n_i\ge q\ell^i\) and \(M_i\) of fixed logarithmic power for the fixed scheme. Allow also the fixed polynomial costs in that section. For **each fixed** required power \(P\), take \(C_0\) large enough so this is \(O(b_i^{-P})\) for every \(i\ge m_B\). Indeed at \(m_B\) one has \(b_i\sim B\) and \(\ell^i\ge B^{C_0\log\ell}\), and \(\ell^i/b_i^{P'}\) is increasing for \(B\) large for every specified \(P'\). This includes the calibration at the output \(i-1\) of every step \(i>m_B\). No such arbitrary-power calibration is inferred from \(q\asymp\exp((\log\log B)^2/3)\) alone. That would be false.
* Thus for \(i>m_B\) the inverse coupling error is \(O(b_i^{-11/8})\). Combining this with the age estimate of Section 2 gives (2), decreasing \(\delta\) if necessary. This is the only place the higher-order real estimate is used. At the other steps even a fixed error per level is allowed.

With those inputs (4) gives the margin required by the period proof, at a **common explicit bare value** across all periods, including on the exact trajectory (5) with \(d\) given by (6). The two-layer use of the estimates avoids an exchange of a fixed-period limit with an all-orders perturbation expansion. The [slab result](physical_slab.md) then bounds the finite-physical-volume neutral energy for SU(2) with these same inputs. A bounded heat constant, however large, suffices there. This argument does not yield the small disorder seed, an infinite-volume spectral bound, or the full parent claim.

The accompanying exact checks use rational series and logarithm enclosures. They test sign and convention errors, including the non-negligible top reset, the inverse-square cancellation, and the wrong-slope and nonsummable-error obstructions. They do not verify C's component estimates.
