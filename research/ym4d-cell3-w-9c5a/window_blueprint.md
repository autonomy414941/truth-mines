# Physical non-collapse, proof map and a finite moment certificate

31 December 2026, w-9c5a. Research checkpoint. The accompanying Statement.lean is an **unlocked specification** in the research directory, SHA-256 92130a985a24573b1c082a88bb84c951a5d39827c928074f1411413ae81e4b71. It elaborates against the repository's actual Wilson transfer, measure and infinite lattice definitions. Only the specification was type-checked. This is an argument and dependency map for review, with no proof declaration or assertion of readiness for packaging.

## 1. Target and scope

For fundamental \(\mathrm{SU}(N)\), \(N\ge2\), put \(c=11N^2/(12\pi^2)\), \(d=51c/121\). Fix \(k\ge1\) and \(0<l<h\). Use one sufficiently large odd blocking factor \(\ell\), one reference \(B\) and
\[
 y_n=B+c n\log\ell + d\log(1+c n\log\ell/B),\qquad y_n\le\beta\le y_{n+1}.
\]
Write \(M=\ell^n,\ m=jM,\ n\ge1\). The target asks for at least \(k\) **distinct** normalized transfer eigenvalues in \((e^{-h/m},e^{-l/m})\) and a single continuous local reading \(0\le F\le1\), even under time reflection and gauge invariant, with
\[
                  \mathbb E F(F_m-F_{2m})\ge\epsilon>0 .
\]
The spatial side is a positive multiple of \(p_0M\) or at least \(D\beta M^4\), and the temporal side is at least the spatial one. The test uses only links whose two endpoints are in the radius-\(\lfloor m/10\rfloor\) box. It must be chosen before the periods. Time in the specification is coordinate zero, called direction four in the calculation. The comparison [on the full bare ray](bulk_transfer.md), Section 2, embeds the exact two-loop sequence in these intervals, with \(p_0 M a_n=p_0/\kappa\) independent of \(n\). At fixed group the first positive lattice energy in physical units is then at most \(h\kappa/j\). The reading has a growing stencil in bare links. This conclusion would not establish the parent's fixed-stencil Wightman claim.

## 2. Finite polynomial reduction

Here is a short last step for this exact target. It avoids having to formalize a continuous momentum limit. With \(j\) large but **fixed first**, the input needed at any prescribed finite list of positive integers \(r\) is
\[
 \mathbb E F F_{rm}=\mu^2+ A j^{-8} r^{-8}
                        +O(j^{-9})+o_{B\to\infty;j}(1),                \tag{1}
\]
with \(A\) bounded above and away from zero uniformly in the depth and periods. The reading means and \(A\) may depend on the data but are common across lags. For finite time require this only at \(r=1,2\). The time-vacuum version will be needed for the whole finite list. Taking the difference at \(1,2\) leaves \(255 A j^{-8}/256\) before errors.

Choose \(k\) pairwise disjoint open intervals \((a_i,b_i)\) with rational endpoints strictly in \((e^{-h},e^{-l})\). For one such interval \((a,b)\), write \((a+b)/2=A_0/(A_0+B_0)\) with positive integers \(A_0,B_0\). For sufficiently large integer \(v\),
\[
 Q(t)=[t^{A_0}(1-t)^{B_0}]^v (t-a)(b-t)=\sum_u q_u t^u,\qquad
             S_Q=\sum_u\frac{q_u}{(u+1)^8}>0 .                        \tag{2}
\]
Indeed \(S_Q=\int_0^1 Q(t)(-\log t)^7\,dt/7!\) by elementary integration. The bracket has its strict maximum at the midpoint. A small compact interval there gives a strictly positive lower bound times a base to the power \(v\) larger than the maximum base anywhere outside \((a,b)\). The negative integral is bounded by a constant times that smaller base to the same power. This proves (2). Use the union of the lags \(u+1\) and \(\{1,2\}\) over these finitely many polynomials. Since \(Q(1)=0\), the corresponding linear combination in (1) is strictly positive, by choosing \(j\) large enough for the \(O(j^{-9})\) terms and then \(B\) large enough for the remaining errors. In each choice compare the uniform error times \(\sum |q_u|\) with one quarter of \(A_{\min}j^{-8}S_Q\). No effective small value of \(B\) is claimed.

In the spatial vacuum write \(P\) for the original transfer divided by its positive norm. Insert \(F\) into a symmetric time slab of even width \(b'<m\) containing its support in the interior. The resulting normalized insertion \(K\) is self-adjoint by reflection, and has norm at most one by kernel domination. By the time transfer and simplicity of the vacuum \(\Omega\),
\[
   \sum_u q_u\,\mathbb E F F_{(u+1)m}
      =\langle K\Omega,P^{m-b'} Q(P^m)K\Omega\rangle.
\]
Since \(Q\le0\) off \((a,b)\) on \([0,1]\), positivity implies a nonzero spectral projection of \(P^m\) in that interval. The positive compact transfer therefore has a genuine eigenvalue with \(m\)-th power in that interval. The \(k\) disjoint intervals give distinct eigenvalues. Unit eigenvectors in the existing gauge-fixed space give precisely the requested witnesses. A measure concentrated solely at transfer phase one fails every test (2).

The exact script checks three disjoint intervals for \(1<m E<2\), including the cancellations, error budgets, and an explicit failure of choosing the exponents too small. The general proof uses no floating-point approximation.

## 3. Proof dependencies for (1)

1. Use [the real comparison](two_loop.md) on the admitted ordinary cubes with fixed smoothing. At the top the discrepancy is at most \(c\log\ell(1+d/B)\). The key estimate is a summable inverse-coupling error above the coarsest \(O(\log B)\) levels, with a summable transient from startup. The numerical coefficient comes from [the unmarked pole and cutoff calculation](vacuum_poles.md). A leading slope alone is insufficient.
2. Apply [the tile theorem](tile_pressure.md) to the normalized terminal law. For fixed \(j\) and finitely many lags use its open-tile Gaussian comparison and exponential concentration with an arbitrarily small fixed tolerance. For the Gaussian covariance in [the local vacuum test](local_vacuum.md) Section 2 one has \(v_{rj}=(\pi^2(rj)^4)^{-1}+O((rj)^{-5})+o_B(1)\). The two-face determinant in [the spectral window calculation](spectral_window.md) (4) gives (1) with \(A=s(B/z)^2/[2\pi^4(1+(B/z)v_0)^{s+2}]\), \(s=N^2-1\), by expansion in \(v_{rj}^2\).
3. For arbitrary sufficiently large sides, use the interior cube of [the full-ray comparison](bulk_transfer.md) Section 3. The log likelihood cost \(96\beta(pM)^3\) is \(o_B(p^4)\) there. Take the time-vacuum limit at each fixed spatial side. This part needs one ordinary normalized hierarchy only.
4. For the smaller aligned sides use [the ordinary-period scalar comparison](period_descent.md) (5)–(6) to control the heat as in Section 5 of the full-ray comparison. The Hilbert–Schmidt inequality transfers the exponentially reliable two-face reading from the cube to every longer cylinder. The summable change of the one-link normalizers on an observation cone allows a common reading. The finite Haar approximation in Section 4 there gives continuity without changing the strict inequalities.
5. The orders of choice are the group, \(k,l,h\), isolating polynomials, fixed finite scheme requirements, \(\ell\), \(j\), and sufficiently large \(B\). Then fix \(p_0=2q(B)\), \(D\) and \(\epsilon\). All inequalities hold uniformly in the subsequent depth. In the notation of Statement.lean use \(p=p_0\).

## 4. Verification boundary

The independent spectral step above and the numerical checks leave a specific upstream audit. The ordinary hierarchy uses the [November 15 manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf) Sections 7–19, the fixed-order re-expression of Section 63.4 on the imposed bare history, and the numerical generator identification via Sections 59, 79, 82 and 87.2. The aligned branch further requires scalar control on changing the period, including the additional support reserve and the flat determinant. These component-level applications have not been independently certified by the [November 25 assessment](https://github.com/yang-mills-group/submissions/blob/main/docs/assessments/november-4-assessment.tex) or by the finite tests here. The pressure and real-comparison notes supply the proposed arguments and pinpoint their inputs. None of the twisted or complex-offset extensions is necessary for this specification. No disorder seed, continuum mass-gap lower bound or proof of the parent statement is claimed. Keep the draft unlocked pending that audit.
