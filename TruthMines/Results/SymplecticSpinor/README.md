# Zero exclusion for symmetric powers and Maaß adjoints against symplectic spinor lifts

[Statement](Statement.lean), [proof](Solution.lean), and independent
[quadrature realizations](Witness.lean) of `Claim.symplecticSpinor` and
`Claim.adjointSpinor`.

For two real reciprocal-pair traces $s_1, s_2 \in [-2, 2]$ of a tempered
degree-four unitary symplectic parameter, write the standard (spinor) trace
$x = s_1 + s_2$, its square $Q = (s_1 + s_2)^2$, and the reduced degree-five
exterior-square trace $w = 1 + s_1 s_2$ from $\Lambda^2(\Sigma) = \mathbf{1} \boxplus W_5$.

1. **`Claim.symplecticSpinor` (all symmetric powers $m \ge 1$):**
   Assume $|s_1|, |s_2| \le 2$, arbitrary unbounded real degree-two traces $a$,
   and $z^2 \le P_m(a) Q$ with $P_m(a) = V_m(a)^2$. Using the diagonal companion
   $Q$ (pole $1$), the even symmetric-power traces $U_k(a) = V_{2k}(a)$ for
   $0 \le k \le 2m + 14$ (pole $1$ at $k = 0$, pole $0$ otherwise), and the
   mixed exterior-square traces $w U_k(a)$ for $0 \le k \le m + 3$ (pole $0$) at
   growth budget $L / (m + 1)$, the pole-cleared function representing $z$ has no
   real zero on $[-10^{-18} / L, 0]$.
2. **`Claim.adjointSpinor` (diagonal-free Maaß adjoint convolution using only
   $U_1, U_2$):**
   Assume $|s_1|, |s_2| \le 2$, $|\lambda| \le 1$, and arbitrary unbounded real
   $a$. Using only the constant trace $1$ (pole $1$) and seven pole-free
   companions for $U_1, U_2, \lambda x, \lambda U_2 x, w, w U_1, w U_2$ together
   with the target $z_1 = \lambda U_1 x$, the function representing $z_1$ has no
   real zero on $[-10^{-14} / L, 0]$ without higher symmetric powers or the
   diagonal companion $Q$.

## Comparison with prior art

In [Thorner, IMRN 2025](https://arxiv.org/abs/2404.06482v2),
[Thorner–Zhao, arXiv:2601.04189v1](https://arxiv.org/abs/2601.04189v1)
(Proposition 1.1 and Theorem 1.3),
[Zhao, arXiv:2508.06423v3](https://arxiv.org/abs/2508.06423v3), and
[SymmetricTensor](../SymmetricTensor/README.md), every self-dual Rankin–Selberg
convolution without an exceptional zero has both factors built from
$\mathrm{GL}_2$ symmetric powers or $\mathrm{GL}_2 \times \mathrm{GL}_2$ tensor
transfers. Proposition 1.1(8) of Thorner–Zhao already excludes exceptional zeros
whenever one factor is self-dual and the other is not self-dual; the open case
addressed here is when both $\mathrm{Sym}^m(\pi)$ and $\Sigma \otimes \chi$ are
self-dual and $\Sigma$ is a genuine cuspidal symplectic representation on
$\mathrm{GL}_4(\mathbb{A}_F)$ rather than a lift from $\mathrm{GL}_2$.

For $\mathrm{GL}_2$ symmetric powers and two-factor $\mathrm{GL}_2$ tensor
transfers, the local character inequality $(2 - A) Q \le 4$ has effective ratio
$2$, for which an $a^4$ multiplier suffices. On $[-2, 2]^2$, tempered symplectic
parameters satisfy the sharp cubic envelope (`Envelope.symplectic_cubic_two`)
$$
4(3 - 2 w) Q \le 27 ,
$$
attained at $(s_1, s_2) = (2, -1/2)$ where $x = 3/2$ and $w = 0$, giving ratio
$9/4 = 2.25$. For $m = 1$, $a^4(P_1(a) - \rho)$ has constant coefficient
$5 - 2\rho$ and $U_2$-coefficient $5 - \rho$, while any window
$G = \sum_{k \ge 2} g_k U_k$ satisfies $[U_2](G^2) \le 5 [U_0](G^2)$ by AM-GM,
forcing $(5 - \rho)/5 < 5 - 2\rho$, i.e., $\rho < 20/9 = 2.2\overline{2} < 9/4$.
Passing to $a^6$ with a six-character square $G = \sum_{r=2}^7 U_{m+r}$
overcomes this barrier uniformly for all $m \ge 1$.

## Automorphic realization

Let $F$ be a fixed number field and $\Sigma$ a unitary cuspidal symplectic
automorphic representation of $\mathrm{GL}_4(\mathbb{A}_F)$ of trivial central
character that is tempered at all unramified finite places, so its exterior
square decomposes as $\Lambda^2(\Sigma) = \mathbf{1} \boxplus W_5$ on
$\mathrm{GL}_6(\mathbb{A}_F)$ with $\mathbf{1}$ absent from $W_5$ (Kim,
*J. Amer. Math. Soc.* 16 (2003), 139–183, Theorem 5.3.1). Over $F = \mathbb{Q}$,
every holomorphic genus-two Siegel cuspidal Hecke eigenform of cohomological
weight $(k_1, k_2)$ with $k_1 \ge k_2 \ge 3$ that is neither CAP nor a Yoshida
lift transfers to such a cuspidal tempered $\Sigma$ (Weissauer, *Lecture Notes
in Math.* 1968 (2009); Pitale–Saha–Schmidt, *Math. Ann.* 360 (2014), 625–667;
for Yoshida lifts $\Sigma$ splits into two $\mathrm{GL}_2$ cusp forms, cf.
Saha–Schmidt, [arXiv:1109.6192](https://arxiv.org/abs/1109.6192), Proposition
3.1(v), which falls under `SymmetricTensor`).

Let $\mathcal{S} = \mathrm{Ram}_{\mathrm{fin}}(\pi) \cup \mathrm{Ram}_{\mathrm{fin}}(\Sigma)$
and $\xi = \chi |\cdot|^{it}$ for a unitary Hecke character $\chi$ and $t \in \mathbb{R}$.
Index $\iota$ by all pairs $(v, k)$ with $v \notin \mathcal{S}$ finite and $k \ge 1$,
with common weights $\mu(u, (v, k)) = \frac{\log Nv}{200 \, Nv^{k(1 + u/200)}} \ge 0$
under $w = 200(s - 1)$. Delete the Euler factors at $v \in \mathcal{S}$ from
every companion $L^{\mathcal{S}}(s, \cdot)$: on $|w - 1| \le 12$ one has
$\Re s \ge 0.945$, where every omitted local factor at $v \in \mathcal{S}$
(using $|\alpha_v| \le Nv^{7/64}$ on $\mathrm{GL}_2$ and $|\beta_v| \le Nv^{9/22}$
on $\mathrm{GL}_4, \mathrm{GL}_5$) and archimedean factor is holomorphic and
nonvanishing, so $f(w) = w^r L^{\mathcal{S}}(1 + w/200, \cdot)$ satisfies
`Regular` and has the exact logarithmic derivative over $\iota$. At places
$v \in \mathrm{Ram}_{\mathrm{fin}}(\xi) \setminus \mathcal{S}$, the twisted local
Euler factor is $1$, matching $z_{(v,k)} = 0$ in `SpinorSystem` and
$\lambda_{(v,k)} = 0$ in `AdjointSystem`.

* **All symmetric powers (`Claim.symplecticSpinor`):** Take $F$ totally real and
  $\pi$ a non-CM regular algebraic cuspidal representation of
  $\mathrm{GL}_2(\mathbb{A}_F)$, so $\mathrm{Sym}^n\pi$ is cuspidal for all
  $n \ge 1$ ([Newton–Thorne, Theorem A](https://arxiv.org/abs/2212.03595)). Put
  $\rho_k = \mathrm{Sym}^{2k}\pi \otimes \omega_\pi^{-k}$, and assume no
  isobaric constituent of $W_5$ is isomorphic to $\rho_k$ for $1 \le k \le m + 3$
  (when $W_5$ is cuspidal of degree $5$, only $k = 2$ has matching degree $5$,
  corresponding to $\Sigma$ sharing the projective transfer of
  $\mathrm{Sym}^3(\pi \otimes \eta)$). By Bushnell–Henniart conductor bounds,
  $\log C(\rho_k \times W_5) \ll_F (m + 1) \log((m + 2) C_\pi C_\Sigma)$, so
  $L \asymp_F (m + 1)^2 \log((m + 2) C_\pi C_\Sigma) + (m + 1) \log(C_\chi (3 + |t|)^{[F:\mathbb{Q}]})$
  satisfies all budgets $L / (m + 1)$ and excludes exceptional zeros for
  $L(s, \mathrm{Sym}^m(\pi) \times (\Sigma \otimes \chi))$ for every $m \ge 1$
  (including $m = 1$, Furusawa's degree-eight $\mathrm{GL}_2 \times \mathrm{GSp}_4$
  spinor $L$-function).
* **Maaß adjoints (`Claim.adjointSpinor`):** Over any number field $F$ admitting
  such a tempered $\Sigma$ (in particular $F = \mathbb{Q}$), let $\pi$ be any
  non-polyhedral cuspidal representation of $\mathrm{GL}_2(\mathbb{A}_F)$
  (including non-algebraic Maaß cusp forms), so $\rho_1 = \mathrm{Ad}(\pi)$ and
  $\rho_2 = \mathrm{Sym}^4\pi \otimes \omega_\pi^{-2}$ are cuspidal (Gelbart–Jacquet;
  Kim 2003). Assuming neither $\rho_1$ nor $\rho_2$ is a constituent of $W_5$,
  all eight companions ($U_1, U_2, \Sigma \otimes \xi, \rho_2 \times (\Sigma \otimes \xi),
  W_5, \rho_1 \times W_5, \rho_2 \times W_5$ and target $\mathrm{Ad}(\pi) \times (\Sigma \otimes \xi)$)
  are entire, and the identity
  $(3 + 2\lambda x + w)(13 + 21 U_1(a) + 9 U_2(a)) = (3 + 2\lambda x + w)(3 a^2 - 1)^2 \ge 0$
  places weight $42$ on the target against sole pole weight $39$ on $\zeta_F$.

## Proof and witness map

* `Envelope` proves `4(3 - 2w) Q ≤ 27` and the scaled local penalty inequality
  `local_spinor_six`.
* `SpinorWindow` expands $4 a^6 P_m(a) - 9 a^6$ in $U_k(a)$ and proves the
  $24$-of-$36$ triple-endpoint bound `high_triple` on six consecutive characters.
* `SpinorMargin` bounds the mixed $a^6 P_m w$ and $a^{12} P_m$ moments and
  derives `incompatible_spinor`.
* `Adjoint` proves `Claim.adjointSpinor` from the bilinear factorization.
* `Solution` exports `symplecticSpinor` and `adjointSpinor`.
* `Witness` verifies independent finite-quadrature realizations of
  `SpinorSystem` (for every $m$) and `AdjointSystem` with $w = \pm 1 \ne 0$ and
  nonconstant target $w + 7$, plus `endpoint_obstruction` showing that relaxing
  $|s_i| \le 2$ to $|s_i| \le 1 + \sqrt{2}$ in the pointwise model allows a zero
  at $0$ for arbitrarily high moment cutoffs $K$.
