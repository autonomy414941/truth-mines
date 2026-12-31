# Zero exclusion for symmetric powers and Maaß adjoints against symplectic spinor lifts

[Statement](Statement.lean), [proof](Solution.lean), and independent
[quadrature realizations](Witness.lean) of `Claim.symplecticSpinor` and
`Claim.adjointSpinor`.

For two real reciprocal-pair traces $s_1, s_2 \in [-2, 2]$ of a tempered
degree-four unitary symplectic parameter of trivial symplectic multiplier, write
the standard (spinor) trace $x = s_1 + s_2$, its square $Q = (s_1 + s_2)^2$, and
the reduced degree-five exterior-square trace $w = 1 + s_1 s_2$ from
$\Lambda^2(\Sigma) = \mathbf{1} \boxplus W_5$.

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

`Claim.adjointSpinor` is independent of `Claim.symplecticSpinor` at $m = 2$:
`Claim.symplecticSpinor` at $m = 2$ requires companions for even symmetric
powers through $U_{18}$ ($\mathrm{Sym}^{36}\pi$, currently available only for
regular algebraic cusp forms over totally real fields via Newton–Thorne) as well
as the diagonal companion $Q$, whereas `Claim.adjointSpinor` uses only $U_1$ and
$U_2$ ($\mathrm{Sym}^2\pi$ and $\mathrm{Sym}^4\pi$, unconditionally cuspidal over
any number field for general non-polyhedral $\mathrm{GL}_2$ Maaß cusp forms) and
avoids $\Sigma \times \widetilde{\Sigma}$.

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
$\mathrm{GL}_4(\mathbb{A}_F)$ of trivial symplectic multiplier rather than a
lift from $\mathrm{GL}_2$.

For $\mathrm{GL}_2$ symmetric powers and two-factor $\mathrm{GL}_2$ tensor
transfers, the local character inequality $(2 - A) Q \le 4$ has effective ratio
$2$, for which an $a^4$ multiplier suffices. On $[-2, 2]^2$, tempered symplectic
parameters satisfy the sharp cubic envelope (`Envelope.symplectic_cubic_two`)
$$
4(3 - 2 w) Q \le 27 ,
$$
attained at $(s_1, s_2) = (2, -1/2)$ where $x = 3/2$ and $w = 0$, giving ratio
$\rho = 9/4 = 2.25$. At $m = 1$, $P_1(a) = 1 + U_1(a)$ has $[U_2](P_1) = 0$ and
$a^4(P_1(a) - \rho) = (5 - 2\rho) U_0 + (9 - 3\rho) U_1 + (5 - \rho) U_2 + U_3$.
Because $U_2(a) = a^4 - 3a^2 + 1 \le 5$ on $[-2, 2]$ with strict inequality on
$(-2, 2)$, Sato–Tate orthogonality on $d\mu_{\mathrm{ST}}(a) = \frac{\sqrt{4 - a^2}}{2\pi}\,da$
forces every nonzero nonnegative polynomial $\Psi(a) \ge 0$ on $[-2, 2]$ (such
as any sum of squares $\sum_r G_r(a)^2$) to satisfy
$[U_2](\Psi) = \int_{-2}^2 \Psi U_2 \, d\mu_{\mathrm{ST}} < 5 \int_{-2}^2 \Psi \, d\mu_{\mathrm{ST}} = 5 [U_0](\Psi)$.
Covering the negative $U_2$-term $-c_0(5 - \rho) U_2$ in $-c_0 a^4(P_1(a) - \rho)$
while maintaining a strict pole deficit $[U_0](\Psi) < c_0(5 - 2\rho)$ therefore
forces $5 - \rho \le [U_2](\Psi)/c_0 < 5 [U_0](\Psi)/c_0 < 5(5 - 2\rho)$, i.e.,
$\rho < 20/9 = 2.2\overline{2} < 9/4$. Passing to $a^6$ with a six-character
square $G = \sum_{r=2}^7 U_{m+r}$ overcomes this barrier uniformly for all
$m \ge 1$.

## Automorphic realization and relative disk bounds

Let $F$ be a fixed number field and $\Sigma$ a unitary cuspidal symplectic
automorphic representation of $\mathrm{GL}_4(\mathbb{A}_F)$ of trivial
symplectic multiplier (in particular trivial central character) that is tempered
at all unramified finite places, so its exterior square decomposes as
$\Lambda^2(\Sigma) = \mathbf{1} \boxplus W_5$ on $\mathrm{GL}_6(\mathbb{A}_F)$
with $\mathbf{1}$ absent from $W_5$ (Kim, *J. Amer. Math. Soc.* 16 (2003),
139–183, Theorem 5.3.1). Over $F = \mathbb{Q}$, every full-level
($\mathrm{Sp}_4(\mathbb{Z})$) holomorphic genus-two Siegel cuspidal Hecke
eigenform of cohomological weight $(k_1, k_2)$ with $k_1 \ge k_2 \ge 3$ that is
not a Saito–Kurokawa (CAP) lift transfers to such a cuspidal tempered $\Sigma$
of trivial symplectic multiplier (Weissauer, *Lecture Notes in Math.* 1968
(2009); Pitale–Saha–Schmidt, *Math. Ann.* 360 (2014), 625–667,
[arXiv:1106.5611](https://arxiv.org/abs/1106.5611)); more generally, at
arbitrary level any non-CAP, non-endoscopic cohomological ($k_1 \ge k_2 \ge 3$)
cuspidal $\mathrm{GSp}_4$ eigenform of trivial central character transfers with
trivial symplectic multiplier (since the $\mathrm{GL}_4$ symplectic multiplier
equals the $\mathrm{GSp}_4$ central character, cf.
[Boxer–Calegari–Gee–Pilloni, §2.9](https://www.ma.imperial.ac.uk/~tsg/Index_files/abeliansurfacesmodular.pdf)
and [Gee–Taïbi, arXiv:1807.03988](https://arxiv.org/abs/1807.03988)). For
endoscopic (Yoshida) lifts, $\Sigma$ splits into two $\mathrm{GL}_2$ cusp forms
$\tau_1 \boxplus \tau_2$ (Saha–Schmidt,
[arXiv:1109.6192](https://arxiv.org/abs/1109.6192), Proposition 3.1(v)), whose
convolutions against $\mathrm{Sym}^m\pi$ reduce to separate $\mathrm{GL}_2$
partners (covered by `SymmetricTensor` when $\pi$ and $\tau_i$ satisfy the
non-dihedral and twist-inequivalence hypotheses of
[SymmetricTensor/README.md](../SymmetricTensor/README.md)).

Let $\mathcal{S} = \mathrm{Ram}_{\mathrm{fin}}(\pi) \cup \mathrm{Ram}_{\mathrm{fin}}(\Sigma)$
(so $|\mathcal{S}| \le \sum_{v \in \mathcal{S}} \frac{\log Nv}{\log 2} \ll_F \log(e C_\pi C_\Sigma)$)
and $\xi = \chi |\cdot|^{it}$ for a unitary Hecke character $\chi$ and $t \in \mathbb{R}$.
Index $\iota$ by all pairs $(v, k)$ with $v \notin \mathcal{S}$ finite and $k \ge 1$,
with common weights $\mu(u, (v, k)) = \frac{\log Nv}{200 \, Nv^{k(1 + u/200)}} \ge 0$
under $w = 200(s - 1)$. Delete the Euler factors at $v \in \mathcal{S}$ from
every companion $L^{\mathcal{S}}(s, D_0)$. By Luo–Rudnick–Sarnak
([Thorner–Zhao, arXiv:2601.04189v1, (2.1)–(2.4)](https://arxiv.org/pdf/2601.04189)),
over any number field $F$ a unitary cuspidal representation of degree $d$ has
finite and archimedean local parameters bounded in exponent by
$1/2 - 1/(d^2 + 1)$, giving $\theta_{\rho_1} \le 2/5$ ($d = 3$),
$\theta_\Sigma \le 15/34$ ($d = 4$; $9/22$ over $\mathbb{Q}$ by
[Blomer–Brumley, Theorem 1](https://arxiv.org/pdf/1003.0559)), and
$\theta_{W_5}, \theta_{\rho_2} \le 6/13$ ($d \le 5$; $7/16$ on $\mathrm{GL}_5$
over $\mathbb{Q}$ by Blomer–Brumley), while in `Claim.symplecticSpinor`
Ramanujan for regular algebraic Hilbert cusp forms (Blasius 2006; Caraiani 2012)
and all-place local-global compatibility in
[Newton–Thorne, Theorem A](https://arxiv.org/abs/2212.03595) give
$\theta_{\mathrm{Sym}^n\pi} = 0$ at every place. Every companion $D_0$ used
below therefore has combined local finite and archimedean exponent at most
$6/13 + 6/13 = 12/13 < 0.945$. On $|w - 1| \le 12$ one has $\Re s \ge 0.945$, so
every omitted local factor at $v \in \mathcal{S}$ and every archimedean Gamma
factor is holomorphic and nonvanishing. At places
$v \in \mathrm{Ram}_{\mathrm{fin}}(\xi) \setminus \mathcal{S}$, the twisted local
Euler factor is $1$, matching $z_{(v,k)} = 0$ in `SpinorSystem` and
$\lambda_{(v,k)} = 0$ in `AdjointSystem`.

To establish the uniform relative disk bound
$\sup_{|w - 1| \le 12} |f(w)| \le e^B |f(1)|$ (the growth conjunct of `EulerHalfDisk.Regular B f`) for
$f(w) = w^r L^{\mathcal{S}}(1 + w/200, D_0)$ (where $D_0$ has degree $K$ and is
entire except for a pole of order $r \in \{0, 1\}$ at $s = 1$), we follow the
two-step argument of [papers/symmetric-tensor/main.tex, §4](../../../papers/symmetric-tensor/main.tex):

1. **Disk upper bound:** After normalizing central-character vertical shifts onto
   the archimedean parameters, $|\log L(s, D_0)| = O_F(K)$ on $\Re s = 3$, while
   on $\Re s = -2$ the functional equation and Stirling's formula bound
   $L(s, D_0)$ by $\exp(O_F(\log C_{D_0}))(3 + |\Im s|)^{5 K [F:\mathbb{Q}]/2}$.
   Phragmén–Lindelöf applied to
   $(s - 1)^r L(s, D_0) / (s + 4)^{3 K [F:\mathbb{Q}] + 2}$ on $-2 \le \Re s \le 3$
   gives $\sup_{|w - 1| \le 12} |w^r L(1 + w/200, D_0)| \le \exp(O_F(\log C_{D_0} + K))$.
   For each $v \in \mathcal{S}$ and $\Re s \ge 0.945$, $|L_v(s, D_0)^{-1}| \le 2^K$,
   so deleting $\mathcal{S}$ multiplies the upper bound by at most
   $2^{K |\mathcal{S}|} = \exp(O_F(K \log(e C_\pi C_\Sigma)))$, yielding
   $\sup_{|w - 1| \le 12} \log|f(w)| \ll_F \log C_{D_0} + K \log(e C_\pi C_\Sigma)$.
2. **Reciprocal bound at the disk center $w = 1$ ($s_0 = 1 + 1/200$):** For any
   self-conjugate diagonal $\sigma \times \widetilde{\sigma}$
   ($\sigma \in \{\mathbf{1}, \rho_k, \Pi, \Sigma, W_5\}$), every good-prime
   Euler-logarithm coefficient $|a_\sigma(v^k)|^2$ at $v \notin \mathcal{S}$ is
   nonnegative, so
   $0 \le \log L^{\mathcal{S}}(s_0, \sigma \times \widetilde{\sigma}) \ll_F \log C_{\sigma \times \widetilde{\sigma}} + (\deg \sigma)^2 \log(e C_\pi C_\Sigma)$
   by evaluating step 1 at $w = 1$ (in particular $|f(1)| \ge 1$ directly for
   $\zeta_F^{\mathcal{S}}$ and $\Sigma \times \widetilde{\Sigma}$). For any
   product $D_0 = \sigma_1 \times (\sigma_2 \otimes \xi_0)$ with
   $|\xi_0(v^k)| \le 1$, Cauchy–Schwarz on the good Euler logarithms gives
   $$
   \bigl|\log|f(1)|\bigr| \le \sum_{v \notin \mathcal{S},\, k \ge 1}
   \frac{|a_{\sigma_1}(v^k) a_{\sigma_2}(v^k)|}{k \, Nv^{k s_0}} \le
   \Bigl(\log L^{\mathcal{S}}(s_0, \sigma_1 \times \widetilde{\sigma_1}) \,
         \log L^{\mathcal{S}}(s_0, \sigma_2 \times \widetilde{\sigma_2})\Bigr)^{1/2} .
   $$

Applying steps 1 and 2 to the two systems gives the stated budgets:

* **All symmetric powers (`Claim.symplecticSpinor`):** Take $F$ totally real and
  $\pi$ a non-CM regular algebraic cuspidal representation of
  $\mathrm{GL}_2(\mathbb{A}_F)$, so $\Pi = \mathrm{Sym}^m\pi$ and
  $\rho_k = \mathrm{Sym}^{2k}\pi \otimes \omega_\pi^{-k}$ are cuspidal for all
  $m, k \ge 1$ ([Newton–Thorne, Theorem A](https://arxiv.org/abs/2212.03595)).
  Assume no isobaric constituent of $W_5$ is isomorphic to $\rho_k$ for
  $1 \le k \le m + 3$. Then every companion $\rho_k \times W_5$ ($0 \le k \le m + 3$)
  is entire, and the target $L(s, \mathrm{Sym}^m\pi \times (\Sigma \otimes \xi))$
  is also entire for every $m \ge 1$ and $\xi$ (immediate for $m \ne 3$ by
  $m + 1 \ne 4$, while at $m = 3$ an isomorphism $\Sigma \cong \mathrm{Sym}^3\pi \otimes \psi^{-1}$
  would give $\mathbf{1} \boxplus W_5 = \Lambda^2(\Sigma) = (\omega_\pi^3 \psi^{-2}) \boxplus (\rho_2 \otimes \omega_\pi^3 \psi^{-2})$,
  forcing $\omega_\pi^3 \psi^{-2} = \mathbf{1}$ by cuspidality of the degree-five
  lift $\rho_2$ and hence $W_5 \cong \rho_2$). Put $M = m + 1$,
  $D = \log\bigl((e M)^{[F:\mathbb{Q}]} C_\pi C_\Sigma\bigr)$, and
  $H = \log\bigl(C_\chi (3 + |t|)^{[F:\mathbb{Q}]}\bigr)$. By the Weil–Deligne
  symmetric-power conductor bound $a(\mathrm{Sym}^n V \otimes \det(V)^h) \le (n + 1) a(V)$
  via all-place local-global compatibility in Newton–Thorne and Rankin–Selberg
  conductor estimates ([Thorner–Zhao, (2.8) and Lemma 3.4](https://arxiv.org/pdf/2601.04189)),
  $\log C_{\rho_k}, \log C_{\rho_k \times W_5} \ll_F M D$ ($k \le 2m + 14$),
  $\log C_{\rho_k \times \widetilde{\rho_k}}, \log C_{\Pi \times \widetilde{\Pi}} \ll_F M^2 D$,
  $\log C_{\Sigma \times \widetilde{\Sigma}}, \log C_{W_5 \times \widetilde{W_5}} \ll_F D$,
  and $\log C_{\Pi \times (\Sigma \otimes \xi)} \ll_F M(D + H)$. For $U_k$
  ($\sigma_2 = \mathbf{1}$) and $w U_k$ ($\sigma_2 = W_5$), step 1 gives
  $\sup_{|w-1|\le 12} \log|f(w)| \ll_F M D$ and step 2 gives
  $\bigl|\log|f(1)|\bigr| \le (O_F(M^2 D) \cdot O_F(D))^{1/2} \ll_F M D$, so
  $\sup_{|w-1|\le 12} \log(|f(w)|/|f(1)|) \ll_F M D$. For the target
  $\Pi \times (\Sigma \otimes \xi)$, step 1 costs $O_F(M(D + H))$ and step 2
  costs $(O_F(M^2 D) \cdot O_F(D))^{1/2} \ll_F M D$, while $\Sigma \times \widetilde{\Sigma}$
  costs $O_F(D)$. Choosing an effective
  $L = C_F(M^2 D + M H)$ ($C_F \ge 1$) satisfies budget $L$ for the target and
  diagonal and $L / M \ge C_F M D$ for all $U_k$ and $w U_k$, excluding
  exceptional zeros of $L(s, \mathrm{Sym}^m(\pi) \times (\Sigma \otimes \chi))$
  for every $m \ge 1$ (including $m = 1$, Furusawa's degree-eight
  $\mathrm{GL}_2 \times \mathrm{GSp}_4$ spinor $L$-function).
* **Maaß adjoints (`Claim.adjointSpinor`):** Over any number field $F$ admitting
  such a tempered $\Sigma$ (in particular $F = \mathbb{Q}$), let $\pi$ be any
  non-polyhedral cuspidal representation of $\mathrm{GL}_2(\mathbb{A}_F)$
  (including non-algebraic Maaß cusp forms without assuming unramified
  Ramanujan), so $\rho_1 = \mathrm{Ad}(\pi)$ and
  $\rho_2 = \mathrm{Sym}^4\pi \otimes \omega_\pi^{-2}$ are cuspidal of degrees
  $3$ and $5$ (Gelbart–Jacquet; Kim 2003). The twisted products $\Sigma \otimes \xi$,
  $\rho_1 \times (\Sigma \otimes \xi)$ ($3 \ne 4$), and
  $\rho_2 \times (\Sigma \otimes \xi)$ ($5 \ne 4$) are unconditionally entire by
  cuspidality and distinct degrees, and assuming neither $\rho_1$ nor $\rho_2$
  is an isobaric constituent of $W_5$ ($\mathbf{1} \not\hookrightarrow W_5$ by
  Kim 2003), $W_5$, $\rho_1 \times W_5$, and $\rho_2 \times W_5$ are also entire.
  All nine functions have bounded degree $K \le 25$,
  $\log C_{D_0} \ll_F \log\bigl(e C_\pi C_\Sigma C_\chi (3 + |t|)^{[F:\mathbb{Q}]}\bigr)$
  by Bushnell–Henniart conductor bounds, and diagonal upper bounds
  $\log L^{\mathcal{S}}(s_0, \sigma \times \widetilde{\sigma}) \ll_F \log(e C_\pi C_\Sigma)$
  for $\sigma \in \{\mathbf{1}, \rho_1, \rho_2, \Sigma, W_5\}$, so steps 1 and 2
  establish the growth conjunct of `EulerHalfDisk.Regular L f` for all nine functions with an
  effective logarithmic budget
  $$
  L = C'_F \log\bigl(e C_\pi C_\Sigma C_\chi (3 + |t|)^{[F:\mathbb{Q}]}\bigr)
  $$
  ($C'_F \ge 1$). The bilinear factorization
  $(3 + 2\lambda x + w)(13 + 21 U_1(a) + 9 U_2(a)) = (3 + 2\lambda x + w)(3 a^2 - 1)^2 \ge 0$
  places weight $42$ on the target against sole pole weight $39$ on $\zeta_F$,
  excluding exceptional zeros on
  $\sigma \ge 1 - c'_F / \log\bigl(e C_\pi C_\Sigma C_\chi (3 + |t|)^{[F:\mathbb{Q}]}\bigr)$.

## Proof and witness map

* `Envelope` proves `4(3 - 2w) Q ≤ 27` and the scaled local penalty inequality
  `local_spinor_six`.
* `SpinorWindow` expands $4 a^6 P_m(a) - 9 a^6$ in $U_k(a)$ and proves the
  $24$-of-$36$ triple-endpoint bound `high_triple` on six consecutive characters.
* `SpinorMargin` bounds the mixed $a^6 P_m w$ and $a^{12} P_m$ moments and
  derives `incompatible_spinor`.
* `Solution` proves and exports `symplecticSpinor` and `adjointSpinor`.
* `Witness` verifies independent finite-quadrature realizations of
  `SpinorSystem` (for every $m$) and `AdjointSystem` with $w = \pm 1 \ne 0$ and
  nonconstant target $w + 7$.
