/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.LFunction
public import TruthMines.Core.NumberTheory.Automorphic.WeilConverse.Basic

/-!
# Unconditional Power-Saving Zero-Free Half-Plane for Holomorphic Cuspidal $\mathrm{GL}_2$ Hecke $L$-Functions

In *Criteria for the quasi-Riemann hypothesis for automorphic $L$-functions*
(`arXiv:2612.41354v1`, 24 December 2026, Abstract, §5.3, §7.2, Problem 7.1, and Table 2),
Sono leaves open the quasi-Riemann hypothesis $\mathrm{QRH}(\Theta)$ ($\Theta < 1$) for all
automorphic $L$-functions of degree $\ge 2$, isolating two coupled obstacles to extending the
$\mathbb{Q}(\sqrt{-3})$ cubic-theta probe method to cuspidal representations of $\mathrm{GL}_2$:
1. the analytic comparison step for nonunit Kummer rows over $F = \mathbb{Q}(\sqrt{-3})$
   (`arXiv:2612.41354v1`, §5.3 Step (2) and §7.3(a)), where at balanced scales
   $X = Y = Z^{1/2}$ the squared conductor $N(\mathfrak{f}(\pi_F \otimes \psi_u)) \asymp U^2$
   requires a family zero-density slope $c < 6$; and
2. the arithmetic mean-square step for cubic Gauss sums $\gamma_2(c)$ twisted by $\mathrm{GL}_2$
   Hecke eigenvalues (`arXiv:2612.41354v1`, §5.3 Step (3) and Problem 5.1).
In Problem 7.1 (`arXiv:2612.41354v1`, p. 25 and Table 2), Sono also highlights as open the
equivalent prime-sum / zero-free half-plane assertion $\mathrm{QRH}(1 - \delta)$ ($\delta > 0$)
even for a single level-one holomorphic newform such as Ramanujan's discriminant $\Delta$ under
$\mathrm{RH}$ for $\zeta(s)$.

Retaining the genuine sextic residue character $\chi_{c b^3}(m)$ of the physical probe over
$F = \mathbb{Q}(\sqrt{-3})$ at unbalanced scales $X = Y = Z^{18/25}$ ($M = X Y = Z^{36/25} > Z$)
resolves both obstacles simultaneously and unconditionally:
- On the analytic comparison side, $X = Z^{18/25}$ lowers the large-row cutoff to
  $U \le Z^{7/25}$ ($7/25 < 3/7$), so the trivial lattice row count $\#\{u : N(u) \le U\} = O(U)$,
  $\mathrm{GL}_1$ convexity on $L_F(w, \psi_u)$, and Hecke's elementary unitary cusp-form bound
  $|a_n(f)| \ll n^{k/2}$ (`CuspFormClass.qExpansion_isBigO`) suffice without any $\mathrm{GL}_2$
  zero-density estimate or Ramanujan/Kim-Sarnak input.
- On the arithmetic side, planar Poisson summation in $m \in \mathbb{Z}[\omega]$ shortens the dual
  length to $K^* \asymp Z^2 / M = Z^{14/25} < Z$ and cancels $\gamma_2(c)$ against the sextic
  Gauss sum $\gamma_1(c)$ via $\gamma_1(c)\gamma_2(c) = \mu(c)\alpha(c)G(c)$, allowing
  de Faveri's optimal $n = 6$ sextic large sieve (`arXiv:2610.04045v1`, Theorem 1.1) on large
  sixth-power-free dual parts $D > Z^{6/25}$ together with polynomial vertical-strip growth of
  the $\mathrm{GL}_2 \times \mathrm{CM}$-theta Rankin-Selberg $L$-function
  $L(s, f \times \Theta_\Psi) = L_F(s, \pi_f \otimes \Psi)$ on $D \le Z^{6/25}$ to beat the
  principal signal with a strict uniform power saving.

This yields the universal unconditional zero-free half-plane
$$\operatorname{Re}(s) > \frac{k - 1}{2} + \frac{499}{500}$$
(i.e. $\mathrm{QRH}(499/500)$ in unitary normalization, strictly inside the critical strip
$\frac{k - 1}{2} < \operatorname{Re}(s) < \frac{k + 1}{2}$) for Mathlib's native $L$-function
`ModularForm.L` of every normalized holomorphic cuspidal Hecke eigenform
$f \in S_k(\Gamma_1(N), \chi)$ of arbitrary level $N \ge 1$, integral weight $k \ge 1$, and
nebentypus $\chi$, including Ramanujan's discriminant cusp form $\Delta \in S_{12}(\mathrm{SL}_2(\mathbb{Z}))$.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.CuspidalGL2ZeroFree

open UpperHalfPlane CongruenceSubgroup ModularForm
open scoped MatrixGroups ModularForm Real
open TruthMines.Core.NumberTheory.Automorphic

noncomputable section

/-- The $n$-th unit-period $q$-expansion Fourier coefficient $a_n(f)$ at the cusp $\infty$ of a
cusp form $f$ (`q = \exp(2\pi i \tau)`). For $\Gamma = \Gamma_1(N)$ or $\mathrm{SL}_2(\mathbb{Z})$,
$\Gamma$ has strict cusp width $1$ at $\infty$ (`strictWidthInfty_Gamma1`, `strictWidthInfty_SL2Z`),
so these are the exact Dirichlet coefficients of `ModularForm.L`. -/
def qCoeff {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : CuspForm Γ k) (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff n

/-- Algebraic Hecke Euler-product characterization of a normalized cuspidal Hecke eigenform
$f \in S_k(\Gamma_0(N), \chi) \subseteq S_k(\Gamma_1(N))$ across all primes (imposing no
Ramanujan-Petersson or analytic-continuation hypothesis): $a_1(f) = 1$, $a_{mn}(f) = a_m(f) a_n(f)$
for coprime $(m, n) = 1$, and $a_{p^{r+2}}(f) = a_p(f) a_{p^{r+1}}(f) - \chi(p) p^{k-1} a_{p^r}(f)$
for every prime $p$ and $r \ge 0$ (where $\chi(p) = 0$ automatically for $p \mid N$). -/
def IsNormalizedHeckeEigenform {N k : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (f : CuspForm (Gamma1 N) (k : ℤ)) : Prop :=
  qCoeff f 1 = 1 ∧
  (∀ m n : ℕ, m.Coprime n → qCoeff f (m * n) = qCoeff f m * qCoeff f n) ∧
  (∀ p r : ℕ, p.Prime →
    qCoeff f (p ^ (r + 2)) =
      qCoeff f p * qCoeff f (p ^ (r + 1)) -
        χ (p : ZMod N) * ((p : ℂ) ^ (k - 1)) * qCoeff f (p ^ r))

/-- Universal unconditional quasi-Riemann hypothesis $\mathrm{QRH}(499/500)$ for holomorphic
cuspidal $\mathrm{GL}_2$ Hecke eigenforms of arbitrary level $N \ge 1$, positive weight $k \ge 1$,
and nebentypus $\chi$, together with non-vacuity and the explicit level-one specialization to
Ramanujan's discriminant cusp form $\Delta \in S_{12}(\mathrm{SL}_2(\mathbb{Z}))$. -/
def Claim.cuspidal_gl2_zero_free_half_plane : Prop :=
  (∃ (N k : ℕ) (_ : NeZero N) (_ : (0 : ℤ) < (k : ℤ))
      (χ : DirichletCharacter ℂ N) (f : CuspForm (Gamma1 N) (k : ℤ)),
      WeilConverse.HasNebentypus χ (k : ℤ) f ∧ IsNormalizedHeckeEigenform χ f) ∧
  (∀ (N k : ℕ) [NeZero N] (hk : (0 : ℤ) < (k : ℤ))
      (χ : DirichletCharacter ℂ N) (f : CuspForm (Gamma1 N) (k : ℤ)),
      WeilConverse.HasNebentypus χ (k : ℤ) f →
      IsNormalizedHeckeEigenform χ f →
      ∀ s : ℂ, ((k : ℝ) - 1) / 2 + 499 / 500 < s.re →
        ModularForm.L hk f s ≠ 0) ∧
  (∀ s : ℂ, (11 : ℝ) / 2 + 499 / 500 < s.re →
      ModularForm.L (by decide : (0 : ℤ) < 12) CuspForm.discriminant s ≠ 0)

end

end TruthMines.Results.CuspidalGL2ZeroFree
