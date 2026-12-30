# All-Spin Extremal $S^3$ Myers–Perry Smooth Local Killing Collar Rigidity: Functional-Analytic Audit, Pole-Free Cartesian `Statement.lean`, and Proof Blueprint

## 1. Strict `AGENTS.md` / `REVIEW.md` Audit Summary

### 1.1 Verdict and Prior-Art Disjointness

The local smooth ($C^\infty$) Killing-collar proof for all positive-spin ($a > 0, b > 0$) extremal five-dimensional $S^3$ Myers–Perry horizon data via the perpendicular twist gap $1 - d_{\mathrm{MP}}^2 = \frac{4ab}{(a+b)^2} > 0$, a frequency-dependent Carleman estimate, an elliptic $H^2$ estimate modulo the Hopf generator, and a nonlinear vacuum wave–transport bootstrap is **mathematically complete, functional-analytically sound, and disjoint from all prior literature and repository results**:

1. **Disjointness from `#1868` (`TruthMines.Results.FiveDimDegenerateHawkingRigidity`)**:
   - `#1868` requires an **irrational** angular-velocity ratio $\Omega_2 / \Omega_1 \notin \mathbb{Q}$ together with the uncalibrated native subcritical lapse–twist predicate `IsSubcriticalTwistHorizon5`. As documented in `TruthMines/Results/FiveDimDegenerateHawkingRigidity/README.md`, **every** regular asymptotically flat extremal 5D Myers–Perry black hole with two nonzero spins $a, b > 0$ satisfies $r_+^2 = ab$ and $\Omega_1 = \frac{a}{r_+^2 + a^2} = \frac{1}{a+b} = \frac{b}{r_+^2 + b^2} = \Omega_2$, so $\Omega_2 / \Omega_1 = 1 \in \mathbb{Q}$ (rational $1\!:\!1$ Hopf resonance) and lies **completely outside** `#1868`.
   - In the supercritical spin regime $(a + b)^2 \ge 36 a b$ (equivalently $d_{\mathrm{MP}}^2 = \frac{(a-b)^2}{(a+b)^2} \ge \frac{8}{9}$, e.g. $(a, b) = (49, 1)$ where $\frac{(a+b)^2}{ab} = \frac{2500}{49} > 36$ and $d_{\mathrm{MP}}^2 = \frac{576}{625} > \frac{8}{9}$), any fixed-rate $\alpha = \frac{2}{9}$ radial-only Carleman weight fails symbol pseudoconvexity ($d_{\mathrm{MP}}^2 \ge 4\alpha$), whereas the frequency-dependent Carleman exponent $\Phi_m(x)$ exploits $\Delta := 1 - d_{\mathrm{MP}}^2 = \frac{4ab}{(a+b)^2} > 0$ for **all** $a > 0, b > 0$.
2. **Disjointness from External Literature and 4D Results**:
   - S. Hollands and A. Ishibashi (*Commun. Math. Phys.* **291** (2009), 443–471, `https://arxiv.org/abs/0809.2659`, §2) prove all-order transverse Taylor vanishing $\partial_r^j \mathcal{L}_Z g|_{\mathcal{H}} = 0$ in the periodic ($N = 1$) degenerate case, then invoke **real analyticity** ($C^\omega$) to extend $Z$ off $\mathcal{H}$.
   - O. L. Petersen (`https://arxiv.org/abs/1802.10057`, `https://arxiv.org/abs/1903.09135`) treats non-degenerate ($\kappa \ne 0$) compact Cauchy horizons and gives scalar counterexamples at $\kappa = 0$.
   - Y. Zhou (`https://arxiv.org/abs/2611.11495`, Theorem 1.1) assumes at entry an already-Killing degenerate horizon generator plus a spacelike-graph condition forcing positive cosmological constant $\Lambda > 0$.
   - 4D degenerate-horizon local rigidity (`TruthMines.Results.RotatingDegenerateHawkingRigidity`; T. Tanaka, `https://hexagonmath.org/2612.07325v1`) treats $S^2$ cross-sections in 4D where the horizon rotation and twist are collinear ($d_{\mathrm{4D}} = 0$ perpendicular to $s$), so no indefinite toroidal commutator $\det \mathsf{C}_{\mathrm{MP,tor}} = -\frac{(a-b)^2}{16 ab (a+b)^2 \rho^2} < 0$ or Hopf-quotient $H^2$ derivative-recovery step arises.

### 1.2 Eleven-Point Functional-Analytic Audit Table

Every differential-geometric and functional-analytic step was audited for hidden hypotheses, sign/measure errors, coordinate singularities, and quantifier dependencies:

| Step | Potential Pitfall Audited | Exact Mathematical Resolution |
| :--- | :--- | :--- |
| **A1. Entry hypotheses** | Theorem 1 (§1) listed $\partial_r^j \mathcal{L}_Z g|_{r=0} = 0$ ($j \ge 0$) and $F_0 = \frac{\gamma(k,k)-\Gamma}{\Gamma^2}$ as hypotheses, even though §2.3 derives them. | **Sharpened in `Statement.lean`**: Only 0-th order section metric $q|_{\mathcal{H}} = \gamma_{\mathrm{MP}}(a,b)$ and 1st-order radial twist $\partial_r g_{vA}|_{\mathcal{H}} = h_{\mathrm{MP}}(a,b)$ are assumed on $\mathcal{H}$ (with $\alpha \equiv 0$, or $\langle\kappa\rangle = 0$ via §2.2). $\operatorname{Ric}(L,N)|_{\mathcal{H}} = 0$ determines $F_0$ automatically, and §2.3 proves $\partial_r^j \mathcal{L}_Z g|_{\mathcal{H}} = 0$ for all $j \ge 0$ by vacuum induction without small divisors. |
| **A2. Periodic reslicing (§2.2)** | Whether $[f n, T] = 0$ and $\nabla_{fn}(fn) = 0$ hold when $f$ is nonconstant along $s$. | Because $f$ and $w$ are extended **stationarily** ($Tf = 0, Tw = 0$), on $\mathcal{H}$ we have $n(f) = -s(f)$, so $\nabla_{fn}(fn) = f^2(-s\log f + \alpha)n = 0$ for $s\log f = \alpha$, $[fn, T] = -(Tf)n = 0$, $Tv' = 1$, and $(fn)(v') = f(1 + n(w)) = f(1 + f^{-1} - 1) = 1$. Zero small divisors occur because $s = \Omega Z$ is periodic. |
| **A3. Hopf chart poles ($y \in \{0,1\}$)** | Hopf coordinates $(y = \cos^2\theta, \phi, \psi)$ degenerate on the two Hopf circles $y = 0$ and $y = 1$ in $S^3$. | **Eliminated globally**: Using normalized Cartesian coordinates $n = X / \|X\|$ on $U_{S^3} = \{X \in \mathbb{R}^4 : 1 - r_0 < \|X\| < 1 + r_0\}$, the identity $(a+b)a(dn_1^2+dn_2^2) + (a+b)b(dn_3^2+dn_4^2) = \frac{Q}{4y(1-y)}dy^2 + L_0 a(1-y)d\phi^2 + L_0 b y d\psi^2$ makes $\gamma_{\mathrm{MP}}(a,b)$, $h_{\mathrm{MP}}(a,b)$, and $g_0(a,b)$ globally $C^\infty$, pole-free, and Ricci-flat across all of $U_{S^3}$ (`[CHECK 02]`–`[CHECK 03]`). |
| **A4. Non-divergence $P_A$ vs $-\mathscr{D}^* A \mathscr{D}$** | On unweighted cylinder measure $dx\,d\mu_\gamma$, an uncancelled $W f = \rho^{-1} s f$ first-order term in $-\mathscr{D}^* A' \mathscr{D} - P_{A'}$ would grow like $e^x |m|$. | **Exact Gaussian-null cancellation (`[CHECK 05]`)**: In Gaussian-null gauge $g_{rr} = g_{rA} = 0, g_{vr} = 1$, the exact inverse metric satisfies $g^{vv} \equiv 0, g^{vA} \equiv 0, g^{vr} \equiv 1$ everywhere off $\mathcal{H}$. Under $x = \log(\rho_0 \Gamma / r)$, $(\Gamma g^{-1})^{vv} \equiv 0$, $(\Gamma g^{-1})^{vA} \equiv 0$, and $(\Gamma g^{-1})^{vx} \equiv -\rho^{-1}$ identically. Thus $A^{00} = A^{0i} \equiv 0$ and $A^{10} = A^{01} \equiv 1$ identically: **$(A_*)^{0\nu} = (A_*)^{\mu 0} \equiv 0$**, and $(-\mathscr{D}^* A' \mathscr{D} - P_{A'})f$ has zero $Wf$ coefficient. |
| **A5. Boosted frame regularity ($\rho \to 0$)** | Whether $E_0 = r^{-1}\widetilde{E}_0, E_1 = r\widetilde{E}_1$ creates $r^{-1}$ or $r^{-2}$ singularities in $e_a^\mu, \omega_{ab}{}^c$, or $\mathcal{R}_{abcd}$. | Parallel transport $\nabla_{\partial_r}\widetilde{E}_a = 0$ preserves $g(\widetilde{E}_0, \partial_r) \equiv 1$ and $g(\widetilde{E}_0, \widetilde{E}_0) \equiv 0$, forcing $\widetilde{E}_0^A = O(r)$ and $\widetilde{E}_0^r = O(r^2)$, while $\Gamma^v_{vv} = O(r), \Gamma^D_{vv} = O(r^2), \Gamma^r_{vv} = O(r^3)$ and $R_{vAvB} = O(r^2)$. Hence $e_a^\mu, \omega_{ab}{}^c, \mathcal{R}_{abcd}$ are smooth up to $\rho = 0$ with $O(\rho^\infty)$-flat nonzero $Z$-modes. |
| **A6. Cylinder Lie algebra brackets** | Commuting $W = \rho_0^{-1} e^x s$ in eqs. (19) and (34) could introduce unbounded $e^x$ structure coefficients. | Because $X_2, X_3, X_4$ are chosen **$Z$-invariant** on $S^3$ ($[X_i, Z] = 0$, hence $[X_i, W] = 0$ and $[T, D_\mu] = 0$ for all $\mu$), the only nonzero commutator involving $W$ is $[\partial_x, W] = +1 \cdot W = \mathscr{D}_0$. Every pairwise Lie bracket $[\mathscr{D}_\alpha, \mathscr{D}_\beta] = C_{\alpha\beta}{}^\gamma(y)\mathscr{D}_\gamma$ has $x$-independent smooth bounded structure functions on $[0, \infty)_x \times S^3$. |
| **A7. Multi-index weight inequality eq. (26)** | In $j$-fold products ($j \ge 3$), $k := \sum_{\nu \ne i}|m_\nu|$ can exceed $n := \max_\nu |m_\nu|$ (e.g. $m_1 = m_2 = m_3 = 1 \implies n = 1, k = 2$), where $\Phi_n / n \le \Phi_k / k$ would reverse if applied to $k$ as a single frequency. | **Direct all-$j$ proof (`[CHECK 06]`)**: By $0 \le q \partial_q \Phi_q \le \frac{3}{4}\Phi_q$ and concavity $(1+u)^{3/4} \le 1 + \frac{3}{4}u$ for **all** $u > 0$, $\Phi_{n+k} \le (1 + \frac{k}{n})^{3/4}\Phi_n \le \Phi_n + \frac{3}{4}\sum_{\nu \ne i}\frac{|m_\nu|}{n}\Phi_n$. Since $0 < |m_\nu| \le n$ holds **individually** for each $\nu \ne i$ and $q \mapsto \Phi_q / q$ is strictly decreasing ($\partial_q(\Phi_q/q) \le -\frac{1}{4}q^{-2}\Phi_q < 0$), $\frac{|m_\nu|}{n}\Phi_n \le \Phi_{|m_\nu|}$ for every $\nu \ne i$, proving $\Phi_{|\sum m_\alpha|} \le \Phi_n + \frac{3}{4}\sum_{\nu \ne i}\Phi_{|m_\nu|}$ for all $j \ge 2$ without assuming $k \le n$. |
| **A8. High-frequency $P_A$ conjugation (§5.5)** | Whether conjugating variable-coefficient $P_A$ by the Carleman weight on $u_H$ introduces nonlocal Fourier-projection commutators. | For $|m| > M_* \tau$ ($M_* > 2R_*/|\Omega|, \rho_0 \le 1$), $t_m(x) > 2R_*$ for all $x \ge 0$, so $\Phi_m(x) \equiv \Phi_\infty(x)$ is a **single $m$-independent physical-space radial weight**. Conjugating $-\mathscr{D}^* A(x,y) \mathscr{D}$ by $e^{\Phi_\infty(x)}$ takes place purely in physical space, and Parseval on $u_H(x,\cdot)$ supplies $\|W v(x,\cdot)\|_{L^2(S^3)}^2 \ge 9\lambda_\infty(x)^2 \|v(x,\cdot)\|_{L^2(S^3)}^2$ at $c = \frac{1}{2}$. |
| **A9. Full $\mathscr{D}^2 f_m$ recovery in eq. (36)** | Elliptic $H^2$ estimate (35) for $P^\sharp$ only bounds $(\mathscr{D}')^2 z$ ($\mathscr{D}' = (\partial_x, X_2, X_3, X_4)$), whereas eq. (36) lists full $\mathscr{D}^2 f_m$ including $W = \mathscr{D}_0$. | On mode $m$, $|W \mathscr{D}' f_m| = w_m |\mathscr{D}' f_m| \propto \rho_0^{-1} |m| e^x |\mathscr{D}' f_m|$ and $|W^2 f_m| = w_m^2 |f_m| \propto \rho_0^{-2} m^2 e^{2x} |f_m|$. Multiplying by $\frac{e^{\Phi_m - 2x}}{\tau^2 \langle m \rangle^2}$ bounds both directly by $C \rho_0^{-2} \|e^{\Phi_m}(\mathscr{D}f_m, \tau f_m)\|_2$ (and by A4, $A_* \mathscr{D}^2 u$ only hits $(\mathscr{D}')^2 u$ anyway). |
| **A10. High-frequency elliptic sum (§6.2)** | Replacing $P_{\bar{A}}$ by $P_A$ inside the high-frequency part of $\mathcal{D}$ when $P_A(\zeta u_H)$ leaks outside $\{|m| > M_* \tau\}$. | Writing $P_{\bar{A}}(\zeta u_H) = P_A(\zeta u_H) - A_* \mathscr{D}^2(\zeta u_H)$ and applying $\frac{e^{\Phi_\infty - 2x}}{\tau^2}\langle Z \rangle^{-2}$ over **all** $m \in \mathbb{Z}$, eq. (37) bounds the $A_*$ error by $2(\sum_k \langle k \rangle^2 \|(A_*)_k\|_\infty) \|\frac{e^{\Phi_\infty - 2x}}{\tau^2}\langle Z \rangle^{-2}\mathscr{D}^2(\zeta u_H)\|_2$. Because $\zeta u_H$ itself only has modes $|m| > M_* \tau$, that right-hand factor equals the exact high-frequency part of $\mathcal{D}$ and absorbs for small $\rho_0$. |
| **A11. Bootstrap quantifier order (§7.6)** | Ensuring constants in (42), (45), (47) do not deteriorate as $\rho_0 \downarrow 0$ after $\tau_0$ is chosen. | Under $\rho = \rho_0 e^{-x}$, $\mathscr{D} = (-\rho\partial_\rho, X_2, X_3, X_4, \rho^{-1}s)$ is $\rho_0$-invariant and flatness on $(0, \rho_{\max}]$ gives $\rho^N = \rho_0^N e^{-Nx}$ with $\rho_0$-independent $M_{j,N}$; shrinking $\rho_0 \le 1$ increases $t_m$, preserving (32) and $M_*$, while $\rho_0^{-2}$ in (42b) is multiplied by $\rho_0^4$ in (47). Thus $\rho_1 \to \tau_0 \to \rho_0 \in (0, \rho_1] \to \tau \to \infty$ closes cleanly, and $r \mapsto -r$ gives a full **two-sided** collar $|r| < \varepsilon$. |

## 2. Global Pole-Free Cartesian Geometry and `Statement.lean` Blueprint

### 2.1 Pole-Free Cartesian Representation on `E := Fin 5 → ℝ`

Let `E := Fin 5 → ℝ` with coordinates $(x_0, x_1, x_2, x_3, x_4) = (v, X_1, X_2, X_3, X_4)$, Euclidean 4-radius $\rho_4(x) = \sqrt{x_1^2 + x_2^2 + x_3^2 + x_4^2}$, signed horizon distance $r(x) = \rho_4(x) - 1$, and normalized $S^3$ direction $n_k(x) = x_k / \rho_4(x)$ ($k \in \{1, 2, 3, 4\}$, $n_1^2 + n_2^2 + n_3^2 + n_4^2 = 1$). Set
$$y_{12}(x) = n_1^2 + n_2^2 = 1 - y, \qquad y_{34}(x) = n_3^2 + n_4^2 = y, \qquad u_{a,b}(x) = a\,y_{34}(x) + b\,y_{12}(x) \ge \min(a, b) > 0,$$
$$\varpi_1 = n_1\,dn_2 - n_2\,dn_1, \qquad \varpi_2 = n_3\,dn_4 - n_4\,dn_3, \qquad \Gamma_{a,b}(x) = \frac{(a + b)\,u_{a,b}(x)}{4} > 0.$$
Using $dn_1^2 + dn_2^2 = \frac{dy^2}{4(1-y)} + (1-y)\,d\phi^2$ and $dn_3^2 + dn_4^2 = \frac{dy^2}{4y} + y\,d\psi^2$, the singular factor $\frac{1}{y(1-y)}$ in the Hopf chart cancels identically:
$$\gamma_{\mathrm{MP}}(a, b) = (a + b)a\big(dn_1^2 + dn_2^2\big) + (a + b)b\big(dn_3^2 + dn_4^2\big) + \frac{a + b}{u_{a,b}}\big(a\varpi_1 + b\varpi_2\big)^2.$$
With $\kappa_1 = \frac{(a+b)\sqrt{ab}}{2 u_{a,b}}\big((u_{a,b} + a)\varpi_1 + (u_{a,b} + b)\varpi_2\big)$, $h_{\mathrm{MP}} = \frac{\kappa_1 - d\Gamma_{a,b}}{\Gamma_{a,b}}$, and $F_{0,\mathrm{MP}} = \frac{\gamma_{\mathrm{MP}}(k,k) - \Gamma_{a,b}}{\Gamma_{a,b}^2}$, the full 5D near-horizon metric
$$g_0(a, b) = 2\,dv\,dr + r^2 F_{0,\mathrm{MP}}\,dv^2 + 2 r\,dv\,h_{\mathrm{MP}} + \gamma_{\mathrm{MP}}(a, b)$$
is globally $C^\infty$, Lorentzian of signature $(-,+,+,+,+)$, in exact eikonal Gaussian-null gauge $g_0(\partial_{\rho_4}, V) = V_0$, and exactly Ricci-flat ($\operatorname{Ric}(g_0) \equiv 0$) on $\{x \in E : \rho_4(x) > 0\}$ for all $a > 0, b > 0$ (certified across 18 `(spin, locus)` pairs including both Hopf axes and $(a, b) = (49, 1)$ in `[CHECK 03]`).

### 2.2 Frozen `Statement.lean` Specification (`TruthMines.Results.ExtremalMyersPerryCollarRigidity`)

```lean
/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCalculus
public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature

/-!
# Smooth Local Killing-Collar Rigidity for All-Spin Extremal 5D `S³` Myers–Perry Horizon Data

Formal specification on `ℝ⁵` (`E := Fin 5 → ℝ`) of smooth (`C^∞`, non-analytic) five-dimensional
pure-vacuum (`Ric(g) = 0`) local Killing-collar Hawking rigidity across the **entire** positive-spin
extremal `S³` Myers–Perry horizon branch (`a > 0, b > 0`, including equal spins, subcritical spins,
critical `(a + b)² = 36 a b`, and arbitrarily supercritical `(a + b)² > 36 a b` where radial-only
Carleman pseudoconvexity fails and the physical rational `1 : 1` Hopf resonance `Ω₁ = Ω₂` lies
outside `#1868`). No real analyticity, no off-horizon biaxiality, and no vanishing of higher
transverse `r`-jets is assumed at entry.
-/

@[expose] public section
noncomputable section

open Set Matrix TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Real

namespace TruthMines.Results.ExtremalMyersPerryCollarRigidity

abbrev I := Fin 5
abbrev E := I → ℝ
abbrev MetricField := E → Matrix I I ℝ

def e (i : I) : E := Pi.single i 1

def D (i : I) (f : E → ℝ) (x : E) : ℝ := Coordinate.partialAlong e i f x

def form (m : Matrix I I ℝ) (u v : E) : ℝ := ∑ i, ∑ j, m i j * u i * v j

def rho4 (x : E) : ℝ := Real.sqrt (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)

def signedRad (x : E) : ℝ := rho4 x - 1

def collar (r₀ : ℝ) : Set E := {x | 1 - r₀ < rho4 x ∧ rho4 x < 1 + r₀}

def horizon : Set E := {x | rho4 x = 1}

/-- Outward spatial unit radial normal `∂_{ρ₄} = (0, x₁/ρ₄, x₂/ρ₄, x₃/ρ₄, x₄/ρ₄)`. -/
def radialDir (x : E) : E := fun i =>
  if i = 0 then 0 else x i / rho4 x

def radialDeriv (f : E → ℝ) (x : E) : ℝ :=
  ∑ i : I, radialDir x i * D i f x

/-- Common `2π`-periodic Hopf rotation on `ℝ_v × ℝ⁴` rotating `(x₁, x₂)` and `(x₃, x₄)` by `θ`. -/
def hopfFlow (θ : ℝ) (x : E) : E :=
  ![x 0,
    Real.cos θ * x 1 - Real.sin θ * x 2,
    Real.sin θ * x 1 + Real.cos θ * x 2,
    Real.cos θ * x 3 - Real.sin θ * x 4,
    Real.sin θ * x 3 + Real.cos θ * x 4]

/-- Combined stationary flow `(v, X) ↦ (v + s, hopfFlow (s * Ω) X)` generated by `T = ∂_v + Ω Z`
(for physical extremal 5D Myers–Perry, `Ω = -1 / (a + b)`). -/
def stationaryFlow (Ω s : ℝ) (x : E) : E :=
  ![x 0 + s,
    Real.cos (s * Ω) * x 1 - Real.sin (s * Ω) * x 2,
    Real.sin (s * Ω) * x 1 + Real.cos (s * Ω) * x 2,
    Real.cos (s * Ω) * x 3 - Real.sin (s * Ω) * x 4,
    Real.sin (s * Ω) * x 3 + Real.cos (s * Ω) * x 4]

/-- Global pole-free Cartesian 5D extremal Myers–Perry near-horizon vacuum metric `g₀(a, b)` on
`{x ∈ ℝ⁵ | 0 < rho4 x}` in eikonal Gaussian-null gauge `r = rho4 x - 1`. -/
def reference (a b : ℝ) : MetricField := fun x i j =>
  let r := signedRad x
  let n : I → ℝ := fun k => if k = 0 then 0 else x k / rho4 x
  let dv : I → ℝ := e 0
  let dr : I → ℝ := radialDir x
  let dn : I → I → ℝ := fun k l =>
    if k = 0 then 0 else ((if l = k then (1 : ℝ) else 0) - n k * dr l) / rho4 x
  let w1 : I → ℝ := fun l => n 1 * dn 2 l - n 2 * dn 1 l
  let w2 : I → ℝ := fun l => n 3 * dn 4 l - n 4 * dn 3 l
  let l0 := a + b
  let y12 := n 1 ^ 2 + n 2 ^ 2
  let y34 := n 3 ^ 2 + n 4 ^ 2
  let u := a * y34 + b * y12
  let gam := l0 * u / 4
  let dgam : I → ℝ := fun l =>
    (l0 / 2) * (a * (n 3 * dn 3 l + n 4 * dn 4 l) + b * (n 1 * dn 1 l + n 2 * dn 2 l))
  let kap1 : I → ℝ := fun l =>
    (l0 * Real.sqrt (a * b) / (2 * u)) * ((u + a) * w1 l + (u + b) * w2 l)
  let h : I → ℝ := fun l => (kap1 l - dgam l) / gam
  let gkk := (l0 / (4 * u)) * ((u + a) * b * y12 + (u + b) * a * y34)
  let f0 := (gkk - gam) / (gam ^ 2)
  let awbw : I → ℝ := fun l => a * w1 l + b * w2 l
  dv i * dr j + dr i * dv j +
    r ^ 2 * f0 * dv i * dv j +
    r * (dv i * h j + h i * dv j) +
    l0 * a * (dn 1 i * dn 1 j + dn 2 i * dn 2 j) +
    l0 * b * (dn 3 i * dn 3 j + dn 4 i * dn 4 j) +
    (l0 / u) * awbw i * awbw j

/-- Smooth 5D pure-vacuum (`Ric(g) = 0`) stationary degenerate Gaussian-null collar on `collar r₀`
whose leading intrinsic horizon cross-section metric and radial twist 1-form on `horizon` match the
extremal Myers–Perry horizon data `(a, b)`, with **no** assumption on `∂_r² g_{00}|_H` or on any
higher transverse `r`-jets and **no** off-horizon rotational symmetry hypothesis. -/
structure ExtremalMPHorizonCollarVacuum (a b Ω r₀ : ℝ) (g : MetricField) : Prop where
  rad_pos : 0 < r₀
  rad_lt_one : r₀ < 1
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (collar r₀)
  symmetric : ∀ x ∈ collar r₀, (g x).IsSymm
  determinant : ∀ x ∈ collar r₀, (g x).det < 0
  stationary_isometry : ∀ s, ∀ x ∈ collar r₀, ∀ u v,
    form (g (stationaryFlow Ω s x))
      (fderiv ℝ (stationaryFlow Ω s) x u) (fderiv ℝ (stationaryFlow Ω s) x v) = form (g x) u v
  vacuum : ∀ x ∈ collar r₀, ∀ i j,
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D g)) x i j = 0
  gaussian_null : ∀ x ∈ collar r₀, ∀ u, form (g x) (radialDir x) u = u 0
  horizon_null : ∀ x ∈ horizon, g x 0 0 = 0
  horizon_orthog : ∀ x ∈ horizon, ∀ w : E, w 0 = 0 →
    (∑ k : Fin 4, radialDir x k.succ * w k.succ = 0) → form (g x) (e 0) w = 0
  non_expanding : ∀ x ∈ horizon, ∀ u w : E, u 0 = 0 → w 0 = 0 →
    (∑ k : Fin 4, radialDir x k.succ * u k.succ = 0) →
    (∑ k : Fin 4, radialDir x k.succ * w k.succ = 0) →
      D 0 (fun y => form (g y) u w) x = 0
  zero_surface_gravity : ∀ x ∈ horizon, radialDeriv (fun y => g y 0 0) x = 0
  section_metric_match : ∀ x ∈ horizon, ∀ u w : E, u 0 = 0 → w 0 = 0 →
    (∑ k : Fin 4, radialDir x k.succ * u k.succ = 0) →
    (∑ k : Fin 4, radialDir x k.succ * w k.succ = 0) →
      form (g x) u w = form (reference a b x) u w
  twist_match : ∀ x ∈ horizon, ∀ w : E, w 0 = 0 →
    (∑ k : Fin 4, radialDir x k.succ * w k.succ = 0) →
      radialDeriv (fun y => form (g y) (e 0) w) x =
        radialDeriv (fun y => form (reference a b y) (e 0) w) x

/-- **Main Theorem**: For **every** positive spin pair `a > 0, b > 0` (including the entire
supercritical regime `(a + b)² ≥ 36 a b`) and every nonzero horizon angular velocity `Ω ≠ 0`
(in particular the physical extremal Myers–Perry value `Ω = -1 / (a + b)`), every smooth 5D
pure-vacuum metric satisfying `ExtremalMPHorizonCollarVacuum a b Ω r₀ g` is invariant under the
effective `2π`-periodic `U(1)` Hopf isometry flow `hopfFlow` on a two-sided open subcollar
`collar ε` (`0 < ε ≤ r₀`), making `e 0 = ∂_v` a Killing generator of the degenerate Killing horizon. -/
def Claim.smoothCollarRigidity : Prop :=
  ∀ (a b Ω r₀ : ℝ) (g : MetricField),
    0 < a → 0 < b → Ω ≠ 0 →
      ExtremalMPHorizonCollarVacuum a b Ω r₀ g →
        ∃ ε : ℝ, 0 < ε ∧ ε ≤ r₀ ∧
          ∀ θ : ℝ, ∀ x ∈ collar ε, ∀ u v,
            form (g (hopfFlow θ x))
              (fderiv ℝ (hopfFlow θ) x u) (fderiv ℝ (hopfFlow θ) x v) = form (g x) u v

end TruthMines.Results.ExtremalMyersPerryCollarRigidity
```

### 2.3 Remark on Unadapted Zero-Mean-Surface-Gravity ($\langle\kappa\rangle = 0$) Entry

If $g_{\mathrm{un}}$ is given initially only with zero mean surface gravity $\int_{S^3} \alpha\,d\mu_\gamma = 0$ rather than pointwise $\alpha \equiv 0$, §2.2 solves $s u_1 = \alpha$ and $s w = 1 - f^{-1}$ ($f = e^{u_1} P(e^{-u_1})$) explicitly by averaging around the periodic $S^1$ orbits of $s = \Omega Z$ with **zero small divisors**. Re-centering Gaussian-null transverse geodesics from $\{v + w = \text{const}\} \subset \mathcal{H}$ places the pullback metric $\Phi^* g_{\mathrm{un}}$ directly into `ExtremalMPHorizonCollarVacuum a b Ω r₁ (pullback Φ g_un)`, and conjugating `hopfFlow θ` by $\Phi$ pushes the resulting `U(1)` Killing flow back to the original unadapted spacetime.

## 3. Modular Lean 4 Proof Architecture (`Solution.lean` Blueprint)

1. **`ReferenceWitness.lean` (Non-Vacuity & Pole-Free Calibration, `[CHECK 02]`–`[CHECK 03]`)**:
   - Proves `ExtremalMPHorizonCollarVacuum a b (-1 / (a + b)) (1 / 2) (reference a b)` for all $a > 0, b > 0$ (including supercritical witness $(a, b) = (49, 1)$ where $(a+b)^2 = 2500 > 36 \cdot 49 = 1764$).
   - Uses `Coordinate.smooth_inv`, `Coordinate.smooth_det`, and polynomial/rational smoothness of $u = a(n_3^2+n_4^2) + b(n_1^2+n_2^2) \ge \min(a,b) > 0$ on `collar (1/2)`.
2. **`HorizonJetInduction.lean` (All-Order Hopf Jet Invariance from `Ric(g) = 0`)**:
   - Specializes the 5 Gaussian-null radial Ricci identities (5) to `collar r₀`.
   - At $m = 0$: proves $\partial_r^2 g_{00}|_{\mathcal{H}} = 2 F_{0,\mathrm{MP}}$ from $\operatorname{Ric}(L, N)|_{\mathcal{H}} = 0$ and `section_metric_match` + `twist_match`.
   - Inducts on $m \ge 1$: from $-m \partial_v q_m + I_m = 0$ with $\partial_v q_m = -\Omega \mathcal{L}_Z q_m$ (mean-zero along `hopfFlow`), averaging along `hopfFlow` gives $I_m = 0$ and $\mathcal{L}_Z q_m = 0$; then $\operatorname{Ric}_{rA} = 0$ and $\operatorname{Ric}(L, N) = 0$ yield $\mathcal{L}_Z b_{m+1} = 0$ and $\mathcal{L}_Z U_{m+1} = 0$. Concludes $O(|r|^\infty)$-flatness of $(1 - \Pi_0) g$ on both sides $r > 0$ and $r < 0$.
3. **`CalibratedCylinderSystem.lean` ($r = \Gamma_{a,b}\rho$ Log-Cylinder & Parallel Frame, `[CHECK 05]`)**:
   - Treating $r > 0$ and $r < 0$ symmetrically ($\rho = |r| / \Gamma_{a,b}(n) \in (0, \rho_0]$, $x = \log(\rho_0 / \rho) \in [0, \infty)$), constructs a global smooth `hopfFlow`-invariant $\gamma_{\mathrm{MP}}$-orthonormal frame $(X_2, X_3, X_4)$ on $S^3$ by Gram–Schmidt orthonormalization of the global right-invariant quaternionic frame on $S^3 \subset \mathbb{R}^4$:
     $$R_1(n) = (-n_2, n_1, n_4, -n_3), \quad R_2(n) = (-n_3, -n_4, n_1, n_2), \quad R_3(n) = (-n_4, n_3, -n_2, n_1)$$
     (note `hopfFlow` acts by left complex multiplication $z \mapsto e^{i\theta} z$ on $\mathbb{C}^2 \cong \mathbb{H}$, which **commutes identically** with right quaternionic multiplication, giving an explicit algebraic pole-free $Z$-invariant global frame on $S^3$ with zero bundle-trivialization boilerplate!).
   - Establishes the radial parallel-transport ODE system (17), differentiated Bianchi curvature wave system (19) $P_A \mathcal{R} = \mathcal{F}(Y, \mathcal{R}, \mathscr{D}\mathcal{R}), \, \partial_x Y = \mathcal{G}(Y, \mathcal{R}, \mathscr{D}\mathcal{R})$, exact Gaussian-null cancellation $(A_*)^{0\nu} = (A_*)^{\mu 0} \equiv 0$, and $O(\rho^\infty)$-flatness of $u = (1 - \Pi_0)\mathcal{R}$ and $Y_* = (1 - \Pi_0)Y$.
4. **`FrequencyCarlemanEstimate.lean` ($1 - d_{\mathrm{MP}}^2 = \frac{4ab}{(a+b)^2} > 0$ Commutator, `[CHECK 04]`–`[CHECK 06]`)**:
   - Proves the angular twist bound (21) with $\Delta = \frac{4ab}{(a+b)^2} > 0$, constructs the frequency-dependent weights $\Phi_m(x)$ (24), proves all-$j$ submultiplicativity (26) via monotonicity of $q \mapsto \Phi_q / q$, and establishes the $\tau^{1/3}$ Carleman bound (33) for $P_{\bar{A}}$ on nonzero modes, plus the physical-space variable-coefficient $P_A$ bounds on $x \le 3$ and on $u_H = \Pi_{\{|m| > M_* \tau\}} u$ with common weight $\Phi_\infty(x)$.
5. **`HopfQuotientElliptic.lean` (Modulo-Hopf $H^2$ Second-Derivative Recovery, `[CHECK 06]`)**:
   - Proves uniform ellipticity of $P^\sharp = P_{\bar{A},\text{no-}W} + C_s s^2$ on $\mathbb{R}_x \times S^3$ from $\Delta > 0$, derives the mode-weighted $H^2$ bound (36) and discrete convolution inequality (37), and absorbs $A_* \mathscr{D}^2(\zeta u_H)$ for small $\rho_0$.
6. **`NonlinearBootstrapAndCollar.lean` (Interpolation, Open-Closed Bootstrap, and `hopfFlow` Isometry)**:
   - Proves flatness interpolation (45) from $H^{48}$ Taylor decay + 4D Gagliardo–Nirenberg $\|g\|_{C^2} \le C\|g\|_{L^2}^{7/8}\|g\|_{H^{48}}^{1/8}$, bounds $\mathcal{Q} + \mathcal{T}$ via Cases 1–3 (47), runs the uniform open-and-closed bootstrap in $\tau \in [\tau_0, \infty)$ to obtain $u \equiv 0, Y_* \equiv 0$ on $x \ge 2$ (both $r > 0$ and $r < 0$), and integrates $\mathcal{L}_Z g = 0$ along `hopfFlow θ` on `collar ε` ($\varepsilon = \min(\frac{1}{2}r_0, \rho_0 e^{-2}\frac{(a+b)\min(a,b)}{4})$) to conclude `Claim.smoothCollarRigidity`.

## 4. Verification Summary (`verify_extremal_mp_collar_and_pocket_audit.py`)

Executed with Python 3 standard library (`ast`, `fractions.Fraction`, exact 2-jet `Jet2`, **`AST_FLOAT_COUNT = 0`**):
- **`[CHECK 01]`**: `AST_FLOAT_COUNT = 0` static AST verification.
- **`[CHECK 02]`**: Exact $3 \times 3$ pullback equivalence between global pole-free Cartesian `reference a b` and Hopf-chart $\gamma_{\mathrm{MP}}$, eikonal Gaussian-null gauge $g_0(\partial_{\rho_4}, V) = V_0$, supercritical $(a, b) = (49, 1)$ threshold $(a+b)^2 = 2500 > 36ab = 1764$ ($d_{\mathrm{MP}}^2 = \frac{576}{625} \in (\frac{8}{9}, 1)$), and uncalibrated tilted-drift lapse–twist foil.
- **`[CHECK 03]`**: All 25 5D Cartesian Ricci components $\operatorname{Ric}_{\mu\nu}(g_0) = 0$ and $\det g_0 < 0$ across 18 `(spin, locus)` pairs (generic $S^3$ horizon, both Hopf axes $n_1=n_2=0$ and $n_3=n_4=0$, exterior $r > 0$ off-axis & on-axis, interior $r < 0$), plus $\mathcal{L}_{\partial_v} g_0 = \mathcal{L}_{Z_1} g_0 = \mathcal{L}_{Z_2} g_0 = 0$ and $\nabla_{\partial_v}\partial_v|_{\mathcal{H}} = 0$ at supercritical $(49, 1)$.
- **`[CHECK 04]`**: Exact twist dichotomy $1 - d_{\mathrm{MP}}^2(y) \ge \frac{4ab}{(a+b)^2} > 0$ vs extremal $S^1 \times S^2$ black ring $d_{\mathrm{ring}}^2(0) = \frac{4}{3} > 1$ and real stationary glancing covector $(W\eta)(V\eta) = -\frac{9}{100} < 0$.
- **`[CHECK 05]`**: Exact Gaussian-null inverse cancellation $(A_*)^{0\nu} = (A_*)^{\mu 0} = 0$ for arbitrary non-axisymmetric $(F, h_A, q_{AB})$ and Carleman multiplier square-completion identities.
- **`[CHECK 06]`**: Multi-index submultiplicativity eq. (26) across $k > n$ multi-indices (`[1,1,1]`, `[1,1,1,1]`, `[2,2,2]`, `[-7,-7,-7,2]`) and eq. (37) convolution identity $2(1+(m+k)^2)(1+k^2) - (1+m^2) = 1 + (m+2k)^2 + 2(m+k)^2 k^2 \ge 1$.
- **`[CHECK 07]`**: `R1` ($C = S^1_\tau \times \overline{B^3}$) perturbative cavity rigidity, two-stage small-ball domain-of-dependence inequalities, and doubly-spinning Pomeransky–Sen'kov rational trapped-pocket certificate.
