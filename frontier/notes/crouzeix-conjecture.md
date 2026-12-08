---
status: active
related: [crouzeix-conjecture]
summary: Universal all-dimension refutation of pointwise L^2(mu) Schwarz on Choi-Crouzeix nilpotents, with conjugate double-layer contraction and Fisher unimodular reduction surviving.
---

# Crouzeix's Conjecture and Double-Layer Operator Dilation

Checked on 2026-12-08. Crouzeix's 2004 conjecture asks whether $\|f(A)\|_2 \le 2 \|f\|_{W(A)}$ for every $A \in M_n(\mathbb{C})$ and polynomial $f$, where $W(A)$ is the numerical range; Crouzeix and Palencia (2017) proved the universal constant $1 + \sqrt{2}$, and recent preprints remain under active external scrutiny.

Decomposing the boundary normal resolvent kernel $\frac{1}{\pi} N(\zeta)(\zeta I - A)^{-1} = \mu(\zeta, A) + i \nu(\zeta, A)$ into the positive semidefinite double-layer kernel $\mu \ge 0$ ($\int_{\partial\Omega} \mu\, ds = 2I$) and the Hermitian conjugate double-layer kernel $\nu = \nu^*$ ($\int_{\partial\Omega} \nu\, ds = 0$) gives the unital completely positive map $\Phi_\Omega(A, f) = \frac{1}{2}(f(A) + g(A)^*)$ and the conjugate operator $\Psi_\Omega(A, f) = \frac{1}{2}(f(A) - g(A)^*)$, where $g = T_\Omega f$.

## Verified obstructions

- **Pointwise $L^2(\mu)$ operator-measure Schwarz inequality fails unconditionally for every $n \ge 2$.** Let $A_n \in M_n(\mathbb{C})$ be the irreducible Choi–Crouzeix nilpotent with superdiagonal $(\sqrt{2}, 1, \dots, 1, \sqrt{2})$ (superdiagonal $2$ for $n = 2$), so $W(A_n) = \overline{\mathbb{D}}$, $A_n^{n-1} = 2 E_{1,n}$, and $A_n^n = 0$. For $f_n(z) = (1 + z^{n-1})^2$, we have $f_n(A_n) = I_n + 4 E_{1,n}$, $g_n(A_n) = I_n$, $\frac{1}{2}(f_n(A_n)^* f_n(A_n) + g_n(A_n) g_n(A_n)^*)|_{\{1,n\}} = \begin{pmatrix} 1 & 2 \\ 2 & 9 \end{pmatrix}$, and $\int_{\partial\mathbb{D}} |f_n|^2 \mu(\cdot, A_n)\, ds|_{\{1,n\}} = \begin{pmatrix} 12 & 8 \\ 8 & 12 \end{pmatrix}$. Subtracting yields the exact dimension-independent compression
  $$\Delta(A_n, f_n)\big|_{\{1,n\}} = \begin{pmatrix} 11 & 6 \\ 6 & 3 \end{pmatrix}, \qquad \det = -3 < 0, \qquad (e_1 - 2e_n)^* \Delta(A_n, f_n) (e_1 - 2e_n) = -1 < 0.$$
  Thus $\int_{\partial\Omega} |f|^2 \mu\, ds \ge \frac{1}{2}(f(A)^* f(A) + g(A) g(A)^*)$ is false in every dimension $n \ge 2$ (and by continuity remains negative on non-circular cyclic perturbations $A_n + t E_{n,1}$).
- **Symmetrized $L^2(\mu)$ variant also fails for all $n \ge 2$.** Replacing the right-hand side by $\frac{1}{4}(f^* f + f f^* + g g^* + g^* g)$ still produces negative minimum eigenvalue $35 - 16\sqrt{5} < 0$ on rational functions of $z^{n-1}$.

## Open hypotheses

- **Conjugate double-layer contraction ($\|\Psi_\Omega(A, f)\|_2 \le \|f\|_{\partial\Omega}$).** By the operator parallelogram identity and $\|\Phi_\Omega(A, f)\|_2 \le \|f\|_{\partial\Omega}$, this strictly implies $f(A)^* f(A) + g(A) g(A)^* \le 4 \|f\|_{\partial\Omega}^2 I$, which in turn implies Crouzeix's conjecture with constant $2$. Exploratory numerical stress tests across $n = 3..6$ ($78{,}571$ evaluations) found no violation (approaching $1.999999548$).
- **Fisher unimodular reduction.** By Fisher's theorem, both stronger inequalities reduce over $A(\Omega)$ to finite Blaschke compositions $u = B \circ \psi$ with $|u|_{\partial\Omega} \equiv 1$, where $\int_{\partial\Omega} |u|^2 \mu\, ds = 2I$ identically; testing or proving $2I - \frac{1}{2}(u(A)^* u(A) + g_u(A) g_u(A)^*) \ge 0$ on finite Blaschke products remains open.
- **Lean 4 formalization of the universal obstruction.** The exact $\{1, n\}$ compression $(e_1 - 2e_n)^* \Delta(A_n, f_n) (e_1 - 2e_n) = -1$ is completely algebraic and amenable to a clean all-$n$ formalization if paired with an external open subproblem.
