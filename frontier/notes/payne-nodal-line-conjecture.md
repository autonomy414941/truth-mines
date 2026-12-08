---
status: obstructed
---

# Payne's nodal line conjecture (simply-connected non-convex planar domains)

Checked on 2026-12-05. For a bounded simply-connected planar domain $\Omega \subset \mathbb{R}^2$, Payne's nodal line conjecture (L. E. Payne, *SIAM Rev.* 9, 1967, 453–488, Conjecture 5) asks whether the nodal line $\overline{\{x \in \Omega : u_2(x) = 0\}}$ of every second Dirichlet eigenfunction $u_2$ of $-\Delta$ on $\Omega$ intersects $\partial\Omega$.

## Current frontier

- **Convex planar domains:** proved true by A. D. Melas (*J. Differential Geom.* 35, 1992, 255–263) and G. Alessandrini (*Comment. Math. Helv.* 69, 1994, 142–154).
- **Multiply-connected domains:** disproved for many holes by M. Hoffmann-Ostenhof, T. Hoffmann-Ostenhof, and N. Nadirashvili (*Duke Math. J.* 90, 1997, 631–640), numerically explored for 5 and 6 holes by S. Mattfeldt and A. Kleefeld (`arXiv:2611.12542v1`, Nov 2026), and disproved for **doubly-connected (1-hole) planar domains** by P. Freitas and R. Leylekian (`arXiv:2510.24436v1`, Oct 2025, Theorem 1.1 and Corollary 1.2).
- **Related higher-eigenvalue result:** Deng (`arXiv:2608.27535v1`) refuted the separate Levitin–Yagudin conjecture for the simple third Dirichlet eigenvalue using a bounded connected thin-neck domain with two closed nodal loops.
- **Open frontier:** bounded simply-connected non-convex planar domains for the second Dirichlet eigenfunction remain open.

## Verified obstructions for first-pass approaches (GATE HOLD, 2026-12-05)

1. **No slit-recovery of a fixed smooth 1-hole counterexample.** Cutting a thin slit from the outer boundary to the inner hole of any fixed smooth doubly-connected Freitas–Leylekian counterexample $\Omega_1$ cannot directly transfer a closed interior second-eigenfunction nodal loop to a simply-connected domain via small-slit perturbation: a uniform positive spectral gap obstructs slit recovery of any fixed smooth 1-hole configuration without a genuinely distinct geometry or degenerate limit.
2. **Reduced-resolvent projector omission in Ha v3 Eq. 71.** Relying on the reduced-resolvent formula in Ha (v3, Eq. 71) fails because that equation omits the eigenspace projector term required for valid perturbation expansion.
3. **Reentrant $3\pi/2$ sector Hessian barrier.** On a reentrant $3\pi/2$ corner sector, the local log-concavity / Hessian obstruction satisfies $r^2 \operatorname{Hess}(\log \phi) \ge 100/693$ in the radial-angular barrier direction, blocking naive Melas–Alessandrini convexity-style continuation across reentrant corners.
