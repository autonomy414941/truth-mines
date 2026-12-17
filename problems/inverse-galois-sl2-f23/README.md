# Inverse Galois Problem over Q — SL_2(F_23)

Status: open

## Target

Realize the finite quasisimple group $\mathrm{SL}_2(\mathbb{F}_{23})$ (order $23 \times (23^2 - 1) = 12144$) unconditionally as a Galois group over $\mathbb{Q}$ in Lean 4 without unformalized class-field or Brauer-reciprocity assumptions.

## Background & Prior Art

- **Argument (literature status).** Following realizations of $\mathrm{SL}_2(\mathbb{F}_\ell)$ over $\mathbb{Q}$ for $\ell \in \{2, 3, 5, 7, 11\}$ (Sonn 1980, Mestre 1990/1994, Klueners 2000), $\ell \in \{13, 19\}$ ([Karabiyik, arXiv:2609.03946v1](https://arxiv.org/abs/2609.03946), September 2026, via Boege's criterion for $\ell \equiv 3, 5 \pmod 8$), and $\ell = 17$ ($17 \equiv 1 \pmod 8$, order $4896$, merged in PR #776), $\ell = 23$ ($23 \equiv 7 \equiv -1 \pmod 8$, order $12144$) is the smallest prime for which $\mathrm{SL}_2(\mathbb{F}_\ell)$ is not known to occur as a Galois group over $\mathbb{Q}$, and the first prime $\ell > 7$ in the $\ell \equiv -1 \pmod 8$ residue class where the pullback of the Schur double cover $\widetilde{A}_{\ell+1}$ to $\mathrm{PSL}_2(\mathbb{F}_\ell)$ splits trivially as $\{\pm I\} \times \mathrm{PSL}_2(\mathbb{F}_\ell)$. Note Karabiyik's September 2026 construction reported on [Calegari's blog](https://galoisrepresentations.org/2026/09/20/an-even-psl_2f_23-galois-extension/) yields a totally real $\mathrm{PSL}_2(\mathbb{F}_{23})$ extension over $\mathbb{Q}$ from an abelian surface defined over $\mathbb{Q}(\sqrt{18193})$, leaving $\mathrm{SL}_2(\mathbb{F}_{23})$ over $\mathbb{Q}$ open.
- **Argument ($\ell \equiv 3 \pmod 4$ Borel splitting advantage).** Because $(\ell - 1)/2 = 11$ is odd ($-1 \notin (\mathbb{F}_{23}^\times)^2$), the Borel preimage $B \le \mathrm{SL}_2(\mathbb{F}_{23})$ of order $2 \times 253 = 506$ splits directly as $H_{253} \times \{\pm I\}$ where $H_{253} = T_{11} \ltimes U_{23}$. Consequently, any central $\mathrm{SL}_2(\mathbb{F}_{23})$ lift $M_{12144}$ of a $\mathrm{PSL}_2(\mathbb{F}_{23})$ splitting field $L_{6072}$ of a degree-$24$ polynomial $f_{24} \in \mathbb{Z}[X]$ cuts out a quadratic extension $K_{48} = K_{24}(\sqrt{\gamma})$ directly over the degree-$24$ stem field $K_{24}$ ($\gamma \in K_{24}^\times$), with trivial unipotent and diagonal coboundaries ($u_\gamma = 1$, $d_\gamma = -1$) and Weyl coboundary $w_\gamma \in F_{552}^\times = (K_{24}[Y]/(g_{23}(Y)))^\times$ living in the $2$-point stem field of degree $24 \times 23 = 552$ rather than $6072$.

## Next

1. Construct an explicit 1-parameter family (via Shih's twist at $N = 7$, $(7/23) = -1$, or rigid Belyi/modular specialization) of even degree-$24$ polynomials over $\mathbb{Q}$ with Galois group $\mathrm{PSL}_2(\mathbb{F}_{23})$, search for a specialization $f_{24} \in \mathbb{Z}[X]$ whose local $\mathrm{SL}_2(\mathbb{F}_{23})$ embedding obstructions vanish at all ramified and archimedean places, and compute `polredabs`-reduced $f_{24}$, $\gamma \in K_{24}^\times$, and $w_\gamma \in F_{552}^\times$.
2. Design a memory-bounded Lean 4 verification architecture for $[M_{12144} : \mathbb{Q}] = 12144$ exploiting $\gamma \in K_{24}^\times$ and $w_\gamma \in F_{552}^\times$.
