# Non-Nilpotence of Topological Chromatic Ghost Ideals and Infinite Ghost Dimension of $L_h S^0$ and $L_{K(h)} S^0$ at All Heights and Primes

## Abstract

Freyd's generating hypothesis (1965) asks whether stable homotopy groups detect null morphisms between finite spectra. In chromatic homotopy theory, Barthel (2017) disproved the single-ghost $K(h)$-local and $E_h$-local generating hypotheses at all heights $h \ge 1$ and primes $p$ via Auslander--Reiten triangles, while at height $h = 1$ and odd $p$ Hopkins's example $Y$ in Hovey--Strickland (1999, Section 15.1) extends directly to compact quotients $Y/p^R$ ($R$ even) whose ghosts $p \cdot \mathrm{id}_{Y/p^R}$ admit nonzero composites of arbitrary finite length (with strictly decreasing additive orders on successive powers; combining that height-$1$, odd-$p$ extension with our Section 7 arguments also yields non-fullness and infinite ghost dimension in that case), and Ma--Xu (2026) proved non-nilpotence in the algebraic categories $\mathrm{Stable}(BP_*BP)$ and $L_{K(h)}\mathrm{Stable}(BP_*BP)$ and in the cellular motivic category $\mathrm{SH}(\mathbb{C})_{\mathrm{cell}}$. However, for all chromatic heights $h \ge 2$ at every prime $p$ and at $(h, p) = (1, 2)$, it remained open whether the **topological** chromatic ghost ideals in $\mathrm{Sp}_{K(h)}^\omega$ and $\mathrm{Sp}_{E_h}^\omega$ are nilpotent, whether chromatic homotopy functors are full on compact spectra, and whether the chromatic local sphere spectra $L_h S^0$ and $L_{K(h)} S^0$ have infinite ghost dimension.

We resolve all of these questions unconditionally and uniformly for every prime $p$ and every chromatic height $h \ge 1$. Using the geometric power self-maps $q_u \colon \mathbb{C}P^m \to \mathbb{C}P^m$ smashed with generalized Moore spectra $M_I$ of type $h$, we construct compact $K(h)$-local spectra $X_m = L_{K(h)}(\Sigma^\infty \mathbb{C}P^m \wedge M_I) \simeq L_h(\Sigma^\infty \mathbb{C}P^m \wedge M_I)$ carrying topological $\mathrm{Pic}_h$-graded ghost endomorphisms $\psi_{u, m} = (1 - \varphi_u)^d$ whose arbitrary composition powers $\psi_{u, m}^j$ ($1 \le j \le k$) are nonzero and have additive order divisible by an arbitrary prescribed power $p^r$. Consequently:

1. **Infinite chromatic composition index (Theorem A):** At every prime $p$ and every height $h \ge 1$, all four topological chromatic ghost ideals — $\mathbb{Z}$-graded and $\mathrm{Pic}_h$-graded in $\mathrm{Sp}_{K(h)}^\omega$, and $\mathbb{Z}$-graded and $\mathrm{Pic}(\mathrm{Sp}_{E_h})$-graded in $\mathrm{Sp}_{E_h}^\omega$ — satisfy $p^{r-1} \mathcal{I}^k \neq 0$ for all $r, k \ge 1$ and hence have infinite composition index. When $p \nmid h$ and $(p-1) \nmid h$ (in particular, for all $p > h + 1$), the explicit exponent $d_{\mathrm{eff}} = h^2 + 1$ already suffices to produce a $\mathrm{Pic}_h$-graded ghost; at height $h = 1$ and odd $p$, $d_{\mathrm{eff}} = 2$ with $u = 1 + p^r$ yields ghosts whose powers $\psi_{u, m}, \dots, \psi_{u, m}^k$ all have the **same exact** additive order $p^r$.
2. **Non-classification and non-fullness (Theorem B):** At every prime $p$ and every height $h \ge 1$, letting $\mathcal{P}_h \subseteq \mathrm{Ho}(\mathrm{Sp}_{K(h)})$ be the full additive subcategory spanned by a set of representatives of $\mathrm{Pic}_h$, there exist non-equivalent compact spectra $A \not\simeq B$ in $\mathrm{Sp}_{K(h)}^\omega \subseteq \mathrm{Sp}_{E_h}^\omega$ whose restricted representable functors $[-, A]_{K(h)}|_{\mathcal{P}_h} \cong [-, B]_{K(h)}|_{\mathcal{P}_h}$ are isomorphic in $\mathrm{Mod}\text{-}\mathcal{P}_h$ (hence $\pi^\star_{\mathrm{Pic}_h}(A) \cong \pi^\star_{\mathrm{Pic}_h}(B)$ for every coherent Dugger Picard-graded ring structure, and $\pi_*(A) \cong \pi_*(B)$ over $\pi_*(L_h S^0)$ and $\pi_*(L_{K(h)} S^0)$). In particular, neither $[-, -]_{K(h)}|_{\mathcal{P}_h}$ (nor $\pi^\star_{\mathrm{Pic}_h}$) on $\mathrm{Sp}_{K(h)}^\omega$ nor $\pi_*$ on $\mathrm{Sp}_{E_h}^\omega$ is full.
3. **Infinite ghost and global dimensions of $L_h S^0$ and $L_{K(h)} S^0$ (Theorem C):** At every prime $p$ and every height $h \ge 1$, for both $E_\infty$-ring spectra $R = L_h S^0$ and $R = L_{K(h)} S^0$ and every $k \ge 1$, there exists a compact $K(h)$-local spectrum $X_m$ lifting to $\mathrm{Perf}(R)$ whose $\mathbb{Z}$-graded homotopy module $\pi_*(X_m)$ has graded flat, projective, and injective dimension at least $k$ over $\pi_*(R)$. Consequently, $\mathrm{ghdim}(L_h S^0) = \mathrm{gldim}(L_h S^0) = \infty$ and $\mathrm{ghdim}(L_{K(h)} S^0) = \mathrm{gldim}(L_{K(h)} S^0) = \infty$.

**Reusable core & next barrier:** The reusable core is a four-step topological descent-ghost engine: (i) realize a central Morava stabilizer operation $\Psi_{u^{-1}}$ on $(E_h)_0(\Sigma^\infty \mathbb{C}P^m)$ geometrically by the projective power map $q_u$ via Lubin--Tate rigidity and Kronecker duality; (ii) trivialize the central action uniformly on $(E_h^\vee)_t(P^{-1} \otimes_{K(h)} L_{K(h)} F)$ across all $P \in \mathrm{Pic}_h$ and all $t \in \mathbb{Z}$ simultaneously using the finite automorphism group $\mathrm{Aut}_{\mathbb{Z}}(M_F)$, its subgroup $R_F^\times$, and the $p$-adic logarithm on $1 + p^2 \mathbb{Z}_p$; (iii) annihilate the induced map on the continuous cobar $E_2$-page via an explicit continuous central-element bar homotopy $\sigma^\bullet$, then shift the finite $E_h$-Adams filtration layer by layer via an exact-couple diagram chase and iterate $d(h, p)$ times using the Hopkins--Ravenel--Mathew descendability exponent of $L_{K(h)} S^0 \to E_h$; and (iv) detect $(1 - \varphi_u)^{p^a}$ on the special fiber of $E_h$-homology via the height-$h$ Honda $p$-series and Lifting the Exponent, lift to $p^{i_0 - 1} (1 - \varphi_u)^{p^a} \neq 0$ through the regular-sequence injection $\mu_{p^{i_0 - 1}} \colon A/pA \hookrightarrow B$, factor to obtain $p^{r-1} \psi_{u, m}^j \neq 0$, and transfer homological dimension bounds to both $R = L_h S^0$ and $R = L_{K(h)} S^0$ by lifting $X_m$ to $\widetilde{X}_m = R \wedge W_m \in \mathrm{Perf}(R)$ (comparing both $\mathrm{Perf}(L_h S^0) \hookrightarrow \mathrm{Sp}_{E_h}$ and $\mathrm{Perf}(L_{K(h)} S^0) \hookrightarrow \mathrm{Sp}_{K(h)}$). The exact next barriers are (a) the telescopic categories $\mathrm{Sp}_{T(h)}^\omega$ for $h \ge 2$, where the disproof of the telescope conjecture by Burklund--Hahn--Levy--Schlank produces nonzero $T(h)$-local $K(h)$-acyclic spectra on which $E_h \otimes_{T(h)} (-)$ vanishes, obstructing category-wide $E_h$-descendability in $\mathrm{Sp}_{T(h)}$; and (b) classical finite spectra $\mathrm{Sp}^{\mathrm{fin}}$ (together with the integral torus conjecture $\mathrm{CompIndex}(T) = \mathrm{rank}(T) + 1$, which we show implies Freyd's nilpotent ghost conjecture in $\mathrm{Sp}^{\mathrm{fin}}$).

---

## 1. Introduction and Main Results

Let $\mathcal{C}$ be a triangulated (or stable $\infty$-) category equipped with a family $\mathcal{G}$ of grading/test objects in $\mathcal{C}$, and let $\mathcal{D} \subseteq \mathcal{C}$ be a full subcategory (note that test objects in $\mathcal{G}$ need not belong to $\mathcal{D}$, as in [Bar17] and [LMSXZ26]). A morphism $f \colon X \to Y$ in $\mathcal{D}$ is a *$\mathcal{G}$-ghost* if $[P, f]_{\mathcal{C}} = 0$ for every $P \in \mathcal{G}$. The collection $\mathcal{I}_{\mathcal{G}}(\mathcal{D})$ of all $\mathcal{G}$-ghosts in $\mathcal{D}$ forms a two-sided ideal. The *generating hypothesis* for $(\mathcal{D}, \mathcal{G})$ asserts that $\mathcal{I}_{\mathcal{G}}(\mathcal{D}) = 0$, and the *composition index* is
$$
\mathrm{CompIndex}_{\mathcal{G}}(\mathcal{D}) := \inf\bigl\{ n \ge 1 : \mathcal{I}_{\mathcal{G}}(\mathcal{D})^n = 0 \bigr\} \in \mathbb{Z}_{\ge 1} \cup \{\infty\}.
$$
When $\mathcal{G} = \{\Sigma^k \mathbf{1}_{\mathcal{C}} : k \in \mathbb{Z}\}$, we drop the subscript and write $\mathcal{I}(\mathcal{D})$ and $\mathrm{CompIndex}(\mathcal{D})$.

Freyd's original generating hypothesis [Fre66] asks whether $\mathcal{I}(\mathrm{Sp}^{\mathrm{fin}}) = 0$ for finite spectra, a problem that remains wide open even at the level of nilpotence ($\mathrm{CompIndex}(\mathrm{Sp}^{\mathrm{fin}}) < \infty$). Over the past two decades, the generating hypothesis and its ghost ideals have been studied across derived categories of rings and algebraic/infinite-root settings [HLP07], [HL11], [HL13], [Hou25], modular representation theory of finite $p$-groups [BCCM07], [CCM08], equivariant stable homotopy theory [MSXZ26], [LMSXZ26], algebraic and motivic deformations [MX26], and chromatic homotopy theory [Dev90], [Dev98], [HS99], [Bar17].

In chromatic homotopy theory at a prime $p$ and height $h \ge 1$, let $K(h)$ denote height-$h$ Morava $K$-theory, $E_h$ Morava $E$-theory (Lubin--Tate spectrum), $\mathrm{Sp}_{K(h)}$ the $K(h)$-local stable homotopy category, $\mathrm{Sp}_{E_h}$ the $E_h$-local (equivalently $E(h)$-local) stable homotopy category, and $\mathrm{Sp}_{K(h)}^\omega \subseteq \mathrm{Sp}_{E_h}^\omega$ their full subcategories of compact objects. At height $h = 0$, $\mathrm{Sp}_{K(0)} \simeq \mathrm{Sp}_{E_0} \simeq \mathrm{Sp}_{\mathbb{Q}}$ is semisimple and $\mathcal{I} = 0$. For $h \ge 1$, three major prior benchmarks framed the frontier before the present work:

- **Auslander--Reiten counterexamples (Barthel [Bar17]) and Hopkins's $h = 1, p > 2$ example ([HS99, Section 15.1]):** Using Auslander--Reiten triangles and $K(h)$-local Brown--Comenetz duality, Barthel disproved the $\mathbb{Z}$-graded and $\mathrm{Pic}_h$-graded $K(h)$-local and $E_h$-local generating hypotheses for every $h \ge 1$ and every prime $p$ ([Bar17, Corollaries 3.9, 3.10, 3.12 and Remark 3.13]), establishing $\mathrm{CompIndex} \ge 2$ via minimal Auslander--Reiten ghosts. In [Bar17, Remark 3.14], Barthel also noted Hopkins's height-$1$, odd-prime counterexample $Y$ from [HS99, Section 15.1] (where $L^* Y$ is free of rank $2$ over the Adams summand $L^*$, $[P, Y]$ is $\mathbb{F}_p$ in a single $\mathrm{Pic}_1$-congruence class and $0$ elsewhere, and $Y/p^2$ is compact) and remarked that it might generalize to higher heights via Ando's Adams operations [And95, Proposition 3.6.1], leaving the details unchecked. Note that at $h = 1$ and odd $p$, iterating $p^2$ via the octahedral axiom makes $Y/p^R$ compact for every even $R \ge 2$, on which $\psi := p \cdot \mathrm{id}_{Y/p^R}$ is a $\mathrm{Pic}_1$-graded ghost satisfying $p^{r-1} \psi^j \neq 0$ for $1 \le j \le k$ whenever $R \ge r + k$ (giving nonzero ghost composites of arbitrary finite length and unbounded $p$-power order lower bounds at $h = 1$, $p > 2$, though with strictly decreasing additive orders on successive powers); moreover, since $Y/p^R$ is a retract of a $K(1)$-localized finite type-$1$ spectrum, feeding $\psi = p \cdot \mathrm{id}_{Y/p^R}$ (for $R = 4$ and for even $R > k$) into our Section 7 arguments also yields the conclusions of Theorems B and C at $(h, p) = (1, \text{odd})$. For all heights $h \ge 2$ at every prime $p$, and at $(h, p) = (1, 2)$, all three questions — non-nilpotence of topological chromatic ghost ideals, non-fullness of chromatic homotopy functors, and infinite ghost dimension of $L_h S^0$ and $L_{K(h)} S^0$ — remained open.
- **Algebraic and cellular motivic non-nilpotence (Ma--Xu [MX26]):** Using formal-multiplication comodule endomorphisms $1 - \Theta_u$ on projective-space comodules, Ma and Xu proved non-nilpotence with exact additive order $p^r$ in Hovey's global algebraic stable category $\mathrm{Stable}(BP_*BP)$ ([MX26, Theorems 1.2(1) and 4.11]) and its algebraic $K(h)$-localization $L_{K(h)}\mathrm{Stable}(BP_*BP)$ ([MX26, Theorems 1.2(2) and 4.15]), and realized global motivic examples starting in the $\tau = 0$ special fiber $\mathrm{Mod}_{C\tau}$ whose ghostness and exact $p^r$-orders persist after forgetting $C\tau$-linearity into the uncompleted cellular motivic stable homotopy category $\mathrm{SH}(\mathbb{C})_{\mathrm{cell}}$ ([MX26, Theorem 1.3(1) and Proposition 5.5]). Those constructions live in the algebraic comodule and motivic categories rather than the topological chromatic categories $\mathrm{Sp}_{K(h)}^\omega$ and $\mathrm{Sp}_{E_h}^\omega$, where higher Adams differentials, hidden extensions, and exotic Picard elements in $\mathrm{Pic}_h$ intervene.
- **Ghost dimension of chromatic ring spectra (Hovey--Lockridge [HL11], [HL13]):** Hovey and Lockridge proved $\mathrm{ghdim}(E_h) = \mathrm{gldim}(E_h) = h$ [HL13, Corollary 2.4] (using the regular sequence on $\pi_* E_h$) and $\mathrm{ghdim}(S_{(p)}) = \mathrm{gldim}(S_{(p)}) = \infty$ [HL13, Corollary 2.2] (using Steenrod operations on skeleta of $B\mathbb{Z}/p$ detected by $H\mathbb{F}_p$). Because $L_h H\mathbb{F}_p \simeq 0$, the Steenrod-operation method collapses completely after chromatic localization, leaving $\mathrm{ghdim}(L_h S^0)$ and $\mathrm{ghdim}(L_{K(h)} S^0)$ open for all $h \ge 2$ at every prime $p$ and at $(h, p) = (1, 2)$ (while at $h = 1$ and odd $p$, combining Hopkins's $Y/p^R$ quotients from [HS99, Section 15.1] with our Section 7.2 also yields infinite ghost dimension, as noted in the first bullet and the Remark after Theorem C).

Our main results resolve all of these topological chromatic questions unconditionally and uniformly at every prime $p$ (including $p = 2$) and every height $h \ge 1$.

### Theorem A (Infinite Chromatic Composition Index and Unbounded $p$-Power Order)

Fix any prime $p$ and any chromatic height $h \ge 1$. Let $\mathrm{Pic}_h := \mathrm{Pic}(\mathrm{Sp}_{K(h)})$ and $\mathrm{Pic}(\mathrm{Sp}_{E_h})$ denote the Picard groups of invertible objects in $\mathrm{Sp}_{K(h)}$ and $\mathrm{Sp}_{E_h}$, respectively. Then there exists a finite integer $d = d(h, p) \ge 1$ (the descendability exponent of $E_h$ in $\mathrm{Sp}_{K(h)}$) with the following property: for every pair of integers $r \ge 1$ and $k \ge 1$, there exist a generalized Moore spectrum $M_I$ of type $h$, positive integers $N \ge 1$ (with $N \ge 2$ whenever $p = 2$) and $m \ge 1$, and a topological self-map
$$
\psi_{u, m} := (1 - \varphi_u)^d \colon X_m \longrightarrow X_m, \qquad X_m := L_{K(h)}(\Sigma^\infty \mathbb{C}P^m \wedge M_I) \simeq L_h(\Sigma^\infty \mathbb{C}P^m \wedge M_I) \in \mathrm{Sp}_{K(h)}^\omega \subseteq \mathrm{Sp}_{E_h}^\omega,
$$
where $u = 1 + p^N$ and $\varphi_u = L_{K(h)}(\Sigma^\infty q_u \wedge \mathrm{id}_{M_I})$, such that:
1. $\psi_{u, m}$ is a $\mathrm{Pic}_h$-graded ghost in $\mathrm{Sp}_{K(h)}^\omega$ (i.e., $[P, \psi_{u, m}]_{K(h)} = 0$ for every $P \in \mathrm{Pic}_h$) and a $\mathrm{Pic}(\mathrm{Sp}_{E_h})$-graded ghost in $\mathrm{Sp}_{E_h}^\omega$ (in particular, a $\mathbb{Z}$-graded ghost in both categories);
2. $p^{r-1} \cdot \psi_{u, m}^j \neq 0$ in $[X_m, X_m]_{K(h)} = [X_m, X_m]_{E_h}$ for every $1 \le j \le k$ (so every power $\psi_{u, m}^j$, $1 \le j \le k$, is nonzero and has additive order divisible by $p^r$).

Consequently, letting $\mathcal{I}$ denote any of the four topological chromatic ghost ideals $\mathcal{I}(\mathrm{Sp}_{K(h)}^\omega)$, $\mathcal{I}_{\mathrm{Pic}_h}(\mathrm{Sp}_{K(h)}^\omega)$, $\mathcal{I}(\mathrm{Sp}_{E_h}^\omega)$, or $\mathcal{I}_{\mathrm{Pic}(\mathrm{Sp}_{E_h})}(\mathrm{Sp}_{E_h}^\omega)$, we have
$$
p^{r-1} \cdot \mathcal{I}^k \neq 0 \quad \text{for all } r, k \ge 1,
$$
and in particular
$$
\mathrm{CompIndex}(\mathrm{Sp}_{K(h)}^\omega) = \mathrm{CompIndex}_{\mathrm{Pic}_h}(\mathrm{Sp}_{K(h)}^\omega) = \mathrm{CompIndex}(\mathrm{Sp}_{E_h}^\omega) = \mathrm{CompIndex}_{\mathrm{Pic}(\mathrm{Sp}_{E_h})}(\mathrm{Sp}_{E_h}^\omega) = \infty.
$$
Moreover:
- **(Effective large-prime exponent)** Whenever $p \nmid h$ and $(p-1) \nmid h$ (in particular, whenever $p > h + 1$), the explicit exponent $d_{\mathrm{eff}} = h^2 + 1$ already suffices to make $\psi_{u, m} = (1 - \varphi_u)^{h^2 + 1}$ a $\mathrm{Pic}_h$-graded ghost.
- **(Explicit height-1 odd-prime realization with uniform exact order)** When $h = 1$ and $p$ is odd, taking $M_I = M(p^r)$, $u = 1 + p^r$, $d_{\mathrm{eff}} = 2$, $p^a \ge 2k$, and $m = p^{r+a}$ yields $\psi_{u, m} = (1 - \varphi_u)^2$ whose powers $\psi_{u, m}, \psi_{u, m}^2, \dots, \psi_{u, m}^k$ all have the **same exact** additive order $p^r$.

### Theorem B (Non-Classification and Non-Fullness of Chromatic Homotopy Functors)

Fix any prime $p$ and any height $h \ge 1$. Let $\mathcal{P}_h \subseteq \mathrm{Ho}(\mathrm{Sp}_{K(h)})$ be the full additive subcategory of the homotopy category spanned by a set of representatives for $\mathrm{Pic}_h$, and let $H_{\mathcal{P}_h} \colon \mathrm{Ho}(\mathrm{Sp}_{K(h)}) \to \mathrm{Mod}\text{-}\mathcal{P}_h$ be the restricted Yoneda functor $X \mapsto [-, X]_{K(h)}|_{\mathcal{P}_h}$ into the abelian category of additive functors $\mathcal{P}_h^{\mathrm{op}} \to \mathrm{Ab}$. Then there exist compact spectra $A, B \in \mathrm{Sp}_{K(h)}^\omega \subseteq \mathrm{Sp}_{E_h}^\omega$ such that:
1. $A \not\simeq B$ in $\mathrm{Sp}_{K(h)}$ (and hence in $\mathrm{Sp}_{E_h}$ and $\mathrm{Sp}$);
2. $H_{\mathcal{P}_h}(A) \cong H_{\mathcal{P}_h}(B)$ in $\mathrm{Mod}\text{-}\mathcal{P}_h$. In particular:
   - for any coherent choice of $\mathrm{Pic}_h$-representatives in the sense of Dugger [Dug14] defining the associative $\mathrm{Pic}_h$-graded homotopy ring $\pi^\star_{\mathrm{Pic}_h}(L_{K(h)} S^0)$, we have $\pi^\star_{\mathrm{Pic}_h}(A) \cong \pi^\star_{\mathrm{Pic}_h}(B)$ as $\mathrm{Pic}_h$-graded $\pi^\star_{\mathrm{Pic}_h}(L_{K(h)} S^0)$-modules;
   - $\pi_*(A) \cong \pi_*(B)$ as $\mathbb{Z}$-graded modules over both $\pi_*(L_{K(h)} S^0)$ and $\pi_*(L_h S^0)$, and restricting along $L_{K(h)} \colon \mathrm{Sp}_{E_h} \to \mathrm{Sp}_{K(h)}$ yields $H_{\mathcal{P}_{E_h}}(A) \cong H_{\mathcal{P}_{E_h}}(B)$ (hence $\pi^\star_{\mathrm{Pic}(\mathrm{Sp}_{E_h})}(A) \cong \pi^\star_{\mathrm{Pic}(\mathrm{Sp}_{E_h})}(B)$ as $\mathrm{Pic}(\mathrm{Sp}_{E_h})$-graded $\pi^\star_{\mathrm{Pic}(\mathrm{Sp}_{E_h})}(L_h S^0)$-modules for any coherent Dugger choice of representatives of $\mathrm{Pic}(\mathrm{Sp}_{E_h})$).

Consequently, neither $H_{\mathcal{P}_h}$ (nor $\pi^\star_{\mathrm{Pic}_h}$) on $\mathrm{Sp}_{K(h)}^\omega$ nor $\pi_*$ on $\mathrm{Sp}_{E_h}^\omega$ is full.

### Theorem C (Infinite Ghost and Global Dimensions of $L_h S^0$ and $L_{K(h)} S^0$)

Fix any prime $p$ and any height $h \ge 1$, and let $R$ denote either of the commutative $S$-algebras ($E_\infty$-ring spectra) $L_h S^0$ or $L_{K(h)} S^0$. For every integer $k \ge 1$, there exists a compact $K(h)$-local spectrum $X_m \in \mathrm{Sp}_{K(h)}^\omega \subseteq \mathrm{Sp}_{E_h}^\omega$, canonically realized as a compact (perfect) $R$-module $\widetilde{X}_m \in \mathrm{Perf}(R) = \mathcal{D}(R)^\omega$, whose homological dimensions in $\mathcal{D}(R) = \mathrm{Ho}(\mathrm{Mod}_R)$ and in the category of $\mathbb{Z}$-graded $\pi_*(R)$-modules satisfy
$$
\operatorname{fd}_{\pi_*(R)}^{\mathrm{gr}}(\pi_* X_m) \ge \operatorname{cfdim}_R(\widetilde{X}_m) = \operatorname{fdim}_R(\widetilde{X}_m) = \operatorname{pdim}_R(\widetilde{X}_m) \ge k,
$$
$$
\operatorname{pd}_{\pi_*(R)}^{\mathrm{gr}}(\pi_* X_m) \ge \operatorname{pdim}_R(\widetilde{X}_m) \ge k, \qquad \operatorname{id}_{\pi_*(R)}^{\mathrm{gr}}(\pi_* X_m) \ge \operatorname{idim}_R(\widetilde{X}_m) \ge k.
$$
In particular, for both $R = L_h S^0$ and $R = L_{K(h)} S^0$,
$$
\mathrm{ghdim}(R) = \mathrm{gldim}(R) = \mathrm{w.gl.dim}_{\mathrm{gr}}(\pi_* R) = \mathrm{gl.dim}_{\mathrm{gr}}(\pi_* R) = \infty.
$$

*Remark on novelty in Theorem C.* The Hovey--Lockridge inequality $\mathrm{ghdim}(R) \le \mathrm{w.gl.dim}_{\mathrm{gr}}(\pi_* R) \le \mathrm{gl.dim}_{\mathrm{gr}}(\pi_* R)$ ([HL11, Corollary 2.7], [HL13, Theorem 1.7]) is only an upper bound on $\mathrm{ghdim}(R)$ and does not bound $\mathrm{ghdim}(R)$ from below. Theorem C establishes $\mathrm{ghdim}(L_h S^0) = \mathrm{gldim}(L_h S^0) = \infty$ and $\mathrm{ghdim}(L_{K(h)} S^0) = \mathrm{gldim}(L_{K(h)} S^0) = \infty$ uniformly at all primes $p$ and heights $h \ge 1$ directly from our projective-space ghosts (noting that at $h = 1$, odd $p$, the extended Hopkins quotients $Y/p^R$ from [HS99, Section 15.1] also yield the same dimension bounds when combined with Section 7.2), and simultaneously realizes arbitrarily large graded flat, projective, and injective dimensions over $\pi_* R$ by homotopy modules of compact $K(h)$-local spectra.

---

## 2. Setup, Conventions, and $K(h)$-Locality

Fix a prime $p$ and an integer $h \ge 1$. Write $\wedge$ for the ordinary smash product in $\mathrm{Sp}$, and $\otimes_{K(h)} := L_{K(h)}(- \wedge -)$ for the symmetric monoidal product in $\mathrm{Sp}_{K(h)}$ (when an argument $W \in \mathrm{Sp}$ is not already $K(h)$-local, we write $P^{-1} \otimes_{K(h)} L_{K(h)} W = L_{K(h)}(P^{-1} \wedge W)$ explicitly).

### 2.1. Morava $E$-theory and Compatible $p$-Typical Orientation

Let $\Gamma_h$ be the height-$h$ Honda formal group law over $\mathbb{F}_{p^h}$, characterized by its $p$-series $[p]_{\Gamma_h}(x) = x^{p^h}$. Let $E_h = E(\mathbb{F}_{p^h}, \Gamma_h)$ be the Lubin--Tate Morava $E$-theory spectrum, which is a $K(h)$-local $E_\infty$-ring spectrum carrying a continuous action of the extended Morava stabilizer group $\mathbb{G}_h = \mathbb{S}_h \rtimes \mathrm{Gal}(\mathbb{F}_{p^h}/\mathbb{F}_p)$ by Goerss--Hopkins--Miller [Rez98], [GH04], [DH04]. We adopt a fixed **left** action convention: each $g \in \mathbb{G}_h$ acts by an $E_\infty$-ring automorphism $\psi^g \in \mathrm{Aut}_{\mathrm{CAlg}}(E_h)$ satisfying $\psi^{g_1 g_2} = \psi^{g_1} \circ \psi^{g_2}$.

We equip $E_h$ with the standard $p$-typical Landweber-exact orientation $\Phi \colon BP \to E_h$ classifying the universal $p$-typical deformation $F_{\mathrm{univ}}$ of $\Gamma_h$ over
$$
\pi_*(E_h) \cong W(\mathbb{F}_{p^h})[[u_1, \dots, u_{h-1}]][\beta^{\pm 1}], \qquad |u_j| = 0 \ (1 \le j \le h-1), \quad |\beta| = 2,
$$
with $E_h^0 := \pi_0(E_h) = W(\mathbb{F}_{p^h})[[u_1, \dots, u_{h-1}]]$ and maximal ideal $\mathfrak{m} = (p, u_1, \dots, u_{h-1})$. Using the **Araki** generators $v_1^{\mathrm{Ar}}, v_2^{\mathrm{Ar}}, \dots \in BP_*$ (characterized by $[p]_{F_{BP}}(x) = \sum_{n \ge 0}^{F_{BP}} v_n^{\mathrm{Ar}} x^{p^n}$ with $v_0^{\mathrm{Ar}} = p$), the universal $p$-typical deformation has $p$-series $[p]_{F_{\mathrm{univ}}}(x) = p x +_{F_{\mathrm{univ}}} u_1 x^p +_{F_{\mathrm{univ}}} \dots +_{F_{\mathrm{univ}}} u_{h-1} x^{p^{h-1}} +_{F_{\mathrm{univ}}} x^{p^h}$, so $\Phi$ satisfies literally
$$
\Phi(v_j^{\mathrm{Ar}}) = u_j \beta^{p^j - 1} \quad (1 \le j \le h-1), \qquad \Phi(v_h^{\mathrm{Ar}}) = \beta^{p^h - 1}, \qquad \Phi(v_j^{\mathrm{Ar}}) = 0 \quad (j > h).
$$
More generally, for *any* fixed choice of polynomial generators $v_1, v_2, \dots \in BP_*$ generating the invariant prime ideals $I_k = (p, v_1, \dots, v_{k-1})$ for all $k \ge 1$ (such as Araki or Hazewinkel generators), we have $v_j \equiv c_j v_j^{\mathrm{Ar}} \pmod{I_j}$ for some $c_j \in \mathbb{Z}_{(p)}^\times$, so the degree-$0$ images $w_j := \beta^{-(p^j - 1)} \Phi(v_j) \in E_h^0$ ($1 \le j \le h-1$) satisfy $w_j \equiv c_j u_j \pmod{(p, u_1, \dots, u_{j-1})}$. By induction on $j$, $(p, w_1, \dots, w_{h-1}) = (p, u_1, \dots, u_{h-1}) = \mathfrak{m}$, so $(p, w_1, \dots, w_{h-1})$ is a regular system of parameters of the complete regular local ring $E_h^0$ with $E_h^0 = W(\mathbb{F}_{p^h})[[w_1, \dots, w_{h-1}]]$ (and $w_j = u_j$ identically for Araki generators).

Normalizing the complex orientation class $\xi \in \widetilde{E}_h^2(\mathbb{C}P^\infty)$ so that $\xi|_{S^2} = \Sigma^2(1) \in \widetilde{E}_h^2(S^2)$ and setting the degree-$0$ formal-group coordinate
$$
x := \beta \xi \in \widetilde{E}_h^0(\mathbb{C}P^\infty)
$$
yields $E_h^0(\mathbb{C}P^\infty) \cong E_h^0[[x]]$ carrying the universal deformation formal group law $F_{\mathrm{univ}}(x_1, x_2) \in E_h^0[[x_1, x_2]]$ whose reduction modulo $\mathfrak{m}$ is $\Gamma_h$ over $\mathbb{F}_{p^h}$ with $[p]_{\Gamma_h}(x) = x^{p^h}$. For every $m \ge 1$, the reduced suspension spectrum $\Sigma^\infty \mathbb{C}P^m$ (pointed at $[1 : 0 : \dots : 0]$) has cells only in even dimensions $2, 4, \dots, 2m$, so the Atiyah--Hirzebruch spectral sequence collapses and yields
$$
\widetilde{E}_h^0(\mathbb{C}P^m) \cong (x)/(x^{m+1}) = E_h^0\{x, x^2, \dots, x^m\}, \qquad (E_h)_*(\Sigma^\infty \mathbb{C}P^m) \cong (E_h)_* \otimes_{E_h^0} (E_h)_0(\Sigma^\infty \mathbb{C}P^m),
$$
with $(E_h)_0(\Sigma^\infty \mathbb{C}P^m)$ free of rank $m$ over $E_h^0$.

For any spectrum $Y$, we denote its completed Morava $E$-homology by $(E_h^\vee)_*(Y) := \pi_*(L_{K(h)}(E_h \wedge Y))$, which carries a left action of $\mathbb{G}_h$ via $g \cdot y := L_{K(h)}(\psi^g \wedge \mathrm{id}_Y)_*(y)$.

### 2.2. Construction of the Test Family and $K(h)$-Locality

For any finite $p$-local spectrum $F$ of chromatic type $h$ (in particular, any generalized Moore spectrum $M_I$ of type $h$) and any integer $m \ge 1$, set $W_m := \Sigma^\infty \mathbb{C}P^m \wedge F$ and define
$$
X_m := L_{K(h)}(W_m) = L_{K(h)}(\Sigma^\infty \mathbb{C}P^m \wedge F).
$$
For any positive integer $u$, define the pointed continuous map $q_u \colon \mathbb{C}P^m \to \mathbb{C}P^m$ by
$$
q_u([z_0 : z_1 : \dots : z_m]) := [z_0^u : z_1^u : \dots : z_m^u],
$$
which fixes the basepoint $[1 : 0 : \dots : 0]$ and therefore induces $\Sigma^\infty q_u \colon \Sigma^\infty \mathbb{C}P^m \to \Sigma^\infty \mathbb{C}P^m$ and the topological endomorphism
$$
\varphi_u := L_{K(h)}(\Sigma^\infty q_u \wedge \mathrm{id}_F) \colon X_m \longrightarrow X_m.
$$

**Lemma 2.1 ($K(h)$-locality and compactness).**
*Let $N \in \mathrm{Sp}_{E_h}$ be any $E_h$-local spectrum and $W$ any finite $p$-local spectrum of chromatic type $\ge h$. Then the ordinary smash product $N \wedge W$ is already $K(h)$-local. Consequently:*
1. *$L_{K(h)}(W) \simeq L_h(W) \simeq L_{K(h)}(S^0) \wedge W$; in particular, for $m \ge 1$ and any finite type-$h$ spectrum $F$, $W_m = \Sigma^\infty \mathbb{C}P^m \wedge F$ has type $h$ and $X_m = L_{K(h)}(W_m) \simeq L_h(W_m) \simeq L_{K(h)}(S^0) \wedge W_m$ lies in $\mathrm{Sp}_{K(h)}^\omega \subseteq \mathrm{Sp}_{E_h}^\omega$.*
2. *For every $P \in \mathrm{Pic}_h$, $E_h \otimes_{K(h)} P^{-1} \simeq \Sigma^{\epsilon(P)} E_h$ as an $E_h$-module for a unique $\epsilon(P) \in \{0, 1\}$, and the natural localization maps induce equivalences*
$$
L_{K(h)}(E_h \wedge P^{-1} \wedge X_m) \;\simeq\; L_{K(h)}(E_h \wedge P^{-1} \wedge W_m) \;\simeq\; (E_h \otimes_{K(h)} P^{-1}) \wedge W_m.
$$

*Proof.* Let $Z$ be any $K(h)$-acyclic spectrum ($K(h)_*(Z) = 0$). Since $W$ is a finite $p$-local spectrum of type $\ge h$, its Spanier--Whitehead dual $DW = F(W, S^0_{(p)})$ in $\mathrm{Sp}_{(p)}$ is also finite $p$-local of type $\ge h$, so $K(j)_*(DW) = 0$ for all $0 \le j < h$. By the Künneth isomorphism for the field spectra $K(j)$, we obtain $K(j)_*(Z \wedge DW) \cong K(j)_*(Z) \otimes_{K(j)_*} K(j)_*(DW) = 0$ for every $0 \le j \le h$. Because $E_h$ and $E(h)$ have the same Bousfield class, and a spectrum is $E(h)$-acyclic if and only if it is $K(j)$-acyclic for all $0 \le j \le h$ [Rav84, Theorem 2.1(d)], [HS99, Lemma 7.2], $Z \wedge DW$ is $E_h$-acyclic. Applying Spanier--Whitehead duality in $\mathrm{Sp}_{(p)}$ across all suspensions (using that $N$ is $p$-local) gives
$$
[\Sigma^n Z, \, N \wedge W]_{\mathrm{Sp}} \cong [\Sigma^n Z_{(p)}, \, N \wedge W]_{\mathrm{Sp}_{(p)}} \cong [\Sigma^n Z_{(p)} \wedge DW, \, N]_{\mathrm{Sp}_{(p)}} \cong [\Sigma^n Z \wedge DW, \, N]_{\mathrm{Sp}} = 0 \quad \text{for all } n \in \mathbb{Z},
$$
because $N \in \mathrm{Sp}_{E_h}$. Thus $N \wedge W$ is $K(h)$-local.

For (1), both $L_h(S^0)$ and $L_{K(h)}(S^0)$ are $E_h$-local, so $L_h(S^0) \wedge W$ and $L_{K(h)}(S^0) \wedge W$ are already $K(h)$-local; since $W \to L_h(S^0) \wedge W$ (which equals $L_h(W)$ by the Hopkins--Ravenel smashing theorem [Rav92, Theorem 7.5.6]) and $W \to L_{K(h)}(S^0) \wedge W$ are both $K(h)$-equivalences, we obtain $L_{K(h)}(W) \simeq L_h(W) \simeq L_{K(h)}(S^0) \wedge W$. For $m \ge 1$, the even cells of $\Sigma^\infty \mathbb{C}P^m$ make $K(j)_*(\Sigma^\infty \mathbb{C}P^m)$ free of rank $m \ge 1$ over $K(j)_*$ for every $j \ge 0$, so $W_m = \Sigma^\infty \mathbb{C}P^m \wedge F$ has type $h$ whenever $F$ has type $h$. By [HS99, Theorems 7.3 and 8.5], $\mathrm{Sp}_{K(h)}^\omega$ is the thick subcategory generated by $L_{K(h)}(F)$, and every object of $\mathrm{Sp}_{K(h)}^\omega$ is a retract of $L_{K(h)}(W) \simeq L_h(W)$ for a finite type-$h$ spectrum $W$, hence compact in $\mathrm{Sp}_{E_h}$.

For (2), by [HS99, Proposition 14.2], $P \in \mathrm{Pic}_h$ implies $E_h^*(P) \cong \Sigma^s E_h^*$ for some $s \in \mathbb{Z}$. Since $P$ is dualizable in $\mathrm{Sp}_{K(h)}$ with inverse $P^{-1} \simeq F(P, L_{K(h)} S^0)$, the $K(h)$-local $E_h$-module $E_h \otimes_{K(h)} P^{-1}$ has homotopy $(E_h^\vee)_*(P^{-1}) \cong E_h^{-*}(P) \cong \Sigma^{\epsilon(P)} (E_h)_*$ for a unique $\epsilon(P) \in \{0, 1\}$ (using $2$-periodicity of $E_h$). Choosing a generator $e_P \in \pi_{\epsilon(P)}(E_h \otimes_{K(h)} P^{-1})$ yields an $E_h$-module equivalence $\Sigma^{\epsilon(P)} E_h \xrightarrow{\sim} E_h \otimes_{K(h)} P^{-1}$ (no $\mathbb{G}_h$-equivariance is needed for this underlying $E_h$-module equivalence). In particular, $E_h \otimes_{K(h)} P^{-1}$ is $E_h$-local, so $(E_h \otimes_{K(h)} P^{-1}) \wedge W_m$ is already $K(h)$-local by the first claim. Since $W_m \to X_m$ and $E_h \wedge P^{-1} \to E_h \otimes_{K(h)} P^{-1}$ are $K(h)$-equivalences, the stated equivalences follow. $\square$

---

## 3. Central Stabilizer Action, Lubin--Tate Rigidity, and Kronecker Duality

Inside the Morava stabilizer group $\mathbb{S}_h = \mathrm{Aut}_{\mathbb{F}_{p^h}}(\Gamma_h) \le \mathbb{G}_h$, the $p$-adic units embed centrally via $\iota \colon \mathbb{Z}_p^\times \hookrightarrow Z(\mathbb{G}_h)$, sending $a \in \mathbb{Z}_p^\times$ to the formal multiplication automorphism $[a]_{\Gamma_h}$ with trivial Galois component. Because different sources adopt opposite left/right marking conventions for the Goerss--Hopkins--Miller action (so that $\psi^{\iota(a)}$ induces either $[a]$ or $[a^{-1}]$ on $E_h^0(\mathbb{C}P^\infty)$), we formulate our action completely independently of this convention.

**Lemma 3.1 (Convention-independent central action and Kronecker duality).**
*For every $a \in \mathbb{Z}_p^\times$, there is a unique element $g_a \in \iota(\mathbb{Z}_p^\times) \le Z(\mathbb{G}_h)$ whose $E_\infty$-ring automorphism $\Psi_a := \psi^{g_a} \in \mathrm{Aut}_{\mathrm{CAlg}}(E_h)$ satisfies the following properties:*
1. *$(\Psi_a)_* = \mathrm{id}_{E_h^0}$ on $\pi_0(E_h) = E_h^0$.*
2. *On $E_h^0(\mathbb{C}P^\infty) \cong E_h^0[[x]]$, $(\Psi_a)_*(x) = [a]_{F_{\mathrm{univ}}}(x)$, and on $\pi_2(E_h) = E_h^0 \cdot \beta$, $(\Psi_a)_*(\beta) = a \cdot \beta$.*
3. *The map $a \mapsto g_a$ is a topological group isomorphism $\mathbb{Z}_p^\times \xrightarrow{\sim} \iota(\mathbb{Z}_p^\times) \le Z(\mathbb{G}_h)$ carrying $1 + p^n \mathbb{Z}_p$ onto $\iota(1 + p^n \mathbb{Z}_p)$ for every $n \ge 1$.*
4. *For every positive integer $u \in \mathbb{Z}_{>0}$ with $p \nmid u$ and every $m \ge 1$, the geometric map $q_u \colon \mathbb{C}P^m \to \mathbb{C}P^m$ satisfies $q_u^* = (\Psi_u)_*$ in cohomological degree $0$ on $\widetilde{E}_h^0(\mathbb{C}P^m)$ (note that in degree $-2k$, $(\Psi_u)_*$ acquires an extra scalar factor $u^k$ from $\beta^k$), and on degree-$0$ homology $(E_h)_0(\Sigma^\infty \mathbb{C}P^m)$ we have*
$$
(\mathrm{id}_{E_h} \wedge \Sigma^\infty q_u)_* \;=\; (\Psi_{u^{-1}} \wedge \mathrm{id}_{\Sigma^\infty \mathbb{C}P^m})_* \;:\; (E_h)_0(\Sigma^\infty \mathbb{C}P^m) \longrightarrow (E_h)_0(\Sigma^\infty \mathbb{C}P^m).
$$

*Proof.* Let $\mathrm{Def}_{\Gamma_h}$ denote the Lubin--Tate deformation functor sending a complete local Noetherian ring $(A, \mathfrak{m}_A)$ equipped with a residue-field identification $\mathbb{F}_{p^h} \xrightarrow{\sim} A/\mathfrak{m}_A$ to the set of isomorphism classes of pairs $(G, \eta)$, where $G$ is a formal group over $A$ and $\eta \colon \Gamma_h \xrightarrow{\sim} G \bmod \mathfrak{m}_A$ is an isomorphism over $\mathbb{F}_{p^h}$. By Lubin--Tate theory, $\mathrm{Def}_{\Gamma_h}(A) \cong \mathrm{Hom}_{\mathrm{cts}, \mathbb{F}_{p^h}}(E_h^0, A)$, the set of continuous local ring homomorphisms preserving the residue-field identification $\mathbb{F}_{p^h}$. Because every $a \in \mathbb{Z}_p^\times$ defines a canonical automorphism $[a]_G \colon G \xrightarrow{\sim} G$ of every formal group $G$ over a $p$-complete local ring $A$ (obtained by $p$-adically completing integer multiplication $[n]_G$), and $[a]_G$ reduces modulo $\mathfrak{m}_A$ to $[a]_{G \bmod \mathfrak{m}_A} = \eta \circ [a]_{\Gamma_h} \circ \eta^{-1}$, the morphism $[a]_G$ establishes an isomorphism of deformations $(G, \eta) \xrightarrow{\sim} (G, \eta \circ [a]_{\Gamma_h})$ (and likewise $[a^{-1}]_G$ for the inverse marking convention). Hence $\iota(\mathbb{Z}_p^\times)$ acts trivially on the set of isomorphism classes $\mathrm{Def}_{\Gamma_h}(A)$ for every $A$, so by Yoneda's lemma (within the category of complete local Noetherian rings with residue-field identification $\mathbb{F}_{p^h}$, where $\iota(\mathbb{Z}_p^\times)$ acts with trivial Galois component and hence preserves the residue-field marking) $\psi^g_* = \mathrm{id}_{E_h^0}$ on $E_h^0$ for every $g \in \iota(\mathbb{Z}_p^\times)$.

Next, we prove **Lubin--Tate rigidity**: if $f_1, f_2 \colon F_{\mathrm{univ}} \to F_{\mathrm{univ}}$ are two formal-group endomorphisms over $E_h^0$ with $f_1(x) \equiv f_2(x) \pmod{\mathfrak{m}}$, then $f_1 = f_2$. Set $D(x) := f_1(x) -_{F_{\mathrm{univ}}} f_2(x) \in E_h^0[[x]]$. Then $D$ is an endomorphism of $F_{\mathrm{univ}}$ with $D(x) \in \mathfrak{m} E_h^0[[x]]$. Suppose for contradiction that $D \neq 0$. Because $E_h^0$ is $\mathfrak{m}$-adically separated ($\bigcap_{k \ge 1} \mathfrak{m}^k = 0$), there exists a largest $k \ge 1$ such that $D(x) \in \mathfrak{m}^k E_h^0[[x]]$. In the homomorphism equation $D(F_{\mathrm{univ}}(x_1, x_2)) = F_{\mathrm{univ}}(D(x_1), D(x_2))$, every nonlinear term $c_{ij} D(x_1)^i D(x_2)^j$ ($i, j \ge 1$) lies in $\mathfrak{m}^{2k} \subseteq \mathfrak{m}^{k+1}$, and on the left-hand side $D(F_{\mathrm{univ}}(x_1, x_2)) \equiv D(\Gamma_h(x_1, x_2)) \pmod{\mathfrak{m}^{k+1}}$ since all coefficients of $D$ lie in $\mathfrak{m}^k$. Choose an $\mathbb{F}_{p^h}$-linear functional $\ell \colon \mathfrak{m}^k/\mathfrak{m}^{k+1} \to \mathbb{F}_{p^h}$ such that $\bar{D}(x) := \ell(D(x)) \in \mathbb{F}_{p^h}[[x]]$ is nonzero. Then $\bar{D}(\Gamma_h(x_1, x_2)) = \bar{D}(x_1) + \bar{D}(x_2)$ in $\mathbb{F}_{p^h}[[x_1, x_2]]$, so $\bar{D} \colon \Gamma_h \to \widehat{\mathbb{G}}_a$ is a formal-group homomorphism over $\mathbb{F}_{p^h}$. Evaluating on the $p$-series gives
$$
\bar{D}(x^{p^h}) = \bar{D}([p]_{\Gamma_h}(x)) = [p]_{\widehat{\mathbb{G}}_a}(\bar{D}(x)) = p \cdot \bar{D}(x) = 0 \quad \text{in } \mathbb{F}_{p^h}[[x]].
$$
Since $x \mapsto x^{p^h}$ is injective on $\mathbb{F}_{p^h}[[x]]$, this forces $\bar{D} = 0$, a contradiction. Thus $f_1 = f_2$.

Now let $g \in \iota(\mathbb{Z}_p^\times)$. Because $\psi^g_* = \mathrm{id}_{E_h^0}$ and $\psi^g$ is an $E_\infty$-ring automorphism of $E_h$, the induced map $\psi^g_* \colon E_h^0(\mathbb{C}P^\infty) \to E_h^0(\mathbb{C}P^\infty)$ is a continuous $E_h^0$-linear Hopf-algebra automorphism, i.e., an automorphism of $F_{\mathrm{univ}}$ over $E_h^0$. By the Goerss--Hopkins--Miller construction [Rez98, Section 2], [GH04, Section 7], [DH04, Section 2], the map induced by $\psi^g$ on $\mathrm{Spf}\, E_h^0(\mathbb{C}P^\infty)$ reduces modulo $\mathfrak{m}$ to the stabilizer automorphism $g^{\pm 1} \in \mathrm{Aut}_{\mathbb{F}_{p^h}}(\Gamma_h)$, so as $g$ ranges over $\iota(\mathbb{Z}_p^\times)$, the reductions modulo $\mathfrak{m}$ exhaust $\{[a]_{\Gamma_h} : a \in \mathbb{Z}_p^\times\}$ via a topological group isomorphism $\iota(\mathbb{Z}_p^\times) \xrightarrow{\sim} \mathbb{Z}_p^\times$ (either $a \mapsto a$ or $a \mapsto a^{-1}$, depending on the marking convention). For each $a \in \mathbb{Z}_p^\times$, let $g_a \in \iota(\mathbb{Z}_p^\times)$ be the unique element whose reduction modulo $\mathfrak{m}$ is $[a]_{\Gamma_h}$, and set $\Psi_a := \psi^{g_a}$. Both $(\Psi_a)_*(x)$ and $[a]_{F_{\mathrm{univ}}}(x)$ are endomorphisms of $F_{\mathrm{univ}}$ over $E_h^0$ reducing to $[a]_{\Gamma_h}(x)$ modulo $\mathfrak{m}$, so Lubin--Tate rigidity gives $(\Psi_a)_*(x) = [a]_{F_{\mathrm{univ}}}(x)$. Since $[a_1]([a_2](x)) = [a_1 a_2](x)$ and $(\Psi_{a_1})_*$ is $E_h^0$-linear, $a \mapsto g_a$ is a topological group isomorphism $\mathbb{Z}_p^\times \xrightarrow{\sim} \iota(\mathbb{Z}_p^\times)$ preserving the filtration $1 + p^n \mathbb{Z}_p$ for every $n \ge 1$, establishing (1) and (3).

For the action on $\beta \in \pi_2(E_h)$, let $i \colon S^2 = \mathbb{C}P^1 \hookrightarrow \mathbb{C}P^\infty$ be the bottom cell inclusion. By definition of $x = \beta \xi$, we have $i^*(x) = \beta \cdot \Sigma^2(1) \in \widetilde{E}_h^0(S^2)$ and $i^*(x^2) = 0$. Applying the ring-spectrum map $\Psi_a$ (which fixes $\Sigma^2(1)$) gives
$$
(\Psi_a)_*(\beta) \cdot \Sigma^2(1) = (\Psi_a)_*(i^*(x)) = i^*\bigl([a]_{F_{\mathrm{univ}}}(x)\bigr) = i^*(a x + O(x^2)) = a \beta \cdot \Sigma^2(1),
$$
whence $(\Psi_a)_*(\beta) = a \cdot \beta$, proving (2).

For (4), let $u \in \mathbb{Z}_{>0}$ with $p \nmid u$. On $\mathbb{C}P^m$, the homogeneous coordinate sections $z_0, \dots, z_m$ of $\mathcal{O}(1)$ pull back along $q_u$ to $z_0^u, \dots, z_m^u$, so $q_u^*(\mathcal{O}(1)) \cong \mathcal{O}(u)$ and hence $q_u^*(\mathcal{O}(-1)) \cong \mathcal{O}(-1)^{\otimes u}$. Therefore $q_u^*(x) = [u]_{F_{\mathrm{univ}}}(x) = (\Psi_u)_*(x)$ in $\widetilde{E}_h^0(\mathbb{C}P^m) \cong (x)/(x^{m+1})$. Since both $q_u^*$ and $(\Psi_u)_*$ are $E_h^0$-algebra homomorphisms generated by $x$, we have $q_u^* = (\Psi_u)_*$ on $\widetilde{E}_h^0(\mathbb{C}P^m)$.

Finally, consider the Kronecker pairing $\langle -, - \rangle \colon \widetilde{E}_h^0(\mathbb{C}P^m) \otimes_{E_h^0} (E_h)_0(\Sigma^\infty \mathbb{C}P^m) \to E_h^0$ sending $f \colon \Sigma^\infty \mathbb{C}P^m \to E_h$ and $b \colon S^0 \to E_h \wedge \Sigma^\infty \mathbb{C}P^m$ to $\mu_{E_h} \circ (\mathrm{id}_{E_h} \wedge f) \circ b \in \pi_0(E_h) = E_h^0$. Because $\Sigma^\infty \mathbb{C}P^m$ has finitely many even cells, both modules are free of rank $m$ over $E_h^0$ and $\langle -, - \rangle$ is a perfect pairing. For all $f \in \widetilde{E}_h^0(\mathbb{C}P^m)$ and $b \in (E_h)_0(\Sigma^\infty \mathbb{C}P^m)$, naturality gives
$$
\langle f, \, (\mathrm{id}_{E_h} \wedge \Sigma^\infty q_u)_*(b) \rangle = \langle q_u^*(f), \, b \rangle = \langle (\Psi_u)_*(f), \, b \rangle.
$$
On the other hand, since $\Psi_{u^{-1}}$ is a ring-spectrum map fixing $E_h^0$, we have $\mu_{E_h} \circ (\Psi_{u^{-1}} \wedge \Psi_{u^{-1}}) = \Psi_{u^{-1}} \circ \mu_{E_h}$ and therefore
$$
\langle (\Psi_{u^{-1}})_*(f'), \, (\Psi_{u^{-1}} \wedge \mathrm{id}_{\Sigma^\infty \mathbb{C}P^m})_*(b) \rangle = (\Psi_{u^{-1}})_*(\langle f', b \rangle) = \langle f', b \rangle.
$$
Setting $f' := (\Psi_u)_*(f)$ yields $\langle f, (\Psi_{u^{-1}} \wedge \mathrm{id}_{\Sigma^\infty \mathbb{C}P^m})_*(b) \rangle = \langle (\Psi_u)_*(f), b \rangle$. By nondegeneracy of $\langle -, - \rangle$, $(\mathrm{id}_{E_h} \wedge \Sigma^\infty q_u)_* = (\Psi_{u^{-1}} \wedge \mathrm{id}_{\Sigma^\infty \mathbb{C}P^m})_*$ on $(E_h)_0(\Sigma^\infty \mathbb{C}P^m)$. $\square$

---

## 4. Uniform $\mathrm{Pic}_h$-Trivialization via Finite Local Rings

The equality in Lemma 3.1(4) holds in degree $0$; in nonzero even degrees $2k$, $\Psi_{u^{-1}}$ multiplies $\beta^k$ by $u^{-k}$, and smashing with $P^{-1} \in \mathrm{Pic}_h$ twists the stabilizer action by a $1$-cocycle $\chi_P$. We eliminate *all* of these twists simultaneously for every $P \in \mathrm{Pic}_h$, every $m \ge 1$, and every $t \in \mathbb{Z}$ using a single congruence depth $N$ depending only on $F$.

**Lemma 4.1 (Uniform $\mathrm{Pic}_h$-action trivialization).**
*Let $F$ be any finite $p$-local spectrum of chromatic type $h$. Then $M_F := (E_h)_0(F) \oplus (E_h)_1(F)$ is a finite abelian $p$-group. Let $p^{r_F}$ annihilate $M_F$, let $m_F := |\mathrm{Aut}_{\mathbb{Z}}(M_F)| = \nu_F \cdot p^{e_F}$ with $\gcd(\nu_F, p) = 1$, and fix any integer*
$$
N \;\ge\; \max(r_F, \, e_F + 2, \, 2).
$$
*Set $u := 1 + p^N$ and let $z := g_{u^{-1}} \in Z(\mathbb{G}_h)$ be the central element realizing $\Psi_{u^{-1}}$ from Lemma 3.1. Then:*
1. *For every $P \in \mathrm{Pic}_h$ and every $t \in \mathbb{Z}$, the central element $z$ acts as the identity on $(E_h^\vee)_t(P^{-1} \otimes_{K(h)} L_{K(h)} F)$.*
2. *For every $P \in \mathrm{Pic}_h$, every $m \ge 1$, and every $t \in \mathbb{Z}$, the map $(\mathrm{id}_{P^{-1}} \otimes_{K(h)} \varphi_u)_*$ on $(E_h^\vee)_t(P^{-1} \otimes_{K(h)} X_m)$ coincides identically with the left action of the central element $z \in Z(\mathbb{G}_h)$.*

*Proof.* First, we verify that $M_F$ is a finite abelian $p$-group. Let $\mathcal{T} \subseteq \mathrm{Sp}_{(p)}^{\mathrm{fin}}$ be the full subcategory of finite $p$-local spectra $W$ for which $(E_h)_0(W) \oplus (E_h)_1(W)$ is finite. Because $E_h$ is $2$-periodic, $\mathcal{T}$ is thick (closed under suspensions, cofibers, and retracts). By [HS98, Theorem 9] and [HS99, Section 4], for a fixed choice of polynomial generators $v_1, \dots, v_{h-1} \in BP_*$ generating the invariant prime ideals $I_k$, there exists a generalized Moore spectrum $M_I$ of type $h$ with $BP_*(M_I) \cong BP_*/(p^{i_0}, v_1^{i_1}, \dots, v_{h-1}^{i_{h-1}})$. By Landweber exactness of $E_h$ over $BP$ and Section 2.1, setting $w_j := \beta^{-(p^j - 1)} \Phi(v_j) \in E_h^0$ gives $E_h^0 = W(\mathbb{F}_{p^h})[[w_1, \dots, w_{h-1}]]$, so $(E_h)_0(M_I) \cong E_h^0/(p^{i_0}, w_1^{i_1}, \dots, w_{h-1}^{i_{h-1}})$ has finite cardinality $p^{h \cdot i_0 i_1 \cdots i_{h-1}}$, and $(E_h)_1(M_I) = 0$. Hence $M_I \in \mathcal{T}$. By the Hopkins--Smith thick subcategory theorem [HS98, Theorem 7], every finite $p$-local spectrum $F$ of type $h$ belongs to $\mathcal{T}$, so $M_F$ is a finite abelian $p$-group (note also $(E_h^\vee)_*(F) \cong (E_h)_*(F)$ by Lemma 2.1).

Let $I_F := \mathrm{Ann}_{E_h^0}(M_F)$ and $R_F := E_h^0 / I_F$. Because $R_F$ acts faithfully on $M_F$, its unit group embeds as a subgroup $R_F^\times \hookrightarrow \mathrm{Aut}_{\mathbb{Z}}(M_F)$, so $|R_F^\times|$ divides $m_F = \nu_F p^{e_F}$.

For *every* prime $p$ (including $p = 2$, where $p^2 = 4$ avoids the $-1$ torsion unit), the $p$-adic logarithm defines a continuous group isomorphism $\log_p \colon (1 + p^2 \mathbb{Z}_p, \times) \xrightarrow{\sim} (p^2 \mathbb{Z}_p, +)$. Under $\log_p$, raising to the $m_F$-th power corresponds to multiplication by $m_F = \nu_F p^{e_F}$ on $p^2 \mathbb{Z}_p$, whose image is precisely $\nu_F p^{e_F} \cdot p^2 \mathbb{Z}_p = p^{e_F + 2} \mathbb{Z}_p$ because $\nu_F \in \mathbb{Z}_p^\times$. Applying $\exp_p$ gives the exact equality of subgroups
$$
(1 + p^2 \mathbb{Z}_p)^{m_F} \;=\; 1 + p^{e_F + 2} \mathbb{Z}_p.
$$
Since $N \ge \max(r_F, e_F + 2, 2)$, we have $u^{-1} \in 1 + p^N \mathbb{Z}_p \subseteq (1 + p^2 \mathbb{Z}_p)^{m_F}$. Thus $u^{-1} = w^{m_F}$ for some $w \in 1 + p^2 \mathbb{Z}_p$, and by Lemma 3.1(3), $z = g_{u^{-1}} = (g_w)^{m_F}$ in $\iota(1 + p^2 \mathbb{Z}_p) \le Z(\mathbb{G}_h)$.

Now fix any $P \in \mathrm{Pic}_h$. By Lemma 2.1(2), $E_h \otimes_{K(h)} P^{-1} \simeq \Sigma^{\epsilon(P)} E_h$ is a free rank-$1$ $E_h$-module with generator $e_P$ in degree $\epsilon(P) \in \{0, 1\}$, and $L_{K(h)}(E_h \wedge P^{-1} \wedge F) \simeq (E_h \otimes_{K(h)} P^{-1}) \wedge F \simeq (E_h \otimes_{K(h)} P^{-1}) \wedge_{E_h} (E_h \wedge F)$. Because every $\psi^g \colon E_h \to E_h$ is a ring-spectrum map, the natural $E_h$-module multiplication induces a $\mathbb{G}_h$-equivariant Künneth isomorphism
$$
(E_h^\vee)_*(P^{-1}) \otimes_{(E_h)_*} (E_h)_*(F) \;\xrightarrow{\;\sim\;}\; (E_h^\vee)_*(P^{-1} \otimes_{K(h)} L_{K(h)} F)
$$
with the diagonal left $\mathbb{G}_h$-action. For each $g \in \mathbb{G}_h$, write $g \cdot e_P = \chi_P(g) e_P$ with $\chi_P(g) \in (E_h^0)^\times$. Because every $g \in \iota(\mathbb{Z}_p^\times)$ acts trivially on $E_h^0$ by Lemma 3.1(1), the $1$-cocycle relation $\chi_P(g_1 g_2) = \chi_P(g_1) \cdot g_1(\chi_P(g_2))$ restricts on $\iota(\mathbb{Z}_p^\times)$ to an ordinary group homomorphism $\iota(\mathbb{Z}_p^\times) \to (E_h^0)^\times$. Composing with $(E_h^0)^\times \to R_F^\times$ gives a group homomorphism $\bar{\chi}_P \colon \iota(\mathbb{Z}_p^\times) \to R_F^\times$. Since $|R_F^\times|$ divides $m_F$ and $z = (g_w)^{m_F}$, we obtain $\bar{\chi}_P(z) = \bar{\chi}_P(g_w)^{m_F} = 1 \in R_F^\times$. Similarly, the left action of $\iota(\mathbb{Z}_p^\times)$ on $M_F$ defines a group homomorphism $\iota(\mathbb{Z}_p^\times) \to \mathrm{Aut}_{\mathbb{Z}}(M_F)$, which sends $z = (g_w)^{m_F}$ to $\mathrm{id}_{M_F}$.

Every element of $(E_h^\vee)_t(P^{-1} \otimes_{K(h)} L_{K(h)} F)$ is a finite sum of terms of the form $(\beta^k e_P) \otimes b$ with $b \in (E_h)_j(F)$, $j \in \{0, 1\}$, and $2k + \epsilon(P) + j = t$ ($k \in \mathbb{Z}$). Applying $z = g_{u^{-1}}$ and Lemma 3.1(2) yields
$$
z \cdot \bigl((\beta^k e_P) \otimes b\bigr) = \bigl((\Psi_{u^{-1}})_*(\beta^k) \cdot \chi_P(z) e_P\bigr) \otimes (z \cdot b) = (\beta^k e_P) \otimes \bigl(u^{-k} \chi_P(z) \cdot b\bigr).
$$
Since $u \equiv 1 \pmod{p^{r_F}}$, we have $u^{-k} \equiv 1 \pmod{p^{r_F}}$ for every $k \in \mathbb{Z}$ (positive, zero, or negative), and since $\bar{\chi}_P(z) = 1 \in R_F^\times$, multiplication by $u^{-k} \chi_P(z)$ fixes $b \in M_F$. This proves (1).

For (2), because $\Sigma^\infty \mathbb{C}P^m$ has finitely generated free $E_h$-homology concentrated in even degrees, $(E_h)_*(\Sigma^\infty \mathbb{C}P^m) \cong (E_h)_* \otimes_{E_h^0} (E_h)_0(\Sigma^\infty \mathbb{C}P^m)$, and the $E_h$-module multiplication induces a natural $\mathbb{G}_h$-equivariant Künneth isomorphism in every degree $t \in \mathbb{Z}$:
$$
(E_h)_0(\Sigma^\infty \mathbb{C}P^m) \otimes_{E_h^0} (E_h^\vee)_t(P^{-1} \otimes_{K(h)} L_{K(h)} F) \;\xrightarrow{\;\sim\;}\; (E_h^\vee)_t(P^{-1} \otimes_{K(h)} X_m),
$$
with no $\mathrm{Tor}$ or completion terms (both factors are degreewise finitely generated, and the first is free over $E_h^0$). On any generator $a \otimes c$ with $a \in (E_h)_0(\Sigma^\infty \mathbb{C}P^m)$ and $c \in (E_h^\vee)_t(P^{-1} \otimes_{K(h)} L_{K(h)} F)$, the left action of $z$ sends
$$
a \otimes c \;\longmapsto\; (\Psi_{u^{-1}} \wedge \mathrm{id}_{\Sigma^\infty \mathbb{C}P^m})_*(a) \otimes (z \cdot c) \;=\; (\mathrm{id}_{E_h} \wedge \Sigma^\infty q_u)_*(a) \otimes c,
$$
by Lemma 3.1(4) and part (1). The right-hand side is precisely the image of $a \otimes c$ under $(\mathrm{id}_{P^{-1}} \otimes_{K(h)} \varphi_u)_*$. This proves (2). $\square$

---

## 5. Continuous Cobar Identification, Bar Homotopy, and Descendability Killing

Fix $F$, an integer $N \ge 1$ satisfying the conclusions of Lemma 4.1, $u = 1 + p^N$, $z = g_{u^{-1}} \in Z(\mathbb{G}_h)$, $m \ge 1$, and any $P \in \mathrm{Pic}_h$, and abbreviate
$$
Y := P^{-1} \otimes_{K(h)} X_m \in \mathrm{Sp}_{K(h)}, \qquad \phi := \mathrm{id}_{P^{-1}} \otimes_{K(h)} \varphi_u \colon Y \longrightarrow Y.
$$
Consider the $K(h)$-local $E_h$-Adams (Amitsur) cosimplicial spectrum
$$
C^\bullet(E_h, Y) := L_{K(h)}\bigl(E_h^{\wedge(\bullet + 1)} \wedge Y\bigr),
$$
where the coface map $\partial^i \colon C^s \to C^{s+1}$ ($0 \le i \le s+1$) inserts the unit $\eta \colon S^0 \to E_h$ into slot $i$ (zero-indexed) and the codegeneracy map $s^i \colon C^{s+1} \to C^s$ ($0 \le i \le s$) multiplies adjacent copies of $E_h$ in slots $i$ and $i+1$.

**Proposition 5.1 (Continuous inhomogeneous bar identification).**
*For every $t \in \mathbb{Z}$, there is a canonical isomorphism of cosimplicial abelian groups*
$$
\pi_t\bigl(C^\bullet(E_h, Y)\bigr) \;\cong\; C^\bullet_c\bigl(\mathbb{G}_h, \, (E_h^\vee)_t(Y)\bigr),
$$
*where $C^s_c(\mathbb{G}_h, M) := \mathrm{Map}_c(\mathbb{G}_h^s, M)$ is the standard inhomogeneous continuous bar complex of $\mathbb{G}_h$ with coefficients in the finite discrete left $\mathbb{G}_h$-module $M = (E_h^\vee)_t(Y)$. Under this isomorphism, the map induced by $\phi \colon Y \to Y$ is post-composition with the central action $\lambda_z$, namely $(\lambda_z f)(g_1, \dots, g_s) = z \cdot f(g_1, \dots, g_s)$.*

*Proof.* Let $D_h := \operatorname*{colim}_{U \trianglelefteq_o \mathbb{G}_h} E_h^{dhU}$ denote the discrete commutative $\mathbb{G}_h$-$L_{K(h)} S^0$-algebra of Behrens--Davis [BD10, Section 8.1] (denoted $F_n$ there), constructed from the Devinatz--Hopkins homotopy fixed point spectra $E_h^{dhU}$ [DH04, Section 2, Theorem 1, and Sections 4--5], with $L_{K(h)} D_h \simeq E_h$. Because $D_h$ is a discrete $\mathbb{G}_h$-spectrum, it is a coalgebra over the coaugmented comonad $\Gamma_{\mathbb{G}_h} := \mathrm{Map}^c(\mathbb{G}_h, -) = \operatorname*{colim}_{U \trianglelefteq_o \mathbb{G}_h} \prod_{\mathbb{G}_h/U} (-)$ [BD10, Section 3.2], yielding a genuine cosimplicial spectrum $\Gamma_{\mathbb{G}_h}^\bullet(D_h) = \mathrm{Map}^c(\mathbb{G}_h^\bullet, D_h)$ whose $s$-th level is $\operatorname*{colim}_{U \trianglelefteq_o \mathbb{G}_h} \prod_{(\mathbb{G}_h/U)^s} D_h$. Under the left-action convention (ordering the $s$ iterations of $\Gamma_{\mathbb{G}_h}$ from innermost $g_1$ to outermost $g_s$), its comonadic cobar cofaces and codegeneracies are:
- $\partial^0$ (from the coalgebra coaction $x \mapsto (g \mapsto g \cdot x)$): $(\partial^0 f)(g_1, \dots, g_{s+1}) = g_1 \cdot f(g_2, \dots, g_{s+1})$;
- $\partial^i$ for $1 \le i \le s$ (from the comonad coproduct): $(\partial^i f)(g_1, \dots, g_{s+1}) = f(g_1, \dots, g_i g_{i+1}, \dots, g_{s+1})$;
- $\partial^{s+1}$ (from the coaugmentation by constant functions): $(\partial^{s+1} f)(g_1, \dots, g_{s+1}) = f(g_1, \dots, g_s)$;
- $s^i$ for $0 \le i \le s$ (from the counit evaluating at $1_{\mathbb{G}_h}$): $(s^i f)(g_1, \dots, g_s) = f(g_1, \dots, g_i, 1_{\mathbb{G}_h}, g_{i+1}, \dots, g_s)$.

By [BD10, Propositions 6.2.4, 6.3.1, and 8.1.2] (building on [DH04, Theorem 1 and Sections 4--5] and [Rog08, Sections 5.4, 8.1, and Definition 8.2.6]), the profinite Galois comparison yields a zigzag of levelwise $K(h)$-equivalences of cosimplicial spectra
$$
E_h^{\wedge(\bullet + 1)} \;\xleftarrow{\;\sim_{K(h)}\;}\; D_h^{\wedge(\bullet + 1)} \;\xrightarrow{\;\sim_{K(h)}\;}\; D_h^{\wedge_{L_{K(h)} S^0}(\bullet + 1)} \;\xrightarrow{\;\sim_{K(h)}\;}\; \Gamma_{\mathbb{G}_h}^\bullet(D_h),
$$
where in cosimplicial degree $s$ the Galois comparison map sends $(e_0, \dots, e_s)$ to the locally constant function $(g_1, \dots, g_s) \mapsto e_0 \cdot \psi^{g_1}(e_1) \cdot \psi^{g_1 g_2}(e_2) \cdots \psi^{g_1 \cdots g_s}(e_s)$, carrying unit insertion at slot $i$ to $\partial^i$ ($0 \le i \le s+1$) and multiplication of slots $i, i+1$ to $s^i$ ($0 \le i \le s$).

Now smash this entire cosimplicial zigzag with $P^{-1} \wedge W_m$ (where $W_m = \Sigma^\infty \mathbb{C}P^m \wedge F$ is finite of type $h$) and apply $L_{K(h)}$. Since $P^{-1} \wedge W_m \to Y = L_{K(h)}(P^{-1} \wedge W_m)$ is a $K(h)$-equivalence, the leftmost cosimplicial spectrum is $L_{K(h)}(E_h^{\wedge(\bullet + 1)} \wedge P^{-1} \wedge W_m) \simeq C^\bullet(E_h, Y)$. On the rightmost term, because every open normal subgroup $U \trianglelefteq_o \mathbb{G}_h$ has finite index (so $\prod_{(\mathbb{G}_h/U)^s}$ is a finite biproduct in $\mathrm{Sp}$) and smash product commutes with filtered colimits and finite biproducts, we have a canonical cosimplicial equivalence
$$
\Gamma_{\mathbb{G}_h}^\bullet(D_h) \wedge P^{-1} \wedge W_m \;\simeq\; \operatorname*{colim}_{U \trianglelefteq_o \mathbb{G}_h} \prod_{(\mathbb{G}_h/U)^\bullet} (D_h \wedge P^{-1} \wedge W_m) \;=\; \Gamma_{\mathbb{G}_h}^\bullet(D_h \wedge P^{-1} \wedge W_m).
$$
Each $E_h^{dhU}$ is $K(h)$-local, hence $E_h$-local. Because $L_h$ is smashing [Rav92, Theorem 7.5.6] (cf. [BD10, Lemma 6.1.4]), $\mathrm{Sp}_{E_h}$ is closed under all colimits and under smashing with any spectrum; hence $D_h = \operatorname*{colim}_U E_h^{dhU}$, $D_h \wedge P^{-1}$, and $\Gamma_{\mathbb{G}_h}^s(D_h) \wedge P^{-1} \simeq \operatorname*{colim}_U \prod_{(\mathbb{G}_h/U)^s} (D_h \wedge P^{-1})$ are all $E_h$-local. Applying **Lemma 2.1** to smash with the finite type-$h$ spectrum $W_m$ shows that both $D_h \wedge P^{-1} \wedge W_m$ and every cosimplicial level $\Gamma_{\mathbb{G}_h}^s(D_h \wedge P^{-1} \wedge W_m)$ are **already $K(h)$-local**. Therefore:
1. $L_{K(h)}(\Gamma_{\mathbb{G}_h}^\bullet(D_h) \wedge P^{-1} \wedge W_m) \simeq \Gamma_{\mathbb{G}_h}^\bullet(D_h \wedge P^{-1} \wedge W_m)$ as cosimplicial spectra, so $C^\bullet(E_h, Y) \simeq \Gamma_{\mathbb{G}_h}^\bullet(D_h \wedge P^{-1} \wedge W_m)$ in $\mathrm{Fun}(\Delta, \mathrm{Sp}_{K(h)})$.
2. Because $D_h \to L_{K(h)} D_h \simeq E_h$ is a $\mathbb{G}_h$-equivariant $K(h)$-equivalence and $D_h \wedge P^{-1} \wedge W_m$ is already $K(h)$-local, the induced map
$$
D_h \wedge P^{-1} \wedge W_m \;\xrightarrow{\;\sim\;}\; L_{K(h)}(E_h \wedge P^{-1} \wedge W_m) \;\simeq\; L_{K(h)}(E_h \wedge Y)
$$
is an equivalence of spectra compatible with the $\mathbb{G}_h$-action (on $\pi_t$, the finite module $(E_h^\vee)_t(Y)$ is discrete, and the compatible $\mathbb{G}_h/U$-actions on $E_h^{dhU} \to E_h$ identify the discrete left $\mathbb{G}_h$-module $\pi_t(D_h \wedge P^{-1} \wedge W_m)$ with $(E_h^\vee)_t(Y)$).

Taking $\pi_t$, which commutes with filtered colimits and finite products (with no inverse limit and no $\lim^1$), preserves all cofaces and codegeneracies verbatim and yields
$$
\pi_t\bigl(C^s(E_h, Y)\bigr) \;\cong\; \operatorname*{colim}_{U \trianglelefteq_o \mathbb{G}_h} \mathrm{Map}\bigl((\mathbb{G}_h/U)^s, \, (E_h^\vee)_t(Y)\bigr) \;=\; \mathrm{Map}_c\bigl(\mathbb{G}_h^s, \, (E_h^\vee)_t(Y)\bigr) \;=\; C^s_c\bigl(\mathbb{G}_h, (E_h^\vee)_t(Y)\bigr).
$$
Finally, $\phi = \mathrm{id}_{P^{-1}} \otimes_{K(h)} \varphi_u$ is induced by $\mathrm{id}_{P^{-1}} \wedge \Sigma^\infty q_u \wedge \mathrm{id}_F$ on $P^{-1} \wedge W_m$, which commutes strictly with the cosimplicial zigzag above and acts purely on the coefficient spectrum $D_h \wedge P^{-1} \wedge W_m \simeq L_{K(h)}(E_h \wedge Y)$; thus on $C^\bullet_c(\mathbb{G}_h, (E_h^\vee)_t(Y))$ it induces post-composition with $\phi_*$, which equals $\lambda_z$ by Lemma 4.1(2). $\square$

**Proposition 5.2 (Explicit continuous central-element bar homotopy).**
*Let $G$ be a profinite group, $M$ a discrete left $G$-module, and $z \in Z(G)$ a central element. For $s \ge 1$, define $\sigma^s \colon C^s_c(G, M) \to C^{s-1}_c(G, M)$ by*
$$
(\sigma^s f)(g_1, \dots, g_{s-1}) \;:=\; \sum_{j=0}^{s-1} (-1)^j \, f(g_1, \dots, g_j, z, g_{j+1}, \dots, g_{s-1}),
$$
*and set $\sigma^0 := 0$. Then $\sigma^\bullet$ maps continuous (resp. normalized) cochains to continuous (resp. normalized) cochains and satisfies*
$$
\delta^{s-1} \sigma^s + \sigma^{s+1} \delta^s \;=\; \lambda_z - \mathrm{id} \qquad \text{for all } s \ge 0,
$$
*where $\delta^s = \sum_{i=0}^{s+1} (-1)^i \partial^i$. In particular, $-\sigma^\bullet$ contracts $1 - \lambda_z$, so $1 - \phi$ induces the zero map on $E_2^{s, t}(Y) := H^s(C^\bullet_c(\mathbb{G}_h, (E_h^\vee)_t(Y))) = H^s_c(\mathbb{G}_h; (E_h^\vee)_t(Y))$ for all $s \ge 0$ and $t \in \mathbb{Z}$.*

*Proof.* If $f \in C^s_c(G, M)$ factors through $(G/U)^s$ for an open normal subgroup $U \trianglelefteq_o G$, then each summand of $\sigma^s f$ factors through $(G/U)^{s-1}$, so $\sigma^s f$ is continuous. If $f$ is normalized (vanishes whenever any argument equals $1_G$), then inserting $z$ preserves any $1_G$ among $g_1, \dots, g_{s-1}$, so $\sigma^s f$ is also normalized.

For $s = 0$ and $m \in M = C^0_c(G, M)$, we have $(\sigma^1 \delta^0 m) = (\delta^0 m)(z) = z \cdot m - m = (\lambda_z - \mathrm{id})(m)$. For $s \ge 1$ and $f \in C^s_c(G, M)$, expand $(\sigma^{s+1} \delta^s f)(g_1, \dots, g_s) = \sum_{k=0}^{s} (-1)^k (\delta^s f)(g_1, \dots, g_k, z, g_{k+1}, \dots, g_s)$:
- The $i = 0$ term for $k = 0$ is $+ z \cdot f(g_1, \dots, g_s) = (\lambda_z f)(g_1, \dots, g_s)$; the $i = 0$ terms for $1 \le k \le s$ equal $-\sum_{j=0}^{s-1} (-1)^j g_1 \cdot f(g_2, \dots, g_{j+1}, z, \dots, g_s)$, canceling the $i = 0$ term of $\delta^{s-1} \sigma^s f$.
- The $i = s+1$ term for $k = s$ is $(-1)^s (-1)^{s+1} f(g_1, \dots, g_s) = -f(g_1, \dots, g_s)$; the $i = s+1$ terms for $0 \le k \le s-1$ equal $-(-1)^s \sum_{j=0}^{s-1} (-1)^j f(g_1, \dots, g_j, z, \dots, g_{s-1})$, canceling the $i = s$ term of $\delta^{s-1} \sigma^s f$.
- Every face multiplying two adjacent entries in slots neither of which is the inserted slot $k$ occurs in $\sigma^{s+1} \delta^s f$ with the exact opposite sign to its occurrence in $\delta^{s-1} \sigma^s f$.
- The remaining faces are those multiplying the inserted copy of $z$ (at slot $k$) with an adjacent entry: from $k = 0$ ($i = 1$) we get $-f(z g_1, g_2, \dots, g_s)$; from $1 \le k \le s-1$ ($i = k$ and $i = k+1$) we get $+f(g_1, \dots, g_k z, g_{k+1}, \dots, g_s) - f(g_1, \dots, g_k, z g_{k+1}, \dots, g_s)$; and from $k = s$ ($i = s$) we get $+f(g_1, \dots, g_{s-1}, g_s z)$. Because $z \in Z(G)$, $g_k z = z g_k$ for all $1 \le k \le s$, so these terms telescope identically to $0$.

Hence $(\delta^{s-1} \sigma^s + \sigma^{s+1} \delta^s)(f) = (\lambda_z - \mathrm{id})(f)$ for all $s \ge 0$. Applying Proposition 5.1 immediately yields $(1 - \phi)_* = 0$ on $E_2^{s, t}(Y) = H^s_c(\mathbb{G}_h; (E_h^\vee)_t(Y))$ for all $s \ge 0$ and $t \in \mathbb{Z}$. $\square$

**Proposition 5.3 (Descendability filtration-shift killing and chromatic ghosts).**
*There exists a finite integer $d = d(h, p) \ge 1$ depending only on $h$ and $p$ (and independent of $F$, $m$, $u$, and $P$) such that the map*
$$
\psi_{u, m} := (1 - \varphi_u)^d \colon X_m \longrightarrow X_m
$$
*is a $\mathrm{Pic}_h$-graded ghost in $\mathrm{Sp}_{K(h)}^\omega$ and a $\mathrm{Pic}(\mathrm{Sp}_{E_h})$-graded ghost in $\mathrm{Sp}_{E_h}^\omega$.*

*Proof.* By the Hopkins--Ravenel theorem and Mathew [Mat16, Theorem 4.18 and Proposition 10.10], the commutative algebra object $E_h \in \mathrm{CAlg}(\mathrm{Sp}_{K(h)})$ admits descent in $\mathrm{Sp}_{K(h)}$. By [Mat16, Proposition 3.27], there exists an integer $d = d(h, p) \ge 1$ such that every composite of $d$ consecutive $E_h$-zero morphisms in $\mathrm{Sp}_{K(h)}$ (morphisms vanishing after applying $E_h \otimes_{K(h)} -$) is null.

Let $J := \mathrm{fib}(L_{K(h)} S^0 \to E_h)$ in $\mathrm{Sp}_{K(h)}$. For any $Y \in \mathrm{Sp}_{K(h)}$, the $E_h$-Adams tower $\{T_s(E_h, Y) := \mathrm{Tot}_s C^\bullet(E_h, Y)\}_{s \ge -1}$ (with $T_{-1} := 0$) has total fibers $I_s(Y) := \mathrm{fib}(Y \to T_{s-1}(E_h, Y))$ canonically identified with $I_s(Y) \simeq J^{\otimes_{K(h)} s} \otimes_{K(h)} Y$ (with $I_0(Y) = Y$), and transition maps $i_s \colon I_{s+1}(Y) \to I_s(Y)$ given by tensoring $J \to L_{K(h)} S^0$ with $J^{\otimes_{K(h)} s} \otimes_{K(h)} Y$ [MNN17, Proposition 2.14]. Because $E_h \otimes_{K(h)} L_{K(h)} S^0 \to E_h \otimes_{K(h)} E_h$ is split by multiplication, $E_h \otimes_{K(h)} (J \to L_{K(h)} S^0) \simeq 0$, so every $i_s$ is $E_h$-zero. By [Mat16, Proposition 3.27], the $d$-fold composite $I_d(Y) \to I_{d-1}(Y) \to \dots \to I_0(Y) = Y$ is null. Defining the decreasing Adams filtration
$$
F^s \pi_n(Y) := \mathrm{im}\bigl(\pi_n(I_s(Y)) \longrightarrow \pi_n(Y)\bigr) \qquad (s \ge 0, \, n \in \mathbb{Z}),
$$
we therefore obtain $F^0 \pi_n(Y) = \pi_n(Y)$ and **$F^d \pi_n(Y) = 0$** for all $n \in \mathbb{Z}$.

For each $s \ge 0$, the octahedral axiom applied to $Y \to T_s \to T_{s-1}$ gives a fiber sequence
$$
I_{s+1}(Y) \xrightarrow{\;i_s\;} I_s(Y) \xrightarrow{\;j_s\;} K_s(Y) \xrightarrow{\;\partial_s\;} \Sigma I_{s+1}(Y),
$$
where $K_s(Y) := \mathrm{fib}(T_s \to T_{s-1}) \simeq \Sigma^{-s} N^s C^\bullet(E_h, Y)$ is the $s$-th desuspended normalized cosimplicial layer of the Bousfield--Kan Tot-tower (cf. [Mat16, Section 4.1], [MNN17, Section 2.2]). Thus $\pi_n(K_s(Y)) \cong N^s \pi_{n+s}(C^\bullet(E_h, Y))$, the boundary $d_1 := (j_{s+1})_* \circ (\partial_s)_* \colon \pi_n(K_s(Y)) \to \pi_{n-1}(K_{s+1}(Y))$ is the normalized cobar differential in internal degree $t = n + s$, and its cohomology is
$$
H^s\bigl(\pi_{t-\bullet}(K_\bullet(Y)), \, d_1\bigr) \;\cong\; H^s\bigl(N^\bullet \pi_t(C^\bullet(E_h, Y))\bigr) \;\cong\; H^s\bigl(\pi_t(C^\bullet(E_h, Y))\bigr) \;=\; E_2^{s, t}(Y).
$$

We now establish the **finite-stage filtration-shift claim**: *if an endomorphism $f \colon Y \to Y$ induces $0$ on $E_2^{s, n+s}(Y)$, then $f_*(F^s \pi_n(Y)) \subseteq F^{s+1} \pi_n(Y)$.* Indeed, let $v \in F^s \pi_n(Y)$, and choose a lift $a \in \pi_n(I_s(Y))$ mapping to $v$ under $I_s(Y) \to Y$. Then $w := (j_s)_*(a) \in \pi_n(K_s(Y))$ satisfies $d_1(w) = (j_{s+1})_*(\partial_s)_*(j_s)_*(a) = 0$ by exactness, so $w$ represents a class $[w] \in E_2^{s, n+s}(Y)$. Because $f_*([w]) = 0$:
- If $s = 0$, then $E_2^{0, n}(Y) = \ker(d_1) \subseteq \pi_n(K_0(Y))$, so $(j_0)_*(f_*(a)) = f_*(w) = 0$, whence $f_*(v) = f_*(a) \in \ker((j_0)_*) = \mathrm{im}((i_0)_*) = F^1 \pi_n(Y)$.
- If $s \ge 1$, then $f_*(w) \in \mathrm{im}(d_1) = \mathrm{im}((j_s)_* \circ (\partial_{s-1})_*)$, so there exists $b \in \pi_{n+1}(K_{s-1}(Y))$ such that $(j_s)_*(f_*(a)) = (j_s)_*((\partial_{s-1})_*(b))$. Hence $f_*(a) - (\partial_{s-1})_*(b) \in \ker((j_s)_*) = \mathrm{im}((i_s)_*)$. Applying $(i_{s-1})_* \colon \pi_n(I_s(Y)) \to \pi_n(I_{s-1}(Y))$, exactness of $I_s \xrightarrow{i_{s-1}} I_{s-1} \xrightarrow{j_{s-1}} K_{s-1} \xrightarrow{\partial_{s-1}} \Sigma I_s$ gives $(i_{s-1})_*(\partial_{s-1})_*(b) = 0$. Therefore $f_*(a)$ and $f_*(a) - (\partial_{s-1})_*(b)$ have the same image in $\pi_n(I_{s-1}(Y))$ and hence the same image $f_*(v)$ in $\pi_n(Y)$, proving $f_*(v) \in \mathrm{im}(\pi_n(I_{s+1}(Y)) \to \pi_n(Y)) = F^{s+1} \pi_n(Y)$.

Applying this claim to $Y = P^{-1} \otimes_{K(h)} X_m$ and $f = 1 - \phi = \mathrm{id}_{P^{-1}} \otimes_{K(h)} (1 - \varphi_u)$, Proposition 5.2 implies $(1 - \phi)_*(F^s \pi_n(Y)) \subseteq F^{s+1} \pi_n(Y)$ for every $s \ge 0$ and $n \in \mathbb{Z}$. Iterating $d$ times yields
$$
\bigl((1 - \phi)^d\bigr)_*\bigl(\pi_n(Y)\bigr) \;=\; \bigl((1 - \phi)^d\bigr)_*\bigl(F^0 \pi_n(Y)\bigr) \;\subseteq\; F^d \pi_n(Y) \;=\; 0.
$$
Taking $n = 0$ and identifying $\pi_0(P^{-1} \otimes_{K(h)} X_m) \cong [P, X_m]_{K(h)}$, we conclude that $[P, \psi_{u, m}]_{K(h)} = 0$ for every $P \in \mathrm{Pic}_h$.

Finally, let $Q \in \mathrm{Pic}(\mathrm{Sp}_{E_h})$. Because $L_{K(h)} \colon \mathrm{Sp}_{E_h} \to \mathrm{Sp}_{K(h)}$ is strong symmetric monoidal, $P := L_{K(h)}(Q)$ lies in $\mathrm{Pic}_h$. Since $X_m$ is $K(h)$-local, localization adjunction identifies $[Q, \psi_{u, m}]_{E_h}$ with $[P, \psi_{u, m}]_{K(h)} = 0$. Thus $\psi_{u, m}$ is also a $\mathrm{Pic}(\mathrm{Sp}_{E_h})$-graded ghost in $\mathrm{Sp}_{E_h}^\omega$. $\square$

**Corollary 5.4 (Effective large-prime and height-$1$ exponents).**
1. *Suppose $p \nmid h$ and $(p - 1) \nmid h$ (in particular, whenever $p > h + 1$). Then $F^{h^2 + 1} \pi_*(Y) = 0$ for every $Y = P^{-1} \otimes_{K(h)} X_m$, so the explicit exponent $d_{\mathrm{eff}} = h^2 + 1$ suffices to make $(1 - \varphi_u)^{h^2 + 1}$ a $\mathrm{Pic}_h$-graded ghost.*
2. *When $h = 1$ and $p$ is odd, for any $r \ge 1$, taking $F = M(p^r)$, $u = 1 + p^r$ (so $N = r \ge 1$), and $d_{\mathrm{eff}} = 2$ already satisfies the conclusions of Lemma 4.1 and makes $\psi_{u, m} = (1 - \varphi_u)^2$ a $\mathrm{Pic}_1$-graded ghost on $X_m = L_{K(1)}(\Sigma^\infty \mathbb{C}P^m \wedge M(p^r))$.*

*Proof.* For (1), the Morava stabilizer group $\mathbb{S}_h \cong \mathcal{O}_{D_{1/h}}^\times$ is the unit group of the maximal order in the central division algebra $D_{1/h}$ of dimension $h^2$ over $\mathbb{Q}_p$. An element of order $p$ in $\mathbb{S}_h$ generates $\mathbb{Q}_p(\zeta_p)$ of degree $p - 1$ over $\mathbb{Q}_p$, which embeds in $D_{1/h}$ if and only if $(p - 1) \mid h$. Since $[\mathbb{G}_h : \mathbb{S}_h] = |\mathrm{Gal}(\mathbb{F}_{p^h}/\mathbb{F}_p)| = h$, assuming both $(p - 1) \nmid h$ and $p \nmid h$ ensures that the compact $p$-adic analytic group $\mathbb{G}_h$ of analytic dimension $h^2$ has no $p$-torsion. By Lazard [Laz65, V.2.5.8], a sufficiently small uniform open pro-$p$ subgroup $U \le \mathbb{G}_h$ satisfies $\mathrm{cd}_p(U) = h^2$; because $\mathbb{G}_h$ is $p$-torsion-free, Serre's theorem [Ser65, Corollaire (1)] upgrades this to $\mathrm{cd}_p(\mathbb{G}_h) = \mathrm{cd}_p(U) = h^2$. Hence $E_2^{s, t}(Y) = H^s_c(\mathbb{G}_h; (E_h^\vee)_t(Y)) = 0$ for all $s > h^2$ (since $(E_h^\vee)_t(Y)$ is a finite $p$-group). Applying the filtration-shift claim in Proposition 5.3 to $f = \mathrm{id}_Y$ for $s > h^2$ yields $F^s \pi_n(Y) = F^{s+1} \pi_n(Y)$ for all $s \ge h^2 + 1$. Since $F^d \pi_n(Y) = 0$ for the finite descendability exponent $d = d(h, p)$, descending induction (or monotonicity if $d \le h^2 + 1$) forces $F^{h^2 + 1} \pi_n(Y) = 0$, so $(1 - \phi)^{h^2 + 1}$ induces $0$ on $\pi_*(Y)$. (Note that $h^2 + 1$ is an effective ghost exponent for $1 - \varphi_u$, not claimed as an upper bound on the general descendability index of $E_h$.)

For (2), at $h = 1$ and odd $p$, we have $p \nmid 1$ and $(p-1) \nmid 1$ so $d_{\mathrm{eff}} = 1^2 + 1 = 2$ by (1) (equivalently, directly from the fiber sequence $L_{K(1)} S^0 \to KU_p^\wedge \xrightarrow{\psi^g - 1} KU_p^\wedge$ for a topological generator $g \in \mathbb{Z}_p^\times$). Moreover, for $F = M(p^r)$, $M_F = (KU_p^\wedge)_0(M(p^r)) \cong \mathbb{Z}/p^r\mathbb{Z}$ with trivial $\mathbb{Z}_p^\times$-action, $R_F^\times = (\mathbb{Z}/p^r\mathbb{Z})^\times \cong \mathbb{Z}/(p-1) \times \mathbb{Z}/p^{r-1}$, and because $p$ is odd, $\log_p \colon 1 + p\mathbb{Z}_p \xrightarrow{\sim} p\mathbb{Z}_p$ gives $(1 + p\mathbb{Z}_p)^{(p-1)p^{r-1}} = 1 + p^r \mathbb{Z}_p$. Thus $u = 1 + p^r$ ($N = r \ge 1$) already satisfies $u^{-1} \in (1 + p\mathbb{Z}_p)^{|R_F^\times|}$ and $u^{-k} \equiv 1 \pmod{p^r}$ for all $k \in \mathbb{Z}$, so the conclusions of Lemma 4.1 hold with $N = r$. $\square$

---

## 6. Nonvanishing of Arbitrary Powers and Proof of Theorem A

**Proposition 6.1 (Detection of arbitrary powers and $p$-power additive orders).**
*Fix any prime $p$, height $h \ge 1$, and integers $r, k \ge 1$. Choose a generalized Moore spectrum $M_I$ of type $h$ with $BP_*(M_I) \cong BP_*/(p^{i_0}, v_1^{i_1}, \dots, v_{h-1}^{i_{h-1}})$ and $i_0 \ge r$. Let $N \ge 1$ be any integer satisfying both the conclusions of Lemma 4.1 for $F = M_I$ and $N \ge 2$ when $p = 2$ (for instance, $N \ge \max(i_0, e_{M_I} + 2, 2)$ for general $(h, p)$, or $N = r \ge 1$ when $h = 1$, $p$ is odd, and $M_I = M(p^r)$ by Corollary 5.4(2)). Set $u := 1 + p^N$, let $d \ge 1$ be any ghost exponent for $1 - \varphi_u$ (e.g., $d = d(h, p)$ from Proposition 5.3, or $d = d_{\mathrm{eff}}$ from Corollary 5.4), pick an integer $a \ge 0$ with $p^a \ge d k$, and set*
$$
m := p^{h(N + a)}.
$$
*Then on $X_m = L_{K(h)}(\Sigma^\infty \mathbb{C}P^m \wedge M_I)$, the ghost $\psi_{u, m} := (1 - \varphi_u)^d$ satisfies*
$$
p^{r-1} \cdot \psi_{u, m}^j \;\neq\; 0 \quad \text{in } [X_m, X_m]_{K(h)} = [X_m, X_m]_{E_h} \qquad \text{for every } 1 \le j \le k.
$$

*Proof.* Realizable multi-indices $I = (i_0, i_1, \dots, i_{h-1})$ for generalized Moore spectra $M_I$ of type $h$ are cofinal [HS98, Theorem 9], [HS99, Section 4 and Corollary 4.14] (moreover, this cofinality transfers from any standard generator convention $v_j^{\mathrm{std}}$ of [HS99, Section 4] to any fixed choice of polynomial generators $v_1, \dots, v_{h-1} \in BP_*$ generating the invariant prime ideals $I_k$: modulo a fixed power ideal $(p^{i_0}, v_1^{i_1}, \dots, v_{j-1}^{i_{j-1}})$, the lower ideal $I_j$ is nilpotent, so raising $v_j \equiv c_j v_j^{\mathrm{std}} \pmod{I_j}$ ($c_j \in \mathbb{Z}_{(p)}^\times$) to a sufficiently large $p$-power eliminates the nilpotent difference and generates the same power ideal). Thus we may choose $M_I$ with $i_0 \ge r$ (at $h = 1$, $M(p^r)$ itself has $i_0 = r$). By Landweber exactness of $E_h$ over $BP$ and Section 2.1 (with $w_j := \beta^{-(p^j - 1)} \Phi(v_j)$, so $E_h^0 = W(\mathbb{F}_{p^h})[[w_1, \dots, w_{h-1}]]$ and $w_j = u_j$ for Araki generators),
$$
(E_h)_0(M_I) \;\cong\; B \;:=\; E_h^0 / (p^{i_0}, w_1^{i_1}, \dots, w_{h-1}^{i_{h-1}}).
$$
Write $A := E_h^0 / (w_1^{i_1}, \dots, w_{h-1}^{i_{h-1}})$, so $B = A / p^{i_0} A$. Because $(p, w_1, \dots, w_{h-1})$ is a regular system of parameters in the regular local ring $E_h^0$, the sequence $(w_1^{i_1}, \dots, w_{h-1}^{i_{h-1}}, p)$ is also regular, so $p$ is a nonzerodivisor on $A$. Consequently, multiplication by $p^{i_0 - 1}$ induces an injective homomorphism of $A$-modules
$$
\mu_{p^{i_0 - 1}} \colon A / p A \;\hookrightarrow\; A / p^{i_0} A = B.
$$
By Lemma 2.1(1), $X_m \simeq L_h(W_m)$, so $W_m \to X_m$ is an $E_h$-equivalence; therefore $(E_h)_0(X_m) \cong (E_h)_0(\Sigma^\infty \mathbb{C}P^m \wedge M_I) \cong (E_h)_0(\Sigma^\infty \mathbb{C}P^m) \otimes_{E_h^0} B$ is a free $B$-module of rank $m$. Dualizing over $B$ via the perfect Kronecker pairing of Lemma 3.1(4) gives a canonical $B$-module isomorphism
$$
\mathrm{Hom}_B\bigl((E_h)_0(X_m), \, B\bigr) \;\cong\; \widetilde{E}_h^0(\mathbb{C}P^m) \otimes_{E_h^0} B \;\cong\; B\{x, x^2, \dots, x^m\},
$$
under which the transpose of $(\varphi_u)_* = (\mathrm{id}_{E_h} \wedge \Sigma^\infty q_u \wedge \mathrm{id}_{M_I})_*$ on $\mathrm{Hom}_B((E_h)_0(X_m), B)$ is $q_u^* \otimes \mathrm{id}_B$.

Now evaluate $p^{i_0 - 1} \cdot (1 - q_u^* \otimes \mathrm{id}_B)^{p^a}(x)$ in $B\{x, \dots, x^m\}$. Because $\mu_{p^{i_0 - 1}}$ embeds $(A/pA)\{x, \dots, x^m\}$ into $B\{x, \dots, x^m\}$, it suffices to show that $(1 - q_u^*)^{p^a}(x)$ is nonzero modulo $p$ — and hence it suffices to show it is nonzero in the further quotient $(A/\mathfrak{m})\{x, \dots, x^m\} = x \mathbb{F}_{p^h}[x]/(x^{m+1})$ (where $F_{\mathrm{univ}}$ reduces to $\Gamma_h$).

Working in the characteristic-$p$ module $x \mathbb{F}_{p^h}[x]/(x^{m+1})$:
1. Because $1$ and $q_u^*$ commute as endomorphisms of a characteristic-$p$ abelian group, the binomial expansion in characteristic $p$ gives $(1 - q_u^*)^{p^a}(x) = x - (q_u^*)^{p^a}(x) = x - [u^{p^a}]_{\Gamma_h}(x)$.
2. Because $u = 1 + p^N$ with $N \ge 1$ for odd $p$, and $N \ge 2$ for $p = 2$ (so $4 \mid (u - 1)$ and $v_2(u + 1) = 1$), the Lifting the Exponent lemma gives $v_p(u^{p^a} - 1) = N + a$ for every prime $p$ and every $a \ge 0$ (including $a = 0$ and $p = 2$). Write $u^{p^a} = 1 + c \, p^{N + a}$ with $c \in \mathbb{Z}_{>0}$ and $p \nmid c$.
3. Because $[p]_{\Gamma_h}(x) = x^{p^h}$, induction gives $[p^{N+a}]_{\Gamma_h}(x) = x^{p^{h(N+a)}} = x^m$. Hence
$$
[u^{p^a}]_{\Gamma_h}(x) \;=\; \Gamma_h\bigl(x, \, [c]_{\Gamma_h}(x^m)\bigr) \;=\; x + c \, x^m + O(x^{m+1}),
$$
since $[c]_{\Gamma_h}(y) = c y + O(y^2)$ and every mixed term $\gamma_{ij} x^i y^j$ ($i, j \ge 1$) has $x$-degree $\ge i + j m \ge m + 1$.
4. Therefore, in $x \mathbb{F}_{p^h}[x]/(x^{m+1})$,
$$
(1 - q_u^*)^{p^a}(x) \;=\; x - (x + c \, x^m) \;=\; -c \, x^m \;\neq\; 0,
$$
because $c \not\equiv 0 \pmod{p}$.

Pulling back along $A/pA \twoheadrightarrow \mathbb{F}_{p^h}$ and applying the injection $\mu_{p^{i_0 - 1}} \colon A/pA \hookrightarrow B$, we obtain
$$
p^{i_0 - 1} \cdot (1 - q_u^* \otimes \mathrm{id}_B)^{p^a}(x) \;\neq\; 0 \quad \text{in } B\{x, \dots, x^m\} \cong \mathrm{Hom}_B\bigl((E_h)_0(X_m), \, B\bigr).
$$
Hence the dualized endomorphism $p^{i_0 - 1} \cdot (1 - (\varphi_u)_*)^{p^a}$ is nonzero on $(E_h)_0(X_m)$, so $p^{i_0 - 1} \cdot (1 - \varphi_u)^{p^a} \neq 0$ in $[X_m, X_m]_{K(h)}$. Finally, writing $T := 1 - \varphi_u$ and $\psi_{u, m} = T^d$, for every $1 \le j \le k$ we have $p^a \ge d k \ge d j$ and $i_0 \ge r$, giving the factorization
$$
p^{i_0 - 1} T^{p^a} \;=\; T^{p^a - d j} \cdot p^{i_0 - r} \cdot \bigl(p^{r-1} \psi_{u, m}^j\bigr)
$$
in the endomorphism ring $[X_m, X_m]_{K(h)} = [X_m, X_m]_{E_h}$. Nonvanishing of the left-hand side forces $p^{r-1} \psi_{u, m}^j \neq 0$ for every $1 \le j \le k$. $\square$

*Proof of Theorem A.* Combine Lemma 2.1, Proposition 5.3, Corollary 5.4, and Proposition 6.1. Because $X_m \in \mathrm{Sp}_{K(h)}^\omega \subseteq \mathrm{Sp}_{E_h}^\omega$ and the full inclusion preserves Hom-groups, $\psi_{u, m}^j \in \mathcal{I}^j$ satisfies $p^{r-1} \psi_{u, m}^j \neq 0$ for each of the four ideals $\mathcal{I} \in \{\mathcal{I}(\mathrm{Sp}_{K(h)}^\omega), \mathcal{I}_{\mathrm{Pic}_h}(\mathrm{Sp}_{K(h)}^\omega), \mathcal{I}(\mathrm{Sp}_{E_h}^\omega), \mathcal{I}_{\mathrm{Pic}(\mathrm{Sp}_{E_h})}(\mathrm{Sp}_{E_h}^\omega)\}$. Since $r$ and $k$ are arbitrary, $p^{r-1} \mathcal{I}^k \neq 0$ for all $r, k \ge 1$ and all four composition indices are $\infty$. In the explicit height-$1$ odd-prime case (Corollary 5.4(2)), $[M(p^r), M(p^r)] \cong \mathbb{Z}/p^r\mathbb{Z}$ (since $\pi_1(S^0)_{(p)} = 0$ for odd $p$), so $p^r \cdot \mathrm{id}_{M(p^r)} = 0$ and hence $p^r \cdot \psi_{u, m}^j = 0$, while $p^{r-1} \cdot \psi_{u, m}^j \neq 0$ by Proposition 6.1 (with $N = r \ge 1$), giving the same exact additive order $p^r$ for all $1 \le j \le k$. (Note that for any *fixed* compact $X_m$, $\psi_{u, m}$ is nilpotent in $[X_m, X_m]_{E_h}$ because $X_m$ lies in the thick subcategory of $L_h S^0$; it is the category-wide composition index as $m$ varies that is infinite.) $\square$

*Remark 6.2 (Arbitrary finite type-$h$ $F$ for $r = 1$).* For $r = 1$, Proposition 6.1 works equally well with *any* finite type-$h$ spectrum $F$: since $F$ has type $h$, $K(h)_*(F) \neq 0$, so $(E_h)_j(F) \neq 0$ for some $j \in \{0, 1\}$. Being a finite (hence finitely generated) $E_h^0$-module, Nakayama's lemma gives $(E_h)_j(F) / \mathfrak{m}(E_h)_j(F) \neq 0$. Tensoring the nonzero $\mathbb{F}_{p^h}$-linear operator $(1 - (\varphi_u)_*)^{p^a} \bmod \mathfrak{m}$ on $(E_h)_0(\Sigma^\infty \mathbb{C}P^m) / \mathfrak{m}$ with this nonzero $\mathbb{F}_{p^h}$-vector space shows $(1 - \varphi_u)^{p^a} \neq 0$.

---

## 7. Proofs of Theorems B and C

### 7.1. Proof of Theorem B (Non-Classification and Non-Fullness)

Let $\mathcal{P}_h \subseteq \mathrm{Ho}(\mathrm{Sp}_{K(h)})$ be the full additive subcategory of the homotopy category spanned by a set of representatives $\{P_\alpha\}_{\alpha \in \mathrm{Pic}_h}$ for $\mathrm{Pic}_h$ (with $P_{n[S^1]} = \Sigma^n L_{K(h)} S^0$ for $n \in \mathbb{Z}$), and consider the exact homological functor $H_{\mathcal{P}_h} \colon \mathrm{Ho}(\mathrm{Sp}_{K(h)}) \to \mathrm{Mod}\text{-}\mathcal{P}_h$ sending $Z \mapsto [-, Z]_{K(h)}|_{\mathcal{P}_h}$ into the abelian category of additive functors $\mathcal{P}_h^{\mathrm{op}} \to \mathrm{Ab}$. Notice that this formulation requires no coherence choices on $\mathrm{Pic}_h$; moreover, whenever one fixes coherent equivalences $\mu_{\alpha, \beta} \colon P_{\alpha + \beta} \xrightarrow{\sim} P_\alpha \otimes_{K(h)} P_\beta$ as in Dugger [Dug14, Section 1.21, Lemma 7.9, and Proposition 7.11] (applied to the discrete abelian group $\mathrm{Pic}_h$), a class $f \in [P_\alpha, L_{K(h)} S^0]_{K(h)}$ acts on $g \in [P_\beta, Z]_{K(h)}$ by precomposition with the morphism $P_{\alpha+\beta} \xrightarrow{\sim} P_\alpha \otimes_{K(h)} P_\beta \xrightarrow{f \otimes \mathrm{id}} L_{K(h)} S^0 \otimes_{K(h)} P_\beta \simeq P_\beta$ in $\mathcal{P}_h$. Thus the resulting associative $\mathrm{Pic}_h$-graded module $\pi^\star_{\mathrm{Pic}_h}(Z) = \bigoplus_{\alpha \in \mathrm{Pic}_h} [P_\alpha, Z]_{K(h)}$ over $R^\star = \pi^\star_{\mathrm{Pic}_h}(L_{K(h)} S^0)$ is obtained from $H_{\mathcal{P}_h}(Z)$ by restricting along the canonical ring-module functor $\mathrm{Mod}\text{-}\mathcal{P}_h \to \mathrm{Mod}^{\mathrm{Pic}_h}_{R^\star}$, so any isomorphism in $\mathrm{Mod}\text{-}\mathcal{P}_h$ induces an isomorphism in $\mathrm{Mod}^{\mathrm{Pic}_h}_{R^\star}$ (and likewise over $\pi_*(L_{K(h)} S^0)$ and $\pi_*(L_h S^0)$). Similarly, letting $\mathcal{P}_{E_h} \subseteq \mathrm{Ho}(\mathrm{Sp}_{E_h})$ be spanned by a set of representatives for $\mathrm{Pic}(\mathrm{Sp}_{E_h})$, the strong symmetric monoidal localization $L_{K(h)} \colon \mathrm{Sp}_{E_h} \to \mathrm{Sp}_{K(h)}$ induces an additive functor $\mathcal{P}_{E_h} \to \mathcal{P}_h$ (up to choosing equivalences $L_{K(h)} Q_\gamma \simeq P_{\bar{\gamma}}$), and localization adjunction $[Q, Z]_{E_h} \cong [L_{K(h)} Q, Z]_{K(h)}$ for $Z \in \mathrm{Sp}_{K(h)}$ restricts any isomorphism $H_{\mathcal{P}_h}(A) \cong H_{\mathcal{P}_h}(B)$ to $H_{\mathcal{P}_{E_h}}(A) \cong H_{\mathcal{P}_{E_h}}(B)$ in $\mathrm{Mod}\text{-}\mathcal{P}_{E_h}$, and hence to $\pi^\star_{\mathrm{Pic}(\mathrm{Sp}_{E_h})}(A) \cong \pi^\star_{\mathrm{Pic}(\mathrm{Sp}_{E_h})}(B)$ as $\mathrm{Pic}(\mathrm{Sp}_{E_h})$-graded $\pi^\star_{\mathrm{Pic}(\mathrm{Sp}_{E_h})}(L_h S^0)$-modules for any coherent Dugger choice of representatives of $\mathrm{Pic}(\mathrm{Sp}_{E_h})$.

Apply Theorem A with $r = 1$ and $k = 2$ to obtain $X = X_m \in \mathrm{Sp}_{K(h)}^\omega \subseteq \mathrm{Sp}_{E_h}^\omega$ and a $\mathrm{Pic}_h$-graded ghost $\psi \colon X \to X$ with $\psi^2 \neq 0$. Set
$$
C := \mathrm{cofib}(\psi), \qquad A := \mathrm{cofib}(\psi^2), \qquad B := X \vee \Sigma X,
$$
all belonging to $\mathrm{Sp}_{K(h)}^\omega \subseteq \mathrm{Sp}_{E_h}^\omega$. We use only the opening splitting argument of Pirashvili--Redondo [PR08, Proof of Theorem 1] (cf. [MX26, Lemma 6.1]), which uses nothing beyond exactness of $H_{\mathcal{P}_h}$ and $H_{\mathcal{P}_h}(\psi) = 0$: by the triangulated-category morphism axiom, the commutative square with top arrow $\psi$, bottom arrow $\psi^2$, left vertical $\mathrm{id}_X$, and right vertical $\psi$ extends to a morphism of exact triangles
$$
(X \xrightarrow{\;\psi\;} X \xrightarrow{\;j\;} C \xrightarrow{\;q\;} \Sigma X) \;\longrightarrow\; (X \xrightarrow{\;\psi^2\;} X \xrightarrow{\;i\;} A \xrightarrow{\;\delta\;} \Sigma X)
$$
with vertical maps $(\mathrm{id}_X, \psi, c, \mathrm{id}_{\Sigma X})$. Because $\mathrm{Pic}_h$ is closed under suspension $\Sigma^{\pm 1}$, $H_{\mathcal{P}_h}(\psi) = 0$ also implies $H_{\mathcal{P}_h}(\Sigma^{\pm 1} \psi) = 0$ (and $H_{\mathcal{P}_h}(\Sigma^{\pm 1} \psi^2) = 0$), so applying $H_{\mathcal{P}_h}$ produces a commutative diagram of short exact sequences in the abelian category $\mathrm{Mod}\text{-}\mathcal{P}_h$:
$$
\begin{aligned}
0 \longrightarrow &H_{\mathcal{P}_h}(X) \xrightarrow{\;j_*\;} H_{\mathcal{P}_h}(C) \xrightarrow{\;q_*\;} H_{\mathcal{P}_h}(\Sigma X) \longrightarrow 0, \\
0 \longrightarrow &H_{\mathcal{P}_h}(X) \xrightarrow{\;i_*\;} H_{\mathcal{P}_h}(A) \xrightarrow{\;\delta_*\;} H_{\mathcal{P}_h}(\Sigma X) \longrightarrow 0,
\end{aligned}
$$
with vertical maps $(0, c_*, \mathrm{id})$. Since $c_* \circ j_* = i_* \circ 0 = 0$, the morphism $c_*$ vanishes on $\mathrm{im}(j_*) = \ker(q_*)$ and therefore factors uniquely through a morphism $s \colon H_{\mathcal{P}_h}(\Sigma X) \to H_{\mathcal{P}_h}(A)$ in $\mathrm{Mod}\text{-}\mathcal{P}_h$ satisfying $s \circ q_* = c_*$. Because $\delta_* \circ s \circ q_* = \delta_* \circ c_* = q_*$ and $q_*$ is an epimorphism, we obtain $\delta_* \circ s = \mathrm{id}$, splitting the lower short exact sequence in $\mathrm{Mod}\text{-}\mathcal{P}_h$. Hence
$$
H_{\mathcal{P}_h}(A) \;\cong\; H_{\mathcal{P}_h}(X) \oplus H_{\mathcal{P}_h}(\Sigma X) \;=\; H_{\mathcal{P}_h}(B) \qquad \text{in } \mathrm{Mod}\text{-}\mathcal{P}_h.
$$

To prove $A \not\simeq B$, note that $X = X_m$ is compact in $\mathrm{Sp}_{K(h)}$, so $[X, X]_{K(h)}$ and $[X, \Sigma X]_{K(h)}$ are **finite** abelian groups [HS99, Corollaries 8.12 and 11.7] (explicitly, $[X, \Sigma^\epsilon X]_{K(h)} \cong \pi_{-\epsilon}(L_{K(h)}(DW_m \wedge W_m))$, and because $\mathbb{G}_h$ is a $p$-adic analytic group and $(E_h)_t(DW_m \wedge W_m)$ is finite, each $E_2^{s, t} = H^s_c(\mathbb{G}_h; (E_h)_t(DW_m \wedge W_m))$ is finite, so $F^d = 0$ forces $|\pi_{-\epsilon}| \le \prod_{s < d} |E_2^{s, s-\epsilon}| < \infty$). Applying $[X, -]_{K(h)}$ to the cofiber sequence $X \xrightarrow{\psi^2} X \xrightarrow{i} A \xrightarrow{\delta} \Sigma X$ gives the exact sequence
$$
[X, X]_{K(h)} \xrightarrow{\;(\psi^2)_*\;} [X, X]_{K(h)} \xrightarrow{\;i_*\;} [X, A]_{K(h)} \xrightarrow{\;\delta_*\;} [X, \Sigma X]_{K(h)}.
$$
Because $(\psi^2)_*(\mathrm{id}_X) = \psi^2 \neq 0$, the image of $(\psi^2)_*$ has cardinality at least $2$, so $|\mathrm{coker}((\psi^2)_*)| < |[X, X]_{K(h)}|$. Exactness yields
$$
\bigl|[X, A]_{K(h)}\bigr| \;\le\; \bigl|\mathrm{coker}((\psi^2)_*)\bigr| \cdot \bigl|[X, \Sigma X]_{K(h)}\bigr| \;<\; \bigl|[X, X]_{K(h)}\bigr| \cdot \bigl|[X, \Sigma X]_{K(h)}\bigr| \;=\; \bigl|[X, B]_{K(h)}\bigr|.
$$
Therefore $A \not\simeq B$ in $\mathrm{Sp}_{K(h)}$ (and hence in $\mathrm{Sp}_{E_h}$ and $\mathrm{Sp}$, since both localizations are full subcategories).

Finally, both $H_{\mathcal{P}_h}$ (hence $\pi^\star_{\mathrm{Pic}_h}$) and $\pi_*$ detect equivalences: because $\mathrm{Sp}_{K(h)} \subseteq \mathrm{Sp}_{E_h} \subseteq \mathrm{Sp}$ are full subcategories and $\{\Sigma^n L_{K(h)} S^0 : n \in \mathbb{Z}\} \subseteq \mathcal{P}_h$ satisfies $[\Sigma^n L_{K(h)} S^0, Z]_{K(h)} \cong \pi_n(Z)$, a morphism $f$ in $\mathrm{Sp}_{K(h)}$ or $\mathrm{Sp}_{E_h}$ is an equivalence if and only if $\pi_*(f)$ is an isomorphism. If $H_{\mathcal{P}_h}$ or $\pi^\star_{\mathrm{Pic}_h}$ on $\mathrm{Sp}_{K(h)}^\omega$ (or $\pi_*$ on $\mathrm{Sp}_{E_h}^\omega$) were full, the module isomorphism between $A$ and $B$ would lift to a morphism $A \to B$ inducing an isomorphism on $\pi_*$, hence an equivalence $A \simeq B$, contradicting $A \not\simeq B$. $\square$

### 7.2. Proof of Theorem C (Infinite Ghost and Global Dimensions of $L_h S^0$ and $L_{K(h)} S^0$)

Let $R$ be either of the commutative $S$-algebras ($E_\infty$-ring spectra) $L_h S^0$ or $L_{K(h)} S^0$, and let $\mathcal{D}(R) := \mathrm{Ho}(\mathrm{Mod}_R(\mathrm{Sp}))$ be the derived category of $R$-modules in $\mathrm{Sp}$ (in which $R$ itself is a compact generator, with $\mathcal{D}(R)^\omega = \mathrm{Perf}(R) = \mathrm{Thick}_{\mathcal{D}(R)}(R)$).

We claim that the forgetful functor $U \colon \mathrm{Perf}(R) \to \mathrm{Sp}$ lands in $\mathrm{Sp}_{E_h}$ (when $R = L_h S^0$) or in $\mathrm{Sp}_{K(h)}$ (when $R = L_{K(h)} S^0$) and is **fully faithful** in both cases:
- When $R = L_h S^0$, the Hopkins--Ravenel smashing theorem [Rav92, Theorem 7.5.6] implies $R \wedge R \simeq R$, so the entire forgetful functor $\mathrm{Mod}_R(\mathrm{Sp}) \to \mathrm{Sp}_{E_h}$ is an equivalence.
- When $R = L_{K(h)} S^0$, every $B \in \mathrm{Perf}(R) = \mathrm{Thick}_{\mathcal{D}(R)}(R)$ has $K(h)$-local underlying spectrum $U(B)$ because $U(R) = L_{K(h)} S^0$ is $K(h)$-local and $\mathrm{Sp}_{K(h)}$ is closed under suspensions, cofibers, and retracts. Fix any $B \in \mathrm{Perf}(R)$. For $A = R$, the free-forgetful adjunction and $K(h)$-localization adjunction (using $K(h)$-locality of $U(B)$) identify the forgetful map as an isomorphism
$$
[R, \, \Sigma^n B]_{\mathcal{D}(R)} \;\cong\; [\Sigma^{-n} S^0, \, U(B)]_{\mathrm{Sp}} \;\cong\; [L_{K(h)} S^0, \, \Sigma^n U(B)]_{\mathrm{Sp}} \;=\; [U(R), \, \Sigma^n U(B)]_{\mathrm{Sp}}
$$
for all $n \in \mathbb{Z}$. Since the class of $A \in \mathcal{D}(R)$ for which $[A, \Sigma^n B]_{\mathcal{D}(R)} \xrightarrow{\sim} [U(A), \Sigma^n U(B)]_{\mathrm{Sp}}$ for all $n \in \mathbb{Z}$ is thick and contains $R$, it contains all of $\mathrm{Perf}(R)$. Because $\mathrm{Sp}_{K(h)} \subseteq \mathrm{Sp}$ is full, $U \colon \mathrm{Perf}(L_{K(h)} S^0) \to \mathrm{Sp}_{K(h)}$ is fully faithful.

Now fix any integer $k \ge 1$, and let $X_m = L_{K(h)}(W_m)$ and $\psi_{u, m} \colon X_m \to X_m$ be as in Theorem A (with $r = 1$), where $W_m = \Sigma^\infty \mathbb{C}P^m \wedge M_I$ is finite of type $h$. In $\mathrm{Mod}_R(\mathrm{Sp})$, define the compact (perfect) $R$-module
$$
\widetilde{X}_m \;:=\; R \wedge W_m \;\in\; \mathrm{Perf}(R) = \mathcal{D}(R)^\omega.
$$
By Lemma 2.1(1), for both $R = L_h S^0$ and $R = L_{K(h)} S^0$, we have $U(\widetilde{X}_m) = R \wedge W_m \simeq L_{K(h)}(W_m) = X_m$. Setting $\widetilde{\psi}_{u, m} := (1 - (\mathrm{id}_R \wedge \Sigma^\infty q_u \wedge \mathrm{id}_{M_I}))^d \colon \widetilde{X}_m \to \widetilde{X}_m$ in $\mathrm{Perf}(R)$, we have $U(\widetilde{\psi}_{u, m}) \simeq \psi_{u, m}$ (indeed, by full faithfulness of $U$ above, $[\widetilde{X}_m, \widetilde{X}_m]_{\mathcal{D}(R)} \cong [X_m, X_m]_{K(h)}$ canonically, though the free-forgetful adjunction and functoriality of $U$ already yield both properties below):
- $[\Sigma^n R, \widetilde{\psi}_{u, m}]_{\mathcal{D}(R)} \cong [\Sigma^n S^0, U(\widetilde{\psi}_{u, m})]_{\mathrm{Sp}} = \pi_n(\psi_{u, m}) = 0$ for all $n \in \mathbb{Z}$, so $\widetilde{\psi}_{u, m}$ is a ghost in $\mathcal{D}(R)$;
- $U(\widetilde{\psi}_{u, m}^k) \simeq \psi_{u, m}^k \neq 0$, hence $\widetilde{\psi}_{u, m}^k \neq 0$ in $[\widetilde{X}_m, \widetilde{X}_m]_{\mathcal{D}(R)}$.

Applying Christensen's projective-class bounds [Chr98, Theorem 3.5 and Proposition 4.7] (for projective dimension) and Hovey--Lockridge's ghost and weak dimension theory [HL11, Propositions 1.1, 2.1, Theorem 2.6, Corollary 2.7], [HL13, Propositions 1.4, 1.5, and Theorem 1.7] to the commutative $S$-algebra $R$ and the compact object $\widetilde{X}_m \in \mathcal{D}(R)^\omega$:
1. Because $\widetilde{\psi}_{u, m}^k$ is a nonzero composite of $k$ ghosts with domain and codomain $\widetilde{X}_m$, [Chr98, Proposition 4.7], [HL11, Proposition 1.1], and [HL13, Proposition 1.4] give $\operatorname{pdim}_R(\widetilde{X}_m) \ge k$ and $\operatorname{idim}_R(\widetilde{X}_m) \ge k$.
2. Because $\widetilde{X}_m$ is compact in $\mathcal{D}(R)$, the nonzero morphism $\widetilde{\psi}_{u, m}^k$ out of $\widetilde{X}_m$ cannot be phantom, so [HL11, Definition 2.5 and Corollary 2.7] give $\operatorname{fdim}_R(\widetilde{X}_m) = \operatorname{cfdim}_R(\widetilde{X}_m) = \operatorname{pdim}_R(\widetilde{X}_m) \ge k$.
3. By the spectral-to-algebraic dimension inequalities of [HL11, Propositions 1.1 and 2.1] and [HL13, Proposition 1.5] (where dimensions on the right are taken in the category of $\mathbb{Z}$-graded $\pi_* R$-modules),
$$
\operatorname{pdim}_R(\widetilde{X}_m) \le \operatorname{pd}_{\pi_* R}^{\mathrm{gr}}(\pi_* X_m), \qquad \operatorname{idim}_R(\widetilde{X}_m) \le \operatorname{id}_{\pi_* R}^{\mathrm{gr}}(\pi_* X_m), \qquad \operatorname{fdim}_R(\widetilde{X}_m) = \operatorname{cfdim}_R(\widetilde{X}_m) \le \operatorname{fd}_{\pi_* R}^{\mathrm{gr}}(\pi_* X_m).
$$
4. By [HL11, Corollary 2.7] and [HL13, Theorem 1.7], $\mathrm{ghdim}(R) = \sup_{\widetilde{X} \in \mathcal{D}(R)^\omega} \operatorname{pdim}_R(\widetilde{X}) \le \min\{\mathrm{gldim}(R), \mathrm{w.gl.dim}_{\mathrm{gr}}(\pi_* R)\} \le \mathrm{gl.dim}_{\mathrm{gr}}(\pi_* R)$. Letting $k \to \infty$ forces
$$
\mathrm{ghdim}(R) = \mathrm{gldim}(R) = \mathrm{w.gl.dim}_{\mathrm{gr}}(\pi_* R) = \mathrm{gl.dim}_{\mathrm{gr}}(\pi_* R) = \infty
$$
for both $R = L_h S^0$ and $R = L_{K(h)} S^0$. $\square$

---

## 8. Remaining Structural Barriers and Computational Verification

We record two sharp structural barriers separating Theorems A--C from the remaining open frontiers around Freyd's generating hypothesis:

1. **Telescopic localization $\mathrm{Sp}_{T(h)}^\omega$ for $h \ge 2$:** By the disproof of Ravenel's telescope conjecture [BHLS23], for every prime $p$ and height $h \ge 2$, there exists a nonzero $T(h)$-local spectrum $Z \in \mathrm{Sp}_{T(h)}$ that is $K(h)$-acyclic. Because $E_h$ has Bousfield class $\langle E(h) \rangle = \langle K(0) \vee \dots \vee K(h) \rangle$ and $T(h)$ has height $h$ (so $T(h) \wedge K(j) \simeq 0$ for $j < h$), we have $T(h) \wedge E_h \wedge Z \simeq 0$, and hence $E_h \otimes_{T(h)} Z \simeq L_{T(h)}(E_h \wedge Z) \simeq 0$ with $Z \neq 0$. Thus $E_h$ is not faithful in $\mathrm{Sp}_{T(h)}$ and therefore **category-wide $E_h$-descendability in $\mathrm{Sp}_{T(h)}$ fails** [Mat16, Proposition 3.19] (indeed, if $E_h$ were faithful in $\mathrm{Sp}_{T(h)}$, every $K(h)$-acyclic $T(h)$-local spectrum would vanish, forcing $\mathrm{Sp}_{T(h)} = \mathrm{Sp}_{K(h)}$ and contradicting [BHLS23]). Consequently, our proof strategy via Mathew's category-wide descendability exponent does not carry over to $\mathrm{Sp}_{T(h)}$.
2. **Classical finite spectra $\mathrm{Sp}^{\mathrm{fin}}$ and the integral torus conjecture:** In [LMSXZ26, Theorem B and Conjecture C], Lu--Ma--Shi--Xu--Zhang proved $\mathrm{CompIndex}(G) = \infty$ for every compact Lie group $G$ other than a torus, $\mathrm{CompIndex}(T) \ge \ell + 1$ for a rank-$\ell$ torus $T$, and conjectured $\mathrm{CompIndex}(T) = \ell + 1$. We observe that this conjecture is at least as hard as Freyd's nilpotent ghost conjecture for classical finite spectra:

   *Observation 8.1.* Let $T = (S^1)^\ell$ be a torus of rank $\ell \ge 1$. If $\mathrm{CompIndex}(T) \le c < \infty$, then $\mathrm{CompIndex}(\mathrm{Sp}^{\mathrm{fin}}) \le c(\ell + 1)$ (in particular, Conjecture C for $S^1$ implies $\mathcal{I}(\mathrm{Sp}^{\mathrm{fin}})^4 = 0$).

   *Proof.* Let $g_1, \dots, g_{c(\ell+1)}$ be any composable sequence of classical ghosts in $\mathrm{Sp}^{\mathrm{fin}}$, and partition it into $c$ consecutive blocks $F_1, \dots, F_c$ of length $\ell + 1 = \dim(T/e) + 1$. By [LMSXZ26, Proposition 2.5] applied to the closed subgroup $e \le T$, each induced map $\mathrm{Ind}_e^T(F_j)$ is a representation-orbit ghost between finite $T$-spectra (note $\mathrm{Ind}_e^T(S^0) = \Sigma^\infty_+ T$ is finite). Since $\mathrm{CompIndex}(T) \le c$, the $c$-fold composite $\mathrm{Ind}_e^T(F_c \circ \dots \circ F_1) = \mathrm{Ind}_e^T(F_c) \circ \dots \circ \mathrm{Ind}_e^T(F_1)$ is null in $\mathrm{Sp}^T$. Applying the forgetful functor $\mathrm{Res}_e^T$ yields $\mathrm{id}_{\Sigma^\infty_+ T} \wedge (g_{c(\ell+1)} \circ \dots \circ g_1) \simeq 0$ in $\mathrm{Sp}$ (note that [LMSXZ26, Proposition 2.7] only applies to finite-index subgroups, so we verify faithfulness directly). Because the inclusion of the identity $\{1\} \hookrightarrow T$ and collapse $T \to *$ split $S^0 \to \Sigma^\infty_+ T \to S^0$, $g_{c(\ell+1)} \circ \dots \circ g_1$ is a retract of $\mathrm{id}_{\Sigma^\infty_+ T} \wedge (g_{c(\ell+1)} \circ \dots \circ g_1) \simeq 0$ and is therefore null. $\square$

### Computational Verification

Two independent, stdlib-only Python 3 verification scripts (`verify.py` and `independent.py`, both replayable under `python3 -E -B -O`) audit exact finite algebraic and homological models of the mechanisms underlying Lemmas 3.1, 4.1, Propositions 5.2, 5.3, 6.1, Corollary 5.4, and Theorem B:

- **`verify.py`**: verifies (1) low-degree Lubin--Tate rigidity (Lemma 3.1) exhaustive over perturbations supported in degrees $1 \le r \le \mathrm{pert\_deg}$ (with truncation degree $\ge \mathrm{pert\_deg} \cdot p^h$) for Honda lifts over $E_1^0/(p^2) = \mathbb{Z}/p^2$ ($p = 2, 3$), $E_2^0/(4, u_1) = W_2(\mathbb{F}_4)$ ($p = 2$, additionally verifying $[2]_{\Gamma_2}(t) = t^4$ and the Witt automorphism $t \mapsto \omega t$), and $\mathbb{Z}/p^2$ ($h = 2$; $p = 2, 3$, verifying $[p]_{\Gamma_2}(t) = t^{p^2}$), with the additive formal group $\widehat{\mathbb{G}}_a$ as negative control; (2) uniform $\mathrm{Pic}_h$-trivialization (Lemma 4.1) on six finite local rings $R_F = (\mathbb{Z}/p^{i_0})[u_1]/(u_1^{i_1})$ (via exact finite-precision discrete logarithms in $1 + p^2\mathbb{Z}_p$ across all homomorphisms into $R_F^\times$) AND on the non-scalar automorphism group $\mathrm{Aut}_{\mathbb{Z}}(\mathbb{F}_3^2) = \mathrm{GL}_2(\mathbb{F}_3)$ (enumerating all $9$ elements of order dividing $3$ and showing via shared discrete-log negative controls that neither insufficient $N$ nor using $|R_F^\times|$ alone suffices, plus confirming non-cyclicity of $(1 + 2\mathbb{Z}_2)/(1 + 16\mathbb{Z}_2)$ vs cyclicity of $(1 + 4\mathbb{Z}_2)/(1 + 32\mathbb{Z}_2)$); (3) the continuous bar-complex chain homotopy $\delta^{s-1}\sigma^s + \sigma^{s+1}\delta^s = \lambda_z - \mathrm{id}$ (Proposition 5.2) on finite non-abelian $p$-group models $Q_8$ ($s = 0, 1, 2$), $\mathrm{Heis}_3(\mathbb{F}_3)$ ($s = 1$), and $D_8$ ($s = 1$) with action-associativity, $\delta^1\delta^0 = 0$, and non-central negative control on $Q_8$; (4) the finite-stage Adams exact-couple diagram chase of Proposition 5.3 on explicit filtered chain complexes with strictly filtration-raising differential $\partial(F^s C_1) \subseteq F^{s+1} C_0$ (so $d_0 = 0$ and $E_1^{s,0} = \operatorname{gr}^s(C_0)$, including an equal-filtration differential rejection control), nontrivial $d_1$, $f_*|_{E_1} \neq 0$, and $f_*|_{E_2} = 0$ (verified through a shared filtration/chain-map/$E_2$ checker alongside the $f_{\mathrm{bad}, *}|_{E_2} \neq 0$ negative control, plus cyclic and strictly filtration-raising matrix models with exponent $d - 1$ negative controls); (5) Kronecker duality $\langle q_u^* f, b \rangle = \langle f, (\Psi_{u^{-1}} \wedge \mathrm{id})_* b \rangle$ comparing the bivariate-FGL cohomology matrix $M_u$ against an independent rational-logarithm-basis diagonal homology construction $H_{\Psi_{u^{-1}}}^{\mathrm{log}} = Q^{\mathsf{T}} \mathrm{diag}(u, \dots, u^m) P^{\mathsf{T}}$ (verifying $p$-integrality, ring-map pairing invariance, and the $\Psi_u$ forgetting-inverse negative control), together with height-$h$ Honda power-series detection (Proposition 6.1) over $\mathbb{F}_p$, over $\mathbb{Z}/p^{i_0}$ lifted to $\mathbb{Z}/p^{i_0+1}$ (checking full-degree equality of $[p]_F$ and $[u]_F$ mod $p^{i_0+1}$ against direct rational-logarithm composition $\exp(n\log(t))$ — a distinct evaluation path from bivariate FGL iteration, sharing `honda_log_exp_q` — plus $[u]_F +_F [1]_F = [u+1]_F$ and $[u]_F +_F [u]_F = [2u]_F$ mod $p^{i_0+1}$), and over the deformed Hazewinkel bivariate quotient $B = (\mathbb{Z}/4)[u_1]/(u_1^2)$ at $(p, h) = (2, 2)$ (verifying $2(1 - q_5^*)(t) = 2 u_1 t^8 + 2 t^{16}$ and exact special-fiber $u_1 = 0$ vs bivariate $B$ truncation at $m - 1 = 15$); and (6) dynamic quotient-descent construction and additivity verification of the Pirashvili--Redondo splitting (checking codomain membership with out-of-codomain controls for $c$ and $\delta$, $s \circ q = c$, non-ghost $\psi_* = \mathrm{id}$ controls on both non-split $\mathbb{Z}/p^2$ and split $(\mathbb{Z}/p)^2$ targets, and non-additive $c$ rejection) and the finite Hom-cardinality inequality $|[X, A]| < |[X, B]|$ via true Smith normal form (including a $\mathrm{diag}(2, 3) \bmod 8$ divisibility-fixup test and $\psi^2 = 0$ negative control).
- **`independent.py`**: clean-room reimplementation using distinct algorithms — constructing the height-$h$ Honda $[u]_{F_H}(t) = \exp(u \log(t))$ series directly via power-series reversion of $\log_{\Gamma}(t) = \sum_{j \ge 0} t^{p^{hj}}/p^j$ over $\mathbb{Q}$, verifying $p$-integrality, non-mod-$p$ precision directly on the active `u_ser` (both its degree-$p^h$ coefficient $p^{r-1} \bmod p^r$ and composition $[u^{-1}]_F([u]_F(t)) = t \bmod p^r$), and evaluating $(1 - q_u^*)^{p^a}$ by direct iterative polynomial substitution; independently computing group cohomology $H^s(G; M)$ via exact row-echelon linear algebra over $\mathbb{F}_p$ on $D_8$ ($H^0, H^1$) and $\mathrm{Heis}_3(\mathbb{F}_3)$ ($H^1$) without invoking the homotopy formula $\sigma^s$, with non-central and explicit matrix-verified invertible $G$-equivariant non-inner automorphism negative controls; verifying Kronecker duality $M_g^{\mathsf{T}} H_g = I$, upper-triangular homology action $H_u = M_u^{\mathsf{T}}$, exact Bott degree-$2s$ eigenvalue $\chi g^{s-1} - 1$ on $b_1$, and annihilation by $T_{\mathrm{hom}} = I - M_u^{\mathsf{T}}$ on both $\ker(\chi g^s (M_g^{-1})^{\mathsf{T}} - I)$ (corresponding to $\pi_{2s}$) and $\mathrm{coker}(\chi g^s (M_g^{-1})^{\mathsf{T}} - I)$ (corresponding to $\pi_{2s-1}$ via the height-$1$ $KU_p^\wedge$ homology Adams exact sequence $0 \to \mathrm{coker}(\psi^g_* - 1)_{2s} \to \pi_{2s-1} \to \ker(\psi^g_* - 1)_{2s-1} \to 0$) across all $\mathrm{Pic}_1$-twists $\chi \in (\mathbb{Z}/p^r)^\times$ and Bott degrees $s = 0, 1$, confirming exact additive order $p^r$ of $(T_{\mathrm{hom}}^2)^j$ on the listed finite-coefficient matrix models at $p = 3, 5$ and falsifying first-order vanishing on both $\ker$ and $\mathrm{coker}$ individually for $u_{\mathrm{bad}} = 1 + p$; and independently checking $p$-adic LTE (including the $p = 2, N = 1$ negative control through the same helper) and the $p$-torsion-free criterion $p \nmid h, (p-1) \nmid h$ via explicit cyclic-Galois torsion search in $\mathbb{Z}/h\mathbb{Z}$ and the known $(p - 1) \mid h$ divisibility condition across boundary pairs $(3, 2), (3, 3), (3, 5), (5, 3), (5, 4), (5, 6)$.
