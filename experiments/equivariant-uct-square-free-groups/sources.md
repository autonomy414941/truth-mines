# Primary Sources and Literature Verification

All primary references below were verified directly against their original LaTeX sources or published reference records before writing the proof in `README.md`.

## Directly Verified arXiv Primary Sources

1. **Ralf Meyer and George Nadareishvili**, *A universal coefficient theorem for actions of finite cyclic groups of square-free order on $C^*$-algebras*, `arXiv:2604.12529v2` (2026).
   - Verified directly from source (`KKG_UCT_II.tex`).
   - **Theorem 1.1 (`the:Eqv_UCT`)**: Unlocalized equivariant UCT for finite *cyclic* groups $G$ of square-free order using the tensor-product Köhler invariant $U_{\mathfrak{C}^G}$ valued in countable $\mathbb{Z}/2$-graded exact modules over $\mathfrak{K}_G \cong \bigotimes_{i=1}^k \mathfrak{K}_{p_i}$.
   - **Theorem 2.1 (`thm:truct`)**: Abstract UCT in triangulated categories from Meyer–Nest (2010), Theorem 4.4.
   - **Theorem 2.4 (`thm:generators`)**: Generation of $\mathfrak{B}^G$ by $\{C(G/H) : H \subseteq G\text{ cyclic}\}$ (citing `arXiv:2406.11787v2`, Corollary 3.3).
   - **Theorem 2.7 (`the:generators_and_relations`)**, **Definition 2.8 (`def:exact_K-module`)**, **Theorem 2.9 (`the:range_U`)**, **Theorem 2.10 (`the:Koehler_invariant_UCT_classifies`)**: Köhler's exact generators-and-relations presentation of $\mathfrak{K}_p$, exactness of $\mathfrak{K}_p$-modules, range characterization, and prime-order equivariant UCT.
   - **Proposition 3.2 (`pro:isom`)** and **Corollary 4.2 (`cor:isom`)**: External Kasparov product isomorphism $KK^H(A_1, A_2) \otimes_{\mathbb{Z}} KK^G(B_1, B_2) \xrightarrow{\sim} KK^{H \times G}(A_1 \otimes B_1, A_2 \otimes B_2)$ for rigid objects in $\mathfrak{B}^H, \mathfrak{B}^G$ with torsion-free $KK$-groups, yielding $\bigotimes_{i=1}^k \mathfrak{K}_{p_i} \cong \mathfrak{K}_{p_1\cdots p_k}$.
   - **Remark 4.1**, **Definition 4.3 (`def:exact_module`)**, **Lemma 4.4 (`lem:ext1_van`)**, **Proposition 4.5 (`pro:range-U_G`)**: Failure of tensor-product generation for $V_4$, exactness of $\mathfrak{K}_G$-modules, projectivity of countable $\mathbb{Z}$-free exact $\mathfrak{K}_G$-modules (proved for cyclic square-free $G$ by induction on the number of prime divisors), and equivalence of `(1)–(4)`.
   - **Proposition 5.1 (`pro:div_modules`)**: Structure of uniquely $p$-divisible exact $\mathfrak{K}_G$-modules.
   - **Open gap left by `arXiv:2604.12529v2`**: Restricted strictly to *cyclic* groups of square-free order; no unlocalized equivariant UCT was proved for any non-abelian finite group (not even $S_3$).

2. **Ralf Meyer and George Nadareishvili**, *A universal coefficient theorem for actions of finite groups on $C^*$-algebras*, `arXiv:2406.11787v2` (published in *J. Math. Sci. Univ. Tokyo* 33(1), 2026).
   - Verified directly from source (`KKG_Universal_invariant.tex`).
   - **Theorem 2.1 (`the:Arano-Kubota`)**: Arano–Kubota detection on cyclic subgroups.
   - **Theorem 2.6 (`thm:ivo`)**: Recalls Dell'Ambrogio (*J. Noncommut. Geom.* 8 (2014), Theorem 4.9), full faithfulness of the Mackey functor $\mathrm{k}^G$ on $\{C(G/H) : H \subseteq G\}$.
   - **Theorem 3.1 (`the:generate_A_from_induced`)** and **Corollary 3.3 (`cor:generate_bootstrap`)**: For every finite group $G$, the equivariant bootstrap class $\mathfrak{B}^G$ is generated as a localizing subcategory by $\{C(G/H) : H \subseteq G\text{ cyclic}\}$ (unlocalized).
   - **Section 4–5 (Theorem 5.2 `the:UCT_S`, Proposition 5.5 `pro:fewer_generators_localisation`, Lemma 5.7 `lem:AH_zero_orthogonal`, Lemma 5.8, Lemma 5.10 `lem:hereditary_WH`, Theorem 5.11)**: Localized equivariant UCT for arbitrary finite groups *after inverting $|G|$* (splitting $C(G/H)$ into orthogonal primitive summands $A_K^0$ with $\mathrm{End}(A_H^0) \cong \mathbb{Z}[\zeta_{|H|}, |G|^{-1}] \rtimes (N_G(H)/H)$), plus **Theorem 5.11** combining Meyer (`arXiv:1906.11163`, Theorem 2.1) and Gabe–Szabó (*Acta Math.* 232 (2024), Theorem A) to classify pointwise outer $G$-actions on stable Kirchberg algebras for every finite group $G$. Does not give an unlocalized UCT for non-abelian groups.

3. **Ralf Meyer**, *On the classification of group actions on $C^*$-algebras up to equivariant $KK$-equivalence*, *Annals of K-Theory* 6(2) (2021), 157–238 (`doi:10.2140/akt.2021.6.157`, `arXiv:1906.11163`).
   - Verified directly from source (`Actions_on_Kirchberg_algebras.tex`).
   - **Theorem 2.1 (`the:make_actions_simple`)**: For every second-countable locally compact group $G$, every continuous $G$-action on a separable nuclear $C^*$-algebra is $KK^G$-equivalent to a pointwise outer continuous $G$-action on a stable Kirchberg algebra.
   - **Equation (5.2) (`eq:first_cone_sequence`)**, **Theorem 5.11 (`the:generators_and_relations`, cited as Theorem 5.10 of the published version in `arXiv:2604.12529v2`, Theorem 2.7)**, and **Theorem 7.2 (`the:divisible_exact_module`)**: Canonical mapping cone triangle $\Sigma C(\mathbb{Z}/p) \xrightarrow{\alpha_{12}} C_p \xrightarrow{\alpha_{20}} \mathbb{C} \xrightarrow{\alpha_{01}} C(\mathbb{Z}/p)$, complete universal generators-and-relations presentation of Köhler's ring $\mathfrak{K}_p$, and splitting of uniquely $p$-divisible exact $\mathfrak{K}_p$-modules.

4. **Rasmus Bentmann and Ralf Meyer**, *A more general method to classify up to equivariant KK-equivalence*, *Documenta Mathematica* 22 (2017), 423–454, `arXiv:1405.6512`.
   - Verified directly from source (`main.tex`).
   - **Proposition 2.2 (`pro:lift_one-dimensional`)**: Any object in the target abelian category of projective dimension $\le 1$ lifts uniquely (up to equivalence) to an object in the localizing subcategory $\langle \mathfrak{D}^G \rangle$.

5. **George Nadareishvili**, *Relative homological algebra for bivariant K-theory*, `arXiv:2303.01281` (2023).
   - Verified directly from source (`main.tex`).
   - Analysis of the $\mathbb{Z}/4$ Mackey ring and homological obstructions to projective dimension $1$ for non-square-free cyclic groups.

6. **Christopher Schafhauser, Aaron Tikuisis, and Stuart White**, *Nuclear $C^*$-algebras: 99 problems*, `arXiv:2506.10902v2` (2026); **Nathanial Brown, Sarah L. Browne, Rufus Willett, and Jianchao Wu**, *The UCT problem for nuclear $C^*$-algebras*, `arXiv:2005.03184v3`; **Shanshan Hua and Stuart White**, *Uniqueness for embeddings of nuclear $C^*$-algebras into type $\mathrm{II}_1$ factors*, `arXiv:2601.08779v2` (2026).
   - Verified directly from sources. Situate the equivariant UCT and dynamical Kirchberg–Phillips classification within the broader UCT problem landscape for separable nuclear $C^*$-algebras.

## Standard Published Background Results Cited

7. **Manuel Köhler**, *Universal Coefficient Theorems in Equivariant KK-Theory*, Ph.D. thesis, Georg-August-Universität Göttingen (2010).
   - Prime-order equivariant UCT for $G = \mathbb{Z}/p$ (recalled and proved in `arXiv:1906.11163` and `arXiv:2604.12529v2`, Theorems 2.7–2.10).

8. **Ralf Meyer and Ryszard Nest**, *Homological algebra in bivariant K-theory and other triangulated categories. I*, in *Triangulated Categories*, LMS Lecture Note Series 375 (2010), 236–289 (`arXiv:math/0702146`); and **Ralf Meyer**, *Homological algebra in bivariant K-theory and other triangulated categories. II*, *Tbilisi Math. J.* 1 (2008), 165–210 (`arXiv:0801.1344`).
   - Abstract triangulated UCT (published Theorem 4.4) and projective-to-triangulated left adjoint $F^{\mathrm{lad}}$ (`arXiv:math/0702146`, Theorem 57).

9. **Ivo Dell'Ambrogio**, *Equivariant Kasparov theory of finite groups via Mackey functors*, *J. Noncommut. Geom.* 8(3) (2014), 837–871.
   - **Proposition 2.9**: Compact objects of $\mathfrak{B}^G$ are rigid (Poincaré dualizable) with duals in $\mathfrak{B}^G$.
   - **Theorem 4.9**: Full faithfulness of the Mackey functor $\mathrm{k}^G$ on $\{C(G/H)\}$.

10. **Yuki Arano and Yosuke Kubota**, *A categorical perspective on the Atiyah–Segal completion theorem in $KK$-theory*, *J. Noncommut. Geom.* 12(2) (2018), 779–821 (`doi:10.4171/jncg/291`, `arXiv:1508.06815v4`).
    - Vanishing detection on cyclic subgroups in $KK^G$.

11. **James Gabe and Gábor Szabó**, *The dynamical Kirchberg–Phillips theorem*, *Acta Mathematica* 232(1) (2024), 1–77 (`arXiv:2205.04933`).
    - Classification of pointwise outer actions of finite (and general second-countable locally compact amenable) groups on stable Kirchberg algebras up to cocycle conjugacy via equivariant $KK^G$-equivalence.

12. **Otto Hölder**, *Die Gruppen mit quadratfreier Ordnungszahl*, *Nachr. Ges. Wiss. Göttingen Math.-Phys. Kl.* (1895), 211–229.
    - Every finite group of square-free order is metacyclic of the form $G \cong \mathbb{Z}/m \rtimes \mathbb{Z}/n$ with $\gcd(m,n) = 1$, $G' \cong \mathbb{Z}/m$, $G/G' \cong \mathbb{Z}/n$.
