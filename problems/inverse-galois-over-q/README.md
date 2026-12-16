# Inverse Galois Problem over Q for SL_2(F_17)

## Target Statement
Construct an explicit Galois extension $M / \mathbb{Q}$ of degree $4896$ and prove unconditionally in Lean 4 (`IsGalois ℚ M` and `Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`) that $\mathrm{SL}_2(\mathbb{F}_{17})$ is realizable as a Galois group over $\mathbb{Q}$.

## Current Mathematical Status
1. **Zero-Obstruction Totally Real $\mathrm{PSL}_2(\mathbb{F}_{17})$ Base Extension**:
   - Constructed and unconditionally certified a totally real degree-$18$ polynomial $f_{18}(x) \in \mathbb{Z}[x]$ via specialization of the Elkies–Kumar Humbert genus-$2$ model $Y_-(17)$ at $(\alpha, \beta) = (2/5, -66/229)$ with Galois group $\mathrm{PSL}_2(\mathbb{F}_{17})$ (order $2448$) and vanishing local central embedding obstruction $\mathrm{ob} \in H^2(G_{\mathbb{Q}}, \{\pm 1\})$ at all real and finite places.
2. **8-Dimensional Integral Odd Weil Representation & Maximal Order**:
   - Realized an explicit faithful odd Weil representation $W_8 : \mathrm{SL}_2(\mathbb{F}_{17}) \hookrightarrow \mathrm{GL}_8(\mathcal{O}_{k_4})$ over the PID $k_4 = \mathbb{Q}(\sqrt{17}, \sqrt{-3})$ ($h(k_4) = 1$, $\mathrm{disc}(k_4) = 2601$) with positive-definite invariant Hermitian form.
   - Completed local $p$-adic maximal-order saturation across all $10$ ramified primes of $f_{18}$ (`2, 11, 17, 19, 53, 421, 433, 10391, 72949, 134023342983857`) in the $64$-dimensional descent central simple $k_4$-algebra $\mathcal{A}_{k_4} = (M_8(L_{2448} \cdot k_4))^{\mathrm{PSL}_2(\mathbb{F}_{17})}$, certifying $|\det(T_{\max})| = 2601^{64}$ and hence $\Lambda_{\max} \cong M_8(\mathcal{O}_{k_4})$.
3. **Active Step**:
   - Extracting a rank-$1$ idempotent $e \in \Lambda_{\max}$ ($e^2 = e$, $\mathrm{Trd}(e) = 1$) via progressive BKZ lattice reduction on $\Lambda_{\max}$, followed by Hilbert-90 descent $k_4 \to \mathbb{Q}(\sqrt{17}) \to \mathbb{Q}$ to extract the Kummer generator $\gamma \in E_{144}^\times$ ($E_{144} = L_{2448}^{U_{17}}$) and Lean 4 formalization via `FixedPoints.toAlgAutMulEquiv` and the 2-cell Steinberg–Bruhat presentation of $\mathrm{SL}_2(\mathbb{F}_{17})$.
