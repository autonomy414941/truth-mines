# Prior Art and Literature Comparison: Planar Payne–Pólya–Weinberger Eigenvalue Sum Conjecture

## 1. Statement of the Conjecture Resolved Here

In 1955 and 1956, L. E. Payne, G. Pólya, and H. F. Weinberger proved the universal planar Dirichlet
Laplacian eigenvalue sum bound

$$\frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} \le 6$$

for bounded planar domains $\Omega \subset \mathbb{R}^2$ (Payne–Pólya–Weinberger, *C. R. Acad. Sci.
Paris* **241** (1955), 917–919; *J. Math. and Phys.* **35** (1956), 289–298, eq. (2.8)), and
conjectured that Euclidean disks maximize the scale-invariant low-eigenvalue ratios. The sharp
planar **Payne–Pólya–Weinberger (PPW) eigenvalue sum conjecture** (Ashbaugh–Benguria, *SIAM J.
Math. Anal.* **24** (1993), 557–570, Problem 2 / eq. (1.9); Ashbaugh, *Math. Intelligencer* **21**
(1999), 16–26; formalized as `PlanarPaynePolyaWeinbergerDiskSumConjecture` in
`TruthMines/Results/DirichletEigenvalueRatioBounds/Questions.lean`) asserts that for every bounded open
planar set $\Omega \subset \mathbb{R}^2$,

$$\frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} \le 2 K_2 := 2\,\frac{j_{1,1}^2}{j_{0,1}^2} \approx 5.077467934178,$$

with equality on Euclidean disks of arbitrary radius (where $\lambda_2(D_R) = \lambda_3(D_R) = j_{1,1}^2 / R^2$
and $\lambda_1(D_R) = j_{0,1}^2 / R^2$).

This package (`TruthMines.PPWEigenvalueSumConjecture.Main.planar_ppw_eigenvalue_sum_conjecture`)
proves this sharp inequality across all `S : DirichletFirst3Spectrum Ω`
($0 < \lambda_1 \le \lambda_2 \le \lambda_3$, including disconnected domains with $\lambda_1 = \lambda_2$
where $u_1 \ge 0$ may vanish on components, without assuming strict positivity $u_1 > 0$ on $\Omega$
or invoking the Ashbaugh–Benguria $\lambda_2 / \lambda_1 \le K_2$ bound), kernel-checked in Lean 4
modulo the 9 rational positivity obligations `hCert : PlanarPPWBartaCoverHolds` certified at
`tier = "standard"` by two independent interval verifiers (`verify.cpp` and `verify_arb.py`).

## 2. Distinction from Adjacent 2026 Preprints

### 2.1 Consecutive Eigenvalue Ratios: Huang–Song–Zhou–Zou (`arXiv:2611.40467`, Nov 30 / Dec 6, 2026)

* **Reference**: L.-H. Huang, Z. Song, Y. Zhou, and W. Zou, *"On the planar Payne-Pólya-Weinberger
  conjecture for ratios of consecutive Dirichlet eigenvalues"*, `arXiv:2611.40467` (v1 Nov 30, 2026;
  v2 Dec 6, 2026).
* **Result proved in `arXiv:2611.40467`**: Resolves the planar **consecutive-eigenvalue ratio**
  conjecture for all indices $m \ge 1$:
  $$\frac{\lambda_{m+1}(\Omega)}{\lambda_m(\Omega)} \le K_2 = \frac{j_{1,1}^2}{j_{0,1}^2} \approx 2.5387339671,$$
  extending the previously known cases $m = 1, 2, 3$ (Ashbaugh–Benguria, *Ann. of Math.* 1992;
  *Duke Math. J.* 1991; *Proc. Roy. Soc. Edinburgh* 1993) and $m = 4$ (Song–Zhang 2026) to $m \ge 5$
  in dimension two, with strict inequality for connected $\Omega$ when $m \ge 2$.
* **Why `arXiv:2611.40467` does not settle or improve $(\lambda_2 + \lambda_3)/\lambda_1 \le 2 K_2$**:
  1. **Logical direction (explicitly noted by Huang–Song–Zhou–Zou)**: In Section 1 (Introduction),
     Huang–Song–Zhou–Zou explicitly distinguish their consecutive-ratio theorem from *"the stronger
     Payne–Pólya–Weinberger summation conjecture"* (citing Ashbaugh–Benguria 1993, Brands 1964,
     Hile–Protter 1980, Marcellini 1980, Chen–Zheng 2011, Wang–Xia 2021, and Li–Tang–Zhang 2026).
     Since $\lambda_2 \le \lambda_3$, the PPW summation bound $(\lambda_2 + \lambda_3)/\lambda_1 \le 2 K_2$
     immediately implies the $m = 1$ consecutive ratio bound $\lambda_2/\lambda_1 \le K_2$, whereas
     combining the $m = 1$ and $m = 2$ consecutive bounds $\lambda_2/\lambda_1 \le K_2$ and
     $\lambda_3/\lambda_2 \le K_2$ yields only the multiplicative estimate
     $$\frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} = \frac{\lambda_2(\Omega)}{\lambda_1(\Omega)}\left(1 + \frac{\lambda_3(\Omega)}{\lambda_2(\Omega)}\right) \le K_2(1 + K_2) \approx 8.983904,$$
     far above even Payne–Pólya–Weinberger's 1956 bound $6$. The two consecutive ratios approach
     $K_2$ in incompatible geometries ($\lambda_2/\lambda_1 = K_2$ on a single disk where
     $\lambda_3/\lambda_2 = 1$, while $\lambda_3/\lambda_2 \to K_2$ on two slightly unequal disjoint
     disks where $\lambda_2/\lambda_1 \to 1$).
  2. **Analytical obstruction (isotropic $E_m$ projection vs. anisotropic shape deformation)**:
     To bound a single consecutive ratio $\lambda_{m+1}/\lambda_m$, `arXiv:2611.40467` forms a
     complex linear combination $u + i v = \sum_{k=1}^m c_k e_k$ in the $m$-dimensional eigenspace
     $E_m$ and uses **isotropic** Euclidean translations $y = x - A$, preserving the isotropic
     Laplacian $-\Delta$ throughout. By contrast, bounding the sum $(\lambda_2 + \lambda_3)/\lambda_1$
     tests against the **1-dimensional** ground state $u_1$ alone and requires **two** trial
     functions $\psi_1, \psi_2 \perp u_1$ with an **isotropic $2 \times 2$ $L^2$ Gram matrix**
     $\int_\Omega \psi_i \psi_j = M \delta_{ij}$ ($M > 0$) so that the Rayleigh–Ritz trace bounds
     $\lambda_2 + \lambda_3$. Achieving an isotropic Gram matrix on elongated domains requires
     **anisotropic affine shape deformation** $y = (\sqrt{\lambda_1}/j_{0,1}) T x - b$ with
     $T T^\top = A_h = \operatorname{diag}(1 - h, 1 + h)$, $h \in [0, 1)$, turning the ground-state
     equation into the anisotropic elliptic PDE $-\operatorname{div}(A_h \nabla \tilde{u}_1) = j_{0,1}^2 \tilde{u}_1$
     resolved here via 9-slab anisotropic Barta conjugation up to the degenerate $h \to 1^-$ limit.

### 2.2 Reciprocal-Gap Conjecture: Li–Tang–Zhang (`arXiv:2607.01135`, Jul 1, 2026)

* **Reference**: Y. Li, Q. Tang, and H. Zhang, *"The Ashbaugh--Benguria reciprocal-gap conjecture
  for Dirichlet eigenvalues"*, `arXiv:2607.01135` (Jul 1, 2026).
* **Result proved in `arXiv:2607.01135`**: For bounded connected domains with $\lambda_1 < \lambda_2$,
  $$\sum_{i=1}^N \frac{\lambda_1(\Omega)}{\lambda_{i+1}(\Omega) - \lambda_1(\Omega)} \ge \frac{N}{j_{N/2,1}^2 / j_{N/2-1,1}^2 - 1} \qquad \left(N = 2:\ \frac{\lambda_1}{\lambda_2 - \lambda_1} + \frac{\lambda_1}{\lambda_3 - \lambda_1} \ge \frac{2}{K_2 - 1}\right).$$
* **Why `arXiv:2607.01135` does not settle $(\lambda_2 + \lambda_3)/\lambda_1 \le 2 K_2$**:
  By convexity of $t \mapsto 1/t$ on $(0, \infty)$, a lower bound on the sum of reciprocal gaps
  bounds the **harmonic mean** of $(\lambda_2 - \lambda_1)/\lambda_1$ and $(\lambda_3 - \lambda_1)/\lambda_1$
  from above—the opposite inequality direction from an upper bound on their **arithmetic sum**
  $(\lambda_2 + \lambda_3)/\lambda_1$ (allowing $\lambda_3/\lambda_1 \to \infty$ whenever
  $\lambda_2/\lambda_1 \to 1^+$). Even when combined with Ashbaugh–Benguria ($\lambda_2/\lambda_1 \le K_2$)
  and Yang-type nonlinear moment SDP certificates (`TruthMines.Results.DirichletEigenvalueRatioBounds`), it
  yields only $(\lambda_2 + \lambda_3)/\lambda_1 < 5.2549$, leaving a gap of $0.1774$ above
  $2 K_2 \approx 5.077468$.

### 2.3 Higher-Index Sum Counterexamples

* Higher-index generalizations of the form $(\lambda_{2k} + \lambda_{2k+1})/\lambda_k$ ($k \ge 2$)
  fail on non-disk domains (`QuanyuTang/dirichlet-eigenvalue-ratio-verification`, 2026). That
  obstruction applies only to $k \ge 2$; the fundamental $k = 1$ planar PPW sum conjecture
  $(\lambda_2 + \lambda_3)/\lambda_1 \le 2 K_2$ holds for all bounded open planar sets $\Omega$, as
  established here (kernel-checked modulo `hCert : PlanarPPWBartaCoverHolds`).

## 3. Historical Progression on Planar $(\lambda_2(\Omega) + \lambda_3(\Omega)) / \lambda_1(\Omega)$

| Reference | Upper Bound on $(\lambda_2 + \lambda_3) / \lambda_1$ | External Spectral Hypotheses |
| :--- | :--- | :--- |
| Payne–Pólya–Weinberger (1955/1956) | $6$ | None |
| Brands (1964) | $(7 + \sqrt{17})/2 \approx 5.5616$ (refined $5.5099$) | None |
| Marcellini (1980) | $\approx 5.458$ | None |
| Ashbaugh–Benguria (1993/1996) | $< 5.388$ | $\lambda_2 / \lambda_1 \le K_2$ |
| Chen–Zheng (*J. Diff. Eq.* 2011) | $5.3507$ | $\lambda_2 / \lambda_1 \le K_2$ |
| `TruthMines.Results.DirichletEigenvalueRatioBounds` (2026) | $< 5.2742$ ($< 5.2549$ with `arXiv:2607.01135`) | $\lambda_2 / \lambda_1 \le K_2$ (+ reciprocal-gap) |
| **This package (`planar_ppw_eigenvalue_sum_conjecture`)** | **$2 j_{1,1}^2 / j_{0,1}^2 \approx 5.0774679342$ (sharp)** | **None** ($0 < \lambda_1 \le \lambda_2 \le \lambda_3$; modulo `hCert : PlanarPPWBartaCoverHolds`) |
