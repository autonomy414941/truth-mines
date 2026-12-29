# Planar Payne–Pólya–Weinberger Eigenvalue Sum Conjecture

Formalizes the proof (kernel-checked in Lean 4 modulo the finite rational certificate hypothesis
`hCert : PlanarPPWBartaCoverHolds`, which is independently verified at `tier = "standard"` in
[`certificates/ppw-eigenvalue-sum-conjecture/`](../../../certificates/ppw-eigenvalue-sum-conjecture/))
of the 1955/1956 planar Payne–Pólya–Weinberger (PPW) eigenvalue sum conjecture

$$\frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} \le 2\,\frac{j_{1,1}^2}{j_{0,1}^2} \approx 5.077467934178$$

for every bounded open planar set $\Omega \subset \mathbb{R}^2$ equipped with a first-three
Dirichlet Laplacian spectrum `S : DirichletFirst3Spectrum Ω`.

## Relationship to Prior Art ([`PRIOR_ART.md`](PRIOR_ART.md))

See [`PRIOR_ART.md`](PRIOR_ART.md) for the complete historical progression (Payne–Pólya–Weinberger
1955/1956 $\le 6$ through Chen–Zheng 2011 $\le 5.3507$ and `TruthMines.Results.DirichletEigenvalueRatioBounds`
$< 5.2742$) and detailed comparison against adjacent 2026 preprints:

* **Consecutive eigenvalue ratios — Huang–Song–Zhou–Zou (`arXiv:2611.40467`, *"On the planar
  Payne-Pólya-Weinberger conjecture for ratios of consecutive Dirichlet eigenvalues"*, Nov 30 /
  Dec 6, 2026):** Proves $\lambda_{m+1}(\Omega) / \lambda_m(\Omega) \le K_2 := j_{1,1}^2 / j_{0,1}^2$
  for all $m \ge 1$ using complex combinations in the $m$-dimensional eigenspace $E_m$ and
  isotropic Euclidean translations. As Huang–Song–Zhou–Zou explicitly note in their Introduction
  (Section 1), their consecutive-ratio theorem is distinct from *"the stronger
  Payne–Pólya–Weinberger summation conjecture"*: multiplying $\lambda_2 / \lambda_1 \le K_2$ and
  $\lambda_3 / \lambda_2 \le K_2$ gives only $(\lambda_2 + \lambda_3)/\lambda_1 \le K_2(1 + K_2) \approx 8.9839$,
  whereas proving $(\lambda_2 + \lambda_3)/\lambda_1 \le 2 K_2 \approx 5.0775$ from the
  1-dimensional ground state $u_1$ alone requires an isotropic $2 \times 2$ trial Gram matrix via
  **anisotropic affine shape deformation** $A_h = \operatorname{diag}(1 - h, 1 + h)$, $h \in [0, 1)$.
* **Reciprocal-gap conjecture — Li–Tang–Zhang (`arXiv:2607.01135`, Jul 1, 2026):** Proves the
  harmonic-mean lower bound $\frac{\lambda_1}{\lambda_2 - \lambda_1} + \frac{\lambda_1}{\lambda_3 - \lambda_1} \ge \frac{2}{K_2 - 1}$
  for $\lambda_1 < \lambda_2$, which goes in the opposite direction from an upper bound on the
  arithmetic sum $(\lambda_2 + \lambda_3)/\lambda_1$ (allowing $\lambda_3 / \lambda_1 \to \infty$ as
  $\lambda_2 / \lambda_1 \to 1^+$, and giving $< 5.2549$ even when combined with Ashbaugh–Benguria
  and Yang-type moment bounds).

## Scope, Scaling, and Quantifiers

1. **Full spectrum quantifier scope (`0 < λ₁ ≤ λ₂ ≤ λ₃`, including disconnected domains):**
   `planar_ppw_eigenvalue_sum_conjecture` quantifies over all `S : DirichletFirst3Spectrum Ω` with
   no connectedness assumption, no `λ₁ < λ₂` gap hypothesis, no strict `S.u1 > 0` hypothesis on `Ω`
   (`DirichletFirst3Spectrum` carries `S.u1 ≥ 0`, which allows `S.u1` to vanish on components of a
   disconnected domain, and the variational proof uses `∫ (S.u1)² = 1`), and without invoking the
   Ashbaugh–Benguria `λ₂ / λ₁ ≤ K` bound.
2. **Scale-invariant trial coordinates (`ppwScale S = √λ₁ / j_{0,1}`):**
   Rescaled trial coordinates `y = diagCoord (ppwScale S) T b x = (√λ₁ / j_{0,1}) T x - b` ensure
   that on a Euclidean disk of arbitrary radius $R$, $\lambda_1(D_R) = j_{0,1}^2 / R^2$ maps
   $D_R$ to the unit disk $\{|y| < 1\}$ with normalized fundamental eigenvalue $j_{0,1}^2$ and exact
   equality $(\lambda_2 + \lambda_3)/\lambda_1 = 2 j_{1,1}^2 / j_{0,1}^2$.
3. **1-to-1 certificate bridge (`PlanarPPWBartaCoverHolds`):**
   Every analytical step—variational Rayleigh–Ritz trace reduction, topological degree / Brouwer
   existence of an affine-conformal center and isotropic mass matrix across `h ∈ [0, 1)`, weak
   anisotropic Barta integration by parts on $H_0^1(\Omega)$, the $O(h^2)$-divided cancellation near
   $h = 0$ (Slab 0), disk Barta witnesses (Slabs 1–5), and elongated ellipse Barta witnesses up to
   the degenerate $h \to 1^-$ limit (Slabs 6–8)—is machine-checked in Lean 4, reducing the theorem
   1-to-1 to the 9 rational positivity obligations `PlanarPPWBartaCoverHolds` certified in
   `certificates/ppw-eigenvalue-sum-conjecture/` by both `verify.cpp` (IEEE-754 `FE_UPWARD`) and
   `verify_arb.py` (128-bit FLINT/Arb ball arithmetic).

## Modules

* `Statement/Certificate.lean`, `CertificateData.lean`: Exact rational witness coefficients and
  verifier-identical closed-form obligations (`Regime1SlabCert`, `DiskSlabCert`, `EllipseSlabCert`,
  `PlanarPPWBartaCoverHolds`), with `CertificateData.lean` re-exporting `Statement.Certificate`.
* `Statement.lean`, `Solution.lean`: Canonical `TruthMines.Results` interface (2 `Claim.*`
  propositions) and `Solution` proofs.
* `RayleighRitzAndIsotropicMass.lean`: Scale-invariant Rayleigh–Ritz trace reduction
  (`ppw_disk_sum_le_of_isotropic_contDiff_trial`).
* `BesselQuotientCalculus.lean`: Power-series calculus for $J_1/J_0$ Ashbaugh–Benguria profiles.
* `WeinbergerIsotropicMass.lean`: Centering and topological degree existence of a diagonalized
  isotropic trial frame with $h \in [0, 1)$ (`exists_diagonalized_isotropic_abTrial`).
* `PiecewiseBartaCalculus.lean`: Weak $H_0^1(\Omega)$ anisotropic Barta divergence theorem
  (`anisotropic_weak_barta_nonneg`, `abTrial_energy_le_of_pointwise_barta`).
* `WitnessRegularity.lean`: Polynomial/Chebyshev derivatives, truncated ellipse cutoffs, Bessel ODE
  identities, and global Hadamard factorizations (`exists_clampedBesselPack`).
* `DiskBartaWitness.lean`: Perspective convexity and disk Barta witnesses for Slabs 1–5
  (`disk_slab_witness_of_cert`).
* `EllipseBartaWitness.lean`: Elongated ellipse Barta witnesses for Slabs 6–8
  (`ellipse_slab_witness_of_cert`).
* `AnisotropicBartaReduction.lean`: Slab-0 $O(h^2)$ Barta family (`regime1_slab_witness_of_cert`)
  and 9-slab assembly (`anisotropic_barta_energy_le_of_certificate`).
* `Main.lean`: Headline theorems `planar_ppw_eigenvalue_sum_conjecture` and
  `planarPaynePolyaWeinbergerDiskSumConjecture_of_certificate`.
