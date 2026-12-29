# The intrinsic rotation preserves the full transverse vacuum jet

**Prior result.** The constant-trace gauge, common transverse operator, squared-norm identity and induction for intrinsic rotation invariance are due to [Ye Zhou, *Finite Determination of Einstein Metrics near Degenerate Killing Horizons*, v2, §2, especially Lemma 2.2, Proposition 2.4 and the paragraph preceding (2.14)](https://arxiv.org/abs/2611.11495v2). This is an independent verification and application of that argument. It applies verbatim at the jet level without Zhou's graph sign, even with only formal affine stationarity, as detailed below. The sign **is** essential for the finite truncation and hyperbolic smooth comparison in that paper. Its (2.3) forces positive cosmological constant. Neither that finite truncation nor its smooth comparison is used here. We use the opposite sign in the Ricci-flat non-gradient application and give separate sufficient regularity conditions for realization.

## Result

Take a smooth degenerate Killing horizon with compact connected boundaryless spacelike cut. Alternatively, take a smooth stationary nonexpanding horizon with compact connected cuts and zero mean surface gravity in the sense of [Preparation](../DegenerateCollar/Preparation.md). Assume vacuum, with non-gradient horizon one-form in the affine gauge. Write $U$ for the affine generator normalized as there, or the given degenerate Killing generator. In the stationary construction $T=U+S$ along the horizon.

**There is an affine section on which the intrinsic Killing field $K$ extends by Gaussian null coordinates to a field commuting with $U$ and satisfying**
$$
                         \mathcal L_K g=O(r^\infty).
$$
**In the stationary construction the extension also commutes with $T$.** This holds even when $S$ is periodic and $K$ is independent of $S$. Equivalently, in these coordinates all the transverse Taylor coefficients of $\gamma,h,F$ are invariant under the closure of the $K$ flow, and also under that of $S$ if present. There is no dimension-specific identity in the transverse calculation. The precise intrinsic assumptions sufficient for the result are (1) of [Cut](Cut.md) and (1) of [Indicial](Indicial.md) in the affine gauge, with a constant Einstein term allowed in the latter argument.

This is a smooth statement along a characteristic hypersurface. Off the horizon, the resulting defect and all its derivatives could a priori be flat without vanishing. [Realization](Realization.md) gives actual collar and global implications with additional hypotheses. In particular it gives two global circles in five dimensions if $K,S$ are independent and the indicated logarithmic metric bounds hold. Unconditional smooth local realization and global continuation remain separate questions.

## Proof

Use $K^\flat=d\Gamma+\Gamma h$ on the section, with $\Gamma$ the normalized positive solution of $\operatorname{div}K=0$. The affine construction and the intrinsic symmetry result in [Preparation](../DegenerateCollar/Preparation.md) give the required hypotheses. The $S$ flow when present preserves these data, so $[K,S]=0$. Choose a cut with constant trace of the first transverse metric coefficient by [Cut](Cut.md). Extend $K$ by keeping the angular vector field fixed as $u,r$ vary.

The order-zero data are invariant. Suppose all coefficients up to order $j-1$ are invariant, $j\ge1$. Pull the metric back by the local flow of this extension and differentiate at parameter zero. The lower coefficients have zero variation. At order $j$ the three variations are
$$
    b=\mathcal L_K\gamma_j,\qquad w=\mathcal L_K h_j,\qquad z=\mathcal L_K F_j.
$$
For $j=1$ the trace of $b$ is zero by the cut choice, since $K$ is Killing at order zero. For $j\ge2$ it vanishes by the radial equation. By [Indicial, (3)–(8)](Indicial.md) the homogeneous difference satisfies
$$
 \mathcal L_K b=0,\qquad
 \mathcal H(\Gamma^j b)=\tfrac c2j(j+1)\Gamma^j b ,
$$
and $w,z$ are invariant too. Pair $\mathcal L_K^2\gamma_j=0$ with $\gamma_j$ using the order-zero section metric and integrate. The flow is isometric on the compact section, so this gives $\|b\|_2^2=0$. The identical argument gives $w=z=0$. Induction proves the result. Smooth closure in the isometry group of the cut preserves every coefficient. Commutation in the chosen coordinates follows directly from the definitions.

### Comparison of different vacuum jets

For two metrics in this gauge with the same order-zero data **and the same first trace**, the first nonzero difference at order $j$ must come from a nonzero invariant trace-free eigentensor of the single operator $\mathcal H$ of [Indicial, (6)](Indicial.md) with eigenvalue $cj(j+1)/2$. This follows from the same homogeneous equations, since $w,z$ are determined by $b$. Thus each possible first difference is confined to a finite-dimensional space by ellipticity. If all these eigenspaces vanish then the jets agree, with no assertion of convergence. The first trace itself is a weighted integral datum and need not match for different metrics. [Cut §3](Cut.md#3-why-fixing-a-cut-matters) also gives a failure of the coordinate invariance claim in arbitrary sections of the same metric.

## Checks and context

- [Dunajski–Lucietti](https://arxiv.org/abs/2306.17512) give the intrinsic field and scale. [Chruściel, Proposition 3.1 and Theorem 1.3](https://arxiv.org/abs/2612.43415) concern the affine slicing and the stationary generator jets. The question here is invariance under the additional intrinsic field when its flow need not be in the closure of the stationary section flow.
- [Li–Lucietti, (16), (22)](https://arxiv.org/abs/1509.03469), [Fontanella–Gutowski, §2](https://arxiv.org/abs/1610.09949), [Kolanowski–Lewandowski–Szereszewski](https://arxiv.org/abs/1907.00955), and [Katona–Lucietti, §3 and Appendix A](https://arxiv.org/abs/2309.04238) treat transverse equations, gauge and elliptic restrictions. The first-order equation provides a sign check. Here the conjugated family at all orders splits into a fixed symmetric elliptic operator, a real scalar and a multiple of the intrinsic Lie derivative.
- Compare the self-adjoint angular spin-two equation in [Durkee–Reall, (2.20)](https://arxiv.org/abs/1012.4805). The argument here works directly with the metric, including first-order variations invisible to the second radial derivative and without a reconstruction assumption for decoupled curvature perturbations.
- [Colling, §5 after (5.9)](https://arxiv.org/abs/2512.10200) discusses first transverse invariance in connection with a question about a doubly degenerate horizon scalar. The argument here does not require a sign for $c$ but does not infer constancy of that further scalar. See also the outlook in [Kamiński–Szereszewski, §7](https://arxiv.org/abs/2608.30759).
- [Intrinsic.lean](Intrinsic.lean) verifies the scalar and two-form cancellations, the finite-frame product rule identity for the formal adjoint, and the norm and kernel argument for arbitrary commuting symmetric and skew linear maps on a real inner product space. The geometric identification and analysis are paper proofs.
- [check.py](check.py) independently varies the full spacetime Ricci tensor at exact sample two-jets in dimensions four, five and six, leaving $j$ symbolic. It checks the radial, mixed and angular equations, trace and conjugation. These pointwise tests supplement the general calculation.
