# Checks on the supercritical calculation

## Sign conventions

Use the balanced extremal parameters of [Coordinates](Coordinates.md). For the original angular orders there, writing
$$
        l=q-\frac{1+a^2}{2a} k,\qquad m=-\Omega_\psi q ,
$$
the singular terms of $\mathcal Y/d^3$ are exactly
$$
       -\frac{4 q^2}{d^2 t^2}
       +\frac{4 k q}{d t}-\frac{8 a^3 q^2}{d^3 t}.
$$
For example at the scale $R^2=2$ in Durkee, $\Omega_\psi=(1-a)/(2(1+a))$, and the future choice in (6) has
$$
       a_0=-\frac4{(1-a)^2},\qquad
       a_1=-\frac{4a(1+a^2)}{(1-a)^2d},\qquad b^\phi=1 .
$$
Thus $2/(d\Omega_\psi)=-a_0>0$. The leading singular terms cancel with those of the radial square in (7). In particular the coefficient $-2e^\sigma mn/c$ in the angular form has the **opposite** sign to the corresponding leading term in (19) of [Estimate](Estimate.md). Ignoring that change, or reversing the retarded and advanced charts, would change the prescribed sector.

The sector is nonempty in an actual ring frequency lattice. At $a=1/3$ the angular ratio is $5/3$. Take $k=3j^2$ and $l=1-5j^2$ for positive integers $j$. Then $m=-\Omega_\psi$, $n=3j^2$. At $w=1/j$ the three sizes $\chi^2$, $|\chi n|$, $w^2 n^2$ have orders $j^2,j^3,j^2$, respectively. Thus this sector cannot simply be discarded by positivity of (19). Nor is decay in it automatic from ordinary smooth flatness. For example choose a subsequence $j=2^i$, start at $i$ large, and take a sum of smooth disjoint bumps of fixed narrow width in $\sigma-\log j$, times the real parts of these characters, a fixed smooth invariant cutoff supported away from the axes, and amplitudes $e^{-j}$. Take the cutoff nonzero and the bump one at its center. In the $w$ variable all fixed derivatives grow by at most a fixed power of $j$ before the amplitude. The sum extends smoothly and flatly at zero. At the centers it fails (2) in the statement for every $A>0$, and it fails the radial decay in condition 2. This is a smooth test array, **not** a vacuum metric.

## Previous results

* The metric and zero-energy separation are [Pomeransky–Sen'kov](https://arxiv.org/abs/hep-th/0612005) and [Durkee](https://arxiv.org/abs/0812.0235), equations (1)–(4) and §3.2. The regular degenerate chart is [Chruściel–Cortier–García-Parrado](https://arxiv.org/abs/0911.0802), §4.1. Equations (4)–(5) of Coordinates give the special cancellation needed here directly from the separated symbol. The near-horizon string description and the ratio $4/3$ are discussed in [Examples](../DegenerateCollar/Examples.md).
* [Chruściel](https://arxiv.org/abs/2612.43415), Theorem 1.3, gives the smooth invariant jets for the affine generator. The intrinsic rotation on all jets and the self-adjoint tensor operator use [Zhou v2](https://arxiv.org/abs/2611.11495v2), §2, especially Lemma 2.2 and Proposition 2.4. The sign for the hyperbolic comparison in that paper differs from this Ricci-flat application. Smooth vanishing of the full difference is necessary here.
* [The strict rotation comparison](../Conic/README.md) applies once $K$ has been realized. It cannot be invoked with just $S$ beforehand because of (5) in Coordinates. The [critical result](../Critical/README.md) uses a first correction to a nonnegative form. The [dense calculation](../Dense/README.md) supplies the torus projection and the [logarithmic estimate](../LogarithmicContinuation/Cylinder.md) supplies the variance argument. The algebra in [the prescribed-shell problem](../../TruthMines/Results/FiveDimDegenerateHawkingRigidity/README.md) does not imply a one-sided sign for the full supercritical band. No previous local theorem is being used here to assume that the second rotation is an isometry off the horizon.

## Verification

[RingSign.lean](RingSign.lean) checks the numerator cancellation, actual differentiation and signs for
$$
       V(t)=\frac{h t^2}{(1-at)^2-a^2},
       \qquad h=\frac{a^2(1+a^2)^2}{4d},
$$
including the derivative of the rate at zero, and two scalar absorption inequalities. The [Python check](check.py) reuses the exact inverse and determinant check of [Rings](../TimelikeTubes/check.py). It tests (4)–(5), both derivatives and the three singular terms symbolically for general $a$. It separately builds the full orbit matrix from Durkee's metric at three rational pairs $(a,x)$, checks regularity of the change at zero radius by exact cancellations, verifies the future sign and compares the inverse contractions at three exterior points. Those finite tests check conventions only. Run it from this checkout with Python and SymPy. The geometric and PDE arguments are paper proofs.
