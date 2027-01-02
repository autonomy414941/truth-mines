# Latitude rigidity of rotating charged horizon data

For a stable axisymmetric horizon, a small area–angular momentum–charge deficit controls the entire latitude profile. The error in the squared orbit radius is **relative to the orbit scale**, uniformly up to either pole. The estimate couples the metric, cumulative angular momentum and both electromagnetic potentials at each latitude.

This is a theorem on the reduced horizon stability problem. It applies componentwise and requires no extension of a rotation off the surface. It supplies no spacetime existence or uniqueness assertion.

## Statement and conventions

Use [Gabach Clément, Jaramillo and Reiris](https://arxiv.org/pdf/1207.6761), equations (12), (14)–(20). Let $R^2=A/(4\pi)$, $x=-\cos\theta$. In units of $R$ write the intrinsic metric as
$dx^2/F + F d\phi^2$, so $F=\eta/R^2$. Set
$E=\psi/R$, $B=-\chi/R$, $J=\omega/(2R^2)$ and
$\mathrm{rot}=d\widetilde\omega/dx$ in the notation of that paper.
Thus $J'=F\,\mathrm{rot}+BE'-EB'$, where prime denotes $d/dx$.
This choice of magnetic sign is relevant to the cross terms below. Center each potential by opposite endpoint values. Write
$Z=E+iB$, $Q=Z(1)$, $q=|Q|^2$, $j=J(1)=8\pi J_{\rm phys}/A$.

The unit polar slopes of the orbit radius in arclength are $p(-1)=1,p(1)=-1$ for $p=F'/2$. The Gauss curvature in these units is $-p'$. The axial connection component has magnitude $|F\,\mathrm{rot}|$ in the azimuthal coordinate. Hence the stability form divided by $2\pi$ is

$$
\int_{-1}^1 F u'^2-(p'+F\,\mathrm{rot}^2+|Z'|^2)u^2\,dx\ge0 .
$$

Use smooth profiles up to the endpoints, extendible to the real line. Continuous, piecewise $C^1$ tests with one join are admissible by smoothing that join in $H^1$. The formal statement starts with this variational problem. The conversion from the geometric conventions above is explanatory.

Put
$t=(1-x^2)/(1+x^2)$, $k=2x/(1+x^2)$, $H=1+tq$,
$I=\operatorname{Im}(\bar Q Z)$, $X=F+|Z-kQ|^2+t^2q$.
At **every** $-1<x<1$ we prove

$$
H\left[(X-2t)^2+4(J-k(j-I))^2\right]+4t|HZ-(k+itj)Q|^2
\le 4t^2(1-j^2-q^2).
$$

In vacuum this reads
$(F/(2t)-1)^2+((J-kj)/t)^2\le 1-j^2$.
In particular the metric is uniformly pinched between multiples of the equal-area extreme Kerr metric, with factors tending to one even on caps shrinking arbitrarily fast. For nonzero charge the formula controls the complex potential error at scale $\sqrt t$ and the coupled metric and twist errors at scale $t$. At equality of the global area bound it fixes the whole profile algebraically, including $F=2t/H$.

## Prior work and argument

[Gabach Clément and Reiris](https://arxiv.org/pdf/1306.1019), Theorems 4–5, give interior near-extreme convergence, a region in the potential plane and a two-point hyperbolic distance estimate. Their (25) removes polar caps, and (27) does not prescribe the latitude of a point on the curve. The new estimate has no polar cutoff or unspecified modulus and also includes electromagnetic data. [Nasser](https://doi.org/10.5281/zenodo.25050650), §3, gives a global deficit identity and equality rigidity with a single probe. We use the same underlying square completions with independently optimized probes on the two caps. A global estimate obtained by setting the cosmological constant to zero is not claimed as new.

On each side of $c$ use $w=1+(a+ib)(x-c)$ and test with $|w|$ (the signed affine function when $b=0$). The two tests agree at the join. The metric square uses $|w|^2(|w'|^2-(|w|')^2)=b^2$. Bound the energy of $(wZ)'$ below by its chord energy, equivalently by completing squares with the real and imaginary parts of its average. This gives the endpoint primitive in [Proof/Cap.lean](Proof/Cap.lean). Minimizing over the two complex slopes independently, with cancellation of the $p(c)$ terms, yields

$$
(1-c)^2[(F+|Z+Q|^2)^2+4(j+J-I)^2]+
(1+c)^2[(F+|Z-Q|^2)^2+4(j-J-I)^2]\le 8F(1-c^2).
$$

Completing squares using $k^2+t^2=1$ gives the result. The charged round extremal sphere is checked separately as an inhabitant of the hypotheses.

## Files and verification

- [Statement.lean](Statement.lean): `module` specification defining `Data`, `energy`, `Stable`, and `Claim.latitude_rigidity`.
- [Proof/Cap.lean](Proof/Cap.lean): `module` proof constructing the cap probe and endpoint primitive (`flux`, `cap`).
- [Proof/Split.lean](Proof/Split.lean): `module` proof optimizing the two-cap split (`split_bound`), completing the square (`latitude_rigidity_proof`), and checking non-vacuity (`round`, `nonvacuous`).
- [Theorem.lean](Theorem.lean): `module` gateway proving `latitude_rigidity : Claim.latitude_rigidity`.
- Landmark record: [landmarks/horizon-latitude-rigidity.json](../../../landmarks/horizon-latitude-rigidity.json).

To build and verify this concept from the repository root:

```bash
lake build TruthMines.Geometry.HorizonLatitudeRigidity.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Geometry/HorizonLatitudeRigidity/Statement.lean \
  TruthMines/Geometry/HorizonLatitudeRigidity/Theorem.lean \
  TruthMines/Geometry/HorizonLatitudeRigidity/Proof/Cap.lean \
  TruthMines/Geometry/HorizonLatitudeRigidity/Proof/Split.lean
python3 tools/check_concepts.py
```
