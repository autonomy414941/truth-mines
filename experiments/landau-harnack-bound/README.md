# Landau's constant exceeds 0.51025

**Theorem.** Every holomorphic function on the unit disk with $f'(0)=1$ has a disk of radius greater than 0.51025 in its image. For the locally univalent Bloch constant and Landau's constant,
$$
  L\ \ge B_\infty\ >\frac{2041}{4000}=0.51025.
$$
The proof extends the derivative estimates in Wikström's published certificate from its last sampled annulus to the boundary of the unit disk. The weakest radius in the original certificate is approximately 0.5100305329006052. [Paper, Theorem 1.1 and Table 1](https://arxiv.org/html/2609.23236v1) · [Certificate archive](https://doi.org/10.5281/zenodo.22849858)

## Normalization and a monotone quantity

Write $r(f)$ for the supremum of the radii of disks supporting a single-valued inverse branch of $f$. By Wikström's Lemma 2.1, $B_\infty=\inf r(f)$ over locally univalent holomorphic functions on the unit disk with $f(0)=0,\ f'(0)=1$ and $(1-|z|^2)|f'(z)|\le1$. The same lemma gives $B_\infty\le L$, where $L$ concerns disks contained in the image of an arbitrary normalized holomorphic function. Fix such a locally univalent $f$ and choose $g=\log f'$ with $g(0)=0$. The norm bound gives $\Re g(z)\le-\log(1-|z|^2)=O(|z|^2)$, hence $g'(0)=0$. We may use the coefficient normalization of the finite cover, since the simultaneous rotations of source and target used there preserve these hypotheses and $r(f)$. [Wikström, Section 2](https://arxiv.org/html/2609.23236v1#S2)

For each fixed source angle $\phi$, define on $\Re w>0$
$$
 U_\phi(w)=2\log|1+w|-\Re g\!\left(e^{i\phi}\frac{w}{1+w}\right).
$$
This function is harmonic and positive. Indeed, $1-|w/(1+w)|^2=(1+2\Re w)/|1+w|^2$ gives $U_\phi(w)\ge\log(1+2\Re w)>0$. For positive real $x<y$, the map $w\mapsto(w-x)/(w+x)$ carries the half-plane to the disk. The disk Harnack inequality gives $U_\phi(y)\le (y/x)U_\phi(x)$.

Put $x=r/(1-r)$ and $\ell(r)=e^{-2x}/(1-r)^2$. Then
$$
 h_\phi(x)=\frac{\log|f'(re^{i\phi})|-\log\ell(r)}{x}
           =2-\frac{U_\phi(x)}{x}
$$
is nondecreasing. The expansion at zero gives $h_\phi(0+)=0$, so $|f'|\ge\ell$ on each ray. The identity $\ell(r)\,dr=e^{-2x}\,dx$ gives total baseline radius $1/2$.

## What each certificate leaf implies on a straight source ray

Use the sources, image-angle bins $I_j$, and profile radii $\rho_j\ge1/2$ of Wikström's Definition 4.7 and Proposition 4.8. For a leaf with shift $\varepsilon$, let $b$ be the lower endpoint of its minimum shifted radius in the archive's shard logs. The coefficient caps restrict the leaf's coefficient box. Its radius is computed from the profiles by equation (31), implemented by the archived checker’s `disk_bound`. With $S_j\in[-1,1]$ an upper bound for the sine on $I_j$, set
$$
 D(t,\varepsilon,S)=\sqrt{t^2+\varepsilon^2-2t\varepsilon S}.
$$
For every bin, $b\le D(\rho_j,\varepsilon,S_j)\le\rho_j+\varepsilon$. Thus every profile has surplus at least $b-\varepsilon-1/2$. [Wikström, Sections 4.5–4.7](https://arxiv.org/html/2609.23236v1#S4)

We claim that for **each source angle** $\phi$,
$$
 \int_{1/10}^{7/10}\left(|f'(re^{i\phi})|-\ell(r)\right)\,dr
       \ \ge\ b-\varepsilon-\tfrac12. \tag{1}
$$
Choose an image bin $I_j$ containing the numerical angle $\phi$, with angles interpreted modulo $2\pi$. Every angular window used to certify a positive sectorial excess for that bin contains $I_j$, since it has the form $I_j+[-\beta,\beta]$, with $\beta\ge0$. A source whose window fails the containment test contributes zero. The radial estimates on a qualifying window hold at every angle in it, including the fixed angle $\phi$. The full-circle harmonic estimates also hold on this ray. Consequently the actual integral of $|f'|-\ell$ over each certified annulus bounds its assigned excess from above, including when the certificate takes the positive part of a difference of integrals. This uses $|f'|\ge\ell$ on the ray.

On an identical grid the same actual annular integral bounds the maximum over sources, annulus by annulus. The annuli have disjoint interiors, so these maxima may be added. For different grids the profile takes the maximum of valid totals. For a full-circle source the origin-centered profile in Definition 4.7 equals $1/2+\sum_k d^{\circ}_{\sigma,k}$. Its gains are on those same grid annuli. Below the first grid radius and above the last one every original profile uses only $\ell$. All 776 radial grids lie within $[1/10,7/10]$, as checked below. The left side of (1) therefore dominates $\rho_j-1/2$, which proves (1). The choice of bin here only indexes uniform derivative estimates. The inverse image of a radial segment may itself be curved. [Wikström, Corollary 4.2, equations (25)–(30) and Proposition 4.8](https://arxiv.org/html/2609.23236v1#S4)

## Extending the gain to the boundary

Let $a=1/9,\ X=7/3$ be the transformed endpoints of the certified annulus. For $0<s<2$ put
$$
 A(s)=\int_a^X e^{-2x}(e^{sx}-1)\,dx,\qquad
 J(s)=\int_X^\infty e^{-2x}(e^{sx}-1)\,dx
     =\frac{e^{-(2-s)X}}{2-s}-\frac{e^{-2X}}2.
$$
If $b-\varepsilon-1/2>A(s)$, then $h_\phi(X)>s$ for every $\phi$. Otherwise monotonicity on the offending ray would bound its integral in (1) by $A(s)$. Monotonicity on $[X,\infty)$ now gives the same pointwise envelope $|f'(re^{i\phi})|\ge\ell(r)e^{sx}$ at every angle for $r\ge7/10$.

Apply the escaping-path argument of Wikström's Lemma 4.1 and Corollary 4.2 to each previous radial lower estimate along an actual lift. Beyond $7/10$ replace the old baseline by this uniform envelope. An escaping lift crosses every intervening radius, and its arclength element dominates the absolute change in radius. Integrating first up to any radius less than one and then taking the limit adds $J(s)$ to every old profile, including each origin estimate. All terms charged from the previous certificate have radial support below this new integral. Applying the shifted-disk estimate (31) to the star-domain inverse branch of Lemma 4.6 therefore supplies a disk of radius at least $\min_j D(\rho_j+J(s),\varepsilon,S_j)$. [Wikström, Section 4](https://arxiv.org/html/2609.23236v1#S4)

The archive check gives $0\le\varepsilon=|\varepsilon|\le1/50$ for every leaf. For $t\ge1/2$,
$$
 \partial_t D=\frac{t-\varepsilon S}{D}\ \ge\sqrt{1-\varepsilon^2/t^2}\ >\frac{999}{1000}.
$$
Squaring the first inequality leaves the nonnegative difference $(t-\varepsilon S)^2-(1-\varepsilon^2/t^2)D^2=\varepsilon^2(S-\varepsilon/t)^2$. Hence the new disk radius is at least $b+(999/1000)J(s)$.

## Finite certificate

Of the 1,179 leaf boxes covering the normalized coefficient body, 1,095 already have $b>2041/4000$. For the others, the following terminating decimals are exact rational thresholds. Each row checks $A(s)<g_0$ and the final column is a strict lower bound on $b_0+(999/1000)J(s)$.

| Leaves | $b\ge b_0$ | $b-\varepsilon-1/2\ge g_0$ | $s$ | Shifted radius exceeds |
| ---: | ---: | ---: | ---: | ---: |
| 75 | 0.5100305 | 0.00564 | 0.023 | 0.510347120851 |
| 9 | 0.5100521 | 0.003409 | 0.0146 | 0.510250608418 |

The minimum of the 1,179 resulting lower bounds exceeds $2041/4000$. This uniform strict inequality survives taking the infimum over functions and proves the theorem.

## Reproduction

Download the original ZIP named `landau-certificate-051-1.0.0.zip` from the versioned deposit. Run the commands in this directory. The archive check in `verify.py` uses `hashlib.file_digest`, available in Python 3.11 and newer. [Archive, version 1.0.0](https://doi.org/10.5281/zenodo.22849858)

```sh
python3 verify.py
python3 verify.py --archive landau-certificate-051-1.0.0.zip
python3 -I independent.py --archive landau-certificate-051-1.0.0.zip
```

The scalar check uses rational upper and lower Taylor polynomials of degrees 64 and 65 for $e^{-x}$. Taylor's remainder has the required sign for all nonnegative arguments. With the archive, the verifier authenticates the ZIP and each source, reads the radial endpoints as exact binary rationals, matches the tree leaves to the 12 shard logs, subtracts the printed Arb error radii exactly, and checks the partition above. The upstream LP inequalities and coefficient cover enter as the certified inputs of Wikström's proof. The new checker verifies the extra hypotheses and the improved numerical conclusion.

The independently written checker uses range reduction, positive Taylor series and outward dyadic rounding, and also encloses the integrals by convex quadrature. It reads the certificate from the same pinned archive. Both implementations find 1,095 direct leaves and the same groups of 75 and nine. The independent reader checks all 17,852 stored radii. The pinned-archive run passed all 78 checks, including 39 negative controls. Its floating-point diagnostics are ancillary to the rational proof. A separate Claude Opus 5.5 manuscript review checked the use of the source angular windows, the radial support of the gains, the shifted disk calculation, and uniformity over the finite cover, and accepted the proof.

For a fresh replay of the upstream inputs, unpack the ZIP, install its pinned requirements and run these commands from the extracted `landau-certificate-051` directory. The first command checks the aggregate. The remaining commands recompute LP duals at the weakest leaf of each of the three groups. Their enclosures agreed with the archived entries. Omitting the shard option requests a fresh replay of the complete original cover.

```sh
checker=certificate-051-checker/certify_landau_box_cover.py
manifest=landau-cover-split-051-caps.json
python3 "$checker" aggregate "$manifest" --dps 80 --shard-logs split-051-verification/shard051-*.json
python3 "$checker" verify "$manifest" --dps 80 --shard 88/1179
python3 "$checker" verify "$manifest" --dps 80 --shard 44/1179
python3 "$checker" verify "$manifest" --dps 80 --shard 98/1179
```

## Literature comparison

Wikström proved $L\ge B_\infty>0.51003$ using certified coefficient boxes, per-annulus derivative estimates, and displaced disks. The smallest radius is displayed truncated in Table 1. The enclosure in the introduction is centered at 0.5100305329006052049176652 with radius at most $4.18\cdot10^{-26}$. Thus 0.51025 exceeds even the unrounded center by more than 0.000219467. The new analytic step propagates the gain on each fixed source ray past the outermost certified annulus. It uses the same normalized class and the same finite cover. [Wikström, paper and Table 1](https://arxiv.org/html/2609.23236v1) · [Wikström, certificate archive](https://doi.org/10.5281/zenodo.22849858)

The deposit *Finite Windows for Landau's Constant* gives a finite-window characterization. We found no higher numerical lower bound there. Ransford's November paper treats Landau's theorem for algebroid multifunctions. Wikström's separate result on the univalent Bloch–Landau constant concerns the globally univalent class. The literature search located no earlier strict bound of 0.51025 for the classical Landau constant. [Finite Windows](https://doi.org/10.5281/zenodo.24674752) · [Ransford](https://arxiv.org/abs/2611.35192) · [Wikström, univalent constant](https://arxiv.org/abs/2610.34580)
