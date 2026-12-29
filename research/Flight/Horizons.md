# Which ends occur for smooth black holes

Use the smooth five-dimensional one-end $I^+$-regular stationary asymptotically flat vacuum setting, with compact future horizon cuts and the end conditions of [the theorem](README.md). Write $D$ for the open domain of outer communications and $T$ for the complete future stationary field. Rotation means that on some future horizon component the induced field on the space of generators is nonzero as a field. We use vacuum in a neighborhood of the horizons as well.

By [Chruściel–Costa, Definition 1.1 and Theorems 4.5, 4.11](https://arxiv.org/abs/0806.0016) we have a smooth spacelike stationary splitting, including the compact cuts, and smooth nonexpanding future horizons. One can restrict the ambient spacetime to $I^+(M_{\rm ext})$ for these assertions. This retains $D$ and the future horizon pieces of interest. The horizon expansion vanishes by the area argument in the proof of Theorem 4.11, hence the shear vanishes by vacuum Raychaudhuri. The section is spacelike up to its boundary and transverse to $T$ there by the product splitting. Thus the time differential is temporal up to these cuts. Far out one uses the stationary end coordinates. We work with the spatial section compact apart from this end after adjoining the horizon boundary, as in the one-end hypothesis. The cuts have finitely many components and are orientable by simple connectedness of $D$ and two-sidedness. All arguments below are per component.

## 1. The cut admits a metric of positive scalar curvature

This is the usual horizon topology conclusion. We include the outermost argument since it must apply to each component separately, including a component surrounded by an ergoregion.

Work on the stationary slice at time zero. A cut is a marginally outer trapped surface (MOTS), since the future outward null normal generates the nonexpanding horizon. Here the spatial normal points toward $D$. Indeed a past null transverse vector normal to the cut, pointing into $D$, has outward spatial part. The future horizon generator is the other null line in the normal plane and hence is future outward. The slice can be smoothly extended locally across this cut to apply initial-data results.

In a small outer collar there is no smooth closed graph over the cut with outward future expansion everywhere nonpositive. Suppose there were such a surface $B$. From $B$ minimize the time of arrival at a sufficiently large stationary end cylinder. Arrival is possible by the definition of $D$. A first arrival exists by global hyperbolicity applied to the compact starting surface and a compact piece of the terminal cylinder. It is a future null geodesic orthogonal to $B$ and to the terminal time cut, since a timelike arrival permits an earlier one. Orthogonality follows by varying the endpoints along the respective cuts and testing the first or last short chord. It hits the end cylinder from inside, so its final expansion as the outward normal to the large sphere is strictly positive. In particular the normal is transverse there, by the end estimates, and its conserved energy $-g(T,k)$ is strictly positive for an affine future tangent $k$.

At the initial point write $N$ for the future unit normal of the time slice, $\nu$ for the outer unit spatial normal of $B$, and $T=A N+\beta$ with $A>0$ and $\beta$ spatial. If $k=a(N-\nu)$ for $a>0$ then
$$
 -g(T,k)=a(A+\langle\beta,\nu\rangle)>0,\qquad
 \langle k-dt(k)T,\nu\rangle=-a(1+\langle\beta,\nu\rangle/A)<0 .
$$
Thus the **stationary projection** of the ray initially runs inward even when $T$ is spacelike. In order to reach infinity its projection must meet $B$ again. The part between the horizon cut and the graph has no other exit in the open spatial section. Translating the remaining path back to start on $B$ at time zero would give an earlier arrival. Therefore $k=a(N+\nu)$.

The parallel-screen index comparison of [Index §1](Index.md#1-expansion-of-an-arrival-level) now applies directly with initial surface $B$ and terminal sphere. The initial second form uses $k$ as the normal on $B$, with no support error. It gives
$$
                    \theta_B(k)\ \ge\ \theta_{\rm sphere}(k)>0 ,
$$
a contradiction. Only the sign of the expansion is used, unchanged by positive rescaling of the normal.

Apply [Galloway, Theorems 3.1–3.2 and the closing remark](https://arxiv.org/abs/1712.02247). More precisely the exclusion of graphs just proved suffices in that proof. The first stability test is a deformation by the positive principal eigenfunction. If the cut admitted no metric of positive scalar curvature, Lemma 2.2 there would give principal eigenvalue zero and Lemma 2.3 a local constant-expansion foliation. All sufficiently near outer leaves are graphs, and Theorem 3.1 uses only their nonnegative expansion to show their expansion is zero. This again contradicts the graph exclusion. The initial-data dominant energy condition holds by vacuum.

In particular the original section metric cannot be flat. A compact flat three-manifold has a finite torus cover by Bieberbach's theorem, and a metric of positive scalar curvature would lift to the torus, contrary to the torus theorem of Schoen–Yau or Gromov–Lawson. The conclusion also holds for any other smooth spacelike generator cut, since these cuts are diffeomorphic.

## 2. Nonzero mean surface gravity

Use the stationary null coordinates on a component in [Preparation](../DegenerateCollar/Preparation.md). Thus the cut label $u$ has $Tu=1$, the future generator $n$ has $nu=1$, and $S=T-n$ acts by isometries of the compact section. Write $\nabla_n n=\alpha n$ and let $\kappa$ be the section average of $\alpha$. Assume first $\kappa\ne0$.

The first horizon equation $d\alpha=-\mathcal L_S\omega$ gives $Sf=\alpha-\kappa$ for a solution of $\Delta f=-\operatorname{div}\omega$, by taking the divergence and using the mean. For a function extended by stationarity, $n$ acts as $-S$ on the horizon. Put
$$
 h=\int_0^\infty |\kappa|e^{-|\kappa|\tau}
       (e^{-f}\circ\Phi^S_{\operatorname{sign}(\kappa)\tau})\,d\tau ,
 \qquad p=e^f h .
$$
The integral is smooth and positive by the compact isometry group. Integration by parts gives $(\kappa-S)h=\kappa e^{-f}$, hence $-Sp+\alpha p=\kappa$. Therefore $V=p n$ is future directed, $[T,V]=0$ and $\nabla_V V=\kappa V$. Compare the constant-gravity normalization in [Hollands–Ishibashi–Wald](https://arxiv.org/abs/gr-qc/0605106).

In the original Gaussian null coordinates with $g(n,\partial_r)=1$ and $r>0$ toward the exterior, set $z=p r$, extending $p$ constantly along the transverse lines. Then $Tz=0$, $\nabla z=V$ at the horizon and
$$
                       |dz|_g^2=2\kappa z+O(z^2).
$$
Indeed $d|dz|^2=2(\nabla_{\nabla z}\nabla z)^\flat$ there. If $\kappa<0$, $\nabla z$ would be future timelike in a small positive collar, uniformly by stationarity and compactness. No future timelike path starting there could reach the outer edge of the collar, contradicting membership in $D$. Thus $\kappa>0$.

By [Petersen, Theorem 1.23](https://arxiv.org/abs/1903.09135) the field $V$ extends to a Killing field $U$ commuting with $T$ on a stationary exterior collar. To apply this component by component, use the proof on pp. 44–45 there. The transverse immersion on a uniform interval uses only the chosen compact cut, complete stationary translations and the splitting on the exterior. Take the quotient of its pullback by unit stationary translations. Its compact totally geodesic null hypersurface has the descended generator $V$ with constant nonzero gravity. The null-time construction and Theorem 1.4 there give the Killing extension commuting with translation as in that proof. Lifting and restricting to the injective exterior collar requires no surface gravity hypothesis on other components.

Since $d(g(U,U))=-2(\nabla_U U)^\flat$ we have
$$
                   g(U,U)=-2\kappa z+O(z^2).
$$
All sufficiently small positive levels of $z$ are timelike cylinders and have neighborhoods where $U$ is timelike. Local vacuum analyticity in adapted coordinates and local extension of analytic Killing fields give locally constant dimension of the germs commuting with $T$, as in [Deformation §2](../TimelikeTubes/Deformation.md#2-tube-lemma). If the component rotates, $U$ is independent of $T$ as a germ on its connected collar, since they are independent somewhere on the horizon. In particular the regular marking assumption holds at each nonzero-mean end.

## 3. Zero mean surface gravity

For $\kappa=0$ use [Preparation](../DegenerateCollar/Preparation.md), including the affine cuts, smooth jet induction and normalization by the intrinsic field. The gradient case would force the cut metric to be Ricci-flat, hence flat in dimension three. This is excluded by §1. The resulting coefficients give exactly (1) of [Degenerate ends](DegenerateEnds.md#1-assumptions-and-a-global-conclusion), with $c>0$. The orientation of the transverse coordinate follows from its positive pairing with the future generator. The difference between the new and the splitting time is a stationary smooth function up to the compact cut, and is bounded there. The same computation applies if $S$ vanishes identically, when the generator already agrees with $T$ and the affine normalization is immediate.

Thus other zero-mean ends can be retained without extending a generator on them. At a rotating zero-mean end, a commuting extension of the normalized generator provides the prescribed field of [Degenerate ends](DegenerateEnds.md). It is independent as a germ throughout its collar by Killing transport. No control of other germs on that collar is needed.
