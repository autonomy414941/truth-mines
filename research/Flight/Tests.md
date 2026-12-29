# Tests of the signs and compactness hypotheses

[VolumeGrowth.lean](VolumeGrowth.lean) proves the screen trace inequality for a real symmetric $3\times3$ matrix and the scalar differential comparison in dimension five. For $w=1+Ct$, expansion $\theta$ and positive Jacobi determinant $J$, one has
$$
 \frac{d}{dt}(w^2\theta-3Cw)\le-\tfrac13(w\theta-3C)^2 .
$$
Starting from $\theta(0)\le3C$ gives $w\theta\le3C$, hence $(J/w^3)'\le0$. This is proved by the mean value theorem on each closed pre-focal interval. The Jacobi and Ricci identities giving the hypotheses, focal point argument, and passage to a possibly focal endpoint are paper arguments in [Index](Index.md). The estimate is sharp for expanding light spheres in Minkowski space. Inward normals to a sphere give a test of the interval restriction. They reconverge at the center, and the absolute determinant eventually grows beyond one although the initial expansion is negative.

[The exact checks](check.py) use Python 3 and SymPy, including a full screen matrix and the changes of normalizations. The null graph test uses
$$
 -dr^2+(1+r-x)^2 dx^2+(2+r)^2(dy^2+dz^2)+(3+x)^2dw^2,\qquad b=x .
$$
Here $\partial_r|d(b-r)|^2=-2$ on the graph. This checks the correction term in the divergence identity where a purely eikonal extension away from the graph would miss a sign error. This auxiliary metric only tests the identity. The constant-angular-data collar in the script tests the radial square completion, density and logarithm with a nonconstant transverse metric. The two metrics need not satisfy vacuum.

## A flat incomplete example

It is tempting to replace the arrival comparison by a statement that a stationary null boundary has a favorable expansion by Raychaudhuri. A finite affine endpoint is a problem for that route. In five dimensions take the flat metric
$$
                  -2\,dU\,dV+dx^2+dy^2+dz^2,\qquad U>0 ,
$$
with $z$ a circle coordinate and future toward decreasing $U$ and increasing $V$. The Killing field
$T=-U\partial_U+V\partial_V+a\partial_z$, $a\ne0$, preserves the null hypersurface
$$
                 F=V-\frac{x^2+y^2}{2U}=0 .
$$
Indeed $TF=F$ and $|dF|^2=0$. Its future affine normal has expansion $\Box F=-2/U$. On $V=x=y=0$ the generator $-\partial_U$ has zero stationary energy, finite affine length to the missing $U=0$, and no conjugate pair. With $t=-\log U$, $\rho=UV$ and $\zeta=z-at$, the metric becomes
$$
 2\,dt\,d\rho+2\rho\,dt^2+dx^2+dy^2+(d\zeta+a\,dt)^2 .
$$
Thus $T=\partial_t$ and the generator is spatially confined in these coordinates. There is a smooth temporal stationary coordinate $t-\epsilon\rho$ in any fixed bounded strip for small $\epsilon>0$. In particular a compact spatial orbit closure and a stationary temporal splitting near it do not suffice for affine completeness.

This model has no black-hole claim. Every future timelike curve satisfies $d\rho/dt\le-\rho$. A curve crossing from $\rho>0$ to $\rho<0$ cannot return. One cannot supply the two-sided end access used in the proof across this barrier. The normal flow in [Volume](Volume.md) is used only on its actual open domain of definition, for finite minimizing arcs of stationary energy of absolute value one. No assertion about expansion of the boundary of the visited set is needed.
