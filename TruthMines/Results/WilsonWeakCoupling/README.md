# A weak-coupling gap bound for the periodic SU(2) Wilson transfer

[Gap.lean](Gap.lean) proves `weak_coupling_gap`. Take the isotropic
four-dimensional Wilson action with plaquette cost
$\beta(1-\operatorname{Re}\operatorname{Tr}(U_p)/2)$ and a periodic
spatial cube of side $L$. The physical transfer operator has a unit
vacuum with eigenvalue $v>0$. On its orthogonal complement,

$$
0 \le T/v \le 1-\exp(-10^{37} L^3\sqrt{\beta})
\qquad (L\ge 1,\ \beta\ge 1)
$$

in the sense of spectral inclusion. The operator in the statement is
the original `spatialPhysicalWilsonTransfer`. The complement includes
all momenta and all electric flux sectors.

## Why the exponent matters

On the same cube the general slab estimate gives $\lambda/v\le
\tanh(3L^3\beta)$, see [FixedBox.lean](../../Core/MeasureTheory/GaugeTheory/WilsonThermal/FixedBox.lean)
and [Eriksson, Theorem 5.1](https://doi.org/10.5281/zenodo.24644542).
That estimate works with arbitrary positive spatial weights.
Using the geometry of the actual spatial Wilson action brings the
cost in the logarithm of the inverse relative gap down from order
$L^3\beta$ to order $L^3\sqrt{\beta}$. The explicit constant is very
large. This improves the weak-coupling order and gives no useful
numerical crossover at ordinary couplings.

For context, [Koller and van Baal, Eq. (6.1)](https://www.lorentz.leidenuniv.nl/research/vanbaal/DECEASED/HOME/JOUR/NPB302_1.pdf#page=32)
obtain small-volume electric-flux splitting with an exponential in
$1/g$ in a semiclassical continuum calculation. The theorem here is
one-sided, in lattice units with a bare coupling. It establishes
neither a matching upper bound nor a tunnelling coefficient. The
bound goes to zero as $L$ grows and gives no continuum mass gap.

## Proof guide

Write $s=\sqrt{\beta}$, $V=L^3$, and let $b$ be the Haar mass of a
box of $3V$ links with chord radius $4/s$ per link on the unit
quaternions.

1. [Gauss](Gauss.lean), [Mode](Mode.lean) and
   [Saturation](Saturation.lean) turn physical eigenvectors into
   continuous eigenfunctions of the temporal-gauge integral operator
   $K$. The modulus of the top eigenfunction satisfies $KA\ge vA$.
   The operator norm on gauge-invariant states forces equality in
   $L^2$, hence everywhere. Strict positivity then follows.
2. [LinkMass](LinkMass.lean) and [Row](Row.lean) use the single-link
   Wilson integral to bound $K1$ by $b\exp(t-E/2)$, where
   $t=6144 V$ and $E$ is the spatial action including $\beta$.
   On the identity box each kernel value is at least $\exp(-t)$,
   giving $v\ge b\exp(-t)$. Thus $K1>b\exp(-t)/4$ forces $E\le
   30000 V$. This only selects rows for a kernel lower bound. No
   configurations are removed from the theory.
3. [Initial](Initial.lean) proves `near_flat`. A field in those rows
   has total squared link distance $O(V/s)$ from a gauge transform
   of constant commuting links. The construction smooths frames
   along the three coordinate directions. It uses strips of width
   comparable to $\min(L,\sqrt{s})$. In a short box,
   [Anchor](Anchor.lean) and [Commuting](Commuting.lean) control the
   three holonomies at a common site. In each pass a single auxiliary
   quaternion controls the normalization error at every site via
   an integrable majorant on the three-sphere
   ([Average](Average.lean), [Pass](Pass.lean)).
4. [Path](Path.lean), [Energy](Energy.lean) and [Entry](Entry.lean)
   pay $O(Vs)$ in action to reach that flat orbit in one step.
   A path through exactly flat fields reaches the identity in
   $\lceil s\rceil$ further steps, with cost $O(V)$ at each step
   even in the surrounding boxes.
5. [Paths](Paths.lean) joins two such paths at the identity box.
   [Signs](Signs.lean) and [Separation](Separation.lean) localize the
   sign parts of any near-top real eigenfunction on the selected rows
   and pair the resulting lower bound with the vacuum.
   [Criterion](Criterion.lean) cancels the repeated factors of $b$
   against the upper bound on $v$ in the relative estimate. Only
   two extra factors of $b$ remain, independent of path length.
