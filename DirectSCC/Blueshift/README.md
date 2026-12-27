# From a noncompact initial past to an infinite optical integral

Research backup for the 4D vacuum strong cosmic censorship problem.
The input in this directory is the unaltered development predicate in
[the frozen statement](../../Anchor.lean). The main declarations are
in [Development](Development.lean) and [Alternative](Alternative.lean).

## Result

Let $x:(0,1)\to M$ be any smooth future timelike observer. If its causal
past on the marked Cauchy surface is not contained in a compact set,
there is an asymptotically flat end with unbounded reception. On a final
interval let $R(t)$ be the largest Euclidean radius of an emitter in
this end causally visible from $x(t)$. There is an affine future null
ray from each outermost emitter to $x(t)$. For an affine tangent $k$,
write $e=-g(k(0),n)$ at emission and $E=-g(k(1),\dot x(t))$ at reception,
where $n$ is the future unit normal. On each sufficiently late time
interval $(s,1)$, every real majorant $H$ of $E/(eR)$ even for just one
choice of outermost ray almost everywhere satisfies
$\int_s^1 H^+\,dt=\infty$. The formal integral is the nonnegative lower
Lebesgue integral. No regularity of the choice of ray is imposed.

For data in the exact bad set, the implication applies to the lifted
exit test and to the family of vertical observers in a weak extension
collar. Every nonempty open label patch has a smaller nonempty open patch
on which either all the initial pasts lie in a single compact set or
the divergent integral occurs on a dense $G_\delta$ for one fixed end.

## Argument

1. Compactness of the intersection of the causal past of each event with
   the Cauchy surface and the end escape condition give actual maximum
   radii. Openness of chronological access makes each maximum a null
   contact. Neither smooth dependence of maximizers nor absence of cut
   points is needed.
2. Vary the emitted point in direction $w$ and the reception time with
   derivative $-c$. Strict inequality $P(w)>cE$, for the initial
   covector $P(w)=g(k(0),dF_z w)$, ensures access after small positive
   variations. The two-point world function in convex normal regions
   and a partition along the ray prove this for the whole segment.
3. The function $f=\log R^2$ is nondecreasing. At a maximum the covector
   is inward normal. In particular $-P(z)\ge eR/2$ by the asymptotic
   spatial norm estimate. At differentiability times simultaneous
   variations of both signs give $f'(-P(z))=2E$ on **every** maximizing
   ray. Thus $f'\le 4E/(eR)$ almost everywhere.
4. Inward variations give a finite upper left slope at every time.
   On a late interval partition the times by integer bounds on their
   slopes to all earlier times. Each part is Lipschitz for $f$, so
   null sets have null image. First arrival at each sufficiently large
   level exists by compactness. A strict overshoot would violate the
   left slope bound. The one-dimensional area formula on the
   differentiability set now gives $\int_s^1 f'\,dt=\infty$.
5. The set of labels receiving signals beyond any radius is open by
   pushing the observer forward. Shrink the patch once per end. Either
   each end is uniformly bounded or some end has dense access above
   every integer threshold. Apply Baire in the Euclidean label space.

## Scope

This does not give a lower bound on gravitational radiation or an
initial-data genericity theorem. A dense $G_\delta$ can have zero
volume. A singular gain alone cannot force a singular metric. The
[checks](checks.py) test these gaps, including a calculation on the
rotation axis of exact Kerr. They make no assertion of global optimality
for those axial signals.

Run the two existing bridge and flow checks with the frozen statement
and their imports built, then [the optical check](../blue-check.sh).
The driver compiles the files in dependency order and checks the axiom
dependencies of the principal declarations. The separate Python
checks require SymPy.
