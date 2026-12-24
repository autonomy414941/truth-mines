# Geroch topological splitting and homeomorphism of Cauchy hypersurfaces

Classical target: [Minguzzi and Sánchez, *The causal hierarchy of
spacetimes* (2008), Theorem 3.75(ii)](https://arxiv.org/abs/gr-qc/0609119).

The main interface [`globallyHyperbolic_topological_splitting`](Geroch.lean)
proves the topological splitting assertion on every nonempty
second-countable smooth time-oriented Lorentzian manifold satisfying
traditional global hyperbolicity (strong causality and compact causal
diamonds, as in the existing Cauchy-time interface; the cited
Definition 3.70 instead uses causality and compact diamonds). One actual continuous surjective
time is strictly increasing on all distinct native causal pairs. Its
zero level is closed, acausal, a Cauchy set in the original smooth
timelike crossing definition, and a genuine locally Lipschitz
hypersurface. A homeomorphism from the real line times this
hypersurface onto the actual manifold has that same time as its
first coordinate. More generally every native achronal Cauchy set
admits the product homeomorphism with the same time coordinate,
and any two such sections are homeomorphic in their actual subspace
topologies.

## Construction

* [TimelikeField](TimelikeField.lean): the true future timelike cone
  of the original continuous time orientation is convex in each
  tangent fiber. Actual constant chart fields give smooth local
  selections. Mathlib's smooth convex bundle selection produces
  one globally smooth future timelike tangent field. The established
  intrinsic maximal-flow theorem constructs its real manifold flow.
* [TimelikeOrbits](TimelikeOrbits.lean): all actual maximal time
  curves are smooth strictly future timelike. If a parameter end
  had a limit event, choose a small positive (or negative at the
  past end) time whose slice is defined in an open neighborhood
  of this limit. Eventually shifted orbit parameters are in the
  true maximal domain and tend to the same end as the original
  parameters. Continuity of the time slice and uniqueness of
  limits would make the limit event fixed by a nonzero timelike
  translation, contradicting strong causality. This handles finite
  and infinite parameter endpoints in one argument, without
  assuming complete vector fields. The original native Cauchy
  condition now supplies a unique intersection parameter on
  every orbit.
* [CauchySections](CauchySections.lean): projecting to an achronal
  Cauchy section is continuous. Two orbit parameters bracketing
  an intersection are strictly chronological before and after its
  point. Openness of chronology preserves these inequalities for
  nearby starting events; achronality forbids the new intersection
  from escaping either bracket. Unique intersection and the real
  maximal-flow composition law make projection independent of
  the starting event on its orbit. These projections are mutually
  inverse homeomorphisms between actual Cauchy sections.
* [TimeLevels](TimeLevels.lean): the already established continuous
  Cauchy time gives an actual unique intersection at every real
  level on every orbit. Strict inequalities at two bracketing
  parameters persist under simultaneous changes of initial event
  and target level by joint flow continuity and Cauchy time
  continuity. Hence the intersection parameter and event are
  jointly continuous. Map a pair (real time, event on a Cauchy
  section) to this level intersection of its orbit. The inverse
  sends any manifold event to (its actual time, its section
  intersection), with continuity and both inverse laws proved.
* [Geroch](Geroch.lean): construct the smooth timelike maximal
  flow and continuous Cauchy time, and instantiate the preceding
  homeomorphisms for the zero level and arbitrary native achronal
  Cauchy sections. The zero-level hypersurface charts come
  directly from the established Cauchy-time level theorem.

The argument uses the native piecewise smooth causal relation and
the existing native smooth-timelike Cauchy crossing definition
with explicit achronality. Every Cauchy hypersurface in the source's
Definition 3.74(i) is achronal and satisfies the smooth-timelike
crossing condition. It does not assume completeness of a
smooth vector field, a product spacetime, or smoothness of the
Cauchy time. The converse global-hyperbolicity characterization,
automatic achronality from the smooth-timelike crossing definition
alone, and smooth temporal orthogonal splitting are not asserted.
