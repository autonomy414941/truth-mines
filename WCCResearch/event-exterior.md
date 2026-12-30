# From eventwise variation to the affine tests at the marked end

**Paper deductions for audit, 30 December 2026.** There are two different applications. The first is an unconditional consequence of [event variation](event-variation.md) and [moving histories](moving-histories.md) for the actual smooth vacuum developments. The second uses a separate optical theorem on a smooth exterior clock. The time function used by that theorem is not required to be a good competitor for the event cost.

## 1. Finite-affine families on the constraint manifold

Let $X$ parametrize a marked vacuum datum in the draft topology, an initial point $z\in\Sigma$, and a future null vector of unit initial energy. Use the common marked coordinates for the vector, or identify the bundle of choices with a fixed sphere by the positive square root of the initial metric. Write $\gamma_x$ for the future affine light ray with these initial values, $\sigma(x)$ for its maximal affine duration and
$$
    v(x,s)=\mathcal V_\Sigma(\gamma_x(s)),\qquad 0\le s<\sigma(x).
$$
This applies also to all the prescribed initial $T\pm N$ by restriction. The domain $\mathcal U$ of $(x,s)$ is relatively open and $v$ is upper semicontinuous there by smooth dependence on compact segments and [moving histories, (2)](moving-histories.md).

**Boundary divergence.** Whenever $(x_i,s_i)\in\mathcal U$ tends to $(x,s)$ with finite $s\ge\sigma(x)$,
$$
                         v(x_i,s_i)\longrightarrow\infty.           \tag{1}
$$
Indeed if a subsequence had bounded cost, the initial shadows of the terminal events would have bounded diameter by [event variation, (2a)](event-variation.md). They contain the initial feet, and the initial metrics are uniformly equivalent to the marked Euclidean metric for a converging sequence of these data. Thus a **common compact** shadow bound follows, even though we did not assume one. By [moving histories, (1)](moving-histories.md) the terminal events have a subsequence in a compact comparison. Their entire segments are in a compact backward comparison. In a smooth temporal parametrization the ratio of temporal speeds with respect to affine parameter on these segments is bounded uniformly by integration of the geodesic equation with bounded connection. Initial velocities converge. Hence the geodesic ODE gives existence at and a little beyond the limiting finite parameter, a contradiction.

For $m>0$ define
$$
       b_m(x)=\sup\{s\in[0,\sigma(x)):v(x,s)<m\}.
$$
These functions are lower semicontinuous, by strict openness, and increase to $\sigma$. At each finite endpoint there is the stronger assertion
$$
              \limsup_{x'\to x}b_m(x')<\sigma(x)                    \tag{2}
$$
for every $m$. Indeed otherwise take successful parameters tending to $\sigma(x)$, using monotonicity of the cost to shorten any later successful trials. This contradicts (1). In particular the strict budget tests exhaust the affine lifetimes with a uniform positive parameter gap at every fixed finite endpoint, even when nearby lifetimes jump upward. A bound for a single chosen splitting would miss the freedom of choosing near-minimizing charts separately at the trial endpoints.

One implication for an open patch of bounded lifetimes is useful. If $\sigma\le D<\infty$ on a family with compact parameter factor $F$ over the data, then for every fixed datum and $m$ there is a neighborhood in the family and a number $\delta>0$ such that
$$
                 b_m(x')\le D-\delta
$$
for all parameters in $F$ in this neighborhood. Apply (2) at each parameter and take a finite subcover. Equivalently (1) rules out a sequence with parameters converging in $F$ and bounded-cost duration tending to $D$. The assertion also holds for durations starting at regular moving crossings by subtracting the continuous affine lengths up to crossing. The original normalization at the initial slice is retained. On unbounded families of radii this argument only gives a gap on each fixed compact range. It applies, for instance, on closed subdisks and compact ranges in the third alternative of the [shared proof map](https://github.com/autonomy414941/truth-mines-notes/blob/notes/problems/weak-cosmic-censorship/main-proof-map.md). It does not give a gap uniform out to infinity, or even an angular measure estimate for early cuts.

## 2. A quantitative exterior alternative

Use the following **separate paper input**, [integrated optics, §1](https://github.com/autonomy414941/truth-mines-notes/blob/notes/problems/weak-cosmic-censorship/integrated-optics.md). Its assumptions on initial decay hold for the marked data. Suppose a smooth Cauchy clock $s\ge0$ exists beginning on $\Sigma$ with normal transport of initial labels, so the metric has the form $-n^2 ds^2+h_s$. Write $T=n^{-1}\partial_s$ and use its positive observer metric. Suppose for fixed $a,b>0$, $K<\infty$, $0\le\alpha<1$ that
$$
            b\le n\le b^{-1},\qquad |\nabla T|_T\le K/(1+s)
                  \qquad (|x|\ge a(1+s)^\alpha).                   \tag{3}
$$
For any $\beta>0$ put $A_s=\{s^{1-\beta}\le |x|\le s^{1+\beta}\}$ on the corresponding time slice. The input says that failure of the complete affine condition implies, for every such $\beta$ and every integer $m\ge2$, at all sufficiently large $s$,
$$
        \|\,|\nabla^m\mathrm{Rm}|_T\,\|_{L^2(A_s,h_s)}
                                        >\exp(s^{1.001}).          \tag{4}
$$
Its sufficiency argument gives a single fixed reference and all incoming normal generators continuing on the true dependence boundaries for arbitrarily long additional affine lengths. The optical input has not been formalized or reproved here.

**Consequence.** For each $0<\beta<1-\alpha$, failure in this setting forces
$$
       \max_{p\in A_s}\mathcal V_\Sigma(p)\ \ge\ c\,s^{1.001}
                         \qquad\text{for all sufficiently large }s . \tag{5}
$$
Here $c>0$ can be fixed universally. We also have a measure version. For a universal $C$ we must have
$$
      \int_{A_s} \exp(C\mathcal V_\Sigma(p))\,d\mu_{h_0}(x)
                                   \ge \exp(s^{1.001})              \tag{6}
$$
eventually, with the original label measure. Thus it suffices, in addition to (3) and the optical input, to have a sequence tending to infinity with maximum cost $o(s^{1.001})$, or a corresponding strict upper bound in (6). Even the interior time functions in the competitors in (1) of event variation may differ between any two points of the annulus.

Indeed every vertical label in $A_s$ is in the region of (3) at every preceding time for large $s$. The boost between $T$ and the parallel transport of the initial normal along this vertical curve is at most $C_{b,K}\log(1+s)$ by integrating $n|\nabla T|_T$. The ratio of spatial volume densities at the last and initial times is at most $(1+s)^{C_{b,K}}$ by the metric evolution. Use [event variation, (3)](event-variation.md) at $m=2$ and convert its six slots to the exterior frame. This gives
$$
  \int_{A_s}|\nabla^2\mathrm{Rm}|_T^2\,d\mu_{h_s}
        \le C_d(1+s)^{C_{b,K}}\!
              \int_{A_s} \exp(C\mathcal V_\Sigma(p))\,d\mu_{h_0}(x) .
$$
Equation (4) implies (6) by absorption of the polynomial. The initial volume of $A_s$ has at most polynomial growth, and the cost is upper semicontinuous on this compact set. Thus (5) follows, for example with $c=1/(2C)$. Equivalently, at least one event on every sufficiently late annulus resists **all** orthogonal history charts at the indicated scale. The constants in the polynomial are allowed to depend on the fixed clock.

## 3. Exact generic quantifiers for this sufficient route

One way of formulating the remaining task using (5) is local. On a family of data suppose the clock of (3) is specified for each datum, with the same $\alpha$ and some $\beta$ as above. Let its compact annular events at each finite positive integer $j$ vary continuously in marked compact comparisons, jointly in the datum and the labels. This assumption is automatic for a common continuous prescription of the clocks and normal transports on compact slabs. There is no condition on continuity of the choices of competitors in (1) of event variation.

For any $c_1$ strictly between zero and $c$ set
$$
      O_j=\left\{d:\max_{x\in A_j}\mathcal V_{\Sigma,d}(p_d(j,x))
                                                     < c_1 j^{1.001}\right\}.
$$
Each test is relatively open by compactness of the labels and upper semicontinuity. More concretely, a finite set of competitor charts and strict inequalities suffice locally for membership. On an open patch in the marked constraint manifold, or on a relative Baire patch of the family, success in infinitely many tests is residual there **if and only if** $\bigcup_{j\ge n}O_j$ is dense there for each $n$. By (5), this success implies the actual completeness assertion on that residual set under the optical input. One can likewise use any fixed real sequence going to infinity. Without continuous clock choices, (5) remains a pointwise statement and the asserted openness of the data tests requires its own justification.

In particular, if the clock hypotheses hold on an open patch but completeness fails on a nonmeagre subset, some nonempty open subpatch has the lower cost bound at every prescribed integer from one fixed index on, for **every** datum of the subpatch. To see this, the nonmeagre subset lies in a countable union of the relatively closed sets $\bigcap_{j\ge n}O_j^c$, so one has nonempty relative interior. There is no claim that (3) is generically available, that the late unions are dense, or that (5) forces failure. A concentrated cost can arise from deep inside a past shared by many of the measured events. The cost does not by itself measure the sign of the optical tide or distinguish a cut from a missing spacetime endpoint.

## 4. Why pointwise growth at fixed data would not suffice

In an abstract family let $x\ge0$, $\sigma(0)=1$ and $\sigma(x)=2$ for $x>0$. The cost $s/(\sigma(x)-s)$ for $0\le s<\sigma(x)$ is upper semicontinuous and blows up at the end of **every individual interval**. Nevertheless at $x=1/n$ and $s=1-1/n$ it stays below one. The upper conclusion (2) fails for $m=2$. Taking the maximum of this cost with $s/(x+\max(1-s,0))$ restores (1). The distinction in quantifiers is essential.

[EventTests.lean](EventTests.lean) checks the compact-parameter gap from the closure input of (1), and the late density argument for jointly open tests with a compact common parameter space. One may parametrize the annuli by a fixed unit sphere and a unit interval, scaling the radius at each index. Its final implication for the draft requires the link from these tests to censorship at least on residual data. [The executable checks](check_event_variation.py) include both duration models, exact ordered integrals along a path with corners, shifted polynomial moments, the scale induction, bad-time bounds, boosts and Kasner rays. They do not test the geometric compactness or optical estimates.
