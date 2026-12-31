# One reference cube, every large coupling, and the boundary cost of passing to the bulk

31 December 2026, w-9c5a. Use [the terminal tile theorem](tile_pressure.md), [the local vacuum comparison](local_vacuum.md), [the positive-window argument](spectral_window.md), and [the real two-loop comparison](two_loop.md), denoted T, V, S and R, respectively. This note removes restrictions on large-volume arithmetic and on boundary laws. In particular the bulk result below uses only the **normalized** ordinary cubic hierarchy of the cited manuscript. It has a different proof from the finite-physical-side extension.

## 1. Scales and claim

Use the Wilson action \(\beta\sum r(U_f)^2/2\) in a fixed faithful unitary representation of a compact connected group with simple Lie algebra, with \(r\) the normalized Hilbert–Schmidt chord. Write
\[
 c=\frac{11 C_A}{24\pi^2},\qquad \rho=\frac{51}{121},\qquad d=\rho c,\qquad
               a(\beta)=\beta^\rho e^{-\beta/c}.
\]
For fundamental \(\mathrm{SU}(n)\), \(C_A=2n^2\), since the trace of \({\rm ad}(X){\rm ad}(Y)\) is \(2n\,\mathrm{Tr}(XY)\). In fact on all endomorphisms the adjoint action is left minus right multiplication, the cross terms are zero by tracelessness, and removing the scalar direction changes no trace.

Fix a finite multiplicity \(k\ge1\) and \(0<r_1<r_2<\infty\). With the RG inputs of Section 6 there exist positive constants \(\epsilon,C,\beta_0\), an odd block factor \(\ell>1\), integers \(j,p_0>0\) with \(4j<p_0\), and a constant \(B\), such that for each \(\beta\ge\beta_0\) there is an integer \(N\ge1\), with
\[
     M=\ell^N,\qquad m=jM,\qquad C^{-1}\le m a(\beta)\le C.
\]
There is one continuous \([0,1]\)-valued gauge-invariant, time-reflection-even reading \(F\) on the infinite lattice, depending only on links in the box of radius \(\lfloor m/10\rfloor\) about zero. It may depend on \(\beta\), but is the same for the following volume choices.

* On every periodic torus with **all** periods at least \(C\beta M^4\), as well as in every translation-invariant infinite-volume Wilson Gibbs measure at \(\beta\),
\[
                      \langle F(F_{m}-F_{2m})\rangle\ge\epsilon .         \tag{1}
\]
Translations are in time. For the periodic law evaluate on the periodic extension. For the Gibbs law it suffices to have the Wilson conditional distribution on every finite set of links.
* On every periodic spatial cube of side \(L\ge C\beta M^4\), the original gauge-projected one-step transfer divided by its norm has at least \(k\) orthonormal eigenvectors in the neutral sector with eigenvalues in
\[
                         (e^{-r_2/m},e^{-r_1/m}).                       \tag{2}
\]
The time vacuum on this cube also satisfies (1).
* With the additional ordinary-cube comparison in Section 5, (1) holds also for every \(L^3\times T\) with \(L\) any positive multiple of \(p_0 M\) and \(T\ge L\), and in the corresponding time vacuum. The same spatial sides obey (2). In particular the **smallest** of these sides can have fixed positive physical length along the exact two-loop sequence in Section 2.

The first two assertions do not use the ordinary-cube comparison, even for the choice of their common reading. The third assertion combines the two arguments. Constants can be enlarged simultaneously. It follows from (2) that \(\gamma_{\rm lat}(\beta)/a(\beta)\le C r_2\) for all the stated spatial cubes. The existence of the interval in (2) does not imply a lower bound on the first excitation. Statement (1) also tests a local overlap directly. A contribution from equal transfer energies drops out of the difference.

## 2. Continuous coverage of the bare ray

Use the constants \(h=c\log\ell\), \(b_i=B+hi\) of R and the intervals
\[
        y_N\le\beta\le y_{N+1},\qquad
        y_N=B+hN+d\log(1+hN/B).
\]
These intervals cover \([y_1,\infty)\), with a deterministic choice of the lower index at shared endpoints. The discrepancy from \(y_N\) has size at most \(h+dh/B\). R gives a strict interior history on each of the required ordinary cubes uniformly in \(N\), once \(B\) is fixed sufficiently large. The exact identity
\[
      a(\beta)M=e^{-B/c-(\beta-y_N)/c}
                              B^\rho\left(\frac{\beta}{b_N}\right)^\rho
\]
puts the product in a fixed compact subinterval of the positive reals. No running parameter is chosen by varying the spatial or temporal period.

For any fixed \(C_*\) the trajectory
\[
       a_N=1/(\kappa\ell^N),\quad
       \beta_N=c\log(1/a_N)+d\log\log(1/a_N)-C_*,
       \qquad c\log\kappa=B-d\log(B/c)+C_*+h/2
\]
has \(\beta_N-y_N\to h/2\). Thus it uses precisely the prescribed index for large \(N\), \(m a_N=j/\kappa\) and \(p_0 M a_N=p_0/\kappa>0\) exactly. Moreover \(a(\beta_N)/a_N\to c^\rho e^{C_*/c}>0\).

## 3. A comparison on one cube in arbitrary surroundings

Take \(W,q,j,T_0,\delta\) as in S, \(p_0=2q\), and let \(p\) be the least multiple of \(2q\) at least \(W\beta M^3\). Use the **one** ordinary periodic side \(D=pM\) for the estimates in this section. Thus \(D\le C_B\beta M^4\) and \(D>4m\) for the parameters in question. The terminal observation has a local realization on the input links. As in S take the single-face reading and the two-face reading separated by \((Mn,Ml)\) with \(j\le l\le2T_0\), \(|n|_\infty\le2T_0\). The averages will be taken over anchors with each terminal coordinate in \([p/4,p/2)\). All required cones and all draws fit strictly inside \(D\) in bare units.

Place a copy of the \(D\)-cube of sites inside a periodic system with all periods at least \(2D\), or inside \(\mathbb Z^4\). Take as free variables the \(4D^4\) links based at these sites. Condition on all other links. For one orientation \(i<j\), the plaquette based at \(x\) uses links based at \(x,x+e_i,x+e_j\). Comparing with the same free array reconnected periodically on the cube, only \(2D^3\) internal bases at most can have different terms, on the two positive boundary faces. At most \(2D^3\) additional exterior bases have terms meeting the free variables. Each energy discrepancy is at most \(2\beta\) in absolute value. Summing six orientations, the unnormalized action difference after dropping exterior constants is at most \(48\beta D^3\). For every event, including after adding the same conditional random draws, this gives
\[
       \Pr_{\rm conditional}(\mathcal E)
          \le \exp(96\beta D^3)\Pr_{D^4}(\mathcal E),\qquad
          \frac{96\beta D^3}{p^4}\le\frac{96}{W}.                       \tag{3}
\]
The reference draws for the whole periodic array can be used in either probability. Only the interior draws enter the event.

By S Section 2 the probability of a deviation by more than \(\delta\) from the corresponding Gaussian mean is at most \(e^{-c'\delta^2p^4}\) in the periodic reference. The proof there uses only T up to this point. Since \(W^{-1}=o(\delta^2)\), (3) gives \(o(\delta)\) uniformly in the exterior values. Average over the exterior. In a translation-invariant law, the expectation of each one of the retained readings equals the corresponding expectation at the origin. Conditional averaging of a pair factors because the two cones are disjoint. Hence, for the single integrated reading and its pairs, the expectations under every listed homogeneous law agree with the specified Gaussian means up to \(O(\delta)\). There is no assumption of convergence of a full finite-volume action or of uniqueness of a Gibbs state.

At \(l=j,2j\) and \(n=0\), S (4)–(5) yield (1) with a positive constant times \(j^{-8}(1-2^{-8})\), for the bounded Borel reading so far. Here \(B\), hence \(j\), is chosen once sufficiently large. The subtraction cancels the mean squared. In particular a spatially constant phase mixture by itself cannot produce this difference.

## 4. Vacuum, spectrum, and continuous local readings

Fix the three spatial lengths equal to \(L\ge 2D\), and send the periodic time length to infinity. Each integrated reading has finite support at fixed \(\beta\), so the trace limit is the vacuum expectation by V Section 3. One may also use a bounded measurable insertion here, by modulus domination by a positive transfer power and convergence of the remaining trace-normalized powers to the vacuum projection in trace norm. The same estimate on expectations follows on this cylinder without paying a heat cost. This gives exactly S (4) for the spatial vacuum. S Sections 3–5 apply verbatim, including the interpolation on the original spatial translations. For (2) use a fixed open ball with closure in \(\{(x,y):r_1<x<r_2,\ |y|<x\}\). First choose \(B\) sufficiently large that the number in S (3) is at least \(k\), then keep it fixed. In fact for pure multiplicity, different disjoint open energy intervals inside \((r_1,r_2)\) and the time marginal alone suffice. This avoids any need to identify a basis inside a degenerate eigenspace. The center property follows from contractibility of the bare support as in V.

The integrated reading is gauge invariant and reflection even by the kernel properties in V and S. It can be replaced by a continuous reading while retaining (1) and S (4), at an additional cost \(O(\delta)\) in the expectations. Choose a finite box of links with both endpoints at distance at most \(\lfloor m/10\rfloor\) from the origin, containing the whole reading cone in its interior. This is possible because the cone bound is \(CM\) with \(C\) independent of \(B\), while \(j\to\infty\). The box is stable under the time reflection including orientation reversal. If it has \(b\) links, at most \(6b\) plaquettes meet it. In every law at issue the conditional density of those links relative to independent Haar is at most \(e^{12\beta b}\), by the range of each plaquette energy. This also bounds their marginal by the same multiple of Haar. The estimate passes to the vacuum on finite spatial tori by testing continuous functions and regularity, or by taking limits after insertion as above.

Approximate the reading in product Haar \(L^1\) to accuracy \(\delta e^{-12\beta b}\) by a continuous function, using regularity on the compact finite product, and clip to \([0,1]\). Average over the vertex gauge group of the box with Haar and then over time reflection. Both operations preserve continuity, the range, and do not increase the approximation error, since product Haar and the original reading are invariant and the reflection permutes the gauge transformations. Thus each expectation changes by at most \(\delta\), and each expectation of a product of two translates by at most \(2\delta\). The final \(F\) works uniformly for all the listed laws. This argument uses existence at each fixed cutoff and needs no common rate of approximation in link count. In (2) one can use either the original or continuous reading in the window proof. All positive limiting constants tolerate these absolute errors since \(j^8\delta\to0\).

## 5. Smaller aligned spatial periods

Use now the extra input of [the ordinary period descent](period_descent.md), in particular (5)–(6) there for \(qD_i\le L_i=p'D_i\) at step \(i\), \(D_i=\ell^i\). For \(p'\) a multiple of \(2q\), V (6) gives
\[
 \log R(L/2)/(p')^4 \le W^{-1/3+o(1)}
                 \qquad(L=p'M).
\]
Indeed the pressure error per terminal site has this size by T (2) and the explicit \(\eta_B\); both scalar differences and the differences of the terminal couplings have much smaller bounds. S thus gives (2) and its covariance conclusion on every such side in the vacuum.

The stronger finite-time transfer of the same reading follows directly. Let \(n=L/2\), \(T\ge L\), and let \(K_{\mathcal E}\) be the insertion for the event on a length-\(n\) slab of V (5). With the spatial transfer \(P\) divided by its norm, positivity on kernels and the Hilbert–Schmidt inequality imply
\[
 \begin{split}
 \Pr_T(\mathcal E)
 &=\frac{\mathrm{Tr}(K_{\mathcal E} P^{T-n})}{R(T)}
 \le\|K_{\mathcal E}\|_{\rm HS}\frac{\sqrt{R(2T-2n)}}{R(T)}\\
 &\le \|K_{\mathcal E}\|_{\rm HS}
 \le \sqrt{R(2n)\Pr_{2n}(\mathcal E)}.
 \end{split}
\]
Use \(2T-2n\ge T\), \(R(T)\ge1\) and nonnegative transfer spectrum for the second line. Apply it to the same block averages as in S Section 2. Their expectations equal those of single placements by translation invariance, even if the larger time circle cannot be tiled with the chosen blocks. Only one slab was read. This proves (1) for the finite cylinders using their own \(L^4\)-reference kernel at first.

Here is why the **same** local reading works in both arguments. On one bare cone compare the integrated reference rule of Section 3 and the rule for the aligned side \(p'M\). Because the scheme, step thresholds, and deterministic predictors are common and the cone lifts, the only varying parameters of the conditional sampling law are the inverse couplings \(z_i\). In the notation of Section 7.1 of C, each noise factor on a bond has log derivative with respect to \(z_i\) of magnitude at most \(2\kappa_{\rm noise}\), by \(0\le s\le2\) and differentiation of the one-link normalization. The sampling of predictor frames and bonds at fixed input links uses identical probabilities. The cone at level \(i-1\) uses at most \(C D_{i-1}^4\) such factors. Hence, pointwise on the bare inputs, the change of the integrated \([0,1]\)-valued reading is bounded by
\[
 \exp\left(C\sum_{i=1}^N D_{i-1}^4 |z_i-z'_i|\right)-1=o(\delta).
\]
This follows by conditioning on the successive link variables in the cones, including common tags just once. The estimate uses the exponentially small kinetic differences in the period descent, with the same summation as its (6). The bound also applies when some hard choices have zero probability, since their conditional branch is the same for each fixed input. Therefore we can use the continuous approximation of the Section 3 reading throughout, by the same marginal argument. No assumption of a common normalized law on different periods is involved.

## 6. Source and logical scope

C denotes the [November 15 manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/main/continuum-yang-mills-theory.pdf). The first two assertions require the finite-step result C Theorem 7.1 with the ordinary Wilson startup, prescribed kernels and band checks in C Sections 7–9 and 16, the fixed-order reclosure in C Lemma 63.1 and Section 63.4, and the formal stationary coefficient estimates and scale comparison specified in R and [the unmarked quintic calculation](vacuum_poles.md). The common input is the exact bare coupling, with no shooting needed by R. T Section 6 checks the normalized terminal hypotheses at the single side \(D\); V Section 5 and S Section 6 check the local cone and symmetry properties. Large arbitrary \(D/M\) calls for the uniformity in admitted tori of C Theorem 7.1, and no formula for its scalar. The third assertion additionally uses the comparison at a common bare input in the period descent. None of the three uses the projective-twist extension, complex offset convergence, or a fixed-period stationary-phase expansion.

The companion checks count every boundary plaquette on test boxes, verify the spectral finite-cylinder inequality and the need for heat control, and test the scale and support margins. They do not verify C. This is a non-collapse calculation, with its external inputs as specified, separate from a proof of infrared disorder or construction of the parent field distributions.
