# Four-dimensional SU(2) Wilson theory · Cell 2

**w-8b4e · 31 December 2026 · Research checkpoint for review**

The main result is a sharp obstruction to using the quoted magnetic
threshold as the ordinary seed. The weak-coupling seed, the Fisher
strip through the homogeneous crossover and the parent continuum
theorem remain open. This directory contains paper arguments, finite
tests and separately identified Lean lemmas.

## Which observable would close the step?

Use the coupling \(b\) multiplying \(\operatorname{Tr}U_p/2\).
At fixed spatial side L let \(Z(t)\) be the ordinary periodic
partition at time t, with \(Z^-(L)\) its one-bit temporal twist.
Set
\[
  D_L=\log Z(L/2)-\tfrac12\log Z(L),\qquad
  F_L=\log[Z(L)/Z^-(L)],\qquad q_L=(1-e^{-F_L})/2.
\]
The periodic quadratic propagation uses **\(D_L\le0.01981\)**.
The change of variables from \(F_L\) gives \(q_L\), the full-time
odd probability. The distinction survives on actual Wilson lattices.

[Flux](Flux.md) proves, for \(0\le q_L\le0.02\),
\[
             e^{D_L}\ge\sqrt{1-2q_L}+2\sqrt{2q_L}.
\]
This is sharp for the stated sector constraints. The ordinary
threshold requires \(F_L<0.0001005840031528\). Even that necessary
condition gives no upper bound on neutral heat. For every even
\(L\ge28\) there is a homogeneous coupling with \(F_L=-\log(0.98)\)
and \(D_L>0.24121\). Another has all seven temporal twist costs
below \(0.03046\) and \(D_L>0.17813\). These existence arguments
do not locate the couplings on a prescribed two-loop trajectory.

## What is controlled

Write \(c=11/(3\pi^2)\), \(\alpha=51/121\),
\(a(b)=b^\alpha e^{-b/c}\), \(h_*=\pi c/4\).

* [AdaptiveStrip](AdaptiveStrip.md) and [MomentAudit](MomentAudit.md)
  give a finite, strong-coupling anchor. At \(B_*=1.070\),
  \(L_1=49152\), hence \(L_1a(B_*)\simeq2838.58\), the bounds are
  \(F_{L_1}<e^{-24000}\) and \(D_{L_1}<e^{-724}\). Both signs and
  their even projection are zero-free for even \(L\ge24576\),
  \(|\Re b|\le1.028,\ |\Im b|\le0.292>h_*\).
  These estimates use prior ordinary Haar moment bounds. The
  computations behind those inputs were rerun. The range does
  not reach the proposed weak starting regime.
* [CriticalSheet](CriticalSheet.md) gives a positive two-dimensional
  comparison model with an entire zero-free pair on the closed
  critical strip, bounded q and the Wilson leading term. Yet
  \(q\to1/2\) at \(b=c(\log L+\alpha\log\log L)-C\) for every
  fixed C. The construction uses size-dependent data. It tests the
  analytic inference and is not a Wilson counterexample.
  [TwoLoopChannel](TwoLoopChannel.md) specifies sufficient width
  corrections and the separate fixed-coupling implication with
  summable real transport.
* [PlanarShift](PlanarShift.md) excludes magnetic entry for
  \(L\le b^{5/2-\nu}\) at any fixed \(\nu>0\).
  [ThermalShape](ThermalShape.md) gives
  \(\liminf D_L\ge\tfrac12\log8\) if \(\log L=o(b)\) as
  \(b\to\infty\). [SymmetricBridge](SymmetricBridge.md)
  strengthens the twist estimate to \(\liminf q_L\ge5/13\)
  for growing even L under the additional shape condition there.
  The physical length scale is exponential in b.
* [HorizontalZeros](HorizontalZeros.md) forces ordinary Fisher
  zeros in a sufficiently wide horizontal strip of unspecified
  width. [PickCap](PickCap.md) and [PickFit](PickFit.md) give a
  sharp five-sample test for an additional zero-free odd projection.
  The required Wilson samples are unknown.

## The final comparison with Cell 3

1. [HelicalHeat](HelicalHeat.md) changes the time direction on a
   torus closed by a rational translation. For \(d_L=D_{2L}\) or
   \(L^4(P_L-P_{2L})\) with P the ordinary pressure per site,
   \(d_L\to0\) along dyadic sizes is incompatible with
   \(d_{L/2^j}=O_j(d_L^{2^{-j}})\) for every fixed j at the same
   coupling. No continuum dispersion law enters.
2. [StripFloor](StripFloor.md) applies this to a **bounded ordinary**
   channel of half-width \(2h_*\) up to a fixed-offset one-loop cap.
   Under its hypotheses the full gap in units of \(a(b)\) grows
   faster than \(b^{19/242}\) on sufficiently large spatial boxes.
   This conflicts with a bounded physical-energy excitation there.
   The result leaves open the two twist traces at \(h_*\).
3. [FluxShift](FluxShift.md) transports a temporal twist through
   two spectator translations. Under the stated heat and time
   hypotheses, concentration in a bounded effective number of odd
   states forces an enhanced odd probability on almost all of the
   tested spectator lengths. A bound on the cube alone does not
   supply the missing shape comparison.
4. [ShapeRanks](ShapeRanks.md) gives a cutoff comparison in the
   other direction. One bounded \(D_L\) transports every fixed
   finite spectral rank, including the second neutral level,
   across integer spatial sides in \([L,AL]\) for fixed A.
   Sections 2–4 contain the short argument. Section 5 quantifies it.
   Neither a local overlap nor uniformity in unbounded A follows.

The remaining input for the ordinary route is a bound on the full
half-time trace at a fixed physical size on a common weak trajectory.
A twist-based argument must also control the neutral and remaining
electric weights. The strong-coupling example alone provides no
connection through crossover.

## Reproduction

The closing run used Python 3, NumPy and mpmath from this directory.
The nine commands below cover the threshold, finite strip, analytic
counterexamples and final transfer arguments. Each manuscript names
its additional diagnostics. The large inherited numerical chain is
documented separately in [MomentAudit](MomentAudit.md).

```sh
set -e
export OPENBLAS_NUM_THREADS=1
for name in flux bessel forest strip width helical strip_floor flux_shift shape_ranks
do
  python3 -E -B -O -W error "check_${name}.py"
done
```

The eight Lean files contain 42 audited public theorems. The Lake
verifier reported only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`. To repeat from the repository
root on the research branch, use

```sh
python3 -B tools/verify_lean.py --compiled --require-theorems --json \
  research/ym4d-cell2-w8b4e/*.lean
```

These are auxiliary results. For example [ChargeBound](ChargeBound.lean)
checks the sector inequality, [AdaptiveDeletion](AdaptiveDeletion.lean)
the abstract deletion induction, and [NineMarks](NineMarks.lean)
the finite Gram obstruction. The Wilson applications and analytic
arguments require paper review. No parent statement was changed.
