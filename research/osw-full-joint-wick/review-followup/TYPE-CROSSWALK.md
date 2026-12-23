# Comparison and scope

| Boundary | This author replay | Published Xi Yin et al. reconstruction |
| --- | --- | --- |
| Input | Scalar `ScalarFamily`, with the original all-jet `CollisionFlat` restriction. The auxiliary ambient extension follows from the locally convex Hahn--Banach theorem, with tested reconstruction independent of that extension. The E0-prime estimate is arity-linear with factorial coefficients. | For any positive spatial dimension, the pinned `OSIIOriginalLinearGrowthCondition` is also the genuine original coordinate E0-prime bound, on `ZeroDiagonalSchwartz`. Its full axioms encode reality, strict positive-time support, and clustering in its own conventions. The interfaces are not asserted definitionally interchangeable. |
| Reflection and symmetry | Actual adjoint reverses the first block before time reflection/conjugation, with Hermiticity and positivity of the resulting Gram form. Proper Euclidean covariance and permutations are explicit on the original tests. | Genuine OS positivity in the external `OSInnerProduct`/Borchers sequence interface, also with proper Euclidean covariance and symmetry. |
| Output | Same all-arity Wightman positivity, Poincare covariance, locality, closed forward-cone joint matrix-coefficient spectrum and spacelike cluster. R0-prime uses `A * exp(B * n^2)` multiplying the order-`n*w` coordinate Schwartz norm. In abstract `A * beta^(n^2)` notation, `beta = exp B`. | `os_to_wightman_osii_original` proves its original R0-prime and all distributional Wightman axioms, not a conditional facade or an unfinished placeholder. |
| Uniqueness | `RawFullWickPair` ranges over arbitrary tested assignments. `ConstructedWickPair` additionally exhibits actual integrability, forward rays and charts connected to the same kernel. | Its `IsWickRotationPair` already compares arbitrary scalar assignments, with distributional ray convergence and Euclidean recovery. |
| Integration | Uses the repository's actual Schwinger Gram quotient, intrinsic semigroup, and Wick/Borchers state. An additional theorem composes the actual Wilson periodic-limit comparison with the same nonvacuum Minkowski mass region. | The pinned nested project is an independent complete prior formalization. It is not imported by this replay. The comparison is about native integration, not mathematical priority. |

Primary references:

- Osterwalder and Schrader, *Axioms for Euclidean Green's Functions II*,
  IV.1--2 and VI, [paper](https://scispace.com/pdf/axioms-for-euclidean-green-s-functions-ii-with-an-appendix-4g1guiqrrx.pdf#page=7).
- Xi Yin et al., pinned `cf0904e34a7c146a9f312f601e3707dca4a87697`,
  [public types](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Specification.lean#L225-L256)
  and [proof](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/OSReconstruction/Wightman/Reconstruction/WickRotation/OSIIQuantitativeEndpoint.lean#L58-L67).

Additional model comparisons:

- Zeng, [Construction with Proofs from Certified Assumptions](https://hexagonmath.org/pdf/2611.00492v1#page=1),
  Section 8 and Propositions 10.20/10.34, separates the conditional
  continuum transfer gap from the analytic assumptions. Its own
  Wightman construction explicitly uses a phase analytic input and
  classical theorems. The present project-specific interface instead
  constructs the scalar analytic kernel from the corrected OS
  distributional hypotheses, and transports an already supplied
  physical rate to the same native observable state's joint support.
  Neither the conditional physical rate implication nor the classical
  scalar theorem is presented here as new mathematics.
- Eriksson, [Wilson area law at strong coupling in four dimensions](https://github.com/lluiseriksson/wilson-area-law-4d-lean4),
  gives a Wilson transfer gap and reconstruction at a fixed unit
  lattice spacing and small coupling. That input is not substituted
  for the mesh-dependent scaling, Euclidean covariance and common-rate
  hypotheses in this replay.
