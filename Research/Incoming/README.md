# Incoming contraction and causal endpoints

These three research drafts treat weak Lorentzian extensions of a regular open double-null collar. A causal endpoint allows any future causal approach with an interior limiting face label. A smooth timelike crossing is the stronger condition in the proposed four-dimensional vacuum statement.

## Which hypothesis is sufficient?

| Source condition | Conclusion |
| --- | --- |
| Nonzero limiting incoming second fundamental form on a label set, under the regularity of Theorem 2 | The frame is bounded along almost every retained ray there. The bound may depend on the label. |
| Uniformly negative incoming expansion of the limiting face, in the weak sense of (4) | One causal endpoint implies nearby smooth timelike crossings. |
| The preceding sign, vacuum in the source and infinite outgoing energy on every open patch | No such causal endpoint. The target need not be vacuum or symmetric. |
| Only strict negativity at each interior point, with the limiting tensor zero | Even a vacuum collar without local Killing fields can have contracting cuts, infinite shear energy and a weak extension crushing the generators. |
| Positive definite limiting incoming shape everywhere | Even in vacuum an exceptional angle can have an endpoint with unbounded frame. This does not give a smooth timelike crossing. |

See **boost.tex** for the estimates, the short angular transport argument and the sharper hypotheses for a whole box. The proof uses the longitudinal attachment clause of Truth Mines #1762 for the passage from a smooth crossing to an attached patch. Its mixed vacuum calculation is in the original coordinates with shift in the incoming direction. **kundt.tex** gives the example with vanishing limiting incoming tensor. It retains a recurrent null line, and the cuts are open angular disks. It gives no smooth timelike crossing at the crushed tip. **point.tex** treats positive expansion with an exact null foliation of the shrinking overlap. Its source has angular translations. The overlap singles out one angular label.

These are local geometric results. They do not establish that generic asymptotically flat data produce the required horizons or radiation, and they do not contradict the flagship statement.

## Checks and formalization boundary

Each paper is a standalone pdfLaTeX source. Compile twice for references. The three Python 3 checks are independent of the document build.

- **check_boost.py** uses exact rational arithmetic. It tests transport, the two screen Hessian identities, density cancellation, shift terms, and the mixed vacuum identities including off-shell Ricci residuals on 96 metric and time jets.
- **check_kundt.py** uses SymPy. It computes the Ricci tensor, recurrence and independent Killing coefficients, tests the Rosen and corner transformations, and checks both null graph identities.
- **check_point.py** checks the polarized Ricci tensor, all series recurrence coefficients symbolically, the full transformed metric and 66 scalar tests in the two cutoff regimes and transition.

The checks do not certify the analytic arguments. The drafts do not add Lean declarations or change the proposed flagship statement.

See [Blueprint.md](Blueprint.md) for the dependencies and the gap to the flagship.
