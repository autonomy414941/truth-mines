# Independent review map for the 1+5 candidate

Status: author candidate. The proposed result is a single epsilon
working for all positive satellite ratios near any vertex, not
finiteness for all positive six-body masses. No independent signoff
is asserted. The older Draft #526 concerns a different mass regime.

## Check the proof before the arithmetic

1. Physical subsequence: invoke the compactness argument and show that
   a sequence of nonisolated fixed-mass fibres enters the claimed
   finite family of scale trees. In each node verify the chosen
   exterior stiffness and the relative row limits, including descendants
   with weight zero. Main inputs are the compactness, vertex scale,
   relative rows, and proper-faces notes.
2. For a separate weak pair at a multiple angular root verify the
   radial-gap normalization and branch of the internal distance;
   audit the finite proper projection and its one-point witness on
   the connected parameter annulus. No Hessian assumption replaces
   this argument.
3. For angular isolation verify the signed rational lift, the
   extremal-group valuations, and constant energy on the actual
   component through a physical point. Then verify the mixed
   stationary, normal, phase, first and second critical-value
   formulas independently of the JavaScript. Check the common and
   equal-weight reductions separately. A local certificate alone
   is not evidence that the reduction sends a physical point there.

## Replay dependencies

- The common-phase driver has an exact endpoint-checking mode
  at d45636680. Its local boxes reduce to the two- or three-equal
  triplet exits. The regular equal-triplet resultant has a separate
  BigInt implementation at cf59a431f. The two-equal degree-564
  resultant/discriminant replay at 9c0b82b34 passed as authored.
- Use the small-root and outer-ten exact verifiers before the mixed
  outer side and height cap checks. The .03 modulus entrance is
  essential for the side and low-band comparison; it is not a
  property of every stationary complex sheet.
- The exact central rectangle union check only proves coverage.
  Its leaves require the normal, reciprocal, inner-disc and shell
  witnesses and their local transfers, plus the real-axis driver.
  The analytical negative corner and reciprocal Cauchy disk remain
  their own replay obligations, not outputs of the rectangle audit.
- For the positive collar and central join, the derivative-only
  leaf uses the same cleared normal as the ordinary leaf:
  for T_i=t_i^2 use W_i=T_i conj(T_i). In 9c0b82b34 this is already
  the formula in both implementations. The author replays confirm
  three and one derivative calls, respectively. This check is not
  an independent review of the real-axis oddness argument.

The reviewer should try to falsify the proof at steps 1-3 and record
the exact assertion and hypotheses that fail, rather than infer a
theorem from a total number of processed boxes.
