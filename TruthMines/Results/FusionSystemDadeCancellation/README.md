# Abstract Cancellation Theorems for Saturated Fusion Systems

Pure-kernel Lean 4 formalization of the abstract alternating-sum cancellation schemas for
saturated fusion systems underlying Conjectures 2.11 and 2.12 of Kessar, Linckelmann, Lynd, and
Semeraro (2019).

## Claims

- `Claim.abstractFusionSystemDadeCancellation`: abstract alternating-sum cancellation identity
  `∑_σ (-1)^|σ| * globalInvariant (w_d d) (N_F(σ)) (α(σ)) = globalInvariant (w_d d) F α`
  for any isomorphism-invariant, radical-vanishing defect-indexed `LocalInvariant` under
  `NormalizerSaturation`.
- `Claim.abstractFusionSystemKnorrRobinsonCancellation`: abstract alternating-sum cancellation
  identity for any global invariant agreeing with `globalInvariant wStar`.
- `Claim.abstractLocalWeightAlternatingSum`: abstract alternating-sum identity for any
  radical-vanishing local weight invariant.

Scope note: `Irr^d`, `w_Q`, `w*_Q`, `z(k_α ·)`, KLLS Theorem 1.1, KLLS Lemmas 4.11 & 7.5, and
AKO Theorem I.5.5 (`NormalizerSaturation`) are supplied as explicit hypotheses in the Lean
statements.

## Files

- `Statement/Defs.lean`: core fusion-system, normal-chain, normalizer, twisting-system, and
  local-invariant definitions.
- `Statement.lean`: `NormalizerSaturation`, `CentricReps`, `ChainReps`, `globalInvariant`, and
  the three `Claim.*` propositions.
- `Defs.lean`, `Cancellation.lean`, `Main.lean`: helper lemmas, cancellation proofs, and
  corollaries.
- `Solution.lean`: exact 1-to-1 proofs of the three `Claim.*` propositions.
