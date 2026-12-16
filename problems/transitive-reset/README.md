# Synchronization with a transitive permutation group

Status: open

## Target

Prove an unconditional o(n³) bound for the reset threshold when the permutation letters generate a transitive group, with no restriction on the other letters. This targets [Araújo, Cameron and Steinberg, Problem 12.37](https://arxiv.org/abs/1511.03184) on the transitive case of [Černý's conjecture](https://arxiv.org/abs/2608.24245) and extends the scope of [Zhu's quadratic theorem](https://arxiv.org/abs/2407.08135), which requires every letter to have defect at most one. The older extension bounds depend on the diameter of a transitive group.

## Central gap

A reset can be built by extending small fibers and placing them to compress prescribed positive-density subsets. Uniform permutation averaging over all words gives both types of growth with no useful cost bound. Need to combine the freedom of moving one point in n steps with the constraint that several points must move together.

## Ruled out

- **Argument.** Demanding a short word taking a prescribed pair to any prescribed point of its orbit is too strong. Zhu's discussion after the graph growth results cites generators of a 2-homogeneous group with quadratic pair travel time.

## New approach to simultaneous placement

Fix a tuple of m points. Aim to approximate the uniform mean of a bounded additive cost on the tuple, using permutation words of subquadratic length. Work by contradiction with a lower bound on that cost throughout a long ball. Smooth the costs by averaging over suffixes, until every moderately short action changes them little in squared norm. Move a chosen coordinate to cost near its mean. A large increase of another term must involve an exceptional coordinate from a small set. Encode each such exception by a new penalty on the joint projection of the two terms. Eliminate terms in order of increasing support. The penalty projections have to be large orbits for this to work. Group labels with small pair suborbits first, taking a gap in suborbit sizes.

With costs the indicator of the complement of a dense set, a sufficiently large fixed tuple must be movable to have two members in that set. Combined with a fast fixed-size merger in the bounded-defect regime (see the fixed-rendezvous card), this would give a subcubic bound for every subpolynomial defect, with no restriction on the group diameter.

## Next

Study how a small tuple can be spread or moved to have two members in a dense set in subquadratic time. For a fixed source, the ordered pair orbit size is n times the subdegree. A small subdegree allows fast full enumeration. For high subdegree the goal is to avoid sparse exceptional pairs jointly. Also test direct growth of signed vectors of the nonpermutation letters.

## Branch / PR

No submission. First turn.
