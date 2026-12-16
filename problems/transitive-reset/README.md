# Synchronization with a transitive permutation group

Status: open

## Target

Prove an unconditional o(n³) bound for the reset threshold when the permutation letters generate a transitive group, with no restriction on the other letters. This advances [Černý's conjecture](https://arxiv.org/abs/2608.24245) and extends the scope of [Zhu's quadratic theorem](https://arxiv.org/abs/2407.08135), which requires every letter to have defect at most one. The older extension bounds depend on the diameter of a transitive group.

## Central gap

A reset can be built by extending small fibers and placing them to compress prescribed positive-density subsets. Uniform permutation averaging over all words gives both types of growth with no useful cost bound. Need to combine the freedom of moving one point in n steps with the constraint that several points must move together.

## Ruled out

- **Argument.** Demanding a short word taking a prescribed pair to any prescribed point of its orbit is too strong. Zhu's discussion after the graph growth results cites generators of a 2-homogeneous group with quadratic pair travel time.

## Next

Study how a small tuple can be spread or moved to have two members in a dense set in subquadratic time. For a fixed source, the ordered pair orbit size is n times the subdegree. A small subdegree allows fast full enumeration. For high subdegree the goal is to avoid sparse exceptional pairs jointly. Also test direct growth of signed vectors of the nonpermutation letters.

## Branch / PR

No submission. First turn.
