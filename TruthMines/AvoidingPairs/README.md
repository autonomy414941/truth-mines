# Linear pair avoidance with transitive permutation letters

Let A be a complete deterministic automaton on n states. Suppose some
permutation letters alone act transitively on individual states, and some
letter has image size n-1. Then **every avoidable pair can be avoided by a
word of length at most 3n**. The rest of the alphabet is unrestricted;
A need not be synchronizing and the permutation group need not be primitive.
The Lean endpoint is
`TruthMines.AvoidingPairs.avoid_pair_transitive_permutations` in
[PermutationDefectOne.lean](PermutationDefectOne.lean). It states
transitivity as forward reachability by the permutation letters, rank as
the cardinality of the one-letter image, and avoidance with respect to every
initial state.

## External problem

[Ferens–Szykuła–Vorel, Conjectures 14 and 15](https://doi.org/10.4230/LIPIcs.MFCS.2021.46)
ask respectively for a quadratic two-state bound in general and a linear
two-state bound in the synchronizing case (the latter is posed for k-state
avoidance). Their Theorem 9 obtains a bound in terms of the one-state
threshold, and their general non-synchronizing constructions have quadratic
two-state thresholds. This theorem establishes the linear bound in the
transitive-permutation/defect-one subclass, including the non-synchronizing
members for pairs that are avoidable. It gives neither unrestricted conjecture.

[Hoffmann's primitive-group characterizations](https://doi.org/10.1016/j.ic.2023.105086)
give complete reachability for a primitive permutation group augmented by a
rank n-1 transformation. That qualitative statement does not yield this
linear bound in the given generators, and the present hypothesis is only
Truth Mines [PR #610](https://github.com/tomato414941/truth-mines/pull/610)
gives a subcubic reset bound with transitive permutation letters in the
synchronizing setting, not a linear pair-avoidance bound in the given generators.

transitivity. Truth Mines [PR #790](https://github.com/tomato414941/truth-mines/pull/790)
addresses one prescribed state fixed by a ring permutation; it does not
supply the transitive permutation subalphabet or the two-state result above.

## Argument

Work backwards on the target pair using permutation inverse letters.
A short sequence of such inverse letters is implemented forwards by reading
the actual permutation letters in reverse order. Let m be the missing
output of the defect-one letter and y its unique doubly hit output.

Fix paths from one target endpoint to every state and from every state to m,
each of length at most n-1. If no word of length at most 2n-1 sends this
endpoint to m while sending the other away from y, following the first
endpoint's paths from the other defines a well-defined equivariant
permutation f with f(m)=y. This follows by comparing the paths before and
after each generator, followed by the same return path to m. If neither
orientation of the target pair admits that transport, transitivity forces
f to be a fixed-point-free involution and the target pair to be one of
its two-point blocks. In the ordinary short-transport case, the preimage
under the defect-one letter is a singleton and can be avoided in n more
letters.

In the block case, unless every letter permutes the blocks by preimage,
some letter has a block preimage that is either at most one point or a
non-block pair. Indeed the sizes of block preimages average two.
The original block can be moved to such a block in at most n-1 letters,
and applying the letter takes one more. Any non-block pair can be
transported to m without forcing y just by moving one endpoint, because f
commutes with every permutation letter. It can therefore be avoided in
at most 2n additional letters. If every letter permutes the blocks by
preimage, the target block is not avoidable, as witnessed by induction on
all words.

All cases, including shortest transport and the defect-one fiber count,
are proved for arbitrary finite state types in Lean. The final theorem
uses only the standard propositional extensionality, classical choice,
and quotient soundness axioms.
