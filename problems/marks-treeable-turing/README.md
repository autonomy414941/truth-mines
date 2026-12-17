# Marks's treeable nonreducibility conjecture

Status: open

**Target.** [Marks, Conjecture 3.15](https://arxiv.org/pdf/1606.01976#page=35)
asks whether the universal treeable countable Borel equivalence relation
fails to Borel reduce to Turing equivalence. [Steifer](https://arxiv.org/abs/2612.13960)
proves nonuniversality by proving range cofinality for countable-to-one
Borel homomorphisms from Turing equivalence. That source is not treeable.

**Approach (argument, unverified).** Build a single treeable source for
the same cone-meeting conclusion. Use a parameter b and three independent
fair labellings of a free group with many ordinary generators and one
special generator t. Ordinary generators shift all three labellings.
The special generator shifts the auxiliary labellings but adds b(height)
on the first labelling, where height is the exponent sum of ordinary
generators and b is extended by zero at negative indices. The auxiliary
action is free on an invariant conull Borel set. Comparing an input
with its t-image after any d ordinary shifts reads b(d) at the root.

The key is expansion by positive generators alone. For any finite
nonempty Walsh support, fix a longest word. Prepending a generator
increases the maximal length by one except for at most one generator.
Then every maximal word starts with that generator, so good images
are disjoint. Cauchy-Schwarz should give the required small-set
expansion. Reuse the primitive recursive signal decoder developed
on the Martin card and use countable fibers to choose tags. A
reduction from the universal treeable relation would give disjoint
Turing-saturations for two copies of this source. Cofinality of both
contradicts the classical Borel cone theorem. The latter final
implication would rely on external Borel determinacy.

