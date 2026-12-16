# Large-alphabet capacity of multiple deletion traces

Status: open

## Target

Determine the constant loss below the erasure rate (1−d^t) ln q for t independent deletion traces of the same word at fixed 0<d<1 and finite t≥2. [Cheraghchi and Ribeiro, Section 7](https://arxiv.org/abs/1910.07199) ask for nontrivial multi-use capacity bounds outside small deletion probabilities. Compare [Brakensiek, Li and Spang](https://arxiv.org/abs/1908.03996) on constant-trace reconstruction and [recent binary converse work](https://www.gokhanmergen.com/agentic-information-theory/papers/coded-trace-capacity-deficit.html).

## Central gap

Even infinite alphabets leave order information unresolved. A suggested constant is t h(d) minus the entropy rate of the alignment skeleton, the partition of output positions according to their originating input position. The converse must work for all correlated input laws. For achievability the actual outputs contain no such partition.

## Ruled out

- Argument: replacing the traces by the ordered union and a deletion rate d^t misses order ambiguity. Two successive positions each seen by just one different reader can be exchanged along with their masks, leaving every output unchanged.

## Next

Represent the skeleton by the word of nonempty survivor sets projected onto each reader. Use scores for output matches to control conditional entropy in a converse. For the lower bound first study finite blocks on which an iid uniform input has few collisions. Obtain quantitative convergence and a strict bound on the extra order loss.

## Branch / PR

No submission yet.
