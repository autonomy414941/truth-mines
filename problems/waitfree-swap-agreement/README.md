# Wait-free set agreement from swap objects
Status: open

## Target
[Ovens, page 3](https://arxiv.org/pdf/2305.06507v2#page=3) asks whether deterministic wait-free k-set agreement is solvable for 1 < k < ceil(n/2) using any number of swap or readable swap objects. Prove impossibility for n>2k or provide a counterexample.

## Central gap
Simulating a late virtual swap can change another process’s response. A BG simulation has to limit the cost to two blocked virtual processes per simulator crash.

## Next
Try an ordered commitment protocol with tentative writes, or a chain argument using extension by the maximum-priority writer on each address. No branch yet.
