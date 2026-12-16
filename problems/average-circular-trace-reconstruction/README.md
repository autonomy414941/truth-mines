# Average-case circular trace reconstruction

Status: open

## Target

Resolve open problem 3 in [Narayanan and Ren](https://arxiv.org/abs/2009.01346). Reconstruct a uniformly random binary circle from a subpolynomial number of independent deletion traces with uniformly rotated outputs at every fixed deletion probability in (0,1). The cited paper gives a polynomial bound.

## Strategy

Argument to investigate. A coarse walk marker can be recognized in rotated traces, with rare misses on average. For two possible inputs, use the presence and spatial concentration of detections to restrict the search to short intervals. A short exact context in that region may isolate a small population of continuations, accessible via the deletion inverse and joint tests. The main obstacle is obtaining an initial reliable anchor without a common known prefix or a specified shift law.

## Related results

Lean. The earlier linear average-case and circular worst-case results provide the alignment with a known prefix and the exact context tests respectively. Neither result directly gives the average circular target.
