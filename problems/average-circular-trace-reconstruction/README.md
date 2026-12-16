# Average-case circular trace reconstruction

Status: open

## Target

Resolve open problem 3 in [Narayanan and Ren](https://arxiv.org/abs/2009.01346). Reconstruct a uniformly random binary circle from a subpolynomial number of independent deletion traces with uniformly rotated outputs at every fixed deletion probability in (0,1). The cited paper gives a polynomial bound.

## Strategy

Argument to investigate. A coarse walk marker can be recognized in rotated traces, with rare misses on average. For two possible inputs, use the presence and spatial concentration of detections to restrict the search to short intervals. A short exact context in that region may isolate a small population of continuations, accessible via the deletion inverse and joint tests. The main obstacle is obtaining an initial reliable anchor without a common known prefix or a specified shift law.

## Related results

Lean. The earlier linear average-case and circular worst-case results provide the alignment with a known prefix and the exact context tests respectively. Neither result directly gives the average circular target.

## Progress

Lean, checked locally. A short-word assembly argument replaces the proposed small-population isolation. Scan a rotated output until enough symbols have arrived after the first passing marker. Whatever happens on the competing input, the unseen suffix has an ordinary deletion law mixed over input suffixes. Evaluate bounded embedding counts after skipping each of a range of numbers of further survivors. A complex arc argument recovers the probabilities of exact short prefixes uniformly over arbitrary suffix mixtures. Each nearby input position is reached with probability at least the retention rate in the sum over output skips. Thus agreement forces some competing segment to use only the permitted short words from the reference region. Uniqueness of their overlapping contexts in that region forces a long common segment. Moving the uniform rotation from output to input costs only a constant factor.

Argument in progress. Start with this segment and use the known-prefix linear comparison after rotating both words to the first mismatch. Control the extra prefix from the random input cut using the same marker lock, then bound the bad rotations and the probability of repeated short contexts.
