# High-deletion capacity of the binary deletion channel

Status: open

## Target

Improve the high-deletion coefficient L = lim C(d)/(1-d) for the i.i.d. binary deletion channel, aiming to substantially narrow the interval between 0.130110267728 and 0.184824824 in the December monograph [Binary Deletion Channel Capacity, Theorem 2](https://github.com/anadim/information-theory/blob/58f8126baba668a02b5b0f0b219582420eab58aa/deletion-channel/paper/paper.pdf). Compare Papailiopoulos (arXiv:2609.19412), Aghajan–Duman (arXiv:2611.36585) and the existing hidden run boundary certificate.

## Central gap

Obtain sharp enough conditional trace entropy bounds for a renewal source without exponential cost in the input length. Locating the ends of input blocks in the output loses information, particularly at short runs.

## Approach

Index groups by output runs. Each consumes 1+2I input runs, with I opposite runs emitting zero. Reveal earlier group cuts in the entropy chain. For the next group compare I=a and I=a-1 by moving one skip from the first group to the first later group with a positive skip count in the competing explanation. After they meet, the two explanations have identical continuation. Until then the competing alignment lags by two input runs. Propagate its likelihood ratio backwards on a scalar grid indexed by these two lengths. Splitting each ratio over adjacent grid points gives lower bounds by concavity of homogeneous binary entropy.

A seven-state Markov source gives a directed certificate above 0.130672951574. The latest monograph was found during the pre-submission check. Its Sections 4.3–4.5 already use a Markov run source, a two-output entropy estimate and gridded likelihood transport. The distinctive step here is to split by the skip number of an output group and attribute a rival by its first later positive skip number, retaining many positive skips in the window. The earlier calculation handles endpoint increments with precisely two excess positions.

## Ruled out

None yet.

## Next

Check the matched-source contrast against the newer 0.130110267728 bound, finish verification and submit. Investigate how much the remaining ambiguity matters and how to sharpen the other side of the bracket.

## Branch / PR

markov-deletion-capacity, in preparation.
