# High-deletion capacity of the binary deletion channel

Status: open

## Target

Improve the high-deletion coefficient L = lim C(d)/(1-d) for the i.i.d. binary deletion channel, aiming to substantially narrow the interval between 0.126898827318 and 0.221766. Compare Papailiopoulos (arXiv:2609.19412), Aghajan–Duman (arXiv:2611.36585) and the existing hidden run boundary certificate.

## Central gap

Obtain sharp enough conditional trace entropy bounds for a renewal source without exponential cost in the input length. Locating the ends of input blocks in the output loses information, particularly at short runs.

## Approach

Index groups by output runs. Each consumes 1+2I input runs, with I opposite runs emitting zero. Reveal earlier group cuts in the entropy chain. For the next group compare I=a and I=a-1 by moving one skip from the first group to the first later group with a positive skip count in the competing explanation. After they meet, the two explanations have identical continuation. Until then the competing alignment lags by two input runs. Propagate its likelihood ratio backwards on a scalar grid indexed by these two lengths. Splitting each ratio over adjacent grid points gives lower bounds by concavity of homogeneous binary entropy.

Exploratory computation with floating point gave about 0.12868 for the published Poisson comb, about 0.12996 for a modified i.i.d. source. A Markov transition favouring adjacent short runs gave over 0.130. These are heuristic until the reduction and directed replay are complete.

## Ruled out

None yet.

## Next

Optimize a Markov law and bound output entropy by disclosing the state at a previous group boundary. Audit the size bias at group starts. Certify the full rate with directed arithmetic.

## Branch / PR

None.
