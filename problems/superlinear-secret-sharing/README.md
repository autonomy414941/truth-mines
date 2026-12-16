# Superlinear information ratio for perfect secret sharing

Status: open

## Target

Find access structures on n participants for which every perfect scheme has a share of entropy ω(n) times that of the secret. The shares may be arbitrarily nonlinear, with no alphabet bound. Alternatively, prove a universal linear upper bound. See [Williamson](https://arxiv.org/abs/2608.17047) and [Khazaei, §4](https://opencryptology.org/2026/2652.pdf).

## Central gap

The linear lower bound and quadratic total lower bound reach the Shannon ceilings. Try the entropy readings, refinement flats and arrow defects of [Adelic comparison for tensors and Hodge filtrations, Appendix D](https://github.com/openai/math/blob/main/CONTENTS.md#family-382) on recursively substituted access structures. A substituted block must carry enough information to handle many different outside coalitions. The issue is forcing this information to multiply when the block has its own expensive access structure.

## Ruled out

* Argument. The Csirmaz profile realizes every access constraint at maximum n as a polymatroid. Moreover, [Peng and Wu, Theorem 1.5](https://hexagonmath.org/pdf/2612.00562v1#page=3) give a linear ceiling at any fixed depth of adaptive tuple copies.
* Argument. [Khazaei, §8](https://opencryptology.org/2026/2652.pdf) gives a counterexample to lossless substitution reversal. The universal factor one half falls short of his §4 threshold.

* Argument. The log gives a Sidon obstruction to a simultaneous version of the unique-intersection rank bound. On k groups of two participants one has k+1 independent cut columns. Nevertheless, for one perfect scheme any coupling preserving the supports of the minimal authorized observations gives joint entropy at most three secret units for the entire vector of decoded secrets. This holds at arbitrary copy depth.

## Next

Try to turn the many possible outside readings into a single high-entropy secret for the inner access structure. A copying argument must somehow change the local reconstruction relations or charge the information they already carry. Just preserving the authorized joint observations and adding up decoded secret entropy cannot give the desired rank estimate. A related direction is to examine how the different outside coalitions can share and transport the same entropy in a nested matching construction.

## Branch / PR

No submission yet.
