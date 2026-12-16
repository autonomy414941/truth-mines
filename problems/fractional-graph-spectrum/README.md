# Fractional homomorphisms and the finite graph spectrum

Status: open

## Target

[Fritz, Problem 6.8](https://arxiv.org/abs/1901.01090). In the
distinguishability convention, does G∘K_t → H∘K_t for some t ≥ 1
imply f(G) ≤ f(H) for every finite graph spectral point f?
Here the order is homomorphism, addition is join and multiplication
is OR product.

## Central gap

[PR #604](https://github.com/tomato414941/truth-mines/pull/604)
disproves the stronger lexicographic identity, removing the proposed
cancellation argument. A fractional homomorphism assigns a t-clique
of H∘K_t to each letter, with adjacent letters assigned disjoint,
completely joined cliques. Projecting one representative of each
clique back to H can lose a distinction if the projected letters
agree and only tags differed.

## Ruled out

- **Argument.** Using only the number of joined copies of one
  subgraph in G and their fractional chromatic costs is insufficient
  for the direct rank obstruction of #604. Each copy needs at least
  its fractional chromatic cost in total projected tag mass in H.
  The mass at any one letter is shared fractionally across copies.

## Next

Investigate whether OR powers can produce larger joined subgraphs
than this single-copy argument sees. Alternatively, exploit the
clique supports to round fractional homomorphisms with subexponential
overhead.

## Branch / PR

No submission for 6.8.
