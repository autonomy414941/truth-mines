# Sperner capacity of alternating odd cycles

Status: solved

## Target

Resolve [Csonka and Simonyi, Problem 3, §5](https://arxiv.org/abs/2312.09224).
Does the alternating orientation of every odd cycle have Sperner
capacity greater than 2? The first remaining instance is C₉.
[Körner, Pilotto and Simonyi](https://www.renyi.hu/~simonyi/dilosper.pdf)
treat C₅ and C₇.

## Central gap

Solved in Lean by a directed three-coordinate expansion. For r≥2
there is an ordered list of 2^d+1 words, d=2·3^(r−2), with an arc
from each earlier word to each later word somewhere. The transitive
clique formulation is the authors' Definition 10. Lean also verifies
convergence of the roots via Fekete's lemma.

## Ruled out

- **Computation.** Neither orientation in each coordinate of the
  six-coordinate Zhu skeleton, with the longer paths folded at 8,
  gives a common linear order. On the 64 words I tried all 64 choices
  of coordinate orientations and checked for cycles in the required
  precedences. A pair forces precedence if only one direction has a
  separating coordinate. This does not exclude other skeletons.

## Construction

Remove the apex and number the remaining path 1 through 2r,
odd letters pointing to adjacent even letters. Start at r=2 with
(3,1), (4,3), (1,2), (2,4). For each x choose one of four triples.

- x=1 uses (5,1,3), (6,1,3), (1,3,4), (3,2,1).
- Even x uses (4,2,3), (2,3,4), (3,4,2), (4,4,4), shifted by x−2.
- Odd x≥3 uses (5,5,5), (4,3,5), (5,4,3), (3,5,4), shifted by x−3.

For each old arc, every copy of its tail points somewhere to
every copy of its head. All copies of an endpoint hit a new endpoint.
Order by old word first, then lexicographically by copy choices.
All 4^d copies work for each old word. Place the apex word first.
The triples came from a satisfiability search with the four
parity patterns of Hamming weight ≤1 assigned to odd input labels
and the other four to even input labels, using zero-based output
coordinates.

## Next

The same template does not
directly handle the generalized Mycielskian of a larger clique,
because of Csonka and Simonyi's Proposition 15.

## Branch / PR

[Ready PR #628](https://github.com/tomato414941/truth-mines/pull/628) on
`alternating-cycle-sperner`. The build, compiled proof and axiom checks
and static submission checks all passed.
