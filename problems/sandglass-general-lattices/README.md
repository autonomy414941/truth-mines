# Sandglasses in arbitrary finite lattices

Status: solved

## Target

[Ahlswede and Simonyi, Remark 3 (1994)](https://www.renyi.hu/~simonyi/sandglass.pdf#page=3) mention that they had no example of a lattice for which the sandglass assertion fails. Decide this extension to all finite lattices. A recovering pair of subsets A,B of a lattice has a∨b determining a, a∧b determining b, over all a∈A,b∈B. Is its product of sizes at most the maximum, over c, of |↓c| |↑c|? The stated Sandglass Conjecture concerns products of chains. A counterexample on a general lattice would address Remark 3 and leave that conjecture open.

## Central gap

Solved for arbitrary finite lattices. In Lean, TruthMines.LatticeSandglass.unbounded_gap proves that the ratio of the maximum recovering product to the maximum full sandglass product is unbounded.

## Ruled out

- Argument: making a∨b depend only on a cannot give a counterexample, because then the join of all members of B lies below every distinct such output. The dual restriction fails as well.

## Next

The original conjecture on products of chains remains open. Any proof should exploit the special lattice structure. The general recovery conditions alone allow arbitrarily large losses.

## Branch / PR

[PR #614](https://github.com/tomato414941/truth-mines/pull/614) on lattice-sandglass-separation, Ready. Seven Lean modules passed the local build and compiled axiom audit. The static submission gate passed.

## Ternary word construction

For n>432k use M=2^(3n) copies of every length-n ternary word i and every position j. The letter e(i,j) ignores copy indices. In the concept lattice, the message objects i have exactly three attributes (i,t). Message attributes j have exactly three objects (j,l). Label (j,l) is incident with (i,t) if e(i,j) is either l or t. The intent of the join contains (i,e(i,j)), identifying i. The extent of the meet contains (j,e(i,j)), identifying j. The product is n 3ⁿ M².

When neither side of a concept contains a private message, its extent is determined by the visible position-color types, giving at most M possible such concepts. For a center of this kind with s visible positions, the principal lower interval has at most 8(s+1)M elements, by also counting eight possible extents per visible message attribute. Choose a visible color per position. For fixed label t on a word the s letters now have at most two choices apiece. Thus the principal upper interval has at most 27·2ˢ·3^(n−s) M elements. If a private message is present on either side, one interval has size at most eight. Every full sandglass therefore has size product at most 432·3ⁿ M². This count includes all elements introduced by the lattice construction.
