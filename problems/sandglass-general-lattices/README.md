# Sandglasses in arbitrary finite lattices

Status: open

## Target

[Ahlswede and Simonyi, Remark 3 (1994)](https://www.renyi.hu/~simonyi/sandglass.pdf#page=3) mention that they had no example of a lattice for which the sandglass assertion fails. Decide this extension to all finite lattices. A recovering pair of subsets A,B of a lattice has a∨b determining a, a∧b determining b, over all a∈A,b∈B. Is its product of sizes at most the maximum, over c, of |↓c| |↑c|? The stated Sandglass Conjecture concerns products of chains. A counterexample on a general lattice would address Remark 3 and leave that conjecture open.

## Central gap

Construct a lattice where the joins and meets retain the required information but every complete rectangle of comparable elements is small enough. Too many extra elements introduced by closure could spoil the bound.

## Ruled out

- Argument: making a∨b depend only on a cannot give a counterexample, because then the join of all members of B lies below every distinct such output. The dual restriction fails as well.

## Next

Try the concept lattice of a relation with three possible colors per message pair. Rows include B messages and their three candidate meets. Columns include A messages and their three candidate joins. Use private extra labels to preserve the messages themselves. A proposed meet labeled l and proposed join labeled k can be comparable only if one color equals the value at (a,b). Use all ternary words as first message types, positions as second types, and evaluation as color. Repeating each type many times may make the number of unstructured cuts negligible.

## Branch / PR

None yet.
