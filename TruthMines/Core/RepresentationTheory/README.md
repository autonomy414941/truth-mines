# Representation theory

## Compact integrated actions and discrete unitary spectrum

`CompactBicommutant` proves the compact-operator criterion for a discrete
unitary Hilbert spectrum. Actual closed invariant subspaces and unitary
intertwiners carry the statement; the conclusion is Mathlib's
`IsHilbertSum` of nonzero irreducible closed subspaces with finite
multiplicity of each unitary equivalence class. The unitary equivalence
predicate includes invariance of both closed subspaces, and in the
adelic application it agrees exactly with the restricted-action
unitary intertwiner formulation.

The key argument is finite-dimensional nonzero eigenspaces of compact
positive operators, followed by a minimal invariant subspace and a
maximal orthogonal family. The direct arithmetic application is the
actual fixed-character adelic cuspidal spectrum in
[Global/CuspidalSpectrum](../NumberTheory/Automorphic/Global/CuspidalSpectrum/README.md),
corresponding to Goldfeld–Jacquet §8, the spectral conclusion after
Theorem 8.3.

## Finite-Group Complex Character Theory and Burnside's $p^a q^b$ Theorem

* [Burnside/](Burnside/README.md) — complete complex character theory of finite groups (orthonormal basis of class functions, `#Irr(G) = #ConjClasses(G)`, sum of squares, second/column orthogonality, central character integrality, `dim V ∣ |G|`) and Burnside's $p^a q^b$ solvability theorem.
* [FrobeniusKernel/](FrobeniusKernel/README.md) — Frobenius's theorem (1901) on the existence, normality, complementarity, and uniqueness of the Frobenius kernel of a finite Frobenius group, together with Frobenius reciprocity, the induced character formula, the Frobenius isometry lemma, and the permutation-group formulation.
* [MackeyClifford/](MackeyClifford/README.md) — Mackey theory (restriction–induction, intertwining, irreducibility criterion, tensor-product formula), Clifford theory and the Clifford correspondence, Schur's and Itô's degree divisibility theorems, and the Wigner–Mackey little-group classification for semidirect products by a normal abelian subgroup.
