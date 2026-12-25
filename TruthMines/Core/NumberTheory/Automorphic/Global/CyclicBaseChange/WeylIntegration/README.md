# Finite-local cyclic twisted Weyl integration

Source: James Arthur and Laurent Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*, Annals of Mathematics Studies 120 (1989), Chapter I, §4, formula (4.1), p. 36.

The main declarations are `native_cyclicTwistedWeyl_measure` (complete measure equality) and `native_cyclicTwistedWeyl_lintegral` (complete iterated nonnegative integral). The norm-image tori are actual rational centralizers of regular matrices in the native local completion. Only classes with nonempty regular norm image enter the sum. The decomposition group is cyclic; ramified extensions and all ranks are included. The group and stabilizer Haar normalizations are compatible by the actual scalar-extension embedding.

The proof establishes independently that the nonregular locus is Haar-null, the exact orbit fibers have rational Weyl cardinality, the local differential determinant has the cyclic degree factor, and the degree factor cancels against the norm section in the Haar quotient charts. Borel exact sections glue the open disjoint classes to give the global measure identity. The shared nonarchimedean change-of-variables theorem is imported from `Core/MeasureTheory/NonarchimedeanHaar/`.

This proves the local geometric integration formula, not the global twisted trace identity or the existence of automorphic induction and descent.
