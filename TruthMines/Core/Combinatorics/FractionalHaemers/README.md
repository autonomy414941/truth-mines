# Complementary fractional Haemers bound

`Definitions.lean` gives the exact finite split representation and cost
infimum. `Basic.lean` gives the dimension estimates and operations used
by MycielskiHaemers and HaemersProduct. `FieldExtension.lean` restricts scalars through the
left multiplication matrices of a finite algebraic extension, and descends
each finite representation from an algebraic closure without altering its ratio.
The generalized Mycielski graph in [GraphConstructions.lean](../GraphConstructions.lean)
is also used directly by CapacityLift; the categorical product is shared
by HaemersProduct and Switching. The representation is the complementary
form of Bukh and Cox, Proposition 5, [arXiv:1802.00476](https://arxiv.org/abs/1802.00476).
