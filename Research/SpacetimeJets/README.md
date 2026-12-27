# Spacetime jets at a smooth black-hole exit

Paper draft on a limitation of qualitative approaches to strong cosmic censorship. [Proof](jets.tex) and [tests](check_jets.py). Typeset the draft twice with pdflatex. The checks require SymPy, NumPy and SciPy.

The construction combines a smooth exit, two strictly contracting expansions on a whole exit band, an exponential receiving frequency on last signals and positive integrated shear on every event-horizon generator interval. The curvature distinguishes all orthonormal frames everywhere in the original maximal spacetime. Any prescribed countable list of the finite spacetime transversality tests of Theorem 2 can be met. This includes observations at timelike separated events.

The mechanism is a variation on a later Cauchy slice inside the black hole of one end. On the universal cover the accessible region is noncompact. Achronal rays there separate one observation from a finite list. Supported wave packets then give submersion in arbitrary curvature orders. The time of the protected exterior moves out at each stage, and a separate finite stability argument keeps the same inner exit patch. The construction uses a two-ended Kerr bridge or a one-ended slice with a handle.

The chosen end agrees to all asymptotic orders with Kerr. The late shear can vanish faster than any given positive envelope. The examples have no prescribed lower tail. This gives no nonmeagreness of the bad data and no disproof of the dense-G-delta claim.

The analytic inputs include finite Cauchy stability and the supported constraint arguments in [CompactPast](../CompactPast/analysis.tex) and [KerrCylinders](../KerrCylinders/neck.tex). See also [ExitSelection](../ExitSelection/selector.tex) for the countable observations and [LateRadiation](../LateRadiation/late.tex) for the use of two regular charts. All are paper arguments subject to independent review. The script verifies Kerr identities, the reference angular estimates numerically, rational lower bounds for symbol ranks through curvature order ten, and null and frame separation tests. These computations do not verify existence or genericity.
