# Verification

The operator-algebraic claims are proved in the manuscript. The standard-library verifier exercises the finite reductions under optimized Python:

    python3 -E -B -O verify.py

It enumerates all nonempty upper families of nonempty supports on one through four labels (1, 4, 18, and 166 families). It checks balanced multiplicities, the equivalence between membership and hitting, rational mass budgets for allowed supports, and missed arms for forbidden ones, covering 2,629 support decisions. A separate enumeration of positive integral masses on exact supports checks 13,971 signed-class annihilation decisions. Annihilation and incidence counts use integer arithmetic, and the 96 AF intertwining squares use rational arithmetic.

Negative controls change one attachment, compare opposite endpoint behavior at the same incidence totals, test a separating rational cut between close unequal states, reverse two Bratteli stages, and try an attaching map before the target matrices become positive.

A single adversarial manuscript review by Gemini returned **ACCEPT**. The referee checked the ordered-state argument, AF multiplicities, incidence balancing, fullness of projections, extreme traces and their pairing, and the application of Schafhauser's embedding theorem. The final text makes the nonempty-state hypothesis in the semigroup statement explicit and proves preservation of faithfulness under UHF stabilization by finite-stage conditional expectations, addressing both expository notes. The signed-class formulation is a direct rational convex-hull consequence and was also checked by the enumeration above.
