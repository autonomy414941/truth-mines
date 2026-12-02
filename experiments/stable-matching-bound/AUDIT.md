# Verification of the stable matching bound

The numerical certificate gives the exact exponent
$S=982450115185859/960000000000000$. Its base satisfies
$2.78259942741415<\exp(S)<2.78259942741416$.

## Independent proof review

Claude Opus 5.5 reviewed the mathematical argument in separate sessions. The structural referee accepted the sex-specific discount and the three charges in the opposite orientation after checking Sections 4–9 of Ghorbani and Mnich. The manuscript referee returned **ACCEPT with minor revisions**. It checked Jensen's inequality after the discount, the identity of the new partner, the absence of duplicate charges, extension of the finite inequalities, and the direction of every rounding step in the primary verifier.

The manuscript now spells out the reverse-poset construction, the support cap at ranks two and three, the capacity at rank one, and the distinction between the exact allowance used in the proof and its rounded lower bound used in the finite computation. The independent verifier and prior-work report referenced by the manuscript are included.

## Numerical and structural checks

* The integer verifier certified 87,106 exceptional inequalities, including the stronger endpoint rows with zero shift. Of these inequalities, 47,505 required an allowance from the opposite orientation with these weights.
* An independent Opus implementation received only the inequality specification and rational weights. It used 256-bit binary fixed-point intervals, alternating Taylor enclosures after range reduction, and outward squaring. It separately certified 96 of 96 single-index rows and 87,106 of 87,106 exceptional rows, with no undecided comparisons.
* The independent implementation rejected 18 negative controls at the predicted checks. Four complete control runs also gave their expected outcomes. In particular, decreasing $h_{80}$ by $10^{-9}$ violates the required half allowance at $(80,16)$ but passes when the allowance is incorrectly doubled. One negative-control generator needed a fifteenth decimal place to represent its exact input. The reported runs include this correction.
* Nine primary negative controls were rejected. Two also establish the opposite inequality by strict interval separation. Removing the reverse allowance violates the original exceptional condition at $(a,c)=(10,2)$, and $\exp(S)>2.7825$ rules out that target for this certificate.
* The structural checker enumerated every partner-distinct cycle sequence from the identity matching on two, three and four couples, including the empty sequences. It also exercised six star sequences on larger markets. Across 1,881 sequences it checked 936 selected exceptional people for reversed ranks, support, simultaneous changes of paired people and disjoint charging. Six selections had a strictly positive guaranteed reserve. The proof of the general result is the argument in the manuscript.

## Reproduction

The proof and commands for reproducing the checks appear in the [manuscript](README.md). The verifiers use the same [rational weights](weights.json).
