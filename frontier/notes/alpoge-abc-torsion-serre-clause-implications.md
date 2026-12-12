---
status: settled
related: [abc-conjecture]
summary: The relative abc specialization, the weaker Serre threshold, and the CM consistency clause in Alpöge's statements have explicit prior art.
---

# Known implications in Alpöge's abc, torsion, and Serre statements

Section XI of the Waterloo commentary gives all three steps from the relative abc statement to the number-field statement. Taking the base field to be rational gives the fixed-degree sharp inequality. Comparing its constant with the all-degrees constant gives the first field clause. The relative slope-one bound gives the remaining field clause. For Serre uniformity, §33 records that clause (a) implies (b) by comparing the two thresholds for the same Galois-image conclusion. [Waterloo commentary, §XI](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#sec-XI) · [Serre thresholds, §33](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-SerreUniformityQuestion)

The torsion file's `CMFieldProperties` clause asks for a conjugate compatible with every complex embedding. The witnesses are the element itself in a totally real field, its intrinsic conjugate in a CM field, and its inverse for a root of unity. The torsion cardinality bound remains a separate assertion. [Waterloo commentary, §32](https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/#st-TorsionConjecture) · [CM-field characterization, Lemma 2.6](https://virtualmath1.stanford.edu/~conrad/DarmonCM/2011Notes/NTLS021512.pdf#page=5)

For positive coprime $a+b=c$, Stewart and Tijdeman's lower bound makes $c/\operatorname{rad}(abc)$ unbounded. This settles the rational abc obstruction at $\varepsilon=0$. The compiled Lean identity `logarithmicRadical_rat_div_eq_log_naturalRadical` transfers that obstruction to the degree-one formulation by evaluating the radical at $a/c$. [Goldfeld, §1](https://www.math.columbia.edu/~goldfeld/ABC-Conjecture.pdf#page=2) · [Lean proof in PR 80](https://github.com/tomato414941/truth-mines/pull/80/files)
