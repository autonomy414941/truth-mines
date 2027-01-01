# Ordinary rational Chow descent along a proper surjection

For Noetherian schemes locally of finite type over any field, let `f : Y → X` be proper and surjective and write `P = Y ×_X Y`. In every dimension, `ChowPush.rationalChow_properSurjective_exact` identifies the ordinary Chow group of the base with the coequalizer

```text
CH_k(P)_Q --(p_* - q_*)--> CH_k(Y)_Q --f_*--> CH_k(X)_Q --> 0.
```

`rationalChowCechEquiv` gives this identification as a linear equivalence. On the class of any upstairs cycle it is the original proper pushforward (`rationalChowCechEquiv_mk`).

Here `RationalChowGroup` means the actual tensor product of the integral geometric Chow group with the rationals. In the separated case this is the ordinary-Chow edge statement of Gillet and Soulé, [*Motivic weight complexes for arithmetic varieties*](https://www.ihes.fr/~soule/documents/wcx.pdf), §3, Lemma 3.2 and Proposition 3.7. The authors include the Gersten complexes among the connective theories meeting the descent hypotheses. The zeroth homology of the dimension-graded Gersten complex is ordinary Chow: the term of rational functions on integral subschemes one degree higher maps by principal divisors to cycles. In total degree zero of Lemma 3.2, the only incoming differential is the alternating sum of the two proper projections; Proposition 3.7 identifies its cokernel with the target. The direct proof given here also works for nonseparated schemes, and uses no perfect-field assumption or motivic comparison from §5.5. The integral [envelope theorem](https://stacks.math.columbia.edu/tag/0GU8) on its own is insufficient: a general proper surjection can fail to have a lift with an isomorphic residue field.

* A closed point in the scheme-theoretic fibre supplies a lift with positive finite residue degree. In the actual Čech square the tower formula relates the two projection degrees. Only the first projection degree and the chosen lift degree need be positive; the second projection degree is zero if the original point is contracted. Dividing only by positive degrees constructs a homotopy on rational **cycles**, not a section of Chow groups by assumption.
* A principal-divisor relation on an integral closed subscheme lifts up to its finite generic field degree. The field norm of the pulled rational function produces precisely the required multiple, without separability. Killing these relations after passing to the Čech coequalizer proves exactness on the genuine quotients.
* For a finite field extension the image on integral zero-cycles modulo rational equivalence is exactly its degree times the integers. The integral surjectivity conclusion is false for extensions of degree greater than one.

The theorem is neither an assertion about a full simplicial descent complex nor a higher-Chow or motivic homology equivalence. No alteration, resolution of singularities, global finite multisection, or common denominator for all points is required.
