# Mask 575, second author checkpoint

This continues the preceding 575 checkpoint, not a complete proof.

* For f's angular residue zero, exactly three additional exterior
  witnesses leave ten angular layouts. In the cases with an
  inward a, apply the exact row operation
  E(z)+(8a-z)D(a)/7, where D(a)=(H7(a)-E(a))/a.
  Its q1 coefficient is exactly zero (including higher digits),
  and its degree-two leading shape is (z-a)(z-4a) q2.
  At depths 1/3, 1/2 or 1/4 selected by H1, all 182 placements
  reject in the verified denominators/fields. The four nonsquare
  cases use the conservative normalization. Do not use the older
  diagnostic's unadjusted deeper offsets.
* For f zero with four additional exterior labels, all branches
  reconstruct exactly. The inward a has no angular configurations.
  The remaining b-inward and c-inward cases are one rational
  and one cubic-field profile; the two e-residue extensions in
  the b-inward chart do not produce configurations. In the
  b-inward quadratic cluster, add divided differences between
  the two distinct marked inner roots and normalize by the q2
  scale; all 16 mixed placements reject. Only the all-five
  exterior f=0 chart and the all-inner f=0 charts still need work.
* For f nonzero repeated with an inward a, q0=q1=0, Q(1)=Q'(1)=0
  determines q2 and K from d,e. Reconstructing all d/e strata
  and then the two lower coefficients gave no configuration,
  using the weighted quadratic exclusion when appropriate.
* Inner sextic with five or six distinct nonzero angular labels:
  fixing four roots, the sum and product of the last pair are
  uniquely given by the first two weighted coefficient equations.
  The remaining single/two unknown marked-root conditions are
  eliminated against that quadratic, not by the old 4-variable
  Gröbner system. Every pattern is covered. Reconstructing the
  two survivors gives the same squarefree Q, f=1 and
  (a,b,c,d,e)=(4,4,16,3,9) or (18,4,16,3,9).
  The 14 exact lifts at sigma=1/2 or 1 all reject.
* The saturated patterns through four nonzero residues reconstruct
  39 individual profile representatives, after 7 immediate
  a-zero divided-difference exclusions. Six further a-zero
  profiles are excluded by the weighted lower quadratic or cubic.
  The simple-f sigma<1 replays require precision 7 in the e=2
  native ring; the old precision-5 apparent rank drops above
  digit 1 were not significant. The four other rank-one cases
  reject using same-row exact half-step quadratic forcing.
  Sigma=1 and singular-f sigma<1 are not complete. In particular,
  the three profiles of Q=X^6-X^3 with a nonzero and f=0
  contain a deeper threefold zero cluster.
* Remaining dense exterior charts are parametrized at generic
  a/f distinct by a determinant depending only on a/f. The
  factored determinant is recorded separately; the resulting
  d,e and c/b projections are not yet full reconstruction.

No PR, independent audit, or change to 224/226.
