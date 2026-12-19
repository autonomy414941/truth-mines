# Degree 20, multiplicity 7, mask 799: extended working checkpoint
This extends the initial mask-799 fork backup. Author arithmetic only; not a
complete certificate, independent audit, or Ready submission.

* All anchor-inner cases are covered by the earlier checks and the appended
  mixed inner/outer profiles. In particular, the two residual profiles when
  b is inner give one cubic exclusion and 54 exact first-order exclusions.
  With b outer, the single additional outer witness has an elementary
  contradiction, exactly two more give three unit Groebner ideals, and all
  four give a single rational profile that fails H1.
* Anchor outer with exactly three additional outer low witnesses: regular
  b=0 and b nonzero strata, critical labels 1, and exceptional denominators
  are processed separately. Use the threeouter source and associated logs.
* All low witnesses outer: with d,e not equal to 1 and nonzero interpolation
  determinant, four necessary H1 branches sieve both root equations. Four
  rational layouts remain (five lift checks including a duplicate); all
  fail at the first digit.
* Still open here: determinant zero with d,e distinct, nonunit labels
  excluded; and d or e equal to 1, as well as repeated d=e. The determinant
  zero projection and independent special-stratum projection are included
  as inputs for further work; the special extractor is unfinished. A
  field projection without reconstruction and lift is not an exclusion.

The superseding special extractor allocates all 191 coefficients of the
projected polynomial rather than 33; see the `_fixed` source and log. Its
normalized digit check excludes 27 layouts at leading order and 20 via
linear inconsistencies, leaving one singular layout. It does not handle the
nine projected exceptional denominator reports, the distinct d/e
zero-determinant stratum, or the simultaneous d=e=1 stratum. This is still
an unfinished mask; the earlier extractor must not be used.
