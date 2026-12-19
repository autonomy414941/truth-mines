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

### Singular first digit (author check)
For the rank-2/3 rational row, the common null direction is (1,1,1).
The second difference along that direction at step t, divided by 2
(after each existing equation normalization), gives a quadratic column
independent of the two Jacobian columns. The augmented matrix with the
first forcing is inconsistent even when the quadratic angular monomial
is treated as free (last two augmented entries 4 and 17 in F19).
Thus, for the normalized integral system, write the deviation as its
null parameter s and two transverse coordinates. The two pivot
equations solve the transverse coordinates integrally as formal series,
of order at least min(1,2v_t(s)). In the projected equations the first
terms are a nonzero quadratic vector times s^2 and a forcing vector
times t. If v_t(s)<1/2 the former is alone; if v_t(s)>1/2 the latter is
alone; at equality their angular equations are inconsistent. The
argument remains valid in every valued extension. The denominator and
unprojected strata listed above remain open.

### Both labels d=e=1
The residue cases c,b distinct from 1 have unit sieved resultants,
separately for grouped H1 and for a repeated root at 1. The b=1,
c different from 1 fiber is likewise empty. In c=1, the repeated-root
fiber is empty; the grouped fiber has six layouts over the residue
closure up to conjugacy. Five exact digit replays reject, and the single
rank-1/2 row (b=7,K=9) has null direction (1,1). Its quadratic column
is independent of the linear column and inconsistent with the forcing,
by the same three-valuation argument. No PR and no independent audit.
The outstanding all-outer strata are exceptional interpolation
denominators: distinct d,e with D=0, and A(t)=0 in the three special
one-parameter strata.

### Final denominator strata
For A(t)=0, B(t)=t-4 is nonzero; the t-root equation fixes q2.
The cubic c equation is split over the relevant quadratic and cubic
extensions of the t field. For each c, the b-root equation and the
c-root equation in b have no admissible common root. Splitting the c
extensions explicitly produced no layouts and no b extension reports.
In the distinct d,e D=0 case, the third consistency relation
B(d)C(e)=B(e)C(d) removes all nonlinear e fibers of the degree-149
projection. It leaves five allowed pairs over fields of degrees
1,3,8,8,19. No pair has both A values zero. After substitution for q1,
sieve Q(c)=0 by the union of the actual u=d H1 condition, the
reflected-root condition, and the two derivative-zero collision
conditions. None of the five has reflected argument 0 or 1. The
surviving c residues give no b layout, with no extension exceptions.
Together with the earlier strata this completes mask 799 in the
author-side cover, not an independent certificate audit.

### Coefficient-ring correction
The older integer-uniformizer quadratic probes compared different
digit positions directly; native digits are relative to a mixed
p-power and uniformizer basis and such comparisons can be mis-scaled.
The two `quadratic_exact` scripts supersede those probes: they work
in the square-root uniformizer and evaluate the linear correction,
quadratic correction and first forcing at the same digit in each
row. Their conclusions remain inconsistent, now with decisive
cokernel entries 4 and 7 respectively. The older residual values
must not be used.
