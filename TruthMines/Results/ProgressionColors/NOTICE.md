The modules with an attribution header in this directory are adapted
from [Danil Pokulevskii's formalization of an upper bound for Erdős
160](https://github.com/555tery/palomar-formalization/tree/3bba89d23510420d35233921c1bc1a0ac5fd8077/erdos160-upper/E160Upper)
at revision 3bba89d23510420d35233921c1bc1a0ac5fd8077. They retain the
[Apache 2.0 license](LICENSE-APACHE). The original project acknowledges
assistance with the mathematical work and formalization in its
[README](https://github.com/555tery/palomar-formalization/blob/3bba89d23510420d35233921c1bc1a0ac5fd8077/erdos160-upper/README.md).

The adaptations change module paths and namespaces, remove diagnostic
commands, and adjust formatting. The digit transfer, sign matrices,
center sampling, hashing and hitting arguments are due to that work.
The two different block records, their analysis and the new interval
bound are proposed here.

CentreProbability also factors the moment estimate into a version
that works with either sign, for counting both weak and strict passes.

Further changes to the shell construction appear in these files.

- SignExtend and GeometryGlue omit unused lemmas.
- Scale generalizes the index selection to a common base argument for
  two geometric menus.
- Mixing retains the integer coordinates of the sign sums and their
  absolute bounds.
- CentreBounds accepts the needed exponential inequality directly.
  Construction adapts the application in CentreGlue to the new parameters.
- Nested replaces fine coordinates on the listed blocks by the two
  records, and uses the resulting zero step in the final contradiction.

The periodic quadratic construction factors out the common shell
parameters, the choice of palette in Nested and Construction, and the
interval interpolation. Both bounds use the same sign matrices, center
sampling argument and digit transfer. The periodic scores, dyadic cut
test and four-vertex estimate are developed in QuadraticCuts and
ChordRecords. See [the proof guide](QuadraticScores.md).
