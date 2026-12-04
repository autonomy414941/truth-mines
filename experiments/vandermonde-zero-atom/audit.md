# Independent checks

The analytic proof is in the manuscript. The finite controls exercise the steps
in which bin multiplicities, the Fourier normalization, or the dimensions of
the two Gram matrices could change the answer.

Run the supplementary programs from this directory.

~~~sh
python3 -E -B -O verify.py
python3 -E -B -O independent.py
~~~

## Author's finite controls

The first verifier expands the log-chord kernel one Fourier mode at a time.
It compares the sum over actual ordered distinct columns to the within-bin
correction for all partitions of four grid spacings, modes one through eight
and two sample multiplicities (128 identities). A semicircle checks the odd
modes. Three small multinomial experiments are enumerated exactly and compared
with a binomial excess formula. Other checks cover all three possible changes
in a one-column eigenvalue count, rational complex Fourier overlaps, and both
Gram normalizations for six phase laws.

Four in-memory changes to the verifier were individually rejected: dropping
the within-bin correction, doubling the number of replacements, interchanging
the two zero masses, and using a squared Fourier denominator of four instead
of sixteen. Each rejection occurred in the corresponding finite control.

## Blind rederivation and manuscript review

A tool-disabled Claude Opus 5.5 session received the model, the proposed
mass formula and a hint about stratification and log energy. It had no
access to the manuscript or either verifier. It recovered both Gram laws
and the square near-zero rate. Its independent localization used the
spectral projection of a Toeplitz matrix with an arc indicator as symbol.
It also derived the general lower count through truncating densities and
controlling energy within bins. Its concentration argument used the
weaker bounded difference two, which suffices for its almost-sure
conclusion.

Separate tool-disabled Claude Opus 5.5 sessions reviewed the manuscript.
The revisions made the square uniform notation, the finite projection
error and the order of limits explicit, documented the primary sources,
and removed an incidental statement about the least singular value.
The final full-manuscript verdict was **ACCEPT**. It covered the
one-column bound of one, the Poisson endpoints, both Gram dimensions,
and the open and closed intervals in the weak-limit argument. The author
checked the primary sources directly. The referees had no browsing access.

A separate tool-disabled Claude Opus 5.5 session wrote the independent verifier
from the identities to test, without the manuscript or the author's code.
It checks the determinant normalization directly in Gaussian rationals and
compares formal bin-pair coefficients in seven layouts. Seven laws at seven
aspect ratios gave 49 comparisons of the overlap formula with maximal excess
over arc unions, including 21 hand-derived values and six erroneous mass
formulas rejected. The implementation also checks Cauchy–Binet, interlacing
and projection identities. Two descriptive strings in the delivered source
were clarified after replay: the mass refers to the limiting law, and the
three-atom finite-rank error is bounded by three divided by the dimension.
All calculation and check expressions are those of the independent author.
