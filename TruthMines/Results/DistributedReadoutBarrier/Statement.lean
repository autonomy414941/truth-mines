module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Widths
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Odds
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Choi
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Trade
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Physical

/-!
# Distributed readout barriers

Closed finite statements for coherent and deterministic readout, encoded
messages, open terminal decoders and the spectral effect of sign changes at
arbitrary positive filter scales. Coded returns are compared by distance.
Encoded outgoing programs are covered without a return trip, even when
each receiver retains all output registers. Opposite phase choices give
a quadratic energy estimate for any finite list of vectors. A folded clock
shows sharp order for the protected-state obstruction. Vanishing mixed moments
also give a finite bound for a sign change across a propagation path. The optimal
strength tradeoff is attained by explicit finite quadratic forms.
A contraction between two lists of branches transfers spectral lower bounds.
The comparison covers complementary qubit measurements, with a physical
witness for at least one mixed instance from a bound on the site weights.
The proof files are independent of this entry point.
-/
