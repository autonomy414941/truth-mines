module

public import TruthMines.Results.MetricVoting.Five.Rays
public import TruthMines.Results.MetricVoting.Statement.FiveCert

/-!
# The external proof obligation for five candidates

A certificate tree covers one full cone of ballot frequencies. Each leaf
carries five integer lottery vectors. Internal nodes need only an edge
and its exact midpoint. See the accompanying certificate family for the
enumeration, encoding and independent checker.
-/
