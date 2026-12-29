module

public import TruthMines.Results.MetricVoting.ThreeTypes.Statement
public import TruthMines.Results.MetricVoting.Statement.ThreeTypesCert

/-!
# Finite numerical obligation for the three-ranking upper bound

The three rankings have different favorites, called leaders. Index both by
the same three labels. O is the order of the leaders on each ranking. A slot
records which leaders precede a given name, separately on each ranking.

The multipliers are x for singleton tests of leaders, h for the three
pair tests without an anchor, b for the second terms of the anchored pair
tests and u for the first terms of all tests anchored at nonleaders.
The latter are grouped by slot. A pair is indexed by the omitted leader.
-/
