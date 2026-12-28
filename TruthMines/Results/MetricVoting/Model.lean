module

public import TruthMines.Results.MetricVoting.Statement.Model

/-!
# Metric distortion with aggregate pairwise comparisons and individual ballot prefixes

The prefix lower bound uses ten voters. The metric definitions allow any finite electorate.
Candidate names carry no restrictions on the rule. In particular we make no
neutrality or anonymity assumption.
See Charikar and Ramakrishnan, *Metric Distortion Bounds for Randomized Social Choice*
(SODA 2022), §7, for the pairwise matrix plus plurality question.
-/
