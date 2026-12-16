# Price of stability of general undirected Shapley network design games

Status: open

Can the best pure Nash social cost be bounded by an absolute constant times optimum for arbitrary terminal pairs? Seek in particular an improvement on the unrestricted upper bound.

**Literature (checked statements).** Mamageishvili, arXiv:2612.09624 Theorems 1 and 2, gives O(log log n) for multicast and O((log log n)^2) for unrestricted games via global potential minimizers. Huang and Yuan, arXiv:2612.04364, also obtain O(log log n) for multicast. The known obstruction for potential minimizers precludes a constant via this route even for broadcast. PR #437 gives an unrestricted lower bound. Closed draft #456 studied constant multicast PoS via local descent.

**Plan (unverified).** Rework the transport comparison for unrestricted games, using individual equilibrium edges or segments in place of full player paths. Look for an O(log log n) or better general bound, and distinguish the cost of global potential minimizers from that of the cheapest equilibrium.

**Change of approach (argument under development).** The flow-cut loss for transporting arbitrary pairs threatens a second logarithm in the general upper bound. Investigate sharpness of the potential comparison itself. Kawase and Makino, *Nash equilibria with minimum potential in undirected broadcast games*, Theorem 18 in METR 2011-38, prove a lower bound Ω(sqrt(log log n)) for the cheapest potential minimizer. Huang and Yuan §6 specifically highlight the gap to O(log log n). Try varying the per-unit prices of dyadic shortcuts so that the bypass penalty is proportional to scale divided by depth instead of one, allowing a much smaller multiplicity ramp.
