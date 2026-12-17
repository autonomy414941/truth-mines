# Capacity of the independent-noise Gaussian relay channel

Status: open

Determine the capacity with a strictly causal relay as in [AIM 136](https://github.com/MColbrook/AIM/blob/main/problems/136-gaussian-relay-capacity.md). First target the singular regime of equally strong source links and vanishing received relay power t at fixed positive source SNR s.

* Sources (checked). [El Gamal–Gohari–Nair, Theorem 2](https://arxiv.org/abs/2101.11139) strengthen the cutset bound. Decode-forward gives the direct rate at equal links, and Gaussian compress-forward gains order t. [Recent threshold work](https://www.gokhanmergen.com/agentic-information-theory/problems/gaussian-relay-channel-capacity.html) treats total energy per bit when source and relay powers may both vary.
* New argument to check. The generalized eigenvalue constraint in the strengthened converse forces the correlation to be O(t^(1/4)), hence gain O(t^(3/4)). Seek a matching construction via a two-use superchannel and Gaussian partial decode-forward. Use a strictly causal analog copy in slot two and spend the remaining relay power on a coherent old message of source power proportional to √t. Make the private layer positively correlated across the two uses but cancel it with the opposite common covariance. The transfer then gains order √t on the conditional private determinant while losing only order t on the unconditional determinant. Balance the two rates by the Gram comparison and scale separation method of [Alpöge–Anonymous–Claude](https://math.mit.edu/~drew/alpoge-anon-claude/).
