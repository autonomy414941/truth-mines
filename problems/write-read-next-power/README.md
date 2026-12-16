# The set agreement power of unrestricted write-and-read-next objects

Status: solved

[Daian, Losa, Afek and Gafni, DISC 2018, §§3,7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol121-disc2018/LIPIcs.DISC.2018.17/LIPIcs.DISC.2018.17.pdf#page=5) define WRN_d and give a grouping protocol. [Zhu, OPODIS 2025, pp. 2 and 17](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=2) notes the gap for unrestricted reuse. Afek, Daian and Gafni already treat two-process consensus in [Lemma 4.1](https://arxiv.org/pdf/1709.06808#page=5).

Lean. [#712](https://github.com/tomato414941/truth-mines/pull/712) proves that the kth set agreement number for WRN_d and SRN_d is k + floor(k/(d−1)) for every d≥2. More generally the optimal deterministic wait-free decision count is n−floor(n/d) if the graph of allowed write-to-read pairs has directed girth d. See ReadNext.sharp and ReadNext.power. Compiled verification, downstream build and static submission checks passed. The first registry pass had GitHub rate-limit errors and the second completed.

Lean. In the Interference execution complex all pending actions are compatible. A solution must have a legal log at dimension ≤k in which all n processes are frozen. For a batch of size <d, one written slot has no outgoing neighbor among the written slots. The last writer there has a stable reply. Thus a batch of m events freezes at most d(m−1)/(d−1) processes. This proves n(d−1)≤dk with arbitrary copies, overwrites, snapshots and simultaneous observation of all outgoing neighbors on a post. The matching protocol uses full groups of d on a shortest cycle. Publish, set one bit observing the successor's bit, and read the selected proposal. The first signal and its predecessor must select the same source if both return.

Argument. This distinguishes every pair d<e by the (d,d−1) task and rules out implementing WRN_d from WRN_e. General object implementation in the reverse direction remains open.

Human guidance. Move to a genuinely distinct flagship problem outside this cluster.
