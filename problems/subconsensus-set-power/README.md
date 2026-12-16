# Set agreement below two-process consensus
Status: open

## Target
[Daian, Losa, Afek and Gafni, DISC 2018, p. 17:15](https://drops.dagstuhl.de/storage/00lipics/lipics-vol121-disc2018/LIPIcs.DISC.2018.17/LIPIcs.DISC.2018.17.pdf#page=15) ask for a deterministic object of consensus number one solving wait-free 2-set agreement for any number of processes. They also ask about breaking the two-thirds ratio for the number of decisions per participant. Seek unrestricted total operations with no port restrictions. Compare [Zhu, OPODIS 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf) for unrestricted set-and-read-next objects, which give the two-thirds ratio by grouping participants in triples.

## Central gap
A critical pair of operations must fail to give the two callers enough information to tell who went first, even if they can return to the object repeatedly. Yet larger groups need enough information to eliminate all but two proposals.

## Ruled out
* **Lean.** By [the simultaneous contention bound](https://github.com/tomato414941/truth-mines/pull/571), globally commuting or overwriting updates alone cannot suffice for arbitrary process counts.

## Next
Investigate whether ambiguous pairs allow higher-dimensional fillings, and try to construct a type whose ambiguities cannot be made coherent on triples.

## Branch / PR
None.
