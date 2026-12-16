# Set agreement below two-process consensus
Status: solved

## Target
[Daian, Losa, Afek and Gafni, DISC 2018, p. 17:15](https://drops.dagstuhl.de/storage/00lipics/lipics-vol121-disc2018/LIPIcs.DISC.2018.17/LIPIcs.DISC.2018.17.pdf#page=15) ask for a deterministic object of consensus number one solving wait-free 2-set agreement for any number of processes. They also ask about breaking the two-thirds ratio for the number of decisions per participant. Seek unrestricted total operations with no port restrictions. Compare [Zhu, OPODIS 2025](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf) for unrestricted set-and-read-next objects, which give the two-thirds ratio by grouping participants in triples.

## Central gap
A critical pair of operations must fail to give the two callers enough information to tell who went first, even if they can return to the object repeatedly. Yet larger groups need enough information to eliminate all but two proposals.

## Ruled out
* **Lean.** By [the simultaneous contention bound](https://github.com/tomato414941/truth-mines/pull/571), globally commuting or overwriting updates alone cannot suffice for arbitrary process counts.

* **Argument.** A one-call direct selector cannot handle four distinct proposals. Make an arc from a to b when b after a selects a. Both directions on any pair would solve two-process consensus. Each a must have at least two out-neighbors, since with two non-neighbors b,c after a, a third proposal forces both b and c to change their solo-after-a replies when preceded by the other. This gives consensus from the state after a as well. Eight arcs cannot fit in six pairs.

## Progress
A construction using blind pulses. Before the first pulse, record the first two marks (possibly repeated) in order, ignoring further marks. On the first pulse with argument u, seal the object with two choices. F is the first mark, or fixed default if no marks. M is the minimum of the two marks if both present, otherwise u. One pulse exposes no value, two pulses expose F, then each pulse toggles between F and M. Reads are passive. Marks and pulses always have a constant reply.

Each caller marks its input, pulses twice with its input, and reads once. At the seal at least one mark is present and both answers are valid. Every reader sees one of those two answers.

For consensus number one, start from a critical pair with opposite first-step valencies and no count yet. With two marks, run both in opposite orders and keep M visible if starting empty, F otherwise. With a mark and pulse, keep M visible when empty (the same u is used) and F otherwise. With two pulses F is identical, and is the current view after both orders. Any pure read or no-op is dealt with by deleting its step, any other pair on a sealed state commutes. To keep the chosen projection visible, when necessary first perform a single pulse before any answer is visible. Thereafter run both processes up to their next pulse in tandem between the two runs, executing those pulses back to back with no intervening observation. A process deciding before reaching the next pulse would decide identically in opposite worlds. While still unsealed, further marks cannot change the matching projection for the initial two-mark pair. Arbitrary unrelated intervening steps are permitted. This works from every initial state.

**Lean, PR #598.** Three letters suffice for a fixed finite type (31 states). Publish proposals in registers. Enumerate all maps from the three letters to process IDs. At each map the processes with candidates in its image do the four-call protocol, proposing a preimage on a fresh instance. At most two members of that triple survive. Later rounds cannot restore lost candidates. Arbitrary interleavings, publication before use and wait-freedom on infinite schedules are verified. Consensus is impossible even with arbitrary banks and proper-subset log helpers. This proves power (1, infinity, infinity, ...).

## Next
The target is solved. Separate question from [Zhu, p. 4:15](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=15) concerns whether equal set agreement power can conceal inequivalent deterministic types without ports.

## Branch / PR
[sub-consensus-pulses, PR #598](https://github.com/tomato414941/truth-mines/pull/598) submitted for review.
