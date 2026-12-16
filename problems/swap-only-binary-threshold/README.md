# Can swap-only bits beat 2n−1 for binary consensus?

Status: open

[Ovens, The Space Complexity of Consensus from Swap, §6](https://arxiv.org/pdf/2305.06507v2#page=23) asks whether 2n−1 can be beaten with binary swaps. Target the model with no reads, distinguished explicitly in the proof guides for BitConsensus and SwapUpper. The separate binary-consensus-space card concerns readable swaps.

Lean evidence. BitConsensus achieves 2n−2 with reads. For swaps alone, SwapCodes implies 3(n−1)≤2b and SwapUpper gives the correct linear order, leaving the threshold unresolved.

Exploration by argument. With k=n−1 let each bit have k home slots and exchange a private bit against successive home slots. Mismatches move tokens into their home, a monotone process. A worker holding bit v and seeing all k home slots match v has evidence of k+1 such votes, and could try converting an away slot. The difficulty is that k workers may have old authorizations when an opposite decision occurs. A single authorized conversion retaining the private bit can then count twice. Look for an algorithm preserving a bound on pending writes and bad positions together, or a stronger distance argument refuting feasibility.
