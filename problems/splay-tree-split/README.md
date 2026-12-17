# The splay tree split conjecture

Status: closed

For an arbitrary initial binary search tree with n keys, does every sequence which splits once at each key cost O(n)? At each operation, splay the chosen key to the root of its current component and delete it, leaving the two resulting trees independent. Cost counts the visited nodes including the split key.

* Literature. [Chmel et al.](https://arxiv.org/abs/2607.18498) Appendix D gives O(n log log n (log log log n)²) and describes the conjecture of Lucas. This is a central special problem in dynamic optimality. The deque problem restricts the operations to extreme keys.
* **Closed as an external duplicate, source inspection.** The broader prior-art check surfaced [the tracked implementation](https://github.com/cslib-community/cslib-frontier/issues/12143). [Renfei Zhou’s merged Lean proof](https://github.com/cslib-community/cslib-frontier/pull/12435) of December 8 includes [the exact linear cost statement](https://github.com/cslib-community/cslib-frontier/blob/91d99e58edbcd4082a23b08694539b5921444497/CslibFrontier/DataStructure/SplayTree/Split/Splay.lean#L467-L474). I checked the quantifiers for arbitrary ordered trees and key lists and the split-and-delete operation with rotations plus one. This covers the requested permutation setting. I did not independently rebuild that project. No new result or submission. General dynamic optimality remains a different question.
