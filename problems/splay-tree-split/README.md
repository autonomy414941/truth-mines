# The splay tree split conjecture

Status: open

For an arbitrary initial binary search tree with n keys, does every sequence which splits once at each key cost O(n)? At each operation, splay the chosen key to the root of its current component and delete it, leaving the two resulting trees independent. Cost counts the visited nodes including the split key.

* Literature. [Chmel et al.](https://arxiv.org/abs/2607.18498) Appendix D gives O(n log log n (log log log n)²) and describes the conjecture of Lucas. This is a central special problem in dynamic optimality. The deque problem restricts the operations to extreme keys. Searches of the board, recent submissions, the external catalogs and current literature found no solution of arbitrary splits.
* Proposed argument. Use interval placements and costs inspired by Family 379. A zig-zig pairs adjacent intervals on the same side of the split. Price that merge against the change in the two exposed paths in the split forest. Test bounded potential formulas and extremal split sequences computationally.
