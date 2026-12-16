# Minimum disjoint binary affine partition

Status: open

Latest outcome: Draft PR #540 head 31d44b21 proves that any point map preserving the designated planes agrees on the graph points with an affine map induced by the original unit images. If pairs and quartets exhaust the even-parity direction space, any exact plane-preserving map must have full affine width. A simple direct proof establishes this for one edge plus one isolated vertex (7 bits rather than the pair-count lower bound of 6), and a dependency-free exact enumeration validates that graph plus the star, path, triangle with a pendant edge, and four-cycle. All five attain width one above the counting lower bound. The checker was replayed in hosted JavaScript and the static gate passed.

This criterion applies to exact plane preservation in both directions, not reflection alone. The examples do not yield an asymptotic improvement. Draft unchanged.
