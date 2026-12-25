# Six-Colouring Finite Unit-Distance Graphs in the Plane

Every finite unit-distance graph in the real Euclidean plane with at most $348{,}200$ edges
admits a proper $6$-colouring.

## Main Result

- [`Statement.lean`](Statement.lean): defines `Plane` and `Claim.six_colours_of_card_le`.
- [`Solution.lean`](Solution.lean): proves `six_colours_of_card_le : Claim.six_colours_of_card_le`.

## Proof Structure

The proof constructs a periodic six-colouring of the plane with wavy strip boundaries
(`WaveArcs.lean`, `WaveChoices.lean`, `Placement.lean`), bounds the averaged endpoint-overlap
measure over random translations and rotations using certified discrete mesh profiles
(`Grid.lean`, `MeshWindows.lean`, `LayerCertificate.lean`, `AnchorCertificate.lean`), and
discharges the finite balance inequality by kernel reduction in [`WaveBound.lean`](WaveBound.lean).
