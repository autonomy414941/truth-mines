Status: open

# Three-port rounding for the metric TSP subtour relaxation

Goal: certify a uniform local four-thirds rounding law for three-port blocks with prescribed unit pairs, and glue them over bridgeless cubic quotients. This is a restricted family; the general metric TSP conjecture remains open.

[Truth Mines draft PR 519](https://github.com/tomato414941/truth-mines/pull/519) at 4560591b has the exact seven- and nine-slot results and complete real eleven-slot coverage through thirteen positive residual edges, with all 8,727 unit-free thirteen-edge extreme orbits certified. It also includes a fourteen-edge example with a positive port triangle. The standard certificate suite and submission gate passed.

Subsequent finite result, pending PR update: the maximal fourteen-edge class has 7,593 weighted extreme orbits, representing 17,440,128 fixed-label points. All 7,593 laws passed exact replay. Complementary results then cover every real eleven-slot local point. The full candidate regeneration and packaging checks are in progress.

Structural direction: maximum support forces a tight set consisting of two prescribed pairs. An exact seven-to-nine-slot example shows that an arbitrary fixed compressed law need not have a lift preserving its joint boundary multiplicities. A different robust law on the expansion works; this obstructs a proof shortcut, not the four-thirds statement. Next target is a boundary-law selection rule that permits these contractions at larger sizes.
