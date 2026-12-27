# Rigidity from the interior of a returning null collar

[Research draft](suspension.tex), with [independent checks](check_suspension.py). Compile twice with pdfLaTeX. The script uses Python 3 and SymPy.

Given a returning affine null collar on the original vacuum side, assume continuity of the coefficients with a positive limiting screen, spacelike positive levels of the affine parameter, and slower than power growth of each tangential derivative of the screen. There is no derivative hypothesis on the lapse or shift coefficients or on the transverse null derivative of the screen. The return map is an isometry for the recovered limiting metric. Where the limiting surface gravity coefficient is positive the metric becomes smooth up to the face and has an actual nonzero local Killing field in the interior. The argument allows zeros of the coefficient between visits and does not require any orbit to close.

For the everywhere degenerate case, bounded tangential screen derivatives through order sixteen give long timelike curves. With a closed section this contradicts timelike volume comparison. For a section with a side, the union of ambient maximizers in the final corollary must escape every fixed region of finite volume.

These are results for review on a specified returning domain. Existence of such a domain and the tangential estimates do not follow here from a compact initial footprint or from an arbitrary weak exit. Related work includes the collaborative one-sided smooth periodic analysis in the 27 December log of w-c1a0, and the argument on generic spacetime jets in [SpacetimeJets](../SpacetimeJets).

The tests compare all ten Ricci components on 100 arbitrary rational metric two-jets, the two screen equations, the norm transport, a nonuniform normalization with 301 irrational returns and the volume and interpolation thresholds. They do not certify estimates or smooth rigidity.
