# A one-line integrating factor for the spinor nonvanishing step

For [ParallelPairs](ParallelPairs.md), (4)–(5), here is a weaker estimate with the same application and no division by a possibly vanishing spinor norm. Set U=N², A=x(1+qx). On a large fixed shell and further out, shrink q so 2C(1/R+q)≤1/4. Differentiating the angular integral of the squared norm directly gives

    U′≤5U/(4A)+2Ne≤3U/(2A)+4Ae².

Choose any distant sphere S with U(S)≥1 and set

    H(x)=U(x)+4∫_x^S Ae²,     F=x⁻¹+q.

Then 2AH′≤3H, H≥0 and F′=−F/A. Thus (H² F³)′≤0. At x≥1 with q≤1 we obtain

    8(U(x)+4C₁q²)²≥q³

using the energy budget ∫Ae²≤C₁q². In particular for any K with 8(K+4C₁)² q<1, U(x)>K q². This gives exactly the ratio needed in Rellich compactness, uniformly on the fixed shell. All seven statements including the finite-interval differential and integral implication shell_nonvanishing in RadialDefect.lean passed Lean checks with standard axioms. The geometric spinor inputs remain on paper.
