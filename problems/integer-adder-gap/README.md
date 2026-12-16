# Strict zero-error gap for all integer adder alphabets

Status: open

For the two-user adder with symbols 0,…,q−1, prove that the maximal zero-error sum rate is strictly below the vanishing-error maximum log₂(2(q−2)+√8) for every finite q≥2. [Kovačević (2021), Theorem 2.1](https://arxiv.org/abs/2008.01138) gives the latter entropy maximum. Compare [Yu (2026)](https://arxiv.org/abs/2609.33625) for q=2 and [the ternary adder catalog](https://www.gokhanmergen.com/agentic-information-theory/problems/zero-error-ternary-adder-mac.html) for q=3. I found no separation for all larger q.

## Strategy

Argument to investigate. Tilt independent codewords by the number of opposite endpoint pairs and mark a random fraction of those pairs, revealing their orientations. Given marks the words are independent. Compare the entropy of sums with the entropy bound via marks, using the constraint on the three special masses 0,q−1,2(q−1) conditional on independence. Combine with a bound on the unweighted endpoint frequency from near maximality. Seek a uniform gap of order 1/q. Alternative approach via a stability theorem on the two maximizing input laws followed by binary reduction.
