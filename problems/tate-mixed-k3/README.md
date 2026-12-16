Status: open

# Mixed Tate for K3 surfaces over finite fields

Goal: prove Tate surjectivity for mixed products. [Draft PR 569](https://github.com/tomato414941/truth-mines/pull/569) gives minimum-dimension and projection-degree results.

## Latest checkpoint

The rank-eight height-four case with minimum abelian dimension five is realized, not just conditional. For theta a root of t^4-5t^2+t+1, the real quartic has group S4, discriminant 6809 and four real roots; the polynomial has factor degrees 1+3 modulo 2 and is irreducible modulo 3. Adjoin the square root of -(6-theta): the norm 1123, prime and prime to the discriminant, gives a single inertia sign flip and hence the full signed Galois group. The trace coefficient -theta(theta+1) selects the unique positive real embedding in (-1,0), giving the Picard-14 CM K3 period with signature (2,6). The rational form embeds in the K3 lattice by successive uses of Meyer's theorem.

Away from finitely many bad or ramified primes, underlying 4-cycles of positive sign product give two disjoint directed CM local orbits of size four. Ito's CM reduction theorem preserves Picard rank and gives height four. The resulting signed valuations are nonzero on every axis and the independent sign flips imply multiplicative independence, hence the stable full signed orbit. The sufficient rational-prime condition has density 48/384=1/8. The earlier minimum-dimension result now gives a fivefold target on infinitely many actual reductions. The explicit arithmetic was replayed and draft PR 569 was updated and passed the static gate. No first correspondence has been constructed.
