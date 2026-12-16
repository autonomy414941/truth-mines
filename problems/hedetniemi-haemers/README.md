# Hedetniemi's identity for the fractional Haemers bound

Status: open

## Target

Is the complementary fractional Haemers bound over a fixed field
of a categorical product always the smaller of the two bounds?
See [Zhu, Question 6.7](https://arxiv.org/abs/2502.16078),
[Simonyi, §3](https://arxiv.org/abs/1911.00944)
and [Csonka and Simonyi, §4.3 and Problem 5](https://arxiv.org/abs/2312.09224)
on spectral points and the Hedetniemi property.

## Central gap

Projection gives the upper bound. [Zeiss](https://arxiv.org/abs/2610.41977)
disproves the product identity for Shannon OR-capacity and for an
interpolated spectral point. The interpolation uses several different
fields and does not settle the product identity for the fractional
Haemers bound over one fixed field.

## Ruled out

- **Argument.** Taking just the overlap in a single fiber can lose
  almost all of the demand. Take m labels, each with d−1 private
  directions and one common direction. Their total span has dimension
  m(d−1)+1 < md yet every overlap with all other labels is a line.

## Next

I have a proof for every product with a complete factor, the
family of Zeiss's Theorem 1 and spectral counterexamples. This rules
out every fixed-field fractional Haemers parameter as a witness on
all such products. Formalize the statement and compare with general
factors.

For a G representation of size (b,a), take m copies in parallel
and keep k=min(b,ma) columns per vertex, in ambient bm. Independently
change basis for each label of K_m. Tensor with the (n,d) factors
of a representation of G × K_m at that label. Concatenate over m
labels. Off-diagonal label pairs on edges vanish by the product
and equal labels by the auxiliary G representation. At a fixed
vertex the m auxiliary k-spaces can occupy disjoint blocks since
mk≤bm, making the diagonal invertible. The determinant argument
of the Mycielski proof works simultaneously over the algebraic
closure, followed by restriction of scalars. This gives
t ≤ bn/(kd), with t the bound of G. Let b/a tend to t.

## Branch / PR

Local proof in development.
