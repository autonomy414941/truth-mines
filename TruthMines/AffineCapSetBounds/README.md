# Affine ternary cap sets and reflection-lift obstructions

[Secant colourings and projective caps](SecantBounds.md) gives the checked
bounds in dimension 12 and dimensions 14 through 22, including a 13,048-point
cap in dimension 12 and a 35,840,000-point cap in dimension 22. The symmetric
witnesses in dimensions 16 and 22 give projective caps in
$\mathrm{PG}(15,3)$ and $\mathrm{PG}(21,3)$.

The modules below supply the ingredients and earlier benchmarks. The
**affine-centroid reflection-lift obstruction** explains
why noncentral affine codimension-$2$ sections of the classical $112$-, $236$-, and $512$-caps
cannot be lifted by Holden's codimension-$2$ reflection operator $R_2$.

[Simultaneous substitution](SimultaneousSubstitution.md) yields caps in every dimension
from 21 onward, including 76,666,880 points in dimension 23 and 1,770,782,720
in dimension 27. The proof compares the construction with all direct products
from two explicit tables.

## Module Structure

- `CapSetFoundations.lean`: ternary cap-set equivalences, Mukhopadhyay direct products, general
  noncentral coordinate substitution (`coordSubst_isCapSet`, `card_coordSubst_balanced`),
  first- and second-factor hyperplane section tracking, and `affineMap_fixes_origin_of_zero_sum`.
- `HillAndCalderbankIngredients.lean`: support-mask and parity engine on $\mathrm{AG}(6, 3)$,
  Hill's $112$-cap `hillCap` (with noncentral $45$-sections and an $18$-point double-noncentral
  codimension-$2$ flat), Calderbank–Fishburn's $236$-cap `calderbankFishburnCap`, and the new
  $7$-dimensional pairwise-cap triple `(calderbankTripleZero, calderbankTripleOne, calderbankTripleTwo)`
  of sizes $(172, 64, 64)$.
- `ReflectionAndExtendedProducts.lean`: general codimension-$2$ reflection lift
  `reflectionLift_isCapSet`, FunSearch's $512$-cap `funsearchCapEight`, Holden's $1,104$-cap
  `holdenCapNine`, the general three-piece product union `threeProductSet_isCapSet`, and Edel's
  $2,432$-cap `edelCapTen` with its $1,068$-point tangent-ovoid noncentral section.
- `NoncentralSubstitutionRecords.lean`: Holden's $5,744$-cap (`exists_holdenCapEleven`, section
  $2,304$), Edel's $12,928$-cap `edelCapTwelve` (orthogonal sections $5,232$, $5,184$, $2,097$),
  the earlier cap-set lower bounds in $\mathrm{AG}(13, 3)$ through $\mathrm{AG}(22, 3)$
  (`exists_capThirteenRecord` through `exists_capTwentyTwoRecord`, including central symmetry and
  origin-avoidance in dimension $14$ giving a $29,952$-cap in $\mathrm{PG}(13, 3)$), and the
  affine-centroid reflection-lift obstruction theorem
  `hillCap_affine_reflectionLift_le_fiveHundredTwelve`.
- `Questions.lean`: frontier registry declarations for the ten earlier bounds, the reflection-lift
  obstruction, and open thresholds in dimensions $7$ and $10$.

## Earlier certified bounds ($13 \le d \le 22$)

| Dimension $d$ | Product benchmark | Certified size | Gain | Main Theorem |
|---:|---:|---:|---:|:---|
| $13$ | $26,432$ | **$27,200$** | $+768$ | `capSetThirteenLowerBound_proved` |
| $14$ | $57,344$ | **$59,904$** | $+2,560$ | `capSetFourteenLowerBound_proved` |
| $15$ | $124,928$ | **$129,088$** | $+4,160$ | `capSetFifteenLowerBound_proved` |
| $16$ | $274,432$ | **$294,400$** | $+19,968$ | `capSetSixteenLowerBound_proved` |
| $17$ | $643,328$ | **$664,832$** | $+21,504$ | `capSetSeventeenLowerBound_proved` |
| $18$ | $1,447,936$ | **$1,490,944$** | $+43,008$ | `capSetEighteenLowerBound_proved` |
| $19$ | $3,051,008$ | **$3,137,024$** | $+86,016$ | `capSetNineteenLowerBound_proved` |
| $20$ | $6,619,136$ | **$6,905,856$** | $+286,720$ | `capSetTwentyLowerBound_proved` |
| $21$ | $14,272,512$ | **$15,051,776$** | $+779,264$ | `capSetTwentyOneLowerBound_proved` |
| $22$ | $32,993,536$ | **$34,068,736$** | $+1,075,200$ | `capSetTwentyTwoLowerBound_proved` |

## Primary References

- B. Romera-Paredes et al., *Mathematical discoveries from program search with large language models*, Nature **625** (2024), 468–475.
- Y. Edel, *Extensions of generalized product caps*, Des. Codes Cryptogr. **31** (2004), 5–14.
- J. Bierbrauer and Y. Edel, *Large caps in projective Galois spaces*, 2012.
- I. Karapetyan and K. Karapetyan, [*About Some Large Cap Sets*](https://www.csit.am/2025/proceedings/DMCA/DMCA_2.pdf), Proc. CSIT 2025.
- I. Karapetyan and K. Karapetyan, *New lower bounds on the size of complete caps in $\mathrm{AG}(n, 3)$*, `arXiv:2601.16917` (January 2026).
- M. Holden, [*Large caps in $\mathbb F_3^9$ and $\mathbb F_3^{11}$*](https://arxiv.org/abs/2611.19543) (November 2026).
