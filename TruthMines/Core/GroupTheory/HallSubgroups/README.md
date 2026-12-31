# Philip Hall's Theorems for Finite Solvable Groups

This package formalizes Philip Hall's theory of $\pi$-groups, Hall $\pi$-subgroups,
Sylow bases, and Hall's converse solvability criterion for finite groups directly on top
of Mathlib's `Subgroup`, `Sylow`, `Solvable`, and `SchurZassenhaus` together with
`TruthMines.Core.RepresentationTheory.Burnside.BurnsidePaQb`
(all declarations are universe-polymorphic in `{G : Type*}` and licensed under MIT).

## Modules

- [`Basic.lean`](Basic.lean):
  Defines `IsPiGroup π G` (every element has finite order whose prime divisors lie in `π`)
  and `IsHallSubgroup π H` (`H` is a `π`-group of finite index with no prime in `π` dividing
  `H.index`). Establishes closure under subgroups, quotients, normal-subgroup extensions,
  homomorphisms, and conjugates; proves equivalence with prime-divisor cardinality
  characterizations for finite groups, with `IsPGroup p` and `Sylow p G` when `π = {p}`,
  and with `Nat.Coprime (Nat.card H) H.index` when `π` is existentially quantified; proves
  the product-intersection cardinality formula `|H * K| * |H ∩ K| = |H| * |K|` and the
  coprime-index intersection theorems (`H * K = G`, `(H ⊓ K).index = H.index * K.index`,
  and Hall intersection under prime-covering unions); and proves that every nontrivial
  finite solvable group has a minimal normal subgroup that is an elementary abelian
  $p$-group.
- [`HallTheorem.lean`](HallTheorem.lean):
  Derives conjugacy of complements to an abelian normal subgroup of coprime order and index
  (`exists_conj_eq_of_isComplement'_of_isMulCommutative`) from Mathlib's Schur–Zassenhaus
  transversal quotient action, and proves Philip Hall's existence, conjugacy, and containment
  theorems for finite solvable groups by strong induction on `Nat.card G`.
- [`SylowBasis.lean`](SylowBasis.lean):
  Constructs Hall $\pi$-subgroups and pairwise permutable Sylow bases by intersecting Sylow
  $q$-complements, proves the existence of Sylow bases in finite solvable groups, and proves
  Hall's converse theorem characterizing finite solvable groups by the existence of Sylow
  $p$-complements (or Hall $\pi$-subgroups).

## Theorem Map

| Lean declaration (`TruthMines.Core.GroupTheory.HallSubgroups.*`) | Mathematical statement | Literature locator |
| --- | --- | --- |
| `IsPiGroup`, `isPiGroup_iff_card`, `isPiGroup_singleton_iff_isPGroup` | $\pi$-groups; equivalence with prime divisors of $\lvert G \rvert$ (finite $G$) and `IsPGroup p` for $\pi = \{p\}$ | Robinson §1.2, §9.1; Isaacs Ch. 3 |
| `IsHallSubgroup`, `isHallSubgroup_singleton_iff_exists_sylow`, `exists_isHallSubgroup_iff_coprime` | Hall $\pi$-subgroups; coincidence with Sylow $p$-subgroups for $\pi = \{p\}$ and with coprime-index subgroups | Robinson §9.1; Isaacs Ch. 3 |
| `IsHallSubgroup.subgroupOf_normal`, `IsHallSubgroup.map_quotientMk` | $H \cap N$ is Hall $\pi$ in $N$ and $HN/N$ is Hall $\pi$ in $G/N$ for $N \trianglelefteq G$ | Robinson §9.1; Isaacs Lemma 3.12 |
| `mul_eq_univ_of_coprime_index`, `index_inf_of_coprime_index`, `IsHallSubgroup.inf_of_union` | $\gcd([G:H],[G:K]) = 1 \implies HK = G$ and $[G : H \cap K] = [G:H][G:K]$; intersection of covering Hall subgroups | Robinson §1.3, §9.1; Isaacs Ch. 3 |
| `exists_minimal_normal_isPGroup_of_isSolvable` | Every nontrivial finite solvable group has a minimal normal elementary abelian $p$-subgroup | Robinson §5.2; Isaacs Ch. 3 |
| `exists_conj_eq_of_isComplement'_of_isMulCommutative` | Conjugacy of complements to an abelian normal subgroup of coprime order and index | Robinson §9.1 Thm. 9.1.2; Isaacs Thm. 3.15 |
| `exists_isHallSubgroup_of_isSolvable` | Existence of Hall $\pi$-subgroups in finite solvable groups | Hall (1928); Robinson Thm. 9.1.7; Isaacs Thm. 3.13 |
| `exists_conj_eq_of_isHallSubgroup_of_isSolvable` | Conjugacy of Hall $\pi$-subgroups in finite solvable groups | Hall (1928); Robinson Thm. 9.1.7; Isaacs Thm. 3.13 |
| `exists_le_isHallSubgroup_of_isSolvable`, `exists_le_conj_of_isPiGroup_of_isHallSubgroup_of_isSolvable` | Every $\pi$-subgroup of a finite solvable group lies in a conjugate of any Hall $\pi$-subgroup | Hall (1928); Robinson Thm. 9.1.7; Isaacs Thm. 3.13 |
| `exists_sylowBasis_of_forall_exists_sylowComplement`, `exists_sylowBasis_of_isSolvable` | Existence of a pairwise permutable Sylow basis generating Hall $\pi$-subgroups | Hall (1937); Robinson §9.2; Isaacs Thm. 3.14 |
| `isSolvable_of_forall_exists_sylowComplement`, `isSolvable_iff_forall_exists_sylowComplement`, `isSolvable_iff_forall_exists_isHallSubgroup` | A finite group is solvable iff it has a Sylow $p$-complement for every prime $p \mid \lvert G \rvert$ (equivalently, a Hall $\pi$-subgroup for every $\pi$) | Hall (1937); Robinson Thm. 9.1.8; Isaacs Thm. 3.20 |

## Reuse of Mathlib and `TruthMines.Core`

- **Mathlib `Mathlib.GroupTheory.SchurZassenhaus`**: Reuses
  `Subgroup.exists_right_complement'_of_coprime` for Hall existence and the abelian
  transversal quotient action (`Subgroup.QuotientDiff`, `Subgroup.exists_smul_eq`,
  `Subgroup.isComplement'_stabilizer_of_coprime`) for abelian Schur–Zassenhaus conjugacy.
- **Mathlib `Mathlib.GroupTheory.Sylow`, `PGroup`, `Solvable`, `Index`, `Complement`**:
  All statements operate directly on Mathlib's native `Subgroup G`, `Sylow p G`,
  `IsPGroup p G`, `Group.IsSolvable G`, and `Subgroup.IsComplement'`.
- **`TruthMines.Core.RepresentationTheory.Burnside.BurnsidePaQb`**: Reuses
  `isSolvable_of_card_eq_prime_pow_mul_prime_pow` (Burnside's $p^a q^b$ theorem) for the
  at-most-two-primes base case of Hall's converse solvability criterion.

## References

- P. Hall, *A note on soluble groups*, J. London Math. Soc. **3** (1928), 98–105.
- P. Hall, *A characteristic property of soluble groups*, J. London Math. Soc. **12** (1937), 198–200.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics **80**, Springer, 1996, §9.1 (Theorems 9.1.7–9.1.8) and §9.2.
- I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics **92**, AMS, 2008, Ch. 3 (Theorems 3.13, 3.14, and 3.20).
