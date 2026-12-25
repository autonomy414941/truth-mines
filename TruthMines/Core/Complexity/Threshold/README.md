# Threshold circuits, `TC⁰` and `NC¹`

Lean namespace `TruthMines.Core.Complexity.Threshold`. Import [DepthTwo](DepthTwo.lean) for everything, [SelfReduction](SelfReduction.lean) for the criterion, or [Circuit](Circuit.lean) alone for the model and the two classes.

Everything here is classical. Nothing in this directory decides whether `TC⁰ = NC¹`; that question is open. The directory states it in Lean, reduces it to one explicit language, proves the known amplification of lower bounds for that language, and proves the known lower bound for depth two.

- [Circuit](Circuit.lean) defines the circuit model: a topologically ordered gate DAG on `n` Boolean inputs with `NOT` gates and unbounded fan-in threshold gates `Th_t`, which accept when at least `t` of their input wires are true. `AND`, `OR`, `MAJORITY` and the constants are instances. A wire may enter a gate several times, which acts as a positive integer weight, so `Circuit.wires` counts wires with multiplicity. Depth counts threshold gates on a longest input-to-output path; negations are free.
  - `TC0`: languages `L ⊆ {0,1}*` for which constants `d`, `c` exist such that every length `n` has a circuit of depth at most `d` with at most `n ^ c + c` gates and wires deciding the words of length `n`.
  - `NC1`: the same with fan-in at most two, depth at most `c * ⌊log₂ n⌋ + c` and at most `n ^ c + c` gates. A threshold gate on at most two wires is a constant, the identity, `AND` or `OR`.
- [Formula](Formula.lean) defines Boolean formulas over binary `AND`/`OR`, `NOT` and constants, the composition `Dag.plug` of gate DAGs, and the layout `BForm.toCircuit` of a formula of depth `D` as a fan-in two circuit of depth at most `D` with fewer than `2 ^ (D + 1)` gates.
- [CarrySave](CarrySave.lean) builds `BForm.thrForm t k fs`, a formula accepting when at least `t` of the `k` formulas `fs` accept, of depth at most `16 * Nat.size k + 3` above the deepest of them. It is carry-save addition (Wallace 1964, Ofman 1962): layers of full adders replace three numbers by two, a balanced tree of such layers adds the `k` bits in depth `O(log k)`, and the final comparison is expanded by cases on `2 * Nat.size k` digit formulas.
- [Inclusion](Inclusion.lean) unfolds a threshold circuit into a formula, replacing each gate by `thrForm`, and proves `TC0_subset_NC1`.
- [FormulaEvaluation](FormulaEvaluation.lean) defines `NandTreeLang`, the words on which the complete binary `NAND` tree of height `⌊log₂ |w|⌋` accepts, and proves that it is complete for the question.
- [SelfReduction](SelfReduction.lean) proves that circuits for `NAND` trees compose along the tree (`TreeCkt.comp`) and derives the size amplification `TreeCkt.amplify` and the resulting criterion for `TC⁰ ≠ NC¹`.
- [DepthTwo](DepthTwo.lean) proves the instances `d ≤ 2` of that criterion: complete `NAND` trees have no threshold circuits of depth two and polynomial size. This is the discriminator method of Hajnal, Maass, Pudlák, Szegedy and Turán (*J. Comput. System Sci.* 46 (1993), 129–154) with Lindsey's lemma for the inner product modulo two.

## Main theorems

```lean
import TruthMines.Core.Complexity.Threshold.SelfReduction
open TruthMines.Core.Complexity.Threshold

#check @Circuit.exists_fanIn_two
#check TC0_subset_NC1                  -- TC0 ⊆ NC1
#check nandTreeLang_mem_NC1            -- NandTreeLang ∈ NC1
#check NC1_subset_TC0_of_nandTreeLang  -- NandTreeLang ∈ TC0 → NC1 ⊆ TC0
#check TC0_eq_NC1_iff                  -- TC0 = NC1 ↔ NandTreeLang ∈ TC0
#check @TreeCkt.comp
#check @TreeCkt.amplify
#check TC0_ne_NC1_iff_no_small_treeCkt
```

and, with `import TruthMines.Core.Complexity.Threshold.DepthTwo`,

```lean
#check @Lvl.card_le                    -- discriminator bound for depth two
#check @corr_ip_rect_sq_le             -- Lindsey's lemma
#check @Lvl.two_pow_le_of_ip           -- HMPST depth-two lower bound for inner product mod 2
#check @TreeCkt.two_pow_le             -- TreeCkt (6 * r + 2) 2 s → 2 ^ 2 ^ (r - 1) ≤ 2 * (s + 2) ^ 2
#check no_small_treeCkt_of_le_two      -- the criterion's lower bounds for d ≤ 2
#check nandTreeLang_not_depth_two      -- NandTreeLang has no polynomial-size depth-two circuits
#check @Lvl.exists_wcorr               -- weighted discriminator lemma, one level at any depth
#check @TreeCkt.exists_depth_two_wcorr -- depth three yields a depth-two correlate for every weighting
```

`Circuit.exists_fanIn_two`: a threshold circuit of depth `d` whose gates have fan-in at most `k` is equivalent to a circuit of fan-in at most two and depth at most `(16 * Nat.size k + 4) * d + 1`.

`TC0_eq_NC1_iff`: `TC⁰ = NC¹` holds exactly when balanced `NAND`-tree evaluation has polynomial-size constant-depth threshold circuits. The forward direction is `nandTreeLang_mem_NC1`. For the converse, a fan-in two circuit of depth `D` unfolds into a formula of depth at most `36 D + 1`, which is a complete `NAND` tree of twice that height with literals and constants at its leaves (`embed`, `eval_embed`); substituting these leaves into a threshold circuit for the tree adds one layer of gates (`Circuit.subst`).

## Amplification

`TreeCkt H d s` says that the complete `NAND` tree of height `H`, on `2 ^ H` leaves, has a threshold circuit of depth at most `d` with at most `s` gates and wires.

`TreeCkt.comp`: from `TreeCkt H₁ d₁ s₁` and `TreeCkt H₂ d₂ s₂` follows `TreeCkt (H₁ + H₂) (d₂ + d₁) (2 ^ H₁ * s₂ + s₁)`. The tree of height `H₁ + H₂` is the tree of height `H₁` over `2 ^ H₁` trees of height `H₂` on disjoint blocks of leaves (`nandTree_add`), and the circuits are composed the same way.

`TreeCkt.amplify`: if `TreeCkt H d (A * 2 ^ ((k + 1) * H))` for every `H`, then for all `t` and `h₀`

```
TreeCkt (((k + 1) ^ (t + 1) - k ^ (t + 1)) * h₀) ((t + 1) * d) ((t + 1) * A * 2 ^ ((k + 1) ^ (t + 1) * h₀)).
```

With `N = 2 ^ (((k + 1) ^ (t + 1) - k ^ (t + 1)) * h₀)` leaves the size is `(t + 1) * A * N ^ (1 + ε)` for `ε = 1 / (((k + 1) / k) ^ (t + 1) - 1)`: the excess over linear size decays exponentially in the depth `(t + 1) * d`. Each step puts the given polynomial-size family, on trees of height `(k + 1) ^ (t + 1) * h₀`, over the family built so far.

`TC0_ne_NC1_iff_no_small_treeCkt`: `TC⁰ ≠ NC¹` holds exactly when for all `d`, `A`, `k` there are `t` and `h₀` for which the conclusion of `TreeCkt.amplify` fails. For `t = 0` this is the polynomial lower bound; the content is that failure for any `t` suffices. This is the amplification of Allender and Koucký (*J. ACM* 57 (2010), Article 14) in the quantitative form of Chen and Tell (*STOC* 2019, 34–41), carried out for this language. A lower bound `N ^ (1 + ε_D)` at every depth `D`, with `ε_D` decaying slower than every exponential `c ^ (-D)`, `c > 1`, would give the separation. Chen and Tell report that bounds of this shape are known for some `NC¹`-complete functions only with a fixed `c ≈ 2.41`. No such bound is formalized here, and none is claimed for `NandTreeLang`.

## Depth two

`no_small_treeCkt_of_le_two`: for `d ≤ 2` and all `A`, `k` the lower bound of the criterion holds, already with `t = 0`. The inner product modulo two on `2 ^ r` pairs of variables is a substitution instance of the tree of height `6 * r + 2` (`ipTree`), a threshold gate on literals is a sum of rectangles, and the sign of the inner product sums to at most `2 ^ (3 m / 2)` over a rectangle on `m + m` variables (`corr_ip_rect_sq_le`), so no gate below the top gate of a small depth-two circuit correlates with it (`Lvl.card_le`). The same argument does not reach depth three: the inner product itself has small threshold circuits of depth three, and for any other target the gates below the top gate are depth-two circuits, for which no correlation bound of this kind is known. `d = 3` is the first open instance of the criterion. For it only the first step is formalized: by `TreeCkt.exists_depth_two_wcorr`, a depth-three circuit with `s` gates and wires for the tree of height `H` yields, for every weighting `μ ≥ 0` of the inputs, a function of depth two with fan-in at most `s` whose `μ`-correlation with the tree is at least a `1 / (4 * s + 3)` fraction of the total weight (`Lvl.exists_wcorr` is the same statement at every depth). A polynomial lower bound for depth three would follow from weightings under which no small function of depth two correlates with the tree; no such weighting is known.

## Scope

The inclusion `TC⁰ ⊆ NC¹` and the completeness of formula evaluation for `NC¹` under projections are textbook facts (see for example Vollmer, *Introduction to Circuit Complexity*, Springer 1999). The constants `16` and `36` are those of this construction and are not optimized.

The classes are non-uniform. `TC⁰` is defined with unweighted threshold gates and polynomially many wires, which is the usual class: a weighted threshold gate with arbitrary integer weights is computed by a polynomial-size depth-two circuit of such gates (Goldmann, Håstad and Razborov, *Computational Complexity* 2 (1992), 277–300). That simulation is not formalized here.

## References

- **C. S. Wallace (1964)**, *A Suggestion for a Fast Multiplier*, IEEE Trans. Electronic Computers EC-13 (1964), 14–17; **Yu. P. Ofman (1962)**, *On the Algorithmic Complexity of Discrete Functions*, Dokl. Akad. Nauk SSSR 145 (1962), 48–51: carry-save addition and logarithmic-depth threshold formulas (`BForm.csaSum`, `BForm.csaCarry`, `BForm.csum`, `BForm.thrForm`, `BForm.eval_thrForm`, `BForm.depth_thrForm_le`).
- **H. Vollmer (1999)**, *Introduction to Circuit Complexity: A Uniform Approach*, Springer, 1999 (Ch. 1 & Ch. 4): threshold circuits, `TC⁰ ⊆ NC¹` (`Circuit.exists_fanIn_two`, `TC0_subset_NC1`), and completeness of balanced formula evaluation for `NC¹` (`nandTreeLang_mem_NC1`, `NC1_subset_TC0_of_nandTreeLang`, `TC0_eq_NC1_iff`).
- **E. Allender and M. Koucký (2010)**, *Amplifying Lower Bounds by Means of Self-Reducibility*, J. ACM 57(3) (2010), Article 14; **L. Chen and R. Tell (2019)**, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower Bounds*, STOC 2019, 34–41: self-reducibility and size amplification for balanced `NAND` trees (`TreeCkt.comp`, `TreeCkt.amplify`, `TC0_ne_NC1_iff_no_small_treeCkt`).
- **A. Hajnal, W. Maass, P. Pudlák, M. Szegedy, and G. Turán (1993)**, *Threshold Circuits of Bounded Depth*, J. Comput. System Sci. 46(2) (1993), 129–154 (Lemma 3.3 & Section 3): weighted discriminator lemma (`Lvl.exists_wcorr`, `Lvl.card_le`), Lindsey's lemma for inner product modulo two (`corr_ip_rect_sq_le`, `rectBound_ip`), and exponential depth-two threshold circuit lower bounds (`Lvl.two_pow_le_of_ip`, `TreeCkt.two_pow_le`, `no_small_treeCkt_of_le_two`, `nandTreeLang_not_depth_two`).
