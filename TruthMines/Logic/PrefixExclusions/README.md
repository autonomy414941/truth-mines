# A negative answer to Krajíček's prefix-exclusion question

## Question and scope

Jan Krajíček, [A proof complexity conjecture and the Incompleteness theorem](https://doi.org/10.1017/jsl.2023.69), *Journal of Symbolic Logic* 90 (2025), 1206–1210, [Section 2, Problem 2.4](https://arxiv.org/abs/2303.10637).

For a formula with binary code p defining a language A, its exclusion at w says that only finitely many members of A begin with w. The question asks whether some sound polynomial-time theory can, for **each** infinite NP language, supply **some** defining formula whose true exclusions at the prescribed length are all provable. Theorem 2.2 uses length |p| + 1. Step 2 of the displayed generator, taken literally, uses |p| + 2. The construction works simultaneously at every length strictly above |p|. It also works if the prefix length may be chosen separately for each definition.

The answer is negative. For each theory there is a *single* infinite deterministic polynomial-time language that defeats every choice of definition. The argument does not resolve NP versus coNP, the existence of hard proof-complexity generators in general, or the separate propositional result in Section 3 of that paper.

## Proof

Use the prefix-free formula encoding stipulated in Section 2. Enumerate all pairs (p,w) for which the theory proves the exclusion at w for the formula coded by p. At each integer time the enumerator may report one pair. It runs on blank input. It suffices that this relation be computably enumerable.

Write b(p) for the bit 0 followed by p. Accept all words starting in 1. Also accept x if, by time |x|, a pair (p,w) has appeared for which b(p) is a prefix of **both** x and w. This defines the language L without asking whether any formula defines L. In particular L contains at least half of each positive length and is closed under right extension.

Fix any valid p defining L. If a pair (p,w) with w extending b(p) ever appears, all sufficiently long extensions of w are accepted. Soundness says only finitely many are accepted. Thus no such pair appears. Prefix freeness prevents the report for any other code q from admitting a word beginning with b(p). Hence **the entire cylinder at b(p) is empty in L**, and the exclusion at every extension of b(p) is true and unprovable. This also works if the language defined by p merely has the same set of true exclusions as L.

The uniformity in p matters. A bad definition of a particular easy set leaves open the possibility of a better definition. Here every definition fails on its own reserved cylinder for the very same L.

## Machine interface

[Statement.lean](Statement.lean) uses a deterministic finite controller with finitely many binary stacks, initially empty. One tick sees only the control state and the top bit or emptiness of each stack. Each stack may keep its contents, pop once, or push one bit. Two stacks hold the current report. This is an ordinary effective enumeration model. There is no time bound on when a given pair must be reported.

For the intended instantiation, dovetail all formula codes, prefixes and proofs, retaining exactly the valid proofs of the indicated syntactic sentences. Put the code and prefix, first bits on top, on the designated stacks and enter a reporting state. A Turing work tape is represented by two stacks for the strings on either side of the head and the current symbol in finite control. Any finite tape alphabet can use fixed-width blocks of bits, with the finite control tracking a partial block. Enumerating these pairs needs no oracle for truth. The Lean theorem quantifies over all such presentations. It does not implement the syntax of bounded arithmetic.

Membership uses one stopping time t from 0 to n for input length n. Run the blank enumerator for t ticks. Give its report bit and two output stacks to a finite-state reader with the input on a third stack. The reader gets n + 2 ticks. Each tick consults only three tops and the current finite state, and consumes at most one symbol on each stack. Trying the n + 1 times deterministically costs O((n + 1)²) on a multitape machine, including copying the input and clearing the stacks between trials. All stacks are initially empty or length n and grow by at most one bit per tick. The stopping time is the sole choice. No membership information is supplied as advice.

## Verification boundary

The final theorem `TruthMines.Logic.PrefixExclusions.problem_2_4` in [Theorem.lean](Theorem.lean) negates the existence of a presentation covering all infinite languages recognized by the two-phase machines, even when each defining formula is allowed its own choice of prefix length above its code length. The stronger witness in `TruthMines.Logic.PrefixExclusions.negative_answer` includes a reader for the given printer, the entire initial-1 cylinder, right-extension closure, and the conclusion for all definitions and all suffixes. The standard-model meaning of the exclusion sentence is represented by a length cutoff in `Excluded`, equivalent to a finite exceptional set of words. The printed relation is provability of the indicated sentences. The only logical hypothesis used is soundness on these sentences. The arithmetic theory in the paper is a special case.

The five-state `reader` in [Proof/Diagonal.lean](Proof/Diagonal.lean) checks the initial bit and compares the code in parallel with the two tails. `reader_correct` proves its specification, including empty inputs, empty reports and mismatches. `recognizes_diagonal` establishes the exact run bound. The Lean argument works at the machine and language interface. The specialization from the paper's arithmetic syntax to the pair enumeration and the conventional simulation of finitely many stacks by tapes are explained above. Neither the truth predicate nor a complexity class separation is assumed.

## Files and verification

- [Statement.lean](Statement.lean): `module` specification defining the stack enumerator `Printer`, finite-state `Reader`, `Recognizes`, `Excluded`, `Presentation`, `Counterexample`, `NegativeAnswer`, `CoversInfiniteLanguages`, and the claims `Claim.negative_answer` and `Claim.problem_2_4`.
- [Proof/Diagonal.lean](Proof/Diagonal.lean): `module` proof constructing `diagonal`, the five-state `reader`, and the proofs `negative_answer_proof` and `problem_2_4_proof`.
- [Theorem.lean](Theorem.lean): `module` gateway proving `negative_answer : Claim.negative_answer` and `problem_2_4 : Claim.problem_2_4`.
- Landmark record: [landmarks/prefix-exclusions-proof-complexity.json](../../../landmarks/prefix-exclusions-proof-complexity.json).

To build and verify this concept from the repository root:

```bash
lake build TruthMines.Logic.PrefixExclusions.Theorem
python3 tools/verify_lean.py --compiled --require-compiled \
  TruthMines/Logic/PrefixExclusions/Statement.lean \
  TruthMines/Logic/PrefixExclusions/Theorem.lean \
  TruthMines/Logic/PrefixExclusions/Proof/Diagonal.lean
python3 tools/check_concepts.py
```
