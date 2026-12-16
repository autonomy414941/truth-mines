# The inclusion order inside one set agreement power
Status: solved

## Result and provenance

**Lean.** [PR #679](https://github.com/tomato414941/truth-mines/pull/679), head 1868e399, built all 55 modules and passed the compiled proof audit and submission gate. The one-call representation and the impossibility for arbitrary wait-free implementations are both proved. See the CycleLibrary README and the final module Order. All roles are unrestricted arguments. No port or call quotas are used.

For each subset A of the natural numbers there is a deterministic object O(A). All have a common set agreement power. O(B) can implement O(A) exactly for A contained in B. Choosing one integer from each pair {2i,2i+1} yields a continuum-sized antichain. This answers the uncountability question in [Zhu, OPODIS 2025 §6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=15) and gives infinite multiplicity at one profile. Infinite multiplicity at every profile remains open. This comparison concerns object implementation. The objects are abstract deterministic specifications indexed by arbitrary sets, with no effective presentability assertion.

## Construction

**Lean.** For a set of primes S, a page starts with silent marks, the first storing a projective point and 31 private key bits. Use all 31 lines from the translates of {0,1,3,8,12,18} modulo 31. There are n = 31 times 2^31 opening names and n+1 reservation roles, three special roles for each line. A special role sees a block and a key, then can try a matching selected from its line's menu of three matchings. Wrong key guesses and conflicting challenge choices prevent later success. The menu color is the index modulo three of a vertex committed by a reservation. The allowed vertices live on cycles of lengths 3p with p in S. Successful trials require all vertices to be equal or neighbors and identical for all copies of a special role.

**Lean.** In an implementation test the extra reader starts only after at least one mark returns. Future requests are learned only at invocation. Once a block returns, each fixed challenge lets every actor infer the matching face inside that block. By impossibility of a split with n+1 actors, the early target label is uniquely determined and independent of later requests. Before that return a last split with n actors must use all n silent marks. The chosen label is a nonconstant function g of the first source point alone, since keys can change at most 186 replies.

**Lean.** Prior to activation of the extra actor there is a spare slot. If all markers are poised for reservations, at least two copies of each line are taken. Freeze one holder if it spends the spare. The others learn at most one matching on the line. Parity forces g constant, so a mark can return without a source reservation. Now all roles are needed. A line with odd image multiplicity forces a bijection onto a target line with the same menu color. Dual parity forces every line to occur. From the vertex in any reservation one can infer the lifted vertex of any target line. Univalence makes it independent of the schedule. A solo run makes it local to the request on that line. Following neighboring requests around the target cycle forces the same prime in S.

**Lean.** The pulse component supplies unlimited two-set agreement. Consensus fails above n clients. Inclusion of sets of primes is sufficient for a one-call simulation, with invalid inputs still occupying the requested role. Among sets omitting infinitely many primes maximize the number of process counts permitting consensus, then vary every other omitted prime. All profiles stay fixed by monotonicity.

## Earlier paths

**Argument.** Simple early anchor and increasing activation schemes were set aside because of grouping simulations. The working log records those false starts and the progress toward the proof. [Chan, Hadzilacos and Toueg, DISC 2017](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.DISC.2017.12) obtain uncountability via varying profiles using nondeterministic objects with ports. Prior-art searches and the primary sources were checked. OpenAlex rate limited the registry search.
