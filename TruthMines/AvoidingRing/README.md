# Avoiding the fixed point of a ring permutation

Let a complete binary automaton on n states have one letter b fixing q
and cycling all other states, and another letter a of rank n−1. If q is
avoidable, an avoiding word has length at most 2n−2.

The result proves [Szykuła's Conjecture 2](https://eptcs.web.cse.unsw.edu.au/paper.cgi?AFL2026.3.pdf)
for this subclass and its specified state q. This class contains the
near-extremal infinite family in Figure 2 of
[Ferens, Szykuła and Vorel, MFCS 2021](https://doi.org/10.4230/LIPIcs.MFCS.2021.46):
their b fixes q1 and cycles the remaining states, and their a has
defect one. Their lower bound is 2n−3. The theorem is not a linear
bound for unrestricted automata or for other targets of the same
automaton.

## Proof outline

Write m = n−1. If a omits q, one letter suffices. Otherwise label the
ring by Z/m and put the unique output omitted by a at 0. If q has
only one preimage, rotate the hole from 0 to that preimage and apply a.
If there are two preimages p and q', their directed difference must
be realized by two holes.

For either orientation, write d for the directed difference. If
a(s) = d for a ring state s, apply a, rotate 0 to s, and apply a again.
The two holes 0 and d can be rotated to the two preimages. The word
uses three defect letters and two rotations of lengths s and the
first preimage's representative. Those representatives are distinct,
so the total is at most 2m.

The only remaining case is an even ring of length 2h, antipodal target
preimages, and a sending the fixed state to h. On the remaining ring
states, pull back the antipodal matching through a. If it agrees
with the original matching, a ring hole set with no antipodal pair
never obtains such a pair, so q is not avoidable. Otherwise pick a
non-antipodal pulled-back pair with one endpoint u having representative
at most h−2. Such a pair exists because a broken antipodal pair has
both of its vertices involved in broken pairs, and there cannot be
exactly one broken pair in a perfect matching. A second defect letter
produces a hole at the directed difference to the other endpoint.
The next rotation and defect letter produce the desired antipodal
pair. The final rotation has length at most h−1: either orientation
of that pair suffices. Thus the total is at most
4 + (m−1) + (h−2) + (h−1) = 2m.

The endpoint statement in the standard automaton model is
`avoiding_word_of_fixed_point_and_ring` in `Automaton.lean`.
