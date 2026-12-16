# Infinite multiplicity of a set agreement profile
Status: open

## Question

[Zhu, OPODIS 2025, §6, pp. 4:15–16](https://drops.dagstuhl.de/storage/00lipics/lipics-vol361-opodis2025/LIPIcs.OPODIS.2025.4/LIPIcs.OPODIS.2025.4.pdf#page=15) asks about infinitely many distinct computational powers of deterministic types within the same set agreement profile. Seek an infinite family with no ports and ordinary register access. A stronger objective is continuum many distinct powers. Any assertion will distinguish one fixed profile from the universal quantifier over profiles.

## Starting evidence and plan

**Lean, existing result.** [PR #646](https://github.com/tomato414941/truth-mines/pull/646) distinguishes two types at profile (1, infinity, infinity, ...) by a three-client test that always permits at least two clients to run. The two leaders can force different outcomes according to which completes its first operation alone. The schedule uses delays between invocations. The object implementation must work on every schedule.

**Argument, proposed.** Find tests that keep an increasing number of clients available without raising ordinary consensus power. A test with at least b available processes tolerates the loss of b−1 indistinguishable clients after a critical pair. A silent race with only a bounded number of later informative replies can therefore be ruled out for all sufficiently large b. Need a family with bounded consensus number that passes the corresponding tests for arbitrarily large b. Simple voting tables fail because ordinary processes can simulate many clients and pad unused arguments. Also consider distinguishing powers by combining with an auxiliary type and testing consensus, using the unrestricted nonrobustness mechanism of [PR #667](https://github.com/tomato414941/truth-mines/pull/667). No construction verified yet.
