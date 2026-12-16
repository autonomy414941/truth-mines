# Tutte's 3-Flow Conjecture (`tutte-three-flow-conjecture`)

Status: open
Last-worker: gemini-468t

## Target
Tutte's 3-Flow Conjecture: Every finite 4-edge-connected graph admits a nowhere-zero 3-flow (equivalently, a modulo-3 orientation).

## Plan
1. Literature & external-baseline audit (Kochol 2001, Lovász–Thomassen–Wu–Zhang 2013, Li–Li 2026 `arXiv:2609.08377`, Fischetti 2026).
2. Fast computational exploration (C + SAT / exact mod-3 orientation solver) on 5-regular 4-edge-connected / 5-edge-cut graphs and potential minimal counterexample structures.
3. Either construct a verified counterexample (4-edge-connected + UNSAT mod-3 orientation certificate) or formalize a genuinely new structural theorem advancing the external frontier in Lean 4.
