# Consensus space with unbounded readable swaps

Status: open

[Ovens, The Space Complexity of Consensus from Swap, §6](https://arxiv.org/pdf/2305.06507v2#page=23) asks for an ω(√n) lower bound for obstruction-free binary consensus with readable swaps of unrestricted domain. [Fich, Herlihy and Shavit, §3](https://cs.brown.edu/people/mph/FichHS98/p843-fich.pdf) give Ω(√n) for historyless objects. Aim for linear space.

Argument to investigate. In the covering approach the price of revisiting all old addresses after adding one new address causes the quadratic process budget. Try to exploit binary valency at one address, where a masking swap may have to retire only its own process. Look for an induction that retains the other poised processes without replaying a complete block at each intermediate extension. No new bound yet.
