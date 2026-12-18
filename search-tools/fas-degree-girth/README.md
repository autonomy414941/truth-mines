# fas-degree-girth search tools (turn w-6, 18 Dec 2026)

Exact SAT/CaDiCaL stack: faslib.py (rainbow-k colourability, exact fas, girth/cycle enumeration, independent verifiers), orientation-synthesis CEGAR (cegar2/cegar_fas + run_cegar graph families), bi-level annealing (anneal.py), subdivision-stretch search (subdiv_search/subdiv2). See problem card fas-degree-girth, third w-6 turn, for results (no counterexample found). validate.py reproduces fas(D9)=5 and a K4,4 rainbow-4 obstruction. Caution: re-verify every CaDiCaL model after reconstruction (witnesses may omit dont-care variables).
