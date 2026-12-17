# Ringel–Kotzig Graceful Tree Conjecture (Counterexample Search)

Status: open

- Target: settle the graceful tree conjecture negatively by exhibiting one finite tree with no graceful labeling (verified UNSAT certificate), or record exact coverage ruling out the targeted hard families. A graceful labeling of a tree with `m` edges is a bijection `f : V -> {0..m}` whose edge differences `|f(u)-f(v)|` are exactly `{1..m}`.
- External status [argument]: verified for all trees on `n <= 35` vertices (Fang 2010; unpublished claim to 39). Proved for paths, caterpillars, spiders, trees of diameter `<= 5`, and other structured families. An unrefereed December 2026 claim covers large trees with no effective bound, leaving mid-size trees as the blind spot. In-repo `GracefulSupertreeLeafCompression` treats supertree span bounds, not the existence question for a single tree.
- Plan [computation]: SAT encoding (one-hot vertex labels, all-different on labels and edge differences, symmetry breaking) solved with CaDiCaL; independent labeling checker; UNSAT validated by DRAT (`drat-trim`). Search focuses on compact bushy trees just above the census bound (`n = 36..100`, max degree 3, small diameter above 5), where solver hardness concentrates.

## Progress
- Turn w-6 (17 Dec 2026 night): card created; solver stack under construction.
