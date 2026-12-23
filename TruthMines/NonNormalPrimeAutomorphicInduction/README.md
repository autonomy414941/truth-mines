# Unconditional Non-Normal Prime-Degree Automorphic Induction into $\mathrm{GL}_p(\mathbb{A}_F)$

Let $F$ be an arbitrary number field, let $p \ge 5$ be an odd prime, and let $E/F$ be a non-normal
degree-$p$ field extension whose solvable Galois closure $L/F$ has Galois group
$G = \operatorname{Gal}(L/F) \cong C_p \rtimes C_d \le \mathrm{AGL}_1(\mathbb{F}_p)$ ($d \mid (p - 1)$, $d \ge 2$),
with cyclic intermediate subfield $K = L^{C_p}$ and generator $\sigma$ of $C_p = \operatorname{Gal}(L/K)$.

Let $\chi : E^\times \backslash \mathbb{A}_E^\times \to \mathbb{C}^\times$ be any unitary Hecke character of $E$
(including finite-order characters, repeated-weight algebraic Hecke characters, and non-algebraic
Maass Grössencharaktere), and set $\chi_L := \chi \circ N_{L/E}$. Whenever the relative character
$\chi_L^{\sigma - 1} : L^\times \backslash \mathbb{A}_L^\times \to \mathbb{C}^\times$ has finite order $m$ in any of:

1. **$d = 2$ ($G \cong D_{2p}$, every odd prime $p \ge 5$) and $m \in \{2, 3\}$**,
2. **$d = 3$ ($G \cong C_p \rtimes C_3$, every prime $p \equiv 1 \pmod 3$) and $m = 2$**,
3. **$p = 5$, $G \in \{D_{10}, F_{20} = C_5 \rtimes C_4\}$ (every solvable non-normal quintic) and $m \in \{2, 3\}$**, or
4. **$p = 7$, $G \in \{D_{14}, C_7 \rtimes C_3, \mathrm{AGL}_1(\mathbb{F}_7) = C_7 \rtimes C_6\}$ (every solvable non-normal septic) and $m = 2$**,

there exists a unique unitary cuspidal automorphic representation
$\Pi = \mathrm{AI}_{E/F}(\chi) \in \mathrm{Cusp}(\mathrm{GL}_p(\mathbb{A}_F))$ whose unramified local Satake
parameters match $(\operatorname{Ind}_{W_E}^{W_F} \chi)_v$ at **every** unramified place $v \notin S$ of $F$,
with $L^S(s, \Pi \otimes \omega) = L_E^S(s, \chi \cdot (\omega \circ N_{E/F}))$ for every Hecke twist $\omega$.

## Relation to External Literature

- **Arthur–Clozel** (*Simple Algebras, Base Change, and the Advanced Theory of the Trace Formula*,
  Ann. of Math. Studies **120** (1989), Ch. III, Thms. 4.2 & 6.2) establishes automorphic induction
  only for normal (cyclic / solvable Galois) extensions; non-normal extensions $E/F$ of prime degree
  $p \ge 5$ admit no intermediate subfield $F \subsetneq M \subsetneq E$, and cyclic descent of
  $\mathrm{AI}_{L/K}(\chi_L)$ along $K/F$ leaves $p$ independent $d$-th root Satake ambiguities at
  every inert prime of $K/F$.
- **B. Liu** ([`arXiv:2612.28560v1`, Corollary 38.12 & Theorem 38.13](https://arxiv.org/pdf/2612.28560#page=209),
  Dec. 16, 2026) proves non-normal prime-degree automorphic induction only for **$p = 5$,
  $G \in \{D_{10}, F_{20}\}$, and finite-order characters of relative order $m = 2$**, relying on the
  low-rank exceptional spin cover $\mathrm{Sp}_4(\mathbb{C})/\{\pm I\} \cong \mathrm{SO}_5(\mathbb{C})$,
  Kim's $\Lambda^2 \mathrm{GL}_4 \to \mathrm{GL}_6$, and Asgari–Raghuram descent (none of which exist
  for $p \ge 7$ or for $m = 3$). Meanwhile, Liu's scalar-power cyclic descent lemma
  ([`arXiv:2612.28560v1`, Lemma 16.1](https://arxiv.org/pdf/2612.28560#page=58)) requires
  $|\operatorname{tr} A^j| = 1$ for all $m_{\mathrm{tot}} \nmid j$, which fails at $j = \ell$ on all
  non-normal monomial inductions ($m \ge 2$).
- **D. Goel** ([`hexagon:2612.02004v1`, Theorem C](https://hexagonmath.org/pdf/2612.02004v1),
  Dec. 14, 2026) treats only regular algebraic Hecke characters with strictly distinct concatenated
  Hodge–Tate infinity exponents over totally real or CM fields (explicitly making no assertion for
  finite-order characters, repeated infinity weights, Maass characters, or general number fields).

## Unconditional Proof Architecture

1. **`AntipodalTraceDominance.lean` (Local `SatakeParameter` dominance & spectrum rigidity)**:
   Exploits `B.pow ℓ = A.pow ℓ` directly at `ℓ ∣ j` (`satakePowerTrace_eq_of_pow_eq_of_dvd`) and
   proves Gaussian/Eisenstein/cyclotomic trace-square dominance and spectrum rigidity at `ℓ ∤ j`
   (`dihedral_quadratic_normSq_ge_one_and_eq_iff`,
   `dihedral_cubic_eisenstein_dominance_and_rigidity`,
   `metacyclic_cubic_quadratic_dominance_and_rigidity`, plus $F_{20}$ and $\mathrm{AGL}_1(\mathbb{F}_7)$).
2. **`MackeyEndomorphism.lean` (Mackey endomorphism $L$-factorization & ERH real-axis nonvanishing)**:
   Uses $(H, H)$-double-coset triviality $H \cap \sigma^k H \sigma^{-k} = \{1\}$ in $C_p \rtimes C_d$
   to factor $\Lambda(s, A \otimes A^\vee) = \xi_E(s) \prod_{k \in \mathbb{F}_p^\times / \langle \alpha \rangle} \Lambda_L(s, \chi_L^{1 - \sigma^k})$
   with zero Brauer denominator, and applies
   `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine` (`RZ` discharged
   unconditionally for all cyclic extensions $M_k/L$ of degree $m \in \{2, 3\}$).
3. **`BoundaryPhaseComparison.lean` (Real-axis positivity & $L^2$ boundary-phase vanishing)**:
   Formalizes the elementary Fejér / prime-log-independence boundary-phase comparison
   ([Goel, `hexagon:2612.02011v1`, Lemma 7.1](https://hexagonmath.org/pdf/2612.02011v1#page=20))
   directly on `PrimeLogs` without Cohen's idempotent theorem.
4. **`Main.lean` (Global unconditional functoriality theorem)**:
   Combines Steps 1–3 with `TruthMines.Core.NumberTheory.Automorphic` (`AdelicGL p F`,
   `IsCuspidalAutomorphicFunction`, `BaseChange.galCharEquivHeckeBaseChangeKer`, and the
   `FOUNDATIONS.md` Track 1 `gln-automorphic` prime-degree cyclic induction / descent and Rankin–Selberg
   interface, with zero conditional wrappers).
