# Dihedral- and Color-Symmetric $k$-Dependent Proper $q$-Colorings of Cycles and the Mallows Cycle Analogue

This package (`TruthMines/Results/CycleColoring`) gives a **full affirmative resolution of Open Problem 1 (§6)** of Holroyd, Hutchcroft, and Levy (*Finitely dependent cycle coloring*, *Electron. Commun. Probab.* **23** (2018), Paper No. 64, `arXiv:1707.09374`): for **every** $k \ge 1$ and $q \ge 3$ satisfying $2(k + 1) < q k$—covering $(k, q) \in \{(1, 5), (2, 4), (3, 3)\}$ and all larger $(k, q)$—there exist $t \in (0, 1)$ solving the Mallows tuning equation $q\,t\,[k]_t = (1 + t)\,[k + 1]_t$ and a family of probability laws on $q$-colorings of all cycles $C_n$ ($n \ge 2$, hence all $n \ge 3$) that is simultaneously invariant under **rotations and reflections** (the full dihedral group $\mathrm{Aut}(C_n)$), **invariant under all permutations of the $q$ colors** ($S_q$), **$k$-dependent**, supported on **proper colorings**, and whose contiguous-interval marginals on every cycle $C_n$ (for intervals of length $\le n - k$) **coincide identically with the finite-interval Mallows coloring marginals** $P^{\mathrm{col}}_{t, q}(w) = B_t(w) / Z(t, q, |w|)$ of Holroyd, Hutchcroft, and Levy (*Mallows permutations and finite dependence*, *Ann. Probab.* **48** (2020), no. 1, 343–379, `arXiv:1706.09526`, §2–§3).

## Headline Theorems

* **`TruthMines.Results.CycleColoring.mallows_k_dependent_cycles`** (`Statement.lean`, `Solution.lean`):
  For all integers $k \ge 1$ and $q \ge 3$ with $2(k + 1) < q k$, there exist $t \in (0, 1)$ solving
  $$q\,t\,[k]_t \;=\; (1 + t)\,[k + 1]_t, \qquad [m]_t := \sum_{j=0}^{m-1} t^j,$$
  and a family of cycle weights $p : \mathrm{List}\ (\mathrm{Fin}\ q) \to \mathbb{R}$ satisfying `KCycleLaws k p (mallowsColoring q t)`:
  1. `empty`: `mallowsColoring q t [] = 1`;
  2. `nonneg`: $0 \le p(w)$ for every word $w$;
  3. `total`: $\sum_{w \in [q]^n} p(w) = 1$ on every cycle of size $n \ge 2$;
  4. `rotate`: $p(i :: w) = p(w \mathbin{+\!+} [i])$ (cyclic rotational invariance);
  5. `reverse`: $p(w.\mathrm{reverse}) = p(w)$ (reflection invariance; together with `rotate`, full dihedral $\mathrm{Aut}(C_n)$ invariance);
  6. `proper`: $p(i :: i :: w) = 0$ (no two adjacent sites on the cycle receive the same color, including the wrap-around edge via `rotate` and both edges of the $2$-cycle $n = 2$);
  7. `symmetric`: $p(w.\mathrm{map}\ e) = p(w)$ for every color permutation $e \in S_q$ (`Equiv.Perm (Fin q)`);
  8. `independent`: for every cyclic gap-and-interval specification `blocks : List (ℕ × List (Fin q))` with total cycle length `2 ≤ cycleLength blocks` in which every unspecified gap has length $g \ge k$ (`∀ b ∈ blocks, k ≤ b.1`),
     $$\mathrm{kmarginal}\ p\ []\ \mathrm{blocks} \;=\; \prod_{(g, u) \in \mathrm{blocks}} P^{\mathrm{col}}_{t, q}(u),$$
     where $P^{\mathrm{col}}_{t, q}(u) = B_t(u) / Z(t, q, |u|)$ (`mallowsColoring q t u`) is defined directly from the inversion-weighted proper building sum $B_t(u) = \sum_{\sigma \in S_{|u|}} \mathbf{1}[\sigma \vdash u]\,t^{\mathrm{inv}(\sigma)}$ (`buildingNumber t u`, `IsProperBuilding`) and $Z(t, q, m) = \sum_{v \in [q]^m} B_t(v)$ (`mallowsPartition q t m`) of `arXiv:1706.09526` §2–§3. In particular, disjoint sets of cycle sites at graph distance $> k$ are mutually independent, and every contiguous interval $u$ of length $\le n - k$ on $C_n$ has exact marginal $P^{\mathrm{col}}_{t, q}(u)$ (strictly $k$-dependent on $\mathbb{Z}$ by `arXiv:1706.09526` Theorem 2(ii)).

* **`TruthMines.Results.CycleColoring.one_dependent_cycles`** (`Statement.lean`, `Solution.lean`):
  Preserves the $k = 1$, $q \ge 5$ specialization `∀ q ≥ 5, ∃ p c, CycleLaws p c`.

## Context and Mathematical Innovation

* **Prior Art and Exact Mathematical Delta**:
  - **Mallows colorings on $\mathbb{Z}$ (`arXiv:1706.09526`)**: Holroyd, Hutchcroft, and Levy constructed stationary, reflection-invariant, $S_q$-symmetric, strictly $k$-dependent proper $q$-colorings of $\mathbb{Z}$ for all $(k, q)$ with $q k > 2(k + 1)$—namely $(1, 5)$, $(2, 4)$, $(3, 3)$, and all larger $(k, q)$—via Mallows permutations and proper building numbers $B_t(w)$.
  - **Cycle colorings and Open Problem 1 (`arXiv:1707.09374`, §6, p. 11)**: On cycles $C_n$, Holroyd, Hutchcroft, and Levy constructed color-symmetric $k$-dependent proper $q$-colorings only for $(k, q) \in \{(1, 4), (2, 3)\}$ via necklace insertion (extending the $q$-specific colorings of `arXiv:1403.2448`), and posed as **Open Problem 1**:
    > *"1. For $(k, q) \in \{(1, 5), (2, 4), (3, 3)\}$ and for all larger $k$ and $q$, is there a color-symmetric $k$-dependent $q$-coloring of the $n$-cycle for all $n \ge 3$? In particular, is there an analogue of the colorings in `arXiv:1706.09526` on the cycle?"*
  - As confirmed in recent literature (e.g. Akbari et al., *Online Locality Meets Distributed Quantum Computing*, *STOC 2025*, `arXiv:2403.01903`, p. 11; Holroyd, *Electron. Commun. Probab.* **29** (2024), Paper No. 57, `arXiv:2305.13980`; Timár, *Ann. Inst. Henri Poincaré Probab. Stat.*, 2026; Flin–Li–Suomela, `arXiv:2609.26788`, 2026), only $(1, 4)$ and $(2, 3)$ were previously known symmetric $k$-dependent proper $q$-colorings of cycles, and no cycle analogue of the Mallows colorings of `arXiv:1706.09526`—nor any symmetric $2$-dependent $4$-coloring or $3$-dependent $3$-coloring of all cycles—had been constructed. `mallows_k_dependent_cycles` resolves **both sentences** of Open Problem 1 in full across the entire Mallows regime $2(k + 1) < q k$.

* **Key Proof Architecture**:
  1. **Mallows Building Recurrence, Partition Function, and Line $k$-Dependence (`MallowsPerm.lean`, `MallowsBuilding.lean`)**: Formalizes $t$-integers $[m]_t$, $t$-factorials, $t$-binomial coefficients (`qBinom`), existence of the Mallows tuning root $t \in (0, 1)$ when $2(k + 1) < q k$ (`exists_mallows_tuning`), the constraint-graph characterization of `IsProperBuilding`, HHL Lemma 14 eqs. (7)–(8) (`buildingNumber_rec`, `buildingNumber_rec_sub`), Proposition 15 (`sum_buildingNumber_snoc`, `sum_buildingNumber_cons`), Lemma 16 (`mallowsPartition_tuned`), and Proposition 17 (`sum_buildingNumber_k_gap`, `sum_mallowsColoring_k_gap`).
  2. **Skew-Derivation Identification of the Canonical Interval Series (`MallowsSeries.lean`)**: Introduces a noncommutative skew-derivation `Lt` satisfying $\mathrm{Lt}(f g) = \mathrm{Lt}(f)\,\mathrm{scale}_t(g) + f\,\mathrm{Lt}(g)$ to prove unconditionally for **every** $t \in (0, 1)$ that the normalized building-number series $C_{\mathrm{mal}}(w) = B_t(w) / ([|w|]_t!\,a^{-|w|}\,[|w|+1]_t)$ ($a = t/(1+t)$) solves the noncommutative equation `p.Solves letter (Cmal p)` (`solves_Cmal`). At the Mallows $k$-dependent tuning root, uniqueness identifies the canonical solution $C$ as the $t$-binomial degree rescaling $\mathrm{cf}_C(w) = [k]_t^{-(|w|+1)} \binom{|w|+k}{k-1}_t P^{\mathrm{col}}_{t, q}(w)$ (`cf_solves_mallows`).
  3. **Untranslated Series $\widehat{C}$ and Cauchy $t$-Binomial `None^k` Cancellation (`Translation.lean`, `MallowsSeries.lean`)**: Even though $q a \ne 1 + t$ for $k \ge 2$, fractional-linear untranslation $\widehat{C} := \mathrm{trans}(-y, \mathrm{expand}(C)) = (1 + \mathrm{expand}(C)\,y)^{-1}\mathrm{expand}(C)$ (`y = letter none`) satisfies two key structural laws: single-block factorization (`Chat_single_block`) and **complete vanishing on any word containing $k$ consecutive `none`s** (`Chat_vanish_none_k`), proved via the $k$-component Cauchy $t$-binomial shift operator `stepFalse` and `polyProd_conv_gSeq`.
  4. **Untranslated Euler-Log Cycle Trace and Positivity (`Cyclic.lean`, `Positivity.lean`, `KGap.lean`)**: The matrix conjugation expansion (`Positivity.lean`) works for **arbitrary** $t \in (0, 1)$ and $q \ge 3$, establishing nonnegativity, proper-cycle support, and strict positivity $Z_{\mathrm{cyc}}(n) = \sum_{w \in [q]^n} \mathrm{cyc}_{F}(w) > 0$ for all $n \ge 2$ (`sum_cyc_cyclicSeries_pos`). Combining `untranslate_eqn` with `cyc_expand_cyclicSeries_trans`, `Chat_vanish_none_k`, and `Chat_single_block` proves $\sum_{a \in [q]^k} \mathrm{cyc}_F(a \mathbin{+\!+} u) = Z_{\mathrm{cyc}}(k + |u|)\,P^{\mathrm{col}}_{t, q}(u)$ for every $u \ne []$ (`sum_k_cyc_cyclicSeries_eq`), establishing `KCycleLaws k p (mallowsColoring q t)` (`mallows_k_cycle_laws`).

## Module Structure & Verification

| File | Role |
| --- | --- |
| `Statement.lean` | Public definitions `marginal`, `CycleLaws`, `Claim.one_dependent_cycles`, `qInt`, `invCount`, `IsProperBuilding`, `buildingNumber`, `mallowsPartition`, `mallowsColoring`, `sumGap`, `kmarginal`, `cycleLength`, `KCycleLaws`, and `Claim.mallows_k_dependent_cycles`. |
| `Series.lean` | Real noncommutative word series `Series α` and `ℝ`-algebra structure. |
| `Recursion.lean` | Homogeneous `scale`, degree truncation `Agree`, `Triangular.solve` / `unique`, and constant-one series inversion. |
| `Interval.lean` | General `Tuning q` ($0 < t < 1$), `exists_tuning` ($q \ge 5, k = 1$), `shift`, `back`, `D`, `term`, and existence/uniqueness of solutions to `Solves`. |
| `Translation.lean` | Fractional-linear translation `trans`, `trans_neg_cancel`, `right_correction_gen`, `translate`, and `untranslate_eqn`. |
| `Substitution.lean` | Degree rescaling `degrees`, letter substitutions `subst`, `embed`, `expand`, and `relabel`. |
| `Gap.lean` | `solves_expand`, $k = 1$ translation `expanded` / `gap`, $S_q$-invariance `symmetric`, and `marginal_cycle`. |
| `Cyclic.lean` | `euler`, `elog`, cyclic rotations `rot`, `cyc`, word reversal `rev`, `cyclicSeries`, `cyc_expand_cyclicSeries_trans`, `relabel_cyclicSeries`, `cyc_cyclicSeries_reverse`, and `sum_cyc_cyclicSeries`. |
| `Positivity.lean` | `ProperPath`, matrix `InvPair` Euler-log trace calculus, `Bmat` recurrence/nonnegativity, `cyc_cyclicSeries_nonneg`, `cyc_cyclicSeries_proper`, and `sum_cyc_cyclicSeries_pos` ($Z_{\mathrm{cyc}}(n) > 0$ for all $q \ge 3, n \ge 2$). |
| `MallowsPerm.lean` | `qFac`, `qBinom`, `exists_mallows_tuning`, constraint-graph characterization of `IsProperBuilding`, and HHL Lemma 14 recurrences `buildingNumber_rec` / `buildingNumber_rec_sub`. |
| `MallowsBuilding.lean` | One-site consistency `sum_buildingNumber_snoc` / `cons`, `mallowsPartition_pos`, tuned partition formula `mallowsPartition_tuned`, and line $k$-gap factorization `sum_mallowsColoring_k_gap`. |
| `MallowsSeries.lean` | Skew-derivation `Lt`, universal solution `solves_Cmal`, degree proportionality `cf_solves_mallows`, untranslated series `Chat`, `Chat_single_block`, and `Chat_vanish_none_k`. |
| `KGap.lean` | `cyc_expand_replicate`, `VanishK` / `SingleBlock` convolution calculus, `cyc_elog_D_Chat`, `sum_k_cyc_cyclicSeries_eq`, `kmarginal_cycle`, and `mallows_k_cycle_laws`. |
| `Solution.lean` | Public theorems `one_dependent_cycles : Claim.one_dependent_cycles` and `mallows_k_dependent_cycles : Claim.mallows_k_dependent_cycles`. |
