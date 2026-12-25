# Atkin–Lehner Normalizer Group, Even-Weight Hecke Operators, and Newform Degeneracy Trace

This module formalizes the classical Atkin–Lehner normalizer extension of $\Gamma_0(N)$ inside
$\mathrm{GL}_2(\mathbb{R})$, its action on cusps and cusp forms, the arbitrary even-weight
unramified Hecke operator $T_p$, and the Atkin–Lehner degeneracy trace identities and ramified
eigenvalue characterization on native Mathlib cusp forms (`CuspForm`) and $q$-expansions
(`qExpansion 1`).

## Literature mapping

All results are established theorems from:

- A. O. L. Atkin and J. Lehner, *Hecke operators on $\Gamma_0(m)$*, Math. Ann. 185 (1970),
  134–160.
- T. Miyake, *Modular Forms*, Springer Monographs in Mathematics (1989), §§4.5–4.6.

| Reference | Mathematical statement | Lean declaration(s) |
| --- | --- | --- |
| Atkin–Lehner (1970), §2 & Lemma 11; Miyake (1989), §4.6 | Determinant-one Atkin–Lehner cosets $\Gamma_0(N) w_d$, symmetric-difference multiplication law `symmDiv d₁ d₂ = d₁ d₂ / gcd(d₁, d₂)²`, and coset disjointness | [`AtkinLehnerGroup.lean`](AtkinLehnerGroup.lean): `mkAtkinLehnerGL`, `IsAtkinLehnerCoset`, `isAtkinLehnerCoset_one_iff`, `isAtkinLehnerCoset_inv`, `isAtkinLehnerCoset_mul`, `isAtkinLehnerCoset_disjoint` |
| Atkin–Lehner (1970), §2 & Lemma 11 | The Atkin–Lehner normalizer extension $\tilde{\Gamma}_0(N) \le \mathrm{GL}_2(\mathbb{R})$ contains $\Gamma_0(N)$ as a normal subgroup, every element squares into $\Gamma_0(N)$, and every commutator lies in $\Gamma_0(N)$ (so $\tilde{\Gamma}_0(N)/\Gamma_0(N)$ is an elementary abelian $2$-group) | [`AtkinLehnerGroup.lean`](AtkinLehnerGroup.lean): `atkinLehnerGroup`, `gamma0_le_atkinLehnerGroup`, `atkinLehnerGroup_sq_mem_gamma0`, `atkinLehnerGroup_conj_mem_gamma0`, `gamma0_normal_in_atkinLehnerGroup`, `atkinLehnerGroup_comm_mem_gamma0` |
| Atkin–Lehner (1970), §2 & Lemma 11 | For squarefree $N$, canonical involutions $w_d^{(N)}$ ($d \mid N$), unique coset divisor, sign characters $\tilde{\Gamma}_0(N) \to \mathbb{C}^\times$ trivial on $\Gamma_0(N)$, and transitivity of $\tilde{\Gamma}_0(N)$ on the cusps $\mathbb{P}^1(\mathbb{Q})$ | [`AtkinLehnerGroup.lean`](AtkinLehnerGroup.lean): `canonicalAtkinLehner`, `cosetDivisor`, `extendSign`, `atkinLehnerSignHom`, `exists_atkinLehnerGroup_smul_infty_eq` |
| Atkin–Lehner (1970), §2 | Holomorphic functions on $\mathbb{H}$ vanishing at $\infty$ and transforming by an Atkin–Lehner sign character vanish at all cusps of $\Gamma_0(N)$ and define native `CuspForm` elements | [`NewformTrace.lean`](NewformTrace.lean): `mkAtkinLehnerCuspForm`, `mkAtkinLehnerCuspForm_coe`, `mkAtkinLehnerCuspForm_slash_canonical` |
| Miyake (1989), §4.5; Atkin–Lehner (1970), §3 | Explicit $(1+p)$-term right-coset decomposition of `CuspForm.trace` from $\Gamma_0(pM)$ to $\Gamma_0(M)$ ($p \nmid M$ prime, arbitrary weight $k \in \mathbb{Z}$) | [`NewformTrace.lean`](NewformTrace.lean): `gamma0PrimeMulCosetMat`, `gamma0_trace_of_prime_mul_level` |
| Miyake (1989), §4.5 (Theorem 4.5.13) | Arbitrary even-weight ($k = 2 m_k$) unramified Hecke operator $p^{1 - m_k} T_p$ ($p \nmid M$) on `CuspForm ((Gamma0 M).map (mapGL ℝ)) (2 * m_k)` and its action on `qExpansion 1` coefficients | [`NewformTrace.lean`](NewformTrace.lean): `unramifiedHeckeCuspForm`, `qExpansion_unramifiedHeckeCuspForm_coeff` |
| Atkin–Lehner (1970), Lemma 17 | For squarefree $N$, prime $p \mid N$, and even weight $k = 2 m_k$, the trace of a $w_p^{(N)}$-eigenform $F$ (eigenvalue $\eta$) from $\Gamma_0(N)$ to $\Gamma_0(N/p)$ satisfies $a_n(\operatorname{Tr} F) = a_n(F) + \eta p^{1 - m_k} a_{pn}(F)$, and $\operatorname{Tr} F = (1 + \eta p^{1 - m_k} c_p) F$ for $U_p$-eigenforms | [`NewformTrace.lean`](NewformTrace.lean): `qExpansion_trace_eq_add_up`, `newform_trace_eq_smul` |
| Atkin–Lehner (1970), Theorem 3(ii) | For a nonzero $U_p$-eigenform $F$ of squarefree level $N$, even weight $2 m_k \ge 2$, and $w_p^{(N)}$-eigenvalue $\eta \in \{\pm 1\}$, the degeneracy trace to $\Gamma_0(N/p)$ vanishes if and only if the $U_p$-eigenvalue equals $-\eta p^{m_k - 1}$ (in particular $a_p(F) = -\eta p^{m_k - 1}$ when $a_{pm} = a_p a_m$) | [`NewformTrace.lean`](NewformTrace.lean): `newform_trace_eq_zero`, `newform_trace_eq_zero_iff`, `ramified_coeff_of_newform_trace_eq_zero` |

## Conventions and normalizations

- **Determinant-one matrices.** Elements of `atkinLehnerGroup N hN` and `upperScaleGL p hp j` are
  normalized to determinant $1$ in $\mathrm{GL}_2(\mathbb{R})$, so Mathlib's slash action
  `f ∣[k] g` evaluates directly as $f(g \cdot \tau) (c\tau + d)^{-k}$ without extra determinant
  powers.
- **Hecke normalization.** With determinant-one representatives, `unramifiedHeckeCuspForm hp F`
  realizes $p^{1 - m_k} T_p F$ for even weight $k = 2 m_k$: its $n$-th `qExpansion 1` coefficient
  is $p^{1 - m_k} a_{pn}(F) + p^{m_k} a_{n/p}(F)$ (with $a_{n/p}(F) = 0$ if $p \nmid n$).
  Multiplying by $p^{m_k - 1}$ recovers the classical integral normalization
  $a_{pn}(F) + p^{k-1} a_{n/p}(F)$.
- **Native Mathlib objects.** All cusp forms and Fourier coefficients are Mathlib's
  `CuspForm ((Gamma0 N).map (mapGL ℝ)) k` and `qExpansion 1`, avoiding custom Fourier-series
  wrappers.
