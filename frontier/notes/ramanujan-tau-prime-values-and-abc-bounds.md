---
status: active
related:
  - abc-conjecture
summary: Pure-kernel Lean 4 advances on prime values of Ramanujan's tau function, upgrading arXiv:2603.29970v3 Theorem 1 from O(X^{13/22}) to O(X^{1/2} log X) with universal O_{k,eta}(X^{2/9+eta}) abc layer bounds and unconditional hyperelliptic lattice barriers.
---

# Prime Values of Ramanujan's Tau Function and Sharp `abc` Layer Exponents

Let $\Delta(q) = q \prod_{m \ge 1} (1 - q^m)^{24} = \sum_{n \ge 1} \tau(n) q^n$ be Ramanujan's weight-twelve cusp form and let $S(X) := \#\{\ell \le X : \ell \text{ prime and } |\tau(n)| = \ell \text{ for some } n \ge 1\}$. Boyuan Xiong (`arXiv:2311.12073v4`, *Proc. Amer. Math. Soc.*) proved $\lim_{X \to \infty} S(X)/\pi(X) \le 2/11$ unconditionally and bounded each higher prime-power layer $k \ge 3$ by $O(X^{1/2})$. Assuming the Masser–Oesterlé `abc` Conjecture, Angdinata, Chen, Lee, Ono, Zhang et al. (`arXiv:2603.29970v3`, April 2026) proved $S(X) = O(X^{13/22})$ by relaxing the first two layers $k = 1, 2$ to integer lattice counts $N_2(X)$ and $N_4(X)$ near the hyperelliptic curves $y^2 = x^{11} \pm \ell$ and $u^2 = 5 x^{22} \pm 4 \ell$.

In `TruthMines/RamanujanTauPrimeValuesAndAbcBounds/`, we prove in pure-kernel Lean 4 (`v4.35.0`, zero `sorry`, zero `native_decide`, standard axioms only):

- **Unconditional Odd-Square Parity (`Proposition 6`)**: `odd_ramanujanTau_iff_exists_odd_sq` proves $\operatorname{Odd}(\tau(n)) \iff \exists k,\, n = (2k + 1)^2$ directly on canonical `ramanujanTau` from Cauchy's $q$-binomial theorem and Jacobi's triangular cube congruence in $\mathbb{Z}[X]$, without axiomatizing parity.
- **Exact Coprimality, Cassini–Simson Determinants, and All-Layer `abc` Bounds**: `hecke_base_prime_ne_value_prime` proves $p \neq \ell$ whenever $|\tau(p^m)| = \ell$ ($m \ge 2$), eliminating the $d \le X$ and $d \le 4X$ GCD losses in `Lemma 5` of `arXiv:2603.29970v3`. Coupled with functional fiber collapse $p \mapsto |\tau(p^{2k})|$, Cassini–Simson $\ell^2 - \tau(p^{2k-1})\tau(p^{2k+1}) = p^{22k}$, $(\tau(p))^2 \mid \tau(p^{2k-1})\tau(p^{2k+1})$, and the universal floor $k(k+1)\tau(p)^2 \le p^{11} \implies p^{11k} \le 2|\tau(p^{2k})|$, `abc_all_layers_prime_value_count_bound` proves $S_k(X) = O_{k,\eta}(X^{2/9+\eta})$ for **every** fixed $k \ge 1$ under `abc` alone (and `abc_second_layer_prime_value_count_bound` proves $S_2(X) = O_\eta(X^{1/10+\eta})$).
- **Upgrade of `Theorem 1`**: `ramanujanTau_theorem_one_log_upgrade` and `ramanujanTau_theorem_one_rpow_upgrade` sharpen the published $S(X) = O(X^{13/22})$ bound of `arXiv:2603.29970v3` to $S(X) = O(X^{1/2} \log X) = O_\varepsilon(X^{1/2+\varepsilon})$, invoking Xiong's Thue bound only on tail layers $k \ge 4$.

## Obstructions

- **First Hyperelliptic Lattice Relaxation Barrier (`no_sub_thirteen_twentySeconds_bound_on_first_lattice`)**: `first_hyperelliptic_box_lower_at_pow` constructs at least $m^{13}$ integer points $(x, y) \in [1, m^2] \times [0, m^{11}]$ with $1 \le |x^{11} - y^2| \le m^{22}$ for every $m \ge 1$, proving unconditionally that $N_2(X) = \Omega(X^{13/22})$ and formally refuting $N_2(X) = O(X^\theta)$ for every $\theta < 13/22$. Thus any argument relaxing $S_1(X) \le A_2(X) \le N_2(X)$ (`Lemma 11` of `arXiv:2603.29970v3`) cannot reach $O(X^{1/2+\varepsilon})$ (`first_lattice_relaxation_blocks_theorem_one_upgrade`).
- **Second Hyperelliptic Lattice Relaxation Barrier (`no_sub_six_elevenths_bound_on_second_lattice`)**: Using `five_mul_even_pow_ne_sq` ($5 x^{22} \neq u^2$ for all $x \ge 1$), `second_hyperelliptic_box_lower_at_pow` proves $N_4(2 m^{22}) \ge 4 m^{12} + m$ for all $m \ge 1$, establishing $N_4(X) = \Omega(X^{6/11})$ unconditionally and blocking any sub-$6/11$ bound through `Lemma 12`.
- **Non-Uniformity of Qualitative `abc` Across Growing Layers $k \asymp \log X$**: In the Cassini–Simson `abc` exponent $\alpha = 9/2 - (22k - 9/2)\varepsilon$, keeping $\alpha > 0$ up to $k \asymp \log X$ requires $\varepsilon \ll 1/\log X$; because qualitative `abc` allows $C_\varepsilon$ to grow arbitrarily as $\varepsilon \to 0^+$, breaking $O(X^{1/2} \log X)$ globally requires either a uniform $k$-aspect Thue/Baker bound $O(X^\theta)$ ($\theta < 1/2$) on $k > K$ (`tauPrimeValueCount_upper_of_abc_and_tail`) or an effective/explicit `abc` constant $C_\varepsilon$.

## Surviving hypotheses

- **Lehmer's Nonvanishing Conjecture (`LehmerRamanujanTauNonvanishingConjecture`)**: $\tau(n) \neq 0$ for all $n \ge 1$.
- **Infinitude and Sato–Tate Order of Prime $\tau$-Values (`RamanujanTauInfinitelyManyPrimeValuesConjecture`, `RamanujanTauSatoTateOneEleventhOrderConjecture`)**: Infinitely many primes occur as $|\tau(n)|$, with heuristic asymptotic order $S(X) \asymp X^{1/11} / (\log X)^2$.
- **Unconditional Zero-Density Closure mod $23$ (`RamanujanTauUnconditionalZeroDensityPrimesConjecture`)**: Proving $S(X) = o(X / \log X)$ without `abc` in the four remaining congruence classes $\ell \equiv 1, 3, 5, 22 \pmod{23}$.
- **Uniform Tail Exponent Below $1/2$ (`tauPrimeValueCount_upper_of_abc_and_tail`)**: Lowering Xiong's uniform $k$-aspect exponent $\theta = 1/2$ on layers $K < k < \log X / (2 \log 2)$ for any fixed $K$, which transfers immediately to $S(X) = O(X^\theta \log X)$ under `abc`.
