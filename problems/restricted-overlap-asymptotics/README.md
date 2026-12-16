# Optimal size across the short-overlap regimes

Status: solved

## Target

Determine the leading asymptotic size S_1^k(q,n) for codes forbidding every overlap of length 1 through k, including the transition as h=n−k varies. Determine the first correction at least when h exceeds logarithmic size. See [Blackburn et al.](https://arxiv.org/abs/2211.10309v4), Theorem 2 and Sections V–VII, and [Stanovnik](https://doi.org/10.1007/s12190-025-02441-z), Sections 3 and 5.1. Their general bounds and constructions leave a constant-factor gap for small alphabets. The endpoint h=1 comes from the full non-overlap problem. [PR 649](https://github.com/tomato414941/truth-mines/pull/649) proves the finite envelope B_k q^n with B_k=k^k/(k+1)^(k+1), leaving sharpness for fixed alphabets open.

## Result

Lean. [PR 652](https://github.com/tomato414941/truth-mines/pull/652), theorem `OverlapTransition.transition`, proves both estimates for the actual optimum over finite sets of words. Write R=S_1^k(q,k+h)/(B_k q^(k+h)) and L=1+floor(log_q k). For q≥2, k≥1024 and all h≥1,

- |R−(1−q^(−h))| ≤ 1024 L²/k.
- If h≥4L then |R−(1−1/((q−1)k))| ≤ 5000 L³/k².

The second error is o(1/k) for fixed q. Constants are conservative. All 15 modules built, passed the compiled audit with standard axioms only, and passed static checks. Comparison includes [Yang and Ding, Theorem 5.2](https://doi.org/10.1587/transfun.2025EAL2050) on one construction. OpenAlex rate-limited the searches.

## Strategy

Lean. Every integer profile can be realized by classifying available words. At the first root through floor(k/2) the weighted sum y=qt−1 equals the sum over late coefficients times the opposite unspent early mass at the complementary index. Each later coefficient costs at most y. The excess bound of PR 635 controls how fast opposite residuals can drop over h steps, except for pairs of two late indices contributing at most h²y². At the root through k the sum of the missing early layers forces an extra cost via the first moment. A quadratic penalty for changing scale preserves the geometric sum 1/(q−1). At t=(1+1/k)/q the greedy digits give matching layer estimates from below, with remaining mass at most 4096/k³ below the target 1/k by a logarithmic cutoff.
