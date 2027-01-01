# Kazhdan Property (T) SOS Identity and Uniform Cayley Expanders for `SL₃`

Pure-MIT, kernel-verified formalization of an Ozawa / Netzer–Thom / Kaluba–Nowak–Ozawa
sum-of-squares (SOS) group-ring identity in `ℝ[SL₃(ℤ)]` and the resulting uniform spectral gap and
left/right lazy-walk expander mixing for the Cayley family `Cay(SL₃(𝔽_p), S)` over all primes `p`.

> **Scope note:** This package formalizes the algebraic group-ring SOS identity for `SL₃(ℤ)` and
> its finite-quotient spectral-gap and mixing consequences; it does not itself formalize Kazhdan's
> property (T) for arbitrary unitary representations. Moreover, `SpectralGap.lean` proves uniform
> left and right **lazy-walk** `ℓ₂`-contraction and expander mixing (the Laplacian upper bound `24`
> alone does not exclude eigenvalue `-1` for the non-lazy normalized adjacency operator). The 12
> signed transvection generators are counted with multiplicity (at `p = 2`, `+1 = -1` coincide).

## Literature

- D. A. Kazhdan (1967), *Connection of the dual space of a group with the structure of its closed
  subgroups*, Funct. Anal. Appl. 1: 63–65.
- G. A. Margulis (1973), *Explicit constructions of concentrators*, Probl. Peredachi Inf.
  9(4): 71–80.
- T. Netzer and A. Thom (2015), *Kazhdan's property (T) via semidefinite programming*,
  Expo. Math. 33(4): 472–487 (arXiv:1411.2488) — radius-2 SOS construction for `SL₃(ℤ)` with
  spectral gap `1/6`.
- N. Ozawa (2016), *Noncommutative real algebraic geometry of Kazhdan's property (T)*,
  J. Inst. Math. Jussieu 15(1): 85–90 (arXiv:1312.5431, DOI: `10.1017/S1474748014000309`) —
  characterization of Kazhdan's property (T) via a sum-of-squares decomposition of `Δ² - κ Δ` in
  `ℝ[Γ]` and the resulting spectral gap on finite quotients.
- M. Kaluba, P. W. Nowak, and N. Ozawa (2019), *Aut(𝔽₅) has property (T)*,
  Math. Ann. 375: 1169–1191 — symmetrized/orbit-compressed rational SDP certification method.

## Modules

- [`Transvections.lean`](Transvections.lean): The 12 signed elementary transvections
  `I ± E_{i,j} ∈ SL₃(R)` built directly on Mathlib's `Matrix.SpecialLinearGroup.transvection`,
  elementary generation `sl3_top_eq_closure_transvections` over `ZMod p` for every prime `p`, and
  polynomial cardinality bounds `pow_three_le_card_sl3`, `card_sl3_le_pow_nine`.
- [`CertData.lean`](CertData.lean): Zero-Mathlib (`PureKernelStreamEngine`-only) pure-kernel
  (`decide +kernel`) automorphism-compressed integer SOS certificate over the radius-2 ball
  `B₂ ⊂ SL₃(ℤ)` (`|B₂| = 121`, 209 orbits under the 4-generator automorphism group and inversion).
- [`Soundness.lean`](Soundness.lean): Bridges `CertData` to `Matrix.SpecialLinearGroup (Fin 3) ℤ`,
  proving PSDness of the `121 × 121` Gram matrix `gMatZ` via its graph-Laplacian factorization and
  the exact group-ring identity `kazhdan_groupRing_eval_eq`:
  `8192 Δ² - 1024 Δ = B₂ᵀ G_ℤ B₂ ⪰ 0` in `ℝ[SL₃(ℤ)]`.
- [`SpectralGap.lean`](SpectralGap.lean): Pushes the group-ring SOS identity to every prime
  quotient `SL₃(𝔽_p)`, proving `kazhdan_sos_ineq_modp`, trivial kernel on mean-zero functions
  `eq_const_of_lapMat_mulVec_eq_zero`, uniform spectral gap
  `lapMat_eigenvalue_zero_or_ge_one_eighth` (`1/8 ≤ λ ≤ 24` for every nonzero Laplacian
  eigenvalue), `ℓ₂`-contraction `norm_sq_lazyWalkMat_pow_mulVec_le` (`(191 / 192)^t`), and
  left/right lazy-walk expander mixing (`right_lazyWalk_expander_mixing`,
  `left_lazyWalk_expander_mixing`).

## Verification

All proofs are checked purely in the Lean 4 kernel (`decide +kernel` via `PureKernelStream`,
zero `sorry`, zero `native_decide`, standard Lean kernel axioms only).
