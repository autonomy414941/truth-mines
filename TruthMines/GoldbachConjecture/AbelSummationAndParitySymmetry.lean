/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.GoldbachConjecture.SignedPhaseCancellationAndDyadic

/-!
# Abel Summation Reduction to Real Prime-Counting AP Discrepancy & Odd-Weight Half-Spectrum Symmetry

Advances Phase 5 of the binary strong Goldbach campaign by eliminating complex oscillatory sums from
the major-arc hypothesis via discrete Abel summation by parts and halving the minor-arc spectrum via
odd-support parity anti-periodicity:

1. **Reduced-Residue Ramanujan Permutation & Discrete Abel Summation by Parts**
   (`sum_coprime_eChar_mul_eq_ramanujanSum_one`,
   `norm_eChar_sub_one_le`,
   `norm_sum_Icc_mul_eChar_le`,
   `norm_oddMajorArcPointError_le_primeCountAP`):
   * Proves $\sum_{0 \le b < q,\, \gcd(q,b)=1} e_M(a (M / q) b) = c_q(1)$ for every $q \mid M$ and
     $\gcd(q, a) = 1$ by reduced-residue permutation.
   * Proves discrete Abel summation on `[1, L]`: if $|\sum_{n=1}^t d(n)| \le D$ for all $1 \le t \le L$,
     then $\|\sum_{n=1}^L d(n) e_M(h n)\| \le D (1 + 2\pi |h| L / M)$.
   * Combines with `oddNonCoprimeSum_le_card_primeFactors_mul_log` to bound
     `‖oddMajorArcPointError M X q a h‖` unconditionally by
     $$\omega(q) \log(X - 1) + \varphi(q) E_q \left(1 + \frac{2\pi |h| (X - 1)}{M}\right)$$
     whenever $|\psi_{\text{odd}}(t; q, b) - t / \varphi(q)| \le E_q$ for all $1 \le t \le X - 1$ and
     $\gcd(q, b) = 1$, connecting `goldbachPartition_of_concreteMajorArcs_signedPhase` and
     `hmaj_dyadic_of_majorArcPointError` directly to real Siegel–Walfisz AP prime counts.
2. **Parity Anti-Periodicity of `oddVonMangoldt` & Half-Spectrum Minor-Arc Folding**
   (`expSum_oddVonMangoldt_add_half`,
   `concreteMajorArcs_half_periodic`,
   `signedMinorArcExcess_oddVonMangoldt_eq_half_spectrum`):
   * Proves $S_{2K, X, \Lambda_{\text{odd}}}(r + K) = -S_{2K, X, \Lambda_{\text{odd}}}(r)$ for all
     $r \in \mathbb{N}$.
   * Proves that whenever $2 \mid Q_0$ and $Q_0 \mid K$, `concreteMajorArcs (2 * K) Q₀ H` is
     invariant under $r \mapsto (r + K) \bmod (2K)$, folding `signedMinorArcExcess` cleanly onto
     the half-spectrum `range K \ 𝓜`.
-/

@[expose] public noncomputable section

namespace TruthMines.GoldbachConjecture

open Finset
open scoped BigOperators ArithmeticFunction.vonMangoldt

/-! ## 1. Reduced-Residue Ramanujan Permutation & Discrete Abel Summation -/

/-- Multiplication by `a` (`q.Coprime a`) permutes `(range q).filter q.Coprime`, so for every
`q ∣ M` (`0 < q`, `0 < M`),
`∑_{0 ≤ b < q, gcd(q, b) = 1} e_M((a * (M / q)) * b) = (ramanujanSum q 1 : ℂ)`. -/
theorem sum_coprime_eChar_mul_eq_ramanujanSum_one {M q a : ℕ}
    (hM : 0 < M) (hq : 0 < q) (hdvd : q ∣ M) (hcop_a : q.Coprime a) :
    ∑ b ∈ (range q).filter q.Coprime,
      eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) =
    (ramanujanSum q 1 : ℂ) := by
  let S := (range q).filter q.Coprime
  let perm : ℕ → ℕ := fun b => (a * b) % q
  have hmaps : S.image perm ⊆ S := by
    intro u hu
    rcases mem_image.mp hu with ⟨b, hb, rfl⟩
    rcases mem_filter.mp hb with ⟨_, hcop_b⟩
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq), ?_⟩
    have hcop_ab : q.Coprime (a * b) := hcop_a.mul_right hcop_b
    dsimp only [perm]
    rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime] at hcop_ab
  have hinj : Set.InjOn perm (S : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 := mem_range.mp (mem_filter.mp (mem_coe.mp hb₁)).1
    have h2 := mem_range.mp (mem_filter.mp (mem_coe.mp hb₂)).1
    dsimp [perm] at heq
    wlog hle : b₁ ≤ b₂ generalizing b₁ b₂
    · exact (this hb₂ hb₁ heq.symm h2 h1 (by omega)).symm
    have hdvd_diff : q ∣ a * (b₂ - b₁) := by
      have hm1 := Nat.div_add_mod (a * b₁) q
      have hm2 := Nat.div_add_mod (a * b₂) q
      have hsub : a * b₂ - a * b₁ = a * (b₂ - b₁) := (Nat.mul_sub_left_distrib a b₂ b₁).symm
      refine ⟨(a * b₂) / q - (a * b₁) / q, ?_⟩
      have hdiv_le : (a * b₁) / q ≤ (a * b₂) / q :=
        Nat.div_le_div_right (Nat.mul_le_mul_left a hle)
      rw [← hsub, Nat.mul_sub_left_distrib]
      omega
    have hq_dvd_sub : q ∣ (b₂ - b₁) := hcop_a.dvd_of_dvd_mul_left hdvd_diff
    by_cases hbe : b₁ = b₂
    · exact hbe
    · have hpos : 0 < b₂ - b₁ := by omega
      have hge : q ≤ b₂ - b₁ := Nat.le_of_dvd hpos hq_dvd_sub
      omega
  have himg_eq : S.image perm = S :=
    eq_of_subset_of_card_le hmaps (by rw [card_image_of_injOn hinj])
  have hMq : q * (M / q) = M := Nat.mul_div_cancel' hdvd
  have hpt : ∀ b ∈ S,
      eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) =
        eChar M (((perm b * (M / q) : ℕ) : ℤ) * ((1 : ℕ) : ℤ)) := by
    intro b _
    dsimp only [perm]
    have hdiv : a * b = q * ((a * b) / q) + (a * b) % q := (Nat.div_add_mod (a * b) q).symm
    have harg : ((a * (M / q) : ℕ) : ℤ) * (b : ℤ) =
        (((a * b) % q * (M / q) : ℕ) : ℤ) * ((1 : ℕ) : ℤ) +
          (((a * b) / q : ℕ) : ℤ) * (M : ℤ) := by
      have hnat : (a * (M / q)) * b = ((a * b) % q) * (M / q) * 1 + ((a * b) / q) * M := by
        calc
          (a * (M / q)) * b = (a * b) * (M / q) := by ring
          _ = (q * ((a * b) / q) + (a * b) % q) * (M / q) := by nth_rw 1 [hdiv]
          _ = ((a * b) % q) * (M / q) * 1 + ((a * b) / q) * (q * (M / q)) := by ring
          _ = ((a * b) % q) * (M / q) * 1 + ((a * b) / q) * M := by rw [hMq]
      exact_mod_cast hnat
    rw [harg, eChar_add_int_mul M hM]
  let g : ℕ → ℂ := fun u => eChar M (((u * (M / q) : ℕ) : ℤ) * ((1 : ℕ) : ℤ))
  calc
    ∑ b ∈ S, eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ))
        = ∑ b ∈ S, g (perm b) := sum_congr rfl hpt
    _ = ∑ u ∈ S.image perm, g u := (sum_image hinj).symm
    _ = ∑ u ∈ S, g u := by rw [himg_eq]
    _ = (starRingEnd ℂ) (∑ u ∈ S, eChar M (-(((u * (M / q) : ℕ) : ℤ) * ((1 : ℕ) : ℤ)))) := by
          rw [map_sum]
          refine sum_congr rfl fun u _ => ?_
          dsimp only [g]
          rw [conj_eChar, neg_neg]
    _ = (ramanujanSum q 1 : ℂ) := by
          dsimp only [S]
          rw [sum_coprime_eChar_neg_eq_ramanujanSum hM hq hdvd 1, Complex.conj_ofReal]

/-- Upper bound `‖eChar M h - 1‖ ≤ 2π |h| / M` valid for **every** `M > 0` and `h : ℤ`. -/
theorem norm_eChar_sub_one_le {M : ℕ} (hM : 0 < M) (h : ℤ) :
    ‖eChar M h - 1‖ ≤ 2 * Real.pi * ((|h| : ℤ) : ℝ) / (M : ℝ) := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  set α : ℝ := 2 * Real.pi * (h : ℝ) / (M : ℝ)
  set θ : ℝ := Real.pi * ((|h| : ℤ) : ℝ) / (M : ℝ)
  have hcos_eq : Real.cos α = 1 - 2 * Real.sin θ ^ 2 := by
    have habs_R : ((|h| : ℤ) : ℝ) = |(h : ℝ)| := by norm_cast
    have hcos_α : Real.cos α = Real.cos (2 * θ) := by
      dsimp [α, θ]
      rw [habs_R]
      rcases le_or_gt 0 (h : ℝ) with hhnn | hhneg
      · rw [abs_of_nonneg hhnn]; ring_nf
      · rw [abs_of_neg hhneg]
        have hneg : 2 * (Real.pi * -(h : ℝ) / (M : ℝ)) =
            -(2 * Real.pi * (h : ℝ) / (M : ℝ)) := by ring
        rw [hneg, Real.cos_neg]
    rw [hcos_α, two_mul, Real.cos_add]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hnorm_sq : ‖eChar M h - 1‖ ^ 2 = (2 * |Real.sin θ|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hexp : eChar M h - 1 =
        ((Real.cos α - 1 : ℝ) : ℂ) + ((Real.sin α : ℝ) : ℂ) * Complex.I := by
      unfold eChar
      change Complex.exp ((α : ℂ) * Complex.I) - 1 = _
      rw [Complex.exp_ofReal_mul_I]
      push_cast; ring
    rw [hexp, Complex.normSq_add_mul_I]
    have hsc := Real.sin_sq_add_cos_sq α
    have hsq_abs : |Real.sin θ| ^ 2 = Real.sin θ ^ 2 := sq_abs _
    nlinarith [hcos_eq, hsc, hsq_abs]
  have hnorm_eq : ‖eChar M h - 1‖ = 2 * |Real.sin θ| := by
    have hnn : 0 ≤ 2 * |Real.sin θ| := by positivity
    nlinarith [norm_nonneg (eChar M h - 1), hnn, hnorm_sq]
  have hθ_nn : 0 ≤ θ := by
    dsimp [θ]
    have : (0 : ℝ) ≤ ((|h| : ℤ) : ℝ) := by exact_mod_cast (abs_nonneg h)
    positivity
  have hsin_le : |Real.sin θ| ≤ θ :=
    (Real.abs_sin_le_abs).trans_eq (abs_of_nonneg hθ_nn)
  rw [hnorm_eq]
  have h2θ : 2 * θ = 2 * Real.pi * ((|h| : ℤ) : ℝ) / (M : ℝ) := by dsimp [θ]; ring
  linarith

private lemma abel_sum_Icc_eChar (M : ℕ) (d : ℕ → ℝ) (h : ℤ) :
    ∀ L : ℕ, 1 ≤ L →
      ∑ n ∈ Icc 1 L, (d n : ℂ) * eChar M (h * (n : ℤ)) =
        ((∑ n ∈ Icc 1 L, d n : ℝ) : ℂ) * eChar M (h * (L : ℤ)) +
          ∑ t ∈ Icc 1 (L - 1),
            ((∑ n ∈ Icc 1 t, d n : ℝ) : ℂ) *
              (eChar M (h * (t : ℤ)) - eChar M (h * ((t + 1 : ℕ) : ℤ))) := by
  intro L hL
  induction L with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp
    · have hk1 : 1 ≤ k := by omega
      have hIcc_succ : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      have hnot_mem : k + 1 ∉ Icc 1 k := by simp
      rw [hIcc_succ, sum_insert hnot_mem, ih hk1]
      have hsub1 : k + 1 - 1 = k := by omega
      rw [hsub1]
      have hIcc_k : Icc 1 k = insert k (Icc 1 (k - 1)) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      have hnot_k : k ∉ Icc 1 (k - 1) := by
        simp only [mem_Icc]
        omega
      nth_rw 3 [hIcc_k]
      rw [sum_insert hnot_k]
      have hsum_d : ((∑ n ∈ insert (k + 1) (Icc 1 k), d n : ℝ) : ℂ) =
          (d (k + 1) : ℂ) + ((∑ n ∈ Icc 1 k, d n : ℝ) : ℂ) := by
        rw [sum_insert hnot_mem]
        push_cast; rfl
      rw [hsum_d]
      ring

/-- **Discrete Abel Summation-by-Parts Inequality on `[1, L]`**:
if `|∑_{n = 1}^t d(n)| ≤ D` (`0 ≤ D`) for every `t ∈ Icc 1 L`, then
`‖∑_{n = 1}^L d(n) e_M(h n)‖ ≤ D * (1 + 2π |h| L / M)`. -/
theorem norm_sum_Icc_mul_eChar_le {M : ℕ} (hM : 0 < M) (d : ℕ → ℝ) (L : ℕ) (h : ℤ)
    {D : ℝ} (hD : 0 ≤ D)
    (hpart : ∀ t ∈ Icc 1 L, |∑ n ∈ Icc 1 t, d n| ≤ D) :
    ‖∑ n ∈ Icc 1 L, (d n : ℂ) * eChar M (h * (n : ℤ))‖ ≤
      D * (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * (L : ℝ) / (M : ℝ)) := by
  have hMR_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  by_cases hL0 : L = 0
  · subst hL0
    simp
    exact hD
  · have hL1 : 1 ≤ L := by omega
    rw [abel_sum_Icc_eChar M d h L hL1]
    have hfirst :
        ‖((∑ n ∈ Icc 1 L, d n : ℝ) : ℂ) * eChar M (h * (L : ℤ))‖ ≤ D := by
      rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hpart L (mem_Icc.mpr ⟨hL1, le_rfl⟩)
    have hdiff_norm : ∀ t : ℕ,
        ‖eChar M (h * (t : ℤ)) - eChar M (h * ((t + 1 : ℕ) : ℤ))‖ ≤
          2 * Real.pi * ((|h| : ℤ) : ℝ) / (M : ℝ) := by
      intro t
      have hfac : eChar M (h * (t : ℤ)) - eChar M (h * ((t + 1 : ℕ) : ℤ)) =
          -(eChar M (h * (t : ℤ)) * (eChar M h - 1)) := by
        have hadd : h * ((t + 1 : ℕ) : ℤ) = h * (t : ℤ) + h := by push_cast; ring
        rw [hadd, eChar_add]
        ring
      rw [hfac, norm_neg, norm_mul, norm_eChar, one_mul]
      exact norm_eChar_sub_one_le hM h
    have hrest :
        ‖∑ t ∈ Icc 1 (L - 1),
          ((∑ n ∈ Icc 1 t, d n : ℝ) : ℂ) *
            (eChar M (h * (t : ℤ)) - eChar M (h * ((t + 1 : ℕ) : ℤ)))‖ ≤
        ((L - 1 : ℕ) : ℝ) * (D * (2 * Real.pi * ((|h| : ℤ) : ℝ) / (M : ℝ))) := by
      calc
        ‖∑ t ∈ Icc 1 (L - 1),
            ((∑ n ∈ Icc 1 t, d n : ℝ) : ℂ) *
              (eChar M (h * (t : ℤ)) - eChar M (h * ((t + 1 : ℕ) : ℤ)))‖
            ≤ ∑ t ∈ Icc 1 (L - 1),
                ‖((∑ n ∈ Icc 1 t, d n : ℝ) : ℂ) *
                  (eChar M (h * (t : ℤ)) - eChar M (h * ((t + 1 : ℕ) : ℤ)))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _t ∈ Icc 1 (L - 1), (D * (2 * Real.pi * ((|h| : ℤ) : ℝ) / (M : ℝ))) := by
              refine sum_le_sum fun t ht => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
              have htL : t ∈ Icc 1 L :=
                mem_Icc.mpr ⟨(mem_Icc.mp ht).1, (mem_Icc.mp ht).2.trans (Nat.sub_le L 1)⟩
              exact mul_le_mul (hpart t htL) (hdiff_norm t) (norm_nonneg _) hD
        _ = ((L - 1 : ℕ) : ℝ) * (D * (2 * Real.pi * ((|h| : ℤ) : ℝ) / (M : ℝ))) := by
              rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    have hLm1_le : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
    have hstep_nn : 0 ≤ D * (2 * Real.pi * ((|h| : ℤ) : ℝ) / (M : ℝ)) := by
      have : (0 : ℝ) ≤ ((|h| : ℤ) : ℝ) := by exact_mod_cast (abs_nonneg h)
      positivity
    calc
      ‖((∑ n ∈ Icc 1 L, d n : ℝ) : ℂ) * eChar M (h * (L : ℤ)) +
          ∑ t ∈ Icc 1 (L - 1),
            ((∑ n ∈ Icc 1 t, d n : ℝ) : ℂ) *
              (eChar M (h * (t : ℤ)) - eChar M (h * ((t + 1 : ℕ) : ℤ)))‖
          ≤ ‖((∑ n ∈ Icc 1 L, d n : ℝ) : ℂ) * eChar M (h * (L : ℤ))‖ +
              ‖∑ t ∈ Icc 1 (L - 1),
                ((∑ n ∈ Icc 1 t, d n : ℝ) : ℂ) *
                  (eChar M (h * (t : ℤ)) - eChar M (h * ((t + 1 : ℕ) : ℤ)))‖ :=
            norm_add_le _ _
      _ ≤ D + ((L : ℝ) * (D * (2 * Real.pi * ((|h| : ℤ) : ℝ) / (M : ℝ)))) := by
            linarith [hfirst, hrest, mul_le_mul_of_nonneg_right hLm1_le hstep_nn]
      _ = D * (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * (L : ℝ) / (M : ℝ)) := by ring

/-- Real prime-counting function `ψ_odd(t; q, b) = ∑_{1 ≤ n ≤ t, n ≡ b (mod q)} Λ_odd(n)` in an
arithmetic progression `b mod q`. -/
def oddPrimeCountAP (t q b : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 t).filter (fun n => n % q = b), oddVonMangoldt n

/-- **Reduction of `oddMajorArcPointError` to Real Siegel–Walfisz AP Prime-Counting Error**:
for any `q ∣ M` (`0 < q`, `0 < M`), reduced residue `q.Coprime a`, and shift `h : ℤ`, if
`|oddPrimeCountAP t q b - t / φ(q)| ≤ E_q` (`0 ≤ E_q`) for every `t ∈ Icc 1 (X - 1)` and
`b ∈ (range q).filter q.Coprime`, then
`‖oddMajorArcPointError M X q a h‖ ≤
  ω(q) * log(X - 1) + φ(q) * E_q * (1 + 2π |h| (X - 1) / M)`. -/
theorem norm_oddMajorArcPointError_le_primeCountAP {M X q a : ℕ}
    (hM : 0 < M) (hq : 0 < q) (hdvd : q ∣ M) (hcop_a : q.Coprime a) (h : ℤ)
    {E_q : ℝ} (hE : 0 ≤ E_q)
    (hSW : ∀ b ∈ (range q).filter q.Coprime, ∀ t ∈ Icc 1 (X - 1),
      |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ E_q) :
    ‖oddMajorArcPointError M X q a h‖ ≤
      (q.primeFactors.card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
        (q.totient : ℝ) * E_q *
          (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / (M : ℝ)) := by
  classical
  let S_q := (range q).filter q.Coprime
  let L := X - 1
  -- Decompose `expSum M X oddVonMangoldt (majorArcFreq M (q, a, h))` into non-coprime + reduced APs.
  have hexp_split :
      expSum M X oddVonMangoldt (majorArcFreq M (q, a, h)) =
        (∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
          (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))) +
        ∑ b ∈ S_q,
          eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
            ∑ n ∈ Icc 1 L,
              ((if n % q = b then oddVonMangoldt n else 0 : ℝ) : ℂ) *
                eChar M (h * (n : ℤ)) := by
    unfold expSum
    change ∑ n ∈ Icc 1 L, _ = _
    rw [← sum_filter_add_sum_filter_not (Icc 1 L) (fun n => q.Coprime n), add_comm]
    congr 1
    -- On `q.Coprime n`, `n % q ∈ S_q` and `eChar M (freq * n) = eChar M ((a*(M/q))*b) * eChar M (h*n)`.
    have hcop_part :
        ∑ n ∈ (Icc 1 L).filter (fun n => q.Coprime n),
          (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ)) =
        ∑ b ∈ S_q, ∑ n ∈ (Icc 1 L).filter (fun n => n % q = b),
          (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ)) := by
      have hbi : (Icc 1 L).filter (fun n => q.Coprime n) =
          S_q.biUnion (fun b => (Icc 1 L).filter (fun n => n % q = b)) := by
        ext n
        simp only [mem_filter, mem_biUnion, S_q, mem_range]
        constructor
        · rintro ⟨hnL, hcn⟩
          refine ⟨n % q, ⟨Nat.mod_lt n hq, ?_⟩, hnL, rfl⟩
          rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime] at hcn
        · rintro ⟨b, ⟨_, hcb⟩, hnL, rfl⟩
          refine ⟨hnL, ?_⟩
          rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime]
      rw [hbi, sum_biUnion]
      intro b₁ _ b₂ _ hne s hs₁ hs₂ n hn
      have h1 := (mem_filter.mp (hs₁ hn)).2
      have h2 := (mem_filter.mp (hs₂ hn)).2
      exact (hne (h1.symm.trans h2)).elim
    rw [hcop_part]
    refine sum_congr rfl fun b hb => ?_
    rw [mul_sum]
    have hMq : q * (M / q) = M := Nat.mul_div_cancel' hdvd
    have hfilt_ite :
        ∑ n ∈ (Icc 1 L).filter (fun n => n % q = b),
          (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ)) =
        ∑ n ∈ Icc 1 L,
          eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
            (((if n % q = b then oddVonMangoldt n else 0 : ℝ) : ℂ) *
              eChar M (h * (n : ℤ))) := by
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      by_cases hnb : n % q = b
      · simp only [hnb, ↓reduceIte]
        unfold majorArcFreq
        dsimp only
        rw [eChar_modNat_mul hM]
        have hdiv_n : n = q * (n / q) + b := by rw [← hnb]; exact (Nat.div_add_mod n q).symm
        have harg : (((a * (M / q) : ℕ) : ℤ) + h) * (n : ℤ) =
            (((a * (M / q) : ℕ) : ℤ) * (b : ℤ) + h * (n : ℤ)) +
              ((a * (n / q) : ℕ) : ℤ) * (M : ℤ) := by
          have hnat : (a * (M / q)) * n = (a * (M / q)) * b + (a * (n / q)) * M := by
            calc
              (a * (M / q)) * n = (a * (M / q)) * (q * (n / q) + b) := by nth_rw 1 [hdiv_n]
              _ = (a * (M / q)) * b + (a * (n / q)) * (q * (M / q)) := by ring
              _ = (a * (M / q)) * b + (a * (n / q)) * M := by rw [hMq]
          have hint : ((a * (M / q) : ℕ) : ℤ) * (n : ℤ) =
              ((a * (M / q) : ℕ) : ℤ) * (b : ℤ) + ((a * (n / q) : ℕ) : ℤ) * (M : ℤ) := by
            exact_mod_cast hnat
          linarith
        rw [harg, eChar_add_int_mul M hM, eChar_add]
        ring
      · simp [hnb]
    rw [hfilt_ite, ← mul_sum]
  -- Express `majorArcLocalModel M X q h` over the same `b ∈ S_q` sum via `sum_coprime_eChar_mul_eq_ramanujanSum_one`.
  have hmodel_split :
      majorArcLocalModel M X q h =
        ∑ b ∈ S_q,
          eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
            ∑ n ∈ Icc 1 L, ((1 / (q.totient : ℝ) : ℝ) : ℂ) * eChar M (h * (n : ℤ)) := by
    unfold majorArcLocalModel flatExpSum
    change ((ramanujanSum q 1 / (q.totient : ℝ) : ℝ) : ℂ) * ∑ n ∈ Icc 1 L, _ = _
    simp_rw [← mul_sum]
    rw [← sum_mul]
    dsimp only [S_q]
    rw [sum_coprime_eChar_mul_eq_ramanujanSum_one hM hq hdvd hcop_a]
    push_cast; ring
  -- Subtract and bound via `oddNonCoprimeSum_le_card_primeFactors_mul_log` + `norm_sum_Icc_mul_eChar_le`.
  have herr_eq :
      oddMajorArcPointError M X q a h =
        (∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
          (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))) +
        ∑ b ∈ S_q,
          eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
            ∑ n ∈ Icc 1 L,
              (((if n % q = b then oddVonMangoldt n else 0) - 1 / (q.totient : ℝ) : ℝ) : ℂ) *
                eChar M (h * (n : ℤ)) := by
    unfold oddMajorArcPointError
    rw [hexp_split, hmodel_split, add_sub_assoc]
    congr 1
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun n _ => ?_
    push_cast; ring
  rw [herr_eq]
  have hram_le :
      ‖∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
        (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))‖ ≤
      (q.primeFactors.card : ℝ) * Real.log ((L : ℕ) : ℝ) := by
    calc
      ‖∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
          (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))‖
          ≤ ∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
              ‖(oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))‖ :=
            norm_sum_le _ _
      _ = ∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n), oddVonMangoldt n := by
            refine sum_congr rfl fun n _ => ?_
            rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg]
            unfold oddVonMangoldt coprimeVonMangoldt
            split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
      _ ≤ (q.primeFactors.card : ℝ) * Real.log ((L : ℕ) : ℝ) :=
            oddNonCoprimeSum_le_card_primeFactors_mul_log hq.ne' X
  have hap_le :
      ‖∑ b ∈ S_q,
        eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
          ∑ n ∈ Icc 1 L,
            (((if n % q = b then oddVonMangoldt n else 0) - 1 / (q.totient : ℝ) : ℝ) : ℂ) *
              eChar M (h * (n : ℤ))‖ ≤
      (q.totient : ℝ) * E_q *
        (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * (L : ℝ) / (M : ℝ)) := by
    have hcard_Sq : S_q.card = q.totient := by
      dsimp [S_q]
      exact rfl
    calc
      ‖∑ b ∈ S_q,
          eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
            ∑ n ∈ Icc 1 L,
              (((if n % q = b then oddVonMangoldt n else 0) - 1 / (q.totient : ℝ) : ℝ) : ℂ) *
                eChar M (h * (n : ℤ))‖
          ≤ ∑ b ∈ S_q,
              ‖eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
                ∑ n ∈ Icc 1 L,
                  (((if n % q = b then oddVonMangoldt n else 0) - 1 / (q.totient : ℝ) : ℝ) : ℂ) *
                    eChar M (h * (n : ℤ))‖ := norm_sum_le _ _
      _ ≤ ∑ _b ∈ S_q,
            (E_q * (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * (L : ℝ) / (M : ℝ))) := by
            refine sum_le_sum fun b hb => ?_
            rw [norm_mul, norm_eChar, one_mul]
            refine norm_sum_Icc_mul_eChar_le hM
              (fun n => (if n % q = b then oddVonMangoldt n else 0) - 1 / (q.totient : ℝ))
              L h hE ?_
            intro t ht
            have hsum_d :
                ∑ n ∈ Icc 1 t,
                  ((if n % q = b then oddVonMangoldt n else 0) - 1 / (q.totient : ℝ)) =
                oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ) := by
              rw [sum_sub_distrib, ← sum_filter]
              unfold oddPrimeCountAP
              congr 1
              rw [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
              ring
            rw [hsum_d]
            exact hSW b hb t ht
      _ = (q.totient : ℝ) * E_q *
            (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * (L : ℝ) / (M : ℝ)) := by
            rw [sum_const, hcard_Sq, nsmul_eq_mul]
            ring
  calc
    ‖(∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
        (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))) +
      ∑ b ∈ S_q,
        eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
          ∑ n ∈ Icc 1 L,
            (((if n % q = b then oddVonMangoldt n else 0) - 1 / (q.totient : ℝ) : ℝ) : ℂ) *
              eChar M (h * (n : ℤ))‖
        ≤ ‖∑ n ∈ (Icc 1 L).filter (fun n => ¬ q.Coprime n),
            (oddVonMangoldt n : ℂ) * eChar M ((majorArcFreq M (q, a, h) : ℤ) * (n : ℤ))‖ +
          ‖∑ b ∈ S_q,
            eChar M (((a * (M / q) : ℕ) : ℤ) * (b : ℤ)) *
              ∑ n ∈ Icc 1 L,
                (((if n % q = b then oddVonMangoldt n else 0) - 1 / (q.totient : ℝ) : ℝ) : ℂ) *
                  eChar M (h * (n : ℤ))‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hram_le hap_le

/-! ## 2. Parity Anti-Periodicity of `oddVonMangoldt` & Half-Spectrum Minor-Arc Folding -/

/-- **Exact Parity Anti-Periodicity of `oddVonMangoldt` Exponential Sums**:
because `oddVonMangoldt a` vanishes for even `a` and `e_{2K}(K a) = -1` for odd `a`,
`expSum (2 * K) X oddVonMangoldt (r + K) = -expSum (2 * K) X oddVonMangoldt r` for every `K > 0`. -/
theorem expSum_oddVonMangoldt_add_half {K : ℕ} (hK : 0 < K) (X r : ℕ) :
    expSum (2 * K) X oddVonMangoldt (r + K) = -expSum (2 * K) X oddVonMangoldt r := by
  unfold expSum
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases hca : Nat.Coprime a 2
  · -- `a` is odd: `a = 2 * j + 1`.
    have hodd : a % 2 = 1 := by
      have hg := hca.gcd_eq_one
      have hm : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hm with h0 | h1
      · have hd2 : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
        rw [hg] at hd2; norm_num at hd2
      · exact h1
    set j : ℕ := a / 2
    have haj : a = 2 * j + 1 := by dsimp [j]; omega
    have hsplit : (((r + K : ℕ) : ℤ) * (a : ℤ)) =
        ((r : ℤ) * (a : ℤ) + (K : ℤ)) + (j : ℤ) * ((2 * K : ℕ) : ℤ) := by
      rw [haj]; push_cast; ring
    rw [hsplit, eChar_add_int_mul (2 * K) (by omega), eChar_add]
    have heK : eChar (2 * K) (K : ℤ) = -1 := by
      unfold eChar
      have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
      have hpi : ((2 * Real.pi * ((K : ℤ) : ℝ) / ((2 * K : ℕ) : ℝ) : ℝ) : ℂ) = (Real.pi : ℂ) := by
        have hr : 2 * Real.pi * ((K : ℤ) : ℝ) / ((2 * K : ℕ) : ℝ) = Real.pi := by
          push_cast; field_simp [hKR]
        rw [hr]
      rw [hpi, Complex.exp_pi_mul_I]
    rw [heK]
    ring
  · have h0 : oddVonMangoldt a = 0 := by
      unfold oddVonMangoldt coprimeVonMangoldt
      split_ifs; rfl
    rw [h0]
    simp

/-- Pointwise invariance of `(S_{2K}^2 - C_{2K}^2)` under `r ↦ r + K` for `oddVonMangoldt`. -/
theorem oddVonMangoldt_sin_sq_sub_cos_sq_add_half {K : ℕ} (hK : 0 < K) (X m r : ℕ) :
    ambientMidpointSin (2 * K) X oddVonMangoldt m (r + K) ^ 2 -
        ambientMidpointCos (2 * K) X oddVonMangoldt m (r + K) ^ 2 =
      ambientMidpointSin (2 * K) X oddVonMangoldt m r ^ 2 -
        ambientMidpointCos (2 * K) X oddVonMangoldt m r ^ 2 := by
  -- Both equal `-Re (expSum (2*K) X oddVonMangoldt _ ^ 2 * eChar (2*K) (- _ * (2*m)))`!
  have h1 := arcMainTerm_two_mul_eq_cos_sq_sub_sin_sq (2 * K) X oddVonMangoldt {r + K} m
  have h2 := arcMainTerm_two_mul_eq_cos_sq_sub_sin_sq (2 * K) X oddVonMangoldt {r} m
  unfold arcMainTerm arcComplexSum at h1 h2
  simp only [sum_singleton] at h1 h2
  have hKR : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * K)
  have hsame :
      (expSum (2 * K) X oddVonMangoldt (r + K)) ^ 2 *
          eChar (2 * K) (-(((r + K : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ))) =
        (expSum (2 * K) X oddVonMangoldt r) ^ 2 *
          eChar (2 * K) (-((r : ℤ) * ((2 * m : ℕ) : ℤ))) := by
    rw [expSum_oddVonMangoldt_add_half hK X r, neg_sq]
    congr 1
    have hper : -(((r + K : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ)) =
        -((r : ℤ) * ((2 * m : ℕ) : ℤ)) + (-(m : ℤ)) * ((2 * K : ℕ) : ℤ) := by
      push_cast; ring
    rw [hper, eChar_add_int_mul (2 * K) (by omega)]
  have hre_eq :
      ((1 / ((2 * K : ℕ) : ℂ)) *
        ((expSum (2 * K) X oddVonMangoldt (r + K)) ^ 2 *
          eChar (2 * K) (-(((r + K : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ))))).re =
      ((1 / ((2 * K : ℕ) : ℂ)) *
        ((expSum (2 * K) X oddVonMangoldt r) ^ 2 *
          eChar (2 * K) (-((r : ℤ) * ((2 * m : ℕ) : ℤ))))).re := by
    rw [hsame]
  rw [h1, h2] at hre_eq
  have hne : (1 / ((2 * K : ℕ) : ℝ)) ≠ 0 := one_div_ne_zero hKR.ne'
  have hsub := mul_left_cancel₀ hne hre_eq
  linarith

/-- **Half-Spectrum Folding of `signedMinorArcExcess` for `oddVonMangoldt`**:
for any `K > 0` and any half-period-invariant major-arc set `𝓜 ⊆ range (2 * K)` satisfying
`∀ r < K, r ∈ 𝓜 ↔ r + K ∈ 𝓜`,
`signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m =
  (1 / K) ∑_{r ∈ range K \ 𝓜} (S_{2K}(m, r)^2 - C_{2K}(m, r)^2)`. -/
theorem signedMinorArcExcess_oddVonMangoldt_eq_half_spectrum {K : ℕ} (hK : 0 < K)
    (X m : ℕ) {𝓜 : Finset ℕ}
    (hper : ∀ r < K, (r ∈ 𝓜 ↔ r + K ∈ 𝓜)) :
    signedMinorArcExcess (2 * K) X oddVonMangoldt 𝓜 m =
      (1 / (K : ℝ)) *
        ∑ r ∈ range K \ 𝓜,
          (ambientMidpointSin (2 * K) X oddVonMangoldt m r ^ 2 -
            ambientMidpointCos (2 * K) X oddVonMangoldt m r ^ 2) := by
  unfold signedMinorArcExcess
  let f : ℕ → ℝ := fun r =>
    ambientMidpointSin (2 * K) X oddVonMangoldt m r ^ 2 -
      ambientMidpointCos (2 * K) X oddVonMangoldt m r ^ 2
  change (1 / ((2 * K : ℕ) : ℝ)) * ∑ r ∈ range (2 * K) \ 𝓜, f r =
    (1 / (K : ℝ)) * ∑ r ∈ range K \ 𝓜, f r
  let L_set := range K \ 𝓜
  let U_set := L_set.image (fun r => r + K)
  have hpart : range (2 * K) \ 𝓜 = L_set ∪ U_set := by
    ext x
    simp only [mem_sdiff, mem_range, mem_union, mem_image, L_set, U_set]
    constructor
    · rintro ⟨hx2K, hxnot⟩
      by_cases hlt : x < K
      · exact Or.inl ⟨hlt, hxnot⟩
      · refine Or.inr ⟨x - K, ⟨by omega, ?_⟩, by omega⟩
        intro hmem
        have hiff := (hper (x - K) (by omega)).mp hmem
        have hadd : x - K + K = x := by omega
        rw [hadd] at hiff
        exact hxnot hiff
    · rintro (⟨hxK, hxnot⟩ | ⟨r, ⟨hrK, hrnot⟩, rfl⟩)
      · exact ⟨by omega, hxnot⟩
      · exact ⟨by omega, fun hmem => hrnot ((hper r hrK).mpr hmem)⟩
  have hdisj : Disjoint L_set U_set := by
    rw [disjoint_left]
    intro x hxL hxU
    have hxK : x < K := mem_range.mp (mem_sdiff.mp hxL).1
    rcases mem_image.mp hxU with ⟨r, _, rfl⟩
    omega
  have hinj_shift : Set.InjOn (fun r => r + K) (L_set : Set ℕ) :=
    fun r₁ _ r₂ _ heq => by dsimp only at heq; omega
  rw [hpart, sum_union hdisj]
  have hU_sum : ∑ x ∈ U_set, f x = ∑ r ∈ L_set, f r := by
    dsimp [U_set]
    rw [sum_image hinj_shift]
    refine sum_congr rfl fun r _ => oddVonMangoldt_sin_sq_sub_cos_sq_add_half hK X m r
  rw [hU_sum]
  have hKR : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  push_cast
  field_simp [hKR]
  ring

private lemma concreteMajorArcs_add_half_mod_mem {K Q₀ H : ℕ}
    (hK : 0 < K) (hQ : Q₀ ≠ 0) (hQ_even : 2 ∣ Q₀) (hQK : Q₀ ∣ K) :
    ∀ r ∈ concreteMajorArcs (2 * K) Q₀ H,
      (r + K) % (2 * K) ∈ concreteMajorArcs (2 * K) Q₀ H := by
  have hsq2 : Squarefree (2 : ℕ) := by
    intro y hy
    have hle : y * y ≤ 2 := Nat.le_of_dvd (by decide) hy
    have hpos : 0 < y := Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd hy) (by decide)
    have hy1 : y = 1 := by nlinarith
    subst hy1; exact isUnit_one
  intro r hr
  unfold concreteMajorArcs at hr ⊢
  rcases mem_image.mp hr with ⟨⟨q, a, h⟩, ht, rfl⟩
  rcases mem_majorArcTriples.mp ht with ⟨hq_filt, ha_filt, hh_Icc⟩
  dsimp only at hq_filt ha_filt hh_Icc
  rcases mem_filter.mp hq_filt with ⟨hq_div, hsq⟩
  have hq_dvd_Q : q ∣ Q₀ := (Nat.mem_divisors.mp hq_div).1
  have hq_dvd_K : q ∣ K := dvd_trans hq_dvd_Q hQK
  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq_dvd_K hK
  rcases mem_filter.mp ha_filt with ⟨ha_range, hcop_qa⟩
  -- Helper linking `(modNat (2*K) z + K) % (2*K)` to `modNat (2*K) (z + K)`.
  have hshift_mod : ∀ z : ℤ, (modNat (2 * K) z + K) % (2 * K) = modNat (2 * K) (z + (K : ℤ)) := by
    intro z
    have h2K_pos : 0 < 2 * K := by omega
    apply (Nat.cast_injective (R := ℤ))
    rw [cast_modNat h2K_pos]
    have hcast_lhs : (((modNat (2 * K) z + K) % (2 * K) : ℕ) : ℤ) =
        ((modNat (2 * K) z : ℤ) + (K : ℤ)) % ((2 * K : ℕ) : ℤ) := by
      norm_cast
    rw [hcast_lhs, cast_modNat h2K_pos, Int.emod_add_emod]
  by_cases h2q : 2 ∣ q
  · -- Case 1: `q = 2 * q'` with `Nat.Coprime 2 q'` and `Squarefree q'`.
    set q' : ℕ := q / 2
    have hq_eq : q = 2 * q' := (Nat.mul_div_cancel' h2q).symm
    have hsq_split : (2 : ℕ).Coprime q' ∧ Squarefree 2 ∧ Squarefree q' :=
      Nat.squarefree_mul_iff.mp (hq_eq ▸ hsq)
    rcases hsq_split with ⟨hcop2q', _, hsq'⟩
    have hq'_dvd_Q : q' ∣ Q₀ := dvd_trans ⟨2, by rw [hq_eq, mul_comm]⟩ hq_dvd_Q
    have hq'_pos : 0 < q' := Nat.pos_of_dvd_of_pos (dvd_trans hq'_dvd_Q hQK) hK
    have hcop2a : (2 : ℕ).Coprime a :=
      Nat.Coprime.coprime_dvd_left h2q hcop_qa
    have hcopq'a : q'.Coprime a :=
      Nat.Coprime.coprime_dvd_left ⟨2, by rw [hq_eq, mul_comm]⟩ hcop_qa
    -- Both `a` and `q'` are odd, so `a + q'` is even.
    have heven_sum : 2 ∣ (a + q') := by
      have ha_odd : a % 2 = 1 := by
        have hg := hcop2a.gcd_eq_one
        rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h0 | h1
        · have hd : 2 ∣ Nat.gcd 2 a := Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mod_eq_zero h0)
          rw [hg] at hd; norm_num at hd
        · exact h1
      have hq'_odd : q' % 2 = 1 := by
        have hg := hcop2q'.gcd_eq_one
        rcases (by omega : q' % 2 = 0 ∨ q' % 2 = 1) with h0 | h1
        · have hd : 2 ∣ Nat.gcd 2 q' := Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mod_eq_zero h0)
          rw [hg] at hd; norm_num at hd
        · exact h1
      exact Nat.dvd_of_mod_eq_zero (by omega)
    set u : ℕ := (a + q') / 2
    have h2u : 2 * u = a + q' := Nat.mul_div_cancel' heven_sum
    set a' : ℕ := u % q'
    have hcop_q'u : q'.Coprime u := by
      have hcop_2u : q'.Coprime (2 * u) := by
        rw [h2u]
        rwa [Nat.Coprime, Nat.gcd_add_self_right, ← Nat.Coprime]
      exact Nat.Coprime.coprime_mul_left_right hcop_2u
    have hcop_q'a' : q'.Coprime a' := by
      dsimp only [a']
      rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime] at hcop_q'u
    refine mem_image.mpr ⟨(q', a', h), ?_, ?_⟩
    · rw [mem_majorArcTriples]
      exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hq'_dvd_Q, hQ⟩, hsq'⟩,
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt u hq'_pos), hcop_q'a'⟩, hh_Icc⟩
    · unfold majorArcFreq
      dsimp only
      rw [hshift_mod]
      unfold modNat
      congr 1
      set m₀ : ℕ := (2 * K) / q
      have hqm₀ : q * m₀ = 2 * K := Nat.mul_div_cancel' (dvd_trans hq_dvd_K ⟨2, by ring⟩)
      have hq'2m₀ : q' * (2 * m₀) = 2 * K := by
        calc
          q' * (2 * m₀) = (2 * q') * m₀ := by ring
          _ = q * m₀ := by rw [← hq_eq]
          _ = 2 * K := hqm₀
      have hdiv_q' : (2 * K) / q' = 2 * m₀ :=
        Nat.div_eq_of_eq_mul_right hq'_pos hq'2m₀.symm
      have hq'm₀_K : q' * m₀ = K :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by linarith [hq'2m₀])
      have hu_div : u = q' * (u / q') + a' := (Nat.div_add_mod u q').symm
      have hnat_eq : a * m₀ + K = a' * (2 * m₀) + (u / q') * (2 * K) := by
        calc
          a * m₀ + K = a * m₀ + q' * m₀ := by rw [hq'm₀_K]
          _ = (a + q') * m₀ := by ring
          _ = (2 * u) * m₀ := by rw [← h2u]
          _ = (q' * (u / q') + a') * (2 * m₀) := by nth_rw 1 [hu_div]; ring
          _ = a' * (2 * m₀) + (u / q') * (q' * (2 * m₀)) := by ring
          _ = a' * (2 * m₀) + (u / q') * (2 * K) := by rw [hq'2m₀]
      rw [hdiv_q']
      change ((((a' * (2 * m₀) : ℕ) : ℤ) + h)) % ((2 * K : ℕ) : ℤ) =
        ((((a * m₀ : ℕ) : ℤ) + h) + (K : ℤ)) % ((2 * K : ℕ) : ℤ)
      have hz_eq : (((a * m₀ : ℕ) : ℤ) + h) + (K : ℤ) =
          (((a' * (2 * m₀) : ℕ) : ℤ) + h) + ((u / q' : ℕ) : ℤ) * ((2 * K : ℕ) : ℤ) := by
        have hcast : ((a * m₀ : ℕ) : ℤ) + (K : ℤ) =
            ((a' * (2 * m₀) : ℕ) : ℤ) + ((u / q' : ℕ) : ℤ) * ((2 * K : ℕ) : ℤ) := by
          exact_mod_cast hnat_eq
        linarith
      rw [hz_eq, Int.add_mul_emod_self_right]
  · -- Case 2: `¬ (2 ∣ q)` (`Nat.Coprime 2 q`), so `q' = 2 * q` is a squarefree divisor of `Q₀`.
    have hcop2q : (2 : ℕ).Coprime q := Nat.prime_two.coprime_iff_not_dvd.mpr h2q
    set q' : ℕ := 2 * q
    have hq'_sq : Squarefree q' := Nat.squarefree_mul_iff.mpr ⟨hcop2q, hsq2, hsq⟩
    have hq'_dvd_Q : q' ∣ Q₀ := hcop2q.mul_dvd_of_dvd_of_dvd hQ_even hq_dvd_Q
    have hq'_pos : 0 < q' := by dsimp [q']; omega
    set u : ℕ := 2 * a + q
    set a' : ℕ := u % q'
    have hcop_q'u : q'.Coprime u := by
      refine Nat.Coprime.mul_left ?_ ?_
      · -- `Coprime 2 (2 * a + q)` reduces to `Coprime 2 q`.
        have hm : (2 * a + q) % 2 = q % 2 := by omega
        have h1 : (2 : ℕ).Coprime (q % 2) := by
          rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime] at hcop2q
        rw [Nat.Coprime, Nat.gcd_rec, hm, ← Nat.gcd_rec, ← Nat.Coprime]
        exact hcop2q
      · -- `Coprime q (2 * a + q)` reduces to `Coprime q (2 * a)`.
        rw [Nat.Coprime, Nat.gcd_add_self_right, ← Nat.Coprime]
        exact hcop2q.symm.mul_right hcop_qa
    have hcop_q'a' : q'.Coprime a' := by
      dsimp only [a']
      rwa [Nat.Coprime, Nat.gcd_rec, Nat.gcd_comm, ← Nat.Coprime] at hcop_q'u
    refine mem_image.mpr ⟨(q', a', h), ?_, ?_⟩
    · rw [mem_majorArcTriples]
      exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hq'_dvd_Q, hQ⟩, hq'_sq⟩,
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt u hq'_pos), hcop_q'a'⟩, hh_Icc⟩
    · unfold majorArcFreq
      dsimp only
      rw [hshift_mod]
      unfold modNat
      congr 1
      set m₁ : ℕ := K / q
      have hqm₁ : q * m₁ = K := Nat.mul_div_cancel' hq_dvd_K
      have hdiv_q : (2 * K) / q = 2 * m₁ := by
        have h1 : q * (2 * m₁) = 2 * K := by
          calc
            q * (2 * m₁) = 2 * (q * m₁) := by ring
            _ = 2 * K := by rw [hqm₁]
        exact Nat.div_eq_of_eq_mul_right hq_pos h1.symm
      have hdiv_q' : (2 * K) / q' = m₁ := by
        have h1 : q' * m₁ = 2 * K := by
          dsimp [q']
          calc
            (2 * q) * m₁ = 2 * (q * m₁) := by ring
            _ = 2 * K := by rw [hqm₁]
        exact Nat.div_eq_of_eq_mul_right hq'_pos h1.symm
      have hu_div : u = q' * (u / q') + a' := (Nat.div_add_mod u q').symm
      have hnat_eq : a * (2 * m₁) + K = a' * m₁ + (u / q') * (2 * K) := by
        calc
          a * (2 * m₁) + K = (2 * a) * m₁ + q * m₁ := by rw [← hqm₁]; ring
          _ = u * m₁ := by dsimp [u]; ring
          _ = (q' * (u / q') + a') * m₁ := by nth_rw 1 [hu_div]
          _ = a' * m₁ + (u / q') * (2 * (q * m₁)) := by dsimp [q']; ring
          _ = a' * m₁ + (u / q') * (2 * K) := by rw [hqm₁]
      rw [hdiv_q, hdiv_q']
      have hz_eq : (((a * (2 * m₁) : ℕ) : ℤ) + h) + (K : ℤ) =
          (((a' * m₁ : ℕ) : ℤ) + h) + ((u / q' : ℕ) : ℤ) * ((2 * K : ℕ) : ℤ) := by
        have hcast : ((a * (2 * m₁) : ℕ) : ℤ) + (K : ℤ) =
            ((a' * m₁ : ℕ) : ℤ) + ((u / q' : ℕ) : ℤ) * ((2 * K : ℕ) : ℤ) := by
          exact_mod_cast hnat_eq
        linarith
      rw [hz_eq, Int.add_mul_emod_self_right]

/-- **Concrete Half-Period Invariance of `concreteMajorArcs (2 * K) Q₀ H`**:
whenever `0 < K`, `Q₀ ≠ 0`, `2 ∣ Q₀`, and `Q₀ ∣ K`, for every `r < K`,
`r ∈ concreteMajorArcs (2 * K) Q₀ H ↔ r + K ∈ concreteMajorArcs (2 * K) Q₀ H`. -/
theorem concreteMajorArcs_half_periodic {K Q₀ H : ℕ}
    (hK : 0 < K) (hQ : Q₀ ≠ 0) (hQ_even : 2 ∣ Q₀) (hQK : Q₀ ∣ K) :
    ∀ r < K,
      (r ∈ concreteMajorArcs (2 * K) Q₀ H ↔ r + K ∈ concreteMajorArcs (2 * K) Q₀ H) := by
  intro r hrK
  constructor
  · intro hmem
    have hshift := concreteMajorArcs_add_half_mod_mem hK hQ hQ_even hQK r hmem
    have hmod : (r + K) % (2 * K) = r + K := Nat.mod_eq_of_lt (by omega)
    rwa [hmod] at hshift
  · intro hmem
    have hshift := concreteMajorArcs_add_half_mod_mem hK hQ hQ_even hQK (r + K) hmem
    have hmod : (r + K + K) % (2 * K) = r := by
      have heq : r + K + K = r + 2 * K * 1 := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rwa [hmod] at hshift

/-- **Unified Real-AP + $5/4$ Singular-Series + Half-Spectrum Signed-Phase Goldbach Criterion**:
when `M = 2 * K`, `Q₀ ≠ 0`, `2 ∣ Q₀`, `Q₀ ∣ K`, `1 ≤ H`, `Q₀ * (2 * H + 1) ≤ 2 * K`, and every
squarefree `q ∣ Q₀` satisfies the real Siegel–Walfisz AP prime-counting bound
`|oddPrimeCountAP t q b - t / φ(q)| ≤ E_AP` (`0 ≤ E_AP`) across `1 ≤ t ≤ X - 1`, any even target
`2 * m ∈ Icc 1 X` (`m ≥ 3`, `K / H ≤ 2 * m - 1`) whose half-spectrum signed minor-arc phase excess
satisfies
`(1 / K) ∑_{r ∈ range K \ concreteMajorArcs (2*K) Q₀ H} (S_{2K}(m, r)^2 - C_{2K}(m, r)^2) +
  (|majorArcTriples Q₀ H| / (2 K)) * ε * (ε + 2 X) +
  2 * oddProperPrimePowSum (2 * m) * log(2 * m - 9) < (5 / 4) * ((2 * m - 1) - K / H)`
with `ε = Q₀.primeFactors.card * log(X - 1) + Q₀ * E_AP * (1 + 2π H (X - 1) / (2 K))` admits a
binary Goldbach prime partition. -/
theorem goldbachPartition_of_primeCountAP_and_halfSpectrumPhase {K X Q₀ H m : ℕ}
    (hX : 2 ≤ X) (hXK : X ≤ K) (hQ : Q₀ ≠ 0) (hQ_even : 2 ∣ Q₀) (hQK : Q₀ ∣ K)
    (hH : 1 ≤ H) (hsep : Q₀ * (2 * H + 1) ≤ 2 * K)
    (hm3 : 3 ≤ m) (hmI : 2 * m ∈ Icc 1 X)
    (harch_nn : ((2 * K : ℕ) : ℝ) / (2 * (H : ℝ)) ≤ ((2 * m - 1 : ℕ) : ℝ))
    {E_AP : ℝ} (hE : 0 ≤ E_AP)
    (hSW : ∀ q ∈ Q₀.divisors.filter Squarefree, ∀ b ∈ (range q).filter q.Coprime,
      ∀ t ∈ Icc 1 (X - 1), |oddPrimeCountAP t q b - (t : ℝ) / (q.totient : ℝ)| ≤ E_AP)
    (hphase :
      let ε : ℝ := (Q₀.primeFactors.card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
        (Q₀ : ℝ) * E_AP *
          (1 + 2 * Real.pi * (H : ℝ) * ((X - 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ))
      (1 / (K : ℝ)) *
          (∑ r ∈ range K \ concreteMajorArcs (2 * K) Q₀ H,
            (ambientMidpointSin (2 * K) X oddVonMangoldt m r ^ 2 -
              ambientMidpointCos (2 * K) X oddVonMangoldt m r ^ 2)) +
        ((majorArcTriples Q₀ H).card : ℝ) / ((2 * K : ℕ) : ℝ) * (ε * (ε + 2 * (X : ℝ))) +
        2 * oddProperPrimePowSum (2 * m) * Real.log ((2 * m - 9 : ℕ) : ℝ) <
      (5 / 4 : ℝ) * (((2 * m - 1 : ℕ) : ℝ) - ((2 * K : ℕ) : ℝ) / (2 * (H : ℝ)))) :
    GoldbachPartition (2 * m) := by
  have hK_pos : 0 < K := by omega
  have h2K_pos : 0 < 2 * K := by omega
  set ε : ℝ := (Q₀.primeFactors.card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) +
    (Q₀ : ℝ) * E_AP * (1 + 2 * Real.pi * (H : ℝ) * ((X - 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ))
  have hlog_nn : 0 ≤ Real.log ((X - 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X - 1))
  have hε_nn : 0 ≤ ε := by dsimp [ε]; positivity
  have herr : ∀ t ∈ majorArcTriples Q₀ H,
      ‖oddMajorArcPointError (2 * K) X t.1 t.2.1 t.2.2‖ ≤ ε := by
    intro ⟨q, a, h⟩ ht
    rcases mem_majorArcTriples.mp ht with ⟨hq_filt, ha_filt, hh_Icc⟩
    dsimp only at hq_filt ha_filt hh_Icc ⊢
    have hq_dvd_Q : q ∣ Q₀ := (Nat.mem_divisors.mp (mem_filter.mp hq_filt).1).1
    have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hq_dvd_Q (Nat.pos_of_ne_zero hQ)
    have hq_dvd_2K : q ∣ 2 * K := dvd_trans hq_dvd_Q (dvd_trans hQK ⟨2, by ring⟩)
    have hcop_qa : q.Coprime a := (mem_filter.mp ha_filt).2
    have hpt_err := norm_oddMajorArcPointError_le_primeCountAP
      h2K_pos hq_pos hq_dvd_2K hcop_qa h hE (hSW q hq_filt)
    -- Bound `ω(q) ≤ ω(Q₀)`, `φ(q) ≤ Q₀`, and `|h| ≤ H`.
    have hpf_sub : q.primeFactors ⊆ Q₀.primeFactors :=
      Nat.primeFactors_mono hq_dvd_Q hQ
    have hpf_le : (q.primeFactors.card : ℝ) ≤ (Q₀.primeFactors.card : ℝ) := by
      exact_mod_cast card_le_card hpf_sub
    have htot_le : (q.totient : ℝ) ≤ (Q₀ : ℝ) := by
      have h1 : q.totient ≤ q := Nat.totient_le q
      have h2 : q ≤ Q₀ := Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) hq_dvd_Q
      exact_mod_cast (h1.trans h2)
    have habs_h : ((|h| : ℤ) : ℝ) ≤ (H : ℝ) := by
      rcases mem_Icc.mp hh_Icc with ⟨h1, h2⟩
      have habsZ : |h| ≤ (H : ℤ) := abs_le.mpr ⟨h1, h2⟩
      exact_mod_cast habsZ
    have hfac_le :
        1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ) ≤
          1 + 2 * Real.pi * (H : ℝ) * ((X - 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ) := by
      have h2KR_pos : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := by exact_mod_cast h2K_pos
      have hnum_le : 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) ≤
          2 * Real.pi * (H : ℝ) * ((X - 1 : ℕ) : ℝ) := by
        have hpi_nn : 0 ≤ 2 * Real.pi := by positivity
        have hX1_nn : 0 ≤ ((X - 1 : ℕ) : ℝ) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs_h hpi_nn) hX1_nn
      linarith [div_le_div_of_nonneg_right hnum_le h2KR_pos.le]
    have hfac_nn : 0 ≤ 1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((|h| : ℤ) : ℝ) := by exact_mod_cast (abs_nonneg h)
      positivity
    have hterm1 : (q.primeFactors.card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) ≤
        (Q₀.primeFactors.card : ℝ) * Real.log ((X - 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hpf_le hlog_nn
    have hterm2 :
        (q.totient : ℝ) * E_AP *
            (1 + 2 * Real.pi * ((|h| : ℤ) : ℝ) * ((X - 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)) ≤
          (Q₀ : ℝ) * E_AP *
            (1 + 2 * Real.pi * (H : ℝ) * ((X - 1 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ)) := by
      have hm1 : (q.totient : ℝ) * E_AP ≤ (Q₀ : ℝ) * E_AP :=
        mul_le_mul_of_nonneg_right htot_le hE
      exact mul_le_mul hm1 hfac_le hfac_nn (by positivity)
    dsimp [ε]
    linarith
  have hfold := signedMinorArcExcess_oddVonMangoldt_eq_half_spectrum
    hK_pos X m (concreteMajorArcs_half_periodic (H := H) hK_pos hQ hQ_even hQK)
  refine goldbachPartition_of_concreteMajorArcs_signedPhase
    (M := 2 * K) (by omega : 1 ≤ X) (by omega : 2 * X ≤ 2 * K) hQ hQ_even
    (dvd_trans hQK ⟨2, by ring⟩) hH hsep hm3 hmI harch_nn hε_nn herr ?_
  rw [hfold]
  exact hphase

end TruthMines.GoldbachConjecture
