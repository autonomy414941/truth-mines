module

public import TruthMines.TwinPrimeParityBarrier.ActualVaughanOneSidedAssembly

/-!
# Un-Normalized Vaughan $L^2$ Divisor Moment, Fourth-Moment Bilinear Dispersion, and Elimination of the Subexponential Wigert Obstruction

In `ActualVaughanOneSidedAssembly.lean`, normalizing `vaughanAlpha V₀ u` by its $L^\infty$ box
supremum `vaughanAlphaBoxCap U₁ U₂ = max 1 (sup_{u ∈ (U₁, U₂]} τ(u))` suffices to discharge the
power-saving Type-II diagonal, because $\sup_{u \le N} \tau(u) = \exp\bigl((\ln 2 + o(1))
\frac{\ln N}{\ln \ln N}\bigr) = N^{o(1)}$. However, in the **off-diagonal** error budget, pulling
out the $L^\infty$ supremum $\sup_u \tau(u)$ silently introduces a **subexponential Wigert factor**
$\exp(c \log N / \log \log N) \gg (\log N)^A$, which cannot be cancelled by polylogarithmic
$(\log N)^{-A}$ progression saving.

This module removes that subexponential $L^\infty$ obstruction completely by operating directly on
the **raw un-normalized** Vaughan Type-II weights `vaughanAlpha V₀` and `vaughanBeta U₀` in $L^2$:

1. **Unconditional Ramanujan-Order Second Moment of $\tau(u)$ (`divisors_card_mul_le`,
   `sum_Icc_divisors_card_le`, `sum_Icc_divisors_card_div_self_le`,
   `sum_Icc_divisors_card_sq_le`, `sum_unitResiduesMod_vaughanAlpha_sq_le`)**:
   Proves divisor submultiplicativity $\tau(d q) \le \tau(d)\,\tau(q)$ for all $d, q \in \mathbb{N}$
   and derives the explicit elementary Ramanujan-order bound
   $$\sum_{u = 1}^{X} \tau(u)^2 \le X\,(1 + \log X)^3$$
   for all $X \ge 1$, bounding $\sum_{a \in (\mathbb{Z}/e\mathbb{Z})^\times} \sum_{u \in U_{e,a}}
   |\mathrm{vaughanAlpha}(V_0, u)|^2 \le U_2 (1 + \log U_2)^3$ simultaneously across all coprime
   residue fibers with purely polylogarithmic $(\log N)^3$ overhead.
2. **Un-Normalized $L^2$ Fourth-Moment Bilinear Dispersion (`fourthMomentProgressionOffDiag`,
   `abs_bilinearShiftedLiouville_le_l2_diag_add_fourthMoment`)**:
   Applies double Cauchy–Schwarz directly to arbitrary real weights $\alpha, \beta : \mathbb{N} \to \mathbb{R}$
   (requiring **no** $|\alpha(u)| \le 1$ or $|\beta(v)| \le 1$ normalization):
   $$\bigl|\mathrm{bilinearCorrelation}(U, V, \alpha, \beta, \lambda(\cdot + 2))\bigr|
     \le \sqrt{A_2(U)\,B_2(V)\,|V|} + \sqrt{A_2(U)\,B_2(V)} \cdot \bigl(Q_2(U, V)\bigr)^{1/4}.$$
3. **Unconditional Double-Saving Un-Normalized Multi-Box Diagonal & Polylogarithmic Off-Diagonal
   (`sum_shortModulusFiberSet_unnormalizedVaughan_le`,
   `unnormalizedVaughan_diagonal_eventually_lt_twinSieveScale`,
   `twinPrimeConjecture_of_oneSided_unnormalizedVaughan_polylogFourthMoment`)**:
   Discharges the un-normalized multi-box Type-II diagonal unconditionally with power saving
   $N^{-(\theta_U - \theta_E)/2}$ (twice the exponent of the $L^\infty$-normalized bound and with
   zero `θ_norm` hypothesis), and proves that **purely polylogarithmic** fourth-moment progression
   saving $\eta_4(N) \ll (\log N)^{-(4A + 19)}$ suffices on the off-diagonal Type-II fibers.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ArithmeticFunction

/-! ### Part 1: Unconditional Ramanujan-Order Second Moment of the Divisor Function -/

/-- **Universal Submultiplicativity of the Divisor-Count Function**:
For all `d, q : ℕ`, `(d * q).divisors.card ≤ d.divisors.card * q.divisors.card`, established via
the explicit injective gcd-splitting map `c ↦ (gcd c d, c / gcd c d)`. -/
theorem divisors_card_mul_le (d q : ℕ) :
    (d * q).divisors.card ≤ d.divisors.card * q.divisors.card := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  have hdq0 : d * q ≠ 0 := mul_ne_zero hd0 hq0
  let φ : ℕ → ℕ × ℕ := fun c => (Nat.gcd c d, c / Nat.gcd c d)
  have hmaps : Set.MapsTo φ ((d * q).divisors : Set ℕ)
      ((d.divisors ×ˢ q.divisors : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro c hc
    rcases Nat.mem_divisors.mp hc with ⟨hcdq, hc0⟩
    let g : ℕ := Nat.gcd c d
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right c (Nat.pos_of_ne_zero hd0)
    have hg0 : g ≠ 0 := ne_of_gt hg_pos
    have hgd : g ∣ d := Nat.gcd_dvd_right c d
    have hgc : g ∣ c := Nat.gcd_dvd_left c d
    have hc_eq : g * (c / g) = c := Nat.mul_div_cancel' hgc
    have hd_eq : g * (d / g) = d := Nat.mul_div_cancel' hgd
    have hdvd_mul : g * (c / g) ∣ g * ((d / g) * q) := by
      rw [hc_eq, ← mul_assoc, hd_eq]
      exact hcdq
    have hdvd_reduced : (c / g) ∣ (d / g) * q :=
      Nat.dvd_of_mul_dvd_mul_left hg_pos hdvd_mul
    have hcop : Nat.Coprime (c / g) (d / g) :=
      Nat.coprime_div_gcd_div_gcd hg_pos
    have hcg_dvd_q : (c / g) ∣ q := hcop.dvd_of_dvd_mul_left hdvd_reduced
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hgd, hd0⟩, Nat.mem_divisors.mpr ⟨hcg_dvd_q, hq0⟩⟩)
  have hinj : Set.InjOn φ ((d * q).divisors : Set ℕ) := by
    intro c₁ hc₁ c₂ hc₂ heq
    dsimp [φ] at heq
    rcases Prod.mk.inj heq with ⟨hg_eq, hq_eq⟩
    have h1 : Nat.gcd c₁ d * (c₁ / Nat.gcd c₁ d) = c₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left c₁ d)
    have h2 : Nat.gcd c₂ d * (c₂ / Nat.gcd c₂ d) = c₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left c₂ d)
    calc
      c₁ = Nat.gcd c₁ d * (c₁ / Nat.gcd c₁ d) := h1.symm
      _ = Nat.gcd c₂ d * (c₂ / Nat.gcd c₂ d) := by rw [hq_eq, hg_eq]
      _ = c₂ := h2
  calc
    (d * q).divisors.card ≤ (d.divisors ×ˢ q.divisors).card :=
      Finset.card_le_card_of_injOn φ hmaps hinj
    _ = d.divisors.card * q.divisors.card := Finset.card_product _ _

/-- Exact cardinality of multiples of `d ≥ 1` in `[1, X]`: `#({u ∈ Icc 1 X | d ∣ u}) = X / d`. -/
lemma card_Icc_filter_dvd_eq_div (X : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Icc 1 X).filter (fun u => d ∣ u)).card = X / d := by
  have himg : ((Finset.Icc 1 X).filter (fun u => d ∣ u)) =
      (Finset.Icc 1 (X / d)).image (fun q => d * q) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hu1, huX⟩, ⟨q, rfl⟩⟩
      have hq1 : 1 ≤ q := by
        by_contra hnot
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hu1; omega
      have hq_hi : q ≤ X / d := Nat.le_div_iff_mul_le hd |>.mpr (by rw [mul_comm]; exact huX)
      exact ⟨q, ⟨hq1, hq_hi⟩, rfl⟩
    · rintro ⟨q, ⟨hq1, hq_hi⟩, rfl⟩
      have hdq_le : d * q ≤ X := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd).mp hq_hi
      exact ⟨⟨Nat.mul_le_mul hd hq1, hdq_le⟩, ⟨q, rfl⟩⟩
  rw [himg, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
    Nat.card_Icc]
  simp

/-- Elementary first-moment divisor bound: `∑_{u=1}^X τ(u) ≤ X * (1 + log X)` for `X ≥ 1`. -/
theorem sum_Icc_divisors_card_le {X : ℕ} (hX : 1 ≤ X) :
    (∑ u ∈ Finset.Icc 1 X, (u.divisors.card : ℝ)) ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) := by
  have hrew : ∀ u ∈ Finset.Icc 1 X,
      (u.divisors.card : ℝ) =
        ∑ d ∈ Finset.Icc 1 X, (if d ∣ u then (1 : ℝ) else 0) := by
    intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hu1, huX⟩
    have hset : u.divisors = (Finset.Icc 1 X).filter (fun d => d ∣ u) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdu, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdu hu1, (Nat.le_of_dvd hu1 hdu).trans huX⟩, hdu⟩
      · rintro ⟨_, hdu⟩
        exact ⟨hdu, by omega⟩
    rw [← Finset.sum_filter, ← hset]
    simp
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  calc
    (∑ d ∈ Finset.Icc 1 X, ∑ u ∈ Finset.Icc 1 X, (if d ∣ u then (1 : ℝ) else 0))
        = ∑ d ∈ Finset.Icc 1 X, (((Finset.Icc 1 X).filter (fun u => d ∣ u)).card : ℝ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.sum_filter]; simp
    _ = ∑ d ∈ Finset.Icc 1 X, (((X / d : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [card_Icc_filter_dvd_eq_div X (Finset.mem_Icc.mp hd).1]
    _ ≤ ∑ d ∈ Finset.Icc 1 X, (X : ℝ) * (1 / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
          have hmul : (((X / d : ℕ) : ℝ)) * (d : ℝ) ≤ (X : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self X d
          rw [mul_one_div, le_div_iff₀ hd_pos]
          exact hmul
    _ = (X : ℝ) * ∑ d ∈ Finset.Icc 1 X, (1 / (d : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonicSum_Icc_le_one_add_log hX) (Nat.cast_nonneg X)

/-- Elementary harmonic divisor bound: `∑_{d=1}^X τ(d) / d ≤ (1 + log X)^2` for `X ≥ 1`. -/
theorem sum_Icc_divisors_card_div_self_le {X : ℕ} (hX : 1 ≤ X) :
    (∑ d ∈ Finset.Icc 1 X, (d.divisors.card : ℝ) / (d : ℝ)) ≤
      (1 + Real.log (X : ℝ)) ^ 2 := by
  have hrew : ∀ d ∈ Finset.Icc 1 X,
      (d.divisors.card : ℝ) / (d : ℝ) =
        ∑ a ∈ Finset.Icc 1 X, (if a ∣ d then (1 : ℝ) / (d : ℝ) else 0) := by
    intro d hd
    rcases Finset.mem_Icc.mp hd with ⟨hd1, hdX⟩
    have hset : d.divisors = (Finset.Icc 1 X).filter (fun a => a ∣ d) := by
      ext a
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨had, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos had hd1, (Nat.le_of_dvd hd1 had).trans hdX⟩, had⟩
      · rintro ⟨_, had⟩
        exact ⟨had, by omega⟩
    rw [← Finset.sum_filter, ← hset]
    simp [div_eq_mul_inv]
  rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
  have hinner : ∀ a ∈ Finset.Icc 1 X,
      (∑ d ∈ Finset.Icc 1 X, (if a ∣ d then (1 : ℝ) / (d : ℝ) else 0)) ≤
        (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 X, (1 / (b : ℝ)) := by
    intro a ha
    rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
    have himg : ((Finset.Icc 1 X).filter (fun d => a ∣ d)) =
        (Finset.Icc 1 (X / a)).image (fun b => a * b) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hd1, hdX⟩, ⟨b, rfl⟩⟩
        have hb1 : 1 ≤ b := by
          by_contra hnot; have hb0 : b = 0 := by omega
          rw [hb0, mul_zero] at hd1; omega
        exact ⟨b, ⟨hb1, (Nat.le_div_iff_mul_le ha1).mpr (by rw [mul_comm]; exact hdX)⟩, rfl⟩
      · rintro ⟨b, ⟨hb1, hb_hi⟩, rfl⟩
        exact ⟨⟨Nat.mul_le_mul ha1 hb1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha1).mp hb_hi⟩,
          ⟨b, rfl⟩⟩
    rw [← Finset.sum_filter, himg,
      Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ (by omega : a ≠ 0) hxy)]
    have hsub : Finset.Icc 1 (X / a) ⊆ Finset.Icc 1 X :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self X a)
    calc
      (∑ b ∈ Finset.Icc 1 (X / a), (1 : ℝ) / ((a * b : ℕ) : ℝ))
          = ∑ b ∈ Finset.Icc 1 (X / a), (1 / (a : ℝ)) * (1 / (b : ℝ)) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            push_cast; ring
      _ = (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 (X / a), (1 / (b : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 X, (1 / (b : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
              (by positivity)
  calc
    (∑ a ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X, (if a ∣ d then (1 : ℝ) / (d : ℝ) else 0))
        ≤ ∑ a ∈ Finset.Icc 1 X, (1 / (a : ℝ)) * ∑ b ∈ Finset.Icc 1 X, (1 / (b : ℝ)) :=
          Finset.sum_le_sum hinner
    _ = (∑ a ∈ Finset.Icc 1 X, (1 / (a : ℝ))) ^ 2 := by
          rw [← Finset.sum_mul, sq]
    _ ≤ (1 + Real.log (X : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
            (harmonicSum_Icc_le_one_add_log hX) 2

/-- **Unconditional Ramanujan-Order Second Moment of the Divisor Function**:
For every `X ≥ 1`, `∑_{u=1}^X τ(u)^2 ≤ X * (1 + log X)^3`. -/
theorem sum_Icc_divisors_card_sq_le {X : ℕ} (hX : 1 ≤ X) :
    (∑ u ∈ Finset.Icc 1 X, (u.divisors.card : ℝ) ^ 2) ≤
      (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := by
  have hpt : ∀ u ∈ Finset.Icc 1 X,
      (u.divisors.card : ℝ) ^ 2 ≤
        ∑ d ∈ Finset.Icc 1 X,
          (if d ∣ u then (d.divisors.card : ℝ) * ((u / d).divisors.card : ℝ) else 0) := by
    intro u hu
    rcases Finset.mem_Icc.mp hu with ⟨hu1, huX⟩
    have hset : u.divisors = (Finset.Icc 1 X).filter (fun d => d ∣ u) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdu, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdu hu1, (Nat.le_of_dvd hu1 hdu).trans huX⟩, hdu⟩
      · rintro ⟨_, hdu⟩
        exact ⟨hdu, by omega⟩
    rw [← Finset.sum_filter, ← hset]
    calc
      (u.divisors.card : ℝ) ^ 2 = ∑ _d ∈ u.divisors, (u.divisors.card : ℝ) := by
        simp [sq]
      _ ≤ ∑ d ∈ u.divisors, (d.divisors.card : ℝ) * ((u / d).divisors.card : ℝ) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdu : d ∣ u := Nat.dvd_of_mem_divisors hd
        have hmul : d * (u / d) = u := Nat.mul_div_cancel' hdu
        have hsub := divisors_card_mul_le d (u / d)
        rw [hmul] at hsub
        exact_mod_cast hsub
  calc
    (∑ u ∈ Finset.Icc 1 X, (u.divisors.card : ℝ) ^ 2)
        ≤ ∑ u ∈ Finset.Icc 1 X, ∑ d ∈ Finset.Icc 1 X,
            (if d ∣ u then (d.divisors.card : ℝ) * ((u / d).divisors.card : ℝ) else 0) :=
          Finset.sum_le_sum hpt
    _ = ∑ d ∈ Finset.Icc 1 X, ∑ u ∈ Finset.Icc 1 X,
          (if d ∣ u then (d.divisors.card : ℝ) * ((u / d).divisors.card : ℝ) else 0) :=
          Finset.sum_comm
    _ ≤ ∑ d ∈ Finset.Icc 1 X,
          (d.divisors.card : ℝ) * (((X : ℝ) / (d : ℝ)) * (1 + Real.log (X : ℝ))) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rcases Finset.mem_Icc.mp hd with ⟨hd1, hdX⟩
          have himg : ((Finset.Icc 1 X).filter (fun u => d ∣ u)) =
              (Finset.Icc 1 (X / d)).image (fun q => d * q) := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
            constructor
            · rintro ⟨⟨hu1, huX⟩, ⟨q, rfl⟩⟩
              have hq1 : 1 ≤ q := by
                by_contra hnot; have hq0 : q = 0 := by omega
                rw [hq0, mul_zero] at hu1; omega
              exact ⟨q, ⟨hq1, (Nat.le_div_iff_mul_le hd1).mpr (by rw [mul_comm]; exact huX)⟩, rfl⟩
            · rintro ⟨q, ⟨hq1, hq_hi⟩, rfl⟩
              exact ⟨⟨Nat.mul_le_mul hd1 hq1,
                by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd1).mp hq_hi⟩, ⟨q, rfl⟩⟩
          rw [← Finset.sum_filter, himg,
            Finset.sum_image (fun x _ y _ hxy => mul_left_cancel₀ (by omega : d ≠ 0) hxy)]
          have hrew_q :
              (∑ q ∈ Finset.Icc 1 (X / d),
                (d.divisors.card : ℝ) * (((d * q) / d).divisors.card : ℝ)) =
                (d.divisors.card : ℝ) * ∑ q ∈ Finset.Icc 1 (X / d), (q.divisors.card : ℝ) := by
            rw [← Finset.mul_sum]
            refine congrArg ((d.divisors.card : ℝ) * ·) (Finset.sum_congr rfl fun q _ => ?_)
            rw [Nat.mul_div_right q hd1]
          rw [hrew_q]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hXd1 : 1 ≤ X / d := Nat.div_pos hdX hd1
          have hXd_le : (((X / d : ℕ) : ℝ)) ≤ (X : ℝ) / (d : ℝ) := by
            have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
            rw [le_div_iff₀ hd_pos]
            exact_mod_cast Nat.div_mul_le_self X d
          have hlog_le : Real.log (((X / d : ℕ) : ℝ)) ≤ Real.log (X : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hXd1) (Nat.cast_le.mpr (Nat.div_le_self X d))
          have h1log_nn : 0 ≤ 1 + Real.log (((X / d : ℕ) : ℝ)) := by
            have := Real.log_nonneg (by exact_mod_cast hXd1 : (1 : ℝ) ≤ ((X / d : ℕ) : ℝ))
            linarith
          calc
            (∑ q ∈ Finset.Icc 1 (X / d), (q.divisors.card : ℝ))
                ≤ (((X / d : ℕ) : ℝ)) * (1 + Real.log (((X / d : ℕ) : ℝ))) :=
                  sum_Icc_divisors_card_le hXd1
            _ ≤ ((X : ℝ) / (d : ℝ)) * (1 + Real.log (X : ℝ)) :=
                  mul_le_mul hXd_le (by linarith) h1log_nn
                    (div_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg d))
    _ = (X : ℝ) * (1 + Real.log (X : ℝ)) *
          ∑ d ∈ Finset.Icc 1 X, ((d.divisors.card : ℝ) / (d : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => ?_
          ring
    _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) ^ 2 := by
          have h1log_nn : 0 ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) :=
            mul_nonneg (Nat.cast_nonneg X)
              (by have := Real.log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ (X : ℝ)); linarith)
          exact mul_le_mul_of_nonneg_left (sum_Icc_divisors_card_div_self_le hX) h1log_nn
    _ = (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := by ring

/-- **Simultaneous Coprime-Fiber $L^2$ Bound for Un-Normalized `vaughanAlpha`**:
Across all `a ∈ unitResiduesMod e`, the disjoint residue fibers of `(U₁, U₂]` satisfy
`∑_a ∑_{u ∈ U_{e, a}} (vaughanAlpha V₀ u)^2 ≤ U₂ * (1 + log U₂)^3` unconditionally. -/
theorem sum_unitResiduesMod_vaughanAlpha_sq_le
    (V₀ U₁ U₂ e : ℕ) (hU₂ : 1 ≤ U₂) :
    (∑ a ∈ unitResiduesMod e,
      ∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2) ≤
      (U₂ : ℝ) * (1 + Real.log (U₂ : ℝ)) ^ 3 := by
  have hdisj :
      Set.PairwiseDisjoint (unitResiduesMod e : Set ℕ)
        (fun a => residueFiber (Finset.Ioc U₁ U₂) e a) := by
    intro a₁ _ a₂ _ hne
    change Disjoint (residueFiber (Finset.Ioc U₁ U₂) e a₁)
      (residueFiber (Finset.Ioc U₁ U₂) e a₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
  rw [← Finset.sum_biUnion hdisj]
  have hsub : (unitResiduesMod e).biUnion (fun a => residueFiber (Finset.Ioc U₁ U₂) e a) ⊆
      Finset.Icc 1 U₂ := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨a, _, hua⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hua).1 with ⟨hlo, hhi⟩
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  calc
    (∑ u ∈ (unitResiduesMod e).biUnion (fun a => residueFiber (Finset.Ioc U₁ U₂) e a),
        (vaughanAlpha V₀ u) ^ 2)
        ≤ ∑ u ∈ Finset.Icc 1 U₂, (vaughanAlpha V₀ u) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ ≤ ∑ u ∈ Finset.Icc 1 U₂, (u.divisors.card : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun u _ => ?_
          have habs := abs_vaughanAlpha_le_divisors_card V₀ u
          have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs] at hsq
    _ ≤ (U₂ : ℝ) * (1 + Real.log (U₂ : ℝ)) ^ 3 := sum_Icc_divisors_card_sq_le hU₂

/-! ### Part 2: Un-Normalized $L^2$ Fourth-Moment Bilinear Liouville Dispersion -/

/-- Fourth-moment (mean-square) off-diagonal linearized progression correlation on `(U, V)`:
`2 * ∑_{u₁ ∈ U} ∑_{u₂ ∈ U, u₂ < u₁} (∑_{m ∈ linearizedProgression u₁ u₂ 2 V} λ(m) λ(m + 2(u₁ - u₂)))^2`. -/
noncomputable def fourthMomentProgressionOffDiag (U V : Finset ℕ) : ℝ :=
  2 * ∑ u₁ ∈ U, ∑ u₂ ∈ U.filter (fun u₂ => u₂ < u₁),
    (∑ m ∈ linearizedProgression u₁ u₂ 2 V,
      (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * (u₁ - u₂)) : ℝ)) ^ 2

lemma fourthMomentProgressionOffDiag_nonneg (U V : Finset ℕ) :
    0 ≤ fourthMomentProgressionOffDiag U V := by
  unfold fourthMomentProgressionOffDiag
  exact mul_nonneg zero_le_two
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Un-Normalized $L^2$ Fourth-Moment Bilinear Liouville Dispersion**:
For **arbitrary** real weights `α, β : ℕ → ℝ` (requiring **no** `|α u| ≤ 1` or `|β v| ≤ 1` cap)
and positive support `∀ u ∈ U, 1 ≤ u`,
`|bilinearCorrelation U V α β (λ(· + 2))| ≤ √(A₂ * B₂ * |V|) + √(A₂ * B₂) * (fourthMomentProgressionOffDiag U V)^{1/4}`,
where `A₂ = ∑_{u ∈ U} α(u)^2` and `B₂ = ∑_{v ∈ V} β(v)^2`. -/
theorem abs_bilinearShiftedLiouville_le_l2_diag_add_fourthMoment
    (U V : Finset ℕ) (α β : ℕ → ℝ)
    (hu_pos : ∀ u ∈ U, 1 ≤ u) :
    |bilinearCorrelation U V α β (fun n => (liouvilleSign (n + 2) : ℝ))| ≤
      Real.sqrt ((∑ u ∈ U, α u ^ 2) * (∑ v ∈ V, β v ^ 2) * (V.card : ℝ)) +
        Real.sqrt ((∑ u ∈ U, α u ^ 2) * (∑ v ∈ V, β v ^ 2)) *
          Real.sqrt (Real.sqrt (fourthMomentProgressionOffDiag U V)) := by
  let A₂ : ℝ := ∑ u ∈ U, α u ^ 2
  let B₂ : ℝ := ∑ v ∈ V, β v ^ 2
  have hA₂_nn : 0 ≤ A₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB₂_nn : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_raw := bilinearCorrelation_sq_le_diagonal_add_offDiagonal U V α β
    (fun n => (liouvilleSign (n + 2) : ℝ))
  have hdiag_eq :
      (∑ u ∈ U, α u ^ 2 * ∑ v ∈ V, (liouvilleSign (u * v + 2) : ℝ) ^ 2) =
        A₂ * (V.card : ℝ) := by
    have hinner : ∀ u ∈ U,
        α u ^ 2 * (∑ v ∈ V, (liouvilleSign (u * v + 2) : ℝ) ^ 2) =
          α u ^ 2 * (V.card : ℝ) := by
      intro u _
      simp [liouvilleSign_cast_sq]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  let C : ℕ → ℕ → ℝ := fun u₁ u₂ =>
    ∑ v ∈ V, (liouvilleSign (u₁ * v + 2) : ℝ) * (liouvilleSign (u₂ * v + 2) : ℝ)
  have hoff_cs :
      (∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, α u₁ * α u₂ * C u₁ u₂) ≤
        A₂ * Real.sqrt (∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2) := by
    have hinner : ∀ u₁ ∈ U,
        (∑ u₂ ∈ U.erase u₁, α u₁ * α u₂ * C u₁ u₂) ≤
          |α u₁| * Real.sqrt A₂ * Real.sqrt (∑ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2) := by
      intro u₁ _
      calc
        (∑ u₂ ∈ U.erase u₁, α u₁ * α u₂ * C u₁ u₂)
            ≤ |∑ u₂ ∈ U.erase u₁, α u₁ * α u₂ * C u₁ u₂| := le_abs_self _
        _ ≤ ∑ u₂ ∈ U.erase u₁, |α u₁ * α u₂ * C u₁ u₂| := Finset.abs_sum_le_sum_abs _ _
        _ = |α u₁| * ∑ u₂ ∈ U.erase u₁, |α u₂| * |C u₁ u₂| := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u₂ _ => ?_
              rw [abs_mul, abs_mul, mul_assoc]
        _ ≤ |α u₁| * (Real.sqrt (∑ u₂ ∈ U.erase u₁, |α u₂| ^ 2) *
              Real.sqrt (∑ u₂ ∈ U.erase u₁, |C u₁ u₂| ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact Real.sum_mul_le_sqrt_mul_sqrt (U.erase u₁) (fun u₂ => |α u₂|)
                (fun u₂ => |C u₁ u₂|)
        _ ≤ |α u₁| * (Real.sqrt A₂ * Real.sqrt (∑ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              simp only [sq_abs]
              refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u₁ U)
                fun _ _ _ => sq_nonneg _
        _ = |α u₁| * Real.sqrt A₂ * Real.sqrt (∑ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2) := by ring
    calc
      (∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, α u₁ * α u₂ * C u₁ u₂)
          ≤ ∑ u₁ ∈ U, |α u₁| * Real.sqrt A₂ *
              Real.sqrt (∑ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2) := Finset.sum_le_sum hinner
      _ = Real.sqrt A₂ * ∑ u₁ ∈ U, |α u₁| *
            Real.sqrt (∑ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u₁ _ => by ring
      _ ≤ Real.sqrt A₂ * (Real.sqrt (∑ u₁ ∈ U, |α u₁| ^ 2) *
            Real.sqrt (∑ u₁ ∈ U, (Real.sqrt (∑ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2)) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            exact Real.sum_mul_le_sqrt_mul_sqrt U (fun u₁ => |α u₁|)
              (fun u₁ => Real.sqrt (∑ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2))
      _ = A₂ * Real.sqrt (∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2) := by
            simp only [sq_abs]
            have hinner_sq :
                (∑ u₁ ∈ U, (Real.sqrt (∑ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2)) ^ 2) =
                  ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2 := by
              refine Finset.sum_congr rfl fun u₁ _ =>
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            rw [hinner_sq, ← mul_assoc, Real.mul_self_sqrt hA₂_nn]
  have hC_sum_eq :
      (∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2) =
        fourthMomentProgressionOffDiag U V := by
    let pairSq : ℕ → ℕ → ℝ := fun u₁ u₂ =>
      (∑ m ∈ linearizedProgression (max u₁ u₂) (min u₁ u₂) 2 V,
        (liouvilleSign m : ℝ) *
          (liouvilleSign (m + 2 * (max u₁ u₂ - min u₁ u₂)) : ℝ)) ^ 2
    have hpt_eq : ∀ u₁ ∈ U, ∀ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2 = pairSq u₁ u₂ := by
      intro u₁ hu₁ u₂ hu₂
      have hne : u₂ ≠ u₁ := (Finset.mem_erase.mp hu₂).1
      have hu₂_mem : u₂ ∈ U := (Finset.mem_erase.mp hu₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · dsimp [C, pairSq]
        rw [max_eq_left hlt.le, min_eq_right hlt.le,
          sum_offDiag_affine_liouville_eq_progression_shift (hu_pos u₂ hu₂_mem) hlt.le
            (by norm_num) V,
          mul_pow, mul_pow, liouvilleSign_cast_sq, liouvilleSign_cast_sq, one_mul, one_mul]
      · dsimp [C, pairSq]
        have hcomm :
            (∑ v ∈ V, (liouvilleSign (u₁ * v + 2) : ℝ) * (liouvilleSign (u₂ * v + 2) : ℝ)) =
              ∑ v ∈ V, (liouvilleSign (u₂ * v + 2) : ℝ) * (liouvilleSign (u₁ * v + 2) : ℝ) :=
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [hcomm, max_eq_right hgt.le, min_eq_left hgt.le,
          sum_offDiag_affine_liouville_eq_progression_shift (hu_pos u₁ hu₁) hgt.le
            (by norm_num) V,
          mul_pow, mul_pow, liouvilleSign_cast_sq, liouvilleSign_cast_sq, one_mul, one_mul]
    have hrew1 :
        (∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, (C u₁ u₂) ^ 2) =
          ∑ u₁ ∈ U, ∑ u₂ ∈ U.erase u₁, pairSq u₁ u₂ :=
      Finset.sum_congr rfl fun u₁ hu₁ => Finset.sum_congr rfl fun u₂ hu₂ => hpt_eq u₁ hu₁ u₂ hu₂
    rw [hrew1]
    have hsplit_u : ∀ u₁ ∈ U,
        (∑ u₂ ∈ U.erase u₁, pairSq u₁ u₂) =
          (∑ u₂ ∈ U.filter (fun u₂ => u₂ < u₁), pairSq u₁ u₂) +
            (∑ u₂ ∈ U.filter (fun u₂ => u₁ < u₂), pairSq u₁ u₂) := by
      intro u₁ _
      have hdisj : Disjoint (U.filter (fun u₂ => u₂ < u₁)) (U.filter (fun u₂ => u₁ < u₂)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_filter.mp hx1).2
        have h2 := (Finset.mem_filter.mp hx2).2
        omega
      have hunion :
          U.erase u₁ = U.filter (fun u₂ => u₂ < u₁) ∪ U.filter (fun u₂ => u₁ < u₂) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        by_cases hxU : x ∈ U
        · simp only [hxU, true_and, and_true]; omega
        · simp [hxU]
      rw [hunion, Finset.sum_union hdisj]
    rw [Finset.sum_congr rfl hsplit_u, Finset.sum_add_distrib]
    have hhalf1 :
        (∑ u₁ ∈ U, ∑ u₂ ∈ U.filter (fun u₂ => u₂ < u₁), pairSq u₁ u₂) =
          ∑ u₁ ∈ U, ∑ u₂ ∈ U.filter (fun u₂ => u₂ < u₁),
            (∑ m ∈ linearizedProgression u₁ u₂ 2 V,
              (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * (u₁ - u₂)) : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun u₁ _ => Finset.sum_congr rfl fun u₂ hu₂ => ?_
      have hlt : u₂ < u₁ := (Finset.mem_filter.mp hu₂).2
      dsimp [pairSq]
      rw [max_eq_left hlt.le, min_eq_right hlt.le]
    have hhalf2 :
        (∑ u₁ ∈ U, ∑ u₂ ∈ U.filter (fun u₂ => u₁ < u₂), pairSq u₁ u₂) =
          ∑ u₁ ∈ U, ∑ u₂ ∈ U.filter (fun u₂ => u₂ < u₁),
            (∑ m ∈ linearizedProgression u₁ u₂ 2 V,
              (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * (u₁ - u₂)) : ℝ)) ^ 2 := by
      calc
        (∑ u₁ ∈ U, ∑ u₂ ∈ U.filter (fun u₂ => u₁ < u₂), pairSq u₁ u₂)
            = ∑ u₁ ∈ U, ∑ u₂ ∈ U, if u₁ < u₂ then pairSq u₁ u₂ else 0 :=
              Finset.sum_congr rfl fun u₁ _ => Finset.sum_filter _ _
        _ = ∑ u₂ ∈ U, ∑ u₁ ∈ U, if u₁ < u₂ then pairSq u₂ u₁ else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun u₂ _ => Finset.sum_congr rfl fun u₁ _ => ?_
              dsimp [pairSq]
              rw [max_comm, min_comm]
        _ = ∑ u₂ ∈ U, ∑ u₁ ∈ U.filter (fun u₁ => u₁ < u₂), pairSq u₂ u₁ :=
              Finset.sum_congr rfl fun u₂ _ => (Finset.sum_filter _ _).symm
        _ = _ := hhalf1
    rw [hhalf1, hhalf2, ← two_mul]
    rfl
  rw [hC_sum_eq] at hoff_cs
  rw [hdiag_eq] at hsq_raw
  have hsq_le :
      (bilinearCorrelation U V α β (fun n => (liouvilleSign (n + 2) : ℝ))) ^ 2 ≤
        A₂ * B₂ * (V.card : ℝ) +
          A₂ * B₂ * Real.sqrt (fourthMomentProgressionOffDiag U V) := by
    have hmul := mul_le_mul_of_nonneg_left
      (add_le_add_left hoff_cs (A₂ * (V.card : ℝ))) hB₂_nn
    linarith [hsq_raw, hmul]
  have hX_nn : 0 ≤ A₂ * B₂ * (V.card : ℝ) := by positivity
  have hY_nn : 0 ≤ A₂ * B₂ * Real.sqrt (fourthMomentProgressionOffDiag U V) := by positivity
  have habs_sqrt :
      |bilinearCorrelation U V α β (fun n => (liouvilleSign (n + 2) : ℝ))| ≤
        Real.sqrt (A₂ * B₂ * (V.card : ℝ) +
          A₂ * B₂ * Real.sqrt (fourthMomentProgressionOffDiag U V)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_le
  have hsubadd :
      Real.sqrt (A₂ * B₂ * (V.card : ℝ) +
          A₂ * B₂ * Real.sqrt (fourthMomentProgressionOffDiag U V)) ≤
        Real.sqrt (A₂ * B₂ * (V.card : ℝ)) +
          Real.sqrt (A₂ * B₂ * Real.sqrt (fourthMomentProgressionOffDiag U V)) := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    have h1 := Real.sq_sqrt hX_nn
    have h2 := Real.sq_sqrt hY_nn
    have hcross : 0 ≤ 2 * Real.sqrt (A₂ * B₂ * (V.card : ℝ)) *
        Real.sqrt (A₂ * B₂ * Real.sqrt (fourthMomentProgressionOffDiag U V)) := by positivity
    nlinarith
  nth_rw 2 [Real.sqrt_mul (mul_nonneg hA₂_nn hB₂_nn)] at hsubadd
  exact habs_sqrt.trans hsubadd

/-! ### Part 3: Un-Normalized Multi-Box Short-Modulus Diagonal & Polylogarithmic Off-Diagonal Bounds -/

/-- Elementary inverse-square-root sum bound: `∑_{e=1}^{E₀} 1 / √e ≤ 2 * √E₀` for all `E₀ : ℕ`. -/
lemma sum_Icc_inv_sqrt_le_two_mul_sqrt :
    ∀ E₀ : ℕ, (∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / Real.sqrt (e : ℝ)) ≤ 2 * Real.sqrt (E₀ : ℝ)
  | 0 => by simp
  | E₀ + 1 => by
      have hsplit : Finset.Icc 1 (E₀ + 1) = Insert.insert (E₀ + 1) (Finset.Icc 1 E₀) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have ih := sum_Icc_inv_sqrt_le_two_mul_sqrt E₀
      have hstep :
          (1 : ℝ) / Real.sqrt ((E₀ + 1 : ℕ) : ℝ) ≤
            2 * Real.sqrt ((E₀ + 1 : ℕ) : ℝ) - 2 * Real.sqrt (E₀ : ℝ) := by
        have hpos1 : (0 : ℝ) < ((E₀ + 1 : ℕ) : ℝ) := by positivity
        have hsqrt1_pos : 0 < Real.sqrt ((E₀ + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos1
        rw [div_le_iff₀ hsqrt1_pos]
        have hsq1 : Real.sqrt ((E₀ + 1 : ℕ) : ℝ) * Real.sqrt ((E₀ + 1 : ℕ) : ℝ) =
            ((E₀ + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hpos1.le
        have hle_sqrt : Real.sqrt (E₀ : ℝ) ≤ Real.sqrt ((E₀ + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ E₀))
        have hprod_le :
            Real.sqrt (E₀ : ℝ) * Real.sqrt ((E₀ + 1 : ℕ) : ℝ) ≤
              (E₀ : ℝ) + (1 / 2 : ℝ) := by
          have hsq_amgm :
              (Real.sqrt (E₀ : ℝ) * Real.sqrt ((E₀ + 1 : ℕ) : ℝ)) ^ 2 ≤
                ((E₀ : ℝ) + (1 / 2 : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg E₀), Real.sq_sqrt hpos1.le]
            push_cast
            nlinarith
          have hnn : 0 ≤ (E₀ : ℝ) + (1 / 2 : ℝ) := by positivity
          nlinarith [sq_nonneg (Real.sqrt (E₀ : ℝ) * Real.sqrt ((E₀ + 1 : ℕ) : ℝ) -
            ((E₀ : ℝ) + (1 / 2 : ℝ))), Real.sqrt_nonneg (E₀ : ℝ), hsqrt1_pos.le]
        have hexp :
            (2 * Real.sqrt ((E₀ + 1 : ℕ) : ℝ) - 2 * Real.sqrt (E₀ : ℝ)) *
                Real.sqrt ((E₀ + 1 : ℕ) : ℝ) =
              2 * (Real.sqrt ((E₀ + 1 : ℕ) : ℝ) * Real.sqrt ((E₀ + 1 : ℕ) : ℝ)) -
                2 * (Real.sqrt (E₀ : ℝ) * Real.sqrt ((E₀ + 1 : ℕ) : ℝ)) := by ring
        rw [hexp, hsq1]
        push_cast at hprod_le ⊢
        linarith
      linarith

/-- **Single-Box Un-Normalized Actual-Vaughan Short-Modulus Bound**:
Under fourth-moment off-diagonal progression saving `Q₂(U_{e, a}, V_{e, ã}) ≤ η₄ * |U_{e, a}|^2 * |V_{e, ã}|^2`
and dyadic box geometry `1 ≤ U₂`, `2 ≤ V₂`, `E₀ ≤ V₂ - V₁`, `(U₂ : ℝ) ≤ C_dyad * (U₂ - U₁)`,
the raw un-normalized constant-log Type-II Vaughan bilinear sum over all short odd moduli `e ≤ E₀`
and coprime residues `a ∈ (ℤ/eℤ)^×` is bounded by
`4 √E₀ (V₂ - V₁) √(U₂ (1 + log U₂)^3) + 2 √C_dyad * η₄^{1/4} * (1 + log E₀) (U₂ - U₁)(V₂ - V₁)(1 + log U₂)^{3/2}`,
with **zero Wigert subexponential `sup τ(u)` factor**. -/
theorem sum_shortOddModuli_unnormalizedVaughan_le
    {E₀ U₀ V₀ U₁ U₂ V₁ V₂ : ℕ} {C_dyad η₄ : ℝ}
    (hE₀ : 1 ≤ E₀) (hU₂ : 1 ≤ U₂) (hV₂ : 2 ≤ V₂)
    (hEV : E₀ ≤ V₂ - V₁)
    (hC_nn : 0 ≤ C_dyad)
    (hdyad : (U₂ : ℝ) ≤ C_dyad * ((U₂ - U₁ : ℕ) : ℝ))
    (hη_nn : 0 ≤ η₄)
    (hoff : ∀ e ∈ shortOddModuli E₀, ∀ a ∈ unitResiduesMod e,
      fourthMomentProgressionOffDiag
        (residueFiber (Finset.Ioc U₁ U₂) e a)
        (residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)) ≤
        η₄ * ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ) ^ 2 *
          ((residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)).card : ℝ) ^ 2) :
    (∑ e ∈ shortOddModuli E₀, ∑ a ∈ unitResiduesMod e,
      (1 / Real.log ((U₂ * V₂ : ℕ) : ℝ)) *
        |bilinearCorrelation
          (residueFiber (Finset.Ioc U₁ U₂) e a)
          (residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a))
          (vaughanAlpha V₀) (vaughanBeta U₀)
          (fun n => (liouvilleSign (n + 2) : ℝ))|) ≤
      4 * Real.sqrt (E₀ : ℝ) * ((V₂ - V₁ : ℕ) : ℝ) *
          Real.sqrt ((U₂ : ℝ) * (1 + Real.log (U₂ : ℝ)) ^ 3) +
        2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) *
          (1 + Real.log (E₀ : ℝ)) * ((U₂ - U₁ : ℕ) : ℝ) * ((V₂ - V₁ : ℕ) : ℝ) *
          Real.sqrt ((1 + Real.log (U₂ : ℝ)) ^ 3) := by
  have hlogV_pos : 0 < Real.log (V₂ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < V₂ by omega))
  have hV₂_le_UV : V₂ ≤ U₂ * V₂ := Nat.le_mul_of_pos_left V₂ hU₂
  have hlog_le : Real.log (V₂ : ℝ) ≤ Real.log ((U₂ * V₂ : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr hV₂_le_UV)
  have hlogUV_pos : 0 < Real.log ((U₂ * V₂ : ℕ) : ℝ) := lt_of_lt_of_le hlogV_pos hlog_le
  have h1logU_nn : 0 ≤ (1 + Real.log (U₂ : ℝ)) ^ 3 := by
    have := Real.log_nonneg (by exact_mod_cast hU₂ : (1 : ℝ) ≤ (U₂ : ℝ))
    positivity
  -- Per-modulus bound:
  have hmod_le : ∀ e ∈ shortOddModuli E₀,
      (∑ a ∈ unitResiduesMod e,
        (1 / Real.log ((U₂ * V₂ : ℕ) : ℝ)) *
          |bilinearCorrelation
            (residueFiber (Finset.Ioc U₁ U₂) e a)
            (residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a))
            (vaughanAlpha V₀) (vaughanBeta U₀)
            (fun n => (liouvilleSign (n + 2) : ℝ))|) ≤
        (2 * ((V₂ - V₁ : ℕ) : ℝ) * Real.sqrt ((U₂ : ℝ) * (1 + Real.log (U₂ : ℝ)) ^ 3)) *
            ((1 : ℝ) / Real.sqrt (e : ℝ)) +
          (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) *
            ((U₂ - U₁ : ℕ) : ℝ) * ((V₂ - V₁ : ℕ) : ℝ) *
            Real.sqrt ((1 + Real.log (U₂ : ℝ)) ^ 3)) * ((1 : ℝ) / (e : ℝ)) := by
    intro e he_mem
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp he_mem).1 with ⟨he1, heE₀⟩
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    have hpt_a : ∀ a ∈ unitResiduesMod e,
        (1 / Real.log ((U₂ * V₂ : ℕ) : ℝ)) *
          |bilinearCorrelation
            (residueFiber (Finset.Ioc U₁ U₂) e a)
            (residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a))
            (vaughanAlpha V₀) (vaughanBeta U₀)
            (fun n => (liouvilleSign (n + 2) : ℝ))| ≤
          ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ)) *
              Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2) +
            (Real.sqrt (Real.sqrt η₄) * ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ))) *
              (Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2) *
                Real.sqrt ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ)) := by
      intro a ha_mem
      let U_a := residueFiber (Finset.Ioc U₁ U₂) e a
      let V_a := residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a)
      have ha_cop : Nat.Coprime a e := (Finset.mem_filter.mp ha_mem).2
      have hp_lt : partnerModTwo e a < e := partnerModTwo_lt he1 ha_cop
      have hU_pos : ∀ u ∈ U_a, 1 ≤ u := by
        intro u hu
        have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hu).1).1
        omega
      have hdisp := abs_bilinearShiftedLiouville_le_l2_diag_add_fourthMoment
        U_a V_a (vaughanAlpha V₀) (vaughanBeta U₀) hU_pos
      let A_a : ℝ := ∑ u ∈ U_a, (vaughanAlpha V₀ u) ^ 2
      let B_a : ℝ := ∑ v ∈ V_a, (vaughanBeta U₀ v) ^ 2
      have hA_nn : 0 ≤ A_a := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hB_le : B_a ≤ (Real.log (V₂ : ℝ)) ^ 2 * (V_a.card : ℝ) := by
        calc
          B_a ≤ ∑ _v ∈ V_a, (Real.log (V₂ : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun v hv => ?_
            rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hv).1 with ⟨hv_lo, hv_hi⟩
            have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
            have habs : |vaughanBeta U₀ v| ≤ Real.log (V₂ : ℝ) :=
              (abs_vaughanBeta_le_log U₀ v).trans (Real.log_le_log hv_pos (Nat.cast_le.mpr hv_hi))
            have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
            rwa [sq_abs] at hsq
          _ = (Real.log (V₂ : ℝ)) ^ 2 * (V_a.card : ℝ) := by simp [mul_comm]
      have hVa_le : (V_a.card : ℝ) ≤ (2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ) := by
        have hcb := (card_residueFiber_Ioc_bounds V₁ V₂ he1 hp_lt).2
        have hdiv_le : (((V₂ - V₁) / e : ℕ) : ℝ) ≤ ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) := by
          rw [le_div_iff₀ he_pos]
          exact_mod_cast Nat.div_mul_le_self (V₂ - V₁) e
        have h1_le : (1 : ℝ) ≤ ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) := by
          rw [le_div_iff₀ he_pos, one_mul]
          exact Nat.cast_le.mpr (heE₀.trans hEV)
        have hcb_r : (V_a.card : ℝ) ≤ (((V₂ - V₁) / e : ℕ) : ℝ) + 1 := by exact_mod_cast hcb
        have h2div : (2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ) =
            ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) + ((V₂ - V₁ : ℕ) : ℝ) / (e : ℝ) := by ring
        linarith
      have hsqrt_AB :
          (1 / Real.log ((U₂ * V₂ : ℕ) : ℝ)) * Real.sqrt (A_a * B_a) ≤
            Real.sqrt A_a * Real.sqrt (V_a.card : ℝ) := by
        have h1 : Real.sqrt (A_a * B_a) ≤
            Real.log (V₂ : ℝ) * (Real.sqrt A_a * Real.sqrt (V_a.card : ℝ)) := by
          calc
            Real.sqrt (A_a * B_a)
                ≤ Real.sqrt (A_a * ((Real.log (V₂ : ℝ)) ^ 2 * (V_a.card : ℝ))) :=
                  Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB_le hA_nn)
            _ = Real.sqrt ((Real.log (V₂ : ℝ)) ^ 2 * (A_a * (V_a.card : ℝ))) := by ring_nf
            _ = Real.log (V₂ : ℝ) * (Real.sqrt A_a * Real.sqrt (V_a.card : ℝ)) := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hlogV_pos.le,
                    Real.sqrt_mul hA_nn]
        have hratio_le : Real.log (V₂ : ℝ) / Real.log ((U₂ * V₂ : ℕ) : ℝ) ≤ 1 :=
          (div_le_one hlogUV_pos).mpr hlog_le
        calc
          (1 / Real.log ((U₂ * V₂ : ℕ) : ℝ)) * Real.sqrt (A_a * B_a)
              ≤ (1 / Real.log ((U₂ * V₂ : ℕ) : ℝ)) *
                  (Real.log (V₂ : ℝ) * (Real.sqrt A_a * Real.sqrt (V_a.card : ℝ))) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (Real.log (V₂ : ℝ) / Real.log ((U₂ * V₂ : ℕ) : ℝ)) *
                (Real.sqrt A_a * Real.sqrt (V_a.card : ℝ)) := by ring
          _ ≤ 1 * (Real.sqrt A_a * Real.sqrt (V_a.card : ℝ)) :=
                mul_le_mul_of_nonneg_right hratio_le (by positivity)
          _ = Real.sqrt A_a * Real.sqrt (V_a.card : ℝ) := one_mul _
      have hdiag_part :
          (1 / Real.log ((U₂ * V₂ : ℕ) : ℝ)) * Real.sqrt (A_a * B_a * (V_a.card : ℝ)) ≤
            ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ)) * Real.sqrt A_a := by
        rw [Real.sqrt_mul (mul_nonneg hA_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
          ← mul_assoc]
        calc
          ((1 / Real.log ((U₂ * V₂ : ℕ) : ℝ)) * Real.sqrt (A_a * B_a)) *
              Real.sqrt (V_a.card : ℝ)
              ≤ (Real.sqrt A_a * Real.sqrt (V_a.card : ℝ)) * Real.sqrt (V_a.card : ℝ) :=
                mul_le_mul_of_nonneg_right hsqrt_AB (Real.sqrt_nonneg _)
          _ = (V_a.card : ℝ) * Real.sqrt A_a := by
                rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
          _ ≤ ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ)) * Real.sqrt A_a :=
                mul_le_mul_of_nonneg_right hVa_le (Real.sqrt_nonneg _)
      have hQ_part :
          Real.sqrt (Real.sqrt (fourthMomentProgressionOffDiag U_a V_a)) ≤
            Real.sqrt (Real.sqrt η₄) *
              (Real.sqrt (U_a.card : ℝ) * Real.sqrt (V_a.card : ℝ)) := by
        have hQ_le := hoff e he_mem a ha_mem
        have h1 : Real.sqrt (fourthMomentProgressionOffDiag U_a V_a) ≤
            Real.sqrt η₄ * ((U_a.card : ℝ) * (V_a.card : ℝ)) := by
          calc
            Real.sqrt (fourthMomentProgressionOffDiag U_a V_a)
                ≤ Real.sqrt (η₄ * ((U_a.card : ℝ) * (V_a.card : ℝ)) ^ 2) := by
                  refine Real.sqrt_le_sqrt ?_
                  linarith [hQ_le,
                    show η₄ * (U_a.card : ℝ) ^ 2 * (V_a.card : ℝ) ^ 2 =
                      η₄ * ((U_a.card : ℝ) * (V_a.card : ℝ)) ^ 2 by ring]
            _ = Real.sqrt η₄ * ((U_a.card : ℝ) * (V_a.card : ℝ)) := by
                  rw [Real.sqrt_mul hη_nn, Real.sqrt_sq (by positivity)]
        calc
          Real.sqrt (Real.sqrt (fourthMomentProgressionOffDiag U_a V_a))
              ≤ Real.sqrt (Real.sqrt η₄ * ((U_a.card : ℝ) * (V_a.card : ℝ))) :=
                Real.sqrt_le_sqrt h1
          _ = Real.sqrt (Real.sqrt η₄) *
                (Real.sqrt (U_a.card : ℝ) * Real.sqrt (V_a.card : ℝ)) := by
                rw [Real.sqrt_mul (Real.sqrt_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
      have hoff_part :
          (1 / Real.log ((U₂ * V₂ : ℕ) : ℝ)) *
              (Real.sqrt (A_a * B_a) *
                Real.sqrt (Real.sqrt (fourthMomentProgressionOffDiag U_a V_a))) ≤
            (Real.sqrt (Real.sqrt η₄) * ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ))) *
              (Real.sqrt A_a * Real.sqrt (U_a.card : ℝ)) := by
        rw [← mul_assoc]
        calc
          ((1 / Real.log ((U₂ * V₂ : ℕ) : ℝ)) * Real.sqrt (A_a * B_a)) *
              Real.sqrt (Real.sqrt (fourthMomentProgressionOffDiag U_a V_a))
              ≤ (Real.sqrt A_a * Real.sqrt (V_a.card : ℝ)) *
                  (Real.sqrt (Real.sqrt η₄) *
                    (Real.sqrt (U_a.card : ℝ) * Real.sqrt (V_a.card : ℝ))) :=
                mul_le_mul hsqrt_AB hQ_part (Real.sqrt_nonneg _) (by positivity)
          _ = (Real.sqrt (Real.sqrt η₄) * (V_a.card : ℝ)) *
                (Real.sqrt A_a * Real.sqrt (U_a.card : ℝ)) := by
                have hVsq : Real.sqrt (V_a.card : ℝ) * Real.sqrt (V_a.card : ℝ) =
                    (V_a.card : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
                calc
                  (Real.sqrt A_a * Real.sqrt (V_a.card : ℝ)) *
                      (Real.sqrt (Real.sqrt η₄) *
                        (Real.sqrt (U_a.card : ℝ) * Real.sqrt (V_a.card : ℝ)))
                      = Real.sqrt (Real.sqrt η₄) *
                          (Real.sqrt (V_a.card : ℝ) * Real.sqrt (V_a.card : ℝ)) *
                          (Real.sqrt A_a * Real.sqrt (U_a.card : ℝ)) := by ring
                  _ = (Real.sqrt (Real.sqrt η₄) * (V_a.card : ℝ)) *
                        (Real.sqrt A_a * Real.sqrt (U_a.card : ℝ)) := by rw [hVsq]
          _ ≤ (Real.sqrt (Real.sqrt η₄) * ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ))) *
                (Real.sqrt A_a * Real.sqrt (U_a.card : ℝ)) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hVa_le (Real.sqrt_nonneg _)) (by positivity)
      have hmul_disp := mul_le_mul_of_nonneg_left hdisp (by positivity :
        0 ≤ (1 : ℝ) / Real.log ((U₂ * V₂ : ℕ) : ℝ))
      rw [mul_add] at hmul_disp
      exact hmul_disp.trans (add_le_add hdiag_part hoff_part)
    -- Sum over `a ∈ unitResiduesMod e`:
    have hsum_a := Finset.sum_le_sum hpt_a
    have hsum_a2 :
        (∑ a ∈ unitResiduesMod e,
          (1 / Real.log ((U₂ * V₂ : ℕ) : ℝ)) *
            |bilinearCorrelation
              (residueFiber (Finset.Ioc U₁ U₂) e a)
              (residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a))
              (vaughanAlpha V₀) (vaughanBeta U₀)
              (fun n => (liouvilleSign (n + 2) : ℝ))|) ≤
          ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ)) *
              (∑ a ∈ unitResiduesMod e,
                Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2)) +
            (Real.sqrt (Real.sqrt η₄) * ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ))) *
              (∑ a ∈ unitResiduesMod e,
                Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2) *
                  Real.sqrt ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ)) := by
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hsum_a
    have hunit_card_le : ((unitResiduesMod e).card : ℝ) ≤ (e : ℝ) := by
      have hsub : unitResiduesMod e ⊆ Finset.range e := Finset.filter_subset _ _
      exact_mod_cast (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_range e))
    have hcs_diag :
        (∑ a ∈ unitResiduesMod e,
          Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2)) ≤
          Real.sqrt (e : ℝ) * Real.sqrt ((U₂ : ℝ) * (1 + Real.log (U₂ : ℝ)) ^ 3) := by
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt (unitResiduesMod e) (fun _ => (1 : ℝ))
        (fun a => Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2))
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      have hsq_elim :
          (∑ a ∈ unitResiduesMod e,
            (Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2)) ^ 2) =
            ∑ a ∈ unitResiduesMod e,
              ∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2 :=
        Finset.sum_congr rfl fun a _ =>
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [hsq_elim] at h1
      exact h1.trans (mul_le_mul (Real.sqrt_le_sqrt hunit_card_le)
        (Real.sqrt_le_sqrt (sum_unitResiduesMod_vaughanAlpha_sq_le V₀ U₁ U₂ e hU₂))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hcs_off :
        (∑ a ∈ unitResiduesMod e,
          Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2) *
            Real.sqrt ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ)) ≤
          Real.sqrt C_dyad * ((U₂ - U₁ : ℕ) : ℝ) *
            Real.sqrt ((1 + Real.log (U₂ : ℝ)) ^ 3) := by
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt (unitResiduesMod e)
        (fun a => Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2))
        (fun a => Real.sqrt ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ))
      have hsq1 :
          (∑ a ∈ unitResiduesMod e,
            (Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2)) ^ 2) =
            ∑ a ∈ unitResiduesMod e,
              ∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2 :=
        Finset.sum_congr rfl fun a _ =>
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hsq2 :
          (∑ a ∈ unitResiduesMod e,
            (Real.sqrt ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ)) ^ 2) =
            ∑ a ∈ unitResiduesMod e, ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ) :=
        Finset.sum_congr rfl fun a _ => Real.sq_sqrt (Nat.cast_nonneg _)
      rw [hsq1, hsq2] at h1
      have hcard_sum :
          (∑ a ∈ unitResiduesMod e, ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ)) ≤
            ((U₂ - U₁ : ℕ) : ℝ) := by
        have hnat := sum_unitResiduesMod_card_residueFiber_le (Finset.Ioc U₁ U₂) e
        rw [Nat.card_Ioc] at hnat
        exact_mod_cast hnat
      calc
        (∑ a ∈ unitResiduesMod e,
          Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2) *
            Real.sqrt ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ))
            ≤ Real.sqrt ((U₂ : ℝ) * (1 + Real.log (U₂ : ℝ)) ^ 3) *
                Real.sqrt ((U₂ - U₁ : ℕ) : ℝ) :=
              h1.trans (mul_le_mul
                (Real.sqrt_le_sqrt (sum_unitResiduesMod_vaughanAlpha_sq_le V₀ U₁ U₂ e hU₂))
                (Real.sqrt_le_sqrt hcard_sum) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ ≤ Real.sqrt (C_dyad * ((U₂ - U₁ : ℕ) : ℝ) * (1 + Real.log (U₂ : ℝ)) ^ 3) *
              Real.sqrt ((U₂ - U₁ : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hdyad h1logU_nn))
                (Real.sqrt_nonneg _)
        _ = Real.sqrt C_dyad * ((U₂ - U₁ : ℕ) : ℝ) *
              Real.sqrt ((1 + Real.log (U₂ : ℝ)) ^ 3) := by
              rw [Real.sqrt_mul (mul_nonneg hC_nn (Nat.cast_nonneg _)),
                Real.sqrt_mul hC_nn]
              have hUsq : Real.sqrt ((U₂ - U₁ : ℕ) : ℝ) * Real.sqrt ((U₂ - U₁ : ℕ) : ℝ) =
                  ((U₂ - U₁ : ℕ) : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
              calc
                (Real.sqrt C_dyad * Real.sqrt ((U₂ - U₁ : ℕ) : ℝ) *
                    Real.sqrt ((1 + Real.log (U₂ : ℝ)) ^ 3)) *
                    Real.sqrt ((U₂ - U₁ : ℕ) : ℝ)
                    = Real.sqrt C_dyad *
                        (Real.sqrt ((U₂ - U₁ : ℕ) : ℝ) * Real.sqrt ((U₂ - U₁ : ℕ) : ℝ)) *
                        Real.sqrt ((1 + Real.log (U₂ : ℝ)) ^ 3) := by ring
                _ = Real.sqrt C_dyad * ((U₂ - U₁ : ℕ) : ℝ) *
                      Real.sqrt ((1 + Real.log (U₂ : ℝ)) ^ 3) := by rw [hUsq]
    have hdiag_mod :
        ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ)) *
            (∑ a ∈ unitResiduesMod e,
              Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2)) ≤
          (2 * ((V₂ - V₁ : ℕ) : ℝ) * Real.sqrt ((U₂ : ℝ) * (1 + Real.log (U₂ : ℝ)) ^ 3)) *
            ((1 : ℝ) / Real.sqrt (e : ℝ)) := by
      have hsqrt_e_pos : 0 < Real.sqrt (e : ℝ) := Real.sqrt_pos.mpr he_pos
      have he_eq : (e : ℝ) = Real.sqrt (e : ℝ) * Real.sqrt (e : ℝ) :=
        (Real.mul_self_sqrt he_pos.le).symm
      calc
        ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ)) *
            (∑ a ∈ unitResiduesMod e,
              Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2))
            ≤ ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ)) *
                (Real.sqrt (e : ℝ) * Real.sqrt ((U₂ : ℝ) * (1 + Real.log (U₂ : ℝ)) ^ 3)) :=
              mul_le_mul_of_nonneg_left hcs_diag (by positivity)
        _ = (2 * ((V₂ - V₁ : ℕ) : ℝ) * Real.sqrt ((U₂ : ℝ) * (1 + Real.log (U₂ : ℝ)) ^ 3)) *
              (Real.sqrt (e : ℝ) / (e : ℝ)) := by ring
        _ = (2 * ((V₂ - V₁ : ℕ) : ℝ) * Real.sqrt ((U₂ : ℝ) * (1 + Real.log (U₂ : ℝ)) ^ 3)) *
              ((1 : ℝ) / Real.sqrt (e : ℝ)) := by
              congr 1
              nth_rw 2 [he_eq]
              rw [div_mul_eq_div_div, div_self (ne_of_gt hsqrt_e_pos)]
    have hoff_mod :
        (Real.sqrt (Real.sqrt η₄) * ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ))) *
            (∑ a ∈ unitResiduesMod e,
              Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2) *
                Real.sqrt ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ)) ≤
          (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) *
            ((U₂ - U₁ : ℕ) : ℝ) * ((V₂ - V₁ : ℕ) : ℝ) *
            Real.sqrt ((1 + Real.log (U₂ : ℝ)) ^ 3)) * ((1 : ℝ) / (e : ℝ)) := by
      calc
        (Real.sqrt (Real.sqrt η₄) * ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ))) *
            (∑ a ∈ unitResiduesMod e,
              Real.sqrt (∑ u ∈ residueFiber (Finset.Ioc U₁ U₂) e a, (vaughanAlpha V₀ u) ^ 2) *
                Real.sqrt ((residueFiber (Finset.Ioc U₁ U₂) e a).card : ℝ))
            ≤ (Real.sqrt (Real.sqrt η₄) * ((2 * ((V₂ - V₁ : ℕ) : ℝ)) / (e : ℝ))) *
                (Real.sqrt C_dyad * ((U₂ - U₁ : ℕ) : ℝ) *
                  Real.sqrt ((1 + Real.log (U₂ : ℝ)) ^ 3)) :=
              mul_le_mul_of_nonneg_left hcs_off (by positivity)
        _ = (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) *
              ((U₂ - U₁ : ℕ) : ℝ) * ((V₂ - V₁ : ℕ) : ℝ) *
              Real.sqrt ((1 + Real.log (U₂ : ℝ)) ^ 3)) * ((1 : ℝ) / (e : ℝ)) := by ring
    exact hsum_a2.trans (add_le_add hdiag_mod hoff_mod)
  -- Sum over `e ∈ shortOddModuli E₀ ⊆ Finset.Icc 1 E₀`:
  have hsub_e : shortOddModuli E₀ ⊆ Finset.Icc 1 E₀ := Finset.filter_subset _ _
  have hsum_e := Finset.sum_le_sum hmod_le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_e
  have he_sqrt_sum :
      (∑ e ∈ shortOddModuli E₀, (1 : ℝ) / Real.sqrt (e : ℝ)) ≤ 2 * Real.sqrt (E₀ : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun _ _ _ => by positivity).trans
      (sum_Icc_inv_sqrt_le_two_mul_sqrt E₀)
  have he_harm_sum :
      (∑ e ∈ shortOddModuli E₀, (1 : ℝ) / (e : ℝ)) ≤ 1 + Real.log (E₀ : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun _ _ _ => by positivity).trans
      (harmonicSum_Icc_le_one_add_log hE₀)
  calc
    (∑ e ∈ shortOddModuli E₀, ∑ a ∈ unitResiduesMod e,
      (1 / Real.log ((U₂ * V₂ : ℕ) : ℝ)) *
        |bilinearCorrelation
          (residueFiber (Finset.Ioc U₁ U₂) e a)
          (residueFiber (Finset.Ioc V₁ V₂) e (partnerModTwo e a))
          (vaughanAlpha V₀) (vaughanBeta U₀)
          (fun n => (liouvilleSign (n + 2) : ℝ))|)
        ≤ (2 * ((V₂ - V₁ : ℕ) : ℝ) * Real.sqrt ((U₂ : ℝ) * (1 + Real.log (U₂ : ℝ)) ^ 3)) *
            (2 * Real.sqrt (E₀ : ℝ)) +
          (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) *
            ((U₂ - U₁ : ℕ) : ℝ) * ((V₂ - V₁ : ℕ) : ℝ) *
            Real.sqrt ((1 + Real.log (U₂ : ℝ)) ^ 3)) * (1 + Real.log (E₀ : ℝ)) :=
          hsum_e.trans (add_le_add
            (mul_le_mul_of_nonneg_left he_sqrt_sum (by positivity))
            (mul_le_mul_of_nonneg_left he_harm_sum (by positivity)))
    _ = 4 * Real.sqrt (E₀ : ℝ) * ((V₂ - V₁ : ℕ) : ℝ) *
          Real.sqrt ((U₂ : ℝ) * (1 + Real.log (U₂ : ℝ)) ^ 3) +
        2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) *
          (1 + Real.log (E₀ : ℝ)) * ((U₂ - U₁ : ℕ) : ℝ) * ((V₂ - V₁ : ℕ) : ℝ) *
          Real.sqrt ((1 + Real.log (U₂ : ℝ)) ^ 3) := by ring

/-- **Multi-Box Un-Normalized Actual-Vaughan Short-Modulus Bound over `shortModulusFiberSet`**:
Sums `sum_shortOddModuli_unnormalizedVaughan_le` across all boxes `b ∈ B`, proving that the raw
un-normalized constant-log Type-II Vaughan bilinear sum decomposes into an unconditional
$N^{-(\theta_U - \theta_E)/2}$-saving diagonal plus a purely polylogarithmic $\eta_4^{1/4}$-weighted
off-diagonal term. -/
theorem sum_shortModulusFiberSet_unnormalizedVaughan_le
    (B : Finset ℕ) {E₀ U₀ V₀ : ℕ} {C_dyad η₄ : ℝ}
    (hE₀ : 1 ≤ E₀) (hC_nn : 0 ≤ C_dyad) (hη_nn : 0 ≤ η₄)
    (U₁ U₂ V₁ V₂ : ℕ → ℕ)
    (hbox : ∀ b ∈ B,
      1 ≤ U₂ b ∧ 2 ≤ V₂ b ∧ E₀ ≤ V₂ b - V₁ b ∧
        (U₂ b : ℝ) ≤ C_dyad * ((U₂ b - U₁ b : ℕ) : ℝ))
    (hoff : ∀ j ∈ shortModulusFiberSet B E₀,
      fourthMomentProgressionOffDiag (shortModulusUFiber U₁ U₂ j)
        (shortModulusVFiber V₁ V₂ j) ≤
        η₄ * ((shortModulusUFiber U₁ U₂ j).card : ℝ) ^ 2 *
          ((shortModulusVFiber V₁ V₂ j).card : ℝ) ^ 2) :
    (∑ j ∈ shortModulusFiberSet B E₀,
      (1 / Real.log (((U₂ (decodeFiberIdx j).1 * V₂ (decodeFiberIdx j).1 : ℕ)) : ℝ)) *
        |bilinearCorrelation
          (shortModulusUFiber U₁ U₂ j) (shortModulusVFiber V₁ V₂ j)
          (vaughanAlpha V₀) (vaughanBeta U₀)
          (fun n => (liouvilleSign (n + 2) : ℝ))|) ≤
      ∑ b ∈ B,
        (4 * Real.sqrt (E₀ : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) *
            Real.sqrt ((U₂ b : ℝ) * (1 + Real.log (U₂ b : ℝ)) ^ 3) +
          2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt η₄) *
            (1 + Real.log (E₀ : ℝ)) * ((U₂ b - U₁ b : ℕ) : ℝ) * ((V₂ b - V₁ b : ℕ) : ℝ) *
            Real.sqrt ((1 + Real.log (U₂ b : ℝ)) ^ 3)) := by
  let dom := B.sigma fun _b => (shortOddModuli E₀).sigma fun e => unitResiduesMod e
  let enc : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → ℕ := fun x => encodeFiberIdx x.1 x.2.1 x.2.2
  have hinj : Set.InjOn enc (dom : Set (Σ _ : ℕ, Σ _ : ℕ, ℕ)) := by
    rintro ⟨b₁, e₁, a₁⟩ _ ⟨b₂, e₂, a₂⟩ _ heq
    have h := congrArg decodeFiberIdx heq
    simp only [enc, decodeFiberIdx_encodeFiberIdx] at h
    rcases Prod.mk.inj h with ⟨hb, h2⟩
    rcases Prod.mk.inj h2 with ⟨he, ha⟩
    subst hb he ha
    rfl
  change (∑ j ∈ dom.image enc, _) ≤ _
  rw [Finset.sum_image hinj, Finset.sum_sigma]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [Finset.sum_sigma]
  rcases hbox b hb with ⟨hU₂, hV₂, hEV, hdyad⟩
  have hrew :
      (∑ e ∈ shortOddModuli E₀, ∑ a ∈ unitResiduesMod e,
        (1 / Real.log (((U₂ (decodeFiberIdx (enc ⟨b, ⟨e, a⟩⟩)).1 *
            V₂ (decodeFiberIdx (enc ⟨b, ⟨e, a⟩⟩)).1 : ℕ)) : ℝ)) *
          |bilinearCorrelation
            (shortModulusUFiber U₁ U₂ (enc ⟨b, ⟨e, a⟩⟩))
            (shortModulusVFiber V₁ V₂ (enc ⟨b, ⟨e, a⟩⟩))
            (vaughanAlpha V₀) (vaughanBeta U₀)
            (fun n => (liouvilleSign (n + 2) : ℝ))|) =
        ∑ e ∈ shortOddModuli E₀, ∑ a ∈ unitResiduesMod e,
          (1 / Real.log ((U₂ b * V₂ b : ℕ) : ℝ)) *
            |bilinearCorrelation
              (residueFiber (Finset.Ioc (U₁ b) (U₂ b)) e a)
              (residueFiber (Finset.Ioc (V₁ b) (V₂ b)) e (partnerModTwo e a))
              (vaughanAlpha V₀) (vaughanBeta U₀)
              (fun n => (liouvilleSign (n + 2) : ℝ))| := by
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
    simp [enc, shortModulusUFiber, shortModulusVFiber, decodeFiberIdx_encodeFiberIdx]
  rw [hrew]
  refine sum_shortOddModuli_unnormalizedVaughan_le hE₀ hU₂ hV₂ hEV hC_nn hdyad hη_nn ?_
  intro e he a ha
  have hj_mem : enc ⟨b, ⟨e, a⟩⟩ ∈ shortModulusFiberSet B E₀ := by
    unfold shortModulusFiberSet
    refine Finset.mem_image.mpr ⟨⟨b, ⟨e, a⟩⟩, ?_, rfl⟩
    exact Finset.mem_sigma.mpr ⟨hb, Finset.mem_sigma.mpr ⟨he, ha⟩⟩
  have h := hoff (enc ⟨b, ⟨e, a⟩⟩) hj_mem
  simpa [enc, shortModulusUFiber, shortModulusVFiber, decodeFiberIdx_encodeFiberIdx] using h

/-! ### Part 4: Unconditional Double-Saving Un-Normalized Diagonal Discharge & `TwinPrimeConjecture` -/

/-- **Unconditional Double-Saving Vanishing of the Raw Un-Normalized Multi-Box Type-II Diagonal**:
Whenever `0 ≤ θ_E < θ_U`, `c_box * N^{θ_U} ≤ U₂ N b ≤ N`, `(U₂ N b : ℝ) ≤ C_dyad * (U₂ N b - U₁ N b)`,
and `∑_{b ∈ B N} (U₂ - U₁)(V₂ - V₁) ≤ C_box * N * (1 + log N)^A`, the raw un-normalized
actual-Vaughan multi-box diagonal vanishes strictly below `ε * twinSieveScale C₂ N` eventually —
requiring **no** `θ_norm` or `vaughanBoxNormFactor` hypothesis. -/
theorem unnormalizedVaughan_diagonal_eventually_lt_twinSieveScale
    {C₂ C_box C_dyad c_box θ_E θ_U ε : ℝ}
    (hC₂ : 0 < C₂) (hCb : 0 ≤ C_box) (hCd : 0 ≤ C_dyad) (hcb : 0 < c_box)
    (hθE : 0 ≤ θ_E) (hθEU : θ_E < θ_U) (hε : 0 < ε)
    (A : ℕ) (B : ℕ → Finset ℕ) (U₁ U₂ V₁ V₂ : ℕ → ℕ → ℕ)
    (hbox_mass : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ B N, ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) ≤
        C_box * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A)
    (hbox_u : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ B N,
        U₂ N b ≤ N ∧
        c_box * (N : ℝ) ^ θ_U ≤ (U₂ N b : ℝ) ∧
        (U₂ N b : ℝ) ≤ C_dyad * ((U₂ N b - U₁ N b : ℕ) : ℝ)) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ B N,
        4 * Real.sqrt ((R_scale θ_E N : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
          Real.sqrt ((U₂ N b : ℝ) * (1 + Real.log (U₂ N b : ℝ)) ^ 3)) <
        ε * twinSieveScale C₂ N := by
  let δ : ℝ := (θ_U - θ_E) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let K : ℝ := (4 * C_dyad * C_box / Real.sqrt c_box) * (2 : ℝ) ^ (A + 4) + 1
  have hK_pos : 0 < K := by
    have : 0 ≤ (4 * C_dyad * C_box / Real.sqrt c_box) * (2 : ℝ) ^ (A + 4) := by positivity
    linarith
  let η : ℝ := δ / ((A + 7 : ℕ) : ℝ)
  have hη_pos : 0 < η := by
    dsimp [η]
    exact div_pos hδ_pos (by positivity)
  have hev_small :
      ∀ᶠ N : ℕ in Filter.atTop,
        K * ((Real.log (N : ℝ)) ^ (A + 6) / (N : ℝ) ^ δ) < 2 * C₂ * ε := by
    have hrpow_top : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 3,
      hrpow_top.eventually_gt_atTop (K * (1 / η) ^ (A + 6) / (2 * C₂ * ε))] with N hN3 hNη_gt
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have hlog_le_rpow : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
      have hexp := Real.add_one_le_exp (η * Real.log (N : ℝ))
      have hrpow_eq : Real.exp (η * Real.log (N : ℝ)) = (N : ℝ) ^ η := by
        rw [Real.rpow_def_of_pos hN_pos, mul_comm]
      rw [hrpow_eq] at hexp
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hη_pos]
      linarith
    have hpow_le :
        (Real.log (N : ℝ)) ^ (A + 6) ≤
          (1 / η) ^ (A + 6) * (N : ℝ) ^ (((A + 6 : ℕ) : ℝ) * η) := by
      calc
        (Real.log (N : ℝ)) ^ (A + 6)
            ≤ ((1 / η) * (N : ℝ) ^ η) ^ (A + 6) :=
              pow_le_pow_left₀ hlog_nn hlog_le_rpow (A + 6)
        _ = (1 / η) ^ (A + 6) * ((N : ℝ) ^ η) ^ (A + 6) := mul_pow _ _ _
        _ = (1 / η) ^ (A + 6) * (N : ℝ) ^ (((A + 6 : ℕ) : ℝ) * η) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ η) (A + 6),
                ← Real.rpow_mul hN_pos.le]
              congr 2; ring
    have hδ_split : (N : ℝ) ^ δ = (N : ℝ) ^ (((A + 6 : ℕ) : ℝ) * η) * (N : ℝ) ^ η := by
      rw [← Real.rpow_add hN_pos]
      congr 1
      dsimp [η]
      have hA7_ne : ((A + 7 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hA7_ne]
      ring
    have hN_A6_pos : 0 < (N : ℝ) ^ (((A + 6 : ℕ) : ℝ) * η) := Real.rpow_pos_of_pos hN_pos _
    have hNη_pos : 0 < (N : ℝ) ^ η := Real.rpow_pos_of_pos hN_pos _
    have hNδ_pos : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hN_pos _
    have hquot_le :
        (Real.log (N : ℝ)) ^ (A + 6) / (N : ℝ) ^ δ ≤ (1 / η) ^ (A + 6) / (N : ℝ) ^ η := by
      calc
        (Real.log (N : ℝ)) ^ (A + 6) / (N : ℝ) ^ δ
            ≤ ((1 / η) ^ (A + 6) * (N : ℝ) ^ (((A + 6 : ℕ) : ℝ) * η)) / (N : ℝ) ^ δ :=
              div_le_div_of_nonneg_right hpow_le hNδ_pos.le
        _ = ((1 / η) ^ (A + 6) * (N : ℝ) ^ (((A + 6 : ℕ) : ℝ) * η)) /
              ((N : ℝ) ^ (((A + 6 : ℕ) : ℝ) * η) * (N : ℝ) ^ η) := by rw [hδ_split]
        _ = (1 / η) ^ (A + 6) / (N : ℝ) ^ η := by
              have hne : (N : ℝ) ^ (((A + 6 : ℕ) : ℝ) * η) ≠ 0 := ne_of_gt hN_A6_pos
              field_simp [hne]
    have hlt2 : K * ((1 / η) ^ (A + 6) / (N : ℝ) ^ η) < 2 * C₂ * ε := by
      have h1 : K * (1 / η) ^ (A + 6) < (2 * C₂ * ε) * (N : ℝ) ^ η := by
        have := (div_lt_iff₀ (by positivity : 0 < 2 * C₂ * ε)).mp hNη_gt
        linarith
      rw [← mul_div_assoc, div_lt_iff₀ hNη_pos]
      exact h1
    exact (mul_le_mul_of_nonneg_left hquot_le hK_pos.le).trans_lt hlt2
  have hev_log_ge1 :
      ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact hlog_top.eventually_ge_atTop 1
  filter_upwards [Filter.eventually_ge_atTop 3, hev_log_ge1, hev_small, hbox_mass, hbox_u]
    with N hN3 hlog1 hsmall hmass hu_geom
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hlog1
  have hsqrt_E : Real.sqrt ((R_scale θ_E N : ℕ) : ℝ) ≤ (N : ℝ) ^ (θ_E / 2) := by
    have hE_le : ((R_scale θ_E N : ℕ) : ℝ) ≤ (N : ℝ) ^ θ_E := R_scale_cast_le_rpow hθE hN1
    calc
      Real.sqrt ((R_scale θ_E N : ℕ) : ℝ) ≤ Real.sqrt ((N : ℝ) ^ θ_E) :=
        Real.sqrt_le_sqrt hE_le
      _ = ((N : ℝ) ^ θ_E) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ = (N : ℝ) ^ (θ_E / 2) := by
        rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
  have h1log_le2 : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
  have h1log4_le :
      Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) ≤ (2 * Real.log (N : ℝ)) ^ 2 := by
    calc
      Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3)
          ≤ Real.sqrt ((1 + Real.log (N : ℝ)) ^ 4) := by
            refine Real.sqrt_le_sqrt ?_
            have hge1 : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
            calc
              (1 + Real.log (N : ℝ)) ^ 3 = (1 + Real.log (N : ℝ)) ^ 3 * 1 := (mul_one _).symm
              _ ≤ (1 + Real.log (N : ℝ)) ^ 3 * (1 + Real.log (N : ℝ)) :=
                    mul_le_mul_of_nonneg_left hge1 (by positivity)
              _ = (1 + Real.log (N : ℝ)) ^ 4 := by ring
      _ = (1 + Real.log (N : ℝ)) ^ 2 := by
            have hrew : (1 + Real.log (N : ℝ)) ^ 4 = ((1 + Real.log (N : ℝ)) ^ 2) ^ 2 := by ring
            rw [hrew, Real.sqrt_sq (by positivity)]
      _ ≤ (2 * Real.log (N : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1log_le2 2
  have hpt_b : ∀ b ∈ B N,
      4 * Real.sqrt ((R_scale θ_E N : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
          Real.sqrt ((U₂ N b : ℝ) * (1 + Real.log (U₂ N b : ℝ)) ^ 3) ≤
        ((4 * C_dyad / Real.sqrt c_box) * (N : ℝ) ^ (-δ) * (2 * Real.log (N : ℝ)) ^ 2) *
          (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) := by
    intro b hb
    rcases hu_geom b hb with ⟨hU_leN, hU_lo, hU_dyad⟩
    have hU_pos : (0 : ℝ) < (U₂ N b : ℝ) :=
      lt_of_lt_of_le (mul_pos hcb (Real.rpow_pos_of_pos hN_pos θ_U)) hU_lo
    have hU1_le : (1 : ℝ) ≤ (U₂ N b : ℝ) := by
      have hnat_pos : 1 ≤ U₂ N b := by
        by_contra h0
        have hz : U₂ N b = 0 := by omega
        rw [hz, Nat.cast_zero] at hU_pos
        exact lt_irrefl 0 hU_pos
      exact_mod_cast hnat_pos
    have hlogU_le : 1 + Real.log (U₂ N b : ℝ) ≤ 1 + Real.log (N : ℝ) := by
      linarith [Real.log_le_log hU_pos (Nat.cast_le.mpr hU_leN)]
    have h1logU_nn : 0 ≤ 1 + Real.log (U₂ N b : ℝ) := by
      linarith [Real.log_nonneg hU1_le]
    have hsqrt_U_lo : Real.sqrt c_box * (N : ℝ) ^ (θ_U / 2) ≤ Real.sqrt (U₂ N b : ℝ) := by
      calc
        Real.sqrt c_box * (N : ℝ) ^ (θ_U / 2)
            = Real.sqrt (c_box * (N : ℝ) ^ θ_U) := by
              rw [Real.sqrt_mul hcb.le, Real.sqrt_eq_rpow ((N : ℝ) ^ θ_U),
                ← Real.rpow_mul hN_pos.le]
              congr 2; ring
        _ ≤ Real.sqrt (U₂ N b : ℝ) := Real.sqrt_le_sqrt hU_lo
    have hsqrt_U_ratio :
        Real.sqrt (U₂ N b : ℝ) ≤
          (C_dyad / (Real.sqrt c_box * (N : ℝ) ^ (θ_U / 2))) * ((U₂ N b - U₁ N b : ℕ) : ℝ) := by
      have hden_pos : 0 < Real.sqrt c_box * (N : ℝ) ^ (θ_U / 2) :=
        mul_pos (Real.sqrt_pos.mpr hcb) (Real.rpow_pos_of_pos hN_pos _)
      have hU_eq : Real.sqrt (U₂ N b : ℝ) = (U₂ N b : ℝ) / Real.sqrt (U₂ N b : ℝ) := by
        rw [eq_div_iff (ne_of_gt (Real.sqrt_pos.mpr hU_pos)), Real.mul_self_sqrt hU_pos.le]
      rw [hU_eq]
      calc
        (U₂ N b : ℝ) / Real.sqrt (U₂ N b : ℝ)
            ≤ (U₂ N b : ℝ) / (Real.sqrt c_box * (N : ℝ) ^ (θ_U / 2)) :=
              div_le_div_of_nonneg_left hU_pos.le hden_pos hsqrt_U_lo
        _ ≤ (C_dyad * ((U₂ N b - U₁ N b : ℕ) : ℝ)) /
              (Real.sqrt c_box * (N : ℝ) ^ (θ_U / 2)) :=
              div_le_div_of_nonneg_right hU_dyad hden_pos.le
        _ = (C_dyad / (Real.sqrt c_box * (N : ℝ) ^ (θ_U / 2))) *
              ((U₂ N b - U₁ N b : ℕ) : ℝ) := by ring
    have hpow_ratio :
        (N : ℝ) ^ (θ_E / 2) / (N : ℝ) ^ (θ_U / 2) = (N : ℝ) ^ (-δ) := by
      rw [← Real.rpow_sub hN_pos]
      congr 1; dsimp [δ]; ring
    have hsqrt_prod :
        Real.sqrt ((U₂ N b : ℝ) * (1 + Real.log (U₂ N b : ℝ)) ^ 3) ≤
          Real.sqrt (U₂ N b : ℝ) * (2 * Real.log (N : ℝ)) ^ 2 := by
      rw [Real.sqrt_mul hU_pos.le]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      exact (Real.sqrt_le_sqrt (pow_le_pow_left₀ h1logU_nn hlogU_le 3)).trans h1log4_le
    calc
      4 * Real.sqrt ((R_scale θ_E N : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
          Real.sqrt ((U₂ N b : ℝ) * (1 + Real.log (U₂ N b : ℝ)) ^ 3)
          ≤ 4 * (N : ℝ) ^ (θ_E / 2) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
              (Real.sqrt (U₂ N b : ℝ) * (2 * Real.log (N : ℝ)) ^ 2) := by
            have h1 : 4 * Real.sqrt ((R_scale θ_E N : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) ≤
                4 * (N : ℝ) ^ (θ_E / 2) * ((V₂ N b - V₁ N b : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsqrt_E (by norm_num)) (Nat.cast_nonneg _)
            exact mul_le_mul h1 hsqrt_prod (Real.sqrt_nonneg _) (by positivity)
      _ ≤ 4 * (N : ℝ) ^ (θ_E / 2) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
            (((C_dyad / (Real.sqrt c_box * (N : ℝ) ^ (θ_U / 2))) *
              ((U₂ N b - U₁ N b : ℕ) : ℝ)) * (2 * Real.log (N : ℝ)) ^ 2) := by
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hsqrt_U_ratio (by positivity)) (by positivity)
      _ = ((4 * C_dyad / Real.sqrt c_box) *
            ((N : ℝ) ^ (θ_E / 2) / (N : ℝ) ^ (θ_U / 2)) * (2 * Real.log (N : ℝ)) ^ 2) *
            (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) := by ring
      _ = ((4 * C_dyad / Real.sqrt c_box) * (N : ℝ) ^ (-δ) * (2 * Real.log (N : ℝ)) ^ 2) *
            (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) := by
            rw [hpow_ratio]
  have hsum_b1 :
      (∑ b ∈ B N,
        4 * Real.sqrt ((R_scale θ_E N : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
          Real.sqrt ((U₂ N b : ℝ) * (1 + Real.log (U₂ N b : ℝ)) ^ 3)) ≤
        ((4 * C_dyad / Real.sqrt c_box) * (N : ℝ) ^ (-δ) * (2 * Real.log (N : ℝ)) ^ 2) *
          ∑ b ∈ B N, (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpt_b
  have hsum_b :
      (∑ b ∈ B N,
        4 * Real.sqrt ((R_scale θ_E N : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
          Real.sqrt ((U₂ N b : ℝ) * (1 + Real.log (U₂ N b : ℝ)) ^ 3)) ≤
        ((4 * C_dyad / Real.sqrt c_box) * (N : ℝ) ^ (-δ) * (2 * Real.log (N : ℝ)) ^ 2) *
          (C_box * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A) :=
    hsum_b1.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  have hpowA : (1 + Real.log (N : ℝ)) ^ A ≤ (2 * Real.log (N : ℝ)) ^ A :=
    pow_le_pow_left₀ (by positivity) h1log_le2 A
  have hrpow_neg : (N : ℝ) ^ (-δ) = 1 / (N : ℝ) ^ δ := by
    rw [Real.rpow_neg hN_pos.le, one_div]
  have hbound_K :
      ((4 * C_dyad / Real.sqrt c_box) * (N : ℝ) ^ (-δ) * (2 * Real.log (N : ℝ)) ^ 2) *
          (C_box * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A) ≤
        ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
          (K * ((Real.log (N : ℝ)) ^ (A + 6) / (N : ℝ) ^ δ)) := by
    calc
      ((4 * C_dyad / Real.sqrt c_box) * (N : ℝ) ^ (-δ) * (2 * Real.log (N : ℝ)) ^ 2) *
          (C_box * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A)
          ≤ ((4 * C_dyad / Real.sqrt c_box) * (1 / (N : ℝ) ^ δ) * (2 * Real.log (N : ℝ)) ^ 2) *
              (C_box * (N : ℝ) * (2 * Real.log (N : ℝ)) ^ A) := by
            rw [hrpow_neg]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpowA (by positivity)) (by positivity)
      _ = ((4 * C_dyad * C_box / Real.sqrt c_box) * (2 : ℝ) ^ (A + 2)) *
            ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
            ((Real.log (N : ℝ)) ^ (A + 4) / (N : ℝ) ^ δ) := by
            have hlog_ne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlog_pos
            rw [mul_pow (2 : ℝ) (Real.log (N : ℝ)) 2, mul_pow (2 : ℝ) (Real.log (N : ℝ)) A]
            field_simp [hlog_ne]
            ring
      _ ≤ K * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
            ((Real.log (N : ℝ)) ^ (A + 6) / (N : ℝ) ^ δ) := by
            have hK_ge : (4 * C_dyad * C_box / Real.sqrt c_box) * (2 : ℝ) ^ (A + 2) ≤ K := by
              dsimp [K]
              have h2_le : (2 : ℝ) ^ (A + 2) ≤ (2 : ℝ) ^ (A + 4) :=
                pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
              have hcoef_nn : 0 ≤ 4 * C_dyad * C_box / Real.sqrt c_box := by positivity
              linarith [mul_le_mul_of_nonneg_left h2_le hcoef_nn]
            have hlog_pow_le : (Real.log (N : ℝ)) ^ (A + 4) ≤ (Real.log (N : ℝ)) ^ (A + 6) :=
              pow_le_pow_right₀ hlog1 (by omega)
            have hNδ_pos : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hN_pos δ
            refine mul_le_mul
              (mul_le_mul_of_nonneg_right hK_ge (by positivity))
              (div_le_div_of_nonneg_right hlog_pow_le hNδ_pos.le)
              (by positivity) (by positivity)
      _ = ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
            (K * ((Real.log (N : ℝ)) ^ (A + 6) / (N : ℝ) ^ δ)) := by ring
  have hscale_pos : 0 < (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by positivity
  calc
    (∑ b ∈ B N,
      4 * Real.sqrt ((R_scale θ_E N : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
        Real.sqrt ((U₂ N b : ℝ) * (1 + Real.log (U₂ N b : ℝ)) ^ 3))
        ≤ ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
            (K * ((Real.log (N : ℝ)) ^ (A + 6) / (N : ℝ) ^ δ)) :=
          hsum_b.trans hbound_K
    _ < ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (2 * C₂ * ε) :=
          mul_lt_mul_of_pos_left hsmall hscale_pos
    _ = ε * twinSieveScale C₂ N := by
          unfold twinSieveScale
          ring

open Classical in
/-- **Non-Vacuous One-Sided Un-Normalized Polylogarithmic Fourth-Moment Theorem for
`TwinPrimeConjecture` ($H_1 = 2$)**:
Operates directly on the raw un-normalized constant-log Type-II Vaughan bilinear sum
`∑_{j} (1 / log(U₂ V₂)) * bilinearCorrelation U_j V_j (vaughanAlpha (V₀ N)) (vaughanBeta (U₀ N)) (λ(· + 2))`
with **zero** `vaughanBoxNormFactor`, **zero** `θ_norm` hypothesis, and **zero** Wigert
subexponential `sup τ(u)` overhead:
- Discharges proper prime powers and the raw un-normalized multi-box Type-II diagonal
  **unconditionally** with power saving `N^{-(θ_U - θ_E)/2}`; and
- Proves that purely **polylogarithmic** fourth-moment progression saving `η₄(N)`
  (`(η₄ N)^{1/4} * N * (1 + log N)^{A + 5/2} ≪ W`) suffices on the off-diagonal Type-II fibers. -/
theorem twinPrimeConjecture_of_oneSided_unnormalizedVaughan_polylogFourthMoment
    {C₂ C_box C_dyad c_box θ_E θ_U θ_switch ε : ℝ}
    (hC₂ : 0 < C₂) (hCb : 0 ≤ C_box) (hCd : 0 ≤ C_dyad) (hcb : 0 < c_box)
    (hθE : 0 ≤ θ_E) (hθEU : θ_E < θ_U)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε_hi : ε ≤ 1 / 1000)
    (A : ℕ)
    (U₀ V₀ : ℕ → ℕ)
    (B : ℕ → Finset ℕ) (U₁ U₂ V₁ V₂ : ℕ → ℕ → ℕ)
    (η₄ : ℕ → ℝ) (z₀ : ℕ → ℕ) (lam : ℕ → ℕ → ℝ)
    (E_disc E_switch E_oneSidedHyperbola : ℕ → ℝ)
    (hbox_mass : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ B N, ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) ≤
        C_box * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A)
    (hbox_geom : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ B N,
        1 ≤ U₂ N b ∧
        2 ≤ V₂ N b ∧
        U₂ N b ≤ N ∧
        c_box * (N : ℝ) ^ θ_U ≤ (U₂ N b : ℝ) ∧
        (U₂ N b : ℝ) ≤ C_dyad * ((U₂ N b - U₁ N b : ℕ) : ℝ) ∧
        R_scale θ_E N ≤ V₂ N b - V₁ N b)
    (hfreq : ∃ᶠ N in Filter.atTop,
      0 ≤ η₄ N ∧ 1 ≤ z₀ N ∧ lam N 1 = 1 ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      ((z₀ N : ℝ) +
        ∑ d₁ ∈ Finset.Icc 1 (z₀ N), ∑ d₂ ∈ Finset.Icc 1 (z₀ N),
          lam N d₁ * lam N d₂ *
            (((orderedTriprimeTriples ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter
              (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ)) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch N ∧
      (∀ j ∈ shortModulusFiberSet (B N) (R_scale θ_E N),
        fourthMomentProgressionOffDiag
          (shortModulusUFiber (U₁ N) (U₂ N) j)
          (shortModulusVFiber (V₁ N) (V₂ N) j) ≤
          η₄ N * ((shortModulusUFiber (U₁ N) (U₂ N) j).card : ℝ) ^ 2 *
            ((shortModulusVFiber (V₁ N) (V₂ N) j).card : ℝ) ^ 2) ∧
      ((∑ n ∈ (Finset.Ioc ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter
          (fun n => IsRough ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (n + 2)),
          ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
            (liouvilleSign (n + 2) : ℝ)) -
        (∑ j ∈ shortModulusFiberSet (B N) (R_scale θ_E N),
          (1 / Real.log
            (((U₂ N (decodeFiberIdx j).1 * V₂ N (decodeFiberIdx j).1 : ℕ)) : ℝ)) *
            bilinearCorrelation
              (shortModulusUFiber (U₁ N) (U₂ N) j)
              (shortModulusVFiber (V₁ N) (V₂ N) j)
              (vaughanAlpha (V₀ N)) (vaughanBeta (U₀ N))
              (fun n => (liouvilleSign (n + 2) : ℝ)))) ≤ E_oneSidedHyperbola N ∧
      (2 * Real.sqrt C_dyad * C_box * Real.sqrt (Real.sqrt (η₄ N)) *
        (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A *
        (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
        Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) +
        E_oneSidedHyperbola N + E_disc N + 2 * E_switch N) ≤
        (3 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hev_D1 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ Dfn N := by
    have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hrpow.eventually_ge_atTop 1] with N hN
    exact Nat.floor_pos.mpr hN
  have hev_pp := nonPrime_normVonMangoldt_eventually_lt_twinSieveScale
    (C₂ := C₂) (ε := (1 / 1000 : ℝ)) hC₂ (by norm_num) Dfn Dfn hev_D1
  have hbox_u : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ B N,
        U₂ N b ≤ N ∧
        c_box * (N : ℝ) ^ θ_U ≤ (U₂ N b : ℝ) ∧
        (U₂ N b : ℝ) ≤ C_dyad * ((U₂ N b - U₁ N b : ℕ) : ℝ) := by
    filter_upwards [hbox_geom] with N hgeom b hb
    rcases hgeom b hb with ⟨_, _, hleN, hlo, hdyad, _⟩
    exact ⟨hleN, hlo, hdyad⟩
  have hev_diag := unnormalizedVaughan_diagonal_eventually_lt_twinSieveScale
    hC₂ hCb hCd hcb hθE hθEU (by norm_num : (0 : ℝ) < 1 / 1000) A B U₁ U₂ V₁ V₂ hbox_mass hbox_u
  have hnet_pos : (13 / 1000 : ℝ) <
      pascadiBuchstabDensity (27 / 100) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) :=
    pascadiQuarterRoughNetBudget_unsplit54_gt_pos hθ
  refine twinPrimeConjecture_of_macroScale_quarterRough_liouville
    (β := 27 / 100) (c₀ := 4 / 1000) (C₂ := C₂) (by norm_num) (by norm_num) hC₂ ?_
  refine (hfreq.and_eventually
    (Filter.Eventually.and (Filter.eventually_ge_atTop 2)
      (Filter.Eventually.and hev_D1
        (Filter.Eventually.and hev_pp
          (Filter.Eventually.and hev_diag (Filter.Eventually.and hbox_mass hbox_geom)))))).mono ?_
  rintro N ⟨⟨hη_nn, hz₀1, hlam1, hcand_hi, hsw_hi, hoff, honeSided, hbud⟩,
    hN2, hDN, hpp_lt, hdiag_lt, hmassN, hgeomN⟩
  have hT_hi : ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
      (2 / (θ_switch - ε)) *
        (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
        twinSieveScale C₂ N + E_switch N :=
    (siftedTriprimeShifts_card_le_unrestrictedGlobalSwitchedSelberg hz₀1 (lam N) hlam1).trans hsw_hi
  have hbox_cond : ∀ b ∈ B N,
      1 ≤ U₂ N b ∧ 2 ≤ V₂ N b ∧ R_scale θ_E N ≤ V₂ N b - V₁ N b ∧
        (U₂ N b : ℝ) ≤ C_dyad * ((U₂ N b - U₁ N b : ℕ) : ℝ) := by
    intro b hb
    rcases hgeomN b hb with ⟨h1, h2, _, _, hdy, hEV⟩
    exact ⟨h1, h2, hEV, hdy⟩
  have hregI_abs := sum_shortModulusFiberSet_unnormalizedVaughan_le
    (B N) (E₀ := R_scale θ_E N) (U₀ := U₀ N) (V₀ := V₀ N)
    (one_le_R_scale θ_E N) hCd hη_nn (U₁ N) (U₂ N) (V₁ N) (V₂ N) hbox_cond hoff
  rw [Finset.sum_add_distrib] at hregI_abs
  have hoff_sum_le :
      (∑ b ∈ B N,
        2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt (η₄ N)) *
          (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
          ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
          Real.sqrt ((1 + Real.log (U₂ N b : ℝ)) ^ 3)) ≤
        2 * Real.sqrt C_dyad * C_box * Real.sqrt (Real.sqrt (η₄ N)) *
          (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A *
          (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
          Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) := by
    have hE_log_nn : 0 ≤ 1 + Real.log ((R_scale θ_E N : ℕ) : ℝ) := by
      have := Real.log_nonneg (by exact_mod_cast (one_le_R_scale θ_E N) :
        (1 : ℝ) ≤ ((R_scale θ_E N : ℕ) : ℝ))
      linarith
    calc
      (∑ b ∈ B N,
        2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt (η₄ N)) *
          (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
          ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
          Real.sqrt ((1 + Real.log (U₂ N b : ℝ)) ^ 3))
          ≤ ∑ b ∈ B N,
              (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt (η₄ N)) *
                (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
                Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3)) *
                (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun b hb => ?_
            rcases hgeomN b hb with ⟨hU1, _, hUleN, _, _, _⟩
            have hU_pos : (0 : ℝ) < (U₂ N b : ℝ) := Nat.cast_pos.mpr hU1
            have h1logU_nn : 0 ≤ 1 + Real.log (U₂ N b : ℝ) := by
              have := Real.log_nonneg (by exact_mod_cast hU1 : (1 : ℝ) ≤ (U₂ N b : ℝ))
              linarith
            have hlogU_le : 1 + Real.log (U₂ N b : ℝ) ≤ 1 + Real.log (N : ℝ) := by
              linarith [Real.log_le_log hU_pos (Nat.cast_le.mpr hUleN)]
            have hsqrt_le :
                Real.sqrt ((1 + Real.log (U₂ N b : ℝ)) ^ 3) ≤
                  Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) :=
              Real.sqrt_le_sqrt (pow_le_pow_left₀ h1logU_nn hlogU_le 3)
            have hrew_l :
                2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt (η₄ N)) *
                  (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
                  ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
                  Real.sqrt ((1 + Real.log (U₂ N b : ℝ)) ^ 3) =
                (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt (η₄ N)) *
                  (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
                  (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - U₁ N b : ℕ) : ℝ))) * 0 +
                (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt (η₄ N)) *
                  (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
                  (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ))) *
                  Real.sqrt ((1 + Real.log (U₂ N b : ℝ)) ^ 3) := by ring
            calc
              2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt (η₄ N)) *
                  (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
                  ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) *
                  Real.sqrt ((1 + Real.log (U₂ N b : ℝ)) ^ 3)
                  = (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt (η₄ N)) *
                      (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
                      (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ))) *
                      Real.sqrt ((1 + Real.log (U₂ N b : ℝ)) ^ 3) := by ring
              _ ≤ (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt (η₄ N)) *
                      (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
                      (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ))) *
                      Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) :=
                    mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
              _ = (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt (η₄ N)) *
                    (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
                    Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3)) *
                    (((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) := by ring
      _ = (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt (η₄ N)) *
            (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3)) *
            ∑ b ∈ B N, ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * Real.sqrt C_dyad * Real.sqrt (Real.sqrt (η₄ N)) *
            (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3)) *
            (C_box * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_left hmassN (by positivity)
      _ = 2 * Real.sqrt C_dyad * C_box * Real.sqrt (Real.sqrt (η₄ N)) *
            (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A *
            (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) := by ring
  have hregI_le :
      (∑ j ∈ shortModulusFiberSet (B N) (R_scale θ_E N),
        (1 / Real.log
          (((U₂ N (decodeFiberIdx j).1 * V₂ N (decodeFiberIdx j).1 : ℕ)) : ℝ)) *
          bilinearCorrelation
            (shortModulusUFiber (U₁ N) (U₂ N) j)
            (shortModulusVFiber (V₁ N) (V₂ N) j)
            (vaughanAlpha (V₀ N)) (vaughanBeta (U₀ N))
            (fun n => (liouvilleSign (n + 2) : ℝ))) ≤
        (1 / 1000 : ℝ) * twinSieveScale C₂ N +
          2 * Real.sqrt C_dyad * C_box * Real.sqrt (Real.sqrt (η₄ N)) *
            (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A *
            (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
            Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) := by
    have htri :
        (∑ j ∈ shortModulusFiberSet (B N) (R_scale θ_E N),
          (1 / Real.log
            (((U₂ N (decodeFiberIdx j).1 * V₂ N (decodeFiberIdx j).1 : ℕ)) : ℝ)) *
            bilinearCorrelation
              (shortModulusUFiber (U₁ N) (U₂ N) j)
              (shortModulusVFiber (V₁ N) (V₂ N) j)
              (vaughanAlpha (V₀ N)) (vaughanBeta (U₀ N))
              (fun n => (liouvilleSign (n + 2) : ℝ))) ≤
          ∑ j ∈ shortModulusFiberSet (B N) (R_scale θ_E N),
            (1 / Real.log
              (((U₂ N (decodeFiberIdx j).1 * V₂ N (decodeFiberIdx j).1 : ℕ)) : ℝ)) *
              |bilinearCorrelation
                (shortModulusUFiber (U₁ N) (U₂ N) j)
                (shortModulusVFiber (V₁ N) (V₂ N) j)
                (vaughanAlpha (V₀ N)) (vaughanBeta (U₀ N))
                (fun n => (liouvilleSign (n + 2) : ℝ))| := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hb_mem : (decodeFiberIdx j).1 ∈ B N := by
        unfold shortModulusFiberSet at hj
        rcases Finset.mem_image.mp hj with ⟨⟨b, ⟨e, a⟩⟩, hmem, hjeq⟩
        rw [← hjeq, decodeFiberIdx_encodeFiberIdx]
        exact (Finset.mem_sigma.mp hmem).1
      rcases hgeomN (decodeFiberIdx j).1 hb_mem with ⟨hU1, hV2, _, _, _, _⟩
      have hUV_gt1 : 1 < U₂ N (decodeFiberIdx j).1 * V₂ N (decodeFiberIdx j).1 := by
        nlinarith
      have hlog_pos : 0 < Real.log
          (((U₂ N (decodeFiberIdx j).1 * V₂ N (decodeFiberIdx j).1 : ℕ)) : ℝ) :=
        Real.log_pos (by exact_mod_cast hUV_gt1)
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    linarith [htri, hregI_abs, hdiag_lt, hoff_sum_le]
  have hliouv_upper :
      ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) +
          E_disc N + 2 * E_switch N ≤
        (5 / 1000 : ℝ) * twinSieveScale C₂ N := by
    have hcast_sum :
        ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) =
          ∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, (liouvilleSign (p + 2) : ℝ) := by
      push_cast; rfl
    rw [hcast_sum,
      sum_siftedTwinCandidates_liouville_eq_normVonMangoldt_sub_primePowers hDN (Dfn N) N]
    have hpp_neg := (abs_lt.mp hpp_lt).1
    dsimp [Dfn] at honeSided hpp_neg ⊢
    linarith [honeSided, hregI_le, hpp_neg, hbud]
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  have h2T : 2 * ((siftedTriprimeShifts (Dfn N) (Dfn N) N).card : ℝ) ≤
      (4 / (θ_switch - ε)) *
        (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
        twinSieveScale C₂ N + 2 * E_switch N := by
    have hrew :
        2 * ((2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N) =
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N := by ring
    dsimp [Dfn] at hT_hi ⊢
    linarith [hT_hi, hrew]
  have hnet_eps : (9 / 1000 : ℝ) ≤
      (pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) := by
    linarith
  have hmargin_W : (9 / 1000 : ℝ) * twinSieveScale C₂ N ≤
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) -
        (4 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100))) *
        twinSieveScale C₂ N :=
    mul_le_mul_of_nonneg_right hnet_eps hW_nn
  dsimp [Dfn] at hcand_hi h2T ⊢
  linarith

end TruthMines.TwinPrimeParityBarrier
