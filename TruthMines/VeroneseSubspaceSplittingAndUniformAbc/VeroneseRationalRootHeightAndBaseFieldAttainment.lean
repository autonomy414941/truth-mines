import TruthMines.VeroneseSubspaceSplittingAndUniformAbc.VeroneseSubspaceSplittingObstruction

/-!
# Zero-Loss Veronese Rational-Root Height Bound and Sharp `g(X)`-Adic Attainment Over `K = ℚ(α)`

While `VeroneseSubspaceSplittingObstruction.lean` proved that no single-point Veronese reduction
along `veronesePoint K N p q` over a non-splitting number field `K` can reach Roth's exponent
`2 + ε`, two fundamental structural questions remain on the positive side of Veronese reductions
to `EffectiveSubspaceStatement`:

1. **Hyperplane Degeneracy Elimination Along the Rational Normal Curve
   (`veronese_hyperplane_rational_root_height_le`)**:
   In dimension `N > 2`, `EffectiveSubspaceStatement` does not rule out points directly; instead it
   places `veronesePoint K N p q` inside a proper `K`-hyperplane `y ⬝ᵥ x = 0` of controlled height
   `affineHeight y ≤ 4^N (N + 1)^2 (1 + listHeight L)`. We prove that for **every** number field
   `K`, **every** `N ≥ 1`, **every** nonzero `y : Fin N → K`, and **every** coprime pair
   `(p : ℤ, q : ℕ)` (`0 < q`) satisfying `y ⬝ᵥ veronesePoint K N p q = 0`, local ultrametric
   divisibility at the extremal nonzero coordinates of `y` combined with the global product formula
   on `y_max / q` and `y_min / p` yields the **zero-loss** naive height bound
   `Real.log (max |p| q) ≤ affineHeight y` (with zero `+ log N` archimedean loss and zero
   Roth-lemma hyperplane non-degeneracy induction).

2. **Sharp `g(X)`-Adic Attainment Over the Base Number Field `K = ℚ(α)` (`[K : ℚ] = d`, No `d!`
   Blowup) (`effectiveSubspace_baseField_veronese_liouville_attainment`)**:
   In dimension `N = 2`, evaluating `EffectiveSubspaceStatement` over `K = ℚ(α)` (`[K : ℚ] = d`)
   collapses to exponent `2 d + d / (n + 1)` (twice worse than Liouville's `d`). By factoring
   `f(X) = (X - θ) g(X)` over `K = ℚ(θ)` (`[K : ℚ] = d`), observing that `(α : ℂ)` is a root of
   `g^w` simultaneously at **every** infinite place `w ≠ w₀` of `K`, and deploying the triangular
   `g(X)`-adic Veronese basis `X^{k % (d - 1)} g(X)^{k / (d - 1)}` at all `w ≠ w₀` alongside
   `(X - θ)^k` at `w₀` at dimension `N = m (d - 1)`, we prove conditionally on
   `EffectiveSubspaceStatement` an effective upper bound at exponent
   `2 d (N + 1 / (n + 1)) (N - 1) / (N (2 N - d)) → d` as `(m, n) → ∞` — halving `2 d` down to the
   exact non-splitting capacity barrier `d` of `VeroneseSubspaceSplittingObstruction.lean` when `g`
   remains irreducible over `K = ℚ(α)` (e.g. for `S_d`-extensions), without passing to `Split(f)`.
-/

set_option autoImplicit false

namespace TruthMines.VeroneseSubspaceSplittingAndUniformAbc

open scoped Classical Finset BigOperators NumberField Matrix Polynomial
open TruthMines.MultiCenterPadeDeterminantBarriers

/-! ## Section 1: Zero-Loss Projective Veronese Rational-Root Height Theorem -/

private lemma hasFiniteMulSupport_finiteNorm {K : Type} [Field K] [NumberField K] {N : ℕ}
    {y : Fin N → K} (hy : y ≠ 0) :
    (fun v : NumberField.FinitePlace K => finiteNorm v y).HasFiniteMulSupport := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, y j₀ ≠ 0 := Function.ne_iff.mp hy
  have : Nonempty (Fin N) := ⟨j₀⟩
  let S_bad : Set (NumberField.FinitePlace K) :=
    ⋃ (j : Fin N) (_ : y j ≠ 0),
      Function.mulSupport (fun v : NumberField.FinitePlace K => v (y j))
  have hS_fin : S_bad.Finite :=
    Set.finite_iUnion fun j =>
      Set.finite_iUnion fun hj => NumberField.FinitePlace.hasFiniteMulSupport hj
  refine Set.Finite.subset hS_fin fun v hv => ?_
  rw [Function.mem_mulSupport] at hv
  by_contra hnot
  apply hv
  unfold finiteNorm
  have hv_le1 : ∀ j : Fin N, v (y j) ≤ 1 := by
    intro j
    by_cases hj : y j = 0
    · rw [hj, map_zero]; exact zero_le_one
    · have hvj : v (y j) = 1 := by
        by_contra hne1
        exact hnot (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hne1⟩⟩)
      rw [hvj]
  have hv_j0 : v (y j₀) = 1 := by
    by_contra hne1
    exact hnot (Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr ⟨hj₀, hne1⟩⟩)
  exact le_antisymm (ciSup_le hv_le1) (Finite.le_ciSup_of_le j₀ (by rw [hv_j0]))

lemma relativeLogHeight_ge_one_of_ne_zero {K : Type} [Field K] [NumberField K] {N : ℕ}
    {y : Fin N → K} (hy : y ≠ 0) :
    1 ≤ relativeLogHeight y := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, y j₀ ≠ 0 := Function.ne_iff.mp hy
  have : Nonempty (Fin N) := ⟨j₀⟩
  have hprod :
      (∏ w : NumberField.InfinitePlace K, w (y j₀) ^ w.mult) *
        (∏ᶠ v : NumberField.FinitePlace K, v (y j₀)) = 1 :=
    NumberField.prod_abs_eq_one hj₀
  have hinf_le :
      (∏ w : NumberField.InfinitePlace K, w (y j₀) ^ w.mult) ≤
        ∏ w : NumberField.InfinitePlace K, infiniteNorm w y ^ w.mult := by
    refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) fun w _ => ?_
    exact pow_le_pow_left₀ (apply_nonneg w _) (Finite.le_ciSup_of_le j₀ le_rfl) _
  have hsupp_y := hasFiniteMulSupport_finiteNorm hy
  have hfin_le :
      (∏ᶠ v : NumberField.FinitePlace K, v (y j₀)) ≤
        ∏ᶠ v : NumberField.FinitePlace K, finiteNorm v y :=
    finprod_le_finprod₀ (NumberField.FinitePlace.hasFiniteMulSupport hj₀)
      (fun v => apply_nonneg v _) hsupp_y
      (fun v => Finite.le_ciSup_of_le j₀ le_rfl)
  unfold relativeLogHeight
  rw [← hprod]
  exact mul_le_mul hinf_le hfin_le
    (finprod_nonneg fun v => apply_nonneg v _)
    (Finset.prod_nonneg fun w _ =>
      pow_nonneg (le_trans (apply_nonneg w (y j₀)) (Finite.le_ciSup_of_le j₀ le_rfl)) _)

lemma affineHeight_nonneg_of_ne_zero {K : Type} [Field K] [NumberField K] {N : ℕ}
    {y : Fin N → K} (hy : y ≠ 0) :
    0 ≤ affineHeight y := by
  unfold affineHeight
  exact div_nonneg (Real.log_nonneg (relativeLogHeight_ge_one_of_ne_zero hy)) (Nat.cast_nonneg _)

/-- Helper bound via the product formula: if `z ∈ K \ {0}` and `A > 0` satisfy
`w z ≤ infiniteNorm w y / A` for all `w` and `v z ≤ finiteNorm v y` for all `v`, then
`Real.log A ≤ affineHeight y` (when `y ≠ 0`). -/
private lemma log_le_affineHeight_of_adelic_quotient {K : Type} [Field K] [NumberField K]
    {N : ℕ} {y : Fin N → K} (hy : y ≠ 0) {z : K} (hz : z ≠ 0) {A : ℝ} (hA : 0 < A)
    (hinf : ∀ w : NumberField.InfinitePlace K, w z ≤ infiniteNorm w y / A)
    (hfin : ∀ v : NumberField.FinitePlace K, v z ≤ finiteNorm v y) :
    Real.log A ≤ affineHeight y := by
  obtain ⟨j₀, _⟩ : ∃ j₀ : Fin N, y j₀ ≠ 0 := Function.ne_iff.mp hy
  have : Nonempty (Fin N) := ⟨j₀⟩
  have hprod :
      (∏ w : NumberField.InfinitePlace K, w z ^ w.mult) *
        (∏ᶠ v : NumberField.FinitePlace K, v z) = 1 :=
    NumberField.prod_abs_eq_one hz
  have hinf_prod :
      (∏ w : NumberField.InfinitePlace K, w z ^ w.mult) ≤
        (∏ w : NumberField.InfinitePlace K, infiniteNorm w y ^ w.mult) /
          A ^ (Module.finrank ℚ K) := by
    calc
      (∏ w : NumberField.InfinitePlace K, w z ^ w.mult)
        ≤ ∏ w : NumberField.InfinitePlace K, (infiniteNorm w y / A) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) fun w _ =>
            pow_le_pow_left₀ (apply_nonneg w _) (hinf w) _
      _ = (∏ w : NumberField.InfinitePlace K, infiniteNorm w y ^ w.mult) /
            A ^ (Module.finrank ℚ K) := by
          simp_rw [div_pow]
          rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
            ← NumberField.totalWeight_eq_sum_mult, NumberField.totalWeight_eq_finrank]
  have hsupp_y := hasFiniteMulSupport_finiteNorm hy
  have hfin_prod :
      (∏ᶠ v : NumberField.FinitePlace K, v z) ≤
        ∏ᶠ v : NumberField.FinitePlace K, finiteNorm v y :=
    finprod_le_finprod₀ (NumberField.FinitePlace.hasFiniteMulSupport hz)
      (fun v => apply_nonneg v _) hsupp_y hfin
  have h1_le :
      1 ≤ relativeLogHeight y / A ^ (Module.finrank ℚ K) := by
    unfold relativeLogHeight
    rw [← hprod, mul_div_right_comm]
    exact mul_le_mul hinf_prod hfin_prod
      (finprod_nonneg fun v => apply_nonneg v _)
      (div_nonneg
        (Finset.prod_nonneg fun w _ =>
          pow_nonneg (le_trans (apply_nonneg w (y j₀)) (Finite.le_ciSup_of_le j₀ le_rfl)) _)
        (pow_nonneg hA.le _))
  have hpow_le : A ^ (Module.finrank ℚ K) ≤ relativeLogHeight y :=
    (one_le_div (pow_pos hA _)).mp h1_le
  have hlog := Real.log_le_log (pow_pos hA _) hpow_le
  rw [Real.log_pow] at hlog
  have hd_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))
  unfold affineHeight
  rwa [le_div_iff₀ hd_pos, mul_comm]

/-- Ultrametric finite-sum bound for a `FinitePlace`. -/
private lemma finitePlace_sum_le {K : Type} [Field K] [NumberField K] {ι : Type*}
    (v : NumberField.FinitePlace K) (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using hB
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    refine (NumberField.FinitePlace.add_le v (f a) (∑ x ∈ s, f x)).trans ?_
    exact max_le (hf a (Finset.mem_cons_self a s))
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

/-- **Zero-Loss Projective Veronese Rational-Root Height Bound**:
For every algebraic number field `K`, every Veronese dimension `N ≥ 1`, every nonzero hyperplane
vector `y : Fin N → K`, and every coprime pair `(p : ℤ, q : ℕ)` (`0 < q`) satisfying
`y ⬝ᵥ veronesePoint K N p q = 0`, we have `Real.log (max |p| q) ≤ affineHeight y`. -/
theorem veronese_hyperplane_rational_root_height_le
    {K : Type} [Field K] [NumberField K] {N : ℕ} (_ : 1 ≤ N)
    {y : Fin N → K} (hy : y ≠ 0) {p : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : Nat.Coprime p.natAbs q)
    (horth : y ⬝ᵥ veronesePoint K N p q = 0) :
    Real.log (max (p.natAbs : ℝ) (q : ℝ)) ≤ affineHeight y := by
  by_cases hp0 : p = 0
  · subst hp0
    have hq1 : q = 1 := by simpa using hcop
    subst hq1
    simp only [Int.natAbs_zero, CharP.cast_eq_zero, Nat.cast_one, max_eq_right zero_le_one,
      Real.log_one]
    exact affineHeight_nonneg_of_ne_zero hy
  have hp_pos : (0 : ℝ) < (p.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hp0
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hpK_ne : (p : K) ≠ 0 := Int.cast_ne_zero.mpr hp0
  have hqK_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  -- Non-archimedean coprimality: v p ≤ 1, v q ≤ 1, and v p = 1 ∨ v q = 1
  have hvp_le1 : ∀ v : NumberField.FinitePlace K, v (p : K) ≤ 1 ∧ v (q : K) ≤ 1 ∧
      (v (p : K) = 1 ∨ v (q : K) = 1) := by
    intro v
    have hnat_le : ∀ k : ℕ, v (k : K) ≤ 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        exact (NumberField.FinitePlace.add_le v (k : K) 1).trans (max_le ih (by simp))
    have hint_le : ∀ m : ℤ, v (m : K) ≤ 1 := by
      intro m
      rcases Int.natAbs_eq m with hm | hm
      · rw [hm, Int.cast_natCast]; exact hnat_le m.natAbs
      · rw [hm, Int.cast_neg, Int.cast_natCast, map_neg_eq_map]; exact hnat_le m.natAbs
    have hp1 := hint_le p
    have hq1 := hnat_le q
    have hgcd : Int.gcd p (q : ℤ) = 1 := by simpa [Int.gcd] using hcop
    have hbez : p * Int.gcdA p (q : ℤ) + (q : ℤ) * Int.gcdB p (q : ℤ) = 1 := by
      have h1 := Int.gcd_eq_gcd_ab p (q : ℤ)
      rw [hgcd] at h1
      exact_mod_cast h1.symm
    have hbezK :
        (p : K) * (Int.gcdA p (q : ℤ) : K) + (q : K) * (Int.gcdB p (q : ℤ) : K) = 1 := by
      exact_mod_cast hbez
    have hmax_ge1 : (1 : ℝ) ≤ max (v (p : K)) (v (q : K)) := by
      calc
        (1 : ℝ) = v 1 := (map_one v.val).symm
        _ = v ((p : K) * (Int.gcdA p (q : ℤ) : K) + (q : K) * (Int.gcdB p (q : ℤ) : K)) := by
          rw [hbezK]
        _ ≤ max (v ((p : K) * (Int.gcdA p (q : ℤ) : K)))
                (v ((q : K) * (Int.gcdB p (q : ℤ) : K))) :=
          NumberField.FinitePlace.add_le v _ _
        _ ≤ max (v (p : K)) (v (q : K)) := by
          refine max_le ?_ ?_
          · rw [map_mul]
            exact (mul_le_mul_of_nonneg_left (hint_le _) (apply_nonneg v _)).trans
              (by rw [mul_one]; exact le_max_left _ _)
          · rw [map_mul]
            exact (mul_le_mul_of_nonneg_left (hint_le _) (apply_nonneg v _)).trans
              (by rw [mul_one]; exact le_max_right _ _)
    refine ⟨hp1, hq1, ?_⟩
    rcases max_choice (v (p : K)) (v (q : K)) with hmax | hmax
    · left; linarith
    · right; linarith
  -- Extremal nonzero indices l (min) and m (max) of y
  let S_nz : Finset (Fin N) := Finset.univ.filter (fun j : Fin N => y j ≠ 0)
  have hS_ne : S_nz.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  let m : Fin N := S_nz.max' hS_ne
  let l : Fin N := S_nz.min' hS_ne
  have hym : y m ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hS_ne)).2
  have hyl : y l ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S_nz hS_ne)).2
  have hy_gt_m : ∀ j : Fin N, m < j → y j = 0 := by
    intro j hmj
    by_contra hj_ne
    have hmem : j ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
    exact not_le_of_gt hmj (Finset.le_max' S_nz j hmem)
  have hy_lt_l : ∀ j : Fin N, j < l → y j = 0 := by
    intro j hjl
    by_contra hj_ne
    have hmem : j ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩
    exact not_le_of_gt hjl (Finset.min'_le S_nz j hmem)
  -- Step A: Bound Real.log q ≤ affineHeight y via z_q = y m / (q : K)
  have hlog_q : Real.log (q : ℝ) ≤ affineHeight y := by
    refine log_le_affineHeight_of_adelic_quotient hy (div_ne_zero hym hqK_ne) hq_pos ?_ ?_
    · intro w
      rw [map_div₀]
      have hq_w : w (q : K) = (q : ℝ) := by
        rw [← NumberField.InfinitePlace.norm_embedding_eq w (q : K), map_natCast,
          Complex.norm_natCast]
      rw [hq_w]
      exact div_le_div_of_nonneg_right (Finite.le_ciSup_of_le m le_rfl) hq_pos.le
    · intro v
      have hfin_nn : 0 ≤ finiteNorm v y :=
        le_trans (apply_nonneg v (y m)) (Finite.le_ciSup_of_le m le_rfl)
      obtain ⟨hvp1, hvq1, hchoice⟩ := hvp_le1 v
      rcases hchoice with hvp_eq1 | hvq_eq1
      · -- Case v p = 1: isolate y m * p^m * q^(N - 1 - m) from horth
        have hsum_split :
            y m * ((p : K) ^ (m : ℕ) * (q : K) ^ (N - 1 - (m : ℕ))) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < m),
                y j * ((p : K) ^ (j : ℕ) * (q : K) ^ (N - 1 - (j : ℕ))) = 0 := by
          rw [← horth]
          unfold dotProduct veronesePoint
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => j < m),
            add_comm]
          congr 1
          rw [Finset.sum_eq_single m]
          · intro j hj hne
            have hnot_lt : ¬ j < m := (Finset.mem_filter.mp hj).2
            have hmj : m < j := lt_of_le_of_ne (not_lt.mp hnot_lt) hne.symm
            simp [hy_gt_m j hmj]
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ m, lt_irrefl m⟩) hnot
        have hfactor_q :
            y m * (p : K) ^ (m : ℕ) =
              -(q : K) *
                ∑ j ∈ Finset.univ.filter (fun j : Fin N => j < m),
                  y j * (p : K) ^ (j : ℕ) * (q : K) ^ ((m : ℕ) - 1 - (j : ℕ)) := by
          apply mul_right_cancel₀ (pow_ne_zero (N - 1 - (m : ℕ)) hqK_ne)
          have hlhs :
              y m * (p : K) ^ (m : ℕ) * (q : K) ^ (N - 1 - (m : ℕ)) =
                -(∑ j ∈ Finset.univ.filter (fun j : Fin N => j < m),
                  y j * ((p : K) ^ (j : ℕ) * (q : K) ^ (N - 1 - (j : ℕ)))) := by
            linear_combination hsum_split
          rw [hlhs, ← Finset.sum_neg_distrib, mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : (j : ℕ) < (m : ℕ) := (Finset.mem_filter.mp hj).2
          have hmN : (m : ℕ) < N := m.isLt
          have hexp : N - 1 - (j : ℕ) = ((m : ℕ) - 1 - (j : ℕ)) + 1 + (N - 1 - (m : ℕ)) := by
            omega
          rw [hexp, pow_add, pow_add, pow_one]
          ring
        have hv_ym : v (y m) ≤ v (q : K) * finiteNorm v y := by
          have hv_lhs : v (y m * (p : K) ^ (m : ℕ)) = v (y m) := by
            rw [map_mul, map_pow, hvp_eq1, one_pow, mul_one]
          rw [← hv_lhs, hfactor_q, map_mul, map_neg_eq_map]
          refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg v _)
          refine finitePlace_sum_le v _ _ hfin_nn fun j _ => ?_
          rw [map_mul, map_mul, map_pow, map_pow]
          have h1 : v (y j) ≤ finiteNorm v y := Finite.le_ciSup_of_le j le_rfl
          have h2 : v (p : K) ^ (j : ℕ) ≤ 1 := by
            simpa using pow_le_pow_left₀ (apply_nonneg v _) hvp1 (j : ℕ)
          have h3 : v (q : K) ^ ((m : ℕ) - 1 - (j : ℕ)) ≤ 1 := by
            simpa using pow_le_pow_left₀ (apply_nonneg v _) hvq1 _
          calc
            v (y j) * v (p : K) ^ (j : ℕ) * v (q : K) ^ ((m : ℕ) - 1 - (j : ℕ))
              ≤ (finiteNorm v y * 1) * 1 :=
                mul_le_mul (mul_le_mul h1 h2 (by positivity) hfin_nn) h3
                  (by positivity) (by linarith)
            _ = finiteNorm v y := by ring
        have hvq_pos : 0 < v (q : K) := v.val.pos hqK_ne
        rw [map_div₀, div_le_iff₀ hvq_pos, mul_comm]
        exact hv_ym
      · rw [map_div₀, hvq_eq1, div_one]
        exact Finite.le_ciSup_of_le m le_rfl
  -- Step B: Bound Real.log |p| ≤ affineHeight y via z_p = y l / (p : K)
  have hlog_p : Real.log (p.natAbs : ℝ) ≤ affineHeight y := by
    refine log_le_affineHeight_of_adelic_quotient hy (div_ne_zero hyl hpK_ne) hp_pos ?_ ?_
    · intro w
      rw [map_div₀]
      have hp_w : w (p : K) = (p.natAbs : ℝ) := by
        rw [← NumberField.InfinitePlace.norm_embedding_eq w (p : K), map_intCast,
          Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [hp_w]
      exact div_le_div_of_nonneg_right (Finite.le_ciSup_of_le l le_rfl) hp_pos.le
    · intro v
      have hfin_nn : 0 ≤ finiteNorm v y :=
        le_trans (apply_nonneg v (y l)) (Finite.le_ciSup_of_le l le_rfl)
      obtain ⟨hvp1, hvq1, hchoice⟩ := hvp_le1 v
      rcases hchoice with hvp_eq1 | hvq_eq1
      · rw [map_div₀, hvp_eq1, div_one]
        exact Finite.le_ciSup_of_le l le_rfl
      · -- Case v q = 1: isolate y l * p^l * q^(N - 1 - l) from horth
        have hsum_split :
            y l * ((p : K) ^ (l : ℕ) * (q : K) ^ (N - 1 - (l : ℕ))) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin N => l < j),
                y j * ((p : K) ^ (j : ℕ) * (q : K) ^ (N - 1 - (j : ℕ))) = 0 := by
          rw [← horth]
          unfold dotProduct veronesePoint
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => l < j),
            add_comm]
          congr 1
          rw [Finset.sum_eq_single l]
          · intro j hj hne
            have hnot_lt : ¬ l < j := (Finset.mem_filter.mp hj).2
            have hjl : j < l := lt_of_le_of_ne (not_lt.mp hnot_lt) hne
            simp [hy_lt_l j hjl]
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ l, lt_irrefl l⟩) hnot
        have hfactor_p :
            y l * (q : K) ^ (N - 1 - (l : ℕ)) =
              -(p : K) *
                ∑ j ∈ Finset.univ.filter (fun j : Fin N => l < j),
                  y j * (p : K) ^ ((j : ℕ) - 1 - (l : ℕ)) * (q : K) ^ (N - 1 - (j : ℕ)) := by
          apply mul_right_cancel₀ (pow_ne_zero (l : ℕ) hpK_ne)
          have hlhs :
              y l * (q : K) ^ (N - 1 - (l : ℕ)) * (p : K) ^ (l : ℕ) =
                -(∑ j ∈ Finset.univ.filter (fun j : Fin N => l < j),
                  y j * ((p : K) ^ (j : ℕ) * (q : K) ^ (N - 1 - (j : ℕ)))) := by
            linear_combination hsum_split
          rw [hlhs, ← Finset.sum_neg_distrib, mul_assoc, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hlj : (l : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hj).2
          have hexp : (j : ℕ) = ((j : ℕ) - 1 - (l : ℕ)) + 1 + (l : ℕ) := by omega
          have hp_split :
              (p : K) ^ (j : ℕ) =
                (p : K) ^ ((j : ℕ) - 1 - (l : ℕ)) * (p : K) * (p : K) ^ (l : ℕ) := by
            conv_lhs => rw [hexp]
            rw [pow_add, pow_add, pow_one]
          rw [hp_split]
          ring
        have hv_yl : v (y l) ≤ v (p : K) * finiteNorm v y := by
          have hv_lhs : v (y l * (q : K) ^ (N - 1 - (l : ℕ))) = v (y l) := by
            rw [map_mul, map_pow, hvq_eq1, one_pow, mul_one]
          rw [← hv_lhs, hfactor_p, map_mul, map_neg_eq_map]
          refine mul_le_mul_of_nonneg_left ?_ (apply_nonneg v _)
          refine finitePlace_sum_le v _ _ hfin_nn fun j _ => ?_
          rw [map_mul, map_mul, map_pow, map_pow]
          have h1 : v (y j) ≤ finiteNorm v y := Finite.le_ciSup_of_le j le_rfl
          have h2 : v (p : K) ^ ((j : ℕ) - 1 - (l : ℕ)) ≤ 1 := by
            simpa using pow_le_pow_left₀ (apply_nonneg v _) hvp1 _
          have h3 : v (q : K) ^ (N - 1 - (j : ℕ)) ≤ 1 := by
            simpa using pow_le_pow_left₀ (apply_nonneg v _) hvq1 _
          calc
            v (y j) * v (p : K) ^ ((j : ℕ) - 1 - (l : ℕ)) * v (q : K) ^ (N - 1 - (j : ℕ))
              ≤ (finiteNorm v y * 1) * 1 :=
                mul_le_mul (mul_le_mul h1 h2 (by positivity) hfin_nn) h3
                  (by positivity) (by linarith)
            _ = finiteNorm v y := by ring
        have hvp_pos : 0 < v (p : K) := v.val.pos hpK_ne
        rw [map_div₀, div_le_iff₀ hvp_pos, mul_comm]
        exact hv_yl
  rcases max_choice (p.natAbs : ℝ) (q : ℝ) with hmax | hmax
  · rw [hmax]; exact hlog_p
  · rw [hmax]; exact hlog_q

/-! ## Section 2: Triangular `g(X)`-Adic Veronese Frames and Sharp `K = ℚ(α)` Attainment -/

/-- Coefficient extraction `P ↦ (P.coeff 0, ..., P.coeff (N - 1))` inverse to `veroneseFormPoly`
on polynomials of degree `< N`. -/
noncomputable def polyToVeroneseForm {K : Type*} [Semiring K] (N : ℕ) (P : K[X]) : Fin N → K :=
  fun j => P.coeff (j : ℕ)

lemma veroneseFormPoly_polyToVeroneseForm {K : Type*} [Semiring K] {N : ℕ} {P : K[X]}
    (hdeg : P = 0 ∨ P.natDegree < N) :
    veroneseFormPoly (polyToVeroneseForm N P) = P := by
  ext k
  rw [coeff_veroneseFormPoly]
  split_ifs with hk
  · rfl
  · rcases hdeg with rfl | hlt
    · simp
    · symm
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Any degree-graded family of nonzero polynomials `P : Fin N → K[X]` with `(P k).natDegree = k`
maps under `polyToVeroneseForm N` to a `K`-linearly independent `N`-tuple of forms. -/
theorem linearIndependent_polyToVeroneseForm_of_natDegree
    {K : Type*} [Field K] {N : ℕ} {P : Fin N → K[X]}
    (hP_ne : ∀ k : Fin N, P k ≠ 0)
    (hP_deg : ∀ k : Fin N, (P k).natDegree = (k : ℕ)) :
    LinearIndependent K (fun k : Fin N => polyToVeroneseForm N (P k)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot_all
  push Not at hnot_all
  let S : Finset (Fin N) := Finset.univ.filter (fun k : Fin N => c k ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨k₀, hk₀⟩ := hnot_all
    exact ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
  let k_max : Fin N := S.max' hS_ne
  have hc_max : c k_max ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hc_gt : ∀ k : Fin N, k_max < k → c k = 0 := by
    intro k hk
    by_contra hne
    exact not_le_of_gt hk (Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩))
  have hcoord := congr_fun hc k_max
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    polyToVeroneseForm] at hcoord
  rw [Finset.sum_eq_single k_max] at hcoord
  · have hlead : (P k_max).coeff (k_max : ℕ) ≠ 0 := by
      rw [← hP_deg k_max]
      exact Polynomial.leadingCoeff_ne_zero.mpr (hP_ne k_max)
    exact mul_ne_zero hc_max hlead hcoord
  · intro k _ hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_coeff : (P k).coeff (k_max : ℕ) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP_deg k]; exact hlt)
      simp [hk_coeff]
    · simp [hc_gt k hgt]
  · intro hnot
    exact absurd (Finset.mem_univ k_max) hnot

/-- Exact block-quotient sum `∑_{k=0}^{m * s - 1} (k / s) = s * (m * (m - 1) / 2)`. -/
lemma sum_range_div_mul (m s : ℕ) (hs : 1 ≤ s) :
    2 * ∑ k ∈ Finset.range (m * s), (k / s) = s * m * (m - 1) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hsplit : (m + 1) * s = m * s + s := Nat.succ_mul m s
    rw [hsplit, Finset.sum_range_add, Nat.mul_add, ih]
    have hblock : ∑ x ∈ Finset.range s, ((m * s + x) / s) = s * m := by
      have hterm : ∀ x ∈ Finset.range s, (m * s + x) / s = m := by
        intro x hx
        have hlt : x < s := Finset.mem_range.mp hx
        rw [Nat.mul_comm m s, Nat.mul_add_div hs, Nat.div_eq_zero_iff.mpr (Or.inr hlt), add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hblock]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Upper polynomial evaluation bound on `‖P.eval (z : ℂ)‖` of order `k` when `(X - α)^k ∣ P`. -/
private lemma exists_poly_norm_upper_bound_of_pow_dvd (P : ℂ[X]) (α : ℝ) {k : ℕ}
    (hdvd : (Polynomial.X - Polynomial.C (α : ℂ)) ^ k ∣ P) :
    ∃ C : ℝ, 0 < C ∧
      ∀ z : ℝ, |α - z| ≤ 1 →
        ‖P.eval (z : ℂ)‖ ≤ C * |α - z| ^ k := by
  rcases hdvd with ⟨Q, rfl⟩
  let B : ℝ := |α| + 1
  have hB_pos : 0 < B := by dsimp only [B]; linarith [abs_nonneg α]
  let M_Q : ℝ := (∑ i ∈ Q.support, ‖Q.coeff i‖ * B ^ i) + 1
  have hMQ_pos : 0 < M_Q := by
    have : 0 ≤ ∑ i ∈ Q.support, ‖Q.coeff i‖ * B ^ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg hB_pos.le _)
    linarith
  refine ⟨M_Q, hMQ_pos, ?_⟩
  intro z hz
  have hz_B : ‖(z : ℂ)‖ ≤ B := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have : |z| ≤ |α| + |α - z| := by
      calc
        |z| = |α - (α - z)| := by ring_nf
        _ ≤ |α| + |α - z| := abs_sub _ _
    dsimp only [B]
    linarith
  have hQ_le : ‖Q.eval (z : ℂ)‖ ≤ M_Q := by
    rw [Polynomial.eval_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    have hsum :
        ∑ i ∈ Q.support, ‖Q.coeff i * (z : ℂ) ^ i‖ ≤
          ∑ i ∈ Q.support, ‖Q.coeff i‖ * B ^ i := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_B i) (norm_nonneg _)
    dsimp only [M_Q]
    linarith
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, norm_mul, norm_pow]
  have hdiff : ‖(z : ℂ) - (α : ℂ)‖ = |α - z| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  rw [hdiff, mul_comm]
  exact mul_le_mul_of_nonneg_right hQ_le (pow_nonneg (abs_nonneg _) _)

/-- Combined `2 * N`-element Veronese form family over `K = ℚ(θ)`:
- indices `0 ≤ r < N`: `(X - θ) ^ r` (active at the real root place `w₀`),
- indices `N ≤ r < 2 * N`: `X ^ ((r - N) % s) * g ^ ((r - N) / s)` (active at all `w ≠ w₀`,
  where `s = deg g = d - 1`). -/
noncomputable def baseFieldVeroneseForms {K : Type*} [CommRing K]
    (θ : K) (g : K[X]) (s N : ℕ) : Fin (2 * N) → Fin N → K :=
  fun r =>
    if (r : ℕ) < N then
      polyToVeroneseForm N ((Polynomial.X - Polynomial.C θ) ^ (r : ℕ))
    else
      let k := (r : ℕ) - N
      polyToVeroneseForm N (Polynomial.X ^ (k % s) * g ^ (k / s))

/-- Place-dependent frame selector choosing `(X - θ)^k` at `w₀` and `X^{k % s} g^{k / s}` at all
other infinite places `w ≠ w₀`. -/
noncomputable def baseFieldVeroneseFrame {K : Type} [Field K] [NumberField K]
    (N : ℕ) (w₀ w : NumberField.InfinitePlace K) : Fin N → Fin (2 * N) :=
  if w = w₀ then
    fun k => ⟨(k : ℕ), by omega⟩
  else
    fun k => ⟨N + (k : ℕ), by omega⟩

/-- **Sharp All-Dimension `g(X)`-Adic Attainment Over `K = ℚ(α)` (`[K : ℚ] = d`, No `d!` Blowup)**:
Assuming `EffectiveSubspaceStatement`, for **every** `f : ℤ[X]` irreducible over `ℚ` of degree
`d = f.natDegree ≥ 2`, **every** real root `α ∈ ℝ` of `f` (`Polynomial.aeval α f = 0`), **every**
block multiplier `m ≥ 1` with `2 ≤ m * (d - 1)` (setting Veronese dimension `N = m * (d - 1)`), and
**every** accuracy parameter `n : ℕ`, applying `EffectiveSubspaceStatement` over the degree-`d`
base number field `K = AdjoinRoot (f.map (Int.castRingHom ℚ))` (`[K : ℚ] = d`, avoiding any
splitting-field `d!` degree blowup) yields explicit positive constants `C_height > 0` and
`c_approx > 0` such that **every** coprime pair `(p : ℤ, q : ℕ)` (`0 < q`) with
`C_height < Real.log (max |p| q)` satisfies
`c_approx * (max |p| q) ^ (-(2 * d * (N + 1 / (n + 1)) * (N - 1)) / (N * (2 * N - d))) < |α - p / q|`.

As `(m, n) → ∞` (`N = m (d - 1) → ∞`), the exponent converges from above to `d`, halving the
dimension-`2` exponent `2 d` down to the exact non-splitting capacity threshold `d` of
`VeroneseSubspaceSplittingObstruction.lean` without passing to `SplittingField(f)`. -/
theorem effectiveSubspace_baseField_veronese_liouville_attainment
    (hSub : EffectiveSubspaceStatement)
    (f : ℤ[X]) (hf_deg : 2 ≤ f.natDegree)
    (hf_irr : Irreducible (f.map (Int.castRingHom ℚ)))
    (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (m n : ℕ) (hm : 1 ≤ m) (hN : 2 ≤ m * (f.natDegree - 1)) :
    let d : ℕ := f.natDegree
    let N : ℕ := m * (d - 1)
    ∃ C_height c_approx : ℝ, 0 < C_height ∧ 0 < c_approx ∧
      ∀ {p : ℤ} {q : ℕ}, 0 < q → Nat.Coprime p.natAbs q →
        C_height < Real.log (max (p.natAbs : ℝ) (q : ℝ)) →
        c_approx *
          (max (p.natAbs : ℝ) (q : ℝ)) ^
            (-(2 * (d : ℝ) * ((N : ℝ) + 1 / ((n : ℝ) + 1)) * ((N : ℝ) - 1)) /
              ((N : ℝ) * (2 * (N : ℝ) - (d : ℝ)))) <
          |α - (p : ℝ) / (q : ℝ)| := by
  set d : ℕ := f.natDegree
  set s : ℕ := d - 1
  have hs_pos : 1 ≤ s := by omega
  set N : ℕ := m * s
  have hN1 : 1 ≤ N := by omega
  have h2N_gt_d : d < 2 * N := by
    rcases eq_or_lt_of_le hf_deg with hd2 | hd3
    · have hs1 : s = 1 := by omega
      have hm2 : 2 ≤ m := by
        have hN' : 2 ≤ m * s := hN
        rw [hs1, mul_one] at hN'
        exact hN'
      omega
    · have : 2 * s - d = d - 2 := by omega
      have : s ≤ N := Nat.le_mul_of_pos_left s (by omega)
      omega
  -- Construct the degree-d number field K = AdjoinRoot (f.map (Int.castRingHom ℚ))
  set f_Q : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hf_Q_deg : f_Q.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have : Fact (Irreducible f_Q) := ⟨hf_irr⟩
  let pb := AdjoinRoot.powerBasis hf_irr.ne_zero
  have : FiniteDimensional ℚ (AdjoinRoot f_Q) := pb.finite
  have : CharZero (AdjoinRoot f_Q) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (AdjoinRoot f_Q)).injective
  have : NumberField (AdjoinRoot f_Q) :=
    { to_charZero := inferInstance
      to_finiteDimensional := inferInstance }
  have hfinrank_K : Module.finrank ℚ (AdjoinRoot f_Q) = d := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hf_Q_deg]
  set θ : AdjoinRoot f_Q := AdjoinRoot.root f_Q
  -- Real place w₀ sending θ ↦ (α : ℂ)
  have hf_Q_eval_α : Polynomial.eval₂ (algebraMap ℚ ℂ) (α : ℂ) f_Q = 0 := by
    dsimp only [f_Q]
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = algebraMap ℤ ℂ := by
      ext z; simp
    rw [hcomp]
    have hreal : Polynomial.eval₂ (algebraMap ℤ ℝ) α f = 0 := by
      rwa [← Polynomial.aeval_def]
    have hc := congr_arg (Complex.ofReal : ℝ → ℂ) hreal
    rw [Complex.ofReal_zero] at hc
    rw [← hc]
    have heval_cast :
        ∀ P : ℤ[X],
          Polynomial.eval₂ (algebraMap ℤ ℂ) (α : ℂ) P =
            ((Polynomial.eval₂ (algebraMap ℤ ℝ) α P : ℝ) : ℂ) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Complex.ofReal_add, hp, hq]
      | monomial k a =>
        simp
    exact heval_cast f
  let σ₀ : AdjoinRoot f_Q →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) (α : ℂ) hf_Q_eval_α
  have hσ₀_θ : σ₀ θ = (α : ℂ) := AdjoinRoot.lift_root hf_Q_eval_α
  have hext_emb :
      ∀ {φ₁ φ₂ : AdjoinRoot f_Q →+* ℂ}, φ₁ θ = φ₂ θ → φ₁ = φ₂ := by
    intro φ₁ φ₂ hθ_eq
    let α₁ : AdjoinRoot f_Q →ₐ[ℚ] ℂ :=
      { φ₁ with
        commutes' := fun r =>
          congr_fun (congr_arg DFunLike.coe (ringHom_comp_algebraMap_rat_eq φ₁)) r }
    let α₂ : AdjoinRoot f_Q →ₐ[ℚ] ℂ :=
      { φ₂ with
        commutes' := fun r =>
          congr_fun (congr_arg DFunLike.coe (ringHom_comp_algebraMap_rat_eq φ₂)) r }
    have halg : α₁ = α₂ := by
      apply AdjoinRoot.algHom_ext
      exact hθ_eq
    exact RingHom.ext fun x => congr_arg (fun ψ : AdjoinRoot f_Q →ₐ[ℚ] ℂ => ψ x) halg
  have hσ₀_real : NumberField.ComplexEmbedding.IsReal σ₀ := by
    rw [NumberField.ComplexEmbedding.isReal_iff]
    refine hext_emb ?_
    change star (σ₀ θ) = σ₀ θ
    rw [hσ₀_θ]
    simp
  let w₀ : NumberField.InfinitePlace (AdjoinRoot f_Q) := NumberField.InfinitePlace.mk σ₀
  have hw₀_emb : w₀.embedding = σ₀ :=
    NumberField.InfinitePlace.embedding_mk_eq_of_isReal hσ₀_real
  have hw₀_real : w₀.IsReal := NumberField.InfinitePlace.isReal_mk_iff.mpr hσ₀_real
  have hw₀_mult : w₀.mult = 1 := NumberField.InfinitePlace.mult_isReal ⟨w₀, hw₀_real⟩
  have hw_ne_θ : ∀ w : NumberField.InfinitePlace (AdjoinRoot f_Q),
      w ≠ w₀ → w.embedding θ ≠ (α : ℂ) := by
    intro w hw hEq
    apply hw
    have hemb : w.embedding = σ₀ := hext_emb (hEq.trans hσ₀_θ.symm)
    calc
      w = NumberField.InfinitePlace.mk w.embedding := (NumberField.InfinitePlace.mk_embedding w).symm
      _ = NumberField.InfinitePlace.mk σ₀ := by rw [hemb]
      _ = w₀ := rfl
  -- Factor f_K = (X - C θ) * g in (AdjoinRoot f_Q)[X]
  set f_K : (AdjoinRoot f_Q)[X] := f_Q.map (algebraMap ℚ (AdjoinRoot f_Q))
  have hf_K_ne : f_K ≠ 0 := Polynomial.map_ne_zero hf_irr.ne_zero
  have hf_K_deg : f_K.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ (AdjoinRoot f_Q)).injective, hf_Q_deg]
  have hf_K_root : f_K.IsRoot θ := by
    have halg_of : algebraMap ℚ (AdjoinRoot f_Q) = AdjoinRoot.of f_Q := by
      ext r; simp
    dsimp only [θ, f_K]
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, halg_of, AdjoinRoot.eval₂_root]
  obtain ⟨g, hf_K_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hf_K_root
  have hg_ne : g ≠ 0 := by
    intro h0; apply hf_K_ne; rw [hf_K_fac, h0, mul_zero]
  have hg_deg : g.natDegree = s := by
    have hdeg_mul :=
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero θ) hg_ne
    rw [← hf_K_fac, hf_K_deg, Polynomial.natDegree_X_sub_C] at hdeg_mul
    dsimp only [s]
    omega
  -- At every w ≠ w₀, X - C (α : ℂ) divides g.map w.embedding
  have hg_dvd_at_other :
      ∀ w : NumberField.InfinitePlace (AdjoinRoot f_Q), w ≠ w₀ →
        (Polynomial.X - Polynomial.C (α : ℂ)) ∣ g.map w.embedding := by
    intro w hw
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
    have hmap_fac :
        f_K.map w.embedding =
          (Polynomial.X - Polynomial.C (w.embedding θ)) * g.map w.embedding := by
      rw [hf_K_fac]
      simp
    have hf_eval0 : (f_K.map w.embedding).eval (α : ℂ) = 0 := by
      dsimp only [f_K]
      rw [Polynomial.map_map, ringHom_comp_algebraMap_rat_eq w.embedding, Polynomial.eval_map]
      exact hf_Q_eval_α
    rw [hmap_fac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hf_eval0
    have hsub_ne : (α : ℂ) - w.embedding θ ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (hw_ne_θ w hw))
    exact (mul_eq_zero.mp hf_eval0).resolve_left hsub_ne
  -- Assemble the Veronese form family L and frames (fI, fF)
  let L := baseFieldVeroneseForms θ g s N
  let fI := baseFieldVeroneseFrame N w₀
  let fF : NumberField.FinitePlace (AdjoinRoot f_Q) → Fin N → Fin (2 * N) :=
    fun _ k => ⟨(k : ℕ), by omega⟩
  have hP0_deg : ∀ k : Fin N,
      ((Polynomial.X - Polynomial.C θ) ^ (k : ℕ)) ≠ 0 ∧
        ((Polynomial.X - Polynomial.C θ) ^ (k : ℕ)).natDegree = (k : ℕ) := by
    intro k
    refine ⟨pow_ne_zero _ (Polynomial.X_sub_C_ne_zero θ), ?_⟩
    rw [(Polynomial.monic_X_sub_C θ).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hP1_deg : ∀ k : Fin N,
      (Polynomial.X ^ ((k : ℕ) % s) * g ^ ((k : ℕ) / s)) ≠ 0 ∧
        (Polynomial.X ^ ((k : ℕ) % s) * g ^ ((k : ℕ) / s)).natDegree = (k : ℕ) := by
    intro k
    have h1 : (Polynomial.X : (AdjoinRoot f_Q)[X]) ^ ((k : ℕ) % s) ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    have h2 : g ^ ((k : ℕ) / s) ≠ 0 := pow_ne_zero _ hg_ne
    refine ⟨mul_ne_zero h1 h2, ?_⟩
    rw [Polynomial.natDegree_mul h1 h2, Polynomial.natDegree_X_pow, Polynomial.natDegree_pow,
      hg_deg, Nat.mul_comm ((k : ℕ) / s) s, Nat.add_comm]
    exact Nat.div_add_mod (k : ℕ) s
  have hFrames : Frames L ∅ fI fF := by
    refine ⟨fun w => ?_, fun _ hv => absurd hv (Finset.notMem_empty _)⟩
    dsimp only [fI, baseFieldVeroneseFrame]
    split_ifs with hw
    · have hEq :
          (fun k : Fin N => L ⟨(k : ℕ), by omega⟩) =
            fun k : Fin N =>
              polyToVeroneseForm N ((Polynomial.X - Polynomial.C θ) ^ (k : ℕ)) := by
        funext k
        dsimp only [L, baseFieldVeroneseForms]
        simp only [k.isLt, ↓reduceIte]
      rw [hEq]
      exact linearIndependent_polyToVeroneseForm_of_natDegree
        (fun k => (hP0_deg k).1) (fun k => (hP0_deg k).2)
    · have hEq :
          (fun k : Fin N => L ⟨N + (k : ℕ), by omega⟩) =
            fun k : Fin N =>
              polyToVeroneseForm N
                (Polynomial.X ^ ((k : ℕ) % s) * g ^ ((k : ℕ) / s)) := by
        funext k
        dsimp only [L, baseFieldVeroneseForms]
        have hnot : ¬ (N + (k : ℕ) < N) := by omega
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hEq]
      exact linearIndependent_polyToVeroneseForm_of_natDegree
        (fun k => (hP1_deg k).1) (fun k => (hP1_deg k).2)
  -- Upper bound on each frame polynomial at (z : ℝ) with |α - z| ≤ 1
  have hupper_other :
      ∀ (w : NumberField.InfinitePlace (AdjoinRoot f_Q)) (k : Fin N),
        ∃ C : ℝ, 0 < C ∧
          (w ≠ w₀ → ∀ z : ℝ, |α - z| ≤ 1 →
            ‖(((Polynomial.X ^ ((k : ℕ) % s) * g ^ ((k : ℕ) / s)).map w.embedding)).eval (z : ℂ)‖ ≤
              C * |α - z| ^ ((k : ℕ) / s)) := by
    intro w k
    by_cases hw : w = w₀
    · exact ⟨1, zero_lt_one, fun hne => absurd hw hne⟩
    · have hdvd :
          (Polynomial.X - Polynomial.C (α : ℂ)) ^ ((k : ℕ) / s) ∣
            (Polynomial.X ^ ((k : ℕ) % s) * g ^ ((k : ℕ) / s)).map w.embedding := by
        rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, Polynomial.map_X]
        have hdvd_pow :
            (Polynomial.X - Polynomial.C (α : ℂ)) ^ ((k : ℕ) / s) ∣
              (g.map w.embedding) ^ ((k : ℕ) / s) :=
          pow_dvd_pow_of_dvd (hg_dvd_at_other w hw) ((k : ℕ) / s)
        exact dvd_mul_of_dvd_right hdvd_pow ((Polynomial.X : ℂ[X]) ^ ((k : ℕ) % s))
      obtain ⟨C, hC_pos, hC_bd⟩ :=
        exists_poly_norm_upper_bound_of_pow_dvd _ α hdvd
      exact ⟨C, hC_pos, fun _ => hC_bd⟩
  let C_pair (w : NumberField.InfinitePlace (AdjoinRoot f_Q)) (k : Fin N) : ℝ :=
    max 1 (Classical.choose (hupper_other w k))
  have hC_pair_ge1 : ∀ w k, 1 ≤ C_pair w k := fun _ _ => le_max_left _ _
  let C_prod : ℝ :=
    ∏ w : NumberField.InfinitePlace (AdjoinRoot f_Q),
      (∏ k : Fin N, C_pair w k) ^ w.mult
  have hC_prod_ge1 : 1 ≤ C_prod := by
    dsimp only [C_prod]
    calc
      (1 : ℝ) = ∏ _w : NumberField.InfinitePlace (AdjoinRoot f_Q), (1 : ℝ) := by simp
      _ ≤ ∏ w : NumberField.InfinitePlace (AdjoinRoot f_Q),
            (∏ k : Fin N, C_pair w k) ^ w.mult := by
          refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun w _ => one_le_pow₀ ?_
          calc
            (1 : ℝ) = ∏ _k : Fin N, (1 : ℝ) := by simp
            _ ≤ ∏ k : Fin N, C_pair w k :=
                Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun k _ => hC_pair_ge1 w k
  have hC_prod_pos : 0 < C_prod := lt_of_lt_of_le zero_lt_one hC_prod_ge1
  -- Set C_height larger than both EffectiveSubspace's singleBound threshold and the hyperplane bound
  let H_sub : ℝ :=
    (singleBound N (2 * N) (Module.finrank ℚ (AdjoinRoot f_Q)) n : ℝ) *
      (1 + listHeight L + Real.log |(NumberField.discr (AdjoinRoot f_Q) : ℝ)|)
  let H_hyp : ℝ :=
    (4 : ℝ) ^ N * ((N : ℝ) + 1) ^ 2 * (1 + listHeight L)
  let C_height : ℝ := max 1 (max H_sub H_hyp)
  have hC_height_pos : 0 < C_height := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  -- Set c_approx
  set Ω_att : ℕ := N * (2 * N - d) / 2
  have h2_dvd_Ω : 2 ∣ N * (2 * N - d) := by
    rcases Nat.even_or_odd N with ⟨t, ht⟩ | ⟨t, ht⟩
    · refine ⟨t * (2 * N - d), ?_⟩
      rw [ht]
      ring
    · -- N = 2t + 1 is odd, so s = d - 1 is odd, hence d is even!
      have hs_odd : Odd s := by
        rcases Nat.even_or_odd s with ⟨u, hu⟩ | hodd
        · exfalso
          have hev : Even N := ⟨m * u, by dsimp only [N]; rw [hu]; ring⟩
          have hoddN : Odd N := ⟨t, ht⟩
          exact (Nat.not_even_iff_odd.mpr hoddN) hev
        · exact hodd
      rcases hs_odd with ⟨u, hu⟩
      have hd_eq : d = 2 * (u + 1) := by omega
      refine ⟨N * ((2 * t + 1) - (u + 1)), ?_⟩
      have : 2 * N - d = 2 * ((2 * t + 1) - (u + 1)) := by omega
      rw [this]
      ring
  have hΩ_cast : (Ω_att : ℝ) = (N : ℝ) * (2 * (N : ℝ) - (d : ℝ)) / 2 := by
    have hnat : 2 * Ω_att = N * (2 * N - d) := Nat.mul_div_cancel' h2_dvd_Ω
    have hc := congr_arg (Nat.cast : ℕ → ℝ) hnat
    push_cast at hc
    rw [Nat.cast_sub h2N_gt_d.le] at hc
    push_cast at hc
    linarith
  have hΩ_pos : (0 : ℝ) < (Ω_att : ℝ) := by
    rw [hΩ_cast]
    have h1 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN1)
    have h2 : (0 : ℝ) < 2 * (N : ℝ) - (d : ℝ) := by
      have : (d : ℝ) < 2 * (N : ℝ) := by exact_mod_cast h2N_gt_d
      linarith
    positivity
  let c_approx : ℝ := (1 / 2 : ℝ) * (C_prod⁻¹) ^ (1 / (Ω_att : ℝ))
  refine ⟨C_height, c_approx, hC_height_pos, by positivity, ?_⟩
  intro p q hq hcop hlogM_gt
  by_cases hdist_big : (1 / 2 : ℝ) < |α - (p : ℝ) / (q : ℝ)|
  · -- When |α - p/q| > 1/2, c_approx * M^(-μ) ≤ 1/2 < |α - p/q| directly
    set M : ℝ := max (p.natAbs : ℝ) (q : ℝ)
    have hM_ge1 : 1 ≤ M := le_trans (by exact_mod_cast hq) (le_max_right _ _)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
    have hc_le_half : c_approx ≤ 1 / 2 := by
      dsimp only [c_approx]
      have hinv_le1 : C_prod⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC_prod_ge1
      have hrp_le1 : (C_prod⁻¹) ^ (1 / (Ω_att : ℝ)) ≤ 1 :=
        Real.rpow_le_one (by positivity) hinv_le1 (by positivity)
      linarith
    have hM_rpow_le1 :
        M ^ (-(2 * (d : ℝ) * ((N : ℝ) + 1 / ((n : ℝ) + 1)) * ((N : ℝ) - 1)) /
          ((N : ℝ) * (2 * (N : ℝ) - (d : ℝ)))) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hM_ge1 ?_
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h2Nd_pos : 0 < 2 * (N : ℝ) - (d : ℝ) := by
        have : (d : ℝ) < 2 * (N : ℝ) := by exact_mod_cast h2N_gt_d
        linarith
      have hnum_nn : 0 ≤ 2 * (d : ℝ) * ((N : ℝ) + 1 / ((n : ℝ) + 1)) * ((N : ℝ) - 1) := by
        have hN1_nn : 0 ≤ (N : ℝ) - 1 := by linarith
        exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) hN1_nn
      rw [neg_div]
      exact neg_nonpos.mpr (div_nonneg hnum_nn (by positivity))
    calc
      c_approx * M ^ (-(2 * (d : ℝ) * ((N : ℝ) + 1 / ((n : ℝ) + 1)) * ((N : ℝ) - 1)) /
          ((N : ℝ) * (2 * (N : ℝ) - (d : ℝ))))
        ≤ (1 / 2) * 1 := mul_le_mul hc_le_half hM_rpow_le1 (Real.rpow_nonneg hM_pos.le _) (by norm_num)
      _ = 1 / 2 := mul_one _
      _ < |α - (p : ℝ) / (q : ℝ)| := hdist_big
  -- Now |α - p/q| ≤ 1/2 ≤ 1: prove leftHandSide L ∅ fI fF (veronesePoint ...) ≤ C_prod * |α - p/q| ^ Ω_att
  push Not at hdist_big
  have hdist_le1 : |α - (p : ℝ) / (q : ℝ)| ≤ 1 := hdist_big.trans (by norm_num)
  set x_V := veronesePoint (AdjoinRoot f_Q) N p q
  set M : ℝ := max (p.natAbs : ℝ) (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hM_ge1 : 1 ≤ M := le_trans (by exact_mod_cast hq) (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hq_le_M : (q : ℝ) ≤ M := le_max_right _ _
  have hq_div_M_le1 : ((q : ℝ) / M) ^ (N - 1) ≤ 1 :=
    pow_le_one₀ (by positivity) (div_le_one_of_le₀ hq_le_M hM_pos.le)
  have hqK_ne : (q : AdjoinRoot f_Q) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  -- Bound local product at w₀
  have hplace_w₀ :
      (∏ k : Fin N,
        (w₀ (L (fI w₀ k) ⬝ᵥ x_V) / infiniteNorm w₀ x_V) ^ w₀.mult) ≤
        (∏ k : Fin N, C_pair w₀ k) ^ w₀.mult *
          |α - (p : ℝ) / (q : ℝ)| ^ (N * (N - 1) / 2) := by
    rw [hw₀_mult]
    simp only [pow_one]
    have hfactor0 :
        ∀ k : Fin N,
          w₀ (L (fI w₀ k) ⬝ᵥ x_V) / infiniteNorm w₀ x_V ≤
            C_pair w₀ k * |α - (p : ℝ) / (q : ℝ)| ^ (k : ℕ) := by
      intro k
      have hfI_eq : L (fI w₀ k) =
          polyToVeroneseForm N ((Polynomial.X - Polynomial.C θ) ^ (k : ℕ)) := by
        dsimp only [fI, baseFieldVeroneseFrame, L, baseFieldVeroneseForms]
        simp only [↓reduceIte, k.isLt]
      have hpoly_eq :
          veroneseFormPoly (L (fI w₀ k)) = (Polynomial.X - Polynomial.C θ) ^ (k : ℕ) := by
        rw [hfI_eq]
        exact veroneseFormPoly_polyToVeroneseForm
          (Or.inr (by rw [(hP0_deg k).2]; exact k.isLt))
      rw [dotProduct_veronesePoint_eq_pow_mul_eval hN1 _ p hqK_ne, hpoly_eq, map_mul, map_pow,
        infiniteNorm_veronesePoint_eq hN1 w₀ p hq, mul_div_right_comm, ← div_pow]
      have hq_w₀ : w₀ (q : AdjoinRoot f_Q) = (q : ℝ) := by
        rw [← NumberField.InfinitePlace.norm_embedding_eq w₀ (q : AdjoinRoot f_Q), map_natCast,
          Complex.norm_natCast]
      rw [hq_w₀]
      have heval_w₀ :
          w₀ (((Polynomial.X - Polynomial.C θ) ^ (k : ℕ)).eval ((p : AdjoinRoot f_Q) / (q : AdjoinRoot f_Q))) =
            |α - (p : ℝ) / (q : ℝ)| ^ (k : ℕ) := by
        simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          map_pow]
        congr 1
        rw [← NumberField.InfinitePlace.norm_embedding_eq w₀ _, map_sub, map_div₀,
          map_intCast, map_natCast, hw₀_emb, hσ₀_θ]
        have hc :
            ((p : ℂ) / (q : ℂ)) - (α : ℂ) = ((((p : ℝ) / (q : ℝ)) - α : ℝ) : ℂ) := by
          push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      rw [heval_w₀]
      calc
        ((q : ℝ) / M) ^ (N - 1) * |α - (p : ℝ) / (q : ℝ)| ^ (k : ℕ)
          ≤ 1 * |α - (p : ℝ) / (q : ℝ)| ^ (k : ℕ) :=
            mul_le_mul_of_nonneg_right hq_div_M_le1 (pow_nonneg (abs_nonneg _) _)
        _ ≤ C_pair w₀ k * |α - (p : ℝ) / (q : ℝ)| ^ (k : ℕ) :=
            mul_le_mul_of_nonneg_right (hC_pair_ge1 w₀ k) (pow_nonneg (abs_nonneg _) _)
    have hprod :=
      Finset.prod_le_prod₀ (s := Finset.univ)
        (fun k _ => div_nonneg (apply_nonneg w₀ _) (by rw [infiniteNorm_veronesePoint_eq hN1 w₀ p hq]; positivity))
        (fun k _ => hfactor0 k)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
    have hsum_k : ∑ k : Fin N, (k : ℕ) = N * (N - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
    rwa [hsum_k] at hprod
  -- Bound local product at w ≠ w₀
  have hplace_other :
      ∀ w : NumberField.InfinitePlace (AdjoinRoot f_Q), w ≠ w₀ →
        (∏ k : Fin N,
          (w (L (fI w k) ⬝ᵥ x_V) / infiniteNorm w x_V) ^ w.mult) ≤
          (∏ k : Fin N, C_pair w k) ^ w.mult *
            |α - (p : ℝ) / (q : ℝ)| ^ (w.mult * (s * m * (m - 1) / 2)) := by
    intro w hw
    have hfactor1 :
        ∀ k : Fin N,
          w (L (fI w k) ⬝ᵥ x_V) / infiniteNorm w x_V ≤
            C_pair w k * |α - (p : ℝ) / (q : ℝ)| ^ ((k : ℕ) / s) := by
      intro k
      have hfI_eq : L (fI w k) =
          polyToVeroneseForm N (Polynomial.X ^ ((k : ℕ) % s) * g ^ ((k : ℕ) / s)) := by
        dsimp only [fI, baseFieldVeroneseFrame, L, baseFieldVeroneseForms]
        have hnot : ¬ (N + (k : ℕ) < N) := by omega
        simp only [hw, hnot, ↓reduceIte, Nat.add_sub_cancel_left]
      have hpoly_eq :
          veroneseFormPoly (L (fI w k)) =
            Polynomial.X ^ ((k : ℕ) % s) * g ^ ((k : ℕ) / s) := by
        rw [hfI_eq]
        exact veroneseFormPoly_polyToVeroneseForm
          (Or.inr (by rw [(hP1_deg k).2]; exact k.isLt))
      rw [dotProduct_veronesePoint_eq_pow_mul_eval hN1 _ p hqK_ne, hpoly_eq, map_mul, map_pow,
        infiniteNorm_veronesePoint_eq hN1 w p hq, mul_div_right_comm, ← div_pow]
      have hq_w : w (q : AdjoinRoot f_Q) = (q : ℝ) := by
        rw [← NumberField.InfinitePlace.norm_embedding_eq w (q : AdjoinRoot f_Q), map_natCast,
          Complex.norm_natCast]
      rw [hq_w]
      have hw_eval :
          w ((Polynomial.X ^ ((k : ℕ) % s) * g ^ ((k : ℕ) / s)).eval
              ((p : AdjoinRoot f_Q) / (q : AdjoinRoot f_Q))) =
            ‖(((Polynomial.X ^ ((k : ℕ) % s) * g ^ ((k : ℕ) / s)).map w.embedding)).eval
              (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)‖ := by
        rw [← NumberField.InfinitePlace.norm_embedding_eq w _]
        congr 1
        have hemb_eval :
            ∀ (P : (AdjoinRoot f_Q)[X]) (x : AdjoinRoot f_Q),
              w.embedding (P.eval x) = (P.map w.embedding).eval (w.embedding x) := by
          intro P x
          induction P using Polynomial.induction_on' with
          | add P₁ P₂ ih₁ ih₂ =>
            rw [Polynomial.eval_add, map_add, Polynomial.map_add, Polynomial.eval_add, ih₁, ih₂]
          | monomial j a =>
            rw [Polynomial.eval_monomial, map_mul, map_pow, Polynomial.map_monomial,
              Polynomial.eval_monomial]
        rw [hemb_eval]
        congr 1
        rw [map_div₀, map_intCast, map_natCast]
        push_cast
        rfl
      rw [hw_eval]
      have hspec := (Classical.choose_spec (hupper_other w k)).2 hw ((p : ℝ) / (q : ℝ)) hdist_le1
      have hC_le : Classical.choose (hupper_other w k) ≤ C_pair w k := le_max_right _ _
      calc
        ((q : ℝ) / M) ^ (N - 1) *
            ‖(((Polynomial.X ^ ((k : ℕ) % s) * g ^ ((k : ℕ) / s)).map w.embedding)).eval
              (((p : ℝ) / (q : ℝ) : ℝ) : ℂ)‖
          ≤ 1 * (Classical.choose (hupper_other w k) * |α - (p : ℝ) / (q : ℝ)| ^ ((k : ℕ) / s)) :=
            mul_le_mul hq_div_M_le1 hspec (norm_nonneg _) zero_le_one
        _ ≤ C_pair w k * |α - (p : ℝ) / (q : ℝ)| ^ ((k : ℕ) / s) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right hC_le (pow_nonneg (abs_nonneg _) _)
    have hprod :=
      Finset.prod_le_prod₀ (s := Finset.univ)
        (fun k _ => div_nonneg (apply_nonneg w _) (by rw [infiniteNorm_veronesePoint_eq hN1 w p hq]; positivity))
        (fun k _ => hfactor1 k)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
    have hsum_div : ∑ k : Fin N, ((k : ℕ) / s) = s * m * (m - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i / s)]
      dsimp only [N]
      have h2 := sum_range_div_mul m s hs_pos
      omega
    rw [hsum_div] at hprod
    rw [Finset.prod_pow]
    have hpow := pow_le_pow_left₀
      (Finset.prod_nonneg fun k _ =>
        div_nonneg (apply_nonneg w _) (by rw [infiniteNorm_veronesePoint_eq hN1 w p hq]; positivity))
      hprod w.mult
    rwa [mul_pow, ← pow_mul, Nat.mul_comm _ w.mult] at hpow
  -- Multiply across all infinite places to bound leftHandSide L ∅ fI fF x_V
  have hlhs_le :
      leftHandSide L ∅ fI fF x_V ≤ C_prod * |α - (p : ℝ) / (q : ℝ)| ^ Ω_att := by
    unfold leftHandSide
    simp only [Finset.prod_empty, mul_one]
    let exp_w (w : NumberField.InfinitePlace (AdjoinRoot f_Q)) : ℕ :=
      if w = w₀ then N * (N - 1) / 2 else w.mult * (s * m * (m - 1) / 2)
    have hpw :
        ∀ w : NumberField.InfinitePlace (AdjoinRoot f_Q),
          (∏ k : Fin N, (w (L (fI w k) ⬝ᵥ x_V) / infiniteNorm w x_V) ^ w.mult) ≤
            (∏ k : Fin N, C_pair w k) ^ w.mult *
              |α - (p : ℝ) / (q : ℝ)| ^ (exp_w w) := by
      intro w
      dsimp only [exp_w]
      split_ifs with hw
      · subst hw; exact hplace_w₀
      · exact hplace_other w hw
    have hall :=
      Finset.prod_le_prod₀ (s := Finset.univ)
        (fun w _ => Finset.prod_nonneg fun k _ =>
          pow_nonneg (div_nonneg (apply_nonneg w _)
            (by rw [infiniteNorm_veronesePoint_eq hN1 w p hq]; positivity)) _)
        (fun w _ => hpw w)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hall
    have hsum_exp : ∑ w : NumberField.InfinitePlace (AdjoinRoot f_Q), exp_w w = Ω_att := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀)]
      have herase :
          ∑ w ∈ Finset.univ.erase w₀, exp_w w =
            (∑ w ∈ Finset.univ.erase w₀, w.mult) * (s * m * (m - 1) / 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w hw => ?_
        dsimp only [exp_w]
        have hne : w ≠ w₀ := Finset.ne_of_mem_erase hw
        simp only [hne, ↓reduceIte]
      have hmult_erase : ∑ w ∈ Finset.univ.erase w₀, w.mult = s := by
        have htot : ∑ w : NumberField.InfinitePlace (AdjoinRoot f_Q), w.mult = d := by
          rw [NumberField.InfinitePlace.sum_mult_eq, hfinrank_K]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀), hw₀_mult] at htot
        dsimp only [s]
        omega
      dsimp only [exp_w]
      simp only [↓reduceIte]
      rw [herase, hmult_erase]
      -- N * (N - 1) / 2 + s * (s * m * (m - 1) / 2) = N * (2 * N - d) / 2
      have h2_1 : 2 * (N * (N - 1) / 2) = N * (N - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd
      have h2_2 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
      have h2_sm : 2 * (s * m * (m - 1) / 2) = s * (m * (m - 1)) := by
        have hdvd_sm : 2 ∣ s * m * (m - 1) := by
          rw [mul_assoc]
          exact dvd_mul_of_dvd_right (Nat.even_mul_pred_self m).two_dvd s
        rw [Nat.mul_div_cancel' hdvd_sm, mul_assoc]
      have h2_Ω : 2 * Ω_att = N * (2 * N - d) := Nat.mul_div_cancel' h2_dvd_Ω
      have hN_def : N = m * s := rfl
      have hs_def : d = s + 1 := by omega
      have hlin :
          2 * (N * (N - 1) / 2 + s * (s * m * (m - 1) / 2)) = 2 * Ω_att := by
        rw [Nat.mul_add, h2_1, ← mul_assoc 2 s, Nat.mul_comm 2 s, mul_assoc s 2, h2_sm, h2_Ω]
        -- Compare N * (N - 1) + s * (s * (m * (m - 1))) = N * (2 * N - d) in ℤ
        zify [hN1, hm, h2N_gt_d.le]
        rw [hN_def, hs_def]
        push_cast
        ring
      omega
    rwa [hsum_exp] at hall
  -- Now assume for contradiction that |α - p/q| ≤ c_approx * M ^ (-μ), so EffectiveSubspace triggers!
  by_contra hnot_gt
  push Not at hnot_gt
  set μ_att : ℝ :=
    (2 * (d : ℝ) * ((N : ℝ) + 1 / ((n : ℝ) + 1)) * ((N : ℝ) - 1)) /
      ((N : ℝ) * (2 * (N : ℝ) - (d : ℝ)))
  have hnot_μ : |α - (p : ℝ) / (q : ℝ)| ≤ c_approx * M ^ (-μ_att) := by
    have hexp_eq :
        -(2 * (d : ℝ) * ((m * (d - 1) : ℕ) + 1 / ((n : ℝ) + 1)) * ((m * (d - 1) : ℕ) - 1)) /
            ((m * (d - 1) : ℕ) * (2 * (m * (d - 1) : ℕ) - (d : ℝ))) = -μ_att := by
      dsimp only [μ_att, N, s]
      rw [neg_div]
    rwa [← hexp_eq]
  have hdist_pow :
      C_prod * |α - (p : ℝ) / (q : ℝ)| ^ Ω_att ≤
        Real.exp (-((N : ℝ) + 1 / ((n : ℝ) + 1)) *
          (Module.finrank ℚ (AdjoinRoot f_Q) : ℝ) * affineHeight x_V) := by
    have hrpow_le :
        |α - (p : ℝ) / (q : ℝ)| ^ (Ω_att : ℝ) ≤
          (c_approx * M ^ (-μ_att)) ^ (Ω_att : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hnot_μ hΩ_pos.le
    rw [Real.rpow_natCast] at hrpow_le
    have hc_pow :
        c_approx ^ (Ω_att : ℝ) ≤ C_prod⁻¹ := by
      dsimp only [c_approx]
      rw [Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hΩ_pos.ne', Real.rpow_one]
      have hhalf_le1 : (1 / 2 : ℝ) ^ (Ω_att : ℝ) ≤ 1 :=
        Real.rpow_le_one (by norm_num) (by norm_num) hΩ_pos.le
      nlinarith [inv_pos.mpr hC_prod_pos]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hM_pos.le _),
      ← Real.rpow_mul hM_pos.le] at hrpow_le
    have hmul_C :
        C_prod * |α - (p : ℝ) / (q : ℝ)| ^ Ω_att ≤ M ^ (-μ_att * (Ω_att : ℝ)) := by
      calc
        C_prod * |α - (p : ℝ) / (q : ℝ)| ^ Ω_att
          ≤ C_prod * (c_approx ^ (Ω_att : ℝ) * M ^ (-μ_att * (Ω_att : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow_le hC_prod_pos.le
        _ ≤ C_prod * (C_prod⁻¹ * M ^ (-μ_att * (Ω_att : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hc_pow (Real.rpow_nonneg hM_pos.le _))
              hC_prod_pos.le
        _ = M ^ (-μ_att * (Ω_att : ℝ)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hC_prod_pos.ne', one_mul]
    refine hmul_C.trans (le_of_eq ?_)
    rw [hfinrank_K, affineHeight_veronesePoint_eq hN1 hq hcop, Nat.cast_sub hN1, Nat.cast_one,
      Real.rpow_def_of_pos hM_pos]
    congr 1
    rw [hΩ_cast]
    dsimp only [μ_att]
    have hN_ne : (N : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    have h2Nd_ne : 2 * (N : ℝ) - (d : ℝ) ≠ 0 := by
      have : (d : ℝ) < 2 * (N : ℝ) := by exact_mod_cast h2N_gt_d
      linarith
    field_simp [hN_ne, h2Nd_ne]
    ring
  have hlhs_sub :
      leftHandSide L ∅ fI fF x_V ≤
        Real.exp (-((N : ℝ) + 1 / ((n : ℝ) + 1)) *
          (Module.finrank ℚ (AdjoinRoot f_Q) : ℝ) * affineHeight x_V) :=
    hlhs_le.trans hdist_pow
  have hthresh_sub :
      (singleBound N (2 * N) (Module.finrank ℚ (AdjoinRoot f_Q)) n : ℝ) *
        (1 + listHeight L + Real.log |(NumberField.discr (AdjoinRoot f_Q) : ℝ)| +
          ∑ v ∈ (∅ : Finset (NumberField.FinitePlace (AdjoinRoot f_Q))),
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) <
        affineHeight x_V := by
    simp only [Finset.sum_empty, add_zero]
    rw [affineHeight_veronesePoint_eq hN1 hq hcop]
    have hN_sub_ge1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ N - 1 by omega)
    have hH_le_C : H_sub ≤ C_height := (le_max_left _ _).trans (le_max_right _ _)
    have hlogM_pos : 0 < Real.log M := lt_trans hC_height_pos hlogM_gt
    calc
      H_sub ≤ C_height := hH_le_C
      _ < Real.log M := hlogM_gt
      _ = 1 * Real.log M := (one_mul _).symm
      _ ≤ ((N - 1 : ℕ) : ℝ) * Real.log M :=
          mul_le_mul_of_nonneg_right hN_sub_ge1 hlogM_pos.le
  obtain ⟨y, hy_ne, horth, hy_ht⟩ :=
    hSub N (2 * N) n (AdjoinRoot f_Q) L ∅ fI fF hN hFrames x_V
      (veronesePoint_ne_zero hN1 p hq) hlhs_sub hthresh_sub
  -- Zero-loss rational-root height theorem contradicts C_height < Real.log M!
  have hlogM_le_y : Real.log M ≤ affineHeight y :=
    veronese_hyperplane_rational_root_height_le hN1 hy_ne hq hcop horth
  have hH_hyp_le_C : H_hyp ≤ C_height := (le_max_right _ _).trans (le_max_right _ _)
  linarith

end TruthMines.VeroneseSubspaceSplittingAndUniformAbc
