module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Real.Pi.Bounds
public import TruthMines.Results.HereditarilyIndecomposableIsometries.Separation

/-!
# An isometry of a hereditarily indecomposable space has finitely many eigenvalues

Suppose the isometry `T` has infinitely many eigenvalues. They accumulate at some unimodular `ω`.
Choose eigenvalues `ω exp (i θ n)` with `θ n → 0` so fast that for every finite sign pattern some
power `m` satisfies `exp (i m θ n) ≈ ±1` with the prescribed signs. The contractions
`(1 + (ω⁻¹ T) ^ m) / 2` then act on the eigenvectors, up to a small error, as the coordinate
projections, which contradicts `IsHereditarilyIndecomposable.false_of_contractions`.
-/

@[expose] public section

open Complex Filter Set Topology

namespace TruthMines.Results.HereditarilyIndecomposableIsometries

theorem norm_exp_I_mul_sub_le (τ e : ℝ) (j : ℤ) :
    ‖exp (I * ((τ + 2 * Real.pi * j + e : ℝ) : ℂ)) - exp (I * (τ : ℂ))‖ ≤ |e| := by
  have h1 : exp (I * ((τ + 2 * Real.pi * j + e : ℝ) : ℂ)) =
      exp (I * (τ : ℂ)) * exp (I * (e : ℂ)) := by
    rw [← exp_add, ← mul_one (exp (I * (τ : ℂ) + I * e)), ← exp_int_mul_two_pi_mul_I j, ← exp_add]
    congr 1
    push_cast
    ring
  have h2 : ‖exp (I * (τ : ℂ))‖ = 1 := norm_exp_I_mul_ofReal τ
  calc ‖exp (I * ((τ + 2 * Real.pi * j + e : ℝ) : ℂ)) - exp (I * (τ : ℂ))‖ =
        ‖exp (I * (τ : ℂ)) * (exp (I * (e : ℂ)) - 1)‖ := by rw [h1, mul_sub, mul_one]
    _ = ‖exp (I * (e : ℂ)) - 1‖ := by rw [norm_mul, h2, one_mul]
    _ ≤ |e| := Real.norm_exp_I_mul_ofReal_sub_one_le

/-- Simultaneous approximation: if the angles `θ n` decrease sufficiently fast, then for every sign
pattern a single power of the numbers `exp (i θ n)` comes close to the prescribed signs. -/
theorem exists_nat_forall_norm_exp_le {θ δ : ℕ → ℝ} (hθ : ∀ n, θ n ≠ 0) (hδ1 : ∀ n, δ n ≤ 1)
    (hle : ∀ n, |θ n| ≤ δ n) (hstep : ∀ n, 8 * |θ (n + 1)| ≤ δ (n + 1) * |θ n|) (p : ℕ → Prop)
    (N : ℕ) : ∃ m : ℕ, ∀ k < N, (p k → ‖exp (I * ((m * θ k : ℝ) : ℂ)) - 1‖ ≤ δ k) ∧
      (¬ p k → ‖exp (I * ((m * θ k : ℝ) : ℂ)) + 1‖ ≤ δ k) := by
  suffices h : ∀ (N : ℕ) (u L : ℝ), 0 ≤ u → 1 ≤ L → (∀ n, N = n + 1 → 8 / |θ n| ≤ L) →
      ∃ m : ℕ, u ≤ m ∧ (m : ℝ) ≤ u + L ∧
        ∀ k < N, (p k → ‖exp (I * ((m * θ k : ℝ) : ℂ)) - 1‖ ≤ δ k) ∧
          (¬ p k → ‖exp (I * ((m * θ k : ℝ) : ℂ)) + 1‖ ≤ δ k) by
    obtain ⟨m, -, -, hm⟩ := h N 0 (1 + ∑ n ∈ Finset.range N, 8 / |θ n|) le_rfl
      (by linarith [Finset.sum_nonneg fun n (_ : n ∈ Finset.range N) =>
        (div_nonneg (by norm_num) (abs_nonneg (θ n)) : (0 : ℝ) ≤ 8 / |θ n|)])
      (fun n hn => by
        have := Finset.single_le_sum (f := fun n => 8 / |θ n|)
          (fun n _ => div_nonneg (by norm_num) (abs_nonneg (θ n)))
          (Finset.mem_range.mpr (show n < N by omega))
        linarith)
    exact ⟨m, hm⟩
  clear N
  intro N
  induction N with
  | zero =>
    intro u L hu hL _
    exact ⟨⌈u⌉₊, Nat.le_ceil u, by linarith [Nat.ceil_lt_add_one hu],
      fun k hk => absurd hk k.not_lt_zero⟩
  | succ N ih =>
    intro u L hu hL hLN
    classical
    have ha : 0 < |θ N| := abs_pos.mpr (hθ N)
    have hπ := Real.pi_pos
    let τ : ℝ := if p N then 0 else Real.pi
    let j : ℤ := ⌈(|θ N| * u - τ) / (2 * Real.pi)⌉
    let t : ℝ := (τ + 2 * Real.pi * j) / |θ N|
    have ht : |θ N| * t = τ + 2 * Real.pi * j := mul_div_cancel₀ _ ha.ne'
    have hj1 : |θ N| * u - τ ≤ 2 * Real.pi * j := by
      have := Int.le_ceil ((|θ N| * u - τ) / (2 * Real.pi))
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have hj2 : 2 * Real.pi * j ≤ |θ N| * u - τ + 2 * Real.pi := by
      have := Int.ceil_lt_add_one ((|θ N| * u - τ) / (2 * Real.pi))
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at this
      linarith
    have hut : u ≤ t := by
      rw [le_div_iff₀ ha]; linarith
    have hδpos : 0 < δ N := ha.trans_le (hle N)
    obtain ⟨m, hm1, hm2, hm⟩ := ih t (δ N / |θ N|) (hu.trans hut)
      (by rw [le_div_iff₀ ha, one_mul]; exact hle N) (fun n hn => by
        subst hn
        rw [div_le_div_iff₀ (abs_pos.mpr (hθ n)) ha]
        exact hstep n)
    have hmu : |θ N| * m - |θ N| * t ≤ δ N := by
      have : (m : ℝ) - t ≤ δ N / |θ N| := by linarith
      rw [le_div_iff₀ ha] at this
      linarith
    have hml : 0 ≤ |θ N| * m - |θ N| * t := by
      have := mul_le_mul_of_nonneg_left hm1 ha.le
      linarith
    refine ⟨m, hut.trans hm1, ?_, fun k hk => ?_⟩
    · have h1 : 8 ≤ L * |θ N| := by
        have := hLN N rfl
        rwa [div_le_iff₀ ha] at this
      have h2 : |θ N| * m ≤ |θ N| * (u + L) := by
        have := Real.pi_lt_d2
        have := hδ1 N
        nlinarith
      exact le_of_mul_le_mul_left h2 ha
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact hm k hk
      · -- the new angle: `m θ k` is within `δ k` of `±(τ + 2 π j)`
        set e : ℝ := |θ k| * m - |θ k| * t with he
        have habs : |e| ≤ δ k := by rw [abs_of_nonneg hml]; exact hmu
        have hm' : |θ k| * m = τ + 2 * Real.pi * j + e := by rw [he, ht]; ring
        have hI : exp (I * (Real.pi : ℂ)) = -1 := by rw [mul_comm]; exact exp_pi_mul_I
        have hI' : exp (I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
          rw [ofReal_neg, mul_neg, exp_neg, hI]; norm_num
        rcases lt_or_gt_of_ne (hθ k) with hneg | hpos
        · have h1 : m * θ k = -τ + 2 * Real.pi * ((-j : ℤ) : ℝ) + -e := by
            rw [abs_of_neg hneg] at hm'
            push_cast
            linarith
          have h2 := norm_exp_I_mul_sub_le (-τ) (-e) (-j)
          rw [← h1, abs_neg] at h2
          refine ⟨fun hp => ?_, fun hp => ?_⟩
          · have h3 : τ = 0 := ite_eq_left hp
            rw [h3] at h2
            simpa using h2.trans habs
          · have h3 : τ = Real.pi := ite_eq_right hp
            rw [h3, hI', sub_neg_eq_add] at h2
            exact h2.trans habs
        · have h1 : m * θ k = τ + 2 * Real.pi * j + e := by
            rw [abs_of_pos hpos] at hm'
            linarith
          have h2 := norm_exp_I_mul_sub_le τ e j
          rw [← h1] at h2
          refine ⟨fun hp => ?_, fun hp => ?_⟩
          · have h3 : τ = 0 := ite_eq_left hp
            rw [h3] at h2
            simpa using h2.trans habs
          · have h3 : τ = Real.pi := ite_eq_right hp
            rw [h3, hI, sub_neg_eq_add] at h2
            exact h2.trans habs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem sum_quarter_pow_le (s : Finset ℕ) : ∑ j ∈ s, (1 / 4 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
  have h1 : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / 4 : ℝ) ^ (j + 1) = (1 - (1 / 4) ^ N) / 3 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have h2 : s ⊆ Finset.range (s.sup id + 1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  calc ∑ j ∈ s, (1 / 4 : ℝ) ^ (j + 1) ≤ ∑ j ∈ Finset.range (s.sup id + 1), (1 / 4 : ℝ) ^ (j + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg h2 fun _ _ _ => by positivity
    _ ≤ 1 / 2 := by
        rw [h1]
        have : (0 : ℝ) ≤ (1 / 4) ^ (s.sup id + 1) := by positivity
        linarith

theorem isometry_pow_apply_of_eigenvector (T : X ≃ₗᵢ[ℂ] X) {x : X} {μ : ℂ} (h : T x = μ • x)
    (m : ℕ) : (T ^ m) x = μ ^ m • x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change T ((T ^ m) x) = _
    rw [ih, map_smul, h, smul_smul, pow_succ]

/-- A surjective linear isometry of a hereditarily indecomposable space has finitely many
eigenvalues. -/
theorem IsHereditarilyIndecomposable.finite_eigenvalues [CompleteSpace X]
    (hX : IsHereditarilyIndecomposable X) (T : X ≃ₗᵢ[ℂ] X) :
    {μ : ℂ | ∃ x : X, x ≠ 0 ∧ T x = μ • x}.Finite := by
  by_contra hinf
  have hcirc : {μ : ℂ | ∃ x : X, x ≠ 0 ∧ T x = μ • x} ⊆ Metric.sphere (0 : ℂ) 1 := by
    rintro μ ⟨x, hx, hTx⟩
    have h1 : ‖μ‖ * ‖x‖ = 1 * ‖x‖ := by rw [← norm_smul, ← hTx, T.norm_map, one_mul]
    rw [mem_sphere_zero_iff_norm]
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) h1
  obtain ⟨ω, hω, hacc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_sphere (0 : ℂ) 1) hcirc
  rw [mem_sphere_zero_iff_norm] at hω
  have hω0 : ω ≠ 0 := fun h => by simp [h] at hω
  -- eigenvalues `ω exp (i θ)` with arbitrarily small `θ ≠ 0`
  let S := {θ : ℝ // θ ≠ 0 ∧ ∃ x : X, ‖x‖ = 1 ∧ T x = (ω * exp (I * θ)) • x}
  have hS : ∀ η : ℝ, 0 < η → ∃ θ : S, |θ.1| < η := by
    intro η hη
    have hcont : ContinuousAt (fun μ : ℂ => arg (μ / ω)) ω := by
      have h1 : ContinuousAt arg (ω / ω) := by
        rw [div_self hω0]; exact continuousAt_arg one_mem_slitPlane
      exact ContinuousAt.comp (f := fun μ : ℂ => μ / ω) h1 (by fun_prop)
    have hU : {μ : ℂ | |arg (μ / ω)| < η} ∈ 𝓝 ω := by
      have h1 := hcont.eventually (Metric.ball_mem_nhds (arg (ω / ω)) hη)
      filter_upwards [h1] with μ hμ
      rw [div_self hω0, arg_one, dist_zero_right, Real.norm_eq_abs] at hμ
      exact hμ
    obtain ⟨μ, ⟨hμU, x, hx, hTx⟩, hμω⟩ := accPt_iff_nhds.mp hacc _ hU
    have hμ1 : ‖μ‖ = 1 := by
      simpa using hcirc ⟨x, hx, hTx⟩
    have hexp : ω * exp (I * (arg (μ / ω) : ℂ)) = μ := by
      have h1 := norm_mul_exp_arg_mul_I (μ / ω)
      rw [norm_div, hμ1, hω, div_one, ofReal_one, one_mul, mul_comm] at h1
      rw [h1, mul_div_cancel₀ _ hω0]
    refine ⟨⟨arg (μ / ω), fun h0 => hμω ?_, ((‖x‖⁻¹ : ℝ) : ℂ) • x, ?_, ?_⟩, hμU⟩
    · rw [h0] at hexp; simpa using hexp.symm
    · rw [norm_smul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
    · rw [hexp, map_smul, hTx, smul_comm]
  choose g hg using hS
  let δ : ℕ → ℝ := fun n => (1 / 4) ^ (n + 1)
  have hδ : ∀ n, 0 < δ n := fun n => by positivity
  have hpos : ∀ (n : ℕ) (θ : S), 0 < min (δ n) (δ n * |θ.1| / 8) := fun n θ => by
    have := abs_pos.mpr θ.2.1
    have := hδ n
    positivity
  let f : ℕ → S := fun n => Nat.rec (g (δ 0) (hδ 0)) (fun n θ => g _ (hpos (n + 1) θ)) n
  have hf : ∀ n, |(f (n + 1)).1| < min (δ (n + 1)) (δ (n + 1) * |(f n).1| / 8) := fun n =>
    hg _ (hpos (n + 1) (f n))
  have hle : ∀ n, |(f n).1| ≤ δ n := fun n => by
    cases n with
    | zero => exact (hg _ (hδ 0)).le
    | succ n => exact ((hf n).trans_le (min_le_left _ _)).le
  have hstep : ∀ n, 8 * |(f (n + 1)).1| ≤ δ (n + 1) * |(f n).1| := fun n => by
    have := (hf n).trans_le (min_le_right _ _)
    linarith
  choose x hx hTx using fun n => (f n).2.2
  refine hX.false_of_contractions x hx δ sum_quarter_pow_le fun s p => ?_
  obtain ⟨m, hm⟩ := exists_nat_forall_norm_exp_le (fun n => (f n).2.1)
    (fun n => pow_le_one₀ (by norm_num) (by norm_num)) hle hstep p (s.sup id + 1)
  let Φ : X →L[ℂ] X := (1 / 2 : ℂ) • (1 + (ω⁻¹ ^ m) • ((T ^ m : X ≃ₗᵢ[ℂ] X) : X →L[ℂ] X))
  have hΦ : ∀ y, Φ y = (1 / 2 : ℂ) • (y + ω⁻¹ ^ m • (T ^ m) y) := fun y => rfl
  have hω' : ‖ω⁻¹ ^ m‖ = 1 := by rw [norm_pow, norm_inv, hω, inv_one, one_pow]
  have hΦx : ∀ j, Φ (x j) = ((1 / 2 : ℂ) * (1 + exp (I * ((m * (f j).1 : ℝ) : ℂ)))) • x j := by
    intro j
    have h1 : ω⁻¹ ^ m * (ω * exp (I * ((f j).1 : ℂ))) ^ m = exp (I * ((m * (f j).1 : ℝ) : ℂ)) := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hω0, one_pow, one_mul, ← exp_nat_mul]
      congr 1; push_cast; ring
    rw [hΦ, isometry_pow_apply_of_eigenvector T (hTx j), smul_smul, h1, mul_smul, add_smul,
      one_smul]
  refine ⟨Φ, fun y => ?_, fun j hj => ?_⟩
  · rw [hΦ, norm_smul]
    have h1 : ‖y + ω⁻¹ ^ m • (T ^ m) y‖ ≤ ‖y‖ + ‖y‖ := by
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, hω', one_mul, LinearIsometryEquiv.norm_map]
    have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h2]; linarith
  · obtain ⟨h1, h2⟩ := hm j (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · have h4 : Φ (x j) - x j =
          ((1 / 2 : ℂ) * (exp (I * ((m * (f j).1 : ℝ) : ℂ)) - 1)) • x j := by
        rw [hΦx]; module
      rw [h4, norm_smul, hx, mul_one, norm_mul, h3]
      linarith [h1 hp, hδ j]
    · rw [hΦx, norm_smul, hx, mul_one, norm_mul, h3, add_comm]
      linarith [h2 hp, hδ j]

end TruthMines.Results.HereditarilyIndecomposableIsometries
