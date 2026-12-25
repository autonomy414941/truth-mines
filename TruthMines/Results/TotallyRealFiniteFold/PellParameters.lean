module

public import TruthMines.Results.TotallyRealFiniteFold.IndexLimit

/-!
# Families of parameters, one per real place

For soundness choose the largest of the distinguished conjugates. For
completeness use powers of a fixed family of expanding elements. The sum
of their squares is simultaneously large at all embeddings.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.TotallyRealFiniteFold

open NumberField Real Filter

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

def Shape (N : ℕ) (v : InfinitePlace K) (a : 𝓞 K) : Prop :=
  (N : ℝ) ≤ ev v a ∧ ∀ w, w ≠ v → |ev w a| ≤ 1 / 8

def scale (A : InfinitePlace K → 𝓞 K) := ∑ v, A v ^ 2

def Threshold (K : Type*) [Field K] [NumberField K] (N : ℕ) : Prop :=
  2 + ((2 : ℝ) ^ places K) ^ 2 ≤ N

omit [IsTotallyReal K] in
lemma Threshold.two {N : ℕ} (h : Threshold K N) : (2 : ℝ) ≤ N := by
  unfold Threshold at h
  nlinarith [sq_nonneg ((2 : ℝ) ^ places K)]

variable {N : ℕ} {a : 𝓞 K} {v : InfinitePlace K}

lemma Shape.tall (ha : Shape N v a) (hn : Threshold K N) : Tall v a :=
  ⟨le_trans hn ha.1, fun w hw => (ha.2 w hw).trans (by norm_num)⟩

lemma Shape.quadruple (ha : Shape N v a) (hn : Threshold K N) : Tall v (4 * a) := by
  constructor
  · rw [map_mul, map_ofNat]
    exact le_trans hn (by linarith [ha.1, hn.two])
  · intro w hw
    rw [map_mul, map_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [ha.2 w hw]

lemma Shape.peak {A : InfinitePlace K → 𝓞 K} (ha : ∀ i, Shape N i (A i))
    (hn : Threshold K N) :
    ∃ v, let M := ev v (A v)
         (N : ℝ) ≤ M ∧ (∀ i w, |ev w (A i)| ≤ M) ∧ ∀ w, ev w (scale A) ≤ places K * M ^ 2 := by
  obtain ⟨v, _, hmax⟩ := Finset.univ.exists_max_image (fun i => ev i (A i)) Finset.univ_nonempty
  have hh (i w : InfinitePlace K) : |ev w (A i)| ≤ ev v (A v) := by
    by_cases hw : w = i
    · subst w
      rw [abs_of_pos (by linarith [(ha i).1, hn.two] : 0 < ev i (A i))]
      exact hmax i (Finset.mem_univ _)
    · exact ((ha i).2 w hw).trans (by linarith [(ha v).1, hn.two])
  refine ⟨v, (ha v).1, hh, fun w => ?_⟩
  rw [scale, map_sum]
  have he (i : InfinitePlace K) : ev w (A i ^ 2) ≤ ev v (A v) ^ 2 := by
    rw [map_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hh i w) 2
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, places] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)

lemma scale_lower {A : InfinitePlace K → 𝓞 K} {x : ℝ} (hx : 0 ≤ x)
    (ha : ∀ v, x ≤ ev v (A v)) (w : InfinitePlace K) : x ^ 2 ≤ ev w (scale A) := by
  rw [scale, map_sum]
  simp only [map_pow]
  exact (pow_le_pow_left₀ hx (ha w) 2).trans
    (Finset.single_le_sum (f := fun i => ev w (A i) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ w))

/-- A fixed pair of total inequalities isolates the large conjugate. -/
theorem shape_test (v : InfinitePlace K) (hn : Threshold K N) :
    ∃ e : 𝓞 K, ∀ a : 𝓞 K, Shape N v a ↔
      Nonneg (e * (a - (N : 𝓞 K))) ∧ Nonneg (e * (64 * a ^ 2 - 1)) := by
  obtain ⟨b, hb, hw⟩ := expanding_element v
  let e := b - 1
  have hp : 0 < ev v e := by simpa [e] using hb
  have hneg (w : InfinitePlace K) (h : w ≠ v) : ev w e < 0 := by
    rw [show e = b - 1 from rfl, map_sub, map_one]
    linarith [(hw w h).2]
  refine ⟨e, fun a => ?_⟩
  constructor
  · intro ha
    constructor
    · intro w
      rw [map_mul, map_sub _ a, map_natCast]
      by_cases h : w = v
      · subst w; exact mul_nonneg hp.le (sub_nonneg.mpr ha.1)
      · exact mul_nonneg_of_nonpos_of_nonpos (hneg w h).le
          (by linarith [(abs_le.mp (ha.2 w h)).2, hn.two])
    · intro w
      rw [map_mul, map_sub _ (64 * a ^ 2), map_mul, map_ofNat, map_pow, map_one]
      by_cases h : w = v
      · subst w; exact mul_nonneg hp.le (by nlinarith [ha.1, hn.two])
      · have hh := pow_le_pow_left₀ (abs_nonneg _) (ha.2 w h) 2
        rw [sq_abs] at hh
        exact mul_nonneg_of_nonpos_of_nonpos (hneg w h).le (by linarith)
  · rintro ⟨h, h'⟩
    constructor
    · have hh := h v
      rw [map_mul, map_sub _ a, map_natCast] at hh
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hp)
    · intro w hne
      have hh := h' w
      rw [map_mul, map_sub _ (64 * a ^ 2), map_mul, map_ofNat, map_pow, map_one] at hh
      have hu := nonpos_of_mul_nonneg_right hh (hneg w hne)
      rw [abs_le]
      constructor <;> nlinarith

private lemma single_base (v : InfinitePlace K) :
    ∃ b : 𝓞 K, exp 1 ≤ ev v b ∧ ∀ w, w ≠ v → |ev w b| ≤ 1 / 8 := by
  obtain ⟨a, ha, hw⟩ := expanding_element v
  obtain ⟨n, hn, hn'⟩ := ((tendsto_pow_atTop_atTop_of_one_lt ha).eventually
    (eventually_ge_atTop (exp 1)) |>.and (eventually_ge_atTop 2)).exists
  refine ⟨a ^ n, by rw [map_pow]; exact hn, fun w h => ?_⟩
  rw [map_pow, abs_pow, abs_of_pos (hw w h).1]
  apply (pow_le_pow_left₀ (hw w h).1.le (hw w h).2.le n).trans
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn').trans (by norm_num)

theorem parameters (K : Type*) [Field K] [NumberField K] [IsTotallyReal K] :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (n N : ℕ), 1 ≤ n → (N : ℝ) ≤ exp n →
      ∃ A : InfinitePlace K → 𝓞 K, (∀ v, Shape N v (A v)) ∧
        (∀ v, ev v (A v) ≤ exp (D * n)) ∧ ∀ w, exp (2 * n) ≤ ev w (scale A) := by
  choose b hb hw using single_base (K := K)
  obtain ⟨D, hd, he⟩ := upper (fun v => ev v (b v))
  refine ⟨D, hd, fun n N hn hN => ?_⟩
  have hh (v : InfinitePlace K) : exp n ≤ ev v (b v ^ n) := by
    rw [map_pow]
    simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (exp_pos _).le (hb v) n
  refine ⟨fun v => b v ^ n, fun v => ⟨hN.trans (hh v), fun w h => ?_⟩, fun v => ?_, fun w => ?_⟩
  · rw [map_pow, abs_pow]
    apply (pow_le_pow_left₀ (abs_nonneg _) (hw v w h) n).trans
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num) hn
  · rw [map_pow, mul_comm D, exp_nat_mul]
    exact pow_le_pow_left₀ ((exp_pos _).le.trans (hb v))
      ((he v).trans (by linarith [add_one_le_exp D])) n
  · rw [two_mul, exp_add, ← sq]
    exact scale_lower (exp_pos _).le hh w

end TruthMines.Results.TotallyRealFiniteFold
