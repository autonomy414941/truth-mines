module

public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.TwistDensity.Parameters
public import TruthMines.Results.TwistDensity.Power
public import TruthMines.Results.TwistDensity.Bands

/-! # Simultaneous control of the detector and the shifted ordinary polynomial -/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDensity

open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line_re)

open HybridDensity Finset

variable {d : ℕ} {σ p ε : ℝ} {F : Family d}

theorem Plan.test (P : Plan d σ p ε) {u : ArithmeticFunction ℝ} (hu : finiteMean u) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ} {B : Box} {S : Finset Mark},
      1 ≤ T → B.L * B.H ≤ T ^ p → Population B S (T ^ P.δ) →
      K * T ^ target d σ p ε ≤ S.card → ∀ v : ℝ, ∀ {a},
      Block u (T ^ P.z) ((T * (1 + |v|)) ^ P.D) a → ∀ {b : Mark → ℝ},
      (∀ i ∈ S, σ ≤ b i ∧ b i ≤ 1) →
      first S a ((T * (1 + |v|)) ^ P.D) v b ≤ 1 / 8 * S.card * (1 + |v|) ^ (2 * d) := by
  obtain ⟨K,hK,h⟩ := powered P.steps hu P.loss (by norm_num : (0:ℝ) < 1 / 8)
  refine ⟨K,hK,?_⟩
  intro T B S ht hp g hj v a ha b hb
  have hv : 1 ≤ 1 + |v| := by simp
  obtain ⟨hz,_,hc⟩ := P.lengths ht
  obtain ⟨hh,hs⟩ := P.balance ht hv hp
  refine h g hh hs hz hc (one_le_pow₀ hv) ?_ ha v hb
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (P.price ht hv) hK.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hj (by positivity))

def BandControl (P : Plan d σ p ε) (F : Family d) (S : Finset Mark) (T : ℝ) (k : ℕ) : Prop :=
  bandSum S abscissa 0 (remainderCoeff F.a F.b (T ^ P.z)) k (T ^ P.z) (T ^ P.D) ≤
    1 / 8 * S.card ∧
  ∀ v : ℝ, bandSum S (fun _ => σ) v F.a k 1 ((T * (1 + |v|)) ^ P.D) ≤
    ((1 + weightTwo F.a) * (T ^ P.z) ^ 2 * S.card) * (1 + |v|) ^ (2 * d)

theorem Plan.tests (P : Plan d σ p ε) (hf : F.Admissible) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : ℝ} {B : Box} {S : Finset Mark} {k : ℕ},
      Sample F S T σ → B.L * B.H ≤ T ^ p → Population B S (T ^ P.δ) →
      K * T ^ target d σ p ε ≤ S.card → 1 ≤ k → BandControl P F S T k := by
  obtain ⟨K,hK,h⟩ := P.test hf.mean
  obtain ⟨L,hL,l⟩ := P.test (hf.mean.pow (d+1))
  refine ⟨max K L,lt_max_of_lt_left hK,?_⟩
  intro T B S k hs hp g hj hk
  have ht : 1 ≤ T := by linarith [hs.height]
  obtain ⟨hz,hzy,_⟩ := P.lengths ht
  have sub (c : ℝ) (hc : c ≤ max K L) : c * T ^ target d σ p ε ≤ S.card :=
    le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) hj
  constructor
  · have he := l ht hp g (sub L (le_max_right _ _)) 0
      (a := weighted (remainderCoeff F.a F.b (T ^ P.z)) k (T ^ P.z) (T ^ P.D))
    simp only [abs_zero,add_zero,mul_one,one_pow] at he
    unfold bandSum
    simp_rw [weighted_poly _ hk hz hzy]
    simpa only [first,add_zero] using he (detector_block hf hk hz hzy) hs.strip
  intro v
  let Y := (T * (1 + |v|)) ^ P.D
  let a := weighted F.a k 1 Y
  have hv : 1 ≤ (1 + |v|) ^ (2 * d) := one_le_pow₀ (by simp)
  have hy : 1 ≤ Y := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le ht (by simp))
    (by linarith [P.large])
  have ha : Block (absolute F.a) 1 Y a := ordinary_block F hk hy
  have hh := h ht hp g (sub K (le_max_left _ _)) v (ha.high (T ^ P.z))
    (b := fun _ => σ) (fun _ _ => ⟨le_rfl,by linarith [P.upper]⟩)
  let C := weightTwo F.a * (T ^ P.z) ^ 2
  have hw := weightTwo_nonneg F.a
  have hc : 0 ≤ C := by unfold C; positivity
  have he : bandSum S (fun _ => σ) v F.a k 1 Y ≤
      first S (a - trunc a (T ^ P.z)) Y v (fun _ => σ) + S.card * C := by
    unfold bandSum first
    rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [weighted_poly _ hk le_rfl hy, moll_split a _ Y (T ^ P.z)]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (short_bound ha hf _ (by
      rw [line_re]; linarith [P.lower])))
  refine he.trans ((add_le_add hh (le_mul_of_one_le_right
    (by positivity : 0 ≤ (S.card : ℝ) * C) hv)).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold C
  rw [mul_comm (S.card : ℝ), ← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [one_le_pow₀ hz (n := 2)]) (by positivity)

end TruthMines.Results.TwistDensity
