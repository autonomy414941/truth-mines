module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonAdjacent

/-!
# From individual Wilson tests to a common rate on compact coupling sets

The period and the auxiliary law used in finding a certificate can
vary with the coupling. A non-strict certified inequality at each point
is enough. Only continuity of the original finite-volume integrals is
needed. In particular the descent choices need not be continuous.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo

open _root_.MeasureTheory Filter WilsonTransfer
open scoped Topology

theorem continuous_partition (N : ℕ) (L : Fin 4 → ℕ) [∀ i, NeZero (L i)] :
    Continuous (partitionFunction N L) := by
  have h : Continuous (Function.uncurry
      (fun β (x : GaugeConfig N L) => boltzmannWeight β x)) := by
    have hf : Continuous (fun p : ℝ × GaugeConfig N L => p.1 * wilsonAction 1 p.2) :=
      continuous_fst.mul ((continuous_wilsonAction 1).comp continuous_snd)
    convert Real.continuous_exp.comp hf.neg using 1
    funext x
    simp [Function.uncurry, boltzmannWeight, wilsonAction]
  have hi := continuous_parametric_integral_of_continuous
    (μ := configHaar N L) h isCompact_univ
  simp only [setIntegral_univ] at hi
  exact hi

theorem continuous_box (N n a b c : ℕ) [NeZero n] [NeZero a] [NeZero b] [NeZero c] :
    Continuous (fun β => box N β n a b c) := continuous_partition N (Fin.cons n (axes a b c))

theorem continuous_seam (N t : ℕ) [NeZero t] : Continuous (fun β => seam N β t) := by
  exact (((continuous_box N t (2*t) (2*t) (2*t)).pow 2).div
    (continuous_box N (2*t) (2*t) (2*t) (2*t)) fun β =>
      (box_pos _ _ _ _ _ _).ne').log (fun β => (ratio_pos _ _ _ _ _ _).ne')

variable {N L n : ℕ} [NeZero L] [NeZero n] {β q : ℝ} {hβ : 0 ≤ β}

theorem Anchor.short (h : Anchor N hβ L q) (hq : 0 ≤ q) (hn : L ≤ 2*n) :
    ratio N β n L L L ≤ (1+0.6*q^n)^2 := by
  obtain ⟨m, hm, hL, hf⟩ := h
  let : NeZero m := ⟨hm.ne'⟩
  have hmn : m ≤ n := by omega
  have hu : (0.6*q^m)^n ≤ (0.6*q^n)^m := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm m n]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn) (by positivity)
  exact (hf.time hm hmn (Nat.mul_comm n m) (by positivity : 0 ≤ 0.6*q^n) hu).ratio_le

/-- Pointwise eventual propagation with no continuity in the rate. -/
def Propagates (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ M : ℕ, ∀ L : ℕ, [NeZero L] → M ≤ L → Anchor N hβ L q

theorem from_test (hβ : 0 ≤ β) (h : seam N β n ≤ 0.03) : Propagates N hβ := by
  let r : ℝ := 0.0158 / n
  have hn := NeZero.pos n
  have hne : (n:ℝ) ≠ 0 := by positivity
  have hr : 0 < r := by unfold r; positivity
  refine ⟨Real.exp (-r),(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr),
    2*n,fun L _ hL => all_rate hβ h hr.le ?_ hL⟩
  exact (div_mul_cancel₀ _ hne).le

theorem strict_of_propagates (h : Propagates N hβ) :
    ∃ j : ℕ, seam N β (j+1) < 0.03 := by
  obtain ⟨q,hq,hq',M,hM⟩ := h
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  obtain ⟨j,hj,hp⟩ := ((eventually_ge_atTop M).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.01)))).exists
  have hu := (hM (2*(j+1)) (by omega)).short hq (n := j+1) le_rfl
  have hv : q^(j+1) < 0.01 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hq hq'.le (Nat.le_succ j)) hp
  have hw := pow_le_pow_left₀ (by positivity : 0 ≤ 1+0.6*q^(j+1))
    (by linarith only [hv] : 1+0.6*q^(j+1) ≤ 1.006) 2
  refine ⟨j, ?_⟩
  apply (Real.log_lt_iff_lt_exp (ratio_pos _ _ _ _ _ _)).mpr
  exact (hu.trans hw).trans_lt (lt_of_lt_of_le (by norm_num) (Real.add_one_le_exp _))

/-- An upper bound on all needed test periods, without a modulus
of continuity for any auxiliary action or parameter selection. -/
theorem bounded_tests {K : Set ℝ} (hK : IsCompact K)
    (hb : ∀ β ∈ K, 0 ≤ β) (h : ∀ β, ∀ hβ : β ∈ K, Propagates N (hb β hβ)) :
    ∃ M : ℕ, 0 < M ∧ ∀ β ∈ K, ∃ j : ℕ, j+1 ≤ M ∧ seam N β (j+1) < 0.03 := by
  let U (j : ℕ) := {β : ℝ | seam N β (j+1) < 0.03}
  have ho (j : ℕ) : IsOpen (U j) :=
    isOpen_lt (continuous_seam N (j+1)) continuous_const
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U ho (by
    intro β hβ
    exact Set.mem_iUnion.mpr (strict_of_propagates (h β hβ)))
  refine ⟨s.sup id + 1, Nat.succ_pos _, fun β hβ => ?_⟩
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hs hβ)
  obtain ⟨hj',hu⟩ := Set.mem_iUnion.mp hj
  exact ⟨j, Nat.succ_le_succ (Finset.le_sup (f := id) hj'), hu⟩

theorem compact_rate {K : Set ℝ} (hK : IsCompact K)
    (hb : ∀ β ∈ K, 0 ≤ β) (h : ∀ β, ∀ hβ : β ∈ K, Propagates N (hb β hβ)) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℕ, ∀ β, ∀ hβ : β ∈ K, ∀ L : ℕ, [NeZero L] →
      M ≤ L → Anchor N (hb β hβ) L (Real.exp (-r)) := by
  obtain ⟨m,hm,hs⟩ := bounded_tests hK hb h
  let r := (0.0158:ℝ)/m
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, hr, 2*m, ?_⟩
  intro β hβ L _ hL
  obtain ⟨j,hj,hj'⟩ := hs β hβ
  apply all_rate (hb β hβ) hj'.le hr.le _ (by omega)
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hj : (↑(j+1:ℕ):ℝ) ≤ m)
    hr.le).trans_eq (div_mul_cancel₀ _ (by positivity))

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonShapeTwo
