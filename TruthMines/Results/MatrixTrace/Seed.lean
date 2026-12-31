module

public import TruthMines.Results.MatrixTrace.Column
public import TruthMines.Results.CircularTrace.Distance

/-!
# Separation on the first unequal row
-/

@[expose] public section

namespace TruthMines.Results.MatrixTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace

variable {p : Parameter} {n R d M : ℕ} {S K : ℝ} {x y : Bits}

def initialLoss (R : ℕ) (S : ℝ) := 2*(R*S^131)

lemma inner (h : Horizon p n R S) : Plan p n R R S := by
  have hh : (1:ℝ) ≤ R := (one_le_pow₀ (by linarith [h.one] : 1 ≤ 40*S)).trans h.rank
  exact ⟨h,by exact_mod_cast hh⟩

lemma outer (h : Horizon p n R S) : Plan p n R 1 S := ⟨h,le_rfl⟩

lemma initial_one (h : Horizon p n R S) : 1 ≤ initialLoss R S := by
  unfold initialLoss
  linarith [(inner h).one_scale]

lemma seed (h : Horizon p n R S) (hx : x.length = n) (hy : y.length = n) (hne : x ≠ y) :
    ∃ f, State 0 (angular S/R) R f ∧ (∀ w : Bits, w.length ≤ n → ‖f w‖ ≤ 1) ∧
      exp (-(initialLoss R S)) ≤ ‖f x - f y‖ := by
  have H := inner h
  obtain ⟨f,hf,hg⟩ := H.distinguish le_rfl hx hy hne
  let c : ℂ := exp (-(R*S^131))
  have hc : ‖c‖ = exp (-(R*S^131)) := by
    rw [show c = (exp (-(R*S^131)):ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos _)]
  refine ⟨_,hf.scale (show ‖c‖ ≤ 1 by rw [hc,exp_le_one_iff]; linarith [H.one_scale]),?_,?_⟩
  · intro w hw
    rw [norm_mul,hc]
    have hr : R ≤ R*R := Nat.le_mul_of_pos_right _ H.positive
    have hu := (state_bound hf (H.room_many le_rfl) hr hw).trans H.rank_budget
    exact (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans_eq
      (by rw [← exp_add,neg_add_cancel,exp_zero])
  rw [← mul_sub,norm_mul,hc]
  exact le_trans (by rw [← exp_add,initialLoss,exp_le_exp]; linarith)
    (mul_le_mul_of_nonneg_left hg (exp_pos _).le)

lemma start {ι : Type} [Inhabited ι] [Marks ι] {x y : List ι} {P : MarkOn ι}
    (h : Plan p n R M S) (hp : Pairing x y n d) (hk : 1 ≤ K)
    (hp' : ∀ a δ, Live a δ 1 P) (hu : ∀ i, ‖diff P x y i‖ ≤ 2)
    (hg : exp (-K) ≤ ‖diff P x y d‖) :
    Stage x y n d M (M*K) S (20*log S) := by
  have ht : 160 ≤ 20*log S := by linarith [h.start]
  have hl : 20*log S ≤ 38*S := by linarith [log_le_sub_one_of_pos h.pos,h.pos]
  have ha := h.small (le_refl (20*log S))
  have hs : 1 ≤ 100*S := by linarith [h.large]
  have he := le_mul_of_one_le_left (zero_le_one.trans hs) hk
  have he' := le_mul_of_one_le_right (zero_le_one.trans hk) hs
  refine ⟨le_rfl,hl,1,?_,seed_pivot hp ?_ ?_ (hs.trans he) ?_ ?_ (hp' _ _) hu ?_⟩
  · rw [Nat.cast_one]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 160) ht 3]
  · exact div_pos (exp_pos _) h.count_pos
  · exact (div_le_self (exp_pos _).le h.one_count).trans (ha.trans (by norm_num))
  · have hn : (n:ℝ) ≤ localLength n := by exact_mod_cast Plan.short (le_refl n)
    exact le_trans (by linarith [h.length,Nat.cast_nonneg (α := ℝ) n]) (exp_le_exp.mpr he)
  · have hp := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h.allowance (zero_le_one.trans hk)) h.count_pos.le
    refine le_trans (le_of_eq ?_) (hp.trans_eq (mul_assoc _ _ _).symm)
    rw [div_div_eq_mul_div]
    ring
  exact (exp_le_exp.mpr (neg_le_neg he')).trans hg

end

end TruthMines.Results.MatrixTrace
