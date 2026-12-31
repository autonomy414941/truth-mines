module

public import TruthMines.Results.CircularTrace.Distance

/-!
# Allowances for the rank and the source gap
-/

@[expose] public section

namespace TruthMines.Results.HyperTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {d n m k : ℕ}
variable {M D R r : ℕ} {S A B L K δ ε : ℝ} {α β z : ℂ}

/-- Log cost of the inverse at product degree M. Each descent has
R times as many factors on a shared mask. -/
def charge (R : ℕ) (S : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d+1, M => M*(M*S^131) + charge R S d (R*M)

/-- Log loss for a normalized distinguishing statistic. -/
def lossAt (R : ℕ) (S : ℝ) : ℕ → ℕ → ℝ
  | 0, M => M
  | d+1, M => M*lossAt R S d (R*M)*S^131 + charge R S (d+1) M

def degree (d : ℕ) := 2*d^2+134*d

namespace Budget

variable (h : Plan p n R M S)
include h

lemma rpos : 1 ≤ R := by
  have hh : (1:ℝ) ≤ R := (one_le_pow₀ (by linarith [h.one] : 1 ≤ 40*S)).trans h.rank
  exact_mod_cast hh

lemma down : Plan p n R (R*M) S :=
  ⟨h.toHorizon,Nat.mul_pos (rpos h) h.positive⟩

lemma further : angular S/M/R = angular S/(↑(R*M:ℕ):ℝ) := by
  rw [Nat.cast_mul]
  have hr : 0 < (R:ℝ) := by exact_mod_cast rpos h
  have hm := h.count_pos
  field_simp

lemma nonnegative (d : ℕ) : 0 ≤ charge R S d M := by
  induction d generalizing M with
  | zero => exact le_rfl
  | succ d ih =>
    rw [charge]
    exact add_nonneg (mul_nonneg (by positivity) (zero_le_one.trans h.one_scale)) (ih (down h))

lemma lower (d : ℕ) : (M:ℝ) ≤ lossAt R S d M ∧ charge R S d M ≤ lossAt R S d M := by
  induction d generalizing M with
  | zero => exact ⟨le_rfl,h.count_pos.le⟩
  | succ d ih =>
    have hh := ((down h).one_count).trans (ih (down h)).1
    have hs := h.pos
    have hm := h.count_pos
    rw [lossAt]
    constructor
    · refine le_trans ?_ (le_add_of_nonneg_right (nonnegative h (d+1)))
      rw [mul_assoc]
      exact le_mul_of_one_le_right hm.le (one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ h.one))
    exact le_add_of_nonneg_left (by positivity)

lemma one (d : ℕ) : 1 ≤ lossAt R S d M := h.one_count.trans (lower h d).1

lemma step (d : ℕ) : lossAt R S (d+1) M ≤ 3*(M*lossAt R S d (R*M)*S^131) := by
  have hi := lower (down h) d
  have hM : (M:ℝ) ≤ lossAt R S d (R*M) :=
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (rpos h))).trans hi.1
  have hs := h.pos
  have hl := one (down h) d
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg M)) (by positivity : 0 ≤ S^131)
  have he : lossAt R S d (R*M) ≤ M*lossAt R S d (R*M)*S^131 :=
    (le_mul_of_one_le_left (by positivity) h.one_count).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h.one))
  rw [lossAt,charge]
  linarith

end Budget

lemma Budget.bound (h : Plan p n R M S) (d : ℕ) :
    lossAt R S d M ≤ (M:ℝ)^(d+1) * S^degree d := by
  induction d generalizing M with
  | zero => simp [degree,lossAt]
  | succ d ih =>
    have hs := h.pos
    have hr : (R:ℝ) ≤ S^4 := by linarith [h.cost_rank]
    have ht := ih (Budget.down h)
    rw [Nat.cast_mul] at ht
    have hi := Budget.one (Budget.down h) d
    refine (Budget.step h d).trans (le_trans (b :=
      S*((M:ℝ)*((S^4*M)^(d+1)*S^degree d)*S^131)) ?_ ?_)
    · gcongr
      · linarith [h.large]
      refine ht.trans ?_
      gcongr
    rw [show degree (d+1) = 1 + (4*(d+1)+degree d+131) by unfold degree; ring,
      pow_add S 1,pow_one,pow_add S (4*(d+1)+degree d) 131,
      pow_add S (4*(d+1)) (degree d),pow_mul,mul_pow,pow_succ (M:ℝ) (d+1)]
    exact le_of_eq (by ring)

end

end TruthMines.Results.HyperTrace
