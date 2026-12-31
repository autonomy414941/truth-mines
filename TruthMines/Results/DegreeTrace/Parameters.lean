module

public import TruthMines.Results.DegreeTrace.Testing
public import TruthMines.Results.DegreeTrace.Pigeonhole

/-!
# Balancing moment matching, smoothing and the vertex budget
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace
open scoped Nat

variable {p : Parameter} {i j k l m n N R M r s d t u a b L B : ℕ}
variable {c δ ε E X Y : ℝ} {S T : Finset ℕ} {x y : List ℕ}

def factor (p : Parameter) := 100 + ⌈1600000000 / (rate p * p.d)⌉₊
def chunk (p : Parameter) (s l : ℕ) := factor p * s^6 * l^4
def baseline (p : Parameter) (s l : ℕ) := s * chunk p s l
def stepSize (s l : ℕ) : ℝ := 1/(40000*(s:ℝ)^3*l^2)

lemma factor_large (p : Parameter) : 100 ≤ factor p := Nat.le_add_right _ _

lemma chunk_smooth (p : Parameter) (hs : 1 ≤ s) (hl : 1 ≤ l) :
    Smooth p (chunk p s l) (stepSize s l) := by
  have hp := rate_pos p
  have hd := p.pos
  have hh : 1600000000 ≤ (factor p:ℝ)*(rate p*p.d) := by
    rw [← div_le_iff₀ (by positivity),factor,Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_left (by positivity))
  constructor
  · unfold stepSize; positivity
  calc
    _ = 1600000000*(s:ℝ)^6*l^4 := by unfold stepSize; field_simp; ring
    _ ≤ (factor p:ℝ)*(rate p*p.d)*s^6*l^4 := by gcongr
    _ = (chunk p s l:ℝ)*rate p*p.d := by
      simp only [chunk,Nat.cast_mul,Nat.cast_pow]
      ring
    _ ≤ _ := by unfold variance; gcongr; linarith

lemma width_ge (hs : 1 ≤ s) (hl : 1 ≤ l) : s ≤ width s l := by
  calc
    s ≤ s^2 := by simpa using Nat.pow_le_pow_right hs (by decide : 1 ≤ 2)
    _ ≤ 100*s^2 := Nat.le_mul_of_pos_left _ (by decide)
    _ ≤ _ := Nat.le_mul_of_pos_right _ hl

lemma baseline_ge (p : Parameter) (hs : 1 ≤ s) (hl : 1 ≤ l) :
    width s l ≤ baseline p s l := by
  have hu : l ≤ l^4 := by simpa using Nat.pow_le_pow_right hl (by decide : 1 ≤ 4)
  refine le_trans ?_ (Nat.le_mul_of_pos_left (chunk p s l) hs)
  exact Nat.mul_le_mul (Nat.mul_le_mul (factor_large p)
    (Nat.pow_le_pow_right hs (by decide : 2 ≤ 6))) hu

lemma vertex_budget (p : Parameter) (hs : 1 ≤ s) (hl : 1 ≤ l) :
    width s l * (baseline p s l + width s l) ≤ 200 * factor p * s^9 * l^5 := by
  calc
    _ ≤ width s l * (baseline p s l + baseline p s l) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (baseline_ge p hs hl) _)
    _ = _ := by unfold width baseline chunk; ring

lemma envelope_small (hs : 1 ≤ s) (hl : 1 ≤ l) (hm : m ≤ width s l) :
    envelope (width s l) (stepSize s l) m s ≤ exp (-(s:ℝ)/6) := by
  have hδ : 0 < stepSize s l := by unfold stepSize; positivity
  have hu : 2*(m:ℝ)*width s l*stepSize s l ≤ (s:ℝ)/2 := by
    calc
      _ ≤ 2*(width s l:ℝ)*width s l*stepSize s l := by gcongr
      _ = _ := by
        simp only [width,stepSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
        field_simp
        ring
  have hh : (2:ℝ)^s = exp ((s:ℝ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
  rw [envelope,hh,← exp_sub,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (show 2/3 ≤ log 2 by linarith [log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) s)]

lemma tiny (hs : 100 ≤ s) (ht : (t:ℝ) ≤ exp ((s:ℝ)/12)) :
    t*(2*exp (-(s:ℝ)/6)) < 1/3 := by
  have hu : 100 ≤ (s:ℝ) := by exact_mod_cast hs
  rw [mul_left_comm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht
    (exp_pos _).le) (by norm_num)) ?_
  rw [← exp_add,show (s:ℝ)/12 + -(s:ℝ)/6 = -((s:ℝ)/12) by ring,exp_neg,
    ← div_eq_mul_inv,div_lt_div_iff₀ (exp_pos _) (by norm_num)]
  linarith [add_one_le_exp ((s:ℝ)/12)]

end

end TruthMines.Results.DegreeTrace
