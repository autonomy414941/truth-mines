module

public import TruthMines.Results.TwistDivisors.Contour.Bound

/-! # The two diagonal poles recover the paired Cauchy integral -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open MeasureTheory Arch Boundary.System
open scoped Classical

def pole (h : ℝ) (i : Twist) (z : ℂ) (x : Index) :=
  if i = x.1 then 1 / (z - point h x) else (0 : ℂ)

variable {L : ℕ} {h : ℝ}

lemma pole_test (b : Base L) (i : Twist) {z : ℂ} (hz : z.re ≠ h) :
    Test L (pole h i z) (1 / |z.re - h|) := by
  have hd : 0 < |z.re - h| := abs_pos.mpr (sub_ne_zero.mpr hz)
  constructor
  · rw [continuous_prod_of_discrete_left]
    intro j
    by_cases hij : i = j
    · simp only [pole, point, ite_eq_left hij]
      exact continuous_const.div (continuous_const.sub (pt_cont h)) (gap_ne hz)
    · simp only [pole, ite_eq_right hij]
      exact continuous_const
  · intro x
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (b.one' x))
    rw [pole]
    split
    · rw [norm_div,norm_one]
      exact one_div_le_one_div_of_le hd (gap_le _ h _)
    · rw [norm_zero]; positivity

lemma pair_add {B D : ℝ} {g k : Index → ℂ} (b : Base L) (hg : Test L g B)
    (hk : Test L k D) (V : Profile) :
    pair L V (fun x => g x + k x) = pair L V g + pair L V k := by
  unfold pair
  simp_rw [mul_add]
  rw [integral_add (hg.integrable b V) (hk.integrable b V),mul_add]

lemma Test.add {B D : ℝ} {g k : Index → ℂ} (hg : Test L g B)
    (hk : Test L k D) : Test L (fun x => g x + k x) (B+D) := by
  refine ⟨hg.cont.add hk.cont,fun x => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hg.bound _) (hk.bound _))

lemma pole_value {A : System L h} {F : Frame L h} {V : Profile} (hv : A.Solves F V)
    (i : Twist) {z : ℂ} (hz : z.re ≠ h) :
    pair L V (pole h i z) = A.cauchy F V h i z := by
  rw [pair,split_integral ((pole_test A.base i hz).integrable A.base V),cauchy]
  congr 1
  have he (j : Twist) : ∫ t, amp L V (j,t) * pole h i z (j,t) =
      if i = j then ∫ t : ℝ, A.jump F V i (pt h t) / (z - pt h t) else 0 := by
    by_cases hij : i = j
    · subst j
      simp [pole,point,hv i,div_eq_mul_inv]
    · simp [pole,hij]
  simp_rw [he]
  rw [tsum_ite_eq']

end TruthMines.Results.TwistDivisors.Boundary
