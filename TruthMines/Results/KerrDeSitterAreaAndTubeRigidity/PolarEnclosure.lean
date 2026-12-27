module

public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.CoulombChart
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.WeightedEnclosure
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.RadialEnclosure
import Mathlib.Tactic

/-! # The oriented polar logarithmic derivative, including cells adjacent to the axes -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure

theorem holds_unit {x : ℝ} (h : 0≤x) (u : x≤1) : (⟨0,scale⟩:I).Holds x := by
  change ((0:ℤ):ℝ) ≤ S*x ∧ S*x ≤ (scale:ℝ)
  norm_num [scale]; constructor <;> linarith

theorem not_negative_hi {i : I} {x : ℝ} (h : i.Holds x) (hx : 0≤x) : ¬ i.hi < 0 := by
  have q : (0:ℝ) ≤ i.hi := (mul_nonneg (by norm_num : (0:ℝ)≤S) hx).trans h.2
  exact_mod_cast q.not_gt

theorem not_empty {i : I} {x : ℝ} (h : i.Holds x) : ¬ i.empty = true := I.false_of_empty h

private theorem cutoff {jj yy : I} {j y : ℝ} (hj : jj.Holds j) (hy : yy.Holds y)
    (hp : 0<y) (hu : j/(2*y)≤4) : ¬ 8*yy.hi < jj.lo := by
  have e := (div_le_iff₀ (by linarith : 0<2*y)).1 hu
  have a := hj.1; have b := hy.2
  have hi : (jj.lo:ℝ) ≤ 8*(yy.hi:ℝ) := by linarith
  exact_mod_cast hi.not_gt

theorem polar_interval {jj yy : I} {j y : ℝ} (hj : jj.Holds j) (hy : yy.Holds y)
    (hn : 0≤j) (hp : 0<y) (hu : j/(2*y)≤4) :
    ¬ 8*yy.hi < jj.lo ∧
    (let i : I := ⟨max 0 (jj.lo*scale/(2*yy.hi)),4*scale⟩
     if 0<yy.lo then i.meet (jj.quot (I.smul 2 yy)) else i).Holds (j/(2*y)) := by
  refine ⟨cutoff hj hy hp hu,?_⟩
  have yhi : (0:ℝ)<yy.hi := (mul_pos (by norm_num : (0:ℝ)<S) hp).trans_le hy.2
  have ij : (0:ℤ)<2*yy.hi := by
    have : (0:ℤ)<yy.hi := by exact_mod_cast yhi
    omega
  have den : 0<2*y := by linarith
  have jp := div_nonneg hn den.le
  let i : I := ⟨max 0 (jj.lo*scale/(2*yy.hi)),4*scale⟩
  have hi : i.Holds (j/(2*y)) := by
    constructor
    · change ((max 0 (jj.lo*scale/(2*yy.hi)):ℤ):ℝ) ≤ _
      rw [Int.cast_max, Int.cast_zero, max_le_iff]
      refine ⟨mul_nonneg (by norm_num) jp,?_⟩
      apply (I.le_floor ij).trans
      push_cast
      norm_num [scale]
      apply (div_le_iff₀ (by linarith : (0:ℝ)<2*yy.hi)).2
      have ey : j/(2*y)*(2*y)=j := div_mul_cancel₀ _ den.ne'
      have eg := mul_le_mul_of_nonneg_left hy.2 jp
      nlinarith only [ey,eg,hj.1]
    · change S*(j/(2*y)) ≤ ((4*scale:ℤ):ℝ)
      norm_num [scale]; linarith only [hu]
  change (if 0<yy.lo then i.meet (jj.quot (I.smul 2 yy)) else i).Holds _
  split
  next yp =>
    have iy : 0 < (I.smul 2 yy).lo := by simpa [I.smul] using (show (0:ℤ)<2*yy.lo by omega)
    exact I.holds_meet hi (by simpa using I.holds_quot hj (I.holds_smul hy 2) iy)
  next => exact hi

end TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.Enclosure
