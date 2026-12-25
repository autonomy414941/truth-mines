module

public import TruthMines.Results.AbcDensity.Slopes

/-!
# Short arcs on the first quadrant of the circle

The determinant of three distinct normalized points is nonzero.
Using the form with diagonal (1,1,−1) makes its square a product
of the three chord lengths squared, divided by four.
-/

@[expose] public section

open Real Finset TruthMines.Core.NumberTheory.AbcCounting TruthMines.Core.NumberTheory.ABC.Effective

noncomputable section

namespace TruthMines.Results.AbcDensity

variable {i j k : RawTriple} {r : ℝ}

def leftRoot (i : RawTriple) := √(i.1:ℝ) / √(i.2.2:ℝ)
def rightRoot (i : RawTriple) := √(i.2.1:ℝ) / √(i.2.2:ℝ)
def angle (i : RawTriple) := leftRoot i - rightRoot i + 1

lemma roots_nonneg (i : RawTriple) : 0 ≤ leftRoot i ∧ 0 ≤ rightRoot i :=
  ⟨by unfold leftRoot; positivity,by unfold rightRoot; positivity⟩

lemma roots_unit (hi : Admissible i) : leftRoot i ^ 2 + rightRoot i ^ 2 = 1 := by
  have hc : (0:ℝ) < i.2.2 := Nat.cast_pos.mpr (sum_pos hi)
  simp only [leftRoot,rightRoot,div_pow,sq_sqrt (Nat.cast_nonneg _),← add_div,
    ← Nat.cast_add,hi.2.2.1,div_self hc.ne']

lemma angle_range (hi : Admissible i) : angle i ∈ Set.Icc (0:ℝ) 2 := by
  obtain ⟨hx,hy⟩ := roots_nonneg i
  have h := roots_unit hi
  unfold angle
  constructor <;> nlinarith only [h,hx,hy,sq_nonneg (leftRoot i),sq_nonneg (rightRoot i),
    sq_nonneg (1-leftRoot i),sq_nonneg (1-rightRoot i)]

lemma angle_control (hi : Admissible i) (hj : Admissible j) (h : |angle i-angle j| ≤ r) :
    |leftRoot i-leftRoot j| ≤ r ∧ |rightRoot i-rightRoot j| ≤ r := by
  obtain ⟨h₁,h₂⟩ := roots_nonneg i
  obtain ⟨h₃,h₄⟩ := roots_nonneg j
  have ha := roots_unit hi
  have hb := roots_unit hj
  unfold angle at h
  rw [abs_le] at h
  rw [abs_le,abs_le]
  rcases le_total (leftRoot i) (leftRoot j) with hl|hl
  · have hr : rightRoot j ≤ rightRoot i :=
      le_of_sq_le_sq (by nlinarith [sq_le_sq₀ h₁ h₃ |>.mpr hl]) h₂
    constructor <;> constructor <;> linarith
  · have hr : rightRoot i ≤ rightRoot j :=
      le_of_sq_le_sq (by nlinarith [sq_le_sq₀ h₃ h₁ |>.mpr hl]) h₄
    constructor <;> constructor <;> linarith

def chord (i j : RawTriple) :=
  1 - (leftRoot i * leftRoot j + rightRoot i * rightRoot j)

def triangle (i j k : RawTriple) :=
  (leftRoot i-leftRoot k) * (rightRoot j-rightRoot k) -
  (leftRoot j-leftRoot k) * (rightRoot i-rightRoot k)

private lemma chord_pos (hi : Admissible i) (hj : Admissible j) (hne : i ≠ j) :
    0 < chord i j := by
  have hx : leftRoot i ≠ leftRoot j := by
    intro he
    have hh := congrArg (fun x : ℝ => x^2) he
    simp only [leftRoot,div_pow,sq_sqrt (Nat.cast_nonneg _)] at hh
    apply hne
    refine frac_inj hi hj ?_
    unfold frac
    have h' : (frac i:ℝ) = (frac j:ℝ) := by simpa only [frac,Rat.cast_div,Rat.cast_natCast] using hh
    exact_mod_cast h'
  unfold chord
  nlinarith only [roots_unit hi,roots_unit hj,sq_pos_of_ne_zero (sub_ne_zero.mpr hx),
    sq_nonneg (rightRoot i-rightRoot j)]

private lemma gram (a b c d e f : ℝ) :
    ((a-e)*(d-f)-(c-e)*(b-f))^2 =
    (a^2+b^2-1)*(c*e+d*f-1)^2 + (c^2+d^2-1)*(a*e+b*f-1)^2 +
    (e^2+f^2-1)*(a*c+b*d-1)^2 - (a^2+b^2-1)*(c^2+d^2-1)*(e^2+f^2-1) +
    2*(1-(a*c+b*d))*(1-(c*e+d*f))*(1-(e*a+f*b)) := by ring

lemma triangle_ne (hi : Admissible i) (hj : Admissible j) (hk : Admissible k)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) : triangle i j k ≠ 0 := by
  have hp := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (chord_pos hi hj hij))
    (chord_pos hj hk hjk)) (chord_pos hk hi hki)
  have he : 0 < (triangle i j k)^2 := by
    unfold triangle
    rw [gram,roots_unit hi,roots_unit hj,roots_unit hk]
    simpa only [sub_self,zero_mul,add_zero,sub_zero,zero_add,chord] using hp
  exact ne_of_apply_ne (fun x : ℝ => x^2) (by simpa using he.ne')

lemma triangle_le (hi : Admissible i) (hj : Admissible j) (hk : Admissible k)
    (hik : |angle i-angle k| ≤ r) (hjk : |angle j-angle k| ≤ r) :
    |triangle i j k| ≤ 2*r^2 := by
  obtain ⟨ha,hb⟩ := angle_control hi hk hik
  obtain ⟨hc,hd⟩ := angle_control hj hk hjk
  have hr := le_trans (abs_nonneg _) ha
  unfold triangle
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul,sq]
  exact add_le_add (mul_le_mul ha hd (abs_nonneg _) hr) (mul_le_mul hc hb (abs_nonneg _) hr)

end TruthMines.Results.AbcDensity
