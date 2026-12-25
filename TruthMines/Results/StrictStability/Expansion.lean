module

public import TruthMines.Results.StrictStability.Accounting

/-! Splitting the score by order. The endpoint term depends only on
the final eight letters. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

def integrated (g : Jet → ℝ) := total (fun a w => g (Jet.mix a w))
def low (s : ℝ) (w : Word) := integrated cubic w * s^3 + integrated quartic w * s^4
def high (s : ℝ) (w : Word) := integrated sextic w * s^6 + integrated octic w * s^8
def rem4 (s : ℝ) (w : Word) := rem8 s w + high s w
def ending (s : ℝ) := scan (fun a w => if 8 ≤ w.length then 0 else average s a w)

theorem score_eq (s : ℝ) (w : Word) :
    energy s w = rem8 s w + low s w + high s w + ending s w := by
  induction w with
  | nil => simp [energy,scan,ending,rem8,low,high,integrated]
  | cons a w ih =>
    unfold energy rem8 low high ending integrated at *
    rw [scan,scan,scan,total_cons,total_cons,total_cons,total_cons,ih]
    by_cases hw : 8 ≤ w.length <;> simp only [full,residual,jetPoly,hw,ite_true,ite_false] <;> ring

theorem ending_append (s : ℝ) (u v : Word) (hv : 8 ≤ v.length) :
    ending s (u++v) = ending s v := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have hh : 8 ≤ (u++v).length := by simp; omega
    change (if 8 ≤ (u++v).length then 0 else average s a (u++v)) + ending s (u++v) = _
    rw [ite_eq_left hh,zero_add,ih]

theorem Control.ending_bound {C s : ℝ} (h : Control C s) (w : Word) :
    |ending s w| ≤ 16*C*s := by
  have hc := h.cpos
  have hs := h.pos
  have aux (v : Word) (hv : v.length ≤ 8) : |ending s v| ≤ 16*C*s := by
    refine (scan_bound _ (2*C*s) ?_ v).trans ?_
    · intro a t
      split
      · rw [abs_zero]; positivity
      exact h.local_bound _ _
    have hl : (v.length:ℝ) ≤ 8 := by exact_mod_cast hv
    nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ C*s by positivity)]
  by_cases hw : w.length ≤ 8
  · exact aux w hw
  have he : (w.drop (w.length-8)).length = 8 := by rw [List.length_drop]; omega
  rw [←List.take_append_drop (w.length-8) w,ending_append _ _ _ he.ge]
  exact aux _ he.le

/-- A common bound for the functions on the finite window space. -/
structure WindowBound (C : ℝ) : Prop where
  pos : 0 < C
  six (a : Bool) (w : Word) (hw : w.length = 8) : |sextic (Jet.mix a w)| ≤ C
  eight (a : Bool) (w : Word) (hw : w.length = 8) : |octic (Jet.mix a w)| ≤ C
  pot (g : Word → ℤ) (hg : g ∈ [pot3,pot4,pot6,pot8]) (w : Word) (hw : w.length ≤ 8) :
    |(g w:ℝ)/8| ≤ C

attribute [local irreducible] Jet.mix sextic octic

theorem windowBound_exists : ∃ C : ℝ, WindowBound C := by
  let f := fun p : Bool × List.Vector Bool 8 =>
    |sextic (Jet.mix p.1 p.2.val)| + |octic (Jet.mix p.1 p.2.val)|
  obtain ⟨A,hA⟩ := (Set.finite_range f).bddAbove
  let g := fun w : Word => |(pot3 w:ℝ)/8| + |(pot4 w:ℝ)/8| +
    |(pot6 w:ℝ)/8| + |(pot8 w:ℝ)/8|
  obtain ⟨B,hB⟩ := ((List.finite_length_le Bool 8).image g).bddAbove
  refine ⟨1 + |A| + |B|,?_⟩
  constructor
  · positivity
  · intro a w hw
    have hh := hA (Set.mem_range_self (f := f) (a,⟨w,hw⟩))
    dsimp only [f] at hh
    linarith [le_abs_self A,abs_nonneg B,abs_nonneg (octic (Jet.mix a w))]
  · intro a w hw
    have hh := hA (Set.mem_range_self (f := f) (a,⟨w,hw⟩))
    dsimp only [f] at hh
    linarith [le_abs_self A,abs_nonneg B,abs_nonneg (sextic (Jet.mix a w))]
  · intro p hp w hw
    have hh : g w ≤ B := hB ⟨w,hw,rfl⟩
    unfold g at hh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl <;>
      linarith [le_abs_self B,abs_nonneg A,abs_nonneg ((pot3 w:ℝ)/8),
        abs_nonneg ((pot4 w:ℝ)/8),abs_nonneg ((pot6 w:ℝ)/8),abs_nonneg ((pot8 w:ℝ)/8)]

theorem integrated_step (f : Jet → ℝ) (u v w : Word) (hv : 8 ≤ v.length) :
    integrated f (u++(v++w)) - integrated f (v++w) =
      integrated f (u++v) - integrated f v := total_step _ u v w hv

theorem low_step (s : ℝ) (u v w : Word) (hv : 8 ≤ v.length) :
    low s (u++(v++w)) - low s (v++w) = low s (u++v) - low s v := by
  unfold low
  linear_combination s^3 * integrated_step cubic u v w hv +
    s^4 * integrated_step quartic u v w hv

theorem high_step (s : ℝ) (u v w : Word) (hv : 8 ≤ v.length) :
    high s (u++(v++w)) - high s (v++w) = high s (u++v) - high s v := by
  unfold high
  linear_combination s^6 * integrated_step sextic u v w hv +
    s^8 * integrated_step octic u v w hv

variable {B C s : ℝ}

theorem Control.high_bound (h : Control C s) (hb : WindowBound B) (w : Word) :
    |high s w| ≤ w.length * (2*B*s^6) := by
  have hs := h.pos
  have hp := hb.pos
  have h₁ := scan_bound _ _ (full_bound _ _ hp.le hb.six) w
  have h₂ := scan_bound _ _ (full_bound _ _ hp.le hb.eight) w
  unfold high
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (pow_pos hs _),abs_of_pos (pow_pos hs _)]
  have he : s^8 ≤ s^6 := pow_le_pow_of_le_one hs.le h.le_one (by decide)
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (mul_le_mul h₂ he (by positivity) (by positivity))).trans ?_
  exact le_of_eq (by ring)

theorem Control.rem4_quasi (h : Control C s) (hb : WindowBound B) :
    Quasi (rem4 s) ((80000000*C + 2048*B)*s^6) := by
  have hs := h.pos
  have hc := h.cpos
  have hp := hb.pos
  have h₁ := (total_quasi _ _ hp.le hb.six).scale (pow_pos hs 6).le
  have h₂ := (total_quasi _ _ hp.le hb.eight).scale (pow_pos hs 8).le
  intro v w
  refine (h.rem_quasi.add (h₁.add h₂) v w).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le h.le_one (by decide : 6 ≤ 8)) hp.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs.le h.le_one (by decide : 6 ≤ 9)) hc.le]

theorem Control.rem4_bound (h : Control C s) (hb : WindowBound B) (w : Word) :
    |rem4 s w| ≤ w.length * ((65537*C+2*B)*s^6) := by
  refine (abs_add_le _ _).trans ((add_le_add (h.rem_bound w) (h.high_bound hb w)).trans ?_)
  have hc := h.cpos
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h.pos.le h.le_one (by decide : 6 ≤ 9))
    (show 0 ≤ (w.length:ℝ)*C by positivity)]

end TruthMines.Results.StrictStability
