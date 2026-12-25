module

public import TruthMines.Results.StrictStability.Faults

/-! Summing the local certificate. The four potentials telescope, with
two endpoint values independent of interval length. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

def stateCost (g : Word → ℤ) (w : Word) := (g (w.take 8) : ℝ) / 8
def deltaCost (g : Word → ℤ) (a : Bool) (w : Word) := stateCost g w - stateCost g (a::w)

theorem cost_step (g : Word → ℤ) (a : Bool) (w : Word) (hw : 8 ≤ w.length) :
    total (deltaCost g) (a::w) + stateCost g (a::w) =
      total (deltaCost g) w + stateCost g w := by
  rw [total_cons,full,ite_eq_left hw]
  simp [deltaCost,stateCost,List.take_take]
  ring

theorem short_total (f : Bool → Word → ℝ) (w : Word) (hw : w.length ≤ 8) :
    total f w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons] at hw
    rw [total_cons,full,ite_eq_right (by omega),ih (by omega),zero_add]

theorem WindowBound.telescope {B : ℝ} (hb : WindowBound B) (g : Word → ℤ)
    (hg : g ∈ [pot3,pot4,pot6,pot8]) (w : Word) :
    |total (deltaCost g) w| ≤ 2*B := by
  have hh (v : Word) : |stateCost g v| ≤ B := hb.pot g hg _ (by simp)
  have he : |total (deltaCost g) w + stateCost g w| ≤ B := by
    induction w with
    | nil => simpa using hh []
    | cons a w ih =>
      by_cases hw : 8 ≤ w.length
      · rw [cost_step _ _ _ hw]
        exact ih
      rw [short_total _ _ (by simp; omega),zero_add]
      exact hh _
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp he,abs_le.mp (hh w)])

private theorem cost_full (g : Word → ℤ) (hg : g ∈ [pot3,pot4,pot6,pot8]) (a : Bool)
    (w : Word) (hw : w.length = 8) :
    deltaCost g a w = ((g w:ℝ) - g (a::w))/8 := by
  have he : g ((a::w).take 8) = g (a::w) := by
    match w with
    | [b,c,d,e,f,h,i,j] =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl|rfl|rfl <;> rfl
    | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
      [_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_ => simp at hw
  unfold deltaCost stateCost
  rw [he,List.take_of_length_le hw.le,sub_div]

def third (w : Word) := pairHit w 3

/-- Linear inequalities for one window or for a sum of windows. -/
structure Account (f3 f4 f6 f8 p3 p4 p6 p8 x y z n : ℝ) : Prop where
  three : f3 = p3
  four : f4 = p4 - 4*x
  six : f6 ≤ p6 - 4*y + 125000*x
  eight : f8 ≤ p8 - z + 125000*(x+y)
  cover : n ≤ x + y + z

theorem Account.add {a b c d e f g h i j k l A B C D E F G H I J K L : ℝ}
    (p : Account a b c d e f g h i j k l) (q : Account A B C D E F G H I J K L) :
    Account (a+A) (b+B) (c+C) (d+D) (e+E) (f+F) (g+G) (h+H) (i+I) (j+J) (k+K) (l+L) := by
  obtain ⟨_,_,_,_,_⟩ := p
  obtain ⟨_,_,_,_,_⟩ := q
  constructor <;> linarith

private theorem covers (w : Word) :
    (mark (fault w):ℝ) ≤ mark (conflict w) + (mark (third w):ℝ) + mark (lastHit w) := by
  unfold fault conflict third
  cases pairHit w 1 <;> cases pairHit w 3 <;> cases lastHit w <;> norm_num [mark]

attribute [local irreducible] Jet.mix pot3 pot4 pot6 pot8

theorem account_one (a : Bool) (w : Word) (hw : w.length = 8) :
    Account (cubic (Jet.mix a w)) (quartic (Jet.mix a w)) (sextic (Jet.mix a w))
      (octic (Jet.mix a w)) (deltaCost pot3 a w) (deltaCost pot4 a w)
      (deltaCost pot6 a w) (deltaCost pot8 a w)
      (test conflict a w) (test third a w) (test lastHit a w) (test fault a w) := by
  obtain ⟨_,_,_,h₃,h₄,h₆,h₈⟩ := nine a w hw
  rw [cost_full pot3 (by simp) _ _ hw,cost_full pot4 (by simp) _ _ hw,
    cost_full pot6 (by simp) _ _ hw,cost_full pot8 (by simp) _ _ hw]
  unfold cubic quartic sextic octic test conflict third
  constructor
  · have hh := congrArg (Int.cast (R := ℝ)) h₃
    push_cast at hh
    linarith only [hh]
  · have hh := congrArg (Int.cast (R := ℝ)) h₄
    push_cast at hh
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr h₆
    push_cast at hh
    linarith only [hh]
  · have hh := (Int.cast_le (R := ℝ)).mpr h₈
    push_cast at hh
    linarith only [hh]
  · exact covers _

theorem account_all (w : Word) :
    Account (integrated cubic w) (integrated quartic w) (integrated sextic w) (integrated octic w)
      (total (deltaCost pot3) w) (total (deltaCost pot4) w)
      (total (deltaCost pot6) w) (total (deltaCost pot8) w)
      (closePairs w) (tally third w) (tally lastHit w) (hits w) := by
  unfold integrated closePairs hits tally
  induction w with
  | nil => simp only [total_nil]; constructor <;> norm_num
  | cons a w ih =>
    simp only [total_cons]
    refine Account.add ?_ ih
    by_cases hw : 8 ≤ w.length
    · simp only [full,ite_eq_left hw]
      exact account_one a (w.take 8) (by simp [hw])
    · simp only [full,ite_eq_right hw]
      constructor <;> norm_num

end TruthMines.Results.StrictStability
