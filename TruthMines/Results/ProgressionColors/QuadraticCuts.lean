module

public import TruthMines.Results.ProgressionColors.Packing

/-!
# Dyadic cuts for a periodic quadratic

The quadratic on each unit interval is continuous but bends the wrong way
at the integers. We check dyadic distances to *both* ends of the interval
at the two inner points of a progression. If their cuts agree, extrapolation
can leave that interval only by the width of the final bin.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors.Chord

variable {l : ℕ} {u v : ℝ}

def score (x : ℝ) : ℝ := (Int.fract x - 1/2)^2

lemma range_score (x : ℝ) : 0 ≤ score x ∧ score x ≤ 1 := by
  unfold score
  exact ⟨sq_nonneg _,by nlinarith [Int.fract_nonneg x, Int.fract_lt_one x]⟩

private lemma nearest_half_integer (x : ℝ) (z : ℤ) : score x ≤ (x-z-1/2)^2 := by
  rcases lt_trichotomy z ⌊x⌋ with h|h|h
  · have hh : (z:ℝ) + 1 ≤ ⌊x⌋ := by exact_mod_cast Int.add_one_le_of_lt h
    unfold score Int.fract
    nlinarith [Int.floor_le x]
  · subst z; exact le_rfl
  · have hh : (⌊x⌋:ℝ) + 1 ≤ z := by exact_mod_cast Int.add_one_le_of_lt h
    unfold score Int.fract
    nlinarith [Int.lt_floor_add_one x]

lemma continuous_score {x y r : ℝ} (h : |x-y| ≤ r) (hr : r ≤ 1) :
    score x - score y ≤ 2*r := by
  have hh : |Int.fract y - 1/2| ≤ 1/2 :=
    abs_le.mpr (by constructor <;> linarith [Int.fract_nonneg y,Int.fract_lt_one y])
  have ha : (x-y)*(Int.fract y - 1/2) ≤ r*(1/2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul h hh (abs_nonneg _) ((abs_nonneg _).trans h)
  have hs : (x-y)^2 ≤ r := by
    nlinarith [sq_abs (x-y),abs_nonneg (x-y)]
  have he := nearest_half_integer x ⌊y⌋
  unfold score at *
  unfold Int.fract at *
  nlinarith only [ha,hs,he]

abbrev Cuts (l : ℕ) := Fin (l+1) × Bool

def delta (i : ℕ) : ℝ := 1/(2:ℝ)^i
def cut (i : Cuts l) : ℝ := if i.2 then delta i.1.val else -delta i.1.val

private lemma dyadic {a b : ℝ} (hb : b ≤ 1)
    (h : ∀ i ≤ l, a < delta i → b ≤ delta i) : b ≤ 2*a ∨ b ≤ delta l := by
  induction l with
  | zero => right; simpa [delta] using hb
  | succ l ih =>
    rcases ih (fun i hi => h i (by omega)) with h'|h'
    · exact Or.inl h'
    rcases lt_or_ge a (delta (l+1)) with ha|ha
    · exact Or.inr (h (l+1) le_rfl ha)
    · have he : delta l = 2*delta (l+1) := by unfold delta; rw [pow_succ]; ring
      exact Or.inl (by linarith)

def Match (l : ℕ) (u v : ℝ) : Prop :=
  ∀ i : Cuts l, ⌊u + cut i⌋ = ⌊v + cut i⌋

lemma Match.floor (h : Match l u v) : ⌊u⌋ = ⌊v⌋ := by
  simpa [cut,delta] using h (0,true)

private lemma extrapolate (h : Match l u v) (hd : delta l ≤ 1) :
    (Int.fract u - (v-u) - 1/2)^2 ≤ score (u-(v-u)) + 4*delta l := by
  have hf := h.floor
  have hf' : (⌊u⌋:ℝ) = ⌊v⌋ := by exact_mod_cast hf
  have h₁ : Int.fract v ≤ 2*Int.fract u ∨ Int.fract v ≤ delta l := by
    apply dyadic (Int.fract_lt_one v).le
    intro i hi hu
    have hh : ⌊u - delta i⌋ = ⌊v - delta i⌋ := by
      simpa [cut,sub_eq_add_neg] using h (⟨i,by omega⟩,false)
    unfold Int.fract at *
    have hh' : ⌊v - delta i⌋ < ⌊v⌋ := by
      rw [← hh,← hf, Int.floor_lt]; linarith
    have := Int.floor_lt.mp hh'
    linarith
  have h₂ : 1-Int.fract v ≤ 2*(1-Int.fract u) ∨ 1-Int.fract v ≤ delta l := by
    apply dyadic (by linarith [Int.fract_nonneg v])
    intro i hi hu
    have hh : ⌊u + delta i⌋ = ⌊v + delta i⌋ := by
      simpa [cut] using h (⟨i,by omega⟩,true)
    unfold Int.fract at *
    have hh' : ⌊v⌋+1 ≤ ⌊v + delta i⌋ := by
      rw [← hh,← hf, Int.le_floor]; push_cast; linarith
    have := Int.le_floor.mp hh'
    push_cast at this
    linarith
  have hpos : 0 ≤ delta l := by unfold delta; positivity
  have hdist : Int.fract v - Int.fract u = v-u := by unfold Int.fract; linarith
  by_cases hs : |v-u| ≤ delta l
  · have hq : (Int.fract u - (v-u) - 1/2)^2 ≤ score u + 2*delta l := by
      have hb : (v-u)^2 ≤ delta l := by nlinarith [sq_abs (v-u),abs_nonneg (v-u)]
      have hc : (v-u)*(1-2*Int.fract u) ≤ delta l := by
        apply (le_abs_self _).trans
        rw [abs_mul]
        have hj : |1-2*Int.fract u| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [Int.fract_nonneg u,Int.fract_lt_one u]
        exact (mul_le_of_le_one_right (abs_nonneg _) hj).trans hs
      unfold score
      nlinarith only [hc,hb]
    have hn := continuous_score (x:=u) (y:=u-(v-u)) (r:=delta l) (by simpa using hs) hd
    linarith
  have hl : 0 ≤ Int.fract u - (v-u) := by
    rcases h₁ with ha|ha
    · linarith
    by_contra! hbad
    exact hs (abs_le.mpr (by constructor <;> linarith [Int.fract_nonneg u]))
  have hu : Int.fract u - (v-u) ≤ 1 := by
    rcases h₂ with ha|ha
    · linarith
    by_contra! hbad
    exact hs (abs_le.mpr (by constructor <;> linarith [Int.fract_lt_one u]))
  unfold Int.fract at hl hu
  rcases le_or_gt ((⌊u⌋:ℝ)+1) (u-(v-u)) with he|he
  · have ha : u-(v-u) = (⌊u⌋:ℝ)+1 := by linarith
    rw [ha]
    have hb : Int.fract u - (v-u) = 1 := by unfold Int.fract; linarith
    simp [score,hb]
    linarith
  · have fe : ⌊u-(v-u)⌋ = ⌊u⌋ := Int.floor_eq_iff.mpr ⟨by linarith,he⟩
    unfold score Int.fract
    rw [fe]
    linarith

/-- The chord identity loses at most eight times the finest cut width
when the middle two vertices give the same floor on every cut. -/
theorem four_scores {x w d : ℝ} (h : Match l u v)
    (hu : u = x+d) (hv : v = u+d) (hw : w = v+d) :
    4*d^2 ≤ score x + score w - score u - score v + 8*delta l := by
  have hd : delta l ≤ 1 := one_div_le_one_div_of_le (by norm_num)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans (by norm_num)
  have he := extrapolate h hd
  have he' := extrapolate (l:=l) (u:=v) (v:=u) (fun i => (h i).symm) hd
  have heq : v-u = d := by linarith
  rw [heq,show u-d = x by linarith] at he
  rw [show u-v = -d by linarith,show v- -d = w by linarith] at he'
  have hf : Int.fract v = Int.fract u + d := by
    unfold Int.fract
    rw [h.floor]; linarith
  have H : score u = (Int.fract u-1/2)^2 := rfl
  have H' : score v = (Int.fract v-1/2)^2 := rfl
  rw [hf] at he' H'
  linarith only [he,he',H,H']

end TruthMines.Results.ProgressionColors.Chord
