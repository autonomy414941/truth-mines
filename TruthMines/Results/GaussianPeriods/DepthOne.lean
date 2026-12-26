module

public import TruthMines.Results.DeligneEulerSums.Specialization

/-!
# Projection onto the words XᵈY

On these words a product is an ordinary one-variable convolution plus
the term in which the right factor contributes its constant. This
distinction is important for paths with a nontrivial pure X part.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.GaussianPeriods

open TruthMines.Core.NumberTheory.Transcendence Curves Series
open MixedTate.Hoffman Actor
open TruthMines.Results.DeligneEulerSums

def runX (d : ℕ) := List.replicate d false
def oneY (d : ℕ) := runX d ++ [true]

@[simp] theorem runX_length (d : ℕ) : (runX d).length = d := by simp [runX]
@[simp] theorem oneY_length (d : ℕ) : (oneY d).length = d+1 := by simp [oneY]
@[simp] theorem runX_count (d : ℕ) : (runX d).count true = 0 := by simp [runX, List.count_eq_zero]
@[simp] theorem oneY_count (d : ℕ) : (oneY d).count true = 1 := by simp [oneY]
@[simp] theorem oneY_ne_nil (d : ℕ) : oneY d ≠ [] := by simp [oneY]

theorem oneY_eq (d : ℕ) : oneY d = word [d+1] := by simp [word_cons, oneY, runX]

theorem oneY_split {i d : ℕ} (h : i ≤ d) :
    (oneY d).take i = runX i ∧ (oneY d).drop i = oneY (d-i) := by
  have he : oneY d = runX i ++ oneY (d-i) := by
    unfold oneY runX
    rw [← List.append_assoc, ← List.replicate_add, Nat.add_sub_of_le h]
  rw [he]
  have pieces (v : List Bool) :
      (runX i ++ v).take i = runX i ∧ (runX i ++ v).drop i = v := by
    constructor
    · simpa only [runX_length] using (List.take_left (l₁ := runX i) (l₂ := v))
    · simpa only [runX_length] using (List.drop_left (l₁ := runX i) (l₂ := v))
  exact pieces _

theorem conv (f g : Series₂) (d : ℕ) :
    (f*g) (oneY d) =
      (∑ i ∈ Finset.range (d+1), f (runX i) * g (oneY (d-i))) + f (oneY d) * aug g := by
  rw [Series.mul_apply _ _ Bound.top_allows, sum_splits, oneY_length, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h,h'⟩ := oneY_split (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    simp only [h,h']
  · have e := oneY_length d
    rw [← e, List.take_length, List.drop_length]
    rfl

variable {f g h : Series₂}

theorem conv_eq (hf : ∀ i, f (runX i) = g (runX i)) (hh : aug h = 0) (d : ℕ) :
    (f*h) (oneY d) = (g*h) (oneY d) := by
  rw [conv, conv, hh, mul_zero, mul_zero]
  simp only [hf]

theorem scaled_X (hf : IsShuffle f) (hg : IsShuffle g) {x : ℂ}
    (he : f [false] = x * g [false]) (d : ℕ) : f (runX d) = scale x g (runX d) := by
  rw [scale_apply, runX_length]
  apply mul_left_cancel₀ (show (d.factorial:ℂ) ≠ 0 by exact_mod_cast d.factorial_ne_zero)
  unfold runX
  rw [hf.factorial_mul_replicate, he, mul_pow, mul_left_comm, hg.factorial_mul_replicate]

variable {A B : Series₂} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {reflFlag : Bool} {r : Actor A Γ reflFlag} {k : Shift r}
    {s t : Γ} {x : ℂ}

def movement (k : Shift r) (B : Series₂) (d : ℕ) (s : Γ) :=
  k.point B s (oneY d) - B (oneY d)

theorem base (k : Shift r) (B : Series₂) (s : Γ) :
    k.point B s - B = B * r.ψ (k.D s) := by
  simpa [k.identity] using k.point_diff B s 1

theorem extend (k : Shift r) (B : Series₂) (s t : Γ) :
    k.point B (s*t) - k.point B s = k.point B s * r.ψ (r.act r.ι s (k.D t)) := by
  rw [k.point_diff, k.law, map_mul, ← mul_assoc, Shift.point]

theorem movement_product (hb : IsShuffle B) (ho : IsShuffle (k.point B s))
    (hx : k.point B s [false] = x * B [false]) (ha : r.Acts s x) (t : Γ) (d : ℕ) :
    movement k B d (s*t) = movement k B d s + x ^ (d+1) * movement k B d t := by
  have ht := ha.diff (r.twistBase.scaled x) (k.D t)
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at ht
  have hd := ht.left (scale x B) (oneY d) trivial (show (oneY d).count true < 2 by simp)
  have he : aug (r.ψ (r.act r.ι s (k.D t))) = 0 := by
    rw [r.aug_ψ]
    exact orderGE_one.mp ((k.first t).alg _ (r.augAct _ _))
  rw [mul_sub, ← map_mul, ← base, Series.sub_apply, ← conv_eq (scaled_X ho hb hx) he,
      ← extend, Series.sub_apply, scale_apply, oneY_length,
      Series.sub_apply] at hd
  unfold movement
  linear_combination hd

end TruthMines.Results.GaussianPeriods
