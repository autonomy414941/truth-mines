module

public import TruthMines.Results.AlternatingRank.Motion

/-! Replace all the anchors, one at a time. Two maximum-rank tuples
whose difference occurs at a single slot give the induction step. -/

@[expose] public section

open Matrix

namespace TruthMines.AlternatingRank

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [Infinite K]

private theorem replace_prefix (f : Bits ι → K) (us l r : List (ι → K))
    (hl : us.length = l.length) (h : Best f (l ++ r))
    (hu : ∀ u ∈ us, gram f (l ++ r) *ᵥ u = 0)
    (w : ι → K) (hw : gram f (l ++ r) *ᵥ w = 0) :
    gram f (us ++ r) *ᵥ w = 0 := by
  induction us generalizing l r with
  | nil =>
    have : l = [] := List.length_eq_zero_iff.mp hl.symm
    subst l
    exact hw
  | cons u us ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      have hn := Nat.succ.inj hl
      rw [List.cons_append] at h hu hw
      obtain ⟨t, ht, hm, hi⟩ := move h u (hu u List.mem_cons_self)
      have evalAt (b : ι → K) (hb : Best f (b :: (l ++ r)))
          (hk : ∀ z, gram f (a :: (l ++ r)) *ᵥ z = 0 → gram f (b :: (l ++ r)) *ᵥ z = 0) :
          gram f (b :: (us ++ r)) *ᵥ w = 0 := by
        rw [← gram_perm f (List.perm_middle (a := b) (l₁ := us) (l₂ := r))]
        apply ih l (b::r) hn (hb.perm List.perm_middle.symm)
        · intro z hz
          rw [gram_perm f List.perm_middle]
          exact hk z (hu z (List.mem_cons_of_mem u hz))
        · rw [gram_perm f List.perm_middle]
          exact hk w hw
      have ha := evalAt a h (fun _ hx => hx)
      have hmove := evalAt _ hm hi
      rw [gram_add, gram_smul, Matrix.add_mulVec, Matrix.smul_mulVec, ha, zero_add] at hmove
      exact (smul_eq_zero.mp hmove).resolve_left ht

/-- The radical of a maximum-rank contraction kills the whole top tensor
even if one argument is left free. -/
theorem radical_vanish (f : Bits ι → K) (l : List (ι → K)) (h : Best f l)
    (us : List (ι → K)) (hl : us.length = l.length)
    (hu : ∀ u ∈ us, u ∈ LinearMap.ker (gram f l).mulVecLin)
    (v w : ι → K) (hw : w ∈ LinearMap.ker (gram f l).mulVecLin) :
    applyList (v::w::us) f 0 = 0 := by
  have hh : gram f us *ᵥ w = 0 := by
    have hh := replace_prefix f us l [] hl (by simpa using h)
      (by rw [List.append_nil]; exact hu) w (by rw [List.append_nil]; exact hw)
    rwa [List.append_nil] at hh
  rw [← gram_pair, hh, dotProduct_zero]

theorem vanish_subspace (f : Bits ι → K) (k r : ℕ)
    (h : ∀ l : List (ι → K), l.length = k → (gram f l).rank ≤ r) :
    ∃ U : Submodule K (ι → K), Fintype.card ι ≤ Module.finrank K U + r ∧
      ∀ us : List (ι → K), us.length = k+2 → (∀ u ∈ us, u ∈ U) →
        applyList us f 0 = 0 := by
  obtain ⟨l,hl,hb⟩ := exists_best f k
  refine ⟨LinearMap.ker (gram f l).mulVecLin, ?_, ?_⟩
  · have he := (gram f l).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, add_comm] at he
    rw [← he]
    exact Nat.add_le_add_left (h l hl) _
  · intro us hlen hu
    match us with
    | [] => simp at hlen
    | [_] => simp at hlen
    | v::w::us =>
      simp only [List.length_cons] at hlen
      exact radical_vanish f l hb us (by omega)
        (fun z hz => hu z (by simp [hz])) v w (hu w (by simp))

end TruthMines.AlternatingRank
