module

public import TruthMines.Results.FourWellLaminateCompletion.MergeablePair

/-! Three balanced labelled roots in any column dimension always admit
one genuine merger. The noncollinear case recovers the common two-plane
from the two-minor balances; it does not assume that plane as data. -/
@[expose] public noncomputable section
namespace TruthMines.Results.FourWellLaminateCompletion
namespace Root
variable {k n : ℕ} {A : Fin k → Mat n}

theorem incident_of_weighted (x y : Root A)
    (h : Incident x.first (x.X 1) y.first (y.X 1)) :
    Incident (x.X 0) (x.X 1) (y.X 0) (y.X 1) := by
  rcases h with h|h|⟨t,ht,he⟩|⟨r,s,he⟩
  · exact Or.inl ((smul_eq_zero.mp h).resolve_left (ne_of_gt x.pos))
  · exact Or.inr (Or.inl ((smul_eq_zero.mp h).resolve_left (ne_of_gt y.pos)))
  · right; right; left
    refine ⟨t*x.w/y.w,div_pos (mul_pos ht x.pos) y.pos,?_⟩
    ext j
    have e := congrFun he j
    simp only [first,Pi.smul_apply,smul_eq_mul] at e ⊢
    have hy := y.pos
    field_simp
    linarith only [e]
  · right; right; right
    exact ⟨r*x.w,s*y.w,by simpa only [first,smul_smul] using he⟩

private theorem three_rays {p r s q q' q'' : Row n} (hp : p ≠ 0)
    (hf : p+r+s=0) {t : ℝ} (ht : r=t • p) :
    Incident p q r q' ∨ Incident p q s q'' ∨ Incident r q' s q'' := by
  have hs : s = (-(1+t)) • p := by rw [ht] at hf; module at hf ⊢; linear_combination hf
  rcases lt_trichotomy t 0 with htneg|rfl|htpos
  · rcases lt_trichotomy (1+t) 0 with lo|eq|hi
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨_,neg_pos.mpr lo,hs⟩))))
    · have he : s=0 := by simp [hs,eq]
      exact Or.inr (Or.inl (Or.inr (Or.inl he)))
    · right; right; right; right; left
      refine ⟨-(1+t)/t,div_pos_of_neg_of_neg (neg_neg_of_pos hi) htneg,?_⟩
      rw [hs,ht,smul_smul,div_mul_cancel₀ _ (ne_of_lt htneg)]
  · exact Or.inl (Or.inr (Or.inl (by simpa only [zero_smul] using ht)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨t,htpos,ht⟩)))

theorem three_incident (x y z : Root A) (hf : x.first+y.first+z.first=0)
    (hm : x.mins+y.mins+z.mins=0) : Mergeable x y ∨ Mergeable x z ∨ Mergeable y z := by
  have lift (u v : Root A) (h : Incident u.first (u.X 1) v.first (v.X 1)) :=
    mergeable_incident u v (incident_of_weighted u v h)
  by_cases xp : x.first=0
  · exact Or.inl (lift x y (Or.inl xp))
  by_cases indep : ∃ i j, minor x.first y.first i j ≠ 0
  · obtain ⟨i,j,hij⟩ := indep
    have hb (l m : Fin n) :
        minor x.first (x.X 1-z.X 1) l m+minor y.first (y.X 1-z.X 1) l m=0 := by
      have e := congrFun (congrFun hm l) m
      have el := congrFun hf l
      have em := congrFun hf m
      simp only [mins,first,minor,Pi.add_apply,Pi.zero_apply,Pi.sub_apply,Pi.smul_apply,
        smul_eq_mul] at e el em ⊢
      linear_combination e - z.X 1 m * el + z.X 1 l * em
    obtain ⟨⟨a,b,eq₁⟩,⟨c,d,eq₂⟩⟩ := two_row_span hij hb
    left; apply lift; right; right; right
    refine ⟨c-a,b-d,?_⟩
    ext l
    have e := congrFun eq₁ l; have h := congrFun eq₂ l
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e h ⊢
    linarith only [e,h]
  · push Not at indep
    obtain ⟨t,ht⟩ := multiple_of_all_minors xp indep
    rcases three_rays (q:=x.X 1) (q':=y.X 1) (q'':=z.X 1) xp hf ht with a|a|a
    · exact Or.inl (lift _ _ a)
    · exact Or.inr (Or.inl (lift _ _ a))
    · exact Or.inr (Or.inr (lift _ _ a))

end Root
end TruthMines.Results.FourWellLaminateCompletion
end
