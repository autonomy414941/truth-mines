module

public import TruthMines.Results.FiveBody.BothDirections

/-!
# Joining the future to the time-reversed past
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology


variable {ι : Type*} [Fintype ι] {M : ι → ℝ} {q u x y : ℝ → Config ι}

lemma Regular.reverse (h : Regular M q u (Ici 0)) :
    Regular M (fun t => q (-t)) (fun t => -u (-t)) (Iic 0) := by
  constructor
  · intro t ht
    have he := (h.position (-t) (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp ht)))).scomp t (hasDerivAt_id' t).neg
    simp only [neg_smul,one_smul] at he
    exact he
  · intro t ht
    have he := ((h.velocity (-t) (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp ht)))).scomp t (hasDerivAt_id' t).neg).neg
    simp only [neg_smul,one_smul,neg_neg] at he
    exact he
  · exact fun t ht => h.free (-t) (mem_Ici.mpr (neg_nonneg.mpr (mem_Iic.mp ht)))

lemma Regular.join_zero (h : Regular M q u (Iic 0)) (h' : Regular M x y (Ici 0))
    (he : (q 0,u 0) = (x 0,y 0)) :
    Regular M (splice 0 q x) (splice 0 u y) univ := by
  obtain ⟨hq,hu⟩ := Prod.mk.inj he
  have hr {f g : ℝ → Config ι} (hh : f 0 = g 0) {s : ℝ} (hs : 0 ≤ s) :
      splice 0 f g s = g s := by
    rcases hs.eq_or_lt with he|ht
    · subst s
      exact (ite_eq_left le_rfl).trans hh
    · exact ite_eq_right ht.not_ge
  constructor
  · intro s _
    apply splice_deriv hq
    · intro ht
      rw [splice,ite_eq_left ht]
      exact h.position s ht
    · intro ht
      rw [hr hu ht]
      exact h'.position s ht
  · intro s _
    apply splice_deriv hu
    · intro ht
      rw [splice,ite_eq_left ht]
      exact h.velocity s ht
    · intro ht
      rw [hr hq ht]
      exact h'.velocity s ht
  · intro s _
    rcases le_total s 0 with ht|ht
    · rw [splice,ite_eq_left ht]
      exact h.free s ht
    · rw [hr hq ht]
      exact h'.free s ht

theorem two_sided (e : Fin 5 ≃ ι) (hm : ∀ i, 0 < M i) :
    ∀ᵐ z : FullPhase ι, ∃ q u : ℝ → Config ι, (q 0,u 0) = z ∧ Regular M q u univ := by
  filter_upwards [both_ae e hm] with z hz
  obtain ⟨⟨x,y,hxy,hr⟩,q,u,hqu,hl⟩ := hz
  obtain ⟨hq,hu⟩ := Prod.mk.inj hqu
  have he : (q (-0),-u (-0)) = z := by simp [hq,hu]
  refine ⟨_,_,?_,hl.reverse.join_zero hr (he.trans hxy.symm)⟩
  simpa only [splice,ite_true,le_refl] using he

end TruthMines.FiveBody
