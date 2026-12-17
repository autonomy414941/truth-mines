import TruthMines.Switching.Bound
import TruthMines.ShannonCapacitySevenCycle.StrongProductCapacity

/-!
# Failure of the Shannon OR-capacity product rule at exactly six

This addresses the case six in Section 6 of Zeiss, arXiv:2610.41977.
We use the existing Shannon capacity definition on the graph complement.
-/

noncomputable section

open scoped Classical
open Finset SimpleGraph
open TruthMines.ShannonCapacitySevenCycle TruthMines.HaemersProduct
namespace TruthMines.Switching

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V} {n : ℕ}

def orCapacity (G : SimpleGraph V) := shannonCapacity Gᶜ

theorem lower {w : I → Fin n → V} (h : Code G w) (hn : 0 < n) :
    (Fintype.card I : ℝ) ^ (n : ℝ)⁻¹ ≤ orCapacity G := by
  have inj : Function.Injective w := by
    intro x y he
    by_contra ne
    obtain ⟨i,e⟩ := h x y ne
    exact e.ne (congrFun he _)
  have hc : Fintype.card I ≤ (strongPower Gᶜ n).indepNum := by
    have ind : (strongPower Gᶜ n).IsIndepSet (↑(univ.image w) : Set _) := by
      rw [isIndepSet_iff]
      intro u hu v hv ne adj
      obtain ⟨a,_,rfl⟩ := mem_image.mp hu
      obtain ⟨b,_,rfl⟩ := mem_image.mp hv
      obtain ⟨i,e⟩ := h a b (fun eq => ne (congrArg w eq))
      rcases adj.2 i with eq|a
      · exact e.ne eq
      · exact (G.compl_adj _ _ |>.mp a).2 e
    simpa [card_image_of_injective _ inj] using ind.card_le_indepNum
  have r : ((strongPower Gᶜ n).indepNum : ℝ) ^ (1 / (n:ℝ)) ≤ orCapacity G :=
    le_ciSup (bddAbove_shannonCapacity_range _) ⟨n,hn⟩
  rw [one_div] at r
  exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hc) (by positivity)).trans r

theorem upper (G : SimpleGraph V) {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ l : ℕ, ∀ I : Type, [Fintype I] → ∀ w : I → Fin l → V, Code G w →
      (Fintype.card I : ℝ) ≤ b^l) : orCapacity G ≤ b := by
  apply ciSup_le
  rintro ⟨l,hl⟩
  obtain ⟨s,hs,sz⟩ := (strongPower Gᶜ l).exists_isNIndepSet_indepNum
  rw [isIndepSet_iff] at hs
  have c : Code G (fun x : ↥s => x.val) := by
    intro x y ne
    by_contra! h
    have e : x.val ≠ y.val := fun a => ne (Subtype.ext a)
    exact hs x.property y.property e ⟨e,fun i => or_iff_not_imp_left.mpr
      fun t => (G.compl_adj _ _).mpr ⟨t,h i⟩⟩
  have k := bound l _ _ c
  rw [Fintype.card_coe,sz] at k
  change ((strongPower Gᶜ l).indepNum : ℝ) ^ (1/(l:ℝ)) ≤ b
  rw [one_div]
  exact (Real.rpow_le_rpow (by positivity) k (by positivity)).trans_eq
    (Real.pow_rpow_inv_natCast hb hl.ne')

theorem six : orCapacity (completeGraph (Fin 6)) = 6 := by
  apply le_antisymm
  · apply upper _ (by norm_num)
    intro l J _ w h
    have inj : Function.Injective w := by
      intro a b eq
      by_contra ne
      obtain ⟨i,e⟩ := h a b ne
      exact e.ne (congrFun eq _)
    have c := Fintype.card_le_of_injective w inj
    simp at c
    exact_mod_cast c
  have c : Code (completeGraph (Fin 6)) (fun a : Fin 6 => fun _ : Fin 1 => a) :=
    fun a b ne => ⟨0,ne⟩
  simpa using lower c (by decide)

theorem switched_lt (hn : 0 < n) (f : Guess n) :
    orCapacity (product f) < 6 :=
  lt_of_le_of_lt (upper _ (ceiling_nonneg n) fun _ _ _ _ h => product_bound hn h)
    (ceiling_lt n)

theorem source_gt :
    ∃ n : ℕ, 0 < n ∧ ∃ f : Guess n, 6 < orCapacity (source f) := by
  obtain ⟨n,hn,f,C,sz,h⟩ := code_exists
  let w (a : ↥C) := concatWords (fun i : Fin n => Sum.inl (i,a.val))
    (fun i : Fin n => Sum.inr (second (a.val i)))
  have c : Code (source f) w := by
    intro a b ne
    obtain ⟨i,e|e⟩ := h _ a.property _ b.property (fun e => ne (Subtype.ext e))
    · refine ⟨Fin.castAdd n i,?_⟩
      simp only [w,concatWords_castAdd]
      exact e
    · refine ⟨Fin.natAdd n i,?_⟩
      simp only [w,concatWords_natAdd]
      exact e
  have p : 0 < n+n := by omega
  have gt : 6^(n+n) < Fintype.card ↥C := by
    rw [Fintype.card_coe, pow_add, ← mul_pow]
    exact sz
  have ne : (6:ℝ)^(n+n) < Fintype.card ↥C := by exact_mod_cast gt
  have r := Real.rpow_lt_rpow (by positivity) ne (show 0 < (↑(n+n:ℕ) : ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by norm_num) p.ne'] at r
  exact ⟨n,hn,f,r.trans_le (lower c p)⟩

/-- A counterexample at smaller factor capacity exactly six, even with
a complete factor. Both inputs are finite simple graphs. -/
theorem threshold_six :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      6 < orCapacity G ∧ orCapacity (completeGraph (Fin 6)) = 6 ∧
        orCapacity (categorical G (completeGraph (Fin 6))) < 6 := by
  obtain ⟨n,hn,f,hf⟩ := source_gt
  exact ⟨Input n,inferInstance,source f,hf,six,switched_lt hn f⟩

end TruthMines.Switching
