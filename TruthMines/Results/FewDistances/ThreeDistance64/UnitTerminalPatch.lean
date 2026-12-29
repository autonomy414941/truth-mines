module

public import TruthMines.Results.FewDistances.ThreeDistance64.UnitMacroChart
public import TruthMines.Results.FewDistances.ThreeDistance64.MacroLocal

/-! # The five-color profile produces a forty-eight-mark base patch -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [DecidableEq κ] {S : Finset E} {label : E → κ} {levels : Finset ℝ}

theorem UnitFiveColors.exists_terminal_base_patch (h : UnitFiveColors S label levels)
    (hdim : Module.finrank ℝ E=3) {t : ℝ}
    (ht : ∀ x∈S,∀ y∈S,label x=label y → ‖x-y‖≤t) :
    ∃ (P : Fin 3 → E) (U D : E) (lam : Fin 3 → ℝ) (α β : ℝ)
      (T : Finset E) (color : E → Fin 3),
      EquilateralBipyramid P U D 1 ∧ BipyramidBalance P U D lam α β ∧
      Nonempty (AxialChart P U D) ∧ T.card=48 ∧
      ExteriorPatch P U D (S : Set E) T 1 ∧ UnitBaseCloud P T color t := by
  classical
  obtain ⟨A,B,M⟩ := h.exists_maximal_transversal hdim
  obtain ⟨k,hk,hMiss,hOne,hFull⟩ := h.exists_singleton_omitted hdim M
  obtain ⟨U,hSingle⟩ := Finset.card_eq_one.mp hOne
  have hU : U∈unitColor S label k := by rw [hSingle]; exact Finset.mem_singleton_self _
  have hUm := Finset.mem_filter.mp hU
  obtain ⟨i,lam,α,β,M₀,B₀,hChart,hUSpan,hDSpan⟩ :=
    (h.omitted_frame M hMiss).exists_strict_bipyramid hU (h.omitted_unsaturated hdim M hk hMiss U hU)
  let P (j : Fin 3) := B (i.succAbove j)
  let D := B i
  let Q (j : Fin 3) := unitColor S label (label (P j))
  let T := (Finset.univ : Finset (Fin 3)).biUnion Q
  have hPin (j : Fin 3) : P j∈S := M.inside _
  have hDin : D∈S := M.inside _
  have hLab : Function.Injective (label ∘ P) := fun _ _ hh =>
    Fin.succAbove_right_injective (M.label_injective hh)
  have hQ (j : Fin 3) : (Q j).card=16 :=
    hFull _ (Finset.mem_erase.mpr ⟨(hMiss (i.succAbove j)).symm,Finset.mem_image_of_mem _ (hPin j)⟩)
  have hPair : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint Q := by
    intro j hj l hl hne
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact hne (hLab ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2))
  have hN : T.card=48 := by
    rw [Finset.card_biUnion hPair]
    simp [hQ]
  have hT (x : E) (hx : x∈T) : ∃ j,x∈Q j := by
    obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp hx
    exact ⟨j,h⟩
  let color (x : E) : Fin 3 := if hx : x∈T then Classical.choose (hT x hx) else 0
  have hCol (x : E) (hx : x∈T) : x∈S ∧ label x=label (P (color x)) := by
    have hc := Finset.mem_filter.mp (Classical.choose_spec (hT x hx))
    simpa only [color,dite_eq_left hx] using hc
  have hPT (j : Fin 3) : P j∈T :=
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hPin j,rfl⟩⟩
  have hQL (j : Fin 3) : label (P j)≠label D :=
    fun he => i.succAbove_ne j (M.label_injective he)
  have hLabU (j : Fin 3) : label (P j)≠label U := fun he =>
    hMiss _ (hUm.2.symm.trans he.symm)
  have hF : ExteriorPatch P U D (S : Set E) T 1 := by
    refine ⟨fun x hx => (hCol x hx).1,hPin,hUm.1,hDin,one_pos,h.diameter,
      h.ultra.restrict (fun x hx => (hCol x hx).1),?_,?_,hUSpan,hDSpan⟩
    · intro x hx
      exact h.long _ (hCol x hx).1 _ hUm.1 ((hCol x hx).2.symm ▸ hLabU (color x))
    · intro x hx
      exact h.long _ (hCol x hx).1 _ hDin ((hCol x hx).2.symm ▸ hQL (color x))
  refine ⟨P,U,D,lam,α,β,T,color,M₀,B₀,hChart,hN,hF,⟨hPT,?_,?_,?_,?_⟩⟩
  · intro j
    exact (hLab (hCol (P j) (hPT j)).2).symm
  · intro x hx
    exact ht x (hCol x hx).1 _ (hPin _) (hCol x hx).2
  · intro x hx y hy he
    exact ht x (hCol x hx).1 y (hCol y hy).1 ((hCol x hx).2.trans ((congrArg (label ∘ P) he).trans (hCol y hy).2.symm))
  · intro x hx y hy he
    exact h.long x (hCol x hx).1 y (hCol y hy).1 (fun hEq =>
      he (hLab ((hCol x hx).2.symm.trans (hEq.trans (hCol y hy).2))))

end TruthMines.FewDistances.ThreeDistance64
