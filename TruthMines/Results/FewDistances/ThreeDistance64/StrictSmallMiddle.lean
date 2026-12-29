module

public import TruthMines.Results.FewDistances.ThreeDistance64.ColorAlternation
public import TruthMines.Results.FewDistances.ThreeDistance64.FullExteriorWalk
public import TruthMines.Results.FewDistances.ThreeDistance64.FullLargeEps
public import TruthMines.Results.FewDistances.ThreeDistance64.FullSmallEps
public import TruthMines.Results.FewDistances.ThreeDistance64.MacroCrossing
public import TruthMines.Results.FewDistances.ThreeDistance64.UnitTerminalPatch
public import TruthMines.Results.FewDistances.ThreeDistance64.UnitStrictAdapter

/-! # The low-middle-scale terminal case is impossible -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {P : Fin 3 → E} {U D : E} {T : Finset E} {S : Set E}
variable {α β t : ℝ} {lam : Fin 3 → ℝ}

theorem UnitBaseCloud.permute_base {col : E → Fin 3} (G : UnitBaseCloud P T col t)
    (σ : Equiv.Perm (Fin 3)) : UnitBaseCloud (P ∘ σ) T (σ.symm ∘ col) t := by
  refine ⟨fun i => G.base_target (σ i),?_,?_,?_,?_⟩
  · intro i
    simp only [Function.comp_apply,G.base_color,Equiv.symm_apply_apply]
  · intro x hx
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using G.near x hx
  · intro x hx y hy h
    exact G.short x hx y hy (σ.symm.injective h)
  · intro x hx y hy h
    exact G.long x hx y hy (fun hh => h (congrArg σ.symm hh))

theorem UnitBaseCloud.false_of_card48_of_small_middle {col : E → Fin 3}
    (G : UnitBaseCloud P T col t) (F : ExteriorPatch P U D S T 1)
    (M : EquilateralBipyramid P U D 1) (B : BipyramidBalance P U D lam α β)
    (C : AxialChart P U D) (hdim : Module.finrank ℝ E=3) (ht : t<1/3) (hT : T.card=48) : False := by
  let σ := Tuple.sort lam
  let l := lam ∘ σ
  let c' := σ.symm ∘ col
  let C' := C.permute_base σ
  let F' := F.permute_base σ
  let G' := G.permute_base σ
  let M' := M.permute_base σ
  let B' := B.permute_base σ
  have hsort : Monotone l := Tuple.monotone_sort lam
  have h01 := hsort (by decide : (0:Fin 3)≤1)
  have h12 := hsort (by decide : (1:Fin 3)≤2)
  obtain ⟨W,h₄₈,h₄₉,hφ,hOrd⟩ := F'.exists_full_exterior_walk B' C' hT
  by_cases hε : (5:ℝ)/33≤l 0
  · exact W.false_of_full_turn_large_epsilon F' B' M' (by linarith only [hφ]) hε h01 h12
  · have hCross : ((Finset.range 48).filter (fun i => c' (W.marks i)≠c' (W.marks (i+1)))).card≤5 := by
      apply cross_edges_card_le_five_of_no_alternation (c' ∘ W.marks)
      intro a b c d hab hbc hcd hd hAC hBD hAB
      exact G'.no_two_color_alternation F' M' B' C' hdim ht
        (W.marked _ (by omega)) (W.marked _ (by omega)) (W.marked _ (by omega)) (W.marked _ (by omega))
        hAC hBD hAB
        (hOrd a b c hab hbc (by omega)) (hOrd a c d (hab.trans hbc) hcd hd)
        (hOrd a b d hab (hbc.trans hcd) hd) (hOrd b c d hbc hcd hd)
    exact W.false_of_full_turn_small_epsilon F' B' M' h₄₈ h₄₉ hφ h12 (le_of_not_ge hε)
      (fun _ hx _ hy => G'.chord_local_or_small_height F' M' B' C' hdim ht hx hy)
      c' (fun _ hx _ hy h => G'.local_chord_of_small_middle F' M' hdim ht hx hy h) hCross

theorem StrictConfiguration.false_of_small_middle_and_card65
    {S : Finset E} {b c : ℝ} (h : StrictConfiguration S b c)
    (hdim : Module.finrank ℝ E=3) (hS : S.card=65) (hC : (distanceCells S b).card≤5)
    (ht : b/c<1/3) : False := by
  classical
  have hc : c≠0 := (by linarith only [h.middle,h.top] : 0<c).ne'
  have hU := h.scaled_UnitFiveColors hdim hS hC
  let T := scaleMarks S c
  let label := scaledLabel S b c
  have hSame (x : E) (hx : x∈T) (y : E) (hy : y∈T) (he : label x=label y) : ‖x-y‖≤b/c := by
    have hk : label x∈distanceCells S b := by
      rw [← scaledLabel_image S b hc]
      exact Finset.mem_image_of_mem _ hx
    have hE := h.scaledColor_eq_scaled_group hk
    have hx' : x∈scaleMarks (label x) c := by rw [← hE]; exact Finset.mem_filter.mpr ⟨hx,rfl⟩
    have hy' : y∈scaleMarks (label x) c := by rw [← hE]; exact Finset.mem_filter.mpr ⟨hy,he.symm⟩
    exact h.scaled_group_diameter hk x hx' y hy'
  obtain ⟨P,U,D,lam,α,β,T',col,M,B,⟨C⟩,h48,F,G⟩ := hU.exists_terminal_base_patch hdim hSame
  exact G.false_of_card48_of_small_middle F M B C hdim ht h48

end TruthMines.FewDistances.ThreeDistance64
