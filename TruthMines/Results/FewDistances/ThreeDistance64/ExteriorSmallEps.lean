module

public import TruthMines.Results.FewDistances.ThreeDistance64.WalkSectorCaps

/-! # All small-epsilon exterior half-turns satisfy the thirty-edge cap -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {S : Set E} {T : Finset E}
variable {R α β r : ℝ} {lam : Fin 3 → ℝ}
variable {C : AxialChart P U D} {n : ℕ}

theorem ExteriorWalk.sector_mono (W : ExteriorWalk C T n) {i j : ℕ} (hij : i≤j) (hj : j≤n) :
    smallSectorIndex (W.phase i)≤smallSectorIndex (W.phase j) :=
  smallSectorIndex_mono (W.phase_mono hij hj)

private theorem monotone_interval_fiber {s : ℕ → ℕ} {n j : ℕ}
    (hs : ∀ i l,i≤l → l≤n → s i≤s l)
    (hJ : ((Finset.range (n+1)).filter (fun i => s i=j)).Nonempty) :
    ∃ u v,u≤v ∧ v≤n ∧ (Finset.range (n+1)).filter (fun i => s i=j)=Finset.Icc u v := by
  let J := (Finset.range (n+1)).filter (fun i => s i=j)
  let u := J.min' hJ
  let v := J.max' hJ
  have hu : u∈J := Finset.min'_mem J hJ
  have hv : v∈J := Finset.max'_mem J hJ
  have huv : u≤v := Finset.min'_le J v hv
  have hvn : v≤n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)
  refine ⟨u,v,huv,hvn,?_⟩
  change J=Finset.Icc u v
  ext i
  rw [Finset.mem_Icc]
  constructor
  · intro hi
    exact ⟨Finset.min'_le J i hi,Finset.le_max' J i hi⟩
  · intro hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
    have huj := (Finset.mem_filter.mp hu).2
    have hvj := (Finset.mem_filter.mp hv).2
    exact le_antisymm ((hs i v hi.2 hvn).trans_eq hvj) (huj.symm.trans_le (hs u i hi.1 (by omega)))

theorem ExteriorWalk.sector_cap (W : ExteriorWalk C T n)
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (M : EquilateralBipyramid P U D r) (h12 : lam 1≤lam 2) (hε : lam 0≤5/33)
    (hL : ∀ x∈T,∀ y∈T,LocalSilhouette P U D (y-x) ∨ |C.height (y-x)| ≤ (2/3)*(‖y-x‖/r))
    (loc : ℕ → Bool) (hLoc : ∀ i≤n,loc i=true → LocalSilhouette P U D (W.edge i))
    (j : ℕ) :
    let J := (Finset.range (n+1)).filter (fun i => smallSectorIndex (W.phase i)=j)
    J.card≤smallSectorBaseCap j+(J.filter (fun i => loc i=false)).card := by
  let J := (Finset.range (n+1)).filter (fun i => smallSectorIndex (W.phase i)=j)
  change J.card≤_
  by_cases hJ : J.Nonempty
  · obtain ⟨u,v,huv,hvn,he⟩ := monotone_interval_fiber (fun _ _ => W.sector_mono) hJ
    change J=Finset.Icc u v at he
    have hs : ∀ i,u ≤ i → i ≤ v → smallSectorIndex (W.phase i)=j := by
      intro i hu hv
      have hi : i∈J := by rw [he]; exact Finset.mem_Icc.mpr ⟨hu,hv⟩
      exact (Finset.mem_filter.mp hi).2
    have hJcard : J.card=v-u+1 := by rw [he,Nat.card_Icc]; omega
    have hIncl : Finset.Ico u (v+1)=J := by
      rw [he]
      ext i
      simp only [Finset.mem_Ico,Finset.mem_Icc]
      omega
    rw [hJcard]
    by_cases h : j%3=0
    · simp only [smallSectorBaseCap,if_pos h]
      exact (W.tail_interval_le_three F B M h12 hε hL huv hvn h hs).trans (Nat.le_add_right _ _)
    · simp only [smallSectorBaseCap,if_neg h]
      simpa only [hIncl] using W.central_interval_le_nine_plus_cross F B M h12 hε loc hLoc huv hvn h hs
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hJ,Finset.card_empty,Nat.zero_le]

/-- Small epsilon rules out thirty-two exterior points when every
target chord meets the local silhouette condition. -/
theorem ExteriorPatch.card_le31_of_small_epsilon
    (F : ExteriorPatch P U D S T R) (B : BipyramidBalance P U D lam α β)
    (M : EquilateralBipyramid P U D r) (C : AxialChart P U D)
    (hR : 3*(r/2)<R) (h12 : lam 1≤lam 2) (hε : lam 0≤5/33)
    (hL : ∀ x∈T,∀ y∈T,LocalSilhouette P U D (y-x)) :
    T.card≤31 := by
  by_contra! hbig
  obtain ⟨W,hSpan⟩ := F.exists_half_walk B M C hR 30 (by omega)
  let sec (i : ℕ) := smallSectorIndex (W.phase i)
  have hwindow : ∀ i∈Finset.range 31,sec 0≤sec i ∧ sec i≤sec 0+3 := by
    intro i hi
    have hine : i≤30 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact smallSectorIndex_within_half_turn (W.phase_nonneg 0 (by omega))
      (W.phase_mono (Nat.zero_le _) hine) ((W.phase_mono hine le_rfl).trans (by linarith only [hSpan]))
  have hCap : ∀ j∈Finset.Icc (sec 0) (sec 0+3),
      ((Finset.range 31).filter (fun i => sec i=j)).card≤smallSectorBaseCap j := by
    intro j _
    have h := W.sector_cap F B M h12 hε (fun x hx y hy => Or.inl (hL x hx y hy)) (fun _ => true)
      (fun i hi _ => hL _ (W.marked i (by omega)) _ (W.marked (i+1) (by omega))) j
    change ((Finset.range 31).filter (fun i => sec i=j)).card≤smallSectorBaseCap j+
      (((Finset.range 31).filter (fun i => sec i=j)).filter (fun _ => true=false)).card at h
    simpa using h
  have H := half_turn_card_le30_of_sector_caps (Finset.range 31) sec (sec 0) hwindow hCap
  simp at H

end TruthMines.FewDistances.ThreeDistance64
