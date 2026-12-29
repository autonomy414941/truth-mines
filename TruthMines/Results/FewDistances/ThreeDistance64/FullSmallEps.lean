module

public import TruthMines.Results.FewDistances.ThreeDistance64.ExteriorSmallEps

/-! # A closed forty-eight-edge walk may be cut at a small-epsilon sector boundary -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Fin 3 → E} {U D : E} {S : Set E} {T : Finset E}
variable {α β r R : ℝ} {lam : Fin 3 → ℝ}
variable {C : AxialChart P U D}

/-- When closing two repeated marks are present, rotation reads
exactly the original rays, with one phase period added after the cut. -/
theorem ExteriorWalk.exists_rotated_small_sector_walk
    (W : ExteriorWalk C T 48) (h₄₈ : W.marks 48=W.marks 0) (h₄₉ : W.marks 49=W.marks 1)
    (hφ : W.phase 48=W.phase 0+6) :
    ∃ (V : ExteriorWalk C T 47) (a k : ℕ),a<48 ∧
      (∀ i,i≤48 → V.marks i=W.marks ((a+i)%48)) ∧
      ∀ i,i<48 → k≤smallSectorIndex (V.phase i) ∧ smallSectorIndex (V.phase i)≤k+5 := by
  classical
  let sec := smallSectorIndex ∘ W.phase
  have hMon (i j : ℕ) (hij : i≤j) (hj : j≤48) : sec i≤sec j := W.sector_mono hij hj
  have hS : sec 48=sec 0+6 := by
    change smallSectorIndex (W.phase 48)=smallSectorIndex (W.phase 0)+6
    rw [hφ,show W.phase 0+6=(W.phase 0+3)+3 by ring,
      smallSectorIndex_add_three (by have H := W.phase_nonneg 0 (by omega); positivity),
      smallSectorIndex_add_three (W.phase_nonneg 0 (by omega))]
  let H := (Finset.range 48).filter (fun i => sec 0 < sec i)
  let a := if h : H.Nonempty then H.min' h else 0
  have hA (h : H.Nonempty) : a∈H := by simpa only [a,dite_eq_left h] using Finset.min'_mem H h
  have ha : a<48 := by
    by_cases h : H.Nonempty
    · exact Finset.mem_range.mp (Finset.mem_filter.mp (hA h)).1
    · simp [a,h]
  have hA0 (j : ℕ) (hj : j<a) : sec j=sec 0 := by
    have hm := hMon 0 j (by omega) (by omega)
    apply le_antisymm _ hm
    by_contra! hgt
    have hJ : j∈H := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hj.trans ha),hgt⟩
    have hn : H.Nonempty := ⟨j,hJ⟩
    have hh := H.min'_le j hJ
    rw [← show a=H.min' hn by simp only [a,dite_eq_left hn]] at hh
    omega
  have hK1 : H.Nonempty → sec 0+1≤sec a :=
    fun h => (Finset.mem_filter.mp (hA h)).2
  have hS0 : ¬H.Nonempty → ∀ j<48,sec j=sec 0 := by
    intro h j hj
    have hm := hMon 0 j (by omega) (by omega)
    apply le_antisymm _ hm
    by_contra! hh
    exact h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj,hh⟩⟩
  let g (i : ℕ) : ℕ := (a+i)%48
  let p (i : ℕ) := W.marks (g i)
  let ψ (i : ℕ) := if a+i<48 then W.phase (a+i) else W.phase (a+i-48)+6
  have hWrap (j : ℕ) (hj : j≤49) : W.marks (j%48)=W.marks j := by
    by_cases h : j<48
    · rw [Nat.mod_eq_of_lt h]
    · have hh : j=48 ∨ j=49 := by omega
      rcases hh with rfl|rfl
      · simpa using h₄₈.symm
      · simpa using h₄₉.symm
  have hLink (i l : ℕ) (hl : l≤2) : p (i+l)=W.marks (g i+l) := by
    change W.marks ((a+(i+l))%48)=_
    have he : (a+(i+l))%48=(g i+l)%48 := by
      unfold g
      omega
    rw [he,hWrap _ (by have H := Nat.mod_lt (a+i) (by decide : 0<48); unfold g; omega)]
  have hLink1 (i : ℕ) : p (i+1)=W.marks (g i+1) := hLink i 1 (by decide)
  have hLink2 (i : ℕ) : p (i+2)=W.marks (g i+2) := hLink i 2 le_rfl
  have hg (i : ℕ) : g i<48 := Nat.mod_lt _ (by decide)
  have hRay (i : ℕ) (hi : i≤47) : liftedHexPhase (ψ i)=liftedHexPhase (W.phase (g i)) := by
    by_cases h : a+i<48
    · rw [show ψ i=W.phase (a+i) by simp [ψ,h],show g i=a+i from Nat.mod_eq_of_lt h]
    · have he : g i=a+i-48 := by unfold g; omega
      rw [show ψ i=W.phase (a+i-48)+6 by simp [ψ,h],← he,liftedHexPhase_add_six (W.phase_nonneg _ (by have := hg i; omega))]
  have hNonneg (i : ℕ) (hi : i≤47) : 0≤ψ i := by
    unfold ψ
    split_ifs with h
    · exact W.phase_nonneg (a+i) (by omega)
    · linarith only [W.phase_nonneg (a+i-48) (by omega)]
  have hForward (i : ℕ) (hi : i<47) : ψ i<ψ (i+1) ∧ ψ (i+1)-ψ i<3 := by
    by_cases h : a+i<47
    · have h' : a+(i+1)<48 := by omega
      simpa only [ψ,if_pos (show a+i<48 by omega),if_pos h',Nat.add_assoc] using W.phase_forward (a+i) (by omega)
    · by_cases h' : a+i=47
      · have h'' : a+(i+1)=48 := by omega
        rw [show ψ i=W.phase 47 by simp [ψ,h'],show ψ (i+1)=W.phase 48 by simp [ψ,h'',hφ]]
        exact W.phase_forward 47 (by decide)
      · have h₁ : ¬a+i<48 := by omega
        have h₂ : ¬a+(i+1)<48 := by omega
        have h₃ : a+(i+1)-48=(a+i-48)+1 := by omega
        simp only [ψ,if_neg h₁,if_neg h₂,h₃,add_lt_add_iff_right]
        have H := W.phase_forward (a+i-48) (by omega)
        refine ⟨H.1,by linarith only [H.2]⟩
  let V : ExteriorWalk C T 47 :=
    ⟨p,ψ,(fun i _ => W.marked _ (by have := hg i; omega)),hNonneg,hForward,
      (fun i _ => by rw [hLink1]; exact W.projected_ne _ (by have := hg i; omega)),
      (fun i hi => by rw [hRay i hi,hLink1]; exact W.lifted _ (by have := hg i; omega)),
      (fun i _ => by rw [hLink1,hLink2]; exact W.positive_turn _ (hg i))⟩
  refine ⟨V,a,sec a,ha,(fun _ _ => rfl),?_⟩
  intro i hi
  change sec a≤smallSectorIndex (ψ i) ∧ smallSectorIndex (ψ i)≤sec a+5
  by_cases h₁ : a+i<48
  · rw [show ψ i=W.phase (a+i) by simp [ψ,h₁]]
    change sec a≤sec (a+i) ∧ sec (a+i)≤sec a+5
    refine ⟨hMon a (a+i) (by omega) (by omega),?_⟩
    by_cases h : H.Nonempty
    · have hU := hMon (a+i) 48 (by omega) le_rfl
      have hB := hK1 h
      omega
    · have hl := hS0 h (a+i) h₁
      have ha' := hS0 h a ha
      omega
  · have hJ : a+i-48<a := by omega
    have hNS : H.Nonempty := by
      by_contra! h
      have he : a=0 := by simp [a,h]
      omega
    rw [show ψ i=W.phase (a+i-48)+6 by simp [ψ,h₁],
      show W.phase (a+i-48)+6=(W.phase (a+i-48)+3)+3 by ring,
      smallSectorIndex_add_three (by have H := W.phase_nonneg (a+i-48) (by omega); positivity),
      smallSectorIndex_add_three (W.phase_nonneg (a+i-48) (by omega))]
    change sec a≤sec (a+i-48)+3+3 ∧ sec (a+i-48)+3+3≤sec a+5
    have hLower := hMon a 48 ha.le le_rfl
    have hUpper := hK1 hNS
    rw [hA0 _ hJ]
    omega

private theorem consecutive_triple_budget (j : ℕ) :
    smallSectorBaseCap j+smallSectorBaseCap (j+1)+smallSectorBaseCap (j+2)=21 := by
  have h : j%3=0 ∨ j%3=1 ∨ j%3=2 := by omega
  rcases h with h|h|h
  · have h₁ : (j+1)%3=1 := by omega
    have h₂ : (j+2)%3=2 := by omega
    simp [smallSectorBaseCap,h,h₁,h₂]
  · have h₁ : (j+1)%3=2 := by omega
    have h₂ : (j+2)%3=0 := by omega
    simp [smallSectorBaseCap,h,h₁,h₂]
  · have h₁ : (j+1)%3=0 := by omega
    have h₂ : (j+2)%3=1 := by omega
    simp [smallSectorBaseCap,h,h₁,h₂]

/-- The base capacity plus the number of false locality flags is the
complete budget of a small-epsilon six-sector window. -/
theorem full_turn_card_le_42_add_cross {ι : Type*} (I : Finset ι) (s : ι → ℕ)
    (loc : ι → Bool) (k : ℕ)
    (hw : ∀ i∈I,k≤s i ∧ s i≤k+5)
    (hcap : ∀ j∈Finset.Icc k (k+5),(I.filter (fun i => s i=j)).card≤
      smallSectorBaseCap j+((I.filter (fun i => s i=j)).filter (fun i => loc i=false)).card) :
    I.card≤42+(I.filter (fun i => loc i=false)).card := by
  let K := Finset.Icc k (k+5)
  let Q := I.filter (fun i => loc i=false)
  have hS : I.card=∑ j∈K,(I.filter (fun i => s i=j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun i hi => Finset.mem_Icc.mpr (hw i hi))
  have hQ : Q.card=∑ j∈K,(Q.filter (fun i => s i=j)).card :=
    Finset.card_eq_sum_card_fiberwise (fun i hi => Finset.mem_Icc.mpr (hw i (Finset.mem_filter.mp hi).1))
  have he (j : ℕ) : (I.filter (fun i => s i=j)).filter (fun i => loc i=false)=Q.filter (fun i => s i=j) := by
    ext i
    simp only [Q,Finset.mem_filter]
    tauto
  have hI : K={k,k+1,k+2,k+3,k+4,k+5} := by
    ext i
    simp only [K,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]
    omega
  have hSum : ∑ j∈K,smallSectorBaseCap j=42 := by
    rw [hI,Finset.sum_insert (by simp <;> omega),Finset.sum_insert (by simp <;> omega),
      Finset.sum_insert (by simp <;> omega),Finset.sum_insert (by simp <;> omega),
      Finset.sum_insert (by simp <;> omega),Finset.sum_singleton]
    have h₁ := consecutive_triple_budget k
    have h₂ := consecutive_triple_budget (k+3)
    rw [show k+3+1=k+4 by omega,show k+3+2=k+5 by omega] at h₂
    omega
  have h := Finset.sum_le_sum (fun j hj => by rw [← he j]; exact hcap j hj)
    (s := K) (f := fun j => (I.filter (fun i => s i=j)).card)
    (g := fun j => smallSectorBaseCap j+(Q.filter (fun i => s i=j)).card)
  rw [← hS,Finset.sum_add_distrib,hSum,← hQ] at h
  exact h

private theorem rotate_edge_filter_card_le (p : ℕ → ℕ → Prop) [∀ i j,Decidable (p i j)]
    {a : ℕ} (ha : a<48) :
    ((Finset.range 48).filter (fun i => p ((a+i)%48) (((a+i)%48)+1))).card ≤
      ((Finset.range 48).filter (fun i => p i (i+1))).card := by
  let Q := (Finset.range 48).filter (fun i => p i (i+1))
  let V := (Finset.range 48).filter (fun i => p ((a+i)%48) (((a+i)%48)+1))
  let g (i : ℕ) := (a+i)%48
  have hI : Set.InjOn g (V : Set ℕ) := by
    intro i hi j hj he
    have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    unfold g at he
    omega
  have hSub : V.image g⊆Q := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),(Finset.mem_filter.mp hi).2⟩
  rw [← Finset.card_image_of_injOn hI]
  exact Finset.card_le_card hSub

theorem ExteriorWalk.false_of_full_turn_small_epsilon
    (W : ExteriorWalk C T 48) (F : ExteriorPatch P U D S T R)
    (B : BipyramidBalance P U D lam α β) (M : EquilateralBipyramid P U D r)
    (h₄₈ : W.marks 48=W.marks 0) (h₄₉ : W.marks 49=W.marks 1)
    (hφ : W.phase 48=W.phase 0+6) (h12 : lam 1≤lam 2) (hε : lam 0≤5/33)
    (hL : ∀ x∈T,∀ y∈T,LocalSilhouette P U D (y-x) ∨ |C.height (y-x)|≤(2/3)*(‖y-x‖/r))
    {κ : Type*} [DecidableEq κ] (col : E → κ)
    (hLoc : ∀ x∈T,∀ y∈T,col x=col y → LocalSilhouette P U D (y-x))
    (hCross : ((Finset.range 48).filter (fun i => col (W.marks i)≠col (W.marks (i+1)))).card≤5) :
    False := by
  obtain ⟨V,a,k,ha,hA,hWin⟩ := W.exists_rotated_small_sector_walk h₄₈ h₄₉ hφ
  let s (i : ℕ) := smallSectorIndex (V.phase i)
  let loc (i : ℕ) : Bool := decide (col (V.marks i)=col (V.marks (i+1)))
  have hVL (i : ℕ) (hi : i≤47) (hl : loc i=true) : LocalSilhouette P U D (V.edge i) :=
    hLoc _ (V.marked i (by omega)) _ (V.marked (i+1) (by omega)) (of_decide_eq_true hl)
  have hCap (j : ℕ) (hj : j∈Finset.Icc k (k+5)) :=
    V.sector_cap F B M h12 hε hL loc hVL j
  have hN := full_turn_card_le_42_add_cross (Finset.range 48) s loc k
    (fun i hi => hWin i (Finset.mem_range.mp hi)) hCap
  have hEQ (i : ℕ) (hi : i<48) :
      (loc i=false) ↔ col (W.marks ((a+i)%48))≠col (W.marks (((a+i)%48)+1)) := by
    have hmod : (a+(i+1))%48=(((a+i)%48)+1)%48 := by omega
    have hW : W.marks ((((a+i)%48)+1)%48)=W.marks (((a+i)%48)+1) := by
      by_cases h' : ((a+i)%48)+1<48
      · rw [Nat.mod_eq_of_lt h']
      · have he : ((a+i)%48)+1=48 := by have := Nat.mod_lt (a+i) (by decide : 0<48); omega
        rw [he]
        simpa using h₄₈.symm
    unfold loc
    rw [hA i (by omega),hA (i+1) (by omega),hmod,hW]
    simp
  have hEQ' : (Finset.range 48).filter (fun i => loc i=false)=
      (Finset.range 48).filter (fun i => col (W.marks ((a+i)%48))≠col (W.marks (((a+i)%48)+1))) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    exact and_congr_right (hEQ i)
  have hK := (rotate_edge_filter_card_le (fun i j => col (W.marks i)≠col (W.marks j)) ha).trans hCross
  rw [hEQ',Finset.card_range] at hN
  omega

end TruthMines.FewDistances.ThreeDistance64
