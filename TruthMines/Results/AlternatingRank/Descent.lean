module

public import TruthMines.Results.AlternatingRank.Residue
public import TruthMines.Results.AlternatingRank.Operator

/-!
Descent by reduction. The residue space cannot lose dimension. To see it,
take one nonzero residue, set a supporting coordinate to zero upstairs,
and induct. Every remaining residue has zero in this coordinate.
-/

@[expose] public section

open Module

namespace TruthMines.AlternatingRank

variable {ι : Type*} [Fintype ι]

theorem residue_dimension (U : Submodule Ext (ι → Ext)) :
    finrank Ext U ≤ finrank Bit (reduceSpace U) := by
  suffices hh : ∀ n : ℕ, ∀ T : Submodule Ext (ι → Ext),
      n ≤ finrank Ext T → n ≤ finrank Bit (reduceSpace T) from hh _ _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ _ => Nat.zero_le _
  | succ n ih =>
    intro T ht
    have hne : T ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at ht
      omega
    obtain ⟨x,hx,i,hi⟩ := residue_nonzero T hne
    let P : (ι → Ext) →ₗ[Ext] Ext := LinearMap.proj i
    let S := T ⊓ LinearMap.ker P
    have hd : n ≤ finrank Ext S := by
      have hh := Submodule.finrank_sup_add_finrank_inf_eq T (LinearMap.ker P)
      have hub : finrank Ext (T ⊔ LinearMap.ker P : Submodule Ext (ι → Ext)) ≤
          finrank Ext (ι → Ext) := Submodule.finrank_le _
      have hpr : finrank Ext P.range ≤ 1 :=
        (Submodule.finrank_le _).trans_eq (finrank_self _)
      have hr := P.finrank_range_add_finrank_ker
      unfold S
      omega
    have hlt : reduceSpace S < reduceSpace T := by
      constructor
      · rintro y ⟨v,hv,he⟩
        exact ⟨v,hv.1,he⟩
      · intro h
        obtain ⟨v,hv,he⟩ := h hx
        have h0 : inc (v i) = 0 := hv.2
        have hz : v i = 0 := inc_inj (h0.trans inc.map_zero.symm)
        apply hi
        rw [← he, Function.comp_apply, hz, map_zero]
    exact lt_of_le_of_lt (ih S hd) (Submodule.finrank_lt_finrank_of_lt hlt)

omit [Fintype ι] in
private theorem list_lift (U : Submodule Ext (ι → Ext)) (l : List (Bits ι))
    (h : ∀ x ∈ l, x ∈ reduceSpace U) :
    ∃ r : List (ι → Series), r.map (fun v => PowerSeries.constantCoeff ∘ v) = l ∧
      ∀ v ∈ r, inc ∘ v ∈ U := by
  induction l with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons a l ih =>
    obtain ⟨v,hv,he⟩ := h a List.mem_cons_self
    obtain ⟨r,hr,hu⟩ := ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))
    refine ⟨v::r, by rw [List.map_cons, hr, he], ?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hm
    · exact hv
    · exact hu w hm

theorem descend_zero [DecidableEq ι] (f : Bits ι → Bit) (U : Submodule Ext (ι → Ext))
    (k : ℕ) (h : ∀ us : List (ι → Ext), us.length = k → (∀ u ∈ us, u ∈ U) →
      applyList us (base ∘ f) 0 = 0) (l : List (Bits ι)) (hl : l.length = k)
    (hu : ∀ x ∈ l, x ∈ reduceSpace U) : applyList l f 0 = 0 := by
  obtain ⟨r,hr,hm⟩ := list_lift U l hu
  have he : applyList r (PowerSeries.C ∘ f) 0 = 0 := by
    apply inc_inj
    rw [apply_map, map_zero]
    apply h
    · rw [List.length_map, ← hl, ← hr, List.length_map]
    · intro u hv
      obtain ⟨v,hmv,rfl⟩ := List.mem_map.mp hv
      exact hm v hmv
  have hres := congrArg PowerSeries.constantCoeff he
  rw [apply_map, hr, map_zero] at hres
  have hcomp : PowerSeries.constantCoeff ∘ (PowerSeries.C ∘ f) = f := by
    funext x; simp
  rwa [hcomp] at hres

end TruthMines.AlternatingRank
