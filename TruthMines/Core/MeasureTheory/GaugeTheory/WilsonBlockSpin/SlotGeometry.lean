module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.FourAxis
public import TruthMines.Core.MeasureTheory.GaugeTheory.PlaquetteIncidence

/-! # Independent slots of aligned straight Wilson blocking

Actual fine links belonging to the aligned coarse paths. Distinct coarse
paths never share a positive fine link. Along one straight path no
plaquette contains two distinct links of that path.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Function
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockMixing
open TruthMines.Core.MeasureTheory.GaugeTheory.WilsonGradient
variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (b : ℕ) [NeZero b]

/-- The `j`th positively oriented fine link of an actual straight block path. -/
def blockSlot (e : Link4D L) (j : Fin b) : Link4D (straightBlockFineDim b L) :=
  (shiftSiteN (straightBlockBase b e.1) e.2 j.val, e.2)

theorem blockSlot_injective :
    Function.Injective (fun p : Link4D L × Fin b => blockSlot b p.1 p.2) := by
  rintro ⟨⟨x,μ⟩,j⟩ ⟨⟨y,ν⟩,k⟩ h
  have hμ : μ = ν := congrArg Prod.snd h
  subst ν
  have hx := congrArg (fun e : Link4D (straightBlockFineDim b L) => (e.1 μ).val) h
  simp only [blockSlot, straightBlockBase_shiftSiteN_val b x μ j.isLt μ,
    straightBlockBase_shiftSiteN_val b y μ k.isLt μ, ite_true] at hx
  have hjk : j.val = k.val := by
    have hm := congrArg (fun n : ℕ => n % b) hx
    simpa [Nat.add_mod, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt k.isLt] using hm
  have hfin : j = k := Fin.ext hjk
  subst k
  have he : x = y := by
    funext i
    apply ZMod.val_injective
    have hv := congrArg (fun e : Link4D (straightBlockFineDim b L) => (e.1 i).val) h
    simp only [blockSlot, straightBlockBase_shiftSiteN_val b x μ j.isLt i,
      straightBlockBase_shiftSiteN_val b y μ j.isLt i] at hv
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne b)) (Nat.add_right_cancel hv)
  subst y
  rfl

/-- Set of actual fine link coordinates on the coarse edge. -/
def blockSlots (e : Link4D L) : Finset (Link4D (straightBlockFineDim b L)) :=
  Finset.univ.image (blockSlot b e)

theorem mem_blockSlots (e : Link4D L) (f : Link4D (straightBlockFineDim b L)) :
    f ∈ blockSlots b e ↔ ∃ j : Fin b, blockSlot b e j = f := by
  simp [blockSlots]

theorem card_blockSlots (e : Link4D L) : (blockSlots b e).card = b := by
  rw [blockSlots, Finset.card_image_of_injective]
  · simp
  · intro j k h
    have heq : (e,j) = (e,k) := blockSlot_injective b h
    exact congrArg Prod.snd heq

theorem disjoint_blockSlots {e e' : Link4D L} (h : e ≠ e') :
    Disjoint (blockSlots b e) (blockSlots b e') := by
  refine Finset.disjoint_left.mpr ?_
  intro f hf hg
  obtain ⟨j,hj⟩ := (mem_blockSlots b e f).mp hf
  obtain ⟨k,hk⟩ := (mem_blockSlots b e' f).mp hg
  have heq : (e,j) = (e',k) := blockSlot_injective b (hj.trans hk.symm)
  exact h (congrArg Prod.fst heq)

/-- The positive occurrences of one direction on one plaquette have the
same coordinate in that direction. This includes thin and wrapped tori. -/
private theorem plaquetteEdge_direction_coordinate {K : Fin 4 → ℕ}
    (p : Plaquette4D K) (i j : Fin 4)
    (h : (plaquetteEdge p i).2 = (plaquetteEdge p j).2) :
    (plaquetteEdge p i).1 (plaquetteEdge p i).2 =
      (plaquetteEdge p j).1 (plaquetteEdge p i).2 := by
  rcases p with ⟨⟨x,μ,ν⟩,hμν⟩
  have hne : μ ≠ ν := ne_of_lt hμν
  fin_cases i <;> fin_cases j <;>
    simp [plaquetteEdge, shiftSite, hne, hne.symm] at h ⊢

/-- Distinct straight-slot coordinates on one coarse path cannot interact
in one elementary Wilson plaquette. -/
theorem blockSlots_unique_in_face (e : Link4D L) (p : Plaquette4D (straightBlockFineDim b L))
    (i j : Fin 4) (hi : plaquetteEdge p i ∈ blockSlots b e)
    (hj : plaquetteEdge p j ∈ blockSlots b e) :
    plaquetteEdge p i = plaquetteEdge p j := by
  obtain ⟨a,ha⟩ := (mem_blockSlots b e _).mp hi
  obtain ⟨c,hc⟩ := (mem_blockSlots b e _).mp hj
  have hd : (plaquetteEdge p i).2 = (plaquetteEdge p j).2 := by
    rw [←ha, ←hc]; rfl
  have hx := plaquetteEdge_direction_coordinate p i j hd
  rw [←ha, ←hc] at hx
  have hv := congrArg ZMod.val hx
  simp only [blockSlot, straightBlockBase_shiftSiteN_val b e.1 e.2 a.isLt e.2,
    straightBlockBase_shiftSiteN_val b e.1 e.2 c.isLt e.2, ite_true] at hv
  have hac : a = c := Fin.ext (Nat.add_left_cancel hv)
  rw [←ha, ←hc, hac]

variable {N : ℕ}

/-- Replacing a fine link on a straight path changes its ordered holonomy
by replacing exactly that one factor, leaving all other paths unchanged. -/
theorem straightBlockConfig_update_slot (U : GaugeConfig N (straightBlockFineDim b L))
    (e : Link4D L) (j : Fin b) (a : SUN N) :
    straightBlockConfig b 0 (Function.update U (blockSlot b e j) a) =
      Function.update (straightBlockConfig b 0 U) e
        (straightHolonomy U e.2 j.val (straightBlockBase b e.1) * a *
          straightHolonomy U e.2 (b - j.val - 1)
            (shiftSiteN (straightBlockBase b e.1) e.2 (j.val + 1))) := by
  let W := Function.update U (blockSlot b e j) a
  funext d
  by_cases hd : d = e
  · subst d
    rw [Function.update_self]
    simp only [straightBlockConfig, add_zero]
    let x := straightBlockBase b e.1
    have hb : b = j.val + (1 + (b-j.val-1)) := by omega
    have hpre : straightHolonomy W e.2 j.val x = straightHolonomy U e.2 j.val x := by
      apply straightHolonomy_congr_slots
      intro k hk
      have hk' : k < b := hk.trans j.isLt
      have hne : (shiftSiteN x e.2 k,e.2) ≠ blockSlot b e j := by
        intro h
        have heq : (e, (⟨k,hk'⟩ : Fin b)) = (e,j) := blockSlot_injective b h
        have hh := congrArg (fun q : Link4D L × Fin b => q.2.val) heq
        change k = j.val at hh
        omega
      exact Function.update_of_ne hne _ _
    have hpost : straightHolonomy W e.2 (b-j.val-1) (shiftSiteN x e.2 (j.val+1)) =
        straightHolonomy U e.2 (b-j.val-1) (shiftSiteN x e.2 (j.val+1)) := by
      apply straightHolonomy_congr_slots
      intro k hk
      have hk' : j.val + 1 + k < b := by omega
      rw [← shiftSiteN_add]
      have hne : (shiftSiteN x e.2 (j.val+1+k),e.2) ≠ blockSlot b e j := by
        intro h
        have heq : (e, (⟨j.val+1+k,hk'⟩ : Fin b)) = (e,j) := blockSlot_injective b h
        have hh := congrArg (fun q : Link4D L × Fin b => q.2.val) heq
        change j.val + 1 + k = j.val at hh
        omega
      exact Function.update_of_ne hne _ _
    have hm : W (shiftSiteN x e.2 j.val,e.2) = a := Function.update_self _ _ _
    change straightHolonomy W e.2 b x =
      straightHolonomy U e.2 j.val x * a * straightHolonomy U e.2 (b-j.val-1) (shiftSiteN x e.2 (j.val+1))
    have hsplit := congrArg (fun n : ℕ => straightHolonomy W e.2 n x) hb
    rw [hsplit, straightHolonomy_add, straightHolonomy_add]
    rw [hpre, ← shiftSiteN_add, hpost]
    simp only [straightHolonomy, mul_one, hm, mul_assoc]
  · rw [Function.update_of_ne hd]
    simp only [straightBlockConfig, add_zero]
    apply straightHolonomy_congr_slots
    intro k hk
    have hne : (shiftSiteN (straightBlockBase b d.1) d.2 k,d.2) ≠ blockSlot b e j := by
      intro h
      apply hd
      have heq : (d, (⟨k,hk⟩ : Fin b)) = (e,j) := blockSlot_injective b h
      exact congrArg Prod.fst heq
    exact Function.update_of_ne hne _ _

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockMixing
