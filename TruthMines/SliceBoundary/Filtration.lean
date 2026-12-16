import TruthMines.InseparableSlice.Slice
import Mathlib.Tactic.Linarith

/-! A leading coefficient space of small codimension in a truncated
polynomial family. -/

open Module Finset TruthMines.InseparableSlice

namespace TruthMines.SliceBoundary

noncomputable section

variable {ι : Type} [Fintype ι] {K : Type} [Field K] {m : ℕ}

abbrev Blocks (ι K : Type) (m : ℕ) := Fin m → ι → K

def layer (H : Submodule K (Blocks ι K m)) (j : ℕ) : Submodule K (Blocks ι K m) where
  carrier := {x | x ∈ H ∧ ∀ i : Fin m, j ≤ i.val → x i = 0}
  zero_mem' := ⟨H.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb,hb'⟩
    exact ⟨H.add_mem ha hb, fun i h => by simp [ha' i h, hb' i h]⟩
  smul_mem' := by
    rintro c a ⟨ha,ha'⟩
    exact ⟨H.smul_mem c ha, fun i h => by simp [ha' i h]⟩

def topMap (H : Submodule K (Blocks ι K m)) (j : Fin m) :
    layer H (j.val+1) →ₗ[K] (ι → K) :=
  (LinearMap.proj j).comp (layer H (j.val+1)).subtype

theorem jump (H : Submodule K (Blocks ι K m)) (j : Fin m) :
    finrank K (layer H (j.val+1)) ≤ finrank K (layer H j.val) +
      finrank K (LinearMap.range (topMap H j)) := by
  let L := topMap H j
  let P := (layer H (j.val+1)).subtype.comp (LinearMap.ker L).subtype
  have hp : Function.Injective P :=
    Subtype.val_injective.comp Subtype.val_injective
  have hh : LinearMap.range P ≤ layer H j.val := by
    rintro _ ⟨⟨⟨x, hx, hr⟩, h⟩, rfl⟩
    refine ⟨hx, ?_⟩
    intro i hi
    by_cases he : i = j
    · subst i
      exact LinearMap.mem_ker.mp h
    · exact hr i (by change j.val ≤ i.val at hi; omega)
  have he := Submodule.finrank_mono hh
  rw [LinearMap.finrank_range_of_inj hp] at he
  rw [← L.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_le_add_right he _

theorem leading (H : Submodule K (Blocks ι K m)) (hm : 0 < m) (b : ℕ)
    (h : m * Fintype.card ι ≤ finrank K H + b) :
    ∃ (j : Fin m) (V : Submodule K (ι → K)), m * codim V ≤ b ∧
      ∀ x ∈ V, ∃ p ∈ H, p j = x ∧ ∀ i : Fin m, j < i → p i = 0 := by
  by_contra! hno
  have grow (s : ℕ) (hs : s ≤ m) :
      m * finrank K (layer H s) + s * (b+1) ≤ s * (m * Fintype.card ι) := by
    induction s with
    | zero =>
      have he : layer H 0 = ⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        rw [Submodule.mem_bot]
        exact funext fun i => hx.2 i (Nat.zero_le _)
      simp [he]
    | succ s ih =>
      let j : Fin m := ⟨s,hs⟩
      let V := LinearMap.range (topMap H j)
      have hd : b < m * codim V := by
        by_contra! hv
        obtain ⟨x, ⟨p, rfl⟩, hh⟩ := hno j V hv
        obtain ⟨i, hi, hne⟩ := hh p.val p.property.1 rfl
        exact hne (p.property.2 i hi)
      have hv := V.finrank_le
      rw [finrank_pi] at hv
      have hb : b+1 + m * finrank K V ≤ m * Fintype.card ι := by
        have := Nat.add_le_add_right hd (m * finrank K V)
        unfold codim at this
        rwa [← Nat.mul_add, Nat.sub_add_cancel hv] at this
      have hg := Nat.mul_le_mul_left m (jump H j)
      rw [Nat.mul_add] at hg
      change m * finrank K (layer H (s+1)) ≤ m * finrank K (layer H s) +
        m * finrank K V at hg
      rw [Nat.succ_mul, Nat.succ_mul]
      have := ih (by omega)
      omega
  have he : layer H m = H := by
    ext x
    exact ⟨fun h => h.1, fun h => ⟨h,fun i hi => (not_le_of_gt i.isLt hi).elim⟩⟩
  have hg := grow m le_rfl
  rw [he, ← Nat.mul_add] at hg
  have := Nat.le_of_mul_le_mul_left hg hm
  omega

end

end TruthMines.SliceBoundary
