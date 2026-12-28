module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SpacetimeTranslation
public import TruthMines.Results.LatticeSpectralCondition.Statement.Defs

/-!
# Site and link geometry of the face-diagonal mirror
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory

variable (i : Fin 3)

@[simp] theorem perm_zero : perm i 0 = i.succ := Equiv.swap_apply_left _ _
@[simp] theorem perm_succ : perm i i.succ = 0 := Equiv.swap_apply_right _ _
@[simp] theorem perm_perm (j : Fin 4) : perm i (perm i j) = j := Equiv.swap_apply_self _ _ _

theorem perm_fixed {j : Fin 4} (h : ¬reversed i j) : perm i j = j :=
  Equiv.swap_apply_of_ne_of_ne (fun e => h (.inl e)) (fun e => h (.inr e))

@[simp] theorem reversed_perm (j : Fin 4) : reversed i (perm i j) ↔ reversed i j := by
  by_cases h : reversed i j
  · rcases h with h | h <;> subst j <;> simp [reversed]
  · rw [perm_fixed i h]

theorem shift_eq (x : SiteZ4) (j : Fin 4) : shiftSiteZ4 x j = x + unitStep j := by
  funext k
  by_cases h : k = j
  · subst k; simp [shiftSiteZ4, unitStep]
  · simp [shiftSiteZ4, unitStep, h, Pi.single_eq_of_ne]

theorem height_add (x y : SiteZ4) : height i (x+y) = height i x + height i y := by
  simp [height]; ring

theorem height_unit (j : Fin 4) : height i (unitStep j) = rise i j := by
  by_cases h : reversed i j
  · rcases h with h | h <;> subst j <;> simp [height, rise, reversed, unitStep]
  · have h1 : (0 : Fin 4) ≠ j := fun he => h (.inl he.symm)
    have h2 : i.succ ≠ j := fun he => h (.inr he.symm)
    simp [height, rise, h, unitStep, h1, h2, Pi.single_eq_of_ne]

theorem height_site (x : SiteZ4) : height i (site i x) = -height i x := by
  simp [height, site, reversed, add_comm]

theorem site_fixed {x : SiteZ4} (hx : height i x = 0) : site i x = x := by
  unfold height at hx
  funext j
  by_cases h : reversed i j
  · rcases h with h | h <;> subst j <;> simp [site, reversed] <;> omega
  · simp [site, h, perm_fixed i h]

@[simp] theorem site_site (x : SiteZ4) : site i (site i x) = x := by
  funext j
  by_cases h : reversed i j <;> simp [site, h]

theorem site_add (x y : SiteZ4) : site i (x+y) = site i x + site i y := by
  funext j
  by_cases h : reversed i j <;> simp [site, h, add_comm]

theorem site_sub (x y : SiteZ4) : site i (x-y) = site i x - site i y := by
  rw [eq_sub_iff_add_eq, ← site_add, sub_add_cancel]

theorem site_unit (j : Fin 4) : site i (unitStep j) =
    if reversed i j then -unitStep (perm i j) else unitStep (perm i j) := by
  funext k
  by_cases h : k = perm i j
  · subst k
    by_cases h : reversed i j <;> simp [site, unitStep, h]
  · have h' : perm i k ≠ j := fun e => h (by rw [← e, perm_perm])
    by_cases hj : reversed i j <;>
      simp [site, unitStep, h, h', hj, Pi.single_eq_of_ne]

theorem site_back (j : Fin 4) : site i (back i j) = -back i (perm i j) := by
  by_cases h : reversed i j
  · simp [back, h, site_unit]
  · simp [back, h, site, funext_iff]

@[simp] theorem edge_edge (e : LinkZ4) : edge i (edge i e) = e := by
  simp [edge, site_sub, site_back]

theorem level_edge (e : LinkZ4) : level i (edge i e) = -level i e := by
  have sub (x y : SiteZ4) : height i (x-y) = height i x - height i y := by
    rw [eq_sub_iff_add_eq, ← height_add, sub_add_cancel]
  simp only [level, edge, sub, height_site]
  by_cases h : reversed i e.2
  · simp [back, h, height_unit, rise]; ring
  · have h0 : height i 0 = 0 := by simp [height]
    simp [back, h, h0, rise]

theorem edge_fixed {e : LinkZ4} (h : level i e = 0) :
    edge i e = e ∧ ¬reversed i e.2 := by
  unfold level rise at h
  split_ifs at h with he
  · omega
  · exact ⟨by simp [edge, site_fixed i (by omega : height i e.1 = 0), perm_fixed i he,
      back, he], he⟩

end TruthMines.LatticeSpectralCondition.Wilson
