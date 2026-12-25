module

public import TruthMines.Results.LogBipartisation.CutPosition

/-!
# Binary assignments above and below a missing row
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

namespace Rings

open SimpleGraph

variable {m : ℕ}

def shade (j i : ℕ) (flip : Prop) : Fin 2 :=
  ⟨(j+i+(if flip then 1 else 0))%2, by omega⟩

/-- Checkerboard coloring above the missing row. -/
def plain (v : Site) := shade v.1 v.2 False

private lemma plain_site {j i : ℕ} (hj : 0 < j) :
    plain (site m j i) = shade j i False := by
  apply Fin.ext
  simp only [plain, shade, site]
  split_ifs <;> omega

lemma plain_valid {u v : Site} (e : Step m u v) (hu : 0 < u.1) :
    plain u ≠ plain v := by
  cases e with
  | along j i _ _ =>
    rw [row] at hu
    rw [plain_site hu, plain_site hu]
    simp only [shade, ne_eq, Fin.mk.injEq]
    omega
  | up j i _ _ =>
    rw [row] at hu
    rw [plain_site hu, plain_site (Nat.succ_pos _)]
    simp only [shade, ne_eq, Fin.mk.injEq]
    omega
  | across j i _ _ =>
    rw [row] at hu
    rw [plain_site hu, plain_site (Nat.succ_pos _)]
    simp only [shade, ne_eq, Fin.mk.injEq]
    omega
  | cap i _ =>
    rw [row] at hu
    rw [plain_site hu]
    simp only [pole, plain, shade, ne_eq, Fin.mk.injEq]
    omega

def inside (a : Cut m) (j i : ℕ) : Prop :=
  a.pos j < i ∧ i ≤ a.pos j + width m j

/-- Change parity on a half-contour so both traversals of the odd cycle agree. -/
def twisted (a : Cut m) (v : Site) := shade v.1 v.2 (inside a v.1 v.2)

private lemma twisted_site (ho : m%2 = 1) (a : Cut m) (j i : ℕ)
    (hi : i ≤ 2*width m j) : twisted a (site m j i) = shade j i (inside a j i) := by
  have ha := a.bound j
  apply Fin.ext
  by_cases hj : j = 0
  · subst j
    simp only [twisted, shade, inside, site, width_zero] at *
    split_ifs <;> omega
  · by_cases he : i = 2*width m j
    · subst i
      rw [wrap]
      have hb : ¬ (a.pos j < 2*width m j ∧ 2*width m j ≤ a.pos j + width m j) := by omega
      simp only [twisted, shade, inside, site, hj, false_and, ite_false, hb]
      split_ifs <;> omega
    · simp only [twisted, site, he, hj, false_and, ite_false]

private lemma along_tint (ho : m%2 = 1) (a : Cut m) {j i : ℕ}
    (hi : i < 2*width m j) (hn : ¬ a.marked j i) :
    twisted a (site m j i) ≠ twisted a (site m j (i+1)) := by
  rw [twisted_site ho a _ _ hi.le, twisted_site ho a _ _ hi]
  have he : inside a j (i+1) = inside a j i := by
    unfold Cut.marked at hn
    unfold inside
    exact propext (by omega)
  rw [he]
  simp only [shade, ne_eq, Fin.mk.injEq]
  omega

private lemma up_tint (ho : m%2 = 1) (a : Cut m) {j i : ℕ}
    (hi : i ≤ 2*width m j) :
    twisted a (site m j i) ≠ twisted a (site m (j+1) (3*i)) := by
  rw [twisted_site ho a _ _ hi, twisted_site ho a _ _ (by rw [width_succ]; omega)]
  have he : inside a (j+1) (3*i) = inside a j i := by
    have := a.refine j
    unfold inside
    rw [width_succ]
    exact propext (by omega)
  rw [he]
  simp only [shade, ne_eq, Fin.mk.injEq]
  omega

private lemma across_tint (ho : m%2 = 1) (a : Cut m) {j i : ℕ}
    (hi : i < 2*width m j) (hn : ¬ a.marked j i) :
    twisted a (site m j i) ≠ twisted a (site m (j+1) (3*i+2)) := by
  rw [twisted_site ho a _ _ hi.le, twisted_site ho a _ _ (by rw [width_succ]; omega)]
  have he : inside a (j+1) (3*i+2) = inside a j i := by
    have := a.refine j
    unfold Cut.marked at hn
    unfold inside
    rw [width_succ]
    exact propext (by omega)
  rw [he]
  simp only [shade, ne_eq, Fin.mk.injEq]
  omega
/-- The only two edges that may be monochromatic from a marked position. -/
def faults (m j i : ℕ) : Finset (Sym2 Site) :=
  {s(site m j i, site m j (i+1)), s(site m j i, site m (j+1) (3*i+2))}

lemma faults_size (m j i : ℕ) : (faults m j i).card ≤ 2 := by
  apply (card_insert_le ..).trans
  rw [card_singleton]

lemma twisted_fault (ho : m%2 = 1) (a : Cut m) {u v : Site} (e : Step m u v)
    (hu : u.1 < 2^m) (hc : twisted a u = twisted a v) :
    ∃ j i, u = site m j i ∧ a.marked j i ∧ s(u,v) ∈ faults m j i := by
  cases e with
  | along j i _ hi =>
    exact ⟨j, i, rfl, Classical.byContradiction fun hn => along_tint ho a hi hn hc, by simp [faults]⟩
  | up _ _ _ hi => exact (up_tint ho a hi hc).elim
  | across j i _ hi =>
    exact ⟨j, i, rfl, Classical.byContradiction fun hn => across_tint ho a hi hn hc, by simp [faults]⟩
  | cap => exact (lt_irrefl _ hu).elim

lemma step_order {u v : Site} (e : Step m u v) : u.1 ≤ v.1 ∧ v.1 ≤ u.1 + 1 := by
  cases e <;> simp [pole]

end Rings
end TruthMines.Results.LogBipartisation
