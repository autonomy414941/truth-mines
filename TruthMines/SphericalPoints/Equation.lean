import TruthMines.SphericalPoints.Growth

/-!
# Integral equations and the height on real points
-/

noncomputable section

open Finset Polynomial

namespace SphericalPoints

instance : Nonempty Slot := ⟨.a⟩

structure Equation where
  A : Slot → ℤ
  nz : ∀ i, A i ≠ 0

namespace Equation

variable (e : Equation)

def charge : ℕ := 2 + ∏ i, (e.A i).natAbs

def W : ℝ := e.charge

def real (i : Slot) : ℝ := e.A i

lemma abs_real (i : Slot) : |e.real i| = (e.A i).natAbs := by simp [real]

lemma real_ne (i : Slot) : e.real i ≠ 0 := Int.cast_ne_zero.mpr (e.nz i)

lemma rat_ne (i : Slot) : cast e.A i ≠ 0 := Int.cast_ne_zero.mpr (e.nz i)

lemma lower (i : Slot) : 1 ≤ |e.real i| := by
  rw [e.abs_real]
  exact_mod_cast Int.natAbs_pos.mpr (e.nz i)

lemma ge : 2 ≤ e.W := by
  unfold W charge
  push_cast
  exact le_add_of_nonneg_right (by positivity)

lemma one_le : 1 ≤ e.W := one_le_two.trans e.ge

lemma pos : 0 < e.W := zero_lt_one.trans_le e.one_le

lemma upper (i : Slot) : |e.real i| ≤ e.W := by
  rw [e.abs_real, W, charge]
  have h : (e.A i).natAbs ≤ ∏ j, (e.A j).natAbs :=
    Nat.le_of_dvd (prod_pos (fun j _ => Int.natAbs_pos.mpr (e.nz j)))
      (dvd_prod_of_mem _ (mem_univ i))
  exact_mod_cast h.trans (Nat.le_add_left _ _)

end Equation

def budget {ι : Type*} (e : ι → Equation) : Budget ι :=
  ⟨fun i => (e i).W, fun i => (e i).ge⟩

def term (s : Signature) (e : Equation) (x : Slot → ℝ) (i : Slot) :=
  |e.real i| * |x i|^s.p i

def height (s : Signature) (e : Equation) (x : Slot → ℝ) :=
  univ.sup' univ_nonempty (term s e x)

lemma term_le (s : Signature) (e : Equation) (x : Slot → ℝ) (i : Slot) :
    term s e x i ≤ height s e x := le_sup' (term s e x) (mem_univ i)

lemma exists_max (s : Signature) (e : Equation) (x : Slot → ℝ) :
    ∃ i, term s e x i = height s e x := by
  obtain ⟨i,_,h⟩ := exists_max_image univ (term s e x) univ_nonempty
  exact ⟨i, (term_le s e x i).antisymm (sup'_le _ _ h)⟩

lemma height_le {s : Signature} {e : Equation} {x : Slot → ℝ} {a : ℝ} :
    height s e x ≤ a ↔ ∀ i, term s e x i ≤ a := by
  simp [height, sup'_le_iff]

lemma term_smul (s : Signature) (e : Equation) (F : Slot → ℝ[X])
    (u : ℝ × ℝ) (r : ℝ) (i : Slot) :
    term s e (coords s F (r*u.1,r*u.2)) i = |r|^s.m * term s e (coords s F u) i := by
  simp only [term, coords, hom_smul, abs_mul, abs_pow, mul_pow, ← pow_mul, s.product]
  ring

end SphericalPoints
