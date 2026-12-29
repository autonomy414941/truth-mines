module

public import TruthMines.Results.SquarefulTriples.RootMap
public import Mathlib.NumberTheory.PythagoreanTriples

/-!
# The two parity charts of the standard integral cone
-/

@[expose] public section

namespace SquarefulTriples

def mixedParity (w : Dir) : Prop :=
  w.1 % 2 = 0 ∧ w.2 % 2 = 1 ∨ w.1 % 2 = 1 ∧ w.2 % 2 = 0

def primitivePair (w : Dir) := Int.gcd w.1 w.2 = 1 ∧ mixedParity w

def py (b : Bool) (w : Dir) : Coord :=
  let d := w.1^2 - w.2^2
  let t := 2*w.1*w.2
  ⟨if b then t else d,if b then d else t,w.1^2 + w.2^2⟩

def Pyth (u : Coord) := u.cone = 0 ∧ 0 < u.z ∧ u.content = 1

variable {u : Coord} {w : Dir}

lemma py_cone (b : Bool) (w : Dir) : (py b w).cone = 0 := by
  cases b <;> simp only [py,Coord.cone,Bool.false_eq_true,↓reduceIte] <;> ring

lemma py_pos (b : Bool) (h : mixedParity w) : 0 < (py b w).z := by
  change 0 < w.1^2 + w.2^2
  unfold mixedParity at h
  by_cases hz : w.1 = 0
  · have := show w.2 ≠ 0 by omega
    positivity
  positivity

lemma pyth_coprime :
    Pyth u ↔ (PythagoreanTriple u.x u.y u.z ∧ Int.gcd u.x u.y = 1) ∧ 0 < u.z := by
  have he : u.cone = 0 ↔ PythagoreanTriple u.x u.y u.z := by
    rw [Coord.cone,sub_eq_zero,sq,sq,sq]
    rfl
  rw [Pyth,he]
  constructor
  · rintro ⟨h,hz,hc⟩
    refine ⟨⟨h,Nat.eq_one_of_dvd_one ?_⟩,hz⟩
    rw [← hc,← Int.natCast_dvd_natCast,Coord.dvd_content]
    exact ⟨Int.gcd_dvd_left _ _,Int.gcd_dvd_right _ _,h.gcd_dvd⟩
  · rintro ⟨⟨h,hc⟩,hz⟩
    refine ⟨h,hz,Nat.eq_one_of_dvd_one ?_⟩
    rw [← hc,← Int.natCast_dvd_natCast]
    exact Int.dvd_coe_gcd (Coord.content_dvd u).1 (Coord.content_dvd u).2.1

lemma py_primitive (b : Bool) (h : primitivePair w) : Pyth (py b w) := by
  rw [pyth_coprime,PythagoreanTriple.coprime_classification]
  refine ⟨⟨w.1,w.2,?_,Or.inl rfl,h.1,h.2⟩,py_pos b h.2⟩
  cases b
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

lemma Pyth.exists_py (h : Pyth u) : ∃ b w, primitivePair w ∧ py b w = u := by
  rw [pyth_coprime,PythagoreanTriple.coprime_classification] at h
  obtain ⟨⟨m,n,he,hz,hg,hp⟩,hu⟩ := h
  have h₃ : u.z = m^2+n^2 := hz.resolve_right (by nlinarith [sq_nonneg m,sq_nonneg n])
  rcases he with he|he
  · exact ⟨false,(m,n),⟨hg,hp⟩,Coord.ext he.1.symm he.2.symm h₃.symm⟩
  · exact ⟨true,(m,n),⟨hg,hp⟩,Coord.ext he.1.symm he.2.symm h₃.symm⟩

end SquarefulTriples
