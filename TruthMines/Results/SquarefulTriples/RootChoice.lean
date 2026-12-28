module

public import TruthMines.Results.SquarefulTriples.RootLattice

/-!
# Recovering the roots of a point with unit coordinates
-/

@[expose] public section

namespace SquarefulTriples.Form

variable {f : Form} {v : Coord}

def Clear (f : Form) (v : Coord) :=
  v.z.natAbs.Coprime f.a ∧ v.z.natAbs.Coprime f.b ∧ v.y.natAbs.Coprime f.c

lemma unit_cast {x : ℤ} {m : ℕ} (h : x.natAbs.Coprime m) : IsUnit (x : ZMod m) := by
  have he := (ZMod.isUnit_iff_coprime _ _).mpr h
  rcases Int.natAbs_eq_iff.mp (rfl : x.natAbs = x.natAbs) with h'|h'
  · exact (congrArg (fun z : ℤ => IsUnit (z : ZMod m)) h').mpr (by simpa using he)
  · exact (congrArg (fun z : ℤ => IsUnit (z : ZMod m)) h').mpr (by simpa using he)

private lemma root_of_eq {m : ℕ} {a b x y : ZMod m} (h : a*x^2 = b*y^2)
    (hu : IsUnit y) : ∃ t, a*t^2 = b ∧ x = t*y := by
  have he : x = x*y⁻¹*y := by rw [mul_assoc,ZMod.inv_mul_of_unit _ hu,mul_one]
  refine ⟨x*y⁻¹,?_,he⟩
  apply (hu.pow 2).mul_right_cancel
  rw [mul_assoc,← mul_pow,← he,h]

lemma Clear.exists_root (h : f.Clear v) (hv : f.value v = 0) : ∃ s : Roots f, s.mem v := by
  have hz (n : ℕ) : (f.a : ZMod n)*v.x^2 + f.b*(v.y : ZMod n)^2 -
      f.c*(v.z : ZMod n)^2 = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod n) hv
    simpa only [value,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_zero,
      Int.cast_natCast] using this
  have h₁ := hz f.a
  have h₂ := hz f.b
  have h₃ := hz f.c
  rw [ZMod.natCast_self,zero_mul,zero_add,sub_eq_zero] at h₁
  rw [ZMod.natCast_self,zero_mul,add_zero,sub_eq_zero] at h₂
  rw [ZMod.natCast_self,zero_mul,sub_zero,add_eq_zero_iff_eq_neg,← neg_mul] at h₃
  obtain ⟨a,ha,ha'⟩ := root_of_eq h₁ (unit_cast h.1)
  obtain ⟨b,hb,hb'⟩ := root_of_eq h₂ (unit_cast h.2.1)
  obtain ⟨c,hc,hc'⟩ := root_of_eq h₃ (unit_cast h.2.2)
  exact ⟨⟨a,b,c,ha,hb,hc⟩,ha',hb',hc'⟩

lemma Clear.unique (h : f.Clear v) {s t : Roots f} (hs : s.mem v) (ht : t.mem v) :
    s = t :=
  Roots.ext ((unit_cast h.1).mul_right_cancel (hs.1.symm.trans ht.1))
    ((unit_cast h.2.1).mul_right_cancel (hs.2.1.symm.trans ht.2.1))
    ((unit_cast h.2.2).mul_right_cancel (hs.2.2.symm.trans ht.2.2))

end SquarefulTriples.Form
