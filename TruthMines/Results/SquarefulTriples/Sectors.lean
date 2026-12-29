module

public import TruthMines.Results.SquarefulTriples.Radius

/-!
# The two open quadrants and the two axial directions
-/

@[expose] public section

namespace SquarefulTriples

variable {u : Dir} {w v : ℕ × ℕ} {b c : Bool} {m : ℕ}

def PositivePair (w : ℕ × ℕ) := 0 < w.1 ∧ 0 < w.2 ∧ Nat.Coprime w.1 w.2

def orient (b : Bool) (w : ℕ × ℕ) : Dir := (w.1,if b then -(w.2 : ℤ) else w.2)

lemma orient_canonical (b : Bool) (hw : PositivePair w) : Canonical (orient b w) := by
  refine ⟨?_,Or.inl (by exact_mod_cast hw.1 : (0 : ℤ) < w.1)⟩
  cases b <;> simpa [orient,Int.isCoprime_iff_nat_coprime] using hw.2.2

lemma orient_unique (hw : PositivePair w) (hv : PositivePair v)
    (h : orient b w = orient c v) : b = c ∧ w = v := by
  have hh := hw.2.1
  have hh' := hv.2.1
  have : w.1 = v.1 := by exact_mod_cast (Prod.mk.inj h).1
  have hy := (Prod.mk.inj h).2
  cases b <;> cases c <;> simp only [Bool.false_eq_true,ite_true,ite_false] at hy ⊢
  all_goals first | omega | exact ⟨trivial,Prod.ext this (by omega)⟩

lemma orient_quad (f : Form) (b : Bool) (w : ℕ × ℕ) :
    f.sqDir (orient b w) = f.quad w.1 w.2 := by
  cases b <;> simp [Form.sqDir, orient, TruthMines.Core.NumberTheory.Campana.Form.quad]

lemma orient_class {f : Form} (s : f.Seed) (b : Bool)
    (h : residue s.period w = residue s.period v) :
    s.classOf (orient b w) = s.classOf (orient b v) := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  cases b <;> simp [Form.Seed.classOf,orient,h₁,h₂]

lemma residue_coprime (hw : PositivePair w) :
    IsCoprime (residue m w).1 (residue m w).2 := by
  simpa only [residue,Int.coe_castRingHom,Int.cast_natCast] using
    (hw.2.2.isCoprime.map (Int.castRingHom (ZMod m)))

lemma split_direction (hu : Canonical u) :
    u = (1,0) ∨ u = (0,1) ∨ ∃ b w, PositivePair w ∧ orient b w = u := by
  have h := Int.isCoprime_iff_nat_coprime.mp hu.1
  have he := hu.2
  by_cases hx : u.1 = 0
  · have hy : u.2.natAbs = 1 := by simpa [hx] using h
    exact .inr (.inl (Prod.ext hx (by dsimp; omega)))
  by_cases hy : u.2 = 0
  · have hx' : u.1.natAbs = 1 := by simpa [hy] using h
    exact .inl (Prod.ext (by dsimp; omega) hy)
  refine .inr (.inr ⟨decide (u.2 < 0),(u.1.natAbs,u.2.natAbs),
    ⟨by dsimp; omega,by dsimp; omega,h⟩,?_⟩)
  ext <;> simp only [orient,decide_eq_true_eq] <;> (try split_ifs) <;> omega

end SquarefulTriples
