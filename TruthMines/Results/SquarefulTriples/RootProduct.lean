module

public import TruthMines.Results.SquarefulTriples.RootFormula

/-!
# Factoring the number of admissible frames into three root counts

For units u,v the change of variable y = u²x/v identifies
u³x² = v³ with y² = uv, including the signed third congruence.
-/

@[expose] public noncomputable section

namespace SquarefulTriples

abbrev SquareRoots (m : ℕ) (n : ℤ) := {x : ZMod m // x^2 = (n : ZMod m)}

abbrev RatioRoots (m : ℕ) (u v : ℤ) :=
  {x : ZMod m // (u : ZMod m)^3*x^2 = (v : ZMod m)^3}

def rootCount (m : ℕ) (n : ℤ) := Nat.card (SquareRoots m n)

namespace RatioRoots

variable {m : ℕ} {u v : ZMod m}

def scale (hu : IsUnit u) (hv : IsUnit v) : ZMod m ≃ ZMod m where
  toFun x := v⁻¹*(u^2*x)
  invFun y := (u^2)⁻¹*(v*y)
  left_inv x := by
    dsimp only
    rw [← mul_assoc v,ZMod.mul_inv_of_unit _ hv,one_mul,← mul_assoc,
      ZMod.inv_mul_of_unit _ (hu.pow 2),one_mul]
  right_inv y := by
    dsimp only
    rw [← mul_assoc (u^2),ZMod.mul_inv_of_unit _ (hu.pow 2),one_mul,← mul_assoc,
      ZMod.inv_mul_of_unit _ hv,one_mul]

lemma square_iff (hu : IsUnit u) (hv : IsUnit v) (x : ZMod m) :
    u^3*x^2 = v^3 ↔ (scale hu hv x)^2 = u*v := by
  have he : v * scale hu hv x = u^2*x := by
    change v * (v⁻¹ * _) = _
    rw [← mul_assoc,ZMod.mul_inv_of_unit _ hv,one_mul]
  constructor
  · intro hx
    apply (hv.pow 2).mul_left_cancel
    rw [← mul_pow,he]
    linear_combination u*hx
  · intro hx
    have hh := congrArg (fun t => v^2*t) hx
    change v^2*(scale hu hv x)^2 = v^2*(u*v) at hh
    rw [← mul_pow,he] at hh
    apply hu.mul_left_cancel
    linear_combination hh

theorem count {a b : ℤ} (ha : a.natAbs.Coprime m) (hb : b.natAbs.Coprime m) :
    Nat.card (RatioRoots m a b) = rootCount m (a*b) := by
  refine Nat.card_congr (Equiv.subtypeEquiv
    (scale (Form.unit_cast ha) (Form.unit_cast hb)) (fun x => ?_))
  push_cast
  exact square_iff _ _ _

end RatioRoots

namespace Form

lemma natural_iff (m a b : ℕ) (x : ZMod m) :
    (↑(a^3) : ZMod m) * x^2 = ↑(b^3) ↔
      (↑(a:ℤ) : ZMod m)^3*x^2 = (↑(b:ℤ) : ZMod m)^3 := by
  push_cast
  rfl

lemma negative_iff (m a b : ℕ) (x : ZMod m) :
    (↑(a^3) : ZMod m) * x^2 = -↑(b^3) ↔
      (↑(a:ℤ) : ZMod m)^3*x^2 = (↑(-(b:ℤ)) : ZMod m)^3 := by
  push_cast
  ring_nf

def ratioEquiv (f : Form) : Roots f.cube ≃
    RatioRoots (f.a^3) f.b f.c × RatioRoots (f.b^3) f.a f.c ×
      RatioRoots (f.c^3) f.a (-(f.b : ℤ)) where
  toFun s := ⟨⟨s.a,(natural_iff _ _ _ _).mp s.ha⟩,
    ⟨s.b,(natural_iff _ _ _ _).mp s.hb⟩,⟨s.c,(negative_iff _ _ _ _).mp s.hc⟩⟩
  invFun v := ⟨v.1.1,v.2.1.1,v.2.2.1,(natural_iff _ _ _ _).mpr v.1.2,
    (natural_iff _ _ _ _).mpr v.2.1.2,(negative_iff _ _ _ _).mpr v.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_roots {f : Form} (h : f.Coprime) :
    Nat.card (Roots f.cube) = rootCount (f.a^3) ((f.b:ℤ)*f.c) *
      (rootCount (f.b^3) ((f.a:ℤ)*f.c) * rootCount (f.c^3) (-(f.a:ℤ)*f.b)) := by
  rw [Nat.card_congr f.ratioEquiv,Nat.card_prod,Nat.card_prod,neg_mul,← mul_neg]
  congr 1
  · exact RatioRoots.count (by simpa using h.ab.symm.pow_right 3)
      (by simpa using h.ac.symm.pow_right 3)
  · congr 1
    · exact RatioRoots.count (by simpa using h.ab.pow_right 3)
        (by simpa using h.bc.symm.pow_right 3)
    · exact RatioRoots.count (by simpa using h.ac.pow_right 3) (by simpa using h.bc.pow_right 3)

end Form
end SquarefulTriples
