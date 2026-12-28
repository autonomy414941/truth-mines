module

public import TruthMines.Results.SquarefulTriples.Statement
public import TruthMines.Results.SquarefulTriples.LocalRoots

/-!
# The obstruction modulo four

When all three signed odd coefficients agree modulo four, a point on
the cone must be even. In the frame of any root system there would be
an isotropic vector pairing to the full odd index, a contradiction.
-/

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form}

lemma odd_parts (ho : ¬2 ∣ f.weight) : (¬2 ∣ f.a) ∧ (¬2 ∣ f.b) ∧ ¬2 ∣ f.c := by
  simpa only [TruthMines.Core.NumberTheory.Campana.Form.weight,Nat.prime_two.dvd_mul,
    not_or,and_assoc] using ho

private lemma even_vector (ho : ¬2 ∣ f.weight) (hb : f.Obstruction)
    {v : Coord} (hv : f.cube.value v = 0) : 2 ∣ v.x ∧ 2 ∣ v.y ∧ 2 ∣ v.z := by
  have ha : IsUnit (f.a : ZMod 4) := (ZMod.isUnit_iff_coprime _ _).mpr
    ((Nat.prime_two.coprime_iff_not_dvd.mpr (odd_parts ho).1).symm.pow_right 2)
  have he := congrArg (fun t : ℤ => (t : ZMod 4)) hv
  change ((↑(f.a^3) * v.x^2 + ↑(f.b^3) * v.y^2 - ↑(f.c^3) * v.z^2 : ℤ) : ZMod 4) = ↑(0:ℤ) at he
  push_cast at he
  have hc : (f.c : ZMod 4) = -f.a := by rw [hb.1,hb.2,neg_neg]
  rw [hc,← hb.1] at he
  have ht : (4 : ℤ) ∣ v.x^2+v.y^2+v.z^2 := by
    change (↑(4 : ℕ) : ℤ) ∣ _
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    apply (ha.pow 3).mul_left_cancel
    linear_combination he
  have := sq_mod_four v.x
  have := sq_mod_four v.y
  have := sq_mod_four v.z
  omega

theorem no_roots (h : f.Coprime) (ho : ¬2 ∣ f.weight) (hb : f.Obstruction) :
    Nat.card (Roots f.cube) = 0 := by
  have hempty : IsEmpty (Roots f.cube) := by
    constructor
    intro s
    let B := s.basisOf h.cube
    let u : Coord := ⟨1,0,1⟩
    let v := B.p.act B.q B.r u
    have hv : f.cube.value v = 0 := by
      exact (B.iso.isometry u).trans (by simp [u,Coord.cone])
    obtain ⟨hx,hy,hz⟩ := even_vector ho hb hv
    have he : f.cube.pairing B.p v = f.cube.index :=
      (B.iso.dual u).1.trans (mul_one _)
    have hd : (2 : ℤ) ∣ f.cube.index := by
      rw [← he,pairing]
      exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _))
        (dvd_mul_of_dvd_right hz _)
    have hi : f.cube.index = ↑(f.weight^3) := by
      simp [index,cube,TruthMines.Core.NumberTheory.Campana.Form.weight,mul_pow]
    rw [hi] at hd
    exact ho (Nat.prime_two.dvd_of_dvd_pow (by exact_mod_cast hd : 2 ∣ f.weight^3))
  simp

end SquarefulTriples.Form
