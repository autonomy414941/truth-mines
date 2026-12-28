module

public import TruthMines.Results.SquarefulTriples.TransferContent
public import TruthMines.Results.SquarefulTriples.Evaluation

/-!
# Relating the two diagonal models

The conic with coefficients cubed uses coordinates before imposing
the three divisibilities. At a prime dividing the product, one unit
condition on the other two coordinates suffices.
-/

@[expose] public section

namespace SquarefulTriples.Form

variable {f : Form} {v p : Coord}

def cube (f : Form) : Form :=
  ⟨f.a^3,f.b^3,f.c^3,pow_pos f.ha _,pow_pos f.hb _,pow_pos f.hc _⟩

lemma Coprime.cube (h : f.Coprime) : f.cube.Coprime :=
  ⟨h.ab.pow 3 3,h.ac.pow 3 3,h.bc.pow 3 3⟩

def expand (f : Form) (v : Coord) : Coord := ⟨f.a*v.x,f.b*v.y,f.c*v.z⟩

lemma expand_inj (f : Form) : Function.Injective f.expand := by
  intro u v h
  have ha : (f.a : ℤ) ≠ 0 := by exact_mod_cast f.ha.ne'
  have hb : (f.b : ℤ) ≠ 0 := by exact_mod_cast f.hb.ne'
  have hc : (f.c : ℤ) ≠ 0 := by exact_mod_cast f.hc.ne'
  rw [expand,expand,Coord.mk.injEq] at h
  exact Coord.ext (mul_left_cancel₀ ha h.1) (mul_left_cancel₀ hb h.2.1)
    (mul_left_cancel₀ hc h.2.2)

lemma expand_onto (h : f.divisible p) : ∃ v, f.expand v = p := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩⟩ := h
  exact ⟨⟨x,y,z⟩,Coord.ext hx.symm hy.symm hz.symm⟩

lemma value_expand (f : Form) (v : Coord) : f.value (f.expand v) = f.cube.value v := by
  simp only [value,expand,cube,Nat.cast_pow]
  ring

lemma height_expand (f : Form) (v : Coord) : f.height (f.expand v) = f.cube.height v := by
  simp only [height,expand,cube,Nat.cast_pow,Int.cast_mul,Int.cast_natCast]
  ring

lemma eval_relations (h : f.Valid p) :
    Nat.Coprime (f.eval p).1 (f.eval p).2.2 ∧
    Nat.Coprime (f.eval p).2.1 (f.eval p).2.2 := by
  have he := eqn_eval.mpr h.1
  rw [← he,Nat.coprime_self_add_right,Nat.coprime_add_self_right]
  exact ⟨coprime_eval h,(coprime_eval h).symm⟩

lemma valid_coprime (h : f.Valid p) : f.Coprime :=
  ⟨Nat.Coprime.of_dvd (dvd_mul_right _ _) (dvd_mul_right _ _) (coprime_eval h),
    Nat.Coprime.of_dvd (dvd_mul_right _ _) (dvd_mul_right _ _) (eval_relations h).1,
    Nat.Coprime.of_dvd (dvd_mul_right _ _) (dvd_mul_right _ _) (eval_relations h).2⟩

private lemma abs_dvd (a : ℕ) (x : ℤ) : x.natAbs ∣ a * ((a : ℤ)*x).natAbs ^ 2 := by
  rw [Int.natAbs_mul]
  exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left _ _) (by decide : 2 ≠ 0)) _

lemma expand_clear (h : f.Valid (f.expand v)) : f.cube.Clear v := by
  obtain ⟨ha,hb⟩ := eval_relations h
  exact ⟨(Nat.Coprime.of_dvd (abs_dvd f.c v.z) (dvd_mul_right f.a _) ha.symm).pow_right 3,
    (Nat.Coprime.of_dvd (abs_dvd f.c v.z) (dvd_mul_right f.b _) hb.symm).pow_right 3,
    (Nat.Coprime.of_dvd (abs_dvd f.b v.y) (dvd_mul_right f.c _) hb).pow_right 3⟩

end SquarefulTriples.Form
