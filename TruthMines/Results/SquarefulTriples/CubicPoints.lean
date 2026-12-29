module

public import TruthMines.Results.SquarefulTriples.CubicModel

/-!
# Primitive points before expanding the coordinates
-/

@[expose] public section

namespace SquarefulTriples.Form

variable {f : Form} {v : Coord}

lemma clear_cube : f.cube.Clear v ↔ f.Clear v := by
  simp only [Clear,cube,Nat.coprime_pow_right_iff (by decide : 0 < 3)]

private lemma abs_mul {d a : ℕ} {x : ℤ} :
    (d : ℤ) ∣ a*x ↔ d ∣ a*x.natAbs := by
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast]

lemma content_expand (h : f.Coprime) (hv : f.Clear v) : (f.expand v).content = v.content := by
  apply Nat.dvd_antisymm
  · obtain ⟨hx,hy,hz⟩ := Coord.content_dvd (f.expand v)
    simp only [expand,abs_mul] at hx hy hz
    have ha := Nat.Coprime.of_dvd_left hz (h.ac.symm.mul_left hv.1)
    have hb := Nat.Coprime.of_dvd_left hz (h.bc.symm.mul_left hv.2.1)
    have hc := Nat.Coprime.of_dvd_left hy (h.bc.mul_left hv.2.2)
    rw [← Int.natCast_dvd_natCast,Coord.dvd_content]
    exact ⟨Int.natCast_dvd.mpr (ha.dvd_of_dvd_mul_left hx),
      Int.natCast_dvd.mpr (hb.dvd_of_dvd_mul_left hy),
      Int.natCast_dvd.mpr (hc.dvd_of_dvd_mul_left hz)⟩
  · obtain ⟨hx,hy,hz⟩ := Coord.content_dvd v
    rw [← Int.natCast_dvd_natCast,Coord.dvd_content]
    exact ⟨dvd_mul_of_dvd_right hx _,dvd_mul_of_dvd_right hy _,dvd_mul_of_dvd_right hz _⟩

lemma valid_expand (h : f.Coprime) :
    f.Valid (f.expand v) ↔
      f.cube.value v = 0 ∧ 0 < v.z ∧ v.content = 1 ∧ f.cube.Clear v := by
  have hc : (0 : ℤ) < f.c := by exact_mod_cast f.hc
  have hz : 0 < (f.expand v).z ↔ 0 < v.z := mul_pos_iff_of_pos_left hc
  constructor
  · intro hp
    have hu := expand_clear hp
    rw [Valid,value_expand,hz,content_expand h (clear_cube.mp hu)] at hp
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hu⟩
  · rintro ⟨he,hp,hn,hu⟩
    rw [Valid,value_expand,hz,content_expand h (clear_cube.mp hu)]
    exact ⟨he,hp,hn,dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩

end SquarefulTriples.Form
