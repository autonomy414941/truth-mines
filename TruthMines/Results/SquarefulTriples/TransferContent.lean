module

public import TruthMines.Results.SquarefulTriples.RootChoice

/-!
# Preservation of primitivity under the unit conditions
-/

@[expose] public section

namespace SquarefulTriples

variable {f : Form} {L : Ternary f} {p q r v : Coord}

lemma Form.Clear.unit_index (h : f.Clear v) : IsCoprime (v.content : ℤ) f.index := by
  obtain ⟨_,hy,hz⟩ := Coord.content_dvd v
  have ha := Nat.Coprime.of_dvd_left (Int.natCast_dvd.mp hz) h.1
  have hb := Nat.Coprime.of_dvd_left (Int.natCast_dvd.mp hz) h.2.1
  have hc := Nat.Coprime.of_dvd_left (Int.natCast_dvd.mp hy) h.2.2
  rw [Form.index,← Nat.cast_mul,← Nat.cast_mul,Int.isCoprime_iff_nat_coprime]
  simpa only [Int.natAbs_natCast] using (ha.mul_right hb).mul_right hc

lemma Form.content_pair (f : Form) (p v : Coord) : (v.content : ℤ) ∣ f.pairing p v := by
  obtain ⟨hx,hy,hz⟩ := Coord.content_dvd v
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _))
    (dvd_mul_of_dvd_right hz _)

lemma Coord.content_act (p q r u : Coord) : u.content ∣ (p.act q r u).content := by
  rw [← Int.natCast_dvd_natCast,Coord.dvd_content,act_dot]
  obtain ⟨hx,hy,hz⟩ := content_dvd u
  have hd (w : Coord) : (u.content : ℤ) ∣ w.dot u :=
    dvd_add (dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _))
      (dvd_mul_of_dvd_right hz _)
  exact ⟨hd _,hd _,hd _⟩

lemma Ternary.Standard.content_eq (h : L.Standard p q r) {u : Coord}
    (hu : f.Clear (p.act q r u)) : (p.act q r u).content = u.content := by
  refine Nat.dvd_antisymm ?_ (Coord.content_act _ _ _ _)
  rw [← Int.natCast_dvd_natCast,Coord.dvd_content]
  have hx := f.content_pair p (p.act q r u)
  have hy := f.content_pair q (p.act q r u)
  have hz := f.content_pair r (p.act q r u)
  rw [(h.dual u).1] at hx
  rw [(h.dual u).2.1] at hy
  rw [(h.dual u).2.2,neg_mul,dvd_neg] at hz
  exact ⟨hu.unit_index.dvd_of_dvd_mul_left hx,hu.unit_index.dvd_of_dvd_mul_left hy,
    hu.unit_index.dvd_of_dvd_mul_left hz⟩

end SquarefulTriples
