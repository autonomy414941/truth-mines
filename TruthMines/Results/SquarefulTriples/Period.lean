module

public import TruthMines.Results.SquarefulTriples.Denominator
public import TruthMines.Results.SquarefulTriples.Cells

/-!
# Periodicity of content and divisibility conditions
-/

@[expose] public section

namespace SquarefulTriples.Form

def divisible (f : Form) (p : Coord) : Prop :=
  (f.a : ℤ) ∣ p.x ∧ (f.b : ℤ) ∣ p.y ∧ (f.c : ℤ) ∣ p.z

namespace Seed

variable {f : Form} (s : Seed f) {u v : Dir}

def period : ℕ := s.bound * f.weight

lemma period_pos : 0 < s.period := Nat.mul_pos s.bound_pos f.weight_pos

instance : NeZero s.period := ⟨s.period_pos.ne'⟩

def classOf (u : Dir) : ClassPair s.period := (u.1,u.2)

lemma raw_mod (h : s.classOf u = s.classOf v) :
    (s.raw u).x ≡ (s.raw v).x [ZMOD s.period] ∧
    (s.raw u).y ≡ (s.raw v).y [ZMOD s.period] ∧
    (s.raw u).z ≡ (s.raw v).z [ZMOD s.period] := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  simp only [← ZMod.intCast_eq_intCast_iff,raw,dot,sqDir,Int.cast_sub,Int.cast_add,Int.cast_mul,
    Int.cast_pow,hx,hy,and_self]

lemma divides_content (hu : Canonical u) (h : s.classOf u = s.classOf v) :
    (s.raw u).content ∣ (s.raw v).content := by
  have hd : ((s.raw u).content : ℤ) ∣ s.period :=
    Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_left (s.content_dvd_bound hu) _)
  obtain ⟨hx,hy,hz⟩ := s.raw_mod h
  rw [← Int.natCast_dvd_natCast,Coord.dvd_content,← (hx.of_dvd hd).dvd_iff,
    ← (hy.of_dvd hd).dvd_iff,← (hz.of_dvd hd).dvd_iff]
  exact (s.raw u).content_dvd

lemma same_content (hu : Canonical u) (hv : Canonical v) (h : s.classOf u = s.classOf v) :
    (s.raw u).content = (s.raw v).content :=
  Nat.dvd_antisymm (s.divides_content hu h) (s.divides_content hv h.symm)

lemma same_divisible (hu : Canonical u) (hv : Canonical v)
    (h : s.classOf u = s.classOf v) : f.divisible (s.point u) ↔ f.divisible (s.point v) := by
  have hg := s.same_content hu hv h
  have hp := Coord.content_pos (s.raw_pos hu.nonzero)
  have he {a : ℕ} (ha : a ∣ f.weight) (x : Coord → ℤ)
      (hx : x (s.raw u) ≡ x (s.raw v) [ZMOD s.period])
      (xu : ((s.raw u).content : ℤ)*x (s.point u) = x (s.raw u))
      (xv : ((s.raw v).content : ℤ)*x (s.point v) = x (s.raw v)) :
      (a : ℤ) ∣ x (s.point u) ↔ (a : ℤ) ∣ x (s.point v) := by
    have hd : ((s.raw u).content : ℤ) * a ∣ (s.period : ℤ) := by
      exact_mod_cast Nat.mul_dvd_mul (s.content_dvd_bound hu) ha
    rw [← hg] at xv
    rw [← mul_dvd_mul_iff_left hp.ne',xu,(hx.of_dvd hd).dvd_iff,← xv,
      mul_dvd_mul_iff_left hp.ne']
  obtain ⟨hx,hy,hz⟩ := s.raw_mod h
  obtain ⟨h₁,h₂,h₃⟩ := f.weight_dvd
  obtain ⟨ux,uy,uz⟩ := s.project u
  obtain ⟨vx,vy,vz⟩ := s.project v
  exact and_congr (he h₁ Coord.x hx ux vx)
    (and_congr (he h₂ Coord.y hy uy vy) (he h₃ Coord.z hz uz vz))

end Seed
end SquarefulTriples.Form
