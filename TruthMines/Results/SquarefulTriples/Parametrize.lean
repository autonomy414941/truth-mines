module

public import TruthMines.Results.SquarefulTriples.Content
public import TruthMines.Results.SquarefulTriples.Directions
public import TruthMines.Results.SquarefulTriples.Descent

/-!
# Parametrizing the integral points of a definite affine ellipse

Reflection in the direction `u` through a seed gives its second
intersection with the conic. The tangent maps to the seed itself.
-/

@[expose] public section

namespace SquarefulTriples.Form

variable {f : Form} {u : Dir}

def sqDir (f : Form) (u : Dir) : ℤ := f.a * u.1^2 + f.b * u.2^2

namespace Seed

variable (s : Seed f)

def dot (u : Dir) : ℤ := f.a*s.p.x*u.1 + f.b*s.p.y*u.2

def raw (u : Dir) : Coord :=
  ⟨f.sqDir u * s.p.x - 2*s.dot u*u.1,
   f.sqDir u * s.p.y - 2*s.dot u*u.2,
   f.sqDir u * s.p.z⟩

def point (u : Dir) : Coord := (s.raw u).normal

lemma raw_pos (hu : ¬(u.1 = 0 ∧ u.2 = 0)) : 0 < (s.raw u).z :=
  mul_pos (f.quad_positive hu) s.pos

lemma raw_value (u : Dir) : f.value (s.raw u) = 0 := by
  simpa only [reflect,pairing,value,mul_zero,sub_zero,zero_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,raw,sqDir,dot] using
    f.reflect_value s.isotropic ⟨u.1,u.2,0⟩

lemma point_value (hu : Canonical u) : f.value (s.point u) = 0 := by
  have he : f.value (Coord.scale (s.raw u).content (s.point u)) = 0 := by
    rw [point,Coord.recover,s.raw_value]
  apply mul_left_cancel₀ (sq_pos_of_pos (Coord.content_pos (s.raw_pos hu.nonzero))).ne'
  simp only [value,Coord.scale] at he ⊢
  linear_combination he

lemma point_pos (hu : Canonical u) : 0 < (s.point u).z :=
  Coord.normal_pos (s.raw_pos hu.nonzero)

lemma point_content (hu : Canonical u) : (s.point u).content = 1 :=
  Coord.normal_primitive (s.raw_pos hu.nonzero)

lemma project (u : Dir) :
    ((s.raw u).content : ℤ) * (s.point u).x = f.sqDir u * s.p.x - 2*s.dot u*u.1 ∧
    ((s.raw u).content : ℤ) * (s.point u).y = f.sqDir u * s.p.y - 2*s.dot u*u.2 ∧
    ((s.raw u).content : ℤ) * (s.point u).z = f.sqDir u * s.p.z :=
  ⟨congrArg Coord.x (s.raw u).recover,congrArg Coord.y (s.raw u).recover,
    congrArg Coord.z (s.raw u).recover⟩

lemma legs_nonzero : ¬(s.p.x = 0 ∧ s.p.y = 0) := by
  rintro ⟨hx,hy⟩
  have hc : 0 < (f.c : ℤ) * s.p.z^2 :=
    mul_pos (by exact_mod_cast f.hc) (sq_pos_of_pos s.pos)
  have he := s.isotropic
  simp only [value,hx,hy,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    mul_zero,add_zero] at he
  omega

end Seed
end SquarefulTriples.Form
