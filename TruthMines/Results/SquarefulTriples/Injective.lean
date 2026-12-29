module

public import TruthMines.Results.SquarefulTriples.Parametrize

/-!
# Uniqueness of the parameter, including the tangent
-/

@[expose] public section

namespace SquarefulTriples.Form.Seed

variable {f : Form} (s : Seed f) {u v : Dir}

def diff (p : Coord) : Dir := (s.p.x*p.z - s.p.z*p.x,s.p.y*p.z - s.p.z*p.y)

lemma cross (u v : Dir) :
    ((s.raw u).content : ℤ) *
      ((s.diff (s.point u)).1*v.2 - (s.diff (s.point u)).2*v.1) =
      2*s.p.z*s.dot u*(u.1*v.2-u.2*v.1) := by
  obtain ⟨hx,hy,hz⟩ := s.project u
  simp only [diff]
  linear_combination -s.p.z*v.2*hx + s.p.z*v.1*hy + (s.p.x*v.2-s.p.y*v.1)*hz

lemma parallel (hu : Canonical u) :
    (s.diff (s.point u)).1*u.2 - (s.diff (s.point u)).2*u.1 = 0 := by
  apply mul_left_cancel₀ (Coord.content_pos (s.raw_pos hu.nonzero)).ne'
  rw [s.cross]
  ring

lemma unique_nontangent (hv : Canonical v) (he : s.point u = s.point v)
    (hu : s.dot u ≠ 0) : u.1*v.2 = u.2*v.1 := by
  have hh := s.cross u v
  rw [he,s.parallel hv,mul_zero] at hh
  have hn := mul_ne_zero (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) s.pos.ne') hu
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hn)

lemma unique_tangent (hu : s.dot u = 0) (hv : s.dot v = 0) : u.1*v.2 = u.2*v.1 := by
  have ha : (0 : ℤ) < f.a := by exact_mod_cast f.ha
  have hb : (0 : ℤ) < f.b := by exact_mod_cast f.hb
  unfold dot at hu hv
  rcases not_and_or.mp s.legs_nonzero with hx|hy
  · apply mul_left_cancel₀ (mul_ne_zero ha.ne' hx)
    linear_combination v.2 * hu - u.2 * hv
  · apply mul_left_cancel₀ (mul_ne_zero hb.ne' hy)
    linear_combination -v.1 * hu + u.1 * hv

lemma injective (hu : Canonical u) (hv : Canonical v) (he : s.point u = s.point v) :
    u = v := by
  by_cases h : s.dot u = 0
  · by_cases h' : s.dot v = 0
    · exact hu.unique hv (s.unique_tangent h h')
    · exact (hv.unique hu (s.unique_nontangent hu he.symm h')).symm
  · exact hu.unique hv (s.unique_nontangent hv he h)

end SquarefulTriples.Form.Seed
