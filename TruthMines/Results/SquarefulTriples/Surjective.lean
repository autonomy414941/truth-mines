module

public import TruthMines.Results.SquarefulTriples.Injective

/-!
# Every primitive integral point is parametrized
-/

@[expose] public section

namespace SquarefulTriples.Form.Seed

open Coord

variable {f : Form} (s : Seed f) {t : Coord} {u : Dir}

lemma secant (ht : f.value t = 0) : 2*t.z * s.dot (s.diff t) = f.sqDir (s.diff t) := by
  have hp := s.isotropic
  simp only [dot,diff,sqDir,value] at *
  linear_combination t.z^2 * hp - s.p.z^2 * ht

lemma identify (hz : 0 < t.z) (ht : t.content = 1) (hu : Canonical u)
    (hx : f.sqDir u * (s.diff t).1 = 2*t.z*s.dot u*u.1)
    (hy : f.sqDir u * (s.diff t).2 = 2*t.z*s.dot u*u.2) : s.point u = t := by
  apply primitive_unique (mul_pos hz (content_pos (s.raw_pos hu.nonzero)))
    (s.raw_pos hu.nonzero) (s.point_content hu) ht
  rw [← scale_mul,point,recover]
  simp only [diff] at hx hy
  ext <;> simp only [scale,raw]
  · linear_combination hx
  · linear_combination hy
  · ring

lemma tangent : ∃ u : Dir, Canonical u ∧ s.dot u = 0 := by
  let v : Dir := (f.b * s.p.y,-((f.a : ℤ)*s.p.x))
  have hv : ¬(v.1 = 0 ∧ v.2 = 0) := by
    have ha : (0 : ℤ) < f.a := by exact_mod_cast f.ha
    have hb : (0 : ℤ) < f.b := by exact_mod_cast f.hb
    simp only [v,neg_eq_zero,mul_eq_zero,ha.ne',hb.ne',false_or]
    exact fun h => s.legs_nonzero h.symm
  obtain ⟨u,hu,k,hk,hx,hy⟩ := canonical_direction hv
  refine ⟨u,hu,?_⟩
  apply mul_left_cancel₀ hk
  unfold dot
  simp only [v] at hx hy
  linear_combination -(f.a : ℤ) * s.p.x * hx - (f.b : ℤ)*s.p.y * hy

theorem surjective (ht : f.value t = 0) (hz : 0 < t.z) (hc : t.content = 1) :
    ∃ u : Dir, Canonical u ∧ s.point u = t := by
  by_cases h : (s.diff t).1 = 0 ∧ (s.diff t).2 = 0
  · obtain ⟨u,hu,he⟩ := s.tangent
    exact ⟨u,hu,s.identify hz hc hu (by rw [h.1,he]; ring) (by rw [h.2,he]; ring)⟩
  obtain ⟨u,hu,k,hk,hx,hy⟩ := canonical_direction h
  have h₁ : s.dot (s.diff t) = k * s.dot u := by unfold dot; rw [hx,hy]; ring
  have h₂ : f.sqDir (s.diff t) = k^2 * f.sqDir u := by unfold sqDir; rw [hx,hy]; ring
  have he := s.secant ht
  rw [h₁,h₂] at he
  have e : f.sqDir u * k = 2*t.z*s.dot u := by
    apply mul_left_cancel₀ hk
    linear_combination -he
  exact ⟨u,hu,s.identify hz hc hu (by rw [hx,← mul_assoc,e]) (by rw [hy,← mul_assoc,e])⟩

end SquarefulTriples.Form.Seed
