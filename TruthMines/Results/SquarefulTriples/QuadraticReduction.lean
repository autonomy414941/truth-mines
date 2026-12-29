module

public import TruthMines.Results.SquarefulTriples.Sublattice

/-!
# An integral reduction with both diagonal coefficients under control
-/

@[expose] public section

namespace SquarefulTriples.Grid

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  pos : ∀ w : Dir, w ≠ 0 → 0 < a*w.1^2 + 2*b*w.1*w.2 + c*w.2^2

namespace Quad

variable {L : AddSubgroup Dir} (q : Quad) (u v w : Dir)

def val := q.a*w.1^2 + 2*q.b*w.1*w.2 + q.c*w.2^2

def pair := q.a*u.1*v.1 + q.b*(u.1*v.2+u.2*v.1) + q.c*u.2*v.2

@[simp] lemma zero : q.val 0 = 0 := by simp [val]

lemma nonneg (w : Dir) : 0 ≤ q.val w := by
  by_cases hw : w = 0
  · rw [hw,zero]
  exact (q.pos w hw).le

lemma expansion : q.val (mix u v w) =
    q.val u*w.1^2 + 2*q.pair u v*w.1*w.2 + q.val v*w.2^2 := by
  simp only [val,mix_fst,mix_snd,pair]
  ring

lemma shear_left (k : ℤ) :
    q.val (u + k • v) = q.val u + 2*k*q.pair u v + k^2*q.val v := by
  simp [val,pair]
  ring

lemma shear_right (k : ℤ) :
    q.val (v + k • u) = q.val v + 2*k*q.pair u v + k^2*q.val u := by
  simp [val,pair]
  ring

structure Reduced (L : AddSubgroup Dir) (u v : Dir) : Prop extends Frame L u v where
  left_bound : |2*q.pair u v| ≤ q.val u
  right_bound : |2*q.pair u v| ≤ q.val v

theorem reduction (h : Full L) : ∃ u v, q.Reduced L u v := by
  let P (d : ℤ) := ∃ u v, Frame L u v ∧ q.val u + q.val v = d
  have hex : ∃ d, P d := by
    obtain ⟨u,v,h⟩ := h.frame
    exact ⟨_,u,v,h,rfl⟩
  have hb : ∃ b, ∀ d, P d → b ≤ d := by
    refine ⟨0,fun d ⟨u,v,_,he⟩ => he ▸ add_nonneg (q.nonneg u) (q.nonneg v)⟩
  obtain ⟨_,⟨u,v,f,rfl⟩,hm⟩ := Int.exists_least_of_bdd hb hex
  have hr (k : ℤ) : 0 ≤ 2*k*q.pair u v + k^2*q.val u := by
    have he : det u (v + k • u) = det u v := by simp [det]; ring
    have g : Frame L u (v+k • u) := ⟨f.left,L.add_mem f.right (L.zsmul_mem f.left _),
      by rw [he]; exact f.pos,by rw [he]; exact f.min⟩
    have hi := hm _ ⟨_,_,g,rfl⟩
    rw [shear_right] at hi
    linarith
  have hl (k : ℤ) : 0 ≤ 2*k*q.pair u v + k^2*q.val v := by
    have he : det (u + k • v) v = det u v := by simp [det]; ring
    have g : Frame L (u+k • v) v := ⟨L.add_mem f.left (L.zsmul_mem f.right _),f.right,
      by rw [he]; exact f.pos,by rw [he]; exact f.min⟩
    have hi := hm _ ⟨_,_,g,rfl⟩
    rw [shear_left] at hi
    linarith
  exact ⟨u,v,f,abs_le.mpr ⟨by linarith [hr 1],by linarith [hr (-1)]⟩,
    abs_le.mpr ⟨by linarith [hl 1],by linarith [hl (-1)]⟩⟩

private lemma abs_cross (a b c i j : ℤ) (ha : |2*b| ≤ a) (hc : |2*b| ≤ c) :
    a*i^2 + c*j^2 ≤ 2*(a*i^2 + 2*b*i*j + c*j^2) := by
  have hx : 2*|2*b*i*j| ≤ a*i^2 + c*j^2 := by
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg i)
    have h₂ := mul_le_mul_of_nonneg_right hc (sq_nonneg j)
    have h₃ := mul_nonneg (abs_nonneg (2*b)) (sq_nonneg (|i|-|j|))
    rw [sub_sq,sq_abs,sq_abs] at h₃
    linarith
  linarith [neg_le_abs (2*b*i*j)]

lemma lower (h : q.Reduced L u v) :
    q.val u*w.1^2 + q.val v*w.2^2 ≤ 2*q.val (mix u v w) := by
  rw [expansion]
  exact abs_cross _ _ _ _ _ h.left_bound h.right_bound

end Quad
end SquarefulTriples.Grid
