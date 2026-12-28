module

public import TruthMines.Results.SquarefulTriples.Directions

/-!
# Integral coordinates on a subgroup of the plane

Among positive determinants on the subgroup take the smallest one.
Euclidean division in each column gives surjectivity of the coordinates.
We keep freedom to shear the basis for quadratic reduction.
-/

@[expose] public section

namespace SquarefulTriples.Grid

def det (u v : Dir) : ℤ := u.1*v.2 - u.2*v.1

def mix (u v w : Dir) : Dir := w.1 • u + w.2 • v

@[simp] lemma mix_fst (u v w : Dir) : (mix u v w).1 = w.1*u.1 + w.2*v.1 := by
  simp [mix]

@[simp] lemma mix_snd (u v w : Dir) : (mix u v w).2 = w.1*u.2 + w.2*v.2 := by
  simp [mix]

variable {L : AddSubgroup Dir} {u v w : Dir}

/-- A common period in every integer direction. -/
def Full (L : AddSubgroup Dir) : Prop := ∃ m : ℤ, 0 < m ∧ ∀ w : Dir, m • w ∈ L

lemma Full.top : Full ⊤ := ⟨1,one_pos,fun _ => trivial⟩

lemma Full.inf {M : AddSubgroup Dir} (h : Full L) (g : Full M) : Full (L ⊓ M) := by
  obtain ⟨m,hm,hl⟩ := h
  obtain ⟨n,hn,hg⟩ := g
  refine ⟨m*n,mul_pos hm hn,fun w => ⟨?_,?_⟩⟩
  · rw [mul_smul]; exact hl _
  · rw [mul_comm,mul_smul]; exact hg _

structure Frame (L : AddSubgroup Dir) (u v : Dir) : Prop where
  left : u ∈ L
  right : v ∈ L
  pos : 0 < det u v
  min : ∀ a ∈ L, ∀ b ∈ L, 0 < det a b → det u v ≤ det a b

lemma Full.frame (h : Full L) : ∃ u v, Frame L u v := by
  obtain ⟨m,hm,hL⟩ := h
  let P (d : ℤ) := 0 < d ∧ ∃ a ∈ L, ∃ b ∈ L, det a b = d
  have hh : ∃ d, P d := by
    refine ⟨m*m,mul_pos hm hm,_,hL (1,0),_,hL (0,1),?_⟩
    simp [det]
  obtain ⟨d,⟨hd,u,hu,v,hv,rfl⟩,hmin⟩ :=
    Int.exists_least_of_bdd (P := P) ⟨0,fun _ he => he.1.le⟩ hh
  exact ⟨u,v,hu,hv,hd,fun a ha b hb he => hmin _ ⟨he,a,ha,b,hb,rfl⟩⟩

lemma Frame.left_ne (h : Frame L u v) : u ≠ 0 := by
  intro he
  have := h.pos
  simp [he,det] at this

lemma Frame.right_ne (h : Frame L u v) : v ≠ 0 := by
  intro he
  have := h.pos
  simp [he,det] at this

lemma Frame.mem (h : Frame L u v) (w : Dir) : mix u v w ∈ L :=
  L.add_mem (L.zsmul_mem h.left _) (L.zsmul_mem h.right _)

lemma Frame.injective (h : Frame L u v) : Function.Injective (mix u v) := by
  intro a b he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [mix_fst,mix_snd] at hx hy
  ext
  · apply mul_left_cancel₀ h.pos.ne'
    unfold det
    linear_combination v.2 * hx - v.1 * hy
  · apply mul_left_cancel₀ h.pos.ne'
    unfold det
    linear_combination u.1 * hy - u.2 * hx

private lemma remainder {d n : ℤ} (hd : 0 < d)
    (h : 0 < n - n / d * d → d ≤ n - n / d * d) : n / d * d = n := by
  have h₁ := Int.emod_nonneg n hd.ne'
  have h₂ := Int.emod_lt_of_pos n hd
  have h₃ := Int.emod_add_mul_ediv n d
  rw [mul_comm d] at h₃
  omega

lemma Frame.onto (h : Frame L u v) (hw : w ∈ L) : ∃ a, mix u v a = w := by
  have h₁ : det w v / det u v * det u v = det w v := by
    apply remainder h.pos
    let a := det w v / det u v
    have H : det (w - a • u) v = det w v - a * det u v := by simp [det]; ring
    rw [← H]
    exact h.min _ (L.sub_mem hw (L.zsmul_mem h.left _)) _ h.right
  have h₂ : det u w / det u v * det u v = det u w := by
    apply remainder h.pos
    let b := det u w / det u v
    have H : det u (w - b • v) = det u w - b * det u v := by simp [det]; ring
    rw [← H]
    exact h.min _ h.left _ (L.sub_mem hw (L.zsmul_mem h.right _))
  refine ⟨(det w v / det u v, det u w / det u v),?_⟩
  ext
  · apply mul_left_cancel₀ h.pos.ne'
    simp only [mix_fst,det] at *
    linear_combination u.1*h₁ + v.1*h₂
  · apply mul_left_cancel₀ h.pos.ne'
    simp only [mix_snd,det] at *
    linear_combination u.2*h₁ + v.2*h₂

end SquarefulTriples.Grid
