module

public import TruthMines.Results.Saari.Rigidity

/-!
# Grouping parallel pair differences

Several edges of the configuration can restrict to the same projective
direction. A multiple by c divides its weight by |c|, after which
weights add. This preserves the Newtonian equation and allows arbitrary
repeated directions in the application.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Finset

namespace TruthMines.Results.Saari

private def ray (e : Plane) : Plane :=
  if e.1 = 0 then (0,1) else (1,e.2 / e.1)

private def scale (e : Plane) : ℂ := if e.1 = 0 then e.2 else e.1

private lemma ev_scale (e x : Plane) : ev e x = scale e * ev (ray e) x := by
  by_cases he : e.1 = 0
  · simp [scale,ray,ev,he]
  simp only [scale,ray,ite_eq_right he,ev]
  field_simp

private lemma ray_det (e f : Plane) (h : det (ray e) (ray f) = 0) : ray e = ray f := by
  by_cases he : e.1 = 0 <;> by_cases hf : f.1 = 0 <;> simp [det,ray,he,hf] at h ⊢
  exact (sub_eq_zero.mp h).symm

private lemma rescale (m : ℝ) (e x w : Plane) (hs : scale e ≠ 0) :
    (↑(m / ‖scale e‖) : ℂ) * ir (ev (ray e) x)^3 * ev (ray e) x * conj (ev (ray e) w) =
    m * ir (ev e x)^3 * ev e x * conj (ev e w) := by
  rw [ev_scale e x,ev_scale e w,map_mul,Complex.ofReal_div]
  have h : (↑‖scale e‖ : ℂ) ≠ 0 := by simpa using hs
  have he : ir (scale e * ev (ray e) x) =
      (↑‖scale e‖ : ℂ)⁻¹ * ir (ev (ray e) x) := by
    simp [ir,mul_comm]
  rw [he]
  field_simp
  have hn := sq_real (scale e)
  unfold sq at hn
  linear_combination -(m : ℂ) * ir (ev (ray e) x)^3 * ev (ray e) x *
    conj (ev (ray e) w) * hn

variable {E : Type*} [Fintype E]

/-- Pull of an array of linear forms, allowing arbitrary coincidences
of projective directions. -/
def forceSum (l : E → Plane) (m : E → ℝ) (x w : Plane) : ℂ :=
  ∑ i, m i * ir (ev (l i) x)^3 * ev (l i) x * conj (ev (l i) w)

theorem measured_invariants {l : E → Plane} {m : E → ℝ} (hm : ∀ i, 0 < m i)
    {s : Set ℝ} (ho : IsOpen s) (hc : Convex ℝ s) {x u a : ℝ → Plane}
    (hd : ∀ t ∈ s, DAt x (u t) t) (hd' : ∀ t ∈ s, DAt u (a t) t)
    (hf : ∀ t ∈ s, ∀ i, ev (l i) (x t) ≠ 0)
    (hl : ∀ t ∈ s, ∀ w, ip w (a t) = -forceSum l m (x t) w)
    (hi : ∀ t ∈ s, ∀ r ∈ s, ip (x t) (x t) = ip (x r) (x r))
    {t r : ℝ} (ht : t ∈ s) (hr : r ∈ s) :
    ip (x t) (u t) = ip (x r) (u r) ∧
      ∀ k, ‖ev (l k) (x t)‖ = ‖ev (l k) (x r)‖ := by
  classical
  let R := Set.range (fun i => ray (l i))
  let g : E → R := Set.rangeFactorization _
  have hg : Function.Surjective g := Set.rangeFactorization_surjective
  let : Fintype R := Fintype.ofSurjective g hg
  have hs : ∀ i, scale (l i) ≠ 0 := by
    intro i he
    exact hf t ht i (by rw [ev_scale,he,zero_mul])
  let D : Frame R := {
    l := fun j => j.val
    m := fun j => ∑ i ∈ univ with g i = j, m i / ‖scale (l i)‖
    pos := by
      intro j
      obtain ⟨i,rfl⟩ := hg j
      apply sum_pos (fun b _ => div_pos (hm b) (norm_pos_iff.mpr (hs b)))
      exact ⟨i,by simp⟩
    sep := by
      intro i j hn hz
      obtain ⟨i,rfl⟩ := hg i
      obtain ⟨j,rfl⟩ := hg j
      exact hn (Subtype.ext (ray_det (l i) (l j) hz))
  }
  have heq (z w : Plane) : D.pull z w = forceSum l m z w := by
    unfold Frame.pull forceSum
    rw [← sum_fiberwise univ g]
    apply sum_congr rfl
    intro j _
    dsimp only [D]
    rw [Complex.ofReal_sum,sum_mul,sum_mul,sum_mul]
    apply sum_congr rfl
    intro i hi'
    rw [← (mem_filter.mp hi').2]
    exact rescale (m i) (l i) z w (hs i)
  have H : D.Motion s x u a := by
    refine ⟨ho,hc,hd,hd',?_,?_,hi⟩
    · intro z hz j
      obtain ⟨i,rfl⟩ := hg j
      change ev (ray (l i)) (x z) ≠ 0
      intro he
      exact hf z hz i (by rw [ev_scale,he,mul_zero])
    intro z hz w
    rw [heq,hl z hz w]
  refine ⟨H.momentum ht hr,fun k => ?_⟩
  rw [ev_scale,ev_scale (l k) (x r),norm_mul,norm_mul]
  exact congrArg (‖scale (l k)‖ * ·) (H.length (g k) ht hr)

end TruthMines.Results.Saari
