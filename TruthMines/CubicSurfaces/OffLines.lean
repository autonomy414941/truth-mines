import TruthMines.CubicSurfaces.Line
import TruthMines.CubicSurfaces.Minors

/-! # Counting collinear points away from rational lines -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

/-- Every rational direction giving a line of zeros through the lift is radial. -/
def OffLines (F : Form) (x : Point) : Prop :=
  ∀ v : Vec ℚ, (∀ t : ℚ, value F (fun i => (x i : ℚ) + t * v i) = 0) →
    ∃ c : ℚ, ∀ i, v i = c * x i

variable {F : Form} {x y z : Point}

lemma nonzero_line (h : F.IsHomogeneous 3) (hw : x 3 ≠ 0) (ho : OffLines F x)
    {v : Vec ℚ} (hv : v 3 = 0) (hn : v ≠ 0) :
    restrictLine (frame x ℚ) v F ≠ 0 := by
  intro he
  have hx : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hw
  obtain ⟨c,hc⟩ := ho v fun t => by
    have hut : value F (along (frame x ℚ) v (t / x 3)) = 0 := by
      rw [← line_value,he,Polynomial.eval_zero]
    rw [show (fun i => (x i : ℚ) + t * v i) =
      fun i => (x 3 : ℚ) * along (frame x ℚ) v (t / x 3) i by
        ext i; simp only [along,frame]; field_simp]
    unfold value at hut ⊢
    rw [scale_eval (h.map _),hut,mul_zero]
  have hc' := (mul_eq_zero.mp ((hc 3).symm.trans hv)).resolve_right hx
  exact hn (funext fun i => by rw [hc,hc',zero_mul]; rfl)

lemma parallel (hx : x 3 ≠ 0) (hy : y 3 ≠ 0) (hz : z 3 ≠ 0)
    {i j : Fin 4} (he : minor x y z i j = 0) :
    (frame y ℚ i - frame x ℚ i) * (frame z ℚ j - frame x ℚ j) =
    (frame z ℚ i - frame x ℚ i) * (frame y ℚ j - frame x ℚ j) := by
  have ax : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hx
  have ay : (y 3 : ℚ) ≠ 0 := by exact_mod_cast hy
  have az : (z 3 : ℚ) ≠ 0 := by exact_mod_cast hz
  have h : (minor x y z i j : ℚ) = 0 := by exact_mod_cast he
  simp only [minor, Int.cast_mul, Int.cast_sub,Int.cast_add] at h
  unfold frame
  field_simp
  linear_combination (x 3 : ℚ) * h

lemma frame_zero (h : F.IsHomogeneous 3) (R : Type) [Field R] (he : eval x F = 0) :
    value F (frame x R) = 0 := by
  rw [value,cast_scale h,he,Int.cast_zero,mul_zero]

lemma collinear_card (h : F.IsHomogeneous 3) {s : Finset Point}
    (hs : ∀ x ∈ s, x 3 ≠ 0 ∧ eval x F = 0 ∧ OffLines F x)
    (hin : Set.InjOn (fun x => frame x ℚ) s)
    (he : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ i j, minor x y z i j = 0) : #s ≤ 3 := by
  by_cases hc : #s ≤ 1
  · omega
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (lt_of_not_ge hc)
  let v : Vec ℚ := frame y ℚ - frame x ℚ
  have hn : v ≠ 0 := sub_ne_zero.mpr (fun e => hxy (hin hx hy e.symm))
  have hl (z) (hz : z ∈ s) : frame z ℚ 3 = 1 :=
    frame_last z ℚ (by exact_mod_cast (hs z hz).1)
  have hv : v 3 = 0 := by simp [v,hl x hx,hl y hy]
  obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h'
    exact hn (funext h')
  let t (z : Point) := (frame z ℚ j - frame x ℚ j) / v j
  have ht (z) (hz : z ∈ s) : frame z ℚ = along (frame x ℚ) v (t z) := by
    ext i
    unfold t
    rw [along, ← sub_eq_iff_eq_add',div_mul_eq_mul_div,eq_div_iff hj]
    change _ = _ * (frame y ℚ i - frame x ℚ i)
    rw [mul_comm (frame z ℚ j - _)]
    exact (parallel (hs x hx).1 (hs y hy).1 (hs z hz).1 (he x hx y hy z hz i j)).symm
  have hit : Set.InjOn t s := by
    intro a ha b hb hab
    exact hin ha hb (by dsimp only; rw [ht a ha,ht b hb,hab])
  rw [← card_image_of_injOn hit]
  apply line_card h (nonzero_line h (hs x hx).1 (hs x hx).2.2 hv hn)
  rintro _ hu
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  rw [← ht z hz]
  exact frame_zero h ℚ (hs z hz).2.1

end CubicSurfaces
