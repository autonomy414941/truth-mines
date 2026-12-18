import TruthMines.CubicSurfaces.Smooth

/-! # Counting collinear points away from rational lines and vertical fibers -/

open Finset MvPolynomial TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section
namespace CubicSurfaces

/-- Every rational direction giving a line of zeros through the lift is radial. -/
def OffLines (F : Form) (x : Point) : Prop :=
  ∀ v : Vec ℚ, (∀ t : ℚ, value F (fun i => (x i : ℚ) + t * v i) = 0) →
    ∃ c : ℚ, ∀ i, v i = c * x i

lemma nonzero_line {F : Form} {x : Point} (h : F.IsHomogeneous 3) (hw : x 3 ≠ 0)
    (ho : OffLines F x) {v : Vec ℚ} (hv : v 3 = 0) (hn : v ≠ 0) :
    restrictLine (frame x ℚ) v F ≠ 0 := by
  intro he
  have hx : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hw
  obtain ⟨c, hc⟩ := ho v fun t => by
    have hut : value F (along (frame x ℚ) v (t / x 3)) = 0 := by
      rw [← line_value, he, Polynomial.eval_zero]
    rw [show (fun i => (x i : ℚ) + t * v i) =
      fun i => (x 3 : ℚ) * along (frame x ℚ) v (t / x 3) i by
        ext i; simp only [along, frame]; field_simp]
    unfold value at hut ⊢
    rw [scale_eval (h.map _), hut, mul_zero]
  have hc' := (mul_eq_zero.mp ((hc 3).symm.trans hv)).resolve_right hx
  exact hn (funext fun i => by rw [hc, hc', zero_mul]; rfl)

lemma collinear_card {F : Form} (h : F.IsHomogeneous 3) {s : Finset Point}
    (hs : ∀ x ∈ s, x 3 ≠ 0 ∧ eval x F = 0 ∧ OffLines F x)
    (hin : Set.InjOn (fun x => frame x ℚ) s)
    (he : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, ∀ i j, minor x y z i j = 0) : #s ≤ 3 := by
  by_cases hc : #s ≤ 1
  · omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (lt_of_not_ge hc)
  let v : Vec ℚ := frame y ℚ - frame x ℚ
  have hn : v ≠ 0 := sub_ne_zero.mpr (fun e => hxy (hin hx hy e.symm))
  have hl (z) (hz : z ∈ s) : frame z ℚ 3 = 1 :=
    frame_last z ℚ (by exact_mod_cast (hs z hz).1)
  have hv : v 3 = 0 := by simp [v, hl x hx, hl y hy]
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h'
    exact hn (funext h')
  let t (z : Point) := (frame z ℚ j - frame x ℚ j) / v j
  have ht (z) (hz : z ∈ s) : frame z ℚ = along (frame x ℚ) v (t z) := by
    ext i
    unfold t
    rw [along, ← sub_eq_iff_eq_add', div_mul_eq_mul_div, eq_div_iff hj]
    change _ = _ * (frame y ℚ i - frame x ℚ i)
    rw [mul_comm (frame z ℚ j - _)]
    exact (parallel (hs x hx).1 (hs y hy).1 (hs z hz).1 (he x hx y hy z hz i j)).symm
  have hit : Set.InjOn t s := by
    intro a ha b hb hab
    exact hin ha hb (by dsimp only; rw [ht a ha, ht b hb, hab])
  rw [← card_image_of_injOn hit]
  apply line_card_deg h (nonzero_line h (hs x hx).1 (hs x hx).2.2 hv hn)
  rintro _ hu
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
  rw [← ht z hz]
  exact frame_zero_deg h ℚ (hs z hz).2.1

private def forget {R : Type} [Field R] (u : Vec R) := fun i : Fin 2 => u (ax i)

def vertical (R : Type) [Field R] : Vec R := ![0, 0, 1, 0]

private lemma vertical_nonzero {R : Type} [Field R] {F : Form} {u : Vec R}
    (hu : value (pderiv 2 F) u ≠ 0) :
    restrictLine u (vertical R) F ≠ 0 := by
  intro he
  have h := line_derivative F u (vertical R)
  rw [he] at h
  simp [Fin.sum_univ_four, vertical] at h
  have hl := line_value (pderiv 2 F) u (vertical R) 0
  rw [show along u (vertical R) 0 = u by ext; simp [along]] at hl
  exact hu (by rw [← hl, vertical, ← h, Polynomial.eval_zero])

private lemma vertical_card {R : Type} [Field R] {F : Form} (h : F.IsHomogeneous 3)
    {s : Finset (Vec R)}
    (hs : ∀ u ∈ s, u 3 = 1 ∧ value F u = 0 ∧ value (pderiv 2 F) u ≠ 0)
    {b : Fin 2 → R} (hb : ∀ u ∈ s, forget u = b) : #s ≤ 3 := by
  obtain rfl | ⟨u, hu⟩ := s.eq_empty_or_nonempty
  · simp
  let t (v : Vec R) := v 2 - u 2
  have ht (v) (hv : v ∈ s) : along u (vertical R) (t v) = v := by
    have hg := (hb u hu).trans (hb v hv).symm
    have h0 : u 0 = v 0 := congrFun hg 0
    have h1 : u 1 = v 1 := congrFun hg 1
    ext i
    fin_cases i <;> simp [vertical, along, t, h0, h1, (hs u hu).1, (hs v hv).1]
  have hi : Set.InjOn t s := fun a ha b hb he =>
    (ht a ha).symm.trans ((congrArg (along u (vertical R)) he).trans (ht b hb))
  rw [← card_image_of_injOn hi]
  apply line_card_deg h (vertical_nonzero (hs u hu).2.2)
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  rw [ht v hv]
  exact (hs v hv).2.1

theorem projection_card {R : Type} [Field R] [DecidableEq R] {F : Form}
    (h : F.IsHomogeneous 3) {s : Finset Point}
    (hs : ∀ x ∈ s, (x 3 : R) ≠ 0 ∧ eval x F = 0 ∧ (part F 2 x : R) ≠ 0) :
    #(s.image fun x => frame x R) ≤ 3 * #(s.image fun x => planeImage x R) := by
  apply card_le_mul_card_image_of_maps_to (f := forget)
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨x, hx, rfl⟩
  intro b _
  refine vertical_card h ?_ (b := b) fun u hu => (mem_filter.mp hu).2
  intro u hu
  obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_filter.mp hu).1
  obtain ⟨hw, hf, hd⟩ := hs x hx
  refine ⟨frame_last x R hw, frame_zero_deg h R hf, ?_⟩
  rw [part, eval_scale h.pderiv x R hw] at hd
  exact right_ne_zero_of_mul hd

end CubicSurfaces
