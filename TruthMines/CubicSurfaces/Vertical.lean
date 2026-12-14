import TruthMines.CubicSurfaces.OffLines
import TruthMines.CubicSurfaces.Slice

/-! # Bounding the number of lifts of the projection over any field -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {R : Type} [Field R] {F : Form}

def forget (u : Vec R) := fun i : Fin 2 => u (ax i)

def vertical (R : Type) [Field R] : Vec R := ![0,0,1,0]

lemma vertical_nonzero {u : Vec R} (hu : value (pderiv 2 F) u ≠ 0) :
    restrictLine u (vertical R) F ≠ 0 := by
  intro he
  have h := line_derivative F u (vertical R)
  rw [he] at h
  simp [Fin.sum_univ_four,vertical] at h
  have hl := line_value (pderiv 2 F) u (vertical R) 0
  rw [show along u (vertical R) 0 = u by ext; simp [along]] at hl
  exact hu (by rw [← hl,vertical,← h,Polynomial.eval_zero])

lemma vertical_card (h : F.IsHomogeneous 3) {s : Finset (Vec R)}
    (hs : ∀ u ∈ s, u 3 = 1 ∧ value F u = 0 ∧ value (pderiv 2 F) u ≠ 0)
    {b : Fin 2 → R} (hb : ∀ u ∈ s, forget u = b) : #s ≤ 3 := by
  obtain rfl|⟨u,hu⟩ := s.eq_empty_or_nonempty
  · simp
  let t (v : Vec R) := v 2 - u 2
  have ht (v) (hv : v ∈ s) : along u (vertical R) (t v) = v := by
    have hg := (hb u hu).trans (hb v hv).symm
    have h0 : u 0 = v 0 := congrFun hg 0
    have h1 : u 1 = v 1 := congrFun hg 1
    ext i
    fin_cases i <;> simp [vertical,along,t,h0,h1,(hs u hu).1,(hs v hv).1]
  have hi : Set.InjOn t s := fun a ha b hb he =>
    (ht a ha).symm.trans ((congrArg (along u (vertical R)) he).trans (ht b hb))
  rw [← card_image_of_injOn hi]
  apply line_card h (vertical_nonzero (hs u hu).2.2)
  intro x hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  rw [ht v hv]
  exact (hs v hv).2.1

theorem projection_card [DecidableEq R] (h : F.IsHomogeneous 3) {s : Finset Point}
    (hs : ∀ x ∈ s, (x 3 : R) ≠ 0 ∧ eval x F = 0 ∧ (part F 2 x : R) ≠ 0) :
    #(s.image fun x => frame x R) ≤ 3 * #(s.image fun x => planeImage x R) := by
  apply card_le_mul_card_image_of_maps_to (f := forget)
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_image.mpr ⟨x,hx,rfl⟩
  intro b _
  refine vertical_card h ?_ (b := b) fun u hu => (mem_filter.mp hu).2
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hu).1
  obtain ⟨hw,hf,hd⟩ := hs x hx
  refine ⟨frame_last x R hw,frame_zero h R hf,?_⟩
  rw [part,eval_scale h.pderiv x R hw] at hd
  exact right_ne_zero_of_mul hd

end CubicSurfaces
