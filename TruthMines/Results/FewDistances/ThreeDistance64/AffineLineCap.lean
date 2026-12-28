module

public import TruthMines.Results.FewDistances.ThreeDistance64.SupportPlane
public import TruthMines.Results.FewDistances.ThreeDistance64.UltrametricLines

/-! # An affine plane containing both anchors and the targets gives a line cap -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Inside any affine plane containing two anchors and their targets,
equal top distances and a strictly smaller target diameter force at
most two ultrametric targets. -/
theorem affine_two_anchor_ultrametric_card_le_two (L : Submodule ℝ E)
    (hdim : Module.finrank ℝ L ≤ 2)
    {S : Set E} (T : Finset E) {p q : E} {R : ℝ}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p ≠ q)
    (hTS : ∀ x ∈ T,x ∈ S)
    (hSd : ∀ x ∈ S,∀ y ∈ S, ‖x-y‖ ≤ R)
    (hTd : ∀ x ∈ T,∀ y ∈ T, ‖x-y‖ < R)
    (hEq : ∀ x ∈ T,‖x-p‖=R ∧ ‖x-q‖=R)
    (hqL : q-p ∈ L) (hTL : ∀ x ∈ T,x-p ∈ L)
    (hU : UltrametricMarks T) : T.card ≤ 2 := by
  classical
  by_cases hT : T.Nonempty
  · let Q : L := ⟨q-p,hqL⟩
    let f (x : ↥T) : L := ⟨(x:E)-p,hTL x x.property⟩
    let P : Set L := {z | (z:E)+p ∈ S}
    let V := T.attach.image f
    have hf : Function.Injective f := by
      intro x y he
      apply Subtype.ext
      have he' := congrArg (fun z : L => (z:E)) he
      change (x:E)-p = (y:E)-p at he'
      simpa only [sub_add_cancel] using congrArg (fun z : E => z+p) he'
    have hnorm (x y : ↥T) : ‖f x-f y‖ = ‖(x:E)-(y:E)‖ := by
      change ‖((x:E)-p)-((y:E)-p)‖ = _
      rw [show ((x:E)-p)-((y:E)-p)=(x:E)-(y:E) by abel]
    have hP0 : (0:L) ∈ P := by
      change (0:E)+p ∈ S
      simpa only [zero_add] using hp
    have hPQ : Q ∈ P := by
      change q-p+p ∈ S
      simpa only [sub_add_cancel] using hq
    have h0Q : (0:L) ≠ Q := by
      intro he
      have he' := congrArg (fun z : L => (z:E)) he
      change (0:E) = q-p at he'
      exact hpq (sub_eq_zero.mp he'.symm).symm
    have hVsub : (V : Set L) ⊆ P := by
      intro z hz
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
      change (x:E)-p+p ∈ S
      simpa only [sub_add_cancel] using hTS x x.property
    have hVne : (V : Set L).Nonempty := by
      obtain ⟨x,hx⟩ := hT
      exact ⟨f ⟨x,hx⟩,Finset.mem_image.mpr ⟨⟨x,hx⟩,Finset.mem_attach _ _,rfl⟩⟩
    have hPd (a : L) (ha : a∈P) (b : L) (hb : b∈P) : ‖a-b‖ ≤ R := by
      change ‖(a:E)-(b:E)‖ ≤ R
      rw [show (a:E)-(b:E)=((a:E)+p)-((b:E)+p) by abel]
      exact hSd _ ha _ hb
    have hVd (a : L) (ha : a∈(V:Set L)) (b : L) (hb : b∈(V:Set L)) : ‖a-b‖ < R := by
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
      rw [hnorm]
      exact hTd _ x.property _ y.property
    have hVeq (a : L) (ha : a ∈ (V : Set L)) : ‖a-0‖=R ∧ ‖a-Q‖=R := by
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
      change ‖(x:E)-p-0‖=R ∧ ‖((x:E)-p)-(q-p)‖=R
      rw [sub_zero, show ((x:E)-p)-(q-p)=(x:E)-q by abel]
      exact hEq _ x.property
    obtain ⟨a,_,ha⟩ := planar_two_anchor_collinear hdim hP0 hPQ h0Q hVsub hVne hPd hVd hVeq
    have hVultra : UltrametricMarks V := by
      intro a ha b hb c hc
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hc
      simpa only [hnorm] using hU _ x.property _ y.property _ z.property
    have hline : ∀ y ∈ V, ∃ t : ℝ, y=a+t • ((0:L)-Q) := by
      intro y hy
      obtain ⟨t,ht⟩ := ha y hy
      exact ⟨t, by rw [← ht]; abel⟩
    have hcard := card_le_two_of_ultrametric_line hVultra hline
    simpa only [V,Finset.card_image_of_injective _ hf,Finset.card_attach] using hcard
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

end TruthMines.FewDistances.ThreeDistance64
