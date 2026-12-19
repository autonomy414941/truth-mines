import Mathlib

namespace KalaiTransportGluing

open Relation

/-- A common marked facet graph, facetwise coordinate bijections, and
the restrictions of those bijections agreeing across identified ridges. -/
structure Data (V W T : Type*) where
  source : T → Set V
  target : T → Set W
  adj : T → T → Prop
  forward : T → V → W
  back : T → W → V
  source_cover : ∀ v, ∃ t, v ∈ source t
  target_cover : ∀ w, ∃ t, w ∈ target t
  forward_mem : ∀ {t v}, v ∈ source t → forward t v ∈ target t
  back_mem : ∀ {t w}, w ∈ target t → back t w ∈ source t
  left_local : ∀ {t v}, v ∈ source t → back t (forward t v) = v
  right_local : ∀ {t w}, w ∈ target t → forward t (back t w) = w
  source_connected : ∀ {v t u}, v ∈ source t → v ∈ source u →
    ReflTransGen (fun a b => adj a b ∧ v ∈ source a ∧ v ∈ source b) t u
  target_connected : ∀ {w t u}, w ∈ target t → w ∈ target u →
    ReflTransGen (fun a b => adj a b ∧ w ∈ target a ∧ w ∈ target b) t u
  forward_agrees : ∀ {v t u}, adj t u → v ∈ source t → v ∈ source u →
    forward t v = forward u v
  back_agrees : ∀ {w t u}, adj t u → w ∈ target t → w ∈ target u →
    back t w = back u w

namespace Data

variable {V W T : Type*} (D : Data V W T)

noncomputable def map (v : V) : W := D.forward (Classical.choose (D.source_cover v)) v

noncomputable def inv (w : W) : V := D.back (Classical.choose (D.target_cover w)) w

theorem map_on {t : T} {v : V} (hv : v ∈ D.source t) : D.map v = D.forward t v := by
  let a := Classical.choose (D.source_cover v)
  have ha : v ∈ D.source a := Classical.choose_spec (D.source_cover v)
  change D.forward a v = D.forward t v
  have P := D.source_connected ha hv
  induction P with
  | refl => rfl
  | tail _ h ih => exact (ih h.2.1).trans (D.forward_agrees h.1 h.2.1 h.2.2)

theorem inv_on {t : T} {w : W} (hw : w ∈ D.target t) : D.inv w = D.back t w := by
  let a := Classical.choose (D.target_cover w)
  have ha : w ∈ D.target a := Classical.choose_spec (D.target_cover w)
  change D.back a w = D.back t w
  have P := D.target_connected ha hw
  induction P with
  | refl => rfl
  | tail _ h ih => exact (ih h.2.1).trans (D.back_agrees h.1 h.2.1 h.2.2)

noncomputable def equiv : V ≃ W where
  toFun := D.map
  invFun := D.inv
  left_inv v := by
    obtain ⟨t,hv⟩ := D.source_cover v
    rw [D.map_on hv,D.inv_on (D.forward_mem hv),D.left_local hv]
  right_inv w := by
    obtain ⟨t,hw⟩ := D.target_cover w
    rw [D.inv_on hw,D.map_on (D.back_mem hw),D.right_local hw]

theorem equiv_image (t : T) : D.equiv '' D.source t = D.target t := by
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    change D.map v ∈ D.target t
    rw [D.map_on hv]
    exact D.forward_mem hv
  · intro hw
    refine ⟨D.back t w,D.back_mem hw,?_⟩
    change D.map (D.back t w) = w
    rw [D.map_on (D.back_mem hw),D.right_local hw]

#print axioms equiv_image
end Data
end KalaiTransportGluing
