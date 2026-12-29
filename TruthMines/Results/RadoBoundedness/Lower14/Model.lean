module

public import TruthMines.Results.RadoBoundedness.PositiveTransfer

/-!
# The finite augmented obstruction for x + 14y = 2z

The proper colourings of the augmented edges name the colours of the triangle
at 1, 2 and 14. RUP replay uses only the palette, genuine equation instances
and these three names as input clauses.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness.Lower14
open PositiveTransfer

/-- An avoiding colouring of the augmented triples on the interval with the
colours of its triangle named in order. -/
structure Model where
  color : ℕ → Fin 4
  avoid : ∀ x y z : ℕ, 0 < z → x ≤ 2000 → y ≤ 2000 → z ≤ 2000 → x+14*y=2*z →
    (0 < x → color x = color z) → (0 < y → color y = color z) → False
  color1 : (color 1).val = 0
  color2 : (color 2).val = 1
  color14 : (color 14).val = 2

def Model.atom (m : Model) (v k : ℕ) : Prop := (m.color v).val = k

theorem Model.option (m : Model) (v : ℕ) :
    ¬m.atom v 0 → ¬m.atom v 1 → ¬m.atom v 2 → ¬m.atom v 3 → False := by
  unfold Model.atom
  have := (m.color v).isLt
  omega

theorem Model.edge (m : Model) (x y z k : ℕ)
    (he : decide (0<z ∧ x≤2000 ∧ y≤2000 ∧ z≤2000 ∧ x+14*y=2*z) = true)
    (hx : m.atom (if x=0 then z else x) k)
    (hy : m.atom (if y=0 then z else y) k) (hz : m.atom z k) : False := by
  obtain ⟨hz',hx',hy',hz'',he'⟩ := of_decide_eq_true he
  apply m.avoid x y z hz' hx' hy' hz'' he'
  · intro h
    exact Fin.ext (by simpa [Model.atom, h.ne'] using hx.trans hz.symm)
  · intro h
    exact Fin.ext (by simpa [Model.atom, h.ne'] using hy.trans hz.symm)

private def nameColor (a b c t : Fin 4) : Fin 4 :=
  if t=a then 0 else if t=b then 1 else if t=c then 2 else 3

private theorem nameColor_inj : ∀ a b c : Fin 4, a≠b → a≠c → b≠c →
    ∀ x y : Fin 4, nameColor a b c x = nameColor a b c y → x=y := by decide +kernel

/-- The binary edges on 1, 2 and 14 have three distinct colours. -/
theorem augmented_of_no_model (h : Model → False) : AugmentedWitness 1 14 2 2000 4 := by
  intro f
  by_contra bad
  have avoid (x y z : ℕ) (hz : 0<z) (hx : x≤2000) (hy : y≤2000) (hz' : z≤2000)
      (he : x+14*y=2*z) (hfx : 0<x → f x=f z) (hfy : 0<y → f y=f z) : False :=
    bad ⟨x,y,z,hz,hx,hy,hz',by simpa using he,hfx,hfy⟩
  have h12 : f 1 ≠ f 2 := fun eq => avoid 2 0 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ => eq.symm) (by omega)
  have h1 : f 1 ≠ f 14 := fun eq => avoid 14 1 14 (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ => rfl) (fun _ => eq)
  have h2 : f 2 ≠ f 14 := fun eq => avoid 0 2 14 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by omega) (fun _ => eq)
  apply h
  refine ⟨fun n => nameColor (f 1) (f 2) (f 14) (f n), ?_, ?_, ?_, ?_⟩
  · intro x y z hz hx hy hz' he he₁ he₂
    exact avoid x y z hz hx hy hz' he
      (fun v => nameColor_inj _ _ _ h12 h1 h2 _ _ (he₁ v))
      (fun v => nameColor_inj _ _ _ h12 h1 h2 _ _ (he₂ v))
  · simp [nameColor]
  · simp [nameColor,h12.symm]
  · simp [nameColor,h1.symm,h2.symm]

end TruthMines.RadoBoundedness.Lower14
