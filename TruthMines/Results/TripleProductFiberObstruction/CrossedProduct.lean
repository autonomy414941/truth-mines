/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.RelativeWeil
public import TruthMines.Results.TripleProductFiberObstruction.QuadraticAction

/-!
# The transfer to the base and the universal property

A map out of the relative Weil group is determined on the inducing
subgroup and a Frobenius lift. Apply the two relations first to the
base change of an arbitrary character.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

open TruthMines.Results.SelfDualConverseSharpness
open TruthMines.Core.NumberTheory.Arith.Local

public theorem has_weil_group (D : InducingData) : Nonempty (Conjugation D) := by
  obtain ⟨σ,hσ⟩ := D.has_conjugation
  exact ⟨σ,hσ,by rw [← sq, ← D.aut_card]; exact pow_card_eq_one'⟩

namespace Relative

variable {D : InducingData} (c : Conjugation D)

private theorem product {c : Conjugation D} (x y : D.Eˣ) (i j : Bool) :
    (⟨x,i⟩ : Relative c) * ⟨y,j⟩ = ⟨x * (if i then c.onUnits y else y) *
      (if i && j then uniformizer19 D.E else 1), i ^^ j⟩ := rfl

@[expose] public def extend {G : Type*} [Group G] (a : D.Eˣ →* G) (s : G)
    (hs : s * s = a (uniformizer19 D.E)) (hc : ∀ x, s * a x = a (c.onUnits x) * s) :
    Relative c →* G where
  toFun t := a t.unit * (if t.parity then s else 1)
  map_one' := by change a 1 * 1 = 1; rw [map_one, mul_one]
  map_mul' := by
    rintro ⟨x,(_|_)⟩ ⟨y,(_|_)⟩ <;> simp [product, map_mul, mul_assoc]
    · rw [hc]
    · rw [← mul_assoc s, hc, mul_assoc, hs]

public lemma decompose (g : Relative c) :
    g = incl c g.unit * (if g.parity then F c else 1) := by
  rcases g with ⟨x,(_|_)⟩
  · exact (mul_one _).symm
  · change (⟨x,true⟩ : Relative c) = ⟨x,false⟩ * ⟨1,true⟩
    simp [product]

public lemma mul_F (x : D.Eˣ) :
    F c * incl c x = incl c (c.onUnits x) * F c := by
  change (⟨1,true⟩ : Relative c) * ⟨x,false⟩ = ⟨c.onUnits x,false⟩ * ⟨1,true⟩
  simp [product]

public lemma square_F : F c * F c = incl c (uniformizer19 D.E) := by
  change (⟨1,true⟩ : Relative c) * ⟨1,true⟩ = ⟨uniformizer19 D.E,false⟩
  simp [product]

private theorem norm_conjugate (x : D.Eˣ) :
    normUnitsHom (show ground ≤ D.E from bot_le) (c.onUnits x) =
      normUnitsHom (show ground ≤ D.E from bot_le) x := by
  let _ := inclusionAlgebra (show ground ≤ D.E from bot_le)
  let e : D.E ≃ₐ[ground] D.E := AlgEquiv.ofRingEquiv (f := c.σ.toRingEquiv) (by
    intro u
    obtain ⟨v,hv⟩ := IntermediateField.mem_bot.mp u.property
    have h : algebraMap ground D.E u = algebraMap ℚ_[19] D.E v := Subtype.ext hv.symm
    rw [h]
    exact c.σ.commutes v)
  exact Units.ext (Algebra.norm_eq_of_algEquiv e (x : D.E))

public theorem has_transfer : ∃ N : Relative c →* groundˣ,
    N (F c) = uniformizer19 ground ∧
    ∀ u, N (incl c u) = normUnitsHom (show ground ≤ D.E from bot_le) u := by
  let a := normUnitsHom (show ground ≤ D.E from bot_le)
  have hs : uniformizer19 ground * uniformizer19 ground = a (uniformizer19 D.E) := by
    rw [← sq, norm_prime]
  have hc (x : D.Eˣ) : uniformizer19 ground * a x = a (c.onUnits x) * uniformizer19 ground := by
    rw [show a (c.onUnits x) = a x from norm_conjugate c x, mul_comm]
  refine ⟨extend c a _ hs hc, ?_, fun u => mul_one (a u)⟩
  change a 1 * uniformizer19 ground = _
  rw [map_one, one_mul]

end Relative

end TruthMines.Results.TripleProductFiberObstruction
