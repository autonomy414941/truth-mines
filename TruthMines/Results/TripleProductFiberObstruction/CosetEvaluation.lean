/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.TripleProductFiberObstruction.Statement.Induction
public import TruthMines.Results.TripleProductFiberObstruction.CrossedProduct

/-!
# Evaluation on the two cosets

A single line coordinate suffices to identify the representation.
Its two translates must be independent, and the original coordinate
must have the prescribed transformation under the inducing subgroup.
Work directly with Mathlib's equivariant function space.
-/

noncomputable section

namespace TruthMines.Results.TripleProductFiberObstruction

namespace Relative

open TruthMines.Results.SelfDualConverseSharpness

variable {D : InducingData} {c : Conjugation D} {V : Type} [AddCommGroup V] [Module ℂ V]

private lemma separate {a : SmoothChar D.E}
    (f g : Representation.coindV (incl c) (asLine (D := D) a))
    (h : f.val 1 = g.val 1) (hF : f.val (F c) = g.val (F c)) : f = g := by
  apply Subtype.ext
  funext t
  rw [decompose c t, f.property, g.property]
  split
  · rw [hF]
  · rw [h]

variable (q : Relative c →* Tame) (N : Relative c →* groundˣ) (χ : BaseChar)
  (ρ : Representation ℂ Tame V) (a : SmoothChar D.E) (ℓ : V →ₗ[ℂ] ℂ)

private def coefficient
    (h : ∀ x v, (χ.toHom (N (incl c x)) : ℂ) * ℓ (ρ (q (incl c x)) v) =
      (a.toHom x : ℂ) * ℓ v) :
    V →ₗ[ℂ] Representation.coindV (incl c) (asLine (D := D) a) where
  toFun v := ⟨fun g => (χ.toHom (N g) : ℂ) * ℓ (ρ (q g) v), by
    intro x g
    simp only [map_mul, Units.val_mul, Module.End.mul_apply]
    change _ = (a.toHom x : ℂ) * ((χ.toHom (N g) : ℂ) * ℓ (ρ (q g) v))
    rw [mul_assoc, mul_left_comm, h, mul_left_comm]⟩
  map_add' x y := by
    apply Subtype.ext
    funext t
    simp [mul_add]
  map_smul' z x := by
    apply Subtype.ext
    funext t
    simp [mul_left_comm]

public theorem induce_of_coordinate (hq : q (F c) = frob)
    (h : ∀ x v, (χ.toHom (N (incl c x)) : ℂ) * ℓ (ρ (q (incl c x)) v) =
      (a.toHom x : ℂ) * ℓ v)
    (hℓ : Function.Bijective (fun v => (ℓ v,ℓ (ρ frob v)))) :
    InducedFrom q N χ ρ a := by
  let B := coefficient q N χ ρ a ℓ h
  have e (v : V) : (B v).val 1 = ℓ v := by
    change (χ.toHom (N 1) : ℂ) * ℓ (ρ (q 1) v) = _
    rw [map_one,map_one,map_one,map_one,Units.val_one,one_mul,Module.End.one_apply]
  have f (v : V) : (B v).val (F c) = (χ.toHom (N (F c)) : ℂ) * ℓ (ρ frob v) := by
    change _ * ℓ (ρ (q (F c)) v) = _
    rw [hq]
  have ht := (χ.toHom (N (F c))).ne_zero
  have hi : Function.Injective B := by
    intro v w he
    apply hℓ.1
    apply Prod.ext
    · exact (e v).symm.trans (he ▸ e w)
    · apply mul_left_cancel₀ ht
      exact (f v).symm.trans (he ▸ f w)
  have hs : Function.Surjective B := by
    intro g
    obtain ⟨v,hv⟩ := hℓ.2 (g.val 1,g.val (F c) / (χ.toHom (N (F c)) : ℂ))
    obtain ⟨h1,h2⟩ := Prod.mk.inj hv
    refine ⟨v,separate _ _ ((e v).trans h1) ?_⟩
    rw [f,h2,mul_div_cancel₀ _ ht]
  refine ⟨LinearEquiv.ofBijective B ⟨hi,hs⟩,?_⟩
  intro g v
  apply Subtype.ext
  funext t
  change (χ.toHom (N t) : ℂ) * ℓ (ρ (q t) ((χ.toHom (N g) : ℂ) • ρ (q g) v)) =
    (χ.toHom (N (t*g)) : ℂ) * ℓ (ρ (q (t*g)) v)
  simp only [map_mul,Units.val_mul,Module.End.mul_apply,map_smul,smul_eq_mul,mul_assoc]

end Relative

end TruthMines.Results.TripleProductFiberObstruction
