module

public import TruthMines.Results.ZetaMultiplicity.CosetCharacters
import TruthMines.Core.NumberTheory.Arith.Artin.BaseChange

/-!
# An involution criterion for multiplicity one

If every coset contains a solution of x² = 1, any pair of cosets
can be interchanged. Every equivariant matrix is then symmetric.
This makes the endomorphism algebra commutative.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory Artin
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

private theorem comm_mult (A : Artin ℂ G)
    (h : ∀ f g : A.Hom A, f.comp g = g.comp f) (i : Irr ℂ G) : A.mult i ≤ 1 := by
  by_cases hp : 0 < A.mult i
  · obtain ⟨f,hf⟩ := (A.mult_pos_iff i).mp hp
    obtain ⟨r,hr⟩ := exists_retraction f hf
    apply finrank_le_one_iff.mpr
    refine ⟨f,fun g => ?_⟩
    obtain ⟨c,hc⟩ := i.irred.scalar (r.comp g)
    refine ⟨c, Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_)⟩
    have hu := DFunLike.congr_fun (h (f.comp r) (g.comp r)) (f x)
    change f (r (g (r (f x)))) = g (r (f (r (f x)))) at hu
    rw [hr,hr] at hu
    change f ((r.comp g) x) = g x at hu
    rw [hc] at hu
    change f (c • x) = g x at hu
    rw [map_smul] at hu
    exact hu
  · omega

omit [Finite G] in
private theorem swap_comm {X : Type} [Fintype X] (σ : G →* Equiv.Perm X)
    (h : ∀ a b, ∃ g, σ g a = b ∧ σ g b = a)
    (f g : (permFun ℂ σ (isOpen_discrete _)).Hom (permFun ℂ σ (isOpen_discrete _))) :
    f.comp g = g.comp f := by
  let V := permFun ℂ σ (isOpen_discrete _)
  have he (u : V.Hom V) :
      (LinearMap.toMatrix' (R := ℂ) (n := X) (m := X) u.toLinearMap).transpose =
        LinearMap.toMatrix' u.toLinearMap := by
    ext a b
    obtain ⟨x,ha,hb⟩ := h a b
    have hp : V.ρ x (Pi.single a (1:ℂ)) = Pi.single b (1:ℂ) := by
      funext y
      change (Pi.single a 1 : X → ℂ) ((σ x)⁻¹ y) = (Pi.single b 1 : X → ℂ) y
      simp only [Pi.single_apply, Equiv.Perm.inv_eq_iff_eq, ha]
    have hu := Representation.IntertwiningMap.isIntertwining _ _ u x (Pi.single a 1)
    rw [hp] at hu
    have hc := congrFun hu a
    change u (Pi.single b 1) a = u (Pi.single a 1) ((σ x)⁻¹ a) at hc
    rw [Equiv.Perm.inv_eq_iff_eq.mpr hb.symm] at hc
    exact hc.symm
  have hh := he (f.comp g)
  change (LinearMap.toMatrix' (f.toLinearMap.comp g.toLinearMap)).transpose = _ at hh
  rw [LinearMap.toMatrix'_comp, Matrix.transpose_mul, he f, he g, ← LinearMap.toMatrix'_comp] at hh
  exact Representation.IntertwiningMap.ext (LinearMap.toMatrix'.injective hh.symm)

def Reflected (H : Subgroup G) : Prop := ∀ g : G, ∃ y ∈ H, (g*y)*(g*y) = 1

theorem Reflected.mult {H : Subgroup G} (h : Reflected H) (i : Irr ℂ G) :
    (cosetRep H).mult i ≤ 1 := by
  let X := G ⧸ H
  let σ := MulAction.toPermHom G X
  let V := permFun ℂ σ (isOpen_discrete _)
  have he : (cosetRep H).character = V.character := by
    funext g
    rw [coset_character, character_permFun]
    rfl
  rw [mult_congr he]
  let := Fintype.ofFinite X
  apply comm_mult V _ i
  apply swap_comm σ
  intro a b
  induction a using QuotientGroup.induction_on with | _ a =>
  induction b using QuotientGroup.induction_on with | _ b =>
  obtain ⟨y,hy,he⟩ := h (a⁻¹*b)
  refine ⟨a * (a⁻¹*b*y) * a⁻¹, ?_, ?_⟩
  · change (↑(a * (a⁻¹*b*y) * a⁻¹ * a) : G ⧸ H) = ↑b
    rw [inv_mul_cancel_right, ← mul_assoc, mul_inv_cancel_left]
    exact QuotientGroup.eq.mpr (by simpa using H.inv_mem hy)
  · change (↑(a * (a⁻¹*b*y) * a⁻¹ * b) : G ⧸ H) = ↑a
    have hu : a * (a⁻¹*b*y) * a⁻¹ * b * y = a := by
      rw [mul_assoc, mul_assoc, mul_assoc, ← mul_assoc a⁻¹, he, mul_one]
    apply QuotientGroup.eq.mpr
    rw [← eq_inv_mul_iff_mul_eq.mpr hu]
    exact hy

end TruthMines.ZetaMultiplicity
