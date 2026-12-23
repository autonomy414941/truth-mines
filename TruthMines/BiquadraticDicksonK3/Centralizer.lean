module

public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.FieldTheory.Separable

/-!
# The endomorphism test

The two operators need not commute with each other. A common commuting
endomorphism preserves the simple eigenlines of the split operator.
Its resulting eigenspace is invariant under the irreducible operator
and therefore exhausts the space. This argument works after arbitrary
independent positive powers once the two characteristic polynomial tests
have been established.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

open Module Module.End LinearMap Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem restrict_eval (f : End K V) (U : Submodule K V)
    (hf : ∀ x ∈ U, f x ∈ U) (p : K[X]) (x : U) :
    (↑((aeval (f.restrict hf) p) x) : V) = (aeval f p) x := by
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, Submodule.coe_add, ih, jh]
  | monomial n a =>
    have hp : (↑(((f.restrict hf)^n : End K U) x) : V) = (f^n) x := by
      induction n with
      | zero => rw [pow_zero, pow_zero]; rfl
      | succ n ih =>
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
        exact congrArg f ih
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, aeval_C, aeval_C,
        map_pow, map_pow, aeval_X, aeval_X, Module.End.mul_apply, Module.End.mul_apply]
    exact congrArg (fun y : V => a • y) hp

variable [Module.Finite K V]

theorem invariant_full {f : End K V} (h : Irreducible f.charpoly)
    (U : Submodule K V) (hf : ∀ x ∈ U, f x ∈ U) (hn : U ≠ ⊥) : U = ⊤ := by
  let _ : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hn
  have he : aeval (f.restrict hf) f.charpoly = 0 := by
    ext x
    rw [restrict_eval, aeval_self_charpoly]
    rfl
  have e := minpoly.eq_of_irreducible_of_monic h he (charpoly_monic _)
  have hd := Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly (f.restrict hf))
    (charpoly_monic _).ne_zero
  rw [← e, charpoly_natDegree, charpoly_natDegree] at hd
  exact Submodule.eq_top_of_finrank_eq (le_antisymm U.finrank_le hd)

theorem common_scalar {f g : End K V} (hf : Irreducible f.charpoly)
    (hg : g.charpoly.Splits) (hs : g.charpoly.Separable)
    (hd : g.charpoly.natDegree ≠ 0) {u : End K V} (h₁ : Commute u f) (h₂ : Commute u g) :
    ∃ a : K, u = a • (1 : End K V) := by
  have hd' : g.charpoly.degree ≠ 0 := by
    rw [degree_eq_natDegree (charpoly_monic _).ne_zero]
    exact_mod_cast hd
  obtain ⟨r,hr⟩ := hg.exists_eval_eq_zero hd'
  have hv := (hasEigenvalue_iff_isRoot_charpoly g r).mpr hr
  obtain ⟨v,he⟩ := hv.exists_hasEigenvector
  have hl : finrank K (g.eigenspace r) ≤ 1 :=
    (finrank_eigenspace_le g r).trans (rootMultiplicity_le_one_of_separable hs r)
  have hp : 0 < finrank K (g.eigenspace r) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (hasEigenvalue_iff.mp hv))
  have hu : u v ∈ g.eigenspace r := by
    rw [mem_eigenspace_iff, ← show u (g v) = g (u v) from congrArg (· v) h₂.eq,
      he.apply_eq_smul, map_smul]
  let w : g.eigenspace r := ⟨v, he.1⟩
  have hw : w ≠ 0 := fun e => he.2 (congrArg Subtype.val e)
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' w hw).mp
    (le_antisymm hl hp) (⟨u v,hu⟩ : g.eigenspace r)
  have hev : u v = a • v := (congrArg Subtype.val ha).symm
  have hinv : ∀ x ∈ u.eigenspace a, f x ∈ u.eigenspace a := by
    intro x hx
    rw [mem_eigenspace_iff, show u (f x) = f (u x) from congrArg (· x) h₁.eq,
      mem_eigenspace_iff.mp hx, map_smul]
  have hn : u.eigenspace a ≠ ⊥ := by
    intro e
    have h : v ∈ u.eigenspace a := mem_eigenspace_iff.mpr hev
    exact he.2 (by simpa [e] using h)
  have ht := invariant_full hf _ hinv hn
  refine ⟨a, ?_⟩
  ext x
  exact mem_eigenspace_iff.mp (show x ∈ u.eigenspace a by rw [ht]; exact Submodule.mem_top)

end Sample


end TruthMines.BiquadraticDicksonK3
