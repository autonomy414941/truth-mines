/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveGenericIntegration

/-! # Homogeneous input and integral point generators for Chern moments -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Graded
universe u
variable {k : Type u} [Field k] {T X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian T]
  [_root_.AlgebraicGeometry.IsNoetherian X]

variable (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s]

/-- Embed a single, genuinely graded Chow class into the family. -/
def single (q : ℤ) : ChowGroup (.ofField s) q →+ Family s where
  toFun := Pi.single q
  map_zero' := Pi.single_zero _
  map_add' a b := Pi.single_add q a b

private theorem iterate_add {G : Type*} [AddCommGroup G] (f : G →+ G) (j : ℕ) (a b : G) :
    f^[j] (a+b) = f^[j] a + f^[j] b := by
  induction j generalizing a b with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply,map_add,ih]

private theorem iterate_zero {G : Type*} [AddCommGroup G] (f : G →+ G) (j : ℕ) :
    f^[j] 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [Function.iterate_succ_apply,map_zero] using ih

variable (π : T ⟶ X) [IsProper π] [Flat π]
  (t : T ⟶ Spec (.of k)) [LocallyOfFiniteType t] [IsSeparated t] (e : π ≫ s = t)
  {r : ℕ} (hr : FibersOfPureDimension π r) {M : T.Modules} (hM : IsRankOneSchemeModule M)

def momentHom (j : ℕ) : Family s →+ Family s where
  toFun := integrate π s t e hr hM j
  map_zero' := by simp only [integrate,map_zero,iterate_zero]
  map_add' a b := by simp only [integrate,map_add,iterate_add]

theorem cap_iterate_depends (j : ℕ) (p : ℤ) (a b : Family t) (h : a (p+j) = b (p+j)) :
    (cap t hM)^[j] a p = (cap t hM)^[j] b p := by
  induction j generalizing p with
  | zero =>
    change a p = b p
    have h0 : p+((0 : ℕ) : ℤ) = p := by omega
    rwa [h0] at h
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    apply congrArg (separatedChowCap t p hM)
    apply ih
    convert h using 2 <;> push_cast <;> omega

/-- Evaluation at p only depends on the single homogeneous input degree p+j-r. -/
theorem integrate_depends (j : ℕ) (p : ℤ) (a b : Family s) (h : a (p+j-r) = b (p+j-r)) :
    integrate π s t e hr hM j a p = integrate π s t e hr hM j b p := by
  apply congrArg (ChowPush.properChowPushOver π s t e p)
  apply cap_iterate_depends t hM
  exact congrArg (fieldFlatChowPull π s t e hr (p+j-r) (p+j) (by omega)) h

/-- To compare homogeneous family operations at a fixed output degree, it
suffices to evaluate on the actual point generators of the one input degree. -/
theorem hom_ext_homogeneous (q p : ℤ) (F G : Family s →+ Family s)
    (hF : ∀ a b : Family s, a q = b q → F a p = F b p)
    (hG : ∀ a b : Family s, a q = b q → G a p = G b p)
    (H : ∀ x : X, ∀ hx : (CycleDimensionFunction.ofField s).dim x = q,
      let c : degreeCycles (.ofField s) q := ⟨pointBasisOne X x,pointBasisOne_mem_degree _ _ _ hx⟩
      F (single s q (QuotientAddGroup.mk' _ c)) p = G (single s q (QuotientAddGroup.mk' _ c)) p)
    (a : Family s) : F a p = G a p := by
  let S := (single s q).comp (QuotientAddGroup.mk' (rationalEquivalences (.ofField s) q))
  let E := Pi.evalAddMonoidHom (fun j ↦ ChowGroup (.ofField s) j) p
  have hE : (E.comp F).comp S = (E.comp G).comp S := degreeHom_ext_on_points _ _ _ _ H
  obtain ⟨c,hc⟩ := QuotientAddGroup.mk'_surjective (rationalEquivalences (.ofField s) q) (a q)
  have hq : S c q = a q := (Pi.single_eq_same q _).trans hc
  exact (hF _ _ hq.symm).trans ((DFunLike.congr_fun hE c).trans (hG _ _ hq))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.Graded
