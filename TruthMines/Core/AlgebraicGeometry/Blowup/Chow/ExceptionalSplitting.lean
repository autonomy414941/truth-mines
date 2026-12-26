/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.ExceptionalDescent
public import TruthMines.Core.AlgebraicGeometry.Blowup.Chow.ExceptionalRetraction
public import Mathlib.Algebra.Exact.Basic

/-! # Integral splitting by the proper exceptional square

The rational relations are lifted through a proper envelope, not through an
injective push on Chow groups of closed subschemes. Restriction to the
Cartier divisor then splits the resulting exact sequence by its nonterminal
hyperplane coordinates. The second output coordinate is the proper push. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TruthMines.Core.Geometry.EtaleMotives
open NormalDeformation ChangeAmbient ProjectiveSpace ChowPush
namespace TruthMines.Core.AlgebraicGeometry.Blowup.Chow
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type u} [Field k] {X B Z E U V : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian B]
  [_root_.AlgebraicGeometry.IsNoetherian E] [_root_.AlgebraicGeometry.IsNoetherian Z]
  [_root_.AlgebraicGeometry.IsNoetherian U] [_root_.AlgebraicGeometry.IsNoetherian V]
variable (b : B ⟶ X) [IsProper b] (i : Z ⟶ X) [IsClosedImmersion i]
  (j : E ⟶ B) [IsClosedImmersion j] (g : E ⟶ Z) [IsProper g] [Flat g]
  (sq : IsPullback j g b i) (u : U ⟶ X) [IsOpenImmersion u] (v : V ⟶ B) [IsOpenImmersion v]
  (w : V ⟶ U) [IsIso w] (off : IsPullback v w b u) (cover : Set.range i = (Set.range u)ᶜ)
  (hb : IsCompletelyDecomposed b) (n : ℕ)
  (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]
local notation "M" => ((Scheme.Modules.pullback j).obj (ambientIdealModule j.ker))
variable (H : IsPolarizedBundle n k g (i ≫ s) (M))
local notation "e" => (show j ≫ b ≫ s = g ≫ i ≫ s by simp only [←Category.assoc, sq.w])
local notation "J" => exceptionalFamilyInjection j (b ≫ s) n g (i ≫ s) (e) H
local notation "B₀" => Graded.push b s (b ≫ s) rfl
local notation "G" => Graded.push g (i ≫ s) (g ≫ i ≫ s) rfl
local notation "S" => ChowChern.expansionIso g (i ≫ s) H

include off cover hb in
theorem exceptionalFamily_exact : Function.Exact (J) (B₀) := by
  classical
  intro a
  constructor
  · intro ha
    have lift (t : E ⟶ Spec (.of k)) [LocallyOfFiniteType t]
        (ej : j ≫ b ≫ s = t) (eg : g ≫ i ≫ s = t) (p : ℤ) :
        ∃ z : ChowGroup (.ofField t) p,
          properChowPushOver j (b ≫ s) t ej p z = a p ∧
            properChowPushOver g (i ≫ s) t eg p z = 0 := by
      subst t
      exact exceptional_chow_of_kernel b i j g sq u v w off s hb cover p (a p) (congrFun ha p)
    choose y hy hz using lift (g ≫ i ≫ s) (e) rfl
    let A := (S).symm y
    have hS : (S) A = y := (S).apply_symm_apply y
    have h₀ : A 0 = 0 := by
      have Q := push_exceptional_columns n g (i ≫ s) (H.rankOne n k g (i ≫ s) (M))
        (polarized_pureDimension n k g (i ≫ s) (M) H) H A
      change G ((S) A) = A 0 at Q
      exact Q.symm.trans ((congrArg (G) hS).trans (funext hz))
    let t := fun j : Fin n ↦ A j.succ
    have ht : Fin.cons 0 t = A := by
      funext z; refine Fin.cases h₀.symm (fun l ↦ ?_) z
      exact Fin.cons_succ 0 t l
    refine ⟨t,?_⟩
    change Graded.push j (b ≫ s) (g ≫ i ≫ s) (e) ((S) (Fin.cons 0 t)) = a
    rw [ht,hS]
    exact funext hy
  · rintro ⟨t,rfl⟩
    let z := (S) (Fin.cons 0 t)
    have hz : G z = 0 := by
      exact (push_exceptional_columns n g (i ≫ s) (H.rankOne n k g (i ≫ s) (M))
        (polarized_pureDimension n k g (i ≫ s) (M) H) H (Fin.cons 0 t)).trans (Fin.cons_zero ..)
    funext p
    have tr := DFunLike.congr_fun (properSquare j b g i sq.w (g ≫ i ≫ s)
      (b ≫ s) (i ≫ s) s (e) rfl rfl rfl p) (z p)
    exact tr.trans ((congrArg (properChowPush i s p) (congrFun hz p)).trans (map_zero _))

include off cover hb in
/-- The retraction is fixed geometrically and is not an abstract
choice of a splitting of a short exact sequence of abelian groups. -/
def exceptionalFamilyEquiv (h : LocallyRegularSequence j.ker 1) :
    Graded.Family (b ≫ s) ≃ₗ[ℤ] (Fin n → Graded.Family (i ≫ s)) × Graded.Family s := by
  let J₁ := (J).toIntLinearMap
  let B₁ := (B₀).toIntLinearMap
  let R := (exceptionalFamilyRetraction j h (b ≫ s) n g (i ≫ s) (e) H).toIntLinearMap
  have ex : Function.Exact J₁ B₁ := exceptionalFamily_exact b i j g sq u v w off cover hb n s H
  have sur : Function.Surjective B₁ := by
    intro y
    have l (p : ℤ) := (chow_envelope_exact b s hb p).2 (y p)
    choose z hz using l
    exact ⟨z,funext hz⟩
  have left : R.comp J₁ = LinearMap.id := by
    apply LinearMap.ext
    exact exceptionalFamily_recover j h (b ≫ s) n g (i ≫ s) (e) H
  exact (ex.splitInjectiveEquiv sur ⟨R,left⟩).1
end TruthMines.Core.AlgebraicGeometry.Blowup.Chow
end
