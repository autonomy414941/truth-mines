/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveBundleChowFormula

/-! # Explicit degree-by-degree columns of the integral bundle formula -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u
variable {k : Type u} [Field k] {Y X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian Y]
  [_root_.AlgebraicGeometry.IsNoetherian X]

/-- Repeated first Chern action with its precise homological source and
target degrees. At exponent zero it is the identity, not a projection. -/
def iteratedChernCap (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType t] [IsSeparated t]
    {M : Y.Modules} (hM : IsRankOneSchemeModule M) :
    (d : ℕ) → (p q : ℤ) → q=p+d → ChowGroup (.ofField t) q →+ ChowGroup (.ofField t) p
  | 0, p, q, h => by
    have e : p = q := by omega
    cases e
    exact AddMonoidHom.id _
  | d+1, p, q, h => (separatedChowCap t p hM).comp (iteratedChernCap t hM d (p+1) q (by omega))

theorem iteratedChernCap_family (t : Y ⟶ Spec (.of k)) [LocallyOfFiniteType t] [IsSeparated t]
    {M : Y.Modules} (hM : IsRankOneSchemeModule M) (d : ℕ) (p q : ℤ) (h : q=p+d) (a : Graded.Family t) :
    iteratedChernCap t hM d p q h (a q) = (Graded.cap t hM)^[d] a p := by
  induction d generalizing p q with
  | zero =>
    have e : p = q := by omega
    cases e
    rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    change separatedChowCap t p hM (iteratedChernCap t hM d (p+1) q _ (a q)) = separatedChowCap t p hM _
    rw [ih]

variable (n : ℕ) (k : Type u) [Field k] (π : Y ⟶ X) (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s]
  (M : Y.Modules) (hM : IsRankOneSchemeModule M)

section
variable [IsProper π] [Flat π] (hr : FibersOfPureDimension π n)

/-- The literal column c₁(M)^(n−j) ∘ π* from CH_(p−j)(X) to CH_p(Y). -/
def chernPowerPull (p : ℤ) (j : Fin (n+1)) :
    ChowGroup (.ofField s) (p-j.val) →+ ChowGroup (.ofField (π ≫ s)) p :=
  (iteratedChernCap (π ≫ s) hM (n-j.val) p (p+(n-j.val : ℕ)) rfl).comp
    (fieldFlatChowPull π s (π ≫ s) rfl hr (p-j.val) (p+(n-j.val : ℕ)) (by omega))

theorem bundleHom_apply (p : ℤ) (a : BundleCoefficients n k s p) :
    bundleHom n k π s M hM hr p a = ∑ j, chernPowerPull n k π s M hM hr p j (a j) := by
  let A (j : Fin (n+1)) := Graded.single s (p-(j.val : ℤ)) (a j)
  change (∑ j : Fin (n+1), (Graded.cap (π ≫ s) hM)^[n-j.val] (Graded.pull π s (π ≫ s) rfl hr (A j))) p = _
  rw [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [← iteratedChernCap_family (π ≫ s) hM (n-j.val) p (p+(n-j.val : ℕ)) rfl]
  rw [Graded.pull_apply _ _ _ _ _ _ (p-j.val) (by omega)]
  change iteratedChernCap _ _ _ _ _ _ (fieldFlatChowPull _ _ _ _ _ _ _ _ (Pi.single _ (a j) _)) = _
  rw [Pi.single_eq_same]; rfl

end

omit [_root_.AlgebraicGeometry.IsNoetherian Y] in
/-- Stacks 42.36.1 on a single graded Chow group. For d<n the answer
is zero; for d=n the degree constraint forces p=q and the answer is a. -/
theorem properChowPush_iterated_pull (h : IsPolarizedBundle n k π s M)
    (d : ℕ) (hd : d ≤ n) (q p : ℤ) (e : q+n=p+d) (a : ChowGroup (.ofField s) q) :
    letI : IsProper π := (h.proper_flat n k π s M).1
    letI : Flat π := (h.proper_flat n k π s M).2
    letI : _root_.AlgebraicGeometry.IsNoetherian Y := noetherianOverField (π ≫ s)
    ChowPush.properChowPush π s p
        (iteratedChernCap (π ≫ s) (h.rankOne n k π s M) d p (q+n) e
          (fieldFlatChowPull π s (π ≫ s) rfl (polarized_pureDimension n k π s M h) q (q+n) rfl a)) =
      if d=n then Pi.single q a p else 0 := by
  let : IsProper π := (h.proper_flat n k π s M).1
  let : Flat π := (h.proper_flat n k π s M).2
  let : _root_.AlgebraicGeometry.IsNoetherian Y := noetherianOverField (π ≫ s)
  let hM := h.rankOne n k π s M
  let hr := polarized_pureDimension n k π s M h
  let A := Graded.single s q a
  have ha : A q = a := Pi.single_eq_same _ _
  have hp := Graded.pull_apply π s (π ≫ s) rfl hr (q+n) q rfl A
  rw [ha] at hp
  rw [← hp,iteratedChernCap_family]
  change Graded.integrate π s (π ≫ s) rfl hr hM d A p = _
  rw [projective_moment_normalization n k π s hM hr h d hd]
  by_cases H : d=n <;> simp only [H,ite_true,ite_false] <;> rfl

omit [_root_.AlgebraicGeometry.IsNoetherian Y] in
/-- The forward equivalence is exactly the finite sum of the textbook
positive Chern-power columns, without choosing inverse coordinates. -/
theorem projectiveBundleChowEquiv_apply (h : IsPolarizedBundle n k π s M) (p : ℤ) (a : BundleCoefficients n k s p) :
    letI : IsProper π := (h.proper_flat n k π s M).1
    letI : Flat π := (h.proper_flat n k π s M).2
    letI : _root_.AlgebraicGeometry.IsNoetherian Y := noetherianOverField (π ≫ s)
    projectiveBundleChowEquiv n k π s M h p a =
      ∑ j, chernPowerPull n k π s M (h.rankOne n k π s M) (polarized_pureDimension n k π s M h) p j (a j) := by
  let : IsProper π := (h.proper_flat n k π s M).1
  let : Flat π := (h.proper_flat n k π s M).2
  let : _root_.AlgebraicGeometry.IsNoetherian Y := noetherianOverField (π ≫ s)
  exact bundleHom_apply n k π s M (h.rankOne n k π s M) _ p a

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
