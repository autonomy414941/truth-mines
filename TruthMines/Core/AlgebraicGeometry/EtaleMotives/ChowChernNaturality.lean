/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowChernHomogeneous

/-! # Naturality of the signed Chern coefficients

The projective relation is transported on Chow groups. In particular, the
coefficient of every power, not merely the whole sum, commutes with the
proper pushforward in a Cartesian square with its true pulled polarization.
-/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.ChowChern
universe u
variable {K : Type u} [Field K] {P Q X Y : Scheme.{u}}
  [_root_.AlgebraicGeometry.IsNoetherian P] [_root_.AlgebraicGeometry.IsNoetherian Q]
  [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
  (π : P ⟶ X) (ρ : Q ⟶ Y) [IsProper π] [Flat π] [IsProper ρ] [Flat ρ]
  (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [IsSeparated s]
  (t : Y ⟶ Spec (.of K)) [LocallyOfFiniteType t] [IsSeparated t]
  {M : P.Modules} {N : Q.Modules} {n : ℕ} (h : IsPolarizedBundle n K π s M)
  (g : IsPolarizedBundle n K ρ t N)
local notation "C" => Graded.cap (π ≫ s) (h.rankOne n K π s M)
local notation "D" => Graded.cap (ρ ≫ t) (g.rankOne n K ρ t N)
local notation "F" => Graded.pull π s (π ≫ s) rfl (polarized_pureDimension n K π s M h)
local notation "G" => Graded.pull ρ t (ρ ≫ t) rfl (polarized_pureDimension n K ρ t N g)

/-- A commuting square on Chow families with its actual hyperplane action
transports the signed Chern operators. This intermediate statement treats
the push and pull directions uniformly. -/
theorem positive_transport
    (i : Graded.Family s →+ Graded.Family t) (l : Graded.Family (π ≫ s) →+ Graded.Family (ρ ≫ t))
    (hF : ∀ a, l (F a) = G (i a)) (hC : Semiconj l C D)
    (j : Fin (n+1)) (a : Graded.Family s) :
    i (positive π s h j a) = positive ρ t g j (i a) := by
  have eq := coefficients_unique ρ t g (i a) (fun b ↦ i (coefficients π s h a b)) (by
    change (∑ b : Fin (n+1), D^[n-b.val] (G (i (coefficients π s h a b)))) = D^[n+1] (G (i a))
    rw [← hF a,← (hC.iterate_right (n+1)) (F a)]
    calc
      _ = ∑ b : Fin (n+1), l (C^[n-b.val] (F (coefficients π s h a b))) := by
        refine Finset.sum_congr rfl (fun b _ ↦ ?_)
        rw [← hF (coefficients π s h a b)]
        exact ((hC.iterate_right (n-b.val)) _).symm
      _ = _ := (map_sum l _ _).symm.trans (congrArg l (coefficients_spec π s h a)))
  change i (((-1:ℤ)^j.val) • (coefficients π s h a j)) = ((-1:ℤ)^j.val) • (coefficients ρ t g (i a) j)
  rw [map_zsmul,congrFun eq j]

theorem positive_proper (i : X ⟶ Y) (l : P ⟶ Q) (sq : IsPullback l π ρ i)
    [IsProper i] [IsProper l] (ei : i ≫ t = s)
    (eM : (Scheme.Modules.pullback l).obj N ≅ M) (j : Fin (n+1)) (a : Graded.Family s) :
    Graded.push i t s ei (positive π s h j a) =
      positive ρ t g j (Graded.push i t s ei a) := by
  let el : l ≫ ρ ≫ t = π ≫ s := (sq.w_assoc t).trans (congrArg (π ≫ ·) ei)
  apply positive_transport π ρ s t h g _ (Graded.push l (ρ ≫ t) (π ≫ s) el)
  · intro z
    exact Graded.proper_flat_square sq t (ρ ≫ t) rfl s ei (π ≫ s) el rfl
      (polarized_pureDimension n K ρ t N g) (polarized_pureDimension n K π s M h) z
  · intro z
    rw [← Graded.cap_iso (π ≫ s) eM (isRankOneSchemeModule_pullback l (g.rankOne n K ρ t N))
      (h.rankOne n K π s M)]
    exact Graded.push_cap l (ρ ≫ t) (π ≫ s) el _ z

theorem positive_flat (i : Y ⟶ X) (l : Q ⟶ P) (sq : IsPullback l ρ π i)
    [LocallyOfFiniteType i] [QuasiCompact i] [Flat i]
    [LocallyOfFiniteType l] [QuasiCompact l] [Flat l] (ei : i ≫ s = t)
    {v : ℕ} (hi : FibersOfPureDimension i v) (hl : FibersOfPureDimension l v)
    (eM : (Scheme.Modules.pullback l).obj M ≅ N) (j : Fin (n+1)) (a : Graded.Family s) :
    Graded.pull i s t ei hi (positive π s h j a) =
      positive ρ t g j (Graded.pull i s t ei hi a) := by
  let el : l ≫ π ≫ s = ρ ≫ t := (sq.w_assoc s).trans (congrArg (ρ ≫ ·) ei)
  apply positive_transport π ρ s t h g _ (Graded.pull l (π ≫ s) (ρ ≫ t) el hl)
  · intro z
    rw [Graded.pull_comp,Graded.pull_comp]
    exact DFunLike.congr_fun (Graded.pull_congr (l ≫ π) (ρ ≫ i) sq.w s (ρ ≫ t) _ _ (by omega) _ _) z
  · intro z
    rw [← Graded.cap_iso (ρ ≫ t) eM (isRankOneSchemeModule_pullback l (h.rankOne n K π s M))
      (g.rankOne n K ρ t N)]
    exact (Graded.pull_cap l (π ≫ s) (ρ ≫ t) el hl _ z).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace.ChowChern
