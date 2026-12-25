/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.Topology.LocallyConstant.Basic
public import TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
public import TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.OpenSubgroupRetract

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (S : OpenSubgroup G) (A : Rep.{u} k S)

/-- The existing coinduced module for an open subgroup, with its finite coset evaluations. -/
abbrev openCoinduced : Rep.{u,u,u} k G := Rep.coind S.toSubgroup.subtype A

omit [IsTopologicalGroup G] in
theorem openCoinduced_eval_decompose (a : openCoinduced S A) (x : G) :
    a.val x = A.ρ (openSubgroupRetract S x)
      (a.val (rightCosetSection S (rightCosetProjection S x))) := by
  exact (congrArg a.val (openSubgroupRetract_decompose S x)).symm.trans
    (a.prop (openSubgroupRetract S x) (rightCosetSection S (rightCosetProjection S x)))

omit [IsTopologicalGroup G] in
/-- Evaluation on one representative of each right coset detects equality. -/
theorem openCoinduced_eval_injective :
    Function.Injective (fun a : openCoinduced S A => fun q =>
      a.val (rightCosetSection S q)) := by
  intro a b h
  apply Subtype.ext
  funext x
  rw [openCoinduced_eval_decompose S A a x, openCoinduced_eval_decompose S A b x]
  exact congrArg (A.ρ (openSubgroupRetract S x)) (congrFun h (rightCosetProjection S x))

/-- Every coinduced function itself is locally constant if the original
discrete coefficient action has locally constant orbits. -/
theorem openCoinduced_eval_locallyConstant
    (horbit : ∀ a : A, IsLocallyConstant (fun s : S => A.ρ s a))
    (a : openCoinduced S A) : IsLocallyConstant a.val := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hq : IsLocallyConstant (rightCosetProjection S) :=
    (IsLocallyConstant.iff_continuous _).mpr (rightCosetProjection_continuous S)
  have hγ : IsLocallyConstant (fun y : G => A.ρ (openSubgroupRetract S y)
      (a.val (rightCosetSection S (rightCosetProjection S x)))) :=
    (horbit _).comp_continuous (openSubgroupRetract_continuous S)
  filter_upwards [hq.eventually_eq x, hγ.eventually_eq x] with y hy hz
  rw [openCoinduced_eval_decompose S A a y, hy, openCoinduced_eval_decompose S A a x]
  exact hz

/-- Coinduction from an open subgroup of a compact group preserves the
discrete continuity condition: finitely many coset evaluations suffice. -/
theorem openCoinduced_orbit_locallyConstant [CompactSpace G]
    (horbit : ∀ a : A, IsLocallyConstant (fun s : S => A.ρ s a))
    (a : openCoinduced S A) : IsLocallyConstant (fun g : G => (openCoinduced S A).ρ g a) := by
  let : Finite (G ⧸ S.toSubgroup) := S.toSubgroup.quotient_finite_of_isOpen S.isOpen
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  have hq (q : G ⧸ S.toSubgroup) : IsLocallyConstant (fun h : G =>
      a.val (rightCosetSection S q * h)) :=
    (openCoinduced_eval_locallyConstant S A horbit a).comp_continuous
      (continuous_const.mul continuous_id)
  have hf : ∀ᶠ h in 𝓝 g, ∀ q : G ⧸ S.toSubgroup,
      a.val (rightCosetSection S q*h) = a.val (rightCosetSection S q*g) :=
    Filter.eventually_all.mpr fun q => (hq q).eventually_eq g
  filter_upwards [hf] with h hh
  apply openCoinduced_eval_injective S A
  funext q
  exact hh q

end TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology
