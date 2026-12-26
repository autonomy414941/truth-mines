/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.C1.Tsen
public import TruthMines.Core.Algebra.CentralSimple.ReducedNormForm
public import TruthMines.Core.Algebra.BrauerGroup.IndexCharacterization

/-!
# Brauer groups of C1 fields and Tsen's corollary

A genuine central division algebra of degree d>1 would have a
homogeneous reduced norm form of degree d in d² variables. The
C1 property would force a nonzero norm-zero element, contrary
to division. Hence every actual Brauer class is trivial.

This is the native Brauer-group vanishing theorem in particular
for the function field of a curve over an algebraically closed
field (Stacks, Lemma 59.67.11).
-/

@[expose] public noncomputable section
open TruthMines.Core.Algebra.CentralSimple
open TruthMines.Core.Algebra.BrauerGroup

namespace TruthMines.Core.FieldTheory.C1

universe u v
variable {K : Type u} [Field K]

/-- Over a C1 field every class in the actual native Brauer group
is the trivial class. The homogeneous form used is the genuine
reduced norm of its central division representative. -/
theorem brauerGroup_eq_one_of_isC1Field (h : IsC1Field K)
    (x : _root_.BrauerGroup.{u,u} K) : x = 1 := by
  by_cases hd1 : brauerIndex x = 1
  · have hd := brauerPeriod_dvd_index x
    rw [hd1] at hd
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)
  exfalso
  obtain ⟨D,hD,hAlg,hFin,hCent,hd,hx⟩ := exists_centralDivisionRepresentative_index x
  let : DivisionRing D := hD
  let : Algebra K D := hAlg
  let : FiniteDimensional K D := hFin
  let : Algebra.IsCentral K D := hCent
  have hdpos := brauerIndex_pos x
  have hdgt : 1 < brauerIndex x := by omega
  have hdegree : centralSimpleDegree K D = brauerIndex x := by
    rw [centralSimpleDegree,hd,Nat.sqrt_eq']
  let b := Module.finBasis K D
  obtain ⟨p,hp,he⟩ := exists_homogeneous_reducedNormForm (K:=K) b
  rw [hdegree] at hp
  have hlt : brauerIndex x < Fintype.card (Fin (Module.finrank K D)) := by
    rw [Fintype.card_fin,hd]
    nlinarith
  obtain ⟨c,hc,hzero⟩ := h.exists_zero hdpos hlt p hp
  let z : D := ∑ i, c i • b i
  have hnorm : reducedNorm (K:=K) z = 0 := (he c).symm.trans hzero
  have hnz : z ≠ 0 := by
    intro hz
    apply hc
    have hcoord : b.equivFun.symm c = 0 := by
      rw [Module.Basis.equivFun_symm_apply]
      exact hz
    have hh := congrArg b.equivFun hcoord
    rwa [LinearEquiv.apply_symm_apply,map_zero] at hh
  exact ((isUnit_iff_reducedNorm_ne_zero (K:=K) z).1
    (isUnit_iff_ne_zero.mpr hnz)) hnorm

/-- Brauer group vanishing over an arbitrary C1 field. -/
theorem brauerGroup_subsingleton_of_isC1Field (h : IsC1Field K) :
    Subsingleton (_root_.BrauerGroup.{u,u} K) :=
  ⟨fun x y => (brauerGroup_eq_one_of_isC1Field h x).trans
    (brauerGroup_eq_one_of_isC1Field h y).symm⟩

/-- Gille–Szamuely Proposition 6.2.3 (Brauer-group assertion):
every finite extension of a C1 field has trivial native Brauer
group, even if the extension is inseparable. -/
theorem brauerGroup_subsingleton_finiteExtension_of_isC1Field (h : IsC1Field K)
    {F : Type v} [Field F] [Algebra K F] [FiniteDimensional K F] :
    Subsingleton (_root_.BrauerGroup.{v,v} F) :=
  brauerGroup_subsingleton_of_isC1Field h.finiteExtension

/-- Tsen's Brauer-group corollary for every function field over an
algebraically closed field, using the Mathlib predicate itself. -/
theorem brauerGroup_subsingleton_of_functionField (K : Type u) (F : Type v)
    [Field K] [IsAlgClosed K] [Field F] [Algebra (RatFunc K) F] [FunctionField K F] :
    Subsingleton (_root_.BrauerGroup.{v,v} F) :=
  brauerGroup_subsingleton_of_isC1Field (isC1Field_functionField (K:=K))

/-- Tsen's corollary for the intrinsic finitely generated
transcendence-degree-one field of a curve. -/
theorem brauerGroup_subsingleton_of_trdeg_one (K F : Type u) [Field K] [IsAlgClosed K] [Field F]
    [Algebra K F] [Algebra.EssFiniteType K F] (htr : Algebra.trdeg K F = 1) :
    Subsingleton (_root_.BrauerGroup.{u,u} F) :=
  brauerGroup_subsingleton_of_isC1Field (isC1Field_of_trdeg_one K F htr)

/-- Chevalley–Warning and the genuine norm form also give the
triviality of the native Brauer group of a finite field. -/
theorem brauerGroup_subsingleton_of_finite [Finite K] :
    Subsingleton (_root_.BrauerGroup.{u,u} K) :=
  brauerGroup_subsingleton_of_isC1Field isC1Field_of_finite

end TruthMines.Core.FieldTheory.C1
