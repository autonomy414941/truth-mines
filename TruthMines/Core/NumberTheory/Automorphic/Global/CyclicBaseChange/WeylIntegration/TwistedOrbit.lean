/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.RationalTorus
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.RationalNorm
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.UnramifiedUnitTransfer

/-!
# Cyclic norm-image torus and its actual twisted orbits

The norm-image parameter is the genuine rational regular torus
restricted to the image of the cyclic norm. No split or unramified
assumption is imposed. The same native quotient used for orbital
integrals is used for twisted conjugation.
-/

@[expose] public section
noncomputable section

open Matrix Set
open TruthMines.Core.NumberTheory.Automorphic.Shintani

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)

/-- The regular torus points which are exact norms of genuine matrices. -/
def normImageTorus (σ : Gal(E/F)) (u : B) :=
  {t : B // t ∈ rationalTorus u ∧ t.val.charpoly.Separable ∧ ∃ δ : G, cyclicNorm σ n δ = φ t}

/-- A chosen lift of a regular norm point. All subsequent orbit values
are independent of the quotient representative; a locally analytic lift
will be constructed for the change-of-variables argument. -/
def normLift {σ : Gal(E/F)} {u : B} (t : normImageTorus σ u) : G :=
  t.prop.2.2.choose

theorem normLift_spec {σ : Gal(E/F)} {u : B} (t : normImageTorus σ u) :
    cyclicNorm σ n (normLift t) = φ t.val := t.prop.2.2.choose_spec

/-- The actual left twisted conjugation action, in right coset coordinates. -/
def twistedOrbitValue (σ : Gal(E/F)) (δ g : G) : G :=
  g * δ * glCoefficients n σ g⁻¹

theorem twistedOrbitValue_mul (σ : Gal(E/F)) (δ g h : G) :
    twistedOrbitValue σ δ (g*h) = twistedOrbitValue σ (twistedOrbitValue σ δ h) g := by
  simp only [twistedOrbitValue,_root_.mul_inv_rev,map_mul]
  group

@[simp] theorem twistedOrbitValue_one (σ : Gal(E/F)) (δ : G) :
    twistedOrbitValue σ δ 1 = δ := by simp [twistedOrbitValue]

/-- Two actual orbit representatives give the same value precisely when
their right cosets of the twisted centralizer agree. -/
theorem twistedOrbitValue_eq_iff (σ : Gal(E/F)) (δ g h : G) :
    twistedOrbitValue σ δ g = twistedOrbitValue σ δ h ↔
      g⁻¹*h ∈ twistedCentralizer σ n δ := by
  have ha : twistedOrbitValue σ δ (g⁻¹*h) =
      twistedOrbitValue σ (twistedOrbitValue σ δ h) g⁻¹ :=
    twistedOrbitValue_mul σ δ g⁻¹ h
  have hfix (k : G) : twistedOrbitValue σ δ k = δ ↔
      k ∈ twistedCentralizer σ n δ := by
    rw [mem_twistedCentralizer_iff,twistedOrbitValue,map_inv]
    constructor
    · intro he
      calc
        δ * glCoefficients n σ k =
          (k * δ * (glCoefficients n σ k)⁻¹) * glCoefficients n σ k := by rw [he]
        _ = k * δ := by group
    · intro he
      calc
        k * δ * (glCoefficients n σ k)⁻¹ =
          δ * glCoefficients n σ k * (glCoefficients n σ k)⁻¹ := by rw [he]
        _ = δ := by group
  rw [← hfix,ha]
  constructor
  · intro he
    rw [← he,← twistedOrbitValue_mul,inv_mul_cancel,twistedOrbitValue_one]
  · intro he
    have H := congrArg (fun z => twistedOrbitValue σ z g) he
    rw [← twistedOrbitValue_mul,mul_inv_cancel,twistedOrbitValue_one] at H
    exact H.symm

theorem cyclicNorm_twistedOrbitValue (σ : Gal(E/F)) (δ g : G) :
    cyclicNorm σ n (twistedOrbitValue σ δ g) = g * cyclicNorm σ n δ * g⁻¹ := by
  have h := orderedNorm_twisted_conjugate (glCoefficients n σ) g⁻¹ δ (orderOf σ)
  rw [inv_inv,← map_pow,pow_orderOf_eq_one,map_one,MulAut.one_apply] at h
  simpa only [cyclicNorm,twistedOrbitValue] using h

/-- A regular member of the rational torus still has the same
centralizer after scalar extension. -/
private theorem scalarTorus_eq (σ : Gal(E/F)) (u : B) (hu : u.val.charpoly.Separable)
    (t : normImageTorus σ u) :
    rationalTorus (φ t.val)=rationalTorus (φ u) := by
  have hu' : (φ u).val.charpoly.Separable := by
    change (u.val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]; exact hu.map
  have ht' : (φ t.val).val.charpoly.Separable := by
    change (t.val.val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]; exact t.prop.2.1.map
  have hm : φ t.val ∈ rationalTorus (φ u) := by
    rw [Subgroup.mem_centralizer_singleton_iff,← map_mul,← map_mul]
    exact congrArg φ (Subgroup.mem_centralizer_singleton_iff.mp t.prop.1)
  exact rationalTorus_eq_of_mem hu' ht' hm

/-- The exact norm lifts lie in the actual scalar-extended torus
T(E), not just the ambient group. -/
theorem regularNormLift_mem_scalarTorus (σ : Gal(E/F)) (u : B)
    (hu : u.val.charpoly.Separable) (t : normImageTorus σ u) (a : G)
    (ha : cyclicNorm σ n a=φ t.val) : a∈rationalTorus (φ u) := by
  rw [← scalarTorus_eq σ u hu t]
  exact mem_rationalNorm_centralizer ha

/-- A regular norm fiber in T(E) is exactly a coset of
T(E)^(1-σ). This identifies the integral over the norm-image torus
with the torus quotient in the classical formula. -/
theorem regularNormLift_fiber [FiniteDimensional F E] [Infinite F]
    (σ : Gal(E/F)) (u : B) (hu : u.val.charpoly.Separable)
    (t : normImageTorus σ u) (a b : G) (ha : cyclicNorm σ n a=φ t.val) :
    cyclicNorm σ n b=φ t.val ↔
      ∃ g∈rationalTorus (φ u), b=a*(g*(glCoefficients n σ g)⁻¹) := by
  have hu' : (φ u).val.charpoly.Separable := by
    change (u.val.map (algebraMap F E)).charpoly.Separable
    rw [Matrix.charpoly_map]; exact hu.map
  have haT := regularNormLift_mem_scalarTorus σ u hu t a ha
  constructor
  · intro hb
    have hn : IsConj (cyclicNorm σ n a) (cyclicNorm σ n b) := by rw [ha,hb]
    obtain ⟨g,hg⟩ := (cyclicNorm_isConj_iff_twistedConj σ n a b).mp hn
    let c := g⁻¹
    have hval : twistedOrbitValue σ a c=b := by simpa only [twistedOrbitValue,c,inv_inv] using hg
    have hconj : c*φ t.val*c⁻¹=φ t.val := by
      calc
        _ = cyclicNorm σ n (twistedOrbitValue σ a c) := by rw [cyclicNorm_twistedOrbitValue,ha]
        _ = _ := hval ▸ hb
    have hcT : c ∈ rationalTorus (φ t.val) := by
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      calc
        c*φ t.val=(c*φ t.val*c⁻¹)*c := by group
        _=φ t.val*c := by rw [hconj]
    rw [scalarTorus_eq σ u hu t] at hcT
    refine ⟨c,hcT,?_⟩
    rw [← hval,twistedOrbitValue,map_inv,(commute_rationalTorus hu' hcT haT).eq,mul_assoc]
  · rintro ⟨g,hg,rfl⟩
    have hval : a*(g*(glCoefficients n σ g)⁻¹)=twistedOrbitValue σ a g := by
      rw [twistedOrbitValue,map_inv,(commute_rationalTorus hu' hg haT).eq,mul_assoc]
    have hg' : g∈rationalTorus (φ t.val) := by rw [scalarTorus_eq σ u hu t]; exact hg
    rw [hval,cyclicNorm_twistedOrbitValue,ha,
      Subgroup.mem_centralizer_singleton_iff.mp hg',mul_assoc,mul_inv_cancel,mul_one]

/-- The true orbit parameter domain, with the same right group quotient as
the existing quotient Haar integrals. -/
abbrev normOrbitDomain (σ : Gal(E/F)) (u : B) :=
  normImageTorus σ u × (G ⧸ (rationalTorus u).map φ)

/-- The evaluation on the actual quotient domain. A choice of lift and a
choice of coset representative enter only through the orbit value. -/
def normOrbitMap (σ : Gal(E/F)) (u : B) (x : normOrbitDomain σ u) : G :=
  twistedOrbitValue σ (normLift x.1) (Quotient.out x.2)

/-- The quotient representative is immaterial whenever its actual
centralizer is the transported base torus. -/
theorem normOrbitMap_mk (σ : Gal(E/F)) (u : B) (t : normImageTorus σ u)
    (hC : twistedCentralizer σ n (normLift t) = (rationalTorus u).map φ) (g : G) :
    normOrbitMap σ u (t,(g : G ⧸ (rationalTorus u).map φ)) =
      twistedOrbitValue σ (normLift t) g := by
  apply (twistedOrbitValue_eq_iff σ _ _ _).mpr
  rw [hC,← QuotientGroup.eq]
  exact Quotient.out_eq' _

/-- For each fixed norm point, the quotient orbit map is injective. -/
theorem normOrbitMap_injective_fiber (σ : Gal(E/F)) (u : B) (t : normImageTorus σ u)
    (hC : twistedCentralizer σ n (normLift t) = (rationalTorus u).map φ) :
    Function.Injective (fun q : G ⧸ (rationalTorus u).map φ => normOrbitMap σ u (t,q)) := by
  intro q q' he
  have h := (twistedOrbitValue_eq_iff σ (normLift t) (Quotient.out q) (Quotient.out q')).mp he
  rw [hC,← QuotientGroup.eq] at h
  let g : G := Quotient.out q
  let g' : G := Quotient.out q'
  have hq : (g : G ⧸ (rationalTorus u).map φ) = q := Quotient.out_eq' q
  have hq' : (g' : G ⧸ (rationalTorus u).map φ) = q' := Quotient.out_eq' q'
  exact hq.symm.trans (h.trans hq')

theorem normOrbitMap_norm (σ : Gal(E/F)) (u : B) (x : normOrbitDomain σ u) :
    cyclicNorm σ n (normOrbitMap σ u x) =
      Quotient.out x.2 * φ x.1.val * (Quotient.out x.2)⁻¹ := by
  rw [normOrbitMap,cyclicNorm_twistedOrbitValue,normLift_spec]

/-- Ordinary conjugacy of the two actual rational norm parameters follows
from equality of their twisted orbit values. -/
theorem isConj_of_normOrbitMap_eq (σ : Gal(E/F)) {u u' : B}
    (x : normOrbitDomain σ u) (y : normOrbitDomain σ u') (he : normOrbitMap σ u x = normOrbitMap σ u' y) :
    IsConj x.1.val y.1.val := by
  apply (rationalConj_iff_extension (E:=E) _ _).mp
  have hx : IsConj (φ x.1.val) (cyclicNorm σ n (normOrbitMap σ u x)) :=
    isConj_iff.mpr ⟨Quotient.out x.2,(normOrbitMap_norm σ u x).symm⟩
  have hy : IsConj (φ y.1.val) (cyclicNorm σ n (normOrbitMap σ u' y)) :=
    isConj_iff.mpr ⟨Quotient.out y.2,(normOrbitMap_norm σ u' y).symm⟩
  rw [he] at hx
  exact hx.trans hy.symm

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
