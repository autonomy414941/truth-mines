module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Separation
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.AdditionLaw

/-!
# Descending homogeneous coordinates to an additive quotient
-/

@[expose] public section

namespace TruthMines.MixedRamification

noncomputable section

namespace Theta

open TruthMines.Core.Geometry.Hodge
open Finset Filter Complex
open scoped Topology ComplexConjugate Real

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable {L : Submodule ℤ V}
variable (H : HermitianPolarization L)

open Graph

variable {I A : Type} [Fintype I] [AddCommGroup A] {n : ℕ}
variable {P : I → V → ℂ} {π₀ : V →+ A} {Q : Coordinates I A}

structure QuotientMap (L : Submodule ℤ V) (π₀ : V →+ A) : Prop where
  surj : Function.Surjective π₀
  ker : ∀ x, π₀ x = 0 ↔ x ∈ L

def Models (P : I → V → ℂ) (π₀ : V →+ A) (Q : Coordinates I A) : Prop :=
  ∀ x, Rep Q (coord P x) (π₀ x)

variable [FiniteDimensional ℂ V] [DiscreteTopology L] {H}

theorem Full.descend (hP : Full H n P) (hn : Large H n) (hπ : QuotientMap L π₀) :
    ∃ Q, Models P π₀ Q := by
  choose u hu using hπ.surj
  let v := fun a => coord P (u a)
  let t := fun a => (‖v a‖ : ℂ)
  have ht (a : A) : t a ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hP.nonzero hn _))
  let Q : Coordinates I A :=
    { val := fun a => (t a)⁻¹ • v a
      unit := fun a => by
        rw [norm_smul,norm_inv,show ‖t a‖ = ‖v a‖ by
          unfold t; rw [Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hP.nonzero hn _)) }
  refine ⟨Q,fun x => ?_⟩
  have e : x-u (π₀ x) ∈ L := (hπ.ker _).mp (by rw [map_sub,hu,sub_self])
  have he := hP.periodic hn.1 (u (π₀ x)) ⟨_,e⟩
  change coord P (u (π₀ x)+(x-u (π₀ x))) = _ at he
  rw [add_sub_cancel] at he
  refine ⟨factor H n (x-u (π₀ x)) (u (π₀ x)) * t (π₀ x),mul_ne_zero
    (factor_ne _ _ _ _) (ht _),?_⟩
  rw [he,← smul_smul]
  change _ = _ • (t (π₀ x) • ((t (π₀ x))⁻¹ • v (π₀ x)))
  rw [smul_inv_smul₀ (ht _)]

theorem Models.inj (h : Models P π₀ Q) (hP : Full H n P) (hn : Large H n)
    (hπ : QuotientMap L π₀) (hL : Covered L) : Separates Q := by
  intro a b c _ e
  obtain ⟨x,rfl⟩ := hπ.surj a
  obtain ⟨y,rfl⟩ := hπ.surj b
  obtain ⟨r,_,hr⟩ := h x
  obtain ⟨s,hs,hq⟩ := h y
  apply sub_eq_zero.mp
  rw [← map_sub,hπ.ker]
  apply hP.separates hL hn (c := r*(c*s⁻¹))
  rw [hr,hq,e,← smul_smul,← smul_smul,inv_smul_smul₀ hs]

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem Models.reverse (h : Models P π₀ Q) (x : V) {p : Points I} (hp : Rep Q p (π₀ x)) :
    ∃ r : ℂ, r ≠ 0 ∧ p = r • coord P x := by
  obtain ⟨c,hc,rfl⟩ := hp
  obtain ⟨s,hs,e⟩ := h x
  exact ⟨c*s⁻¹,mul_ne_zero hc (inv_ne_zero hs),by rw [e,← smul_smul,inv_smul_smul₀ hs]⟩

omit [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem Models.cone (h : Models P π₀ Q) (hs : Function.Surjective π₀) :
    imageCone Q = coneOf P := by
  ext p
  constructor
  · rintro (rfl|⟨a,ha⟩)
    · exact ⟨0,0,zero_smul _ _⟩
    obtain ⟨x,rfl⟩ := hs a
    obtain ⟨r,_,e⟩ := h.reverse x ha
    exact ⟨x,r,e.symm⟩
  · rintro ⟨x,r,rfl⟩
    by_cases hr : r = 0
    · exact Or.inl (by rw [hr,zero_smul])
    exact Or.inr ⟨_,(h x).smul hr⟩

theorem Models.holomorphic {d : ℕ} {M : Submodule ℤ (Chart d)} [DiscreteTopology M]
    {K : HermitianPolarization M} {P : I → Chart d → ℂ} {q : Chart d →+ A}
    (h : Models P q Q) (hP : Full K n P) (hn : 0 < n) : Holomorphic Q q := by
  choose r hr he using h
  intro x
  refine ⟨fun z => gauge K n z * r z,mul_ne_zero (gauge_ne _ _ _) (hr x),fun i => ?_⟩
  have e (z : Chart d) : P i z = r z * Q.val (q z) i := congrFun (he z) i
  simpa only [e,mul_assoc] using hP.holomorphic hn i x

end Theta

end

end TruthMines.MixedRamification
