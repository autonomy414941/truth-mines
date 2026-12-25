/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.TorusAlgebra
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.TwistedOrbit
public import TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration.RegularNormLocus

/-!
# Local sections of the cyclic norm on a genuine rational torus

At every exact regular norm the power chart in the rational
centralizer lifts a whole neighborhood of norm points. The two inverse
identities retain the explicit multiplicative local parameters needed
for the orbit-map Jacobian, including ramified and wild degrees.
-/

@[expose] public section
noncomputable section

open Matrix Set
open scoped Matrix.Norms.Operator
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.LinearAlgebra.Matrix.RegularCentralizer

namespace TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration

section Algebra

variable {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)

/-- Coefficient action fixes every genuinely scalar-extended base matrix. -/
theorem glCoefficients_base (σ : Gal(E/F)) (a : B) :
    glCoefficients n σ (φ a) = φ a := by
  apply Units.ext
  ext i j
  exact σ.commutes (a.val i j)

/-- Multiplying a norm lift by a commuting base matrix multiplies its
norm by the degree power of that actual base matrix. -/
theorem cyclicNorm_mul_base (σ : Gal(E/F)) (δ : G) (b : B) (hc : Commute δ (φ b)) :
    cyclicNorm σ n (δ * φ b) = cyclicNorm σ n δ * (φ b)^(orderOf σ) := by
  let β := glCoefficients n σ
  have hfix : ∀ k : ℕ, (β^k) (φ b) = φ b := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ,MulAut.mul_apply,glCoefficients_base,ih]
  have hcomm (k : ℕ) : Commute ((β^k) δ) (φ b) := by
    have h := hc.map (β^k).toMonoidHom
    change Commute ((β^k) δ) ((β^k) (φ b)) at h
    rwa [hfix] at h
  have hN : ∀ k, twistedNorm β k (δ * φ b) = twistedNorm β k δ * (φ b)^k := by
    intro k
    induction k with
    | zero => simp [twistedNorm]
    | succ k ih =>
      rw [twistedNorm,twistedNorm,ih,map_mul,hfix,pow_succ]
      rw [← mul_assoc, mul_assoc (twistedNorm β k δ),← ((hcomm k).pow_right k).eq]
      group
  exact hN _

end Algebra

section Topology

variable {F E : Type*} [NontriviallyNormedField F] [NontriviallyNormedField E]
variable [NormedAlgebra F E] [CompleteSpace F] [CompleteSpace E] [FiniteDimensional F E] [CharZero F]
variable {n : ℕ}
local notation "B" => GeneralLinearGroup (Fin n) F
local notation "G" => GeneralLinearGroup (Fin n) E
local notation "φ" => GeneralLinearGroup.map (algebraMap F E)

omit [CompleteSpace F] [CompleteSpace E] [FiniteDimensional F E] [CharZero F] in
private theorem continuous_scalarExtension_GL :
    Continuous (φ : B → G) := by
  have hv : Continuous (fun g : B => (φ g).val) := by
    apply continuous_matrix
    intro i j
    exact (continuous_algebraMap F E).comp (Units.continuous_val.matrix_elem i j)
  apply Units.continuous_iff.mpr
  refine ⟨hv,?_⟩
  simpa only [Function.comp_def,map_inv] using hv.comp continuous_inv

omit [CompleteSpace E] in
/-- The regular norm locus in the actual group is open. The same
coordinate polynomial as in the conull argument supplies this fact. -/
theorem isOpen_cyclicNorm_regular (σ : Gal(E/F)) :
    IsOpen {g : G | (cyclicNorm σ n g).val.charpoly.Separable} := by
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let b := Module.finBasis F (Matrix (Fin n) (Fin n) E)
  let e := b.equivFun.toContinuousLinearEquiv
  obtain ⟨p,hp,hp'⟩ := cyclicNorm_exceptional_polynomial b σ
  have hc : Continuous (fun g : G => MvPolynomial.eval
    (fun i => algebraMap F E (b.repr g.val i)) p) :=
    (MvPolynomial.continuous_eval p).comp (continuous_pi fun i =>
      (continuous_algebraMap F E).comp ((continuous_apply i).comp
        (e.continuous.comp Units.continuous_val)))
  have he : {g : G | (cyclicNorm σ n g).val.charpoly.Separable} =
      {g : G | MvPolynomial.eval (fun i => algebraMap F E (b.repr g.val i)) p = 0}ᶜ := by
    ext g
    change (cyclicNorm σ n g).val.charpoly.Separable ↔ ¬ (MvPolynomial.eval (fun i => algebraMap F E (b.repr g.val i)) p = 0)
    rw [hp' g,not_not]
  rw [he]
  exact (isClosed_singleton.preimage hc).isOpen_compl

theorem isOpen_GL_regular :
    IsOpen {g : B | g.val.charpoly.Separable} := by
  have h := isOpen_cyclicNorm_regular (F:=F) (E:=F) (n:=n) (1 : Gal(F/F))
  have he : ∀ g : B, cyclicNorm (1 : Gal(F/F)) n g = g := by
    intro g
    simp [cyclicNorm,twistedNorm]
  simpa only [he] using h

/-- Transport the local degree-power chart onto the actual rational torus
group. -/
theorem exists_local_torus_power_chart (u : B) (d : ℕ) (hd : d ≠ 0) :
    ∃ S U : Set (rationalTorus u), IsOpen S ∧ IsOpen U ∧ 1 ∈ S ∧ 1 ∈ U ∧
      ∃ r : U → rationalTorus u,
        Continuous r ∧ (∀ a : U, r a ∈ S ∧ r a^d=a.val) ∧
        (∀ b : rationalTorus u, b ∈ S → ∃ h : b^d∈U, r ⟨b^d,h⟩=b) := by
  let e := torusAlgebraUnitsHomeomorph u
  obtain ⟨S,U,hS,hU,h1,h2,r,hr,hpow,hroot⟩ :=
    exists_local_unit_power_chart F (torusAlgebra u) d hd
  let S' := e.symm ⁻¹' S
  let U' := e.symm ⁻¹' U
  let f : U' → U := fun a => ⟨e.symm a.val,a.prop⟩
  have hf : Continuous f := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  let r' : U' → rationalTorus u := fun a => e (r (f a))
  refine ⟨S',U',hS.preimage e.symm.continuous,hU.preimage e.symm.continuous,
    by simpa [S'] using h1,by simpa [U'] using h2,r',e.continuous.comp (hr.comp hf),?_,?_⟩
  · intro a
    have h := hpow (f a)
    refine ⟨?_,?_⟩
    · change e.symm (e (r (f a))) ∈ S
      simpa only [e.symm_apply_apply] using h.1
    · change e (r (f a))^d = _
      rw [← map_pow,h.2]
      exact e.apply_symm_apply _
  · intro b hb
    obtain ⟨h,hh⟩ := hroot (e.symm b) hb
    have h' : b^d ∈ U' := by change e.symm (b^d) ∈ U; rwa [map_pow]
    refine ⟨h',?_⟩
    change e (r (f ⟨b^d,h'⟩)) = b
    have he : f ⟨b^d,h'⟩ = ⟨(e.symm b)^d,h⟩ := Subtype.ext (map_pow _ _ _)
    rw [he,hh,e.apply_symm_apply]

omit [CompleteSpace E] in
/-- A local section of the actual norm on a rational torus, in explicit
degree-power coordinates. The lift over the translated power of any
source parameter is exactly the chosen lift multiplied by that parameter.
-/
theorem exists_exact_torus_norm_chart (σ : Gal(E/F)) (u : B) (hu : u.val.charpoly.Separable)
    (t₀ : rationalTorus u) (ht : t₀.val.val.charpoly.Separable) (δ : G)
    (hN : cyclicNorm σ n δ = φ t₀.val) :
    ∃ S U : Set (rationalTorus u), IsOpen S ∧ IsOpen U ∧ 1∈S ∧ t₀∈U ∧
      ∃ L : U → G, Continuous L ∧
        (∀ t : U, cyclicNorm σ n (L t) = φ t.val.val) ∧
        (∀ b : rationalTorus u, b ∈ S → ∃ h : t₀*b^(orderOf σ)∈U,
          L ⟨t₀*b^(orderOf σ),h⟩ = δ*φ b.val) ∧
        (∀ t : U, ∃ b : rationalTorus u, b∈S ∧ t₀*b^(orderOf σ)=t.val ∧ L t = δ*φ b.val) := by
  obtain ⟨S,V,hS,hV,h1,h2,r,hr,hpow,hroot⟩ :=
    exists_local_torus_power_chart u (orderOf σ) (orderOf_pos σ).ne'
  let U := (fun t : rationalTorus u => t₀⁻¹*t) ⁻¹' V
  let f : U → V := fun t => ⟨t₀⁻¹*t.val,t.prop⟩
  have hf : Continuous f := (continuous_const.mul continuous_subtype_val).subtype_mk _
  let L : U → G := fun t => δ * φ (r (f t)).val
  have hL : Continuous L := continuous_const.mul
    (continuous_scalarExtension_GL.comp (continuous_subtype_val.comp (hr.comp hf)))
  have hcomm (b : rationalTorus u) : Commute δ (φ b.val) := by
    have hb : b.val ∈ rationalTorus t₀.val := by
      rw [rationalTorus_eq_of_mem hu ht t₀.prop]
      exact b.prop
    have hc : Commute (φ b.val) (φ t₀.val) :=
      (show Commute b.val t₀.val from Subgroup.mem_centralizer_singleton_iff.mp hb).map φ
    have hδ : Commute δ (φ t₀.val) := Subgroup.mem_centralizer_singleton_iff.mp (mem_rationalNorm_centralizer hN)
    have ht' : (φ t₀.val).val.charpoly.Separable := by
      change (t₀.val.val.map (algebraMap F E)).charpoly.Separable
      rw [Matrix.charpoly_map]; exact ht.map
    exact Units.ext (commute_matrix_of_charpoly_separable _ _ _ ht'
      (congrArg Units.val hδ.eq) (congrArg Units.val hc.eq)).eq
  refine ⟨S,U,hS,hV.preimage (continuous_const.mul continuous_id),h1,
    by change t₀⁻¹*t₀∈V; rwa [inv_mul_cancel],L,hL,?_,?_,?_⟩
  · intro t
    change cyclicNorm σ n (δ*φ (r (f t)).val) = _
    rw [cyclicNorm_mul_base σ δ _ (hcomm _),hN,← map_pow,← map_mul]
    congr 1
    exact congrArg Subtype.val (show t₀*(r (f t))^(orderOf σ)=t.val by
      rw [(hpow (f t)).2]; change t₀*(t₀⁻¹*t.val)=t.val; group)
  · intro b hb
    obtain ⟨h,he⟩ := hroot b hb
    have h' : t₀*b^(orderOf σ)∈U := by
      change t₀⁻¹*(t₀*b^(orderOf σ)) ∈ V
      rwa [inv_mul_cancel_left]
    refine ⟨h',?_⟩
    change δ*φ (r (f ⟨t₀*b^(orderOf σ),h'⟩)).val = δ*φ b.val
    have hEq : f ⟨t₀*b^(orderOf σ),h'⟩ = ⟨b^(orderOf σ),h⟩ :=
      Subtype.ext (by change t₀⁻¹*(t₀*b^(orderOf σ)) = _; group)
    rw [hEq,he]
  · intro t
    refine ⟨r (f t),(hpow (f t)).1,?_,rfl⟩
    rw [(hpow (f t)).2]
    change t₀ * (t₀⁻¹*t.val) = t.val
    group

end Topology

end TruthMines.Core.NumberTheory.Automorphic.Global.CyclicBaseChange.WeylIntegration
