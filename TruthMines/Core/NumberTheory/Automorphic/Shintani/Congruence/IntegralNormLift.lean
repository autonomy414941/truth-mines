/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence.Norm
public import Mathlib.RingTheory.Filtration
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Compactness.Compact

/-!
Exact integral cyclic norm lifting

The compatible inverse and norm equations are obtained from compact
power-basis coefficients and separated integral congruence quotients.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open Matrix Set Function Topology
open scoped Classical
open TruthMines.Core.NumberTheory.Automorphic.Shintani
open TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence
variable {R : Type*} [CommRing R] (n : ℕ)

/-- Ordered product of actual coefficient conjugates, defined before
having proved that the approximate matrices are units. -/
def matrixNormProduct (σ : R ≃+* R) :
    ℕ → Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R
  | 0, _ => 1
  | k+1, M => matrixNormProduct σ k M * M.map (σ^k)

theorem matrixNormProduct_units {A : Type*} [CommRing A] [Algebra A R]
    (σ : R ≃ₐ[A] R) (d : ℕ) (B : GeneralLinearGroup (Fin n) R) :
    (twistedNorm (glCoefficients n σ) d B).val =
      matrixNormProduct n σ.toRingEquiv d B.val := by
  induction d with
  | zero => rfl
  | succ k ih =>
    simp only [twistedNorm,matrixNormProduct,Units.val_mul,ih]
    congr 1
    ext i j
    simp [glCoefficients_pow_entry, RingAut.coe_pow, AlgEquiv.coe_pow]

section Topology
variable [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_coeffEval (M : Matrix (Fin n) (Fin n) R) :
    Continuous (coeffEval n M) := by
  unfold coeffEval
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

theorem continuous_matrixNormProduct (σ : R ≃+* R) (hσ : Continuous σ) (d : ℕ) :
    Continuous (matrixNormProduct n σ d) := by
  have hp (k : ℕ) : Continuous (σ^k : R ≃+* R) := by
    induction k with
    | zero => exact continuous_id
    | succ k ih =>
      rw [pow_succ']
      change Continuous (fun x : R => σ ((σ^k) x))
      exact hσ.comp ih
  induction d with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [matrixNormProduct]
    exact ih.mul (continuous_id.matrix_map (hp k))

variable [CompactSpace R]

/-- Exact polynomial norm lift from all finite depths. Compactness of
the coefficient vectors and closed separating congruence constraints
guarantee simultaneously compatible inverse and norm identities. -/
theorem exists_exact_coeffNorm {A : Type*} [CommRing A] [Algebra A R]
    (σ : R ≃ₐ[A] R) (hσ : Continuous σ) (d : ℕ)
    (M : GeneralLinearGroup (Fin n) R)
    (I : ℕ → Ideal R) (hI : ∀ k, I (k+1) ≤ I k)
    (hclose : ∀ k, IsClosed (I k : Set R))
    (hsep : ∀ x : R, (∀ k, x ∈ I k) → x=0)
    (hApprox : ∀ k, ∃ c b : Fin n → R,
      (∀ i j, (coeffEval n M.val c * coeffEval n M.val b - 1) i j ∈ I k) ∧
      (∀ i j, (coeffEval n M.val b * coeffEval n M.val c - 1) i j ∈ I k) ∧
      (∀ i j, (matrixNormProduct n σ.toRingEquiv d (coeffEval n M.val c) - M.val) i j ∈ I k)) :
    ∃ B : GeneralLinearGroup (Fin n) R, twistedNorm (glCoefficients n σ) d B = M ∧
      (∃ c : Fin n → R, B.val = coeffEval n M.val c) ∧
      (∃ b : Fin n → R, B.inv = coeffEval n M.val b) := by
  let C := (Fin n → R) × (Fin n → R)
  let u (p : C) := coeffEval n M.val p.1
  let v (p : C) := coeffEval n M.val p.2
  let t (k : ℕ) : Set C :=
    {p | (∀ i j, (u p*v p-1) i j ∈ I k) ∧
      (∀ i j, (v p*u p-1) i j ∈ I k) ∧
      (∀ i j, (matrixNormProduct n σ.toRingEquiv d (u p)-M.val) i j ∈ I k)}
  have ht (k : ℕ) : (t k).Nonempty := by
    obtain ⟨c,b,h₁,h₂,h₃⟩ := hApprox k
    exact ⟨(c,b),h₁,h₂,h₃⟩
  have hdec (k : ℕ) : t (k+1) ⊆ t k := by
    rintro p ⟨h₁,h₂,h₃⟩
    exact ⟨fun i j => hI k (h₁ i j),fun i j => hI k (h₂ i j),fun i j => hI k (h₃ i j)⟩
  have hu : Continuous u := (continuous_coeffEval n M.val).comp continuous_fst
  have hv : Continuous v := (continuous_coeffEval n M.val).comp continuous_snd
  have hclosed (k : ℕ) : IsClosed (t k) := by
    change IsClosed {p : C | (∀ i j, (u p*v p-1) i j ∈ I k) ∧
      (∀ i j, (v p*u p-1) i j ∈ I k) ∧
      (∀ i j, (matrixNormProduct n σ.toRingEquiv d (u p)-M.val) i j ∈ I k)}
    have hm (f : C → Matrix (Fin n) (Fin n) R) (hf : Continuous f) :
        IsClosed {p | ∀ i j, f p i j ∈ I k} := by
      have he : {p | ∀ i j, f p i j ∈ I k} =
          ⋂ i : Fin n, ⋂ j : Fin n, (fun p => f p i j) ⁻¹' (I k : Set R) := by
        ext p; simp
      rw [he]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        (hclose k).preimage (hf.matrix_elem i j)
    exact (hm _ ((hu.mul hv).sub continuous_const)).inter
      ((hm _ ((hv.mul hu).sub continuous_const)).inter
      (hm _ (((continuous_matrixNormProduct n σ.toRingEquiv hσ d).comp hu).sub continuous_const)))
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    hdec ht (hclosed 0).isCompact hclosed
  have h₁ : u x*v x=1 := by
    apply sub_eq_zero.mp
    ext i j
    exact hsep _ fun k => (Set.mem_iInter.mp hx k).1 i j
  have h₂ : v x*u x=1 := by
    apply sub_eq_zero.mp
    ext i j
    exact hsep _ fun k => (Set.mem_iInter.mp hx k).2.1 i j
  have h₃ : matrixNormProduct n σ.toRingEquiv d (u x)=M.val := by
    apply sub_eq_zero.mp
    ext i j
    exact hsep _ fun k => (Set.mem_iInter.mp hx k).2.2 i j
  let B : GeneralLinearGroup (Fin n) R := ⟨u x,v x,h₁,h₂⟩
  refine ⟨B,Units.ext ?_, ⟨x.1,rfl⟩, ⟨x.2,rfl⟩⟩
  rw [matrixNormProduct_units]
  exact h₃

end Topology




section Maps
variable {S : Type*} [CommRing S]

theorem map_matrixNormProduct (q : R →+* S) (σ : R ≃+* R) (τ : S ≃+* S)
    (hq : ∀ x, q (σ x) = τ (q x)) (d : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    (matrixNormProduct n σ d M).map q = matrixNormProduct n τ d (M.map q) := by
  have hp (k : ℕ) (x : R) : q ((σ^k) x) = (τ^k) (q x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ',pow_succ',RingAut.mul_apply,RingAut.mul_apply,hq,ih]
  induction d with
  | zero => simp [matrixNormProduct]
  | succ d ih =>
    rw [matrixNormProduct,matrixNormProduct,← RingHom.mapMatrix_apply, map_mul,
      RingHom.mapMatrix_apply, ih]
    congr 1
    ext i j
    exact hp d (M i j)

end Maps

section ClosedIdeals
variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [CompactSpace R]
    [IsPrincipalIdealRing R]

theorem isClosed_principal_ideal (I : Ideal R) : IsClosed (I : Set R) := by
  let r := Submodule.IsPrincipal.generator I
  have hI : I = Ideal.span {r} := (Ideal.span_singleton_generator I).symm
  have he : (I : Set R) = range (fun z : R => r*z) := by
    ext x
    rw [hI,Set.mem_range]
    change x ∈ Ideal.span {r} ↔ _
    rw [Ideal.mem_span_singleton]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,ha.symm⟩,fun ⟨a,ha⟩ => ⟨a,ha.symm⟩⟩
  rw [he]
  exact (isCompact_range (continuous_const.mul continuous_id)).isClosed

end ClosedIdeals

section Actual
open IsLocalRing NumberField MulAction
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [IsGalois K L] {v : FinPlace K} {w : FinPlace L}

/-- Actual unramified integral norm, realized by a polynomial matrix
unit with integral polynomial inverse. -/
theorem actualIntegralNormRoot (hw : (Place.fin w).comap (algebraMap K L) = Place.fin v)
    (he : w.relE (algebraMap K L) = 1)
    {g : Gal(L/K)} (hg : IsArithFrobAt (𝓞 K) g w.asIdeal)
    (A : GeneralLinearGroup (Fin n) (integers v.place.Completion)) :
    letI := Place.mapAlgebra (algebraMap K L) hw
    let V := integers v.place.Completion
    let W := integers w.place.Completion
    let D := stabilizer Gal(L/K) (Place.fin w)
    let g₀ : D := ⟨g,FinPlace.mem_stabilizer_of_isArithFrobAt hg⟩
    let σ := actualIntegerFrobHom hw g₀
    let Y := GeneralLinearGroup.map (algebraMap V W) A
    ∃ B : GeneralLinearGroup (Fin n) W,
      twistedNorm (glCoefficients n σ) (w.relF (algebraMap K L)) B = Y ∧
      (∃ c : Fin n → W, B.val = coeffEval n Y.val c) ∧
      (∃ b : Fin n → W, B.inv = coeffEval n Y.val b) := by
  let := Place.mapAlgebra (algebraMap K L) hw
  let : FiniteDimensional v.place.Completion w.place.Completion := Place.mapAlgebra_finite _ hw
  intro V W D g₀ σ Y
  have hσ : Continuous σ := by
    change Continuous (actualIntegerFrobRingEquiv g₀)
    exact (Local.mapInt_isometry _ (Place.map_isometry (g₀.val : L →+* L)
      (Place.stabilizer_comap g₀))).continuous
  let I (k : ℕ) : Ideal W := maximalIdeal W^(k+1)
  refine exists_exact_coeffNorm n σ hσ _ Y I
    (fun k => Ideal.pow_le_pow_right (Nat.le_succ _))
    (fun k => isClosed_principal_ideal (I k)) ?_ ?_
  · intro x hx
    have hmem : x ∈ ⨅ k : ℕ, maximalIdeal W^k := by
      rw [Ideal.mem_iInf]
      intro k
      cases k with
      | zero => simp
      | succ k => exact hx k
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal W).ne_top] at hmem
    exact hmem
  · intro k
    let J := (maximalIdeal V^(k+1)).map (algebraMap V W)
    let S := V ⧸ maximalIdeal V^(k+1)
    let T := W ⧸ J
    let qV : V →+* S := Ideal.Quotient.mk _
    let qW : W →+* T := Ideal.Quotient.mk _
    let A' := GeneralLinearGroup.map qV A
    let τ := quotientFrob (maximalIdeal V^(k+1)) σ
    have hJ : J = I k := map_maximalIdeal_pow_of_full_residue_degree
      (actual_unramified_full_residue_degree hw he) (k+1)
    have hJtop : J ≠ ⊤ := by
      rw [hJ]
      exact ne_top_of_le_ne_top (maximalIdeal.isMaximal W).ne_top
        (Ideal.pow_le_self (Nat.succ_ne_zero _))
    let : Nontrivial T := Ideal.Quotient.nontrivial_iff.mpr hJtop
    obtain ⟨_,_,_,_,_,hN⟩ := actualCongruenceArithmeticNormInputs hw he hg (k+1) (Nat.succ_pos _)
    obtain ⟨B,hB,⟨c,hc⟩,⟨b,hb⟩⟩ := normRoot_with_coefficients n τ _ hN A'
    have hY : Y.val.map qW = A'.val.map (algebraMap S T) := by
      ext i j
      rfl
    have hex (z : Fin n → T) : ∃ r : Fin n → W, ∀ i, qW (r i) = z i := by
      have h (i : Fin n) := Ideal.Quotient.mk_surjective (z i)
      choose r hr using h
      exact ⟨r,hr⟩
    obtain ⟨c₀,hc₀⟩ := hex c
    obtain ⟨b₀,hb₀⟩ := hex b
    have hc' : (coeffEval n Y.val c₀).map qW = B.val := by
      rw [map_coeffEval,hY,hc]
      congr 1
      exact funext hc₀
    have hb' : (coeffEval n Y.val b₀).map qW = B.inv := by
      rw [map_coeffEval,hY,hb]
      congr 1
      exact funext hb₀
    have hm₁ : (coeffEval n Y.val c₀*coeffEval n Y.val b₀-1).map qW = 0 := by
      change qW.mapMatrix _ = _
      rw [map_sub,map_mul,map_one,RingHom.mapMatrix_apply,hc',RingHom.mapMatrix_apply,hb']
      simp
    have hm₂ : (coeffEval n Y.val b₀*coeffEval n Y.val c₀-1).map qW = 0 := by
      change qW.mapMatrix _ = _
      rw [map_sub,map_mul,map_one,RingHom.mapMatrix_apply,hb',RingHom.mapMatrix_apply,hc']
      simp
    have hq (x : W) : qW (σ x) = τ (qW x) := (quotientFrob_mk _ σ x).symm
    have hm₃ : (matrixNormProduct n σ.toRingEquiv (w.relF (algebraMap K L))
      (coeffEval n Y.val c₀)-Y.val).map qW = 0 := by
      change qW.mapMatrix _ = _
      rw [map_sub,RingHom.mapMatrix_apply,map_matrixNormProduct n qW σ.toRingEquiv τ.toRingEquiv hq,
        hc',←matrixNormProduct_units n τ,hB,RingHom.mapMatrix_apply,hY]
      exact sub_self _
    refine ⟨c₀,b₀,?_,?_,?_⟩
    all_goals intro i j; rw [←hJ]; apply Ideal.Quotient.eq_zero_iff_mem.mp
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) T => M i j) hm₁
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) T => M i j) hm₂
    · exact congrArg (fun M : Matrix (Fin n) (Fin n) T => M i j) hm₃

end Actual

end TruthMines.Core.NumberTheory.Automorphic.Shintani.Congruence
