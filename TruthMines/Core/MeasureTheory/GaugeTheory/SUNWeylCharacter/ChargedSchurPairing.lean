/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter.SchurOrbital
public import TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryHaar
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWilsonCharacter.UniformExpansion
import Mathlib.MeasureTheory.Integral.Prod

/-! # Charged Schur orthogonality on the full unitary group

The determinant charge selects the constant partition shift in the
actual normalized Haar product integral. The genuine SU(N) orbital
and character orthogonality formulas give the unitary case, and the
shared coefficientwise integration principle extends polynomially to
arbitrary complex matrix entries without a distinctness hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
open BigOperators Matrix Finset _root_.MeasureTheory Classical
open scoped Matrix
open SUNWeylIntegration CompactGraph CompactHarmonic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
variable {N : ℕ}

/-- Add the same determinant exponent to every part of a partition. -/
def shiftedPartition (s : SchurPartition N) (ν : ℕ) : SchurPartition N :=
  ⟨fun i => s.val i + ν,fun _ _ h => Nat.add_le_add_right (s.property h) ν⟩

@[simp] theorem shiftedPartition_val (s : SchurPartition N) (ν : ℕ) (i : Fin N) :
    (shiftedPartition s ν).val i = s.val i+ν := rfl

theorem partitionMinimum_shifted (hN : 0<N) (s : SchurPartition N) (ν : ℕ) :
    partitionMinimum hN (shiftedPartition s ν) = partitionMinimum hN s+ν := rfl

theorem partitionIndex_shifted (hN : 0<N) (s : SchurPartition N) (ν : ℕ) :
    partitionIndex hN (shiftedPartition s ν) = partitionIndex hN s := by
  ext i
  have h := partitionMinimum_le hN s (Fin.revPerm i)
  simp [partitionIndex,normalizedPartition,partitionMinimum_shifted]
  omega

theorem sum_shiftedPartition (s : SchurPartition N) (ν : ℕ) :
    (∑ i, (shiftedPartition s ν).val i) = (∑ i,s.val i)+N*ν := by
  simp [Finset.sum_add_distrib]

theorem partitionIndex_and_degree_iff (hN : 0<N) (s t : SchurPartition N) (ν : ℕ) :
    partitionIndex hN s = partitionIndex hN t ∧
      (∑ i,t.val i) = (∑ i,s.val i)+N*ν ↔ t=shiftedPartition s ν := by
  constructor
  · rintro ⟨hidx,hdeg⟩
    have hp (i : Fin N) : t.val i+partitionMinimum hN s =
        s.val i+partitionMinimum hN t := by
      have h1 := partitionIndex_exp hN s (Fin.revPerm i)
      have h2 := partitionIndex_exp hN t (Fin.revPerm i)
      rw [hidx] at h1
      simp only [Fin.revPerm_apply,Fin.rev_rev] at h1 h2
      omega
    have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hp i)
    simp [Finset.sum_add_distrib] at hs
    have hm : N*(partitionMinimum hN s+ν)=N*partitionMinimum hN t := by
      rw [Nat.mul_add]
      omega
    have hmin : partitionMinimum hN s+ν=partitionMinimum hN t :=
      Nat.eq_of_mul_eq_mul_left hN hm
    apply Subtype.ext
    funext i
    simp only [shiftedPartition_val]
    have h := hp i
    omega
  · rintro rfl
    exact ⟨(partitionIndex_shifted hN s ν).symm,sum_shiftedPartition s ν⟩

/-- The actual compact-group convolution of two irreducible characters,
with both matrix arguments retained. -/
theorem irrepCharacter_convolution (a b : IrrepClass (SUN N)) (x y : SUN N) :
    (∫ g, irrepCharacter a (x*g)*irrepCharacter b (y*g⁻¹) ∂sunHaar N) =
      if a=b then irrepCharacter a (x*y)/(a.dimension:ℂ) else 0 := by
  classical
  let C := x*y
  let F (w : SUN N) := ∫ v, irrepCharacter a v * irrepCharacter b (w*v⁻¹) ∂sunHaar N
  have hleft : (∫ g, irrepCharacter a (x*g)*irrepCharacter b (y*g⁻¹) ∂sunHaar N) =
      F C := by
    have h := integral_mul_left_eq_self (μ:=sunHaar N)
      (fun v : SUN N => irrepCharacter a v*irrepCharacter b (C*v⁻¹)) x
    have he (g : SUN N) : irrepCharacter b (C*(x*g)⁻¹) = irrepCharacter b (y*g⁻¹) := by
      rw [show C*(x*g)⁻¹=x*(y*g⁻¹)*x⁻¹ by dsimp [C]; group]
      exact isCentral_iff_conj_apply.mp (irrepCharacter_central b) _ _
    simp_rw [he] at h
    exact h
  have hc (w : SUN N) : F (w*C*w⁻¹)=F C := by
    let f (v : SUN N) := irrepCharacter a v*irrepCharacter b ((w*C*w⁻¹)*v⁻¹)
    have h (v : SUN N) : f (w*v*w⁻¹) =
        irrepCharacter a v*irrepCharacter b (C*v⁻¹) := by
      dsimp [f]
      rw [show (w*C*w⁻¹)*(w*v*w⁻¹)⁻¹=w*(C*v⁻¹)*w⁻¹ by group]
      rw [isCentral_iff_conj_apply.mp (irrepCharacter_central a) v w,
        isCentral_iff_conj_apply.mp (irrepCharacter_central b) (C*v⁻¹) w]
    calc F (w*C*w⁻¹) = ∫ v, f (v*w⁻¹) ∂sunHaar N := by
          exact (integral_mul_right_eq_self (μ:=sunHaar N) f w⁻¹).symm
      _ = ∫ v, f (w*v*w⁻¹) ∂sunHaar N := by
          exact (integral_mul_left_eq_self (μ:=sunHaar N) (fun v : SUN N => f (v*w⁻¹)) w).symm
      _ = F C := by simp_rw [h]; rfl
  let G (w v : SUN N) := irrepCharacter a v*irrepCharacter b ((w*C*w⁻¹)*v⁻¹)
  have hG : Continuous (Function.uncurry G) := by
    exact ((irrepCharacter a).continuous.comp continuous_snd).mul
      ((irrepCharacter b).continuous.comp
        (((continuous_fst.mul continuous_const).mul continuous_fst.inv).mul continuous_snd.inv))
  have hi (v : SUN N) : (∫ w, G w v ∂sunHaar N) =
      irrepCharacter a v * (irrepCharacter b (v⁻¹)*irrepCharacter b C/(b.dimension:ℂ)) := by
    have he (w : SUN N) :
        irrepCharacter b ((w*C*w⁻¹)*v⁻¹) = irrepCharacter b (v⁻¹*w*C*w⁻¹) := by
      rw [show v⁻¹*w*C*w⁻¹=v⁻¹*((w*C*w⁻¹)*v⁻¹)*(v⁻¹)⁻¹ by group]
      symm
      exact isCentral_iff_conj_apply.mp (irrepCharacter_central b) _ _
    change (∫ w, irrepCharacter a v*irrepCharacter b ((w*C*w⁻¹)*v⁻¹) ∂sunHaar N) = _
    simp_rw [he]
    rw [integral_const_mul,irrepCharacter_orbital_product]
  have hfinal : F C = (irrepCharacter b C/(b.dimension:ℂ)) *
      characterPair (irrepCharacter a) (irrepCharacter b) := by
    calc F C = ∫ w, F (w*C*w⁻¹) ∂sunHaar N := by simp_rw [hc]; simp
      _ = ∫ v, ∫ w, G w v ∂sunHaar N ∂sunHaar N :=
        integral_integral_swap_of_hasCompactSupport hG (HasCompactSupport.of_compactSpace _)
      _ = _ := by
        simp_rw [hi,SUNWilsonCharacter.irrepCharacter_inv]
        rw [characterPair_apply,← integral_const_mul]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun v => by ring
  rw [hleft,hfinal,irrepCharacter_pair]
  split_ifs with h
  · subst b
    simp [C]
  · simp

/-- A positive integral determinant charge forces exactly the corresponding
constant shift of the second Schur partition on genuine unitary inputs. -/
theorem charged_matrixSchur_unitary [NeZero N] (ν : ℕ) (s t : SchurPartition N)
    {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin N) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    (∫ U : UN N, U.val.det^ν * matrixSchur s (A*U.val) *
      matrixSchur t (B*U.valᴴ) ∂unHaar N) =
      if t=shiftedPartition s ν then
        B.det^ν * matrixSchur s (A*B) /
          ((irrepOfIndex (NeZero.pos N) (partitionIndex (NeZero.pos N) s)).dimension:ℂ)
      else 0 := by
  let hN := NeZero.pos N
  obtain ⟨a,X,ha,rfl⟩ := SUNSchurWeingarten.scalar_times_sun hN hA
  obtain ⟨b,Y,hb,rfl⟩ := SUNSchurWeingarten.scalar_times_sun hN hB
  let dS : ℕ := ∑ i,s.val i
  let dT : ℕ := ∑ i,t.val i
  let ρ := irrepOfIndex hN (partitionIndex hN s)
  let σ := irrepOfIndex hN (partitionIndex hN t)
  let K := a^dS*b^dT
  let P (z : UN 1) := un1Entry z^(N*ν+dS)*(star (un1Entry z))^dT
  let F (U : UN N) := U.val.det^ν*matrixSchur s ((a • X.val)*U.val)*
    matrixSchur t ((b • Y.val)*U.valᴴ)
  let Q := if ρ=σ then irrepCharacter ρ (X*Y)/(ρ.dimension:ℂ) else 0
  have cf : Continuous F := by
    exact ((continuous_subtype_val.matrix_det.pow ν).mul
      ((continuous_matrixSchur s).comp (continuous_const.mul continuous_subtype_val))).mul
      ((continuous_matrixSchur t).comp (continuous_const.mul continuous_subtype_val.star))
  have hF (z : UN 1) (g : SUN N) : F (unPhaseProductHom N (z,g)) =
      (K*P z)*(irrepCharacter ρ (X*g)*irrepCharacter σ (Y*g⁻¹)) := by
    have h1 : (a • X.val)*(unPhaseProductHom N (z,g)).val =
        (a*un1Entry z) • (X*g).val := by
      change (a • X.val)*(un1Entry z • g.val) = (a*un1Entry z) • (X.val*g.val)
      rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have h2 : (b • Y.val)*(unPhaseProductHom N (z,g)).valᴴ =
        (b*star (un1Entry z)) • (Y*g⁻¹).val := by
      change (b • Y.val)*(un1Entry z • g.val)ᴴ =
        (b*star (un1Entry z)) • (Y.val*g.valᴴ)
      rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    dsimp only [F,K,P,ρ,σ,dS,dT]
    rw [unPhaseProduct_det,h1,h2,matrixSchur_smul_sun hN,matrixSchur_smul_sun hN,
      matrixSchur_sun_character hN,matrixSchur_sun_character hN,
      pow_add,pow_mul,mul_pow,mul_pow]
    ring
  have hI : (∫ U, F U ∂unHaar N) = K*Q*(if N*ν+dS=dT then 1 else 0) := by
    rw [integral_unPhaseProduct F cf]
    simp_rw [hF,integral_const_mul,irrepCharacter_convolution]
    change (∫ z, (K*P z)*Q ∂unHaar 1) = _
    have he (z : UN 1) : (K*P z)*Q = (K*Q)*P z := by ring
    simp_rw [he,integral_const_mul]
    rw [integral_un1Entry_mixed]
  change (∫ U, F U ∂unHaar N) = _
  rw [hI]
  by_cases he : t=shiftedPartition s ν
  · subst t
    have hdeg : N*ν+dS=dT := by
      change N*ν+(∑ i,s.val i) = ∑ i, (shiftedPartition s ν).val i
      rw [sum_shiftedPartition]
      omega
    have hidx : ρ=σ := by dsimp [ρ,σ]; rw [partitionIndex_shifted]
    have hdet : (b • Y.val).det=b^N := by
      rw [Matrix.det_smul,Fintype.card_fin,(Matrix.mem_specialUnitaryGroup_iff.mp Y.prop).2,mul_one]
    have hprod : (a • X.val)*(b • Y.val)=(a*b) • (X*Y).val := by
      change (a • X.val)*(b • Y.val)=(a*b) • (X.val*Y.val)
      rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [ite_eq_left rfl,ite_eq_left hdeg,mul_one]
    dsimp [K,Q]
    rw [ite_eq_left hidx,hdet,hprod,matrixSchur_smul_sun hN,matrixSchur_sun_character hN,
      ← hdeg,mul_pow,pow_add,pow_mul]
    ring
  · rw [ite_eq_right he]
    by_cases hd : N*ν+dS=dT
    · have hi : ρ≠σ := by
        intro hh
        have hidx := (weylIrrepEquiv hN).injective hh
        have hd' : (∑ i,t.val i)=(∑ i,s.val i)+N*ν := by dsimp [dT,dS] at hd; omega
        exact he ((partitionIndex_and_degree_iff hN s t ν).mp ⟨hidx,hd'⟩)
      simp [Q,hi]
    · simp [hd]

private def unEntryFunction (i j : Fin N) : C(UN N,ℂ) :=
  ⟨fun g => g.val i j,(continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)⟩

/-- Exact charged mixed Schur integral for arbitrary complex matrix
inputs, including singular and nondiagonalizable matrices. -/
theorem charged_matrixSchur [NeZero N] (ν : ℕ) (s t : SchurPartition N)
    (a b : Matrix (Fin N) (Fin N) ℂ) :
    (∫ U : UN N, U.val.det^ν * matrixSchur s (a*U.val) *
      matrixSchur t (b*U.valᴴ) ∂unHaar N) =
      if t=shiftedPartition s ν then
        b.det^ν * matrixSchur s (a*b) /
          ((irrepOfIndex (NeZero.pos N) (partitionIndex (NeZero.pos N) s)).dimension:ℂ)
      else 0 := by
  classical
  let hN := NeZero.pos N
  let I := Sum (Fin N × Fin N) (Fin N × Fin N)
  let D := (irrepOfIndex hN (partitionIndex hN s)).dimension
  let R := C(UN N,ℂ)
  let P := MvPolynomial I R
  let A : Matrix (Fin N) (Fin N) P := Matrix.of fun i j => MvPolynomial.X (Sum.inl (i,j))
  let B : Matrix (Fin N) (Fin N) P := Matrix.of fun i j => MvPolynomial.X (Sum.inr (i,j))
  let U : Matrix (Fin N) (Fin N) P := Matrix.of fun i j => MvPolynomial.C (unEntryFunction i j)
  let Uad : Matrix (Fin N) (Fin N) P := Matrix.of fun i j => MvPolynomial.C (star (unEntryFunction j i))
  let p := U.det^ν * matrixSchur s (A*U) * matrixSchur t (B*Uad)
  let q : MvPolynomial I ℂ := ∑ m ∈ p.support,
    MvPolynomial.monomial m (∫ g, p.coeff m g ∂unHaar N)
  let A' : Matrix (Fin N) (Fin N) (MvPolynomial I ℂ) :=
    Matrix.of fun i j => MvPolynomial.X (Sum.inl (i,j))
  let B' : Matrix (Fin N) (Fin N) (MvPolynomial I ℂ) :=
    Matrix.of fun i j => MvPolynomial.X (Sum.inr (i,j))
  let qR : MvPolynomial I ℂ := if t=shiftedPartition s ν then
    B'.det^ν * matrixSchur s (A'*B') * MvPolynomial.C ((D:ℂ)⁻¹) else 0
  have he (z : I → ℂ) (g : UN N) :
      MvPolynomial.eval₂ (ContinuousMap.evalAlgHom ℂ ℂ g).toRingHom z p =
        g.val.det^ν * matrixSchur s (Matrix.of (fun i j => z (Sum.inl (i,j)))*g.val) *
          matrixSchur t (Matrix.of (fun i j => z (Sum.inr (i,j)))*g.valᴴ) := by
    let E := MvPolynomial.eval₂Hom (ContinuousMap.evalAlgHom ℂ ℂ g).toRingHom z
    change E (U.det^ν * matrixSchur s (A*U) * matrixSchur t (B*Uad)) = _
    rw [map_mul,map_mul,map_pow,RingHom.map_det,matrixSchur_map,matrixSchur_map,
      Matrix.map_mul,Matrix.map_mul]
    have hA : A.map E = Matrix.of (fun i j => z (Sum.inl (i,j))) := by
      ext i j
      simp [A,E]
    have hB : B.map E = Matrix.of (fun i j => z (Sum.inr (i,j))) := by
      ext i j
      simp [B,E]
    have hU : U.map E = g.val := by
      ext i j
      simp [U,E,unEntryFunction]
    have hUa : Uad.map E = g.valᴴ := by
      ext i j
      simp only [Uad,E,Matrix.map_apply,Matrix.of_apply,MvPolynomial.eval₂Hom_C,
        Matrix.conjTranspose_apply]
      change (star (unEntryFunction j i)) g = star (g.val j i)
      rw [ContinuousMap.star_apply]
      rfl
    rw [hA,hB,hU,hUa,show E.mapMatrix U=g.val from hU]
  have hq (z : I → ℂ) : MvPolynomial.eval z q =
      ∫ g : UN N, g.val.det^ν * matrixSchur s (Matrix.of (fun i j => z (Sum.inl (i,j)))*g.val) *
        matrixSchur t (Matrix.of (fun i j => z (Sum.inr (i,j)))*g.valᴴ) ∂unHaar N := by
    rw [integral_polynomial_eval (unHaar N)]
    simp_rw [he]
  have hqR (z : I → ℂ) : MvPolynomial.eval z qR =
      if t=shiftedPartition s ν then
        (Matrix.of (fun i j => z (Sum.inr (i,j)))).det^ν *
          matrixSchur s (Matrix.of (fun i j => z (Sum.inl (i,j)))*Matrix.of (fun i j => z (Sum.inr (i,j)))) /
          (D:ℂ) else 0 := by
    dsimp only [qR]
    split_ifs with ht
    · simp only [map_mul,map_pow,RingHom.map_det,matrixSchur_map,Matrix.map_mul,
        MvPolynomial.eval_C,div_eq_mul_inv]
      have hm (f : Fin N × Fin N → I) :
          (Matrix.of (fun i j => MvPolynomial.X (f (i,j))) : Matrix (Fin N) (Fin N) (MvPolynomial I ℂ)).map
            (MvPolynomial.eval z) = Matrix.of (fun i j => z (f (i,j))) := by
        ext i j
        simp
      change (B'.map (MvPolynomial.eval z)).det^ν*matrixSchur s
        (A'.map (MvPolynomial.eval z)*B'.map (MvPolynomial.eval z))*(D:ℂ)⁻¹ = _
      rw [show A'.map (MvPolynomial.eval z)=_ from hm Sum.inl,
        show B'.map (MvPolynomial.eval z)=_ from hm Sum.inr]
    · simp
  have hpol : q=qR := by
    apply polynomial_funext_unitary_pair
    intro X Y
    rw [hq,hqR]
    exact charged_matrixSchur_unitary ν s t X.prop Y.prop
  have hf := congrArg (MvPolynomial.eval (Sum.elim (fun ij => a ij.1 ij.2)
    (fun ij => b ij.1 ij.2))) hpol
  rw [hq,hqR] at hf
  exact hf

/-- Exact charged mixed Schur integral for arbitrary complex diagonal inputs. -/
theorem charged_matrixSchur_diagonal [NeZero N] (ν : ℕ) (s t : SchurPartition N)
    (x y : Fin N → ℂ) :
    (∫ U : UN N, U.val.det^ν * matrixSchur s (diagonal x*U.val) *
      matrixSchur t (diagonal y*U.valᴴ) ∂unHaar N) =
      if t=shiftedPartition s ν then
        (diagonal y).det^ν * matrixSchur s (diagonal x*diagonal y) /
          ((irrepOfIndex (NeZero.pos N) (partitionIndex (NeZero.pos N) s)).dimension:ℂ)
      else 0 :=
  charged_matrixSchur ν s t (diagonal x) (diagonal y)

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylCharacter
