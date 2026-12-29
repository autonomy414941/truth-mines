module

public import TruthMines.Results.PeriodReconstruction.Statement
import TruthMines.Results.PeriodReconstruction.JetCube
import TruthMines.Results.PeriodReconstruction.Minimal
import TruthMines.Results.PeriodReconstruction.Assemble
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Combine the residue identity with Euler's identity and the two determinant bounds. -/

namespace TruthMines.Results.PeriodReconstruction

open MvPolynomial Matrix Finset

variable {σ K : Type*} [Field K] [Fintype σ]
variable {I : Ideal (MvPolynomial σ K)} {φ ψ : MvPolynomial σ K →ₗ[K] K}

private theorem factor (g : σ → MvPolynomial σ K) (H A : Matrix σ σ (MvPolynomial σ K)) (F : MvPolynomial σ K)
    (ha : Apolar I φ) (hg : ∀ i, g i ∈ I)
    (hh : ∀ i j q, φ (H i j * q) = ψ (g i * g j * q))
    (hA : ∀ k, ∑ j, A j k * g j = pderiv k F)
    (red : ∀ k (P : MvPolynomial σ K), ψ (pderiv k F * P) = φ (pderiv k P))
    (i k : σ) : Ideal.Quotient.mk I ((H*A) i k) = Ideal.Quotient.mk I (jac g i k) := by
  apply Ideal.Quotient.eq.mpr
  apply (ha _).mpr
  intro p
  rw [sub_mul, map_sub, sub_eq_zero]
  change φ ((H*A) i k * p) = φ (pderiv k (g i) * p)
  calc
    _ = ∑ j, ψ (g i * g j * (A j k * p)) := by
      rw [Matrix.mul_apply, Finset.sum_mul, map_sum]
      exact sum_congr rfl fun j _ => by rw [mul_assoc, hh]
    _ = ψ (pderiv k F * (g i * p)) := by
      rw [← hA k, Finset.sum_mul, map_sum]
      refine sum_congr rfl fun j _ => ?_
      exact congrArg ψ (by ac_rfl)
    _ = _ := by
      rw [red, pderiv_mul, map_add, (ha _).mp (hg i), add_zero]

private theorem conclude [DecidableEq σ] [CharZero K]
    (e : σ → ℕ) (g : σ → MvPolynomial σ K) (F : MvPolynomial σ K) {d : ℕ} (hd : 0 < d) (hF : F.IsHomogeneous d)
    (hg : ∀ i, g i ∈ I) (he : ∀ i, (g i).IsHomogeneous (e i))
    (H A : Matrix σ σ (MvPolynomial σ K)) (hu : IsUnit H.det)
    (hA : ∀ k, ∑ j, A j k * g j = pderiv k F)
    (hf : ∀ i k, Ideal.Quotient.mk I ((H*A) i k) = Ideal.Quotient.mk I (jac g i k)) :
    F ∈ I ^ 2 := by
  let f := Ideal.Quotient.mk I
  have h0 (i : σ) : f ((H *ᵥ A *ᵥ X) i) = 0 := by
    rw [mulVec_mulVec, f.map_mulVec]
    have hm : (H*A).map f = (jac g).map f := Matrix.ext hf
    rw [hm, ← f.map_mulVec, eulerRows g e he, map_mul,
      show f (g i) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (hg i), mul_zero]
  have hx (j : σ) : (A *ᵥ X) j ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (hu.map f).mul_left_cancel
    rw [mul_zero, ← cramer_image f H (A *ᵥ X) j]
    exact sum_eq_zero fun i _ => by rw [h0, mul_zero]
  have hE : (d : MvPolynomial σ K) * F = ∑ j, (A *ᵥ X) j * g j := by
    rw [← nsmul_eq_mul, ← hF.sum_X_mul_pderiv]
    simp_rw [← hA, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [mulVec, dotProduct, Finset.sum_mul]
    exact sum_congr rfl fun i _ => by ac_rfl
  apply ((I ^ 2).unit_mul_mem_iff_mem (natUnit hd)).mp
  rw [hE, sq]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (hx j) (hg j)

public theorem jacobianClass : Claim.jacobianClass := jacobian_nonzero

private theorem rigidity [CharZero K] [DecidableEq σ]
    (N d : ℕ) (F : MvPolynomial σ K) (φ ψ : MvPolynomial σ K →ₗ[K] K)
    (I : Ideal (MvPolynomial σ K)) (g : σ → MvPolynomial σ K) (e : σ → ℕ)
    (hd : 0 < d) (hr : 2 * (N + Fintype.card σ) ≤ Fintype.card σ * d)
    (hF : F.IsHomogeneous d) (h : AtDegree φ N) (h' : AtDegree ψ (N+d))
    (ha : Apolar I φ) (hi : I = Ideal.span (Set.range g))
    (he : ∀ i, 0 < e i) (hg : ∀ i, (g i).IsHomogeneous (e i))
    (hgrad : ∀ k, pderiv k F ∈ I)
    (red : ∀ k (P : MvPolynomial σ K), ψ (pderiv k F * P) = φ (pderiv k P))
    (hc : ∀ P ∈ I ^ 3, ψ P = 0) :
    2 * (N + Fintype.card σ) = Fintype.card σ * d ∧ F ∈ I ^ 2 ∧
    2 * (∑ i, e i) = Fintype.card σ * d ∧ (∃ τ : Equiv.Perm σ,
      ∀ i, d ≤ e (τ i) + e i) ∧
    (∀ D : Matrix σ σ (MvPolynomial σ K), D *ᵥ g = (fun k => pderiv k F) → D.det ≠ 0) := by
  have hm (i : σ) : g i ∈ I := by rw [hi]; exact Ideal.mem_span_range_self
  have hp (i : σ) : (X i : MvPolynomial σ K) ^ (N+1) ∈ I :=
    (ha _).mpr (h.high_left (isHomogeneous_X_pow i (N+1)) (by omega))
  have hj : (jac g).det ∉ I := by
    rw [hi] at hp ⊢
    exact jacobianClass g e N he hg hp
  have hb := jac_bound h ha g e he hg hj
  have hv (i j : σ) : g i * g j ∈ I ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul (hm i) (hm j)
  choose r hrp hw using fun i j =>
    representProduct h h' ha hc ((hg i).mul (hg j)) (hv i j)
  let H := Matrix.of r
  have hcoeff (k : σ) : ∃ b : σ → MvPolynomial σ K, ∑ j, b j * g j = pderiv k F := by
    apply Ideal.mem_span_range_iff_exists_fun.mp
    rw [← hi]
    exact hgrad k
  choose b hb' using hcoeff
  let A := Matrix.of fun j k => b k j
  have hf := factor g H A F ha hm hrp hb' red
  let f := Ideal.Quotient.mk I
  have hn : H.det ≠ 0 := by
    intro hz
    apply hj
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hma : f.mapMatrix (H*A) = f.mapMatrix (jac g) := Matrix.ext hf
    change f (jac g).det = 0
    rw [RingHom.map_det, ← hma, ← RingHom.map_det, det_mul, hz, zero_mul, map_zero]
  have hw' := weight e H hb hr hw hn
  refine ⟨hw'.1, conclude e g F hd hF hm hg H A hw'.2.1 hb' hf,
    hw'.2.2.1, hw'.2.2.2, ?_⟩
  intro D hD hz
  have hu := factor g H Dᵀ F ha hm hrp (fun k => congrFun hD k) red
  have hma : f.mapMatrix (H*Dᵀ) = f.mapMatrix (jac g) := Matrix.ext hu
  apply hj
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (jac g).det = 0
  rw [RingHom.map_det, ← hma, ← RingHom.map_det, det_mul, det_transpose, hz,
    mul_zero, map_zero]

public theorem periodSquare : Claim.periodSquare := by
  intro σ K _ _ _ N d F φ ψ I g e hd hr hF h h' ha hi he hg hgrad red hc
  classical
  have hv := rigidity N d F φ ψ I g e hd hr hF h h' ha hi he hg hgrad red hc
  exact ⟨hv.1,hv.2.1⟩

public theorem jetSquare : Claim.jetSquare := by
  intro σ K _ _ _ N d F φ ψ I g e hd hb hr hF h h' ha hi he hg hgrad red hp hj
  exact periodSquare N d F φ ψ I g e (by omega) hr hF h h' ha hi he hg hgrad red
    (jetCube F g e hd hb hF h' ha hi he hg hgrad red hp hj)

public theorem reconstruction : Claim.reconstruction := by
  intro σ K _ _ _ _ N d r F φ ψ I g e hcard hd hr hF h h' ha hi he hg hgrad red hc
  classical
  obtain ⟨hnum,hs,heq,⟨τ,ht⟩,hfull⟩ :=
    rigidity N d F φ ψ I g e (by omega) hr hF h h' ha hi he hg hgrad red hc
  obtain ⟨a,u,v,hu,hv⟩ := assemble g e I d r hcard hd he hg hi τ ht F hF hs
  rw [hi] at hu ⊢
  exact ⟨hnum, recover g e F d r hcard heq hg hfull a u v hu hv⟩

public theorem jetReconstruction : Claim.jetReconstruction := by
  intro σ K _ _ _ _ N d r F φ ψ I g e hcard hd hb hr hF h h' ha hi he hg hgrad red hp hj
  exact reconstruction N d r F φ ψ I g e hcard hd hr hF h h' ha hi he hg hgrad red
    (jetCube F g e hd hb hF h' ha hi he hg hgrad red hp hj)

end TruthMines.Results.PeriodReconstruction
