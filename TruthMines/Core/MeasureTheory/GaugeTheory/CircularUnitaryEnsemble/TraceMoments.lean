/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.LinearAlgebra.Matrix.TensorPower
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.WeingartenFunction
public import TruthMines.Core.MeasureTheory.GaugeTheory.UnitaryHaar
public import TruthMines.Core.LinearAlgebra.UnitarySpectrum
public import Mathlib.GroupTheory.Perm.Centralizer
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Diaconis–Shahshahani stable-range unitary trace moments

Use the actual balanced defining tensor representation, existing
Schur–Weyl permutation synthesis and ordinary inverse Gram in the
stable range. The Haar trace of the left-right permutation action
reduces to the trace of its genuine conjugating action on the
permutation basis. Cycle decomposition yields every mixed power trace
of the actual U(N) Haar spectrum.

See Diaconis–Shahshahani, *On the eigenvalues of random matrices*, J. Appl.
Probab. 31A (1994), Theorems 1–2; Diaconis–Evans, *Linear functionals of
eigenvalues of random matrices*, Trans. AMS 353 (2001), Theorem 2.1(a).
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Matrix BigOperators Kronecker
open Matrix Finset MeasureTheory
open TruthMines.Core
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.NumberTheory.Transcendence.TPower
open TruthMines.Core.LinearAlgebra.TensorPower
namespace TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble

open SUNSchurWeingarten
variable {N r : ℕ}

def twistedTrace (A : FundamentalMat N) (σ : Equiv.Perm (Fin r)) : ℂ :=
  (tmat (Fin r) A * placeMatrix σ).trace

def leftRight (σ τ : Equiv.Perm (Fin r)) : Matrix (PairIndex N r) (PairIndex N r) ℂ :=
  placeMatrix σ ⊗ₖ placeMatrix τ

def relabel (σ τ : Equiv.Perm (Fin r)) : Equiv.Perm (Equiv.Perm (Fin r)) :=
  (Equiv.mulLeft σ).trans (Equiv.mulRight τ⁻¹)

def relabelMatrix (σ τ : Equiv.Perm (Fin r)) :
    Matrix (Equiv.Perm (Fin r)) (Equiv.Perm (Fin r)) ℂ :=
  Equiv.Perm.permMatrix ℂ ((relabel σ τ)⁻¹)

theorem relabelMatrix_apply (σ τ γ δ : Equiv.Perm (Fin r)) :
    relabelMatrix σ τ γ δ = if γ = σ*δ*τ⁻¹ then 1 else 0 := by
  have he : (relabel σ τ).symm γ = δ ↔ γ = σ*δ*τ⁻¹ := by
    change (relabel σ τ).symm γ = δ ↔ γ = (relabel σ τ) δ
    exact Equiv.symm_apply_eq (relabel σ τ)
  simp [relabelMatrix,PEquiv.toMatrix_apply,he]

theorem leftRight_synthesis (σ τ : Equiv.Perm (Fin r)) :
    leftRight (N:=N) σ τ * synthesis N r = synthesis N r * relabelMatrix σ τ := by
  ext p γ
  have hr : (synthesis N r * relabelMatrix σ τ) p γ = synthesis N r p (σ*γ*τ⁻¹) := by
    simp [Matrix.mul_apply,relabelMatrix_apply]
  rw [hr]
  rcases p with ⟨i,j⟩
  have hL :
      (leftRight (N:=N) σ τ * synthesis N r) (i,j) γ =
        placeMatrix (N:=N) γ ((placePerm σ).symm i) ((placePerm τ).symm j) := by
    simp only [leftRight,Matrix.mul_apply,Matrix.kronecker_apply,Fintype.sum_prod_type,synthesis,
      Matrix.of_apply,placeMatrix_apply σ,placeMatrix_apply τ]
    have hi (a : MultiIndex N r) : i = placePerm σ a ↔ a = (placePerm σ).symm i := by
      constructor
      · intro h; simp [h]
      · intro h; simp [h]
    have hj (b : MultiIndex N r) : j = placePerm τ b ↔ b = (placePerm τ).symm j := by
      constructor
      · intro h; simp [h]
      · intro h; simp [h]
    simp_rw [hi,hj,ite_mul,one_mul,zero_mul]
    simp
  rw [hL]
  change placeMatrix γ ((placePerm σ).symm i) ((placePerm τ).symm j) =
    placeMatrix (σ*γ*τ⁻¹) i j
  rw [map_mul,map_mul,placeMatrix_mul_right,placeMatrix_mul_left]
  rfl

theorem placeMatrix_real (σ : Equiv.Perm (Fin r)) :
    (placeMatrix (N:=N) σ).map star = placeMatrix σ := by
  ext i j
  simp only [Matrix.map_apply,placeMatrix_apply]
  split_ifs <;> simp

theorem trace_balanced_leftRight (g : SUN N) (σ τ : Equiv.Perm (Fin r)) :
    ((balancedRep N r g).val * leftRight σ τ).trace =
      twistedTrace g.val σ * star (twistedTrace g.val τ) := by
  have hR : (balancedRep N r g).val =
      tmat (Fin r) g.val ⊗ₖ (tmat (Fin r) g.val).map star := by
    ext i j
    rw [balancedRep_entry]
    rfl
  rw [hR,leftRight,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,twistedTrace,twistedTrace]
  congr 1
  calc
    _ = ((tmat (Fin r) g.val).map star * (placeMatrix (N:=N) τ).map star).trace := by rw [placeMatrix_real]
    _ = _ := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.map_apply,star_sum,star_mul]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_comm _ _

theorem haar_entry_projection (hN : 0<N) (p q : PairIndex N r) :
    (∫ g : SUN N, (balancedRep N r g).val p q ∂sunHaar N) = weingartenProjection N r p q := by
  simp_rw [balancedRep_entry]
  change (∫ g : SUN N, (∏ t, g.val (p.1 t) (q.1 t)) *
      star (∏ t, g.val (p.2 t) (q.2 t)) ∂sunHaar N) = _
  rw [balanced_haar_weingarten hN]
  simp only [weingartenProjection, Matrix.mul_apply, Matrix.conjTranspose_apply, synthesis,
    Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [placeMatrix_apply]
  apply Finset.sum_congr rfl
  intro σ hσ
  apply Finset.sum_congr rfl
  intro τ hτ
  split_ifs <;> simp

theorem haar_trace_projection (hN : 0<N) (L : Matrix (PairIndex N r) (PairIndex N r) ℂ) :
    (∫ g : SUN N, ((balancedRep N r g).val * L).trace ∂sunHaar N) =
      (weingartenProjection N r * L).trace := by
  have hc (p q : PairIndex N r) : Continuous (fun g : SUN N => (balancedRep N r g).val p q) := by
    simp_rw [balancedRep_entry]
    have ht : Continuous (fun g : SUN N => tmat (Fin r) g.val) := continuous_tensorPower.comp continuous_subtype_val
    exact ((continuous_apply q.1).comp ((continuous_apply p.1).comp ht)).mul
      ((continuous_apply q.2).comp ((continuous_apply p.2).comp ht)).star
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [integral_finsetSum]
    · simp_rw [integral_mul_const,haar_entry_projection hN]
    · intro q hq
      exact ((hc p q).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro p hp
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    apply continuous_finsetSum
    intro q hq
    exact (hc p q).mul continuous_const

theorem gramRangeProjection_eq_one {N r : ℕ} (hr : r≤N) :
    gramRangeProjection N r = 1 := by
  unfold gramRangeProjection
  rw [weingartenMatrix_eq_inverse hr,Matrix.nonsing_inv_mul _ (gram_unit_det_of_le hr)]

theorem projection_trace_relabel_all (N r : ℕ) (σ τ : Equiv.Perm (Fin r)) :
    (weingartenProjection N r * leftRight σ τ).trace =
      (gramRangeProjection N r * relabelMatrix σ τ).trace := by
  rw [Matrix.trace_mul_comm,weingartenProjection,← Matrix.mul_assoc,← Matrix.mul_assoc,
    leftRight_synthesis,Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.mul_assoc]
  change (gram N r * relabelMatrix σ τ * weingartenMatrix N r).trace = _
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc]
  rfl

theorem twisted_moment_SU_all {N r : ℕ} (hN : 0<N) (σ τ : Equiv.Perm (Fin r)) :
    (∫ g : SUN N, twistedTrace g.val σ * star (twistedTrace g.val τ) ∂sunHaar N) =
      (gramRangeProjection N r * relabelMatrix σ τ).trace := by
  simp_rw [← trace_balanced_leftRight]
  rw [haar_trace_projection hN,projection_trace_relabel_all]

theorem projection_trace_relabel (hr : r≤N) (σ τ : Equiv.Perm (Fin r)) :
    (weingartenProjection N r * leftRight σ τ).trace = (relabelMatrix σ τ).trace := by
  rw [projection_trace_relabel_all,gramRangeProjection_eq_one hr,one_mul]

theorem twisted_moment_SU (hN : 0<N) (hr : r≤N) (σ τ : Equiv.Perm (Fin r)) :
    (∫ g : SUN N, twistedTrace g.val σ * star (twistedTrace g.val τ) ∂sunHaar N) =
      (relabelMatrix σ τ).trace := by
  rw [twisted_moment_SU_all hN,gramRangeProjection_eq_one hr,one_mul]

theorem twistedTrace_smul (z : ℂ) (A : FundamentalMat N) (σ : Equiv.Perm (Fin r)) :
    twistedTrace (z • A) σ = z^r * twistedTrace A σ := by
  unfold twistedTrace
  have he : tmat (Fin r) (z • A) = (z^r) • tmat (Fin r) A := by
    ext i j
    change (∏ t : Fin r,z * A (i t) (j t)) = z^r * ∏ t : Fin r,A (i t) (j t)
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    simp
  rw [he,Matrix.smul_mul,Matrix.trace_smul]
  rfl

theorem continuous_twistedTrace (σ : Equiv.Perm (Fin r)) :
    Continuous (fun A : FundamentalMat N => twistedTrace A σ) := by
  unfold twistedTrace
  exact (continuous_tensorPower.mul continuous_const).matrix_trace

theorem twisted_moment_U_all {N r : ℕ} [NeZero N] (σ τ : Equiv.Perm (Fin r)) :
    (∫ g : UN N, twistedTrace g.val σ * star (twistedTrace g.val τ) ∂unHaar N) =
      (gramRangeProjection N r * relabelMatrix σ τ).trace := by
  have hc : Continuous (fun g : UN N => twistedTrace g.val σ * star (twistedTrace g.val τ)) :=
    ((continuous_twistedTrace σ).comp continuous_subtype_val).mul
      ((continuous_twistedTrace τ).comp continuous_subtype_val).star
  rw [integral_unPhaseProduct _ hc]
  have he (z : UN 1) (g : SUN N) :
      twistedTrace (unPhaseProductHom N (z,g)).val σ *
        star (twistedTrace (unPhaseProductHom N (z,g)).val τ) =
        twistedTrace g.val σ * star (twistedTrace g.val τ) := by
    change twistedTrace (un1Entry z • g.val) σ * star (twistedTrace (un1Entry z • g.val) τ) = _
    rw [twistedTrace_smul,twistedTrace_smul,star_mul]
    have hz : (un1Entry z)^r * star ((un1Entry z)^r) = 1 := by
      rw [complex_mul_star_eq_norm_sq,norm_pow,un1Entry_norm]
      norm_num
    calc
      _ = ((un1Entry z)^r * star ((un1Entry z)^r)) *
          (twistedTrace g.val σ * star (twistedTrace g.val τ)) := by ring
      _ = _ := by rw [hz,one_mul]
  simp_rw [he,twisted_moment_SU_all (NeZero.pos N)]
  simp

theorem twisted_moment_U [NeZero N] (hr : r≤N) (σ τ : Equiv.Perm (Fin r)) :
    (∫ g : UN N, twistedTrace g.val σ * star (twistedTrace g.val τ) ∂unHaar N) =
      (relabelMatrix σ τ).trace := by
  rw [twisted_moment_U_all,gramRangeProjection_eq_one hr,one_mul]

theorem twisted_moment_U_unequal [NeZero N] {s : ℕ} (h : r≠s)
    (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s)) :
    (∫ g : UN N, twistedTrace g.val σ * star (twistedTrace g.val τ) ∂unHaar N) = 0 := by
  have hc : Continuous (fun g : UN N => twistedTrace g.val σ * star (twistedTrace g.val τ)) :=
    ((continuous_twistedTrace σ).comp continuous_subtype_val).mul
      ((continuous_twistedTrace τ).comp continuous_subtype_val).star
  rw [integral_unPhaseProduct _ hc]
  have he (z : UN 1) (g : SUN N) :
      twistedTrace (unPhaseProductHom N (z,g)).val σ *
        star (twistedTrace (unPhaseProductHom N (z,g)).val τ) =
        ((un1Entry z)^r * (star (un1Entry z))^s) *
          (twistedTrace g.val σ * star (twistedTrace g.val τ)) := by
    change twistedTrace (un1Entry z • g.val) σ * star (twistedTrace (un1Entry z • g.val) τ) = _
    rw [twistedTrace_smul,twistedTrace_smul,star_mul,star_pow]
    ring
  simp_rw [he,integral_const_mul,integral_mul_const,integral_un1Entry_mixed,ite_eq_right h,zero_mul]

theorem trace_relabel_card (σ τ : Equiv.Perm (Fin r)) :
    (relabelMatrix σ τ).trace = (Fintype.card {γ : Equiv.Perm (Fin r) // σ*γ=γ*τ}:ℂ) := by
  simp only [Matrix.trace,Matrix.diag_apply,relabelMatrix_apply,Fintype.card_subtype]
  have he (γ : Equiv.Perm (Fin r)) : γ=σ*γ*τ⁻¹ ↔ σ*γ=γ*τ := by
    constructor
    · intro h
      have hh := congrArg (fun x => x*τ) h
      simpa [mul_assoc] using hh.symm
    · intro h
      rw [h]
      group
  simp_rw [he]
  simp

theorem trace_relabel_centralizer (σ τ : Equiv.Perm (Fin r)) :
    (relabelMatrix σ τ).trace =
      if σ.cycleType = τ.cycleType then
        ((r-τ.cycleType.sum).factorial * τ.cycleType.prod *
          (∏ n ∈ τ.cycleType.toFinset,(τ.cycleType.count n).factorial):ℂ) else 0 := by
  classical
  rw [trace_relabel_card]
  by_cases h : IsConj τ σ
  · have hc : σ.cycleType = τ.cycleType := (Equiv.Perm.isConj_iff_cycleType_eq.mp h).symm
    rw [ite_eq_left hc]
    obtain ⟨ρ,hρ⟩ := isConj_iff.mp h
    subst σ
    let e : {γ : Equiv.Perm (Fin r) // ρ*τ*ρ⁻¹*γ=γ*τ} ≃ Subgroup.centralizer {τ} := {
      toFun γ := ⟨ρ⁻¹*γ.val,by
        rw [Subgroup.mem_centralizer_singleton_iff]
        calc
          (ρ⁻¹*γ.val)*τ = ρ⁻¹*(γ.val*τ) := by group
          _ = ρ⁻¹*((ρ*τ*ρ⁻¹)*γ.val) := by rw [γ.property]
          _ = τ*(ρ⁻¹*γ.val) := by group⟩
      invFun c := ⟨ρ*c.val,by
        have hc := Subgroup.mem_centralizer_singleton_iff.mp c.prop
        calc
          ρ*τ*ρ⁻¹*(ρ*c.val) = ρ*(τ*c.val) := by group
          _ = ρ*(c.val*τ) := by rw [hc]
          _ = (ρ*c.val)*τ := by group⟩
      left_inv γ := by apply Subtype.ext; simp
      right_inv c := by apply Subtype.ext; simp }
    have he : Fintype.card {γ : Equiv.Perm (Fin r) // ρ*τ*ρ⁻¹*γ=γ*τ} =
        Nat.card (Subgroup.centralizer {τ}) := by
      rw [← Nat.card_eq_fintype_card,Nat.card_congr e]
    rw [he,Equiv.Perm.nat_card_centralizer,Fintype.card_fin]
    push_cast
    rfl
  · have hc : σ.cycleType ≠ τ.cycleType := by
      intro h'
      exact h (Equiv.Perm.isConj_iff_cycleType_eq.mpr h'.symm)
    have inst : IsEmpty {γ : Equiv.Perm (Fin r) // σ*γ=γ*τ} := by
      refine ⟨fun ⟨γ,hγ⟩ => h (isConj_iff.mpr ⟨γ,?_⟩)⟩
      rw [← hγ]
      group
    rw [ite_eq_right hc,Fintype.card_eq_zero]
    simp

abbrev Orbit (σ : Equiv.Perm (Fin r)) := Quotient (Equiv.Perm.SameCycle.setoid σ)

instance (σ : Equiv.Perm (Fin r)) : Fintype (Orbit σ) := Fintype.ofFinite _

def orbitLength (σ : Equiv.Perm (Fin r)) (q : Orbit σ) : ℕ :=
  Nat.card {i : Fin r // Quotient.mk _ i=q}

theorem twistedTrace_diagonal (d : Fin N → ℂ) (σ : Equiv.Perm (Fin r)) :
    twistedTrace (diagonal d) σ = ∏ q : Orbit σ, (∑ j : Fin N, d j ^ orbitLength σ q) := by
  classical
  have he (i : MultiIndex N r) : i=placePerm σ i ↔ i ∘ σ=i := by
    constructor
    · intro h
      funext t
      have h' := congrFun h (σ t)
      simpa [placePerm_apply] using h'
    · intro h
      funext t
      have h' := congrFun h (σ⁻¹ t)
      simpa [placePerm_apply] using h'
  calc
    _ = ∑ i : MultiIndex N r, if i ∘ σ=i then (∏ t : Fin r,d (i t)) else 0 := by
      rw [twistedTrace,tmat_diagonal]
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,placeMatrix_apply,he,mul_ite,mul_one,mul_zero]
      rfl
    _ = ∑ i : {i : MultiIndex N r // i ∘ σ=i}, (∏ t : Fin r,d (i.val t)) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (p:=fun i : MultiIndex N r => i ∘ σ=i)
        (Finset.univ.filter (fun i : MultiIndex N r => i ∘ σ=i)) (by simp) _
    _ = ∑ f : Orbit σ → Fin N, (∏ t : Fin r,d (f (Quotient.mk _ t))) := by
      exact (Equiv.sum_comp (fixedColorEquiv (N:=N) σ).symm
        (fun i => ∏ t : Fin r,d (i.val t))).symm
    _ = ∑ f : Orbit σ → Fin N, ∏ q : Orbit σ, d (f q)^orbitLength σ q := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [← Fintype.prod_fiberwise' (fun t : Fin r => Quotient.mk _ t) (fun q : Orbit σ => d (f q))]
      simp [orbitLength,Nat.card_eq_fintype_card]
    _ = _ := by
      rw [Finset.prod_univ_sum]
      simp

theorem twistedTrace_conj (A W V : FundamentalMat N) (h : V*W=1)
    (σ : Equiv.Perm (Fin r)) :
    twistedTrace (W*A*V) σ = twistedTrace A σ := by
  unfold twistedTrace
  rw [tmat_mul,tmat_mul]
  have hc := commute_tensorPower_placeMatrix V σ
  calc
    _ = ((tmat (Fin r) W*tmat (Fin r) A)*placeMatrix σ*tmat (Fin r) V).trace := by
      rw [Matrix.mul_assoc (tmat (Fin r) W*tmat (Fin r) A),← hc.eq]
      simp only [Matrix.mul_assoc]
    _ = (tmat (Fin r) V*tmat (Fin r) W*tmat (Fin r) A*placeMatrix σ).trace := by
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [← tmat_mul,h,tmat_one,one_mul]

theorem twistedTrace_unitary (U : UN N) (σ : Equiv.Perm (Fin r)) :
    twistedTrace U.val σ = ∏ q : Orbit σ, (U.val ^ orbitLength σ q).trace := by
  obtain ⟨W,d,hd,hU⟩ := TruthMines.Core.LinearAlgebra.unitary_spectral_diagonalization U
  have hWW : W.valᴴ*W.val=1 := Matrix.mem_unitaryGroup_iff'.mp W.prop
  rw [hU,twistedTrace_conj _ _ _ hWW,twistedTrace_diagonal]
  apply Finset.prod_congr rfl
  intro q hq
  have he (k : ℕ) : (W.val*diagonal d*W.valᴴ)^k = W.val*(diagonal d)^k*W.valᴴ := by
    induction k with
    | zero =>
      have h : W.val*W.valᴴ=1 := Matrix.mem_unitaryGroup_iff.mp W.prop
      simpa using h.symm
    | succ k hk =>
      rw [pow_succ,hk,pow_succ]
      calc
        _ = W.val*(diagonal d)^k*(W.valᴴ*W.val)*diagonal d*W.valᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by simp [hWW,Matrix.mul_assoc]
  rw [he,Matrix.trace_mul_comm,← Matrix.mul_assoc,hWW,one_mul,Matrix.diagonal_pow,Matrix.trace_diagonal]
  rfl

def orbitCycle (σ : Equiv.Perm (Fin r)) : Orbit σ → Equiv.Perm (Fin r) := by
  classical
  exact Quotient.lift (σ.cycleOf) (fun _ _ h => Equiv.Perm.SameCycle.cycleOf_eq h)

@[simp] theorem orbitCycle_mk (σ : Equiv.Perm (Fin r)) (i : Fin r) :
    orbitCycle σ (Quotient.mk _ i)=σ.cycleOf i := by classical rfl

theorem orbitCycle_out (σ : Equiv.Perm (Fin r)) (q : Orbit σ) :
    orbitCycle σ q=σ.cycleOf q.out := by
  have h := congrArg (orbitCycle σ) (Quotient.out_eq q)
  rw [orbitCycle_mk] at h
  exact h.symm

private theorem orbit_fixed_iff (σ : Equiv.Perm (Fin r)) (q : Orbit σ) :
    orbitCycle σ q=1 ↔ σ q.out=q.out := by
  classical
  rw [orbitCycle_out,Equiv.Perm.cycleOf_eq_one_iff]

private theorem mk_eq_fixed_iff {σ : Equiv.Perm (Fin r)} {x : Fin r} (hx : σ x=x) (i : Fin r) :
    (Quotient.mk _ i : Orbit σ)=Quotient.mk _ x ↔ i=x := by
  rw [Quotient.eq_iff_equiv]
  constructor
  · intro h
    change σ.SameCycle i x at h
    obtain ⟨n,hn⟩ := h.symm.exists_nat_pow_eq
    have he (n : ℕ) : (σ^n) x=x := by
      induction n with
      | zero => rfl
      | succ n hn => rw [pow_succ',Equiv.Perm.mul_apply,hn,hx]
    exact hn.symm.trans (he n)
  · rintro rfl
    exact Equiv.Perm.SameCycle.rfl

theorem orbitLength_fixed (σ : Equiv.Perm (Fin r)) (q : Orbit σ) (h : orbitCycle σ q=1) :
    orbitLength σ q=1 := by
  classical
  have hx := (orbit_fixed_iff σ q).mp h
  have he (i : Fin r) : (Quotient.mk _ i : Orbit σ)=q ↔ i=q.out := by
    nth_rw 1 [← Quotient.out_eq q]
    exact mk_eq_fixed_iff hx i
  rw [orbitLength,Nat.card_congr (Equiv.subtypeEquivRight he),Nat.card_eq_fintype_card]
  simp

theorem orbitLength_nonfixed (σ : Equiv.Perm (Fin r)) (q : Orbit σ) (h : orbitCycle σ q≠1) :
    orbitLength σ q=(orbitCycle σ q).support.card := by
  classical
  have hx := mt (orbit_fixed_iff σ q).mpr h
  have he (i : Fin r) : (Quotient.mk _ i : Orbit σ)=q ↔ i ∈ (orbitCycle σ q).support := by
    rw [orbitCycle_out,Equiv.Perm.mem_support_cycleOf_iff' hx]
    nth_rw 1 [← Quotient.out_eq q]
    rw [Quotient.eq_iff_equiv]
    exact ⟨fun h => Equiv.Perm.SameCycle.symm h,fun h => h.symm⟩
  rw [orbitLength,Nat.card_congr (Equiv.subtypeEquivRight he),Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

private def fixedOrbitEquiv (σ : Equiv.Perm (Fin r)) :
    {q : Orbit σ // orbitCycle σ q=1} ≃ Function.fixedPoints σ where
  toFun q := ⟨q.val.out,Function.mem_fixedPoints_iff.mpr ((orbit_fixed_iff σ q.val).mp q.prop)⟩
  invFun x := ⟨Quotient.mk _ x.val,by
    rw [orbitCycle_mk,Equiv.Perm.cycleOf_eq_one_iff]
    exact x.prop⟩
  left_inv q := Subtype.ext (Quotient.out_eq q.val)
  right_inv x := by
    apply Subtype.ext
    exact (mk_eq_fixed_iff (Function.mem_fixedPoints_iff.mp x.prop) _).mp (Quotient.out_eq _)

private def nonfixedOrbitEquiv (σ : Equiv.Perm (Fin r)) :
    {q : Orbit σ // orbitCycle σ q≠1} ≃ {c : Equiv.Perm (Fin r) // c ∈ σ.cycleFactorsFinset} := by
  classical
  let f (q : {q : Orbit σ // orbitCycle σ q≠1}) :
      {c : Equiv.Perm (Fin r) // c ∈ σ.cycleFactorsFinset} :=
    ⟨orbitCycle σ q.val,by
      rw [orbitCycle_out,Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff,Equiv.Perm.mem_support]
      exact mt (orbit_fixed_iff σ q.val).mpr q.prop⟩
  apply Equiv.ofBijective f
  constructor
  · intro p q h
    apply Subtype.ext
    have hp := mt (orbit_fixed_iff σ p.val).mpr p.prop
    have hq := mt (orbit_fixed_iff σ q.val).mpr q.prop
    have he : σ.cycleOf p.val.out=σ.cycleOf q.val.out := by
      simpa only [f,orbitCycle_out] using congrArg Subtype.val h
    have hrel := (Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
      (Equiv.Perm.mem_support.mpr hp) (Equiv.Perm.mem_support.mpr hq)).mpr he
    simpa only [Quotient.out_eq] using (Quotient.sound hrel :
      (Quotient.mk _ p.val.out : Orbit σ)=Quotient.mk _ q.val.out)
  · intro c
    obtain ⟨i,hi⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
    have hcy := Equiv.Perm.cycle_is_cycleOf hi c.prop
    refine ⟨⟨Quotient.mk _ i,?_⟩,Subtype.ext ?_⟩
    · rw [orbitCycle_mk,← hcy]
      exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.prop).1.ne_one
    · simpa [f] using hcy.symm

theorem twistedTrace_unitary_cycles (U : UN N) (σ : Equiv.Perm (Fin r)) :
    twistedTrace U.val σ = U.val.trace^(r-σ.cycleType.sum) *
      (σ.cycleType.map (fun l => (U.val^l).trace)).prod := by
  classical
  rw [twistedTrace_unitary,← Fintype.prod_subtype_mul_prod_subtype (fun q : Orbit σ => orbitCycle σ q=1)]
  congr 1
  · have h (q : {q : Orbit σ // orbitCycle σ q=1}) := orbitLength_fixed σ q.val q.prop
    simp_rw [h,pow_one]
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_congr (fixedOrbitEquiv σ),Equiv.Perm.card_fixedPoints,Fintype.card_fin]
  · rw [← Equiv.prod_comp (nonfixedOrbitEquiv σ).symm]
    have h (q : {q : Orbit σ // orbitCycle σ q≠1}) := orbitLength_nonfixed σ q.val q.prop
    simp_rw [h]
    change (∏ c : {c // c ∈ σ.cycleFactorsFinset}, (U.val ^ (orbitCycle σ ((nonfixedOrbitEquiv σ).symm c).val).support.card).trace) = _
    have he (c : {c // c ∈ σ.cycleFactorsFinset}) :
        orbitCycle σ ((nonfixedOrbitEquiv σ).symm c).val=c.val :=
      congrArg Subtype.val ((nonfixedOrbitEquiv σ).apply_symm_apply c)
    simp_rw [he]
    rw [Equiv.Perm.cycleType,Multiset.map_map]
    exact (Finset.prod_subtype (p:=fun c : Equiv.Perm (Fin r) => c ∈ σ.cycleFactorsFinset) σ.cycleFactorsFinset (fun _ => Iff.rfl) (fun c => (U.val ^ c.support.card).trace)).symm

def traceMonomial (U : UN N) (l : Multiset ℕ) : ℂ :=
  (l.map (fun j => (U.val^j).trace)).prod

def nontrivialParts (l : Multiset ℕ) : Multiset ℕ := l.filter (fun j => 2≤j)

theorem split_parts (l : Multiset ℕ) (hl : ∀ j ∈ l, 0<j) :
    l = nontrivialParts l + Multiset.replicate (l.count 1) 1 := by
  rw [nontrivialParts,← Multiset.filter_eq' l 1]
  have he : l.filter (fun j => ¬2≤j) = l.filter (fun j => j=1) := by
    apply Multiset.filter_congr
    intro j hj
    have hp := hl j hj
    omega
  rw [← he,Multiset.filter_add_not]

theorem nontrivialParts_sum (l : Multiset ℕ) (hl : ∀ j ∈ l, 0<j) :
    (nontrivialParts l).sum + l.count 1 = l.sum := by
  have he := congrArg Multiset.sum (split_parts l hl)
  simpa [Multiset.sum_add,Multiset.sum_replicate] using he.symm

theorem traceMonomial_of_cycleType {N r : ℕ} (U : UN N) (l : Multiset ℕ)
    (hl : ∀ j ∈ l, 0<j) (hs : l.sum=r) (σ : Equiv.Perm (Fin r)) (hσ : σ.cycleType=nontrivialParts l) :
    twistedTrace U.val σ = traceMonomial U l := by
  have hsum := nontrivialParts_sum l hl
  rw [hs] at hsum
  have hc : r-σ.cycleType.sum=l.count 1 := by rw [hσ]; omega
  rw [twistedTrace_unitary_cycles,hc,hσ]
  unfold traceMonomial
  conv_rhs => rw [split_parts l hl]
  simp [Multiset.map_add,Multiset.prod_add,Multiset.map_replicate,mul_comm]

theorem exists_cycle_traceMonomial (l : Multiset ℕ) (hl : ∀ j ∈ l, 0<j) (h : l.sum=r) :
    ∃ σ : Equiv.Perm (Fin r), σ.cycleType=nontrivialParts l ∧ r-σ.cycleType.sum=l.count 1 ∧
      ∀ U : UN N, twistedTrace U.val σ=traceMonomial U l := by
  have hs := nontrivialParts_sum l hl
  rw [h] at hs
  obtain ⟨σ,hσ⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin r) (m:=nontrivialParts l)).mpr ⟨by
    rw [Fintype.card_fin]; omega,fun j hj => (Multiset.mem_filter.mp hj).2⟩
  have hc : r-σ.cycleType.sum=l.count 1 := by rw [hσ]; omega
  exact ⟨σ,hσ,hc,fun U => traceMonomial_of_cycleType U l hl h σ hσ⟩

def partitionWeight (l : Multiset ℕ) : ℕ :=
  (l.count 1).factorial * (nontrivialParts l).prod *
    ∏ j ∈ (nontrivialParts l).toFinset, ((nontrivialParts l).count j).factorial

/-- Different total degrees are orthogonal for every positive rank,
including outside the stable range. -/
theorem traceMonomial_moment_unequal [NeZero N] (l m : Multiset ℕ)
    (hl : ∀ j ∈ l, 0<j) (hm : ∀ j ∈ m, 0<j) (h : l.sum≠m.sum) :
    (∫ U : UN N, traceMonomial U l * star (traceMonomial U m) ∂unHaar N) = 0 := by
  obtain ⟨σ,_,_,hσt⟩ := exists_cycle_traceMonomial (r:=l.sum) (N:=N) l hl rfl
  obtain ⟨τ,_,_,hτt⟩ := exists_cycle_traceMonomial (r:=m.sum) (N:=N) m hm rfl
  simp_rw [← hσt,← hτt]
  exact twisted_moment_U_unequal h σ τ

/-- Exact stable-range mixed power-trace moment, with arbitrary positive
trace exponents encoded as multisets including their repetitions. -/
theorem traceMonomial_moment [NeZero N] (l m : Multiset ℕ)
    (hl : ∀ j ∈ l, 0<j) (hm : ∀ j ∈ m, 0<j) (hnl : l.sum≤N) (hnm : m.sum≤N) :
    (∫ U : UN N, traceMonomial U l * star (traceMonomial U m) ∂unHaar N) =
      if l=m then (partitionWeight l:ℂ) else 0 := by
  classical
  by_cases ht : l.sum=m.sum
  · obtain ⟨σ,hσ,hσc,hσt⟩ := exists_cycle_traceMonomial (r:=l.sum) (N:=N) l hl rfl
    obtain ⟨τ,hτ,hτc,hτt⟩ := exists_cycle_traceMonomial (r:=l.sum) (N:=N) m hm ht.symm
    simp_rw [← hσt,← hτt]
    rw [twisted_moment_U hnl,trace_relabel_centralizer,hσ,hτ]
    have hcount : l.sum-(nontrivialParts m).sum=m.count 1 := by simpa [hτ] using hτc
    rw [hcount]
    have he : nontrivialParts l=nontrivialParts m ↔ l=m := by
      constructor
      · intro he
        have hls := nontrivialParts_sum l hl
        have hms := nontrivialParts_sum m hm
        have hc : l.count 1=m.count 1 := by rw [he] at hls; omega
        rw [split_parts l hl,split_parts m hm,he,hc]
      · rintro rfl
        rfl
    by_cases h : l=m
    · subst m
      simp [partitionWeight]
    · simp [h,mt he.mp h]
  · have hne : l≠m := fun h => ht (congrArg Multiset.sum h)
    rw [traceMonomial_moment_unequal _ _ hl hm ht,ite_eq_right hne]

theorem partitionWeight_eq (l : Multiset ℕ) (hl : ∀ j ∈ l, 0<j) :
    partitionWeight l = ∏ j ∈ l.toFinset, j^(l.count j) * (l.count j).factorial := by
  classical
  have hprod : l.prod = (nontrivialParts l).prod := by
    conv_lhs => rw [split_parts l hl]
    simp
  have hset : l.toFinset.filter (fun j => 2≤j) = (nontrivialParts l).toFinset := by
    ext j
    simp [nontrivialParts]
  have hn : (∏ j ∈ l.toFinset.filter (fun j => 2≤j), (l.count j).factorial) =
      ∏ j ∈ (nontrivialParts l).toFinset, ((nontrivialParts l).count j).factorial := by
    rw [hset]
    apply Finset.prod_congr rfl
    intro j hj
    have hp : 2≤j := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp hj)).2
    rw [nontrivialParts,Multiset.count_filter_of_pos hp]
  have hone : (∏ j ∈ l.toFinset.filter (fun j => ¬2≤j), (l.count j).factorial) = (l.count 1).factorial := by
    by_cases h1 : 1∈l
    · have he : l.toFinset.filter (fun j => ¬2≤j)={1} := by
        ext j
        simp only [Finset.mem_filter,Multiset.mem_toFinset,Finset.mem_singleton,not_le]
        constructor
        · intro hj
          have hp := hl j hj.1
          omega
        · rintro rfl
          exact ⟨h1,by omega⟩
      rw [he,Finset.prod_singleton]
    · have he : l.toFinset.filter (fun j => ¬2≤j)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        simp only [Finset.mem_filter,Multiset.mem_toFinset,not_le] at hj
        have hp := hl j hj.1
        have hj' : j=1 := by omega
        exact h1 (hj' ▸ hj.1)
      rw [he,Finset.prod_empty,Multiset.count_eq_zero_of_notMem h1,Nat.factorial_zero]
  have hf := Finset.prod_filter_mul_prod_filter_not l.toFinset (fun j => 2≤j) (fun j => (l.count j).factorial)
  rw [hn,hone] at hf
  unfold partitionWeight
  rw [Finset.prod_mul_distrib,← Finset.prod_multiset_count,hprod,← hf]
  ring

variable {k : ℕ}

def partsOfExponent (a : Fin k → ℕ) : Multiset ℕ :=
  ∑ j : Fin k, Multiset.replicate (a j) (j.val+1)

theorem count_partsOfExponent (a : Fin k → ℕ) (j : Fin k) :
    (partsOfExponent a).count (j.val+1)=a j := by
  unfold partsOfExponent
  rw [Multiset.count_sum']
  simp [Multiset.count_replicate,← Fin.ext_iff]

theorem partsOfExponent_positive (a : Fin k → ℕ) (j : ℕ) (hj : j ∈ partsOfExponent a) : 0<j := by
  obtain ⟨i,hi,hj⟩ := Multiset.mem_sum.mp hj
  have he := (Multiset.mem_replicate.mp hj).2
  omega

theorem partsOfExponent_sum (a : Fin k → ℕ) :
    (partsOfExponent a).sum = ∑ j : Fin k, (j.val+1)*a j := by
  unfold partsOfExponent
  have he (s : Finset (Fin k)) :
      (∑ j ∈ s, Multiset.replicate (a j) (j.val+1)).sum = ∑ j ∈ s,(j.val+1)*a j := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,Multiset.sum_add,ih,Multiset.sum_replicate]
      simp [mul_comm]
  exact he _

theorem partsOfExponent_injective : Function.Injective (partsOfExponent (k:=k)) := by
  intro a b h
  funext j
  rw [← count_partsOfExponent a j,h,count_partsOfExponent]

private theorem parts_toFinset_subset (a : Fin k → ℕ) :
    (partsOfExponent a).toFinset ⊆ (Finset.univ : Finset (Fin k)).image (fun j => j.val+1) := by
  intro j hj
  obtain ⟨i,hi,hj'⟩ := Multiset.mem_sum.mp (Multiset.mem_toFinset.mp hj)
  exact Finset.mem_image.mpr ⟨i,hi,(Multiset.mem_replicate.mp hj').2.symm⟩

theorem prod_partsOfExponent {M : Type*} [CommMonoid M] (a : Fin k → ℕ) (f : ℕ → M) :
    ((partsOfExponent a).map f).prod = ∏ j : Fin k, f (j.val+1)^a j := by
  rw [Finset.prod_multiset_map_count]
  calc
    _ = ∏ j ∈ (Finset.univ : Finset (Fin k)).image (fun j => j.val+1), f j^(partsOfExponent a).count j := by
      apply Finset.prod_subset (parts_toFinset_subset a)
      intro j hj hj'
      rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hj'),pow_zero]
    _ = _ := by
      rw [Finset.prod_image]
      · simp_rw [count_partsOfExponent]
      · intro i hi j hj h
        change i.val+1=j.val+1 at h
        exact Fin.ext (by omega)

theorem weight_partsOfExponent (a : Fin k → ℕ) :
    partitionWeight (partsOfExponent a) = ∏ j : Fin k, (j.val+1)^a j * (a j).factorial := by
  rw [partitionWeight_eq _ (partsOfExponent_positive a)]
  calc
    _ = ∏ j ∈ (Finset.univ : Finset (Fin k)).image (fun j => j.val+1),
        j ^ (partsOfExponent a).count j * ((partsOfExponent a).count j).factorial := by
      apply Finset.prod_subset (parts_toFinset_subset a)
      intro j hj hj'
      rw [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hj'),pow_zero,Nat.factorial_zero,mul_one]
    _ = _ := by
      rw [Finset.prod_image]
      · simp_rw [count_partsOfExponent]
      · intro i hi j hj h
        change i.val+1=j.val+1 at h
        exact Fin.ext (by omega)

def tracePower (U : UN N) (j : Fin k) : ℂ := (U.val^(j.val+1)).trace

theorem traceMonomial_parts (U : UN N) (a : Fin k → ℕ) :
    traceMonomial U (partsOfExponent a) = ∏ j, tracePower U j ^ a j :=
  prod_partsOfExponent a (fun j => (U.val^j).trace)

theorem tracePower_mixed_moment [NeZero N] (a b : Fin k → ℕ)
    (ha : (∑ j, (j.val+1)*a j)≤N) (hb : (∑ j, (j.val+1)*b j)≤N) :
    (∫ U : UN N, (∏ j, tracePower U j ^ a j) * star (∏ j, tracePower U j ^ b j) ∂unHaar N) =
      if a=b then ∏ j, ((j.val+1:ℕ):ℂ)^a j * ((a j).factorial:ℂ) else 0 := by
  classical
  simp_rw [← traceMonomial_parts]
  rw [traceMonomial_moment _ _ (partsOfExponent_positive a) (partsOfExponent_positive b)
    (by rwa [partsOfExponent_sum]) (by rwa [partsOfExponent_sum])]
  by_cases h : a=b
  · subst b
    simp only [ite_true,weight_partsOfExponent,Nat.cast_prod,Nat.cast_mul,Nat.cast_pow]
  · have hm : partsOfExponent a≠partsOfExponent b := fun h' => h (partsOfExponent_injective h')
    simp [h,hm]

/-- Exact orthogonality of weighted degrees at arbitrary positive matrix rank. -/
theorem tracePower_mixed_moment_unequal [NeZero N] (a b : Fin k → ℕ)
    (h : (∑ j, (j.val+1)*a j)≠(∑ j, (j.val+1)*b j)) :
    (∫ U : UN N, (∏ j, tracePower U j ^ a j) * star (∏ j, tracePower U j ^ b j) ∂unHaar N) = 0 := by
  simp_rw [← traceMonomial_parts]
  apply traceMonomial_moment_unequal _ _ (partsOfExponent_positive a) (partsOfExponent_positive b)
  simpa only [partsOfExponent_sum] using h

end TruthMines.Core.MeasureTheory.GaugeTheory.CircularUnitaryEnsemble
