module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.ThetaCoordinates

/-!
# Evaluation of homogeneous coordinates on the polynomial closure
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

open Graph MvPolynomial

variable {I : Type} {n m k : ℕ} {P : I → V → ℂ}

def pairs (n : ℕ) (P : I → V → ℂ) (k : ℕ) :
    Submodule ℂ ((V → ℂ) × Equation I) where
  carrier := {u | u.1 ∈ peaks H n ∧ Lifts P k u.1 u.2}
  zero_mem' := ⟨(peaks H n).zero_mem,by simp [Lifts]⟩
  add_mem' := by
    intro u v hu hv
    refine ⟨Submodule.add_mem _ hu.1 hv.1,fun a c => ?_⟩
    rw [Prod.snd_add,Prod.fst_add,map_add,hu.2,hv.2,Pi.add_apply,mul_add]
  smul_mem' := by
    intro d u hu
    refine ⟨Submodule.smul_mem _ d hu.1,fun a c => ?_⟩
    rw [Prod.smul_snd,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,smul_eq_C_mul,
      map_mul,eval_C,hu.2,mul_left_comm]

variable [FiniteDimensional ℂ V] [DiscreteTopology L] {H}

theorem extend_evaluation (hL : Covered L) (hn : 0 < n) {p : Points I}
    (hp : p ∈ hull (coneOf P)) (k : ℕ) :
    ∃ φ ∈ probes V, ∀ f ∈ peaks H n, ∀ q, Lifts P k f q → φ f = eval p q := by
  let D := pairs H n P k
  let S : D →ₗ[ℂ] (V → ℂ) :=
    { toFun := fun u => u.val.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let K : D →ₗ[ℂ] ℂ :=
    { toFun := fun u => eval p u.val.2
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun d u => by
        change eval p (d • u.val.2) = d • _
        rw [smul_eq_C_mul,map_mul,eval_C,smul_eq_mul] }
  have he (u : D) (h : S u = 0) : K u = 0 := by
    apply hp u.val.2
    rintro _ ⟨a,c,rfl⟩
    change u.val.1 = 0 at h
    rw [u.property.2,h,Pi.zero_apply,mul_zero]
  obtain ⟨φ,hφ,e⟩ := interpolate H hL S K
    (fun u => peaks_le H hn u.property.1) he
  exact ⟨φ,hφ,fun f hf q hq => e ⟨(f,q),hf,hq⟩⟩

theorem Full.pow_mem (hP : Full H n P) (hL : Covered L) (hn : 0 < n)
    (i : I) (hk : 0 < k) : P i ^ k ∈ peaks H (k*n) := by
  induction k,hk using Nat.le_induction with
  | base => simpa using hP.mem i
  | succ k hk ih =>
    rw [pow_succ,add_mul,one_mul]
    exact peaks_mul H hL (by positivity) hn ih (hP.mem _)

omit [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] in
theorem lifts_pow (P : I → V → ℂ) (i : I) (k : ℕ) : Lifts P k (P i ^ k) (X i ^ k) := by
  intro a c
  rw [map_pow,eval_X,Pi.smul_apply,smul_eq_mul,mul_pow,Pi.pow_apply]
  rfl

structure Witness (H : HermitianPolarization L) (n m : ℕ) (P : I → V → ℂ)
    (p : Points I) (a : V) (φ : Module.Dual ℂ (V → ℂ)) : Prop where
  probed : φ ∈ probes V
  at_centre : φ (peak H (n+m) a) = 1
  bound : ∀ x, ‖φ (peak H (n+m) x)‖ ≤ 1
  cross : ∀ i j, p i * φ (P j * peak H m a) = p j * φ (P i * peak H m a)

theorem Full.witness (hP : Full H n P) (hL : Covered L) (hn : Large H n)
    {p : Points I} (hp : p ∈ hull (coneOf P)) (hp' : p ≠ 0) (hk : 0 < k)
    {s : Set V} (hs : ∀ x : V, ∃ y ∈ s, x-y ∈ L) :
    ∃ a ∈ s, ∃ φ, Witness H n (k*n) P p a φ := by
  have h₀ := hn.1
  have h₁ : 0 < n+k*n := by positivity
  obtain ⟨ψ,hψ,h⟩ := extend_evaluation (H := H) hL h₁ hp (1+k)
  have he : ∃ i, p i ≠ 0 := by by_contra! e;exact hp' (funext e)
  obtain ⟨i,hi⟩ := he
  have ne : ψ (P i ^ (1+k)) ≠ 0 := by
    have hi' := hP.pow_mem hL h₀ i (show 0 < 1+k by omega)
    rw [add_mul,one_mul] at hi'
    rw [h _ hi' _ (lifts_pow P _ _),map_pow,eval_X]
    exact pow_ne_zero _ hi
  obtain ⟨b,hb⟩ := probe_max H hL h₁ hψ
  obtain ⟨a,ha,hw⟩ := hs b
  have hb' : ‖ψ (peak H (n+k*n) b)‖ = ‖ψ (peak H (n+k*n) a)‖ := by
    have e : peak H (n+k*n) b = factor H (n+k*n) a (b-a) • peak H (n+k*n) a := by
      funext x
      have u := peak_shift_left H (n+k*n) a x ⟨b-a,hw⟩
      change peak H (n+k*n) (a+(b-a)) x = _ at u
      rw [add_sub_cancel] at u
      exact u
    rw [e,map_smul,smul_eq_mul,norm_mul,factor_norm,one_mul]
  simp_rw [hb'] at hb
  let r := ψ (peak H (n+k*n) a)
  have hr : r ≠ 0 := by
    intro e
    have hv : ∀ x, ψ (peak H (n+k*n) x) = 0 := by
      intro x
      exact norm_le_zero_iff.mp ((hb x).trans (by change ‖r‖ ≤ 0;rw [e,norm_zero]))
    have hi' := hP.pow_mem hL h₀ i (show 0 < 1+k by omega)
    rw [add_mul,one_mul] at hi'
    exact ne (peaks_vanish H hv hi')
  refine ⟨a,ha,r⁻¹ • ψ,(probes V).smul_mem _ hψ,inv_mul_cancel₀ hr,?_,?_⟩
  · intro x
    rw [LinearMap.smul_apply,smul_eq_mul,norm_mul,norm_inv]
    exact (mul_le_mul_of_nonneg_left (hb x) (by positivity : 0 ≤ ‖r‖⁻¹)).trans_eq
      (inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr))
  · obtain ⟨q,hq⟩ := hP.powers hL hn hk (peak_mem H _ a)
    have e (j : I) : ψ (P j * peak H (k*n) a) = p j * eval p q := by
      rw [h _ (peaks_mul H hL h₀ (by positivity) (hP.mem j) (peak_mem H _ a)) _
        ((lifts_X P j).mult hq),map_mul,eval_X]
    intro j l
    rw [LinearMap.smul_apply,LinearMap.smul_apply,e,e,smul_eq_mul,smul_eq_mul]
    ring

end Theta

end

end TruthMines.MixedRamification
