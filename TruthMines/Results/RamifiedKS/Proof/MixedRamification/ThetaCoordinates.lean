module

public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.NormalGeneration
public import TruthMines.Results.RamifiedKS.Proof.MixedRamification.Zariski

/-!
# Complete coordinates and their homogeneous polynomial lifts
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

def coord (P : I → V → ℂ) (a : V) : Points I := fun i => P i a

def Full (n : ℕ) (P : I → V → ℂ) : Prop :=
  Submodule.span ℂ (Set.range P) = peaks H n

def coneOf (P : I → V → ℂ) : Set (Points I) :=
  {p | ∃ (x : V) (c : ℂ), c • coord P x = p}

def Lifts (P : I → V → ℂ) (k : ℕ) (f : V → ℂ) (q : Equation I) : Prop :=
  ∀ (a : V) (c : ℂ), eval (c • coord P a) q = c^k * f a

def liftable (P : I → V → ℂ) (k : ℕ) : Submodule ℂ (V → ℂ) where
  carrier := {f | ∃ q, Lifts P k f q}
  zero_mem' := ⟨0,by simp [Lifts]⟩
  add_mem' := by
    rintro f g ⟨p,hp⟩ ⟨q,hq⟩
    exact ⟨p+q,fun a c => by rw [map_add,hp,hq,Pi.add_apply,mul_add]⟩
  smul_mem' := by
    rintro d f ⟨p,hp⟩
    exact ⟨C d * p,fun a c => by
      rw [map_mul,eval_C,hp,Pi.smul_apply,smul_eq_mul,mul_left_comm]⟩

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem Lifts.mult {f g : V → ℂ} {p q : Equation I}
    (hp : Lifts P n f p) (hq : Lifts P m g q) :
    Lifts P (n+m) (f*g) (p*q) := by
  intro a c
  rw [map_mul,hp,hq,Pi.mul_apply,pow_add,mul_mul_mul_comm]

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem lifts_X (P : I → V → ℂ) (i : I) :
    Lifts P 1 (P i) (X i) := by
  intro a c
  rw [eval_X,pow_one]
  rfl

variable {H}

theorem Full.mem (hP : Full H n P) (i : I) : P i ∈ peaks H n := by
  rw [← show _ = peaks H n from hP]
  exact Submodule.subset_span (Set.mem_range_self i)

theorem Full.lifts (hP : Full H n P) : peaks H n ≤ liftable P 1 := by
  rw [← show _ = peaks H n from hP]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact ⟨_,lifts_X P i⟩

variable [FiniteDimensional ℂ V] [DiscreteTopology L]

theorem Full.powers (hP : Full H n P) (hL : Covered L) (hn : Large H n) (hk : 0 < k) :
    peaks H (k*n) ≤ liftable P k := by
  induction k, hk using Nat.le_induction with
  | base => rw [show Nat.succ 0 = 1 from rfl,one_mul]; exact hP.lifts
  | succ m hm ih =>
    rw [add_mul,one_mul,add_comm (m*n),add_comm m]
    refine generated H hL hn (Nat.le_mul_of_pos_left _ hm) ?_
    intro a
    obtain ⟨p,hp⟩ := hP.lifts (peak_mem H n a)
    obtain ⟨q,hq⟩ := ih (peak_mem H _ a)
    exact ⟨_,hp.mult hq⟩

theorem Full.nonzero (hP : Full H n P) (hn : Large H n) (x : V) : coord P x ≠ 0 := by
  intro he
  obtain ⟨p,hp⟩ := hP.lifts (peak_mem H n x)
  have e := hp x 1
  have e' := hp x 0
  rw [zero_smul,zero_pow one_ne_zero,zero_mul] at e'
  rw [one_smul,he,one_pow,one_mul,e'] at e
  have h := peak_diag H hn x
  rw [← e,norm_zero] at h
  norm_num at h

end Theta

end

end TruthMines.MixedRamification
