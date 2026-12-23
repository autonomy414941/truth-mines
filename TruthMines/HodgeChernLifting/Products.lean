module

public import TruthMines.HodgeChernLifting.Veronese
public import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Ring

/-!
# Polarization and the symmetric square in central cohomology

A principal minor trace is sufficient to separate all the coefficients
of a symmetric product. This gives a lower bound on the residual space.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing

variable {A R U W ι K : Type*} [CommRing A] [Ring R] [Algebra A R]
  [AddCommGroup U] [Module A U] [AddCommGroup W] [Module A W]
  [Fintype ι] [Field K] {C : Frame A U W ι}

private theorem symmetric_induction (two : IsUnit (2:A)) (B : ι → ι → A)
    (symm : ∀ i j, B i j = B j i)
    (p : (ι → ι → A) → Prop)
    (sq : ∀ a : ι → A, p (fun i j => a i * a j))
    (zero : p 0) (add : ∀ M N, p M → p N → p (M+N))
    (smul : ∀ r : A, ∀ M, p M → p (r • M)) : p B := by
  classical
  let e (i : ι) : ι → A := Pi.single i 1
  have pol (a b : ι → A) : p (fun i j => a i*b j + b i*a j) := by
    have h := add _ _ (sq (a+b)) (smul (-1) _ (add _ _ (sq a) (sq b)))
    convert h using 1
    ext i j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have psum (f : ι → ι → ι → A) (h : ∀ i, p (f i)) : p (∑ i, f i) := by
    exact Finset.sum_induction f p (fun _ _ => add _ _) zero (fun i _ => h i)
  let M (i j : ι) := B i j • (fun a b => e i a * e j b + e j a * e i b)
  have hM : p (∑ i, ∑ j, M i j) := psum _ fun i => psum _ fun j => smul _ _ (pol _ _)
  have he : ∑ i, ∑ j, M i j = (2:A) • B := by
    funext a b
    simp only [M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    simp [e, Pi.single_apply, symm b a, two_mul]
  rw [he] at hM
  obtain ⟨r,hr⟩ := two.exists_left_inv
  simpa only [smul_smul, hr, one_smul] using smul r _ hM

variable [IsLocalRing A] (P : Ambient C R) (ρ : A →+* K)

namespace Ambient

theorem symmetric_contract (h₂ : IsUnit (2:A)) (B : ι → ι → A)
    (hs : ∀ i j, B i j = B j i) :
    C.contract B ∈ Submodule.span A (Set.range C.square) ∧
    P.Represents ρ (C.contract B) B := by
  refine symmetric_induction h₂ B hs (fun B =>
    C.contract B ∈ Submodule.span A (Set.range C.square) ∧
      P.Represents ρ (C.contract B) B) ?_ ?_ ?_ ?_
  · intro a
    have e : C.contract (fun i j => a i*a j) = C.square a := C.contract_product a a
    refine ⟨Submodule.subset_span ⟨a,e.symm⟩, ⟨by simp,fun i j τ r t c => ?_⟩⟩
    rw [e, t.formula]
    simp only [minor, map_mul]
    ring
  · exact ⟨by simp,⟨by simp,fun i j τ r _ c => by simp [minor]⟩⟩
  · intro M N h g
    refine ⟨by rw [map_add]; exact Submodule.add_mem _ h.1 g.1,
      ⟨by simp,fun i j τ r t c => ?_⟩⟩
    rw [map_add, map_add, map_add, h.2.2 i j τ r t c, g.2.2 i j τ r t c]
    simp only [minor, Pi.add_apply, map_add]
    ring
  · intro a M h
    refine ⟨by rw [map_smul]; exact Submodule.smul_mem _ a h.1,
      ⟨by simp,fun i j τ r t c => ?_⟩⟩
    rw [map_smul, map_smul, smul_eq_mul, map_mul, h.2.2 i j τ r t c]
    simp only [minor, Pi.smul_apply, smul_eq_mul, map_mul]
    ring

variable [Nontrivial ι] [CharZero K]

theorem independent_products (h₂ : IsUnit (2:A)) (hρ : Residue ρ)
    (hv : ∀ i, C.d (C.v i) ∈ thick W (maximalIdeal A))
    (ht : P.minorTraces ρ)
    (B : ι → ι → A) (hs : ∀ i j, B i j = B j i)
    (hz : C.contract B ∈ C.boundaries) :
    ∀ i j, ρ (B i j) = 0 := by
  classical
  have hb := (P.symmetric_contract ρ h₂ B hs).2
  apply minor_detects (fun i j => ρ (B i j))
  intro i j hij c
  obtain ⟨τ,r,t⟩ := ht i j hij
  choose a ha using fun k => hρ.onto (c k)
  have e := hb.2 i j τ r t a
  rw [(hρ.kernel _).mpr (P.pairing_boundary hv τ t.trace a hz), ha, ha] at e
  exact (mul_eq_zero.mp e.symm).resolve_left t.nonzero

end Ambient
end TruthMines.HodgeChernLifting
