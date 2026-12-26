module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Additivity of the index over copies

If a Hermitian form has no negative subspace of dimension above `k`, then a sum of `J`
pullbacks of it has none of dimension above `J k`.
-/

open Finset ComplexConjugate Module

@[expose] public noncomputable section
namespace TruthMines.Results.NeumannSlicing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A finite dimensional subspace on which the real function `q` is negative away from
zero. -/
def Negative (q : V → ℝ) (S : Submodule ℂ V) : Prop :=
  FiniteDimensional ℂ S ∧ ∀ v ∈ S, v ≠ 0 → q v < 0

private lemma form_add (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ x y, conj (B x y) = B y x)
    {s v : V} (h : B s v = 0) (z : ℂ) :
    (B (s + z • v) (s + z • v)).re = (B s s).re + ‖z‖^2 * (B v v).re := by
  have h' : B v s = 0 := by rw [← hB, h, map_zero]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    smul_eq_mul, h, h', mul_zero, add_zero, zero_add, Complex.add_re]
  rw [← mul_assoc, mul_comm z, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

/-- A bound for the index gives finitely many linear conditions which force the form to
be nonnegative. -/
theorem index_conditions (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ x y, conj (B x y) = B y x) {k : ℕ}
    (hk : ∀ S, Negative (fun v => (B v v).re) S → finrank ℂ S ≤ k) :
    ∃ L : V →ₗ[ℂ] (Fin k → ℂ), ∀ v, L v = 0 → 0 ≤ (B v v).re := by
  classical
  let p : ℕ → Prop := fun n => ∃ S, Negative (fun v => (B v v).re) S ∧ finrank ℂ S = n
  have h0 : p 0 := ⟨⊥, ⟨inferInstance, fun v hv h => absurd ((Submodule.mem_bot ℂ).mp hv) h⟩,
    finrank_bot ℂ V⟩
  obtain ⟨S, hS, hn⟩ := Nat.findGreatest_spec (P := p) (Nat.zero_le k) h0
  have := hS.1
  let b := finBasis ℂ S
  let L : V →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i =>
    if h : i.1 < finrank ℂ S then B (b ⟨i, h⟩ : V) else 0
  refine ⟨L, fun v hv => ?_⟩
  by_contra hneg
  push Not at hneg
  have hb (i : Fin (finrank ℂ S)) : B (b i : V) v = 0 := by
    have h := congrFun hv ⟨i, i.2.trans_le (hk S hS)⟩
    simpa [L] using h
  have hs (s : V) (h : s ∈ S) : B s v = 0 := by
    have he : s = ∑ i, b.repr ⟨s, h⟩ i • (b i : V) := by
      have := congrArg (S.subtype) (b.sum_repr ⟨s, h⟩)
      rw [map_sum] at this
      exact this.symm
    rw [he]
    simp [hb]
  have hvS : v ∉ S := fun h => by rw [hs v h] at hneg; simp at hneg
  have hv0 : v ≠ 0 := fun h => hvS (h ▸ S.zero_mem)
  have hneg' : Negative (fun v => (B v v).re) (S ⊔ Submodule.span ℂ {v}) := by
    refine ⟨inferInstance, fun w hw hw0 => ?_⟩
    obtain ⟨s, h, t, ht, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp ht
    change (B _ _).re < 0
    rw [form_add B hB (hs s h)]
    by_cases hz : z = 0
    · subst hz
      have : s ≠ 0 := by simpa using hw0
      simpa using hS.2 s h this
    · have h1 : (B s s).re ≤ 0 := by
        by_cases h0 : s = 0
        · simp [h0]
        · exact (hS.2 s h h0).le
      have : 0 < ‖z‖^2 := by positivity
      nlinarith
  have hd : finrank ℂ ↥(S ⊔ Submodule.span ℂ {v}) = finrank ℂ S + 1 := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span ℂ {v})
    have hi : S ⊓ Submodule.span ℂ {v} = ⊥ := by
      rw [← disjoint_iff]
      exact (Submodule.disjoint_span_singleton' hv0).mpr hvS
    rw [hi, finrank_bot, finrank_span_singleton hv0] at h
    omega
  have hle := Nat.le_findGreatest (P := p) (hk _ hneg') ⟨_, hneg', rfl⟩
  omega

theorem copies_index (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : ∀ x y, conj (B x y) = B y x) {k : ℕ}
    (hk : ∀ S, Negative (fun v => (B v v).re) S → finrank ℂ S ≤ k) {J : ℕ}
    (σ : ℕ → V →ₗ[ℂ] V) {S : Submodule ℂ V}
    (hS : Negative (fun v => ∑ c ∈ range J, (B (σ c v) (σ c v)).re) S) :
    finrank ℂ S ≤ J * k := by
  obtain ⟨L, hL⟩ := index_conditions B hB hk
  have := hS.1
  let F : S →ₗ[ℂ] (Fin J → Fin k → ℂ) := LinearMap.pi fun c => (L ∘ₗ σ c) ∘ₗ S.subtype
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra h0
    have hneg := hS.2 v v.2 (by simpa using h0)
    refine absurd hneg (not_lt.mpr (sum_nonneg fun c hc => hL _ ?_))
    exact congrFun hv ⟨c, mem_range.mp hc⟩
  refine (LinearMap.finrank_le_finrank_of_injective hF).trans_eq ?_
  rw [finrank_pi_fintype]
  simp

end TruthMines.Results.NeumannSlicing
