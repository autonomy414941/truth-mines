module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Join

/-!
# Additive matching on the annulus

No boundary summability is assumed. The two-circle norm estimate
makes the range closed, so polynomial solutions suffice.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def L : Subalgebra ℂ C(Band,ℂ) := (Algebra.adjoin ℂ {p,q}).topologicalClosure

theorem L_closed : IsClosed (L : Set C(Band,ℂ)) :=
  (Algebra.adjoin ℂ {p,q}).isClosed_topologicalClosure

instance : CompleteSpace L := L_closed.completeSpace_coe

theorem p_mem : p ∈ L := Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (by simp))
theorem q_mem : q ∈ L := Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (by simp))

theorem compose_mem (w : C(Band,D)) (hw : coord.comp w ∈ L) (f : A) :
    f.val.comp w ∈ L := by
  let h := ContinuousMap.compRightAlgHom ℂ ℂ w
  have H : A ≤ L.comap h := by
    apply Subalgebra.topologicalClosure_minimal
    · rw [Poly,Algebra.adjoin_le_iff]
      exact Set.singleton_subset_iff.mpr hw
    · exact L_closed.preimage (ContinuousMap.compCLM ℂ ℂ w).continuous
  exact H f.property

theorem left_mem (f : A) : atLeft f ∈ L := compose_mem left p_mem f
theorem right_mem (f : A) : atRight f ∈ L := compose_mem right q_mem f
theorem join_mem (x : A × A) : join x ∈ L :=
  L.add_mem (left_mem x.1) (L.mul_mem q_mem (right_mem x.2))

def monomials : Set C(Band,ℂ) := {f | ∃ n : ℕ, f = p^n ∨ f = q^n}
def M := Submodule.span ℂ monomials

theorem p_power (n : ℕ) : p^n ∈ M := Submodule.subset_span ⟨n,.inl rfl⟩
theorem q_power (n : ℕ) : q^n ∈ M := Submodule.subset_span ⟨n,.inr rfl⟩

theorem monomial_range : M ≤ join.toLinearMap.range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨n,rfl|rfl⟩
  · refine ⟨(Z^n,0),?_⟩
    ext x
    change join (Z^n,0) x = _
    rw [join_val]
    change p x ^ n + q x * 0 = p x ^ n
    ring
  · cases n with
    | zero =>
      refine ⟨(1,0),?_⟩
      ext x
      change join (1,0) x = _
      rw [join_val,pow_zero]
      change 1 + q x * 0 = 1
      ring
    | succ n =>
      refine ⟨(0,Z^n),?_⟩
      ext x
      change join (0,Z^n) x = _
      rw [join_val,pow_succ']
      change 0 + q x * q x ^ n = q x * q x ^ n
      ring

theorem stable_powers {x y : C(Band,ℂ)} (hx : ∀ n : ℕ, x^n ∈ M)
    (hy : ∀ n : ℕ, y^n ∈ M) (he : ∀ z, x z * y z = 1/4) {n : ℕ} :
    x*y^n ∈ M := by
  cases n with
  | zero => simpa using hx 1
  | succ n =>
    have hh : x * y^(n+1) = ((1:ℂ)/4) • y^n := by
      rw [pow_succ',← mul_assoc]
      ext z
      simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,he]
    rw [hh]
    exact M.smul_mem _ (hy n)

theorem stable_var {x : C(Band,ℂ)} (h : x ∈ ({p,q} : Set C(Band,ℂ))) :
    ∀ y ∈ M, x*y ∈ M := by
  intro y hy
  change y ∈ Submodule.span ℂ monomials at hy
  induction hy using Submodule.span_induction with
  | mem y h' =>
    rcases h' with ⟨n,rfl|rfl⟩ <;> rcases h with rfl|h
    · rw [← pow_succ']; exact p_power _
    · rw [mem_singleton_iff] at h
      subst x
      exact stable_powers q_power p_power fun z => (mul_comm _ _).trans (relation z)
    · exact stable_powers p_power q_power relation
    · rw [mem_singleton_iff] at h
      subst x
      rw [← pow_succ']; exact q_power _
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact M.add_mem hf hg
  | smul z f _ hf => rw [mul_smul_comm]; exact M.smul_mem _ hf

theorem stable_adjoin {x : C(Band,ℂ)} (h : x ∈ Algebra.adjoin ℂ ({p,q} : Set C(Band,ℂ))) :
    ∀ y ∈ M, x*y ∈ M := by
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact stable_var hx
  | algebraMap r =>
    intro y hy
    rw [← Algebra.smul_def]
    exact M.smul_mem r hy
  | add f g _ _ hf hg =>
    intro y hy
    rw [add_mul]
    exact M.add_mem (hf _ hy) (hg _ hy)
  | mul f g _ _ hf hg =>
    intro y hy
    rw [mul_assoc]
    exact hf _ (hg _ hy)

theorem band_range {x : C(Band,ℂ)} (h : x ∈ L) : x ∈ Set.range join := by
  apply closure_minimal _ join_closed h
  intro y hy
  apply monomial_range
  simpa only [mul_one] using stable_adjoin hy 1 (by simpa using p_power 0)

def addParts : A × A →L[ℂ] L := join.codRestrict L.toSubmodule join_mem

theorem addParts_bijective : Function.Bijective addParts := by
  refine ⟨fun x y h => join_lower.injective (congrArg Subtype.val h),?_⟩
  intro x
  obtain ⟨y,hy⟩ := band_range x.property
  exact ⟨y,Subtype.ext hy⟩

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
