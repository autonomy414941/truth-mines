module

public import TruthMines.Results.LefschetzPrimitiveLifting.Radical
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-!
# Primary summands and the rational sign of a trace

The stable-power argument also constructs primary projectors. For an
operator with rational spectrum the trace of its square is a sum of
rational squares, strictly positive unless the operator is nilpotent.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.LefschetzPrimitiveLifting
noncomputable section

open LinearMap Module Polynomial

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

omit [CharZero K] in
theorem trace_projection {p : End K V} (hp : IsIdempotentElem p) :
    trace K V p = (finrank K p.range : K) := by
  have h : IsProj p.range p := by
    refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
    rintro x ⟨y, rfl⟩
    exact LinearMap.congr_fun hp y
  exact h.trace

omit [CharZero K] in
theorem eigen_projection (D : Subalgebra K (End K V)) {u : End K V} (hu : u ∈ D)
    {c : K} (hc : u.HasEigenvalue c) :
    ∃ p ∈ D, IsIdempotentElem p ∧ p ≠ 0 ∧ IsNilpotent (u*p - c • p) := by
  let a := u - c • (1 : End K V)
  let B := Algebra.adjoin K {a}
  have hle : B ≤ D := Algebra.adjoin_le (Set.singleton_subset_iff.mpr <|
    D.sub_mem hu (D.smul_mem D.one_mem c))
  let x : B := ⟨a, Algebra.self_mem_adjoin_singleton K a⟩
  obtain ⟨n, b, hn, hb⟩ := stablePower K x
  let p : B := 1 - b*x^n
  have hi : IsIdempotentElem p := by
    apply IsIdempotentElem.one_sub
    show b * x ^ n * (b * x ^ n) = b * x ^ n
    rw [← mul_assoc, mul_assoc b (x ^ n), mul_comm (x ^ n) b, mul_assoc, mul_assoc, hb]
  have hn' : IsNilpotent (x*p) := by
    refine ⟨n, ?_⟩
    rw [mul_pow, hi.pow_eq hn.ne', mul_comm, show p = 1 - b*x^n from rfl,
      sub_mul, one_mul, mul_assoc, hb, sub_self]
  refine ⟨p.val, hle p.property, hi.map B.val, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have ha : a v = 0 := by
      rw [show a = u - c • (1 : End K V) from rfl, LinearMap.sub_apply, hv.apply_eq_smul,
        LinearMap.smul_apply, Module.End.one_apply, sub_self]
    intro h0
    have he := LinearMap.congr_fun h0 v
    change (B.val (1-b*x^n)) v = (0 : End K V) v at he
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [map_sub, map_one, map_mul, map_pow, pow_succ, LinearMap.sub_apply, Module.End.one_apply,
      Module.End.mul_apply, Module.End.mul_apply, show B.val x = a from rfl, ha,
      map_zero, map_zero, sub_zero, LinearMap.zero_apply] at he
    exact hv.2 he
  · have ham := hn'.map B.val
    rw [map_mul, show B.val x = u - c • (1 : End K V) from rfl, sub_mul,
      smul_mul_assoc, one_mul] at ham
    exact ham

theorem rational_sum_nonneg (s : Multiset K)
    (hs : ∀ x ∈ s, ∃ q : ℚ, 0 ≤ q ∧ x = (q : K)) :
    ∃ q : ℚ, 0 ≤ q ∧ s.sum = (q : K) ∧ (q = 0 → ∀ x ∈ s, x = 0) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, le_rfl, by simp, by simp⟩
  | @cons a s ih =>
    obtain ⟨p, hp, rfl⟩ := hs a (Multiset.mem_cons_self _ _)
    obtain ⟨q, hq, he, hq0⟩ := ih (fun x hx => hs x <| Multiset.mem_cons_of_mem hx)
    refine ⟨p+q, add_nonneg hp hq, by rw [Multiset.sum_cons, he, Rat.cast_add], ?_⟩
    intro hz b hb
    obtain ⟨hp0, hq'⟩ := (add_eq_zero_iff_of_nonneg hp hq).mp hz
    rcases Multiset.mem_cons.mp hb with rfl | hb
    · rw [hp0, Rat.cast_zero]
    exact hq0 hq' b hb

/-- Rationality of every eigenvalue suffices. There is no ordering on K. -/
theorem positive_trace_square [IsAlgClosed K] {z : End K V} (hn : ¬ IsNilpotent z)
    (he : ∀ t : K, z.HasEigenvalue t → ∃ q : ℚ, t = (q : K)) :
    ∃ q : ℚ, 0 < q ∧ trace K V (z*z) = (q : K) := by
  let u := z^2
  have hs := IsAlgClosed.splits u.charpoly
  obtain ⟨q, hq, heq, hzero⟩ := rational_sum_nonneg u.charpoly.roots (by
    intro c hc
    have hsp := (u.mem_spectrum_iff_isRoot_charpoly c).mpr ((mem_roots u.charpoly_monic.ne_zero).mp hc)
    change c ∈ spectrum K (z^2) at hsp
    rw [spectrum.map_pow_of_pos z (by decide : 0 < 2)] at hsp
    obtain ⟨t, ht, rfl⟩ := hsp
    obtain ⟨r, rfl⟩ := he t (End.hasEigenvalue_iff_mem_spectrum.mpr ht)
    exact ⟨r^2, sq_nonneg _, by rw [Rat.cast_pow]⟩)
  refine ⟨q, hq.lt_of_ne ?_, ?_⟩
  · intro h
    have hnil : IsNilpotent u := by
      apply (LinearMap.isNilpotent_iff_charpoly u).mpr
      rw [hs.eq_prod_roots_of_monic u.charpoly_monic,
        Multiset.eq_replicate_of_mem (hzero h.symm), ← hs.natDegree_eq_card_roots,
        LinearMap.charpoly_natDegree]
      simp
    exact hn (IsNilpotent.of_pow (m := 2) hnil)
  · rw [← pow_two]
    exact (End.trace_eq_sum_roots_charpoly_of_splits hs).trans heq

end
end TruthMines.Results.LefschetzPrimitiveLifting
