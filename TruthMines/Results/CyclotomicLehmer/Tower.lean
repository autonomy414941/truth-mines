module

public import TruthMines.Results.CyclotomicLehmer.Fields

/-!
# Stabilizers along the cyclotomic tower

An automorphism fixing the bottom two levels and moving a p-power
root provides a stabilizer at each subsequent step. The two-level
condition includes the prime two.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

variable {F : Subfield A} {g h : Aut} {t : ℕ} {ζ : A}

lemma fixes_pow (hg : Fixes F g) (i : ℕ) : Fixes F (g^i) := by
  intro a ha
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ,AlgEquiv.mul_apply,hg _ ha,ih]

lemma fixes_symm (hg : Fixes F g) : Fixes F g.symm :=
  fun _ ha ↦ (g.symm_apply_eq).mpr (hg _ ha).symm

lemma fixes_mul (hg : Fixes F g) (hh : Fixes F h) : Fixes F (g*h) :=
  fun a ha ↦ by rw [AlgEquiv.mul_apply,hh a ha,hg a ha]

lemma fixes_le {E : Subfield A} (h : E ≤ F) (hg : Fixes F g) : Fixes E g :=
  fun _ ha ↦ hg _ (h ha)

lemma fixes_level (hg : Fixes (base p) g) (hζ : IsPrimitiveRoot ζ (p.val^t))
    (he : g ζ = ζ) : Fixes (level p t) g :=
  eq_on_level g.toRingHom (RingHom.id _) hg hζ he

private lemma pow_act {a : A} (ha : a ≠ 0) (h : g (g a/a) = g a/a) (i : ℕ) :
    (g^i) a = (g a/a)^i * a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,h,pow_succ,mul_assoc,div_mul_cancel₀ _ ha]

private lemma shift {r : ℕ} (hg : Fixes (level p t) g)
    (hζ : IsPrimitiveRoot ζ (p.val^(t+r))) : (g ζ/ζ)^(p.val^r) = 1 := by
  have he := hζ.pow (pow_pos p.property.pos _) (show p.val^(t+r) = p.val^r * p.val^t by
    rw [pow_add,mul_comm])
  rw [div_pow,← map_pow,hg _ (root_mem_level he.pow_eq_one),
    div_self (he.ne_zero (pow_pos p.property.pos _).ne')]

private def Moves (p : Nat.Primes) (t : ℕ) (x : A) :=
  ∃ g : Aut, g x = x ∧ Fixes (level p t) g ∧ ¬Fixes (level p (t+1)) g

private lemma next_move (ht : 2 ≤ t) (h : Moves p t x) : Moves p (t+1) x := by
  obtain ⟨g,hx,hg,hn⟩ := h
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A (p.val^(t+2))
  have hζ' := hζ.pow (pow_pos p.property.pos _)
    (show p.val^(t+2) = p.val * p.val^(t+1) from pow_succ' _ _)
  have hz := hζ.ne_zero (pow_pos p.property.pos _).ne'
  have hu := shift hg hζ
  have hm := hg _ (level_mono p ht (root_mem_level hu))
  have he : (g^p.val) ζ = (g ζ/ζ)^p.val * ζ := pow_act hz hm _
  have hb := fixes_le (base_le p t) hg
  refine ⟨g^p.val,?_,fixes_level (fixes_pow hb _) hζ' ?_,?_⟩
  · have H (i : ℕ) : (g^i) x = x := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ,AlgEquiv.mul_apply,hx,ih]
    exact H _
  · rw [map_pow,he,mul_pow,← pow_mul,← sq,hu,one_mul]
  · intro H
    have hh := H ζ (root_mem_level hζ.pow_eq_one)
    rw [he,mul_eq_right₀ hz,div_pow,div_eq_one_iff_eq (pow_ne_zero _ hz)] at hh
    exact hn (fixes_level hb hζ' (by rwa [map_pow]))

private lemma find_move (ht : 2 ≤ t) (hx : g x = x) (hb : Fixes (level p 2) g)
    (hn : ¬ Fixes (level p (t+1)) g) : Moves p t x := by
  induction t,ht using Nat.le_induction with
  | base => exact ⟨g,hx,hb,hn⟩
  | succ t ht ih =>
    by_cases h : Fixes (level p (t+1)) g
    · exact ⟨g,hx,h,hn⟩
    exact next_move ht (ih h)


private lemma orbit_step (ht : 2 ≤ t) (h : Moves p t x) :
    orbit (level p t) x ⊆ orbit (level p (t+1)) x := by
  obtain ⟨g,hx,hg,hn⟩ := h
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A (p.val^(t+1))
  have hz := hζ.ne_zero (pow_pos p.property.pos _).ne'
  have hu := shift hg hζ
  have hm := hg _ (level_mono p (by omega : 1 ≤ t) (root_mem_level hu))
  have hr : IsPrimitiveRoot (g ζ/ζ) p.val := by
    rw [IsPrimitiveRoot.iff_orderOf]
    rw [pow_one] at hu
    rcases (Nat.dvd_prime p.property).mp (orderOf_dvd_of_pow_eq_one hu) with he|he
    · have he' := pow_orderOf_eq_one (g ζ/ζ)
      rw [he,pow_one,div_eq_one_iff_eq hz] at he'
      exact (hn (fixes_level (fixes_le (base_le p t) hg) hζ he')).elim
    exact he
  intro y hy
  obtain ⟨σ,hσ,rfl⟩ := get_aut hy
  have hv := shift (fixes_symm hσ) hζ
  rw [pow_one] at hv
  obtain ⟨i,_,hi⟩ := hr.eq_pow_of_pow_eq_one hv
  have hfix : Fixes (level p (t+1)) (σ * g^i) := by
    refine fixes_level (fixes_le (base_le p t) (fixes_mul hσ (fixes_pow hg _))) hζ ?_
    rw [AlgEquiv.mul_apply,pow_act hz hm,hi,div_mul_cancel₀ _ hz,AlgEquiv.apply_symm_apply]
  have H := orbit_of_fixes hfix x
  have hh (j : ℕ) : (g^j) x = x := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,AlgEquiv.mul_apply,hx,ih]
  rwa [AlgEquiv.mul_apply,hh] at H

/-- An automorphism fixing the point but moving the next level
prevents any further shrinkage of its orbit. -/
theorem stable_orbit (ht : 2 ≤ t) (hx : g x = x) (hb : Fixes (level p 2) g)
    (hn : ¬ Fixes (level p (t+1)) g) {s : ℕ} (hs : t ≤ s) :
    orbit (level p t) x ⊆ orbit (level p s) x := by
  induction s,hs using Nat.le_induction with
  | base => exact Subset.rfl
  | succ s hs ih =>
    exact ih.trans (orbit_step (ht.trans hs)
      (find_move (ht.trans hs) hx hb (fun h ↦ hn (fixes_le (level_mono p (by omega)) h))))

end TruthMines.Results.CyclotomicLehmer
