module

public import TruthMines.Core.NumberTheory.TotallyPadic.Orbit
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The cyclotomic compositum and its p-power filtration
-/

@[expose] public noncomputable section

namespace TruthMines.CyclotomicLehmer

open Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

/-- Adjoin all roots of unity of order prime to p. -/
def base (p : Nat.Primes) : Subfield A :=
  totallyPadic p ⊔ Subfield.closure {z : A | ∃ n : ℕ, ¬p.val ∣ n ∧ z^n = 1}

/-- The field at conductor dividing p^t over the unramified base. -/
def level (p : Nat.Primes) (t : ℕ) : Subfield A :=
  base p ⊔ Subfield.closure {z : A | z^(p.val^t) = 1}

/-- The compositum of the totally p-adic field and the field of all roots of unity. -/
def compositum (p : Nat.Primes) : Subfield A :=
  totallyPadic p ⊔ Subfield.closure {z : A | ∃ n : ℕ, 0 < n ∧ z^n = 1}

lemma base_le (p : Nat.Primes) (t : ℕ) : base p ≤ level p t := le_sup_left

lemma level_mono (p : Nat.Primes) : Monotone (level p) := by
  intro t u h
  refine sup_le_sup_left (Subfield.closure_mono ?_) _
  intro z hz
  change z^(p.val^u) = 1
  obtain ⟨k,hk⟩ := pow_dvd_pow p.val h
  rw [hk,pow_mul,show z^(p.val^t)=1 from hz,one_pow]

lemma root_mem_level {t : ℕ} (h : x^(p.val^t) = 1) : x ∈ level p t :=
  (le_sup_right : Subfield.closure {z : A | z^(p.val^t) = 1} ≤ level p t)
    (Subfield.subset_closure h)

lemma root_mem_base {n : ℕ} (hn : ¬ p.val ∣ n) (h : x^n = 1) : x ∈ base p :=
  (le_sup_right : Subfield.closure {z : A | ∃ n : ℕ, ¬p.val ∣ n ∧ z^n = 1} ≤ base p)
    (Subfield.subset_closure ⟨n,hn,h⟩)

private lemma split_order {n : ℕ} (hn : 0 < n) (h : x^n = 1) (p : Nat.Primes) :
    ∃ t, x ∈ level p t := by
  have hx : x ≠ 0 := by
    intro he
    rw [he,zero_pow hn.ne'] at h
    exact zero_ne_one h
  obtain ⟨t,m,hm,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p.val p.property.ne_one
  have hcop := (p.property.coprime_iff_not_dvd.mpr hm).pow_left t
  have he := Nat.gcd_eq_gcd_ab (p.val^t) m
  rw [hcop.gcd_eq_one,Nat.cast_one] at he
  refine ⟨t,?_⟩
  have h1 := base_le p t (root_mem_base hm (show (x^(p.val^t))^m=1 by rwa [← pow_mul]))
  have h2 := root_mem_level (p := p) (t := t) (show (x^m)^(p.val^t)=1 by
    rwa [← pow_mul,mul_comm])
  rw [← zpow_one x,he,zpow_add₀ hx,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
  exact (level p t).mul_mem ((level p t).zpow_mem h1 _) ((level p t).zpow_mem h2 _)

theorem compositum_eq (p : Nat.Primes) : compositum p = ⨆ t, level p t := by
  have h : base p ≤ compositum p := by
    refine sup_le_sup_left (Subfield.closure_mono ?_) _
    rintro z ⟨n,hn,hz⟩
    exact ⟨n,Nat.pos_of_ne_zero (fun he ↦ hn (he.symm ▸ dvd_zero _)),hz⟩
  refine le_antisymm (sup_le (le_trans le_sup_left ((base_le p 0).trans (le_iSup _ 0)))
    (Subfield.closure_le.mpr ?_)) (iSup_le fun t ↦ sup_le h (Subfield.closure_le.mpr ?_))
  · rintro z ⟨n,hn,hz⟩
    exact (Subfield.mem_iSup_of_directed (level_mono p).directed_le).mpr (split_order hn hz p)
  · intro z hz
    exact (le_sup_right : Subfield.closure {z : A | ∃ n : ℕ, 0 < n ∧ z^n = 1} ≤ compositum p)
      (Subfield.subset_closure ⟨p.val^t,pow_pos p.property.pos _,hz⟩)

lemma level_le {t : ℕ} {F : Subfield A} (h : base p ≤ F)
    (hx : IsPrimitiveRoot x (p.val^t)) (hxF : x ∈ F) : level p t ≤ F := by
  refine sup_le h (Subfield.closure_le.mpr ?_)
  intro z hz
  obtain ⟨i,_,rfl⟩ := hx.eq_pow_of_pow_eq_one hz
  exact F.pow_mem hxF _

lemma eq_on_level {t : ℕ} {L : Type*} [Field L] (f g : A →+* L)
    (h : ∀ a ∈ base p, f a = g a) (hx : IsPrimitiveRoot x (p.val^t))
    (he : f x = g x) : ∀ a ∈ level p t, f a = g a :=
  fun _ ha ↦ level_le (F := f.eqLocusField g) (fun _ ha ↦ h _ ha) hx he ha

lemma exists_level (p : Nat.Primes) (x : A) :
    ∃ t, degreeOver (level p t) x ≤ degreeOver (compositum p) x := by
  let P := minpoly (compositum p) x
  have he (i : ℕ) : ∃ t, ((P.coeff i) : A) ∈ level p t := by
    rw [← Subfield.mem_iSup_of_directed (level_mono p).directed_le,← compositum_eq]
    exact Subtype.property _
  choose t ht using he
  let m := P.support.sup t
  refine ⟨m,?_⟩
  rw [← card_orbit,← card_orbit]
  apply card_le_card
  intro y hy
  obtain ⟨σ,hσ,rfl⟩ := get_aut hy
  rw [orbit,Multiset.mem_toFinset,mem_aroots]
  refine ⟨minpoly.ne_zero (integral_over _ x),?_⟩
  have hx : aeval x P = 0 := minpoly.aeval _ _
  rw [aeval_def,eval₂_eq_sum] at hx ⊢
  have hh := congrArg σ hx
  simp only [Polynomial.sum,map_sum,map_mul,map_pow,map_zero] at hh
  refine Eq.trans (Finset.sum_congr (show P.support = P.support from rfl) ?_) hh
  intro i hi
  exact congrArg (· * (σ x)^i) (hσ _ (level_mono p (show t i ≤ m from le_sup hi) (ht i))).symm


/-- Forgetting the p-power roots increases degree by at most p^t. -/
theorem degree_base (p : Nat.Primes) (t : ℕ) (x : A) :
    degreeOver (base p) x ≤ degreeOver (level p t) x * p.val^t := by
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A (p.val^t)
  have he (y) (hy : y ∈ orbit (base p) x) :
      ∃ (g : Aut) (i : ℕ), Fixes (base p) g ∧ g x = y ∧ i < p.val^t ∧ g ζ = ζ^i := by
    obtain ⟨g,hg,rfl⟩ := get_aut hy
    obtain ⟨i,hi,hi'⟩ := hζ.eq_pow_of_pow_eq_one (show (g ζ)^(p.val^t)=1 by
      rw [← map_pow,hζ.pow_eq_one,map_one])
    exact ⟨g,i,hg,rfl,hi,hi'.symm⟩
  choose! g f hg using he
  rw [← card_orbit,← card_orbit,← card_range (p.val^t)]
  refine card_le_mul_card_image_of_maps_to (f := f)
    (fun y hy ↦ mem_range.mpr (hg y hy).2.2.1) _ ?_
  intro i _
  by_cases hn : ({a ∈ orbit (base p) x | f a = i}).Nonempty
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨hz,hzi⟩ := mem_filter.mp hz
    refine card_le_card_of_injOn (g z).symm ?_ (g z).symm.injective.injOn
    intro y hy
    obtain ⟨hy,hyi⟩ := mem_filter.mp hy
    have hh := eq_on_level (g y).toRingHom (g z).toRingHom
      (p := p) (fun a ha ↦ ((hg y hy).1 a ha).trans ((hg z hz).1 a ha).symm) hζ
      (show g y ζ = g z ζ by rw [(hg y hy).2.2.2,(hg z hz).2.2.2,hzi,hyi])
    have hf : Fixes (level p t) ((g y).trans (g z).symm) := by
      intro a ha
      change (g z).symm (g y a) = a
      rw [show g y a = g z a from hh _ ha,AlgEquiv.symm_apply_apply]
    have H := orbit_of_fixes hf x
    change (g z).symm (g y x) ∈ orbit (level p t) x at H
    rwa [(hg y hy).2.1] at H
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

end TruthMines.CyclotomicLehmer
