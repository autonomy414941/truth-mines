module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Projective tests and horizontal components

Over a prime of a local ring we dominate the image by a valuation
ring. The finitely many images of the equations can then be divided
by one of them. At least one normalized coordinate is a unit.
This detects radicals, without any assumption that the ring is reduced,
complete, equicharacteristic or excellent.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open IsLocalRing
universe u

variable {ι δ : Type*} {A : Type u} [CommRing A]

/-- Ideal of a vector of functions. -/
def equations (a : ι → A) : Ideal A := Ideal.span (Set.range a)

theorem equations_le {a : ι → A} {I : Ideal A} : equations a ≤ I ↔ ∀ i, a i ∈ I :=
  Ideal.span_le.trans Set.range_subset_iff

variable [Fintype ι]

/-- Linear combinations of the equations, with coefficients allowed
to vary over the local base. -/
def project (p : δ → ι → A) (a : ι → A) : δ → A := fun j => ∑ i, p j i * a i

theorem project_le (p : δ → ι → A) (a : ι → A) : equations (project p a) ≤ equations a :=
  equations_le.mpr fun _ => (equations a).sum_mem fun i _ =>
    Ideal.mul_mem_left _ _ (equations_le.mp le_rfl i)

omit [Fintype ι] in
private theorem minimum_dvd {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]
    (x : ι → V) (s : Finset ι) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, x i ∣ x j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s _ ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨j, hj, hd⟩ := ih h
    rcases ValuationRing.dvd_total (x i) (x j) with hi | hi
    · refine ⟨i, Finset.mem_insert_self _ _, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact dvd_refl _
      · exact hi.trans (hd k hk)
    · refine ⟨j, Finset.mem_insert_of_mem hj, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hi
      · exact hd k hk

variable [IsLocalRing A]

/-- A projective test for replacing a family of equations by fewer
linear combinations, up to radical. We will derive the test from
the Chern identities on the closed fibre. -/
theorem radical_projection (p : δ → ι → A) (a : ι → A)
    (h : ∀ (V : Type u) [CommRing V] [IsDomain V] [IsLocalRing V]
      (g : A →+* V), IsLocalHom g → ∀ s : V, s ≠ 0 → ∀ y : ι → V,
      (∀ i, g (a i) = s * y i) → (∀ j, ∑ i, g (p j i) * y i = 0) →
      ∀ i, y i ∈ maximalIdeal V) :
    (equations a).radical = (equations (project p a)).radical := by
  refine le_antisymm ?_ (Ideal.radical_mono (project_le p a))
  rw [Ideal.radical_eq_sInf (equations (project p a))]
  apply le_sInf
  rintro P ⟨hp, hprime⟩
  suffices ha : equations a ≤ P by
    exact (Ideal.radical_mono ha).trans_eq hprime.radical
  let K := FractionRing (A ⧸ P)
  let f : A →+* K := (algebraMap (A ⧸ P) K).comp (Ideal.Quotient.mk P)
  obtain ⟨V, hV, hl⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : A →+* V := f.codRestrict V.toSubring hV
  have hg (x : A) : g x = 0 ↔ x ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hx
      apply IsFractionRing.injective (A ⧸ P) K
      rw [map_zero]
      exact congrArg (fun y : V => (y : K)) hx
    · intro hx
      apply Subtype.ext
      change algebraMap (A ⧸ P) K (Ideal.Quotient.mk P x) = 0
      rw [hx, map_zero]
  refine equations_le.mpr fun i => (hg _).mp ?_
  by_contra hi
  obtain ⟨k, _, hk⟩ := minimum_dvd (fun l => g (a l)) Finset.univ ⟨i, Finset.mem_univ _⟩
  choose y hy using fun l => hk l (Finset.mem_univ l)
  have hne : g (a k) ≠ 0 := by
    intro he
    exact hi (by rw [hy i, he, zero_mul])
  have hv (j : δ) : ∑ l, g (p j l) * y l = 0 := by
    have e := (hg _).mpr (equations_le.mp hp j)
    rw [project, map_sum] at e
    apply mul_left_cancel₀ hne
    rw [mul_zero, Finset.mul_sum]
    refine Eq.trans ?_ e
    exact Finset.sum_congr rfl fun l _ => by rw [map_mul, hy l, mul_left_comm]
  have hunit : y k = 1 := mul_left_cancel₀ hne ((hy k).symm.trans (mul_one _).symm)
  have hk := h V g hl _ hne y hy hv k
  rw [hunit, mem_maximalIdeal] at hk
  exact hk isUnit_one

variable [Fintype δ] [IsNoetherianRing A]

/-- A d-equation reduction cannot cut out just the closed point in
dimension greater than d. Thus an isolated closed fibre on the slice
forces a prime away from the parameter t. -/
theorem horizontal_prime_of_projection (a : ι → A) (t : A) (p : δ → ι → A)
    (hred : (equations a).radical = (equations (project p a)).radical)
    (hiso : (equations a ⊔ Ideal.span {t}).radical = maximalIdeal A)
    (hdim : (Fintype.card δ : ℕ∞) < (maximalIdeal A).height) :
    ∃ P : Ideal A, P.IsPrime ∧ equations a ≤ P ∧ t ∉ P := by
  classical
  by_contra! hn
  have ht : t ∈ (equations a).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    exact fun P hP => hn P hP.2 hP.1
  have hle : maximalIdeal A ≤ (equations a).radical := by
    have he : equations a ⊔ Ideal.span {t} ≤ (equations a).radical :=
      sup_le Ideal.le_radical (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))
    exact hiso.symm.le.trans ((Ideal.radical_mono he).trans_eq (Ideal.radical_idem _))
  have hqa : equations a ≤ maximalIdeal A :=
    le_sup_left.trans (Ideal.le_radical.trans_eq hiso)
  let s := Finset.univ.image (project p a)
  have he : Ideal.span (s : Set A) = equations (project p a) := by
    simp [s, equations]
  have hmin : maximalIdeal A ∈ (Ideal.span (s : Set A)).minimalPrimes := by
    rw [he]
    refine ⟨⟨inferInstance, (project_le p a).trans hqa⟩, ?_⟩
    rintro P ⟨hP, hleP⟩ _
    exact (hle.trans_eq hred).trans ((Ideal.radical_mono hleP).trans_eq hP.radical)
  have hcard : s.card ≤ Fintype.card δ := Finset.card_image_le
  exact hdim.not_ge ((Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin).trans
    (by exact_mod_cast hcard))

end TruthMines.HodgeChernLifting
