module

public import TruthMines.Results.LacunarySeries.Substitution

/-!
# Detecting polynomial relations with isolated coefficients

If the label set accumulates at zero, interpolate in the last label of
each squarefree monomial. If the set has a least label, that label by
itself remains isolated in every degree. Its image is transcendental
over the constant field, allowing one to read off all first derivatives
of a relation.
-/

public section
noncomputable section

namespace TruthMines.LacunarySeries

open MvPolynomial
open scoped Classical

variable {κ R L A : Type} [Fintype κ] [CommRing R] [Field L] [Field A]
  {ord : κ → ℕ} {M : ℝ → L} {E : Set ℝ} {ρ : ℝ}

private theorem read_coefficients (ho : Function.Injective ord) (c : κ → L)
    (h : ∑ i, Polynomial.C (c i) * Polynomial.X ^ ord i = 0) : ∀ i, c i = 0 := by
  intro i
  have he := congrArg (fun p : Polynomial L => p.coeff (ord i)) h
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, ho.eq_iff] using he

private theorem interpolate {T : Set ℝ} (ho : Function.Injective ord)
    (ht : T.Infinite) (hi : Set.InjOn M T) (c : κ → L)
    (h : ∀ r ∈ T, ∑ i, M r ^ ord i * c i = 0) : ∀ i, c i = 0 := by
  apply read_coefficients ho
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (ht.image hi).mono ?_
  rintro _ ⟨r, hr, rfl⟩
  change Polynomial.eval (M r) _ = 0
  rw [Polynomial.eval_finsetSum]
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    mul_comm] using h r hr

private theorem lower {d : ℕ} {φ : R →+* L} {y : κ → L} {p : MvPolynomial κ R}
    (ho : Function.Injective ord) (g : Gaps E ρ) (hi : Set.InjOn M E)
    (hacc : ∀ ε : ℝ, 0 < ε → ∃ r ∈ E, r < ε)
    (h : ∀ B, Isolated E (d + 1) B → Vanishes φ y (fun r i => M r ^ ord i) p B)
    (i : κ) (B : Multiset ℝ) (hb : Isolated E d B) :
    Vanishes φ y (fun r j => M r ^ ord j) (pderiv i p) B := by
  let T := {r | Isolated E (d + 1) (r ::ₘ B)}
  have ht : T.Infinite := hb.infinite_extensions g hacc
  have ht' : T ⊆ E := fun r hr =>
    Isolated.mem hr r (Multiset.mem_cons_self _ _)
  have hs (r : ℝ) : B ⊆ r ::ₘ B := fun _ ha => Multiset.mem_cons_of_mem ha
  obtain ⟨a, ha⟩ := ht.nonempty
  obtain ⟨Y, hY, -⟩ := h _ ha
  have hy := hY.subset (hs a)
  refine ⟨Y, hy, interpolate ho ht (hi.mono ht')
    (fun j => (substLabels φ Y (pderiv j p)).coeff B.toFinsupp) ?_ i⟩
  intro r hr
  obtain ⟨Z, hz, he⟩ := h _ hr
  rw [hz.peel (Multiset.nodup_cons.mp (Isolated.nodup hr)).1] at he
  refine Eq.trans ?_ he
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (M r ^ ord j * ·) (Directions.congr hb.nodup hy (hz.subset (hs r)) φ (pderiv j p))

omit [Fintype κ] in
theorem partial_degree_le (p : MvPolynomial κ R) (i : κ) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  apply Finset.sup_le
  intro n hn
  rw [mem_support_iff, coeff_pderiv] at hn
  have hh : Finsupp.degree (n + Finsupp.single i 1) ≤ p.totalDegree :=
    le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hn))
  rw [map_add, Finsupp.degree_single] at hh
  change Finsupp.degree n ≤ p.totalDegree - 1
  omega

omit [Fintype κ] in
theorem partial_witness [IsDomain R] [CharZero R] {p : MvPolynomial κ R}
    {m : κ →₀ ℕ} {i : κ} (hm : m ∈ p.support) (hi : i ∈ m.support) :
    ∃ l ∈ (pderiv i p).support, l + Finsupp.single i 1 = m := by
  let l := m - Finsupp.single i 1
  have hl : l + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))
  have hs : l ∈ (pderiv i p).support := by
    rw [mem_support_iff, coeff_pderiv, hl, ← Nat.cast_add_one]
    exact mul_ne_zero (mem_support_iff.mp hm) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  exact ⟨l, hs, hl⟩

omit [Fintype κ] in
private theorem exists_partial [IsDomain R] [CharZero R] {p : MvPolynomial κ R} {d : ℕ}
    (hd : p.totalDegree = d + 1) :
    ∃ i, pderiv i p ≠ 0 ∧ (pderiv i p).totalDegree = d := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hd
  obtain ⟨m, hm, hdeg⟩ := Finset.exists_mem_eq_sup p.support
    (support_nonempty.mpr hp) Finsupp.degree
  change p.totalDegree = Finsupp.degree m at hdeg
  have hne : m ≠ 0 := by
    intro he
    rw [he, map_zero, hd] at hdeg
    omega
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨l, hs, hl⟩ := partial_witness hm hi
  refine ⟨i, support_nonempty.mp ⟨l, hs⟩, le_antisymm ?_ ?_⟩
  · simpa only [hd, Nat.add_sub_cancel] using partial_degree_le p i
  · rw [← hl, map_add, Finsupp.degree_single, hd] at hdeg
    rw [Nat.succ.inj hdeg]
    exact le_totalDegree hs

private theorem no_relation [IsDomain R] [CharZero R] {φ : R →+* L} {y : κ → L}
    (ho : Function.Injective ord) (g : Gaps E ρ) (hi : Set.InjOn M E)
    (hacc : ∀ ε : ℝ, 0 < ε → ∃ r ∈ E, r < ε) (hf : Function.Injective φ)
    (p : MvPolynomial κ R) (h : ∀ B,
      Isolated E p.totalDegree B → Vanishes φ y (fun r i => M r ^ ord i) p B) :
    p = 0 := by
  induction hd : p.totalDegree generalizing p with
  | zero =>
    obtain ⟨Y, hY, he⟩ := h _ (hd.symm ▸ isolated_zero E)
    rw [Multiset.toFinsupp_zero, hY.zero] at he
    have hc := totalDegree_eq_zero_iff_eq_C.mp hd
    rw [hc, eval₂Hom_C] at he
    rw [hc, (hf (he.trans (map_zero φ).symm) : p.coeff 0 = 0), map_zero]
  | succ d ih =>
    obtain ⟨i, hn, hi'⟩ := exists_partial hd
    rw [hd] at h
    exact (hn (ih _ (by rw [hi']; exact lower ho g hi hacc h i) hi')).elim

variable [Algebra A L] [Algebra R A]

omit [Fintype κ] in
private theorem lift_eval (y : κ → A) (p : MvPolynomial κ R) :
    eval₂Hom ((algebraMap A L).comp (algebraMap R A))
        (fun i => algebraMap A L (y i)) p =
      algebraMap A L (aeval y p) := by
  have he : eval₂Hom ((algebraMap A L).comp (algebraMap R A))
      (fun i => algebraMap A L (y i)) = (algebraMap A L).comp (aeval y).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> simp
  exact DFunLike.congr_fun he p

private theorem read_least {r : ℝ} {y : κ → A} {p : MvPolynomial κ R}
    (ho : Function.Injective ord) (hr : Transcendental A (M r))
    (h : Vanishes ((algebraMap A L).comp (algebraMap R A))
      (fun i => algebraMap A L (y i)) (fun s i => M s ^ ord i) p {r}) :
    ∀ i, aeval y (pderiv i p) = 0 := by
  obtain ⟨Y, hY, he⟩ := h
  change Directions _ _ (r ::ₘ 0) _ at hY
  change (substLabels _ _ _).coeff (r ::ₘ 0).toFinsupp = 0 at he
  rw [hY.peel (by simp)] at he
  simp only [Multiset.toFinsupp_zero, hY.zero, lift_eval] at he
  apply read_coefficients ho
  apply transcendental_iff.mp hr
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  simpa only [mul_comm] using he

/-- Algebraic independence follows if every relation loses its isolated
squarefree coefficients upon substitution of the indicated directions. -/
theorem independence_of_isolated [IsDomain R] [CharZero R] (y : κ → A)
    (hf : Function.Injective (algebraMap R A)) (ho : Function.Injective ord)
    (g : Gaps E ρ) (hne : E.Nonempty) (hi : Set.InjOn M E)
    (ht : ∀ r ∈ E, Transcendental A (M r))
    (h : ∀ p : MvPolynomial κ R, aeval y p = 0 →
      ∀ B, Isolated E p.totalDegree B →
        Vanishes ((algebraMap A L).comp (algebraMap R A))
          (fun i => algebraMap A L (y i)) (fun s i => M s ^ ord i) p B) :
    AlgebraicIndependent R y := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  rcases g.least_or_accumulates hne with ⟨r, hr, hmin⟩ | hacc
  · induction hd : p.totalDegree generalizing p with
    | zero =>
      have hc := totalDegree_eq_zero_iff_eq_C.mp hd
      rw [hc, aeval_C] at hp
      rw [hc, (hf (hp.trans (map_zero _).symm) : p.coeff 0 = 0), map_zero]
    | succ d ih =>
      have hv := h p hp _ (isolated_least g hr hmin (by omega))
      obtain ⟨i, hn, hi'⟩ := exists_partial hd
      exact (hn (ih _ (read_least ho (ht r hr) hv i) hi')).elim
  · exact no_relation (φ := (algebraMap A L).comp (algebraMap R A))
      ho g hi hacc ((algebraMap A L).injective.comp hf) p (h p hp)

end TruthMines.LacunarySeries
