module

public import TruthMines.Core.Algebra.ArtinianMinorEngine.GradedHilbert

/-! # Partial Artinian quotients by pure powers

The common projection onto the allowed monomials, its kernel, and the
Fröberg coefficient formula for partial pure-power complete intersections.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Algebra.ArtinianMinorEngine

open MvPolynomial Module
open scoped BigOperators

noncomputable section

variable (n e : ℕ)

/-- Degree-`j` exponent tuples with `d k < e` on the first `r` variables. -/
def partialArtinianExponents (r j : ℕ) : Finset (Fin n →₀ ℕ) :=
  (exps n j).filter fun d => ∀ k : Fin n, k.1 < r → d k < e

theorem mem_partialArtinianExponents {r j : ℕ} (d : Fin n →₀ ℕ) :
    d ∈ partialArtinianExponents n e r j ↔
      d.degree = j ∧ ∀ k : Fin n, k.1 < r → d k < e := by
  simp [partialArtinianExponents, mem_exps]

/-- Pure powers `(X_0^e, ..., X_{r-1}^e)` for `r ≤ n`. -/
def purePowerForms (K : Type*) [Field K] (r : ℕ) (hr : r ≤ n) :
    Fin r → MvPolynomial (Fin n) K :=
  fun i => (MvPolynomial.X (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin n)) ^ e

theorem purePowerForms_isHomogeneous (K : Type*) [Field K] (r : ℕ) (hr : r ≤ n) :
    ∀ i, (purePowerForms n e K r hr i).IsHomogeneous e :=
  fun i => MvPolynomial.isHomogeneous_X_pow (⟨i.1, lt_of_lt_of_le i.2 hr⟩ : Fin n) e

/-- Coefficient restriction `Piece n K j →ₗ[K] (partialArtinianExponents n e r j → K)`. -/
def partialArtinianProj (K : Type*) [Field K] (r j : ℕ) :
    Piece n K j →ₗ[K] (↥(partialArtinianExponents n e r j) → K) where
  toFun p d := (p : MvPolynomial (Fin n) K).coeff d.1
  map_add' p₁ p₂ := by
    funext d
    exact map_add (MvPolynomial.coeffAddMonoidHom d.1)
      (p₁ : MvPolynomial (Fin n) K) (p₂ : MvPolynomial (Fin n) K)
  map_smul' c p := by funext d; simp

theorem partialArtinianProj_surjective (K : Type*) [Field K] (r j : ℕ) :
    Function.Surjective (partialArtinianProj n e K r j) := by
  intro f
  let poly : MvPolynomial (Fin n) K :=
    ∑ d ∈ (partialArtinianExponents n e r j).attach, MvPolynomial.monomial d.1 (f d)
  have hpoly : poly ∈ MvPolynomial.homogeneousSubmodule (Fin n) K j := by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d _ => ?_
    have hd := (mem_partialArtinianExponents n e d.1).mp d.2
    exact MvPolynomial.isHomogeneous_monomial (f d) hd.1
  refine ⟨⟨poly, hpoly⟩, ?_⟩
  funext d₀
  change poly.coeff d₀.1 = f d₀
  dsimp only [poly]
  rw [MvPolynomial.coeff_sum]
  have hite : ∀ d ∈ (partialArtinianExponents n e r j).attach,
      (MvPolynomial.monomial d.1 (f d)).coeff d₀.1 = if d = d₀ then f d₀ else 0 := by
    intro d _
    rw [MvPolynomial.coeff_monomial]
    by_cases hd : d = d₀
    · subst hd; simp
    · have hne : d.1 ≠ d₀.1 := fun h => hd (Subtype.ext h)
      simp [hd, hne]
  rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' _ d₀]
  have hmem : d₀ ∈ (partialArtinianExponents n e r j).attach := Finset.mem_attach _ d₀
  exact ite_eq_left_of_eq_true _ _ (eq_true hmem)

theorem ker_partialArtinianProj_eq (K : Type*) [Field K] {r : ℕ} (hr : r ≤ n) (j : ℕ) :
    LinearMap.ker (partialArtinianProj n e K r j) =
      part (purePowerForms n e K r hr) j := by
  ext p
  simp only [LinearMap.mem_ker, mem_part]
  constructor
  · intro hker
    have hp_hom : (p : MvPolynomial (Fin n) K).IsHomogeneous j := p.2
    rw [← MvPolynomial.homogeneousComponent_eq_self hp_hom, MvPolynomial.homogeneousComponent_apply]
    refine Ideal.sum_mem _ fun d hd => ?_
    simp only [Finset.mem_filter] at hd
    by_cases hpart : d ∈ partialArtinianExponents n e r j
    · have hzero : (p : MvPolynomial (Fin n) K).coeff d = 0 :=
        congrFun hker ⟨d, hpart⟩
      rw [hzero, map_zero]
      exact Ideal.zero_mem _
    · rw [mem_partialArtinianExponents] at hpart
      have hex : ∃ k : Fin n, k.1 < r ∧ e ≤ d k := by
        by_contra hno
        apply hpart
        refine ⟨hd.2, fun k hkr => ?_⟩
        by_contra hgt
        exact hno ⟨k, hkr, by omega⟩
      rcases hex with ⟨k, hkr, hdk⟩
      let d' : Fin n →₀ ℕ := d - Finsupp.single k e
      have hd'_add : Finsupp.single k e + d' = d := by
        ext i
        simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        by_cases hik : k = i
        · subst hik; simp; omega
        · simp [hik]
      have hfac : MvPolynomial.monomial d ((p : MvPolynomial (Fin n) K).coeff d) =
          MvPolynomial.monomial d' ((p : MvPolynomial (Fin n) K).coeff d) *
            purePowerForms n e K r hr ⟨k.1, hkr⟩ := by
        have hk_eq : (⟨k.1, lt_of_lt_of_le hkr hr⟩ : Fin n) = k := Fin.ext rfl
        simp only [purePowerForms, hk_eq, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, add_comm d' (Finsupp.single k e), hd'_add]
      rw [hfac]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨k.1, hkr⟩, rfl⟩)
  · intro hp
    rw [Ideal.mem_span_range_iff_exists_fun] at hp
    rcases hp with ⟨c, hc⟩
    funext d
    change (p : MvPolynomial (Fin n) K).coeff d.1 = 0
    rw [← hc, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    let ki : Fin n := ⟨i.1, lt_of_lt_of_le i.2 hr⟩
    have hd_le : d.1 ki < e := ((mem_partialArtinianExponents n e d.1).mp d.2).2 ki i.2
    rw [mul_comm (c i)]
    change ((MvPolynomial.X ki ^ e) * c i).coeff d.1 = 0
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    have hnot : ¬ Finsupp.single ki e ≤ d.1 := fun hle => by
      have := hle ki
      simp at this
      omega
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)

theorem finrank_ker_partialArtinianProj (hn : 0 < n) (K : Type*) [Field K] (r j : ℕ) :
    Module.finrank K (LinearMap.ker (partialArtinianProj n e K r j)) +
      (partialArtinianExponents n e r j).card = dim n j := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (partialArtinianProj n e K r j)
  have hsurj : LinearMap.range (partialArtinianProj n e K r j) = ⊤ :=
    LinearMap.range_eq_top.mpr (partialArtinianProj_surjective n e K r j)
  rw [hsurj, finrank_top, Module.finrank_pi, finrank_piece hn] at hrn
  simp only [Fintype.card_coe] at hrn
  omega

theorem hilbert_purePowerForms (hn : 0 < n) (K : Type*) [Field K] {r : ℕ} (hr : r ≤ n) (j : ℕ) :
    hilbert (purePowerForms n e K r hr) j = (partialArtinianExponents n e r j).card := by
  have h1 := hilbert_add_finrank hn (purePowerForms n e K r hr) j
  have h2 := finrank_ker_partialArtinianProj n e hn K r j
  rw [ker_partialArtinianProj_eq n e K hr j] at h2
  omega

theorem card_partialArtinianExponents_eq_froberg (hn : 0 < n) (he : 0 < e) {r : ℕ} (hr : r ≤ n) (j : ℕ) :
    ((partialArtinianExponents n e r j).card : ℤ) = frobergUntruncatedCoeff n e r j := by
  induction r generalizing j with
  | zero =>
    have heq : partialArtinianExponents n e 0 j = exps n j := by
      ext d
      simp [partialArtinianExponents]
    rw [heq, card_exps hn, frobergUntruncatedCoeff_zero he]
  | succ r ih =>
    have hr_lt : r < n := by omega
    let kr : Fin n := ⟨r, hr_lt⟩
    have hsplit :
        (partialArtinianExponents n e r j).card =
          (partialArtinianExponents n e (r + 1) j).card +
            ((partialArtinianExponents n e r j).filter (fun d => e ≤ d kr)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext d
        simp only [Finset.mem_union, Finset.mem_filter, mem_partialArtinianExponents]
        constructor
        · intro hd
          by_cases hle : d kr < e
          · left
            refine ⟨hd.1, fun k hk => ?_⟩
            by_cases hkr : k.1 < r
            · exact hd.2 k hkr
            · have hkeq : k = kr := Fin.ext (by change k.1 = r; omega)
              rwa [hkeq]
          · right
            exact ⟨hd, by omega⟩
        · rintro (hd | ⟨hd, _⟩)
          · exact ⟨hd.1, fun k hk => hd.2 k (by omega)⟩
          · exact hd
      · rw [Finset.disjoint_left]
        intro d h1 h2
        simp only [Finset.mem_filter, mem_partialArtinianExponents] at h1 h2
        have hle := h1.2 kr (Nat.lt_succ_self r)
        omega
    have hshift :
        ((partialArtinianExponents n e r j).filter (fun d => e ≤ d kr)).card =
          if e ≤ j then (partialArtinianExponents n e r (j - e)).card else 0 := by
      split_ifs with hj4
      · symm
        refine Finset.card_bij (fun d _ => d + Finsupp.single kr e)
          (fun d hd => ?_) (fun d₁ _ d₂ _ h => add_right_cancel h) (fun d hd => ?_)
        · simp only [Finset.mem_filter, mem_partialArtinianExponents] at hd ⊢
          refine ⟨⟨?_, fun k hk => ?_⟩, ?_⟩
          · rw [map_add, hd.1, Finsupp.degree_single]
            omega
          · have hne : kr ≠ k := fun h => by
              have : r = k.1 := congrArg Fin.val h
              omega
            simp [hne, hd.2 k hk]
          · simp
        · simp only [Finset.mem_filter, mem_partialArtinianExponents] at hd
          let d' : Fin n →₀ ℕ := d - Finsupp.single kr e
          have hd'_add : d' + Finsupp.single kr e = d := by
            ext i
            simp only [d', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply]
            by_cases hik : kr = i
            · subst hik; simp; have := hd.2; omega
            · simp [hik]
          refine ⟨d', ?_, hd'_add⟩
          rw [mem_partialArtinianExponents]
          refine ⟨?_, fun k hk => ?_⟩
          · have hdeg := congrArg Finsupp.degree hd'_add
            rw [map_add, Finsupp.degree_single, hd.1.1] at hdeg
            omega
          · have hne : kr ≠ k := fun h => by
              have : r = k.1 := congrArg Fin.val h
              omega
            simp [d', hne, hd.1.2 k hk]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro d hd
        rw [mem_partialArtinianExponents] at hd
        have hle : d kr ≤ d.degree := Finsupp.le_degree kr d
        omega
    rw [hshift] at hsplit
    rw [frobergUntruncatedCoeff_succ_r (n := n) (d := e) he r j, ← ih (by omega) j]
    split_ifs with hj4
    · rw [← ih (by omega) (j - e)]
      have hsplitZ :
          ((partialArtinianExponents n e r j).card : ℤ) =
            ((partialArtinianExponents n e (r + 1) j).card : ℤ) +
              ((partialArtinianExponents n e r (j - e)).card : ℤ) := by
        rw [ite_eq_left_of_eq_true _ _ (eq_true hj4)] at hsplit
        exact_mod_cast hsplit
      linarith
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hj4), add_zero] at hsplit
      rw [hsplit, sub_zero]

end
end TruthMines.Core.Algebra.ArtinianMinorEngine
