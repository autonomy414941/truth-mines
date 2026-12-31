module

public import TruthMines.Core.Algebra.ArtinianMinorEngine.GradedHilbert

/-! # Coefficient-space Macaulay matrices and principal open specialization

The common Fröberg witness-to-open-locus argument. A fixed coefficient
enumeration can remain opaque for efficient elaboration; only its proved
membership equation is needed. The numerical lexicographic lower bound is
supplied by the actual homogeneous-ideal result for the chosen degrees.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Algebra.ArtinianMinorEngine

open MvPolynomial Module
open scoped BigOperators

noncomputable section

variable {n d : ℕ}

attribute [local instance] degFintype

theorem degreeTupleOfCoeffs_isHomogeneous {R : Type*} [CommSemiring R] {r : ℕ}
    (S : Finset (Fin n →₀ ℕ)) (hS : ∀ e, e ∈ S ↔ e.degree = d)
    (c : Fin r × DegreeMonomial n d → R) :
    ∀ i, (degreeTupleOfCoeffs S hS c i).IsHomogeneous d :=
  fun _ => MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ =>
    MvPolynomial.isHomogeneous_monomial _ ((hS m.1).mp m.2)

theorem degreeTupleOfCoeffs_coeffs {R : Type*} [CommSemiring R] {r : ℕ}
    (S : Finset (Fin n →₀ ℕ)) (hS : ∀ e, e ∈ S ↔ e.degree = d)
    (F : Fin r → MvPolynomial (Fin n) R) (hF : ∀ i, (F i).IsHomogeneous d) :
    degreeTupleOfCoeffs S hS (degreeTupleCoeffs F) = F := by
  funext i
  ext e
  simp only [degreeTupleOfCoeffs, degreeTupleCoeffs, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hd : e.degree = d
  · have hd_mem : e ∈ S := (hS e).mpr hd
    let m₀ : ↥S := ⟨e, hd_mem⟩
    have hite : ∀ m ∈ S.attach,
        (if m.1 = e then (F i).coeff m.1 else 0) =
          if m = m₀ then (F i).coeff e else 0 := by
      intro m _
      by_cases hm : m = m₀
      · subst hm; simp [m₀]
      · have hne : m.1 ≠ e := fun h => hm (Subtype.ext h)
        simp [hm, hne]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' _ m₀]
    have hmem : m₀ ∈ S.attach := Finset.mem_attach _ m₀
    exact ite_eq_left_of_eq_true _ _ (eq_true hmem)
  · rw [(hF i).coeff_eq_zero hd]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hm : m.1.degree = d := (hS m.1).mp m.2
    have hne : m.1 ≠ e := fun h => hd (h ▸ hm)
    exact ite_eq_right_of_eq_false _ _ (eq_false hne)

/-- A matrix entry of the actual homogeneous Macaulay multiplication map. -/
def degreeMacaulayEntry {R : Type*} [CommRing R] {r : ℕ}
    (S : Finset (Fin n →₀ ℕ)) (hS : ∀ e, e ∈ S ↔ e.degree = d)
    (c : Fin r × DegreeMonomial n d → R) (j : ℕ)
    (e : ↥(exps n j)) (col : Fin r × ↥(exps n (j - d))) : R :=
  ∑ m ∈ S.attach,
    if col.2.1 + m.1 = e.1 then c (col.1, ⟨m.1, (hS m.1).mp m.2⟩) else 0

/-- The universal matrix over the polynomial coefficient ring. -/
def universalDegreeMacaulayMatrix (S : Finset (Fin n →₀ ℕ))
    (hS : ∀ e, e ∈ S ↔ e.degree = d) (K : Type*) [Field K] (r j : ℕ) :
    Matrix ↥(exps n j) (Fin r × ↥(exps n (j - d)))
      (MvPolynomial (Fin r × DegreeMonomial n d) K) :=
  Matrix.of (degreeMacaulayEntry S hS (fun v => MvPolynomial.X v) j)

theorem degreeMacaulayEntry_eq_coeff {K : Type*} [Field K] {r : ℕ}
    (S : Finset (Fin n →₀ ℕ)) (hS : ∀ e, e ∈ S ↔ e.degree = d)
    (c : Fin r × DegreeMonomial n d → K) (j : ℕ)
    (e : ↥(exps n j)) (col : Fin r × ↥(exps n (j - d))) :
    degreeMacaulayEntry S hS c j e col =
      (MvPolynomial.monomial col.2.1 (1 : K) * degreeTupleOfCoeffs S hS c col.1).coeff e.1 := by
  simp only [degreeMacaulayEntry, degreeTupleOfCoeffs, Finset.mul_sum, MvPolynomial.coeff_sum,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]

theorem finrank_part_eq_macaulayCols {K : Type*} [Field K] {r : ℕ}
    (S : Finset (Fin n →₀ ℕ)) (hS : ∀ e, e ∈ S ↔ e.degree = d)
    (c : Fin r × DegreeMonomial n d → K) (j : ℕ) (hj : d ≤ j) :
    Module.finrank K (part (degreeTupleOfCoeffs S hS c) j) =
      Module.finrank K
        (Submodule.span K
          (Set.range fun col : Fin r × ↥(exps n (j - d)) =>
            fun e : ↥(exps n j) => degreeMacaulayEntry S hS c j e col)) := by
  let F := degreeTupleOfCoeffs S hS c
  have hF := degreeTupleOfCoeffs_isHomogeneous S hS c
  refine finrank_eq_span_of_macaulayMap hj F hF (exps n) (fun e => mem_exps e)
    _ (macaulayMap F hF j hj) (part_eq_range_macaulayMap F hF j hj)
    (mem_part F j) (fun _ => rfl) (degreeMacaulayEntry S hS c j) ?_
  exact degreeMacaulayEntry_eq_coeff S hS c j

theorem frobergPredictedHilbert_of_lt_degree (n d r : ℕ) {j : ℕ} (hj : j < d) :
    frobergPredictedHilbert n d r j = dim n j := by
  have hc (m : ℕ) (hm : m ≤ j) :
      frobergUntruncatedCoeff n d r m = (dim n m : ℤ) :=
    frobergUntruncatedCoeff_of_lt_degree r (by omega)
  have hp : ∀ m ≤ j, 0 < frobergUntruncatedCoeff n d r m := by
    intro m hm
    rw [hc m hm]
    exact Int.natCast_pos.mpr (Nat.choose_pos (by omega))
  unfold frobergPredictedHilbert
  rw [ite_eq_left_of_eq_true _ _ (eq_true hp), hc j (le_refl j)]
  simp

theorem frobergPredictedHilbert_zero_of_ge {n d r q j : ℕ}
    (hq : frobergPredictedHilbert n d r q = 0) (hj : q ≤ j) :
    frobergPredictedHilbert n d r j = 0 := by
  unfold frobergPredictedHilbert at hq ⊢
  by_cases hp : ∀ m ≤ j, 0 < frobergUntruncatedCoeff n d r m
  · have hpq : ∀ m ≤ q, 0 < frobergUntruncatedCoeff n d r m :=
      fun m hm => hp m (hm.trans hj)
    rw [ite_eq_left_of_eq_true _ _ (eq_true hpq)] at hq
    have := hpq q (le_refl q)
    omega
  · exact ite_eq_right_of_eq_false _ _ (eq_false hp)

theorem hilbert_eq_froberg_of_upper_bounds {K : Type*} [Field K] {r q : ℕ}
    (hn : 0 < n)
    (F : Fin r → MvPolynomial (Fin n) K) (hF : ∀ i, (F i).IsHomogeneous d)
    (hlex : ∀ j, (∀ m < j, hilbert F m = frobergPredictedHilbert n d r m) →
      frobergPredictedHilbert n d r j ≤ hilbert F j)
    (hzero : frobergPredictedHilbert n d r q = 0) (hvanish : hilbert F q = 0)
    (hub : ∀ j, d ≤ j → j ≤ q → hilbert F j ≤ frobergPredictedHilbert n d r j) :
    ∀ j, hilbert F j = frobergPredictedHilbert n d r j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hlb := hlex j ih
    by_cases hjd : j < d
    · rw [hilbert_of_lt_degree hn F hF hjd, frobergPredictedHilbert_of_lt_degree n d r hjd]
    by_cases hjq : j ≤ q
    · exact le_antisymm (hub j (by omega) hjq) hlb
    · rw [hilbert_eq_zero_of_ge hn F hvanish (by omega),
        frobergPredictedHilbert_zero_of_ge hzero (by omega)]

theorem hilbert_eq_froberg_of_nonpositive_cut {K : Type*} [Field K] {r q : ℕ}
    (hn : 0 < n) (F : Fin r → MvPolynomial (Fin n) K)
    (hF : ∀ i, (F i).IsHomogeneous d)
    (hlex : ∀ j, (∀ m < j, hilbert F m = frobergPredictedHilbert n d r m) →
      frobergPredictedHilbert n d r j ≤ hilbert F j)
    (hnonpos : frobergUntruncatedCoeff n d r (q + 1) ≤ 0)
    (hvanish : hilbert F (q + 1) = 0)
    (hub : ∀ j, d ≤ j → j ≤ q → hilbert F j ≤ frobergPredictedHilbert n d r j) :
    ∀ j, hilbert F j = frobergPredictedHilbert n d r j := by
  have hz : frobergPredictedHilbert n d r (q + 1) = 0 := by
    unfold frobergPredictedHilbert
    have hnot : ¬ (∀ m ≤ q + 1, 0 < frobergUntruncatedCoeff n d r m) := by
      intro h
      have := h (q + 1) (le_refl _)
      omega
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  apply hilbert_eq_froberg_of_upper_bounds hn F hF hlex hz hvanish
  intro j hj hq
  by_cases h : j ≤ q
  · exact hub j hj h
  · have he : j = q + 1 := by omega
    subst j
    simp [hvanish, hz]

/-- A witness at which the predicted Hilbert function is attained yields a
principal open in the genuine coefficient space, using an explicit finite
collection of minors up to the vanishing cutoff. -/
theorem froberg_open_of_witness {K : Type*} [Field K] {r q : ℕ}
    (hn : 0 < n) (hcut : d ≤ q)
    (S : Finset (Fin n →₀ ℕ)) (hS : ∀ e, e ∈ S ↔ e.degree = d)
    (hzero : frobergPredictedHilbert n d r q = 0)
    (hlex : ∀ (F : Fin r → MvPolynomial (Fin n) K),
      (∀ i, (F i).IsHomogeneous d) → ∀ j,
      (∀ m < j, hilbert F m = frobergPredictedHilbert n d r m) →
      frobergPredictedHilbert n d r j ≤ hilbert F j)
    (F₀ : Fin r → MvPolynomial (Fin n) K) (hF₀ : ∀ i, (F₀ i).IsHomogeneous d)
    (hwit : ∀ j : ℕ, hilbert F₀ j = frobergPredictedHilbert n d r j) :
    ∃ P : MvPolynomial (Fin r × DegreeMonomial n d) K,
      P ≠ 0 ∧ MvPolynomial.eval (degreeTupleCoeffs F₀) P ≠ 0 ∧
      ∀ c : Fin r × DegreeMonomial n d → K,
        MvPolynomial.eval c P ≠ 0 →
        ∀ j : ℕ, hilbert (degreeTupleOfCoeffs S hS c) j = frobergPredictedHilbert n d r j := by
  obtain ⟨c₀, hc₀_def⟩ : ∃ c₀ : Fin r × DegreeMonomial n d → K,
      degreeTupleCoeffs F₀ = c₀ := ⟨_, rfl⟩
  rw [hc₀_def]
  have hc₀_eq : degreeTupleOfCoeffs S hS c₀ = F₀ := by
    rw [← hc₀_def]
    exact degreeTupleOfCoeffs_coeffs S hS F₀ hF₀
  have hdeg_poly : ∀ j : ℕ, d ≤ j →
      ∃ Δ : MvPolynomial (Fin r × DegreeMonomial n d) K,
        MvPolynomial.eval c₀ Δ ≠ 0 ∧
        ∀ c : Fin r × DegreeMonomial n d → K,
          MvPolynomial.eval c Δ ≠ 0 →
          hilbert (degreeTupleOfCoeffs S hS c) j ≤ frobergPredictedHilbert n d r j := by
    intro j hj
    obtain ⟨k, hk_def⟩ :
        ∃ k : ℕ, Module.finrank K (part (degreeTupleOfCoeffs S hS c₀) j) = k := ⟨_, rfl⟩
    have hk_sum : frobergPredictedHilbert n d r j + k = dim n j := by
      have hq := hilbert_add_finrank hn (degreeTupleOfCoeffs S hS c₀) j
      rwa [hk_def, hc₀_eq, hwit j] at hq
    obtain ⟨Δ, hΔ, hbound⟩ := exists_minor_of_specialization
      (universalDegreeMacaulayMatrix S hS K r j)
      (fun c => degreeMacaulayEntry S hS c j) (by
        intro c x y
        simp only [universalDegreeMacaulayMatrix, Matrix.of_apply, degreeMacaulayEntry, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs
        · exact MvPolynomial.eval_X _
        · exact map_zero _) c₀ k
      ((finrank_part_eq_macaulayCols S hS c₀ j hj).symm.trans hk_def)
    refine ⟨Δ, hΔ, fun c hc_ne => ?_⟩
    have hk_le : k ≤ Module.finrank K (part (degreeTupleOfCoeffs S hS c) j) := by
      rw [finrank_part_eq_macaulayCols S hS c j hj]
      exact hbound c hc_ne
    have hqc := hilbert_add_finrank hn (degreeTupleOfCoeffs S hS c) j
    omega
  choose Δ hΔ₀ hΔ_ub using fun j : {j : ℕ // j ∈ Finset.Icc d q} =>
    hdeg_poly j.1 (Finset.mem_Icc.mp j.2).1
  let P : MvPolynomial (Fin r × DegreeMonomial n d) K :=
    ∏ j : {j : ℕ // j ∈ Finset.Icc d q}, Δ j
  have heval₀ : MvPolynomial.eval c₀ P ≠ 0 := by
    dsimp only [P]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hΔ₀ j
  have hP_ne : P ≠ 0 := fun h0 => heval₀ (by simp [h0])
  refine ⟨P, hP_ne, heval₀, fun c hc_ne => ?_⟩
  have hall_ne : ∀ j : {j : ℕ // j ∈ Finset.Icc d q}, MvPolynomial.eval c (Δ j) ≠ 0 := by
    dsimp only [P] at hc_ne
    rw [map_prod, Finset.prod_ne_zero_iff] at hc_ne
    exact fun j => hc_ne j (Finset.mem_univ j)
  have hF := degreeTupleOfCoeffs_isHomogeneous S hS c
  have hub (j : ℕ) (hj : d ≤ j) (hq : j ≤ q) :
      hilbert (degreeTupleOfCoeffs S hS c) j ≤ frobergPredictedHilbert n d r j :=
    hΔ_ub ⟨j, Finset.mem_Icc.mpr ⟨hj, hq⟩⟩ c
      (hall_ne ⟨j, Finset.mem_Icc.mpr ⟨hj, hq⟩⟩)
  have hv : hilbert (degreeTupleOfCoeffs S hS c) q = 0 := by
    have := hub q hcut (le_refl q)
    omega
  exact hilbert_eq_froberg_of_upper_bounds hn _ hF (hlex _ hF) hzero hv hub

/-- Full-span attainment: once the generator count reaches the homogeneous
degree dimension, the monomial basis padded by zeros realizes the predicted
series in every degree. -/
theorem exists_witness_of_ge_dim {K : Type*} [Field K] {r : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hr : dim n d ≤ r) :
    ∃ F : Fin r → MvPolynomial (Fin n) K,
      (∀ i, (F i).IsHomogeneous d) ∧
      ∀ j : ℕ, hilbert F j = frobergPredictedHilbert n d r j := by
  have hcard : Fintype.card {e : Fin n →₀ ℕ | e.degree = d} = dim n d :=
    card_degSet hn d
  let e := (Fintype.equivFin {x : Fin n →₀ ℕ | x.degree = d}).symm
  let F : Fin r → MvPolynomial (Fin n) K := fun i =>
    if h : i.1 < Fintype.card {x : Fin n →₀ ℕ | x.degree = d} then
      MvPolynomial.monomial (e ⟨i.1, h⟩).1 1
    else 0
  have hF : ∀ i, (F i).IsHomogeneous d := by
    intro i
    dsimp only [F]
    split_ifs with h
    · exact MvPolynomial.isHomogeneous_monomial 1 (e ⟨i.1, h⟩).2
    · exact MvPolynomial.isHomogeneous_zero (σ := Fin n) (R := K) d
  have hqd : hilbert F d = 0 := by
    suffices htop : part F d = ⊤ by
      have hsum := hilbert_add_finrank hn F d
      rw [htop, finrank_top, finrank_piece hn] at hsum
      omega
    rw [Submodule.eq_top_iff']
    intro p
    rw [mem_part]
    have hp_hom : (p : MvPolynomial (Fin n) K).IsHomogeneous d := p.2
    rw [← MvPolynomial.homogeneousComponent_eq_self hp_hom, MvPolynomial.homogeneousComponent_apply]
    refine Ideal.sum_mem _ fun x hx => ?_
    simp only [Finset.mem_filter] at hx
    let idx := e.symm ⟨x, hx.2⟩
    have hlt_r : idx.1 < r := by have := idx.isLt; omega
    have hF_idx : F ⟨idx.1, hlt_r⟩ = MvPolynomial.monomial x 1 := by
      simp only [F, idx.isLt, ↓reduceDIte]
      have he : e ⟨idx.1, idx.isLt⟩ = ⟨x, hx.2⟩ := e.apply_symm_apply ⟨x, hx.2⟩
      rw [he]
    have hfac : MvPolynomial.monomial x ((p : MvPolynomial (Fin n) K).coeff x) =
        MvPolynomial.C ((p : MvPolynomial (Fin n) K).coeff x) * F ⟨idx.1, hlt_r⟩ := by
      rw [hF_idx, MvPolynomial.C_mul_monomial, mul_one]
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨idx.1, hlt_r⟩, rfl⟩)
  refine ⟨F, hF, fun j => ?_⟩
  by_cases hj : j < d
  · rw [hilbert_of_lt_degree hn F hF hj, frobergPredictedHilbert_of_lt_degree n d r hj]
  · have hjd : d ≤ j := Nat.not_lt.mp hj
    rw [hilbert_eq_zero_of_ge hn F hqd hjd]
    have hc : frobergUntruncatedCoeff n d r d = (dim n d : ℤ) - (r : ℤ) := by
      unfold frobergUntruncatedCoeff
      rw [Nat.div_self hd, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.choose_one_right, dim]
      ring
    have hnot : ¬ (∀ m ≤ j, 0 < frobergUntruncatedCoeff n d r m) := fun hall => by
      have := hall d hjd
      omega
    unfold frobergPredictedHilbert
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

end
end TruthMines.Core.Algebra.ArtinianMinorEngine
