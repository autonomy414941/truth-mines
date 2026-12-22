module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.EuclideanDomain
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TruthMines.SupersingularPadicLTranscendence.PollackHalfLogIndependence
public import TruthMines.SupersingularPadicLTranscendence.WeierstrassPreparation

/-!
# Sparse Primitive-Line Rigidity at Nonzero Supersingular Trace

Establishes §1 of the functional transcendence program: for any prime `p`, any finite extension
`L / ℚ_[p]` inside `ℂ_[p]`, and any nonzero trace parameter `a ∈ L` of positive slope `v_p(a) ≥ 1/2`
(`‖a‖ ≤ p^{-1/2}`), no nonzero binary homogeneous polynomial `P(X; W₀, W₁)` of degree `d ≥ 1` with
coefficients in `LBoundedPowerSeries p L` (`L⟦X⟧ ∩ BoundedPowerSeries ℂ_[p]`, whose fraction field
inside `BoundedMeromorphicField ℂ_[p]` equals `Frac(𝒪_L⟦X⟧)`) vanishes on the primitive left kernel
line `ℓ_{m+1}(1 + z_m)` of `H_{m+1}(z_m) = C_1(z_m) ⋯ C_{m+1}(z_m)` along infinitely many layers `m`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Classical Matrix PowerSeries BigOperators

namespace TruthMines.SupersingularPadicLTranscendence

section SparseLineRigidityDefs

/-- The subring `L⟦X⟧_bdd ⊂ BoundedPowerSeries ℂ_[p]` of uniformly coefficient-bounded
formal power series whose Taylor coefficients all lie in an intermediate field
`L : IntermediateField ℚ_[p] ℂ_[p]` (when `[FiniteDimensional ℚ_[p] L]`, `L` is discretely valued
so `Frac(LBoundedPowerSeries p L) = Frac(𝒪_L⟦X⟧)` inside `BoundedMeromorphicField ℂ_[p]`). -/
def LBoundedPowerSeries (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] ℂ_[p]) :
    Subring (BoundedPowerSeries ℂ_[p]) where
  carrier := { f | ∀ n : ℕ, PowerSeries.coeff n (f : ℂ_[p]⟦X⟧) ∈ L }
  mul_mem' {f g} hf hg n := by
    change PowerSeries.coeff n ((f : ℂ_[p]⟦X⟧) * (g : ℂ_[p]⟦X⟧)) ∈ L
    rw [PowerSeries.coeff_mul]
    exact sum_mem fun ij _ ↦ mul_mem (hf ij.1) (hg ij.2)
  one_mem' n := by
    change PowerSeries.coeff n (1 : ℂ_[p]⟦X⟧) ∈ L
    rcases eq_or_ne n 0 with rfl | hn
    · simp [one_mem]
    · simp [PowerSeries.coeff_one, hn, zero_mem]
  add_mem' {f g} hf hg n := by
    change PowerSeries.coeff n ((f : ℂ_[p]⟦X⟧) + (g : ℂ_[p]⟦X⟧)) ∈ L
    rw [map_add]
    exact add_mem (hf n) (hg n)
  zero_mem' n := by
    change PowerSeries.coeff n (0 : ℂ_[p]⟦X⟧) ∈ L
    simp [zero_mem]
  neg_mem' {f} hf n := by
    change PowerSeries.coeff n (-(f : ℂ_[p]⟦X⟧)) ∈ L
    rw [map_neg]
    exact neg_mem (hf n)

/-- Evaluation homomorphism `LBoundedPowerSeries p L →+* ℂ_[p]` at any open-disc point `z ∈ ℂ_[p]`
with `‖z‖ < 1`. -/
def evalLBoundedHom {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    {z : ℂ_[p]} (hz : ‖z‖ < 1) : LBoundedPowerSeries p L →+* ℂ_[p] :=
  (evalDiscHom hz).comp
    ((boundedToOpenDiscAlgHom ℂ_[p]).toRingHom.comp (LBoundedPowerSeries p L).subtype)

/-- Column-coordinate step matrix `C_{k+1}(X) = [[a, 1], [-F_{k+1}(1 + X), 0]]` with general
scalar trace `a ∈ K`. -/
def colStepGenDisc {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (a : K) (k : ℕ) : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K) :=
  !![discC a, 1; -phiStepDisc p k, 0]

/-- Finite column-coordinate product `H_n(X) = C_1(X) ⋯ C_n(X)` with general scalar trace `a ∈ K`. -/
def colHnGenDisc {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (a : K) : ℕ → Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K)
  | 0 => 1
  | n + 1 => colHnGenDisc p a n * colStepGenDisc p a n

lemma colHnGenDisc_intCast {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (a : ℤ) (n : ℕ) :
    colHnGenDisc (K := K) p (a : K) n = colHnDisc (K := K) p a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [colHnGenDisc, colHnDisc, ih]
    rfl

/-- Specialization `P(z; w₀, w₁) ∈ ℂ_[p]` of a binary polynomial
`P : MvPolynomial (Fin 2) (LBoundedPowerSeries p L)` at an open-disc point `z` (`‖z‖ < 1`) and row
vector `w : Fin 2 → ℂ_[p]`. -/
def evalBinFormLBounded {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    {z : ℂ_[p]} (hz : ‖z‖ < 1)
    (P : MvPolynomial (Fin 2) (LBoundedPowerSeries p L)) (w : Fin 2 → ℂ_[p]) : ℂ_[p] :=
  MvPolynomial.eval₂ (evalLBoundedHom hz) w P

end SparseLineRigidityDefs

section AbstractHomogForms

private def evalHomog {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (φ : R →+* S) (c : Fin (d + 1) → R) (w : Fin 2 → S) : S :=
  ∑ k : Fin (d + 1), φ (c k) * w 0 ^ k.1 * w 1 ^ (d - k.1)

private def toAffinePoly {R : Type*} [CommRing R] {d : ℕ} (q : Fin (d + 1) → R) :
    Polynomial R :=
  ∑ k : Fin (d + 1), Polynomial.monomial k.1 (q k)

private lemma coeff_toAffinePoly {R : Type*} [CommRing R] {d : ℕ}
    (q : Fin (d + 1) → R) (i : ℕ) :
    (toAffinePoly q).coeff i = if hi : i < d + 1 then q ⟨i, hi⟩ else 0 := by
  simp only [toAffinePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i, hi⟩]
    · simp
    · intro j _ hj
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    omega

private lemma evalHomog_polyX_one {R : Type*} [CommRing R] {d : ℕ} (q : Fin (d + 1) → R) :
    evalHomog (Polynomial.C : R →+* Polynomial R) q ![Polynomial.X, 1] = toAffinePoly q := by
  simp only [evalHomog, toAffinePoly, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.C_mul_X_pow_eq_monomial]

private lemma coeff_toAffinePoly_fin {R : Type*} [CommRing R] {d : ℕ}
    (q : Fin (d + 1) → R) (k : Fin (d + 1)) :
    (toAffinePoly q).coeff k.1 = q k := by
  rw [coeff_toAffinePoly]
  split_ifs with hi
  · rfl
  · exact absurd k.2 hi

private lemma eq_of_toAffinePoly_eq {R : Type*} [CommRing R] {d : ℕ}
    {q₁ q₂ : Fin (d + 1) → R} (h : toAffinePoly q₁ = toAffinePoly q₂) : q₁ = q₂ := by
  ext k
  have hc := congrArg (fun P : Polynomial R ↦ P.coeff k.1) h
  rwa [coeff_toAffinePoly_fin, coeff_toAffinePoly_fin] at hc

private lemma fromMvHomogeneous {R : Type*} [CommRing R] {d : ℕ}
    {P : MvPolynomial (Fin 2) R} (hP : P.IsHomogeneous d) :
    let c : Fin (d + 1) → R := fun k ↦
      ((MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]) P).coeff k.1
    (P ≠ 0 → c ≠ 0) ∧
    ∀ {S : Type*} [CommRing S] (φ : R →+* S) (w : Fin 2 → S),
      MvPolynomial.eval₂ φ w P = evalHomog φ c w := by
  classical
  let ev : MvPolynomial (Fin 2) R →+* Polynomial R :=
    MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]
  let c : Fin (d + 1) → R := fun k ↦ (ev P).coeff k.1
  have hP_sum : P = ∑ s ∈ P.support, MvPolynomial.monomial s (P.coeff s) := P.as_sum
  have hdeg_supp : ∀ s ∈ P.support, s 0 + s 1 = d := by
    intro s hs
    have hne : P.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hd := hP hne
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hd
    simpa using hd
  have hev_coeff : ∀ k : Fin (d + 1),
      c k = P.coeff (Finsupp.equivFunOnFinite.symm ![k.1, d - k.1]) := by
    intro k
    change (ev P).coeff k.1 = _
    conv_lhs => rw [hP_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ s ∈ P.support,
        ((MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]
          (MvPolynomial.monomial s (P.coeff s))).coeff k.1) =
        if s = Finsupp.equivFunOnFinite.symm ![k.1, d - k.1] then P.coeff s else 0 := by
      intro s hs
      have hsum := hdeg_supp s hs
      change (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1]
        (MvPolynomial.monomial s (P.coeff s))).coeff k.1 = _
      rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
      split_ifs with hk hs_eq hs_eq
      · rfl
      · exfalso; apply hs_eq
        ext i
        change s i = (![k.1, d - k.1] : Fin 2 → ℕ) i
        fin_cases i <;> dsimp <;> omega
      · exfalso; apply hk
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hs_eq
        exact h0
      · rfl
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : Finsupp.equivFunOnFinite.symm ![k.1, d - k.1] ∈ P.support
    · rw [Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm ![k.1, d - k.1])]
      · simp
      · intro s _ hs; exact ite_eq_right_iff.mpr fun h ↦ absurd h hs
      · intro hnot; exact absurd hmem hnot
    · rw [Finset.sum_eq_zero fun s hs ↦ by
        by_cases heq : s = Finsupp.equivFunOnFinite.symm ![k.1, d - k.1]
        · exact absurd (heq ▸ hs) hmem
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h heq]
      by_contra hne
      exact hmem (MvPolynomial.mem_support_iff.mpr (Ne.symm hne))
  refine ⟨fun hP_ne hc0 ↦ hP_ne ?_, fun {S} _ φ w ↦ ?_⟩
  · rw [hP_sum]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsum := hdeg_supp s hs
    have hk : s 0 < d + 1 := by omega
    have hs_eq : Finsupp.equivFunOnFinite.symm ![s 0, d - s 0] = s := by
      ext i
      change (![s 0, d - s 0] : Fin 2 → ℕ) i = s i
      fin_cases i
      · rfl
      · dsimp; omega
    have hck : c ⟨s 0, hk⟩ = 0 := congrFun hc0 ⟨s 0, hk⟩
    rw [hev_coeff ⟨s 0, hk⟩, hs_eq] at hck
    rw [hck, MvPolynomial.monomial_zero]
  · conv_lhs => rw [hP_sum]
    rw [MvPolynomial.eval₂_sum]
    unfold evalHomog
    have hev_c' : ∀ k : Fin (d + 1),
        ((MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]) P).coeff k.1 =
          P.coeff (Finsupp.equivFunOnFinite.symm ![k.1, d - k.1]) := hev_coeff
    simp_rw [hev_c']
    let idxMap : (Fin 2 →₀ ℕ) → Fin (d + 1) := fun s ↦ ⟨min (s 0) d, by omega⟩
    let s₁ : Finset (Fin (d + 1)) := P.support.image idxMap
    have h1 : (∑ k : Fin (d + 1),
        φ (P.coeff (Finsupp.equivFunOnFinite.symm ![k.1, d - k.1])) * w 0 ^ k.1 * w 1 ^ (d - k.1)) =
        ∑ k ∈ s₁,
          φ (P.coeff (Finsupp.equivFunOnFinite.symm ![k.1, d - k.1])) * w 0 ^ k.1 * w 1 ^ (d - k.1) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_
      have hc_zero : P.coeff (Finsupp.equivFunOnFinite.symm ![k.1, d - k.1]) = 0 := by
        by_contra hne
        have hm : Finsupp.equivFunOnFinite.symm ![k.1, d - k.1] ∈ P.support :=
          MvPolynomial.mem_support_iff.mpr hne
        apply hk_not
        refine Finset.mem_image.mpr ⟨Finsupp.equivFunOnFinite.symm ![k.1, d - k.1], hm, ?_⟩
        ext
        change min (k.1) d = k.1
        omega
      rw [hc_zero, map_zero, zero_mul, zero_mul]
    have h2 : (∑ s ∈ P.support, MvPolynomial.eval₂ φ w (MvPolynomial.monomial s (P.coeff s))) =
        ∑ k ∈ s₁,
          φ (P.coeff (Finsupp.equivFunOnFinite.symm ![k.1, d - k.1])) * w 0 ^ k.1 * w 1 ^ (d - k.1) := by
      refine Finset.sum_bij (fun s _ ↦ idxMap s)
        (fun s hs ↦ Finset.mem_image_of_mem idxMap hs)
        (fun s₁' hs₁' s₂' hs₂' heq ↦ by
          have h1' := hdeg_supp s₁' hs₁'
          have h2' := hdeg_supp s₂' hs₂'
          have h0 : min (s₁' 0) d = min (s₂' 0) d := congrArg Fin.val heq
          ext i; fin_cases i <;> dsimp <;> omega)
        (fun k hk ↦ by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hk
          exact ⟨s, hs, rfl⟩)
        (fun s hs ↦ by
          have hsum := hdeg_supp s hs
          have hmin : (idxMap s).1 = s 0 := by change min (s 0) d = s 0; omega
          have hs_eq : Finsupp.equivFunOnFinite.symm ![s 0, d - s 0] = s := by
            ext i
            change (![s 0, d - s 0] : Fin 2 → ℕ) i = s i
            fin_cases i
            · rfl
            · dsimp; omega
          rw [hmin, hs_eq, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (by simp),
            Fin.prod_univ_two]
          have : d - s 0 = s 1 := by omega
          rw [this, mul_assoc])
    exact h2.trans h1.symm

private lemma evalHomog_smul_vec {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (φ : R →+* S) (c : Fin (d + 1) → R) (t : S) (w : Fin 2 → S) :
    evalHomog φ c (t • w) = t ^ d * evalHomog φ c w := by
  simp only [evalHomog, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 + (d - k.1) = d := by omega
  rw [mul_pow, mul_pow]
  calc φ (c k) * (t ^ k.1 * w 0 ^ k.1) * (t ^ (d - k.1) * w 1 ^ (d - k.1))
      = (t ^ k.1 * t ^ (d - k.1)) * (φ (c k) * w 0 ^ k.1 * w 1 ^ (d - k.1)) := by ring
    _ = t ^ d * (φ (c k) * w 0 ^ k.1 * w 1 ^ (d - k.1)) := by rw [← pow_add, hk]

private def mapHomog {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (φ : R →+* S) (c : Fin (d + 1) → R) : Fin (d + 1) → S :=
  fun k ↦ φ (c k)

/-- Homogeneous evaluation of a 1-variable polynomial `P` of degree `≤ d` at `(u₀, u₁)`. -/
private def polyHomogEval {R S : Type*} [CommRing R] [CommRing S] (d : ℕ)
    (φ : R →+* S) (P : Polynomial R) (u₀ u₁ : S) : S :=
  ∑ j : Fin (d + 1), φ (P.coeff j.1) * u₀ ^ j.1 * u₁ ^ (d - j.1)

private lemma polyHomogEval_add {R S : Type*} [CommRing R] [CommRing S] (d : ℕ)
    (φ : R →+* S) (P Q : Polynomial R) (u₀ u₁ : S) :
    polyHomogEval d φ (P + Q) u₀ u₁ =
      polyHomogEval d φ P u₀ u₁ + polyHomogEval d φ Q u₀ u₁ := by
  simp only [polyHomogEval, Polynomial.coeff_add, map_add, add_mul, Finset.sum_add_distrib]

private lemma polyHomogEval_C_mul {R S : Type*} [CommRing R] [CommRing S] (d : ℕ)
    (φ : R →+* S) (r : R) (P : Polynomial R) (u₀ u₁ : S) :
    polyHomogEval d φ (Polynomial.C r * P) u₀ u₁ =
      φ r * polyHomogEval d φ P u₀ u₁ := by
  simp only [polyHomogEval, Polynomial.coeff_C_mul, map_mul, Finset.mul_sum, mul_assoc]

private lemma polyHomogEval_mul {R S : Type*} [CommRing R] [CommRing S] {d₁ d₂ : ℕ}
    (φ : R →+* S) {P₁ P₂ : Polynomial R}
    (h₁ : P₁.natDegree ≤ d₁) (h₂ : P₂.natDegree ≤ d₂) (u₀ u₁ : S) :
    polyHomogEval (d₁ + d₂) φ (P₁ * P₂) u₀ u₁ =
      polyHomogEval d₁ φ P₁ u₀ u₁ * polyHomogEval d₂ φ P₂ u₀ u₁ := by
  unfold polyHomogEval
  rw [Finset.sum_mul_sum]
  -- Group pairs (i, j) : Fin (d₁ + 1) × Fin (d₂ + 1) by i.1 + j.1 : Fin (d₁ + d₂ + 1)
  have hterm' : ∀ k : Fin (d₁ + d₂ + 1),
      φ ((P₁ * P₂).coeff k.1) * u₀ ^ k.1 * u₁ ^ (d₁ + d₂ - k.1) =
        ∑ ij ∈ (Finset.univ : Finset (Fin (d₁ + 1) × Fin (d₂ + 1))).filter
          (fun ij ↦ ij.1.1 + ij.2.1 = k.1),
          (φ (P₁.coeff ij.1.1) * u₀ ^ ij.1.1 * u₁ ^ (d₁ - ij.1.1)) *
            (φ (P₂.coeff ij.2.1) * u₀ ^ ij.2.1 * u₁ ^ (d₂ - ij.2.1)) := by
    intro k
    rw [Polynomial.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
    let S_good := (Finset.antidiagonal k.1).filter (fun ab ↦ ab.1 ≤ d₁ ∧ ab.2 ≤ d₂)
    have hsub : (∑ x ∈ Finset.antidiagonal k.1,
        φ (P₁.coeff x.1 * P₂.coeff x.2) * u₀ ^ k.1 * u₁ ^ (d₁ + d₂ - k.1)) =
        ∑ x ∈ S_good,
          φ (P₁.coeff x.1 * P₂.coeff x.2) * u₀ ^ k.1 * u₁ ^ (d₁ + d₂ - k.1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
      have hcond : ¬ (x.1 ≤ d₁ ∧ x.2 ≤ d₂) := fun hc ↦ hnot (Finset.mem_filter.mpr ⟨hx, hc⟩)
      by_cases hx1 : d₁ < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h₁.trans_lt hx1), zero_mul, map_zero,
          zero_mul, zero_mul]
      · have hx2 : d₂ < x.2 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h₂.trans_lt hx2), mul_zero, map_zero,
          zero_mul, zero_mul]
    rw [hsub]
    refine Finset.sum_bij (fun ab hab ↦
        (⟨ab.1, by have := (Finset.mem_filter.mp hab).2.1; omega⟩,
         ⟨ab.2, by have := (Finset.mem_filter.mp hab).2.2; omega⟩))
      (fun ab hab ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hab).1⟩)
      (fun ab₁ _ ab₂ _ h ↦ by
        ext
        · exact congrArg (fun p : Fin (d₁ + 1) × Fin (d₂ + 1) ↦ p.1.1) h
        · exact congrArg (fun p : Fin (d₁ + 1) × Fin (d₂ + 1) ↦ p.2.1) h)
      (fun ij hij ↦ ⟨(ij.1.1, ij.2.1), Finset.mem_filter.mpr
        ⟨Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hij).2,
         by omega, by omega⟩, by ext <;> rfl⟩)
      (fun ab hab ↦ by
        obtain ⟨hanti, ha1, hb2⟩ := Finset.mem_filter.mp hab
        have hsum : ab.1 + ab.2 = k.1 := Finset.mem_antidiagonal.mp hanti
        have hsub_u1 : (d₁ - ab.1) + (d₂ - ab.2) = d₁ + d₂ - k.1 := by omega
        dsimp
        rw [map_mul]
        calc φ (P₁.coeff ab.1) * φ (P₂.coeff ab.2) * u₀ ^ k.1 * u₁ ^ (d₁ + d₂ - k.1)
            = φ (P₁.coeff ab.1) * φ (P₂.coeff ab.2) *
              (u₀ ^ ab.1 * u₀ ^ ab.2) * (u₁ ^ (d₁ - ab.1) * u₁ ^ (d₂ - ab.2)) := by
              rw [← pow_add, ← pow_add, hsum, hsub_u1]
          _ = (φ (P₁.coeff ab.1) * u₀ ^ ab.1 * u₁ ^ (d₁ - ab.1)) *
              (φ (P₂.coeff ab.2) * u₀ ^ ab.2 * u₁ ^ (d₂ - ab.2)) := by ring)
  simp_rw [hterm']
  rw [← Finset.sum_biUnion]
  · rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext ⟨i, j⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨i.1 + j.1, by omega⟩, rfl⟩⟩
  · intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ij h₁ h₂
    have e₁ := (Finset.mem_filter.mp h₁).2
    have e₂ := (Finset.mem_filter.mp h₂).2
    exact hne (Fin.ext (e₁.symm.trans e₂))

private lemma polyHomogEval_pow {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (φ : R →+* S) {P : Polynomial R} (hP : P.natDegree ≤ d) (m : ℕ) (u₀ u₁ : S) :
    polyHomogEval (d * m) φ (P ^ m) u₀ u₁ = (polyHomogEval d φ P u₀ u₁) ^ m := by
  induction m with
  | zero =>
    simp [polyHomogEval]
  | succ m ih =>
    have hdeg_m : (P ^ m).natDegree ≤ d * m :=
      (Polynomial.natDegree_pow_le).trans (by rw [mul_comm]; exact Nat.mul_le_mul_right m hP)
    rw [Nat.mul_succ, pow_succ, polyHomogEval_mul φ hdeg_m hP, ih, pow_succ]

private def mulHomog {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (a : Fin (d₁ + 1) → R) (b : Fin (d₂ + 1) → R) : Fin (d₁ + d₂ + 1) → R :=
  fun k ↦ (toAffinePoly a * toAffinePoly b).coeff k.1

private lemma natDegree_toAffinePoly_le {R : Type*} [CommRing R] {d : ℕ}
    (q : Fin (d + 1) → R) : (toAffinePoly q).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
  rw [coeff_toAffinePoly, dite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma toAffinePoly_mulHomog {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (a : Fin (d₁ + 1) → R) (b : Fin (d₂ + 1) → R) :
    toAffinePoly (mulHomog a b) = toAffinePoly a * toAffinePoly b := by
  have hdeg : (toAffinePoly a * toAffinePoly b).natDegree ≤ d₁ + d₂ :=
    Polynomial.natDegree_mul_le.trans
      (Nat.add_le_add (natDegree_toAffinePoly_le a) (natDegree_toAffinePoly_le b))
  ext i
  rw [coeff_toAffinePoly]
  split_ifs with hi
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma evalHomog_mulHomog {R S : Type*} [CommRing R] [CommRing S] {d₁ d₂ : ℕ}
    (φ : R →+* S) (a : Fin (d₁ + 1) → R) (b : Fin (d₂ + 1) → R) (w : Fin 2 → S) :
    evalHomog φ (mulHomog a b) w = evalHomog φ a w * evalHomog φ b w := by
  have heq : ∀ {m : ℕ} (q : Fin (m + 1) → R),
      evalHomog φ q w = polyHomogEval m φ (toAffinePoly q) (w 0) (w 1) := by
    intro m q
    simp only [evalHomog, polyHomogEval]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_toAffinePoly_fin]
  rw [heq, heq, heq, toAffinePoly_mulHomog]
  exact polyHomogEval_mul φ (natDegree_toAffinePoly_le a) (natDegree_toAffinePoly_le b) (w 0) (w 1)

private def compHomogPoly {R : Type*} [CommRing R] {d : ℕ}
    (c : Fin (d + 1) → R) (M : Matrix (Fin 2) (Fin 2) R) : Polynomial R :=
  ∑ k : Fin (d + 1),
    Polynomial.C (c k) *
      (Polynomial.C (M 0 0) * Polynomial.X + Polynomial.C (M 1 0)) ^ k.1 *
      (Polynomial.C (M 0 1) * Polynomial.X + Polynomial.C (M 1 1)) ^ (d - k.1)

private lemma natDegree_linForm_le {R : Type*} [CommRing R] (a b : R) :
    (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_mul_le.trans
      (by rw [Polynomial.natDegree_C, zero_add]; exact Polynomial.natDegree_X_le)
  · rw [Polynomial.natDegree_C]; exact Nat.zero_le 1

private def compHomog {R : Type*} [CommRing R] {d : ℕ}
    (c : Fin (d + 1) → R) (M : Matrix (Fin 2) (Fin 2) R) : Fin (d + 1) → R :=
  fun j ↦ (compHomogPoly c M).coeff j.1

private lemma evalHomog_compHomog {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (φ : R →+* S) (c : Fin (d + 1) → R) (M : Matrix (Fin 2) (Fin 2) R) (u : Fin 2 → S) :
    evalHomog φ (compHomog c M) u = evalHomog φ c (u ᵥ* M.map φ) := by
  have heq : evalHomog φ (compHomog c M) u =
      polyHomogEval d φ (compHomogPoly c M) (u 0) (u 1) := by
    simp only [evalHomog, polyHomogEval, compHomog]
  rw [heq]
  unfold compHomogPoly
  have hsum_eval : ∀ (s : Finset (Fin (d + 1))) (F : Fin (d + 1) → Polynomial R),
      polyHomogEval d φ (∑ k ∈ s, F k) (u 0) (u 1) =
        ∑ k ∈ s, polyHomogEval d φ (F k) (u 0) (u 1) := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp [polyHomogEval]
    | insert a t hat ih =>
      rw [Finset.sum_insert hat, polyHomogEval_add, ih, Finset.sum_insert hat]
  rw [hsum_eval]
  unfold evalHomog
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc, polyHomogEval_C_mul]
  let L₀ := Polynomial.C (M 0 0) * Polynomial.X + Polynomial.C (M 1 0)
  let L₁ := Polynomial.C (M 0 1) * Polynomial.X + Polynomial.C (M 1 1)
  have hdeg0 : (L₀ ^ k.1).natDegree ≤ 1 * k.1 :=
    Polynomial.natDegree_pow_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (natDegree_linForm_le _ _))
  have hdeg1 : (L₁ ^ (d - k.1)).natDegree ≤ 1 * (d - k.1) :=
    Polynomial.natDegree_pow_le.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (natDegree_linForm_le _ _))
  have hmul_ev := polyHomogEval_mul φ hdeg0 hdeg1 (u 0) (u 1)
  rw [show 1 * k.1 + 1 * (d - k.1) = d by omega] at hmul_ev
  rw [hmul_ev,
    polyHomogEval_pow φ (natDegree_linForm_le _ _) k.1,
    polyHomogEval_pow φ (natDegree_linForm_le _ _) (d - k.1)]
  have hL₀ : polyHomogEval 1 φ L₀ (u 0) (u 1) = (u ᵥ* M.map φ) 0 := by
    unfold polyHomogEval
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, L₀, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Matrix.vecMul, Matrix.map_apply]
    norm_num
    ring
  have hL₁ : polyHomogEval 1 φ L₁ (u 0) (u 1) = (u ᵥ* M.map φ) 1 := by
    unfold polyHomogEval
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, L₁, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, Matrix.vecMul, Matrix.map_apply]
    norm_num
    ring
  rw [hL₀, hL₁, mul_assoc]

private lemma compHomog_comp {R : Type*} [CommRing R] {d : ℕ}
    (c : Fin (d + 1) → R) (M₁ M₂ : Matrix (Fin 2) (Fin 2) R) :
    compHomog (compHomog c M₁) M₂ = compHomog c (M₂ * M₁) := by
  apply eq_of_toAffinePoly_eq
  rw [← evalHomog_polyX_one, ← evalHomog_polyX_one, evalHomog_compHomog, evalHomog_compHomog,
    evalHomog_compHomog, Matrix.vecMul_vecMul, ← matrix_map_ringHom_mul]

private lemma compHomog_one {R : Type*} [CommRing R] {d : ℕ} (c : Fin (d + 1) → R) :
    compHomog c 1 = c := by
  apply eq_of_toAffinePoly_eq
  rw [← evalHomog_polyX_one, ← evalHomog_polyX_one, evalHomog_compHomog]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) R).map (Polynomial.C : R →+* Polynomial R) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [h1, Matrix.vecMul_one]

private lemma compHomog_mulHomog {R : Type*} [CommRing R] {d₁ d₂ : ℕ}
    (a : Fin (d₁ + 1) → R) (b : Fin (d₂ + 1) → R) (M : Matrix (Fin 2) (Fin 2) R) :
    compHomog (mulHomog a b) M = mulHomog (compHomog a M) (compHomog b M) := by
  apply eq_of_toAffinePoly_eq
  rw [← evalHomog_polyX_one, ← evalHomog_polyX_one, evalHomog_compHomog, evalHomog_mulHomog,
    evalHomog_mulHomog, evalHomog_compHomog, evalHomog_compHomog]

private lemma mapHomog_compHomog {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}
    (φ : R →+* S) (c : Fin (d + 1) → R) (M : Matrix (Fin 2) (Fin 2) R) :
    mapHomog φ (compHomog c M) = compHomog (mapHomog φ c) (M.map φ) := by
  apply eq_of_toAffinePoly_eq
  rw [← evalHomog_polyX_one, ← evalHomog_polyX_one, evalHomog_compHomog]
  have hmap_eval : ∀ (q : Fin (d + 1) → R) (w : Fin 2 → Polynomial S),
      evalHomog (Polynomial.C : S →+* Polynomial S) (mapHomog φ q) w =
        evalHomog ((Polynomial.C : S →+* Polynomial S).comp φ) q w := by
    intro q w; rfl
  rw [hmap_eval, hmap_eval, evalHomog_compHomog]
  have hM : M.map ((Polynomial.C : S →+* Polynomial S).comp φ) = (M.map φ).map Polynomial.C := by
    ext i j; rfl
  rw [hM]

/-- Homogeneous irreducibility of a degree-`d` binary form over a field `F`: nonzero and not a
product of two positive-degree homogeneous binary forms over `F`. -/
private def IsHomogIrreducible {F : Type*} [Field F] {d : ℕ} (_ : 1 ≤ d)
    (q : Fin (d + 1) → F) : Prop :=
  q ≠ 0 ∧ ¬ ∃ (d₁ d₂ : ℕ) (_ : 1 ≤ d₁) (_ : 1 ≤ d₂) (hsum : d₁ + d₂ = d)
    (a : Fin (d₁ + 1) → F) (b : Fin (d₂ + 1) → F),
    q = fun k ↦ mulHomog a b ⟨k.1, by omega⟩

private lemma isHomogIrreducible_compHomog {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d)
    {q : Fin (d + 1) → F} (hq : IsHomogIrreducible hd q)
    {M N : Matrix (Fin 2) (Fin 2) F} (hMN : N * M = 1) :
    IsHomogIrreducible hd (compHomog q M) := by
  refine ⟨?_, ?_⟩
  · intro h0
    have h1 : compHomog (compHomog q M) N = 0 := by
      rw [h0]
      ext j
      simp [compHomog, compHomogPoly]
    rw [compHomog_comp, hMN, compHomog_one] at h1
    exact hq.1 h1
  · rintro ⟨d₁, d₂, hd₁, hd₂, hsum, a, b, hfac⟩
    apply hq.2
    refine ⟨d₁, d₂, hd₁, hd₂, hsum, compHomog a N, compHomog b N, ?_⟩
    subst hsum
    have hfac' : compHomog q M = mulHomog a b := hfac
    have hsub := congrArg (fun r ↦ compHomog r N) hfac'
    rw [compHomog_comp, hMN, compHomog_one, compHomog_mulHomog] at hsub
    exact hsub

private lemma natDegree_toAffinePoly_eq {R : Type*} [CommRing R] {d : ℕ}
    (q : Fin (d + 1) → R) (htop : q ⟨d, Nat.lt_succ_self d⟩ ≠ 0) :
    (toAffinePoly q).natDegree = d := by
  refine le_antisymm (natDegree_toAffinePoly_le q)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_toAffinePoly_fin q ⟨d, Nat.lt_succ_self d⟩]
  exact htop

private lemma eval_toAffinePoly_mul_pow {R S : Type*} [CommRing R] [Field S] {d : ℕ}
    (φ : R →+* S) (q : Fin (d + 1) → R) (w₀ : S) {w₁ : S} (hw₁ : w₁ ≠ 0) :
    w₁ ^ d * Polynomial.eval (w₀ / w₁) ((toAffinePoly q).map φ) =
      evalHomog φ q ![w₀, w₁] := by
  simp only [toAffinePoly, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial, Finset.mul_sum, evalHomog, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [div_pow]
  have h1 : w₁ ^ k.1 ≠ 0 := pow_ne_zero k.1 hw₁
  have hk : d = k.1 + (d - k.1) := by omega
  have hpow : w₁ ^ d = w₁ ^ k.1 * w₁ ^ (d - k.1) := by rw [← pow_add, ← hk]
  rw [hpow]
  calc (w₁ ^ k.1 * w₁ ^ (d - k.1)) * (φ (q k) * (w₀ ^ k.1 / w₁ ^ k.1))
      = φ (q k) * ((w₀ ^ k.1 / w₁ ^ k.1) * w₁ ^ k.1) * w₁ ^ (d - k.1) := by ring
    _ = φ (q k) * w₀ ^ k.1 * w₁ ^ (d - k.1) := by rw [div_mul_cancel₀ _ h1]

private lemma isHomogIrreducible_dichotomy {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d)
    {q : Fin (d + 1) → F} (hq : IsHomogIrreducible hd q) :
    (d = 1 ∧ q ⟨1, by omega⟩ = 0 ∧ q ⟨0, by omega⟩ ≠ 0) ∨
      (q ⟨d, Nat.lt_succ_self d⟩ ≠ 0 ∧ Irreducible (toAffinePoly q)) := by
  by_cases htop : q ⟨d, Nat.lt_succ_self d⟩ = 0
  · left
    by_cases hd1 : d = 1
    · subst hd1
      refine ⟨rfl, htop, ?_⟩
      intro h0
      apply hq.1
      ext k; fin_cases k
      · exact h0
      · exact htop
    · exfalso
      have hd2 : 2 ≤ d := by omega
      apply hq.2
      let a : Fin 2 → F := ![1, 0]
      let b : Fin ((d - 1) + 1) → F := fun j ↦ q ⟨j.1, by omega⟩
      refine ⟨1, d - 1, le_rfl, by omega, by omega, a, b, ?_⟩
      ext k
      have hpoly : toAffinePoly q = toAffinePoly (mulHomog a b) := by
        rw [toAffinePoly_mulHomog]
        have ha : toAffinePoly a = 1 := by
          ext i
          rw [coeff_toAffinePoly, Polynomial.coeff_one]
          split_ifs with h1 h2 h2
          · subst h2; rfl
          · have hi1 : i = 1 := by omega
            subst hi1; rfl
          · exfalso; omega
          · rfl
        rw [ha, one_mul]
        ext j
        rw [coeff_toAffinePoly, coeff_toAffinePoly]
        split_ifs with h1 h2 h2
        · rfl
        · have hjd : j = d := by omega
          subst hjd; exact htop
        · exfalso; omega
        · rfl
      have hc := congrArg (fun P : Polynomial F ↦ P.coeff k.1) hpoly
      have hL := coeff_toAffinePoly_fin q k
      have hR := coeff_toAffinePoly_fin (mulHomog a b) ⟨k.1, by omega⟩
      dsimp at hR
      rwa [hL, hR] at hc
  · right
    refine ⟨htop, ?_⟩
    have hdeg : (toAffinePoly q).natDegree = d := natDegree_toAffinePoly_eq q htop
    have hnu : ¬ IsUnit (toAffinePoly q) := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree
        (by intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; omega), hdeg]
      exact Nat.cast_ne_zero.mpr (by omega)
    refine ⟨hnu, ?_⟩
    intro F₁ F₂ hfac
    by_contra hboth
    have hnu₁ : ¬ IsUnit F₁ := fun h ↦ hboth (Or.inl h)
    have hnu₂ : ¬ IsUnit F₂ := fun h ↦ hboth (Or.inr h)
    have hF₁_ne : F₁ ≠ 0 := by
      rintro rfl; simp only [zero_mul] at hfac
      rw [hfac, Polynomial.natDegree_zero] at hdeg; omega
    have hF₂_ne : F₂ ≠ 0 := by
      rintro rfl; simp only [mul_zero] at hfac
      rw [hfac, Polynomial.natDegree_zero] at hdeg; omega
    have hd₁ : 1 ≤ F₁.natDegree := by
      by_contra hlt
      have h0 : F₁.natDegree = 0 := by omega
      exact hnu₁ (Polynomial.isUnit_iff.mpr ⟨F₁.coeff 0,
        Units.isUnit (Units.mk0 _ (by
          intro hc0; exact hF₁_ne ((Polynomial.eq_C_of_natDegree_eq_zero h0).trans (by simp [hc0])))),
        (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩)
    have hd₂ : 1 ≤ F₂.natDegree := by
      by_contra hlt
      have h0 : F₂.natDegree = 0 := by omega
      exact hnu₂ (Polynomial.isUnit_iff.mpr ⟨F₂.coeff 0,
        Units.isUnit (Units.mk0 _ (by
          intro hc0; exact hF₂_ne ((Polynomial.eq_C_of_natDegree_eq_zero h0).trans (by simp [hc0])))),
        (Polynomial.eq_C_of_natDegree_eq_zero h0).symm⟩)
    have hsum : F₁.natDegree + F₂.natDegree = d := by
      rw [← hdeg, hfac, Polynomial.natDegree_mul hF₁_ne hF₂_ne]
    apply hq.2
    let a : Fin (F₁.natDegree + 1) → F := fun i ↦ F₁.coeff i.1
    let b : Fin (F₂.natDegree + 1) → F := fun j ↦ F₂.coeff j.1
    refine ⟨F₁.natDegree, F₂.natDegree, hd₁, hd₂, hsum, a, b, ?_⟩
    have ha_eq : toAffinePoly a = F₁ := by
      ext i; rw [coeff_toAffinePoly]
      split_ifs with hi
      · rfl
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hb_eq : toAffinePoly b = F₂ := by
      ext i; rw [coeff_toAffinePoly]
      split_ifs with hi
      · rfl
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    have hmul_eq : toAffinePoly q = toAffinePoly (mulHomog a b) := by
      rw [toAffinePoly_mulHomog, ha_eq, hb_eq, hfac]
    ext k
    have hc := congrArg (fun P : Polynomial F ↦ P.coeff k.1) hmul_eq
    have hL := coeff_toAffinePoly_fin q k
    have hR := coeff_toAffinePoly_fin (mulHomog a b) ⟨k.1, by omega⟩
    dsimp at hR
    rwa [hL, hR] at hc

/-- Abstract fraction-ring Bézout dichotomy over any integral domain `R` (avoiding typeclass
unfolding on `(OLRing p L)⟦X⟧`). -/
private lemma abstract_bezout_or_cross {R : Type*} [CommRing R] [IsDomain R]
    {d : ℕ} (c₁ c₂ : Fin (d + 1) → R)
    (htop : algebraMap R (FractionRing R) (c₁ ⟨d, Nat.lt_succ_self d⟩) ≠ 0)
    (hP_irr : Irreducible (toAffinePoly (mapHomog (algebraMap R (FractionRing R)) c₁))) :
    (∀ k l : Fin (d + 1), c₂ k * c₁ l = c₂ l * c₁ k) ∨
      (∃ (D : R) (a_pol b_pol : Polynomial R),
        D ≠ 0 ∧ a_pol * toAffinePoly c₁ + b_pol * toAffinePoly c₂ = Polynomial.C D) := by
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  let P_aff := toAffinePoly (mapHomog (algebraMap R K) c₁)
  let Q_aff := toAffinePoly (mapHomog (algebraMap R K) c₂)
  by_cases hdvd : P_aff ∣ Q_aff
  · left
    obtain ⟨S, hS⟩ := hdvd
    by_cases hS0 : S = 0
    · rw [hS0, mul_zero] at hS
      have hc₂0 : ∀ k, c₂ k = 0 := by
        intro k
        apply hinj
        have := congrArg (fun P : Polynomial K ↦ P.coeff k.1) hS
        simpa [Q_aff, coeff_toAffinePoly, k.2, mapHomog] using this
      intro k l; simp [hc₂0]
    · have hP_ne : P_aff ≠ 0 := hP_irr.ne_zero
      have hP_deg : P_aff.natDegree = d := natDegree_toAffinePoly_eq _ htop
      have hQ_deg : Q_aff.natDegree ≤ d := natDegree_toAffinePoly_le _
      rw [hS, Polynomial.natDegree_mul hP_ne hS0, hP_deg] at hQ_deg
      have hS_deg : S.natDegree = 0 := by omega
      have hS_eq : S = Polynomial.C (S.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hS_deg
      rw [hS_eq] at hS
      obtain ⟨num, den, hden_mem, hfrac⟩ := IsFractionRing.div_surjective (A := R) (S.coeff 0)
      have hden_ne : (den : R) ≠ 0 := nonZeroDivisors.ne_zero hden_mem
      have hdenK : algebraMap R K (den : R) ≠ 0 :=
        fun h0 ↦ hden_ne (hinj (h0.trans (map_zero _).symm))
      have hrel : ∀ k : Fin (d + 1), (den : R) * c₂ k = num * c₁ k := by
        intro k
        apply hinj
        have hc := congrArg (fun P : Polynomial K ↦ P.coeff k.1) hS
        rw [Polynomial.coeff_mul_C, coeff_toAffinePoly_fin, coeff_toAffinePoly_fin] at hc
        dsimp [mapHomog] at hc
        rw [← hfrac] at hc
        rw [map_mul, map_mul, hc]
        calc algebraMap R K den * (algebraMap R K (c₁ k) * (algebraMap R K num / algebraMap R K den))
            = algebraMap R K (c₁ k) * ((algebraMap R K num / algebraMap R K den) * algebraMap R K den) := by ring
          _ = algebraMap R K num * algebraMap R K (c₁ k) := by
            rw [div_mul_cancel₀ _ hdenK, mul_comm]
      intro k l
      apply mul_left_cancel₀ hden_ne
      calc (den : R) * (c₂ k * c₁ l) = ((den : R) * c₂ k) * c₁ l := by ring
        _ = (num * c₁ k) * c₁ l := by rw [hrel k]
        _ = (num * c₁ l) * c₁ k := by ring
        _ = ((den : R) * c₂ l) * c₁ k := by rw [← hrel l]
        _ = (den : R) * (c₂ l * c₁ k) := by ring
  · right
    have hcop : IsCoprime P_aff Q_aff :=
      (EuclideanDomain.dvd_or_coprime P_aff Q_aff hP_irr).resolve_left hdvd
    obtain ⟨A, B, hbez⟩ := hcop
    let degM := max A.natDegree B.natDegree + 1
    have hcoeff_surj : ∀ i : Fin degM,
        ∃ (na nb : R) (da db : nonZeroDivisors R),
          A.coeff i.1 = algebraMap R K na / algebraMap R K da ∧
          B.coeff i.1 = algebraMap R K nb / algebraMap R K db := by
      intro i
      obtain ⟨na, da, hda, hA⟩ := IsFractionRing.div_surjective (A := R) (A.coeff i.1)
      obtain ⟨nb, db, hdb, hB⟩ := IsFractionRing.div_surjective (A := R) (B.coeff i.1)
      exact ⟨na, nb, ⟨da, hda⟩, ⟨db, hdb⟩, hA.symm, hB.symm⟩
    choose na nb da db hA hB using hcoeff_surj
    let D : R := ∏ i : Fin degM, ((da i : R) * (db i : R))
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (nonZeroDivisors.ne_zero (da i).2) (nonZeroDivisors.ne_zero (db i).2)
    let a_pol : Polynomial R := ∑ i : Fin degM,
      Polynomial.monomial i.1 (na i * (db i : R) *
        ∏ j ∈ Finset.univ.erase i, ((da j : R) * (db j : R)))
    let b_pol : Polynomial R := ∑ i : Fin degM,
      Polynomial.monomial i.1 (nb i * (da i : R) *
        ∏ j ∈ Finset.univ.erase i, ((da j : R) * (db j : R)))
    have ha_pol : Polynomial.map (algebraMap R K) a_pol = Polynomial.C (algebraMap R K D) * A := by
      ext m
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hm : m < degM
      · simp only [a_pol, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp only [↓reduceIte, hA ⟨m, hm⟩]
          have hDsplit : D = ((da ⟨m, hm⟩ : R) * (db ⟨m, hm⟩ : R)) *
              ∏ j ∈ Finset.univ.erase ⟨m, hm⟩, ((da j : R) * (db j : R)) :=
            (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ _)).symm
          have hda_ne : algebraMap R K (da ⟨m, hm⟩ : R) ≠ 0 := fun h0 ↦
            nonZeroDivisors.ne_zero (da ⟨m, hm⟩).2 (hinj (h0.trans (map_zero _).symm))
          rw [hDsplit, map_mul, map_mul, map_mul, map_mul]
          apply mul_right_cancel₀ hda_ne
          rw [mul_assoc _ (_ / _), div_mul_cancel₀ _ hda_ne]
          ring
        · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hmA : A.natDegree < m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hmA, mul_zero]
        simp only [a_pol, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega, map_zero]
    have hb_pol : Polynomial.map (algebraMap R K) b_pol = Polynomial.C (algebraMap R K D) * B := by
      ext m
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hm : m < degM
      · simp only [b_pol, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp only [↓reduceIte, hB ⟨m, hm⟩]
          have hDsplit : D = ((da ⟨m, hm⟩ : R) * (db ⟨m, hm⟩ : R)) *
              ∏ j ∈ Finset.univ.erase ⟨m, hm⟩, ((da j : R) * (db j : R)) :=
            (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ _)).symm
          have hdb_ne : algebraMap R K (db ⟨m, hm⟩ : R) ≠ 0 := fun h0 ↦
            nonZeroDivisors.ne_zero (db ⟨m, hm⟩).2 (hinj (h0.trans (map_zero _).symm))
          rw [hDsplit, map_mul, map_mul, map_mul, map_mul]
          apply mul_right_cancel₀ hdb_ne
          rw [mul_assoc _ (_ / _), div_mul_cancel₀ _ hdb_ne]
          ring
        · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hmB : B.natDegree < m := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hmB, mul_zero]
        simp only [b_pol, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega, map_zero]
    refine ⟨D, a_pol, b_pol, hD_ne, ?_⟩
    apply Polynomial.map_injective (algebraMap R K) hinj
    have hmapP : (toAffinePoly c₁).map (algebraMap R K) = P_aff := by
      ext i; simp [P_aff, coeff_toAffinePoly, mapHomog]; split_ifs <;> simp
    have hmapQ : (toAffinePoly c₂).map (algebraMap R K) = Q_aff := by
      ext i; simp [Q_aff, coeff_toAffinePoly, mapHomog]; split_ifs <;> simp
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ha_pol, hb_pol, hmapP, hmapQ]
    calc Polynomial.C (algebraMap R K D) * A * P_aff +
        Polynomial.C (algebraMap R K D) * B * Q_aff
        = Polynomial.C (algebraMap R K D) * (A * P_aff + B * Q_aff) := by ring
      _ = Polynomial.C (algebraMap R K D) := by rw [hbez, mul_one]

/-- Abstract polynomial + power-series division step over any integral domain `A`. -/
private lemma abstract_weierstrass_step_div {A : Type*} [CommRing A] [IsDomain A]
    {W₁ : Polynomial A} {N : ℕ} (hW₁_monic : W₁.Monic) (hW₁_deg : W₁.natDegree = N + 1)
    {α : A} (hroot : W₁.IsRoot α)
    {c₂ U₂ : A⟦X⟧} (hmul_eq : (PowerSeries.X - PowerSeries.C α) * c₂ = U₂ * W₁.toPowerSeries) :
    ∃ W₂ : Polynomial A,
      W₂.Monic ∧ W₂.natDegree = N ∧
      (∀ i : ℕ, W₂.coeff i = W₁.coeff (i + 1) + α * W₂.coeff (i + 1)) ∧
      c₂ = U₂ * W₂.toPowerSeries := by
  obtain ⟨W₂, hW₂_fac⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hlin_monic : (Polynomial.X - Polynomial.C α).Monic := Polynomial.monic_X_sub_C α
  have hW₂_monic : W₂.Monic := by
    have h := hW₁_monic
    rw [hW₂_fac] at h
    exact hlin_monic.of_mul_monic_left h
  have hW₂_deg : W₂.natDegree = N := by
    have h := hW₁_deg
    rw [hW₂_fac, hlin_monic.natDegree_mul hW₂_monic, Polynomial.natDegree_X_sub_C] at h
    omega
  have hcoeff : ∀ i : ℕ, W₂.coeff i = W₁.coeff (i + 1) + α * W₂.coeff (i + 1) := by
    intro i
    have hc : W₁.coeff (i + 1) = W₂.coeff i - α * W₂.coeff (i + 1) := by
      rw [hW₂_fac, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    rw [hc]; ring
  have hc₂_eq : c₂ = U₂ * W₂.toPowerSeries := by
    have hlin_ne : (PowerSeries.X - PowerSeries.C α : A⟦X⟧) ≠ 0 := by
      intro h0; have := congrArg (PowerSeries.coeff 1) h0; simp at this
    apply mul_left_cancel₀ hlin_ne
    rw [hmul_eq, hW₂_fac, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X,
      Polynomial.coe_C]
    ring
  exact ⟨W₂, hW₂_monic, hW₂_deg, hcoeff, hc₂_eq⟩

/-- Abstract linear-factor cancellation over `A⟦X⟧` (`A` an integral domain). -/
private lemma abstract_cancel_linear_list {A : Type*} [CommRing A] [IsDomain A]
    {d : ℕ} (c q : Fin (d + 1) → A⟦X⟧) (k₀ : Fin (d + 1)) (hc_ne : c k₀ ≠ 0)
    (U : A⟦X⟧) (hU : IsUnit U) (roots : List A)
    (hc_fac : c k₀ = U * (roots.map fun α ↦ PowerSeries.X - PowerSeries.C α).prod)
    (hcross : ∀ l : Fin (d + 1), q k₀ * c l = q l * c k₀)
    (hdiv_step : ∀ (α : A), α ∈ roots → ∀ (h_cur : A⟦X⟧),
      (∀ l : Fin (d + 1), ∃ w : A⟦X⟧, h_cur * c l = (PowerSeries.X - PowerSeries.C α) * w) →
      ∃ q_next : A⟦X⟧, h_cur = (PowerSeries.X - PowerSeries.C α) * q_next) :
    ∃ g : A⟦X⟧, ∀ k : Fin (d + 1), q k = g * c k := by
  have hwalk : ∀ (L_rt : List A) (hsub : ∀ α ∈ L_rt, α ∈ roots) (h_cur : A⟦X⟧),
      (∀ l : Fin (d + 1),
        h_cur * c l = q l * (U * (L_rt.map fun α ↦ PowerSeries.X - PowerSeries.C α).prod)) →
      ∃ h_end : A⟦X⟧,
        h_cur = (L_rt.map fun α ↦ PowerSeries.X - PowerSeries.C α).prod * h_end := by
    intro L_rt
    induction L_rt with
    | nil => intro _ h_cur _; exact ⟨h_cur, (one_mul h_cur).symm⟩
    | cons α rest ihr =>
      intro hsub h_cur hrel
      obtain ⟨q_next, hdiv⟩ := hdiv_step α (hsub α List.mem_cons_self) h_cur fun l ↦
        ⟨q l * (U * (rest.map fun β ↦ PowerSeries.X - PowerSeries.C β).prod), by
          rw [hrel l, List.map_cons, List.prod_cons]; ring⟩
      have hlin_ne : (PowerSeries.X - PowerSeries.C α : A⟦X⟧) ≠ 0 := by
        intro h0; have := congrArg (PowerSeries.coeff 1) h0; simp at this
      have hrel_next : ∀ l : Fin (d + 1),
          q_next * c l = q l * (U * (rest.map fun β ↦ PowerSeries.X - PowerSeries.C β).prod) := by
        intro l
        apply mul_left_cancel₀ hlin_ne
        have h := hrel l
        rw [hdiv, List.map_cons, List.prod_cons] at h
        calc (PowerSeries.X - PowerSeries.C α) * (q_next * c l)
            = ((PowerSeries.X - PowerSeries.C α) * q_next) * c l := by ring
          _ = q l * (U * ((PowerSeries.X - PowerSeries.C α) *
              (rest.map fun β ↦ PowerSeries.X - PowerSeries.C β).prod)) := h
          _ = (PowerSeries.X - PowerSeries.C α) *
              (q l * (U * (rest.map fun β ↦ PowerSeries.X - PowerSeries.C β).prod)) := by ring
      obtain ⟨h_end, hend_eq⟩ := ihr (fun β hβ ↦ hsub β (List.mem_cons_of_mem α hβ)) q_next hrel_next
      exact ⟨h_end, by rw [hdiv, hend_eq, List.map_cons, List.prod_cons, mul_assoc]⟩
  obtain ⟨h_end, hq_fac⟩ := hwalk roots (fun _ h ↦ h) (q k₀)
    (fun l ↦ by rw [← hc_fac]; exact hcross l)
  obtain ⟨u_unit, rfl⟩ := hU
  let g : A⟦X⟧ := ↑(u_unit⁻¹) * h_end
  have hgk₀ : q k₀ = g * c k₀ := by
    dsimp [g]
    rw [hq_fac, hc_fac]
    calc (roots.map fun α ↦ PowerSeries.X - PowerSeries.C α).prod * h_end
        = (↑(u_unit⁻¹) * ↑u_unit) *
          ((roots.map fun α ↦ PowerSeries.X - PowerSeries.C α).prod * h_end) := by
          rw [Units.inv_mul, one_mul]
      _ = ↑(u_unit⁻¹) * h_end *
          (↑u_unit * (roots.map fun α ↦ PowerSeries.X - PowerSeries.C α).prod) := by ring
  refine ⟨g, fun k ↦ ?_⟩
  apply mul_right_cancel₀ hc_ne
  have h := (hcross k).symm
  rw [hgk₀] at h
  calc q k * c k₀ = (g * c k₀) * c k := h
    _ = (g * c k) * c k₀ := by ring

end AbstractHomogForms

section OpenDiscLinearDivAndFiniteZeros

private lemma abstract_hom_eval {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (P : Polynomial A) (x : A) :
    φ (Polynomial.eval x P) = Polynomial.eval (φ x) (P.map φ) := by
  induction P using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
  | monomial n a ih =>
    have hL : Polynomial.eval x (Polynomial.C a * Polynomial.X ^ (n + 1)) =
        Polynomial.eval x (Polynomial.C a * Polynomial.X ^ n) * x := by
      rw [pow_succ, ← mul_assoc, Polynomial.eval_mul, Polynomial.eval_X]
    have hR : Polynomial.eval (φ x) (Polynomial.map φ (Polynomial.C a * Polynomial.X ^ (n + 1))) =
        Polynomial.eval (φ x) (Polynomial.map φ (Polynomial.C a * Polynomial.X ^ n)) * φ x := by
      rw [pow_succ, ← mul_assoc, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul,
        Polynomial.eval_X]
    rw [hL, hR, map_mul, ih]

private lemma abstract_tsum_linear_div {F : Type*} [NormedField F]
    (c : ℕ → F) (α : F)
    (hsum0 : Summable (fun k : ℕ ↦ c k * α ^ k))
    (hsum : ∀ m : ℕ, Summable (fun k : ℕ ↦ c (m + 1 + k) * α ^ k)) :
    (c 0 = -(α * ∑' k : ℕ, c (0 + 1 + k) * α ^ k) + ∑' k : ℕ, c k * α ^ k) ∧
    (∀ n : ℕ, c (n + 1) =
      (∑' k : ℕ, c (n + 1 + k) * α ^ k) - α * ∑' k : ℕ, c (n + 1 + 1 + k) * α ^ k) := by
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [hsum0.tsum_eq_zero_add, ← tsum_mul_left]
    have hshift : (∑' k : ℕ, α * (c (0 + 1 + k) * α ^ k)) = ∑' k : ℕ, c (k + 1) * α ^ (k + 1) := by
      refine tsum_congr fun k ↦ ?_
      have : 0 + 1 + k = k + 1 := by omega
      rw [this, pow_succ]
      ring
    rw [hshift, pow_zero, mul_one]
    ring
  · rw [(hsum n).tsum_eq_zero_add, ← tsum_mul_left]
    have hshift : (∑' k : ℕ, α * (c (n + 1 + 1 + k) * α ^ k)) =
        ∑' k : ℕ, c (n + 1 + (k + 1)) * α ^ (k + 1) := by
      refine tsum_congr fun k ↦ ?_
      have : n + 1 + 1 + k = n + 1 + (k + 1) := by omega
      rw [this, pow_succ]
      ring
    rw [hshift, Nat.add_zero, pow_zero, mul_one, add_sub_cancel_right]

private lemma abstract_X_sub_C_ne_zero {A : Type*} [CommRing A] [Nontrivial A] (α : A) :
    (PowerSeries.X - PowerSeries.C α : A⟦X⟧) ≠ 0 := by
  intro h0
  have := congrArg (PowerSeries.coeff 1) h0
  simp at this

private lemma abstract_series_mul_ne_zero {A : Type*} [CommRing A] [IsDomain A]
    {f g : A⟦X⟧} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 :=
  mul_ne_zero hf hg

private lemma abstract_series_mul_assoc {A : Type*} [CommRing A] (a b c : A⟦X⟧) :
    a * b * c = a * (b * c) :=
  mul_assoc a b c

private lemma abstract_linear_div_coeff_zero {A : Type*} [CommRing A] (α r : A) (q : A⟦X⟧) :
    PowerSeries.coeff 0 ((PowerSeries.X - PowerSeries.C α) * q + PowerSeries.C r) =
      -(α * PowerSeries.coeff 0 q) + r := by
  simp [sub_mul]

private lemma abstract_linear_div_coeff_succ {A : Type*} [CommRing A] (α r : A) (q : A⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 1) ((PowerSeries.X - PowerSeries.C α) * q + PowerSeries.C r) =
      PowerSeries.coeff n q - α * PowerSeries.coeff (n + 1) q := by
  simp [sub_mul]

/-- Linear division in `(OLRing p L)⟦X⟧` by `X - C α` for any open-disc point `α ∈ L` (`‖α‖ < 1`). -/
private lemma olLinearDiv (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    (f : (OLRing p L)⟦X⟧) {α : L} (hα : ‖α‖ < 1) :
    have hα_Cp : ‖(α : ℂ_[p])‖ < 1 := hα
    ∃ (q : (OLRing p L)⟦X⟧) (r : OLRing p L),
      olToCpHom p L r = evalOLHom hα_Cp f ∧
      f = (PowerSeries.X - PowerSeries.C ⟨α, hα.le⟩) * q + PowerSeries.C r := by
  have _ : CompleteSpace L := interField_completeSpace p L
  intro hα_Cp
  have hsum : ∀ n : ℕ, Summable (fun k : ℕ ↦
      ((PowerSeries.coeff (n + 1 + k) f : OLRing p L) : L) * α ^ k) := by
    intro n
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖α‖ ^ k)
      (summable_geometric_of_lt_one (norm_nonneg α) hα) fun k ↦ ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right (PowerSeries.coeff (n + 1 + k) f).2
      (pow_nonneg (norm_nonneg α) k)).trans (one_mul _).le
  have hq_norm : ∀ n : ℕ, ‖∑' k : ℕ,
      ((PowerSeries.coeff (n + 1 + k) f : OLRing p L) : L) * α ^ k‖ ≤ 1 := by
    intro n
    refine norm_tsum_le_of_forall_le zero_le_one (hsum n) fun k ↦ ?_
    rw [norm_mul, norm_pow]
    exact ((mul_le_mul_of_nonneg_right (PowerSeries.coeff (n + 1 + k) f).2
      (pow_nonneg (norm_nonneg α) k)).trans (one_mul _).le).trans
      (pow_le_one₀ (norm_nonneg α) hα.le)
  let q : (OLRing p L)⟦X⟧ := PowerSeries.mk fun n ↦
    ⟨∑' k : ℕ, ((PowerSeries.coeff (n + 1 + k) f : OLRing p L) : L) * α ^ k, hq_norm n⟩
  have hsum0 : Summable (fun k : ℕ ↦
      ((PowerSeries.coeff k f : OLRing p L) : L) * α ^ k) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖α‖ ^ k)
      (summable_geometric_of_lt_one (norm_nonneg α) hα) fun k ↦ ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right (PowerSeries.coeff k f).2
      (pow_nonneg (norm_nonneg α) k)).trans (one_mul _).le
  have hr_norm : ‖∑' k : ℕ, ((PowerSeries.coeff k f : OLRing p L) : L) * α ^ k‖ ≤ 1 := by
    refine norm_tsum_le_of_forall_le zero_le_one hsum0 fun k ↦ ?_
    rw [norm_mul, norm_pow]
    exact ((mul_le_mul_of_nonneg_right (PowerSeries.coeff k f).2
      (pow_nonneg (norm_nonneg α) k)).trans (one_mul _).le).trans
      (pow_le_one₀ (norm_nonneg α) hα.le)
  let r : OLRing p L := ⟨∑' k : ℕ, ((PowerSeries.coeff k f : OLRing p L) : L) * α ^ k, hr_norm⟩
  have hr_eq : olToCpHom p L r = evalOLHom hα_Cp f := by
    let ιL : L →L[ℚ_[p]] ℂ_[p] :=
      { toLinearMap := L.val.toLinearMap
        cont := LinearMap.continuous_of_finiteDimensional L.val.toLinearMap }
    have hmap := (hsum0.hasSum.map ιL ιL.continuous).tsum_eq.symm
    change ιL (∑' k : ℕ, ((PowerSeries.coeff k f : OLRing p L) : L) * α ^ k) =
      ∑' k : ℕ, olToCpHom p L (PowerSeries.coeff k f) * (α : ℂ_[p]) ^ k
    rw [hmap]
    refine tsum_congr fun k ↦ ?_
    change L.val (((PowerSeries.coeff k f : OLRing p L) : L) * α ^ k) = _
    rw [map_mul, map_pow]
    rfl
  have hq_val : ∀ m : ℕ, ((PowerSeries.coeff m q : OLRing p L) : L) =
      ∑' k : ℕ, ((PowerSeries.coeff (m + 1 + k) f : OLRing p L) : L) * α ^ k := by
    intro m; dsimp [q]; rw [PowerSeries.coeff_mk]
  have hr_val : (r : L) = ∑' k : ℕ, ((PowerSeries.coeff k f : OLRing p L) : L) * α ^ k := rfl
  have htsum := abstract_tsum_linear_div
    (fun k ↦ ((PowerSeries.coeff k f : OLRing p L) : L)) α hsum0 hsum
  refine ⟨q, r, hr_eq, PowerSeries.ext fun n ↦ Subtype.ext ?_⟩
  rcases n with _ | n
  · have hRHS0 : ((PowerSeries.coeff 0
        ((PowerSeries.X - PowerSeries.C ⟨α, hα.le⟩) * q + PowerSeries.C r) : OLRing p L) : L) =
        -(α * ((PowerSeries.coeff 0 q : OLRing p L) : L)) + (r : L) := by
      rw [abstract_linear_div_coeff_zero]; rfl
    rw [hRHS0, hq_val 0, hr_val]
    exact htsum.1
  · have hRHSn : ((PowerSeries.coeff (n + 1)
        ((PowerSeries.X - PowerSeries.C ⟨α, hα.le⟩) * q + PowerSeries.C r) : OLRing p L) : L) =
        ((PowerSeries.coeff n q : OLRing p L) : L) -
          α * ((PowerSeries.coeff (n + 1) q : OLRing p L) : L) := by
      rw [abstract_linear_div_coeff_succ]; rfl
    rw [hRHSn, hq_val n, hq_val (n + 1)]
    exact htsum.2 n

/-- Scaling a nonzero `f ∈ (OLRing p L)⟦X⟧` by its maximum-norm Taylor coefficient produces a
unit-coefficient series `f₁ ∈ (OLRing p L)⟦X⟧` (`f = C π₀ * f₁`). -/
private lemma exists_unitCoeff_factor (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    {f : (OLRing p L)⟦X⟧} (hf : f ≠ 0) :
    ∃ (π₀ : OLRing p L) (f₁ : (OLRing p L)⟦X⟧),
      (π₀ : L) ≠ 0 ∧
      (∃ n₀ : ℕ, ‖((PowerSeries.coeff n₀ f₁ : OLRing p L) : L)‖ = 1) ∧
      f = PowerSeries.C π₀ * f₁ := by
  have hex : ∃ n : ℕ, ((PowerSeries.coeff n f : OLRing p L) : L) ≠ 0 := by
    by_contra hall
    apply hf
    refine PowerSeries.ext fun n ↦ Subtype.ext ?_
    by_contra hne
    exact hall ⟨n, hne⟩
  obtain ⟨n₀, hn₀_ne, hn₀_max⟩ := exists_max_norm_in_interField p L
    (fun n : ℕ ↦ ((PowerSeries.coeff n f : OLRing p L) : L))
    (B := 1) (fun n ↦ (PowerSeries.coeff n f).2) hex
  let π₀ : OLRing p L := PowerSeries.coeff n₀ f
  have hnorm_pos : 0 < ‖(π₀ : L)‖ := norm_pos_iff.mpr hn₀_ne
  let f₁ : (OLRing p L)⟦X⟧ := PowerSeries.mk fun n ↦
    ⟨((PowerSeries.coeff n f : OLRing p L) : L) / (π₀ : L), by
      change ‖((PowerSeries.coeff n f : OLRing p L) : L) / (π₀ : L)‖ ≤ 1
      rw [norm_div]
      exact (div_le_one hnorm_pos).mpr (hn₀_max n)⟩
  refine ⟨π₀, f₁, hn₀_ne, ⟨n₀, ?_⟩, ?_⟩
  · simp [f₁, π₀, div_self hn₀_ne]
  · refine PowerSeries.ext fun n ↦ Subtype.ext ?_
    simp only [f₁, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact (mul_div_cancel₀ ((PowerSeries.coeff n f : OLRing p L) : L) hn₀_ne).symm

/-- Every nonzero `f ∈ (OLRing p L)⟦X⟧` vanishes at only finitely many points of the open unit disc
`{z ∈ ℂ_[p] | ‖z‖ < 1}`. -/
private lemma finite_openDisc_zeros_of_ne_zero (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    {f : (OLRing p L)⟦X⟧} (hf : f ≠ 0) :
    Set.Finite { z : ℂ_[p] | ∃ hz : ‖z‖ < 1, evalOLHom hz f = 0 } := by
  obtain ⟨π₀, f₁, hπ₀_ne, hunit, hf_eq⟩ := exists_unitCoeff_factor p L hf
  obtain ⟨U, W, hU, hW_monic, hW_deg, hW_lt, hf₁_eq⟩ :=
    olPowerSeries_weierstrass_prep p L f₁ hunit
  have hW := weierstrass_poly_roots_and_eval hU hW_monic hW_deg hW_lt hf₁_eq
  let W_Cp : Polynomial ℂ_[p] := Polynomial.map (olToCpHom p L) W
  have hW_ne : W_Cp ≠ 0 := hW.1.ne_zero
  refine (W_Cp.roots.toFinset.finite_toSet).subset ?_
  rintro z ⟨hz, hev⟩
  rw [hf_eq, map_mul] at hev
  have hπ_Cp : evalOLHom hz (PowerSeries.C π₀) ≠ 0 := by
    have : evalOLHom hz (PowerSeries.C π₀) = olToCpHom p L π₀ := by
      have hC : olToOpenDiscHom p L (PowerSeries.C π₀) = discC (olToCpHom p L π₀) := by
        ext n; change PowerSeries.coeff n (PowerSeries.map _ _) = PowerSeries.coeff n (PowerSeries.C _)
        rw [PowerSeries.coeff_map, PowerSeries.coeff_C, PowerSeries.coeff_C]
        split_ifs <;> simp
      unfold evalOLHom
      rw [RingHom.comp_apply, hC, evalDiscHom_C]
    rw [this]
    exact fun h0 ↦ hπ₀_ne (Subtype.ext h0)
  have hf₁0 : evalOLHom hz f₁ = 0 := (mul_eq_zero.mp hev).resolve_left hπ_Cp
  have hroot : Polynomial.eval z W_Cp = 0 := (hW.2.2.2.1 z hz).mp hf₁0
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW_ne).mpr hroot)

/-- Inclusion of `OLRing p L₁` into `OLRing p L₂` when `L₁ ≤ L₂`. -/
private def olMapRingHom {p : ℕ} [Fact p.Prime]
    {L₁ L₂ : IntermediateField ℚ_[p] ℂ_[p]} (hle : L₁ ≤ L₂) :
    OLRing p L₁ →+* OLRing p L₂ where
  toFun x := ⟨⟨(x : L₁), hle x.1.2⟩, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def olSeriesMapHom {p : ℕ} [Fact p.Prime]
    {L₁ L₂ : IntermediateField ℚ_[p] ℂ_[p]} (hle : L₁ ≤ L₂) :
    (OLRing p L₁)⟦X⟧ →+* (OLRing p L₂)⟦X⟧ :=
  PowerSeries.map (olMapRingHom hle)

private lemma evalOLHom_X {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    {z : ℂ_[p]} (hz : ‖z‖ < 1) :
    evalOLHom hz (PowerSeries.X : (OLRing p L)⟦X⟧) = z := by
  have hX : olToOpenDiscHom p L PowerSeries.X = discX ℂ_[p] := by
    ext n; change PowerSeries.coeff n (PowerSeries.map _ _) = PowerSeries.coeff n PowerSeries.X
    rw [PowerSeries.coeff_map, PowerSeries.coeff_X, PowerSeries.coeff_X]
    split_ifs <;> simp
  unfold evalOLHom
  rw [RingHom.comp_apply, hX, evalDiscHom_X]

private lemma evalOLHom_C {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    {z : ℂ_[p]} (hz : ‖z‖ < 1) (c : OLRing p L) :
    evalOLHom hz (PowerSeries.C c) = olToCpHom p L c := by
  have hC : olToOpenDiscHom p L (PowerSeries.C c) = discC (olToCpHom p L c) := by
    ext n; change PowerSeries.coeff n (PowerSeries.map _ _) = PowerSeries.coeff n (PowerSeries.C _)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs <;> simp
  unfold evalOLHom
  rw [RingHom.comp_apply, hC, evalDiscHom_C]

private lemma olSeriesMapHom_injective {p : ℕ} [Fact p.Prime]
    {L₁ L₂ : IntermediateField ℚ_[p] ℂ_[p]} (hle : L₁ ≤ L₂) :
    Function.Injective (olSeriesMapHom hle) := by
  intro f g hfg
  refine PowerSeries.ext fun n ↦ Subtype.ext (Subtype.ext ?_)
  have hn := congrArg (fun h ↦ olToCpHom p L₂ (PowerSeries.coeff n h)) hfg
  change ((PowerSeries.coeff n f : OLRing p L₁).1 : ℂ_[p]) =
    ((PowerSeries.coeff n g : OLRing p L₁).1 : ℂ_[p])
  have hL : olToCpHom p L₂ (PowerSeries.coeff n (olSeriesMapHom hle f)) =
      ((PowerSeries.coeff n f : OLRing p L₁).1 : ℂ_[p]) := by
    rw [olSeriesMapHom, PowerSeries.coeff_map]; rfl
  have hR : olToCpHom p L₂ (PowerSeries.coeff n (olSeriesMapHom hle g)) =
      ((PowerSeries.coeff n g : OLRing p L₁).1 : ℂ_[p]) := by
    rw [olSeriesMapHom, PowerSeries.coeff_map]; rfl
  rwa [hL, hR] at hn

private lemma olSeriesMapHom_refl {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]} (f : (OLRing p L)⟦X⟧) :
    olSeriesMapHom (le_refl L) f = f := by
  refine PowerSeries.ext fun n ↦ Subtype.ext (Subtype.ext ?_)
  rw [olSeriesMapHom, PowerSeries.coeff_map]; rfl

private lemma olSeriesMapHom_comp {p : ℕ} [Fact p.Prime]
    {L₁ L₂ L₃ : IntermediateField ℚ_[p] ℂ_[p]}
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) (f : (OLRing p L₁)⟦X⟧) :
    olSeriesMapHom (h₁₂.trans h₂₃) f = olSeriesMapHom h₂₃ (olSeriesMapHom h₁₂ f) := by
  refine PowerSeries.ext fun n ↦ Subtype.ext (Subtype.ext ?_)
  rw [olSeriesMapHom, olSeriesMapHom, olSeriesMapHom, PowerSeries.coeff_map,
    PowerSeries.coeff_map, PowerSeries.coeff_map]; rfl

private lemma olSeriesMapHom_coe_poly {p : ℕ} [Fact p.Prime]
    {L₁ L₂ : IntermediateField ℚ_[p] ℂ_[p]} (hle : L₁ ≤ L₂)
    (W : Polynomial (OLRing p L₁)) :
    olSeriesMapHom hle W.toPowerSeries = (W.map (olMapRingHom hle)).toPowerSeries := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [olSeriesMapHom, PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_map]

private lemma evalOLHom_olSeriesMapHom {p : ℕ} [Fact p.Prime]
    {L₁ L₂ : IntermediateField ℚ_[p] ℂ_[p]} (hle : L₁ ≤ L₂)
    {z : ℂ_[p]} (hz : ‖z‖ < 1) (f : (OLRing p L₁)⟦X⟧) :
    evalOLHom hz (olSeriesMapHom hle f) = evalOLHom hz f := by
  have hopen : olToOpenDiscHom p L₂ (olSeriesMapHom hle f) = olToOpenDiscHom p L₁ f := by
    ext n
    simp [olToOpenDiscHom, olSeriesMapHom, olMapRingHom, olToCpHom]
  unfold evalOLHom
  simp only [RingHom.comp_apply, hopen]

instance olRing_isDomain (p : ℕ) [Fact p.Prime] (L : IntermediateField ℚ_[p] ℂ_[p]) :
    IsDomain (OLRing p L) :=
  Function.Injective.isDomain (olToCpHom p L) (by
    intro x y h
    exact Subtype.ext (Subtype.ext h))

/-- Ultrametric Gauss's lemma on `(OLRing p L)⟦X⟧`: if `ru` and `rv` are the first unit-coefficient
indices of `u` and `v`, then `ru + rv` is the first unit-coefficient index of `u * v`. -/
private lemma norm_coeff_mul_eq_one_of_first_units {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]}
    (u v : (OLRing p L)⟦X⟧) (ru rv : ℕ)
    (hu0 : ∀ i < ru, ‖((PowerSeries.coeff i u : OLRing p L) : L)‖ < 1)
    (hu1 : ‖((PowerSeries.coeff ru u : OLRing p L) : L)‖ = 1)
    (hv0 : ∀ j < rv, ‖((PowerSeries.coeff j v : OLRing p L) : L)‖ < 1)
    (hv1 : ‖((PowerSeries.coeff rv v : OLRing p L) : L)‖ = 1) :
    (∀ m < ru + rv, ‖((PowerSeries.coeff m (u * v) : OLRing p L) : L)‖ < 1) ∧
    ‖((PowerSeries.coeff (ru + rv) (u * v) : OLRing p L) : L)‖ = 1 := by
  let ι : OLRing p L →+* L := (OLRing p L).subtype
  have hterm_lt : ∀ {a b : ℕ}, (a < ru ∨ b < rv) →
      ‖ι (PowerSeries.coeff a u) * ι (PowerSeries.coeff b v)‖ < 1 := by
    intro a b hab
    rw [norm_mul]
    rcases hab with ha | hb
    · exact (mul_le_mul_of_nonneg_left (PowerSeries.coeff b v).2 (norm_nonneg _)).trans_lt
        (by simpa [ι] using hu0 a ha)
    · exact (mul_le_mul_of_nonneg_right (PowerSeries.coeff a u).2 (norm_nonneg _)).trans_lt
        (by simpa [ι] using hv0 b hb)
  have hsum_lt_one : ∀ (S : Finset (ℕ × ℕ)),
      (∀ x ∈ S, x.1 < ru ∨ x.2 < rv) →
      ‖∑ x ∈ S, ι (PowerSeries.coeff x.1 u) * ι (PowerSeries.coeff x.2 v)‖ < 1 := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, norm_zero]; exact zero_lt_one
    | insert a t hat ih =>
      rw [Finset.sum_insert hat]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (hterm_lt (hS a (Finset.mem_insert_self a t)))
          (ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)))
  refine ⟨fun m hm ↦ ?_, ?_⟩
  · change ‖ι (PowerSeries.coeff m (u * v))‖ < 1
    rw [PowerSeries.coeff_mul, map_sum]
    simp_rw [map_mul]
    refine hsum_lt_one _ fun x hx ↦ ?_
    have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    omega
  · change ‖ι (PowerSeries.coeff (ru + rv) (u * v))‖ = 1
    rw [PowerSeries.coeff_mul]
    have hsplit : Finset.antidiagonal (ru + rv) =
        insert (ru, rv) ((Finset.antidiagonal (ru + rv)).erase (ru, rv)) :=
      (Finset.insert_erase
        (show (ru, rv) ∈ Finset.antidiagonal (ru + rv) from Finset.mem_antidiagonal.mpr rfl)).symm
    rw [hsplit, Finset.sum_insert (Finset.notMem_erase _ _), map_add, map_mul, map_sum]
    simp_rw [map_mul]
    let A : L := ι (PowerSeries.coeff ru u) * ι (PowerSeries.coeff rv v)
    let B : L := ∑ x ∈ (Finset.antidiagonal (ru + rv)).erase (ru, rv),
      ι (PowerSeries.coeff x.1 u) * ι (PowerSeries.coeff x.2 v)
    change ‖A + B‖ = 1
    have hA : ‖A‖ = 1 := by
      rw [show A = ((PowerSeries.coeff ru u : OLRing p L) : L) *
        ((PowerSeries.coeff rv v : OLRing p L) : L) from rfl, norm_mul, hu1, hv1, mul_one]
    have hB : ‖B‖ < 1 := hsum_lt_one _ fun x hx ↦ by
      have hne : x ≠ (ru, rv) := (Finset.mem_erase.mp hx).1
      have hsum : x.1 + x.2 = ru + rv := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      rcases x with ⟨a, b⟩
      simp only [ne_eq, Prod.mk.injEq] at hne hsum ⊢
      omega
    have hle1 : ‖A + B‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max A B).trans (by rw [hA]; exact max_le le_rfl hB.le)
    have hge1 : 1 ≤ ‖A + B‖ := by
      have hu : ‖A‖ ≤ max ‖A + B‖ ‖-B‖ := by
        simpa only [add_neg_cancel_right] using IsUltrametricDist.norm_add_le_max (A + B) (-B)
      rw [hA, norm_neg] at hu
      rcases le_max_iff.mp hu with h1 | h2
      · exact h1
      · linarith
    exact le_antisymm hle1 hge1

private lemma exists_unitCoeff_mul {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    {u v : (OLRing p L)⟦X⟧}
    (hu : ∃ i, ‖((PowerSeries.coeff i u : OLRing p L) : L)‖ = 1)
    (hv : ∃ j, ‖((PowerSeries.coeff j v : OLRing p L) : L)‖ = 1) :
    ∃ m, ‖((PowerSeries.coeff m (u * v) : OLRing p L) : L)‖ = 1 := by
  let ru := Nat.find hu
  let rv := Nat.find hv
  refine ⟨ru + rv, (norm_coeff_mul_eq_one_of_first_units u v ru rv ?_ (Nat.find_spec hu) ?_
    (Nat.find_spec hv)).2⟩
  · intro i hi
    exact lt_of_le_of_ne (PowerSeries.coeff i u).2 (Nat.find_min hu hi)
  · intro j hj
    exact lt_of_le_of_ne (PowerSeries.coeff j v).2 (Nat.find_min hv hj)

private lemma exists_unitCoeff_pow {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] ℂ_[p]}
    {u : (OLRing p L)⟦X⟧}
    (hu : ∃ i, ‖((PowerSeries.coeff i u : OLRing p L) : L)‖ = 1) (e : ℕ) :
    ∃ m, ‖((PowerSeries.coeff m (u ^ e) : OLRing p L) : L)‖ = 1 := by
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih => rw [pow_succ]; exact exists_unitCoeff_mul ih hu

private lemma olNormalizeNoCommonZero_step (p : ℕ) [Fact p.Prime]
    {d : ℕ} (k₀ : Fin (d + 1)) :
    ∀ (N : ℕ) (L₁ : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L₁]
      (c₁ : Fin (d + 1) → (OLRing p L₁)⟦X⟧) (U₁ : (OLRing p L₁)⟦X⟧) (W₁ : Polynomial (OLRing p L₁)),
      IsUnit U₁ → W₁.Monic → W₁.natDegree = N →
      (∀ i < N, ‖((W₁.coeff i : OLRing p L₁) : L₁)‖ < 1) →
      c₁ k₀ = U₁ * W₁.toPowerSeries →
      ∃ (L' : IntermediateField ℚ_[p] ℂ_[p]) (_ : FiniteDimensional ℚ_[p] L')
        (hle : L₁ ≤ L') (D₁ : (OLRing p L')⟦X⟧) (c' : Fin (d + 1) → (OLRing p L')⟦X⟧),
        D₁ ≠ 0 ∧
        (∀ k : Fin (d + 1), olSeriesMapHom hle (c₁ k) = D₁ * c' k) ∧
        (∃ n₀ : ℕ, ‖((PowerSeries.coeff n₀ (c' k₀) : OLRing p L') : L')‖ = 1) ∧
        (∀ (z : ℂ_[p]) (hz : ‖z‖ < 1), ∃ k : Fin (d + 1), evalOLHom hz (c' k) ≠ 0) := by
  intro N
  induction N with
  | zero =>
    intro L₁ hFD₁ c₁ U₁ W₁ hU₁ hW₁_monic hW₁_deg _ hc₁_eq
    have hW₁_one : W₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hW₁_monic hW₁_deg
    rw [hW₁_one, Polynomial.coe_one, mul_one] at hc₁_eq
    refine ⟨L₁, hFD₁, le_rfl, 1, c₁, by
      intro h0
      have := congrArg (fun g : (OLRing p L₁)⟦X⟧ ↦ olToCpHom p L₁ (PowerSeries.constantCoeff g)) h0
      simp at this, fun k ↦ ?_, ⟨0, ?_⟩, fun z hz ↦ ⟨k₀, ?_⟩⟩
    · rw [one_mul, olSeriesMapHom_refl]
    · rw [hc₁_eq, PowerSeries.coeff_zero_eq_constantCoeff]
      exact (olPowerSeries_isUnit_iff U₁).mp hU₁
    · rw [hc₁_eq]
      have hn1 := norm_evalOLHom_eq_one_of_isUnit hz hU₁
      intro h0; rw [h0, norm_zero] at hn1; norm_num at hn1
  | succ N ih =>
    intro L₁ hFD₁ c₁ U₁ W₁ hU₁ hW₁_monic hW₁_deg hW₁_lt hc₁_eq
    by_cases hex_zero : ∃ z : ℂ_[p], ∃ hz : ‖z‖ < 1, ∀ k : Fin (d + 1), evalOLHom hz (c₁ k) = 0
    · obtain ⟨α, hα, hall0⟩ := hex_zero
      have hW₁_info := weierstrass_poly_roots_and_eval hU₁ hW₁_monic hW₁_deg hW₁_lt hc₁_eq
      have hα_root : Polynomial.eval α (Polynomial.map (olToCpHom p L₁) W₁) = 0 :=
        (hW₁_info.2.2.2.1 α hα).mp (hall0 k₀)
      let W_L₁ : Polynomial L₁ := W₁.map (Subring.subtype (OLRing p L₁))
      have hα_alg : IsIntegral L₁ α := by
        refine ⟨W_L₁, hW₁_monic.map _, ?_⟩
        rw [Polynomial.eval₂_eq_eval_map]
        have hmap_eq : W_L₁.map (algebraMap L₁ ℂ_[p]) = Polynomial.map (olToCpHom p L₁) W₁ := by
          simp [W_L₁, Polynomial.map_map]; rfl
        rw [hmap_eq]; exact hα_root
      have hL₂_ex : ∃ (L₂ : IntermediateField ℚ_[p] ℂ_[p]) (_ : FiniteDimensional ℚ_[p] L₂),
          L₁ ≤ L₂ ∧ α ∈ L₂ := by
        have _ : Algebra.IsIntegral ℚ_[p] L₁ := Algebra.IsIntegral.of_finite ℚ_[p] L₁
        have hα_Qp : IsIntegral ℚ_[p] α := isIntegral_trans (R := ℚ_[p]) α hα_alg
        let L_α : IntermediateField ℚ_[p] ℂ_[p] := IntermediateField.adjoin ℚ_[p] ({α} : Set ℂ_[p])
        have _ : FiniteDimensional ℚ_[p] L_α := IntermediateField.adjoin.finiteDimensional hα_Qp
        refine ⟨L₁ ⊔ L_α, IntermediateField.finiteDimensional_sup L₁ L_α, le_sup_left, ?_⟩
        exact (le_sup_right : L_α ≤ L₁ ⊔ L_α) (IntermediateField.mem_adjoin_simple_self ℚ_[p] α)
      obtain ⟨L₂, hFD₂, hle₁₂, hα_mem⟩ := hL₂_ex
      let α_L₂ : L₂ := ⟨α, hα_mem⟩
      have hα_L₂_lt : ‖α_L₂‖ < 1 := hα
      let α_OL : OLRing p L₂ := ⟨α_L₂, hα_L₂_lt.le⟩
      have hdiv_all : ∀ k : Fin (d + 1),
          ∃ q : (OLRing p L₂)⟦X⟧,
            olSeriesMapHom hle₁₂ (c₁ k) = (PowerSeries.X - PowerSeries.C α_OL) * q := by
        intro k
        obtain ⟨q, r, hr, hq_eq⟩ := olLinearDiv p L₂ (olSeriesMapHom hle₁₂ (c₁ k)) hα_L₂_lt
        have hr0 : r = 0 := by
          apply Subtype.ext; apply Subtype.ext
          change olToCpHom p L₂ r = 0
          rw [hr]
          have hev_eq : evalOLHom (show ‖(α_L₂ : ℂ_[p])‖ < 1 from hα)
              (olSeriesMapHom hle₁₂ (c₁ k)) = evalOLHom hα (c₁ k) :=
            evalOLHom_olSeriesMapHom hle₁₂ hα (c₁ k)
          exact hev_eq.trans (hall0 k)
        rw [hr0, map_zero, add_zero] at hq_eq
        exact ⟨q, hq_eq⟩
      choose c₂ hc₂_eq using hdiv_all
      let W₁_L₂ : Polynomial (OLRing p L₂) := W₁.map (olMapRingHom hle₁₂)
      have hW₁_L₂_monic : W₁_L₂.Monic := hW₁_monic.map _
      have hW₁_L₂_deg : W₁_L₂.natDegree = N + 1 :=
        (hW₁_monic.natDegree_map (olMapRingHom hle₁₂)).trans hW₁_deg
      have hW₁_L₂_root : W₁_L₂.IsRoot α_OL := by
        change Polynomial.eval α_OL W₁_L₂ = 0
        apply Subtype.ext; apply Subtype.ext
        change olToCpHom p L₂ (Polynomial.eval α_OL W₁_L₂) = 0
        have hcomp_map : W₁_L₂.map (olToCpHom p L₂) = W₁.map (olToCpHom p L₁) := by
          rw [Polynomial.map_map]; rfl
        have hev : olToCpHom p L₂ (Polynomial.eval α_OL W₁_L₂) =
            Polynomial.eval α (W₁_L₂.map (olToCpHom p L₂)) :=
          abstract_hom_eval (olToCpHom p L₂) W₁_L₂ α_OL
        rw [hev, hcomp_map]
        exact hα_root
      let U₂ : (OLRing p L₂)⟦X⟧ := olSeriesMapHom hle₁₂ U₁
      have hU₂ : IsUnit U₂ := hU₁.map _
      have hmul_k₀ : (PowerSeries.X - PowerSeries.C α_OL) * c₂ k₀ = U₂ * W₁_L₂.toPowerSeries := by
        rw [← hc₂_eq k₀]
        have hmap := congrArg (olSeriesMapHom hle₁₂) hc₁_eq
        rw [map_mul, olSeriesMapHom_coe_poly] at hmap
        exact hmap
      obtain ⟨W₂, hW₂_monic, hW₂_deg, hW₂_coeff, hc₂_k₀⟩ :=
        abstract_weierstrass_step_div hW₁_L₂_monic hW₁_L₂_deg hW₁_L₂_root hmul_k₀
      have hW₂_lt : ∀ i < N, ‖((W₂.coeff i : OLRing p L₂) : L₂)‖ < 1 := by
        intro i hi
        rw [hW₂_coeff i]
        have h1 : ‖((W₁_L₂.coeff (i + 1) : OLRing p L₂) : L₂)‖ < 1 := by
          have hc_eq : ((W₁_L₂.coeff (i + 1) : OLRing p L₂).1 : ℂ_[p]) =
              ((W₁.coeff (i + 1) : OLRing p L₁).1 : ℂ_[p]) := by
            dsimp [W₁_L₂]; rw [Polynomial.coeff_map]; rfl
          change ‖((W₁_L₂.coeff (i + 1) : OLRing p L₂).1 : ℂ_[p])‖ < 1
          rw [hc_eq]
          exact hW₁_lt (i + 1) (by omega)
        have h2 : ‖((α_OL * W₂.coeff (i + 1) : OLRing p L₂) : L₂)‖ < 1 := by
          change ‖α_L₂ * (W₂.coeff (i + 1) : L₂)‖ < 1
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_left (W₂.coeff (i + 1)).2 (norm_nonneg _)).trans_lt
            (by simpa using hα_L₂_lt)
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
      obtain ⟨L', hFD', hle₂, D₂, c', hD₂_ne, hfac₂, hunit', hno0⟩ :=
        @ih L₂ hFD₂ c₂ U₂ W₂ hU₂ hW₂_monic hW₂_deg hW₂_lt hc₂_k₀
      have hlin_map_ne : olSeriesMapHom hle₂ (PowerSeries.X - PowerSeries.C α_OL) ≠ 0 :=
        fun h0 ↦ abstract_X_sub_C_ne_zero α_OL
          (olSeriesMapHom_injective hle₂ (h0.trans (map_zero _).symm))
      refine ⟨L', hFD', hle₁₂.trans hle₂,
        olSeriesMapHom hle₂ (PowerSeries.X - PowerSeries.C α_OL) * D₂, c',
        abstract_series_mul_ne_zero hlin_map_ne hD₂_ne, fun k ↦ ?_, hunit', hno0⟩
      have h1 := olSeriesMapHom_comp hle₁₂ hle₂ (c₁ k)
      have h2 := congrArg (olSeriesMapHom hle₂) (hc₂_eq k)
      rw [RingHom.map_mul, hfac₂ k] at h2
      exact h1.trans (h2.trans (abstract_series_mul_assoc _ _ _).symm)
    · have hno0 : ∀ (z : ℂ_[p]) (hz : ‖z‖ < 1), ∃ k : Fin (d + 1), evalOLHom hz (c₁ k) ≠ 0 := by
        intro z hz; by_contra hall; exact hex_zero ⟨z, hz, fun k ↦ by
          by_contra hk; exact hall ⟨k, hk⟩⟩
      refine ⟨L₁, hFD₁, le_rfl, 1, c₁, by
        intro h0
        have := congrArg (fun g : (OLRing p L₁)⟦X⟧ ↦ olToCpHom p L₁ (PowerSeries.constantCoeff g)) h0
        simp at this, fun k ↦ ?_, ?_, hno0⟩
      · rw [one_mul, olSeriesMapHom_refl]
      · refine ⟨0 + (N + 1), ?_⟩
        rw [hc₁_eq]
        refine (norm_coeff_mul_eq_one_of_first_units U₁ W₁.toPowerSeries 0 (N + 1)
          (fun i hi ↦ absurd hi (Nat.not_lt_zero i)) ?_
          (fun j hj ↦ by rw [Polynomial.coeff_coe]; exact hW₁_lt j hj) ?_).2
        · rw [PowerSeries.coeff_zero_eq_constantCoeff]
          exact (olPowerSeries_isUnit_iff U₁).mp hU₁
        · rw [Polynomial.coeff_coe, ← hW₁_deg, ← Polynomial.leadingCoeff, hW₁_monic.leadingCoeff]
          exact norm_one

private lemma olNormalizeNoCommonZero (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    {d : ℕ} {c : Fin (d + 1) → (OLRing p L)⟦X⟧} (hc_ne : c ≠ 0) :
    ∃ (L' : IntermediateField ℚ_[p] ℂ_[p]) (_ : FiniteDimensional ℚ_[p] L')
      (hle : L ≤ L') (D : (OLRing p L')⟦X⟧) (c' : Fin (d + 1) → (OLRing p L')⟦X⟧),
      D ≠ 0 ∧
      (∀ k : Fin (d + 1), olSeriesMapHom hle (c k) = D * c' k) ∧
      (∃ (k₀ : Fin (d + 1)) (n₀ : ℕ), ‖((PowerSeries.coeff n₀ (c' k₀) : OLRing p L') : L')‖ = 1) ∧
      (∀ (z : ℂ_[p]) (hz : ‖z‖ < 1), ∃ k : Fin (d + 1), evalOLHom hz (c' k) ≠ 0) := by
  have hex_ne : ∃ (p_kn : Fin (d + 1) × ℕ),
      ((PowerSeries.coeff p_kn.2 (c p_kn.1) : OLRing p L) : L) ≠ 0 := by
    by_contra hall
    apply hc_ne
    funext k
    refine PowerSeries.ext fun n ↦ Subtype.ext ?_
    by_contra hne
    exact hall ⟨⟨k, n⟩, hne⟩
  obtain ⟨⟨k₀, n_max⟩, hmax_ne, hmax_le⟩ := exists_max_norm_in_interField p L
    (fun p_kn : Fin (d + 1) × ℕ ↦ ((PowerSeries.coeff p_kn.2 (c p_kn.1) : OLRing p L) : L))
    (B := 1) (fun p_kn ↦ (PowerSeries.coeff p_kn.2 (c p_kn.1)).2) hex_ne
  let π₀ : OLRing p L := PowerSeries.coeff n_max (c k₀)
  have hnorm_pos : 0 < ‖(π₀ : L)‖ := norm_pos_iff.mpr hmax_ne
  let c₀ : Fin (d + 1) → (OLRing p L)⟦X⟧ := fun k ↦ PowerSeries.mk fun n ↦
    ⟨((PowerSeries.coeff n (c k) : OLRing p L) : L) / (π₀ : L), by
      change ‖((PowerSeries.coeff n (c k) : OLRing p L) : L) / (π₀ : L)‖ ≤ 1
      rw [norm_div]; exact (div_le_one hnorm_pos).mpr (hmax_le ⟨k, n⟩)⟩
  have hc_eq : ∀ k, c k = PowerSeries.C π₀ * c₀ k := by
    intro k
    refine PowerSeries.ext fun n ↦ Subtype.ext ?_
    simp only [c₀, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact (mul_div_cancel₀ ((PowerSeries.coeff n (c k) : OLRing p L) : L) hmax_ne).symm
  have hunit₀ : ∃ n : ℕ, ‖((PowerSeries.coeff n (c₀ k₀) : OLRing p L) : L)‖ = 1 :=
    ⟨n_max, by simp [c₀, π₀, div_self hmax_ne]⟩
  obtain ⟨U₀, W₀, hU₀, hW₀_monic, hW₀_deg, hW₀_lt, hc₀_weier⟩ :=
    olPowerSeries_weierstrass_prep p L (c₀ k₀) hunit₀
  let N₀ := Nat.find hunit₀
  change W₀.natDegree = N₀ at hW₀_deg
  obtain ⟨L', hFD', hle', D₁, c', hD₁_ne, hfac₁, ⟨n₀, hn₀⟩, hno0⟩ :=
    olNormalizeNoCommonZero_step p k₀ N₀ L c₀ U₀ W₀ hU₀ hW₀_monic hW₀_deg hW₀_lt hc₀_weier
  have hCπ_ne : olSeriesMapHom hle' (PowerSeries.C π₀) ≠ 0 := by
    intro h0
    have h1 := olSeriesMapHom_injective hle' (h0.trans (map_zero _).symm)
    have hc0 := congrArg (fun g ↦ ((PowerSeries.coeff 0 g : OLRing p L) : L)) h1
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C,
      map_zero] at hc0
    exact hmax_ne hc0
  refine ⟨L', hFD', hle', olSeriesMapHom hle' (PowerSeries.C π₀) * D₁, c',
    abstract_series_mul_ne_zero hCπ_ne hD₁_ne, fun k ↦ ?_, ⟨k₀, n₀, hn₀⟩, hno0⟩
  have h1 := congrArg (olSeriesMapHom hle') (hc_eq k)
  rw [RingHom.map_mul, hfac₁ k] at h1
  exact h1.trans (abstract_series_mul_assoc _ _ _).symm

/-- **Universal Bézout Proportionality**: if `c₁, c₂ : Fin (d + 1) → (OLRing p L)⟦X⟧` vanish
simultaneously at `(z, u_z)` (`u_z ≠ 0`) for infinitely many open-disc points `z ∈ ℂ_[p]`
(`‖z‖ < 1`), and `c₁` is homogeneously irreducible over `FractionRing ((OLRing p L)⟦X⟧)`, then
`c₂ k * c₁ l = c₂ l * c₁ k` for all `k, l : Fin (d + 1)`. -/
private lemma universal_bezout_proportionality (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    {d : ℕ} (hd : 1 ≤ d)
    (c₁ c₂ : Fin (d + 1) → (OLRing p L)⟦X⟧)
    (hirr : IsHomogIrreducible hd
      (mapHomog (algebraMap ((OLRing p L)⟦X⟧) (FractionRing ((OLRing p L)⟦X⟧))) c₁))
    (hinf : Set.Infinite { z : ℂ_[p] | ∃ (hz : ‖z‖ < 1) (u : Fin 2 → ℂ_[p]),
      u ≠ 0 ∧ evalHomog (evalOLHom hz) c₁ u = 0 ∧ evalHomog (evalOLHom hz) c₂ u = 0 }) :
    ∀ k l : Fin (d + 1), c₂ k * c₁ l = c₂ l * c₁ k := by
  let R := (OLRing p L)⟦X⟧
  let K := FractionRing R
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  rcases isHomogIrreducible_dichotomy hd hirr with ⟨hd1, h10, h00⟩ | ⟨htop, hP_irr⟩
  · subst hd1
    have hc1_1 : c₁ 1 = 0 := hinj (by simpa [mapHomog] using h10)
    have hc1_0 : c₁ 0 ≠ 0 := fun h ↦ h00 (by change algebraMap R K (c₁ 0) = 0; rw [h, map_zero])
    have hc2_1 : c₂ 1 = 0 := by
      by_contra hne
      have hfin0 := finite_openDisc_zeros_of_ne_zero p L hc1_0
      have hfin2 := finite_openDisc_zeros_of_ne_zero p L hne
      refine hinf ((hfin0.union hfin2).subset ?_)
      rintro z ⟨hz, u, hu_ne, hev1, hev2⟩
      unfold evalHomog at hev1 hev2
      rw [Fin.sum_univ_two] at hev1 hev2
      simp only [Fin.val_zero, Fin.val_one, hc1_1, map_zero, zero_mul, add_zero, pow_zero,
        mul_one, Nat.sub_zero, Nat.sub_self, pow_one] at hev1 hev2
      rcases mul_eq_zero.mp hev1 with h0 | hu1
      · exact Or.inl ⟨hz, h0⟩
      · rw [hu1, mul_zero, zero_add] at hev2
        have hu0 : u 0 ≠ 0 := by
          intro h0; apply hu_ne; ext i; fin_cases i <;> assumption
        exact Or.inr ⟨hz, (mul_eq_zero.mp hev2).resolve_right hu0⟩
    intro k l
    fin_cases k <;> fin_cases l
    · rfl
    · simp [hc1_1, hc2_1]
    · simp [hc1_1, hc2_1]
    · rfl
  · rcases abstract_bezout_or_cross c₁ c₂ htop hP_irr with hcross | ⟨D, a_pol, b_pol, hD_ne, hbez_R⟩
    · exact hcross
    · exfalso
      have hcd_ne : c₁ ⟨d, Nat.lt_succ_self d⟩ ≠ 0 :=
        fun h0 ↦ htop (by change algebraMap R K (c₁ ⟨d, _⟩) = 0; rw [h0, map_zero])
      have hfinD := finite_openDisc_zeros_of_ne_zero p L hD_ne
      have hfincd := finite_openDisc_zeros_of_ne_zero p L hcd_ne
      refine hinf ((hfinD.union hfincd).subset ?_)
      rintro z ⟨hz, u, hu_ne, hev1, hev2⟩
      by_cases hu1 : u 1 = 0
      · right
        refine ⟨hz, ?_⟩
        have hu0 : u 0 ≠ 0 := by
          intro h0; apply hu_ne; ext i; fin_cases i <;> assumption
        have htop_only : evalHomog (evalOLHom hz) c₁ u =
            evalOLHom hz (c₁ ⟨d, Nat.lt_succ_self d⟩) * u 0 ^ d := by
          simp only [evalHomog]
          rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
          · simp
          · intro k _ hk
            have hlt : 1 ≤ d - k.1 := by
              have : k.1 ≠ d := fun h ↦ hk (Fin.ext h)
              omega
            rw [hu1, zero_pow (by omega), mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [htop_only] at hev1
        exact (mul_eq_zero.mp hev1).resolve_right (pow_ne_zero d hu0)
      · left
        refine ⟨hz, ?_⟩
        have hu_vec : ![u 0, u 1] = u := by ext i; fin_cases i <;> rfl
        have hP0 : Polynomial.eval (u 0 / u 1) ((toAffinePoly c₁).map (evalOLHom hz)) = 0 := by
          have := eval_toAffinePoly_mul_pow (evalOLHom hz) c₁ (u 0) hu1
          rw [hu_vec, hev1] at this
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero d hu1)
        have hQ0 : Polynomial.eval (u 0 / u 1) ((toAffinePoly c₂).map (evalOLHom hz)) = 0 := by
          have := eval_toAffinePoly_mul_pow (evalOLHom hz) c₂ (u 0) hu1
          rw [hu_vec, hev2] at this
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero d hu1)
        have hev_bez := congrArg (fun P : Polynomial R ↦
          Polynomial.eval (u 0 / u 1) (P.map (evalOLHom hz))) hbez_R
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hP0, hQ0,
          mul_zero, add_zero] at hev_bez
        exact hev_bez.symm

/-- If `q k * c l = q l * c k` in `(OLRing p L)⟦X⟧`, where `c` has a unit coefficient and no common
zero on `{z ∈ ℂ_[p] | ‖z‖ < 1}`, then over a finite extension `L'' ≥ L` inside `ℂ_[p]` there exists
an **integral** multiplier `g ∈ (OLRing p L'')⟦X⟧` such that `q_L'' k = g * c_L'' k` for all `k`. -/
private lemma exists_integral_multiplier_of_noCommonZero (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    {d : ℕ} (c q : Fin (d + 1) → (OLRing p L)⟦X⟧)
    (hcross : ∀ k l : Fin (d + 1), q k * c l = q l * c k)
    (hunit : ∃ (k₀ : Fin (d + 1)) (n₀ : ℕ),
      ‖((PowerSeries.coeff n₀ (c k₀) : OLRing p L) : L)‖ = 1)
    (hno0 : ∀ (z : ℂ_[p]) (hz : ‖z‖ < 1), ∃ l : Fin (d + 1), evalOLHom hz (c l) ≠ 0) :
    ∃ (L'' : IntermediateField ℚ_[p] ℂ_[p]) (_ : FiniteDimensional ℚ_[p] L'')
      (hle : L ≤ L'') (g : (OLRing p L'')⟦X⟧),
      ∀ k : Fin (d + 1), olSeriesMapHom hle (q k) = g * olSeriesMapHom hle (c k) := by
  obtain ⟨k₀, n₀, hn₀⟩ := hunit
  have hunit_k₀ : ∃ n : ℕ, ‖((PowerSeries.coeff n (c k₀) : OLRing p L) : L)‖ = 1 := ⟨n₀, hn₀⟩
  obtain ⟨U, W, hU, hW_monic, hW_deg, hW_lt, hc_weier⟩ :=
    olPowerSeries_weierstrass_prep p L (c k₀) hunit_k₀
  have hW_info := weierstrass_poly_roots_and_eval hU hW_monic hW_deg hW_lt hc_weier
  let W_Cp : Polynomial ℂ_[p] := Polynomial.map (olToCpHom p L) W
  have hW_Cp_monic : W_Cp.Monic := hW_info.1
  have hW_sp : W_Cp.Splits := IsAlgClosed.splits W_Cp
  let S_roots : Finset ℂ_[p] := W_Cp.roots.toFinset
  let L_sub : IntermediateField L ℂ_[p] := IntermediateField.adjoin L (S_roots : Set ℂ_[p])
  let L'' : IntermediateField ℚ_[p] ℂ_[p] := L_sub.restrictScalars ℚ_[p]
  have hle : L ≤ L'' := fun x hx ↦ L_sub.algebraMap_mem ⟨x, hx⟩
  let W_L : Polynomial L := W.map (Subring.subtype (OLRing p L))
  have hroots_int : ∀ x ∈ S_roots, IsIntegral L x := by
    intro x hx
    have hmem : x ∈ W_Cp.roots := Multiset.mem_toFinset.mp hx
    have hroot : Polynomial.eval x W_Cp = 0 := (Polynomial.mem_roots hW_Cp_monic.ne_zero).mp hmem
    refine ⟨W_L, hW_monic.map _, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map]
    have hmap : W_L.map (algebraMap L ℂ_[p]) = W_Cp := by
      simp [W_L, W_Cp, Polynomial.map_map]; rfl
    rw [hmap]; exact hroot
  have _ : FiniteDimensional L L_sub :=
    IntermediateField.finiteDimensional_adjoin fun x hx ↦ hroots_int x hx
  have hFD'' : FiniteDimensional ℚ_[p] L'' := by
    change FiniteDimensional ℚ_[p] L_sub
    exact Module.Finite.trans L L_sub
  have hroot_mem_OL : ∀ α ∈ W_Cp.roots, α ∈ L'' ∧ ‖α‖ < 1 := by
    intro α hα
    have hmem_S : α ∈ (S_roots : Set ℂ_[p]) := Multiset.mem_toFinset.mpr hα
    refine ⟨IntermediateField.subset_adjoin L (S_roots : Set ℂ_[p]) hmem_S,
      hW_info.2.2.1 α ((Polynomial.mem_roots hW_Cp_monic.ne_zero).mp hα)⟩
  let roots_sub : List { α : OLRing p L'' // ‖(α : L'')‖ < 1 } :=
    W_Cp.roots.toList.pmap
      (fun α h ↦ ⟨⟨⟨α, h.1⟩, h.2.le⟩, h.2⟩)
      (fun α hα ↦ hroot_mem_OL α (Multiset.mem_toList.mp hα))
  let roots_OL : List (OLRing p L'') := roots_sub.map Subtype.val
  have hroots_lt : ∀ α ∈ roots_OL, ‖(α : L'')‖ < 1 := by
    intro α hα
    obtain ⟨β, _, rfl⟩ := List.mem_map.mp hα
    exact β.2
  have hW_prod_OL : (W.map (olMapRingHom hle)).toPowerSeries =
      (roots_OL.map fun α ↦ PowerSeries.X - PowerSeries.C α).prod := by
    have hpoly_eq : W.map (olMapRingHom hle) =
        (roots_OL.map fun α ↦ Polynomial.X - Polynomial.C α).prod := by
      apply Polynomial.map_injective (olToCpHom p L'') (by
        intro x y h; exact Subtype.ext (Subtype.ext h))
      have hL : (W.map (olMapRingHom hle)).map (olToCpHom p L'') = W_Cp := by
        simp [W_Cp, Polynomial.map_map]; rfl
      rw [hL, hW_sp.eq_prod_roots_of_monic hW_Cp_monic]
      rw [← Multiset.coe_toList W_Cp.roots, Multiset.map_coe, Multiset.prod_coe]
      dsimp [roots_OL, roots_sub]
      have hlist : ∀ (l : List ℂ_[p]) (hl : ∀ α ∈ l, α ∈ L'' ∧ ‖α‖ < 1),
          (l.map fun α ↦ Polynomial.X - Polynomial.C α).prod =
          Polynomial.map (olToCpHom p L'')
            (((l.pmap (fun α (h : α ∈ L'' ∧ ‖α‖ < 1) ↦
              (⟨⟨⟨α, h.1⟩, h.2.le⟩, h.2⟩ : { α : OLRing p L'' // ‖(α : L'')‖ < 1 })) hl).map
              Subtype.val).map (fun α ↦ Polynomial.X - Polynomial.C α)).prod := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t iht =>
          simp only [List.pmap, List.map_cons, List.prod_cons, Polynomial.map_mul,
            Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          rw [← iht (fun α hα ↦ hl α (List.mem_cons_of_mem a hα))]
          rfl
      exact hlist W_Cp.roots.toList (fun α hα ↦ hroot_mem_OL α (Multiset.mem_toList.mp hα))
    rw [hpoly_eq]
    induction roots_OL with
    | nil => simp
    | cons a t iht =>
      simp only [List.map_cons, List.prod_cons, Polynomial.coe_mul, Polynomial.coe_sub,
        Polynomial.coe_X, Polynomial.coe_C, iht]
  let c'' : Fin (d + 1) → (OLRing p L'')⟦X⟧ := fun k ↦ olSeriesMapHom hle (c k)
  let q'' : Fin (d + 1) → (OLRing p L'')⟦X⟧ := fun k ↦ olSeriesMapHom hle (q k)
  let U'' : (OLRing p L'')⟦X⟧ := olSeriesMapHom hle U
  have hc''_ne : c'' k₀ ≠ 0 := by
    intro h0
    have hc_ne : c k₀ ≠ 0 := by
      intro hc; rw [hc, map_zero] at hn₀; simp at hn₀
    exact hc_ne (olSeriesMapHom_injective hle (h0.trans (map_zero _).symm))
  have hc''_fac : c'' k₀ = U'' * (roots_OL.map fun α ↦ PowerSeries.X - PowerSeries.C α).prod := by
    dsimp [c'', U'']
    have hmap := congrArg (olSeriesMapHom hle) hc_weier
    rw [map_mul, olSeriesMapHom_coe_poly, hW_prod_OL] at hmap
    exact hmap
  have hcross'' : ∀ l : Fin (d + 1), q'' k₀ * c'' l = q'' l * c'' k₀ := by
    intro l; dsimp [c'', q'']; rw [← map_mul, hcross k₀ l, map_mul]
  obtain ⟨g, hg⟩ := abstract_cancel_linear_list c'' q'' k₀ hc''_ne U'' (hU.map _) roots_OL
    hc''_fac hcross'' (fun α hα_mem h_cur hrel ↦ by
      have hα_lt : ‖(α : L'')‖ < 1 := hroots_lt α hα_mem
      have hα_Cp : ‖((α : L'') : ℂ_[p])‖ < 1 := hα_lt
      obtain ⟨l₁, hl₁⟩ := hno0 ((α : L'') : ℂ_[p]) hα_Cp
      have hl₁'' : evalOLHom hα_Cp (c'' l₁) ≠ 0 := by
        rwa [evalOLHom_olSeriesMapHom hle hα_Cp]
      obtain ⟨w, hw⟩ := hrel l₁
      have hev := congrArg (evalOLHom hα_Cp) hw
      have hXα0 : evalOLHom hα_Cp (PowerSeries.X - PowerSeries.C α) = 0 := by
        rw [map_sub, evalOLHom_X, evalOLHom_C]
        exact sub_self _
      rw [map_mul, map_mul, hXα0, zero_mul] at hev
      have hh0 : evalOLHom hα_Cp h_cur = 0 := (mul_eq_zero.mp hev).resolve_right hl₁''
      obtain ⟨q_next, r_next, hr_next, hdiv_next⟩ := olLinearDiv p L'' h_cur hα_lt
      have hr0 : r_next = 0 := by
        apply Subtype.ext; apply Subtype.ext
        exact hr_next.trans hh0
      have hα_eq : (⟨(α : L''), hα_lt.le⟩ : OLRing p L'') = α := Subtype.ext rfl
      rw [hr0, map_zero, add_zero, hα_eq] at hdiv_next
      exact ⟨q_next, hdiv_next⟩)
  exact ⟨L'', hFD'', hle, g, hg⟩

end OpenDiscLinearDivAndFiniteZeros

section TorsionSubstOnOL

private lemma summable_torsionSubstCoeff (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    {ξ : L} (hξ1 : ‖ξ‖ ≤ 1) (hξ_sub : ‖ξ - 1‖ < 1)
    (f : (OLRing p L)⟦X⟧) (m : ℕ) :
    Summable (fun k : ℕ ↦
      ((PowerSeries.coeff (m + k) f : OLRing p L) : L) *
        (Nat.choose (m + k) m : L) * (ξ - 1) ^ k * ξ ^ m) := by
  have _ : CompleteSpace L := interField_completeSpace p L
  refine Summable.of_norm_bounded (g := fun k : ℕ ↦ ‖ξ - 1‖ ^ k)
    (summable_geometric_of_lt_one (norm_nonneg _) hξ_sub) fun k ↦ ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
  have h1 : ‖((PowerSeries.coeff (m + k) f : OLRing p L) : L)‖ ≤ 1 :=
    (PowerSeries.coeff (m + k) f).2
  have h2 : ‖(Nat.choose (m + k) m : L)‖ ≤ 1 := norm_natCast_le_one_ultra _
  have h3 : ‖ξ‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hξ1
  calc ‖((PowerSeries.coeff (m + k) f : OLRing p L) : L)‖ *
      ‖(Nat.choose (m + k) m : L)‖ * ‖ξ - 1‖ ^ k * ‖ξ‖ ^ m
      ≤ 1 * 1 * ‖ξ - 1‖ ^ k * 1 := by gcongr
    _ = ‖ξ - 1‖ ^ k := by ring

private def torsionSubstFun (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    {ξ : L} (hξ1 : ‖ξ‖ ≤ 1) (hξ_sub : ‖ξ - 1‖ < 1)
    (f : (OLRing p L)⟦X⟧) : (OLRing p L)⟦X⟧ :=
  PowerSeries.mk fun m ↦
    ⟨∑' k : ℕ, ((PowerSeries.coeff (m + k) f : OLRing p L) : L) *
      (Nat.choose (m + k) m : L) * (ξ - 1) ^ k * ξ ^ m, by
      refine norm_tsum_le_of_forall_le zero_le_one
        (summable_torsionSubstCoeff p L hξ1 hξ_sub f m) fun k ↦ ?_
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      have h1 : ‖((PowerSeries.coeff (m + k) f : OLRing p L) : L)‖ ≤ 1 :=
        (PowerSeries.coeff (m + k) f).2
      have h2 : ‖(Nat.choose (m + k) m : L)‖ ≤ 1 := norm_natCast_le_one_ultra _
      have h3 : ‖ξ - 1‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hξ_sub.le
      have h4 : ‖ξ‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) hξ1
      calc _ ≤ (1 : ℝ) * 1 * 1 * 1 := by gcongr
        _ = 1 := by ring⟩

private lemma evalOLHom_torsionSubstFun (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    {ξ : L} (hξ1 : ‖ξ‖ ≤ 1) (hξ_sub : ‖ξ - 1‖ < 1)
    (f : (OLRing p L)⟦X⟧) {z : ℂ_[p]} (hz : ‖z‖ < 1) :
    have hz' : ‖(L.val ξ - 1) + L.val ξ * z‖ < 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt hξ_sub ((norm_mul _ _).trans_lt
          ((mul_le_mul_of_nonneg_right hξ1 (norm_nonneg z)).trans_lt (by simpa using hz))))
    evalOLHom hz (torsionSubstFun p L hξ1 hξ_sub f) =
      evalOLHom hz' f := by
  intro hz'
  let a : ℂ_[p] := L.val ξ - 1
  let b : ℂ_[p] := L.val ξ * z
  have ha : ‖a‖ < 1 := hξ_sub
  have hb : ‖b‖ < 1 := (norm_mul _ _).trans_lt
    ((mul_le_mul_of_nonneg_right hξ1 (norm_nonneg z)).trans_lt (by simpa using hz))
  let r : ℝ := max ‖a‖ ‖b‖
  have hr0 : 0 ≤ r := le_max_of_le_left (norm_nonneg a)
  have hr1 : r < 1 := max_lt ha hb
  let F : ℕ × ℕ → ℂ_[p] := fun mk ↦
    olToCpHom p L (PowerSeries.coeff (mk.1 + mk.2) f) *
      (Nat.choose (mk.1 + mk.2) mk.1 : ℂ_[p]) * a ^ mk.2 * b ^ mk.1
  have hF_norm : ∀ mk : ℕ × ℕ, ‖F mk‖ ≤ r ^ mk.1 * r ^ mk.2 := by
    intro ⟨m, k⟩
    dsimp [F]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 : ‖olToCpHom p L (PowerSeries.coeff (m + k) f)‖ ≤ 1 :=
      norm_olToCpHom_le_one (PowerSeries.coeff (m + k) f)
    have h2 : ‖(Nat.choose (m + k) m : ℂ_[p])‖ ≤ 1 := norm_natCast_le_one_ultra _
    have h3 : ‖a‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg a) (le_max_left _ _) k
    have h4 : ‖b‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg b) (le_max_right _ _) m
    calc _ ≤ 1 * 1 * r ^ k * r ^ m := by gcongr
      _ = r ^ m * r ^ k := by ring
  have hgeom : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hF_sum : Summable F := by
    refine Summable.of_norm_bounded (g := fun mk : ℕ × ℕ ↦ r ^ mk.1 * r ^ mk.2) ?_ hF_norm
    exact Summable.mul_of_nonneg hgeom hgeom (fun _ ↦ pow_nonneg hr0 _) (fun _ ↦ pow_nonneg hr0 _)
  have hLHS : evalOLHom hz (torsionSubstFun p L hξ1 hξ_sub f) =
      ∑' m : ℕ, ∑' k : ℕ, F (m, k) := by
    change (∑' m : ℕ,
      olToCpHom p L (PowerSeries.coeff m (torsionSubstFun p L hξ1 hξ_sub f)) * z ^ m) = _
    refine tsum_congr fun m ↦ ?_
    dsimp [torsionSubstFun]
    rw [PowerSeries.coeff_mk]
    let ιL : L →L[ℚ_[p]] ℂ_[p] :=
      { toLinearMap := L.val.toLinearMap
        cont := LinearMap.continuous_of_finiteDimensional L.val.toLinearMap }
    have hmap := ((summable_torsionSubstCoeff p L hξ1 hξ_sub f m).hasSum.map ιL ιL.continuous).tsum_eq.symm
    change ιL (∑' k : ℕ, _) * z ^ m = _
    rw [hmap, ← tsum_mul_right]
    refine tsum_congr fun k ↦ ?_
    change L.val (((PowerSeries.coeff (m + k) f : OLRing p L) : L) *
      (Nat.choose (m + k) m : L) * (ξ - 1) ^ k * ξ ^ m) * z ^ m = F (m, k)
    rw [map_mul, map_mul, map_mul, map_natCast, map_pow, map_sub, map_one, map_pow]
    change olToCpHom p L (PowerSeries.coeff (m + k) f) * (Nat.choose (m + k) m : ℂ_[p]) *
      a ^ k * (L.val ξ) ^ m * z ^ m = F (m, k)
    dsimp [F, a, b]
    rw [mul_pow]
    ring
  have hSigma_ext : ∀ {n₁ n₂ : ℕ} {i₁ : Fin (n₁ + 1)} {i₂ : Fin (n₂ + 1)},
      n₁ = n₂ → i₁.1 = i₂.1 → (⟨n₁, i₁⟩ : Σ n : ℕ, Fin (n + 1)) = ⟨n₂, i₂⟩ := by
    rintro n _ ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ rfl hv
    dsimp at hv
    subst hv
    rfl
  let e : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨n, m⟩ ↦ (m.1, n - m.1)
      invFun := fun ⟨m, k⟩ ↦ ⟨m + k, ⟨m, by omega⟩⟩
      left_inv := fun ⟨n, m⟩ ↦ hSigma_ext (by omega) rfl
      right_inv := fun ⟨m, k⟩ ↦ Prod.ext rfl (by dsimp; omega) }
  have hRHS : evalOLHom hz' f = ∑' s : (Σ n : ℕ, Fin (n + 1)), F (e s) := by
    have hcomp_sum : Summable (fun s : (Σ n : ℕ, Fin (n + 1)) ↦ F (e s)) :=
      hF_sum.comp_injective e.injective
    rw [hcomp_sum.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    change (∑' n : ℕ, olToCpHom p L (PowerSeries.coeff n f) * (a + b) ^ n) = _
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype, show a + b = b + a from add_comm a b, add_pow, Finset.mul_sum]
    dsimp [e]
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ F (m, n - m))]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    dsimp [F]
    have hadd : m + (n - m) = n := by omega
    rw [hadd]
    ring
  rw [hLHS, ← Summable.tsum_prod hF_sum, hRHS, Equiv.tsum_eq e F]

private lemma constantCoeff_torsionSubstFun (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    {ξ : L} (hξ1 : ‖ξ‖ ≤ 1) (hξ_sub : ‖ξ - 1‖ < 1)
    (f : (OLRing p L)⟦X⟧) :
    have hξ_Cp : ‖L.val ξ - 1‖ < 1 := hξ_sub
    olToCpHom p L (PowerSeries.constantCoeff (torsionSubstFun p L hξ1 hξ_sub f)) =
      evalOLHom hξ_Cp f := by
  intro hξ_Cp
  have h0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
  have hev := evalOLHom_torsionSubstFun p L hξ1 hξ_sub f h0
  have hzero_eval : ∀ g : (OLRing p L)⟦X⟧,
      evalOLHom h0 g = olToCpHom p L (PowerSeries.constantCoeff g) := by
    intro g
    unfold evalOLHom
    rw [RingHom.comp_apply, evalDiscHom_zero_eq_coeff_zero]
    change PowerSeries.coeff 0 (PowerSeries.map (olToCpHom p L) g) = _
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]
  rw [← hzero_eval]
  simpa only [mul_zero, add_zero] using hev

end TorsionSubstOnOL

section CyclotomicGaloisConjugacy

/-- Every `ℚ_[p]`-algebra embedding of a finite extension `E / ℚ_[p]` inside `ℂ_[p]` is an
isometry `‖σ x‖ = ‖(x : ℂ_[p])‖`. -/
private lemma norm_algHom_interField_eq (p : ℕ) [Fact p.Prime]
    (E : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] E]
    (σ : E →ₐ[ℚ_[p]] ℂ_[p]) (x : E) :
    ‖σ x‖ = ‖(x : ℂ_[p])‖ := by
  have hbound : ∀ (F : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] F]
      (τ : F →ₐ[ℚ_[p]] ℂ_[p]) (y : F), ‖τ y‖ ≤ ‖(y : ℂ_[p])‖ := by
    intro F _ τ y
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let τL : F →L[ℚ_[p]] ℂ_[p] :=
        { toLinearMap := τ.toLinearMap
          cont := LinearMap.continuous_of_finiteDimensional τ.toLinearMap }
      have hC_le : ∀ z : F, ‖τ z‖ ≤ ‖τL‖ * ‖z‖ := fun z ↦ τL.le_opNorm z
      by_contra hgt
      have hlt : ‖y‖ < ‖τ y‖ := lt_of_not_ge hgt
      have hrat : 1 < ‖τ y‖ / ‖y‖ := (one_lt_div hy_pos).mpr hlt
      obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hrat).eventually
        (Filter.eventually_gt_atTop ‖τL‖)).exists
      have hpow := hC_le (y ^ k)
      rw [map_pow, norm_pow, norm_pow] at hpow
      have hdiv : (‖τ y‖ / ‖y‖) ^ k ≤ ‖τL‖ := by
        rw [div_pow]
        exact (div_le_iff₀ (pow_pos hy_pos k)).mpr hpow
      linarith
  have h1 : ‖σ x‖ ≤ ‖(x : ℂ_[p])‖ := hbound E σ x
  let E' : IntermediateField ℚ_[p] ℂ_[p] := σ.fieldRange
  let e : E ≃ₐ[ℚ_[p]] E' := AlgEquiv.ofInjectiveField σ
  have _ : FiniteDimensional ℚ_[p] E' := LinearEquiv.finiteDimensional e.toLinearEquiv
  let τ : E' →ₐ[ℚ_[p]] ℂ_[p] := E.val.comp e.symm.toAlgHom
  have h2 := hbound E' τ (e x)
  have hτx : τ (e x) = (x : ℂ_[p]) := by
    change E.val (e.symm (e x)) = (x : ℂ_[p])
    rw [e.symm_apply_apply]
    rfl
  have hex : ((e x : E') : ℂ_[p]) = σ x := rfl
  rw [hτx, hex] at h2
  exact le_antisymm h1 h2

/-- Every `z ∈ primRootSet p m ι` has exact norm power `‖z‖ ^ (p ^ m * (p - 1)) = p⁻¹`. -/
private lemma norm_primRootSet_pow (p m : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    {z : ℂ_[p]} (hz : z ∈ primRootSet p m ι) :
    ‖z‖ ^ (p ^ m * (p - 1)) = (p : ℝ)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hnorm_eq : ∀ z' ∈ primRootSet p m ι, ‖z'‖ = ‖z‖ := by
    intro z' hz'
    have hle_of_mem : ∀ {u v : ℂ_[p]},
        u ∈ primRootSet p m ι → v ∈ primRootSet p m ι → ‖v‖ ≤ ‖u‖ := by
      intro u v hu_mem hv_mem
      have hu := mem_primRootSet_isPrimitiveRoot ι hu_mem
      have hv := mem_primRootSet_isPrimitiveRoot ι hv_mem
      obtain ⟨k, _, hpow⟩ := hu.eq_pow_of_pow_eq_one hv.pow_eq_one
      have hgeom : 1 + v - 1 = ((1 + u) - 1) * ∑ i ∈ Finset.range k, (1 + u) ^ i := by
        rw [← hpow, mul_comm, geom_sum_mul]
      have hu1 : ‖1 + u‖ ≤ 1 :=
        (IsUltrametricDist.norm_add_le_max 1 u).trans
          (by rw [norm_one]; exact max_le le_rfl (mem_primRootSet_norm_lt_one ι hu_mem).le)
      have hsum_le : ‖∑ i ∈ Finset.range k, (1 + u) ^ i‖ ≤ 1 :=
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ ↦ by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu1
      have hv_eq : v = u * ∑ i ∈ Finset.range k, (1 + u) ^ i := by
        linear_combination hgeom
      rw [hv_eq, norm_mul]
      exact (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg u)).trans (mul_one _).le
    exact le_antisymm (hle_of_mem hz hz') (hle_of_mem hz' hz)
  have h0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
  have hev := congrArg (evalDiscHom h0) (phiStepDisc_eq_prod_primRootSet p m ι)
  have hphi0 : evalDiscHom h0 (phiStepDisc (K := ℂ_[p]) p m) = (p : ℂ_[p]) := by
    unfold phiStepDisc
    rw [map_sum]
    have hterm : ∀ h ∈ Finset.range p,
        evalDiscHom h0 ((1 + discX ℂ_[p]) ^ (p ^ m * h)) = 1 := by
      intro h _
      rw [map_pow, map_add, map_one, evalDiscHom_X, add_zero, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hphi0, map_prod] at hev
  have hnorm_ev := congrArg norm hev
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← PadicComplex.coe_natCast, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
      PadicComplex.norm_extends, PadicAlgCl.norm_extends, Padic.norm_p]
  rw [hp_norm, norm_prod] at hnorm_ev
  have hprod_eq : (∏ x ∈ primRootSet p m ι, ‖evalDiscHom h0 (discX ℂ_[p] - discC x)‖) =
      ‖z‖ ^ (p ^ m * (p - 1)) := by
    have hterm : ∀ x ∈ primRootSet p m ι,
        ‖evalDiscHom h0 (discX ℂ_[p] - discC x)‖ = ‖z‖ := by
      intro x hx
      rw [map_sub, evalDiscHom_X, evalDiscHom_C, zero_sub, norm_neg]
      exact hnorm_eq x hx
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, card_primRootSet]
  linarith

/-- Cyclotomic annihilating polynomial and integrality over `ℚ_[p]` for `z ∈ primRootSet p m ι`. -/
private lemma isIntegral_and_cycPoly_primRootSet (p m : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    {z : ℂ_[p]} (hz : z ∈ primRootSet p m ι) :
    ∃ P_cyc : Polynomial ℚ_[p],
      P_cyc ≠ 0 ∧ P_cyc.natDegree = p ^ m * (p - 1) ∧
      Polynomial.aeval z P_cyc = 0 ∧ IsIntegral ℚ_[p] z := by
  have hp : p.Prime := Fact.out
  let P_cyc : Polynomial ℚ_[p] :=
    ∑ h ∈ Finset.range p, (Polynomial.X + 1 : Polynomial ℚ_[p]) ^ (p ^ m * h)
  have hP_deg : P_cyc.natDegree = p ^ m * (p - 1) := by
    have hX1_deg : (Polynomial.X + 1 : Polynomial ℚ_[p]).natDegree = 1 :=
      Polynomial.natDegree_X_add_C 1
    have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_lt.le).symm
    have hgen : ∀ k : ℕ, k = (p - 1) + 1 →
        (∑ h ∈ Finset.range k, (Polynomial.X + 1 : Polynomial ℚ_[p]) ^ (p ^ m * h)) =
          (∑ h ∈ Finset.range (p - 1), (Polynomial.X + 1) ^ (p ^ m * h)) +
            (Polynomial.X + 1) ^ (p ^ m * (p - 1)) := by
      rintro _ rfl; exact Finset.sum_range_succ _ (p - 1)
    rw [show P_cyc = _ from hgen p hp_eq, add_comm]
    have htop : ((Polynomial.X + 1 : Polynomial ℚ_[p]) ^ (p ^ m * (p - 1))).natDegree =
        p ^ m * (p - 1) := by rw [Polynomial.natDegree_pow, hX1_deg, mul_one]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, htop]
    rw [htop]
    have hpos : 0 < p ^ m * (p - 1) :=
      Nat.mul_pos (pow_pos hp.pos m) (Nat.sub_pos_of_lt hp.one_lt)
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hpos, fun h hh ↦ ?_⟩
    dsimp
    rw [Polynomial.natDegree_pow, hX1_deg, mul_one]
    exact Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hh) (pow_pos hp.pos m)
  have hP_ne : P_cyc ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hP_deg
    have : 0 < p ^ m * (p - 1) := Nat.mul_pos (pow_pos hp.pos m) (Nat.sub_pos_of_lt hp.one_lt)
    omega
  have hz_aeval : Polynomial.aeval z P_cyc = 0 := by
    have hprim := mem_primRootSet_isPrimitiveRoot ι hz
    have hprim_p : IsPrimitiveRoot ((1 + z) ^ (p ^ m)) p := by
      refine ⟨?_, fun l hl ↦ ?_⟩
      · rw [← pow_mul, ← pow_succ, hprim.pow_eq_one]
      · rw [← pow_mul] at hl
        have hdvd := hprim.dvd_of_pow_eq_one (p ^ m * l) hl
        rw [pow_succ] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos m)).mp hdvd
    simp only [P_cyc, map_sum, map_pow, map_add, Polynomial.aeval_X, map_one]
    have h1 : ∀ h : ℕ, (z + 1) ^ (p ^ m * h) = ((1 + z) ^ (p ^ m)) ^ h := by
      intro h; rw [add_comm z 1, pow_mul]
    simp_rw [h1]
    exact hprim_p.geom_sum_eq_zero hp.one_lt
  exact ⟨P_cyc, hP_ne, hP_deg, hz_aeval, isAlgebraic_iff_isIntegral.mp ⟨P_cyc, hP_ne, hz_aeval⟩⟩

/-- Exact cyclotomic degree `[ℚ_[p](z) : ℚ_[p]] = p^m (p - 1)` for `z ∈ primRootSet p m ι`. -/
private lemma finrank_adjoin_primRootSet (p m : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    {z : ℂ_[p]} (hz : z ∈ primRootSet p m ι) :
    Module.finrank ℚ_[p] (IntermediateField.adjoin ℚ_[p] ({z} : Set ℂ_[p])) =
      p ^ m * (p - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨P_cyc, hP_ne, hP_deg, hz_aeval, hz_int⟩ :=
    isIntegral_and_cycPoly_primRootSet p m ι hz
  let E := IntermediateField.adjoin ℚ_[p] ({z} : Set ℂ_[p])
  have _ : FiniteDimensional ℚ_[p] E := IntermediateField.adjoin.finiteDimensional hz_int
  let μ := minpoly ℚ_[p] z
  have hμ_monic : μ.Monic := minpoly.monic hz_int
  have hμ_irr : Irreducible μ := minpoly.irreducible hz_int
  have hμ_dvd : μ ∣ P_cyc := minpoly.dvd ℚ_[p] z hz_aeval
  have hdeg_le : μ.natDegree ≤ p ^ m * (p - 1) :=
    (Polynomial.natDegree_le_of_dvd hμ_dvd hP_ne).trans_eq hP_deg
  have hfin_eq : Module.finrank ℚ_[p] E = μ.natDegree :=
    IntermediateField.adjoin.finrank hz_int
  let μ_Cp : Polynomial ℂ_[p] := μ.map (algebraMap ℚ_[p] ℂ_[p])
  have hμ_Cp_monic : μ_Cp.Monic := hμ_monic.map _
  have hμ_Cp_sp : μ_Cp.Splits := IsAlgClosed.splits μ_Cp
  have hμ_Cp_deg : μ_Cp.natDegree = μ.natDegree := hμ_monic.natDegree_map _
  have hcard_roots : μ_Cp.roots.card = μ.natDegree :=
    hμ_Cp_sp.natDegree_eq_card_roots.symm.trans hμ_Cp_deg
  let pb : PowerBasis ℚ_[p] E := IntermediateField.adjoin.powerBasis hz_int
  have hpb_val : E.val pb.gen = z := IntermediateField.AdjoinSimple.algebraMap_gen ℚ_[p] z
  have hpb_min : minpoly ℚ_[p] pb.gen = μ := by
    have h1 := minpoly.algHom_eq E.val E.val.injective pb.gen
    rw [hpb_val] at h1
    exact h1.symm
  have hroot_norm : ∀ r ∈ μ_Cp.roots, ‖r‖ = ‖z‖ := by
    intro r hr
    have hr_eval : Polynomial.aeval r μ = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact (Polynomial.mem_roots hμ_Cp_monic.ne_zero).mp hr
    rw [← hpb_min] at hr_eval
    let σ : E →ₐ[ℚ_[p]] ℂ_[p] := pb.lift r hr_eval
    have hσ : σ pb.gen = r := pb.lift_gen r hr_eval
    rw [← hσ, norm_algHom_interField_eq p E σ pb.gen, ← hpb_val]
    rfl
  have hμ_prod := hμ_Cp_sp.eq_prod_roots_of_monic hμ_Cp_monic
  have hcoeff0_norm : ‖μ.coeff 0‖ = ‖z‖ ^ μ.natDegree := by
    have hc0 : algebraMap ℚ_[p] ℂ_[p] (μ.coeff 0) = Polynomial.eval (0 : ℂ_[p]) μ_Cp := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    have hnorm_alg : ‖algebraMap ℚ_[p] ℂ_[p] (μ.coeff 0)‖ = ‖μ.coeff 0‖ :=
      PadicComplex.norm_extends' p (μ.coeff 0)
    rw [← hnorm_alg, hc0, hμ_prod]
    have hmult_eval : ∀ (s : Multiset ℂ_[p]),
        (∀ r ∈ s, ‖r‖ = ‖z‖) →
        ‖Polynomial.eval (0 : ℂ_[p]) (s.map fun a ↦ Polynomial.X - Polynomial.C a).prod‖ =
          ‖z‖ ^ s.card := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a t iht =>
        simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, zero_sub, norm_mul, norm_neg, Multiset.card_cons,
          pow_succ']
        rw [hs a (Multiset.mem_cons_self a t), iht fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)]
    rw [hmult_eval μ_Cp.roots hroot_norm, hcard_roots]
  have hz_ne : z ≠ 0 := by
    intro h0
    have hprim := mem_primRootSet_isPrimitiveRoot ι hz
    rw [h0, add_zero] at hprim
    have := hprim.eq_orderOf
    rw [orderOf_one] at this
    have hgt : 1 < p ^ (m + 1) := one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero m)
    omega
  have hc0_ne : μ.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨Q, hQ⟩ := Polynomial.X_dvd_iff.mpr h0
    rcases hμ_irr.isUnit_or_isUnit hQ with hXu | hQu
    · exact Polynomial.not_isUnit_X hXu
    · obtain ⟨u, rfl⟩ := hQu
      have haev' : Polynomial.aeval z μ = 0 := minpoly.aeval ℚ_[p] z
      rw [hQ, map_mul, Polynomial.aeval_X] at haev'
      have hu_ne : Polynomial.aeval z (↑u : Polynomial ℚ_[p]) ≠ 0 :=
        (u.isUnit.map (Polynomial.aeval z).toMonoidHom).ne_zero
      exact hz_ne ((mul_eq_zero.mp haev').resolve_right hu_ne)
  have hval := Padic.norm_eq_zpow_neg_valuation hc0_ne
  let N_cyc := p ^ m * (p - 1)
  have hpow : ‖μ.coeff 0‖ ^ N_cyc = ((p : ℝ)⁻¹) ^ μ.natDegree := by
    calc ‖μ.coeff 0‖ ^ N_cyc = (‖z‖ ^ μ.natDegree) ^ N_cyc :=
          congrArg (fun x : ℝ ↦ x ^ N_cyc) hcoeff0_norm
      _ = (‖z‖ ^ N_cyc) ^ μ.natDegree := by rw [← pow_mul, mul_comm, pow_mul]
      _ = ((p : ℝ)⁻¹) ^ μ.natDegree := by rw [norm_primRootSet_pow p m ι hz]
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt1
  rw [hval, ← zpow_natCast, ← zpow_mul, inv_pow, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul,
    mul_neg_one] at hpow
  have hexp : -(μ.coeff 0).valuation * (N_cyc : ℤ) = -(μ.natDegree : ℤ) :=
    zpow_right_injective₀ hp_pos hp_gt1.ne' hpow
  have hdeg_pos : 0 < μ.natDegree := minpoly.natDegree_pos hz_int
  have hN_pos : (0 : ℤ) < (N_cyc : ℤ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (pow_pos hp.pos m) (Nat.sub_pos_of_lt hp.one_lt))
  have hval_pos : 1 ≤ (μ.coeff 0).valuation := by
    have : (μ.coeff 0).valuation * (N_cyc : ℤ) = (μ.natDegree : ℤ) := by linarith
    by_contra hle0
    have : (μ.coeff 0).valuation * (N_cyc : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) hN_pos.le
    omega
  have hdeg_ge : N_cyc ≤ μ.natDegree := by
    have : (1 : ℤ) * (N_cyc : ℤ) ≤ (μ.coeff 0).valuation * (N_cyc : ℤ) :=
      mul_le_mul_of_nonneg_right hval_pos hN_pos.le
    have heq : (μ.coeff 0).valuation * (N_cyc : ℤ) = (μ.natDegree : ℤ) := by linarith
    rw [one_mul, heq] at this
    exact Int.ofNat_le.mp this
  rw [hfin_eq]
  exact le_antisymm hdeg_le hdeg_ge

/-- Lifting-the-exponent identity for `(1 + p^2)^(p^r)` valid uniformly for **all** primes `p ≥ 2`
(including `p = 2`). -/
private lemma one_add_p_sq_pow_prime_pow {p : ℕ} (hp : p.Prime) (r : ℕ) :
    ∃ m_r : ℕ, (1 + p ^ 2) ^ (p ^ r) = 1 + p ^ (r + 2) * (1 + p * m_r) := by
  induction r with
  | zero => exact ⟨0, by simp⟩
  | succ r ih =>
    obtain ⟨m_r, hm⟩ := ih
    rw [pow_succ p r, pow_mul (1 + p ^ 2) (p ^ r) p, hm]
    let A : ℕ := p ^ (r + 2) * (1 + p * m_r)
    change ∃ m_next : ℕ, (1 + A) ^ p = 1 + p ^ (r + 3) * (1 + p * m_next)
    rw [add_comm 1 A, add_pow]
    have hsplit0 : Finset.range (p + 1) =
        insert 0 (insert 1 (((Finset.range (p + 1)).erase 0).erase 1)) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_erase]
      have := hp.one_lt
      omega
    have h01 : (0 : ℕ) ∉ insert 1 (((Finset.range (p + 1)).erase 0).erase 1) := by simp
    have h1rest : (1 : ℕ) ∉ (((Finset.range (p + 1)).erase 0).erase 1) := by simp
    rw [hsplit0, Finset.sum_insert h01, Finset.sum_insert h1rest]
    simp only [pow_zero, Nat.choose_zero_right, mul_one, pow_one, Nat.sub_zero,
      one_pow, Nat.choose_one_right, Nat.cast_id]
    have hdvd_rest : p ^ (r + 4) ∣
        ∑ x ∈ ((Finset.range (p + 1)).erase 0).erase 1,
          A ^ x * 1 ^ (p - x) * p.choose x := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      have hi2 : 2 ≤ i := by
        simp only [Finset.mem_erase, Finset.mem_range] at hi
        omega
      have hdvdA : p ^ (r + 2) ∣ A := dvd_mul_right _ _
      have hdvdAi : p ^ ((r + 2) * i) ∣ A ^ i := by
        rw [pow_mul]; exact pow_dvd_pow_of_dvd hdvdA i
      have hexp : r + 4 ≤ (r + 2) * i := by
        calc r + 4 ≤ (r + 2) * 2 := by omega
          _ ≤ (r + 2) * i := Nat.mul_le_mul_left (r + 2) hi2
      exact ((pow_dvd_pow p hexp).trans hdvdAi).trans (by simp [dvd_mul_right])
    obtain ⟨q_rest, hq_rest⟩ := hdvd_rest
    simp only [one_pow, mul_one] at hq_rest
    rw [hq_rest]
    refine ⟨m_r + q_rest, ?_⟩
    dsimp [A]
    have hp3 : p ^ (r + 2) * p = p ^ (r + 3) := rfl
    have hp4 : p ^ (r + 4) = p ^ (r + 3) * p := rfl
    rw [hp4]
    calc 1 + (p ^ (r + 2) * (1 + p * m_r) * p + p ^ (r + 3) * p * q_rest)
        = 1 + ((p ^ (r + 2) * p) * (1 + p * m_r) + p ^ (r + 3) * p * q_rest) := by ring
      _ = 1 + p ^ (r + 3) * (1 + p * (m_r + q_rest)) := by rw [hp3]; ring

/-- Galois conjugacy of `1 + z` and `ξ * (1 + z)` over any fixed finite extension `L_j / ℚ_[p]`
once `m ≥ j + finrank ℚ_[p] L_j + 2`. -/
private lemma zmod_unitsMap_eq_one {a b k : ℕ} [NeZero a] [NeZero b]
    (hab : a ∣ b) (hcop : k.Coprime b) (hmod : (k : ZMod a) = 1) :
    ZMod.unitsMap hab (ZMod.unitOfCoprime k hcop) = 1 := by
  ext
  simp [ZMod.unitsMap, hmod]

private lemma zmod_unitsMap_pow_eq_one {a b k e : ℕ} [NeZero a] [NeZero b]
    (hab : a ∣ b) (hcop : k.Coprime b) (hmod : ((k ^ e : ℕ) : ZMod a) = 1) :
    ZMod.unitsMap hab ((ZMod.unitOfCoprime k hcop) ^ e) = 1 := by
  ext
  simp [ZMod.unitsMap, ← Nat.cast_pow, hmod]

private lemma zmod_unitOfCoprime_pow_eq_one {b k e : ℕ} [NeZero b]
    (hcop : k.Coprime b) (hmod : ((k ^ e : ℕ) : ZMod b) = 1) :
    (ZMod.unitOfCoprime k hcop) ^ e = 1 := by
  ext
  simp [← Nat.cast_pow, hmod]

private lemma pow_eq_of_mod_eq {G : Type*} [Monoid G] {M : ℕ} {y : G} (hy : y ^ M = 1)
    {a b : ℕ} (hab : a % M = b % M) : y ^ a = y ^ b := by
  calc y ^ a = y ^ (M * (a / M) + a % M) := by rw [Nat.div_add_mod]
    _ = (y ^ M) ^ (a / M) * y ^ (a % M) := by rw [pow_add, pow_mul]
    _ = y ^ (b % M) := by rw [hy, one_pow, one_mul, hab]
    _ = (y ^ M) ^ (b / M) * y ^ (b % M) := by rw [hy, one_pow, one_mul]
    _ = y ^ b := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]

private lemma zmod_units_subgroup_contains_one_add {p n j D : ℕ} (hp : p.Prime)
    (hj : 1 ≤ j) (hn : j + D + 3 ≤ n) [NeZero (p ^ n)]
    (U : Subgroup (ZMod (p ^ n))ˣ) [Fintype U]
    (hfin_bound : p ^ (n - 1) * (p - 1) ≤ D * Fintype.card U)
    (t_ξ : ℕ) (hcop_target : Nat.Coprime (1 + p ^ (n - j) * t_ξ) (p ^ n)) :
    ZMod.unitOfCoprime (1 + p ^ (n - j) * t_ξ) hcop_target ∈ U := by
  have _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let π₂ : (ZMod (p ^ n))ˣ →* (ZMod (p ^ 2))ˣ :=
    ZMod.unitsMap (pow_dvd_pow p (by omega : 2 ≤ n))
  let H : Subgroup (ZMod (p ^ n))ˣ := π₂.ker
  have hπ₂_surj : Function.Surjective π₂ := by
    intro v
    have hv_cop : Nat.Coprime v.val.val p :=
      (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) _ _).mp
        ((ZMod.isUnit_iff_coprime v.val.val (p ^ 2)).mp (by
          rw [ZMod.natCast_zmod_val]; exact v.isUnit))
    let u : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime v.val.val (hv_cop.pow_right n)
    refine ⟨u, ?_⟩
    ext
    simp [π₂, u, ZMod.unitsMap]
  have hcard_H : Nat.card H = p ^ (n - 2) := by
    have hlag := Subgroup.card_mul_index H
    have hind : H.index = Nat.card (ZMod (p ^ 2))ˣ := by
      unfold H Subgroup.index
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π₂ hπ₂_surj).toEquiv]
    have hc2 : Nat.card (ZMod (p ^ 2))ˣ = p ^ 1 * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow hp (by norm_num)]
    have hcn : Nat.card (ZMod (p ^ n))ˣ = p ^ (n - 1) * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow hp (by omega)]
    rw [hind, hc2, hcn] at hlag
    have hpn : p ^ (n - 1) * (p - 1) = p ^ (n - 2) * (p ^ 1 * (p - 1)) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hpn] at hlag
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (pow_pos hp.pos 1) (Nat.sub_pos_of_lt hp.one_lt)) hlag
  let UH : Subgroup H := U.subgroupOf H
  have hU_le : Fintype.card U ≤ (p * (p - 1)) * Nat.card UH := by
    let π₂U : U →* (ZMod (p ^ 2))ˣ := π₂.comp U.subtype
    have hker_card : Nat.card π₂U.ker = Nat.card UH := by
      refine Nat.card_congr
        { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
          invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    have hU_split := Subgroup.card_mul_index π₂U.ker
    rw [Nat.card_eq_fintype_card (α := U), hker_card] at hU_split
    have hind_le : π₂U.ker.index ≤ p * (p - 1) := by
      unfold Subgroup.index
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange π₂U).toEquiv]
      have hle2 : Nat.card π₂U.range ≤ Fintype.card (ZMod (p ^ 2))ˣ := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_le_of_injective _ Subtype.val_injective
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp (by norm_num)] at hle2
      simpa using hle2
    rw [← hU_split, mul_comm]
    exact Nat.mul_le_mul_right _ hind_le
  have hUH_index_le : UH.index ≤ D := by
    have hH_split := Subgroup.card_mul_index UH
    rw [hcard_H] at hH_split
    have h1 : p ^ (n - 2) * (p * (p - 1)) = p ^ (n - 1) * (p - 1) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, pow_succ]; ring
    have h2 : Nat.card UH * UH.index * (p * (p - 1)) ≤ D * ((p * (p - 1)) * Nat.card UH) := by
      rw [hH_split, h1]
      exact hfin_bound.trans (Nat.mul_le_mul_left D hU_le)
    have hpos_UH : 0 < Nat.card UH := Nat.card_pos
    have hpos_p : 0 < p * (p - 1) := Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)
    nlinarith
  have hUH_dvd : UH.index ∣ p ^ (n - 2) := by
    rw [← hcard_H, ← Subgroup.card_mul_index UH]
    exact dvd_mul_left _ _
  obtain ⟨s, _, hs_eq⟩ := (Nat.dvd_prime_pow hp).mp hUH_dvd
  have hs_lt_D : s < D := by
    have hps_le : p ^ s ≤ D := hs_eq ▸ hUH_index_le
    by_contra hge
    have hlt : D < p ^ D := Nat.lt_pow_self hp.one_lt
    have hle : p ^ D ≤ p ^ s := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hg_cop : Nat.Coprime (1 + p ^ 2) (p ^ n) := by
    refine Nat.Coprime.pow_right n (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_))
    intro hdvd
    have hp2 : p ∣ p ^ 2 := dvd_pow_self p (by norm_num)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left hp2).mpr hdvd)
  let g : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime (1 + p ^ 2) hg_cop
  have hg_H : g ∈ H :=
    zmod_unitsMap_eq_one (pow_dvd_pow p (by omega : 2 ≤ n)) hg_cop (by
      rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self, add_zero])
  have hgps_U : g ^ (p ^ s) ∈ U := by
    let gH : H := ⟨g, hg_H⟩
    let _ : Fintype (H ⧸ UH) := Fintype.ofFinite (H ⧸ UH)
    have hquot : ((gH : H ⧸ UH) ^ UH.index) = 1 := by
      have hcard_Q : Fintype.card (H ⧸ UH) = UH.index := Nat.card_eq_fintype_card.symm
      rw [← hcard_Q]
      exact pow_card_eq_one
    rw [hs_eq, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hquot
    exact hquot
  have h2s_le_nj : 2 + s ≤ n - j := by omega
  have _ : NeZero (p ^ (2 + s)) := ⟨pow_ne_zero (2 + s) hp.ne_zero⟩
  let π_s : (ZMod (p ^ n))ˣ →* (ZMod (p ^ (2 + s)))ˣ :=
    ZMod.unitsMap (pow_dvd_pow p (by omega : 2 + s ≤ n))
  have hπ_s_surj : Function.Surjective π_s := by
    intro v
    have hv_cop : Nat.Coprime v.val.val p :=
      (Nat.coprime_pow_right_iff (by omega : 0 < 2 + s) _ _).mp
        ((ZMod.isUnit_iff_coprime v.val.val (p ^ (2 + s))).mp (by
          rw [ZMod.natCast_zmod_val]; exact v.isUnit))
    refine ⟨ZMod.unitOfCoprime v.val.val (hv_cop.pow_right n), ?_⟩
    ext; simp [π_s, ZMod.unitsMap]
  have hcard_ker_s : Nat.card π_s.ker = p ^ (n - (2 + s)) := by
    have hlag := Subgroup.card_mul_index π_s.ker
    have hind : π_s.ker.index = Nat.card (ZMod (p ^ (2 + s)))ˣ := by
      unfold Subgroup.index
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π_s hπ_s_surj).toEquiv]
    have hcs : Nat.card (ZMod (p ^ (2 + s)))ˣ = p ^ (2 + s - 1) * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow hp (by omega)]
    have hcn : Nat.card (ZMod (p ^ n))ˣ = p ^ (n - 1) * (p - 1) := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
        Nat.totient_prime_pow hp (by omega)]
    rw [hind, hcs, hcn] at hlag
    have hpn : p ^ (n - 1) * (p - 1) = p ^ (n - (2 + s)) * (p ^ (2 + s - 1) * (p - 1)) := by
      have : n - 1 = (n - (2 + s)) + (2 + s - 1) := by omega
      rw [this, pow_add]; ring
    rw [hpn] at hlag
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)) hlag
  let G_sub : Subgroup (ZMod (p ^ n))ˣ := Subgroup.zpowers (g ^ (p ^ s))
  have hG_le_U : G_sub ≤ U := Subgroup.zpowers_le.mpr hgps_U
  have hG_le_ker : G_sub ≤ π_s.ker := by
    rw [Subgroup.zpowers_le]
    obtain ⟨m_s, hm_s⟩ := one_add_p_sq_pow_prime_pow hp s
    exact zmod_unitsMap_pow_eq_one (pow_dvd_pow p (by omega : 2 + s ≤ n)) hg_cop (by
      rw [hm_s, show p ^ (s + 2) = p ^ (2 + s) by ring, Nat.cast_add, Nat.cast_one,
        Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero])
  have hG_card : Nat.card G_sub = p ^ (n - (2 + s)) := by
    rw [Nat.card_zpowers]
    have hord_dvd : orderOf (g ^ (p ^ s)) ∣ p ^ (n - (2 + s)) := by
      refine orderOf_dvd_of_pow_eq_one ?_
      rw [← pow_mul, ← pow_add, show s + (n - (2 + s)) = n - 2 by omega]
      obtain ⟨m_end, hm_end⟩ := one_add_p_sq_pow_prime_pow hp (n - 2)
      exact zmod_unitOfCoprime_pow_eq_one hg_cop (by
        rw [hm_end, show n - 2 + 2 = n by omega, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
          ZMod.natCast_self, zero_mul, add_zero])
    obtain ⟨k_ord, _, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hord_dvd
    by_cases hk_lt : k_ord < n - (2 + s)
    · exfalso
      have hk1 : (g ^ (p ^ s)) ^ (p ^ (n - (2 + s) - 1)) = 1 := by
        have hdvd1 : p ^ k_ord ∣ p ^ (n - (2 + s) - 1) := pow_dvd_pow p (by omega)
        rw [← hk_eq] at hdvd1
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd1
      rw [← pow_mul, ← pow_add] at hk1
      have hexp1 : s + (n - (2 + s) - 1) = n - 3 := by omega
      rw [hexp1] at hk1
      obtain ⟨m_prev, hm_prev⟩ := one_add_p_sq_pow_prime_pow hp (n - 3)
      have hval1 := congrArg (fun u : (ZMod (p ^ n))ˣ ↦ u.val) hk1
      have hval_g : (g.val : ZMod (p ^ n)) = ((1 + p ^ 2 : ℕ) : ZMod (p ^ n)) :=
        ZMod.coe_unitOfCoprime (1 + p ^ 2) hg_cop
      rw [Units.val_pow_eq_pow_val, hval_g, ← Nat.cast_pow, hm_prev,
        show n - 3 + 2 = n - 1 by omega, Units.val_one] at hval1
      have hzero : ((p ^ (n - 1) * (1 + p * m_prev) : ℕ) : ZMod (p ^ n)) = 0 := by
        have : (1 : ZMod (p ^ n)) + ((p ^ (n - 1) * (1 + p * m_prev) : ℕ) : ZMod (p ^ n)) = 1 := by
          exact_mod_cast hval1
        exact add_left_cancel (this.trans (add_zero 1).symm)
      have hdvd_n := (ZMod.natCast_eq_zero_iff _ _).mp hzero
      have hpn_split : p ^ n = p ^ (n - 1) * p := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        exact pow_succ p (n - 1)
      rw [hpn_split] at hdvd_n
      have hp_dvd1 := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (n - 1))).mp hdvd_n
      exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_right p m_prev)).mpr hp_dvd1)
    · have : k_ord = n - (2 + s) := by omega
      rw [hk_eq, this]
  have hG_eq_ker : G_sub = π_s.ker :=
    Subgroup.eq_of_le_of_card_ge hG_le_ker (by rw [hG_card, hcard_ker_s])
  have hu_ker : ZMod.unitOfCoprime (1 + p ^ (n - j) * t_ξ) hcop_target ∈ π_s.ker := by
    obtain ⟨q_ps, hq_ps⟩ := pow_dvd_pow p h2s_le_nj
    exact zmod_unitsMap_eq_one (pow_dvd_pow p (by omega : 2 + s ≤ n)) hcop_target (by
      rw [hq_ps, mul_assoc, Nat.cast_add, Nat.cast_one, Nat.cast_mul, ZMod.natCast_self,
        zero_mul, add_zero])
  exact hG_le_U (hG_eq_ker.symm ▸ hu_ker)

private lemma exists_algHom_mul_torsion (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (L_j : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L_j]
    {j m : ℕ} (hj : 1 ≤ j) (hm : j + Module.finrank ℚ_[p] L_j + 2 ≤ m)
    {z : ℂ_[p]} (hz : z ∈ primRootSet p m ι)
    {ξ : ℂ_[p]} (hξ : ξ ^ (p ^ j) = 1) :
    ∃ (σ : IntermediateField.adjoin L_j ({z} : Set ℂ_[p]) →ₐ[L_j] ℂ_[p]),
      σ ⟨z, IntermediateField.mem_adjoin_simple_self L_j z⟩ = ξ * (1 + z) - 1 ∧
      ξ * (1 + z) - 1 ∈ primRootSet p m ι := by
  have hp : p.Prime := Fact.out
  let n : ℕ := m + 1
  have hn_ge3 : 3 ≤ n := by omega
  have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have _ : Fact (1 < p ^ n) := ⟨one_lt_pow₀ hp.one_lt (by omega)⟩
  let y : ℂ_[p] := 1 + z
  have hy_prim : IsPrimitiveRoot y (p ^ n) := mem_primRootSet_isPrimitiveRoot ι hz
  have hξ_pow_n : ξ ^ (p ^ n) = 1 := by
    have : p ^ n = p ^ j * p ^ (n - j) := by rw [← pow_add]; congr 1; omega
    rw [this, pow_mul, hξ, one_pow]
  obtain ⟨k_ξ, hk_ξ_lt, hk_ξ_eq⟩ := hy_prim.eq_pow_of_pow_eq_one hξ_pow_n
  have hdvd_kξ : p ^ (n - j) ∣ k_ξ := by
    have h1 : y ^ (k_ξ * p ^ j) = 1 := by rw [pow_mul, hk_ξ_eq, hξ]
    have hdvd := hy_prim.dvd_of_pow_eq_one (k_ξ * p ^ j) h1
    have hpn : p ^ n = p ^ (n - j) * p ^ j := by rw [← pow_add]; congr 1; omega
    rw [hpn] at hdvd
    exact (Nat.mul_dvd_mul_iff_right (pow_pos hp.pos j)).mp hdvd
  obtain ⟨t_ξ, ht_ξ⟩ := hdvd_kξ
  have hξy_eq : ξ * y = y ^ (1 + p ^ (n - j) * t_ξ) := by
    rw [pow_add, pow_one, ← ht_ξ, hk_ξ_eq, mul_comm]
  have hcop_target : Nat.Coprime (1 + p ^ (n - j) * t_ξ) (p ^ n) := by
    refine Nat.Coprime.pow_right n (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr ?_))
    intro hdvd
    have h1 : p ∣ p ^ (n - j) * t_ξ :=
      (dvd_pow_self p (by omega : n - j ≠ 0)).trans (dvd_mul_right _ _)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left h1).mpr hdvd)
  have hξy_mem : ξ * y - 1 ∈ primRootSet p m ι := by
    obtain ⟨v0, hv0_mem, hv0_eq⟩ := Finset.mem_image.mp hz
    have hv0_u : IsUnit v0 := (Finset.mem_filter.mp hv0_mem).2
    have hy_ι : y = ι (ZMod.stdAddChar v0) := by
      dsimp [y]; rw [← hv0_eq]; ring
    let v1 : ZMod (p ^ n) := ((1 + p ^ (n - j) * t_ξ : ℕ) : ZMod (p ^ n)) * v0
    have hv1_u : IsUnit v1 :=
      ((ZMod.isUnit_iff_coprime _ _).mpr hcop_target).mul hv0_u
    refine Finset.mem_image.mpr ⟨v1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1_u⟩, ?_⟩
    have hchar : ZMod.stdAddChar v1 = (ZMod.stdAddChar v0) ^ (1 + p ^ (n - j) * t_ξ) := by
      dsimp [v1]
      rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    rw [hchar, map_pow, ← hy_ι, ← hξy_eq]
  let M_sub : IntermediateField L_j ℂ_[p] := IntermediateField.adjoin L_j ({z} : Set ℂ_[p])
  let M_Qp : IntermediateField ℚ_[p] ℂ_[p] := M_sub.restrictScalars ℚ_[p]
  obtain ⟨_, _, _, _, hz_int_Qp⟩ := isIntegral_and_cycPoly_primRootSet p m ι hz
  have hz_int_Lj : IsIntegral L_j z := IsIntegral.tower_top hz_int_Qp
  have _ : FiniteDimensional L_j M_sub :=
    IntermediateField.adjoin.finiteDimensional hz_int_Lj
  have _ : FiniteDimensional ℚ_[p] M_Qp := by
    change FiniteDimensional ℚ_[p] M_sub
    exact Module.Finite.trans L_j M_sub
  let pb_Lj : PowerBasis L_j M_sub := IntermediateField.adjoin.powerBasis hz_int_Lj
  let z_M : M_sub := ⟨z, IntermediateField.mem_adjoin_simple_self L_j z⟩
  have hpb_gen : pb_Lj.gen = z_M := by
    apply Subtype.ext
    exact IntermediateField.AdjoinSimple.algebraMap_gen L_j z
  let y_M : M_sub := 1 + z_M
  have hσ_unit : ∀ σ : M_sub →ₐ[L_j] ℂ_[p],
      ∃! u : (ZMod (p ^ n))ˣ, σ y_M = y ^ (u.val.val) := by
    intro σ
    have hσ_prim : IsPrimitiveRoot (σ y_M) (p ^ n) := by
      refine ⟨?_, fun l hl ↦ ?_⟩
      · have : y_M ^ (p ^ n) = 1 := Subtype.ext (by
          change y ^ (p ^ n) = 1; exact hy_prim.pow_eq_one)
        rw [← map_pow, this, map_one]
      · have : y_M ^ l = 1 := σ.injective (by
          change σ (y_M ^ l) = σ 1
          rw [map_pow, hl, map_one])
        exact hy_prim.dvd_of_pow_eq_one l (congrArg Subtype.val this)
    obtain ⟨k, hk_lt, hk_eq⟩ := hy_prim.eq_pow_of_pow_eq_one hσ_prim.pow_eq_one
    have hk_cop : Nat.Coprime k (p ^ n) :=
      (hy_prim.pow_iff_coprime (pow_pos hp.pos n) k).mp (hk_eq.symm ▸ hσ_prim)
    let u0 : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime k hk_cop
    have hu0_val : u0.val.val = k := ZMod.val_natCast_of_lt hk_lt
    refine ⟨u0, ?_, fun u₁ hu₁ ↦ ?_⟩
    · dsimp; rw [hu0_val, hk_eq]
    · ext
      have heq : y ^ (u₁.val.val) = y ^ (u0.val.val) := hu₁.symm.trans (hu0_val.symm ▸ hk_eq.symm)
      have hmod := hy_prim.pow_inj (ZMod.val_lt u₁.val) (ZMod.val_lt u0.val) heq
      calc u₁.val = (u₁.val.val : ZMod (p ^ n)) := (ZMod.natCast_zmod_val u₁.val).symm
        _ = (u0.val.val : ZMod (p ^ n)) := by rw [hmod]
        _ = u0.val := ZMod.natCast_zmod_val u0.val
  have hσ_mem : ∀ (σ : M_sub →ₐ[L_j] ℂ_[p]) (x : M_sub), σ x ∈ M_sub := by
    intro σ x
    obtain ⟨u, hu, _⟩ := hσ_unit σ
    have hσz : σ pb_Lj.gen ∈ M_sub := by
      rw [hpb_gen]
      have : σ z_M = σ y_M - 1 := by dsimp [y_M]; rw [map_add, map_one]; ring
      rw [this, hu]
      exact sub_mem (pow_mem y_M.2 _) (one_mem M_sub)
    have hrepr := (pb_Lj.basis.sum_repr x).symm
    rw [hrepr, map_sum]
    refine sum_mem fun i _ ↦ ?_
    rw [AlgHom.map_smul_of_tower, PowerBasis.coe_basis, map_pow]
    exact mul_mem (M_sub.algebraMap_mem (pb_Lj.basis.repr x i)) (pow_mem hσz _)
  let toEnd (σ : M_sub →ₐ[L_j] ℂ_[p]) : M_sub →ₐ[L_j] M_sub :=
    { toFun := fun x ↦ ⟨σ x, hσ_mem σ x⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun a b ↦ Subtype.ext (map_mul σ a b)
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun a b ↦ Subtype.ext (map_add σ a b)
      commutes' := fun r ↦ Subtype.ext (σ.commutes r) }
  let toAut (σ : M_sub →ₐ[L_j] ℂ_[p]) : M_sub ≃ₐ[L_j] M_sub :=
    AlgEquiv.ofBijective (toEnd σ) (by
      have hinj : Function.Injective (toEnd σ).toLinearMap := fun a b hab ↦
        σ.injective (congrArg Subtype.val hab)
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩)
  have htoAut_bij : Function.Bijective toAut := by
    refine ⟨fun σ₁ σ₂ h ↦ ?_, fun e ↦ ⟨M_sub.val.comp e.toAlgHom, ?_⟩⟩
    · ext x
      exact congrArg Subtype.val (AlgEquiv.congr_fun h x)
    · ext x; rfl
  let ψ_fun (e : M_sub ≃ₐ[L_j] M_sub) : (ZMod (p ^ n))ˣ :=
    (hσ_unit (M_sub.val.comp e.toAlgHom)).choose
  have hψ_spec : ∀ e : M_sub ≃ₐ[L_j] M_sub, ((e y_M : M_sub) : ℂ_[p]) = y ^ (ψ_fun e).val.val :=
    fun e ↦ (hσ_unit (M_sub.val.comp e.toAlgHom)).choose_spec.1
  have hψ_ey : ∀ e : M_sub ≃ₐ[L_j] M_sub, e y_M = y_M ^ (ψ_fun e).val.val :=
    fun e ↦ Subtype.ext (by
      change ((e y_M : M_sub) : ℂ_[p]) = y ^ (ψ_fun e).val.val
      exact hψ_spec e)
  let ψ : (M_sub ≃ₐ[L_j] M_sub) →* (ZMod (p ^ n))ˣ :=
    { toFun := ψ_fun
      map_one' := by
        symm
        apply (hσ_unit (M_sub.val.comp (1 : M_sub ≃ₐ[L_j] M_sub).toAlgHom)).choose_spec.2 1
        change (y_M : ℂ_[p]) = y ^ ((1 : ZMod (p ^ n)).val)
        rw [@ZMod.val_one (p ^ n) _, pow_one]
        rfl
      map_mul' := fun e₁ e₂ ↦ by
        symm
        apply (hσ_unit (M_sub.val.comp (e₁ * e₂).toAlgHom)).choose_spec.2 (ψ_fun e₁ * ψ_fun e₂)
        change ((e₁ (e₂ y_M) : M_sub) : ℂ_[p]) = _
        rw [hψ_ey e₂, map_pow, hψ_ey e₁, ← pow_mul]
        change y ^ ((ψ_fun e₁).val.val * (ψ_fun e₂).val.val) = y ^ (ψ_fun e₁ * ψ_fun e₂).val.val
        exact pow_eq_of_mod_eq hy_prim.pow_eq_one (by
          rw [Nat.mod_eq_of_lt (ZMod.val_lt _)]
          exact (ZMod.val_mul _ _).symm) }
  have hψ_inj : Function.Injective ψ := by
    intro e₁ e₂ h
    change ψ_fun e₁ = ψ_fun e₂ at h
    have hy_eq : e₁ y_M = e₂ y_M := by rw [hψ_ey e₁, hψ_ey e₂, h]
    have hz_eq : e₁ pb_Lj.gen = e₂ pb_Lj.gen := by
      rw [hpb_gen]
      have : z_M = y_M - 1 := by dsimp [y_M]; ring
      rw [this, map_sub, map_sub, map_one, map_one, hy_eq]
    have halg : e₁.toAlgHom = e₂.toAlgHom := pb_Lj.algHom_ext hz_eq
    ext x
    change (e₁.toAlgHom x : ℂ_[p]) = (e₂.toAlgHom x : ℂ_[p])
    rw [halg]
  let U : Subgroup (ZMod (p ^ n))ˣ := ψ.range
  have _ : Fintype U := Fintype.ofFinite U
  have hcard_U : Fintype.card U = Module.finrank L_j M_sub := by
    have h1 : Fintype.card U = Fintype.card (M_sub ≃ₐ[L_j] M_sub) :=
      (Fintype.card_congr (Equiv.ofBijective ψ.rangeRestrict
        ⟨fun a b h ↦ hψ_inj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩)).symm
    have h2 : Fintype.card (M_sub ≃ₐ[L_j] M_sub) = Fintype.card (M_sub →ₐ[L_j] ℂ_[p]) :=
      (Fintype.card_congr (Equiv.ofBijective toAut htoAut_bij)).symm
    rw [h1, h2, AlgHom.card L_j M_sub ℂ_[p]]
  let D : ℕ := Module.finrank ℚ_[p] L_j
  have hfin_bound : p ^ (n - 1) * (p - 1) ≤ D * Fintype.card U := by
    rw [hcard_U]
    have hmul : D * Module.finrank L_j M_sub = Module.finrank ℚ_[p] M_Qp :=
      Module.finrank_mul_finrank ℚ_[p] L_j M_sub
    rw [hmul]
    have hle_M : IntermediateField.adjoin ℚ_[p] ({z} : Set ℂ_[p]) ≤ M_Qp := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact z_M.2
    change p ^ m * (p - 1) ≤ Module.finrank ℚ_[p] M_Qp
    rw [← finrank_adjoin_primRootSet p m ι hz]
    exact Submodule.finrank_mono
      (show (IntermediateField.adjoin ℚ_[p] ({z} : Set ℂ_[p])).toSubmodule ≤ M_Qp.toSubmodule
        from hle_M)
  let u_target : (ZMod (p ^ n))ˣ := ZMod.unitOfCoprime (1 + p ^ (n - j) * t_ξ) hcop_target
  have hu_U : u_target ∈ U :=
    zmod_units_subgroup_contains_one_add hp hj (by omega) U hfin_bound t_ξ hcop_target
  obtain ⟨e_aut, he_aut⟩ := hu_U
  let σ : M_sub →ₐ[L_j] ℂ_[p] := M_sub.val.comp e_aut.toAlgHom
  refine ⟨σ, ?_, hξy_mem⟩
  have hσy : σ y_M = ξ * y := by
    change ((e_aut y_M : M_sub) : ℂ_[p]) = ξ * y
    rw [hψ_spec e_aut, show ψ_fun e_aut = ψ e_aut from rfl, he_aut, hξy_eq]
    have hval_u : (u_target.val : ZMod (p ^ n)) = ((1 + p ^ (n - j) * t_ξ : ℕ) : ZMod (p ^ n)) :=
      ZMod.coe_unitOfCoprime _ hcop_target
    have hu_mod : u_target.val.val = (1 + p ^ (n - j) * t_ξ) % (p ^ n) := by
      rw [congrArg ZMod.val hval_u, ZMod.val_natCast]
    exact pow_eq_of_mod_eq hy_prim.pow_eq_one (by
      rw [Nat.mod_eq_of_lt (ZMod.val_lt _), hu_mod])
  have hσz : σ z_M = σ y_M - 1 := by dsimp [y_M]; rw [map_add, map_one]; ring
  rw [hσz, hσy]

end CyclotomicGaloisConjugacy

section TorsionTranslationsAndGoodPairs

private lemma norm_p_padicComplex (p : ℕ) [Fact p.Prime] :
    ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← PadicComplex.coe_natCast, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
    PadicComplex.norm_extends, PadicAlgCl.norm_extends, Padic.norm_p]

private def adj₂ {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

private lemma adj₂_mul {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    adj₂ M * M = M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adj₂, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma mul_adj₂ {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M * adj₂ M = M.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adj₂, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma map_adj₂ {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) :
    (adj₂ M).map φ = adj₂ (M.map φ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [adj₂]

private lemma map_det_two {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (M : Matrix (Fin 2) (Fin 2) R) :
    φ M.det = (M.map φ).det := by
  simp [Matrix.det_fin_two]

private lemma evalOLHom_congr_pt {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]} {z₁ z₂ : ℂ_[p]}
    (h : z₁ = z₂) (hz₁ : ‖z₁‖ < 1) (hz₂ : ‖z₂‖ < 1) (f : (OLRing p L)⟦X⟧) :
    evalOLHom hz₁ f = evalOLHom hz₂ f := by
  subst h; rfl

private def phiStepRing (R : Type*) [CommRing R] (p k : ℕ) : R⟦X⟧ :=
  ∑ h ∈ Finset.range p, (1 + PowerSeries.X) ^ (p ^ k * h)

private def colStepRing {R : Type*} [CommRing R] (p : ℕ) (a_R : R) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) R⟦X⟧ :=
  !![PowerSeries.C a_R, 1; -phiStepRing R p k, 0]

private def colHnRing {R : Type*} [CommRing R] (p : ℕ) (a_R : R) :
    ℕ → Matrix (Fin 2) (Fin 2) R⟦X⟧
  | 0 => 1
  | n + 1 => colHnRing p a_R n * colStepRing p a_R n

private lemma map_phiStepRing {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p k : ℕ) :
    PowerSeries.map φ (phiStepRing R p k) = phiStepRing S p k := by
  simp [phiStepRing]

private lemma constantCoeff_phiStepRing {R : Type*} [CommRing R] (p k : ℕ) :
    PowerSeries.constantCoeff (phiStepRing R p k) = (p : R) := by
  simp [phiStepRing]

private lemma constantCoeff_colHnRing {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : ℕ) (a_R : R) (n : ℕ) :
    (colHnRing p a_R n).map (φ.comp (PowerSeries.constantCoeff)) =
      (!![φ a_R, 1; -(p : S), 0] : Matrix (Fin 2) (Fin 2) S) ^ n := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [colHnRing]
  | succ n ih =>
    rw [colHnRing, matrix_map_ringHom_mul, ih, pow_succ]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [colStepRing, constantCoeff_phiStepRing]

private lemma evalOLHom_phiStepRing {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]} (k : ℕ) {z : ℂ_[p]} (hz : ‖z‖ < 1) :
    evalOLHom hz (phiStepRing (OLRing p L) p k) =
      evalDiscHom hz (phiStepDisc (K := ℂ_[p]) p k) := by
  unfold phiStepRing phiStepDisc
  simp only [map_sum, map_pow, map_add, map_one, evalOLHom_X]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [evalDiscHom_X hz]

private lemma evalOLHom_colStepRing {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]} (a_OL : OLRing p L) (k : ℕ)
    {z : ℂ_[p]} (hz : ‖z‖ < 1) :
    (colStepRing p a_OL k).map (evalOLHom hz) =
      (colStepGenDisc (K := ℂ_[p]) p (olToCpHom p L a_OL) k).map (evalDiscHom hz) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [colStepRing, colStepGenDisc, evalOLHom_C, evalOLHom_phiStepRing, evalDiscHom_C]

private lemma evalOLHom_colHnRing {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]} (a_OL : OLRing p L) (n : ℕ)
    {z : ℂ_[p]} (hz : ‖z‖ < 1) :
    (colHnRing p a_OL n).map (evalOLHom hz) =
      (colHnGenDisc (K := ℂ_[p]) p (olToCpHom p L a_OL) n).map (evalDiscHom hz) := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [colHnRing, colHnGenDisc]
  | succ n ih =>
    simp only [colHnRing, colHnGenDisc, matrix_map_ringHom_mul, ih, evalOLHom_colStepRing]

private lemma det_colHnRing_ne_zero {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]} (a_OL : OLRing p L) (n : ℕ) :
    (colHnRing p a_OL n).det ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h0
  let ψ : (OLRing p L)⟦X⟧ →+* ℂ_[p] := (olToCpHom p L).comp PowerSeries.constantCoeff
  have hdet := congrArg ψ h0
  rw [map_zero, map_det_two ψ, constantCoeff_colHnRing, Matrix.det_pow] at hdet
  have hC : (!![olToCpHom p L a_OL, (1 : ℂ_[p]); -(p : ℂ_[p]), 0]).det = (p : ℂ_[p]) := by
    simp [Matrix.det_fin_two]
  rw [hC] at hdet
  exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne_zero) hdet

private lemma evalDiscHom_phiStepDisc_eq_zero_iff {p m k : ℕ} [Fact p.Prime]
    (ι : ℂ →+* ℂ_[p]) {z : ℂ_[p]} (hz_mem : z ∈ primRootSet p m ι) :
    evalDiscHom (mem_primRootSet_norm_lt_one ι hz_mem)
      (phiStepDisc (K := ℂ_[p]) p k) = 0 ↔ k = m := by
  let hz := mem_primRootSet_norm_lt_one ι hz_mem
  rw [phiStepDisc_eq_prod_primRootSet p k ι, map_prod, Finset.prod_eq_zero_iff]
  have hev : ∀ z' : ℂ_[p], evalDiscHom hz (discX ℂ_[p] - discC z') = z - z' := by
    intro z'
    rw [map_sub, evalDiscHom_X, evalDiscHom_C]
  simp_rw [hev, sub_eq_zero]
  constructor
  · rintro ⟨z', hz'_mem, rfl⟩
    by_contra hne
    exact Finset.disjoint_left.mp (primRootSet_disjoint ι hne) hz'_mem hz_mem
  · rintro rfl
    exact ⟨z, hz_mem, rfl⟩

private lemma det_colHnGenDisc_eval_ne_zero {p m j : ℕ} [Fact p.Prime]
    (ι : ℂ →+* ℂ_[p]) (a : ℂ_[p]) {z : ℂ_[p]} (hz_mem : z ∈ primRootSet p m ι)
    (hjm : j ≤ m) :
    ((colHnGenDisc (K := ℂ_[p]) p a j).map
      (evalDiscHom (mem_primRootSet_norm_lt_one ι hz_mem))).det ≠ 0 := by
  let hz := mem_primRootSet_norm_lt_one ι hz_mem
  induction j with
  | zero =>
    have h1 : (colHnGenDisc (K := ℂ_[p]) p a 0).map (evalDiscHom hz) = 1 := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [colHnGenDisc]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  | succ j ih =>
    rw [colHnGenDisc, matrix_map_ringHom_mul, Matrix.det_mul]
    refine mul_ne_zero (ih (by omega)) ?_
    have hstep : ((colStepGenDisc (K := ℂ_[p]) p a j).map (evalDiscHom hz)).det =
        evalDiscHom hz (phiStepDisc (K := ℂ_[p]) p j) := by
      simp [colStepGenDisc, Matrix.det_fin_two]
    rw [hstep]
    exact fun h0 ↦ (by omega : j ≠ m)
      ((evalDiscHom_phiStepDisc_eq_zero_iff ι hz_mem).mp h0)

private def wCan (p : ℕ) [Fact p.Prime] (a : ℂ_[p]) (m : ℕ)
    {z : ℂ_[p]} (hz : ‖z‖ < 1) : Fin 2 → ℂ_[p] :=
  ![-((colHnGenDisc (K := ℂ_[p]) p a m).map (evalDiscHom hz) 1 0),
    (colHnGenDisc (K := ℂ_[p]) p a m).map (evalDiscHom hz) 0 0]

private lemma vecMul_rankOne_step_eq_zero {F : Type*} [Field F]
    (M : Matrix (Fin 2) (Fin 2) F) (a : F) :
    (![-(M 1 0), M 0 0] : Fin 2 → F) ᵥ* (M * !![a, 1; 0, 0]) = 0 := by
  ext i; fin_cases i <;>
    simp [Matrix.vecMul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail] <;> ring

private lemma vecMul_rankOne_step_proportional {F : Type*} [Field F]
    (M : Matrix (Fin 2) (Fin 2) F) (hdet : M.det ≠ 0) (a : F)
    {w : Fin 2 → F} (hw : w ᵥ* (M * !![a, 1; 0, 0]) = 0) :
    ∃ t : F, w = t • (![-(M 1 0), M 0 0] : Fin 2 → F) := by
  have hcol1 : w 0 * M 0 0 + w 1 * M 1 0 = 0 := by
    have h1 := congrFun hw 1
    simpa [Matrix.vecMul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail] using h1
  by_cases h00 : M 0 0 ≠ 0
  · refine ⟨w 1 / M 0 0, ?_⟩
    ext i; fin_cases i
    · dsimp
      have hw0 : w 0 = -(w 1 * M 1 0) / M 0 0 := by
        rw [eq_div_iff h00]
        exact eq_neg_of_add_eq_zero_left hcol1
      rw [hw0]
      ring
    · dsimp
      exact (div_mul_cancel₀ (w 1) h00).symm
  · rw [not_ne_iff] at h00
    have h10 : M 1 0 ≠ 0 := by
      intro h10
      apply hdet
      simp [Matrix.det_fin_two, h00, h10]
    rw [h00, mul_zero, zero_add] at hcol1
    have hw1 : w 1 = 0 := (mul_eq_zero.mp hcol1).resolve_right h10
    refine ⟨-w 0 / M 1 0, ?_⟩
    ext i; fin_cases i
    · dsimp
      have : (-w 0 / M 1 0) * -M 1 0 = (w 0 / M 1 0) * M 1 0 := by ring
      rw [this, div_mul_cancel₀ (w 0) h10]
    · dsimp; rw [h00, mul_zero, hw1]

private lemma vecMul_adj_rankOne {F : Type*} [Field F]
    (M : Matrix (Fin 2) (Fin 2) F) (a : F) (u : Fin 2 → F) :
    u ᵥ* adj₂ (M * !![a, 1; 0, 0]) =
      (-(u 0 - a * u 1)) • (![-(M 1 0), M 0 0] : Fin 2 → F) := by
  ext r; fin_cases r <;>
    simp [adj₂, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma wCan_spec {p m : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (a : ℂ_[p])
    {z : ℂ_[p]} (hz_mem : z ∈ primRootSet p m ι) :
    let hz := mem_primRootSet_norm_lt_one ι hz_mem
    wCan p a m hz ≠ 0 ∧
    wCan p a m hz ᵥ* (colHnGenDisc (K := ℂ_[p]) p a (m + 1)).map (evalDiscHom hz) = 0 ∧
    ∀ (w : Fin 2 → ℂ_[p]),
      w ᵥ* (colHnGenDisc (K := ℂ_[p]) p a (m + 1)).map (evalDiscHom hz) = 0 →
      ∃ t : ℂ_[p], w = t • wCan p a m hz := by
  let hz := mem_primRootSet_norm_lt_one ι hz_mem
  let M := (colHnGenDisc (K := ℂ_[p]) p a m).map (evalDiscHom hz)
  have hdet : M.det ≠ 0 := det_colHnGenDisc_eval_ne_zero ι a hz_mem le_rfl
  have hstep : (colStepGenDisc (K := ℂ_[p]) p a m).map (evalDiscHom hz) = !![a, 1; 0, 0] := by
    have hphi : evalDiscHom hz (phiStepDisc (K := ℂ_[p]) p m) = 0 :=
      (evalDiscHom_phiStepDisc_eq_zero_iff ι hz_mem).mpr rfl
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [colStepGenDisc, evalDiscHom_C, hphi]
  have hHm1 : (colHnGenDisc (K := ℂ_[p]) p a (m + 1)).map (evalDiscHom hz) = M * !![a, 1; 0, 0] := by
    rw [colHnGenDisc, matrix_map_ringHom_mul, hstep]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h10 : M 1 0 = 0 := neg_eq_zero.mp (congrFun h0 0)
    have h00 : M 0 0 = 0 := congrFun h0 1
    apply hdet
    simp [Matrix.det_fin_two, h00, h10]
  · rw [hHm1]
    exact vecMul_rankOne_step_eq_zero M a
  · intro w hw
    rw [hHm1] at hw
    exact vecMul_rankOne_step_proportional M hdet a hw

private lemma partialSum_evalOL_tendsto (p : ℕ) [Fact p.Prime]
    (L_j : IntermediateField ℚ_[p] ℂ_[p]) (f : (OLRing p L_j)⟦X⟧)
    {z₀ : ℂ_[p]} (hz₀ : ‖z₀‖ < 1) :
    Filter.Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N, olToCpHom p L_j (PowerSeries.coeff n f) * z₀ ^ n)
      Filter.atTop (nhds (evalOLHom hz₀ f)) := by
  have h1 := (summable_evalDisc (olToOpenDiscHom p L_j f) hz₀).hasSum.tendsto_sum_nat
  have heq : (fun N ↦ ∑ n ∈ Finset.range N,
      PowerSeries.coeff n (olToOpenDiscHom p L_j f).1 * z₀ ^ n) =
      fun N ↦ ∑ n ∈ Finset.range N, olToCpHom p L_j (PowerSeries.coeff n f) * z₀ ^ n := by
    funext N; refine Finset.sum_congr rfl fun n _ ↦ ?_
    change PowerSeries.coeff n (PowerSeries.map (olToCpHom p L_j) f) * z₀ ^ n = _
    rw [PowerSeries.coeff_map]
  rwa [heq] at h1

private lemma interField_closed_and_algHom_cont (p : ℕ) [Fact p.Prime]
    (L_j : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L_j]
    (M : IntermediateField L_j ℂ_[p]) [FiniteDimensional L_j M]
    (σ : M →ₐ[L_j] ℂ_[p]) :
    IsClosed (M : Set ℂ_[p]) ∧ Continuous σ := by
  have _ : FiniteDimensional ℚ_[p] M := Module.Finite.trans L_j M
  let V : Submodule ℚ_[p] ℂ_[p] :=
    { carrier := M
      add_mem' := M.add_mem
      zero_mem' := M.zero_mem
      smul_mem' := fun q x hx ↦ by
        change q • x ∈ M
        rw [Algebra.smul_def]
        exact M.mul_mem (M.algebraMap_mem (algebraMap ℚ_[p] L_j q)) hx }
  let e : M ≃ₗ[ℚ_[p]] V :=
    { toFun := fun x ↦ ⟨x.1, x.2⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have _ : FiniteDimensional ℚ_[p] V := LinearEquiv.finiteDimensional e
  let σ_V : V →ₗ[ℚ_[p]] ℂ_[p] :=
    { toFun := fun x ↦ σ ⟨x.1, x.2⟩
      map_add' := fun x y ↦ map_add σ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
      map_smul' := fun q x ↦ by
        change σ ⟨q • x.1, _⟩ = q • σ ⟨x.1, x.2⟩
        have hq : (⟨q • x.1, V.smul_mem q x.2⟩ : M) =
            algebraMap L_j M (algebraMap ℚ_[p] L_j q) * ⟨x.1, x.2⟩ := by
          ext; change q • x.1 = (algebraMap ℚ_[p] ℂ_[p] q) * x.1; rw [Algebra.smul_def]
        rw [hq, map_mul, AlgHom.commutes]
        change (algebraMap ℚ_[p] ℂ_[p] q) * σ ⟨x.1, x.2⟩ = q • σ ⟨x.1, x.2⟩
        rw [Algebra.smul_def] }
  exact ⟨Submodule.closed_of_finiteDimensional V,
    LinearMap.continuous_of_finiteDimensional σ_V⟩

private lemma algHom_evalOLHom_abstract (p : ℕ) [Fact p.Prime]
    (L_j : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L_j]
    (M : IntermediateField L_j ℂ_[p]) [FiniteDimensional L_j M]
    (z_M : M) (hz : ‖(z_M : ℂ_[p])‖ < 1)
    (σ : M →ₐ[L_j] ℂ_[p]) {z' : ℂ_[p]} (hz'_eq : σ z_M = z') (hz' : ‖z'‖ < 1)
    (f : (OLRing p L_j)⟦X⟧) :
    ∃ hmem : evalOLHom hz f ∈ M, σ ⟨evalOLHom hz f, hmem⟩ = evalOLHom hz' f := by
  obtain ⟨hclosed, hσ_cont⟩ := interField_closed_and_algHom_cont p L_j M σ
  let u_M : ℕ → M := fun N ↦
    ∑ n ∈ Finset.range N,
      algebraMap L_j M ((PowerSeries.coeff n f : OLRing p L_j) : L_j) * z_M ^ n
  have hu_val : ∀ N : ℕ, (u_M N : ℂ_[p]) =
      ∑ n ∈ Finset.range N, olToCpHom p L_j (PowerSeries.coeff n f) * (z_M : ℂ_[p]) ^ n := by
    intro N
    induction N with
    | zero =>
      change ((0 : M) : ℂ_[p]) = 0; rfl
    | succ K ih =>
      dsimp only [u_M] at ih ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ, AddMemClass.coe_add, ih]
      rfl
  have hSN_tendsto : Filter.Tendsto (fun N ↦ (u_M N : ℂ_[p])) Filter.atTop
      (nhds (evalOLHom hz f)) := by
    simpa only [hu_val] using partialSum_evalOL_tendsto p L_j f hz
  have hmem : evalOLHom hz f ∈ M :=
    hclosed.mem_of_tendsto hSN_tendsto (Filter.Eventually.of_forall fun N ↦ (u_M N).2)
  refine ⟨hmem, ?_⟩
  have hu_tendsto : Filter.Tendsto u_M Filter.atTop (nhds ⟨evalOLHom hz f, hmem⟩) :=
    tendsto_subtype_rng.mpr hSN_tendsto
  have hσu_tendsto : Filter.Tendsto (fun N ↦ σ (u_M N)) Filter.atTop
      (nhds (σ ⟨evalOLHom hz f, hmem⟩)) :=
    (hσ_cont.tendsto ⟨evalOLHom hz f, hmem⟩).comp hu_tendsto
  have hσu_eq : ∀ N : ℕ, σ (u_M N) =
      ∑ n ∈ Finset.range N, olToCpHom p L_j (PowerSeries.coeff n f) * z' ^ n := by
    intro N
    dsimp only [u_M]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_mul, AlgHom.commutes, map_pow, hz'_eq]
    rfl
  simp_rw [hσu_eq] at hσu_tendsto
  exact tendsto_nhds_unique hσu_tendsto (partialSum_evalOL_tendsto p L_j f hz')

private lemma algHom_evalOLHom (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (L_j : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L_j]
    {m : ℕ} {z : ℂ_[p]} (hz_mem : z ∈ primRootSet p m ι)
    (σ : IntermediateField.adjoin L_j ({z} : Set ℂ_[p]) →ₐ[L_j] ℂ_[p])
    {z' : ℂ_[p]} (hz'_eq : σ ⟨z, IntermediateField.mem_adjoin_simple_self L_j z⟩ = z')
    (hz' : ‖z'‖ < 1) (f : (OLRing p L_j)⟦X⟧) :
    ∃ hmem : evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem) f ∈
        IntermediateField.adjoin L_j ({z} : Set ℂ_[p]),
      σ ⟨evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem) f, hmem⟩ =
        evalOLHom hz' f := by
  obtain ⟨_, _, _, _, hz_int0⟩ := isIntegral_and_cycPoly_primRootSet p m ι hz_mem
  have _ : FiniteDimensional L_j (IntermediateField.adjoin L_j ({z} : Set ℂ_[p])) :=
    IntermediateField.adjoin.finiteDimensional (IsIntegral.tower_top hz_int0)
  exact algHom_evalOLHom_abstract p L_j (IntermediateField.adjoin L_j ({z} : Set ℂ_[p]))
    ⟨z, IntermediateField.mem_adjoin_simple_self L_j z⟩
    (mem_primRootSet_norm_lt_one ι hz_mem) σ hz'_eq hz' f

private lemma algHom_wCan_vanish (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (L_j : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L_j]
    (a_OL : OLRing p L_j) {d m : ℕ}
    (c : Fin (d + 1) → (OLRing p L_j)⟦X⟧)
    {z : ℂ_[p]} (hz_mem : z ∈ primRootSet p m ι)
    (σ : IntermediateField.adjoin L_j ({z} : Set ℂ_[p]) →ₐ[L_j] ℂ_[p])
    {z' : ℂ_[p]} (hz'_eq : σ ⟨z, IntermediateField.mem_adjoin_simple_self L_j z⟩ = z')
    (hz'_mem : z' ∈ primRootSet p m ι)
    (hvan : evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem)) c
      (wCan p (olToCpHom p L_j a_OL) m (mem_primRootSet_norm_lt_one ι hz_mem)) = 0) :
    evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz'_mem)) c
      (wCan p (olToCpHom p L_j a_OL) m (mem_primRootSet_norm_lt_one ι hz'_mem)) = 0 := by
  let hz := mem_primRootSet_norm_lt_one ι hz_mem
  let hz' := mem_primRootSet_norm_lt_one ι hz'_mem
  let a := olToCpHom p L_j a_OL
  let H_OL := colHnRing p a_OL m
  have hw0 : ∀ (z₀ : ℂ_[p]) (hz₀ : ‖z₀‖ < 1),
      wCan p a m hz₀ 0 = evalOLHom hz₀ (-H_OL 1 0) ∧
      wCan p a m hz₀ 1 = evalOLHom hz₀ (H_OL 0 0) := by
    intro z₀ hz₀
    have hH := evalOLHom_colHnRing a_OL m hz₀
    constructor
    · rw [map_neg]
      change -((colHnGenDisc p a m).map (evalDiscHom hz₀) 1 0) = -(H_OL.map (evalOLHom hz₀) 1 0)
      rw [hH]
    · change (colHnGenDisc p a m).map (evalDiscHom hz₀) 0 0 = H_OL.map (evalOLHom hz₀) 0 0
      rw [hH]
  let F_tot : (OLRing p L_j)⟦X⟧ :=
    ∑ k : Fin (d + 1), c k * (-H_OL 1 0) ^ k.1 * (H_OL 0 0) ^ (d - k.1)
  have hev_F : ∀ (z₀ : ℂ_[p]) (hz₀ : ‖z₀‖ < 1),
      evalOLHom hz₀ F_tot = evalHomog (evalOLHom hz₀) c (wCan p a m hz₀) := by
    intro z₀ hz₀
    simp only [F_tot, evalHomog, map_sum, map_mul, map_pow, (hw0 z₀ hz₀).1, (hw0 z₀ hz₀).2]
  obtain ⟨hmem, hσ_ev⟩ := algHom_evalOLHom p ι L_j hz_mem σ hz'_eq hz' F_tot
  rw [← hev_F z' hz', ← hσ_ev]
  have h0 : (⟨evalOLHom hz F_tot, hmem⟩ : IntermediateField.adjoin L_j ({z} : Set ℂ_[p])) = 0 := by
    ext; change evalOLHom hz F_tot = 0; rw [hev_F z hz, hvan]
  rw [h0, map_zero]

private def colHnTail {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (a : K) (j : ℕ) : ℕ → Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K)
  | 0 => 1
  | r + 1 => colHnTail p a j r * colStepGenDisc p a (j + r)

private lemma colHnGenDisc_mul_colHnTail {K : Type*} [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (a : K) (j r : ℕ) :
    colHnGenDisc (K := K) p a j * colHnTail p a j r = colHnGenDisc p a (j + r) := by
  induction r with
  | zero => simp [colHnTail]
  | succ r ih =>
    rw [colHnTail, ← Matrix.mul_assoc, ih, Nat.add_succ, colHnGenDisc]

private lemma colHnTail_eval_torsion_eq {p : ℕ} [Fact p.Prime]
    (a : ℂ_[p]) (j r : ℕ) {ξ z z' : ℂ_[p]}
    (hξ : ξ ^ (p ^ j) = 1) (hz : ‖z‖ < 1) (hz' : ‖z'‖ < 1)
    (hz'_eq : z' = ξ * (1 + z) - 1) :
    (colHnTail p a j r).map (evalDiscHom hz') =
      (colHnTail p a j r).map (evalDiscHom hz) := by
  induction r with
  | zero =>
    ext u v; fin_cases u <;> fin_cases v <;> simp [colHnTail]
  | succ r ih =>
    simp only [colHnTail, matrix_map_ringHom_mul, ih]
    congr 1
    have hphi : evalDiscHom hz' (phiStepDisc (K := ℂ_[p]) p (j + r)) =
        evalDiscHom hz (phiStepDisc (K := ℂ_[p]) p (j + r)) := by
      unfold phiStepDisc
      simp only [map_sum, map_pow, map_add, map_one, evalDiscHom_X]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have h1z' : 1 + z' = ξ * (1 + z) := by rw [hz'_eq]; ring
      rw [h1z', mul_pow, pow_add, mul_assoc, pow_mul ξ (p ^ j), hξ, one_pow, one_mul]
    ext u v; fin_cases u <;> fin_cases v <;>
      simp [colStepGenDisc, evalDiscHom_C, hphi]

private def AllGood (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    {L : IntermediateField ℚ_[p] ℂ_[p]} (a_OL : OLRing p L)
    {d : ℕ} (c : Fin (d + 1) → (OLRing p L)⟦X⟧) (j : ℕ) : Prop :=
  ∀ (z : ℂ_[p]) (hz_mem : z ∈ primRootSet p (j - 1) ι),
    evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem)) c
      (wCan p (olToCpHom p L a_OL) (j - 1)
        (mem_primRootSet_norm_lt_one ι hz_mem)) = 0

private lemma torsion_pair_infinite_vanishing (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (L₁ L_j : IntermediateField ℚ_[p] ℂ_[p])
    [FiniteDimensional ℚ_[p] L₁] [FiniteDimensional ℚ_[p] L_j]
    (hle_j : L₁ ≤ L_j) (a_OL : OLRing p L₁) {d j : ℕ} (hj : 1 ≤ j)
    (c : Fin (d + 1) → (OLRing p L₁)⟦X⟧)
    {z_ξ : ℂ_[p]} (hξ_pow : (1 + z_ξ) ^ (p ^ j) = 1)
    {ξ_Lj : L_j} (hξ_val : L_j.val ξ_Lj = 1 + z_ξ)
    (hξ_le1 : ‖ξ_Lj‖ ≤ 1) (hξ_sub_lt : ‖ξ_Lj - 1‖ < 1)
    (hinf : Set.Infinite { m : ℕ | ∃ (z : ℂ_[p]) (hz_mem : z ∈ primRootSet p m ι),
      evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem)) c
        (wCan p (olToCpHom p L₁ a_OL) m (mem_primRootSet_norm_lt_one ι hz_mem)) = 0 }) :
    let c_j : Fin (d + 1) → (OLRing p L_j)⟦X⟧ := fun k ↦ olSeriesMapHom hle_j (c k)
    let a_j : OLRing p L_j := olMapRingHom hle_j a_OL
    let G_j : Fin (d + 1) → (OLRing p L_j)⟦X⟧ := compHomog c_j (adj₂ (colHnRing p a_j j))
    let G_j_ξ : Fin (d + 1) → (OLRing p L_j)⟦X⟧ :=
      fun k ↦ torsionSubstFun p L_j hξ_le1 hξ_sub_lt (G_j k)
    Set.Infinite { z : ℂ_[p] | ∃ (hz : ‖z‖ < 1) (u : Fin 2 → ℂ_[p]),
      u ≠ 0 ∧ evalHomog (evalOLHom hz) G_j u = 0 ∧ evalHomog (evalOLHom hz) G_j_ξ u = 0 } := by
  let a := olToCpHom p L₁ a_OL
  let c_j : Fin (d + 1) → (OLRing p L_j)⟦X⟧ := fun k ↦ olSeriesMapHom hle_j (c k)
  let a_j : OLRing p L_j := olMapRingHom hle_j a_OL
  have ha_j_val : olToCpHom p L_j a_j = a := rfl
  let G_j : Fin (d + 1) → (OLRing p L_j)⟦X⟧ := compHomog c_j (adj₂ (colHnRing p a_j j))
  let G_j_ξ : Fin (d + 1) → (OLRing p L_j)⟦X⟧ :=
    fun k ↦ torsionSubstFun p L_j hξ_le1 hξ_sub_lt (G_j k)
  let M_cut := j + Module.finrank ℚ_[p] L_j + 2
  let S_m := { m : ℕ | ∃ (z : ℂ_[p]) (hz_mem : z ∈ primRootSet p m ι),
      evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem)) c
        (wCan p a m (mem_primRootSet_norm_lt_one ι hz_mem)) = 0 }
  have hinf_m : Set.Infinite (S_m \ (Finset.range M_cut : Set ℕ)) :=
    hinf.sdiff (Finset.finite_toSet _)
  have _ : Infinite ↥(S_m \ (Finset.range M_cut : Set ℕ)) := hinf_m.to_subtype
  let f_z : ↥(S_m \ (Finset.range M_cut : Set ℕ)) → ℂ_[p] := fun m_sub ↦ m_sub.2.1.choose
  have hfz_inj : Function.Injective f_z := by
    intro m₁ m₂ heq
    have hm₁ : f_z m₁ ∈ primRootSet p m₁.1 ι := m₁.2.1.choose_spec.choose
    have hm₂ : f_z m₂ ∈ primRootSet p m₂.1 ι := m₂.2.1.choose_spec.choose
    rw [heq] at hm₁
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (primRootSet_disjoint ι hne) hm₁ hm₂
  refine (Set.infinite_range_of_injective hfz_inj).mono ?_
  rintro _ ⟨m_sub, rfl⟩
  have hm_ge : M_cut ≤ m_sub.1 := by
    have hnot : m_sub.1 ∉ Finset.range M_cut := m_sub.2.2
    rwa [Finset.mem_range, not_lt] at hnot
  let m := m_sub.1
  let zm := f_z m_sub
  have hzm_mem : zm ∈ primRootSet p m ι := m_sub.2.1.choose_spec.choose
  have hzm_van : evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hzm_mem)) c
      (wCan p a m (mem_primRootSet_norm_lt_one ι hzm_mem)) = 0 := m_sub.2.1.choose_spec.choose_spec
  have hzm_van_j : evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hzm_mem)) c_j
      (wCan p (olToCpHom p L_j a_j) m (mem_primRootSet_norm_lt_one ι hzm_mem)) = 0 := by
    unfold evalHomog at hzm_van ⊢
    simpa only [c_j, ha_j_val, evalOLHom_olSeriesMapHom hle_j] using hzm_van
  obtain ⟨σ, hσ_z, hzm'_mem⟩ :=
    exists_algHom_mul_torsion p ι L_j hj hm_ge hzm_mem hξ_pow
  let zm' := (1 + z_ξ) * (1 + zm) - 1
  have hzm'_van_j : evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hzm'_mem)) c_j
      (wCan p (olToCpHom p L_j a_j) m (mem_primRootSet_norm_lt_one ι hzm'_mem)) = 0 :=
    algHom_wCan_vanish p ι L_j a_j c_j hzm_mem σ hσ_z hzm'_mem hzm_van_j
  let hzm := mem_primRootSet_norm_lt_one ι hzm_mem
  let hzm' := mem_primRootSet_norm_lt_one ι hzm'_mem
  have hjm : j ≤ m := by omega
  let T_ev := (colHnTail (K := ℂ_[p]) p a j (m - j)).map (evalDiscHom hzm)
  have hHm_split : (colHnGenDisc (K := ℂ_[p]) p a m).map (evalDiscHom hzm) =
      (colHnGenDisc (K := ℂ_[p]) p a j).map (evalDiscHom hzm) * T_ev := by
    have h1 := congrArg (fun M ↦ M.map (evalDiscHom hzm))
      (colHnGenDisc_mul_colHnTail (K := ℂ_[p]) p a j (m - j))
    rw [matrix_map_ringHom_mul, show j + (m - j) = m by omega] at h1
    exact h1.symm
  have hHm'_split : (colHnGenDisc (K := ℂ_[p]) p a m).map (evalDiscHom hzm') =
      (colHnGenDisc (K := ℂ_[p]) p a j).map (evalDiscHom hzm') * T_ev := by
    have h1 := congrArg (fun M ↦ M.map (evalDiscHom hzm'))
      (colHnGenDisc_mul_colHnTail (K := ℂ_[p]) p a j (m - j))
    rw [matrix_map_ringHom_mul, show j + (m - j) = m by omega] at h1
    rw [← h1, colHnTail_eval_torsion_eq a j (m - j) hξ_pow hzm hzm' rfl]
  have hT_det : T_ev.det ≠ 0 := by
    have hdet_m := det_colHnGenDisc_eval_ne_zero ι a hzm_mem le_rfl
    rw [hHm_split, Matrix.det_mul] at hdet_m
    exact right_ne_zero_of_mul hdet_m
  let v_m : Fin 2 → ℂ_[p] := ![-(T_ev 1 0), T_ev 0 0]
  have hvm_ne : v_m ≠ 0 := by
    intro h0
    apply hT_det
    have h10 : T_ev 1 0 = 0 := neg_eq_zero.mp (congrFun h0 0)
    have h00 : T_ev 0 0 = 0 := congrFun h0 1
    simp [Matrix.det_fin_two, h00, h10]
  have hGj_van_at : ∀ (z₀ : ℂ_[p]) (hz₀_mem : z₀ ∈ primRootSet p m ι),
      let hz₀ := mem_primRootSet_norm_lt_one ι hz₀_mem
      (colHnGenDisc (K := ℂ_[p]) p a m).map (evalDiscHom hz₀) =
        (colHnGenDisc (K := ℂ_[p]) p a j).map (evalDiscHom hz₀) * T_ev →
      evalHomog (evalOLHom hz₀) c_j (wCan p a m hz₀) = 0 →
      evalHomog (evalOLHom hz₀) G_j v_m = 0 := by
    intro z₀ hz₀_mem hz₀ hsplit hvan₀
    rw [evalHomog_compHomog, map_adj₂, evalOLHom_colHnRing, ha_j_val]
    let Hj₀ := (colHnGenDisc (K := ℂ_[p]) p a j).map (evalDiscHom hz₀)
    have hstep₀ : (colStepGenDisc (K := ℂ_[p]) p a m).map (evalDiscHom hz₀) = !![a, 1; 0, 0] := by
      have hphi : evalDiscHom hz₀ (phiStepDisc (K := ℂ_[p]) p m) = 0 :=
        (evalDiscHom_phiStepDisc_eq_zero_iff ι hz₀_mem).mpr rfl
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [colStepGenDisc, evalDiscHom_C, hphi]
    have hker : (v_m ᵥ* adj₂ Hj₀) ᵥ*
        (colHnGenDisc (K := ℂ_[p]) p a (m + 1)).map (evalDiscHom hz₀) = 0 := by
      rw [colHnGenDisc, matrix_map_ringHom_mul, hsplit, hstep₀, Matrix.mul_assoc,
        Matrix.vecMul_vecMul, ← Matrix.mul_assoc, adj₂_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.vecMul_smul, vecMul_rankOne_step_eq_zero, smul_zero]
    obtain ⟨t, ht⟩ := (wCan_spec ι a hz₀_mem).2.2 (v_m ᵥ* adj₂ Hj₀) hker
    rw [ht, evalHomog_smul_vec, hvan₀, mul_zero]
  refine ⟨hzm, v_m, hvm_ne,
    hGj_van_at zm hzm_mem hHm_split (by simpa [ha_j_val] using hzm_van_j), ?_⟩
  have hev_ξ : evalHomog (evalOLHom hzm) G_j_ξ v_m =
      evalHomog (evalOLHom hzm') G_j v_m := by
    unfold evalHomog G_j_ξ
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := evalOLHom_torsionSubstFun p L_j hξ_le1 hξ_sub_lt (G_j k) hzm
    have hpt : (L_j.val ξ_Lj - 1) + L_j.val ξ_Lj * zm = zm' := by
      rw [hξ_val]; dsimp [zm']; ring
    rw [h1, evalOLHom_congr_pt hpt _ hzm' (G_j k)]
  rw [hev_ξ]
  exact hGj_van_at zm' hzm'_mem hHm'_split (by simpa [ha_j_val] using hzm'_van_j)

private lemma pure_pow_from_cross_product {F : Type*} [Field F] {d j : ℕ}
    (a p_F Λ : F) (hpj_ne : p_F ^ j ≠ 0) (hΛ_ne : Λ ≠ 0)
    (c₀ g_0 g_ξ : Fin (d + 1) → F)
    (hc₀_ne : c₀ ≠ 0)
    (hC_det : (!![a, 1; -p_F, 0] : Matrix (Fin 2) (Fin 2) F).det = p_F)
    (hg0_def : g_0 = compHomog c₀ (adj₂ ((!![a, 1; -p_F, 0] : Matrix (Fin 2) (Fin 2) F) ^ j)))
    (hgξ_eval : ∀ u : Fin 2 → F,
      evalHomog (RingHom.id F) g_ξ u = Λ * (u 0 - a * u 1) ^ d)
    (hcross : ∀ k l : Fin (d + 1), g_ξ k * g_0 l = g_ξ l * g_0 k) :
    let C_mat : Matrix (Fin 2) (Fin 2) F := !![a, 1; -p_F, 0]
    ∃ μ : F, μ ≠ 0 ∧ ∀ w : Fin 2 → F,
      evalHomog (RingHom.id F) c₀ w =
        μ * ((w ᵥ* (C_mat ^ j)) 0 - a * (w ᵥ* (C_mat ^ j)) 1) ^ d := by
  let C_mat : Matrix (Fin 2) (Fin 2) F := !![a, 1; -p_F, 0]
  have hCj_det : (C_mat ^ j).det = p_F ^ j := by rw [Matrix.det_pow, hC_det]
  have hgξ_top : g_ξ ⟨d, Nat.lt_succ_self d⟩ = Λ := by
    have h1 := hgξ_eval ![1, 0]
    have hL : evalHomog (RingHom.id F) g_ξ ![1, 0] = g_ξ ⟨d, Nat.lt_succ_self d⟩ := by
      unfold evalHomog
      rw [Finset.sum_eq_single ⟨d, Nat.lt_succ_self d⟩]
      · simp
      · intro k _ hk
        have : k.1 ≠ d := fun h ↦ hk (Fin.ext h)
        simp [zero_pow (by omega : d - k.1 ≠ 0)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL] at h1
    simpa using h1
  have hg0_ne : ∃ l₀ : Fin (d + 1), g_0 l₀ ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_ne_iff] at hall
    have hg0_zero : g_0 = 0 := funext hall
    have hinv : compHomog g_0 ((p_F ^ j)⁻¹ • (C_mat ^ j)) = c₀ := by
      rw [hg0_def, compHomog_comp, Matrix.smul_mul, mul_adj₂, hCj_det, smul_smul,
        inv_mul_cancel₀ hpj_ne, one_smul, compHomog_one]
    have hg0_comp0 : compHomog (0 : Fin (d + 1) → F) ((p_F ^ j)⁻¹ • (C_mat ^ j)) = 0 := by
      ext k; simp [compHomog, compHomogPoly]
    rw [hg0_zero, hg0_comp0] at hinv
    exact hc₀_ne hinv.symm
  obtain ⟨l₀, hl₀⟩ := hg0_ne
  have hgξ_l0 : g_ξ l₀ ≠ 0 := by
    intro h0
    have h := hcross ⟨d, Nat.lt_succ_self d⟩ l₀
    rw [hgξ_top, h0, zero_mul] at h
    exact mul_ne_zero hΛ_ne hl₀ h
  let ratio : F := g_0 l₀ / g_ξ l₀
  have hratio_ne : ratio ≠ 0 := div_ne_zero hl₀ hgξ_l0
  have hg0_prop : ∀ k : Fin (d + 1), g_0 k = ratio * g_ξ k := by
    intro k
    have h := hcross k l₀
    dsimp [ratio]
    rw [div_mul_eq_mul_div, eq_div_iff hgξ_l0]
    linear_combination -h
  have hg0_eval_pow : ∀ u : Fin 2 → F,
      evalHomog (RingHom.id F) g_0 u = (ratio * Λ) * (u 0 - a * u 1) ^ d := by
    intro u
    have h1 : evalHomog (RingHom.id F) g_0 u =
        ratio * evalHomog (RingHom.id F) g_ξ u := by
      unfold evalHomog
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [RingHom.id_apply, hg0_prop k]
      ring
    rw [h1, hgξ_eval u]
    ring
  refine ⟨(ratio * Λ) * ((p_F ^ j)⁻¹) ^ d,
    mul_ne_zero (mul_ne_zero hratio_ne hΛ_ne) (pow_ne_zero d (inv_ne_zero hpj_ne)),
    fun w ↦ ?_⟩
  let u : Fin 2 → F := (p_F ^ j)⁻¹ • (w ᵥ* (C_mat ^ j))
  have hu_adj : u ᵥ* adj₂ (C_mat ^ j) = w := by
    dsimp [u]
    rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, mul_adj₂, hCj_det, Matrix.vecMul_smul,
      Matrix.vecMul_one, smul_smul, inv_mul_cancel₀ hpj_ne, one_smul]
  have hg0_ev_u : evalHomog (RingHom.id F) g_0 u = evalHomog (RingHom.id F) c₀ w := by
    rw [hg0_def, evalHomog_compHomog]
    have hid : (adj₂ (C_mat ^ j)).map (RingHom.id F) = adj₂ (C_mat ^ j) := by ext r s; rfl
    rw [hid, hu_adj]
  rw [← hg0_ev_u, hg0_eval_pow u]
  dsimp [u]
  have hlin : (p_F ^ j)⁻¹ * (w ᵥ* (C_mat ^ j)) 0 -
      a * ((p_F ^ j)⁻¹ * (w ᵥ* (C_mat ^ j)) 1) =
      (p_F ^ j)⁻¹ * ((w ᵥ* (C_mat ^ j)) 0 - a * (w ᵥ* (C_mat ^ j)) 1) := by ring
  rw [hlin, mul_pow]
  ring

private lemma inv_det_smul_mul_adj₂ {K : Type*} [Field K]
    {M : Matrix (Fin 2) (Fin 2) K} (hdet : M.det ≠ 0) :
    (M.det⁻¹ • M) * adj₂ M = 1 := by
  rw [Matrix.smul_mul, mul_adj₂, smul_smul, inv_mul_cancel₀ hdet, one_smul]

private lemma not_allGood_implies_pure_pow (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (L₁ : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L₁]
    (a_OL : OLRing p L₁) {d : ℕ} (hd : 1 ≤ d)
    (c : Fin (d + 1) → (OLRing p L₁)⟦X⟧)
    (hc0_ne : ∃ k : Fin (d + 1), PowerSeries.constantCoeff (c k) ≠ 0)
    (hirr_all : ∀ (L' : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L']
      (hle : L₁ ≤ L'),
      IsHomogIrreducible hd
        (mapHomog (algebraMap ((OLRing p L')⟦X⟧) (FractionRing ((OLRing p L')⟦X⟧)))
          (fun k ↦ olSeriesMapHom hle (c k))))
    (hinf : Set.Infinite { m : ℕ | ∃ (z : ℂ_[p]) (hz_mem : z ∈ primRootSet p m ι),
      evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem)) c
        (wCan p (olToCpHom p L₁ a_OL) m (mem_primRootSet_norm_lt_one ι hz_mem)) = 0 })
    {j : ℕ} (hj : 1 ≤ j) (hbad : ¬ AllGood p ι a_OL c j) :
    let a := olToCpHom p L₁ a_OL
    let C_mat : Matrix (Fin 2) (Fin 2) ℂ_[p] := !![a, 1; -(p : ℂ_[p]), 0]
    let c₀ : Fin (d + 1) → ℂ_[p] := fun k ↦ olToCpHom p L₁ (PowerSeries.constantCoeff (c k))
    ∃ μ : ℂ_[p], μ ≠ 0 ∧ ∀ w : Fin 2 → ℂ_[p],
      evalHomog (RingHom.id ℂ_[p]) c₀ w =
        μ * ((w ᵥ* (C_mat ^ j)) 0 - a * (w ᵥ* (C_mat ^ j)) 1) ^ d := by
  have hp : p.Prime := Fact.out
  let a := olToCpHom p L₁ a_OL
  let C_mat : Matrix (Fin 2) (Fin 2) ℂ_[p] := !![a, 1; -(p : ℂ_[p]), 0]
  let c₀ : Fin (d + 1) → ℂ_[p] := fun k ↦ olToCpHom p L₁ (PowerSeries.constantCoeff (c k))
  unfold AllGood at hbad
  simp only [not_forall] at hbad
  obtain ⟨z_ξ, hz_ξ_mem, hz_ξ_ne⟩ := hbad
  let hz_ξ := mem_primRootSet_norm_lt_one ι hz_ξ_mem
  have hξ_pow : (1 + z_ξ) ^ (p ^ j) = 1 := by
    have h1 := (mem_primRootSet_isPrimitiveRoot ι hz_ξ_mem).pow_eq_one
    rwa [show j - 1 + 1 = j by omega] at h1
  have hex_Lj : ∃ (L_j : IntermediateField ℚ_[p] ℂ_[p]) (_ : FiniteDimensional ℚ_[p] L_j),
      L₁ ≤ L_j ∧ z_ξ ∈ L_j := by
    let L_sub := IntermediateField.adjoin L₁ ({z_ξ} : Set ℂ_[p])
    obtain ⟨_, _, _, _, hz_int0⟩ := isIntegral_and_cycPoly_primRootSet p (j - 1) ι hz_ξ_mem
    have _ : FiniteDimensional L₁ L_sub :=
      IntermediateField.adjoin.finiteDimensional (IsIntegral.tower_top hz_int0)
    let L_j : IntermediateField ℚ_[p] ℂ_[p] := L_sub.restrictScalars ℚ_[p]
    have hFD_j : FiniteDimensional ℚ_[p] L_j := by
      change FiniteDimensional ℚ_[p] L_sub; exact Module.Finite.trans L₁ L_sub
    exact ⟨L_j, hFD_j, fun x hx ↦ L_sub.algebraMap_mem ⟨x, hx⟩,
      IntermediateField.mem_adjoin_simple_self L₁ z_ξ⟩
  obtain ⟨L_j, hFD_j, hle_j, hz_ξ_Lj⟩ := hex_Lj
  let ξ_Lj : L_j := ⟨1 + z_ξ, add_mem L_j.one_mem hz_ξ_Lj⟩
  have hξ_sub_lt : ‖ξ_Lj - 1‖ < 1 := by change ‖(1 + z_ξ) - 1‖ < 1; simpa using hz_ξ
  have hξ_le1 : ‖ξ_Lj‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max (1 : ℂ_[p]) z_ξ).trans (by simp [hz_ξ.le])
  let c_j : Fin (d + 1) → (OLRing p L_j)⟦X⟧ := fun k ↦ olSeriesMapHom hle_j (c k)
  let a_j : OLRing p L_j := olMapRingHom hle_j a_OL
  let H_j_OL := colHnRing p a_j j
  let G_j : Fin (d + 1) → (OLRing p L_j)⟦X⟧ := compHomog c_j (adj₂ H_j_OL)
  let G_j_ξ : Fin (d + 1) → (OLRing p L_j)⟦X⟧ :=
    fun k ↦ torsionSubstFun p L_j hξ_le1 hξ_sub_lt (G_j k)
  let R_j := (OLRing p L_j)⟦X⟧
  let K_j := FractionRing R_j
  have hGj_irr : IsHomogIrreducible hd (mapHomog (algebraMap R_j K_j) G_j) := by
    rw [show mapHomog (algebraMap R_j K_j) G_j =
      compHomog (mapHomog (algebraMap R_j K_j) c_j) (adj₂ (H_j_OL.map (algebraMap R_j K_j)))
      from (mapHomog_compHomog (algebraMap R_j K_j) c_j (adj₂ H_j_OL)).trans
        (by rw [map_adj₂])]
    have hdet_ne : (H_j_OL.map (algebraMap R_j K_j)).det ≠ 0 := by
      rw [← map_det_two]
      exact fun h ↦ det_colHnRing_ne_zero a_j j
        (IsFractionRing.injective R_j K_j (h.trans (map_zero _).symm))
    exact isHomogIrreducible_compHomog hd (hirr_all L_j hle_j)
      (inv_det_smul_mul_adj₂ hdet_ne)
  have hinf_z := torsion_pair_infinite_vanishing p ι L₁ L_j hle_j a_OL hj c hξ_pow rfl
    hξ_le1 hξ_sub_lt hinf
  have hcross := universal_bezout_proportionality p L_j hd G_j G_j_ξ hGj_irr hinf_z
  let ψ₀ : (OLRing p L_j)⟦X⟧ →+* ℂ_[p] := (olToCpHom p L_j).comp PowerSeries.constantCoeff
  let g_0 : Fin (d + 1) → ℂ_[p] := fun k ↦ ψ₀ (G_j k)
  let g_ξ : Fin (d + 1) → ℂ_[p] := fun k ↦ ψ₀ (G_j_ξ k)
  have hg0_def : g_0 = compHomog c₀ (adj₂ (C_mat ^ j)) := by
    change mapHomog ψ₀ (compHomog c_j (adj₂ H_j_OL)) = _
    rw [mapHomog_compHomog, show mapHomog ψ₀ c_j = c₀ by ext k; rfl,
      map_adj₂, constantCoeff_colHnRing]
    rfl
  have hgξ_eval : ∀ u : Fin 2 → ℂ_[p],
      evalHomog (RingHom.id ℂ_[p]) g_ξ u =
        ((-1 : ℂ_[p]) ^ d * evalHomog (evalOLHom hz_ξ) c (wCan p a (j - 1) hz_ξ)) *
          (u 0 - a * u 1) ^ d := by
    intro u
    have hgξ_eq : g_ξ = mapHomog (evalOLHom hz_ξ) G_j := by
      ext k
      have h1 := constantCoeff_torsionSubstFun p L_j hξ_le1 hξ_sub_lt (G_j k)
      have hpt : L_j.val ξ_Lj - 1 = z_ξ := by change (1 + z_ξ) - 1 = z_ξ; ring
      exact h1.trans (evalOLHom_congr_pt hpt _ hz_ξ (G_j k))
    rw [hgξ_eq, mapHomog_compHomog, evalHomog_compHomog]
    have hid : ((adj₂ H_j_OL).map (evalOLHom hz_ξ)).map (RingHom.id ℂ_[p]) =
        adj₂ ((colHnGenDisc (K := ℂ_[p]) p a j).map (evalDiscHom hz_ξ)) := by
      change (adj₂ H_j_OL).map (evalOLHom hz_ξ) = _
      rw [map_adj₂, evalOLHom_colHnRing]; rfl
    rw [hid]
    have hcj_ev : ∀ v : Fin 2 → ℂ_[p],
        evalHomog (RingHom.id ℂ_[p]) (mapHomog (evalOLHom hz_ξ) c_j) v =
          evalHomog (evalOLHom hz_ξ) c v := by
      intro v; unfold evalHomog mapHomog
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [RingHom.id_apply, c_j, evalOLHom_olSeriesMapHom hle_j]
    rw [hcj_ev]
    have hHj_ξ : (colHnGenDisc (K := ℂ_[p]) p a j).map (evalDiscHom hz_ξ) =
        (colHnGenDisc (K := ℂ_[p]) p a (j - 1)).map (evalDiscHom hz_ξ) * !![a, 1; 0, 0] := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [colHnGenDisc, matrix_map_ringHom_mul]
      congr 1
      have hphi : evalDiscHom hz_ξ (phiStepDisc (K := ℂ_[p]) p (j - 1)) = 0 :=
        (evalDiscHom_phiStepDisc_eq_zero_iff ι hz_ξ_mem).mpr rfl
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [colStepGenDisc, evalDiscHom_C, hphi]
    have hu_adj : u ᵥ* adj₂ ((colHnGenDisc (K := ℂ_[p]) p a j).map (evalDiscHom hz_ξ)) =
        (-(u 0 - a * u 1)) • wCan p a (j - 1) hz_ξ := by
      rw [hHj_ξ]
      exact vecMul_adj_rankOne ((colHnGenDisc (K := ℂ_[p]) p a (j - 1)).map (evalDiscHom hz_ξ)) a u
    rw [hu_adj, evalHomog_smul_vec,
      show (-(u 0 - a * u 1)) ^ d = (-1 : ℂ_[p]) ^ d * (u 0 - a * u 1) ^ d from
        neg_eq_neg_one_mul (u 0 - a * u 1) ▸ mul_pow (-1 : ℂ_[p]) (u 0 - a * u 1) d]
    ring
  have hc₀_ne : c₀ ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ := hc0_ne
    intro h0
    have hinj : Function.Injective (olToCpHom p L₁) :=
      fun x y h ↦ Subtype.ext (Subtype.ext h)
    exact hk₀ (hinj ((congrFun h0 k₀).trans (map_zero _).symm))
  exact pure_pow_from_cross_product a (p : ℂ_[p])
    ((-1 : ℂ_[p]) ^ d * evalHomog (evalOLHom hz_ξ) c (wCan p a (j - 1) hz_ξ))
    (pow_ne_zero j (Nat.cast_ne_zero.mpr hp.ne_zero))
    (mul_ne_zero (pow_ne_zero d (by norm_num)) hz_ξ_ne)
    c₀ g_0 g_ξ hc₀_ne (by simp [Matrix.det_fin_two]) hg0_def hgξ_eval
    (fun k l ↦ by simpa only [g_0, g_ξ, map_mul] using congrArg ψ₀ (hcross k l))

private lemma abstract_at_most_one_bad_in_triple {F : Type*} [Field F]
    {a p_F : F} (ha_ne : a ≠ 0) (hp_ne : p_F ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    (c₀ : Fin (d + 1) → F)
    {j r s : ℕ} (hj : 1 ≤ j) (hr : r < 3) (hs : s < 3) (hrs : r < s)
    {μ₁ μ₂ : F} (_ : μ₁ ≠ 0) (hμ₂ : μ₂ ≠ 0)
    (h₁ : ∀ w : Fin 2 → F,
      evalHomog (RingHom.id F) c₀ w =
        μ₁ * ((w ᵥ* ((!![a, 1; -p_F, 0] : Matrix (Fin 2) (Fin 2) F) ^ (j + r))) 0 -
          a * (w ᵥ* ((!![a, 1; -p_F, 0] : Matrix (Fin 2) (Fin 2) F) ^ (j + r))) 1) ^ d)
    (h₂ : ∀ w : Fin 2 → F,
      evalHomog (RingHom.id F) c₀ w =
        μ₂ * ((w ᵥ* ((!![a, 1; -p_F, 0] : Matrix (Fin 2) (Fin 2) F) ^ (j + s))) 0 -
          a * (w ᵥ* ((!![a, 1; -p_F, 0] : Matrix (Fin 2) (Fin 2) F) ^ (j + s))) 1) ^ d) :
    False := by
  let C_mat : Matrix (Fin 2) (Fin 2) F := !![a, 1; -p_F, 0]
  let v : ℕ → (Fin 2 → F) := fun k ↦ (C_mat ^ k) *ᵥ ![1, -a]
  have hlin : ∀ (k : ℕ) (w : Fin 2 → F),
      (w ᵥ* (C_mat ^ k)) 0 - a * (w ᵥ* (C_mat ^ k)) 1 = w 0 * v k 0 + w 1 * v k 1 := by
    intro k w
    let M := C_mat ^ k
    change (w ᵥ* M) 0 - a * (w ᵥ* M) 1 = w 0 * (M *ᵥ ![1, -a]) 0 + w 1 * (M *ᵥ ![1, -a]) 1
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  let w₁ : Fin 2 → F := ![-(v (j + r) 1), v (j + r) 0]
  have hev1 : evalHomog (RingHom.id F) c₀ w₁ = 0 := by
    rw [h₁ w₁, hlin (j + r) w₁]
    have h0 : w₁ 0 * v (j + r) 0 + w₁ 1 * v (j + r) 1 = 0 := by dsimp [w₁]; ring
    rw [h0, zero_pow (by omega), mul_zero]
  have hev2 := h₂ w₁
  rw [hev1, hlin (j + s) w₁] at hev2
  have hdet_vec : ∀ (M : Matrix (Fin 2) (Fin 2) F) (x y : Fin 2 → F),
      (-(M *ᵥ x) 1) * (M *ᵥ y) 0 + (M *ᵥ x) 0 * (M *ᵥ y) 1 =
        M.det * (-(x 1) * y 0 + x 0 * y 1) := by
    intro M x y
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
    ring
  have hv_split : ∀ t : ℕ, v (j + t) = (C_mat ^ (j - 1)) *ᵥ ((C_mat ^ (t + 1)) *ᵥ ![1, -a]) := by
    intro t
    dsimp [v]
    rw [show j + t = (j - 1) + (t + 1) by omega, pow_add, Matrix.mulVec_mulVec]
  have hw1_val : w₁ 0 * v (j + s) 0 + w₁ 1 * v (j + s) 1 =
      (C_mat ^ (j - 1)).det *
        (-(((C_mat ^ (r + 1)) *ᵥ ![1, -a]) 1) * ((C_mat ^ (s + 1)) *ᵥ ![1, -a]) 0 +
          ((C_mat ^ (r + 1)) *ᵥ ![1, -a]) 0 * ((C_mat ^ (s + 1)) *ᵥ ![1, -a]) 1) := by
    dsimp [w₁]
    rw [hv_split r, hv_split s]
    exact hdet_vec (C_mat ^ (j - 1)) ((C_mat ^ (r + 1)) *ᵥ ![1, -a]) ((C_mat ^ (s + 1)) *ᵥ ![1, -a])
  have hC_det_ne : (C_mat ^ (j - 1)).det ≠ 0 := by
    rw [Matrix.det_pow]
    have : C_mat.det = p_F := by simp [C_mat, Matrix.det_fin_two]
    rw [this]
    exact pow_ne_zero (j - 1) hp_ne
  have hq1 : (C_mat ^ 1) *ᵥ ![1, -a] = ![0, -p_F] := by
    rw [pow_one]
    ext i; fin_cases i <;>
      simp [C_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hq2 : (C_mat ^ (1 + 1)) *ᵥ ![1, -a] = ![-p_F, 0] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hq1]
    ext i; fin_cases i <;>
      simp [C_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hq3 : (C_mat ^ ((1 + 1) + 1)) *ᵥ ![1, -a] = ![-p_F * a, p_F ^ 2] := by
    rw [pow_succ', ← Matrix.mulVec_mulVec, hq2]
    ext i; fin_cases i <;>
      simp [C_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hcross_ne :
      (-(((C_mat ^ (r + 1)) *ᵥ ![1, -a]) 1) * ((C_mat ^ (s + 1)) *ᵥ ![1, -a]) 0 +
        ((C_mat ^ (r + 1)) *ᵥ ![1, -a]) 0 * ((C_mat ^ (s + 1)) *ᵥ ![1, -a]) 1) ≠ 0 := by
    rcases (show (r = 0 ∧ s = 1) ∨ (r = 0 ∧ s = 2) ∨ (r = 1 ∧ s = 2) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (-(((C_mat ^ 1) *ᵥ ![1, -a]) 1) * ((C_mat ^ (1 + 1)) *ᵥ ![1, -a]) 0 +
        ((C_mat ^ 1) *ᵥ ![1, -a]) 0 * ((C_mat ^ (1 + 1)) *ᵥ ![1, -a]) 1) ≠ 0
      rw [hq1, hq2]; simp [hp_ne]
    · change (-(((C_mat ^ 1) *ᵥ ![1, -a]) 1) * ((C_mat ^ ((1 + 1) + 1)) *ᵥ ![1, -a]) 0 +
        ((C_mat ^ 1) *ᵥ ![1, -a]) 0 * ((C_mat ^ ((1 + 1) + 1)) *ᵥ ![1, -a]) 1) ≠ 0
      rw [hq1, hq3]; simp [hp_ne, ha_ne]
    · change (-(((C_mat ^ (1 + 1)) *ᵥ ![1, -a]) 1) * ((C_mat ^ ((1 + 1) + 1)) *ᵥ ![1, -a]) 0 +
        ((C_mat ^ (1 + 1)) *ᵥ ![1, -a]) 0 * ((C_mat ^ ((1 + 1) + 1)) *ᵥ ![1, -a]) 1) ≠ 0
      rw [hq2, hq3]; simp [hp_ne]
  rw [hw1_val] at hev2
  exact mul_ne_zero hμ₂ (pow_ne_zero d (mul_ne_zero hC_det_ne hcross_ne)) hev2.symm

private lemma infinite_adjacent_allGood (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (L₁ : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L₁]
    (a_OL : OLRing p L₁) (ha_ne : olToCpHom p L₁ a_OL ≠ 0) {d : ℕ} (hd : 1 ≤ d)
    (c : Fin (d + 1) → (OLRing p L₁)⟦X⟧)
    (hc0_ne : ∃ k : Fin (d + 1), PowerSeries.constantCoeff (c k) ≠ 0)
    (hirr_all : ∀ (L' : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L']
      (hle : L₁ ≤ L'),
      IsHomogIrreducible hd
        (mapHomog (algebraMap ((OLRing p L')⟦X⟧) (FractionRing ((OLRing p L')⟦X⟧)))
          (fun k ↦ olSeriesMapHom hle (c k))))
    (hinf : Set.Infinite { m : ℕ | ∃ (z : ℂ_[p]) (hz_mem : z ∈ primRootSet p m ι),
      evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem)) c
        (wCan p (olToCpHom p L₁ a_OL) m (mem_primRootSet_norm_lt_one ι hz_mem)) = 0 }) :
    Set.Infinite { n : ℕ | 1 ≤ n ∧ AllGood p ι a_OL c n ∧ AllGood p ι a_OL c (n + 1) } := by
  have hp : p.Prime := Fact.out
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have htriple : ∀ (j r s : ℕ), 1 ≤ j → r < 3 → s < 3 → r < s →
      ¬ (¬ AllGood p ι a_OL c (j + r) ∧ ¬ AllGood p ι a_OL c (j + s)) := by
    rintro j r s hj hr hs hrs ⟨hb₁, hb₂⟩
    obtain ⟨μ₁, hμ₁, heq₁⟩ := not_allGood_implies_pure_pow p ι L₁ a_OL hd c hc0_ne hirr_all
      hinf (by omega : 1 ≤ j + r) hb₁
    obtain ⟨μ₂, hμ₂, heq₂⟩ := not_allGood_implies_pure_pow p ι L₁ a_OL hd c hc0_ne hirr_all
      hinf (by omega : 1 ≤ j + s) hb₂
    exact abstract_at_most_one_bad_in_triple ha_ne hp_ne hd _ hj hr hs hrs hμ₁ hμ₂ heq₁ heq₂
  have hblock : ∀ B : ℕ, ∃ n : ℕ, 4 * B + 1 ≤ n ∧ n ≤ 4 * B + 3 ∧
      AllGood p ι a_OL c n ∧ AllGood p ι a_OL c (n + 1) := by
    intro B
    by_cases h1 : AllGood p ι a_OL c (4 * B + 1)
    · by_cases h2 : AllGood p ι a_OL c (4 * B + 2)
      · exact ⟨4 * B + 1, le_rfl, by omega, h1, h2⟩
      · have h3 : AllGood p ι a_OL c (4 * B + 3) := by
          by_contra h3
          exact htriple (4 * B + 1) 1 2 (by omega) (by omega) (by omega) (by omega) ⟨h2, h3⟩
        have h4 : AllGood p ι a_OL c (4 * B + 4) := by
          by_contra h4
          exact htriple (4 * B + 2) 0 2 (by omega) (by omega) (by omega) (by omega) ⟨h2, h4⟩
        exact ⟨4 * B + 3, by omega, le_rfl, h3, h4⟩
    · have h2 : AllGood p ι a_OL c (4 * B + 2) := by
        by_contra h2
        exact htriple (4 * B + 1) 0 1 (by omega) (by omega) (by omega) (by omega) ⟨h1, h2⟩
      have h3 : AllGood p ι a_OL c (4 * B + 3) := by
        by_contra h3
        exact htriple (4 * B + 1) 0 2 (by omega) (by omega) (by omega) (by omega) ⟨h1, h3⟩
      exact ⟨4 * B + 2, by omega, by omega, h2, h3⟩
  let g_B : ℕ → ℕ := fun B ↦ (hblock B).choose
  have hg_inj : Function.Injective g_B := by
    intro B₁ B₂ heq
    have h₁ := (hblock B₁).choose_spec
    have h₂ := (hblock B₂).choose_spec
    change 4 * B₁ + 1 ≤ g_B B₁ ∧ g_B B₁ ≤ 4 * B₁ + 3 ∧ _ at h₁
    change 4 * B₂ + 1 ≤ g_B B₂ ∧ g_B B₂ ≤ 4 * B₂ + 3 ∧ _ at h₂
    omega
  refine (Set.infinite_range_of_injective hg_inj).mono ?_
  rintro _ ⟨B, rfl⟩
  have hB := (hblock B).choose_spec
  have hge : 4 * B + 1 ≤ g_B B := hB.1
  exact ⟨by omega, hB.2.2.1, hB.2.2.2⟩

end TorsionTranslationsAndGoodPairs

section MahlerFunctionalEquationAndContradiction

private def mahlerSubstRingHom (R : Type*) [CommRing R] (p : ℕ) : R⟦X⟧ →+* R⟦X⟧ where
  toFun f := f.subst (mahlerArg R p)
  map_one' := subst_one_mahlerArg p
  map_mul' f g := PowerSeries.subst_mul (hasSubst_mahlerArg R p) f g
  map_zero' := subst_zero_mahlerArg p
  map_add' f g := PowerSeries.subst_add (hasSubst_mahlerArg R p) f g

private lemma mahlerArg_eq_X_mul_phiStepRing (R : Type*) [CommRing R] (p : ℕ) :
    mahlerArg R p = PowerSeries.X * phiStepRing R p 0 := by
  unfold mahlerArg phiStepRing
  simp only [pow_zero, one_mul]
  have h := geom_sum_mul (1 + PowerSeries.X : R⟦X⟧) p
  have hsub : (1 + PowerSeries.X : R⟦X⟧) - 1 = PowerSeries.X := by ring
  rw [hsub, mul_comm] at h
  exact h.symm

private lemma coeff_mahlerArg_pow_eq_zero_of_lt {R : Type*} [CommRing R]
    (p d e : ℕ) (h : e < d) :
    PowerSeries.coeff e ((mahlerArg R p) ^ d) = 0 := by
  rw [mahlerArg_eq_X_mul_phiStepRing, mul_pow, PowerSeries.coeff_X_pow_mul']
  exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)

private lemma coeff_mahlerSubstRingHom_eq_sum {R : Type*} [CommRing R]
    (p : ℕ) (f : R⟦X⟧) (e : ℕ) :
    PowerSeries.coeff e (mahlerSubstRingHom R p f) =
      ∑ d ∈ Finset.range (e + 1),
        PowerSeries.coeff d f * PowerSeries.coeff e ((mahlerArg R p) ^ d) := by
  change PowerSeries.coeff e (f.subst (mahlerArg R p)) = _
  rw [PowerSeries.coeff_subst' (hasSubst_mahlerArg R p)]
  simp only [smul_eq_mul]
  refine finsum_eq_sum_of_support_subset _ (s := Finset.range (e + 1)) fun d hd ↦ ?_
  rw [Function.mem_support] at hd
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact hd (by rw [coeff_mahlerArg_pow_eq_zero_of_lt p d e (by omega), mul_zero])

private lemma map_mahlerSubstRingHom {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (p : ℕ) (f : R⟦X⟧) :
    PowerSeries.map φ (mahlerSubstRingHom R p f) =
      mahlerSubstRingHom S p (PowerSeries.map φ f) := by
  ext e
  rw [PowerSeries.coeff_map, coeff_mahlerSubstRingHom_eq_sum,
    coeff_mahlerSubstRingHom_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have harg : PowerSeries.map φ ((mahlerArg R p) ^ d) = (mahlerArg S p) ^ d := by
    simp [mahlerArg]
  rw [map_mul, PowerSeries.coeff_map, ← harg, PowerSeries.coeff_map]

private lemma mahlerSubstRingHom_C {R : Type*} [CommRing R] (p : ℕ) (c : R) :
    mahlerSubstRingHom R p (PowerSeries.C c) = PowerSeries.C c :=
  subst_C_mahlerArg p c

private lemma constantCoeff_mahlerSubstRingHom {R : Type*} [CommRing R]
    (p : ℕ) (f : R⟦X⟧) :
    PowerSeries.constantCoeff (mahlerSubstRingHom R p f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_mahlerSubstRingHom_eq_sum,
    Finset.range_one, Finset.sum_singleton, pow_zero, PowerSeries.coeff_one]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

private lemma olToOpenDiscHom_mahlerSubstRingHom {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]} (f : (OLRing p L)⟦X⟧) :
    olToOpenDiscHom p L (mahlerSubstRingHom (OLRing p L) p f) =
      mahlerSubstDisc ℂ_[p] p (olToOpenDiscHom p L f) := by
  apply Subtype.ext
  exact map_mahlerSubstRingHom (olToCpHom p L) p f

private lemma evalOLHom_mahlerSubstRingHom {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]} (f : (OLRing p L)⟦X⟧)
    {z : ℂ_[p]} (hz : ‖z‖ < 1) :
    evalOLHom hz (mahlerSubstRingHom (OLRing p L) p f) =
      evalOLHom (norm_mahlerPoint_lt_one (Fact.out : p.Prime).pos hz) f := by
  unfold evalOLHom
  simp only [RingHom.comp_apply, olToOpenDiscHom_mahlerSubstRingHom,
    evalDiscHom_mahlerSubstDisc (Fact.out : p.Prime).pos _ hz]

private lemma mahlerArg_coeff_Formula {R : Type*} [CommRing R] (p i : ℕ) :
    PowerSeries.coeff i (mahlerArg R p) =
      if i = 0 then 0 else if i ≤ p then (p.choose i : R) else 0 := by
  have hexp : mahlerArg R p =
      ∑ j ∈ (Finset.range (p + 1)).erase 0, PowerSeries.C (p.choose j : R) * PowerSeries.X ^ j := by
    unfold mahlerArg
    rw [add_comm (1 : R⟦X⟧), add_pow]
    simp only [one_pow, mul_one]
    have h0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
    rw [← Finset.add_sum_erase _ _ h0]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, ← map_natCast PowerSeries.C (p.choose j)]
  rw [hexp, map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hi0 hip
  · subst hi0
    refine Finset.sum_eq_zero fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hj).1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji
    · intro hnot
      exfalso; apply hnot
      exact Finset.mem_erase.mpr ⟨hi0, Finset.mem_range.mpr (by omega)⟩
  · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    have hjp : j < p + 1 := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
    omega

private lemma mahlerArg_first_unit_pow {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]} (d : ℕ) :
    (∀ i < p * d,
      ‖((PowerSeries.coeff i ((mahlerArg (OLRing p L) p) ^ d) : OLRing p L) : L)‖ < 1) ∧
    ‖((PowerSeries.coeff (p * d) ((mahlerArg (OLRing p L) p) ^ d) : OLRing p L) : L)‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hone : (∀ i < p,
      ‖((PowerSeries.coeff i (mahlerArg (OLRing p L) p) : OLRing p L) : L)‖ < 1) ∧
      ‖((PowerSeries.coeff p (mahlerArg (OLRing p L) p) : OLRing p L) : L)‖ = 1 := by
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [mahlerArg_coeff_Formula p i]
      rcases eq_or_ne i 0 with rfl | hi0
      · simp
      · have hcond : (if i = 0 then (0 : OLRing p L) else if i ≤ p then (p.choose i : OLRing p L) else 0) =
            (p.choose i : OLRing p L) := by
          split_ifs with h1 h2
          · exact absurd h1 hi0
          · rfl
          · omega
        rw [hcond]
        obtain ⟨q, hq⟩ := hp.dvd_choose_self hi0 hi
        change ‖((p.choose i : ℕ) : ℂ_[p])‖ < 1
        rw [hq, Nat.cast_mul, norm_mul, norm_p_padicComplex p]
        have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt)
        have hq_le : ‖(q : ℂ_[p])‖ ≤ 1 := norm_natCast_le_one_ultra q
        calc (p : ℝ)⁻¹ * ‖(q : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hq_le (inv_nonneg.mpr (Nat.cast_nonneg p))
          _ < 1 := by rwa [mul_one]
    · rw [mahlerArg_coeff_Formula p p]
      have hcond : (if p = 0 then (0 : OLRing p L) else if p ≤ p then (p.choose p : OLRing p L) else 0) = 1 := by
        split_ifs with h1 h2
        · exact absurd h1 hp.ne_zero
        · simp
        · exact absurd le_rfl h2
      rw [hcond]
      simp
  induction d with
  | zero =>
    simp only [Nat.mul_zero, pow_zero]
    refine ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero i), ?_⟩
    simp
  | succ d ih =>
    rw [pow_succ, Nat.mul_succ]
    exact norm_coeff_mul_eq_one_of_first_units _ _ (p * d) p ih.1 ih.2 hone.1 hone.2

private lemma exists_unitCoeff_mahlerSubstOL {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]} {f : (OLRing p L)⟦X⟧}
    (hf : ∃ n, ‖((PowerSeries.coeff n f : OLRing p L) : L)‖ = 1) :
    ∃ m, ‖((PowerSeries.coeff m (mahlerSubstRingHom (OLRing p L) p f) : OLRing p L) : L)‖ = 1 := by
  have hp : p.Prime := Fact.out
  let ι : OLRing p L →+* L := (OLRing p L).subtype
  let n₀ := Nat.find hf
  have hn₀_unit : ‖((PowerSeries.coeff n₀ f : OLRing p L) : L)‖ = 1 := Nat.find_spec hf
  have hn₀_lt : ∀ d < n₀, ‖((PowerSeries.coeff d f : OLRing p L) : L)‖ < 1 := fun d hd ↦
    lt_of_le_of_ne (PowerSeries.coeff d f).2 (Nat.find_min hf hd)
  refine ⟨p * n₀, ?_⟩
  change ‖ι (PowerSeries.coeff (p * n₀) (mahlerSubstRingHom (OLRing p L) p f))‖ = 1
  rw [coeff_mahlerSubstRingHom_eq_sum]
  have hmem : n₀ ∈ Finset.range (p * n₀ + 1) := by
    rw [Finset.mem_range]
    have : 1 * n₀ ≤ p * n₀ := Nat.mul_le_mul_right n₀ hp.one_lt.le
    omega
  rw [← Finset.add_sum_erase _ _ hmem, map_add, map_mul, map_sum]
  simp_rw [map_mul]
  let A_val : L := ι (PowerSeries.coeff n₀ f) *
    ι (PowerSeries.coeff (p * n₀) ((mahlerArg (OLRing p L) p) ^ n₀))
  let B_val : L := ∑ d ∈ (Finset.range (p * n₀ + 1)).erase n₀,
    ι (PowerSeries.coeff d f) *
      ι (PowerSeries.coeff (p * n₀) ((mahlerArg (OLRing p L) p) ^ d))
  change ‖A_val + B_val‖ = 1
  have hA : ‖A_val‖ = 1 := by
    rw [show A_val = ((PowerSeries.coeff n₀ f : OLRing p L) : L) *
      ((PowerSeries.coeff (p * n₀) ((mahlerArg (OLRing p L) p) ^ n₀) : OLRing p L) : L) from rfl,
      norm_mul, hn₀_unit, (mahlerArg_first_unit_pow n₀).2, mul_one]
  have hB : ‖B_val‖ < 1 := by
    let S := (Finset.range (p * n₀ + 1)).erase n₀
    have hterm : ∀ d ∈ S, ‖ι (PowerSeries.coeff d f) *
        ι (PowerSeries.coeff (p * n₀) ((mahlerArg (OLRing p L) p) ^ d))‖ < 1 := by
      intro d hd
      have hne : d ≠ n₀ := (Finset.mem_erase.mp hd).1
      rw [norm_mul]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (mul_le_mul_of_nonneg_left
          (PowerSeries.coeff (p * n₀) ((mahlerArg (OLRing p L) p) ^ d)).2 (norm_nonneg _)).trans_lt
          (by simpa [ι] using hn₀_lt d hlt)
      · have hp_lt : p * n₀ < p * d := Nat.mul_lt_mul_of_pos_left hgt hp.pos
        exact (mul_le_mul_of_nonneg_right (PowerSeries.coeff d f).2 (norm_nonneg _)).trans_lt
          (by simpa [ι] using (mahlerArg_first_unit_pow d).1 (p * n₀) hp_lt)
    have hfin : ∀ (T : Finset ℕ), (∀ d ∈ T, d ∈ S) →
        ‖∑ d ∈ T, ι (PowerSeries.coeff d f) *
          ι (PowerSeries.coeff (p * n₀) ((mahlerArg (OLRing p L) p) ^ d))‖ < 1 := by
      intro T hT
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.sum_insert has]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
          (max_lt (hterm a (hT a (Finset.mem_insert_self a s)))
            (ih fun x hx ↦ hT x (Finset.mem_insert_of_mem hx)))
    exact hfin S fun d hd ↦ hd
  have hle1 : ‖A_val + B_val‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max A_val B_val).trans (by rw [hA]; exact max_le le_rfl hB.le)
  have hge1 : 1 ≤ ‖A_val + B_val‖ := by
    have hu : ‖A_val‖ ≤ max ‖A_val + B_val‖ ‖-B_val‖ := by
      simpa only [add_neg_cancel_right] using
        IsUltrametricDist.norm_add_le_max (A_val + B_val) (-B_val)
    rw [hA, norm_neg] at hu
    rcases le_max_iff.mp hu with h1 | h2
    · exact h1
    · linarith
  exact le_antisymm hle1 hge1

private lemma mahlerPoint_mem_primRootSet {p n : ℕ} [Fact p.Prime]
    (ι : ℂ →+* ℂ_[p]) (hn : 1 ≤ n) {z : ℂ_[p]} (hz_mem : z ∈ primRootSet p n ι) :
    (1 + z) ^ p - 1 ∈ primRootSet p (n - 1) ι := by
  have hp : p.Prime := Fact.out
  let hz := mem_primRootSet_norm_lt_one ι hz_mem
  let z' : ℂ_[p] := (1 + z) ^ p - 1
  have hz' : ‖z'‖ < 1 := norm_mahlerPoint_lt_one hp.pos hz
  let y : ℂ_[p] := 1 + z
  have hy : IsPrimitiveRoot y (p ^ (n + 1)) := mem_primRootSet_isPrimitiveRoot ι hz_mem
  have hphi_ev : evalDiscHom hz' (phiStepDisc (K := ℂ_[p]) p (n - 1)) =
      ∑ h ∈ Finset.range p, (y ^ (p ^ n)) ^ h := by
    unfold phiStepDisc
    simp only [map_sum, map_pow, map_add, map_one, evalDiscHom_X]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have h1z' : 1 + z' = y ^ p := by dsimp [z', y]; ring
    rw [h1z', ← pow_mul, ← mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega, pow_mul]
  have hmul0 : (∑ h ∈ Finset.range p, (y ^ (p ^ n)) ^ h) * (y ^ (p ^ n) - 1) = 0 := by
    rw [geom_sum_mul, ← pow_mul, ← pow_succ, hy.pow_eq_one, sub_self]
  have hypn_ne : y ^ (p ^ n) - 1 ≠ 0 := by
    intro h0
    have hdvd := hy.dvd_of_pow_eq_one (p ^ n) (sub_eq_zero.mp h0)
    have hlt : p ^ n < p ^ (n + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self n)
    exact Nat.not_dvd_of_pos_of_lt (pow_pos hp.pos n) hlt hdvd
  have hev0 : evalDiscHom hz' (phiStepDisc (K := ℂ_[p]) p (n - 1)) = 0 := by
    rw [hphi_ev]
    exact (mul_eq_zero.mp hmul0).resolve_right hypn_ne
  rw [phiStepDisc_eq_prod_primRootSet p (n - 1) ι, map_prod, Finset.prod_eq_zero_iff] at hev0
  obtain ⟨z'', hz''_mem, hz''_eq⟩ := hev0
  rw [map_sub, evalDiscHom_X, evalDiscHom_C, sub_eq_zero] at hz''_eq
  dsimp [z'] at hz''_eq
  rwa [hz''_eq]

private lemma colHnGenDisc_mahler_recursion {p : ℕ} [Fact p.Prime]
    (hp : 0 < p) (a : ℂ_[p]) (n : ℕ) {z : ℂ_[p]} (hz : ‖z‖ < 1) :
    (colHnGenDisc (K := ℂ_[p]) p a (n + 1)).map (evalDiscHom hz) =
      (colStepGenDisc (K := ℂ_[p]) p a 0).map (evalDiscHom hz) *
        (colHnGenDisc (K := ℂ_[p]) p a n).map (evalDiscHom (norm_mahlerPoint_lt_one hp hz)) := by
  let hz' := norm_mahlerPoint_lt_one hp hz
  have hstep_shift : ∀ k : ℕ,
      (colStepGenDisc (K := ℂ_[p]) p a (k + 1)).map (evalDiscHom hz) =
        (colStepGenDisc (K := ℂ_[p]) p a k).map (evalDiscHom hz') := by
    intro k
    have hphi : evalDiscHom hz (phiStepDisc (K := ℂ_[p]) p (k + 1)) =
        evalDiscHom hz' (phiStepDisc (K := ℂ_[p]) p k) := by
      unfold phiStepDisc
      simp only [map_sum, map_pow, map_add, map_one, evalDiscHom_X]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have h1 : 1 + ((1 + z) ^ p - 1) = (1 + z) ^ p := by ring
      rw [h1, ← pow_mul, ← mul_assoc, ← pow_succ']
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [colStepGenDisc, evalDiscHom_C, hphi]
  induction n with
  | zero =>
    have h0_l : (colHnGenDisc (K := ℂ_[p]) p a 0).map (evalDiscHom hz) = 1 := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [colHnGenDisc]
    have h0_r : (colHnGenDisc (K := ℂ_[p]) p a 0).map (evalDiscHom hz') = 1 := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [colHnGenDisc]
    rw [show colHnGenDisc (K := ℂ_[p]) p a 1 =
      colHnGenDisc p a 0 * colStepGenDisc p a 0 from rfl,
      matrix_map_ringHom_mul, h0_l, h0_r, Matrix.one_mul, Matrix.mul_one]
  | succ n ih =>
    rw [colHnGenDisc, matrix_map_ringHom_mul, ih, Matrix.mul_assoc, hstep_shift n]
    rw [colHnGenDisc, matrix_map_ringHom_mul]

private lemma compHomog_antidiag_coeff {A : Type*} [CommRing A] {d : ℕ}
    (h : Fin (d + 1) → A) (b : A) (i : Fin (d + 1)) :
    (compHomog h !![0, 1; b, 0]) ⟨d - i.1, by omega⟩ = b ^ i.1 * h i := by
  rw [← coeff_toAffinePoly_fin (compHomog h !![0, 1; b, 0]), ← evalHomog_polyX_one,
    evalHomog_compHomog]
  have hv : (![Polynomial.X, (1 : Polynomial A)] : Fin 2 → Polynomial A) ᵥ*
      (!![0, (1 : A); b, 0] : Matrix (Fin 2) (Fin 2) A).map Polynomial.C =
      ![Polynomial.C b, Polynomial.X] := by
    ext r; fin_cases r <;>
      simp [Matrix.vecMul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
  rw [hv]
  unfold evalHomog
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Polynomial.C_pow,
    ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hji
    exact ite_eq_right_iff.mpr fun heq ↦
      absurd (Fin.ext (by have := i.2; have := j.2; omega)) hji
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

private lemma unipotent_shift_mahler_coeff {R : Type*} [CommRing R] {d : ℕ}
    (p : ℕ) (a_R : R) (c : Fin (d + 1) → R⟦X⟧) (i : Fin (d + 1)) :
    (compHomog (mapHomog (mahlerSubstRingHom R p) c) (colStepRing p a_R 0))
      ⟨d - i.1, by omega⟩ =
      (-phiStepRing R p 0) ^ i.1 *
        mahlerSubstRingHom R p ((compHomog c !![1, 0; PowerSeries.C a_R, 1]) i) := by
  let U_pos : Matrix (Fin 2) (Fin 2) R⟦X⟧ := !![1, 0; PowerSeries.C a_R, 1]
  let U_neg : Matrix (Fin 2) (Fin 2) R⟦X⟧ := !![1, 0; -PowerSeries.C a_R, 1]
  let f : Fin (d + 1) → R⟦X⟧ := compHomog c U_pos
  have hU_inv : U_neg * U_pos = 1 := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [U_pos, U_neg, Matrix.mul_apply, Fin.sum_univ_two]
  have hc_eq : c = compHomog f U_neg := by
    dsimp [f]; rw [compHomog_comp, hU_inv, compHomog_one]
  have hU_mahler : U_neg.map (mahlerSubstRingHom R p) = U_neg := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [U_neg, mahlerSubstRingHom_C]
  have hmc_eq : mapHomog (mahlerSubstRingHom R p) c =
      compHomog (mapHomog (mahlerSubstRingHom R p) f) U_neg := by
    conv_lhs => rw [hc_eq]
    rw [mapHomog_compHomog, hU_mahler]
  have hCU : colStepRing p a_R 0 * U_neg = !![0, 1; -phiStepRing R p 0, 0] := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [colStepRing, U_neg, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmc_eq, compHomog_comp, hCU]
  exact compHomog_antidiag_coeff (mapHomog (mahlerSubstRingHom R p) f) (-phiStepRing R p 0) i

private lemma exists_unitCoeff_phiStepRing_neg {p : ℕ} [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) :
    ∃ n, ‖((PowerSeries.coeff n (-phiStepRing (OLRing p L) p 0) : OLRing p L) : L)‖ = 1 := by
  have hp : p.Prime := Fact.out
  refine ⟨p - 1, ?_⟩
  have hcoeff : PowerSeries.coeff (p - 1) (phiStepRing (OLRing p L) p 0) = 1 := by
    have hX := mahlerArg_eq_X_mul_phiStepRing (OLRing p L) p
    have hc := congrArg (PowerSeries.coeff ((p - 1) + 1)) hX
    rw [PowerSeries.coeff_succ_X_mul, Nat.sub_add_cancel hp.one_lt.le,
      mahlerArg_coeff_Formula p p] at hc
    have hcond : (if p = 0 then (0 : OLRing p L) else if p ≤ p then (p.choose p : OLRing p L) else 0) = 1 := by
      split_ifs with h1 h2
      · exact absurd h1 hp.ne_zero
      · simp
      · exact absurd le_rfl h2
    rw [hcond] at hc
    exact hc.symm
  rw [map_neg, hcoeff]
  simp

private lemma exists_unitCoeff_of_compHomog {p : ℕ} [Fact p.Prime]
    {L : IntermediateField ℚ_[p] ℂ_[p]} {d : ℕ}
    {f : Fin (d + 1) → (OLRing p L)⟦X⟧}
    {M : Matrix (Fin 2) (Fin 2) ((OLRing p L)⟦X⟧)}
    {k₀ : Fin (d + 1)} {n₀ : ℕ}
    (hunit : ‖((PowerSeries.coeff n₀ ((compHomog f M) k₀) : OLRing p L) : L)‖ = 1) :
    ∃ (i : Fin (d + 1)) (n : ℕ),
      ‖((PowerSeries.coeff n (f i) : OLRing p L) : L)‖ = 1 := by
  let ι : OLRing p L →+* L := (OLRing p L).subtype
  by_contra hall
  simp only [not_exists] at hall
  have hlt_all : ∀ (i : Fin (d + 1)) (n : ℕ),
      ‖((PowerSeries.coeff n (f i) : OLRing p L) : L)‖ < 1 := fun i n ↦
    lt_of_le_of_ne (PowerSeries.coeff n (f i)).2 (hall i n)
  have hmul_lt : ∀ (u v : (OLRing p L)⟦X⟧),
      (∀ n, ‖((PowerSeries.coeff n u : OLRing p L) : L)‖ < 1) →
      (∀ n, ‖((PowerSeries.coeff n (u * v) : OLRing p L) : L)‖ < 1) := by
    intro u v hu n
    change ‖ι (PowerSeries.coeff n (u * v))‖ < 1
    rw [PowerSeries.coeff_mul, map_sum]
    simp_rw [map_mul]
    have hfin : ∀ S : Finset (ℕ × ℕ),
        ‖∑ x ∈ S, ι (PowerSeries.coeff x.1 u) * ι (PowerSeries.coeff x.2 v)‖ < 1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.sum_insert has]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ih)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (PowerSeries.coeff a.2 v).2 (norm_nonneg _)).trans_lt
          (by simpa [ι] using hu a.1)
    exact hfin (Finset.antidiagonal n)
  have hpoly_lt : ∀ (i : Fin (d + 1)) (Q : Polynomial ((OLRing p L)⟦X⟧)) (deg n : ℕ),
      ‖((PowerSeries.coeff n ((Polynomial.C (f i) * Q).coeff deg) : OLRing p L) : L)‖ < 1 := by
    intro i Q deg n
    rw [Polynomial.coeff_C_mul]
    exact hmul_lt (f i) (Q.coeff deg) (hlt_all i) n
  have hcomp : (compHomog f M) k₀ =
      ∑ i : Fin (d + 1),
        (Polynomial.C (f i) *
          ((Polynomial.C (M 0 0) * Polynomial.X + Polynomial.C (M 1 0)) ^ i.1 *
            (Polynomial.C (M 0 1) * Polynomial.X + Polynomial.C (M 1 1)) ^ (d - i.1))).coeff k₀.1 := by
    simp only [compHomog, compHomogPoly, Polynomial.finsetSum_coeff, mul_assoc]
  have hsum_lt : ∀ (S : Finset (Fin (d + 1))),
      ‖((PowerSeries.coeff n₀ (∑ i ∈ S,
        (Polynomial.C (f i) *
          ((Polynomial.C (M 0 0) * Polynomial.X + Polynomial.C (M 1 0)) ^ i.1 *
            (Polynomial.C (M 0 1) * Polynomial.X + Polynomial.C (M 1 1)) ^ (d - i.1))).coeff k₀.1) :
          OLRing p L) : L)‖ < 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, map_add]
      change ‖ι (PowerSeries.coeff n₀ _) + ι (PowerSeries.coeff n₀ _)‖ < 1
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (hpoly_lt a _ k₀.1 n₀) ih)
  have hlt := hsum_lt Finset.univ
  rw [← hcomp, hunit] at hlt
  exact lt_irrefl 1 hlt

private lemma triangular_eigenvalue_eq {F : Type*} [Field F]
    {a p_F α β g₀ : F} (hα_quad : α ^ 2 - a * α + p_F = 0) (hαβ_add : α + β = a)
    {d : ℕ} {c₀ : Fin (d + 1) → F} (hc₀_ne : c₀ ≠ 0)
    (hc_eig : compHomog c₀ !![a, 1; -p_F, 0] = fun k ↦ g₀ * c₀ k) :
    ∃ k₀ ≤ d, g₀ = β ^ k₀ * α ^ (d - k₀) := by
  let S_mat : Matrix (Fin 2) (Fin 2) F := !![1, 0; α, 1]
  let S_inv : Matrix (Fin 2) (Fin 2) F := !![1, 0; -α, 1]
  let T_mat : Matrix (Fin 2) (Fin 2) F := !![β, 1; 0, α]
  have hS_inv : S_inv * S_mat = 1 := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [S_mat, S_inv, Matrix.mul_apply, Fin.sum_univ_two]
  have hTS : T_mat * S_mat = S_mat * !![a, 1; -p_F, 0] := by
    ext r s; fin_cases r <;> fin_cases s <;>
      simp [T_mat, S_mat, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [← hαβ_add, add_comm]
    · linear_combination hα_quad
  let h : Fin (d + 1) → F := compHomog c₀ S_mat
  have hh_ne : ∃ n : ℕ, ∃ hn : n < d + 1, h ⟨n, hn⟩ ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_ne_iff] at hall
    have hh0 : h = 0 := by ext ⟨n, hn⟩; exact hall n hn
    have hinv : compHomog h S_inv = c₀ := by
      dsimp [h]; rw [compHomog_comp, hS_inv, compHomog_one]
    have hcomp0 : compHomog (0 : Fin (d + 1) → F) S_inv = 0 := by
      ext k; simp [compHomog, compHomogPoly]
    rw [hh0, hcomp0] at hinv
    exact hc₀_ne hinv.symm
  let k₀ := Nat.find hh_ne
  have hk₀_lt : k₀ < d + 1 := (Nat.find_spec hh_ne).choose
  have hhk₀_ne : h ⟨k₀, hk₀_lt⟩ ≠ 0 := (Nat.find_spec hh_ne).choose_spec
  have hh_min : ∀ i < k₀, ∀ hi : i < d + 1, h ⟨i, hi⟩ = 0 := by
    intro i hi hi_lt
    by_contra hne
    exact Nat.find_min hh_ne hi ⟨hi_lt, hne⟩
  have hh_eig : (compHomog h T_mat) ⟨k₀, hk₀_lt⟩ = g₀ * h ⟨k₀, hk₀_lt⟩ := by
    have h1 : compHomog h T_mat = compHomog (compHomog c₀ !![a, 1; -p_F, 0]) S_mat := by
      dsimp [h]; rw [compHomog_comp, hTS, ← compHomog_comp]
    rw [h1, hc_eig]
    change (compHomogPoly (fun k ↦ g₀ * c₀ k) S_mat).coeff k₀ =
      g₀ * (compHomogPoly c₀ S_mat).coeff k₀
    have hpoly : compHomogPoly (fun k ↦ g₀ * c₀ k) S_mat =
        Polynomial.C g₀ * compHomogPoly c₀ S_mat := by
      unfold compHomogPoly
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.C_mul]
      ring
    rw [hpoly, Polynomial.coeff_C_mul]
  have hh_tri : (compHomog h T_mat) ⟨k₀, hk₀_lt⟩ =
      h ⟨k₀, hk₀_lt⟩ * β ^ k₀ * α ^ (d - k₀) := by
    rw [← coeff_toAffinePoly_fin (compHomog h T_mat), ← evalHomog_polyX_one, evalHomog_compHomog]
    have hv : (![Polynomial.X, (1 : Polynomial F)] : Fin 2 → Polynomial F) ᵥ*
        T_mat.map Polynomial.C =
        ![Polynomial.C β * Polynomial.X, Polynomial.X + Polynomial.C α] := by
      ext r; fin_cases r <;>
        simp [T_mat, Matrix.vecMul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
    rw [hv]
    unfold evalHomog
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single ⟨k₀, hk₀_lt⟩]
    · dsimp only
      have hrw : Polynomial.C (h ⟨k₀, hk₀_lt⟩) * (Polynomial.C β * Polynomial.X) ^ k₀ *
          (Polynomial.X + Polynomial.C α) ^ (d - k₀) =
          Polynomial.C (h ⟨k₀, hk₀_lt⟩ * β ^ k₀) *
            (Polynomial.X ^ k₀ * (Polynomial.X + Polynomial.C α) ^ (d - k₀)) := by
        rw [mul_pow, ← Polynomial.C_pow, Polynomial.C_mul]
        ring
      rw [hrw, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot), Nat.sub_self]
      have hc0 : ((Polynomial.X + Polynomial.C α) ^ (d - k₀)).coeff 0 = α ^ (d - k₀) := by
        rw [Polynomial.coeff_zero_eq_eval_zero]
        simp
      rw [hc0, mul_assoc]
    · intro k _ hk_ne
      rcases lt_or_gt_of_ne (fun hval ↦ hk_ne (Fin.ext hval)) with hlt | hgt
      · rw [hh_min k.1 hlt k.2, map_zero, zero_mul, zero_mul, Polynomial.coeff_zero]
      · dsimp only at hgt
        have hrw : Polynomial.C (h k) * (Polynomial.C β * Polynomial.X) ^ k.1 *
            (Polynomial.X + Polynomial.C α) ^ (d - k.1) =
            Polynomial.C (h k * β ^ k.1) *
              (Polynomial.X ^ k.1 * (Polynomial.X + Polynomial.C α) ^ (d - k.1)) := by
          rw [mul_pow, ← Polynomial.C_pow, Polynomial.C_mul]
          ring
        rw [hrw, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
          ite_eq_right_iff.mpr (fun hle ↦ absurd hle (by omega)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  refine ⟨k₀, Nat.lt_succ_iff.mp hk₀_lt, ?_⟩
  apply mul_right_cancel₀ hhk₀_ne
  rw [← hh_eig, hh_tri]
  ring

private lemma constant_term_norm_sq_eq (p : ℕ) [Fact p.Prime]
    {a : ℂ_[p]} (ha_slope : ‖a‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)))
    {d : ℕ} {c₀ : Fin (d + 1) → ℂ_[p]} (hc₀_ne : c₀ ≠ 0)
    {g₀ : ℂ_[p]}
    (hc_eig : compHomog c₀ !![a, 1; -(p : ℂ_[p]), 0] = fun k ↦ g₀ * c₀ k) :
    ‖g₀‖ ^ 2 = ((p : ℝ)⁻¹) ^ d ∧ g₀ ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp_inv_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have ha_sq : ‖a‖ ^ 2 ≤ (p : ℝ)⁻¹ := by
    calc ‖a‖ ^ 2 ≤ ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg a) ha_slope 2
      _ = (p : ℝ) ^ (-(1 / 2 : ℝ) * ((2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hp_pos.le]
      _ = (p : ℝ) ^ (-1 : ℝ) := by norm_num
      _ = (p : ℝ)⁻¹ := Real.rpow_neg_one (p : ℝ)
  let Q_quad : Polynomial ℂ_[p] :=
    Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C (p : ℂ_[p])
  have hQ_coeff2 : Q_quad.coeff 2 = 1 := by
    dsimp [Q_quad]
    rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
    simp
  have hQ_ne : Q_quad ≠ 0 := fun h0 ↦
    one_ne_zero (hQ_coeff2.symm.trans (by rw [h0, Polynomial.coeff_zero]))
  have hQ_deg_ne0 : Q_quad.degree ≠ 0 := by
    have hge : 2 ≤ Q_quad.natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hQ_coeff2]; exact one_ne_zero)
    rw [Polynomial.degree_eq_natDegree hQ_ne]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨α, hα_ev⟩ := IsAlgClosed.exists_root Q_quad hQ_deg_ne0
  have hα_quad : α ^ 2 - a * α + (p : ℂ_[p]) = 0 := by
    simpa [Q_quad, Polynomial.IsRoot] using hα_ev
  let β : ℂ_[p] := a - α
  have hαβ_add : α + β = a := by dsimp [β]; ring
  have hαβ_mul : α * β = (p : ℂ_[p]) := by dsimp [β]; linear_combination -hα_quad
  have hβ_quad : β ^ 2 - a * β + (p : ℂ_[p]) = 0 := by dsimp [β]; linear_combination hα_quad
  have hroot_norm_le : ∀ {x : ℂ_[p]}, x ^ 2 - a * x + (p : ℂ_[p]) = 0 → ‖x‖ ^ 2 ≤ (p : ℝ)⁻¹ := by
    intro x hx
    by_contra hgt
    replace hgt : (p : ℝ)⁻¹ < ‖x‖ ^ 2 := lt_of_not_ge hgt
    have ha_lt_x : ‖a‖ < ‖x‖ := by nlinarith [norm_nonneg a, norm_nonneg x]
    have hx_eq : x ^ 2 = a * x + -(p : ℂ_[p]) := by linear_combination hx
    have hmax : ‖x‖ ^ 2 ≤ max (‖a‖ * ‖x‖) (p : ℝ)⁻¹ := by
      calc ‖x‖ ^ 2 = ‖x ^ 2‖ := (norm_pow x 2).symm
        _ = ‖a * x + -(p : ℂ_[p])‖ := congrArg norm hx_eq
        _ ≤ max ‖a * x‖ ‖-(p : ℂ_[p])‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = max (‖a‖ * ‖x‖) (p : ℝ)⁻¹ := by rw [norm_mul, norm_neg, norm_p_padicComplex p]
    have h1 : ‖a‖ * ‖x‖ < ‖x‖ ^ 2 := by nlinarith [norm_nonneg a, norm_nonneg x]
    have h2 : max (‖a‖ * ‖x‖) (p : ℝ)⁻¹ < ‖x‖ ^ 2 := max_lt h1 hgt
    linarith
  have hα_le : ‖α‖ ^ 2 ≤ (p : ℝ)⁻¹ := hroot_norm_le hα_quad
  have hβ_le : ‖β‖ ^ 2 ≤ (p : ℝ)⁻¹ := hroot_norm_le hβ_quad
  have hprod_norm : ‖α‖ * ‖β‖ = (p : ℝ)⁻¹ := by
    rw [← norm_mul, hαβ_mul, norm_p_padicComplex p]
  have hsq_prod : (‖α‖ ^ 2) * (‖β‖ ^ 2) = ((p : ℝ)⁻¹) ^ 2 := by
    calc (‖α‖ ^ 2) * (‖β‖ ^ 2) = (‖α‖ * ‖β‖) ^ 2 := by ring
      _ = ((p : ℝ)⁻¹) ^ 2 := by rw [hprod_norm]
  have hα_sq : ‖α‖ ^ 2 = (p : ℝ)⁻¹ := by nlinarith
  have hβ_sq : ‖β‖ ^ 2 = (p : ℝ)⁻¹ := by nlinarith
  obtain ⟨k₀, hk₀_le, hg₀_eq⟩ := triangular_eigenvalue_eq hα_quad hαβ_add hc₀_ne hc_eig
  have hg₀_sq : ‖g₀‖ ^ 2 = ((p : ℝ)⁻¹) ^ d := by
    rw [hg₀_eq, norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul,
      mul_comm k₀ 2, mul_comm (d - k₀) 2, pow_mul, pow_mul, hβ_sq, hα_sq, ← pow_add,
      show k₀ + (d - k₀) = d by omega]
  refine ⟨hg₀_sq, fun h0 ↦ ?_⟩
  rw [h0, norm_zero, zero_pow (by norm_num)] at hg₀_sq
  exact (pow_pos hp_inv_pos d).ne hg₀_sq

private lemma poly_X_pow_dvd_of_coeff_zero {F : Type*} [CommRing F] {d m : ℕ}
    (q : Fin (d + 1) → F) (hq : ∀ i : Fin (d + 1), i.1 < m → q i = 0) :
    (Polynomial.X : Polynomial F) ^ m ∣ toAffinePoly q := by
  unfold toAffinePoly
  refine Finset.dvd_sum fun k _ ↦ ?_
  by_cases hlt : k.1 < m
  · rw [hq k hlt, map_zero]
    exact dvd_zero _
  · refine ⟨Polynomial.monomial (k.1 - m) (q k), ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    calc Polynomial.C (q k) * Polynomial.X ^ k.1
        = Polynomial.X ^ m * (Polynomial.C (q k) * Polynomial.X ^ (k.1 - m)) := by
          rw [mul_left_comm, ← pow_add, show m + (k.1 - m) = k.1 by omega]

private lemma abstract_orbit_multiplicity_three_mul_le {F : Type*} [Field F]
    {a p_F : F} (ha_ne : a ≠ 0) (hp_ne : p_F ≠ 0) {d m : ℕ} (hm_lt : m < d + 1)
    {c₀ f₀ : Fin (d + 1) → F} {g₀ : F} (hg₀_ne : g₀ ≠ 0)
    (hf_def : f₀ = compHomog c₀ !![1, 0; a, 1])
    (hc_eig : compHomog c₀ !![a, 1; -p_F, 0] = fun k ↦ g₀ * c₀ k)
    (hunip0 : ∀ i : Fin (d + 1),
      (-p_F) ^ i.1 * f₀ i = g₀ * c₀ ⟨d - i.1, by omega⟩)
    (hf_min : ∀ i : Fin (d + 1), i.1 < m → f₀ i = 0)
    (hf_m_ne : f₀ ⟨m, hm_lt⟩ ≠ 0) :
    3 * m ≤ d := by
  let P_c : Polynomial F := toAffinePoly c₀
  have hc_dm_ne : c₀ ⟨d - m, by omega⟩ ≠ 0 := by
    intro h0
    have h1 := hunip0 ⟨m, hm_lt⟩
    rw [h0, mul_zero] at h1
    exact mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr hp_ne)) hf_m_ne h1
  have hPc_ne : P_c ≠ 0 := by
    intro h0
    have hc := congrArg (fun P ↦ P.coeff (d - m)) h0
    rw [coeff_toAffinePoly_fin c₀ ⟨d - m, by omega⟩, Polynomial.coeff_zero] at hc
    exact hc_dm_ne hc
  have hPc_deg : P_c.natDegree ≤ d - m := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_toAffinePoly]
    split_ifs with hnd
    · have hle_nd : n ≤ d := Nat.lt_succ_iff.mp hnd
      have hi_lt : d - n < m := by omega
      have h1 := hunip0 ⟨d - n, by omega⟩
      rw [hf_min ⟨d - n, by omega⟩ hi_lt, mul_zero] at h1
      have hsub : (⟨d - (d - n), by omega⟩ : Fin (d + 1)) = ⟨n, hnd⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hsub] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hg₀_ne
    · rfl
  have hcomp_shift : ∀ (q : Fin (d + 1) → F) (x₀ : F),
      toAffinePoly (compHomog q !![1, 0; -x₀, 1]) =
        (toAffinePoly q).comp (Polynomial.X - Polynomial.C x₀) := by
    intro q x₀
    rw [← evalHomog_polyX_one, evalHomog_compHomog]
    have hv : (![Polynomial.X, (1 : Polynomial F)] : Fin 2 → Polynomial F) ᵥ*
        (!![1, (0 : F); -x₀, 1] : Matrix (Fin 2) (Fin 2) F).map Polynomial.C =
        ![Polynomial.X - Polynomial.C x₀, 1] := by
      ext r; fin_cases r <;>
        simp [Matrix.vecMul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail]
      ring
    rw [hv]
    unfold evalHomog toAffinePoly
    simp [Polynomial.sum_comp, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hc_from_f : c₀ = compHomog f₀ !![1, 0; -a, 1] := by
    rw [hf_def, compHomog_comp]
    have h1 : (!![1, (0 : F); -a, 1] : Matrix (Fin 2) (Fin 2) F) * !![1, 0; a, 1] = 1 := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1, compHomog_one]
  have hdvd_a : (Polynomial.X - Polynomial.C a) ^ m ∣ P_c := by
    obtain ⟨R_f, hR_f⟩ := poly_X_pow_dvd_of_coeff_zero f₀ hf_min
    have hPc_eq : P_c = (toAffinePoly f₀).comp (Polynomial.X - Polynomial.C a) := by
      dsimp [P_c]; conv_lhs => rw [hc_from_f]; exact hcomp_shift f₀ a
    rw [hPc_eq, hR_f, Polynomial.mul_comp, Polynomial.X_pow_comp]
    exact dvd_mul_right _ _
  let γ : F := (a ^ 2 - p_F) / a
  have haγ : a * γ = a ^ 2 - p_F := mul_div_cancel₀ _ ha_ne
  have ha_sub_γ : a - γ = p_F / a := by
    rw [eq_div_iff ha_ne, sub_mul, mul_comm γ a, haγ]; ring
  let q₀ : Fin (d + 1) → F := compHomog c₀ !![1, 0; γ, 1]
  have hXm_dvd_sum : (Polynomial.X : Polynomial F) ^ m ∣
      ∑ k : Fin (d + 1),
        Polynomial.C (q₀ k * (p_F / a) ^ k.1) * Polynomial.X ^ k.1 *
          (Polynomial.X + Polynomial.C a) ^ (d - k.1) := by
    have hRHS : evalHomog Polynomial.C (compHomog c₀ !![a, 1; -p_F, 0])
        ![Polynomial.X + Polynomial.C a, 1] =
        Polynomial.C g₀ * P_c.comp (Polynomial.X + Polynomial.C a) := by
      rw [hc_eig]
      dsimp only [P_c, evalHomog, toAffinePoly]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one, map_mul,
        Finset.mul_sum, Polynomial.sum_comp, mul_assoc,
        ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
    have hRHS_dvd : (Polynomial.X : Polynomial F) ^ m ∣
        Polynomial.C g₀ * P_c.comp (Polynomial.X + Polynomial.C a) := by
      obtain ⟨R_c, hR_c⟩ := hdvd_a
      rw [hR_c, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right, ← mul_assoc,
        mul_comm (Polynomial.C g₀), mul_assoc (Polynomial.X ^ m)]
      exact dvd_mul_right _ _
    have hLHS : evalHomog Polynomial.C (compHomog c₀ !![a, 1; -p_F, 0])
        ![Polynomial.X + Polynomial.C a, 1] =
        ∑ k : Fin (d + 1),
          Polynomial.C (q₀ k * (p_F / a) ^ k.1) * Polynomial.X ^ k.1 *
            (Polynomial.X + Polynomial.C a) ^ (d - k.1) := by
      rw [evalHomog_compHomog]
      have hvec2 : ∀ (v₀ v₁ : Polynomial F) (m₀₀ m₀₁ m₁₀ m₁₁ : F),
          (![v₀, v₁] : Fin 2 → Polynomial F) ᵥ*
            (!![m₀₀, m₀₁; m₁₀, m₁₁] : Matrix (Fin 2) (Fin 2) F).map Polynomial.C =
            ![v₀ * Polynomial.C m₀₀ + v₁ * Polynomial.C m₁₀,
              v₀ * Polynomial.C m₀₁ + v₁ * Polynomial.C m₁₁] := by
        intro v₀ v₁ m₀₀ m₀₁ m₁₀ m₁₁
        funext r; fin_cases r <;>
          simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      have hv_eq : (![Polynomial.X + Polynomial.C a, (1 : Polynomial F)] :
          Fin 2 → Polynomial F) ᵥ*
          (!![a, (1 : F); -p_F, 0] : Matrix (Fin 2) (Fin 2) F).map Polynomial.C =
          (![Polynomial.C (p_F / a) * Polynomial.X,
            Polynomial.X + Polynomial.C a] : Fin 2 → Polynomial F) ᵥ*
          (!![1, (0 : F); γ, 1] : Matrix (Fin 2) (Fin 2) F).map Polynomial.C := by
        rw [hvec2, hvec2]
        congr 1
        · rw [map_neg, map_one, ← ha_sub_γ, map_sub]
          have hCaγ : Polynomial.C a ^ 2 - Polynomial.C p_F = Polynomial.C a * Polynomial.C γ := by
            rw [← Polynomial.C_mul, haγ, map_sub, map_pow]
          linear_combination hCaγ
        · congr 1
          rw [map_one, map_zero]
          ring
      rw [hv_eq, ← evalHomog_compHomog]
      change evalHomog Polynomial.C q₀ _ = _
      unfold evalHomog
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, ← Polynomial.C_pow,
        ← mul_assoc, ← Polynomial.C_mul]
    rw [← hLHS, hRHS]
    exact hRHS_dvd
  have hq_min : ∀ n < m, ∀ hn : n < d + 1, q₀ ⟨n, hn⟩ = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hnm hnd
      obtain ⟨R_sum, hR_sum⟩ := hXm_dvd_sum
      have hcoeff0 : (∑ k : Fin (d + 1),
          Polynomial.C (q₀ k * (p_F / a) ^ k.1) * Polynomial.X ^ k.1 *
            (Polynomial.X + Polynomial.C a) ^ (d - k.1)).coeff n = 0 := by
        rw [hR_sum, Polynomial.coeff_X_pow_mul',
          ite_eq_right_iff.mpr (fun hle ↦ absurd hle (by omega))]
      rw [Polynomial.finsetSum_coeff] at hcoeff0
      rw [Finset.sum_eq_single ⟨n, hnd⟩] at hcoeff0
      · dsimp only at hcoeff0
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
          ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot), Nat.sub_self] at hcoeff0
        have hc0 : ((Polynomial.X + Polynomial.C a) ^ (d - n)).coeff 0 = a ^ (d - n) := by
          rw [Polynomial.coeff_zero_eq_eval_zero]; simp
        rw [hc0] at hcoeff0
        have hpa_ne : (p_F / a) ^ n ≠ 0 := pow_ne_zero n (div_ne_zero hp_ne ha_ne)
        have had_ne : a ^ (d - n) ≠ 0 := pow_ne_zero (d - n) ha_ne
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_right had_ne)).resolve_right hpa_ne
      · intro k _ hk_ne
        have hkne_val : k.1 ≠ n := fun hval ↦ hk_ne (Fin.ext hval)
        rcases lt_or_gt_of_ne hkne_val with hlt | hgt
        · rw [ih k.1 hlt (lt_trans hlt hnm) k.2, zero_mul, map_zero, zero_mul, zero_mul,
            Polynomial.coeff_zero]
        · rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
            ite_eq_right_iff.mpr (fun hle ↦ absurd hle (by omega)), mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hc_from_q : c₀ = compHomog q₀ !![1, 0; -γ, 1] := by
    dsimp [q₀]; rw [compHomog_comp]
    have h1 : (!![1, (0 : F); -γ, 1] : Matrix (Fin 2) (Fin 2) F) * !![1, 0; γ, 1] = 1 := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1, compHomog_one]
  have hdvd_γ : (Polynomial.X - Polynomial.C γ) ^ m ∣ P_c := by
    obtain ⟨R_q, hR_q⟩ := poly_X_pow_dvd_of_coeff_zero q₀ (fun i hi ↦ hq_min i.1 hi i.2)
    have hPc_eq : P_c = (toAffinePoly q₀).comp (Polynomial.X - Polynomial.C γ) := by
      dsimp [P_c]; conv_lhs => rw [hc_from_q]; exact hcomp_shift q₀ γ
    rw [hPc_eq, hR_q, Polynomial.mul_comp, Polynomial.X_pow_comp]
    exact dvd_mul_right _ _
  have hcop : IsCoprime ((Polynomial.X - Polynomial.C a) ^ m)
      ((Polynomial.X - Polynomial.C γ) ^ m) := by
    refine IsCoprime.pow ⟨-Polynomial.C ((a - γ)⁻¹), Polynomial.C ((a - γ)⁻¹), ?_⟩
    have hne : a - γ ≠ 0 := by rw [ha_sub_γ]; exact div_ne_zero hp_ne ha_ne
    have hring : -Polynomial.C ((a - γ)⁻¹) * (Polynomial.X - Polynomial.C a) +
        Polynomial.C ((a - γ)⁻¹) * (Polynomial.X - Polynomial.C γ) =
        Polynomial.C ((a - γ)⁻¹) * (Polynomial.C a - Polynomial.C γ) := by ring
    rw [hring, ← map_sub, ← Polynomial.C_mul, inv_mul_cancel₀ hne, Polynomial.C_1]
  have hprod_dvd : (Polynomial.X - Polynomial.C a) ^ m * (Polynomial.X - Polynomial.C γ) ^ m ∣ P_c :=
    hcop.mul_dvd hdvd_a hdvd_γ
  have hprod_deg : ((Polynomial.X - Polynomial.C a) ^ m *
      (Polynomial.X - Polynomial.C γ) ^ m).natDegree = 2 * m := by
    rw [((Polynomial.monic_X_sub_C a).pow m).natDegree_mul ((Polynomial.monic_X_sub_C γ).pow m),
      Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    omega
  have hle_deg := Polynomial.natDegree_le_of_dvd hprod_dvd hPc_ne
  omega

private lemma inv_colStep_mul {F : Type*} [Field F] (a f₁ : F) (hf₁ : f₁ ≠ 0) :
    (!![0, -f₁⁻¹; 1, a * f₁⁻¹] : Matrix (Fin 2) (Fin 2) F) * !![a, 1; -f₁, 0] = 1 := by
  ext r s; fin_cases r <;> fin_cases s <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact inv_mul_cancel₀ hf₁
  · rw [mul_assoc, inv_mul_cancel₀ hf₁, mul_one, add_neg_cancel]

private lemma weierstrass_roots_subset_primRootSet0 (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (L₂ : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L₂]
    (a₂ : OLRing p L₂) {d : ℕ}
    (c₂ : Fin (d + 1) → (OLRing p L₂)⟦X⟧) (g : (OLRing p L₂)⟦X⟧)
    (hno0 : ∀ (z : ℂ_[p]) (hz : ‖z‖ < 1), ∃ k : Fin (d + 1), evalOLHom hz (c₂ k) ≠ 0)
    (hQ_eq : ∀ k : Fin (d + 1),
      (compHomog (mapHomog (mahlerSubstRingHom (OLRing p L₂) p) c₂) (colStepRing p a₂ 0)) k =
        g * c₂ k)
    {ζ : ℂ_[p]} (hζ : ‖ζ‖ < 1) (hg_ζ : evalOLHom hζ g = 0) :
    ζ ∈ primRootSet p 0 ι := by
  have hp : p.Prime := Fact.out
  by_contra hnot_prim
  have hF1_ne : evalDiscHom hζ (phiStepDisc (K := ℂ_[p]) p 0) ≠ 0 := by
    rw [phiStepDisc_eq_prod_primRootSet p 0 ι, map_prod, Finset.prod_ne_zero_iff]
    intro z hz_mem
    rw [map_sub, evalDiscHom_X, evalDiscHom_C, sub_ne_zero]
    exact fun heq ↦ hnot_prim (heq ▸ hz_mem)
  let hζ' := norm_mahlerPoint_lt_one hp.pos hζ
  obtain ⟨k₁, hk₁_ne⟩ := hno0 ((1 + ζ) ^ p - 1) hζ'
  let P_ζ' : Polynomial ℂ_[p] := (toAffinePoly c₂).map (evalOLHom hζ')
  have hPζ'_ne : P_ζ' ≠ 0 := by
    intro h0
    have hc := congrArg (fun P ↦ P.coeff k₁.1) h0
    rw [Polynomial.coeff_map, coeff_toAffinePoly_fin, Polynomial.coeff_zero] at hc
    exact hk₁_ne hc
  have hex_x : ∃ x : ℂ_[p], Polynomial.eval x P_ζ' ≠ 0 := by
    let S_test : Finset ℂ_[p] :=
      (Finset.range (P_ζ'.natDegree + 2)).image (fun n : ℕ ↦ (n : ℂ_[p]))
    have hcard_test : S_test.card = P_ζ'.natDegree + 2 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hcard_roots : P_ζ'.roots.toFinset.card ≤ P_ζ'.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P_ζ')
    obtain ⟨x, _, hx_not⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (by omega : P_ζ'.roots.toFinset.card < S_test.card)
    refine ⟨x, fun hev ↦ hx_not ?_⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPζ'_ne).mpr hev)
  obtain ⟨x, hx_ne⟩ := hex_x
  let a := olToCpHom p L₂ a₂
  let F₁_ζ := evalDiscHom hζ (phiStepDisc (K := ℂ_[p]) p 0)
  let C₁_inv : Matrix (Fin 2) (Fin 2) ℂ_[p] := !![0, -F₁_ζ⁻¹; 1, a * F₁_ζ⁻¹]
  let u : Fin 2 → ℂ_[p] := ![x, 1] ᵥ* C₁_inv
  have hu_C1 : u ᵥ* (colStepRing p a₂ 0).map (evalOLHom hζ) = ![x, 1] := by
    rw [evalOLHom_colStepRing]
    have hC1 : (colStepGenDisc (K := ℂ_[p]) p a 0).map (evalDiscHom hζ) = !![a, 1; -F₁_ζ, 0] := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [colStepGenDisc, evalDiscHom_C, F₁_ζ]
    rw [hC1]
    dsimp [u]
    rw [Matrix.vecMul_vecMul, inv_colStep_mul a F₁_ζ hF1_ne, Matrix.vecMul_one]
  have hQ_u0 : evalHomog (evalOLHom hζ)
      (compHomog (mapHomog (mahlerSubstRingHom (OLRing p L₂) p) c₂) (colStepRing p a₂ 0)) u = 0 := by
    unfold evalHomog
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hQ_eq k, map_mul, hg_ζ, zero_mul, zero_mul, zero_mul]
  rw [evalHomog_compHomog, hu_C1] at hQ_u0
  have hQ_ev : evalHomog (evalOLHom hζ) (mapHomog (mahlerSubstRingHom (OLRing p L₂) p) c₂)
      ![x, 1] = Polynomial.eval x P_ζ' := by
    have h1 : evalHomog (evalOLHom hζ) (mapHomog (mahlerSubstRingHom (OLRing p L₂) p) c₂) ![x, 1] =
        evalHomog (evalOLHom hζ') c₂ ![x, 1] := by
      unfold evalHomog mapHomog
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [evalOLHom_mahlerSubstRingHom]
    rw [h1, ← eval_toAffinePoly_mul_pow (evalOLHom hζ') c₂ x one_ne_zero]
    simp [P_ζ']
  rw [hQ_ev] at hQ_u0
  exact hx_ne hQ_u0

private lemma poly_toPowerSeries_toOpenDisc {p : ℕ} [Fact p.Prime]
    (L₂ : IntermediateField ℚ_[p] ℂ_[p]) (W_g : Polynomial (OLRing p L₂))
    (hW_Cp_monic : (W_g.map (olToCpHom p L₂)).Monic) :
    olToOpenDiscHom p L₂ W_g.toPowerSeries =
      (((W_g.map (olToCpHom p L₂)).roots).map fun α ↦ discX ℂ_[p] - discC α).prod := by
  have hpoly_to_disc : ∀ P : Polynomial (OLRing p L₂),
      olToOpenDiscHom p L₂ P.toPowerSeries =
        Polynomial.aeval (discX ℂ_[p]) (P.map (olToCpHom p L₂)) := by
    intro P
    induction P using Polynomial.induction_on' with
    | add P₁ P₂ ih₁ ih₂ =>
      rw [Polynomial.coe_add, map_add, Polynomial.map_add, map_add, ih₁, ih₂]
    | monomial n r =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X]
      congr 1
      · apply Subtype.ext; simp [olToOpenDiscHom]
      · congr 1; apply Subtype.ext; simp [olToOpenDiscHom, discX]
  rw [hpoly_to_disc W_g]
  let W_Cp := W_g.map (olToCpHom p L₂)
  change Polynomial.aeval (discX ℂ_[p]) W_Cp = _
  conv_lhs => rw [(IsAlgClosed.splits W_Cp).eq_prod_roots_of_monic hW_Cp_monic]
  have hms : ∀ t : Multiset ℂ_[p],
      Polynomial.aeval (discX ℂ_[p]) (t.map fun α ↦ Polynomial.X - Polynomial.C α).prod =
        (t.map fun α ↦ discX ℂ_[p] - discC α).prod := by
    intro t
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a r ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub,
        Polynomial.aeval_X, Polynomial.aeval_C, ih]
      rfl
  exact hms W_Cp.roots

private lemma weierstrass_roots_count_le_m (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (L₂ : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L₂]
    {d m : ℕ} (hm_lt : m < d + 1)
    (c₂ f : Fin (d + 1) → (OLRing p L₂)⟦X⟧) (g U_g : (OLRing p L₂)⟦X⟧)
    (W_g : Polynomial (OLRing p L₂))
    (hW_Cp_monic : (W_g.map (olToCpHom p L₂)).Monic)
    (hg_weier : g = U_g * W_g.toPowerSeries)
    (hunip : (-phiStepRing (OLRing p L₂) p 0) ^ m *
      mahlerSubstRingHom (OLRing p L₂) p (f ⟨m, hm_lt⟩) = g * c₂ ⟨d - m, by omega⟩)
    (hfm0 : olToCpHom p L₂ (PowerSeries.constantCoeff (f ⟨m, hm_lt⟩)) ≠ 0)
    {ζ : ℂ_[p]} (hζ_mem : ζ ∈ primRootSet p 0 ι) :
    (W_g.map (olToCpHom p L₂)).roots.count ζ ≤ m := by
  have hp : p.Prime := Fact.out
  let _ : IsDomain (OpenUnitDiscSeries ℂ_[p]) :=
    Function.Injective.isDomain (OpenUnitDiscSeries ℂ_[p]).subtype Subtype.val_injective
  let W_Cp := W_g.map (olToCpHom p L₂)
  change W_Cp.roots.count ζ ≤ m
  by_contra hgt
  have hm1 : m + 1 ≤ W_Cp.roots.count ζ := by omega
  obtain ⟨M_rem, hM_rem⟩ :=
    Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp hm1)
  have hg_div : (discX ℂ_[p] - discC ζ) ^ (m + 1) ∣ olToOpenDiscHom p L₂ g := by
    rw [hg_weier, map_mul, poly_toPowerSeries_toOpenDisc L₂ W_g hW_Cp_monic]
    change _ ∣ _ * (W_Cp.roots.map fun α ↦ discX ℂ_[p] - discC α).prod
    rw [hM_rem, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate]
    exact ⟨olToOpenDiscHom p L₂ U_g * (M_rem.map fun α ↦ discX ℂ_[p] - discC α).prod, by ring⟩
  obtain ⟨G_rem, hG_rem⟩ := hg_div
  let R_ζ : OpenUnitDiscSeries ℂ_[p] :=
    ∏ z ∈ (primRootSet p 0 ι).erase ζ, (discX ℂ_[p] - discC z)
  have hF1_split : olToOpenDiscHom p L₂ (phiStepRing (OLRing p L₂) p 0) =
      (discX ℂ_[p] - discC ζ) * R_ζ := by
    have h1 : olToOpenDiscHom p L₂ (phiStepRing (OLRing p L₂) p 0) =
        phiStepDisc (K := ℂ_[p]) p 0 := by
      unfold phiStepRing phiStepDisc
      simp only [map_sum, map_pow, map_add, map_one]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      congr 2; apply Subtype.ext; simp [olToOpenDiscHom, discX]
    rw [h1, phiStepDisc_eq_prod_primRootSet p 0 ι, ← Finset.mul_prod_erase _ _ hζ_mem]
  have hunip_disc := congrArg (olToOpenDiscHom p L₂) hunip
  rw [map_mul, map_pow, map_neg, hF1_split, olToOpenDiscHom_mahlerSubstRingHom,
    map_mul, hG_rem] at hunip_disc
  have hlhs_rw : (-((discX ℂ_[p] - discC ζ) * R_ζ)) ^ m *
      mahlerSubstDisc ℂ_[p] p (olToOpenDiscHom p L₂ (f ⟨m, hm_lt⟩)) =
      (discX ℂ_[p] - discC ζ) ^ m *
        ((-R_ζ) ^ m * mahlerSubstDisc ℂ_[p] p (olToOpenDiscHom p L₂ (f ⟨m, hm_lt⟩))) := by
    have : -((discX ℂ_[p] - discC ζ) * R_ζ) = (discX ℂ_[p] - discC ζ) * (-R_ζ) := by ring
    rw [this, mul_pow, mul_assoc]
  have hrhs_rw : (discX ℂ_[p] - discC ζ) ^ (m + 1) * G_rem *
      olToOpenDiscHom p L₂ (c₂ ⟨d - m, by omega⟩) =
      (discX ℂ_[p] - discC ζ) ^ m *
        ((discX ℂ_[p] - discC ζ) * G_rem * olToOpenDiscHom p L₂ (c₂ ⟨d - m, by omega⟩)) := by
    rw [pow_succ]; ring
  rw [hlhs_rw, hrhs_rw] at hunip_disc
  have hlin_ne : (discX ℂ_[p] - discC ζ) ^ m ≠ 0 := by
    refine pow_ne_zero m fun h0 ↦ ?_
    have hc1 := congrArg (fun s : OpenUnitDiscSeries ℂ_[p] ↦ PowerSeries.coeff 1 s.1) h0
    simp [discX, discC] at hc1
  have hcancel := mul_left_cancel₀ hlin_ne hunip_disc
  let hζ := mem_primRootSet_norm_lt_one ι hζ_mem
  have hev := congrArg (evalDiscHom hζ) hcancel
  simp only [map_mul, map_pow, map_neg, map_sub, evalDiscHom_X, evalDiscHom_C,
    sub_self, zero_mul, evalDiscHom_mahlerSubstDisc hp.pos _ hζ] at hev
  have hR_ne : (-evalDiscHom hζ R_ζ) ^ m ≠ 0 := by
    refine pow_ne_zero m (neg_ne_zero.mpr ?_)
    dsimp [R_ζ]
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun z hz_er ↦ ?_
    rw [map_sub, evalDiscHom_X, evalDiscHom_C, sub_ne_zero]
    exact (Finset.mem_erase.mp hz_er).1.symm
  have hpt0 : (1 + ζ) ^ p - 1 = 0 :=
    sub_eq_zero.mpr (by simpa only [zero_add, pow_one] using
      (mem_primRootSet_isPrimitiveRoot ι hζ_mem).pow_eq_one)
  have hz0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
  have hfm_ev : evalDiscHom (norm_mahlerPoint_lt_one hp.pos hζ)
      (olToOpenDiscHom p L₂ (f ⟨m, hm_lt⟩)) =
      olToCpHom p L₂ (PowerSeries.constantCoeff (f ⟨m, hm_lt⟩)) := by
    change evalOLHom (norm_mahlerPoint_lt_one hp.pos hζ) (f ⟨m, hm_lt⟩) = _
    rw [evalOLHom_congr_pt hpt0 _ hz0]
    unfold evalOLHom
    rw [RingHom.comp_apply, evalDiscHom_zero_eq_coeff_zero]
    change PowerSeries.coeff 0 (PowerSeries.map (olToCpHom p L₂) (f ⟨m, hm_lt⟩)) = _
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]
  rw [hfm_ev] at hev
  exact mul_ne_zero hR_ne hfm0 hev

private lemma weierstrass_root_mult_contradiction (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (L₂ : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L₂]
    (a₂ : OLRing p L₂) {d m : ℕ} (hd : 1 ≤ d) (hm_lt : m < d + 1) (h3m : 3 * m ≤ d)
    (c₂ f : Fin (d + 1) → (OLRing p L₂)⟦X⟧) (g : (OLRing p L₂)⟦X⟧)
    (hg_unit : ∃ n, ‖((PowerSeries.coeff n g : OLRing p L₂) : L₂)‖ = 1)
    (hno0 : ∀ (z : ℂ_[p]) (hz : ‖z‖ < 1), ∃ k : Fin (d + 1), evalOLHom hz (c₂ k) ≠ 0)
    (hQ_eq : ∀ k : Fin (d + 1),
      (compHomog (mapHomog (mahlerSubstRingHom (OLRing p L₂) p) c₂) (colStepRing p a₂ 0)) k =
        g * c₂ k)
    (hunip : (-phiStepRing (OLRing p L₂) p 0) ^ m *
      mahlerSubstRingHom (OLRing p L₂) p (f ⟨m, hm_lt⟩) = g * c₂ ⟨d - m, by omega⟩)
    (hfm0 : olToCpHom p L₂ (PowerSeries.constantCoeff (f ⟨m, hm_lt⟩)) ≠ 0)
    (hg0_sq : ‖olToCpHom p L₂ (PowerSeries.constantCoeff g)‖ ^ 2 = ((p : ℝ)⁻¹) ^ d) :
    False := by
  have hp : p.Prime := Fact.out
  obtain ⟨U_g, W_g, hU_g, hW_monic, hW_deg, hW_lt, hg_weier⟩ :=
    olPowerSeries_weierstrass_prep p L₂ g hg_unit
  have hW_info := weierstrass_poly_roots_and_eval hU_g hW_monic hW_deg hW_lt hg_weier
  let W_Cp : Polynomial ℂ_[p] := W_g.map (olToCpHom p L₂)
  have hW_Cp_monic : W_Cp.Monic := hW_info.1
  have hroots_in_prim0 : ∀ ζ ∈ W_Cp.roots, ζ ∈ primRootSet p 0 ι := by
    intro ζ hζ_root
    have heval0 : Polynomial.eval ζ W_Cp = 0 :=
      (Polynomial.mem_roots hW_Cp_monic.ne_zero).mp hζ_root
    have hζ : ‖ζ‖ < 1 := hW_info.2.2.1 ζ heval0
    have hg_ζ : evalOLHom hζ g = 0 := (hW_info.2.2.2.1 ζ hζ).mpr heval0
    exact weierstrass_roots_subset_primRootSet0 p ι L₂ a₂ c₂ g hno0 hQ_eq hζ hg_ζ
  have hroots_le_m : W_Cp.roots ≤ m • (primRootSet p 0 ι).val := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ primRootSet p 0 ι
    · rw [Multiset.count_nsmul,
        Multiset.count_eq_one_of_mem (primRootSet p 0 ι).nodup (Finset.mem_def.mp hx), mul_one]
      exact weierstrass_roots_count_le_m p ι L₂ hm_lt c₂ f g U_g W_g hW_Cp_monic hg_weier
        hunip hfm0 hx
    · have hc0 : Multiset.count x W_Cp.roots = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦ hx (hroots_in_prim0 x hmem)
      rw [hc0]
      exact Nat.zero_le _
  obtain ⟨D_rem, hD_rem⟩ := Multiset.le_iff_exists_add.mp hroots_le_m
  have hz0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
  have hg0_norm_eq : ‖olToCpHom p L₂ (PowerSeries.constantCoeff g)‖ =
      (W_Cp.roots.map fun α : ℂ_[p] ↦ ‖α‖).prod := hW_info.2.2.2.2
  have hprim_prod : (∏ α ∈ primRootSet p 0 ι, ‖α‖) = (p : ℝ)⁻¹ := by
    have h1 := congrArg (fun s ↦ ‖evalDiscHom hz0 s‖) (phiStepDisc_eq_prod_primRootSet p 0 ι)
    have hlhs : ‖evalDiscHom hz0 (phiStepDisc (K := ℂ_[p]) p 0)‖ = (p : ℝ)⁻¹ := by
      have hp0 : evalDiscHom hz0 (phiStepDisc (K := ℂ_[p]) p 0) = (p : ℂ_[p]) := by
        unfold phiStepDisc
        simp [evalDiscHom_X]
      rw [hp0, norm_p_padicComplex p]
    have hrhs : ‖evalDiscHom hz0 (∏ z ∈ primRootSet p 0 ι, (discX ℂ_[p] - discC z))‖ =
        ∏ α ∈ primRootSet p 0 ι, ‖α‖ := by
      rw [map_prod, norm_prod]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      rw [map_sub, evalDiscHom_X, evalDiscHom_C, zero_sub, norm_neg]
    exact hrhs.symm.trans (h1.symm.trans hlhs)
  have hD_le1 : (D_rem.map fun α : ℂ_[p] ↦ ‖α‖).prod ≤ 1 := by
    have hD_mem_le : ∀ α ∈ D_rem, ‖α‖ ≤ 1 := by
      intro α hαD
      have hα_in : α ∈ m • (primRootSet p 0 ι).val := by
        rw [hD_rem]; exact Multiset.mem_add.mpr (Or.inr hαD)
      have hα_prim : α ∈ primRootSet p 0 ι :=
        Finset.mem_def.mpr ((Multiset.mem_nsmul.mp hα_in).2)
      exact (mem_primRootSet_norm_lt_one ι hα_prim).le
    have hms_le : ∀ (t : Multiset ℂ_[p]), (∀ α ∈ t, ‖α‖ ≤ 1) →
        0 ≤ (t.map fun α : ℂ_[p] ↦ ‖α‖).prod ∧ (t.map fun α : ℂ_[p] ↦ ‖α‖).prod ≤ 1 := by
      intro t
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a r ih =>
        intro htr
        have ha1 : ‖a‖ ≤ 1 := htr a (Multiset.mem_cons_self a r)
        have hih := ih (fun x hx ↦ htr x (Multiset.mem_cons_of_mem hx))
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact ⟨mul_nonneg (norm_nonneg a) hih.1,
          (mul_le_mul ha1 hih.2 hih.1 zero_le_one).trans (by norm_num)⟩
    exact (hms_le D_rem hD_mem_le).2
  have htot_prod : ((m • (primRootSet p 0 ι).val).map fun α : ℂ_[p] ↦ ‖α‖).prod =
      ((p : ℝ)⁻¹) ^ m := by
    rw [Multiset.map_nsmul, Multiset.prod_nsmul, ← hprim_prod]
    rfl
  have hg0_ge : ((p : ℝ)⁻¹) ^ m ≤ ‖olToCpHom p L₂ (PowerSeries.constantCoeff g)‖ := by
    have hnn : 0 ≤ (W_Cp.roots.map fun α : ℂ_[p] ↦ ‖α‖).prod := by
      rw [← hg0_norm_eq]; exact norm_nonneg _
    rw [← htot_prod, hD_rem, Multiset.map_add, Multiset.prod_add, hg0_norm_eq]
    calc (W_Cp.roots.map fun α : ℂ_[p] ↦ ‖α‖).prod * (D_rem.map fun α : ℂ_[p] ↦ ‖α‖).prod
        ≤ (W_Cp.roots.map fun α : ℂ_[p] ↦ ‖α‖).prod * 1 :=
          mul_le_mul_of_nonneg_left hD_le1 hnn
      _ = (W_Cp.roots.map fun α : ℂ_[p] ↦ ‖α‖).prod := mul_one _
  have hp_inv_pos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hp.pos)
  have hp_inv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.one_lt)
  have hpow_le : ((p : ℝ)⁻¹) ^ (2 * m) ≤ ((p : ℝ)⁻¹) ^ d := by
    rw [← hg0_sq, mul_comm 2 m, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hp_inv_pos.le m) hg0_ge 2
  have hd_le_2m : d ≤ 2 * m :=
    (pow_le_pow_iff_right_of_lt_one₀ hp_inv_pos hp_inv_lt1).mp hpow_le
  omega

private lemma finite_layers_of_nonzero_series (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (L' : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L']
    {D : (OLRing p L')⟦X⟧} (hD_ne : D ≠ 0) :
    { m : ℕ | ∃ z ∈ primRootSet p m ι, ∃ hz : ‖z‖ < 1, evalOLHom hz D = 0 }.Finite := by
  let Z_D := { z : ℂ_[p] | ∃ hz : ‖z‖ < 1, evalOLHom hz D = 0 }
  have hZD_fin : Z_D.Finite := finite_openDisc_zeros_of_ne_zero p L' hD_ne
  refine (hZD_fin.biUnion (t := fun z ↦ { m : ℕ | z ∈ primRootSet p m ι }) fun z _ ↦ ?_).subset ?_
  · refine Set.Subsingleton.finite fun m₁ hm₁ m₂ hm₂ ↦ ?_
    by_contra hne
    exact Finset.disjoint_left.mp (primRootSet_disjoint ι hne) hm₁ hm₂
  · rintro m ⟨z, hz_m, hz_Z⟩
    exact Set.mem_biUnion hz_Z hz_m

private lemma clear_homog_factorization_in_domain {R : Type*} [CommRing R] [IsDomain R]
    {d d₁ d₂ : ℕ} (hsum : d₁ + d₂ = d)
    {c' : Fin (d + 1) → R} (hc'_ne : c' ≠ 0)
    (A_K : Fin (d₁ + 1) → FractionRing R) (B_K : Fin (d₂ + 1) → FractionRing R)
    (hfac_K : mapHomog (algebraMap R (FractionRing R)) c' =
      fun k ↦ mulHomog A_K B_K ⟨k.1, by omega⟩) :
    ∃ (D : R) (A_R : Fin (d₁ + 1) → R) (B_R : Fin (d₂ + 1) → R),
      D ≠ 0 ∧ A_R ≠ 0 ∧ B_R ≠ 0 ∧
      ∀ k : Fin (d + 1), D * c' k = mulHomog A_R B_R ⟨k.1, by omega⟩ := by
  let K := FractionRing R
  have hsurjA : ∀ i : Fin (d₁ + 1), ∃ (num : R) (den : nonZeroDivisors R),
      algebraMap R K den * A_K i = algebraMap R K num := fun i ↦ by
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) (A_K i)
    exact ⟨num, den, by simpa [mul_comm] using h⟩
  have hsurjB : ∀ j : Fin (d₂ + 1), ∃ (num : R) (den : nonZeroDivisors R),
      algebraMap R K den * B_K j = algebraMap R K num := fun j ↦ by
    obtain ⟨⟨num, den⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) (B_K j)
    exact ⟨num, den, by simpa [mul_comm] using h⟩
  let D_A : R := ∏ i : Fin (d₁ + 1), ((hsurjA i).choose_spec.choose : R)
  let D_B : R := ∏ j : Fin (d₂ + 1), ((hsurjB j).choose_spec.choose : R)
  have hDA_ne : D_A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦
    mem_nonZeroDivisors_iff_ne_zero.mp ((hsurjA i).choose_spec.choose).2
  have hDB_ne : D_B ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    mem_nonZeroDivisors_iff_ne_zero.mp ((hsurjB j).choose_spec.choose).2
  let A_R : Fin (d₁ + 1) → R := fun i ↦
    (hsurjA i).choose * ∏ i' ∈ Finset.univ.erase i, ((hsurjA i').choose_spec.choose : R)
  let B_R : Fin (d₂ + 1) → R := fun j ↦
    (hsurjB j).choose * ∏ j' ∈ Finset.univ.erase j, ((hsurjB j').choose_spec.choose : R)
  have hA_eq : ∀ i : Fin (d₁ + 1),
      algebraMap R K (A_R i) = algebraMap R K D_A * A_K i := by
    intro i; dsimp [A_R, D_A]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), map_mul, map_mul,
      mul_right_comm, (hsurjA i).choose_spec.choose_spec]
  have hB_eq : ∀ j : Fin (d₂ + 1),
      algebraMap R K (B_R j) = algebraMap R K D_B * B_K j := by
    intro j; dsimp [B_R, D_B]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), map_mul, map_mul,
      mul_right_comm, (hsurjB j).choose_spec.choose_spec]
  have hmul_R : ∀ k : Fin (d + 1),
      (D_A * D_B) * c' k = mulHomog A_R B_R ⟨k.1, by omega⟩ := by
    intro k
    apply IsFractionRing.injective R K
    have h1 := congrFun hfac_K k
    change algebraMap R K (c' k) = mulHomog A_K B_K ⟨k.1, by omega⟩ at h1
    have hpoly : (toAffinePoly (mulHomog A_R B_R)).map (algebraMap R K) =
        Polynomial.C (algebraMap R K (D_A * D_B)) * toAffinePoly (mulHomog A_K B_K) := by
      rw [toAffinePoly_mulHomog, toAffinePoly_mulHomog, Polynomial.map_mul, map_mul,
        Polynomial.C_mul]
      have hPA : (toAffinePoly A_R).map (algebraMap R K) =
          Polynomial.C (algebraMap R K D_A) * toAffinePoly A_K := by
        unfold toAffinePoly
        rw [Polynomial.map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          hA_eq i, Polynomial.C_mul, mul_assoc]
      have hPB : (toAffinePoly B_R).map (algebraMap R K) =
          Polynomial.C (algebraMap R K D_B) * toAffinePoly B_K := by
        unfold toAffinePoly
        rw [Polynomial.map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          hB_eq j, Polynomial.C_mul, mul_assoc]
      rw [hPA, hPB]; ring
    have hc := congrArg (fun P ↦ P.coeff k.1) hpoly
    rw [Polynomial.coeff_map, coeff_toAffinePoly_fin (mulHomog A_R B_R) ⟨k.1, by omega⟩,
      Polynomial.coeff_C_mul,
      coeff_toAffinePoly_fin (mulHomog A_K B_K) ⟨k.1, by omega⟩] at hc
    rw [map_mul, h1, hc]
  have hDAB_ne : D_A * D_B ≠ 0 := mul_ne_zero hDA_ne hDB_ne
  refine ⟨D_A * D_B, A_R, B_R, hDAB_ne, ?_, ?_, hmul_R⟩
  · intro h0; apply hc'_ne; ext k
    have hck := hmul_R k
    have hmul0 : mulHomog (0 : Fin (d₁ + 1) → R) B_R ⟨k.1, by omega⟩ = 0 := by
      rw [← coeff_toAffinePoly_fin (mulHomog (0 : Fin (d₁ + 1) → R) B_R), toAffinePoly_mulHomog]
      have : toAffinePoly (0 : Fin (d₁ + 1) → R) = 0 := by simp [toAffinePoly]
      rw [this, zero_mul, Polynomial.coeff_zero]
    rw [h0, hmul0] at hck
    exact (mul_eq_zero.mp hck).resolve_left hDAB_ne
  · intro h0; apply hc'_ne; ext k
    have hck := hmul_R k
    have hmul0 : mulHomog A_R (0 : Fin (d₂ + 1) → R) ⟨k.1, by omega⟩ = 0 := by
      rw [← coeff_toAffinePoly_fin (mulHomog A_R (0 : Fin (d₂ + 1) → R)), toAffinePoly_mulHomog]
      have : toAffinePoly (0 : Fin (d₂ + 1) → R) = 0 := by simp [toAffinePoly]
      rw [this, mul_zero, Polynomial.coeff_zero]
    rw [h0, hmul0] at hck
    exact (mul_eq_zero.mp hck).resolve_left hDAB_ne

private lemma infinite_mahler_simultaneous_zeros (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (L₁ : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L₁]
    (a_OL : OLRing p L₁) {d : ℕ}
    (c₁ : Fin (d + 1) → (OLRing p L₁)⟦X⟧)
    (hinf_adj : Set.Infinite { n : ℕ | 1 ≤ n ∧ AllGood p ι a_OL c₁ n ∧ AllGood p ι a_OL c₁ (n + 1) }) :
    let Q₁ : Fin (d + 1) → (OLRing p L₁)⟦X⟧ :=
      compHomog (mapHomog (mahlerSubstRingHom (OLRing p L₁) p) c₁) (colStepRing p a_OL 0)
    Set.Infinite { z : ℂ_[p] | ∃ (hz : ‖z‖ < 1) (u : Fin 2 → ℂ_[p]),
      u ≠ 0 ∧ evalHomog (evalOLHom hz) c₁ u = 0 ∧ evalHomog (evalOLHom hz) Q₁ u = 0 } := by
  have hp : p.Prime := Fact.out
  let a := olToCpHom p L₁ a_OL
  let Q₁ : Fin (d + 1) → (OLRing p L₁)⟦X⟧ :=
    compHomog (mapHomog (mahlerSubstRingHom (OLRing p L₁) p) c₁) (colStepRing p a_OL 0)
  have _ : Infinite ↥{ n : ℕ | 1 ≤ n ∧ AllGood p ι a_OL c₁ n ∧ AllGood p ι a_OL c₁ (n + 1) } :=
    hinf_adj.to_subtype
  have hnonempty : ∀ n : ℕ, (primRootSet p n ι).Nonempty := fun n ↦ by
    rw [← Finset.card_pos, card_primRootSet]
    exact Nat.mul_pos (pow_pos hp.pos n) (Nat.sub_pos_of_lt hp.one_lt)
  let f_zn : ↥{ n : ℕ | 1 ≤ n ∧ AllGood p ι a_OL c₁ n ∧ AllGood p ι a_OL c₁ (n + 1) } →
      ℂ_[p] := fun n_sub ↦ (hnonempty n_sub.1).choose
  have hfzn_inj : Function.Injective f_zn := by
    intro n₁ n₂ heq
    have h₁ : f_zn n₁ ∈ primRootSet p n₁.1 ι := (hnonempty n₁.1).choose_spec
    have h₂ : f_zn n₂ ∈ primRootSet p n₂.1 ι := (hnonempty n₂.1).choose_spec
    rw [heq] at h₁
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (primRootSet_disjoint ι hne) h₁ h₂
  refine (Set.infinite_range_of_injective hfzn_inj).mono ?_
  rintro _ ⟨n_sub, rfl⟩
  let n := n_sub.1
  have hn1 : 1 ≤ n := n_sub.2.1
  have hgood_n : AllGood p ι a_OL c₁ n := n_sub.2.2.1
  have hgood_n1 : AllGood p ι a_OL c₁ (n + 1) := n_sub.2.2.2
  let zn := f_zn n_sub
  have hzn_mem : zn ∈ primRootSet p n ι := (hnonempty n).choose_spec
  let hzn := mem_primRootSet_norm_lt_one ι hzn_mem
  let u := wCan p a n hzn
  have hu_spec := wCan_spec ι a hzn_mem
  refine ⟨hzn, u, hu_spec.1, hgood_n1 zn hzn_mem, ?_⟩
  rw [evalHomog_compHomog, evalOLHom_colStepRing]
  let zn' := (1 + zn) ^ p - 1
  have hzn'_mem : zn' ∈ primRootSet p (n - 1) ι := mahlerPoint_mem_primRootSet ι hn1 hzn_mem
  let hzn' := norm_mahlerPoint_lt_one hp.pos hzn
  have hev_m : evalHomog (evalOLHom hzn)
      (mapHomog (mahlerSubstRingHom (OLRing p L₁) p) c₁)
      (u ᵥ* (colStepGenDisc (K := ℂ_[p]) p a 0).map (evalDiscHom hzn)) =
      evalHomog (evalOLHom hzn') c₁
        (u ᵥ* (colStepGenDisc (K := ℂ_[p]) p a 0).map (evalDiscHom hzn)) := by
    unfold evalHomog mapHomog
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [evalOLHom_mahlerSubstRingHom]
  rw [hev_m]
  have hrec := colHnGenDisc_mahler_recursion hp.pos a n hzn
  have hker' : (u ᵥ* (colStepGenDisc (K := ℂ_[p]) p a 0).map (evalDiscHom hzn)) ᵥ*
      (colHnGenDisc (K := ℂ_[p]) p a n).map (evalDiscHom hzn') = 0 := by
    rw [Matrix.vecMul_vecMul, ← hrec]
    exact hu_spec.2.1
  have hn_eq : (n - 1) + 1 = n := by omega
  have hker'' : (u ᵥ* (colStepGenDisc (K := ℂ_[p]) p a 0).map (evalDiscHom hzn)) ᵥ*
      (colHnGenDisc (K := ℂ_[p]) p a ((n - 1) + 1)).map
        (evalDiscHom (mem_primRootSet_norm_lt_one ι hzn'_mem)) = 0 := by
    simpa only [hn_eq] using hker'
  obtain ⟨t, ht⟩ := (wCan_spec ι a hzn'_mem).2.2 _ hker''
  have hev_congr : evalHomog (evalOLHom hzn') c₁
      (u ᵥ* (colStepGenDisc (K := ℂ_[p]) p a 0).map (evalDiscHom hzn)) =
      evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hzn'_mem)) c₁
        (u ᵥ* (colStepGenDisc (K := ℂ_[p]) p a 0).map (evalDiscHom hzn)) := rfl
  rw [hev_congr, ht, evalHomog_smul_vec, hgood_n zn' hzn'_mem, mul_zero]

private lemma derive_contradiction_from_mahler_multiplier (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    (L₂ : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L₂]
    (a₂ : OLRing p L₂) (ha_ne : olToCpHom p L₂ a₂ ≠ 0)
    (ha_slope : ‖olToCpHom p L₂ a₂‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)))
    {d : ℕ} (hd : 1 ≤ d)
    (c₂ : Fin (d + 1) → (OLRing p L₂)⟦X⟧) (g : (OLRing p L₂)⟦X⟧)
    (hunit₂ : ∃ (k₀ : Fin (d + 1)) (n₀ : ℕ),
      ‖((PowerSeries.coeff n₀ (c₂ k₀) : OLRing p L₂) : L₂)‖ = 1)
    (hno0₂ : ∀ (z : ℂ_[p]) (hz : ‖z‖ < 1), ∃ k : Fin (d + 1), evalOLHom hz (c₂ k) ≠ 0)
    (hQ₂_eq : ∀ k : Fin (d + 1),
      (compHomog (mapHomog (mahlerSubstRingHom (OLRing p L₂) p) c₂) (colStepRing p a₂ 0)) k =
        g * c₂ k) :
    False := by
  let a := olToCpHom p L₂ a₂
  let U_pos : Matrix (Fin 2) (Fin 2) ((OLRing p L₂)⟦X⟧) := !![1, 0; PowerSeries.C a₂, 1]
  let U_neg : Matrix (Fin 2) (Fin 2) ((OLRing p L₂)⟦X⟧) := !![1, 0; -PowerSeries.C a₂, 1]
  let f : Fin (d + 1) → (OLRing p L₂)⟦X⟧ := compHomog c₂ U_pos
  have hunip_all : ∀ i : Fin (d + 1),
      (-phiStepRing (OLRing p L₂) p 0) ^ i.1 *
        mahlerSubstRingHom (OLRing p L₂) p (f i) = g * c₂ ⟨d - i.1, by omega⟩ := fun i ↦
    (unipotent_shift_mahler_coeff p a₂ c₂ i).symm.trans (hQ₂_eq ⟨d - i.1, by omega⟩)
  have hc₂_from_f : c₂ = compHomog f U_neg := by
    dsimp [f]; rw [compHomog_comp]
    have h1 : U_neg * U_pos = 1 := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [U_pos, U_neg, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h1, compHomog_one]
  obtain ⟨k₀_u, n₀_u, hn₀_u⟩ := hunit₂
  rw [hc₂_from_f] at hn₀_u
  obtain ⟨i₁, n₁, hn₁_u⟩ := exists_unitCoeff_of_compHomog hn₀_u
  obtain ⟨n_lhs, hn_lhs⟩ := exists_unitCoeff_mul
    (exists_unitCoeff_pow (exists_unitCoeff_phiStepRing_neg L₂) i₁.1)
    (exists_unitCoeff_mahlerSubstOL ⟨n₁, hn₁_u⟩)
  rw [hunip_all i₁] at hn_lhs
  have hg_unit : ∃ n, ‖((PowerSeries.coeff n g : OLRing p L₂) : L₂)‖ = 1 := by
    let ιL : OLRing p L₂ →+* L₂ := (OLRing p L₂).subtype
    by_contra hall
    simp only [not_exists] at hall
    have hlt_g : ∀ n, ‖((PowerSeries.coeff n g : OLRing p L₂) : L₂)‖ < 1 := fun n ↦
      lt_of_le_of_ne (PowerSeries.coeff n g).2 (hall n)
    change ‖ιL (PowerSeries.coeff n_lhs (g * c₂ ⟨d - i₁.1, by omega⟩))‖ = 1 at hn_lhs
    rw [PowerSeries.coeff_mul, map_sum] at hn_lhs
    simp_rw [map_mul] at hn_lhs
    let S := Finset.antidiagonal n_lhs
    have hsum_lt : ∀ (T : Finset (ℕ × ℕ)),
        ‖∑ x ∈ T, ιL (PowerSeries.coeff x.1 g) *
          ιL (PowerSeries.coeff x.2 (c₂ ⟨d - i₁.1, by omega⟩))‖ < 1 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert x s hxs ihs =>
        rw [Finset.sum_insert hxs]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ihs)
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left
          (PowerSeries.coeff x.2 (c₂ ⟨d - i₁.1, by omega⟩)).2 (norm_nonneg _)).trans_lt
          (by simpa [ιL] using hlt_g x.1)
    have hlt := hsum_lt S
    rw [hn_lhs] at hlt
    exact lt_irrefl 1 hlt
  let ψ₂ : (OLRing p L₂)⟦X⟧ →+* ℂ_[p] := (olToCpHom p L₂).comp PowerSeries.constantCoeff
  let c₀ : Fin (d + 1) → ℂ_[p] := mapHomog ψ₂ c₂
  let f₀ : Fin (d + 1) → ℂ_[p] := mapHomog ψ₂ f
  let g₀ : ℂ_[p] := ψ₂ g
  have hc₀_ne : c₀ ≠ 0 := by
    obtain ⟨k, hk⟩ := hno0₂ 0 (by simp)
    intro h0; apply hk
    unfold evalOLHom
    rw [RingHom.comp_apply, evalDiscHom_zero_eq_coeff_zero]
    change PowerSeries.coeff 0 (PowerSeries.map (olToCpHom p L₂) (c₂ k)) = 0
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]
    exact congrFun h0 k
  have hc_eig : compHomog c₀ !![a, 1; -(p : ℂ_[p]), 0] = fun k ↦ g₀ * c₀ k := by
    ext k
    have h1 := congrArg ψ₂ (hQ₂_eq k)
    rw [map_mul] at h1
    change (mapHomog ψ₂ (compHomog (mapHomog (mahlerSubstRingHom (OLRing p L₂) p) c₂)
      (colStepRing p a₂ 0))) k = g₀ * c₀ k at h1
    rw [mapHomog_compHomog] at h1
    have hm1 : mapHomog ψ₂ (mapHomog (mahlerSubstRingHom (OLRing p L₂) p) c₂) = c₀ := by
      ext j
      change olToCpHom p L₂ (PowerSeries.constantCoeff
        (mahlerSubstRingHom (OLRing p L₂) p (c₂ j))) = c₀ j
      rw [constantCoeff_mahlerSubstRingHom]; rfl
    have hm2 : (colStepRing p a₂ 0).map ψ₂ = !![a, 1; -(p : ℂ_[p]), 0] := by
      ext r s; fin_cases r <;> fin_cases s <;>
        simp [colStepRing, constantCoeff_phiStepRing, ψ₂, a]
    rw [hm1, hm2] at h1
    exact h1
  obtain ⟨hg₀_sq, hg₀_ne⟩ := constant_term_norm_sq_eq p ha_slope hc₀_ne hc_eig
  have hf_def : f₀ = compHomog c₀ !![1, 0; a, 1] := by
    change mapHomog ψ₂ (compHomog c₂ U_pos) = _
    rw [mapHomog_compHomog]
    have hU0 : U_pos.map ψ₂ = !![1, 0; a, 1] := by
      ext r s; fin_cases r <;> fin_cases s <;> simp [U_pos, ψ₂, a]
    rw [hU0]
  have hunip0 : ∀ i : Fin (d + 1),
      (-(p : ℂ_[p])) ^ i.1 * f₀ i = g₀ * c₀ ⟨d - i.1, by omega⟩ := by
    intro i
    have h1 := congrArg ψ₂ (hunip_all i)
    simp only [map_mul, map_pow, map_neg] at h1
    have hF0 : ψ₂ (phiStepRing (OLRing p L₂) p 0) = (p : ℂ_[p]) := by
      change olToCpHom p L₂ (PowerSeries.constantCoeff (phiStepRing (OLRing p L₂) p 0)) = _
      rw [constantCoeff_phiStepRing, map_natCast]
    have hf_ev : ψ₂ (mahlerSubstRingHom (OLRing p L₂) p (f i)) = f₀ i := by
      change olToCpHom p L₂ (PowerSeries.constantCoeff
        (mahlerSubstRingHom (OLRing p L₂) p (f i))) = f₀ i
      rw [constantCoeff_mahlerSubstRingHom]; rfl
    rw [hF0, hf_ev] at h1
    exact h1
  have hf₀_ex : ∃ m : ℕ, ∃ hm_lt : m < d + 1, f₀ ⟨m, hm_lt⟩ ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_ne_iff] at hall
    have hf0 : f₀ = 0 := by ext ⟨n, hn⟩; exact hall n hn
    have hc_f0 : compHomog f₀ !![1, 0; -a, 1] = c₀ := by
      rw [hf_def, compHomog_comp]
      have h1 : (!![1, (0 : ℂ_[p]); -a, 1] : Matrix (Fin 2) (Fin 2) ℂ_[p]) * !![1, 0; a, 1] = 1 := by
        ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h1, compHomog_one]
    have hcomp0 : compHomog (0 : Fin (d + 1) → ℂ_[p]) !![1, 0; -a, 1] = 0 := by
      ext k; simp [compHomog, compHomogPoly]
    rw [hf0, hcomp0] at hc_f0
    exact hc₀_ne hc_f0.symm
  let m_ord := Nat.find hf₀_ex
  have hm_lt : m_ord < d + 1 := (Nat.find_spec hf₀_ex).choose
  have hfm_ne : f₀ ⟨m_ord, hm_lt⟩ ≠ 0 := (Nat.find_spec hf₀_ex).choose_spec
  have hf_min : ∀ i : Fin (d + 1), i.1 < m_ord → f₀ i = 0 := by
    intro i hi; by_contra hne; exact Nat.find_min hf₀_ex hi ⟨i.2, hne⟩
  have h3m := abstract_orbit_multiplicity_three_mul_le ha_ne
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hm_lt hg₀_ne hf_def hc_eig
    hunip0 hf_min hfm_ne
  exact weierstrass_root_mult_contradiction p ι L₂ a₂ hd hm_lt h3m c₂ f g hg_unit hno0₂
    hQ₂_eq (hunip_all ⟨m_ord, hm_lt⟩) hfm_ne hg₀_sq

private lemma ol_rigidity_irreducible_step (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
    {d : ℕ} (hd : 1 ≤ d)
    (ih : ∀ m < d, 1 ≤ m →
      ∀ (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
        {a : ℂ_[p]} (_ : a ∈ L) (_ : a ≠ 0)
        (_ : ‖a‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)))
        (c : Fin (m + 1) → (OLRing p L)⟦X⟧), c ≠ 0 →
        ¬ Set.Infinite { m_1 : ℕ |
          ∃ (z : ℂ_[p]) (hz_mem : z ∈ primRootSet p m_1 ι),
            evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem)) c
              (wCan p a m_1 (mem_primRootSet_norm_lt_one ι hz_mem)) = 0 })
    (L₁ L' : IntermediateField ℚ_[p] ℂ_[p])
    [FiniteDimensional ℚ_[p] L₁] [FiniteDimensional ℚ_[p] L']
    (hle : L₁ ≤ L') {a : ℂ_[p]} (haL₁ : a ∈ L₁) (ha_ne : a ≠ 0)
    (ha_slope : ‖a‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)))
    (c₁ : Fin (d + 1) → (OLRing p L₁)⟦X⟧)
    (hunit₁ : ∃ (k₀ : Fin (d + 1)) (n₀ : ℕ),
      ‖((PowerSeries.coeff n₀ (c₁ k₀) : OLRing p L₁) : L₁)‖ = 1)
    (hinf₁ : Set.Infinite { m : ℕ |
      ∃ (z : ℂ_[p]) (hz_mem : z ∈ primRootSet p m ι),
        evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem)) c₁
          (wCan p a m (mem_primRootSet_norm_lt_one ι hz_mem)) = 0 }) :
    IsHomogIrreducible hd
      (mapHomog (algebraMap ((OLRing p L')⟦X⟧) (FractionRing ((OLRing p L')⟦X⟧)))
        (fun k ↦ olSeriesMapHom hle (c₁ k))) := by
  let R' := (OLRing p L')⟦X⟧
  let K' := FractionRing R'
  let c' : Fin (d + 1) → R' := fun k ↦ olSeriesMapHom hle (c₁ k)
  have hc'_ne : c' ≠ 0 := by
    intro h0
    obtain ⟨k₀, n₀, hn₀⟩ := hunit₁
    have hc1_0 := olSeriesMapHom_injective hle ((congrFun h0 k₀).trans (map_zero _).symm)
    rw [hc1_0, map_zero] at hn₀; simp at hn₀
  refine ⟨fun h0 ↦ hc'_ne (funext fun k ↦
    IsFractionRing.injective R' K' ((congrFun h0 k).trans (map_zero _).symm)), ?_⟩
  rintro ⟨d₁, d₂, hd₁, hd₂, hsum, A_K, B_K, hfac_K⟩
  obtain ⟨D_AB, A_R, B_R, hDAB_ne, hAR_ne, hBR_ne, hmul_R⟩ :=
    clear_homog_factorization_in_domain hsum hc'_ne A_K B_K hfac_K
  have hBAB_fin := finite_layers_of_nonzero_series p ι L' hDAB_ne
  let S_A := { m : ℕ | ∃ (z : ℂ_[p]) (hz_mem : z ∈ primRootSet p m ι),
    evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem)) A_R
      (wCan p a m (mem_primRootSet_norm_lt_one ι hz_mem)) = 0 }
  let S_B := { m : ℕ | ∃ (z : ℂ_[p]) (hz_mem : z ∈ primRootSet p m ι),
    evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem)) B_R
      (wCan p a m (mem_primRootSet_norm_lt_one ι hz_mem)) = 0 }
  have hsub_union : ({ m : ℕ | ∃ (z : ℂ_[p]) (hz_mem : z ∈ primRootSet p m ι),
      evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem)) c₁
        (wCan p a m (mem_primRootSet_norm_lt_one ι hz_mem)) = 0 } \
      { m : ℕ | ∃ z ∈ primRootSet p m ι, ∃ hz : ‖z‖ < 1, evalOLHom hz D_AB = 0 }) ⊆
      S_A ∪ S_B := by
    rintro m ⟨⟨z, hz_mem, hvan⟩, hnotB⟩
    let hz := mem_primRootSet_norm_lt_one ι hz_mem
    have hD_nz : evalOLHom hz D_AB ≠ 0 := fun h0 ↦ hnotB ⟨z, hz_mem, hz, h0⟩
    have hprod0 : evalHomog (evalOLHom hz) A_R (wCan p a m hz) *
        evalHomog (evalOLHom hz) B_R (wCan p a m hz) = 0 := by
      rw [← evalHomog_mulHomog]
      subst hsum
      have h1 : evalHomog (evalOLHom hz) (mulHomog A_R B_R) (wCan p a m hz) =
          evalOLHom hz D_AB * evalHomog (evalOLHom hz) c₁ (wCan p a m hz) := by
        unfold evalHomog
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk := hmul_R k
        change evalOLHom hz (mulHomog A_R B_R k) * _ * _ = _
        rw [← hk, map_mul, show evalOLHom hz (c' k) = evalOLHom hz (c₁ k) from
          evalOLHom_olSeriesMapHom hle hz (c₁ k)]
        ring
      rw [h1, hvan, mul_zero]
    rcases mul_eq_zero.mp hprod0 with hA0 | hB0
    · exact Or.inl ⟨z, hz_mem, hA0⟩
    · exact Or.inr ⟨z, hz_mem, hB0⟩
  rcases Set.infinite_union.mp ((hinf₁.sdiff hBAB_fin).mono hsub_union) with hinfA | hinfB
  · exact ih d₁ (by omega) hd₁ L' (hle haL₁) ha_ne ha_slope A_R hAR_ne hinfA
  · exact ih d₂ (by omega) hd₂ L' (hle haL₁) ha_ne ha_slope B_R hBR_ne hinfB

private lemma ol_rigidity_by_degree (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) :
    ∀ (d : ℕ), 1 ≤ d →
      ∀ (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
        {a : ℂ_[p]} (_ : a ∈ L) (_ : a ≠ 0)
        (_ : ‖a‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)))
        (c : Fin (d + 1) → (OLRing p L)⟦X⟧), c ≠ 0 →
        ¬ Set.Infinite { m : ℕ |
          ∃ (z : ℂ_[p]) (hz_mem : z ∈ primRootSet p m ι),
            evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem)) c
              (wCan p a m (mem_primRootSet_norm_lt_one ι hz_mem)) = 0 } := by
  have hp : p.Prime := Fact.out
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd L _ a haL ha_ne ha_slope c hc_ne hinf
    have ha_le1 : ‖a‖ ≤ 1 := ha_slope.trans
      (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hp.pos) (by norm_num))
    obtain ⟨L₁, hFD₁, hle₁, D₁, c₁, hD₁_ne, hfac₁, hunit₁, hno0₁⟩ :=
      olNormalizeNoCommonZero p L hc_ne
    let a_OL : OLRing p L₁ := ⟨⟨a, hle₁ haL⟩, ha_le1⟩
    have ha_OL_val : olToCpHom p L₁ a_OL = a := rfl
    have hinf₁ : Set.Infinite { m : ℕ |
        ∃ (z : ℂ_[p]) (hz_mem : z ∈ primRootSet p m ι),
          evalHomog (evalOLHom (mem_primRootSet_norm_lt_one ι hz_mem)) c₁
            (wCan p a m (mem_primRootSet_norm_lt_one ι hz_mem)) = 0 } := by
      have hBm_fin := finite_layers_of_nonzero_series p ι L₁ hD₁_ne
      refine (hinf.sdiff hBm_fin).mono ?_
      rintro m ⟨⟨z, hz_mem, hvan⟩, hnotB⟩
      let hz := mem_primRootSet_norm_lt_one ι hz_mem
      have hD_nz : evalOLHom hz D₁ ≠ 0 := fun h0 ↦ hnotB ⟨z, hz_mem, hz, h0⟩
      have hmul : evalOLHom hz D₁ * evalHomog (evalOLHom hz) c₁ (wCan p a m hz) = 0 := by
        unfold evalHomog at hvan ⊢
        rw [Finset.mul_sum]
        have h1 : ∀ k : Fin (d + 1),
            evalOLHom hz D₁ * (evalOLHom hz (c₁ k) * wCan p a m hz 0 ^ k.1 *
              wCan p a m hz 1 ^ (d - k.1)) =
            evalOLHom hz (c k) * wCan p a m hz 0 ^ k.1 * wCan p a m hz 1 ^ (d - k.1) := by
          intro k
          rw [← mul_assoc, ← mul_assoc, ← map_mul, ← hfac₁ k, evalOLHom_olSeriesMapHom hle₁]
        simp_rw [h1]
        exact hvan
      exact ⟨z, hz_mem, (mul_eq_zero.mp hmul).resolve_left hD_nz⟩
    have hirr_all : ∀ (L' : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L']
        (hle : L₁ ≤ L'),
        IsHomogIrreducible hd
          (mapHomog (algebraMap ((OLRing p L')⟦X⟧) (FractionRing ((OLRing p L')⟦X⟧)))
            (fun k ↦ olSeriesMapHom hle (c₁ k))) :=
      fun L' _ hle ↦ ol_rigidity_irreducible_step p ι hd ih L₁ L' hle (hle₁ haL) ha_ne ha_slope
        c₁ hunit₁ hinf₁
    have hc0_ne : ∃ k : Fin (d + 1), PowerSeries.constantCoeff (c₁ k) ≠ 0 := by
      have hz0 : ‖(0 : ℂ_[p])‖ < 1 := by simp
      obtain ⟨k, hk⟩ := hno0₁ 0 hz0
      refine ⟨k, fun h0 ↦ hk ?_⟩
      unfold evalOLHom
      rw [RingHom.comp_apply, evalDiscHom_zero_eq_coeff_zero]
      change PowerSeries.coeff 0 (PowerSeries.map (olToCpHom p L₁) (c₁ k)) = 0
      rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, h0, map_zero]
    have hinf_adj := infinite_adjacent_allGood p ι L₁ a_OL ha_ne hd c₁ hc0_ne hirr_all hinf₁
    let Q₁ : Fin (d + 1) → (OLRing p L₁)⟦X⟧ :=
      compHomog (mapHomog (mahlerSubstRingHom (OLRing p L₁) p) c₁) (colStepRing p a_OL 0)
    have hinf_zQ := infinite_mahler_simultaneous_zeros p ι L₁ a_OL c₁ hinf_adj
    have hcross_Q := universal_bezout_proportionality p L₁ hd c₁ Q₁
      (hirr_all L₁ le_rfl) hinf_zQ
    obtain ⟨L₂, hFD₂, hle₂, g, hg_eq⟩ :=
      exists_integral_multiplier_of_noCommonZero p L₁ c₁ Q₁ hcross_Q hunit₁ hno0₁
    let c₂ : Fin (d + 1) → (OLRing p L₂)⟦X⟧ := fun k ↦ olSeriesMapHom hle₂ (c₁ k)
    let a₂ : OLRing p L₂ := olMapRingHom hle₂ a_OL
    have hQ₂_eq : ∀ k : Fin (d + 1),
        (compHomog (mapHomog (mahlerSubstRingHom (OLRing p L₂) p) c₂) (colStepRing p a₂ 0)) k =
          g * c₂ k := by
      have hmap_Q : mapHomog (olSeriesMapHom hle₂) Q₁ =
          compHomog (mapHomog (mahlerSubstRingHom (OLRing p L₂) p) c₂) (colStepRing p a₂ 0) := by
        dsimp only [Q₁]
        rw [mapHomog_compHomog]
        congr 1
        · funext j; exact map_mahlerSubstRingHom (olMapRingHom hle₂) p (c₁ j)
        · refine Matrix.ext fun r s ↦ ?_
          fin_cases r <;> fin_cases s
          · change PowerSeries.map (olMapRingHom hle₂) (PowerSeries.C a_OL) = PowerSeries.C a₂
            exact PowerSeries.map_C (olMapRingHom hle₂) a_OL
          · change olSeriesMapHom hle₂ 1 = 1
            exact map_one (olSeriesMapHom hle₂)
          · change olSeriesMapHom hle₂ (-phiStepRing (OLRing p L₁) p 0) =
              -phiStepRing (OLRing p L₂) p 0
            rw [map_neg]
            exact congrArg Neg.neg (map_phiStepRing (olMapRingHom hle₂) p 0)
          · change olSeriesMapHom hle₂ 0 = 0
            exact map_zero (olSeriesMapHom hle₂)
      intro k
      rw [← congrFun hmap_Q k]
      exact hg_eq k
    have hunit₂ : ∃ (k₀ : Fin (d + 1)) (n₀ : ℕ),
        ‖((PowerSeries.coeff n₀ (c₂ k₀) : OLRing p L₂) : L₂)‖ = 1 := by
      obtain ⟨k₀, n₀, hn₀⟩ := hunit₁
      exact ⟨k₀, n₀, by simpa [c₂, olSeriesMapHom, olMapRingHom] using hn₀⟩
    have hno0₂ : ∀ (z : ℂ_[p]) (hz : ‖z‖ < 1), ∃ k : Fin (d + 1), evalOLHom hz (c₂ k) ≠ 0 := by
      intro z hz; obtain ⟨k, hk⟩ := hno0₁ z hz; exact ⟨k, by rwa [evalOLHom_olSeriesMapHom hle₂]⟩
    exact derive_contradiction_from_mahler_multiplier p ι L₂ a₂ ha_ne ha_slope hd c₂ g
      hunit₂ hno0₂ hQ₂_eq

end MahlerFunctionalEquationAndContradiction

theorem sparse_primitive_line_rigidity
    (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L]
    (ι : ℂ →+* ℂ_[p])
    {a : ℂ_[p]} (haL : a ∈ L) (ha_ne : a ≠ 0)
    (ha_slope : ‖a‖ ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)))
    {d : ℕ} (hd : 1 ≤ d)
    {P : MvPolynomial (Fin 2) (LBoundedPowerSeries p L)}
    (hPhom : P.IsHomogeneous d) (hP_ne : P ≠ 0) :
    ¬ Set.Infinite { m : ℕ |
      ∃ (z : ℂ_[p]) (hz : z ∈ primRootSet p m ι) (w : Fin 2 → ℂ_[p]),
        w ≠ 0 ∧
        w ᵥ* (colHnGenDisc (K := ℂ_[p]) p a (m + 1)).map
          (evalDiscHom (mem_primRootSet_norm_lt_one ι hz)) = 0 ∧
        evalBinFormLBounded (mem_primRootSet_norm_lt_one ι hz) P w = 0 } := by
  intro hinf
  have hmv := fromMvHomogeneous hPhom
  let c_bdd : Fin (d + 1) → LBoundedPowerSeries p L := fun k ↦
    ((MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]) P).coeff k.1
  have hcbdd_ne : c_bdd ≠ 0 := hmv.1 hP_ne
  let coeffL : Fin (d + 1) × ℕ → L := fun kn ↦
    ⟨PowerSeries.coeff kn.2 (((c_bdd kn.1 : BoundedPowerSeries ℂ_[p]) : ℂ_[p]⟦X⟧)),
      (c_bdd kn.1).2 kn.2⟩
  have hB_each : ∀ k : Fin (d + 1), ∃ B : ℝ, 0 ≤ B ∧
      ∀ n : ℕ, ‖coeffL (k, n)‖ ≤ B := by
    intro k
    obtain ⟨B, hB⟩ := (c_bdd k : BoundedPowerSeries ℂ_[p]).2
    exact ⟨max B 0, le_max_right B 0, fun n ↦ (hB n).trans (le_max_left B 0)⟩
  let B_all : ℝ := ∑ k : Fin (d + 1), (hB_each k).choose
  have hBall_le : ∀ kn : Fin (d + 1) × ℕ, ‖coeffL kn‖ ≤ B_all := by
    rintro ⟨k, n⟩
    refine ((hB_each k).choose_spec.2 n).trans ?_
    exact Finset.single_le_sum (fun j _ ↦ (hB_each j).choose_spec.1) (Finset.mem_univ k)
  have hex_kn : ∃ kn : Fin (d + 1) × ℕ, coeffL kn ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_ne_iff] at hall
    apply hcbdd_ne
    funext k
    apply Subtype.ext; apply Subtype.ext
    refine PowerSeries.ext fun n ↦ ?_
    change PowerSeries.coeff n (((c_bdd k : BoundedPowerSeries ℂ_[p]) : ℂ_[p]⟦X⟧)) =
      PowerSeries.coeff n (0 : ℂ_[p]⟦X⟧)
    rw [map_zero]
    exact congrArg Subtype.val (hall (k, n))
  obtain ⟨kn_max, hmax_ne, hmax_le⟩ :=
    exists_max_norm_in_interField p L coeffL hBall_le hex_kn
  let M_scale : L := coeffL kn_max
  have hM_pos : 0 < ‖M_scale‖ := norm_pos_iff.mpr hmax_ne
  have hM_Cp_ne : (M_scale : ℂ_[p]) ≠ 0 := fun h0 ↦ hmax_ne (Subtype.ext h0)
  let c₀ : Fin (d + 1) → (OLRing p L)⟦X⟧ := fun k ↦
    PowerSeries.mk fun n ↦
      ⟨coeffL (k, n) / M_scale, by
        change ‖coeffL (k, n) / M_scale‖ ≤ 1
        rw [norm_div]; exact (div_le_one hM_pos).mpr (hmax_le (k, n))⟩
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Fin (d + 1) → (OLRing p L)⟦X⟧ ↦
      ((PowerSeries.coeff kn_max.2 (q kn_max.1) : OLRing p L) : L)) h0
    simp only [c₀, PowerSeries.coeff_mk, Pi.zero_apply, map_zero] at hc
    have h1 : coeffL (kn_max.1, kn_max.2) / M_scale = 1 := div_self hmax_ne
    rw [h1] at hc
    exact one_ne_zero hc
  have hev_scale : ∀ {z : ℂ_[p]} (hz : ‖z‖ < 1) (k : Fin (d + 1)),
      evalLBoundedHom hz (c_bdd k) = (M_scale : ℂ_[p]) * evalOLHom hz (c₀ k) := by
    intro z hz k
    have hl : evalLBoundedHom hz (c_bdd k) = ∑' n : ℕ, (coeffL (k, n) : ℂ_[p]) * z ^ n := rfl
    have hr : evalOLHom hz (c₀ k) =
        ∑' n : ℕ, ((coeffL (k, n) / M_scale : L) : ℂ_[p]) * z ^ n := by
      unfold evalOLHom
      simp only [RingHom.comp_apply]
      change (∑' n : ℕ, PowerSeries.coeff n (PowerSeries.map (olToCpHom p L) (c₀ k)) * z ^ n) = _
      refine tsum_congr fun n ↦ ?_
      rw [PowerSeries.coeff_map]
      simp [c₀, olToCpHom]
    rw [hl, hr, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    change (coeffL (k, n) : ℂ_[p]) * z ^ n =
      (M_scale : ℂ_[p]) * (((coeffL (k, n) : ℂ_[p]) / (M_scale : ℂ_[p])) * z ^ n)
    rw [← mul_assoc, mul_div_cancel₀ _ hM_Cp_ne]
  refine ol_rigidity_by_degree p ι d hd L haL ha_ne ha_slope c₀ hc₀_ne (hinf.mono ?_)
  rintro m ⟨z, hz_mem, w, hw_ne, hker, hevP⟩
  let hz := mem_primRootSet_norm_lt_one ι hz_mem
  refine ⟨z, hz_mem, ?_⟩
  unfold evalBinFormLBounded at hevP
  rw [hmv.2 (evalLBoundedHom hz) w] at hevP
  have hscale_homog : evalHomog (evalLBoundedHom hz) c_bdd w =
      (M_scale : ℂ_[p]) * evalHomog (evalOLHom hz) c₀ w := by
    unfold evalHomog
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hev_scale hz k]
    ring
  rw [hscale_homog] at hevP
  have hev_c0 : evalHomog (evalOLHom hz) c₀ w = 0 :=
    (mul_eq_zero.mp hevP).resolve_left hM_Cp_ne
  obtain ⟨t, ht⟩ := (wCan_spec ι a hz_mem).2.2 w hker
  have ht_ne : t ≠ 0 := by intro h0; rw [h0, zero_smul] at ht; exact hw_ne ht
  rw [ht, evalHomog_smul_vec] at hev_c0
  exact (mul_eq_zero.mp hev_c0).resolve_left (pow_ne_zero d ht_ne)

end TruthMines.SupersingularPadicLTranscendence

end
