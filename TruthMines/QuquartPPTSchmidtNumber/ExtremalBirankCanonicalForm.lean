import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.Finrank
import TruthMines.QuquartPPTSchmidtNumber.KernelPTDescent

/-!
# Extremal Birank `{(5, 5), (5, 6), (6, 5)}` Segment-Splitting Reduction and KCKL Canonical Form

Sharpens the `2 ⊗ 4` kernel-PT reduction of Yang–Leung–Tang Question 3.9 (`KernelPTDescent.lean`)
by proving two unconditional structural theorems on entangled `2 ⊗ 4` `IsPPT` operators:

1. **`8² = 64` Real-Dimension Extremal Birank Descent (`inSchmidtCone_two_schurGraphDilate_of_extremal_biranks`)**:
   Following the Leinaas–Myrheim–Ovrum / Augusiak–Grabowski–Kuś–Lewenstein (`arXiv:0907.4979`)
   face-transversality dimension count on `Herm(ℂ² ⊗ ℂ⁴)` (`dim_ℝ = 64`), whenever an entangled
   `τ ∈ PPT(2, 4)` has positive eigenvalue counts `k = rank(τ)` and `l = rank(τ^{T_B})` satisfying
   `66 ≤ k² + l²` (eliminating `13` of the `16` biranks `≥ (5, 5)`), linear algebra over `ℝ`
   (`65 < k² + l²`) produces a nonzero traceless Hermitian perturbation `H₀` supported on
   `range(τ)` whose partial transpose is supported on `range(τ^{T_B})`. Moving to both boundary
   endpoints of the compact segment `{t ∈ ℝ | IsPPT (τ + t • H₀)}` splits `τ` as a strict convex
   combination of two `PPT(2, 4)` operators of strictly smaller birank sum `k' + l' < k + l`.

2. **Kraus–Cirac–Karnas–Lewenstein Canonical Form & Canonical Graph Negative-Trace Identity**:
   Every entangled `τ ∈ PPT(2, 4)` has invertible `(1, 1)` Bob block `τ₁₁ > 0`; local Bob
   congruence `I₂ ⊗ τ₁₁^{-1/2}` commutes with `schurGraphDilate D` and puts `τ` into canonical
   form `[[B Bᴴ + Λ, B], [Bᴴ, I₄]]` (`Λ ≥ 0`, `Δ = B Bᴴ - Bᴴ B + Λ ≥ 0`), where
   `τ (|1⟩ ⊗ x) = (B x, x) ∈ range(τ)` and the induced `4 × 4` quadratic form of `Q₀^{T_B}` on the
   `4`-D graph subspace `{ (B x, x) | x ∈ ℂ⁴ }` has nonpositive trace and is strictly negative on
   each nonzero PT-kernel component.
-/

namespace TruthMines.QuquartPPTSchmidtNumber

open scoped ComplexOrder Matrix BigOperators

/-! ### Section 1: Positive-eigenvalue count, kernel finrank, and Hermitian perturbation bounds -/

/-- Number of strictly positive eigenvalues of a Hermitian matrix `A`. -/
noncomputable def posEigCount {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) : ℕ :=
  (Finset.univ.filter fun i : α => 0 < hA.eigenvalues i).card

/-- If `A` is PSD and `posEigCount hA.isHermitian ≤ d`, then `HasOperatorRankAtMost d A`. -/
theorem hasOperatorRankAtMost_of_posEigCount_le {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) {d : ℕ}
    (hle : posEigCount hA.isHermitian ≤ d) :
    HasOperatorRankAtMost d A := by
  classical
  let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let e : α → ℝ := hA.isHermitian.eigenvalues
  have he_nonneg : ∀ i, 0 ≤ e i := hA.eigenvalues_nonneg
  let S : Finset α := Finset.univ.filter fun i : α => 0 < e i
  have hcard : S.card ≤ d := hle
  let eqS : S ≃ Fin S.card := S.equivFin
  let ψ : Fin d → α → ℂ := fun a =>
    if ha : a.val < S.card then
      let s := eqS.symm ⟨a.val, ha⟩
      (Real.sqrt (e s.1) : ℂ) • fun i => U i s.1
    else 0
  refine ⟨ψ, ψ, fun p q => ?_⟩
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ := by
    have h := hA.isHermitian.spectral_theorem
    simpa [U, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  have hsum_S : A p q = ∑ s ∈ S,
      ((Real.sqrt (e s) : ℂ) * U p s) * star ((Real.sqrt (e s) : ℂ) * U q s) := by
    have hApq := congr_fun (congr_fun hspec p) q
    rw [hApq]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Matrix.conjTranspose_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc ∑ x : α, U p x * (e x : ℂ) * (starRingEnd ℂ) (U q x)
        = ∑ x ∈ S, U p x * (e x : ℂ) * (starRingEnd ℂ) (U q x) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS => ?_
          have hex0 : e x = 0 :=
            le_antisymm (not_lt.mp fun h => hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))
              (he_nonneg x)
          simp [hex0]
      _ = ∑ x ∈ S, ((Real.sqrt (e x) : ℂ) * U p x) *
            ((Real.sqrt (e x) : ℂ) * (starRingEnd ℂ) (U q x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hsq : (Real.sqrt (e x) : ℂ) * (Real.sqrt (e x) : ℂ) = (e x : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (he_nonneg x)]
          calc U p x * (e x : ℂ) * (starRingEnd ℂ) (U q x)
              = U p x * ((Real.sqrt (e x) : ℂ) * (Real.sqrt (e x) : ℂ)) * (starRingEnd ℂ) (U q x) := by
                rw [hsq]
            _ = ((Real.sqrt (e x) : ℂ) * U p x) *
                  ((Real.sqrt (e x) : ℂ) * (starRingEnd ℂ) (U q x)) := by ring
  rw [hsum_S, ← Finset.sum_coe_sort S]
  have h1 : (∑ s : S, ((Real.sqrt (e s.1) : ℂ) * U p s.1) * star ((Real.sqrt (e s.1) : ℂ) * U q s.1)) =
      ∑ k : Fin S.card,
        ((Real.sqrt (e (eqS.symm k).1) : ℂ) * U p (eqS.symm k).1) *
          star ((Real.sqrt (e (eqS.symm k).1) : ℂ) * U q (eqS.symm k).1) :=
    (Equiv.sum_comp eqS.symm (fun s : S =>
      ((Real.sqrt (e s.1) : ℂ) * U p s.1) * star ((Real.sqrt (e s.1) : ℂ) * U q s.1))).symm
  rw [h1]
  let emb : Fin S.card ↪ Fin d := Fin.castLEEmb hcard
  have h2 : (∑ k : Fin S.card,
        ((Real.sqrt (e (eqS.symm k).1) : ℂ) * U p (eqS.symm k).1) *
          star ((Real.sqrt (e (eqS.symm k).1) : ℂ) * U q (eqS.symm k).1)) =
      ∑ a ∈ Finset.univ.map emb, ψ a p * star (ψ a q) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (emb k).val < S.card := k.2
    have heq : (⟨(emb k).val, hk⟩ : Fin S.card) = k := Fin.ext rfl
    simp [ψ, hk, heq]
  rw [h2]
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
  have hnot : ¬ a.val < S.card := by
    intro hlt
    exact ha (Finset.mem_map.mpr ⟨⟨a.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simp [ψ, hnot]

/-- Rank-nullity for a PSD matrix: `finrank (ker A.mulVecLin) + posEigCount hA.isHermitian = card α`. -/
theorem finrank_ker_add_posEigCount {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.PosSemidef) :
    Module.finrank ℂ (LinearMap.ker A.mulVecLin) + posEigCount hA.isHermitian = Fintype.card α := by
  classical
  let U : Matrix α α ℂ := (hA.isHermitian.eigenvectorUnitary : Matrix α α ℂ)
  let e : α → ℝ := hA.isHermitian.eigenvalues
  have he_nonneg : ∀ i, 0 ≤ e i := hA.eigenvalues_nonneg
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.isHermitian.eigenvectorUnitary.2
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.isHermitian.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ := by
    have h := hA.isHermitian.spectral_theorem
    simpa [U, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  let S : Finset α := Finset.univ.filter fun i : α => 0 < e i
  let Sc : Finset α := Finset.univ \ S
  -- Construct an explicit linear equivalence `(Sc → ℂ) ≃ₗ[ℂ] LinearMap.ker A.mulVecLin`!
  have hUA : Uᴴ * A = Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ := by
    rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
  have hker_iff : ∀ v : α → ℂ, A.mulVec v = 0 ↔ ∀ s ∈ S, (Uᴴ.mulVec v) s = 0 := by
    intro v
    constructor
    · intro hv s hs
      have h1 : (Uᴴ.mulVec (A.mulVec v)) s = 0 := by rw [hv, Matrix.mulVec_zero]; rfl
      rw [Matrix.mulVec_mulVec, hUA, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at h1
      dsimp at h1
      have hes : (e s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Finset.mem_filter.mp hs).2)
      exact (mul_eq_zero.mp h1).resolve_left hes
    · intro hvs
      rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hdiag0 : (Matrix.diagonal (RCLike.ofReal ∘ e)).mulVec (Uᴴ.mulVec v) = 0 := by
        ext i
        rw [Matrix.mulVec_diagonal]
        by_cases hi : i ∈ S
        · simp [hvs i hi]
        · have hei0 : e i = 0 :=
            le_antisymm (not_lt.mp fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
              (he_nonneg i)
          simp [hei0]
      rw [hdiag0, Matrix.mulVec_zero]
  let extSc : (Sc → ℂ) → (α → ℂ) := fun c i => if hi : i ∈ Sc then c ⟨i, hi⟩ else 0
  have hextSc_add : ∀ c₁ c₂ : Sc → ℂ, extSc (c₁ + c₂) = extSc c₁ + extSc c₂ := by
    intro c₁ c₂; ext j; by_cases hj : j ∈ Sc <;> simp [extSc, hj]
  have hextSc_smul : ∀ (r : ℂ) (c : Sc → ℂ), extSc (r • c) = r • extSc c := by
    intro r c; ext j; by_cases hj : j ∈ Sc <;> simp [extSc, hj]
  let toKer : (Sc → ℂ) →ₗ[ℂ] LinearMap.ker A.mulVecLin :=
    { toFun := fun c =>
        ⟨U.mulVec (extSc c), by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hker_iff]
          intro s hs
          rw [Matrix.mulVec_mulVec, hUhU, Matrix.one_mulVec]
          have hs_not : s ∉ Sc := fun h => (Finset.mem_sdiff.mp h).2 hs
          simp [extSc, hs_not]⟩
      map_add' := fun c₁ c₂ => Subtype.ext (by
        change U.mulVec (extSc (c₁ + c₂)) = U.mulVec (extSc c₁) + U.mulVec (extSc c₂)
        rw [hextSc_add, Matrix.mulVec_add])
      map_smul' := fun r c => Subtype.ext (by
        change U.mulVec (extSc (r • c)) = r • U.mulVec (extSc c)
        rw [hextSc_smul, Matrix.mulVec_smul]) }
  let fromKer : LinearMap.ker A.mulVecLin →ₗ[ℂ] (Sc → ℂ) :=
    { toFun := fun v j => (Uᴴ.mulVec v.1) j.1
      map_add' := fun v₁ v₂ => by ext j; simp [Matrix.mulVec_add]
      map_smul' := fun r v => by ext j; simp [Matrix.mulVec_smul] }
  have hequiv : Function.LeftInverse fromKer toKer ∧ Function.RightInverse fromKer toKer := by
    constructor
    · intro c
      ext ⟨j, hj⟩
      change (Uᴴ.mulVec (U.mulVec (extSc c))) j = c ⟨j, hj⟩
      rw [Matrix.mulVec_mulVec, hUhU, Matrix.one_mulVec]
      simp [extSc, hj]
    · intro ⟨v, hv⟩
      apply Subtype.ext
      change U.mulVec (extSc (fromKer ⟨v, hv⟩)) = v
      have hv_ker := (hker_iff v).mp (by simpa using hv)
      have hext : extSc (fromKer ⟨v, hv⟩) = Uᴴ.mulVec v := by
        ext j
        by_cases hj : j ∈ Sc
        · simp [extSc, fromKer, hj]
        · have hjS : j ∈ S := by
            by_contra hnot
            exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hnot⟩)
          simp [extSc, hj, hv_ker j hjS]
      rw [hext, Matrix.mulVec_mulVec, hUUh, Matrix.one_mulVec]
  let eKer : (Sc → ℂ) ≃ₗ[ℂ] LinearMap.ker A.mulVecLin :=
    { toKer with
      invFun := fromKer
      left_inv := hequiv.1
      right_inv := hequiv.2 }
  have hfin : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = Sc.card := by
    rw [← eKer.finrank_eq, Module.finrank_pi, Fintype.card_coe]
  rw [hfin]
  change (Finset.univ \ S).card + S.card = Fintype.card α
  rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ]

/-- Positive-part and negative-part decomposition of a Hermitian matrix `H = H_+ - H_-` with
`ker(H) ⊆ ker(H_+)` and `ker(H) ⊆ ker(H_-)`. -/
private lemma exists_pos_neg_parts_of_isHermitian {α : Type*} [Fintype α] [DecidableEq α]
    {H : Matrix α α ℂ} (hH : H.IsHermitian) :
    ∃ H_pos H_neg : Matrix α α ℂ,
      H_pos.PosSemidef ∧ H_neg.PosSemidef ∧ H = H_pos - H_neg ∧
      (∀ x : α → ℂ, H.mulVec x = 0 → H_pos.mulVec x = 0) ∧
      (∀ x : α → ℂ, H.mulVec x = 0 → H_neg.mulVec x = 0) := by
  classical
  let U : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
  let e : α → ℝ := hH.eigenvalues
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : H = U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ := by
    have h := hH.spectral_theorem
    simpa [U, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  let d_pos : α → ℂ := fun i => ((max (e i) 0 : ℝ) : ℂ)
  let d_neg : α → ℂ := fun i => ((max (-e i) 0 : ℝ) : ℂ)
  let R_pos : Matrix α α ℂ := U * Matrix.diagonal (fun i => ((Real.sqrt (max (e i) 0) : ℝ) : ℂ))
  let R_neg : Matrix α α ℂ := U * Matrix.diagonal (fun i => ((Real.sqrt (max (-e i) 0) : ℝ) : ℂ))
  have hpos_eq : U * Matrix.diagonal d_pos * Uᴴ = R_pos * R_posᴴ := by
    dsimp [R_pos, d_pos]
    rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
    have hdiag_star : star (fun i : α => ((Real.sqrt (max (e i) 0) : ℝ) : ℂ)) =
        fun i : α => ((Real.sqrt (max (e i) 0) : ℝ) : ℂ) := by
      ext i; simp
    rw [hdiag_star]
    calc U * Matrix.diagonal (fun i => ((max (e i) 0 : ℝ) : ℂ)) * Uᴴ
        = U * (Matrix.diagonal (fun i => ((Real.sqrt (max (e i) 0) : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (max (e i) 0) : ℝ) : ℂ))) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_max_right _ _)]
      _ = U * Matrix.diagonal (fun i => ((Real.sqrt (max (e i) 0) : ℝ) : ℂ)) *
            (Matrix.diagonal (fun i => ((Real.sqrt (max (e i) 0) : ℝ) : ℂ)) * Uᴴ) := by
          simp only [Matrix.mul_assoc]
  have hneg_eq : U * Matrix.diagonal d_neg * Uᴴ = R_neg * R_negᴴ := by
    dsimp [R_neg, d_neg]
    rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
    have hdiag_star : star (fun i : α => ((Real.sqrt (max (-e i) 0) : ℝ) : ℂ)) =
        fun i : α => ((Real.sqrt (max (-e i) 0) : ℝ) : ℂ) := by
      ext i; simp
    rw [hdiag_star]
    calc U * Matrix.diagonal (fun i => ((max (-e i) 0 : ℝ) : ℂ)) * Uᴴ
        = U * (Matrix.diagonal (fun i => ((Real.sqrt (max (-e i) 0) : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((Real.sqrt (max (-e i) 0) : ℝ) : ℂ))) * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; ext i
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_max_right _ _)]
      _ = U * Matrix.diagonal (fun i => ((Real.sqrt (max (-e i) 0) : ℝ) : ℂ)) *
            (Matrix.diagonal (fun i => ((Real.sqrt (max (-e i) 0) : ℝ) : ℂ)) * Uᴴ) := by
          simp only [Matrix.mul_assoc]
  refine ⟨U * Matrix.diagonal d_pos * Uᴴ, U * Matrix.diagonal d_neg * Uᴴ,
    by rw [hpos_eq]; exact Matrix.posSemidef_self_mul_conjTranspose R_pos,
    by rw [hneg_eq]; exact Matrix.posSemidef_self_mul_conjTranspose R_neg, ?_, ?_, ?_⟩
  · rw [hspec]
    have hd : Matrix.diagonal (RCLike.ofReal ∘ e) = Matrix.diagonal d_pos - Matrix.diagonal d_neg := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
          Matrix.sub_apply, d_pos, d_neg, ← Complex.ofReal_sub]
        congr 1
        by_cases h0 : 0 ≤ e i
        · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul]
  · intro x hx
    have hUH : Uᴴ * H = Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ := by
      rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
    have h1 : Uᴴ.mulVec (H.mulVec x) = 0 := by rw [hx, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hUH, ← Matrix.mulVec_mulVec] at h1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hdiag0 : (Matrix.diagonal d_pos).mulVec (Uᴴ.mulVec x) = 0 := by
      ext i
      have hi := congr_fun h1 i
      rw [Matrix.mulVec_diagonal] at hi ⊢
      dsimp [d_pos] at hi ⊢
      by_cases hei : 0 < e i
      · have hne : (e i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hei)
        simp [(mul_eq_zero.mp hi).resolve_left hne]
      · simp [max_eq_right (not_lt.mp hei)]
    rw [hdiag0, Matrix.mulVec_zero]
  · intro x hx
    have hUH : Uᴴ * H = Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ := by
      rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
    have h1 : Uᴴ.mulVec (H.mulVec x) = 0 := by rw [hx, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hUH, ← Matrix.mulVec_mulVec] at h1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hdiag0 : (Matrix.diagonal d_neg).mulVec (Uᴴ.mulVec x) = 0 := by
      ext i
      have hi := congr_fun h1 i
      rw [Matrix.mulVec_diagonal] at hi ⊢
      dsimp [d_neg] at hi ⊢
      by_cases hei : e i < 0
      · have hne : (e i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_lt hei)
        simp [(mul_eq_zero.mp hi).resolve_left hne]
      · have : -e i ≤ 0 := by linarith [not_lt.mp hei]
        simp [max_eq_right this]
    rw [hdiag0, Matrix.mulVec_zero]

/-- If `A` is PSD, `H` is Hermitian, and `ker(A) ⊆ ker(H)`, then `A + t • H` is PSD for all `|t| ≤ ε`
for some `ε > 0`. -/
theorem exists_pos_smul_add_sub_posSemidef_of_ker_subset {α : Type*} [Fintype α] [DecidableEq α]
    {A H : Matrix α α ℂ} (hA : A.PosSemidef) (hH : H.IsHermitian)
    (hker : ∀ x : α → ℂ, A.mulVec x = 0 → H.mulVec x = 0) :
    ∃ ε : ℝ, 0 < ε ∧ (A + (ε : ℂ) • H).PosSemidef ∧ (A - (ε : ℂ) • H).PosSemidef := by
  obtain ⟨Hp, Hn, hHp, hHn, hH_eq, hker_p, hker_n⟩ := exists_pos_neg_parts_of_isHermitian hH
  obtain ⟨ε₁, hε₁, hsub₁⟩ := exists_pos_smul_sub_posSemidef_of_ker_subset hA hHp fun x hx =>
    hker_p x (hker x hx)
  obtain ⟨ε₂, hε₂, hsub₂⟩ := exists_pos_smul_sub_posSemidef_of_ker_subset hA hHn fun x hx =>
    hker_n x (hker x hx)
  let ε : ℝ := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁ hε₂
  refine ⟨ε, hε_pos, ?_, ?_⟩
  · have hle : ε ≤ ε₂ := min_le_right _ _
    have hsplit : A + (ε : ℂ) • H =
        (A - (ε₂ : ℂ) • Hn) + ((ε₂ - ε : ℝ) : ℂ) • Hn + (ε : ℂ) • Hp := by
      rw [hH_eq]; ext i j; simp; ring
    rw [hsplit]
    exact (hsub₂.add (hHn.smul (Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg.mpr hle], by simp⟩))).add
      (hHp.smul (Complex.nonneg_iff.mpr ⟨by simp [le_of_lt hε_pos], by simp⟩))
  · have hle : ε ≤ ε₁ := min_le_left _ _
    have hsplit : A - (ε : ℂ) • H =
        (A - (ε₁ : ℂ) • Hp) + ((ε₁ - ε : ℝ) : ℂ) • Hp + (ε : ℂ) • Hn := by
      rw [hH_eq]; ext i j; simp; ring
    rw [hsplit]
    exact (hsub₁.add (hHp.smul (Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg.mpr hle], by simp⟩))).add
      (hHn.smul (Complex.nonneg_iff.mpr ⟨by simp [le_of_lt hε_pos], by simp⟩))

/-! ### Section 2: `8² = 64` real-dimension face-intersection descent to `{(5, 5), (5, 6), (6, 5)}` -/

/-- Canonical `8`-element index order on `Fin 2 × Fin 4` via `finProdFinEquiv`. -/
private abbrev idx24 (p : Fin 2 × Fin 4) : Fin 8 := finProdFinEquiv p

/-- Real `64`-parameter synthesis of `8 × 8` Hermitian matrices on `Fin 2 × Fin 4`. -/
private def realToHerm24 (x : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℝ) :
    Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
  fun i j =>
    if idx24 i = idx24 j then (x (i, j) : ℂ)
    else if idx24 i < idx24 j then (x (i, j) : ℂ) + Complex.I * (x (j, i) : ℂ)
    else (x (j, i) : ℂ) - Complex.I * (x (i, j) : ℂ)

/-- Real `64`-coordinate extraction from a matrix on `Fin 2 × Fin 4`. -/
private def herm24ToReal (H : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℝ :=
  fun p =>
    if idx24 p.1 = idx24 p.2 then (H p.1 p.2).re
    else if idx24 p.1 < idx24 p.2 then (H p.1 p.2).re
    else (H p.2 p.1).im

private lemma realToHerm24_isHermitian (x : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℝ) :
    (realToHerm24 x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, realToHerm24]
  rcases lt_trichotomy (idx24 i) (idx24 j) with hlt | heq | hgt
  · have hne_ji : idx24 j ≠ idx24 i := ne_of_gt hlt
    have hnot_ji : ¬ idx24 j < idx24 i := not_lt.mpr (le_of_lt hlt)
    have hne_ij : idx24 i ≠ idx24 j := ne_of_lt hlt
    simp only [hne_ji, hnot_ji, hne_ij, hlt, ↓reduceIte, map_sub, map_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring
  · have hij : i = j := finProdFinEquiv.injective heq
    subst hij
    simp
  · have hne_ji : idx24 j ≠ idx24 i := ne_of_lt hgt
    have hne_ij : idx24 i ≠ idx24 j := ne_of_gt hgt
    have hnot_ij : ¬ idx24 i < idx24 j := not_lt.mpr (le_of_lt hgt)
    simp only [hne_ji, hgt, hne_ij, hnot_ij, ↓reduceIte, map_add, map_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring

private lemma herm24ToReal_realToHerm24 (x : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℝ) :
    herm24ToReal (realToHerm24 x) = x := by
  ext ⟨i, j⟩
  simp only [herm24ToReal, realToHerm24]
  rcases lt_trichotomy (idx24 i) (idx24 j) with hlt | heq | hgt
  · have hne : idx24 i ≠ idx24 j := ne_of_lt hlt
    simp [hne, hlt]
  · simp [heq]
  · have hne_ij : idx24 i ≠ idx24 j := ne_of_gt hgt
    have hnot_ij : ¬ idx24 i < idx24 j := not_lt.mpr (le_of_lt hgt)
    have hne_ji : idx24 j ≠ idx24 i := ne_of_lt hgt
    simp [hne_ij, hnot_ij, hne_ji, hgt]

private lemma realToHerm24_zero : realToHerm24 0 = 0 := by
  ext i j; simp [realToHerm24]

private lemma realToHerm24_add (x y : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℝ) :
    realToHerm24 (x + y) = realToHerm24 x + realToHerm24 y := by
  ext i j
  simp only [realToHerm24, Pi.add_apply, Matrix.add_apply, Complex.ofReal_add]
  split_ifs <;> ring

private lemma realToHerm24_smul (r : ℝ) (x : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℝ) :
    realToHerm24 (r • x) = (r : ℂ) • realToHerm24 x := by
  ext i j
  simp only [realToHerm24, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Complex.ofReal_mul]
  split_ifs <;> ring

private lemma herm24ToReal_add (A B : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    herm24ToReal (A + B) = herm24ToReal A + herm24ToReal B := by
  ext ⟨i, j⟩
  simp only [herm24ToReal, Matrix.add_apply, Pi.add_apply, Complex.add_re, Complex.add_im]
  split_ifs <;> rfl

private lemma herm24ToReal_smul (r : ℝ) (A : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    herm24ToReal ((r : ℂ) • A) = r • herm24ToReal A := by
  ext ⟨i, j⟩
  simp only [herm24ToReal, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  split_ifs <;> rfl

/-- Zero-extension of real parameters supported on `S × S`. -/
private def subExtend24 (S : Finset (Fin 2 × Fin 4))
    (y : { p : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) // p.1 ∈ S ∧ p.2 ∈ S } → ℝ) :
    (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℝ :=
  fun p => if hp : p.1 ∈ S ∧ p.2 ∈ S then y ⟨p, hp⟩ else 0

private lemma subExtend24_injective (S : Finset (Fin 2 × Fin 4)) :
    Function.Injective (subExtend24 S) := by
  intro y₁ y₂ h
  ext ⟨p, hp⟩
  have hp_eq := congr_fun h p
  simpa [subExtend24, hp] using hp_eq

private lemma subExtend24_add (S : Finset (Fin 2 × Fin 4))
    (y₁ y₂ : { p : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) // p.1 ∈ S ∧ p.2 ∈ S } → ℝ) :
    subExtend24 S (y₁ + y₂) = subExtend24 S y₁ + subExtend24 S y₂ := by
  ext p; by_cases hp : p.1 ∈ S ∧ p.2 ∈ S <;> simp [subExtend24, hp]

private lemma subExtend24_smul (S : Finset (Fin 2 × Fin 4)) (r : ℝ)
    (y : { p : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) // p.1 ∈ S ∧ p.2 ∈ S } → ℝ) :
    subExtend24 S (r • y) = r • subExtend24 S y := by
  ext p; by_cases hp : p.1 ∈ S ∧ p.2 ∈ S <;> simp [subExtend24, hp]

private lemma realToHerm24_subExtend24_apply_zero_of_not_mem (S : Finset (Fin 2 × Fin 4))
    (y : { p : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) // p.1 ∈ S ∧ p.2 ∈ S } → ℝ)
    {i j : Fin 2 × Fin 4} (h : i ∉ S ∨ j ∉ S) :
    realToHerm24 (subExtend24 S y) i j = 0 := by
  have hij : ¬ (i ∈ S ∧ j ∈ S) := by tauto
  have hji : ¬ (j ∈ S ∧ i ∈ S) := by tauto
  simp only [realToHerm24, subExtend24, hij, hji, ↓reduceDIte, Complex.ofReal_zero, mul_zero,
    add_zero, sub_zero, ite_self]

private lemma isHermitian_conj_of_isHermitian {α : Type*} [Fintype α]
    (U : Matrix α α ℂ) {M : Matrix α α ℂ} (hM : M.IsHermitian) :
    (U * M * Uᴴ).IsHermitian := by
  change (U * M * Uᴴ)ᴴ = U * M * Uᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hM.eq, Matrix.mul_assoc]

/-- **Existence of Nonzero Traceless PPT-Face Perturbation for `66 ≤ k² + l²`**
(Augusiak–Grabowski–Kuś–Lewenstein `arXiv:0907.4979`, Section II.B / III.A):
whenever `τ ∈ PPT(2, 4)` satisfies `66 ≤ (posEigCount τ)² + (posEigCount τ^{T_B})²`, there exists a
nonzero Hermitian matrix `H₀` with `(H₀.trace).re = 0`, `ker(τ) ⊆ ker(H₀)`, and
`ker(τ^{T_B}) ⊆ ker(H₀^{T_B})`. -/
theorem exists_traceless_ppt_perturbation_of_sq_sum_ge_66
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT τ)
    (hdim : 66 ≤ (posEigCount hPPT.1.isHermitian) ^ 2 +
      (posEigCount hPPT.2.isHermitian) ^ 2) :
    ∃ H₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      H₀ ≠ 0 ∧ H₀.IsHermitian ∧ H₀.trace.re = 0 ∧
      (∀ v, τ.mulVec v = 0 → H₀.mulVec v = 0) ∧
      (∀ v, (partialTransposeB τ).mulVec v = 0 → (partialTransposeB H₀).mulVec v = 0) := by
  classical
  let U₁ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    (hPPT.1.isHermitian.eigenvectorUnitary : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
  let e₁ : Fin 2 × Fin 4 → ℝ := hPPT.1.isHermitian.eigenvalues
  have hU₁_L : U₁ᴴ * U₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp hPPT.1.isHermitian.eigenvectorUnitary.2
  have hspec₁ : τ = U₁ * Matrix.diagonal (RCLike.ofReal ∘ e₁) * U₁ᴴ := by
    have h := hPPT.1.isHermitian.spectral_theorem
    simpa [U₁, e₁, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  let S₁ : Finset (Fin 2 × Fin 4) := Finset.univ.filter fun i => 0 < e₁ i

  let U₂ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    (hPPT.2.isHermitian.eigenvectorUnitary : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
  let e₂ : Fin 2 × Fin 4 → ℝ := hPPT.2.isHermitian.eigenvalues
  have hU₂_L : U₂ᴴ * U₂ = 1 := Matrix.mem_unitaryGroup_iff'.mp hPPT.2.isHermitian.eigenvectorUnitary.2
  have hspec₂ : partialTransposeB τ = U₂ * Matrix.diagonal (RCLike.ofReal ∘ e₂) * U₂ᴴ := by
    have h := hPPT.2.isHermitian.spectral_theorem
    simpa [U₂, e₂, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  let S₂ : Finset (Fin 2 × Fin 4) := Finset.univ.filter fun i => 0 < e₂ i

  let D₁ := { p : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) // p.1 ∈ S₁ ∧ p.2 ∈ S₁ }
  let D₂ := { p : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) // p.1 ∈ S₂ ∧ p.2 ∈ S₂ }
  let mkH₁ : (D₁ → ℝ) → Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    fun y₁ => U₁ * realToHerm24 (subExtend24 S₁ y₁) * U₁ᴴ
  let mkH₂ : (D₂ → ℝ) → Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    fun y₂ => partialTransposeB (U₂ * realToHerm24 (subExtend24 S₂ y₂) * U₂ᴴ)

  have hmkH₁_inj : Function.Injective mkH₁ := by
    intro y₁ y₁' h
    have h1 : U₁ᴴ * mkH₁ y₁ * U₁ = U₁ᴴ * mkH₁ y₁' * U₁ := by rw [h]
    dsimp [mkH₁] at h1
    have h2 : realToHerm24 (subExtend24 S₁ y₁) = realToHerm24 (subExtend24 S₁ y₁') := by
      calc realToHerm24 (subExtend24 S₁ y₁)
          = (U₁ᴴ * U₁) * realToHerm24 (subExtend24 S₁ y₁) * (U₁ᴴ * U₁) := by
              rw [hU₁_L, Matrix.one_mul, Matrix.mul_one]
        _ = U₁ᴴ * (U₁ * realToHerm24 (subExtend24 S₁ y₁) * U₁ᴴ) * U₁ := by
              simp only [Matrix.mul_assoc]
        _ = U₁ᴴ * (U₁ * realToHerm24 (subExtend24 S₁ y₁') * U₁ᴴ) * U₁ := h1
        _ = (U₁ᴴ * U₁) * realToHerm24 (subExtend24 S₁ y₁') * (U₁ᴴ * U₁) := by
              simp only [Matrix.mul_assoc]
        _ = realToHerm24 (subExtend24 S₁ y₁') := by
              rw [hU₁_L, Matrix.one_mul, Matrix.mul_one]
    have h3 := congrArg herm24ToReal h2
    rw [herm24ToReal_realToHerm24, herm24ToReal_realToHerm24] at h3
    exact subExtend24_injective S₁ h3

  have hmkH₁_herm : ∀ y₁, (mkH₁ y₁).IsHermitian := fun y₁ =>
    isHermitian_conj_of_isHermitian U₁ (realToHerm24_isHermitian _)
  have hmkH₂_herm : ∀ y₂, (mkH₂ y₂).IsHermitian := fun y₂ =>
    partialTransposeB_isHermitian (isHermitian_conj_of_isHermitian U₂ (realToHerm24_isHermitian _))

  -- Note: `herm24ToReal H = 0 → H = 0` for Hermitian `H`.
  have hherm_zero_of_toReal : ∀ {H : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ},
      H.IsHermitian → herm24ToReal H = 0 → H = 0 := by
    intro H hH h0
    ext i j
    rcases lt_trichotomy (idx24 i) (idx24 j) with hlt | heq | hgt
    · have hne_ij : idx24 i ≠ idx24 j := ne_of_lt hlt
      have hre : (H i j).re = 0 := by
        have := congr_fun h0 (i, j)
        simpa [herm24ToReal, hne_ij, hlt] using this
      have him : (H i j).im = 0 := by
        have hne_ji : idx24 j ≠ idx24 i := ne_of_gt hlt
        have hnot_ji : ¬ idx24 j < idx24 i := not_lt.mpr (le_of_lt hlt)
        have := congr_fun h0 (j, i)
        simpa [herm24ToReal, hne_ji, hnot_ji] using this
      exact Complex.ext hre him
    · have hij : i = j := finProdFinEquiv.injective heq
      subst hij
      have hre : (H i i).re = 0 := by
        have := congr_fun h0 (i, i)
        simpa [herm24ToReal] using this
      have him : (H i i).im = 0 := by
        have hself : star (H i i) = H i i := by
          have := congr_fun (congr_fun hH.eq i) i
          simpa [Matrix.conjTranspose_apply] using this
        have := congrArg Complex.im hself
        rw [Complex.star_def, Complex.conj_im] at this
        linarith
      exact Complex.ext hre him
    · have hji_eq : H i j = star (H j i) := by
        have := congr_fun (congr_fun hH.eq i) j
        simpa [Matrix.conjTranspose_apply] using this.symm
      have hne_ji : idx24 j ≠ idx24 i := ne_of_lt hgt
      have hre : (H j i).re = 0 := by
        have := congr_fun h0 (j, i)
        simpa [herm24ToReal, hne_ji, hgt] using this
      have him : (H j i).im = 0 := by
        have hne_ij : idx24 i ≠ idx24 j := ne_of_gt hgt
        have hnot_ij : ¬ idx24 i < idx24 j := not_lt.mpr (le_of_lt hgt)
        have := congr_fun h0 (i, j)
        simpa [herm24ToReal, hne_ij, hnot_ij] using this
      rw [hji_eq, show H j i = 0 from Complex.ext hre him, star_zero]; rfl

  -- Build the combined ℝ-linear map `Φ : (D₁ → ℝ) × (D₂ → ℝ) →ₗ[ℝ] ((Fin 2 × Fin 4)² → ℝ) × ℝ`
  let Φ : ((D₁ → ℝ) × (D₂ → ℝ)) →ₗ[ℝ] (((Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℝ) × ℝ) :=
    { toFun := fun p => (herm24ToReal (mkH₁ p.1 - mkH₂ p.2), (mkH₁ p.1).trace.re)
      map_add' := fun p q => by
        have h1 : mkH₁ (p.1 + q.1) = mkH₁ p.1 + mkH₁ q.1 := by
          dsimp [mkH₁]
          rw [subExtend24_add, realToHerm24_add, Matrix.mul_add, Matrix.add_mul]
        have h2 : mkH₂ (p.2 + q.2) = mkH₂ p.2 + mkH₂ q.2 := by
          dsimp [mkH₂]
          rw [subExtend24_add, realToHerm24_add, Matrix.mul_add, Matrix.add_mul, partialTransposeB_add]
        have hsub : mkH₁ (p.1 + q.1) - mkH₂ (p.2 + q.2) =
            (mkH₁ p.1 - mkH₂ p.2) + (mkH₁ q.1 - mkH₂ q.2) := by
          rw [h1, h2]; abel
        refine Prod.ext ?_ ?_
        · change herm24ToReal (mkH₁ (p.1 + q.1) - mkH₂ (p.2 + q.2)) =
            herm24ToReal (mkH₁ p.1 - mkH₂ p.2) + herm24ToReal (mkH₁ q.1 - mkH₂ q.2)
          rw [hsub, herm24ToReal_add]
        · change (mkH₁ (p.1 + q.1)).trace.re = (mkH₁ p.1).trace.re + (mkH₁ q.1).trace.re
          rw [h1, Matrix.trace_add, Complex.add_re]
      map_smul' := fun r p => by
        have h1 : mkH₁ (r • p.1) = (r : ℂ) • mkH₁ p.1 := by
          dsimp [mkH₁]
          rw [subExtend24_smul, realToHerm24_smul, Matrix.mul_smul, Matrix.smul_mul]
          rfl
        have h2 : mkH₂ (r • p.2) = (r : ℂ) • mkH₂ p.2 := by
          dsimp [mkH₂]
          rw [subExtend24_smul, realToHerm24_smul, Matrix.mul_smul, Matrix.smul_mul,
            partialTransposeB_smul]
          rfl
        have hsub : mkH₁ (r • p.1) - mkH₂ (r • p.2) = (r : ℂ) • (mkH₁ p.1 - mkH₂ p.2) := by
          rw [h1, h2, smul_sub]
        refine Prod.ext ?_ ?_
        · change herm24ToReal (mkH₁ (r • p.1) - mkH₂ (r • p.2)) = r • herm24ToReal (mkH₁ p.1 - mkH₂ p.2)
          rw [hsub, herm24ToReal_smul]
        · change (mkH₁ (r • p.1)).trace.re = r * (mkH₁ p.1).trace.re
          rw [h1, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero] }

  -- Compare finranks: `finrank Codomain = 65 < 66 ≤ k² + l² = finrank Domain`!
  have hcard_D₁ : Fintype.card D₁ = (posEigCount hPPT.1.isHermitian) ^ 2 := by
    have heq : D₁ ≃ (S₁ × S₁) :=
      { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
        invFun := fun q => ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_coe, sq]
    rfl
  have hcard_D₂ : Fintype.card D₂ = (posEigCount hPPT.2.isHermitian) ^ 2 := by
    have heq : D₂ ≃ (S₂ × S₂) :=
      { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
        invFun := fun q => ⟨(q.1.1, q.2.1), ⟨q.1.2, q.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_coe, sq]
    rfl
  have hfin_dom : 66 ≤ Module.finrank ℝ ((D₁ → ℝ) × (D₂ → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, hcard_D₁, hcard_D₂]
    exact hdim
  have hfin_cod : Module.finrank ℝ (((Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℝ) × ℝ) = 65 := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_self]
    decide
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨p, q, hpq_eq, hpq_ne⟩ := hnot_inj
  let z := p - q
  have hz_ne : z ≠ 0 := sub_ne_zero.mpr hpq_ne
  have hΦz : Φ z = 0 := by rw [map_sub, hpq_eq, sub_self]
  have hdiff_real : herm24ToReal (mkH₁ z.1 - mkH₂ z.2) = 0 := congrArg Prod.fst hΦz
  have htr_zero : (mkH₁ z.1).trace.re = 0 := congrArg Prod.snd hΦz
  have hH_eq : mkH₁ z.1 = mkH₂ z.2 := by
    have hsub0 := hherm_zero_of_toReal ((hmkH₁_herm z.1).sub (hmkH₂_herm z.2)) hdiff_real
    exact sub_eq_zero.mp hsub0
  have hz1_ne : z.1 ≠ 0 := by
    intro hz1
    have h10 : mkH₁ z.1 = 0 := by
      rw [hz1]; dsimp [mkH₁]
      have : subExtend24 S₁ 0 = 0 := by ext; simp [subExtend24]
      rw [this, realToHerm24_zero, Matrix.mul_zero, Matrix.zero_mul]
    have h20 : mkH₂ z.2 = 0 := hH_eq.symm.trans h10
    have hpt0 : U₂ * realToHerm24 (subExtend24 S₂ z.2) * U₂ᴴ = 0 := by
      have := congrArg partialTransposeB h20
      simpa [mkH₂, partialTransposeB_partialTransposeB, partialTransposeB_zero] using this
    have h2_inner : realToHerm24 (subExtend24 S₂ z.2) = 0 := by
      calc realToHerm24 (subExtend24 S₂ z.2)
          = (U₂ᴴ * U₂) * realToHerm24 (subExtend24 S₂ z.2) * (U₂ᴴ * U₂) := by
              rw [hU₂_L, Matrix.one_mul, Matrix.mul_one]
        _ = U₂ᴴ * (U₂ * realToHerm24 (subExtend24 S₂ z.2) * U₂ᴴ) * U₂ := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hpt0, Matrix.mul_zero, Matrix.zero_mul]
    have h2_real := congrArg herm24ToReal h2_inner
    rw [herm24ToReal_realToHerm24] at h2_real
    have hz2 : z.2 = 0 := subExtend24_injective S₂ (by
      have : herm24ToReal 0 = (0 : (Fin 2 × Fin 4) × (Fin 2 × Fin 4) → ℝ) := by
        ext; simp [herm24ToReal]
      rw [this] at h2_real
      exact h2_real.trans (by ext; simp [subExtend24]))
    exact hz_ne (Prod.ext hz1 hz2)
  have hmkH₁_zero : mkH₁ 0 = 0 := by
    dsimp [mkH₁]
    have : subExtend24 S₁ 0 = 0 := by ext; simp [subExtend24]
    rw [this, realToHerm24_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hH₀_ne : mkH₁ z.1 ≠ 0 := fun h0 => hz1_ne (hmkH₁_inj (h0.trans hmkH₁_zero.symm))
  refine ⟨mkH₁ z.1, hH₀_ne, hmkH₁_herm z.1, htr_zero, ?_, ?_⟩
  · intro v hv
    have hU₁τ : U₁ᴴ * τ = Matrix.diagonal (RCLike.ofReal ∘ e₁) * U₁ᴴ := by
      rw [hspec₁, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₁_L, Matrix.one_mul]
    have h1 : U₁ᴴ.mulVec (τ.mulVec v) = 0 := by rw [hv, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hU₁τ, ← Matrix.mulVec_mulVec] at h1
    dsimp [mkH₁]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hmid : (realToHerm24 (subExtend24 S₁ z.1)).mulVec (U₁ᴴ.mulVec v) = 0 := by
      let w := U₁ᴴ.mulVec v
      change (realToHerm24 (subExtend24 S₁ z.1)).mulVec w = 0
      ext i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjS : j ∈ S₁
      · have hj : (e₁ j : ℂ) * w j = 0 := by
          have := congr_fun h1 j
          rw [Matrix.mulVec_diagonal] at this
          exact this
        have hne : (e₁ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Finset.mem_filter.mp hjS).2)
        rw [(mul_eq_zero.mp hj).resolve_left hne, mul_zero]
      · rw [realToHerm24_subExtend24_apply_zero_of_not_mem S₁ z.1 (Or.inr hjS), zero_mul]
    rw [hmid, Matrix.mulVec_zero]
  · intro v hv
    rw [hH_eq]
    dsimp [mkH₂]
    rw [partialTransposeB_partialTransposeB]
    have hU₂τ : U₂ᴴ * partialTransposeB τ = Matrix.diagonal (RCLike.ofReal ∘ e₂) * U₂ᴴ := by
      rw [hspec₂, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU₂_L, Matrix.one_mul]
    have h1 : U₂ᴴ.mulVec ((partialTransposeB τ).mulVec v) = 0 := by rw [hv, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hU₂τ, ← Matrix.mulVec_mulVec] at h1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hmid : (realToHerm24 (subExtend24 S₂ z.2)).mulVec (U₂ᴴ.mulVec v) = 0 := by
      let w := U₂ᴴ.mulVec v
      change (realToHerm24 (subExtend24 S₂ z.2)).mulVec w = 0
      ext i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hjS : j ∈ S₂
      · have hj : (e₂ j : ℂ) * w j = 0 := by
          have := congr_fun h1 j
          rw [Matrix.mulVec_diagonal] at this
          exact this
        have hne : (e₂ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Finset.mem_filter.mp hjS).2)
        rw [(mul_eq_zero.mp hj).resolve_left hne, mul_zero]
      · rw [realToHerm24_subExtend24_apply_zero_of_not_mem S₂ z.2 (Or.inr hjS), zero_mul]
    rw [hmid, Matrix.mulVec_zero]

/-- **Two-Endpoint PPT Birank-Sum Segment Splitting**:
given `τ ∈ PPT(2, 4)` and a nonzero traceless Hermitian perturbation `H₀` satisfying
`ker(τ) ⊆ ker(H₀)` and `ker(τ^{T_B}) ⊆ ker(H₀^{T_B})`, `τ` decomposes as a strict convex
combination `τ = w_+ • τ_+ + w_- • τ_-` (`w_+, w_- > 0`) of two `PPT(2, 4)` operators `τ_+, τ_-`
each having strictly smaller birank sum `posEigCount + posEigCount^{T_B}` than `τ`. -/
theorem exists_ppt_segment_split_of_traceless_perturbation
    {τ H₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT τ)
    (hH₀_ne : H₀ ≠ 0) (hH₀_herm : H₀.IsHermitian) (htr : H₀.trace.re = 0)
    (hker₁ : ∀ v, τ.mulVec v = 0 → H₀.mulVec v = 0)
    (hker₂ : ∀ v, (partialTransposeB τ).mulVec v = 0 → (partialTransposeB H₀).mulVec v = 0) :
    ∃ (τ_pos τ_neg : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) (w_pos w_neg : ℝ),
      0 < w_pos ∧ 0 < w_neg ∧
      ∃ (hP_pos : IsPPT τ_pos) (hP_neg : IsPPT τ_neg),
        τ = (w_pos : ℂ) • τ_pos + (w_neg : ℂ) • τ_neg ∧
        posEigCount hP_pos.1.isHermitian + posEigCount hP_pos.2.isHermitian <
          posEigCount hPPT.1.isHermitian + posEigCount hPPT.2.isHermitian ∧
        posEigCount hP_neg.1.isHermitian + posEigCount hP_neg.2.isHermitian <
          posEigCount hPPT.1.isHermitian + posEigCount hPPT.2.isHermitian := by
  classical
  -- Step 1: `H₀` has both a strictly negative and a strictly positive eigenvalue.
  let U : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ :=
    (hH₀_herm.eigenvectorUnitary : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ)
  let e : Fin 2 × Fin 4 → ℝ := hH₀_herm.eigenvalues
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH₀_herm.eigenvectorUnitary.2
  have hspec : H₀ = U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ := by
    have h := hH₀_herm.spectral_theorem
    simpa [U, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  have hsum_e : ∑ i : Fin 2 × Fin 4, e i = 0 := by
    have htr_c : H₀.trace = ∑ i : Fin 2 × Fin 4, (e i : ℂ) := by
      calc H₀.trace
          = ((U * Matrix.diagonal (RCLike.ofReal ∘ e)) * Uᴴ).trace := by rw [hspec]
        _ = (Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ e))).trace := Matrix.trace_mul_comm _ _
        _ = ((Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ e)).trace := by rw [Matrix.mul_assoc]
        _ = (Matrix.diagonal (RCLike.ofReal ∘ e)).trace := by rw [hUhU, Matrix.one_mul]
        _ = ∑ i : Fin 2 × Fin 4, (e i : ℂ) := by simp [Matrix.trace, Matrix.diag]
    have hre := congrArg Complex.re htr_c
    simpa [htr, Complex.re_sum] using hre.symm
  have hex_neg : ∃ i : Fin 2 × Fin 4, e i < 0 := by
    by_contra hnone; push Not at hnone
    have hall : ∀ i : Fin 2 × Fin 4, e i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnone j).mp hsum_e i (Finset.mem_univ i)
    have hdiag0 : Matrix.diagonal (RCLike.ofReal ∘ e) = (0 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) := by
      ext i j; simp [Matrix.diagonal, hall]
    apply hH₀_ne
    rw [hspec, hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  have hex_pos : ∃ i : Fin 2 × Fin 4, 0 < e i := by
    by_contra hnone; push Not at hnone
    have hsum_neg : ∑ i : Fin 2 × Fin 4, (-e i) = 0 := by simp [Finset.sum_neg_distrib, hsum_e]
    have hall : ∀ i : Fin 2 × Fin 4, e i = 0 := fun i => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => neg_nonneg.mpr (hnone j)).mp
        hsum_neg i (Finset.mem_univ i)
      linarith
    have hdiag0 : Matrix.diagonal (RCLike.ofReal ∘ e) = (0 : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) := by
      ext i j; simp [Matrix.diagonal, hall]
    apply hH₀_ne
    rw [hspec, hdiag0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨i_neg, hi_neg⟩ := hex_neg
  obtain ⟨i_pos, hi_pos⟩ := hex_pos

  -- Helper: quadratic form of `H₀` on column `i₀` of `U` equals `e i₀`.
  have hquad_col : ∀ i₀ : Fin 2 × Fin 4,
      (star (U.mulVec (Pi.single i₀ 1)) ⬝ᵥ H₀.mulVec (U.mulVec (Pi.single i₀ 1))).re = e i₀ := by
    intro i₀
    have hHU : H₀ * U = U * Matrix.diagonal (RCLike.ofReal ∘ e) := by
      rw [hspec, Matrix.mul_assoc, hUhU, Matrix.mul_one]
    have hmul : H₀.mulVec (U.mulVec (Pi.single i₀ 1)) = (e i₀ : ℂ) • U.mulVec (Pi.single i₀ 1) := by
      rw [Matrix.mulVec_mulVec, hHU, ← Matrix.mulVec_mulVec]
      have hsingle : (Matrix.diagonal (RCLike.ofReal ∘ e)).mulVec (Pi.single i₀ (1 : ℂ)) =
          (e i₀ : ℂ) • Pi.single i₀ (1 : ℂ) := by
        ext j
        rw [Matrix.mulVec_diagonal]
        by_cases hj : j = i₀ <;> simp [hj]
      rw [hsingle, Matrix.mulVec_smul]
    have hnorm : star (U.mulVec (Pi.single i₀ 1)) ⬝ᵥ U.mulVec (Pi.single i₀ 1) = 1 := by
      have h1 : star (U.mulVec (Pi.single i₀ 1)) ⬝ᵥ U.mulVec (Pi.single i₀ 1) =
          star (Pi.single i₀ (1 : ℂ)) ⬝ᵥ (Uᴴ * U).mulVec (Pi.single i₀ 1) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        conv_lhs =>
          rw [Finset.sum_comm]
          arg 2; ext k
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun l _ => by ring
      rw [h1, hUhU, Matrix.one_mulVec, dotProduct, Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hmul, dotProduct_smul, hnorm, smul_eq_mul, mul_one, Complex.ofReal_re]

  -- Step 2: Define the closed, bounded, interior-containing interval `I = {t : ℝ | IsPPT (τ + t • H₀)}`.
  let I : Set ℝ := { t : ℝ | IsPPT (τ + (t : ℂ) • H₀) }
  have hI_iff : ∀ t : ℝ, t ∈ I ↔
      (∀ x, 0 ≤ (star x ⬝ᵥ τ.mulVec x).re + t * (star x ⬝ᵥ H₀.mulVec x).re) ∧
      (∀ x, 0 ≤ (star x ⬝ᵥ (partialTransposeB τ).mulVec x).re +
        t * (star x ⬝ᵥ (partialTransposeB H₀).mulVec x).re) := by
    intro t
    have h1_herm : (τ + (t : ℂ) • H₀).IsHermitian :=
      hPPT.1.isHermitian.add (isHermitian_real_smul hH₀_herm t)
    have h2_herm : (partialTransposeB (τ + (t : ℂ) • H₀)).IsHermitian :=
      partialTransposeB_isHermitian h1_herm
    have hlin1 : ∀ x, (star x ⬝ᵥ (τ + (t : ℂ) • H₀).mulVec x).re =
        (star x ⬝ᵥ τ.mulVec x).re + t * (star x ⬝ᵥ H₀.mulVec x).re := fun x => by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hlin2 : ∀ x, (star x ⬝ᵥ (partialTransposeB (τ + (t : ℂ) • H₀)).mulVec x).re =
        (star x ⬝ᵥ (partialTransposeB τ).mulVec x).re +
          t * (star x ⬝ᵥ (partialTransposeB H₀).mulVec x).re := fun x => by
      rw [partialTransposeB_add, partialTransposeB_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    constructor
    · rintro ⟨hp1, hp2⟩
      exact ⟨fun x => by rw [← hlin1]; exact (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hp1).2 x)).1,
             fun x => by rw [← hlin2]; exact (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hp2).2 x)).1⟩
    · rintro ⟨hq1, hq2⟩
      refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨h1_herm, fun x =>
          Complex.nonneg_iff.mpr ⟨by rw [hlin1]; exact hq1 x,
            (star_dotProduct_mulVec_im_eq_zero_of_isHermitian h1_herm x).symm⟩⟩,
        Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨h2_herm, fun x =>
          Complex.nonneg_iff.mpr ⟨by rw [hlin2]; exact hq2 x,
            (star_dotProduct_mulVec_im_eq_zero_of_isHermitian h2_herm x).symm⟩⟩⟩

  have hI_closed : IsClosed I := by
    have hset : I =
        (⋂ x : Fin 2 × Fin 4 → ℂ,
          { t : ℝ | 0 ≤ (star x ⬝ᵥ τ.mulVec x).re + t * (star x ⬝ᵥ H₀.mulVec x).re }) ∩
        (⋂ x : Fin 2 × Fin 4 → ℂ,
          { t : ℝ | 0 ≤ (star x ⬝ᵥ (partialTransposeB τ).mulVec x).re +
            t * (star x ⬝ᵥ (partialTransposeB H₀).mulVec x).re }) := by
      ext t; simp [hI_iff]
    rw [hset]
    exact (isClosed_iInter fun x => isClosed_le continuous_const
      (continuous_const.add (continuous_id.mul continuous_const))).inter
      (isClosed_iInter fun x => isClosed_le continuous_const
        (continuous_const.add (continuous_id.mul continuous_const)))

  have hI_bddAbove : BddAbove I := by
    let v := U.mulVec (Pi.single i_neg 1)
    refine ⟨(star v ⬝ᵥ τ.mulVec v).re / (-e i_neg), fun t ht => ?_⟩
    have hq := ((hI_iff t).mp ht).1 v
    rw [hquad_col i_neg] at hq
    have hpos : 0 < -e i_neg := by linarith
    rw [le_div_iff₀ hpos]
    nlinarith

  have hI_bddBelow : BddBelow I := by
    let v := U.mulVec (Pi.single i_pos 1)
    refine ⟨-(star v ⬝ᵥ τ.mulVec v).re / (e i_pos), fun t ht => ?_⟩
    have hq := ((hI_iff t).mp ht).1 v
    rw [hquad_col i_pos] at hq
    rw [div_le_iff₀ hi_pos]
    nlinarith

  -- Interior radius `δ > 0` with `±δ ∈ I`.
  have hstep : ∀ {τ' : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ},
      IsPPT τ' →
      (∀ v, τ'.mulVec v = 0 → H₀.mulVec v = 0) →
      (∀ v, (partialTransposeB τ').mulVec v = 0 → (partialTransposeB H₀).mulVec v = 0) →
      ∃ δ : ℝ, 0 < δ ∧ IsPPT (τ' + (δ : ℂ) • H₀) ∧ IsPPT (τ' - (δ : ℂ) • H₀) := by
    intro τ' hP' hk1' hk2'
    obtain ⟨δ₁, hδ₁, h1_add, h1_sub⟩ :=
      exists_pos_smul_add_sub_posSemidef_of_ker_subset hP'.1 hH₀_herm hk1'
    obtain ⟨δ₂, hδ₂, h2_add, h2_sub⟩ :=
      exists_pos_smul_add_sub_posSemidef_of_ker_subset hP'.2
        (partialTransposeB_isHermitian hH₀_herm) hk2'
    let δ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hconv : ∀ {A B : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} {r : ℝ},
        A.PosSemidef → (A + (r : ℂ) • B).PosSemidef → 0 < r → δ ≤ r →
        (A + (δ : ℂ) • B).PosSemidef := by
      intro A B r hA hAr hr hle
      have hsplit : A + (δ : ℂ) • B =
          (((δ / r : ℝ) : ℂ) • (A + (r : ℂ) • B)) + (((1 - δ / r : ℝ) : ℂ) • A) := by
        have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div,
          Complex.ofReal_sub, Complex.ofReal_one]
        field_simp [hr_ne]; ring
      rw [hsplit]
      have hd0 : 0 ≤ δ / r := div_nonneg (le_of_lt hδ) (le_of_lt hr)
      have hd1 : δ / r ≤ 1 := (div_le_one hr).mpr hle
      exact (hAr.smul (Complex.nonneg_iff.mpr ⟨by simp [hd0], by simp⟩)).add
        (hA.smul (Complex.nonneg_iff.mpr ⟨by simp [sub_nonneg.mpr hd1], by simp⟩))
    refine ⟨δ, hδ, ⟨hconv hP'.1 h1_add hδ₁ (min_le_left _ _), ?_⟩,
      ⟨by
        have hsub_eq : τ' - (δ : ℂ) • H₀ = τ' + (δ : ℂ) • (-H₀) := by ext i j; simp [sub_eq_add_neg]
        have h1_sub' : (τ' + (δ₁ : ℂ) • (-H₀)).PosSemidef := by
          simpa [sub_eq_add_neg] using h1_sub
        rw [hsub_eq]
        exact hconv hP'.1 h1_sub' hδ₁ (min_le_left _ _), ?_⟩⟩
    · rw [partialTransposeB_add, partialTransposeB_smul]
      exact hconv hP'.2 h2_add hδ₂ (min_le_right _ _)
    · rw [partialTransposeB_sub, partialTransposeB_smul]
      have hsub_eq : partialTransposeB τ' - (δ : ℂ) • partialTransposeB H₀ =
          partialTransposeB τ' + (δ : ℂ) • (-partialTransposeB H₀) := by ext i j; simp [sub_eq_add_neg]
      have h2_sub' : (partialTransposeB τ' + (δ₂ : ℂ) • (-partialTransposeB H₀)).PosSemidef := by
        simpa [sub_eq_add_neg] using h2_sub
      rw [hsub_eq]
      exact hconv hP'.2 h2_sub' hδ₂ (min_le_right _ _)

  obtain ⟨δ₀, hδ₀_pos, hδ₀_add, hδ₀_sub⟩ := hstep hPPT hker₁ hker₂
  have hδ₀_in : δ₀ ∈ I := hδ₀_add
  have hnegδ₀_in : -δ₀ ∈ I := by
    change IsPPT (τ + ((-δ₀ : ℝ) : ℂ) • H₀)
    have : τ + ((-δ₀ : ℝ) : ℂ) • H₀ = τ - (δ₀ : ℂ) • H₀ := by ext i j; simp [sub_eq_add_neg]
    rwa [this]

  let t_pos : ℝ := sSup I
  let t_inf : ℝ := sInf I
  let t_neg : ℝ := -t_inf
  have ht_pos_in : t_pos ∈ I := hI_closed.csSup_mem ⟨δ₀, hδ₀_in⟩ hI_bddAbove
  have ht_inf_in : t_inf ∈ I := hI_closed.csInf_mem ⟨-δ₀, hnegδ₀_in⟩ hI_bddBelow
  have ht_pos_gt : 0 < t_pos := lt_of_lt_of_le hδ₀_pos (le_csSup hI_bddAbove hδ₀_in)
  have ht_neg_gt : 0 < t_neg := by
    have : t_inf ≤ -δ₀ := csInf_le hI_bddBelow hnegδ₀_in
    dsimp [t_neg]; linarith

  let τ_pos := τ + (t_pos : ℂ) • H₀
  let τ_neg := τ + (t_inf : ℂ) • H₀
  have hP_pos : IsPPT τ_pos := ht_pos_in
  have hP_neg : IsPPT τ_neg := ht_inf_in

  -- Step 3: Strictly smaller birank sum at both endpoints `τ_pos` and `τ_neg`.
  have hdrop : ∀ (t_end : ℝ) (hP_end : IsPPT (τ + (t_end : ℂ) • H₀)),
      (∀ ε : ℝ, 0 < ε → ¬ (t_end + ε ∈ I ∧ t_end - ε ∈ I)) →
      posEigCount hP_end.1.isHermitian + posEigCount hP_end.2.isHermitian <
        posEigCount hPPT.1.isHermitian + posEigCount hPPT.2.isHermitian := by
    intro t_end hP_end hnot_int
    have hle1 : LinearMap.ker τ.mulVecLin ≤ LinearMap.ker (τ + (t_end : ℂ) • H₀).mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, hv, hker₁ v hv, smul_zero, add_zero]
    have hle2 : LinearMap.ker (partialTransposeB τ).mulVecLin ≤
        LinearMap.ker (partialTransposeB (τ + (t_end : ℂ) • H₀)).mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      rw [partialTransposeB_add, partialTransposeB_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
        hv, hker₂ v hv, smul_zero, add_zero]
    have hfr1 := Submodule.finrank_mono hle1
    have hfr2 := Submodule.finrank_mono hle2
    have hsum1 := finrank_ker_add_posEigCount hPPT.1
    have hsum1' := finrank_ker_add_posEigCount hP_end.1
    have hsum2 := finrank_ker_add_posEigCount hPPT.2
    have hsum2' := finrank_ker_add_posEigCount hP_end.2
    have hpe1 : posEigCount hP_end.1.isHermitian ≤ posEigCount hPPT.1.isHermitian := by omega
    have hpe2 : posEigCount hP_end.2.isHermitian ≤ posEigCount hPPT.2.isHermitian := by omega
    by_contra hnot_lt
    have heq_tot : posEigCount hP_end.1.isHermitian + posEigCount hP_end.2.isHermitian =
        posEigCount hPPT.1.isHermitian + posEigCount hPPT.2.isHermitian := by omega
    have hfr_eq1 : Module.finrank ℂ (LinearMap.ker τ.mulVecLin) =
        Module.finrank ℂ (LinearMap.ker (τ + (t_end : ℂ) • H₀).mulVecLin) := by omega
    have hfr_eq2 : Module.finrank ℂ (LinearMap.ker (partialTransposeB τ).mulVecLin) =
        Module.finrank ℂ (LinearMap.ker (partialTransposeB (τ + (t_end : ℂ) • H₀)).mulVecLin) := by omega
    have hker_eq1 := Submodule.eq_of_le_of_finrank_eq hle1 hfr_eq1
    have hker_eq2 := Submodule.eq_of_le_of_finrank_eq hle2 hfr_eq2
    obtain ⟨ε, hε, hadd_e, hsub_e⟩ := hstep hP_end
      (fun v hv => hker₁ v (by
        have hmem : v ∈ LinearMap.ker (τ + (t_end : ℂ) • H₀).mulVecLin := hv
        rw [← hker_eq1] at hmem; exact hmem))
      (fun v hv => hker₂ v (by
        have hmem : v ∈ LinearMap.ker (partialTransposeB (τ + (t_end : ℂ) • H₀)).mulVecLin := hv
        rw [← hker_eq2] at hmem; exact hmem))
    apply hnot_int ε hε
    constructor
    · change IsPPT (τ + ((t_end + ε : ℝ) : ℂ) • H₀)
      have : τ + ((t_end + ε : ℝ) : ℂ) • H₀ = (τ + (t_end : ℂ) • H₀) + (ε : ℂ) • H₀ := by
        ext i j; simp [Complex.ofReal_add]; ring
      rwa [this]
    · change IsPPT (τ + ((t_end - ε : ℝ) : ℂ) • H₀)
      have : τ + ((t_end - ε : ℝ) : ℂ) • H₀ = (τ + (t_end : ℂ) • H₀) - (ε : ℂ) • H₀ := by
        ext i j; simp [Complex.ofReal_sub]; ring
      rwa [this]

  have hlt_pos : posEigCount hP_pos.1.isHermitian + posEigCount hP_pos.2.isHermitian <
      posEigCount hPPT.1.isHermitian + posEigCount hPPT.2.isHermitian :=
    hdrop t_pos hP_pos fun ε hε hboth => by
      have := le_csSup hI_bddAbove hboth.1
      dsimp [t_pos] at this; linarith
  have hlt_neg : posEigCount hP_neg.1.isHermitian + posEigCount hP_neg.2.isHermitian <
      posEigCount hPPT.1.isHermitian + posEigCount hPPT.2.isHermitian :=
    hdrop t_inf hP_neg fun ε hε hboth => by
      have := csInf_le hI_bddBelow hboth.2
      dsimp [t_inf] at this; linarith

  let denom : ℝ := t_pos + t_neg
  have hdenom_pos : 0 < denom := add_pos ht_pos_gt ht_neg_gt
  refine ⟨τ_pos, τ_neg, t_neg / denom, t_pos / denom,
    div_pos ht_neg_gt hdenom_pos, div_pos ht_pos_gt hdenom_pos, hP_pos, hP_neg, ?_, hlt_pos, hlt_neg⟩
  have hdenom_ne : ((t_pos : ℂ) + -(t_inf : ℂ)) ≠ 0 := by
    exact_mod_cast (show t_pos + -t_inf ≠ 0 from ne_of_gt hdenom_pos)
  ext i j
  simp only [τ_pos, τ_neg, denom, t_neg, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_neg]
  field_simp [hdenom_ne]
  ring

/-- **Extremal-Birank `{(5, 5), (5, 6), (6, 5)}` Reduction for `2 ⊗ 4` Schur-Graph Dilations**:
to prove `InSchmidtCone 2 (schurGraphDilate D τ)` for *all* `τ ∈ PPT(2, 4)`, it suffices to prove
it for entangled `τ ∈ PPT(2, 4)` of extremal birank `(5, 5)`, `(5, 6)`, or `(6, 5)` (i.e.
`¬ HasOperatorRankAtMost 4 τ`, `¬ HasOperatorRankAtMost 4 (partialTransposeB τ)`,
`HasOperatorRankAtMost 6 τ`, `HasOperatorRankAtMost 6 (partialTransposeB τ)`, and
`HasOperatorRankAtMost 5 τ ∨ HasOperatorRankAtMost 5 (partialTransposeB τ)`). -/
theorem inSchmidtCone_two_schurGraphDilate_of_extremal_biranks
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    (hext : ∀ τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      IsPPT τ → ¬ IsSeparable τ →
      ¬ HasOperatorRankAtMost 4 τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      HasOperatorRankAtMost 6 τ → HasOperatorRankAtMost 6 (partialTransposeB τ) →
      (HasOperatorRankAtMost 5 τ ∨ HasOperatorRankAtMost 5 (partialTransposeB τ)) →
      InSchmidtCone 2 (schurGraphDilate D τ)) :
    ∀ τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      IsPPT τ → InSchmidtCone 2 (schurGraphDilate D τ) := by
  -- Strong induction on the birank sum `N = posEigCount τ + posEigCount (partialTransposeB τ)`.
  suffices hN : ∀ N : ℕ, ∀ τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
      ∀ hPPT : IsPPT τ,
        posEigCount hPPT.1.isHermitian + posEigCount hPPT.2.isHermitian ≤ N →
        InSchmidtCone 2 (schurGraphDilate D τ) by
    intro τ hPPT
    exact hN _ τ hPPT (Nat.le_refl _)
  intro N
  induction N with
  | zero =>
    intro τ hPPT hle
    have hk0 : posEigCount hPPT.1.isHermitian ≤ 4 := by omega
    have hsep : IsSeparable τ :=
      isSeparable_of_isPPT_twoByFour_of_rank_or_ptRank_le_four hPPT
        (Or.inl (hasOperatorRankAtMost_of_posEigCount_le hPPT.1 hk0))
    exact inSchmidtCone_two_schurGraphDilate_of_isSeparable D hsep
  | succ n ih =>
    intro τ hPPT hle
    by_cases hsep : IsSeparable τ
    · exact inSchmidtCone_two_schurGraphDilate_of_isSeparable D hsep
    by_cases hr4 : HasOperatorRankAtMost 4 τ
    · exact inSchmidtCone_two_schurGraphDilate_of_isSeparable D
        (isSeparable_of_isPPT_twoByFour_of_rank_or_ptRank_le_four hPPT (Or.inl hr4))
    by_cases hpt4 : HasOperatorRankAtMost 4 (partialTransposeB τ)
    · exact inSchmidtCone_two_schurGraphDilate_of_isSeparable D
        (isSeparable_of_isPPT_twoByFour_of_rank_or_ptRank_le_four hPPT (Or.inr hpt4))
    have hk_ge5 : 5 ≤ posEigCount hPPT.1.isHermitian := by
      by_contra hlt
      exact hr4 (hasOperatorRankAtMost_of_posEigCount_le hPPT.1 (by omega))
    have hl_ge5 : 5 ≤ posEigCount hPPT.2.isHermitian := by
      by_contra hlt
      exact hpt4 (hasOperatorRankAtMost_of_posEigCount_le hPPT.2 (by omega))
    by_cases h66 : 66 ≤ (posEigCount hPPT.1.isHermitian) ^ 2 +
        (posEigCount hPPT.2.isHermitian) ^ 2
    · obtain ⟨H₀, hH₀_ne, hH₀_herm, htr, hk1, hk2⟩ :=
        exists_traceless_ppt_perturbation_of_sq_sum_ge_66 hPPT h66
      obtain ⟨τ_pos, τ_neg, w_pos, w_neg, hw_pos, hw_neg, hP_pos, hP_neg, hsplit, hlt_pos, hlt_neg⟩ :=
        exists_ppt_segment_split_of_traceless_perturbation hPPT hH₀_ne hH₀_herm htr hk1 hk2
      have hcone_pos := ih τ_pos hP_pos (by omega)
      have hcone_neg := ih τ_neg hP_neg (by omega)
      rw [hsplit, schurGraphDilate_add]
      have hs1 : schurGraphDilate D ((w_pos : ℂ) • τ_pos) =
          (w_pos : ℂ) • schurGraphDilate D τ_pos := by simp [schurGraphDilate]
      have hs2 : schurGraphDilate D ((w_neg : ℂ) • τ_neg) =
          (w_neg : ℂ) • schurGraphDilate D τ_neg := by simp [schurGraphDilate]
      rw [hs1, hs2]
      exact inSchmidtCone_add (inSchmidtCone_smul_of_nonneg (le_of_lt hw_pos) hcone_pos)
        (inSchmidtCone_smul_of_nonneg (le_of_lt hw_neg) hcone_neg)
    · -- `k ≥ 5`, `l ≥ 5`, and `k² + l² < 66` forces `(k, l) ∈ {(5, 5), (5, 6), (6, 5)}`!
      have hk_le6 : posEigCount hPPT.1.isHermitian ≤ 6 := by nlinarith
      have hl_le6 : posEigCount hPPT.2.isHermitian ≤ 6 := by nlinarith
      have hk5_or_l5 : posEigCount hPPT.1.isHermitian ≤ 5 ∨ posEigCount hPPT.2.isHermitian ≤ 5 := by
        by_contra hboth; push Not at hboth
        nlinarith
      exact hext τ hPPT hsep hr4 hpt4
        (hasOperatorRankAtMost_of_posEigCount_le hPPT.1 hk_le6)
        (hasOperatorRankAtMost_of_posEigCount_le hPPT.2 hl_le6)
        (hk5_or_l5.imp (hasOperatorRankAtMost_of_posEigCount_le hPPT.1)
          (hasOperatorRankAtMost_of_posEigCount_le hPPT.2))

/-! ### Section 3: `GL_d(ℂ) × GL_n(ℂ)` covariance of `schurGraphDilate` and KCKL canonical form -/

/-- Congruence `M * Q * Mᴴ` preserves `HasOperatorRankAtMost r`. -/
theorem hasOperatorRankAtMost_mul_mul_conjTranspose {α β : Type*} [Fintype α]
    {r : ℕ} (M : Matrix β α ℂ) {Q : Matrix α α ℂ} (hQ : HasOperatorRankAtMost r Q) :
    HasOperatorRankAtMost r (M * Q * Mᴴ) := by
  rcases hQ with ⟨u, v, huv⟩
  refine ⟨fun a => M.mulVec (u a), fun a => M.mulVec (v a), fun p q => ?_⟩
  calc (M * Q * Mᴴ) p q
      = ∑ y : α, ∑ x : α, M p x * (∑ a : Fin r, u a x * star (v a y)) * star (M q y) := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, huv, Finset.sum_mul]
    _ = ∑ y : α, ∑ a : Fin r, ∑ x : α, (M p x * u a x) * (star (M q y) * star (v a y)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ a : Fin r, ∑ y : α, ∑ x : α, (M p x * u a x) * (star (M q y) * star (v a y)) :=
          Finset.sum_comm
    _ = ∑ a : Fin r, (M.mulVec (u a)) p * star ((M.mulVec (v a)) q) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul']

/-- `localCongruence A B` preserves `HasOperatorRankAtMost r`. -/
theorem hasOperatorRankAtMost_localCongruence {m₁ m₂ n₁ n₂ : Type*}
    [Fintype m₁] [Fintype n₁] {r : ℕ}
    (A : Matrix m₂ m₁ ℂ) (B : Matrix n₂ n₁ ℂ)
    {ρ : Matrix (m₁ × n₁) (m₁ × n₁) ℂ} (hρ : HasOperatorRankAtMost r ρ) :
    HasOperatorRankAtMost r (localCongruence A B ρ) :=
  hasOperatorRankAtMost_mul_mul_conjTranspose (kroneckerMap A B) hρ

/-- Right Bob invertible local congruence commutes with `schurGraphMatrix`:
when `R * S = 1`, `G_D (1 ⊗ R) = (1 ⊗ R) G_{i ↦ Rᴴ D_i Sᴴ}`. -/
theorem schurGraphMatrix_mul_kroneckerMap_right {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) {R S : Matrix n n ℂ} (hRS : R * S = 1) :
    schurGraphMatrix D * kroneckerMap (1 : Matrix (Fin d) (Fin d) ℂ) R =
      kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) R *
        schurGraphMatrix (fun i => Rᴴ * D i * Sᴴ) := by
  ext ⟨p, b⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Fin.lastCases ?_ (fun i => ?_) p
  · simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_last, kroneckerMap_apply,
      Matrix.one_apply]
    have hL : (∑ x : Fin d, ∑ y : n,
        -(D x)ᴴ b y * ((if x = j then (1 : ℂ) else 0) * R y c)) = -((D j)ᴴ * R) b c := by
      rw [Finset.sum_eq_single j]
      · simp [Matrix.mul_apply]
      · intro x _ hxj; simp [hxj]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hR : (∑ x : Fin (d + 1), ∑ y : n,
        ((if Fin.last d = x then (1 : ℂ) else 0) * R b y) *
          Fin.lastCases (-(Rᴴ * D j * Sᴴ)ᴴ y c)
            (fun p' => if p' = j ∧ y = c then (1 : ℂ) else 0) x) =
        -(R * (Rᴴ * D j * Sᴴ)ᴴ) b c := by
      let M_j : Matrix n n ℂ := (Rᴴ * D j * Sᴴ)ᴴ
      change (∑ x : Fin (d + 1), ∑ y : n,
        ((if Fin.last d = x then (1 : ℂ) else 0) * R b y) *
          Fin.lastCases (-M_j y c)
            (fun p' => if p' = j ∧ y = c then (1 : ℂ) else 0) x) = -(R * M_j) b c
      rw [Finset.sum_eq_single (Fin.last d)]
      · simp [Matrix.mul_apply]
      · intro x _ hxl; simp [hxl.symm]
      · intro h; exact absurd (Finset.mem_univ (Fin.last d)) h
    rw [hL, hR]
    have hconj : R * (Rᴴ * D j * Sᴴ)ᴴ = (D j)ᴴ * R := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose]
      calc R * (S * ((D j)ᴴ * R))
          = (R * S) * ((D j)ᴴ * R) := by simp only [Matrix.mul_assoc]
        _ = (D j)ᴴ * R := by rw [hRS, Matrix.one_mul]
    rw [hconj]
  · simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_castSucc, kroneckerMap_apply,
      Matrix.one_apply]
    have hL : (∑ x : Fin d, ∑ y : n,
        (if i = x ∧ b = y then (1 : ℂ) else 0) *
          ((if x = j then (1 : ℂ) else 0) * R y c)) =
        if i = j then R b c else 0 := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single b]
        · by_cases hij : i = j <;> simp [hij]
        · intro y _ hyb; simp [hyb.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro x _ hxi; simp [hxi.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hR : (∑ x : Fin (d + 1), ∑ y : n,
        ((if i.castSucc = x then (1 : ℂ) else 0) * R b y) *
          Fin.lastCases (-(Rᴴ * D j * Sᴴ)ᴴ y c)
            (fun p' => if p' = j ∧ y = c then (1 : ℂ) else 0) x) =
        if i = j then R b c else 0 := by
      rw [Finset.sum_eq_single i.castSucc]
      · simp only [↓reduceIte, one_mul, Fin.lastCases_castSucc]
        rw [Finset.sum_eq_single c]
        · by_cases hij : i = j <;> simp [hij]
        · intro y _ hyc; simp [hyc]
        · intro h; exact absurd (Finset.mem_univ c) h
      · intro x _ hxi; simp [hxi.symm]
      · intro h; exact absurd (Finset.mem_univ i.castSucc) h
    rw [hL, hR]

/-- Right Bob congruence identity for `schurGraphDilate`: when `R * S = 1`,
`schurGraphDilate D (localCongruence 1 R τ) = localCongruence 1 R (schurGraphDilate (i ↦ Rᴴ D_i Sᴴ) τ)`. -/
theorem schurGraphDilate_localCongruence_right {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) {R S : Matrix n n ℂ} (hRS : R * S = 1)
    (τ : Matrix (Fin d × n) (Fin d × n) ℂ) :
    schurGraphDilate D (localCongruence (1 : Matrix (Fin d) (Fin d) ℂ) R τ) =
      localCongruence (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) R
        (schurGraphDilate (fun i => Rᴴ * D i * Sᴴ) τ) := by
  unfold schurGraphDilate localCongruence
  have hG := schurGraphMatrix_mul_kroneckerMap_right D hRS
  calc schurGraphMatrix D *
          (kroneckerMap (1 : Matrix (Fin d) (Fin d) ℂ) R * τ *
            (kroneckerMap (1 : Matrix (Fin d) (Fin d) ℂ) R)ᴴ) *
          (schurGraphMatrix D)ᴴ
      = (schurGraphMatrix D * kroneckerMap (1 : Matrix (Fin d) (Fin d) ℂ) R) * τ *
          (schurGraphMatrix D * kroneckerMap (1 : Matrix (Fin d) (Fin d) ℂ) R)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = (kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) R *
          schurGraphMatrix (fun i => Rᴴ * D i * Sᴴ)) * τ *
          (kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) R *
            schurGraphMatrix (fun i => Rᴴ * D i * Sᴴ))ᴴ := by
        rw [hG]
    _ = kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) R *
          (schurGraphMatrix (fun i => Rᴴ * D i * Sᴴ) * τ *
            (schurGraphMatrix (fun i => Rᴴ * D i * Sᴴ))ᴴ) *
          (kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) R)ᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]

/-- `InSchmidtCone k` equivalence under invertible Bob congruence on `schurGraphDilate`. -/
theorem inSchmidtCone_schurGraphDilate_localCongruence_right_iff {d k : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) {R S : Matrix n n ℂ}
    (hRS : R * S = 1) (hSR : S * R = 1)
    (τ : Matrix (Fin d × n) (Fin d × n) ℂ) :
    InSchmidtCone k (schurGraphDilate D (localCongruence (1 : Matrix (Fin d) (Fin d) ℂ) R τ)) ↔
      InSchmidtCone k (schurGraphDilate (fun i => Rᴴ * D i * Sᴴ) τ) := by
  rw [schurGraphDilate_localCongruence_right D hRS τ]
  constructor
  · intro h
    have h1 := inSchmidtCone_localCongruence (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) S h
    have hinv : localCongruence (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) S
        (localCongruence (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) R
          (schurGraphDilate (fun i => Rᴴ * D i * Sᴴ) τ)) =
        schurGraphDilate (fun i => Rᴴ * D i * Sᴴ) τ := by
      unfold localCongruence
      have hK : kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) S *
          kroneckerMap (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) R = 1 := by
        rw [kroneckerMap_mul, Matrix.mul_one, hSR, kroneckerMap_one]
      calc kroneckerMap 1 S *
              (kroneckerMap 1 R * schurGraphDilate (fun i => Rᴴ * D i * Sᴴ) τ * (kroneckerMap 1 R)ᴴ) *
              (kroneckerMap 1 S)ᴴ
          = (kroneckerMap 1 S * kroneckerMap 1 R) *
              schurGraphDilate (fun i => Rᴴ * D i * Sᴴ) τ *
              (kroneckerMap 1 S * kroneckerMap 1 R)ᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = schurGraphDilate (fun i => Rᴴ * D i * Sᴴ) τ := by
            rw [hK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rwa [hinv] at h1
  · exact inSchmidtCone_localCongruence (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) R

/-- Block-diagonal lift `diag(A, 1) ∈ M_{d+1}(ℂ)` of an Alice matrix `A ∈ M_d(ℂ)`. -/
def liftAliceGraph {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  fun p q =>
    Fin.lastCases (Fin.lastCases (1 : ℂ) (fun _ => 0) q)
      (fun i => Fin.lastCases (0 : ℂ) (fun j => A i j) q) p

theorem liftAliceGraph_one {d : ℕ} :
    liftAliceGraph (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext p q
  refine Fin.lastCases ?_ (fun i => ?_) p <;> refine Fin.lastCases ?_ (fun j => ?_) q
  · simp [liftAliceGraph]
  · simp [liftAliceGraph, (Fin.castSucc_ne_last j).symm]
  · simp [liftAliceGraph, Fin.castSucc_ne_last i]
  · simp [liftAliceGraph, Matrix.one_apply]

theorem liftAliceGraph_mul {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    liftAliceGraph (A * B) = liftAliceGraph A * liftAliceGraph B := by
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i => ?_) p <;> refine Fin.lastCases ?_ (fun j => ?_) q <;>
    simp [liftAliceGraph, Matrix.mul_apply]

/-- Left Alice congruence commutes with `schurGraphMatrix`:
`G_D (A ⊗ 1) = (liftAliceGraph A ⊗ 1) G_{j ↦ ∑ i, star (A i j) • D_i}`. -/
theorem schurGraphMatrix_mul_kroneckerMap_left {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    schurGraphMatrix D * kroneckerMap A (1 : Matrix n n ℂ) =
      kroneckerMap (liftAliceGraph A) (1 : Matrix n n ℂ) *
        schurGraphMatrix (fun j => ∑ i : Fin d, star (A i j) • D i) := by
  ext ⟨p, b⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Fin.lastCases ?_ (fun i => ?_) p
  · simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_last, kroneckerMap_apply,
      Matrix.one_apply]
    have hL : (∑ x : Fin d, ∑ y : n,
        -(D x)ᴴ b y * (A x j * if y = c then (1 : ℂ) else 0)) =
        -(∑ x : Fin d, A x j * (D x)ᴴ b c) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single c]
      · simp [mul_comm]
      · intro y _ hyc; simp [hyc]
      · intro h; exact absurd (Finset.mem_univ c) h
    have hR : (∑ x : Fin (d + 1), ∑ y : n,
        (liftAliceGraph A (Fin.last d) x * if b = y then (1 : ℂ) else 0) *
          Fin.lastCases (-(∑ i : Fin d, star (A i j) • D i)ᴴ y c)
            (fun p' => if p' = j ∧ y = c then (1 : ℂ) else 0) x) =
        -(∑ x : Fin d, A x j * (D x)ᴴ b c) := by
      rw [Finset.sum_eq_single (Fin.last d)]
      · rw [Finset.sum_eq_single b]
        · simp [liftAliceGraph, Matrix.sum_apply, Matrix.smul_apply, mul_comm]
        · intro y _ hyb; simp [hyb.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro x _ hxl
        rcases Fin.eq_castSucc_or_eq_last x with ⟨k, rfl⟩ | rfl
        · simp [liftAliceGraph]
        · exact absurd rfl hxl
      · intro h; exact absurd (Finset.mem_univ (Fin.last d)) h
    rw [hL, hR]
  · simp only [schurGraphMatrix, Matrix.of_apply, Fin.lastCases_castSucc, kroneckerMap_apply,
      Matrix.one_apply]
    have hL : (∑ x : Fin d, ∑ y : n,
        (if i = x ∧ b = y then (1 : ℂ) else 0) * (A x j * if y = c then (1 : ℂ) else 0)) =
        if b = c then A i j else 0 := by
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single b]
        · by_cases hbc : b = c <;> simp [hbc]
        · intro y _ hyb; simp [hyb.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro x _ hxi; simp [hxi.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hR : (∑ x : Fin (d + 1), ∑ y : n,
        (liftAliceGraph A i.castSucc x * if b = y then (1 : ℂ) else 0) *
          Fin.lastCases (-(∑ k : Fin d, star (A k j) • D k)ᴴ y c)
            (fun p' => if p' = j ∧ y = c then (1 : ℂ) else 0) x) =
        if b = c then A i j else 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      have hlast : (∑ y : n,
          (liftAliceGraph A i.castSucc (Fin.last d) * if b = y then (1 : ℂ) else 0) *
            (-(∑ k : Fin d, star (A k j) • D k)ᴴ y c)) = 0 := by
        simp [liftAliceGraph]
      rw [hlast, add_zero, Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single b]
        · by_cases hbc : b = c <;> simp [liftAliceGraph, hbc]
        · intro y _ hyb; simp [hyb.symm]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro k _ hkj
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [hkj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hL, hR]

/-- Left Alice congruence identity for `schurGraphDilate`. -/
theorem schurGraphDilate_localCongruence_left {d : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) (A : Matrix (Fin d) (Fin d) ℂ)
    (τ : Matrix (Fin d × n) (Fin d × n) ℂ) :
    schurGraphDilate D (localCongruence A (1 : Matrix n n ℂ) τ) =
      localCongruence (liftAliceGraph A) (1 : Matrix n n ℂ)
        (schurGraphDilate (fun j => ∑ i : Fin d, star (A i j) • D i) τ) := by
  unfold schurGraphDilate localCongruence
  have hG := schurGraphMatrix_mul_kroneckerMap_left D A
  calc schurGraphMatrix D *
          (kroneckerMap A (1 : Matrix n n ℂ) * τ *
            (kroneckerMap A (1 : Matrix n n ℂ))ᴴ) *
          (schurGraphMatrix D)ᴴ
      = (schurGraphMatrix D * kroneckerMap A (1 : Matrix n n ℂ)) * τ *
          (schurGraphMatrix D * kroneckerMap A (1 : Matrix n n ℂ))ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (kroneckerMap (liftAliceGraph A) (1 : Matrix n n ℂ) *
          schurGraphMatrix (fun j => ∑ i : Fin d, star (A i j) • D i)) * τ *
          (kroneckerMap (liftAliceGraph A) (1 : Matrix n n ℂ) *
            schurGraphMatrix (fun j => ∑ i : Fin d, star (A i j) • D i))ᴴ := by
        rw [hG]
    _ = kroneckerMap (liftAliceGraph A) (1 : Matrix n n ℂ) *
          (schurGraphMatrix (fun j => ∑ i : Fin d, star (A i j) • D i) * τ *
            (schurGraphMatrix (fun j => ∑ i : Fin d, star (A i j) • D i))ᴴ) *
          (kroneckerMap (liftAliceGraph A) (1 : Matrix n n ℂ))ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- `InSchmidtCone k` equivalence under invertible Alice congruence on `schurGraphDilate`. -/
theorem inSchmidtCone_schurGraphDilate_localCongruence_left_iff {d k : ℕ} {n : Type*}
    [Fintype n] [DecidableEq n]
    (D : Fin d → Matrix n n ℂ) {A A_inv : Matrix (Fin d) (Fin d) ℂ}
    (hL : A_inv * A = 1)
    (τ : Matrix (Fin d × n) (Fin d × n) ℂ) :
    InSchmidtCone k (schurGraphDilate D (localCongruence A (1 : Matrix n n ℂ) τ)) ↔
      InSchmidtCone k (schurGraphDilate (fun j => ∑ i : Fin d, star (A i j) • D i) τ) := by
  rw [schurGraphDilate_localCongruence_left D A τ]
  constructor
  · intro h
    have h1 := inSchmidtCone_localCongruence (liftAliceGraph A_inv) (1 : Matrix n n ℂ) h
    have hinv : localCongruence (liftAliceGraph A_inv) (1 : Matrix n n ℂ)
        (localCongruence (liftAliceGraph A) (1 : Matrix n n ℂ)
          (schurGraphDilate (fun j => ∑ i : Fin d, star (A i j) • D i) τ)) =
        schurGraphDilate (fun j => ∑ i : Fin d, star (A i j) • D i) τ := by
      unfold localCongruence
      have hK : kroneckerMap (liftAliceGraph A_inv) (1 : Matrix n n ℂ) *
          kroneckerMap (liftAliceGraph A) (1 : Matrix n n ℂ) = 1 := by
        rw [kroneckerMap_mul, ← liftAliceGraph_mul, hL, liftAliceGraph_one, Matrix.mul_one,
          kroneckerMap_one]
      calc kroneckerMap (liftAliceGraph A_inv) 1 *
              (kroneckerMap (liftAliceGraph A) 1 *
                schurGraphDilate (fun j => ∑ i : Fin d, star (A i j) • D i) τ *
                (kroneckerMap (liftAliceGraph A) 1)ᴴ) *
              (kroneckerMap (liftAliceGraph A_inv) 1)ᴴ
          = (kroneckerMap (liftAliceGraph A_inv) 1 * kroneckerMap (liftAliceGraph A) 1) *
              schurGraphDilate (fun j => ∑ i : Fin d, star (A i j) • D i) τ *
              (kroneckerMap (liftAliceGraph A_inv) 1 * kroneckerMap (liftAliceGraph A) 1)ᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = schurGraphDilate (fun j => ∑ i : Fin d, star (A i j) • D i) τ := by
            rw [hK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rwa [hinv] at h1
  · exact inSchmidtCone_localCongruence (liftAliceGraph A) (1 : Matrix n n ℂ)

/-! ### Section 3b: Kraus–Cirac–Karnas–Lewenstein canonical form and canonical graph witness identities -/

/-- `(i, j)` Bob `4 × 4` block of a `2 ⊗ 4` operator `τ`. -/
def bobBlock24 (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) (i j : Fin 2) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun b c => τ (i, b) (j, c)

/-- KCKL Schur-complement PSD residual `Λ = τ₀₀ - τ₀₁ τ₀₁ᴴ` of a canonical `2 ⊗ 4` operator. -/
def kcklLambda (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  bobBlock24 τ 0 0 - bobBlock24 τ 0 1 * (bobBlock24 τ 0 1)ᴴ

/-- KCKL partial-transpose Schur-complement PSD residual `Δ = τ₀₀ - τ₀₁ᴴ τ₀₁ = B Bᴴ - Bᴴ B + Λ`. -/
def kcklDelta (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  bobBlock24 τ 0 0 - (bobBlock24 τ 0 1)ᴴ * bobBlock24 τ 0 1

theorem kcklDelta_eq_commutator_add_lambda (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) :
    kcklDelta τ =
      bobBlock24 τ 0 1 * (bobBlock24 τ 0 1)ᴴ - (bobBlock24 τ 0 1)ᴴ * bobBlock24 τ 0 1 +
        kcklLambda τ := by
  unfold kcklDelta kcklLambda
  abel

/-- Kraus–Cirac–Karnas–Lewenstein canonical form predicate on `2 ⊗ 4`:
`(1, 1)` Bob block equals `I_4`, with both `Λ = τ₀₀ - B Bᴴ` and `Δ = B Bᴴ - Bᴴ B + Λ` PSD. -/
def IsKCKLCanonical (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ) : Prop :=
  bobBlock24 τ 1 1 = 1 ∧ (kcklLambda τ).PosSemidef ∧ (kcklDelta τ).PosSemidef

private lemma bobBlock24_ten_eq_conjTranspose_of_isHermitian
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hH : τ.IsHermitian) :
    bobBlock24 τ 1 0 = (bobBlock24 τ 0 1)ᴴ := by
  ext b c
  have h := congr_fun (congr_fun hH.eq (1, b)) (0, c)
  simpa [bobBlock24, Matrix.conjTranspose_apply] using h.symm

private lemma bobBlock24_diag_isHermitian_of_isHermitian
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hH : τ.IsHermitian) (i : Fin 2) :
    (bobBlock24 τ i i).IsHermitian := by
  ext b c
  have h := congr_fun (congr_fun hH.eq (i, b)) (i, c)
  simpa [bobBlock24, Matrix.conjTranspose_apply] using h

/-- Every `τ ∈ PPT(2, 4)` with `bobBlock24 τ 1 1 = 1` automatically satisfies `IsKCKLCanonical τ`. -/
theorem isKCKLCanonical_of_isPPT_bobBlock_one
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (hPPT : IsPPT τ)
    (h11 : bobBlock24 τ 1 1 = 1) :
    IsKCKLCanonical τ := by
  let A := bobBlock24 τ 0 0
  let B := bobBlock24 τ 0 1
  have hA_herm : A.IsHermitian := bobBlock24_diag_isHermitian_of_isHermitian hPPT.1.isHermitian 0
  have h10 : bobBlock24 τ 1 0 = Bᴴ := bobBlock24_ten_eq_conjTranspose_of_isHermitian hPPT.1.isHermitian
  have hΛ_herm : (kcklLambda τ).IsHermitian := by
    unfold kcklLambda
    exact hA_herm.sub (Matrix.posSemidef_self_mul_conjTranspose B).isHermitian
  have hΔ_herm : (kcklDelta τ).IsHermitian := by
    unfold kcklDelta
    exact hA_herm.sub (Matrix.posSemidef_conjTranspose_mul_self B).isHermitian
  refine ⟨h11, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hΛ_herm, fun x => ?_⟩
    let v : Fin 2 × Fin 4 → ℂ := fun p => if p.1 = 0 then x p.2 else -(Bᴴ.mulVec x) p.2
    have hmul0 : ∀ b : Fin 4, (τ.mulVec v) (0, b) = ((kcklLambda τ).mulVec x) b := by
      intro b
      have hLHS : (τ.mulVec v) (0, b) = (A.mulVec x + B.mulVec (-(Bᴴ.mulVec x))) b := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, v, A, B,
          bobBlock24]
      rw [hLHS, Matrix.mulVec_neg, ← sub_eq_add_neg, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec]
      rfl
    have hmul1 : ∀ b : Fin 4, (τ.mulVec v) (1, b) = 0 := by
      intro b
      have h_b10 : ∀ c, τ (1, b) (0, c) = Bᴴ b c := fun c => congr_fun (congr_fun h10 b) c
      have h_b11 : ∀ c, τ (1, b) (1, c) = (1 : Matrix (Fin 4) (Fin 4) ℂ) b c :=
        fun c => congr_fun (congr_fun h11 b) c
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, v,
        ↓reduceIte, ( by decide : ¬ (1 : Fin 2) = 0 ), h_b10, h_b11, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      change (Bᴴ.mulVec x) b + -(Bᴴ.mulVec x) b = 0
      ring
    have hquad : star v ⬝ᵥ τ.mulVec v = star x ⬝ᵥ (kcklLambda τ).mulVec x := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hmul0, hmul1, mul_zero,
        Finset.sum_const_zero, add_zero, v, ↓reduceIte, Pi.star_apply]
    rw [← hquad]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPPT.1).2 v
  · have hptA : (partialTransposeA τ).PosSemidef := ((isPPT_iff_partialTransposeA τ).mp hPPT).2
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hΔ_herm, fun x => ?_⟩
    let w : Fin 2 × Fin 4 → ℂ := fun p => if p.1 = 0 then x p.2 else -(B.mulVec x) p.2
    have hmul0 : ∀ b : Fin 4, ((partialTransposeA τ).mulVec w) (0, b) = ((kcklDelta τ).mulVec x) b := by
      intro b
      have h_10 : ∀ c, τ (1, b) (0, c) = Bᴴ b c := fun c => congr_fun (congr_fun h10 b) c
      have hLHS : ((partialTransposeA τ).mulVec w) (0, b) =
          (A.mulVec x + Bᴴ.mulVec (-(B.mulVec x))) b := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, w,
          partialTransposeA, A, bobBlock24, h_10]
      rw [hLHS, Matrix.mulVec_neg, ← sub_eq_add_neg, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec]
      rfl
    have hmul1 : ∀ b : Fin 4, ((partialTransposeA τ).mulVec w) (1, b) = 0 := by
      intro b
      have h_11 : ∀ c, τ (1, b) (1, c) = (1 : Matrix (Fin 4) (Fin 4) ℂ) b c :=
        fun c => congr_fun (congr_fun h11 b) c
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, w,
        partialTransposeA, ↓reduceIte, ( by decide : ¬ (1 : Fin 2) = 0 ), h_11, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      change (B.mulVec x) b + -(B.mulVec x) b = 0
      ring
    have hquad : star w ⬝ᵥ (partialTransposeA τ).mulVec w = star x ⬝ᵥ (kcklDelta τ).mulVec x := by
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, hmul0, hmul1, mul_zero,
        Finset.sum_const_zero, add_zero, w, ↓reduceIte, Pi.star_apply]
    rw [← hquad]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hptA).2 w

/-- **Kraus–Cirac–Karnas–Lewenstein Canonical Congruence Theorem (`2 ⊗ 4`)**:
every entangled `τ ∈ PPT(2, 4)` (`IsPPT τ`, `¬ IsSeparable τ`) admits invertible Hermitian Bob
scaling matrices `R, S ∈ M_4(ℂ)` (`R * S = 1`, `S * R = 1`) such that
`τ_c := localCongruence 1 R τ` satisfies `IsPPT τ_c`, `¬ IsSeparable τ_c`, `IsKCKLCanonical τ_c`,
and preserves both `HasOperatorRankAtMost r` and `HasOperatorRankAtMost r ∘ partialTransposeB`
for all `r : ℕ`. -/
theorem exists_kckl_canonical_congruence
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hPPT : IsPPT τ) (hnot_sep : ¬ IsSeparable τ) :
    ∃ R S : Matrix (Fin 4) (Fin 4) ℂ,
      R.IsHermitian ∧ S.IsHermitian ∧ R * S = 1 ∧ S * R = 1 ∧
      let τ_c := localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) R τ
      IsPPT τ_c ∧ ¬ IsSeparable τ_c ∧ IsKCKLCanonical τ_c ∧
      (∀ r : ℕ, HasOperatorRankAtMost r τ_c ↔ HasOperatorRankAtMost r τ) ∧
      (∀ r : ℕ, HasOperatorRankAtMost r (partialTransposeB τ_c) ↔
        HasOperatorRankAtMost r (partialTransposeB τ)) := by
  classical
  let C := bobBlock24 τ 1 1
  have hC_herm : C.IsHermitian := bobBlock24_diag_isHermitian_of_isHermitian hPPT.1.isHermitian 1
  have hket1_quad : ∀ x : Fin 4 → ℂ,
      star (vecTensor (![0, 1] : Fin 2 → ℂ) x) ⬝ᵥ τ.mulVec (vecTensor (![0, 1] : Fin 2 → ℂ) x) =
        star x ⬝ᵥ C.mulVec x := by
    intro x
    simp [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, vecTensor_apply, C,
      bobBlock24]
  have hC_psd : C.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hC_herm, fun x => ?_⟩
    rw [← hket1_quad x]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPPT.1).2 _
  let U : Matrix (Fin 4) (Fin 4) ℂ := (hC_psd.isHermitian.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)
  let e : Fin 4 → ℝ := hC_psd.isHermitian.eigenvalues
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hC_psd.isHermitian.eigenvectorUnitary.2
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hC_psd.isHermitian.eigenvectorUnitary.2
  have hspec : C = U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ := by
    have h := hC_psd.isHermitian.spectral_theorem
    simpa [U, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using h
  have he_pos : ∀ i : Fin 4, 0 < e i := by
    intro i
    by_contra hnot_pos
    have hei0 : e i = 0 := le_antisymm (not_lt.mp hnot_pos) (hC_psd.eigenvalues_nonneg i)
    let w : Fin 4 → ℂ := U.mulVec (Pi.single i 1)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h1 : (Uᴴ.mulVec w) i = 0 := by rw [hw0, Matrix.mulVec_zero]; rfl
      rw [Matrix.mulVec_mulVec, hUhU, Matrix.one_mulVec] at h1
      simp [Pi.single_eq_same] at h1
    have hCw : C.mulVec w = 0 := by
      have hCU : C * U = U * Matrix.diagonal (RCLike.ofReal ∘ e) := by
        rw [hspec, Matrix.mul_assoc, hUhU, Matrix.mul_one]
      dsimp [w]
      rw [Matrix.mulVec_mulVec, hCU, ← Matrix.mulVec_mulVec]
      have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ e)).mulVec (Pi.single i (1 : ℂ)) = 0 := by
        ext j
        rw [Matrix.mulVec_diagonal]
        by_cases hj : j = i
        · subst hj; simp [hei0]
        · simp [hj]
      rw [hdiag, Matrix.mulVec_zero]
    have hquad0 : star (vecTensor (![0, 1] : Fin 2 → ℂ) w) ⬝ᵥ
        τ.mulVec (vecTensor (![0, 1] : Fin 2 → ℂ) w) = 0 := by
      rw [hket1_quad w, hCw, dotProduct_zero]
    have hker : τ.mulVec (vecTensor (![0, 1] : Fin 2 → ℂ) w) = 0 :=
      (posSemidef_dotProduct_mulVec_eq_zero_iff hPPT.1 _).mp hquad0
    have hu_ne : (![0, 1] : Fin 2 → ℂ) ≠ 0 := by
      intro h
      have h1' : (1 : ℂ) = 0 := by simpa using congr_fun h 1
      exact one_ne_zero h1'
    exact hnot_sep (isSeparable_twoByFour_of_product_kernel hPPT hu_ne hw_ne (Or.inl hker))

  let dR : Fin 4 → ℂ := fun i => (((Real.sqrt (e i))⁻¹ : ℝ) : ℂ)
  let dS : Fin 4 → ℂ := fun i => ((Real.sqrt (e i) : ℝ) : ℂ)
  let R : Matrix (Fin 4) (Fin 4) ℂ := U * Matrix.diagonal dR * Uᴴ
  let S : Matrix (Fin 4) (Fin 4) ℂ := U * Matrix.diagonal dS * Uᴴ
  have hR_herm : R.IsHermitian := by
    refine isHermitian_conj_of_isHermitian U ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal, dR]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hS_herm : S.IsHermitian := by
    refine isHermitian_conj_of_isHermitian U ?_
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.diagonal, dS]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hRS : R * S = 1 := by
    dsimp [R, S]
    calc (U * Matrix.diagonal dR * Uᴴ) * (U * Matrix.diagonal dS * Uᴴ)
        = U * (Matrix.diagonal dR * (Uᴴ * U) * Matrix.diagonal dS) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dR * Matrix.diagonal dS) * Uᴴ := by rw [hUhU, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              have hne : (Real.sqrt (e i) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (he_pos i)))
              simp [dR, dS, inv_mul_cancel₀ hne]
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      _ = 1 := by rw [Matrix.mul_one, hUUh]
  have hSR : S * R = 1 := by
    dsimp [R, S]
    calc (U * Matrix.diagonal dS * Uᴴ) * (U * Matrix.diagonal dR * Uᴴ)
        = U * (Matrix.diagonal dS * (Uᴴ * U) * Matrix.diagonal dR) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dS * Matrix.diagonal dR) * Uᴴ := by rw [hUhU, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              have hne : (Real.sqrt (e i) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (he_pos i)))
              simp [dR, dS, mul_inv_cancel₀ hne]
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      _ = 1 := by rw [Matrix.mul_one, hUUh]
  have hRCR : R * C * Rᴴ = 1 := by
    rw [hR_herm.eq, hspec]
    dsimp [R]
    calc (U * Matrix.diagonal dR * Uᴴ) * (U * Matrix.diagonal (RCLike.ofReal ∘ e) * Uᴴ) *
            (U * Matrix.diagonal dR * Uᴴ)
        = U * (Matrix.diagonal dR * (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ e) *
            (Uᴴ * U) * Matrix.diagonal dR) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal dR * Matrix.diagonal (RCLike.ofReal ∘ e) * Matrix.diagonal dR) * Uᴴ := by
            rw [hUhU, Matrix.mul_one, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
            congr 2
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            ext i j
            by_cases hij : i = j
            · subst hij
              have hne : (Real.sqrt (e i) : ℂ) ≠ 0 :=
                Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (he_pos i)))
              have hsq_c : (Real.sqrt (e i) : ℂ) * (Real.sqrt (e i) : ℂ) = (e i : ℂ) := by
                rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (he_pos i))]
              simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Function.comp_apply,
                RCLike.ofReal_eq_complex_ofReal, dR, Complex.ofReal_inv]
              rw [← hsq_c]
              field_simp [hne]
            · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      _ = 1 := by rw [Matrix.mul_one, hUUh]

  let τ_c := localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) R τ
  have hinv_τ : localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) S τ_c = τ := by
    dsimp [τ_c, localCongruence]
    have hK : kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) S *
        kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) R = 1 := by
      rw [kroneckerMap_mul, Matrix.mul_one, hSR, kroneckerMap_one]
    calc kroneckerMap 1 S * (kroneckerMap 1 R * τ * (kroneckerMap 1 R)ᴴ) * (kroneckerMap 1 S)ᴴ
        = (kroneckerMap 1 S * kroneckerMap 1 R) * τ * (kroneckerMap 1 S * kroneckerMap 1 R)ᴴ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = τ := by rw [hK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hP_c : IsPPT τ_c := isPPT_localCongruence 1 R hPPT
  have hnot_sep_c : ¬ IsSeparable τ_c := fun hsep =>
    hnot_sep (by rw [← hinv_τ]; exact inSchmidtCone_localCongruence 1 S hsep)
  have h11_c : bobBlock24 τ_c 1 1 = 1 := by
    have hblock : bobBlock24 τ_c 1 1 = R * C * Rᴴ := by
      ext b c
      simp only [bobBlock24, τ_c, localCongruence, Matrix.mul_apply, Fintype.sum_prod_type,
        kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single 1]
      · simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single 1]
        · simp [C, bobBlock24]
        · intro x _ hx1; simp [hx1.symm]
        · intro h; exact absurd (Finset.mem_univ (1 : Fin 2)) h
      · intro x _ hx1
        have h1x : ¬ ((1 : Fin 2) = x) := Ne.symm hx1
        simp [h1x]
      · intro h; exact absurd (Finset.mem_univ (1 : Fin 2)) h
    rw [hblock, hRCR]
  refine ⟨R, S, hR_herm, hS_herm, hRS, hSR, hP_c, hnot_sep_c,
    isKCKLCanonical_of_isPPT_bobBlock_one hP_c h11_c,
    fun r => ⟨fun h => by rw [← hinv_τ]; exact hasOperatorRankAtMost_localCongruence 1 S h,
      hasOperatorRankAtMost_localCongruence 1 R⟩,
    fun r => ?_⟩
  constructor
  · intro h
    have hinv_pt : localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) (Sᴴ)ᵀ (partialTransposeB τ_c) =
        partialTransposeB τ := by
      rw [← partialTransposeB_localCongruence, hinv_τ]
    rw [← hinv_pt]
    exact hasOperatorRankAtMost_localCongruence 1 (Sᴴ)ᵀ h
  · intro h
    rw [partialTransposeB_localCongruence]
    exact hasOperatorRankAtMost_localCongruence 1 (Rᴴ)ᵀ h

/-- Canonical `4`-D graph subspace embedding: when `bobBlock24 τ 1 1 = 1`,
`τ (|1⟩ ⊗ x) = (B x, x)` for all `x ∈ ℂ⁴`. -/
theorem kckl_mulVec_ketOne
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ} (h11 : bobBlock24 τ 1 1 = 1)
    (x : Fin 4 → ℂ) :
    τ.mulVec (vecTensor (![0, 1] : Fin 2 → ℂ) x) =
      fun p => if p.1 = 0 then ((bobBlock24 τ 0 1).mulVec x) p.2 else x p.2 := by
  ext ⟨i, b⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i
  · simp [vecTensor_apply, bobBlock24, Matrix.mulVec, dotProduct]
  · have h_11 : ∀ c, τ (1, b) (1, c) = (1 : Matrix (Fin 4) (Fin 4) ℂ) b c :=
      fun c => congr_fun (congr_fun h11 b) c
    simp [vecTensor_apply, h_11, Matrix.one_apply]

/-- Every `adjugateSchurVec D (bobBlock24 τ 0 1) ((kcklLambda τ).mulVec w) s₀ s₁` lies in `range(τ)`
for any canonical `τ` (`IsHermitian τ`, `bobBlock24 τ 1 1 = 1`) and `(s₀, s₁) ∈ ℂ²`. -/
theorem adjugateSchurVec_mem_range_of_kckl
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hH : τ.IsHermitian) (h11 : bobBlock24 τ 1 1 = 1)
    (w : Fin 4 → ℂ) (s₀ s₁ : ℂ) :
    ∃ v : Fin 2 × Fin 4 → ℂ,
      τ.mulVec v =
        adjugateSchurVec D (bobBlock24 τ 0 1) ((kcklLambda τ).mulVec w) s₀ s₁ := by
  let B := bobBlock24 τ 0 1
  let T : Matrix (Fin 4) (Fin 4) ℂ := ((D 0)ᴴ - s₀ • 1) * B + (D 1)ᴴ
  let M : Matrix (Fin 4) (Fin 4) ℂ := s₁ • 1 - T
  let rhs : Fin 4 → ℂ := ((D 0)ᴴ - s₀ • 1).mulVec ((kcklLambda τ).mulVec w)
  let u₁ : Fin 4 → ℂ := M.adjugate.mulVec rhs
  let u₀ : Fin 4 → ℂ := M.det • w
  refine ⟨fun p => if p.1 = 0 then u₀ p.2 else (u₁ - Bᴴ.mulVec u₀) p.2, ?_⟩
  have h10 : bobBlock24 τ 1 0 = Bᴴ := bobBlock24_ten_eq_conjTranspose_of_isHermitian hH
  ext ⟨i, b⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i
  · change (∑ c, bobBlock24 τ 0 0 b c * u₀ c) + (∑ c, B b c * (u₁ - Bᴴ.mulVec u₀) c) =
      (B.mulVec u₁ + M.det • (kcklLambda τ).mulVec w) b
    have hvec : (bobBlock24 τ 0 0).mulVec u₀ + B.mulVec (u₁ - Bᴴ.mulVec u₀) =
        B.mulVec u₁ + M.det • (kcklLambda τ).mulVec w := by
      have hBB : B.mulVec (Bᴴ.mulVec w) = (B * Bᴴ).mulVec w := Matrix.mulVec_mulVec w B Bᴴ
      dsimp [u₀, B] at hBB ⊢
      rw [kcklLambda, Matrix.sub_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sub,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hBB, smul_sub]
      abel
    simpa [Matrix.mulVec, dotProduct] using congr_fun hvec b
  · have h_10 : ∀ c, τ (1, b) (0, c) = Bᴴ b c := fun c => congr_fun (congr_fun h10 b) c
    have h_11 : ∀ c, τ (1, b) (1, c) = (1 : Matrix (Fin 4) (Fin 4) ℂ) b c :=
      fun c => congr_fun (congr_fun h11 b) c
    change (∑ c, τ (1, b) (0, c) * u₀ c) + (∑ c, τ (1, b) (1, c) * (u₁ - Bᴴ.mulVec u₀) c) = u₁ b
    simp only [h_10, h_11, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.sub_apply]
    change (Bᴴ.mulVec u₀) b + (u₁ b - (Bᴴ.mulVec u₀) b) = u₁ b
    ring

/-- Exact graph characterization of `ker(partialTransposeA τ)` in KCKL canonical form:
`(partialTransposeA τ).mulVec ψ = 0 ↔ (kcklDelta τ).mulVec ψ₀ = 0 ∧ ψ₁ = -B.mulVec ψ₀`. -/
theorem kckl_ker_partialTransposeA_iff
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hH : τ.IsHermitian) (h11 : bobBlock24 τ 1 1 = 1)
    (ψ : Fin 2 × Fin 4 → ℂ) :
    (partialTransposeA τ).mulVec ψ = 0 ↔
      (kcklDelta τ).mulVec (fun b => ψ (0, b)) = 0 ∧
      (fun b => ψ (1, b)) = -(bobBlock24 τ 0 1).mulVec (fun b => ψ (0, b)) := by
  let A := bobBlock24 τ 0 0
  let B := bobBlock24 τ 0 1
  let ψ₀ : Fin 4 → ℂ := fun b => ψ (0, b)
  let ψ₁ : Fin 4 → ℂ := fun b => ψ (1, b)
  have h10 : bobBlock24 τ 1 0 = Bᴴ := bobBlock24_ten_eq_conjTranspose_of_isHermitian hH
  have hrow0 : (fun b => ((partialTransposeA τ).mulVec ψ) (0, b)) =
      A.mulVec ψ₀ + Bᴴ.mulVec ψ₁ := by
    ext b
    have h_10 : ∀ c, τ (1, b) (0, c) = Bᴴ b c := fun c => congr_fun (congr_fun h10 b) c
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, partialTransposeA,
      A, bobBlock24, ψ₀, ψ₁, h_10]
  have hrow1 : (fun b => ((partialTransposeA τ).mulVec ψ) (1, b)) =
      B.mulVec ψ₀ + ψ₁ := by
    ext b
    have h_11 : ∀ c, τ (1, b) (1, c) = (1 : Matrix (Fin 4) (Fin 4) ℂ) b c :=
      fun c => congr_fun (congr_fun h11 b) c
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, partialTransposeA,
      B, bobBlock24, ψ₀, ψ₁, h_11, Matrix.one_apply]
  constructor
  · intro h0
    have hr1 : B.mulVec ψ₀ + ψ₁ = 0 := by
      rw [← hrow1]; ext b; exact congr_fun h0 (1, b)
    have hψ₁ : ψ₁ = -B.mulVec ψ₀ := eq_neg_of_add_eq_zero_right hr1
    have hr0 : A.mulVec ψ₀ + Bᴴ.mulVec ψ₁ = 0 := by
      rw [← hrow0]; ext b; exact congr_fun h0 (0, b)
    rw [hψ₁, Matrix.mulVec_neg, ← sub_eq_add_neg, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec] at hr0
    exact ⟨hr0, hψ₁⟩
  · rintro ⟨hΔ0, hψ₁⟩
    change (kcklDelta τ).mulVec ψ₀ = 0 at hΔ0
    change ψ₁ = -B.mulVec ψ₀ at hψ₁
    ext ⟨i, b⟩
    fin_cases i
    · change ((partialTransposeA τ).mulVec ψ) (0, b) = 0
      have h0b := congr_fun hrow0 b
      dsimp at h0b
      rw [h0b, hψ₁]
      change (A.mulVec ψ₀ + Bᴴ.mulVec (-B.mulVec ψ₀)) b = 0
      have hsub : (A.mulVec ψ₀ + Bᴴ.mulVec (-B.mulVec ψ₀)) b = ((kcklDelta τ).mulVec ψ₀) b := by
        have : A.mulVec ψ₀ + Bᴴ.mulVec (-B.mulVec ψ₀) = (kcklDelta τ).mulVec ψ₀ := by
          unfold kcklDelta
          rw [Matrix.mulVec_neg, ← sub_eq_add_neg, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec]
        exact congr_fun this b
      rw [hsub, hΔ0]; rfl
    · change ((partialTransposeA τ).mulVec ψ) (1, b) = 0
      have h1b := congr_fun hrow1 b
      dsimp at h1b
      rw [h1b, hψ₁]
      simp

/-- **Strict Self-Negativity & Nonpositive `4`-D Graph Trace of Every KCKL PT-Kernel Witness**:
for any entangled canonical `τ ∈ PPT(2, 4)` (`IsPPT τ`, `¬ IsSeparable τ`, `bobBlock24 τ 1 1 = 1`)
and any nonzero `b₀ ∈ ker(kcklDelta τ)`, the PT-kernel vector
`Φ = (b₀, -B b₀) ∈ ker(partialTransposeA τ)` satisfies:
1. `(partialTransposeA τ).mulVec Φ = 0`,
2. `(star y₀ ⬝ᵥ (partialTransposeA (pureProj Φ)).mulVec y₀).re < 0` on
   `y₀ = τ.mulVec (vecTensor ![0, 1] b₀) ∈ range(τ)`, and
3. `∑ k : Fin 4, (star (y_k) ⬝ᵥ (partialTransposeA (pureProj Φ)).mulVec y_k).re = -(star b₀ ⬝ᵥ (kcklLambda τ).mulVec b₀).re ≤ 0`
   on the `4`-D canonical graph basis `y_k = τ.mulVec (vecTensor ![0, 1] (Pi.single k 1))`. -/
theorem kckl_graph_witness_self_neg_and_trace_nonpos
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hPPT : IsPPT τ) (hnot_sep : ¬ IsSeparable τ) (h11 : bobBlock24 τ 1 1 = 1)
    {b₀ : Fin 4 → ℂ} (hb₀_ne : b₀ ≠ 0) (hΔ_ker : (kcklDelta τ).mulVec b₀ = 0) :
    let B := bobBlock24 τ 0 1
    let Φ : Fin 2 × Fin 4 → ℂ := fun p => if p.1 = 0 then b₀ p.2 else -(B.mulVec b₀) p.2
    let W := partialTransposeA (pureProj Φ)
    let y : (Fin 4 → ℂ) → (Fin 2 × Fin 4 → ℂ) :=
      fun x => τ.mulVec (vecTensor (![0, 1] : Fin 2 → ℂ) x)
    (partialTransposeA τ).mulVec Φ = 0 ∧
    (star (y b₀) ⬝ᵥ W.mulVec (y b₀)).re < 0 ∧
    (∑ k : Fin 4, (star (y (Pi.single k 1)) ⬝ᵥ W.mulVec (y (Pi.single k 1))).re) =
      -(star b₀ ⬝ᵥ (kcklLambda τ).mulVec b₀).re ∧
    (∑ k : Fin 4, (star (y (Pi.single k 1)) ⬝ᵥ W.mulVec (y (Pi.single k 1))).re) ≤ 0 := by
  intro B Φ W y
  have hcan : IsKCKLCanonical τ := isKCKLCanonical_of_isPPT_bobBlock_one hPPT h11
  have hΦ_ker : (partialTransposeA τ).mulVec Φ = 0 := by
    rw [kckl_ker_partialTransposeA_iff hPPT.1.isHermitian h11]
    exact ⟨hΔ_ker, rfl⟩
  -- Closed-form quadratic form `star (y x) ⬝ᵥ W.mulVec (y x)` for arbitrary `x : Fin 4 → ℂ`:
  have hquad_x : ∀ x : Fin 4 → ℂ,
      star (y x) ⬝ᵥ W.mulVec (y x) =
        (star (B.mulVec x) ⬝ᵥ b₀) * (star b₀ ⬝ᵥ B.mulVec x) -
          (star (B.mulVec x) ⬝ᵥ B.mulVec b₀) * (star b₀ ⬝ᵥ x) -
          (star x ⬝ᵥ b₀) * (star (B.mulVec b₀) ⬝ᵥ B.mulVec x) +
          (star x ⬝ᵥ B.mulVec b₀) * (star (B.mulVec b₀) ⬝ᵥ x) := by
    intro x
    have hyx : y x = fun p => if p.1 = 0 then (B.mulVec x) p.2 else x p.2 :=
      kckl_mulVec_ketOne h11 x
    rw [hyx]
    dsimp only [W, Φ]
    generalize B.mulVec x = bx
    generalize B.mulVec b₀ = bb
    have factor_dot : ∀ (u v : Fin 4 → ℂ) (c : ℂ),
        (∑ b : Fin 4, star (u b) * (c * v b)) = (star u ⬝ᵥ v) * c := fun u v c => by
      simp only [dotProduct, Pi.star_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hW0 : ∀ b : Fin 4,
        ((partialTransposeA (pureProj fun p : Fin 2 × Fin 4 =>
          if p.1 = 0 then b₀ p.2 else -bb p.2)).mulVec
          (fun p : Fin 2 × Fin 4 => if p.1 = 0 then bx p.2 else x p.2)) (0, b) =
          (star b₀ ⬝ᵥ bx) * b₀ b - (star b₀ ⬝ᵥ x) * bb b := by
      intro b
      simp only [partialTransposeA, pureProj, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, ↓reduceIte, ( by decide : ¬ (1 : Fin 2) = 0 ), Pi.star_apply]
      have hs_a : (∑ c : Fin 4, b₀ b * star (b₀ c) * bx c) =
          (∑ c : Fin 4, star (b₀ c) * bx c) * b₀ b := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
      have hs_b' : (∑ c : Fin 4, -bb b * star (b₀ c) * x c) =
          -((∑ c : Fin 4, star (b₀ c) * x c) * bb b) := by
        rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => by ring
      rw [hs_a, hs_b', ← sub_eq_add_neg]
    have hW1 : ∀ b : Fin 4,
        ((partialTransposeA (pureProj fun p : Fin 2 × Fin 4 =>
          if p.1 = 0 then b₀ p.2 else -bb p.2)).mulVec
          (fun p : Fin 2 × Fin 4 => if p.1 = 0 then bx p.2 else x p.2)) (1, b) =
          (-(star bb ⬝ᵥ bx)) * b₀ b + (star bb ⬝ᵥ x) * bb b := by
      intro b
      simp only [partialTransposeA, pureProj, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two, ↓reduceIte, ( by decide : ¬ (1 : Fin 2) = 0 ), Pi.star_apply, star_neg]
      have hs_a : (∑ c : Fin 4, b₀ b * -star (bb c) * bx c) =
          (-(∑ c : Fin 4, star (bb c) * bx c)) * b₀ b := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => by ring
      have hs_b : (∑ c : Fin 4, -bb b * -star (bb c) * x c) =
          (∑ c : Fin 4, star (bb c) * x c) * bb b := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [hs_a, hs_b]
    have hdot_split : star (fun p : Fin 2 × Fin 4 => if p.1 = 0 then bx p.2 else x p.2) ⬝ᵥ
        (partialTransposeA (pureProj fun p : Fin 2 × Fin 4 =>
          if p.1 = 0 then b₀ p.2 else -bb p.2)).mulVec
          (fun p : Fin 2 × Fin 4 => if p.1 = 0 then bx p.2 else x p.2) =
        (∑ b : Fin 4, star (bx b) * ((star b₀ ⬝ᵥ bx) * b₀ b)) -
          (∑ b : Fin 4, star (bx b) * ((star b₀ ⬝ᵥ x) * bb b)) +
          ((∑ b : Fin 4, star (x b) * ((-(star bb ⬝ᵥ bx)) * b₀ b)) +
            (∑ b : Fin 4, star (x b) * ((star bb ⬝ᵥ x) * bb b))) := by
      rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [Pi.star_apply, ↓reduceIte, ( by decide : ¬ (1 : Fin 2) = 0 ), hW0, hW1,
        mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hdot_split, factor_dot bx b₀ (star b₀ ⬝ᵥ bx), factor_dot bx bb (star b₀ ⬝ᵥ x),
      factor_dot x b₀ (-(star bb ⬝ᵥ bx)), factor_dot x bb (star bb ⬝ᵥ x)]
    ring
  have htr_eq : (∑ k : Fin 4, (star (y (Pi.single k 1)) ⬝ᵥ W.mulVec (y (Pi.single k 1))).re) =
      -(star b₀ ⬝ᵥ (kcklLambda τ).mulVec b₀).re := by
    have htr_sum : (∑ k : Fin 4,
        star (y (Pi.single k 1)) ⬝ᵥ W.mulVec (y (Pi.single k 1))) =
        star (Bᴴ.mulVec b₀) ⬝ᵥ Bᴴ.mulVec b₀ - star (B.mulVec b₀) ⬝ᵥ B.mulVec b₀ := by
      have hterm : ∀ k : Fin 4,
          star (y (Pi.single k 1)) ⬝ᵥ W.mulVec (y (Pi.single k 1)) =
            star ((Bᴴ.mulVec b₀) k) * (Bᴴ.mulVec b₀) k -
              (∑ j : Fin 4, star (B j k) * (B.mulVec b₀) j) * star (b₀ k) -
              b₀ k * (∑ j : Fin 4, star ((B.mulVec b₀) j) * B j k) +
              star ((B.mulVec b₀) k) * (B.mulVec b₀) k := by
        intro k
        rw [hquad_x (Pi.single k 1)]
        have h1 : star (Pi.single k (1 : ℂ)) ⬝ᵥ b₀ = b₀ k := by
          rw [dotProduct, Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ k) h
        have h2 : star b₀ ⬝ᵥ Pi.single k (1 : ℂ) = star (b₀ k) := by
          rw [dotProduct, Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ k) h
        have h3 : star (Pi.single k (1 : ℂ)) ⬝ᵥ B.mulVec b₀ = (B.mulVec b₀) k := by
          rw [dotProduct, Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ k) h
        have h4 : star (B.mulVec b₀) ⬝ᵥ Pi.single k (1 : ℂ) = star ((B.mulVec b₀) k) := by
          rw [dotProduct, Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [hj]
          · intro h; exact absurd (Finset.mem_univ k) h
        have hBe : B.mulVec (Pi.single k (1 : ℂ)) = fun j => B j k := by
          ext j; simp [Matrix.mulVec_single]
        have h5 : star b₀ ⬝ᵥ B.mulVec (Pi.single k (1 : ℂ)) = star ((Bᴴ.mulVec b₀) k) := by
          rw [hBe]
          simp [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, mul_comm]
        have h6 : star (B.mulVec (Pi.single k (1 : ℂ))) ⬝ᵥ b₀ = (Bᴴ.mulVec b₀) k := by
          rw [hBe]
          simp [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply]
        rw [h1, h2, h3, h4, h5, h6, hBe]
        simp only [dotProduct, Pi.star_apply]
        ring
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcross1 : (∑ k : Fin 4, (∑ j : Fin 4, star (B j k) * (B.mulVec b₀) j) * star (b₀ k)) =
          star (B.mulVec b₀) ⬝ᵥ B.mulVec b₀ := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : star ((B.mulVec b₀) j) = ∑ k : Fin 4, star (B j k) * star (b₀ k) := by
          simp [Matrix.mulVec, dotProduct, star_sum, star_mul']
        rw [this, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hcross2 : (∑ k : Fin 4, b₀ k * (∑ j : Fin 4, star ((B.mulVec b₀) j) * B j k)) =
          star (B.mulVec b₀) ⬝ᵥ B.mulVec b₀ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (B.mulVec b₀) j = ∑ k : Fin 4, B j k * b₀ k := rfl
        rw [this, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hcross1, hcross2]
      have hd1 : (∑ k : Fin 4, star ((Bᴴ.mulVec b₀) k) * (Bᴴ.mulVec b₀) k) =
          star (Bᴴ.mulVec b₀) ⬝ᵥ Bᴴ.mulVec b₀ := rfl
      have hd2 : (∑ k : Fin 4, star ((B.mulVec b₀) k) * (B.mulVec b₀) k) =
          star (B.mulVec b₀) ⬝ᵥ B.mulVec b₀ := rfl
      rw [hd1, hd2]
      ring
    have hΔ0_dot : star b₀ ⬝ᵥ (kcklDelta τ).mulVec b₀ = 0 := by rw [hΔ_ker, dotProduct_zero]
    rw [kcklDelta_eq_commutator_add_lambda, Matrix.add_mulVec, Matrix.sub_mulVec,
      dotProduct_add, dotProduct_sub] at hΔ0_dot
    have hadj_dot : ∀ (M : Matrix (Fin 4) (Fin 4) ℂ) (u v : Fin 4 → ℂ),
        star u ⬝ᵥ (Mᴴ.mulVec v) = star (M.mulVec u) ⬝ᵥ v := by
      intro M u v
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hBBh : star b₀ ⬝ᵥ (B * Bᴴ).mulVec b₀ = star (Bᴴ.mulVec b₀) ⬝ᵥ Bᴴ.mulVec b₀ := by
      rw [← Matrix.mulVec_mulVec]
      simpa using hadj_dot Bᴴ b₀ (Bᴴ.mulVec b₀)
    have hBhB : star b₀ ⬝ᵥ (Bᴴ * B).mulVec b₀ = star (B.mulVec b₀) ⬝ᵥ B.mulVec b₀ := by
      rw [← Matrix.mulVec_mulVec, hadj_dot]
    rw [hBBh, hBhB] at hΔ0_dot
    have hdiff_eq : star (Bᴴ.mulVec b₀) ⬝ᵥ Bᴴ.mulVec b₀ - star (B.mulVec b₀) ⬝ᵥ B.mulVec b₀ =
        -(star b₀ ⬝ᵥ (kcklLambda τ).mulVec b₀) :=
      eq_neg_of_add_eq_zero_left hΔ0_dot
    have hre := congrArg Complex.re (htr_sum.trans hdiff_eq)
    simpa [Complex.re_sum] using hre
  have hΛ_nonneg : 0 ≤ (star b₀ ⬝ᵥ (kcklLambda τ).mulVec b₀).re :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hcan.2.1).2 b₀)).1
  refine ⟨hΦ_ker, ?_, htr_eq, by linarith⟩
  -- Strict Cauchy–Schwarz negativity at `x = b₀`:
  have hb₀_pos : 0 < vecNormSq b₀ :=
    lt_of_le_of_ne (vecNormSq_nonneg b₀) fun h => hb₀_ne ((vecNormSq_eq_zero_iff b₀).mp h.symm)
  let c₀ : ℝ := vecNormSq b₀
  let α : ℂ := star b₀ ⬝ᵥ B.mulVec b₀
  have hdot_b : star b₀ ⬝ᵥ b₀ = (c₀ : ℂ) := by
    have hre : (star b₀ ⬝ᵥ b₀).re = c₀ := star_dotProduct_self_re b₀
    have him : (star b₀ ⬝ᵥ b₀).im = 0 := by
      simp [dotProduct, Complex.im_sum, mul_comm]
    exact Complex.ext hre him
  have hdot_Bb : star (B.mulVec b₀) ⬝ᵥ B.mulVec b₀ = ((vecNormSq (B.mulVec b₀) : ℝ) : ℂ) := by
    have hre : (star (B.mulVec b₀) ⬝ᵥ B.mulVec b₀).re = vecNormSq (B.mulVec b₀) :=
      star_dotProduct_self_re _
    have him : (star (B.mulVec b₀) ⬝ᵥ B.mulVec b₀).im = 0 := by
      simp [dotProduct, Complex.im_sum, mul_comm]
    exact Complex.ext hre him
  have hstar_α : star (B.mulVec b₀) ⬝ᵥ b₀ = star α := by
    simp [α, dotProduct, mul_comm]
  have hval : (star (y b₀) ⬝ᵥ W.mulVec (y b₀)).re =
      2 * (Complex.normSq α - c₀ * vecNormSq (B.mulVec b₀)) := by
    have hdot_b_α : star b₀ ⬝ᵥ B.mulVec b₀ = α := rfl
    rw [hquad_x b₀, hdot_b, hdot_Bb, hstar_α, hdot_b_α]
    have hnorm_α : star α * α = ((Complex.normSq α : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hnorm_α2 : α * star α = ((Complex.normSq α : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [hnorm_α, hnorm_α2]
    have hcast : (((Complex.normSq α : ℝ) : ℂ) - ((vecNormSq (B.mulVec b₀) : ℝ) : ℂ) * (c₀ : ℂ) -
        (c₀ : ℂ) * ((vecNormSq (B.mulVec b₀) : ℝ) : ℂ) + ((Complex.normSq α : ℝ) : ℂ)) =
        ((2 * (Complex.normSq α - c₀ * vecNormSq (B.mulVec b₀)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.ofReal_re]
  let z : Fin 4 → ℂ := (c₀ : ℂ) • B.mulVec b₀ - α • b₀
  have hz_ne : z ≠ 0 := by
    intro hz0
    have hBb_col : B.mulVec b₀ = (α / (c₀ : ℂ)) • b₀ := by
      have hc_ne : (c₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hb₀_pos)
      have h1 : (c₀ : ℂ) • B.mulVec b₀ = α • b₀ := sub_eq_zero.mp hz0
      calc B.mulVec b₀
          = (c₀ : ℂ)⁻¹ • ((c₀ : ℂ) • B.mulVec b₀) := by
              rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
        _ = (α / (c₀ : ℂ)) • b₀ := by
              rw [h1, smul_smul, div_eq_inv_mul]
    let μ : ℂ := α / (c₀ : ℂ)
    have hΦ_prod : Φ = vecTensor (![1, -μ] : Fin 2 → ℂ) b₀ := by
      ext ⟨i, b⟩
      fin_cases i
      · simp [Φ, vecTensor_apply]
      · change -(B.mulVec b₀) b = -μ * b₀ b
        rw [hBb_col]; simp [μ]
    have hptB_ker : (partialTransposeB τ).mulVec
        (vecTensor (star (![1, -μ] : Fin 2 → ℂ)) (star b₀)) = 0 := by
      have hptA_herm : (partialTransposeA τ).IsHermitian := by
        ext p q
        have h := congr_fun (congr_fun hPPT.1.isHermitian.eq (q.1, p.2)) (p.1, q.2)
        simpa [partialTransposeA, Matrix.conjTranspose_apply] using h
      have hconj : ∀ p, ((partialTransposeB τ).mulVec (star Φ)) p =
          star (((partialTransposeA τ).mulVec Φ) p) := by
        intro p
        simp only [Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1
        have h := congr_fun (congr_fun hptA_herm.eq q) p
        simpa [partialTransposeA, partialTransposeB, Matrix.conjTranspose_apply] using h.symm
      have hstarΦ : star Φ = vecTensor (star (![1, -μ] : Fin 2 → ℂ)) (star b₀) := by
        rw [hΦ_prod]; ext p; simp [vecTensor_apply]
      rw [← hstarΦ]
      ext p
      rw [hconj p, hΦ_ker, Pi.zero_apply, star_zero]
    have hu_ne : star (![1, -μ] : Fin 2 → ℂ) ≠ 0 := by
      intro h
      have h0' : (1 : ℂ) = 0 := by simpa using congr_fun h 0
      exact one_ne_zero h0'
    have hw_ne : star b₀ ≠ 0 := star_ne_zero.mpr hb₀_ne
    exact hnot_sep (isSeparable_twoByFour_of_product_kernel hPPT hu_ne hw_ne (Or.inr hptB_ker))
  have hz_pos : 0 < vecNormSq z :=
    lt_of_le_of_ne (vecNormSq_nonneg z) fun h => hz_ne ((vecNormSq_eq_zero_iff z).mp h.symm)
  have hz_expand : vecNormSq z = c₀ * (c₀ * vecNormSq (B.mulVec b₀) - Complex.normSq α) := by
    have hre := (star_dotProduct_self_re z).symm
    rw [hre]
    have hzz : star z ⬝ᵥ z =
        ((c₀ * (c₀ * vecNormSq (B.mulVec b₀) - Complex.normSq α) : ℝ) : ℂ) := by
      dsimp [z]
      have hdot_b_α : star b₀ ⬝ᵥ B.mulVec b₀ = α := rfl
      simp only [star_sub, star_smul, star_trivial, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, Complex.real_smul, smul_eq_mul,
        hdot_Bb, hdot_b, hstar_α, hdot_b_α, Complex.star_def]
      have hnorm_α : (starRingEnd ℂ) α * α = ((Complex.normSq α : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      calc (c₀ : ℂ) * ((c₀ : ℂ) * (vecNormSq (B.mulVec b₀) : ℂ) - (starRingEnd ℂ) α * α) -
              α * ((c₀ : ℂ) * (starRingEnd ℂ) α - (starRingEnd ℂ) α * (c₀ : ℂ))
          = (c₀ : ℂ) * ((c₀ : ℂ) * (vecNormSq (B.mulVec b₀) : ℂ) - (starRingEnd ℂ) α * α) := by ring
        _ = ((c₀ * (c₀ * vecNormSq (B.mulVec b₀) - Complex.normSq α) : ℝ) : ℂ) := by
            rw [hnorm_α]
            push_cast; ring
    rw [hzz, Complex.ofReal_re]
  rw [hz_expand] at hz_pos
  have hdiff_pos : 0 < c₀ * vecNormSq (B.mulVec b₀) - Complex.normSq α :=
    pos_of_mul_pos_right hz_pos (le_of_lt hb₀_pos)
  rw [hval]
  linarith

/-! ### Section 4: `ℂℙ²` Alice-hyperplane `SR ≤ 2` family on `range(τ)` and KCKL master reductions -/

/-- Any vector `φ : Fin 3 × β → ℂ` orthogonal on the left (Alice) to a nonzero `u ∈ ℂ³ \ {0}`
has `HasSchmidtRankAtMost 2 φ`. -/
theorem hasSchmidtRankAtMost_two_of_alice_hyperplane {β : Type*}
    {u : Fin 3 → ℂ} (hu : u ≠ 0) (φ : Fin 3 × β → ℂ)
    (horth : ∀ b : β, ∑ a : Fin 3, star (u a) * φ (a, b) = 0) :
    HasSchmidtRankAtMost 2 φ := by
  have hex : ∃ a : Fin 3, u a ≠ 0 := by
    by_contra hall; push Not at hall
    exact hu (funext hall)
  obtain ⟨a₀, ha₀⟩ := hex
  have hstar_ne : star (u a₀) ≠ 0 := star_ne_zero.mpr ha₀
  fin_cases a₀
  · have hne0 : star (u 0) ≠ 0 := by simpa using hstar_ne
    let c₁ : ℂ := -(star (u 0))⁻¹ * star (u 1)
    let c₂ : ℂ := -(star (u 0))⁻¹ * star (u 2)
    have hEq : φ = vecTensor (![c₁, 1, 0] : Fin 3 → ℂ) (fun b => φ (1, b)) +
        vecTensor (![c₂, 0, 1] : Fin 3 → ℂ) (fun b => φ (2, b)) := by
      ext ⟨a, b⟩
      have hb := horth b
      rw [Fin.sum_univ_three] at hb
      fin_cases a
      · change φ (0, b) = c₁ * φ (1, b) + c₂ * φ (2, b)
        dsimp [c₁, c₂]
        have h0 : star (u 0) * φ (0, b) = -(star (u 1) * φ (1, b) + star (u 2) * φ (2, b)) := by
          linear_combination hb
        calc φ (0, b)
            = (star (u 0))⁻¹ * (star (u 0) * φ (0, b)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hne0, one_mul]
          _ = -(star (u 0))⁻¹ * star (u 1) * φ (1, b) +
                -(star (u 0))⁻¹ * star (u 2) * φ (2, b) := by
                rw [h0]; ring
      · simp [vecTensor_apply]
      · simp [vecTensor_apply]
    rw [hEq]
    exact hasSchmidtRankAtMost_add
      (hasSchmidtRankAtMost_vecTensor _ _) (hasSchmidtRankAtMost_vecTensor _ _)
  · have hne1 : star (u 1) ≠ 0 := by simpa using hstar_ne
    let c₀ : ℂ := -(star (u 1))⁻¹ * star (u 0)
    let c₂ : ℂ := -(star (u 1))⁻¹ * star (u 2)
    have hEq : φ = vecTensor (![1, c₀, 0] : Fin 3 → ℂ) (fun b => φ (0, b)) +
        vecTensor (![0, c₂, 1] : Fin 3 → ℂ) (fun b => φ (2, b)) := by
      ext ⟨a, b⟩
      have hb := horth b
      rw [Fin.sum_univ_three] at hb
      fin_cases a
      · simp [vecTensor_apply]
      · change φ (1, b) = c₀ * φ (0, b) + c₂ * φ (2, b)
        dsimp [c₀, c₂]
        have h1 : star (u 1) * φ (1, b) = -(star (u 0) * φ (0, b) + star (u 2) * φ (2, b)) := by
          linear_combination hb
        calc φ (1, b)
            = (star (u 1))⁻¹ * (star (u 1) * φ (1, b)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hne1, one_mul]
          _ = -(star (u 1))⁻¹ * star (u 0) * φ (0, b) +
                -(star (u 1))⁻¹ * star (u 2) * φ (2, b) := by
                rw [h1]; ring
      · simp [vecTensor_apply]
    rw [hEq]
    exact hasSchmidtRankAtMost_add
      (hasSchmidtRankAtMost_vecTensor _ _) (hasSchmidtRankAtMost_vecTensor _ _)
  · have hne2 : star (u 2) ≠ 0 := by simpa using hstar_ne
    let c₀ : ℂ := -(star (u 2))⁻¹ * star (u 0)
    let c₁ : ℂ := -(star (u 2))⁻¹ * star (u 1)
    have hEq : φ = vecTensor (![1, 0, c₀] : Fin 3 → ℂ) (fun b => φ (0, b)) +
        vecTensor (![0, 1, c₁] : Fin 3 → ℂ) (fun b => φ (1, b)) := by
      ext ⟨a, b⟩
      have hb := horth b
      rw [Fin.sum_univ_three] at hb
      fin_cases a
      · simp [vecTensor_apply]
      · simp [vecTensor_apply]
      · change φ (2, b) = c₀ * φ (0, b) + c₁ * φ (1, b)
        dsimp [c₀, c₁]
        have h2 : star (u 2) * φ (2, b) = -(star (u 0) * φ (0, b) + star (u 1) * φ (1, b)) := by
          linear_combination hb
        calc φ (2, b)
            = (star (u 2))⁻¹ * (star (u 2) * φ (2, b)) := by
                rw [← mul_assoc, inv_mul_cancel₀ hne2, one_mul]
          _ = -(star (u 2))⁻¹ * star (u 0) * φ (0, b) +
                -(star (u 2))⁻¹ * star (u 1) * φ (1, b) := by
                rw [h2]; ring
    rw [hEq]
    exact hasSchmidtRankAtMost_add
      (hasSchmidtRankAtMost_vecTensor _ _) (hasSchmidtRankAtMost_vecTensor _ _)

/-- **`ℂℙ²` Alice-Hyperplane `SR ≤ 2` Existence Theorem on `range(τ)`**:
for any `2 ⊗ 4` operator `τ` with `¬ HasOperatorRankAtMost 4 τ`, any couplings
`D : Fin 2 → M_4(ℂ)`, and **every** nonzero Alice direction `u ∈ ℂ³ \ {0}` (generalizing
`exists_nonzero_range_schurGraph_sr_le_two` from `u = ![0, 0, 1]` to all `[u_0 : u_1 : u_2] ∈ ℂℙ²`),
there exists `v : Fin 2 × Fin 4 → ℂ` with `τ.mulVec v ≠ 0`,
`∀ b, ∑ a, star (u a) * ((schurGraphMatrix D).mulVec (τ.mulVec v)) (a, b) = 0`, and
`HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (τ.mulVec v))`. -/
theorem exists_nonzero_range_schurGraph_of_alice_hyperplane
    (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
    {τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ}
    (hr4 : ¬ HasOperatorRankAtMost 4 τ)
    {u : Fin 3 → ℂ} (hu : u ≠ 0) :
    ∃ v : Fin 2 × Fin 4 → ℂ,
      τ.mulVec v ≠ 0 ∧
      (∀ b : Fin 4,
        ∑ a : Fin 3, star (u a) * ((schurGraphMatrix D).mulVec (τ.mulVec v)) (a, b) = 0) ∧
      HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (τ.mulVec v)) := by
  let L_u : (Fin 2 × Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun y b => ∑ a : Fin 3, star (u a) * ((schurGraphMatrix D).mulVec y) (a, b)
      map_add' := fun x y => by
        ext b
        simp only [Matrix.mulVec_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext b
        simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          mul_left_comm, ← Finset.mul_sum] }
  by_contra hno
  push Not at hno
  have hinj : Function.Injective (L_u.comp (LinearMap.range (Matrix.toLin' τ)).subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨y, ⟨v, rfl⟩⟩ hy
    ext p
    have hLy : ∀ b : Fin 4,
        ∑ a : Fin 3, star (u a) * ((schurGraphMatrix D).mulVec (τ.mulVec v)) (a, b) = 0 :=
      fun b => congr_fun hy b
    by_contra hne
    have hτv_ne : τ.mulVec v ≠ 0 := fun h0 => hne (by simp [h0])
    exact hno v hτv_ne hLy (hasSchmidtRankAtMost_two_of_alice_hyperplane hu _ hLy)
  have hle : Module.finrank ℂ (LinearMap.range (Matrix.toLin' τ)) ≤ 4 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using h1
  apply hr4
  let R := LinearMap.range (Matrix.toLin' τ)
  let B := Module.finBasis ℂ R
  let k := Module.finrank ℂ R
  have hk : k ≤ 4 := hle
  let uVec : Fin 4 → Fin 2 × Fin 4 → ℂ := fun j =>
    if h : j.val < k then (B ⟨j.val, h⟩ : Fin 2 × Fin 4 → ℂ) else 0
  let wVec : Fin 4 → Fin 2 × Fin 4 → ℂ := fun j p =>
    if h : j.val < k then
      star (B.repr ⟨τ.mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩ ⟨j.val, h⟩)
    else 0
  refine ⟨uVec, wVec, fun i p => ?_⟩
  have hcol : τ.mulVec (Pi.single p 1) =
      ∑ j : Fin k, B.repr ⟨τ.mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩ j •
        (B j : Fin 2 × Fin 4 → ℂ) := by
    have hsum := B.sum_repr ⟨τ.mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩
    have hval := congrArg Subtype.val hsum.symm
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using hval
  have hcol_i := congrFun hcol i
  have hτ_ip : τ i p = τ.mulVec (Pi.single p 1) i := by simp [Matrix.mulVec_single]
  rw [hτ_ip, hcol_i]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hsum4 : (∑ j : Fin 4, uVec j i * star (wVec j p)) =
      ∑ j : Fin k, (B j : Fin 2 × Fin 4 → ℂ) i *
        B.repr ⟨τ.mulVec (Pi.single p 1), ⟨Pi.single p 1, rfl⟩⟩ j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 4 => j.val < k)]
    have hzero : (∑ j ∈ Finset.univ.filter (fun j : Fin 4 => ¬ j.val < k),
        uVec j i * star (wVec j p)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [uVec, (Finset.mem_filter.mp hj).2]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun j₁ _ j₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun m _ => ⟨⟨m.val, lt_of_lt_of_le m.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, rfl⟩)
      (fun j hj => ?_)
    simp [uVec, wVec, (Finset.mem_filter.mp hj).2]
  rw [hsum4]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Master Extremal-Birank `{(5, 5), (5, 6), (6, 5)}` KCKL Reduction of Yang–Leung–Tang
Question 3.9 (`3 ⊗ 4`)**:
every `2`-positive linear map `Φ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable and every `3 ⊗ 4` `IsPPT`
operator lies in `InSchmidtCone 2` once `InSchmidtCone 2 (schurGraphDilate D τ)` holds for
**KCKL canonical** (`IsKCKLCanonical τ`, i.e. `τ = [[B Bᴴ + Λ, B], [Bᴴ, I_4]]` with `Λ ≥ 0` and
`Δ = B Bᴴ - Bᴴ B + Λ ≥ 0`) entangled `2 ⊗ 4` `IsPPT` states of **extremal birank
`(5, 5)`, `(5, 6)`, or `(6, 5)`**. -/
theorem qutritQuquartQuestion39_of_extremal_birank_kckl_schurGraphDilate
    (hkckl_ext : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ → IsKCKLCanonical τ →
      ¬ HasOperatorRankAtMost 4 τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      HasOperatorRankAtMost 6 τ → HasOperatorRankAtMost 6 (partialTransposeB τ) →
      (HasOperatorRankAtMost 5 τ ∨ HasOperatorRankAtMost 5 (partialTransposeB τ)) →
      InSchmidtCone 2 (schurGraphDilate D τ)) :
    (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ) ∧
    (∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
      IsPPT ρ → InSchmidtCone 2 ρ) := by
  have hall : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → InSchmidtCone 2 (schurGraphDilate D τ) := by
    intro D
    refine inSchmidtCone_two_schurGraphDilate_of_extremal_biranks D ?_
    intro τ hPPT hnot_sep hr4 hpt4 hr6 hpt6 hr5_or_pt5
    obtain ⟨R, S, _, _, hRS, hSR, hP_c, hnot_sep_c, hcan_c, hrank_iff, hptrank_iff⟩ :=
      exists_kckl_canonical_congruence hPPT hnot_sep
    let τ_c := localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) R τ
    have hinv_τ : localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) S τ_c = τ := by
      dsimp [τ_c, localCongruence]
      have hK : kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) S *
          kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) R = 1 := by
        rw [kroneckerMap_mul, Matrix.mul_one, hSR, kroneckerMap_one]
      calc kroneckerMap 1 S * (kroneckerMap 1 R * τ * (kroneckerMap 1 R)ᴴ) * (kroneckerMap 1 S)ᴴ
          = (kroneckerMap 1 S * kroneckerMap 1 R) * τ * (kroneckerMap 1 S * kroneckerMap 1 R)ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = τ := by rw [hK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rw [← hinv_τ, inSchmidtCone_schurGraphDilate_localCongruence_right_iff D hSR hRS τ_c]
    exact hkckl_ext (fun i => Sᴴ * D i * Rᴴ) τ_c hP_c hnot_sep_c hcan_c
      (fun h => hr4 ((hrank_iff 4).mp h))
      (fun h => hpt4 ((hptrank_iff 4).mp h))
      ((hrank_iff 6).mpr hr6)
      ((hptrank_iff 6).mpr hpt6)
      (hr5_or_pt5.imp (hrank_iff 5).mpr (hptrank_iff 5).mpr)
  exact ⟨fun Φ h2 => isDecomposableMap_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
           (fun D τ hPPT _ _ _ => hall D τ hPPT) Φ h2,
         fun ρ hP => inSchmidtCone_two_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
           (fun D τ hPPT _ _ _ => hall D τ hPPT) ρ hP⟩

/-- **Master KCKL Canonical Kernel-PT Witness Reduction of Yang–Leung–Tang Question 3.9**:
sharpens `qutritQuquartQuestion39_of_forall_ker_pt_witness_neg` by putting `τ` into exact
KCKL canonical form (`IsKCKLCanonical τ`, `bobBlock24 τ 1 1 = 1`): every `2`-positive linear map
`Φ : M_3(ℂ) →ₗ[ℂ] M_4(ℂ)` is decomposable and every `3 ⊗ 4` `IsPPT` operator lies in
`InSchmidtCone 2` if every KCKL canonical entangled `2 ⊗ 4` `IsPPT` operator `τ` admits an
`SR ≤ 2` vector `y = τ.mulVec v ∈ range(τ)` making `Re ⟨y, Q₀^{T_B} y⟩ < 0` for every nonzero
`Q₀ ≥ 0` supported in `ker(partialTransposeB τ)`. -/
theorem qutritQuquartQuestion39_of_kckl_ker_pt_witness_neg
    (hkckl_wit : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ → IsKCKLCanonical τ →
      ¬ HasOperatorRankAtMost 4 τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      ∀ Q₀ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        Q₀.PosSemidef → Q₀ ≠ 0 → Q₀ * partialTransposeB τ = 0 →
        ∃ v : Fin 2 × Fin 4 → ℂ,
          HasSchmidtRankAtMost 2 ((schurGraphMatrix D).mulVec (τ.mulVec v)) ∧
          (star (τ.mulVec v) ⬝ᵥ (partialTransposeB Q₀).mulVec (τ.mulVec v)).re < 0) :
    (∀ Φ : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 4) (Fin 4) ℂ,
      IsKPositive 2 Φ → IsDecomposableMap Φ) ∧
    (∀ ρ : Matrix (Fin 3 × Fin 4) (Fin 3 × Fin 4) ℂ,
      IsPPT ρ → InSchmidtCone 2 ρ) := by
  have hdesc_all : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → ¬ IsSeparable τ →
      ¬ HasOperatorRankAtMost 4 τ → ¬ HasOperatorRankAtMost 4 (partialTransposeB τ) →
      ∃ σ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ,
        σ ≠ 0 ∧ InSchmidtCone 2 (schurGraphDilate D σ) ∧ IsPPT (τ - σ) := by
    intro D τ hPPT hnot_sep hr4 hpt4
    obtain ⟨R, S, _, _, hRS, hSR, hP_c, hnot_sep_c, hcan_c, hrank_iff, hptrank_iff⟩ :=
      exists_kckl_canonical_congruence hPPT hnot_sep
    let τ_c := localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) R τ
    let D_c : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ := fun i => Sᴴ * D i * Rᴴ
    obtain ⟨σ_c, hσ_c_ne, hσ_c_cone, hsub_c_ppt⟩ :=
      exists_ppt_descent_of_forall_ker_pt_witness_neg D_c hP_c
        (fun h => hr4 ((hrank_iff 4).mp h))
        (hkckl_wit D_c τ_c hP_c hnot_sep_c hcan_c
          (fun h => hr4 ((hrank_iff 4).mp h))
          (fun h => hpt4 ((hptrank_iff 4).mp h)))
    let σ := localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) S σ_c
    have hinv_σ : localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) R σ = σ_c := by
      dsimp [σ, localCongruence]
      have hK : kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) R *
          kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) S = 1 := by
        rw [kroneckerMap_mul, Matrix.mul_one, hRS, kroneckerMap_one]
      calc kroneckerMap 1 R * (kroneckerMap 1 S * σ_c * (kroneckerMap 1 S)ᴴ) * (kroneckerMap 1 R)ᴴ
          = (kroneckerMap 1 R * kroneckerMap 1 S) * σ_c * (kroneckerMap 1 R * kroneckerMap 1 S)ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = σ_c := by rw [hK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hinv_τ : localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) S τ_c = τ := by
      dsimp [τ_c, localCongruence]
      have hK : kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) S *
          kroneckerMap (1 : Matrix (Fin 2) (Fin 2) ℂ) R = 1 := by
        rw [kroneckerMap_mul, Matrix.mul_one, hSR, kroneckerMap_one]
      calc kroneckerMap 1 S * (kroneckerMap 1 R * τ * (kroneckerMap 1 R)ᴴ) * (kroneckerMap 1 S)ᴴ
          = (kroneckerMap 1 S * kroneckerMap 1 R) * τ * (kroneckerMap 1 S * kroneckerMap 1 R)ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = τ := by rw [hK, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    refine ⟨σ, fun h0 => hσ_c_ne (by rw [← hinv_σ, h0]; unfold localCongruence; simp),
      (inSchmidtCone_schurGraphDilate_localCongruence_right_iff D hSR hRS σ_c).mpr hσ_c_cone, ?_⟩
    have hsub_eq : τ - σ = localCongruence (1 : Matrix (Fin 2) (Fin 2) ℂ) S (τ_c - σ_c) := by
      rw [← hinv_τ]
      dsimp [σ, localCongruence]
      rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub_eq]
    exact isPPT_localCongruence 1 S hsub_c_ppt
  have hall : ∀ (D : Fin 2 → Matrix (Fin 4) (Fin 4) ℂ)
      (τ : Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) ℂ),
      IsPPT τ → InSchmidtCone 2 (schurGraphDilate D τ) := fun D τ hPPT =>
    inSchmidtCone_two_schurGraphDilate_of_forall_ppt_descent D (hdesc_all D) hPPT
  exact ⟨fun Φ h2 => isDecomposableMap_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
           (fun D τ hPPT _ _ _ => hall D τ hPPT) Φ h2,
         fun ρ hP => inSchmidtCone_two_fin3_fin4_of_forall_isPPT_twoByFour_schurGraphDilate
           (fun D τ hPPT _ _ _ => hall D τ hPPT) ρ hP⟩

end TruthMines.QuquartPPTSchmidtNumber
