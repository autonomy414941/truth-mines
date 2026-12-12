import TruthMines.FanSystemConicRigidity.ProjectiveConicRigidity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Defs

/-!
# Sharp Geometric Rigidity of Fan's System `D_2^{(1)}(H)` at `N = 6`

Over any field `K` with `(2 : K) ≠ 0`, Fan's zero-kernel criterion (`D_2^{(1)}(H)` in
`OqMDS_arXiv2`, Theorem `gl:zero-kernel`) guarantees `ker D_2^{(1)}(H) = 0` for `|H| ≥ 7`
in characteristic `3`. At the exact boundary `N = 6 = N_Fan - 1`, this module proves:

1. **Exact equivalence with Fan's ordered-pair normal equations**
   (`exists_nonzero_inFanKernelD21_iff_ordered`): skew-symmetric encoding `InFanKernelD21`
   has a nonzero solution iff Fan's unordered/ordered-pair system `InFanKernelD21Ordered` does.
2. **Sharp Geometric Rigidity over any field `K` with `(2 : K) ≠ 0`**
   (`fanKernelD21_nonzero_implies_liesOnConic`):
   if a 6-arc `v : Fin 6 → Fin 3 → K` in `PG(2, K)` has a nonzero vector in `ker D_2^{(1)}(v)`,
   then `v` lies on a nonzero conic.
3. **Complete exact characterization in characteristic `3`**
   (`fanKernelD21_nonzero_iff_liesOnConic_char_three`):
   over any field `K` with `[CharP K 3]`, a 6-arc `v` in `PG(2, K)` has a nonzero vector in
   `ker D_2^{(1)}(v)` if and only if `v` lies on a nonzero conic, witnessed explicitly by the
   homogeneous Pullagurla kernel vector (`pullagurlaHomVec` and
   `fanKernelD21_nonzero_of_momentCurve_char_three`).
-/

namespace TruthMines.FanSystemConicRigidity

open Finset Matrix

section FanSystemDefinitions

variable {K : Type*} [CommRing K]

/-- A skew-symmetric `6 × 6` array with zero diagonal. -/
def IsSkew6 (x : Fin 6 → Fin 6 → K) : Prop :=
  (∀ i : Fin 6, x i i = 0) ∧ (∀ i j : Fin 6, x j i = -x i j)

/-- Entry `x_{i, j} * det(v_u, v_i, v_j)` of Fan's system `D_2^{(1)}(v)`.
For skew-symmetric `x`, this is symmetric in `(i, j)`. -/
def fanEntry (v : Fin 6 → Fin 3 → K) (x : Fin 6 → Fin 6 → K) (u i j : Fin 6) : K :=
  x i j * det3 (v u) (v i) (v j)

theorem fanEntry_symm {v : Fin 6 → Fin 3 → K} {x : Fin 6 → Fin 6 → K}
    (hskew : IsSkew6 x) (u i j : Fin 6) :
    fanEntry v x u j i = fanEntry v x u i j := by
  rw [fanEntry, fanEntry, hskew.2 i j, det3_swap12]
  ring

/-- Membership in `ker D_2^{(1)}(v)` (skew-symmetric encoding): for every `u` and every
2-matching `{(a, b), (c, d)}` on four distinct vertices disjoint from `u`, the alternating
transversal sum vanishes. -/
def InFanKernelD21 (v : Fin 6 → Fin 3 → K) (x : Fin 6 → Fin 6 → K) : Prop :=
  IsSkew6 x ∧
    ∀ u a b c d : Fin 6,
      a ≠ u → b ≠ u → c ≠ u → d ≠ u →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      fanEntry v x u a c - fanEntry v x u a d - fanEntry v x u b c + fanEntry v x u b d = 0

/-- Direct ordered-pair term `y_{min i j, max i j} * det(v_u, v_{min i j}, v_{max i j})`
matching Fan's inherited-order convention for unordered 2-subsets `C = {i, j}` (`i < j`). -/
def fanTermOrdered (v : Fin 6 → Fin 3 → K) (y : Fin 6 → Fin 6 → K) (u i j : Fin 6) : K :=
  y (min i j) (max i j) * det3 (v u) (v (min i j)) (v (max i j))

/-- Fan's `ker D_2^{(1)}(v)` directly in unordered-pair (inherited-order) variables `y_{i, j}`
for `i < j`. -/
def InFanKernelD21Ordered (v : Fin 6 → Fin 3 → K) (y : Fin 6 → Fin 6 → K) : Prop :=
  ∀ u a b c d : Fin 6,
    a ≠ u → b ≠ u → c ≠ u → d ≠ u →
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    fanTermOrdered v y u a c - fanTermOrdered v y u a d -
      fanTermOrdered v y u b c + fanTermOrdered v y u b d = 0

/-- Exact equivalence between the skew-symmetric encoding `InFanKernelD21` and Fan's
inherited-order unordered-pair formulation `InFanKernelD21Ordered`. -/
theorem exists_nonzero_inFanKernelD21_iff_ordered (v : Fin 6 → Fin 3 → K) :
    (∃ x : Fin 6 → Fin 6 → K, InFanKernelD21 v x ∧ ∃ i j : Fin 6, x i j ≠ 0) ↔
      (∃ y : Fin 6 → Fin 6 → K, InFanKernelD21Ordered v y ∧ ∃ i j : Fin 6, i < j ∧ y i j ≠ 0) := by
  constructor
  · rintro ⟨x, ⟨hskew, hker⟩, i₀, j₀, hne⟩
    refine ⟨x, ?_, ?_⟩
    · intro u a b c d hau hbu hcu hdu hab hac had hbc hbd hcd
      have hterm : ∀ p q : Fin 6, p ≠ q → fanTermOrdered v x u p q = fanEntry v x u p q := by
        intro p q hpq
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · simp [fanTermOrdered, fanEntry, min_eq_left hlt.le, max_eq_right hlt.le]
        · rw [fanTermOrdered, min_eq_right hgt.le, max_eq_left hgt.le]
          exact fanEntry_symm hskew u p q
      rw [hterm a c hac, hterm a d had, hterm b c hbc, hterm b d hbd]
      exact hker u a b c d hau hbu hcu hdu hab hac had hbc hbd hcd
    · have hij : i₀ ≠ j₀ := by
        intro heq; subst heq; exact hne (hskew.1 i₀)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨i₀, j₀, hlt, hne⟩
      · refine ⟨j₀, i₀, hgt, ?_⟩
        rw [hskew.2 i₀ j₀]
        exact neg_ne_zero.mpr hne
  · rintro ⟨y, hker, i₀, j₀, hlt₀, hne₀⟩
    let x : Fin 6 → Fin 6 → K := fun i j =>
      if i < j then y i j else if j < i then -y j i else 0
    have hskew : IsSkew6 x := by
      constructor
      · intro i; simp [x]
      · intro i j
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [x, hlt, not_lt.mpr hlt.le]
        · simp [x]
        · simp [x, hgt, not_lt.mpr hgt.le]
    refine ⟨x, ⟨hskew, ?_⟩, i₀, j₀, ?_⟩
    · intro u a b c d hau hbu hcu hdu hab hac had hbc hbd hcd
      have hterm : ∀ p q : Fin 6, p ≠ q → fanEntry v x u p q = fanTermOrdered v y u p q := by
        intro p q hpq
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · simp [fanEntry, fanTermOrdered, x, hlt, min_eq_left hlt.le, max_eq_right hlt.le]
        · have hnot : ¬ p < q := not_lt.mpr hgt.le
          simp only [fanEntry, fanTermOrdered, x, hnot, hgt, ↓reduceIte,
            min_eq_right hgt.le, max_eq_left hgt.le]
          rw [det3_swap12]
          ring
      rw [hterm a c hac, hterm a d had, hterm b c hbc, hterm b d hbd]
      exact hker u a b c d hau hbu hcu hdu hab hac had hbc hbd hcd
    · simp [x, hlt₀, hne₀]

end FanSystemDefinitions

section ProjectiveInvarianceAndAdditiveDecomp

variable {K : Type*} [Field K]

/-- Projective invariance of `ker D_2^{(1)}(v)` under `P ∈ GL₃(K)` and nonzero column scalings
`s : Fin 6 → K` (`x'_{i, j} = (s_i s_j)⁻¹ x_{i, j}`). -/
theorem inFanKernelD21_transform {v : Fin 6 → Fin 3 → K} {P : Matrix (Fin 3) (Fin 3) K}
    {s : Fin 6 → K} (hP : P.det ≠ 0) (hs : ∀ i, s i ≠ 0) :
    (∃ x : Fin 6 → Fin 6 → K, InFanKernelD21 (fun i => s i • P.mulVec (v i)) x ∧
        ∃ i j : Fin 6, x i j ≠ 0) ↔
      (∃ x : Fin 6 → Fin 6 → K, InFanKernelD21 v x ∧ ∃ i j : Fin 6, x i j ≠ 0) := by
  have forward : ∀ {v₁ v₂ : Fin 6 → Fin 3 → K} {Q : Matrix (Fin 3) (Fin 3) K} {t : Fin 6 → K},
      Q.det ≠ 0 → (∀ i, t i ≠ 0) → (∀ i, v₂ i = t i • Q.mulVec (v₁ i)) →
      (∃ x, InFanKernelD21 v₁ x ∧ ∃ i j, x i j ≠ 0) →
      (∃ x, InFanKernelD21 v₂ x ∧ ∃ i j, x i j ≠ 0) := by
    rintro v₁ v₂ Q t _ ht hv2 ⟨x, ⟨hskew, hker⟩, i₀, j₀, hne⟩
    let x' : Fin 6 → Fin 6 → K := fun i j => (t i * t j)⁻¹ * x i j
    refine ⟨x', ⟨?_, ?_⟩, i₀, j₀, ?_⟩
    · constructor
      · intro i; simp [x', hskew.1 i]
      · intro i j; simp only [x', hskew.2 i j]; ring
    · intro u a b c d hau hbu hcu hdu hab hac had hbc hbd hcd
      have hentry : ∀ p q : Fin 6,
          fanEntry v₂ x' u p q = (t u * Q.det) * fanEntry v₁ x u p q := by
        intro p q
        simp only [fanEntry, x', hv2, det3_smul_left, det3_smul_mid, det3_smul_right, det3_mulVec]
        have hp : t p ≠ 0 := ht p
        have hq : t q ≠ 0 := ht q
        field_simp [hp, hq]
      rw [hentry a c, hentry a d, hentry b c, hentry b d]
      have h0 := hker u a b c d hau hbu hcu hdu hab hac had hbc hbd hcd
      linear_combination (t u * Q.det) * h0
    · exact mul_ne_zero (inv_ne_zero (mul_ne_zero (ht i₀) (ht j₀))) hne
  have hPu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  have hPinv_det : P⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hP
  constructor
  · apply forward hPinv_det (fun i => inv_ne_zero (hs i))
    intro i
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hPu,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ (hs i), one_smul]
  · exact forward hP hs (fun _ => rfl)

private def pick3Avoid1 (u : Fin 6) : Fin 6 × Fin 6 × Fin 6 :=
  if u = 0 then (1, 2, 3)
  else if u = 1 then (0, 2, 3)
  else if u = 2 then (0, 1, 3)
  else (0, 1, 2)

private theorem pick3Avoid1_spec (u : Fin 6) :
    let t := pick3Avoid1 u
    t.1 ≠ u ∧ t.2.1 ≠ u ∧ t.2.2 ≠ u ∧
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
  fin_cases u <;> decide

/-- Over any field `K` with `(2 : K) ≠ 0`, any symmetric function `f` on the 5-element set
`Fin 6 \ {u}` that is annihilated by all 2-matchings decomposes additively as
`f i j = b i + b j` for all distinct `i, j ≠ u`. -/
theorem exists_additive_of_matching_zero (h2 : (2 : K) ≠ 0) (u : Fin 6)
    (f : Fin 6 → Fin 6 → K) (hsym : ∀ i j, f j i = f i j)
    (hmatch : ∀ a b c d : Fin 6,
      a ≠ u → b ≠ u → c ≠ u → d ≠ u →
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      f a c - f a d - f b c + f b d = 0) :
    ∃ b : Fin 6 → K, ∀ i j : Fin 6, i ≠ u → j ≠ u → i ≠ j → f i j = b i + b j := by
  obtain ⟨hpu, hqu, hru, hpq, hpr, hqr⟩ := pick3Avoid1_spec u
  set p := (pick3Avoid1 u).1
  set q := (pick3Avoid1 u).2.1
  set r := (pick3Avoid1 u).2.2
  set bp : K := (f p q + f p r - f q r) * (2 : K)⁻¹
  have h2bp : (2 : K) * bp = f p q + f p r - f q r := by
    simp only [bp]; field_simp [h2]
  let b : Fin 6 → K := fun i => if i = p then bp else f p i - bp
  -- Helper for any s ∉ {u, p, q, r}: f q s = f p s - f p r + f q r and
  -- f r s = f p s - f p q + f q r.
  have hqs : ∀ s : Fin 6, s ≠ u → s ≠ p → s ≠ q → s ≠ r →
      f q s = f p s - f p r + f q r := by
    intro s hsu hsp hsq hsr
    have hm := hmatch p q r s hpu hqu hru hsu hpq hpr hsp.symm hqr hsq.symm hsr.symm
    linear_combination hm
  have hrs : ∀ s : Fin 6, s ≠ u → s ≠ p → s ≠ q → s ≠ r →
      f r s = f p s - f p q + f q r := by
    intro s hsu hsp hsq hsr
    have hm := hmatch p r q s hpu hru hqu hsu hpr hpq hsp.symm hqr.symm hsr.symm hsq.symm
    have hsym_rq : f r q = f q r := hsym q r
    linear_combination hm + hsym_rq
  refine ⟨b, ?_⟩
  intro i j hiu hju hij
  by_cases hip : i = p
  · rw [hip]
    have hjp : j ≠ p := by rw [← hip]; exact hij.symm
    simp [b, hjp]
  · by_cases hjp : j = p
    · rw [hjp, hsym p i]
      simp [b, hip]
    · -- Now i ≠ p and j ≠ p, so b i + b j = f p i + f p j - 2 * bp.
      have hbi : b i = f p i - bp := by simp [b, hip]
      have hbj : b j = f p j - bp := by simp [b, hjp]
      rw [hbi, hbj]
      by_cases hiq : i = q
      · rw [hiq]
        by_cases hjr : j = r
        · rw [hjr]; linear_combination h2bp
        · have hjq : j ≠ q := by rw [← hiq]; exact hij.symm
          have h1 := hqs j hju hjp hjq hjr
          linear_combination h1 + h2bp
      · by_cases hjq : j = q
        · rw [hjq]
          by_cases hir : i = r
          · rw [hir, hsym q r]; linear_combination h2bp
          · have h1 := hqs i hiu hip hiq hir
            rw [hsym q i]; linear_combination h1 + h2bp
        · by_cases hir : i = r
          · rw [hir]
            have hjr : j ≠ r := by rw [← hir]; exact hij.symm
            have h1 := hrs j hju hjp hjq hjr
            linear_combination h1 + h2bp
          · by_cases hjr : j = r
            · rw [hjr]
              have h1 := hrs i hiu hip hiq hir
              rw [hsym r i]; linear_combination h1 + h2bp
            · -- Neither i nor j is in {p, q, r}, so p, i, q, j are four distinct elements ≠ u.
              have hm := hmatch p i q j hpu hiu hqu hju (Ne.symm hip) hpq (Ne.symm hjp)
                hiq hij (Ne.symm hjq)
              have hqi := hqs i hiu hip hiq hir
              have hsym_iq : f i q = f q i := hsym q i
              linear_combination hm + hsym_iq + hqi + h2bp

end ProjectiveInvarianceAndAdditiveDecomp

section GaleDualAndRigidity

variable {K : Type*} [Field K]

/-- Explicit Gale dual of `framed6 a b c d` in `K³`. -/
def galeDualFramed (a b c d : K) : Fin 6 → Fin 3 → K :=
  ![ ![-1, -1, -1], ![-1, -a, -c], ![-1, -b, -d], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]

/-- Gale balance identity: every linear form `z ↦ α₀ z₀ + α₁ z₁ + α₂ z₂` evaluated on
`framed6 a b c d` annihilates `galeDualFramed a b c d`. -/
theorem galeDualFramed_balance (a b c d α₀ α₁ α₂ : K) :
    ∑ u : Fin 6,
      (α₀ * framed6 a b c d u 0 + α₁ * framed6 a b c d u 1 + α₂ * framed6 a b c d u 2) •
        galeDualFramed a b c d u = 0 := by
  funext m
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Fin.sum_univ_six]
  fin_cases m <;> simp [framed6, galeDualFramed] <;> ring

/-- Exact Gale kernel characterization: any linear dependence `∑ u, β u • w u = 0` on
`w = galeDualFramed a b c d` is the evaluation of a linear form on `framed6 a b c d`. -/
theorem galeDualFramed_kernel_eq_linForm {a b c d : K} {β : Fin 6 → K}
    (hdep : ∑ u : Fin 6, β u • galeDualFramed a b c d u = 0) (u : Fin 6) :
    β u = β 0 * framed6 a b c d u 0 + β 1 * framed6 a b c d u 1 + β 2 * framed6 a b c d u 2 := by
  have hm : ∀ m : Fin 3, (∑ i : Fin 6, β i • galeDualFramed a b c d i) m = 0 := fun m => by
    rw [hdep]; rfl
  have h0 := hm 0
  have h1 := hm 1
  have h2 := hm 2
  simp [Fin.sum_univ_six, galeDualFramed] at h0 h1 h2
  fin_cases u <;> simp [framed6]
  · linear_combination h0
  · linear_combination h1
  · linear_combination h2

private theorem linForm_eq_of_three_indep {α β : Fin 3 → K} {p q r : Fin 3 → K}
    (hdet : det3 p q r ≠ 0)
    (hp : α 0 * p 0 + α 1 * p 1 + α 2 * p 2 = β 0 * p 0 + β 1 * p 1 + β 2 * p 2)
    (hq : α 0 * q 0 + α 1 * q 1 + α 2 * q 2 = β 0 * q 0 + β 1 * q 1 + β 2 * q 2)
    (hr : α 0 * r 0 + α 1 * r 1 + α 2 * r 2 = β 0 * r 0 + β 1 * r 1 + β 2 * r 2)
    (z : Fin 3 → K) :
    α 0 * z 0 + α 1 * z 1 + α 2 * z 2 = β 0 * z 0 + β 1 * z 1 + β 2 * z 2 := by
  let M : Matrix (Fin 3) (Fin 3) K := Matrix.of ![p, q, r]
  have hMdet : M.det ≠ 0 := by
    rw [← det3_eq_matrix_det]; exact hdet
  let diff : Fin 3 → K := fun k => α k - β k
  have hMdiff : M.mulVec diff = 0 := by
    funext m
    fin_cases m <;> simp [M, diff, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · linear_combination hp
    · linear_combination hq
    · linear_combination hr
  have hdiff0 : diff = 0 := by
    have h := congr_arg M⁻¹.mulVec hMdiff
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hMdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h
    exact h
  have h0 : α 0 - β 0 = 0 := congr_fun hdiff0 0
  have h1 : α 1 - β 1 = 0 := congr_fun hdiff0 1
  have h2 : α 2 - β 2 = 0 := congr_fun hdiff0 2
  linear_combination z 0 * h0 + z 1 * h1 + z 2 * h2

private theorem exists_three_avoid2 (i j : Fin 6) (hij : i ≠ j) :
    ∃ p q r : Fin 6,
      p ≠ i ∧ p ≠ j ∧ q ≠ i ∧ q ≠ j ∧ r ≠ i ∧ r ≠ j ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  revert i j hij
  decide

/-- The Gale dual `galeDualFramed a b c d` is a signed permutation of `framed6 a c b d`. -/
theorem hasNontrivialSumInSpan_galeDual_implies_framedSwap {a b c d : K}
    (h : HasNontrivialSumInSpan (galeDualFramed a b c d)) :
    HasNontrivialSumInSpan (framed6 a c b d) := by
  rcases h with ⟨f, hinc, hnt⟩
  let σ : Fin 6 → Fin 6 := ![3, 4, 5, 0, 1, 2]
  let sgn : Fin 6 → K := ![1, 1, 1, -1, -1, -1]
  have hσ_inv : ∀ i : Fin 6, σ (σ i) = i := by decide
  have hsgn_ne : ∀ i : Fin 6, sgn i ≠ 0 := by
    intro i; fin_cases i <;> simp [sgn]
  have hw_eq : ∀ i : Fin 6, framed6 a c b d i = sgn i • galeDualFramed a b c d (σ i) := by
    intro i
    fin_cases i <;> funext m <;> fin_cases m <;> simp [framed6, galeDualFramed, σ, sgn]
  refine ⟨fun i => f (σ i), ?_, ?_⟩
  · intro i j hij
    have hσij : σ i ≠ σ j := by
      intro heq
      have := congr_arg σ heq
      rw [hσ_inv i, hσ_inv j] at this
      exact hij this
    rw [hw_eq i, hw_eq j, det3_smul_left, det3_smul_mid, hinc (σ i) (σ j) hσij]
    ring
  · intro htriv
    apply hnt
    intro i
    rcases htriv (σ i) with ⟨t, ht⟩
    dsimp only at ht
    rw [hσ_inv i, hw_eq (σ i), hσ_inv i, smul_smul] at ht
    exact ⟨t * sgn (σ i), ht⟩

/-- Framed rigidity theorem: if `framed6 a b c d` is a 6-arc over a field `K` with `(2 : K) ≠ 0`
and `ker D_2^{(1)}(framed6 a b c d)` contains a nonzero vector, then `framed6 a b c d` lies on a
nonzero conic. -/
theorem framed6_fanKernelD21_nonzero_implies_liesOnConic (h2 : (2 : K) ≠ 0) {a b c d : K}
    (harc : IsArc6 (framed6 a b c d))
    {x : Fin 6 → Fin 6 → K} (hker : InFanKernelD21 (framed6 a b c d) x)
    (hxne : ∃ i j : Fin 6, x i j ≠ 0) :
    LiesOnConic (framed6 a b c d) := by
  let v := framed6 a b c d
  let w := galeDualFramed a b c d
  -- Step 1: decompose each slice u into b u i + b u j.
  have hex_b : ∀ u : Fin 6, ∃ bu : Fin 6 → K,
      ∀ i j : Fin 6, i ≠ u → j ≠ u → i ≠ j → fanEntry v x u i j = bu i + bu j := fun u =>
    exists_additive_of_matching_zero h2 u (fun i j => fanEntry v x u i j)
      (fun i j => fanEntry_symm hker.1 u i j)
      (fun a' b' c' d' => hker.2 u a' b' c' d')
  let bVal : Fin 6 → Fin 6 → K := fun u => Classical.choose (hex_b u)
  have hbVal : ∀ u i j : Fin 6, i ≠ u → j ≠ u → i ≠ j →
      x i j * det3 (v u) (v i) (v j) = bVal u i + bVal u j := fun u => Classical.choose_spec (hex_b u)
  -- Step 2: push forward to Gale dual vectors C i := ∑_{u ≠ i} bVal u i • w u.
  let C : Fin 6 → Fin 3 → K := fun i => ∑ u ∈ Finset.univ.erase i, bVal u i • w u
  have hC_inc : ∀ i j : Fin 6, i ≠ j → det3 (w i) (w j) (C i + C j) = 0 := by
    intro i j hij
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hCi : C i = bVal j i • w j + ∑ u ∈ (Finset.univ.erase i).erase j, bVal u i • w u := by
      simp only [C]
      exact (Finset.add_sum_erase (Finset.univ.erase i) (fun u => bVal u i • w u) hj_mem).symm
    have hCj : C j = bVal i j • w i + ∑ u ∈ (Finset.univ.erase i).erase j, bVal u j • w u := by
      simp only [C]
      rw [← Finset.add_sum_erase (Finset.univ.erase j) (fun u => bVal u j • w u) hi_mem,
        Finset.erase_right_comm]
    have hsum_zero : ∑ u ∈ (Finset.univ.erase i).erase j, (bVal u i + bVal u j) • w u = 0 := by
      have hfull : ∑ u : Fin 6, (x i j * det3 (v u) (v i) (v j)) • w u = 0 := by
        have hlin := galeDualFramed_balance a b c d
          (x i j * (v i 1 * v j 2 - v i 2 * v j 1))
          (-(x i j * (v i 0 * v j 2 - v i 2 * v j 0)))
          (x i j * (v i 0 * v j 1 - v i 1 * v j 0))
        convert hlin using 2 with u
        congr 1
        simp only [det3, v]
        ring
      have hterm_eq : ∀ u ∈ (Finset.univ.erase i).erase j,
          (bVal u i + bVal u j) • w u = (x i j * det3 (v u) (v i) (v j)) • w u := by
        intro u hu
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu
        rw [← hbVal u i j hu.2.symm hu.1.symm hij]
      rw [Finset.sum_congr rfl hterm_eq]
      have h1 := Finset.add_sum_erase (Finset.univ.erase i)
        (fun u => (x i j * det3 (v u) (v i) (v j)) • w u) hj_mem
      have h2' := Finset.add_sum_erase Finset.univ
        (fun u => (x i j * det3 (v u) (v i) (v j)) • w u) (Finset.mem_univ i)
      rw [det3_self_left_mid, mul_zero, zero_smul, zero_add] at h2'
      rw [det3_self_left_right, mul_zero, zero_smul, zero_add] at h1
      rw [h1, h2', hfull]
    have hCij : C i + C j = bVal i j • w i + bVal j i • w j := by
      rw [hCi, hCj]
      have hcomb :
          (bVal j i • w j + ∑ u ∈ (Finset.univ.erase i).erase j, bVal u i • w u) +
            (bVal i j • w i + ∑ u ∈ (Finset.univ.erase i).erase j, bVal u j • w u) =
          (bVal i j • w i + bVal j i • w j) +
            ∑ u ∈ (Finset.univ.erase i).erase j, (bVal u i + bVal u j) • w u := by
        rw [add_add_add_comm, ← Finset.sum_add_distrib]
        have hadd : ∑ u ∈ (Finset.univ.erase i).erase j, (bVal u i • w u + bVal u j • w u) =
            ∑ u ∈ (Finset.univ.erase i).erase j, (bVal u i + bVal u j) • w u :=
          Finset.sum_congr rfl (fun u _ => (add_smul _ _ _).symm)
        rw [hadd, add_comm (bVal j i • w j)]
      rw [hcomb, hsum_zero, add_zero]
    rw [hCij, det3_add_right, det3_smul_right, det3_smul_right,
      det3_self_left_right, det3_self_mid_right]
    ring
  -- Step 3: prove C is nontrivial (trivial C forces x = 0).
  have hC_nt : ¬ (∀ i : Fin 6, ∃ lam : K, C i = lam • w i) := by
    intro htriv
    let lam : Fin 6 → K := fun i => Classical.choose (htriv i)
    have hlam : ∀ i : Fin 6, C i = lam i • w i := fun i => Classical.choose_spec (htriv i)
    let bt : Fin 6 → Fin 6 → K := fun u i => if u = i then -lam i else bVal u i
    have hdep : ∀ i : Fin 6, ∑ u : Fin 6, bt u i • w u = 0 := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ (fun u => bt u i • w u) (Finset.mem_univ i)]
      have herase : ∑ u ∈ Finset.univ.erase i, bt u i • w u = C i := by
        refine Finset.sum_congr rfl ?_
        intro u hu
        have hui : u ≠ i := (Finset.mem_erase.mp hu).1
        simp [bt, hui]
      rw [herase, hlam i]
      simp [bt]
    let ℓ : Fin 6 → Fin 3 → K := fun i m => bt (Fin.castLE (by decide) m) i
    have hbt_lin : ∀ u i : Fin 6, bt u i = ℓ i 0 * v u 0 + ℓ i 1 * v u 1 + ℓ i 2 * v u 2 := by
      intro u i
      simpa [ℓ, v] using galeDualFramed_kernel_eq_linForm (hdep i) u
    -- For any i ≠ j, the linear form (ℓ i + ℓ j) equals x i j * det3 · (v i) (v j) on all of K³.
    have hsum_eq : ∀ i j : Fin 6, i ≠ j → ∀ z : Fin 3 → K,
        (ℓ i 0 + ℓ j 0) * z 0 + (ℓ i 1 + ℓ j 1) * z 1 + (ℓ i 2 + ℓ j 2) * z 2 =
          x i j * det3 z (v i) (v j) := by
      intro i j hij z
      rcases exists_three_avoid2 i j hij with ⟨p, q, r, hpi, hpj, hqi, hqj, hri, hrj, hpq, hpr, hqr⟩
      let β : Fin 3 → K := ![
        x i j * (v i 1 * v j 2 - v i 2 * v j 1),
        -(x i j * (v i 0 * v j 2 - v i 2 * v j 0)),
        x i j * (v i 0 * v j 1 - v i 1 * v j 0)
      ]
      have hβ : ∀ z' : Fin 3 → K,
          β 0 * z' 0 + β 1 * z' 1 + β 2 * z' 2 = x i j * det3 z' (v i) (v j) := by
        intro z'; simp only [β, det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      have hagree : ∀ u : Fin 6, u ≠ i → u ≠ j →
          (ℓ i 0 + ℓ j 0) * v u 0 + (ℓ i 1 + ℓ j 1) * v u 1 + (ℓ i 2 + ℓ j 2) * v u 2 =
            β 0 * v u 0 + β 1 * v u 1 + β 2 * v u 2 := by
        intro u hui huj
        rw [hβ (v u), hbVal u i j hui.symm huj.symm hij]
        have hi_eq : bVal u i = ℓ i 0 * v u 0 + ℓ i 1 * v u 1 + ℓ i 2 * v u 2 := by
          have := hbt_lin u i; simp [bt, hui] at this; exact this
        have hj_eq : bVal u j = ℓ j 0 * v u 0 + ℓ j 1 * v u 1 + ℓ j 2 * v u 2 := by
          have := hbt_lin u j; simp [bt, huj] at this; exact this
        rw [hi_eq, hj_eq]; ring
      rw [← hβ z]
      exact linForm_eq_of_three_indep (α := fun m => ℓ i m + ℓ j m) (β := β)
        (harc p q r hpq hpr hqr) (hagree p hpi hpj) (hagree q hqi hqj) (hagree r hri hrj) z
    -- Evaluate at z = v i: ℓ j (v i) = -ℓ i (v i) for all i ≠ j.
    have hneg : ∀ i j : Fin 6, i ≠ j →
        ℓ j 0 * v i 0 + ℓ j 1 * v i 1 + ℓ j 2 * v i 2 =
          -(ℓ i 0 * v i 0 + ℓ i 1 * v i 1 + ℓ i 2 * v i 2) := by
      intro i j hij
      have h := hsum_eq i j hij (v i)
      rw [det3_self_left_mid, mul_zero] at h
      linear_combination h
    -- All linear forms ℓ j are equal.
    have hℓ_eq : ∀ j₁ j₂ : Fin 6, ∀ z : Fin 3 → K,
        ℓ j₁ 0 * z 0 + ℓ j₁ 1 * z 1 + ℓ j₁ 2 * z 2 =
          ℓ j₂ 0 * z 0 + ℓ j₂ 1 * z 1 + ℓ j₂ 2 * z 2 := by
      intro j₁ j₂ z
      by_cases hj : j₁ = j₂
      · subst hj; rfl
      · rcases exists_three_avoid2 j₁ j₂ hj with
          ⟨p, q, r, hp1, hp2, hq1, hq2, hr1, hr2, hpq, hpr, hqr⟩
        exact linForm_eq_of_three_indep (harc p q r hpq hpr hqr)
          (by rw [hneg p j₁ hp1, hneg p j₂ hp2])
          (by rw [hneg q j₁ hq1, hneg q j₂ hq2])
          (by rw [hneg r j₁ hr1, hneg r j₂ hr2]) z
    -- Hence 2 * ℓ i (v i) = 0, so ℓ i (v u) = 0 for all i, u.
    have hℓ_zero : ∀ i u : Fin 6, ℓ i 0 * v u 0 + ℓ i 1 * v u 1 + ℓ i 2 * v u 2 = 0 := by
      intro i u
      rw [hℓ_eq i u (v u)]
      have hex_j : ∃ j : Fin 6, j ≠ u := by
        fin_cases u <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩;
          exact ⟨0, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
      rcases hex_j with ⟨j, hju⟩
      have h1 := hneg u j hju.symm
      have h2' := hℓ_eq j u (v u)
      have hmul : (2 : K) * (ℓ u 0 * v u 0 + ℓ u 1 * v u 1 + ℓ u 2 * v u 2) = 0 := by
        linear_combination h1 - h2'
      exact (mul_eq_zero.mp hmul).resolve_left h2
    -- This forces x i j = 0 for all i, j, contradicting hxne.
    rcases hxne with ⟨i₀, j₀, hne⟩
    have hij : i₀ ≠ j₀ := by
      intro heq; subst heq; exact hne (hker.1.1 i₀)
    rcases exists_three_avoid2 i₀ j₀ hij with ⟨p, _, _, hpi, hpj, _, _, _, _, _, _, _⟩
    have hval := hsum_eq i₀ j₀ hij (v p)
    have h0i := hℓ_zero i₀ p
    have h0j := hℓ_zero j₀ p
    have hprod : x i₀ j₀ * det3 (v p) (v i₀) (v j₀) = 0 := by
      linear_combination -hval + h0i + h0j
    exact hne ((mul_eq_zero.mp hprod).resolve_right (harc p i₀ j₀ hpi hpj hij))
  -- Step 4: apply projective conic rigidity to the Gale dual w = framed6 a c b d (up to swap).
  have hspan_swap : HasNontrivialSumInSpan (framed6 a c b d) :=
    hasNontrivialSumInSpan_galeDual_implies_framedSwap ⟨C, hC_inc, hC_nt⟩
  have hconic_swap : LiesOnConic (framed6 a c b d) :=
    (framed6_sumInSpan_iff_liesOnConic h2).mp hspan_swap
  -- Extract framedConicDet a c b d = 0 using c - a ≠ 0 (from harc 2 4 5), then use symmetry!
  rcases hconic_swap with ⟨Q, hQ, hval⟩
  have h00 : Q.q00 = 0 := by simpa [framed6, QuadForm3.eval] using hval 0
  have h11 : Q.q11 = 0 := by simpa [framed6, QuadForm3.eval] using hval 1
  have h22 : Q.q22 = 0 := by simpa [framed6, QuadForm3.eval] using hval 2
  have h3 : Q.q01 + Q.q02 + Q.q12 = 0 := by
    have := hval 3; simp [framed6, QuadForm3.eval, h00, h11, h22] at this; exact this
  have h4 : a * Q.q01 + c * Q.q02 + a * c * Q.q12 = 0 := by
    have := hval 4; simp [framed6, QuadForm3.eval, h00, h11, h22] at this
    linear_combination this
  have h5 : b * Q.q01 + d * Q.q02 + b * d * Q.q12 = 0 := by
    have := hval 5; simp [framed6, QuadForm3.eval, h00, h11, h22] at this
    linear_combination this
  have hca : c - a ≠ 0 := by
    have h := harc 2 4 5 (by decide) (by decide) (by decide)
    simpa [framed6, det3] using h
  have h1 : (c - a) * Q.q02 + a * (c - 1) * Q.q12 = 0 := by linear_combination h4 - a * h3
  have h2' : (c - a) * Q.q01 - c * (a - 1) * Q.q12 = 0 := by linear_combination c * h3 - h4
  have hq12 : Q.q12 ≠ 0 := by
    intro hq12
    rw [hq12, mul_zero, add_zero] at h1
    rw [hq12, mul_zero, sub_zero] at h2'
    have hq02 : Q.q02 = 0 := (mul_eq_zero.mp h1).resolve_left hca
    have hq01 : Q.q01 = 0 := (mul_eq_zero.mp h2').resolve_left hca
    rcases hQ with h | h | h | h | h | h
    · exact h h00
    · exact h h11
    · exact h h22
    · exact h hq01
    · exact h hq02
    · exact h hq12
  have hdet_swap : framedConicDet a c b d = 0 := by
    have hcomb : framedConicDet a c b d * Q.q12 = 0 := by
      have hmul : (c - a) * (b * Q.q01 + d * Q.q02 + b * d * Q.q12) -
          b * ((c - a) * Q.q01 - c * (a - 1) * Q.q12) -
          d * ((c - a) * Q.q02 + a * (c - 1) * Q.q12) =
          framedConicDet a c b d * Q.q12 := by
        simp [framedConicDet]; ring
      linear_combination -hmul + (c - a) * h5 - b * h2' - d * h1
    exact (mul_eq_zero.mp hcomb).resolve_right hq12
  have hdet : framedConicDet a b c d = 0 := by
    have hsym : framedConicDet a b c d = framedConicDet a c b d := by
      simp [framedConicDet]; ring
    rw [hsym, hdet_swap]
  exact (framed6_liesOnConic_iff_det_eq_zero harc).mpr hdet

/-- **Sharp Geometric Rigidity of Fan's System `D_2^{(1)}(H)` at `N = 6`.**
Over any field `K` with `(2 : K) ≠ 0`, if a 6-arc `v : Fin 6 → Fin 3 → K` in `PG(2, K)` has a
nonzero vector in `ker D_2^{(1)}(v)`, then `v` lies on a nonzero conic. -/
theorem fanKernelD21_nonzero_implies_liesOnConic (h2 : (2 : K) ≠ 0) {v : Fin 6 → Fin 3 → K}
    (hv : IsArc6 v) {x : Fin 6 → Fin 6 → K} (hker : InFanKernelD21 v x)
    (hxne : ∃ i j : Fin 6, x i j ≠ 0) :
    LiesOnConic v := by
  rcases exists_frame_transform hv with ⟨P, s, a, b, c, d, hP, hs, hfr⟩
  have hfn : (fun i => s i • P.mulVec (v i)) = framed6 a b c d := funext hfr
  have harc_fr : IsArc6 (framed6 a b c d) := by
    rw [← hfn]; exact isArc6_transform hP hs hv
  have hker_fr : ∃ x', InFanKernelD21 (framed6 a b c d) x' ∧ ∃ i j, x' i j ≠ 0 := by
    rw [← hfn]
    exact (inFanKernelD21_transform hP hs).mpr ⟨x, hker, hxne⟩
  rcases hker_fr with ⟨x', hx'ker, hx'ne⟩
  have hconic_fr : LiesOnConic (framed6 a b c d) :=
    framed6_fanKernelD21_nonzero_implies_liesOnConic h2 harc_fr hx'ker hx'ne
  rw [← hfn, liesOnConic_transform hP hs] at hconic_fr
  exact hconic_fr

end GaleDualAndRigidity

section CharacteristicThreeConverse

variable {K : Type*} [Field K]

/-- Homogeneous Veronese / conic embedding of six projective points `(u_i : w_i) ∈ PG(1, K)`. -/
def homConic6 (u w : Fin 6 → K) : Fin 6 → Fin 3 → K :=
  fun i => ![w i ^ 2, u i * w i, u i ^ 2]

/-- Affine moment curve `t ↦ (1, t, t²)` in `PG(2, K)`. -/
def momentCurve6 (t : Fin 6 → K) : Fin 6 → Fin 3 → K :=
  fun i => ![1, t i, t i ^ 2]

theorem det3_homConic6 (u w : Fin 6 → K) (i j k : Fin 6) :
    det3 (homConic6 u w i) (homConic6 u w j) (homConic6 u w k) =
      (u j * w i - u i * w j) * (u k * w i - u i * w k) * (u k * w j - u j * w k) := by
  simp [homConic6, det3]; ring

theorem isArc6_momentCurve6 {t : Fin 6 → K} (ht : Function.Injective t) :
    IsArc6 (momentCurve6 t) := by
  intro i j k hij hik hjk
  have hdet : det3 (momentCurve6 t i) (momentCurve6 t j) (momentCurve6 t k) =
      (t j - t i) * (t k - t i) * (t k - t j) := by
    simp [momentCurve6, det3]; ring
  rw [hdet]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (ht.ne hij.symm))
    (sub_ne_zero.mpr (ht.ne hik.symm))) (sub_ne_zero.mpr (ht.ne hjk.symm))

theorem liesOnConic_momentCurve6 (t : Fin 6 → K) : LiesOnConic (momentCurve6 t) := by
  refine ⟨⟨0, 1, 0, 0, -1, 0⟩, Or.inr (Or.inl one_ne_zero), ?_⟩
  intro i
  simp [momentCurve6, QuadForm3.eval]

/-- Elementary homogeneous symmetric polynomial of degree 2 in four pairs `(u_r, w_r)`. -/
def e2Hom4 (u1 w1 u2 w2 u3 w3 u4 w4 : K) : K :=
  u1 * u2 * w3 * w4 + u1 * u3 * w2 * w4 + u1 * u4 * w2 * w3 +
    u2 * u3 * w1 * w4 + u2 * u4 * w1 * w3 + u3 * u4 * w1 * w2

/-- Ordered-pair double sum `2 * E_2(T)` of the homogeneous degree-2 symmetric polynomial on
a subset `T ⊆ Fin 6`. -/
def e2HomDouble (u w : Fin 6 → K) (T : Finset (Fin 6)) : K :=
  ∑ p ∈ T, ∑ q ∈ T.erase p, u p * u q * ∏ r ∈ (T.erase p).erase q, w r

theorem e2HomDouble_four (u w : Fin 6 → K) {a b c d : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    e2HomDouble u w {a, b, c, d} =
      2 * e2Hom4 (u a) (w a) (u b) (w b) (u c) (w c) (u d) (w d) := by
  simp only [e2HomDouble, e2Hom4]
  have h1 : ({a, b, c, d} : Finset (Fin 6)).erase a = {b, c, d} :=
    Finset.erase_insert (by simp [hab, hac, had])
  have h2 : ({a, b, c, d} : Finset (Fin 6)).erase b = {a, c, d} := by
    rw [Finset.insert_comm a b, Finset.erase_insert (by simp [hab.symm, hbc, hbd])]
  have h3 : ({a, b, c, d} : Finset (Fin 6)).erase c = {a, b, d} := by
    have hsw : ({a, b, c, d} : Finset (Fin 6)) = {c, a, b, d} := by ext x; simp; tauto
    rw [hsw, Finset.erase_insert (by simp [hac.symm, hbc.symm, hcd])]
  have h4 : ({a, b, c, d} : Finset (Fin 6)).erase d = {a, b, c} := by
    have hsw : ({a, b, c, d} : Finset (Fin 6)) = {d, a, b, c} := by ext x; simp; tauto
    rw [hsw, Finset.erase_insert (by simp [had.symm, hbd.symm, hcd.symm])]
  have hsum4 : ∀ (f : Fin 6 → K),
      ∑ p ∈ ({a, b, c, d} : Finset (Fin 6)), f p = f a + f b + f c + f d := by
    intro f
    rw [Finset.sum_insert (by simp [hab, hac, had]),
      Finset.sum_insert (by simp [hbc, hbd]),
      Finset.sum_insert (by simp [hcd]), Finset.sum_singleton]
    ring
  have hsum3 : ∀ {x y z : Fin 6} (f : Fin 6 → K), x ≠ y → x ≠ z → y ≠ z →
      ∑ p ∈ ({x, y, z} : Finset (Fin 6)), f p = f x + f y + f z := by
    intro x y z f hxy hxz hyz
    rw [Finset.sum_insert (by simp [hxy, hxz]),
      Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    ring
  have hprod2 : ∀ {x y : Fin 6}, x ≠ y →
      ∏ r ∈ ({x, y} : Finset (Fin 6)), w r = w x * w y := by
    intro x y hxy
    rw [Finset.prod_insert (by simp [hxy]), Finset.prod_singleton]
  have he3 : ∀ {x y z : Fin 6}, x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin 6)).erase x = {y, z} ∧
      ({x, y, z} : Finset (Fin 6)).erase y = {x, z} ∧
      ({x, y, z} : Finset (Fin 6)).erase z = {x, y} := by
    intro x y z hxy hxz hyz
    refine ⟨Finset.erase_insert (by simp [hxy, hxz]), ?_, ?_⟩
    · rw [Finset.insert_comm x y, Finset.erase_insert (by simp [hxy.symm, hyz])]
    · have hsw : ({x, y, z} : Finset (Fin 6)) = {z, x, y} := by ext t; simp; tauto
      rw [hsw, Finset.erase_insert (by simp [hxz.symm, hyz.symm])]
  rw [hsum4]
  rw [h1, h2, h3, h4]
  rw [hsum3 _ hbc hbd hcd, hsum3 _ hac had hcd, hsum3 _ hab had hbd, hsum3 _ hab hac hbc]
  obtain ⟨ha1, ha2, ha3⟩ := he3 hbc hbd hcd
  obtain ⟨hb1, hb2, hb3⟩ := he3 hac had hcd
  obtain ⟨hc1, hc2, hc3⟩ := he3 hab had hbd
  obtain ⟨hd1, hd2, hd3⟩ := he3 hab hac hbc
  rw [ha1, ha2, ha3, hb1, hb2, hb3, hc1, hc2, hc3, hd1, hd2, hd3]
  rw [hprod2 hcd, hprod2 hbd, hprod2 hbc, hprod2 had, hprod2 hac, hprod2 hab]
  ring

/-- Explicit homogeneous Pullagurla kernel vector for `homConic6 u w` in characteristic `3`. -/
def pullagurlaHomVec (u w : Fin 6 → K) (i j : Fin 6) : K :=
  if i = j then 0
  else e2HomDouble u w ((Finset.univ.erase i).erase j) * (u j * w i - u i * w j)⁻¹

private theorem exists_sixth_of_five (u a b c d : Fin 6) :
    ∃ k : Fin 6, k ≠ u ∧ k ≠ a ∧ k ≠ b ∧ k ≠ c ∧ k ≠ d := by
  by_contra h
  push Not at h
  have huniv : ({u, a, b, c, d} : Finset (Fin 6)) = Finset.univ := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
    by_contra hx
    push Not at hx
    exact hx.2.2.2.2 (h x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1)
  have hle : ({u, a, b, c, d} : Finset (Fin 6)).card ≤ 5 := by
    have h1 := Finset.card_insert_le u ({a, b, c, d} : Finset (Fin 6))
    have h2 := Finset.card_insert_le a ({b, c, d} : Finset (Fin 6))
    have h3 := Finset.card_insert_le b ({c, d} : Finset (Fin 6))
    have h4 := Finset.card_insert_le c ({d} : Finset (Fin 6))
    simp only [Finset.card_singleton] at h4
    omega
  have h6 : (Finset.univ : Finset (Fin 6)).card = 6 := by decide
  rw [← huniv] at h6
  omega

/-- Universal polynomial identity underlying the characteristic-3 Pullagurla kernel vector:
the 4-term matching sum on `homConic6 u w` equals
`6 * (u_a w_b - u_b w_a) * (u_c w_d - u_d w_c) * u_u * w_u * (u_u w_k + u_k w_u)`,
hence vanishes identically whenever `[CharP K 3]`. -/
theorem pullagurlaHomVec_inFanKernelD21 [CharP K 3] {u w : Fin 6 → K}
    (hpd : ∀ i j : Fin 6, i ≠ j → u i * w j - u j * w i ≠ 0) :
    InFanKernelD21 (homConic6 u w) (pullagurlaHomVec u w) := by
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  constructor
  · constructor
    · intro i; simp [pullagurlaHomVec]
    · intro i j
      by_cases hij : i = j
      · subst hij; simp [pullagurlaHomVec]
      · have hji : j ≠ i := Ne.symm hij
        simp only [pullagurlaHomVec, hij, hji, ↓reduceIte, Finset.erase_right_comm]
        have hneg : u i * w j - u j * w i = -(u j * w i - u i * w j) := by ring
        rw [hneg, inv_neg]
        ring
  · intro u₀ a b c d hau hbu hcu hdu hab hac had hbc hbd hcd
    rcases exists_sixth_of_five u₀ a b c d with ⟨k, hku, hka, hkb, hkc, hkd⟩
    -- Every pair erased from Finset.univ leaves the exact 4 remaining vertices.
    have huniv_mem : ∀ z : Fin 6, z = u₀ ∨ z = k ∨ z = a ∨ z = b ∨ z = c ∨ z = d := by
      have hcard6 : ({u₀, k, a, b, c, d} : Finset (Fin 6)).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [hku.symm, hau.symm, hbu.symm, hcu.symm, hdu.symm]),
          Finset.card_insert_of_notMem (by simp [hka, hkb, hkc, hkd]),
          Finset.card_insert_of_notMem (by simp [hab, hac, had]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd]),
          Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]
      have huniv : ({u₀, k, a, b, c, d} : Finset (Fin 6)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard6)
      intro z
      have hz : z ∈ ({u₀, k, a, b, c, d} : Finset (Fin 6)) := by rw [huniv]; exact Finset.mem_univ z
      simpa using hz
    have hset_ac : (Finset.univ.erase a).erase c = ({u₀, k, b, d} : Finset (Fin 6)) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzc, hza⟩
        rcases huniv_mem z with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
      · rintro (rfl | rfl | rfl | rfl) <;>
          exact ⟨by first | exact hcu.symm | exact hkc | exact hbc | exact hcd.symm,
                 by first | exact hau.symm | exact hka | exact hab.symm | exact had.symm⟩
    have hset_ad : (Finset.univ.erase a).erase d = ({u₀, k, b, c} : Finset (Fin 6)) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzd, hza⟩
        rcases huniv_mem z with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
      · rintro (rfl | rfl | rfl | rfl) <;>
          exact ⟨by first | exact hdu.symm | exact hkd | exact hbd | exact hcd,
                 by first | exact hau.symm | exact hka | exact hab.symm | exact hac.symm⟩
    have hset_bc : (Finset.univ.erase b).erase c = ({u₀, k, a, d} : Finset (Fin 6)) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzc, hzb⟩
        rcases huniv_mem z with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
      · rintro (rfl | rfl | rfl | rfl) <;>
          exact ⟨by first | exact hcu.symm | exact hkc | exact hac | exact hcd.symm,
                 by first | exact hbu.symm | exact hkb | exact hab | exact hbd.symm⟩
    have hset_bd : (Finset.univ.erase b).erase d = ({u₀, k, a, c} : Finset (Fin 6)) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzd, hzb⟩
        rcases huniv_mem z with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
      · rintro (rfl | rfl | rfl | rfl) <;>
          exact ⟨by first | exact hdu.symm | exact hkd | exact had | exact hcd,
                 by first | exact hbu.symm | exact hkb | exact hab | exact hbc.symm⟩
    have hentry : ∀ {p q : Fin 6}, p ≠ q →
        fanEntry (homConic6 u w) (pullagurlaHomVec u w) u₀ p q =
          e2HomDouble u w ((Finset.univ.erase p).erase q) *
            (u p * w u₀ - u u₀ * w p) * (u q * w u₀ - u u₀ * w q) := by
      intro p q hpq
      simp only [fanEntry, pullagurlaHomVec, hpq, ↓reduceIte, det3_homConic6]
      have hne : u q * w p - u p * w q ≠ 0 := hpd q p hpq.symm
      field_simp [hne]
    rw [hentry hac, hentry had, hentry hbc, hentry hbd,
      hset_ac, hset_ad, hset_bc, hset_bd,
      e2HomDouble_four u w hku.symm hbu.symm hdu.symm hkb hkd hbd,
      e2HomDouble_four u w hku.symm hbu.symm hcu.symm hkb hkc hbc,
      e2HomDouble_four u w hku.symm hau.symm hdu.symm hka hkd had,
      e2HomDouble_four u w hku.symm hau.symm hcu.symm hka hkc hac]
    simp only [e2Hom4]
    have hident :
        2 * (u u₀ * u k * w b * w d + u u₀ * u b * w k * w d + u u₀ * u d * w k * w b +
              u k * u b * w u₀ * w d + u k * u d * w u₀ * w b + u b * u d * w u₀ * w k) *
            (u a * w u₀ - u u₀ * w a) * (u c * w u₀ - u u₀ * w c) -
        2 * (u u₀ * u k * w b * w c + u u₀ * u b * w k * w c + u u₀ * u c * w k * w b +
              u k * u b * w u₀ * w c + u k * u c * w u₀ * w b + u b * u c * w u₀ * w k) *
            (u a * w u₀ - u u₀ * w a) * (u d * w u₀ - u u₀ * w d) -
        2 * (u u₀ * u k * w a * w d + u u₀ * u a * w k * w d + u u₀ * u d * w k * w a +
              u k * u a * w u₀ * w d + u k * u d * w u₀ * w a + u a * u d * w u₀ * w k) *
            (u b * w u₀ - u u₀ * w b) * (u c * w u₀ - u u₀ * w c) +
        2 * (u u₀ * u k * w a * w c + u u₀ * u a * w k * w c + u u₀ * u c * w k * w a +
              u k * u a * w u₀ * w c + u k * u c * w u₀ * w a + u a * u c * w u₀ * w k) *
            (u b * w u₀ - u u₀ * w b) * (u d * w u₀ - u u₀ * w d) =
        (3 : K) * (2 * (u a * w b - u b * w a) * (u c * w d - u d * w c) *
          u u₀ * w u₀ * (u u₀ * w k + u k * w u₀)) := by ring
    rw [hident, h3, zero_mul]

/-- The homogeneous Pullagurla kernel vector is nonzero whenever the six points `(u_i : w_i)`
are projectively distinct in `PG(1, K)` and `(2 : K) ≠ 0`. -/
theorem pullagurlaHomVec_nonzero (h2 : (2 : K) ≠ 0) {u w : Fin 6 → K}
    (hpd : ∀ i j : Fin 6, i ≠ j → u i * w j - u j * w i ≠ 0) :
    ∃ i j : Fin 6, pullagurlaHomVec u w i j ≠ 0 := by
  by_contra hall
  push Not at hall
  have he2_zero : ∀ i j : Fin 6, i ≠ j →
      e2HomDouble u w ((Finset.univ.erase i).erase j) = 0 := by
    intro i j hij
    have h0 := hall i j
    simp only [pullagurlaHomVec, hij, ↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero (hpd j i hij.symm))
  by_cases hwall : ∀ k : Fin 6, w k ≠ 0
  · -- Affine case: all w_k ≠ 0. Set t_k = u_k / w_k.
    let t : Fin 6 → K := fun k => u k * (w k)⁻¹
    have ht_ne : ∀ i j : Fin 6, i ≠ j → t i ≠ t j := by
      intro i j hij heq
      apply hpd i j hij
      have hwi := hwall i
      have hwj := hwall j
      have : u i * (w i)⁻¹ = u j * (w j)⁻¹ := heq
      have hmul : u i * w j = u j * w i := by
        calc u i * w j = (u i * (w i)⁻¹) * w i * w j := by field_simp [hwi]
          _ = (u j * (w j)⁻¹) * w i * w j := by rw [this]
          _ = u j * w i := by field_simp [hwj]
      exact sub_eq_zero.mpr hmul
    have hset01 : (Finset.univ.erase (0 : Fin 6)).erase 1 = ({2, 3, 4, 5} : Finset (Fin 6)) := by
      decide
    have hset02 : (Finset.univ.erase (0 : Fin 6)).erase 2 = ({1, 3, 4, 5} : Finset (Fin 6)) := by
      decide
    have hset03 : (Finset.univ.erase (0 : Fin 6)).erase 3 = ({1, 2, 4, 5} : Finset (Fin 6)) := by
      decide
    have he01 := he2_zero 0 1 (by decide)
    have he02 := he2_zero 0 2 (by decide)
    have he03 := he2_zero 0 3 (by decide)
    rw [hset01, e2HomDouble_four u w (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)] at he01
    rw [hset02, e2HomDouble_four u w (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)] at he02
    rw [hset03, e2HomDouble_four u w (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)] at he03
    have h4_01 := (mul_eq_zero.mp he01).resolve_left h2
    have h4_02 := (mul_eq_zero.mp he02).resolve_left h2
    have h4_03 := (mul_eq_zero.mp he03).resolve_left h2
    have hdiv : ∀ {a b c d : Fin 6},
        e2Hom4 (u a) (w a) (u b) (w b) (u c) (w c) (u d) (w d) = 0 →
        t a * t b + t a * t c + t a * t d + t b * t c + t b * t d + t c * t d = 0 := by
      intro a b c d h
      have hwa := hwall a; have hwb := hwall b; have hwc := hwall c; have hwd := hwall d
      simp only [t, e2Hom4] at h ⊢
      have hmul : (u a * (w a)⁻¹ * (u b * (w b)⁻¹) + u a * (w a)⁻¹ * (u c * (w c)⁻¹) +
          u a * (w a)⁻¹ * (u d * (w d)⁻¹) + u b * (w b)⁻¹ * (u c * (w c)⁻¹) +
          u b * (w b)⁻¹ * (u d * (w d)⁻¹) + u c * (w c)⁻¹ * (u d * (w d)⁻¹)) *
          (w a * w b * w c * w d) =
          u a * u b * w c * w d + u a * u c * w b * w d + u a * u d * w b * w c +
            u b * u c * w a * w d + u b * u d * w a * w c + u c * u d * w a * w b := by
        field_simp [hwa, hwb, hwc, hwd]
      rw [h] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hwa hwb) hwc) hwd)
    have ht01 := hdiv h4_01
    have ht02 := hdiv h4_02
    have ht03 := hdiv h4_03
    have hdiff12 : (t 2 - t 1) * (t 3 + t 4 + t 5) = 0 := by linear_combination ht01 - ht02
    have hdiff13 : (t 3 - t 1) * (t 2 + t 4 + t 5) = 0 := by linear_combination ht01 - ht03
    have hs1 : t 3 + t 4 + t 5 = 0 :=
      (mul_eq_zero.mp hdiff12).resolve_left (sub_ne_zero.mpr (ht_ne 2 1 (by decide)))
    have hs2 : t 2 + t 4 + t 5 = 0 :=
      (mul_eq_zero.mp hdiff13).resolve_left (sub_ne_zero.mpr (ht_ne 3 1 (by decide)))
    have h32 : t 3 - t 2 = 0 := by linear_combination hs1 - hs2
    exact ht_ne 3 2 (by decide) (sub_eq_zero.mp h32)
  · -- Point-at-infinity case: some k₀ has w k₀ = 0.
    push Not at hwall
    rcases hwall with ⟨k₀, hwk₀⟩
    have hex_perm : ∃ p q r s m : Fin 6,
        k₀ ≠ p ∧ k₀ ≠ q ∧ k₀ ≠ r ∧ k₀ ≠ s ∧ k₀ ≠ m ∧
        p ≠ q ∧ p ≠ r ∧ p ≠ s ∧ p ≠ m ∧
        q ≠ r ∧ q ≠ s ∧ q ≠ m ∧ r ≠ s ∧ r ≠ m ∧ s ≠ m := by
      fin_cases k₀
      · exact ⟨1, 2, 3, 4, 5, by decide⟩
      · exact ⟨0, 2, 3, 4, 5, by decide⟩
      · exact ⟨0, 1, 3, 4, 5, by decide⟩
      · exact ⟨0, 1, 2, 4, 5, by decide⟩
      · exact ⟨0, 1, 2, 3, 5, by decide⟩
      · exact ⟨0, 1, 2, 3, 4, by decide⟩
    rcases hex_perm with ⟨p, q, r, s, m, hkp, hkq, hkr, hks, hkm,
      hpq, hpr, hps, hpm, hqr, hqs, hqm, hrs, hrm, hsm⟩
    have huk₀ : u k₀ ≠ 0 := by
      have h := hpd k₀ p hkp
      rw [hwk₀, mul_zero, sub_zero] at h
      exact left_ne_zero_of_mul h
    have hw_ne : ∀ z : Fin 6, z ≠ k₀ → w z ≠ 0 := by
      intro z hzk
      have h := hpd k₀ z hzk.symm
      rw [hwk₀, mul_zero, sub_zero] at h
      exact right_ne_zero_of_mul h
    have huniv_mem : ∀ z : Fin 6, z = k₀ ∨ z = p ∨ z = q ∨ z = r ∨ z = s ∨ z = m := by
      have hcard6 : ({k₀, p, q, r, s, m} : Finset (Fin 6)).card = 6 := by
        rw [Finset.card_insert_of_notMem (by simp [hkp, hkq, hkr, hks, hkm]),
          Finset.card_insert_of_notMem (by simp [hpq, hpr, hps, hpm]),
          Finset.card_insert_of_notMem (by simp [hqr, hqs, hqm]),
          Finset.card_insert_of_notMem (by simp [hrs, hrm]),
          Finset.card_insert_of_notMem (by simp [hsm]), Finset.card_singleton]
      have huniv : ({k₀, p, q, r, s, m} : Finset (Fin 6)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard6)
      intro z
      have hz : z ∈ ({k₀, p, q, r, s, m} : Finset (Fin 6)) := by rw [huniv]; exact Finset.mem_univ z
      simpa using hz
    have hset_rs : (Finset.univ.erase r).erase s = ({k₀, p, q, m} : Finset (Fin 6)) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzs, hzr⟩
        rcases huniv_mem z with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
      · rintro (rfl | rfl | rfl | rfl) <;>
          exact ⟨by first | exact hks | exact hps | exact hqs | exact hsm.symm,
                 by first | exact hkr | exact hpr | exact hqr | exact hrm.symm⟩
    have hset_qs : (Finset.univ.erase q).erase s = ({k₀, p, r, m} : Finset (Fin 6)) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hzs, hzq⟩
        rcases huniv_mem z with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
      · rintro (rfl | rfl | rfl | rfl) <;>
          exact ⟨by first | exact hks | exact hps | exact hrs | exact hsm.symm,
                 by first | exact hkq | exact hpq | exact hqr.symm | exact hqm.symm⟩
    have hers := he2_zero r s hrs
    have heqs := he2_zero q s hqs
    rw [hset_rs, e2HomDouble_four u w hkp hkq hkm hpq hpm hqm] at hers
    rw [hset_qs, e2HomDouble_four u w hkp hkr hkm hpr hpm hrm] at heqs
    have h1 := (mul_eq_zero.mp hers).resolve_left h2
    have h2' := (mul_eq_zero.mp heqs).resolve_left h2
    simp only [e2Hom4, hwk₀, mul_zero, zero_mul, add_zero] at h1 h2'
    have hwp := hw_ne p hkp.symm
    have hwq := hw_ne q hkq.symm
    have hwr := hw_ne r hkr.symm
    have hwm := hw_ne m hkm.symm
    have hlin1 : u p * w q * w m + u q * w p * w m + u m * w p * w q = 0 := by
      have : u k₀ * (u p * w q * w m + u q * w p * w m + u m * w p * w q) = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp this).resolve_left huk₀
    have hlin2 : u p * w r * w m + u r * w p * w m + u m * w p * w r = 0 := by
      have : u k₀ * (u p * w r * w m + u r * w p * w m + u m * w p * w r) = 0 := by
        linear_combination h2'
      exact (mul_eq_zero.mp this).resolve_left huk₀
    have hqr0 : w p * w m * (u q * w r - u r * w q) = 0 := by
      linear_combination w r * hlin1 - w q * hlin2
    exact hpd q r hqr ((mul_eq_zero.mp hqr0).resolve_left (mul_ne_zero hwp hwm))

/-- Explicit characteristic-3 converse on the affine moment curve `v_i = (1, t_i, t_i²)`
for any six distinct elements `t : Fin 6 → K` in a field `K` with `[CharP K 3]`. -/
theorem fanKernelD21_nonzero_of_momentCurve_char_three [CharP K 3] {t : Fin 6 → K}
    (ht : Function.Injective t) :
    InFanKernelD21 (momentCurve6 t) (pullagurlaHomVec t (fun _ => 1)) ∧
      ∃ i j : Fin 6, pullagurlaHomVec t (fun _ => 1) i j ≠ 0 := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have hdiv : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp (by exact_mod_cast h)
    omega
  have hpd : ∀ i j : Fin 6, i ≠ j → t i * 1 - t j * 1 ≠ 0 := by
    intro i j hij
    simpa using sub_ne_zero.mpr (ht.ne hij)
  have hveq : homConic6 t (fun _ => 1) = momentCurve6 t := by
    funext i m
    fin_cases m <;> simp [homConic6, momentCurve6]
  rw [← hveq]
  exact ⟨pullagurlaHomVec_inFanKernelD21 hpd, pullagurlaHomVec_nonzero h2 hpd⟩

/-- **Complete Exact Characteristic-3 Characterization of `ker D_2^{(1)}(H)` at `N = 6`.**
Over any field `K` of characteristic `3`, a 6-arc `v : Fin 6 → Fin 3 → K` in `PG(2, K)` has a
nonzero vector in `ker D_2^{(1)}(v)` if and only if `v` lies on a nonzero conic. -/
theorem fanKernelD21_nonzero_iff_liesOnConic_char_three [CharP K 3] {v : Fin 6 → Fin 3 → K}
    (hv : IsArc6 v) :
    (∃ x : Fin 6 → Fin 6 → K, InFanKernelD21 v x ∧ ∃ i j : Fin 6, x i j ≠ 0) ↔
      LiesOnConic v := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have hdiv : 3 ∣ 2 := (CharP.cast_eq_zero_iff K 3 2).mp (by exact_mod_cast h)
    omega
  constructor
  · rintro ⟨x, hker, hxne⟩
    exact fanKernelD21_nonzero_implies_liesOnConic h2 hv hker hxne
  · intro hconic
    rcases exists_frame_transform hv with ⟨P, s, a, b, c, d, hP, hs, hfr⟩
    have hfn : (fun i => s i • P.mulVec (v i)) = framed6 a b c d := funext hfr
    have harc_fr : IsArc6 (framed6 a b c d) := by
      rw [← hfn]; exact isArc6_transform hP hs hv
    have hconic_fr : LiesOnConic (framed6 a b c d) := by
      rw [← hfn, liesOnConic_transform hP hs]; exact hconic
    have hdet0 : framedConicDet a b c d = 0 :=
      (framed6_liesOnConic_iff_det_eq_zero harc_fr).mp hconic_fr
    -- Explicit GL₃(K) parameterization of the conic q01 XY + q02 XZ + q12 YZ = 0.
    set q01 : K := b * (a - 1)
    set q02 : K := a * (1 - b)
    set q12 : K := b - a
    have ha0 : a ≠ 0 := by
      have h := harc_fr 0 2 4 (by decide) (by decide) (by decide)
      have h1 : det3 (framed6 a b c d 0) (framed6 a b c d 2) (framed6 a b c d 4) = -a := by
        simp [framed6, det3]
      rw [h1] at h; exact neg_ne_zero.mp h
    have hb0 : b ≠ 0 := by
      have h := harc_fr 0 1 4 (by decide) (by decide) (by decide)
      simpa [framed6, det3] using h
    have ha1 : a - 1 ≠ 0 := by
      have h := harc_fr 2 3 4 (by decide) (by decide) (by decide)
      have h1 : det3 (framed6 a b c d 2) (framed6 a b c d 3) (framed6 a b c d 4) = a - 1 := by
        simp [framed6, det3]
      rw [h1] at h; exact h
    have hb1 : 1 - b ≠ 0 := by
      have h := harc_fr 1 3 4 (by decide) (by decide) (by decide)
      have h1 : det3 (framed6 a b c d 1) (framed6 a b c d 3) (framed6 a b c d 4) = 1 - b := by
        simp [framed6, det3]
      rw [h1] at h; exact h
    have hba : b - a ≠ 0 := by
      have h := harc_fr 0 3 4 (by decide) (by decide) (by decide)
      simpa [framed6, det3] using h
    have hc0 : c ≠ 0 := by
      have h := harc_fr 0 2 5 (by decide) (by decide) (by decide)
      have h1 : det3 (framed6 a b c d 0) (framed6 a b c d 2) (framed6 a b c d 5) = -c := by
        simp [framed6, det3]
      rw [h1] at h; exact neg_ne_zero.mp h
    have hq01 : q01 ≠ 0 := mul_ne_zero hb0 ha1
    have hq02 : q02 ≠ 0 := mul_ne_zero ha0 hb1
    have hq12 : q12 ≠ 0 := hba
    have h5_conic : c * q01 + d * q02 + c * d * q12 = 0 := by
      have hrel : c * q01 + d * q02 + c * d * q12 = framedConicDet a b c d := by
        simp [q01, q02, q12, framedConicDet]; ring
      rw [hrel, hdet0]
    have hdenom5 : q02 + c * q12 ≠ 0 := by
      intro h0
      have hc01 : c * q01 = 0 := by linear_combination h5_conic - d * h0
      exact mul_ne_zero hc0 hq01 hc01
    let Qmat : Matrix (Fin 3) (Fin 3) K := Matrix.of ![
      ![0, q12, 0],
      ![q02, -q02, 0],
      ![0, -q01, q01]
    ]
    have hQdet : Qmat.det ≠ 0 := by
      have hdet : Qmat.det = -(q01 * q02 * q12) := by
        rw [Matrix.det_fin_three]; simp [Qmat]; ring
      rw [hdet]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hq01 hq02) hq12)
    let u : Fin 6 → K := ![1, 0, 1, q02, 1 - b, q02]
    let w : Fin 6 → K := ![1, 1, 0, -q01, 1 - a, q02 + c * q12]
    let sc : Fin 6 → K := ![
      q12⁻¹, q02⁻¹, q01⁻¹,
      (-(q01 * q02 * q12))⁻¹,
      ((b - a) * (1 - a) * (1 - b))⁻¹,
      (q02 * q12 * (q02 + c * q12))⁻¹
    ]
    have hsc : ∀ i : Fin 6, sc i ≠ 0 := by
      intro i
      fin_cases i
      · exact inv_ne_zero hq12
      · exact inv_ne_zero hq02
      · exact inv_ne_zero hq01
      · exact inv_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hq01 hq02) hq12))
      · have h1a : 1 - a ≠ 0 := by
          intro h; apply ha1; linear_combination -h
        exact inv_ne_zero (mul_ne_zero (mul_ne_zero hba h1a) hb1)
      · exact inv_ne_zero (mul_ne_zero (mul_ne_zero hq02 hq12) hdenom5)
    have hparam : (fun i => sc i • Qmat.mulVec (homConic6 u w i)) = framed6 a b c d := by
      funext i m
      have h1a : 1 - a ≠ 0 := by intro h; apply ha1; linear_combination -h
      have hs3 : -(q01 * q02 * q12) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hq01 hq02) hq12)
      have hs4 : (b - a) * (1 - a) * (1 - b) ≠ 0 := mul_ne_zero (mul_ne_zero hba h1a) hb1
      have hs5 : q02 * q12 * (q02 + c * q12) ≠ 0 := mul_ne_zero (mul_ne_zero hq02 hq12) hdenom5
      fin_cases i
      · fin_cases m <;> simp [sc, Qmat, homConic6, u, w, framed6]
        · exact inv_mul_cancel₀ hq12
      · fin_cases m <;> simp [sc, Qmat, homConic6, u, w, framed6]
        · exact inv_mul_cancel₀ hq02
      · fin_cases m <;> simp [sc, Qmat, homConic6, u, w, framed6]
        · exact inv_mul_cancel₀ hq01
      · fin_cases m <;> simp [sc, Qmat, homConic6, u, w, framed6]
        · field_simp [hs3]
        · field_simp [hs3]; simp only [q01, q02, q12]; ring
        · field_simp [hs3]; simp only [q01, q02, q12]; ring
      · fin_cases m <;> simp [sc, Qmat, homConic6, u, w, framed6]
        · field_simp [hs4]; simp only [q12]
        · field_simp [hs4]; simp only [q02]; ring
        · field_simp [hs4]; simp only [q01]; ring
      · fin_cases m
        · simp [sc, Qmat, homConic6, u, w, framed6]; field_simp [hs5]
        · simp [sc, Qmat, homConic6, u, w, framed6]; field_simp [hs5]; ring
        · dsimp only
          rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          change (q02 * q12 * (q02 + c * q12))⁻¹ *
            (0 * (q02 + c * q12) ^ 2 + (-q01) * (q02 * (q02 + c * q12)) + q01 * q02 ^ 2) = d
          rw [zero_mul, zero_add, neg_mul, inv_mul_eq_iff_eq_mul₀ hs5]
          linear_combination -(q02 * q12) * h5_conic
    -- Deduce projective distinctness of (u_i : w_i) from IsArc6 (framed6 a b c d).
    have harc_hom : IsArc6 (homConic6 u w) := by
      have hQu : IsUnit Qmat.det := isUnit_iff_ne_zero.mpr hQdet
      have hQinv : Qmat⁻¹.det ≠ 0 := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
        exact inv_ne_zero hQdet
      have hback : (fun i => (sc i)⁻¹ • Qmat⁻¹.mulVec (framed6 a b c d i)) = homConic6 u w := by
        rw [← hparam]
        funext i
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Qmat hQu,
          Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ (hsc i), one_smul]
      rw [← hback]
      exact isArc6_transform hQinv (fun i => inv_ne_zero (hsc i)) harc_fr
    have hpd : ∀ i j : Fin 6, i ≠ j → u i * w j - u j * w i ≠ 0 := by
      intro i j hij
      rcases exists_three_avoid2 i j hij with ⟨k, _, _, hki, hkj, _, _, _, _, _, _, _⟩
      have hne := harc_hom j i k hij.symm hkj.symm hki.symm
      rw [det3_homConic6] at hne
      exact left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    -- Transport the homogeneous Pullagurla kernel vector from homConic6 u w → framed6 → v.
    have hker_hom : ∃ x, InFanKernelD21 (homConic6 u w) x ∧ ∃ i j, x i j ≠ 0 :=
      ⟨pullagurlaHomVec u w, pullagurlaHomVec_inFanKernelD21 hpd, pullagurlaHomVec_nonzero h2 hpd⟩
    have hker_fr : ∃ x, InFanKernelD21 (framed6 a b c d) x ∧ ∃ i j, x i j ≠ 0 := by
      rw [← hparam]
      exact (inFanKernelD21_transform hQdet hsc).mpr hker_hom
    rw [← hfn] at hker_fr
    exact (inFanKernelD21_transform hP hs).mp hker_fr

end CharacteristicThreeConverse

end TruthMines.FanSystemConicRigidity
