import TruthMines.CatalecticantCubicArcRigidity.Defs

set_option autoImplicit false

/-!
# Simplex-Frame Normalization, Squarefree Reduction, and Threefold Vanishing

Characteristic-free structural reductions for `CubicHasseJetNullspace` on projective `m`-arcs:
- Every projective `m`-arc (`m ≥ k + 1`) in `PG(k - 1, F)` admits a projective transformation to a
  normalized simplex frame `(e_0, …, e_{k-1}, 1, …)` with all tail coordinates nonzero and pairwise
  distinct (`exists_simplexFrameArc`).
- Vanishing with all first partial derivatives at the `k` coordinate vertices `e_0, …, e_{k-1}`
  forces every homogeneous cubic in `CubicHasseJetNullspace` to be purely squarefree over any field
  (`squarefree_of_basis_jet`).
- In `PG(3, F)` (`k = 4`), `CubicHasseJetNullspace` vanishes identically (`finrank = 0`) on every
  projective `m`-arc with `m ≥ 5` over any field `F` (`cubicHasseJetNullspace_threefold_finrank_eq_zero`).
-/

namespace TruthMines.CatalecticantCubicArcRigidity

open MvPolynomial
open scoped Matrix

/-- Normalized simplex-frame structure for a projective `m`-arc (`m ≥ k + 1`) in `PG(k - 1, F)`. -/
structure IsSimplexFrameArc {F : Type*} [Field F] {m k : ℕ} (hk : k + 1 ≤ m)
    (w : Fin m → Fin k → F) : Prop where
  arc : IsProjectiveArc w
  basis_pts : ∀ j : Fin k, w ⟨j.1, by omega⟩ = Pi.single j 1
  unit_pt : w ⟨k, hk⟩ = fun _ => 1
  coord_ne_zero : ∀ (r : Fin m), k ≤ r.1 → ∀ j : Fin k, w r j ≠ 0
  coord_pairwise_ne : ∀ (r : Fin m), k + 1 ≤ r.1 → ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → w r j₁ ≠ w r j₂

/-- Every projective `m`-arc (`m ≥ k + 1`) admits a `GL(k, F)` and point-scaling
normalization to simplex frame `(e_0, …, e_{k-1}, 1, …)` with all tail coordinates nonzero and
pairwise distinct. -/
theorem exists_simplexFrameArc {F : Type*} [Field F] {m k : ℕ} (hk : k + 1 ≤ m)
    {v : Fin m → Fin k → F} (hv : IsProjectiveArc v) :
    ∃ (g : Matrix.GeneralLinearGroup (Fin k) F) (c : Fin m → Fˣ),
      IsSimplexFrameArc hk (projTransform g c v) := by
  let emb0 : Fin k ↪ Fin m :=
    ⟨fun r => ⟨r.1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let M0 : Matrix (Fin k) (Fin k) F := fun r s => v (emb0 r) s
  have hM0 : IsUnit M0.det := hv emb0
  have hM0T : IsUnit (M0ᵀ).det := by simpa [Matrix.det_transpose] using hM0
  let g0 : Matrix.GeneralLinearGroup (Fin k) F := ((Matrix.isUnit_iff_isUnit_det M0ᵀ).mpr hM0T).unit
  have hg0_coe : g0.1 = M0ᵀ := rfl
  let u : Fin m → Fin k → F := projTransform g0⁻¹ (fun _ => 1) v
  have hu_arc : IsProjectiveArc u := isProjectiveArc_projTransform g0⁻¹ (fun _ => 1) hv
  have hu_basis : ∀ j : Fin k, u (emb0 j) = Pi.single j 1 := by
    intro j
    change (1 : F) • Matrix.mulVec (g0⁻¹).1 (v (emb0 j)) = Pi.single j 1
    rw [one_smul]
    have hvj : v (emb0 j) = Matrix.mulVec g0.1 (Pi.single j 1) := by
      funext s
      rw [hg0_coe]
      change v (emb0 j) s = ∑ x : Fin k, M0 x s * (Pi.single j (1 : F) : Fin k → F) x
      rw [Finset.sum_eq_single j]
      · simp [M0]
      · intro x _ hxj; rw [pi_single_one_ne hxj, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hvj, Matrix.mulVec_mulVec]
    have hinv : (g0⁻¹).1 * g0.1 = 1 := by simp
    rw [hinv, Matrix.one_mulVec]
  have hu_nz : ∀ (r : Fin m), k ≤ r.1 → ∀ j : Fin k, u r j ≠ 0 := by
    intro r hr j h0
    let f_rj : Fin k → Fin m := fun s => if s = j then r else emb0 s
    have hf_rj : Function.Injective f_rj := by
      intro a b hab
      dsimp [f_rj] at hab
      by_cases ha : a = j <;> by_cases hb : b = j
      · rw [ha, hb]
      · subst ha; simp [hb] at hab
        have : r.1 = b.1 := congrArg Fin.val hab; omega
      · subst hb; simp [ha] at hab
        have : a.1 = r.1 := congrArg Fin.val hab; omega
      · simp [ha, hb] at hab; exact hab
    let emb_rj : Fin k ↪ Fin m := ⟨f_rj, hf_rj⟩
    have hdet0 : Matrix.det (fun s c : Fin k => u (emb_rj s) c) = 0 := by
      apply Matrix.det_eq_zero_of_column_eq_zero j
      intro s
      change u (f_rj s) j = 0
      dsimp [f_rj]
      by_cases hs : s = j
      · subst hs; simp [h0]
      · simp only [hs, ↓reduceIte, hu_basis s]
        exact pi_single_one_ne (Ne.symm hs)
    exact (hu_arc emb_rj).ne_zero hdet0
  let uk : Fin k → F := u ⟨k, hk⟩
  have huk_nz : ∀ j : Fin k, uk j ≠ 0 := hu_nz ⟨k, hk⟩ (le_refl k)
  let D : Matrix (Fin k) (Fin k) F := Matrix.diagonal (fun j => (uk j)⁻¹)
  have hD : IsUnit D.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (huk_nz j)
  let gD : Matrix.GeneralLinearGroup (Fin k) F := ((Matrix.isUnit_iff_isUnit_det D).mpr hD).unit
  have hgD_coe : gD.1 = D := rfl
  let c1 : Fin m → Fˣ := fun i =>
    if hi : i.1 < k then Units.mk0 (uk ⟨i.1, hi⟩) (huk_nz ⟨i.1, hi⟩) else 1
  refine ⟨gD * g0⁻¹, c1, ?_⟩
  have heq_w : projTransform (gD * g0⁻¹) c1 v = projTransform gD c1 u := by
    funext i j; simp [u, projTransform, Matrix.mulVec_mulVec]
  rw [heq_w]
  have hw_arc : IsProjectiveArc (projTransform gD c1 u) := isProjectiveArc_projTransform gD c1 hu_arc
  have hw_basis : ∀ j : Fin k, projTransform gD c1 u (emb0 j) = Pi.single j 1 := by
    intro j
    funext s
    have hjlt : (emb0 j).1 < k := j.2
    have hbu : u (emb0 j) = Pi.single j 1 := hu_basis j
    simp only [projTransform, hgD_coe, D, c1, hjlt, ↓reduceDIte, Units.val_mk0, hbu,
               Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    by_cases hsj : s = j
    · subst hsj
      have hfin : (⟨(emb0 s).1, hjlt⟩ : Fin k) = s := Fin.ext rfl
      rw [hfin, Pi.single_eq_same, mul_one, mul_inv_cancel₀ (huk_nz s)]
    · rw [pi_single_one_ne hsj, mul_zero, mul_zero]
  have hw_unit : projTransform gD c1 u ⟨k, hk⟩ = fun _ => 1 := by
    funext s
    simp [projTransform, hgD_coe, D, c1, Matrix.mulVec_diagonal, uk, huk_nz s]
  have hw_nz : ∀ (r : Fin m), k ≤ r.1 → ∀ j : Fin k, projTransform gD c1 u r j ≠ 0 := by
    intro r hr j
    have hrlt : ¬ r.1 < k := by omega
    simp only [projTransform, hgD_coe, D, c1, hrlt, ↓reduceDIte, Units.val_one, one_smul,
               Matrix.mulVec_diagonal]
    exact mul_ne_zero (inv_ne_zero (huk_nz j)) (hu_nz r hr j)
  refine ⟨hw_arc, fun j => hw_basis j, hw_unit, hw_nz, ?_⟩
  intro r hr j₁ j₂ hj hcol
  let f_p : Fin k → Fin m := fun s => if s = j₁ then ⟨k, hk⟩ else if s = j₂ then r else emb0 s
  have hf_p : Function.Injective f_p := by
    intro a b hab
    dsimp [f_p] at hab
    by_cases ha1 : a = j₁ <;> by_cases hb1 : b = j₁
    · rw [ha1, hb1]
    · subst ha1
      by_cases hb2 : b = j₂
      · subst hb2; simp [hj.symm] at hab
        have : k = r.1 := congrArg Fin.val hab; omega
      · simp [hb1, hb2] at hab
        have : k = b.1 := congrArg Fin.val hab; omega
    · subst hb1
      by_cases ha2 : a = j₂
      · subst ha2; simp [hj.symm] at hab
        have : r.1 = k := congrArg Fin.val hab; omega
      · simp [ha1, ha2] at hab
        have : a.1 = k := congrArg Fin.val hab; omega
    · simp only [ha1, hb1, ↓reduceIte] at hab
      by_cases ha2 : a = j₂ <;> by_cases hb2 : b = j₂
      · rw [ha2, hb2]
      · subst ha2; simp [hb2] at hab
        have : r.1 = b.1 := congrArg Fin.val hab; omega
      · subst hb2; simp [ha2] at hab
        have : a.1 = r.1 := congrArg Fin.val hab; omega
      · simp [ha2, hb2] at hab; exact hab
  let emb_p : Fin k ↪ Fin m := ⟨f_p, hf_p⟩
  have hdet0 : Matrix.det (fun s c : Fin k => projTransform gD c1 u (emb_p s) c) = 0 := by
    apply Matrix.det_zero_of_column_eq hj
    intro s
    change projTransform gD c1 u (f_p s) j₁ = projTransform gD c1 u (f_p s) j₂
    dsimp [f_p]
    by_cases hs1 : s = j₁
    · subst hs1; simp [hw_unit]
    · simp only [hs1, ↓reduceIte]
      by_cases hs2 : s = j₂
      · subst hs2; simp [hcol]
      · simp only [hs2, ↓reduceIte, hw_basis s]
        rw [pi_single_one_ne (Ne.symm hs1), pi_single_one_ne (Ne.symm hs2)]
  exact (hw_arc emb_p).ne_zero hdet0

lemma eval_single_one_of_isHomogeneous {F : Type*} [CommRing F] {k n : ℕ}
    {Q : MvPolynomial (Fin k) F} (hQ : Q.IsHomogeneous n) (i : Fin k) :
    eval (Pi.single i (1 : F)) Q = Q.coeff (Finsupp.single i n) := by
  classical
  let ei : Fin k → F := Pi.single i 1
  change eval ei Q = Q.coeff (Finsupp.single i n)
  rw [Q.as_sum, map_sum]
  have hterm : ∀ d ∈ Q.support,
      eval ei (monomial d (Q.coeff d)) =
      if d = Finsupp.single i n then Q.coeff (Finsupp.single i n) else 0 := by
    intro d hd
    have hdeg : ∑ l : Fin k, d l = n := by
      have hd' := hQ (mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hd'
    by_cases hdi : d = Finsupp.single i n
    · subst hdi
      simp only [↓reduceIte, eval_monomial]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hprod1 : (∏ u : Fin k, (ei u) ^ (Finsupp.single i n u)) = 1 := by
        apply Finset.prod_eq_one
        intro u _
        by_cases hui : u = i
        · subst hui; simp [ei]
        · simp [Ne.symm hui]
      rw [hprod1, mul_one]
    · simp only [hdi, ↓reduceIte, eval_monomial]
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      have hex : ∃ l : Fin k, l ≠ i ∧ d l ≠ 0 := by
        by_contra hall
        apply hdi
        ext l
        by_cases hli : l = i
        · subst hli
          rw [Finsupp.single_eq_same]
          have hsum : ∑ u : Fin k, d u = d l := by
            rw [Finset.sum_eq_single l]
            · intro b _ hbl; by_contra hbnz; exact hall ⟨b, hbl, hbnz⟩
            · intro hl; exact absurd (Finset.mem_univ l) hl
          omega
        · simp only [Finsupp.single_apply, Ne.symm hli, ↓reduceIte]
          by_contra hlnz; exact hall ⟨l, hli, hlnz⟩
      rcases hex with ⟨l, hli, hdl⟩
      have hprod0 : (∏ u : Fin k, (ei u) ^ (d u)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ l) ?_
        have hel : ei l = 0 := pi_single_one_ne hli
        rw [hel, zero_pow hdl]
      rw [hprod0, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', mem_support_iff, ne_eq, ite_not]
  by_cases hc : Q.coeff (Finsupp.single i n) = 0 <;> simp [hc]

/-- Characteristic-Free Squarefree Monomial Reduction: If `w` contains the standard simplex vertices `e_0, …, e_{k-1}`, every cubic `P ∈ CubicHasseJetNullspace w`
is purely squarefree (`∀ d ∈ P.support, ∑ l, d l = 3 ∧ ∀ i, d i ≤ 1`) over every field `F`. -/
theorem squarefree_of_basis_jet {F : Type*} [Field F] {m k : ℕ} (hk : k ≤ m)
    {w : Fin m → Fin k → F} (hbasis : ∀ j : Fin k, w ⟨j.1, by omega⟩ = Pi.single j 1)
    {P : MvPolynomial (Fin k) F} (hP : P ∈ CubicHasseJetNullspace w) :
    ∀ d ∈ P.support, (∑ l : Fin k, d l = 3) ∧ (∀ i : Fin k, d i ≤ 1) := by
  have hPhom : P.IsHomogeneous 3 := (mem_homogeneousSubmodule 3 P).mp hP.1
  have hsingle3 : ∀ i : Fin k, P.coeff (Finsupp.single i 3) = 0 := by
    intro i
    rw [← eval_single_one_of_isHomogeneous hPhom i, ← hbasis i]
    exact (hP.2 ⟨i.1, by omega⟩).1
  have hsingle21 : ∀ i j : Fin k, j ≠ i → P.coeff (Finsupp.single i 2 + Finsupp.single j 1) = 0 := by
    intro i j hji
    have hpj : (pderiv j P).IsHomogeneous 2 := isHomogeneous_pderiv_of_succ hPhom j
    have hev0 : eval (Pi.single i (1 : F)) (pderiv j P) = 0 := by
      rw [← hbasis i]
      exact (hP.2 ⟨i.1, by omega⟩).2 j
    rw [eval_single_one_of_isHomogeneous hpj i, coeff_pderiv] at hev0
    have h0 : (Finsupp.single i 2 : Fin k →₀ ℕ) j = 0 := by simp [Ne.symm hji]
    simpa [h0] using hev0
  intro d hd
  have hdeg : ∑ l : Fin k, d l = 3 := by
    have hd' := hPhom (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hd'
  refine ⟨hdeg, fun i => ?_⟩
  by_contra hgt
  have hsum_er : d i + ∑ l ∈ Finset.univ.erase i, d l = 3 := by
    simpa [Finset.add_sum_erase _ _ (Finset.mem_univ i)] using hdeg
  by_cases h3 : 3 ≤ d i
  · have hdi3 : d i = 3 := by omega
    have her0 : ∑ l ∈ Finset.univ.erase i, d l = 0 := by omega
    have hall0 : ∀ l ∈ Finset.univ.erase i, d l = 0 := Finset.sum_eq_zero_iff.mp her0
    have hdeq : d = Finsupp.single i 3 := by
      ext l
      by_cases hli : l = i
      · subst hli; simp [hdi3]
      · simp only [Finsupp.single_apply, Ne.symm hli, ↓reduceIte]
        exact hall0 l (Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩)
    exact (mem_support_iff.mp hd) (hdeq ▸ hsingle3 i)
  · have hdi2 : d i = 2 := by omega
    have her1 : ∑ l ∈ Finset.univ.erase i, d l = 1 := by omega
    have hex : ∃ j ∈ Finset.univ.erase i, d j ≠ 0 := by
      by_contra hno
      have : ∑ l ∈ Finset.univ.erase i, d l = 0 :=
        Finset.sum_eq_zero fun j hj => by by_contra hnz; exact hno ⟨j, hj, hnz⟩
      omega
    rcases hex with ⟨j, hjmem, hdj_ne⟩
    have hji : j ≠ i := (Finset.mem_erase.mp hjmem).1
    have hsum_er2 : d j + ∑ l ∈ (Finset.univ.erase i).erase j, d l = 1 := by
      simpa [Finset.add_sum_erase _ _ hjmem] using her1
    have hdj1 : d j = 1 := by omega
    have her2_0 : ∑ l ∈ (Finset.univ.erase i).erase j, d l = 0 := by omega
    have hall2_0 : ∀ l ∈ (Finset.univ.erase i).erase j, d l = 0 :=
      Finset.sum_eq_zero_iff.mp her2_0
    have hdeq : d = Finsupp.single i 2 + Finsupp.single j 1 := by
      ext l
      by_cases hli : l = i
      · subst hli; simp [hdi2, Ne.symm hji]
      · by_cases hlj : l = j
        · subst hlj; simp [hdj1, Ne.symm hji]
        · have hlmem : l ∈ (Finset.univ.erase i).erase j :=
            Finset.mem_erase.mpr ⟨hlj, Finset.mem_erase.mpr ⟨hli, Finset.mem_univ l⟩⟩
          simp [hall2_0 l hlmem, Ne.symm hli, Ne.symm hlj]
    exact (mem_support_iff.mp hd) (hdeq ▸ hsingle21 i j hji)

noncomputable def boolToSquarefreeFinsupp {k : ℕ} (b : Fin k → Bool) : Fin k →₀ ℕ :=
  ∑ i : Fin k, if b i then Finsupp.single i 1 else 0

lemma boolToSqfreeFinsupp_apply {k : ℕ} (b : Fin k → Bool) (j : Fin k) :
    boolToSquarefreeFinsupp b j = if b j then 1 else 0 := by
  simp only [boolToSquarefreeFinsupp, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · by_cases h : b j <;> simp [h]
  · intro i _ hij; by_cases h : b i <;> simp [h, hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

noncomputable def squarefreeCoeffLinearMap {F : Type*} [Field F] {m k : ℕ}
    (w : Fin m → Fin k → F) :
    CubicHasseJetNullspace w →ₗ[F] ((Fin k → Bool) → F) where
  toFun P b := P.1.coeff (boolToSquarefreeFinsupp b)
  map_add' P Q := by ext b; simp
  map_smul' r P := by ext b; simp

lemma sqfreeCoeffLinearMap_injective {F : Type*} [Field F] {m k : ℕ} (hk : k ≤ m)
    {w : Fin m → Fin k → F} (hbasis : ∀ j : Fin k, w ⟨j.1, by omega⟩ = Pi.single j 1) :
    Function.Injective (squarefreeCoeffLinearMap w) := by
  intro P Q hPQ
  ext1
  apply MvPolynomial.ext
  intro d
  by_cases hle : ∀ i : Fin k, d i ≤ 1
  · let b : Fin k → Bool := fun i => decide (d i = 1)
    have hd_eq : boolToSquarefreeFinsupp b = d := by
      ext i
      have hi := hle i
      rw [boolToSqfreeFinsupp_apply]
      by_cases h1 : d i = 1
      · simp [b, h1]
      · have h0 : d i = 0 := by omega
        simp [b, h0]
    have hb := congrFun hPQ b
    simpa [squarefreeCoeffLinearMap, hd_eq] using hb
  · have hP0 : P.1.coeff d = 0 := by
      by_contra hne; apply hle
      exact (squarefree_of_basis_jet hk hbasis P.2 d (mem_support_iff.mpr hne)).2
    have hQ0 : Q.1.coeff d = 0 := by
      by_contra hne; apply hle
      exact (squarefree_of_basis_jet hk hbasis Q.2 d (mem_support_iff.mpr hne)).2
    rw [hP0, hQ0]

lemma coeff_C_mul_tripleVar {F : Type*} [CommRing F] {k : ℕ} (a : F) (i j l : Fin k) (d : Fin k →₀ ℕ) :
    (C a * X i * X j * X l).coeff d =
    if Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single l 1 = d then a else 0 := by
  have h2 : (X j : MvPolynomial (Fin k) F) = monomial (Finsupp.single j 1) 1 := rfl
  have h3 : (X l : MvPolynomial (Fin k) F) = monomial (Finsupp.single l 1) 1 := rfl
  rw [C_mul_X_eq_monomial, h2, h3, monomial_mul_monomial, monomial_mul_monomial,
      mul_one, mul_one, coeff_monomial]

lemma coeff_add_apply {F : Type*} [CommRing F] {k : ℕ}
    (P Q : MvPolynomial (Fin k) F) (d : Fin k →₀ ℕ) :
    (P + Q).coeff d = P.coeff d + Q.coeff d :=
  DFunLike.congr_fun (AddMonoidAlgebra.coeff_add P Q) d

/-- Characteristic-Free `PG(3, F: ` Cubic Hasse-Jet-2 Vanishing):
Over every field `F` (of any characteristic), every projective `m`-arc (`m ≥ 5`) in `PG(3, F)`
has trivial `CubicHasseJetNullspace` (`= ⊥`, `finrank = 0`). -/
theorem cubicHasseJetNullspace_threefold_eq_bot {F : Type*} [Field F] {m : ℕ} (hm : 5 ≤ m)
    {v : Fin m → Fin 4 → F} (hv : IsProjectiveArc v) :
    CubicHasseJetNullspace v = ⊥ := by
  rcases exists_simplexFrameArc hm hv with ⟨g, c, hw⟩
  set w := projTransform g c v
  suffices hbot : ∀ Q ∈ CubicHasseJetNullspace w, Q = 0 by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_bot]
    let e := (cubicHasseJetEquiv g c v).symm
    have he0 : e ⟨P, hP⟩ = 0 := Subtype.ext (hbot _ (e ⟨P, hP⟩).2)
    have hP0 := congrArg (cubicHasseJetEquiv g c v) he0
    simpa [e] using congrArg Subtype.val hP0
  intro P hP
  have hsq := squarefree_of_basis_jet (by omega : 4 ≤ m) hw.basis_pts hP
  let d0 : Fin 4 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1
  let d1 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1 + Finsupp.single 3 1
  let d2 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 3 1
  let d3 : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  let c0 := P.coeff d0; let c1 := P.coeff d1; let c2 := P.coeff d2; let c3 := P.coeff d3
  have hP_eq : P =
      C c0 * X 1 * X 2 * X 3 + C c1 * X 0 * X 2 * X 3 +
      C c2 * X 0 * X 1 * X 3 + C c3 * X 0 * X 1 * X 2 := by
    apply MvPolynomial.ext
    intro d
    simp only [coeff_add_apply, coeff_C_mul_tripleVar]
    by_cases hvalid : (∑ l : Fin 4, d l = 3) ∧ (∀ l : Fin 4, d l ≤ 1)
    · rcases hvalid with ⟨hsum, hle⟩
      have hsum4 : d 0 + d 1 + d 2 + d 3 = 3 := by simpa [Fin.sum_univ_four] using hsum
      have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
      by_cases hz0 : d 0 = 0
      · have hd : d = d0 := by ext i; fin_cases i <;> simp [d0] <;> omega
        subst hd; simp [c0, d0, Finsupp.ext_iff, Fin.forall_fin_succ]
      · by_cases hz1 : d 1 = 0
        · have hd : d = d1 := by ext i; fin_cases i <;> simp [d1] <;> omega
          subst hd; simp [c1, d1, Finsupp.ext_iff, Fin.forall_fin_succ]
        · by_cases hz2 : d 2 = 0
          · have hd : d = d2 := by ext i; fin_cases i <;> simp [d2] <;> omega
            subst hd; simp [c2, d2, Finsupp.ext_iff, Fin.forall_fin_succ]
          · have hd : d = d3 := by ext i; fin_cases i <;> simp [d3] <;> omega
            subst hd; simp [c3, d3, Finsupp.ext_iff, Fin.forall_fin_succ]
    · have hP0 : P.coeff d = 0 := by
        by_contra hne; exact hvalid (hsq d (mem_support_iff.mpr hne))
      rw [hP0]
      have hne0 : ¬ (d0 = d) := by
        rintro rfl; exact hvalid ⟨by simp [Fin.sum_univ_four, d0], fun l => by fin_cases l <;> simp [d0]⟩
      have hne1 : ¬ (d1 = d) := by
        rintro rfl; exact hvalid ⟨by simp [Fin.sum_univ_four, d1], fun l => by fin_cases l <;> simp [d1]⟩
      have hne2 : ¬ (d2 = d) := by
        rintro rfl; exact hvalid ⟨by simp [Fin.sum_univ_four, d2], fun l => by fin_cases l <;> simp [d2]⟩
      have hne3 : ¬ (d3 = d) := by
        rintro rfl; exact hvalid ⟨by simp [Fin.sum_univ_four, d3], fun l => by fin_cases l <;> simp [d3]⟩
      simp [d0, d1, d2, d3] at hne0 hne1 hne2 hne3
      simp [hne0, hne1, hne2, hne3]
  have hu := (hP.2 ⟨4, hm⟩)
  rw [hw.unit_pt] at hu
  rcases hu with ⟨hev, hpd⟩
  have hp0 := hpd 0; have hp1 := hpd 1; have hp2 := hpd 2; have hp3 := hpd 3
  rw [hP_eq] at hev hp0 hp1 hp2 hp3 ⊢
  simp only [map_add, map_mul, eval_C, eval_X,
             Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X] at hev hp0 hp1 hp2 hp3
  norm_num at hev hp0 hp1 hp2 hp3
  have hc0 : c0 = 0 := by
    calc c0 = (c0 + c1 + c2 + c3) - (c1 + c2 + c3) := by ring
    _ = 0 - 0 := by rw [hev, hp0]
    _ = 0 := sub_zero 0
  have hc1 : c1 = 0 := by
    calc c1 = (c0 + c1 + c2 + c3) - (c0 + c2 + c3) := by ring
    _ = 0 - 0 := by rw [hev, hp1]
    _ = 0 := sub_zero 0
  have hc2 : c2 = 0 := by
    calc c2 = (c0 + c1 + c2 + c3) - (c0 + c1 + c3) := by ring
    _ = 0 - 0 := by rw [hev, hp2]
    _ = 0 := sub_zero 0
  have hc3 : c3 = 0 := by
    calc c3 = (c0 + c1 + c2 + c3) - (c0 + c1 + c2) := by ring
    _ = 0 - 0 := by rw [hev, hp3]
    _ = 0 := sub_zero 0
  simp [hc0, hc1, hc2, hc3]

theorem cubicHasseJetNullspace_threefold_finrank_eq_zero {F : Type*} [Field F] {m : ℕ} (hm : 5 ≤ m)
    {v : Fin m → Fin 4 → F} (hv : IsProjectiveArc v) :
    Module.finrank F (CubicHasseJetNullspace v) = 0 := by
  rw [cubicHasseJetNullspace_threefold_eq_bot hm hv]
  exact Module.finrank_zero_of_subsingleton

end TruthMines.CatalecticantCubicArcRigidity
