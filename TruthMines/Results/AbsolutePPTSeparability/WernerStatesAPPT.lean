module

public import TruthMines.Results.AbsolutePPTSeparability.HildebrandLMI
public import TruthMines.Results.AbsolutePPTSeparability.WernerStateDefs

/-!
# All-Dimension Characterization of Absolutely PPT Werner States

Resolves the all-dimension Werner state open problem posed by S. Arunachalam, N. Johnston, and
V. Russo, *"Is Absolute Separability Determined by the Partial Transpose?"*, *Quantum Inf. Comput.*
**15** (2015), 0694–0720 (`arXiv:1405.5853v3`, Section 6.1, Theorem 5 & p. 13 open question):
for **every** dimension `n ≥ 2` and **every** `α : ℝ`,
`IsAbsolutelyPPT (wernerState n α) ↔ -1 / ((n : ℝ) - 1) ≤ α ∧ α ≤ 1 / (n : ℝ)`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.AbsolutePPTSeparability

/-- Involution on `Fin n × Fin n` exchanging `{(a, b) : a ≤ b ∧ b + 1 < n}` (`dim Sym^2(ℂ^{n-1})`)
with `{(c, d) : d < c}` (`dim Λ^2(ℂ^n)`) via `(a, b) ↔ (b + 1, a)`. -/
private def wernerSymToAntiPerm (n : ℕ) : Equiv.Perm (Fin n × Fin n) :=
  let f : Fin n × Fin n → Fin n × Fin n := fun r =>
    if h1 : r.1.1 ≤ r.2.1 ∧ r.2.1 + 1 < n then
      (⟨r.2.1 + 1, h1.2⟩, r.1)
    else if h2 : r.2.1 < r.1.1 then
      (r.2, ⟨r.1.1 - 1, by omega⟩)
    else
      r
  have hf_inv : Function.Involutive f := by
    intro ⟨a, b⟩
    dsimp only [f]
    by_cases h1 : a.1 ≤ b.1 ∧ b.1 + 1 < n
    · simp only [h1, and_self, ↓reduceDIte]
      have hn1 : ¬ (b.1 + 1 ≤ a.1 ∧ a.1 + 1 < n) := by omega
      have h2 : a.1 < b.1 + 1 := by omega
      simp only [hn1, h2, ↓reduceDIte]
      ext <;> dsimp
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : b.1 < a.1
      · simp only [h2, ↓reduceDIte]
        have h1' : b.1 ≤ a.1 - 1 ∧ (a.1 - 1) + 1 < n := by have := a.isLt; omega
        simp only [h1', and_self, ↓reduceDIte]
        apply Prod.ext
        · ext; dsimp; omega
        · rfl
      · simp only [h1, h2, ↓reduceDIte]
  { toFun := f, invFun := f, left_inv := hf_inv, right_inv := hf_inv }

private theorem wernerState_eq_schmidtHadamard_diag (n : ℕ) (α : ℝ) :
    let Z : ℝ := (n : ℝ) ^ 2 - (n : ℝ) * α
    wernerState n α =
      unitaryConj (schmidtHadamard (le_refl n))
        (Matrix.diagonal (fun q : Fin n × Fin n =>
          ((Z⁻¹ * (if q.2.1 < q.1.1 then 1 + α else 1 - α) : ℝ) : ℂ))) := by
  intro Z
  let H0 := schmidtHadamard (le_refl n)
  have hH0_mem := schmidtHadamard_mem_unitaryGroup (le_refl n)
  have hH0_mul : H0 * H0ᴴ = 1 := by
    simpa [H0, Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hH0_mem)
  have hS_H0 : swapMatrix n * H0 =
      H0 * Matrix.diagonal (fun q : Fin n × Fin n => if q.2.1 < q.1.1 then (-1 : ℂ) else 1) := by
    ext ⟨i, j⟩ ⟨a, b⟩
    simp only [Matrix.mul_apply, swapMatrix, Matrix.of_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hLHS : (∑ x : Fin n × Fin n,
        (if i = x.2 ∧ j = x.1 then (1 : ℂ) else 0) * H0 x (a, b)) = H0 (j, i) (a, b) := by
      rw [Finset.sum_eq_single (j, i)]
      · simp
      · intro ⟨k, l⟩ _ hne
        have h' : ¬ (i = l ∧ j = k) := fun ⟨h1, h2⟩ => hne (Prod.ext h2.symm h1.symm)
        simp [h']
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hLHS]
    have het : embeddedTranspose (le_refl n) (a, b) = (b, a) := by
      unfold embeddedTranspose; simp [b.isLt]
    simp only [H0, schmidtHadamard, Matrix.of_apply, b.isLt, het, ↓reduceIte]
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · have hne : a.1 ≠ b.1 := ne_of_lt hlt
      have hnb : ¬ (b.1 < a.1) := not_lt_of_gt hlt
      have hab_ne : (a, b) ≠ (b, a) := fun h => hne (congrArg (fun x : Fin n × Fin n => x.1.1) h)
      simp only [hne, hlt, hnb, ↓reduceIte, mul_one]
      by_cases h1 : (j, i) = (a, b) <;> by_cases h2 : (j, i) = (b, a)
      · exact (hab_ne (h1.symm.trans h2)).elim
      · have h3 : (i, j) = (b, a) := Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
        simp only [h1, h3, hab_ne, hab_ne.symm, ↓reduceIte]; ring
      · have h3 : (i, j) = (a, b) := Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)
        simp only [h2, h3, hab_ne, hab_ne.symm, ↓reduceIte]; ring
      · have h3 : (i, j) ≠ (a, b) := fun h => h2 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        have h4 : (i, j) ≠ (b, a) := fun h => h1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        simp only [h1, h2, h3, h4, ↓reduceIte]
    · have ha_eq_b : a = b := Fin.ext heq
      subst ha_eq_b
      simp only [lt_irrefl, ↓reduceIte, mul_one]
      by_cases h1 : (j, i) = (a, a)
      · have h2 : (i, j) = (a, a) := Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
        simp only [h1, h2]
      · have h2 : (i, j) ≠ (a, a) := fun h => h1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        simp only [h1, h2]
    · have hne : a.1 ≠ b.1 := ne_of_gt hgt
      have hnot_lt : ¬ (a.1 < b.1) := not_lt_of_gt hgt
      have hab_ne : (a, b) ≠ (b, a) := fun h => hne (congrArg (fun x : Fin n × Fin n => x.1.1) h)
      simp only [hne, hnot_lt, hgt, ↓reduceIte]
      by_cases h1 : (j, i) = (b, a) <;> by_cases h2 : (j, i) = (a, b)
      · exact (hab_ne.symm (h1.symm.trans h2)).elim
      · have h3 : (i, j) = (a, b) := Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
        simp only [h1, h3, hab_ne, hab_ne.symm, ↓reduceIte]; ring
      · have h3 : (i, j) = (b, a) := Prod.ext (congrArg Prod.snd h2) (congrArg Prod.fst h2)
        simp only [h2, h3, hab_ne, hab_ne.symm, ↓reduceIte]; ring
      · have h3 : (i, j) ≠ (b, a) := fun h => h2 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        have h4 : (i, j) ≠ (a, b) := fun h => h1 (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        simp only [h1, h2, h3, h4, ↓reduceIte]; ring
  have hS_conj : swapMatrix n =
      H0 * Matrix.diagonal (fun q : Fin n × Fin n => if q.2.1 < q.1.1 then (-1 : ℂ) else 1) * H0ᴴ := by
    calc swapMatrix n = (swapMatrix n * H0) * H0ᴴ := by rw [Matrix.mul_assoc, hH0_mul, Matrix.mul_one]
      _ = H0 * Matrix.diagonal _ * H0ᴴ := by rw [hS_H0]
  unfold wernerState unitaryConj
  change ((Z⁻¹ : ℝ) : ℂ) • ((1 : Matrix _ _ ℂ) - (α : ℂ) • swapMatrix n) =
    H0 * Matrix.diagonal _ * H0ᴴ
  have h1_conj : (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) = H0 * 1 * H0ᴴ := by
    rw [Matrix.mul_one, hH0_mul]
  rw [hS_conj]
  conv_lhs => enter [2, 1]; rw [h1_conj]
  have hcomb : ((Z⁻¹ : ℝ) : ℂ) •
      (H0 * 1 * H0ᴴ -
        (α : ℂ) • (H0 * Matrix.diagonal (fun q : Fin n × Fin n =>
          if q.2.1 < q.1.1 then (-1 : ℂ) else 1) * H0ᴴ)) =
      H0 * (((Z⁻¹ : ℝ) : ℂ) • ((1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) -
        (α : ℂ) • Matrix.diagonal (fun q : Fin n × Fin n =>
          if q.2.1 < q.1.1 then (-1 : ℂ) else 1))) * H0ᴴ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  rw [hcomb]
  congr 2
  ext p q
  by_cases hpq : p = q
  · subst hpq
    by_cases hlt : p.2.1 < p.1.1
    · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
        ↓reduceIte, hlt, smul_eq_mul]
      push_cast; ring
    · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply,
        ↓reduceIte, hlt, smul_eq_mul]
      push_cast; ring
  · simp [Matrix.smul_apply, Matrix.sub_apply, hpq]

/-- Necessity direction: for every `2 ≤ n` and `α : ℝ`,
`IsAbsolutelyPPT (wernerState n α)` implies `-1 / (n - 1) ≤ α ∧ α ≤ 1 / n`. -/
theorem mem_Icc_of_wernerState_isAbsolutelyPPT {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hρ : IsAbsolutelyPPT (wernerState n α)) :
    -1 / ((n : ℝ) - 1) ≤ α ∧ α ≤ 1 / (n : ℝ) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  let Z : ℝ := (n : ℝ) ^ 2 - (n : ℝ) * α
  have hZ_ne : Z ≠ 0 := by
    intro hZ0
    have hw0 : wernerState n α = 0 := by
      unfold wernerState; change ((Z⁻¹ : ℝ) : ℂ) • _ = 0; rw [hZ0, inv_zero]; simp
    have htr := hρ.1.2
    rw [hw0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  let lam : Fin n × Fin n → ℝ := fun q => Z⁻¹ * (if q.2.1 < q.1.1 then 1 + α else 1 - α)
  have hW_diag : wernerState n α =
      unitaryConj (schmidtHadamard (le_refl n)) (Matrix.diagonal (fun q => (lam q : ℂ))) :=
    wernerState_eq_schmidtHadamard_diag n α
  have hH0_mem := schmidtHadamard_mem_unitaryGroup (le_refl n)
  have hH0_inv : (schmidtHadamard (le_refl n))ᴴ * schmidtHadamard (le_refl n) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hH0_mem)
  have hlam_nn : ∀ q : Fin n × Fin n, 0 ≤ lam q := fun q => by
    let uq : Fin n × Fin n → ℂ := fun x => schmidtHadamard (le_refl n) x q
    have hnn := (Complex.le_def.mp (hρ.1.1.dotProduct_mulVec_nonneg uq)).1
    have hdiag_eq : (schmidtHadamard (le_refl n))ᴴ * wernerState n α * schmidtHadamard (le_refl n) =
        Matrix.diagonal (fun r => (lam r : ℂ)) := by
      rw [hW_diag]
      unfold unitaryConj
      calc (schmidtHadamard (le_refl n))ᴴ *
              (schmidtHadamard (le_refl n) * Matrix.diagonal (fun r => (lam r : ℂ)) *
                (schmidtHadamard (le_refl n))ᴴ) * schmidtHadamard (le_refl n)
          = ((schmidtHadamard (le_refl n))ᴴ * schmidtHadamard (le_refl n)) *
              Matrix.diagonal (fun r => (lam r : ℂ)) *
              ((schmidtHadamard (le_refl n))ᴴ * schmidtHadamard (le_refl n)) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun r => (lam r : ℂ)) := by
            rw [hH0_inv, Matrix.one_mul, Matrix.mul_one]
    have hqq : ((schmidtHadamard (le_refl n))ᴴ * wernerState n α *
        schmidtHadamard (le_refl n)) q q = (lam q : ℂ) := by
      rw [hdiag_eq, Matrix.diagonal_apply_eq]
    have hquad : ((schmidtHadamard (le_refl n))ᴴ * wernerState n α *
        schmidtHadamard (le_refl n)) q q = star uq ⬝ᵥ (wernerState n α).mulVec uq := by
      simp only [uq, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hquad] at hqq
    have hre := congrArg Complex.re hqq
    simp only [Complex.zero_re, Complex.ofReal_re] at hnn hre
    linarith
  have hZ_pos : 0 < Z := by
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h1 := hlam_nn (i0, i0)
    have h2 := hlam_nn (i1, i0)
    have hlt : i0.1 < i1.1 := by dsimp [i0, i1]; omega
    dsimp [lam] at h1 h2
    simp only [hlt, ↓reduceIte] at h1 h2
    have hZ_inv_nn : 0 ≤ Z⁻¹ := by linarith
    exact lt_of_le_of_ne (inv_nonneg.mp hZ_inv_nn) (Ne.symm hZ_ne)
  have hZ_inv_pos : 0 < Z⁻¹ := inv_pos.mpr hZ_pos
  refine ⟨?_, ?_⟩
  · let π := wernerSymToAntiPerm n
    have hLMI := hildebrandLMI_posSemidef_of_unitary_diag (le_refl n) hH0_mem hW_diag hρ.2 π
    let S_sub : Finset (Fin n) := Finset.univ.erase ⟨n - 1, by omega⟩
    have hmem_sub : ∀ i : Fin n, i ∈ S_sub ↔ i.1 + 1 < n := fun i => by
      simp only [S_sub, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hne
        have hval : i.1 ≠ n - 1 := fun hv => hne (Fin.ext hv)
        have := i.isLt; omega
      · intro hlt h; have := congrArg Fin.val h; dsimp at this; omega
    have hcard_sub : (S_sub.card : ℝ) = (n : ℝ) - 1 := by
      dsimp [S_sub]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hn1 : 1 ≤ n := by omega
      rw [Nat.cast_sub hn1]; norm_num
    let w : Fin n → ℝ := fun i => if i ∈ S_sub then 1 else 0
    have hw_nn : 0 ≤ star w ⬝ᵥ (hildebrandLMI (le_refl n) π lam).mulVec w :=
      hLMI.dotProduct_mulVec_nonneg w
    have hL_entry : ∀ i ∈ S_sub, ∀ j ∈ S_sub,
        hildebrandLMI (le_refl n) π lam i j =
          if i = j then 2 * Z⁻¹ * (1 + α) else 2 * Z⁻¹ * α := by
      intro i hi j hj
      have hi_lt : i.1 + 1 < n := (hmem_sub i).mp hi
      have hj_lt : j.1 + 1 < n := (hmem_sub j).mp hj
      have hcast : ∀ k : Fin n, Fin.castLE (le_refl n) k = k := fun _ => rfl
      have hlam_le : ∀ {a b : Fin n}, a.1 ≤ b.1 → b.1 + 1 < n →
          lam (π (a, b)) = Z⁻¹ * (1 + α) := by
        intro a b hab hb
        have h1 : a.1 ≤ b.1 ∧ b.1 + 1 < n := ⟨hab, hb⟩
        have hlt : a.1 < b.1 + 1 := by omega
        change lam (if h : a.1 ≤ b.1 ∧ b.1 + 1 < n then (⟨b.1 + 1, h.2⟩, a) else _) = _
        simp only [h1, and_self, ↓reduceDIte, lam, hlt, ↓reduceIte]
      have hlam_gt : ∀ {a b : Fin n}, b.1 < a.1 →
          lam (π (a, b)) = Z⁻¹ * (1 - α) := by
        intro a b hba
        have hn1 : ¬ (a.1 ≤ b.1 ∧ b.1 + 1 < n) := by omega
        have hnlt : ¬ (a.1 - 1 < b.1) := by omega
        change lam (if h : a.1 ≤ b.1 ∧ b.1 + 1 < n then (⟨b.1 + 1, h.2⟩, a)
          else if _ : b.1 < a.1 then (b, ⟨a.1 - 1, by omega⟩) else (a, b)) = _
        simp only [hn1, hba, ↓reduceDIte, lam, hnlt, ↓reduceIte]
      simp only [hildebrandLMI, Matrix.of_apply, hcast]
      rcases lt_trichotomy i j with hij | rfl | hij
      · have hne : i ≠ j := ne_of_lt hij
        have hle : i.1 ≤ j.1 := le_of_lt hij
        have hgt : i.1 < j.1 := hij
        simp only [hne, hij, ↓reduceIte, hlam_le hle hj_lt, hlam_gt hgt]; ring
      · simp only [↓reduceIte, hlam_le (le_refl _) hi_lt]; ring
      · have hne : i ≠ j := ne_of_gt hij
        have hnlt : ¬ (i < j) := not_lt_of_gt hij
        have hle : j.1 ≤ i.1 := le_of_lt hij
        have hgt : j.1 < i.1 := hij
        simp only [hne, hnlt, ↓reduceIte, hlam_le hle hi_lt, hlam_gt hgt]; ring
    have hw_eval : star w ⬝ᵥ (hildebrandLMI (le_refl n) π lam).mulVec w =
        2 * Z⁻¹ * ((n : ℝ) - 1) * (1 + ((n : ℝ) - 1) * α) := by
      have hsub_sum : star w ⬝ᵥ (hildebrandLMI (le_refl n) π lam).mulVec w =
          ∑ i ∈ S_sub, ∑ j ∈ S_sub, hildebrandLMI (le_refl n) π lam i j := by
        simp only [dotProduct, Matrix.mulVec, w, Pi.star_apply, star_trivial]
        have hfilt : Finset.filter (fun x => x ∈ S_sub) Finset.univ = S_sub := by ext x; simp
        trans ∑ i : Fin n, (if i ∈ S_sub then (1 : ℝ) else 0) *
            ∑ j ∈ S_sub, hildebrandLMI (le_refl n) π lam i j
        · refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          trans ∑ j : Fin n, if j ∈ S_sub then hildebrandLMI (le_refl n) π lam i j else 0
          · refine Finset.sum_congr rfl fun j _ => by by_cases hj : j ∈ S_sub <;> simp [hj]
          · rw [← Finset.sum_filter, hfilt]
        · trans ∑ i : Fin n, if i ∈ S_sub then
              (∑ j ∈ S_sub, hildebrandLMI (le_refl n) π lam i j) else 0
          · refine Finset.sum_congr rfl fun i _ => by by_cases hi : i ∈ S_sub <;> simp [hi]
          · rw [← Finset.sum_filter, hfilt]
      rw [hsub_sum]
      have hrow : ∀ i ∈ S_sub,
          (∑ j ∈ S_sub, hildebrandLMI (le_refl n) π lam i j) =
            2 * Z⁻¹ * (1 + ((n : ℝ) - 1) * α) := by
        intro i hi
        have hc : (∑ j ∈ S_sub, hildebrandLMI (le_refl n) π lam i j) =
            ∑ j ∈ S_sub, if i = j then 2 * Z⁻¹ * (1 + α) else 2 * Z⁻¹ * α :=
          Finset.sum_congr rfl fun j hj => hL_entry i hi j hj
        rw [hc, ← Finset.add_sum_erase S_sub _ hi]
        have her : (∑ j ∈ S_sub.erase i, if i = j then 2 * Z⁻¹ * (1 + α) else 2 * Z⁻¹ * α) =
            ∑ _j ∈ S_sub.erase i, 2 * Z⁻¹ * α := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [hne]
        have hpos_card : 1 ≤ S_sub.card := Finset.card_pos.mpr ⟨i, hi⟩
        have hcard_er : ((S_sub.erase i).card : ℝ) = (n : ℝ) - 2 := by
          rw [Finset.card_erase_of_mem hi, Nat.cast_sub hpos_card]; norm_num; linarith
        simp only [↓reduceIte, her, Finset.sum_const, nsmul_eq_mul, hcard_er]
        ring
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, hcard_sub]
      ring
    rw [hw_eval] at hw_nn
    have hpos_coeff : 0 < 2 * Z⁻¹ * ((n : ℝ) - 1) := by positivity
    have hfac : 0 ≤ 1 + ((n : ℝ) - 1) * α := by
      have h' : (2 * Z⁻¹ * ((n : ℝ) - 1)) * (1 + ((n : ℝ) - 1) * α) ≥ 0 := by linarith
      exact nonneg_of_mul_nonneg_right h' hpos_coeff
    rw [div_le_iff₀ hn1_pos]
    linarith
  · let vMax : Fin n × Fin n → ℂ := fun p => if p.1 = p.2 then 1 else 0
    have hppt_1 : IsPPT (wernerState n α) := by
      have h := hρ.2 1 (Submonoid.one_mem _)
      simpa [unitaryConj] using h
    have hnn_1 := (Complex.le_def.mp (hppt_1.dotProduct_mulVec_nonneg vMax)).1
    simp only [Complex.zero_re] at hnn_1
    have hq_max : (star vMax ⬝ᵥ (partialTransposeB (wernerState n α)).mulVec vMax).re =
        Z⁻¹ * ((n : ℝ) * (1 - (n : ℝ) * α)) := by
      have hc : star vMax ⬝ᵥ (partialTransposeB (wernerState n α)).mulVec vMax =
          ((Z⁻¹ * ((n : ℝ) * (1 - (n : ℝ) * α)) : ℝ) : ℂ) := by
        change star vMax ⬝ᵥ
            (partialTransposeB (((Z⁻¹ : ℝ) : ℂ) • (1 - (α : ℂ) • swapMatrix n))).mulVec vMax = _
        rw [partialTransposeB_smul, partialTransposeB_sub, partialTransposeB_smul,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        have hdot_diag : ∀ M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ,
            star vMax ⬝ᵥ M.mulVec vMax = ∑ i : Fin n, ∑ j : Fin n, M (i, i) (j, j) := fun M => by
          simp only [dotProduct, Matrix.mulVec, vMax, Pi.star_apply, apply_ite star,
            star_one, star_zero, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, one_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro l _ hjl; simp [Ne.symm hjl]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro k _ hik; simp [Ne.symm hik]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
          hdot_diag, hdot_diag]
        have hs1 : (∑ i : Fin n, ∑ j : Fin n,
            (partialTransposeB (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) (i, i) (j, j)) =
            (n : ℂ) := by
          have hrow : ∀ i : Fin n,
              (∑ j : Fin n,
                (partialTransposeB (1 : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)) (i, i) (j, j)) =
              1 := fun i => by
            rw [Finset.sum_eq_single i]
            · simp [partialTransposeB]
            · intro j _ hji
              have hne : ¬ (i = j ∧ j = i) := fun h => hji h.2
              simp [partialTransposeB, Matrix.one_apply, Prod.mk.injEq, hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          simp_rw [hrow]
          simp
        have hs2 : (∑ i : Fin n, ∑ j : Fin n,
            (partialTransposeB (swapMatrix n)) (i, i) (j, j)) = (n : ℂ) * (n : ℂ) := by
          simp [partialTransposeB, swapMatrix]
        rw [hs1, hs2]; push_cast; ring
      rw [hc, Complex.ofReal_re]
    rw [hq_max] at hnn_1
    have hprod_nn : 0 ≤ (n : ℝ) * (1 - (n : ℝ) * α) :=
      nonneg_of_mul_nonneg_right hnn_1 hZ_inv_pos
    have hfac_nn : 0 ≤ 1 - (n : ℝ) * α :=
      nonneg_of_mul_nonneg_right hprod_nn hn_pos
    rw [le_div_iff₀ hn_pos]
    linarith

/-- **Resolution of Arunachalam–Johnston–Russo's All-Dimension Werner State Open Problem**
(`arXiv:1405.5853v3`, *Quantum Inf. Comput.* **15** (2015), Section 6.1, Theorem 5 & p. 13):
for every dimension `n ≥ 2` and every `α : ℝ`, the `n ⊗ n` Werner operator `wernerState n α` is
absolutely PPT (`IsAbsolutelyPPT`) if and only if `-1 / (n - 1) ≤ α ∧ α ≤ 1 / n`. -/
theorem wernerState_isAbsolutelyPPT_iff {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    IsAbsolutelyPPT (wernerState n α) ↔ -1 / ((n : ℝ) - 1) ≤ α ∧ α ≤ 1 / (n : ℝ) :=
  ⟨mem_Icc_of_wernerState_isAbsolutelyPPT hn,
   fun ⟨hlo, hhi⟩ => wernerState_isAbsolutelyPPT_of_mem_Icc hn hlo hhi⟩

end TruthMines.Results.AbsolutePPTSeparability
