/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Basic.Real.Basic
public import TruthMines.Core.FieldTheory.RealClosed.ArtinSchreierAndRolle
import TruthMines.Core.FieldTheory.RealClosed.Brauer

/-!
# Cohen–Hörmander Sign-Table Quantifier Elimination and Tarski Transfer for `IsRealClosed`

Proves full first-order quantifier elimination and completeness (Tarski–Seidenberg / Tarski's
transfer principle) for the theory of real closed ordered fields
(`[Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]`):

1. **Univariate Polynomial Sign Tables (`SemiSignTable`, `ExactSignTable`)**:
   Partitions any real closed ordered field `R` along a strictly increasing finite root grid
   `z_0 < z_1 < ... < z_{m-1}` into `2m + 1` alternating open intervals and points, proving exact
   column coverage of `R`, index-based root-grid filtering (`filterSignTableCols`), and
   single-polynomial derivative/remainder sign-table insertion (`insertPolyCols`) via
   `exists_root_Ioo`, `sign_eq_on_rootFree_openCell`, `strictMonoOn_Icc_of_derivative_pos`,
   `strictAntiOn_Icc_of_derivative_neg`, and `exists_asymptotic_sign_bound`.
2. **Division-Free Fixed-Degree Pseudo-Remainders (`pseudoRemAt`, `truncBelow`)**:
   Computes pseudo-remainders `(q.coeff d_q)^s * p = Q * q + r` (`r.natDegree < d_q`) uniformly
   over arbitrary commutative rings `A = MvPolynomial (Fin n) ℤ`, commuting identically with
   `Polynomial.map (MvPolynomial.eval a)`.
3. **Uniform Recursive Sign-Table Compiler (`compileBoundedSignTable`)**:
   By nested natural-number induction on `(maxDeg, topCount, subDegSum)`, compiles any finite list
   of parametric polynomials in `(MvPolynomial (Fin n) ℤ)[X]` into a finite list of parameter
   polynomials `cs : List (MvPolynomial (Fin n) ℤ)` and a field-independent combinatorial table
   reconstructor `(Fin cs.length → SignType) → List (Fin ps.length → SignType)`.
4. **First-Order Quantifier Elimination and Tarski's Transfer Principle
   (`OrderedRingFormula.holds_iff_eliminateQuantifiers`, `OrderedRingFormula.holds_zero_iff`)**:
   Every first-order formula in `{0, 1, +, -, *, =, <}` with `ℤ`-coefficients is equivalent
   uniformly across all real closed ordered fields to a quantifier-free `QFPred`, and every closed
   sentence holds in `R` if and only if it holds in `ℝ`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.FieldTheory.RealClosed

open Polynomial

/-! ## Section 1: Univariate Polynomial Sign Tables over `IsRealClosed` -/

section SignTables

universe u

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Membership of `x : R` in the `j`-th open cell (`0 ≤ j ≤ roots.length`) induced by a sorted list
`roots = [z_0, ..., z_{m-1}]`. -/
def InOpenCell (roots : List R) (j : ℕ) (x : R) : Prop :=
  (∀ _ : 0 < j, ∀ hlt : j - 1 < roots.length, roots[j - 1]'hlt < x) ∧
  (∀ hlt : j < roots.length, x < roots[j]'hlt)

theorem inOpenCell_nonempty (roots : List R) (hsort : roots.Pairwise (· < ·))
    {j : ℕ} (hj : j ≤ roots.length) :
    ∃ x : R, InOpenCell roots j x := by
  by_cases hm0 : roots.length = 0
  · have hj0 : j = 0 := by omega
    subst hj0
    exact ⟨0, fun h => (Nat.lt_irrefl 0 h).elim, fun hlt => by omega⟩
  · by_cases hj0 : j = 0
    · subst hj0
      have h0 : 0 < roots.length := by omega
      refine ⟨roots[0]'h0 - 1, fun h => (Nat.lt_irrefl 0 h).elim, fun _ => by linarith⟩
    · by_cases hjm : j = roots.length
      · subst hjm
        have hm1 : roots.length - 1 < roots.length := by omega
        refine ⟨roots[roots.length - 1]'hm1 + 1, fun _ _ => by linarith, fun hlt => by omega⟩
      · have hprev : j - 1 < roots.length := by omega
        have hcur : j < roots.length := by omega
        have hlt_adj : roots[j - 1]'hprev < roots[j]'hcur :=
          List.pairwise_iff_getElem.mp hsort (j - 1) j hprev hcur (by omega)
        refine ⟨(roots[j - 1]'hprev + roots[j]'hcur) / 2,
          fun _ _ => by linarith, fun _ => by linarith⟩

omit [Field R] [IsStrictOrderedRing R] in
theorem trichotomy_openCell_or_root (roots : List R) (hsort : roots.Pairwise (· < ·)) (x : R) :
    (∃ k : Fin roots.length, x = roots[k.val]'k.isLt) ∨
    (∃ j : ℕ, j ≤ roots.length ∧ InOpenCell roots j x) := by
  induction roots with
  | nil =>
    exact Or.inr ⟨0, le_rfl, fun h => (Nat.lt_irrefl 0 h).elim, fun h => by simp at h⟩
  | cons r rs ih =>
    obtain ⟨_, hrs_sort⟩ := List.pairwise_cons.mp hsort
    rcases lt_trichotomy x r with hxr | rfl | hrx
    · refine Or.inr ⟨0, Nat.zero_le _, fun h => (Nat.lt_irrefl 0 h).elim, ?_⟩
      intro _; simpa using hxr
    · exact Or.inl ⟨⟨0, by simp⟩, rfl⟩
    · rcases ih hrs_sort with ⟨⟨k, hk⟩, hxk⟩ | ⟨j, hj, hcell⟩
      · exact Or.inl ⟨⟨k + 1, by simp [hk]⟩, by simpa using hxk⟩
      · refine Or.inr ⟨j + 1, Nat.succ_le_succ hj, ?_, ?_⟩
        · intro _ hlt
          cases j with
          | zero => simpa using hrx
          | succ j' =>
            have hlt' : j' < rs.length := by simp at hlt; omega
            simpa using hcell.1 (Nat.succ_pos j') hlt'
        · intro hlt
          have hlt' : j < rs.length := by simp at hlt; omega
          simpa using hcell.2 hlt'

/-- A sign table for `qs : List R[X]` whose strictly increasing grid `roots` contains at least all
roots of all nonzero polynomials in `qs`. -/
structure SemiSignTable (qs : List R[X]) (roots : List R)
    (cols : List (Fin qs.length → SignType)) : Prop where
  sorted : roots.Pairwise (· < ·)
  len : cols.length = 2 * roots.length + 1
  contains_roots : ∀ (i : Fin qs.length) (x : R), qs[i.val]'i.isLt ≠ 0 →
    (qs[i.val]'i.isLt).eval x = 0 → x ∈ roots
  odd_sign : ∀ (k : ℕ) (hk : k < roots.length) (i : Fin qs.length),
    (cols[2 * k + 1]'(by omega)) i = SignType.sign ((qs[i.val]'i.isLt).eval (roots[k]'hk))
  even_sign : ∀ (j : ℕ) (hj : j ≤ roots.length) (x : R), InOpenCell roots j x →
    ∀ (i : Fin qs.length),
      (cols[2 * j]'(by omega)) i = SignType.sign ((qs[i.val]'i.isLt).eval x)

/-- An exact sign table for `qs : List R[X]`, where every grid point in `roots` is an actual root
of at least one nonzero polynomial in `qs`. -/
structure ExactSignTable (qs : List R[X]) (roots : List R)
    (cols : List (Fin qs.length → SignType)) : Prop extends SemiSignTable qs roots cols where
  exact_roots : ∀ (k : ℕ) (hk : k < roots.length),
    ∃ i : Fin qs.length, qs[i.val]'i.isLt ≠ 0 ∧ (qs[i.val]'i.isLt).eval (roots[k]'hk) = 0

/-- **Fundamental Adequacy of `SemiSignTable`**:
`∃ x : R, B (fun i => sign (qs[i].eval x)) = true` iff `cols.any B = true`. -/
theorem SemiSignTable.exists_eval_iff_any {qs : List R[X]} {roots : List R}
    {cols : List (Fin qs.length → SignType)} (ht : SemiSignTable qs roots cols)
    (B : (Fin qs.length → SignType) → Bool) :
    (∃ x : R, B (fun i => SignType.sign ((qs[i.val]'i.isLt).eval x)) = true) ↔
      cols.any B = true := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx⟩
    rcases trichotomy_openCell_or_root roots ht.sorted x with ⟨k, rfl⟩ | ⟨j, hj, hcell⟩
    · refine ⟨cols[2 * k.val + 1]'(by have := ht.len; omega), List.getElem_mem _, ?_⟩
      rw [← hx]
      congr 1
      funext i
      exact ht.odd_sign k.val k.isLt i
    · refine ⟨cols[2 * j]'(by have := ht.len; omega), List.getElem_mem _, ?_⟩
      rw [← hx]
      congr 1
      funext i
      exact ht.even_sign j hj x hcell i
  · rintro ⟨col, hmem, hB⟩
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
    rcases Nat.even_or_odd idx with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · have hj : j ≤ roots.length := by have := ht.len; omega
      obtain ⟨x, hcell⟩ := inOpenCell_nonempty roots ht.sorted hj
      refine ⟨x, ?_⟩
      rw [← hB]
      congr 1
      funext i
      have hget : cols[j + j]'hidx = cols[2 * j]'(by have := ht.len; omega) := by
        congr 1; omega
      rw [hget]
      exact (ht.even_sign j hj x hcell i).symm
    · have hk : k < roots.length := by have := ht.len; omega
      refine ⟨roots[k]'hk, ?_⟩
      rw [← hB]
      congr 1
      funext i
      exact (ht.odd_sign k hk i).symm

omit [IsStrictOrderedRing R] in
/-- Reindexing polynomials preserves `SemiSignTable`. -/
theorem SemiSignTable.reindex {qs₁ qs₂ : List R[X]} {roots : List R}
    {cols : List (Fin qs₁.length → SignType)} (ht : SemiSignTable qs₁ roots cols)
    (f : Fin qs₂.length → Fin qs₁.length)
    (hf : ∀ i : Fin qs₂.length, qs₂[i.val]'i.isLt = qs₁[(f i).val]'(f i).isLt) :
    SemiSignTable qs₂ roots (cols.map fun col i => col (f i)) where
  sorted := ht.sorted
  len := by simp [ht.len]
  contains_roots := fun i x hnz hev => by
    rw [hf i] at hnz hev
    exact ht.contains_roots (f i) x hnz hev
  odd_sign := fun k hk i => by
    simp only [List.getElem_map, hf i]
    exact ht.odd_sign k hk (f i)
  even_sign := fun j hj x hcell i => by
    simp only [List.getElem_map, hf i]
    exact ht.even_sign j hj x hcell (f i)

/-! ### Direct Index-Based Root-Grid Filtering (`filterSignTableCols`) -/

theorem IsRealClosed.sign_eq_on_rootFree_openCell [IsRealClosed R] {p : R[X]}
    {roots : List R} {j : ℕ}
    (hfree : ∀ z : R, InOpenCell roots j z → p.eval z ≠ 0)
    {x y : R} (hx : InOpenCell roots j x) (hy : InOpenCell roots j y) :
    SignType.sign (p.eval x) = SignType.sign (p.eval y) := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · by_contra hne
    have hpx0 : p.eval x ≠ 0 := hfree x hx
    have hpy0 : p.eval y ≠ 0 := hfree y hy
    have hprod_neg : p.eval x * p.eval y < 0 := by
      rcases lt_or_gt_of_ne hpx0 with h1 | h1 <;> rcases lt_or_gt_of_ne hpy0 with h2 | h2
      · exfalso; apply hne; rw [sign_neg h1, sign_neg h2]
      · exact mul_neg_of_neg_of_pos h1 h2
      · exact mul_neg_of_pos_of_neg h1 h2
      · exfalso; apply hne; rw [sign_pos h1, sign_pos h2]
    obtain ⟨c, hxc, hcy, hc0⟩ := IsRealClosed.exists_root_Ioo hxy hprod_neg
    have hc_cell : InOpenCell roots j c :=
      ⟨fun hj hlt => (hx.1 hj hlt).trans hxc, fun hlt => hcy.trans (hy.2 hlt)⟩
    exact hfree c hc_cell hc0
  · rfl
  · by_contra hne
    have hpx0 : p.eval x ≠ 0 := hfree x hx
    have hpy0 : p.eval y ≠ 0 := hfree y hy
    have hprod_neg : p.eval y * p.eval x < 0 := by
      rcases lt_or_gt_of_ne hpy0 with h1 | h1 <;> rcases lt_or_gt_of_ne hpx0 with h2 | h2
      · exfalso; apply hne; rw [sign_neg h1, sign_neg h2]
      · exact mul_neg_of_neg_of_pos h1 h2
      · exact mul_neg_of_pos_of_neg h1 h2
      · exfalso; apply hne; rw [sign_pos h1, sign_pos h2]
    obtain ⟨c, hyc, hcx, hc0⟩ := IsRealClosed.exists_root_Ioo hyx hprod_neg
    have hc_cell : InOpenCell roots j c :=
      ⟨fun hj hlt => (hy.1 hj hlt).trans hyc, fun hlt => hcx.trans (hx.2 hlt)⟩
    exact hfree c hc_cell hc0

/-- Pure combinatorial filtering of a `(fg ++ aux)` sign table down to an exact `fg` sign table,
simultaneously returning the full `(fg ++ aux)` odd columns at all surviving `fg`-roots. -/
def filterSignTableCols (n_fg n_aux : ℕ) (fgNonzero : Fin n_fg → Bool)
    (cols : List (Fin (n_fg + n_aux) → SignType)) :
    List (Fin n_fg → SignType) × List (Fin (n_fg + n_aux) → SignType) :=
  let m := cols.length / 2
  let defaultFull : Fin (n_fg + n_aux) → SignType := fun _ => 0
  let keepIdx (k : ℕ) : Bool :=
    let oddCol := cols.getD (2 * k + 1) defaultFull
    (List.finRange n_fg).any fun i =>
      fgNonzero i && decide (oddCol (Fin.castAdd n_aux i) = 0)
  let kept : List ℕ := (List.range m).filter keepIdx
  let m' := kept.length
  let proj (col : Fin (n_fg + n_aux) → SignType) : Fin n_fg → SignType :=
    fun i => col (Fin.castAdd n_aux i)
  let outCols : List (Fin n_fg → SignType) :=
    List.ofFn fun idx : Fin (2 * m' + 1) =>
      if idx.val % 2 = 1 then
        let j := idx.val / 2
        proj (cols.getD (2 * kept.getD j 0 + 1) defaultFull)
      else
        let j := idx.val / 2
        if j = 0 then
          proj (cols.getD 0 defaultFull)
        else
          proj (cols.getD (2 * kept.getD (j - 1) 0 + 2) defaultFull)
  let outOddsFull : List (Fin (n_fg + n_aux) → SignType) :=
    kept.map fun k => cols.getD (2 * k + 1) defaultFull
  (outCols, outOddsFull)

theorem filterSignTableCols_spec [IsRealClosed R]
    (fg aux : List R[X])
    (fgNonzero : Fin fg.length → Bool)
    (hnz : ∀ i : Fin fg.length, fgNonzero i = true ↔ fg[i.val]'i.isLt ≠ 0)
    {roots : List R} {cols : List (Fin (fg.length + aux.length) → SignType)}
    (ht : SemiSignTable (fg ++ aux) roots
      (cols.map fun c i => c (Fin.cast List.length_append i))) :
    let res := filterSignTableCols fg.length aux.length fgNonzero cols
    ∃ (roots' : List R) (hlen2 : res.2.length = roots'.length),
      ExactSignTable fg roots' res.1 ∧
      (∀ (j : ℕ) (hj : j < roots'.length),
        (∀ i : Fin fg.length,
          (res.2[j]'(by omega)) (Fin.castAdd aux.length i) =
            SignType.sign ((fg[i.val]'i.isLt).eval (roots'[j]'hj))) ∧
        (∀ i : Fin aux.length,
          (res.2[j]'(by omega)) (Fin.natAdd fg.length i) =
            SignType.sign ((aux[i.val]'i.isLt).eval (roots'[j]'hj)))) := by
  intro res
  let m := roots.length
  have hcols_len : cols.length = 2 * m + 1 := by
    have h1 := ht.len
    simpa only [List.length_map] using h1
  have hm_eq : cols.length / 2 = m := by omega
  let defaultFull : Fin (fg.length + aux.length) → SignType := fun _ => 0
  let keepIdx (k : ℕ) : Bool :=
    let oddCol := cols.getD (2 * k + 1) defaultFull
    (List.finRange fg.length).any fun i =>
      fgNonzero i && decide (oddCol (Fin.castAdd aux.length i) = 0)
  let kept : List ℕ := (List.range (cols.length / 2)).filter keepIdx
  have hkept_lt : kept.Pairwise (· < ·) := List.pairwise_lt_range.filter keepIdx
  have hkept_mem_lt : ∀ k ∈ kept, k < m := by
    intro k hk
    have hlt0 := List.mem_range.mp (List.mem_of_mem_filter hk)
    omega
  let roots' : List R := kept.map fun k => roots.getD k 0
  have hroots'_len : roots'.length = kept.length := by simp [roots']
  have hroots'_get : ∀ (j : ℕ) (hj : j < kept.length),
      roots'[j]'(by simp [roots', hj]) =
        roots[kept[j]'hj]'(hkept_mem_lt _ (List.getElem_mem hj)) := by
    intro j hj
    have hlt_k : kept[j]'hj < roots.length := hkept_mem_lt _ (List.getElem_mem hj)
    simp [roots', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_k]
  have hroots'_sort : roots'.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro j₁ j₂ hj₁ hj₂ hlt
    have hj₁' : j₁ < kept.length := by simpa [roots'] using hj₁
    have hj₂' : j₂ < kept.length := by simpa [roots'] using hj₂
    rw [hroots'_get j₁ hj₁', hroots'_get j₂ hj₂']
    have hk_lt : kept[j₁]'hj₁' < kept[j₂]'hj₂' :=
      List.pairwise_iff_getElem.mp hkept_lt j₁ j₂ hj₁' hj₂' hlt
    exact List.pairwise_iff_getElem.mp ht.sorted _ _ _ _ hk_lt
  have hcast_id : ∀ x : Fin (fg.length + aux.length),
      Fin.cast List.length_append (Fin.cast List.length_append.symm x) = x :=
    fun _ => Fin.ext rfl
  have hodd_fg : ∀ (k : ℕ) (hk : k < m) (i : Fin fg.length),
      (cols[2 * k + 1]'(by omega)) (Fin.castAdd aux.length i) =
        SignType.sign ((fg[i.val]'i.isLt).eval (roots[k]'hk)) := by
    intro k hk i
    have hs := ht.odd_sign k hk (Fin.cast List.length_append.symm (Fin.castAdd aux.length i))
    simp only [List.getElem_map, hcast_id] at hs
    rw [hs]
    congr 2
    exact List.getElem_append_left i.isLt
  have hodd_aux : ∀ (k : ℕ) (hk : k < m) (i : Fin aux.length),
      (cols[2 * k + 1]'(by omega)) (Fin.natAdd fg.length i) =
        SignType.sign ((aux[i.val]'i.isLt).eval (roots[k]'hk)) := by
    intro k hk i
    have hs := ht.odd_sign k hk (Fin.cast List.length_append.symm (Fin.natAdd fg.length i))
    simp only [List.getElem_map, hcast_id] at hs
    rw [hs]
    congr 2
    change (fg ++ aux)[fg.length + i.val] = aux[i.val]
    rw [List.getElem_append_right (Nat.le_add_right fg.length i.val)]
    congr 1; omega
  have heven_fg : ∀ (j : ℕ) (hj : j ≤ m) (x : R), InOpenCell roots j x → ∀ (i : Fin fg.length),
      (cols[2 * j]'(by omega)) (Fin.castAdd aux.length i) =
        SignType.sign ((fg[i.val]'i.isLt).eval x) := by
    intro j hj x hcell i
    have hs := ht.even_sign j hj x hcell
      (Fin.cast List.length_append.symm (Fin.castAdd aux.length i))
    simp only [List.getElem_map, hcast_id] at hs
    rw [hs]
    congr 2
    exact List.getElem_append_left i.isLt
  have hkeep_iff : ∀ (k : ℕ) (hk : k < m),
      keepIdx k = true ↔
        ∃ i : Fin fg.length, fg[i.val]'i.isLt ≠ 0 ∧ (fg[i.val]'i.isLt).eval (roots[k]'hk) = 0 := by
    intro k hk
    dsimp [keepIdx]
    have hgetD : cols.getD (2 * k + 1) defaultFull = cols[2 * k + 1]'(by omega) := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 2 * k + 1 < cols.length)]
    rw [hgetD]
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨i, hfnz, h0⟩
      refine ⟨i, (hnz i).mp hfnz, ?_⟩
      have hs := hodd_fg k hk i
      rw [h0] at hs
      exact sign_eq_zero_iff.mp hs.symm
    · rintro ⟨i, hfnz, hev⟩
      refine ⟨i, (hnz i).mpr hfnz, ?_⟩
      rw [hodd_fg k hk i, hev, sign_zero]
  have hcontains_fg : ∀ (i : Fin fg.length) (x : R), fg[i.val]'i.isLt ≠ 0 →
      (fg[i.val]'i.isLt).eval x = 0 → x ∈ roots' := by
    intro i x hfnz hev
    have hmem_orig : x ∈ roots :=
      ht.contains_roots (Fin.cast List.length_append.symm (Fin.castAdd aux.length i)) x
        (by simpa [List.getElem_append_left i.isLt] using hfnz)
        (by simpa [List.getElem_append_left i.isLt] using hev)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem_orig
    have hki : keepIdx k = true := (hkeep_iff k hk).mpr ⟨i, hfnz, hev⟩
    have hk_kept : k ∈ kept := List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hki⟩
    obtain ⟨j, hj, hkj⟩ := List.getElem_of_mem hk_kept
    have hget : roots'[j]'(by simp [roots', hj]) = roots[k]'hk := by
      rw [hroots'_get j hj]
      congr 1
    rw [← hget]
    exact List.getElem_mem _
  have hexact_fg : ∀ (j : ℕ) (hj : j < roots'.length),
      ∃ i : Fin fg.length, fg[i.val]'i.isLt ≠ 0 ∧ (fg[i.val]'i.isLt).eval (roots'[j]'hj) = 0 := by
    intro j hj
    have hj' : j < kept.length := by simpa [roots'] using hj
    have hk_mem : kept[j]'hj' ∈ kept := List.getElem_mem hj'
    have hk_lt : kept[j]'hj' < m := hkept_mem_lt _ hk_mem
    have hki : keepIdx (kept[j]'hj') = true := (List.mem_filter.mp hk_mem).2
    obtain ⟨i, hfnz, hev⟩ := (hkeep_iff _ hk_lt).mp hki
    refine ⟨i, hfnz, ?_⟩
    rw [hroots'_get j hj']
    exact hev
  let proj (col : Fin (fg.length + aux.length) → SignType) : Fin fg.length → SignType :=
    fun i => col (Fin.castAdd aux.length i)
  let outFn (idx : Fin (2 * kept.length + 1)) : Fin fg.length → SignType :=
    if idx.val % 2 = 1 then
      proj (cols.getD (2 * kept.getD (idx.val / 2) 0 + 1) defaultFull)
    else if idx.val / 2 = 0 then
      proj (cols.getD 0 defaultFull)
    else
      proj (cols.getD (2 * kept.getD (idx.val / 2 - 1) 0 + 2) defaultFull)
  have hres1_eq : res.1 = List.ofFn outFn := rfl
  have hkeep_mem_eq : res.2 = kept.map fun k => cols.getD (2 * k + 1) defaultFull := rfl
  have hres1_get : ∀ (idx : ℕ) (h₁ : idx < res.1.length) (h₂ : idx < 2 * kept.length + 1),
      res.1[idx]'h₁ = outFn ⟨idx, h₂⟩ :=
    fun idx _ _ => List.getElem_ofFn _
  have hres2_get_map : ∀ (idx : ℕ) (h₁ : idx < res.2.length) (h₂ : idx < kept.length),
      res.2[idx]'h₁ = cols.getD (2 * (kept[idx]'h₂) + 1) defaultFull :=
    fun idx _ _ => List.getElem_map _
  have hlen2 : res.2.length = roots'.length := by
    rw [hkeep_mem_eq, List.length_map, hroots'_len]
  have hout1_len : res.1.length = 2 * roots'.length + 1 := by
    rw [hres1_eq, List.length_ofFn, hroots'_len]
  refine ⟨roots', hlen2, ⟨⟨hroots'_sort, hout1_len, hcontains_fg, ?_, ?_⟩, hexact_fg⟩, ?_⟩
  · intro j hj i
    have hj' : j < kept.length := by simpa [roots'] using hj
    have hk_lt : kept[j]'hj' < m := hkept_mem_lt _ (List.getElem_mem hj')
    rw [hres1_get (2 * j + 1) _ (by omega)]
    dsimp only [outFn, proj]
    have hmod : (2 * j + 1) % 2 = 1 := by omega
    have hdiv : (2 * j + 1) / 2 = j := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    have hkept_getD : kept.getD j 0 = kept[j]'hj' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    have hcols_getD :
        cols.getD (2 * (kept[j]'hj') + 1) defaultFull =
          cols[2 * (kept[j]'hj') + 1]'(by omega) := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 2 * (kept[j]'hj') + 1 < cols.length)]
    rw [hkept_getD, hcols_getD, hodd_fg _ hk_lt i, hroots'_get j hj']
  · intro j hj x hcell i
    have hj' : j ≤ kept.length := by simpa [roots'] using hj
    have hfree_fg : fg[i.val]'i.isLt ≠ 0 →
        ∀ z : R, InOpenCell roots' j z → (fg[i.val]'i.isLt).eval z ≠ 0 := by
      intro hfnz z hz hevz
      have hmem := hcontains_fg i z hfnz hevz
      obtain ⟨k_idx, hk_idx, rfl⟩ := List.getElem_of_mem hmem
      by_cases hkj : k_idx < j
      · have hprev : j - 1 < roots'.length := by omega
        have hle_prev : roots'[k_idx]'hk_idx ≤ roots'[j - 1]'hprev := by
          rcases eq_or_lt_of_le (by omega : k_idx ≤ j - 1) with rfl | hlt
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hroots'_sort k_idx (j - 1) hk_idx hprev hlt).le
        exact not_lt_of_ge hle_prev (hz.1 (by omega) hprev)
      · have hge_j : j ≤ k_idx := by omega
        have hcur : j < roots'.length := by omega
        have hge_cur : roots'[j]'hcur ≤ roots'[k_idx]'hk_idx := by
          rcases eq_or_lt_of_le hge_j with rfl | hlt
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp hroots'_sort j k_idx hcur hk_idx hlt).le
        exact not_lt_of_ge hge_cur (hz.2 hcur)
    rw [hres1_get (2 * j) _ (by omega)]
    dsimp only [outFn, proj]
    have hdiv : (2 * j) / 2 = j := by omega
    by_cases hj0 : j = 0
    · subst hj0
      simp only [Nat.mul_zero, Nat.zero_mod, zero_ne_one, ↓reduceIte, Nat.zero_div]
      have hcols0 : cols.getD 0 defaultFull = cols[0]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < cols.length)]
      rw [hcols0]
      obtain ⟨x₀, hx₀_orig⟩ := inOpenCell_nonempty roots ht.sorted (Nat.zero_le m)
      have hx₀_new : InOpenCell roots' 0 x₀ := by
        refine ⟨fun h => (Nat.lt_irrefl 0 h).elim, fun hlt => ?_⟩
        have h0_kept : 0 < kept.length := by simpa [roots'] using hlt
        have hk0_lt : kept[0]'h0_kept < m := hkept_mem_lt _ (List.getElem_mem h0_kept)
        rw [hroots'_get 0 h0_kept]
        have h0_le : roots[0]'(by omega) ≤ roots[kept[0]'h0_kept]'hk0_lt := by
          rcases Nat.eq_zero_or_pos (kept[0]'h0_kept) with heq | hpos
          · simp [heq]
          · exact (List.pairwise_iff_getElem.mp ht.sorted 0 _ (by omega) hk0_lt hpos).le
        exact (hx₀_orig.2 (by omega)).trans_le h0_le
      rw [heven_fg 0 (Nat.zero_le m) x₀ hx₀_orig i]
      by_cases hfnz : fg[i.val]'i.isLt = 0
      · simp [hfnz]
      · exact IsRealClosed.sign_eq_on_rootFree_openCell (hfree_fg hfnz) hx₀_new hcell
    · have h1not : ¬ ((2 * j) % 2 = 1) := by omega
      simp only [h1not, ↓reduceIte, hdiv, hj0]
      have hj_prev : j - 1 < kept.length := by omega
      have hk_prev : kept[j - 1]'hj_prev < m := hkept_mem_lt _ (List.getElem_mem hj_prev)
      have hkept_getD : kept.getD (j - 1) 0 = kept[j - 1]'hj_prev := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_prev]
      have hcols_getD :
          cols.getD (2 * (kept[j - 1]'hj_prev) + 2) defaultFull =
            cols[2 * (kept[j - 1]'hj_prev) + 2]'(by omega) := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega : 2 * (kept[j - 1]'hj_prev) + 2 < cols.length)]
      rw [hkept_getD, hcols_getD]
      obtain ⟨x₀, hx₀_orig⟩ :=
        inOpenCell_nonempty roots ht.sorted (by omega : kept[j - 1]'hj_prev + 1 ≤ m)
      have hx₀_new : InOpenCell roots' j x₀ := by
        refine ⟨fun _ _ => ?_, fun hlt => ?_⟩
        · rw [hroots'_get (j - 1) hj_prev]
          exact hx₀_orig.1 (Nat.succ_pos _) hk_prev
        · have hj_lt_kept : j < kept.length := by simpa [roots'] using hlt
          have hk_cur : kept[j]'hj_lt_kept < m := hkept_mem_lt _ (List.getElem_mem hj_lt_kept)
          rw [hroots'_get j hj_lt_kept]
          have hstep_lt : kept[j - 1]'hj_prev < kept[j]'hj_lt_kept :=
            List.pairwise_iff_getElem.mp hkept_lt (j - 1) j hj_prev hj_lt_kept (by omega)
          have hstep_le : kept[j - 1]'hj_prev + 1 ≤ kept[j]'hj_lt_kept := by omega
          have hroot_le :
              roots[kept[j - 1]'hj_prev + 1]'(by omega) ≤ roots[kept[j]'hj_lt_kept]'hk_cur := by
            rcases eq_or_lt_of_le hstep_le with heq | hlt_k
            · simp [heq]
            · exact (List.pairwise_iff_getElem.mp ht.sorted _ _ (by omega) hk_cur hlt_k).le
          exact (hx₀_orig.2 (by omega)).trans_le hroot_le
      have hc_idx :
          cols[2 * (kept[j - 1]'hj_prev) + 2]'(by omega) =
            cols[2 * (kept[j - 1]'hj_prev + 1)]'(by omega) := by congr 1
      rw [hc_idx, heven_fg (kept[j - 1]'hj_prev + 1) (by omega) x₀ hx₀_orig i]
      by_cases hfnz : fg[i.val]'i.isLt = 0
      · simp [hfnz]
      · exact IsRealClosed.sign_eq_on_rootFree_openCell (hfree_fg hfnz) hx₀_new hcell
  · intro j hj
    have hj' : j < kept.length := by simpa [roots'] using hj
    have hk_lt : kept[j]'hj' < m := hkept_mem_lt _ (List.getElem_mem hj')
    have hres2_get :
        res.2[j]'(by omega) = cols[2 * (kept[j]'hj') + 1]'(by omega) := by
      rw [hres2_get_map j _ hj']
      have hlt_c : 2 * (kept[j]'hj') + 1 < cols.length := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_c]
    rw [hres2_get, hroots'_get j hj']
    exact ⟨fun i => hodd_fg _ hk_lt i, fun i => hodd_aux _ hk_lt i⟩

end SignTables

/-! ## Section 2: Division-Free Fixed-Degree Pseudo-Remainders over `CommRing` -/

section PseudoRemainder

variable {A : Type*} [CommRing A]

/-- Syntactic truncation of `p : A[X]` to terms of degree `< d` (`natDegree ≤ d - 1`). -/
noncomputable def truncBelow (d : ℕ) (p : A[X]) : A[X] :=
  ∑ i ∈ Finset.range d, monomial i (p.coeff i)

theorem coeff_truncBelow (d : ℕ) (p : A[X]) (k : ℕ) :
    (truncBelow d p).coeff k = if k < d then p.coeff k else 0 := by
  unfold truncBelow
  rw [finsetSum_coeff]
  by_cases hk : k < d
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro i _ hik; exact coeff_monomial_of_ne _ hik.symm
    · intro hnot; exact (hnot (Finset.mem_range.mpr hk)).elim
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hik : k ≠ i := by have := Finset.mem_range.mp hi; omega
    exact coeff_monomial_of_ne _ hik

theorem natDegree_truncBelow_le (d : ℕ) (p : A[X]) :
    (truncBelow d p).natDegree ≤ d - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_truncBelow, ite_eq_right (by omega)]

theorem map_truncBelow {B : Type*} [CommRing B] (φ : A →+* B) (d : ℕ) (p : A[X]) :
    (truncBelow d p).map φ = truncBelow d (p.map φ) := by
  ext k
  simp only [coeff_map, coeff_truncBelow]
  split <;> simp

/-- When `p.natDegree ≤ d` and `φ (p.coeff d) = 0`, `p.map φ` equals `(truncBelow d p).map φ`. -/
theorem map_eq_map_truncBelow_of_coeff_zero {B : Type*} [CommRing B] (φ : A →+* B)
    {d : ℕ} {p : A[X]} (hp : p.natDegree ≤ d) (h0 : φ (p.coeff d) = 0) :
    p.map φ = (truncBelow d p).map φ := by
  ext k
  rw [coeff_map, coeff_map, coeff_truncBelow]
  by_cases hlt : k < d
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt, map_zero]
    rcases eq_or_lt_of_le (by omega : d ≤ k) with rfl | hgt
    · exact h0
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt), map_zero]

/-- One deterministic degree-lowering step reducing degree `k ≥ d_q` using `q` (`q.natDegree ≤ d_q`). -/
noncomputable def pseudoStep (q : A[X]) (d_q : ℕ) (acc : A[X]) (k : ℕ) : A[X] :=
  C (q.coeff d_q) * acc - C (acc.coeff k) * monomial (k - d_q) 1 * q

private theorem pseudoStep_spec {q acc : A[X]} {d_q k : ℕ}
    (hq : q.natDegree ≤ d_q) (hacc : acc.natDegree ≤ k) (hk : d_q ≤ k) :
    (pseudoStep q d_q acc k).natDegree ≤ k - 1 ∧
      C (q.coeff d_q) * acc =
        (C (acc.coeff k) * monomial (k - d_q) 1) * q + pseudoStep q d_q acc k := by
  refine ⟨?_, by unfold pseudoStep; ring⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  unfold pseudoStep
  rw [coeff_sub, coeff_C_mul]
  have hterm : (C (acc.coeff k) * monomial (k - d_q) 1 * q).coeff n =
      acc.coeff k * (if k - d_q ≤ n then q.coeff (n - (k - d_q)) else 0) := by
    rw [mul_assoc, coeff_C_mul, ← C_mul_X_pow_eq_monomial, map_one, one_mul, coeff_X_pow_mul']
  rcases eq_or_lt_of_le (by omega : k ≤ n) with rfl | hgt
  · rw [hterm, ite_eq_left (by omega), show k - (k - d_q) = d_q by omega, mul_comm, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hacc hgt), mul_zero, hterm,
      ite_eq_left (by omega), coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by omega)),
      mul_zero, sub_self]

/-- Deterministic fixed-step pseudo-remainder reducing `(p, d_p)` modulo `(q, d_q)` (`1 ≤ d_q`). -/
noncomputable def pseudoRemLoop (q : A[X]) (d_q : ℕ) : ℕ → A[X] → (A[X] × ℕ)
  | 0, acc => (acc, 0)
  | s + 1, acc =>
      let acc' := pseudoStep q d_q acc (d_q + s)
      let (r, cnt) := pseudoRemLoop q d_q s acc'
      (r, cnt + 1)

noncomputable def pseudoRemAt (d_p d_q : ℕ) (p q : A[X]) : A[X] × ℕ :=
  if d_p < d_q then (p, 0)
  else pseudoRemLoop q d_q (d_p - d_q + 1) p

theorem pseudoRemAt_spec {d_p d_q : ℕ} (hdq : 1 ≤ d_q) {p q : A[X]}
    (hp : p.natDegree ≤ d_p) (hq : q.natDegree ≤ d_q) :
    let (r, s) := pseudoRemAt d_p d_q p q
    r.natDegree ≤ d_q - 1 ∧
      ∃ Q : A[X], C ((q.coeff d_q) ^ s) * p = Q * q + r := by
  unfold pseudoRemAt
  by_cases hlt : d_p < d_q
  · simp only [ite_eq_left hlt]
    refine ⟨by omega, 0, ?_⟩
    simp
  · simp only [ite_eq_right hlt]
    have hloop : ∀ (t : ℕ) (acc : A[X]),
        acc.natDegree ≤ d_q + t - 1 →
        let (r, cnt) := pseudoRemLoop q d_q t acc
        cnt = t ∧ r.natDegree ≤ d_q - 1 ∧
          ∃ Q : A[X], C ((q.coeff d_q) ^ cnt) * acc = Q * q + r := by
      intro t
      induction t with
      | zero =>
        intro acc hacc
        dsimp [pseudoRemLoop]
        refine ⟨rfl, by omega, 0, by simp⟩
      | succ s ih =>
        intro acc hacc
        have hacc' : acc.natDegree ≤ d_q + s := by omega
        obtain ⟨hdeg_step, heq_step⟩ := pseudoStep_spec hq hacc' (Nat.le_add_right d_q s)
        have hdeg_next : (pseudoStep q d_q acc (d_q + s)).natDegree ≤ d_q + s - 1 := hdeg_step
        have hrec := ih (pseudoStep q d_q acc (d_q + s)) hdeg_next
        rcases hpl : pseudoRemLoop q d_q s (pseudoStep q d_q acc (d_q + s)) with ⟨r, cnt⟩
        rw [hpl] at hrec
        rcases hrec with ⟨hcnt_eq, hr_deg, Q₁, hQ₁⟩
        subst cnt
        dsimp [pseudoRemLoop]
        rw [hpl]
        refine ⟨rfl, hr_deg, C ((q.coeff d_q) ^ s) * (C (acc.coeff (d_q + s)) * monomial s 1) + Q₁, ?_⟩
        calc C ((q.coeff d_q) ^ (s + 1)) * acc
            = C ((q.coeff d_q) ^ s) * (C (q.coeff d_q) * acc) := by
                rw [pow_succ, map_mul, mul_assoc]
          _ = C ((q.coeff d_q) ^ s) *
                ((C (acc.coeff (d_q + s)) * monomial (d_q + s - d_q) 1) * q +
                  pseudoStep q d_q acc (d_q + s)) := by rw [heq_step]
          _ = C ((q.coeff d_q) ^ s) * (C (acc.coeff (d_q + s)) * monomial s 1) * q +
                C ((q.coeff d_q) ^ s) * pseudoStep q d_q acc (d_q + s) := by
                rw [Nat.add_sub_cancel_left]; ring
          _ = (C ((q.coeff d_q) ^ s) * (C (acc.coeff (d_q + s)) * monomial s 1) + Q₁) * q + r := by
                rw [hQ₁]; ring
    have hinit : p.natDegree ≤ d_q + (d_p - d_q + 1) - 1 := by omega
    have hres := hloop (d_p - d_q + 1) p hinit
    rcases hpl : pseudoRemLoop q d_q (d_p - d_q + 1) p with ⟨r, cnt⟩
    rw [hpl] at hres
    exact ⟨hres.2.1, hres.2.2⟩

theorem map_pseudoRemAt {B : Type*} [CommRing B] (φ : A →+* B)
    (d_p d_q : ℕ) (p q : A[X]) :
    ((pseudoRemAt d_p d_q p q).1.map φ, (pseudoRemAt d_p d_q p q).2) =
      pseudoRemAt d_p d_q (p.map φ) (q.map φ) := by
  have hstep : ∀ (acc : A[X]) (k : ℕ),
      (pseudoStep q d_q acc k).map φ = pseudoStep (q.map φ) d_q (acc.map φ) k := by
    intro acc k
    unfold pseudoStep
    simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_monomial]
  unfold pseudoRemAt
  by_cases hlt : d_p < d_q
  · simp [ite_eq_left hlt]
  · simp only [ite_eq_right hlt]
    have hloop : ∀ (t : ℕ) (acc : A[X]),
        ((pseudoRemLoop q d_q t acc).1.map φ, (pseudoRemLoop q d_q t acc).2) =
          pseudoRemLoop (q.map φ) d_q t (acc.map φ) := by
      intro t
      induction t with
      | zero => intro acc; rfl
      | succ s ih =>
        intro acc
        dsimp [pseudoRemLoop]
        rw [← hstep acc (d_q + s), ← ih (pseudoStep q d_q acc (d_q + s))]
    exact hloop (d_p - d_q + 1) p

end PseudoRemainder

/-! ## Section 2b: Single-Polynomial Sign-Table Insertion (`insertPolyCols`) -/

section InsertPoly

universe u

/-- Replace index `0` in a `Fin (n + 1)` sign vector while keeping indices `1..n` unchanged. -/
def setHeadSign {n : ℕ} (s : SignType) (col : Fin (n + 1) → SignType) : Fin (n + 1) → SignType :=
  Fin.cases s (fun i => col i.succ)

@[simp]
theorem setHeadSign_zero {n : ℕ} (s : SignType) (col : Fin (n + 1) → SignType) :
    setHeadSign s col 0 = s := rfl

@[simp]
theorem setHeadSign_succ {n : ℕ} (s : SignType) (col : Fin (n + 1) → SignType) (i : Fin n) :
    setHeadSign s col i.succ = col i.succ := rfl

def insertPolyPrefix (n_gs deg_p : ℕ) (lcSign : SignType)
    (cols_fg : List (Fin (n_gs + 1) → SignType)) (pOdds : List SignType) (m : ℕ) :
    ℕ → List (Fin (n_gs + 1) → SignType)
  | 0 =>
      let defaultCol : Fin (n_gs + 1) → SignType := fun _ => 0
      let evenCol := cols_fg.getD 0 defaultCol
      let derivSign := evenCol 0
      let sL : SignType := (if deg_p % 2 == 0 then 1 else -1) * lcSign
      let sR : SignType :=
        if 0 = m then lcSign
        else
          let pb := pOdds.getD 0 0
          if pb != 0 then pb else -derivSign
      if sL == sR then [setHeadSign sL evenCol]
      else [setHeadSign sL evenCol, setHeadSign 0 evenCol, setHeadSign sR evenCol]
  | k + 1 =>
      let defaultCol : Fin (n_gs + 1) → SignType := fun _ => 0
      let oddCol := setHeadSign (pOdds.getD k 0) (cols_fg.getD (2 * k + 1) defaultCol)
      let evenCol := cols_fg.getD (2 * (k + 1)) defaultCol
      let derivSign := evenCol 0
      let pa := pOdds.getD k 0
      let sL : SignType := if pa != 0 then pa else derivSign
      let sR : SignType :=
        if k + 1 = m then lcSign
        else
          let pb := pOdds.getD (k + 1) 0
          if pb != 0 then pb else -derivSign
      let cellCols :=
        if sL == sR then [setHeadSign sL evenCol]
        else [setHeadSign sL evenCol, setHeadSign 0 evenCol, setHeadSign sR evenCol]
      insertPolyPrefix n_gs deg_p lcSign cols_fg pOdds m k ++ (oddCol :: cellCols)

/-- Combinatorial sign-table insertion of `p` (of exact degree `deg_p ≥ 1` and leading-coefficient
sign `lcSign`) ahead of `gs`, given a sign table `cols_fg` for `(derivative p) :: gs` and the signs
`pOdds` of `p` at the `cols_fg.length / 2` grid points of `cols_fg`. -/
def insertPolyCols (n_gs deg_p : ℕ) (lcSign : SignType)
    (cols_fg : List (Fin (n_gs + 1) → SignType)) (pOdds : List SignType) :
    List (Fin (n_gs + 1) → SignType) :=
  let m := cols_fg.length / 2
  insertPolyPrefix n_gs deg_p lcSign cols_fg pOdds m m

section InsertPolyProofs

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private def BelowBound (ub : Option R) (x : R) : Prop :=
  match ub with
  | none => True
  | some β => x < β

omit [Field R] [IsStrictOrderedRing R] in
private theorem belowBound_trans_of_lt {ub : Option R} {x y : R}
    (hxy : x < y) (hy : BelowBound ub y) : BelowBound ub x := by
  cases ub with
  | none => trivial
  | some β => exact hxy.trans hy

private structure PartialSignTable (qs : List R[X]) (ub : Option R) (rts : List R)
    (cls : List (Fin qs.length → SignType)) : Prop where
  sorted : rts.Pairwise (· < ·)
  rts_below : ∀ r ∈ rts, BelowBound ub r
  len : cls.length = 2 * rts.length + 1
  contains_roots : ∀ (i : Fin qs.length) (x : R), BelowBound ub x →
    qs[i.val]'i.isLt ≠ 0 → (qs[i.val]'i.isLt).eval x = 0 → x ∈ rts
  odd_sign : ∀ (k : ℕ) (hk : k < rts.length) (i : Fin qs.length),
    (cls[2 * k + 1]'(by omega)) i = SignType.sign ((qs[i.val]'i.isLt).eval (rts[k]'hk))
  even_sign : ∀ (j : ℕ) (hj : j ≤ rts.length) (x : R),
    BelowBound ub x → InOpenCell rts j x →
    ∀ (i : Fin qs.length),
      (cls[2 * j]'(by omega)) i = SignType.sign ((qs[i.val]'i.isLt).eval x)

omit [IsStrictOrderedRing R] in
private theorem PartialSignTable.toSemiSignTable {qs : List R[X]} {rts : List R}
    {cls : List (Fin qs.length → SignType)} (ht : PartialSignTable qs none rts cls) :
    SemiSignTable qs rts cls where
  sorted := ht.sorted
  len := ht.len
  contains_roots := fun i x => ht.contains_roots i x trivial
  odd_sign := ht.odd_sign
  even_sign := fun j hj x => ht.even_sign j hj x trivial

omit [IsStrictOrderedRing R] in
private theorem PartialSignTable.base_noRoot {qs : List R[X]} {ub : Option R}
    {cM : Fin qs.length → SignType}
    (hfree : ∀ (i : Fin qs.length) (x : R), BelowBound ub x →
      qs[i.val]'i.isLt ≠ 0 → (qs[i.val]'i.isLt).eval x ≠ 0)
    (hcM : ∀ (x : R), BelowBound ub x → ∀ (i : Fin qs.length),
      cM i = SignType.sign ((qs[i.val]'i.isLt).eval x)) :
    PartialSignTable qs ub [] [cM] where
  sorted := List.Pairwise.nil
  rts_below := fun _ h => by simp at h
  len := rfl
  contains_roots := fun i x hub hnz hev => (hfree i x hub hnz hev).elim
  odd_sign := fun k hk => by simp at hk
  even_sign := fun j hj x hub _ i => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    exact hcM x hub i

omit [IsStrictOrderedRing R] in
private theorem PartialSignTable.extend_noRoot {qs : List R[X]} {α : R} {ub' : Option R}
    {rts : List R} {cls : List (Fin qs.length → SignType)}
    (ht : PartialSignTable qs (some α) rts cls)
    (hα_ub : BelowBound ub' α)
    {c_α cM : Fin qs.length → SignType}
    (hc_α : ∀ i : Fin qs.length, c_α i = SignType.sign ((qs[i.val]'i.isLt).eval α))
    (hfree : ∀ (i : Fin qs.length) (x : R), α < x → BelowBound ub' x →
      qs[i.val]'i.isLt ≠ 0 → (qs[i.val]'i.isLt).eval x ≠ 0)
    (hcM : ∀ (x : R), α < x → BelowBound ub' x → ∀ (i : Fin qs.length),
      cM i = SignType.sign ((qs[i.val]'i.isLt).eval x)) :
    PartialSignTable qs ub' (rts ++ [α]) (cls ++ [c_α, cM]) where
  sorted := by
    rw [List.pairwise_append]
    exact ⟨ht.sorted, List.pairwise_singleton _ _, fun r hr y hy => by
      simp only [List.mem_singleton] at hy; subst hy
      exact ht.rts_below r hr⟩
  rts_below := by
    intro r hr
    rcases List.mem_append.mp hr with hr_old | hr_new
    · exact belowBound_trans_of_lt (ht.rts_below r hr_old) hα_ub
    · simp only [List.mem_singleton] at hr_new; subst hr_new; exact hα_ub
  len := by simp [ht.len]; omega
  contains_roots := by
    intro i x hub hnz hev
    rcases lt_trichotomy x α with hxα | rfl | hαx
    · exact List.mem_append_left _ (ht.contains_roots i x hxα hnz hev)
    · exact List.mem_append_right _ (by simp)
    · exact (hfree i x hαx hub hnz hev).elim
  odd_sign := by
    intro k hk i
    have hk_le : k ≤ rts.length := by simp at hk; omega
    rcases eq_or_lt_of_le hk_le with rfl | hk_lt
    · have hcls_idx : 2 * rts.length + 1 = cls.length := ht.len.symm
      have h1 : (cls ++ [c_α, cM])[2 * rts.length + 1]'(by simp [ht.len]) = c_α := by
        rw [List.getElem_append_right (by omega)]
        have hsub : 2 * rts.length + 1 - cls.length = 0 := by omega
        simp [hsub]
      have h2 : (rts ++ [α])[rts.length]'(by simp) = α := by simp
      rw [h1, h2, hc_α i]
    · have h1 : (cls ++ [c_α, cM])[2 * k + 1]'(by simp [ht.len]; omega) =
          cls[2 * k + 1]'(by have := ht.len; omega) :=
        List.getElem_append_left (by have := ht.len; omega)
      have h2 : (rts ++ [α])[k]'hk = rts[k]'hk_lt := List.getElem_append_left hk_lt
      rw [h1, h2]
      exact ht.odd_sign k hk_lt i
  even_sign := by
    intro j hj x hub hcell i
    have hj_le : j ≤ rts.length + 1 := by simpa using hj
    rcases eq_or_lt_of_le hj_le with rfl | hj_lt
    · have hα_lt_x : α < x := by
        have hprev : rts.length < (rts ++ [α]).length := by simp
        have hlt := hcell.1 (Nat.succ_pos _) hprev
        simpa using hlt
      have h1 : (cls ++ [c_α, cM])[2 * (rts.length + 1)]'(by simp [ht.len]; omega) = cM := by
        rw [List.getElem_append_right (by have := ht.len; omega)]
        have hsub : 2 * (rts.length + 1) - cls.length = 1 := by have := ht.len; omega
        simp [hsub]
      rw [h1]
      exact hcM x hα_lt_x hub i
    · have hj_le_rts : j ≤ rts.length := by omega
      have hx_lt_α : x < α := by
        have hcur : j < (rts ++ [α]).length := by simp; omega
        have hlt := hcell.2 hcur
        rcases eq_or_lt_of_le hj_le_rts with rfl | hj_lt_rts
        · simpa using hlt
        · have hr_lt_α : rts[j]'hj_lt_rts < α := ht.rts_below _ (List.getElem_mem hj_lt_rts)
          have hget : (rts ++ [α])[j]'hcur = rts[j]'hj_lt_rts := List.getElem_append_left hj_lt_rts
          rw [hget] at hlt
          exact hlt.trans hr_lt_α
      have hcell_old : InOpenCell rts j x := by
        refine ⟨fun hj_pos hprev => ?_, fun hcur => ?_⟩
        · have hprev' : j - 1 < (rts ++ [α]).length := by simp; omega
          have hlt := hcell.1 hj_pos hprev'
          rwa [List.getElem_append_left hprev] at hlt
        · have hcur' : j < (rts ++ [α]).length := by simp; omega
          have hlt := hcell.2 hcur'
          rwa [List.getElem_append_left hcur] at hlt
      have h1 : (cls ++ [c_α, cM])[2 * j]'(by simp [ht.len]; omega) =
          cls[2 * j]'(by have := ht.len; omega) :=
        List.getElem_append_left (by have := ht.len; omega)
      rw [h1]
      exact ht.even_sign j hj_le_rts x hx_lt_α hcell_old i

omit [IsStrictOrderedRing R] in
private theorem PartialSignTable.base_oneRoot {qs : List R[X]} {ub' : Option R} {r : R}
    (hr_ub : BelowBound ub' r)
    {cL c0 cR : Fin qs.length → SignType}
    (hc0 : ∀ i : Fin qs.length, c0 i = SignType.sign ((qs[i.val]'i.isLt).eval r))
    (hfreeL : ∀ (i : Fin qs.length) (x : R), x < r →
      qs[i.val]'i.isLt ≠ 0 → (qs[i.val]'i.isLt).eval x ≠ 0)
    (hcL : ∀ (x : R), x < r → ∀ (i : Fin qs.length),
      cL i = SignType.sign ((qs[i.val]'i.isLt).eval x))
    (hfreeR : ∀ (i : Fin qs.length) (x : R), r < x → BelowBound ub' x →
      qs[i.val]'i.isLt ≠ 0 → (qs[i.val]'i.isLt).eval x ≠ 0)
    (hcR : ∀ (x : R), r < x → BelowBound ub' x → ∀ (i : Fin qs.length),
      cR i = SignType.sign ((qs[i.val]'i.isLt).eval x)) :
    PartialSignTable qs ub' [r] [cL, c0, cR] :=
  (PartialSignTable.base_noRoot hfreeL hcL).extend_noRoot hr_ub hc0 hfreeR hcR

omit [IsStrictOrderedRing R] in
private theorem PartialSignTable.extend_oneRoot {qs : List R[X]} {α r : R} {ub' : Option R}
    {rts : List R} {cls : List (Fin qs.length → SignType)}
    (ht : PartialSignTable qs (some α) rts cls)
    (hαr : α < r) (hr_ub : BelowBound ub' r)
    {c_α cL c0 cR : Fin qs.length → SignType}
    (hc_α : ∀ i : Fin qs.length, c_α i = SignType.sign ((qs[i.val]'i.isLt).eval α))
    (hc0 : ∀ i : Fin qs.length, c0 i = SignType.sign ((qs[i.val]'i.isLt).eval r))
    (hfreeL : ∀ (i : Fin qs.length) (x : R), α < x → x < r →
      qs[i.val]'i.isLt ≠ 0 → (qs[i.val]'i.isLt).eval x ≠ 0)
    (hcL : ∀ (x : R), α < x → x < r → ∀ (i : Fin qs.length),
      cL i = SignType.sign ((qs[i.val]'i.isLt).eval x))
    (hfreeR : ∀ (i : Fin qs.length) (x : R), r < x → BelowBound ub' x →
      qs[i.val]'i.isLt ≠ 0 → (qs[i.val]'i.isLt).eval x ≠ 0)
    (hcR : ∀ (x : R), r < x → BelowBound ub' x → ∀ (i : Fin qs.length),
      cR i = SignType.sign ((qs[i.val]'i.isLt).eval x)) :
    PartialSignTable qs ub' (rts ++ [α, r]) (cls ++ [c_α, cL, c0, cR]) := by
  have h1 := ht.extend_noRoot (ub' := some r) hαr hc_α hfreeL hcL
  have h2 := h1.extend_noRoot hr_ub hc0 hfreeR hcR
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using h2

private theorem sign_eq_of_mul_pos {u v : R} (h : 0 < u * v) :
    SignType.sign u = SignType.sign v := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at h
  have hv0 : v ≠ 0 := by rintro rfl; simp at h
  rcases lt_or_gt_of_ne hu0 with hun | hup <;> rcases lt_or_gt_of_ne hv0 with hvn | hvp
  · rw [sign_neg hun, sign_neg hvn]
  · exfalso; linarith [mul_neg_of_neg_of_pos hun hvp]
  · exfalso; linarith [mul_neg_of_pos_of_neg hup hvn]
  · rw [sign_pos hup, sign_pos hvp]

private theorem exists_right_same_sign [IsRealClosed R] {p : R[X]} {a b : R}
    (hab : a < b) (hpa : p.eval a ≠ 0) :
    ∃ y : R, a < y ∧ y ≤ b ∧ SignType.sign (p.eval y) = SignType.sign (p.eval a) := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hpa
  let S : Finset R := p.roots.toFinset.filter (fun r => a < r)
  by_cases hS : S.Nonempty
  · let r₀ := S.min' hS
    have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hS
    have har₀ : a < r₀ := (Finset.mem_filter.mp hr₀_mem).2
    let y : R := min b ((a + r₀) / 2)
    have hay : a < y := lt_min hab (by linarith)
    have hyb : y ≤ b := min_le_left _ _
    have hyr₀ : y < r₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hfree : ∀ z : R, a ≤ z → z ≤ y → p.eval z ≠ 0 := by
      intro z haz hzy hevz
      have hza : z ≠ a := by rintro rfl; exact hpa hevz
      have haz' : a < z := lt_of_le_of_ne haz hza.symm
      have hzS : z ∈ S := Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr hevz), haz'⟩
      exact not_lt_of_ge (Finset.min'_le S z hzS) (lt_of_le_of_lt hzy hyr₀)
    exact ⟨y, hay, hyb, (sign_eq_of_mul_pos (IsRealClosed.mul_pos_of_rootFree_Icc hay.le hfree)).symm⟩
  · have hfree : ∀ z : R, a ≤ z → z ≤ b → p.eval z ≠ 0 := by
      intro z haz hzb hevz
      have hza : z ≠ a := by rintro rfl; exact hpa hevz
      have haz' : a < z := lt_of_le_of_ne haz hza.symm
      have hzS : z ∈ S := Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr hevz), haz'⟩
      exact hS ⟨z, hzS⟩
    exact ⟨b, hab, le_rfl, (sign_eq_of_mul_pos (IsRealClosed.mul_pos_of_rootFree_Icc hab.le hfree)).symm⟩

private theorem exists_left_same_sign [IsRealClosed R] {p : R[X]} {a b : R}
    (hba : b < a) (hpa : p.eval a ≠ 0) :
    ∃ y : R, b ≤ y ∧ y < a ∧ SignType.sign (p.eval y) = SignType.sign (p.eval a) := by
  have hp0 : p ≠ 0 := by rintro rfl; simp at hpa
  let S : Finset R := p.roots.toFinset.filter (fun r => r < a)
  by_cases hS : S.Nonempty
  · let r₀ := S.max' hS
    have hr₀_mem : r₀ ∈ S := Finset.max'_mem S hS
    have hr₀a : r₀ < a := (Finset.mem_filter.mp hr₀_mem).2
    let y : R := max b ((r₀ + a) / 2)
    have hby : b ≤ y := le_max_left _ _
    have hya : y < a := max_lt hba (by linarith)
    have hr₀y : r₀ < y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hfree : ∀ z : R, y ≤ z → z ≤ a → p.eval z ≠ 0 := by
      intro z hyz hza hevz
      have hza' : z ≠ a := by rintro rfl; exact hpa hevz
      have hlt_a : z < a := lt_of_le_of_ne hza hza'
      have hzS : z ∈ S := Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr hevz), hlt_a⟩
      exact not_lt_of_ge (Finset.le_max' S z hzS) (lt_of_lt_of_le hr₀y hyz)
    exact ⟨y, hby, hya, sign_eq_of_mul_pos (IsRealClosed.mul_pos_of_rootFree_Icc hya.le hfree)⟩
  · have hfree : ∀ z : R, b ≤ z → z ≤ a → p.eval z ≠ 0 := by
      intro z hbz hza hevz
      have hza' : z ≠ a := by rintro rfl; exact hpa hevz
      have hlt_a : z < a := lt_of_le_of_ne hza hza'
      have hzS : z ∈ S := Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((mem_roots hp0).mpr hevz), hlt_a⟩
      exact hS ⟨z, hzS⟩
    exact ⟨b, le_rfl, hba, sign_eq_of_mul_pos (IsRealClosed.mul_pos_of_rootFree_Icc hba.le hfree)⟩

private theorem derivative_ne_zero_of_one_le_natDegree {p : R[X]} (hp : 1 ≤ p.natDegree) :
    derivative p ≠ 0 := by
  have hp0 : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hp; omega
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  intro hd0
  have hc := congrArg (fun q => q.coeff (p.natDegree - 1)) hd0
  simp only [coeff_zero, coeff_derivative] at hc
  have hsub : p.natDegree - 1 + 1 = p.natDegree := by omega
  rw [hsub] at hc
  have hcast : ((p.natDegree - 1 : ℕ) : R) + 1 ≠ 0 := by
    have hpos : (0 : R) < ((p.natDegree - 1 : ℕ) : R) + 1 := by positivity
    exact hpos.ne'
  exact mul_ne_zero hlc hcast hc

private theorem sign_ne_zero_cases (s : SignType) (hs : s ≠ 0) : s = 1 ∨ s = -1 := by
  cases s with
  | zero => exact (hs rfl).elim
  | pos => exact Or.inl rfl
  | neg => exact Or.inr rfl

/-- Open-cell behavior of `p` (`1 ≤ p.natDegree`) on `InOpenCell roots j` when `derivative p` has
constant nonzero sign `derivSign` on `InOpenCell roots j`. -/
private theorem openCell_poly_dichotomy [IsRealClosed R]
    {p : R[X]} (hp : 1 ≤ p.natDegree)
    {roots : List R} (hsort : roots.Pairwise (· < ·))
    {j : ℕ} (hj : j ≤ roots.length)
    {derivSign : SignType} (hds_nz : derivSign ≠ 0)
    (hds : ∀ z : R, InOpenCell roots j z → SignType.sign ((derivative p).eval z) = derivSign) :
    let lcSign := SignType.sign p.leadingCoeff
    let sL : SignType :=
      if h0 : j = 0 then (if p.natDegree % 2 == 0 then 1 else -1) * lcSign
      else
        let pa := SignType.sign (p.eval (roots[j - 1]'(by omega)))
        if pa != 0 then pa else derivSign
    let sR : SignType :=
      if hm : j = roots.length then lcSign
      else
        let pb := SignType.sign (p.eval (roots[j]'(by omega)))
        if pb != 0 then pb else -derivSign
    if sL == sR then
      (∀ x : R, InOpenCell roots j x → p.eval x ≠ 0 ∧ SignType.sign (p.eval x) = sL)
    else
      (∃ r : R, InOpenCell roots j r ∧ p.eval r = 0 ∧
        (∀ x : R, InOpenCell roots j x → x < r → p.eval x ≠ 0 ∧ SignType.sign (p.eval x) = sL) ∧
        (∀ x : R, InOpenCell roots j x → r < x → p.eval x ≠ 0 ∧ SignType.sign (p.eval x) = sR)) := by
  have hp0 : p ≠ 0 := by intro h; rw [h, natDegree_zero] at hp; omega
  have hlc_nz : SignType.sign p.leadingCoeff ≠ 0 :=
    sign_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp0)
  intro lcSign sL sR
  have hsL_nz : sL ≠ 0 := by
    dsimp only [sL]
    by_cases h0 : j = 0
    · rw [dite_eq_left h0]
      rcases sign_ne_zero_cases lcSign hlc_nz with h1 | h1 <;>
        by_cases hev : (p.natDegree % 2 == 0) = true
      · rw [ite_eq_left hev, h1]; decide
      · rw [ite_eq_right hev, h1]; decide
      · rw [ite_eq_left hev, h1]; decide
      · rw [ite_eq_right hev, h1]; decide
    · rw [dite_eq_right h0]
      by_cases hne : (SignType.sign (p.eval (roots[j - 1]'(by omega))) != 0) = true
      · rw [ite_eq_left hne]; exact of_decide_eq_true (by simpa using hne)
      · rw [ite_eq_right hne]; exact hds_nz
  have hsR_nz : sR ≠ 0 := by
    dsimp only [sR]
    by_cases hm : j = roots.length
    · rw [dite_eq_left hm]; exact hlc_nz
    · rw [dite_eq_right hm]
      by_cases hne : (SignType.sign (p.eval (roots[j]'(by omega))) != 0) = true
      · rw [ite_eq_left hne]; exact of_decide_eq_true (by simpa using hne)
      · rw [ite_eq_right hne]
        rcases sign_ne_zero_cases derivSign hds_nz with h1 | h1 <;> rw [h1] <;> decide
  have hleft_wit : ∀ x : R, InOpenCell roots j x →
      ∃ x_L : R, InOpenCell roots j x_L ∧ x_L ≤ x ∧ SignType.sign (p.eval x_L) = sL := by
    intro x hx
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨B, hB_pos, _, hnegB⟩ := exists_asymptotic_sign_bound hp
      let x_L := min x (-B)
      have hxL_le : x_L ≤ x := min_le_left _ _
      have hxL_cell : InOpenCell roots 0 x_L :=
        ⟨fun h => (Nat.lt_irrefl 0 h).elim, fun hlt => lt_of_le_of_lt hxL_le (hx.2 hlt)⟩
      refine ⟨x_L, hxL_cell, hxL_le, ?_⟩
      rw [hnegB x_L (min_le_right _ _)]
      dsimp only [sL, lcSign]
      simp only [↓reduceDIte]
      congr 1
      rcases Nat.even_or_odd p.natDegree with hev | hodd
      · have hmod : (p.natDegree % 2 == 0) = true := by
          rcases hev with ⟨k, hk⟩; simp [hk]; omega
        rw [ite_eq_left hev, hmod]
        rfl
      · have hmod : (p.natDegree % 2 == 0) = false := by
          rcases hodd with ⟨k, hk⟩; simp [hk]
        rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hmod]
        rfl
    · have hprev : j - 1 < roots.length := by omega
      let a := roots[j - 1]'hprev
      have hax : a < x := hx.1 (by omega) hprev
      by_cases hpa : p.eval a ≠ 0
      · obtain ⟨y, hay, hyx, hsy⟩ := exists_right_same_sign hax hpa
        have hy_cell : InOpenCell roots j y :=
          ⟨fun _ _ => hay, fun hlt => lt_of_le_of_lt hyx (hx.2 hlt)⟩
        refine ⟨y, hy_cell, hyx, ?_⟩
        dsimp only [sL]
        rw [dite_eq_right hj0]
        have hpa_sign : (SignType.sign (p.eval a) != 0) = true := by
          simp [sign_ne_zero.mpr hpa]
        change _ = (if (SignType.sign (p.eval a) != 0) = true then SignType.sign (p.eval a) else derivSign)
        rw [ite_eq_left hpa_sign, hsy]
      · push Not at hpa
        refine ⟨x, hx, le_rfl, ?_⟩
        dsimp only [sL]
        rw [dite_eq_right hj0]
        have hpa_sign : (SignType.sign (p.eval a) != 0) = false := by simp [hpa]
        change _ = (if (SignType.sign (p.eval a) != 0) = true then SignType.sign (p.eval a) else derivSign)
        simp only [hpa_sign, Bool.false_eq_true, ↓reduceIte]
        rcases sign_ne_zero_cases derivSign hds_nz with hds1 | hds_neg1
        · have hpos_d : ∀ z : R, a < z → z < x → 0 < (derivative p).eval z := by
            intro z haz hzx
            have hz_cell : InOpenCell roots j z :=
              ⟨fun _ _ => haz, fun hlt => hzx.trans (hx.2 hlt)⟩
            exact sign_eq_one_iff.mp (by rw [hds z hz_cell, hds1])
          have hlt_px := IsRealClosed.strictMonoOn_Icc_of_derivative_pos hpos_d le_rfl le_rfl hax
          rw [hpa] at hlt_px
          rw [sign_pos hlt_px, hds1]
        · have hneg_d : ∀ z : R, a < z → z < x → (derivative p).eval z < 0 := by
            intro z haz hzx
            have hz_cell : InOpenCell roots j z :=
              ⟨fun _ _ => haz, fun hlt => hzx.trans (hx.2 hlt)⟩
            exact sign_eq_neg_one_iff.mp (by rw [hds z hz_cell, hds_neg1])
          have hgt_px := IsRealClosed.strictAntiOn_Icc_of_derivative_neg hneg_d le_rfl le_rfl hax
          rw [hpa] at hgt_px
          rw [sign_neg hgt_px, hds_neg1]
  have hright_wit : ∀ x : R, InOpenCell roots j x →
      ∃ x_R : R, InOpenCell roots j x_R ∧ x ≤ x_R ∧ SignType.sign (p.eval x_R) = sR := by
    intro x hx
    by_cases hjm : j = roots.length
    · subst hjm
      obtain ⟨B, hB_pos, hposB, _⟩ := exists_asymptotic_sign_bound hp
      let x_R := max x B
      have hx_le : x ≤ x_R := le_max_left _ _
      have hxR_cell : InOpenCell roots roots.length x_R :=
        ⟨fun hj_pos hprev => lt_of_lt_of_le (hx.1 hj_pos hprev) hx_le, fun hlt => by omega⟩
      refine ⟨x_R, hxR_cell, hx_le, ?_⟩
      rw [hposB x_R (le_max_right _ _)]
      dsimp only [sR, lcSign]
      simp
    · have hcur : j < roots.length := by omega
      let b := roots[j]'hcur
      have hxb : x < b := hx.2 hcur
      by_cases hpb : p.eval b ≠ 0
      · obtain ⟨y, hxy, hyb, hsy⟩ := exists_left_same_sign hxb hpb
        have hy_cell : InOpenCell roots j y :=
          ⟨fun hj_pos hprev => lt_of_lt_of_le (hx.1 hj_pos hprev) hxy, fun _ => hyb⟩
        refine ⟨y, hy_cell, hxy, ?_⟩
        dsimp only [sR]
        rw [dite_eq_right hjm]
        have hpb_sign : (SignType.sign (p.eval b) != 0) = true := by
          simp [sign_ne_zero.mpr hpb]
        change _ = (if (SignType.sign (p.eval b) != 0) = true then SignType.sign (p.eval b) else -derivSign)
        rw [ite_eq_left hpb_sign, hsy]
      · push Not at hpb
        refine ⟨x, hx, le_rfl, ?_⟩
        dsimp only [sR]
        rw [dite_eq_right hjm]
        have hpb_sign : (SignType.sign (p.eval b) != 0) = false := by simp [hpb]
        change _ = (if (SignType.sign (p.eval b) != 0) = true then SignType.sign (p.eval b) else -derivSign)
        simp only [hpb_sign, Bool.false_eq_true, ↓reduceIte]
        rcases sign_ne_zero_cases derivSign hds_nz with hds1 | hds_neg1
        · have hpos_d : ∀ z : R, x < z → z < b → 0 < (derivative p).eval z := by
            intro z hxz hzb
            have hz_cell : InOpenCell roots j z :=
              ⟨fun hj_pos hprev => (hx.1 hj_pos hprev).trans hxz, fun _ => hzb⟩
            exact sign_eq_one_iff.mp (by rw [hds z hz_cell, hds1])
          have hlt_px := IsRealClosed.strictMonoOn_Icc_of_derivative_pos hpos_d le_rfl le_rfl hxb
          rw [hpb] at hlt_px
          rw [sign_neg hlt_px, hds1]
        · have hneg_d : ∀ z : R, x < z → z < b → (derivative p).eval z < 0 := by
            intro z hxz hzb
            have hz_cell : InOpenCell roots j z :=
              ⟨fun hj_pos hprev => (hx.1 hj_pos hprev).trans hxz, fun _ => hzb⟩
            exact sign_eq_neg_one_iff.mp (by rw [hds z hz_cell, hds_neg1])
          have hgt_px := IsRealClosed.strictAntiOn_Icc_of_derivative_neg hneg_d le_rfl le_rfl hxb
          rw [hpb] at hgt_px
          rw [sign_pos hgt_px, hds_neg1]
          rfl
  have hmono : ∀ {u v : R}, InOpenCell roots j u → InOpenCell roots j v → u < v →
      (derivSign = 1 → p.eval u < p.eval v) ∧ (derivSign = -1 → p.eval v < p.eval u) := by
    intro u v hu hv huv
    refine ⟨fun h1 => ?_, fun hn1 => ?_⟩
    · refine IsRealClosed.strictMonoOn_Icc_of_derivative_pos (fun z huz hzv => ?_) le_rfl le_rfl huv
      have hz : InOpenCell roots j z :=
        ⟨fun hj_pos hprev => (hu.1 hj_pos hprev).trans huz, fun hlt => hzv.trans (hv.2 hlt)⟩
      exact sign_eq_one_iff.mp (by rw [hds z hz, h1])
    · refine IsRealClosed.strictAntiOn_Icc_of_derivative_neg (fun z huz hzv => ?_) le_rfl le_rfl huv
      have hz : InOpenCell roots j z :=
        ⟨fun hj_pos hprev => (hu.1 hj_pos hprev).trans huz, fun hlt => hzv.trans (hv.2 hlt)⟩
      exact sign_eq_neg_one_iff.mp (by rw [hds z hz, hn1])
  by_cases heq_s : (sL == sR) = true
  · rw [ite_eq_left heq_s]
    have hsLR : sL = sR := of_decide_eq_true (by simpa using heq_s)
    intro x hx
    obtain ⟨x_L, hxL_cell, hxLx, hsxL⟩ := hleft_wit x hx
    obtain ⟨x_R, hxR_cell, hxxR, hsxR⟩ := hright_wit x hx
    rw [← hsLR] at hsxR
    have hle_or : (p.eval x_L ≤ p.eval x ∧ p.eval x ≤ p.eval x_R) ∨
        (p.eval x_R ≤ p.eval x ∧ p.eval x ≤ p.eval x_L) := by
      rcases sign_ne_zero_cases derivSign hds_nz with h1 | hn1
      · refine Or.inl ⟨?_, ?_⟩
        · rcases eq_or_lt_of_le hxLx with rfl | hlt
          · exact le_rfl
          · exact ((hmono hxL_cell hx hlt).1 h1).le
        · rcases eq_or_lt_of_le hxxR with rfl | hlt
          · exact le_rfl
          · exact ((hmono hx hxR_cell hlt).1 h1).le
      · refine Or.inr ⟨?_, ?_⟩
        · rcases eq_or_lt_of_le hxxR with rfl | hlt
          · exact le_rfl
          · exact ((hmono hx hxR_cell hlt).2 hn1).le
        · rcases eq_or_lt_of_le hxLx with rfl | hlt
          · exact le_rfl
          · exact ((hmono hxL_cell hx hlt).2 hn1).le
    rcases sign_ne_zero_cases sL hsL_nz with hs1 | hsn1
    · have h1 : 0 < p.eval x_L := sign_eq_one_iff.mp (hsxL.trans hs1)
      have h2 : 0 < p.eval x_R := sign_eq_one_iff.mp (hsxR.trans hs1)
      have hpx : 0 < p.eval x := by rcases hle_or with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      exact ⟨hpx.ne', (sign_pos hpx).trans hs1.symm⟩
    · have h1 : p.eval x_L < 0 := sign_eq_neg_one_iff.mp (hsxL.trans hsn1)
      have h2 : p.eval x_R < 0 := sign_eq_neg_one_iff.mp (hsxR.trans hsn1)
      have hpx : p.eval x < 0 := by rcases hle_or with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      exact ⟨hpx.ne, (sign_neg hpx).trans hsn1.symm⟩
  · rw [ite_eq_right heq_s]
    have hsLR_ne : sL ≠ sR := by
      intro h; apply heq_s; simp [h]
    obtain ⟨x₀, hx₀⟩ := inOpenCell_nonempty roots hsort hj
    obtain ⟨x_L, hxL_cell, hxLx₀, hsxL⟩ := hleft_wit x₀ hx₀
    obtain ⟨x_R, hxR_cell, hx₀xR, hsxR⟩ := hright_wit x₀ hx₀
    have hxLR_lt : x_L < x_R := by
      rcases eq_or_lt_of_le (hxLx₀.trans hx₀xR) with heq | hlt
      · exfalso; apply hsLR_ne; rw [← hsxL, ← hsxR, heq]
      · exact hlt
    have hprod_neg : p.eval x_L * p.eval x_R < 0 := by
      rcases sign_ne_zero_cases sL hsL_nz with h1 | h1 <;>
        rcases sign_ne_zero_cases sR hsR_nz with h2 | h2
      · exfalso; exact hsLR_ne (h1.trans h2.symm)
      · exact mul_neg_of_pos_of_neg
          (sign_eq_one_iff.mp (hsxL.trans h1)) (sign_eq_neg_one_iff.mp (hsxR.trans h2))
      · exact mul_neg_of_neg_of_pos
          (sign_eq_neg_one_iff.mp (hsxL.trans h1)) (sign_eq_one_iff.mp (hsxR.trans h2))
      · exfalso; exact hsLR_ne (h1.trans h2.symm)
    obtain ⟨r, hxLr, hrxR, hpr0⟩ := IsRealClosed.exists_root_Ioo hxLR_lt hprod_neg
    have hr_cell : InOpenCell roots j r :=
      ⟨fun hj_pos hprev => (hxL_cell.1 hj_pos hprev).trans hxLr,
       fun hlt => hrxR.trans (hxR_cell.2 hlt)⟩
    refine ⟨r, hr_cell, hpr0, ?_, ?_⟩
    · intro x hx hxr
      rcases sign_ne_zero_cases derivSign hds_nz with h1 | hn1
      · have hpx_lt : p.eval x < 0 := by
          have h := (hmono hx hr_cell hxr).1 h1; linarith
        have hxL_lt : p.eval x_L < 0 := by
          have h := (hmono hxL_cell hr_cell hxLr).1 h1; linarith
        have hsL_eq : sL = -1 := hsxL.symm.trans (sign_neg hxL_lt)
        exact ⟨hpx_lt.ne, (sign_neg hpx_lt).trans hsL_eq.symm⟩
      · have hpx_gt : 0 < p.eval x := by
          have h := (hmono hx hr_cell hxr).2 hn1; linarith
        have hxL_gt : 0 < p.eval x_L := by
          have h := (hmono hxL_cell hr_cell hxLr).2 hn1; linarith
        have hsL_eq : sL = 1 := hsxL.symm.trans (sign_pos hxL_gt)
        exact ⟨hpx_gt.ne', (sign_pos hpx_gt).trans hsL_eq.symm⟩
    · intro x hx hrx
      rcases sign_ne_zero_cases derivSign hds_nz with h1 | hn1
      · have hpx_gt : 0 < p.eval x := by
          have h := (hmono hr_cell hx hrx).1 h1; linarith
        have hxR_gt : 0 < p.eval x_R := by
          have h := (hmono hr_cell hxR_cell hrxR).1 h1; linarith
        have hsR_eq : sR = 1 := hsxR.symm.trans (sign_pos hxR_gt)
        exact ⟨hpx_gt.ne', (sign_pos hpx_gt).trans hsR_eq.symm⟩
      · have hpx_lt : p.eval x < 0 := by
          have h := (hmono hr_cell hx hrx).2 hn1; linarith
        have hxR_lt : p.eval x_R < 0 := by
          have h := (hmono hr_cell hxR_cell hrxR).2 hn1; linarith
        have hsR_eq : sR = -1 := hsxR.symm.trans (sign_neg hxR_lt)
        exact ⟨hpx_lt.ne, (sign_neg hpx_lt).trans hsR_eq.symm⟩

/-- **Correctness of Single-Polynomial Sign-Table Insertion (`insertPolyCols_spec`)**:
Given a `SemiSignTable` for `(derivative p) :: gs` (`1 ≤ p.natDegree`) and the signs `pOdds` of
`p` at each grid root in `roots`, `insertPolyCols` produces a `SemiSignTable` for `p :: gs`. -/
theorem insertPolyCols_spec [IsRealClosed R]
    (p : R[X]) (gs : List R[X]) (hp : 1 ≤ p.natDegree)
    {roots : List R} {cols_fg : List (Fin (gs.length + 1) → SignType)}
    (ht : SemiSignTable (derivative p :: gs) roots cols_fg)
    (pOdds : List SignType) (hpOdds_len : pOdds.length = roots.length)
    (hpOdds : ∀ (k : ℕ) (hk : k < roots.length),
      pOdds[k]'(by omega) = SignType.sign (p.eval (roots[k]'hk))) :
    ∃ roots_out : List R,
      SemiSignTable (p :: gs) roots_out
        (insertPolyCols gs.length p.natDegree (SignType.sign p.leadingCoeff) cols_fg pOdds) := by
  let m := roots.length
  have hm_eq : cols_fg.length / 2 = m := by have := ht.len; omega
  have hdp_nz : derivative p ≠ 0 := derivative_ne_zero_of_one_le_natDegree hp
  let defaultCol : Fin (gs.length + 1) → SignType := fun _ => 0
  have hds_cell : ∀ (j : ℕ) (hj : j ≤ m),
      let evenCol := cols_fg.getD (2 * j) defaultCol
      evenCol 0 ≠ 0 ∧
        ∀ z : R, InOpenCell roots j z → SignType.sign ((derivative p).eval z) = evenCol 0 := by
    intro j hj
    have hgetD : cols_fg.getD (2 * j) defaultCol = cols_fg[2 * j]'(by have := ht.len; omega) := by
      simp [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by have := ht.len; omega : 2 * j < cols_fg.length)]
    dsimp only
    rw [hgetD]
    obtain ⟨x₀, hx₀⟩ := inOpenCell_nonempty roots ht.sorted hj
    have hev0 := ht.even_sign j hj x₀ hx₀ 0
    have hdx₀_nz : (derivative p).eval x₀ ≠ 0 := by
      intro h0
      have hmem := ht.contains_roots 0 x₀ hdp_nz h0
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
      by_cases hkj : k < j
      · have hprev : j - 1 < roots.length := by omega
        have hle : roots[k]'hk ≤ roots[j - 1]'hprev := by
          rcases eq_or_lt_of_le (by omega : k ≤ j - 1) with rfl | hlt
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp ht.sorted k (j - 1) hk hprev hlt).le
        exact not_lt_of_ge hle (hx₀.1 (by omega) hprev)
      · have hcur : j < roots.length := by omega
        have hle : roots[j]'hcur ≤ roots[k]'hk := by
          rcases eq_or_lt_of_le (by omega : j ≤ k) with rfl | hlt
          · exact le_rfl
          · exact (List.pairwise_iff_getElem.mp ht.sorted j k hcur hk hlt).le
        exact not_lt_of_ge hle (hx₀.2 hcur)
    refine ⟨?_, fun z hz => (ht.even_sign j hj z hz 0).symm⟩
    rw [hev0]
    exact sign_ne_zero.mpr hdx₀_nz
  have hg_free : ∀ (j : ℕ) (hj : j ≤ m) (i : Fin gs.length) (z : R),
      InOpenCell roots j z → gs[i.val]'i.isLt ≠ 0 → (gs[i.val]'i.isLt).eval z ≠ 0 := by
    intro j hj i z hz hgnz hevz
    have hmem := ht.contains_roots i.succ z hgnz hevz
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
    by_cases hkj : k < j
    · have hprev : j - 1 < roots.length := by omega
      have hle : roots[k]'hk ≤ roots[j - 1]'hprev := by
        rcases eq_or_lt_of_le (by omega : k ≤ j - 1) with rfl | hlt
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp ht.sorted k (j - 1) hk hprev hlt).le
      exact not_lt_of_ge hle (hz.1 (by omega) hprev)
    · have hcur : j < roots.length := by omega
      have hle : roots[j]'hcur ≤ roots[k]'hk := by
        rcases eq_or_lt_of_le (by omega : j ≤ k) with rfl | hlt
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp ht.sorted j k hcur hk hlt).le
      exact not_lt_of_ge hle (hz.2 hcur)
  let ubAt (j : ℕ) : Option R :=
    if h : j < m then some (roots[j]'h) else none
  have hprefix : ∀ (j : ℕ), j ≤ m →
      ∃ rts : List R,
        PartialSignTable (p :: gs) (ubAt j) rts
          (insertPolyPrefix gs.length p.natDegree (SignType.sign p.leadingCoeff)
            cols_fg pOdds m j) := by
    intro j
    induction j with
    | zero =>
      intro hj0
      dsimp only [insertPolyPrefix]
      obtain ⟨hds0_nz, hds0⟩ := hds_cell 0 (Nat.zero_le m)
      have hdich := openCell_poly_dichotomy hp ht.sorted (Nat.zero_le m) hds0_nz hds0
      have hgetD0 : cols_fg.getD 0 defaultCol = cols_fg[0]'(by have := ht.len; omega) := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by have := ht.len; omega : 0 < cols_fg.length)]
      have hub0_iff : ∀ x : R, BelowBound (ubAt 0) x ↔ InOpenCell roots 0 x := by
        intro x
        dsimp only [ubAt, BelowBound, InOpenCell]
        by_cases h0m : 0 < m
        · rw [dite_eq_left h0m]
          exact ⟨fun hx => ⟨fun h => (Nat.lt_irrefl 0 h).elim, fun _ => hx⟩, fun hx => hx.2 h0m⟩
        · rw [dite_eq_right h0m]
          exact ⟨fun _ => ⟨fun h => (Nat.lt_irrefl 0 h).elim, fun hlt => (h0m hlt).elim⟩,
            fun _ => trivial⟩
      have hsR_eq :
          (if 0 = m then SignType.sign p.leadingCoeff
           else
             let pb := pOdds.getD 0 0
             if pb != 0 then pb else -(cols_fg.getD 0 defaultCol 0)) =
          (if hm : 0 = roots.length then SignType.sign p.leadingCoeff
           else
             let pb := SignType.sign (p.eval (roots[0]'(by omega)))
             if pb != 0 then pb else -(cols_fg.getD 0 defaultCol 0)) := by
        by_cases h0m : 0 = m
        · have h0r : 0 = roots.length := h0m
          rw [ite_eq_left h0m, dite_eq_left h0r]
        · have h0r : ¬ (0 = roots.length) := h0m
          have hlt0 : 0 < roots.length := by omega
          have hp0_getD : pOdds.getD 0 0 = SignType.sign (p.eval (roots[0]'hlt0)) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
              hpOdds 0 hlt0]
          rw [ite_eq_right h0m, dite_eq_right h0r, hp0_getD]
      dsimp only at hdich
      simp only [↓reduceDIte] at hdich
      rw [← hsR_eq] at hdich
      let sL0 : SignType := (if p.natDegree % 2 == 0 then 1 else -1) * SignType.sign p.leadingCoeff
      let sR0 : SignType :=
        if 0 = m then SignType.sign p.leadingCoeff
        else
          let pb := pOdds.getD 0 0
          if pb != 0 then pb else -(cols_fg.getD 0 defaultCol 0)
      change (if sL0 == sR0 then _ else _) at hdich
      by_cases heq0 : (sL0 == sR0) = true
      · rw [ite_eq_left heq0] at hdich ⊢
        refine ⟨[], PartialSignTable.base_noRoot ?_ ?_⟩
        · intro idx x hub
          have hx := (hub0_iff x).mp hub
          refine Fin.cases ?_ ?_ idx
          · intro _; exact (hdich x hx).1
          · intro i hgnz; exact hg_free 0 (Nat.zero_le m) i x hx hgnz
        · intro x hub idx
          have hx := (hub0_iff x).mp hub
          refine Fin.cases ?_ ?_ idx
          · simp [(hdich x hx).2]
          · intro i
            rw [setHeadSign_succ]
            change cols_fg.getD 0 defaultCol i.succ = _
            rw [hgetD0]
            exact ht.even_sign 0 (Nat.zero_le m) x hx i.succ
      · rw [ite_eq_right heq0] at hdich ⊢
        obtain ⟨r, hr_cell, hpr0, hleft, hright⟩ := hdich
        have hr_ub : BelowBound (ubAt 0) r := (hub0_iff r).mpr hr_cell
        refine ⟨[r], PartialSignTable.base_oneRoot hr_ub ?_ ?_ ?_ ?_ ?_⟩
        · intro idx
          refine Fin.cases ?_ ?_ idx
          · simp [hpr0]
          · intro i
            rw [setHeadSign_succ]
            change cols_fg.getD 0 defaultCol i.succ = _
            rw [hgetD0]
            exact ht.even_sign 0 (Nat.zero_le m) r hr_cell i.succ
        · intro idx x hxr
          have hx : InOpenCell roots 0 x :=
            ⟨fun h => (Nat.lt_irrefl 0 h).elim, fun hlt => hxr.trans (hr_cell.2 hlt)⟩
          refine Fin.cases ?_ ?_ idx
          · intro _; exact (hleft x hx hxr).1
          · intro i hgnz; exact hg_free 0 (Nat.zero_le m) i x hx hgnz
        · intro x hxr idx
          have hx : InOpenCell roots 0 x :=
            ⟨fun h => (Nat.lt_irrefl 0 h).elim, fun hlt => hxr.trans (hr_cell.2 hlt)⟩
          refine Fin.cases ?_ ?_ idx
          · simp [(hleft x hx hxr).2]
          · intro i
            rw [setHeadSign_succ]
            change cols_fg.getD 0 defaultCol i.succ = _
            rw [hgetD0]
            exact ht.even_sign 0 (Nat.zero_le m) x hx i.succ
        · intro idx x hrx hub
          have hx := (hub0_iff x).mp hub
          refine Fin.cases ?_ ?_ idx
          · intro _; exact (hright x hx hrx).1
          · intro i hgnz; exact hg_free 0 (Nat.zero_le m) i x hx hgnz
        · intro x hrx hub idx
          have hx := (hub0_iff x).mp hub
          refine Fin.cases ?_ ?_ idx
          · simp [defaultCol, (hright x hx hrx).2]
          · intro i
            rw [setHeadSign_succ]
            change cols_fg.getD 0 defaultCol i.succ = _
            rw [hgetD0]
            exact ht.even_sign 0 (Nat.zero_le m) x hx i.succ
    | succ k ih =>
      intro hk1
      have hk_lt : k < m := by omega
      obtain ⟨rts_k, htk⟩ := ih (by omega)
      have hub_k : ubAt k = some (roots[k]'hk_lt) := dite_eq_left hk_lt
      rw [hub_k] at htk
      let α := roots[k]'hk_lt
      have hα_ub : BelowBound (ubAt (k + 1)) α := by
        dsimp only [ubAt, BelowBound]
        by_cases hk1_lt : k + 1 < m
        · rw [dite_eq_left hk1_lt]
          exact List.pairwise_iff_getElem.mp ht.sorted k (k + 1) hk_lt hk1_lt (by omega)
        · rw [dite_eq_right hk1_lt]; trivial
      have hub_k1_iff : ∀ x : R, α < x ∧ BelowBound (ubAt (k + 1)) x ↔
          InOpenCell roots (k + 1) x := by
        intro x
        dsimp only [ubAt, BelowBound, InOpenCell]
        by_cases hk1_lt : k + 1 < m
        · rw [dite_eq_left hk1_lt]
          exact ⟨fun ⟨h1, h2⟩ => ⟨fun _ _ => h1, fun _ => h2⟩,
            fun hx => ⟨hx.1 (Nat.succ_pos k) hk_lt, hx.2 hk1_lt⟩⟩
        · rw [dite_eq_right hk1_lt]
          exact ⟨fun ⟨h1, _⟩ => ⟨fun _ _ => h1, fun hlt => (hk1_lt hlt).elim⟩,
            fun hx => ⟨hx.1 (Nat.succ_pos k) hk_lt, trivial⟩⟩
      dsimp only [insertPolyPrefix]
      obtain ⟨hds_nz, hds⟩ := hds_cell (k + 1) hk1
      have hdich := openCell_poly_dichotomy hp ht.sorted hk1 hds_nz hds
      have hgetD_odd : cols_fg.getD (2 * k + 1) defaultCol =
          cols_fg[2 * k + 1]'(by have := ht.len; omega) := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by have := ht.len; omega : 2 * k + 1 < cols_fg.length)]
      have hgetD_even : cols_fg.getD (2 * (k + 1)) defaultCol =
          cols_fg[2 * (k + 1)]'(by have := ht.len; omega) := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by have := ht.len; omega : 2 * (k + 1) < cols_fg.length)]
      have hpOdd_k : pOdds.getD k 0 = SignType.sign (p.eval α) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
          hpOdds k hk_lt]
      have hc_α : ∀ idx : Fin (gs.length + 1),
          setHeadSign (pOdds.getD k 0) (cols_fg.getD (2 * k + 1) (fun _ => 0)) idx =
            SignType.sign (((p :: gs)[idx.val]'idx.isLt).eval α) := by
        intro idx
        refine Fin.cases ?_ ?_ idx
        · rw [setHeadSign_zero, hpOdd_k]; rfl
        · intro i
          rw [setHeadSign_succ]
          change cols_fg.getD (2 * k + 1) defaultCol i.succ = _
          rw [hgetD_odd]
          exact ht.odd_sign k hk_lt i.succ
      have hsL_eq :
          (let pa := pOdds.getD k 0
           if pa != 0 then pa else (cols_fg.getD (2 * (k + 1)) defaultCol 0)) =
          (if h0 : k + 1 = 0 then
             (if p.natDegree % 2 == 0 then 1 else -1) * SignType.sign p.leadingCoeff
           else
             let pa := SignType.sign (p.eval (roots[k + 1 - 1]'(by omega)))
             if pa != 0 then pa else (cols_fg.getD (2 * (k + 1)) defaultCol 0)) := by
        rw [dite_eq_right (Nat.succ_ne_zero k), hpOdd_k]
        rfl
      have hsR_eq :
          (if k + 1 = m then SignType.sign p.leadingCoeff
           else
             let pb := pOdds.getD (k + 1) 0
             if pb != 0 then pb else -(cols_fg.getD (2 * (k + 1)) defaultCol 0)) =
          (if hm : k + 1 = roots.length then SignType.sign p.leadingCoeff
           else
             let pb := SignType.sign (p.eval (roots[k + 1]'(by omega)))
             if pb != 0 then pb else -(cols_fg.getD (2 * (k + 1)) defaultCol 0)) := by
        by_cases hkm : k + 1 = m
        · have hkr : k + 1 = roots.length := hkm
          rw [ite_eq_left hkm, dite_eq_left hkr]
        · have hkr : ¬ (k + 1 = roots.length) := hkm
          have hk1_lt : k + 1 < roots.length := by omega
          have hpk1_getD : pOdds.getD (k + 1) 0 =
              SignType.sign (p.eval (roots[k + 1]'hk1_lt)) := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
              hpOdds (k + 1) hk1_lt]
          rw [ite_eq_right hkm, dite_eq_right hkr, hpk1_getD]
      dsimp only at hdich
      rw [← hsL_eq, ← hsR_eq] at hdich
      let sLk : SignType :=
        let pa := pOdds.getD k 0
        if pa != 0 then pa else (cols_fg.getD (2 * (k + 1)) defaultCol 0)
      let sRk : SignType :=
        if k + 1 = m then SignType.sign p.leadingCoeff
        else
          let pb := pOdds.getD (k + 1) 0
          if pb != 0 then pb else -(cols_fg.getD (2 * (k + 1)) defaultCol 0)
      change (if sLk == sRk then _ else _) at hdich
      by_cases heqk : (sLk == sRk) = true
      · rw [ite_eq_left heqk] at hdich ⊢
        refine ⟨rts_k ++ [α], htk.extend_noRoot hα_ub hc_α ?_ ?_⟩
        · intro idx x hαx hub
          have hx := (hub_k1_iff x).mp ⟨hαx, hub⟩
          refine Fin.cases ?_ ?_ idx
          · intro _; exact (hdich x hx).1
          · intro i hgnz; exact hg_free (k + 1) hk1 i x hx hgnz
        · intro x hαx hub idx
          have hx := (hub_k1_iff x).mp ⟨hαx, hub⟩
          refine Fin.cases ?_ ?_ idx
          · simp [defaultCol, (hdich x hx).2]
          · intro i
            rw [setHeadSign_succ]
            change cols_fg.getD (2 * (k + 1)) defaultCol i.succ = _
            rw [hgetD_even]
            exact ht.even_sign (k + 1) hk1 x hx i.succ
      · rw [ite_eq_right heqk] at hdich ⊢
        obtain ⟨r, hr_cell, hpr0, hleft, hright⟩ := hdich
        obtain ⟨hαr, hr_ub⟩ := (hub_k1_iff r).mpr hr_cell
        refine ⟨rts_k ++ [α, r], htk.extend_oneRoot hαr hr_ub hc_α ?_ ?_ ?_ ?_ ?_⟩
        · intro idx
          refine Fin.cases ?_ ?_ idx
          · simp [hpr0]
          · intro i
            rw [setHeadSign_succ]
            change cols_fg.getD (2 * (k + 1)) defaultCol i.succ = _
            rw [hgetD_even]
            exact ht.even_sign (k + 1) hk1 r hr_cell i.succ
        · intro idx x hαx hxr
          have hx := (hub_k1_iff x).mp ⟨hαx, belowBound_trans_of_lt hxr hr_ub⟩
          refine Fin.cases ?_ ?_ idx
          · intro _; exact (hleft x hx hxr).1
          · intro i hgnz; exact hg_free (k + 1) hk1 i x hx hgnz
        · intro x hαx hxr idx
          have hx := (hub_k1_iff x).mp ⟨hαx, belowBound_trans_of_lt hxr hr_ub⟩
          refine Fin.cases ?_ ?_ idx
          · simp [defaultCol, (hleft x hx hxr).2]
          · intro i
            rw [setHeadSign_succ]
            change cols_fg.getD (2 * (k + 1)) defaultCol i.succ = _
            rw [hgetD_even]
            exact ht.even_sign (k + 1) hk1 x hx i.succ
        · intro idx x hrx hub
          have hx := (hub_k1_iff x).mp ⟨hαr.trans hrx, hub⟩
          refine Fin.cases ?_ ?_ idx
          · intro _; exact (hright x hx hrx).1
          · intro i hgnz; exact hg_free (k + 1) hk1 i x hx hgnz
        · intro x hrx hub idx
          have hx := (hub_k1_iff x).mp ⟨hαr.trans hrx, hub⟩
          refine Fin.cases ?_ ?_ idx
          · simp [defaultCol, (hright x hx hrx).2]
          · intro i
            rw [setHeadSign_succ]
            change cols_fg.getD (2 * (k + 1)) defaultCol i.succ = _
            rw [hgetD_even]
            exact ht.even_sign (k + 1) hk1 x hx i.succ
  obtain ⟨rts_m, htm⟩ := hprefix m le_rfl
  have hub_m : ubAt m = none := dite_eq_right (Nat.lt_irrefl m)
  rw [hub_m] at htm
  refine ⟨rts_m, ?_⟩
  unfold insertPolyCols
  rw [hm_eq]
  exact htm.toSemiSignTable

end InsertPolyProofs

end InsertPoly

/-! ## Section 3: Uniform Parametric Sign-Table Compiler (`compilePolyList`) -/

section ParametricCompiler

universe u v

/-- Natural-number power on `SignType`, avoiding external monoid-power lemma dependencies. -/
def powSign (s : SignType) : ℕ → SignType
  | 0 => 1
  | e + 1 => s * powSign s e

theorem sign_pow_eq_powSign {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (c : R) (e : ℕ) : SignType.sign (c ^ e) = powSign (SignType.sign c) e := by
  induction e with
  | zero => simp [powSign]
  | succ k ih => rw [pow_succ', sign_mul, ih]; rfl

theorem powSign_mul_self_of_ne_zero {s : SignType} (hs : s ≠ 0) (e : ℕ) :
    powSign s e * powSign s e = 1 := by
  have hss : s * s = 1 := by
    cases s with
    | zero => exact (hs rfl).elim
    | pos => rfl
    | neg => rfl
  induction e with
  | zero => rfl
  | succ k ih =>
    dsimp only [powSign]
    calc (s * powSign s k) * (s * powSign s k)
        = (s * s) * (powSign s k * powSign s k) := by ac_rfl
      _ = 1 * 1 := by rw [hss, ih]
      _ = 1 := rfl

/-- A parametric polynomial item carrying a syntactic degree upper bound `deg` and a flag `checked`
recording whether `poly.coeff deg` has already been verified nonzero in the current branch. -/
structure PolyItem (A : Type v) [CommRing A] where
  poly : A[X]
  deg : ℕ
  checked : Bool

/-- A compiled parametric sign-table decision DAG over coefficient ring `A` for `m` polynomials. -/
structure SignTableCompiler (A : Type v) (m : ℕ) where
  params : List A
  recon : (Fin params.length → SignType) → List (Fin m → SignType)

/-- Evaluate the parameter sign assignment of `cs : List A` under `φ : A →+* R`. -/
def evalParamSigns {A : Type v} {R : Type u} [CommRing A] [Field R] [LinearOrder R]
    (φ : A →+* R) (cs : List A) : Fin cs.length → SignType :=
  fun i => SignType.sign (φ (cs[i.val]'i.isLt))

/-- Reindex the output polynomial slots of a `SignTableCompiler` along `f : Fin m₂ → Fin m₁`. -/
def SignTableCompiler.reindexMap {A : Type v} {m₁ m₂ : ℕ}
    (f : Fin m₂ → Fin m₁) (C : SignTableCompiler A m₁) : SignTableCompiler A m₂ where
  params := C.params
  recon σ := (C.recon σ).map fun col i => col (f i)

theorem SignTableCompiler.reindexMap_spec {A : Type v} {R : Type u}
    [CommRing A] [Field R] [LinearOrder R]
    {qs₁ qs₂ : List R[X]} {roots : List R}
    (φ : A →+* R) (C : SignTableCompiler A qs₁.length)
    (ht : SemiSignTable qs₁ roots (C.recon (evalParamSigns φ C.params)))
    (f : Fin qs₂.length → Fin qs₁.length)
    (hf : ∀ i : Fin qs₂.length, qs₂[i.val]'i.isLt = qs₁[(f i).val]'(f i).isLt) :
    let C' := C.reindexMap f
    SemiSignTable qs₂ roots (C'.recon (evalParamSigns φ C'.params)) :=
  ht.reindex f hf

/-- Branch on whether `φ c₀ = 0` (`sign = 0`) or `φ c₀ ≠ 0` (`sign ≠ 0`). -/
def SignTableCompiler.branchOnCoeff {A : Type v} {m : ℕ}
    (c₀ : A) (zeroBranch nzBranch : SignTableCompiler A m) : SignTableCompiler A m where
  params := c₀ :: (zeroBranch.params ++ nzBranch.params)
  recon σ :=
    if σ ⟨0, Nat.succ_pos _⟩ == 0 then
      zeroBranch.recon fun i => σ ⟨i.val + 1, by simp; omega⟩
    else
      nzBranch.recon fun i => σ ⟨i.val + 1 + zeroBranch.params.length, by simp; omega⟩

theorem SignTableCompiler.branchOnCoeff_zero {A : Type v} {R : Type u}
    [CommRing A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {m : ℕ} (φ : A →+* R) (c₀ : A) (h0 : φ c₀ = 0)
    (zB nzB : SignTableCompiler A m) :
    let B := SignTableCompiler.branchOnCoeff c₀ zB nzB
    B.recon (evalParamSigns φ B.params) = zB.recon (evalParamSigns φ zB.params) := by
  dsimp only [SignTableCompiler.branchOnCoeff]
  have hs0 : (evalParamSigns φ (c₀ :: (zB.params ++ nzB.params)) ⟨0, Nat.succ_pos _⟩ == 0) =
      true := by
    simp [evalParamSigns, h0]
  rw [ite_eq_left hs0]
  congr 1
  funext i
  dsimp only [evalParamSigns]
  have hget : (c₀ :: (zB.params ++ nzB.params))[i.val + 1]'(by simp; omega) =
      zB.params[i.val]'i.isLt := by
    change (zB.params ++ nzB.params)[i.val]'(by simp; omega) = _
    exact List.getElem_append_left i.isLt
  rw [hget]

theorem SignTableCompiler.branchOnCoeff_ne_zero {A : Type v} {R : Type u}
    [CommRing A] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {m : ℕ} (φ : A →+* R) (c₀ : A) (hnz : φ c₀ ≠ 0)
    (zB nzB : SignTableCompiler A m) :
    let B := SignTableCompiler.branchOnCoeff c₀ zB nzB
    B.recon (evalParamSigns φ B.params) = nzB.recon (evalParamSigns φ nzB.params) := by
  dsimp only [SignTableCompiler.branchOnCoeff]
  have hsnz : ¬ ((evalParamSigns φ (c₀ :: (zB.params ++ nzB.params)) ⟨0, Nat.succ_pos _⟩ == 0) =
      true) := by
    simp [evalParamSigns, sign_ne_zero.mpr hnz]
  rw [ite_eq_right hsnz]
  congr 1
  funext i
  dsimp only [evalParamSigns]
  have hget :
      (c₀ :: (zB.params ++ nzB.params))[i.val + 1 + zB.params.length]'(by simp; omega) =
        nzB.params[i.val]'i.isLt := by
    have hidx : (c₀ :: (zB.params ++ nzB.params))[i.val + 1 + zB.params.length]'(by simp; omega) =
        (c₀ :: (zB.params ++ nzB.params))[(i.val + zB.params.length) + 1]'(by simp; omega) := by
      congr 1; omega
    rw [hidx]
    change (zB.params ++ nzB.params)[i.val + zB.params.length]'(by simp; omega) = _
    rw [List.getElem_append_right (by omega)]
    congr 1; omega
  rw [hget]

/-- Prepend local parameter polynomials `localParams` ahead of a sub-compiler `sub`. -/
def SignTableCompiler.withLocalParams {A : Type v} {m_sub m_out : ℕ}
    (localParams : List A) (sub : SignTableCompiler A m_sub)
    (combine : (Fin localParams.length → SignType) →
      List (Fin m_sub → SignType) → List (Fin m_out → SignType)) :
    SignTableCompiler A m_out where
  params := localParams ++ sub.params
  recon σ :=
    combine
      (fun i => σ (Fin.cast List.length_append.symm (Fin.castAdd sub.params.length i)))
      (sub.recon fun j => σ (Fin.cast List.length_append.symm (Fin.natAdd localParams.length j)))

theorem SignTableCompiler.withLocalParams_eval {A : Type v} {R : Type u}
    [CommRing A] [Field R] [LinearOrder R]
    {m_sub m_out : ℕ} (φ : A →+* R)
    (localParams : List A) (sub : SignTableCompiler A m_sub)
    (combine : (Fin localParams.length → SignType) →
      List (Fin m_sub → SignType) → List (Fin m_out → SignType)) :
    let W := SignTableCompiler.withLocalParams localParams sub combine
    W.recon (evalParamSigns φ W.params) =
      combine (evalParamSigns φ localParams) (sub.recon (evalParamSigns φ sub.params)) := by
  dsimp only [SignTableCompiler.withLocalParams, evalParamSigns]
  congr 1
  · funext i
    congr 2
    exact List.getElem_append_left i.isLt
  · congr 1
    funext j
    congr 2
    change (localParams ++ sub.params)[localParams.length + j.val] = sub.params[j.val]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega

/-- Measure 1 at level `D + 1`: count of items with syntactic degree `D + 1`. -/
def topCount {A : Type v} [CommRing A] (D : ℕ) (items : List (PolyItem A)) : ℕ :=
  (items.filter fun it => it.deg == D + 1).length

/-- Measure 2 at level `D + 1`: sum of syntactic degrees of items with `deg ≤ D`. -/
def subDegSum {A : Type v} [CommRing A] (D : ℕ) (items : List (PolyItem A)) : ℕ :=
  ((items.filter fun it => decide (it.deg ≤ D)).map PolyItem.deg).sum

/-- Measure 3 at level `D + 1`: count of items with `1 ≤ deg` and `checked = false`. -/
def uncheckedCount {A : Type v} [CommRing A] (items : List (PolyItem A)) : ℕ :=
  (items.filter fun it => decide (1 ≤ it.deg) && !it.checked).length

/-- Split `items` at the first item satisfying `1 ≤ it.deg ∧ it.checked = false`. -/
def splitFirstUnchecked {A : Type v} [CommRing A] :
    List (PolyItem A) → Option (List (PolyItem A) × PolyItem A × List (PolyItem A))
  | [] => none
  | it :: rest =>
      if 1 ≤ it.deg ∧ it.checked = false then some ([], it, rest)
      else (splitFirstUnchecked rest).map fun x => (it :: x.1, x.2.1, x.2.2)

theorem splitFirstUnchecked_some {A : Type v} [CommRing A] {items pre post : List (PolyItem A)}
    {it : PolyItem A} (h : splitFirstUnchecked items = some (pre, it, post)) :
    items = pre ++ it :: post ∧ 1 ≤ it.deg ∧ it.checked = false := by
  induction items generalizing pre with
  | nil => simp [splitFirstUnchecked] at h
  | cons hd tl ih =>
    dsimp only [splitFirstUnchecked] at h
    by_cases hcond : 1 ≤ hd.deg ∧ hd.checked = false
    · rw [ite_eq_left hcond] at h
      injection h with htuple
      rcases Prod.mk.inj htuple with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, hcond.1, hcond.2⟩
    · rw [ite_eq_right hcond] at h
      rcases htl : splitFirstUnchecked tl with _ | ⟨pre', it', post'⟩
      · simp [htl] at h
      · simp only [htl, Option.map_some, Option.some.injEq] at h
        rcases Prod.mk.inj h with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        obtain ⟨heq, h1, h2'⟩ := ih htl
        exact ⟨by simp [heq], h1, h2'⟩

theorem splitFirstUnchecked_none {A : Type v} [CommRing A] {items : List (PolyItem A)}
    (h : splitFirstUnchecked items = none) :
    ∀ it ∈ items, 1 ≤ it.deg → it.checked = true := by
  induction items with
  | nil => intro _ hm; simp at hm
  | cons hd tl ih =>
    dsimp only [splitFirstUnchecked] at h
    by_cases hcond : 1 ≤ hd.deg ∧ hd.checked = false
    · rw [ite_eq_left hcond] at h; simp at h
    · rw [ite_eq_right hcond, Option.map_eq_none_iff] at h
      intro it hit hdeg
      rcases List.mem_cons.mp hit with rfl | hmem
      · by_cases hchk : it.checked = false
        · exact (hcond ⟨hdeg, hchk⟩).elim
        · simpa using hchk
      · exact ih h it hmem hdeg

theorem uncheckedCount_zero_imp_none {A : Type v} [CommRing A] {items : List (PolyItem A)}
    (h : uncheckedCount items = 0) : splitFirstUnchecked items = none := by
  rcases hs : splitFirstUnchecked items with _ | ⟨pre, it, post⟩
  · rfl
  · obtain ⟨rfl, h1, h2⟩ := splitFirstUnchecked_some hs
    unfold uncheckedCount at h
    rw [List.filter_append, List.filter_cons] at h
    have hpred : (decide (1 ≤ it.deg) && !it.checked) = true := by simp [h1, h2]
    simp [hpred] at h

/-- Split `items` at the first item satisfying `it.deg = D + 1`. -/
def splitFirstTop {A : Type v} [CommRing A] (D : ℕ) :
    List (PolyItem A) → Option (List (PolyItem A) × PolyItem A × List (PolyItem A))
  | [] => none
  | it :: rest =>
      if it.deg = D + 1 then some ([], it, rest)
      else (splitFirstTop D rest).map fun x => (it :: x.1, x.2.1, x.2.2)

theorem splitFirstTop_some {A : Type v} [CommRing A] {D : ℕ} {items pre post : List (PolyItem A)}
    {it : PolyItem A} (h : splitFirstTop D items = some (pre, it, post)) :
    items = pre ++ it :: post ∧ it.deg = D + 1 := by
  induction items generalizing pre with
  | nil => simp [splitFirstTop] at h
  | cons hd tl ih =>
    dsimp only [splitFirstTop] at h
    by_cases hcond : hd.deg = D + 1
    · rw [ite_eq_left hcond] at h
      injection h with htuple
      rcases Prod.mk.inj htuple with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨rfl, hcond⟩
    · rw [ite_eq_right hcond] at h
      rcases htl : splitFirstTop D tl with _ | ⟨pre', it', post'⟩
      · simp [htl] at h
      · simp only [htl, Option.map_some, Option.some.injEq] at h
        rcases Prod.mk.inj h with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        obtain ⟨heq, h1⟩ := ih htl
        exact ⟨by simp [heq], h1⟩

theorem splitFirstTop_none {A : Type v} [CommRing A] {D : ℕ} {items : List (PolyItem A)}
    (h : splitFirstTop D items = none) :
    ∀ it ∈ items, it.deg ≠ D + 1 := by
  induction items with
  | nil => intro _ hm; simp at hm
  | cons hd tl ih =>
    dsimp only [splitFirstTop] at h
    by_cases hcond : hd.deg = D + 1
    · rw [ite_eq_left hcond] at h; simp at h
    · rw [ite_eq_right hcond, Option.map_eq_none_iff] at h
      intro it hit
      rcases List.mem_cons.mp hit with rfl | hmem
      · exact hcond
      · exact ih h it hmem

/-- Base compiler for `D = 0` (all polynomials have `natDegree = 0`). -/
def compileDegZero {A : Type v} [CommRing A] (items : List (PolyItem A)) :
    SignTableCompiler A items.length where
  params := items.map fun it => it.poly.coeff 0
  recon σ := [fun i => σ (Fin.cast (by simp) i)]

/-- Reindexing map placing head index `0` of `p :: (pre ++ post)` back at slot `pre.length` of
`pre ++ p :: post`. -/
def unconsInsertIndex (preLen postLen : ℕ) (i : Fin (preLen + (1 + postLen))) :
    Fin ((preLen + postLen) + 1) :=
  if h : i.val < preLen then ⟨i.val + 1, by omega⟩
  else if i.val = preLen then ⟨0, Nat.succ_pos _⟩
  else ⟨i.val, by have := i.isLt; omega⟩

theorem getElem_unconsInsertIndex {T : Type*} (pre post : List T) (x : T)
    (i : Fin (pre.length + (1 + post.length))) :
    (pre ++ x :: post)[i.val]'(by simp; have := i.isLt; omega) =
      (x :: (pre ++ post))[(unconsInsertIndex pre.length post.length i).val]'(by
        have hlt := (unconsInsertIndex pre.length post.length i).isLt
        simp; omega) := by
  have hval : (unconsInsertIndex pre.length post.length i).val =
      if i.val < pre.length then i.val + 1 else if i.val = pre.length then 0 else i.val := by
    unfold unconsInsertIndex
    by_cases h1 : i.val < pre.length
    · rw [dite_eq_left h1, ite_eq_left h1]
    · rw [dite_eq_right h1, ite_eq_right h1]
      by_cases h2 : i.val = pre.length <;> simp [h2]
  by_cases hlt : i.val < pre.length
  · have hrhs :
        (x :: (pre ++ post))[(unconsInsertIndex pre.length post.length i).val]'(by
          have := (unconsInsertIndex pre.length post.length i).isLt; simp; omega) =
        (x :: (pre ++ post))[i.val + 1]'(by simp; omega) := by
      congr 1; rw [hval, ite_eq_left hlt]
    rw [hrhs, List.getElem_append_left hlt]
    change _ = (pre ++ post)[i.val]'(by simp; omega)
    exact (List.getElem_append_left hlt).symm
  · by_cases heq : i.val = pre.length
    · have hrhs :
          (x :: (pre ++ post))[(unconsInsertIndex pre.length post.length i).val]'(by
            have := (unconsInsertIndex pre.length post.length i).isLt; simp; omega) =
          (x :: (pre ++ post))[0]'(by simp) := by
        congr 1; rw [hval, ite_eq_right hlt, ite_eq_left heq]
      rw [hrhs, List.getElem_append_right (by omega)]
      have hsub : i.val - pre.length = 0 := by omega
      simp [hsub]
    · have hrhs :
          (x :: (pre ++ post))[(unconsInsertIndex pre.length post.length i).val]'(by
            have := (unconsInsertIndex pre.length post.length i).isLt; simp; omega) =
          (x :: (pre ++ post))[i.val]'(by simp; have := i.isLt; omega) := by
        congr 1; rw [hval, ite_eq_right hlt, ite_eq_right heq]
      rw [hrhs]
      have hgt : pre.length < i.val := by omega
      have h1 : (pre ++ x :: post)[i.val]'(by simp; have := i.isLt; omega) =
          post[i.val - pre.length - 1]'(by have := i.isLt; omega) := by
        rw [List.getElem_append_right (by omega)]
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : i.val - pre.length ≠ 0) with ⟨k, hk⟩
        simp [hk]
      have h2 : (x :: (pre ++ post))[i.val]'(by simp; have := i.isLt; omega) =
          post[i.val - pre.length - 1]'(by have := i.isLt; omega) := by
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : i.val ≠ 0) with ⟨m, hm⟩
        have hcons : (x :: (pre ++ post))[i.val]'(by simp; have := i.isLt; omega) =
            (pre ++ post)[m]'(by simp; have := i.isLt; omega) := by
          simp [hm]
        rw [hcons, List.getElem_append_right (by omega)]
        congr 1; omega
      rw [h1, h2]

/-- Certified split of `items` at its first unchecked item (`1 ≤ deg ∧ checked = false`). -/
def splitFirstUncheckedCert {A : Type v} [CommRing A] (items : List (PolyItem A)) :
    Option { r : List (PolyItem A) × PolyItem A × List (PolyItem A) //
      items = r.1 ++ r.2.1 :: r.2.2 ∧ 1 ≤ r.2.1.deg ∧ r.2.1.checked = false } :=
  match h : splitFirstUnchecked items with
  | none => none
  | some r => some ⟨r, splitFirstUnchecked_some h⟩

/-- Certified split of `items` at its first top-degree item (`deg = D + 1`). -/
def splitFirstTopCert {A : Type v} [CommRing A] (D : ℕ) (items : List (PolyItem A)) :
    Option { r : List (PolyItem A) × PolyItem A × List (PolyItem A) //
      items = r.1 ++ r.2.1 :: r.2.2 ∧ r.2.1.deg = D + 1 } :=
  match h : splitFirstTop D items with
  | none => none
  | some r => some ⟨r, splitFirstTop_some h⟩

/-- Core Cohen–Hörmander reduction step at level `D + 1` once all items with `1 ≤ deg` are checked. -/
noncomputable def compileAllChecked {A : Type v} [CommRing A] (D : ℕ)
    (recDeg : ∀ items : List (PolyItem A), SignTableCompiler A items.length)
    (recTop : ∀ items : List (PolyItem A), SignTableCompiler A items.length)
    (items : List (PolyItem A)) : SignTableCompiler A items.length :=
  match splitFirstTopCert D items with
  | none => recDeg items
  | some ⟨(pre, it_p, post), heq_items, _⟩ =>
      let gs_items : List (PolyItem A) := pre ++ post
      let fg_items : List (PolyItem A) := ⟨derivative it_p.poly, D, false⟩ :: gs_items
      let remInfo (q_it : PolyItem A) : A[X] × ℕ :=
        if q_it.deg = 0 then (0, 0) else pseudoRemAt (D + 1) q_it.deg it_p.poly q_it.poly
      let aux_items : List (PolyItem A) :=
        fg_items.map fun q_it => ⟨(remInfo q_it).1, q_it.deg - 1, false⟩
      let subComp := recTop (fg_items ++ aux_items)
      let localParams : List A :=
        (it_p.poly.coeff (D + 1)) :: (fg_items.map fun q_it => q_it.poly.coeff q_it.deg)
      let exps : List ℕ := fg_items.map fun q_it => (remInfo q_it).2
      let consComp : SignTableCompiler A (gs_items.length + 1) :=
        SignTableCompiler.withLocalParams localParams subComp fun σ_loc cols_sub =>
          let cols_sum : List (Fin (fg_items.length + aux_items.length) → SignType) :=
            cols_sub.map fun c i => c (Fin.cast List.length_append.symm i)
          let lcSign : SignType := σ_loc ⟨0, by simp [localParams]⟩
          let fgCoeffSign (i : Fin fg_items.length) : SignType :=
            σ_loc ⟨i.val + 1, by simp [localParams]⟩
          let fgNonzero (i : Fin fg_items.length) : Bool := fgCoeffSign i != 0
          let (cols_fg, oddsFull) :=
            filterSignTableCols fg_items.length aux_items.length fgNonzero cols_sum
          let pOdds : List SignType :=
            oddsFull.map fun (oddFull : Fin (fg_items.length + aux_items.length) → SignType) =>
              match (List.finRange fg_items.length).find? (fun i =>
                fgNonzero i && decide (oddFull (Fin.castAdd aux_items.length i) = (0 : SignType))) with
              | none => 0
              | some i₀ =>
                  powSign (fgCoeffSign i₀) (exps.getD i₀.val 0) *
                    oddFull (Fin.natAdd fg_items.length ⟨i₀.val, by simp [aux_items]⟩)
          insertPolyCols gs_items.length (D + 1) lcSign cols_fg pOdds
      have hlen : items.length = pre.length + (1 + post.length) := by
        simp [heq_items]; omega
      have hgs : gs_items.length + 1 = (pre.length + post.length) + 1 := by
        simp [gs_items]
      consComp.reindexMap fun k =>
        Fin.cast hgs.symm (unconsInsertIndex pre.length post.length (Fin.cast hlen k))

/-- Leading-coefficient check loop (`u` fuel steps). -/
noncomputable def compileUnchecked {A : Type v} [CommRing A] (D : ℕ)
    (recDeg : ∀ items : List (PolyItem A), SignTableCompiler A items.length)
    (recTop : ∀ items : List (PolyItem A), SignTableCompiler A items.length)
    (recSub : ∀ items : List (PolyItem A), SignTableCompiler A items.length) :
    ℕ → ∀ (items : List (PolyItem A)), SignTableCompiler A items.length
  | 0, items => compileAllChecked D recDeg recTop items
  | u + 1, items =>
      match splitFirstUncheckedCert items with
      | none => compileAllChecked D recDeg recTop items
      | some ⟨(pre, it, post), heq_items, _, _⟩ =>
          let items_zero : List (PolyItem A) :=
            pre ++ ⟨truncBelow it.deg it.poly, it.deg - 1, false⟩ :: post
          let items_nz : List (PolyItem A) :=
            pre ++ ⟨it.poly, it.deg, true⟩ :: post
          let zeroRaw :=
            if it.deg == D + 1 then recTop items_zero else recSub items_zero
          let nzRaw := compileUnchecked D recDeg recTop recSub u items_nz
          have hlen_z : items.length = items_zero.length := by
            simp [heq_items, items_zero]
          have hlen_nz : items.length = items_nz.length := by
            simp [heq_items, items_nz]
          SignTableCompiler.branchOnCoeff (it.poly.coeff it.deg)
            (zeroRaw.reindexMap (Fin.cast hlen_z))
            (nzRaw.reindexMap (Fin.cast hlen_nz))

/-- Sub-degree-sum loop (`s` fuel steps). -/
noncomputable def compileSubDeg {A : Type v} [CommRing A] (D : ℕ)
    (recDeg : ∀ items : List (PolyItem A), SignTableCompiler A items.length)
    (recTop : ∀ items : List (PolyItem A), SignTableCompiler A items.length) :
    ℕ → ∀ (items : List (PolyItem A)), SignTableCompiler A items.length
  | 0, items =>
      compileUnchecked D recDeg recTop
        (fun items' => compileAllChecked D recDeg recTop items') items.length items
  | s + 1, items =>
      compileUnchecked D recDeg recTop
        (compileSubDeg D recDeg recTop s) items.length items

/-- Top-degree-count loop (`t` fuel steps). -/
noncomputable def compileTop {A : Type v} [CommRing A] (D : ℕ)
    (recDeg : ∀ items : List (PolyItem A), SignTableCompiler A items.length) :
    ℕ → ∀ (items : List (PolyItem A)), SignTableCompiler A items.length
  | 0, items => recDeg items
  | t + 1, items =>
      compileSubDeg D recDeg (compileTop D recDeg t) (subDegSum D items) items

/-- Outer maximum-degree loop (`D` fuel steps). -/
noncomputable def compileDeg {A : Type v} [CommRing A] :
    ℕ → ∀ (items : List (PolyItem A)), SignTableCompiler A items.length
  | 0, items => compileDegZero items
  | D + 1, items => compileTop D (compileDeg D) (topCount D items) items

/-- Compile any finite list of parametric polynomials `ps : List A[X]` into a uniform
`SignTableCompiler A ps.length`. -/
noncomputable def compilePolyList {A : Type v} [CommRing A] (ps : List A[X]) :
    SignTableCompiler A ps.length :=
  let items : List (PolyItem A) := ps.map fun p => ⟨p, p.natDegree, false⟩
  let D : ℕ := (ps.map Polynomial.natDegree).foldr max 0
  (compileDeg D items).reindexMap (Fin.cast (by simp [items]))

section ParametricCompilerProofs

variable {A : Type v} [CommRing A]
variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Semantic invariant of `items : List (PolyItem A)` at parameter homomorphism `φ : A →+* R` and
outer degree bound `D`. -/
structure ValidItems (φ : A →+* R) (D : ℕ) (items : List (PolyItem A)) : Prop where
  deg_le : ∀ it ∈ items, it.poly.natDegree ≤ it.deg
  bound_le : ∀ it ∈ items, it.deg ≤ D
  checked_nz : ∀ it ∈ items, it.checked = true → 1 ≤ it.deg ∧ φ (it.poly.coeff it.deg) ≠ 0

private noncomputable def evalItems (φ : A →+* R) (items : List (PolyItem A)) : List R[X] :=
  items.map fun it => it.poly.map φ

/-- Semantic output contract of `C : SignTableCompiler A items.length` on `items` under `φ`. -/
private def ValidCompilerOut (φ : A →+* R) (items : List (PolyItem A))
    (C : SignTableCompiler A items.length) : Prop :=
  ∃ roots : List R,
    SemiSignTable (evalItems φ items) roots
      ((C.recon (evalParamSigns φ C.params)).map
        fun col idx => col (Fin.cast (by simp [evalItems]) idx))

private theorem uncheckedCount_le_length (items : List (PolyItem A)) :
    uncheckedCount items ≤ items.length :=
  List.length_filter_le _ items

private theorem topCount_eq_zero_imp_le {D : ℕ} {items : List (PolyItem A)}
    (hbound : ∀ it ∈ items, it.deg ≤ D + 1) (htop : topCount D items = 0) :
    ∀ it ∈ items, it.deg ≤ D := by
  intro it hit
  have hle := hbound it hit
  have hne : it.deg ≠ D + 1 := by
    intro heq
    have hmem : it ∈ items.filter (fun x => x.deg == D + 1) :=
      List.mem_filter.mpr ⟨hit, by simp [heq]⟩
    have hpos : 0 < topCount D items := List.length_pos_of_mem hmem
    omega
  omega

omit [CommRing A] [IsStrictOrderedRing R] in
private theorem semiSignTable_congr_cols {qs : List R[X]} {roots : List R}
    {cols₁ cols₂ : List (Fin qs.length → SignType)}
    (ht : SemiSignTable qs roots cols₁) (h : cols₁ = cols₂) :
    SemiSignTable qs roots cols₂ :=
  h ▸ ht

omit [CommRing A] [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
private theorem filterSignTableCols_cast {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (fnz : Fin n₁ → Bool) (cols : List (Fin (n₁ + m₁) → SignType)) :
    let r₁ := filterSignTableCols n₁ m₁ fnz cols
    let r₂ := filterSignTableCols n₂ m₂ (fun i => fnz (Fin.cast hn.symm i))
      (cols.map fun c idx => c (Fin.cast (by omega) idx))
    r₁.1 = r₂.1.map (fun c i => c (Fin.cast hn i)) ∧
      r₁.2 = r₂.2.map (fun c idx => c (Fin.cast (by omega) idx)) := by
  subst hn; subst hm
  simp

omit [CommRing A] [Field R] [LinearOrder R] [IsStrictOrderedRing R] in
private theorem insertPolyCols_cast {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (deg_p : ℕ) (lcSign : SignType)
    (cols_fg : List (Fin (n₁ + 1) → SignType)) (pOdds : List SignType) :
    (insertPolyCols n₁ deg_p lcSign cols_fg pOdds).map
      (fun c idx => c (Fin.cast (by omega) idx)) =
    insertPolyCols n₂ deg_p lcSign
      (cols_fg.map fun c idx => c (Fin.cast (by omega) idx)) pOdds := by
  subst hn
  simp

omit [IsStrictOrderedRing R] in
private theorem compileDegZero_spec (φ : A →+* R) (items : List (PolyItem A))
    (hv : ValidItems φ 0 items) :
    ValidCompilerOut φ items (compileDegZero items) := by
  have heval_const : ∀ (i : Fin items.length) (x : R),
      ((items[i.val]'i.isLt).poly.map φ).eval x = φ ((items[i.val]'i.isLt).poly.coeff 0) := by
    intro i x
    have hit_mem : items[i.val]'i.isLt ∈ items := List.getElem_mem i.isLt
    have hdeg0 : (items[i.val]'i.isLt).poly.natDegree = 0 := by
      have h1 := hv.deg_le _ hit_mem
      have h2 := hv.bound_le _ hit_mem
      omega
    have hmap_deg : ((items[i.val]'i.isLt).poly.map φ).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((natDegree_map_le).trans (by omega))
    rw [eq_C_of_natDegree_eq_zero hmap_deg, eval_C, coeff_map]
  dsimp only [ValidCompilerOut, compileDegZero]
  refine ⟨[], ?_⟩
  refine ⟨List.Pairwise.nil, by simp, ?_, fun k hk => by simp at hk, ?_⟩
  · intro idx x hnz hev
    let i : Fin items.length := Fin.cast (by simp [evalItems]) idx
    have hget : (evalItems φ items)[idx.val]'idx.isLt = (items[i.val]'i.isLt).poly.map φ :=
      List.getElem_map _
    rw [hget] at hnz hev
    have hit_mem : items[i.val]'i.isLt ∈ items := List.getElem_mem i.isLt
    have hmap_deg : ((items[i.val]'i.isLt).poly.map φ).natDegree = 0 := by
      have h1 := hv.deg_le _ hit_mem
      have h2 := hv.bound_le _ hit_mem
      exact Nat.eq_zero_of_le_zero ((natDegree_map_le).trans (by omega))
    have hc0 : φ ((items[i.val]'i.isLt).poly.coeff 0) = 0 := by
      rw [← heval_const i x, hev]
    exfalso
    apply hnz
    rw [eq_C_of_natDegree_eq_zero hmap_deg, coeff_map, hc0, map_zero]
  · intro j hj x _ idx
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    let i : Fin items.length := Fin.cast (by simp [evalItems]) idx
    have hget : (evalItems φ items)[idx.val]'idx.isLt = (items[i.val]'i.isLt).poly.map φ :=
      List.getElem_map _
    rw [hget, heval_const i x]
    dsimp only [compileDegZero, evalParamSigns]
    simp only [List.getElem_map, List.getElem_singleton]
    rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem natDegree_map_eq_of_coeff_ne_zero (φ : A →+* R) {p : A[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hc : φ (p.coeff d) ≠ 0) :
    (p.map φ).natDegree = d ∧ (p.map φ).leadingCoeff = φ (p.coeff d) := by
  have hle : (p.map φ).natDegree ≤ d := natDegree_map_le.trans hp
  have hge : d ≤ (p.map φ).natDegree := by
    apply le_natDegree_of_ne_zero
    simpa only [coeff_map] using hc
  have heq : (p.map φ).natDegree = d := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [leadingCoeff, heq, coeff_map]

private theorem compileAllChecked_spec [IsRealClosed R] (φ : A →+* R) (D : ℕ)
    (recDeg : ∀ items : List (PolyItem A), SignTableCompiler A items.length)
    (recTop : ∀ items : List (PolyItem A), SignTableCompiler A items.length)
    (hrecDeg : ∀ items : List (PolyItem A), ValidItems φ D items →
      ValidCompilerOut φ items (recDeg items))
    (t : ℕ)
    (hrecTop : ∀ items : List (PolyItem A), ValidItems φ (D + 1) items →
      topCount D items ≤ t →
      ValidCompilerOut φ items (recTop items))
    (items : List (PolyItem A)) (hv : ValidItems φ (D + 1) items)
    (htop : topCount D items ≤ t + 1)
    (hall : ∀ it ∈ items, 1 ≤ it.deg → it.checked = true) :
    ValidCompilerOut φ items (compileAllChecked D recDeg recTop items) := by
  unfold compileAllChecked
  rcases hcert : splitFirstTopCert D items with _ | ⟨⟨pre, it_p, post⟩, hitems_eq, hit_p_deg⟩
  · have hsplit : splitFirstTop D items = none := by
      unfold splitFirstTopCert at hcert
      split at hcert
      · assumption
      · simp at hcert
    have hno_top := splitFirstTop_none hsplit
    have hvD : ValidItems φ D items :=
      ⟨hv.deg_le, fun it hit => by
        have h1 := hv.bound_le it hit
        have h2 := hno_top it hit
        omega, hv.checked_nz⟩
    exact hrecDeg items hvD
  · dsimp only at hitems_eq hit_p_deg ⊢
    have hit_p_mem : it_p ∈ items := by rw [hitems_eq]; simp
    have hit_p_chk : it_p.checked = true := hall it_p hit_p_mem (by omega)
    have hlc_p_nz : φ (it_p.poly.coeff (D + 1)) ≠ 0 := by
      have h := (hv.checked_nz it_p hit_p_mem hit_p_chk).2
      rwa [hit_p_deg] at h
    have hp_deg_le : it_p.poly.natDegree ≤ D + 1 := by
      rw [← hit_p_deg]; exact hv.deg_le it_p hit_p_mem
    obtain ⟨hp_map_deg, hp_map_lc⟩ := natDegree_map_eq_of_coeff_ne_zero φ hp_deg_le hlc_p_nz
    let gs_items : List (PolyItem A) := pre ++ post
    have hgs_mem : ∀ it ∈ gs_items, it ∈ items := by
      intro it hit
      rw [hitems_eq]
      rcases List.mem_append.mp hit with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    let fg_items : List (PolyItem A) := ⟨derivative it_p.poly, D, false⟩ :: gs_items
    let remInfo (q_it : PolyItem A) : A[X] × ℕ :=
      if q_it.deg = 0 then (0, 0) else pseudoRemAt (D + 1) q_it.deg it_p.poly q_it.poly
    let aux_items : List (PolyItem A) :=
      fg_items.map fun q_it => ⟨(remInfo q_it).1, q_it.deg - 1, false⟩
    have hfg_deg : ∀ it ∈ fg_items, it.poly.natDegree ≤ it.deg ∧ it.deg ≤ D + 1 := by
      intro it hit
      rcases List.mem_cons.mp hit with rfl | hgs
      · refine ⟨?_, Nat.le_succ D⟩
        calc (derivative it_p.poly).natDegree
            ≤ it_p.poly.natDegree - 1 := natDegree_derivative_le it_p.poly
          _ ≤ D := by omega
      · exact ⟨hv.deg_le it (hgs_mem it hgs), hv.bound_le it (hgs_mem it hgs)⟩
    have hv_sub : ValidItems φ (D + 1) (fg_items ++ aux_items) := by
      refine ⟨?_, ?_, ?_⟩
      · intro it hit
        rcases List.mem_append.mp hit with hfg | haux
        · exact (hfg_deg it hfg).1
        · obtain ⟨q_it, hq_mem, rfl⟩ := List.mem_map.mp haux
          dsimp only [remInfo]
          by_cases hd0 : q_it.deg = 0
          · simp [hd0]
          · rw [ite_eq_right hd0]
            exact (pseudoRemAt_spec (by omega) hp_deg_le (hfg_deg q_it hq_mem).1).1
      · intro it hit
        rcases List.mem_append.mp hit with hfg | haux
        · exact (hfg_deg it hfg).2
        · obtain ⟨q_it, hq_mem, rfl⟩ := List.mem_map.mp haux
          have h1 := (hfg_deg q_it hq_mem).2
          dsimp only; omega
      · intro it hit hchk
        rcases List.mem_append.mp hit with hfg | haux
        · rcases List.mem_cons.mp hfg with rfl | hgs
          · simp at hchk
          · exact hv.checked_nz it (hgs_mem it hgs) hchk
        · obtain ⟨q_it, _, rfl⟩ := List.mem_map.mp haux
          simp at hchk
    have htop_sub : topCount D (fg_items ++ aux_items) ≤ t := by
      have htop_items : topCount D items = topCount D gs_items + 1 := by
        dsimp only [topCount, gs_items]
        rw [hitems_eq, List.filter_append, List.filter_append, List.filter_cons]
        have htrue : (it_p.deg == D + 1) = true := by simp [hit_p_deg]
        simp [htrue]; omega
      have haux_zero : topCount D aux_items = 0 := by
        dsimp only [topCount]
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro it hit
        obtain ⟨q_it, hq_mem, rfl⟩ := List.mem_map.mp hit
        have h1 := (hfg_deg q_it hq_mem).2
        simp; omega
      have hfg_eq : topCount D fg_items = topCount D gs_items := by
        dsimp only [topCount, fg_items]
        rw [List.filter_cons]
        have hfalse : ((D == D + 1) = true) ↔ False := by simp
        simp
      have hsum : topCount D (fg_items ++ aux_items) =
          topCount D fg_items + topCount D aux_items := by
        dsimp only [topCount]; rw [List.filter_append, List.length_append]
      omega
    obtain ⟨roots_sub, ht_sub⟩ := hrecTop (fg_items ++ aux_items) hv_sub htop_sub
    let subComp := recTop (fg_items ++ aux_items)
    let localParams : List A :=
      (it_p.poly.coeff (D + 1)) :: (fg_items.map fun q_it => q_it.poly.coeff q_it.deg)
    let exps : List ℕ := fg_items.map fun q_it => (remInfo q_it).2
    let fg_eval : List R[X] := evalItems φ fg_items
    let aux_eval : List R[X] := evalItems φ aux_items
    have hfg_len : fg_eval.length = fg_items.length := by simp [fg_eval, evalItems]
    have haux_len : aux_eval.length = aux_items.length := by simp [aux_eval, evalItems]
    have heval_append : evalItems φ (fg_items ++ aux_items) = fg_eval ++ aux_eval :=
      List.map_append
    let cols_sub := subComp.recon (evalParamSigns φ subComp.params)
    let cols_sum : List (Fin (fg_items.length + aux_items.length) → SignType) :=
      cols_sub.map fun c i => c (Fin.cast List.length_append.symm i)
    let cols_sum_eval : List (Fin (fg_eval.length + aux_eval.length) → SignType) :=
      cols_sum.map fun c i => c (Fin.cast (by rw [hfg_len, haux_len]) i)
    have ht_sum_eval :
        SemiSignTable (fg_eval ++ aux_eval) roots_sub
          (cols_sum_eval.map fun c i => c (Fin.cast List.length_append i)) := by
      have hre := ht_sub.reindex (qs₂ := fg_eval ++ aux_eval)
        (Fin.cast (by rw [heval_append])) (fun idx => by simp [heval_append])
      refine semiSignTable_congr_cols hre ?_
      simp only [cols_sum_eval, cols_sum, List.map_map]
      congr 1
    let σ_loc := evalParamSigns φ localParams
    let lcSign : SignType := σ_loc ⟨0, by simp [localParams]⟩
    let fgCoeffSign (i : Fin fg_items.length) : SignType :=
      σ_loc ⟨i.val + 1, by simp [localParams]⟩
    let fgNonzero (i : Fin fg_items.length) : Bool := fgCoeffSign i != 0
    have hfgCoeff_eq : ∀ i : Fin fg_items.length,
        fgCoeffSign i =
          SignType.sign (φ ((fg_items[i.val]'i.isLt).poly.coeff (fg_items[i.val]'i.isLt).deg)) := by
      intro i
      dsimp only [fgCoeffSign, σ_loc, evalParamSigns, localParams]
      congr 2
      change (fg_items.map fun q_it => q_it.poly.coeff q_it.deg)[i.val]'(by simp) = _
      exact List.getElem_map _
    have hfg_1le_nz : ∀ i : Fin fg_items.length,
        1 ≤ (fg_items[i.val]'i.isLt).deg →
          φ ((fg_items[i.val]'i.isLt).poly.coeff (fg_items[i.val]'i.isLt).deg) ≠ 0 := by
      intro i
      refine Fin.cases ?_ ?_ i
      · intro _
        change φ ((derivative it_p.poly).coeff D) ≠ 0
        have hderiv_map : (derivative (it_p.poly.map φ)).coeff D =
            φ ((derivative it_p.poly).coeff D) := by
          rw [derivative_map, coeff_map]
        rw [← hderiv_map, coeff_derivative, coeff_map]
        have hcast_nz : ((D : R) + 1) ≠ 0 := by
          have hpos : (0 : R) < (D : R) + 1 := by positivity
          exact hpos.ne'
        exact mul_ne_zero hlc_p_nz hcast_nz
      · intro j hj1
        have hj_mem : gs_items[j.val]'j.isLt ∈ items :=
          hgs_mem _ (List.getElem_mem j.isLt)
        have hj_chk : (gs_items[j.val]'j.isLt).checked = true :=
          hall _ hj_mem hj1
        exact (hv.checked_nz _ hj_mem hj_chk).2
    have hfgNonzero_iff : ∀ idx : Fin fg_eval.length,
        fgNonzero (Fin.cast hfg_len idx) = true ↔ fg_eval[idx.val]'idx.isLt ≠ 0 := by
      intro idx
      let i : Fin fg_items.length := Fin.cast hfg_len idx
      have hget_fg : fg_eval[idx.val]'idx.isLt = (fg_items[i.val]'i.isLt).poly.map φ :=
        List.getElem_map _
      rw [hget_fg]
      dsimp only [fgNonzero]
      rw [hfgCoeff_eq i]
      by_cases hd0 : (fg_items[i.val]'i.isLt).deg = 0
      · have hdeg_le0 : (fg_items[i.val]'i.isLt).poly.natDegree ≤ 0 := by
          rw [← hd0]; exact (hfg_deg _ (List.getElem_mem i.isLt)).1
        have hmap_deg0 : ((fg_items[i.val]'i.isLt).poly.map φ).natDegree = 0 :=
          Nat.eq_zero_of_le_zero (natDegree_map_le.trans hdeg_le0)
        rw [hd0, eq_C_of_natDegree_eq_zero hmap_deg0, coeff_map]
        by_cases hc_z : φ ((fg_items[i.val]'i.isLt).poly.coeff 0) = 0
        · simp [hc_z]
        · simp [sign_ne_zero.mpr hc_z, C_ne_zero.mpr hc_z]
      · have hd1 : 1 ≤ (fg_items[i.val]'i.isLt).deg := by omega
        have hcnz : φ ((fg_items[i.val]'i.isLt).poly.coeff (fg_items[i.val]'i.isLt).deg) ≠ 0 :=
          hfg_1le_nz i hd1
        have hpnz : (fg_items[i.val]'i.isLt).poly.map φ ≠ 0 := by
          intro h0
          have hc := congrArg (fun q => q.coeff (fg_items[i.val]'i.isLt).deg) h0
          simp only [coeff_map, coeff_zero] at hc
          exact hcnz hc
        simp [sign_ne_zero.mpr hcnz, hpnz]
    have hfilt_pair := filterSignTableCols_cast hfg_len.symm haux_len.symm fgNonzero cols_sum
    have hspec := filterSignTableCols_spec fg_eval aux_eval
      (fun idx => fgNonzero (Fin.cast hfg_len idx)) hfgNonzero_iff ht_sum_eval
    let filtRaw := filterSignTableCols fg_items.length aux_items.length fgNonzero cols_sum
    obtain ⟨roots', hlen2_eval, hexact_eval, hodds_eval⟩ := hspec
    have hgs_eval_len : (evalItems φ gs_items).length = gs_items.length := by
      simp [evalItems]
    have hcols_fg_len_eq : fg_eval.length = (evalItems φ gs_items).length + 1 := by
      rw [hfg_len, hgs_eval_len]; rfl
    have ht_fg : SemiSignTable (derivative (it_p.poly.map φ) :: evalItems φ gs_items) roots'
        (filtRaw.1.map fun c idx => c (Fin.cast (by simp [fg_items, evalItems]) idx)) := by
      have hfg_eval_eq : fg_eval = derivative (it_p.poly.map φ) :: evalItems φ gs_items := by
        dsimp only [fg_eval, fg_items, evalItems]
        rw [List.map_cons, derivative_map]
      have h1 := hexact_eval.toSemiSignTable
      have hre := h1.reindex (qs₂ := derivative (it_p.poly.map φ) :: evalItems φ gs_items)
        (Fin.cast hcols_fg_len_eq.symm) (fun i => by simp [hfg_eval_eq])
      refine semiSignTable_congr_cols hre ?_
      rw [show filtRaw.1 = _ from hfilt_pair.1]
      simp only [List.map_map]
      congr 1
    let pOdds : List SignType :=
      filtRaw.2.map fun (oddFull : Fin (fg_items.length + aux_items.length) → SignType) =>
        match (List.finRange fg_items.length).find? (fun i =>
          fgNonzero i && decide (oddFull (Fin.castAdd aux_items.length i) = (0 : SignType))) with
        | none => 0
        | some i₀ =>
            powSign (fgCoeffSign i₀) (exps.getD i₀.val 0) *
              oddFull (Fin.natAdd fg_items.length ⟨i₀.val, by simp [aux_items]⟩)
    have hfilt2_len : filtRaw.2.length = roots'.length := by
      rw [show filtRaw.2 = _ from hfilt_pair.2, List.length_map, hlen2_eval]
    have hpOdds_len : pOdds.length = roots'.length := by
      simp [pOdds, hfilt2_len]
    have hpOdds_spec : ∀ (k : ℕ) (hk : k < roots'.length),
        pOdds[k]'(by omega) = SignType.sign ((it_p.poly.map φ).eval (roots'[k]'hk)) := by
      intro k hk
      let raw2 := (filterSignTableCols fg_eval.length aux_eval.length
        (fun idx => fgNonzero (Fin.cast hfg_len idx)) cols_sum_eval).2
      have hraw2_len : raw2.length = roots'.length := hlen2_eval
      let oddFull := filtRaw.2[k]'(by omega)
      have hodd_eq : oddFull =
          fun idx => (raw2[k]'(by omega)) (Fin.cast (by rw [hfg_len, haux_len]) idx) := by
        dsimp only [oddFull]
        have h2eq : filtRaw.2 =
            raw2.map (fun c idx => c (Fin.cast (by rw [hfg_len, haux_len]) idx)) := hfilt_pair.2
        have hget : filtRaw.2[k]'(by omega) =
            (raw2.map fun c idx => c (Fin.cast (by rw [hfg_len, haux_len]) idx))[k]'(by
              rw [List.length_map]; omega) := by
          congr 1
        rw [hget, List.getElem_map]
      have hodd_fg_k : ∀ i : Fin fg_items.length,
          oddFull (Fin.castAdd aux_items.length i) =
            SignType.sign (((fg_items[i.val]'i.isLt).poly.map φ).eval (roots'[k]'hk)) := by
        intro i
        rw [hodd_eq]
        dsimp only
        have hcast_fg :
            Fin.cast (by rw [hfg_len, haux_len]) (Fin.castAdd aux_items.length i) =
              Fin.castAdd aux_eval.length (Fin.cast hfg_len.symm i) := Fin.ext rfl
        rw [hcast_fg, (hodds_eval k hk).1 (Fin.cast hfg_len.symm i)]
        congr 2
        exact List.getElem_map _
      have hodd_aux_k : ∀ i : Fin fg_items.length,
          oddFull (Fin.natAdd fg_items.length ⟨i.val, by simp [aux_items]⟩) =
            SignType.sign (((aux_items[i.val]'(by simp [aux_items])).poly.map φ).eval
              (roots'[k]'hk)) := by
        intro i
        rw [hodd_eq]
        dsimp only
        let j_aux : Fin aux_eval.length := ⟨i.val, by rw [haux_len]; simp [aux_items]⟩
        have hcast_aux :
            Fin.cast (by rw [hfg_len, haux_len])
              (Fin.natAdd fg_items.length ⟨i.val, by simp [aux_items]⟩) =
              Fin.natAdd fg_eval.length j_aux := by
          apply Fin.ext
          simp [j_aux, hfg_len]
        rw [hcast_aux, (hodds_eval k hk).2 j_aux]
        congr 2
        exact List.getElem_map _
      have hex_root := hexact_eval.exact_roots k hk
      obtain ⟨idx_wit, hnz_wit, hev_wit⟩ := hex_root
      let i_wit : Fin fg_items.length := Fin.cast hfg_len idx_wit
      have hpred_wit :
          (fgNonzero i_wit && decide (oddFull (Fin.castAdd aux_items.length i_wit) = (0 : SignType))) =
            true := by
        have h1 : fgNonzero i_wit = true := (hfgNonzero_iff idx_wit).mpr hnz_wit
        have h2 : oddFull (Fin.castAdd aux_items.length i_wit) = 0 := by
          rw [hodd_fg_k i_wit]
          have hget : (fg_items[i_wit.val]'i_wit.isLt).poly.map φ =
              fg_eval[idx_wit.val]'idx_wit.isLt :=
            (List.getElem_map (f := fun it : PolyItem A => it.poly.map φ)).symm
          rw [hget, hev_wit, sign_zero]
        simp [h1, h2]
      have hpOdds_k : pOdds[k]'(by omega) =
          match (List.finRange fg_items.length).find? (fun i =>
            fgNonzero i && decide (oddFull (Fin.castAdd aux_items.length i) = (0 : SignType))) with
          | none => 0
          | some i₀ =>
              powSign (fgCoeffSign i₀) (exps.getD i₀.val 0) *
                oddFull (Fin.natAdd fg_items.length ⟨i₀.val, by simp [aux_items]⟩) :=
        List.getElem_map _
      rw [hpOdds_k]
      rcases hfind : (List.finRange fg_items.length).find? (fun i =>
          fgNonzero i && decide (oddFull (Fin.castAdd aux_items.length i) = (0 : SignType))) with _ | i₀
      · exfalso
        have hnone := List.find?_eq_none.mp hfind i_wit (List.mem_finRange i_wit)
        rw [hpred_wit] at hnone
        exact hnone rfl
      · have hsat := List.find?_some hfind
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsat
        obtain ⟨hfnz0, hodd0⟩ := hsat
        have hq_nz : (fg_items[i₀.val]'i₀.isLt).poly.map φ ≠ 0 := by
          have h := (hfgNonzero_iff (Fin.cast hfg_len.symm i₀)).mp (by simpa using hfnz0)
          have hget : fg_eval[i₀.val]'(by rw [hfg_len]; exact i₀.isLt) =
              (fg_items[i₀.val]'i₀.isLt).poly.map φ := List.getElem_map _
          rwa [← hget]
        have hq_ev0 : ((fg_items[i₀.val]'i₀.isLt).poly.map φ).eval (roots'[k]'hk) = 0 := by
          have hs := hodd_fg_k i₀
          rw [hodd0] at hs
          exact sign_eq_zero_iff.mp hs.symm
        have hd1 : 1 ≤ (fg_items[i₀.val]'i₀.isLt).deg := by
          by_contra hnot1
          have hd0 : (fg_items[i₀.val]'i₀.isLt).deg = 0 := by omega
          have hmap_deg0 : ((fg_items[i₀.val]'i₀.isLt).poly.map φ).natDegree = 0 := by
            have hle := (hfg_deg _ (List.getElem_mem i₀.isLt)).1
            exact Nat.eq_zero_of_le_zero (natDegree_map_le.trans (by omega))
          rw [eq_C_of_natDegree_eq_zero hmap_deg0] at hq_nz hq_ev0
          rw [eval_C] at hq_ev0
          apply hq_nz
          rw [hq_ev0, map_zero]
        have hcnz : φ ((fg_items[i₀.val]'i₀.isLt).poly.coeff (fg_items[i₀.val]'i₀.isLt).deg) ≠ 0 :=
          hfg_1le_nz i₀ hd1
        have hexp_get : exps.getD i₀.val 0 =
            (pseudoRemAt (D + 1) (fg_items[i₀.val]'i₀.isLt).deg
              it_p.poly (fg_items[i₀.val]'i₀.isLt).poly).2 := by
          rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [exps] : i₀.val < exps.length), Option.getD_some]
          dsimp only [exps, remInfo]
          rw [List.getElem_map, ite_eq_right (by omega)]
        have haux_get : (aux_items[i₀.val]'(by simp [aux_items])).poly =
            (pseudoRemAt (D + 1) (fg_items[i₀.val]'i₀.isLt).deg
              it_p.poly (fg_items[i₀.val]'i₀.isLt).poly).1 := by
          dsimp only [aux_items, remInfo]
          rw [List.getElem_map, ite_eq_right (by omega)]
        have hspec_rem := pseudoRemAt_spec hd1 hp_deg_le (hfg_deg _ (List.getElem_mem i₀.isLt)).1
        obtain ⟨Q, hQ⟩ :
            ∃ Q : A[X],
              C (((fg_items[i₀.val]'i₀.isLt).poly.coeff (fg_items[i₀.val]'i₀.isLt).deg) ^
                (pseudoRemAt (D + 1) (fg_items[i₀.val]'i₀.isLt).deg
                  it_p.poly (fg_items[i₀.val]'i₀.isLt).poly).2) * it_p.poly =
              Q * (fg_items[i₀.val]'i₀.isLt).poly +
                (pseudoRemAt (D + 1) (fg_items[i₀.val]'i₀.isLt).deg
                  it_p.poly (fg_items[i₀.val]'i₀.isLt).poly).1 := hspec_rem.2
        have hQ_map := congrArg (fun P => (P.map φ).eval (roots'[k]'hk)) hQ
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C,
          eval_mul, eval_add, eval_C, hq_ev0, mul_zero, zero_add] at hQ_map
        have hsign_eq := congrArg SignType.sign hQ_map
        rw [sign_mul, map_pow, sign_pow_eq_powSign] at hsign_eq
        dsimp only
        rw [hodd_aux_k i₀, haux_get, hexp_get, hfgCoeff_eq i₀, ← hsign_eq, ← mul_assoc,
          powSign_mul_self_of_ne_zero (sign_ne_zero.mpr hcnz), one_mul]
    have hlcSign_eq : lcSign = SignType.sign (it_p.poly.map φ).leadingCoeff := by
      rw [hp_map_lc]
      rfl
    have hp_natDeg_pos : 1 ≤ (it_p.poly.map φ).natDegree := by omega
    obtain ⟨roots_cons, ht_cons⟩ :=
      insertPolyCols_spec (it_p.poly.map φ) (evalItems φ gs_items) hp_natDeg_pos
        ht_fg pOdds hpOdds_len hpOdds_spec
    rw [hp_map_deg, ← hlcSign_eq] at ht_cons
    let consComp : SignTableCompiler A (gs_items.length + 1) :=
      SignTableCompiler.withLocalParams localParams subComp fun σ_loc' cols_sub' =>
        let cols_sum' : List (Fin (fg_items.length + aux_items.length) → SignType) :=
          cols_sub'.map fun c i => c (Fin.cast List.length_append.symm i)
        let lcSign' : SignType := σ_loc' ⟨0, by simp [localParams]⟩
        let fgCoeffSign' (i : Fin fg_items.length) : SignType :=
          σ_loc' ⟨i.val + 1, by simp [localParams]⟩
        let fgNonzero' (i : Fin fg_items.length) : Bool := fgCoeffSign' i != 0
        let (cols_fg', oddsFull') :=
          filterSignTableCols fg_items.length aux_items.length fgNonzero' cols_sum'
        let pOdds' : List SignType :=
          oddsFull'.map fun (oddFull : Fin (fg_items.length + aux_items.length) → SignType) =>
            match (List.finRange fg_items.length).find? (fun i =>
              fgNonzero' i && decide (oddFull (Fin.castAdd aux_items.length i) = (0 : SignType))) with
            | none => 0
            | some i₀ =>
                powSign (fgCoeffSign' i₀) (exps.getD i₀.val 0) *
                  oddFull (Fin.natAdd fg_items.length ⟨i₀.val, by simp [aux_items]⟩)
        insertPolyCols gs_items.length (D + 1) lcSign' cols_fg' pOdds'
    have hcons_eval :
        consComp.recon (evalParamSigns φ consComp.params) =
          insertPolyCols gs_items.length (D + 1) lcSign filtRaw.1 pOdds :=
      SignTableCompiler.withLocalParams_eval φ localParams subComp _
    have ht_cons' :
        SemiSignTable ((it_p.poly.map φ) :: evalItems φ gs_items) roots_cons
          ((consComp.recon (evalParamSigns φ consComp.params)).map
            fun c i => c (Fin.cast (by simp [evalItems]) i)) := by
      refine semiSignTable_congr_cols ht_cons ?_
      rw [hcons_eval]
      exact (insertPolyCols_cast hgs_eval_len.symm (D + 1) lcSign filtRaw.1 pOdds).symm
    have hlen : items.length = pre.length + (1 + post.length) := by
      simp [hitems_eq]; omega
    have hgs : gs_items.length + 1 = (pre.length + post.length) + 1 := by
      simp [gs_items]
    have hlen_eval_items : (evalItems φ items).length = items.length := by simp [evalItems]
    have hlen_eval_cons :
        ((it_p.poly.map φ) :: evalItems φ gs_items).length = gs_items.length + 1 := by
      simp [evalItems]
    refine ⟨roots_cons, ?_⟩
    have hreidx := ht_cons'.reindex (qs₂ := evalItems φ items)
      (fun idx : Fin (evalItems φ items).length =>
        Fin.cast hlen_eval_cons.symm
          (Fin.cast hgs.symm
            (unconsInsertIndex pre.length post.length
              (Fin.cast hlen (Fin.cast hlen_eval_items idx)))))
      (fun idx => by
        let k : Fin (pre.length + (1 + post.length)) :=
          Fin.cast hlen (Fin.cast hlen_eval_items idx)
        have h1 : (evalItems φ items)[idx.val]'idx.isLt =
            (evalItems φ pre ++ (it_p.poly.map φ) :: evalItems φ post)[k.val]'(by
              simp [evalItems]; have := k.isLt; omega) := by
          have hmap_eq : evalItems φ items =
              evalItems φ pre ++ (it_p.poly.map φ) :: evalItems φ post := by
            simp [evalItems, hitems_eq]
          have getElem_of_list_eq : ∀ {l₁ l₂ : List R[X]} (heq : l₁ = l₂) (n : ℕ)
              (h₁ : n < l₁.length) (h₂ : n < l₂.length), l₁[n]'h₁ = l₂[n]'h₂ := by
            intro l₁ l₂ heq n h₁ h₂; subst heq; rfl
          exact getElem_of_list_eq hmap_eq idx.val idx.isLt _
        have hpre_len : (evalItems φ pre).length = pre.length := by simp [evalItems]
        have hpost_len : (evalItems φ post).length = post.length := by simp [evalItems]
        have h2 := getElem_unconsInsertIndex (evalItems φ pre) (evalItems φ post)
          (it_p.poly.map φ) ⟨k.val, by rw [hpre_len, hpost_len]; exact k.isLt⟩
        rw [h1, h2]
        have hgs_eval : evalItems φ gs_items = evalItems φ pre ++ evalItems φ post :=
          List.map_append
        have hval_eq :
            (unconsInsertIndex (evalItems φ pre).length (evalItems φ post).length
              ⟨k.val, by rw [hpre_len, hpost_len]; exact k.isLt⟩).val =
            (unconsInsertIndex pre.length post.length k).val := by
          dsimp only [unconsInsertIndex]
          by_cases hlt : k.val < pre.length
          · have hlt' : k.val < (evalItems φ pre).length := by omega
            rw [dite_eq_left hlt', dite_eq_left hlt]
          · have hlt' : ¬ k.val < (evalItems φ pre).length := by omega
            rw [dite_eq_right hlt', dite_eq_right hlt]
            by_cases heq : k.val = pre.length
            · have heq' : k.val = (evalItems φ pre).length := by omega
              rw [ite_eq_left heq', ite_eq_left heq]
            · have heq' : ¬ k.val = (evalItems φ pre).length := by omega
              rw [ite_eq_right heq', ite_eq_right heq]
        simp only [hgs_eval]
        congr 1)
    refine semiSignTable_congr_cols hreidx ?_
    dsimp only [SignTableCompiler.reindexMap, consComp]
    simp only [List.map_map]
    congr 1

private theorem compileUnchecked_spec [IsRealClosed R] (φ : A →+* R) (D : ℕ)
    (recDeg : ∀ items : List (PolyItem A), SignTableCompiler A items.length)
    (recTop : ∀ items : List (PolyItem A), SignTableCompiler A items.length)
    (recSub : ∀ items : List (PolyItem A), SignTableCompiler A items.length)
    (hrecDeg : ∀ items : List (PolyItem A), ValidItems φ D items →
      ValidCompilerOut φ items (recDeg items))
    (t s : ℕ)
    (hrecTop : ∀ items : List (PolyItem A), ValidItems φ (D + 1) items →
      topCount D items ≤ t →
      ValidCompilerOut φ items (recTop items))
    (hrecSub : ∀ items : List (PolyItem A), ValidItems φ (D + 1) items →
      topCount D items ≤ t + 1 → subDegSum D items < s →
      ValidCompilerOut φ items (recSub items)) :
    ∀ (u : ℕ) (items : List (PolyItem A)),
      ValidItems φ (D + 1) items →
      topCount D items ≤ t + 1 →
      subDegSum D items ≤ s →
      uncheckedCount items ≤ u →
      ValidCompilerOut φ items (compileUnchecked D recDeg recTop recSub u items) := by
  intro u
  induction u with
  | zero =>
    intro items hv htop _ hunch
    have hnone := uncheckedCount_zero_imp_none (Nat.eq_zero_of_le_zero hunch)
    exact compileAllChecked_spec φ D recDeg recTop hrecDeg t hrecTop items hv htop
      (splitFirstUnchecked_none hnone)
  | succ u ih =>
    intro items hv htop hsub hunch
    unfold compileUnchecked
    rcases hcert : splitFirstUncheckedCert items with
      _ | ⟨⟨pre, it, post⟩, hitems_eq, hit_deg1, hit_unchk⟩
    · have hsplit : splitFirstUnchecked items = none := by
        unfold splitFirstUncheckedCert at hcert
        split at hcert
        · assumption
        · simp at hcert
      exact compileAllChecked_spec φ D recDeg recTop hrecDeg t hrecTop items hv htop
        (splitFirstUnchecked_none hsplit)
    · dsimp only at hitems_eq hit_deg1 hit_unchk ⊢
      have hit_mem : it ∈ items := by rw [hitems_eq]; simp
      let items_zero : List (PolyItem A) :=
        pre ++ ⟨truncBelow it.deg it.poly, it.deg - 1, false⟩ :: post
      let items_nz : List (PolyItem A) :=
        pre ++ ⟨it.poly, it.deg, true⟩ :: post
      have hlen_z : items.length = items_zero.length := by simp [hitems_eq, items_zero]
      have hlen_nz : items.length = items_nz.length := by simp [hitems_eq, items_nz]
      by_cases hc0 : φ (it.poly.coeff it.deg) = 0
      · dsimp only [ValidCompilerOut]
        rw [SignTableCompiler.branchOnCoeff_zero φ (it.poly.coeff it.deg) hc0]
        have hv_zero : ValidItems φ (D + 1) items_zero := by
          refine ⟨?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with hpre | hcons
            · exact hv.deg_le x (by rw [hitems_eq]; exact List.mem_append_left _ hpre)
            · rcases List.mem_cons.mp hcons with rfl | hpost
              · exact natDegree_truncBelow_le it.deg it.poly
              · exact hv.deg_le x (by
                  rw [hitems_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost))
          · intro x hx
            rcases List.mem_append.mp hx with hpre | hcons
            · exact hv.bound_le x (by rw [hitems_eq]; exact List.mem_append_left _ hpre)
            · rcases List.mem_cons.mp hcons with rfl | hpost
              · have hb := hv.bound_le it hit_mem; dsimp only; omega
              · exact hv.bound_le x (by
                  rw [hitems_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost))
          · intro x hx hchk
            rcases List.mem_append.mp hx with hpre | hcons
            · exact hv.checked_nz x (by rw [hitems_eq]; exact List.mem_append_left _ hpre) hchk
            · rcases List.mem_cons.mp hcons with rfl | hpost
              · simp at hchk
              · exact hv.checked_nz x (by
                  rw [hitems_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost)) hchk
        have heval_eq : evalItems φ items = evalItems φ items_zero := by
          dsimp only [evalItems, items_zero]
          rw [hitems_eq, List.map_append, List.map_append, List.map_cons, List.map_cons,
            map_eq_map_truncBelow_of_coeff_zero φ (hv.deg_le it hit_mem) hc0]
        let zeroRaw := if it.deg == D + 1 then recTop items_zero else recSub items_zero
        have hzeroRaw_spec : ValidCompilerOut φ items_zero zeroRaw := by
          dsimp only [zeroRaw]
          by_cases htop_it : (it.deg == D + 1) = true
          · rw [ite_eq_left htop_it]
            have hdeg_eq : it.deg = D + 1 := of_decide_eq_true (by simpa using htop_it)
            have htop_z : topCount D items_zero ≤ t := by
              have hrel : topCount D items = topCount D items_zero + 1 := by
                dsimp only [topCount, items_zero]
                rw [hitems_eq, List.filter_append, List.filter_append,
                  List.filter_cons, List.filter_cons]
                have h1 : (it.deg == D + 1) = true := htop_it
                have h2 : (it.deg - 1 == D + 1) = false := by simp [hdeg_eq]
                simp [h1, h2]; omega
              omega
            exact hrecTop items_zero hv_zero htop_z
          · rw [ite_eq_right htop_it]
            have hdeg_le_D : it.deg ≤ D := by
              have hb := hv.bound_le it hit_mem
              have hne : it.deg ≠ D + 1 := by intro h; apply htop_it; simp [h]
              omega
            have htop_z : topCount D items_zero ≤ t + 1 := by
              have hrel : topCount D items_zero = topCount D items := by
                dsimp only [topCount, items_zero]
                rw [hitems_eq, List.filter_append, List.filter_append,
                  List.filter_cons, List.filter_cons]
                have h1 : (it.deg == D + 1) = false := by simp; omega
                have h2 : (it.deg - 1 == D + 1) = false := by simp; omega
                simp [h1, h2]
              omega
            have hsub_z : subDegSum D items_zero < s := by
              have hrel : subDegSum D items = subDegSum D items_zero + 1 := by
                dsimp only [subDegSum, items_zero]
                rw [hitems_eq, List.filter_append, List.filter_append,
                  List.filter_cons, List.filter_cons]
                have h1 : decide (it.deg ≤ D) = true := decide_eq_true hdeg_le_D
                have h2 : decide (it.deg - 1 ≤ D) = true := decide_eq_true (by omega)
                simp only [h1, h2, ↓reduceIte, List.map_append, List.map_cons,
                  List.sum_append, List.sum_cons]
                omega
              omega
            exact hrecSub items_zero hv_zero htop_z hsub_z
        obtain ⟨roots_z, ht_z⟩ := hzeroRaw_spec
        refine ⟨roots_z, ?_⟩
        have hreidx := ht_z.reindex (qs₂ := evalItems φ items)
          (Fin.cast (by rw [heval_eq])) (fun idx => by simp [heval_eq])
        refine semiSignTable_congr_cols hreidx ?_
        dsimp only [SignTableCompiler.reindexMap, zeroRaw, items_zero]
        simp only [List.map_map]
        congr 1
      · dsimp only [ValidCompilerOut]
        rw [SignTableCompiler.branchOnCoeff_ne_zero φ (it.poly.coeff it.deg) hc0]
        have hv_nz : ValidItems φ (D + 1) items_nz := by
          refine ⟨?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with hpre | hcons
            · exact hv.deg_le x (by rw [hitems_eq]; exact List.mem_append_left _ hpre)
            · rcases List.mem_cons.mp hcons with rfl | hpost
              · exact hv.deg_le it hit_mem
              · exact hv.deg_le x (by
                  rw [hitems_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost))
          · intro x hx
            rcases List.mem_append.mp hx with hpre | hcons
            · exact hv.bound_le x (by rw [hitems_eq]; exact List.mem_append_left _ hpre)
            · rcases List.mem_cons.mp hcons with rfl | hpost
              · exact hv.bound_le it hit_mem
              · exact hv.bound_le x (by
                  rw [hitems_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost))
          · intro x hx hchk
            rcases List.mem_append.mp hx with hpre | hcons
            · exact hv.checked_nz x (by rw [hitems_eq]; exact List.mem_append_left _ hpre) hchk
            · rcases List.mem_cons.mp hcons with rfl | hpost
              · exact ⟨hit_deg1, hc0⟩
              · exact hv.checked_nz x (by
                  rw [hitems_eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost)) hchk
        have htop_nz : topCount D items_nz ≤ t + 1 := by
          have hrel : topCount D items_nz = topCount D items := by
            dsimp only [topCount, items_nz]
            rw [hitems_eq, List.filter_append, List.filter_append,
              List.filter_cons, List.filter_cons]
            by_cases htop_it : (it.deg == D + 1) = true <;> simp [htop_it]
          omega
        have hsub_nz : subDegSum D items_nz ≤ s := by
          have hrel : subDegSum D items_nz = subDegSum D items := by
            dsimp only [subDegSum, items_nz]
            rw [hitems_eq, List.filter_append, List.filter_append,
              List.filter_cons, List.filter_cons]
            by_cases hd : it.deg ≤ D <;> simp [hd]
          omega
        have hunch_nz : uncheckedCount items_nz ≤ u := by
          have hrel : uncheckedCount items = uncheckedCount items_nz + 1 := by
            dsimp only [uncheckedCount, items_nz]
            rw [hitems_eq, List.filter_append, List.filter_append,
              List.filter_cons, List.filter_cons]
            have h1 : (decide (1 ≤ it.deg) && !it.checked) = true := by
              simp [hit_deg1, hit_unchk]
            simp [h1]; omega
          omega
        have heval_eq : evalItems φ items = evalItems φ items_nz := by
          dsimp only [evalItems, items_nz]
          rw [hitems_eq, List.map_append, List.map_append, List.map_cons, List.map_cons]
        obtain ⟨roots_nz, ht_nz⟩ := ih items_nz hv_nz htop_nz hsub_nz hunch_nz
        refine ⟨roots_nz, ?_⟩
        have hreidx := ht_nz.reindex (qs₂ := evalItems φ items)
          (Fin.cast (by rw [heval_eq])) (fun idx => by simp [heval_eq])
        refine semiSignTable_congr_cols hreidx ?_
        dsimp only [SignTableCompiler.reindexMap, items_nz]
        simp only [List.map_map]
        congr 1

private theorem compileSubDeg_spec [IsRealClosed R] (φ : A →+* R) (D : ℕ)
    (recDeg : ∀ items : List (PolyItem A), SignTableCompiler A items.length)
    (recTop : ∀ items : List (PolyItem A), SignTableCompiler A items.length)
    (hrecDeg : ∀ items : List (PolyItem A), ValidItems φ D items →
      ValidCompilerOut φ items (recDeg items))
    (t : ℕ)
    (hrecTop : ∀ items : List (PolyItem A), ValidItems φ (D + 1) items →
      topCount D items ≤ t →
      ValidCompilerOut φ items (recTop items)) :
    ∀ (s : ℕ) (items : List (PolyItem A)),
      ValidItems φ (D + 1) items →
      topCount D items ≤ t + 1 →
      subDegSum D items ≤ s →
      ValidCompilerOut φ items (compileSubDeg D recDeg recTop s items) := by
  intro s
  induction s with
  | zero =>
    intro items hv htop hsub0
    unfold compileSubDeg
    exact compileUnchecked_spec φ D recDeg recTop
      (fun items' => compileAllChecked D recDeg recTop items')
      hrecDeg t 0 hrecTop
      (fun _ _ _ hlt => by omega)
      items.length items hv htop hsub0 (uncheckedCount_le_length items)
  | succ s ih =>
    intro items hv htop hsub
    unfold compileSubDeg
    exact compileUnchecked_spec φ D recDeg recTop
      (compileSubDeg D recDeg recTop s)
      hrecDeg t (s + 1) hrecTop
      (fun items' hv' htop' hlt => ih items' hv' htop' (by omega))
      items.length items hv htop hsub (uncheckedCount_le_length items)

private theorem compileTop_spec [IsRealClosed R] (φ : A →+* R) (D : ℕ)
    (recDeg : ∀ items : List (PolyItem A), SignTableCompiler A items.length)
    (hrecDeg : ∀ items : List (PolyItem A), ValidItems φ D items →
      ValidCompilerOut φ items (recDeg items)) :
    ∀ (t : ℕ) (items : List (PolyItem A)),
      ValidItems φ (D + 1) items →
      topCount D items ≤ t →
      ValidCompilerOut φ items (compileTop D recDeg t items) := by
  intro t
  induction t with
  | zero =>
    intro items hv htop0
    unfold compileTop
    have hvD : ValidItems φ D items :=
      ⟨hv.deg_le, topCount_eq_zero_imp_le hv.bound_le (Nat.eq_zero_of_le_zero htop0),
       hv.checked_nz⟩
    exact hrecDeg items hvD
  | succ t ih =>
    intro items hv htop
    unfold compileTop
    exact compileSubDeg_spec φ D recDeg (compileTop D recDeg t) hrecDeg t ih
      (subDegSum D items) items hv htop le_rfl

private theorem compileDeg_spec [IsRealClosed R] (φ : A →+* R) :
    ∀ (D : ℕ) (items : List (PolyItem A)),
      ValidItems φ D items →
      ValidCompilerOut φ items (compileDeg D items) := by
  intro D
  induction D with
  | zero =>
    intro items hv
    unfold compileDeg
    exact compileDegZero_spec φ items hv
  | succ D ih =>
    intro items hv
    unfold compileDeg
    exact compileTop_spec φ D (compileDeg D) ih (topCount D items) items hv le_rfl

/-- **Main Correctness Theorem for the Uniform Parametric Sign-Table Compiler**:
For every commutative ring `A`, real closed ordered field `R`, homomorphism `φ : A →+* R`, and
finite list `ps : List A[X]`, `compilePolyList ps` reconstructs from the signs of `φ` on
`(compilePolyList ps).params` a valid `SemiSignTable` for `ps.map (Polynomial.map φ)` over `R`. -/
theorem compilePolyList_spec [IsRealClosed R] (φ : A →+* R) (ps : List A[X]) :
    let C := compilePolyList ps
    ∃ roots : List R,
      SemiSignTable (ps.map (Polynomial.map φ)) roots
        ((C.recon (evalParamSigns φ C.params)).map
          fun col idx => col (Fin.cast (by simp) idx)) := by
  let items : List (PolyItem A) := ps.map fun p => ⟨p, p.natDegree, false⟩
  let D : ℕ := (ps.map Polynomial.natDegree).foldr max 0
  have hfoldr_ge : ∀ l : List ℕ, ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro _ hm; simp at hm
    | cons hd tl ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_max_left _ _
      · exact (ih x hmem).trans (le_max_right _ _)
  have hv : ValidItems φ D items := by
    refine ⟨?_, ?_, ?_⟩
    · intro it hit
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hit
      exact le_rfl
    · intro it hit
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
      exact hfoldr_ge (ps.map Polynomial.natDegree) p.natDegree (List.mem_map_of_mem hp)
    · intro it hit hchk
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hit
      simp at hchk
  obtain ⟨roots, ht⟩ := compileDeg_spec φ D items hv
  have heval_eq : evalItems φ items = ps.map (Polynomial.map φ) := by
    simp [evalItems, items]
  refine ⟨roots, ?_⟩
  have hreidx := ht.reindex (Fin.cast (by rw [heval_eq])) (fun idx => by simp [heval_eq])
  dsimp only [compilePolyList, SignTableCompiler.reindexMap]
  simp only [List.map_map] at hreidx ⊢
  exact hreidx

end ParametricCompilerProofs

end ParametricCompiler

/-! ## Section 4: First-Order Quantifier Elimination and Tarski Transfer (`OrderedRingFormula`) -/

section FirstOrderQE

universe u u₁ u₂

/-- Evaluate `p : MvPolynomial (Fin n) ℤ` in any commutative ring `R` at `a : Fin n → R`. -/
noncomputable def mvEvalInt {R : Type u} [CommRing R] {n : ℕ}
    (a : Fin n → R) : MvPolynomial (Fin n) ℤ →+* R :=
  MvPolynomial.eval₂Hom (Int.castRingHom R) a

theorem mvEvalInt_finSuccEquiv {R : Type u} [CommRing R] {n : ℕ}
    (a : Fin n → R) (x : R) (p : MvPolynomial (Fin (n + 1)) ℤ) :
    mvEvalInt (Fin.cons x a) p =
      ((MvPolynomial.finSuccEquiv ℤ n p).map (mvEvalInt a)).eval x := by
  let lhs : MvPolynomial (Fin (n + 1)) ℤ →+* R := mvEvalInt (Fin.cons x a)
  let rhs : MvPolynomial (Fin (n + 1)) ℤ →+* R :=
    (Polynomial.evalRingHom x).comp
      ((Polynomial.mapRingHom (mvEvalInt a)).comp
        (MvPolynomial.finSuccEquiv ℤ n).toRingEquiv.toRingHom)
  change lhs p = rhs p
  suffices lhs = rhs by rw [this]
  apply MvPolynomial.ringHom_ext
  · intro z
    dsimp only [lhs, rhs, mvEvalInt]
    simp
  · intro i
    refine Fin.cases ?_ ?_ i
    · dsimp only [lhs, rhs, mvEvalInt]
      simp [MvPolynomial.finSuccEquiv_X_zero]
    · intro j
      dsimp only [lhs, rhs, mvEvalInt]
      simp [MvPolynomial.finSuccEquiv_X_succ]

/-- A quantifier-free predicate in `n` variables over `{0, 1, +, -, *, =, <}` with
`ℤ`-coefficients, represented as a finite polynomial tuple and a Boolean sign lookup table. -/
structure QFPred (n : ℕ) where
  polys : List (MvPolynomial (Fin n) ℤ)
  evalBool : (Fin polys.length → SignType) → Bool

/-- Satisfaction of `P : QFPred n` in an ordered field `R` at `a : Fin n → R`. -/
def QFPred.Holds (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {n : ℕ} (P : QFPred n) (a : Fin n → R) : Prop :=
  P.evalBool (evalParamSigns (mvEvalInt a) P.polys) = true

def QFPred.tru (n : ℕ) : QFPred n := ⟨[], fun _ => true⟩

def QFPred.fls (n : ℕ) : QFPred n := ⟨[], fun _ => false⟩

def QFPred.ofEqZero {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : QFPred n :=
  ⟨[p], fun σ => σ 0 == 0⟩

def QFPred.ofPos {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : QFPred n :=
  ⟨[p], fun σ => σ 0 == 1⟩

def QFPred.not {n : ℕ} (P : QFPred n) : QFPred n :=
  ⟨P.polys, fun σ => !P.evalBool σ⟩

def QFPred.and {n : ℕ} (P Q : QFPred n) : QFPred n where
  polys := P.polys ++ Q.polys
  evalBool σ :=
    P.evalBool (fun i => σ (Fin.cast List.length_append.symm (Fin.castAdd Q.polys.length i))) &&
      Q.evalBool (fun j => σ (Fin.cast List.length_append.symm (Fin.natAdd P.polys.length j)))

def QFPred.or {n : ℕ} (P Q : QFPred n) : QFPred n where
  polys := P.polys ++ Q.polys
  evalBool σ :=
    P.evalBool (fun i => σ (Fin.cast List.length_append.symm (Fin.castAdd Q.polys.length i))) ||
      Q.evalBool (fun j => σ (Fin.cast List.length_append.symm (Fin.natAdd P.polys.length j)))

/-- Eliminate one existential quantifier `∃ x₀ : R` from `P : QFPred (n + 1)` via
`compilePolyList`. -/
noncomputable def QFPred.elimExists {n : ℕ} (P : QFPred (n + 1)) : QFPred n :=
  let ps : List ((MvPolynomial (Fin n) ℤ)[X]) :=
    P.polys.map (MvPolynomial.finSuccEquiv ℤ n)
  let C := compilePolyList ps
  { polys := C.params
    evalBool := fun σ =>
      (C.recon σ).any fun col =>
        P.evalBool fun i => col (Fin.cast (by simp [ps]) i) }

section QFPredLemmas

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

@[simp]
theorem QFPred.holds_tru {n : ℕ} (a : Fin n → R) : (QFPred.tru n).Holds R a ↔ True := by
  simp [QFPred.Holds, QFPred.tru]

@[simp]
theorem QFPred.holds_fls {n : ℕ} (a : Fin n → R) : (QFPred.fls n).Holds R a ↔ False := by
  simp [QFPred.Holds, QFPred.fls]

@[simp]
theorem QFPred.holds_ofEqZero {n : ℕ} (p : MvPolynomial (Fin n) ℤ) (a : Fin n → R) :
    (QFPred.ofEqZero p).Holds R a ↔ mvEvalInt a p = 0 := by
  simp [QFPred.Holds, QFPred.ofEqZero, evalParamSigns, sign_eq_zero_iff]

@[simp]
theorem QFPred.holds_ofPos {n : ℕ} (p : MvPolynomial (Fin n) ℤ) (a : Fin n → R) :
    (QFPred.ofPos p).Holds R a ↔ 0 < mvEvalInt a p := by
  simp [QFPred.Holds, QFPred.ofPos, evalParamSigns, sign_eq_one_iff]

@[simp]
theorem QFPred.holds_not {n : ℕ} (P : QFPred n) (a : Fin n → R) :
    P.not.Holds R a ↔ ¬ P.Holds R a := by
  simp [QFPred.Holds, QFPred.not]

@[simp]
theorem QFPred.holds_and {n : ℕ} (P Q : QFPred n) (a : Fin n → R) :
    (P.and Q).Holds R a ↔ P.Holds R a ∧ Q.Holds R a := by
  dsimp only [QFPred.Holds, QFPred.and]
  rw [Bool.and_eq_true]
  have h1 : (fun i : Fin P.polys.length =>
      evalParamSigns (mvEvalInt a) (P.polys ++ Q.polys)
        (Fin.cast List.length_append.symm (Fin.castAdd Q.polys.length i))) =
      evalParamSigns (mvEvalInt a) P.polys := by
    funext i
    dsimp only [evalParamSigns]
    congr 2
    exact List.getElem_append_left i.isLt
  have h2 : (fun j : Fin Q.polys.length =>
      evalParamSigns (mvEvalInt a) (P.polys ++ Q.polys)
        (Fin.cast List.length_append.symm (Fin.natAdd P.polys.length j))) =
      evalParamSigns (mvEvalInt a) Q.polys := by
    funext j
    dsimp only [evalParamSigns]
    congr 2
    change (P.polys ++ Q.polys)[P.polys.length + j.val] = Q.polys[j.val]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega
  rw [h1, h2]

@[simp]
theorem QFPred.holds_or {n : ℕ} (P Q : QFPred n) (a : Fin n → R) :
    (P.or Q).Holds R a ↔ P.Holds R a ∨ Q.Holds R a := by
  dsimp only [QFPred.Holds, QFPred.or]
  rw [Bool.or_eq_true]
  have h1 : (fun i : Fin P.polys.length =>
      evalParamSigns (mvEvalInt a) (P.polys ++ Q.polys)
        (Fin.cast List.length_append.symm (Fin.castAdd Q.polys.length i))) =
      evalParamSigns (mvEvalInt a) P.polys := by
    funext i
    dsimp only [evalParamSigns]
    congr 2
    exact List.getElem_append_left i.isLt
  have h2 : (fun j : Fin Q.polys.length =>
      evalParamSigns (mvEvalInt a) (P.polys ++ Q.polys)
        (Fin.cast List.length_append.symm (Fin.natAdd P.polys.length j))) =
      evalParamSigns (mvEvalInt a) Q.polys := by
    funext j
    dsimp only [evalParamSigns]
    congr 2
    change (P.polys ++ Q.polys)[P.polys.length + j.val] = Q.polys[j.val]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    congr 1; omega
  rw [h1, h2]

/-- **Single-Existential Elimination Theorem over `IsRealClosed`**:
`P.elimExists.Holds R a ↔ ∃ x : R, P.Holds R (Fin.cons x a)`. -/
theorem QFPred.holds_elimExists [IsRealClosed R] {n : ℕ} (P : QFPred (n + 1)) (a : Fin n → R) :
    P.elimExists.Holds R a ↔ ∃ x : R, P.Holds R (Fin.cons x a) := by
  let ps : List ((MvPolynomial (Fin n) ℤ)[X]) :=
    P.polys.map (MvPolynomial.finSuccEquiv ℤ n)
  obtain ⟨roots, ht⟩ := compilePolyList_spec (mvEvalInt a) ps
  dsimp only [QFPred.elimExists, QFPred.Holds]
  let B : (Fin (ps.map (Polynomial.map (mvEvalInt a))).length → SignType) → Bool :=
    fun col => P.evalBool fun i => col (Fin.cast (by simp [ps]) i)
  have hany :
      ((compilePolyList ps).recon
          (evalParamSigns (mvEvalInt a) (compilePolyList ps).params)).any
        (fun col => P.evalBool fun i => col (Fin.cast (by simp [ps]) i)) =
      (((compilePolyList ps).recon
          (evalParamSigns (mvEvalInt a) (compilePolyList ps).params)).map
        fun col idx => col (Fin.cast (by simp) idx)).any B := by
    rw [List.any_map]
    rfl
  rw [hany, ← ht.exists_eval_iff_any B]
  refine ⟨fun ⟨x, hx⟩ => ⟨x, ?_⟩, fun ⟨x, hx⟩ => ⟨x, ?_⟩⟩
  · rw [← hx]
    dsimp only [B]
    congr 1
    funext i
    dsimp only [evalParamSigns]
    rw [mvEvalInt_finSuccEquiv]
    simp [ps]
  · rw [← hx]
    dsimp only [B]
    congr 1
    funext i
    dsimp only [evalParamSigns]
    rw [mvEvalInt_finSuccEquiv]
    simp [ps]

end QFPredLemmas

theorem sign_mvEvalInt_zero
    {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a : Fin 0 → F) (p : MvPolynomial (Fin 0) ℤ) :
    SignType.sign (mvEvalInt a p) = SignType.sign (MvPolynomial.eval Fin.elim0 p) := by
  have hcast : mvEvalInt a p = ((MvPolynomial.eval Fin.elim0 p : ℤ) : F) := by
    let lhs : MvPolynomial (Fin 0) ℤ →+* F := mvEvalInt a
    let rhs : MvPolynomial (Fin 0) ℤ →+* F :=
      (Int.castRingHom F).comp (MvPolynomial.eval Fin.elim0)
    change lhs p = rhs p
    suffices lhs = rhs by rw [this]
    apply MvPolynomial.ringHom_ext
    · intro z; simp [lhs, rhs, mvEvalInt]
    · intro i; exact Fin.elim0 i
  rw [hcast]
  rcases lt_trichotomy (MvPolynomial.eval Fin.elim0 p) 0 with hz | hz | hz
  · rw [sign_neg (Int.cast_lt_zero.mpr hz), sign_neg hz]
  · rw [hz, Int.cast_zero, sign_zero, sign_zero]
  · rw [sign_pos (Int.cast_pos.mpr hz), sign_pos hz]

/-- **Field-Invariance of Closed Quantifier-Free Sentences (`QFPred 0`)**:
A `QFPred 0` holds in an ordered field `R₁` iff it holds in any ordered field `R₂` (without even
requiring `IsRealClosed` for the quantifier-free evaluation). -/
theorem QFPred.holds_zero_iff
    (R₁ : Type u₁) [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁]
    (R₂ : Type u₂) [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂]
    (P : QFPred 0) (a₁ : Fin 0 → R₁) (a₂ : Fin 0 → R₂) :
    P.Holds R₁ a₁ ↔ P.Holds R₂ a₂ := by
  dsimp only [QFPred.Holds]
  suffices evalParamSigns (mvEvalInt a₁) P.polys = evalParamSigns (mvEvalInt a₂) P.polys by
    rw [this]
  funext i
  dsimp only [evalParamSigns]
  rw [sign_mvEvalInt_zero a₁, sign_mvEvalInt_zero a₂]

/-- First-order formulas with `n` free variables in the language of ordered rings with
`ℤ`-coefficients. -/
inductive OrderedRingFormula : ℕ → Type where
  | tru {n : ℕ} : OrderedRingFormula n
  | fls {n : ℕ} : OrderedRingFormula n
  | eqZero {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : OrderedRingFormula n
  | pos {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : OrderedRingFormula n
  | not {n : ℕ} (φ : OrderedRingFormula n) : OrderedRingFormula n
  | and {n : ℕ} (φ ψ : OrderedRingFormula n) : OrderedRingFormula n
  | or {n : ℕ} (φ ψ : OrderedRingFormula n) : OrderedRingFormula n
  | imp {n : ℕ} (φ ψ : OrderedRingFormula n) : OrderedRingFormula n
  | ex {n : ℕ} (φ : OrderedRingFormula (n + 1)) : OrderedRingFormula n
  | all {n : ℕ} (φ : OrderedRingFormula (n + 1)) : OrderedRingFormula n

/-- Standard Tarski first-order satisfaction of `φ : OrderedRingFormula n` in `R` at `a`. -/
def OrderedRingFormula.Holds (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    {n : ℕ} → OrderedRingFormula n → (Fin n → R) → Prop
  | _, .tru, _ => True
  | _, .fls, _ => False
  | _, .eqZero p, a => mvEvalInt a p = 0
  | _, .pos p, a => 0 < mvEvalInt a p
  | _, .not φ, a => ¬ φ.Holds R a
  | _, .and φ ψ, a => φ.Holds R a ∧ ψ.Holds R a
  | _, .or φ ψ, a => φ.Holds R a ∨ ψ.Holds R a
  | _, .imp φ ψ, a => φ.Holds R a → ψ.Holds R a
  | _, .ex φ, a => ∃ x : R, φ.Holds R (Fin.cons x a)
  | _, .all φ, a => ∀ x : R, φ.Holds R (Fin.cons x a)

/-- Full recursive Cohen–Hörmander quantifier elimination for `OrderedRingFormula n`. -/
noncomputable def OrderedRingFormula.eliminateQuantifiers :
    {n : ℕ} → OrderedRingFormula n → QFPred n
  | _, .tru => QFPred.tru _
  | _, .fls => QFPred.fls _
  | _, .eqZero p => QFPred.ofEqZero p
  | _, .pos p => QFPred.ofPos p
  | _, .not φ => φ.eliminateQuantifiers.not
  | _, .and φ ψ => φ.eliminateQuantifiers.and ψ.eliminateQuantifiers
  | _, .or φ ψ => φ.eliminateQuantifiers.or ψ.eliminateQuantifiers
  | _, .imp φ ψ => φ.eliminateQuantifiers.not.or ψ.eliminateQuantifiers
  | _, .ex φ => φ.eliminateQuantifiers.elimExists
  | _, .all φ => φ.eliminateQuantifiers.not.elimExists.not

/-- **Tarski–Seidenberg Quantifier Elimination Theorem for `IsRealClosed`**:
Every first-order formula `φ : OrderedRingFormula n` is uniformly equivalent across all real closed
ordered fields `R` to the quantifier-free predicate `φ.eliminateQuantifiers`. -/
theorem OrderedRingFormula.holds_iff_eliminateQuantifiers
    (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n : ℕ} (φ : OrderedRingFormula n) (a : Fin n → R) :
    φ.Holds R a ↔ φ.eliminateQuantifiers.Holds R a := by
  induction φ with
  | tru => simp [OrderedRingFormula.Holds, OrderedRingFormula.eliminateQuantifiers]
  | fls => simp [OrderedRingFormula.Holds, OrderedRingFormula.eliminateQuantifiers]
  | eqZero p => simp [OrderedRingFormula.Holds, OrderedRingFormula.eliminateQuantifiers]
  | pos p => simp [OrderedRingFormula.Holds, OrderedRingFormula.eliminateQuantifiers]
  | not φ ih =>
    simp [OrderedRingFormula.Holds, OrderedRingFormula.eliminateQuantifiers, ih a]
  | and φ ψ ih₁ ih₂ =>
    simp [OrderedRingFormula.Holds, OrderedRingFormula.eliminateQuantifiers, ih₁ a, ih₂ a]
  | or φ ψ ih₁ ih₂ =>
    simp [OrderedRingFormula.Holds, OrderedRingFormula.eliminateQuantifiers, ih₁ a, ih₂ a]
  | imp φ ψ ih₁ ih₂ =>
    simp only [OrderedRingFormula.Holds, OrderedRingFormula.eliminateQuantifiers,
      QFPred.holds_or, QFPred.holds_not, ← ih₁ a, ← ih₂ a]
    exact imp_iff_not_or
  | ex φ ih =>
    simp only [OrderedRingFormula.Holds, OrderedRingFormula.eliminateQuantifiers,
      QFPred.holds_elimExists]
    exact exists_congr fun x => ih (Fin.cons x a)
  | all φ ih =>
    simp only [OrderedRingFormula.Holds, OrderedRingFormula.eliminateQuantifiers,
      QFPred.holds_not, QFPred.holds_elimExists]
    constructor
    · intro hall ⟨x, hnx⟩
      exact hnx ((ih (Fin.cons x a)).mp (hall x))
    · intro hnex x
      by_contra hnx
      exact hnex ⟨x, fun h => hnx ((ih (Fin.cons x a)).mpr h)⟩

/-- **Completeness of the Theory of Real Closed Ordered Fields (`holds_zero_iff`)**:
Every closed first-order sentence `φ : OrderedRingFormula 0` has identical truth value across all
real closed ordered fields `R₁` (`Type u₁`) and `R₂` (`Type u₂`). -/
theorem OrderedRingFormula.holds_zero_iff
    (R₁ : Type u₁) [Field R₁] [LinearOrder R₁] [IsStrictOrderedRing R₁] [IsRealClosed R₁]
    (R₂ : Type u₂) [Field R₂] [LinearOrder R₂] [IsStrictOrderedRing R₂] [IsRealClosed R₂]
    (φ : OrderedRingFormula 0) (a₁ : Fin 0 → R₁) (a₂ : Fin 0 → R₂) :
    φ.Holds R₁ a₁ ↔ φ.Holds R₂ a₂ := by
  rw [φ.holds_iff_eliminateQuantifiers R₁ a₁, φ.holds_iff_eliminateQuantifiers R₂ a₂]
  exact φ.eliminateQuantifiers.holds_zero_iff R₁ R₂ a₁ a₂

/-- **Tarski's Transfer Principle (`holds_zero_iff_real`)**:
Every closed first-order sentence `φ : OrderedRingFormula 0` holds in a real closed ordered field
`R` if and only if it holds in `ℝ`. -/
theorem OrderedRingFormula.holds_zero_iff_real
    (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (φ : OrderedRingFormula 0) :
    φ.Holds R Fin.elim0 ↔ φ.Holds ℝ Fin.elim0 := by
  have : IsRealClosed ℝ := real_isRealClosed
  exact φ.holds_zero_iff R ℝ Fin.elim0 Fin.elim0

end FirstOrderQE

end TruthMines.Core.FieldTheory.RealClosed
