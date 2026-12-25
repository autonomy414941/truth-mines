module

public import Mathlib.Data.Nat.Pairing
public import TruthMines.Results.PowerSeriesLittlewood.PrefixPolynomialZaremba
public import TruthMines.Results.PowerSeriesLittlewood.HomographySeparation

/-!
# Affirmative Resolution of Adamczewski–Bugeaud (2007) Power-Series Question 2 over Infinite Fields

Given an arbitrary infinite field `k` (of characteristic `0` or `p > 0`) and **any**
badly approximable formal Laurent series `Θ ∈ Bad(k((X⁻¹)))`, we establish the existence of a
noncomputable Cantor-indexed family `Φ : (ℕ → Bool) → LaurentSeries k` (via classical selection
from non-empty Zariski-open Padé loci) of continuum-many witnesses in `Bad(k((X⁻¹)))` such that:

1. For every `η : ℕ → Bool`, `1, Θ, Φ η` are linearly independent over `k[X]`.
2. For every `η : ℕ → Bool`, `(Θ, Φ η)` satisfies the quadratic Littlewood bound
   `liminf_{deg q → ∞} |q|² · ‖q Θ‖ · ‖q (Φ η)‖ < +∞` (with constant `1 / 4`),
   and hence the power-series Littlewood property `inf_{q ≠ 0} |q| · ‖q Θ‖ · ‖q (Φ η)‖ = 0`.
3. Strengthening Question 2, every `Φ η` lies outside the `PGL₂(k(X))` rational-homography orbit of
   `Θ`, and for all `η₁ ≠ η₂`, `Φ η₁` and `Φ η₂` lie in distinct `PGL₂(k(X))` orbits, yielding
   `Cardinal.continuum` pairwise non-homographic classes in `Quotient (polyHomographySetoid k)`.

This resolves **Question 2** of Boris Adamczewski and Yann Bugeaud,
*On the Littlewood conjecture in fields of power series*, in *Probability and Number Theory —
Kanazawa 2005*, Adv. Stud. Pure Math. **49**, Math. Soc. Japan, Tokyo, 2007, pp. 1–20
(`doi:10.2969/aspm/04910001`, `arXiv:math/0511680`, §2, eq. (2.2)), in the affirmative for every
**infinite** base field `k` of arbitrary characteristic (the finite-field case of Question 2
remains open).
-/

@[expose] public section

namespace TruthMines.Results.PowerSeriesLittlewood

section StageConstruction

universe u
variable {k : Type u} [Field k]

private lemma prefixWord_eq_of_getElem {b : ℕ → Polynomial k} :
    ∀ (W : List (Polynomial k)),
      (∀ (i : ℕ) (hi : i < W.length), b i = W[i]) →
        prefixWord b W.length = W := by
  intro W
  induction W using List.reverseRecOn with
  | nil =>
    intro _
    rfl
  | append_singleton W a ih =>
    intro hget
    rw [List.length_append, List.length_singleton, prefixWord_succ]
    have hW : prefixWord b W.length = W := by
      apply ih
      intro i hi
      have hi' : i < (W ++ [a]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [hget i hi', List.getElem_append_left hi]
    have ha : b W.length = a := by
      have hlen : W.length < (W ++ [a]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [hget W.length hlen, List.getElem_append_right (le_refl W.length)]
      simp
    rw [hW, ha]

private lemma isPrefix_of_step {α : Type*} {U : ℕ → List α}
    (hstep : ∀ s, U s <+: U (s + 1)) :
    ∀ {s t : ℕ}, s ≤ t → U s <+: U t := by
  intro s t
  induction t with
  | zero =>
    intro hs
    have : s = 0 := by omega
    subst this
    exact List.prefix_rfl
  | succ t ih =>
    intro hs
    rcases Nat.of_le_succ hs with hle | rfl
    · exact (ih hle).trans (hstep t)
    · exact List.prefix_rfl

private lemma seqOfTower_getElem {α : Type*} {U : ℕ → List α}
    (h_len : ∀ n, n < (U n).length) (hstep : ∀ s, U s <+: U (s + 1))
    {t : ℕ} {W : List α} (hW : W <+: U t) (i : ℕ) (hi : i < W.length) :
    (U i)[i]'(h_len i) = W[i] := by
  rcases hW with ⟨L₁, hWL₁⟩
  have hi_Ut : i < (U t).length := by
    rw [← hWL₁, List.length_append]; omega
  have hW_eq : W[i] = (U t)[i]'hi_Ut := by
    simp only [← hWL₁, List.getElem_append_left hi]
  rw [hW_eq]
  rcases le_total i t with hit | hti
  · rcases isPrefix_of_step hstep hit with ⟨L₂, hUL₂⟩
    simp only [← hUL₂, List.getElem_append_left (h_len i)]
  · rcases isPrefix_of_step hstep hti with ⟨L₂, hUL₂⟩
    simp only [← hUL₂, List.getElem_append_left hi_Ut]

private lemma prefixWord_seqOfTower {U : ℕ → List (Polynomial k)}
    (h_len : ∀ n, n < (U n).length) (hstep : ∀ s, U s <+: U (s + 1))
    {t : ℕ} {W : List (Polynomial k)} (hW : W <+: U t) :
    prefixWord (fun n => (U n)[n]'(h_len n)) W.length = W :=
  prefixWord_eq_of_getElem W (fun i hi => seqOfTower_getElem h_len hstep hW i hi)

private lemma list_sum_le_mul_length :
    ∀ (L : List (Polynomial k)) (M : ℕ),
      (∀ a ∈ L, a.natDegree ≤ M) →
        (L.map Polynomial.natDegree).sum ≤ M * L.length := by
  intro L M
  induction L with
  | nil => intro _; simp
  | cons a tl ih =>
    intro hM
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : a.natDegree ≤ M := hM a (by simp)
    have htl : (tl.map Polynomial.natDegree).sum ≤ M * tl.length :=
      ih (fun x hx => hM x (List.mem_cons_of_mem a hx))
    calc a.natDegree + (tl.map Polynomial.natDegree).sum
        ≤ M + M * tl.length := Nat.add_le_add ha htl
      _ = M * (tl.length + 1) := by ring

private def blockLen (D : ℕ) : ℕ :=
  10 * D + 20

private noncomputable def periodicBlock (k : Type u) [Field k] (bit : Bool) (D : ℕ) :
    List (Polynomial k) :=
  List.ofFn (fun i : Fin (blockLen D) =>
    if bit then xi1Seq (k := k) i.1 else (Polynomial.X : Polynomial k))

private lemma length_periodicBlock (bit : Bool) (D : ℕ) :
    (periodicBlock k bit D).length = blockLen D := by
  simp [periodicBlock]

private lemma periodicBlock_getElem_false (D : ℕ) (i : ℕ) (hi : i < blockLen D) :
    (periodicBlock k false D)[i]'(by rw [length_periodicBlock]; exact hi) = Polynomial.X := by
  simp [periodicBlock]

private lemma periodicBlock_getElem_true (D : ℕ) (i : ℕ) (hi : i < blockLen D) :
    (periodicBlock k true D)[i]'(by rw [length_periodicBlock]; exact hi) = xi1Seq i := by
  simp [periodicBlock]

private lemma periodicBlock_deg_pos (bit : Bool) (D : ℕ) :
    ∀ a ∈ periodicBlock k bit D, 1 ≤ a.natDegree := by
  intro a ha
  simp only [periodicBlock, List.mem_ofFn] at ha
  rcases ha with ⟨i, rfl⟩
  cases bit
  · simp
  · simpa using xi1Seq_deg_pos (k := k) i.1

private lemma xi1Seq_deg_le_two (i : ℕ) : (xi1Seq (k := k) i).natDegree ≤ 2 := by
  dsimp [xi1Seq]
  split_ifs <;> simp

private lemma periodicBlock_deg_le_two (bit : Bool) (D : ℕ) :
    ∀ a ∈ periodicBlock k bit D, a.natDegree ≤ 2 := by
  intro a ha
  simp only [periodicBlock, List.mem_ofFn] at ha
  rcases ha with ⟨i, rfl⟩
  cases bit
  · simp
  · simpa using xi1Seq_deg_le_two (k := k) i.1

private def evenConvIdx (s D : ℕ) : ℕ :=
  4 * (D + 2 * blockLen D) + 2 + s

private noncomputable def evenSyncDeg (Θ : LaurentSeries k) (s D : ℕ) : ℕ :=
  (gaussDen Θ (evenConvIdx s D)).natDegree

private noncomputable def oddConvIdx (Θ : LaurentSeries k) (s D : ℕ) : ℕ :=
  4 * evenSyncDeg Θ s D + 2 + (s + 1)

private noncomputable def stageDeg (Θ : LaurentSeries k) : ℕ → ℕ
  | 0 => 1
  | s + 1 => (s + 1) + (gaussDen Θ (oddConvIdx Θ s (stageDeg Θ s))).natDegree

private lemma stageDeg_ge_succ {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ) :
    ∀ s : ℕ, s + 1 ≤ stageDeg Θ s
  | 0 => le_rfl
  | s + 1 => by
    rcases badlyApprox_gauss_convergents hΘ with ⟨_, _, hgauss⟩
    have hm := (hgauss (oddConvIdx Θ s (stageDeg Θ s))).2.1
    dsimp [stageDeg, oddConvIdx] at hm ⊢
    omega

private structure StageState (Θ : LaurentSeries k) (s : ℕ) where
  word : List (Polynomial k)
  ne_nil : word ≠ []
  len_ge : s + 1 ≤ word.length
  deg_pos : ∀ a ∈ word, 1 ≤ a.natDegree
  deg_le_two : ∀ a ∈ word, a.natDegree ≤ 2
  wordDen_deg : (wordDen word).natDegree = stageDeg Θ s

section StepDefinitions

private noncomputable def stageBlockWord {Θ : LaurentSeries k} {s : ℕ}
    (bit : Bool) (st : StageState Θ s) : List (Polynomial k) :=
  st.word ++ periodicBlock k bit (stageDeg Θ s)

private lemma stageBlockWord_ne_nil {Θ : LaurentSeries k} {s : ℕ}
    (bit : Bool) (st : StageState Θ s) :
    stageBlockWord bit st ≠ [] :=
  List.append_ne_nil_of_left_ne_nil st.ne_nil _

private lemma stageBlockWord_deg_pos {Θ : LaurentSeries k} {s : ℕ}
    (bit : Bool) (st : StageState Θ s) :
    ∀ a ∈ stageBlockWord bit st, 1 ≤ a.natDegree := by
  intro a ha
  rw [stageBlockWord, List.mem_append] at ha
  rcases ha with ha | ha
  · exact st.deg_pos a ha
  · exact periodicBlock_deg_pos bit (stageDeg Θ s) a ha

private lemma stageBlockWord_deg_le_two {Θ : LaurentSeries k} {s : ℕ}
    (bit : Bool) (st : StageState Θ s) :
    ∀ a ∈ stageBlockWord bit st, a.natDegree ≤ 2 := by
  intro a ha
  rw [stageBlockWord, List.mem_append] at ha
  rcases ha with ha | ha
  · exact st.deg_le_two a ha
  · exact periodicBlock_deg_le_two bit (stageDeg Θ s) a ha

private lemma stageBlockWord_wordDen_deg_le {Θ : LaurentSeries k} {s : ℕ}
    (bit : Bool) (st : StageState Θ s) :
    (wordDen (stageBlockWord bit st)).natDegree ≤
      stageDeg Θ s + 2 * blockLen (stageDeg Θ s) := by
  rw [natDegree_wordDen (stageBlockWord_deg_pos bit st), stageBlockWord,
    List.map_append, List.sum_append]
  have hU : (st.word.map Polynomial.natDegree).sum = stageDeg Θ s := by
    rw [← natDegree_wordDen st.deg_pos, st.wordDen_deg]
  have hB : ((periodicBlock k bit (stageDeg Θ s)).map Polynomial.natDegree).sum ≤
      2 * blockLen (stageDeg Θ s) := by
    have hle := list_sum_le_mul_length (periodicBlock k bit (stageDeg Θ s)) 2
      (periodicBlock_deg_le_two bit (stageDeg Θ s))
    rwa [length_periodicBlock] at hle
  omega

variable [Infinite k]

private lemma stageEven_zaremba_exists {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) :
    ∃ (c₁ : k) (V₁ : List (Polynomial k)),
      c₁ ≠ 0 ∧
      V₁.length = (gaussDen Θ (evenConvIdx s (stageDeg Θ s))).natDegree -
        (wordDen (stageBlockWord bit st)).natDegree ∧
      (∀ a ∈ V₁, a.natDegree = 1) ∧
      wordDen (stageBlockWord bit st ++ V₁) =
        Polynomial.C c₁ * gaussDen Θ (evenConvIdx s (stageDeg Θ s)) := by
  apply prefix_constrained_linear_quotients
    (stageBlockWord_ne_nil bit st) (stageBlockWord_deg_pos bit st)
  rcases badlyApprox_gauss_convergents hΘ with ⟨_, _, hgauss⟩
  have hm := (hgauss (evenConvIdx s (stageDeg Θ s))).2.1
  have hUB := stageBlockWord_wordDen_deg_le bit st
  dsimp [evenConvIdx] at hm ⊢
  omega

private noncomputable def stageEvenC {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) : k :=
  Classical.choose (stageEven_zaremba_exists hΘ bit st)

private noncomputable def stageEvenV {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) : List (Polynomial k) :=
  Classical.choose (Classical.choose_spec (stageEven_zaremba_exists hΘ bit st))

private lemma stageEven_spec {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) :
    stageEvenC hΘ bit st ≠ 0 ∧
    (stageEvenV hΘ bit st).length =
      (gaussDen Θ (evenConvIdx s (stageDeg Θ s))).natDegree -
        (wordDen (stageBlockWord bit st)).natDegree ∧
    (∀ a ∈ stageEvenV hΘ bit st, a.natDegree = 1) ∧
    wordDen (stageBlockWord bit st ++ stageEvenV hΘ bit st) =
      Polynomial.C (stageEvenC hΘ bit st) * gaussDen Θ (evenConvIdx s (stageDeg Θ s)) :=
  Classical.choose_spec (Classical.choose_spec (stageEven_zaremba_exists hΘ bit st))

private noncomputable def stageEvenWord {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) : List (Polynomial k) :=
  stageBlockWord bit st ++ stageEvenV hΘ bit st

private lemma stageEvenWord_ne_nil {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) :
    stageEvenWord hΘ bit st ≠ [] :=
  List.append_ne_nil_of_left_ne_nil (stageBlockWord_ne_nil bit st) _

private lemma stageEvenWord_deg_pos {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) :
    ∀ a ∈ stageEvenWord hΘ bit st, 1 ≤ a.natDegree := by
  intro a ha
  rw [stageEvenWord, List.mem_append] at ha
  rcases ha with ha | ha
  · exact stageBlockWord_deg_pos bit st a ha
  · have h1 := (stageEven_spec hΘ bit st).2.2.1 a ha
    omega

private lemma stageEvenWord_deg_le_two {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) :
    ∀ a ∈ stageEvenWord hΘ bit st, a.natDegree ≤ 2 := by
  intro a ha
  rw [stageEvenWord, List.mem_append] at ha
  rcases ha with ha | ha
  · exact stageBlockWord_deg_le_two bit st a ha
  · have h1 := (stageEven_spec hΘ bit st).2.2.1 a ha
    omega

private lemma stageEvenWord_wordDen_deg {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) :
    (wordDen (stageEvenWord hΘ bit st)).natDegree = evenSyncDeg Θ s (stageDeg Θ s) := by
  rcases stageEven_spec hΘ bit st with ⟨hc, _, _, hden⟩
  rcases badlyApprox_gauss_convergents hΘ with ⟨_, _, hgauss⟩
  have hq_ne := (hgauss (evenConvIdx s (stageDeg Θ s))).1
  have hC_ne : (Polynomial.C (stageEvenC hΘ bit st) : Polynomial k) ≠ 0 :=
    Polynomial.C_ne_zero.mpr hc
  rw [stageEvenWord, hden, Polynomial.natDegree_mul hC_ne hq_ne, Polynomial.natDegree_C,
    zero_add, evenSyncDeg]

omit [Infinite k] in
private lemma stageOdd_target_deg {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    (s D : ℕ) :
    ((Polynomial.X : Polynomial k) ^ (s + 1) * gaussDen Θ (oddConvIdx Θ s D)).natDegree =
      (s + 1) + (gaussDen Θ (oddConvIdx Θ s D)).natDegree := by
  rcases badlyApprox_gauss_convergents hΘ with ⟨_, _, hgauss⟩
  have hq_ne := (hgauss (oddConvIdx Θ s D)).1
  have hX_ne : (Polynomial.X : Polynomial k) ^ (s + 1) ≠ 0 :=
    pow_ne_zero (s + 1) Polynomial.X_ne_zero
  rw [Polynomial.natDegree_mul hX_ne hq_ne, Polynomial.natDegree_X_pow]

private lemma stageOdd_zaremba_exists {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) :
    ∃ (c₂ : k) (V₂ : List (Polynomial k)),
      c₂ ≠ 0 ∧
      V₂.length =
        ((Polynomial.X : Polynomial k) ^ (s + 1) *
          gaussDen Θ (oddConvIdx Θ s (stageDeg Θ s))).natDegree -
          (wordDen (stageEvenWord hΘ bit st)).natDegree ∧
      (∀ a ∈ V₂, a.natDegree = 1) ∧
      wordDen (stageEvenWord hΘ bit st ++ V₂) =
        Polynomial.C c₂ * ((Polynomial.X : Polynomial k) ^ (s + 1) *
          gaussDen Θ (oddConvIdx Θ s (stageDeg Θ s))) := by
  apply prefix_constrained_linear_quotients
    (stageEvenWord_ne_nil hΘ bit st) (stageEvenWord_deg_pos hΘ bit st)
  rw [stageEvenWord_wordDen_deg hΘ bit st, stageOdd_target_deg hΘ s (stageDeg Θ s)]
  rcases badlyApprox_gauss_convergents hΘ with ⟨_, _, hgauss⟩
  have hm := (hgauss (oddConvIdx Θ s (stageDeg Θ s))).2.1
  dsimp [oddConvIdx] at hm ⊢
  omega

private noncomputable def stageOddC {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) : k :=
  Classical.choose (stageOdd_zaremba_exists hΘ bit st)

private noncomputable def stageOddV {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) : List (Polynomial k) :=
  Classical.choose (Classical.choose_spec (stageOdd_zaremba_exists hΘ bit st))

private lemma stageOdd_spec {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) :
    stageOddC hΘ bit st ≠ 0 ∧
    (stageOddV hΘ bit st).length =
      ((Polynomial.X : Polynomial k) ^ (s + 1) *
        gaussDen Θ (oddConvIdx Θ s (stageDeg Θ s))).natDegree -
        (wordDen (stageEvenWord hΘ bit st)).natDegree ∧
    (∀ a ∈ stageOddV hΘ bit st, a.natDegree = 1) ∧
    wordDen (stageEvenWord hΘ bit st ++ stageOddV hΘ bit st) =
      Polynomial.C (stageOddC hΘ bit st) *
        ((Polynomial.X : Polynomial k) ^ (s + 1) *
          gaussDen Θ (oddConvIdx Θ s (stageDeg Θ s))) :=
  Classical.choose_spec (Classical.choose_spec (stageOdd_zaremba_exists hΘ bit st))

private noncomputable def nextStageState {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    {s : ℕ} (bit : Bool) (st : StageState Θ s) : StageState Θ (s + 1) where
  word := stageEvenWord hΘ bit st ++ stageOddV hΘ bit st
  ne_nil := List.append_ne_nil_of_left_ne_nil (stageEvenWord_ne_nil hΘ bit st) _
  len_ge := by
    have h1 := st.len_ge
    simp only [stageEvenWord, stageBlockWord, List.length_append, length_periodicBlock, blockLen]
    omega
  deg_pos := by
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · exact stageEvenWord_deg_pos hΘ bit st a ha
    · have h1 := (stageOdd_spec hΘ bit st).2.2.1 a ha
      omega
  deg_le_two := by
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · exact stageEvenWord_deg_le_two hΘ bit st a ha
    · have h1 := (stageOdd_spec hΘ bit st).2.2.1 a ha
      omega
  wordDen_deg := by
    rcases stageOdd_spec hΘ bit st with ⟨hc, _, _, hden⟩
    rcases badlyApprox_gauss_convergents hΘ with ⟨_, _, hgauss⟩
    have hq_ne := (hgauss (oddConvIdx Θ s (stageDeg Θ s))).1
    have hX_ne : (Polynomial.X : Polynomial k) ^ (s + 1) ≠ 0 :=
      pow_ne_zero (s + 1) Polynomial.X_ne_zero
    have hC_ne : (Polynomial.C (stageOddC hΘ bit st) : Polynomial k) ≠ 0 :=
      Polynomial.C_ne_zero.mpr hc
    rw [hden, Polynomial.natDegree_mul hC_ne (mul_ne_zero hX_ne hq_ne),
      Polynomial.natDegree_C, zero_add, stageOdd_target_deg hΘ s (stageDeg Θ s), stageDeg]

private noncomputable def initStageState (Θ : LaurentSeries k) : StageState Θ 0 where
  word := [Polynomial.X]
  ne_nil := by simp
  len_ge := by simp
  deg_pos := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    simp
  deg_le_two := by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    simp
  wordDen_deg := by
    have hmat : wordDen ([Polynomial.X] : List (Polynomial k)) = Polynomial.X := by
      simp [wordDen, polyWordMat, polyCFMat]
    rw [hmat, Polynomial.natDegree_X, stageDeg]

private noncomputable def stageTower {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    (ω : ℕ → Bool) : ∀ s : ℕ, StageState Θ s
  | 0 => initStageState Θ
  | s + 1 => nextStageState hΘ (ω (Nat.unpair s).1) (stageTower hΘ ω s)

private lemma stageTower_prefix {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    (ω : ℕ → Bool) (s : ℕ) :
    (stageTower hΘ ω s).word <+: (stageTower hΘ ω (s + 1)).word := by
  dsimp [stageTower, nextStageState, stageEvenWord, stageBlockWord]
  rw [List.append_assoc, List.append_assoc]
  exact ⟨_, rfl⟩

private lemma stageBlockWord_prefix {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    (ω : ℕ → Bool) (s : ℕ) :
    stageBlockWord (ω (Nat.unpair s).1) (stageTower hΘ ω s) <+:
      (stageTower hΘ ω (s + 1)).word := by
  dsimp [stageTower, nextStageState, stageEvenWord]
  rw [List.append_assoc]
  exact ⟨_, rfl⟩

private lemma stageEvenWord_prefix {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    (ω : ℕ → Bool) (s : ℕ) :
    stageEvenWord hΘ (ω (Nat.unpair s).1) (stageTower hΘ ω s) <+:
      (stageTower hΘ ω (s + 1)).word := by
  dsimp [stageTower, nextStageState]
  exact ⟨_, rfl⟩

private lemma stageTower_lt_length {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    (ω : ℕ → Bool) (n : ℕ) :
    n < ((stageTower hΘ ω n).word).length := by
  have h := (stageTower hΘ ω n).len_ge
  omega

private noncomputable def rawSeq {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    (ω : ℕ → Bool) (n : ℕ) : Polynomial k :=
  ((stageTower hΘ ω n).word)[n]'(stageTower_lt_length hΘ ω n)

private noncomputable def rawWitness {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    (ω : ℕ → Bool) : LaurentSeries k :=
  evalPolyCF (rawSeq hΘ ω)

private lemma rawSeq_deg_pos {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    (ω : ℕ → Bool) (n : ℕ) :
    1 ≤ (rawSeq hΘ ω n).natDegree :=
  (stageTower hΘ ω n).deg_pos _ (List.getElem_mem _)

private lemma rawSeq_deg_le_two {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    (ω : ℕ → Bool) (n : ℕ) :
    (rawSeq hΘ ω n).natDegree ≤ 2 :=
  (stageTower hΘ ω n).deg_le_two _ (List.getElem_mem _)

private lemma rawWitness_isBadlyApprox {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    (ω : ℕ → Bool) :
    IsBadlyApproxSeries (rawWitness hΘ ω) :=
  (isBadlyApproxSeries_evalPolyCF (rawSeq_deg_pos hΘ ω) (rawSeq_deg_le_two hΘ ω)).2

private lemma rawWitness_quadraticBounded {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    (ω : ℕ → Bool) :
    QuadraticLittlewoodSeriesBounded Θ (rawWitness hΘ ω) := by
  refine ⟨1 / 4, by norm_num, fun D₀ => ?_⟩
  let s := D₀
  let bit := ω (Nat.unpair s).1
  let st := stageTower hΘ ω s
  let W₁ := stageEvenWord hΘ bit st
  let N₁ := W₁.length
  let m₁ := evenConvIdx s (stageDeg Θ s)
  let c₁ := stageEvenC hΘ bit st
  have hpref : prefixWord (rawSeq hΘ ω) N₁ = W₁ :=
    prefixWord_seqOfTower (stageTower_lt_length hΘ ω) (stageTower_prefix hΘ ω)
      (stageEvenWord_prefix hΘ ω s)
  rcases stageEven_spec hΘ bit st with ⟨hc₁, _, _, hW₁_den⟩
  rcases badlyApprox_gauss_convergents hΘ with ⟨_, _, hgauss⟩
  rcases hgauss m₁ with ⟨hqm₁_ne, hqm₁_deg_ge, hqm₁_step, ha_pos, _, _, hdist_Θ⟩
  have hqm₁_succ_ne : gaussDen Θ (m₁ + 1) ≠ 0 := (hgauss (m₁ + 1)).1
  let Q₁ : Polynomial k := wordDen W₁
  have hQ₁_eq : Q₁ = Polynomial.C c₁ * gaussDen Θ m₁ := hW₁_den
  have hC₁_ne : (Polynomial.C c₁ : Polynomial k) ≠ 0 := Polynomial.C_ne_zero.mpr hc₁
  have hQ₁_ne : Q₁ ≠ 0 := by rw [hQ₁_eq]; exact mul_ne_zero hC₁_ne hqm₁_ne
  have hQ₁_deg : Q₁.natDegree = (gaussDen Θ m₁).natDegree := by
    rw [hQ₁_eq, Polynomial.natDegree_mul hC₁_ne hqm₁_ne, Polynomial.natDegree_C, zero_add]
  have hD₀_le : D₀ ≤ Q₁.natDegree := by
    rw [hQ₁_deg]
    have : s ≤ m₁ := by dsimp [m₁, evenConvIdx]; omega
    omega
  refine ⟨Q₁, hQ₁_ne, hD₀_le, ?_⟩
  have hQ₁_norm : laurentNorm (polyToLaurent Q₁) = (2 : ℝ) ^ Q₁.natDegree :=
    laurentNorm_polyToLaurent hQ₁_ne
  have hQ₁_norm_pos : 0 < laurentNorm (polyToLaurent Q₁) :=
    laurentNorm_pos_of_ne_zero ((polyToLaurent_eq_zero_iff Q₁).not.mpr hQ₁_ne)
  -- Upper bound on `distToPoly (Q₁ * Θ)`
  have hdist_Q₁_Θ :
      distToPoly (polyToLaurent Q₁ * Θ) ≤ 1 / (2 * laurentNorm (polyToLaurent Q₁)) := by
    have hmul_eq : polyToLaurent Q₁ * Θ =
        polyToLaurent (Polynomial.C c₁) * (polyToLaurent (gaussDen Θ m₁) * Θ) := by
      rw [hQ₁_eq, map_mul, mul_assoc]
    have hC₁_norm : laurentNorm (polyToLaurent (Polynomial.C c₁)) = 1 := by
      rw [laurentNorm_polyToLaurent hC₁_ne, Polynomial.natDegree_C, pow_zero]
    calc distToPoly (polyToLaurent Q₁ * Θ)
        ≤ laurentNorm (polyToLaurent (Polynomial.C c₁)) *
            distToPoly (polyToLaurent (gaussDen Θ m₁) * Θ) := by
          rw [hmul_eq]
          exact distToPoly_poly_mul_le (Polynomial.C c₁) _
      _ = 1 / laurentNorm (polyToLaurent (gaussDen Θ (m₁ + 1))) := by
          rw [hC₁_norm, one_mul, hdist_Θ]
      _ ≤ 1 / (2 * laurentNorm (polyToLaurent Q₁)) := by
          apply one_div_le_one_div_of_le (by positivity)
          rw [laurentNorm_polyToLaurent hqm₁_succ_ne, hQ₁_norm, hqm₁_step, ← hQ₁_deg]
          have h1 : Q₁.natDegree + 1 ≤ Q₁.natDegree + (gaussQuot Θ (m₁ + 1)).natDegree := by
            omega
          calc 2 * (2 : ℝ) ^ Q₁.natDegree
              = (2 : ℝ) ^ (Q₁.natDegree + 1) := by ring
            _ ≤ (2 : ℝ) ^ (Q₁.natDegree + (gaussQuot Θ (m₁ + 1)).natDegree) :=
                pow_le_pow_right₀ (by norm_num) h1
  -- Upper bound on `distToPoly (Q₁ * Φ)`
  have hdist_Q₁_Φ :
      distToPoly (polyToLaurent Q₁ * rawWitness hΘ ω) ≤
        1 / (2 * laurentNorm (polyToLaurent Q₁)) := by
    have hQ₁_pref : Q₁ = wordDen (prefixWord (rawSeq hΘ ω) N₁) := by rw [hpref]
    rw [hQ₁_pref, rawWitness, distToPoly_wordDen_mul_evalPolyCF (rawSeq_deg_pos hΘ ω) N₁,
      ← hQ₁_pref]
    apply one_div_le_one_div_of_le (by positivity)
    have hnext_ne : wordDen (prefixWord (rawSeq hΘ ω) (N₁ + 1)) ≠ 0 :=
      wordDen_ne_zero (mem_prefixWord_deg (rawSeq_deg_pos hΘ ω) (N₁ + 1))
    rw [laurentNorm_polyToLaurent hnext_ne, hQ₁_norm]
    have hdeg_next :
        Q₁.natDegree + 1 ≤ (wordDen (prefixWord (rawSeq hΘ ω) (N₁ + 1))).natDegree := by
      rw [natDegree_wordDen_prefixWord_succ (rawSeq_deg_pos hΘ ω) N₁, hpref]
      have hb_pos := rawSeq_deg_pos hΘ ω N₁
      dsimp [Q₁]
      omega
    calc 2 * (2 : ℝ) ^ Q₁.natDegree
        = (2 : ℝ) ^ (Q₁.natDegree + 1) := by ring
      _ ≤ (2 : ℝ) ^ (wordDen (prefixWord (rawSeq hΘ ω) (N₁ + 1))).natDegree :=
          pow_le_pow_right₀ (by norm_num) hdeg_next
  -- Combine both bounds
  have hprod :
      (laurentNorm (polyToLaurent Q₁)) ^ 2 *
        distToPoly (polyToLaurent Q₁ * Θ) *
        distToPoly (polyToLaurent Q₁ * rawWitness hΘ ω) ≤
      (laurentNorm (polyToLaurent Q₁)) ^ 2 *
        (1 / (2 * laurentNorm (polyToLaurent Q₁))) *
        (1 / (2 * laurentNorm (polyToLaurent Q₁))) := by
    have hm1 :
        (laurentNorm (polyToLaurent Q₁)) ^ 2 * distToPoly (polyToLaurent Q₁ * Θ) ≤
          (laurentNorm (polyToLaurent Q₁)) ^ 2 * (1 / (2 * laurentNorm (polyToLaurent Q₁))) :=
      mul_le_mul_of_nonneg_left hdist_Q₁_Θ (sq_nonneg _)
    exact mul_le_mul hm1 hdist_Q₁_Φ (distToPoly_nonneg _) (by positivity)
  have hcancel :
      (laurentNorm (polyToLaurent Q₁)) ^ 2 *
        (1 / (2 * laurentNorm (polyToLaurent Q₁))) *
        (1 / (2 * laurentNorm (polyToLaurent Q₁))) = 1 / 4 := by
    have hne : laurentNorm (polyToLaurent Q₁) ≠ 0 := hQ₁_norm_pos.ne'
    field_simp [hne]
    ring
  rwa [hcancel] at hprod

private lemma rawWitness_linearlyIndependent {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ)
    (ω : ℕ → Bool) :
    ArePolyLinearlyIndependent Θ (rawWitness hΘ ω) := by
  intro A B G hrel
  have hΘ_irr : IsIrrationalSeries Θ := isIrrationalSeries_of_isBadlyApprox hΘ
  by_cases hB : B = 0
  · subst hB
    simp only [map_zero, zero_mul, add_zero] at hrel
    by_cases hA : A = 0
    · subst hA
      simp only [map_zero, zero_mul, zero_add] at hrel
      exact ⟨rfl, rfl, (polyToLaurent_eq_zero_iff G).mp hrel⟩
    · exfalso
      have hAL : polyToLaurent A ≠ 0 := (polyToLaurent_eq_zero_iff A).not.mpr hA
      apply hΘ_irr
      refine ⟨-G, A, hA, ?_⟩
      rw [eq_div_iff hAL, map_neg]
      linear_combination hrel
  · exfalso
    let s : ℕ := max A.natDegree B.natDegree + 1
    let h : ℕ := s + 1
    let bit := ω (Nat.unpair s).1
    let st := stageTower hΘ ω s
    let W₂ := (stageTower hΘ ω (s + 1)).word
    let N₂ := W₂.length
    let m₂ := oddConvIdx Θ s (stageDeg Θ s)
    let c₂ := stageOddC hΘ bit st
    have hpref : prefixWord (rawSeq hΘ ω) N₂ = W₂ :=
      prefixWord_seqOfTower (stageTower_lt_length hΘ ω) (stageTower_prefix hΘ ω) List.prefix_rfl
    rcases stageOdd_spec hΘ bit st with ⟨hc₂, _, _, hOdd_den⟩
    have hW₂_eq : W₂ = stageEvenWord hΘ bit st ++ stageOddV hΘ bit st := rfl
    let Q₂ : Polynomial k := wordDen (prefixWord (rawSeq hΘ ω) N₂)
    let P₂ : Polynomial k := wordNum (prefixWord (rawSeq hΘ ω) N₂)
    have hQ₂_fac : Q₂ = Polynomial.C c₂ * ((Polynomial.X : Polynomial k) ^ h * gaussDen Θ m₂) := by
      dsimp [Q₂, h]
      rw [hpref, hW₂_eq]
      exact hOdd_den
    rcases badlyApprox_gauss_convergents hΘ with ⟨_, _, hgauss⟩
    rcases hgauss m₂ with ⟨hqm₂_ne, hqm₂_deg_ge, hqm₂_step, ha₂_pos, _, hrem_Θ, _⟩
    have hqm₂_succ_ne : gaussDen Θ (m₂ + 1) ≠ 0 := (hgauss (m₂ + 1)).1
    let R_Θ : LaurentSeries k :=
      polyToLaurent (gaussDen Θ m₂) * Θ - polyToLaurent (gaussNum Θ m₂)
    let R_Φ : LaurentSeries k :=
      polyToLaurent Q₂ * rawWitness hΘ ω - polyToLaurent P₂
    let M_poly : Polynomial k :=
      A * Polynomial.C c₂ * (Polynomial.X : Polynomial k) ^ h * gaussNum Θ m₂ +
        B * P₂ + Q₂ * G
    have hM_eq :
        polyToLaurent M_poly =
          -(polyToLaurent (A * Polynomial.C c₂ * (Polynomial.X : Polynomial k) ^ h) * R_Θ +
            polyToLaurent B * R_Φ) := by
      have hQ₂_mul : polyToLaurent Q₂ *
          (polyToLaurent A * Θ + polyToLaurent B * rawWitness hΘ ω + polyToLaurent G) = 0 := by
        rw [hrel, mul_zero]
      have hQ₂L : polyToLaurent Q₂ * polyToLaurent A * Θ =
          polyToLaurent (Polynomial.C c₂) *
            polyToLaurent ((Polynomial.X : Polynomial k) ^ h) *
            polyToLaurent (gaussDen Θ m₂) * polyToLaurent A * Θ := by
        rw [hQ₂_fac, map_mul, map_mul]
        ring
      dsimp [M_poly, R_Θ, R_Φ]
      simp only [map_add, map_mul]
      linear_combination hQ₂_mul - hQ₂L
    -- Bound the `Θ`-remainder term `< 1`
    have hnorm_term1 :
        laurentNorm (polyToLaurent (A * Polynomial.C c₂ * (Polynomial.X : Polynomial k) ^ h) *
          R_Θ) < 1 := by
      by_cases hA : A = 0
      · subst hA
        simp [laurentNorm_zero]
      · have hC₂_ne : (Polynomial.C c₂ : Polynomial k) ≠ 0 := Polynomial.C_ne_zero.mpr hc₂
        have hXh_ne : (Polynomial.X : Polynomial k) ^ h ≠ 0 :=
          pow_ne_zero h Polynomial.X_ne_zero
        have hACX_ne : A * Polynomial.C c₂ * (Polynomial.X : Polynomial k) ^ h ≠ 0 :=
          mul_ne_zero (mul_ne_zero hA hC₂_ne) hXh_ne
        have hACX_deg :
            (A * Polynomial.C c₂ * (Polynomial.X : Polynomial k) ^ h).natDegree =
              A.natDegree + h := by
          rw [Polynomial.natDegree_mul (mul_ne_zero hA hC₂_ne) hXh_ne,
            Polynomial.natDegree_mul hA hC₂_ne, Polynomial.natDegree_C, add_zero,
            Polynomial.natDegree_X_pow]
        rw [laurentNorm_mul, laurentNorm_polyToLaurent hACX_ne, hACX_deg,
          hrem_Θ, laurentNorm_polyToLaurent hqm₂_succ_ne, mul_one_div,
          div_lt_one (by positivity)]
        apply pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
        have hA_lt_s : A.natDegree < s := by
          have : A.natDegree ≤ max A.natDegree B.natDegree := le_max_left _ _
          dsimp [s]; omega
        have hs_le_m₂ : A.natDegree + h < (gaussDen Θ (m₂ + 1)).natDegree := by
          rw [hqm₂_step]
          have hD_ge : s + 1 ≤ stageDeg Θ s := stageDeg_ge_succ hΘ s
          have hD'_ge : s ≤ evenSyncDeg Θ s (stageDeg Θ s) := by
            have hm₁ := (hgauss (evenConvIdx s (stageDeg Θ s))).2.1
            dsimp [evenSyncDeg, evenConvIdx] at hm₁ ⊢
            omega
          dsimp [m₂, oddConvIdx, h] at hqm₂_deg_ge ⊢
          omega
        exact hs_le_m₂
    -- Bound the `Φ`-remainder term `< 1`
    have hnorm_term2 : laurentNorm (polyToLaurent B * R_Φ) < 1 := by
      have hQ₂_ne : Q₂ ≠ 0 :=
        wordDen_ne_zero (mem_prefixWord_deg (rawSeq_deg_pos hΘ ω) N₂)
      have hQ₂_next_ne : wordDen (prefixWord (rawSeq hΘ ω) (N₂ + 1)) ≠ 0 :=
        wordDen_ne_zero (mem_prefixWord_deg (rawSeq_deg_pos hΘ ω) (N₂ + 1))
      have hQ₂L_ne : polyToLaurent Q₂ ≠ 0 := (polyToLaurent_eq_zero_iff Q₂).not.mpr hQ₂_ne
      have hR_Φ_eq : R_Φ =
          polyToLaurent Q₂ * (rawWitness hΘ ω - convApprox (rawSeq hΘ ω) N₂) := by
        dsimp [R_Φ, Q₂, P₂, rawWitness]
        rw [convApprox, mul_sub, mul_div_cancel₀ _ hQ₂L_ne]
      have hR_Φ_norm :
          laurentNorm R_Φ =
            1 / laurentNorm (polyToLaurent (wordDen (prefixWord (rawSeq hΘ ω) (N₂ + 1)))) := by
        rw [hR_Φ_eq, laurentNorm_mul, rawWitness,
          laurentNorm_evalPolyCF_sub_convApprox (rawSeq_deg_pos hΘ ω) N₂]
        have h1 : laurentNorm (polyToLaurent Q₂) ≠ 0 :=
          (laurentNorm_pos_of_ne_zero hQ₂L_ne).ne'
        have h2 : laurentNorm (polyToLaurent (wordDen (prefixWord (rawSeq hΘ ω) (N₂ + 1)))) ≠ 0 :=
          (laurentNorm_pos_of_ne_zero ((polyToLaurent_eq_zero_iff _).not.mpr hQ₂_next_ne)).ne'
        dsimp [Q₂] at h1 ⊢
        field_simp [h1, h2]
      rw [laurentNorm_mul, laurentNorm_polyToLaurent hB, hR_Φ_norm,
        laurentNorm_polyToLaurent hQ₂_next_ne, mul_one_div, div_lt_one (by positivity)]
      apply pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
      have hB_lt_h : B.natDegree < h := by
        have : B.natDegree ≤ max A.natDegree B.natDegree := le_max_right _ _
        dsimp [h, s]; omega
      have hnext_deg :
          h < (wordDen (prefixWord (rawSeq hΘ ω) (N₂ + 1))).natDegree := by
        rw [natDegree_wordDen_prefixWord_succ (rawSeq_deg_pos hΘ ω) N₂, hpref]
        have hW₂_deg : (wordDen W₂).natDegree = stageDeg Θ (s + 1) :=
          (stageTower hΘ ω (s + 1)).wordDen_deg
        have hb_pos := rawSeq_deg_pos hΘ ω N₂
        rw [hW₂_deg]
        dsimp [stageDeg, h]
        omega
      omega
    -- Ultrametric integrality forces `M_poly = 0`
    have hM_norm_lt1 : laurentNorm (polyToLaurent M_poly) < 1 := by
      rw [hM_eq, laurentNorm_neg]
      exact lt_of_le_of_lt (laurentNorm_add_le _ _) (max_lt hnorm_term1 hnorm_term2)
    have hM_zero : M_poly = 0 := by
      by_contra hM_ne
      have hge1 := laurentNorm_polyToLaurent_ge_one hM_ne
      linarith
    -- Polynomial divisibility by `X ^ h` contradicts `B ≠ 0` and `B.natDegree < h`
    have hdvd_Q₂ : (Polynomial.X : Polynomial k) ^ h ∣ Q₂ := by
      refine ⟨Polynomial.C c₂ * gaussDen Θ m₂, ?_⟩
      rw [hQ₂_fac]; ring
    have hdvd_BP₂ : (Polynomial.X : Polynomial k) ^ h ∣ B * P₂ := by
      refine ⟨-(A * Polynomial.C c₂ * gaussNum Θ m₂ +
        Polynomial.C c₂ * gaussDen Θ m₂ * G), ?_⟩
      dsimp [M_poly] at hM_zero
      rw [hQ₂_fac] at hM_zero
      linear_combination hM_zero
    rcases isCoprime_wordDen_wordNum (prefixWord (rawSeq hΘ ω) N₂) with ⟨u, v, huv⟩
    have hB_bezout : B = (B * u) * Q₂ + v * (B * P₂) := by
      dsimp [Q₂, P₂]
      calc B = B * 1 := (mul_one B).symm
        _ = B * (u * wordDen (prefixWord (rawSeq hΘ ω) N₂) +
              v * wordNum (prefixWord (rawSeq hΘ ω) N₂)) := by rw [huv]
        _ = (B * u) * wordDen (prefixWord (rawSeq hΘ ω) N₂) +
              v * (B * wordNum (prefixWord (rawSeq hΘ ω) N₂)) := by ring
    have hdvd_B : (Polynomial.X : Polynomial k) ^ h ∣ B := by
      rw [hB_bezout]
      exact dvd_add (dvd_mul_of_dvd_right hdvd_Q₂ (B * u))
        (dvd_mul_of_dvd_right hdvd_BP₂ v)
    rcases hdvd_B with ⟨K_poly, hBK⟩
    have hK_ne : K_poly ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hBK
      exact hB hBK
    have hXh_ne : (Polynomial.X : Polynomial k) ^ h ≠ 0 :=
      pow_ne_zero h Polynomial.X_ne_zero
    have hB_deg_ge : h ≤ B.natDegree := by
      rw [hBK, Polynomial.natDegree_mul hXh_ne hK_ne, Polynomial.natDegree_X_pow]
      omega
    have hB_lt_h : B.natDegree < h := by
      have : B.natDegree ≤ max A.natDegree B.natDegree := le_max_right _ _
      dsimp [h, s]; omega
    omega

private lemma rawWitness_not_homographic_of_bit_false_true {Θ : LaurentSeries k}
    (hΘ : IsBadlyApproxSeries Θ) {ω₁ ω₂ : ℕ → Bool} {j₀ : ℕ}
    (h₁ : ω₁ j₀ = false) (h₂ : ω₂ j₀ = true) :
    ¬ ArePolyHomographic (rawWitness hΘ ω₁) (rawWitness hΘ ω₂) := by
  apply homography_separation_of_periodic_blocks (rawSeq_deg_pos hΘ ω₁) (rawSeq_deg_pos hΘ ω₂)
  intro D₀
  let s : ℕ := Nat.pair j₀ D₀
  have hunpair : (Nat.unpair s).1 = j₀ := by
    dsimp [s]
    rw [Nat.unpair_pair]
  let D : ℕ := stageDeg Θ s
  let st₁ := stageTower hΘ ω₁ s
  let st₂ := stageTower hΘ ω₂ s
  let n₁ : ℕ := st₁.word.length
  let n₂ : ℕ := st₂.word.length
  refine ⟨n₁, n₂, D, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : D₀ ≤ s := Nat.right_le_pair j₀ D₀
    have h2 : s + 1 ≤ D := stageDeg_ge_succ hΘ s
    omega
  · have hpref₁ : prefixWord (rawSeq hΘ ω₁) n₁ = st₁.word :=
      prefixWord_seqOfTower (stageTower_lt_length hΘ ω₁) (stageTower_prefix hΘ ω₁)
        (stageTower_prefix hΘ ω₁ s)
    rw [hpref₁, st₁.wordDen_deg]
  · have hpref₂ : prefixWord (rawSeq hΘ ω₂) n₂ = st₂.word :=
      prefixWord_seqOfTower (stageTower_lt_length hΘ ω₂) (stageTower_prefix hΘ ω₂)
        (stageTower_prefix hΘ ω₂ s)
    rw [hpref₂, st₂.wordDen_deg]
  · intro i hi
    have hbit₁ : ω₁ (Nat.unpair s).1 = false := by rw [hunpair, h₁]
    have hblk_pref₁ : stageBlockWord (ω₁ (Nat.unpair s).1) st₁ <+:
        (stageTower hΘ ω₁ (s + 1)).word := stageBlockWord_prefix hΘ ω₁ s
    have hi_len : n₁ + i < (stageBlockWord (ω₁ (Nat.unpair s).1) st₁).length := by
      simp only [stageBlockWord, List.length_append, length_periodicBlock, blockLen]
      exact Nat.add_lt_add_left hi n₁
    have hget := seqOfTower_getElem (stageTower_lt_length hΘ ω₁) (stageTower_prefix hΘ ω₁)
      hblk_pref₁ (n₁ + i) hi_len
    change rawSeq hΘ ω₁ (n₁ + i) = _ at hget
    rw [hget]
    simp only [stageBlockWord, n₁, List.getElem_append_right (Nat.le_add_right st₁.word.length i),
      Nat.add_sub_cancel_left, hbit₁]
    exact periodicBlock_getElem_false (k := k) D i hi
  · intro i hi
    have hbit₂ : ω₂ (Nat.unpair s).1 = true := by rw [hunpair, h₂]
    have hblk_pref₂ : stageBlockWord (ω₂ (Nat.unpair s).1) st₂ <+:
        (stageTower hΘ ω₂ (s + 1)).word := stageBlockWord_prefix hΘ ω₂ s
    have hi_len : n₂ + i < (stageBlockWord (ω₂ (Nat.unpair s).1) st₂).length := by
      simp only [stageBlockWord, List.length_append, length_periodicBlock, blockLen]
      exact Nat.add_lt_add_left hi n₂
    have hget := seqOfTower_getElem (stageTower_lt_length hΘ ω₂) (stageTower_prefix hΘ ω₂)
      hblk_pref₂ (n₂ + i) hi_len
    change rawSeq hΘ ω₂ (n₂ + i) = _ at hget
    rw [hget]
    simp only [stageBlockWord, n₂, List.getElem_append_right (Nat.le_add_right st₂.word.length i),
      Nat.add_sub_cancel_left, hbit₂]
    exact periodicBlock_getElem_true (k := k) D i hi

private lemma rawWitness_not_homographic {Θ : LaurentSeries k}
    (hΘ : IsBadlyApproxSeries Θ) {ω₁ ω₂ : ℕ → Bool} (hne : ω₁ ≠ ω₂) :
    ¬ ArePolyHomographic (rawWitness hΘ ω₁) (rawWitness hΘ ω₂) := by
  have hex : ∃ j₀ : ℕ, ω₁ j₀ ≠ ω₂ j₀ := by
    by_contra hall
    simp only [not_exists, Decidable.not_not] at hall
    exact hne (funext hall)
  rcases hex with ⟨j₀, hj⟩
  cases h1 : ω₁ j₀ <;> cases h2 : ω₂ j₀
  · rw [h1, h2] at hj; exact absurd rfl hj
  · exact rawWitness_not_homographic_of_bit_false_true hΘ h1 h2
  · intro hhom
    exact rawWitness_not_homographic_of_bit_false_true hΘ h2 h1 (arePolyHomographic_symm hhom)
  · rw [h1, h2] at hj; exact absurd rfl hj

private def embedHalf (b₀ : Bool) (η : ℕ → Bool) : ℕ → Bool
  | 0 => b₀
  | n + 1 => η n

private lemma embedHalf_injective (b₀ : Bool) : Function.Injective (embedHalf b₀) := by
  intro η₁ η₂ heq
  ext n
  exact congr_fun heq (n + 1)

private lemma embedHalf_ne_across (η₀ η₁ : ℕ → Bool) :
    embedHalf false η₀ ≠ embedHalf true η₁ := by
  intro heq
  have h0 := congr_fun heq 0
  simp [embedHalf] at h0

/-- Continuum-witness strengthening of the affirmative resolution of **Adamczewski–Bugeaud (2007)
Question 2** over infinite fields (`Adv. Stud. Pure Math.` **49** (2007), 1–20, §2, eq. (2.2)):
for every infinite field `k` (of arbitrary characteristic) and every badly approximable Laurent
series `Θ ∈ Bad(k((X⁻¹)))`, there exists a Cantor-indexed family `Φ : (ℕ → Bool) → LaurentSeries k`
(constructed noncomputably via classical selection from Zariski-open Padé loci) of `2 ^ ℵ₀` badly
approximable series, pairwise inequivalent under `PGL₂(k(X))` rational homographies and all outside
the `PGL₂(k(X))` orbit of `Θ`, such that `1, Θ, Φ η` are `k[X]`-linearly independent and
`liminf_{deg q → ∞} |q|² · ‖q Θ‖ · ‖q (Φ η)‖ < +∞` for every `η`. -/
theorem question2_powerSeries_continuum_nonhomographic_aux
    {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ) :
    ∃ Φ : (ℕ → Bool) → LaurentSeries k,
      (∀ η : ℕ → Bool, IsBadlyApproxSeries (Φ η)) ∧
      (∀ η : ℕ → Bool, ArePolyLinearlyIndependent Θ (Φ η)) ∧
      (∀ η : ℕ → Bool, QuadraticLittlewoodSeriesBounded Θ (Φ η)) ∧
      (∀ η : ℕ → Bool, SatisfiesLittlewoodSeries Θ (Φ η)) ∧
      (∀ η : ℕ → Bool, ¬ ArePolyHomographic Θ (Φ η)) ∧
      (∀ η₁ η₂ : ℕ → Bool, η₁ ≠ η₂ → ¬ ArePolyHomographic (Φ η₁) (Φ η₂)) ∧
      Cardinal.mk (Quotient.mk (polyHomographySetoid k) '' Set.range Φ) =
        Cardinal.continuum := by
  classical
  let b_sel : Bool :=
    if ∃ η₀ : ℕ → Bool, ArePolyHomographic Θ (rawWitness hΘ (embedHalf false η₀))
    then true else false
  let Φ : (ℕ → Bool) → LaurentSeries k := fun η => rawWitness hΘ (embedHalf b_sel η)
  have hnot_Θ : ∀ η : ℕ → Bool, ¬ ArePolyHomographic Θ (Φ η) := by
    intro η hhom
    dsimp [Φ, b_sel] at hhom
    split_ifs at hhom with hex
    · rcases hex with ⟨η₀, hhom₀⟩
      exact rawWitness_not_homographic hΘ (embedHalf_ne_across η₀ η)
        (arePolyHomographic_trans (arePolyHomographic_symm hhom₀) hhom)
    · exact hex ⟨η, hhom⟩
  have hnot_pair : ∀ η₁ η₂ : ℕ → Bool, η₁ ≠ η₂ → ¬ ArePolyHomographic (Φ η₁) (Φ η₂) := by
    intro η₁ η₂ hne
    exact rawWitness_not_homographic hΘ (fun heq => hne (embedHalf_injective b_sel heq))
  have hcard :
      Cardinal.mk (Quotient.mk (polyHomographySetoid k) '' Set.range Φ) =
        Cardinal.continuum := by
    rw [← Set.range_comp]
    have hinj : Function.Injective (Quotient.mk (polyHomographySetoid k) ∘ Φ) := by
      intro η₁ η₂ heq
      by_contra hne
      have hrel : ArePolyHomographic (Φ η₁) (Φ η₂) := Quotient.exact heq
      exact hnot_pair η₁ η₂ hne hrel
    have h1 :
        Cardinal.lift.{0, u}
          (Cardinal.mk (Set.range (Quotient.mk (polyHomographySetoid k) ∘ Φ))) =
        Cardinal.lift.{u, 0} (Cardinal.mk (ℕ → Bool)) :=
      Cardinal.mk_range_eq_of_injective hinj
    have h2 : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by simp
    rw [Cardinal.lift_uzero, h2, Cardinal.lift_continuum] at h1
    exact h1
  refine ⟨Φ,
    fun η => rawWitness_isBadlyApprox hΘ (embedHalf b_sel η),
    fun η => rawWitness_linearlyIndependent hΘ (embedHalf b_sel η),
    fun η => rawWitness_quadraticBounded hΘ (embedHalf b_sel η),
    fun η => satisfiesLittlewoodSeries_of_quadraticBounded
      (rawWitness_quadraticBounded hΘ (embedHalf b_sel η)),
    hnot_Θ,
    hnot_pair,
    hcard⟩

/-- Affirmative resolution of **Question 2** of Adamczewski and Bugeaud
(*Adv. Stud. Pure Math.* **49** (2007), 1–20, `arXiv:math/0511680`, §2, eq. (2.2)) over infinite
fields: for every infinite field `k` (of arbitrary characteristic) and every badly approximable
power series `Θ ∈ Bad(k((X⁻¹)))`, there exists `Φ ∈ Bad(k((X⁻¹)))` (additionally outside the
`PGL₂(k(X))` orbit of `Θ`) such that `1, Θ, Φ` are linearly independent over `k[X]` and
`liminf_{deg q → ∞} |q|² · ‖q Θ‖ · ‖q Φ‖ < +∞` (hence `inf_{q ≠ 0} |q| · ‖q Θ‖ · ‖q Φ‖ = 0`). -/
theorem question2_powerSeries_affirmative_aux
    {Θ : LaurentSeries k} (hΘ : IsBadlyApproxSeries Θ) :
    ∃ Φ : LaurentSeries k,
      IsBadlyApproxSeries Φ ∧
      ArePolyLinearlyIndependent Θ Φ ∧
      QuadraticLittlewoodSeriesBounded Θ Φ ∧
      SatisfiesLittlewoodSeries Θ Φ ∧
      ¬ ArePolyHomographic Θ Φ := by
  rcases question2_powerSeries_continuum_nonhomographic_aux hΘ with
    ⟨Φ, hbad, hlin, hquad, hlit, hnotΘ, _, _⟩
  exact ⟨Φ (fun _ => false),
    hbad (fun _ => false),
    hlin (fun _ => false),
    hquad (fun _ => false),
    hlit (fun _ => false),
    hnotΘ (fun _ => false)⟩

end StepDefinitions

end StageConstruction

end TruthMines.Results.PowerSeriesLittlewood
