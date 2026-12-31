module

public import TruthMines.Results.RationalTwists.OffRows

/-!
# Accounting for repeated representations by rational matrices

For bounded extraction factors and any prescribed tolerance, we can
account for all repetitions by a finite list of rational matrices,
with an error of at most the tolerance times the area of the box.
We count the projected first representatives. There is no assumption
of bounded multiplicity on the exceptional set.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms TruthMines.Core.NumberTheory.PowerFree.FiniteCounting
open scoped Classical Topology

noncomputable section

namespace RationalTwists

abbrev Move := Row × Row

def sends (M : Move) (p q : Point) :=
  (q.1 : ℚ) = row M.1 p ∧ (q.2 : ℚ) = row M.2 p

lemma sends_unique {M : Move} {p q r : Point} (h : sends M p q) (h' : sends M p r) : q = r :=
  Prod.ext (Int.cast_injective (h.1.trans h'.1.symm)) (Int.cast_injective (h.2.trans h'.2.symm))

variable {F : ℤ[X]} (f : Pullback F) {n : ℕ}

def unlisted (n y v : ℕ) (S : Finset Move) (H : ℝ) (p : Point) :=
  regular f p ∧ ht p ≤ H ∧ ∃ q : Point, regular f q ∧ ht q ≤ H ∧
    repeatAt F n y v p q ∧ ∀ M ∈ S, ¬sends M p q

theorem pair_approximation (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1)
    (h6 : 6 ≤ n) {y v : ℕ} (hy : 0 < y) (hv : 0 < v) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset Move, ∀ᶠ H : ℝ in atTop, Bound (unlisted f n y v S H) (ε*H^2) := by
  obtain ⟨L,h⟩ := projection f hn hu h6 hy hv
  obtain ⟨P,hP,h₁⟩ := h true
  obtain ⟨Q,hQ,h₂⟩ := h false
  have he' : 0 < ε/3 := by positivity
  obtain ⟨A,hA⟩ := row_approximation hP he'
  obtain ⟨B,hB⟩ := row_approximation hQ he'
  refine ⟨A ×ˢ B,?_⟩
  filter_upwards [hA,hB,eventually_constant (#(square L)) he'] with H ha hb hs
  have hl : Bound (fun p => ht p ≤ L) (ε/3*H^2) := Bound.of_subset (fun _ => mem_square.mpr) hs
  apply (hl.or (ha.or hb)).weaken (by ring_nf; exact le_rfl) |>.mono
  rintro p ⟨hp,hp',q,hq,hq',hr,hm⟩
  rcases le_or_gt (ht p) L with ht'|ht'
  · exact Or.inl ht'
  apply Or.inr
  by_cases h : misses A p q.1
  · exact Or.inl ⟨hp.1.1,hp',q.1,(max_le_iff.mp hq').1,h₁ p q hp hq hr ht',h⟩
  unfold misses at h
  push Not at h
  obtain ⟨a,ha,he⟩ := h
  exact Or.inr ⟨hp.1.1,hp',q.2,(max_le_iff.mp hq').2,h₂ p q hp hq hr ht',
    fun b hb he' => hm (a,b) (mem_product.mpr ⟨ha,hb⟩) ⟨he,he'⟩⟩

def factors (T : ℕ) := Icc 1 T

def missing (n T : ℕ) (S : Finset Move) (H : ℝ) (p : Point) :=
  ∃ y ∈ factors T, ∃ v ∈ factors T, unlisted f n y v S H p

theorem finite_moves (hn : F.natDegree ≤ n) (hu : n ≤ F.natDegree+1) (h6 : 6 ≤ n)
    (T : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset Move, ∀ᶠ H : ℝ in atTop, Bound (missing f n T S H) (ε*H^2) := by
  let r := factors T ×ˢ factors T
  let δ := ε / (#r + 1)
  have hd : 0 < δ := by unfold δ; positivity
  have h (i : ↥r) := pair_approximation f hn hu h6
    (show 0 < i.val.1 from (mem_Icc.mp (mem_product.mp i.2).1).1)
    (show 0 < i.val.2 from (mem_Icc.mp (mem_product.mp i.2).2).1) hd
  choose S hS using h
  let U := r.attach.biUnion S
  refine ⟨U,?_⟩
  filter_upwards [eventually_all.mpr hS] with H hH
  let R (i : ↥r) := unlisted f n i.val.1 i.val.2 (S i) H
  have hb := Bound.uniform (t := r.attach) (R := R) (A := δ*H^2) (fun i _ => hH i)
  apply (hb.weaken ?_).mono
  · rintro p ⟨y,hy,v,hv,hp,ht',q,hq,hq',he,hm⟩
    let i : ↥r := ⟨(y,v),mem_product.mpr ⟨hy,hv⟩⟩
    exact ⟨i,mem_attach _ _,hp,ht',q,hq,hq',he,fun m h => hm m
      (mem_biUnion.mpr ⟨i,mem_attach _ _,h⟩)⟩
  rw [card_attach,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold δ
  field_simp
  linarith

end RationalTwists
