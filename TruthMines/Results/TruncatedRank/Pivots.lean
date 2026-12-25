module

public import TruthMines.Results.TruncatedRank.Threshold
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.StdBasis

/-! Triangularization with a budget attached to each vector of a basis. -/

@[expose] public section


open Finset Module

namespace TruthMines.Results.TruncatedRank
noncomputable section

variable {K J : Type} [Field K] [Fintype J] [LinearOrder J]

private def InRows (s : Finset J) (x : J → K) : Prop := ∀ j ∉ s, x j = 0

def Budget (b : Basis J K (J → K)) (w : J → ℝ) (x : J → K) (c : ℝ) : Prop :=
  ∀ i, b.repr x i ≠ 0 → w i ≤ c

def Leading (j : J) (x : J → K) : Prop := x j ≠ 0 ∧ ∀ k < j, x k = 0

variable {b : Basis J K (J → K)} {w : J → ℝ} {s t : Finset J}
    {v : J → J → K}

private structure Frame (b : Basis J K (J → K)) (w : J → ℝ)
    (s t : Finset J) (v : J → J → K) : Prop where
  rows : ∀ i, InRows s (v i)
  cols : ∀ i ∉ t, v i = 0
  cost : ∀ i, Budget b w (v i) (w i)
  spans : ∀ x, InRows s x → ∑ i, b.repr x i • v i = x

private theorem Frame.pivot (hf : Frame b w s t v) {j : J} (hj : j ∈ s) :
    ∃ i ∈ t, v i j ≠ 0 ∧ ∀ a, v a j ≠ 0 → w i ≤ w a := by
  classical
  have he (a) (ha : v a j ≠ 0) : a ∈ t := by
    by_contra ht
    exact ha (congrFun (hf.cols _ ht) j)
  have hn : ∃ a, v a j ≠ 0 := by
    by_contra! h
    have hu : InRows s (Pi.single j (1 : K)) := by
      intro k hk
      exact Pi.single_eq_of_ne (show k ≠ j by rintro rfl; contradiction) _
    have ht := congrFun (hf.spans _ hu) j
    simp [Finset.sum_apply,h] at ht
  obtain ⟨a,ha⟩ := hn
  obtain ⟨i,hi,hi'⟩ := exists_min_image (univ.filter fun z => v z j ≠ 0) w
    ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have hn' := (mem_filter.mp hi).2
  exact ⟨i,he i hn',hn',fun z hz => hi' z (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩

private def clearRow (j : J) (p : J → K) : (J → K) →ₗ[K] (J → K) where
  toFun x := x - (x j / p j) • p
  map_add' x y := by simp only [Pi.add_apply,add_div,add_smul]; abel
  map_smul' c x := by simp [smul_sub,smul_smul,mul_div_assoc]

private theorem Frame.reduce (hf : Frame b w s t v) {i j : J}
    (hi : v i j ≠ 0) (hmin : ∀ a, v a j ≠ 0 → w i ≤ w a) :
    Frame b w (s.erase j) (t.erase i) (fun a => clearRow j (v i) (v a)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a k hk
    by_cases hkj : k = j
    · simp [clearRow,hkj,hi]
    have hn : k ∉ s := fun h => hk (mem_erase.mpr ⟨hkj,h⟩)
    simp [clearRow,hf.rows a k hn,hf.rows i k hn]
  · intro a ha
    by_cases hai : a = i
    · simp [clearRow,hai,hi]
    rw [hf.cols _ (fun h => ha (mem_erase.mpr ⟨hai,h⟩)),map_zero]
  · intro a k hk
    by_contra! hc
    apply hk
    have hz : b.repr (v a) k = 0 := by
      by_contra hn
      exact hc.not_ge (hf.cost a k hn)
    by_cases hv : v a j = 0
    · simp [clearRow,hv,hz]
    have hz' : b.repr (v i) k = 0 := by
      by_contra hn
      exact hc.not_ge ((hf.cost i k hn).trans (hmin a hv))
    simp [clearRow,hz,hz']
  · intro x hx
    have he := hf.spans x (fun k hk => hx k (fun h => hk (mem_of_mem_erase h)))
    simp only [← map_smul,← map_sum,he]
    simp [clearRow,hx j (notMem_erase _ _)]

private theorem Frame.triangular (hn : ∀ i, 0 ≤ w i) (hf : Frame b w s t v) :
    ∃ (c : J → ℝ) (p : J → J → K), (∑ j ∈ s, c j) ≤ ∑ i ∈ t, w i ∧
      ∀ j ∈ s, 0 ≤ c j ∧ Leading j (p j) ∧ Budget b w (p j) (c j) := by
  induction s using Finset.strongInductionOn generalizing t v with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · exact ⟨0,0,by simpa using sum_nonneg (s := t) fun i _ => hn i,by simp⟩
    let j := s.min' hs
    have hj : j ∈ s := min'_mem s hs
    obtain ⟨i,hi,hij,hmin⟩ := hf.pivot hj
    obtain ⟨c,p,hle,hp⟩ := ih (s.erase j) (erase_ssubset hj) (hf.reduce hij hmin)
    refine ⟨Function.update c j (w i),Function.update p j (v i),?_,?_⟩
    · rw [← add_sum_erase _ _ hj,← add_sum_erase t w hi,Function.update_self]
      exact add_le_add_right ((sum_congr rfl fun k hk =>
        Function.update_of_ne (mem_erase.mp hk).1 _ _).le.trans hle) _
    · intro k hk
      by_cases he : k = j
      · subst k
        rw [Function.update_self,Function.update_self]
        exact ⟨hn i,⟨hij,fun z hz => hf.rows i z (fun h => hz.not_ge (min'_le _ z h))⟩,
          hf.cost i⟩
      rw [Function.update_of_ne he,Function.update_of_ne he]
      exact hp k (mem_erase.mpr ⟨he,hk⟩)

theorem triangular (b : Basis J K (J → K)) (w : J → ℝ) (hn : ∀ i, 0 ≤ w i) :
    ∃ (c : J → ℝ) (p : J → J → K), (∑ j, c j) ≤ ∑ i, w i ∧
      ∀ j, 0 ≤ c j ∧ Leading j (p j) ∧ Budget b w (p j) (c j) := by
  have hf : Frame b w univ univ b := by
    refine ⟨by simp [InRows],by simp,?_,fun x _ => b.sum_repr x⟩
    intro i j hij
    by_cases he : i = j
    · exact he.symm ▸ le_rfl
    simp [he] at hij
  simpa only [mem_univ,forall_const] using hf.triangular hn

end
end TruthMines.Results.TruncatedRank
