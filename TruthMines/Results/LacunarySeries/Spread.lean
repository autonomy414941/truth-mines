module

public import TruthMines.Results.LacunarySeries.Response
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Propagation from isolated sums to all sufficiently small labels

As the cutoff shrinks, the span of the remaining directions stabilizes.
This makes the cutoff uniform over the linear tests arising by fixing
all but one input of any polarized Taylor coefficient. We can replace
successive very small labels independently, including by repeated ones.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open MvPolynomial
open scoped Classical

variable {ι R L : Type} [Fintype ι] [CommRing R] [Field L] [CharZero L]
  {φ : R →+* L} {y : ι → L} {v : ℝ → ι → L} {p : MvPolynomial ι R}
  {B : Multiset ℝ} {E : Set ℝ}

/-- All sufficiently short tails give the same linear tests. -/
def StableAt (E : Set ℝ) (v : ℝ → ι → L) (ε : ℝ) : Prop :=
  ∀ c : ι → L, ∀ δ : ℝ, 0 < δ → (∀ r ∈ E, r < δ → ∑ i, v r i * c i = 0) →
    ∀ r ∈ E, r < ε → ∑ i, v r i * c i = 0

omit [CharZero L] in
theorem exists_stable (E : Set ℝ) (v : ℝ → ι → L) : ∃ ε : ℝ, 0 < ε ∧ StableAt E v ε := by
  let W (b : ℝ) := Submodule.span L (v '' (E ∩ Set.Iio b))
  have hm : Monotone W :=
    fun _ _ hab => Submodule.span_mono
      (Set.image_mono (Set.inter_subset_inter_right _ (Set.Iio_subset_Iio hab)))
  have he : ∃ n : ℕ, ∃ b : ℝ, 0 < b ∧ Module.finrank L (W b) = n :=
    ⟨_, 1, one_pos, rfl⟩
  obtain ⟨b,hb,hb'⟩ := Nat.find_spec he
  refine ⟨b,hb,?_⟩
  intro c δ hδ hc r hr hr'
  have heq : W (min b δ) = W b := by
    refine Submodule.eq_of_le_of_finrank_le (hm (min_le_left _ _)) ?_
    rw [hb']
    exact Nat.find_min' he ⟨_, lt_min hb hδ, rfl⟩
  have hw : v r ∈ W δ :=
    (show W b ≤ W δ by rw [← heq]; exact hm (min_le_right _ _))
      (Submodule.subset_span ⟨r,⟨hr,hr'⟩,rfl⟩)
  have hl : W δ ≤ LinearMap.ker (Fintype.linearCombination L c) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,⟨ha, ha'⟩,rfl⟩
    simpa [LinearMap.mem_ker, Fintype.linearCombination_apply] using hc a ha ha'
  simpa [LinearMap.mem_ker, Fintype.linearCombination_apply] using hl hw

variable {b δ : ℝ}

theorem StableAt.spread (hs : StableAt E v b) (g : DiscreteProfile E) (hδ : 0 < δ)
    {d : ℕ} (T : Multiset ℝ)
    (h : ∀ B : Multiset ℝ, Isolated E d B → B.card = d → B.sum < δ →
      response φ y v p (B + T) = 0)
    (hc : B.card = d) (hm : ∀ r ∈ B, r ∈ E ∧ r < b) :
    response φ y v p (B + T) = 0 := by
  induction d generalizing T B with
  | zero =>
    have := Multiset.card_eq_zero.mp hc
    subst B
    exact h 0 (isolated_zero E) rfl (by simpa)
  | succ d ih =>
    obtain ⟨r, hrB⟩ := Multiset.exists_mem_of_ne_zero
      (show B ≠ 0 by intro h; simp [h] at hc)
    obtain ⟨D,rfl⟩ := Multiset.exists_cons_of_mem hrB
    have hr := hm r (by simp)
    rw [Multiset.cons_add, ← Multiset.add_cons]
    refine ih (r ::ₘ T) ?_ (by simpa using hc) (fun u hu => hm _ (Multiset.mem_cons_of_mem hu))
    intro A ha hac had
    rw [Multiset.add_cons, response_cons]
    obtain ⟨η,hη,he⟩ := ha.extend_of_discrete g
    apply hs _ (min η (δ - A.sum)) (lt_min hη (sub_pos.mpr had)) _ r hr.1 hr.2
    intro t ht ht'
    obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht'
    rw [← response_cons, ← Multiset.cons_add]
    exact h _ (he _ ht ht₁) (by simp [hac]) (by rw [Multiset.sum_cons]; linarith)

/-- Within each class of representations of the same total, no single
multiset can carry the whole nonzero contribution. -/
def Cancellation (E : Set ℝ) (N : ℕ) (H : Multiset ℝ → L) : Prop :=
  ∀ B, (∀ r ∈ B, r ∈ E) → B.card ≤ N →
    (∀ D : Multiset ℝ, (∀ r ∈ D, r ∈ E) → D.card ≤ N → D.sum = B.sum → D ≠ B → H D = 0) →
      H B = 0

variable {N : ℕ}

theorem Cancellation.small (h : Cancellation E N (response φ y v p)) (g : DiscreteProfile E)
    (hs : StableAt E v b) (hb : 0 < b)
    (hc : B.card ≤ N) (hm : ∀ r ∈ B, r ∈ E ∧ r < b) :
    response φ y v p B = 0 := by
  induction hN : N - B.card using Nat.strong_induction_on generalizing B with
  | h n ih =>
    suffices response φ y v p (B + 0) = 0 by simpa
    refine hs.spread g hb _ ?_ rfl hm
    intro A ha hac had
    rw [add_zero]
    refine h A ha.mem (hac.le.trans hc) ?_
    intro D hd hd' he hn
    have hlt : B.card < D.card := by
      by_contra! hle
      obtain ⟨ε,hε,hu⟩ := ha.unique
      exact hn (hu D hd hle (by simpa [he]))
    exact ih _ (by omega : N - D.card < n) hd'
      (fun r hr => ⟨hd r hr, (g.elem_le_sum hd hr).trans_lt (he.trans_lt had)⟩) rfl

/-- The nonzero singleton of least weight could only cancel against
higher-order contributions of strictly smaller labels. If zero at first
order forces the direction into the polynomial's kernel, this is impossible. -/
theorem Cancellation.singletons (h : Cancellation E N (response φ y v p))
    (g : DiscreteProfile E) (hn : 0 < N)
    (hk : ∀ r ∈ E, response φ y v p {r} = 0 →
      ∀ m, ∑ i, v r i * φ ((pderiv i p).coeff m) = 0) :
    ∀ r ∈ E, response φ y v p {r} = 0 := by
  obtain ⟨b,hb,hs⟩ := exists_stable E v
  intro t ht
  by_contra he
  let T := {r ∈ E | response φ y v p {r} ≠ 0}
  have hmin (r : ℝ) (hr : r ∈ T) : b ≤ r := by
    by_contra! hlt
    exact hr.2 (h.small g hs hb (by simpa using (show 1 ≤ N from hn)) (by simpa using And.intro hr.1 hlt))
  have hfin : (T ∩ Set.Iic t).Finite :=
    (g.window (b := t) hb).subset fun r hr => ⟨hr.1.1, hmin r hr.1, hr.2⟩
  obtain ⟨r, hr, hleast⟩ := Set.exists_min_image _ id hfin ⟨t, ⟨ht,he⟩, le_rfl⟩
  refine hr.1.2 (h {r} (by simpa using hr.1.1) (by simpa using (show 1 ≤ N from hn)) ?_)
  intro D hd _ heq hne
  rw [Multiset.sum_singleton] at heq
  have hp := g.pos _ hr.1.1
  obtain ⟨a,ha⟩ := Multiset.exists_mem_of_ne_zero (show D ≠ 0 by
    rintro rfl
    simp [← heq] at hp)
  have halt : a < r := by
    obtain ⟨A,rfl⟩ := Multiset.exists_cons_of_mem ha
    rw [Multiset.sum_cons] at heq
    have hn' : A ≠ 0 := by
      rintro rfl
      simp only [Multiset.sum_zero, add_zero] at heq
      simp [heq] at hne
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero hn'
    have hA : ∀ z ∈ A, z ∈ E := fun z hz => hd _ (Multiset.mem_cons_of_mem hz)
    have hpos := (g.pos z (hA z hz)).trans_le (g.elem_le_sum hA hz)
    linarith
  apply response_of_kernel ha
  apply hk a (hd a ha)
  by_contra hn'
  exact halt.not_ge (hleast a ⟨⟨hd a ha,hn'⟩, halt.le.trans hr.2⟩)

end TruthMines.LacunarySeries
