module

public import TruthMines.Results.CyclotomicLehmer.Lifts
public import TruthMines.Results.RelativeLehmer.Average

/-!
# Comparing layers with arbitrary Galois twists

The archimedean estimate on the entire collection and the
two-place comparison are the same in both cases.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.CyclotomicLehmer

open RelativeLehmer Core.NumberTheory.TotallyPadic Core.NumberTheory.Arith Polynomial Finset Emb Real
open scoped Classical
attribute [local instance] primes_fact

variable {p : Nat.Primes} {x y : A}

variable {S : Finset A} {m : ℕ} {f : ℕ → A → A} {w : ℕ → ℕ}

def Rows (p : Nat.Primes) (S : Finset A) (m : ℕ) (f : ℕ → A → A) (w : ℕ → ℕ) : Prop :=
  ∀ (σ : Place p) (i j : ℕ), i < m → j < i → ∀ y ∈ S,
    ∏ z ∈ S, chord (σ (f i y)) (σ (f j z)) ≤ (1/(p.val:ℝ))^(w j)

private def tile (S : Finset A) (f : ℕ → A → A) (i j : ℕ) (v : Emb A) :=
  ∑ y ∈ S, ∑ z ∈ S, pair (f i y) (f j z) v

private lemma tile_lower (h : Rows p S m f w)
    (hin : Set.InjOn (fun z : ℕ × A ↦ f z.1 z.2) (range m ×ˢ S : Finset (ℕ × A)))
    (σ : Place p) {i j : ℕ} (hi : i < m) (hj : j < i) :
    (#S:ℝ) * (w j * log p.val) ≤ tile S f i j ⟨some p,σ⟩ := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun y hy ↦ ?_
  have hne (z) (hz : z ∈ S) : f i y ≠ f j z := by
    intro he
    have H := hin (x₁ := (i,y)) (x₂ := (j,z)) (mem_product.mpr ⟨mem_range.mpr hi,hy⟩)
      (mem_product.mpr ⟨mem_range.mpr (hj.trans hi),hz⟩) he
    exact hj.ne' (congrArg Prod.fst H)
  let d := fun z ↦ chord (σ (f i y)) (σ (f j z))
  have hd (z) (hz : z ∈ S) : 0 < d z :=
    div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (σ.injective.ne (hne z hz)))) (by positivity)
  have he (z) (hz : z ∈ S) : pair (f i y) (f j z) ⟨some p,σ⟩ = -log (d z) :=
    pair_eq σ (hne z hz)
  have H := log_le_log (prod_pos hd) (h σ i j hi hj y hy)
  rw [log_pow,one_div,log_inv,mul_neg] at H
  rw [sum_congr rfl he,sum_neg_distrib,← log_prod fun z hz ↦ (hd z hz).ne']
  exact le_neg.mpr H

private lemma tile_swap (S : Finset A) (f : ℕ → A → A) (i j : ℕ) (v : Emb A) :
    tile S f i j v = tile S f j i v := by
  rw [tile,tile,sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
  unfold pair
  rw [add_comm,← v.abv.map_neg (_ - _),neg_sub]

private lemma tiles (h : Rows p S m f w)
    (hin : Set.InjOn (fun z : ℕ × A ↦ f z.1 z.2) (range m ×ˢ S : Finset (ℕ × A)))
    (σ : Place p) (a : ℕ) (ha : a ≤ m) :
    2 * (#S:ℝ) * (∑ i ∈ range a, ∑ j ∈ range i, (w j:ℝ)) * log p.val ≤
      ∑ i ∈ range a, ∑ j ∈ range a, tile S f i j ⟨some p,σ⟩ := by
  let v : Emb A := ⟨some p,σ⟩
  induction a with
  | zero => simp
  | succ a ih =>
    have H := sum_le_sum (s := range a) fun _ hj ↦ tile_lower h hin σ ha (mem_range.mp hj)
    rw [← mul_sum,← sum_mul] at H
    have H' : ∑ i ∈ range a, tile S f i a v = ∑ i ∈ range a, tile S f a i v :=
      sum_congr rfl fun _ _ ↦ tile_swap ..
    have H0 : 0 ≤ tile S f a a v :=
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ pair_finite _ _ (by simp [v])
    simp only [sum_range_succ,sum_add_distrib]
    specialize ih (by omega)
    dsimp [v] at H' H0
    linarith

variable {ι : Type*}

private def joint (s : Finset ι) (g : ι → A) (v : Emb A) :=
  ∑ i ∈ s, ∑ j ∈ s, pair (g i) (g j) v

private lemma joint_light (s : Finset ι) (g : ι → A) : light (joint s g) := by
  have h (z : A) : light (localHeight z) := light_logsAff Set.finite_range_const
  unfold joint pair
  exact light_sum fun _ _ ↦ light_sum fun _ _ ↦ ((h _).add (h _)).sub (light_log _)

private lemma joint_mean (s : Finset ι) (g : ι → A) :
    mean A (joint s g) = 2 * (#s:ℝ) * ∑ i ∈ s, height (g i) := by
  unfold joint
  simp only [mean_sum,mean_pair,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  ring


/-- Adelic comparison for m distinct layers of the same relative orbit. -/
theorem layers {F : Subfield A} (hm : 0 < m) (h : Rows p (orbit F x) m f w)
    (hin : Set.InjOn (fun z : ℕ × A ↦ f z.1 z.2) (range m ×ˢ orbit F x : Finset (ℕ × A)))
    (q : ℕ → ℝ) (hh : ∀ i, ∀ y ∈ orbit F x, height (f i y) = q i * height x)
    {D : ℝ} (hd : 2 * (∑ i ∈ range m, ∑ j ∈ range i, (w j:ℝ)) = m * D) :
    D * log p.val - 1 - log (degreeOver F x * (m:ℝ)+1) ≤
      2 * (∑ i ∈ range m, q i) * (degreeOver F x * height x) := by
  let s := range m ×ˢ orbit F x
  let g := fun z : ℕ × A ↦ f z.1 z.2
  have hn := degreeOver_pos F x
  have hc : #s = degreeOver F x * m := by rw [card_product,card_range,card_orbit,mul_comm]
  have hs : 0 < #s := hc.symm ▸ Nat.mul_pos hn hm
  have hp (v : Emb A) (hv : v.base = some p) :
      #s * (D * log p.val) ≤ joint s g v := by
    obtain ⟨a,σ⟩ := v
    change a = some p at hv
    subst a
    refine le_trans ?_ ((tiles h hin σ m le_rfl).trans_eq ?_)
    · rw [hc,card_orbit,Nat.cast_mul]
      exact le_of_eq (by linear_combination -(degreeOver F x:ℝ) * log p.val * hd)
    · simp only [joint,s,g,tile,sum_product]
      exact sum_congr rfl fun _ _ ↦ sum_comm
  have ha (v : Emb A) (hv : v.base = none) :
      -(#s:ℝ) * (1+log (#s+1:ℝ)) ≤ joint s g v := by
    obtain ⟨a,σ⟩ := v
    change a = none at hv
    subst a
    exact joint_bound σ hs g hin
  have H := two_places (joint_light s g) hp ha (fun _ hv ↦
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ pair_finite _ _ hv)
  have he : ∑ i ∈ s, height (g i) = (∑ i ∈ range m, q i) * (degreeOver F x * height x) := by
    rw [sum_product,sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    change ∑ y ∈ orbit F x, height (f i y) = _
    rw [sum_congr rfl (hh i),sum_const,card_orbit,nsmul_eq_mul]
    ring
  rw [joint_mean,he,hc,Nat.cast_mul] at H
  apply le_of_mul_le_mul_left _ (show 0 < degreeOver F x * (m:ℝ) by positivity)
  linarith

end TruthMines.Results.CyclotomicLehmer
