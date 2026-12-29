module

public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Entropy
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.Copy.Cost
public import TruthMines.Core.NumberTheory.Transcendence.TensorRate.BaseChange

/-!
# Entropy for triangular blocks

At two sites use local zero-one gradings. If the second grade dominates the
first on the support, the equal-grade part costs at most the whole tensor.
In a power, slice at each common total grade. The price of adding these slices
is logarithmic in the power. This realizes the degenerations needed in the
polynomial multiplication argument over every field.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory.Transcendence
open Schanuel TensorPrice TensorRate Tensor
open Filter
open scoped Topology

namespace TruthMines.OddTensorRank

variable {K S X J : Type} [Field K]

private theorem amortize {a b c : ℝ} (h : ∀ n : ℕ,
    n * a ≤ n * b + c * bits (Fin (n + 1))) : a ≤ b := by
  have t : Tendsto (fun n : ℕ => Real.logb 2 n / n) atTop (𝓝 0) :=
    Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => b + (c * (Real.logb 2 n / n) + (a - b) / n))
      atTop (𝓝 b) := by
    simpa using tendsto_const_nhds (x := b) |>.add
      ((t.const_mul c).add ((tendsto_const_nhds (x := a - b)).div_atTop tendsto_natCast_atTop_atTop))
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have q := h (n-1)
  simp only [bits, Nat.card_fin, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one] at q
  rw [← sub_le_iff_le_add', ← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity)]
  linarith

private def count (f : X → ℕ) (hf : ∀ x, f x ≤ 1) {n : ℕ} (x : Fin n → X) : Fin (n+1) :=
  ⟨∑ i, f (x i), Nat.lt_succ_of_le <| by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf (x i))⟩

private theorem sum_slices (t : X → K) {f g : X → ℕ}
    (hf : ∀ x, f x ≤ 1) (hg : ∀ x, g x ≤ 1)
    (ht : ∀ x, t x ≠ 0 → f x ≤ g x) (n : ℕ) :
    tpow (fun x => if f x = g x then t x else 0) n =
      ∑ j : Fin (n+1), fun x : Fin n → X =>
        tpow t n x * ((if count f hf x = j then 1 else 0) *
          (if count g hg x = j then 1 else 0)) := by
  funext x
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem (count f hf x) (Finset.mem_univ _)]
  · simp only [ite_true, one_mul]
    by_cases h : ∀ i, f (x i) = g (x i)
    · have h' : count g hg x = count f hf x :=
        Fin.ext (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => (h i).symm)
      simp [tpow, tpi, h, h']
    · obtain ⟨i,hi⟩ := not_forall.mp h
      rw [show tpow (fun x => if f x = g x then t x else 0) n x = 0 from
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)]
      by_cases z : tpow t n x = 0
      · rw [z, zero_mul]
      have h' : count g hg x ≠ count f hf x := by
        intro e
        have nz : ∀ k ∈ Finset.univ, t (x k) ≠ 0 := Finset.prod_ne_zero_iff.mp z
        exact hi ((Finset.sum_eq_sum_iff_of_le (fun k hk => ht _ (nz k hk))).mp
          (congrArg Fin.val e.symm) i (Finset.mem_univ _))
      simp [h']
  · intro j _ hj
    simp [Ne.symm hj]

variable [Finite X]

/-- Monotonicity under a two-site triangular degeneration. -/
theorem triangular (p : Price K S) (L : Layout S X) (t : X → K)
    {a b : S} {f g : X → ℕ} (fa : L.At a f) (gb : L.At b g)
    (hf : ∀ x, f x ≤ 1) (hg : ∀ x, g x ≤ 1)
    (ht : ∀ x, t x ≠ 0 → f x ≤ g x) :
    p (Raw.of L (fun x => if f x = g x then t x else 0)).obj ≤ p (Raw.of L t).obj := by
  have : Finite L.supp := L.finite_supp
  let v : L.supp → S := Subtype.val
  refine amortize (c := p.width v) fun n => ?_
  have cover : (L.pow n).supp ⊆ Set.range v :=
    fun _ h => ⟨⟨_, L.supp_pow n h⟩, rfl⟩
  rw [← p.pow, ← p.pow, ← Raw.power_obj, ← Raw.power_obj]
  change p (Raw.of (L.pow n) (tpow _ n)).obj ≤ p (Raw.of (L.pow n) (tpow t n)).obj + _
  rw [sum_slices t hf hg ht]
  obtain ⟨j,hj⟩ := p.summation (L.pow n) (g := v) (h := cover) (J := Fin (n+1))
    (t := fun j x => tpow t n x * ((if count f hf x = j then 1 else 0) *
      (if count g hg x = j then 1 else 0)))
  refine hj.trans (add_le_add_left (p.res (Obj.res_obj.mpr ?_)) _)
  have read {s : S} {w : X → ℕ} (hw : ∀ x, w x ≤ 1) (hs : L.At s w) :
      (L.pow n).At s (fun x => if count w hw x = j then (1:K) else 0) := by
    intro x y he
    dsimp only
    rw [show count w hw x = count w hw y from
      Fin.ext (Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hs _ _ (he i))]
  exact Layout.res_mul _ ((read hf fa).pure.mul (read hg gb).pure)

/-- Shannon entropy, measured in bits. -/
def entropy [Fintype J] (w : J → ℝ) : ℝ := -(∑ j, w j * Real.logb 2 (w j))

theorem readable_entropy [Fintype J] [Nonempty J] (p : Price K S) (L : Layout S X)
    (t : J → X → K) (a b : S)
    (ra : Reads L t a) (rb : Reads L t b)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (one : ∑ j, w j = 1) (nz : ∀ j, t j ≠ 0) :
    p.d a b * entropy w + ∑ j, w j * p (Raw.of L (t j)).obj ≤
      p (Raw.of L (∑ j, t j)).obj := by
  let _ := LabelCopyBound.of_prerequisites
  let _ := PriceCorrespondence.of_prerequisites
  let q : Rates K S := ⟨p, PriceCorrespondence.rates p⟩
  let u := fun i : Bool => if i then b else a
  have h : ∀ i, Reads L t (u i) := by rintro (_|_) <;> assumption
  rw [Price.d, Raw.edge_label]
  exact (entropyCopyLaw q L t u h).2 w hw (fun j _ => nz j) one

end TruthMines.OddTensorRank
