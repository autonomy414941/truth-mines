module

public import TruthMines.Results.ZarankiewiczExtremalBounds.SignedIncidence

/-!
# Balancing the capped deficits against high columns

The positive weights are at most the deficits and at most `a = ⌈q/2⌉`.
The negative weights are minus one on selected high columns. We use
as much weight as possible on both sides subject to zero total.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds.SignedIncidence

open Finset

private theorem allocate {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i, 0 ≤ f i) {t : ℤ} (ht : 0 ≤ t) (hs : t ≤ ∑ i ∈ s, f i) :
    ∃ u : ι → ℤ, (∀ i, 0 ≤ u i ∧ u i ≤ f i) ∧ ∑ i ∈ s, u i = t := by
  induction s using Finset.induction_on generalizing t with
  | empty =>
    rw [sum_empty] at hs
    exact ⟨fun _ => 0, fun i => ⟨le_rfl, hf i⟩, by rw [sum_empty]; omega⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at hs
    obtain ⟨u, hu, he⟩ := ih (t := t - min t (f i)) (by omega)
      (by have := sum_nonneg (s := s) (fun j _ => hf j); omega)
    refine ⟨fun j => if i = j then min t (f i) else u j, fun j => ?_, ?_⟩
    · dsimp only
      split
      · subst j
        have := hf i
        omega
      · exact hu j
    rw [sum_insert hi, ite_eq_left rfl, sum_ite_of_false (p := fun j => i = j)
      (fun j hj h => hi (h.symm ▸ hj)), he]
    omega

def up (q d : ℕ) : ℤ := (d - (q + 1) : ℕ)
def down (q d : ℕ) : ℤ := (q + 1 - d : ℕ)
def flag (q d : ℕ) : ℤ := if q + 1 < d then 1 else 0

/-- The diagonal contribution, shifted linear term, and cost of lost deficit. -/
def cost (q : ℕ) (a t d w loss : ℤ) :=
  (d - 1) * w^2 + (2*t+1)*(d-(q+1))*w + 2*a*d*loss

/-- Maximum of the quadratic `x(q-1-2t-x)` over integers. -/
def price (q : ℕ) (a t : ℤ) := (a-1-t)*(q-a-t)

variable {a t : ℤ} {q : ℕ}

private theorem price_range (ha : (q : ℤ) ≤ 2*a) (ha' : 2*a ≤ (q : ℤ)+1)
    (ht : 0 ≤ t) (ht' : 2*t+2 ≤ a) :
    0 ≤ price q a t ∧ price q a t ≤ a*(q-a) := by
  unfold price
  refine ⟨mul_nonneg (by omega) (by omega), ?_⟩
  exact mul_le_mul (by omega) (by omega) (by omega) (by omega)

private theorem quadratic (ha : (q : ℤ) ≤ 2*a) (ha' : 2*a ≤ (q : ℤ)+1) (δ t : ℤ) :
    ((q : ℤ)-1-2*t-δ)*δ ≤ price q a t := by
  have hh : 0 ≤ (a-1-t-δ)*((q : ℤ)-a-t-δ) := by
    rcases le_or_gt δ (a-1-t) with h | h
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  unfold price
  linarith only [hh]

/-- At full allocation the cost is at most `price` per unit of deficit.
For larger deficits we use the cap and integrality. At zero allocation
a unit costs at most `2aq`. -/
private theorem low_cost (ha : (q : ℤ) ≤ 2*a) (ha' : 2*a ≤ (q : ℤ)+1)
    (ht : 0 ≤ t) (ht' : 2*t+2 ≤ a)
    (d δ u : ℤ) (hd : d + δ = (q : ℤ) + 1) (hδ : 0 ≤ δ) (hd0 : 0 ≤ d)
    (hu : 0 ≤ u) (hub : u ≤ min δ a) :
    cost q a t d u (δ-u) ≤ price q a t*δ + (2*a*q-price q a t)*(min δ a-u) := by
  have ha0 : 0 ≤ a := by omega
  unfold cost
  rw [show d-((q : ℤ)+1) = -δ by omega]
  rcases le_or_gt δ a with h | h
  · rw [min_eq_left h] at hub ⊢
    rcases eq_or_lt_of_le hδ with hz | hz
    · have : u = 0 := by omega
      simp [this, ← hz]
    have hquad : (d-1)*u - (2*t+1)*δ ≤ price q a t := by
      linarith only [quadratic ha ha' δ t, congrArg (· * δ) hd,
        mul_nonneg (show 0 ≤ d-1 by omega) (sub_nonneg.mpr hub)]
    linarith only [mul_le_mul_of_nonneg_right hquad hu,
      mul_nonneg (mul_nonneg ha0 (show 0 ≤ (q : ℤ)-d by omega)) (sub_nonneg.mpr hub)]
  · rw [min_eq_right h.le] at hub ⊢
    have hh := mul_nonneg (mul_nonneg ha0 (sub_nonneg.mpr h.le))
      (show 0 ≤ 2*δ-(q : ℤ)-2 by omega)
    have hfull : (d-1)*a^2 - (2*t+1)*δ*a + 2*a*d*(δ-a) ≤ price q a t*δ := by
      linarith only [hh, congrArg (· * a^2) hd, congrArg (· * (a*δ)) hd,
        mul_le_mul_of_nonneg_right (quadratic ha ha' a t) hδ]
    have hprice := (price_range ha ha' ht ht').2
    have hs : 2*a*d + (2*t+1)*δ - (d-1)*(a+u) ≤ 2*a*q-price q a t := by
      by_cases hpos : 1 ≤ d
      · linarith only [hprice, congrArg (· * a) hd,
          mul_nonneg (show 0 ≤ d-1 by omega) hu,
          mul_nonneg (show 0 ≤ a-1-2*t by omega) hδ,
          mul_nonneg ha0 (show 0 ≤ a-2 by omega)]
      · linarith only [hprice, congrArg (· * a) hd,
          mul_nonneg (show 0 ≤ 1-d by omega) (show 0 ≤ a-u by omega),
          mul_nonneg (show 0 ≤ a-1-2*t-1 by omega) hδ,
          mul_nonneg ha0 (show 0 ≤ a-2 by omega), show a ≤ δ by omega,
          mul_nonneg ha0 hd0]
    linarith only [hfull, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hub)]

private theorem column_cost (ha : (q : ℤ) ≤ 2*a) (ha' : 2*a ≤ (q : ℤ)+1)
    (ht : 0 ≤ t) (ht' : 2*t+2 ≤ a)
    (d : ℕ) {u v : ℤ} (hu : 0 ≤ u ∧ u ≤ min (down q d) a)
    (hv : 0 ≤ v ∧ v ≤ flag q d) :
    cost q a t d (u-v) (down q d-u) ≤
      price q a t*down q d + (2*a*q-price q a t)*(min (down q d) a-u) + (q-2*t)*flag q d := by
  have ha0 : 0 ≤ a := by omega
  by_cases hd : q+1 < d
  · have hu0 : down q d = 0 := by unfold down; omega
    have hu' : u = 0 := by omega
    have hf : flag q d = 1 := ite_eq_left hd
    rw [hu0, min_eq_left ha0, hu', hf, cost]
    rw [hf] at hv
    rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl
    · simp; omega
    · simp
      linarith only [mul_nonneg ht (show 0 ≤ (d : ℤ)-q-2 by omega)]
  · have hv' : v = 0 := by simp [flag, hd] at hv; omega
    have h := low_cost ha ha' ht ht' d (down q d) u (by unfold down; omega)
      (by unfold down; omega) (by omega) hu.1 hu.2
    simpa [hv', flag, hd] using h

variable {n : ℕ} (M : BinaryMatrix n)

def flags (q : ℕ) (i : Fin n) : ℤ := flag q (rowDeg M i)

theorem sum_flags (q : ℕ) : ∑ i, flags M q i = (highCount M (q+1) : ℤ) := by
  simp [flags, flag, sum_boole, highCount, highRows]

theorem sum_up (q : ℕ) : ∑ i, up q (rowDeg M i) = (excess M (q+1) : ℤ) := by
  simp [up, excess]

/-- Supply balanced weights with an explicit charge for replacing the signed
deficit by the chosen weight in a neighbourhood sum. The term in `E`
measures the gain over the regular weight. -/
theorem balanced (ha : (q : ℤ) ≤ 2*a) (ha' : 2*a ≤ (q : ℤ)+1)
    (ht : 0 ≤ t) (ht' : 2*t+2 ≤ a) {E : ℕ} (hw : (q+1)*n + E ≤ totalOnes M) :
    ∃ w loss : Fin n → ℤ, ∑ i, w i = 0 ∧
      (∀ i, -flags M q i ≤ w i ∧ w i ≤ a) ∧
      (∀ i, 0 ≤ loss i ∧ (q : ℤ)+1-degree M i ≤ w i + loss i) ∧
      (∑ i, cost q a t (degree M i) (w i) (loss i)) + price q a t*E ≤
        2*a*q*excess M (q+1) +
          (q-2*t-(2*a*q-price q a t))*highCount M (q+1) := by
  let δ (i) := down q (rowDeg M i)
  let cap (i) := min (δ i) a
  let mass := min (∑ i, cap i) (∑ i, flags M q i)
  have hc (i) : 0 ≤ cap i := by unfold cap δ down; omega
  have hf (i) : 0 ≤ flags M q i := by unfold flags flag; split <;> omega
  have hm : 0 ≤ mass := le_min (sum_nonneg fun i _ => hc i) (sum_nonneg fun i _ => hf i)
  obtain ⟨u, hu, he⟩ := allocate univ cap hc hm (min_le_left _ _)
  obtain ⟨v, hv, he'⟩ := allocate univ (flags M q) hf hm (min_le_right _ _)
  refine ⟨fun i => u i - v i, fun i => δ i - u i,
    by rw [sum_sub_distrib, he, he', sub_self], ?_, ?_, ?_⟩
  · intro i
    have := hu i
    unfold cap at this
    dsimp only
    have := hv i
    omega
  · intro i
    have hi := hu i
    have hj := hv i
    dsimp only [cap, δ, down, flags, flag, degree] at hi hj ⊢
    split at hj <;> omega
  have hcst := sum_le_sum (s := univ) (fun i _ =>
    column_cost ha ha' ht ht' (rowDeg M i) (hu i) (hv i))
  change (∑ i, cost q a t (degree M i) (u i-v i) (δ i-u i)) ≤
    ∑ i, (price q a t*δ i + (2*a*q-price q a t)*(cap i-u i) + (q-2*t)*flags M q i) at hcst
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, he, sum_flags] at hcst
  have hd : (∑ i, δ i) + E ≤ (excess M (q+1) : ℤ) := by
    have h : (∑ i, δ i) = (deficit M (q+1) : ℤ) := by simp [δ, down, deficit]
    rw [h]
    have := excess_balance M (q+1)
    omega
  have hl : (∑ i, cap i) - mass ≤ (excess M (q+1) : ℤ) - highCount M (q+1) := by
    have hle : (∑ i, cap i) ≤ ∑ i, δ i := sum_le_sum fun i _ => min_le_left _ _
    have := highCount_le_excess M (q+1)
    unfold mass
    rw [sum_flags]
    omega
  obtain ⟨hp0, hp1⟩ := price_range ha ha' ht ht'
  have hp := mul_le_mul_of_nonneg_left hd hp0
  have hr := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ 2*a*q-price q a t by
      linarith only [hp1, mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ (q : ℤ)+a by omega)])
  dsimp only
  linarith only [hcst, hp, hr]

end TruthMines.Results.ZarankiewiczExtremalBounds.SignedIncidence
