module

public import TruthMines.Results.ChainSandglass.Range

/-!
# A one-coordinate interpolation principle

Normalize two lists by their respective maxima. A suitable
weighted test retains at least the same fraction of each maximum
in its two weighted sums. Interpolation also uses the test
selecting the two maxima alone.
-/

@[expose] public section

noncomputable section

namespace TruthMines.ChainSandglass

open Finset Real
open scoped Classical

variable {d : ℕ} {a b : Letter d → ℝ} {M : ℝ}

private theorem normalized (ha : ∀ i, 0 ≤ a i) {i : Letter d}
    (hi : ∀ j, a j ≤ a i) (hp : 0 < a i) :
    1 ≤ (∑ x, a x)/a i ∧ (∑ x, a x)/a i ≤ d+1 := by
  constructor
  · rw [le_div_iff₀ hp,one_mul]
    exact single_le_sum (fun x _ ↦ ha x) (mem_univ i)
  rw [div_le_iff₀ hp]
  exact (sum_le_sum (s := univ) (fun j _ ↦ hi j)).trans_eq (by simp [Letter])

private theorem retain (ha : ∀ i, 0 ≤ a i) {i : Letter d}
    (hi : ∀ j, a j ≤ a i) (hp : 0 < a i) {r : Letter d → ℝ}
    (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 1) {z : ℝ}
    (he : z = (∑ x, a x)/a i - (d+1 - ∑ x, r x)) :
    a i * max 0 z ≤ ∑ x, r x * a x := by
  have hh : ∑ x, (a x-r x*a x) ≤ ∑ x, (1-r x)*a i :=
    sum_le_sum fun x _ ↦ by
      rw [← one_sub_mul]
      exact mul_le_mul_of_nonneg_left (hi x) (sub_nonneg.mpr (hr x).2)
  rw [sum_sub_distrib,← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    Fintype.card_fin,Nat.cast_add,Nat.cast_one] at hh
  rw [mul_max_of_nonneg _ _ hp.le,mul_zero]
  refine max_le (sum_nonneg fun x _ ↦ mul_nonneg (hr x).1 (ha x)) ?_
  rw [he,mul_sub,mul_div_cancel₀ _ hp.ne']
  linarith only [hh]

private theorem balance {p q c w z : ℝ} (hc : 0 ≤ c) (hw : 0 ≤ w)
    (hpq : 0 ≤ p+q) (hz : (p+q-c)/2 ≤ z) (hu : w ≤ M) (hv : w*z^2 ≤ M) :
    w*p*q ≤ M*((c+2)/2)^2 := by
  have h₀ : w*p*q ≤ w*((p+q)/2)^2 := by
    linarith only [mul_nonneg hw (sq_nonneg (p-q))]
  have h₁ : w*((p+q)/2)^2 ≤ w*(z+c/2)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hpq])
      (by linarith only [hz]) 2) hw
  have h₂ : w*z ≤ M := by
    linarith only [hu,hv,mul_nonneg hw (sq_nonneg (z-1))]
  linarith only [h₀,h₁,hv,mul_le_mul_of_nonneg_right hu (sq_nonneg c),
    mul_le_mul_of_nonneg_right h₂ hc]


private theorem empty_sum (ha : ∀ i, 0 ≤ a i) {i : Letter d}
    (hi : ∀ j, a j ≤ a i) (hz : 0 = a i) : ∑ x, a x = 0 :=
  sum_eq_zero fun x _ ↦ le_antisymm ((hi x).trans_eq hz.symm) (ha x)

theorem interpolate (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hM : 0 ≤ M)
    (ht : ∀ T : Test d, (∑ x, T.r x * a x) * (∑ y, T.s y * b y) ≤ M) :
    (∑ x, a x) * (∑ y, b y) ≤ M * (((d:ℝ)+2)/2)^2 := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ a univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ b univ_nonempty
  simp only [mem_univ,forall_const] at hi hj
  rcases (ha i).eq_or_lt with hz|hp
  · rw [empty_sum ha hi hz,zero_mul]
    positivity
  rcases (hb j).eq_or_lt with hz|hq
  · rw [empty_sum hb hj hz,mul_zero]
    positivity
  let p := (∑ x, a x)/a i
  let q := (∑ y, b y)/b j
  have hp' : 1 ≤ p ∧ p ≤ d+1 := normalized ha hi hp
  have hq' : 1 ≤ q ∧ q ≤ d+1 := normalized hb hj hq
  let u := ((d:ℝ)+2+q-p)/2
  obtain ⟨T,hr,hs⟩ := realize (d := d) (show 1 ≤ u by unfold u; linarith)
    (by unfold u; linarith)
  let z := (p+q-d)/2
  have hx : a i * max 0 z ≤ ∑ x, T.r x * a x := by
    refine retain ha hi hp T.r_bounds ?_
    rw [hr]
    change z = p - (d+1-u)
    unfold z u
    ring
  have hy : b j * max 0 z ≤ ∑ y, T.s y * b y := by
    refine retain hb hj hq T.s_bounds ?_
    rw [hs]
    change z = q - (d+1-(d+2-u))
    unfold z u
    ring
  have h₀ : a i*b j ≤ M := by
    have hh := ht (single i j)
    rwa [single_left,single_right] at hh
  have h₁ : a i*b j*(max 0 z)^2 ≤ M := by
    have hh := mul_le_mul hx hy (mul_nonneg hq.le (le_max_left ..))
      ((mul_nonneg hp.le (le_max_left ..)).trans hx)
    linarith only [hh,ht T]
  have h₂ := balance (c := (d:ℝ)) (by positivity) (mul_pos hp hq).le
    (show 0 ≤ p+q by linarith) (show (p+q-d)/2 ≤ max 0 z from le_max_right ..) h₀ h₁
  refine le_trans (le_of_eq ?_) h₂
  unfold p q
  field_simp


end TruthMines.ChainSandglass
