/-
Adapted from Danil Pokulevskii, E160Upper/SignExtend.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import TruthMines.Results.ProgressionColors.SignStack
public import TruthMines.Results.ProgressionColors.SphereNet

/-!
# Extension from the finite net to all directions
A natural-number induction improves a crude deterministic energy bound
to an absolute one, by successive approximation on the fixed net.
-/
@[expose] public section

noncomputable section

namespace TruthMines.Results.ProgressionColors.Mixing

open Real Finset

variable {m n D : ℕ}

theorem energy_le (w : Stack m n D) (v : Fin D → ℝ) (s : Finset (BIdx m)) :
    energy w v s ≤ energy w v univ :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)

theorem dot_bound (ω : Sign D) (v : Fin D → ℝ) :
    (dot ω v)^2 ≤ D * ∑ i, v i^2 := by
  have he (i : Fin D) : coeff (ω i)^2 = 1 := by unfold coeff; split <;> norm_num
  have hs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin D)) (fun i => coeff (ω i)) v
  simpa only [dot, he, sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul,mul_one] using hs

theorem energy_bound (w : Stack m n D) (v : Fin D → ℝ) (hD : D = m*n) :
    energy w v univ ≤ 1024 * D * (D:ℝ) * (∑ i, v i^2) := by
  have hd : (D:ℝ) = m*(n:ℝ) := by exact_mod_cast hD
  calc
    _ ≤ ∑ _b : BIdx m, ∑ _j : Fin n, D * (∑ i, v i^2) :=
      sum_le_sum fun b _ => sum_le_sum fun j _ => dot_bound (w b j) v
    _ = _ := by
      simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
      norm_num
      rw [hd]; ring

theorem energy_triangle (w : Stack m n D) (x v : Fin D → ℝ) (s : Finset (BIdx m)) :
    energy w x s ≤ 2*energy w v s + 2*energy w (x-v) s := by
  simp only [energy, blockSq, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => sum_le_sum fun i _ => ?_
  have he : dot (w b i) (x-v) = dot (w b i) x - dot (w b i) v := by
    simp [dot,mul_sub,sum_sub_distrib]
  rw [he]
  nlinarith only [sq_nonneg (dot (w b i) x-2*dot (w b i) v)]

theorem normalize_energy (w : Stack m n D) {v : Fin D → ℝ} (hv : 0 < ∑ i, v i^2) :
    ∃ x : Fin D → ℝ, (∑ i, x i^2) = 1 ∧ ∀ s,
      energy w v s = (∑ i, v i^2) * energy w x s := by
  let c := √(∑ i, v i^2)
  have hc : c^2 = ∑ i, v i^2 := Real.sq_sqrt hv.le
  let x := fun i => v i/c
  refine ⟨x, ?_, ?_⟩
  · simp only [x,div_pow, ← sum_div,hc,div_self hv.ne']
  · have he (ω : Sign D) : dot ω x = dot ω v/c := by
      simp only [dot,x, ← mul_div_assoc, ← sum_div]
    intro s
    simp only [energy,blockSq,he,div_pow,hc, ← sum_div,mul_div_cancel₀ _ hv.ne']

theorem net_extension (w : Stack m n D) (hD : D = m*n)
    (hnet : ∀ x : Fin D → ℝ, (∑ i, x i^2) = 1 →
      ∃ v : Fin D → ℝ, (∑ i, (x i - v i)^2) ≤ (1/100:ℝ)^2 ∧
        energy w v univ ≤ 2048 * D ∧
        ∀ s, 512*m ≤ s.card → 128 * (D:ℝ) ≤ energy w v s) :
    (∀ x, energy w x univ ≤ 5000 * D * (∑ i, x i^2)) ∧
    ∀ x : Fin D → ℝ, 0 < ∑ i, x i^2 →
      ∀ s, 512*m ≤ s.card → 60 * D * (∑ i, x i^2) ≤ energy w x s := by
  let P (k : ℕ) := ∀ v, energy w v univ ≤ (5000+k) * (D:ℝ) * (∑ i, v i^2)
  have improve (k : ℕ) (hk : P (k+1)) : P k := by
    intro v
    have hv0 : 0 ≤ ∑ i, v i^2 := sum_nonneg fun _ _ => sq_nonneg _
    rcases hv0.eq_or_lt with hv|hv
    · have h := energy_bound w v hD
      rw [← hv, mul_zero] at h ⊢
      exact h
    obtain ⟨x,hx,he⟩ := normalize_energy w hv
    obtain ⟨a,hs,h1,_⟩ := hnet x hx
    have h2 := (hk (x-a)).trans (mul_le_mul_of_nonneg_left hs (by positivity))
    rw [Nat.cast_add,Nat.cast_one] at h2
    rw [he,mul_comm (∑ i, v i^2)]
    apply mul_le_mul_of_nonneg_right _ hv.le
    linarith only [h1,h2,energy_triangle w x a univ,Nat.cast_nonneg (α := ℝ) D,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) D) (Nat.cast_nonneg (α := ℝ) k)]
  have descent (k : ℕ) : P k → P 0 := by
    induction k with
    | zero => exact id
    | succ k ih => exact fun hh => ih (improve k hh)
  have hP : P (1024*D) := by
    intro v
    apply (energy_bound w v hD).trans
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    push_cast
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) D]
  have hbound : ∀ x, energy w x univ ≤ 5000 * D * (∑ i, x i^2) := by
    intro x; simpa using descent _ hP x
  refine ⟨hbound, ?_⟩
  intro v hv s hs
  obtain ⟨x,hx,he⟩ := normalize_energy w hv
  obtain ⟨a,ha,_,hl⟩ := hnet x hx
  have ha' : ∑ i, ((a-x) i)^2 ≤ (1/100:ℝ)^2 := by
    have hsq (i) : ((a-x) i)^2 = (x i - a i)^2 := by rw [Pi.sub_apply]; ring
    simp only [hsq]; exact ha
  have h2 := (energy_le w (a-x) s).trans
    ((hbound (a-x)).trans (mul_le_mul_of_nonneg_left ha' (by positivity)))
  rw [he, mul_comm (∑ i, v i^2)]
  apply mul_le_mul_of_nonneg_right _ hv.le
  linarith only [h2,energy_triangle w a x s,hl s hs,Nat.cast_nonneg (α := ℝ) D]

theorem uniform_stack (hn : 1024 ≤ n) (hD : D = m*n) (hd : 1 ≤ D) :
    ∃ w : Stack m n D, (∀ x, energy w x univ ≤ 5000 * D * (∑ i, x i^2)) ∧
      ∀ x : Fin D → ℝ, 0 < ∑ i, x i^2 →
        ∀ s, 512*m ≤ s.card → 60 * D * (∑ i, x i^2) ≤ energy w x s := by
  obtain ⟨S,hc,hs,hn'⟩ := sphere_net D
  obtain ⟨w,hw⟩ := good_stack hn hD hd S hc hs
  refine ⟨w, net_extension w hD ?_⟩
  intro x hx
  obtain ⟨v,hv,he⟩ := hn' x hx
  exact ⟨v,he,hw v hv⟩

end TruthMines.Results.ProgressionColors.Mixing
