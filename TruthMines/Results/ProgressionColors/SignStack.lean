/-
Adapted from Danil Pokulevskii, E160Upper/SignStack.lean (Apache-2.0).
Source revision and changes are documented in NOTICE.md.
-/
module

public import TruthMines.Results.ProgressionColors.SignMoments

/-!
# Uniform tests of a random sign stack on a finite net

There are 1024 systems, each with m blocks of n independent rows. For every
net point we test both tails simultaneously on every subset of blocks;
the number of tests is small compared to exp(32 D).
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ProgressionColors.Mixing

open Real Finset


/-- Finite potential method, with no measure-theoretic hypotheses. -/
theorem tests {Ω ι : Type} [Fintype Ω] [Nonempty Ω]
    (s : Finset ι) (f : ι → Ω → ℝ) (U : ℝ)
    (h : ∀ i ∈ s, ∑ ω, exp (f i ω) ≤ (Fintype.card Ω : ℝ))
    (hcost : (s.card : ℝ) < exp U) :
    ∃ ω, ∀ i ∈ s, f i ω ≤ U := by
  have hp : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hm : (∑ ω, ∑ i ∈ s, exp (f i ω)) < ∑ _ω : Ω, exp U := by
    rw [sum_comm]
    apply (sum_le_sum h).trans_lt
    rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_comm]
    exact mul_lt_mul_of_pos_left hcost hp
  obtain ⟨ω,_,hω⟩ := exists_lt_of_sum_lt hm
  refine ⟨ω, fun i hi => exp_le_exp.mp ?_⟩
  exact (single_le_sum (f := fun i => exp (f i ω)) (fun _ _ => (exp_pos _).le) hi).trans hω.le

variable {D m n : ℕ}

abbrev BIdx (m : ℕ) := Fin 1024 × Fin m

abbrev Stack (m n D : ℕ) := BIdx m → Block n D

def energy (w : Stack m n D) (v : Fin D → ℝ) (s : Finset (BIdx m)) : ℝ :=
  ∑ i ∈ s, blockSq (w i) v

def score (w : Stack m n D) (v : Fin D → ℝ) (s : Finset (BIdx m)) (t : ℝ) : ℝ :=
  energy w v s / (t+4) - s.card * (n * (1/t))

theorem score_bound (s : Finset (BIdx m)) (n : ℕ) (v : Fin D → ℝ)
    (hv : ∑ i, v i^2 = 1) (t : ℝ) (ht : t = 8 ∨ t = -8) :
    ∑ w : Stack m n D, exp (score w v s t) ≤ (Fintype.card (Stack m n D) : ℝ) := by
  simp only [score,energy,exp_sub, ← sum_div]
  exact (div_le_iff₀ (exp_pos _)).mpr (weighted_block_moment s n v hv t ht)

theorem net_cost (hn : 1024 ≤ n) (hD : D = m*n) (hd : 1 ≤ D)
    {A : ℕ} (hA : A ≤ 201^D) :
    (A:ℝ) * (2^(Fintype.card (BIdx m)) * (2:ℝ)) < exp (32 * D) := by
  have hi : Fintype.card (BIdx m) ≤ D := by
    rw [hD,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm]
    exact Nat.mul_le_mul_left m hn
  have hd' : (1:ℝ) ≤ D := by exact_mod_cast hd
  have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
  have he : (201:ℝ) ≤ exp 8 := by
    calc
      _ ≤ (2:ℝ)^(8:ℕ) := by norm_num
      _ ≤ (exp 1)^8 := by gcongr
      _ = _ := by rw [← exp_nat_mul]; norm_num
  have hA' : (A:ℝ) ≤ 201^D := by exact_mod_cast hA
  calc
    _ ≤ (exp 8)^D * ((exp 1)^D * exp 1) := by
      apply mul_le_mul (hA'.trans (pow_le_pow_left₀ (by norm_num) he D)) _ (by positivity)
        (by positivity)
      apply mul_le_mul _ h2 (by norm_num) (by positivity)
      exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi).trans
        (pow_le_pow_left₀ (by norm_num) h2 D)
    _ < _ := by
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, exp_lt_exp]
      linarith

theorem good_stack (hn : 1024 ≤ n) (hD : D = m*n) (hd : 1 ≤ D)
    (S : Finset (Fin D → ℝ)) (hcard : S.card ≤ 201^D)
    (hs : ∀ v ∈ S, ∑ i, v i^2 = 1) :
    ∃ w : Stack m n D, ∀ v ∈ S, energy w v univ ≤ 2048 * D ∧
      ∀ s, 512*m ≤ s.card → 128 * (D:ℝ) ≤ energy w v s := by
  classical
  let T := S ×ˢ ((univ : Finset (Finset (BIdx m))) ×ˢ ({8,-8} : Finset ℝ))
  have hcost : (T.card : ℝ) < exp (32 * D) := by
    simp only [T,card_product,card_univ,Fintype.card_finset,
      card_insert_of_notMem (by norm_num : (8:ℝ) ∉ ({-8} : Finset ℝ)), card_singleton]
    rw [show (1:ℕ)+1 = 2 by norm_num]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    exact net_cost hn hD hd hcard
  let f := fun (i : (Fin D → ℝ) × Finset (BIdx m) × ℝ) (w : Stack m n D) =>
    score w i.1 i.2.1 i.2.2
  have hh : ∀ i ∈ T, ∑ w, exp (f i w) ≤ (Fintype.card (Stack m n D) : ℝ) := by
    rintro ⟨v,s,t⟩ hi
    simp only [T,mem_product,mem_insert,mem_singleton] at hi
    exact score_bound s n v (hs v hi.1) t hi.2.2
  obtain ⟨w,hw⟩ := tests T f _ hh hcost
  refine ⟨w,?_⟩
  intro v hv
  have he : (D:ℝ) = m*(n:ℝ) := by exact_mod_cast hD
  constructor
  · have hhi := hw (v,univ,8) (by simp [T,hv])
    simp only [f,score,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hhi
    norm_num at hhi
    linarith [Nat.cast_nonneg (α := ℝ) D]
  · intro s hs'
    have hlo := hw (v,s,-8) (by simp [T,hv])
    simp only [f,score] at hlo
    norm_num at hlo
    have hc : 512*(m:ℝ) ≤ s.card := by exact_mod_cast hs'
    linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)]

end TruthMines.Results.ProgressionColors.Mixing
