module

public import TruthMines.Results.SharpBias.Bilinear

/-! Graph coordinates for sections of each input space. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open Finset Submodule
noncomputable section

variable {K A I J P Q L M : Type*} [Field K] [CommRing A] [Algebra K A]
variable [Fintype P] [Fintype Q]
variable [DecidableEq P] [DecidableEq Q]

def frame (e : I ≃ P ⊕ L) (a : L → P → K) (i : I) (p : P) : K :=
  Sum.elim (fun q => if p = q then 1 else 0) (fun l => a l p) (e i)

def rise (e : I ≃ P ⊕ L) (a : L → P → K) (u : P → A) (i : I) : A :=
  ∑ p, frame e a i p • u p

variable (e : I ≃ P ⊕ L) (f : J ≃ Q ⊕ M) (a : L → P → K) (b : M → Q → K)

@[simp] theorem rise_left (u : P → A) (p : P) :
    rise e a u (e.symm (.inl p)) = u p := by
  simp [rise, frame, ite_smul]

@[simp] theorem rise_right (u : P → A) (l : L) :
    rise e a u (e.symm (.inr l)) = ∑ p, a l p • u p := by
  simp [rise, frame]

theorem rise_mem (u : P → A) (i : I) : rise e a u i ∈ lin K u :=
  sum_mem fun p _ => smul_mem _ _ (lin_mem u p)

theorem rise_smul (c : K) (u : P → K) : rise e a (c • u) = c • rise e a u := by
  funext i
  simp [rise, Finset.mul_sum, mul_left_comm]

variable [Fintype I] [Fintype J]

def pull (T : I → J → K) (p : P) (q : Q) : K :=
  ∑ i, ∑ j, T i j * frame e a i p * frame f b j q

theorem pair_pull (T : I → J → K) (u : P → A) (y : Q → A) :
    pair (pull e f a b T) u y = pair T (rise e a u) (rise f b y) := by
  simp only [pair, pull, rise, sum_smul, sum_mul, mul_sum, smul_sum, smul_mul_assoc,
    mul_smul_comm, ← mul_smul, mul_assoc]
  rw [show (∑ p, ∑ q, ∑ i, ∑ j, (T i j * (frame e a i p * frame f b j q)) •
          (u p * y q)) =
      ∑ i, ∑ j, ∑ p, ∑ q, (T i j * (frame e a i p * frame f b j q)) • (u p * y q) by
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  simp [mul_comm]

omit [Fintype I] in
section

def headVec (x : I → A) (p : P) := x (e.symm (.inl p))

def residual (x : I → A) (l : L) :=
  x (e.symm (.inr l)) - rise e a (headVec e x) (e.symm (.inr l))

theorem residual_mem (x : I → A) (l : L) : residual e a x l ∈ lin K x := by
  apply Submodule.sub_mem _ (lin_mem x _)
  exact (lin_le (x := headVec e x) (fun _ => lin_mem x _)) (rise_mem e a _ _)

theorem diff_mem (x : I → A) (i : I) :
    x i - rise e a (headVec e x) i ∈ lin K (residual e a x) := by
  obtain ⟨p | l,rfl⟩ := e.symm.surjective i
  · simp [headVec]
  · exact lin_mem (residual e a x) l

end

theorem pair_sub (T : I → J → K) (x x' : I → A) (v : J → A) :
    pair T (x - x') v = pair T x v - pair T x' v := by
  simp only [pair, Pi.sub_apply, sub_mul, smul_sub, sum_sub_distrib]

theorem pair_smul (T : I → J → K) (x : I → K) (v : J → K) (c d : K) :
    pair T (c • x) (d • v) = c * d * pair T x v := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end
end TruthMines.Results.SharpBias
