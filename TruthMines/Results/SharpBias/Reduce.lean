module

public import TruthMines.Results.SharpBias.Grid
public import TruthMines.Results.SharpBias.Planes

/-! A q-grid intersected with a bilinear system. Products of degree k in
the second variables only need the residual first coordinates as coefficients. -/

@[expose] public section

namespace TruthMines.Results.SharpBias
open Finset Submodule
noncomputable section

variable {K A I J O P Q L M : Type*} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
variable [Fintype I] [Fintype J] [Fintype O] [Fintype P] [Fintype Q]
variable [DecidableEq P] [DecidableEq Q]
variable {e : I ≃ P ⊕ L} {f : J ≃ Q ⊕ M} {a : L → P → K} {b : M → Q → K}
  {T : O → I → J → K} {x : I → A} {y : Q → A} {k : ℕ}

theorem reduce_first (hk : Fintype.card P ≤ k + 1)
    (ht : Nonsingular (fun o => pull e f a b (T o)))
    (hz : ∀ o, pair (T o) x (rise f b y) = 0) :
    lin K x * lin K y ^ (k+1) ≤ lin K (residual e a x) * lin K y ^ (k+1) := by
  let z := residual e a x
  let u := headVec e x
  have hp : ∀ o, pair (pull e f a b (T o)) u y ∈ lin K z * lin K y := by
    intro o
    rw [pair_pull]
    have h : pair (T o) (x - rise e a u) (rise f b y) ∈ lin K z * lin K y := by
      exact sum_mem fun i _ => sum_mem fun j _ =>
        smul_mem _ _ (mul_mem_mul (diff_mem e a x i) (rise_mem f b y j))
    rw [pair_sub, hz, zero_sub] at h
    simpa using h
  have hc := compress ht hk hp
  have hx : lin K x ≤ lin K z ⊔ lin K u := by
    apply lin_le
    intro i
    have hh := Submodule.add_mem_sup (diff_mem e a x i) (rise_mem e a u i)
    simpa [u] using hh
  have h₁ : lin K x * lin K y ^ (k+1) ≤ (lin K z ⊔ lin K u) * lin K y ^ (k+1) :=
    mul_le.mpr fun _ h _ hl => mul_mem_mul (hx h) hl
  refine h₁.trans ?_
  rw [Submodule.sup_mul]
  exact sup_le le_rfl hc

omit [IsAlgClosed K] [Fintype I] in
theorem lin_frob {q : ℕ} (hq : 0 < q) (hadd : ∀ r s : A, (r+s)^q = r^q + s^q)
    (hfix : ∀ i, x i ^ q = x i) {v : A} (hv : v ∈ lin K x) : v ^ q ∈ lin K x := by
  induction hv using Submodule.span_induction with
  | mem _ he => obtain ⟨i,rfl⟩ := he; rw [hfix]; exact lin_mem x i
  | zero => simp [hq.ne']
  | add v w _ _ hv hw => rw [hadd]; exact add_mem hv hw
  | smul r v _ hv => rw [smul_pow]; exact smul_mem _ _ hv

theorem grid_bound [Fintype L] (hk : Fintype.card P ≤ k + 1)
    (ht : Nonsingular (fun o => pull e f a b (T o)))
    (hz : ∀ o, pair (T o) x (rise f b y) = 0)
    {q : ℕ} (hq : 1 < q) (hadd : ∀ r s : A, (r+s)^q = r^q + s^q)
    (hfix : ∀ i, x i ^ q = x i) :
    ∃ B : Submodule K A, Module.Finite K B ∧
      Module.finrank K B ≤ q ^ Fintype.card L * (Fintype.card Q + k + 1 - 1).choose (k+1) ∧
      ∃ W : Submodule K A, W ≤ B ∧ lin K y ^ (k+1) ≤ W ∧ ∀ i, x i ∈ acts W := by
  let z := residual e a x
  obtain ⟨B,hB,hle,hd⟩ := box_bound (K := K) z q y (k+1)
  have hc := reduce_first hk ht hz
  have hpow : ∀ i, ∀ u ∈ lin K y ^ (k+1), z i ^ q * u ∈ lin K z * lin K y ^ (k+1) :=
    fun i _ hu => hc (mul_mem_mul (lin_frob (by omega) hadd hfix (residual_mem e a x i)) hu)
  exact ⟨B, hB, by simpa [add_assoc] using hd, _, hle, box_mem (by omega) _,
    fun i => acts_box hq hpow (fun _ hu => hc (mul_mem_mul (lin_mem x i) hu))⟩

end
end TruthMines.Results.SharpBias
