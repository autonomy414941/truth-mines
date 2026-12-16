import TruthMines.ExponentialRank.Box
import TruthMines.SharpBias.Indicators

/-! Interpolation on an arbitrary subset of a finite field grid. -/

namespace TruthMines.ExponentialRank
open SharpBias Finset Submodule Module
noncomputable section

variable {F K I Ω : Type} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Fintype I] [Fintype Ω]

def coordinate (K : Type) [Field K] [Algebra F K] (x : Ω → I → F) (i : I) (w : Ω) : K :=
  algebraMap F K (x w i)

theorem interpolate (x : Ω → I → F) (hx : Function.Injective x) :
    (⨆ n : ℕ, lin K (coordinate K x) ^ n) = ⊤ := by
  classical
  let V := lin K (coordinate K x)
  let W := ⨆ n : ℕ, V ^ n
  have h₁ : (1 : Ω → K) ∈ W := by
    apply (le_iSup (fun n : ℕ => V ^ n) 0)
    rw [pow_zero]
    exact one_le.mp le_rfl
  have hr : V * W ≤ W := by
    rw [show W = ⨆ n : ℕ, V ^ n from rfl, Submodule.mul_iSup]
    apply iSup_le
    intro n
    rw [← pow_succ']
    exact le_iSup (fun n : ℕ => V ^ n) _
  have ha : ∀ i, coordinate K x i ∈ acts W :=
    fun i w hw => hr (mul_mem_mul (lin_mem _ i) hw)
  let δ : Ω → Ω → K := fun v w => if w = v then 1 else 0
  have hm : ∀ v, δ v ∈ acts W := by
    intro v
    let g : I → Ω → K := fun i =>
      1 - (coordinate K x i - algebraMap K (Ω → K) (algebraMap F K (x v i))) ^
        (Fintype.card F - 1)
    have he : δ v = ∏ i, g i := by
      funext w
      rw [prod_apply]
      by_cases hw : w = v
      · have hpos : Fintype.card F - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
        simp [δ, g, coordinate, hw, hpos, Pi.algebraMap_apply]
      · obtain ⟨i,hi⟩ := Function.ne_iff.mp (hx.ne hw)
        have hh := FiniteField.pow_card_sub_one_eq_one (x w i - x v i) (sub_ne_zero.mpr hi)
        rw [prod_eq_zero (mem_univ i)]
        · simp [δ, hw]
        · simp only [g, coordinate, Pi.sub_apply, Pi.pow_apply, Pi.algebraMap_apply, Pi.one_apply,
            Algebra.algebraMap_self_apply, ← map_sub, ← map_pow, hh, map_one, sub_self]
    rw [he]
    exact prod_mem fun i _ => sub_mem (one_mem _)
      (pow_mem (sub_mem (ha i) ((acts W).algebraMap_mem _)) _)
  apply top_unique
  intro f _
  have he : f = ∑ v, f v • δ v := by
    funext w
    simp [δ, Finset.sum_apply, mul_ite]
  rw [he]
  apply Submodule.sum_mem
  intro v _
  exact W.smul_mem _ (by simpa using show δ v * 1 ∈ W from hm v _ h₁)

variable {S J P L O : Type} [Fintype P] [DecidableEq P] [Fintype S] [Fintype J]
variable [Fintype O] [Fintype L] [IsAlgClosed K]

theorem section_count {d : ℕ} (hs : Fintype.card S = d+1) (hp : 0 < Fintype.card P)
    {e : I ≃ P ⊕ L} {b : L → P → K} {a : J → S → I} {T : O → J → K}
    (ht : ∀ u : P → K, (∀ o, value a (T o) (rise e b u) = 0) → u = 0)
    (x : Ω → I → F) (hx : Function.Injective x)
    (hz : ∀ o, value a (T o) (coordinate K x) = 0) :
    Fintype.card Ω ≤ Fintype.card F ^ Fintype.card L *
      ((d+1) * Fintype.card P).choose (Fintype.card P) := by
  let v := coordinate K x
  let z := residual e b v
  let y := fun i : Option P => i.elim (1 : Ω → K) (headVec e v)
  let k := d * Fintype.card P
  obtain ⟨B,hB,hinc,hbound⟩ := box_bound (K := K) z (Fintype.card F) y k
  have hu : lin K (headVec e v) ≤ lin K y := lin_le fun i => lin_mem y (some i)
  have h₁ : 1 ≤ lin K y := Submodule.one_le.mpr (lin_mem y none)
  have hf : ∀ i, z i ^ Fintype.card F ∈ lin K v := by
    intro i
    refine lin_frob Fintype.card_pos (fresh F) ?_ (residual_mem e b v i)
    intro j
    funext w
    simp only [v, coordinate, Pi.pow_apply, ← map_pow, FiniteField.pow_card]
  have hw : (⨆ n : ℕ, lin K v ^ n) ≤ B := by
    refine iSup_le fun n => le_trans ?_ hinc
    exact power_box Fintype.one_lt_card (residual_mem e b v) hf (head_le e v) hu h₁
      (fun _ hm => reduce_power hs hp hm ht hz) (split_power e b v) n
  rw [show v = coordinate K x from rfl, interpolate x hx] at hw
  have he : B = ⊤ := top_unique hw
  rw [he, finrank_top, Module.finrank_pi, Fintype.card_option,
    show Fintype.card P + 1 + k - 1 = k + Fintype.card P by omega, Nat.choose_symm_add] at hbound
  rwa [Nat.succ_mul]

end
end TruthMines.ExponentialRank
