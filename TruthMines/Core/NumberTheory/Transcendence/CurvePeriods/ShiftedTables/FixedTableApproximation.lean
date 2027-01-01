module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.Transfer

/-!
# Approximation by a fixed finite collection of blocks

All precisions use the same sequences of moderate height. Shifts may
be added and multiplied afresh at each precision. These approximations
are stable under addition, multiplication and forming finite tuples.
-/

@[expose] public section
noncomputable section

open TruthMines.Core.NumberTheory.Transcendence.ExponentialApproximation

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open Filter
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)
open scoped Topology Classical

variable (K : Type) [Field K] [NumberField K] [Algebra K ℂ] [Sampling]

/-- Approximation with a fixed table of blocks at every precision. -/
def Approximable (z : ℂ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (x : A → ℕ → K), (∀ a, Moderate (x a)) ∧
    ∀ w : ℝ, 0 ≤ w → ∃ p ∈ shifted x, (embed p - fun _ => z) ∈ growth (-w)

theorem Approximable.base (z : K) : Approximable K (algebraMap K ℂ z) := by
  let x : Unit → ℕ → K := fun _ _ => z
  refine ⟨Unit,inferInstance,x,fun _ => Moderate.const z,fun w _ => ⟨x (),block_mem x (),?_⟩⟩
  change (fun _ : ℕ => algebraMap K ℂ z) - _ ∈ _
  rw [sub_self]
  exact Submodule.zero_mem _

variable {K} {z z' : ℂ}

theorem Approximable.add (h : Approximable K z) (h' : Approximable K z') :
    Approximable K (z + z') := by
  obtain ⟨A,_,x,hx,ha⟩ := h
  obtain ⟨B,_,y,hy,hb⟩ := h'
  let u := Sum.elim x y
  refine ⟨A ⊕ B,inferInstance,u,?_,fun w hw => ?_⟩
  · rintro (a|b)
    · exact hx a
    · exact hy b
  obtain ⟨p,hp,he⟩ := ha w hw
  obtain ⟨q,hq,hf⟩ := hb w hw
  have hp' : p ∈ shifted u := shifted_mono (x := x) (fun a => ⟨.inl a,rfl⟩) hp
  have hq' : q ∈ shifted u := shifted_mono (x := y) (fun b => ⟨.inr b,rfl⟩) hq
  refine ⟨p+q,Submodule.add_mem _ hp' hq',?_⟩
  convert (growth (-w)).add_mem he hf using 1
  funext n
  simp only [embed, Pi.add_apply, Pi.sub_apply, map_add]
  ring

theorem Approximable.mul (h : Approximable K z) (h' : Approximable K z') :
    Approximable K (z * z') := by
  obtain ⟨A,_,x,hx,ha⟩ := h
  obtain ⟨B,_,y,hy,hb⟩ := h'
  refine ⟨A × B,inferInstance,(fun i => x i.1 * y i.2),
    fun i => (hx i.1).mul (hy i.2),fun w hw => ?_⟩
  obtain ⟨p,hp,he⟩ := ha w hw
  obtain ⟨q,hq,hf⟩ := hb w hw
  refine ⟨p*q,shifted_mul hp hq,?_⟩
  have hb' : embed q ∈ growth 0 := by
    have hu := (growth 0).add_mem (growth.mono (neg_nonpos.mpr hw) hf) (growth.const z')
    simpa only [sub_add_cancel] using hu
  have h1 := growth.mul he hb'
  have h2 := growth.mul (growth.const z) hf
  rw [add_zero] at h1
  rw [zero_add] at h2
  convert (growth (-w)).add_mem h1 h2 using 1
  funext n
  simp only [embed, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, map_mul]
  ring

def blockAlgebra (K : Type) [Field K] [NumberField K] [Algebra K ℂ] :
    Subalgebra K ℂ where
  carrier := {z | Approximable K z}
  add_mem' := fun h k => Approximable.add h k
  mul_mem' := fun h k => Approximable.mul h k
  algebraMap_mem' := Approximable.base K
  zero_mem' := by simpa using Approximable.base K 0
  one_mem' := by simpa using Approximable.base K 1

theorem common_blocks {D : Type} [Fintype D] {z : D → ℂ} (h : ∀ k, Approximable K (z k)) :
    ∃ (A : Type) (_ : Fintype A) (x : A → ℕ → K), (∀ a, Moderate (x a)) ∧ (∃ a, x a = 1) ∧
      ∀ w : ℝ, 0 ≤ w → ∃ p : D → ℕ → K, (∀ k, p k ∈ shifted x) ∧
        ∀ k, (embed (p k) - fun _ => z k) ∈ growth (-w) := by
  unfold Approximable at h
  choose B fb y hy ha using h
  let _ : ∀ k, Fintype (B k) := fb
  let A := Unit ⊕ ((k : D) × B k)
  let x : A → ℕ → K := Sum.elim (fun _ => 1) (fun i => y i.1 i.2)
  refine ⟨A,inferInstance,x,?_,⟨.inl (),rfl⟩,fun w hw => ?_⟩
  · rintro (_|i)
    · exact Moderate.const 1
    · exact hy i.1 i.2
  choose p hp he using fun k => ha k w hw
  exact ⟨p,fun k => shifted_mono (x := y k) (fun a => ⟨.inr ⟨k,a⟩,rfl⟩) (hp k),he⟩

omit [NumberField K] in
theorem tendsto_approx {p : ℕ → K} {w : ℝ} (hw : 1 ≤ w)
    (h : (embed p - fun _ => z) ∈ growth (-w)) : Tendsto (embed p) along (𝓝 z) := by
  have ht := growth.tendsto_zero (growth.mono (neg_le_neg hw) h)
  simpa only [Pi.sub_apply, sub_add_cancel, zero_add] using ht.add_const z

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
