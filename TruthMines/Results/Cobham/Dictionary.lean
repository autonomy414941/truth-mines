module

public import TruthMines.Results.Cobham.Geometric

/-!
# Approximating a coding by a fixed table of words

The entries change with n and have length O(n). Each precision may
use a different concatenation of entries. The shifts in this
concatenation are products of the contraction ratios.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Cobham.Affine

open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open Core.NumberTheory Arith Filter Finset
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)

variable {A X K : Type} [Field K] [NumberField K] [Sampling]

private theorem moderate (x : ℕ → K) (l : ℕ → List A) {M : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hx : ∀ n, height (x n) ≤ C*(l n).length)
    (hl : ∀ᶠ n in along, (l n).length ≤ M*(n+1)) : Moderate x := by
  refine moderate_iff.mpr ⟨C*M*2+1,by positivity,?_⟩
  filter_upwards [hl,(eventually_ge_atTop 1).filter_mono along_le] with n hn hn'
  have hu : ((l n).length : ℝ) ≤ (M : ℝ)*(2*n) := by
    exact_mod_cast hn.trans (Nat.mul_le_mul_left M (show n+1 ≤ 2*n by omega))
  apply (hx n).trans
  apply (mul_le_mul_of_nonneg_left hu hc).trans
  nlinarith only [Nat.cast_nonneg (α := ℝ) n]

variable [Fintype A] (r t : A → K)

theorem table_estimate (hr : ∀ a, r a ≠ 0) {M : ℕ} (l : ℕ → List A)
    (hl : ∀ᶠ n in along, (l n).length ≤ M*(n+1)) :
    Moderate (fun n => value r t (l n)) ∧ (fun n => factor r (l n)) ∈ shifts K := by
  obtain ⟨C,hC,h⟩ := height_bound r t
  refine ⟨moderate _ l hC (fun n => (h _).1) hl,moderate _ l hC (fun n => (h _).2) hl,
    fun _ => factor_ne_zero r hr _,?_⟩
  exact (supported r hr).mono (fun _ hv n => hv (l n))

omit [Fintype A] in
theorem concatenate (b : X → ℕ → List A)
    (hb : ∀ i, (fun n => factor r (b i n)) ∈ shifts K) (l : List X) :
    (fun n => value r t (l.flatMap (fun i => b i n))) ∈
      shifted (fun i n => value r t (b i n)) := by
  let x (i : X) (n : ℕ) := value r t (b i n)
  suffices ∀ s ∈ shifts K, (fun n => value r t (l.flatMap (fun i => b i n))) * s ∈ shifted x by
    simpa using this 1 (shifts K).one_mem
  induction l with
  | nil =>
    intro s _
    have hz : (fun n => value r t (([] : List X).flatMap (fun i => b i n))) = 0 := rfl
    rw [hz,zero_mul]
    exact Submodule.zero_mem _
  | cons i l ih =>
    intro s hs
    convert (shifted x).add_mem (mem_shifted x i hs)
      (ih _ ((shifts K).mul_mem (hb i) hs)) using 1
    funext n
    simp only [x,Pi.mul_apply,Pi.add_apply,List.flatMap_cons,value_append]
    ring

variable [Algebra K ℂ] [Fintype X]

theorem approximable (hr : ∀ a, r a ≠ 0) (u v : ℕ → K)
    {ρ D : ℝ} (hρ : ρ < 1) (hu : ∀ i, ‖algebraMap K ℂ (u i)‖ ≤ ρ)
    (hv : ∀ i, ‖algebraMap K ℂ (v i)‖ ≤ D) (b : X → ℕ → List A) {M : ℕ}
    (hb : ∀ i, ∀ᶠ n in along, (b i n).length ≤ M*(n+1))
    (h : ∀ L : ℕ, ∃ l : List X, ∀ᶠ n in along,
      let w := l.flatMap (fun i => b i n)
      L*n ≤ w.length ∧ (∀ i (hi : i < w.length), r w[i] = u i) ∧
        ∀ i (hi : i < w.length), t w[i] = v i) :
    Approximable K (series u v) := by
  have ht (i : X) := table_estimate r t hr (b i) (hb i)
  refine ⟨X,inferInstance,fun i n => value r t (b i n),fun i => (ht i).1,fun p _ => ?_⟩
  obtain ⟨L,hL⟩ := long_prefix u v hρ hu hv p
  obtain ⟨l,hl⟩ := h L
  let w (n : ℕ) := l.flatMap (fun i => b i n)
  refine ⟨_,concatenate r t b (fun i => (ht i).2) l,?_⟩
  obtain ⟨C,hC,he⟩ := hL (fun n => (w n).length) (hl.mono (fun _ hn => hn.1))
  refine ⟨C,hC,?_⟩
  filter_upwards [hl,he] with n hn he
  simp only [Pi.sub_apply,embed] at he ⊢
  rw [value_prefix r t (w n) u v hn.2.1 hn.2.2]
  exact he

end TruthMines.Cobham.Affine
