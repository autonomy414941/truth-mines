/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SharpInseparableSlice.Layers
public import TruthMines.Core.Combinatorics.UniformIntegerCoupling.Uniform
import Mathlib.Tactic

/-! Coupling arbitrary uniform digit layers whose row sums add to the
total column capacity. Each pair-column update has the correct one-row
conditional marginal. A stationary *joint* distribution therefore
projects to each uniform row law. -/

@[expose] public section
namespace TruthMines.Results.SharpInseparableSlice.LayerCoupling

open Finset FiniteWeights Layers
open TruthMines.Core.Combinatorics.UniformIntegerCoupling
open scoped Classical

noncomputable section

variable {I : Type} [Fintype I]

def Mat (r M : ℕ) (s : I → ℕ) :=
  {x : ∀ i, Row r M (s i) // ∀ j, ∑ i, val (x i) j = M}

instance {r M : ℕ} {s : I → ℕ} : Fintype (Mat r M s) := by
  unfold Mat
  infer_instance

variable {r M : ℕ} {s : I → ℕ}

def row (X : Mat r M s) (i : I) : Row r M (s i) := X.val i

theorem col_sum (X : Mat r M s) (j : Fin r) : ∑ i, val (row X i) j = M :=
  X.prop j

/-- A matrix with these margins exists even when some row totals or the
column capacity vanish. Partition the actual finite array of column
positions into blocks of the prescribed row cardinalities. -/
theorem mat_nonempty (hs : ∑ i, s i = r*M) : Nonempty (Mat r M s) := by
  classical
  let e : (Σ i : I, Fin (s i)) ≃ Fin r × Fin M := Fintype.equivOfCardEq (by simpa using hs)
  let A (i : I) (j : Fin r) : ℕ :=
    (univ.filter (fun k : Fin (s i) => (e ⟨i,k⟩).1 = j)).card
  have hrow (i : I) : ∑ j, A i j = s i := by
    simpa [A] using sum_card_fiberwise_eq_card_filter
      (univ : Finset (Fin (s i))) (univ : Finset (Fin r)) (fun k => (e ⟨i,k⟩).1)
  have hcol (j : Fin r) : ∑ i, A i j = M := by
    classical
    unfold A
    simp only [card_eq_sum_ones,sum_filter]
    rw [← Fintype.sum_sigma']
    rw [e.sum_comp (fun z : Fin r × Fin M => if z.1=j then (1:ℕ) else 0)]
    rw [Fintype.sum_prod_type]
    simp
    have he (x : Fin r) : (if x=j then (univ : Finset (Fin M)) else ∅).card =
        if x=j then M else 0 := by split_ifs <;> simp
    simp_rw [he]
    simp
  let x (i : I) : Row r M (s i) :=
    ⟨fun j => ⟨A i j,Nat.lt_succ_of_le
      ((single_le_sum (f := fun i => A i j) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (hcol j))⟩,
      hrow i⟩
  exact ⟨⟨x,fun j => hcol j⟩⟩

private theorem widths_of_pair (b : I → ℕ) (hb : ∑ i, b i = 2*M) :
    Widths (M-∑ i, lower M (b i)) (fun i => width M (b i)) := by
  classical
  have hcap (i : I) : b i ≤ 2*M :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hb
  have hsum : 2*(∑ i, lower M (b i)) + ∑ i, width M (b i) = 2*M := by
    rw [mul_sum,← sum_add_distrib,← hb]
    exact sum_congr rfl fun i _ => lower_width (hcap i)
  constructor
  · intro i
    by_cases h : ∃ a, M < b a
    · obtain ⟨a,ha⟩ := h
      have hothers (j : I) (hja : j ≠ a) : b j ≤ 2*M-b a := by
        have hle := single_le_sum (s := univ.erase a) (f := b)
          (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hja,mem_univ j⟩)
        have ht := sum_erase_add univ b (mem_univ a)
        rw [hb] at ht
        omega
      have hsumL : (∑ j, lower M (b j)) = lower M (b a) := by
        refine sum_eq_single a (fun j _ hja => ?_) (by simp)
        have hj := hothers j hja
        unfold lower
        omega
      rw [hsumL]
      have hca := hcap a
      by_cases hia : i=a
      · subst i
        change b a-2*(b a-M)≤ M-(b a-M)
        omega
      · have hi := hothers i hia
        change b i-2*(b i-M)≤ M-(b a-M)
        omega
    · have hg (j : I) : b j ≤ M := by
        by_contra! h'
        exact h ⟨j,h'⟩
      have hl (j : I) : lower M (b j)=0 := Nat.sub_eq_zero_of_le (hg j)
      simpa [width,hl] using hg i
  · change (∑ i,width M (b i))=2*(M-∑ i,lower M (b i))
    omega

private theorem mass_ext {A : Type*} [Fintype A] {μ ν : A → ℝ}
    (h : ∀ g : A → ℝ, (∑ a, μ a*g a) = ∑ a, ν a*g a) : μ=ν := by
  classical
  funext a
  simpa [mul_ite] using h (fun b => if b=a then 1 else 0)

/-- There is a simultaneous two-column update on the constrained
matrices. Each row projects to its own ordinary uniform pair update;
the projection does not depend on the other rows. -/
theorem pair_update (hm : 2 ≤ Fintype.card I) (X : Mat r M s) (j k : Fin r) :
    ∃ P : Mat r M s → ℝ, IsMass P ∧
      ∀ i, push (fun Y => row Y i) P = rowPair j k (row X i) := by
  classical
  by_cases hjk : j=k
  · refine ⟨push (fun _ : Unit => X) (uniform Unit),push_mass _ uniform_mass,?_⟩
    intro i
    rw [push_comp,rowPair,dif_pos hjk]
    rfl
  let b (i : I) := pairTotal (row X i) j k
  let l (i : I) := lower M (b i)
  let h (i : I) := width M (b i)
  let D := M - ∑ i, l i
  have hb : ∑ i, b i = 2*M := by
    simp only [b,pairTotal,sum_add_distrib,col_sum,two_mul]
  have hw : Widths D h := widths_of_pair b hb
  obtain ⟨F,w,hw0,hw1,hw2,hw3⟩ := exists_simplex_weights hm hw
  have hsum : 2*(∑ i, l i)+(∑ i, h i) = 2*M := by
    rw [mul_sum,← sum_add_distrib,← hb]
    exact sum_congr rfl fun i _ => lower_width (pairTotal_le (row X i) j k)
  have hL : ∑ i, l i ≤ M := by omega
  let a (e : ↑F) (i : I) : Fin (h i+1) :=
    ⟨e.val i,Nat.lt_succ_of_le ((hw2 e.val e.prop).2 i)⟩
  let f (e : ↑F) : Mat r M s := by
    let y (i : I) := redistribute (row X i) hjk (a e i)
    have hj : ∑ i, val (y i) j = M := by
      simp only [y,redistribute_first]
      change (∑ i, (l i+(a e i).val))=M
      rw [sum_add_distrib]
      have he : (∑ i,(a e i).val)=D := (hw2 e.val e.prop).1
      rw [he]
      omega
    refine ⟨y,fun t => ?_⟩
    by_cases htj : t=j
    · subst t
      exact hj
    by_cases htk : t=k
    · subst t
      simp only [y,redistribute_second]
      have hle (i : I) : l i+(a e i).val ≤ b i := by
        have hh := lower_width (pairTotal_le (row X i) j k)
        change 2*l i+h i=b i at hh
        have ha := Nat.lt_succ_iff.mp (a e i).isLt
        omega
      change (∑ i, (b i-(l i+(a e i).val)))=M
      rw [sum_tsub_distrib _ (fun i _ => hle i),hb,sum_add_distrib]
      have hs : (∑ i, (a e i).val)=D := (hw2 e.val e.prop).1
      omega
    simp only [y,redistribute_other _ hjk _ htj htk,col_sum]
  let μ : ↑F → ℝ := fun e => w e.val
  have hμ : IsMass μ := by
    refine ⟨fun e => hw0 _ e.prop,?_⟩
    change (∑ e : ↑F, w e.val)=1
    rw [← F.attach_eq_univ,F.sum_attach]
    exact hw1
  refine ⟨push f μ,push_mass f hμ,?_⟩
  intro i
  rw [push_comp,rowPair,dif_neg hjk]
  apply mass_ext
  intro g
  rw [sum_push_mul,sum_push_mul]
  let g₀ (t : ℕ) : ℝ :=
    if ht : t < h i+1 then g (redistribute (row X i) hjk ⟨t,ht⟩) else 0
  have he (e : ↑F) : g (row (f e) i)=g₀ (e.val i) := by
    unfold g₀
    have ht := (a e i).isLt
    rw [dif_pos ht]
    rfl
  calc
    (∑ e : ↑F, μ e * g (row (f e) i)) =
        ∑ e ∈ F, w e * g₀ (e i) := by
      simp only [Function.comp_apply,he,μ]
      rw [← F.attach_eq_univ]
      exact F.sum_attach (fun e => w e*g₀ (e i))
    _ = prefixSum g₀ (h i) / (h i+1 : ℝ) := hw3 i g₀
    _ = ∑ a : Fin (h i+1), uniform (Fin (h i+1)) a *
          g (redistribute (row X i) hjk a) := by
      unfold prefixSum
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [uniform,Fintype.card_fin,Nat.cast_add,Nat.cast_one,← div_eq_inv_mul,← sum_div]
      congr 1
      apply sum_congr rfl
      intro a _
      unfold g₀
      rw [dif_pos a.isLt]

/-- Uniform marginals on prescribed row-sum layers, with every column
sum equal to its capacity. -/
theorem exists_uniform_layers (hr : 0 < r) (hm : 2 ≤ Fintype.card I)
    (hs : ∑ i, s i = r*M) :
    ∃ μ : Mat r M s → ℝ, IsMass μ ∧
      ∀ i, push (fun X => row X i) μ = uniform (Row r M (s i)) := by
  classical
  letI : Nonempty (Mat r M s) := mat_nonempty hs
  choose P hP hproj using fun (X : Mat r M s) (j k : Fin r) => pair_update hm X j k
  let K (X Y : Mat r M s) : ℝ :=
    (∑ a : Fin r × Fin r, P X a.1 a.2 Y) / (Fintype.card (Fin r × Fin r) : ℝ)
  have hK (X : Mat r M s) : IsMass (K X) := by
    refine ⟨fun Y => div_nonneg (sum_nonneg fun a _ => (hP X a.1 a.2).1 Y)
      (Nat.cast_nonneg _),?_⟩
    unfold K
    rw [← sum_div,sum_comm]
    simp_rw [fun a : Fin r × Fin r => (hP X a.1 a.2).2]
    have hn : (Fintype.card (Fin r × Fin r) : ℝ) ≠ 0 := by simp [Nat.ne_of_gt hr]
    simpa [Finset.sum_const,nsmul_eq_mul] using div_self hn
  have hcompat (i : I) (X : Mat r M s) :
      push (fun Y => row Y i) (K X) = rowKernel (row X i) := by
    funext y
    unfold push rowKernel
    have he (Y : Mat r M s) : (if row Y i=y then K X Y else 0) =
        (∑ a : Fin r × Fin r, if row Y i=y then P X a.1 a.2 Y else 0) /
          (Fintype.card (Fin r × Fin r) : ℝ) := by
      by_cases h : row Y i=y <;> simp [h,K]
    simp_rw [he]
    rw [← sum_div,sum_comm]
    congr 1
    apply sum_congr rfl
    intro a _
    exact congrFun (hproj X a.1 a.2 i) y
  obtain ⟨μ,hμ,hstat⟩ := exists_stationary K hK
  refine ⟨μ,hμ,fun i => ?_⟩
  let g := fun X : Mat r M s => row X i
  letI : Nonempty (Row r M (s i)) := ⟨g (Classical.choice inferInstance)⟩
  have hrow : act rowKernel (push g μ) = push g μ := by
    rw [← push_act_eq_act_push g K rowKernel (hcompat i),hstat]
  exact stationary_eq_uniform rowKernel (rowKernel_mass hr) rowKernel_symm
    rowKernel_connected (push_mass _ hμ) hrow

end
end TruthMines.Results.SharpInseparableSlice.LayerCoupling
