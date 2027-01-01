module

public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.ShiftSpace
public import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables.GermBasis

/-!
# Multiplication tables on two bases

For each approximant, multiplication sends the first basis into the
span of the second, with coefficients in the original number field.
The two dimensions have bounded ratio independently of the precision.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables

open Filter Module
open TruthMines.Core.Combinatorics.Words (Sampling standardSampling along along_le sampling_of_frequently)
open scoped Classical

variable {K A D R : Type} [Field K] [Sampling]

private theorem span_mul {s : R → ℕ → K} {p q : ℕ → K}
    (hp : p ∈ Submodule.span K (Set.range s)) {W : Submodule K (Germ along K)}
    (h : ∀ i, atScale (s i * q) ∈ W) : atScale (p * q) ∈ W := by
  induction hp using Submodule.span_induction with
  | mem _ h' => obtain ⟨i,rfl⟩ := h'; exact h i
  | zero => rw [zero_mul, map_zero]; exact W.zero_mem
  | add a b _ _ ha hb => rw [add_mul, map_add]; exact W.add_mem ha hb
  | smul a b _ h => rw [smul_mul_assoc, atScale_smul]; exact W.smul_mem a h

private theorem multiply_block (x : A → ℕ → K) (s : R → ℕ → K) (T : Trim s)
    (a : A) (r : R) :
    atScale (x a * s r) ∈ space (fun i : A × T.I => x i.1 * s (T.idx i.2)) := by
  have hr : atScale (s r) ∈ space s := Submodule.subset_span (Set.mem_range_self r)
  obtain ⟨c,hc⟩ := T.write hr
  have he : atScale (x a * s r) = atScale (∑ i, c i • (x a * s (T.idx i))) := by
    apply atScale_eq.mpr
    filter_upwards [hc] with n hn
    simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  rw [he, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [atScale_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (a,i)))

variable [NumberField K] [Fintype A]

structure Table (x : A → ℕ → K) (p : D → ℕ → K) where
  I : Type
  J : Type
  firstFinite : Fintype I
  secondFinite : Fintype J
  firstNonempty : Nonempty I
  secondNonempty : Nonempty J
  u : I → ℕ → K
  v : J → ℕ → K
  a : J → A
  t : J → ℕ → K
  C : D → I → J → K
  shift : ∀ i, u i ∈ shifts K
  factor : ∀ j, t j ∈ shifts K
  decomp : ∀ j, v j = x (a j) * t j
  left : LinearIndependent K (atScale ∘ u)
  right : LinearIndependent K (atScale ∘ v)
  dim : Fintype.card J ≤ Fintype.card A * (2 * Fintype.card I)
  eval : ∀ᶠ n in along, ∀ k i, (∑ j, C k i j * v j n) = p k n * u i n

attribute [instance] Table.firstFinite Table.secondFinite Table.firstNonempty Table.secondNonempty

theorem make_table_nonzero [Fintype D] {S : Submonoid (ℕ → K)} (hS : S ≤ shifts K)
    (x : A → ℕ → K) (hx : ∃ a, atScale (x a) ≠ 0)
    (p : D → ℕ → K) (hp : ∀ k, p k ∈ shiftedBy S x) :
    ∃ T : Table x p, (∀ i, T.u i ∈ S) ∧ (∀ j, T.t j ∈ S) := by
  obtain ⟨R,hR,s,hs,h⟩ := finite_shifts x p hp
  obtain ⟨m,hm⟩ := stable_rank s
  obtain ⟨L⟩ := can_trim (powerProduct s m)
  obtain ⟨T⟩ := can_trim (powerProduct s (m+1))
  let q := powerProduct s (m+1)
  let y (i : A × T.I) := x i.1 * q (T.idx i.2)
  obtain ⟨V⟩ := can_trim y
  let u := powerProduct s m ∘ L.idx
  have hm' : Fintype.card T.I ≤ 2 * Fintype.card L.I := by rw [T.card,L.card]; exact hm
  have hL : Nonempty L.I := by
    rw [← Fintype.card_pos_iff, L.card]
    exact rank_pos ⟨0,powerProduct_zero ..⟩
  have hT : Nonempty T.I := by
    rw [← Fintype.card_pos_iff, T.card]
    exact rank_pos ⟨0,powerProduct_zero ..⟩
  have hV : Nonempty V.I := by
    obtain ⟨b,hb⟩ := hx
    let i := Classical.arbitrary T.I
    have hne' : atScale (y (b,i)) ≠ 0 := by
      intro hzero
      apply hb
      rw [← map_zero atScale]
      apply atScale_eq.mpr
      rw [← map_zero atScale] at hzero
      have ht : q (T.idx i) ∈ shifts K := hS (powerProduct_mem hs ..)
      filter_upwards [atScale_eq.mp hzero] with n hn
      exact (mul_eq_zero.mp hn).resolve_right (ht.2.1 n)
    have hm : atScale (y (b,i)) ∈ space y := Submodule.subset_span (Set.mem_range_self (b,i))
    rw [← Fintype.card_pos_iff,V.card]
    have : Module.Finite K (space y) := Module.Finite.span_of_finite _ (Set.finite_range _)
    exact (finrank_pos_iff_exists_ne_zero (M := space y)).mpr
      ⟨⟨_,hm⟩,fun h => hne' (congrArg Subtype.val h)⟩
  have hmap (k : D) (i : L.I) : atScale (p k * u i) ∈ space y := by
    refine span_mul (h k) ?_
    rintro ⟨b,r⟩
    obtain ⟨e,he⟩ := advance s m (L.idx i) r
    change atScale (x b * s r * powerProduct s m (L.idx i)) ∈ _
    rw [mul_assoc, he]
    exact multiply_block x q T b e
  choose C hC using fun k i => V.write (hmap k i)
  refine ⟨⟨L.I, V.I, inferInstance, inferInstance, hL, hV, u, y ∘ V.idx,
    (fun j => (V.idx j).1), (fun j => q (T.idx (V.idx j).2)), C,
    (fun _ => hS (powerProduct_mem hs ..)), (fun _ => hS (powerProduct_mem hs ..)),
    (fun _ => rfl), L.li, V.li, ?_, ?_⟩, (fun _ => powerProduct_mem hs ..), (fun _ => powerProduct_mem hs ..)⟩
  · have hb := Fintype.card_le_of_injective V.idx V.inj
    rw [Fintype.card_prod] at hb
    exact hb.trans (Nat.mul_le_mul_left _ hm')
  · exact eventually_all.mpr fun k => eventually_all.mpr fun i => hC k i

theorem make_table_over [Fintype D] {S : Submonoid (ℕ → K)} (hS : S ≤ shifts K)
    (x : A → ℕ → K) (hx : ∃ a, x a = 1)
    (p : D → ℕ → K) (hp : ∀ k, p k ∈ shiftedBy S x) :
    ∃ T : Table x p, (∀ i, T.u i ∈ S) ∧ (∀ j, T.t j ∈ S) := by
  obtain ⟨a,ha⟩ := hx
  exact make_table_nonzero hS x ⟨a, by rw [ha,map_one]; exact one_ne_zero⟩ p hp

theorem make_table [Fintype D] (x : A → ℕ → K) (hx : ∃ a, x a = 1)
    (p : D → ℕ → K) (hp : ∀ k, p k ∈ shifted x) : Nonempty (Table x p) := by
  obtain ⟨T,_⟩ := make_table_over le_rfl x hx p hp
  exact ⟨T⟩

end TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.ShiftedTables
