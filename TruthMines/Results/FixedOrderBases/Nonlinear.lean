module

public import TruthMines.Results.FixedOrderBases.Signed
public import TruthMines.Results.FixedOrderBases.Linear

/-! # A private cyclic block for each critical family -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

open Codec

variable {T I : Type} [Fintype T] {h : ℕ} {P : I → Finset T} {b : Finset I}

private theorem skew_block {i j : I} (hi : i ∈ b) (hj : j ∉ b)
    {x y : T} (hxy : x ≠ y) (W : Finset T) (hx : x ∉ W) (hy : y ∉ W)
    (h₁ : x ∈ P j) (h₂ : y ∈ P i) (h₃ : (P j).erase x ⊆ W) (h₄ : (P i).erase y ⊆ W) :
    Feasible (dim W) P b := by
  intro ε hε n
  let K := starts T W
  obtain ⟨L, hl⟩ := enough_digits (Fintype.card W) K hε
  obtain ⟨a⟩ := schedule_exists (inclusion W) L
  obtain ⟨C, hC⟩ := a.bounded
  let δ := min ε (1 / 2)
  have hd : 0 < δ := lt_min hε (by norm_num)
  let d := Codec.length L K * dim W
  obtain ⟨R, hR, hc, _, hacc⟩ := choose_scale C d n 0 hd
  obtain ⟨E⟩ := exists_codec a hC R
  obtain ⟨e⟩ := E.cyclic (by omega)
  have hn := E.s.npos
  have hq : 0 < E.Q := lt_of_lt_of_le (by positivity) E.Q_bounds.1
  have : NeZero E.Q := ⟨hq.ne'⟩
  let _ := Fintype.ofEquiv (ZMod E.Q) e.symm.toEquiv
  have he : Fintype.card E.G = E.Q := (Fintype.card_congr e.toEquiv).trans (ZMod.card _)
  let A := E.points ∘ designate x y
  have hsize : Fintype.card E.U ^ dim W ≤ E.Q := by
    rw [E.card_U, ← pow_mul]
    exact E.Q_bounds.1
  let B : Layer T (dim W) := ⟨E.Q, E.U, inferInstance, hq, ⟨fun _ => ⟨0, hn⟩⟩,
    hsize, fun i u => e (A i u)⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · change n ≤ Fintype.card E.U
    rw [E.card_U]
    exact (hR.trans E.s.le_N).trans (Nat.le_self_pow (by unfold Codec.length; omega) _)
  · intro f
    change (1 - ε) * E.Q ≤ ((outputs (total (fun i u => e (A i u)) f)).card : ℝ)
    rw [total_equiv]
    have he' : (1 - ε) * E.Q ≤ (1 - δ) * E.Q :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) (by positivity)
    exact he'.trans ((hacc E.s _ E.Q_bounds.2).trans
      (Nat.cast_le.mpr (E.total_count (f.trans (designate x y)))))
  · apply sparse_equiv e A
    intro v
    have hm : (E.s.top : ℝ) ^ d ≤ 2 * E.Q := by
      have hh := hacc E.s (E.s.top ^ d) le_rfl
      have hδ : δ ≤ 1 / 2 := min_le_right _ _
      have ht : (E.s.N - 1) ^ d ≤ E.Q := (Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans
        E.Q_bounds.1
      have hh' := hh.trans (Nat.cast_le.mpr ht)
      rw [Nat.cast_pow] at hh'
      nlinarith [mul_le_mul_of_nonneg_right hδ (show (0 : ℝ) ≤ E.s.top ^ d by positivity)]
    have hs : ((outputs E.skew).card : ℝ) ≤ ε * Fintype.card E.G := by
      rw [he]
      exact E.savings hε ((by omega : 2 ≤ R).trans E.s.le_N) hl hm
    apply (rare_translate (AddMonoidHom.id E.G) Function.surjective_id (v i - v j) _ hs).of_imp
    exact E.signed_support hxy hx hy hi hj h₁ h₂ h₃ h₄ v

theorem feasible_pair {i j : I} (hi : i ∈ b) (hj : j ∉ b)
    (hp : (P i).card < h) (hq : (P j).card < h) (hu : (P i ∪ P j).card = h) :
    Feasible h P b := by
  have hji : ¬P j ⊆ P i := by
    intro hn
    rw [union_eq_left.mpr hn] at hu
    omega
  have hij : ¬P i ⊆ P j := by
    intro hn
    rw [union_eq_right.mpr hn] at hu
    omega
  obtain ⟨x, hx, hx'⟩ := not_subset.mp hji
  obtain ⟨y, hy, hy'⟩ := not_subset.mp hij
  have hxy : x ≠ y := fun he => hx' (he.symm ▸ hy)
  let W := ((P i ∪ P j).erase x).erase y
  have he : dim W = h := by
    rw [dim, Fintype.card_coe]
    unfold W
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm, mem_union_left _ hy⟩),
      card_erase_of_mem (mem_union_right _ hx), hu]
    have hm : 0 < (P i).card := card_pos.mpr ⟨_, hy⟩
    omega
  rw [← he]
  exact skew_block hi hj hxy W (by simp [W]) (by simp [W]) hx hy
    (fun l hl => mem_erase.mpr ⟨fun h => hy' (h ▸ (mem_erase.mp hl).2),
      mem_erase.mpr ⟨(mem_erase.mp hl).1, mem_union_right _ (mem_erase.mp hl).2⟩⟩)
    (fun l hl => mem_erase.mpr ⟨(mem_erase.mp hl).1, mem_erase.mpr
      ⟨fun h => hx' (h ▸ (mem_erase.mp hl).2), mem_union_left _ (mem_erase.mp hl).2⟩⟩)

theorem private_layer [Fintype I] (hp : Critical h P) (hb : b.Nonempty)
    (hb' : ∃ r, r ∉ b) : Feasible h P b := by
  rcases critical_cases hp with hs | ⟨i, j, hij, he, hu⟩
  · exact feasible_linear hp hs hb hb'
  obtain ⟨s, hs⟩ := hb
  obtain ⟨r, hr⟩ := hb'
  apply feasible_pair hs hr (hp.small _) (hp.small _)
  have ht (a : I) : a = i ∨ a = j := by
    have := mem_univ a
    rwa [he, mem_insert, mem_singleton] at this
  have hne : s ≠ r := fun h => hr (h ▸ hs)
  rcases ht s with rfl | rfl <;> rcases ht r with rfl | rfl <;>
    first | contradiction | exact hu | rw [union_comm]; exact hu

end TruthMines.Results.FixedOrderBases
