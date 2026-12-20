module

public import TruthMines.Green25.Box
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Transferring midpoint avoidance to all intervals

One translation is chosen at each step. A single averaging argument bounds
both the number of uncovered vertices and the number of possible new sums.
In particular no comparability of the box size and the interval is needed.
-/

@[expose] public section

open Finset

namespace TruthMines.Green25
noncomputable section

/-- All sums of distinct same-colored integers from 1 through N. -/
def sums {α : Type} (N : ℕ) (c : ℕ → α) : Finset ℕ := by
  classical
  exact (Icc 1 (2 * N)).filter fun s =>
    ∃ x ∈ Icc 1 N, ∃ y ∈ Icc 1 N, x ≠ y ∧ c x = c y ∧ x + y = s

variable {N T A n L d u : ℕ} {E : Finset ℕ}

private def hits (U E : Finset ℕ) (f : ℕ → ℕ) (t : ℕ) : Finset ℕ :=
  U.filter fun x => f x + t ∈ E

private theorem total_hits (U E : Finset ℕ) (f : ℕ → ℕ) (T : ℕ) :
    ∑ t ∈ range T, (hits U E f t).card ≤ U.card * E.card := by
  simp only [hits, card_filter]
  rw [sum_comm]
  apply le_trans _ (le_of_eq (sum_const_nat (s := U) (f := fun _ => E.card) (fun _ _ => rfl)))
  apply sum_le_sum
  intro i _
  rw [← card_filter]
  exact card_le_card_of_injOn (fun t => f i + t) (fun _ ht => (mem_filter.mp ht).2)
    (fun _ _ _ _ he => Nat.add_left_cancel he)

private def targets (N : ℕ) (E : Finset ℕ) := hits (Icc 1 (2*N)) E (fun s => s/2)

private theorem step (hN : 0 < N) (hs : (2 + 2*A*n) * E.card < T) (U : Finset ℕ) :
    ∃ t < T, 2 * (hits U E id t).card ≤ U.card ∧ A*n * (targets N E t).card < N := by
  let W := fun t => N * 2 * (hits U E id t).card + (U.card + 1) * (A*n) * (targets N E t).card
  have hh : ∑ t ∈ range T, (targets N E t).card ≤ 2*N * E.card := by
    simpa [targets, Nat.card_Icc] using total_hits (Icc 1 (2*N)) E (fun s => s/2) T
  have he : ∑ t ∈ range T, W t < ∑ _t ∈ range T, N * (U.card+1) := by
    unfold W
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, smul_eq_mul]
    calc
      _ ≤ N * 2 * (U.card * E.card) + (U.card+1) * (A*n) * (2*N * E.card) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (total_hits U E id T)) (Nat.mul_le_mul_left _ hh)
      _ ≤ (2 + 2*A*n) * E.card * (N * (U.card+1)) := by
        apply le_trans (Nat.le_add_right _ (2*N*E.card))
        exact le_of_eq (by ring)
      _ < _ := Nat.mul_lt_mul_of_pos_right hs (by positivity)
  obtain ⟨t, ht, hw⟩ := exists_lt_of_sum_lt he
  unfold W at hw
  refine ⟨t, mem_range.mp ht, ?_, ?_⟩
  · have hm := lt_of_le_of_lt (Nat.le_add_right _ _) hw
    rw [mul_assoc] at hm
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hm)
  · have hm := lt_of_le_of_lt (Nat.le_add_left _ _) hw
    rw [mul_assoc, mul_comm N] at hm
    exact Nat.lt_of_mul_lt_mul_left hm

private theorem cover (hN : 0 < N) (hs : (2 + 2*A*n) * E.card < T)
    (m : ℕ) (U : Finset ℕ) (hu : U.card < 2^m) :
    ∃ t : Fin m → ℕ, (∀ i, t i < T ∧ A*n * (targets N E (t i)).card < N) ∧
      ∀ x ∈ U, ∃ i, x + t i ∉ E := by
  induction m generalizing U with
  | zero =>
    have he : U = ∅ := card_eq_zero.mp (by simpa using hu)
    exact ⟨Fin.elim0, by simp [he]⟩
  | succ m ih =>
    obtain ⟨a, ha, hm, hb⟩ := step hN hs U
    rw [pow_succ'] at hu
    obtain ⟨t, ht, hh⟩ := ih (hits U E id a) (Nat.lt_of_mul_lt_mul_left (hm.trans_lt hu))
    refine ⟨Fin.cons a t, ?_, ?_⟩
    · exact Fin.cases (by simpa using And.intro ha hb) (fun i => by simpa using ht i)
    intro x hx
    by_cases h : x + a ∈ E
    · obtain ⟨i, hi⟩ := hh x (mem_filter.mpr ⟨hx, h⟩)
      exact ⟨i.succ, by simpa using hi⟩
    · exact ⟨0, by simpa using h⟩

private theorem count_sums {α : Type} (c : ℕ → α) (t : Fin n → ℕ)
    (ht : ∀ i, A*n * (targets N E (t i)).card < N) (hn : 0 < n)
    (hs : ∀ x ∈ Icc 1 N, ∀ y ∈ Icc 1 N, x ≠ y → c x = c y →
      ∃ i, (x+y)/2 + t i ∈ E) :
    A * (sums N c).card < N := by
  classical
  have hsub : sums N c ⊆ univ.biUnion (fun i => targets N E (t i)) := by
    intro s h
    simp only [sums, mem_filter] at h
    obtain ⟨hm, x, hx, y, hy, hxy, he, rfl⟩ := h
    obtain ⟨i, hi⟩ := hs x hx y hy hxy he
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hm, hi⟩⟩
  have hp : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  have ht' := sum_lt_sum_of_nonempty hp (fun i _ => ht i)
  rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm A,
      mul_assoc] at ht'
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ ((card_le_card hsub).trans card_biUnion_le))
    (Nat.lt_of_mul_lt_mul_left ht')

/-- Transfer to any interval of at most half the box volume. -/
theorem transfer (hN : 0 < N) (hn : 0 < L*d) (hb : 2*N ≤ (2^L)^d)
    (hd : d = u*L^2) (D : Finset (Box L d)) (p : Box L d → Palette u L d)
    (hp : ∀ x y, x ∉ D → y ∉ D → x ≠ y → p x = p y →
      ∃ z ∈ D, (finFunctionFinEquiv x).val + (finFunctionFinEquiv y).val =
        2 * (finFunctionFinEquiv z).val)
    (hs : 2 * ((2 + 2*A*(L*d)) * D.card) < (2^L)^d) :
    ∃ c : ℕ → Fin (L*d * 2^(9*d)), A * (sums N c).card < N := by
  let M := (2^L)^d
  let E := D.image (fun x => (finFunctionFinEquiv x).val)
  let T := M - N
  have he : (2 + 2*A*(L*d)) * E.card < T := by
    have hu : E.card ≤ D.card := card_image_le
    have := Nat.mul_le_mul_left (2 + 2*A*(L*d)) hu
    unfold T M
    omega
  have hsize : (Icc 1 N).card < 2^(L*d) := by
    rw [Nat.card_Icc, pow_mul]
    omega
  obtain ⟨t, ht, hc⟩ := cover hN he _ _ hsize
  have hi : ∀ x : ℕ, ∃ i : Fin (L*d), x ∈ Icc 1 N → x + t i ∉ E := by
    intro x
    by_cases hx : x ∈ Icc 1 N
    · obtain ⟨i, hi⟩ := hc x hx
      exact ⟨i, fun _ => hi⟩
    · exact ⟨⟨0, hn⟩, fun h => (hx h).elim⟩
  choose i hi using hi
  let v : ℕ → Box L d := fun x => finFunctionFinEquiv.symm
    ⟨(x + t (i x)) % M, Nat.mod_lt _ (by unfold M; positivity)⟩
  have hv (x) (hx : x ∈ Icc 1 N) : (finFunctionFinEquiv (v x)).val = x + t (i x) := by
    simp only [v, Equiv.apply_symm_apply]
    apply Nat.mod_eq_of_lt
    have hu := (ht (i x)).1
    have hw := (mem_Icc.mp hx).2
    unfold T at hu
    omega
  have hout (x) (hx : x ∈ Icc 1 N) : v x ∉ D :=
    fun h => hi x hx (mem_image.mpr ⟨v x, h, hv x hx⟩)
  let c := fun x => (i x, p (v x))
  have hg : A * (sums N c).card < N := by
    apply count_sums c t (E := E) (fun j => (ht j).2) hn
    intro x hx y hy hne hxy
    have hi' : i x = i y := congrArg Prod.fst hxy
    have hne' : v x ≠ v y := by
      intro heq
      have hh' := hv x hx
      rw [heq, hv y hy, hi'] at hh'
      exact hne (by omega)
    obtain ⟨z, hz, heq⟩ := hp _ _ (hout x hx) (hout y hy) hne' (congrArg Prod.snd hxy)
    rw [hv x hx, hv y hy, hi'] at heq
    exact ⟨i y, mem_image.mpr ⟨z, hz, by omega⟩⟩
  let e := Fintype.equivFin (Fin (L*d) × Palette u L d)
  have hc' : sums N (e ∘ c) = sums N c := by
    ext s
    simp [sums, e.injective.eq_iff]
  have hw : Fintype.card (Fin (L*d) × Palette u L d) = L*d * 2^(9*d) := by
    rw [Fintype.card_prod, Fintype.card_fin, palette_size hd]
  rw [← hw]
  exact ⟨e ∘ c, hc'.symm ▸ hg⟩

end
end TruthMines.Green25
