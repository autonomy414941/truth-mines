module
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Splitting columns and solving partial systems

Tag every entry by its position in the row. Split the fibres of this finer map
into consecutive groups of at most sixteen. Any old unique neighbour remains
unique, and any set of rows with more than twice its size in neighbours peels.
-/

namespace TruthMines.Results.DistributedReadoutBarrier

open Finset

variable {n : ℕ}

private theorem split_fibres (f : Slot n → Fin n) :
    ∃ p : Slot n → Wire n, (∀ i j, p i = p j → i.2 = j.2 ∧ f i = f j) ∧
      ∀ v, (univ.filter fun i => p i = v).card ≤ 16 := by
  classical
  let T := Fin 4 × Fin n
  let tag : Slot n → T := fun i => (i.2, f i)
  let L (a : T) := univ.filter fun i => tag i = a
  let rank (a : T) (i : ↥(L a)) := ((Fintype.equivFin ↥(L a)) i).val
  have rank_lt (a : T) (i : ↥(L a)) : rank a i < (L a).card := by
    simpa [rank] using ((Fintype.equivFin ↥(L a)) i).isLt
  let r (i : Slot n) := rank (tag i) ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have r_inj (i j : Slot n) (he : tag i = tag j) (h : r i = r j) : i = j := by
    let a := tag j
    let x : ↥(L a) := ⟨i, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    let y : ↥(L a) := ⟨j, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hx : r i = rank a x := by
      have hh (b : T) (hb : tag i = b) :
          r i = rank b ⟨i, mem_filter.mpr ⟨mem_univ _, hb⟩⟩ := by
        subst b
        rfl
      exact hh _ he
    have hxy : rank a x = rank a y := hx.symm.trans h
    exact congrArg Subtype.val ((Fintype.equivFin ↥(L a)).injective (Fin.ext hxy))
  let B := Σ a : T, Fin ((L a).card / 16 + 1)
  have hL : ∑ a : T, (L a).card = 64*n := by
    unfold L
    rw [sum_card_fiberwise_eq_card_filter]
    simp [Slot, Row]
    ring
  have hB : Fintype.card B ≤ Fintype.card (Wire n) := by
    have h : 16 * (∑ a : T, (L a).card / 16) ≤ 64*n := by
      rw [mul_sum, ← hL]
      exact sum_le_sum fun _ _ => Nat.mul_div_le _ _
    simp only [B, Fintype.card_sigma, Fintype.card_fin, sum_add_distrib, sum_const, card_univ,
      nsmul_eq_mul, Nat.cast_id, mul_one, T, Wire, Fintype.card_prod]
    change (∑ a : T, (L a).card / 16) + 4*n ≤ 8*n
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hB
  let b (i : Slot n) : B :=
    ⟨tag i, ⟨r i / 16, by
      have : r i < (L (tag i)).card := rank_lt _ _
      omega⟩⟩
  let p (i : Slot n) := e (b i)
  have key (i j : Slot n) (h : p i = p j) :
      tag i = tag j ∧ r i / 16 = r j / 16 := by
    have eq : b i = b j := e.injective h
    exact ⟨congrArg Sigma.fst eq, congrArg (fun z : B => z.2.val) eq⟩
  refine ⟨p, fun i j h => Prod.mk.inj (key i j h).1, fun v => ?_⟩
  have hs : (univ.filter fun i => p i = v).card ≤ (range 16).card := by
    apply card_le_card_of_injOn (fun i => r i % 16)
    · exact fun i _ => mem_range.mpr (Nat.mod_lt (r i) (by decide))
    intro i hi j hj he
    obtain ⟨h1,h2⟩ := key i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    apply r_inj i j h1
    change r i % 16 = r j % 16 at he
    omega
  simpa using hs

private theorem unique_slot (f : Slot n → Fin n) (s : Finset (Row n))
    (h : 2*s.card < ((s ×ˢ (univ : Finset (Fin 4))).image f).card) :
    ∃ a : Slot n, a.1 ∈ s ∧ ∀ i : Slot n, i.1 ∈ s → f i = f a → i = a := by
  classical
  let t := s ×ˢ (univ : Finset (Fin 4))
  by_contra! hn
  have large : ∀ u ∈ t.image f, 2 ≤ (t.filter fun i => f i = u).card := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hu
    obtain ⟨i, hi, eq, ne⟩ := hn a (mem_product.mp ha).1
    exact one_lt_card.mpr ⟨i, mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_univ _⟩, eq⟩,
      a, mem_filter.mpr ⟨ha, rfl⟩, ne⟩
  have hl := sum_le_sum large
  rw [sum_card_fiberwise_eq_card_filter,
    filter_true_of_mem (fun i hi => mem_image_of_mem f hi), sum_const, nsmul_eq_mul, Nat.cast_id] at hl
  have hc : t.card = s.card * 4 := by simp [t]
  change 2*s.card < (t.image f).card at h
  omega

private theorem solve (p : Slot n → Wire n)
    (hp : ∀ s : Finset (Row n), s.Nonempty → 8192*s.card ≤ n →
      ∃ a : Slot n, a.1 ∈ s ∧ ∀ i : Slot n, i.1 ∈ s → p i = p a → i = a)
    (c : Row n → Fin 2) (s : Finset (Row n)) (hb : 8192*s.card ≤ n) :
    ∃ x : Input n, ∀ r ∈ s, parity p x r = c r := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hs
    · exact ⟨0, by simp [he]⟩
    obtain ⟨⟨r,j⟩, hr, ha⟩ := hp s hs hb
    change r ∈ s at hr
    have sub := erase_ssubset hr
    have hb' := card_lt_card sub
    obtain ⟨x,hx⟩ := ih _ sub (by omega)
    let v := p (r,j)
    let delta := c r - parity p x r
    let z : Input n := fun w => x w + if w = v then delta else 0
    refine ⟨z, ?_⟩
    intro u hu
    have hsum : parity p z u = parity p x u +
        ∑ l : Fin 4, (if p (u,l) = v then delta else 0) := by
      exact sum_add_distrib
    rw [hsum]
    by_cases hru : u = r
    · subst u
      rw [sum_eq_single j]
      · simp [v, delta]
      · intro l _ hne
        exact ite_eq_right (fun eq => hne (congrArg Prod.snd (ha (r,l) hr eq)))
      · simp
    · rw [sum_eq_zero, add_zero, hx u (mem_erase.mpr ⟨hru, hu⟩)]
      intro l _
      exact ite_eq_right (fun eq => hru (congrArg Prod.fst (ha (u,l) hu eq)))

public theorem sparse_ports (f : Slot n → Fin n)
    (hf : ∀ s : Finset (Row n), s.Nonempty → 8192*s.card ≤ n →
      2*s.card < ((s ×ˢ (univ : Finset (Fin 4))).image f).card) :
    ∃ p : Slot n → Wire n, ∀ c : Row n → Fin 2,
      (Instance.mk p c).sparse ∧ ∀ s : Finset (Row n), 8192*s.card ≤ n →
        ∃ x : Input n, ∀ r ∈ s, (Instance.mk p c).bit x r = 0 := by
  obtain ⟨p,hp,hsize⟩ := split_fibres f
  refine ⟨p, fun c => ⟨⟨fun r _ _ h => (hp _ _ h).1, hsize⟩, fun s hb => ?_⟩⟩
  have huniq : ∀ t : Finset (Row n), t.Nonempty → 8192*t.card ≤ n →
      ∃ a : Slot n, a.1 ∈ t ∧ ∀ i : Slot n, i.1 ∈ t → p i = p a → i = a := by
    intro t ht h
    obtain ⟨a,ha,hu⟩ := unique_slot f t (hf t ht h)
    exact ⟨a, ha, fun i hi e => hu i hi (hp _ _ e).2⟩
  obtain ⟨x,hx⟩ := solve p huniq c s hb
  exact ⟨x, fun r hr => ite_eq_left (hx r hr)⟩

end TruthMines.Results.DistributedReadoutBarrier
