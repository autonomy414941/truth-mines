module

public import TruthMines.Results.FixedOrderBases.OrdinaryRows
public import TruthMines.Results.FixedOrderBases.SpecialRows

/-! # Inverting all three types of sum -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis

namespace TruthMines.Results.FixedOrderBases.Codec

variable {T J : Type} [Fintype J] [DecidableEq J] {L K C R : ℕ} {w : J ↪ T}
    (E : Codec w L K C R)

def plain {I : Type} [Fintype I] (f : I ↪ T) (x : I → E.U) : E.G :=
  E.render (E.arraySum f x)

def single (b : Bool) (f : Option J ↪ T) (z : E.U × (Option J → E.U)) : E.G :=
  E.render (E.special b z.1) + E.plain f z.2

def double (f : J ↪ T) (z : E.U × E.U × (J → E.U)) : E.G :=
  E.render (E.special true z.1) + E.render (E.special false z.2.1) + E.plain f z.2.2

theorem plain_inj (f : AllRows J ↪ T) : Function.Injective (E.plain f) := by
  intro x y he
  have hh : E.render (E.diff f x y) = 0 := by
    rw [← E.diff_eq, map_sub]
    exact sub_eq_zero.mpr he
  have H (t : Stage L K) : ∀ i, x i t = y i t := by
    apply Stage.forward (fun t => ∀ i, x i t = y i t)
    intro s hs
    obtain ⟨s', hs'⟩ := Stage.prev_surjective s
    apply E.decode_all s s' f x y _ (E.read_mid hh s)
    · have h := E.read_high hh s'
      dsimp only [diff] at h
      rw [hs'] at h
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    · apply E.read_low hh s
      rcases s with l | k
      · exact fun i hi => E.gap_zero f x y _ (hs i hi) none
      · trivial
  exact funext fun i => funext fun t => H t i

theorem single_inj (b : Bool) (f : Option J ↪ T) : Function.Injective (E.single b f) := by
  rintro ⟨u, x⟩ ⟨v, y⟩ he
  let z := E.special b u - E.special b v + E.diff f x y
  have hh : E.render z = 0 := by
    unfold z
    rw [← E.diff_eq, map_add, map_sub, map_sub, sub_add_sub_comm]
    exact sub_eq_zero.mpr he
  obtain ⟨k, hk⟩ := E.a.start f
  have H (t : Stage L K) : u t = v t ∧ ∀ i, x i t = y i t := by
    apply Stage.around k (fun t => u t = v t ∧ ∀ i, x i t = y i t)
    intro s hp hs
    have hu : u s = v s := by
      have hd : E.gap f x y (Stage.prev s) (some none) = 0 := by
        rcases hp with h | h
        · exact E.gap_zero _ _ _ _ h.2 _
        · simp [gap, h, hk]
      apply E.instant_inj s b
      apply sub_eq_zero.mp
      simpa only [z, special, diff, Prod.snd_add, Prod.snd_sub, Pi.add_apply, Pi.sub_apply,
        hd, Int.cast_zero, add_zero] using E.read_high hh s
    have hl := E.read_low hh s (by
      rcases s with l | j
      · intro i hi
        obtain ⟨hu', hx'⟩ := hs i hi
        simp [z, special, diff, hu', E.gap_zero f x y _ hx']
      · trivial)
    refine ⟨hu, E.decode_front s f x y ?_ ?_⟩
    · simpa [z, special, diff, hu] using hl
    · intro i
      simpa [z, special, diff] using E.read_mid hh s i
  exact Prod.ext (funext fun t => (H t).1) (funext fun i => funext fun t => (H t).2 i)

theorem double_inj (f : J ↪ T) {u v u' v' : E.U} {x y : J → E.U}
    (huv : ∀ t, u t ≠ v t)
    (he : E.double f (u, v, x) = E.double f (u', v', y)) :
    u = u' ∧ v = v' ∧ x = y := by
  let z := (E.special true u - E.special true u' + (E.special false v - E.special false v')) +
    E.diff f x y
  have hh : E.render z = 0 := by
    unfold z
    rw [← E.diff_eq, map_add, map_add, map_sub, map_sub, map_sub,
      sub_add_sub_comm, sub_add_sub_comm]
    exact sub_eq_zero.mpr he
  have hxy : x = y := by
    funext i t
    apply E.decode_aux t f x y _ i
    intro j
    simpa [z, special, diff] using E.read_mid hh t j
  have hz : E.render (E.special true u - E.special true u' +
      (E.special false v - E.special false v')) = 0 := by
    simpa only [z, ← E.diff_eq, hxy, sub_self, add_zero] using hh
  have H (t : Stage L K) : u t = u' t ∧ v t = v' t := by
    apply Stage.forward (fun t => u t = u' t ∧ v t = v' t)
    intro s hs
    apply E.decode_special s _ _ _ _ (huv s)
    · apply E.read_low hz s
      rcases s with l | j
      · intro i hi
        obtain ⟨hu, hv⟩ := hs i hi
        simp [special, hu, hv]
      · trivial
    · exact E.read_high hz s
  exact ⟨funext fun t => (H t).1, funext fun t => (H t).2, hxy⟩

end TruthMines.Results.FixedOrderBases.Codec
