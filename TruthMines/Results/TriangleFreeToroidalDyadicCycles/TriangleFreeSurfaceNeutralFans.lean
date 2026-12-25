module

public import TruthMines.Results.TriangleFreeToroidalDyadicCycles.TriangleFreeSurface

/-!
# The neutral face fans leave only hexagons

The input records the saturated pentagon and heptagon incidences and the
geometric constraints on two sevens and a six. No embedded graph or Euler
calculation is used in this final face-type argument.
-/

@[expose] public section

namespace TruthMines.Results.TriangleFreeToroidalDyadicCycles

inductive NeutralKind
  | pent | hex | sept
  deriving DecidableEq

structure NeutralFans (F : Type*) where
  kind : F → NeutralKind
  touch : F → F → Prop
  touch_symm : ∀ {a b}, touch a b → touch b a
  touch_irrefl : ∀ a, ¬ touch a a
  no_pent_pent : ∀ {a b}, kind a = .pent → kind b = .pent → ¬ touch a b
  pent_two_septs : ∀ {a}, kind a = .pent →
    ∃ b c, b ≠ c ∧ kind b = .sept ∧ kind c = .sept ∧ touch a b ∧ touch a c
  sept_some_pent : ∀ {a}, kind a = .sept → ∃ b, kind b = .pent ∧ touch a b
  pent_not_three_septs : ∀ {a b c d}, kind a = .pent →
    kind b = .sept → kind c = .sept → kind d = .sept →
      touch a b → touch a c → touch a d → b ≠ c → b ≠ d → c ≠ d → False
  hex_not_three_septs : ∀ {a b c d}, kind a = .hex →
    kind b = .sept → kind c = .sept → kind d = .sept →
      touch a b → touch a c → touch a d → b ≠ c → b ≠ d → c ≠ d → False
  sept_middle : ∀ {a b h}, kind a = .sept → kind b = .sept → kind h = .hex →
    touch a b → touch a h → touch h b
  hex_middle : ∀ {a b h}, kind a = .sept → kind b = .sept → kind h = .hex →
    touch h a → touch h b → a ≠ b → touch a b
  pent_slot : F → Fin 5 → F
  pent_slot_touch : ∀ {a}, kind a = .pent → ∀ i, touch a (pent_slot a i)
  pent_slot_cover : ∀ {a b}, kind a = .pent → touch a b → ∃ i, pent_slot a i = b
  pent_slot_inj : ∀ {a}, kind a = .pent → Function.Injective (pent_slot a)
  pent_slot_next : ∀ {a}, kind a = .pent → ∀ i, touch (pent_slot a i) (pent_slot a (i + 1))
  sept_slot : F → Fin 7 → F
  sept_slot_touch : ∀ {a}, kind a = .sept → ∀ i, touch a (sept_slot a i)
  sept_slot_cover : ∀ {a b}, kind a = .sept → touch a b → ∃ i, sept_slot a i = b
  sept_slot_inj : ∀ {a}, kind a = .sept → Function.Injective (sept_slot a)
  sept_slot_next : ∀ {a}, kind a = .sept → ∀ i, touch (sept_slot a i) (sept_slot a (i + 1))
  sept_sept_hex_far : ∀ {a} {i j : Fin 7}, kind a = .sept →
    kind (sept_slot a i) = .sept → kind (sept_slot a j) = .hex →
      touch (sept_slot a j) (sept_slot a i) → j ≠ i + 3 ∧ j ≠ i + 4

namespace NeutralFans

variable {F : Type*} (D : NeutralFans F)

private theorem sept_has_hex {a : F} (ha : D.kind a = .sept) :
    ∃ h, D.kind h = .hex ∧ D.touch a h := by
  classical
  by_contra hNoHex
  obtain ⟨p, hp, hAP⟩ := D.sept_some_pent ha
  obtain ⟨i, hi⟩ := D.sept_slot_cover ha hAP
  let u := D.sept_slot a (i + 6)
  let v := D.sept_slot a (i + 1)
  have hU : D.touch a u := D.sept_slot_touch ha _
  have hV : D.touch a v := D.sept_slot_touch ha _
  have huP : D.touch u p := by
    have h := D.sept_slot_next ha (i + 6)
    rw [add_assoc, show (6 : Fin 7) + 1 = 0 by decide, add_zero, hi] at h
    exact h
  have hpV : D.touch p v := by simpa only [hi] using D.sept_slot_next ha i
  have hu : D.kind u = .sept := by
    cases h : D.kind u with
    | pent => exact False.elim (D.no_pent_pent h hp huP)
    | hex => exact False.elim (hNoHex ⟨u, h, hU⟩)
    | sept => rfl
  have hv : D.kind v = .sept := by
    cases h : D.kind v with
    | pent => exact False.elim (D.no_pent_pent hp h hpV)
    | hex => exact False.elim (hNoHex ⟨v, h, hV⟩)
    | sept => rfl
  have hAu : a ≠ u := fun h => D.touch_irrefl a (h.symm ▸ hU)
  have hAv : a ≠ v := fun h => D.touch_irrefl a (h.symm ▸ hV)
  have huV : u ≠ v := by
    intro h
    have hNe : ∀ i : Fin 7, i + 6 ≠ i + 1 := by decide
    exact hNe i (D.sept_slot_inj ha h)
  exact D.pent_not_three_septs hp ha hu hv (D.touch_symm hAP) (D.touch_symm huP) hpV hAu hAv huV

theorem no_sept_sept {a b : F} (ha : D.kind a = .sept) (hb : D.kind b = .sept) :
    ¬ D.touch a b := by
  intro hAB
  obtain ⟨h, hh, hAH⟩ := D.sept_has_hex ha
  have hB' : ∀ {w}, D.kind w = .sept → D.touch a w → w = b := by
    intro w hw haw
    by_contra hne
    have hab : a ≠ b := fun he => D.touch_irrefl a (he.symm ▸ hAB)
    have haw' : a ≠ w := fun he => D.touch_irrefl a (he.symm ▸ haw)
    have hHB := D.sept_middle ha hb hh hAB hAH
    have hHW := D.sept_middle ha hw hh haw hAH
    exact D.hex_not_three_septs hh ha hb hw (D.touch_symm hAH) hHB hHW hab haw' (fun he => hne he.symm)
  obtain ⟨i, hi⟩ := D.sept_slot_cover ha hAB
  have hI : D.kind (D.sept_slot a i) = .sept := by rwa [hi]
  have hPent (j : Fin 7) (hji : j ≠ i) (hj : j = i + 3 ∨ j = i + 4) :
      D.kind (D.sept_slot a j) = .pent := by
    have hjT := D.sept_slot_touch ha j
    cases hjKind : D.kind (D.sept_slot a j) with
    | pent => rfl
    | hex =>
      have hTouch : D.touch (D.sept_slot a j) (D.sept_slot a i) := by
        rw [hi]
        exact D.sept_middle ha hb hjKind hAB hjT
      obtain ⟨h3, h4⟩ := D.sept_sept_hex_far ha hI hjKind hTouch
      exact False.elim (hj.elim h3 h4)
    | sept =>
      exact False.elim (hji (D.sept_slot_inj ha ((hB' hjKind hjT).trans hi.symm)))
  have hAdd3 : ∀ i : Fin 7, i + 3 ≠ i := by decide
  have hAdd4 : ∀ i : Fin 7, i + 4 ≠ i := by decide
  have hA := hPent (i + 3) (hAdd3 i) (Or.inl rfl)
  have hB := hPent (i + 4) (hAdd4 i) (Or.inr rfl)
  have hTouch := D.sept_slot_next ha (i + 3)
  rw [add_assoc, show (3 : Fin 7) + 1 = 4 by decide] at hTouch
  exact D.no_pent_pent hA hB hTouch

private theorem pentagon_between :
    ∀ i j : Fin 5, i ≠ j → j ≠ i + 1 → i ≠ j + 1 →
      ∃ k : Fin 5, (k = i + 1 ∧ j = k + 1) ∨ (k = j + 1 ∧ i = k + 1) := by decide

theorem no_pentagon {a : F} (ha : D.kind a = .pent) : False := by
  obtain ⟨b, c, hBC, hb, hc, hAb, hAc⟩ := D.pent_two_septs ha
  obtain ⟨i, hi⟩ := D.pent_slot_cover ha hAb
  obtain ⟨j, hj⟩ := D.pent_slot_cover ha hAc
  have hij : i ≠ j := fun h => hBC (hi.symm.trans ((congrArg (D.pent_slot a) h).trans hj))
  have hNotIJ : j ≠ i + 1 := by
    intro h
    subst j
    exact D.no_sept_sept hb hc (by simpa only [hi, hj] using D.pent_slot_next ha i)
  have hNotJI : i ≠ j + 1 := by
    intro h
    subst i
    exact D.no_sept_sept hc hb (by simpa only [hi, hj] using D.pent_slot_next ha j)
  obtain ⟨k, hK⟩ := pentagon_between i j hij hNotIJ hNotJI
  have hForward {s t : F} {x y : Fin 5} (hs : D.kind s = .sept) (ht : D.kind t = .sept)
      (hsT : D.touch a s) (htT : D.touch a t) (hNe : s ≠ t)
      (hX : D.pent_slot a x = s) (hY : D.pent_slot a y = t)
      (hK0 : k = x + 1) (hK1 : y = k + 1) : False := by
    let m := D.pent_slot a k
    have hmT : D.touch a m := D.pent_slot_touch ha k
    have hSucc : ∀ x : Fin 5, x + 1 ≠ x := by decide
    have hSM : s ≠ m := by
      intro H
      have hEq := D.pent_slot_inj ha (hX.trans H)
      exact hSucc x (hK0.symm.trans hEq.symm)
    have hTM : t ≠ m := by
      intro H
      have hEq := D.pent_slot_inj ha (hY.trans H)
      exact hSucc k (hK1.symm.trans hEq)
    have hm : D.kind m = .hex := by
      cases h : D.kind m with
      | pent => exact False.elim (D.no_pent_pent ha h hmT)
      | hex => rfl
      | sept => exact False.elim (D.pent_not_three_septs ha hs ht h hsT htT hmT hNe hSM hTM)
    have hSM' : D.touch s m := by
      rw [← hX]
      change D.touch _ (D.pent_slot a k)
      rw [hK0]
      exact D.pent_slot_next ha x
    have hMT : D.touch m t := by rw [← hY, hK1]; exact D.pent_slot_next ha k
    exact D.no_sept_sept hs ht (D.hex_middle hs ht hm (D.touch_symm hSM') hMT hNe)
  rcases hK with ⟨hK0, hK1⟩ | ⟨hK0, hK1⟩
  · exact hForward hb hc hAb hAc hBC hi hj hK0 hK1
  · exact hForward hc hb hAc hAb hBC.symm hj hi hK0 hK1

theorem every_neutral_face_is_hex (a : F) : D.kind a = .hex := by
  cases h : D.kind a with
  | pent => exact False.elim (D.no_pentagon h)
  | hex => rfl
  | sept =>
    obtain ⟨b, hb, _⟩ := D.sept_some_pent h
    exact False.elim (D.no_pentagon hb)

end NeutralFans
end TruthMines.Results.TriangleFreeToroidalDyadicCycles
