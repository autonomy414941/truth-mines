module

public import TruthMines.Results.BlackwellCorner.Products

/-!
# Turning the balance into an achievable rate pair

A gain on an independent source is an ordinary feedback code once the
two original messages are joined to their respective payloads. Applying
this to the infimal cost of the target pair eliminates the supplementary
messages, even when their rates are very large.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC.Corner

open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel.Corner Finset Filter Real
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  {P : Point} {t r s : ℝ}

private def unfoldPair (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (n : ℕ) (L R : Labels) :
    (pair (words X n) L).type × (pair (words Y n) R).type ≃ Source (Word (X × Y) n) L R where
  toFun w := (fun i ↦ (w.1.1 i,w.2.1 i),w.1.2,w.2.2)
  invFun v := ((Prod.fst ∘ v.1,v.2.1),Prod.snd ∘ v.1,v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem restore {n k : ℕ} {L R : Labels} {ε : ℝ}
    (h : Batch (block n (Prod.fst : X × Y → X)) (block n Prod.snd) id id L R k ε) :
    let A := (pair (words X n) L).type
    let B := (pair (words Y n) R).type
    ∃ (l : ℕ) (f : A → B → B) (g : A → B → A), l ≤ k ∧ Talk l f g ∧ error f g ≤ ε := by
  let e := unfoldPair X Y n L R
  have hh := Does.pull h (uniform_equiv e)
  obtain ⟨l,f,g,hl,ht,he⟩ := hh.post (c := Prod.snd) (d := Prod.fst)
    (fun _ z ↦ (Prod.snd ∘ z.1,z.2)) (fun _ z ↦ (Prod.fst ∘ z.1,z.2))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [loss,avg_prod] at he
  exact ⟨l,f,g,hl,ht,he⟩

private theorem log_right :
    avg (logCount (Prod.snd : X × Y → Y)) = log (mass X) := by
  have he (z : X × Y) : count (Prod.snd : X × Y → Y) z.2 = Fintype.card X := by
    have hh : ({w : X × Y | w.2 = z.2} : Finset (X × Y)) = univ ×ˢ {z.2} := by
      ext ⟨i,j⟩
      simp [eq_comm]
    simp [count,hh]
  rw [show logCount (Prod.snd : X × Y → Y) = fun _ ↦ log (mass X) from
    funext fun w ↦ by rw [logCount,he], avg_const]

private theorem log_left :
    avg (logCount (Prod.fst : X × Y → X)) = log (mass Y) := by
  rw [avg_equiv (Equiv.prodComm X Y) _ (logCount Prod.snd)
    (Same.logCount_eq (show Same (Equiv.prodComm X Y) Prod.fst Prod.snd from
      fun _ _ ↦ Iff.rfl))]
  exact log_right

theorem rectangle (h : Gain P (Prod.fst : X × Y → X) Prod.snd t r s) :
    ∀ δ : ℝ, 0 < δ → ∃ q : ℝ, 0 ≤ q ∧
      Rates (q*P.a+r-δ) (q*P.b+s-δ) (q*P.cost+(t+δ)) := by
  unfold Gain at h
  rw [log_right,log_left] at h
  intro δ hδ
  obtain ⟨q,L,R,hq,hL,hR,hm⟩ := h δ hδ
  refine ⟨q,hq,?_⟩
  intro u hu l hl m hv ε hε
  filter_upwards [((load_words X).pair hL) l (by linarith),
    ((load_words Y).pair hR) m (by linarith),hm u hu ε hε] with n hn hj hk
  obtain ⟨k,hk,hz⟩ := hk
  obtain ⟨i,f,g,hi,hfg,he⟩ := restore hz
  exact ⟨pair (words X n) (L n),pair (words Y n) (R n),i,f,g,hn,hj,
    (Nat.cast_le.mpr hi).trans hk,hfg,he⟩

theorem Point.minimum (P : Point) {a b : ℝ} (ha : 0 < a)
    (h : Rates (a*P.a) (a*P.b) b) : a*P.cost ≤ b := by
  have hh := h.scale (inv_pos.mpr ha)
  rw [inv_mul_cancel_left₀ ha.ne', inv_mul_cancel_left₀ ha.ne', inv_mul_eq_div] at hh
  simpa only [mul_comm, Point.cost] using (le_div_iff₀ ha).mp (tariff_le hh)

theorem bootstrap (ht : 0 < t)
    (h : Gain P (Prod.fst : X × Y → X) Prod.snd t (t*P.a) (t*P.b)) : Rates P.a P.b 1 := by
  suffices hh : P.cost ≤ 1 from P.available.mono le_rfl le_rfl hh
  by_contra! hbad
  have hpos : 0 < P.cost + 1 := by linarith
  let η := t * (P.cost - 1) / (2 * (P.cost + 1))
  have he : 0 < η := div_pos (mul_pos ht (by linarith)) (by linarith)
  have heq : η * (2 * (P.cost + 1)) = t * (P.cost - 1) :=
    div_mul_cancel₀ _ (by linarith)
  have he' : η < t := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*(P.cost+1) by linarith)
    nlinarith
  let δ := min η (min (η*P.a) (η*P.b))
  obtain ⟨q,hq,hc⟩ := rectangle h δ
    (lt_min he (lt_min (mul_pos he P.ha) (mul_pos he P.hb)))
  have hd : δ ≤ η ∧ δ ≤ η*P.a ∧ δ ≤ η*P.b :=
    ⟨min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hh := P.minimum (a := q+t-η) (by linarith)
    (hc.mono (by linarith) (by linarith) le_rfl)
  linarith [hd.1, mul_pos he hpos]

end TruthMines.BMC.Corner
