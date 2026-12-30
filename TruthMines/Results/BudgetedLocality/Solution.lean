module
public import TruthMines.Results.BudgetedLocality.Statement
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
We charge for the dimension outside an old subspace P. Removing one such
direction makes room for its two Shannon coefficients and the gate. Every
local witness in the predecessor has lost at least one outside direction.
-/

namespace TruthMines.Results.BudgetedLocality

open Module Submodule

variable {n r b k : ℕ} {U V P : Space n} {p : Space n → ℕ}

private theorem before (V : Space n) (f : Table n) : V ≤ adjoin V f :=
  le_sup_left

private theorem owns (V : Space n) (f : Table n) : f ∈ adjoin V f :=
  mem_sup_right (subset_span (Set.mem_singleton f))

private theorem adjoin_le {f : Table n} (h : U ≤ V) (hf : f ∈ V) :
    adjoin U f ≤ V :=
  sup_le h ((span_singleton_le_iff_mem _ _).mpr hf)

private theorem room (V : Space n) (f : Table n) :
    finrank Bit (adjoin V f) ≤ finrank Bit V + 1 := by
  by_cases h : f ∈ V
  · exact (finrank_mono (adjoin_le le_rfl h)).trans (Nat.le_succ _)
  · exact (finrank_sup_span_singleton h).le

private theorem Fits.weaken (h : Fits k V) (hb : k ≤ b) : Fits b V :=
  ⟨h.1, h.2.trans (Nat.add_le_add_left hb _)⟩

private theorem Fits.more (h : Fits k V) (f : Table n) : Fits (k + 1) (adjoin V f) :=
  ⟨h.1.trans (before _ _), (room V f).trans (by rw [← Nat.add_assoc]; exact Nat.succ_le_succ h.2)⟩

private theorem Fits.sub (h : Fits b V) (hu : base n ≤ U) (huv : U ≤ V) : Fits b U :=
  ⟨hu, (finrank_mono huv).trans h.2⟩

private theorem initial (n k : ℕ) : Fits k (base n) := ⟨le_rfl, Nat.le_add_right _ _⟩

private theorem chain_bound (hp : Local r b p) (h : Chain n k V) (hk : k ≤ b) :
    Fits k V ∧ p V ≤ k := by
  induction h with
  | start => exact ⟨initial n 0, hp.zero.le⟩
  | @gate i W u v _ hu hv ih =>
    obtain ⟨hw, hc⟩ := ih (Nat.le_of_succ_le hk)
    have hnext := hw.more (u * v)
    exact ⟨hnext, (hp.step (hw.weaken (Nat.le_of_succ_le hk)) (hnext.weaken hk) hu hv).trans
      (Nat.succ_le_succ hc)⟩

public theorem sound : Claim.sound := by
  intro n r b p hp hb f k hk h
  obtain ⟨i, hi, W, hw, hf⟩ := h
  obtain ⟨hfit, hcost⟩ := chain_bound hp hw (hi.trans hk)
  exact (hp.mono (((initial n 0).more f).weaken hb) (hfit.weaken (hi.trans hk))
    (adjoin_le hfit.1 hf)).trans (hcost.trans hi)

/-- Split off one direction outside P, preserving the entire intersection. -/
private theorem split_space (h : ¬ U ≤ P) :
    ∃ f ∈ U, ∃ D : Space n, U ⊓ P ≤ D ∧ D ≤ U ∧ U = adjoin D f ∧
      finrank Bit D + 1 = finrank Bit U ∧
      finrank Bit (D ⊔ P : Space n) + 1 = finrank Bit (U ⊔ P : Space n) := by
  obtain ⟨f, hf, hn⟩ := IsConcreteLE.not_le_iff_exists.mp h
  obtain ⟨Q, hQ⟩ := (adjoin P f).exists_isCompl
  let H := P ⊔ Q
  have hp : P ≤ H := le_sup_left
  have hdis : H ⊓ adjoin P f = P := by
    rw [show H = P ⊔ Q from rfl, sup_inf_assoc_of_le Q (before P f),
      hQ.symm.inf_eq_bot, sup_bot_eq]
  have hnH : f ∉ H := fun h' => hn (hdis ▸ (show f ∈ H ⊓ adjoin P f from ⟨h', owns P f⟩))
  let D := U ⊓ H
  have hD : D ≤ U := inf_le_left
  have heq : U = adjoin D f := by
    have htop : H ⊔ span Bit {f} = ⊤ := by
      rw [show H = P ⊔ Q from rfl, sup_right_comm]
      exact hQ.sup_eq_top
    unfold adjoin
    rw [show D = U ⊓ H from rfl, inf_sup_assoc_of_le H
      ((span_singleton_le_iff_mem f U).mpr hf), htop, inf_top_eq]
  have hd : finrank Bit D + 1 = finrank Bit U := by
    conv_rhs => rw [heq]
    exact (finrank_sup_span_singleton (p := D) (v := f) (fun h' => hnH h'.2)).symm
  have hi : D ⊓ P = U ⊓ P := by
    rw [show D = U ⊓ H from rfl, inf_assoc, inf_eq_right.mpr hp]
  refine ⟨f, hf, D, inf_le_inf_left U hp, hD, heq, hd, ?_⟩
  have h1 := D.finrank_sup_add_finrank_inf_eq P
  have h2 := U.finrank_sup_add_finrank_inf_eq P
  rw [hi] at h1
  omega

/-- Any local witness in the two-coefficient predecessor still has at least
one fewer dimension outside the old space. -/
private theorem charge (hp : Local r b p) (hb : r + 2 ≤ b) (P T : Space n)
    (ha : base n ≤ P)
    (split : ∀ f ∈ T, ∃ g ∈ P, ∃ h ∈ P, ∃ x ∈ base n, f = g + x * h)
    (pt : P ≤ T) (B : Space n) (hB : B ≤ P)
    (d m : ℕ) (old : ∀ W, Fits r W → W ≤ P →
      finrank Bit (W ⊔ B : Space n) ≤ finrank Bit B + d → p W ≤ m)
    (j : ℕ) (W : Space n) (hw : Fits r W) (ht : W ≤ T)
    (hj : finrank Bit (W ⊔ P : Space n) ≤ finrank Bit P + j)
    (hreserve : finrank Bit (W ⊔ B : Space n) + j ≤ finrank Bit B + d) :
    p W ≤ m + j := by
  induction j generalizing W with
  | zero =>
    have he := eq_of_le_of_finrank_le (show P ≤ W ⊔ P from le_sup_right) (by simpa using hj)
    exact old W hw (le_sup_left.trans he.ge) hreserve
  | succ j ih =>
    by_cases hwp : W ≤ P
    · exact (old W hw hwp (by omega)).trans (Nat.le_add_right _ _)
    obtain ⟨f, hf, D, hlow, hd, he, hsize, hdrop⟩ := split_space hwp
    obtain ⟨g, hg, h, hh, x, hx, hfg⟩ := split f (ht hf)
    let V := adjoin (adjoin D g) h
    have hbase : base n ≤ D := (le_inf hw.1 ha).trans hlow
    have hav : base n ≤ V := (hbase.trans (before _ g)).trans (before _ h)
    have hfit : Fits (r + 1) V := by
      refine ⟨hav, ?_⟩
      have h1 := room D g
      have h2 := room (adjoin D g) h
      have h3 := hw.2
      unfold V
      omega
    have hpv : V ≤ D ⊔ P := adjoin_le
      (adjoin_le le_sup_left (mem_sup_right hg)) (mem_sup_right hh)
    have hvt : V ≤ T := hpv.trans (sup_le (hd.trans ht) pt)
    have hwb : Fits b W := hw.weaken (by omega)
    have hvb : Fits b V := hfit.weaken (by omega)
    have hnext := (hfit.more (x * h)).weaken hb
    have hsub : W ≤ adjoin V (x * h) := by
      rw [he]
      apply adjoin_le (((before D g).trans (before _ h)).trans (before _ _))
      rw [hfg]
      exact add_mem ((before V (x * h)) ((before _ h) (owns D g))) (owns _ _)
    obtain ⟨A, hA, hAV, hscore⟩ := hp.witness hvb
    have hdim := finrank_mono (show A ⊔ P ≤ D ⊔ P from sup_le (hAV.trans hpv) le_sup_right)
    have hfout : f ∉ D ⊔ P := by
      intro hf'
      have hl : W ≤ D ⊔ P := he.le.trans (adjoin_le le_sup_left hf')
      have hedim := finrank_mono (show W ⊔ P ≤ D ⊔ P from sup_le hl le_sup_right)
      omega
    have hfb : f ∉ D ⊔ B := fun h' => hfout ((sup_le_sup_left hB D) h')
    have hchange : finrank Bit (W ⊔ B : Space n) = finrank Bit (D ⊔ B : Space n) + 1 := by
      rw [he, adjoin, sup_right_comm, finrank_sup_span_singleton hfb]
    have hsubB : A ⊔ B ≤ adjoin (adjoin (D ⊔ B) g) h := by
      have hinc : D ⊔ B ≤ adjoin (adjoin (D ⊔ B) g) h :=
        (before _ _).trans (before _ _)
      exact sup_le (hAV.trans (adjoin_le
        (adjoin_le (le_sup_left.trans hinc) ((before _ h) (owns _ g))) (owns _ h)))
        (le_sup_right.trans hinc)
    have hdimB := finrank_mono hsubB
    have hroom1 := room (D ⊔ B) g
    have hroom2 := room (adjoin (D ⊔ B) g) h
    have hcost := ih A hA (hAV.trans hvt) (by omega) (by omega)
    exact (hp.mono hwb hnext hsub).trans
      ((hp.step hvb hnext (hav hx) (owns _ h)).trans
        (Nat.succ_le_succ (hscore.trans hcost)))

private theorem layer_cons (P : Space n) (x : Table n) (xs : List (Table n)) :
    layer P (x :: xs) = layer P xs ⊔ (layer P xs).map (LinearMap.mul Bit (Table n) x) :=
  rfl

private theorem price_succ (r k m : ℕ) :
    price r (k+1) m = price r k (2*m) + min r m :=
  rfl

private theorem layer_le (P : Space n) (xs : List (Table n)) : P ≤ layer P xs := by
  induction xs with
  | nil => exact le_rfl
  | cons _ _ ih =>
    rw [layer_cons]
    exact ih.trans le_sup_left

public theorem selectors : Claim.selectors := by
  intro n r b hb p hp t B ht hc xs
  obtain ⟨hfit, hcost⟩ := chain_bound hp hc ht
  induction xs with
  | nil =>
    intro _ V _ hv h _
    exact (hp.mono hv (hfit.weaken ht) h).trans hcost
  | cons x xs ih =>
    intro hxs V m hv hvt hm
    let P := layer B xs
    let T := layer B (x :: xs)
    have hB : B ≤ P := layer_le B xs
    have ha := hfit.1.trans hB
    have hpt : P ≤ T := by rw [show T = layer B (x :: xs) from rfl, layer_cons]; exact le_sup_left
    have hs : ∀ f ∈ T, ∃ g ∈ P, ∃ h ∈ P, ∃ x ∈ base n, f = g + x * h := by
      intro f hf
      rw [show T = layer B (x :: xs) from rfl, layer_cons] at hf
      obtain ⟨g, hg, a, ha', rfl⟩ := mem_sup.mp hf
      obtain ⟨h, hh, rfl⟩ := mem_map.mp ha'
      exact ⟨g, hg, h, hh, x, hxs x List.mem_cons_self, rfl⟩
    obtain ⟨W, hw, hwv, hVW⟩ := hp.witness hv
    have haW := finrank_mono (le_inf hw.1 ha)
    have h1 := W.finrank_sup_add_finrank_inf_eq P
    have h2 := hw.2
    have h3 := finrank_mono (show W ⊔ B ≤ V ⊔ B from sup_le_sup hwv le_rfl)
    have h4 := (W ⊔ B).finrank_sup_add_finrank_inf_eq P
    have h5 := finrank_mono (le_inf (show B ≤ W ⊔ B from le_sup_right) hB)
    rw [sup_assoc, sup_eq_right.mpr hB] at h4
    have old : ∀ W, Fits r W → W ≤ P →
        finrank Bit (W ⊔ B : Space n) ≤ finrank Bit B + 2 * m →
          p W ≤ t + price r xs.length (2 * m) := by
      intro U hu hut hdim
      exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
        U _ (hu.weaken (by omega)) hut hdim
    rw [List.length_cons, price_succ, ← Nat.add_assoc]
    exact hVW.trans (charge hp hb P T ha hs hpt B hB _ _ old (min r m) W hw
      (hwv.trans hvt) (by omega) (by omega))

/-- Functions constant on fibers of the coordinate projection to S. -/
private def uses (S : Finset (Fin n)) : Space n where
  carrier := {f | ∀ x y : Fin n → Bit, (∀ i ∈ S, x i = y i) → f x = f y}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro f g hf hg x y e
    exact congrArg₂ (· + ·) (hf x y e) (hg x y e)
  smul_mem' := by
    intro c f hf x y e
    exact congrArg (c • ·) (hf x y e)

private theorem constants (c : Bit) : (fun _ => c) ∈ base n := by
  have hone : (1 : Table n) ∈ base n := subset_span (Set.mem_insert _ _)
  simpa [show c • (1 : Table n) = (fun _ => c) by ext; simp] using (base n).smul_mem c hone

private theorem primary (i : Fin n) : input i ∈ base n :=
  subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i))

private theorem cofactor (S : Finset (Fin n)) (i : Fin n) (f : Table n)
    (hf : f ∈ uses (insert i S)) :
    ∃ g ∈ uses S, ∃ h ∈ uses S, f = g + input i * h := by
  let g : Bit → Table n := fun c x => f (Function.update x i c)
  have mem (c : Bit) : g c ∈ uses S := by
    intro x y e
    apply hf
    intro j hj
    by_cases hji : j = i
    · subst j
      simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact e j ((Finset.mem_insert.mp hj).resolve_left hji)
  refine ⟨g 0, mem 0, g 1 - g 0, sub_mem (mem 1) (mem 0), ?_⟩
  funext x
  have hbit : x i = 0 ∨ x i = 1 := (by decide : ∀ a : Bit, a = 0 ∨ a = 1) (x i)
  rcases hbit with e | e
  · simp [g, input, e, show Function.update x i 0 = x by rw [← e, Function.update_eq_self]]
  · simp [g, input, e, show Function.update x i 1 = x by rw [← e, Function.update_eq_self]]

private theorem free_empty {f : Table n} (hf : f ∈ uses ∅) :
    f = fun _ => f 0 := by
  funext x
  exact hf x 0 (by simp)

private theorem sweep (hp : Local r b p) (hb : r + 2 ≤ b) (S : Finset (Fin n))
    (W : Space n) (hw : Fits r W) (ht : W ≤ base n ⊔ uses S) :
    p W ≤ (S.card - 1) * r := by
  induction S using Finset.induction_on generalizing W with
  | empty =>
    have h : uses (∅ : Finset (Fin n)) ≤ base n := by
      intro f hf
      rw [free_empty hf]
      exact constants _
    rw [le_antisymm (ht.trans (sup_le le_rfl h)) hw.1, hp.zero]
    exact Nat.zero_le _
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.add_sub_cancel]
    by_cases he : S = ∅
    · subst S
      have h : uses (insert i ∅) ≤ base n := by
        intro f hf
        obtain ⟨g, hg, h, hh, eq⟩ := cofactor ∅ i f hf
        rw [eq, free_empty hg, free_empty hh]
        have e : input i * (fun _ => h 0) = h 0 • input i := by
          ext x
          exact mul_comm _ _
        rw [e]
        exact add_mem (constants _) ((base n).smul_mem _ (primary i))
      rw [le_antisymm (ht.trans (sup_le le_rfl h)) hw.1, hp.zero]
      exact Nat.zero_le _
    let P := base n ⊔ uses S
    let T := base n ⊔ uses (insert i S)
    have ha : base n ≤ P := le_sup_left
    have hpt : P ≤ T := by
      apply sup_le_sup_left
      intro f hf x y e
      exact hf x y (fun j hj => e j (Finset.mem_insert_of_mem hj))
    have hs : ∀ f ∈ T, ∃ g ∈ P, ∃ h ∈ P, ∃ x ∈ base n, f = g + x * h := by
      intro f hf
      obtain ⟨a, ha', q, hq, rfl⟩ := mem_sup.mp hf
      obtain ⟨g, hg, h, hh, eq⟩ := cofactor S i q hq
      exact ⟨a + g, add_mem (ha ha') (mem_sup_right hg), h, mem_sup_right hh,
        input i, primary i, by rw [eq, add_assoc]⟩
    have hdim : finrank Bit (W ⊔ P : Space n) ≤ finrank Bit P + r := by
      have h₁ := finrank_mono (le_inf hw.1 ha)
      have h₂ := W.finrank_sup_add_finrank_inf_eq P
      have h₃ := hw.2
      omega
    have hcard : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    have hend := charge hp hb P T ha hs hpt P le_rfl (2 * r) _
      (fun U hu hU _ => ih U hu hU) r W hw ht hdim (by omega)
    rwa [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hcard] at hend

public theorem ceiling : Claim.ceiling := by
  intro n r b hb p hp V hv
  obtain ⟨U, hu, _, h⟩ := hp.witness hv
  have hall : U ≤ base n ⊔ uses Finset.univ := by
    intro f _
    apply mem_sup_right
    intro x y e
    exact congrArg f (funext fun i => e i (Finset.mem_univ _))
  simpa using h.trans (sweep hp hb Finset.univ U hu hall)

/-- Some small subspace of V needs at least j gates to be simultaneously available. -/
private def Needs (r : ℕ) (V : Space n) (j : ℕ) : Prop :=
  ∃ U, Fits r U ∧ U ≤ V ∧ ∀ i W, Chain n i W → U ≤ W → j ≤ i

private noncomputable def opt (r b : ℕ) (V : Space n) : ℕ := by
  classical
  exact Nat.findGreatest (Needs r V) (b + 1)

private theorem attain (hv : base n ≤ V) : Needs r V (opt r b V) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _) ⟨base n, initial _ _, hv, fun _ _ _ _ => Nat.zero_le _⟩

private theorem cap (r b : ℕ) (V : Space n) : opt r b V ≤ b + 1 := by
  classical
  exact Nat.findGreatest_le _

private theorem opt_ge (hk : k ≤ b + 1) (h : Needs r V k) : k ≤ opt r b V := by
  classical
  exact Nat.le_findGreatest hk h

private theorem opt_local (hb : b ≤ r + 1) : Local r b (opt r b (n := n)) where
  zero := by
    obtain ⟨_, _, h, hc⟩ := attain (b := b) (r := r) (le_refl (base n))
    exact Nat.eq_zero_of_le_zero (hc 0 _ (.start) h)
  mono := by
    intro U V hu _ huv
    obtain ⟨D, hd, hdu, hc⟩ := attain (b := b) (r := r) hu.1
    exact opt_ge (cap _ _ _) ⟨D, hd, hdu.trans huv, hc⟩
  witness := by
    intro V hv
    obtain ⟨D, hd, hdv, hc⟩ := attain (b := b) (r := r) hv.1
    exact ⟨D, hd, hdv, opt_ge (cap _ _ _) ⟨D, hd, le_rfl, hc⟩⟩
  step := by
    intro V u v hv hn hu hv'
    by_cases h : u * v ∈ V
    · rw [le_antisymm (adjoin_le le_rfl h) (before V _)]
      exact Nat.le_succ _
    have hfit : Fits r V := by
      have hd := hn.2
      unfold adjoin at hd
      rw [finrank_sup_span_singleton h] at hd
      exact ⟨hv.1, by omega⟩
    obtain ⟨D, _, hd, hc⟩ := attain (b := b) (r := r) hn.1
    apply Nat.sub_le_iff_le_add.mp
    refine opt_ge ((Nat.sub_le _ _).trans (cap _ _ _)) ⟨V, hfit, le_rfl, ?_⟩
    intro i W hw hVW
    apply Nat.sub_le_iff_le_add.mpr
    exact hc (i + 1) _ (.gate hw (hVW hu) (hVW hv'))
      (hd.trans (adjoin_le (hVW.trans (before _ _)) (owns _ _)))

public theorem exact : Claim.exact := by
  intro n r b hr hbr hb
  refine ⟨opt r b, opt_local hbr, ?_⟩
  intro f k hk
  refine ⟨?_, sound n r b _ (opt_local hbr) hb f k hk⟩
  intro hp
  by_contra h
  have hneed : Needs r (adjoin (base n) f) (k + 1) := by
    refine ⟨_, ((initial n 0).more f).weaken hr, le_rfl, ?_⟩
    intro i W hw hW
    exact Nat.lt_of_not_ge (fun hi => h ⟨i, hi, W, hw, hW (owns _ _)⟩)
  exact Nat.not_succ_le_self k ((opt_ge (Nat.succ_le_succ hk) hneed).trans hp)

/-! ### Extending a budgeted score -/

private def Achieves (r : ℕ) (p : Space n → ℕ) (V : Space n) (t : ℕ) : Prop :=
  ∃ W, Fits r W ∧ W ≤ V ∧ p W = t

private noncomputable def liftScore (r : ℕ) (p : Space n → ℕ) (V : Space n) : ℕ := by
  classical
  exact Nat.findGreatest (Achieves r p V) ((n - 1) * r)

private theorem lift_attains (hp : Local r b p) (hv : base n ≤ V) :
    Achieves r p V (liftScore r p V) := by
  classical
  exact Nat.findGreatest_spec (Nat.zero_le _)
    ⟨base n, initial _ _, hv, hp.zero⟩

private theorem lift_ge (hp : Local r b p) (hb : r + 2 ≤ b) (h : Fits r U) (h' : U ≤ V) :
    p U ≤ liftScore r p V := by
  classical
  exact Nat.le_findGreatest (ceiling n r b hb p hp U (h.weaken (by omega))) ⟨U, h, h', rfl⟩

private theorem lift_eq (hp : Local r b p) (hb : r + 2 ≤ b) (h : Fits b V) :
    liftScore r p V = p V := by
  obtain ⟨W, hw, hwv, e⟩ := lift_attains hp h.1
  obtain ⟨U, hu, huv, hpu⟩ := hp.witness h
  exact le_antisymm (e.ge.trans (hp.mono (hw.weaken (by omega)) h hwv))
    (hpu.trans (lift_ge hp hb hu huv))

private theorem lift_step (hp : Local r b p) (hb : r + 3 ≤ b)
    (h : base n ≤ V) {u v : Table n} (hu : u ∈ V) (hv : v ∈ V) :
    liftScore r p (adjoin V (u * v)) ≤ liftScore r p V + 1 := by
  have hb' : r + 2 ≤ b := by omega
  obtain ⟨W, hw, hwv, e⟩ := lift_attains hp (h.trans (before V (u * v)))
  rw [← e]
  by_cases hsub : W ≤ V
  · exact (lift_ge hp hb' hw hsub).trans (Nat.le_succ _)
  obtain ⟨f, hf, D, hlow, _, he, hd, hdrop⟩ := split_space hsub
  obtain ⟨g, hg, y, hy, hfg⟩ := mem_sup.mp (hwv hf)
  have hDV : D ≤ V := by
    have h1 := finrank_mono (show W ⊔ V ≤ adjoin V (u * v) from sup_le hwv (before _ _))
    have h2 := room V (u * v)
    have heq := eq_of_le_of_finrank_le (show V ≤ D ⊔ V from le_sup_right) (by omega)
    exact le_sup_left.trans heq.ge
  let K := adjoin (adjoin (adjoin D g) u) v
  have hKV : K ≤ V := adjoin_le (adjoin_le (adjoin_le hDV hg) hu) hv
  have hDK : D ≤ K := ((before D g).trans (before _ u)).trans (before _ v)
  have hk : Fits (r + 2) K := by
    refine ⟨((le_inf hw.1 h).trans hlow).trans hDK, ?_⟩
    have h1 := room D g
    have h2 := room (adjoin D g) u
    have h3 := room (adjoin (adjoin D g) u) v
    have h4 := hw.2
    unfold K
    omega
  have hkb : Fits b K := hk.weaken hb'
  have hnext := (hk.more (u * v)).weaken hb
  have hW : W ≤ adjoin K (u * v) := by
    rw [he]
    apply adjoin_le (hDK.trans (before _ _))
    rw [← hfg]
    have hgK : g ∈ K := (before _ v) ((before _ u) (owns D g))
    exact add_mem (mem_sup_left hgK) (mem_sup_right hy)
  obtain ⟨A, hA, hAK, hcost⟩ := hp.witness hkb
  have huK : u ∈ K := (before _ v) (owns _ u)
  exact (hp.mono (hw.weaken (by omega)) hnext hW).trans
    ((hp.step hkb hnext huK (owns _ v)).trans
      (Nat.succ_le_succ (hcost.trans (lift_ge hp hb' hA (hAK.trans hKV)))))

public theorem extension : Claim.extension := by
  intro n r b hb p hp
  have hb' : r + 2 ≤ b := by omega
  refine ⟨liftScore r p, fun c => ?_, fun _ h => lift_eq hp hb' h⟩
  refine ⟨(lift_eq hp hb' (initial _ _)).trans hp.zero, ?_, ?_, ?_⟩
  · intro U V hu _ huv
    obtain ⟨W, hw, hwu, he⟩ := lift_attains hp hu.1
    exact he.ge.trans (lift_ge hp hb' hw (hwu.trans huv))
  · intro V hv
    obtain ⟨W, hw, hwv, he⟩ := lift_attains hp hv.1
    exact ⟨W, hw, hwv, he.ge.trans (lift_ge hp hb' hw le_rfl)⟩
  · intro V _ _ h _ hu hv
    exact lift_step hp hb h.1 hu hv

/-! ### A short affine sketch isolating every support point -/

private abbrev Point (n : ℕ) := Fin n → Bit

private theorem halve (D : Finset (Point n × Point n))
    (hne : ∀ e ∈ D, e.1 ≠ e.2) :
    ∃ h ∈ base n, 2 * (D.filter fun e => h e.1 = h e.2).card ≤ D.card := by
  classical
  let _ := Fintype.ofFinite (base n)
  let coll (a : base n) (e : Point n × Point n) : ℕ :=
    if a.val e.1 = a.val e.2 then 1 else 0
  have pair (e : Point n × Point n) (he : e ∈ D) :
      2 * (∑ a : base n, coll a e) = Fintype.card (base n) := by
    have hdiff : ∃ i, e.1 i ≠ e.2 i := by
      by_contra! h
      exact hne e he (funext h)
    obtain ⟨i, hi⟩ := hdiff
    let u : base n := ⟨input i, primary i⟩
    have flip (a : base n) : coll a e + coll (a + u) e = 1 := by
      change (if a.val e.1 = a.val e.2 then 1 else 0) +
        (if a.val e.1 + e.1 i = a.val e.2 + e.2 i then 1 else 0) = (1 : ℕ)
      exact (by decide : ∀ x y i j : Bit, i ≠ j →
        (if x = y then 1 else 0) + (if x+i = y+j then 1 else 0) = (1 : ℕ)) _ _ _ _ hi
    have hs : ∑ a : base n, coll (a + u) e = ∑ a : base n, coll a e :=
      Equiv.sum_comp (Equiv.addRight u) (fun a => coll a e)
    rw [two_mul]
    conv_lhs => rhs; rw [← hs]
    rw [← Finset.sum_add_distrib]
    simp [flip]
  have total : ∑ a : base n, 2 * (∑ e ∈ D, coll a e) =
      ∑ _ : base n, D.card := by
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    rw [Finset.sum_congr rfl pair]
    simp [Nat.mul_comm]
  by_contra! h
  have hlt : ∀ a : base n, D.card < 2 * (∑ e ∈ D, coll a e) := by
    intro a
    simpa only [Finset.card_filter, coll] using h a.val a.property
  exact (ne_of_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun a _ => hlt a))) total.symm

private theorem isolate (k : ℕ) (D : Finset (Point n × Point n))
    (hne : ∀ e ∈ D, e.1 ≠ e.2) (hs : D.card < 2 ^ k) :
    ∃ xs : List (Table n), xs.length = k ∧ (∀ x ∈ xs, x ∈ base n) ∧
      ∀ e ∈ D, ∃ x ∈ xs, x e.1 ≠ x e.2 := by
  induction k generalizing D with
  | zero =>
    have he : D = ∅ := Finset.card_eq_zero.mp (by rw [pow_zero] at hs; omega)
    exact ⟨[], rfl, by simp, by simp [he]⟩
  | succ k ih =>
    obtain ⟨h, hh, hd⟩ := halve D hne
    rw [pow_succ] at hs
    obtain ⟨xs, hlen, hmem, hsep⟩ :=
      ih (D.filter fun e => h e.1 = h e.2)
        (fun e he => hne e (Finset.mem_filter.mp he).1) (by omega)
    refine ⟨h :: xs, by simp [hlen], ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hh
      · exact hmem _ hx'
    · intro e he
      by_cases h' : h e.1 = h e.2
      · obtain ⟨x, hx, hx'⟩ := hsep e (Finset.mem_filter.mpr ⟨he, h'⟩)
        exact ⟨x, List.mem_cons_of_mem _ hx, hx'⟩
      · exact ⟨h, List.mem_cons_self, h'⟩

private def view (xs : List (Table n)) (a : Point n) : List Bit :=
  xs.map fun x => x a

private theorem sketch (S : Finset (Point n)) {w : ℕ} (hw : S.card ≤ 2 ^ w) :
    ∃ xs : List (Table n), xs.length = 2*w ∧ (∀ x ∈ xs, x ∈ base n) ∧
      ∀ a ∈ S, ∀ b ∈ S, view xs a = view xs b → a = b := by
  let D := (S ×ˢ S).filter fun e => e.1 ≠ e.2
  have hs : D.card < 2 ^ (2 * w) := by
    by_cases he : S = ∅
    · simp [D, he]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
    have hlt : D.card < (S ×ˢ S).card :=
      Finset.card_lt_card (Finset.filter_ssubset.mpr
        ⟨(a,a), Finset.mem_product.mpr ⟨ha,ha⟩, fun h => h rfl⟩)
    rw [Finset.card_product] at hlt
    rw [two_mul, pow_add]
    exact hlt.trans_le (Nat.mul_le_mul hw hw)
  obtain ⟨xs, hlen, hmem, hsep⟩ :=
    isolate _ D (fun _ he => (Finset.mem_filter.mp he).2) hs
  refine ⟨xs, hlen, hmem, ?_⟩
  intro a ha b hb h
  by_contra hne
  obtain ⟨x, hx, hdiff⟩ := hsep (a,b)
    (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩, hne⟩)
  exact hdiff (List.map_inj_left.mp h x hx)


private theorem lookup (xs : List (Table n)) (g : List Bit → Bit) :
    (fun a => g (view xs a)) ∈ layer (base n) xs := by
  induction xs generalizing g with
  | nil => exact constants (g [])
  | cons x xs ih =>
    rw [layer_cons]
    have h0 := ih (fun z => g (0 :: z))
    have h1 := ih (fun z => g (1 :: z))
    refine mem_sup.mpr ⟨_, h0, _, mem_map.mpr ⟨_, sub_mem h1 h0, rfl⟩, ?_⟩
    funext a
    change g (0 :: view xs a) + x a * (g (1 :: view xs a) - g (0 :: view xs a)) =
      g (x a :: view xs a)
    rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) (x a) with hx | hx <;> simp [hx]

private theorem price_bound (r d m : ℕ) : price r d m ≤ d * r := by
  induction d generalizing m with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [price_succ, Nat.succ_mul d r]
    exact Nat.add_le_add (ih _) (min_le_left _ _)

/-- Even a large abstract space can now be used as a prefix, since the
local score has been extended. -/
private theorem all_fit (V : Space n) (h : base n ≤ V) (b : ℕ) :
    Fits (finrank Bit (Table n) + b) V := by
  have hl := V.finrank_le
  exact ⟨h, by omega⟩

private theorem multiply (hp : ∀ c, Local r c p) (V : Space n)
    (hV : base n ≤ V) (e : Fin n → Table n) (he : ∀ i, e i ∈ V)
    (a : Table n) (ha : a ∈ V) (J : Finset (Fin n)) :
    p (adjoin (base n) (a * ∏ i ∈ J, e i)) ≤ p V + J.card := by
  suffices ∃ W : Space n, V ≤ W ∧ a * ∏ i ∈ J, e i ∈ W ∧ p W ≤ p V + J.card by
    obtain ⟨W, hw, he', hcost⟩ := this
    exact ((hp _).mono (all_fit _ (before _ _) 0) (all_fit _ (hV.trans hw) 0)
      (adjoin_le (hV.trans hw) he')).trans hcost
  induction J using Finset.induction_on with
  | empty => exact ⟨V, le_rfl, by simpa using ha, by simp⟩
  | @insert i J hi ih =>
    obtain ⟨W, hw, ht, hcost⟩ := ih
    let f := a * ∏ j ∈ J, e j
    have h' := (hp _).step (all_fit W (hV.trans hw) 0)
      (all_fit (adjoin W (f * e i)) ((hV.trans hw).trans (before _ _)) 0)
      ht (hw (he i))
    refine ⟨adjoin W (f * e i), hw.trans (before _ _), ?_, ?_⟩
    · rw [Finset.prod_insert hi, mul_comm (e i), ← mul_assoc]
      exact owns _ _
    · rw [Finset.card_insert_of_notMem hi, ← Nat.add_assoc]
      exact h'.trans (Nat.succ_le_succ hcost)

public theorem sparse : Claim.sparse := by
  classical
  intro n r b w hb p hp S hw
  obtain ⟨q, hq, heq⟩ := extension n r b hb p hp
  obtain ⟨xs, hlen, hmem, hsep⟩ := sketch S hw
  let V := layer (base n) xs
  have hV : base n ≤ V := layer_le _ _
  let c := finrank Bit (Table n) + (r+2)
  have hv : Fits c V := all_fit V hV (r+2)
  have hcost : q V ≤ 2*w*r := by
    have h := selectors n r c (by unfold c; omega) q (hq c) 0 (base n)
      (Nat.zero_le _) .start xs hmem V c hv le_rfl
      (by rw [sup_eq_left.mpr hV]; exact hv.2)
    rw [Nat.zero_add, hlen] at h
    exact h.trans (price_bound _ _ _)
  let good (z : List Bit) := ∃ a ∈ S, view xs a = z
  let dec (z : List Bit) : Point n := if h : good z then h.choose else 0
  have ds (z) (hz : good z) : dec z ∈ S ∧ view xs (dec z) = z := by
    rw [show dec z = hz.choose by simp [dec, hz]]
    exact hz.choose_spec
  let g (a : Point n) : Bit := if good (view xs a) then 1 else 0
  let e (i : Fin n) : Table n := fun a => 1 + (a i - dec (view xs a) i)
  have he (i : Fin n) : e i ∈ V := by
    have hi := lookup xs (fun z => dec z i)
    exact add_mem (hV (constants 1)) (sub_mem (hV (primary i)) hi)
  have hg : g ∈ V := lookup xs (fun z => if good z then 1 else 0)
  have hrep : indicator S = g * ∏ i, e i := by
    funext a
    rw [Pi.mul_apply, Finset.prod_apply]
    by_cases ha : a ∈ S
    · have hz : good (view xs a) := ⟨a, ha, rfl⟩
      have hd := ds _ hz
      have hd' := hsep _ hd.1 _ ha hd.2
      simp [indicator, g, hz, ha, e, hd']
    · by_cases hz : good (view xs a)
      · have hne : a ≠ dec (view xs a) := fun h => ha (h.symm ▸ (ds _ hz).1)
        have hi : ∃ i, a i ≠ dec (view xs a) i := by
          by_contra! h
          exact hne (funext h)
        obtain ⟨i, hi⟩ := hi
        have hzero : e i a = 0 :=
          (by decide : ∀ x y : Bit, x ≠ y → 1 + (x - y) = 0) _ _ hi
        have hz' : (∏ j, e j a) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hzero
        simp [indicator, ha, hz']
      · simp [indicator, ha, g, hz]
  rw [← heq _ (((initial n 0).more _).weaken (by omega)), hrep]
  have hm := multiply hq V hV e he g hg Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hm
  omega

end TruthMines.Results.BudgetedLocality
