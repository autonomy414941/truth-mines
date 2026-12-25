module

public import TruthMines.Results.RandomTranslateCoverage.Accounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simultaneous estimates by splitting off the last block
-/

@[expose] public section

namespace TruthMines.Results.RandomTranslateCoverage

open Finset Real
open scoped BigOperators Pointwise

noncomputable section


variable {N : ℕ} [NeZero N] {k L h C T u : ℝ} {m n s : ℕ}
    {rep : Finset (ZMod N) → Finset (ZMod N)}

/-- d is the deficit carried by already processed blocks. This predicate
allows all values of the accumulated exponent v and of d. Only the weight
needs to be specified in advance. -/
def Works (rep : Finset (ZMod N) → Finset (ZMod N)) (T g ξ : ℝ) (m : ℕ)
    (qs : List (Finset (ZMod N))) (W : ZMod N → ℝ) : Prop :=
  ∀ v d : ℝ, 0 ≤ d → exp (-v) ≤ mass W + d →
    BlockEstimates rep ⌊T⌋₊ g ξ (2 * ξ) (d + 2 * m * ξ) qs W v

lemma works_cons {W : ZMod N → ℝ} {Q : Finset (ZMod N)}
    {qs : List (Finset (ZMod N))} {g ξ : ℝ}
    (ht : 0 ≤ T) (hξ : 0 ≤ ξ)
    (hr : Replaces rep W (rows qs) Q T g ξ)
    (hstep : ∀ B, B.card ≤ ⌊T⌋₊ → Accurate W Q (rep B) ξ ∧
      Works rep T g ξ m qs (residual W Q (rep B))) :
    Works rep T g ξ (m+1) (Q :: qs) W := by
  intro v d hd hv
  rw [BlockEstimates]
  refine ⟨fun B hB => hr B ((Nat.cast_le.mpr hB).trans (Nat.floor_le ht)),
    fun B hB => (hstep B hB).1.1, ?_⟩
  intro B hB
  obtain ⟨⟨_,ha⟩,hw⟩ := hstep B hB
  rw [Nat.cast_succ, show d + 2 * ((m : ℝ) + 1) * ξ = d + 2 * ξ + 2 * m * ξ by ring]
  apply hw _ _ (by positivity)
  let a := (Q.card : ℝ) * (rep B).card / N
  have he : exp (-a) ≤ 1 := exp_le_one_iff.mpr (by unfold a; exact neg_nonpos.mpr (by positivity))
  rw [neg_add, exp_add]
  apply (mul_le_mul_of_nonneg_right hv (exp_pos _).le).trans
  change exp (-a) * mass W ≤ mass (residual W Q (rep B)) + 2 * ξ at ha
  change (mass W + d) * exp (-a) ≤ _
  linarith only [ha, mul_le_of_le_one_right hd he]

/-- A schedule specifies both the blocks and the event that the prefixes
at the cuts are regular. Keeping the two failure bounds separate avoids
charging a union over representative words for prefix regularity. -/
structure Schedule (rep : Finset (ZMod N) → Finset (ZMod N)) (k L h C T u : ℝ) (n m : ℕ)
    (blocks : Word N n → List (Finset (ZMod N))) (ready : Word N n → Prop) : Prop where
  partition : ∀ x, Function.Injective x → rows (blocks x) = univ.image x ∧
    (blocks x).length = m ∧ PartitionBound k C h (blocks x)
  regular : Typically ready (m * exp (-8 * L))
  estimates : ∀ W : ZMod N → ℝ, (∀ a, W a ∈ Set.Icc (0 : ℝ) 1) →
    Typically (fun x => Function.Injective x → ready x →
      Works rep T (k / L) (tolerance C h) m (blocks x) W) (risk u m)

namespace Window

variable (w : Window N k L h C T u)
  {blocks : Word N n → List (Finset (ZMod N))} {ready : Word N n → Prop}
  (sched : Schedule rep k L h C T u n m blocks ready)
  (hf : ∀ B j, ‖phaseSum B j - phaseSum (rep B) j‖ ≤ 2 * B.card * k ^ (-1 / 8 : ℝ))
  {S : Finset (Finset (ZMod N))}
  (hcount : S.card ≤ exp (u ^ 4)) (hsmall : ∀ R ∈ S, R.card ≤ T)
  (hrep : ∀ B, B.card ≤ ⌊T⌋₊ → rep B ∈ S)

include w sched hf hcount hsmall hrep in
private lemma step_estimates (hn : (n : ℝ) ≤ k) (hs : (s : ℝ) ≤ k)
    (hsize : (s : ℝ) ≤ 2 * k / (exp C * h ^ 7))
    (W : ZMod N → ℝ) (hW : ∀ a, W a ∈ Set.Icc (0 : ℝ) 1) :
    Typically (fun z : Word N n × Word N s =>
      Function.Injective (Fin.append z.1 z.2) →
      (ready z.1 ∧ (Function.Injective z.1 → Regular (univ.image z.1) k L)) →
      Works rep T (k / L) (tolerance C h) (m+1)
        (univ.image z.2 :: blocks z.1) W) (risk u (m+1)) := by
  let ξ := tolerance C h
  let test (x : Word N n) (y : Word N s) :=
    Function.Injective x → Regular (univ.image x) k L → Function.Injective y →
      Replaces rep W (univ.image x) (univ.image y) T (k / L) ξ
  have ht (x : Word N n) : Typically (test x) (exp (-k)) := by
    by_cases h : Function.Injective x ∧ Regular (univ.image x) k L
    · exact (w.hidden_test hs rep hf W (univ.image x) (by rwa [word_card h.1]) hW h.2).mono
        fun _ hy _ _ => hy
    · exact Typically.trivial (fun _ hx hr => (h ⟨hx,hr⟩).elim) (exp_pos _).le
  let step (R : Finset (ZMod N)) (z : Word N n × Word N s) :=
    (Function.Injective z.2 → Accurate W (univ.image z.2) R ξ) ∧
    (Function.Injective z.1 → ready z.1 →
      Works rep T (k/L) ξ m (blocks z.1) (residual W (univ.image z.2) R))
  have hstep (R : Finset (ZMod N)) (hR : R ∈ S) :
      Typically (step R) (exp (-(u^6)) + risk u m) := by
    exact (Typically.fiber (α := Word N n) (p := fun _ y => Function.Injective y →
      Accurate W (univ.image y) R ξ)
      (fun _ => w.accurate hs hsize W hW R (hsmall R hR))).and
      (Typically.left (p := fun x y => Function.Injective x → ready x →
        Works rep T (k/L) ξ m (blocks x) (residual W (univ.image y) R))
        (fun y => sched.estimates _ (residual_bound W (univ.image y) R hW)))
  apply (((Typically.fiber ht).and (Typically.all S hstep)).weaken
    (w.risk_step hcount m)).mono
  rintro ⟨x,y⟩ ⟨htest,hnext⟩ hi ⟨hx,hp⟩
  obtain ⟨hi₁,hi₂,_⟩ := append_inj hi
  apply works_cons w.tp.le w.tol.1.le
  · rw [(sched.partition x hi₁).1]
    exact htest hi₁ (hp hi₁) hi₂
  · intro B hB
    obtain ⟨ha,hw⟩ := hnext (rep B) (hrep B hB)
    exact ⟨ha hi₂,hw hi₁ hx⟩


include w sched hf hcount hsmall hrep in
private lemma step (hn : (n : ℝ) ≤ k) (hs : (s : ℝ) ≤ k)
    (hsize : (s : ℝ) ≤ 2 * k / (exp C * h ^ 7)) :
    ∃ b r, Schedule rep k L h C T u (n+s) (m+1) b r := by
  let e : Word N (n+s) ≃ Word N n × Word N s := (Fin.appendEquiv n s).symm
  let b (z : Word N n × Word N s) := univ.image z.2 :: blocks z.1
  let r (x : Word N n) := ready x ∧ (Function.Injective x → Regular (univ.image x) k L)
  refine ⟨fun a => b (e a), fun a => r (e a).1, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨⟨x,y⟩,rfl⟩ := e.symm.surjective a
    rw [e.apply_symm_apply]
    change Function.Injective (Fin.append x y) at ha
    obtain ⟨hi,hj,hd⟩ := append_inj ha
    obtain ⟨hrow,hm,hq⟩ := sched.partition x hi
    change rows (univ.image y :: blocks x) = univ.image (Fin.append x y) ∧ _
    simp only [rows, hrow, append_rows, b, List.length_cons, hm, PartitionBound,
      word_card hj, hd, hsize, hq, and_self]
  · obtain ⟨_,_,hl,_,_,_,_,_,_,hlk,_⟩ := w.sizes
    have hr : Typically r (m * exp (-8 * L) + exp (-8 * L)) :=
      sched.regular.and (regular_typically w.kp hn w.hN w.logN hl hlk)
    rw [Nat.cast_succ, add_mul, one_mul]
    exact Typically.pull e (Typically.left (p := fun x _ => r x) (fun _ => hr))
  · intro W hW
    have ht := Typically.pull e
      (w.step_estimates sched hf hcount hsmall hrep hn hs hsize W hW)
    apply ht.mono
    intro a h ha
    exact h (by change Function.Injective (e.symm (e a)); rwa [e.symm_apply_apply])

include w hf hcount hsmall hrep in
lemma arrange {l : ℕ} (hl : (l : ℝ) ≤ 2 * k / (exp C * h ^ 7))
    (hn : (n : ℝ) ≤ k) (hcap : n ≤ m * l) :
    ∃ b r, Schedule rep k L h C T u n m b r := by
  induction m generalizing n with
  | zero =>
    have hn0 : n = 0 := by simpa using hcap
    subst n
    refine ⟨fun _ => [], fun _ => True, fun x _ => ?_,
      Typically.trivial (fun _ => trivial) (by simp), fun W _ => ?_⟩
    · simp [rows, PartitionBound]
    · apply Typically.trivial _ (exp_pos _).le
      intro x _ _ v d _ hv
      simpa only [BlockEstimates, Nat.cast_zero, mul_zero, zero_mul, add_zero, mass,
        sub_le_iff_le_add] using hv
  | succ m ih =>
    rw [Nat.succ_mul] at hcap
    let j := n - l
    let t := min n l
    have he : n = j + t := by unfold j t; omega
    have hj : (j : ℝ) ≤ k := (Nat.cast_le.mpr (Nat.sub_le n l)).trans hn
    have ht : (t : ℝ) ≤ k := (Nat.cast_le.mpr (min_le_left n l)).trans hn
    have htl : (t : ℝ) ≤ 2 * k / (exp C * h ^ 7) :=
      (Nat.cast_le.mpr (min_le_right n l)).trans hl
    obtain ⟨b,r,hb⟩ := ih hj (by unfold j; omega)
    rw [he]
    exact w.step hb hf hcount hsmall hrep hj ht htl

include w in
lemma schedule {a : ℕ} (ha : (a : ℝ) = k) (hr : Approximates a rep) :
    ∃ m : ℕ, ∃ b r, (m : ℝ) ≤ 2 * exp C * h ^ 7 ∧ Schedule rep k L h C T u a m b r := by
  obtain ⟨S,hc,hs,hr'⟩ := w.family ha hr
  have hf := hr.2.1
  rw [ha] at hf
  let z := exp C * h ^ 7
  let m := ⌈z⌉₊
  let l := ⌈k / z⌉₊
  have hz : 1 ≤ z := w.block_range.1
  have hz' : 0 < z := by linarith
  have hk : z ≤ k := by
    have := w.block_range.2.trans w.lk
    unfold z at *
    linarith
  have hm : (m : ℝ) ≤ 2 * exp C * h ^ 7 := by
    apply (Nat.ceil_lt_add_one hz'.le).le.trans
    unfold z at *
    linarith
  have hl : (l : ℝ) ≤ 2 * k / (exp C * h ^ 7) := by
    have hd := (one_le_div hz').mpr hk
    apply (Nat.ceil_lt_add_one (by linarith : 0 ≤ k / z)).le.trans
    change _ ≤ 2 * k / z
    rw [mul_div_assoc]
    linarith
  have hcap : a ≤ m * l := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul, ha]
    exact le_trans (le_of_eq (mul_div_cancel₀ k hz'.ne').symm)
      (mul_le_mul (Nat.le_ceil z) (Nat.le_ceil (k/z)) (by have := w.kp; positivity)
        (by positivity))
  obtain ⟨b,r,h⟩ := w.arrange hf hc hs hr' hl ha.le hcap
  exact ⟨m,b,r,hm,h⟩

end Window

end

end TruthMines.Results.RandomTranslateCoverage
