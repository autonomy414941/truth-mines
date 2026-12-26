module

public import TruthMines.Results.EDSFixedAlphabet.Blocks.BlockAction
public import Mathlib.Tactic.Choose

@[expose] public section

namespace TruthMines.EDS.BlockAction
open RankBlocks GreenQuotient
variable {K V S : Type*} [Field K] [AddCommGroup V] [Module K V] [Monoid S]
  [FiniteDimensional K V]
variable (R : S →* Module.End K V) {r : ℕ}
variable (hm : ∀ x : S, R x≠0 → r≤rk R x)

noncomputable def rep (b : Block R r) : Probe R r := Classical.choose b.property
omit [FiniteDimensional K V] in
theorem sig_rep (b : Block R r) : sig R r (rep R b).val=b.val :=
  Classical.choose_spec b.property

omit [FiniteDimensional K V] in
theorem sub_rg (x : Probe R r) {b : Set (Probe R r)} (h : sig R r x.val=b) :
    LinearMap.range (R x.val) ≤ blockSub R b :=
  le_iSup_of_le x (le_iSup_of_le h le_rfl)

include hm in
theorem source_unique [Finite S] (ir : Irred R) (inj : Function.Injective R) (ds : IdempotentClosureDS S)
    (t : Probe R r) (b c : Block R r) (hb : t∈b.val) (hc : t∈c.val) : b=c := by
  rw [← sig_rep R b] at hb
  rw [← sig_rep R c] at hc
  apply Subtype.ext
  exact (sig_rep R b).symm.trans ((sig_overlap R hm ir inj ds _ _ t hb hc).trans (sig_rep R c))

noncomputable def eval (s : S) (x : Probe R r) : Option (Block R r) := by
  classical
  exact if h : R (s*x.val)≠0 then some ⟨sig R r (s*x.val),⟨extendLeft R hm s x h,rfl⟩⟩ else none

theorem eval_none (s : S) (x : Probe R r) : eval R hm s x=none ↔ R (s*x.val)=0 := by
  classical
  by_cases h : R (s*x.val)=0 <;> simp [eval,h]

theorem eval_some (s : S) (x : Probe R r) (c : Block R r) :
    eval R hm s x=some c ↔ R (s*x.val)≠0 ∧ sig R r (s*x.val)=c.val := by
  classical
  by_cases h : R (s*x.val)=0
  · simp [eval,h]
  · rw [eval,dite_eq_left h]
    constructor
    · intro he
      exact ⟨h,congrArg Subtype.val (Option.some.inj he)⟩
    · rintro ⟨_,hh⟩
      exact congrArg some (Subtype.ext hh)

theorem eval_congr (ir : Irred R) (s : S) (x y : Probe R r)
    (eq : sig R r x.val=sig R r y.val) : eval R hm s x=eval R hm s y := by
  have eq' := sig_left R hm s _ _ eq
  have eqn : R (s*x.val)≠0 ↔ R (s*y.val)≠0 := by
    rw [← sig_nonempty R hm ir x, ← sig_nonempty R hm ir x,eq']
  cases hh : eval R hm s y with
  | none =>
    apply (eval_none R hm _ _).mpr
    by_contra h
    exact (eqn.mp h) ((eval_none R hm _ _).mp hh)
  | some c =>
    obtain ⟨hn,hs⟩ := (eval_some R hm _ _ _).mp hh
    exact (eval_some R hm _ _ _).mpr ⟨eqn.mpr hn,eq'.trans hs⟩

noncomputable def step (s : S) (b : Block R r) := eval R hm s (rep R b)

theorem step_one (b : Block R r) : step R hm 1 b=some b := by
  apply (eval_some R hm _ _ _).mpr
  simpa only [one_mul] using And.intro (rep R b).property.1 (sig_rep R b)

theorem step_multiply (ir : Irred R) (s t : S) (b : Block R r) :
    step R hm (s*t) b=(step R hm t b).bind (step R hm s) := by
  let x := rep R b
  change eval R hm (s*t) x=(eval R hm t x).bind (step R hm s)
  cases hh : eval R hm t x with
  | none =>
    apply (eval_none R hm _ _).mpr
    have hz := (eval_none R hm _ _).mp hh
    rw [mul_assoc,map_mul,hz,mul_zero]
  | some c =>
    obtain ⟨hn,hs⟩ := (eval_some R hm _ _ _).mp hh
    let y := extendLeft R hm t x hn
    have hsy : eval R hm s y=eval R hm s (rep R c) :=
      eval_congr R hm ir s y _ (hs.trans (sig_rep R c).symm)
    change eval R hm (s*t) x=eval R hm s (rep R c)
    rw [← hsy]
    cases hy : eval R hm s y with
    | none =>
      apply (eval_none R hm _ _).mpr
      have h := (eval_none R hm _ _).mp hy
      simpa [y,extendLeft,mul_assoc] using h
    | some d =>
      apply (eval_some R hm _ _ _).mpr
      have h := (eval_some R hm _ _ _).mp hy
      simpa [y,extendLeft,mul_assoc] using h

theorem step_injective [Finite S] (ir : Irred R) (inj : Function.Injective R) (ds : IdempotentClosureDS S)
    (s : S) (b c d : Block R r) (hb : step R hm s b=some d) (hc : step R hm s c=some d) : b=c := by
  obtain ⟨nb,ib⟩ := (eval_some R hm _ _ _).mp hb
  obtain ⟨_,ic⟩ := (eval_some R hm _ _ _).mp hc
  obtain ⟨p,hp⟩ := (sig_nonempty R hm ir (rep R b) _).mpr nb
  have hx := partial_inj R hm ir inj ds s (rep R b) (rep R c) p hp (ic ▸ (ib ▸ hp))
  exact Subtype.ext ((sig_rep R b).symm.trans (hx.trans (sig_rep R c)))

theorem maps_block (ir : Irred R) (s : S) (b d : Block R r) (hst : step R hm s b=some d) :
    Submodule.map (R s) (blockSub R b.val) ≤ blockSub R d.val := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply iSup_le; intro x; apply iSup_le; intro hx v hv
  obtain ⟨u,rfl⟩ := hv
  have he : eval R hm s x=some d :=
    (eval_congr R hm ir s _ _ (hx.trans (sig_rep R b).symm)).trans hst
  obtain ⟨hn,hs⟩ := (eval_some R hm _ _ _).mp he
  let y := extendLeft R hm s x hn
  apply sub_rg R y hs
  exact ⟨u,by simp [y,extendLeft]⟩

theorem kills_block (ir : Irred R) (s : S) (b : Block R r) (hst : step R hm s b=none) :
    blockSub R b.val ≤ LinearMap.ker (R s) := by
  apply iSup_le; intro x; apply iSup_le; intro hx
  apply (zero_mul_iff R _ _).mp
  apply (eval_none R hm _ _).mp
  exact (eval_congr R hm ir s _ _ (hx.trans (sig_rep R b).symm)).trans hst

end TruthMines.EDS.BlockAction
