module
public import WCCResearch.RoundCuts

/-!
# Exact residual criterion with arbitrary reference shapes

Separate two facts. An experiment of each finite length may admit a new
reference. A choice rule must use the same reference for all lengths tested
at a given datum and development. Neighborhoods on which a finite test of
the rule succeeds may shrink as the length grows. We impose no continuity
on the rule itself.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

open TruthMines.Core.Geometry.Lorentzian.MGHD

/-- Different maximal representatives are allowed their own references, as
in the draft statement. A field of values on nonmaximal developments is unused. -/
abbrev Profile (a : Data) := Development a → Cut a
abbrev Rule := ∀ a : Data, Profile a

def fulfills (a : Data) (p : Profile a) (n : ℕ) : Prop :=
  (∃ D : Development a, IsMaximalDevelopment.{0,0,0,0,0} D) ∧
  ∀ D : Development a, IsMaximalDevelopment.{0,0,0,0,0} D → trial D (p D) n

theorem fulfills_antitone (a : Data) (p : Profile a) :
    Antitone (fulfills a p) := by
  intro n m hnm h
  exact ⟨h.1,fun D hd => trial_antitone D _ hnm (h.2 D hd)⟩

theorem censored_iff_profile (a : Data) :
    censored a ↔ ∃ p : Profile a, ∀ n : ℕ, fulfills a p n := by
  classical
  rw [censored_iff_per_development]
  constructor
  · rintro ⟨he,h⟩
    have chooseCut (D : Development a) : ∃ B : Cut a,
        IsMaximalDevelopment.{0,0,0,0,0} D → ∀ n, trial D B n := by
      by_cases hm : IsMaximalDevelopment.{0,0,0,0,0} D
      · obtain ⟨R,hR⟩ := h D hm
        exact ⟨R,fun _ => hR⟩
      · exact ⟨roundReferences 0 a,fun h' => (hm h').elim⟩
    choose p hp using chooseCut
    exact ⟨p,fun n => ⟨he,fun D hm => hp D hm n⟩⟩
  · rintro ⟨p,h⟩
    exact ⟨(h 0).1,fun D hm => ⟨p D,fun n => (h n).2 D hm⟩⟩

/-- Here alone the reference is allowed to change with the requested length. -/
def available (a : Data) (n : ℕ) : Prop := ∃ p : Profile a, fulfills a p n

/-- For all experiments up to index n the fixed choice obtains every
attainable length. The rule does not receive the length as input. -/
def matchesThrough (a : Data) (p : Profile a) (n : ℕ) : Prop :=
  ∀ k ≤ n, available a k → fulfills a p k

theorem matches_antitone (a : Data) (p : Profile a) :
    Antitone (matchesThrough a p) := fun _ _ h hp k hk => hp k (hk.trans h)

theorem matches_finite (a : Data) (n : ℕ) : ∃ p : Profile a, matchesThrough a p n := by
  induction n with
  | zero =>
    by_cases h : available a 0
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,fun _ hk _ => fulfills_antitone a p hk hp⟩
    · exact ⟨fun _ => roundReferences 0 a,fun k hk h' => (h (Nat.eq_zero_of_le_zero hk ▸ h')).elim⟩
  | succ n ih =>
    by_cases h : available a (n+1)
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,fun _ hk _ => fulfills_antitone a p hk hp⟩
    · obtain ⟨p,hp⟩ := ih
      refine ⟨p,?_⟩
      intro k hk hav
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact (h hav).elim
      · exact hp k (Nat.le_of_lt_succ hlt) hav

def matched (R : Rule) (n : ℕ) : Set Data := {a | matchesThrough a (R a) n}
def achieved (R : Rule) (n : ℕ) : Set Data := {a | fulfills a (R a) n}

/-- Extend successful references on a dense Gδ to a single rule on all data.
At a point outside the Gδ take one violated open constraint and match only
through that finite index. -/
theorem rule_of_claim (h : Claim.weakCosmicCensorship) :
    ∃ R : Rule, ∀ n : ℕ, Dense (interior (matched R n)) := by
  classical
  obtain ⟨G,hg,hd,hs⟩ := h
  obtain ⟨U,ho,hG⟩ := hg.eq_iInter_nat
  let V (n : ℕ) := ⋂ i ∈ Finset.range (n+1), U i
  have vo (n : ℕ) : IsOpen (V n) := isOpen_biInter_finset (fun i _ => ho i)
  have sub (n : ℕ) : G ⊆ V n := by
    rw [hG]
    exact fun _ hx => mem_iInter₂.mpr (fun i _ => mem_iInter.mp hx i)
  have aux (a : Data) : ∃ p : Profile a, ∀ n : ℕ, a ∈ V n → matchesThrough a p n := by
    by_cases ha : a ∈ G
    · obtain ⟨p,hp⟩ := (censored_iff_profile a).mp (hs a ha)
      exact ⟨p,fun _ _ k _ _ => hp k⟩
    · rw [hG,mem_iInter] at ha
      obtain ⟨i,hi⟩ := not_forall.mp ha
      obtain ⟨p,hp⟩ := matches_finite a i
      refine ⟨p,?_⟩
      intro n hn
      have hlt : n < i := lt_of_not_ge fun hle =>
        hi (mem_iInter₂.mp hn i (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
      exact matches_antitone a p hlt.le hp
  choose R hR using aux
  refine ⟨R,fun n => hd.mono ((sub n).trans ?_)⟩
  exact interior_maximal (fun a ha => hR a n ha) (vo n)

/-- This equivalence has no global stability, gluing, finite trial existence or
regularity hypotheses. Its first conjunct allows the reference to depend on n. -/
theorem claim_iff_rule :
    Claim.weakCosmicCensorship ↔
      (∀ n : ℕ, {a | available a n} ∈ residual Data) ∧
      ∃ R : Rule, ∀ n : ℕ, Dense (interior (matched R n)) := by
  constructor
  · intro h
    refine ⟨fun n => mem_of_superset (claim_iff_residual.mp h) ?_,rule_of_claim h⟩
    intro a ha
    obtain ⟨p,hp⟩ := (censored_iff_profile a).mp ha
    exact ⟨p,hp n⟩
  · rintro ⟨hav,R,hr⟩
    have h₁ : ∀ᶠ a in residual Data, ∀ n : ℕ, available a n :=
      eventually_countable_forall.mpr hav
    have h₂ : ∀ᶠ a in residual Data, ∀ n : ℕ, a ∈ matched R n := by
      refine eventually_countable_forall.mpr fun n => ?_
      exact mem_of_superset (residual_of_dense_open isOpen_interior (hr n)) interior_subset
    apply claim_iff_residual.mpr
    exact mem_of_superset (inter_mem h₁ h₂) fun a ha =>
      (censored_iff_profile a).mpr ⟨R a,fun n => ha.2 n n le_rfl (ha.1 n)⟩

/-- For any specified dense pool of exact ends, the second conjunct can be
tested with centers restricted to compact changes of those ends. -/
theorem claim_iff_rule_byEnd (S : Set Data) (hd : Dense (exactPool S)) :
    Claim.weakCosmicCensorship ↔
      (∀ n : ℕ, {a | available a n} ∈ residual Data) ∧
      ∃ R : Rule, ∀ n : ℕ, Dense (interior (matched R n) ∩ exactPool S) := by
  rw [claim_iff_rule]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨R,hR⟩
    refine ⟨R,fun n => ?_⟩
    rw [dense_iff_closure_eq,closure_inter_dense isOpen_interior hd]
    exact dense_iff_closure_eq.mp (hR n)
  · rintro ⟨R,hR⟩
    exact ⟨R,fun n => (hR n).mono inter_subset_left⟩

theorem claim_iff_achieved_byEnd (S : Set Data) (hd : Dense (exactPool S))
    (hav : ∀ a n, available a n) :
    Claim.weakCosmicCensorship ↔
      ∃ R : Rule, ∀ n : ℕ, Dense (interior (achieved R n) ∩ exactPool S) := by
  have eq (R : Rule) (n : ℕ) : matched R n = achieved R n := by
    ext a
    exact ⟨fun h => h n le_rfl (hav a n),
      fun h k hk _ => fulfills_antitone a (R a) hk h⟩
  rw [claim_iff_rule_byEnd S hd]
  have ha : ∀ n : ℕ, {a | available a n} ∈ residual Data :=
    fun n => Eventually.of_forall (fun a => hav a n)
  simp_rw [eq]
  exact and_iff_right ha


end Weighted
end TruthMines.Results.WeakCosmicCensorship
