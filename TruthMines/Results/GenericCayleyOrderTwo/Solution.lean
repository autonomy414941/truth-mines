module

public import TruthMines.Results.GenericCayleyOrderTwo.Statement
public import TruthMines.Core.GroupTheory.FiniteAbelianTwoPrimary
public import TruthMines.Results.GenericCayleyOrderTwo.FiniteCritical
public import TruthMines.Results.GenericCayleyOrderTwo.GenericCount
public import TruthMines.Results.GenericCayleyOrderTwo.TypeClassification

/-! The complete two-way correspondence on actual critical groups. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo
open TruthMines.Core.GroupTheory.FiniteAbelianTwoPrimary
open TruthMines.Core.GroupTheory.NaturalMultiples

universe u

/-- Every connected generic binary Cayley graph has a smaller connected
nongeneric graph whose entire 2-primary critical group is exactly the
image of doubling on the original graph's 2-primary critical group.
The explicit corrected fold works at every sufficiently deep precision,
and conversely every connected nongeneric smaller graph occurs. -/
theorem full_generic_primary_correspondence : Claim.full_generic_primary_correspondence.{u} := by
  intro d
  refine ⟨?_,?_,?_⟩
  · intro P _ _ hP
    obtain ⟨i,hi⟩ := primary_uniform_exponent (A:=P)
    refine ⟨⟨i,?_⟩,?_⟩
    · intro p
      apply Subtype.ext
      exact congrArg (fun x : TwoPrimary P => x.val) (hi ⟨p.val,hP p.val⟩)
    intro k hk
    have suff (h : GenericTypeCondition d k P) : ∃ w : Vertex (d+1) → ℕ, generic w ∧ connected w ∧
        primitive w ∧ w 0=0 ∧ Nonempty (TwoPrimary (CriticalGroup w) ≃+ P) := by
      obtain ⟨hc,q,hq,hqc,_,_,⟨iso⟩⟩ := h
      exact primitive_generic_type_sufficient d hP hc q hq hqc iso
    refine ⟨?_,suff⟩
    constructor
    · rintro ⟨w,hw,hc,⟨iso⟩⟩
      exact generic_type_necessary d k w hw hc iso hk
    · intro h
      obtain ⟨w,hw,hc,_,_,iso⟩ := suff h
      exact ⟨w,hw,hc,iso⟩
  · intro w hw hc
    letI := critical_finite d.succ w hc
    obtain ⟨k,hk⟩ := primary_uniform_exponent (A := CriticalGroup w)
    refine ⟨⟨k,killed_mono k (k+1) (by omega) hk⟩,exists_split d _ hw,?_⟩
    intro e he k hk
    obtain ⟨hex,his⟩ := forward_precision d (k+1) w e he
    refine ⟨hex,?_⟩
    intro q hqc hq
    letI := critical_finite d q hqc
    obtain ⟨hqg,⟨iso⟩⟩ := his q hq
    exact ⟨hqg,⟨primary_forward k hk (precision_group_equiv (k+1) iso)⟩⟩
  · intro q hq hc k hk
    letI := critical_finite d q hc
    obtain ⟨w,e,he,hwc,hwp,hw0,hwg,hcorr,⟨iso⟩⟩ := reverse_precision d k q hq
    letI := critical_finite d.succ w hwc
    exact ⟨w,e,he,hwg,hwc,hwp,hw0,hcorr,⟨primary_reverse k hk (precision_group_equiv (k+1) iso)⟩⟩

end TruthMines.Results.GenericCayleyOrderTwo
