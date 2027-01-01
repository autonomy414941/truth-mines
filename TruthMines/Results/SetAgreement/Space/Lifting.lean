module

public import TruthMines.Results.SetAgreement.Space.Freeze

/-!
# Lifting a filling from a smaller team

On a piece with frozen coordinates the boundary splits in two. All
terms differentiating a frozen coordinate have already reached the
requested target. The remaining differential is that of the smaller
team, with an exact degree shift.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Scene

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset Function

variable {P A V S D : Type} [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Disk P A V S}
  {F : Finset P} {i : P} {u : Post A V S} {C : Finset A} {r : A → ℚ} {b : ℕ}

omit [DecidableEq P] [DecidableEq A] in
theorem Pins.fixed (p : W.Pins M x F) (e : Follows x y F)
    {s : S} (h : y.box i = {s}) : i ∉ F := by
  intro hi
  have := p.card e hi
  simp [h] at this

omit [DecidableEq A] in
theorem Pins.cover (p : W.Pins M x F) (e : Follows x y F) (a : A) :
    (W.freeze x F C r).Covers M y a ↔ W.Covers M y a := by
  constructor
  · rintro ⟨j,hj,hp,hq⟩
    obtain ⟨ht,hf⟩ := mem_sdiff.mp hj
    exact ⟨j,ht,fun h => hp (mem_sdiff.mpr ⟨h,hf⟩),hq⟩
  rintro ⟨j,hj,hp,t,ht,hq⟩
  exact ⟨j,mem_sdiff.mpr ⟨hj,p.fixed e ht⟩,fun h => hp (mem_sdiff.mp h).1,t,ht,hq⟩

omit [DecidableEq A] in
theorem Pins.dead (p : W.Pins M x F) (l : W.Limits x F C r) (e : Follows x y F)
    (h : W.Dead M y) : (W.freeze x F C r).Dead M y := by
  obtain ⟨j,hj,t,ht,hs⟩ := h
  refine ⟨j,mem_sdiff.mpr ⟨hj,p.fixed e ht⟩,t,ht,hs.imp_right ?_⟩
  rintro ⟨a,ha,hn⟩
  exact ⟨a,ha,fun h => hn (h.imp (fun g => l.slots g) fun g => ⟨(mem_sdiff.mp g.1).1,g.2⟩)⟩

omit [DecidableEq A] [DecidableEq S] in
theorem escape (inc : W.slots ⊆ W.extra) (h : (W.freeze x F C r).Dead M y) :
    W.Dead M y ∨ ∃ a ∈ W.slots, a ∉ C ∧ W.Covers M y a := by
  obtain ⟨j,hj,t,ht,hs⟩ := h
  obtain ⟨hu,hf⟩ := mem_sdiff.mp hj
  rcases hs with hs | ⟨a,ha,hn⟩
  · exact .inl ⟨j,hu,t,ht,.inl hs⟩
  by_cases hm : a ∈ W.slots
  · have hc : a ∉ C := fun he => hn (.inl he)
    have hp : j ∉ W.probe := fun hp => hn (.inr ⟨mem_sdiff.mpr ⟨hp,hf⟩,inc hm⟩)
    exact .inr ⟨a,hm,hc,j,hu,hp,t,ht,ha⟩
  exact .inl ⟨j,hu,t,ht,.inr ⟨a,ha,fun h => hn (.inr
    ⟨mem_sdiff.mpr ⟨(h.resolve_left hm).1,hf⟩,(h.resolve_left hm).2⟩)⟩⟩

omit [DecidableEq A] [DecidableEq S] in
theorem back_dead (inc : W.slots ⊆ W.extra)
    (h : (W.freeze x F W.slots r).Dead M y) : W.Dead M y :=
  (escape inc h).resolve_right fun ⟨_,ha,he,_⟩ => he ha

omit [DecidableEq A] in
theorem Pins.back_level (p : W.Pins M x F) (l : W.Limits x F C r)
    (hp : W.probe.card ≤ 1) (hb : F.card ≤ b)
    (h : (W.freeze x F C r).Level M (b - F.card + 1) y) :
    W.Level M (b+1) y := by
  refine ⟨p.lift l hp h.1,?_⟩
  rw [p.dim (Pins.same h.1)]
  have he : y.dim (W.team \ F) ≤ b - F.card + 1 := h.2
  omega

theorem Pins.split (p : W.Pins M x F) {Q : Disk P A V S → Prop}
    {z : Ch (Disk P A V S)} (hz : On Q z) :
    bind z (Disk.bd W.team) = bind z (Disk.bd (W.team \ F)) + bind z (Disk.bd F) := by
  rw [← hz.distrib]
  exact hz.cong fun y _ => by
    simpa only [sdiff_union_of_subset p.sub] using
      Disk.bd_union (T := W.team \ F) (U := F) sdiff_disjoint y

def Within (W : Scene P A V S) (M : Protocol P A V S D) (b : ℕ)
    (Q : Disk P A V S → Prop) (y : Disk P A V S) := W.Level M b y ∧ Q y

theorem Pins.transfer (p : W.Pins M x F) (g : W.Good M) (l : W.Limits x F C r)
    (_hb : F.card ≤ b)
    {I L B Q : Disk P A V S → Prop}
    (solve : Move (Disk.bd (W.team \ F))
      ((W.freeze x F C r).Within M (b - F.card) Q)
      ((W.freeze x F C r).Within M (b - F.card + 1) Q) ((W.freeze x F C r).Dead M))
    (sub : ∀ y, I y → (W.freeze x F C r).Within M (b - F.card) Q y)
    (closed : ∀ y, (W.freeze x F C r).Fit M y → Q y →
      ∀ a ∈ y.cuts (W.team \ F), Q (y.cut a))
    (out : ∀ y, (W.freeze x F C r).Within M (b - F.card + 1) Q y → L y)
    (lost : ∀ y, (W.freeze x F C r).Fit M y → Q y → ∀ a ∈ y.cuts F, B (y.cut a))
    (term : ∀ y, (W.freeze x F C r).Fit M y → Q y →
      (B y ↔ (W.freeze x F C r).Dead M y)) :
    Move (Disk.bd W.team) I L B := by
  let R := W.freeze x F C r
  let H y := R.Fit M y ∧ Q y
  have gd := p.good g l
  have rest {z : Ch (Disk P A V S)} (h : On H z) :
      On H (bind z (Disk.bd (W.team \ F))) :=
    h.subst fun _ hx => Disk.bd_on fun _ ha =>
      ⟨hx.1.cut gd ha,closed _ hx.1 hx.2 _ ha⟩
  have drop {z : Ch (Disk P A V S)} (h : On H z) :
      On B (bind z (Disk.bd F)) :=
    h.subst fun _ hx => Disk.bd_on (lost _ hx.1 hx.2)
  intro z hz hdz
  have hr := hz.mono sub
  have h : On H z := hr.mono fun _ hy => ⟨hy.1.1,hy.2⟩
  rw [p.split h,add_comm] at hdz
  have hd := (drop h).elim hdz
  obtain ⟨w,hw,hw'⟩ := solve z hr ((hd.both (rest h)).mono fun _ hy =>
    (term _ hy.2.1 hy.2.2).mp hy.1)
  have he : On H w := hw.mono fun _ hy => ⟨hy.1.1,hy.2⟩
  refine ⟨w,hw.mono out,?_⟩
  rw [p.split he,← add_assoc]
  exact .add ((hw'.both (h.add (rest he))).mono fun _ hy =>
    (term _ hy.2.1 hy.2.2).mpr hy.1) (drop he)

end TruthMines.Results.SetAgreement.Space.Scene
