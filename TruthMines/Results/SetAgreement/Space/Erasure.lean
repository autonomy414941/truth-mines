module

public import TruthMines.Results.SetAgreement.Space.Transfer

/-!
# Filling the marked cells

For each restricted cell, sum its generator and the primitives on
its inner faces. The transfer identity and the two-cut cancellation
show that this is a relative cycle. There is room to fill it in the
marked team alone, since a different marked coordinate is fixed at
every slot. Choose these primitives by increasing inner degree.
-/

@[expose] public section

namespace TruthMines.Results.SetAgreement.Space.Marked

open TruthMines.Core.Distributed.ExecutionCells TruthMines.Core.Distributed.ExecutionCells.Space

open Finset

variable {P A V S D : Type} [Fintype P] [DecidableEq P] [DecidableEq A] [DecidableEq S]
  {W : Scene P A V S} {M : Protocol P A V S D} {x y : Marked P A V S}
  {a : Disk.Place P S} {H G : Family P A V S} {b : ℕ}

def Occurs (W : Scene P A V S) (M : Protocol P A V S D) (x : Marked P A V S) :=
  ∃ y, Progress W M W.team y ∧ y.core = x

theorem Occurs.face (h : Occurs W M x) (g : W.Good M) (ha : a ∈ x.disk.cuts x.crew) :
    Occurs W M (x.cut a).core := by
  obtain ⟨y,hy,rfl⟩ := h
  rw [core_crew,core_cuts] at ha
  exact ⟨_,hy.cut g (Disk.cuts_mono hy.subset _ ha),(core_cut (Disk.mem_cuts.mp ha).1).symm⟩

theorem Occurs.inner (h : Occurs W M x) (g : W.Good M) :
    (localScene W M x).Good M ∧ Context W (localScene W M x) M x := by
  obtain ⟨y,hy,rfl⟩ := h
  exact ⟨hy.context.good g,hy.context.inner⟩

theorem Occurs.vanish (h : Occurs W M x) (g : W.Good M) (hp : W.probe.Nonempty)
    (f : W.Fewer M) : (localScene W M x).Vanish M x.degree := by
  have gd := (h.inner g).1
  obtain ⟨y,hy,rfl⟩ := h
  exact f _ gd rfl rfl (hy.smaller g.subset hp) _ (by rw [core_degree]; exact hy.bound)

omit [DecidableEq A] in
theorem Occurs.bound (h : Occurs W M x) : x.degree ≤ W.team.card := by
  obtain ⟨y,hy,rfl⟩ := h
  rw [core_degree]
  have := hy.bound
  have := card_le_card hy.subset
  omega

def Previous (W : Scene P A V S) (M : Protocol P A V S D)
    (x : Marked P A V S) (H : Family P A V S) :=
  ∀ a ∈ x.disk.cuts x.crew, Law W M H (x.cut a).core

theorem Previous.level (p : Previous W M x H) (h : Occurs W M x) (g : W.Good M) :
    On ((localScene W M x).Level M x.degree) (rim H x) := by
  obtain ⟨gd,c⟩ := h.inner g
  apply On.add (.atom ⟨c.fit,le_rfl⟩)
  unfold bd
  rw [sum_bind]
  refine On.sum fun a ha => ?_
  have hu := (p a ha).pad_level (c.cut gd ha) gd
  have he : (x.cut a).disk.dim (localScene W M x).team + 1 = x.degree := Disk.dim_cut ha
  rwa [he] at hu

theorem Previous.terminal (p : Previous W M x H) (h : Occurs W M x) (g : W.Good M)
    (ht : (localScene W M x).Dead M x.disk) :
    On ((localScene W M x).Dead M) (rim H x) := by
  obtain ⟨gd,c⟩ := h.inner g
  apply On.add (.atom ht)
  unfold bd
  rw [sum_bind]
  exact On.sum fun a ha => (p a ha).pad_terminal (c.cut gd ha) (ht.cut ha)

theorem Previous.cycle (p : Previous W M x H) (h : Occurs W M x) (g : W.Good M) :
    On ((localScene W M x).Dead M) (bind (rim H x) (Disk.bd x.crew)) := by
  obtain ⟨gd,c⟩ := h.inner g
  let L := localScene W M x
  have hb : On (fun y => Law W M H y.core ∧ Context W L M y) (bd x.crew x) :=
    bd_on fun _ ha => ⟨p _ ha,c.cut gd ha⟩
  have he := hb.subst (R := L.Dead M)
    (F := fun y => (forget y + bind (bd x.crew y) (pad H)) +
      bind (pad H y) (Disk.bd x.crew)) fun _ e => e.1.transfer e.2 gd
  rw [hb.distrib (fun y => forget y + _),hb.distrib forget,
    ← bind_bind, ← bind_bind,bd_forget,show bind (bd x.crew x) (bd x.crew) = 0 from bd_bd c.fit,
    zero_bind,add_zero] at he
  rw [rim,add_bind,pt_bind]
  exact he

theorem rim_cong (e : ∀ y, y.degree < x.degree → H y = G y) : rim H x = rim G x := by
  unfold rim bd
  rw [sum_bind,sum_bind]
  refine congrArg (_ + ·) (sum_congr rfl fun a ha => ?_)
  rw [pt_bind,pt_bind,pad,pad,e _ (by rw [core_degree]; exact lower_degree ha)]

def Answer (W : Scene P A V S) (M : Protocol P A V S D) (H : Family P A V S)
    (x : Marked P A V S) (w : Ch (Disk P A V S)) : Prop :=
  On ((localScene W M x).Level M (x.degree+1)) w ∧
  On ((localScene W M x).Dead M) (rim H x + bind w (Disk.bd x.crew)) ∧
  ((localScene W M x).Dead M x.disk → w = 0)

theorem choose_answer (p : Previous W M x H) (h : Occurs W M x) (g : W.Good M)
    (hp : W.probe.Nonempty) (f : W.Fewer M) : ∃ w, Answer W M H x w := by
  by_cases hd : (localScene W M x).Dead M x.disk
  · exact ⟨0,.zero,by rw [zero_bind,add_zero]; exact p.terminal h g hd,fun _ => rfl⟩
  obtain ⟨w,hw,hw'⟩ := h.vanish g hp f _ (p.level h g) (p.cycle h g)
  exact ⟨w,hw,hw',fun e => (hd e).elim⟩

theorem answers (g : W.Good M) (hp : W.probe.Nonempty) (f : W.Fewer M) (n : ℕ) :
    ∃ H, ∀ x, Occurs W M x → x.degree < n → Law W M H x := by
  classical
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨G,hG⟩ := ih
    have hc (x) : ∃ w, Occurs W M x → x.degree = n → Answer W M G x w := by
      by_cases h : Occurs W M x ∧ x.degree = n
      · have p : Previous W M x G := by
          intro a ha
          apply hG _ (h.1.face g ha)
          rw [core_degree,← h.2]
          exact lower_degree ha
        obtain ⟨w,hw⟩ := choose_answer p h.1 g hp f
        exact ⟨w,fun _ _ => hw⟩
      exact ⟨0,fun he hn => (h ⟨he,hn⟩).elim⟩
    choose w hw using hc
    let H : Family P A V S := fun x => if x.degree = n then w x else G x
    refine ⟨H,fun x hx hd => ?_⟩
    have he : rim H x = rim G x :=
      rim_cong fun y hy => ite_eq_right (by omega)
    have h : Answer W M G x (H x) := by
      by_cases eq : x.degree = n
      · simpa only [H,ite_eq_left eq] using hw x hx eq
      have hh := hG x hx (by omega)
      rw [show H x = G x from ite_eq_right eq]
      exact ⟨hh.level,hh.relative,hh.terminal⟩
    exact ⟨h.1,by rw [he]; exact h.2.1,h.2.2⟩

theorem complete (g : W.Good M) (hp : W.probe.Nonempty) (f : W.Fewer M) :
    Fill W M W.team b := by
  obtain ⟨H,hH⟩ := answers g hp f (W.team.card + 1)
  have he (x) (h : Progress W M W.team x) : Law W M H x.core :=
    let ho : Occurs W M x.core := ⟨x,h,rfl⟩
    hH _ ho (Nat.lt_succ_of_le ho.bound)
  intro z hz hd
  refine ⟨bind z (pad H),?_,?_⟩
  · apply hz.subst
    intro x h
    exact ((he x h.1).pad_level h.1.context g).mono fun _ hy =>
      ⟨hy.1,le_trans hy.2 (Nat.succ_le_succ h.2)⟩
  have ht := hd.both (hz.subst (R := At W M W.team b) (F := bd W.team)
    fun _ h => bd_on fun _ ha => h.down g ha)
  have hterm : On (W.Dead M) (bind (bind z (bd W.team)) (pad H)) :=
    ht.subst fun _ h => (he _ h.2.1).pad_terminal h.2.1.context h.1
  have hrel := hz.subst (R := W.Dead M)
    (F := fun x => (forget x + bind (bd W.team x) (pad H)) +
      bind (pad H x) (Disk.bd W.team)) fun _ h => (he _ h.1).transfer h.1.context g
  rw [hz.distrib (fun x => forget x + _),hz.distrib forget,← bind_bind,← bind_bind,
    add_comm (bind z forget),add_assoc] at hrel
  exact hterm.elim hrel

theorem erasure (M : Protocol P A V S D) : Scene.Erasure M :=
  fun _ g _ hp f _ => Fill.cleared g (complete g hp f)

end TruthMines.Results.SetAgreement.Space.Marked
