module

public import TruthMines.Results.StrictStability.Controller

/-! Any infinite path for the comparison controller produces a genuine
tape satisfying all the prescribed rules. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

theorem flag_near (k a t : ℕ) :
    Near k (t:Z) (-(a:Z)) ↔ 2^k ∣ a+t := by
  rw [←Near.of_nat_zero, Nat.cast_add]
  simp [Near,add_comm]

variable {L : Type} {A : Clock} {e : ℕ → Edge L} {M a : ℕ}

theorem traffic_slow (ha : Reads A (fun n => n) (fun t => (e t).x.sign)) :
    Slow A (traffic e false true) := by
  intro t ht i f hf
  have he : (e t).x.sign = (A.bit i ^^ f) := ha t ht hf
  obtain _|t := t
  · omega
  · rw [Nat.succ_sub_one]
    unfold traffic
    rw [coord_succ]
    simp only [speed,↓reduceIte,he]
    cases (A.bit i ^^ f) <;> norm_num [slowStep]

def stateSign (e : ℕ → Edge L) (t : ℕ) := sgn (e (t+1)).prev

variable [DecidableEq L] {R : Rules L}

theorem traffic_rate (p : Path (controller R) M a e)
    {f : ℕ → Lab L} (htape : Tape A (fun n => n) (fun t => (e t).x) f)
    (hc : ∀ i, (f i).1=color i) : Rate A (traffic e true false) (stateSign e) where
  unit t := sgn_sq _
  update t ht i b h := by
    have hg : (e (t+1)).prev = (e t).post := p.glue t ht
    have hu : (e t).post = toggle (e t).prev (e t).x.label (e t).x.sign := (p.edge t ht).state
    have hl : (e t).x.label = f i := htape.atLevel ht h.odd
    have hs : (e t).x.sign = (A.bit i ^^ b) := htape.raw t ht h
    unfold stateSign
    rw [hg,hu,Nat.sub_add_cancel ht,toggle_val _ _ _ i (hl ▸ hc i),hs]
  walk t := by
    unfold disp traffic stateSign
    rw [coord_succ]
    simp only [speed, Bool.false_eq_true,↓reduceIte]
    cases (e (t+1)).prev <;> norm_num [rateStep] <;> ring

theorem controller_sound (hm : 0 < M) (h : (controller R).Runs M) :
    ∃ f, R.Run M f := by
  obtain ⟨a,e,p⟩ := h
  have hp (t : ℕ) (ht : 0 < t) : Permit R (e t) (2^M ∣ a+t) (¬ 2 ∣ a+t) :=
    p.edge t ht
  have hf := (feed_iff R e).mp p.clocks
  let u := fun n : ℕ => (n:Z)
  let v := traffic e false true
  let w := traffic e true false
  have hu : traffic e false false = u := coord_one
  have hx : Feed u v (fun t => (e t).x) := by rw [←hu]; exact hf false false
  have hy : Feed v u (fun t => (e t).y) := by rw [←hu]; exact hf false true
  have hz : Feed w v (fun t => (e t).z) := hf true false
  have hh : Feed v w (fun t => (e t).p) := hf true true
  obtain ⟨A,hA⟩ := hx.raw
  obtain ⟨B,hB⟩ := hy.raw
  obtain ⟨C,hC⟩ := hz.raw
  have hB' : Reads B v (fun t => (e t).p.sign) := by
    intro t ht
    dsimp only
    rw [(hp t ht).shared.1]
    exact hB t ht
  have hs : Slow A v := traffic_slow hA
  have g : Grid u v := (Blocks.linear A).grid hs
  obtain ⟨f,tx,ty,hadj⟩ := pair_sound g hx hy (fun t ht => (hp t ht).left) hA hB
  have hpin (t : ℕ) (ht : 0 < t) :
      Pin R (e t).x.label (Near M t (-a)) (¬Near 1 t (-a)) := by
    simpa [flag_near] using (hp t ht).pin
  obtain ⟨hstart,hmark,hcolor⟩ := pin_sound M hm f (-a) tx hadj hpin
  have hw : Rate A w (stateSign e) := traffic_rate p tx hcolor
  have g' := hw.blocks.grid hs
  obtain ⟨f',tz,tp,_⟩ := pair_sound g' hz hh (fun t ht => (hp t ht).right) hC hB'
  have he := Tape.unique g ty tp (fun t ht => (hp t ht).shared.2.symm)
  subst f'
  exact ⟨fun i => (f i).2,hstart,hmark,fun i => (hadj i).2.2,
    halve hw tx tz hcolor (fun t ht => (hp t ht).half)⟩

end TruthMines.Results.StrictStability
