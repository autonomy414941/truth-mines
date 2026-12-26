module

public import TruthMines.Results.StrictStability.Playback

/-! Compactness will only see the last letter of each packet. This
module projects the finite walks to those observations. -/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

theorem segment_take {S : Type} (w : List S) (a : S) (n : ℕ) (hn : n ≤ w.length) :
    segment (fun i => w.getD (i-1) a) n = w.take n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [segment,ih (by omega),List.take_succ_eq_append_getElem hn]
    simp [List.getD,show n < w.length from hn]

variable {E I : Type} (D : Device E I)

structure Trial (M n : ℕ) (r : Fin (2^M)) (e : ℕ → E) (x : I → Z)
    (b : I → ℕ → Bool) : Prop where
  edge (t : ℕ) (ht : 0 < t) (hn : t ≤ n) :
    D.allow (e t) (2^M ∣ r.val+t) (¬2 ∣ r.val+t)
  glue (t : ℕ) (ht : 0 < t) (hn : t+1 ≤ n) : D.src (e (t+1)) = D.dst (e t)
  obs (i : I) (t : ℕ) (ht : 0 < t) (hn : t ≤ n) :
    Sees n (b i) (x i + coord (fun j => D.speed (e j) i) t) (D.out (e t) i)

variable {D} {M n : ℕ} {r : Fin (2^M)} {d : Bool}

theorem sees_packet (p : ℕ → Packet D) (i : I) (x : Z) (b : ℕ → Bool)
    (k t : ℕ) (h : Spells k b x (tape D (segment p (t+1)) i)) :
    Sees k b (x + coord (fun j => D.speed (p j).1 i) (t+1)) (D.out (p (t+1)).1 i) := by
  rw [segment,tape_append,tape_cons,tape_nil,List.append_nil,portion,
    spells_append,spells_append,segment_time] at h
  have hh := h.2.2.1
  have hl : ((p (t+1)).2 i).val.length + 1 = D.speed (p (t+1)).1 i := by
    rw [((p (t+1)).2 i).property]
    have := D.positive (p (t+1)).1 i
    omega
  rw [coord_succ,←hl,Nat.cast_succ]
  convert hh using 1
  unfold coord
  abel

theorem trial_of_walk (p : ℕ → Packet D)
    (h : ∀ t, t ≤ n → Walk D M r.val d (segment p t))
    (x : I → Z) (b : I → ℕ → Bool)
    (hp : ∀ i t, t ≤ n → Spells n (b i) (x i) (tape D (segment p t) i)) :
    Trial D M n r (fun j => (p j).1) x b := by
  have hh (t : ℕ) (ht : t+1 ≤ n) :
      admissibleEdge D M (r.val+t) (finish D d (segment p t)) (p (t+1)).1 := by
    have hg := h (t+1) ht
    rw [segment,walk_append,segment_length,Walk] at hg
    exact hg.2.1
  constructor
  · intro t ht hn
    obtain _|t := t
    · omega
    simpa [Nat.add_assoc] using (hh t hn).2
  · intro t ht hn
    obtain _|t := t
    · omega
    simpa [finish_segment] using (hh (t+1) hn).1
  · intro i t ht hn
    obtain _|t := t
    · omega
    exact sees_packet p i (x i) (b i) n t (hp i _ hn)

theorem trials (hm : 0 < M) (h : Approximates D M) (n : ℕ) :
    ∃ r e x b, Trial D M n r e x b := by
  obtain ⟨r,d,w,hn,hw,hl⟩ := h n (n+1)
  have he : 0 < w.length := by omega
  let p := fun i : ℕ => w.getD (i-1) w[0]
  have hs (t) (ht : t ≤ n) : ∃ v, w = segment p t ++ v := by
    refine ⟨w.drop t,?_⟩
    rw [show segment p t = w.take t from segment_take w _ t (by omega),List.take_append_drop]
  choose x b hb using hl
  refine ⟨tick M r,fun j => (p j).1,x,b,trial_of_walk p (d := d) ?_ x b ?_⟩
  · intro t ht
    obtain ⟨v,hv⟩ := hs t ht
    rw [hv,walk_append] at hw
    exact (walk_mod D hm (Nat.mod_modEq r (2^M)) _ _).mpr hw.1
  · intro i t ht
    obtain ⟨v,hv⟩ := hs t ht
    have hh := hb i
    rw [hv,tape_append,spells_append] at hh
    exact hh.1

end TruthMines.Results.StrictStability
