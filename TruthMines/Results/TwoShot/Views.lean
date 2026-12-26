module

public import TruthMines.Results.TwoShot.Charts

/-!
# Reading a stable prefix and reconstructing a complete order
-/

@[expose] public section

namespace TruthMines.Results.TwoShot

open Function

open scoped Classical

variable {P : Type} {T : Object}

namespace Wire
variable {L : Log P T} {a b : P → ℕ} {U : Set P}

def visible (B : Board P T) : Set P := {p | (B (p,.reply)).2 ≠ .blank}

def replies (x : Contest P T) (B : Board P T) : Replies P T := fun p =>
  match (B (p,.reply)).2 with
  | .answer r => r
  | _ => x.initial p

def ready (B : Board P T) : Prop := ∀ p, (B (p,.ready)).2 ≠ .blank

def orders (B : Board P T) (q w : P) : List P :=
  match (B (q,.ready)).2 with
  | .orders l => l w
  | _ => []

noncomputable def recover (B : Board P T) (w : P) : List P :=
  if h : ∃ q, Full (orders B q w) then orders B h.choose w else []

variable {x : Contest P T} {r : Replies P T} {B : P → Board P T}
    {w : P → P} {l H : P → List P}

structure Views (x : Contest P T) (r : Replies P T) (B : P → Board P T)
    (w : P → P) (l H : P → List P) : Prop where
  full : ∀ i, Full (H i)
  pre : ∀ p, l p <+: H (w p)
  owns : ∀ p, p ∈ l p
  avail : ∀ p q, q ∈ l p → q ∈ visible (B p)
  actual : ∀ p q, q ∈ visible (B p) → replies x (B p) q = r q
  all : ∀ p, ready (B p) → ∀ q, q ∈ visible (B p)
  order : ∀ p, ready (B p) → recover (B p) (w p) = H (w p)
  same : ∀ p, ¬ready (B p) → ∀ q, w q = w p

theorem Views.replies_eq (h : Views x r B w l H) (p : P) (hp : ready (B p)) :
    replies x (B p) = r := funext fun q => h.actual p q (h.all p hp q)

theorem Views.partial_eq (h : Views x r B w l H) (f : Rule P T) (p : P) :
    f.pick (l p) (replies x (B p)) p = f.pick (H (w p)) r p :=
  f.stable (h.pre p) (h.full _).1 (fun i hi => h.actual p _ (h.avail p i hi)) p (h.owns p)

theorem recover_eq [Fintype P] {d : P → P → List P} {e : P} {m : List P}
    {C : Board P T} (h : Chain a b e (fun p => d p e) m)
    (hv : ∀ q, (C (q,.ready)).2 = .orders (d q)) : recover C e = m := by
  have he (q : P) : orders C q e = d q e := by simp [orders,hv]
  obtain ⟨i,hi⟩ := h.whole
  have hf : ∃ q, Full (orders C q e) := ⟨i,by rw [he,hi]; exact h.full⟩
  rw [recover,dite_eq_left hf]
  have hp : orders C hf.choose e <+: m := by rw [he]; exact h.pre _
  exact hp.eq_of_length_le (h.full.1.length_le_of_subset fun {p} _ => hf.choose_spec.2 p)

theorem views [Fintype P] {d : P → P → List P} {s t m n u : P → ℕ}
    (post : Posted L Set.univ .reply (fun p => .answer (r p)) t)
    (readyPost : Posted L Set.univ .ready (fun p => .orders (d p)) u)
    (timing : ∀ p, t p < a p ∧ b p ≤ u p ∧ u p < m p ∧ m p ≤ n p ∧ n p ≤ s p ∧ s p ≤ L.len)
    (ha : ∀ p, a p ≤ b p) (chain : ∀ i, Chain a b i (fun p => d p i) (H i))
    {actors : List P} (all : Full actors) (src : From m n id w) (align : Aligned m n actors w)
    (snap : ∀ p, B p = (L.mem (s p)).regs) :
    Views x r B w (fun p => d p (w p)) H := by
  have ht (p : P) : s p ≤ L.len := (timing p).2.2.2.2.2
  have vis (p q : P) : q ∈ visible (B p) ↔ t q < s p := by
    simp [visible,snap,post _ _ (ht p)]
  have done (p : P) : ready (B p) ↔ ∀ q, u q < s p := by
    simp [ready,snap,readyPost _ _ (ht p)]
  refine ⟨fun i => (chain i).full,fun p => (chain _).pre p,fun p => (chain _).self p,
    ?_,?_,?_,?_,?_⟩
  · intro p q hq
    apply (vis p q).mpr
    have tq := timing q
    have tp := timing p
    have aq := ha q
    obtain ⟨i,hi,he⟩ := src p
    change w p = i at he
    by_cases h : q = w p
    · rw [← he,← h] at hi
      omega
    · have hq' := (chain (w p)).earlier p q hq h
      omega
  · intro p q hq
    have := (vis p q).mp hq
    simp [replies,snap,post _ _ (ht p),this]
  · intro p hp q
    have tq := timing q
    have aq := ha q
    have := (done p).mp hp q
    exact (vis p q).mpr (by omega)
  · intro p hp
    apply recover_eq (chain (w p))
    intro q
    rw [snap,readyPost _ _ (ht p),ite_eq_left ⟨trivial,(done p).mp hp q⟩]
  · intro p hp q
    rw [done] at hp
    obtain ⟨i,hi⟩ := not_forall.mp hp
    have tp := timing p
    have ti := timing i
    obtain ⟨z,hz⟩ := align i (all.2 _) p (by omega)
    exact (hz q).trans (hz p).symm

end Wire

end TruthMines.Results.TwoShot
