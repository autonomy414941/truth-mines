module

public import TruthMines.HardSquareMixing.Lattice

/-!
# Certified lists of successive neighbor deletions

Each type records holes relative to the center of the current region.
After a step the child type may forget any known holes. A list can stop
as soon as every direction has been deleted, including holes present at
the start. Extra holes in the actual region need no change of type.
-/

@[expose] public section

namespace TruthMines.HardSquareMixing

noncomputable section

open Real Set


variable {ι : Type}

def Missing (V : Region) (v : Site) (D : Region) := ∀ d ∈ D, v+d ∉ V

def Valid (D : ι → Region) : Region → List (Site × ι) → Prop
  | gone, [] => steps ⊆ gone
  | gone, (d,i)::l =>
    d ∈ steps ∧ (∀ e ∈ D i, d+e ∈ gone) ∧ Valid D (insert d gone) l

structure Geometry (ι : Type) where
  holes : ι → Region
  slots : ι → List (Site × ι)
  root : ι
  empty : holes root = ∅
  valid : ∀ i, Valid holes (insert 0 (holes i)) (slots i)

def rest (v : Site) : Region → List (Site × ι) → Region
  | V, [] => V
  | V, (d,_)::l => rest v (V.erase (v+d)) l

def total (a : Site → ℝ) (v : Site) (V : Region) (l : List (Site × ι)) :=
  log (partition a V / partition a (rest v V l))

variable {a : Site → ℝ} {D : ι → Region} {V W gone : Region} {v d : Site}
  {l : List (Site × ι)} {i : ι}

lemma Missing.step (h : Missing V v gone) (d : Site) :
    Missing (V.erase (v+d)) v (insert d gone) := by
  intro e he hm
  obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hm
  rcases Finset.mem_insert.mp he with rfl|hh
  · exact hne rfl
  exact h e hh hin

lemma Missing.center (h : Missing V v gone) :
    Missing (V.erase v) v (insert 0 gone) := by
  simpa only [add_zero] using h.step 0

lemma Missing.child (h : Missing V v gone) (e : ∀ z ∈ D i, d+z ∈ gone) :
    Missing V (v+d) (D i) := by
  intro z hz
  rw [add_assoc]
  exact h _ (e _ hz)

lemma Valid.rest_eq (h : Valid D gone l) (e : Missing V v gone) :
    rest v V l = V \ near v := by
  induction l generalizing gone V with
  | nil =>
    change steps ⊆ gone at h
    change V = _
    ext w
    rw [Finset.mem_sdiff]
    refine ⟨fun hw => ⟨hw, ?_⟩, And.left⟩
    intro hn
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hn
    exact e _ (h hd) hw
  | cons p l ih =>
    obtain ⟨d,i⟩ := p
    obtain ⟨hd,_,h'⟩ := h
    have hg : v+d ∈ near v := Finset.mem_image.mpr ⟨d,hd,rfl⟩
    rw [rest, ih h' (e.step d)]
    ext w
    rw [Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_erase]
    exact ⟨fun ⟨⟨_,h₁⟩,h₂⟩ => ⟨h₁,h₂⟩,
      fun ⟨h₁,h₂⟩ => ⟨⟨fun he => h₂ (he.symm ▸ hg),h₁⟩,h₂⟩⟩

lemma total_nil (ha : 0 ≤ a) (v : Site) (V : Region) :
    total a v V ([] : List (Site × ι)) = 0 := by
  rw [total, rest, div_self (partition_pos ha V).ne', log_one]

lemma total_cons (ha : 0 ≤ a) (v : Site) (V : Region) (d : Site) (i : ι)
    (l : List (Site × ι)) :
    total a v V ((d,i)::l) =
      message a V (v+d) + total a v (V.erase (v+d)) l := by
  unfold total message
  rw [rest]
  simp only [log_div (partition_pos ha _).ne' (partition_pos ha _).ne']
  ring

lemma message_step (g : Geometry ι) (ha : 0 ≤ a) (e : Missing V v (g.holes i)) :
    message a V v =
      cost (if v ∈ V then a v else 0) (total a v (V.erase v) (g.slots i)) := by
  by_cases hv : v ∈ V
  · rw [ite_eq_left hv, cost, ratio, total, (g.valid i).rest_eq e.center,
      exp_neg, exp_log (div_pos (partition_pos ha _) (partition_pos ha _)), inv_div,
      message, partition_delete hv]
    have h := partition_pos ha (V.erase v)
    congr 1
    field_simp
  simp [hv, cost, ratio, message, (partition_pos ha V).ne']

/-- Agreement on every site at Manhattan distance strictly below n. -/
def Agree (a b : Site → ℝ) (v : Site) (n : ℕ) (V W : Region) :=
  ∀ z : Site, (z.1-v.1).natAbs + (z.2-v.2).natAbs < n → a z = b z ∧ (z ∈ V ↔ z ∈ W)

variable {b : Site → ℝ} {n : ℕ}

lemma Agree.erase (h : Agree a b v n V W) (w : Site) :
    Agree a b v n (V.erase w) (W.erase w) := fun z hz => by
  rw [Finset.mem_erase, Finset.mem_erase, (h z hz).2]
  exact ⟨(h z hz).1, Iff.rfl⟩

lemma Agree.shift (h : Agree a b v (n+1) V W) (hd : d ∈ steps) :
    Agree a b (v+d) n V W := by
  intro z hz
  apply h
  simp [steps] at hd
  rcases hd with rfl|rfl|rfl|rfl <;> simp only [Prod.fst_add, Prod.snd_add] at hz <;> omega

end

end TruthMines.HardSquareMixing
