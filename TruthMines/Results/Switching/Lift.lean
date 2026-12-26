module

public import TruthMines.Results.Switching.Words

/-! The lifted orthogonality graph. Its vertices remember the position
and the entire word. For an edge between different letters, the larger
one is the highest letter whose set of positions changed. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.Switching

variable {n : ℕ}

abbrev Guess (n : ℕ) := Finset (Fin n) → Finset (Fin n) → Word n → Word n
abbrev Site (n : ℕ) := Fin n × Word n

def label (x : Site n) : Letter := x.2 x.1
def vec (x : Site n) : Space := (first (label x)).val

theorem self_vec (x : Site n) : vec x ⬝ᵥ vec x = 1 := (first _).property

def prediction (f : Guess n) (x y : Site n) :=
  f (places x.2 (label x)) (places y.2 (label x)) x.2 x.1

def picked (f : Guess n) (x y : Site n) : Prop :=
  x.1 = y.1 ∧ label y < label x ∧ prediction f x y = label y ∧
    ∀ a, label x < a → places x.2 a = places y.2 a

def lift (f : Guess n) : SimpleGraph (Site n) where
  Adj x y := vec x ⬝ᵥ vec y = 0 ∧ (picked f x y ∨ picked f y x)
  symm.symm x y h := ⟨by rw [dotProduct_comm]; exact h.1, h.2.symm⟩
  loopless.irrefl x h := zero_ne_one (h.1.symm.trans (self_vec x))

theorem below {f : Guess n} {x y : Site n} (e : (lift f).Adj x y)
    (z : Site n) (hx : label x < label z) (hy : label y < label z) :
    prediction f z x = prediction f z y := by
  have a : places x.2 (label z) = places y.2 (label z) := by
    rcases e.2 with h|h
    · exact h.2.2.2 _ hx
    · exact (h.2.2.2 _ hy).symm
  unfold prediction
  rw [a]

theorem hit {f : Guess n} {x y : Site n} (e : (lift f).Adj x y)
    (h : label y ≤ label x) :
    label y < label x ∧ prediction f x y = label y := by
  rcases e.2 with a|a
  · exact ⟨a.2.1,a.2.2.1⟩
  · exact False.elim (h.not_gt a.2.1)

private theorem largest {x y : Word n} (ne : x ≠ y) :
    ∃ a : Letter, places x a ≠ places y a ∧ ∀ b, a < b → places x b = places y b := by
  let s := univ.filter (fun a => places x a ≠ places y a)
  have he : s.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    refine ⟨x i,mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩⟩
    exact hi ((in_places y i _).mp (h ▸ (in_places x i _).mpr rfl)).symm
  obtain ⟨a,ha,ma⟩ := exists_max_image s id he
  exact ⟨a,(mem_filter.mp ha).2,fun b hb => by
    by_contra e
    exact hb.not_ge (ma b (mem_filter.mpr ⟨mem_univ _,e⟩))⟩

private theorem correct {f : Guess n} {x y : Word n} {a : Letter}
    (hi : ∀ b, a < b → places x b = places y b)
    {i : Fin n} (hp : i ∈ places x a \ places y a)
    (hg : f (places x a) (places y a) x i = y i) :
    picked f (i,x) (i,y) := by
  simp only [mem_sdiff,in_places] at hp
  have h : y i < a := lt_of_le_of_ne (by
    by_contra! h
    have e := hi (y i) h
    have eq := (in_places x i _).mp (e.symm ▸ (in_places y i _).mpr rfl)
    exact hp.2 (eq.symm.trans hp.1)) hp.2
  simp only [picked,label,prediction,hp.1]
  exact ⟨trivial,h,hg,hi⟩

theorem code_exists :
    ∃ n : ℕ, 0 < n ∧ ∃ (f : Guess n) (C : Finset (Word n)), 36^n < #C ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ∃ i : Fin n, (lift f).Adj (i,x) (i,y) ∨
        partner.Adj (second (x i)) (second (y i)) := by
  obtain ⟨k,hk⟩ := forecast
  obtain ⟨n,hn,C,lt,hC⟩ := large_words k
  obtain ⟨f,hf⟩ := hk n
  refine ⟨n,hn,f,C,lt,fun x hx y hy ne => ?_⟩
  obtain ⟨a,ha,hmax⟩ := largest ne
  rcases hf _ _ ha (hC x hx y hy a ha) (hC y hy x hx a ha.symm) x y with
    ⟨i,hp,hg⟩|⟨i,hp,hg⟩
  · have h := correct hmax hp hg
    refine ⟨i,(split_letter _ _ (ne_of_gt h.2.1)).imp_left fun d => ⟨d,.inl h⟩⟩
  · have h := correct (fun b hb => (hmax b hb).symm) hp hg
    refine ⟨i,(split_letter _ _ (ne_of_lt h.2.1)).imp_left fun d => ⟨d,.inr h⟩⟩

end TruthMines.Results.Switching
