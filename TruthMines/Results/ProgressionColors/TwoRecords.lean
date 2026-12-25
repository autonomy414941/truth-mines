module

public import TruthMines.Results.ProgressionColors.BlockGeometry

/-! # Two unequal records for one scale of a block -/

@[expose] public noncomputable section

namespace TruthMines.Results.ProgressionColors

open Finset
open scoped Classical

variable {p t a b d : ℕ}

abbrev Marks (p t a : ℕ) := Fin a → Fin p × Fine p t
abbrev Outer (p t b : ℕ) := Fin t → Marks p t b
abbrev Inner (p t a d : ℕ) := SpreadTag p t × Fin t × Marks p t d × Marks p t a

def mark (v : Vec p t) (f : Fin a → Fin p) : Marks p t a := fun i => (f i,fine v (f i))

lemma mark_eq {x y : Vec p t} {f g : Fin a → Fin p} (h : mark x f = mark y g)
    (l : Fin a) : fine x (f l) = fine y (f l) := by
  have he : f l = g l := congrArg Prod.fst (congrFun h l)
  have he' : fine x (f l) = fine y (g l) := congrArg Prod.snd (congrFun h l)
  rwa [←he] at he'

theorem one_scale (hp : 0 < p) (ht : 2 ≤ t) (hd : p ≤ t*d)
    (hs : Selector.Scores p a b ((16:ℝ)*t^4)⁻¹) :
    ∃ (I : Vec p t → Inner p t a d) (O : Vec p t → Outer p t b),
    ∀ x y z w g : Vec p t, (p:ℝ)*t ≤ mass g → mass g ≤ 4*((p:ℝ)*t) →
      (∀ j, y j = x j + g j) → (∀ j, z j = y j + g j) → (∀ j, w j = z j + g j) →
      (∀ i, sq y i = sq z i) → I y = I z → O x = O w → False := by
  have ht0 : 0 < t := by omega
  have : Nonempty (Fin p) := ⟨⟨0,hp⟩⟩
  have : Nonempty (Fin t) := ⟨⟨0,ht0⟩⟩
  obtain ⟨c,hc⟩ := spread (ι:=Fin p × Fin t) (p:=p) ht0 (by simp)
  obtain ⟨L,R,hLR⟩ := hs
  choose s hs using fun v : Vec p t => choose_shift ht0 (arg v)
  have hlist (v : Vec p t) :
      ∃ f : Fin d → Fin p, ∀ i, risk t (arg v i+shift (s v)) → ∃ l, f l = i := by
    have hh := hs v
    rw [Fintype.card_fin] at hh
    obtain ⟨f,h⟩ := list_of_bound _ (Nat.le_of_mul_le_mul_left (hh.trans hd) ht0)
    exact ⟨f,fun i hi => h i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
  choose f hf using hlist
  let I (v : Vec p t) : Inner p t a d :=
    (c v,s v,mark v (f v),mark v (L (scores (s v) v)))
  let O (v : Vec p t) : Outer p t b := fun u => mark v (R (scores u v))
  refine ⟨I,O,fun x y z w g hlo hhi hy hz hw hnorm hI hO => ?_⟩
  have hcy : c y = c z := congrArg Prod.fst hI
  have hsmall := hc y g hhi (by rwa [← show z = y+g from funext hz])
  have he := chord x y z g hy hz hnorm
  have hinner := fine_rise ht hp y z g (c:=1) le_rfl (by norm_num)
    (fun j => by simpa using hz j) hhi
  have houter := fine_rise ht hp x w g (c:=3) (by norm_num) le_rfl
    (fun j => by rw [hw,hz,hy]; ring) hhi
  have hr (i : Fin p) (hi : risk t (arg y i+shift (s y))) :
      (2*t+1)*rise g i ≤ ((16:ℝ)*t^4)⁻¹ := by
    obtain ⟨l,rfl⟩ := hf y i hi
    exact hinner _ (mark_eq (congrArg (fun v => v.2.2.1) hI) l)
  apply hLR (scores (s y) y) (scores (s y) x) (fun _ => wave_range _ _) (fun _ => wave_range _ _)
    (gain ht g (s y) x y he hsmall hlo hr)
  · exact fun i => small_score ht g (s y) x y he hsmall _
      (hinner _ (mark_eq (congrArg (fun v => v.2.2.2) hI) i))
  · exact fun i => small_score ht g (s y) x y he hsmall _
      (houter _ (mark_eq (congrFun hO (s y)) i))

end TruthMines.Results.ProgressionColors
