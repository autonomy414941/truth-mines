module

public import TruthMines.Results.SquarefulTriples.WindowSize

/-!
# Doubling the radius on an arbitrary subgroup of finite index

The even-even class at radius 2X is an exact copy of the full disk
at radius X. Two applications of parity alternation suffice.
-/

open Finset

@[expose] public noncomputable section

namespace SquarefulTriples.Grid.Quad

variable {L : AddSubgroup Dir} {q : Quad} {u v w : Dir} {t s X : ℝ}

def double (w : Dir) : Dir := (2*w.1,2*w.2)

lemma double_mem : double w ∈ q.window u v t (2*X) ↔ w ∈ q.window u v t X := by
  have he : q.val (mix u v (double w)) = 4*q.val (mix u v w) := by
    simp only [expansion,double]
    ring
  simp only [window,Set.mem_ofPred,he]
  push_cast
  constructor <;> intro hh <;> linarith

lemma checked_card :
    (q.checked u v t (2*X)).ncard = (q.window u v t X).ncard := by
  symm
  apply Set.ncard_congr (fun w _ => double w)
  · intro w hw
    exact ⟨⟨double_mem.mpr hw,by simp [evenFirst,double]⟩,by simp [evenSecond,double]⟩
  · intro w z _ _ he
    simp [double,Prod.ext_iff] at he
    exact Prod.ext he.1 he.2
  · rintro w ⟨⟨hw,h₁⟩,h₂⟩
    let a : Dir := (w.1/2,w.2/2)
    have he : double a = w := by
      unfold evenFirst at h₁
      unfold evenSecond at h₂
      ext <;> simp only [a,double] <;> omega
    exact ⟨a,double_mem.mp (by rwa [he]),he⟩

theorem doubling (h : Full L) (ht : 0 < t) (hs : 0 < s) (hX : 0 ≤ X) (hmin : q.Short t s) :
    |((q.disk L t (2*X)).ncard : ℝ) - 4*(q.disk L t X).ncard| ≤ 24*(X/s)+3 := by
  obtain ⟨u,v,f⟩ := q.reduction h
  have hh := rows ht (coords f ht hs (show 0 ≤ 2*X by positivity) hmin)
  have he := hh.1.alternate evenFirst (by intro w; simp only [evenFirst,horiz]; omega)
  have ho : |((q.striped u v t (2*X)).ncard : ℝ) - 2*(q.checked u v t (2*X)).ncard| ≤
      #(band (2*X/s)) :=
    hh.2.alternate evenSecond (by intro w; simp only [evenSecond,vert]; omega)
  change |((q.window u v t (2*X)).ncard : ℝ) - 2*(q.striped u v t (2*X)).ncard| ≤ _ at he
  rw [checked_card] at ho
  rw [disk_card f.toFrame,disk_card f.toFrame]
  rw [abs_le] at he ho ⊢
  have hc := band_card (show 0 ≤ 2*X/s by positivity)
  rw [mul_div_assoc] at hc
  rw [mul_div_assoc] at he ho
  constructor <;> linarith

end SquarefulTriples.Grid.Quad
