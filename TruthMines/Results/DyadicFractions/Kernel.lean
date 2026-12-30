module

public import TruthMines.Results.DyadicFractions.Dynamics

/-!
# Solution spaces read from the minors

At a good specialization, a primitive array determines the common
kernel of its equations. Invariance of the array under a right action
therefore gives invariance of the kernel.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable {r : ℕ} {t : K} {A : J → Prop} {H : SystemOf (Coord J) r K[X]} {P : ArrayOf J r K}

variable {z : ℕ → K} {Y : ℕ → Tensor J K} {a : ℕ → J → Prop} {B : ℕ}

variable {G L : SystemOf (Coord J) r K} {x s u : K}

def solutions (G : SystemOf (Coord J) r K) : Submodule K (Tensor J K) where
  carrier := {W | Null G (entries W)}
  zero_mem' i := by simp [entries]
  add_mem' {W U} hw hu i := by
    have hh := congrArg₂ (· + ·) (hw i) (hu i)
    simpa only [entries,Matrix.add_apply,add_mul,sum_add_distrib,add_zero] using hh
  smul_mem' a W hw i := by
    simp only [entries,Matrix.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (hw i)

def Represents (G : SystemOf (Coord J) r K) (P : ArrayOf J r K) (x s : K) :=
  ∀ o b, minor G (select o b) = s * atPoint P x o b

omit [Fintype J] in
theorem Represents.all (h : Represents G P x s) (c : Fin r → Coord J) :
    minor G c = s * (listOf P c).eval x := h (fun i => (c i).1) (fun p => (c p.1).2 p.2)

theorem Represents.transfer (h : Represents G P x s) (hs : s ≠ 0)
    (hl : Represents L P x u) (hu : u ≠ 0) (hp : normal P)
    {w : Coord J → K} (hw : Null G w) : Null L w := by
  obtain ⟨c,hc⟩ := SpansUnit.some hp x
  have hn : minor L c ≠ 0 := by rw [hl.all]; exact mul_ne_zero hu hc
  apply null_of_minors hn
  intro i
  have he := hw.minors c i
  simp only [h.all,mul_left_comm (w _) s,← mul_sum] at he
  simp only [hl.all,mul_left_comm (w _) u,← mul_sum,(mul_eq_zero.mp he).resolve_left hs,mul_zero]

theorem Represents.mix_right (h : Represents G P x s) {M : Mat K}
    (hm : ∀ o, act (duplicate r A) M *ᵥ atPoint P x o = atPoint P x o) :
    Represents (mix (act A M) G) P x s := by
  intro o b
  rw [minor_act]
  have he : (fun c => minor G (select o c)) = s • atPoint P x o := funext (h o)
  rw [he,mulVec_smul,hm,Pi.smul_apply,smul_eq_mul]

theorem Represents.preserves (h : Represents G P x s) (hs : s ≠ 0) (hp : normal P)
    {M : Mat K} (hm : ∀ o, act (duplicate r A) M *ᵥ atPoint P x o = atPoint P x o) :
    act A M ∈ SparseFractions.keeps (solutions G) := by
  intro W hw
  change Null G (entries (W * act A M))
  rw [← mix_null]
  exact h.transfer hs (h.mix_right hm) hs hp hw

omit [Fintype J] in
theorem represents_at {d : K[X]} (hd : ∀ c, minor H c = d * listOf P c) (x : K) :
    Represents (atX H x) P x (d.eval x) := by
  intro o b
  rw [atX_minor,hd,Polynomial.eval_mul]
  rfl

end TruthMines.DyadicFractions
