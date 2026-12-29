module
public import TruthMines.Results.MyersPerryRigidity.UniformFlow
import Mathlib.Tactic.Linarith

/-! Patch overlapping trajectories and extend both ends in a compact subset. -/

@[expose] public noncomputable section
open TruthMines.Core.Analysis.ODE
open scoped ContDiff
open Set Filter Topology
namespace TruthMines.Results.MyersPerryRigidity.Flow

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {V : X → X} {U K : Set X} {x : X} {a b t t₀ : ℝ}

variable {f g : ℝ → X} {c e : ℝ}

theorem solution.replace {S : Set ℝ} (hf : solution V U f S) (ho : IsOpen S)
    (he : EqOn g f S) : solution V U g S := by
  intro s hs
  obtain ⟨hd,hm⟩ := hf s hs
  rw [he hs]
  exact ⟨hd.congr_of_eventuallyEq (he.eventuallyEq_of_mem (ho.mem_nhds hs)),hm⟩

theorem solution.shift (hf : solution V U f (Ioo a b)) (t : ℝ) :
    solution V U (fun s => f (s-t)) (Ioo (a+t) (b+t)) := by
  intro s hs
  have ht : s-t ∈ Ioo a b := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hd := (hf _ ht).1.scomp s ((hasDerivAt_id' s).sub_const t)
  rw [one_smul] at hd
  exact ⟨hd,(hf _ ht).2⟩

theorem System.paste (d : System V U) (hf : solution V U f (Ioo a b))
    (hg : solution V U g (Ioo c e)) (h : t ∈ Ioo a b) (h' : t ∈ Ioo c e)
    (he : f t = g t) :
    ∃ q, solution V U q (Ioo a e) ∧ EqOn q f (Ioo a b) ∧ EqOn q g (Ioo c e) := by
  have h₁ := Ioo_subset_Ioo (le_max_left a c) (min_le_left b e)
  have h₂ := Ioo_subset_Ioo (le_max_right a c) (min_le_right b e)
  have ht : t ∈ Ioo (max a c) (min b e) :=
    ⟨max_lt h.1 h'.1,lt_min h.2 h'.2⟩
  have ha := d.unique ht (f := f) (g := g) (fun _ hs => hf _ (h₁ hs))
    (fun _ hs => hg _ (h₂ hs)) he
  classical
  let q := fun s => if s ∈ Ioo a b then f s else g s
  have hf' : EqOn q f (Ioo a b) := fun _ hs => ite_eq_left hs
  have hq : EqOn q g (Ioo c e) := by
    intro s hs
    by_cases hb : s ∈ Ioo a b
    · exact (hf' hb).trans (ha ⟨max_lt hb.1 hs.1,lt_min hb.2 hs.2⟩)
    · exact ite_eq_right hb
  refine ⟨q,fun s hs => ?_,hf',hq⟩
  by_cases hb : s < b
  · exact hf.replace isOpen_Ioo hf' s ⟨hs.1,hb⟩
  · exact hg.replace isOpen_Ioo hq s ⟨by linarith [h.2,h'.1],hs.2⟩

def spans (V : X → X) (U : Set X) (x : X) (T : ℝ) :=
  ∃ (r : ℝ) (f : ℝ → X), T < r ∧ solution V U f (Ioo (-r) r) ∧ f 0 = x

def confined (V : X → X) (U : Set X) (x : X) (T : ℝ) (K : Set X) :=
  x ∈ K ∧ ∀ (r : ℝ) (f : ℝ → X), solution V U f (Ioo (-r) r) →
    f 0 = x → ∀ t ∈ Ioo (-r) r, |t| ≤ T → f t ∈ K

variable {T δ : ℝ}

theorem System.grow (d : System V U) (hh : confined V U x T K)
    (hs : ∀ y ∈ K, ∃ g, solution V U g (Ioo (-δ) δ) ∧ g 0 = y)
    (hd : 0 < δ) (ha : 0 ≤ a) (ha' : a ≤ T) (hf : spans V U x a) :
    spans V U x (a+δ/2) := by
  obtain ⟨r,f,hr,hf,h₀⟩ := hf
  have h₁ : a ∈ Ioo (-r) r := ⟨by linarith,hr⟩
  have h₂ : -a ∈ Ioo (-r) r := ⟨by linarith,by linarith⟩
  obtain ⟨g,hg,hg₀⟩ := hs _ (hh.2 r f hf h₀ a h₁ (by rwa [abs_of_nonneg ha]))
  obtain ⟨p,hp,hp₀⟩ := hs _ (hh.2 r f hf h₀ (-a) h₂ (by rwa [abs_neg,abs_of_nonneg ha]))
  have h₃ : a ∈ Ioo (-δ+a) (δ+a) := ⟨by linarith,by linarith⟩
  obtain ⟨q,hq,he,_⟩ := d.paste hf (hg.shift a) h₁ h₃ (by simpa using hg₀.symm)
  have h₄ : -a ∈ Ioo (-δ+ -a) (δ+ -a) := ⟨by linarith,by linarith⟩
  have h₅ : -a ∈ Ioo (-r) (δ+a) := ⟨h₂.1,by linarith⟩
  obtain ⟨k,hk,_,he'⟩ := d.paste (hp.shift (-a)) hq h₄ h₅ (by simp only [sub_self,hp₀,he h₂])
  refine ⟨δ+a,k,by linarith,?_,?_⟩
  · rw [neg_add]
    exact hk
  · rw [he' (show (0:ℝ) ∈ Ioo (-r) (δ+a) from ⟨by linarith,by linarith⟩),
      he (show (0:ℝ) ∈ Ioo (-r) r from ⟨by linarith,by linarith⟩),h₀]

end TruthMines.Results.MyersPerryRigidity.Flow
