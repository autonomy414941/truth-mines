module

public import TruthMines.Results.WilsonSlabOverlap.Frames
public import TruthMines.Results.WilsonSlabOverlap.Joint

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open WilsonGradient
variable {n N M : ℕ} {t K : ℝ} {o : Plane} {z : Site n} {U W : Field n}

def agrees (o : Plane) (z : Site n) (U W : Field n) : Prop :=
  ∀ e : Edge n, width o z e.1 ≤ 3 → U e = W e

theorem agrees.frame_eq (h : agrees o z U W) (v : Position) :
    frame o z v N U = frame o z v N W := by
  funext i
  have hl : line U (shiftSite z 0) o.d (height i) = line W (shiftSite z 0) o.d (height i) :=
    line_congr fun k _ => h _ (by simp [width_column,width_upper])
  rcases v with ⟨s,_|_⟩
  · exact hl
  · exact congrArg₂ (· * ·) hl (h (upper (sample o z i) (o.dir s))
      (by simp [upper,width_upper]))

variable [NeZero n]

theorem agrees.probe_eq (h : agrees o z U W) : probe o z N U = probe o z N W :=
  probe_congr o z fun x _ hx a => h (x,a) (hx.trans (by decide))

theorem agrees.score_eq (h : agrees o z U W) (v : Position) (i : Tests N) :
    score U (top o z v i) = score W (top o z v i) := by
  refine score_congr _ fun p j hj k => h _ ?_
  have hw := across_face o p j k
  rw [hj] at hw
  exact (width_tri o z _ _).trans (Nat.add_le_add (top_width o z v i) hw)

theorem local_tests {ι : Type} [Fintype ι]
    (e : Site n → ι → Edge n) (he : ∀ x i, width o x (e x i).1 ≤ 1)
    {B : Site n → Set (Field n)} (hm : ∀ x, MeasurableSet (B x))
    (hc : ∀ x U W, agrees o x U W → (U ∈ B x ↔ W ∈ B x))
    {b r : ℝ} (hr : 0 ≤ r) (hp : ∀ x, Peels b r (Finset.univ.image (e x)) (B x)) :
    Joint (law n b) (separate o) B r := by
  intro s hs
  refine joint_peel s (fun x => Finset.univ.image (e x)) B hr (fun x _ => hm x)
    (fun x _ => hp x) fun x hx y hy hxy U W hw => hc y U W ?_
  intro l hl
  refine hw _ fun h => ?_
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  have h₁ : 5 ≤ width o x y := hs hx hy hxy
  rw [width_symm] at hl
  have h₂ := width_tri o x (e x i).1 y
  have h₃ := he x i
  omega

def unaligned (o : Plane) (N M : ℕ) (t : ℝ) (z : Site n) :=
  directionEvent (probe o z N) (level M/t)

def noisy (o : Plane) (N : ℕ) (t K : ℝ) (v : Position) (z : Site n) :=
  scoreEvent (top o z v) (frame o z v N) (probe o z N) t K

theorem unaligned_joint [NeZero N] (hn : 6*N+4 ≤ n) (o : Plane) (hM : 0 < M) (ht : 1 ≤ t) :
    Joint (law n (t^2)) (separate o) (unaligned o N M t) (24 * Real.exp 6 / M) := by
  refine local_tests (ι:=Tests N) (bottom o) (by simp [bottom])
    (fun x => direction_measurable (continuous_probe o x N) _)
    (fun x U W h => ?_) (by positivity) fun z =>
      direction_bound (by omega) hM ht (continuous_probe o z N) (probe_imag o z)
        (bottom o z) (probe_factor hn o z)
  have hh (j : Fin N) :
      vote {V | weakPair (level M/t) (probe o x N V (j,true)) (probe o x N V (j,false))} U =
      vote {V | weakPair (level M/t) (probe o x N V (j,true)) (probe o x N V (j,false))} W := by
    let A := {V | weakPair (level M/t) (probe o x N V (j,true)) (probe o x N V (j,false))}
    have he : U ∈ A ↔ W ∈ A := by simp only [A,Set.mem_ofPred_eq,h.probe_eq]
    by_cases hm : U ∈ A
    · exact (vote_of_mem hm).trans (vote_of_mem (he.mp hm)).symm
    · exact (vote_of_notMem hm).trans (vote_of_notMem (mt he.mpr hm)).symm
  simp only [directionEvent,frequent,Set.mem_ofPred_eq,hh]

theorem noisy_joint (hn : 6*N+4 ≤ n) (o : Plane) (ht : 1 ≤ t) (hK : 0 ≤ K) (v : Position) :
    Joint (law n (t^2)) (separate o) (noisy o N t K v) (32 * Real.exp (6-K)) := by
  refine local_tests (ι:=Tests N) (fun z => top o z v) (fun z => top_width o z v)
    (fun z => score_measurable _ (continuous_frame o z v N) (continuous_probe o z N) _ _)
    (fun z U W h => ?_) (by positivity) fun z => ?_
  · have he : scored (top o z v) (frame o z v N W) U =
        scored (top o z v) (frame o z v N W) W := by
      simp only [scored,h.score_eq]
    simp only [scoreEvent,Set.mem_ofPred_eq,h.frame_eq,h.probe_eq,he]
  · obtain ⟨hi,hs⟩ := spaced hn o z (top_d o z v)
    exact score_bound hi hs (continuous_frame o z v N) (continuous_probe o z N)
      (off_top (by omega) o z v) ht hK

end TruthMines.Results.WilsonSlabOverlap
