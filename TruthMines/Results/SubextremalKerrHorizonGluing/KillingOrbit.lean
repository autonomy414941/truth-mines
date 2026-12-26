module

public import TruthMines.Results.SubextremalKerrHorizonGluing.PulseGauge
public import TruthMines.Results.SubextremalKerrHorizonGluing.CylindricalCollar
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Interior orbits in each horizon chart
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Pulse


open TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


structure Center (o : Vec4) : Prop where
  face : o 0 = 0
  time : o 1 ∈ Ioo (3/4) (5/4)
  inside : o 2 ^ 2 + o 3 ^ 2 < 4
  away : 0 < o 2 ^ 2 + o 3 ^ 2

variable {o z : Vec4} {κ t : ℝ} {c : Bool}

lemma Center.mem (h : Center o) : o ∈ cylH4 (1/2) (3/2) :=
  ⟨⟨lt_trans (by norm_num) h.time.1,lt_trans h.time.2 (by norm_num)⟩,h.inside⟩

lemma Center.near (h : Center o) :
    ∀ᶠ z in 𝓝 o, z ∈ cylH4 (3/4) (5/4) ∧ 0 < z 2 ^ 2 + z 3 ^ 2 := by
  have hc : Continuous (fun z : Vec4 => z 2 ^ 2 + z 3 ^ 2) :=
    ((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2)
  exact ((isOpen_cylH4 _ _).inter (isOpen_lt continuous_const hc)).mem_nhds
    ⟨⟨h.time,h.inside⟩,h.away⟩

lemma Center.near_face (h : Center o) : ∀ᶠ z in 𝓝 o, z 0 = 0 → Center z :=
  h.near.mono fun _ hz h₀ => ⟨h₀,hz.1.1,hz.1.2,hz.2⟩

lemma spanT_bounds {t : ℝ} (ht : t ∈ spanT) : -(1/4) ≤ t ∧ t ≤ 1/4 := by
  simpa only [spanT,uIcc_of_le (by norm_num : -(1/4:ℝ) ≤ 1/4),mem_Icc] using ht

lemma orbit_mem (κ : ℝ) (hz : z ∈ cylH4 (3/4) (5/4)) (ht : t ∈ spanT) :
    boost κ t z ∈ cylH4 (1/2) (3/2) := by
  obtain ⟨⟨ha,hb⟩,hd⟩ := hz
  obtain ⟨hl,hr⟩ := spanT_bounds ht
  simp only [boost_apply,cylH4,mem_ofPred_eq,mkVec4_one,mkVec4_two,mkVec4_three,mem_Ioo]
  exact ⟨⟨by linarith,by linarith⟩,hd⟩

lemma cyl_boost (c : Bool) (κ t : ℝ) (w : Vec4) :
    boost κ t (cylToStereo4 c w) = cylToStereo4 c (boost κ t w) := by
  simp [cylToStereo4,boost_apply]

lemma lift_disk (c : Bool) (κ : ℝ) (hz : z ∈ cylH4 (3/4) (5/4))
    (hp : 0 < z 2 ^ 2 + z 3 ^ 2) :
    ∃ w : Vec4, cylToStereo4 c w = z ∧ w ∈ cylSlab4 c ∧
      ∀ t ∈ spanT, boost κ t w ∈ cylSlab4 c := by
  let p : ℂ := ⟨z 2,z 3⟩
  let u := z 2 ^ 2 + z 3 ^ 2
  let y := poleSign c * (1-u) / (1+u)
  let w := mkVec4 (z 0) (z 1) y p.arg
  have hpu : 0 < u := hp
  have h1 : 0 < 1+u := by linarith
  have hu : u < 4 := hz.2
  have hρ : cylRho c y = ‖p‖ := by
    have he : (1 - poleSign c*y)/(1+poleSign c*y) = u := by
      have hs : poleSign c ^ 2 = 1 := by cases c <;> simp [poleSign]
      dsimp [y]
      field_simp [h1.ne']
      rw [hs]
      ring
    rw [cylRho,he,Complex.norm_def]
    simp [p,u,Complex.normSq_apply,sq]
  have heq : cylToStereo4 c w = z := by
    have hx : cylRho c y * Real.cos p.arg = z 2 := hρ.symm ▸ Complex.norm_mul_cos_arg p
    have hy : cylRho c y * Real.sin p.arg = z 3 := hρ.symm ▸ Complex.norm_mul_sin_arg p
    change mkVec4 (z 0) (z 1) (cylRho c y * Real.cos p.arg) (cylRho c y * Real.sin p.arg) = z
    rw [hx,hy]
    ext i
    fin_cases i <;> simp
  have hv (t : ℝ) (ht : t ∈ spanT) : boost κ t w ∈ cylSlab4 c := by
    obtain ⟨hl,hr⟩ := spanT_bounds ht
    have ha : 3/4 < z 1 := hz.1.1
    have hb : z 1 < 5/4 := hz.1.2
    cases c <;> simp [boost_apply,w,cylSlab4,y,poleSign] <;>
      refine ⟨by linarith,by linarith,?_,?_⟩ <;>
      first | rw [div_lt_iff₀ h1]; linarith | rw [lt_div_iff₀ h1]; linarith
  exact ⟨w,heq,by simpa using hv 0 (by norm_num [spanT,uIcc]),hv⟩


end TruthMines.SubextremalKerrHorizonGluing.Pulse
