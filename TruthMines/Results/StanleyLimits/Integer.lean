module

public import TruthMines.Results.StanleyLimits.Restrict
public import TruthMines.Results.AnalyticSpread.Fakhari

/-!
# Lower bounds at integer scale

A compact face of a dilate pulls back to a compact face with the
same direction space. The integral closure theorem therefore gives
uniform lower bounds in the scale.
-/

@[expose] public section

namespace TruthMines.Results.StanleyLimits

open Module AnalyticSpread

variable {W : Type} {G : Finset (W → ℕ)} {m : ℕ}

private theorem pull_face (hm : 0 < m) {F : Set (W → ℝ)}
    (hf : CompactFace (newton (stretch G m)) F) :
    CompactFace (newton G) {v | (m : ℝ) • v ∈ F} := by
  have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have lift (x : W → ℝ) (hx : x ∈ newton G) : (m : ℝ) • x ∈ newton (stretch G m) :=
    (mem_stretch hm _).mpr (by rwa [inv_smul_smul₀ hn])
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨u,hu⟩ := hf.inhabited
    exact ⟨(m : ℝ)⁻¹ • u, show (m : ℝ) • (m : ℝ)⁻¹ • u ∈ F by rwa [smul_inv_smul₀ hn]⟩
  · exact hf.convex.linear_preimage ((m : ℝ) • (LinearMap.id : (W → ℝ) →ₗ[ℝ] (W → ℝ)))
  · intro x hx
    have := (mem_stretch hm _).mp (hf.extreme.subset
      (show (m : ℝ) • x ∈ F from hx))
    rwa [inv_smul_smul₀ hn] at this
  · rintro x hx y hy z hz ⟨a,b,ha,hb,he,rfl⟩
    refine hf.extreme.left_mem_of_mem_openSegment (lift _ hx) (lift _ hy)
      (show (m : ℝ) • (a • x + b • y) ∈ F from hz) ⟨a,b,ha,hb,he,?_⟩
    rw [smul_add, smul_comm a (m : ℝ), smul_comm b (m : ℝ)]
  have he : {v | (m : ℝ) • v ∈ F} = (fun x => (m : ℝ)⁻¹ • x) '' F := by
    ext x
    constructor
    · exact fun h => ⟨_, h, inv_smul_smul₀ hn _⟩
    rintro ⟨v,hv,rfl⟩
    change (m : ℝ) • (m : ℝ)⁻¹ • v ∈ F
    rwa [smul_inv_smul₀ hn]
  rw [he]
  have hcon : Continuous (id : (W → ℝ) → (W → ℝ)) := continuous_id
  exact hf.compact.image (hcon.const_smul (m : ℝ)⁻¹)

private theorem stretched (hG : G.Nonempty) (m : ℕ) : (stretch G m).Nonempty := by
  classical
  exact hG.image _

variable [Fintype W]

theorem spread_stretch_le (hG : G.Nonempty) (hm : 0 < m) :
    spread (stretch G m) ≤ spread G := by
  obtain ⟨F, hf, he⟩ := largest_face (stretched hG m)
  change CompactFace (newton (stretch G m)) F at hf
  let R := {v | (m : ℝ) • v ∈ F}
  have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have mem (x) (hx : x ∈ F) : (m : ℝ)⁻¹ • x ∈ R := by
    change (m : ℝ) • (m : ℝ)⁻¹ • x ∈ F
    rwa [smul_inv_smul₀ hn]
  have sub : vectorSpan ℝ F ≤ vectorSpan ℝ R := by
    rw [vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,y,hy,rfl⟩
    have h := (vectorSpan ℝ R).smul_mem (m : ℝ)
      (vsub_mem_vectorSpan ℝ (mem x hx) (mem y hy))
    rw [vsub_eq_sub, smul_sub, smul_inv_smul₀ hn, smul_inv_smul₀ hn] at h
    exact h
  exact he.le.trans ((Nat.add_le_add_right (Submodule.finrank_mono sub) _).trans
    (face_le (pull_face hm hf)))

theorem lower_integer (hG : G.Nonempty) (hm : 0 < m) {d : ℕ} (hd : spread G = d+1) :
    Floor (lattice G m) d ∧ Floor (lattice G m)ᶜ (d+1) := by
  rw [integer_lattice G hm]
  have he := (spread_stretch_le hG hm).trans hd.le
  obtain ⟨⟨P,hp,hl⟩,⟨Q,hq,hl'⟩⟩ := fakhari_proof (stretch G m) (stretched hG m)
  exact ⟨⟨P,hp,fun p h => by have := hl p h; omega⟩,
    ⟨Q,hq,fun q h => (hl' q h).trans (Nat.add_le_add_left he _)⟩⟩

end TruthMines.Results.StanleyLimits
