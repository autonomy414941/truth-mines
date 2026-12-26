module

public import TruthMines.Results.OpenErnstMap.Pole
import Mathlib.Tactic.FinCases

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness
open TruthMines.Results.StationaryPrehorizonClosure
open TruthMines.Results.ErnstFiberRigidity

namespace TruthMines.Results.OpenErnstMap

/-! # Straightening the norm while keeping the stationary time fixed -/

abbrev Box := Plane × ℝ

def slot (q : Vec4) (b : ℝ) := mkVec4 (q 0) (q 1) (q 2) b

def straight (f : Scalar) (q : Vec4) := slot q (f q)

def heightInput (p : Vec4) (Z : Height) (x : Box) :=
  slot (diskMap Z p x.1) x.2

variable {g : Sym2Field4} {U : Set Vec4} {ψ f : Scalar} {p : Vec4} {Z : Height}

lemma straight_smooth (hf : ContDiffAt ℝ ∞ f p) :
    ContDiffAt ℝ ∞ (straight f) p := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [straight,slot,mkVec4] <;> first | exact hf | fun_prop

lemma straight_injective (hf : ContDiffAt ℝ ∞ f p) (ht : pderiv4 3 f p ≠ 0) :
    Function.Injective (fderiv ℝ (straight f) p) := by
  have hh := (straight_smooth hf).differentiableAt (by simp)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he (i : Fin 4) : fderiv ℝ (fun q => straight f q i) p v = 0 := by
    rw [fderiv_apply hh]
    exact congrFun hv i
  have hc (i : Fin 4) : fderiv ℝ (fun q : Vec4 => q i) p v = v i := by
    rw [(hasFDerivAt_apply i p).fderiv]
    rfl
  have h0 := (hc 0).symm.trans (he 0)
  have h1 := (hc 1).symm.trans (he 1)
  have h2 := (hc 2).symm.trans (he 2)
  have h3 : fderiv ℝ f p v = 0 := he 3
  have hs : v = v 3 • basisVec4 3 := by
    ext i
    fin_cases i <;> simp [basisVec4,h0,h1,h2]
  apply (show v 3 = 0 → v = 0 by intro e; simpa [e] using hs)
  conv_lhs at h3 => rw [hs,map_smul]
  exact (mul_eq_zero.mp h3).resolve_right ht

lemma input_smooth (hz : IsLift (A g 1) (A g 2) p Z) :
    ContDiffAt ℝ ∞ (heightInput p Z) 0 := by
  have hd : ContDiffAt ℝ ∞ (fun x : Box => diskMap Z p x.1) 0 :=
    (disk_smooth hz).self_of_nhds.comp (0:Box) contDiffAt_fst
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact contDiffAt_pi.mp hd 0
  · exact contDiffAt_pi.mp hd 1
  · exact contDiffAt_pi.mp hd 2
  · exact contDiffAt_snd

lemma local_inverse (hf : ContDiffAt ℝ ∞ f p) (ht : pderiv4 3 f p ≠ 0) :
    ∃ G : Vec4 → Vec4, ContDiffAt ℝ ∞ G (straight f p) ∧
      (∀ᶠ q in 𝓝 p, G (straight f q) = q) ∧
      ∀ᶠ x in 𝓝 (straight f p), straight f (G x) = x := by
  let L := (fderiv ℝ (straight f) p).toLinearMap
  have hi : Function.Injective L := straight_injective hf ht
  let A := (LinearEquiv.ofBijective L ⟨hi,
    LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have ha : (A : Vec4 →L[ℝ] Vec4) = fderiv ℝ (straight f) p := ContinuousLinearMap.ext fun _ => rfl
  have hs := straight_smooth hf
  have hd : HasFDerivAt (straight f) (A : Vec4 →L[ℝ] Vec4) p := ha.symm ▸
    (hs.differentiableAt (by simp)).hasFDerivAt
  let e := hs.toOpenPartialHomeomorph (straight f) hd (by simp)
  have he : p ∈ e.source := hs.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hF : straight f p ∈ e.target := e.map_source he
  refine ⟨e.symm,?_,(e.open_source.eventually_mem he).mono fun _ hq => e.left_inv hq,
    (e.open_target.eventually_mem hF).mono fun _ hx => e.right_inv hx⟩
  have hh : e.symm (straight f p) = p := e.left_inv he
  apply e.contDiffAt_symm hF
  · rw [hh]; exact hd
  · rw [hh]; exact hs

structure Rechart (g : Sym2Field4) (U : Set Vec4) (p : Vec4) (Z : Height)
    (H : Box → Vec4) : Prop where
  base : H 0 = p
  smooth : ContDiffAt ℝ ∞ H 0
  value : ∀ᶠ x in 𝓝 (0:Box), H x ∈ U ∧ H x 0 = p 0 ∧ X g (H x) = x.2
  match_graph : ∀ᶠ w in 𝓝 (0:Plane), H (w, X g (diskMap Z p w)) = diskMap Z p w

lemma Lifted.rechart (h : Lifted g U ψ p Z) (ht : Xd g 3 p ≠ 0) :
    ∃ H, Rechart g U p Z H := by
  obtain ⟨G,hg,hl,hr⟩ := local_inverse (h.smoothα h.base.mem 0) ht
  have hz : heightInput p Z 0 = straight (X g) p := by
    change slot (diskMap Z p 0) 0 = slot p (X g p)
    rw [disk_zero h.lift,h.null]
  have hi := input_smooth h.lift
  have hx : ContDiffAt ℝ ∞ G (heightInput p Z 0) := hz.symm ▸ hg
  have he : (G ∘ heightInput p Z) 0 = p := by
    rw [Function.comp_apply,hz,hl.self_of_nhds]
  have hd := hx.comp (0:Box) hi
  refine ⟨G ∘ heightInput p Z,he,hd,?_,(disk_limit h.lift).eventually hl⟩
  have hy := hd.continuousAt.tendsto
  rw [he] at hy
  rw [← hz] at hr
  filter_upwards [hy.eventually (h.vacuum.open_domain.mem_nhds h.base.mem),
    hi.continuousAt.eventually hr] with x hu hv
  exact ⟨hu,congrFun hv 0,congrFun hv 3⟩

end TruthMines.Results.OpenErnstMap
end
