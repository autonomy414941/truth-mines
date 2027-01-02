/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.DotsModelRealizationRicciJets
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # Exact second jets of rational model coefficients

A pointwise scalar two-jet stores the true value, directional
derivatives and iterated directional derivatives. The operations
below are proved for the actual derivatives before use in the
algebraic curvature computations. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Matrix Set Filter
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
open RawCircular

@[ext] structure ScalarJet where
  v : ℝ
  d : OrbitSlot→ℝ
  dd : OrbitSlot→OrbitSlot→ℝ

namespace ScalarJet

def actual (f : OrbitPlane→ℝ) (p : OrbitPlane) : ScalarJet :=
  ⟨f p,fun a=>orbD a f p,fun a b=>orbD a (orbD b f) p⟩

def const (x : ℝ) : ScalarJet := ⟨x,0,0⟩
def add (a b : ScalarJet) : ScalarJet := ⟨a.v+b.v,a.d+b.d,a.dd+b.dd⟩
def neg (a : ScalarJet) : ScalarJet := ⟨-a.v,-a.d,-a.dd⟩
def sub (a b : ScalarJet) : ScalarJet := ⟨a.v-b.v,a.d-b.d,a.dd-b.dd⟩
def mul (a b : ScalarJet) : ScalarJet :=
  ⟨a.v*b.v,fun i=>a.d i*b.v+a.v*b.d i,
    fun i j=>a.dd i j*b.v+a.d j*b.d i+a.d i*b.d j+a.v*b.dd i j⟩
def inv (a : ScalarJet) : ScalarJet :=
  ⟨a.v⁻¹,fun i=>-a.d i*a.v⁻¹^2,
    fun i j=> -a.dd i j*a.v⁻¹^2+2*a.d i*a.d j*a.v⁻¹^3⟩
def div (a b : ScalarJet) := mul a (inv b)
def sq (a : ScalarJet) := mul a a

theorem actual_const (x : ℝ) (p : OrbitPlane) :
    actual (fun _=>x) p = const x := by
  have e (i : OrbitSlot) : orbD i (fun _=>x) = fun _=>0 := by funext z; simp [orbD]
  apply ScalarJet.ext
  · rfl
  · funext i
    simp [actual,e,const]
  · funext i j
    simp [actual,e,const,orbD]

theorem actual_add {f g : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : OrbitPlane) : actual (fun z=>f z+g z) p = add (actual f p) (actual g p) := by
  apply ScalarJet.ext
  · rfl
  · funext i; exact orbD_add hf hg p i
  · funext i j
    change orbD i (orbD j (fun z=>f z+g z)) p = _
    rw [show orbD j (fun z=>f z+g z)=fun z=>orbD j f z+orbD j g z from
      funext fun z=>orbD_add hf hg z j,
      orbD_add (orbD_smooth hf j) (orbD_smooth hg j)]
    rfl

theorem actual_neg {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f) (p : OrbitPlane) :
    actual (fun z=>-f z) p = neg (actual f p) := by
  apply ScalarJet.ext
  · rfl
  · funext i; exact orbD_neg hf p i
  · funext i j
    change orbD i (orbD j (fun z=>-f z)) p = _
    rw [show orbD j (fun z=>-f z)=fun z=>-orbD j f z from funext fun z=>orbD_neg hf z j,
      orbD_neg (orbD_smooth hf j)]
    rfl

theorem actual_sub {f g : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : OrbitPlane) : actual (fun z=>f z-g z) p = sub (actual f p) (actual g p) := by
  apply ScalarJet.ext
  · rfl
  · funext i; exact orbD_sub hf hg p i
  · funext i j
    change orbD i (orbD j (fun z=>f z-g z)) p = _
    rw [show orbD j (fun z=>f z-g z)=fun z=>orbD j f z-orbD j g z from
      funext fun z=>orbD_sub hf hg z j,
      orbD_sub (orbD_smooth hf j) (orbD_smooth hg j)]
    rfl

theorem actual_mul {f g : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (p : OrbitPlane) : actual (fun z=>f z*g z) p = mul (actual f p) (actual g p) := by
  apply ScalarJet.ext
  · rfl
  · funext i; exact orbD_mul hf hg p i
  · funext i j
    change orbD i (orbD j (fun z=>f z*g z)) p = _
    rw [show orbD j (fun z=>f z*g z)=fun z=>orbD j f z*g z+f z*orbD j g z from
      funext fun z=>orbD_mul hf hg z j,
      orbD_add ((orbD_smooth hf j).mul hg) (hf.mul (orbD_smooth hg j)),
      orbD_mul (orbD_smooth hf j) hg,orbD_mul hf (orbD_smooth hg j)]
    unfold mul actual
    ring

private theorem orbD_inv' {f : OrbitPlane→ℝ} {p : OrbitPlane}
    (hf : DifferentiableAt ℝ f p) (hn : f p≠0) (i : OrbitSlot) :
    orbD i (fun z=> (f z)⁻¹) p = -orbD i f p*(f p)⁻¹^2 := by
  have h := (hasDerivAt_inv hn).comp_hasFDerivAt p hf.hasFDerivAt
  change (fderiv ℝ (Inv.inv ∘ f) p) (planarBasis i) = _
  rw [h.fderiv]
  simp [orbD]
  ring

theorem actual_inv {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f) (hn : ∀ z,f z≠0)
    (p : OrbitPlane) : actual (fun z=>(f z)⁻¹) p = inv (actual f p) := by
  apply ScalarJet.ext
  · rfl
  · funext i
    exact orbD_inv' (hf.differentiable (by simp) p) (hn p) i
  · funext i j
    change orbD i (orbD j (fun z=>(f z)⁻¹)) p = _
    have E : orbD j (fun z=>(f z)⁻¹)=fun z=>-orbD j f z*(f z)⁻¹^2 :=
      funext fun z=>orbD_inv' (hf.differentiable (by simp) z) (hn z) j
    let Fi : OrbitPlane→ℝ := fun z=>(f z)⁻¹
    have hFi : ContDiff ℝ ∞ Fi := hf.inv hn
    rw [E]
    change orbD i (fun z=> -orbD j f z * (Fi z)^2) p = _
    rw [orbD_mul (F:=fun z=>-orbD j f z) (H:=fun z=>Fi z^2)
        (orbD_smooth hf j).neg (hFi.pow 2),
      orbD_neg (orbD_smooth hf j),orbD_pow hFi]
    have E' : orbD i Fi p = -orbD i f p*(f p)⁻¹^2 :=
      orbD_inv' (hf.differentiable (by simp) p) (hn p) i
    rw [E']
    unfold actual inv
    norm_num
    ring

theorem actual_sq {f : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f) (p : OrbitPlane) :
    actual (fun z=>f z^2) p = sq (actual f p) := by
  simp only [pow_two,sq]
  exact actual_mul hf hf p

theorem actual_div {f g : OrbitPlane→ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hn : ∀ z,g z≠0) (p : OrbitPlane) : actual (fun z=>f z/g z) p =
      div (actual f p) (actual g p) := by
  simp only [div_eq_mul_inv,div]
  have hI : ContDiff ℝ ∞ (fun z=>(g z)⁻¹) := hg.inv hn
  rw [actual_mul hf hI,actual_inv hg hn]

theorem orbD_fst {f : ℝ→ℝ} {p : OrbitPlane} (hf : DifferentiableAt ℝ f p.1) (i : OrbitSlot) :
    orbD i (fun z : OrbitPlane=>f z.1) p = if i=0 then deriv f p.1 else 0 := by
  have H := hf.hasDerivAt.hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  change (fderiv ℝ (f ∘ Prod.fst) p) (planarBasis i) = _
  rw [H.fderiv]
  fin_cases i <;> simp [planarBasis]

theorem orbD_snd {f : ℝ→ℝ} {p : OrbitPlane} (hf : DifferentiableAt ℝ f p.2) (i : OrbitSlot) :
    orbD i (fun z : OrbitPlane=>f z.2) p = if i=1 then deriv f p.2 else 0 := by
  have H := hf.hasDerivAt.hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  change (fderiv ℝ (f ∘ Prod.snd) p) (planarBasis i) = _
  rw [H.fderiv]
  fin_cases i <;> simp [planarBasis]

theorem actual_fst {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (p : OrbitPlane) :
    actual (fun z : OrbitPlane=>f z.1) p =
      ⟨f p.1,![deriv f p.1,0],fun i j=>if i=0 ∧ j=0 then deriv (deriv f) p.1 else 0⟩ := by
  apply ScalarJet.ext
  · rfl
  · funext i
    rw [show (actual (fun z : OrbitPlane=>f z.1) p).d i =
      orbD i (fun z : OrbitPlane=>f z.1) p from rfl,orbD_fst (hf.differentiable (by simp) p.1)]
    fin_cases i <;> rfl
  · funext i j
    change orbD i (orbD j (fun z : OrbitPlane=>f z.1)) p = _
    have E : orbD j (fun z : OrbitPlane=>f z.1) = fun z=>if j=0 then deriv f z.1 else 0 :=
      funext fun z=>orbD_fst (hf.differentiable (by simp) z.1) j
    rw [E]
    by_cases hj:j=0
    · simp only [hj,ite_true,and_true]
      rw [orbD_fst ((hf.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).differentiable_deriv_two p.1)]
    · simp [hj,orbD]

theorem actual_snd {f : ℝ→ℝ} (hf : ContDiff ℝ ∞ f) (p : OrbitPlane) :
    actual (fun z : OrbitPlane=>f z.2) p =
      ⟨f p.2,![0,deriv f p.2],fun i j=>if i=1 ∧ j=1 then deriv (deriv f) p.2 else 0⟩ := by
  apply ScalarJet.ext
  · rfl
  · funext i
    rw [show (actual (fun z : OrbitPlane=>f z.2) p).d i =
      orbD i (fun z : OrbitPlane=>f z.2) p from rfl,orbD_snd (hf.differentiable (by simp) p.2)]
    fin_cases i <;> rfl
  · funext i j
    change orbD i (orbD j (fun z : OrbitPlane=>f z.2)) p = _
    have E : orbD j (fun z : OrbitPlane=>f z.2) = fun z=>if j=1 then deriv f z.2 else 0 :=
      funext fun z=>orbD_snd (hf.differentiable (by simp) z.2) j
    rw [E]
    by_cases hj:j=1
    · simp only [hj,ite_true,and_true]
      rw [orbD_snd ((hf.of_le (by simp : (2:ℕ∞ω) ≤ ∞)).differentiable_deriv_two p.2)]
    · simp [hj,orbD]

end ScalarJet
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
