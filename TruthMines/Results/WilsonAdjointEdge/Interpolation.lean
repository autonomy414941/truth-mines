module
public import TruthMines.Results.WilsonAdjointEdge.Weights
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Interpolation on a finite vertex set with zero boundary data. -/

open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice

def edges (s : Finset Grid) (i : Fin 4) : Finset Grid :=
  s ∪ s.image (fun z => z - step i)

def Outside (s : Finset Grid) (b : Grid → ℝ) : Prop :=
  ∀ z, z ∉ s → b z = 0

def free (s : Finset Grid) (b : Grid → ℝ) :=
  ∑ i, ∑ z ∈ edges s i, (b (z + step i) - b z)^2

def sizeSq (s : Finset Grid) (b : Grid → ℝ) := ∑ z ∈ s, b z ^ 2

theorem edges_mem {s : Finset Grid} {z : Grid} {i : Fin 4} :
    z ∈ edges s i ↔ z ∈ s ∨ z + step i ∈ s := by
  rw [edges, Finset.mem_union, Finset.mem_image]
  simp [sub_eq_iff_eq_add]

theorem sum_parts (s : Finset Grid) {b : Grid → ℝ} (hb : Outside s b)
    (i : Fin 4) (g : Grid → ℝ) :
    (∑ z ∈ s, b z * (g (z - step i) - g z)) =
      ∑ z ∈ edges s i, (b (z + step i) - b z) * g z := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · let t := s.image fun z => z - step i
    have h : t ⊆ edges s i := Finset.subset_union_right
    rw [← Finset.sum_subset h (f := fun z => b (z + step i) * g z) (by
      intro z _ hz
      have hzs : z + step i ∉ s := fun h' =>
        hz (Finset.mem_image.mpr ⟨_, h', add_sub_cancel_right z _⟩)
      rw [hb _ hzs, zero_mul])]
    unfold t
    rw [Finset.sum_image]
    · simp
    · exact fun x _ y _ hxy => sub_left_inj.mp hxy
  · exact Finset.sum_subset Finset.subset_union_left fun z _ hz => by rw [hb _ hz, zero_mul]

theorem weight_cs {ι : Type*} {s : Finset ι} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (u : ι → ℝ) {C : ℝ} (h : ∑ i ∈ s, w i ≤ C) :
    (∑ i ∈ s, u i * w i)^2 ≤ C * ∑ i ∈ s, u i^2 * w i := by
  apply le_trans _ (mul_le_mul_of_nonneg_right h
    (Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (hw i))))
  let x := fun i => Real.sqrt (w i)
  let y := fun i => u i * x i
  have he (i) : x i ^2 = w i := Real.sq_sqrt (hw i)
  have ht (i) : x i * y i = u i * w i := by
    unfold y
    rw [mul_left_comm, ← sq, he]
  have hq (i) : y i ^2 = u i ^2 * w i := by rw [show y i = u i * x i from rfl, mul_pow, he]
  simpa only [ht, he, hq] using Finset.sum_mul_sq_le_sq_mul_sq s x y

namespace Profile

variable {a : ℝ} (p : Profile a)

def interpolate (s : Finset Grid) (b : Grid → ℝ) (x : X) :=
  ∑ z ∈ s, b z * p.weight z x

variable (s : Finset Grid) (b : Grid → ℝ)

theorem interp_c1 : ContDiff ℝ 1 (p.interpolate s b) :=
  ContDiff.sum (f := fun z x => b z * p.weight z x) (s := s) fun z _ =>
    contDiff_const.mul (p.weight_c1 z)

theorem interp_nn (hb : ∀ z, 0 ≤ b z) : ∀ x, 0 ≤ p.interpolate s b x :=
  fun x => Finset.sum_nonneg fun z _ => mul_nonneg (hb z) (p.weight_nn _ x)

theorem interp_compact : HasCompactSupport (p.interpolate s b) := by
  induction s using Finset.induction_on with
  | empty =>
    have he : p.interpolate ∅ b = 0 := by ext x; simp [interpolate]
    rw [he]
    exact HasCompactSupport.zero
  | @insert z s hz ih =>
    have h : p.interpolate (insert z s) b =
        (fun x => b z * p.weight z x) + p.interpolate s b := by
      ext x
      simp [interpolate, Finset.sum_insert hz]
    rw [h]
    exact ((p.weight_compact z).mul_left (f := fun _ => b z)).add ih

theorem interp_partial (hb : Outside s b) (i : Fin 4) (x : X) :
    fderiv ℝ (p.interpolate s b) x (basis i) =
      ∑ z ∈ edges s i, (b (z+step i) - b z) * p.edge i z x := by
  let f := p.interpolate s b
  have ha : HasDerivAt (fun t : ℝ => x + t • basis i) (basis i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (basis i)).const_add x
  have hd : HasDerivAt (fun t : ℝ => f (x + t • basis i)) (fderiv ℝ f x (basis i)) 0 :=
    (((p.interp_c1 s b).differentiable (by simp)) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 ha
      (by simp)
  rw [← sum_parts s hb i (fun z => p.edge i z x)]
  exact hd.unique (HasDerivAt.fun_sum (u := s)
    (A := fun z (t : ℝ) => b z * p.weight z (x+t • basis i))
    fun z _ => (p.weight_d i z x).const_mul (b z))

theorem interp_energy_dir (hb : Outside s b) (i : Fin 4) :
    (∫ x, (fderiv ℝ (p.interpolate s b) x (basis i))^2) ≤
      (1/a) * ∑ z ∈ edges s i, (b (z+step i) - b z)^2 := by
  let d := fun z => b (z + step i) - b z
  let g := fun z x => d z ^2 * p.edge i z x
  have hi (z) : Integrable (g z) := (p.edge_int i z).const_mul _
  have ht : Integrable (fun x => ∑ z ∈ edges s i, g z x) :=
    integrable_finsetSum _ fun z _ => hi z
  have h (x : X) : (fderiv ℝ (p.interpolate s b) x (basis i))^2 ≤
      (1/a) * ∑ z ∈ edges s i, g z x := by
    rw [p.interp_partial s b hb]
    exact weight_cs (w := fun z => p.edge i z x) (fun z => p.edge_nn i z x)
      d (p.edge_sum _ _ _)
  apply le_trans (integral_mono (partial_int (p.interp_c1 s b) (p.interp_compact s b) i)
    (ht.const_mul (1/a)) h)
  rw [integral_const_mul, integral_finsetSum _ (fun z _ => hi z)]
  simp [g, d, integral_const_mul, p.edge_norm]

theorem interp_energy (hb : Outside s b) :
    gradEnergy (p.interpolate s b) ≤ (1/a) * free s b := by
  rw [grad_partials (p.interp_c1 s b) (p.interp_compact s b), free, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => p.interp_energy_dir s b hb i

end Profile

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
