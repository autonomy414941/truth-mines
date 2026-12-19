import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TruthMines.FewDistances.LargeRatio
namespace SWLongSeven

abbrev Point3 := ℝ × ℝ × ℝ

theorem convex_image_of_segment {C : Set Point3} (hC : Convex ℝ C) (F : ℝ → Point3)
    (ha : F (-1)∈C) (hb : F 1∈C)
    (hF : ∀ (a b : ℝ), a+b=1 → a • F (-1)+b • F 1=F (b-a))
    {x : ℝ} (hx : -1≤x ∧ x≤1) : F x∈C := by
  let a := (1-x)/2
  let b := (1+x)/2
  have h₁ : 0≤a := by dsimp [a]; linarith [hx.2]
  have h₂ : 0≤b := by dsimp [b]; linarith [hx.1]
  have h₃ : a+b=1 := by dsimp [a,b]; ring
  have h₄ : b-a=x := by dsimp [a,b]; ring
  have H := hC ha hb h₁ h₂ h₃
  rwa [hF a b h₃,h₄] at H

theorem axial_prisms_contain_half_cube
    (C : Set Point3) (hC : Convex ℝ C)
    (hax : ∀ x z : ℝ, (x=-1 ∨ x=1) → (z=-1 ∨ z=1) → (x,0,z)∈C)
    (hay : ∀ y z : ℝ, (y=-1 ∨ y=1) → (z=-1 ∨ z=1) → (0,y,z)∈C)
    {x y z : ℝ} (hx : |x|≤1/2) (hy : |y|≤1/2) (hz : |z|≤1/2) :
    (x,y,z)∈C := by
  have hz' := abs_le.mp hz
  have hbz : -1≤z ∧ z≤1 := ⟨by linarith [hz'.1],by linarith [hz'.2]⟩
  have ax (u : ℝ) (hu : u=-1 ∨ u=1) : (u,0,z)∈C := by
    apply convex_image_of_segment hC (fun t => (u,0,t)) (hax u _ hu (Or.inl rfl))
      (hax u _ hu (Or.inr rfl)) _ hbz
    intro a b hab
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
      nlinarith [congrArg (fun t : ℝ => t*u) hab]
  have ay (u : ℝ) (hu : u=-1 ∨ u=1) : (0,u,z)∈C := by
    apply convex_image_of_segment hC (fun t => (0,u,t)) (hay u _ hu (Or.inl rfl))
      (hay u _ hu (Or.inr rfl)) _ hbz
    intro a b hab
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
      nlinarith [congrArg (fun t : ℝ => t*u) hab]
  have hhx := abs_le.mp hx
  have hhy := abs_le.mp hy
  have X : (2*x,0,z)∈C := by
    apply convex_image_of_segment hC (fun t => (t,0,z)) (ax _ (Or.inl rfl))
      (ax _ (Or.inr rfl)) _ ⟨by linarith [hhx.1],by linarith [hhx.2]⟩
    intro a b hab
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
      nlinarith [congrArg (fun t : ℝ => t*z) hab]
  have Y : (0,2*y,z)∈C := by
    apply convex_image_of_segment hC (fun t => (0,t,z)) (ay _ (Or.inl rfl))
      (ay _ (Or.inr rfl)) _ ⟨by linarith [hhy.1],by linarith [hhy.2]⟩
    intro a b hab
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
      nlinarith [congrArg (fun t : ℝ => t*z) hab]
  have M := hC X Y (show (0:ℝ)≤1/2 by norm_num)
    (show (0:ℝ)≤1/2 by norm_num) (show (1/2:ℝ)+1/2=1 by norm_num)
  convert M using 1
  ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;> ring

theorem convex_contains_prism {C : Set Point3} (hC : Convex ℝ C)
    (hx : ∀ (s t : ℝ), (s = -1 ∨ s = 1) → (t = -1 ∨ t = 1) → (s,0,t) ∈ C)
    (hy : ∀ (s t : ℝ), (s = -1 ∨ s = 1) → (t = -1 ∨ t = 1) → (0,s,t) ∈ C)
    {x y z : ℝ} (hd : |x| + |y| ≤ 1) (hz : |z| ≤ 1) : (x,y,z) ∈ C := by
  have X (s : ℝ) (hs : s = -1 ∨ s = 1) : (s,0,z) ∈ C := by
    apply convex_image_of_segment hC (fun t => (s,0,t)) (hx s _ hs (.inl rfl))
      (hx s _ hs (.inr rfl)) _ (abs_le.mp hz)
    intro a b hab
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
      nlinarith [congrArg (fun t : ℝ => t*s) hab]
  have Y (s : ℝ) (hs : s = -1 ∨ s = 1) : (0,s,z) ∈ C := by
    apply convex_image_of_segment hC (fun t => (0,s,t)) (hy s _ hs (.inl rfl))
      (hy s _ hs (.inr rfl)) _ (abs_le.mp hz)
    intro a b hab
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
      nlinarith [congrArg (fun t : ℝ => t*s) hab]
  let F (u v : ℝ) : Point3 := ((u+v)/2,(u-v)/2,z)
  have H (u : ℝ) (hu : u = -1 ∨ u = 1) (v : ℝ) (hv : -1 ≤ v ∧ v ≤ 1) : F u v ∈ C := by
    apply convex_image_of_segment hC (F u) _ _ _ hv
    · rcases hu with h|h <;> subst u
      · convert X (-1) (.inl rfl) using 1 <;> norm_num [F]
      · convert Y 1 (.inr rfl) using 1 <;> norm_num [F]
    · rcases hu with h|h <;> subst u
      · convert Y (-1) (.inl rfl) using 1 <;> norm_num [F]
      · convert X 1 (.inr rfl) using 1 <;> norm_num [F]
    · intro a b hab
      ext <;> simp [F,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
        nlinarith [congrArg (fun t : ℝ => t*u) hab, congrArg (fun t : ℝ => t*z) hab]
  have hu := abs_le.mp (le_trans (abs_add_le x y) hd)
  have hv := abs_le.mp (le_trans (abs_sub x y) hd)
  have h := convex_image_of_segment hC (fun t => F t (x-y))
    (H _ (.inl rfl) _ hv) (H _ (.inr rfl) _ hv) (by
      intro a b hab
      ext <;> simp [F,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul] <;>
        nlinarith [congrArg (fun t : ℝ => t*(x-y)) hab, congrArg (fun t : ℝ => t*z) hab]) hu
  convert h using 1
  ext <;> simp [F] <;> ring

theorem norm_one_prism_collar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E)
    (hP : ∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → ‖T (x,y,z)‖≤1)
    {x y z : ℝ} (hd : |x|+|y|<1) (hz : |z|≤1) (hn : ‖T (x,y,z)‖=1) : |z|=1 := by
  by_contra h
  have hz' := lt_of_le_of_ne hz h
  let m := max (|x|+|y|) |z|
  have hm : m < 1 := max_lt hd hz'
  have hm₀ : 0 ≤ m := le_trans (abs_nonneg _) (le_max_right _ _)
  let a := (m+1)/2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : a < 1 := by dsimp [a]; linarith
  have hma : m ≤ a := by dsimp [a]; linarith
  have h := hP (x/a) (y/a) (z/a) (by
    rw [abs_div x a,abs_div y a,abs_of_pos ha,←add_div,div_le_iff₀ ha,one_mul]
    exact le_trans (le_max_left _ _) hma) (by
    rw [abs_div z a,abs_of_pos ha,div_le_iff₀ ha,one_mul]
    exact le_trans (le_max_right _ _) hma)
  have hh : (x/a,y/a,z/a) = (1/a) • ((x,y,z) : Point3) := by
    ext <;> simp [Prod.smul_mk,smul_eq_mul] <;> ring
  rw [hh, map_smul, norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  have i := (div_le_iff₀ ha).mp h
  linarith
/-- Two points close to opposite corners of a coordinate edge, and inside the
global unit box, have transverse difference at most the short radius. -/
theorem transverse_near_boundary {p q r t : ℝ}
    (ht : t = 0 ∨ t = 1) (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hpt : |p-t| ≤ r) (hqt : |q-t| ≤ r) : |p-q| ≤ r := by
  have hp' := abs_le.mp hpt
  have hq' := abs_le.mp hqt
  rcases ht with h|h <;> subst t <;> apply abs_le.mpr <;> constructor <;>
    linarith [hp.1,hp.2,hq.1,hq.2,hp'.1,hp'.2,hq'.1,hq'.2]

private theorem endpoints_of_difference {a b r : ℝ}
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hpa : |a-0| ≤ r) (hqb : |b-1| ≤ r) (hr : r < 1/2)
    (h : |b-a| = 1) : a = 0 ∧ b = 1 := by
  have H := (abs_le.mp hpa).2
  have K := (abs_le.mp hqb).1
  have hp : 0 ≤ b-a := by linarith
  rw [abs_of_nonneg hp] at h
  constructor <;> linarith [ha.1,hb.2]

/-- The norm-one collar condition suffices to pin the two axial coordinates.
The analytic input is instantiated by the norm-one prism lemma after reordering axes. -/
theorem lock_parallel_edge {r a b u v p q u₀ p₀ : ℝ}
    (hr : r < 1/2)
    (hu₀ : u₀=0 ∨ u₀=1) (hp₀ : p₀=0 ∨ p₀=1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (ha' : |a-0|≤r) (hb' : |b-1|≤r)
    (hu' : |u-u₀|≤r) (hv' : |v-u₀|≤r) (hp' : |p-p₀|≤r) (hq' : |q-p₀|≤r)
    (collar : |v-u|+|q-p|<1 → |b-a|≤1 → |b-a|=1) :
    a = 0 ∧ b = 1 := by
  apply endpoints_of_difference ha hb ha' hb' hr
  apply collar
  · linarith [transverse_near_boundary hu₀ hv hu hv' hu',
      transverse_near_boundary hp₀ hq hp hq' hp']
  · exact abs_le.mpr ⟨by linarith [hb.1,ha.2],by linarith [ha.1,hb.2]⟩

theorem unit_prism_locks_edge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E)
    (hP : ∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → ‖T (x,y,z)‖≤1)
    {r a b u v p q u₀ p₀ : ℝ} (hr : r < 1/2)
    (hu₀ : u₀=0 ∨ u₀=1) (hp₀ : p₀=0 ∨ p₀=1)
    (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (ha' : |a-0|≤r) (hb' : |b-1|≤r)
    (hu' : |u-u₀|≤r) (hv' : |v-u₀|≤r) (hp' : |p-p₀|≤r) (hq' : |q-p₀|≤r)
    (hn : ‖T (v-u,q-p,b-a)‖ = 1) : a = 0 ∧ b = 1 :=
  lock_parallel_edge hr hu₀ hp₀ ha hb hu hv hp hq ha' hb' hu' hv' hp' hq'
    (fun hd hz => norm_one_prism_collar T hP hd hz hn)

def sevenCorners (lam : ℝ) : Set Point3 :=
  {p | p=(0,0,lam) ∨ p=(1,0,0) ∨ p=(1,0,1) ∨ p=(0,1,0) ∨
    p=(0,1,1) ∨ p=(1,1,0) ∨ p=(1,1,1)}
theorem seven_corners_contain_cuboctahedron_vertices
    {C : Set Point3} (hC : Convex ℝ C) {lam : ℝ} (hlam : 0≤lam ∧ lam≤1)
    (hD : ∀ p∈sevenCorners lam, ∀ q∈sevenCorners lam, p-q ∈ C) :
    (0,-1,-1) ∈ C ∧
    (0,-1,1) ∈ C ∧
    (0,1,-1) ∈ C ∧
    (0,1,1) ∈ C ∧
    (-1,0,-1) ∈ C ∧
    (-1,0,1) ∈ C ∧
    (1,0,-1) ∈ C ∧
    (1,0,1) ∈ C ∧
    (-1,-1,0) ∈ C ∧
    (-1,1,0) ∈ C ∧
    (1,-1,0) ∈ C ∧
    (1,1,0) ∈ C := by
  have h0 : (0,-1,-1) ∈ C := by
    convert hD (1,0,0) (by simp [sevenCorners]) (1,1,1) (by simp [sevenCorners]) using 1 <;> norm_num
  have h1 : (0,-1,1) ∈ C := by
    convert hD (1,0,1) (by simp [sevenCorners]) (1,1,0) (by simp [sevenCorners]) using 1 <;> norm_num
  have h2 : (0,1,-1) ∈ C := by
    convert hD (1,1,0) (by simp [sevenCorners]) (1,0,1) (by simp [sevenCorners]) using 1 <;> norm_num
  have h3 : (0,1,1) ∈ C := by
    convert hD (1,1,1) (by simp [sevenCorners]) (1,0,0) (by simp [sevenCorners]) using 1 <;> norm_num
  have h4 : (-1,0,-1) ∈ C := by
    convert hD (0,1,0) (by simp [sevenCorners]) (1,1,1) (by simp [sevenCorners]) using 1 <;> norm_num
  have h5 : (-1,0,1) ∈ C := by
    convert hD (0,1,1) (by simp [sevenCorners]) (1,1,0) (by simp [sevenCorners]) using 1 <;> norm_num
  have h6 : (1,0,-1) ∈ C := by
    convert hD (1,1,0) (by simp [sevenCorners]) (0,1,1) (by simp [sevenCorners]) using 1 <;> norm_num
  have h7 : (1,0,1) ∈ C := by
    convert hD (1,1,1) (by simp [sevenCorners]) (0,1,0) (by simp [sevenCorners]) using 1 <;> norm_num
  have h8 : (-1,-1,0) ∈ C := by
    have H := hC (hD (0,0,lam) (by simp [sevenCorners]) (1,1,0) (by simp [sevenCorners]))
      (hD (0,0,lam) (by simp [sevenCorners]) (1,1,1) (by simp [sevenCorners]))
      (sub_nonneg.mpr hlam.2) hlam.1 (show 1-lam+lam=1 by ring)
    convert H using 1
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,Prod.mk_sub_mk,smul_eq_mul] <;> ring
  have h9 : (-1,1,0) ∈ C := by
    convert hD (0,1,0) (by simp [sevenCorners]) (1,0,0) (by simp [sevenCorners]) using 1 <;> norm_num
  have h10 : (1,-1,0) ∈ C := by
    convert hD (1,0,0) (by simp [sevenCorners]) (0,1,0) (by simp [sevenCorners]) using 1 <;> norm_num
  have h11 : (1,1,0) ∈ C := by
    have H := hC (hD (1,1,0) (by simp [sevenCorners]) (0,0,lam) (by simp [sevenCorners]))
      (hD (1,1,1) (by simp [sevenCorners]) (0,0,lam) (by simp [sevenCorners]))
      (sub_nonneg.mpr hlam.2) hlam.1 (show 1-lam+lam=1 by ring)
    convert H using 1
    ext <;> simp [Prod.smul_mk,Prod.mk_add_mk,Prod.mk_sub_mk,smul_eq_mul] <;> ring
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
theorem seven_corners_contain_three_prisms
    {C : Set Point3} (hC : Convex ℝ C) {lam : ℝ} (hlam : 0≤lam ∧ lam≤1)
    (hD : ∀ p∈sevenCorners lam, ∀ q∈sevenCorners lam, p-q ∈ C) :
    (∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → (z,x,y) ∈ C) ∧
    (∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → (y,z,x) ∈ C) ∧
    (∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → (x,y,z) ∈ C) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ :=
    seven_corners_contain_cuboctahedron_vertices hC hlam hD
  have p0 (x y z : ℝ) (hxy : |x|+|y|≤1) (hz : |z|≤1) : (z,x,y) ∈ C := by
    let D : Set Point3 := {p | (p.2.2,p.1,p.2.1) ∈ C}
    have hD' : Convex ℝ D := by
      intro p hp q hq a b ha hb hab
      exact hC hp hq ha hb hab
    exact convex_contains_prism (C:=D) hD'
      (by intro s t hs ht; rcases hs with h|h <;> subst s <;>
          rcases ht with h|h <;> subst t
          exacts [h8,h10,h9,h11])
      (by intro s t hs ht; rcases hs with h|h <;> subst s <;>
          rcases ht with h|h <;> subst t
          exacts [h4,h6,h5,h7]) hxy hz
  have p1 (x y z : ℝ) (hxy : |x|+|y|≤1) (hz : |z|≤1) : (y,z,x) ∈ C := by
    let D : Set Point3 := {p | (p.2.1,p.2.2,p.1) ∈ C}
    have hD' : Convex ℝ D := by
      intro p hp q hq a b ha hb hab
      exact hC hp hq ha hb hab
    exact convex_contains_prism (C:=D) hD'
      (by intro s t hs ht; rcases hs with h|h <;> subst s <;>
          rcases ht with h|h <;> subst t
          exacts [h0,h2,h1,h3])
      (by intro s t hs ht; rcases hs with h|h <;> subst s <;>
          rcases ht with h|h <;> subst t
          exacts [h8,h9,h10,h11]) hxy hz
  have p2 (x y z : ℝ) (hxy : |x|+|y|≤1) (hz : |z|≤1) : (x,y,z) ∈ C := by
    let D : Set Point3 := {p | (p.1,p.2.1,p.2.2) ∈ C}
    have hD' : Convex ℝ D := by
      intro p hp q hq a b ha hb hab
      exact hC hp hq ha hb hab
    exact convex_contains_prism (C:=D) hD'
      (by intro s t hs ht; rcases hs with h|h <;> subst s <;>
          rcases ht with h|h <;> subst t
          exacts [h4,h5,h6,h7])
      (by intro s t hs ht; rcases hs with h|h <;> subst s <;>
          rcases ht with h|h <;> subst t
          exacts [h0,h1,h2,h3]) hxy hz
  exact ⟨p0,p1,p2⟩
def rotX : Point3 →ₗ[ℝ] Point3 where
  toFun p := (p.2.2,p.1,p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rotY : Point3 →ₗ[ℝ] Point3 where
  toFun p := (p.2.1,p.2.2,p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem seven_norm_axes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E) {lam : ℝ} (hlam : 0≤lam ∧ lam≤1)
    (hD : ∀ p∈sevenCorners lam, ∀ q∈sevenCorners lam, ‖T (p-q)‖≤1) :
    (∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → ‖(T.comp rotX) (x,y,z)‖≤1) ∧
    (∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → ‖(T.comp rotY) (x,y,z)‖≤1) ∧
    (∀ x y z : ℝ, |x|+|y|≤1 → |z|≤1 → ‖T (x,y,z)‖≤1) := by
  let C : Set Point3 := {p | ‖T p‖≤1}
  have hC : Convex ℝ C := by
    intro p hp q hq a b ha hb hab
    change ‖T p‖≤1 at hp
    change ‖T q‖≤1 at hq
    change ‖T (a • p + b • q)‖≤1
    rw [map_add, map_smul, map_smul]
    calc
      _ ≤ ‖a • T p‖ + ‖b • T q‖ := norm_add_le _ _
      _ = a*‖T p‖+b*‖T q‖ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
          abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ a*1+b*1 := add_le_add (mul_le_mul_of_nonneg_left hp ha)
        (mul_le_mul_of_nonneg_left hq hb)
      _ = 1 := by simpa only [mul_one] using hab
  exact seven_corners_contain_three_prisms (C:=C) hC hlam hD
def corner : Fin 6 → Point3 := ![(0,1,0),(0,1,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)]
theorem six_corner_locks {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E)
    (I : Fin 6 → Type*) (P : ∀ k, I k → Point3) (inh : ∀ k, Nonempty (I k))
    {r lam : ℝ} (hr : r < 1/2) (hlam : 0≤lam ∧ lam≤1)
    (hD : ∀ p∈sevenCorners lam, ∀ q∈sevenCorners lam, ‖T (p-q)‖≤1)
    (box : ∀ k i, let p := P k i; (0≤p.1 ∧ p.1≤1) ∧ (0≤p.2.1 ∧ p.2.1≤1) ∧ (0≤p.2.2 ∧ p.2.2≤1))
    (near : ∀ k i, let p := P k i; let c := corner k;
      |p.1-c.1|≤r ∧ |p.2.1-c.2.1|≤r ∧ |p.2.2-c.2.2|≤r)
    (far : ∀ k l, k≠l → ∀ i j, ‖T (P k i - P l j)‖=1) :
    (∀ i : I 1, (P 1 i).1 = 0) ∧
    (∀ i : I 1, (P 1 i).2.2 = 1) ∧
    (∀ i : I 2, (P 2 i).2.1 = 0) ∧
    (∀ i : I 2, (P 2 i).2.2 = 0) ∧
    (∀ i : I 3, (P 3 i).2.1 = 0) ∧
    (∀ i : I 3, (P 3 i).2.2 = 1) ∧
    (∀ i : I 4, (P 4 i).1 = 1) ∧
    (∀ i : I 4, (P 4 i).2.1 = 1) ∧
    (∀ i : I 4, (P 4 i).2.2 = 0) ∧
    (∀ i : I 5, (P 5 i).1 = 1) ∧
    (∀ i : I 5, (P 5 i).2.1 = 1) ∧
    (∀ i : I 5, (P 5 i).2.2 = 1) ∧
    (∀ i : I 0, (P 0 i).2.2 = 0) ∧
    (∀ i : I 0, (P 0 i).1 = 0) := by
  obtain ⟨PX,PY,PZ⟩ := seven_norm_axes T hlam hD
  have e01 (i : I 0) (j : I 1) : (P 0 i).2.2 = 0 ∧ (P 1 j).2.2 = 1 := by
    have hi := near 0 i
    have hj := near 1 j
    have bi := box 0 i
    have bj := box 1 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 1 0 (by decide) j i
    exact unit_prism_locks_edge T PZ hr
      (u₀ := 0) (p₀ := 1) (by norm_num) (by norm_num)
      bi2 bj2 bi0 bj0 bi1 bj1 i2 j2 i0 j0 i1 j1 hd
  have e04 (i : I 0) (j : I 4) : (P 0 i).1 = 0 ∧ (P 4 j).1 = 1 := by
    have hi := near 0 i
    have hj := near 4 j
    have bi := box 0 i
    have bj := box 4 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 4 0 (by decide) j i
    exact unit_prism_locks_edge (T.comp rotX) PX hr
      (u₀ := 1) (p₀ := 0) (by norm_num) (by norm_num)
      bi0 bj0 bi1 bj1 bi2 bj2 i0 j0 i1 j1 i2 j2 hd
  have e15 (i : I 1) (j : I 5) : (P 1 i).1 = 0 ∧ (P 5 j).1 = 1 := by
    have hi := near 1 i
    have hj := near 5 j
    have bi := box 1 i
    have bj := box 5 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 5 1 (by decide) j i
    exact unit_prism_locks_edge (T.comp rotX) PX hr
      (u₀ := 1) (p₀ := 1) (by norm_num) (by norm_num)
      bi0 bj0 bi1 bj1 bi2 bj2 i0 j0 i1 j1 i2 j2 hd
  have e23 (i : I 2) (j : I 3) : (P 2 i).2.2 = 0 ∧ (P 3 j).2.2 = 1 := by
    have hi := near 2 i
    have hj := near 3 j
    have bi := box 2 i
    have bj := box 3 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 3 2 (by decide) j i
    exact unit_prism_locks_edge T PZ hr
      (u₀ := 1) (p₀ := 0) (by norm_num) (by norm_num)
      bi2 bj2 bi0 bj0 bi1 bj1 i2 j2 i0 j0 i1 j1 hd
  have e24 (i : I 2) (j : I 4) : (P 2 i).2.1 = 0 ∧ (P 4 j).2.1 = 1 := by
    have hi := near 2 i
    have hj := near 4 j
    have bi := box 2 i
    have bj := box 4 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 4 2 (by decide) j i
    exact unit_prism_locks_edge (T.comp rotY) PY hr
      (u₀ := 0) (p₀ := 1) (by norm_num) (by norm_num)
      bi1 bj1 bi2 bj2 bi0 bj0 i1 j1 i2 j2 i0 j0 hd
  have e35 (i : I 3) (j : I 5) : (P 3 i).2.1 = 0 ∧ (P 5 j).2.1 = 1 := by
    have hi := near 3 i
    have hj := near 5 j
    have bi := box 3 i
    have bj := box 5 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 5 3 (by decide) j i
    exact unit_prism_locks_edge (T.comp rotY) PY hr
      (u₀ := 1) (p₀ := 1) (by norm_num) (by norm_num)
      bi1 bj1 bi2 bj2 bi0 bj0 i1 j1 i2 j2 i0 j0 hd
  have e45 (i : I 4) (j : I 5) : (P 4 i).2.2 = 0 ∧ (P 5 j).2.2 = 1 := by
    have hi := near 4 i
    have hj := near 5 j
    have bi := box 4 i
    have bj := box 5 j
    rcases hi with ⟨i0,i1,i2⟩
    rcases hj with ⟨j0,j1,j2⟩
    rcases bi with ⟨bi0,bi1,bi2⟩
    rcases bj with ⟨bj0,bj1,bj2⟩
    simp only [corner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four] at i0 i1 i2 j0 j1 j2
    have hd := far 5 4 (by decide) j i
    exact unit_prism_locks_edge T PZ hr
      (u₀ := 1) (p₀ := 1) (by norm_num) (by norm_num)
      bi2 bj2 bi0 bj0 bi1 bj1 i2 j2 i0 j0 i1 j1 hd
  have H10 (i : I 1) : (P 1 i).1 = 0 :=
    (e15 i (Classical.choice (inh 5))).1
  have H12 (i : I 1) : (P 1 i).2.2 = 1 :=
    (e01 (Classical.choice (inh 0)) i).2
  have H21 (i : I 2) : (P 2 i).2.1 = 0 :=
    (e24 i (Classical.choice (inh 4))).1
  have H22 (i : I 2) : (P 2 i).2.2 = 0 :=
    (e23 i (Classical.choice (inh 3))).1
  have H31 (i : I 3) : (P 3 i).2.1 = 0 :=
    (e35 i (Classical.choice (inh 5))).1
  have H32 (i : I 3) : (P 3 i).2.2 = 1 :=
    (e23 (Classical.choice (inh 2)) i).2
  have H40 (i : I 4) : (P 4 i).1 = 1 :=
    (e04 (Classical.choice (inh 0)) i).2
  have H41 (i : I 4) : (P 4 i).2.1 = 1 :=
    (e24 (Classical.choice (inh 2)) i).2
  have H42 (i : I 4) : (P 4 i).2.2 = 0 :=
    (e45 i (Classical.choice (inh 5))).1
  have H50 (i : I 5) : (P 5 i).1 = 1 :=
    (e15 (Classical.choice (inh 1)) i).2
  have H51 (i : I 5) : (P 5 i).2.1 = 1 :=
    (e35 (Classical.choice (inh 3)) i).2
  have H52 (i : I 5) : (P 5 i).2.2 = 1 :=
    (e45 (Classical.choice (inh 4)) i).2
  have H02 (i : I 0) : (P 0 i).2.2 = 0 :=
    (e01 i (Classical.choice (inh 1))).1
  have H00 (i : I 0) : (P 0 i).1 = 0 :=
    (e04 i (Classical.choice (inh 4))).1
  exact ⟨H10,H12,H21,H22,H31,H32,H40,H41,H42,H50,H51,H52,H02,H00⟩
theorem no_three_equal_line_distances {x y z r : ℝ} (hr : 0<r)
    (hxy : |x-y|=r) (hxz : |x-z|=r) (hyz : |y-z|=r) : False := by
  by_cases h₁ : 0≤x-y <;> by_cases h₂ : 0≤x-z <;> by_cases h₃ : 0≤y-z
  all_goals first | rw [abs_of_nonneg h₁] at hxy | rw [abs_of_nonpos (le_of_not_ge h₁)] at hxy
  all_goals first | rw [abs_of_nonneg h₂] at hxz | rw [abs_of_nonpos (le_of_not_ge h₂)] at hxz
  all_goals first | rw [abs_of_nonneg h₃] at hyz | rw [abs_of_nonpos (le_of_not_ge h₃)] at hyz
  all_goals linarith

theorem equilateral_line_card {ι : Type*} [Fintype ι] (t : ι → ℝ) {r : ℝ} (hr : 0<r)
    (h : ∀ i j, i≠j → |t i-t j|=r) : Fintype.card ι ≤ 2 := by
  classical
  by_cases H : Nonempty ι
  · obtain ⟨a⟩ := H
    let f : ι → Bool := fun i => decide (i=a)
    have hf : Function.Injective f := by
      intro i j hij
      by_contra hn
      by_cases hi : i=a
      · subst i
        simpa [f,Ne.symm hn] using hij
      by_cases hj : j=a
      · subst j
        simpa [f,hn] using hij
      exact no_three_equal_line_distances hr (h i j hn) (h i a hi) (h j a hj)
    simpa using Fintype.card_le_of_injective f hf
  · haveI : IsEmpty ι := not_nonempty_iff.mp H
    simp

theorem normed_equilateral_affine_line_card {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p u : E) (t : ι → ℝ) {r : ℝ} (hr : 0<r)
    (h : ∀ i j, i≠j → ‖(p+t i • u)-(p+t j • u)‖=r) : Fintype.card ι ≤ 2 := by
  apply equilateral_line_card (fun i => t i * ‖u‖) hr
  intro i j hn
  have hij := h i j hn
  have hh : (p+t i • u)-(p+t j • u)=(t i-t j) • u := by
    rw [sub_smul,add_sub_add_left_eq_sub]
  rw [hh,norm_smul,Real.norm_eq_abs] at hij
  rw [←sub_mul,abs_mul,abs_of_nonneg (norm_nonneg _)]
  exact hij
theorem seven_normalized_long_classes_le_seventeen {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E)
    (I : Fin 6 → Type*) [∀ k, Fintype (I k)]
    (P : ∀ k, I k → Point3) (inh : ∀ k, Nonempty (I k))
    {r lam : ℝ} (hr : 0<r ∧ r < 1/2) (hlam : 0≤lam ∧ lam≤1)
    (hD : ∀ p∈sevenCorners lam, ∀ q∈sevenCorners lam, ‖T (p-q)‖≤1)
    (box : ∀ k i, let p := P k i; (0≤p.1 ∧ p.1≤1) ∧ (0≤p.2.1 ∧ p.2.1≤1) ∧ (0≤p.2.2 ∧ p.2.2≤1))
    (near : ∀ k i, let p := P k i; let c := corner k;
      |p.1-c.1|≤r ∧ |p.2.1-c.2.1|≤r ∧ |p.2.2-c.2.2|≤r)
    (far : ∀ k l, k≠l → ∀ i j, ‖T (P k i - P l j)‖=1)
    (short : ∀ k i j, i≠j → ‖T (P k i - P k j)‖=r)
    (exceptional : ℕ) (he : exceptional≤7) :
    exceptional + Fintype.card (I 0) + Fintype.card (I 1) +
      Fintype.card (I 2) + Fintype.card (I 3) + Fintype.card (I 4) +
      Fintype.card (I 5) ≤ 17 := by
  obtain ⟨H10,H12,H21,H22,H31,H32,H40,H41,H42,H50,H51,H52,H02,H00⟩ := six_corner_locks T I P inh hr.2 hlam hD box near far
  have c0 : Fintype.card (I 0) ≤ 2 := by
    have e (i : I 0) : P 0 i = ((0,0,0) : Point3) + (P 0 i).2.1 • ((0,1,0) : Point3) := by
      rw [show P 0 i = ((0,(P 0 i).2.1,0) : Point3) from by
        conv_lhs => rw [show P 0 i = ((P 0 i).1,(P 0 i).2.1,(P 0 i).2.2) from rfl]
        rw [H00 i,H02 i]]
      ext <;> simp [Prod.smul_mk, Prod.mk_add_mk,smul_eq_mul]
    apply normed_equilateral_affine_line_card (T (0,0,0)) (T (0,1,0))
      (fun i : I 0 => (P 0 i).2.1) hr.1
    intro i j hn
    simpa only [←map_smul,←map_add,←map_sub,←e] using short 0 i j hn
  have c1 : Fintype.card (I 1) ≤ 2 := by
    have e (i : I 1) : P 1 i = ((0,0,1) : Point3) + (P 1 i).2.1 • ((0,1,0) : Point3) := by
      rw [show P 1 i = ((0,(P 1 i).2.1,1) : Point3) from by
        conv_lhs => rw [show P 1 i = ((P 1 i).1,(P 1 i).2.1,(P 1 i).2.2) from rfl]
        rw [H10 i,H12 i]]
      ext <;> simp [Prod.smul_mk, Prod.mk_add_mk,smul_eq_mul]
    apply normed_equilateral_affine_line_card (T (0,0,1)) (T (0,1,0))
      (fun i : I 1 => (P 1 i).2.1) hr.1
    intro i j hn
    simpa only [←map_smul,←map_add,←map_sub,←e] using short 1 i j hn
  have c2 : Fintype.card (I 2) ≤ 2 := by
    have e (i : I 2) : P 2 i = ((0,0,0) : Point3) + (P 2 i).1 • ((1,0,0) : Point3) := by
      rw [show P 2 i = (((P 2 i).1,0,0) : Point3) from by
        conv_lhs => rw [show P 2 i = ((P 2 i).1,(P 2 i).2.1,(P 2 i).2.2) from rfl]
        rw [H21 i,H22 i]]
      ext <;> simp [Prod.smul_mk, Prod.mk_add_mk,smul_eq_mul]
    apply normed_equilateral_affine_line_card (T (0,0,0)) (T (1,0,0))
      (fun i : I 2 => (P 2 i).1) hr.1
    intro i j hn
    simpa only [←map_smul,←map_add,←map_sub,←e] using short 2 i j hn
  have c3 : Fintype.card (I 3) ≤ 2 := by
    have e (i : I 3) : P 3 i = ((0,0,1) : Point3) + (P 3 i).1 • ((1,0,0) : Point3) := by
      rw [show P 3 i = (((P 3 i).1,0,1) : Point3) from by
        conv_lhs => rw [show P 3 i = ((P 3 i).1,(P 3 i).2.1,(P 3 i).2.2) from rfl]
        rw [H31 i,H32 i]]
      ext <;> simp [Prod.smul_mk, Prod.mk_add_mk,smul_eq_mul]
    apply normed_equilateral_affine_line_card (T (0,0,1)) (T (1,0,0))
      (fun i : I 3 => (P 3 i).1) hr.1
    intro i j hn
    simpa only [←map_smul,←map_add,←map_sub,←e] using short 3 i j hn
  have c4 : Fintype.card (I 4) ≤ 1 := by
    have e (i : I 4) : P 4 i = ((1,1,0) : Point3) := by
      rw [show P 4 i = ((P 4 i).1,(P 4 i).2.1,(P 4 i).2.2) from rfl]
      rw [H40 i,H41 i,H42 i]
    have hs : Subsingleton (I 4) := ⟨fun i j => by
      by_contra hn
      have hh := short 4 i j hn
      rw [e i,e j,sub_self,map_zero,norm_zero] at hh
      exact hr.1.ne hh⟩
    exact Fintype.card_le_one_iff_subsingleton.mpr hs
  have c5 : Fintype.card (I 5) ≤ 1 := by
    have e (i : I 5) : P 5 i = ((1,1,1) : Point3) := by
      rw [show P 5 i = ((P 5 i).1,(P 5 i).2.1,(P 5 i).2.2) from rfl]
      rw [H50 i,H51 i,H52 i]
    have hs : Subsingleton (I 5) := ⟨fun i j => by
      by_contra hn
      have hh := short 5 i j hn
      rw [e i,e j,sub_self,map_zero,norm_zero] at hh
      exact hr.1.ne hh⟩
    exact Fintype.card_le_one_iff_subsingleton.mpr hs
  omega
theorem in_unit_interval_of_two_witnesses {a : ℝ}
    (h0 : |a - 0| ≤ 1) (h1 : |a - 1| ≤ 1) : 0 ≤ a ∧ a ≤ 1 := by
  have h0' := (abs_le.mp h0).2
  have h1' := (abs_le.mp h1).1
  constructor <;> linarith

theorem coordinate_box_of_corner_diameter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E) (outer : ∀ p : Point3,
      |p.1|≤‖T p‖ ∧ |p.2.1|≤‖T p‖ ∧ |p.2.2|≤‖T p‖)
    (p : Point3) (h : ∀ k : Fin 6, ‖T (p-corner k)‖≤1) :
    (0≤p.1 ∧ p.1≤1) ∧ (0≤p.2.1 ∧ p.2.1≤1) ∧ (0≤p.2.2 ∧ p.2.2≤1) := by
  have A0 := (outer (p-corner 0)).1.trans (h 0)
  have A1 := (outer (p-corner 2)).1.trans (h 2)
  have B0 := (outer (p-corner 2)).2.1.trans (h 2)
  have B1 := (outer (p-corner 0)).2.1.trans (h 0)
  have C0 := (outer (p-corner 0)).2.2.trans (h 0)
  have C1 := (outer (p-corner 1)).2.2.trans (h 1)
  exact ⟨in_unit_interval_of_two_witnesses A0 A1,
    in_unit_interval_of_two_witnesses B0 B1,in_unit_interval_of_two_witnesses C0 C1⟩

theorem seven_long_with_representatives_le_seventeen {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E)
    (I : Fin 6 → Type*) [∀ k, Fintype (I k)]
    (P : ∀ k, I k → Point3) (rep : ∀ k, I k)
    (rep_corner : ∀ k, P k (rep k) = corner k)
    {r lam : ℝ} (hr : 0<r ∧ r < 1/2) (hlam : 0≤lam ∧ lam≤1)
    (hD : ∀ p∈sevenCorners lam, ∀ q∈sevenCorners lam, ‖T (p-q)‖≤1)
    (outer : ∀ p : Point3, |p.1|≤‖T p‖ ∧ |p.2.1|≤‖T p‖ ∧ |p.2.2|≤‖T p‖)
    (far : ∀ k l, k≠l → ∀ i j, ‖T (P k i - P l j)‖=1)
    (short : ∀ k i j, i≠j → ‖T (P k i - P k j)‖=r)
    (exceptional : ℕ) (he : exceptional≤7) :
    exceptional + Fintype.card (I 0) + Fintype.card (I 1) +
      Fintype.card (I 2) + Fintype.card (I 3) + Fintype.card (I 4) +
      Fintype.card (I 5) ≤ 17 := by
  classical
  have close (k : Fin 6) (i : I k) : ‖T (P k i-corner k)‖≤r := by
    rw [←rep_corner k]
    by_cases e : i=rep k
    · subst i
      simpa using hr.1.le
    · exact (short k i (rep k) e).le
  have box (k : Fin 6) (i : I k) := coordinate_box_of_corner_diameter T outer (P k i) (by
    intro l
    by_cases e : k=l
    · subst l; exact (close k i).trans (by linarith [hr.2])
    · rw [←rep_corner l,far k l e i (rep l)])
  have near (k : Fin 6) (i : I k) :
      |(P k i).1-(corner k).1|≤r ∧ |(P k i).2.1-(corner k).2.1|≤r ∧
       |(P k i).2.2-(corner k).2.2|≤r := by
    have A := outer (P k i-corner k)
    exact ⟨A.1.trans (close k i),A.2.1.trans (close k i),A.2.2.trans (close k i)⟩
  exact seven_normalized_long_classes_le_seventeen T I P (fun k => ⟨rep k⟩)
    hr hlam hD box near far short exceptional he
/-- A unit axis with both signed neighboring axial sums in the unit ball
has a unique norming functional on the span of the three axes. -/
theorem axial_coordinate_le_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v w : E) (U : ‖u‖=1)
    (V₁ : ‖u+v‖≤1) (V₂ : ‖u-v‖≤1) (W₁ : ‖u+w‖≤1) (W₂ : ‖u-w‖≤1)
    (x y z : ℝ) : |x|≤‖x • u+y • v+z • w‖ := by
  obtain ⟨f,fn,fe⟩ := exists_dual_vector'' ℝ u
  rw [U] at fe
  norm_num at fe
  have D (e : E) : |f e|≤‖e‖ := by
    rw [←Real.norm_eq_abs]
    exact (f.le_opNorm e).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right fn (norm_nonneg e))
  have E (e : E) := (le_abs_self _).trans (D e)
  have fv : f v=0 := by
    have h1 := (E (u+v)).trans V₁
    have h2 := (E (u-v)).trans V₂
    rw [map_add,fe] at h1
    rw [map_sub,fe] at h2
    linarith
  have fw : f w=0 := by
    have h1 := (E (u+w)).trans W₁
    have h2 := (E (u-w)).trans W₂
    rw [map_add,fe] at h1
    rw [map_sub,fe] at h2
    linarith
  have H := D (x • u+y • v+z • w)
  simpa [map_add,map_smul,fe,fv,fw,smul_eq_mul] using H

#print axioms axial_coordinate_le_norm

theorem seven_near_cube_axes_and_box
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E) {t : ℝ} (ht : 0≤t ∧ t≤1)
    (unit : ∀ p ∈ sevenCorners t,∀ q ∈ sevenCorners t,p≠q → ‖T (p-q)‖=1) :
    ‖T (1,0,0)‖=1 ∧ ‖T (0,1,0)‖=1 ∧ ‖T (0,0,1)‖=1 ∧
    (∀ v : Point3,|v.1|≤‖T v‖ ∧ |v.2.1|≤‖T v‖ ∧ |v.2.2|≤‖T v‖) ∧
    (∀ x y z : ℝ, |x|≤1/2 → |y|≤1/2 → |z|≤1/2 → ‖T (x,y,z)‖≤1) := by
  have D (p) (hp : p∈sevenCorners t) (q) (hq : q∈sevenCorners t) : ‖T (p-q)‖≤1 := by
    by_cases E : p=q
    · simp [E]
    · exact (unit _ hp _ hq E).le
  have U₁ : ‖T (1,0,0)‖=1 := by
    have Q := unit (1,1,0) (by simp [sevenCorners]) (0,1,0) (by simp [sevenCorners])
      (by intro E; have K := congrArg Prod.fst E; norm_num at K)
    rw [show ((1,1,0) : Point3)-(0,1,0)=(1,0,0) by ext <;> norm_num [Prod.sub_def]] at Q
    exact Q
  have U₂ : ‖T (0,1,0)‖=1 := by
    have Q := unit (1,1,0) (by simp [sevenCorners]) (1,0,0) (by simp [sevenCorners])
      (by intro E; have K := congrArg (fun u : Point3=>u.2.1) E; norm_num at K)
    rw [show ((1,1,0) : Point3)-(1,0,0)=(0,1,0) by ext <;> norm_num [Prod.sub_def]] at Q
    exact Q
  have U₃ : ‖T (0,0,1)‖=1 := by
    have Q := unit (1,0,1) (by simp [sevenCorners]) (1,0,0) (by simp [sevenCorners])
      (by intro E; have K := congrArg (fun u : Point3=>u.2.2) E; norm_num at K)
    rw [show ((1,0,1) : Point3)-(1,0,0)=(0,0,1) by ext <;> norm_num [Prod.sub_def]] at Q
    exact Q
  let u := T (1,0,0)
  let v := T (0,1,0)
  let w := T (0,0,1)
  have base (x y z : ℝ) : T (x,y,z)=x • u+y • v+z • w := by
    change T (x,y,z)=x • T _+y • T _+z • T _
    rw [←map_smul,←map_smul,←map_smul,←map_add,←map_add]
    congr 1
    ext <;> simp [Prod.smul_mk,Prod.add_def,smul_eq_mul]
  have ⟨M₁,M₂,M₃⟩ := seven_norm_axes T ht D
  have uvp : ‖u+v‖≤1 := by
    have H := M₁ 1 0 1 (by norm_num) (by norm_num)
    change ‖T (1,1,0)‖≤1 at H
    simpa only [base,one_smul,zero_smul,add_zero] using H
  have uvm : ‖u-v‖≤1 := by
    have H := M₁ (-1) 0 1 (by norm_num) (by norm_num)
    change ‖T (1,-1,0)‖≤1 at H
    simpa only [base,one_smul,zero_smul,add_zero,neg_smul,sub_eq_add_neg] using H
  have uwp : ‖u+w‖≤1 := by
    simpa only [base,one_smul,zero_smul,add_zero] using M₃ 1 0 1 (by norm_num) (by norm_num)
  have uwm : ‖u-w‖≤1 := by
    simpa only [base,one_smul,zero_smul,add_zero,neg_smul,sub_eq_add_neg] using M₃ 1 0 (-1) (by norm_num) (by norm_num)
  have vwp : ‖v+w‖≤1 := by
    simpa only [base,one_smul,zero_smul,zero_add] using M₃ 0 1 1 (by norm_num) (by norm_num)
  have vwm : ‖v-w‖≤1 := by
    simpa only [base,one_smul,zero_smul,zero_add,neg_smul,sub_eq_add_neg] using M₃ 0 1 (-1) (by norm_num) (by norm_num)
  refine ⟨U₁,U₂,U₃,?_,?_⟩
  · rintro ⟨a,b,c⟩
    rw [base]
    have vu : ‖v-u‖≤1 := by rwa [←norm_neg,neg_sub]
    have wu : ‖w-u‖≤1 := by rwa [←norm_neg,neg_sub]
    have wv : ‖w-v‖≤1 := by rwa [←norm_neg,neg_sub]
    exact ⟨axial_coordinate_le_norm u v w U₁ uvp uvm uwp uwm a b c,
      by convert axial_coordinate_le_norm v u w U₂ (by rwa [add_comm]) vu vwp vwm b a c using 2 <;> abel,
      by convert axial_coordinate_le_norm w u v U₃ (by rwa [add_comm]) wu (by rwa [add_comm]) wv c a b using 2 <;> abel⟩
  · intro x y z hx hy hz
    exact M₃ x y z (by linarith) (by linarith)

#print axioms seven_near_cube_axes_and_box


/-- The six indexed fixed corners are distinct and differ from the seventh
point on the deleted edge. This provenance separates the exceptional class. -/
theorem seven_corner_indexing (t : ℝ) :
    Function.Injective (Fin.cases (0,0,t) corner : Fin 7 → Point3) ∧
    Set.range (Fin.cases (0,0,t) corner : Fin 7 → Point3)=sevenCorners t := by
  let D := (Fin.cases (0,0,t) corner : Fin 7 → Point3)
  have C : Function.Injective corner := by
    intro i j E
    have H1 := congrArg Prod.fst E
    have H2 := congrArg (fun p : Point3=>p.2.1) E
    have H3 := congrArg (fun p : Point3=>p.2.2) E
    fin_cases i <;> fin_cases j <;> first | rfl |
      (norm_num [corner,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ] at H1 <;>
       norm_num [corner,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ] at H2 <;>
       norm_num [corner,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ] at H3)
  have N (i : Fin 6) : (0,0,t)≠corner i := by
    intro E
    have H1 := congrArg Prod.fst E
    have H2 := congrArg (fun p : Point3=>p.2.1) E
    fin_cases i <;> norm_num [corner,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ] at H1 <;>
      norm_num [corner,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ] at H2
  constructor
  · intro i j H
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact (N j H).elim
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (N i H.symm).elim
      | succ j => exact congrArg Fin.succ (C H)
  · apply Set.ext
    intro p
    change (∃ q : Fin 7,D q=p) ↔ p∈sevenCorners t
    constructor
    · rintro ⟨i,rfl⟩
      induction i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i =>
        change corner i∈sevenCorners t
        fin_cases i <;> simp [corner,sevenCorners,Matrix.vecHead,Matrix.vecTail,Matrix.cons_val_succ]
    · intro H
      simp only [sevenCorners,Set.mem_setOf_eq] at H
      rcases H with H|H|H|H|H|H|H <;> subst p
      · exact ⟨0,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨5,rfl⟩
      · exact ⟨6,rfl⟩

theorem seven_actual_classes_from_near_cube
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point3 →ₗ[ℝ] E) (Ti : Function.Injective T) (Ts : Function.Surjective T)
    (o : E) (I : Fin 7 → Type*) [∀ i,Fintype (I i)]
    (X : ∀ i,I i → E) (rep : ∀ i,I i)
    (R : Fin 7 → E) (At : ∀ i,R i=X i (rep i))
    (r t : ℝ) (rH : 0<r ∧ r<1/2) (ht : 0≤t ∧ t≤1)
    (shape : Set.range R=(fun a : Point3=>o+T a) '' sevenCorners t)
    (short : ∀ i p q,p≠q → ‖X i p-X i q‖=r)
    (long : ∀ i j,i≠j → ∀ p q,‖X i p-X j q‖=1)
    (cap : ∀ i,Fintype.card (I i)≤8) :
    ∑ i,Fintype.card (I i)≤18 := by
  classical
  let D := (Fin.cases (0,0,t) corner : Fin 7 → Point3)
  have ⟨Di,Dr⟩ := seven_corner_indexing t
  have matched (i : Fin 7) : ∃ j,R j=o+T (D i) := by
    have M : o+T (D i)∈Set.range R := by
      rw [shape]
      exact ⟨D i,Dr ▸ Set.mem_range_self i,rfl⟩
    exact M
  choose b bE using matched
  have bi : Function.Injective b := by
    intro i j eq
    apply Di
    apply Ti
    exact add_left_cancel ((bE i).symm.trans ((congrArg R eq).trans (bE j)))
  let σ := Equiv.ofBijective b ⟨bi,Finite.injective_iff_surjective.mp bi⟩
  have coords (i : Fin 7) (p : I i) : ∃ a : Point3,T a=X i p-o := Ts _
  choose A AE using coords
  let J (i : Fin 6) := I (σ i.succ)
  let P (i : Fin 6) (p : J i) := A (σ i.succ) p
  have Acoord (i : Fin 7) (p : I i) : o+T (A i p)=X i p := by rw [AE]; abel
  have Pr (i : Fin 6) : P i (rep (σ i.succ))=corner i := by
    apply Ti
    dsimp [P]
    rw [AE,←At]
    have H := bE i.succ
    change R (σ i.succ)=o+T (corner i) at H
    rw [H]
    abel
  have eq (i j) (p : I i) (q : I j) :
      T (A i p-A j q)=X i p-X j q := by
    rw [map_sub,AE,AE]
    abel
  have unit (p : Point3) (hp : p∈sevenCorners t) (q : Point3) (hq : q∈sevenCorners t) (ne : p≠q) :
      ‖T (p-q)‖=1 := by
    have pP : p∈Set.range D := Dr.symm ▸ hp
    have qP : q∈Set.range D := Dr.symm ▸ hq
    obtain ⟨i,rfl⟩ := pP
    obtain ⟨j,rfl⟩ := qP
    have neq : σ i≠σ j := σ.injective.ne (fun e=>ne (congrArg D e))
    have H := long _ _ neq (rep (σ i)) (rep (σ j))
    have Rb (k : Fin 7) : R (σ k)=o+T (D k) := bE k
    rw [←At,←At,Rb,Rb] at H
    rw [map_sub]
    convert H using 2 <;> abel
  have distD (p) (hp : p∈sevenCorners t) (q) (hq : q∈sevenCorners t) : ‖T (p-q)‖≤1 := by
    by_cases he : p=q
    · simp [he]
    · exact (unit _ hp _ hq he).le
  have outer := (seven_near_cube_axes_and_box T ht unit).2.2.2.1
  have out := seven_long_with_representatives_le_seventeen T J P
    (fun i=>rep (σ i.succ)) Pr rH ht distD outer
    (fun i j ne p q=>by
      change ‖T (A (σ i.succ) p-A (σ j.succ) q)‖=1
      rw [eq]
      exact long _ _ (σ.injective.ne ((Fin.succ_injective _).ne ne)) _ _)
    (fun i p q ne=>by
      change ‖T (A (σ i.succ) p-A (σ i.succ) q)‖=r
      rw [eq]
      exact short _ _ _ ne)
    7 (by decide)
  have c0 := cap (σ 0)
  have TOT := Equiv.sum_comp σ (fun i=>Fintype.card (I i))
  rw [←TOT,Fin.sum_univ_succ,Fin.sum_univ_six]
  change Fintype.card (I (σ 0))+
      (Fintype.card (J 0)+Fintype.card (J 1)+Fintype.card (J 2)+Fintype.card (J 3)+
        Fintype.card (J 4)+Fintype.card (J 5))≤18
  omega

#print axioms seven_actual_classes_from_near_cube

end SWLongSeven
end TruthMines.FewDistances.LargeRatio
