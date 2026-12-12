import ProbeExceptions
import SourceRanks

/-!
# One root code admits only boundedly many cuts of the original source groups
-/

namespace OrchardRoots.OneCurve
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Ordered Trio Marked)
open Cuts (level cuts cutsAt Expansion)

variable {S : Finset ℝ²} {T A : Finset Line} {h : ℝ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {l j : Line} {p q : ℝ²}
  {m a d J H K r : ℕ} {g : ℝ → ℕ}

variable {F : Form}

def onCurve (F : Form) (p : ℝ²) := MvPolynomial.eval (fun i => p i) F = 0

def pattern (F : Form) (h : ℝ) (d : ℕ) (p : ℝ²) :=
  code (slice h (key h p) F) (chart p).2 d

lemma root_at (h : ℝ) (e : onCurve F p) :
    (slice h (key h p) F).eval (chart p).2 = 0 := by
  rw [slice_value,key,coord,add_sub_cancel_right,coordinates]
  exact e

lemma equal_level (t : Trio S T y x z) (o : Ordered S T h v)
    (inj : Set.InjOn (key h) (↑S)) (el : l ∈ T) (ej : j ∈ T) (same : y j = y l)
    (e : level h v l (x j) = level h v l (y l)) : j = l := by
  have w := Cuts.change_level t o ej same
  rw [e,sub_self] at w
  have ne : key h (x j) ≠ key h (y j) :=
    fun bad => t.xy _ ej (inj (t.first _ ej).1 (t.pivot _ ej).1 bad)
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp w.symm).resolve_right (sub_ne_zero.mpr ne))
  exact o.unique t.sub (t.pivot _ el).1 ej (same ▸ (t.pivot _ ej).2)
    el (t.pivot _ el).2 eq.symm

def depth (d : ℕ) := (d+2)*d+1

lemma pattern_depth (t : Trio S T y x z) (o : Ordered S T h v)
    (inj : Set.InjOn (key h) (↑S)) (nz : F ≠ 0) (lo : F.totalDegree ≤ d)
    (onF : ∀ l ∈ T, onCurve F (x l))
    (fixed : ∀ j ∈ T, ∀ k ∈ T, pattern F h d (x j) = pattern F h d (x k))
    (mg : Monotone g) (el : l ∈ T) :
    (cuts T v h y x (fun j => g (key h (x j))) l).card ≤ depth d := by
  obtain ⟨R,c,good⟩ := cut_groups nz lo h (level h v l (y l)) (v l) mg
  refine le_trans (b := (insert (g (key h (x l))) R).card) (card_le_card ?_)
    ((card_insert_le ..).trans (Nat.add_le_add_right c _))
  intro i ei
  obtain ⟨_,⟨j,ej,dj,gj,below⟩,k,ek,_,gk,above⟩ := mem_filter.mp ei
  rcases below.eq_or_lt with eq|lt
  · have q := equal_level t o inj el ej dj eq
    rw [←gj,q]
    exact mem_insert_self ..
  apply mem_insert_of_mem
  rw [←gj]
  refine good _ _ _ _ (gj.trans gk.symm) (root_at h (onF _ ej))
    (fixed _ ej _ ek) ?_ ?_
  · exact lt_sub_iff_add_lt.mpr lt
  exact sub_le_iff_le_add.mpr above

end
end OrchardRoots.OneCurve

#print axioms OrchardRoots.OneCurve.root_at
#print axioms OrchardRoots.OneCurve.equal_level
#print axioms OrchardRoots.OneCurve.pattern_depth
