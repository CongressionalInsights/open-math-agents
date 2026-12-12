import WeakReach
import SzTrotter

/-!
# Segments in a convex partition, including boundary colors
-/

namespace OrchardRoots.Reach
open Finset
open scoped Classical
noncomputable section

variable {α : Type} {F A B H L U V : Finset α} {x y z : α} {k m n d : ℕ}
variable {G : Roads α} {p q : Arc α} {P Q : Finset (Arc α)} {D : α → Finset α}

open scoped EuclideanGeometry
open Metric
variable {c : ℝ² → α} {a b w : ℝ²} {J : Set ℝ²}


def ConvexColors (c : ℝ² → α) := ∀ x, Convex ℝ {p | c p = x}

def visits (c : ℝ² → α) (x y : α) (H : Finset α) : Prop :=
  ∃ a b : ℝ², c a = x ∧ c b = y ∧ ∀ z, z ∈ H ↔ ∃ w ∈ segment ℝ a b, c w = z

def roads (h : ConvexColors c) : Roads α where
  path := visits c
  start := by
    rintro x y H ⟨a,b,u,_,e⟩
    exact (e _).mpr ⟨a,left_mem_segment ..,u⟩
  finish := by
    rintro x y H ⟨a,b,_,v,e⟩
    exact (e _).mpr ⟨b,right_mem_segment ..,v⟩
  rev := by
    rintro x y H ⟨a,b,u,v,e⟩
    exact ⟨b,a,v,u,by rw [segment_symm];exact e⟩
  cut := by
    rintro x y H z ⟨a,b,u,v,e⟩ j ne
    obtain ⟨w,t,r⟩ := (e _).mp j
    let B := H.filter fun i => ∃ p ∈ segment ℝ a w, c p = i
    have d := mem_segment_iff_wbtw.mp t
    refine ⟨B,filter_subset ..,?_,a,w,u,r,?_⟩
    · intro eb
      obtain ⟨p,s,i⟩ := (mem_filter.mp eb).2
      have between := (d.trans_left_right (mem_segment_iff_wbtw.mp s)).mem_segment
      have eq : c w = y := (h y).segment_subset (show p ∈ _ from i)
        (show b ∈ _ from v) between
      exact ne (r.symm.trans eq)
    intro k
    refine ⟨fun i => (mem_filter.mp i).2,fun i => mem_filter.mpr ⟨?_,i⟩⟩
    obtain ⟨p,l,w⟩ := i
    exact (e k).mpr ⟨p,(d.trans_left (mem_segment_iff_wbtw.mp l)).mem_segment,w⟩

end
end OrchardRoots.Reach

#print axioms OrchardRoots.Reach.roads
