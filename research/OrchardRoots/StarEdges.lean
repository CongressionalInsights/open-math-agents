import OrderedStars

/-!
# Consecutive terminals along one supporting wire
-/

namespace OrchardRoots.Shore
open Finset
open scoped Classical
noncomputable section

open scoped EuclideanGeometry symmDiff
open Zone (Good relative relative_value)
open Belt (dist triangle paint spot)
open Broad (along along_paint seen)
open OrchardRoots.Flow (visible)
open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
variable {V : Finset Cell} {S X Y Z W : Cell} {p q a z : ℝ²}
  {h s t u v w : ℝ} {d k m n r : ℕ} {B : Cell → Set ℝ²}
  {f : Cell → ℝ² → ℝ}

structure Jump where
  pen : ℝ²
  src : Cell
  dst : Cell

variable {E F : Finset Jump} {e i j : Jump}

def meetings (V : Finset Cell) (B : Cell → Set ℝ²) (h : ℝ) (p : ℝ²) :=
  V.filter fun X => hits B h X p

def Jump.lo (e : Jump) (f : Cell → ℝ² → ℝ) := f e.src e.pen
def Jump.hi (e : Jump) (f : Cell → ℝ² → ℝ) := f e.dst e.pen
def Jump.ends (e : Jump) := ({e.src,e.dst} : Finset Cell)
def Jump.start (e : Jump) (f : Cell → ℝ² → ℝ) (h : ℝ) := loc h e.pen (e.lo f)
def Jump.finish (e : Jump) (f : Cell → ℝ² → ℝ) (h : ℝ) := loc h e.pen (e.hi f)
def Jump.arc (e : Jump) (f : Cell → ℝ² → ℝ) (h : ℝ) :=
  segment ℝ (e.start f h) (e.finish f h)

structure Step (S : Cell) (V : Finset Cell) (B : Cell → Set ℝ²) (h : ℝ)
    (f : Cell → ℝ² → ℝ) (e : Jump) : Prop where
  pen : e.pen ∈ S
  src : e.src ∈ meetings V B h e.pen
  dst : e.dst ∈ meetings V B h e.pen
  lt : e.lo f < e.hi f
  immediate : ∀ X ∈ meetings V B h e.pen, e.lo f < f X e.pen → e.hi f ≤ f X e.pen

def jumps (S : Cell) (V : Finset Cell) (B : Cell → Set ℝ²) (h : ℝ)
    (f : Cell → ℝ² → ℝ) :=
  (((S ×ˢ V ×ˢ V).image fun r => Jump.mk r.1 r.2.1 r.2.2).filter (Step S V B h f))

lemma jumping : e ∈ jumps S V B h f ↔ Step S V B h f e := by
  refine ⟨fun i => (mem_filter.mp i).2,fun i => mem_filter.mpr ⟨?_,i⟩⟩
  exact mem_image.mpr ⟨(e.pen,e.src,e.dst),mem_product.mpr ⟨i.pen,
    mem_product.mpr ⟨(mem_filter.mp i.src).1,(mem_filter.mp i.dst).1⟩⟩,rfl⟩

lemma Step.left (i : Step S V B h f e) : e.src ∈ V := (mem_filter.mp i.src).1
lemma Step.right (i : Step S V B h f e) : e.dst ∈ V := (mem_filter.mp i.dst).1
lemma Step.diff (i : Step S V B h f e) : e.src ≠ e.dst :=
  fun eq => i.lt.ne (congrArg (fun X => f X e.pen) eq)

lemma Arrayed.unique (o : Arrayed S h V d B f)
    (a : X ∈ meetings V B h p) (b : Y ∈ meetings V B h p)
    (eq : f X p = f Y p) : X = Y := by
  obtain ⟨i,m⟩ := mem_filter.mp a
  obtain ⟨j,n⟩ := mem_filter.mp b
  have a := o.selected X p m
  rw [eq] at a
  exact Classical.byContradiction fun ne =>
    (Set.disjoint_left.mp (o.disjoint i j ne)) a (o.selected Y p n)

lemma Arrayed.start (o : Arrayed S h V d B f)
    (i : Step S V B h f e) : e.start f h ∈ B e.src :=
  o.selected _ _ (mem_filter.mp i.src).2

lemma Arrayed.finish (o : Arrayed S h V d B f)
    (i : Step S V B h f e) : e.finish f h ∈ B e.dst :=
  o.selected _ _ (mem_filter.mp i.dst).2

lemma Arrayed.landing (o : Arrayed S h V d B f)
    (i : Step S V B h f e) (a : X ∈ meetings V B h e.pen)
    (l : e.lo f ≤ f X e.pen) (r : f X e.pen ≤ e.hi f) : X ∈ e.ends := by
  rcases l.eq_or_lt with eq|lt
  · exact mem_insert.mpr (.inl (o.unique a i.src eq.symm))
  exact mem_insert.mpr (.inr (mem_singleton.mpr (o.unique a i.dst
    (le_antisymm r (i.immediate X a lt)))))

lemma Arrayed.safe (o : Arrayed S h V d B f) (i : Step S V B h f e)
    (j : X ∈ V) (b : z ∈ B X) (m : z ∈ e.arc f h) : X ∈ e.ends := by
  obtain ⟨t,a,c,rfl⟩ := loc_segment i.lt.le m
  have meet : hits B h X e.pen := ⟨t,b⟩
  have z := o.selected _ _ meet
  rcases lt_or_ge (f X e.pen) (e.lo f) with low|l
  · have q := o.inside j i.left z b (o.start i) (.inl ⟨low.le,a⟩)
    exact mem_insert.mpr (.inl q)
  rcases lt_or_ge (e.hi f) (f X e.pen) with high|r
  · have q := o.inside j i.right b z (o.finish i) (.inl ⟨c,high.le⟩)
    exact mem_insert.mpr (.inr (mem_singleton.mpr q))
  exact o.landing i (mem_filter.mpr ⟨j,meet⟩) l r

end
end OrchardRoots.Shore

#print axioms OrchardRoots.Shore.jumping
#print axioms OrchardRoots.Shore.Arrayed.safe
