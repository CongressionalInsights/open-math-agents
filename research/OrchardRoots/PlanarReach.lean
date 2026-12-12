import TerminalPatches

/-!
# An endpoint list for straight segments through boundedly many regions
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

open scoped Pointwise Topology
open Filter
variable {δ : ℝ} {K L₀ L₁ : Set ℝ²}

variable {h : ConvexColors c} {X Y : P → ℝ²}


theorem planar (h : ConvexColors c) (exists_pt : ∀ x ∈ F, ∃ a, c a = x) :
    Sparse (roads h) F := by
  intro A k P sub ok
  let s := fun p : P => (⟨p.val.src,(ok.valid _ p.property).first⟩ : A)
  let t := fun p : P => (⟨p.val.dst,(ok.valid _ p.property).last⟩ : A)
  have path (p : P) : visits c p.val.src p.val.dst p.val.seen := (ok.valid _ p.property).route
  choose X Y left right seen using path
  have hit (p : P) (a) (l : a ∈ segment ℝ (X p) (Y p)) : c a ∈ p.val.seen :=
    (seen p _).mpr ⟨a,l,rfl⟩
  have one (v : A) := terminal ok (exists_pt _ (sub v.property)) left right hit
  choose B ne co con color x₀ x₁ both using one
  have diff (p : P) : s p ≠ t p := fun e =>
    (ok.valid _ p.property).diff (congrArg Subtype.val e)
  have simple : Function.Injective (fun p => ({s p,t p} : Finset A)) := by
    intro p q eq
    have w := congrArg (Finset.image (fun i : A => i.val)) eq
    simp only [image_insert,image_singleton] at w
    exact Subtype.ext (ok.simple p.property q.property w)
  have d (v w : A) (neq : v ≠ w) : Disjoint (B v) (B w) := by
    apply Set.disjoint_left.mpr
    exact fun _ i j => neq (Subtype.ext ((color v _ i).symm.trans (color w _ j)))
  have safe (p : P) (i : A) (a : s p ≠ i) (b : t p ≠ i) :
      Disjoint (B i) (segment ℝ (X p) (Y p)) := by
    apply Set.disjoint_left.mpr
    intro w m n
    have e : i.val ∈ p.val.seen := color i _ m ▸ hit p _ n
    have j := (ok.valid _ p.property).only _ e i.property
    rcases mem_insert.mp j with l|l
    · exact a (Subtype.ext l.symm)
    exact b (Subtype.ext (mem_singleton.mp l).symm)
  have meet (p q : P) (g : p ≠ q) (w) (l : w ∈ segment ℝ (X p) (Y p))
      (m : w ∈ segment ℝ (X q) (Y q)) : w ∈ B (s p) ∨ w ∈ B (t p) := by
    have i := hit p _ l
    have j := hit q _ m
    have v := ok.share _ p.property _ q.property (fun r => g (Subtype.ext r)) _ i j
    have u := (ok.valid _ p.property).only _ i v
    have o := (ok.valid _ q.property).only _ j v
    have inB := both ⟨c w,v⟩ p q g u o w l m
    rcases mem_insert.mp u with r|r
    · exact Or.inl ((show (⟨c w,v⟩ : A) = s p from Subtype.ext r) ▸ inB)
    exact Or.inr ((show (⟨c w,v⟩ : A) = t p from Subtype.ext (mem_singleton.mp r)) ▸ inB)
  simpa using segment_bound diff simple (fun i => ⟨ne i,co i,con i⟩) d
    (fun p => x₀ (s p) p rfl) (fun p => x₁ (t p) p rfl) safe meet

/-- The bound depends only on the maximum number of regions crossed.
The same list must work for all segments incident to an endpoint region. -/
theorem regional_lists (h : ConvexColors c) (exists_pt : ∀ x ∈ F, ∃ a, c a = x) (k : ℕ) :
    ∃ W : α → Finset α, (∀ x ∈ F, (W x).card ≤ (cap k + 1)^k) ∧
      ∀ {a b : ℝ²} {H : Finset α}, H ⊆ F → H.card ≤ k →
        (∀ z, z ∈ H ↔ ∃ w ∈ segment ℝ a b, c w = z) →
        ∃ z ∈ H, z ∈ W (c a) ∧ z ∈ W (c b) := by
  obtain ⟨W,size,l⟩ := short_lists (planar h exists_pt) k
  exact ⟨W,size,fun {_ _ _} sub low seen => l ⟨_,_,rfl,rfl,seen⟩ sub low⟩

end
end OrchardRoots.Reach

#print axioms OrchardRoots.Reach.planar
#print axioms OrchardRoots.Reach.regional_lists
