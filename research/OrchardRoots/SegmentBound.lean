import CutConnector

/-!
# A planar edge inequality allowing intersections inside terminal patches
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

variable {ι β : Type} [Fintype ι] [Fintype β]
  {s t : β → ι} {X Y : β → ℝ²} {B₀ : ι → Set ℝ²}


lemma clearance (K : ι → Set ℝ²) (L : β → Set ℝ²)
    (kc : ∀ i, IsCompact (K i)) (lc : ∀ j, IsCompact (L j)) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ i j, Disjoint (K i) (K j) → Disjoint (cthickening δ (K i)) (cthickening δ (K j))) ∧
      ∀ i j, Disjoint (K i) (L j) → Disjoint (cthickening δ (K i)) (L j) := by
  have one : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, Disjoint (K i) (K j) →
      Disjoint (cthickening δ (K i)) (cthickening δ (K j)) := by
    simp only [eventually_all]
    exact fun i j d => spare (kc i) (kc j) d
  have two : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i j, Disjoint (K i) (L j) →
      Disjoint (cthickening δ (K i)) (L j) := by
    simp only [eventually_all]
    exact fun i j d => (spare (kc i) (lc j) d).mono fun _ a =>
      a.mono_right (thick_sub _ _)
  exact ((eventually_mem_set.mpr (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ)))).and
    (one.and two)).exists

theorem segment_bound [DecidableEq ι]
    (ne : ∀ e, s e ≠ t e)
    (simple : Function.Injective (fun e => ({s e,t e} : Finset ι)))
    (pk : ∀ i, (B₀ i).Nonempty ∧ IsCompact (B₀ i) ∧ IsPreconnected (B₀ i))
    (dis : ∀ i j, i ≠ j → Disjoint (B₀ i) (B₀ j))
    (left : ∀ e, X e ∈ B₀ (s e)) (right : ∀ e, Y e ∈ B₀ (t e))
    (safe : ∀ e i, s e ≠ i → t e ≠ i → Disjoint (B₀ i) (segment ℝ (X e) (Y e)))
    (cross : ∀ e f, e ≠ f → ∀ w ∈ segment ℝ (X e) (Y e), w ∈ segment ℝ (X f) (Y f) →
      w ∈ B₀ (s e) ∨ w ∈ B₀ (t e)) : Fintype.card β ≤ 3 * Fintype.card ι := by
  let L := fun e => segment ℝ (X e) (Y e)
  obtain ⟨δ,pos,dd,away⟩ := clearance B₀ L (fun i => (pk i).2.1)
    (fun _ => compact_segment ..)
  have trim (e) := cut_connector (left e) (right e)
    (pk _).2.1 (pk _).2.1 (dis _ _ (ne e)) pos
  choose C small c₁ c₂ ca cb a b using trim
  refine OMA.Grid652.grid_patch_bound s t ne simple (fun i => cthickening δ (B₀ i)) C
    (fun i => ⟨(pk i).1.mono (thick_sub _ _),(pk i).2.1.cthickening,
      connected_thick (pk i).2.1 (pk i).2.2 pos⟩)
    (fun e => ⟨c₁ e,c₂ e⟩) (fun i j g => dd i j (dis i j g)) ?_ ?_
  · intro e f g
    apply Set.disjoint_left.mpr
    intro w u v
    rcases cross e f g w (small e u) (small f v) with r|r
    · exact Set.disjoint_left.mp (ca e) u r
    exact Set.disjoint_left.mp (cb e) u r
  intro e i
  constructor
  · intro u
    by_contra! d
    exact u (((away i e (safe e i d.1 d.2)).mono_right (small e)).symm)
  rintro (rfl|rfl)
  · exact a e
  exact b e

end
end OrchardRoots.Reach

#print axioms OrchardRoots.Reach.segment_bound
