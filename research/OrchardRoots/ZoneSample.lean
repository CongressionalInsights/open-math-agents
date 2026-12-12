import BalancedCell

/-!
# Passing from angular keys to actual lines supported on a small sample
-/

namespace OrchardRoots.Window
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

def inZone (g : Partition S T v m y) (b : Box) (A : Finset Line) :=
  A.filter fun l => zone (g.key l) = b

def sample (g : Partition S T v m y) (b : Box) :=
  S.filter fun p => chart p ∈ g.cells b

lemma size_sample (g : Partition S T v m y) (b : Box) :
    (sample g b).card ≤ 13*m := by
  rw [←card_image_of_injective _ chart.injective]
  exact (card_le_card (show (sample g b).image chart ⊆ g.cells b by
    rw [image_subset_iff]
    exact fun _ e => (mem_filter.mp e).2)).trans (g.size b)

lemma in_sample {p : ℝ²} (g : Partition S T v m y) (b : Box) (ta : A ⊆ T)
    (e : l ∈ inZone g b A) (mbr : p ∈ S) (on : p ∈ l) : p ∈ sample g b := by
  obtain ⟨mem,eq⟩ := mem_filter.mp e
  have sub : marks S l ⊆ g.cells b := eq ▸ g.holds _ (ta mem)
  exact mem_filter.mpr ⟨mbr,sub ((mark_mem mbr).mpr on)⟩

lemma in_sample_four (g : Partition S T v m y) (b : Box) (ta : A ⊆ T)
    (sub : ∀ l ∈ T, l ∈ four S) (e : l ∈ inZone g b A) : l ∈ four (sample g b) :=
  mem_after_restriction (filter_subset ..) (sub _ (ta (mem_filter.mp e).1))
    (fun _ s t => in_sample g b ta e s t)

lemma zone_size (g : Partition S T v m y) (ta : A ⊆ T)
    (sub : ∀ l ∈ T, l ∈ four S) (b : Box) :
    (inZone g b A).card ≤ 169*m^2 := by
  have bd := (pair_bound (fun _ e => in_sample_four g b ta sub e)).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have sm : (sample g b).card*(sample g b).card ≤ 169*m^2 :=
    (Nat.mul_le_mul (size_sample g b) (size_sample g b)).trans_eq (by ring)
  omega

lemma single_class (g : Partition S T v m y)
    (ta : A ⊆ T) (eq : g.key l = g.key k) (a : l ∈ A) (b : k ∈ A) :
    y l = y k := by
  apply chart.injective
  rw [←g.anchor _ (ta a),eq,g.anchor _ (ta b)]

lemma with_key (g : Partition S T v m y) (ta : A ⊆ T)
    (sub : ∀ l ∈ T, l ∈ four S) (px : Marked S T x) (py : Marked S T y)
    (ne : ∀ l ∈ T, x l ≠ y l) : Paired A x g.key := by
  intro l hl k hk e d
  have yl : y l = y k := by
    apply chart.injective
    rw [←g.anchor _ (ta hl),d,g.anchor _ (ta hk)]
  exact (line_through (sub _ (ta hl)) (px _ (ta hl)).2 (py _ (ta hl)).2
    (ne _ (ta hl))).symm.trans (by
      rw [e,yl]
      exact line_through (sub _ (ta hk)) (px _ (ta hk)).2 (py _ (ta hk)).2 (ne _ (ta hk)))

end
end OrchardRoots.Window

#print axioms OrchardRoots.Window.zone_size
#print axioms OrchardRoots.Window.with_key
