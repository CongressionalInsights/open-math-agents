import ZoneSample

/-!
# A dense family inside one small angular neighborhood of a single original pivot
-/

namespace OrchardRoots.Window
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry Sweep
open History (Partition Trio Marked Key zone past)

variable {S B W : Finset ℝ²} {T U V A : Finset Line} {C m R K : ℕ}
  {x y z : Line → ℝ²} {v : Line → ℝ} {h : ℝ} {l k : Line}

structure Rectangle (S : Finset ℝ²) (x z : Line → ℝ²) (V : Finset Line)
    (K m : ℕ) (B : Finset ℝ²) (U : Finset Line) : Prop where
  mass : m^2 ≤ K*U.card
  small : B.card ≤ 13*m
  inside : B ⊆ S
  sub : ∀ l ∈ U, l ∈ four B
  marked : ∀ l ∈ U, x l ∈ V.image x ∧ z l ∈ V.image z ∧ x l ∈ B ∧ z l ∈ B

theorem cross_pairs (p : Trio S T y x z) (g : Partition S T v m y)
    (ex : Extraction (26 + zoneRate C) (10*C) K)
    (ta : A ⊆ T) (pos : 0 < S.card) (mp : 0 < m) (big : S.card^2 ≤ C*A.card) :
    ∃ V ⊆ A, (∀ l ∈ V, ∀ j ∈ V, g.key l = g.key j) ∧
      ∃ B U, U ⊆ A ∧ Rectangle S x z V K m B U := by
  obtain ⟨b,dense,lim⟩ := zone_budget g ta pos big (zone_size g ta p.sub)
  let E := inZone g b A
  have ea : E ⊆ A := filter_subset ..
  have sub := ea.trans ta
  have small (u) (mk : Marked S T u) (l) (hl : l ∈ E) : u l ∈ sample g b :=
    in_sample g b ta hl (mk _ (sub hl)).1 (mk _ (sub hl)).2
  have card (u) (mk : Marked S T u) : (E.image u).card ≤ 13*m :=
    (card_le_card (image_subset_iff.mpr (small u mk))).trans (size_sample g b)
  have key : (E.image g.key).card ≤ zoneRate C*m := by
    refine le_trans (card_le_card ?_) lim
    rw [image_subset_iff]
    exact fun _ e => mem_filter.mpr ⟨mem_image_of_mem _ (sub e),(mem_filter.mp e).2⟩
  have size : (E.image x).card + (E.image z).card + (E.image g.key).card ≤
      (26 + zoneRate C)*m := by
    rw [add_mul]
    have a := card _ p.first
    have k := card _ p.last
    omega
  have pair : Paired E x z := fun _ e _ f => p.unique (sub e) (sub f)
  obtain ⟨V,e,one,U,k,c,h⟩ := ex.pull pair
    (with_key g sub p.sub p.first p.pivot p.xy)
    (with_key g sub p.sub p.last p.pivot p.zy) mp size dense
  refine ⟨V,e.trans ea,one,sample g b,U,k.trans ea,c,size_sample g b,filter_subset ..,
    fun _ a => in_sample_four g b ta p.sub (k a),?_⟩
  exact fun i a => ⟨(h i a).1,(h i a).2,small x p.first i (k a),small z p.last i (k a)⟩

end
end OrchardRoots.Window

#print axioms OrchardRoots.Window.cross_pairs
