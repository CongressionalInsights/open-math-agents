import SweepFresh

/-!
# Dense subconfigurations sharing exactly a designated four-point line
-/

namespace OrchardRoots.Sweep
open Finset
open scoped Classical
noncomputable section

open OMA.R_Erdos101_erdos_101_R1 EuclideanGeometry

variable {S B D : Finset ℝ²} {T U : Finset Line} {C m R h : ℕ} {M : Finset ℕ} {L : Line}

def Separated (M : Finset ℕ) (R : ℕ) :=
  ∀ m ∈ M, 338*R*(∑ j ∈ M.filter (· < m), j) ≤ m

def Together (S : Finset ℝ²) (T : Finset Line) (R : ℕ) (L : Line) (M : Finset ℕ) : Prop :=
  ∃ (B : ℕ → Finset ℝ²) (U : ℕ → Finset Line), (∀ i ∈ M, Core S T R i L (B i) (U i)) ∧
    ∀ i ∈ M, ∀ j ∈ M, i < j → B i ∩ B j = S.filter (fun p => p ∈ L) ∧ U i ∩ U j = {L}

lemma exact_overlap {U' : Finset Line} {t : ℕ}
    (a : Core S T R m L B U) (b : Core S T R t L D U')
    (meet : ∀ p ∈ B, p ∈ D → p ∈ L) :
    B ∩ D = S.filter (fun p => p ∈ L) ∧ U ∩ U' = {L} := by
  constructor
  · ext p
    simp only [mem_inter,mem_filter]
    exact ⟨fun ⟨x,y⟩ => ⟨a.sample x,meet p x y⟩,fun ⟨x,y⟩ =>
      ⟨(a.all _ a.here).2 _ x y,(b.all _ b.here).2 _ x y⟩⟩
  ext l
  simp only [mem_inter,mem_singleton]
  refine ⟨fun ⟨u,v⟩ => ?_,fun e => e.symm ▸ And.intro a.here b.here⟩
  have size := four_points (a.all l u).1
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < _ by rw [size];decide)
  obtain ⟨x,y⟩ := mem_filter.mp hp
  obtain ⟨z,w⟩ := mem_filter.mp hq
  have r := meet p x ((b.all _ v).2 _ (a.sample x) y)
  have t' := meet q z ((b.all _ v).2 _ (a.sample z) w)
  exact (line_through (a.all l u).1 y w ne).symm.trans
    (line_through (a.all L a.here).1 r t' ne)

theorem disjoint_patches (g : ∀ m ∈ M, Actual S T R m L) (sep : Separated M R) :
    Together S T (2*R) L M := by
  choose! B U core using (fun m hm => actual_core (g m hm))
  let J (m : ℕ) := M.filter (· < m)
  let D (m : ℕ) := ((J m).biUnion B).filter fun p => p ∉ L
  have ready (m : ℕ) (hm : m ∈ M) :
      Core S T (2*R) m L (B m \ D m) ((U m).filter (free (D m))) := by
    apply (core m hm).delete (fun _ hp => (mem_filter.mp hp).2)
    · have sz : (D m).card ≤ 13*(∑ i ∈ J m, i) := by
        rw [mul_sum]
        exact (card_filter_le ..).trans (card_biUnion_le.trans (sum_le_sum (fun i hi =>
          (core _ (mem_filter.mp hi).1).size)))
      calc
        _ ≤ (13*(∑ i ∈ J m, i))*26*R :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sz)
        _ = 338*R*(∑ i ∈ J m, i) := by ring
        _ ≤ _ := sep m hm
    intro p hp
    obtain ⟨i,hi,x⟩ := mem_biUnion.mp (mem_filter.mp hp).1
    exact (core i (mem_filter.mp hi).1).sample x
  refine ⟨fun m => B m \ D m,fun m => (U m).filter (free (D m)),ready,?_⟩
  intro i hi j hj lt
  apply exact_overlap (ready i hi) (ready j hj)
  intro p h b
  by_contra c
  exact (mem_sdiff.mp b).2 (mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,lt⟩,(mem_sdiff.mp h).1⟩,c⟩)

theorem shared_root (cap : NonCollinearFor 5 (S : Set ℝ²)) (sub : ∀ l ∈ T, l ∈ four S)
    (cp : 0 < C) (mass : S.card^2 ≤ C*T.card) (h : ℕ)
    (ne : M.Nonempty) (ok : ∀ m ∈ M, 0 < m ∧ m ≤ S.card)
    (sep : Separated M (70*C*h^2)) :
    ∃ V ⊆ T, h*(T.card-V.card) ≤ T.card ∧ ∀ l ∈ V,
      ∃ G ⊆ M, h*(M.card-G.card) ≤ M.card ∧ Together S T (2*(70*C*h^2)) l G := by
  obtain ⟨V,v,sz,keep⟩ := same_lines cap sub cp mass h ne ok
  refine ⟨V,v,sz,fun l hl => ?_⟩
  let p := fun m => Actual S T (70*C*h^2) m l
  let G := M.filter p
  have gm : G ⊆ M := filter_subset ..
  refine ⟨G,gm,?_,disjoint_patches (fun _ g => (mem_filter.mp g).2) ?_⟩
  · have e : G.card + (M.filter fun m => ¬p m).card = M.card := card_filter_add_card_filter_not ..
    rw [show M.card-G.card = (M.filter fun m => ¬p m).card by omega]
    exact keep l hl
  intro m hm
  exact (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset (filter_subset_filter _ gm))).trans (sep m (gm hm))

end
end OrchardRoots.Sweep

#print axioms OrchardRoots.Sweep.disjoint_patches
#print axioms OrchardRoots.Sweep.shared_root
